import Mathlib.Combinatorics.Colex
import Submission.M4
import Submission.M6
import Submission.M63
import Submission.M69
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M79
import Submission.M82
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F5 `driver`: the `H2Q3KFilled` obligations
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

open Classical in
theorem k5_filled (o : H2Q3KObj x hp) {mem out μ : ℕ → ℤ} {live rf r'' : Set ℤ} {ctx : ℕ}
    (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hctx : H2QCtxOk ps lim x hp hn source plan b mem live ctx) (hctx14 : ctx+14 ≤ o.r₁)
    (hsame : ∀ z < o.fr₀, out z = mem z) (hlive : live ⊆ rf)
    (hhdr : Seg out o.fr₀ [((K5L o).rr : ℤ), ctx, (K5L o).bank, o.D.tags, o.D.cols, o.D.count])
    (hdhdr : oracleLightDenseSpan rf o.fr₀ 6)
    (hrec : Seg out (K5L o).rr [(((K5L o).rr+3 : ℕ) : ℤ), o.rw, o.fr₀])
    (hrecd : oracleLightDenseSpan rf (K5L o).rr 3)
    (hdb : oracleLightDenseSpan rf (K5L o).bank (K5L o).V)
    (hD : K5Done Q ps lim hn source plan b hb o μ r'')
    (hout : ∀ y, ¬ ((K5L o).rr ≤ y ∧ y < (K5L o).rr+3) → out y = μ y) :
    H2Q3KFilled Q ps lim x hp hn source plan b hb out rf (K5L o).rr ((K5L o).rr+3) := by
  have hRec0 := hRec
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := hRec
  have hWords0 := hWords
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := hWords
  obtain ⟨c0, red0, -, -, rc1, rc2, -, -⟩ := wRed
  have hV := K5Lay.V_eq (K5L o)
  simp only [K5L_tags, K5L_cols, K5L_count] at hV
  have hbank : (K5L o).bank = o.fr₀+6 := rfl
  have hrr : (K5L o).rr = (K5L o).bank+(K5L o).V := rfl
  refine ⟨o.rw, o.frw, o.r₁, o.fr₁, o.dsc, o.fr₀, (K5L o).rr, (K5L o).bank, o.D, o.e,
    hrec, hrecd, by omega, le_rfl, le_rfl,
    h2q3k1c_words_frame hWords0 (fun z hz => hsame z (by omega)) hlive, ?_, ?_⟩
  · refine ⟨ctx, hhdr, hdhdr, by omega, frontierH2C5Q_passFrame_proof hctx
      (fun z hz => hsame z (by omega)) hlive, by simp only [K5Lay.bank_eq, K5L_fr0]; omega,
      by show (K5L o).bank+o.D.tags*(o.D.cols*o.D.count) ≤ (K5L o).rr; rw [← hV]; omega, ?_,
      wF.1, wF.2.1, wF.2.2.2.1, ?_⟩
    · rw [hV] at hdb; exact hdb
    · intro q r
      refine ⟨(wF.2.2.2.2 q r).1, (wF.2.2.2.2 q r).2, fun β => ?_⟩
      set z : Fin (h2QReqs x hp) := finProdFinEquiv (q,r) with hz
      have hβ : β.val < o.D.count := β.2
      have ht := (wF.1 z).1
      have hc := (wF.1 z).2
      have hlt := k5_cell_lt (cnt := o.D.count) (cols := o.D.cols) ht hc hβ
      have hcell : {o.D with bank := (K5L o).bank}.cell (o.D.request z) β.val (o.D.job z) =
          (K5L o).bank+(o.D.request z)*(o.D.cols*o.D.count)+o.D.cols*β.val+(o.D.job z) := rfl
      rw [hcell, hout _ (fun hh => by rw [hrr, hV] at hh; omega)]
      rcases k5_cell_val o hD ht hc hβ with ⟨z', hq, hj, hv⟩ | ⟨hno, -⟩
      · rw [hv, congrFun (h2q3km_obsZeta o.D hn source plan b hb wC z' z hq hj) ⟨β.val, hβ⟩]
        have hs : finProdFinEquiv.symm z = (q,r) := by rw [hz]; exact Equiv.symm_apply_apply _ _
        unfold h2Q3KZeta h2Q3KSeed
        rw [hs]
        rfl
      · exact absurd ⟨rfl, rfl⟩ (hno z)
  · intro t ht c hc hno i hi
    have hlt := k5_cell_lt (cnt := o.D.count) (cols := o.D.cols) ht hc hi
    have hcell : {o.D with bank := (K5L o).bank}.cell t i c =
        (K5L o).bank+t*(o.D.cols*o.D.count)+o.D.cols*i+c := rfl
    rw [hcell, hout _ (fun hh => by rw [hrr, hV] at hh; omega)]
    rcases k5_cell_val o hD ht hc hi with ⟨z', hq, hj, -⟩ | ⟨-, h0⟩
    · exact absurd ⟨hq, hj⟩ (hno z')
    · exact h0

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
# H2 / Q3, bank fill F5 `driver`: the stage

The body (`h2q3k5Body`): read the records, lay out, header, zero the bank, the links, all
columns, the record. The invariants are in `K5Inv`; the time is `k5_time_arith`.
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

section

variable {Q : H2MDictReq} {ps : PlanStage} {P : Program}

theorem h2q3k5_spec (c1 c2 c3 c4 : ℕ) (A : H2Q3KAddr)
    (hP : P[A.driver]? = some (h2q3k5Body A))
    (hObs : H2Q3KObsSpec Q ps c1 A P) (hLk : H2Q3KLinksSpec Q ps c2 A P)
    (hSz : H2Q3KSzetaSpec c3 A P) (hSt : H2Q3KStoreSpec c4 A P) :
    H2Q3KDriverSpec Q ps (860+c2+(40+c1+16*c3+c4)) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hfc hW
  refine ⟨h2q3k5Body A, hP, ?_⟩
  have hV := K5Lay.V_eq (K5L o)
  simp only [K5L_tags, K5L_cols, K5L_count] at hV
  have hRec0 := hRec
  obtain ⟨-, -, -, -, hWords, -⟩ := hRec
  obtain ⟨-, -, wf1, wf2, wRed, -⟩ := hWords
  obtain ⟨c0, red0, -, -, rc1, rc2, -, -⟩ := wRed
  have key : IEnds lim P d (h2q3k5Body A) ⟨frame [(b : ℤ), (o.r₀ : ℤ), (o.fr₀ : ℤ)], mem⟩ live
      (700+13*(K5L o).V+(c2*(h2Q3KY o.D)+k5RowsT o c1 c3 c4+100))
      fun out rf => out.loc 0 = ((K5L o).rr : ℤ) ∧ out.mem (K5L o).rr = (((K5L o).rr+3 : ℕ) : ℤ) ∧
        ((K5L o).rr : ℤ) ∈ rf ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3KFilled Q ps lim x hp hn source plan b hb out.mem rf (K5L o).rr ((K5L o).rr+3) := by
    unfold h2q3k5Body
    refine k5Pre_then o hRec0 hS hfc (Nat.le_add_right _ _) ?_
    intro σ r ctx red hR hRec1 hsame hlive hSr1 hc14 hCtx hSeg hz hdh hzl hbz hdb hl0
    refine (k5Mid_then o hObs hSz hSt hLk hS hd hfc hW hRec1 hR hbz hz hzl hdb
      (T := 700+13*(K5L o).V+(c2*(h2Q3KY o.D)+k5RowsT o c1 c3 c4+100)-
        (700+13*(K5L o).V)) (by omega)).mono le_rfl ?_
    rintro σ' r' ⟨h0, hs1, hs2, hs3, hrecd, hlive2, hdb', hbf, μ, r'', hD, hr'', hout⟩
    have hsame' : ∀ z < o.fr₀, σ'.mem z = mem z := fun z hz' => by
      rw [hbf z (by simp only [K5Lay.bank_eq, K5L_fr0]; omega), hsame z hz']
    have hrec : Seg σ'.mem (K5L o).rr [(((K5L o).rr+3 : ℕ) : ℤ), o.rw, o.fr₀] := by
      intro i hi
      simp at hi
      interval_cases i <;> simp [hs1, hs2, hs3]
    refine ⟨h0, hs1, by simpa using hrecd 0 (by norm_num) (by norm_num), hsame', ?_⟩
    refine k5_filled o hRec0 hCtx hc14 hsame' (hlive.trans hlive2) ?_ (h2q3_dense_mono hlive2 hdh)
      hrec hrecd hdb' hD hout
    refine hSeg.congr fun i hi => ?_
    simp at hi
    rw [hbf _ (by simp only [K5Lay.bank_eq, K5L_fr0]; omega)]
  obtain ⟨out, t, rf, hex, ht, h0, hs1, hrl, hsm, hfil⟩ := key
  have hTop := K5L_top o hfc
  have hcells := K5L_cells o
  have hz : (K5L o).zc ≤ (K5L o).top := (K5L o).le_top.2.2.2.2.1
  have hrr3 : (K5L o).rr+3 = (K5L o).zc := rfl
  have hbk : o.fr₀ ≤ (K5L o).rr := by simp only [K5Lay.rr_eq, K5Lay.bank_eq, K5L_fr0]; omega
  have hY : 1 ≤ h2Q3KY o.D := by unfold h2Q3KY; omega
  have hT1 := k5_time_arith c2 (40+c1+16*c3+c4) (o.D.tags*o.D.cols)
    (h2Q3KY o.D) (K5L o).V hY
  have hT2 := k5RowsT_le o c1 c3 c4
  have hVe : (K5L o).V = o.D.tags*(o.D.cols*o.D.count) := hV
  refine ⟨out, t, rf, (K5L o).rr, ?_, hex, h0, hbk, ?_, hs1, hrl, hsm, hfil⟩
  · unfold h2Q3KFillWork
    rw [hVe] at hT1
    have hc : (860+c2+(40+c1+16*c3+c4))*((o.D.tags*o.D.cols+1)*(h2Q3KY o.D)+
        o.D.tags*(o.D.cols*o.D.count)+1) =
        (860+c2+(40+c1+16*c3+c4))*(((o.D.tags*o.D.cols)+1)*(h2Q3KY o.D)+
        o.D.tags*(o.D.cols*o.D.count)+1) := rfl
    refine le_trans ht (le_trans ?_ (hc ▸ hT1))
    rw [hVe] at *
    omega
  · have h := (K5L o).top_le
    rw [hcells, K5L_fr0] at h
    omega

def h2q3k5Part (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) :
    H2Q3KPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3KObsSpec Q ps c1 A P ∧ H2Q3KLinksSpec Q ps c2 A P ∧ H2Q3KSzetaSpec c3 A P ∧
        H2Q3KStoreSpec c4 A P)
      (H2Q3KDriverSpec Q ps (860+c2+(40+c1+16*c3+c4))) where
  lib A := [h2q3k5Body A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst ⟨hObs, hLk, hSz, hSt⟩
    have hA : A.driver = base := by simpa using hown 0
    have hP : P[A.driver]? = some (h2q3k5Body A) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3k5_spec c1 c2 c3 c4 A hP hObs hLk hSz hSt

/-- (F5, M) The driver. -/
theorem h2Q3K_k5_driver_done : stub_pi% @h2Q3K_k5_driver.stmt :=
  fun Q ps c1 c2 c3 c4 => ⟨860+c2+(40+c1+16*c3+c4), ⟨h2q3k5Part Q ps c1 c2 c3 c4⟩⟩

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
# H2 / Q3, bank fill F1c `obs`: the product loop
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `values[j] := uL[j]·uR[j]` for `j < cnt` (registers `values = 2`, `cnt = 5`, `uL = 9`,
`uR = 10`, counter `12`). -/
def h2q3k1cLoop : Stmt :=
  Stmt.for 12 (v 5) (.store (v 2 +' v 12) (M (v 9 +' v 12) *' M (v 10 +' v 12)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1cLoop_iends {σ : State} {r : Set ℤ} {values cnt uL uR : ℕ} (A B : ℕ → ℤ)
    (hS : Std lim)
    (h2 : σ.loc 2 = values) (h5 : σ.loc 5 = cnt) (h9 : σ.loc 9 = uL) (h10 : σ.loc 10 = uR)
    (hv : values+cnt ≤ lim.space) (hu : uL+cnt ≤ lim.space) (hr : uR+cnt ≤ lim.space)
    (hsL : Apart values cnt uL cnt) (hsR : Apart values cnt uR cnt)
    (hA : ∀ j < cnt, σ.mem (uL+j) = A j) (hB : ∀ j < cnt, σ.mem (uR+j) = B j)
    (hlA : ∀ j < cnt, ((uL+j : ℕ) : ℤ) ∈ r) (hlB : ∀ j < cnt, ((uR+j : ℕ) : ℤ) ∈ r)
    (hbd : ∀ j < cnt, |A j * B j| ≤ lim.word) :
    IEnds lim P d h2q3k1cLoop σ r (60*cnt+20) fun σ' r' =>
      (∀ y, σ'.mem y = if values ≤ y ∧ y < values+cnt then A (y-values)*B (y-values) else σ.mem y) ∧
      (∀ i < cnt, ((values+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' ∧ (∀ x, x ≠ 12 → σ'.loc x = σ.loc x) := by
  have hsw := hS.space_le
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3k1cLoop
  refine IEnds.forVar (i := 12) (hi := v 5)
    (fun j σ1 r1 => (∀ x, x ≠ 12 → σ1.loc x = σ.loc x) ∧
      (∀ y, σ1.mem y = if values ≤ y ∧ y < values+j then A (y-values)*B (y-values) else σ.mem y) ∧
      (∀ i < j, ((values+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) cnt (fun _ => 30) ?_ ?_ ?_ ?_ (hW cnt (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun y => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj12 ⟨h1, h3, h4, h6⟩
    have e2 : σ1.loc 2 = values := by rw [h1 2 (by norm_num)]; exact h2
    have e9 : σ1.loc 9 = uL := by rw [h1 9 (by norm_num)]; exact h9
    have e10 : σ1.loc 10 = uR := by rw [h1 10 (by norm_num)]; exact h10
    have mL : σ1.mem (uL+j) = A j := by
      rw [h3, if_neg (by rcases hsL with h | h <;> omega)]; exact hA j hj
    have mR : σ1.mem (uR+j) = B j := by
      rw [h3, if_neg (by rcases hsR with h | h <;> omega)]; exact hB j hj
    have pa : IPR lim σ1 r1 (v 2 +' v 12) ((values+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var e2) (IPR.var hj12) (hW _ (by omega))
    have pL : IPR lim σ1 r1 (M (v 9 +' v 12)) (A j) :=
      IPR.load (IPR.addN (IPR.var e9) (IPR.var hj12) (hW _ (by omega))) (by omega) mL
        (h6 (hlA j hj))
    have pR : IPR lim σ1 r1 (M (v 10 +' v 12)) (B j) :=
      IPR.load (IPR.addN (IPR.var e10) (IPR.var hj12) (hW _ (by omega))) (by omega) mR
        (h6 (hlB j hj))
    have pm := IPR.mul pL pR (hbd j hj)
    refine IEnds.mono (T := 30) (IEnds.store (Q := fun σ' r' =>
      σ' = { σ1 with mem := Function.update σ1.mem (values+j) (A j * B j) } ∧
        r' = insert (((values+j : ℕ) : ℤ)) r1) pa.1 pm.1 ?_ pa.2.2 pm.2.2
      (by simp [Expr.cost]) ?_) le_rfl ?_
    · rw [pa.2.1]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast (by omega : values+j < lim.space)⟩
    · rw [pa.2.1, pm.2.1, Int.toNat_natCast]; exact ⟨rfl, rfl⟩
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨by simp [hj12], fun x hx => ?_, fun y => ?_, fun i hi => ?_, ?_⟩
      · simp [Function.update_apply, hx, h1 x hx]
      · by_cases hz : y = values+j
        · subst hz
          simp [Function.update_apply]
        · simp only [Function.update_apply]
          rw [if_neg hz, h3 y]
          by_cases hz2 : values ≤ y ∧ y < values+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]
      · by_cases hi' : i < j
        · exact Set.mem_insert_of_mem _ (h4 i hi')
        · have : i = j := by omega
          subst this; exact Set.mem_insert _ _
      · exact h6.trans (Set.subset_insert _ _)
  · intro σ1 r1 h12 ⟨h1, h3, h4, h6⟩
    exact ⟨h3, h4, h6, h1⟩
  · intro j σ1 r1 hj h12 ⟨h1, h3, h4, h6⟩
    have e5 : σ1.loc 5 = cnt := by rw [h1 5 (by norm_num)]; exact h5
    exact ⟨trivial, by simpa [Expr.val] using e5, trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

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
# H2 / Q3, bank fill F1c `obs`: the sizes prelude
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- Registers: `4 := sites`, then `(sites+8)^2`; `5 := count`; `6 := h2Q3KColWs`. -/
def h2q3k1cSetup : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 4 (M (v 4 +' k 2)) ;; .set 4 (M (v 4 +' k 0)) ;;
  .set 5 (M (v 0 +' k 6)) ;; .set 4 (v 4 +' k 8) ;; .set 4 (v 4 *' v 4) ;;
  .set 6 ((v 5 *' k 64) +' k 4160) ;; .set 6 (v 4 *' v 6) ;; .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1c_setI {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hp : IPR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThenP5 z hp.1 hp.2.1 hp.2.2 hT h

theorem h2q3k1cSetup_iends {σ : State} {r : Set ℤ} {r0 rw dsc S cnt : ℕ} (hS : Std lim)
    (h0 : σ.loc 0 = r0) (m1 : σ.mem (r0+1) = rw) (m2 : σ.mem (rw+2) = dsc)
    (m3 : σ.mem dsc = S) (m4 : σ.mem (r0+6) = cnt)
    (l1 : ((r0+1 : ℕ) : ℤ) ∈ r) (l2 : ((rw+2 : ℕ) : ℤ) ∈ r) (l3 : (dsc : ℤ) ∈ r)
    (l4 : ((r0+6 : ℕ) : ℤ) ∈ r)
    (a1 : r0+6 < lim.space) (a2 : rw+2 < lim.space) (a3 : dsc < lim.space)
    (hC : (S+8)*(S+8)*(cnt*64+4160) ≤ lim.space) {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hT : 100 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 0 = r0 → (∀ i, i < 4 → σ'.loc i = σ.loc i) →
      σ'.loc 5 = cnt → σ'.loc 6 = (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ) →
      IEnds lim P d s σ' r (T-100) Q) :
    IEnds lim P d (h2q3k1cSetup ;; s) σ r T Q := by
  have hsw := hS.space_le
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSq : (S+8)*(S+8) ≤ (S+8)*(S+8)*(cnt*64+4160) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : cnt*64+4160 ≤ (S+8)*(S+8)*(cnt*64+4160) := by
    have : 1 ≤ (S+8)*(S+8) := by nlinarith
    nlinarith
  have c1 : ∀ n : ℕ, n ≤ 4160 → (n : ℤ) ≤ lim.word := fun n hn =>
    hW n (by nlinarith [hSq, ht, Nat.zero_le (cnt*64)])
  have hSS : (S+8)*(S+8) ≤ lim.space := le_trans hSq hC
  have hS8 : S+8 ≤ lim.space := le_trans (by nlinarith) hSS
  have htt : cnt*64+4160 ≤ lim.space := le_trans ht hC
  have h64 : cnt*64 ≤ lim.space := by omega
  unfold h2q3k1cSetup
  refine IEnds.seq 100 (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = σ.mem ∧ σ'.loc 0 = r0 ∧
      (∀ i, i < 4 → σ'.loc i = σ.loc i) ∧ σ'.loc 5 = cnt ∧
      σ'.loc 6 = (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ)) ?_ (fun σ' r' hq => ?_) hT
  · refine h2q3k1c_setI (z := (rw : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var h0) (IPR.const (n := 1) (c1 1 (by norm_num)))
        (hW _ (by omega))) (by omega) m1 l1
    refine h2q3k1c_setI (z := (dsc : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp [h0])) (IPR.const (n := 2) (c1 2 (by norm_num)))
        (hW _ (by omega))) (by omega) m2 l2
    refine h2q3k1c_setI (z := (S : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp)) (IPR.const (n := 0) (c1 0 (by norm_num)))
        (hW _ (by omega))) (by omega) m3 l3
    refine h2q3k1c_setI (z := (cnt : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.load (IPR.addN (IPR.var (by simp [h0])) (IPR.const (n := 6) (c1 6 (by norm_num)))
        (hW _ (by omega))) (by omega) m4 l4
    refine h2q3k1c_setI (z := ((S+8 : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.addN (IPR.var (by simp)) (IPR.const (n := 8) (c1 8 (by norm_num))) (hW _ (by omega))
    refine h2q3k1c_setI (z := (((S+8)*(S+8) : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.mulN (IPR.var (by simp)) (IPR.var (by simp)) (hW _ hSS)
    refine h2q3k1c_setI (z := ((cnt*64+4160 : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.addN (IPR.mulN (za := cnt) (zb := 64) (IPR.var (by simp)) (IPR.const (n := 64) (c1 64 (by norm_num)))
        (hW _ h64)) (IPR.const (n := 4160) (c1 4160 le_rfl)) (hW _ htt)
    refine h2q3k1c_setI (z := (((S+8)*(S+8)*(cnt*64+4160) : ℕ) : ℤ)) ?_ (by simp [Expr.cost]) ?_
    · exact IPR.mulN (IPR.var (by simp)) (IPR.var (by simp)) (hW _ hC)
    refine IEnds.skip ?_
    refine ⟨rfl, rfl, by simp [h0], fun i hi => ?_, by simp, by simp⟩
    have : i ≠ 4 := by omega
    have : i ≠ 5 := by omega
    have : i ≠ 6 := by omega
    simp [Function.update_apply, *]
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    subst h1
    exact h σ' h2 h3 h4 h5 h6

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
# H2 / Q3, bank fill F1c `obs`: the part
-/

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

def h2q3k1cBody (A : H2Q3KAddr) : Stmt :=
  h2q3k1cSetup ;;
  .call A.octx [v 0, v 1, k 0, v 3] 7 ;;
  .set 8 (v 3 +' v 6) ;;
  .call A.octx [v 0, v 1, k 1, v 8] 7 ;;
  .set 9 (v 8 +' v 6) ;; .set 10 (v 9 +' v 5) ;; .set 11 (v 10 +' v 5) ;;
  .call A.dict [v 0, v 3, k 0, v 9, v 11] 7 ;;
  .call A.dict [v 0, v 8, k 1, v 10, v 11] 7 ;;
  h2q3k1cLoop

theorem h2q3k1c_colws_big (S cnt : ℕ) : 4160 ≤ (S+8)*(S+8)*(cnt*64+4160) := by
  have : 1 ≤ (S+8)*(S+8) := by nlinarith
  nlinarith

theorem h2q3k1c_time (ca cb cnt S Y : ℕ) (hY : (cnt+1)*(S+1)^4 ≤ Y) :
    ∃ Ta Tb : ℕ, Ta = ca*Y ∧
      Tb = cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) ∧
      2*Ta+2*Tb+60*cnt+1000 ≤ (2*ca+2*cb*(ca+1)+1000)*Y := by
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hTb' : cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) ≤ cb*(ca+1)*Y := by
    have h3 : (cnt+1)*(ca*(S+1)^3) ≤ ca*Y := by
      have : (S+1)^3 ≤ (S+1)^4 := Nat.pow_le_pow_right (by omega) (by omega)
      calc (cnt+1)*(ca*(S+1)^3) = ca*((cnt+1)*(S+1)^3) := by ring
        _ ≤ ca*((cnt+1)*(S+1)^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
        _ ≤ ca*Y := Nat.mul_le_mul_left _ hY
    calc cb*((cnt+1)*((S+1)^4+ca*(S+1)^3)) = cb*((cnt+1)*(S+1)^4+(cnt+1)*(ca*(S+1)^3)) := by ring
      _ ≤ cb*(Y+ca*Y) := Nat.mul_le_mul_left _ (by omega)
      _ = cb*(ca+1)*Y := by ring
  have e : (2*ca+2*cb*(ca+1)+1000)*Y = 2*(ca*Y)+2*(cb*(ca+1)*Y)+1000*Y := by ring
  have h4 : cnt+1 ≤ Y := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos S) 4)) hY
  rw [e]
  omega

/-- The reader contract only reads the memory below `top` and only grows with the live set. -/
theorem h2q3k1c_operOK_frame {lim : Limits} {P : Program} {pOper L : ℕ} {right : Bool} {run : ℤ}
    {ctx top fuel : ℕ} {operand : WalshOperandWords L → ℤ} {μ₀ μ₁ : ℕ → ℤ} {live₀ live₁ : Set ℤ}
    (h : H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₀ live₀)
    (hSame : ∀ z < top, μ₁ z = μ₀ z) (hLive : live₀ ⊆ live₁) :
    H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₁ live₁ := by
  intro d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact h d np op powers binLen fr u mem r h1 h2 h3 (fun z hz => (h4 z hz).trans (hSame z hz))
    (hLive.trans h5) h6 h7 h8 h9 h10 h11 h12

theorem h2q3k1c_obs_spec (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) :
    ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ),
    (∀ i : Fin 1, (fun (A : H2Q3KAddr) (_ : Fin 1) => A.obs) A i = base + (![0] : Fin 1 → ℕ) i) →
    Installed P base [h2q3k1cBody A] →
    (H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P) →
    H2Q3KObsSpec Q ps (2*ca+2*cb*(ca+1)+1000) A P := by
  intro A P base hown hinst ⟨hOctx, hDict⟩
  intro lim d x _ hp hn source plan b hb mem live o z values w hRec hStd hd hfv hvw hws hW
  have hA : A.obs = base := by simpa using hown 0
  have hP : P[A.obs]? = some (h2q3k1cBody A) := by
    rw [hA]; simpa using hinst 0 (by simp)
  obtain ⟨hSeg, hDense, hfrw, hr9, hWords, hRep, hSt⟩ := id hRec
  obtain ⟨wSeg, wDense, wf1, wf2, wRed, wNat, wF, wC, wV, wP⟩ := id hWords
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, dfr, -⟩ := id wNat
  have hCW : h2Q3KColWs o.D = ((h2QSites x hp)+8)*((h2QSites x hp)+8)*(o.D.count*64+4160) := by
    unfold h2Q3KColWs; ring
  have m1 : mem (o.r₀+1) = (o.rw : ℤ) := by simpa using hSeg 1 (by simp)
  have m4 : mem (o.r₀+6) = (o.D.count : ℤ) := by simpa using hSeg 6 (by simp)
  have m2 : mem (o.rw+2) = (o.dsc : ℤ) := by simpa using wSeg 2 (by simp)
  have m3 : mem o.dsc = ((h2QSites x hp) : ℤ) := by simpa using dSeg 0 (by simp)
  have l1 : ((o.r₀+1 : ℕ) : ℤ) ∈ live := by
    have := hDense 1 (by norm_num) (by norm_num); simpa using this
  have l4 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
    have := hDense 6 (by norm_num) (by norm_num); simpa using this
  have l2 : ((o.rw+2 : ℕ) : ℤ) ∈ live := by
    have := wDense 2 (by norm_num) (by norm_num); simpa using this
  have l3 : (o.dsc : ℤ) ∈ live := by
    have := dDense 0 (by norm_num) (by norm_num); simpa using this
  have hCWsp : 3*h2Q3KColWs o.D+2*o.D.count ≤ lim.space := by omega
  obtain ⟨Ta, Tb, hTa, hTb, hT0⟩ := h2q3k1c_time ca cb o.D.count (h2QSites x hp) (h2Q3KY o.D) (Nat.le_add_right _ _)
  refine IMeets.of_body hP ?_
  unfold h2q3k1cBody
  refine IEnds.mono (T := 2*Ta+2*Tb+60*o.D.count+1000) ?_ hT0 (fun _ _ h => h)
  have hsw := hStd.space_le
  have hW' : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine h2q3k1cSetup_iends (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc) (S := h2QSites x hp) (cnt := o.D.count) hStd
    (by simp [frame]) m1 m2 m3 m4 l1 l2 l3 l4 (by omega) (by omega) (by omega)
    (by rw [← hCW]; omega) (by omega) ?_
  intro σa hmem h0 hlocs h5 h6
  have e1 : σa.loc 1 = (z.val : ℤ) := by rw [hlocs 1 (by norm_num)]; simp [frame]
  have e2 : σa.loc 2 = (values : ℤ) := by rw [hlocs 2 (by norm_num)]; simp [frame]
  have e3 : σa.loc 3 = (w : ℤ) := by rw [hlocs 3 (by norm_num)]; simp [frame]
  rw [← hCW] at h6
  have hmem' : σa.mem = mem := hmem
  have hCbig : 4160 ≤ h2Q3KColWs o.D := by
    rw [hCW]; exact h2q3k1c_colws_big (h2QSites x hp) o.D.count
  have hW0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  have hW1 : (1 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  have hfw : o.fr₀ ≤ w := by omega
  -- the first context
  have I1 := hOctx lim (d+1) hn source plan b hb mem live o z false w hRec hStd (by omega) hfw
    (by omega) hW
  refine IEnds.callThenP5 (p := A.octx) (x := 7) (args := [v 0, v 1, k 0, v 3])
    (by rw [hmem']; exact I1) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e1, e3]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret μ1 r1 ⟨hSO1, hL1, ctx1, run1, hs1, hd1, hr1, hc1, hop1⟩
  have hRec1 : o.Rec Q ps lim hn source plan b hb μ1 r1 :=
    h2q3k1c_rec_frame hRec (fun z hz => hSO1 z (Or.inl (by omega))) hL1
  have hC6 : σa.loc 6 = ((h2Q3KColWs o.D : ℕ) : ℤ) := by rw [h6, hCW]
  have hCsp : h2Q3KColWs o.D ≤ lim.space := by omega
  -- oc2 := w + ColWs
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D : ℕ) : ℤ)) ?_ (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w) (zb := h2Q3KColWs o.D) (IPR.var (by simp [e3]))
      (IPR.var (by simp [hC6])) (hW' _ (by omega))
  -- the second context
  have I2 := hOctx lim (d+1) hn source plan b hb μ1 r1 o z true (w+h2Q3KColWs o.D) hRec1 hStd
    (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.octx) (x := 7) (args := [v 0, v 1, k 1, v 8]) I2 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e1]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret2 μ2 r2 ⟨hSO2, hL2, ctx2, run2, hs2, hd2, hr2, hc2, hop2⟩
  have hRec2 : o.Rec Q ps lim hn source plan b hb μ2 r2 :=
    h2q3k1c_rec_frame hRec1 (fun z hz => hSO2 z (Or.inl (by omega))) hL2
  have hC8 : ((w+h2Q3KColWs o.D : ℕ) : ℤ) = ((w+h2Q3KColWs o.D : ℕ) : ℤ) := rfl
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D) (zb := h2Q3KColWs o.D) (IPR.var (by simp))
      (IPR.var (by simp [hC6])) (hW' _ (by omega))
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D+h2Q3KColWs o.D) (zb := o.D.count) (IPR.var (by simp))
      (IPR.var (by simp [h5])) (hW' _ (by omega))
  refine h2q3k1c_setI (z := ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count : ℕ) : ℤ)) ?_
    (by simp [Expr.cost]; omega) ?_
  · exact IPR.addN (za := w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count) (zb := o.D.count)
      (IPR.var (by simp)) (IPR.var (by simp [h5])) (hW' _ (by omega))
  -- the words facts
  obtain ⟨hs1', hpn, hsp⟩ := h2q3kw_of_rec hRec
  obtain ⟨B, hBop, hBW, hDV⟩ := h2Q3K_words hn hs1' hsp source plan b hb
  have hBW' : (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word := le_trans hBW hW
  have hs1f : Seg μ2 w [ctx1, run1] := h2q3k1c_seg_frame (fr := w+h2Q3KColWs o.D) hs1 (by simp; omega)
    (fun z hz => hSO2 z (Or.inl (by omega)))
  have hd1f : oracleLightDenseSpan r2 w 2 := h2q3_dense_mono hL2 hd1
  have hop1f := h2q3k1c_operOK_frame hop1 (fun z hz => hSO2 z (Or.inl (by omega))) hL2
  have I3 := hDict lim (d+1) hn source plan b hb μ2 r2 o false (h2Q3KOp hn source plan b hb z false)
    B w ctx1 (ca*(h2QSites x hp+1)^3) (w+h2Q3KColWs o.D+h2Q3KColWs o.D)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count) run1 hRec2 hStd (by omega) hs1f hd1f
    hfw hop1f hr1 hc1 (hBop z false) hBW' (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.dict) (x := 7) (args := [v 0, v 3, k 0, v 9, v 11]) I3 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0, e3]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret3 μ3 r3 ⟨hSA3, hL3, hdn3, hv3⟩
  have hRec3 : o.Rec Q ps lim hn source plan b hb μ3 r3 :=
    h2q3k1c_rec_frame hRec2 (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩)
      hL3
  have hs2f : Seg μ3 (w+h2Q3KColWs o.D) [ctx2, run2] :=
    h2q3k1c_seg_frame (fr := w+h2Q3KColWs o.D+h2Q3KColWs o.D) hs2 (by simp; omega)
      (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩)
  have hd2f : oracleLightDenseSpan r3 (w+h2Q3KColWs o.D : ℕ) 2 := h2q3_dense_mono hL3 hd2
  have hop2f := h2q3k1c_operOK_frame hop2
    (fun z hz => hSA3 z ⟨Or.inl (by omega), Or.inl (by omega)⟩) hL3
  have I4 := hDict lim (d+1) hn source plan b hb μ3 r3 o true (h2Q3KOp hn source plan b hb z true)
    B (w+h2Q3KColWs o.D) ctx2 (ca*(h2QSites x hp+1)^3)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count)
    (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+o.D.count) run2 hRec3 hStd (by omega) hs2f hd2f
    (by omega) hop2f hr2 hc2 (hBop z true) hBW' (by omega) (by omega) (by omega) hW
  refine IEnds.callThenP5 (p := A.dict) (x := 7) (args := [v 0, v 8, k 1, v 10, v 11]) I4 ?_ ?_ ?_
    (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
  · simp [Expr.val, h0]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  intro ret4 μ4 r4 ⟨hSA4, hL4, hdn4, hv4⟩
  classical
  let Af : ℕ → ℤ := fun j => if hj : j < o.D.count then
    h2Q3KDictVal o.D false (h2Q3KOp hn source plan b hb z false) (h2Q3KLeaf o.D ⟨j, hj⟩) else 0
  let Bf : ℕ → ℤ := fun j => if hj : j < o.D.count then
    h2Q3KDictVal o.D true (h2Q3KOp hn source plan b hb z true) (h2Q3KLeaf o.D ⟨j, hj⟩) else 0
  have hmL : ∀ j < o.D.count, μ4 (w+h2Q3KColWs o.D+h2Q3KColWs o.D+j) = Af j := by
    intro j hj
    rw [hSA4 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩, hv3 ⟨j, hj⟩]
    simp [Af, hj]
  have hmR : ∀ j < o.D.count, μ4 (w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+j) = Bf j := by
    intro j hj
    rw [hv4 ⟨j, hj⟩]
    simp [Bf, hj]
  have hlL : ∀ j < o.D.count, ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+j : ℕ) : ℤ) ∈ r4 := by
    intro j hj
    have := hdn3 (j : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hj)
    push_cast at this ⊢
    exact hL4 this
  have hlR : ∀ j < o.D.count, ((w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count+j : ℕ) : ℤ) ∈ r4 := by
    intro j hj
    have := hdn4 (j : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hj)
    push_cast at this ⊢
    exact this
  have hprod : ∀ j < o.D.count, |Af j * Bf j| ≤ lim.word := by
    intro j hj
    have := (hDV o.D z (h2Q3KLeaf o.D ⟨j, hj⟩) false).2
    simp only [Af, Bf, hj, dif_pos]
    exact le_trans this hW
  refine IEnds.mono (h2q3k1cLoop_iends (values := values) (cnt := o.D.count)
    (uL := w+h2Q3KColWs o.D+h2Q3KColWs o.D) (uR := w+h2Q3KColWs o.D+h2Q3KColWs o.D+o.D.count)
    Af Bf hStd (by simp [e2]) (by simp [h5]) (by simp) (by simp) (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inl (by omega)) hmL hmR hlL hlR hprod) (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hm5, hl5, hs5, -⟩
  refine ⟨fun y ⟨hy1, hy2⟩ => ?_, hL1.trans (hL2.trans (hL3.trans (hL4.trans hs5))), ?_, fun j => ?_⟩
  · rw [hm5 y, if_neg (by omega)]
    show μ4 y = mem y
    rw [hSA4 y ⟨(by omega), (by omega)⟩, hSA3 y ⟨(by omega), (by omega)⟩,
      hSO2 y (by omega), hSO1 y (by omega)]
  · intro i hi0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have := hl5 n (by exact_mod_cast hi)
    simpa using this
  · have hj := j.2
    rw [hm5, if_pos ⟨by omega, by omega⟩]
    simp only [Nat.add_sub_cancel_left, Af, Bf, hj, dif_pos]
    rw [h2Q3K_obs_eq]
def h2q3k1cPart (Q : H2MDictReq) (ps : PlanStage) (ca cb : ℕ) :
    H2Q3KPart 1 (fun A _ => A.obs) (fun A P => H2Q3KOctxSpec Q ps ca A P ∧ H2Q3KDictSpec Q ps cb A P)
      (H2Q3KObsSpec Q ps (2*ca+2*cb*(ca+1)+1000)) where
  lib A := [h2q3k1cBody A]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := h2q3k1c_obs_spec Q ps ca cb

/-- (F1c, M) -/
theorem h2Q3K_k1c_obs_done : stub_pi% @h2Q3K_k1c_obs.stmt :=
  fun Q ps ca cb => ⟨2*ca+2*cb*(ca+1)+1000, ⟨h2q3k1cPart Q ps ca cb⟩⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill caps: the arithmetic
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section


/-- The size facts: `S+8 ≤ 128·PP`, `5^S ≤ 2^144·PP^36`. -/
theorem h2q3kc_sizes (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (PP : ℕ)
    (hq : (x.s+1)*(x.p+1) ≤ PP) :
    h2QSites x hp+8 ≤ 128*PP ∧ 5^(h2QSites x hp) ≤ 2^144*PP^36 := by
  have h1 : h2QSites x hp ≤ 24*(mid x hp+1) := by
    have := h2Q3_sites_le x hp
    exact_mod_cast this
  have h4 := h2Q3S_four_mid x hp
  have hm : mid x hp < 4^(mid x hp) := Nat.lt_pow_self (by norm_num)
  have hPP : 1 ≤ PP := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hq
  refine ⟨by nlinarith, ?_⟩
  have h2 := h2Q3S_two_sites x hp
  have h3 : ((x.s+1)*(x.p+1))^12 ≤ PP^12 := Nat.pow_le_pow_left hq _
  calc 5^(h2QSites x hp) ≤ 8^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
    _ = (2^(h2QSites x hp))^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (2^48*PP^12)^3 := Nat.pow_le_pow_left (h2.trans (by
        calc 2^48*((x.s+1)*(x.p+1))^12 ≤ 2^48*PP^12 := Nat.mul_le_mul_left _ h3)) _
    _ = 2^144*PP^36 := by ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill caps (`h2Q3K_caps`)
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kc_mono2 {PP m m' j j' : ℕ} (hPP : 1 ≤ PP) (h1 : m ≤ m') (h2 : j ≤ j') :
    2^m*PP^j ≤ 2^m'*PP^j' :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_le_pow_right hPP h2)

/-- Pure arithmetic of the caps. -/
theorem h2q3kc_arith (PP a S mid tags cols L : ℕ) (hPP : 1 ≤ PP) (ha : 1 ≤ a)
    (hS : S+8 ≤ 128*PP) (hmid : mid ≤ S) (h5 : a ≤ 2^144*PP^36)
    (hL : L ≤ PP) (hT : tags*(cols*a) ≤ 2^4096*PP^4096) :
    (tags*cols+1)*((a+1)*(S+1)^4+L)+tags*(cols*a) ≤ 2^5000*PP^5000 ∧
    tags*(cols*a)+4*(64*(a+1)*(S+8)^2+4096*(S+8)^2)+(2*mid+1)^2+20*mid+64 ≤ 2^5000*PP^5000 := by
  have hP1 : 1 ≤ PP^36 := Nat.one_le_pow _ _ hPP
  have hP2 : 1 ≤ PP^2 := Nat.one_le_pow _ _ hPP
  have hP4 : 1 ≤ PP^4 := Nat.one_le_pow _ _ hPP
  have hcols : tags*cols ≤ 2^4096*PP^4096 :=
    le_trans (by nlinarith [Nat.zero_le (tags*cols)]) hT
  have hA : a+1 ≤ 2^145*PP^36 := by
    have : 1 ≤ 2^144*PP^36 := by nlinarith [Nat.one_le_two_pow (n := 144)]
    calc a+1 ≤ 2^144*PP^36+2^144*PP^36 := by omega
      _ = 2^145*PP^36 := by ring
  have hS1 : (S+1)^4 ≤ 2^28*PP^4 := by
    calc (S+1)^4 ≤ (128*PP)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 2^28*PP^4 := by ring
  have hS8 : (S+8)^2 ≤ 2^14*PP^2 := by
    calc (S+8)^2 ≤ (128*PP)^2 := Nat.pow_le_pow_left (by omega) _
      _ = 2^14*PP^2 := by ring
  have hB : 1 ≤ 2^4096*PP^4096 := by
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  constructor
  · have hPP40 : PP ≤ PP^40 := by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 40 by norm_num)
    have hY : (a+1)*(S+1)^4+L ≤ 2^174*PP^40 := by
      have g1 : (a+1)*(S+1)^4 ≤ (2^145*PP^36)*(2^28*PP^4) := Nat.mul_le_mul hA hS1
      have g2 : (2^145*PP^36)*(2^28*PP^4) = 2^173*PP^40 := by ring
      have g3 : PP ≤ 2^173*PP^40 :=
        le_trans hPP40 (Nat.le_mul_of_pos_left _ (by positivity))
      have g4 : 2^174 = 2*2^173 := by norm_num
      rw [g4, mul_assoc]; omega
    have e1 : (tags*cols+1)*((a+1)*(S+1)^4+L) ≤ (2*(2^4096*PP^4096))*(2^174*PP^40) :=
      Nat.mul_le_mul (by omega) hY
    have e2 : (2*(2^4096*PP^4096))*(2^174*PP^40) = 2^4271*PP^4136 := by ring
    have e3 : 2^4271*PP^4136 ≤ 2^4999*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    have e4 : 2^4096*PP^4096 ≤ 2^4999*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    have e5 : 2*(2^4999*PP^5000) = 2^5000*PP^5000 := by ring
    omega
  · have c1 : 64*(a+1)*(S+8)^2+4096*(S+8)^2 ≤ 2^4096*PP^4096 := by
      have f1 : 64*(a+1)*(S+8)^2 ≤ 64*(2^145*PP^36)*(2^14*PP^2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hA) hS8
      have f2 : 4096*(S+8)^2 ≤ 4096*(2^14*PP^2) := Nat.mul_le_mul_left _ hS8
      have f3 : 64*(2^145*PP^36)*(2^14*PP^2) = 2^165*PP^38 := by ring
      have f4 : 4096*(2^14*PP^2) = 2^26*PP^2 := by ring
      have f5 : 2^165*PP^38 ≤ 2^4095*PP^4096 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
      have f6 : 2^26*PP^2 ≤ 2^4095*PP^4096 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
      have f7 : 2*(2^4095*PP^4096) = 2^4096*PP^4096 := by ring
      omega
    have c2 : (2*mid+1)^2 ≤ 2^4096*PP^4096 := by
      have g1 : (2*mid+1)^2 ≤ (257*PP)^2 := Nat.pow_le_pow_left (by omega) _
      have g2 : (257*PP)^2 = 257^2*PP^2 := by ring
      have g3 : 257^2*PP^2 ≤ 2^4096*PP^4096 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hPP (by norm_num))
      omega
    have c3 : 20*mid ≤ 2^4096*PP^4096 := by
      have : 20*mid ≤ 2560*PP := by omega
      have g3 : 2560*PP ≤ 2^4096*PP^4096 :=
        Nat.mul_le_mul (by norm_num) (by simpa using Nat.pow_le_pow_right hPP (show 1 ≤ 4096 by norm_num))
      omega
    have e5 : 8*(2^4096*PP^4096) ≤ 2^5000*PP^5000 := by
      have : 8*(2^4096*PP^4096) = 2^4099*PP^4096 := by ring
      rw [this]; exact h2q3kc_mono2 hPP (by norm_num) (by norm_num)
    omega

theorem h2q3kc_pb_all (x : OracleInst) [NeZero x.p] :
    ∃ PP : ℕ, 1 ≤ PP ∧ (x.s+1)*(x.p+1) ≤ PP ∧ x.n+1 ≤ PP ∧ ∀ s k,
      polyBound s k (foldedScratchOracleTask.pars x) = 2^s*PP^k := by
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  refine ⟨(x.n+1)*((u+1)*((x.s+1)*(x.p+1))), Nat.one_le_iff_ne_zero.mpr (by positivity), ?_, ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < u+1))
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < x.n+1))
  · exact Nat.le_mul_of_pos_right _ (by positivity)
  · intro s k
    rw [hu]
    unfold Light.polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

theorem h2Q3K_caps_done : stub_pi% @h2Q3K_caps.stmt := by
  intro Q ps
  refine ⟨5000, 5000, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  have hW := hRec.2.2.2.2.1
  have hT : o.D.tags*(o.D.cols*o.D.count) ≤ polyBound h2Q3ValK h2Q3ValK (foldedScratchOracleTask.pars x) :=
    hW.2.2.2.2.2.2.2.2.1.trans (h2Q3_polyBound_n_le _ _ x)
  rw [hpb] at hT
  have hcard : @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
    letI := o.D.fin
    rw [Fintype.card_congr o.e, Fintype.card_fin]
  have hc5 := h2q3kc_count_le o.D
  rw [hcard] at hc5
  obtain ⟨hS8, h5⟩ := h2q3kc_sizes x hp PP hq
  have hmid : mid x hp ≤ h2QSites x hp := by unfold h2QSites; omega
  have hA := h2q3kc_arith PP o.D.count (h2QSites x hp) (mid x hp) o.D.tags o.D.cols
    (Nat.log 2 x.n+1) hPP
    (h2q3kc_count_pos o.D) hS8 hmid (hc5.trans h5) (le_trans (Nat.succ_le_succ (Nat.log_le_self 2 x.n)) hqn) (by simpa [h2Q3ValK] using hT)
  rw [hpb]
  refine ⟨?_, ?_, ?_⟩
  · unfold h2Q3KFillWork; exact hA.1
  · unfold h2Q3KFillCells h2Q3KColWs; exact hA.2
  · unfold h2Q3KW
    calc _ ≤ polyBound 4096 4096 (foldedScratchOracleTask.pars x) := h2Q3_polyBound_n_le _ _ x
      _ = 2^4096*PP^4096 := hpb _ _
      _ ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank: the links and zeta parts, from their proved pieces

Here the
same compositions use only `_done` versions.

## Pattern (for k1a/k1b and other parts)

Fix without editing Fmt/Parts:
1.
2.
   The type uses only defs, so it is unchanged.
3.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3K_imeets_restrict_final {lim : Limits} {top : ℕ} (htop : top ≤ lim.space)
    {P : Program}
    {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets (h2Q3KLim lim top) P p d vals μ r T R) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' r' ∧ ∀ z, top ≤ z → μ' z = μ z) := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict_done htop he
  exact ⟨body, hb, σ', c, r', he', hc, hq, hup⟩

def h2q3k2PartF (Q : H2MDictReq) (ps : PlanStage) (c : ℕ)
    (hB : ∀ (A : H2Q3K2Addr) (P : Program), P[A.top]? = some (h2q3k2Body A.pow A.entry) →
      H2Q3K2LeafOK A P → H2Q3K2BodySpec Q ps c A P) :
    H2Q3KPart 1 (fun A _ => A.links) (fun _ _ => True) (H2Q3KLinksSpec Q ps c) where
  lib A := h2q3k2Lib (A.links-23)
  len := 24
  hlen _ := by simp [h2q3k2Lib, h2q3k2Leaves]
  ent := ![23]
  spec A P base hown hinst _ := by
    have hA : A.links = base+23 := by simpa using hown 0
    rw [show A.links-23 = base by omega] at hinst
    obtain ⟨hL, hT⟩ := h2q3k2_installed hinst
    have gB := hB _ P hT hL
    intro lim d x _ hp hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW
    have hI := h2Q3K_imeets_restrict_final h3
      (gB lim d hn source plan b hb mem live o lk dst zc w hRec hStd hd h1 h2 h3 h4 h5 hW)
    have htop : (h2q3k2Addr base).top = A.links := by simp [h2q3k2Addr, hA]
    rw [htop] at hI
    refine hI.mono le_rfl ?_
    rintro _ μ' r' ⟨⟨hlow, hlive, hspan, hJ⟩, hup⟩
    refine ⟨?_, hlive, hspan, h2Q3KT_links_done o.D o.e (h2q3k2_mono hRec) hJ⟩
    rintro y ⟨hy1, hy2⟩
    rcases hy2 with hy | hy
    · exact hlow y hy hy1
    · exact hup y hy

def h2q3k3PartF (c : ℕ) (hTop : ∀ (A : H2Q3K3Addr) (P : Program),
    P[A.top]? = some (h2q3k3TopBody A.entry A.sched) → H2Q3K3LeafOK A P →
    H2Q3K3EntrySpec A P → H2Q3K3TopSpec c A P) :
    H2Q3KPart 1 (fun A _ => A.szeta) (fun _ _ => True) (H2Q3KSzetaSpec c) where
  lib A := h2q3k3Lib (A.szeta-12)
  len := 13
  hlen _ := by simp [h2q3k3Lib, h2q3k3Leaves]
  ent := ![12]
  spec A P base hown hinst _ := by
    have hA : A.szeta = base+12 := by simpa using hown 0
    have hb : A.szeta-12 = base := by omega
    rw [hb] at hinst
    obtain ⟨hL, hS, hE, hT⟩ := h2q3k3_installed hinst
    have gS := h2Q3K3_sweep_done _ P hS hL
    have gE := h2Q3K3_entry_done _ P hE hL gS
    exact (hTop _ P hT hL gE).2 A (by simp [h2q3k3Addr, hA])

theorem h2Q3K_k2_links_done : stub_pi% @h2Q3K_k2_links.stmt := by
  intro Q ps
  obtain ⟨c, hB⟩ := h2Q3K2_body_done Q ps
  exact ⟨c, ⟨h2q3k2PartF Q ps c hB⟩⟩

theorem h2Q3K_k3_szeta_done : stub_pi% @h2Q3K_k3_szeta.stmt := by
  obtain ⟨c, hTop⟩ := h2Q3K3_top_done
  exact ⟨c, ⟨h2q3k3PartF c hTop⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood`

`h2Q3K1a2_lGood_done`. The body (`GoodLib`..`GoodRun`) runs under the limits `⟨word, scr+goodScr,
depth⟩`, where nothing can be written at or above `scr+goodScr`; restricting those limits
(`h2Q3K_imeets_restrict_final`) gives the upper frame.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- The `lGood` helper. -/
def h2q3k1alGood : H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec 1000000) where
  lib A := h2q3k1lgLib A.a3
  len := 35
  hlen _ := h2q3k1lgLib_length _
  ent := ![0]
  spec A P base hown hinst _ := by
    have hA : A.a3 = base := by simpa using hown 0
    subst hA
    intro lim d M k lc scr mem live hStd hd hw hG hlc hsc
    have hS' : Std (h2Q3KLim lim (scr+h2q3k1a2GoodScr (M+k))) :=
      ⟨le_trans (by exact_mod_cast hsc) hStd.space_le, hStd.const_le⟩
    have hrun := h2q3k1lg_run (lim := h2Q3KLim lim (scr+h2q3k1a2GoodScr (M+k))) (P := P)
      (d := d) (b := A.a3) (M := M) (k := k) (lc := lc) (scr := scr) (mem := mem) (live := live)
      hinst hS' hd rfl hw hG (by omega)
    refine (h2Q3K_imeets_restrict_final hsc hrun).mono le_rfl ?_
    rintro _ μ' r' ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨h1, h2, h5, h3, h4⟩

theorem h2q3k1al_lGood : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a3) (H2Q3K1a2LGoodSpec c)) :=
  ⟨1000000, ⟨h2q3k1alGood⟩⟩

theorem h2q3k1al_lGood_done : stub_pi% @h2Q3K1a2_lGood.stmt := h2q3k1al_lGood


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (code)

Library at `b`: `[top, ceil, choose]` (length 3). The helpers `lTab`, `lPass`, `lGood` live at
`a1, a2, a3`. Registers: `0 r₀, 1 oc, 2 M, 3 L, 4 k, 5 S, 6 S+8, 7 (S+8)², 8 lc, 9 cap, 10 cnt,
11 w, 12 tab1, 13 act1, 14 ctx1, 15 len1, 16 act2, 17 ctx2, 18 len2, 19 dst2, 20 ret`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- `⌈10.107·M⌉`. -/
def h2q3k1ltCeil (M : ℕ) : ℕ := (10107*M+999)/1000

def h2q3k1ltPre (b : ℕ) : List Sm :=
  [.ld 2 (v 0 +' k 7), .call (b+1) [v 2] 3, .set 4 (v 3 -' v 2), .set 5 (v 3 +' v 3),
   .set 6 (v 5 +' k 8), .set 7 (v 6 *' v 6), .set 8 (v 1 +' (k 16 *' v 7)),
   .call (b+2) [v 3, v 2] 9, .ld 10 (v 0 +' k 6),
   .set 11 (v 8 +' v 5 *' v 5 +' v 10 +' v 10 +' v 10),
   .set 12 (v 11 +' (v 3 *' v 3)), .set 13 (v 12 +' (v 9 *' v 3)), .set 14 (v 13 +' v 9),
   .set 15 (v 3 *' v 3 +' v 9 *' v 3 +' v 9 +' k 7 +' v 2 +' v 2 +' v 2 *' v 2),
   .set 16 (v 11 +' (v 9 *' v 3)), .set 17 (v 16 +' v 9),
   .set 18 (v 9 *' v 3 +' v 9 +' k 7 +' v 2 +' v 2 +' v 2 *' v 2),
   .set 19 (v 8 +' (v 2 *' v 3)), .set 21 (k 0), .set 22 (k 1)]

def h2q3k1ltC1 (a1 : ℕ) : Stmt := .call a1 ([2, 3, 11, 15, 12, 11, 13, 14, 21].map v) 20
def h2q3k1ltC2 (a2 : ℕ) : Stmt := .call a2 ([2, 3, 9, 12, 13, 21, 21, 8, 14].map v) 20
def h2q3k1ltC3 (a1 : ℕ) : Stmt := .call a1 ([2, 3, 11, 18, 11, 8, 16, 17, 22].map v) 20
def h2q3k1ltC4 (a2 : ℕ) : Stmt := .call a2 ([4, 3, 9, 11, 16, 22, 22, 19, 17].map v) 20
def h2q3k1ltC5 (a3 : ℕ) : Stmt := .call a3 ([2, 4, 8, 11].map v) 20

def h2q3k1ltBody (b a1 a2 a3 : ℕ) : Stmt :=
  smStmt (h2q3k1ltPre b) ;; (h2q3k1ltC1 a1 ;; (h2q3k1ltC2 a2 ;; (h2q3k1ltC3 a1 ;;
    (h2q3k1ltC4 a2 ;; (h2q3k1ltC5 a3 ;; .skip)))))

def h2q3k1ltLib (b a1 a2 a3 : ℕ) : Program := [h2q3k1ltBody b a1 a2 a3, pcCeilBody, pcChooseBody]


/-- The oracles of the register calls (ceil, choose). -/
def h2q3k1ltE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
    (vals.getD 0 0).choose (vals.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60

/-- The layout numbers. -/
def h2q3k1ltLc (oc L : ℕ) : ℕ := oc+16*((L+L+8)*(L+L+8))
def h2q3k1ltW (oc L cnt : ℕ) : ℕ := h2q3k1ltLc oc L+(L+L)*(L+L)+cnt+cnt+cnt

theorem h2q3k1ltE_O (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1ltE b).O p vals μ = if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
    (vals.getD 0 0).choose (vals.getD 1 0) := rfl
theorem h2q3k1ltE_Mf (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1ltE b).Mf p vals μ = μ := rfl
theorem h2q3k1ltE_Rf (b p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1ltE b).Rf p vals r = r := rfl
theorem h2q3k1ltE_Tc (b p : ℕ) (vals : List ℕ) :
    (h2q3k1ltE b).Tc p vals = if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60 := rfl

/-- The registers after the prefix. -/
theorem h2q3k1lt_pre_run (b r₀ oc M cnt : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hM : μ (r₀+7) = M)
    (hc : μ (r₀+6) = cnt) :
    let L := h2q3k1ltCeil M
    let s := smRun (h2q3k1ltE b) (h2q3k1ltPre b) (m3init [r₀, oc] μ r)
    s.ρ 0 = r₀ ∧ s.ρ 1 = oc ∧ s.ρ 2 = M ∧ s.ρ 3 = L ∧ s.ρ 4 = L-M ∧ s.ρ 8 = h2q3k1ltLc oc L ∧
    s.ρ 9 = L.choose M ∧ s.ρ 10 = cnt ∧ s.ρ 11 = h2q3k1ltW oc L cnt ∧
    s.ρ 12 = h2q3k1ltW oc L cnt+L*L ∧
    s.ρ 13 = h2q3k1ltW oc L cnt+L*L+L.choose M*L ∧
    s.ρ 14 = h2q3k1ltW oc L cnt+L*L+L.choose M*L+L.choose M ∧
    s.ρ 15 = L*L+L.choose M*L+L.choose M+7+M+M+M*M ∧
    s.ρ 16 = h2q3k1ltW oc L cnt+L.choose M*L ∧
    s.ρ 17 = h2q3k1ltW oc L cnt+L.choose M*L+L.choose M ∧
    s.ρ 18 = L.choose M*L+L.choose M+7+M+M+M*M ∧
    s.ρ 19 = h2q3k1ltLc oc L+M*L ∧ s.ρ 21 = 0 ∧ s.ρ 22 = 1 ∧ s.μ = μ ∧ s.r = r := by
  intro L s
  simp [s, L, h2q3k1ltPre, smRun, Sm.step, slEv, m3init, h2q3k1ltE_O, h2q3k1ltE_Mf,
    h2q3k1ltE_Rf, hM, hc, h2q3k1ltW, h2q3k1ltLc]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the prefix: callees, safety, cost)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1lt_wb (L : ℕ) :
    2^L*(L+2)+L+2 ≤ 2^(20*L+16) ∧ 20000*(L+1) ≤ 2^(20*L+16) := by
  have hX : L < 2^L := Nat.lt_two_pow_self
  have hX1 : 1 ≤ 2^L := Nat.one_le_two_pow
  have e : 2^(20*L+16) = (2^L)^20*65536 := by rw [pow_add, pow_mul']; norm_num [pow_mul]
  have h2 : (2^L)^2 ≤ (2^L)^20 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h3 : (2^L)^2 = 2^L*2^L := by ring
  rw [e]
  constructor <;> nlinarith [Nat.zero_le (2^L*L)]

theorem h2q3k1lt_ceil_eq (M : ℕ) : ∀ j, j < h2q3k1ltCeil M ↔ 1000*j < 10107*M := by
  intro j
  unfold h2q3k1ltCeil
  omega

theorem h2q3k1lt_ceil {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some pcCeilBody)
    (M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hB : ((20000*(h2q3k1ltCeil M+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(M : ℤ)] μ r (10*h2q3k1ltCeil M+20)
      (fun ret μ' r' => ret = ((h2q3k1ltCeil M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hl : 1000*h2q3k1ltCeil M ≤ 10107*M+999 := by unfold h2q3k1ltCeil; omega
  have hl2 : 10107*M ≤ 1000*h2q3k1ltCeil M := by unfold h2q3k1ltCeil; omega
  have hM : Meets lim P p d [(M : ℤ)] μ (10*h2q3k1ltCeil M+20)
      (fun ret out => ret = ((h2q3k1ltCeil M : ℕ) : ℤ) ∧ out = μ) :=
    Meets.of_body hp (pcCeil_ends hB (h2q3k1lt_ceil_eq M) (by omega) (by omega) (by omega))
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩)
  intro body out t hb he
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p body hp; simp at hp) (by decide) r
  exact ⟨r', h, h.keeps⟩

theorem h2q3k1lt_pre_ok {lim : Limits} {P : Program} {d : ℕ} (b r₀ oc M cnt L : ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth) (hL : L = h2q3k1ltCeil M)
    (hw : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt)
    (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ r) (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ r) (hs7 : r₀+7 < lim.space)
    (hs6 : r₀+6 < lim.space)
    (hRoom : h2q3k1ltW oc L cnt+(L*L+L.choose M*L+L.choose M+7+M+M+M*M) ≤ lim.space)
    (h1 : P[b+1]? = some pcCeilBody) (h2 : P[b+2]? = some pcChooseBody) :
    smOk (h2q3k1ltE b) lim P d lim.space (h2q3k1ltPre b) (m3init [r₀, oc] μ r) := by
  have hSQ : 64 ≤ (L+L+8)*(L+L+8) := by nlinarith
  have hML : M ≤ L := by rw [hL]; unfold h2q3k1ltCeil; omega
  have hC : L.choose M ≤ 2^L := Nat.choose_le_two_pow _ _
  have hW : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨hwb1, hwb2⟩ := h2q3k1lt_wb L
  unfold h2q3k1ltW h2q3k1ltLc at hRoom
  simp [h2q3k1ltPre, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1ltE_O, h2q3k1ltE_Mf, h2q3k1ltE_Rf, hM, hc, ← hL]
  have hLL : (L+L)*(L+L) = 4*(L*L) := by ring
  have hLs : L ≤ L*L := Nat.le_mul_self L
  have hMM : M*M ≤ L*L := Nat.mul_le_mul hML hML
  have hML2 : M*L ≤ L*L := Nat.mul_le_mul_right _ hML
  have hB : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word := hw
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0 hr
    refine (h2q3k1lt_ceil h1 M μ r0 (le_trans (by exact_mod_cast hwb2.trans_eq' (by rw [← hL])) hB)).mono
      (by simp [h2q3k1ltE_Tc, ← hL]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by rw [← hL] at a; exact a, b, hr.trans c⟩
  · intro r0 hr
    refine (h2q3k1lg_choose h2 L M _ hML _ r0 hB hwb1).mono (by simp [h2q3k1ltE_Tc]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by push_cast at a; exact a, b, hr.trans c⟩

theorem h2q3k1lt_pre_cost (b r₀ oc M cnt L : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hL : L = h2q3k1ltCeil M)
    (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt) :
    smCost (h2q3k1ltE b) (h2q3k1ltPre b) (m3init [r₀, oc] μ r) ≤
      400+10*L+M*(20*2^L+80) := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1ltPre, Sm.step, slEv, m3init, h2q3k1ltE_Tc, h2q3k1ltE_O,
    h2q3k1ltE_Mf, h2q3k1ltE_Rf, hM, hc, ← hL, Function.update_apply]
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
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the locator math)

The subset table and the survivor flags are rows and flags of the enumeration `e` of the
`M`-subsets of `[M+k]` (the visitor order); the two greedy passes over `e` give `Γ.1` and `Γ.2`
(`pcΓ_fst_eq_pass`, `pcΓ_snd_eq_pass`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The enumeration of the `M`-subsets (the visitor order). -/
def h2q3k1ltEn (M k : ℕ) : Fin ((M+k).choose M) → Finset (Fin (M+k)) :=
  fun j => (selectorGoodLocatorRank M k j).val

theorem h2q3k1lt_card (M k : ℕ) (i : Fin ((M+k).choose M)) : (h2q3k1ltEn M k i).card = M :=
  (selectorGoodLocatorRank M k i).property

theorem h2q3k1lt_inj (M k : ℕ) : Function.Injective (h2q3k1ltEn M k) :=
  fun a b hab => (selectorGoodLocatorRank M k).injective (Subtype.ext hab)

theorem h2q3k1lt_row (M k : ℕ) (i : Fin ((M+k).choose M)) (q : Fin (M+k)) :
    locRow (Nat.le_add_right M k) i.val q.val = if q ∈ h2q3k1ltEn M k i then 1 else 0 := by
  have hm := selectorGoodLocatorRank_mem (Nat.le_add_right M k) i.isLt q
  unfold locRow
  by_cases hq : q ∈ h2q3k1ltEn M k i
  · rw [if_pos hq, if_pos (hm.mp hq)]
  · rw [if_neg hq, if_neg (fun h => hq (hm.mpr h))]

theorem h2q3k1lt_tab {M k tab : ℕ} {μ : ℕ → ℤ}
    (h : ∀ i < (M+k).choose M, ∀ q < M+k, μ (tab+i*(M+k)+q) = locRow (Nat.le_add_right M k) i q) :
    TabHolds μ tab (h2q3k1ltEn M k) := by
  intro i q
  rw [h i.val i.isLt q.val q.isLt]
  exact h2q3k1lt_row M k i q

theorem h2q3k1lt_act (M k : ℕ) (i : Fin ((M+k).choose M)) :
    locActAt true (deterministicBinaryLocatorMatrices M k Finset.univ).1 (Nat.le_add_right M k) i.val =
      if locSurvivor M k (deterministicBinaryLocatorMatrices M k Finset.univ).1
        (h2q3k1ltEn M k i) = true then 1 else 0 := by
  have hs := locSurvivor_iff i.isLt (deterministicBinaryLocatorMatrices M k Finset.univ).1
  simp only [locActAt, locActVal, ↓reduceIte]
  change _ = if locSurvivor M k (deterministicBinaryLocatorMatrices M k Finset.univ).1
    (selectorGoodLocatorRank M k ⟨i.val, i.isLt⟩).val = true then 1 else 0
  by_cases hd : ((deterministicBinaryLocatorMatrices M k Finset.univ).1.submatrix id
      (fun t : Fin M => (⟨locCo (Nat.le_add_right M k) i.val t,
        locCo_lt _ i.val t t.isLt⟩ : Fin (M+k)))).det = 0
  · rw [if_pos hd, if_neg (fun h => hs.mp h hd)]
  · rw [if_neg hd, if_pos (hs.mpr hd)]

theorem h2q3k1lt_act' {M k act : ℕ} {μ : ℕ → ℤ}
    (h : ∀ i < (M+k).choose M, μ (act+i) =
      locActAt true (deterministicBinaryLocatorMatrices M k Finset.univ).1 (Nat.le_add_right M k) i) :
    ∀ i : Fin ((M+k).choose M), μ (act+i.val) = if locSurvivor M k
      (deterministicBinaryLocatorMatrices M k Finset.univ).1 (h2q3k1ltEn M k i) then 1 else 0 := by
  intro i
  rw [h i.val i.isLt]
  exact h2q3k1lt_act M k i

/-- The first pass writes `Γ.1`. -/
theorem h2q3k1lt_fst {M k dst : ℕ} {μ : ℕ → ℤ}
    (h : ∀ (i : Fin M) (q : Fin (M+k)), μ (dst+i.val*(M+k)+q.val) =
      (((locPassMatrix M (M+k) ((M+k).choose M) (locPassSubsets (h2q3k1ltEn M k) false)
        (fun _ => true)) i q).val : ℤ)) :
    ∀ (i : Fin M) (q : Fin (M+k)), μ (dst+i.val*(M+k)+q.val) =
      (((deterministicBinaryLocatorMatrices M k Finset.univ).1 i q).val : ℤ) := by
  intro i q
  rw [h i q]
  have hΓ := pcΓ_fst_eq_pass M k (h2q3k1ltEn M k) (h2q3k1lt_card M k) (h2q3k1lt_inj M k)
  have hS : locPassSubsets (h2q3k1ltEn M k) false = h2q3k1ltEn M k := by
    funext i; simp [locPassSubsets]
  rw [hS, hΓ]

/-- The second pass writes `Γ.2`. -/
theorem h2q3k1lt_snd {M k dst : ℕ} {μ : ℕ → ℤ}
    (h : ∀ (i : Fin k) (q : Fin (M+k)), μ (dst+i.val*(M+k)+q.val) =
      (((locPassMatrix k (M+k) ((M+k).choose M) (locPassSubsets (h2q3k1ltEn M k) true)
        (fun i => locSurvivor M k (deterministicBinaryLocatorMatrices M k Finset.univ).1
          (h2q3k1ltEn M k i))) i q).val : ℤ)) :
    ∀ (i : Fin k) (q : Fin (M+k)), μ (dst+i.val*(M+k)+q.val) =
      (((deterministicBinaryLocatorMatrices M k Finset.univ).2 i q).val : ℤ) := by
  intro i q
  rw [h i q]
  have hΓ := pcΓ_snd_eq_pass M k (h2q3k1ltEn M k) (h2q3k1lt_card M k) (h2q3k1lt_inj M k)
  have hS : locPassSubsets (h2q3k1ltEn M k) true = fun i => (h2q3k1ltEn M k i)ᶜ := by
    funext i; simp [locPassSubsets]
  rw [hS, hΓ]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P1 (`rank`): the pure recursion of `h2Q3RankCode`
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2Q3S_code_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2Q3WordCode (Fin.cons l w : Word (n+1)) = h2QLetter l + 5 * h2Q3WordCode w := by
  unfold h2Q3WordCode
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_succ]; ring

theorem h2Q3S_getElem?_flatMap_blocks {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (hf : ∀ x ∈ l, (f x).length = b) (d s : ℕ) (hd : d < l.length) (hs : s < b) :
    (l.flatMap f)[d*b+s]? = (f l[d])[s]? := by
  induction l generalizing d with
  | nil => simp at hd
  | cons a t ih =>
    have hfa : (f a).length = b := hf a (by simp)
    rw [List.flatMap_cons]
    cases d with
    | zero =>
      simp only [zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ d =>
      have : (d+1)*b+s = (f a).length + (d*b+s) := by rw [hfa]; ring
      rw [this, List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ]
      exact ih (fun x hx => hf x (by simp [hx])) d (by simpa using hd)

/-- The `k`-th word of `allWords (m+1)`. -/
theorem h2Q3S_allWords_getD (m d s : ℕ) (hd : d < 5) (hs : s < 5^m) :
    (allWords (m+1)).getD (d*5^m+s) (fun _ => none) =
      (Fin.cons (ltrs.getD d none) ((allWords m).getD s (fun _ => none)) : Word (m+1)) := by
  have hl : ∀ l ∈ ltrs, ((allWords m).map fun w => (Fin.cons l w : Word (m+1))).length = 5^m := by
    intro l _; simp [length_allWords]
  have := h2Q3S_getElem?_flatMap_blocks ltrs (fun l => (allWords m).map fun w =>
    (Fin.cons l w : Word (m+1))) (5^m) hl d s (by simp [ltrs]; omega) hs
  have hA : allWords (m+1) = ltrs.flatMap (fun l => (allWords m).map fun w =>
    (Fin.cons l w : Word (m+1))) := rfl
  rw [List.getD_eq_getElem?_getD, hA, this]
  have hs' : s < (allWords m).length := by rw [length_allWords]; exact hs
  have hd' : d < ltrs.length := by simp [ltrs]; omega
  rw [List.getElem?_map, List.getElem?_eq_getElem hs', List.getD_eq_getElem?_getD (l := allWords m),
    List.getElem?_eq_getElem hs', List.getD_eq_getElem?_getD (l := ltrs),
    List.getElem?_eq_getElem hd']
  rfl

theorem h2Q3S_rank_succ (m κ : ℕ) (hκ : κ < 5^(m+1)) :
    h2Q3RankCode (m+1) κ =
      h2QLetter (ltrs.getD (κ/5^m) none) + 5 * h2Q3RankCode m (κ % 5^m) := by
  have hpos : 0 < 5^m := by positivity
  have hd : κ/5^m < 5 := by
    rw [Nat.div_lt_iff_lt_mul hpos]; rw [pow_succ] at hκ; omega
  have hs : κ % 5^m < 5^m := Nat.mod_lt _ hpos
  have hk : κ = κ/5^m * 5^m + κ % 5^m := by
    have := Nat.div_add_mod κ (5^m); rw [mul_comm] at this; omega
  unfold h2Q3RankCode
  conv_lhs => rw [hk]
  rw [h2Q3S_allWords_getD m _ _ hd hs, h2Q3S_code_cons]

theorem h2Q3S_rank_zero (k : ℕ) : h2Q3RankCode 0 k = 0 := by
  unfold h2Q3RankCode h2Q3WordCode; simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P1 (`rank`): program and round

Frame `[n, k, T, i, t, pw, code, x, d, rd]`. `T = 5^n`; `t_j = (k mod 5^(n-j))·5^j`; digit
`d_j = ⌊5 t_j / T⌋`; `t_{j+1} = 5 t_j - d_j T`; `code += rd(d_j)·5^j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sDigitIte (e : ℕ) : Stmt := .ite (v 7 <' v 2 *' k e) .skip (.set 8 (k e))

def h2q3sDigits : Stmt :=
  .set 8 (k 0) ;; h2q3sDigitIte 1 ;; h2q3sDigitIte 2 ;; h2q3sDigitIte 3 ;; h2q3sDigitIte 4

def h2q3sRankRound : Stmt :=
  .set 7 (v 4 *' k 5) ;; h2q3sDigits ;;
  .set 4 (v 7 -' v 8 *' v 2) ;;
  .set 9 (v 8) ;;
  .ite (v 8 =' k 2) (.set 9 (k 3)) (.ite (v 8 =' k 3) (.set 9 (k 2)) .skip) ;;
  .set 6 (v 6 +' v 9 *' v 5) ;;
  .set 5 (v 5 *' k 5)

def h2q3sRankBody : Stmt :=
  .set 2 (k 1) ;; Stmt.for 3 (v 0) (.set 2 (v 2 *' k 5)) ;;
  .set 4 (v 1) ;; .set 5 (k 1) ;; .set 6 (k 0) ;;
  Stmt.for 3 (v 0) h2q3sRankRound ;;
  .set 0 (v 6)

/-- The recoding of a digit (`ltrs` order to `h2QLetter`). -/
def h2q3sRec (d : ℕ) : ℕ := if d = 2 then 3 else if d = 3 then 2 else d

theorem h2q3sRec_eq (d : ℕ) (hd : d < 5) : h2q3sRec d = h2QLetter (ltrs.getD d none) := by
  interval_cases d <;> simp [h2q3sRec, ltrs, h2QLetter]

theorem h2q3sRec_le (d : ℕ) (hd : d < 5) : h2q3sRec d ≤ 4 := by
  interval_cases d <;> simp [h2q3sRec]

theorem h2q3s_digit (x T : ℕ) (hT : 0 < T) (hx : x < 5*T) :
    (if x < 4*T then (if x < 3*T then (if x < 2*T then (if x < 1*T then 0 else 1) else 2) else 3)
      else 4) = x/T := by
  have h1 : x/T*T ≤ x := Nat.div_mul_le_self x T
  have h2 : x < (x/T+1)*T := by
    nlinarith [Nat.div_add_mod x T, Nat.mod_lt x hT]
  have h3 : x/T < 5 := by
    rw [Nat.div_lt_iff_lt_mul hT]; omega
  generalize x/T = d at *
  interval_cases d <;> split_ifs <;> omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sDigitIte_iends {σ : State} {r : Set ℤ} {e T x : ℕ} (hS : Std lim) (he : e ≤ 4)
    (h2 : σ.loc 2 = T) (h7 : σ.loc 7 = x) (hw : ((e*T : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3sDigitIte e) σ r 8 fun σ' r' =>
      σ'.loc 8 = (if x < e*T then σ.loc 8 else (e : ℤ)) ∧ (∀ y, y ≠ 8 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have heT : (e : ℤ) ≤ lim.word := by omega
  have hsafe : (v 7 <' v 2 *' k e).Safe lim σ := by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, h2]
    refine ⟨trivial, trivial, heT, ?_⟩
    rw [abs_le]; push_cast at hw; constructor <;> nlinarith [Int.natCast_nonneg T]
  unfold h2q3sDigitIte
  refine IEnds.ite hsafe ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost])
  · intro hc
    have : x < e*T := by
      have : (x : ℤ) < (e : ℤ) * T := by simpa [Cond.Holds, Expr.val, Op.eval, h2, h7, mul_comm] using hc
      exact_mod_cast this
    exact IEnds.skip ⟨by simp [this], fun _ _ => rfl, rfl, rfl⟩
  · intro hc
    have : ¬ x < e*T := by
      intro h
      apply hc
      simp only [Cond.Holds, Expr.val, Op.eval, h2, h7]
      exact_mod_cast (by nlinarith : (x : ℤ) < (T : ℤ) * e)
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [this, Expr.val], fun y hy => ?_, rfl, rfl⟩
    simp [Function.update_apply, hy]

theorem h2q3sDigits_iends {σ : State} {r : Set ℤ} {T x : ℕ} (hS : Std lim) (hT0 : 0 < T)
    (hx : x < 5*T) (h2 : σ.loc 2 = T) (h7 : σ.loc 7 = x) (hw : ((5*T : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3sDigits σ r 40 fun σ' r' =>
      σ'.loc 8 = ((x/T : ℕ) : ℤ) ∧ (∀ y, y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3sDigits
  have hw' : ∀ e, e ≤ 4 → ((e*T : ℕ) : ℤ) ≤ lim.word := fun e he =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_right T (by omega : e ≤ 5)) hw
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  set σ0 : State := ⟨Function.update σ.loc 8 0, σ.mem⟩ with hσ0
  have a2 : σ0.loc 2 = T := by simp [hσ0, h2]
  have a7 : σ0.loc 7 = x := by simp [hσ0, h7]
  refine IEnds.seq 8 (h2q3sDigitIte_iends (e := 1) hS (by omega) a2 a7 (hw' 1 (by omega))) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨d1, k1, m1, rfl⟩
  have b2 : σ1.loc 2 = T := by rw [k1 2 (by omega), a2]
  have b7 : σ1.loc 7 = x := by rw [k1 7 (by omega), a7]
  refine IEnds.seq 8 (h2q3sDigitIte_iends (e := 2) hS (by omega) b2 b7 (hw' 2 (by omega))) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨d2, k2, m2, rfl⟩
  have c2 : σ2.loc 2 = T := by rw [k2 2 (by omega), b2]
  have c7 : σ2.loc 7 = x := by rw [k2 7 (by omega), b7]
  refine IEnds.seq 8 (h2q3sDigitIte_iends (e := 3) hS (by omega) c2 c7 (hw' 3 (by omega))) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ3 r3 ⟨d3, k3, m3, rfl⟩
  have e2 : σ3.loc 2 = T := by rw [k3 2 (by omega), c2]
  have e7 : σ3.loc 7 = x := by rw [k3 7 (by omega), c7]
  refine (h2q3sDigitIte_iends (e := 4) hS (by omega) e2 e7 (hw' 4 (by omega))).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ4 r4 ⟨d4, k4, m4, rfl⟩
  refine ⟨?_, fun y hy => ?_, ?_, rfl⟩
  · rw [d4, d3, d2, d1]
    have := h2q3s_digit x T hT0 hx
    have h0 : σ0.loc 8 = 0 := by simp [hσ0]
    rw [h0, ← this]
    split_ifs <;> simp
  · rw [k4 y hy, k3 y hy, k2 y hy, k1 y hy]; simp [hσ0, Function.update_apply, hy]
  · rw [m4, m3, m2, m1]

theorem h2q3sRecIte_iends {σ : State} {r : Set ℤ} {dg : ℕ} (hS : Std lim) (h8 : σ.loc 8 = dg)
    (h9 : σ.loc 9 = dg) :
    IEnds lim P d (.ite (v 8 =' k 2) (.set 9 (k 3)) (.ite (v 8 =' k 3) (.set 9 (k 2)) .skip))
      σ r 10 fun σ' r' =>
      σ'.loc 9 = ((h2q3sRec dg : ℕ) : ℤ) ∧ (∀ y, y ≠ 9 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hd : dg = 2 := by
      have := hc; simp [Cond.Holds, Expr.val, h8] at this; exact_mod_cast this
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Expr.val, h2q3sRec, hd], fun y hy => ?_, rfl, rfl⟩
    simp [Function.update_apply, hy]
  · intro hc
    have hd : dg ≠ 2 := by
      intro h; apply hc; simp [Cond.Holds, Expr.val, h8, h]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hc2
      have hd3 : dg = 3 := by
        have := hc2; simp [Cond.Holds, Expr.val, h8] at this; exact_mod_cast this
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨by simp [Expr.val, h2q3sRec, hd3], fun y hy => ?_, rfl, rfl⟩
      simp [Function.update_apply, hy]
    · intro hc2
      have hd3 : dg ≠ 3 := by
        intro h; apply hc2; simp [Cond.Holds, Expr.val, h8, h]
      exact IEnds.skip ⟨by simp [h2q3sRec, hd, hd3, h9], fun _ _ => rfl, rfl, rfl⟩


theorem h2q3sRankRound_iends {σ : State} {r : Set ℤ} {t pw c T : ℕ} (hS : Std lim)
    (ht : t < T) (hpw : 5*pw ≤ T) (hc : c < pw) (hw : ((5*T : ℕ) : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = T) (l4 : σ.loc 4 = t) (l5 : σ.loc 5 = pw) (l6 : σ.loc 6 = c) :
    IEnds lim P d h2q3sRankRound σ r 80 fun σ' r' =>
      σ'.loc 4 = ((5*t - (5*t/T)*T : ℕ) : ℤ) ∧ σ'.loc 5 = ((5*pw : ℕ) : ℤ) ∧
      σ'.loc 6 = ((c + h2q3sRec (5*t/T) * pw : ℕ) : ℤ) ∧
      (∀ y, (y < 4 ∨ 10 ≤ y) → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hT0 : 0 < T := by omega
  have hx : 5*t < 5*T := by omega
  have hdl : 5*t/T < 5 := by rw [Nat.div_lt_iff_lt_mul hT0]; omega
  have hdT : 5*t/T*T ≤ 5*t := Nat.div_mul_le_self _ _
  have hrec := h2q3sRec_le _ hdl
  have hw5 : ((5*t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 5*t ≤ 5*T)) hw
  unfold h2q3sRankRound
  refine IEnds.setAtThen' ((5*t : ℕ) : ℤ) (by simp [Expr.Safe, Expr.val, l4]; omega)
    (by simp [Expr.val, l4]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : State, σ0 = ⟨Function.update σ.loc 7 ((5*t : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← hσ0]
  have a2 : σ0.loc 2 = T := by simp [hσ0, l2]
  have a7 : σ0.loc 7 = ((5*t : ℕ) : ℤ) := by simp [hσ0]
  refine IEnds.seq 40 (h2q3sDigits_iends hS hT0 hx a2 a7 hw) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨d8, k1, m1, rfl⟩
  have b2 : σ1.loc 2 = T := by rw [k1 2 (by omega), a2]
  have b4 : σ1.loc 4 = t := by rw [k1 4 (by omega)]; simp [hσ0, l4]
  have b5 : σ1.loc 5 = pw := by rw [k1 5 (by omega)]; simp [hσ0, l5]
  have b6 : σ1.loc 6 = c := by rw [k1 6 (by omega)]; simp [hσ0, l6]
  have b7 : σ1.loc 7 = ((5*t : ℕ) : ℤ) := by rw [k1 7 (by omega), a7]
  have hprod : σ1.loc 8 * σ1.loc 2 = ((5*t/T*T : ℕ) : ℤ) := by rw [d8, b2]; push_cast; ring
  have hDT : 5*t/T*T ≤ 5*T := by omega
  have hDw : ((5*t/T*T : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hDT) hw
  refine IEnds.setAtThen' ((5*t - 5*t/T*T : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, b7, hprod]
    have hdT' : ((5*t/T*T : ℕ) : ℤ) ≤ ((5*t : ℕ) : ℤ) := by exact_mod_cast hdT
    refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hDw
    · rw [abs_of_nonneg (by omega)]; omega
  · simp only [Expr.val, Op.eval, b7, hprod]; rw [Nat.cast_sub hdT]
  obtain ⟨σ2, hσ2⟩ : ∃ σ2 : State, σ2 = ⟨Function.update σ1.loc 4 ((5*t - 5*t/T*T : ℕ) : ℤ),
    σ1.mem⟩ := ⟨_, rfl⟩
  rw [← hσ2]
  have c8 : σ2.loc 8 = ((5*t/T : ℕ) : ℤ) := by simp [hσ2, d8]
  refine IEnds.setAtThen' ((5*t/T : ℕ) : ℤ) (by simp [Expr.Safe, c8])
    (by simp [Expr.val, c8]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ3, hσ3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 9 ((5*t/T : ℕ) : ℤ),
    σ2.mem⟩ := ⟨_, rfl⟩
  rw [← hσ3]
  have e8 : σ3.loc 8 = ((5*t/T : ℕ) : ℤ) := by simp [hσ3, c8]
  have e9 : σ3.loc 9 = ((5*t/T : ℕ) : ℤ) := by simp [hσ3]
  have e5 : σ3.loc 5 = pw := by simp [hσ3, hσ2, b5]
  have e6 : σ3.loc 6 = c := by simp [hσ3, hσ2, b6]
  have e4 : σ3.loc 4 = ((5*t - 5*t/T*T : ℕ) : ℤ) := by simp [hσ3, hσ2]
  have b2' : σ3.loc 2 = T := by simp [hσ3, hσ2, b2]
  refine IEnds.seq 10 (h2q3sRecIte_iends hS e8 e9) ?_ (by simp only [Expr.cost]; omega)
  rintro σ4 r4 ⟨f9, k4, m4, rfl⟩
  have g5 : σ4.loc 5 = pw := by rw [k4 5 (by omega), e5]
  have g6 : σ4.loc 6 = c := by rw [k4 6 (by omega), e6]
  have g4 : σ4.loc 4 = ((5*t - 5*t/T*T : ℕ) : ℤ) := by rw [k4 4 (by omega), e4]
  have fr : ∀ y, (y < 4 ∨ 10 ≤ y) → σ4.loc y = σ.loc y := by
    intro y hy
    have e1 : σ3.loc y = σ1.loc y := by
      simp [hσ3, hσ2, Function.update_apply, show y ≠ 9 by omega, show y ≠ 4 by omega]
    rw [k4 y (by omega), e1, k1 y (by omega)]
    simp [hσ0, Function.update_apply, show y ≠ 7 by omega]
  have hRP : h2q3sRec (5*t/T) * pw ≤ 4*pw := Nat.mul_le_mul_right _ hrec
  have hRPw : ((h2q3sRec (5*t/T) * pw : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : h2q3sRec (5*t/T) * pw ≤ 5*T)) hw
  have hCw : ((c + h2q3sRec (5*t/T) * pw : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : c + h2q3sRec (5*t/T) * pw ≤ 5*T)) hw
  have hrp : σ4.loc 9 * σ4.loc 5 = ((h2q3sRec (5*t/T) * pw : ℕ) : ℤ) := by
    rw [f9, g5]; push_cast; ring
  refine IEnds.setAtThen' ((c + h2q3sRec (5*t/T) * pw : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, g6, hrp]
    refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hRPw
    · rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; exact hCw
  · simp only [Expr.val, Op.eval, g6, hrp]; push_cast; ring
  obtain ⟨σ5, hσ5⟩ : ∃ σ5 : State, σ5 = ⟨Function.update σ4.loc 6
    ((c + h2q3sRec (5*t/T) * pw : ℕ) : ℤ), σ4.mem⟩ := ⟨_, rfl⟩
  rw [← hσ5]
  have h5 : σ5.loc 5 = pw := by simp [hσ5, g5]
  have h5w : ((5*pw : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 5*pw ≤ 5*T)) hw
  refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, h5]; push_cast at h5w; exact ⟨by omega, by omega⟩) (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine ⟨by simp [hσ5, g4], by simp [Expr.val, Op.eval, h5]; ring, by simp [hσ5, g5], fun y hy => ?_, by simp [hσ5, m4, hσ3, hσ2, m1, hσ0], rfl⟩
  have hy5 : y ≠ 5 := by omega
  have hy6 : y ≠ 6 := by omega
  simp [hσ5, Function.update_apply, hy5, hy6, fr y hy]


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
# H2 / Q3, samples P1 (`rank`): the loops and the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- One round of the digit loop, in arithmetic. -/
theorem h2q3s_step_arith (kk m j : ℕ) :
    5*((kk % 5^(m+1))*5^j)/5^(m+1+j) = (kk % 5^(m+1))/5^m ∧
    5*((kk % 5^(m+1))*5^j) - (5*((kk % 5^(m+1))*5^j)/5^(m+1+j))*5^(m+1+j) =
      (kk % 5^m)*5^(j+1) := by
  have hp : 0 < 5^m := by positivity
  have hq : 0 < 5^(j+1) := by positivity
  have e1 : 5*((kk % 5^(m+1))*5^j) = (kk % 5^(m+1))*5^(j+1) := by ring
  have e2 : 5^(m+1+j) = 5^m*5^(j+1) := by ring
  have h1 : 5*((kk % 5^(m+1))*5^j)/5^(m+1+j) = (kk % 5^(m+1))/5^m := by
    rw [e1, e2, Nat.mul_div_mul_right _ _ hq]
  refine ⟨h1, ?_⟩
  rw [h1, e1, e2]
  have hm : kk % 5^(m+1) % 5^m = kk % 5^m := Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega))
  have := Nat.mod_add_div (kk % 5^(m+1)) (5^m)
  rw [hm] at this
  have h3 : (kk % 5^(m+1))/5^m*(5^m*5^(j+1)) = ((kk % 5^(m+1))/5^m*5^m)*5^(j+1) := by ring
  rw [h3, ← Nat.sub_mul]
  congr 1
  rw [mul_comm] at this
  omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sPow_iends {σ : State} {r : Set ℤ} {n kk : ℕ} (hS : Std lim)
    (hw : (((5^n : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = n) (l1 : σ.loc 1 = kk) (l2 : σ.loc 2 = 1) :
    IEnds lim P d (Stmt.for 3 (v 0) (.set 2 (v 2 *' k 5))) σ r (12*n+6) fun σ' r' =>
      σ'.loc 2 = ((5^n : ℕ) : ℤ) ∧ σ'.loc 0 = n ∧ σ'.loc 1 = kk ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 3) (hi := v 0)
    (fun j σ' r' => σ'.loc 0 = n ∧ σ'.loc 1 = kk ∧ σ'.loc 2 = ((5^j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      r' = r) n 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2, rfl, rfl⟩ ?_ ?_ ?_ hn
    (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, am, rfl⟩
    have h5 : (5^(j+1) : ℕ) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : (((5^(j+1) : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 2 *' k 5).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a2]
      refine ⟨trivial, by omega, ?_⟩
      have : ((5^j : ℕ) : ℤ) * ((5 : ℕ) : ℤ) = ((5^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], ?_, ?_, ?_, ?_, rfl⟩
    · simp [a0]
    · simp [a1]
    · simp [Expr.val, Op.eval, a2, pow_succ]
    · simpa using am
  · rintro σ' r' hc ⟨a0, a1, a2, am, rfl⟩
    exact ⟨a2, a0, a1, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a0, reads_reg rfl⟩

theorem h2q3sLoop2_iends {σ : State} {r : Set ℤ} {n kk : ℕ} (hS : Std lim) (hkk : kk < 5^n)
    (hw : (((5^(n+1) : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = n) (l1 : σ.loc 1 = kk) (l2 : σ.loc 2 = ((5^n : ℕ) : ℤ))
    (l4 : σ.loc 4 = kk) (l5 : σ.loc 5 = 1) (l6 : σ.loc 6 = 0) :
    IEnds lim P d (Stmt.for 3 (v 0) h2q3sRankRound) σ r (88*n+6) fun σ' r' =>
      σ'.loc 6 = ((h2Q3RankCode n kk : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  refine IEnds.for (i := 3) (hi := v 0)
    (fun j σ' r' => σ'.loc 0 = n ∧ σ'.loc 1 = kk ∧ σ'.loc 2 = ((5^n : ℕ) : ℤ) ∧
      (∃ cj : ℕ, σ'.loc 4 = (((kk % 5^(n-j))*5^j : ℕ) : ℤ) ∧ σ'.loc 5 = ((5^j : ℕ) : ℤ) ∧
        σ'.loc 6 = (cj : ℤ) ∧ cj < 5^j ∧
        cj + 5^j * h2Q3RankCode (n-j) (kk % 5^(n-j)) = h2Q3RankCode n kk) ∧
      σ'.mem = σ.mem ∧ r' = r) n 80
    ⟨by simpa using l0, by simpa using l1, l2, ⟨0, by simp [l4, Nat.mod_eq_of_lt hkk],
      by simp [l5], by simp [l6], by simp, by simp [Nat.mod_eq_of_lt hkk, h2Q3S_rank_zero]⟩,
      rfl, rfl⟩ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, ⟨cj, a4, a5, a6, hcj, hsum⟩, am, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
    have hnj : n - j = m + 1 := by omega
    have hnj' : n - (j+1) = m := by omega
    rw [hnj] at a4 hsum
    obtain ⟨hA, hB⟩ := h2q3s_step_arith kk m j
    have hTn : 5^n = 5^(m+1+j) := by rw [hm]; ring_nf
    have hκ : kk % 5^(m+1) < 5^(m+1) := Nat.mod_lt _ (by positivity)
    have ht : (kk % 5^(m+1))*5^j < 5^n := by
      have hp : 0 < 5^j := by positivity
      calc _ < 5^(m+1)*5^j := (Nat.mul_lt_mul_right hp).mpr hκ
        _ = 5^n := by rw [hTn]; ring
    have hpw : 5*5^j ≤ 5^n := by
      have : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at this; omega
    have hw5 : ((5*5^n : ℕ) : ℤ) ≤ lim.word := by rw [pow_succ] at hw; push_cast at hw ⊢; linarith
    have key := h2q3sRankRound_iends (P := P) (d := d) (σ := σ') (r := r') (t := (kk % 5^(m+1))*5^j)
      (pw := 5^j) (c := cj) (T := 5^n) hS ht hpw hcj hw5 (by simp [a2]) (by simpa using a4)
      (by simpa using a5) a6
    refine key.mono (by omega) ?_
    rintro σ'' r'' ⟨b4, b5, b6, bf, bm, rfl⟩
    have hdig : 5*((kk % 5^(m+1))*5^j)/5^n = (kk % 5^(m+1))/5^m := by rw [hTn]; exact hA
    have hrem : 5*((kk % 5^(m+1))*5^j) - (5*((kk % 5^(m+1))*5^j)/5^n)*5^n = (kk % 5^m)*5^(j+1) := by
      rw [hTn]; exact hB
    rw [hdig] at b6
    rw [hrem] at b4
    have hrs := h2Q3S_rank_succ m (kk % 5^(m+1)) hκ
    have hdl : (kk % 5^(m+1))/5^m < 5 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at hκ; omega
    have hmm : kk % 5^(m+1) % 5^m = kk % 5^m := Nat.mod_mod_of_dvd _ (pow_dvd_pow 5 (by omega))
    rw [hmm, ← h2q3sRec_eq _ hdl] at hrs
    have hrl := h2q3sRec_le _ hdl
    have hn4 : (3 : ℕ) < 4 := by omega
    refine ⟨by rw [bf 3 (by omega)]; exact hc, ?_, ?_, ?_, ⟨cj + h2q3sRec ((kk % 5^(m+1))/5^m) * 5^j, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
    · simp [bf 0 (by omega), a0]
    · simp [bf 1 (by omega), a1]
    · simp [bf 2 (by omega), a2]
    · rw [hnj']; simpa using b4
    · simpa [pow_succ, mul_comm] using b5
    · simpa using b6
    · have e := pow_succ 5 j
      have h4 := Nat.mul_le_mul_right (5^j) hrl
      omega
    · rw [hnj']
      have : 5^(j+1) * h2Q3RankCode m (kk % 5^m) = 5^j * (5 * h2Q3RankCode m (kk % 5^m)) := by ring
      rw [this]
      rw [← hsum, hrs]
      ring
    · simp [bm, am]
  · rintro σ' r' hc ⟨a0, a1, a2, ⟨cj, a4, a5, a6, hcj, hsum⟩, am, rfl⟩
    rw [Nat.sub_self, h2Q3S_rank_zero] at hsum
    refine ⟨by rw [a6]; simp at hsum; simp [hsum], am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a0, reads_reg rfl⟩


theorem h2q3sRankBody_iends {σ : State} {r : Set ℤ} {n kk : ℕ} (hS : Std lim) (hkk : kk < 5^n)
    (hw : (((5^(n+1) : ℕ)) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = n) (l1 : σ.loc 1 = kk) :
    IEnds lim P d h2q3sRankBody σ r (100*(n+1)) fun σ' r' =>
      σ'.loc 0 = ((h2Q3RankCode n kk : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h5n : 5^n ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw0 : (((5^n : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5n) hw
  have hn : (n : ℤ) ≤ lim.word := by
    have : n ≤ 5^(n+1) := le_trans (Nat.lt_pow_self (by norm_num : 1 < 5)).le h5n
    exact le_trans (by exact_mod_cast this) hw
  unfold h2q3sRankBody
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe] <;> omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (12*n+6) (h2q3sPow_iends (σ := ⟨Function.update σ.loc 2 1, σ.mem⟩) (r := r)
    (n := n) (kk := kk) hS hw0 hn (by simp [l0]) (by simp [l1]) (by simp)) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨b2, b0, b1, bm, rfl⟩
  refine IEnds.setAtThen' (kk : ℤ) (by simp [Expr.Safe] <;> omega) (by simp [Expr.val, b1])
    (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe] <;> omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe] <;> omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (88*n+6) (h2q3sLoop2_iends (σ := ⟨Function.update (Function.update (Function.update
    σ1.loc 4 kk) 5 1) 6 0, σ1.mem⟩) (r := r1) (n := n) (kk := kk) hS hkk hw hn (by simp [b0])
    (by simp [b1]) (by simp [b2]) (by simp) (by simp) (by simp)) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨c6, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe] <;> omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c6], by simp [cm, bm], rfl⟩


end

/-- The part. -/
def h2q3sRankPart : H2Q3SPart 1 (fun A _ => A.rank) (fun _ _ => True) (H2Q3SRankSpec 100) where
  lib := fun _ => [h2q3sRankBody]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst _ lim d n kk μ r hS hd hw hk
    have hA : A.rank = base := by simpa using hown 0
    have hP : P[A.rank]? = some h2q3sRankBody := by
      rw [hA]
      have := hinst 0 (by simp)
      simpa using this
    refine ⟨_, hP, ?_⟩
    refine (h2q3sRankBody_iends (P := P) (d := d) (σ := ⟨frame [(n : ℤ), (kk : ℤ)], μ⟩) (r := r)
      (n := n) (kk := kk) hS hk hw (by simp [frame]) (by simp [frame])).mono (by omega) ?_
    rintro σ' r' ⟨h0, hm, rfl⟩
    exact ⟨h0, hm, subset_rfl⟩

/-- (P1, S) Word ranks. -/
theorem h2Q3S_p1_rank_done : stub_pi% @h2Q3S_p1_rank.stmt :=
  ⟨100, ⟨h2q3sRankPart⟩⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b (predicates): digits of word codes and bits of masks
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- Digit `i` of a code. -/
def h2q3sDg (c i : ℕ) : ℕ := c / 5^i % 5

/-- Bit `i` of a mask. -/
def h2q3sBt (m i : ℕ) : ℕ := m / 2^i % 2

theorem h2q3s_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2Q3S_code_lt : ∀ {n : ℕ} (ω : Word n), h2Q3WordCode ω < 5^n
  | 0, ω => by simp [h2Q3WordCode]
  | n+1, ω => by
    have hω : ω = Fin.cons (ω 0) (Fin.tail ω) := (Fin.cons_self_tail ω).symm
    rw [hω, h2Q3S_code_cons]
    have h1 := h2q3s_letter_le (ω 0)
    have h2 := h2Q3S_code_lt (Fin.tail ω)
    rw [pow_succ]; omega

theorem h2Q3S_code_digit : ∀ {n : ℕ} (ω : Word n) (i : Fin n),
    h2q3sDg (h2Q3WordCode ω) i = h2QLetter (ω i)
  | 0, ω, i => i.elim0
  | n+1, ω, i => by
    have hω : ω = Fin.cons (ω 0) (Fin.tail ω) := (Fin.cons_self_tail ω).symm
    have h1 := h2q3s_letter_le (ω 0)
    rw [hω, h2Q3S_code_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [h2q3sDg, Fin.val_zero, pow_zero, Nat.div_one, Fin.cons_zero]
      omega
    · simp only [h2q3sDg, Fin.val_succ, Fin.cons_succ]
      have : (h2QLetter (ω 0) + 5 * h2Q3WordCode (Fin.tail ω)) / 5^(j.val+1) =
          h2Q3WordCode (Fin.tail ω) / 5^j.val := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul]
        congr 1
        omega
      rw [this]
      exact h2Q3S_code_digit (Fin.tail ω) j

theorem h2q3s_testBit_sum (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2^j).testBit i = decide (i ∈ s) := by
  have h := Equiv.apply_symm_apply Finset.equivBitIndices s
  rw [Finset.equivBitIndices_symm_apply, Finset.equivBitIndices_apply] at h
  have h2 : i ∈ (∑ j ∈ s, 2^j).bitIndices.toFinset ↔ i ∈ s := by rw [h]
  rw [List.mem_toFinset, Nat.mem_bitIndices] at h2
  by_cases hi : i ∈ s
  · simp [hi, h2.mpr hi]
  · simp only [hi, decide_false]
    cases hb : (∑ j ∈ s, 2^j).testBit i
    · rfl
    · exact absurd (h2.mp hb) hi

theorem h2q3s_mask_sum {n : ℕ} (s : Finset (Fin n)) :
    h2Q3Mask s = ∑ j ∈ s.map Fin.valEmbedding, 2^j := by
  simp [h2Q3Mask, Finset.sum_map]

theorem h2q3s_mask_bit {n : ℕ} (s : Finset (Fin n)) (i : Fin n) :
    h2q3sBt (h2Q3Mask s) i = if i ∈ s then 1 else 0 := by
  have h := h2q3s_testBit_sum (s.map Fin.valEmbedding) i
  rw [← h2q3s_mask_sum, Nat.testBit_eq_decide_div_mod_eq] at h
  have hm : i.val ∈ s.map Fin.valEmbedding ↔ i ∈ s := Finset.mem_map' Fin.valEmbedding
  unfold h2q3sBt
  by_cases hi : i ∈ s
  · simp only [hi, if_true]
    have := h
    simp [hm.mpr hi] at this
    exact this
  · simp only [hi, if_false]
    have := h
    simp [hm, hi] at this
    omega

theorem h2Q3S_mask_lt {n : ℕ} (s : Finset (Fin n)) : h2Q3Mask s < 2^n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [h2q3s_mask_sum, h2q3s_testBit_sum]
  have : i ∉ s.map Fin.valEmbedding := by
    simp only [Finset.mem_map, Fin.valEmbedding_apply, not_exists, not_and]
    intro a _ h; have := a.2; omega
  simp [this]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: digit and bit steps on scaled remainders
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Assignment with an abstract result state. -/
theorem IEnds.setSP2b {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setAtThen' z he hev hre hT (h _ (by simp) (fun y hy => by simp [Function.update_apply, hy])
    rfl)

/-- A last assignment with an abstract result state. -/
theorem IEnds.setLP2b {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      Q σ' r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set he hre hT (h _ (by simp [hev]) (fun y hy => by simp [Function.update_apply, hy]) rfl)

/-- Pure step of the digit extraction on scaled remainders (base `b`). -/
theorem h2q3s_step_gen (b kk m j : ℕ) (hb : 0 < b) :
    b*((kk % b^(m+1))*b^j)/b^(m+1+j) = (kk % b^(m+1))/b^m ∧
    b*((kk % b^(m+1))*b^j) - (b*((kk % b^(m+1))*b^j)/b^(m+1+j))*b^(m+1+j) =
      (kk % b^m)*b^(j+1) := by
  have hp : 0 < b^m := by positivity
  have hq : 0 < b^(j+1) := by positivity
  have e1 : b*((kk % b^(m+1))*b^j) = (kk % b^(m+1))*b^(j+1) := by ring
  have e2 : b^(m+1+j) = b^m*b^(j+1) := by ring
  have h1 : b*((kk % b^(m+1))*b^j)/b^(m+1+j) = (kk % b^(m+1))/b^m := by
    rw [e1, e2, Nat.mul_div_mul_right _ _ hq]
  refine ⟨h1, ?_⟩
  rw [h1, e1, e2]
  have hm : kk % b^(m+1) % b^m = kk % b^m := Nat.mod_mod_of_dvd _ (pow_dvd_pow b (by omega))
  have h4 := Nat.div_add_mod' (kk % b^(m+1)) (b^m)
  rw [hm] at h4
  have h3 : (kk % b^(m+1))/b^m*(b^m*b^(j+1)) = ((kk % b^(m+1))/b^m*b^m)*b^(j+1) := by ring
  rw [h3, ← Nat.sub_mul]
  have h5 : kk % b^(m+1) - kk % b^(m+1) / b^m * b^m = kk % b^m := by
    apply Nat.sub_eq_of_eq_add; linarith
  rw [h5]

theorem h2q3s_top_digit (b kk m : ℕ) (hb : 0 < b) :
    (kk % b^(m+1))/b^m = kk / b^m % b := by
  rw [pow_succ, Nat.mod_mul_right_div_self]

/-- One digit step: `dv := ⌊5 t / T⌋`, `tv := 5 t - dv T`. -/
def h2q3sDgStep (tv dv : ℕ) : Stmt :=
  .set 7 (v tv *' k 5) ;; h2q3sDigits ;; .set dv (v 8) ;; .set tv (v 7 -' v 8 *' v 2)

theorem h2q3sDgStep_iends {σ : State} {r : Set ℤ} {tv dv T t : ℕ} (hS : Std lim) (hT0 : 0 < T)
    (ht : t < T) (hw : ((5*T : ℕ) : ℤ) ≤ lim.word)
    (h1 : tv ≠ 2) (h2 : tv ≠ 7) (h3 : tv ≠ 8) (g1 : dv ≠ 2) (g2 : dv ≠ 7) (g3 : dv ≠ 8)
    (hne : tv ≠ dv) (l2 : σ.loc 2 = T) (lt : σ.loc tv = t) :
    IEnds lim P d (h2q3sDgStep tv dv) σ r 80 fun σ' r' =>
      σ'.loc dv = ((5*t/T : ℕ) : ℤ) ∧ σ'.loc tv = ((5*t - 5*t/T*T : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ 8 → y ≠ tv → y ≠ dv → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hx : 5*t < 5*T := by omega
  have hdT : 5*t/T*T ≤ 5*t := Nat.div_mul_le_self _ _
  have hw5 : ((5*t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 5*t ≤ 5*T)) hw
  unfold h2q3sDgStep
  refine IEnds.setSP2b ((5*t : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, lt]
    refine ⟨trivial, by omega, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw5 ⊢; linarith
  · simp [Expr.val, Op.eval, lt]; ring
  intro σ0 a7 k0 m0
  have a2 : σ0.loc 2 = T := by rw [k0 2 (by omega), l2]
  refine IEnds.seq 40 (h2q3sDigits_iends hS hT0 hx a2 a7 hw) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨d8, k1, m1, rfl⟩
  have b2 : σ1.loc 2 = T := by rw [k1 2 (by omega), a2]
  have b7 : σ1.loc 7 = ((5*t : ℕ) : ℤ) := by rw [k1 7 (by omega), a7]
  have bt : σ1.loc tv = t := by rw [k1 tv h3, k0 tv h2, lt]
  refine IEnds.setSP2b ((5*t/T : ℕ) : ℤ) (by simp [Expr.Safe, d8]) (by simp [Expr.val, d8])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  intro σ2 c1 k2 m2
  have c7 : σ2.loc 7 = ((5*t : ℕ) : ℤ) := by rw [k2 7 (Ne.symm g2), b7]
  have c8 : σ2.loc 8 = ((5*t/T : ℕ) : ℤ) := by rw [k2 8 (Ne.symm g3), d8]
  have c2 : σ2.loc 2 = T := by rw [k2 2 (Ne.symm g1), b2]
  have hprod : σ2.loc 8 * σ2.loc 2 = ((5*t/T*T : ℕ) : ℤ) := by rw [c8, c2]; push_cast; ring
  have hDT : 5*t/T*T ≤ 5*T := by omega
  have hDw : ((5*t/T*T : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hDT) hw
  refine IEnds.setLP2b ((5*t - 5*t/T*T : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c7, hprod]
    have hdT' : ((5*t/T*T : ℕ) : ℤ) ≤ ((5*t : ℕ) : ℤ) := by exact_mod_cast hdT
    refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hDw
    · rw [abs_of_nonneg (by omega)]; omega
  · simp only [Expr.val, Op.eval, c7, hprod]; rw [Nat.cast_sub hdT]
  intro σ3 e1 k3 m3
  refine ⟨?_, e1, fun y hy7 hy8 hyt hyd => ?_, ?_, ?_⟩
  · rw [k3 dv hne.symm, c1]
  · rw [k3 y hyt, k2 y hyd, k1 y hy8, k0 y hy7]
  · rw [m3, m2, m1, m0]
  · rfl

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
# H2 / Q3, samples P2b: bit steps, indicators and the power loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One bit step: `bv := ⌊2 t / T2⌋`, `tv := 2 t - bv T2`. -/
def h2q3sBitStep (tv bv : ℕ) : Stmt :=
  .set 7 (v tv *' k 2) ;;
  .ite (v 7 <' v 9) (.set bv (k 0) ;; .set tv (v 7)) (.set bv (k 1) ;; .set tv (v 7 -' v 9))

theorem h2q3s_bit_div (t T : ℕ) (ht : t < T) : 2*t/T = if 2*t < T then 0 else 1 := by
  split_ifs with h
  · exact Nat.div_eq_of_lt h
  · have : 2*t/T < 2 := by rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have : 1 ≤ 2*t/T := by rw [Nat.le_div_iff_mul_le (by omega)]; omega
    omega

theorem h2q3sBitStep_iends {σ : State} {r : Set ℤ} {tv bv T t : ℕ} (hS : Std lim)
    (ht : t < T) (hw : ((2*T : ℕ) : ℤ) ≤ lim.word)
    (h2 : tv ≠ 7) (h3 : tv ≠ 9) (g2 : bv ≠ 7) (g3 : bv ≠ 9) (hne : tv ≠ bv)
    (l9 : σ.loc 9 = T) (lt : σ.loc tv = t) :
    IEnds lim P d (h2q3sBitStep tv bv) σ r 30 fun σ' r' =>
      σ'.loc bv = ((2*t/T : ℕ) : ℤ) ∧ σ'.loc tv = ((2*t - 2*t/T*T : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ tv → y ≠ bv → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hdiv := h2q3s_bit_div t T ht
  have hw5 : ((2*t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*t ≤ 2*T)) hw
  unfold h2q3sBitStep
  refine IEnds.setSP2b ((2*t : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, lt]
    refine ⟨trivial, by omega, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw5 ⊢; linarith
  · simp [Expr.val, Op.eval, lt]; ring
  intro σ0 a7 k0 m0
  have a9 : σ0.loc 9 = T := by rw [k0 9 (by omega), l9]
  have at0 : σ0.loc tv = t := by rw [k0 tv h2, lt]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, a7, a9] <;> omega)
    ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost])
  · intro hc
    have hlt : 2*t < T := by
      have : ((2*t : ℕ) : ℤ) < (T : ℤ) := by simpa [Cond.Holds, Expr.val, a7, a9] using hc
      exact_mod_cast this
    refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ1 b1 k1 m1
    have b7 : σ1.loc 7 = ((2*t : ℕ) : ℤ) := by rw [k1 7 (Ne.symm g2), a7]
    refine IEnds.setLP2b ((2*t : ℕ) : ℤ) (by simp [Expr.Safe, b7] <;> omega) (by simp [Expr.val, b7])
      (reads_reg rfl) (by simp [Expr.cost]) ?_
    intro σ2 c1 k2 m2
    refine ⟨?_, ?_, fun y hy7 hyt hyb => ?_, ?_, rfl⟩
    · rw [k2 bv (Ne.symm hne), b1, hdiv, if_pos hlt]; rfl
    · rw [c1, hdiv, if_pos hlt]; simp
    · rw [k2 y hyt, k1 y hyb, k0 y hy7]
    · rw [m2, m1, m0]
  · intro hc
    have hge : ¬ 2*t < T := by
      intro h; apply hc
      have : ((2*t : ℕ) : ℤ) < (T : ℤ) := by exact_mod_cast h
      simpa [Cond.Holds, Expr.val, a7, a9] using this
    refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ1 b1 k1 m1
    have b7 : σ1.loc 7 = ((2*t : ℕ) : ℤ) := by rw [k1 7 (Ne.symm g2), a7]
    have b9 : σ1.loc 9 = T := by rw [k1 9 (Ne.symm g3), a9]
    have hTt : T ≤ 2*t := by omega
    refine IEnds.setLP2b ((2*t - T : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, b7, b9]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_le]; push_cast [Nat.cast_sub hTt] at hw5 ⊢; constructor <;> omega
    · simp only [Expr.val, Op.eval, b7, b9]; rw [Nat.cast_sub hTt]
    intro σ2 c1 k2 m2
    refine ⟨?_, ?_, fun y hy7 hyt hyb => ?_, ?_, rfl⟩
    · rw [k2 bv (Ne.symm hne), b1, hdiv, if_neg hge]; rfl
    · rw [c1, hdiv, if_neg hge]; simp
    · rw [k2 y hyt, k1 y hyb, k0 y hy7]
    · rw [m2, m1, m0]

/-- `z := [a = 0]`. -/
def h2q3sIndZ (z a : ℕ) : Stmt := .ite (v a =' k 0) (.set z (k 1)) (.set z (k 0))

/-- `z := [a = b]`. -/
def h2q3sIndE (z a b : ℕ) : Stmt := .ite (v a =' v b) (.set z (k 1)) (.set z (k 0))

theorem h2q3sIndZ_iends {σ : State} {r : Set ℤ} {z a : ℕ} (hS : Std lim) :
    IEnds lim P d (h2q3sIndZ z a) σ r 8 fun σ' r' =>
      σ'.loc z = (if σ.loc a = 0 then 1 else 0) ∧ (∀ y, y ≠ z → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : σ.loc a = 0 := by simpa [Cond.Holds, Expr.val] using hc
    refine IEnds.setLP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ' e1 k1 m1
    exact ⟨by rw [e1, if_pos this], k1, m1, rfl⟩
  · intro hc
    have : σ.loc a ≠ 0 := by intro h; apply hc; simp [Cond.Holds, Expr.val, h]
    refine IEnds.setLP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ' e1 k1 m1
    exact ⟨by rw [e1, if_neg this], k1, m1, rfl⟩

theorem h2q3sIndE_iends {σ : State} {r : Set ℤ} {z a b : ℕ} (hS : Std lim) :
    IEnds lim P d (h2q3sIndE z a b) σ r 8 fun σ' r' =>
      σ'.loc z = (if σ.loc a = σ.loc b then 1 else 0) ∧ (∀ y, y ≠ z → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : σ.loc a = σ.loc b := by simpa [Cond.Holds, Expr.val] using hc
    refine IEnds.setLP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ' e1 k1 m1
    exact ⟨by rw [e1, if_pos this], k1, m1, rfl⟩
  · intro hc
    have : σ.loc a ≠ σ.loc b := by intro h; apply hc; simp [Cond.Holds, Expr.val, h]
    refine IEnds.setLP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ' e1 k1 m1
    exact ⟨by rw [e1, if_neg this], k1, m1, rfl⟩

/-- `acc := base ^ n`, by a loop (`n` in `hv`, the loop variable is `3`). -/
def h2q3sPowLoop (acc hv b : ℕ) : Stmt := Stmt.for 3 (v hv) (.set acc (v acc *' k b))

theorem h2q3sPowLoop_iends {σ : State} {r : Set ℤ} {acc hv b n : ℕ} (hS : Std lim)
    (hw : (((b^n : ℕ)) : ℤ) ≤ lim.word) (hb : b ≤ 5) (hb1 : 1 ≤ b) (hn : (n : ℤ) ≤ lim.word)
    (ha : acc ≠ 3) (hh : hv ≠ 3) (hva : hv ≠ acc) (l0 : σ.loc hv = n) (l2 : σ.loc acc = 1) :
    IEnds lim P d (h2q3sPowLoop acc hv b) σ r (12*n+6) fun σ' r' =>
      σ'.loc acc = ((b^n : ℕ) : ℤ) ∧
      (∀ y, y ≠ 3 → y ≠ acc → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3sPowLoop
  refine IEnds.for (i := 3) (hi := v hv)
    (fun j σ' r' => σ'.loc hv = n ∧ σ'.loc acc = ((b^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 3 → y ≠ acc → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) n 4 ?_ ?_ ?_ ?_ hn
    (by simp [Expr.cost]; omega)
  · refine ⟨by simpa [hh] using l0, by simpa [ha] using l2, fun y h3 ha' => ?_, rfl, rfl⟩
    simp [Function.update_apply, h3]
  · rintro j σ' r' hj hc ⟨a0, a2, am, hm, rfl⟩
    have h5 : (b^(j+1) : ℕ) ≤ b^n := Nat.pow_le_pow_right hb1 (by omega)
    have h5w : (((b^(j+1) : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v acc *' k b).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a2]
      refine ⟨trivial, by omega, ?_⟩
      have : ((b^j : ℕ) : ℤ) * ((b : ℕ) : ℤ) = ((b^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    have ha' : (3:ℕ) ≠ acc := ha.symm
    have hh' : (3:ℕ) ≠ hv := hh.symm
    refine ⟨by simp [hc, ha'], ?_, ?_, ?_, ?_, rfl⟩
    · simp [a0, Function.update_apply, hva, hh]
    · simp [Expr.val, Op.eval, a2, pow_succ, ha]
    · intro y h3 ha'
      simp [Function.update_apply, h3, ha', am y h3 ha']
    · simpa using hm
  · rintro σ' r' hc ⟨a0, a2, am, hm, rfl⟩
    exact ⟨a2, am, hm, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a2, am, hm, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a0, reads_reg rfl⟩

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
# H2 / Q3, samples P2b: the round of the counting scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The terms of the scan: the term expression adds `gf x y m m2 ∈ {0,1}` for the digits `x, y`
of the two words and the bits `m, m2` of the two masks at the current position. The indicator
locals `19 = [x = 0]`, `20 = [y = 0]`, `21 = [y = x]` and the bit locals `17`, `18` are set. -/
def H2q3sTerm (lim : Limits) (term : Expr) (gf : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  oracleNativeRegisterExpr term = true ∧ term.cost ≤ 30 ∧ (∀ x y m m2, gf x y m m2 ≤ 1) ∧
  ∀ (σ : State) (x y m m2 : ℕ), m ≤ 1 → m2 ≤ 1 → x ≤ 4 → y ≤ 4 →
    σ.loc 19 = (if x = 0 then 1 else 0) → σ.loc 20 = (if y = 0 then 1 else 0) →
    σ.loc 21 = (if y = x then 1 else 0) → σ.loc 17 = m → σ.loc 18 = m2 →
    term.Safe lim σ ∧ term.val σ = ((gf x y m m2 : ℕ) : ℤ)

/-- The indicators and the accumulation. -/
def h2q3sTail (term : Expr) : Stmt :=
  h2q3sIndZ 19 15 ;; h2q3sIndZ 20 16 ;; h2q3sIndE 21 16 15 ;; .set 14 (v 14 +' term)

/-- One round of the scan. -/
def h2q3sRound (term : Expr) : Stmt :=
  h2q3sDgStep 10 15 ;; h2q3sDgStep 11 16 ;; h2q3sBitStep 12 17 ;; h2q3sBitStep 13 18 ;;
  h2q3sTail term

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_cast_ite_zero (x : ℕ) : ((x : ℤ) = 0) ↔ x = 0 := by omega

theorem h2q3sTail_iends {σ : State} {r : Set ℤ} {term : Expr} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {x y m m2 acc : ℕ} (hS : Std lim) (hterm : H2q3sTerm lim term gf) (hm : m ≤ 1) (hm2 : m2 ≤ 1)
    (hx : x ≤ 4) (hy : y ≤ 4) (hacc : ((acc+1 : ℕ) : ℤ) ≤ lim.word)
    (l14 : σ.loc 14 = acc) (l15 : σ.loc 15 = x) (l16 : σ.loc 16 = y) (l17 : σ.loc 17 = m)
    (l18 : σ.loc 18 = m2) :
    IEnds lim P d (h2q3sTail term) σ r 100 fun σ' r' =>
      σ'.loc 14 = ((acc + gf x y m m2 : ℕ) : ℤ) ∧
      (∀ y', y' ≠ 14 → y' ≠ 19 → y' ≠ 20 → y' ≠ 21 → σ'.loc y' = σ.loc y') ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨hreg, hcost, hgf1, hev⟩ := hterm
  unfold h2q3sTail
  refine IEnds.seq 8 (h2q3sIndZ_iends (z := 19) (a := 15) (σ := σ) hS) ?_ (by omega)
  rintro σ1 r1 ⟨a19, k1, m1, rfl⟩
  have b16 : σ1.loc 16 = y := by rw [k1 16 (by omega), l16]
  refine IEnds.seq 8 (h2q3sIndZ_iends (z := 20) (a := 16) (σ := σ1) hS) ?_ (by omega)
  rintro σ2 r2 ⟨a20, k2, m2', rfl⟩
  have c16 : σ2.loc 16 = y := by rw [k2 16 (by omega), b16]
  have c15 : σ2.loc 15 = x := by rw [k2 15 (by omega), k1 15 (by omega), l15]
  refine IEnds.seq 8 (h2q3sIndE_iends (z := 21) (a := 16) (b := 15) (σ := σ2) hS) ?_ (by omega)
  rintro σ3 r3 ⟨a21, k3, m3, rfl⟩
  have d19 : σ3.loc 19 = (if x = 0 then 1 else 0) := by
    rw [k3 19 (by omega), k2 19 (by omega), a19, l15]
    simp [h2q3s_cast_ite_zero]
  have d20 : σ3.loc 20 = (if y = 0 then 1 else 0) := by
    rw [k3 20 (by omega), a20, b16]
    simp [h2q3s_cast_ite_zero]
  have d21 : σ3.loc 21 = (if y = x then 1 else 0) := by
    rw [a21, c16, c15]
    simp
  have d17 : σ3.loc 17 = m := by
    rw [k3 17 (by omega), k2 17 (by omega), k1 17 (by omega), l17]
  have d18 : σ3.loc 18 = m2 := by
    rw [k3 18 (by omega), k2 18 (by omega), k1 18 (by omega), l18]
  have d14 : σ3.loc 14 = acc := by
    rw [k3 14 (by omega), k2 14 (by omega), k1 14 (by omega), l14]
  obtain ⟨hsf, hvl⟩ := hev σ3 x y m m2 hm hm2 hx hy d19 d20 d21 d17 d18
  have hg := hgf1 x y m m2
  refine IEnds.setLP2b ((acc + gf x y m m2 : ℕ) : ℤ) ?_ ?_ (reads_reg (by
      simp only [oracleNativeRegisterExpr]; exact Bool.and_eq_true_iff.mpr ⟨rfl, hreg⟩ )) (by
      simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, d14, hvl]
    refine ⟨trivial, hsf, ?_⟩
    rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]
    push_cast at hacc ⊢; omega
  · simp only [Expr.val, Op.eval, d14, hvl]; push_cast; ring
  · intro σ4 e1 k4 m4
    refine ⟨e1, fun y' h14 h19 h20 h21 => ?_, ?_, rfl⟩
    · rw [k4 y' h14, k3 y' h21, k2 y' h20, k1 y' h19]
    · rw [m4, m3, m2', m1]

theorem h2q3s_dg_lt (t T : ℕ) (hT : 0 < T) (ht : t < T) : 5*t/T ≤ 4 := by
  have : 5*t/T < 5 := by rw [Nat.div_lt_iff_lt_mul hT]; omega
  omega

theorem h2q3sRound_iends {σ : State} {r : Set ℤ} {term : Expr} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {T T2 tX tY tM tM2 acc : ℕ} (hS : Std lim) (hterm : H2q3sTerm lim term gf)
    (hT0 : 0 < T) (hT20 : 0 < T2) (htX : tX < T) (htY : tY < T) (htM : tM < T2)
    (htM2 : tM2 < T2) (hw : ((5*T : ℕ) : ℤ) ≤ lim.word) (hw2 : ((2*T2 : ℕ) : ℤ) ≤ lim.word)
    (hacc : ((acc+1 : ℕ) : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = T) (l9 : σ.loc 9 = T2) (l10 : σ.loc 10 = tX) (l11 : σ.loc 11 = tY)
    (l12 : σ.loc 12 = tM) (l13 : σ.loc 13 = tM2) (l14 : σ.loc 14 = acc) :
    IEnds lim P d (h2q3sRound term) σ r 500 fun σ' r' =>
      σ'.loc 10 = ((5*tX - 5*tX/T*T : ℕ) : ℤ) ∧ σ'.loc 11 = ((5*tY - 5*tY/T*T : ℕ) : ℤ) ∧
      σ'.loc 12 = ((2*tM - 2*tM/T2*T2 : ℕ) : ℤ) ∧ σ'.loc 13 = ((2*tM2 - 2*tM2/T2*T2 : ℕ) : ℤ) ∧
      σ'.loc 14 = ((acc + gf (5*tX/T) (5*tY/T) (2*tM/T2) (2*tM2/T2) : ℕ) : ℤ) ∧
      (∀ y, (y < 7 ∨ y = 9) → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3sRound
  refine IEnds.seq 80 (h2q3sDgStep_iends (tv := 10) (dv := 15) (σ := σ) hS hT0 htX hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) l2 l10) ?_
    (by omega)
  rintro σ1 r1 ⟨a15, a10, k1, m1, rfl⟩
  have b2 : σ1.loc 2 = T := by rw [k1 2 (by omega) (by omega) (by omega) (by omega), l2]
  have b11 : σ1.loc 11 = tY := by rw [k1 11 (by omega) (by omega) (by omega) (by omega), l11]
  refine IEnds.seq 80 (h2q3sDgStep_iends (tv := 11) (dv := 16) (σ := σ1) hS hT0 htY hw
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) b2 b11) ?_
    (by omega)
  rintro σ2 r2 ⟨a16, a11, k2, m2, rfl⟩
  have c9 : σ2.loc 9 = T2 := by
    rw [k2 9 (by omega) (by omega) (by omega) (by omega), k1 9 (by omega) (by omega) (by omega) (by omega), l9]
  have c12 : σ2.loc 12 = tM := by
    rw [k2 12 (by omega) (by omega) (by omega) (by omega), k1 12 (by omega) (by omega) (by omega) (by omega), l12]
  refine IEnds.seq 30 (h2q3sBitStep_iends (tv := 12) (bv := 17) (σ := σ2) hS htM hw2
    (by omega) (by omega) (by omega) (by omega) (by omega) c9 c12) ?_ (by omega)
  rintro σ3 r3 ⟨a17, a12, k3, m3, rfl⟩
  have d9 : σ3.loc 9 = T2 := by rw [k3 9 (by omega) (by omega) (by omega), c9]
  have d13 : σ3.loc 13 = tM2 := by
    rw [k3 13 (by omega) (by omega) (by omega), k2 13 (by omega) (by omega) (by omega) (by omega),
      k1 13 (by omega) (by omega) (by omega) (by omega), l13]
  refine IEnds.seq 30 (h2q3sBitStep_iends (tv := 13) (bv := 18) (σ := σ3) hS htM2 hw2
    (by omega) (by omega) (by omega) (by omega) (by omega) d9 d13) ?_ (by omega)
  rintro σ4 r4 ⟨a18, a13, k4, m4, rfl⟩
  have e15 : σ4.loc 15 = ((5*tX/T : ℕ) : ℤ) := by
    rw [k4 15 (by omega) (by omega) (by omega), k3 15 (by omega) (by omega) (by omega),
      k2 15 (by omega) (by omega) (by omega) (by omega), a15]
  have e16 : σ4.loc 16 = ((5*tY/T : ℕ) : ℤ) := by
    rw [k4 16 (by omega) (by omega) (by omega), k3 16 (by omega) (by omega) (by omega), a16]
  have e17 : σ4.loc 17 = ((2*tM/T2 : ℕ) : ℤ) := by
    rw [k4 17 (by omega) (by omega) (by omega), a17]
  have e14 : σ4.loc 14 = acc := by
    rw [k4 14 (by omega) (by omega) (by omega), k3 14 (by omega) (by omega) (by omega),
      k2 14 (by omega) (by omega) (by omega) (by omega),
      k1 14 (by omega) (by omega) (by omega) (by omega), l14]
  have hm : 2*tM/T2 ≤ 1 := by
    have : 2*tM/T2 < 2 := by rw [Nat.div_lt_iff_lt_mul hT20]; omega
    omega
  have hm2 : 2*tM2/T2 ≤ 1 := by
    have : 2*tM2/T2 < 2 := by rw [Nat.div_lt_iff_lt_mul hT20]; omega
    omega
  refine (h2q3sTail_iends (σ := σ4) (term := term) (gf := gf) hS hterm hm hm2
    (h2q3s_dg_lt tX T hT0 htX) (h2q3s_dg_lt tY T hT0 htY) hacc e14 e15 e16 e17 a18).mono
    (by omega) ?_
  rintro σ5 r5 ⟨f14, kf, mf, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, f14, fun y hy => ?_, ?_, rfl⟩
  · rw [kf 10 (by omega) (by omega) (by omega) (by omega), k4 10 (by omega) (by omega) (by omega),
      k3 10 (by omega) (by omega) (by omega), k2 10 (by omega) (by omega) (by omega) (by omega), a10]
  · rw [kf 11 (by omega) (by omega) (by omega) (by omega), k4 11 (by omega) (by omega) (by omega),
      k3 11 (by omega) (by omega) (by omega), a11]
  · rw [kf 12 (by omega) (by omega) (by omega) (by omega), k4 12 (by omega) (by omega) (by omega), a12]
  · rw [kf 13 (by omega) (by omega) (by omega) (by omega), a13]
  · rw [kf y (by omega) (by omega) (by omega) (by omega), k4 y (by omega) (by omega) (by omega),
      k3 y (by omega) (by omega) (by omega), k2 y (by omega) (by omega) (by omega) (by omega),
      k1 y (by omega) (by omega) (by omega) (by omega)]
  · rw [mf, m4, m3, m2, m1]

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
# H2 / Q3, samples P2b: the counting scan procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The count of positions `i < n` where `gf` holds on the digits and bits at `i`. -/
def h2q3sS (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M M2 n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, gf (h2q3sDg X i) (h2q3sDg Y i) (h2q3sBt M i) (h2q3sBt M2 i)

/-- The partial sum over the `j` most significant positions. -/
def h2q3sSp (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M M2 n j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, gf (h2q3sDg X (n-1-i)) (h2q3sDg Y (n-1-i)) (h2q3sBt M (n-1-i))
    (h2q3sBt M2 (n-1-i))

theorem h2q3sSp_full (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M M2 n : ℕ) :
    h2q3sSp gf X Y M M2 n n = h2q3sS gf X Y M M2 n := by
  unfold h2q3sSp h2q3sS
  exact Finset.sum_range_reflect (fun i => gf (h2q3sDg X i) (h2q3sDg Y i) (h2q3sBt M i)
    (h2q3sBt M2 i)) n

theorem h2q3sSp_le (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (hgf : ∀ x y m m2, gf x y m m2 ≤ 1)
    (X Y M M2 n j : ℕ) : h2q3sSp gf X Y M M2 n j ≤ j := by
  unfold h2q3sSp
  calc _ ≤ ∑ i ∈ Finset.range j, 1 := Finset.sum_le_sum fun i _ => hgf _ _ _ _
    _ = j := by simp

/-- The scan body: the loop of rounds. -/
def h2q3sScanLoop (term : Expr) : Stmt := Stmt.for 3 (v 4) (h2q3sRound term)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sScan_iends {σ : State} {r : Set ℤ} {term : Expr} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {X Y M M2 n : ℕ} (hS : Std lim) (hterm : H2q3sTerm lim term gf)
    (hX : X < 5^n) (hY : Y < 5^n) (hM : M < 2^n) (hM2 : M2 < 2^n)
    (hw : ((5^(n+1) : ℕ) : ℤ) ≤ lim.word) (hw2 : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hn : (n : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = ((5^n : ℕ) : ℤ)) (l4 : σ.loc 4 = n) (l9 : σ.loc 9 = ((2^n : ℕ) : ℤ))
    (l10 : σ.loc 10 = X) (l11 : σ.loc 11 = Y) (l12 : σ.loc 12 = M) (l13 : σ.loc 13 = M2)
    (l14 : σ.loc 14 = 0) :
    IEnds lim P d (h2q3sScanLoop term) σ r (508*n+6) fun σ' r' =>
      σ'.loc 14 = ((h2q3sS gf X Y M M2 n : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hgf1 := hterm.2.2.1
  unfold h2q3sScanLoop
  refine IEnds.for (i := 3) (hi := v 4)
    (fun j σ' r' => σ'.loc 4 = n ∧ σ'.loc 2 = ((5^n : ℕ) : ℤ) ∧ σ'.loc 9 = ((2^n : ℕ) : ℤ) ∧
      σ'.loc 10 = (((X % 5^(n-j))*5^j : ℕ) : ℤ) ∧ σ'.loc 11 = (((Y % 5^(n-j))*5^j : ℕ) : ℤ) ∧
      σ'.loc 12 = (((M % 2^(n-j))*2^j : ℕ) : ℤ) ∧ σ'.loc 13 = (((M2 % 2^(n-j))*2^j : ℕ) : ℤ) ∧
      σ'.loc 14 = ((h2q3sSp gf X Y M M2 n j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r) n 500
    ⟨by simpa using l4, by simpa using l2, by simpa using l9,
      by simp [Nat.mod_eq_of_lt hX, l10], by simp [Nat.mod_eq_of_lt hY, l11],
      by simp [Nat.mod_eq_of_lt hM, l12], by simp [Nat.mod_eq_of_lt hM2, l13],
      by simp [h2q3sSp, l14], rfl, rfl⟩ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a4, a2, a9, a10, a11, a12, a13, a14, am, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, n = j + 1 + m := ⟨n - j - 1, by omega⟩
    have hnj : n - j = m + 1 := by omega
    have hnj' : n - (j+1) = m := by omega
    rw [hnj] at a10 a11 a12 a13
    have hTn : 5^n = 5^(m+1+j) := by rw [hm]; ring_nf
    have hTn2 : 2^n = 2^(m+1+j) := by rw [hm]; ring_nf
    have hp5 : 0 < 5^j := by positivity
    have hp2 : 0 < 2^j := by positivity
    have htX : (X % 5^(m+1))*5^j < 5^n := by
      calc _ < 5^(m+1)*5^j := (Nat.mul_lt_mul_right hp5).mpr (Nat.mod_lt _ (by positivity))
        _ = 5^n := by rw [hTn]; ring
    have htY : (Y % 5^(m+1))*5^j < 5^n := by
      calc _ < 5^(m+1)*5^j := (Nat.mul_lt_mul_right hp5).mpr (Nat.mod_lt _ (by positivity))
        _ = 5^n := by rw [hTn]; ring
    have htM : (M % 2^(m+1))*2^j < 2^n := by
      calc _ < 2^(m+1)*2^j := (Nat.mul_lt_mul_right hp2).mpr (Nat.mod_lt _ (by positivity))
        _ = 2^n := by rw [hTn2]; ring
    have htM2 : (M2 % 2^(m+1))*2^j < 2^n := by
      calc _ < 2^(m+1)*2^j := (Nat.mul_lt_mul_right hp2).mpr (Nat.mod_lt _ (by positivity))
        _ = 2^n := by rw [hTn2]; ring
    have hw5 : ((5*5^n : ℕ) : ℤ) ≤ lim.word := by rw [← pow_succ'] at *; exact_mod_cast hw
    have hw2' : ((2*2^n : ℕ) : ℤ) ≤ lim.word := by rw [← pow_succ'] at *; exact_mod_cast hw2
    have hacc : ((h2q3sSp gf X Y M M2 n j + 1 : ℕ) : ℤ) ≤ lim.word := by
      have := h2q3sSp_le gf hgf1 X Y M M2 n j
      push_cast; omega
    have key := h2q3sRound_iends (P := P) (d := d) (σ := σ') (r := r') (term := term) (gf := gf) hS hterm
      (by positivity) (by positivity) htX htY htM htM2 hw5 hw2' hacc a2 a9 a10 a11 a12 a13 a14
    refine key.mono (by omega) ?_
    rintro σ'' r'' ⟨b10, b11, b12, b13, b14, bf, bm, rfl⟩
    obtain ⟨hA, hB⟩ := h2q3s_step_gen 5 X m j (by norm_num)
    obtain ⟨hA', hB'⟩ := h2q3s_step_gen 5 Y m j (by norm_num)
    obtain ⟨hC, hD⟩ := h2q3s_step_gen 2 M m j (by norm_num)
    obtain ⟨hC', hD'⟩ := h2q3s_step_gen 2 M2 m j (by norm_num)
    rw [hTn] at b10 b11 b14
    rw [hTn2] at b12 b13 b14
    rw [hA, h2q3s_top_digit 5 X m (by norm_num)] at b14
    rw [hA', h2q3s_top_digit 5 Y m (by norm_num)] at b14
    rw [hC, h2q3s_top_digit 2 M m (by norm_num)] at b14
    rw [hC', h2q3s_top_digit 2 M2 m (by norm_num)] at b14
    rw [hB] at b10
    rw [hB'] at b11
    rw [hD] at b12
    rw [hD'] at b13
    have hsp : h2q3sSp gf X Y M M2 n (j+1) = h2q3sSp gf X Y M M2 n j +
        gf (h2q3sDg X m) (h2q3sDg Y m) (h2q3sBt M m) (h2q3sBt M2 m) := by
      unfold h2q3sSp
      rw [Finset.sum_range_succ]
      have : n - 1 - j = m := by omega
      rw [this]
    refine ⟨(bf 3 (Or.inl (by norm_num))).trans hc, ?_⟩
    have upd : ∀ y, y ≠ 3 → ({σ'' with loc := Function.update σ''.loc 3 ((j:ℤ)+1)} : State).loc y
        = σ''.loc y := fun y hy => by simp [Function.update_apply, hy]
    rw [hnj']
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [upd 4 (by norm_num), bf 4 (Or.inl (by norm_num)), a4]
    · rw [upd 2 (by norm_num), bf 2 (Or.inl (by norm_num)), a2]
    · rw [upd 9 (by norm_num), bf 9 (Or.inr rfl), a9]
    · rw [upd 10 (by norm_num), b10]
    · rw [upd 11 (by norm_num), b11]
    · rw [upd 12 (by norm_num), b12]
    · rw [upd 13 (by norm_num), b13]
    · rw [upd 14 (by norm_num), hsp, b14]
      simp only [h2q3sDg, h2q3sBt]
    · show σ''.mem = σ.mem
      rw [bm, am]
  · rintro σ' r' hc ⟨a4, a2, a9, a10, a11, a12, a13, a14, am, rfl⟩
    refine ⟨?_, am, rfl⟩
    rw [a14, h2q3sSp_full]
  · rintro j σ' r' hj hc ⟨a4, a2, a9, a10, a11, a12, a13, a14, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a4, reads_reg rfl⟩

/-- The scan procedure: `cnt(X, Y, M, M2, n)`. -/
def h2q3sCntBody (term : Expr) : Stmt :=
  .set 5 (v 2) ;; .set 6 (v 3) ;;
  .set 2 (k 1) ;; h2q3sPowLoop 2 4 5 ;; .set 9 (k 1) ;; h2q3sPowLoop 9 4 2 ;;
  .set 10 (v 0) ;; .set 11 (v 1) ;; .set 12 (v 5) ;; .set 13 (v 6) ;; .set 14 (k 0) ;;
  h2q3sScanLoop term ;; .set 0 (v 14)

theorem h2q3sCnt_iends {σ : State} {r : Set ℤ} {term : Expr} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {X Y M M2 n : ℕ} (hS : Std lim) (hterm : H2q3sTerm lim term gf)
    (hX : X < 5^n) (hY : Y < 5^n) (hM : M < 2^n) (hM2 : M2 < 2^n)
    (hw : ((5^(n+1) : ℕ) : ℤ) ≤ lim.word) (hw2 : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hn : (n : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = X) (l1 : σ.loc 1 = Y) (l2 : σ.loc 2 = M) (l3 : σ.loc 3 = M2)
    (l4 : σ.loc 4 = n) :
    IEnds lim P d (h2q3sCntBody term) σ r (700*(n+1)) fun σ' r' =>
      σ'.loc 0 = ((h2q3sS gf X Y M M2 n : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h5n : ((5^n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw
  have h2n : ((2^n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw2
  unfold h2q3sCntBody
  refine IEnds.setSP2b (M : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, l2]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ1 a5 k1 m1
  refine IEnds.setSP2b (M2 : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, k1 3 (by norm_num), l3])
    (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  intro σ2 a6 k2 m2
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 a2 k3 m3
  have b4 : σ3.loc 4 = n := by rw [k3 4 (by norm_num), k2 4 (by norm_num), k1 4 (by norm_num), l4]
  refine IEnds.seq (12*n+6) (h2q3sPowLoop_iends (σ := σ3) (acc := 2) (hv := 4) (b := 5) (n := n)
    hS h5n (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) b4 a2) ?_
    (by simp [Expr.cost]; omega)
  rintro σ4 r4 ⟨c2, k4, m4, rfl⟩
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ5 a9 k5 m5
  have d4 : σ5.loc 4 = n := by rw [k5 4 (by norm_num), k4 4 (by norm_num) (by norm_num), b4]
  refine IEnds.seq (12*n+6) (h2q3sPowLoop_iends (σ := σ5) (acc := 9) (hv := 4) (b := 2) (n := n)
    hS h2n (by norm_num) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num) d4 a9) ?_
    (by simp [Expr.cost]; omega)
  rintro σ6 r6 ⟨e9, k6, m6, rfl⟩
  have e2 : σ6.loc 2 = ((5^n : ℕ) : ℤ) := by
    rw [k6 2 (by norm_num) (by norm_num), k5 2 (by norm_num), c2]
  have e4 : σ6.loc 4 = n := by rw [k6 4 (by norm_num) (by norm_num), d4]
  have e0 : σ6.loc 0 = X := by
    rw [k6 0 (by norm_num) (by norm_num), k5 0 (by norm_num), k4 0 (by norm_num) (by norm_num),
      k3 0 (by norm_num), k2 0 (by norm_num), k1 0 (by norm_num), l0]
  have e1 : σ6.loc 1 = Y := by
    rw [k6 1 (by norm_num) (by norm_num), k5 1 (by norm_num), k4 1 (by norm_num) (by norm_num),
      k3 1 (by norm_num), k2 1 (by norm_num), k1 1 (by norm_num), l1]
  have e5 : σ6.loc 5 = M := by
    rw [k6 5 (by norm_num) (by norm_num), k5 5 (by norm_num), k4 5 (by norm_num) (by norm_num),
      k3 5 (by norm_num), k2 5 (by norm_num), a5]
  have e6 : σ6.loc 6 = M2 := by
    rw [k6 6 (by norm_num) (by norm_num), k5 6 (by norm_num), k4 6 (by norm_num) (by norm_num),
      k3 6 (by norm_num), a6]
  refine IEnds.setSP2b (X : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, e0]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ7 a10 k7 m7
  refine IEnds.setSP2b (Y : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, k7 1 (by norm_num), e1])
    (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  intro σ8 a11 k8 m8
  refine IEnds.setSP2b (M : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, k8 5 (by norm_num),
    k7 5 (by norm_num), e5]) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  intro σ9 a12 k9 m9
  refine IEnds.setSP2b (M2 : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, k9 6 (by norm_num),
    k8 6 (by norm_num), k7 6 (by norm_num), e6]) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  intro σ10 a13 k10 m10
  refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ11 a14 k11 m11
  have f2 : σ11.loc 2 = ((5^n : ℕ) : ℤ) := by
    rw [k11 2 (by norm_num), k10 2 (by norm_num), k9 2 (by norm_num), k8 2 (by norm_num),
      k7 2 (by norm_num), e2]
  have f4 : σ11.loc 4 = n := by
    rw [k11 4 (by norm_num), k10 4 (by norm_num), k9 4 (by norm_num), k8 4 (by norm_num),
      k7 4 (by norm_num), e4]
  have f9 : σ11.loc 9 = ((2^n : ℕ) : ℤ) := by
    rw [k11 9 (by norm_num), k10 9 (by norm_num), k9 9 (by norm_num), k8 9 (by norm_num),
      k7 9 (by norm_num), e9]
  have f10 : σ11.loc 10 = X := by
    rw [k11 10 (by norm_num), k10 10 (by norm_num), k9 10 (by norm_num), k8 10 (by norm_num), a10]
  have f11 : σ11.loc 11 = Y := by
    rw [k11 11 (by norm_num), k10 11 (by norm_num), k9 11 (by norm_num), a11]
  have f12 : σ11.loc 12 = M := by
    rw [k11 12 (by norm_num), k10 12 (by norm_num), a12]
  have f13 : σ11.loc 13 = M2 := by rw [k11 13 (by norm_num), a13]
  refine IEnds.seq (508*n+6) (h2q3sScan_iends (σ := σ11) (term := term) (gf := gf) hS hterm hX hY hM
    hM2 hw hw2 hn f2 f4 f9 f10 f11 f12 f13 a14) ?_ (by simp [Expr.cost]; omega)
  rintro σ12 r12 ⟨g14, gm, rfl⟩
  refine IEnds.setLP2b ((h2q3sS gf X Y M M2 n : ℕ) : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, g14])
    (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  intro σ13 h0 k13 m13
  refine ⟨h0, ?_, rfl⟩
  rw [m13, gm, m11, m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]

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
# H2 / Q3, samples P2b: the six scan terms
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sT0 : Expr := v 17 *' (k 1 -' v 19)
def h2q3sT1 : Expr := (k 1 -' v 19) *' (k 1 -' v 21)
def h2q3sT2 : Expr := v 19
def h2q3sT3 : Expr := v 19 *' (k 1 -' v 20)
def h2q3sT5 : Expr := v 17 *' ((v 19 +' v 18) -' v 19 *' v 18) *' (k 1 -' v 20)
def h2q3sT6 : Expr := (k 1 -' v 18) *' (k 1 -' v 19) *' (k 1 -' v 21)

def h2q3sG0 (x _y m _m2 : ℕ) : ℕ := if m = 1 ∧ x ≠ 0 then 1 else 0
def h2q3sG1 (x y _m _m2 : ℕ) : ℕ := if x ≠ 0 ∧ y ≠ x then 1 else 0
def h2q3sG2 (x _y _m _m2 : ℕ) : ℕ := if x = 0 then 1 else 0
def h2q3sG3 (x y _m _m2 : ℕ) : ℕ := if x = 0 ∧ y ≠ 0 then 1 else 0
def h2q3sG5 (x y m m2 : ℕ) : ℕ := if m = 1 ∧ (m2 = 1 ∨ x = 0) ∧ y ≠ 0 then 1 else 0
def h2q3sG6 (x y _m m2 : ℕ) : ℕ := if m2 = 0 ∧ x ≠ 0 ∧ y ≠ x then 1 else 0

section

variable {lim : Limits}

-- Shared proof of a term.
set_option hygiene false in
macro "term_tac" : tactic =>
  `(tactic| (
    refine ⟨rfl, by simp [Expr.cost], ?_, ?_⟩
    · intro x y m m2
      simp only [h2q3sG0, h2q3sG1, h2q3sG2, h2q3sG3, h2q3sG5, h2q3sG6]
      split_ifs <;> omega
    · intro σ x y m m2 hm hm2 hx hy h19 h20 h21 h17 h18
      have h100 := hS.const_le
      have hm' : m = 0 ∨ m = 1 := by omega
      have hm2' : m2 = 0 ∨ m2 = 1 := by omega
      rcases hm' with rfl | rfl <;> rcases hm2' with rfl | rfl <;>
      by_cases hx0 : x = 0 <;> by_cases hy0 : y = 0 <;> by_cases hyx : y = x <;>
      simp [Expr.Safe, Expr.val, Op.eval, h19, h20, h21, h17, h18, hx0, hy0, hyx, abs_le] <;>
      simp_all [Expr.Safe, Expr.val, Op.eval, abs_le, h2q3sG0, h2q3sG1, h2q3sG2, h2q3sG3,
        h2q3sG5, h2q3sG6] <;> omega))

theorem h2q3sTerm0 (hS : Std lim) : H2q3sTerm lim h2q3sT0 h2q3sG0 := by
  unfold h2q3sT0; term_tac
theorem h2q3sTerm1 (hS : Std lim) : H2q3sTerm lim h2q3sT1 h2q3sG1 := by
  unfold h2q3sT1; term_tac
theorem h2q3sTerm2 (hS : Std lim) : H2q3sTerm lim h2q3sT2 h2q3sG2 := by
  unfold h2q3sT2; term_tac
theorem h2q3sTerm3 (hS : Std lim) : H2q3sTerm lim h2q3sT3 h2q3sG3 := by
  unfold h2q3sT3; term_tac
theorem h2q3sTerm5 (hS : Std lim) : H2q3sTerm lim h2q3sT5 h2q3sG5 := by
  unfold h2q3sT5; term_tac
theorem h2q3sTerm6 (hS : Std lim) : H2q3sTerm lim h2q3sT6 h2q3sG6 := by
  unfold h2q3sT6; term_tac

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
# H2 / Q3, samples P2b: loads, and the shell check loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := mem[a]` followed by `s`, for a register address. -/
theorem IEnds.setLdP2b {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Safe lim σ) (hav : a.val σ = (A : ℤ)) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = σ.mem A → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      σ'.mem = σ.mem → IEnds lim P d s σ' r (T-(a.cost+2)) Q) :
    IEnds lim P d (.set x (M a) ;; s) σ r T Q := by
  refine IEnds.setSP2b (σ.mem A) ⟨ha, ?_⟩ ?_ ⟨reads_reg hreg, by rw [hav]; exact hr⟩
    (by simp [Expr.cost]; omega) ?_
  · rw [hav]; exact ⟨Int.natCast_nonneg A, by exact_mod_cast hA⟩
  · simp [Expr.val, hav]
  · intro σ' e1 k1 m1
    have := h σ' e1 k1 m1
    have e : T - (a.cost + 1 + 1) = T - (a.cost + 2) := by omega
    simp only [Expr.cost, e]
    exact this

/-- A call followed by `s`, with an abstract result state. -/
theorem IEnds.callSP2b {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR _ (by simp) (fun y hy => by simp [Function.update_apply, hy]) rfl) hT

/-- A last load. -/
theorem IEnds.setLdLP2b {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Safe lim σ) (hav : a.val σ = (A : ℤ)) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = σ.mem A → (∀ y, y ≠ x → σ'.loc y = σ.loc y) →
      σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set x (M a)) σ r T Q := by
  refine IEnds.setLP2b (σ.mem A) ⟨ha, ?_⟩ ?_ ⟨reads_reg hreg, by rw [hav]; exact hr⟩
    (by simp [Expr.cost]; omega) ?_
  · rw [hav]; exact ⟨Int.natCast_nonneg A, by exact_mod_cast hA⟩
  · simp [Expr.val, hav]
  · exact h

/-- The callee spec of the counting scan at a fixed `n`. -/
def H2q3sCntAt (lim : Limits) (P : Program) (addr : ℕ) (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (d n : ℕ) :
    Prop :=
  ∀ (μ : ℕ → ℤ) (r : Set ℤ) (X Y M M2 : ℕ), X < 5^n → Y < 5^n → M < 2^n → M2 < 2^n →
    IMeets lim P addr d [(X : ℤ), (Y : ℤ), (M : ℤ), (M2 : ℤ), (n : ℤ)] μ r (700*(n+1))
      (fun ret μ' r' => ret = ((h2q3sS gf X Y M M2 n : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)

/-- The shell loop round. -/
def h2q3sShellRound (cnt : ℕ) : Stmt :=
  .ite (v 12 <' v 6) .skip
    (.set 14 (M ((v 13 +' v 12) +' k 2)) ;;
     .call cnt [v 3, v 4, v 14, v 5, v 10] 15 ;;
     .set 17 (M ((v 0 +' v 12) +' k 11)) ;;
     .set 18 (M ((v 0 +' (v 9 +' k 12)) +' v 12)) ;;
     .set 16 (v 7 *' v 17 +' v 8 *' v 18) ;;
     .ite (v 15 =' v 16) .skip (.set 11 (v 11 +' k 1)))

/-- The shell check: the number of shells `dd ≥ lo` where the count differs from
`a1 ρ_dd + a2 w_dd`. Arguments `[u, wi, qc, X, Y, M2, lo, a1, a2]`. -/
def h2q3sShellBody (cnt : ℕ) : Stmt :=
  .set 9 (M (v 0 +' k 2)) ;; .set 10 (M (v 0)) ;;
  .set 13 (v 1 +' v 2 *' (v 9 +' k 3)) ;; .set 11 (k 0) ;;
  Stmt.for 12 (v 9 +' k 1) (h2q3sShellRound cnt) ;;
  .set 0 (v 11)

/-- The mismatch indicator of shell `dd`. -/
def h2q3sBad (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M2 n lo a1 a2 : ℕ) (R W Mk : ℕ → ℕ) (dd : ℕ) : ℕ :=
  if lo ≤ dd ∧ h2q3sS gf X Y (Mk dd) M2 n ≠ a1*R dd + a2*W dd then 1 else 0

theorem h2q3sShellRound_iends {σ : State} {r : Set ℤ} {cnt : ℕ} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {u E X Y M2 lo a1 a2 n L j bad : ℕ} {R W Mk : ℕ → ℕ} (hS : Std lim)
    (hcnt : H2q3sCntAt lim P cnt gf (d+1) n) (hd : d < lim.depth)
    (hX : X < 5^n) (hY : Y < 5^n) (hM2 : M2 < 2^n) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hn : ((2*n+3 : ℕ) : ℤ) ≤ lim.word) (hj : j ≤ L)
    (hR : R j ≤ n) (hW : W j ≤ n) (hMk : Mk j < 2^n) (hbad : bad ≤ j)
    (hent : E + L + 3 ≤ lim.space) (hu : u + 12 + L + L + 1 < lim.space)
    (l0 : σ.loc 0 = u) (l3 : σ.loc 3 = X) (l4 : σ.loc 4 = Y) (l5 : σ.loc 5 = M2)
    (l6 : σ.loc 6 = lo) (l7 : σ.loc 7 = a1) (l8 : σ.loc 8 = a2) (l9 : σ.loc 9 = L)
    (l10 : σ.loc 10 = n) (l11 : σ.loc 11 = bad) (l12 : σ.loc 12 = j)
    (l13 : σ.loc 13 = ((E : ℕ) : ℤ))
    (mR : σ.mem (u+j+11) = R j) (mW : σ.mem (u+(L+12)+j) = W j)
    (mM : σ.mem (E+j+2) = Mk j)
    (rR : ((u+j+11 : ℕ) : ℤ) ∈ r) (rW : ((u+(L+12)+j : ℕ) : ℤ) ∈ r)
    (rM : ((E+j+2 : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (h2q3sShellRound cnt) σ r (800*(n+1)) fun σ' r' =>
      σ'.loc 11 = ((bad + h2q3sBad gf X Y M2 n lo a1 a2 R W Mk j : ℕ) : ℤ) ∧
      (∀ y, y = 0 ∨ (3 ≤ y ∧ y ≤ 10) ∨ y = 12 ∨ y = 13 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  unfold h2q3sShellRound
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l12, l6])
    ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost] <;> omega)
  · intro hc
    have hlt : j < lo := by
      have : (j : ℤ) < lo := by simpa [Cond.Holds, Expr.val, l12, l6] using hc
      exact_mod_cast this
    refine IEnds.skip ⟨?_, fun _ _ => rfl, rfl, rfl⟩
    have : h2q3sBad gf X Y M2 n lo a1 a2 R W Mk j = 0 := by
      unfold h2q3sBad; rw [if_neg]; omega
    rw [this, l11]; simp
  · intro hc
    have hge : lo ≤ j := by
      by_contra h; apply hc
      have : (j : ℤ) < lo := by exact_mod_cast (by omega : j < lo)
      simpa [Cond.Holds, Expr.val, l12, l6] using this
    refine IEnds.setLdP2b (E+j+2) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, l13, l12] <;> omega)
      (by simp [Expr.val, Op.eval, l13, l12] <;> omega) (by omega) rM (by simp [Expr.cost] <;> omega) ?_
    intro σ1 a14 k1 m1
    have b0 : σ1.loc 0 = u := by rw [k1 0 (by norm_num), l0]
    have b3 : σ1.loc 3 = X := by rw [k1 3 (by norm_num), l3]
    have b4 : σ1.loc 4 = Y := by rw [k1 4 (by norm_num), l4]
    have b5 : σ1.loc 5 = M2 := by rw [k1 5 (by norm_num), l5]
    have b10 : σ1.loc 10 = n := by rw [k1 10 (by norm_num), l10]
    have b14 : σ1.loc 14 = Mk j := by rw [a14, mM]
    refine IEnds.callSP2b (p := cnt) (x := 15) (args := [v 3, v 4, v 14, v 5, v 10])
      (vals := [(X : ℤ), (Y : ℤ), (Mk j : ℤ), (M2 : ℤ), (n : ℤ)])
      (hcnt σ1.mem r X Y (Mk j) M2 hX hY hMk hM2) ?_ ?_ (fun e he => reads_reg (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl)) hd
      (by simp [Expr.cost] <;> omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, b3, b4, b14, b5, b10]
    rintro ret μ' r' ⟨rfl, rfl, rfl⟩ σ2 c15 k2 m2
    have mm2 : σ2.mem = σ.mem := m2.trans m1
    have d0 : σ2.loc 0 = u := by rw [k2 0 (by norm_num), b0]
    have d7 : σ2.loc 7 = a1 := by rw [k2 7 (by norm_num), k1 7 (by norm_num), l7]
    have d8 : σ2.loc 8 = a2 := by rw [k2 8 (by norm_num), k1 8 (by norm_num), l8]
    have d9 : σ2.loc 9 = L := by rw [k2 9 (by norm_num), k1 9 (by norm_num), l9]
    have d12 : σ2.loc 12 = j := by rw [k2 12 (by norm_num), k1 12 (by norm_num), l12]
    have d11 : σ2.loc 11 = bad := by rw [k2 11 (by norm_num), k1 11 (by norm_num), l11]
    refine IEnds.setLdP2b (u+j+11) rfl
      (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, d0, d12] <;> omega)
      (by simp [Expr.val, Op.eval, d0, d12] <;> omega) (by omega) rR
      (by simp [Expr.cost] <;> omega) ?_
    intro σ3 a17 k3 m3
    have e0 : σ3.loc 0 = u := by rw [k3 0 (by norm_num), d0]
    have e9 : σ3.loc 9 = L := by rw [k3 9 (by norm_num), d9]
    have e12 : σ3.loc 12 = j := by rw [k3 12 (by norm_num), d12]
    have f17 : σ3.loc 17 = R j := by rw [a17, mm2, mR]
    refine IEnds.setLdP2b (u+(L+12)+j) rfl
      (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, e0, e9, e12] <;> omega)
      (by simp [Expr.val, Op.eval, e0, e9, e12] <;> omega) (by omega) rW
      (by simp [Expr.cost] <;> omega) ?_
    intro σ4 a18 k4 m4
    have g7 : σ4.loc 7 = a1 := by rw [k4 7 (by norm_num), k3 7 (by norm_num), d7]
    have g8 : σ4.loc 8 = a2 := by rw [k4 8 (by norm_num), k3 8 (by norm_num), d8]
    have g17 : σ4.loc 17 = R j := by rw [k4 17 (by norm_num), f17]
    have g18 : σ4.loc 18 = W j := by rw [a18, m3, mm2, mW]
    have p1 : a1 * R j ≤ n := le_trans (Nat.mul_le_mul_right _ ha1 |>.trans (by omega)) hR
    have p2 : a2 * W j ≤ n := le_trans (Nat.mul_le_mul_right _ ha2 |>.trans (by omega)) hW
    have q1 : (σ4.loc 7) * (σ4.loc 17) = ((a1 * R j : ℕ) : ℤ) := by rw [g7, g17]; push_cast; ring
    have q2 : (σ4.loc 8) * (σ4.loc 18) = ((a2 * W j : ℕ) : ℤ) := by rw [g8, g18]; push_cast; ring
    refine IEnds.setSP2b ((a1 * R j + a2 * W j : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, q1, q2]
      refine ⟨⟨trivial, trivial, ?_⟩, ⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hn ⊢; omega
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hn ⊢; omega
      · rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hn ⊢; omega
    · simp only [Expr.val, Op.eval, q1, q2]; push_cast; ring
    intro σ5 a16 k5 m5
    have h15 : σ5.loc 15 = ((h2q3sS gf X Y (Mk j) M2 n : ℕ) : ℤ) := by
      rw [k5 15 (by norm_num), k4 15 (by norm_num), k3 15 (by norm_num), c15]
    have h11 : σ5.loc 11 = bad := by
      rw [k5 11 (by norm_num), k4 11 (by norm_num), k3 11 (by norm_num), d11]
    have hfr : ∀ y, (y = 0 ∨ (3 ≤ y ∧ y ≤ 10) ∨ y = 12 ∨ y = 13) → σ5.loc y = σ.loc y := by
      intro y hy
      rw [k5 y (by omega), k4 y (by omega), k3 y (by omega), k2 y (by omega), k1 y (by omega)]
    have hm5 : σ5.mem = σ.mem := by rw [m5, m4, m3, mm2]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hc
      have heq : h2q3sS gf X Y (Mk j) M2 n = a1 * R j + a2 * W j := by
        have : σ5.loc 15 = σ5.loc 16 := by simpa [Cond.Holds, Expr.val] using hc
        rw [h15, a16] at this
        exact_mod_cast this
      refine IEnds.skip ⟨?_, hfr, hm5, rfl⟩
      have : h2q3sBad gf X Y M2 n lo a1 a2 R W Mk j = 0 := by
        unfold h2q3sBad; rw [if_neg]; omega
      rw [this, h11]; simp
    · intro hc
      have hne : h2q3sS gf X Y (Mk j) M2 n ≠ a1 * R j + a2 * W j := by
        intro h; apply hc
        have : σ5.loc 15 = σ5.loc 16 := by rw [h15, a16, h]
        simpa [Cond.Holds, Expr.val] using this
      refine IEnds.setLP2b ((bad + 1 : ℕ) : ℤ) (by
          simp only [Expr.Safe, Expr.val, Op.eval, h11]
          refine ⟨trivial, by push_cast; omega, ?_⟩
          push_cast; rw [abs_of_nonneg (by positivity)]; omega) (by
          simp only [Expr.val, Op.eval, h11]; push_cast; ring)
        (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      intro σ6 a11' k6 m6
      refine ⟨?_, fun y hy => ?_, ?_, rfl⟩
      · have : h2q3sBad gf X Y M2 n lo a1 a2 R W Mk j = 1 := by
          unfold h2q3sBad; rw [if_pos]; exact ⟨hge, hne⟩
        rw [this, a11']
      · rw [k6 y (by omega), hfr y hy]
      · rw [m6, hm5]

/-- The facts about the cells and values of shell `dd`. -/
def H2q3sShellData (μ : ℕ → ℤ) (r : Set ℤ) (n u E L : ℕ) (R W Mk : ℕ → ℕ) : Prop :=
  ∀ dd, dd ≤ L → R dd ≤ n ∧ W dd ≤ n ∧ Mk dd < 2^n ∧ μ (u+dd+11) = R dd ∧
    μ (u+(L+12)+dd) = W dd ∧ μ (E+dd+2) = Mk dd ∧ ((u+dd+11 : ℕ) : ℤ) ∈ r ∧
    ((u+(L+12)+dd : ℕ) : ℤ) ∈ r ∧ ((E+dd+2 : ℕ) : ℤ) ∈ r

theorem h2q3sBadSum_le (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M2 n lo a1 a2 : ℕ) (R W Mk : ℕ → ℕ) (j : ℕ) :
    ∑ dd ∈ Finset.range j, h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd ≤ j := by
  calc _ ≤ ∑ dd ∈ Finset.range j, 1 := Finset.sum_le_sum fun dd _ => by
        unfold h2q3sBad; split_ifs <;> omega
    _ = j := by simp

theorem h2q3sShellLoop_iends {σ : State} {r : Set ℤ} {cnt : ℕ} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {u E X Y M2 lo a1 a2 n L : ℕ} {R W Mk : ℕ → ℕ} (hS : Std lim)
    (hcnt : H2q3sCntAt lim P cnt gf (d+1) n) (hd : d < lim.depth)
    (hX : X < 5^n) (hY : Y < 5^n) (hM2 : M2 < 2^n) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hn : ((2*n+3 : ℕ) : ℤ) ≤ lim.word)
    (hent : E + L + 3 ≤ lim.space) (hu : u + 12 + L + L + 1 < lim.space)
    (hdata : H2q3sShellData σ.mem r n u E L R W Mk)
    (l0 : σ.loc 0 = u) (l3 : σ.loc 3 = X) (l4 : σ.loc 4 = Y) (l5 : σ.loc 5 = M2)
    (l6 : σ.loc 6 = lo) (l7 : σ.loc 7 = a1) (l8 : σ.loc 8 = a2) (l9 : σ.loc 9 = L)
    (l10 : σ.loc 10 = n) (l11 : σ.loc 11 = 0) (l13 : σ.loc 13 = ((E : ℕ) : ℤ)) :
    IEnds lim P d (Stmt.for 12 (v 9 +' k 1) (h2q3sShellRound cnt)) σ r (900*(n+1)*(L+2))
      fun σ' r' => σ'.loc 11 = ((∑ dd ∈ Finset.range (L+1),
          h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  refine IEnds.for (i := 12) (hi := v 9 +' k 1)
    (fun j σ' r' => σ'.loc 0 = u ∧ σ'.loc 3 = X ∧ σ'.loc 4 = Y ∧ σ'.loc 5 = M2 ∧
      σ'.loc 6 = lo ∧ σ'.loc 7 = a1 ∧ σ'.loc 8 = a2 ∧ σ'.loc 9 = L ∧ σ'.loc 10 = n ∧
      σ'.loc 13 = ((E : ℕ) : ℤ) ∧
      σ'.loc 11 = ((∑ dd ∈ Finset.range j, h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) (L+1) (800*(n+1))
    ⟨by simpa using l0, by simpa using l3, by simpa using l4, by simpa using l5,
      by simpa using l6, by simpa using l7, by simpa using l8, by simpa using l9,
      by simpa using l10, by simpa using l13, by simp [l11], rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ' r' hj hc ⟨a0, a3, a4, a5, a6, a7, a8, a9, a10, a13, a11, am, rfl⟩
    have hjL : j ≤ L := by omega
    obtain ⟨hR, hW, hMk, mR, mW, mM, rR, rW, rM⟩ := hdata j hjL
    have key := h2q3sShellRound_iends (P := P) (d := d) (σ := σ') (r := r') (cnt := cnt)
      (gf := gf) (u := u) (E := E) (X := X) (Y := Y) (M2 := M2) (lo := lo) (a1 := a1)
      (a2 := a2) (n := n) (L := L) (j := j)
      (bad := ∑ dd ∈ Finset.range j, h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd) (R := R) (W := W)
      (Mk := Mk) hS hcnt hd hX hY hM2 ha1 ha2 hn hjL hR hW hMk (h2q3sBadSum_le gf X Y M2 n lo a1 a2
        R W Mk j) hent hu a0 a3 a4 a5 a6 a7 a8 a9 a10
      (by rw [a11]) hc a13 (by rw [am]; exact mR) (by rw [am]; exact mW) (by rw [am]; exact mM)
      rR rW rM
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨b11, bf, bm, rfl⟩
    refine ⟨(bf 12 (by omega)).trans hc, ?_⟩
    have upd : ∀ y, y ≠ 12 → ({σ'' with loc := Function.update σ''.loc 12 ((j:ℤ)+1)} : State).loc y
        = σ''.loc y := fun y hy => by simp [Function.update_apply, hy]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [upd 0 (by norm_num), bf 0 (by omega), a0]
    · rw [upd 3 (by norm_num), bf 3 (by omega), a3]
    · rw [upd 4 (by norm_num), bf 4 (by omega), a4]
    · rw [upd 5 (by norm_num), bf 5 (by omega), a5]
    · rw [upd 6 (by norm_num), bf 6 (by omega), a6]
    · rw [upd 7 (by norm_num), bf 7 (by omega), a7]
    · rw [upd 8 (by norm_num), bf 8 (by omega), a8]
    · rw [upd 9 (by norm_num), bf 9 (by omega), a9]
    · rw [upd 10 (by norm_num), bf 10 (by omega), a10]
    · rw [upd 13 (by norm_num), bf 13 (by omega), a13]
    · rw [upd 11 (by norm_num), b11, Finset.sum_range_succ]
    · show σ''.mem = σ.mem
      rw [bm, am]
  · rintro σ' r' hc ⟨a0, a3, a4, a5, a6, a7, a8, a9, a10, a13, a11, am, rfl⟩
    exact ⟨a11, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a3, a4, a5, a6, a7, a8, a9, a10, a13, a11, am, rfl⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, a9]
      refine ⟨trivial, by push_cast; omega, ?_⟩
      rw [abs_le]; push_cast; constructor <;> omega
    · simp [Expr.val, Op.eval, a9]
  · push_cast; omega
  · simp only [Expr.cost]
    nlinarith [Nat.zero_le L, Nat.zero_le n]

theorem h2q3sShell_iends {σ : State} {r : Set ℤ} {cnt : ℕ} {gf : ℕ → ℕ → ℕ → ℕ → ℕ}
    {u wi qc E X Y M2 lo a1 a2 n L : ℕ} {R W Mk : ℕ → ℕ} (hS : Std lim)
    (hcnt : H2q3sCntAt lim P cnt gf (d+1) n) (hd : d < lim.depth)
    (hX : X < 5^n) (hY : Y < 5^n) (hM2 : M2 < 2^n) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hn : ((2*n+3 : ℕ) : ℤ) ≤ lim.word) (hEd : E = wi + qc*(L+3))
    (hent : E + L + 3 ≤ lim.space) (hu : u + 12 + L + L + 1 < lim.space)
    (hdata : H2q3sShellData σ.mem r n u E L R W Mk)
    (mn : σ.mem u = n) (mL : σ.mem (u+2) = L) (ru : (u : ℤ) ∈ r) (ru2 : ((u+2 : ℕ) : ℤ) ∈ r)
    (l0 : σ.loc 0 = u) (l1 : σ.loc 1 = wi) (l2 : σ.loc 2 = qc) (l3 : σ.loc 3 = X)
    (l4 : σ.loc 4 = Y) (l5 : σ.loc 5 = M2) (l6 : σ.loc 6 = lo) (l7 : σ.loc 7 = a1)
    (l8 : σ.loc 8 = a2) :
    IEnds lim P d (h2q3sShellBody cnt) σ r (1000*(n+1)*(L+2)) fun σ' r' =>
      σ'.loc 0 = ((∑ dd ∈ Finset.range (L+1),
          h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hZ : 2 ≤ (n+1)*(L+2) := by nlinarith
  have e1 : 1000*(n+1)*(L+2) = 1000*((n+1)*(L+2)) := by ring
  have e2 : 900*(n+1)*(L+2) = 900*((n+1)*(L+2)) := by ring
  rw [e1]
  generalize (n+1)*(L+2) = Z at hZ e2 ⊢
  unfold h2q3sShellBody
  refine IEnds.setLdP2b (u+2) rfl (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, l0] <;> omega)
    (by simp [Expr.val, Op.eval, l0]) (by omega) ru2 (by simp [Expr.cost] <;> omega) ?_
  intro σ1 a9 k1 m1
  rw [mL] at a9
  have b0 : σ1.loc 0 = u := by rw [k1 0 (by norm_num), l0]
  refine IEnds.setLdP2b u rfl (by simp [Expr.Safe, b0]) (by simp [Expr.val, b0]) (by omega) ru
    (by simp [Expr.cost] <;> omega) ?_
  intro σ2 a10 k2 m2
  rw [m1, mn] at a10
  have c1 : σ2.loc 1 = wi := by rw [k2 1 (by norm_num), k1 1 (by norm_num), l1]
  have c2 : σ2.loc 2 = qc := by rw [k2 2 (by norm_num), k1 2 (by norm_num), l2]
  have c9 : σ2.loc 9 = L := by rw [k2 9 (by norm_num), a9]
  have hq : (qc : ℤ) * ((L : ℤ) + 3) = ((qc*(L+3) : ℕ) : ℤ) := by push_cast; ring
  have hqle : qc*(L+3) ≤ E := by omega
  refine IEnds.setSP2b ((E : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c1, c2, c9, hq]
    refine ⟨trivial, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try rw [abs_le]) <;>
      push_cast <;> omega
  · simp only [Expr.val, Op.eval, c1, c2, c9, hq]
    rw [hEd]; push_cast; ring
  intro σ3 a13 k3 m3
  refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  intro σ4 a11 k4 m4
  have fr : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 13 → y ≠ 11 → σ4.loc y = σ.loc y := by
    intro y h9 h10 h13 h11
    rw [k4 y h11, k3 y h13, k2 y h10, k1 y h9]
  have f0 : σ4.loc 0 = u := by rw [fr 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l0]
  have f3 : σ4.loc 3 = X := by rw [fr 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l3]
  have f4 : σ4.loc 4 = Y := by rw [fr 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l4]
  have f5 : σ4.loc 5 = M2 := by rw [fr 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l5]
  have f6 : σ4.loc 6 = lo := by rw [fr 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l6]
  have f7 : σ4.loc 7 = a1 := by rw [fr 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l7]
  have f8 : σ4.loc 8 = a2 := by rw [fr 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num), l8]
  have f9 : σ4.loc 9 = L := by rw [k4 9 (by norm_num), k3 9 (by norm_num), k2 9 (by norm_num), a9]
  have f10 : σ4.loc 10 = n := by rw [k4 10 (by norm_num), k3 10 (by norm_num), a10]
  have f13 : σ4.loc 13 = ((E : ℕ) : ℤ) := by rw [k4 13 (by norm_num), a13]
  have mm4 : σ4.mem = σ.mem := by rw [m4, m3, m2, m1]
  have hdata4 : H2q3sShellData σ4.mem r n u E L R W Mk := by rw [mm4]; exact hdata
  refine IEnds.seq (900*Z) ((h2q3sShellLoop_iends (σ := σ4) (r := r) (cnt := cnt) (gf := gf)
    (u := u) (E := E) (X := X) (Y := Y) (M2 := M2) (lo := lo) (a1 := a1) (a2 := a2) (n := n)
    (L := L) (R := R) (W := W) (Mk := Mk) hS hcnt hd hX hY hM2 ha1 ha2 hn hent hu hdata4
    f0 f3 f4 f5 f6 f7 f8 f9 f10 a11 f13).mono (by rw [e2]) (fun _ _ h => h)) ?_
    (by simp [Expr.cost] <;> omega)
  rintro σ5 r5 ⟨g11, gm, rfl⟩
  refine IEnds.setLP2b ((∑ dd ∈ Finset.range (L+1), h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd : ℕ) : ℤ)
    (by simp [Expr.Safe]) (by simp [Expr.val, g11]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  intro σ6 h0 k6 m6
  refine ⟨h0, ?_, rfl⟩
  rw [m6, gm, mm4]

theorem h2q3sCntAt_of {addr : ℕ} {term : Expr} {gf : ℕ → ℕ → ℕ → ℕ → ℕ} {n : ℕ}
    (hS : Std lim) (hterm : H2q3sTerm lim term gf)
    (hw : ((5^(n+1) : ℕ) : ℤ) ≤ lim.word) (hw2 : ((2^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hn : (n : ℤ) ≤ lim.word) (hP : P[addr]? = some (h2q3sCntBody term)) {d : ℕ} :
    H2q3sCntAt lim P addr gf d n := by
  intro μ r X Y M M2 hX hY hM hM2
  refine IMeets.of_body hP ((h2q3sCnt_iends (σ := ⟨frame [(X:ℤ),(Y:ℤ),(M:ℤ),(M2:ℤ),(n:ℤ)], μ⟩)
    (r := r) (term := term) (gf := gf) hS hterm hX hY hM hM2 hw hw2 hn (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])).mono le_rfl ?_)
  rintro σ' r' ⟨h0, hm, rfl⟩
  exact ⟨h0, hm, rfl⟩

theorem h2q3sShell_imeets {addr cnt : ℕ} {gf : ℕ → ℕ → ℕ → ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u wi qc E X Y M2 lo a1 a2 n L : ℕ} {R W Mk : ℕ → ℕ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3sShellBody cnt))
    (hcnt : H2q3sCntAt lim P cnt gf (d+1) n) (hd : d < lim.depth)
    (hX : X < 5^n) (hY : Y < 5^n) (hM2 : M2 < 2^n) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hn : ((2*n+3 : ℕ) : ℤ) ≤ lim.word) (hEd : E = wi + qc*(L+3))
    (hent : E + L + 3 ≤ lim.space) (hu : u + 12 + L + L + 1 < lim.space)
    (hdata : H2q3sShellData μ r n u E L R W Mk)
    (mn : μ u = n) (mL : μ (u+2) = L) (ru : (u : ℤ) ∈ r) (ru2 : ((u+2 : ℕ) : ℤ) ∈ r) :
    IMeets lim P addr d [(u : ℤ), (wi : ℤ), (qc : ℤ), (X : ℤ), (Y : ℤ), (M2 : ℤ), (lo : ℤ),
      (a1 : ℤ), (a2 : ℤ)] μ r (1000*(n+1)*(L+2))
      (fun ret μ' r' => ret = ((∑ dd ∈ Finset.range (L+1),
          h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine IMeets.of_body hP ((h2q3sShell_iends (σ := ⟨frame [(u:ℤ),(wi:ℤ),(qc:ℤ),(X:ℤ),(Y:ℤ),
    (M2:ℤ),(lo:ℤ),(a1:ℤ),(a2:ℤ)], μ⟩) (r := r) (cnt := cnt) (gf := gf) (u := u) (wi := wi)
    (qc := qc) (E := E) (X := X) (Y := Y) (M2 := M2) (lo := lo) (a1 := a1) (a2 := a2) (n := n)
    (L := L) (R := R) (W := W) (Mk := Mk) hS hcnt hd hX hY hM2 ha1 ha2 hn hEd hent hu hdata mn mL
    ru ru2 (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame])).mono le_rfl ?_)
  rintro σ' r' ⟨h0, hm, rfl⟩
  exact ⟨h0, hm, rfl⟩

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
# H2 / Q3, samples P2b: the context sum `Σ_{d ≥ lo} (a1 ρ_d + a2 w_d)`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The summand of shell `dd`. -/
def h2q3sSumT (lo a1 a2 : ℕ) (R W : ℕ → ℕ) (dd : ℕ) : ℕ :=
  if lo ≤ dd then a1 * R dd + a2 * W dd else 0

def h2q3sSumRound : Stmt :=
  .ite (v 6 <' v 1) .skip
    (.set 7 (M ((v 0 +' v 6) +' k 11)) ;;
     .set 8 (M ((v 0 +' (v 4 +' k 12)) +' v 6)) ;;
     .set 5 (v 5 +' (v 2 *' v 7 +' v 3 *' v 8)))

/-- `sumRW(u, lo, a1, a2)`. -/
def h2q3sSumBody : Stmt :=
  .set 4 (M (v 0 +' k 2)) ;; .set 5 (k 0) ;; Stmt.for 6 (v 4 +' k 1) h2q3sSumRound ;;
  .set 0 (v 5)

theorem h2q3sSumRound_iends {σ : State} {r : Set ℤ} {u lo a1 a2 n L j acc : ℕ} {R W : ℕ → ℕ}
    (hS : Std lim) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (hj : j ≤ L) (hR : R j ≤ n) (hW : W j ≤ n)
    (hacc : ((acc + 2*n + 3 : ℕ) : ℤ) ≤ lim.word)
    (hu : u + 12 + L + L + 1 < lim.space)
    (l0 : σ.loc 0 = u) (l1 : σ.loc 1 = lo) (l2 : σ.loc 2 = a1) (l3 : σ.loc 3 = a2)
    (l4 : σ.loc 4 = L) (l5 : σ.loc 5 = acc) (l6 : σ.loc 6 = j)
    (mR : σ.mem (u+j+11) = R j) (mW : σ.mem (u+(L+12)+j) = W j)
    (rR : ((u+j+11 : ℕ) : ℤ) ∈ r) (rW : ((u+(L+12)+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3sSumRound σ r 200 fun σ' r' =>
      σ'.loc 5 = ((acc + h2q3sSumT lo a1 a2 R W j : ℕ) : ℤ) ∧
      (∀ y, y ≤ 4 ∨ y = 6 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  unfold h2q3sSumRound
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l6, l1]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have hlt : j < lo := by
      have : (j : ℤ) < lo := by simpa [Cond.Holds, Expr.val, l6, l1] using hc
      exact_mod_cast this
    refine IEnds.skip ⟨?_, fun _ _ => rfl, rfl, rfl⟩
    have : h2q3sSumT lo a1 a2 R W j = 0 := by unfold h2q3sSumT; rw [if_neg]; omega
    rw [this, l5]; simp
  · intro hc
    have hge : lo ≤ j := by
      by_contra h; apply hc
      have : (j : ℤ) < lo := by exact_mod_cast (by omega : j < lo)
      simpa [Cond.Holds, Expr.val, l6, l1] using this
    refine IEnds.setLdP2b (u+j+11) rfl
      (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, l0, l6] <;> omega)
      (by simp [Expr.val, Op.eval, l0, l6] <;> omega) (by omega) rR
      (by simp [Expr.cost] <;> omega) ?_
    intro σ1 a7 k1 m1
    have b0 : σ1.loc 0 = u := by rw [k1 0 (by norm_num), l0]
    have b4 : σ1.loc 4 = L := by rw [k1 4 (by norm_num), l4]
    have b6 : σ1.loc 6 = j := by rw [k1 6 (by norm_num), l6]
    refine IEnds.setLdP2b (u+(L+12)+j) rfl
      (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, b0, b4, b6] <;> omega)
      (by simp [Expr.val, Op.eval, b0, b4, b6] <;> omega) (by omega) rW
      (by simp [Expr.cost] <;> omega) ?_
    intro σ2 a8 k2 m2
    have c2 : σ2.loc 2 = a1 := by rw [k2 2 (by norm_num), k1 2 (by norm_num), l2]
    have c3 : σ2.loc 3 = a2 := by rw [k2 3 (by norm_num), k1 3 (by norm_num), l3]
    have c5 : σ2.loc 5 = acc := by rw [k2 5 (by norm_num), k1 5 (by norm_num), l5]
    have c7 : σ2.loc 7 = R j := by rw [k2 7 (by norm_num), a7, mR]
    have c8 : σ2.loc 8 = W j := by rw [a8, m1, mW]
    have p1 : a1 * R j ≤ n := le_trans (Nat.mul_le_mul_right _ ha1 |>.trans (by omega)) hR
    have p2 : a2 * W j ≤ n := le_trans (Nat.mul_le_mul_right _ ha2 |>.trans (by omega)) hW
    have q1 : (σ2.loc 2) * (σ2.loc 7) = ((a1 * R j : ℕ) : ℤ) := by rw [c2, c7]; push_cast; ring
    have q2 : (σ2.loc 3) * (σ2.loc 8) = ((a2 * W j : ℕ) : ℤ) := by rw [c3, c8]; push_cast; ring
    have hT : h2q3sSumT lo a1 a2 R W j = a1 * R j + a2 * W j := by
      unfold h2q3sSumT; rw [if_pos hge]
    refine IEnds.setLP2b ((acc + h2q3sSumT lo a1 a2 R W j : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, q1, q2, c5]
      refine ⟨trivial, ⟨⟨trivial, trivial, ?_⟩, ⟨trivial, trivial, ?_⟩, ?_⟩, ?_⟩
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hacc ⊢; omega
      · rw [abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hacc ⊢; omega
      · rw [← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]; push_cast at hacc ⊢; omega
      · rw [← Nat.cast_add, ← Nat.cast_add, abs_of_nonneg (Int.natCast_nonneg _)]
        push_cast at hacc ⊢; omega
    · simp only [Expr.val, Op.eval, q1, q2, c5, hT]; push_cast; ring
    intro σ3 e5 k3 m3
    refine ⟨e5, fun y hy => ?_, ?_, rfl⟩
    · rw [k3 y (by omega), k2 y (by omega), k1 y (by omega)]
    · rw [m3, m2, m1]

/-- The context cells of the profile and the additions. -/
def H2q3sSumData (μ : ℕ → ℤ) (r : Set ℤ) (n u L : ℕ) (R W : ℕ → ℕ) : Prop :=
  ∀ dd, dd ≤ L → R dd ≤ n ∧ W dd ≤ n ∧ μ (u+dd+11) = R dd ∧ μ (u+(L+12)+dd) = W dd ∧
    ((u+dd+11 : ℕ) : ℤ) ∈ r ∧ ((u+(L+12)+dd : ℕ) : ℤ) ∈ r

theorem h2q3sSumT_le (lo a1 a2 n : ℕ) (R W : ℕ → ℕ) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1) (dd : ℕ)
    (hR : R dd ≤ n) (hW : W dd ≤ n) : h2q3sSumT lo a1 a2 R W dd ≤ 2*n := by
  unfold h2q3sSumT
  have p1 : a1 * R dd ≤ n := le_trans (Nat.mul_le_mul_right _ ha1 |>.trans (by omega)) hR
  have p2 : a2 * W dd ≤ n := le_trans (Nat.mul_le_mul_right _ ha2 |>.trans (by omega)) hW
  split_ifs <;> omega

theorem h2q3sSumSum_le (lo a1 a2 n L : ℕ) (R W : ℕ → ℕ) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hdata : ∀ dd, dd ≤ L → R dd ≤ n ∧ W dd ≤ n) (j : ℕ) (hj : j ≤ L+1) :
    ∑ dd ∈ Finset.range j, h2q3sSumT lo a1 a2 R W dd ≤ 2*n*j := by
  calc _ ≤ ∑ dd ∈ Finset.range j, 2*n := Finset.sum_le_sum fun dd hdd => by
        have := Finset.mem_range.mp hdd
        exact h2q3sSumT_le lo a1 a2 n R W ha1 ha2 dd (hdata dd (by omega)).1 (hdata dd (by omega)).2
    _ = 2*n*j := by simp [mul_comm]

theorem h2q3sSumLoop_iends {σ : State} {r : Set ℤ} {u lo a1 a2 n L : ℕ} {R W : ℕ → ℕ}
    (hS : Std lim) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hbig : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) (hu : u + 12 + L + L + 1 < lim.space)
    (hdata : H2q3sSumData σ.mem r n u L R W)
    (l0 : σ.loc 0 = u) (l1 : σ.loc 1 = lo) (l2 : σ.loc 2 = a1) (l3 : σ.loc 3 = a2)
    (l4 : σ.loc 4 = L) (l5 : σ.loc 5 = 0) :
    IEnds lim P d (Stmt.for 6 (v 4 +' k 1) h2q3sSumRound) σ r (300*(L+2))
      fun σ' r' => σ'.loc 5 = ((∑ dd ∈ Finset.range (L+1), h2q3sSumT lo a1 a2 R W dd : ℕ) : ℤ) ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hdn : ∀ dd, dd ≤ L → R dd ≤ n ∧ W dd ≤ n := fun dd h =>
    ⟨(hdata dd h).1, (hdata dd h).2.1⟩
  refine IEnds.for (i := 6) (hi := v 4 +' k 1)
    (fun j σ' r' => σ'.loc 0 = u ∧ σ'.loc 1 = lo ∧ σ'.loc 2 = a1 ∧ σ'.loc 3 = a2 ∧
      σ'.loc 4 = L ∧
      σ'.loc 5 = ((∑ dd ∈ Finset.range j, h2q3sSumT lo a1 a2 R W dd : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) (L+1) 200
    ⟨by simpa using l0, by simpa using l1, by simpa using l2, by simpa using l3,
      by simpa using l4, by simp [l5], rfl, rfl⟩ ?_ ?_ ?_ ?_ ?_
  · rintro j σ' r' hj hc ⟨a0, a1', a2', a3, a4, a5, am, rfl⟩
    have hjL : j ≤ L := by omega
    obtain ⟨hR, hW, mR, mW, rR, rW⟩ := hdata j hjL
    have hsum := h2q3sSumSum_le lo a1 a2 n L R W ha1 ha2 hdn j (by omega)
    have key := h2q3sSumRound_iends (P := P) (d := d) (σ := σ') (r := r') (u := u) (lo := lo)
      (a1 := a1) (a2 := a2) (n := n) (L := L) (j := j)
      (acc := ∑ dd ∈ Finset.range j, h2q3sSumT lo a1 a2 R W dd) (R := R) (W := W) hS ha1 ha2 hjL
      hR hW (by
        have : 2*n*j ≤ 2*n*(L+1) := Nat.mul_le_mul_left _ (by omega)
        push_cast at hbig ⊢; push_cast at hsum
        have h3 : ((2*n*j : ℕ) : ℤ) ≤ ((2*n*(L+1) : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at h3
        have h4 : ((∑ dd ∈ Finset.range j, h2q3sSumT lo a1 a2 R W dd : ℕ) : ℤ) ≤ ((2*n*j : ℕ) : ℤ) :=
          by exact_mod_cast hsum
        push_cast at h4
        have h5 : (2*(n:ℤ)*(L+1)) = 2*(n:ℤ)*j + 2*n*(L+1-j) := by ring
        have h6 : (0:ℤ) ≤ 2*n*((L:ℤ)+1-j) := by
          have : (j:ℤ) ≤ L + 1 := by exact_mod_cast (by omega : j ≤ L+1)
          nlinarith [Int.natCast_nonneg n]
        nlinarith [Int.natCast_nonneg n])
      hu a0 a1' a2' a3 a4 a5 hc (by rw [am]; exact mR) (by rw [am]; exact mW) rR rW
    refine key.mono (by omega) ?_
    rintro σ'' r'' ⟨b5, bf, bm, rfl⟩
    refine ⟨(bf 6 (by omega)).trans hc, ?_⟩
    have upd : ∀ y, y ≠ 6 → ({σ'' with loc := Function.update σ''.loc 6 ((j:ℤ)+1)} : State).loc y
        = σ''.loc y := fun y hy => by simp [Function.update_apply, hy]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
    · rw [upd 0 (by norm_num), bf 0 (by omega), a0]
    · rw [upd 1 (by norm_num), bf 1 (by omega), a1']
    · rw [upd 2 (by norm_num), bf 2 (by omega), a2']
    · rw [upd 3 (by norm_num), bf 3 (by omega), a3]
    · rw [upd 4 (by norm_num), bf 4 (by omega), a4]
    · rw [upd 5 (by norm_num), b5, Finset.sum_range_succ]
    · show σ''.mem = σ.mem
      rw [bm, am]
  · rintro σ' r' hc ⟨a0, a1', a2', a3, a4, a5, am, rfl⟩
    exact ⟨a5, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1', a2', a3, a4, a5, am, rfl⟩
    refine ⟨?_, ?_, reads_reg rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by push_cast; omega, ?_⟩
      rw [abs_le]; push_cast; constructor <;> omega
    · simp [Expr.val, Op.eval, a4]
  · push_cast; omega
  · simp only [Expr.cost]; nlinarith [Nat.zero_le L]

theorem h2q3sSum_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {u lo a1 a2 n L : ℕ} {R W : ℕ → ℕ}
    (hS : Std lim) (hP : P[addr]? = some h2q3sSumBody) (ha1 : a1 ≤ 1) (ha2 : a2 ≤ 1)
    (hbig : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) (hu : u + 12 + L + L + 1 < lim.space)
    (hdata : H2q3sSumData μ r n u L R W) (mL : μ (u+2) = L) (ru2 : ((u+2 : ℕ) : ℤ) ∈ r) :
    IMeets lim P addr d [(u : ℤ), (lo : ℤ), (a1 : ℤ), (a2 : ℤ)] μ r (400*(L+2))
      (fun ret μ' r' => ret = ((∑ dd ∈ Finset.range (L+1), h2q3sSumT lo a1 a2 R W dd : ℕ) : ℤ) ∧
        μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  refine IMeets.of_body hP ?_
  unfold h2q3sSumBody
  refine IEnds.setLdP2b (σ := ⟨frame [(u:ℤ),(lo:ℤ),(a1:ℤ),(a2:ℤ)], μ⟩) (u+2) rfl
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, frame] <;> omega)
    (by simp [Expr.val, Op.eval, frame]) (by omega) ru2 (by simp [Expr.cost] <;> omega) ?_
  intro σ1 a4 k1 m1
  simp only [] at a4 m1 k1
  rw [mL] at a4
  refine IEnds.setSP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  intro σ2 a5 k2 m2
  have f0 : σ2.loc 0 = u := by rw [k2 0 (by norm_num), k1 0 (by norm_num)]; simp [frame]
  have f1 : σ2.loc 1 = lo := by rw [k2 1 (by norm_num), k1 1 (by norm_num)]; simp [frame]
  have f2 : σ2.loc 2 = a1 := by rw [k2 2 (by norm_num), k1 2 (by norm_num)]; simp [frame]
  have f3 : σ2.loc 3 = a2 := by rw [k2 3 (by norm_num), k1 3 (by norm_num)]; simp [frame]
  have f4 : σ2.loc 4 = L := by rw [k2 4 (by norm_num), a4]
  have mm2 : σ2.mem = μ := by rw [m2, m1]
  have hdata2 : H2q3sSumData σ2.mem r n u L R W := by rw [mm2]; exact hdata
  refine IEnds.seq (300*(L+2)) (h2q3sSumLoop_iends (σ := σ2) (r := r) (u := u) (lo := lo)
    (a1 := a1) (a2 := a2) (n := n) (L := L) (R := R) (W := W) hS ha1 ha2 hbig hu hdata2 f0 f1 f2
    f3 f4 a5) ?_ (by simp [Expr.cost] <;> omega)
  rintro σ3 r3 ⟨g5, gm, rfl⟩
  refine IEnds.setLP2b ((∑ dd ∈ Finset.range (L+1), h2q3sSumT lo a1 a2 R W dd : ℕ) : ℤ)
    (by simp [Expr.Safe]) (by simp [Expr.val, g5]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  intro σ4 h0 k4 m4
  refine ⟨h0, ?_, rfl⟩
  rw [m4, gm, mm2]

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
# H2 / Q3, samples P2b: the scans as cardinalities
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3s_letter_inj (a b : Ltr) : h2QLetter a = h2QLetter b ↔ a = b := by
  rcases a with _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s_code_none (n : ℕ) : h2Q3WordCode (fun _ : Fin n => (none : Ltr)) = 0 := by
  simp [h2Q3WordCode, h2QLetter]

theorem h2q3s_mask_empty (n : ℕ) : h2Q3Mask (∅ : Finset (Fin n)) = 0 := by
  simp [h2Q3Mask]

theorem h2q3sS_eq {n : ℕ} (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (a b : Word n) (s t : Finset (Fin n)) :
    h2q3sS gf (h2Q3WordCode a) (h2Q3WordCode b) (h2Q3Mask s) (h2Q3Mask t) n =
      ∑ i : Fin n, gf (h2QLetter (a i)) (h2QLetter (b i)) (if i ∈ s then 1 else 0)
        (if i ∈ t then 1 else 0) := by
  unfold h2q3sS
  rw [← Fin.sum_univ_eq_sum_range (fun i => gf (h2q3sDg (h2Q3WordCode a) i)
    (h2q3sDg (h2Q3WordCode b) i) (h2q3sBt (h2Q3Mask s) i) (h2q3sBt (h2Q3Mask t) i)) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2Q3S_code_digit, h2Q3S_code_digit, h2q3s_mask_bit, h2q3s_mask_bit]

theorem h2q3s_sum_card {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∑ i : Fin n, (if P i then 1 else 0) = (Finset.univ.filter P).card :=
  (Finset.card_filter _ _).symm


theorem h2q3sK0 {n : ℕ} (x : Word n) (s : Finset (Fin n)) :
    h2q3sS h2q3sG0 (h2Q3WordCode x) 0 (h2Q3Mask s) 0 n = (s.filter fun i => x i ≠ none).card := by
  have := h2q3sS_eq h2q3sG0 x (fun _ => none) s ∅
  rw [h2q3s_code_none, h2q3s_mask_empty] at this
  rw [this]
  have hK : (s.filter fun i => x i ≠ none) = Finset.univ.filter (fun i => i ∈ s ∧ x i ≠ none) := by
    ext i; simp
  rw [hK, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (x i)
  unfold h2q3sG0
  by_cases hi : i ∈ s <;> by_cases hx : x i = none <;> simp_all [h2QLetter]

theorem h2q3sK1 {n : ℕ} (x y : Word n) :
    h2q3sS h2q3sG1 (h2Q3WordCode x) (h2Q3WordCode y) 0 0 n =
      (Finset.univ.filter fun i => x i ≠ none ∧ y i ≠ x i).card := by
  have := h2q3sS_eq h2q3sG1 x y ∅ ∅
  rw [h2q3s_mask_empty] at this
  rw [this, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (x i)
  have hj := h2q3s_letter_inj (y i) (x i)
  unfold h2q3sG1
  by_cases hx : x i = none <;> by_cases hy : y i = x i <;> simp_all

theorem h2q3sK2 {n : ℕ} (x : Word n) :
    h2q3sS h2q3sG2 (h2Q3WordCode x) 0 0 0 n = (Finset.univ.filter fun i => x i = none).card := by
  have := h2q3sS_eq h2q3sG2 x (fun _ => none) ∅ ∅
  rw [h2q3s_code_none, h2q3s_mask_empty] at this
  rw [this, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (x i)
  unfold h2q3sG2
  by_cases hx : x i = none <;> simp_all

theorem h2q3sK3 {n : ℕ} (k w : Word n) :
    h2q3sS h2q3sG3 (h2Q3WordCode k) (h2Q3WordCode w) 0 0 n =
      (Finset.univ.filter fun i => k i = none ∧ w i ≠ none).card := by
  have := h2q3sS_eq h2q3sG3 k w ∅ ∅
  rw [h2q3s_mask_empty] at this
  rw [this, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (k i)
  have hz2 := h2q3s_letter_zero (w i)
  unfold h2q3sG3
  by_cases hx : k i = none <;> by_cases hy : w i = none <;> simp_all

theorem h2q3sK5 {n : ℕ} (b w : Word n) (s E : Finset (Fin n)) :
    h2q3sS h2q3sG5 (h2Q3WordCode b) (h2Q3WordCode w) (h2Q3Mask s) (h2Q3Mask E) n =
      (s.filter fun i => (i ∈ E ∨ b i = none) ∧ w i ≠ none).card := by
  have := h2q3sS_eq h2q3sG5 b w s E
  rw [this]
  have hK : (s.filter fun i => (i ∈ E ∨ b i = none) ∧ w i ≠ none) =
      Finset.univ.filter (fun i => i ∈ s ∧ (i ∈ E ∨ b i = none) ∧ w i ≠ none) := by
    ext i; simp
  rw [hK, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (b i)
  have hz2 := h2q3s_letter_zero (w i)
  unfold h2q3sG5
  by_cases h1 : i ∈ s <;> by_cases h2 : i ∈ E <;> by_cases h3 : b i = none <;>
    by_cases h4 : w i = none <;> simp_all

theorem h2q3sK6 {n : ℕ} (b w : Word n) (E : Finset (Fin n)) :
    h2q3sS h2q3sG6 (h2Q3WordCode b) (h2Q3WordCode w) 0 (h2Q3Mask E) n =
      (Finset.univ.filter fun i => i ∉ E ∧ b i ≠ none ∧ w i ≠ b i).card := by
  have := h2q3sS_eq h2q3sG6 b w ∅ E
  rw [h2q3s_mask_empty] at this
  rw [this, ← h2q3s_sum_card]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hz := h2q3s_letter_zero (b i)
  have hj := h2q3s_letter_inj (w i) (b i)
  unfold h2q3sG6
  by_cases h2 : i ∈ E <;> by_cases h3 : b i = none <;> by_cases h4 : w i = b i <;> simp_all

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the conjunction of register equalities
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `loc 0 := [all pairs equal]`. -/
def h2q3sAndEq : List (ℕ × ℕ) → Stmt
  | [] => .set 0 (k 1)
  | (a, b) :: t => .ite (v a =' v b) (h2q3sAndEq t) (.set 0 (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sAndEq_iends (hS : Std lim) : ∀ (l : List (ℕ × ℕ)) {σ : State} {r : Set ℤ},
    IEnds lim P d (h2q3sAndEq l) σ r (6*l.length+4) fun σ' r' =>
      σ'.loc 0 = (if ∀ p ∈ l, σ.loc p.1 = σ.loc p.2 then 1 else 0) ∧
      (∀ y, y ≠ 0 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r
  | [], σ, r => by
    have h100 := hS.const_le
    refine IEnds.setLP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    intro σ' e1 k1 m1
    exact ⟨by simp [e1], k1, m1, rfl⟩
  | (a, b) :: t, σ, r => by
    have h100 := hS.const_le
    unfold h2q3sAndEq
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hc
      have hab : σ.loc a = σ.loc b := by simpa [Cond.Holds, Expr.val] using hc
      refine (h2q3sAndEq_iends hS t (σ := σ) (r := r)).mono (by simp [Cond.cost] <;> omega) ?_
      rintro σ' r' ⟨h0, hk, hm, hr⟩
      refine ⟨?_, hk, hm, hr⟩
      rw [h0]
      have : (∀ p ∈ (a, b) :: t, σ.loc p.1 = σ.loc p.2) ↔ ∀ p ∈ t, σ.loc p.1 = σ.loc p.2 := by
        constructor
        · intro h p hp; exact h p (by simp [hp])
        · intro h p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hab
          · exact h p hp
      simp only [this]
    · intro hc
      have hab : σ.loc a ≠ σ.loc b := by intro h; apply hc; simp [Cond.Holds, Expr.val, h]
      refine IEnds.setLP2b 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
        (by simp [Expr.cost, Cond.cost] <;> omega) ?_
      intro σ' e1 k1 m1
      refine ⟨?_, k1, m1, rfl⟩
      have hn : ¬ (∀ p ∈ (a, b) :: t, σ.loc p.1 = σ.loc p.2) := fun h => hab (h (a, b) (by simp))
      rw [e1, if_neg hn]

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
# H2 / Q3, samples P2b: reading the context, the catalog and the word table
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section


section

variable {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {catJ catL K tK tR : ℕ}


theorem h2q3sCtx_rho (dd : ℕ) (hd : dd < U.L+1) :
    (h2Q3SCtxWords U A ρ catJ catL K tK tR)[11+dd]? = some ((ρ ⟨dd, hd⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil]
  rw [show 11 + dd - (0+1+1+1+1+1+1+1+1+1+1+1) = dd by omega]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_ofFn]
  simp [List.ofFnNthVal, hd]

theorem h2q3sCtx_w (dd : ℕ) (hd : dd < U.L+1) :
    (h2Q3SCtxWords U A ρ catJ catL K tK tR)[11+(U.L+1)+dd]? = some ((A.w ⟨dd, hd⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [List.length_cons, List.length_nil]
  rw [show 11 + (U.L+1) + dd - (0+1+1+1+1+1+1+1+1+1+1+1) = (U.L+1) + dd by omega]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_ofFn]
  rw [show (U.L+1) + dd - (U.L+1) = dd by omega]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_ofFn]
  simp [List.ofFnNthVal, hd]

theorem h2q3sCtx_head (i : ℕ) (hi : i < 11) :
    (h2Q3SCtxWords U A ρ catJ catL K tK tR)[i]? =
      [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),
        (catL : ℤ),((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)][i]? := by
  unfold h2Q3SCtxWords
  rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by simp; omega)]

theorem h2q3s_seg_get' {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) (i : ℕ) (z : ℤ)
    (hz : l[i]? = some z) : μ (a+i) = z := by
  obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp hz
  rw [h.get hlt, hv]

theorem h2q3sCtx_facts {μ : ℕ → ℤ} {r : Set ℤ} {u top : ℕ}
    (hC : H2Q3SCtxAt U A ρ μ r u top) : ∃ catJ : ℕ,
    μ u = U.n ∧ μ (u+1) = U.h ∧ μ (u+2) = U.L ∧ μ (u+3) = A.j ∧ μ (u+4) = catJ ∧
    (∀ a, a < h2Q3SCtxW U.L → ((u+a : ℕ) : ℤ) ∈ r) ∧ u + h2Q3SCtxW U.L ≤ top ∧
    (∀ dd (hd : dd < U.L+1), μ (u+dd+11) = ρ ⟨dd, hd⟩ ∧ μ (u+(U.L+12)+dd) = A.w ⟨dd, hd⟩) ∧
    (∀ p : A.Pre, μ (catJ + p.val*(U.L+2)) = h2Q3Mask (A.erased p) ∧
      ((catJ + p.val*(U.L+2) : ℕ) : ℤ) ∈ r ∧ catJ + p.val*(U.L+2) < top) := by
  obtain ⟨catJ, catL, hSeg, hIn, hSegJ, hInJ, -, -, -, -⟩ := hC
  refine ⟨catJ, ?_, ?_, ?_, ?_, ?_, ?_, hIn.2.1, ?_, ?_⟩
  · have := h2q3s_seg_get' hSeg 0 _ (by rw [h2q3sCtx_head 0 (by norm_num)]; rfl)
    simpa using this
  · have := h2q3s_seg_get' hSeg 1 _ (by rw [h2q3sCtx_head 1 (by norm_num)]; rfl)
    simpa using this
  · have := h2q3s_seg_get' hSeg 2 _ (by rw [h2q3sCtx_head 2 (by norm_num)]; rfl)
    simpa using this
  · have := h2q3s_seg_get' hSeg 3 _ (by rw [h2q3sCtx_head 3 (by norm_num)]; rfl)
    simpa using this
  · have := h2q3s_seg_get' hSeg 4 _ (by rw [h2q3sCtx_head 4 (by norm_num)]; rfl)
    simpa using this
  · intro a ha
    have := hIn.2.2 (a : ℤ) (Int.natCast_nonneg a) (by exact_mod_cast ha)
    simpa using this
  · intro dd hd
    have h1 := h2q3s_seg_get' hSeg (11+dd) _ (h2q3sCtx_rho dd hd)
    have h2 := h2q3s_seg_get' hSeg (11+(U.L+1)+dd) _ (h2q3sCtx_w dd hd)
    rw [show u+dd+11 = u+(11+dd) by ring, show u+(U.L+12)+dd = u+(11+(U.L+1)+dd) by ring]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · intro p
    have hl : ∀ x ∈ U.catalog A.j, (h2Q3HistWords U.L x).length = U.L+2 := by
      intro x _; simp [h2Q3HistWords]
    have hp : p.val < (U.catalog A.j).length := p.2
    have hget := h2Q3S_getElem?_flatMap_blocks (U.catalog A.j) (h2Q3HistWords U.L) (U.L+2) hl
      p.val 0 hp (by omega)
    have hz : ((U.catalog A.j).flatMap (h2Q3HistWords U.L))[p.val*(U.L+2)+0]? =
        some ((h2Q3Mask (A.erased p) : ℕ) : ℤ) := by
      rw [hget]
      simp [h2Q3HistWords, UnitAct.erased, UnitAct.pre, List.get_eq_getElem]
    refine ⟨?_, ?_, ?_⟩
    · have := h2q3s_seg_get' hSegJ (p.val*(U.L+2)+0) _ hz
      simpa using this
    · have hlt : p.val*(U.L+2) < (U.L+2)*(U.catalog A.j).length := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hp (by omega)
      have := hInJ.2.2 ((p.val*(U.L+2) : ℕ) : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast hlt)
      simpa using this
    · have hlt : p.val*(U.L+2) < (U.L+2)*(U.catalog A.j).length := by
        rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left hp (by omega)
      have := hInJ.2.1
      omega

theorem h2q3sWi_facts {μ : ℕ → ℤ} {r : Set ℤ} {wi : ℕ}
    (hW : H2Q3SWiAt U A μ r wi) (q : Word U.n) :
    μ (wi + h2Q3WordCode q*(U.L+3) + 1) = (if (U.fullPath q).isSome then 1 else 0) ∧
    ((wi + h2Q3WordCode q*(U.L+3) + 1 : ℕ) : ℤ) ∈ r ∧
    (∀ dd (hd : dd < U.L+1), μ (wi + h2Q3WordCode q*(U.L+3) + dd + 2) =
        h2Q3Mask (U.shell q ⟨dd, hd⟩) ∧
      ((wi + h2Q3WordCode q*(U.L+3) + dd + 2 : ℕ) : ℤ) ∈ r) := by
  obtain ⟨hs, hsp⟩ := hW q
  refine ⟨?_, ?_, ?_⟩
  · have := h2q3s_seg_get' hs 1 (if (U.fullPath q).isSome then 1 else 0) (by simp [h2Q3SWiWords])
    have e : wi + h2Q3WordCode q*(U.L+3) + 1 = wi + h2Q3WordCode q*(U.L+3) + 1 := rfl
    split_ifs at this ⊢ <;> simpa using this
  · have := hsp 1 (by norm_num) (by omega)
    simpa [add_assoc] using this
  · intro dd hd
    refine ⟨?_, ?_⟩
    · have := h2q3s_seg_get' hs (2+dd) ((h2Q3Mask (U.shell q ⟨dd, hd⟩) : ℕ) : ℤ) (by
        unfold h2Q3SWiWords
        rw [show 2+dd = dd+1+1 by ring]
        simp only [List.getElem?_cons_succ]
        rw [List.getElem?_ofFn]
        simp [List.ofFnNthVal, hd])
      have e : wi + h2Q3WordCode q*(U.L+3) + dd + 2 = wi + h2Q3WordCode q*(U.L+3) + (2+dd) := by ring
      rw [e]; exact_mod_cast this
    · have := hsp ((2+dd : ℕ) : ℤ) (Int.natCast_nonneg _) (by push_cast; omega)
      have e : wi + h2Q3WordCode q*(U.L+3) + dd + 2 = wi + h2Q3WordCode q*(U.L+3) + (2+dd) := by ring
      rw [e]; simpa using this

theorem h2q3s_unitWord_facts (n L : ℕ) :
    5^(n+1) ≤ h2Q3SUnitWord n L ∧ 2^(n+1) ≤ h2Q3SUnitWord n L ∧
    2*n*(L+1)+3 ≤ h2Q3SUnitWord n L ∧ L+1 ≤ h2Q3SUnitWord n L ∧
      4*n*(L+1)+3 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have hA0 : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have hB0 : 0 < 2^(14*n+10) := by positivity
  have hAB : 2^(14*n+10) ≤ (n+2)^(L+8) * 2^(14*n+10) := Nat.le_mul_of_pos_left _ (by omega)
  have h5 : 5^(n+1) ≤ 2^(14*n+10) := by
    calc 5^(n+1) ≤ 8^(n+1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(3*(n+1)) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2^(n+1) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA1 : L+1 ≤ (n+2)^(L+8) := by
    calc L+1 ≤ 2^(L+1) := (Nat.lt_two_pow_self).le
      _ ≤ (n+2)^(L+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (n+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
  have hB1 : (n+1)*4 ≤ 2^(14*n+10) := by
    calc (n+1)*4 ≤ 2^n*4 := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := n))
      _ = 2^(n+2) := by ring
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hAB' : (n+2)^(L+8) ≤ (n+2)^(L+8) * 2^(14*n+10) := Nat.le_mul_of_pos_right _ hB0
  have hbig4 : 4*n*(L+1)+3 ≤ h2Q3SUnitWord n L := by
    calc 4*n*(L+1)+3 ≤ (n+1)*4*(L+1) := by nlinarith
      _ ≤ 2^(14*n+10) * (n+2)^(L+8) := Nat.mul_le_mul hB1 hA1
      _ = _ := mul_comm _ _
  refine ⟨h5.trans hAB, h2.trans hAB, le_trans (by nlinarith) hbig4, hA1.trans hAB', hbig4⟩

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
# H2 / Q3, samples P2b: the data of the shell loops from the context and the word table
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- A function on `Fin (L+1)` extended by `0`. -/
def h2q3sExt {L : ℕ} (f : Fin (L+1) → ℕ) : ℕ → ℕ := fun dd => if h : dd < L+1 then f ⟨dd, h⟩ else 0

section

variable {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ}

/-- The shell data of a query word, from the context and the table facts. -/
theorem h2q3sShellData_mk {μ : ℕ → ℤ} {r : Set ℤ} {u wi top : ℕ} (q : Word U.n)
    (hb : ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n)
    (hC : H2Q3SCtxAt U A ρ μ r u top) (hW : H2Q3SWiAt U A μ r wi) :
    H2q3sShellData μ r U.n u (wi + h2Q3WordCode q*(U.L+3)) U.L (h2q3sExt ρ) (h2q3sExt A.w)
      (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) := by
  obtain ⟨catJ, -, -, -, -, -, hspan, -, hcell, -⟩ := h2q3sCtx_facts hC
  obtain ⟨-, -, hsh⟩ := h2q3sWi_facts hW q
  intro dd hdd
  have hd : dd < U.L+1 := by omega
  obtain ⟨c1, c2⟩ := hcell dd hd
  obtain ⟨s1, s2⟩ := hsh dd hd
  have e1 := hspan (dd+11) (by unfold h2Q3SCtxW; omega)
  have e2 := hspan (dd+11+(U.L+1)) (by unfold h2Q3SCtxW; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h2q3sExt, hd, dite_true]; exact (hb _).1
  · simp only [h2q3sExt, hd, dite_true]; exact (hb _).2
  · simp only [h2q3sExt, hd, dite_true]; exact h2Q3S_mask_lt _
  · simp only [h2q3sExt, hd, dite_true]; exact c1
  · simp only [h2q3sExt, hd, dite_true]; exact c2
  · simp only [h2q3sExt, hd, dite_true]; exact s1
  · rw [show u+dd+11 = u+(dd+11) by ring]; exact e1
  · rw [show u+(U.L+12)+dd = u+(dd+11+(U.L+1)) by ring]; exact e2
  · exact s2

/-- The sum data of the context. -/
theorem h2q3sSumData_mk {μ : ℕ → ℤ} {r : Set ℤ} {u top : ℕ}
    (hb : ∀ d : Fin (U.L+1), ρ d ≤ U.n ∧ A.w d ≤ U.n)
    (hC : H2Q3SCtxAt U A ρ μ r u top) :
    H2q3sSumData μ r U.n u U.L (h2q3sExt ρ) (h2q3sExt A.w) := by
  obtain ⟨catJ, -, -, -, -, -, hspan, -, hcell, -⟩ := h2q3sCtx_facts hC
  intro dd hdd
  have hd : dd < U.L+1 := by omega
  obtain ⟨c1, c2⟩ := hcell dd hd
  have e1 := hspan (dd+11) (by unfold h2Q3SCtxW; omega)
  have e2 := hspan (dd+11+(U.L+1)) (by unfold h2Q3SCtxW; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h2q3sExt, hd, dite_true]; exact (hb _).1
  · simp only [h2q3sExt, hd, dite_true]; exact (hb _).2
  · simp only [h2q3sExt, hd, dite_true]; exact c1
  · simp only [h2q3sExt, hd, dite_true]; exact c2
  · rw [show u+dd+11 = u+(dd+11) by ring]; exact e1
  · rw [show u+(U.L+12)+dd = u+(dd+11+(U.L+1)) by ring]; exact e2

theorem h2q3sBadSum_zero_iff {m : ℕ} (B : ℕ → ℕ) :
    ∑ dd ∈ Finset.range m, B dd = 0 ↔ ∀ dd, dd < m → B dd = 0 := by
  rw [Finset.sum_eq_zero_iff]; simp

section
variable {lim : Limits}

/-- The common facts of the unit word. -/
theorem h2q3s_limFacts {U : UnitSpec} (h : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word) :
    ((5^(U.n+1) : ℕ) : ℤ) ≤ lim.word ∧ ((2^(U.n+1) : ℕ) : ℤ) ≤ lim.word ∧
    ((2*U.n+3 : ℕ) : ℤ) ≤ lim.word ∧ ((2*U.n*(U.L+1)+3 : ℕ) : ℤ) ≤ lim.word ∧
    (U.n : ℤ) ≤ lim.word ∧ ((U.L+1 : ℕ) : ℤ) ≤ lim.word ∧
    ((4*U.n*(U.L+1)+3 : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨a, b, c, e, f4⟩ := h2q3s_unitWord_facts U.n U.L
  have h' : ∀ m : ℕ, m ≤ h2Q3SUnitWord U.n U.L → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) h
  refine ⟨h' _ a, h' _ b, h' _ ?_, h' _ c, h' _ ?_, h' _ e, h' _ f4⟩
  · have : 2*U.n+3 ≤ 2*U.n*(U.L+1)+3 := by nlinarith
    omega
  · have : 2*U.n+3 ≤ 2*U.n*(U.L+1)+3 := by nlinarith
    omega

end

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
# H2 / Q3, samples P2b: step helpers for the predicate bodies
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := mem[v 0 + off]` followed by `s`. -/
theorem IEnds.ldOP2b {σ : State} {r : Set ℤ} {T x off u : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hS : Std lim) {z : ℤ} (l0 : σ.loc 0 = u)
    (hz : σ.mem (u+off) = z) (hr : ((u+off : ℕ) : ℤ) ∈ r) (hsp : u+off < lim.space)
    (hoff : off ≤ 100) (hT : 8 ≤ T)
    (h : ∀ σ' : State, σ'.loc x = z → (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = σ.mem →
      IEnds lim P d s σ' r (T-5) Q) :
    IEnds lim P d (.set x (M (v 0 +' k off)) ;; s) σ r T Q := by
  have h100 := hS.const_le
  have hsp' := hS.space_le
  refine IEnds.setLdP2b (u+off) rfl ?_ ?_ hsp hr (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, abs_le, l0]; omega
  · simp [Expr.val, Op.eval, l0]
  · intro σ' e1 k1 m1
    have := h σ' (by rw [e1, hz]) k1 m1
    simpa [Expr.cost] using this

/-- A call with register arguments, followed by `s`. -/
theorem IEnds.callVP2b {σ : State} {r : Set ℤ} {T p x : ℕ} {regs : List ℕ} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hv : regs.map (fun i => σ.loc i) = vals) (hw : ∀ z ∈ vals, |z| ≤ lim.word)
    (hd : d < lim.depth) (hT : regs.length+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → ∀ σ' : State, σ'.loc x = ret →
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) → σ'.mem = μ' →
      IEnds lim P d s σ' r' (T-(regs.length+2+T')) Q) :
    IEnds lim P d (.call p (regs.map v) x ;; s) σ r T Q := by
  have hc : ((regs.map v).map Expr.cost).sum = regs.length := by
    simp [Function.comp_def, Expr.cost, List.sum_const_nat]
  refine IEnds.callSP2b (args := regs.map v) hp ?_ ?_ ?_ hd (by rw [hc]; exact hT) ?_
  · intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have : σ.loc i ∈ vals := by rw [← hv]; exact List.mem_map.mpr ⟨i, hi, rfl⟩
    simpa [Expr.Safe] using hw _ this
  · rw [← hv]; simp [Function.comp_def, Expr.val]
  · intro e he
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp he
    exact reads_reg rfl
  · intro ret μ' r' hR σ' g k m
    rw [hc]
    exact h ret μ' r' hR σ' g k m

/-- The common prologue: `n, h, L, j, catJ` into registers `7..11`, and `0` into `13`. -/
def h2q3sPre : Stmt :=
  .set 7 (M (v 0 +' k 0)) ;; .set 8 (M (v 0 +' k 1)) ;; .set 9 (M (v 0 +' k 2)) ;;
  .set 10 (M (v 0 +' k 3)) ;; .set 11 (M (v 0 +' k 4)) ;; .set 13 (k 0)

theorem h2q3sPre_iends {σ : State} {r : Set ℤ} {u n h L j catJ : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = u) (hu : u + 12 + L + L + 1 < lim.space)
    (m0 : σ.mem u = n) (m1 : σ.mem (u+1) = h) (m2 : σ.mem (u+2) = L) (m3 : σ.mem (u+3) = j)
    (m4 : σ.mem (u+4) = catJ) (r0 : (u : ℤ) ∈ r) (r1 : ((u+1 : ℕ) : ℤ) ∈ r)
    (r2 : ((u+2 : ℕ) : ℤ) ∈ r) (r3 : ((u+3 : ℕ) : ℤ) ∈ r) (r4 : ((u+4 : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3sPre σ r 60 fun σ' r' =>
      σ'.loc 7 = n ∧ σ'.loc 8 = h ∧ σ'.loc 9 = L ∧ σ'.loc 10 = j ∧ σ'.loc 11 = catJ ∧
      σ'.loc 13 = 0 ∧ (∀ y, y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 13 →
        σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  unfold h2q3sPre
  refine IEnds.ldOP2b hS l0 (z := (n : ℤ)) (by simpa using m0) (by simpa using r0) (by omega)
    (by norm_num) (by norm_num) ?_
  intro σ1 a1 k1 mm1
  have l1 : σ1.loc 0 = u := by rw [k1 0 (by norm_num), l0]
  refine IEnds.ldOP2b hS l1 (z := (h : ℤ)) (by rw [mm1]; exact m1) r1 (by omega)
    (by norm_num) (by norm_num) ?_
  intro σ2 a2 k2 mm2
  have l2 : σ2.loc 0 = u := by rw [k2 0 (by norm_num), l1]
  refine IEnds.ldOP2b hS l2 (z := (L : ℤ)) (by rw [mm2, mm1]; exact m2) r2 (by omega)
    (by norm_num) (by norm_num) ?_
  intro σ3 a3 k3 mm3
  have l3 : σ3.loc 0 = u := by rw [k3 0 (by norm_num), l2]
  refine IEnds.ldOP2b hS l3 (z := (j : ℤ)) (by rw [mm3, mm2, mm1]; exact m3) r3 (by omega)
    (by norm_num) (by norm_num) ?_
  intro σ4 a4 k4 mm4
  have l4 : σ4.loc 0 = u := by rw [k4 0 (by norm_num), l3]
  refine IEnds.ldOP2b hS l4 (z := (catJ : ℤ)) (by rw [mm4, mm3, mm2, mm1]; exact m4) r4 (by omega)
    (by norm_num) (by norm_num) ?_
  intro σ5 a5 k5 mm5
  refine IEnds.setLP2b 0 (by simp [Expr.Safe] <;> omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  intro σ6 a6 k6 mm6
  refine ⟨?_, ?_, ?_, ?_, ?_, a6, ?_, ?_, rfl⟩
  · rw [k6 7 (by norm_num), k5 7 (by norm_num), k4 7 (by norm_num), k3 7 (by norm_num),
      k2 7 (by norm_num), a1]
  · rw [k6 8 (by norm_num), k5 8 (by norm_num), k4 8 (by norm_num), k3 8 (by norm_num), a2]
  · rw [k6 9 (by norm_num), k5 9 (by norm_num), k4 9 (by norm_num), a3]
  · rw [k6 10 (by norm_num), k5 10 (by norm_num), a4]
  · rw [k6 11 (by norm_num), a5]
  · intro y h7 h8 h9 h10 h11 h13
    rw [k6 y h13, k5 y h11, k4 y h10, k3 y h9, k2 y h8, k1 y h7]
  · rw [mm6, mm5, mm4, mm3, mm2, mm1]

end

-- Carry facts about registers across a step (`k` is the preservation fact).
set_option hygiene false in
macro "carry " k:ident " [" ns:num,* "]" : tactic => do
  let tacs ← ns.getElems.mapM fun (n : Lean.TSyntax `num) => do
    let nm := Lean.mkIdent (Lean.Name.mkSimple s!"f{n.getNat}")
    `(tactic| have $nm := ($k $n (by norm_num)).trans $nm)
  `(tactic| ($[$tacs]*))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (definitions, environment, arithmetic)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1lt_room (M k cap : ℕ) (hcap : cap ≤ 2^(M+k)) :
    (M+k)*(M+k)+cap*(M+k)+cap+7+M+M+M*M + (4*((M+k)*(M+k)+1)+2*(M+k)+(M+k)*(M+k)) ≤
      h2q3k1a2GoodScr (M+k) := by
  unfold h2q3k1a2GoodScr
  have hX : 1 ≤ 2^(M+k) := Nat.one_le_two_pow
  have hMM : M*M ≤ (M+k)*(M+k) := Nat.mul_le_mul (by omega) (by omega)
  have hc : cap*(M+k) ≤ 2^(M+k)*(M+k) := Nat.mul_le_mul_right _ hcap
  generalize 2^(M+k) = X at *
  nlinarith [Nat.zero_le (X*(M+k)), Nat.zero_le (X*(M+k)*(M+k)), Nat.zero_le ((M+k)*(M+k)),
    Nat.zero_le (X*(M+k)*(M+k)*16), Nat.zero_le (X*(M+k)*16)]

/-- The registers of the driver (after the prefix), as integers. -/
def h2q3k1ltRegs (oc M k cnt : ℕ) (σ : State) : Prop :=
  σ.loc 2 = (M : ℤ) ∧ σ.loc 3 = ((M+k : ℕ) : ℤ) ∧ σ.loc 4 = (k : ℤ) ∧
  σ.loc 8 = ((h2q3k1ltLc oc (M+k) : ℕ) : ℤ) ∧ σ.loc 9 = (((M+k).choose M : ℕ) : ℤ) ∧
  σ.loc 11 = ((h2q3k1ltW oc (M+k) cnt : ℕ) : ℤ) ∧
  σ.loc 12 = ((h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k) : ℕ) : ℤ) ∧
  σ.loc 13 = ((h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k) : ℕ) : ℤ) ∧
  σ.loc 14 = ((h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M : ℕ) : ℤ) ∧
  σ.loc 15 = (((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M : ℕ) : ℤ) ∧
  σ.loc 16 = ((h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k) : ℕ) : ℤ) ∧
  σ.loc 17 = ((h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M : ℕ) : ℤ) ∧
  σ.loc 18 = (((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M : ℕ) : ℤ) ∧
  σ.loc 19 = ((h2q3k1ltLc oc (M+k)+M*(M+k) : ℕ) : ℤ) ∧ σ.loc 21 = 0 ∧ σ.loc 22 = 1


/-- Memory facts are monotone along live sets. -/
theorem h2q3k1lt_dense_add {r : Set ℤ} {a n m : ℕ} (h1 : oracleLightDenseSpan r a n)
    (h2 : oracleLightDenseSpan r (a+n : ℕ) m) : oracleLightDenseSpan r a (n+m : ℕ) := by
  intro i h0 hi
  by_cases hn : i < (n : ℤ)
  · exact h1 i h0 hn
  · have := h2 (i-n) (by omega) (by push_cast at hi ⊢; omega)
    convert this using 1
    push_cast
    ring

theorem h2q3k1ltRegs_of_eq {oc M k cnt : ℕ} {σ σ' : State} (h : h2q3k1ltRegs oc M k cnt σ)
    (hy : ∀ y, y ≠ 20 → σ'.loc y = σ.loc y) : h2q3k1ltRegs oc M k cnt σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [hy _ (by norm_num)]; assumption)

theorem h2q3k1lt_dense_LL {r : Set ℤ} {lc M k : ℕ} (h1 : oracleLightDenseSpan r lc (M*(M+k) : ℕ))
    (h2 : oracleLightDenseSpan r (lc+M*(M+k) : ℕ) (k*(M+k) : ℕ)) :
    oracleLightDenseSpan r lc ((M+k)*(M+k) : ℕ) := by
  have := h2q3k1lt_dense_add h1 h2
  have e : M*(M+k)+k*(M+k) = (M+k)*(M+k) := by ring
  rwa [e] at this

/-- The postcondition of the driver. -/
def h2q3k1ltPost (oc M k cnt : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : State → Set ℤ → Prop :=
  fun σ r' => (∀ y, y < h2q3k1ltLc oc (M+k) → σ.mem y = mem y) ∧
    (∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y → y < h2q3k1ltW oc (M+k) cnt →
      σ.mem y = mem y) ∧ live ⊆ r' ∧
    H2Q3K1aLocAt σ.mem r' M k (h2q3k1ltLc oc (M+k))

/-- The common hypotheses of the driver's run (the limits are exactly `w+goodScr`). -/
structure H2Q3K1ltEnv (lim : Limits) (P : Program) (d : ℕ) (A : H2Q3K1a2Addr) (c1 c2 c3 oc M k cnt : ℕ) :
    Prop where
  std : Std lim
  depth : d+20 ≤ lim.depth
  space : lim.space = h2q3k1ltW oc (M+k) cnt+h2q3k1a2GoodScr (M+k)
  word : ((2^(20*(M+k)+16) : ℕ) : ℤ) ≤ lim.word
  tab : H2Q3K1a2LTabSpec c1 A P
  pass : H2Q3K1a2LPassSpec c2 A P
  good : H2Q3K1a2LGoodSpec c3 A P
  cnt : 2^(M+k) ≤ cnt

theorem h2q3k1lt_lc_ge (oc L : ℕ) : L ≤ h2q3k1ltLc oc L ∧ L*L ≤ h2q3k1ltLc oc L := by
  unfold h2q3k1ltLc
  constructor <;> nlinarith [Nat.zero_le (L*L), Nat.zero_le L]

theorem h2q3k1lt_abs {lim : Limits} (hS : Std lim) {n : ℕ} (hn : n ≤ lim.space) :
    |(n : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (by positivity)]
  exact le_trans (by exact_mod_cast hn) hS.space_le

theorem h2q3k1lt_ar (oc M k cnt : ℕ) :
    h2q3k1ltW oc (M+k) cnt = h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt+cnt+cnt ∧
    (M+k+(M+k))*(M+k+(M+k)) = 4*((M+k)*(M+k)) ∧ M+k ≤ h2q3k1ltLc oc (M+k) ∧
    (M+k)*(M+k) ≤ h2q3k1ltLc oc (M+k) ∧ M*(M+k)+k*(M+k) = (M+k)*(M+k) ∧
    M*M ≤ (M+k)*(M+k) ∧ k*k ≤ (M+k)*(M+k) ∧
    (M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M +
      (4*((M+k)*(M+k)+1)+2*(M+k)+(M+k)*(M+k)) ≤ h2q3k1a2GoodScr (M+k) ∧
    (M+k)*(M+k+(M+k)) = 2*((M+k)*(M+k)) ∧ (M+k)*(M+k) = (M+k)*(M+k) ∧
    (M+k)*(M+k).choose M = (M+k).choose M*(M+k) ∧ 1 ≤ h2q3k1ltLc oc (M+k) ∧ oc ≤ h2q3k1ltLc oc (M+k) := by
  have hc : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have hl := h2q3k1lt_lc_ge oc (M+k)
  refine ⟨rfl, by ring, hl.1, hl.2, by ring, Nat.mul_le_mul (by omega) (by omega),
    Nat.mul_le_mul (by omega) (by omega), h2q3k1lt_room M k _ hc, by ring, rfl, Nat.mul_comm _ _, by
      unfold h2q3k1ltLc; nlinarith [Nat.zero_le ((M+k+(M+k)+8)*(M+k+(M+k)+8))],
    Nat.le_add_right _ _⟩

theorem h2q3k1lt_passw (M k : ℕ) :
    2^(M+k+1)*((M+k+1)^3*((M+k).choose M+1)) ≤ 2^(20*(M+k)+16) := by
  have hc : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have hl : M+k+1 ≤ 2^(M+k) := Nat.lt_two_pow_self
  have h1 : (M+k+1)^3 ≤ (2^(M+k))^3 := Nat.pow_le_pow_left hl 3
  have h2 : 2^(M+k+1)*((M+k+1)^3*((M+k).choose M+1)) ≤ 2^(M+k+1)*((2^(M+k))^3*(2^(M+k)+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (by omega))
  have h3 : 2^(M+k+1)*((2^(M+k))^3*(2^(M+k)+1)) ≤ 2^(5*(M+k)+2) := by
    have e : 2^(5*(M+k)+2) = 2^(M+k+1)*((2^(M+k))^3*(2^(M+k+1))) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    rw [e]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    rw [pow_succ]; have := Nat.one_le_two_pow (n := M+k); omega
  exact h2.trans (h3.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- A call's result also keeps the live set. -/
theorem h2q3k1lt_keeps {lim : Limits} {P : Program} {p d : ℕ} {vals : List ℤ} {μ : ℕ → ℤ}
    {r : Set ℤ} {T : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' r' ∧ r ⊆ r') := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  exact ⟨body, hb, σ', c, r', he, hc, hq, he.keeps⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the last call, `lGood`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1lt_tailE {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt : ℕ} (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt)
    {mem : ℕ → ℤ} {live : Set ℤ} {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : h2q3k1ltRegs oc M k cnt σ)
    (hG : H2Q3K1a2GammaAt σ.mem r M k (h2q3k1ltLc oc (M+k)))
    (hF1 : ∀ y, y < h2q3k1ltLc oc (M+k) → σ.mem y = mem y)
    (hF2 : ∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y →
      y < h2q3k1ltW oc (M+k) cnt → σ.mem y = mem y)
    (hlive : live ⊆ r) (hT : 4+2+c3*((M+k+1)^6*4^(M+k)) ≤ T) :
    IEnds lim P d (h2q3k1ltC5 A.a3 ;; .skip) σ r T (h2q3k1ltPost oc M k cnt mem live) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hreg
  have hLL : (M+k+(M+k))*(M+k+(M+k)) = 4*((M+k)*(M+k)) := by ring
  have hc := h.cnt
  have hsp := h.space
  generalize hGs : h2q3k1a2GoodScr (M+k) = G at hsp
  have hlc := h2q3k1lt_lc_ge oc (M+k)
  have hW : h2q3k1ltW oc (M+k) cnt = h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt+cnt+cnt := rfl
  have hMk : M ≤ M+k := by omega
  have hkk : k ≤ M+k := by omega
  have hw4 : ((2^(4*(M+k)+4) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) h.word
  have hp := h.good lim (d+1) M k (h2q3k1ltLc oc (M+k)) (h2q3k1ltW oc (M+k) cnt) σ.mem r h.std
    (by have := h.depth; omega) hw4 hG (by omega) h.space.symm.le
  unfold h2q3k1ltC5
  refine IEnds.callVP2b (regs := [2, 4, 8, 11]) hp ?_ ?_ (by have := h.depth; omega) hT ?_
  · simp [a1, a3, a4, a6]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> exact h2q3k1lt_abs h.std (by omega)
  · intro ret μ' r' hR σ' _ _ hmem
    refine IEnds.skip ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := hR
    have hf1 : ∀ y, y < h2q3k1ltLc oc (M+k) → μ' y = mem y := fun y hy => by
      rw [g1 y (Nat.lt_of_lt_of_le hy (Nat.le_add_right _ _)), hF1 y hy]
    have hf2 : ∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y →
        y < h2q3k1ltW oc (M+k) cnt → μ' y = mem y := fun y hy1 hy2 => by
      rw [g2 y (by omega) hy2, hF2 y hy1 hy2]
    unfold h2q3k1ltPost
    rw [hmem]
    exact ⟨hf1, hf2, hlive.trans g4, g5⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the second pass, then `lGood`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 2000000 in
theorem h2q3k1lt_tailD {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt : ℕ} (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt)
    {mem : ℕ → ℤ} {live : Set ℤ} {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : h2q3k1ltRegs oc M k cnt σ)
    (hrow : ∀ i < (M+k).choose M, ∀ q < M+k,
      σ.mem (h2q3k1ltW oc (M+k) cnt+i*(M+k)+q) = locRow (Nat.le_add_right M k) i q)
    (hact : ∀ i < (M+k).choose M,
      σ.mem (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+i) =
        locActAt true (deterministicBinaryLocatorMatrices M k Finset.univ).1
          (Nat.le_add_right M k) i)
    (hΓ1 : ∀ (i : Fin M) (j : Fin (M+k)), σ.mem (h2q3k1ltLc oc (M+k)+i.val*(M+k)+j.val) =
      (((deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ))
    (hd1 : oracleLightDenseSpan r (h2q3k1ltLc oc (M+k)) (M*(M+k) : ℕ))
    (hd2 : oracleLightDenseSpan r (h2q3k1ltW oc (M+k) cnt)
      ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M : ℕ))
    (hF1 : ∀ y, y < h2q3k1ltLc oc (M+k) → σ.mem y = mem y)
    (hF2 : ∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y →
      y < h2q3k1ltW oc (M+k) cnt → σ.mem y = mem y)
    (hlive : live ⊆ r)
    (hT : (9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*((M+k+1)^6*4^(M+k))) ≤ T) :
    IEnds lim P d (h2q3k1ltC4 A.a2 ;; (h2q3k1ltC5 A.a3 ;; .skip)) σ r T
      (h2q3k1ltPost oc M k cnt mem live) := by
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hreg
  obtain ⟨hWd, hLL, hl1, hl2, hsplit, hMM, hkk, hroom, h2L, -, hcomm, hlc1, hoclc⟩ := h2q3k1lt_ar oc M k cnt
  have hsp := h.space
  have hdep := h.depth
  have hkL : k*(M+k) ≤ (M+k)*(M+k) := by omega
  have hTab : TabHolds σ.mem (h2q3k1ltW oc (M+k) cnt) (h2q3k1ltEn M k) := by
    refine h2q3k1lt_tab (fun i hi q hq => hrow i hi q hq)
  have hd2' : oracleLightDenseSpan r (h2q3k1ltW oc (M+k) cnt) ((M+k)*(M+k).choose M : ℕ) :=
    pcDenseSpan_sub hd2 le_rfl (by omega)
  have hd3 : oracleLightDenseSpan r
      (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k) : ℕ) ((M+k).choose M : ℕ) :=
    pcDenseSpan_sub hd2 (by omega) (by omega)
  have hp := h.pass lim (d+1) k (M+k) ((M+k).choose M) (h2q3k1ltW oc (M+k) cnt)
    (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k))
    (h2q3k1ltLc oc (M+k)+M*(M+k))
    (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M) true true (h2q3k1ltEn M k)
    (fun i => locSurvivor M k (deterministicBinaryLocatorMatrices M k Finset.univ).1
      (h2q3k1ltEn M k i)) σ.mem r (by omega) h.std.space_le
    (le_trans (by exact_mod_cast h2q3k1lt_passw M k) h.word)
    (by simp only [lpScratchLen, lpLimbs]; omega) (by omega) (by omega)
    (by omega) (by omega) hTab hd2'
    (fun _ => ⟨h2q3k1lt_act' (fun i hi => hact i hi), hd3⟩) (fun hf => by simp at hf)
  have hp' := h2q3k1lt_keeps hp
  have hb : ∀ n : ℕ, n ≤ h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M →
      |(n : ℤ)| ≤ lim.word := fun n hn => h2q3k1lt_abs h.std (by omega)
  have hbk : |((k : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  have hbL : |((M+k : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  have hbc : |(((M+k).choose M : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  have hbw : |((h2q3k1ltW oc (M+k) cnt : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  have hba : |((h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k) : ℕ) : ℤ)| ≤ lim.word :=
    h2q3k1lt_abs h.std (by omega)
  have hbd : |((h2q3k1ltLc oc (M+k)+M*(M+k) : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  have hbs : |((h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M : ℕ) : ℤ)| ≤ lim.word :=
    h2q3k1lt_abs h.std (by omega)
  have hb1 : |((1 : ℕ) : ℤ)| ≤ lim.word := h2q3k1lt_abs h.std (by omega)
  unfold h2q3k1ltC4
  refine IEnds.callVP2b (regs := [4, 3, 9, 11, 16, 22, 22, 19, 17]) hp' ?_ ?_
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a3, a5, a6, a9, a11, a12, a13, a14, a15, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hbk | exact hbL | exact hbc | exact hbw | exact hba | exact hbd | exact hbs | (simp only [Bool.toNat_true]; exact hb1)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hR
    have hreg' := h2q3k1ltRegs_of_eq hreg0 hy
    have hΓ2 := h2q3k1lt_snd g1
    have hlow : ∀ y, y < h2q3k1ltLc oc (M+k)+M*(M+k) → μ' y = σ.mem y := fun y hy =>
      g3 y (Or.inl hy)
    refine h2q3k1lt_tailE h hreg' ?_ ?_ ?_ (hlive.trans g4) (by simp only [List.length_cons, List.length_nil]; omega)
    · rw [hmem]
      refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
      · have hi := i.isLt
        have : (i.val+1)*(M+k) ≤ M*(M+k) := Nat.mul_le_mul_right _ hi
        rw [hlow _ (by have hj := j.isLt; rw [Nat.add_mul, Nat.one_mul] at this; omega), hΓ1 i j]
      · have e : h2q3k1ltLc oc (M+k)+(M+i.val)*(M+k)+j.val =
            h2q3k1ltLc oc (M+k)+M*(M+k)+i.val*(M+k)+j.val := by ring
        rw [e]
        exact hΓ2 i j
      · exact h2q3k1lt_dense_LL (pcDenseSpan_mono hd1 g4) g2
    · rw [hmem]
      intro y hy
      rw [hlow y (by omega), hF1 y hy]
    · rw [hmem]
      intro y hy1 hy2
      rw [g3 y (Or.inr ⟨by omega, by omega⟩), hF2 y hy1 hy2]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the second table and act flags)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 2000000 in
theorem h2q3k1lt_tailC {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt : ℕ} (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt)
    {mem : ℕ → ℤ} {live : Set ℤ} {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : h2q3k1ltRegs oc M k cnt σ)
    (hΓ1 : ∀ (i : Fin M) (j : Fin (M+k)), σ.mem (h2q3k1ltLc oc (M+k)+i.val*(M+k)+j.val) =
      (((deterministicBinaryLocatorMatrices M k Finset.univ).1 i j).val : ℤ))
    (hd1 : oracleLightDenseSpan r (h2q3k1ltLc oc (M+k)) (M*(M+k) : ℕ))
    (hF1 : ∀ y, y < h2q3k1ltLc oc (M+k) → σ.mem y = mem y)
    (hF2 : ∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y →
      y < h2q3k1ltW oc (M+k) cnt → σ.mem y = mem y)
    (hlive : live ⊆ r)
    (hT : (9+2+c1*locMainTime M (M+k) ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*((M+k+1)^6*4^(M+k)))) ≤ T) :
    IEnds lim P d (h2q3k1ltC3 A.a1 ;; (h2q3k1ltC4 A.a2 ;; (h2q3k1ltC5 A.a3 ;; .skip))) σ r T
      (h2q3k1ltPost oc M k cnt mem live) := by
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hreg
  obtain ⟨hWd, hLL, hl1, hl2, hsplit, hMM, hkk, hroom, h2L, -, hcomm, hlc1, hoclc⟩ :=
    h2q3k1lt_ar oc M k cnt
  have hsp := h.space
  have hdep := h.depth
  have hY : LocLay lim M (M+k) (h2q3k1ltW oc (M+k) cnt)
      (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)) (h2q3k1ltLc oc (M+k))
      (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M) :=
    { space := by exact_mod_cast h.std.space_le
      one := by have := h.std.const_le; omega
      mW := by omega
      wW := le_trans (by exact_mod_cast (by omega : M+k ≤ lim.space)) h.std.space_le
      matTab := by omega
      tabAct := le_of_eq (by omega)
      actCtx := le_rfl
      room := by omega }
  have hp := h.tab lim (d+1) M (M+k) (h2q3k1ltW oc (M+k) cnt)
    ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M) (h2q3k1ltW oc (M+k) cnt)
    (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)) (h2q3k1ltLc oc (M+k))
    (h2q3k1ltW oc (M+k) cnt+(M+k).choose M*(M+k)+(M+k).choose M) true
    (deterministicBinaryLocatorMatrices M k Finset.univ).1 σ.mem r hY (by omega) le_rfl
    (by omega) (by omega) (fun _ => ⟨by omega, fun i q => hΓ1 i q⟩) (Or.inl hd1)
  have hp' := h2q3k1lt_keeps hp
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => h2q3k1lt_abs h.std hn
  unfold h2q3k1ltC3
  refine IEnds.callVP2b (regs := [2, 3, 11, 18, 11, 8, 16, 17, 22]) hp' ?_ ?_
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Bool.toNat_true] at *
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hb _ (by omega) | (rw [abs_one]; exact le_trans (by norm_num) h.std.const_le)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := hR
    have hreg' := h2q3k1ltRegs_of_eq hreg0 hy
    have hlow : ∀ y, y < h2q3k1ltW oc (M+k) cnt → μ' y = σ.mem y := g3
    refine h2q3k1lt_tailD h hreg' ?_ ?_ ?_ (pcDenseSpan_mono hd1 g6) ?_ ?_ ?_ (hlive.trans g6)
      (by simp only [List.length_cons, List.length_nil]; omega)
    · rw [hmem]; exact g1
    · rw [hmem]; exact g2
    · rw [hmem]
      intro i j
      have hi := i.isLt
      have h3 : (i.val+1)*(M+k) ≤ M*(M+k) := Nat.mul_le_mul_right _ hi
      have h4 : M*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      rw [Nat.add_mul, Nat.one_mul] at h3
      rw [hlow _ (by have h5 := j.isLt; rw [hWd]; clear * - h3 h4 h5 hLL; omega), hΓ1 i j]
    · exact g5
    · rw [hmem]
      intro y hy
      rw [hlow y (by omega), hF1 y hy]
    · rw [hmem]
      intro y hy1 hy2
      rw [hlow y hy2, hF2 y hy1 hy2]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the first pass, giving `Γ.1`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 2000000 in
theorem h2q3k1lt_tailB {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt : ℕ} (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt)
    {mem : ℕ → ℤ} {live : Set ℤ} {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : h2q3k1ltRegs oc M k cnt σ)
    (hrow : ∀ i < (M+k).choose M, ∀ q < M+k,
      σ.mem (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+i*(M+k)+q) =
        locRow (Nat.le_add_right M k) i q)
    (hd : oracleLightDenseSpan r (h2q3k1ltW oc (M+k) cnt)
      ((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M : ℕ))
    (hF0 : ∀ y, y < h2q3k1ltW oc (M+k) cnt → σ.mem y = mem y)
    (hlive : live ⊆ r)
    (hT : (9+2+c2*((M+k+1)^6*(2^M*((M+k).choose M+1)))) +
      ((9+2+c1*locMainTime M (M+k) ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*((M+k+1)^6*4^(M+k))))) ≤ T) :
    IEnds lim P d (h2q3k1ltC2 A.a2 ;; (h2q3k1ltC3 A.a1 ;; (h2q3k1ltC4 A.a2 ;;
      (h2q3k1ltC5 A.a3 ;; .skip)))) σ r T (h2q3k1ltPost oc M k cnt mem live) := by
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hreg
  obtain ⟨hWd, hLL, hl1, hl2, hsplit, hMM, hkk, hroom, h2L, -, hcomm, hlc1, hoclc⟩ :=
    h2q3k1lt_ar oc M k cnt
  have hsp := h.space
  have hdep := h.depth
  have hTab : TabHolds σ.mem (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)) (h2q3k1ltEn M k) :=
    h2q3k1lt_tab (fun i hi q hq => hrow i hi q hq)
  have hd2' : oracleLightDenseSpan r (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k))
      ((M+k)*(M+k).choose M : ℕ) := pcDenseSpan_sub hd (by omega) (by omega)
  have hp := h.pass lim (d+1) M (M+k) ((M+k).choose M) (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k))
    (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)) (h2q3k1ltLc oc (M+k))
    (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M) false false
    (h2q3k1ltEn M k) (fun _ => true) σ.mem r (by omega) h.std.space_le
    (le_trans (by exact_mod_cast h2q3k1lt_passw M k) h.word)
    (by simp only [lpScratchLen, lpLimbs]; omega) (by omega) (by omega)
    (by omega) (by omega) hTab hd2' (fun hf => by simp at hf) (fun _ _ => rfl)
  have hp' := h2q3k1lt_keeps hp
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => h2q3k1lt_abs h.std hn
  unfold h2q3k1ltC2
  refine IEnds.callVP2b (regs := [2, 3, 9, 12, 13, 21, 21, 8, 14]) hp' ?_ ?_
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Bool.toNat_false] at *
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hb _ (by omega) | (rw [abs_zero]; exact le_trans (by norm_num) h.std.const_le)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2, g3⟩, g4⟩ := hR
    have hreg' := h2q3k1ltRegs_of_eq hreg0 hy
    have hΓ1 := h2q3k1lt_fst g1
    refine h2q3k1lt_tailC h hreg' ?_ ?_ ?_ ?_ (hlive.trans g4)
      (by simp only [List.length_cons, List.length_nil]; omega)
    · rw [hmem]
      intro i j
      exact hΓ1 i j
    · exact g2
    · rw [hmem]
      intro y hy
      rw [g3 y (Or.inl (by omega)), hF0 y (by omega)]
    · rw [hmem]
      intro y hy1 hy2
      rw [g3 y (Or.inr ⟨by omega, by omega⟩), hF0 y hy2]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the first table, then everything else)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 2000000 in
theorem h2q3k1lt_tailA {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt : ℕ} (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt)
    {mem : ℕ → ℤ} {live : Set ℤ} {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : h2q3k1ltRegs oc M k cnt σ) (hmem0 : σ.mem = mem) (hlive : live ⊆ r)
    (hT : (9+2+c1*locMainTime M (M+k) ((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^M*((M+k).choose M+1)))) +
      ((9+2+c1*locMainTime M (M+k) ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*((M+k+1)^6*4^(M+k)))))) ≤ T) :
    IEnds lim P d (h2q3k1ltC1 A.a1 ;; (h2q3k1ltC2 A.a2 ;; (h2q3k1ltC3 A.a1 ;; (h2q3k1ltC4 A.a2 ;;
      (h2q3k1ltC5 A.a3 ;; .skip))))) σ r T (h2q3k1ltPost oc M k cnt mem live) := by
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := hreg
  obtain ⟨hWd, hLL, hl1, hl2, hsplit, hMM, hkk, hroom, h2L, -, hcomm, hlc1, hoclc⟩ :=
    h2q3k1lt_ar oc M k cnt
  have hsp := h.space
  have hdep := h.depth
  have hY : LocLay lim M (M+k) (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k))
      (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)) (h2q3k1ltW oc (M+k) cnt)
      (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M) :=
    { space := by exact_mod_cast h.std.space_le
      one := by have := h.std.const_le; omega
      mW := by omega
      wW := le_trans (by exact_mod_cast (by omega : M+k ≤ lim.space)) h.std.space_le
      matTab := by omega
      tabAct := le_of_eq (by omega)
      actCtx := le_rfl
      room := by omega }
  have hp := h.tab lim (d+1) M (M+k) (h2q3k1ltW oc (M+k) cnt)
    ((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)
    (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k))
    (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)) (h2q3k1ltW oc (M+k) cnt)
    (h2q3k1ltW oc (M+k) cnt+(M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M) false
    (deterministicBinaryLocatorMatrices M k Finset.univ).1 σ.mem r hY (by omega) (by omega)
    (by omega) (by omega) (fun hf => by simp at hf) (Or.inr ⟨le_rfl, by omega⟩)
  have hp' := h2q3k1lt_keeps hp
  have hb : ∀ n : ℕ, n ≤ lim.space → |(n : ℤ)| ≤ lim.word := fun n hn => h2q3k1lt_abs h.std hn
  unfold h2q3k1ltC1
  refine IEnds.callVP2b (regs := [2, 3, 11, 15, 12, 11, 13, 14, 21]) hp' ?_ ?_
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    simp only [Bool.toNat_false] at *
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hb _ (by omega) | (rw [abs_zero]; exact le_trans (by norm_num) h.std.const_le)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2, g3, g4, g5⟩, g6⟩ := hR
    have hreg' := h2q3k1ltRegs_of_eq hreg0 hy
    refine h2q3k1lt_tailB h hreg' ?_ g5 ?_ (hlive.trans g6)
      (by simp only [List.length_cons, List.length_nil]; omega)
    · rw [hmem]; exact g1
    · rw [hmem]
      intro y hy
      rw [show μ' y = σ.mem y from g3 y hy, hmem0]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the run under exact limits)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The time of the driver. -/
def h2q3k1ltTime (c1 c2 c3 M k : ℕ) : ℕ :=
  (400+10*(M+k)+M*(20*2^(M+k)+80)) +
  ((9+2+c1*locMainTime M (M+k) ((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
  ((9+2+c2*((M+k+1)^6*(2^M*((M+k).choose M+1)))) +
  ((9+2+c1*locMainTime M (M+k) ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
  ((9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*((M+k+1)^6*4^(M+k)))))))

set_option maxHeartbeats 4000000 in
theorem h2q3k1lt_run {lim : Limits} {P : Program} {d b : ℕ} {A : H2Q3K1a2Addr}
    {c1 c2 c3 oc M k cnt r₀ : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hI : Installed P b (h2q3k1ltLib b A.a1 A.a2 A.a3))
    (h : H2Q3K1ltEnv lim P d A c1 c2 c3 oc M k cnt) (hL : M+k = h2q3k1ltCeil M)
    (hM : mem (r₀+7) = M) (hc : mem (r₀+6) = cnt) (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ live)
    (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ live) (hro : r₀+8 ≤ oc) {T : ℕ}
    (hT : h2q3k1ltTime c1 c2 c3 M k ≤ T) :
    IMeets lim P b d [(r₀ : ℤ), (oc : ℤ)] mem live T
      (fun _ μ' r' => (∀ y, y < h2q3k1ltLc oc (M+k) → μ' y = mem y) ∧
        (∀ y, h2q3k1ltLc oc (M+k)+(M+k+(M+k))*(M+k+(M+k))+cnt ≤ y → y < h2q3k1ltW oc (M+k) cnt →
          μ' y = mem y) ∧ live ⊆ r' ∧ H2Q3K1aLocAt μ' r' M k (h2q3k1ltLc oc (M+k))) := by
  have c0 : P[b]? = some (h2q3k1ltBody b A.a1 A.a2 A.a3) := by simpa [h2q3k1ltLib] using hI 0 (by simp [h2q3k1ltLib])
  have c1' : P[b+1]? = some pcCeilBody := by simpa [h2q3k1ltLib] using hI 1 (by simp [h2q3k1ltLib])
  have c2' : P[b+2]? = some pcChooseBody := by simpa [h2q3k1ltLib] using hI 2 (by simp [h2q3k1ltLib])
  have hB : (lim.space : ℤ) ≤ lim.word := h.std.space_le
  have hs0 : (⟨frame [(r₀ : ℤ), (oc : ℤ)], mem⟩ : State) = (m3init [r₀, oc] mem live).σ := by
    simpa using (m3init_σ [r₀, oc] mem live).symm
  obtain ⟨hWd, hLL, hl1, hl2, hsplit, hMM, hkk, hroom, h2L, -, hcomm, hlc1, hoclc⟩ :=
    h2q3k1lt_ar oc M k cnt
  have hsp := h.space
  have hcnt := h.cnt
  have hML : M ≤ M+k := by omega
  refine IMeets.of_body c0 ?_
  rw [hs0]
  unfold h2q3k1ltBody
  have hok := h2q3k1lt_pre_ok (lim := lim) (P := P) (d := d) b r₀ oc M cnt (M+k) mem live h.std
    (by have := h.depth; omega) hL h.word hM hc hr7 hr6 (by omega) (by omega) (by omega) c1' c2'
  obtain ⟨r0, r1, r2, r3, r4, r8, r9, r10, r11, r12, r13, r14, r15, r16, r17, r18, r19, r21, r22,
    rm, rr⟩ := h2q3k1lt_pre_run b r₀ oc M cnt mem live hM hc
  have hc1 := h2q3k1lt_pre_cost b r₀ oc M cnt (M+k) mem live hL hM hc
  set s1 := smRun (h2q3k1ltE b) (h2q3k1ltPre b) (m3init [r₀, oc] mem live) with hs1
  refine IEnds.seq _ (smIEnds (h2q3k1ltE b) hB _ _ _ (Set.Subset.refl _) hok) ?_ (by
    unfold h2q3k1ltTime at hT; omega)
  rintro σ1 r1' ⟨rfl, hr1⟩
  have hreg : h2q3k1ltRegs oc M k cnt s1.σ := by
    rw [← hL] at r3 r4 r8 r9 r11 r12 r13 r14 r15 r16 r17 r18 r19
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [SlSt.σ, r2, r3, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18, r19, r21, r22] <;>
      first | rfl | (simp only [r4]; omega)
  refine (h2q3k1lt_tailA h hreg (by simpa [SlSt.σ] using rm) hr1 ?_).mono le_rfl ?_
  · unfold h2q3k1ltTime at hT
    omega
  · rintro σ' r' ⟨hf1, hf2, hl, hLoc⟩
    exact ⟨hf1, hf2, hl, hLoc⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the clock bound)

With `L = M+k`, `Y = (L+1)^6·4^L`: every piece of the driver's time is `≤ c·Y`, and
`Y ≤ 2·12^L·(L+1)^4 ≤ 2·(cnt+1)·(S+1)^4` for `cnt ≥ 12^L`, `S = 2L`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1lt_sq3 (L : ℕ) : (L+1)^2 ≤ 2*3^L := by
  induction L with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h3 : (n+1+1)^2 ≤ 3*(n+1)^2 := by nlinarith
      calc (n+1+1)^2 ≤ 3*(n+1)^2 := h3
        _ ≤ 3*(2*3^n) := by omega
        _ = 2*3^(n+1) := by ring

theorem h2q3k1lt_Y (L cnt : ℕ) (hc : 12^L ≤ cnt) :
    (L+1)^6*4^L ≤ 2*((cnt+1)*(2*L+1)^4) := by
  have h1 := h2q3k1lt_sq3 L
  have e : (L+1)^6*4^L = (L+1)^4*((L+1)^2*4^L) := by ring
  have h2 : (L+1)^2*4^L ≤ 2*3^L*4^L := Nat.mul_le_mul_right _ h1
  have e2 : 3^L*4^L = 12^L := by rw [← mul_pow]; norm_num
  have h3 : (L+1)^4 ≤ (2*L+1)^4 := Nat.pow_le_pow_left (by omega) 4
  calc (L+1)^6*4^L = (L+1)^4*((L+1)^2*4^L) := e
    _ ≤ (2*L+1)^4*(2*12^L) := by
        refine Nat.mul_le_mul h3 ?_
        calc (L+1)^2*4^L ≤ 2*3^L*4^L := h2
          _ = 2*12^L := by rw [← e2]; ring
    _ ≤ (2*L+1)^4*(2*(cnt+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*((cnt+1)*(2*L+1)^4) := by ring

set_option maxHeartbeats 4000000 in
theorem h2q3k1lt_time (c1 c2 c3 M k cnt : ℕ) (hc : 12^(M+k) ≤ cnt) :
    h2q3k1ltTime c1 c2 c3 M k ≤
      (2400000*(c1+c2+c3+1))*((cnt+1)*(2*(M+k)+1)^4) := by
  have hY := h2q3k1lt_Y (M+k) cnt hc
  have hcap : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have h2L : 2^(M+k) ≤ 4^(M+k) := Nat.pow_le_pow_left (by norm_num) _
  have hL : M+k < 2^(M+k) := Nat.lt_two_pow_self
  have hM2 : 2^M ≤ 2^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hk2 : 2^k ≤ 2^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : 1 ≤ (M+k+1)^6 := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ 4^(M+k) := Nat.one_le_pow _ _ (by omega)
  have hl1 : M+k+1 ≤ (M+k+1)^6 := by
    calc M+k+1 = (M+k+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hl3 : (M+k+1)^3 ≤ (M+k+1)^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hl2 : (M+k+1)^2 ≤ (M+k+1)^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hloc := locVisitTime_le M (M+k) (by omega)
  -- the atom Y
  generalize hYd : (M+k+1)^6*4^(M+k) = Y at hY
  have hY1 : 1 ≤ Y := by rw [← hYd]; exact Nat.mul_le_mul hA hB |>.trans_eq' (by simp)
  have hY2 : (M+k+1)*2^(M+k) ≤ Y := by rw [← hYd]; exact Nat.mul_le_mul hl1 h2L
  have hY3 : (M+k+1)^3*2^(M+k) ≤ Y := by rw [← hYd]; exact Nat.mul_le_mul hl3 h2L
  have hY4 : (M+k+1)^2 ≤ Y := by
    rw [← hYd]; exact hl2.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hLY : M+k ≤ Y := by
    have : 1 ≤ 2^(M+k) := Nat.one_le_two_pow
    nlinarith
  have hbY : 2^(M+k) ≤ Y := by nlinarith
  have hpY : (M+k+1)^6*(2^(M+k)*(2^(M+k)+1)) ≤ 2*Y := by
    have : 2^(M+k)*(2^(M+k)+1) ≤ 2*4^(M+k) := by
      have e : 4^(M+k) = 2^(M+k)*2^(M+k) := by rw [← mul_pow]; norm_num
      have := Nat.one_le_two_pow (n := M+k)
      nlinarith
    calc _ ≤ (M+k+1)^6*(2*4^(M+k)) := Nat.mul_le_mul_left _ this
      _ = 2*Y := by rw [← hYd]; ring
  have hpM : (M+k+1)^6*(2^M*((M+k).choose M+1)) ≤ 2*Y :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hM2 (by omega))) hpY
  have hpK : (M+k+1)^6*(2^k*((M+k).choose M+1)) ≤ 2*Y :=
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hk2 (by omega))) hpY
  have hLL : (M+k)*(M+k) ≤ Y := by nlinarith
  have hMM : M*M ≤ (M+k)*(M+k) := Nat.mul_le_mul (by omega) (by omega)
  have hcL : (M+k).choose M*(M+k) ≤ Y := by
    have : (M+k).choose M*(M+k) ≤ 2^(M+k)*(M+k+1) := Nat.mul_le_mul hcap (by omega)
    nlinarith
  have hlen1 : (M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M ≤ 20*Y := by omega
  have hlen2 : (M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M ≤ 20*Y := by omega
  have hscan : locScanTime M (M+k) ≤ 100100*Y := by
    unfold locScanTime
    have h1 : (M+k).choose M*(locVisitTime M (M+k)+60*M+135) ≤ 2^(M+k)*(100000*(M+k+1)^3) :=
      Nat.mul_le_mul hcap hloc
    have h2 : 2^(M+k)*(100000*(M+k+1)^3) = 100000*((M+k+1)^3*2^(M+k)) := by ring
    omega
  have hlmt : ∀ len, len ≤ 20*Y → locMainTime M (M+k) len ≤ 101000*Y := by
    intro len hl
    unfold locMainTime
    omega
  have t1 := hlmt _ hlen1
  have t2 := hlmt _ hlen2
  have hpre : 400+10*(M+k)+M*(20*2^(M+k)+80) ≤ 600*Y := by
    have : M*(20*2^(M+k)+80) ≤ (M+k)*(20*2^(M+k)+80) := Nat.mul_le_mul_right _ (by omega)
    have e : (M+k)*(20*2^(M+k)+80) = 20*((M+k)*2^(M+k))+80*(M+k) := by ring
    have : (M+k)*2^(M+k) ≤ (M+k+1)*2^(M+k) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hg : (M+k+1)^6*4^(M+k) = Y := hYd
  unfold h2q3k1ltTime
  have q1 := Nat.mul_le_mul_left c1 t1
  have q2 := Nat.mul_le_mul_left c1 t2
  have q3 := Nat.mul_le_mul_left c2 hpM
  have q4 := Nat.mul_le_mul_left c2 hpK
  rw [hg]
  have hsum : 400+10*(M+k)+M*(20*2^(M+k)+80) + ((9+2+c1*locMainTime M (M+k)
      ((M+k)*(M+k)+(M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^M*((M+k).choose M+1)))) +
      ((9+2+c1*locMainTime M (M+k) ((M+k).choose M*(M+k)+(M+k).choose M+7+M+M+M*M)) +
      ((9+2+c2*((M+k+1)^6*(2^k*((M+k).choose M+1)))) + (4+2+c3*Y))))) ≤
      (700+202000*c1+4*c2+c3)*Y := by
    have e1 : c1*(101000*Y) = 101000*(c1*Y) := by ring
    have e2 : c2*(2*Y) = 2*(c2*Y) := by ring
    have e : (700+202000*c1+4*c2+c3)*Y = 700*Y+202000*(c1*Y)+4*(c2*Y)+c3*Y := by ring
    omega
  have hZ : (700+202000*c1+4*c2+c3)*(2*((cnt+1)*(2*(M+k)+1)^4)) ≤
      (2400000*(c1+c2+c3+1))*((cnt+1)*(2*(M+k)+1)^4) := by
    generalize (cnt+1)*(2*(M+k)+1)^4 = Z
    have e : (700+202000*c1+4*c2+c3)*(2*Z) = 1400*Z+404000*(c1*Z)+8*(c2*Z)+2*(c3*Z) := by ring
    have e' : (2400000*(c1+c2+c3+1))*Z = 2400000*(c1*Z)+2400000*(c2*Z)+2400000*(c3*Z)+2400000*Z := by
      ring
    omega
  calc _ ≤ (700+202000*c1+4*c2+c3)*Y := hsum
    _ ≤ (700+202000*c1+4*c2+c3)*(2*((cnt+1)*(2*(M+k)+1)^4)) := Nat.mul_le_mul_left _ hY
    _ ≤ _ := hZ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop` (the layout fits the work area)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1lt_uniq {T M : ℕ} (hT : ∀ j, j < T ↔ 1000*j < 10107*M) :
    T = h2q3k1ltCeil M := by
  have hC := h2q3k1lt_ceil_eq M
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := (hC T).mp h
    exact absurd ((hT T).mpr this) (lt_irrefl _)
  · have := (hT _).mp h
    exact absurd ((hC _).mpr this) (lt_irrefl _)

/-- The driver's extent is inside the work area `[oc, oc+colWs)`. -/
theorem h2q3k1lt_E_le (oc M k cnt : ℕ) (hc : 2^(M+k) ≤ cnt) :
    h2q3k1ltW oc (M+k) cnt+h2q3k1a2GoodScr (M+k) ≤
      oc+(64*(cnt+1)*(M+k+(M+k)+8)^2+4096*(M+k+(M+k)+8)^2) := by
  unfold h2q3k1ltW h2q3k1ltLc h2q3k1a2GoodScr
  have hB : (M+k+8)^2 ≤ (M+k+(M+k)+8)^2 := Nat.pow_le_pow_left (by omega) 2
  have hB2 : (M+k+(M+k))*(M+k+(M+k)) ≤ (M+k+(M+k)+8)^2 := by nlinarith
  have hB64 : 64 ≤ (M+k+(M+k)+8)^2 := by nlinarith
  have h1 : (M+k+8)^2*(2^(M+k)+1) ≤ (M+k+(M+k)+8)^2*(cnt+1) := Nat.mul_le_mul hB (by omega)
  have e1 : (M+k+(M+k)+8)*(M+k+(M+k)+8) = (M+k+(M+k)+8)^2 := by ring
  generalize (M+k+(M+k)+8)^2 = B at *
  generalize (M+k+8)^2*(2^(M+k)+1) = G at *
  have hcB : cnt ≤ B*(cnt+1) := by nlinarith
  have e2 : 64*(cnt+1)*B = 64*(B*(cnt+1)) := by ring
  rw [e1]
  nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the driver `lTop`

`h2Q3K1a2_lTop` (`h2q3k1al_lTop_done`). The driver (`TopLib`) runs under the limits
`⟨word, w+goodScr, depth⟩`, where nothing can be written at or above `w+goodScr` (`≤ oc+colWs`);
restricting those limits (`h2Q3K_imeets_restrict_final`) gives the upper frame.

TopTailA` (the five helper calls, last to first), `TopRun` (prefix and tails),
`TopTime` (clock), `TopRoom` (fits the work area), `Top` (this file).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 4000000 in
/-- The `lTop` driver. -/
def h2q3k1alTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 : ℕ) :
    H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2LTabSpec c1 A P ∧ H2Q3K1a2LPassSpec c2 A P ∧
        H2Q3K1a2LGoodSpec c3 A P ∧ True)
      (H2Q3K1a2LocGive Q ps (2400000*(c1+c2+c3+1))) where
  lib A := h2q3k1ltLib A.top A.a1 A.a2 A.a3
  len := 3
  hlen _ := rfl
  ent := ![0]
  spec A P base hown hinst hNeed A' hA' := by
    have hA : A.top = base := by simpa using hown 0
    subst hA
    obtain ⟨hTab, hPass, hGood, -⟩ := hNeed
    intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o oc hPre
    obtain ⟨hRec, hStd, hd20, hfr, hws, hW, hbelow, hlive0⟩ := hPre
    rw [hA']
    have hcnt12 := h2Q3KT_twelve_le_done hRec
    obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hRec
    have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
    -- the record
    have hseg := hRec.1
    have hden := hRec.2.1
    have hr10 := hRec.2.2.2.1
    have hM : mem (o.r₀+7) = (mid x hp : ℤ) := by
      rw [hbelow _ (by omega)]
      simpa using hseg 7 (by simp)
    have hc : mem (o.r₀+6) = (o.D.count : ℤ) := by
      rw [hbelow _ (by omega)]
      simpa using hseg 6 (by simp)
    have hr7 : ((o.r₀+7 : ℕ) : ℤ) ∈ live := by
      have := hlive0 (hden 7 (by norm_num) (by norm_num)); simpa using this
    have hr6 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
      have := hlive0 (hden 6 (by norm_num) (by norm_num)); simpa using this
    have hL : mid x hp+outer x hp = h2q3k1ltCeil (mid x hp) :=
      h2q3k1lt_uniq (pcCeil_facts (mid x hp) _ (pcW_eq x hp)).1
    have hwd : ((2^(20*(mid x hp+outer x hp)+16) : ℕ) : ℤ) ≤ lim.word := by
      have h1 := h2q3km_pow_le_W x hp hpn hsp 10 16 (by norm_num) (by norm_num)
      have e : 10*h2QSites x hp+16 = 20*(mid x hp+outer x hp)+16 := by omega
      rw [e] at h1
      exact le_trans (by exact_mod_cast h1) hW
    have hc2 : 2^(mid x hp+outer x hp) ≤ o.D.count :=
      le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
    have hE := h2q3k1lt_E_le oc (mid x hp) (outer x hp) o.D.count hc2
    have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
        4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
    have hEs : h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+h2q3k1a2GoodScr (mid x hp+outer x hp)
        ≤ lim.space := by omega
    have hS' : Std (h2Q3KLim lim (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+
        h2q3k1a2GoodScr (mid x hp+outer x hp))) :=
      ⟨le_trans (by exact_mod_cast hEs) hStd.space_le, hStd.const_le⟩
    have hT := h2q3k1lt_time c1 c2 c3 (mid x hp) (outer x hp) o.D.count hcnt12
    have hrun := h2q3k1lt_run (lim := h2Q3KLim lim (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+
        h2q3k1a2GoodScr (mid x hp+outer x hp))) (P := P) (d := d) (b := A.top) (A := A)
      (c1 := c1) (c2 := c2) (c3 := c3) (oc := oc) (M := mid x hp) (k := outer x hp)
      (cnt := o.D.count) (r₀ := o.r₀) (mem := mem) (live := live) hinst
      ⟨hS', hd20, rfl, hwd, hTab, hPass, hGood, hc2⟩ hL hM hc hr7 hr6 (by omega) hT
    refine (h2Q3K_imeets_restrict_final hEs hrun).mono (le_of_eq (by rw [hS])) ?_
    rintro _ μ' r' ⟨⟨hf1, hf2, hl, hLoc⟩, hup⟩
    have eLc : h2q3k1aLc oc (h2QSites x hp) = h2q3k1ltLc oc (mid x hp+outer x hp) := by
      simp only [h2q3k1aLc, h2q3k1ltLc, h2QSites]; ring
    have eWk : h2q3k1aWk oc (h2QSites x hp) o.D.count =
        h2q3k1ltW oc (mid x hp+outer x hp) o.D.count := by
      simp only [h2q3k1aWk, h2q3k1aTab, h2q3k1aTb, h2q3k1ltW, eLc, h2QSites]
    refine ⟨fun y hy1 hy2 => ?_, hl, ?_⟩
    · rw [eLc, eWk] at *
      rcases hy2 with hy2 | hy2
      · rcases hy1 with hy1 | hy1
        · exact hf1 y hy1
        · exact hf2 y (by have h := hy1; simp only [h2QSites] at h; omega) hy2
      · exact hup y (by omega)
    · rw [eLc]; exact hLoc

theorem h2q3k1al_lTop_done : stub_pi% @h2Q3K1a2_lTop.stmt := fun Q ps c1 c2 c3 =>
  ⟨2400000*(c1+c2+c3+1), ⟨h2q3k1alTop Q ps c1 c2 c3⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (sub-skeleton: layout and specs)

The driver of `H2Q3K1aBandSpec` (`h2Q3K1a2_bTop`) over the helpers `cat`, `src`, `fwht`, `gate`
(`a1 … a4`). It needs one more procedure `cells` (in its own library): the per-cell loop that
reads the transformed source table (shifted by the xor of the shift ranks), the gate table and
the rank table, and writes the gated band at `tb`.

## The driver (straight-line, registers; `L = M+k`)

1. `M = mem[r₀+7]`, `L = pcCeil M` (`pcCeilBody`), `k = L−M`, `S = 2L`.
2. The key `[slab, bandNo, b]` at `oc+5`. The shifts: `rw = mem[r₀+1]`, `r₁ = mem[rw+1]`,
   `ctx = mem[r₁+1]`, `fb = mem[ctx+12]`, `R = mem[fb+1]`, `lp = mem[fb+2]`, `rpp = mem[fb+3]`
   (`H2G1Rec`, `h2q3k1ag_facts`). `(i, j) = (b / R, b % R)` (`frontierH2Q3CJ_divmod`, `b < L·R ≤ 4^M`);
   `s = mem[lp+i]`, `t = mem[rpp+j]` are the shift ranks.
3. The work area `[w, End)`, `w = h2q3k1aWk oc S cnt`:
   `pw` at `w` (`powList 2 (L+1)`, `powTable_meets`), the catalog `cat` at `w+L+1` (`CatLen`),
   the source scratch `g` (`SrcMax`), the gate scratch (`GateMax`), then the `cells` scratch
   (`2·2^M`). Everything fits in `32·(cnt+1)·(S+8)²` since `8^L ≤ 12^L ≤ cnt`, `B ≤ 2^L`,
   `pairC ≤ planPairC = 324`.
4. Calls: `cat(M,k,lc+L²,pw,catOut)`; `src(r₀,side,slab,bandNo,B,g)` with `B = mem[catOut]`;
   `fwht(M,k,B,g+3)`; `gate(r₀,side,ti,lc,catOut+1,gt)` with `ti = side ? j : i`;
   `cells(M,k,tb,catOut+1+2^L,g+3,gt,s,t,pw,scr,side)`.

## Parts

* `h2q3k1at_cells` (machine): the cell loop (with the xor tables `h ↦ h ^^^ s`).
* `h2q3k1at_glue` (math): the memory-level cell formula is the Q-level gated band.
* `h2q3k1at_run` (machine): the driver, from `cells` and the four helpers.
* `h2q3k1at_band_eq` (math): `h2q3k1aBand` is the gated band of the physical band `Phys`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## Layout -/

/-- The source scratch bound (`SrcLen` for `B ≤ 2^L`). -/
def h2q3k1atSrcMax (L : ℕ) : ℕ := 3+2*(2^L*4^L)+8*4^L+64
/-- The gate scratch bound (`GateLen` for `B ≤ 2^L`, `pairC ≤ planPairC`). -/
def h2q3k1atGateMax (L : ℕ) : ℕ := 2^L*2^L+2^L+(planPairC+8)*(L+2)+64

/-- `pw` at `w`. The catalog. -/
def h2q3k1atCatP (w L : ℕ) : ℕ := w+(L+1)
/-- The source scratch `g`. -/
def h2q3k1atSrcP (w L : ℕ) : ℕ := h2q3k1atCatP w L+h2q3k1a2CatLen L
/-- The gate scratch `gt`. -/
def h2q3k1atGateP (w L : ℕ) : ℕ := h2q3k1atSrcP w L+h2q3k1atSrcMax L
/-- The `cells` scratch: two `xor` areas of `2^M+3M` cells. -/
def h2q3k1atScrP (w L : ℕ) : ℕ := h2q3k1atGateP w L+h2q3k1atGateMax L
/-- The end of the driver's work area. -/
def h2q3k1atEnd (w L M : ℕ) : ℕ := h2q3k1atScrP w L+2*(2^M+3*M)

/-! ## The `xor` and `cells` procedures -/

/-- (`xor`) ABI `[M, s, pw, out]`: the table `out[h] = h ^^^ s` for `h < 2^M` (`s < 2^M`), with
the scratch `[out+2^M, out+2^M+3M)` (three bit arrays `A, Bs, Z`). Per `h`: `l2gBits` of `h` into `A`,
then `l2gXor` of `A, Bs = bits s, Z = 0`. -/
def H2Q3K1atXorSpec (c : ℕ) (p : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M s pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d+4 ≤ lim.depth → ((2^(M+1) : ℕ) : ℤ) ≤ lim.word → s < 2^M →
    Seg mem pw (powList 2 (M+1)) → oracleLightDenseSpan live pw (M+1) →
    (pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) → out+(2^M+3*M) ≤ lim.space → pw+(M+1) ≤ lim.space →
    IMeets lim P p d [(M : ℤ),(s : ℤ),(pw : ℤ),(out : ℤ)] mem live (c*((M+1)*2^M))
      (fun _ μ' r' => (∀ y, Outside out (2^M+3*M) y → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' out (2^M) ∧ ∀ h < 2^M, μ' (out+h) = ((h ^^^ s : ℕ) : ℤ))


/-- (`cells`) ABI `[M,k,tb,rk,src,gt,s,t,pw,scr,side]`: for every mask code `m < 2^L` with rank
`ρ = rk[m] ≥ 0` the `4^L` cells of its block get `gt[ρ·2^M + h_side] · src[RIdx ρ nb a (h1^^^s, h2^^^t)]`;
cells of blocks of rank `< 0` get `0`. The xor tables are built in the scratch `[scr, scr+2·(2^M+3M))`. -/
def H2Q3K1atCellsSpec (c : ℕ) (p : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d M k tb rk src gt s t pw scr side B : ℕ) (rkv : ℕ → ℤ) (mem : ℕ → ℤ)
    (live : Set ℤ),
    Std lim → d+8 ≤ lim.depth → ((2^(3*(M+k)+3) : ℕ) : ℤ) ≤ lim.word →
    s < 2^M → t < 2^M → side ≤ 1 →
    Seg mem pw (powList 2 (M+k+1)) → oracleLightDenseSpan live pw (M+k+1) →
    (∀ m < 2^(M+k), mem (rk+m) = rkv m ∧ rkv m < (B : ℤ)) →
    oracleLightDenseSpan live rk (2^(M+k)) →
    oracleLightDenseSpan live src (B*4^(M+k)) → oracleLightDenseSpan live gt (B*2^M) →
    (∀ i < B*2^M, mem (gt+i) = 0 ∨ mem (gt+i) = 1) →
    tb+8^(M+k) ≤ pw → tb+8^(M+k) ≤ rk → tb+8^(M+k) ≤ src → tb+8^(M+k) ≤ gt →
    pw+(M+k+1) ≤ scr → rk+2^(M+k) ≤ scr → src+B*4^(M+k) ≤ scr → gt+B*2^M ≤ scr →
    scr+2*(2^M+3*M) ≤ lim.space → tb+8^(M+k) ≤ lim.space →
    IMeets lim P p d [(M : ℤ),(k : ℤ),(tb : ℤ),(rk : ℤ),(src : ℤ),(gt : ℤ),(s : ℤ),(t : ℤ),
        (pw : ℤ),(scr : ℤ),(side : ℤ)] mem live (c*((M+k+1)*8^(M+k)))
      (fun _ μ' r' =>
        (∀ y, Outside tb (8^(M+k)) y → (y < scr ∨ scr+2*(2^M+3*M) ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' tb (8^(M+k)) ∧
        ∀ m < 2^(M+k), ∀ nb < 2^k, ∀ a < 2^k, ∀ h1 < 2^M, ∀ h2 < 2^M,
          μ' (tb+(m*4^(M+k)+(nb*2^k+a)*4^M+h1*2^M+h2)) =
            if rkv m < 0 then 0 else
              mem (gt+(rkv m).toNat*2^M+(if side = 1 then h2 else h1)) *
              mem (src+((((rkv m).toNat*2^k+nb)*2^k+a)*4^M+(h1 ^^^ s)+2^M*(h2 ^^^ t))))

/-! ## The band at the Q level -/

/-- The gated band of a physical band `phys` (the `left'`/`right'` of the operands). -/
def h2q3k1atGated {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (right : Bool)
    (phys : WalshBandTransform ℤ (mid x hp) (outer x hp)) :
    WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  walshRegionalSourceGatedBand right phys
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
      Finset.univ).1 plan.shiftsL plan.shiftsR (finProdFinEquiv.symm ⟨b,hb⟩).1
    (finProdFinEquiv.symm ⟨b,hb⟩).2 plan.regions plan.sites
    (if right then plan.capR else plan.capL)

/-- (`run`) The band spec with the band written as the gated band of `Phys`. -/
def H2Q3K1atRawSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K1aAddr) (P : Program) :
    Prop :=
  ps.pairC ≤ planPairC →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    H2Q3K1aKeyAt mem live oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b →
    IMeets lim P A.band d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
          (h2q3k1aTb oc (h2QSites x hp) o.D.count) o.D.count ∧
        live ⊆ r' ∧ H2Q3K1aBandAt μ' r'
          (h2q3k1atGated plan b hb right (h2q3k1a2Phys hp source (h2q3k1aSlab z)
            (h2q3k1aBandNo hn source z right) right))
          (h2q3k1aTb oc (h2QSites x hp) o.D.count))

/-- (`run`) The driver as a linked sub-part with the `cells` procedure installed after it. -/
def H2Q3K1atRunGive (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (B : H2Q3K1a2Addr) (P : Program) :
    Prop :=
  ∀ A : H2Q3K1aAddr, A.band = B.top → H2Q3K1atRawSpec Q ps c A P

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Sizes: `cells` L (five nested loops, the xor tables), `glue` M (math), `run` L (driver, four
helper calls plus `cells`, clock, room), `band_eq` S. The composition `h2q3k1ab_bTop_of_parts` gives `h2Q3K1a2_bTop`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

set_option linter.unusedVariables false in
/-- (xor, M) The xor table. -/
def h2q3k1at_xor.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atXorSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cells loop, L) The per-cell loops, a procedure with its own library, calling `xor` twice
(at `scr` and `scr+2^M`; the powers `pw` have `L+1 ≥ M+1` entries). -/
def h2q3k1at_cellsLoop.stmt (c0 : ℕ)
    (X : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atXorSpec c0)) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atCellsSpec c))) :
    Prop := True


set_option linter.unusedVariables false in
/-- (glue, M) The memory-level cell formula (rank table, gate table, transformed source table,
shift ranks) is the gated band of the physical band. -/
def h2q3k1at_glue.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (right : Bool)
    (slab bandNo : ℕ) (mem μ' : ℕ → ℤ) (live : Set ℤ) (tb rk src gt s t : ℕ)
    (hcat : ∀ m < 2^(mid x hp+outer x hp), mem (rk+m) =
      if m ∈ h2q3k1a2Sorted (mid x hp) (outer x hp)
      then ((h2q3k1a2Sorted (mid x hp) (outer x hp)).idxOf m : ℤ) else -1)
    (hsrc : H2Q3K1a2RTabAt mem live (mid x hp) (outer x hp)
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
      (walshTransformBand (h2q3k1a2Phys hp source slab bandNo right)) (2^outer x hp) src)
    (hgate : ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ,
      (h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]? = some (h2q3k1aMask Q.1) →
      ∀ h : Fin (mid x hp) → Bool, mem (gt+ρ*2^mid x hp+h2q3k1aBits h) =
        if h2q3k1a2Gate (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp)
            (outer x hp) Finset.univ).1 plan.regions plan.sites
            (if right then plan.capR else plan.capL)
            (if right then plan.shiftsR else plan.shiftsL)
            (if right then (finProdFinEquiv.symm ⟨b,hb⟩).2.val else (finProdFinEquiv.symm ⟨b,hb⟩).1.val)
            Q h then 1 else 0)
    (hs : s = shiftRank (mid x hp) (plan.shiftsL.get (finProdFinEquiv.symm ⟨b,hb⟩).1))
    (ht : t = shiftRank (mid x hp) (plan.shiftsR.get (finProdFinEquiv.symm ⟨b,hb⟩).2))
    (hcell : ∀ m < 2^(mid x hp+outer x hp), ∀ nb < 2^outer x hp, ∀ a < 2^outer x hp,
      ∀ h1 < 2^mid x hp, ∀ h2 < 2^mid x hp,
      μ' (tb+(m*4^(mid x hp+outer x hp)+(nb*2^outer x hp+a)*4^mid x hp+h1*2^mid x hp+h2)) =
        if (if m ∈ h2q3k1a2Sorted (mid x hp) (outer x hp)
            then ((h2q3k1a2Sorted (mid x hp) (outer x hp)).idxOf m : ℤ) else -1) < 0 then 0 else
          mem (gt+(if m ∈ h2q3k1a2Sorted (mid x hp) (outer x hp)
              then ((h2q3k1a2Sorted (mid x hp) (outer x hp)).idxOf m : ℤ) else -1).toNat*2^mid x hp+
              (if (if right then 1 else 0) = 1 then h2 else h1)) *
          mem (src+(((((if m ∈ h2q3k1a2Sorted (mid x hp) (outer x hp)
              then ((h2q3k1a2Sorted (mid x hp) (outer x hp)).idxOf m : ℤ) else -1).toNat*2^outer x hp+nb)*
              2^outer x hp+a)*4^mid x hp)+(h1 ^^^ s)+2^mid x hp*(h2 ^^^ t)))) (_ :
    ∀ (Q : WalshBandBlock (mid x hp) (outer x hp)) (nb a : Fin (outer x hp) → Bool)
      (h : (Fin (mid x hp) → Bool) × (Fin (mid x hp) → Bool)),
      μ' (tb+h2q3k1aCell Q nb a h) =
        h2q3k1atGated plan b hb right (h2q3k1a2Phys hp source slab bandNo right) Q nb a h) :
    Prop := True

set_option linter.unusedVariables false in
/-- (run, L) The driver. It calls `cat`, `src`, `fwht`, `gate` and the installed `cells`. -/
def h2q3k1at_run.stmt (Q : H2MDictReq) (ps : PlanStage) (c0 c1 c2 c3 c4 : ℕ)
    (X : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atCellsSpec c0)) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2CatSpec c1 A P ∧ H2Q3K1a2SrcSpec Q ps c2 A P ∧
        H2Q3K1a2FwhtSpec c3 A P ∧ H2Q3K1a2GateSpec Q ps c4 A P)
      (H2Q3K1atRunGive Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (band_eq, S) The band is the gated band of `Phys` (`l2bk_physicalWalshBand_congr`). -/
def h2q3k1at_band_eq.stmt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (_ :
    h2q3k1aBand hn source plan b hb z right =
      h2q3k1atGated plan b hb right (h2q3k1a2Phys hp source (h2q3k1aSlab z)
        (h2q3k1aBandNo hn source z right) right)) :
    Prop := True


end

end Frontier
end APSPResearch

end

section

/-! R-chain 1: `H2Staged`/`H2PrepareStage`/`toBuilder` with `H2RouteCert` (prototype). -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## C5B_prepare: the native preparation (C5a–d) -/

/-- What `prepare` leaves. Compared with `H2Built`, the raw control cells other than 100/101 and
the staging array are not yet zeroed (`finish` does that), and the routing is given as
`H2RouteCert`. The header is at `hdr`; the raw job cells are initialized and signed; job cells
and prepared cells avoid the control cells and the staging array; scatter targets are staging
cells. -/
def H2StagedR (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps : ℕ)
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : Prop :=
  ∃ (w V bias lower bound total width : ℕ) (jobs vjobs : ℕ → SelectorTileScheduledJob w)
    (base stage : ℕ) (zl : ℕ → ℕ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+6 ≤ lower ∧ lower+2^(w-1) ≤ bias ∧ bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      ((bias+stage : ℕ) : ℤ),(width : ℤ)] ∧
    oracleLightDenseSpan live hdr 6 ∧ 128 ≤ stage ∧ (stage : ℤ)+width < (2 : ℤ)^(w-1) ∧
    2*(2*x.n : ℤ)^132 < (2 : ℤ)^(w-1) ∧
    (∀ z ∈ h2JobCells jobs total base, 128 ≤ z ∧ z ∉ h2Tracked stage width ∧
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live ∧
      -(2 : ℤ)^(w-1) ≤ mem (oracleWordAddress bias z) ∧ mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) ∧
    (∀ j < total, ∀ z ∈ h2PreparedCells (jobs j) (base+11*j),
      128 ≤ z ∧ (z : ℤ) ∉ h2Tracked stage width) ∧
    (∀ j < total, ∀ i < (jobs j).b.count,
      (jobs j).scatter.base+(jobs j).request i ∈ h2Tracked stage width) ∧
    ((bias+100 : ℕ) : ℤ) ∈ live ∧ ((bias+101 : ℕ) : ℤ) ∈ live ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    mem (bias+100) = base ∧ mem (bias+101) = total ∧
    (∀ j < total, H2VirtualPrepared (jobs j) bias mem (base+11*j)) ∧
    H2RouteCert x hp hn source plan b hb vjobs total stage ∧
    H2FoldLink jobs vjobs total stage width (slabWidth x hp) zl ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ h2CTarget jobs total stage c ∧
      h2CTarget jobs total stage c < (2 : ℤ)^(w-1)) ∧
    H2FoldTable mem live lowCut hdr width zl ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps ∧
    width ≤ steps

/-- The preparation stage: `H2Builder` with postcondition `H2StagedR`. -/
structure H2PrepareStageR (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    H2PassInput ps lim x hp hn source mem live fr plan stop ctx b →
    (need (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ (∀ z < ctx+14, out.mem z = mem z) ∧
        H2StagedR lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) x hp hn source plan b hb

def h2BuildLibR {ps : PlanStage} (S : H2PrepareStageR ps) (base : ℕ) : Program :=
  [h2BuildBody (base+3+S.entry) (base+1),h2FinishBody (base+2),fillBody] ++ S.lib (base+3)

def h2BuildNeedR {ps : PlanStage} (S : H2PrepareStageR ps) (pars : List ℕ) : Need :=
  { word := (S.need pars).word, cells := (S.need pars).cells, depth := (S.need pars).depth+3 }

theorem h2BuildNeedR_poly {ps : PlanStage} (S : H2PrepareStageR ps) : PolyNeedN (h2BuildNeedR S) := by
  obtain ⟨s,k,h⟩ := S.need_poly
  refine ⟨s+3,k,fun pars => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h pars
  have hm := polyBound_mono (s := s) (s' := s+3) (k := k) (k' := k) (by omega) le_rfl pars
  have h1 : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have h8 : polyBound (s+3) k pars = 8*polyBound s k pars := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨hw.trans hm,hc.trans hm,?_⟩
  change (S.need pars).depth+3 ≤ _
  omega


theorem h2BuildLibR_get {ps : PlanStage} {S : H2PrepareStageR ps} {P : Program} {base : ℕ}
    (h : Installed P base (h2BuildLibR S base)) (i : ℕ) (hi : i < 3) :
    P[base+i]? = (h2BuildLibR S base)[i]? :=
  h i (by simp [h2BuildLibR]; omega)

theorem h2BuildLibR_prep {ps : PlanStage} {S : H2PrepareStageR ps} {P : Program} {base : ℕ}
    (h : Installed P base (h2BuildLibR S base)) : Installed P (base+3) (S.lib (base+3)) := by
  intro i hi
  have := h (3+i) (by simp [h2BuildLibR]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,h2BuildLibR,List.getElem?_append_right (by simp)]
  simp

/-- The builder clock constants from those of `prepare` and `widthEnv`. -/
def h2BuildGR {ps : PlanStage} (S : H2PrepareStageR ps) (pars : List ℕ) : ℕ :=
  214*h2Clock S.K S.N S.g pars+2210




end

end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- What `plan` leaves: the pure facts of `H2StagedR`, the image and an 8-word header. -/
def H2PlannedR (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps : ℕ)
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : Prop :=
  ∃ (w V bias lower bound total width : ℕ) (jobs vjobs : ℕ → SelectorTileScheduledJob w)
    (base stage ip : ℕ) (img : List (ℕ × ℤ)) (zl : ℕ → ℕ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+8 ≤ ip ∧ ip+2*img.length ≤ lower ∧ lower+2^(w-1) ≤ bias ∧
    bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      ((bias+stage : ℕ) : ℤ),(width : ℤ),(ip : ℤ),(img.length : ℤ)] ∧
    oracleLightDenseSpan live hdr 8 ∧ Seg mem ip (h2ImageWords img) ∧
    oracleLightDenseSpan live ip (2*img.length) ∧
    128 ≤ stage ∧ (stage : ℤ)+width < (2 : ℤ)^(w-1) ∧
    2*(2*x.n : ℤ)^132 < (2 : ℤ)^(w-1) ∧
    (img.map Prod.fst).Nodup ∧ (∀ p ∈ img, p.1 < 2^(w-1) ∧ -(2 : ℤ)^(w-1) ≤ p.2 ∧ p.2 < (2 : ℤ)^(w-1)) ∧
    H2ImageRealizes img bias jobs total base ∧
    (∀ z ∈ h2JobCells jobs total base, 128 ≤ z ∧ z ∉ h2Tracked stage width ∧
      ∃ x, (z.toNat,x) ∈ img) ∧
    (∃ x, (100,x) ∈ img) ∧ (∃ x, (101,x) ∈ img) ∧
    (∀ j < total, ∀ z ∈ h2PreparedCells (jobs j) (base+11*j),
      128 ≤ z ∧ (z : ℤ) ∉ h2Tracked stage width) ∧
    (∀ j < total, ∀ i < (jobs j).b.count,
      (jobs j).scatter.base+(jobs j).request i ∈ h2Tracked stage width) ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    H2RouteCert x hp hn source plan b hb vjobs total stage ∧
    H2FoldLink jobs vjobs total stage width (slabWidth x hp) zl ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ h2CTarget jobs total stage c ∧
      h2CTarget jobs total stage c < (2 : ℤ)^(w-1)) ∧
    H2FoldTable mem live lowCut hdr width zl ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps ∧
    img.length ≤ steps ∧ width ≤ steps

/-- The plan stage. -/
structure H2PlanStageR (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  W : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    H2PassInput ps lim x hp hn source mem live fr plan stop ctx b →
    (need (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ (∀ z < ctx+14, out.mem z = mem z) ∧
        H2PlannedR lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) x hp hn source plan b hb

def h2PrepLibR {ps : PlanStage} (S : H2PlanStageR ps) (base : ℕ) : Program :=
  [h2PrepBody (base+2+S.entry) (base+1),h2ImageWriteBody] ++ S.lib (base+2)

def h2PrepNeedR {ps : PlanStage} (S : H2PlanStageR ps) (pars : List ℕ) : Need :=
  { word := (S.need pars).word, cells := (S.need pars).cells, depth := (S.need pars).depth+2 }

theorem h2PrepNeedR_poly {ps : PlanStage} (S : H2PlanStageR ps) : PolyNeedN (h2PrepNeedR S) := by
  obtain ⟨s,k,h⟩ := S.need_poly
  refine ⟨s+3,k,fun pars => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h pars
  have hm := polyBound_mono (s := s) (s' := s+3) (k := k) (k' := k) (by omega) le_rfl pars
  have h1 : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have h8 : polyBound (s+3) k pars = 8*polyBound s k pars := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨hw.trans hm,hc.trans hm,?_⟩
  change (S.need pars).depth+2 ≤ _
  omega




end

end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The memory-free facts that part c proves about its jobs, scattering into the `T.width`
compact staging cells with fold table `zl`: those of `H2PlannedR` that part d does not touch,
and the budget. -/
def H2QFactsR (B : H2QBudget) (T : H2QTiles) (zl : ℕ → ℕ) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) : Prop :=
  12 ≤ T.w ∧ T.w ≤ h2WMax B.W (foldedScratchOracleTask.pars x) ∧
  T.width ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  128 ≤ T.stage ∧ (T.stage : ℤ)+T.width < (2 : ℤ)^(T.w-1) ∧
  2*(2*x.n : ℤ)^132 < (2 : ℤ)^(T.w-1) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, 128 ≤ z ∧ z ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j),
    128 ≤ z ∧ (z : ℤ) ∉ h2Tracked T.stage T.width) ∧
  (∀ j < T.total, ∀ i < (T.jobs j).b.count,
    (T.jobs j).scatter.base+(T.jobs j).request i ∈ h2Tracked T.stage T.width) ∧
  SelectorTileScheduledLayout T.jobs T.base T.total (h2Tracked T.stage T.width) ∧
  (∃ vjobs : ℕ → SelectorTileScheduledJob T.w,
    H2RouteCert x hp hn source plan b hb vjobs T.total T.stage ∧
    H2FoldLink T.jobs vjobs T.total T.stage T.width (slabWidth x hp) zl ∧
    ∀ c < T.width, -(2 : ℤ)^(T.w-1) ≤ h2CTarget T.jobs T.total T.stage c ∧
      h2CTarget T.jobs T.total T.stage c < (2 : ℤ)^(T.w-1)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)


/-- Postcondition of part c: the tail input `In` for tiles `T`, the H2 facts, and the fold table
at `r+off`, below `fr`. -/
def H2QCOutR (B : H2QBudget) (In : H2QTailIn) (off : ℕ) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (T : H2QTiles) (zl : ℕ → ℕ), In T (foldedScratchOracleTask.pars x) lim mem live r fr ∧
    H2QFactsR B T zl x hp hn source plan b hb ∧ r+off+T.width ≤ fr ∧
    H2QFoldAt mem live (r+off) T.width zl


set_option maxHeartbeats 2000000 in
/-- (glue) The chain to part c, called with `[b,ctx,ctx+14]`, and the tail are the plan stage. -/
def H2QStage.toPlanR {ps : PlanStage} (B : H2QBudget) {In : H2QTailIn} (off : ℕ)
    (S : H2QStage (h2QStart ps) (H2QCOutR B In off)) (Tl : H2QTail B In) : H2PlanStageR ps where
  lib := S.planLib Tl off
  entry := 0
  K := (S.K+Tl.K+50)+B.KB+0
  W := B.W
  N := max (max S.N Tl.N) B.NB
  g := h2QPlanG S.K S.N S.g Tl.K Tl.N Tl.g B
  need := S.planNeed Tl
  need_poly := S.planNeed_poly Tl
  spec base P hInst lim d x _ hp hn source mem live fr0 plan stop ctx b hb hIn hNeed := by
    set pars := foldedScratchOracleTask.pars x with hpars
    obtain ⟨hBodyP,hInstS,hInstT⟩ := S.planLib_installed Tl off hInst
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only [H2QStage.planNeed] at hW hC hD
    have hSNeed : (S.need pars).Ok lim (ctx+14) (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,by omega,hSp,by omega⟩
    have hStart : h2QStart ps lim x hp hn source plan b hb mem live ctx (ctx+14) :=
      ⟨rfl,fr0,stop,hIn⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := S.spec (base+1) P hInstS lim (d+1) x hp hn source plan b hb mem live ctx (ctx+14)
        hStart hSNeed
    have hFr₁'' : fr₁ ≤ ctx+14+(S.need pars).cells := hFr₁'
    have ht₁' : t₁ ≤ h2Clock S.K S.N S.g pars := ht₁
    obtain ⟨T,zl,hInT,hFacts,hTabFr,hTabLive,hTabVal⟩ := hPost₁
    obtain ⟨hw12,hwMax,hWSteps,hStage128,hStageTop,hTw,hJob,hPrepCells,hScat,hLayout,hCert,hCharge,
      hTime,hCells⟩ := id hFacts
    obtain ⟨vjobs,hOwner,hLink,hCT⟩ := hCert
    have hTNeed : (Tl.need pars).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hR₂Live,hKeep₂,hOut₂⟩ :=
      Tl.spec _ P hInstT lim (d+1) pars T out₁.mem live₁ (b : ℤ) r₁ fr₁ hInT hTime hCells hTNeed
    have hR₂Space : r₂ < lim.space := by omega
    have hSpW : (lim.space : ℤ) ≤ lim.word := hSp
    let σ₀ : State := ⟨frame [(ctx : ℤ),b,hiBase x hp fr0],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    let σ₃ : State := { σ₂ with mem := Function.update σ₂.mem ((v 4).val σ₂).toNat ((v 3 +' k off).val σ₂) }
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+1+S.entry) [v 1,v 0,v 0 +' k 14] 3)
        σ₀ σ₁ ((([v 1,v 0,v 0 +' k 14] : List Expr).map Expr.cost).sum+2+t₁) live live₁ := by
      refine .call ?_ (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;> simp [Expr.Safe,Expr.val,σ₀,Op.eval] <;>
          (try rw [abs_of_nonneg (by omega)]) <;> omega
      · have hArgs : ([v 1,v 0,v 0 +' k 14] : List Expr).map (·.val σ₀) =
            [(b : ℤ),(ctx : ℤ),((ctx+14 : ℕ) : ℤ)] := by
          simp [Expr.val,σ₀,Op.eval]
        rw [hArgs]
        exact hExec₁
    have hLoc3 : σ₁.loc 3 = r₁ := by simp [σ₁,hRet₁]
    have hLoc1 : σ₁.loc 1 = b := by simp [σ₁,σ₀]
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1+(S.lib (base+1)).length+Tl.entry) [v 1,v 3,M (v 3)] 4) σ₁ σ₂
        ((([v 1,v 3,M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
      refine .call ?_ ?_ hBody₂ (show d < lim.depth by omega) ?_
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,Expr.val,Limits.Addr,hLoc3] <;> omega
      · intro e he
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at he
        rcases he with rfl|rfl|rfl <;>
          simp [OracleNativeExpressionReads,Expr.val,hLoc3]
        exact hLive₁
      · have hArgs : ([v 1,v 3,M (v 3)] : List Expr).map (·.val σ₁) =
            [(b : ℤ),(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc3,hLoc1]
          change [(b : ℤ),(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
        rw [hArgs]
        exact hExec₂
    have hLoc4 : σ₂.loc 4 = r₂ := by simp [σ₂,hRet₂]
    have hLoc3' : σ₂.loc 3 = r₁ := by simp [σ₂,σ₁,hRet₁]
    have hV4 : (v 4).val σ₂ = r₂ := by simp [Expr.val,hLoc4]
    have hV3 : (v 3 +' k off).val σ₂ = ((r₁+off : ℕ) : ℤ) := by
      simp [Expr.val,Op.eval,hLoc3']
    have hE3 : OracleNativeInitializedExec lim P d (.store (v 4) (v 3 +' k off)) σ₂ σ₃
        ((v 4).cost+(v 3 +' k off).cost+1) live₂ (insert ((v 4).val σ₂) live₂) := by
      refine .store ?_ ?_ ?_ (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
      · simp [Expr.Safe]
      · simp [Expr.Safe,Expr.val,Op.eval,hLoc3']
        rw [abs_of_nonneg (by omega)]; omega
      · rw [hV4]; simp only [Limits.Addr]; omega
    have hMem₃ : σ₃.mem = Function.update out₂.mem r₂ ((r₁+off : ℕ) : ℤ) := by
      change Function.update out₂.mem ((v 4).val σ₂).toNat ((v 3 +' k off).val σ₂) = _
      rw [hV4,hV3,Int.toNat_natCast]
    have hLoc4₃ : σ₃.loc 4 = r₂ := hLoc4
    have hE4 : OracleNativeInitializedExec lim P d (.set 0 (v 4 +' k 1)) σ₃
        { σ₃ with loc := Function.update σ₃.loc 0 ((v 4 +' k 1).val σ₃) } ((v 4 +' k 1).cost+1)
        (insert ((v 4).val σ₂) live₂) (insert ((v 4).val σ₂) live₂) :=
      .set (by simp [Expr.Safe,Expr.val,Op.eval,hLoc4₃]; rw [abs_of_nonneg (by omega)]; omega)
        (by simp [OracleNativeExpressionReads])
    have hLive₃ : insert ((v 4).val σ₂) live₂ = insert ((r₂ : ℕ) : ℤ) live₂ := by rw [hV4]
    rw [hLive₃] at hE3 hE4
    have hKeep₂' := hExec₂.keeps
    have hLiveSub : live₂ ⊆ insert ((r₂ : ℕ) : ℤ) live₂ := fun _ h => Set.mem_insert_of_mem _ h
    have hClk₁ := h2Clock_add S.K S.N Tl.K Tl.N 50 S.g Tl.g pars
    have hClk₂ := h2Clock_add (S.K+Tl.K+50) (max S.N Tl.N) B.KB B.NB 0
      (fun pars => h2Clock S.K S.N S.g pars+h2Clock Tl.K Tl.N Tl.g pars+50) B.gB pars
    have hClkB : h2Clock B.KB B.NB B.gB pars ≤
        h2Clock ((S.K+Tl.K+50)+B.KB+0) (max (max S.N Tl.N) B.NB) (h2QPlanG S.K S.N S.g Tl.K Tl.N Tl.g B) pars := by
      unfold h2QPlanG; omega
    refine ⟨_,hBodyP,_,_,insert ((r₂ : ℕ) : ℤ) live₂,r₂+1,?_,.seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,?_,?_⟩
    · have hc1 : (([v 1,v 0,v 0 +' k 14] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have hc2 : (([v 1,v 3,M (v 3)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have hc3 : (v 4).cost+(v 3 +' k off).cost+1 ≤ 10 := by simp [Expr.cost]
      have hc4 : (v 4 +' k 1).cost+1 ≤ 10 := by simp [Expr.cost]
      change _ ≤ h2Clock ((S.K+Tl.K+50)+B.KB+0) (max (max S.N Tl.N) B.NB)
        (h2QPlanG S.K S.N S.g Tl.K Tl.N Tl.g B) pars
      unfold h2QPlanG
      omega
    · simp [σ₃,σ₂,hRet₂,Expr.val,Op.eval]
    · intro z hz
      change σ₃.mem z = mem z
      rw [hMem₃,Function.update_of_ne (by omega),hKeep₂ z (by omega)]
      exact hKeep₁ z hz
    · have hOut₃ : H2QTileOut T lim σ₃.mem (insert ((r₂ : ℕ) : ℤ) live₂) r₂ :=
        hOut₂.transport (fun z hz => by rw [hMem₃,Function.update_of_ne (by omega)]) hLiveSub
      obtain ⟨V,bias,lower,bound,ip,img,hPre,hV,hRip,hIpLower,hLowerBias,hBiasBound,hSeg,hHdrLive,
        hImgSeg,hImgLive,hNodup,hRange,hReal,hJobImg,h100,h101,hLen⟩ := hOut₃
      have hTimeLe : img.length ≤ h2QTileTime T := by
        unfold h2QTileTime; omega
      have hTab₃ : H2FoldTable σ₃.mem (insert ((r₂ : ℕ) : ℤ) live₂) (ctx+14) (r₂+1) T.width zl := by
        refine ⟨r₁+off,by omega,by omega,?_,?_,fun i h0 h1 => hLiveSub (hKeep₂' (hTabLive i h0 h1)),?_⟩
        · rw [hMem₃,show r₂+1-1 = r₂ by omega,Function.update_self]
        · rw [show r₂+1-1 = r₂ by omega]; exact Set.mem_insert _ _
        · intro c hc
          rw [hMem₃,Function.update_of_ne (by omega),hKeep₂ _ (by omega)]
          exact hTabVal c hc
      refine ⟨T.w,V,bias,lower,bound,T.total,T.width,T.jobs,vjobs,T.base,T.stage,ip,img,zl,by omega,
        hw12,hwMax,hPre,hV,by omega,by omega,hIpLower,hLowerBias,hBiasBound,hSeg,hHdrLive,hImgSeg,
        hImgLive,hStage128,hStageTop,hTw,hNodup,hRange,hReal,?_,h100,h101,hPrepCells,hScat,hLayout,
        hOwner,hLink,hCT,hTab₃,hCharge.trans hClkB,(hTimeLe.trans hTime).trans hClkB,
        hWSteps.trans hClkB⟩
      intro z hz
      obtain ⟨h128,hT⟩ := hJob z hz
      exact ⟨h128,hT,hJobImg z hz⟩

end

end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `H2QFacts2 → H2QFactsR` by `frontierH2Q2_anchorCert` (no bridge). -/
theorem H2QFacts2.toFactsR {B : H2QBudget} {T : H2QTiles} {zl : ℕ → ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (h : H2QFacts2 B T zl x hp hn source plan b hb) : H2QFactsR B T zl x hp hn source plan b hb := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,⟨vjobs,hA,hL,hC⟩,h12,h13,h14⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,⟨vjobs,frontierH2Q2_anchorCert hA,hL,hC⟩,h12,h13,h14⟩

theorem H2QDensed2.toCOutR {B : H2QBudget} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2QDensed2 B lim x hp hn source plan b hb mem live r fr) :
    H2QCOutR B (H2QStager.tailIn B (H2QDenseIn2 B.menu)) 10 lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨T,zl,hIn,hF,hD,hH,hFr,hTab⟩ := h
  exact ⟨T,zl,⟨hIn,hD,hH⟩,hF.toFactsR,hFr,hTab⟩



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

section
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
local notation "Mid" => OraclePackedLayout.middleBits (oracleUnitPackedLayout x 0 hp)
local notation "Outer" => (⌈(10107/1000 : ℝ)*(Mid : ℝ)⌉₊-Mid)
local notation "Runs" => (2*(Mid+Outer)+1)

set_option maxHeartbeats 800000 in
theorem fromPrefixWithInput
    {lim : Limits} {P : Program}
    {d fr pPrefix pSlabs pScratch pZero prefixFuel slabFuel : ℕ}
    {source : ℕ → ℤ} {ready : Set ℤ} {Region : Type*} {slabBody : Stmt}
    (hPrefixCode : P[pPrefix]? = some (oracleLightPhysicalScratchSetupZeroBody pScratch pZero))
    (hSlabCode : P[pSlabs]? = some slabBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let original := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    let args : List ℤ := original ++ [(desc : ℤ),base,base+width,powers,desc+8]
    desc+8 ≤ lim.space →
    (∃ out t final, t ≤ prefixFuel ∧
      OracleNativeInitializedExec lim P (d+1) (oracleLightPhysicalScratchSetupZeroBody pScratch pZero)
        ⟨frame original,source⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      Kept source out.mem base) →
    (∀ mem final, ready ⊆ final → Seg mem desc fields → oracleLightDenseSpan final desc 8 →
      Seg mem (base+width) (List.replicate width 0) → oracleLightDenseSpan final (base+width : ℕ) width →
      Seg mem powers (powList 2 (Nat.size x.s)) → oracleLightDenseSpan final powers (Nat.size x.s) →
      Kept source mem base →
      OracleLightPhysicalCollapsedProducesFrom x hp hn lim P (d+1) fr slabFuel slabBody source final Region args mem) →
    OracleLightPhysicalCollapsedProduces x hp hn lim P d fr (prefixFuel+slabFuel+35)
      (oracleLightPhysicalWorkspaceProducerBody pPrefix pSlabs) source ready Region := by
  intro original base width powers desc fields args hFit hPrefix hSlabs
  obtain ⟨prepared,t,live,ht,hRun,hPtr,hSeg,hSpan,hHigh,hHighLive,hPower,hPowerLive,hKeep⟩ := hPrefix
  obtain ⟨written,u,finishDesc,final,slabs,hu,hBuild,hRet,hEnd,hFields,hLive⟩ :=
    hSlabs prepared.mem live hRun.keeps hSeg hSpan hHigh hHighLive hPower hPowerLive hKeep
  have hArity : original.length = 8 := rfl
  let initial : State := ⟨frame original,source⟩
  let middle : State := ⟨Function.update initial.loc 8 (prepared.loc 0),prepared.mem⟩
  have hInput : ((List.range 8).map v).map (·.val initial) = original := by
    apply List.ext_getElem
    · simp [hArity]
    · intro i _ hj
      simp [initial,frame,Expr.val,hj]
  have hFirst := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (x := 8)
    (args := (List.range 8).map v) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hPrefixCode hDepth (by rw [hInput]; exact hRun)
  have hPrefixArgs : ((List.range 8).map v).map (·.val middle) = original := by
    rw [← hInput]
    apply List.map_congr_left
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hi' : i ≠ 8 := by have := List.mem_range.mp hi; omega
    simp [middle,Expr.val,Function.update_of_ne hi']
  have hAt (j : ℕ) (hj : j < 8) :
      (M (v 8 +' k j)).val middle = fields[j]'(by simpa [fields] using hj) := by
    have h := hSeg j (by simpa [fields] using hj)
    simpa [middle,Expr.val,Op.eval,hPtr,Nat.cast_add] using h
  have hStageArgs : oracleLightPhysicalWorkspaceStageArgs.map (·.val middle) = args := by
    have h₀ := hAt 0 (by decide)
    have h₁ := hAt 1 (by decide)
    have h₂ := hAt 2 (by decide)
    have h₄ := hAt 4 (by decide)
    have hz : (M (v 8)).val middle = (base : ℤ) := by
      simpa [fields,Expr.val,Op.eval] using h₀
    unfold oracleLightPhysicalWorkspaceStageArgs
    rw [show List.range 9 = List.range 8 ++ [8] by decide, List.map_append, List.map_append,
      List.map_append, hPrefixArgs]
    simp only [List.map_cons,List.map_nil,List.append_assoc, List.cons_append]
    rw [hz,h₁,h₂,h₄]
    simp [middle,Expr.val,hPtr,args,fields]
  have hAddr (j : ℕ) (hj : j < 8) : Limits.Addr lim ((v 8 +' k j).val middle) := by
    simp [middle,Expr.val,Op.eval,hPtr,Limits.Addr]
    omega
  have hSafeAt (j : ℕ) (hj : j < 8) : (M (v 8 +' k j)).Safe lim middle := by
    refine ⟨?_,hAddr j hj⟩
    simp [middle,Expr.val,Op.eval,Expr.Safe,hPtr,abs_le]
    omega
  have hLiveAt (j : ℕ) (hj : j < 8) : OracleNativeExpressionReads middle live (M (v 8 +' k j)) := by
    refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [middle,Expr.val,Op.eval,hPtr] using hSpan j (by positivity) (by exact_mod_cast hj)
  have hSafe : ∀ e ∈ oracleLightPhysicalWorkspaceStageArgs, e.Safe lim middle := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact ⟨trivial,by simpa [Expr.val,Op.eval] using hAddr 0 (by decide)⟩
      · exact hSafeAt 1 (by decide)
      · exact hSafeAt 2 (by decide)
      · exact hSafeAt 4 (by decide)
  have hRead : ∀ e ∈ oracleLightPhysicalWorkspaceStageArgs, OracleNativeExpressionReads middle live e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      trivial
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · exact ⟨trivial,by simpa [middle,Expr.val,hPtr] using hSpan 0 (by decide) (by decide)⟩
      · exact hLiveAt 1 (by decide)
      · exact hLiveAt 2 (by decide)
      · exact hLiveAt 4 (by decide)
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := middle) (x := 0)
    (args := oracleLightPhysicalWorkspaceStageArgs) hSafe hRead hSlabCode hDepth
    (by rw [hStageArgs]; exact hBuild)
  let out : State := ⟨Function.update middle.loc 0 (written.loc 0),written.mem⟩
  have hCost₁ : (((List.range 8).map v).map Expr.cost).sum = 8 := by decide +kernel
  have hCost₂ : (oracleLightPhysicalWorkspaceStageArgs.map Expr.cost).sum = 23 := by decide +kernel
  refine ⟨out,_,finishDesc,final,slabs,?_,.seq hFirst hCall,?_,hEnd,hFields,hLive⟩
  · omega
  · simpa only [out,Function.update_self] using hRet

end

theorem oracleLightPhysicalWorkspaceProcedures_get (core : Program)
    (e : OracleLightPhysicalWorkspaceEntries) (i : ℕ) (hi : i < 5) :
    (oracleLightPhysicalWorkspaceProgram core e)[core.length+i]? =
      (oracleLightPhysicalWorkspaceProcedures core.length e)[i]? := by
  unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
  have hLen : (oracleLightPhysicalWorkspaceProcedures core.length e).length = 5 := rfl
  rw [List.getElem?_append_left (by simp [hLen]; omega),
    List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem oracleLightPhysicalWorkspaceWriter_get (core : Program)
    (e : OracleLightPhysicalWorkspaceEntries) :
    (oracleLightPhysicalWorkspaceProgram core e)[core.length+5]? =
      some oracleLightPhysicalFinishDescriptorBody := by
  unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
  have hLen : (core ++ oracleLightPhysicalWorkspaceProcedures core.length e).length = core.length+5 := by
    simp [oracleLightPhysicalWorkspaceProcedures]
  rw [List.getElem?_append_right (by rw [hLen]),hLen,Nat.sub_self]
  rfl

theorem oracleLightPhysicalWorkspaceCore_get {core : Program}
    {e : OracleLightPhysicalWorkspaceEntries} {i : ℕ} {body : Stmt}
    (h : core[i]? = some body) :
    (oracleLightPhysicalWorkspaceProgram core e)[i]? = some body :=
  getElem?_append_of_eq_some (getElem?_append_of_eq_some h _) _

set_option maxHeartbeats 1500000 in
theorem solvesWithInput
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabBody : Stmt} {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need} {Region : Type*}
    (hCutoff : 4 ≤ cutoff)
    (hSlabCode : core[e.slabs]? = some slabBody)
    (hLog : core[e.log]? = some walshPackingLogBody)
    (hDelta : core[e.delta]? = some (oracleLightDenseSweepDeltaBody e.blockCount))
    (hCount : core[e.blockCount]? = some walshRuntimeBlockCountBody)
    (hBits : core[e.bits]? = some blockBitsBody) (hPowers : core[e.powers]? = some powTableBody)
    (hFill : core[e.fill]? = some fillBody) (hQuot : core[e.quotient]? = some exactQuotientBody)
    (hSlabs : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr →
      (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) →
      ∀ (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p],
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
        let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
        (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) →
        (2*x.n : ℤ)^132 ≤ lim.word →
        StageWithInput x hp hn lim (oracleLightPhysicalWorkspaceProgram core e ++ R)
          (d+2) fr (slabTime (foldedScratchOracleTask.pars x)) slabBody source Region) :
    SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      (oracleLightPhysicalWorkspaceProgram core e) (core.length+10)
      (oracleLightPhysicalCollapsedClock (oracleLightPhysicalWorkspaceBuildTime slabTime))
      (oracleLightPhysicalWorkspaceNeed slabNeed) := by
  let need := oracleLightPhysicalWorkspaceNeed slabNeed
  let linked := core ++ oracleLightPhysicalWorkspaceProcedures core.length e
  have hLen : linked.length = core.length+5 := by simp [linked,oracleLightPhysicalWorkspaceProcedures]
  have hb : linked[core.length+4]? = some (oracleLightPhysicalWorkspaceProducerBody (core.length+3) e.slabs) := by
    unfold linked
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    rfl
  rw [show core.length+10 = linked.length+5 by omega]
  refine oracleLightPhysicalCollapsedProgram_solves (core := linked) (pBuild := core.length+4)
    (pQuot := e.quotient) (Region := Region) (need := need)
    (buildTime := oracleLightPhysicalWorkspaceBuildTime slabTime)
    hb (getElem?_append_of_eq_some hQuot _) (fun pars => (by decide : 4 ≤ 6).trans (oracleLightPhysicalWorkspaceNeed_depth slabNeed pars)) ?_
  intro R lim d x source fr hPre hGuard hNeed hp hn _
  let P := oracleLightPhysicalWorkspaceProgram core e ++ R
  have hGuard' : (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) := hGuard
  have hD : d+5 < lim.depth := by
    have h := hNeed.depth
    have hD := oracleLightPhysicalWorkspaceNeed_depth slabNeed (foldedScratchOracleTask.pars x)
    change d+(oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).depth ≤ lim.depth at h
    omega
  have hFit := hGuard'.2
  have hn₂ : 2 ≤ x.n := by have h := hFit.1; omega
  have hPN : x.p ≤ x.n^2 :=
    hGuard'.1.1.1.trans (by simpa [pow_two] using Nat.le_mul_of_pos_right x.n hn)
  have hMid := oracleLightPhysicalTrialFits_middle hCutoff hFit
  have getSlot (i : ℕ) (hi : i < 5) :
      P[core.length+i]? = (oracleLightPhysicalWorkspaceProcedures core.length e)[i]? := by
    change (oracleLightPhysicalWorkspaceProgram core e ++ R)[core.length+i]? = _
    rw [List.getElem?_append_left (by
      unfold oracleLightPhysicalWorkspaceProgram oracleLightPhysicalCollapsedProgram
      simp [oracleLightPhysicalWorkspaceProcedures]
      omega)]
    exact oracleLightPhysicalWorkspaceProcedures_get core e i hi
  have wc : P[core.length+5]? = some oracleLightPhysicalFinishDescriptorBody :=
    getElem?_append_of_eq_some (oracleLightPhysicalWorkspaceWriter_get core e) R
  have ha : ∀ {i body}, core[i]? = some body → P[i]? = some body :=
    fun h => getElem?_append_of_eq_some (oracleLightPhysicalWorkspaceCore_get h) R
  obtain ⟨start,t,live,ht,hRun,hRet,hDesc,hReady,hHigh,hHighLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalScratchSetupZero_fromInput x hp (P := P) (d := d+2) (ready := Set.Ico 0 (fr : ℤ))
      ((getSlot 0 (by decide)).trans rfl) ((getSlot 1 (by decide)).trans rfl)
      ((getSlot 2 (by decide)).trans rfl) (ha hFill) (ha hLog) (ha hDelta) (ha hCount)
      (ha hBits) (ha hPowers) wc (by omega) hNeed.space hPre hn₂ hPN hMid
      (oracleLightPhysicalWorkspaceNeed_word hNeed) (oracleLightPhysicalWorkspaceNeed_cells hNeed)
  have hPrefix :=
    fromPrefixWithInput x hp hn (P := P) (d := d+1)
      (slabFuel := slabTime (foldedScratchOracleTask.pars x)+
        selectorPositivePowerTime ((oracleUnitPackedLayout x 0 hp).middleBits+
          (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊-
            (oracleUnitPackedLayout x 0 hp).middleBits))+75)
      ((getSlot 3 (by decide)).trans rfl) (ha hSlabCode) (by omega) hNeed.space
      (oracleLightPhysicalScratchWorkspace_fits x hp hPre.2.2.1 hMid (oracleLightPhysicalWorkspaceNeed_cells hNeed))
      ⟨start,t,live,ht,hRun,hRet,hDesc,hReady,hHigh,hHighLive,hPow,hPowLive,hKeep⟩
      (hSlabs R lim d x source fr hPre hGuard' hp hn
        (oracleLightPhysicalWorkspaceNeed_stage hp hPre.2.2.1 hMid hNeed)
        (oracleLightPhysicalWorkspaceNeed_word hNeed))
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  have hClock : oracleLightPhysicalWorkspaceBuildTime slabTime (foldedScratchOracleTask.pars x) =
      oracleLightPhysicalResultSetupTime x.n x.s x.p+fillTime (x.len*(2*dim+1))+96+
        (slabTime (foldedScratchOracleTask.pars x)+selectorPositivePowerTime dim+75)+35 := by
    change oracleLightPhysicalResultSetupTime x.n x.s x.p+slabTime (foldedScratchOracleTask.pars x)+
      (fillTime (x.len*(2*dim+1))+selectorPositivePowerTime dim+206) = _
    omega
  rw [hClock]
  exact hPrefix

theorem frontier_endpoint_withInput_done_aux
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabBody : Stmt} {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need} {Region Job : Type*}
    (hCutoff : 4 ≤ cutoff)
    (hSlabCode : core[e.slabs]? = some slabBody)
    (hLog : core[e.log]? = some walshPackingLogBody)
    (hDelta : core[e.delta]? = some (oracleLightDenseSweepDeltaBody e.blockCount))
    (hCount : core[e.blockCount]? = some walshRuntimeBlockCountBody)
    (hBits : core[e.bits]? = some blockBitsBody) (hPowers : core[e.powers]? = some powTableBody)
    (hFill : core[e.fill]? = some fillBody) (hQuot : core[e.quotient]? = some exactQuotientBody)
    (hSlabs : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr →
      (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p) →
      ∀ (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p],
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
        let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
        (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) →
        (2*x.n : ℤ)^132 ≤ lim.word →
        StageWithInput x hp hn lim (oracleLightPhysicalWorkspaceProgram core e ++ R)
          (d+2) fr (slabTime (foldedScratchOracleTask.pars x)) slabBody source Region)
    (hNeed : PolyNeedN slabNeed)
    (hWork : WalshHostWorkBound Job slabTime (fun p => p ≠ 1)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  have hNonunit : WalshHostWorkBound Job (oracleLightNonunitFuel slabTime) (fun p => p ≠ 1) := by
    intro threshold inflation degree hThreshold hInflation
    obtain ⟨slots,otherC,routeC,hC,hBudget⟩ := hWork threshold inflation degree hThreshold hInflation
    refine ⟨slots,otherC,routeC,hC,?_⟩
    filter_upwards [hBudget] with n hBudget
    intro U hU hDegree s guard floor factors hLen hPool hRun
    simpa [oracleLightNonunitFuel,hRun] using hBudget U hU hDegree factors hLen hPool hRun
  exact fullFoldAPSP_of_physicalWorkspaceProgram
    (solvesWithInput hCutoff hSlabCode hLog hDelta hCount hBits
      hPowers hFill hQuot hSlabs) hNeed
    (walshHostOracle_charge_of_work hNonunit (by
      intro n U p hp
      have hp' : p = 1 := Classical.not_not.mp hp
      simp [oracleLightNonunitFuel,hp']))

theorem frontier_endpoint_withInput_done : stub_pi% @APSPResearch.Frontier.frontier_endpoint_withInput.stmt :=
  @frontier_endpoint_withInput_done_aux

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate

theorem frontier_slabNeed_poly_done : stub_pi% @APSPResearch.Frontier.frontier_slabNeed_poly.stmt := by
  intro ps lo hi ds
  obtain ⟨s1,k1,h1⟩ := ps.need_poly
  obtain ⟨s2,k2,h2⟩ := lo.need_poly
  obtain ⟨s3,k3,h3⟩ := hi.need_poly
  obtain ⟨s4,k4,h4⟩ := ds.need_poly
  let S := max (max (max s1 s2) (max s3 s4)) 5
  let K := max (max (max k1 k2) (max k3 k4)) 4
  refine ⟨S+6, K, fun pars => ?_⟩
  let Q := (pars.map (·+1)).prod
  let b := polyBound S K pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m3 : polyBound s3 k3 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m4 : polyBound s4 k4 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hn : parN pars + 1 ≤ Q := oracleParam_le_prod pars 0
  have hQ4 : 28*(parN pars+1)^4 ≤ 32*b := calc
    _ ≤ 32*Q^4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn _)
    _ = polyBound 5 4 pars := rfl
    _ ≤ b := polyBound_mono (by omega) (by omega) pars
    _ ≤ _ := by omega
  have hdouble : polyBound (S+6) K pars = 64*b := by
    rw [Nat.add_comm S 6, ← polyBound_mul S 6 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  obtain ⟨c1,c2,c3⟩ := h3 pars
  obtain ⟨d1,d2,d3⟩ := h4 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max (max _ _) (max _ _) ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show 28*(parN pars+1)^4 + _ ≤ _
    omega
  · show max (max _ _) (max _ _) + 1 ≤ _
    have : max (max (ps.need pars).depth (lo.need pars).depth) (max (hi.need pars).depth (ds.need pars).depth) ≤ b :=
      max_le (max_le (by omega) (by omega)) (max_le (by omega) (by omega))
    omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Light.Compiler Filter APSP.PriceCertificate

/-- Relocatable copy of `oracleLightLCMPowerSetupBody`. -/
def dscPowerSetupBody (pBits pPow : ℕ) : Stmt :=
  .call pBits [v 0] 2 ;;
  .set 2 (k 60 *' v 2 +' k 3) ;;
  .call pPow [v 1,v 2,k 2] 3 ;;
  .set 0 (v 2)

/-- Relocatable copy of `oracleLightPhysicalCommonLCMBody`. -/
def dscCommonBody (pSetup pLCM : ℕ) : Stmt :=
  .call pSetup [v 0,v 1] 4 ;;
  .call pLCM [v 2,v 3,v 1,v 4 -' k 2] 0

theorem dscPowerSetup_meets
    {lim : Limits} {P : Program} {d n dst entry pBits pPow : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (dscPowerSetupBody pBits pPow))
    (hb : P[pBits]? = some blockBitsBody) (hp : P[pPow]? = some powTableBody)
    (hn : 0 < n) (hDepth : d < lim.depth)
    (hRegion : dst+oracleLightLCMPowerCount n ≤ lim.space)
    (hWords : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    Meets lim P entry d [n,dst] μ
      (oracleLightLCMPowerSetupTime n) (fun ret out =>
        ret = (oracleLightLCMPowerCount n : ℤ) ∧
        Seg out dst (powList 2 (oracleLightLCMPowerCount n)) ∧
        SameOutside μ out dst (oracleLightLCMPowerCount n)) := by
  have hPow := (oracleLightLCMPowerCount_word hn).trans hWord
  have hSize : Nat.size n ≤ oracleLightLCMPowerCount n := by unfold oracleLightLCMPowerCount; omega
  have hSmall : (2 : ℤ)^Nat.size n ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hSize).trans hPow
  have hBits : (Nat.size n : ℤ) ≤ lim.word := by have := Nat.lt_size_self n; omega
  have hCountWord : (oracleLightLCMPowerCount n : ℤ) ≤ lim.word := by omega
  have h60 : (60 : ℤ) ≤ lim.word := by
    have hb : (2 : ℤ)^6 ≤ (2*n : ℤ)^132 := by
      exact (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by decide : 6 ≤ 132)).trans
        (pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 2) (by omega) _)
    norm_num at hb
    omega
  have hMul : (60 : ℤ)*Nat.size n ≤ lim.word := by
    unfold oracleLightLCMPowerCount at hCountWord
    push_cast at hCountWord
    omega
  have hB := blockBits_meets (d := d+1) (μ := μ) hb hSmall hBits
  apply Meets.of_body he
  unfold dscPowerSetupBody oracleLightLCMPowerSetupTime
  light_call hB with ret mem hPost
  obtain ⟨rfl,hMem⟩ := hPost
  subst mem
  have hCountEq : (60 : ℤ)*Nat.size n+3 = (oracleLightLCMPowerCount n : ℤ) := by
    simp [oracleLightLCMPowerCount]
  light_set (oracleLightLCMPowerCount n : ℤ) using hCountEq,hMul,hCountWord
  have hP := powTable_meets (d := d+1) (b := 2) (μ := μ) hp hWords hRegion
    (fun j hj => by push_cast; exact (pow_le_pow_right₀ (by decide) hj).trans hPow)
  light_call hP with ret out hPost
  light_set (oracleLightLCMPowerCount n : ℤ)
  exact ⟨rfl,hPost⟩


theorem dscPowerSetup_initialized
    {lim : Limits} {P : Program} {d t n dst pBits pPow : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hb : P[pBits]? = some blockBitsBody) (hp : P[pPow]? = some powTableBody)
    (h : Exec lim P d (dscPowerSetupBody pBits pPow)
      ⟨frame [n,dst],μ⟩ out t)
    (hMax : (2 : ℤ)^Nat.size n ≤ lim.word) (hSize : (Nat.size n : ℤ) ≤ lim.word) :
    ∃ final, OracleNativeInitializedExec lim P
      d (dscPowerSetupBody pBits pPow) ⟨frame [n,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (oracleLightLCMPowerCount n) := by
  unfold dscPowerSetupBody at h ⊢
  cases h with | seq hBits hTail =>
  have hBitsSpec := oracleLightNativeCall_post
    (by simpa [frame,Expr.val] using blockBits_meets (d := d+1) (μ := μ) hb hMax hSize)
    hBits
  cases hBits with | @call _ _ counted _ _ _ _ _ hs hCode hd hRun =>
  rw [hb,Option.some.injEq] at hCode
  cases hCode
  have hBit : counted.loc 0 = (Nat.size n : ℤ) := hBitsSpec.1
  obtain ⟨mid,hTrackBits⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hRun (by simp) (by decide) ready
  cases hTail with | seq hSet hTail =>
  cases hSet with | set hSet =>
  cases hTail with | seq hPow hRet =>
  cases hPow with | call hSafePow hCode hd' hRunPow =>
  rw [hp,Option.some.injEq] at hCode
  cases hCode
  cases hRet with | set hRet =>
  have hLen : (0 : ℤ) ≤ oracleLightLCMPowerCount n := by positivity
  obtain ⟨final,hTrackPow,hTable,_⟩ := oracleNativePowerTable_initialized (r := mid) hRunPow
    (by simp [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne])
    (by simpa [Light.PowTable.Len,frame,Expr.val,Op.eval,Function.update_of_ne,
      hBit,oracleLightLCMPowerCount] using hLen)
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hb hd hTrackBits)
    (.seq (.set hSet ⟨⟨trivial,trivial⟩,trivial⟩)
      (.seq (.call hSafePow (by simp [OracleNativeExpressionReads]) hp hd' hTrackPow)
        (.set hRet trivial))),?_⟩
  intro j hj hEnd
  have hjCast : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj
  have hp := (hTable j.toNat (by simpa [Light.PowTable.Len,frame,Expr.val,Op.eval,
    Function.update_of_ne,hBit,oracleLightLCMPowerCount,hjCast] using hEnd)).1
  simpa [Light.PowTable.Dest,frame,Expr.val,Function.update_of_ne,hjCast] using hp


theorem dscPowerSetup_ends
    {lim : Limits} {P : Program} {d n dst entry pBits pPow : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (dscPowerSetupBody pBits pPow))
    (hb : P[pBits]? = some blockBitsBody) (hp : P[pPow]? = some powTableBody)
    (hn : 0 < n) (hDepth : d < lim.depth)
    (hRegion : dst+oracleLightLCMPowerCount n ≤ lim.space)
    (hWords : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightLCMPowerSetupTime n ∧
      OracleNativeInitializedExec lim P
        d (dscPowerSetupBody pBits pPow) ⟨frame [n,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (oracleLightLCMPowerCount n) ∧
      out.loc 0 = (oracleLightLCMPowerCount n : ℤ) ∧
      Seg out.mem dst (powList 2 (oracleLightLCMPowerCount n)) ∧
      SameOutside μ out.mem dst (oracleLightLCMPowerCount n) := by
  obtain ⟨body,hCode,out,t,hRun,hTime,hPost⟩ :=
    dscPowerSetup_meets he hb hp (μ := μ) hn hDepth hRegion hWords hWord
  have hCode := Option.some.inj (he.symm.trans hCode)
  cases hCode
  have hSize : Nat.size n ≤ oracleLightLCMPowerCount n := by unfold oracleLightLCMPowerCount; omega
  have hMax : (2 : ℤ)^Nat.size n ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hSize).trans ((oracleLightLCMPowerCount_word hn).trans hWord)
  have hSizeWord : (Nat.size n : ℤ) ≤ lim.word := by have := Nat.lt_size_self n; omega
  obtain ⟨final,hTrack,hTable⟩ := dscPowerSetup_initialized hb hp hRun hMax hSizeWord
  exact ⟨out,t,final,hTime,hTrack,hTable,hPost⟩


theorem dscCommonLCM_ends
    {lim : Limits} {P : Program} {d n powers H scratch pSetup pLCM pGcd pMod pQuot pBits pPow : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hPowerCode : P[pSetup]? = some (dscPowerSetupBody pBits pPow))
    (hb : P[pBits]? = some blockBitsBody) (hpow : P[pPow]? = some powTableBody)
    (hLCM : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hGcd : P[pGcd]? = some (walshGcdBody pMod)) (hMod : P[pMod]? = some emodBody)
    (hQuot : P[pQuot]? = some exactQuotientBody)
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hDepth : d+2 < lim.depth)
    (hPowers : powers+oracleLightLCMPowerCount n ≤ scratch)
    (hFree : scratch+(Nat.log 2 (2^(60*(Nat.log 2 n+1))+1)+2) ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hWord : (2*n : ℤ)^132 ≤ lim.word) :
    ∃ out t final, t ≤ oracleLightPhysicalCommonLCMTime n H ∧
      OracleNativeInitializedExec lim P d
        (dscCommonBody pSetup pLCM) ⟨frame [n,powers,H,scratch],μ⟩ out t ready final ∧
      out.loc 0 = (Nat.lcmUpto H : ℤ) ∧
      Seg out.mem powers (powList 2 (oracleLightLCMPowerCount n)) ∧
      oracleLightDenseSpan final powers (oracleLightLCMPowerCount n) ∧
      ∀ i < scratch, Outside powers (oracleLightLCMPowerCount n) i → out.mem i = μ i := by
  let bits := 60*(Nat.log 2 n+1)+1
  let V := (2 : ℕ)^(60*(Nat.log 2 n+1))
  have hPowerFit : powers+oracleLightLCMPowerCount n ≤ lim.space := by omega
  obtain ⟨before,t,live,ht,hSetup,hTableLive,hRet,hSeg,hFrame⟩ :=
    dscPowerSetup_ends (d := d+1) (μ := μ) (ready := ready) hPowerCode hb hpow
      hn (by omega) hPowerFit hSpace hWord
  have hSetup' : OracleNativeInitializedExec lim P (d+1) (dscPowerSetupBody pBits pPow)
      ⟨frame [n,powers],μ⟩ before t ready live := hSetup
  let a : State := ⟨frame [n,powers,H,scratch],μ⟩
  let b : State := ⟨Function.update a.loc 4 (before.loc 0),before.mem⟩
  have hCallSetup := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 0,v 1]) (x := 4) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hPowerCode (by omega) (by exact hSetup')
  obtain ⟨hNormPow,hNormLive,_,_⟩ := oracleLightLCMPowers_restrict hn hH hSeg hTableLive
  obtain ⟨hHV,hVal,hLCMBits,hLCMWord,hLCMProd⟩ := walshLCM_parameters_fit hn hH hWord
  have hBitsEnd : powers+bits ≤ scratch := by
    rw [oracleLightLCMPowerCount_eq hn] at hPowers
    dsimp [bits]
    omega
  obtain ⟨body,hCode,computed,u,hExec,hu,hLCMRet,hKept⟩ :=
    walshLCM_meets (d := d+1) (μ := before.mem) (V := V) hLCM hGcd hMod hQuot
      hDepth hSpace hLCMWord hLCMProd hFree hNormPow hBitsEnd hHV hVal hLCMBits
  rw [hLCM,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack⟩ := oracleLightWalshLCM_initialized hMod hGcd hQuot hExec
    (by simpa [frame] using hNormLive)
  change u ≤ walshLCMTime H V bits at hu
  have hBit : (oracleLightLCMPowerCount n : ℤ)-2 = (bits : ℤ) := by
    rw [oracleLightLCMPowerCount_eq hn]
    dsimp [bits]
    omega
  have hBitWord : (bits : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (show bits ≤ lim.space by omega)).trans hSpace
  have hArgs : ([v 2,v 3,v 1,v 4 -' k 2] : List Expr).map (·.val b) =
      [(H : ℤ),scratch,powers,bits] := by
    simp [a,b,Expr.val,Op.eval,frame,hRet,hBit]
  have hSafe : ∀ e ∈ ([v 2,v 3,v 1,v 4 -' k 2] : List Expr), e.Safe lim b := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [a,b,Expr.Safe,Expr.val,Op.eval,hRet,hBit]
    omega
  have hCallLCM := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := b) (x := 0) (r := live)
    hSafe (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _) hLCM (by omega) (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update b.loc 0 (computed.loc 0),computed.mem⟩
  refine ⟨out,4+t+(8+u),final,?_,.seq hCallSetup hCallLCM,?_,?_,?_,?_⟩
  · change _ ≤ oracleLightLCMPowerSetupTime n+walshLCMTime H V bits+13
    omega
  · simpa [out] using hLCMRet
  · intro j hj
    have hj' : j < oracleLightLCMPowerCount n := by simpa using hj
    exact (hKept (powers+j) (by omega)).trans (hSeg j hj)
  · intro j hj hj'
    exact hTrack.keeps (hTableLive j hj hj')
  · intro i hi hOutside
    exact (hKept i hi).trans (hFrame i hOutside)


/-! ## The descriptor library -/

/-- Entry: mid, outer, dim, len, LCM, size s, then the descriptor writer. Registers 0..13 are
the slab ABI plus the plan end `stop` in register 13. -/
def dscEntryBody (b : ℕ) : Stmt :=
  .call (b+4) [v 5 *' v 6,k 4,k 1,v 13] 14 ;;
  .set 15 (M (v 13)) ;;
  .call (b+5) [v 15] 16 ;;
  .set 17 (v 15 +' v 16) ;;
  .call (b+6) [v 0,v 5] 18 ;;
  .set 18 (v 18 *' (v 0 *' v 0)) ;;
  .call (b+10) [v 0,v 13,k 2 *' v 15,v 13 +' k 63 *' v 0] 19 ;;
  .call (b+7) [v 5] 20 ;;
  .call (b+11) [v 8,v 18,v 9,v 10,v 17,v 11,v 20,v 19] 21

def dscLib (b : ℕ) : Program :=
  [emodBody,walshGcdBody b,exactQuotientBody,walshLCMBody (b+1) (b+2),
    walshPackingLogBody,oracleLightDenseSweepDeltaBody (b+6),walshRuntimeBlockCountBody,
    blockBitsBody,powTableBody,dscPowerSetupBody (b+7) (b+8),dscCommonBody (b+9) (b+3),
    oracleLightPhysicalDescriptorFromScaleBody (b+12) (b+13),selectorPositivePowerBody,
    oracleLightPhysicalFinishDescriptorBody,dscEntryBody b]

theorem dsc_get {P : Program} {b : ℕ} (hP : ∀ i < (dscLib b).length, P[b+i]? = (dscLib b)[i]?)
    (i : ℕ) (hi : i < 15) : P[b+i]? = (dscLib b)[i]? := hP i (by simp [dscLib]; omega)


theorem dsc_div {n L dim lcm : ℕ} (hn : 0 < n) (hL1 : 1 ≤ L) (h2L : 2^L ≤ 2*n) (hdim : dim ≤ 11*L+1)
    (hlcm : lcm < 2^(60*L+1)) : 4^dim*lcm ≤ (2*n)^132 := by
  have h4 : (4 : ℕ)^(11*L+1) = 2^(22*L+2) := by
    rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul]; ring_nf
  calc 4^dim*lcm ≤ 4^(11*L+1)*2^(60*L+1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hdim) hlcm.le
    _ = 2^(82*L+3) := by rw [h4,← pow_add]; ring_nf
    _ ≤ 2^(L*85) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2^L)^85 := pow_mul _ _ _
    _ ≤ (2*n)^85 := Nat.pow_le_pow_left h2L _
    _ ≤ _ := Nat.pow_le_pow_right (by omega : 0 < 2*n) (by omega)

theorem dsc_cost_eq (t1 t3 t5 t7 t8 t9 : ℕ) :
    (List.map Expr.cost [v 5 *' v 6,k 4,k 1,v 13]).sum + 2 + t1 +
      ((M (v 13)).cost + 1 + ((List.map Expr.cost [v 15]).sum + 2 + t3 +
        ((v 15 +' v 16 : Expr).cost + 1 + ((List.map Expr.cost [v 0,v 5]).sum + 2 + t5 +
          ((v 18 *' (v 0 *' v 0) : Expr).cost + 1 +
            ((List.map Expr.cost [v 0,v 13,k 2 *' v 15,v 13 +' k 63 *' v 0]).sum + 2 + t7 +
              ((List.map Expr.cost [v 5]).sum + 2 + t8 +
                ((List.map Expr.cost [v 8,v 18,v 9,v 10,v 17,v 11,v 20,v 19]).sum + 2 + t9)))))))) =
      t1+t3+t5+t7+t8+t9+53 := by
  simp [Expr.cost]
  omega

theorem dsc_time_le {n s mid dim L t1 t3 t5 t7 t8 t9 : ℕ} (hL1 : 1 ≤ L) (hLn : L ≤ n)
    (hmidL : mid ≤ L) (hdim : dim ≤ 11*mid+1) (hsize : Nat.size s ≤ L)
    (hBlocks : walshNativeBlockCount n s ≤ n)
    (hOuter : walshNativeBlockCount (10107*mid) 1000 ≤ 11*mid+1)
    (ht1 : t1 ≤ walshPackingLogTime mid) (ht3 : t3 ≤ oracleLightDenseSweepDeltaTime mid)
    (ht5 : t5 ≤ walshRuntimeBlockCountTime (walshNativeBlockCount n s))
    (ht7 : t7 ≤ 122000*L^3) (ht8 : t8 ≤ blockBitsTime s)
    (ht9 : t9 ≤ selectorPositivePowerTime dim + 64) :
    t1+t3+t5+t7+t8+t9+53 ≤ 130000*(n^2*L^2+1) := by
  have hQ1 : L^3 ≤ n^2*L^2 := by
    calc L^3 = L*L^2 := by ring
      _ ≤ n*L^2 := Nat.mul_le_mul_right _ hLn
      _ ≤ n^2*L^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) n)
  have hQ2 : n ≤ n^2*L^2 := by
    have : 1 ≤ L^2 := Nat.one_le_pow _ _ hL1
    calc n ≤ n^2 := Nat.le_self_pow (by norm_num) n
      _ = n^2*1 := by ring
      _ ≤ n^2*L^2 := Nat.mul_le_mul_left _ this
  have hQ3 : L ≤ n^2*L^2 := hLn.trans hQ2
  unfold walshPackingLogTime at ht1
  unfold oracleLightDenseSweepDeltaTime walshRuntimeBlockCountTime at ht3
  unfold walshRuntimeBlockCountTime at ht5
  unfold blockBitsTime at ht8
  unfold selectorPositivePowerTime at ht9
  generalize L^3 = A at *
  generalize n^2*L^2 = Q at *
  omega


section
variable {lim : Limits} {P : Program} {b : ℕ}
  (hP : ∀ i < (dscLib b).length, P[b+i]? = (dscLib b)[i]?)
include hP

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem dsc_entry_ends
    {d n s p fr desc lo hi powers stop free : ℕ} {U ab bc ac : ℤ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) (hp : 0 < p) (hpn : p ≤ n)
    (hDepth : d+6 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2*n : ℤ)^132 ≤ lim.word)
    (hDesc : desc+8 ≤ stop) (hCells : stop+130*(n+1) ≤ lim.space)
    (hLoHi : lo ≤ hi) (hHi : hi ≤ stop) (hPow : powers ≤ stop) :
    let mid := Nat.clog 4 (s*p)
    let dim := mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid)
    let len := walshNativeBlockCount n s*(n*n)
    let lcm := Nat.lcmUpto (2*mid)
    ∃ out t final, t ≤ 130000*(n^2*(Nat.log 2 n+1)^2+1) ∧
      OracleNativeInitializedExec lim P d (dscEntryBody b)
        ⟨frame [(n : ℤ),U,ab,bc,ac,s,p,fr,desc,lo,hi,powers,free,stop],mem⟩ out t ready final ∧
      Seg out.mem desc [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,Nat.size s,lcm] ∧
      ∀ i < stop, Outside desc 8 i → out.mem i = mem i := by
  intro mid dim len lcm
  have hLog : P[b+4]? = some walshPackingLogBody := by simpa [dscLib] using dsc_get hP 4 (by omega)
  have hDelta : P[b+5]? = some (oracleLightDenseSweepDeltaBody (b+6)) := by
    simpa [dscLib] using dsc_get hP 5 (by omega)
  have hCount : P[b+6]? = some walshRuntimeBlockCountBody := by
    simpa [dscLib] using dsc_get hP 6 (by omega)
  have hBits : P[b+7]? = some blockBitsBody := by simpa [dscLib] using dsc_get hP 7 (by omega)
  have hPowT : P[b+8]? = some powTableBody := by simpa [dscLib] using dsc_get hP 8 (by omega)
  have hSetup : P[b+9]? = some (dscPowerSetupBody (b+7) (b+8)) := by
    simpa [dscLib] using dsc_get hP 9 (by omega)
  have hCommon : P[b+10]? = some (dscCommonBody (b+9) (b+3)) := by
    simpa [dscLib] using dsc_get hP 10 (by omega)
  have hScale : P[b+11]? = some (oracleLightPhysicalDescriptorFromScaleBody (b+12) (b+13)) := by
    simpa [dscLib] using dsc_get hP 11 (by omega)
  have hPower : P[b+12]? = some selectorPositivePowerBody := by
    simpa [dscLib] using dsc_get hP 12 (by omega)
  have hWrite : P[b+13]? = some oracleLightPhysicalFinishDescriptorBody := by
    simpa [dscLib] using dsc_get hP 13 (by omega)
  have hLCM : P[b+3]? = some (walshLCMBody (b+1) (b+2)) := by
    simpa [dscLib] using dsc_get hP 3 (by omega)
  have hGcd : P[b+1]? = some (walshGcdBody b) := by simpa [dscLib] using dsc_get hP 1 (by omega)
  have hMod : P[b+0]? = some emodBody := by simpa [dscLib] using dsc_get hP 0 (by omega)
  have hQuot : P[b+2]? = some exactQuotientBody := by simpa [dscLib] using dsc_get hP 2 (by omega)
  -- numeric facts
  set L := Nat.log 2 n+1 with hLdef
  have hL1 : 1 ≤ L := by omega
  have hn0 : n ≠ 0 := by omega
  have hLn : L ≤ n := by
    have := Nat.log_lt_of_lt_pow hn0 (Nat.lt_two_pow_self (n := n))
    omega
  have h2L : 2^L ≤ 2*n := by
    rw [hLdef,pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 hn0)
  have hnL : n < 2^L := Nat.lt_pow_succ_log_self (by decide) n
  have hmidL : mid ≤ L := by
    refine (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).2 ?_
    have h1 : s*p ≤ n*n := Nat.mul_le_mul hsn hpn
    have h2 : n*n < 2^L*2^L := Nat.mul_lt_mul'' hnL hnL
    calc s*p ≤ n*n := h1
      _ ≤ 2^L*2^L := h2.le
      _ = 4^L := by rw [← mul_pow]; norm_num
  have hCeil1 : (mid : ℝ) ≤ (10107/1000 : ℝ)*(mid : ℝ) := by
    have : (0 : ℝ) ≤ mid := Nat.cast_nonneg _
    linarith only [this]
  have hC2 : mid ≤ ⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊ :=
    Nat.cast_le.mp (hCeil1.trans (Nat.le_ceil _))
  have hC1 : ⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊ ≤ 11*mid+1 := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    have : (0 : ℝ) ≤ mid := Nat.cast_nonneg _
    linarith only [this]
  have hdim : dim = ⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊ := by
    show mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid) = _
    omega
  have hdim1 : dim ≤ 11*mid+1 := by omega
  have hW : (((2*n)^132 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hWord
  have hWn (m : ℕ) (hm : m ≤ (2*n)^132) : (m : ℤ) ≤ lim.word := (Nat.cast_le.mpr hm).trans hW
  have hpow2 (k : ℕ) (hk : k ≤ 132) : (2*n)^k ≤ (2*n)^132 :=
    Nat.pow_le_pow_right (by omega) hk
  have hsp : s*p ≤ (2*n)^132 := by
    calc s*p ≤ n*n := Nat.mul_le_mul hsn hpn
      _ ≤ (2*n)^2 := by have : (2*n)^2 = 4*(n*n) := (by ring); omega
      _ ≤ _ := hpow2 2 (by omega)
  have h4mid : 4^mid ≤ (2*n)^132 := by
    calc 4^mid ≤ 4^L := Nat.pow_le_pow_right (by decide) hmidL
      _ = (2^L)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left h2L 2
      _ ≤ _ := hpow2 2 (by omega)
  have hbig : 2^14*n ≤ (2*n)^132 := by
    calc 2^14*n ≤ (2*n)^15 := by
          rw [mul_pow]
          have : n ≤ n^15 := by simpa using Nat.pow_le_pow_right hn (show 1 ≤ 15 by omega)
          calc 2^14*n ≤ 2^15*n^15 := Nat.mul_le_mul (by norm_num) this
            _ = _ := by ring
      _ ≤ _ := hpow2 15 (by omega)
  have hc (c m : ℕ) (hc : c ≤ 2^14) (hm : m ≤ n) : (c*m : ℕ) ≤ (2*n)^132 :=
    (Nat.mul_le_mul hc hm).trans hbig
  have hSw (m : ℕ) (hm : m ≤ lim.space) : (m : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hm).trans hSpace
  have h4w : (4 : ℤ) ≤ lim.word := hWn 4 (by have := hc 4 1 (by norm_num) hn; simpa using this)
  -- step 1: the packing log
  have hDst : stop+3 ≤ lim.space := by omega
  have hValue : (s : ℤ)*p ≤ lim.word := by exact_mod_cast hWn _ hsp
  have hPow4 : ((4^mid : ℕ) : ℤ) ≤ lim.word := hWn _ h4mid
  obtain ⟨body1,hCode1,logged,t1,hExec1,ht1,_,hMem1,_,_,hFrame1⟩ :=
    walshPackingLog_meets (d := d+1) (μ := mem) (target := s*p) (radix := 4) (secondary := 1)
      hLog (by decide) le_rfl (by decide) (by exact_mod_cast hValue) h4w hPow4 hDst hSpace
  change t1 ≤ walshPackingLogTime mid at ht1
  rw [hLog,Option.some.injEq] at hCode1
  cases hCode1
  obtain ⟨live1,hTrack1⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec1 (by simp) (by decide) ready
  have hLive1 : (stop : ℤ) ∈ live1 := by
    simpa [frame] using oraclePackingLog_written hTrack1 0 (by decide)
  let A : List ℤ := [(n : ℤ),U,ab,bc,ac,s,p,fr,desc,lo,hi,powers,free,stop]
  let σ0 : State := ⟨frame A,mem⟩
  let σ1 : State := ⟨Function.update σ0.loc 14 (logged.loc 0),logged.mem⟩
  have hArgs1 : ([v 5 *' v 6,k 4,k 1,v 13] : List Expr).map (·.val σ0) =
      [((s*p : ℕ) : ℤ),4,1,stop] := by simp [σ0,A,frame,Expr.val,Op.eval,Nat.cast_mul]
  have hCall1 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ0)
    (args := [v 5 *' v 6,k 4,k 1,v 13]) (x := 14) (r := ready)
    (by simp [σ0,A,frame,Expr.Safe,Expr.val,Op.eval]; omega)
    (by simp [OracleNativeExpressionReads]) hLog (by omega) (by rw [hArgs1]; exact hTrack1)
  -- step 2: load mid
  have hLoad : (M (v 13)).val σ1 = (mid : ℤ) := by
    simpa [σ1,σ0,A,frame,Expr.val] using hMem1
  have hLoadSafe : (M (v 13)).Safe lim σ1 := by
    simp [σ1,σ0,A,frame,Expr.Safe,Expr.val,Limits.Addr]
    omega
  have hSet2 := OracleNativeInitializedExec.set (P := P) (d := d) (x := 15) (r := live1)
    hLoadSafe (by simpa [σ1,σ0,A,frame,OracleNativeExpressionReads,Expr.val] using hLive1)
  rw [hLoad] at hSet2
  let σ2 : State := ⟨Function.update σ1.loc 15 (mid : ℤ),σ1.mem⟩
  -- step 3: outer dimension
  have hM10107 : ((10107*mid : ℕ) : ℤ) ≤ lim.word := hWn _ (by
    have := hc 10107 mid (by norm_num) (hmidL.trans hLn); exact this)
  have h10107 : (10107 : ℤ) ≤ lim.word := by
    have := hc 10107 1 (by norm_num) hn; simpa using hWn _ this
  obtain ⟨body3,hCode3,delta,t3,hExec3,ht3,hDeltaRet,hMem3⟩ :=
    oracleLightDenseSweepDelta_meets (d := d+1) (μ := logged.mem) hDelta hCount (by omega)
      hM10107 h10107
  rw [hDelta,Option.some.injEq] at hCode3
  cases hCode3
  obtain ⟨live3,hTrack3⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun q => decide (q = b+6)) hExec3 (by
      intro q body hAllowed hAt
      have hq : q = b+6 := of_decide_eq_true hAllowed
      subst hq
      rw [hCount,Option.some.injEq] at hAt
      subst hAt
      simp [walshRuntimeBlockCountBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr,
        oracleNativeRegisterCond])
    (by simp [oracleLightDenseSweepDeltaBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr]) live1
  have hArgs3 : ([v 15] : List Expr).map (·.val σ2) = [(mid : ℤ)] := by
    show [σ2.loc 15] = [(mid : ℤ)]
    simp [σ2]
  have hCall3 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ2)
    (args := [v 15]) (x := 16) (r := live1) (by simp [Expr.Safe])
    (by simp [OracleNativeExpressionReads]) hDelta (by omega)
    (by rw [hArgs3]; exact hTrack3)
  have hk0 : delta.loc 0 = ((⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid : ℕ) : ℤ) := hDeltaRet
  rw [hk0,hMem3] at hCall3
  let σ3 : State := ⟨Function.update σ2.loc 16 (((⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid : ℕ) : ℤ)),logged.mem⟩
  -- step 4: dim
  have hDimWord : (dim : ℤ) ≤ lim.word :=
    hWn _ (le_trans (by omega : dim ≤ 12*L) (hc 12 L (by norm_num) hLn))
  have hRunWord : (2*(dim : ℤ)+1) ≤ lim.word := by
    have := hWn _ (le_trans (by omega : 2*dim+1 ≤ 25*L) (hc 25 L (by norm_num) hLn))
    push_cast at this; exact this
  have hSafe4 : (v 15 +' v 16 : Expr).Safe lim σ3 := by
    have hmid0 : (0 : ℤ) ≤ mid := by positivity
    simp [σ3,σ2,Expr.Safe,Expr.val,Op.eval,abs_le]
    omega
  have hSet4 := OracleNativeInitializedExec.set (P := P) (d := d) (x := 17) (r := live3)
    hSafe4 (by simp [OracleNativeExpressionReads])
  have hv4 : (v 15 +' v 16 : Expr).val σ3 = (dim : ℤ) := by
    simp [σ3,σ2,Expr.val,Op.eval]
    omega
  rw [hv4] at hSet4
  let σ4 : State := ⟨Function.update σ3.loc 17 (dim : ℤ),logged.mem⟩
  -- step 5: block count
  have hNWord : (n : ℤ) ≤ lim.word := hWn _ (by
    have := hc 1 n (by norm_num) le_rfl; simpa using this)
  have hSWord : (s : ℤ) ≤ lim.word := hWn _ (by
    have := hc 1 s (by norm_num) hsn; simpa using this)
  obtain ⟨body5,hCode5,counted,t5,hExec5,ht5,hRet5,hMem5⟩ :=
    walshRuntimeBlockCount_meets (d := d+1) (μ := logged.mem) hCount hs hNWord hSWord
  change t5 ≤ walshRuntimeBlockCountTime (walshNativeBlockCount n s) at ht5
  rw [hCount,Option.some.injEq] at hCode5
  cases hCode5
  obtain ⟨live5,hTrack5⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec5 (by simp) (by decide) live3
  have hArgs5 : ([v 0,v 5] : List Expr).map (·.val σ4) = [(n : ℤ),(s : ℤ)] := by
    simp [σ4,σ3,σ2,σ1,σ0,A,Expr.val,frame]
  have hCall5 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ4)
    (args := [v 0,v 5]) (x := 18) (r := live3) (by simp [Expr.Safe])
    (by simp [OracleNativeExpressionReads]) hCount (by omega)
    (by rw [hArgs5]; exact hTrack5)
  have hRet5' : counted.loc 0 = ((walshNativeBlockCount n s : ℕ) : ℤ) := hRet5
  rw [hRet5',hMem5] at hCall5
  let σ5 : State := ⟨Function.update σ4.loc 18 ((walshNativeBlockCount n s : ℕ) : ℤ),logged.mem⟩
  -- step 6: len
  have hBlocks : walshNativeBlockCount n s ≤ n := by
    apply (ceilDiv_le_iff_le_mul hs).2
    exact Nat.le_mul_of_pos_left n hs
  have hLenW : len ≤ (2*n)^132 := by
    calc len ≤ n*(n*n) := Nat.mul_le_mul_right _ hBlocks
      _ ≤ (2*n)^3 := by have : (2*n)^3 = 8*(n*(n*n)) := (by ring); omega
      _ ≤ _ := hpow2 3 (by omega)
  have hnnW : ((n*n : ℕ) : ℤ) ≤ lim.word := hWn _ (by
    calc n*n ≤ (2*n)^2 := by have : (2*n)^2 = 4*(n*n) := (by ring); omega
      _ ≤ _ := hpow2 2 (by omega))
  have hLenZ : ((len : ℕ) : ℤ) ≤ lim.word := hWn _ hLenW
  have hSafe6 : (v 18 *' (v 0 *' v 0) : Expr).Safe lim σ5 := by
    simp [σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.Safe,Expr.val,Op.eval,abs_le]
    push_cast at hnnW hLenZ
    exact ⟨hnnW,hLenZ⟩
  have hSet6 := OracleNativeInitializedExec.set (P := P) (d := d) (x := 18) (r := live5)
    hSafe6 (by simp [OracleNativeExpressionReads])
  have hv6 : (v 18 *' (v 0 *' v 0) : Expr).val σ5 = (len : ℤ) := by
    simp [σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,Op.eval,len,Nat.cast_mul]
  rw [hv6] at hSet6
  let σ6 : State := ⟨Function.update σ5.loc 18 (len : ℤ),logged.mem⟩
  -- step 7: the common LCM
  have hH6 : 2*mid ≤ 6*(Nat.log 2 n+1) := by omega
  have hCount63 : oracleLightLCMPowerCount n ≤ 63*n := by
    rw [oracleLightLCMPowerCount_eq hn]; omega
  have hLogBound : Nat.log 2 (2^(60*(Nat.log 2 n+1))+1) ≤ 60*(Nat.log 2 n+1) := by
    have hk : 1 ≤ 60*(Nat.log 2 n+1) := by omega
    have : Nat.log 2 (2^(60*(Nat.log 2 n+1))+1) < 60*(Nat.log 2 n+1)+1 := by
      apply Nat.log_lt_of_lt_pow (by positivity)
      rw [pow_succ]
      have : 2^1 ≤ 2^(60*(Nat.log 2 n+1)) := Nat.pow_le_pow_right (by norm_num) hk
      omega
    omega
  obtain ⟨out7,t7,final7,ht7,hExec7,hRet7,hSeg7,hLive7,hFrame7⟩ :=
    dscCommonLCM_ends (P := P) (d := d+1) (n := n) (powers := stop) (H := 2*mid)
      (scratch := stop+63*n) (μ := logged.mem) (ready := live5) (pSetup := b+9) (pLCM := b+3)
      (pGcd := b+1) (pMod := b+0) (pQuot := b+2) (pBits := b+7) (pPow := b+8)
      hSetup hBits hPowT hLCM hGcd hMod hQuot hn hH6 (by omega) (by omega) (by omega) hSpace hWord
  have hArgs7 : ([v 0,v 13,k 2 *' v 15,v 13 +' k 63 *' v 0] : List Expr).map (·.val σ6) =
      [(n : ℤ),(stop : ℤ),((2*mid : ℕ) : ℤ),((stop+63*n : ℕ) : ℤ)] := by
    simp [σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,Op.eval]
  have hCall7 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ6)
    (args := [v 0,v 13,k 2 *' v 15,v 13 +' k 63 *' v 0]) (x := 19) (r := live5)
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · simp [Expr.Safe,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,abs_le]
      · simp [Expr.Safe,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,abs_le]
      · have h := hWn (2*mid) (le_trans (by omega : 2*mid ≤ 2*L) (by
          have := hc 2 L (by norm_num) hLn; exact this))
        simp [Expr.Safe,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,Op.eval,abs_le]
        push_cast at h
        omega
      · have h := hSw (stop+63*n) (by omega)
        simp [Expr.Safe,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,Op.eval,abs_le]
        push_cast at h
        omega)
    (by simp [OracleNativeExpressionReads]) hCommon (by omega)
    (by rw [hArgs7]; exact hExec7)
  have hRet7' : out7.loc 0 = (lcm : ℤ) := hRet7
  rw [hRet7'] at hCall7
  let σ7 : State := ⟨Function.update σ6.loc 19 (lcm : ℤ),out7.mem⟩
  -- step 8: size of s
  have hSizeN : Nat.size n ≤ L := Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
  have hSizeS : Nat.size s ≤ L := (Nat.size_le_size hsn).trans hSizeN
  have hMaxS : (2 : ℤ)^Nat.size s ≤ lim.word := by
    have h := hWn (2^Nat.size s) (le_trans (Nat.pow_le_pow_right (by norm_num) hSizeS)
      (h2L.trans (by simpa using hc 2 n (by norm_num) le_rfl)))
    exact_mod_cast h
  have hBitsS : (Nat.size s : ℤ) ≤ lim.word := by
    have h := hWn (Nat.size s) (le_trans hSizeS (by simpa using hc 1 L (by norm_num) hLn))
    exact_mod_cast h
  obtain ⟨body8,hCode8,bitsOut,t8,hExec8,ht8,hRet8,hMem8⟩ :=
    blockBits_meets (d := d+1) (μ := out7.mem) hBits hMaxS hBitsS
  change t8 ≤ blockBitsTime s at ht8
  rw [hBits,Option.some.injEq] at hCode8
  cases hCode8
  obtain ⟨live8,hTrack8⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec8 (by simp) (by decide) final7
  have hArgs8 : ([v 5] : List Expr).map (·.val σ7) = [(s : ℤ)] := by
    simp [σ7,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,Expr.val,frame]
  have hCall8 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ7)
    (args := [v 5]) (x := 20) (r := final7) (by simp [Expr.Safe])
    (by simp [OracleNativeExpressionReads]) hBits (by omega)
    (by rw [hArgs8]; exact hTrack8)
  have hRet8' : bitsOut.loc 0 = (Nat.size s : ℤ) := hRet8
  rw [hRet8',hMem8] at hCall8
  let σ8 : State := ⟨Function.update σ7.loc 20 (Nat.size s : ℤ),out7.mem⟩
  -- step 9: descriptor from the scale
  obtain ⟨_,_,hLcmBits,_,_⟩ := walshLCM_parameters_fit (n := n) (H := 2*mid) (word := lim.word) hn hH6 hWord
  have hLcmPos : 0 < lcm := Nat.lcmUpto_pos _
  have hLcmBits' : lcm < 2^(60*L+1) := hLcmBits
  have hdimL : dim ≤ 11*L+1 := by omega
  have hDivN : 4^dim*lcm ≤ (2*n)^132 := dsc_div hn hL1 h2L hdimL hLcmBits'
  have hDivZ : ((4^dim*lcm : ℕ) : ℤ) ≤ lim.word := hWn _ hDivN
  have h4pos : 0 < 4^dim := Nat.pow_pos (by norm_num)
  have hLcmLe : lcm ≤ 4^dim*lcm := Nat.le_mul_of_pos_left lcm h4pos
  have hLcmZ : (lcm : ℤ) ≤ lim.word := hWn _ (hLcmLe.trans hDivN)
  have hRunZ : (2*(dim:ℤ)+1) ≤ lim.word := hRunWord
  have hLenZ' : (len : ℤ) ≤ lim.word := hLenZ
  have hlcmpos' : (1:ℤ) ≤ lcm := Int.ofNat_le.mpr hLcmPos
  have hdim0 : (0:ℤ) ≤ dim := Int.natCast_nonneg _
  clear_value dim lcm len mid
  have hFields : ∀ w ∈ ([len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,Nat.size s,lcm] : List ℤ),
      |w| ≤ lim.word := by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    have h0 := hSw lo (by omega)
    have h1 := hSw hi (by omega)
    have h2 := hSw powers (by omega)
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hLenZ'
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact h0
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact h1
    · rw [abs_of_nonneg (by omega)]; exact hRunZ
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hDivZ
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact h2
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hBitsS
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hLcmZ
  have hDescW := hSw desc (by omega)
  have hFit9 : desc+8 ≤ lim.space := by omega
  obtain ⟨out9,t9,final9,ht9,hExec9,hRet9,hSeg9,hSame9,hLive9⟩ :=
    oracleLightPhysicalDescriptorFromScale_initialized (P := P) (d := d+1) (desc := desc)
      (len := len) (lo := lo) (hi := hi) (dim := dim) (powers := powers) (bits := Nat.size s)
      (lcm := lcm) (pPower := b+12) (pWrite := b+13) (mem := out7.mem) (ready := live8)
      hPower hWrite (by omega) hSpace hFit9 h4w hLcmPos hDivZ hFields
  have hArgs9 : ([v 8,v 18,v 9,v 10,v 17,v 11,v 20,v 19] : List Expr).map (·.val σ8) =
      [(desc : ℤ),(len : ℤ),(lo : ℤ),(hi : ℤ),(dim : ℤ),(powers : ℤ),(Nat.size s : ℤ),(lcm : ℤ)] := by
    simp [σ8,σ7,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val]
  have hCall9 := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := σ8)
    (args := [v 8,v 18,v 9,v 10,v 17,v 11,v 20,v 19]) (x := 21) (r := live8)
    (by
      intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      have h0 := hSw lo (by omega)
      have h1 := hSw hi (by omega)
      have h2 := hSw powers (by omega)
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [Expr.Safe,σ8,σ7,σ6,σ5,σ4,σ3,σ2,σ1,σ0,A,frame,Expr.val,abs_le] <;> omega)
    (by simp [OracleNativeExpressionReads]) hScale (by omega)
    (by rw [hArgs9]; exact hExec9)
  refine ⟨⟨Function.update σ8.loc 21 (out9.loc 0),out9.mem⟩,_,final9,?_,
    .seq hCall1 (.seq hSet2 (.seq hCall3 (.seq hSet4 (.seq hCall5 (.seq hSet6
      (.seq hCall7 (.seq hCall8 hCall9))))))),hSeg9,?_⟩
  · have hOuter : walshNativeBlockCount (10107*mid) 1000 ≤ 11*mid+1 := by
      apply (ceilDiv_le_iff_le_mul (by decide : 0 < (1000 : ℕ))).2
      omega
    have hLog7 := oracleLightPhysicalCommonLCMTime_log_le hn hH6
    rw [dsc_cost_eq]
    exact dsc_time_le hL1 hLn hmidL hdim1 hSizeS hBlocks hOuter ht1 ht3 ht5 (ht7.trans hLog7) ht8 ht9
  · intro i hi hOut
    show out9.mem i = mem i
    have e1 := hSame9 i hOut
    have e2 := hFrame7 i (by omega) (Or.inl hi)
    have e3 := hFrame1 i (Or.inl hi)
    omega

end

/-! ## The descriptor stage -/

def dscNeed (pars : List ℕ) : Need := ⟨0,130*(parN pars+1),10⟩

theorem dscNeed_poly : PolyNeedN dscNeed := by
  refine ⟨8,1,fun pars => ?_⟩
  have hN : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  have hpos : 0 < (pars.map (·+1)).prod := List.prod_pos (by simp)
  have h : polyBound 8 1 pars = 256*(pars.map (·+1)).prod := by simp [polyBound]
  refine ⟨?_,?_,?_⟩ <;> rw [h] <;> simp only [dscNeed] <;> omega

set_option maxHeartbeats 4000000 in
theorem frontier_descStage_done : stub_pi% @APSPResearch.Frontier.frontier_descStage.stmt := by
  refine ⟨⟨dscLib,14,130000,dscNeed,dscNeed_poly,?_⟩⟩
  intro base P hInst lim d x _ hp hn source mem live fr stop hIF hStop hOk
  have hBody : P[base+14]? = some (dscEntryBody base) := by
    simpa [dscLib] using dsc_get hInst 14 (by omega)
  refine ⟨_,hBody,?_⟩
  have hs1 : 1 ≤ x.s := hIF.pre.2.1
  have hsn : x.s ≤ x.n := hIF.pre.2.2.1
  have hpn : x.p ≤ x.n := hIF.guard.1.1.1
  have hDepth : d+6 < lim.depth := by
    have h := hOk.depth
    simp only [dscNeed] at h
    omega
  have hCells : stop+130*(x.n+1) ≤ lim.space := by
    have h := hOk.cells
    simpa [dscNeed,parN,foldedScratchOracleTask,oracleTask] using h
  have hDesc : descBase x hp fr+8 ≤ stop := hStop
  have hLoHi : loBase x fr ≤ hiBase x hp fr := by simp only [hiBase]; omega
  have hHi : hiBase x hp fr ≤ stop := by
    simp only [freeBase,descBase,powersBase,hiBase] at hStop ⊢
    omega
  have hPow : powersBase x hp fr ≤ stop := by
    simp only [freeBase,descBase,powersBase,hiBase] at hStop ⊢
    omega
  obtain ⟨out,t,final,ht,hexec,hseg,hframe⟩ :=
    dsc_entry_ends hInst (d := d) (n := x.n) (s := x.s) (p := x.p) (fr := fr)
      (desc := descBase x hp fr) (lo := loBase x fr) (hi := hiBase x hp fr)
      (powers := powersBase x hp fr) (stop := stop) (free := freeBase x hp fr)
      (U := x.U) (ab := x.ab) (bc := x.bc) (ac := x.ac) (mem := mem) (ready := live)
      hn (by omega) hsn hp hpn hDepth hOk.space hIF.word hDesc hCells hLoHi hHi hPow
  have hF : slabArgVals x hp fr ++ [(stop : ℤ)] =
      [(x.n : ℤ),x.U,x.ab,x.bc,x.ac,x.s,x.p,fr,descBase x hp fr,loBase x fr,hiBase x hp fr,
        powersBase x hp fr,freeBase x hp fr,stop] := rfl
  refine ⟨out,t,final,ht,?_,?_,hframe⟩
  · rw [hF]; exact hexec
  · have hE : oracleLightPhysicalFinishFields x hp (loBase x fr) (hiBase x hp fr) (powersBase x hp fr) =
        [((walshNativeBlockCount x.n x.s*(x.n*x.n) : ℕ) : ℤ),(loBase x fr : ℤ),(hiBase x hp fr : ℤ),
          2*((Nat.clog 4 (x.s*x.p)+(⌈(10107/1000 : ℝ)*(Nat.clog 4 (x.s*x.p) : ℝ)⌉₊-Nat.clog 4 (x.s*x.p)) : ℕ) : ℤ)+1,
          ((4^(Nat.clog 4 (x.s*x.p)+(⌈(10107/1000 : ℝ)*(Nat.clog 4 (x.s*x.p) : ℝ)⌉₊-Nat.clog 4 (x.s*x.p)))*
            Nat.lcmUpto (2*Nat.clog 4 (x.s*x.p)) : ℕ) : ℤ),(powersBase x hp fr : ℤ),
          (Nat.size x.s : ℤ),(Nat.lcmUpto (2*Nat.clog 4 (x.s*x.p)) : ℤ)] := by
      unfold oracleLightPhysicalFinishFields
      dsimp only
      rw [Nat.mul_comm (Nat.lcmUpto _)]
      rfl
    rw [hE]
    exact hseg
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L1: the low slab stage from the coefficient bank

The low stage calls the bank builder (which leaves the readout header pointer in its
return register), overwrites slot 12 of the slab ABI with that header pointer and calls
a one-statement wrapper running `oracleLightLowWorkspaceReadoutBody` at the 13-word ABI
`original ++ [desc,lo,hi,powers,hdr]`. The readout procedures are linked behind it.

The word-size side conditions are the L3 obligation.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- The L3 word conditions with the `0 < x.s` hypothesis (`frontier_lowReadoutWords_fixed`). -/
def LowReadoutWordsFixed : Prop :=
  ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (_hs : 0 < x.s)
    (source : ℕ → ℤ) (plan : Plan x hp) (lim : Limits)
    (_hGuard : ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (_hsn : x.s ≤ x.n) (_hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (_hL : plan.shiftsL.length ≤ 2^mid x hp) (_hR : plan.shiftsR.length ≤ 2^mid x hp),
    let M := mid x hp
    let k := outer x hp
    let endpoints := slabWidth x hp
    let shiftsL := plan.shiftsL.length
    let shiftsR := plan.shiftsR.length
    let fs := oracleLightPhysicalLowEndpointFactors x hp hn source plan true
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let chunk := copies*(2*width)
    let B : ℤ := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    let W := (2 : ℤ)^sites
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (fs e i j) width
    0 < M ∧ (100 : ℤ) ≤ lim.word ∧ B ≤ lim.word ∧ ((2^sites : ℕ) : ℤ) ≤ lim.word ∧
      (translations : ℤ) ≤ lim.word ∧ (chunk : ℤ) ≤ lim.word ∧ 2*(width : ℤ) ≤ lim.word ∧
      (∀ e : Fin endpoints, |value e| ≤ lim.word) ∧
      (width : ℤ)*B^2 ≤ lim.word ∧ (width : ℤ)^2*W*B^2 ≤ lim.word ∧
      (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word

/-- The checked ragged restore and low readout procedures, installed at `c`
(entry `c` is the `pLow` of `oracleLightLowWorkspaceReadout_ends`). -/
def lowReadoutLib (c : ℕ) : Program :=
  [oracleLightRaggedToLowReadoutBody (c+1) (c+2),
    selectorLowRaggedRestoreZeroBody (c+3) (c+4),
    oracleLightFullFoldLowReadoutBody (c+7) (c+8),
    fillBody,
    selectorLowRaggedRestoreBody (c+5),
    selectorLowRaggedRestorePairBody (c+6),
    selectorLowRaggedRestoreStripBody,
    oracleLightSelectorLowReadoutTablesBody (c+9) (c+10),
    oracleLightFullFoldScalarReadoutPrepareBody (c+12) (c+14),
    selectorLowChannelCardinalityBody (c+11) (c+3),
    selectorLowResidualWeightsBody (c+11),
    Light.Sec2.binomBody,
    selectorLowEndpointRecordsBody (c+13),
    selectorLowEndpointRecordBody,
    selectorLowGlobalReadoutBody (c+15),
    selectorLowEndpointLoadBody (c+16),
    selectorLowFullFoldScalarEndpointBody (c+17),
    selectorLowMatchedScalarBatchBody (c+18),
    selectorLowMatchedScalarCopyBody (c+19),
    selectorLowAntiDiagonalDotBody]

/-- Low stage body: bank call (header pointer into slot 12), then the readout wrapper. -/
def lowStageBody (pBank pRead : ℕ) : Stmt :=
  .call pBank (slabArgs ++ [v 13]) 12 ;;
  .call pRead slabArgs 0

/-- Fixed head of the low library: body, readout wrapper, readout procedures. -/
def lowHead (bankEntry b : ℕ) : Program :=
  [lowStageBody (b+22+bankEntry) (b+1), oracleLightLowWorkspaceReadoutBody (b+2)] ++
    lowReadoutLib (b+2)

theorem lowHead_length (bankEntry b : ℕ) : (lowHead bankEntry b).length = 22 := rfl

variable {ps : PlanStage}

def lowLib (bank : LowBank ps) (b : ℕ) : Program :=
  lowHead bank.entry b ++ bank.lib (b+22)

def lowNeed (bank : LowBank ps) (pars : List ℕ) : Need :=
  ⟨(bank.need pars).word,(bank.need pars).cells,(bank.need pars).depth+10⟩

theorem lowNeed_poly (bank : LowBank ps) : PolyNeedN (lowNeed bank) := by
  obtain ⟨s,k,h⟩ := bank.need_poly
  refine ⟨s+4,k,fun pars => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h pars
  have hProd : 1 ≤ (List.map (fun x => x+1) pars).prod := by
    apply Nat.one_le_iff_ne_zero.mpr
    simp [List.prod_eq_zero_iff]
  have hOne : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity)
      (by have := Nat.one_le_pow k _ hProd; omega))
  have hEq : polyBound (s+4) k pars = 16*polyBound s k pars := by
    unfold polyBound
    rw [pow_add]
    ring
  simp only [lowNeed]
  rw [hEq]
  omega


theorem vars_safe {lim : Limits} {σ : State} {n : ℕ} :
    ∀ e ∈ (List.range n).map v, e.Safe lim σ := by
  intro e he
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp he
  simp [Expr.Safe]

theorem vars_reads {σ : State} {r : Set ℤ} {n : ℕ} :
    ∀ e ∈ (List.range n).map v, OracleNativeExpressionReads σ r e := by
  intro e he
  obtain ⟨i,-,rfl⟩ := List.mem_map.mp he
  exact oracleNativeRegisterExpr_reads rfl σ r

theorem slabArgs_succ : slabArgs ++ [v 13] = (List.range 14).map v := by
  simp [slabArgs, List.range_succ]

set_option maxHeartbeats 1000000 in
theorem lowStage_spec (hW : LowReadoutWordsFixed) (bank : LowBank ps)
    (base : ℕ) (P : Program) (hInst : Installed P base (lowLib bank base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ)
    (hIn : StageInput ps x hp lim source mem live fr plan stop)
    (hNeed : (lowNeed bank (foldedScratchOracleTask.pars x)).Ok lim stop d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ bank.totalTime (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        (∀ z < stop, Outside (loBase x fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        oracleLightDenseSpan live' (loBase x fr) (slabWidth x hp) ∧
        ∀ q r, out.mem (loBase x fr+q.val*runs x hp+r.val) = lowValue x hp hn source plan q r := by
  -- installed code
  have hHead : ∀ i < 22, P[base+i]? = (lowHead bank.entry base)[i]? := by
    intro i hi
    rw [hInst i (by simp [lowLib, lowHead_length]; omega), lowLib,
      List.getElem?_append_left (by rw [lowHead_length]; exact hi)]
  have hBankInst : Installed P (base+22) (bank.lib (base+22)) := by
    intro i hi
    have h := hInst (22+i) (by simp [lowLib, lowHead_length]; omega)
    rw [show base+(22+i) = base+22+i by omega] at h
    rw [h, lowLib, List.getElem?_append_right (by rw [lowHead_length]; omega), lowHead_length]
    congr 1
    omega
  have hR : ∀ i < 20, P[base+2+i]? = (lowReadoutLib (base+2))[i]? := by
    intro i hi
    rw [show base+2+i = base+(2+i) by omega, hHead (2+i) (by omega), lowHead,
      List.getElem?_append_right (by simp)]
    congr 1
    simp
  have hCode0 : P[base+0]? = some (lowStageBody (base+22+bank.entry) (base+1)) := by
    simpa [lowHead] using hHead 0 (by omega)
  have hWrap : P[base+1]? = some (oracleLightLowWorkspaceReadoutBody (base+2)) := by
    simpa [lowHead] using hHead 1 (by omega)
  -- input facts
  obtain ⟨hFacts,hStored,hGood,hFreeStop⟩ := hIn
  have hs : 0 < x.s := hFacts.pre.2.1
  have hsn : x.s ≤ x.n := hFacts.pre.2.2.1
  obtain ⟨hM,h100,hBW,hPow,hShift,hChunk,hTwice,hValue,hDot,hCopy,hBatch⟩ :=
    hW x hp hn hs source plan lim hFacts.guard hsn hFacts.word hGood.1 hGood.2.1
  -- bank call
  have hBankNeed : (bank.need (foldedScratchOracleTask.pars x)).Ok lim stop (d+1) :=
    ⟨hNeed.word,hNeed.cells,hNeed.space,by have := hNeed.depth; simp only [lowNeed] at this; omega⟩
  obtain ⟨bbody,hbCode,bout,tb,live₁,hdr,ragged,lengths,htb,hbExec,hbRet,hStopHdr,hReady,hbKeep⟩ :=
    bank.spec (base+22) P hBankInst lim (d+1) x hp hn source mem live fr plan stop
      ⟨hFacts,hStored,hGood,hFreeStop⟩ hBankNeed
  obtain ⟨hRagged,hLength,hArena,hRD,hLD,hHeader,hHeaderLive,hRaggedLive,hLengthsLive,hLengthWords,
    hRead⟩ := hReady
  have hLow : loBase x fr+slabWidth x hp ≤ hdr := by
    have : loBase x fr+slabWidth x hp ≤ freeBase x hp fr := by
      simp only [freeBase,descBase,powersBase]; omega
    omega
  have std : Std lim := ⟨hNeed.space,h100⟩
  obtain ⟨rout,tr,final,htr,hrExec,hrSpan,hrVal,hrFrame,-⟩ :=
    oracleLightLowWorkspaceReadout_ends (P := P) (d := d+1) (pLow := base+2+0)
      (M := mid x hp) (k := outer x hp) (endpoints := slabWidth x hp)
      (shiftsL := plan.shiftsL.length) (shiftsR := plan.shiftsR.length)
      (ragged := ragged) (lengths := lengths)
      (desc := descBase x hp fr) (lo := loBase x fr) (hi := hiBase x hp fr)
      (powers := powersBase x hp fr) (free := hdr) (μ := bout.mem) (ready := live₁)
      (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) rfl hM
      (by simpa [lowReadoutLib] using hR 0 (by omega))
      (oracleLightPhysicalLowEndpointFactors x hp hn source plan true)
      ((12 : ℤ)^(mid x hp+outer x hp)*((2 : ℤ)^(mid x hp+outer x hp)*2^(outer x hp))*2^(2*mid x hp))
      (by positivity) hBW
      (by simpa [lowReadoutLib] using hR 1 (by omega))
      (by simpa [lowReadoutLib] using hR 2 (by omega))
      (by simpa [lowReadoutLib] using hR 3 (by omega))
      (by simpa [lowReadoutLib] using hR 4 (by omega))
      (by simpa [lowReadoutLib] using hR 5 (by omega))
      (by simpa [lowReadoutLib] using hR 6 (by omega))
      (by simpa [lowReadoutLib] using hR 7 (by omega))
      (by simpa [lowReadoutLib] using hR 8 (by omega))
      (by simpa [lowReadoutLib] using hR 9 (by omega))
      (by simpa [lowReadoutLib] using hR 10 (by omega))
      (by simpa [lowReadoutLib] using hR 11 (by omega))
      (by simpa [lowReadoutLib] using hR 3 (by omega))
      (by simpa [lowReadoutLib] using hR 12 (by omega))
      (by simpa [lowReadoutLib] using hR 13 (by omega))
      (by simpa [lowReadoutLib] using hR 14 (by omega))
      (by simpa [lowReadoutLib] using hR 15 (by omega))
      (by simpa [lowReadoutLib] using hR 16 (by omega))
      (by simpa [lowReadoutLib] using hR 17 (by omega))
      (by simpa [lowReadoutLib] using hR 18 (by omega))
      (by simpa [lowReadoutLib] using hR 19 (by omega))
      std (by have := hNeed.depth; simp only [lowNeed] at this; omega) (by linarith)
      hRagged hLength hArena hLow hPow hShift hChunk hTwice hRD hLD hHeader hHeaderLive
      hRaggedLive hLengthsLive hLengthWords hRead
      (fun e c side i _ => oracleLightPhysicalLowEndpointFactors_coeff_abs_le x hp hn source plan true
        e _ _ side _ i)
      hValue hDot hCopy hBatch
  -- assemble
  let σ₀ : State := ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩
  have hArgs₀ : (slabArgs ++ [v 13]).map (·.val σ₀) = slabArgVals x hp fr ++ [(stop : ℤ)] := by
    simp [σ₀, slabArgs, List.range_succ, frame, slabArgVals, foldedScratchOracleTask, Expr.val]
  have hCall₁ : OracleNativeInitializedExec lim P d (.call (base+22+bank.entry) (slabArgs ++ [v 13]) 12)
      σ₀ ⟨Function.update σ₀.loc 12 (bout.loc 0),bout.mem⟩
      (((slabArgs ++ [v 13]).map Expr.cost).sum+2+tb) live live₁ := by
    refine .call (by rw [slabArgs_succ]; exact vars_safe) (by rw [slabArgs_succ]; exact vars_reads)
      hbCode (by have := hNeed.depth; simp only [lowNeed] at this; omega) ?_
    rw [hArgs₀]
    exact hbExec
  let σ₁ : State := ⟨Function.update σ₀.loc 12 (bout.loc 0),bout.mem⟩
  have hArgs₁ : slabArgs.map (·.val σ₁) = (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) ++
      [(descBase x hp fr : ℤ),loBase x fr,hiBase x hp fr,powersBase x hp fr,hdr] := by
    simp [σ₁, σ₀, hbRet, slabArgs, List.range_succ, frame, slabArgVals, foldedScratchOracleTask,
      Expr.val, Function.update]
  have hCall₂ : OracleNativeInitializedExec lim P d (.call (base+1) slabArgs 0)
      σ₁ ⟨Function.update σ₁.loc 0 (rout.loc 0),rout.mem⟩
      ((slabArgs.map Expr.cost).sum+2+tr) live₁ final := by
    refine .call vars_safe vars_reads hWrap
      (by have := hNeed.depth; simp only [lowNeed] at this; omega) ?_
    rw [hArgs₁]
    exact hrExec
  have hCost₀ : ((slabArgs ++ [v 13]).map Expr.cost).sum = 14 := by decide
  have hCost₁ : (slabArgs.map Expr.cost).sum = 13 := by decide
  have hCov := bank.covers_readout x hp plan hGood
  refine ⟨_,hCode0,_,_,final,?_,.seq hCall₁ hCall₂,?_,hrSpan,?_⟩
  · rw [hCost₀,hCost₁]
    simp only [lowReadoutTime] at hCov
    omega
  · intro z hz hOut
    exact (hrFrame z (by omega) hOut).trans (hbKeep z hz)
  · intro q r
    have h := hrVal (finProdFinEquiv (q,r))
    have hAddr : loBase x fr+(finProdFinEquiv (q,r)).val = loBase x fr+q.val*runs x hp+r.val := by
      change loBase x fr+(r.val+runs x hp*q.val) = _
      ac_rfl
    rw [hAddr] at h
    refine h.trans ?_
    simp only [lowValue,factors]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (lowRunNumerator · _) (oracleLightPhysicalLowEndpointFactors_at x hp hn source plan true q r i j)

/-- (L1) from the corrected word conditions (`frontier_lowReadoutWords_fixed`). -/
theorem frontier_lowStage_of_bank_fixed (hW : LowReadoutWordsFixed) (ps : PlanStage)
    (bank : LowBank ps) : Nonempty (LowStage ps) :=
  ⟨{ lib := lowLib bank
     entry := 0
     time := bank.totalTime
     need := lowNeed bank
     need_poly := lowNeed_poly bank
     Job := bank.Job
     charge := bank.charge
     spec := fun base P hInst lim d x _ hp hn source mem live fr plan stop hIn _ hNeed =>
       lowStage_spec hW bank base P hInst lim d x hp hn source mem live fr plan stop hIn hNeed }⟩

theorem lowReadoutWordsFixed_of_stub (hL3 : stub_pi% @frontier_lowReadoutWords.stmt) :
    LowReadoutWordsFixed :=
  fun x _ hp hn hs source plan lim hG hsn hWord hL hR => hL3 x hp hn hs source plan lim hG hsn hWord hL hR


end Frontier
end APSPResearch


end

section


/-!
# Frontier assembly

| group | declaration (namespace `APSPResearch.Frontier`) |
|---|---|
| P cover writer | frontierPC_locTable, frontierPC_locLeft, frontierPC_locAct, frontierPC_locRight |
| P cover writer | frontierPC_catalog, frontierPC_tables, frontierPC_greedy |
| H2 C5 builder (C5B) | frontierH2C5B_prepare, frontierH2C5B_widthEnv, frontierH2C5B_finish |
| H2 C2L dispatch loads | frontierH2_C2L_relay, _gather, _eval, _pointwise, _batchRead, _scatter, _transform, _core, _kernel, _dispatch |
| L2 bank | frontierL2B_prep |
-/

open Lean Elab Command

/-- Reusable. -/
elab "#sorry_closure " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let mut visited : NameSet := {}
  let mut parent : NameMap Name := {}
  let mut stack : List Name := [root]
  let mut direct : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.head!
    stack := stack.tail!
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      let used := ci.getUsedConstantsAsSet
      if used.contains ``sorryAx then direct := direct.push n
      for c in used do
        unless visited.contains c do
          parent := parent.insert c n
          stack := c :: stack
  let ds := direct.qsort (·.toString < ·.toString)
  let mut lines : Array String := #[]
  for d in ds do
    let mut chain : List String := []
    let mut cur := d
    for _ in [0:200] do
      if cur != d && (`APSPResearch.Frontier).isPrefixOf cur then chain := cur.toString :: chain
      match parent.find? cur with
      | some p => cur := p
      | none => break
    lines := lines.push s!"{d}\n    via: {" <- ".intercalate chain.reverse}"
  let lst := "\n".intercalate lines.toList
  logInfo m!"{ds.size} direct sorryAx users in closure of {root} ({visited.size} constants):\n{lst}"

syntax substPair := ident " := " ident
syntax "subst_stubs " ident " => " ident " using " "[" substPair,* "]" : command

partial def substGo (m : NameMap Name) (n : Name) :
    StateRefT (NameMap (Option Name)) CoreM (Option Name) := do
  if let some r := m.find? n then return some r
  if let some r := (← get).find? n then return r
  modify (·.insert n none)
  let env ← getEnv
  let some ci := env.find? n | return none
  let some v := (match ci with | .thmInfo t => some t.value | .defnInfo d => some d.value | _ => none) | return none
  let mut hit := false
  for c in v.getUsedConstants do
    if (← substGo m c).isSome then hit := true
  if !hit then return none
  let new := n.appendAfter "_asm"
  let mut tbl : NameMap Name := {}
  for c in v.getUsedConstants do
    if let some r ← substGo m c then tbl := tbl.insert c r
  let v' := v.replace fun e => match e with
    | .const c ls => (tbl.find? c).map (.const · ls)
    | _ => none
  match ci with
  | .thmInfo _ => addDecl (.thmDecl { name := new, levelParams := ci.levelParams, type := ci.type, value := v' })
  | .defnInfo d => addDecl (.defnDecl { d with name := new, value := v' })
  | _ => throwError "cannot substitute in {n}"
  modify (·.insert n (some new))
  return some new

elab_rules : command
  | `(subst_stubs $src => $dst using [$ps,*]) => do
    let mut m : NameMap Name := {}
    for p in ps.getElems do
      let a : Ident := ⟨p.raw[0]⟩
      let b : Ident := ⟨p.raw[2]⟩
      let a ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
      let b ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
      m := m.insert a b
    let s ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
    let some r ← liftCoreM ((substGo m s).run' {}) | throwError "{s} does not reach any stub"
    let d := dst.getId
    let ns ← getCurrNamespace
    let some ci := (← getEnv).find? r | throwError "internal"
    let val : Expr := .const r (ci.levelParams.map .param)
    let nm := ns ++ d
    liftCoreM <| addDecl (.thmDecl { name := nm, levelParams := ci.levelParams, type := ci.type, value := val })

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate

/-! ## Re-instantiated glue -/


noncomputable section

def asmToPrep {ps : PlanStage} (c : H2PrepCore ps) : H2Prep ps where
  lib := c.lib
  entry := c.entry
  time pars _ := h2Clock c.K c.N c.g pars
  wMax := h2WMax c.W
  steps pars _ := h2Clock c.K c.N c.g pars
  widthMax := h2WidthMax
  need := c.need
  need_poly := c.need_poly
  width_le x hp := (h2WidthMax_eq x hp).ge
  charge := frontierH2_C6_charge_done ps.pairC c.K c.W c.N c.g
  spec := c.spec



theorem asm_work (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage) :
    WalshHostWorkBound lo.Job (slabTime ps lo hi ds) (fun p => p ≠ 1) :=
  walshHostWorkBound_add_highProduct lo.charge
    ((((frontier_cheapCharge_done ps.C).add hi.charge).add (frontier_cheapCharge_done ds.C)).add
      (frontier_cheapCharge_done 200))



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_menu_decR`: the menu with robust domination
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section

/-- Entry index of the robust rule: grid point below `a`, above `k`, above `Z+2ε+κ`. -/
def menuEntryOfR (N J L : ℕ) (ε κ : ℝ) (r : ClassRate) : ℕ :=
  menuIdx N J (min (if 0 < r.Z then ⌊r.a*N⌋₊ else N) N)
    (min (if 0 < r.Z then ⌈r.k*N⌉₊ else N) J) (min ⌈(r.Z+2*ε+κ)*N⌉₊ L)

/-- **Robust domination.** The entry of `menuEntryOfR` dominates every rate within `κ` of `r`. -/
theorem menu_dominatesR (Cs : ℝ) (hCs : 0 ≤ Cs) {N : ℕ} (hN : 0 < N) (ε κ : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^12) (kmax amin : ℝ) (hkm0 : 0 ≤ kmax) (hκ0 : 0 < κ)
    (hεs : ε*(2*(menuBk+2)+3*kmax+20) ≤ 1/10^12)
    (hNε : 1/(N : ℝ) ≤ ε) (hκN : κ+1/(N : ℝ) ≤ ε) (hNa : 1/(N : ℝ) ≤ amin)
    (r : ClassRate) (S1 S2 S3 : ℝ) (hZ0 : 0 ≤ r.Z) (hS1 : 0 ≤ S1) (hS2 : 0 ≤ S2)
    (hZS3 : r.Z ≤ S3)
    (hT : r.table+S1 ≤ savedHighProductStartupBudget+ε)
    (hR : r.route+S2 ≤ savedHighSparseReadBudget+ε) (hK : S3 ≤ menuBk+ε)
    (hJ : 0 < r.Z → (r.a, r.k) ∈ Mix.ShapeDom ∧ r.k+1+Mix.mixPhi r.a r.k ≤ r.W ∧
      S1 = (r.W-r.k-1)*r.Z ∧ S2 = (r.W-r.k-r.a)*r.Z ∧ S3 = r.k*r.Z ∧ amin ≤ r.a ∧ r.k ≤ kmax) :
    ∃ h : menuEntryOfR N (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊ ε κ r <
        (menuMenu Cs hCs hN ε hε hε1 (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊).entries.length,
      ∀ q : ClassRate, |q.Z-r.Z| ≤ κ → |q.table-r.table| ≤ κ → |q.route-r.route| ≤ κ →
      Dominates ε menuCap (savedHighSparseReadBudget+4*ε)
        ((menuMenu Cs hCs hN ε hε hε1 (⌈kmax*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊).entries.get ⟨_, h⟩) q := by
  set J := ⌈kmax*N⌉₊+N with hJdef
  set L := ⌈(menuBk+2+1)*N⌉₊ with hLdef
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hBk := menu_budgets_nonneg.2.2
  have hN1 : 1/(N : ℝ) ≤ 1 := hNε.trans (hε1.trans (by norm_num))
  -- the key index
  obtain ⟨l0, hl0⟩ : ∃ l0, l0 = ⌈(r.Z+2*ε+κ)*N⌉₊ := ⟨_, rfl⟩
  have hx0 : 0 ≤ (r.Z+2*ε+κ)*N := by positivity
  have hl0a : (r.Z+2*ε+κ)*N ≤ l0 := hl0 ▸ Nat.le_ceil _
  have hl0b : (l0 : ℝ) < (r.Z+2*ε+κ)*N+1 := hl0 ▸ Nat.ceil_lt_add_one hx0
  have hκε : κ ≤ ε := by linarith [one_div_pos.2 hNr]
  have hZmax : r.Z ≤ menuBk+2 := by linarith
  have hlL : l0 ≤ L := by
    rw [hl0, hLdef]
    exact Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) hNr.le)
  have hZe1 : r.Z+2*ε+κ ≤ (l0 : ℝ)/N := by rw [le_div_iff₀ hNr]; linarith
  have hZe2 : (l0 : ℝ)/N ≤ r.Z+2*ε+(κ+1/N) := by
    have h1 : (1/(N:ℝ))*N = 1 := one_div_mul_cancel hNr.ne'
    rw [div_le_iff₀ hNr]; nlinarith
  -- the shape indices
  obtain ⟨i0, hi0⟩ : ∃ i0, i0 = (if 0 < r.Z then ⌊r.a*N⌋₊ else N) := ⟨_, rfl⟩
  obtain ⟨j0, hj0⟩ : ∃ j0, j0 = (if 0 < r.Z then ⌈r.k*N⌉₊ else N) := ⟨_, rfl⟩
  obtain ⟨hiN, hjJ, F4, F5, F6, F7⟩ : i0 ≤ N ∧ j0 ≤ J ∧
      r.Z*Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ) ≤ S1 ∧
      r.Z*(1-(menuA N i0 : ℚ)+Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ)) ≤ S2+r.Z*(κ+1/N) ∧
      r.Z*(menuB N j0 : ℚ) ≤ S3+r.Z*(κ+1/N) ∧ ((menuB N j0 : ℚ) : ℝ) ≤ kmax+1 := by
    by_cases hpos : 0 < r.Z
    · simp only [hpos, ↓reduceIte] at hi0 hj0
      obtain ⟨⟨ha0, ha1, hk1⟩, hC, eS1, eS2, eS3, ham, hkm⟩ := hJ hpos
      have ha0' : (0:ℝ) < r.a := ha0
      have ha1' : r.a ≤ 1 := ha1
      have hk1' : (1:ℝ) ≤ r.k := hk1
      have haN0 : 0 ≤ r.a*N := by positivity
      have hkN0 : 0 ≤ r.k*N := by positivity
      have hf1 : (i0 : ℝ) ≤ r.a*N := hi0 ▸ Nat.floor_le haN0
      have hf2 : r.a*N < i0+1 := hi0 ▸ Nat.lt_floor_add_one _
      have hc1 : r.k*N ≤ j0 := hj0 ▸ Nat.le_ceil _
      have hc2 : (j0 : ℝ) < r.k*N+1 := hj0 ▸ Nat.ceil_lt_add_one hkN0
      have haN1 : 1 ≤ r.a*N := by
        have := hNa.trans ham
        rwa [div_le_iff₀ hNr] at this
      have hi1 : 1 ≤ i0 := by
        rw [hi0]; exact Nat.le_floor (by exact_mod_cast haN1)
      have hiN : i0 ≤ N := by
        have : (i0 : ℝ) ≤ N := hf1.trans (by nlinarith)
        exact_mod_cast this
      have hjN : N ≤ j0 := by
        have : (N : ℝ) ≤ j0 := (by nlinarith : (N : ℝ) ≤ r.k*N).trans hc1
        exact_mod_cast this
      have hjJ : j0 ≤ J := by
        have := Nat.ceil_mono (mul_le_mul_of_nonneg_right hkm hNr.le : r.k*N ≤ kmax*N)
        rw [hJdef, hj0]; omega
      have eA : ((menuA N i0 : ℚ) : ℝ) = (i0 : ℝ)/N := by
        unfold menuA; rw [show max 1 (min i0 N) = i0 by omega]; push_cast; rfl
      have eB : ((menuB N j0 : ℚ) : ℝ) = (j0 : ℝ)/N := by
        unfold menuB; rw [show max N j0 = j0 by omega]; push_cast; rfl
      have hae1 : (i0 : ℝ)/N ≤ r.a := by rw [div_le_iff₀ hNr]; linarith
      have hae2 : r.a ≤ (i0 : ℝ)/N+1/N := by
        rw [← add_div, le_div_iff₀ hNr]; linarith
      have hbe1 : r.k ≤ (j0 : ℝ)/N := by rw [le_div_iff₀ hNr]; linarith
      have hbe2 : (j0 : ℝ)/N ≤ r.k+1/N := by
        rw [div_le_iff₀ hNr, add_mul, one_div_mul_cancel hNr.ne']; linarith
      have hae0 : 0 < (i0 : ℝ)/N := by
        have : (1:ℝ) ≤ i0 := by exact_mod_cast hi1
        positivity
      have hφ : Mix.mixPhi ((i0 : ℝ)/N) ((j0 : ℝ)/N) ≤ Mix.mixPhi r.a r.k :=
        (Mix.mixPhi_mono_a _ _ _ hae0 hae1 (hk1'.trans hbe1)).trans
          (Mix.mixPhi_anti_k _ _ _ ha0' ha1' hk1' hbe1)
      rw [eA, eB]
      refine ⟨hiN, hjJ, ?_, ?_, ?_, by linarith⟩
      · rw [eS1, mul_comm _ r.Z]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
      · rw [eS2, mul_comm _ r.Z, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
      · rw [eS3, mul_comm _ r.Z, ← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith) hZ0
    · simp only [hpos, ↓reduceIte] at hi0 hj0
      have hZ : r.Z = 0 := le_antisymm (not_lt.1 hpos) hZ0
      have eB : ((menuB N j0 : ℚ) : ℝ) = 1 := by
        unfold menuB; rw [hj0, max_self]; push_cast; exact div_self hNr.ne'
      rw [hZ, eB]
      refine ⟨hi0.le, by rw [hj0, hJdef]; omega, by linarith, by linarith, by linarith, by linarith⟩
  have hidx : menuEntryOfR N J L ε κ r = menuIdx N J i0 j0 l0 := by
    unfold menuEntryOfR
    rw [← hi0, ← hj0, ← hl0, min_eq_left hiN, min_eq_left hjJ, min_eq_left hlL]
  have hlt : menuEntryOfR N J L ε κ r < (menuMenu Cs hCs hN ε hε hε1 J L).entries.length := by
    rw [menuMenu_length, hidx]; exact menuIdx_lt N J L i0 j0 l0 hiN hjJ hlL
  refine ⟨hlt, ?_⟩
  intro q hqZ hqT hqR
  obtain ⟨hqZ1, hqZ2⟩ := abs_le.1 hqZ
  obtain ⟨hqT1, hqT2⟩ := abs_le.1 hqT
  obtain ⟨hqR1, hqR2⟩ := abs_le.1 hqR
  rw [menuMenu_get]
  obtain ⟨d1, d2, d3⟩ := menuIdx_dec N J i0 j0 l0 hiN hjJ
  rw [hidx, d1, d2, d3]
  obtain ⟨eZ, eb, eB, eR⟩ := menuCell_dom Cs hCs hN ε hε i0 j0 l0
  obtain ⟨ha0', ha1', hb1', hφ0, hφ1, -, -⟩ := menu_grid_facts hN ε hε i0 j0
  have hkε := mul_nonneg hkm0 hε.le
  have hBε := mul_nonneg hBk hε.le
  have core := menu_dom_core r.Z r.table r.route S1 S2 S3 (menuA N i0 : ℚ) (menuB N j0 : ℚ)
    (Mix.mixPhi (menuA N i0 : ℚ) (menuB N j0 : ℚ)) ((l0 : ℝ)/N) ε (κ+1/N) (menuBk+2) kmax
    savedHighProductStartupBudget savedHighSparseReadBudget menuBk (1/10^11-κ) menuCap hZ0 hS2
    (by linarith) (by linarith) (by linarith) (by linarith only [hZe1, hκ0, hε])
    hZe2 (by positivity) hκN hε (hε1.trans (by norm_num)) hφ0 hφ1 ha0' ha1' hb1' F4 F5 F6
    F7 hZmax (by linarith only [hεs, hkε, hε.le, hκε, hε1])
    (by linarith only [menu_cap_gap, hεs, hkε, hBε, hε.le])
  have hZg : menuZ N ε j0 l0 = (l0 : ℝ)/N := if_pos core.2.2.1
  rw [hZg] at eZ eB eR
  generalize (menuCell Cs hCs hN ε hε i0 j0 l0).1 = e at eZ eb eB eR ⊢
  unfold Dominates
  rw [eZ, eb]
  refine ⟨by linarith only [hZe1, hqZ2], ?_, ?_, ?_, ?_⟩
  · linarith only [core.1, eB, hqT2]
  · linarith only [core.2.1, eR, hqR2]
  · linarith only [core.2.2.1]
  · linarith only [hR, hS2, hqR2, hκε]

theorem h2Mix_menu_decR_done : stub_pi% @h2Mix_menu_decR.stmt := by
  intro C Cp Cs hCp hCs
  obtain ⟨hBt, hBq, hBk⟩ := menu_budgets_nonneg
  have hξ : (0:ℝ) ≤ C.g.xi := by exact_mod_cast C.hxi
  obtain ⟨hkm0, -⟩ := menuKmax_spec C
  obtain ⟨ham0, -⟩ := menuAmin_spec C
  have hD0 : 0 < 2*(menuBk+2)+3*menuKmax C+20 := by positivity
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1/(10^12*(2*(menuBk+2)+3*menuKmax C+20)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hεD : ε*(2*(menuBk+2)+3*menuKmax C+20) = 1/10^12 := by
    rw [hεdef]; field_simp
  have hε1 : ε ≤ 1/10^12 := by nlinarith
  obtain ⟨Nm, hNm0, hκ⟩ := menuKappa_small C (ε/(2*(2+(C.g.xi : ℝ)+menuKmax C))) (by positivity)
  have hκ0 := menuKappa_nonneg C Nm
  have hκ' : menuKappa C Nm*(2+(C.g.xi : ℝ)+menuKmax C) ≤ ε/2 := by
    rw [le_div_iff₀ (by positivity)] at hκ; linarith
  have hkκ := mul_nonneg hkm0 hκ0
  have hξκ := mul_nonneg hξ hκ0
  obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = ⌈1/ε+1/menuAmin C⌉₊+1 := ⟨_, rfl⟩
  have hN : 0 < N := by omega
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hNge : 1/ε+1/menuAmin C+1 ≤ N := by
    have := Nat.le_ceil (1/ε+1/menuAmin C)
    rw [hNdef]; push_cast; linarith
  have hia := one_div_pos.2 ham0
  have hie := one_div_pos.2 hε0
  have hNε : 1/(N : ℝ) < ε := by
    rw [div_lt_iff₀ hNr]
    have h : 1/ε < N := by linarith
    rw [div_lt_iff₀ hε0] at h; linarith
  have hNa : 1/(N : ℝ) ≤ menuAmin C := by
    rw [div_le_iff₀ hNr]
    have h : 1/menuAmin C ≤ N := by linarith
    rw [div_le_iff₀ ham0] at h; linarith
  refine ⟨ε, hε0, hε1, menuMenu Cs hCs.le hN ε hε0 hε1 (⌈menuKmax C*N⌉₊+N) ⌈(menuBk+2+1)*N⌉₊,
    Nm, ?_, rfl, ?_, menuCap_pos.le, h2Q3_menuCap_rat, ⟨1/10^11, by norm_num, ?_⟩,
    ε-1/N, by linarith, ?_⟩
  · rw [menuMenu_length]; positivity
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    rfl
  · intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hx
    exact le_rfl
  · intro F fam anchor sel c hNm hM hc hgood
    obtain ⟨S1, S2, S3, hZ0, hS1, hS2, hZS3, hT, hR, hK, hJ⟩ :=
      menu_class_concrete C fam anchor Nm hNm0 sel c (ε/2) hNm hM hc hgood
    obtain ⟨h, hd⟩ := menu_dominatesR Cs hCs.le hN ε (ε-1/N) hε0 hε1 (menuKmax C) (menuAmin C)
      hkm0 (by linarith) hεD.le hNε.le (by linarith) hNa _ S1 S2 S3 hZ0 hS1 hS2 hZS3
      (by nlinarith) (by nlinarith) (by nlinarith)
      (fun hpos => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hJ hpos
        exact ⟨h1, by linarith, h3, h4, h5, h6, h7⟩)
    exact ⟨⟨_, h⟩, hd⟩

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the flat shifted `N` table

`m3T n i` is the flat recurrence `cell[i] = cell[i-W-1] + 4 cell[i-W]` (`W = n+2`), seeded by
`cell[1] = 1`; it equals `N'(r, c) = N(r, c-1)` (`0` for `c = 0`) at `i = r*W + c`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3m3N_zero : ∀ r q, r < q → h2q3m3N r q = 0
  | 0, 0, h => by omega
  | 0, q+1, _ => by simp [h2q3m3N]
  | r+1, 0, h => by omega
  | r+1, q+1, h => by
      simp [h2q3m3N, h2q3m3N_zero r q (by omega), h2q3m3N_zero r (q+1) (by omega)]

theorem h2q3m3N_le : ∀ r q, h2q3m3N r q ≤ 5^r
  | 0, 0 => by simp [h2q3m3N]
  | 0, q+1 => by simp [h2q3m3N]
  | r+1, 0 => by
      have := h2q3m3N_le r 0
      simp only [h2q3m3N, pow_succ]; omega
  | r+1, q+1 => by
      have h1 := h2q3m3N_le r q
      have h2 := h2q3m3N_le r (q+1)
      simp only [h2q3m3N, pow_succ]; omega

/-- The flat table. -/
def m3T (n : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then 1 else if i ≤ n+2 then 0 else m3T n (i-(n+2)-1) + 4*m3T n (i-(n+2))
termination_by i
decreasing_by all_goals omega

theorem m3T_rec (n i : ℕ) (h : n+2 < i) :
    m3T n i = m3T n (i-(n+2)-1) + 4*m3T n (i-(n+2)) := by
  rw [m3T]
  rw [if_neg (by omega), if_neg (by omega)]

theorem m3T_small (n i : ℕ) (h : i ≤ n+2) : m3T n i = if i = 1 then 1 else 0 := by
  rw [m3T]
  split_ifs <;> first | rfl | omega

/-- The shifted `N`. -/
def m3Nq (r c : ℕ) : ℕ := if c = 0 then 0 else h2q3m3N r (c-1)

theorem m3T_eq (n : ℕ) : ∀ r, r ≤ n+1 → ∀ c, c < n+2 → m3T n (r*(n+2)+c) = m3Nq r c := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr c hc
    rcases r with _ | r
    · rw [zero_mul, zero_add, m3T_small n c (by omega)]
      unfold m3Nq
      rcases c with _ | _ | c
      · simp
      · simp [h2q3m3N]
      · simp [h2q3m3N]
    · have e1 : (r+1)*(n+2)+c = r*(n+2)+c+(n+2) := by ring
      by_cases h00 : r = 0 ∧ c = 0
      · obtain ⟨rfl, rfl⟩ := h00
        simp only [zero_add, one_mul, add_zero]
        rw [m3T_small n _ (le_refl _)]
        simp [m3Nq]
      · have hgt : n+2 < (r+1)*(n+2)+c := by
          rcases Nat.eq_zero_or_pos r with h | h
          · subst h; omega
          · nlinarith
        rw [m3T_rec n _ hgt, e1, Nat.add_sub_cancel]
        have hA := ih r (by omega) (by omega) c hc
        rcases c with _ | c
        · obtain ⟨r', rfl⟩ : ∃ r', r = r'+1 := ⟨r-1, by omega⟩
          have e2 : (r'+1)*(n+2)+0-1 = r'*(n+2)+(n+1) := by rw [Nat.add_mul]; omega
          rw [e2, ih r' (by omega) (by omega) (n+1) (by omega), hA]
          have := h2q3m3N_zero r' n (by omega)
          simp [m3Nq, this]
        · have e2 : r*(n+2)+(c+1)-1 = r*(n+2)+c := by omega
          rw [e2, ih r (by omega) (by omega) c (by omega), hA]
          rcases c with _ | c
          · simp [m3Nq, h2q3m3N]
          · simp [m3Nq, h2q3m3N]

theorem m3T_le (n k : ℕ) (hk : k ≤ (n+1)*(n+2)) : m3T n k ≤ 5^n := by
  have hW : 0 < n+2 := by omega
  have hd := Nat.div_add_mod' k (n+2)
  have hr : k/(n+2) ≤ n+1 := Nat.div_le_of_le_mul (by rw [mul_comm]; exact hk)
  have hc : k%(n+2) < n+2 := Nat.mod_lt _ hW
  have := m3T_eq n (k/(n+2)) hr (k%(n+2)) hc
  rw [hd] at this
  rw [this]
  generalize k/(n+2) = r at *
  generalize k%(n+2) = c at *
  unfold m3Nq
  split_ifs with h
  · exact Nat.zero_le _
  · by_cases hrn : r ≤ n
    · exact (h2q3m3N_le r _).trans (Nat.pow_le_pow_right (by omega) hrn)
    · exfalso
      have : r = n+1 := by omega
      subst this
      nlinarith [Nat.pos_of_ne_zero h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `DEC`, the decoder procedure and its three body segments

Frame `[code, n, m, ntab, ptab, t, rest, q, acc, pw, a, o1, W, c1, c2]`.
Segment A: `pw = ptab[n-1-t]`, `a = dig rest pw` (four conditional sets).
Segment B: `rest -= a*pw`, `o1 = ordc a - 1`.
Segment C: the two table loads, `acc += c1 + o1*c2` if `a ≠ 0`, `q += 1` if `a = 0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m3DecSegA : List Sm :=
  [.ld 9 ((v 4 +' v 1) -' (v 5 +' k 1)), .set 10 (k 0),
   .cset (.lt (v 9) (v 6 +' k 1)) 10 (k 1), .cset (.lt (k 2 *' v 9) (v 6 +' k 1)) 10 (k 2),
   .cset (.lt (k 3 *' v 9) (v 6 +' k 1)) 10 (k 3), .cset (.lt (k 4 *' v 9) (v 6 +' k 1)) 10 (k 4)]
def h2q3m3DecSegB : List Sm :=
  [.set 6 (v 6 -' (v 10 *' v 9)), .set 11 (k 0), .cset (.eq (v 10) (k 3)) 11 (k 1),
   .cset (.eq (v 10) (k 2)) 11 (k 2), .cset (.eq (v 10) (k 4)) 11 (k 3)]
def h2q3m3DecSegC : List Sm :=
  [.ld 13 ((v 3 +' (v 5 *' v 12)) +' v 7), .ld 14 (((v 3 +' (v 5 *' v 12)) +' v 7) +' k 1),
   .cset (.lt (k 0) (v 10)) 8 (v 8 +' (v 13 +' (v 11 *' v 14))),
   .cset (.eq (v 10) (k 0)) 7 (v 7 +' k 1)]
def h2q3m3DecBody : List Sm := h2q3m3DecSegA ++ h2q3m3DecSegB ++ h2q3m3DecSegC
def h2q3m3DecPre : List Sm := [.set 6 (v 0), .set 12 (v 1 +' k 2)]
def h2q3m3DecPost : List Sm := [.set 0 (k 0), .cset (.eq (v 7) (v 2)) 0 (v 8 +' k 1)]
def h2q3m3Dec : Stmt :=
  smStmt h2q3m3DecPre ;; (Stmt.for 5 (v 1) (smStmt h2q3m3DecBody) ;; smStmt h2q3m3DecPost)

section

variable (E : SmEnv)

theorem Sm.step_cset' (c : Cn) (x : ℕ) (e : Expr) (s : SlSt) :
    (Sm.cset c x e).step E s = ⟨Function.update s.ρ x (if c.b s.ρ then slEv s.ρ e else s.ρ x), s.μ, s.r⟩ := by
  simp only [Sm.step]
  congr 1
  split_ifs <;> simp

theorem Sm.step_set' (x : ℕ) (e : Expr) (s : SlSt) :
    (Sm.set x e).step E s = ⟨Function.update s.ρ x (slEv s.ρ e), s.μ, s.r⟩ := rfl
theorem Sm.step_ld' (x : ℕ) (a : Expr) (s : SlSt) :
    (Sm.ld x a).step E s = ⟨Function.update s.ρ x (s.μ (slEv s.ρ a)).toNat, s.μ, s.r⟩ := rfl

/-- Segment A computes the digit. -/
theorem m3dec_segA (s : SlSt) (n t rest ptab : ℕ) (h1 : s.ρ 1 = n) (h4 : s.ρ 4 = ptab) (h5 : s.ρ 5 = t)
    (h6 : s.ρ 6 = rest) (ht : t < n) :
    smRun E h2q3m3DecSegA s = ⟨Function.update (Function.update s.ρ 9 (s.μ (ptab+n-(t+1))).toNat) 10
      (h2q3m3dig rest (s.μ (ptab+n-(t+1))).toNat), s.μ, s.r⟩ := by
  simp only [smRun, h2q3m3DecSegA, Sm.step_set', Sm.step_ld', Sm.step_cset', slEv, Cn.b, Function.update_apply, h1, h4, h5, h6]
  have hd : ∀ pw : ℕ, (if pw < rest+1 then 1 else 0) = (if pw ≤ rest then 1 else 0) := fun pw => by simp [Nat.lt_succ_iff]
  simp only [show (9:ℕ) ≠ 10 by omega, show (6:ℕ) ≠ 10 by omega, show (6:ℕ) ≠ 9 by omega, show (10:ℕ) ≠ 9 by omega,
    if_false, if_true, ite_true, ite_false, ite_self]
  simp only [Function.update_idem, h2q3m3dig, decide_eq_true_eq, Nat.lt_succ_iff]

def m3decO1 (a : ℕ) : ℕ := if a = 4 then 3 else if a = 2 then 2 else if a = 3 then 1 else 0

/-- Segment B. -/
theorem m3dec_segB (s : SlSt) (rest pw a : ℕ) (h6 : s.ρ 6 = rest) (h9 : s.ρ 9 = pw) (h10 : s.ρ 10 = a) :
    smRun E h2q3m3DecSegB s = ⟨Function.update (Function.update s.ρ 6 (rest - a*pw)) 11 (m3decO1 a), s.μ, s.r⟩ := by
  simp only [smRun, h2q3m3DecSegB, Sm.step_set', Sm.step_cset', slEv, Cn.b, Function.update_apply, h6, h9, h10]
  simp only [show (10:ℕ) ≠ 6 by omega, show (9:ℕ) ≠ 6 by omega, show (11:ℕ) ≠ 6 by omega,
    show (6:ℕ) ≠ 11 by omega, show (10:ℕ) ≠ 11 by omega, show (9:ℕ) ≠ 11 by omega, if_false, if_true,
    ite_true, ite_false]
  simp only [Function.update_idem, m3decO1, decide_eq_true_eq]

/-- Segment C. -/
theorem m3dec_segC (s : SlSt) (ntab t W q a o1 acc : ℕ) (h3 : s.ρ 3 = ntab) (h5 : s.ρ 5 = t) (h12 : s.ρ 12 = W)
    (h7 : s.ρ 7 = q) (h10 : s.ρ 10 = a) (h11 : s.ρ 11 = o1) (h8 : s.ρ 8 = acc) :
    smRun E h2q3m3DecSegC s = ⟨Function.update (Function.update (Function.update (Function.update s.ρ 13
      (s.μ (ntab+t*W+q)).toNat) 14 (s.μ (ntab+t*W+q+1)).toNat) 8
      (if 0 < a then acc+((s.μ (ntab+t*W+q)).toNat+o1*(s.μ (ntab+t*W+q+1)).toNat) else acc)) 7
      (if a = 0 then q+1 else q), s.μ, s.r⟩ := by
  simp only [smRun, h2q3m3DecSegC, Sm.step_ld', Sm.step_cset', slEv, Cn.b, Function.update_apply, h3, h5, h12, h7,
    h10, h11, h8]
  simp only [Nat.reduceEqDiff, reduceIte, if_false, if_true, ite_true, ite_false, decide_eq_true_eq]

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
# H2 / Q3, marg `bidx` (M3): bounds on the decoder state `h2q3m3st`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3m3ordc_le (a : ℕ) (h : a ≤ 4) : h2q3m3ordc a ≤ 4 := by
  unfold h2q3m3ordc; split_ifs <;> omega

theorem h2q3m3st_succ (n code t : ℕ) :
    h2q3m3st n code (t+1) =
      (let s := h2q3m3st n code t
       let a := h2q3m3dig s.1 (5^(n-1-t))
       (s.1-a*5^(n-1-t), if a = 0 then s.2.1+1 else s.2.1,
         if a = 0 then s.2.2 else s.2.2+h2q3m3ctr t s.2.1 (h2q3m3ordc a))) := rfl

theorem h2q3m3st_bnd (n code : ℕ) (hc : code < 5^n) :
    ∀ t ≤ n, (h2q3m3st n code t).1 < 5^(n-t) ∧ (h2q3m3st n code t).2.1 ≤ t ∧
      (h2q3m3st n code t).2.2 < 5^t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨by simpa [h2q3m3st] using hc, by simp [h2q3m3st], by simp [h2q3m3st]⟩
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    rw [h2q3m3st_succ]
    simp only
    generalize h2q3m3st n code t = s at *
    have hp : 5^(n-t) = 5*5^(n-1-t) := by
      rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
    have e : n-(t+1) = n-1-t := by omega
    rw [e]
    have hd := h2q3m3dig_lt s.1 (5^(n-1-t)) (by omega)
    have hle := h2q3m3dig_le s.1 (5^(n-1-t))
    refine ⟨hd, ?_, ?_⟩
    · split_ifs <;> omega
    · split_ifs with ha
      · calc s.2.2 < 5^t := h3
          _ ≤ 5^(t+1) := Nat.pow_le_pow_right (by omega) (by omega)
      · have ho := h2q3m3ordc_le _ hle
        have n1 := h2q3m3N_le t (s.2.1-1)
        have n2 := h2q3m3N_le t s.2.1
        unfold h2q3m3ctr
        have : (h2q3m3ordc (h2q3m3dig s.1 (5^(n-1-t))) - 1) * h2q3m3N t s.2.1 ≤ 3*5^t := by
          calc _ ≤ 3 * h2q3m3N t s.2.1 := Nat.mul_le_mul_right _ (by omega)
            _ ≤ 3*5^t := by omega
        rw [pow_succ]
        split_ifs <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the decoder loop invariant (it matches `h2q3m3st`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Hypotheses on the memory: the power table and the shifted `N` table. -/
structure M3DecCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (code n ntab ptab : ℕ) : Prop where
  code_lt : code < 5^n
  pow_ : ∀ j < n, μ (ptab+j) = ((5^j : ℕ) : ℤ)
  tab_ : ∀ r < n, ∀ c < n+2, μ (ntab+(r*(n+2)+c)) = ((m3Nq r c : ℕ) : ℤ)
  live_pow : ∀ j < n, ((ptab+j : ℕ) : ℤ) ∈ r0
  live_tab : ∀ r < n, ∀ c < n+2, ((ntab+(r*(n+2)+c) : ℕ) : ℤ) ∈ r0

theorem m3decO1_eq (a : ℕ) (h1 : 1 ≤ a) (h4 : a ≤ 4) : m3decO1 a = h2q3m3ordc a - 1 := by
  interval_cases a <;> simp [m3decO1, h2q3m3ordc]

section

variable (E : SmEnv)

theorem m3dec_pre {code n m ntab ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} :
    let s1 := smRun E h2q3m3DecPre (m3init [code, n, m, ntab, ptab] μ r0)
    s1.ρ 0 = code ∧ s1.ρ 1 = n ∧ s1.ρ 2 = m ∧ s1.ρ 3 = ntab ∧ s1.ρ 4 = ptab ∧ s1.ρ 5 = 0 ∧ s1.ρ 6 = code ∧
      s1.ρ 7 = 0 ∧ s1.ρ 8 = 0 ∧ s1.ρ 12 = n+2 ∧ s1.μ = μ ∧ s1.r = r0 := by
  intro s1
  simp [s1, smRun, h2q3m3DecPre, Sm.step_set', m3init, slEv, Function.update_apply]

def M3DecInv (code n m ntab ptab : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = code ∧ s.ρ 1 = n ∧ s.ρ 2 = m ∧ s.ρ 3 = ntab ∧ s.ρ 4 = ptab ∧ s.ρ 5 = t ∧
    s.ρ 6 = (h2q3m3st n code t).1 ∧ s.ρ 7 = (h2q3m3st n code t).2.1 ∧ s.ρ 8 = (h2q3m3st n code t).2.2 ∧
    s.ρ 12 = n+2 ∧ s.μ = μ ∧ s.r = r0

theorem m3dec_step {code n m ntab ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3DecCtx μ r0 code n ntab ptab)
    (t : ℕ) (ht : t < n) (s : SlSt) (hs : M3DecInv code n m ntab ptab μ r0 t s) :
    M3DecInv code n m ntab ptab μ r0 (t+1)
      { smRun E h2q3m3DecBody s with ρ := Function.update (smRun E h2q3m3DecBody s).ρ 5 (t+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h12, hm, hr⟩ := hs
  obtain ⟨b1, b2, b3⟩ := h2q3m3st_bnd n code hc.code_lt t ht.le
  generalize hst : h2q3m3st n code t = st at *
  obtain ⟨rest, q, acc⟩ := st
  simp only at h6 h7 h8 b1 b2 b3
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, show ptab+n-(t+1) = ptab+(n-1-t) by omega, hc.pow_ _ (by omega)]; exact Int.toNat_natCast _
  have hq : q < n+2 := by omega
  have hc1 : (s.μ (ntab+t*(n+2)+q)).toNat = m3Nq t q := by
    rw [hm, show ntab+t*(n+2)+q = ntab+(t*(n+2)+q) by ring, hc.tab_ t ht q hq]; exact Int.toNat_natCast _
  have hc2 : (s.μ (ntab+t*(n+2)+q+1)).toNat = m3Nq t (q+1) := by
    rw [hm, show ntab+t*(n+2)+q+1 = ntab+(t*(n+2)+(q+1)) by ring, hc.tab_ t ht (q+1) (by omega)]
    exact Int.toNat_natCast _
  simp only [h2q3m3DecBody, smRun_append]
  rw [m3dec_segA E s n t rest ptab h1 h4 h5 h6 ht, hpw]
  rw [m3dec_segB E _ rest (5^(n-1-t)) (h2q3m3dig rest (5^(n-1-t))) (by simp [Function.update_apply, h6])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])]
  rw [m3dec_segC E _ ntab t (n+2) q (h2q3m3dig rest (5^(n-1-t))) (m3decO1 (h2q3m3dig rest (5^(n-1-t)))) acc
    (by simp [Function.update_apply, h3]) (by simp [Function.update_apply, h5]) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h7]) (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, h8])]
  have hle := h2q3m3dig_le rest (5^(n-1-t))
  have hnext : h2q3m3st n code (t+1) = (rest - h2q3m3dig rest (5^(n-1-t))*5^(n-1-t),
      if h2q3m3dig rest (5^(n-1-t)) = 0 then q+1 else q,
      if h2q3m3dig rest (5^(n-1-t)) = 0 then acc else
        acc+h2q3m3ctr t q (h2q3m3ordc (h2q3m3dig rest (5^(n-1-t))))) := by
    rw [h2q3m3st_succ, hst]
  have hacc : (if 0 < h2q3m3dig rest (5^(n-1-t)) then
      acc+(m3Nq t q+m3decO1 (h2q3m3dig rest (5^(n-1-t)))*m3Nq t (q+1)) else acc) =
      if h2q3m3dig rest (5^(n-1-t)) = 0 then acc else
        acc+h2q3m3ctr t q (h2q3m3ordc (h2q3m3dig rest (5^(n-1-t)))) := by
    generalize h2q3m3dig rest (5^(n-1-t)) = a at hle ⊢
    by_cases ha : a = 0
    · simp [ha]
    · rw [if_pos (by omega), if_neg ha, m3decO1_eq a (by omega) hle]
      unfold h2q3m3ctr m3Nq
      rcases q with _ | q <;> simp
  rw [hc1, hc2, hacc]
  simp only [M3DecInv, hnext]
  and_intros <;> simp [Function.update_apply, h0, h1, h2, h3, h4, hm, hr, h12]

theorem m3dec_iter {code n m ntab ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3DecCtx μ r0 code n ntab ptab) :
    ∀ t ≤ n, M3DecInv code n m ntab ptab μ r0 t
      (smIter E h2q3m3DecBody 5 (smRun E h2q3m3DecPre (m3init [code, n, m, ntab, ptab] μ r0)) t) := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p12, pm, pr⟩ := m3dec_pre E (code := code) (n := n) (m := m)
      (ntab := ntab) (ptab := ptab) (μ := μ) (r0 := r0)
    simp only [smIter, M3DecInv, h2q3m3st]
    generalize smRun E h2q3m3DecPre (m3init [code, n, m, ntab, ptab] μ r0) = s1 at *
    simp [Function.update_apply, p0, p1, p2, p3, p4, p6, p7, p8, p12, pm, pr]
  | succ t ih =>
    intro ht
    exact m3dec_step E hc t (by omega) _ (ih (by omega))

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
# H2 / Q3, marg `bidx` (M3): the side conditions of the decoder's body segments
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem smOk_append {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smOk E lim P d B (l1 ++ l2) s ↔
      smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l, l2, s => by
      simp only [List.cons_append, smOk, smRun, smOk_append E l l2, and_assoc]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3dec_okA (s : SlSt) (n t rest ptab : ℕ) (h1 : s.ρ 1 = n) (h4 : s.ρ 4 = ptab) (h5 : s.ρ 5 = t)
    (h6 : s.ρ 6 = rest) (ht : t < n) (hrest : rest < 5^(n-t))
    (hmem : s.μ (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ)) (hlive : ((ptab+n-(t+1) : ℕ) : ℤ) ∈ s.r)
    (hsp : ptab+n ≤ lim.space) (hsB : lim.space ≤ B) (hw : 5^(n+1) ≤ B) :
    smOk E lim P d B h2q3m3DecSegA s := by
  have hp : 5^(n-t) = 5*5^(n-1-t) := by
    rw [show n-t = (n-1-t)+1 by omega, pow_succ]; ring
  have hn5 : 5^(n-t) ≤ 5^n := Nat.pow_le_pow_right (by omega) (by omega)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have h0 : 1 ≤ 5^(n-1-t) := Nat.one_le_pow _ _ (by omega)
  have e : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by rw [hmem]; exact Int.toNat_natCast _
  simp only [smOk, h2q3m3DecSegA, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b,
    Function.update_apply, h1, h4, h5, h6, and_true, e]
  norm_num
  have hv : 0 ≤ s.μ (ptab+n-(t+1)) := by rw [hmem]; positivity
  and_intros <;> first | omega | positivity | exact hlive | exact hv

theorem m3dec_okB (s : SlSt) (rest pw a : ℕ) (h6 : s.ρ 6 = rest) (h9 : s.ρ 9 = pw) (h10 : s.ρ 10 = a)
    (ha : a ≤ 4) (hmul : a*pw ≤ rest) (hrB : rest ≤ B) (h5 : 5 ≤ B) :
    smOk E lim P d B h2q3m3DecSegB s := by
  simp only [smOk, h2q3m3DecSegB, Sm.ok, Sm.step_set', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b,
    Function.update_apply, h6, h9, h10, and_true]
  norm_num
  and_intros <;> first | omega | positivity | (intro _; omega)

theorem m3dec_okC (s : SlSt) (n t q a o1 acc ntab c1 c2 : ℕ) (h3 : s.ρ 3 = ntab) (h5 : s.ρ 5 = t)
    (h12 : s.ρ 12 = n+2) (h7 : s.ρ 7 = q) (h10 : s.ρ 10 = a) (h11 : s.ρ 11 = o1) (h8 : s.ρ 8 = acc)
    (hm1 : s.μ (ntab+t*(n+2)+q) = (c1 : ℤ)) (hm2 : s.μ (ntab+t*(n+2)+q+1) = (c2 : ℤ))
    (hl1 : ((ntab+t*(n+2)+q : ℕ) : ℤ) ∈ s.r) (hl2 : ((ntab+t*(n+2)+q+1 : ℕ) : ℤ) ∈ s.r)
    (hsp : ntab+t*(n+2)+q+1 < lim.space) (hsB : lim.space ≤ B) (ht : t < n) (hq : q ≤ t)
    (hc1 : c1 ≤ 5^t) (hc2 : c2 ≤ 5^t) (ho : o1 ≤ 3) (hacc : acc < 5^t) (hw : 5^(n+1) ≤ B) :
    smOk E lim P d B h2q3m3DecSegC s := by
  have hp : 5^(t+1) ≤ 5^n := Nat.pow_le_pow_right (by omega) (by omega)
  have hp1 : 5^(t+1) = 5*5^t := by ring
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have hoc : o1*c2 ≤ 3*5^t := le_trans (Nat.mul_le_mul ho hc2) (by omega)
  have hv1 : 0 ≤ s.μ (ntab+t*(n+2)+q) := by rw [hm1]; positivity
  have hv2 : 0 ≤ s.μ (ntab+t*(n+2)+q+1) := by rw [hm2]; positivity
  have e1 : (s.μ (ntab+t*(n+2)+q)).toNat = c1 := by rw [hm1]; exact Int.toNat_natCast _
  have e2 : (s.μ (ntab+t*(n+2)+q+1)).toNat = c2 := by rw [hm2]; exact Int.toNat_natCast _
  simp only [smOk, h2q3m3DecSegC, Sm.ok, Sm.step_ld', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b,
    Function.update_apply, h3, h5, h12, h7, h10, h11, h8, and_true, e1, e2]
  norm_num
  simp only [e2]
  push_cast at hl1 hl2
  and_intros <;> first | omega | exact hl1 | exact hl2 | exact hv1 | exact hv2 | (intro _; omega)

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
# H2 / Q3, marg `bidx` (M3): the decoder's body is within the side conditions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m3decO1_le (a : ℕ) : m3decO1 a ≤ 3 := by unfold m3decO1; split_ifs <;> omega

theorem m3Nq_le (r c : ℕ) : m3Nq r c ≤ 5^r := by
  unfold m3Nq; split_ifs
  · exact Nat.zero_le _
  · exact h2q3m3N_le _ _

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3dec_bodyok {code n m ntab ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3DecCtx μ r0 code n ntab ptab)
    (t : ℕ) (ht : t < n) (s : SlSt) (hs : M3DecInv code n m ntab ptab μ r0 t s)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : ntab+n*(n+2)+(n+2) ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) : smOk E lim P d B h2q3m3DecBody s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h12, hm, hr⟩ := hs
  obtain ⟨b1, b2, b3⟩ := h2q3m3st_bnd n code hc.code_lt t ht.le
  generalize hst : h2q3m3st n code t = st at *
  obtain ⟨rest, q, acc⟩ := st
  simp only at h6 h7 h8 b1 b2 b3
  have hn5 : 5^(n-t) ≤ 5^n := Nat.pow_le_pow_right (by omega) (by omega)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have hpw : (s.μ (ptab+n-(t+1))).toNat = 5^(n-1-t) := by
    rw [hm, show ptab+n-(t+1) = ptab+(n-1-t) by omega, hc.pow_ _ (by omega)]; exact Int.toNat_natCast _
  have hmemA : s.μ (ptab+n-(t+1)) = ((5^(n-1-t) : ℕ) : ℤ) := by
    rw [hm, show ptab+n-(t+1) = ptab+(n-1-t) by omega, hc.pow_ _ (by omega)]
  have hliveA : ((ptab+n-(t+1) : ℕ) : ℤ) ∈ s.r := by
    rw [hr, show ptab+n-(t+1) = ptab+(n-1-t) by omega]; exact hc.live_pow _ (by omega)
  have okA := m3dec_okA (P := P) (d := d) E s n t rest ptab h1 h4 h5 h6 ht b1 hmemA hliveA hsp1 hsB hw
  rw [h2q3m3DecBody, List.append_assoc, smOk_append, smOk_append]
  refine ⟨okA, ?_⟩
  rw [m3dec_segA E s n t rest ptab h1 h4 h5 h6 ht, hpw]
  have hle := h2q3m3dig_le rest (5^(n-1-t))
  have hmul := h2q3m3dig_mul rest (5^(n-1-t))
  refine ⟨m3dec_okB (P := P) (d := d) E _ rest (5^(n-1-t)) (h2q3m3dig rest (5^(n-1-t))) (by simp [Function.update_apply, h6])
    (by simp [Function.update_apply]) (by simp [Function.update_apply]) hle hmul (by omega) (by omega), ?_⟩
  rw [m3dec_segB E _ rest (5^(n-1-t)) (h2q3m3dig rest (5^(n-1-t))) (by simp [Function.update_apply, h6])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])]
  have hq : q ≤ t := b2
  have hq2 : t*(n+2)+q+1 < n*(n+2) := by
    have h1 : (t+1)*(n+2) ≤ n*(n+2) := Nat.mul_le_mul_right _ ht
    have h2 : (t+1)*(n+2) = t*(n+2)+(n+2) := by ring
    omega
  have hc1 : (m3Nq t q : ℕ) ≤ 5^t := m3Nq_le t q
  have hc2 := m3Nq_le t (q+1)
  refine m3dec_okC (P := P) (d := d) E _ n t q (h2q3m3dig rest (5^(n-1-t))) (m3decO1 (h2q3m3dig rest (5^(n-1-t))))
    acc ntab (m3Nq t q) (m3Nq t (q+1)) (by simp [Function.update_apply, h3]) (by simp [Function.update_apply, h5])
    (by simp [Function.update_apply, h12]) (by simp [Function.update_apply, h7]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, h8]) ?_ ?_ ?_ ?_ (by omega) hsB ht hq hc1 hc2
    (m3decO1_le _) b3 hw
  · simp only []
    rw [hm, show ntab+t*(n+2)+q = ntab+(t*(n+2)+q) by ring]; exact hc.tab_ t ht q (by omega)
  · simp only []
    rw [hm, show ntab+t*(n+2)+q+1 = ntab+(t*(n+2)+(q+1)) by ring]; exact hc.tab_ t ht (q+1) (by omega)
  · simp only []
    rw [hr, show ntab+t*(n+2)+q = ntab+(t*(n+2)+q) by ring]; exact hc.live_tab t ht q (by omega)
  · simp only []
    rw [hr, show ntab+t*(n+2)+q+1 = ntab+(t*(n+2)+(q+1)) by ring]; exact hc.live_tab t ht (q+1) (by omega)

end

end
end Frontier
end APSPResearch

end
