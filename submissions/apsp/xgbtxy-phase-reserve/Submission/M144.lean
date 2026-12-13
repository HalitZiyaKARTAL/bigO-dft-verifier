import Submission.M112
import Submission.M113
import Submission.M120
import Submission.M123
import Submission.M127
import Submission.M131
import Submission.M132
import Submission.M133
import Submission.M145
import Submission.M4
import Submission.M6
import Submission.M71
import Submission.M72
import Submission.M78
import Submission.M79
import Submission.M81
import Submission.M82
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `pack`: the code and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, r, fr]` with `r = [fr, rw, ra]`. Writes `[fr+3, ra, dsc]` at `fr` (`dsc` is
the third word of the words record at `rw`) and returns `fr`. Registers `3 rw, 4 ra, 5 dsc,
6 fr'`. -/
def h2q3kpBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 2)) ;;
  .set 6 (v 2 +' k 3) ;; h2q3s7cStores 2 0 [6,4,5] ;; .set 0 (v 2)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3kp_run {b r fr rw ra dsc : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hS : Std lim) (hsp : fr+3 ≤ lim.space) (hrf : r+3 ≤ fr) (hw5 : rw+5 ≤ fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = ra) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (l2 : ((r+2 : ℕ) : ℤ) ∈ live) (n2 : mem (rw+2) = dsc) (k2 : ((rw+2 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3kpBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live 200 fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧
      Seg σ'.mem fr [((fr+3 : ℕ) : ℤ),(ra : ℤ),(dsc : ℤ)] ∧
      (∀ i < 3, ((fr+i : ℕ) : ℤ) ∈ r') ∧ ∀ z, (z < fr ∨ fr+3 ≤ z) → σ'.mem z = mem z := by
  have hw := hS.const_le
  unfold h2q3kpBody
  refine h2q3m1_ld (a := r) hS (by simp [frame]) (by omega) m1 l1 (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m2 l2
    (by omega) ?_
  refine h2q3m1_ld (a := rw) hS (by simp [frame, Function.update_apply]) (by omega) n2 k2
    (by omega) ?_
  refine h2q3m1_add (a := fr) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.thenI 19 (h2q3s7c_stores hS 2 [6,4,5] 0 _ live fr ?_ ?_) (by omega) ?_
  · simp [frame, Function.update_apply]
  · simp; omega
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hv : IPR lim σ2 r2 (v 2) (fr : ℤ) := IPR.var (by rw [hl2]; simp [frame, Function.update_apply])
  refine IEnds.setL hv (by simp [Expr.cost]) fun σ3 s0 sl sm => ?_
  refine ⟨s0, hr2, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [sm]
    have := (hc2 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    interval_cases i <;> simp [hl2, frame, Function.update_apply]
  · intro i hi
    have := (hc2 i (by simpa using hi)).2
    rwa [Nat.add_zero] at this
  · intro z hz
    rw [sm, ho2 z (by simpa using hz)]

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
# H2 / Q3, bank `pack`: the cell cap of the filled bank, and the frame of the descriptor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

/-- The descriptor stays valid at a larger frame. -/
theorem h2q3kp_nat_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc fr fr' : ℕ}
    (h : H2ADictNat D e mem live dsc fr) (hf : fr ≤ fr') : H2ADictNat D e mem live dsc fr' := by
  let _ := D.ord
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, hdf, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, b1, d1, b2, d2, b3, d3, b4, d4, b5, d5, b6, d6, hnG⟩ := h
  exact ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSeg, hd, by omega, hmono, hpos,
    hsite, hcap, hreq, hqw, hwid, by omega, d1, by omega, d2, by omega, d3, by omega, d4,
    by omega, d5, by omega, d6, hnG⟩

open Classical in
/-- Every bank cell of a filled bank obeys the cap: request columns are zeta columns, the others
are zero. -/
theorem h2q3kp_cap {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {ra fra fr : ℕ}
    (hAt : H2ADictAt ps D lim hn source plan b hb mem live ra fra)
    (hZ : ∀ t < D.tags, ∀ c < D.cols, (∀ z, ¬ (D.request z = t ∧ D.job z = c)) →
      ∀ i < D.count, mem (D.cell t i c) = 0)
    (hI : @Fintype.card D.I D.fin = h2QSites x hp)
    (hvol : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n]) (hfr : fra ≤ fr) :
    H2ADictCellCap D mem fr := by
  letI := D.fin
  letI := D.ord
  have hAt0 := hAt
  obtain ⟨ctx, hSeg, hd, hctx, hC, hrb, hbf, hbd, hreq, hanc, hcap, hq⟩ := hAt0
  obtain ⟨hpn, hsp⟩ := h2q3kw_guard hC
  refine ⟨by omega, fun j hj => ?_, hvol⟩
  set M := D.cols*D.count with hM
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h] at hj; simp at hj
    · exact h
  have hcols : 0 < D.cols := Nat.pos_of_ne_zero fun h => by simp [hM, h] at hMpos
  have ht : j / M < D.tags := (Nat.div_lt_iff_lt_mul hMpos).2 hj
  have hm : j % M < M := Nat.mod_lt _ hMpos
  have hi : j % M / D.cols < D.count := (Nat.div_lt_iff_lt_mul hcols).2 (by
    rw [Nat.mul_comm]; exact hm)
  have hc : j % M % D.cols < D.cols := Nat.mod_lt _ hcols
  have hjeq : D.bank+j = D.cell (j / M) (j % M / D.cols) (j % M % D.cols) := by
    unfold H2ADict.cell
    have h1 := Nat.div_add_mod j M
    have h2 := Nat.div_add_mod (j % M) D.cols
    nlinarith
  rw [hjeq]
  by_cases hex : ∃ z, D.request z = j / M ∧ D.job z = j % M % D.cols
  · obtain ⟨z, hz1, hz2⟩ := hex
    have hz : finProdFinEquiv ((finProdFinEquiv.symm z).1, (finProdFinEquiv.symm z).2) = z :=
      (congrArg finProdFinEquiv (Prod.mk.eta (p := finProdFinEquiv.symm z))).trans
        (finProdFinEquiv.apply_symm_apply z)
    have e1 := (hq (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2).2.2 ⟨_, hi⟩
    simp only [hz] at e1
    rw [hz1, hz2] at e1
    have key := h2q3km_cellCap D hn source plan b hb hpn hsp hI z ⟨_, hi⟩
    unfold h2Q3KZeta at key
    rw [e1]
    exact key
  · push Not at hex
    have h0 := hZ _ ht _ hc (fun z hz => hex z hz.1 |>.elim hz.2) _ hi
    rw [h0]
    have hcnt : D.count ≤ 5^(h2QSites x hp) := hI ▸ h2q3kc_count_le D
    have hW := h2q3km_pow_le_W x hp hpn hsp 22 2 (by norm_num) (by norm_num)
    have h25 : 5^(h2QSites x hp) ≤ 2^(3*h2QSites x hp) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^(3*h2QSites x hp+1) ≤ 2^(22*h2QSites x hp+2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have : D.count+1 ≤ 2^(3*h2QSites x hp+1) := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := 3*h2QSites x hp); omega
    exact (by simpa using this.trans h2 : (D.count+1)*((0 : ℤ).natAbs+1) ≤ _).trans hW

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `pack`: the stage `frontierH2Q3K_pack_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

set_option maxHeartbeats 1000000 in
/-- The pack stage: one constant-size record. -/
def h2q3kpStage (Q : H2MDictReq) (ps : PlanStage) :
    H2QStage (H2Q3KFilled Q ps) (H2Q3DBanked Q ps) where
  lib _ := [h2q3kpBody]
  entry := 0
  K := 200
  N := 0
  g := fun _ => 0
  need _ := ⟨100, 3, 1⟩
  need_poly := ⟨7, 0, fun pars => ⟨by simp [polyBound], by simp [polyBound], by simp [polyBound]⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rw, frw, r₁, fr₁, dsc, ra, fra, bank, D, e, hSeg, hSpan, hfrw, hfra, hrfr, hW, hAt,
      hZ⟩ := hPre
    have hAt0 := hAt
    obtain ⟨ctx, -, -, -, -, hrb, hbf, -⟩ := hAt0
    have hW0 := hW
    obtain ⟨hSegW, hSpanW, hfr1, hrw5, hRed, hNat, hFacts, hCol, hvol, hPack⟩ := hW0
    have hw : (100 : ℤ) ≤ lim.word := by have := hNeed.word; simpa using this
    have hcells : fr+3 ≤ lim.space := hNeed.cells
    have hS : Std lim := ⟨hNeed.space, hw⟩
    have hbody : P[base+0]? = some h2q3kpBody := by
      rw [hInst 0 (by simp)]; simp
    have key := h2q3kp_run (P := P) (d := d) (b := b) (r := r) (fr := fr) (rw := rw) (ra := ra)
      (dsc := dsc) (mem := mem) (live := live) hS hcells hrfr (by omega)
      (by simpa using h2q3m1_seg_get hSeg 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 2 (by simp))
      (h2q3m6_span_mem hSpan 1 (by norm_num)) (h2q3m6_span_mem hSpan 2 (by norm_num))
      (by simpa using h2q3m1_seg_get hSegW 2 (by simp))
      (h2q3m6_span_mem hSpanW 2 (by norm_num))
    obtain ⟨σ', t, live', hex, ht, hl0, hLive, hSeg', hSp', hout⟩ := key
    have hSame : ∀ z < fr, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
    have hSpan' : oracleLightDenseSpan live' fr 3 := h2q3m6_span_of fun i hi => hSp' i hi
    have hI : @Fintype.card D.I D.fin = h2QSites x hp := by
      letI := D.fin
      simpa using Fintype.card_congr e
    refine ⟨h2q3kpBody, by simpa using hbody, σ', t, live', fr, fr+3, ?_, hex, hl0, le_rfl,
      by omega, le_rfl, ?_, ?_, hSame, ?_⟩
    · unfold h2Clock
      have := Nat.le_mul_of_pos_right 200 (Nat.succ_pos (h2Env (foldedScratchOracleTask.pars x)))
      have h2 : t ≤ 200 := ht
      show t ≤ 200*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      omega
    · simpa using h2q3m1_seg_get hSeg' 0 (by simp)
    · simpa using hSp' 0 (by norm_num)
    · refine ⟨ra, fra, dsc, { D with bank := bank }, e, hSeg', hSpan', by omega, le_rfl,
        H2ADictAt.frame hAt (fun z hz => hSame z (by omega)) hLive,
        H2ADictNat.frame (h2q3kp_nat_mono hNat (by omega)) hSame hLive, ?_, hFacts.2.2.1, hPack⟩
      exact (h2q3kp_cap hAt hZ hI hvol (by omega)).frame hSame

/-- (pack, native S) -/
theorem frontierH2Q3K_pack_done : stub_pi% @frontierH2Q3K_pack.stmt :=
  fun Q ps => ⟨h2q3kpStage Q ps⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: frame lemmas for the unit context and the query data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_ctxWords_length (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (catJ catL K tK tR : ℕ) : (h2Q3SCtxWords U A ρ catJ catL K tK tR).length = h2Q3SCtxW U.L := by
  simp [h2Q3SCtxWords, h2Q3SCtxW]; ring

theorem nsr_flatHist_length (U : UnitSpec) (j : ℕ) :
    ((U.catalog j).flatMap (h2Q3HistWords U.L)).length = (U.L+2)*(U.catalog j).length := by
  simp only [List.length_flatMap]
  have hw : (fun hh : Hist U.n => (h2Q3HistWords U.L hh).length) = fun _ => U.L+2 := by
    funext hh; simp [h2Q3HistWords]
  rw [hw, List.map_const', List.sum_replicate, smul_eq_mul]; ring

/-- The unit context persists when the memory below `top` is unchanged. -/
theorem nsr_ctxAt_frame {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top top' : ℕ} (h : H2Q3SCtxAt U A ρ μ r u top)
    (hSame : ∀ z < top, μ' z = μ z) (hr : r ⊆ r') (ht : top ≤ top') :
    H2Q3SCtxAt U A ρ μ' r' u top' := by
  obtain ⟨catJ, catL, s1, i1, s2, i2, d1, s3, i3, d2⟩ := h
  refine ⟨catJ, catL, s1.congr fun i hi => hSame _ ?_, h2q3s7c_in_mono i1 hr ht,
    s2.congr fun i hi => hSame _ ?_, h2q3s7c_in_mono i2 hr ht, d1,
    s3.congr fun i hi => hSame _ ?_, h2q3s7c_in_mono i3 hr ht, d2⟩
  · rw [nsr_ctxWords_length] at hi; have := i1.2.1; omega
  · rw [nsr_flatHist_length] at hi; have := i2.2.1; omega
  · rw [nsr_flatHist_length] at hi; have := i3.2.1; omega

/-- The unit query data persists when the memory below `top` is unchanged. -/
theorem nsr_qAt_frame {U : UnitSpec} {q : Word U.n} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {qa top top' : ℕ}
    (h : H2Q3NQAt U q μ r qa top) (hSame : ∀ z < top, μ' z = μ z) (hr : r ⊆ r') (ht : top ≤ top') :
    H2Q3NQAt U q μ' r' qa top' := by
  obtain ⟨i1, h2, h3⟩ := h
  have hb := i1.2.1
  refine ⟨h2q3s7c_in_mono i1 hr ht, fun j => ?_, fun j d => ?_⟩
  · rw [hSame _ (by have := j.isLt; omega)]; exact h2 j
  · rw [hSame _ (by have := j.isLt; omega)]; exact h3 j d

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the per-unit `utest` call in the form `NsrSlotH.hU` needs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- One unit's `utest` call, at any memory agreeing with `μ` outside `[ws, ws+W)`. -/
theorem nsr_hU_unit {lim : Limits} {P : Program} {d c4 : ℕ} {A : H2Q3NSAddr}
    (hspec : H2Q3NUtestSpec c4 A P)
    {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {p : Ac.Pre}
    {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ μ1 : ℕ → ℤ} {r : Set ℤ}
    {u qa sl kp top ws W : ℕ}
    (hlim : H2Q3SUnitLim U lim (d+1) 2) (hctx : H2Q3SCtxAt U Ac ρ μ r u top)
    (hbnd : H2Q3SBnd U Ac ρ) (hq : H2Q3NQAt U q μ r qa top)
    (hseg : Seg μ sl ((S p).map h2Q3SC)) (hsin : H2Q3SIn r 0 top sl (S p).length)
    (hkseg : Seg μ kp (h2Q3RawKeyWords U κ)) (hkin : H2Q3SIn r 0 top kp 2)
    (hpre : Ac.prefixIdx q = some p) (hfit : Ac.KeyFits ρ p ω κ) (htop : top ≤ ws)
    (hsp : ws+h2Q3NUtestWs U.n ≤ lim.space) (hW : h2Q3NUtestWs U.n ≤ W) :
    (hμ1 : ∀ z < top, μ1 z = μ z) →
    ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), SameOutside μ1 μ' ws W → r ⊆ r' →
      IMeets lim P A.utest (d+1)
        [(u : ℤ), (qa : ℤ), (sl : ℤ), (((S p).length : ℕ) : ℤ), h2Q3SC ω, (kp : ℤ), (ws : ℤ)] μ' r'
        (c4*(((S p).length+1)*(U.n+1)*(U.L+2)))
        (fun ret μ'' r'' => (ret = 1 ↔ h2Q3NUnitSel Ac ρ S p ω q κ) ∧ (ret = 0 ∨ ret = 1) ∧
          SameOutside μ' μ'' ws W ∧ r' ⊆ r'') := by
  intro hμ1 μ' r' hso hr
  have hSame : ∀ z < top, μ' z = μ z := fun z hz => (hso z (Or.inl (by omega))).trans (hμ1 z hz)
  have hI := hspec lim (d+1) U Ac ρ S p q ω κ μ' r' u qa sl kp top ws hlim
    (nsr_ctxAt_frame hctx hSame hr le_rfl) hbnd (nsr_qAt_frame hq hSame hr le_rfl)
    (hseg.congr fun i hi => hSame _ (by have := hsin.2.1; simp at hi; omega))
    (h2q3s7c_in_mono hsin hr le_rfl)
    (hkseg.congr fun i hi => hSame _ (by have := hkin.2.1; simp [h2Q3RawKeyWords] at hi; omega))
    (h2q3s7c_in_mono hkin hr le_rfl) hpre hfit htop hsp
  refine hI.mono le_rfl fun ret μ'' r'' ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun b hb => h3 b ?_, h4⟩
  rcases hb with h | h
  · exact Or.inl h
  · exact Or.inr (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `slot` instance of one key slot

`nsr_slot_inst`: the procedure `slot` on a record slot: the hypotheses `hx, hld, hU` of
`NsrSlotH` are discharged from the key words, the descriptor words, the sample tables, the unit
contexts and query data, and `H2Q3NUtestSpec`. Result `1 ↔ ∀ f, ∃ κ, kk f = some κ ∧ UnitSel`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- A readable cell below `top`. -/
def NsrCell (r : Set ℤ) (top b : ℕ) : Prop := b < top ∧ ((b : ℤ) ∈ r)

/-- The first key word. -/
def nsrKx {U : UnitSpec} : Option (UnitAct.RawKey U) → ℤ
  | none => -1
  | some κ => (h2Q3WordCode κ.1 : ℤ)

theorem nsr_flatMap_get {μ : ℕ → ℤ} {a F : ℕ} (g : Fin F → List ℤ) (hg : ∀ f, (g f).length = 2)
    (h : Seg μ a ((List.finRange F).flatMap g)) (f : Fin F) : Seg μ (a + f.val*2) (g f) := by
  have hl : ∀ e ∈ (List.finRange F).map g, e.length = 2 := by
    intro e he; obtain ⟨f', -, rfl⟩ := List.mem_map.mp he; exact hg f'
  have := nsr_flatten_slot ((List.finRange F).map g) hl (by rwa [← List.flatMap_def]) f.val (by simp)
  simpa using this

theorem nsr_keyW_get0 {U : UnitSpec} (o : Option (UnitAct.RawKey U)) :
    (h2Q3NKeyW U o)[0]? = some (nsrKx o) := by
  cases o <;> simp [h2Q3NKeyW, nsrKx, h2Q3RawKeyWords]

theorem nsr_slot_inst {lim : Limits} {P : Program} {d ps c4 : ℕ} {A : H2Q3NSAddr}
    (hspec : H2Q3NUtestSpec c4 A P) (hP : P[ps]? = some (nsrSlotBody A.utest))
    {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, (o.act τ c f).Pre)
    (ω q : ∀ f, Word ((o.G.fam τ).U f).n)
    (kk : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)))
    (base : ∀ f : Fin o.F, ℕ) (ptr : ∀ f : Fin o.F, (o.act τ c f).Pre → ℕ)
    {μ0 μ : ℕ → ℤ} {r0 r : Set ℤ} {u0 qa0 sb dsc kp ws cw qs W top T : ℕ} {Tu : ℕ → ℕ}
    (hS : Std lim) (hd : d < lim.depth)
    (hfit : ∀ f κ, kk f = some κ →
      (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ)
    (hpre : ∀ f, (o.act τ c f).prefixIdx (q f) = some (p f))
    (hkey : Seg μ0 kp ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk f)))
    (hkc : ∀ i < 2*o.F, NsrCell r0 top (kp+i))
    (hdsc : ∀ f : Fin o.F, μ0 (dsc+2+2*f.val) = ((p f).val : ℤ) ∧
      μ0 (dsc+3+2*f.val) = (h2Q3WordCode (ω f) : ℤ) ∧ NsrCell r0 top (dsc+2+2*f.val) ∧
      NsrCell r0 top (dsc+3+2*f.val))
    (hbase : ∀ f : Fin o.F, μ0 (sb+f.val) = (base f : ℤ) ∧ NsrCell r0 top (sb+f.val))
    (hptr : ∀ (f : Fin o.F) (p' : (o.act τ c f).Pre),
      Seg μ0 (base f+2*p'.val) [(ptr f p' : ℤ), ((o.smp τ c f p').length : ℤ)] ∧
      NsrCell r0 top (base f+2*p'.val) ∧ NsrCell r0 top (base f+2*p'.val+1) ∧
      Seg μ0 (ptr f p') ((o.smp τ c f p').map fun w => (h2Q3WordCode w : ℤ)) ∧
      H2Q3SIn r0 0 top (ptr f p') (o.smp τ c f p').length)
    (hctx : ∀ f : Fin o.F, H2Q3SCtxAt ((o.G.fam τ).U f) (o.act τ c f) ((o.G.fam τ).clsρ c f) μ0 r0
      (u0+f.val*cw) top ∧ H2Q3SBnd ((o.G.fam τ).U f) (o.act τ c f) ((o.G.fam τ).clsρ c f))
    (hq : ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam τ).U f) (q f) μ0 r0 (qa0+f.val*qs) top)
    (hunit : ∀ f : Fin o.F, H2Q3SUnitLim ((o.G.fam τ).U f) lim (d+1) 2 ∧
      ws+h2Q3NUtestWs ((o.G.fam τ).U f).n ≤ lim.space ∧
      h2Q3NUtestWs ((o.G.fam τ).U f).n ≤ W)
    (hr0 : r0 ⊆ r) (hμ : ∀ z < top, μ z = μ0 z) (htop : top ≤ ws) (hts : ws ≤ lim.space)
    (hsz : u0+o.F*cw ≤ lim.space ∧ qa0+o.F*qs ≤ lim.space ∧ o.F ≤ lim.space ∧
      sb+o.F ≤ lim.space ∧ dsc+3+(o.F+o.F) ≤ lim.space)
    (hTu : ∀ f : Fin o.F, c4*(((o.smp τ c f (p f)).length+1)*(((o.G.fam τ).U f).n+1)*
      (((o.G.fam τ).U f).L+2)) ≤ Tu f.val)
    (hT : (∑ f ∈ Finset.range o.F, (Tu f+128))+40 ≤ T) :
    IMeets lim P ps d [(u0 : ℤ), qa0, sb, dsc, kp, ws, o.F, cw, qs] μ r T
      (fun ret μ' r' => (ret = 1 ↔ ∀ f, ∃ κf, kk f = some κf ∧
          h2Q3NUnitSel (o.act τ c f) ((o.G.fam τ).clsρ c f) (o.smp τ c f) (p f) (ω f) (q f) κf) ∧
        (ret = 0 ∨ ret = 1) ∧ SameOutside μ μ' ws W ∧ r ⊆ r') := by
  classical
  have hsw := hS.space_le
  have hcell : ∀ b, b < top → b < lim.space := fun b hb => by omega
  have hldc : ∀ {b : ℕ} {w : ℤ}, μ0 b = w → NsrCell r0 top b → NsrLd lim μ r ws W b w :=
    fun hm hc => ⟨(hμ _ hc.1).trans hm, hcell _ hc.1, hr0 hc.2, Or.inl (by have := hc.1; omega)⟩
  let Pf : ℕ → Prop := fun f => ∀ h : f < o.F, ∀ κ, kk ⟨f, h⟩ = some κ →
    h2Q3NUnitSel (o.act τ c ⟨f, h⟩) ((o.G.fam τ).clsρ c ⟨f, h⟩) (o.smp τ c ⟨f, h⟩) (p ⟨f, h⟩)
      (ω ⟨f, h⟩) (q ⟨f, h⟩) κ
  have key : ∀ f : Fin o.F, μ0 (kp+f.val+f.val) = nsrKx (kk f) := fun f => by
    have hs := nsr_flatMap_get (fun f => h2Q3NKeyW _ (kk f)) (fun f => nsr_keyW_len _ _) hkey f
    have h0 := hs 0 (by simp [nsr_keyW_len])
    have h1 := nsr_keyW_get0 (kk f)
    rw [List.getElem?_eq_getElem (by simp [nsr_keyW_len])] at h1
    simp only [Option.some.injEq] at h1
    rw [show kp+f.val+f.val = kp+f.val*2+0 by ring, h0]; exact h1
  have HH : NsrSlotH lim P d A.utest μ r u0 qa0 sb dsc kp ws o.F cw qs W
      (fun f => if h : f < o.F then nsrKx (kk ⟨f, h⟩) else 0)
      (fun f => if h : f < o.F then base ⟨f, h⟩ else 0)
      (fun f => if h : f < o.F then (p ⟨f, h⟩).val else 0)
      (fun f => if h : f < o.F then ptr ⟨f, h⟩ (p ⟨f, h⟩) else 0)
      (fun f => if h : f < o.F then (o.smp τ c ⟨f, h⟩ (p ⟨f, h⟩)).length else 0)
      (fun f => if h : f < o.F then (h2Q3WordCode (ω ⟨f, h⟩) : ℤ) else 0) Pf Tu := by
    refine ⟨hS, hd, fun f hf => ?_, fun f hf hx0 => ?_, hsz, fun f hf hx0 μ' r' hso hr => ?_⟩
    · simp only [dif_pos hf]
      exact hldc (key ⟨f, hf⟩) (by have := hkc (f+f) (by omega); rwa [← Nat.add_assoc] at this)
    · simp only [dif_pos hf] at hx0 ⊢
      obtain ⟨b1, b2⟩ := hbase ⟨f, hf⟩
      obtain ⟨d1, d2, d3, d4⟩ := hdsc ⟨f, hf⟩
      obtain ⟨s1, s2, s3, s4, s5⟩ := hptr ⟨f, hf⟩ (p ⟨f, hf⟩)
      have t0 := s1 0 (by simp)
      have t1 := s1 1 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at t0
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at t1
      have e1 : dsc+2+(f+f) = dsc+2+2*f := by ring
      have e2 : dsc+3+(f+f) = dsc+3+2*f := by ring
      have e3 : base ⟨f, hf⟩ + (p ⟨f, hf⟩).val + (p ⟨f, hf⟩).val = base ⟨f, hf⟩ + 2*(p ⟨f, hf⟩).val := by ring
      refine ⟨hldc b1 b2, ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact hldc d1 d3
      · rw [e2]; exact hldc d2 d4
      · rw [e3]; exact hldc t0 s2
      · rw [e3]; exact hldc t1 s3
    · simp only [dif_pos hf] at hx0 ⊢
      obtain ⟨κ, hκ⟩ : ∃ κ, kk ⟨f, hf⟩ = some κ := by
        cases hk : kk ⟨f, hf⟩ with
        | none => simp [nsrKx, hk] at hx0
        | some κ => exact ⟨κ, rfl⟩
      obtain ⟨hctxg, hbndg⟩ := hctx ⟨f, hf⟩
      obtain ⟨hlimg, hspg, hWg⟩ := hunit ⟨f, hf⟩
      obtain ⟨s1, s2, s3, s4, s5⟩ := hptr ⟨f, hf⟩ (p ⟨f, hf⟩)
      have hs := nsr_flatMap_get (fun f => h2Q3NKeyW _ (kk f)) (fun f => nsr_keyW_len _ _) hkey ⟨f, hf⟩
      have hks : Seg μ0 (kp+f*2) (h2Q3RawKeyWords _ κ) := by simpa [hκ, h2Q3NKeyW] using hs
      have hkin : H2Q3SIn r0 0 top (kp+f*2) 2 := by
        have c0 := hkc (f*2) (by omega)
        have c1 := hkc (f*2+1) (by omega)
        refine ⟨Nat.zero_le _, by have := c1.1; omega, fun i hi0 hi1 => ?_⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · simpa using c0.2
        · have := c1.2; push_cast at this; rw [← add_assoc] at this; simpa [add_assoc] using this
      have hu := nsr_hU_unit hspec hlimg hctxg hbndg (hq ⟨f, hf⟩) s4 s5 hks hkin (hpre ⟨f, hf⟩)
        (hfit ⟨f, hf⟩ κ hκ) htop hspg hWg hμ μ' r' hso (hr0.trans hr)
      rw [show kp+f+f = kp+f*2 by ring]
      refine hu.mono (hTu ⟨f, hf⟩) fun ret μ'' r'' ⟨h1, h2, h3, h4⟩ => ⟨?_, h2, h3, h4⟩
      refine h1.trans ⟨fun hu' h κ' hκ' => ?_, fun hP => hP hf κ hκ⟩
      have := Option.some.inj (hκ.symm.trans hκ')
      subst this; exact hu'
  have hm := nsr_slot_meets HH hP hT
  refine hm.mono le_rfl fun ret μ' r' ⟨h1, h2, h3, h4⟩ => ⟨h1.trans ⟨fun h f => ?_, fun h f hf => ?_⟩, h2, h3, h4⟩
  · have := h f.val f.isLt
    simp only [dif_pos f.isLt] at this
    obtain ⟨hx0, hPf⟩ := this
    cases hk : kk f with
    | none => simp [nsrKx, hk] at hx0
    | some κ => exact ⟨κ, rfl, hPf f.isLt κ hk⟩
  · obtain ⟨κ, hκ, hu⟩ := h ⟨f, hf⟩
    simp only [dif_pos hf]
    refine ⟨by simp [hκ, nsrKx], fun hf' κ' hκ' => ?_⟩
    have := Option.some.inj (hκ.symm.trans hκ')
    subst this; exact hu

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `keyloop` instance of one record

`nsr_kl_inst`: `keyloop` over the `keys` slots of a record, each slot discharged by
`nsr_slot_inst`. Result `nsr_kl_meets` with `Pk k ↔ ∀ f, ∃ κ, kk k f = some κ ∧ UnitSel`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_kl_inst {lim : Limits} {P : Program} {d pk as c4 : ℕ} {A : H2Q3NSAddr}
    (hspec : H2Q3NUtestSpec c4 A P) (hP : P[pk]? = some (nsrKlBody as)) (hPs : P[as]? = some (nsrSlotBody A.utest))
    {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, (o.act τ c f).Pre)
    (ω q : ∀ f, Word ((o.G.fam τ).U f).n)
    (kk : ℕ → ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)))
    (base : ∀ f : Fin o.F, ℕ) (ptr : ∀ f : Fin o.F, (o.act τ c f).Pre → ℕ)
    {μ r} {u0 qa0 sb dsc kp0 ws cw qs W top keys lo : ℕ} {Tu : ℕ → ℕ} {Pk : ℕ → Prop} {Ts : ℕ} {T : ℕ}
    (hS : Std lim) (hd : d+1 < lim.depth)
    (hfit : ∀ k < keys, ∀ f κ, kk k f = some κ →
      (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ)
    (hpre : ∀ f, (o.act τ c f).prefixIdx (q f) = some (p f))
    (hkey : ∀ k < keys, Seg μ (kp0+k*(o.F+o.F))
      ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk k f)))
    (hkc : ∀ k < keys, ∀ i < 2*o.F, NsrCell r top (kp0+k*(o.F+o.F)+i))
    (hPk : ∀ k < keys, Pk k ↔ ∀ f, ∃ κf, kk k f = some κf ∧
      h2Q3NUnitSel (o.act τ c f) ((o.G.fam τ).clsρ c f) (o.smp τ c f) (p f) (ω f) (q f) κf)
    (hdsc : ∀ f : Fin o.F, μ (dsc+2+2*f.val) = ((p f).val : ℤ) ∧
      μ (dsc+3+2*f.val) = (h2Q3WordCode (ω f) : ℤ) ∧ NsrCell r top (dsc+2+2*f.val) ∧
      NsrCell r top (dsc+3+2*f.val))
    (hbase : ∀ f : Fin o.F, μ (sb+f.val) = (base f : ℤ) ∧ NsrCell r top (sb+f.val))
    (hptr : ∀ (f : Fin o.F) (p' : (o.act τ c f).Pre),
      Seg μ (base f+2*p'.val) [(ptr f p' : ℤ), ((o.smp τ c f p').length : ℤ)] ∧
      NsrCell r top (base f+2*p'.val) ∧ NsrCell r top (base f+2*p'.val+1) ∧
      Seg μ (ptr f p') ((o.smp τ c f p').map fun w => (h2Q3WordCode w : ℤ)) ∧
      H2Q3SIn r 0 top (ptr f p') (o.smp τ c f p').length)
    (hctx : ∀ f : Fin o.F, H2Q3SCtxAt ((o.G.fam τ).U f) (o.act τ c f) ((o.G.fam τ).clsρ c f) μ r
      (u0+f.val*cw) top ∧ H2Q3SBnd ((o.G.fam τ).U f) (o.act τ c f) ((o.G.fam τ).clsρ c f))
    (hq : ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam τ).U f) (q f) μ r (qa0+f.val*qs) top)
    (hunit : ∀ f : Fin o.F, H2Q3SUnitLim ((o.G.fam τ).U f) lim (d+1+1) 2 ∧
      ws+h2Q3NUtestWs ((o.G.fam τ).U f).n ≤ lim.space ∧
      h2Q3NUtestWs ((o.G.fam τ).U f).n ≤ W)
    (htop : top ≤ ws) (hts : ws ≤ lim.space) (htl : top ≤ lo)
    (hsz : u0+o.F*cw ≤ lim.space ∧ qa0+o.F*qs ≤ lim.space ∧ o.F ≤ lim.space ∧
      sb+o.F ≤ lim.space ∧ dsc+3+(o.F+o.F) ≤ lim.space)
    (hkl : lo+keys ≤ lim.space ∧ kp0+keys*(o.F+o.F) ≤ lim.space ∧ keys ≤ lim.space ∧
      o.F+o.F ≤ lim.space)
    (hdisj : lo+keys ≤ ws ∨ ws+W ≤ lo)
    (hTu : ∀ f : Fin o.F, ∀ k < keys, c4*(((o.smp τ c f (p f)).length+1)*(((o.G.fam τ).U f).n+1)*
      (((o.G.fam τ).U f).L+2)) ≤ Tu f.val)
    (hTs : (∑ f ∈ Finset.range o.F, (Tu f+128))+40 ≤ Ts)
    (hT : keys*(Ts+108)+40 ≤ T) :
    IMeets lim P pk d [(u0 : ℤ), qa0, sb, dsc, kp0, ws, o.F, cw, qs, keys, lo] μ r T
      (fun ret μ' r' => ret = ((nsrSel Pk keys).length : ℤ) ∧
        (∀ (c' : ℕ) (h : c' < (nsrSel Pk keys).length), μ' (lo+c') = (((nsrSel Pk keys)[c'] : ℕ) : ℤ)) ∧
        SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk keys).length b) μ μ' ∧ r ⊆ r' ∧
        ∀ c' < (nsrSel Pk keys).length, ((lo+c' : ℕ) : ℤ) ∈ r') := by
  have HH : NsrKlH lim P d as μ r u0 qa0 sb dsc kp0 ws o.F cw qs keys lo W Pk (fun _ => Ts) := by
    refine ⟨hS, by omega, hkl, hdisj, fun k hk μ' r' hso hr => ?_⟩
    have hμ : ∀ z < top, μ' z = μ z := fun z hz => (hso z ⟨Or.inl (by omega), Or.inl (by omega)⟩)
    have hi := nsr_slot_inst (d := d+1) hspec hPs o τ c p ω q (kk k) base ptr hS hd (hfit k hk)
      hpre (hkey k hk) (hkc k hk) hdsc hbase hptr hctx hq hunit hr hμ htop hts hsz (Tu := Tu)
      (hTu · k hk) hTs
    exact hi.mono le_rfl fun ret μ'' r'' ⟨h1, h2, h3, h4⟩ => ⟨h1.trans (hPk k hk).symm, h2, h3, h4⟩
  have hT' : (∑ k ∈ Finset.range keys, ((fun _ => Ts) k+108))+40 ≤ T := by
    simp [Finset.sum_const]; omega
  exact nsr_kl_meets HH hP hT'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the data of one route record (pure)

`nsr_pkg`: for the record `s = (rl z)[t]` the class `c`, prefixes `p`, words `ω`, the loads of the
record and descriptor cells, the keys of each slot as `kk`, all in the forms the `ctxloop` and
`keyloop` instances take.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem nsr_geo {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ (e : o.D.I ≃ Fin (h2QSites x hp)) (geo : ℕ), H2MGeomAt o.G e mem live geo o.rd := by
  obtain ⟨-, -, -, ⟨-, ⟨-, ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hg⟩, -⟩, -⟩, -⟩ := h
  exact ⟨e, geo, hg⟩

/-- The facts of one route record. -/
structure NsrPkg {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    {ng : ℕ} (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ)
    (live : Set ℤ) (grp : ℕ) (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length) (fr : ℕ)
    (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
    (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) (keys dsc kp0 : ℕ)
    (kk : ℕ → ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f))) : Prop where
  valid : (o.G.fam (o.tau z)).ValidCls o.D.anchor c
  pre : ∀ f, (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some (p f)
  rkeys : mem (grp+5*((rl z).get t).val+2) = (keys : ℤ)
  rdsc : mem (grp+5*((rl z).get t).val+3) = (dsc : ℤ)
  rkp : mem (grp+5*((rl z).get t).val+4) = (kp0 : ℤ)
  dtau : mem dsc = ((o.tau z).val : ℤ)
  dcode : mem (dsc+1) = ((h2Q3ClsCode (o.G.fam (o.tau z)) c : ℕ) : ℤ)
  dp : ∀ f : Fin o.F, mem (dsc+2+2*f.val) = (((p f).val : ℕ) : ℤ)
  dw : ∀ f : Fin o.F, mem (dsc+3+2*f.val) = (h2Q3WordCode (ω f) : ℤ)
  din : H2Q3SIn live 0 fr dsc (2+2*o.F)
  kin : H2Q3SIn live 0 fr kp0 (keys*(2*o.F))
  fit : ∀ k < keys, ∀ f κ, kk k f = some κ →
    (o.act (o.tau z) c f).KeyFits ((o.G.fam (o.tau z)).clsρ c f) (p f) (ω f) κ
  seg : ∀ k < keys, Seg mem (kp0+k*(2*o.F)) ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk k f))
  cond : ∀ k < keys, h2Q3NSelCond o gd rl mem grp z t k ↔ ∀ f, ∃ κf, kk k f = some κf ∧
    h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) (o.smp (o.tau z) c f) (p f) (ω f)
      (o.G.qword (o.tau z) (o.D.query z) f) κf

theorem nsr_pkg {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (e : o.D.I ≃ Fin (h2QSites x hp)) {ng : ℕ} (gd : Fin ng → List ℤ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ) (live : Set ℤ) (geo fr' grp fr : ℕ)
    (hgeo : H2MGeomAt o.G e mem live geo fr') (hrec : H2Q3NRecAt o gd mem live grp fr)
    (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length) (hrte : h2Q3NRte o z (gd ((rl z).get t))) :
    ∃ (c : (o.G.fam (o.tau z)).Cls) (p : ∀ f, (o.act (o.tau z) c f).Pre)
      (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n) (keys dsc kp0 : ℕ)
      (kk : ℕ → ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f))),
      NsrPkg o gd rl mem live grp z t fr c p ω keys dsc kp0 kk := by
  classical
  obtain ⟨c, p, ω, keys, dsc, kp0, hv, hpre, hd, m2, m3, m4, hdseg, hdin, hkin, hk⟩ :=
    nsr_rec_slot o e gd rl mem live geo fr' grp fr hgeo hrec z t hrte
  choose! KK hfit hseg hcond using hk
  obtain ⟨d1, d2, d3⟩ := nsr_desc_read (hd ▸ hdseg)
  exact ⟨c, p, ω, keys, dsc, kp0, KK, ⟨hv, hpre, m2, m3, m4, d1, d2,
    fun f => by simpa using (d3 f).1, fun f => by simpa using (d3 f).2, hdin, hkin, hfit, hseg, hcond⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: pure data transfers for one record

`nsr_in_cell`, `nsr_smp_data` (the sample table of a class in the form `nsr_kl_inst` takes), and
the numeric facts `nsr_nc_bound`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_dense_cell {live : Set ℤ} {a l i : ℕ} (h : oracleLightDenseSpan live a l) (hi : i < l) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  simpa using this

theorem nsr_in_cell {live : Set ℤ} {lo hi a l i : ℕ} (h : H2Q3SIn live lo hi a l) (hi' : i < l) :
    NsrCell live hi (a+i) := ⟨by have := h.2.1; omega, nsr_dense_cell h.2.2 hi'⟩

/-- The sample table of class `c` of partition `τ`, at a memory agreeing with the record's below `top`. -/
theorem nsr_smp_data {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {mem μ : ℕ → ℤ} {live r : Set ℤ} {top : ℕ}
    (hS : H2Q3OSmpAt C o.G o.sel o.smp mem live o.NC o.smpT o.r₀)
    (hsame : ∀ z < top, μ z = mem z) (hr : live ⊆ r) (htop : o.r₀ ≤ top)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC) :
    ∃ (base : Fin o.F → ℕ) (ptr : ∀ f : Fin o.F, (o.act τ c f).Pre → ℕ),
      (∀ f : Fin o.F, μ (o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val) = (base f : ℤ) ∧
        NsrCell r top (o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val)) ∧
      ∀ (f : Fin o.F) (p' : (o.act τ c f).Pre),
        Seg μ (base f+2*p'.val) [(ptr f p' : ℤ), ((o.smp τ c f p').length : ℤ)] ∧
        NsrCell r top (base f+2*p'.val) ∧ NsrCell r top (base f+2*p'.val+1) ∧
        Seg μ (ptr f p') ((o.smp τ c f p').map fun w => (h2Q3WordCode w : ℤ)) ∧
        H2Q3SIn r 0 top (ptr f p') (o.smp τ c f p').length := by
  obtain ⟨hfr, hdense, hall⟩ := hS
  choose! base hbase hb1 hb2 hptr using fun f : Fin o.F => hall τ c hv f
  choose! ptr hseg hseg2 hpb hpd using fun (f : Fin o.F) (p' : (o.act τ c f).Pre) => hptr f p'
  refine ⟨base, ptr, fun f => ?_, fun f p' => ?_⟩
  · have hlt : (τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val < o.T*o.NC*o.F := by
      have h1 : τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c < o.T*o.NC := by
        have := τ.isLt
        nlinarith
      have h2 := f.isLt
      calc (τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+f.val < (τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)*o.F+o.F := by omega
        _ = ((τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) c)+1)*o.F := by ring
        _ ≤ (o.T*o.NC)*o.F := Nat.mul_le_mul_right _ h1
    have hd : oracleLightDenseSpan live (o.smpT : ℕ) (o.T*o.NC*o.F : ℕ) := by exact_mod_cast hdense
    refine ⟨by rw [hsame _ (by omega)]; exact hbase f, by omega, ?_⟩
    exact hr (by simpa [add_assoc] using nsr_dense_cell hd hlt)
  · have hp' : p'.val < (((o.G.fam τ).U f).catalog ((o.act τ c f).j)).length := p'.isLt
    have hb1' : base f+2*(((o.G.fam τ).U f).catalog ((o.act τ c f).j)).length ≤ o.r₀ := hb1 f
    have hb2' : oracleLightDenseSpan live (base f) (2*(((o.G.fam τ).U f).catalog ((o.act τ c f).j)).length) := hb2 f
    have hpb' : ptr f p'+(o.smp τ c f p').length ≤ o.r₀ := hpb f p'
    have hpd' := hpd f p'
    have hsg : Seg mem (base f+2*p'.val) [(ptr f p' : ℤ), ((o.smp τ c f p').length : ℤ)] := hseg f p'
    have hsg2 : Seg mem (ptr f p') ((o.smp τ c f p').map fun w => (h2Q3WordCode w : ℤ)) := hseg2 f p'
    have hdl : oracleLightDenseSpan live (base f) (2*(((o.G.fam τ).U f).catalog ((o.act τ c f).j)).length : ℕ) := by
      exact_mod_cast hb2'
    have hrt : ∀ z < top, μ z = mem z := hsame
    have hbt : base f+2*(((o.G.fam τ).U f).catalog ((o.act τ c f).j)).length ≤ top := by omega
    have hgt : ∀ i < 2, μ (base f+2*p'.val+i) = mem (base f+2*p'.val+i) := fun i hi => hsame _ (by omega)
    refine ⟨?_, ⟨by omega, hr (nsr_dense_cell hdl (i := 2*p'.val) (by omega))⟩,
      ⟨by omega, hr (by simpa [add_assoc] using nsr_dense_cell hdl (i := 2*p'.val+1) (by omega))⟩, ?_, ?_⟩
    · exact hsg.congr fun i hi => hsame _ (by simp at hi; omega)
    · exact hsg2.congr fun i hi => hsame _ (by simp at hi; omega)
    · exact ⟨by omega, by omega, h2q3_dense_mono hr (by exact_mod_cast hpd')⟩

/-- The numeric facts of the select objects. -/
theorem nsr_obj_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    0 < o.F ∧ 0 < o.T ∧ (∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) ∧ o.F ≤ h2QSites x hp ∧
    (∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax) ∧
    (∀ τ, o.NC*((o.G.fam τ).nmax+1) ≤ (x.n+h2QSites x hp+2)^2) ∧
    (∀ τ (c : (o.G.fam τ).Cls), h2Q3ClsCode (o.G.fam τ) c < o.NC) := by
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts o h
  have hNC := h.2.2.2.2.2.2.2.2
  have hn : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp := fun τ f => by
    rw [← hsum τ]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  refine ⟨hF, hT, hn, ?_, hLn, fun τ => ?_, fun τ c => ?_⟩
  · exact hcap.1
  · have hc2 := (hcap.2 τ).2
    rw [(hLn τ).1, (hLn τ).2] at hc2
    rw [(hLn τ).2]
    have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
    have hpow : o.nmax+1 ≤ o.NC := by
      rw [hNC]
      calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
    have hNC1 : o.NC ≤ x.n+h2QSites x hp+1 := by
      rw [hNC]
      calc (o.nmax+1)^(o.F*(o.L+1)) ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) :=
            Nat.le_mul_of_pos_left _ hT
        _ ≤ _ := hc2
    calc o.NC*(o.nmax+1) ≤ o.NC*o.NC := Nat.mul_le_mul_left _ hpow
      _ ≤ (x.n+h2QSites x hp+2)*(x.n+h2QSites x hp+2) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := (sq _).symm
  · have := h2q3s7c_clsCode_lt (o.G.fam τ) c
    rw [(hLn τ).1, (hLn τ).2] at this
    rw [hNC]; exact this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `ctxloop` instance of one record

`nsr_ctxloop_inst`: `ctxloop` over the units of the picked partition, each call discharged by the
samples `H2Q3SClassSpec` (its `ctx` half). The globals are raised to `top = us` (the end of the
digit buffer) by `h2q3s7c_globAt_frame`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_ctxW_eq (L : ℕ) : h2Q3SCtxW L = 3*L+14 := by unfold h2Q3SCtxW; ring

/-- The facts a context call leaves, for the unit `f`. -/
def NsrQc {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (us cw : ℕ) (f : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ h : f < o.F, H2Q3SCtxAt ((o.G.fam τ).U ⟨f, h⟩) (o.act τ c ⟨f, h⟩)
      ((o.G.fam τ).clsρ c ⟨f, h⟩) μ r (us+f*cw) (us+f*cw+h2Q3SCtxW (o.G.fam τ).L) ∧
    H2Q3SBnd ((o.G.fam τ).U ⟨f, h⟩) (o.act τ c ⟨f, h⟩) ((o.G.fam τ).clsρ c ⟨f, h⟩)

theorem nsr_Qc_stab {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) {us cw W sc : ℕ} (hcw : cw = h2Q3SCtxW (o.G.fam τ).L)
    (hus : us+o.F*cw ≤ sc) (f j : ℕ) (hfj : f < j) (hjF : j < o.F) (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ)
    (h : NsrQc o τ c us cw f μ1 r1)
    (hso : SameOn (fun b => Outside (us+j*cw) cw b ∧ Outside sc W b) μ1 μ2) (hr : r1 ⊆ r2) :
    NsrQc o τ c us cw f μ2 r2 := by
  intro hf
  obtain ⟨h1, h2⟩ := h hf
  have hj : (f+1)*cw ≤ j*cw := Nat.mul_le_mul_right _ hfj
  have hF : j*cw ≤ o.F*cw := Nat.mul_le_mul_right _ hjF.le
  refine ⟨nsr_ctxAt_frame h1 (fun z hz => hso z ⟨Or.inl ?_, Or.inl ?_⟩) hr le_rfl, h2⟩
  · rw [← hcw] at hz; nlinarith
  · rw [← hcw] at hz; nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `ctxloop` instance

`nsr_ctxloop_inst`: `ctxloop` over the units of a valid class `c`, each call discharged by the
`ctx` half of `H2Q3SClassSpec` (the digits and the globals are framed below `us`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_ctxloop_inst {lim : Limits} {P : Program} {d pc c7a : ℕ} {A : H2Q3NSAddr}
    {C : MixCert} (hcls : H2Q3SClassSpec C c7a A.toS P)
    (hP : P[pc]? = some (nsrCtxBody A.ctx))
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    {μ : ℕ → ℤ} {r : Set ℤ} {g dg us sc cw W : ℕ} {Tc : ℕ → ℕ} {T : ℕ}
    (hglob : H2Q3SGlobAt C o.G o.sel o.NC μ r g us)
    (hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC)
    (hdig : ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
      μ (dg+f.val*((o.G.fam τ).L+1)+e.val) =
        ((h2Q3ClsOf (o.G.fam τ) (h2Q3ClsCode (o.G.fam τ) c) f e : ℕ) : ℤ))
    (hdin : H2Q3SIn r 0 us dg (o.F*((o.G.fam τ).L+1)))
    (hS : Std lim) (hd : d < lim.depth) (hdp : d+1+4 ≤ lim.depth)
    (hw1 : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hn : ∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp)
    (hw3 : ((∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hcw : cw = h2Q3SCtxW (o.G.fam τ).L) (hus : us+o.F*cw ≤ sc)
    (hW : ∀ f, ((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+8 ≤ W) (hsc : sc+W ≤ lim.space)
    (hus2 : us ≤ lim.space) (hgs : g ≤ lim.space) (hτs : τ.val ≤ lim.space)
    (hcw2 : us+o.F*cw ≤ lim.space) (hF : o.F ≤ lim.space) (hcws : cw ≤ lim.space) (hdgs : dg ≤ lim.space)
    (hcodew : ((h2Q3ClsCode (o.G.fam τ) c : ℕ) : ℤ) ≤ lim.word)
    (hTc : ∀ f : Fin o.F, c7a*((o.F+1)*((o.G.fam τ).L+2)+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+2)^3) ≤ Tc f.val)
    (hT : (∑ f ∈ Finset.range o.F, (Tc f+40))+20 ≤ T) :
    IMeets lim P pc d [(g : ℤ), τ.val, (h2Q3ClsCode (o.G.fam τ) c : ℕ), dg, us, sc, o.F, cw] μ r T
      (fun _ μ' r' => SameOn (fun b => Outside us (o.F*cw) b ∧ Outside sc W b) μ μ' ∧ r ⊆ r' ∧
        ∀ f < o.F, NsrQc o τ c us cw f μ' r') := by
  classical
  have hcc := h2Q3S_clsOf_code_done (o.G.fam τ) c
  subst hcw
  set cw := h2Q3SCtxW (o.G.fam τ).L with hcwd
  refine nsr_ctxloop_meets hS hd hP hgs hτs hcodew hdgs (by omega) hcw2 hF hcws
    (Qc := fun f μ' r' => NsrQc o τ c us cw f μ' r') (Tc := Tc) (W := W) ?_ ?_ hT
  · intro f hf μ' r' hso hr
    have hμ : ∀ z < us, μ' z = μ z := fun z hz => hso z ⟨Or.inl (by omega), Or.inl (by omega)⟩
    have hjc : f*cw+cw ≤ o.F*cw := by nlinarith
    have hg' : H2Q3SGlobAt C o.G o.sel o.NC μ' r' g us := h2q3s7c_globAt_frame C hglob hμ hr le_rfl
    have hdg' : ∀ (f' : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
        μ' (dg+f'.val*((o.G.fam τ).L+1)+e.val) =
          ((h2Q3ClsOf (o.G.fam τ) (h2Q3ClsCode (o.G.fam τ) c) f' e : ℕ) : ℤ) := fun f' e => by
      rw [hμ _ (by have := hdin.2.1; have := f'.isLt; have := e.isLt; nlinarith)]; exact hdig f' e
    have hdi' : H2Q3SIn r' 0 us dg (o.F*((o.G.fam τ).L+1)) := h2q3s7c_in_mono hdin hr le_rfl
    have hF' : (⟨f, hf⟩ : Fin o.F).val = f := rfl
    obtain ⟨h1, h2⟩ := hcls lim (d+1) o.D o.hc o.G o.sel o.NC μ' r' g us τ (h2Q3ClsCode (o.G.fam τ) c) dg
      hg' (by omega) hcode hdg' hdi' hS hdp hw1 hw2 hn hw3
    have hv' : (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) (h2Q3ClsCode (o.G.fam τ) c)) := by
      rw [hcc]; exact hv
    have hi := h2 hv' ⟨f, hf⟩ (us+f*cw) sc (by omega) (by omega)
      (by have := hW ⟨f, hf⟩; omega)
    refine hi.mono (hTc ⟨f, hf⟩) fun ret μ'' r'' ⟨s1, s2, s3, s4⟩ => ⟨?_, s2, ?_⟩
    · intro z hz; exact s1 z ⟨hz.1, by
        rcases hz.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by have := hW ⟨f, hf⟩; omega)⟩
    · intro hf'
      rw [hcc] at s3 s4
      exact ⟨s3, s4⟩
  · intro f j hfj hj μ1 μ2 r1 r2 hq hso hr
    exact nsr_Qc_stab o τ c rfl hus f j hfj hj μ1 μ2 r1 r2 hq hso hr

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: definitions of the `rec` instance

`NsrRt`: the per-record fact `Rt` of the record loop; `nsr_ld0_of`: a load cell from the record's memory.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The selected list of the `t`-th route record of `z` at `a1`, `cnt` cells. -/
def NsrRt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    {ng : ℕ} (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ)
    (grp : ℕ) (z : Fin (h2QReqs x hp)) (t a1 cnt : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∃ sl : List ℕ, sl.length = cnt ∧ (∀ j < cnt, μ (a1+j) = ((sl.getD j 0 : ℕ) : ℤ)) ∧
    (∀ j < cnt, ((a1+j : ℕ) : ℤ) ∈ r) ∧ sl.Nodup ∧
    ∀ κ, κ ∈ sl ↔ ∃ ht : t < (rl z).length, h2Q3NSelCond o gd rl mem grp z ⟨t, ht⟩ κ

theorem nsr_rt_stab {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    {ng : ℕ} (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ)
    (grp : ℕ) (z : Fin (h2QReqs x hp)) (t a1 cnt : ℕ) (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ)
    (h : NsrRt o gd rl mem grp z t a1 cnt μ1 r1) (hso : SameOn (fun b => ¬ Outside a1 cnt b) μ1 μ2)
    (hr : r1 ⊆ r2) : NsrRt o gd rl mem grp z t a1 cnt μ2 r2 := by
  obtain ⟨sl, h1, h2, h3, h4, h5⟩ := h
  refine ⟨sl, h1, fun j hj => ?_, fun j hj => hr (h3 j hj), h4, h5⟩
  rw [hso (a1+j) (by simp [Outside]; omega)]; exact h2 j hj

theorem nsr_cell_mono {r : Set ℤ} {a a' b : ℕ} (h : NsrCell r a b) (ha : a ≤ a') : NsrCell r a' b :=
  ⟨by have := h.1; omega, h.2⟩

theorem nsr_cell_sub {live r : Set ℤ} {a a' b : ℕ} (h : NsrCell live a b) (hr : live ⊆ r) (ha : a ≤ a') :
    NsrCell r a' b := ⟨by have := h.1; omega, hr h.2⟩

theorem nsr_ld0_of {lim : Limits} {μ mem : ℕ → ℤ} {live r : Set ℤ} {top b w : ℕ}
    (hm : mem b = (w : ℤ)) (hc : NsrCell live top b) (hsame : ∀ z < top, μ z = mem z)
    (hr : live ⊆ r) (htop : top ≤ lim.space) : NsrLd0 lim μ r b w :=
  ⟨(hsame _ hc.1).trans hm, by have := hc.1; omega, hr hc.2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `cdig` and `ctxloop` stages of `rec`

`NsrPcd`, `NsrPcx` (the chained postconditions of `nsr_rec_meets`), `nsr_rec_cd`, `nsr_rec_cx`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- After `cdig`. -/
def NsrPcd {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (dg : ℕ)
    (μ1 : ℕ → ℤ) (r1 : Set ℤ) : Prop :=
  SameOutside μ0 μ1 dg (o.F*((o.G.fam τ).L+1)) ∧ r0 ⊆ r1 ∧
    H2Q3SIn r1 0 (dg+o.F*((o.G.fam τ).L+1)) dg (o.F*((o.G.fam τ).L+1)) ∧
    ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
      μ1 (dg+f.val*((o.G.fam τ).L+1)+e.val) =
        ((h2Q3ClsOf (o.G.fam τ) (h2Q3ClsCode (o.G.fam τ) c) f e : ℕ) : ℤ)

/-- After `ctxloop`. -/
def NsrPcx {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (dg us sc cw W : ℕ)
    (μ2 : ℕ → ℤ) (r2 : Set ℤ) : Prop :=
  ∃ (μ1 : ℕ → ℤ) (r1 : Set ℤ), NsrPcd o τ c μ0 r0 dg μ1 r1 ∧
    SameOn (fun b => Outside us (o.F*cw) b ∧ Outside sc W b) μ1 μ2 ∧ r1 ⊆ r2 ∧
    ∀ f < o.F, NsrQc o τ c us cw f μ2 r2

theorem nsr_rec_cd {lim : Limits} {P : Program} {d c1 : ℕ} {A : H2Q3NSAddr} {C : MixCert}
    (hcd : H2Q3NCdigSpec C c1 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) {mem μ : ℕ → ℤ} {live r : Set ℤ} {g top dg : ℕ}
    (hglob : H2Q3SGlobAt C o.G o.sel o.NC mem live g top)
    (hμ : ∀ y < top, μ y = mem y) (hr : live ⊆ r) (hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC)
    (htd : top ≤ dg) (hsp : dg+o.F*((o.G.fam τ).L+1) ≤ lim.space) (hS : Std lim)
    (hd : d+1+2 ≤ lim.depth) (hw : ((o.NC*((o.G.fam τ).nmax+1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ r1, r ⊆ r1 → IMeets lim P A.cdig (d+1) [(g : ℤ), (τ.val : ℤ), (h2Q3ClsCode (o.G.fam τ) c : ℕ), dg]
      μ r1 (c1*((o.F*((o.G.fam τ).L+1)+1)*((o.G.fam τ).nmax+2)))
      (fun _ μ1 r2 => NsrPcd o τ c μ r dg μ1 r2) := by
  intro r1 hr1
  have hg1 : H2Q3SGlobAt C o.G o.sel o.NC μ r1 g top :=
    h2q3s7c_globAt_frame C hglob hμ (hr.trans hr1) le_rfl
  have := hcd lim (d+1) o.D o.hc o.G o.sel o.NC μ r1 g top τ (h2Q3ClsCode (o.G.fam τ) c) dg hg1 hcode htd
    hsp hS hd hw
  exact this.mono le_rfl fun ret μ1 r2 ⟨h1, h2, h3, h4⟩ => ⟨h1, hr1.trans h2, h3, h4⟩

theorem nsr_rec_cx {lim : Limits} {P : Program} {d pc c7 : ℕ} {A : H2Q3NSAddr} {C : MixCert}
    (hcl : H2Q3SClassSpec C c7 A.toS P) (hP : P[pc]? = some (nsrCtxBody A.ctx))
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    {mem μ : ℕ → ℤ} {live r : Set ℤ} {g top dg us sc cw W : ℕ} {Tc : ℕ → ℕ}
    (hglob : H2Q3SGlobAt C o.G o.sel o.NC mem live g top)
    (hμ : ∀ y < top, μ y = mem y) (hr : live ⊆ r) (hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC)
    (htd : top ≤ dg) (hus : us = dg+o.F*((o.G.fam τ).L+1)) (hS : Std lim) (hd : d+1+1+4 ≤ lim.depth)
    (hw1 : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam τ).L : ℕ) : ℤ) ≤ lim.word)
    (hn : ∀ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp)
    (hw3 : ((∑ f : Fin o.F, (((o.G.fam τ).U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hcw : cw = 3*(o.G.fam τ).L+14) (hsc : sc = us+o.F*cw)
    (hW : ∀ f, ((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+8 ≤ W) (hscs : sc+W ≤ lim.space)
    (hgs : g ≤ lim.space) (hτs : τ.val ≤ lim.space) (hF : o.F ≤ lim.space) (hcws : cw ≤ lim.space)
    (hdgs : dg ≤ lim.space) (hcodew : ((h2Q3ClsCode (o.G.fam τ) c : ℕ) : ℤ) ≤ lim.word)
    (hTc : ∀ f : Fin o.F, c7*((o.F+1)*((o.G.fam τ).L+2)+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+2)^3) ≤ Tc f.val) :
    ∀ (μ1 : ℕ → ℤ) (r1 : Set ℤ), NsrPcd o τ c μ r dg μ1 r1 →
      IMeets lim P pc (d+1) [(g : ℤ), τ.val, (h2Q3ClsCode (o.G.fam τ) c : ℕ), dg, us, sc, o.F, cw] μ1 r1
        ((∑ f ∈ Finset.range o.F, (Tc f+40))+20)
        (fun _ μ2 r2 => NsrPcx o τ c μ r dg us sc cw W μ2 r2) := by
  intro μ1 r1 hPcd
  obtain ⟨h1, h2, h3, h4⟩ := hPcd
  have hcwE : cw = h2Q3SCtxW (o.G.fam τ).L := by rw [hcw, nsr_ctxW_eq]
  have hm1 : ∀ y < top, μ1 y = mem y := fun y hy =>
    (h1 y (Or.inl (by omega))).trans (hμ y hy)
  have hg1 : H2Q3SGlobAt C o.G o.sel o.NC μ1 r1 g us := h2q3s7c_globAt_frame C hglob hm1 (hr.trans h2) (by omega)
  have hi1 : H2Q3SIn r1 0 us dg (o.F*((o.G.fam τ).L+1)) := h2q3s7c_in_mono h3 subset_rfl (by omega)
  have := nsr_ctxloop_inst (d := d+1) (Tc := Tc) hcl hP o τ c hv hg1 hcode h4 hi1 hS (by omega) (by omega) hw1 hw2 hn hw3
    hcwE (by omega) hW hscs (by omega) hgs hτs (by omega) hF hcws hdgs hcodew hTc le_rfl
  exact this.mono le_rfl fun ret μ2 r2 ⟨a1, a2, a3⟩ => ⟨μ1, r1, ⟨h1, h2, h3, h4⟩, a1, a2, a3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `keyloop` stage of `rec`

`NsrPkl` (the postcondition of the chain) and `nsr_rec_kl` (`nsr_kl_inst` at the state after the contexts).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_unitWord_mono {n S : ℕ} (L : ℕ) (h : n ≤ S) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord S L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- After `keyloop`. -/
def NsrPkl {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c : (o.G.fam τ).Cls) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (dg us sc cw W ws Wk bf : ℕ)
    (Pk : ℕ → Prop) (keys : ℕ) (ret : ℤ) (μ3 : ℕ → ℤ) (r3 : Set ℤ) : Prop :=
  ∃ (μ2 : ℕ → ℤ) (r2 : Set ℤ), NsrPcx o τ c μ0 r0 dg us sc cw W μ2 r2 ∧
    ret = ((nsrSel Pk keys).length : ℤ) ∧
    (∀ (c' : ℕ) (h : c' < (nsrSel Pk keys).length), μ3 (bf+c') = (((nsrSel Pk keys)[c'] : ℕ) : ℤ)) ∧
    SameOn (fun b => Outside ws Wk b ∧ Outside bf (nsrSel Pk keys).length b) μ2 μ3 ∧ r2 ⊆ r3 ∧
    ∀ c' < (nsrSel Pk keys).length, ((bf+c' : ℕ) : ℤ) ∈ r3

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: `nsr_rec_kl`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_rec_kl {lim : Limits} {P : Program} {d b c4 : ℕ} {A : H2Q3NSAddr}
    (hut : H2Q3NUtestSpec c4 A P) (LP : NsrLibP A P b) {C : MixCert}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) {ng : ℕ}
    (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng)) {mem μ : ℕ → ℤ}
    {live r : Set ℤ} {grp fr top : ℕ} (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length)
    {c : (o.G.fam (o.tau z)).Cls} {p : ∀ f, (o.act (o.tau z) c f).Pre}
    {ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n} {keys dsc kp0 : ℕ}
    {kk : ℕ → ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f))}
    (PK : NsrPkg o gd rl mem live grp z t fr c p ω keys dsc kp0 kk)
    (hF0 : 0 < o.F) (hFS : o.F ≤ h2QSites x hp) (hnS : ∀ f, ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp)
    (hsmp : H2Q3OSmpAt C o.G o.sel o.smp mem live o.NC o.smpT o.r₀)
    (hlen : ∀ f p, (o.smp (o.tau z) c f p).length ≤ 5^((o.G.fam (o.tau z)).U f).n+
      5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n)
    (hcodeNC : h2Q3ClsCode (o.G.fam (o.tau z)) c < o.NC)
    (hr0 : o.r₀ ≤ top) (hfrt : fr ≤ top) (hμ : ∀ y < top, μ y = mem y) (hr : live ⊆ r)
    {dg us sc qa0 qs ws cw W : ℕ}
    (hqs : qs = 2*h2QSites x hp) (hcw : cw = 3*(o.G.fam (o.tau z)).L+14)
    (hW : W = h2QSites x hp+(o.G.fam (o.tau z)).L+8)
    (hdg : dg = qa0+o.F*qs) (hus : us = dg+o.F*((o.G.fam (o.tau z)).L+1)) (hsc : sc = us+o.F*cw)
    (hws : ws = sc+W) (htq : top ≤ qa0)
    (hqa : ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) μ r
      (qa0+f.val*qs) (qa0+f.val*qs+qs))
    (hend : ws+(qs*4+8)+keys ≤ lim.space)
    (hS : Std lim) (hd : d+1+1+1+2 ≤ lim.depth)
    (hUW : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word)
    {Tu : ℕ → ℕ}
    (hTu : ∀ f : Fin o.F, c4*((5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
      5^((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).L+2)) ≤ Tu f.val) :
    ∀ (μ2 : ℕ → ℤ) (r2 : Set ℤ), NsrPcx o (o.tau z) c μ r dg us sc cw W μ2 r2 →
      IMeets lim P (b+5) (d+1) [(us : ℤ), qa0, ((o.smpT+((o.tau z).val*o.NC+
        h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F : ℕ) : ℤ), dsc, kp0, ws, o.F, cw, qs, keys,
        ((ws+(qs*4+8) : ℕ) : ℤ)] μ2 r2
        (keys*((∑ f ∈ Finset.range o.F, (Tu f+128))+40+108)+40)
        (NsrPkl o (o.tau z) c μ r dg us sc cw W ws ((qs*4+8))
          (ws+(qs*4+8))
          (fun k => ∀ f, ∃ κf, kk k f = some κf ∧
            h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) (o.smp (o.tau z) c f)
              (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf) keys) := by
  intro μ2 r2 hPcx
  have hPc := hPcx
  obtain ⟨μ1, r1, ⟨h1, h2, h3, h4⟩, hs2, hr2, hQ⟩ := hPcx
  have hFq : qs ≤ o.F*qs := Nat.le_mul_of_pos_left _ hF0
  have hFc : cw ≤ o.F*cw := Nat.le_mul_of_pos_left _ hF0
  have hm2q : ∀ y < dg, μ2 y = μ y := fun y hy =>
    (hs2 y ⟨Or.inl (by omega), Or.inl (by omega)⟩).trans (h1 y (Or.inl hy))
  have hm2 : ∀ y < top, μ2 y = mem y := fun y hy => (hm2q y (by omega)).trans (hμ y hy)
  obtain ⟨base, ptr, hb, hp'⟩ := nsr_smp_data o hsmp hm2 (hr.trans (h2.trans hr2)) hr0 (o.tau z) c PK.valid hcodeNC
  have hcwE : h2Q3SCtxW (o.G.fam (o.tau z)).L = cw := by rw [hcw, nsr_ctxW_eq]
  have hfq : ∀ f : Fin o.F, qa0+f.val*qs+qs ≤ dg := fun f => by
    have := Nat.mul_le_mul_right qs (Nat.succ_le_of_lt f.isLt)
    rw [Nat.succ_mul] at this; omega
  have hfc : ∀ f : Fin o.F, us+f.val*cw+cw ≤ sc := fun f => by
    have := Nat.mul_le_mul_right cw (Nat.succ_le_of_lt f.isLt)
    rw [Nat.succ_mul] at this; omega
  have hkc0 : ∀ k < keys, ∀ i < 2*o.F, kp0+k*(2*o.F)+i < fr := fun k hk i hi => by
    have := PK.kin.2.1
    have h2 : (k+1)*(2*o.F) ≤ keys*(2*o.F) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at h2; omega
  have hcell : ∀ b, b < top → b < lim.space := fun b hb => by omega
  have hTs : (∑ f ∈ Finset.range o.F, (Tu f+128))+40 ≤ (∑ f ∈ Finset.range o.F, (Tu f+128))+40 := le_rfl
  have hctx : ∀ f : Fin o.F, H2Q3SCtxAt ((o.G.fam (o.tau z)).U f) (o.act (o.tau z) c f)
      ((o.G.fam (o.tau z)).clsρ c f) μ2 r2 (us+f.val*cw) sc ∧
      H2Q3SBnd ((o.G.fam (o.tau z)).U f) (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) := fun f => by
    obtain ⟨q1, q2⟩ := hQ f.val f.isLt f.isLt
    refine ⟨nsr_ctxAt_frame q1 (fun _ _ => rfl) subset_rfl ?_, q2⟩
    rw [hcwE]; exact hfc f
  have hq : ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) μ2 r2
      (qa0+f.val*qs) sc := fun f =>
    nsr_qAt_frame (hqa f) (fun y hy => hm2q y (by have := hfq f; omega)) (h2.trans hr2)
      (by have := hfq f; omega)
  have hFS' : o.F ≤ h2QSites x hp := hFS
  have hFcw1 : o.F ≤ o.F*cw := Nat.le_mul_of_pos_right _ (by omega)
  have hsbF : o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F+o.F ≤ top := by
    have := (hb ⟨o.F-1, by omega⟩).2.1
    simp only at this; omega
  have hflen : ∀ k, ((List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (kk k f)).length = 2*o.F := fun k => by
    simp [List.length_flatMap, nsr_keyW_len]; ring
  have hkin : ∀ k < keys, ∀ i < 2*o.F, NsrCell r2 sc (kp0+k*(o.F+o.F)+i) := fun k hk i hi => by
    have := nsr_in_cell PK.kin (i := k*(2*o.F)+i) (by
      have h2 : (k+1)*(2*o.F) ≤ keys*(2*o.F) := Nat.mul_le_mul_right _ hk
      rw [Nat.succ_mul] at h2; omega)
    rw [← two_mul]
    exact nsr_cell_sub (by simpa [add_assoc] using this) (h2.trans hr2 |> fun h => hr.trans h) (by omega)
  have hdsc : ∀ f : Fin o.F, μ2 (dsc+2+2*f.val) = ((p f).val : ℤ) ∧
      μ2 (dsc+3+2*f.val) = (h2Q3WordCode (ω f) : ℤ) ∧ NsrCell r2 sc (dsc+2+2*f.val) ∧
      NsrCell r2 sc (dsc+3+2*f.val) := fun f => by
    have hf := f.isLt
    have hdin := PK.din.2.1
    have c1 := nsr_in_cell PK.din (i := 2+2*f.val) (by omega)
    have c2 := nsr_in_cell PK.din (i := 3+2*f.val) (by omega)
    refine ⟨?_, ?_, nsr_cell_sub (by simpa [add_assoc] using c1) (hr.trans (h2.trans hr2)) (by omega),
      nsr_cell_sub (by simpa [add_assoc] using c2) (hr.trans (h2.trans hr2)) (by omega)⟩
    · rw [hm2 _ (by omega)]; simpa [add_assoc] using PK.dp f
    · rw [hm2 _ (by omega)]; simpa [add_assoc] using PK.dw f
  have hunit : ∀ f : Fin o.F, H2Q3SUnitLim ((o.G.fam (o.tau z)).U f) lim (d+1+1+1) 2 ∧
      ws+h2Q3NUtestWs ((o.G.fam (o.tau z)).U f).n ≤ lim.space ∧
      h2Q3NUtestWs ((o.G.fam (o.tau z)).U f).n ≤ (qs*4+8) := fun f => by
    have hn := hnS f
    have hLf : ((o.G.fam (o.tau z)).U f).L = (o.G.fam (o.tau z)).L := (o.G.fam (o.tau z)).hL f
    have hu : h2Q3NUtestWs ((o.G.fam (o.tau z)).U f).n ≤ (qs*4+8) := by
      unfold h2Q3NUtestWs; omega
    refine ⟨⟨hS, by omega, by rw [hLf]; exact le_trans (Nat.cast_le.mpr (nsr_unitWord_mono (o.G.fam (o.tau z)).L hn)) hUW⟩, by omega, hu⟩
  have hbase' : ∀ f : Fin o.F, μ2 (o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F+f.val)
      = (base f : ℤ) ∧ NsrCell r2 sc (o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F+f.val) :=
    fun f => ⟨(hb f).1, nsr_cell_mono (hb f).2 (by omega)⟩
  have hptr' : ∀ (f : Fin o.F) (p' : (o.act (o.tau z) c f).Pre),
      Seg μ2 (base f+2*p'.val) [(ptr f p' : ℤ), ((o.smp (o.tau z) c f p').length : ℤ)] ∧
      NsrCell r2 sc (base f+2*p'.val) ∧ NsrCell r2 sc (base f+2*p'.val+1) ∧
      Seg μ2 (ptr f p') ((o.smp (o.tau z) c f p').map fun w => (h2Q3WordCode w : ℤ)) ∧
      H2Q3SIn r2 0 sc (ptr f p') (o.smp (o.tau z) c f p').length := fun f p' => by
    obtain ⟨e1, e2, e3, e4, e5⟩ := hp' f p'
    exact ⟨e1, nsr_cell_mono e2 (by omega), nsr_cell_mono e3 (by omega), e4,
      h2q3s7c_in_mono e5 subset_rfl (by omega)⟩
  have hTu' : ∀ f : Fin o.F, ∀ k < keys, c4*(((o.smp (o.tau z) c f (p f)).length+1)*
      (((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).L+2)) ≤ Tu f.val := fun f k _ =>
    le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.succ_le_succ (hlen f (p f)))))) (hTu f)
  have hkq : keys*(o.F+o.F) = keys*(2*o.F) := by ring
  have hsz : us+o.F*cw ≤ lim.space ∧ qa0+o.F*qs ≤ lim.space ∧ o.F ≤ lim.space ∧
      o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F+o.F ≤ lim.space ∧
      dsc+3+(o.F+o.F) ≤ lim.space := by
    have hdin := PK.din.2.1
    have : qs ≥ 2 := by omega
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hkl' : ws+(qs*4+8)+keys ≤ lim.space ∧ kp0+keys*(o.F+o.F) ≤ lim.space ∧
      keys ≤ lim.space ∧ o.F+o.F ≤ lim.space := by
    have hkin' := PK.kin.2.1
    refine ⟨hend, by omega, by omega, by omega⟩
  have := nsr_kl_inst (d := d+1) (Tu := Tu) (Ts := (∑ f ∈ Finset.range o.F, (Tu f+128))+40)
    (T := keys*((∑ f ∈ Finset.range o.F, (Tu f+128))+40+108)+40)
    (u0 := us) (qa0 := qa0) (sb := o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F)
    (dsc := dsc) (kp0 := kp0) (ws := ws) (cw := cw) (qs := qs) (W := (qs*4+8))
    (top := sc) (keys := keys) (lo := ws+(qs*4+8))
    (Pk := fun k => ∀ f, ∃ κf, kk k f = some κf ∧
      h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) (o.smp (o.tau z) c f)
        (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf)
    hut LP.kl LP.slot o (o.tau z) c p ω (fun f => o.G.qword (o.tau z) (o.D.query z) f) kk
    (fun f => base f) (fun f p' => ptr f p') hS (by omega) PK.fit PK.pre
    (fun k hk => by
      rw [← two_mul]
      exact (PK.seg k hk).congr fun i hi => hm2 _ (by
        rw [hflen] at hi; exact lt_of_lt_of_le (by have := hkc0 k hk i hi; omega) hfrt))
    hkin (fun k hk => Iff.rfl) hdsc
    hbase' hptr' hctx hq hunit (by omega) (by omega) (by omega)
    hsz hkl'
    (Or.inr le_rfl) hTu' le_rfl le_rfl
  exact this.mono le_rfl fun ret μ3 r3 h => ⟨μ2, r2, hPc, h⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `rec` instance

`nsr_rec_inst`: one route record through `cdig`, `ctxloop` and `keyloop` (`nsr_rec_meets`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_rec_inst {lim : Limits} {P : Program} {d b : ℕ} {A : H2Q3NSAddr} {c1 c7 c4 : ℕ}
    (LP : NsrLibP A P b) {C : MixCert} (hcd : H2Q3NCdigSpec C c1 A P)
    (hcl : H2Q3SClassSpec C c7 A.toS P) (hut : H2Q3NUtestSpec c4 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) {ng : ℕ}
    (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng)) {mem μ : ℕ → ℤ}
    {live r : Set ℤ} {grp fr g top : ℕ} (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length)
    {c : (o.G.fam (o.tau z)).Cls} {p : ∀ f, (o.act (o.tau z) c f).Pre}
    {ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n} {keys dsc kp0 : ℕ}
    {kk : ℕ → ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f))}
    (PK : NsrPkg o gd rl mem live grp z t fr c p ω keys dsc kp0 kk)
    (hF0 : 0 < o.F) (hnS : ∀ f, ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp) (hFS : o.F ≤ h2QSites x hp)
    (hNCb : o.NC*((o.G.fam (o.tau z)).nmax+1) ≤ (x.n+h2QSites x hp+2)^2)
    (hcodeNC : h2Q3ClsCode (o.G.fam (o.tau z)) c < o.NC)
    (hsmp : H2Q3OSmpAt C o.G o.sel o.smp mem live o.NC o.smpT o.r₀)
    (hlen : ∀ f p, (o.smp (o.tau z) c f p).length ≤ 5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n)
    (hr0 : o.r₀ ≤ top) (hfrt : fr ≤ top)
    (hglob : H2Q3SGlobAt C o.G o.sel o.NC mem live g top)
    (hrc : ∀ i < 5, NsrCell live top (grp+5*((rl z).get t).val+i))
    (hμ : ∀ y < top, μ y = mem y) (hr : live ⊆ r)
    {rp dg us sc qa0 qs ws a1 cw W WS : ℕ}
    (hrp : rp = grp+5*((rl z).get t).val)
    (hqs : qs = 2*h2QSites x hp) (hcw : cw = 3*(o.G.fam (o.tau z)).L+14)
    (hW : W = h2QSites x hp+(o.G.fam (o.tau z)).L+8)
    (hdg : dg = qa0+o.F*qs) (hus : us = dg+o.F*((o.G.fam (o.tau z)).L+1)) (hsc : sc = us+o.F*cw)
    (hws : ws = sc+W)
    (hWS : o.F*((o.G.fam (o.tau z)).L+1)+o.F*cw+W+(qs*4+8)+keys ≤ WS)
    (hqa : ∀ f : Fin o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U f) (o.G.qword (o.tau z) (o.D.query z) f) μ r
      (qa0+f.val*qs) (qa0+f.val*qs+qs))
    (htq : top ≤ qa0) (hka : a1+keys ≤ qa0)
    (hend : ws+(qs*4+8)+keys ≤ lim.space)
    (hS : Std lim) (hd : d+6 ≤ lim.depth)
    (hw5 : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word))
    {Tc Tu : ℕ → ℕ}
    (hTc : ∀ f : Fin o.F, c7*((o.F+1)*((o.G.fam (o.tau z)).L+2)+(((o.G.fam (o.tau z)).U f).n+
      ((o.G.fam (o.tau z)).U f).L+2)^3) ≤ Tc f.val)
    (hTu : ∀ f : Fin o.F, c4*((5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
      5^((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).n+1)*(((o.G.fam (o.tau z)).U f).L+2)) ≤ Tu f.val)
    {T : ℕ}
    (hT : c1*((o.F*((o.G.fam (o.tau z)).L+1)+1)*((o.G.fam (o.tau z)).nmax+2)) +
      ((∑ f ∈ Finset.range o.F, (Tc f+40))+20) +
      (keys*((∑ f ∈ Finset.range o.F, (Tu f+128))+40+108)+40) + 40*keys+300 ≤ T) :
    IMeets lim P (b+2) d [(g : ℤ), o.smpT, rp, dg, us, sc, qa0, qs, ws, a1] μ r T
      (fun ret μ'' r'' => ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ keys ∧
        NsrRt o gd rl mem grp z t.val a1 cnt μ'' r'' ∧
        SameOn (fun y => Outside dg WS y ∧ Outside a1 cnt y) μ μ'' ∧ r ⊆ r'') := by
  classical
  subst hrp hcw
  have hsw := hS.space_le
  have hglobO := hglob
  obtain ⟨Lg, nmaxg, unitTab, nTab, cat, polTab, hgseg, hgin, hLn, hNC, -⟩ := hglob
  have hLg : (o.G.fam (o.tau z)).L = Lg := (hLn (o.tau z)).1
  have gv : ∀ i (w : ℤ), [(o.T : ℤ), (o.F : ℤ), (Lg : ℤ), (nmaxg : ℤ), (o.NC : ℤ), (unitTab : ℤ),
      (nTab : ℤ), (cat : ℤ), (polTab : ℤ), (o.D.anchor : ℤ)][i]? = some w → mem (g+i) = w :=
    fun i w h => H2q3s5E.seg_get hgseg h
  have htopS : top ≤ lim.space := by omega
  have lF : NsrLd0 lim μ r (g+1) o.F := nsr_ld0_of (gv 1 _ rfl) (nsr_in_cell hgin (i := 1) (by norm_num)) hμ hr htopS
  have lL : NsrLd0 lim μ r (g+2) (o.G.fam (o.tau z)).L := by
    rw [hLg]; exact nsr_ld0_of (gv 2 _ rfl) (nsr_in_cell hgin (i := 2) (by norm_num)) hμ hr htopS
  have lN : NsrLd0 lim μ r (g+4) o.NC := nsr_ld0_of (gv 4 _ rfl) (nsr_in_cell hgin (i := 4) (by norm_num)) hμ hr htopS
  have lk : NsrLd0 lim μ r (grp+5*((rl z).get t).val+2) keys :=
    nsr_ld0_of PK.rkeys (by simpa [add_assoc] using hrc 2 (by norm_num)) hμ hr htopS
  have lD : NsrLd0 lim μ r (grp+5*((rl z).get t).val+3) dsc :=
    nsr_ld0_of PK.rdsc (by simpa [add_assoc] using hrc 3 (by norm_num)) hμ hr htopS
  have lP : NsrLd0 lim μ r (grp+5*((rl z).get t).val+4) kp0 :=
    nsr_ld0_of PK.rkp (by simpa [add_assoc] using hrc 4 (by norm_num)) hμ hr htopS
  have lt' : NsrLd0 lim μ r dsc (o.tau z).val := nsr_ld0_of PK.dtau (nsr_cell_mono (by simpa using nsr_in_cell PK.din (i := 0) (by omega)) hfrt) hμ hr htopS
  have lc' : NsrLd0 lim μ r (dsc+1) (h2Q3ClsCode (o.G.fam (o.tau z)) c) :=
    nsr_ld0_of PK.dcode (nsr_cell_mono (nsr_in_cell PK.din (i := 1) (by omega)) hfrt) hμ hr htopS
  have hFq : qs ≤ o.F*qs := Nat.le_mul_of_pos_left _ hF0
  have hFc : (3*(o.G.fam (o.tau z)).L+14) ≤ o.F*(3*(o.G.fam (o.tau z)).L+14) := Nat.le_mul_of_pos_left _ hF0
  have hτT : (o.tau z).val < o.T := (o.tau z).isLt
  have hNC1 : 0 < o.NC := lt_of_le_of_lt (Nat.zero_le _) hcodeNC
  have hTNC : o.T*o.NC ≤ o.T*o.NC*o.F := Nat.le_mul_of_pos_right _ hF0
  have hsm1 := hsmp.1
  have hTT : o.T ≤ o.T*o.NC := Nat.le_mul_of_pos_right _ hNC1
  have hg10 := hgin.2.1
  have hcT : (o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c < o.T*o.NC := by
    have := Nat.mul_le_mul_right o.NC (Nat.succ_le_of_lt hτT)
    rw [Nat.succ_mul] at this; omega
  have hcF : ((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F ≤ o.T*o.NC*o.F :=
    Nat.mul_le_mul_right _ hcT.le
  have hsb : o.smpT+((o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c)*o.F ≤ lim.space := by omega
  have hτ : (o.tau z).val*o.NC+h2Q3ClsCode (o.G.fam (o.tau z)) c ≤ lim.space := by omega
  have hτ2 : (o.tau z).val*o.NC ≤ lim.space := by omega
  have hwNC : ((o.NC*((o.G.fam (o.tau z)).nmax+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hNCb) hw3
  have hUW1 : ((h2Q3SUnitWord (h2QSites x hp) (o.G.fam (o.tau z)).L : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left _ (by unfold h2Q3SOwnW; omega)) hw2
  have hSn0 : ∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) ≤ (x.n+h2QSites x hp+2)^2 :=
    calc ∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) ≤ ∑ f : Fin o.F, (h2QSites x hp+1) :=
          Finset.sum_le_sum fun f _ => by have := hnS f; omega
      _ = o.F*(h2QSites x hp+1) := by simp
      _ ≤ (h2QSites x hp+1)*(h2QSites x hp+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (x.n+h2QSites x hp+2)^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hSn : ((∑ f : Fin o.F, (((o.G.fam (o.tau z)).U f).n+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.mpr hSn0) hw3
  have hcodeW0 : h2Q3ClsCode (o.G.fam (o.tau z)) c ≤ o.NC*((o.G.fam (o.tau z)).nmax+1) :=
    le_trans hcodeNC.le (Nat.le_mul_of_pos_right _ (by omega))
  have hcodeW : ((h2Q3ClsCode (o.G.fam (o.tau z)) c : ℕ) : ℤ) ≤ lim.word :=
    le_trans (Nat.cast_le.mpr hcodeW0) hwNC
  have htd : top ≤ dg := by omega
  have hsp : dg+o.F*((o.G.fam (o.tau z)).L+1) ≤ lim.space := by omega
  have hcd' := nsr_rec_cd hcd o (o.tau z) c hglobO hμ hr hcodeNC htd hsp hS
    (by omega) hwNC (d := d)
  have hcx' := nsr_rec_cx (d := d) (pc := b+3) (Tc := Tc) (W := W) (sc := sc) (us := us) (dg := dg) hcl LP.ctx o (o.tau z) c PK.valid hglobO hμ hr
    hcodeNC htd hus hS (by omega) hUW1 hw2 hnS hSn rfl hsc (fun f => by have := hnS f; have := (o.G.fam (o.tau z)).hL f; omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hcodeW hTc
  have hkl' := nsr_rec_kl (d := d) (Tu := Tu) hut LP o gd rl z t PK hF0 hFS hnS hsmp hlen hcodeNC hr0 hfrt hμ hr
    hqs rfl hW hdg hus hsc hws htq hqa hend hS (by omega) hUW1 hTu
  let Pk : ℕ → Prop := (fun k => ∀ f, ∃ κf, kk k f = some κf ∧
        h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) (o.smp (o.tau z) c f)
          (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf)
  have hL3 : 3*(o.G.fam (o.tau z)).L+14 ≤ lim.space := by omega
  have hrp0 : grp+5*((rl z).get t).val ≤ lim.space := by
    have := (hrc 0 (by norm_num)).1; omega
  have hI := nsr_rec_meets (d := d) (acd := A.cdig) (acx := b+3) (akl := b+5) (pr := b+2)
    (Pcd := fun μ1 r1 => NsrPcd o (o.tau z) c μ r dg μ1 r1)
    (Pcx := fun μ2 r2 => NsrPcx o (o.tau z) c μ r dg us sc (3*(o.G.fam (o.tau z)).L+14) W μ2 r2)
    (Pkl := NsrPkl o (o.tau z) c μ r dg us sc (3*(o.G.fam (o.tau z)).L+14) W ws (qs*4+8) (ws+(qs*4+8))
      Pk keys)
    hS (by omega) LP.rcd lF lL lN lk lD lP lt' lc' hL3 hsb hτ hτ2 ⟨by omega, by omega, hrp0⟩
    hcd' hcx' hkl' (by omega)
    (fun ret μ3 r3 h => by
      obtain ⟨μ2, r2, -, hret, -, -, -, hlive⟩ := h
      have hle := nsrSel_len_le Pk keys
      have hq1 : qa0 ≤ ws := by omega
      have hq2 : a1 + (nsrSel Pk keys).length ≤ ws+(qs*4+8) := by omega
      have hq3 : ws+(qs*4+8)+(nsrSel Pk keys).length ≤ lim.space := by omega
      refine ⟨(nsrSel Pk keys).length, hret, hle, hq2, hq3, fun j hj => hlive j hj⟩)
    hT
  refine hI.mono le_rfl fun ret μ' r' hpost => ?_
  obtain ⟨μ3, r3, cnt, hPkl, hret, hcp, hout, hr3', hlv⟩ := hpost
  obtain ⟨μ2, r2, hPcx, hret2, hlist, hso3, hr23, hlive⟩ := hPkl
  obtain ⟨μ1, r1, ⟨h1, h2, h3, h4⟩, hs2, hr12, hQ⟩ := hPcx
  have hcl : cnt = (nsrSel Pk keys).length := by
    have : (cnt : ℤ) = ((nsrSel Pk keys).length : ℤ) := hret.symm.trans hret2
    exact_mod_cast this
  have hle := nsrSel_len_le Pk keys
  refine ⟨cnt, hret, by omega, ?_, ?_, h2.trans (hr12.trans (hr23.trans hr3'))⟩
  · refine ⟨nsrSel Pk keys, hcl.symm, fun j hj => ?_, fun j hj => hlv j hj, ?_, fun κ => ?_⟩
    · have hj' : j < (nsrSel Pk keys).length := by omega
      rw [hcp j hj, hlist j hj', List.getD_eq_getElem _ _ hj']
    · exact List.nodup_range.filter _
    · have hmem : κ ∈ nsrSel Pk keys ↔ κ < keys ∧ Pk κ := by
        simp [nsrSel, List.mem_filter, List.mem_range, Pk]
      rw [hmem]
      constructor
      · rintro ⟨hk, hP⟩
        exact ⟨t.isLt, (PK.cond κ hk).2 hP⟩
      · rintro ⟨ht, hc⟩
        have hk : κ < keys := by
          obtain ⟨β, kp, -, -, -, hlt, -⟩ := hc
          rw [PK.rkeys] at hlt; exact_mod_cast hlt
        exact ⟨hk, (PK.cond κ hk).1 hc⟩
  · intro y hy
    obtain ⟨hy1, hy2⟩ := hy
    have hlen' : cnt ≤ keys := by omega
    have e1 : μ' y = μ3 y := hout y hy2
    have e2 : μ3 y = μ2 y := hso3 y ⟨by unfold Outside at hy1 ⊢; omega, by unfold Outside at hy1 hy2 ⊢; omega⟩
    have e3 : μ2 y = μ1 y := hs2 y ⟨by unfold Outside at hy1 ⊢; omega, by unfold Outside at hy1 ⊢; omega⟩
    have e4 : μ1 y = μ y := h1 y (by unfold Outside at hy1 ⊢; omega)
    rw [e1, e2, e3, e4]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: frames and the row-level loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The unit query data persists when its own cells are unchanged. -/
theorem nsr_qAt_frame2 {U : UnitSpec} {q : Word U.n} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {qa top : ℕ}
    (h : H2Q3NQAt U q μ r qa top) (hSame : ∀ z, qa ≤ z → z < qa+2*U.n → μ' z = μ z) (hr : r ⊆ r') :
    H2Q3NQAt U q μ' r' qa top := by
  obtain ⟨i1, h2, h3⟩ := h
  refine ⟨h2q3s7c_in_mono i1 hr le_rfl, fun j => ?_, fun j d => ?_⟩
  · rw [hSame _ (by omega) (by have := j.isLt; omega)]; exact h2 j
  · rw [hSame _ (by omega) (by have := j.isLt; omega)]; exact h3 j d

theorem nsr_row_loads {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NKObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (z : Fin (h2QReqs x hp)) {g top : ℕ}
    (hfrg : k.fr₁ ≤ g) (hgs : g ≤ lim.space) :
    ∃ dd : ℕ, NsrLd0 lim mem live (k.r₁+1) k.o.r₀ ∧ NsrLd0 lim mem live (k.r₁+4) k.rOff ∧
      NsrLd0 lim mem live (k.r₁+5) k.grp ∧ NsrLd0 lim mem live (k.o.r₀+1) k.o.rd ∧
      NsrLd0 lim mem live (k.o.rd+2) dd ∧ NsrLd0 lim mem live dd (h2QSites x hp) ∧
      NsrLd0 lim mem live (k.o.r₀+6) k.o.smpT ∧
      NsrLd0 lim mem live (k.rOff+(z.val+z.val)) (k.rPtr z) ∧
      NsrLd0 lim mem live (k.rOff+(z.val+z.val)+1) (k.rl z).length := by
  obtain ⟨ho, hfr0, hs1, hd1, hr1b, -, -, -, -, hrOff, hrl, -, -, -⟩ := hRec
  have c1 : ∀ i < 6, NsrCell live g (k.r₁+i) := fun i hi =>
    nsr_in_cell (show H2Q3SIn live 0 g k.r₁ 6 from ⟨Nat.zero_le _, by omega, by exact_mod_cast hd1⟩) (i := i) hi
  obtain ⟨h7, hd7, hr7, hbase, -⟩ := ho
  have hfrd : k.o.frd ≤ k.o.r₀ := hbase.1
  obtain ⟨-, hD, -, -, -⟩ := hbase
  obtain ⟨-, hNat, -, -, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, hsr, hdr, hfra, hrf, -, hDN, -⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hsd, hdd, hdf, -⟩ := hDN
  have c0 : ∀ i < 7, NsrCell live g (k.o.r₀+i) := fun i hi =>
    nsr_in_cell (show H2Q3SIn live 0 g k.o.r₀ 7 from ⟨Nat.zero_le _, by omega, by exact_mod_cast hd7⟩) (i := i) hi
  have c2 : ∀ i < 4, NsrCell live g (k.o.rd+i) := fun i hi =>
    nsr_in_cell (show H2Q3SIn live 0 g k.o.rd 4 from ⟨Nat.zero_le _, by omega, by exact_mod_cast hdr⟩) (i := i) hi
  have c3 : NsrCell live g dsc := by
    simpa using nsr_in_cell (show H2Q3SIn live 0 g dsc 9 from ⟨Nat.zero_le _, by omega, by exact_mod_cast hdd⟩) (i := 0) (by omega)
  have sg := fun {l : List ℤ} {a : ℕ} (hs : Seg mem a l) (i : ℕ) (w : ℤ) (h : l[i]? = some w) =>
    H2q3s5E.seg_get hs h
  have hz := hrl z
  have c4 : ∀ i < 2, NsrCell live g (k.rOff+2*z.val+i) := fun i hi =>
    by simpa [add_assoc] using nsr_cell_mono (nsr_in_cell hrOff (i := 2*z.val+i) (by have := z.isLt; omega)) (by have := hrOff.2.1; omega)
  refine ⟨dsc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact nsr_ld0_of (sg hs1 1 _ rfl) (c1 1 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg hs1 4 _ rfl) (c1 4 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg hs1 5 _ rfl) (c1 5 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg h7 1 _ rfl) (c0 1 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg hsr 2 _ rfl) (c2 2 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg hsd 0 _ rfl) c3 (fun _ _ => rfl) subset_rfl hgs
  · exact nsr_ld0_of (sg h7 6 _ rfl) (c0 6 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · have := sg hz.1 0 _ rfl
    exact nsr_ld0_of (by simpa [two_mul] using this) (by simpa [two_mul] using c4 0 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  · have := sg hz.1 1 _ rfl
    exact nsr_ld0_of (by simpa [two_mul, add_assoc] using this) (by simpa [two_mul, add_assoc] using c4 1 (by norm_num)) (fun _ _ => rfl) subset_rfl hgs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the keys record persists

`nsr_krec_frame`: `k.Rec` persists when the memory below `k.fr₁` is unchanged and the live set grows.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_flatten_len (kl : List (List ℤ)) (w : ℕ) (h : ∀ kw ∈ kl, kw.length = w) :
    kl.flatten.length = kl.length*w := by
  induction kl with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [ih (fun kw hk => h kw (by simp [hk])), h a (by simp)]
    ring

theorem nsr_recAt_frame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {ng : ℕ} (gd : Fin ng → List ℤ) {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {grp fr : ℕ} (h : H2Q3NRecAt o gd mem live grp fr) (hgl : ∀ s, (gd s).length = 3+2*o.F)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') : H2Q3NRecAt o gd mem' live' grp fr := by
  obtain ⟨hin, hs⟩ := h
  refine ⟨h2q3s7c_in_mono hin hLive le_rfl, fun s => ?_⟩
  obtain ⟨t, τ, c, p, ω, keys, dp, kp, kl, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs s
  have hsl : s.val < ng := s.isLt
  have hg5 : grp+5*s.val+5 ≤ fr := by
    have := hin.2.1
    have h2 : (s.val+1)*5 ≤ ng*5 := Nat.mul_le_mul_right _ hsl
    rw [Nat.succ_mul] at h2; omega
  have hkw : ∀ kw ∈ kl, kw.length = 2*o.F := fun kw hkw => by
    obtain ⟨k, -, rfl⟩ := (h8 kw).1 hkw
    exact nsr_keyflat_len _ fun f => nsr_keyW_len _ _
  have hfl : kl.flatten.length = keys*(2*o.F) := by rw [nsr_flatten_len kl _ hkw, h4]
  have hdl : ((gd s).eraseIdx 2).length = 2+2*o.F := by
    rw [List.length_eraseIdx_of_lt (by have := hgl s; omega), hgl s]; omega
  refine ⟨t, τ, c, p, ω, keys, dp, kp, kl, hd, h1.congr fun i hi => hSame _ (by simp at hi; omega),
    h2.congr fun i hi => hSame _ (by rw [hdl] at hi; have := h3.2.1; omega),
    h2q3s7c_in_mono h3 hLive le_rfl, h4, h5,
    h6.congr fun i hi => hSame _ (by rw [hfl] at hi; have := h7.2.1; omega),
    h2q3s7c_in_mono h7 hLive le_rfl, h8⟩

theorem nsr_krec_frame {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hSame : ∀ z < k.fr₁, mem' z = mem z) (hLive : live ⊆ live') :
    k.Rec Q Nb M ε ps lim hn source plan b hb mem' live' := by
  obtain ⟨hRo, hr0, hSeg, hDense, hr1, hSIn, hgdS, hgdL, hgdO, hrIn, hrz, hsur, hsum, hrec⟩ := h
  have hRo' := h2q3ngk_rec_frame k.o hRo (fun z hz => hSame z (by omega)) hLive
  refine ⟨hRo', hr0, hSeg.congr fun i hi => hSame _ (by simp at hi; omega),
    h2q3_dense_mono hLive hDense, hr1, h2q3s7c_in_mono hSIn hLive le_rfl, fun s => ?_, hgdL,
    hgdO, h2q3s7c_in_mono hrIn hLive le_rfl, fun z => ?_, hsur, hsum,
    nsr_recAt_frame k.o k.gd hrec hgdL (fun z hz => hSame z (by omega)) hLive⟩
  · refine (hgdS s).congr fun i hi => hSame _ ?_
    have h1 := hSIn.2.1
    have h2 : (s.val+1)*(3+2*k.o.F) ≤ k.ng*(3+2*k.o.F) := Nat.mul_le_mul_right _ s.isLt
    have h3 := hgdL s
    rw [Nat.succ_mul] at h2
    omega
  · obtain ⟨z1, z2, z3, z4, z5⟩ := hrz z
    have hz := hrIn.2.1
    have hz3 := z3.2.1
    have hz0 : z.val < h2QReqs x hp := z.isLt
    have hz2 : (z.val+1)*2 ≤ h2QReqs x hp*2 := Nat.mul_le_mul_right _ hz0
    rw [Nat.succ_mul] at hz2
    refine ⟨z1.congr fun i hi => hSame _ ?_, z2.congr fun i hi => hSame _ ?_,
      h2q3s7c_in_mono z3 hLive le_rfl, z4, z5⟩
    · simp at hi; omega
    · simp at hi; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the time of one record, in terms of the work

`nsr_rec_time`: the explicit time of `nsr_rec_inst` is at most `C·(CtxW + keys·ScanW + 1)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem nsr_rec_time {c1 c7 c4 F L nmax S keys CtxW ScanW : ℕ} {Tc Tu : ℕ → ℕ}
    (hF : 0 < F) (hC1 : (F*(L+1)+1)*(nmax+2) ≤ CtxW)
    (hC2 : (F+1)*((F+1)*(L+2)+(S+L+2)^3) ≤ CtxW)
    (hTc : ∀ f < F, Tc f ≤ c7*((F+1)*(L+2)+(S+L+2)^3))
    (hTu : ∑ f ∈ Finset.range F, Tu f ≤ c4*ScanW) (hSc : F+1 ≤ ScanW) :
    c1*((F*(L+1)+1)*(nmax+2)) + ((∑ f ∈ Finset.range F, (Tc f+40))+20) +
      (keys*((∑ f ∈ Finset.range F, (Tu f+128))+40+108)+40) + 40*keys+300 ≤
      (c1+c7+c4+600)*(CtxW+keys*ScanW+1) := by
  set A0 := (F+1)*(L+2)+(S+L+2)^3 with hA0
  have hA1 : 1 ≤ A0 := by
    have : 1 ≤ (S+L+2)^3 := Nat.one_le_pow _ _ (by omega)
    omega
  have h1 : ∑ f ∈ Finset.range F, (Tc f+40) ≤ F*(c7*A0+40) := by
    calc ∑ f ∈ Finset.range F, (Tc f+40) ≤ ∑ f ∈ Finset.range F, (c7*A0+40) :=
          Finset.sum_le_sum fun f hf => by have := hTc f (Finset.mem_range.mp hf); omega
      _ = F*(c7*A0+40) := by simp
  have h2 : ∑ f ∈ Finset.range F, (Tu f+128) ≤ c4*ScanW+128*F := by
    rw [Finset.sum_add_distrib]; simp; omega
  have hCt : (F+1) ≤ CtxW := le_trans (Nat.le_mul_of_pos_right _ hA1) hC2
  have hFA : F*A0 ≤ CtxW := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ F)) hC2
  have hk1 : keys*(F+1) ≤ keys*ScanW := Nat.mul_le_mul_left _ hSc
  have e1 : c1*((F*(L+1)+1)*(nmax+2)) ≤ c1*CtxW := Nat.mul_le_mul_left _ hC1
  have e2 : F*(c7*A0+40) ≤ c7*CtxW+40*CtxW := by
    have : F*(c7*A0+40) = c7*(F*A0)+40*F := by ring
    have h3 : c7*(F*A0) ≤ c7*CtxW := Nat.mul_le_mul_left _ hFA
    omega
  have e3 : keys*((∑ f ∈ Finset.range F, (Tu f+128))+40+108) ≤ keys*(c4*ScanW+128*F+148) :=
    Nat.mul_le_mul_left _ (by omega)
  have e4 : keys*(c4*ScanW+128*F+148) ≤ c4*(keys*ScanW)+276*(keys*ScanW) := by
    have h5 : keys*F ≤ keys*ScanW := le_trans (Nat.mul_le_mul_left _ (Nat.le_succ F)) hk1
    have h6 : keys ≤ keys*ScanW := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hk1
    calc keys*(c4*ScanW+128*F+148) = c4*(keys*ScanW)+128*(keys*F)+148*keys := by ring
      _ ≤ c4*(keys*ScanW)+276*(keys*ScanW) := by omega
  have e5 : keys ≤ keys*ScanW := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hk1
  have hX : 0 ≤ keys*ScanW := Nat.zero_le _
  have : c1*CtxW + c7*CtxW + 40*CtxW + c4*(keys*ScanW)+276*(keys*ScanW) + 40*(keys*ScanW) + 20 + 40 + 300 + 40*CtxW ≤
      (c1+c7+c4+600)*(CtxW+keys*ScanW+1) := by
    have hc1 : c1*CtxW ≤ c1*CtxW := le_rfl
    nlinarith [Nat.zero_le (c1*(keys*ScanW)), Nat.zero_le (c7*(keys*ScanW)), Nat.zero_le (c1*CtxW),
      Nat.zero_le (c4*CtxW), Nat.zero_le (c7*CtxW), Nat.zero_le (CtxW), Nat.zero_le (keys*ScanW), hCt]
  nlinarith [e1, e2, e3, e4, e5, h1, this, hCt]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: work-size facts and list sums
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_scan_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (hLn : (o.G.fam τ).L = o.L) :
    ∑ f : Fin o.F, (5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1)*
      (((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).L+2) ≤ h2Q3NScanW o := by
  have hL : ∀ f, ((o.G.fam τ).U f).L = (o.G.fam τ).L := fun f => (o.G.fam τ).hL f
  unfold h2Q3NScanW
  have := Finset.le_sup (f := fun τ : Fin o.T => ∑ f : Fin o.F, (5^((o.G.fam τ).U f).n+
    5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)) (Finset.mem_univ τ)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun f _ => ?_)) this
  rw [hL f, hLn]

theorem nsr_list_sum {α : Type} (l : List α) (f : α → ℕ) :
    ∑ t ∈ Finset.range l.length, ((l[t]?).map f).getD 0 = (l.map f).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    simp only [List.length_append, List.length_singleton, Finset.sum_range_succ, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h1 : ∑ t ∈ Finset.range l.length, (((l ++ [a])[t]?).map f).getD 0 =
        ∑ t ∈ Finset.range l.length, ((l[t]?).map f).getD 0 :=
      Finset.sum_congr rfl fun t ht => by
        rw [List.getElem?_append_left (Finset.mem_range.mp ht)]
    rw [h1, ih]
    simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one record of the row, from the record loop's point of view
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The record number of record `t` of a list. -/
def nsrST {ng : ℕ} (l : List (Fin ng)) (t : ℕ) : ℕ := ((l[t]?).map Fin.val).getD 0

/-- The key count of record `t`. -/
def nsrKC {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (l : List (Fin k.ng)) (t : ℕ) : ℕ := ((l[t]?).map (k.keysOf mem)).getD 0

theorem nsr_kc_sum {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) :
    ∑ t ∈ Finset.range (k.rl z).length, nsrKC k mem (k.rl z) t = h2Q3NRowOut k mem z :=
  nsr_list_sum (k.rl z) (k.keysOf mem)

theorem nsr_kc_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (t : ℕ) (ht : t < (k.rl z).length) :
    nsrKC k mem (k.rl z) t = k.keysOf mem ((k.rl z).get ⟨t, ht⟩) ∧
    nsrKC k mem (k.rl z) t ≤ h2Q3NRowOut k mem z := by
  have h1 : nsrKC k mem (k.rl z) t = k.keysOf mem ((k.rl z).get ⟨t, ht⟩) := by
    simp [nsrKC, List.getElem?_eq_getElem ht]
  refine ⟨h1, ?_⟩
  rw [← nsr_kc_sum]
  exact Finset.single_le_sum (f := fun t => nsrKC k mem (k.rl z) t) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr ht)

theorem nsr_st_eq {ng : ℕ} (l : List (Fin ng)) (t : ℕ) (ht : t < l.length) :
    nsrST l t = (l.get ⟨t, ht⟩).val := by
  simp [nsrST, List.getElem?_eq_getElem ht]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the time bound of one record, instantiated
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The `utest` time of unit `f` of partition `τ`. -/
def nsrTu {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (c4 f : ℕ) : ℕ :=
  if h : f < o.F then c4*((5^((o.G.fam τ).U ⟨f, h⟩).n+5^((o.G.fam τ).U ⟨f, h⟩).n*
    5^((o.G.fam τ).U ⟨f, h⟩).n+1)*(((o.G.fam τ).U ⟨f, h⟩).n+1)*(((o.G.fam τ).U ⟨f, h⟩).L+2)) else 0

theorem nsr_Tu_sum {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (τ : Fin o.T) (hLn : (o.G.fam τ).L = o.L) (c4 : ℕ) (hF : 0 < o.F) :
    ∑ f ∈ Finset.range o.F, nsrTu o τ c4 f ≤ c4*h2Q3NScanW o ∧ o.F+1 ≤ h2Q3NScanW o := by
  have hs := nsr_scan_le o τ hLn
  constructor
  · rw [Finset.sum_range (fun f => nsrTu o τ c4 f)]
    have : ∀ f : Fin o.F, nsrTu o τ c4 f.val = c4*((5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*
        5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).L+2)) := fun f => by
      simp [nsrTu, f.isLt]
    simp only [this]
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hs
  · have h2 : ∑ f : Fin o.F, 2 ≤ ∑ f : Fin o.F, (5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*
        5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).L+2) :=
      Finset.sum_le_sum fun f _ => by
        have a1 : 1 ≤ 5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1 := Nat.succ_le_succ (Nat.zero_le _)
        calc 2 = 1*1*2 := by norm_num
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul a1 (by omega)) (by omega)
    simp at h2
    omega

theorem nsr_ctxw_facts {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) :
    (o.F*(o.L+1)+1)*(o.nmax+2) ≤ h2Q3NCtxW o ∧
    (o.F+1)*((o.F+1)*(o.L+2)+(h2QSites x hp+o.L+2)^3) ≤ h2Q3NCtxW o := by
  unfold h2Q3NCtxW
  set S := (h2QSites x hp+o.L+2)^3
  have hn : 1 ≤ o.nmax+2 := by omega
  have h0 : o.F*(o.L+1)+1 ≤ (o.F+1)*(o.L+2) := by
    have : (o.F+1)*(o.L+2) = o.F*(o.L+1)+1+(o.F+o.L+1) := by ring
    omega
  have h1 : o.F*(o.L+1)+1 ≤ (o.F+1)*((o.F+1)*(o.L+2)) :=
    le_trans h0 (Nat.le_mul_of_pos_left _ (by omega))
  constructor
  · calc (o.F*(o.L+1)+1)*(o.nmax+2) ≤ ((o.F+1)*((o.F+1)*(o.L+2)))*(o.nmax+2) :=
          Nat.mul_le_mul_right _ h1
      _ = (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
    calc (o.F+1)*(o.L+2) = (o.F+1)*(o.L+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hn

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record step (`NsrRowH.hrec`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

set_option maxHeartbeats 1600000 in
theorem nsr_row_step {lim : Limits} {P : Program} {d b c2 c7 c4 : ℕ} {A : H2Q3NSAddr}
    (LP : NsrLibP A P b) {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} (hcd : H2Q3NCdigSpec C c2 A P) (hcl : H2Q3SClassSpec C c7 A.toS P)
    (hut : H2Q3NUtestSpec c4 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    (k : H2Q3NKObj C x hp) (hRec : k.Rec Q Nb M ε ps lim hn source plan bb hb mem live)
    (z : Fin (h2QReqs x hp)) {g top aPtr a w dg us sc ws WS hiC : ℕ}
    (hglob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g top) (hfrg : k.fr₁ ≤ g)
    (htop : top ≤ aPtr) (haPtr : aPtr+2*(k.rl z).length ≤ a)
    (hiCe : hiC = a+h2Q3NRowOut k mem z) (haw : hiC ≤ w)
    (hsp : w+h2Q3NRowWs k.o+h2Q3NRowOut k mem z ≤ lim.space)
    (hS : Std lim) (hd : d+8 ≤ lim.depth)
    (hw5 : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word))
    (hdg : dg = w+k.o.F*(h2QSites x hp+h2QSites x hp)) (hus : us = dg+k.o.F*(k.o.L+1))
    (hsc : sc = us+k.o.F*(k.o.L*3+14)) (hws : ws = sc+((h2QSites x hp+k.o.L)+8))
    (hWS : WS = k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8)+
      (h2QSites x hp+h2QSites x hp)*4+8+h2Q3NRowOut k mem z)
    {μ1 : ℕ → ℤ} {r2 : Set ℤ} (hμ1 : ∀ y, Outside w (k.o.F*(h2QSites x hp+h2QSites x hp)) y → μ1 y = mem y)
    (hr2 : live ⊆ r2)
    (hqa : ∀ f : Fin k.o.F, H2Q3NQAt ((k.o.G.fam (k.o.tau z)).U f)
      (k.o.G.qword (k.o.tau z) (k.o.D.query z) f) μ1 r2 (w+f.val*(h2QSites x hp+h2QSites x hp))
      (w+f.val*(h2QSites x hp+h2QSites x hp)+(h2QSites x hp+h2QSites x hp)))
    (t : ℕ) (ht : t < (k.rl z).length) (a1 : ℕ) (ha0 : a ≤ a1)
    (ha1 : a1+nsrKC k mem (k.rl z) t ≤ hiC) {μ' : ℕ → ℤ} {r' : Set ℤ}
    (hso : SameOn (NsrR0 aPtr (k.rl z).length a hiC dg WS) μ1 μ') (hr : r2 ⊆ r') :
    IMeets lim P (b+2) (d+2) [(g : ℤ), k.o.smpT, ((k.grp+nsrST (k.rl z) t*5 : ℕ) : ℤ), dg, us, sc, w,
      ((h2QSites x hp+h2QSites x hp : ℕ) : ℤ), ws, a1] μ' r'
      ((c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) t*h2Q3NScanW k.o+1))
      (fun ret μ'' r'' => ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ nsrKC k mem (k.rl z) t ∧
        NsrRt k.o k.gd k.rl mem k.grp z t a1 cnt μ'' r'' ∧
        SameOn (fun y => Outside dg WS y ∧ Outside a1 cnt y) μ' μ'' ∧ r' ⊆ r'') := by
  classical
  obtain ⟨hkc, hkle⟩ := nsr_kc_le k mem z t ht
  have hRec' := hRec
  obtain ⟨ho, hfr0, hs1, hd1, hr1b, hgdIn, hgdSeg, hgdLen, hgdLt, hrOffIn, hrlz, hsurj, hsum, hrecAt⟩ := hRec'
  obtain ⟨hF0, hT0, hnS, hFS, hLn, hNCb, hcodeNC⟩ := nsr_obj_facts k.o ho
  obtain ⟨e, geo, hgeo⟩ := nsr_geo k.o ho
  have hrte : h2Q3NRte k.o z (k.gd ((k.rl z).get ⟨t, ht⟩)) :=
    ((hrlz z).2.2.2.2 _).1 ⟨(k.rl z).get ⟨t, ht⟩, List.get_mem _ _, rfl⟩
  obtain ⟨c, p, ω, keys, dsc, kp0, kk, PK⟩ := nsr_pkg k.o e k.gd k.rl mem live geo k.o.rd k.grp k.r₁
    hgeo hrecAt z ⟨t, ht⟩ hrte
  have hgood := ho
  obtain ⟨-, -, -, -, -, -, hsmp, hSG, -⟩ := hgood
  have hlen : ∀ f p', (k.o.smp (k.o.tau z) c f p').length ≤ 5^((k.o.G.fam (k.o.tau z)).U f).n+
      5^((k.o.G.fam (k.o.tau z)).U f).n*5^((k.o.G.fam (k.o.tau z)).U f).n :=
    fun f p' => hSG.2.1 (k.o.tau z) c f p'
  have hkeys : keys = nsrKC k mem (k.rl z) t := by
    rw [hkc]; unfold H2Q3NKObj.keysOf; rw [PK.rkeys]; simp
  have hLo : (k.o.G.fam (k.o.tau z)).L = k.o.L := (hLn (k.o.tau z)).1
  have hNm : (k.o.G.fam (k.o.tau z)).nmax = k.o.nmax := (hLn (k.o.tau z)).2
  have hg10 := hglob
  obtain ⟨Lg, nmaxg, unitTab, nTab, cat, polTab, hgseg, hgin, -⟩ := hg10
  have hg10' := hgin.2.1
  have hr1t : k.r₁ ≤ top := by omega
  have hr7 : k.o.r₀+7 ≤ k.o.fr₀ := ho.2.2.1
  have hr0t : k.o.r₀ ≤ top := by omega
  have hsite : 2 ≤ 2*h2QSites x hp := by omega
  have hrc : ∀ i < 5, NsrCell live top (k.grp+5*((k.rl z).get ⟨t, ht⟩).val+i) := fun i hi => by
    have hin := hrecAt.1
    have hs := ((k.rl z).get ⟨t, ht⟩).isLt
    have h2 : (((k.rl z).get ⟨t, ht⟩).val+1)*5 ≤ k.ng*5 := Nat.mul_le_mul_right _ hs
    rw [Nat.succ_mul] at h2
    have := nsr_in_cell hin (i := 5*((k.rl z).get ⟨t, ht⟩).val+i) (by omega)
    exact nsr_cell_mono (by simpa [add_assoc] using this) hr1t
  have hμ : ∀ y < top, μ' y = mem y := fun y hy => by
    rw [hso y ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]
    exact hμ1 y (Or.inl (by omega))
  have hRW : h2Q3NRowWs k.o = k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8)+
      k.o.F*(h2QSites x hp+h2QSites x hp)+(h2QSites x hp+h2QSites x hp)*4+8+16 := by
    unfold h2Q3NRowWs h2Q3NUtestWs h2Q3SCtxW; ring
  have hqa' : ∀ f : Fin k.o.F, H2Q3NQAt ((k.o.G.fam (k.o.tau z)).U f)
      (k.o.G.qword (k.o.tau z) (k.o.D.query z) f) μ' r' (w+f.val*(h2QSites x hp+h2QSites x hp))
      (w+f.val*(h2QSites x hp+h2QSites x hp)+(h2QSites x hp+h2QSites x hp)) := fun f =>
    nsr_qAt_frame2 (hqa f) (fun y hy1 hy2 => by
      have hn' := hnS (k.o.tau z) f
      have := Nat.mul_le_mul_right (h2QSites x hp+h2QSites x hp) (Nat.succ_le_of_lt f.isLt)
      rw [Nat.succ_mul] at this
      exact hso y ⟨Or.inr (by omega), Or.inr (by omega), Or.inl (by omega)⟩) hr
  have hCW := nsr_ctxw_facts k.o
  have hTS := nsr_Tu_sum k.o (k.o.tau z) hLo c4 hF0
  have hTime : c2*((k.o.F*((k.o.G.fam (k.o.tau z)).L+1)+1)*((k.o.G.fam (k.o.tau z)).nmax+2)) +
      ((∑ f ∈ Finset.range k.o.F, ((fun _ => c7*((k.o.F+1)*(k.o.L+2)+(h2QSites x hp+k.o.L+2)^3)) f+40))+20) +
      (keys*((∑ f ∈ Finset.range k.o.F, (nsrTu k.o (k.o.tau z) c4 f+128))+40+108)+40) + 40*keys+300 ≤
      (c2+c7+c4+600)*(h2Q3NCtxW k.o+keys*h2Q3NScanW k.o+1) := by
    rw [hLo, hNm]
    exact nsr_rec_time (c1 := c2) (c7 := c7) (c4 := c4) (S := h2QSites x hp) hF0 hCW.1 hCW.2
      (fun f _ => le_rfl) hTS.1 hTS.2
  have hTcs : ∀ f : Fin k.o.F, c7*((k.o.F+1)*((k.o.G.fam (k.o.tau z)).L+2)+
      (((k.o.G.fam (k.o.tau z)).U f).n+((k.o.G.fam (k.o.tau z)).U f).L+2)^3) ≤
      (fun _ => c7*((k.o.F+1)*(k.o.L+2)+(h2QSites x hp+k.o.L+2)^3)) f.val := fun f => by
    have hLf : ((k.o.G.fam (k.o.tau z)).U f).L = (k.o.G.fam (k.o.tau z)).L := (k.o.G.fam (k.o.tau z)).hL f
    have hn' := hnS (k.o.tau z) f
    show _ ≤ c7*((k.o.F+1)*(k.o.L+2)+(h2QSites x hp+k.o.L+2)^3)
    rw [hLf, hLo]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.pow_le_pow_left (by omega) _) _)
  have hTus : ∀ f : Fin k.o.F, c4*((5^((k.o.G.fam (k.o.tau z)).U f).n+5^((k.o.G.fam (k.o.tau z)).U f).n*
      5^((k.o.G.fam (k.o.tau z)).U f).n+1)*(((k.o.G.fam (k.o.tau z)).U f).n+1)*
      (((k.o.G.fam (k.o.tau z)).U f).L+2)) ≤ nsrTu k.o (k.o.tau z) c4 f.val := fun f => by
    simp [nsrTu, f.isLt]
  subst hkeys
  have hI := nsr_rec_inst (d := d+2) (b := b) (Tc := fun _ => c7*((k.o.F+1)*(k.o.L+2)+(h2QSites x hp+k.o.L+2)^3))
    (Tu := nsrTu k.o (k.o.tau z) c4) (qa0 := w) (qs := h2QSites x hp+h2QSites x hp)
    (cw := k.o.L*3+14) (W := (h2QSites x hp+k.o.L)+8) (WS := WS) (a1 := a1) (rp := k.grp+nsrST (k.rl z) t*5)
    (dg := dg) (us := us) (sc := sc) (ws := ws)
    LP hcd hcl hut k.o k.gd k.rl z ⟨t, ht⟩ PK hF0 (hnS (k.o.tau z)) hFS (hNCb (k.o.tau z)) (hcodeNC _ c)
    hsmp hlen hr0t hr1t hglob hrc hμ (hr2.trans hr) (by rw [nsr_st_eq _ _ ht]; ring) (by omega)
    (by rw [hLo]; ring) (by rw [hLo]) hdg (by rw [hLo]; exact hus) hsc hws
    (by rw [hWS, hLo]; have := hkle; omega) hqa' (by omega) (by omega) (by have := hsp; rw [hRW] at this; omega)
    hS (by omega) hw5 (by rw [hLo]; exact hw2) hw3 hTcs hTus (T := (c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) t*h2Q3NScanW k.o+1)) hTime
  exact hI

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record-loop hypotheses `NsrRowH`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

set_option maxHeartbeats 1600000 in
theorem nsr_rowH_inst {lim : Limits} {P : Program} {d b c2 c7 c4 : ℕ} {A : H2Q3NSAddr}
    (LP : NsrLibP A P b) {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} (hcd : H2Q3NCdigSpec C c2 A P) (hcl : H2Q3SClassSpec C c7 A.toS P)
    (hut : H2Q3NUtestSpec c4 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    (k : H2Q3NKObj C x hp) (hRec : k.Rec Q Nb M ε ps lim hn source plan bb hb mem live)
    (z : Fin (h2QReqs x hp)) {g top aPtr a w dg us sc ws WS hiC : ℕ}
    (hglob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g top) (hfrg : k.fr₁ ≤ g)
    (htop : top ≤ aPtr) (haPtr : aPtr+2*(k.rl z).length ≤ a)
    (hiCe : hiC = a+h2Q3NRowOut k mem z) (haw : hiC ≤ w)
    (hsp : w+h2Q3NRowWs k.o+h2Q3NRowOut k mem z ≤ lim.space)
    (hS : Std lim) (hd : d+8 ≤ lim.depth)
    (hw5 : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word)
    (hw2 : ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word)
    (hw3 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word))
    (hdg : dg = w+k.o.F*(h2QSites x hp+h2QSites x hp)) (hus : us = dg+k.o.F*(k.o.L+1))
    (hsc : sc = us+k.o.F*(k.o.L*3+14)) (hws : ws = sc+((h2QSites x hp+k.o.L)+8))
    (hWS : WS = k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8)+
      (h2QSites x hp+h2QSites x hp)*4+8+h2Q3NRowOut k mem z)
    {μ1 : ℕ → ℤ} {r2 : Set ℤ} (hμ1 : ∀ y, Outside w (k.o.F*(h2QSites x hp+h2QSites x hp)) y → μ1 y = mem y)
    (hr2 : live ⊆ r2)
    (hqa : ∀ f : Fin k.o.F, H2Q3NQAt ((k.o.G.fam (k.o.tau z)).U f)
      (k.o.G.qword (k.o.tau z) (k.o.D.query z) f) μ1 r2 (w+f.val*(h2QSites x hp+h2QSites x hp))
      (w+f.val*(h2QSites x hp+h2QSites x hp)+(h2QSites x hp+h2QSites x hp))) :
    NsrRowH lim P (d+1) (b+2) μ1 r2 g k.o.smpT k.grp dg us sc w (h2QSites x hp+h2QSites x hp) ws aPtr a
      (k.rPtr z) (k.rl z).length dg WS hiC (nsrST (k.rl z)) (nsrKC k mem (k.rl z))
      (fun t => (c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) t*h2Q3NScanW k.o+1))
      (NsrRt k.o k.gd k.rl mem k.grp z) := by
  classical
  have hRec' := hRec
  obtain ⟨ho, hfr0, hs1, hd1, hr1b, hgdIn, hgdSeg, hgdLen, hgdLt, hrOffIn, hrlz, hsurj, hsum, hrecAt⟩ := hRec'
  have hg10 := hglob
  obtain ⟨Lg, nmaxg, unitTab, nTab, cat, polTab, hgseg, hgin, -⟩ := hg10
  have hg10' := hgin.2.1
  have hr1t : k.r₁ ≤ top := by omega
  have hrz := hrlz z
  have hsum' := nsr_kc_sum k mem z
  refine ⟨hS, by omega, ⟨?_, ?_, ?_, ?_⟩, ⟨haPtr, ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_,
    fun t ht a1 ha0 ha1 μ' r' hso hr => ?_, fun t a1 cnt μ1' μ2' r1' r2' h hso hr => ?_⟩
  · omega
  · have := hrz.2.2.1.2.1; omega
  · omega
  · omega
  · rw [hsum']; omega
  · omega
  · have hs := ((k.rl z).get ⟨t, ht⟩).isLt
    have h2 := Nat.mul_le_mul_right 5 (Nat.succ_le_of_lt hs)
    rw [Nat.succ_mul] at h2
    have := hrecAt.1.2.1
    rw [nsr_st_eq _ _ ht]; omega
  · have hcell : NsrCell live k.r₁ (k.rPtr z+t) := nsr_in_cell hrz.2.2.1 (i := t) ht
    refine ⟨?_, by have := hcell.1; omega, hr2 hcell.2, Or.inl (by have := hcell.1; omega),
      Or.inl (by have := hcell.1; omega), Or.inl (by have := hcell.1; omega)⟩
    rw [hμ1 _ (Or.inl (by have := hcell.1; omega)), nsr_st_eq _ _ ht]
    have := H2q3s5E.seg_get hrz.2.1 (i := t) (w := (((k.rl z).get ⟨t, ht⟩).val : ℤ))
      (by simp [List.getElem?_eq_getElem ht])
    exact this
  · have hkk := nsr_kc_le k mem z t ht
    exact nsr_row_step LP hcd hcl hut k hRec z hglob hfrg htop haPtr hiCe haw hsp hS hd hw5 hw2 hw3 hdg hus
      hsc hws hWS hμ1 hr2 hqa t ht a1 ha0 ha1 hso hr
  · exact nsr_rt_stab k.o k.gd k.rl mem k.grp z t a1 cnt μ1' μ2' r1' r2' h hso hr

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the `qloop` stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The unit query data of unit `f` of request `z` at `qa0+f·qs`. -/
def NsrQq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (qa0 qs : ℕ) (f : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ h : f < o.F, H2Q3NQAt ((o.G.fam (o.tau z)).U ⟨f, h⟩)
    (o.G.qword (o.tau z) (o.D.query z) ⟨f, h⟩) μ r (qa0+f*qs) (qa0+f*qs+qs)

/-- After `qloop`. -/
def NsrPq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (z : Fin (h2QReqs x hp)) (qa0 qs : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (μ1 : ℕ → ℤ) (r2 : Set ℤ) : Prop :=
  SameOn (fun y => Outside qa0 (o.F*qs) y) mem μ1 ∧ live ⊆ r2 ∧ ∀ f < o.F, NsrQq o z qa0 qs f μ1 r2

set_option maxHeartbeats 1600000 in
theorem nsr_row_q {lim : Limits} {P : Program} {d b c3 : ℕ} {A : H2Q3NSAddr}
    {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    (hP : P[b+4]? = some (nsrQBody A.qunit)) (hqu : H2Q3NQunitSpec C Q Nb M ε ps c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    (k : H2Q3NKObj C x hp) (hRec : k.Rec Q Nb M ε ps lim hn source plan bb hb mem live)
    (z : Fin (h2QReqs x hp)) {g top aPtr a w : ℕ} (hfrg : k.fr₁ ≤ g) (hg : g+10 ≤ top)
    (htop : top ≤ aPtr) (haPtr : aPtr ≤ a) (haw : a ≤ w) (hS : Std lim) (hd : d+4 ≤ lim.depth)
    (hsp : w+k.o.F*(h2QSites x hp+h2QSites x hp) ≤ lim.space) (hF0 : 0 < k.o.F)
    (hnS : ∀ f, ((k.o.G.fam (k.o.tau z)).U f).n ≤ h2QSites x hp) :
    ∀ r1', live ⊆ r1' → IMeets lim P (b+4) (d+1) [(k.r₁ : ℤ), z.val, w,
      ((h2QSites x hp+h2QSites x hp : ℕ) : ℤ), k.o.F] mem r1'
      ((∑ f ∈ Finset.range k.o.F, (c3*((h2QSites x hp+1)*(k.o.nmax+2))+40))+20)
      (fun _ μ1 r2 => NsrPq k.o z w (h2QSites x hp+h2QSites x hp) mem live μ1 r2) := by
  classical
  intro r1' hr1'
  obtain ⟨ho, hfr0, hs1, hd1, hr1b, hgdIn, hgdSeg, hgdLen, hgdLt, hrOffIn, hrlz, hsurj, hsum, hrecAt⟩ := hRec
  have hr1 : k.r₁ ≤ g := by omega
  have hsw := hS.space_le
  have hS0 : 0 < h2QSites x hp := by
    have := (nsr_obj_facts k.o ho).2.2.2.1
    omega
  have hzr : z.val < h2QReqs x hp := z.isLt
  have hro := hrOffIn.2.1
  have hFa : k.o.F ≤ k.o.F*(h2QSites x hp+h2QSites x hp) := Nat.le_mul_of_pos_right _ (by omega)
  have hQa : (h2QSites x hp+h2QSites x hp) ≤ k.o.F*(h2QSites x hp+h2QSites x hp) := Nat.le_mul_of_pos_left _ hF0
  have hI := nsr_qloop_meets (d := d+1) (aq := A.qunit) (pq := b+4) (μ := mem) (r := r1')
    (r1 := k.r₁) (z := z.val) (qa0 := w) (qs := h2QSites x hp+h2QSites x hp) (F := k.o.F)
    (Tq := fun _ => c3*((h2QSites x hp+1)*(k.o.nmax+2)))
    (Qq := fun f μ r => NsrQq k.o z w (h2QSites x hp+h2QSites x hp) f μ r)
    hS (by omega) hP (by omega) (by omega) hsp (by omega) (by omega)
    ?_ ?_ le_rfl
  · exact hI.mono le_rfl fun _ μ1 r2 ⟨h1, h2, h3⟩ => ⟨h1, hr1'.trans h2, h3⟩
  · intro f hf μ' r' hso hr
    have hRec' : k.Rec Q Nb M ε ps lim hn source plan bb hb mem live := ⟨ho, hfr0, hs1, hd1, hr1b, hgdIn, hgdSeg, hgdLen, hgdLt, hrOffIn, hrlz, hsurj, hsum, hrecAt⟩
    have hRK := nsr_krec_frame k hRec' (mem' := μ') (live' := r') (fun y hy => hso y (Or.inl (by omega))) (hr1'.trans hr)
    have hf2 := Nat.mul_le_mul_right (h2QSites x hp+h2QSites x hp) (Nat.succ_le_of_lt hf)
    rw [Nat.succ_mul] at hf2
    have := hqu lim (d+1+1) k μ' r' z ⟨f, hf⟩ (w+f*(h2QSites x hp+h2QSites x hp))
      ⟨hn, source, plan, bb, hb, hRK⟩ hS (by omega) (by omega) (by omega)
    refine this.mono le_rfl fun ret μ'' r'' ⟨h1, h2, h3⟩ => ⟨?_, h2, fun hf' => ?_⟩
    · intro y hy; exact h1 y (by unfold Outside at hy ⊢; omega)
    · simpa only [two_mul] using h3
  · intro f j hfj hj μ1 μ2 r1 r2 hq hso hr hf
    have hjq := Nat.mul_le_mul_right (h2QSites x hp+h2QSites x hp) (Nat.succ_le_of_lt hfj)
    rw [Nat.succ_mul] at hjq
    have hn' := hnS ⟨f, hf⟩
    refine nsr_qAt_frame2 (hq hf) (fun y hy1 hy2 => ?_) hr
    exact hso y (Or.inl (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the total time of the row
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_row_time (c3 CC F sites nmax len : ℕ) (Y Tr : ℕ → ℕ) (hY : ∀ j, 1 ≤ Y j)
    (hTr : ∀ j, Tr j ≤ CC*Y j) :
    ((∑ f ∈ Finset.range F, (c3*((sites+1)*(nmax+2))+40))+20) +
      ((∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5+5) + 300 ≤
      (c3+60+CC+158+331)*((F+1)*(sites+1)*(nmax+2)+(∑ j ∈ Finset.range len, Y j)+1) := by
  set X := (sites+1)*(nmax+2) with hX
  have hX2 : 2 ≤ X := by
    have : 1 ≤ sites+1 := by omega
    have : 2 ≤ nmax+2 := by omega
    calc 2 = 1*2 := by norm_num
      _ ≤ X := Nat.mul_le_mul (by omega) (by omega)
  have e1 : (∑ f ∈ Finset.range F, (c3*X+40)) = F*(c3*X+40) := by simp
  have e2 : F*(c3*X+40) ≤ (c3+60)*((F+1)*X) := by
    have : F*(c3*X+40) = c3*(F*X)+40*F := by ring
    have h3 : c3*(F*X) ≤ c3*((F+1)*X) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ F))
    have h4 : (F+1)*2 ≤ (F+1)*X := Nat.mul_le_mul_left _ hX2
    have : (c3+60)*((F+1)*X) = c3*((F+1)*X)+60*((F+1)*X) := by ring
    omega
  have e3 : (∑ j ∈ Finset.range len, (1+(Tr j+150)+7)) ≤ (CC+158)*(∑ j ∈ Finset.range len, Y j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hTr j
    have := hY j
    have h5 : (CC+158)*Y j = CC*Y j+158*Y j := by ring
    omega
  set Z := (F+1)*X with hZ
  set S := ∑ j ∈ Finset.range len, Y j with hS
  have hZe : (F+1)*(sites+1)*(nmax+2) = Z := by rw [hZ, hX]; ring
  rw [hZe]
  have h5 : (c3+60)*Z ≤ (c3+60+CC+158+331)*Z := Nat.mul_le_mul_right _ (by omega)
  have h6 : (CC+158)*S ≤ (c3+60+CC+158+331)*S := Nat.mul_le_mul_right _ (by omega)
  have h7 : 331 ≤ (c3+60+CC+158+331)*1 := by omega
  have h8 : (c3+60+CC+158+331)*(Z+S+1) = (c3+60+CC+158+331)*Z+(c3+60+CC+158+331)*S+(c3+60+CC+158+331)*1 := by ring
  rw [h8]
  rw [e1]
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
# H2 / Q3, owners select S5 `row`: the loop post as `H2Q3NRowAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_selCond_frame {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {ng : ℕ} (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng))
    {A B : ℕ → ℤ} {live : Set ℤ} {grp fr : ℕ} (hrec : H2Q3NRecAt o gd A live grp fr)
    (hSame : ∀ y < fr, B y = A y) (z : Fin (h2QReqs x hp)) (t : Fin (rl z).length) (kk : ℕ) :
    h2Q3NSelCond o gd rl A grp z t kk ↔ h2Q3NSelCond o gd rl B grp z t kk := by
  obtain ⟨hin, hs⟩ := hrec
  obtain ⟨t0, τ, c, p, ω, keys, dp, kp0, kl, hd, h1, -, -, -, -, -, h7, -⟩ := hs ((rl z).get t)
  have hsl : ((rl z).get t).val < ng := ((rl z).get t).isLt
  have hg5 : grp+5*((rl z).get t).val+5 ≤ fr := by
    have := hin.2.1
    have h2 : (((rl z).get t).val+1)*5 ≤ ng*5 := Nat.mul_le_mul_right _ hsl
    rw [Nat.succ_mul] at h2; omega
  have hA2 : A (grp+5*((rl z).get t).val+2) = (keys : ℤ) := by
    simpa [add_assoc] using H2q3s5E.seg_get h1 (i := 2) (w := (keys : ℤ)) rfl
  have hA4 : A (grp+5*((rl z).get t).val+4) = (kp0 : ℤ) := by
    simpa [add_assoc] using H2q3s5E.seg_get h1 (i := 4) (w := (kp0 : ℤ)) rfl
  have hB2 : B (grp+5*((rl z).get t).val+2) = (keys : ℤ) := (hSame _ (by omega)).trans hA2
  have hB4 : B (grp+5*((rl z).get t).val+4) = (kp0 : ℤ) := (hSame _ (by omega)).trans hA4
  have hlen : ∀ β : o.D.Base, ((List.finRange o.F).flatMap fun f =>
      let τ := o.tau z
      let c := (o.G.fam τ).clsOf (o.G.qword τ (o.D.query z)) (o.G.bw τ β)
      match (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) with
      | none => [-1, 0]
      | some p => h2Q3RawKeyWords _ ((o.act τ c f).rawKey p (o.G.bw τ β f))).length = 2*o.F := fun β => by
    rw [List.length_flatMap]
    have : ∀ f ∈ List.finRange o.F, (let τ := o.tau z
      let c := (o.G.fam τ).clsOf (o.G.qword τ (o.D.query z)) (o.G.bw τ β)
      match (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) with
      | none => [-1, 0]
      | some p => h2Q3RawKeyWords _ ((o.act τ c f).rawKey p (o.G.bw τ β f))).length = 2 := fun f _ => by
      dsimp only
      split <;> simp [h2Q3RawKeyWords]
    rw [List.map_congr_left this]
    simp [List.sum_const_nat, Nat.mul_comm]
  have hkin := h7.2.1
  unfold h2Q3NSelCond
  constructor
  · rintro ⟨β, kp, hβ, hgd, hk4, hk2, hseg⟩
    have hkp : kp = kp0 := by have := hk4.symm.trans hA4; exact_mod_cast this
    subst hkp
    have hk : kk < keys := by have := hk2.trans_eq hA2; exact_mod_cast this
    have hk' : (kk+1)*(2*o.F) ≤ keys*(2*o.F) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hk'
    refine ⟨β, kp, hβ, hgd, hB4, by rw [hB2]; exact_mod_cast hk, fun i hi => ?_⟩
    have hi2 : i < 2*o.F := (hlen β) ▸ hi
    rw [hSame _ (by omega)]
    exact hseg i hi
  · rintro ⟨β, kp, hβ, hgd, hk4, hk2, hseg⟩
    have hkp : kp = kp0 := by have := hk4.symm.trans hB4; exact_mod_cast this
    subst hkp
    have hk : kk < keys := by have := hk2.trans_eq hB2; exact_mod_cast this
    have hk' : (kk+1)*(2*o.F) ≤ keys*(2*o.F) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at hk'
    refine ⟨β, kp, hβ, hgd, hA4, by rw [hA2]; exact_mod_cast hk, fun i hi => ?_⟩
    have hi2 : i < 2*o.F := (hlen β) ▸ hi
    rw [← hSame _ (by omega)]
    exact hseg i hi

theorem nsr_dense_of {r : Set ℤ} {a l : ℕ} (h : ∀ i < l, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a l := fun i hi0 hi => by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, (Int.toNat_of_nonneg hi0).symm⟩
  have := h n (by exact_mod_cast hi)
  simpa using this

theorem nsr_rowAt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NKObj C x hp) (z : Fin (h2QReqs x hp)) (mem μ' : ℕ → ℤ) (live r' : Set ℤ) (aPtr a fr : ℕ)
    (cs : List ℕ) (hlen : cs.length = (k.rl z).length)
    (hrec : H2Q3NRecAt k.o k.gd mem live k.grp fr) (hSame : ∀ y < fr, μ' y = mem y)
    (htab : ∀ t < (k.rl z).length, μ' (aPtr+2*t) = (nsrOff a cs t : ℤ) ∧
      μ' (aPtr+2*t+1) = (cs.getD t 0 : ℤ) ∧ ((aPtr+2*t : ℕ) : ℤ) ∈ r' ∧ ((aPtr+2*t+1 : ℕ) : ℤ) ∈ r' ∧
      NsrRt k.o k.gd k.rl mem k.grp z t (nsrOff a cs t) (cs.getD t 0) μ' r') :
    H2Q3NRowAt k μ' r' z aPtr a (a+cs.sum) := by
  refine ⟨?_, fun t => ?_⟩
  · have hd := nsr_dense_of (r := r') (a := aPtr) (l := 2*(k.rl z).length) fun n hn => ?_
    · simpa using hd
    obtain ⟨-, -, h2, h3, -⟩ := htab (n/2) (by omega)
    have e : n = 2*(n/2) ∨ n = 2*(n/2)+1 := by omega
    rcases e with e | e
    · rw [e]; exact h2
    · rw [e]; simpa [add_assoc] using h3
  · obtain ⟨h1, h2, h3, h4, sl, hsl, hv, hc, hnd, hiff⟩ := htab t.val t.isLt
    have hO := nsr_off_le a cs t.val (by omega)
    refine ⟨nsrOff a cs t.val, sl, ?_, ?_, ⟨by unfold nsrOff; omega, by omega, nsr_dense_of ?_⟩, hnd,
      fun κ => (hiff κ).trans ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using h1
      · simpa [hsl] using h2
    · intro i hi
      have hi' : i < sl.length := by simpa using hi
      rw [hv i (by omega)]
      have e : ∀ l : List ℕ, List.flatMap (fun a : ℕ => ([(a : ℤ)] : List ℤ)) l = l.map (fun a : ℕ => (a : ℤ)) := fun l => by
        induction l with
        | nil => rfl
        | cons a l ih => simp [List.flatMap_cons, ih]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
      rw [List.getElem_of_eq (e sl)]
      simp
    · intro i hi
      exact hc i (by omega)
    · rw [← nsr_selCond_frame k.o k.gd k.rl hrec hSame z t κ]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨t.isLt, h⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the spec `H2Q3NRowSpec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_sumY {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) :
    ∑ t ∈ Finset.range (k.rl z).length, (h2Q3NCtxW k.o+nsrKC k mem (k.rl z) t*h2Q3NScanW k.o+1) =
      ((k.rl z).map fun s => h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1).sum := by
  rw [← nsr_list_sum (k.rl z) (fun s => h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Finset.mem_range.mp ht
  rw [(nsr_kc_le k mem z t ht').1]
  simp [List.getElem?_eq_getElem ht']

theorem nsr_row_spec {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
    {c2 c3 c4 c7 : ℕ} {A : H2Q3NSAddr} {P : Program} {b : ℕ} (LP : NsrLibP A P b) (hrow : A.row = b)
    (hcl : H2Q3SClassSpec C c7 A.toS P) (hcd : H2Q3NCdigSpec C c2 A P)
    (hqu : H2Q3NQunitSpec C Q Nb M ε ps c3 A P) (hut : H2Q3NUtestSpec c4 A P) :
    H2Q3NRowSpec C Q Nb M ε ps (c3+60+(c2+c7+c4+600)+158+331) A P := by
  classical
  intro lim d x _ hp k mem live z g top aPtr a w hEnv hS hd hcols hglob hfrg htop haPtr haw hsp hw5 hw2 hw3
  obtain ⟨hn, source, plan, bb, hb', hRec⟩ := hEnv
  rw [hrow]
  have hRec0 := hRec
  obtain ⟨ho, hfr0, hs1, hd1, hr1b, hgdIn, hgdSeg, hgdLen, hgdLt, hrOffIn, hrlz, hsurj, hsum, hrecAt⟩ := hRec0
  obtain ⟨hF0, hT0, hnS, hFS, hLn, hNCb, hcodeNC⟩ := nsr_obj_facts k.o ho
  have hglob0 := hglob
  obtain ⟨Lg, nmaxg, unitTab, nTab, cat, polTab, hgseg, hgin, hLg, -⟩ := hglob0
  have hLg' : Lg = k.o.L := by
    have h1 := (hLg ⟨0, hT0⟩).1
    have h2 := (hLn ⟨0, hT0⟩).1
    omega
  have hg10 := hgin.2.1
  have hRW : h2Q3NRowWs k.o = k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8)+
      k.o.F*(h2QSites x hp+h2QSites x hp)+(h2QSites x hp+h2QSites x hp)*4+8+16 := by
    unfold h2Q3NRowWs h2Q3NUtestWs h2Q3SCtxW; ring
  have hsw := hS.space_le
  have hgs : top ≤ lim.space := by omega
  have hr1g : k.r₁ ≤ g := by omega
  obtain ⟨dd, l1, l2, l3, l4, l5, l6, l7, l10, l11⟩ := nsr_row_loads k hRec z (g := g) (top := 0) hfrg (by omega)
  have sg := fun {l : List ℤ} {a : ℕ} (hs : Seg mem a l) (i : ℕ) (w : ℤ) (h : l[i]? = some w) =>
    H2q3s5E.seg_get hs h
  have l8 : NsrLd0 lim mem live (g+1) k.o.F :=
    nsr_ld0_of (sg hgseg 1 _ rfl) (nsr_in_cell hgin (i := 1) (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
  have l9 : NsrLd0 lim mem live (g+2) k.o.L := by
    have := nsr_ld0_of (lim := lim) (μ := mem) (live := live) (r := live) (top := top)
      (sg hgseg 2 _ rfl) (nsr_in_cell hgin (i := 2) (by norm_num)) (fun _ _ => rfl) subset_rfl hgs
    rw [hLg'] at this; exact this
  have hSP : 0 < (h2QSites x hp) := by have := (nsr_obj_facts k.o ho).2.2.2.1; omega
  have hsp' := hsp
  rw [hRW] at hsp'
  have hF1 : h2QSites x hp+h2QSites x hp ≤ k.o.F*(h2QSites x hp+h2QSites x hp) :=
    Nat.le_mul_of_pos_left _ hF0
  have hF2 : k.o.L*3+14 ≤ k.o.F*(k.o.L*3+14) := Nat.le_mul_of_pos_left _ hF0
  have hq := nsr_row_q (d := d) (b := b) (A := A) LP.q hqu k hRec z (g := g) (top := top) (aPtr := aPtr)
    (a := a) (w := w) hfrg (by omega) htop (by omega) (by omega)
    hS (by omega) (by omega) hF0 (hnS (k.o.tau z))
  have hRowOut := nsr_kc_sum k mem z
  have hTpf : ((∑ f ∈ Finset.range k.o.F, (c3*(((h2QSites x hp)+1)*(k.o.nmax+2))+40))+20) +
      ((∑ j ∈ Finset.range (k.rl z).length, (1+((c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) j*h2Q3NScanW k.o+1)+150)+7))+1+5+5) + 300 ≤
      (c3+60+(c2+c7+c4+600)+158+331)*h2Q3NRowWork k mem z := by
    have hsY := nsr_sumY k mem z
    have ht := nsr_row_time c3 (c2+c7+c4+600) k.o.F (h2QSites x hp) k.o.nmax (k.rl z).length
      (fun j => h2Q3NCtxW k.o+nsrKC k mem (k.rl z) j*h2Q3NScanW k.o+1)
      (fun j => (c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) j*h2Q3NScanW k.o+1))
      (fun j => by omega) (fun j => le_rfl)
    simp only [hsY] at ht
    unfold h2Q3NRowWork
    exact ht
  have hmain := nsr_row_meets (lim := lim) (P := P) (d := d) (aq := b+4) (ab := b+1) (pa := b)
    (μ := mem) (r := live) (r1 := k.r₁) (g := g) (z := z.val) (aPtr := aPtr) (a := a) (w := w)
    (r0 := k.o.r₀) (rOff := k.rOff) (grp := k.grp) (rd := k.o.rd) (dd := dd) (sites := h2QSites x hp)
    (smpT := k.o.smpT) (F := k.o.F) (L := k.o.L) (rPtr := k.rPtr z) (len := (k.rl z).length)
    (Tq := (∑ f ∈ Finset.range k.o.F, (c3*(((h2QSites x hp)+1)*(k.o.nmax+2))+40))+20)
    (TB := (∑ j ∈ Finset.range (k.rl z).length, (1+((c2+c7+c4+600)*(h2Q3NCtxW k.o+nsrKC k mem (k.rl z) j*h2Q3NScanW k.o+1)+150)+7))+1+5+5)
    (T := (c3+60+(c2+c7+c4+600)+158+331)*h2Q3NRowWork k mem z)
    (Pq := fun μ1 r2 => NsrPq k.o z w ((h2QSites x hp)+(h2QSites x hp)) mem live μ1 r2)
    (Pb := fun ret μ' r' => ∃ μ1 r2, NsrPq k.o z w ((h2QSites x hp)+(h2QSites x hp)) mem live μ1 r2 ∧
      NsrRowPost μ1 r2 aPtr (k.rl z).length a (a+h2Q3NRowOut k mem z) (w+k.o.F*((h2QSites x hp)+(h2QSites x hp)))
        (k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+(((h2QSites x hp)+k.o.L)+8)+((h2QSites x hp)+(h2QSites x hp))*4+8+h2Q3NRowOut k mem z) (nsrKC k mem (k.rl z))
        (NsrRt k.o k.gd k.rl mem k.grp z) ret μ' r')
    hS (by omega) LP.row l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 (by omega) (by omega) (by omega)
    hq ?_ hTpf
  · refine hmain.mono le_rfl fun ret μ' r' ⟨μ1, r2, hPq, cs, hcl', hret, hcs, hsum', hso, hr, htab⟩ => ?_
    have hsumOut : cs.sum ≤ h2Q3NRowOut k mem z := hsum'.trans_eq hRowOut
    have hSame : ∀ y, ((y < aPtr ∨ aPtr+2*(k.rl z).length ≤ y) ∧
        (y < a ∨ w+h2Q3NRowWs k.o+h2Q3NRowOut k mem z ≤ y)) → μ' y = mem y := by
      rintro y ⟨h1, h2⟩
      refine (hso y ⟨h1, ?_, ?_⟩).trans (hPq.1 y ?_)
      · unfold Outside; omega
      · unfold Outside; rw [hRW] at h2; omega
      · unfold Outside; rw [hRW] at h2; omega
    refine ⟨a+cs.sum, hret, by omega, by omega, fun y hy => hSame y hy, hPq.2.1.trans hr, ?_⟩
    exact nsr_rowAt k z mem μ' live r' aPtr a k.r₁ cs hcl' hrecAt
      (fun y hy => hSame y ⟨Or.inl (by omega), Or.inl (by omega)⟩) htab
  · intro μ1 r2 hPq
    have H := nsr_rowH_inst (d := d) (b := b) LP hcd hcl hut k hRec z (g := g) (top := top)
      (aPtr := aPtr) (a := a) (w := w) (dg := w+k.o.F*(h2QSites x hp+h2QSites x hp))
      (us := w+k.o.F*(h2QSites x hp+h2QSites x hp)+k.o.F*(k.o.L+1))
      (sc := w+k.o.F*(h2QSites x hp+h2QSites x hp)+k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14))
      (ws := w+k.o.F*(h2QSites x hp+h2QSites x hp)+k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8))
      (WS := k.o.F*(k.o.L+1)+k.o.F*(k.o.L*3+14)+((h2QSites x hp+k.o.L)+8)+
        (h2QSites x hp+h2QSites x hp)*4+8+h2Q3NRowOut k mem z) (hiC := a+h2Q3NRowOut k mem z)
      hglob hfrg htop haPtr rfl haw hsp hS hd hw5 hw2 hw3 rfl rfl rfl rfl rfl hPq.1 hPq.2.1
      (fun f => hPq.2.2 f.val f.isLt f.isLt)
    exact (nsr_rows_meets (d := d+1) (ar := b+2) (pb := b+1) H LP.rows le_rfl).mono le_rfl
      fun ret μ' r' h => ⟨μ1, r2, hPq, h⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the part and `h2q3nsel_s5_row_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrRowPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c7a c2 c3 c4 : ℕ) : H2Q3NSPart 1 (fun A _ => A.row)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigSpec C c2 A P ∧
      H2Q3NQunitSpec C Q Nb M ε ps c3 A P ∧ H2Q3NUtestSpec c4 A P)
    (H2Q3NRowSpec C Q Nb M ε ps (c3+60+(c2+c7a+c4+600)+158+331)) where
  lib A := nsrLib A A.row
  len := 7
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.row = base := by simpa using hown 0
    subst hA
    obtain ⟨n1, n2, n3, n4⟩ := hneed
    exact nsr_row_spec (nsr_lib_inst hinst) rfl n1 n2 n3 n4

/-- (S5, L) -/
theorem h2q3nsel_s5_row_done : stub_pi% @h2q3nsel_s5_row.stmt :=
  fun C Q Nb M ε ps c7a c2 c3 c4 =>
    ⟨c3+60+(c2+c7a+c4+600)+158+331, ⟨nsrRowPart C Q Nb M ε ps c7a c2 c3 c4⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: arithmetic of the `RECS` loop

The records `[s₀, s₁)` are indexed by `j < s₁ - s₀`; `kc n` is the value count of record `n`
(`0` beyond `ng`), and the value cells of the first `j` records are `a + tot s₀ (s₀+j)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The value count `keys·cols` of record `n`. -/
def h2q3mrKc (n : ℕ) : ℕ := if h : n < o.ng then o.O.keys (o.gs ⟨n, h⟩)*o.D.cols else 0

theorem h2q3mr_in_succ (s₀ t : ℕ) (s : Fin o.ng) (hs : s.val = t) :
    h2q3mrIn o s₀ (t+1) = if s₀ ≤ t then insert s (h2q3mrIn o s₀ t) else h2q3mrIn o s₀ t := by
  ext s'
  simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  split_ifs with h
  · simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh; by_cases e : s' = s
      · exact Or.inl e
      · exact Or.inr ⟨hh.1, by have := Fin.val_ne_of_ne e; omega⟩
    · rintro (rfl | hh) <;> omega
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hh; refine ⟨hh.1, ?_⟩
      have : s'.val ≠ t := by intro e; omega
      omega
    · intro hh; omega

theorem h2q3mr_tot_kc (s₀ j : ℕ) (hj : s₀+j < o.ng) :
    h2q3mrTot o s₀ (s₀+j+1) = h2q3mrTot o s₀ (s₀+j) + h2q3mrKc o (s₀+j) := by
  have := h2q3mr_tot_step o s₀ ⟨s₀+j, hj⟩ (by simp)
  simp only [h2q3mrKc, dif_pos hj]
  simpa using this.symm

theorem h2q3mr_kc_le_tot (s₀ s₁ j : ℕ) (hj : s₀+j < s₁) (h1 : s₁ ≤ o.ng) :
    h2q3mrKc o (s₀+j) ≤ h2q3mrTot o s₀ s₁ := by
  have h := h2q3mr_tot_kc o s₀ j (by omega)
  have := h2q3mr_tot_mono o s₀ (s₀+j+1) s₁ (by omega)
  omega

theorem h2q3mr_sum_kc (s₀ s₁ : ℕ) (h1 : s₁ ≤ o.ng) (h0 : s₀ ≤ s₁) :
    ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1) =
      ∑ j ∈ Finset.range (s₁-s₀), (h2q3mrKc o (s₀+j)+1) := by
  have h2 : ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1) =
      ∑ s : Fin o.ng, (if s₀ ≤ s.val ∧ s.val < s₁ then (h2q3mrKc o s.val+1) else 0) := by
    unfold h2q3mrIn
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold h2q3mrKc; simp [s.isLt]
  have h3 : ∑ s : Fin o.ng, (if s₀ ≤ s.val ∧ s.val < s₁ then (h2q3mrKc o s.val+1) else 0) =
      ∑ n ∈ Finset.range o.ng, (if s₀ ≤ n ∧ n < s₁ then (h2q3mrKc o n+1) else 0) :=
    Fin.sum_univ_eq_sum_range (fun n => if s₀ ≤ n ∧ n < s₁ then (h2q3mrKc o n+1) else 0) o.ng
  have h4 : ∑ n ∈ Finset.range o.ng, (if s₀ ≤ n ∧ n < s₁ then (h2q3mrKc o n+1) else 0) =
      ∑ n ∈ Finset.Ico s₀ s₁, (h2q3mrKc o n+1) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, h3, h4, Finset.sum_Ico_eq_sum_range]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the zero-fill loop of `RECS`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3mr_zloop {σ : State} {r : Set ℤ} (hS : Std lim) (base n : ℕ)
    (g72 : σ.loc 72 = base) (g77 : σ.loc 77 = n) (hT : base+n ≤ lim.space) :
    IEnds lim P d (Stmt.for 79 (v 77) (.store (v 72 +' v 79) (k 0))) σ r (13*n+6) fun σ' r' =>
      (∀ i, i ≠ 79 → σ'.loc i = σ.loc i) ∧
      (∀ y, σ'.mem y = if base ≤ y ∧ y < base+n then 0 else σ.mem y) ∧
      r ⊆ r' ∧ ∀ i < n, ((base+i : ℕ) : ℤ) ∈ r' := by
  have hsw := hS.space_le
  have hc := hS.const_le
  have hw : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  refine IEnds.for (i := 79) (hi := v 77) (body := .store (v 72 +' v 79) (k 0))
    (fun j σ1 r1 => (∀ i, i ≠ 79 → σ1.loc i = σ.loc i) ∧
      (∀ y, σ1.mem y = if base ≤ y ∧ y < base+j then 0 else σ.mem y) ∧
      (∀ i < j, ((base+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) n 5 ?_ ?_ ?_ ?_ (hw _ (by omega))
    (by simp [Expr.cost]; omega)
  · refine ⟨fun x hx => ?_, fun y => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj79 ⟨h1, h3, h4, h6⟩
    have e72 : σ1.loc 72 = base := by rw [h1 72 (by norm_num)]; exact g72
    have hb : base+j < lim.space := by omega
    refine IEnds.ngkStoreLV (base+j) 0 (by simp [Expr.val, Op.eval, e72, hj79]) (by simp [Expr.val])
      (by simp [Expr.Safe, Expr.val, Op.eval, e72, hj79]; have := hw (base+j) (by omega); exact_mod_cast this)
      (by simp [Expr.Safe]; omega) hb (by simp [OracleNativeExpressionReads])
      (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hj79], fun x hx => ?_, fun y => ?_, fun i hi => ?_, ?_⟩
    · simp [Function.update_apply, hx, h1 x hx]
    · by_cases hz : y = base+j
      · subst hz; simp [Function.update_apply]
      · simp only [Function.update_apply]
        rw [if_neg hz, h3 y]
        by_cases hz2 : base ≤ y ∧ y < base+j
        · rw [if_pos hz2, if_pos (by omega)]
        · rw [if_neg hz2, if_neg (by omega)]
    · by_cases hi' : i < j
      · exact Set.mem_insert_of_mem _ (h4 i hi')
      · have : i = j := by omega
        subst this; simp
    · exact h6.trans (Set.subset_insert _ _)
  · intro σ1 r1 h79 ⟨h1, h3, h4, h6⟩
    refine ⟨h1, h3, h6, fun i hi => ?_⟩
    exact h4 i hi
  · intro j σ1 r1 hj hj79 ⟨h1, h3, h4, h6⟩
    have e77 : σ1.loc 77 = n := by rw [h1 77 (by norm_num)]; exact g77
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, e77], by simp [OracleNativeExpressionReads]⟩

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
# H2 / Q3, marg run: the invariant of the `RECS` loop and its facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The body of the `RECS` loop. -/
def h2q3mrRecsBody : Stmt :=
  .set 74 (v 1 +' v 73) ;; .set 75 (v 17 +' k 5 *' v 74) ;; .set 76 (M (v 75 +' k 2)) ;;
  .set 77 (v 76 *' v 12) ;; .set 78 (v 4 +' k 4 *' v 74) ;;
  .store (v 78) (M (v 75)) ;; .store (v 78 +' k 1) (M (v 75 +' k 1)) ;;
  .store (v 78 +' k 2) (v 76) ;; .store (v 78 +' k 3) (v 72) ;;
  .ite (.lt (k 0) (v 38)) (Stmt.for 79 (v 77) (.store (v 72 +' v 79) (k 0))) .skip ;;
  .set 72 (v 72 +' v 77)

theorem h2q3mrRecs_eq : h2q3mrRecs = (.set 72 (v 5) ;; Stmt.for 73 (v 2 -' v 1) h2q3mrRecsBody) := rfl

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The loop invariant after `j` records (registers `1,2,4,12,17,38,72`). -/
def H2Q3MRRecsI (μ : ℕ → ℤ) (r0 : Set ℤ) (s₀ s₁ grp' a fl j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = s₀ ∧ σ.loc 2 = s₁ ∧ σ.loc 4 = grp' ∧ σ.loc 12 = o.D.cols ∧ σ.loc 17 = o.grp ∧
  σ.loc 38 = fl ∧ σ.loc 72 = ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ) ∧
  SameOn (fun y => (fl = 0 ∨ y < a ∨ a+h2q3mrTot o s₀ (s₀+j) ≤ y) ∧
    ∀ s ∈ h2q3mrIn o s₀ (s₀+j), y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y) μ σ.mem ∧ r0 ⊆ r ∧
  ∀ s ∈ h2q3mrIn o s₀ (s₀+j),
    Seg σ.mem (grp'+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
      (o.O.keys (o.gs s) : ℤ),(h2q3mrVP o s₀ a s : ℤ)] ∧ oracleLightDenseSpan r (grp'+4*s.val) 4 ∧
    (fl = 1 → ∀ i < o.O.keys (o.gs s)*o.D.cols, σ.mem (h2q3mrVP o s₀ a s+i) = 0 ∧
      ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) ∈ r)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: the invariant step of `RECS` (pure arithmetic and memory)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

/-- The memory after record `s`: the four record cells and (flag `1`) the zero fill. -/
def h2q3mrMem (m : ℕ → ℤ) (p z : Fin 4 → ℤ) (pp : ℕ) (base kc fl : ℕ) : ℕ → ℤ := fun y =>
  if fl = 1 ∧ base ≤ y ∧ y < base+kc then 0
  else if (y : ℤ) = p 3 then z 3 else if (y : ℤ) = p 2 then z 2
  else if (y : ℤ) = p 1 then z 1 else if (y : ℤ) = p 0 then z 0 else m y

theorem h2q3mr_step (μ : ℕ → ℤ) (r0 : Set ℤ) (s₀ s₁ grp' a fl j : ℕ) (hgf : o.fr₀ ≤ grp')
    (hga : grp'+4*o.ng ≤ a) (hs : s₀+j < o.ng) (σ σ' : State) (r r' : Set ℤ)
    (hI : H2Q3MRRecsI o μ r0 s₀ s₁ grp' a fl j σ r) (hr' : r ⊆ r')
    (hp : ∀ i < 4, ((grp'+4*(s₀+j)+i : ℕ) : ℤ) ∈ r')
    (hz : fl = 1 → ∀ i < h2q3mrKc o (s₀+j), ((a+h2q3mrTot o s₀ (s₀+j)+i : ℕ) : ℤ) ∈ r')
    (hmem : ∀ y, σ'.mem y = h2q3mrMem σ.mem
      (fun i => ((grp'+4*(s₀+j)+i.val : ℕ) : ℤ))
      (![(o.O.tag (o.gs ⟨s₀+j, hs⟩) : ℤ), (o.O.entry (o.gs ⟨s₀+j, hs⟩) : ℤ),
        (o.O.keys (o.gs ⟨s₀+j, hs⟩) : ℤ), ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ)])
      0 (a+h2q3mrTot o s₀ (s₀+j)) (h2q3mrKc o (s₀+j)) fl y)
    (l1 : σ'.loc 1 = s₀) (l2 : σ'.loc 2 = s₁) (l4 : σ'.loc 4 = grp') (l12 : σ'.loc 12 = o.D.cols)
    (l17 : σ'.loc 17 = o.grp) (l38 : σ'.loc 38 = fl)
    (l72 : σ'.loc 72 = ((a+h2q3mrTot o s₀ (s₀+j+1) : ℕ) : ℤ)) :
    H2Q3MRRecsI o μ r0 s₀ s₁ grp' a fl (j+1) σ' r' := by
  obtain ⟨-, -, -, -, -, -, -, hsame, hr0, hrec⟩ := hI
  set S : Fin o.ng := ⟨s₀+j, hs⟩ with hSdef
  have hIn := h2q3mr_in_succ o s₀ (s₀+j) S rfl
  rw [if_pos (by omega)] at hIn
  unfold H2Q3MRRecsI
  rw [← add_assoc]
  have htk := h2q3mr_tot_kc o s₀ j hs
  have hkc : h2q3mrKc o (s₀+j) = o.O.keys (o.gs S)*o.D.cols := by simp [h2q3mrKc, hs, hSdef]
  have hVP : h2q3mrVP o s₀ a S = a+h2q3mrTot o s₀ (s₀+j) := rfl
  refine ⟨l1, l2, l4, l12, l17, l38, ?_, ?_, hr0.trans hr', ?_⟩
  · exact l72
  · intro y ⟨hy1, hy2⟩
    rw [hIn] at hy2
    have hy2S := hy2 S (Finset.mem_insert_self _ _)
    have hyold : ∀ s ∈ h2q3mrIn o s₀ (s₀+j), y < grp'+4*s.val ∨ grp'+4*s.val+4 ≤ y :=
      fun s hs' => hy2 s (Finset.mem_insert_of_mem hs')
    have hy1' : fl = 0 ∨ y < a ∨ a+h2q3mrTot o s₀ (s₀+j) ≤ y := by omega
    have hold := hsame y ⟨hy1', hyold⟩
    rw [hmem y]
    simp only [h2q3mrMem, hSdef] at hy2S ⊢
    have n1 : ¬ (fl = 1 ∧ a+h2q3mrTot o s₀ (s₀+j) ≤ y ∧ y < a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j)) := by
      omega
    simp only [n1, if_false]
    have e3 : ¬ ((y : ℤ) = ((grp'+4*(s₀+j)+(3 : Fin 4).val : ℕ) : ℤ)) := by simp; omega
    have e2 : ¬ ((y : ℤ) = ((grp'+4*(s₀+j)+(2 : Fin 4).val : ℕ) : ℤ)) := by simp; omega
    have e1 : ¬ ((y : ℤ) = ((grp'+4*(s₀+j)+(1 : Fin 4).val : ℕ) : ℤ)) := by simp; omega
    have e0 : ¬ ((y : ℤ) = ((grp'+4*(s₀+j)+(0 : Fin 4).val : ℕ) : ℤ)) := by simp; omega
    simp only [e0, e1, e2, e3, if_false]
    exact hold
  · intro s hsIn
    rw [hIn] at hsIn
    rcases Finset.mem_insert.1 hsIn with hsS | hold
    · subst hsS
      refine ⟨?_, fun i h0 hi => ?_, fun hf i hi => ⟨?_, ?_⟩⟩
      · intro i hi
        try simp only [List.length_cons, List.length_nil] at hi
        rw [hmem]
        simp only [h2q3mrMem, hVP]
        have hSv : S.val = s₀+j := rfl
        have nz : ¬ (fl = 1 ∧ a+h2q3mrTot o s₀ (s₀+j) ≤ grp'+4*S.val+i ∧ grp'+4*S.val+i < a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j)) := by
          omega
        simp only [nz, if_false]
        interval_cases i <;> simp [hSdef]
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
        have := hp n (by exact_mod_cast hi)
        simpa [hSdef] using this
      · rw [hmem]
        simp only [h2q3mrMem, hVP]
        rw [if_pos ⟨hf, by omega, by rw [← hkc] at hi; omega⟩]
      · exact hz hf i (by rw [← hkc] at hi; exact hi)
    · have hold' := hold
      simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hold'
      obtain ⟨hA, hB, hC⟩ := hrec s hold
      have hlt : s < S := by
        rw [Fin.lt_def]; simp only [hSdef]; omega
      have hv := h2q3mr_vp_lt o s₀ a s S hold'.1 hlt
      have hsl := s.isLt
      refine ⟨?_, h2q3_dense_mono hr' hB, fun hf i hi => ⟨?_, hr' (hC hf i hi).2⟩⟩
      · intro i hi
        try simp only [List.length_cons, List.length_nil] at hi
        rw [hmem]
        simp only [h2q3mrMem, hVP]
        have nz : ¬ (fl = 1 ∧ a+h2q3mrTot o s₀ (s₀+j) ≤ grp'+4*s.val+i ∧ grp'+4*s.val+i < a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j)) := by
          omega
        simp only [nz, if_false]
        have n3 : ¬ ((grp'+4*s.val+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(3 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n2 : ¬ ((grp'+4*s.val+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(2 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n1 : ¬ ((grp'+4*s.val+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(1 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n0 : ¬ ((grp'+4*s.val+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(0 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have := hA i (by simpa using hi)
        simp only [Nat.cast_add, Nat.cast_mul] at n0 n1 n2 n3 ⊢
        simp only [n0, n1, n2, n3, if_false]
        exact this
      · have hj := (hC hf i hi).1
        rw [hmem]
        simp only [h2q3mrMem, hVP]
        have nz : ¬ (fl = 1 ∧ a+h2q3mrTot o s₀ (s₀+j) ≤ h2q3mrVP o s₀ a s+i ∧ h2q3mrVP o s₀ a s+i < a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j)) := by
          omega
        simp only [nz, if_false]
        have hv0 : a ≤ h2q3mrVP o s₀ a s := by unfold h2q3mrVP; omega
        have n3 : ¬ ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(3 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n2 : ¬ ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(2 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n1 : ¬ ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(1 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        have n0 : ¬ ((h2q3mrVP o s₀ a s+i : ℕ) : ℤ) = ((grp'+4*(s₀+j)+(0 : Fin 4).val : ℕ) : ℤ) := by simp; omega
        simp only [Nat.cast_add, Nat.cast_mul] at n0 n1 n2 n3 ⊢
        simp only [n0, n1, n2, n3, if_false]
        exact hj

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: one round of the `RECS` loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5
open APSPResearch.Mix

noncomputable section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)

theorem h2q3mrMem_nat (m : ℕ → ℤ) (B : ℕ) (z0 z1 z2 z3 : ℤ) (base kc fl y : ℕ) :
    h2q3mrMem m (fun i => ((B+i.val : ℕ) : ℤ)) ![z0, z1, z2, z3] 0 base kc fl y =
      if fl = 1 ∧ base ≤ y ∧ y < base+kc then 0
      else if y = B+3 then z3 else if y = B+2 then z2 else if y = B+1 then z1
      else if y = B then z0 else m y := by
  simp only [h2q3mrMem]
  have c3 : ((y : ℤ) = (B : ℤ)+3) ↔ y = B+3 := by omega
  have c2 : ((y : ℤ) = (B : ℤ)+2) ↔ y = B+2 := by omega
  have c1 : ((y : ℤ) = (B : ℤ)+1) ↔ y = B+1 := by omega
  simp [c3, c2, c1]

theorem h2q3mr_round {lim : Limits} {P : Program} {d : ℕ} (hS : Std lim) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (s₀ s₁ grp' a fl j : ℕ) (hfl : fl = 0 ∨ fl = 1) (hgf : o.fr₀ ≤ grp')
    (hga : grp'+4*o.ng ≤ a) (hsp : a+h2q3mrTot o s₀ s₁ ≤ lim.space) (h1n : s₁ ≤ o.ng)
    (hj : s₀+j < s₁) (hgrp : o.grp+5*o.ng ≤ o.fr₀)
    (hd : ∀ i < 5*o.ng, ((o.grp+i : ℕ) : ℤ) ∈ r0)
    (hrd : ∀ s : Fin o.ng, μ (o.grp+5*s.val) = (o.O.tag (o.gs s) : ℤ) ∧
      μ (o.grp+5*s.val+1) = (o.O.entry (o.gs s) : ℤ) ∧ μ (o.grp+5*s.val+2) = (o.O.keys (o.gs s) : ℤ))
    {σ : State} {r : Set ℤ} (h73 : σ.loc 73 = j) (hI : H2Q3MRRecsI o μ r0 s₀ s₁ grp' a fl j σ r) :
    IEnds lim P d h2q3mrRecsBody σ r (120+30*h2q3mrKc o (s₀+j)) fun σ' r' =>
      σ'.loc 73 = j ∧ H2Q3MRRecsI o μ r0 s₀ s₁ grp' a fl (j+1)
        { σ' with loc := Function.update σ'.loc 73 ((j : ℤ)+1) } r' := by
  have hI' := hI
  obtain ⟨g1, g2, g4, g12, g17, g38, g72, hsame, hr0, hrec⟩ := hI
  have hs : s₀+j < o.ng := by omega
  set S : Fin o.ng := ⟨s₀+j, hs⟩ with hSdef
  have hSv : S.val = s₀+j := rfl
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have hw : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hkc : h2q3mrKc o (s₀+j) = o.O.keys (o.gs S)*o.D.cols := by simp [h2q3mrKc, hs, hSdef]
  have htk := h2q3mr_tot_kc o s₀ j hs
  have hkle := h2q3mr_kc_le_tot o s₀ s₁ j hj h1n
  have htmono := h2q3mr_tot_mono o s₀ (s₀+j+1) s₁ (by omega)
  have hbelow : ∀ y < grp', σ.mem y = μ y := fun y hy =>
    hsame y ⟨Or.inr (Or.inl (by omega)), fun s _ => Or.inl (by omega)⟩
  have hdr : ∀ i < 5*o.ng, ((o.grp+i : ℕ) : ℤ) ∈ r := fun i hi => hr0 (hd i hi)
  obtain ⟨hm0, hm1, hm2⟩ := hrd S
  have hgs : o.grp+5*S.val+2 < o.fr₀ := by omega
  have hmem_env : ∀ y, y < o.fr₀ → σ.mem y = μ y := fun y hy => hbelow y (by omega)
  have hlive : ∀ i, i < 3 → ((o.grp+5*S.val+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hdr (5*S.val+i) (by omega); rwa [← add_assoc] at this
  have hc5 : ((5:ℕ):ℤ) ≤ lim.word := by omega
  have hc4 : ((4:ℕ):ℤ) ≤ lim.word := by omega
  have hc2 : ((2:ℕ):ℤ) ≤ lim.word := by omega
  have hc1 : ((1:ℕ):ℤ) ≤ lim.word := by omega
  have hc3 : ((3:ℕ):ℤ) ≤ lim.word := by omega
  have hc0 : ((0:ℕ):ℤ) ≤ lim.word := by omega
  unfold h2q3mrRecsBody
  -- 74 := s
  refine IEnds.setI (z := ((s₀+j : ℕ) : ℤ)) (IPR.addN (IPR.var g1) (IPR.var h73) (hw _ (by omega)))
    (by simp [Expr.cost]; omega) ?_
  intro σ1 e74 hl1 hm1'
  have K1 : ∀ y, y < 72 ∨ y = 73 → σ1.loc y = σ.loc y := fun y hy => hl1 y (by omega)
  -- 75 := grp + 5 s
  refine IEnds.setI (z := ((o.grp+5*S.val : ℕ) : ℤ))
    (IPR.addN (IPR.var (by rw [K1 17 (by omega), g17])) (IPR.mulN (IPR.const hc5) (IPR.var e74)
      (hw _ (by omega))) (hw _ (by omega))) (by simp [Expr.cost]; omega) ?_
  intro σ2 e75 hl2 hm2'
  have K2 : ∀ y, y < 72 ∨ y = 73 → σ2.loc y = σ.loc y := fun y hy => (hl2 y (by omega)).trans (K1 y hy)
  have hE2 : ∀ y, y < o.fr₀ → σ2.mem y = μ y := fun y hy => by rw [hm2', hm1']; exact hmem_env y hy
  -- 76 := keys
  refine IEnds.setI (z := ((o.O.keys (o.gs S) : ℕ) : ℤ))
    (IPR.load (IPR.addN (IPR.var e75) (IPR.const hc2) (hw _ (by omega))) (by omega)
      (by rw [hE2 _ (by omega)]; exact hm2) (by have := hlive 2 (by omega); simpa using this))
    (by simp [Expr.cost]; omega) ?_
  intro σ3 e76 hl3 hm3'
  have K3 : ∀ y, y < 72 ∨ y = 73 → σ3.loc y = σ.loc y := fun y hy => (hl3 y (by omega)).trans (K2 y hy)
  have e75' : σ3.loc 75 = ((o.grp+5*S.val : ℕ) : ℤ) := by rw [hl3 75 (by omega)]; exact e75
  have hE3 : ∀ y, y < o.fr₀ → σ3.mem y = μ y := fun y hy => by rw [hm3']; exact hE2 y hy
  -- 77 := keys*cols
  refine IEnds.setI (z := ((o.O.keys (o.gs S)*o.D.cols : ℕ) : ℤ))
    (IPR.mulN (IPR.var e76) (IPR.var (by rw [K3 12 (by omega), g12])) (hw _ (by omega)))
    (by simp [Expr.cost]; omega) ?_
  intro σ4 e77 hl4 hm4'
  have K4 : ∀ y, y < 72 ∨ y = 73 → σ4.loc y = σ.loc y := fun y hy => (hl4 y (by omega)).trans (K3 y hy)
  have e75'' : σ4.loc 75 = ((o.grp+5*S.val : ℕ) : ℤ) := by rw [hl4 75 (by omega)]; exact e75'
  have e76' : σ4.loc 76 = ((o.O.keys (o.gs S) : ℕ) : ℤ) := by rw [hl4 76 (by omega)]; exact e76
  have hE4 : ∀ y, y < o.fr₀ → σ4.mem y = μ y := fun y hy => by rw [hm4']; exact hE3 y hy
  -- 78 := grp' + 4 s
  refine IEnds.setI (z := ((grp'+4*S.val : ℕ) : ℤ))
    (IPR.addN (IPR.var (by rw [K4 4 (by omega), g4])) (IPR.mulN (IPR.const hc4)
      (IPR.var (by rw [hl4 74 (by omega), hl3 74 (by omega), hl2 74 (by omega)]; exact e74))
      (hw _ (by omega))) (hw _ (by omega))) (by simp [Expr.cost]; omega) ?_
  intro σ5 e78 hl5 hm5'
  have K5 : ∀ y, y < 72 ∨ y = 73 → σ5.loc y = σ.loc y := fun y hy => (hl5 y (by omega)).trans (K4 y hy)
  have e75a : σ5.loc 75 = ((o.grp+5*S.val : ℕ) : ℤ) := by rw [hl5 75 (by omega)]; exact e75''
  have e76a : σ5.loc 76 = ((o.O.keys (o.gs S) : ℕ) : ℤ) := by rw [hl5 76 (by omega)]; exact e76'
  have e77a : σ5.loc 77 = ((o.O.keys (o.gs S)*o.D.cols : ℕ) : ℤ) := by rw [hl5 77 (by omega)]; exact e77
  have e72a : σ5.loc 72 = ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ) := by rw [hl5 72 (by omega), hl4 72 (by omega), hl3 72 (by omega), hl2 72 (by omega), hl1 72 (by omega)]; exact g72
  have hE5 : ∀ y, y < o.fr₀ → σ5.mem y = μ y := fun y hy => by rw [hm5']; exact hE4 y hy
  have hbS : grp'+4*S.val+3 < lim.space := by omega
  -- store 1: tag
  refine IEnds.storeI (b := grp'+4*S.val) (z := (o.O.tag (o.gs S) : ℤ)) (IPR.var e78)
    (IPR.load (IPR.var e75a) (by omega) (by rw [hE5 _ (by omega)]; exact hm0)
      (by have := hlive 0 (by omega); simpa using this))
    (by omega) (by simp [Expr.cost]; omega) ?_
  intro σ6 hl6 hz6 hm6
  have hE6 : ∀ y, y < o.fr₀ → σ6.mem y = μ y := fun y hy => by rw [hm6 y (by omega)]; exact hE5 y hy
  -- store 2: entry
  refine IEnds.storeI (b := grp'+4*S.val+1) (z := (o.O.entry (o.gs S) : ℤ))
    (IPR.addN (IPR.var (by rw [hl6]; exact e78)) (IPR.const hc1) (hw _ (by omega)))
    (IPR.load (IPR.addN (IPR.var (by rw [hl6]; exact e75a)) (IPR.const hc1) (hw _ (by omega)))
      (by omega)
      (by rw [hE6 _ (by omega)]; exact hm1)
      (by have := hlive 1 (by omega); simp only [Set.mem_insert_iff]; exact Or.inr (by simpa using this)))
    (by omega) (by simp [Expr.cost]; omega) ?_
  intro σ7 hl7 hz7 hm7
  have hE7 : ∀ y, y < o.fr₀ → σ7.mem y = μ y := fun y hy => by rw [hm7 y (by omega)]; exact hE6 y hy
  -- store 3: keys
  refine IEnds.storeI (b := grp'+4*S.val+2) (z := (o.O.keys (o.gs S) : ℤ))
    (IPR.addN (IPR.var (by rw [hl7, hl6]; exact e78)) (IPR.const hc2) (hw _ (by omega)))
    (IPR.var (by rw [hl7, hl6]; exact e76a)) (by omega) (by simp [Expr.cost]; omega) ?_
  intro σ8 hl8 hz8 hm8
  have hE8 : ∀ y, y < o.fr₀ → σ8.mem y = μ y := fun y hy => by rw [hm8 y (by omega)]; exact hE7 y hy
  -- store 4: value pointer
  refine IEnds.storeI (b := grp'+4*S.val+3) (z := ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ))
    (IPR.addN (IPR.var (by rw [hl8, hl7, hl6]; exact e78)) (IPR.const hc3) (hw _ (by omega)))
    (IPR.var (by rw [hl8, hl7, hl6]; exact e72a)) (by omega) (by simp [Expr.cost]; omega) ?_
  intro σ9 hl9 hz9 hm9
  have hl9' : ∀ y, σ9.loc y = σ5.loc y := fun y => by rw [hl9, hl8, hl7, hl6]
  set r9 : Set ℤ := insert (((grp'+4*S.val+3 : ℕ)) : ℤ) (insert (((grp'+4*S.val+2 : ℕ)) : ℤ)
      (insert (((grp'+4*S.val+1 : ℕ)) : ℤ) (insert (((grp'+4*S.val : ℕ)) : ℤ) r))) with hr9d
  have hr9 : r ⊆ r9 := fun z hz => by simp [hr9d, hz]
  have hm5c : σ5.mem = σ.mem := by rw [hm5', hm4', hm3', hm2', hm1']
  have hmem9 : ∀ y, σ9.mem y = if y = grp'+4*S.val+3 then ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ)
      else if y = grp'+4*S.val+2 then (o.O.keys (o.gs S) : ℤ)
      else if y = grp'+4*S.val+1 then (o.O.entry (o.gs S) : ℤ)
      else if y = grp'+4*S.val then (o.O.tag (o.gs S) : ℤ) else σ.mem y := by
    intro y
    by_cases h3 : y = grp'+4*S.val+3
    · rw [if_pos h3, h3]; exact hz9
    · rw [if_neg h3, hm9 y h3]
      by_cases h2 : y = grp'+4*S.val+2
      · rw [if_pos h2, h2]; exact hz8
      · rw [if_neg h2, hm8 y h2]
        by_cases h1 : y = grp'+4*S.val+1
        · rw [if_pos h1, h1]; exact hz7
        · rw [if_neg h1, hm7 y h1]
          by_cases h0 : y = grp'+4*S.val
          · rw [if_pos h0, h0]; exact hz6
          · rw [if_neg h0, hm6 y h0, hm5c]
  have hbase : a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j) ≤ lim.space := by omega
  have hl9_38 : σ9.loc 38 = (fl : ℤ) := by
    rw [hl9' 38, hl5 38 (by omega), K4 38 (by omega), g38]
  have hl9_72 : σ9.loc 72 = ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ) := by rw [hl9']; exact e72a
  have hl9_77 : σ9.loc 77 = ((h2q3mrKc o (s₀+j) : ℕ) : ℤ) := by rw [hl9', hkc]; exact e77a
  -- the zero fill
  refine IEnds.iteI (13*h2q3mrKc o (s₀+j)+6)
    (ICR.lt (IPR.const hc0) (IPR.var hl9_38) : ICR lim σ9 _ (.lt (k 0) (v 38)) (((0:ℕ):ℤ) < fl))
    (Q₁ := fun σ' r' => (∀ i, i ≠ 79 → σ'.loc i = σ9.loc i) ∧ r9 ⊆ r' ∧
      (∀ y, σ'.mem y = if fl = 1 ∧ a+h2q3mrTot o s₀ (s₀+j) ≤ y ∧
        y < a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j) then 0 else σ9.mem y) ∧
      (fl = 1 → ∀ i < h2q3mrKc o (s₀+j), ((a+h2q3mrTot o s₀ (s₀+j)+i : ℕ) : ℤ) ∈ r'))
    (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost]; omega) ?_
  · have hf1 : fl = 1 := by simp at ht; omega
    refine (h2q3mr_zloop (σ := σ9) hS (a+h2q3mrTot o s₀ (s₀+j)) (h2q3mrKc o (s₀+j))
      (by rw [hl9_72]) hl9_77 hbase).mono le_rfl ?_
    rintro σ' r' ⟨c1, c2, c3, c4⟩
    refine ⟨c1, c3, fun y => ?_, fun _ i hi => c4 i hi⟩
    rw [c2 y]; simp [hf1]
  · have hf0 : fl = 0 := by simp at ht; omega
    refine IEnds.skip ⟨fun _ _ => rfl, subset_rfl, fun y => ?_, fun h => absurd h (by omega)⟩
    simp [hf0]
  · intro σ10 r10 ⟨c1, c3, c2, c4⟩
    have Kc : ∀ y, y ≠ 79 → σ10.loc y = σ5.loc y := fun y hy => by rw [c1 y hy, hl9']
    have e72b : σ10.loc 72 = ((a+h2q3mrTot o s₀ (s₀+j) : ℕ) : ℤ) := by rw [Kc 72 (by omega)]; exact e72a
    have e77b : σ10.loc 77 = ((h2q3mrKc o (s₀+j) : ℕ) : ℤ) := by rw [Kc 77 (by omega), hkc]; exact e77a
    refine IEnds.setL (z := ((a+h2q3mrTot o s₀ (s₀+j)+h2q3mrKc o (s₀+j) : ℕ) : ℤ))
      (IPR.addN (IPR.var e72b) (IPR.var e77b) (hw _ (by omega))) (by simp [Expr.cost]; omega) ?_
    intro σ11 e72 hl11 hm11
    have Kfin : ∀ y, y < 72 → σ11.loc y = σ.loc y := fun y hy => by
      rw [hl11 y (by omega), Kc y (by omega), hl5 y (by omega), K4 y (by omega)]
    refine ⟨?_, ?_⟩
    · rw [hl11 73 (by omega), Kc 73 (by omega), hl5 73 (by omega), K4 73 (by omega), h73]
    · refine h2q3mr_step o μ r0 s₀ s₁ grp' a fl j hgf hga hs σ _ r r10 hI' (hr9.trans c3) ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro i hi
        refine c3 ?_
        simp only [hr9d, Set.mem_insert_iff]
        interval_cases i <;> simp [hSv]
      · exact c4
      · intro y
        show σ11.mem y = _
        rw [hm11, c2 y, h2q3mrMem_nat, hmem9 y]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 1 = _; rw [Function.update_of_ne (by omega), Kfin 1 (by omega), g1]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 2 = _; rw [Function.update_of_ne (by omega), Kfin 2 (by omega), g2]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 4 = _; rw [Function.update_of_ne (by omega), Kfin 4 (by omega), g4]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 12 = _; rw [Function.update_of_ne (by omega), Kfin 12 (by omega), g12]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 17 = _; rw [Function.update_of_ne (by omega), Kfin 17 (by omega), g17]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 38 = _; rw [Function.update_of_ne (by omega), Kfin 38 (by omega), g38]
      · show Function.update σ11.loc 73 ((j:ℤ)+1) 72 = _; rw [Function.update_of_ne (by omega), e72, htk]; push_cast; ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: `RECS` (`h2Q3MR_recs`)

The loop over the records `[s₀, s₁)` (`h2q3mr_round` per record, the zero fill under flag `1`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5 H2QS
open APSPResearch.Mix

noncomputable section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

theorem h2Q3MR_recs_done : stub_pi% @h2Q3MR_recs.stmt := by
  intro C Q Nb M ε ps
  refine ⟨150, ?_⟩
  intro lim P d x _ hp o μ r σ s₀ s₁ us grp' a w fl hE hS h01 h1n hgf hga hsp hfl hmem hloc h38 h12 h17
  obtain ⟨hn, source, plan, b, hb, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10⟩ := hE
  unfold H2Q3ORoutesAt' at r9
  obtain ⟨-, hg1, hg2, -, -, -, -, hrec, -⟩ := r9
  have hsw := hS.space_le
  have hw : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hsw
  have hd : ∀ i < 5*o.ng, ((o.grp+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hg2 (i : ℤ) (by positivity) (by exact_mod_cast hi)
    simpa using this
  have hrd : ∀ s : Fin o.ng, μ (o.grp+5*s.val) = (o.O.tag (o.gs s) : ℤ) ∧
      μ (o.grp+5*s.val+1) = (o.O.entry (o.gs s) : ℤ) ∧
      μ (o.grp+5*s.val+2) = (o.O.keys (o.gs s) : ℤ) := fun s => by
    have hh := (hrec s).1
    exact ⟨by simpa using hh 0 (by simp), by simpa using hh 1 (by simp),
      by simpa using hh 2 (by simp)⟩
  have hgrp : o.grp+5*o.ng ≤ o.fr₀ := by omega
  have hkt : h2q3mrTot o s₀ s₁ ≤ lim.space := by omega
  have g1 : σ.loc 1 = s₀ := by simpa [h2q3mrFrame] using hloc 1 (by omega)
  have g2 : σ.loc 2 = s₁ := by simpa [h2q3mrFrame] using hloc 2 (by omega)
  have g4 : σ.loc 4 = grp' := by simpa [h2q3mrFrame] using hloc 4 (by omega)
  have g5 : σ.loc 5 = a := by simpa [h2q3mrFrame] using hloc 5 (by omega)
  have hsum := h2q3mr_sum_kc o s₀ s₁ h1n h01
  rw [h2q3mrRecs_eq]
  have hbig : o.ng ≤ lim.space := by omega
  refine IEnds.setI (z := (a : ℤ)) (IPR.var g5) (by simp [Expr.cost]; omega) ?_
  intro σ1 e72 hl1 hm1
  have hz : ∀ y, y ≠ 72 → σ1.loc y = σ.loc y := hl1
  have tot0 : h2q3mrTot o s₀ (s₀+0) = 0 := by
    simp [h2q3mrTot, h2q3mrIn]
  refine IEnds.forSum (i := 73) (hi := v 2 -' v 1) (body := h2q3mrRecsBody)
    (I := fun j σ' r' => H2Q3MRRecsI o μ r s₀ s₁ grp' a fl j σ' r') (n := s₁-s₀)
    (b := fun j => 120+30*h2q3mrKc o (s₀+j)) ?_ ?_ ?_ ?_ (hw _ (by omega)) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, subset_rfl, ?_⟩
    · simp [Function.update_apply, hz 1 (by omega), g1]
    · simp [Function.update_apply, hz 2 (by omega), g2]
    · simp [Function.update_apply, hz 4 (by omega), g4]
    · simp [Function.update_apply, hz 12 (by omega), h12]
    · simp [Function.update_apply, hz 17 (by omega), h17]
    · simp [Function.update_apply, hz 38 (by omega), h38]
    · simp [Function.update_apply, e72]; simpa using tot0
    · intro y _; show σ1.mem y = μ y; rw [hm1]; exact congrFun hmem y
    · intro s hs
      simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      omega
  · intro j σ' r' hj h73 hI
    exact h2q3mr_round o hS μ r s₀ s₁ grp' a fl j hfl hgf hga hsp h1n (by omega) hgrp hd hrd h73 hI
  · intro σ' r' h73 hI
    have e : s₀+(s₁-s₀) = s₁ := by omega
    unfold H2Q3MRRecsI at hI
    rw [e] at hI
    obtain ⟨-, -, -, -, -, -, h72, hsame, hr0, hrc⟩ := hI
    exact ⟨h72, hsame, hr0, hrc⟩
  · intro j σ' r' hj h73 hI
    exact IPR.subN (IPR.var hI.2.1) (IPR.var hI.1) (by omega) (hw _ (by omega))
  · have hle : ∑ j ∈ Finset.range (s₁-s₀), ((v 2 -' v 1).cost+(120+30*h2q3mrKc o (s₀+j))+7) ≤
        ∑ j ∈ Finset.range (s₁-s₀), 150*(h2q3mrKc o (s₀+j)+1) :=
      Finset.sum_le_sum fun j _ => by simp [Expr.cost]; omega
    rw [← Finset.mul_sum] at hle
    simp only [Expr.cost] at hle ⊢
    rw [hsum]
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
# H2 / Q3, owners `pack`: the code and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Frame `[b, r, fr]` with `r = [fr₁, r₀, ng, gdT, rOff, grp, aOff]`, `r₀ = [fr₀, rd, cat, sh,
pre, pol, smpT]`. Writes `[fr+11, rd, cat, sh, pre, pol, smpT, ng, grp, rOff, aOff]` at `fr`
and returns `fr`. Registers `3 r₀, 4 ng, 5 grp, 6 rOff, 7 aOff, 8 rd, 9 cat, 10 sh, 11 pre,
12 pol, 13 smpT, 14 fr'`. -/
def h2q3npkBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 5)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 1 +' k 6)) ;; .set 8 (M (v 3 +' k 1)) ;;
  .set 9 (M (v 3 +' k 2)) ;; .set 10 (M (v 3 +' k 3)) ;; .set 11 (M (v 3 +' k 4)) ;;
  .set 12 (M (v 3 +' k 5)) ;; .set 13 (M (v 3 +' k 6)) ;;
  .set 14 (v 2 +' k 11) ;; h2q3s7cStores 2 0 [14,8,9,10,11,12,13,4,5,6,7] ;; .set 0 (v 2)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3npk_run {b r fr r0 ng grp rOff aOff rd cat sh pre pol smpT : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ}
    (hS : Std lim) (hsp : fr+11 ≤ lim.space) (hrf : r+7 ≤ fr) (h0 : r0+7 ≤ fr)
    (m1 : mem (r+1) = r0) (m2 : mem (r+2) = ng) (m5 : mem (r+5) = grp) (m4 : mem (r+4) = rOff)
    (m6 : mem (r+6) = aOff)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l6 : ((r+6 : ℕ) : ℤ) ∈ live)
    (n1 : mem (r0+1) = rd) (n2 : mem (r0+2) = cat) (n3 : mem (r0+3) = sh) (n4 : mem (r0+4) = pre)
    (n5 : mem (r0+5) = pol) (n6 : mem (r0+6) = smpT)
    (k1 : ((r0+1 : ℕ) : ℤ) ∈ live) (k2 : ((r0+2 : ℕ) : ℤ) ∈ live) (k3 : ((r0+3 : ℕ) : ℤ) ∈ live)
    (k4 : ((r0+4 : ℕ) : ℤ) ∈ live) (k5 : ((r0+5 : ℕ) : ℤ) ∈ live) (k6 : ((r0+6 : ℕ) : ℤ) ∈ live) :
    IEnds lim P d h2q3npkBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live 300 fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧
      Seg σ'.mem fr [((fr+11 : ℕ) : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ),(smpT : ℤ),
        (ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
      (∀ i < 11, ((fr+i : ℕ) : ℤ) ∈ r') ∧ ∀ z, (z < fr ∨ fr+11 ≤ z) → σ'.mem z = mem z := by
  have hw := hS.const_le
  unfold h2q3npkBody
  refine h2q3m1_ld (a := r) hS (by simp [frame]) (by omega) m1 l1 (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m2 l2
    (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m5 l5
    (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m4 l4
    (by omega) ?_
  refine h2q3m1_ld (a := r) hS (by simp [frame, Function.update_apply]) (by omega) m6 l6
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n1 k1
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n2 k2
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n3 k3
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n4 k4
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n5 k5
    (by omega) ?_
  refine h2q3m1_ld (a := r0) hS (by simp [frame, Function.update_apply]) (by omega) n6 k6
    (by omega) ?_
  refine h2q3m1_add (a := fr) hS (by simp [frame, Function.update_apply]) (by omega) (by omega) ?_
  refine IEnds.thenI 67 (h2q3s7c_stores hS 2 [14,8,9,10,11,12,13,4,5,6,7] 0 _ live fr ?_ ?_)
    (by omega) ?_
  · simp [frame, Function.update_apply]
  · simp; omega
  rintro σ2 r2 ⟨hl2, hr2, hc2, ho2⟩
  have hv : IPR lim σ2 r2 (v 2) (fr : ℤ) := IPR.var (by rw [hl2]; simp [frame, Function.update_apply])
  refine IEnds.setL hv (by simp [Expr.cost]) fun σ3 s0 sl sm => ?_
  refine ⟨s0, hr2, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [sm]
    have := (hc2 i (by simpa using hi)).1
    rw [Nat.add_zero] at this
    rw [this]
    interval_cases i <;> simp [hl2, frame, Function.update_apply]
  · intro i hi
    have := (hc2 i (by simpa using hi)).2
    rwa [Nat.add_zero] at this
  · intro z hz
    rw [sm, ho2 z (by simpa using hz)]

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
# H2 / Q3, owners `pack`: the postcondition from the selection record
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

noncomputable section

theorem h2q3npk_smpAt_mono (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {NC smpTab fr fr' : ℕ}
    (hNC : ∀ τ, h2Q3NC (G.fam τ) ≤ NC)
    (h : H2Q3OSmpAt C G sel smp mem live NC smpTab fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hfr : fr ≤ fr') :
    H2Q3OSmpAt C G sel smp mem' live' NC smpTab fr' := by
  obtain ⟨s1, s2, s3⟩ := h
  refine ⟨by omega, h2q3_dense_mono hLive s2, fun τ c hv f => ?_⟩
  have hk : h2Q3ClsCode (G.fam τ) c < NC := lt_of_lt_of_le (h2q3s7c_clsCode_lt (G.fam τ) c) (hNC τ)
  have i1 := h2q3_idx_lt τ.isLt hk
  have i2 := h2q3_idx_lt i1 f.isLt
  obtain ⟨base, e1, e2⟩ := s3 τ c hv f
  obtain ⟨e3, e4, e5⟩ := e2
  refine ⟨base, by rw [hSame _ (by omega)]; exact e1, ?_⟩
  refine ⟨by omega, h2q3_dense_mono hLive e4, fun p => ?_⟩
  obtain ⟨ptr, t1, t2, t3, t4⟩ := e5 p
  have hp := p.isLt
  refine ⟨ptr, t1.congr fun i hi => hSame _ (by simp at hi; omega),
    t2.congr fun i hi => hSame _ (by simp at hi; omega), by omega, h2q3_dense_mono hLive t4⟩

theorem h2q3npk_routes_mono {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T} {sel : Sel C G}
    {smp : SmpAll C G sel} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {descPtr keyPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {grp rOff aOff fr fr' : ℕ}
    (h : H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff
      aOff fr) (hfr : fr ≤ fr') :
    H2Q3ORoutesAt' C hc G sel smp O gs slot descPtr keyPtr rl sk rPtr aPtr mem live grp rOff
      aOff fr' := by
  unfold H2Q3ORoutesAt' at h ⊢
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14⟩ := h
  refine ⟨r1, by omega, r3, by omega, r5, by omega, r7, fun s => ?_, fun z => ?_, fun z => ?_,
    r11, r12, r13, r14⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r8 s
    exact ⟨a1, by omega, a3, by omega, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r9 z
    exact ⟨a1, a2, by omega, a4, a5, a6⟩
  · obtain ⟨a1, a2, a3, a4, a5, a7⟩ := r10 z
    refine ⟨a1, by omega, a3, a4, a5, fun t => ?_⟩
    obtain ⟨kp, b1, b2, b3, b4, b5⟩ := a7 t
    exact ⟨kp, b1, b2, b3, by omega, b5⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `pack`: the stage `frontierH2Q3N_pack_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate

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
# H2 / Q3, b2' `policy`: the rule, formats and procedure specifications

The policy stage `H2Q3OCat → H2Q3OPol` (`frontierH2Q3O_policy`) writes, for every partition `τ`
and every class code `< NC`, the menu action of every unit (two words) and the menu entry.

## The rule (math, noncomputable data, fixed per certificate/menu/`ε`/`F`)

`PolicyGood` and `Dominates` are closed conditions on transcendental functions (binomial
entropies) of the **normalized profile** `p f d = c f d / h_f ∈ [0,1]` (with `F = F₀`,
`L = L₀ = |sizes|-1` on the regular set). A native rule cannot decide them exactly; it reads both
off a finite grid instead:
* `key`: the grid cell `(⌊c f d·Gr/h_f⌋)_{f,d}` in mixed radix `Gr+1` (natural arithmetic only);
* `selT key`, `entT key`: constant tables. For a cell holding some matching valid class `c₀`, the
  policy of `H2MPolExists` at `ε/2` at `c₀`, and the robust entry of `H2MMenuDomR` at `c₀`.
  Uniform continuity of the excesses and of `Z`, `table`, `route` in `p` (compact cube, finitely
  many policies `Fin F₀ → MenuAction`) gives, for `Gr` large, goodness at `ε` and domination at `ε`
  for every class of the cell.
Off `F = F₀ ∧ L = L₀` the rule is a fixed default (nothing is claimed there).

| part | content | size |
|---|---|---|
| Y1 `plits(out)` | straight-line stores of a literal list (the two tables) | S |
| Y2 `pcls(r₀, lt, polTab, entTab, τ, code, ws)` | digits of `code` (as `cdig`), the key (`h_f` from the unit table), copy `2F` action words and the entry | S/M |
| Y3 `pdrv` | header `[NC,polTab,entTab]`, `plits`, all `(τ, code < NC)`, then the record | M |
| math `h2q3op_cont` | uniform continuity on the cube (`continuous_actionBudgetExcess`, `mixCosts`) | M |
| math `h2q3op_bridge` | `meanProf`/`classRate` of a class are those of its normalized profile | S |
| math `h2q3op_rule` | the grid tables (choice per cell) and their property | M |
| math `h2q3op_cost`, `h2q3op_caps` | `T·NC ≤ n+sites+1` (`H2MGeoCap`), constant tables | S, S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The rule -/

/-- The constant data of the native rule, for `F₀` units and `L₀+1` shells. -/
structure H2Q3OPRule (C : MixCert) (F₀ L₀ : ℕ) where
  Gr : ℕ
  hGr : 0 < Gr
  selT : ℕ → Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree
  entT : ℕ → ℕ
  dflt : PriceTreeReplay.MenuAction C.g C.tree

/-- The grid cell of a class: digit `⌊c f d·Gr/h_f⌋` (capped at `Gr`) at position `f(L+1)+d`. -/
def h2Q3OPKey (Gr : ℕ) {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) : ℕ :=
  ∑ f : Fin F, ∑ d : Fin (fam.L+1),
    min Gr ((c f d : ℕ)*Gr/(fam.U f).h)*(Gr+1)^(f.val*(fam.L+1)+d.val)

/-- The number of grid cells. -/
def h2Q3OPS {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : ℕ := (R.Gr+1)^(F₀*(L₀+1))

/-- The policy of the rule. -/
def h2Q3OPSel {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) {F : ℕ} (fam : Mix.UnitFam F)
    (c : fam.Cls) : Fin F → PriceTreeReplay.MenuAction C.g C.tree :=
  fun f => if h : F = F₀ ∧ fam.L = L₀ then R.selT (h2Q3OPKey R.Gr fam c) (Fin.cast h.1 f)
    else R.dflt

/-- The entry of the rule. -/
def h2Q3OPEnt {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) {F : ℕ} (fam : Mix.UnitFam F)
    (c : fam.Cls) : ℕ :=
  if F = F₀ ∧ fam.L = L₀ then R.entT (h2Q3OPKey R.Gr fam c) else 0

/-- The constant tables: per cell `2F₀` action words, then per cell the entry. -/
def h2Q3OPLits {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : List ℤ :=
  (List.range (h2Q3OPS R)).flatMap (fun k => (List.finRange F₀).flatMap fun f =>
    [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)]) ++
  (List.range (h2Q3OPS R)).map fun k => (R.entT k : ℤ)

/-- **The property of the rule** (what `h2q3op_rule` proves): on every matching family with
`F₀` units and units of size `≥ Nh`, every valid class gets a policy good at `ε` and an entry
dominating its rate at `ε`. -/
def H2Q3OPRuleGood (C : MixCert) (M : H2MMenu) (ε : ℝ) (Nh : ℕ) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) : Prop :=
  ∀ {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), F = F₀ →
    (∀ f, Nh ≤ (fam.U f).h) → UnitMatches C fam anchor → fam.ValidCls anchor c →
    PolicyGood C fam (h2Q3OPSel R fam c) c ε ∧ ∃ h : h2Q3OPEnt R fam c < M.entries.length,
      Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C fam (h2Q3OPSel R fam c) c)

/-! ## Objects -/

/-- The objects of the policy stage: the shells record at `r₀` and its contents. -/
structure H2Q3OPObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  L : ℕ
  nmax : ℕ
  rd : ℕ
  frd : ℕ
  cat : ℕ
  sh : ℕ
  pre : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3OPObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)

/-- The input facts: the shells record. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  Seg mem o.r₀ [(o.fr₀ : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ)] ∧
    oracleLightDenseSpan live o.r₀ 5 ∧ o.r₀+5 ≤ o.fr₀ ∧
    H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat
      o.sh o.pre o.r₀

/-- The class-code count. -/
def NC : ℕ := (o.nmax+1)^(o.F*(o.L+1))

/-- The policy written by the stage. -/
def sel {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : Sel C o.G := fun τ c => h2Q3OPSel R (o.G.fam τ) c

/-- The entries written by the stage. -/
def ent {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) : ∀ τ, (o.G.fam τ).Cls → ℕ :=
  fun τ c => h2Q3OPEnt R (o.G.fam τ) c

end H2Q3OPObj

/-- `H2Q3OCat` is `H2Q3OPObj.Rec` for some objects. -/
theorem h2q3op_pre_iff {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3OCat C Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3OPObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨rd,frd,cat,sh,pre,L,nmax,D,hc,F,T,G,h⟩
    exact ⟨⟨D,hc,F,T,G,L,nmax,rd,frd,cat,sh,pre,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨o,rfl,rfl,h⟩
    exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,o.L,o.nmax,o.D,o.hc,o.F,o.T,o.G,h⟩

/-- The native part of the policy output at `r'`: the record `[fr',rd,cat,sh,pre,pol]` and the
tables of the rule's policy and entries (`H2Q3OPolAt`). -/
def H2Q3OPPost (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (r' fr' : ℕ) : Prop :=
  ∃ pol : ℕ, Seg mem r' [(fr' : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(pol : ℤ)] ∧
    oracleLightDenseSpan live r' 6 ∧ r'+6 ≤ fr' ∧
    H2Q3OBase C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.L o.nmax o.rd o.frd o.cat
      o.sh o.pre r' ∧
    H2Q3OPolAt C o.G (o.sel R) (o.ent R) mem live o.NC pol r'

/-- The native part and the cost facts give `H2Q3OPol`. -/
theorem h2q3op_post {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {Nb : ℕ} {M : H2MMenu}
    {ε : ℝ} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {o : H2Q3OPObj C x hp} {mem : ℕ → ℤ}
    {live : Set ℤ} {r' fr' : ℕ} (h : H2Q3OPPost C Q ps R lim hn source plan b hb o mem live r' fr')
    (hg : H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R)) :
    H2Q3OPol C Q Nb M ε ps lim x hp hn source plan b hb mem live r' fr' := by
  obtain ⟨pol,h1,h2,h3,h4,h5⟩ := h
  exact ⟨o.rd,o.frd,o.cat,o.sh,o.pre,pol,o.L,o.nmax,o.NC,o.D,o.hc,o.F,o.T,o.G,o.sel R,o.ent R,
    h1,h2,h3,h4,h5,hg,rfl⟩

/-! ## Sizes, work and words -/

/-- Work of one class code: digits (`(F(L+1)+1)(nmax+2)`, as `cdig`), the key (one division per
digit, by `≤ Gr+1` subtractions), the copy. -/
def h2Q3OPClsW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)
    (Gr : ℕ) : ℕ :=
  (o.F*(o.L+1)+1)*(o.nmax+2)*(Gr+2)+2*o.F+2

/-- The stage work. -/
def h2Q3OPWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  o.T*o.NC*(h2Q3OPClsW o R.Gr+1)+(h2Q3OPLits R).length+o.F*(o.L+1)+1

/-- The stage cells: the tables, the literal tables, the scratch, the header and the record. -/
def h2Q3OPCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  16+(h2Q3OPLits R).length+o.T*o.NC*(2*o.F+1)+o.F*(o.L+1)

/-- The word bound: codes and pointers, products `digit·Gr`, keys `< S`, the literals. -/
def h2Q3OPWord {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) : ℕ :=
  (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+R.Gr+2)+((h2Q3OPLits R).map Int.natAbs).sum+
    (R.dflt.1.val+R.dflt.2.val)

/-! ## Linking -/

/-- Entry addresses of the policy procedures. -/
structure H2Q3OPAddr where
  lits : ℕ
  pcls : ℕ
  driver : ℕ

/-- A relocatable part of the policy library (as `H2Q3NIPart`). -/
structure H2Q3OPPart (m : ℕ) (own : H2Q3OPAddr → Fin m → ℕ)
    (Need Give : H2Q3OPAddr → Program → Prop) where
  lib : H2Q3OPAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3OPAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications -/

/-- (Y1) `plits(out)`: the literal list `lits` at `out` (straight-line stores). -/
def H2Q3OPLitsSpec (c : ℕ) (lits : List ℤ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (out : ℕ),
    out+lits.length ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    (∀ v ∈ lits, ((v.natAbs : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.lits d [(out : ℤ)] μ r (c*(lits.length+1))
      (fun _ μ' r' => SameOutside μ μ' out lits.length ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out lits.length ∧ Seg μ' out lits)

/-- (Y2) `pcls(r₀, lt, polTab, entTab, τ, code, ws)`: the slots of `(τ, code)`, with the literal
tables at `lt`: the action words of `h2Q3OPSel` and the entry `h2Q3OPEnt` of the class
`h2Q3ClsOf code`. -/
def H2Q3OPClsSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c : ℕ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OPObj C x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (lt polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Seg mem lt (h2Q3OPLits R) →
    oracleLightDenseSpan live lt (h2Q3OPLits R).length → code < o.NC →
    o.fr₀ ≤ lt → o.fr₀ ≤ polTab → polTab+o.T*o.NC*o.F*2 ≤ ws → o.fr₀ ≤ entTab →
    lt+(h2Q3OPLits R).length ≤ polTab → lt+(h2Q3OPLits R).length ≤ entTab →
    entTab+o.T*o.NC ≤ ws → lt+(h2Q3OPLits R).length ≤ ws →
    polTab+o.T*o.NC*o.F*2 ≤ entTab → ws+o.F*(o.L+1)+4 ≤ lim.space →
    Std lim → d+4 ≤ lim.depth → ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.pcls d [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),
      (ws : ℤ)] mem live (c*h2Q3OPClsW o R.Gr)
      (fun _ μ' r' =>
        SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
          (y < polTab+(τ.val*o.NC+code)*o.F*2 ∨ polTab+(τ.val*o.NC+code+1)*o.F*2 ≤ y) ∧
          y ≠ entTab+τ.val*o.NC+code) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
        oracleLightDenseSpan r' (entTab+τ.val*o.NC+code) 1 ∧
        μ' (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
        ∀ f : Fin o.F, Seg μ' (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
          [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
            ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)])

/-- (Y3) **The stage body** at `driver`: cells below `fr₀` unchanged, the record is the top six
cells, `H2Q3OPPost` (the class codes `< NC` with `h2Q3S_clsOf_code_done` give `H2Q3OPolAt`). -/
def H2Q3OPDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c : ℕ) (A : H2Q3OPAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3OPObj C x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3OPCells R o ≤ lim.space → ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3OPWork R o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+6 ≤ o.fr₀+h2Q3OPCells R o ∧
        out.mem r' = ((r'+6 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3OPPost C Q ps R lim hn source plan b hb o out.mem live' r' (r'+6)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
* native: Y1 `h2q3op_y1_lits` (S, ~120), Y2 `h2q3op_y2_pcls` (S/M, ~300), Y3 `h2q3op_y3_driver`
  (M, ~350);
* math: `h2q3op_cont` (M, ~250), `h2q3op_rule` (M, ~300, includes the `meanProf`/`classRate`
  bridge), `h2q3op_cost` (S, ~100), `h2q3op_caps` (S, ~120).

Proved here: `h2q3op_good` (the regular-set facts from the rule), `h2q3op_kit`,
`H2Q3OPKit.driver_spec`, `h2q3opStage`, `frontierH2Q3O_policy_of_parts`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Math parts -/

/-- The mean profile of the units of action `a`, from a normalized profile `p`. -/
def h2Q3OPMean (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) (a : PriceTreeReplay.MenuAction C.g C.tree) : List ℝ :=
  List.ofFn fun d : Fin (L₀+1) =>
    (∑ f ∈ Finset.univ.filter (fun f => sel f = a), p f d)/
      (Finset.univ.filter fun f => sel f = a).card

/-- The budget excesses of a policy at a normalized profile (`PolicyGood` is `≤ ε` for all `i`). -/
def h2Q3OPExc (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) (i : Fin 3) : ℝ :=
  ∑ a, partWeight sel a*
    PriceTreeReplay.actionBudgetExcess C.g (h2Q3OPMean C sel p a) a.action i

/-- The class rate of a policy at a normalized profile (as `classRate`). -/
def h2Q3OPRate (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (p : Fin F₀ → Fin (L₀+1) → ℝ) : ClassRate :=
  let r := fun a : PriceTreeReplay.MenuAction C.g C.tree =>
    Mix.actionRates C.g a.action (h2Q3OPMean C sel p a)
  let lam := partWeight sel
  let z := fun a => max 0 (r a).group
  ⟨Mix.mixZBar Finset.univ lam z, ∑ a, lam a*(r a).table, ∑ a, lam a*(r a).route,
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.a : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.k : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => ((r a).W : ℝ))⟩

set_option linter.unusedVariables false in
def h2q3op_cont.stmt (C : MixCert) (F₀ L₀ : ℕ) (η : ℝ) (hη : 0 < η) (_ : ∃ δ : ℝ, 0 < δ ∧
    ∀ (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree) (p p' : Fin F₀ → Fin (L₀+1) → ℝ),
      (∀ f d, 0 ≤ p f d ∧ p f d ≤ 1) → (∀ f d, 0 ≤ p' f d ∧ p' f d ≤ 1) →
      (∀ f d, |p f d-p' f d| ≤ δ) →
      (∀ i, |h2Q3OPExc C sel p i-h2Q3OPExc C sel p' i| ≤ η) ∧
      |(h2Q3OPRate C sel p).Z-(h2Q3OPRate C sel p').Z| ≤ η ∧
      |(h2Q3OPRate C sel p).table-(h2Q3OPRate C sel p').table| ≤ η ∧
      |(h2Q3OPRate C sel p).route-(h2Q3OPRate C sel p').route| ≤ η) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **The rule.** Proof outline:
* bridge (S): for `fam` with `F = F₀`, `fam.L = L₀ := |sizes|-1` (`UnitMatches`) and the
  normalized profile `p f d = c f d/h_f ∈ [0,1]` (`ValidCls`: `c f d ≤ shellSize ≤ h`;
  `h_f ≥ 1` once `Nh ≥ 1`, else both sides use `x/0 = 0`), `meanProf fam sel c a =
  h2Q3OPMean C sel p a` and `classRate C fam sel c` has the `Z`, `table`, `route` of
  `h2Q3OPRate C sel p` (after `Fin.cast`);
* `κ` from `hDomR`; `δ` from `h2q3op_cont` at `η := min (ε/2) κ`; `Gr := ⌈1/δ⌉₊+1`;
* two classes with the same key have `|p-p'| ≤ 1/Gr < δ` coordinatewise (floor digits);
* per key with some realizing matching valid class `(fam₀, c₀)` (`Classical.choose`): `selT key`
  the `hPolE` policy of `fam₀` at `c₀` (good at `ε/2`), `entT key` the `hDomR` entry at
  `(fam₀, selT key, c₀)`; then every class of the key is good at `ε/2+ε/2` and its rate is
  within `κ`, so the entry dominates it. -/
def h2q3op_rule.stmt (C : MixCert) (M : H2MMenu) (ε : ℝ) (F Nh : ℕ) (hDomR : H2MMenuDomR C M ε Nh)
    (hPolE : H2MPolExists C F Nh (ε/2)) (hε : 0 < ε) (_ :
    ∃ R : H2Q3OPRule C F (C.g.sizes.length-1), H2Q3OPRuleGood C M ε Nh R) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **The regular-set clock**: `T·NC ≤ n+sites+1` (`H2MGeoCap`, every input),
`F(L+1)(nmax+2) ≤ polylog`, the literal tables are a constant; `h2Env ≥ n²` (`h2EnvU_le`). -/
def h2q3op_cost.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (_ : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OPWork R o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **Every-input caps** (`H2MGeoCap`: `T·NC ≤ n+sites+1`, `F ≤ sites`, `L+1 ≤ |sizes|`,
`nmax ≤ n+sites`). -/
def h2q3op_caps.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OPWork R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPCells R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPWord R x hp ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    Prop := True

/-- **The regular-set facts** of the rule's policy and entries: regularity at `Nb ≥ Q.N`
gives the a2 facts (`F = Q.F = F₀`, unit sizes, `UnitMatches`), and the rule property applies. -/
theorem h2q3op_good {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {M : H2MMenu} {ε : ℝ}
    {Nb F₀ L₀ Nh : ℕ} {R : H2Q3OPRule C F₀ L₀} (hR : H2Q3OPRuleGood C M ε Nh R) (hQF : Q.F = F₀)
    (hQh : Q.Nh = Nh) (hQN : Q.N ≤ Nb) {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3OPObj C x hp} (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R) := by
  intro hReg τ c hv
  obtain ⟨-,-,-,-,hDA,-,-,-⟩ := hRec
  obtain ⟨-,-,-,-,hRegF⟩ := hDA
  obtain ⟨hF,-,hNh,hUM,-⟩ := hRegF ⟨le_trans hQN hReg.1,hReg.2⟩
  exact hR (o.G.fam τ) o.D.anchor c (hF.trans hQF) (fun f => hQh ▸ hNh τ f) (hUM τ) hv

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (Y1, S) `plits`: straight-line stores of a literal list; the constant does not depend on
the list. -/
def h2q3op_y1_lits.stmt (_ : ∃ c : ℕ, ∀ lits : List ℤ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec c lits))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (Y2, S/M) `pcls`. -/
def h2q3op_y2_pcls.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (_ : ∃ c : ℕ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (Y3, M) the driver: from `fr₀` the literal tables (`plits`), `polTab` (`T·NC·F·2`),
`entTab` (`T·NC`), the header `[NC,polTab,entTab]` at `pol`, the scratch, then the record. -/
def h2q3op_y3_driver.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) (c1 c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3OPPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
      (H2Q3OPDriverSpec C Q ps R c))) :
    Prop := True

/-! ## The kit -/

/-- All policy parts with their constants. -/
structure H2Q3OPKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {F₀ L₀ : ℕ}
    (R : H2Q3OPRule C F₀ L₀) where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X1 : H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec c1 (h2Q3OPLits R))
  X2 : H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R c2)
  X3 : H2Q3OPPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
    (H2Q3OPDriverSpec C Q ps R c3)


namespace H2Q3OPKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  (K : H2Q3OPKit C Q ps R)

def o2 : ℕ := K.X1.len
def o3 : ℕ := K.o2+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3OPAddr where
  lits := base+K.X1.ent 0
  pcls := base+K.o2+K.X2.ent 0
  driver := base+K.o3+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3OPDriverSpec C Q ps R K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X1.hlen, K.X2.hlen] at h2 h3
  have g1 : H2Q3OPLitsSpec K.c1 (h2Q3OPLits R) A P :=
    K.X1.spec A P base (fun i => by fin_cases i; rfl) h1 trivial
  have g2 : H2Q3OPClsSpec C Q ps R K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2]) h2) trivial
  exact K.X3.spec A P (base+K.o3) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h3) ⟨g1, g2⟩

end H2Q3OPKit

/-! ## The stage -/

set_option maxHeartbeats 4000000 in
def h2q3opStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) (K : H2Q3OPKit C Q ps R) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OPWork R o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OPWork R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPCells R o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OPWord R x hp ≤ polyBound s k (foldedScratchOracleTask.pars x))
    (hgood : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OPObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      H2Q3OPolGood C Nb M ε o.G (o.sel R) (o.ent R)) :
    H2QStage (H2Q3OCat C Q ps) (H2Q3OPol C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o3+K.X3.ent 0
  K := K.c3*(K₁+1)
  N := N
  g pars := K.c3*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3op_pre_iff.mp hPre
    obtain ⟨hWk, hCl, hWd⟩ := hcap lim x hp hn source plan b hb mem live o hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live o hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (hwd _ hWd)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+6, ?_, hexec, hret, hfr, by omega,
      (show r'+6 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep,
      h2q3op_post hVals (hgood lim x hp hn source plan b hb mem live o hRec)⟩
    · simpa [H2Q3OPKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3OPWork R o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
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
# H2 / Q3, `policy`: atoms of the shells record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The atoms of the record: `F ≥ 1`, `T ≥ 1`, `F ≤ sites`, `L+1 ≤ |sizes|`, `T·NC ≤ n+sites+1`,
`nmax+1 ≤ NC`, and `F = Q.F` on the regular set. -/
theorem h2q3opx_atoms {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3OPObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < o.F ∧ o.F ≤ h2QSites x hp ∧ 0 < o.T ∧ o.L+1 ≤ C.g.sizes.length ∧
    o.T*o.NC ≤ x.n+h2QSites x hp+1 ∧ o.nmax+1 ≤ o.NC ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) → o.F = Q.F) := by
  obtain ⟨-, -, -, -, hD, hLn, -⟩ := h
  obtain ⟨hF, -, hcap, -, hreg⟩ := hD
  have hT : 0 < o.T := by
    by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  have hτ0 : Fin o.T := ⟨0, hT⟩
  have hLℓ : o.L+1 ≤ C.g.sizes.length := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ o.F*(o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : o.nmax+1 ≤ o.NC := by
    show _ ≤ (o.nmax+1)^(o.F*(o.L+1))
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  exact ⟨hF, hcap.1, hT, hLℓ, hcap2, hpow, fun hR => (hreg hR).1⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the regular-set clock (`h2q3op_cost_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx_arith (T NC A F nm G Ln q ℓ S : ℕ) (hT : 1 ≤ T) (hTN : T*NC ≤ S)
    (hA : A ≤ q*ℓ) (hF : F ≤ q) (hnm : nm+2 ≤ NC+1) :
    T*NC*((A+1)*(nm+2)*(G+2)+2*F+2+1)+Ln+A+1 ≤
      ((q*ℓ+1)*(G+2)+2*q+3+Ln+q*ℓ+1)*(S+1)^2 := by
  have hNC : NC ≤ S := (Nat.le_mul_of_pos_left NC hT).trans hTN
  have h1 : (A+1)*(nm+2)*(G+2) ≤ (q*ℓ+1)*(S+1)*(G+2) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
  have h2 : T*NC*((A+1)*(nm+2)*(G+2)+2*F+2+1) ≤ S*((q*ℓ+1)*(S+1)*(G+2)+(2*q+3)) :=
    Nat.mul_le_mul hTN (by omega)
  have h3 : S*((q*ℓ+1)*(S+1)*(G+2)+(2*q+3)) ≤
      (q*ℓ+1)*(G+2)*(S+1)^2+(2*q+3)*(S+1)^2 := by
    have : S ≤ S+1 := by omega
    have e : (q*ℓ+1)*(S+1)*(G+2) = (q*ℓ+1)*(G+2)*(S+1) := by ring
    rw [e]
    generalize (q*ℓ+1)*(G+2) = X
    generalize 2*q+3 = Y
    have a1 : S*(X*(S+1)) ≤ (S+1)*(X*(S+1)) := Nat.mul_le_mul_right _ this
    have a2 : S*Y ≤ (S+1)^2*Y := by
      have : S ≤ (S+1)^2 := by nlinarith
      exact Nat.mul_le_mul_right _ this
    calc S*(X*(S+1)+Y) = S*(X*(S+1))+S*Y := by ring
      _ ≤ (S+1)*(X*(S+1))+(S+1)^2*Y := Nat.add_le_add a1 a2
      _ = X*(S+1)^2+Y*(S+1)^2 := by ring
  have h4 : Ln+A+1 ≤ (Ln+q*ℓ+1)*(S+1)^2 := by
    have : 1 ≤ (S+1)^2 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  nlinarith

theorem h2q3op_cost_done : stub_pi% @h2q3op_cost.stmt := by
  intro C Q ps F₀ L₀ R
  set q := Q.F
  set ℓ := C.g.sizes.length
  set Ln := (h2Q3OPLits R).length
  refine ⟨((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*795^2, Q.N, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hReg
  obtain ⟨hF0, hFS, hT0, hLℓ, hTN, hnm, hFq⟩ := h2q3opx_atoms o hRec
  have hF := hFq hReg
  have hA : o.F*(o.L+1) ≤ q*ℓ := by rw [hF]; exact Nat.mul_le_mul_left _ hLℓ
  have hw := h2q3opx_arith o.T o.NC (o.F*(o.L+1)) o.F o.nmax R.Gr Ln q ℓ _ hT0 hTN hA
    (le_of_eq hF) (by omega)
  have hw' : h2Q3OPWork R o ≤ ((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*(x.n+h2QSites x hp+1+1)^2 := by
    unfold h2Q3OPWork h2Q3OPClsW
    exact hw
  -- sites ≤ 768 n + 24 on the regular set
  obtain ⟨hNn, hSblk, hp2, hpn⟩ := hReg
  have hS : x.s = fullFoldWitnessBlock x.n := hSblk
  have hn1 : 1 ≤ x.n := hn
  have h4 := h2Q3S_four_mid_le x hp hS hp2 hpn hn1
  have h4' : 4^(mid x hp) ≤ 32*x.n := by exact_mod_cast h4
  have hm : mid x hp < 4^(mid x hp) := Nat.lt_pow_self (by norm_num)
  have hsites : (h2QSites x hp : ℝ) ≤ 24*((mid x hp : ℝ)+1) := h2Q3_sites_le x hp
  have hsites' : h2QSites x hp ≤ 24*(mid x hp+1) := by exact_mod_cast hsites
  have hsn : x.n+h2QSites x hp+1+1 ≤ 795*x.n := by omega
  have hsq : (x.n+h2QSites x hp+1+1)^2 ≤ 795^2*(x.n^2) := by
    calc _ ≤ (795*x.n)^2 := Nat.pow_le_pow_left hsn 2
      _ = _ := by ring
  have henv : x.n^2 ≤ h2Env (foldedScratchOracleTask.pars x) := by
    refine le_trans ?_ (h2EnvU_le _)
    unfold h2EnvU
    exact Nat.le_mul_of_pos_right _ (by omega)
  calc h2Q3OPWork R o ≤ _ := hw'
    _ ≤ ((q*ℓ+1)*(R.Gr+2)+2*q+3+Ln+q*ℓ+1)*(795^2*(x.n^2)) := Nat.mul_le_mul_left _ hsq
    _ ≤ _ := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the every-input caps (`h2q3op_caps_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The inner factor of the work, from `F, ℓ ≤ W`. -/
theorem h2q3opx_inner (F ℓ G Ln W : ℕ) (hW : 1 ≤ W) (hF : F ≤ W) (hl : ℓ ≤ W) :
    (F*ℓ+1)*(G+2)+2*F+3+Ln+F*ℓ+1 ≤ (2*(G+2)+5+Ln+2)*W^2 := by
  have a1 : F*ℓ ≤ W^2 := by nlinarith [Nat.mul_le_mul hF hl]
  have a2 : W ≤ W^2 := by nlinarith
  have a3 : 1 ≤ W^2 := Nat.one_le_pow _ _ hW
  have a4 : (F*ℓ+1)*(G+2) ≤ (2*W^2)*(G+2) := Nat.mul_le_mul_right _ (by omega)
  nlinarith [Nat.mul_le_mul_left Ln a3]

theorem h2q3op_caps_done : stub_pi% @h2q3op_caps.stmt := by
  intro C Q ps F₀ L₀ R
  set ℓ := C.g.sizes.length with hℓ
  set Ln := (h2Q3OPLits R).length
  set LS := ((h2Q3OPLits R).map Int.natAbs).sum
  set DS := R.dflt.1.val+R.dflt.2.val
  set G := R.Gr
  obtain ⟨Ktot, hK⟩ : ∃ K, K = (2*(G+2)+5+Ln+2)+(16+Ln+4)+(h2Q3OPS R+G+2+LS+DS) := ⟨_, rfl⟩
  refine ⟨Ktot+4*ℓ+226, 50, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  obtain ⟨hF0, hFS, hT0, hLℓ, hTN, hnm, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = (x.n+2)*W := ⟨_, rfl⟩
  have hSZ : x.n+h2QSites x hp+2 ≤ Z := by
    rw [hZd]
    calc x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by
          nlinarith only [Nat.zero_le (x.n*h2QSites x hp)]
      _ ≤ _ := Nat.mul_le_mul_left _ hS1
  have hW1' : 1 ≤ W := by omega
  obtain ⟨X, hXd⟩ : ∃ X, X = Z^2*W^2 := ⟨_, rfl⟩
  have hZ1 : 1 ≤ Z := by omega
  have hZX : Z ≤ X := by
    rw [hXd]
    calc Z ≤ Z^2 := Nat.le_self_pow (by norm_num) Z
      _ ≤ Z^2*W^2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hZ2X : Z^2 ≤ X := by
    rw [hXd]; exact Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
  have hW2X : W^2 ≤ X := by
    rw [hXd]; exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  have hX1 : 1 ≤ X := by omega
  have hFW : o.F ≤ W := by omega
  have hWork : h2Q3OPWork R o ≤ Ktot*X := by
    have hw := h2q3opx_arith o.T o.NC (o.F*(o.L+1)) o.F o.nmax G Ln o.F ℓ _ hT0 hTN
      (Nat.mul_le_mul_left _ (by omega)) le_rfl (by omega)
    have hin := h2q3opx_inner o.F ℓ G Ln W hW1' hFW (by omega)
    have h2 : (x.n+h2QSites x hp+1+1)^2 ≤ Z^2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : h2Q3OPWork R o ≤ ((2*(G+2)+5+Ln+2)*W^2)*Z^2 := by
      unfold h2Q3OPWork h2Q3OPClsW
      exact hw.trans (Nat.mul_le_mul hin h2)
    have e : ((2*(G+2)+5+Ln+2)*W^2)*Z^2 = (2*(G+2)+5+Ln+2)*X := by rw [hXd]; ring
    rw [e] at h3
    exact h3.trans (Nat.mul_le_mul_right _ (by omega))
  have hWW : W ≤ W^2 := Nat.le_self_pow (by norm_num) W
  have hCells : h2Q3OPCells R o ≤ Ktot*X := by
    unfold h2Q3OPCells
    have e1 : o.T*o.NC*(2*o.F+1) ≤ Z*(3*W^2) :=
      Nat.mul_le_mul (hTN.trans (by omega)) (by omega)
    have e2 : o.F*(o.L+1) ≤ W^2 := by
      have := Nat.mul_le_mul hFW (show o.L+1 ≤ W by omega)
      rw [sq]; exact this
    have e3 : Z*(3*W^2) ≤ 3*X := by
      have : Z*W^2 ≤ Z^2*W^2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) Z)
      rw [hXd]; linarith
    have e4 : (16+Ln)*1 ≤ (16+Ln)*X := Nat.mul_le_mul_left _ hX1
    have e5 : (16+Ln+4)*X ≤ Ktot*X := Nat.mul_le_mul_right _ (by omega)
    linarith
  have hWord : h2Q3OPWord R x hp ≤ Ktot*X := by
    show (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+G+2)+LS+DS ≤ _
    have h2 : (x.n+h2QSites x hp+2)^2 ≤ Z^2 := Nat.pow_le_pow_left hSZ 2
    have h3 := Nat.mul_le_mul h2 (le_refl (h2Q3OPS R+G+2))
    have h4 := Nat.mul_le_mul_left (h2Q3OPS R+G+2) hZ2X
    have e4 : LS*1 ≤ LS*X := Nat.mul_le_mul_left _ hX1
    have e4' : DS*1 ≤ DS*X := Nat.mul_le_mul_left _ hX1
    have e5 : (h2Q3OPS R+G+2+LS+DS)*X ≤ Ktot*X := Nat.mul_le_mul_right _ (by omega)
    linarith
  -- the polynomial atom
  have pbZ : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (1+(ℓ+56)) (1+12) Z := by
    rw [hZd]; exact h2q3nsmPB_mul pbn pbW
  have pbX : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod
      ((1+(ℓ+56))*2+(ℓ+56)*2) ((1+12)*2+12*2) X := by
    rw [hXd]; exact h2q3nsmPB_mul (h2q3nsmPB_pow 2 pbZ) (h2q3nsmPB_pow 2 pbW)
  have pbK : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod Ktot 0 Ktot :=
    h2q3nsmPB_const (Nat.lt_two_pow_self).le hQ
  have pbA := h2q3nsmPB_mul pbK pbX
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ (by omega) (by omega) (h2q3nsmPB_le ?_ pbA))
    assumption

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part A: requests of one run share their table

Requests with equal query word and tag have equal route lists, and equal selection conditions.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

/-- The route descriptors depend on `z` through query and tag only. -/
theorem nsd_rte_congr {z z' : Fin (h2QReqs x hp)} (hq : o.D.query z = o.D.query z')
    (hr : o.D.request z = o.D.request z') (e : List ℤ) : h2Q3NRte o z e ↔ h2Q3NRte o z' e := by
  have ht : o.tau z = o.tau z' := by simp only [H2Q3NObj.tau, hq]
  unfold h2Q3NRte
  generalize o.tau z = τ at *
  generalize o.tau z' = τ' at *
  generalize o.D.query z = q at *
  generalize o.D.query z' = q' at *
  generalize o.D.request z = r at *
  generalize o.D.request z' = r' at *
  subst ht hq hr
  exact Iff.rfl

/-- The owner descriptors depend on `z` through query and tag only. -/
theorem nsd_ownD_congr {z z' : Fin (h2QReqs x hp)} (hq : o.D.query z = o.D.query z')
    (hr : o.D.request z = o.D.request z') (β : o.D.Base) : h2Q3NOwnD o z β = h2Q3NOwnD o z' β := by
  have ht : o.tau z = o.tau z' := by simp only [H2Q3NObj.tau, hq]
  unfold h2Q3NOwnD
  generalize o.tau z = τ at *
  generalize o.tau z' = τ' at *
  generalize o.D.query z = q at *
  generalize o.D.query z' = q' at *
  generalize o.D.request z = r at *
  generalize o.D.request z' = r' at *
  subst ht hq hr
  rfl

/-- Two increasing lists with the same descriptor sets are equal. -/
theorem nsd_list_eq {ng : ℕ} (gd : Fin ng → List ℤ) (hgd : ∀ s s' : Fin ng, s < s' → gd s < gd s')
    (l l' : List (Fin ng)) (h1 : l.Pairwise (· < ·)) (h2 : l'.Pairwise (· < ·))
    (hmem : ∀ e, (∃ s ∈ l, gd s = e) ↔ (∃ s ∈ l', gd s = e)) : l = l' := by
  have hinj : ∀ s s' : Fin ng, gd s = gd s' → s = s' := fun s s' h => by
    rcases lt_trichotomy s s' with hl | hl | hl
    · exact absurd (h ▸ hgd s s' hl) (lt_irrefl _)
    · exact hl
    · exact absurd (h ▸ hgd s' s hl) (lt_irrefl _)
  have hiff : ∀ s, s ∈ l ↔ s ∈ l' := fun s => by
    constructor
    · intro hs
      obtain ⟨s', hs', he⟩ := (hmem (gd s)).1 ⟨s, hs, rfl⟩
      rwa [← hinj _ _ he]
    · intro hs
      obtain ⟨s', hs', he⟩ := (hmem (gd s)).2 ⟨s, hs, rfl⟩
      rwa [← hinj _ _ he]
  have nd1 : l.Nodup := h1.imp ne_of_lt
  have nd2 : l'.Nodup := h2.imp ne_of_lt
  exact List.Perm.eq_of_pairwise (fun a b _ _ h h' => absurd (lt_trans h h') (lt_irrefl _)) h1 h2 ((List.perm_ext_iff_of_nodup nd1 nd2).2 hiff)

/-- The route lists of two requests with the same query and tag agree. -/
theorem nsd_rl_eq {ng : ℕ} (gd : Fin ng → List ℤ) (hgd : ∀ s s' : Fin ng, s < s' → gd s < gd s')
    (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (hp1 : ∀ z, (rl z).Pairwise (· < ·))
    (hp2 : ∀ z e, (∃ s ∈ rl z, gd s = e) ↔ h2Q3NRte o z e)
    {z z' : Fin (h2QReqs x hp)} (hq : o.D.query z = o.D.query z')
    (hr : o.D.request z = o.D.request z') : rl z = rl z' :=
  nsd_list_eq gd hgd _ _ (hp1 z) (hp1 z') fun e => by
    rw [hp2, hp2, nsd_rte_congr o hq hr]

/-- The selection conditions of two requests with the same query and tag agree. -/
theorem nsd_selCond_congr {ng : ℕ} (gd : Fin ng → List ℤ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (mem : ℕ → ℤ) (grp : ℕ)
    {z z' : Fin (h2QReqs x hp)} (hq : o.D.query z = o.D.query z')
    (hr : o.D.request z = o.D.request z') (hrl : rl z = rl z')
    (t : Fin (rl z).length) (t' : Fin (rl z').length) (ht : t.val = t'.val) (k : ℕ) :
    h2Q3NSelCond o gd rl mem grp z t k ↔ h2Q3NSelCond o gd rl mem grp z' t' k := by
  have hget : (rl z).get t = (rl z').get t' := by
    simp only [List.get_eq_getElem]
    exact List.getElem_of_eq hrl _ |>.trans (by simp [ht])
  have ht : o.tau z = o.tau z' := by simp only [H2Q3NObj.tau, hq]
  have ha : o.D.anchors o.hc z = o.D.anchors o.hc z' := by
    unfold H2ADict.anchors
    generalize o.hc z = c
    generalize o.hc z' = c'
    revert c c'
    rw [hq]
    intro c c'
    rfl
  unfold h2Q3NSelCond
  simp only [hget, fun β => nsd_ownD_congr o hq hr β]
  generalize o.tau z = τ at *
  generalize o.tau z' = τ' at *
  generalize o.D.query z = q at *
  generalize o.D.query z' = q' at *
  generalize o.D.request z = r at *
  generalize o.D.request z' = r' at *
  generalize o.D.anchors o.hc z = A at *
  generalize o.D.anchors o.hc z' = A' at *
  subst ht hq hr ha
  exact Iff.rfl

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part B: `H2Q3NSelAt` from the run tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The route lists of requests with equal query and tag agree (from the keys record). -/
theorem nsd_rl_eq_of_rec (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    {z z' : Fin (h2QReqs x hp)} (hq : k.o.D.query z = k.o.D.query z')
    (hr : k.o.D.request z = k.o.D.request z') : k.rl z = k.rl z' := by
  obtain ⟨-, -, -, -, -, -, -, -, hgd, -, hrz, -⟩ := h
  exact nsd_rl_eq k.o k.gd hgd k.rl (fun z => (hrz z).2.2.2.1) (fun z e => (hrz z).2.2.2.2 e) hq hr

/-- **`H2Q3NSelAt` from the run tables** (`0 < cols`): request `z` shares the table `ap z` of its
run's first request `rep z`. -/
theorem nsd_selAt (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (aOff r' : ℕ) (μ : ℕ → ℤ) (live' : Set ℤ) (hcols : 0 < k.o.D.cols)
    (rep : Fin (h2QReqs x hp) → Fin (h2QReqs x hp)) (ap : Fin (h2QReqs x hp) → ℕ)
    (hq : ∀ z, k.o.D.query (rep z) = k.o.D.query z) (hr : ∀ z, k.o.D.request (rep z) = k.o.D.request z)
    (hrow : ∀ z, ∃ lo hi, hi ≤ r' ∧ H2Q3NRowAt k μ live' (rep z) (ap z) lo hi)
    (hoff : ∀ z : Fin (h2QReqs x hp), Seg μ (aOff+2*z.val) [(ap z : ℤ),((k.rl z).length : ℤ)])
    (hoffIn : H2Q3SIn live' 0 r' aOff (2*h2QReqs x hp)) (hap : ∀ z, ap z+2*(k.rl z).length ≤ r') :
    H2Q3NSelAt k.o k.gd k.rl μ live' k.grp aOff r' := by
  refine ⟨hoffIn, fun z => ⟨ap z, hoff z, ?_, ?_⟩⟩
  · obtain ⟨lo, hi, hh, hd, -⟩ := hrow z
    have hrl := nsd_rl_eq_of_rec k h (hq z) (hr z)
    refine ⟨Nat.zero_le _, hap z, ?_⟩
    rw [hrl] at hd
    exact hd
  · intro t
    obtain ⟨lo, hi, hh, hd, hrw⟩ := hrow z
    have hrl := nsd_rl_eq_of_rec k h (hq z) (hr z)
    have ht : t.val < (k.rl (rep z)).length := by rw [hrl]; exact t.isLt
    obtain ⟨kp, sl, h1, h2, h3, h4, h5⟩ := hrw ⟨t.val, ht⟩
    refine ⟨kp, sl, h1, h2, ⟨Nat.zero_le _, by have := h3.2.1; omega, h3.2.2⟩, h4, fun _ k' => ?_⟩
    rw [h5 k']
    exact nsd_selCond_congr k.o k.gd k.rl μ k.grp (hq z) (hr z) hrl ⟨t.val, ht⟩ t rfl k'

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part D: the sum over the runs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The tag of a route descriptor is the request's. -/
theorem nsd_rte_tag {o : H2Q3NObj C x hp} {z : Fin (h2QReqs x hp)} {e : List ℤ}
    (h : h2Q3NRte o z e) : e.getD 2 0 = (o.D.request z : ℤ) := by
  obtain ⟨c, hc, p, ω, rfl, -⟩ := h
  simp [h2Q3NDescW]

/-- A record serves requests of one tag only. -/
theorem nsd_tag_eq (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) {z z' : Fin (h2QReqs x hp)}
    {s : Fin k.ng} (hz : s ∈ k.rl z) (hz' : s ∈ k.rl z') : k.o.D.request z = k.o.D.request z' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrz, -⟩ := h
  have a := nsd_rte_tag (((hrz z).2.2.2.2 (k.gd s)).1 ⟨s, hz, rfl⟩)
  have b := nsd_rte_tag (((hrz z').2.2.2.2 (k.gd s)).1 ⟨s, hz', rfl⟩)
  exact_mod_cast a.symm.trans b

open Classical in
/-- **The sum over the runs**: a set of representatives of distinct (query, tag) pairs visits
record `s` at most `rows s` times. -/
theorem nsd_run_sum (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (Rp : Finset (Fin (h2QReqs x hp)))
    (hRp : ∀ z ∈ Rp, ∀ z' ∈ Rp, k.o.D.query z = k.o.D.query z' →
      k.o.D.request z = k.o.D.request z' → z = z') (f : Fin k.ng → ℕ) :
    ∑ z ∈ Rp, ((k.rl z).map f).sum ≤ ∑ s, k.rows s * f s := by
  have hnd : ∀ z, (k.rl z).Nodup := fun z => (h.2.2.2.2.2.2.2.2.2.2.1 z).2.2.2.1.imp ne_of_lt
  have h1 : ∀ z, ((k.rl z).map f).sum = ∑ s, if s ∈ k.rl z then f s else 0 := fun z => by
    rw [← List.sum_toFinset f (hnd z), ← Finset.sum_filter]
    congr 1
    ext s; simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  unfold H2Q3NKObj.rows
  refine Finset.card_le_card_of_injOn k.o.D.query (fun z hz => ?_) (fun z hz z' hz' hq => ?_)
  · have hz2 := (Finset.mem_filter.1 hz).2
    exact Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz2⟩, rfl⟩
  · have hz2 := Finset.mem_filter.1 (Finset.mem_coe.1 hz)
    have hz2' := Finset.mem_filter.1 (Finset.mem_coe.1 hz')
    exact hRp z hz2.1 z' hz2'.1 hq (nsd_tag_eq k h hz2.2 hz2'.2)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part E: the row costs against `h2Q3NSelWork`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The per-request setup is within the sort/setup term of the select work. -/
theorem nsd_setup_le (R A : ℕ) (hA : 2 ≤ A) : R*(A+1) ≤ (R+1)*(Nat.log 2 R+1)*A := by
  rcases Nat.eq_zero_or_pos R with rfl | hR
  · simp
  · rcases Nat.eq_zero_or_pos (Nat.log 2 R) with hl | hl
    · have : R < 2 := by
        have := (Nat.log_eq_zero_iff).1 hl
        omega
      have : R = 1 := by omega
      subst this; rw [hl]; omega
    · have : (R+1)*2*A ≤ (R+1)*(Nat.log 2 R+1)*A := by gcongr; omega
      nlinarith

/-- **The row work of the run representatives** is within the select work (`0 < cols` branch). -/
theorem nsd_rows_work (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (Rp : Finset (Fin (h2QReqs x hp)))
    (hRp : ∀ z ∈ Rp, ∀ z' ∈ Rp, k.o.D.query z = k.o.D.query z' →
      k.o.D.request z = k.o.D.request z' → z = z') (mem' : ℕ → ℤ) :
    ∑ z ∈ Rp, h2Q3NRowWork k mem' z ≤
      (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
      ∑ s, k.rows s*(h2Q3NCtxW k.o+k.keysOf mem' s*h2Q3NScanW k.o+1) := by
  have h1 := nsd_run_sum k h Rp hRp (fun s => h2Q3NCtxW k.o+k.keysOf mem' s*h2Q3NScanW k.o+1)
  set A := (k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) with hA
  have hA2 : 2 ≤ A := by
    have : 1 ≤ (k.o.F+1)*(h2QSites x hp+1) := Nat.mul_pos (by omega) (by omega)
    rw [hA]; nlinarith
  have h2 : ∑ z ∈ Rp, h2Q3NRowWork k mem' z =
      ∑ z ∈ Rp, (A+1) + ∑ z ∈ Rp, ((k.rl z).map fun s => h2Q3NCtxW k.o+k.keysOf mem' s*h2Q3NScanW k.o+1).sum := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold h2Q3NRowWork
    omega
  have h3 : ∑ z ∈ Rp, (A+1) ≤ h2QReqs x hp*(A+1) := by
    rw [Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ Rp)
  have h4 := nsd_setup_le (h2QReqs x hp) A hA2
  have h5 : (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) =
      (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*A := by rw [hA]; ring
  omega

/-- **The table cells of the run representatives** (pointer tables `2|rl z|` and slot lists) are
within `∑ rows·(keys+2)` of the select cells. -/
theorem nsd_rows_cells (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (Rp : Finset (Fin (h2QReqs x hp)))
    (hRp : ∀ z ∈ Rp, ∀ z' ∈ Rp, k.o.D.query z = k.o.D.query z' →
      k.o.D.request z = k.o.D.request z' → z = z') (mem' : ℕ → ℤ) :
    ∑ z ∈ Rp, (2*(k.rl z).length+h2Q3NRowOut k mem' z) ≤ ∑ s, k.rows s*(k.keysOf mem' s+2) := by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    (nsd_run_sum k h Rp hRp (fun s => k.keysOf mem' s+2))
  unfold h2Q3NRowOut
  have : ∀ l : List (Fin k.ng), (l.map fun s => k.keysOf mem' s+2).sum =
      (l.map fun s => k.keysOf mem' s).sum+2*l.length := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih]; omega
  rw [this]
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F1: the leaf `tri` (the triples `(wid z, tag z, z)`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Frame `[tri, wt, rt, R, z]`. -/
def nsdTriBody : List Sm :=
  [.ld 5 (v 1 +' v 4), .ld 6 (v 2 +' v 4), .st (v 0 +' (v 4 *' k 3)) (v 5),
   .st ((v 0 +' (v 4 *' k 3)) +' k 1) (v 6), .st ((v 0 +' (v 4 *' k 3)) +' k 2) (v 4)]

def nsdTri : Stmt := smStmt [] ;; (Stmt.for 4 (v 3) (smStmt nsdTriBody) ;; smStmt [])

/-- The triple word `i` (`wid`, `tag`, `z` in turn). -/
def nsdTrVal (wid tag : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i % 3 = 0 then wid (i/3) else if i % 3 = 1 then tag (i/3) else i/3

/-- The memory after `j` rounds. -/
def nsdTriMem (μ : ℕ → ℤ) (tri : ℕ) (wid tag : ℕ → ℕ) (j : ℕ) : ℕ → ℤ :=
  fun y => if tri ≤ y ∧ y < tri+3*j then ((nsdTrVal wid tag (y-tri) : ℕ) : ℤ) else μ y

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem nsd_tri_iter (tri wt rt R : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (wid tag : ℕ → ℕ)
    (hw : ∀ j < R, μ (wt+j) = (wid j : ℤ)) (ht : ∀ j < R, μ (rt+j) = (tag j : ℤ))
    (hwd : wt+R ≤ tri) (htd : rt+R ≤ tri) :
    ∀ j ≤ R, (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).ρ 0 = tri ∧
      (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).ρ 1 = wt ∧
      (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).ρ 2 = rt ∧
      (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).ρ 3 = R ∧
      (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).ρ 4 = j ∧
      (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).μ =
        nsdTriMem μ tri wid tag j ∧
      r0 ⊆ (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).r ∧
      m3cells tri (3*j) ⊆ (smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [nsdTriMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j = s at *
    have e1 : s.μ (wt+j) = (wid j : ℤ) := by
      rw [hm]; simp only [nsdTriMem]; rw [if_neg (by omega)]; exact hw j (by omega)
    have e2 : s.μ (rt+j) = (tag j : ℤ) := by
      rw [hm]; simp only [nsdTriMem]; rw [if_neg (by omega)]; exact ht j (by omega)
    simp only [smRun, nsdTriBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, e1, e2,
      Int.toNat_natCast, Nat.reduceEqDiff, reduceIte, ite_true, ite_false]
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · funext z
      simp only [nsdTriMem, Function.update_apply]
      by_cases a2 : z = tri+j*3+2
      · subst a2
        rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
        have : tri+j*3+2-tri = 3*j+2 := by omega
        simp only [this, nsdTrVal]
        rw [if_neg (by omega), if_neg (by omega)]
        congr 1; omega
      by_cases a1 : z = tri+j*3+1
      · subst a1
        rw [if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩]
        have : tri+j*3+1-tri = 3*j+1 := by omega
        simp only [this, nsdTrVal]
        rw [if_neg (by omega), if_pos (by omega)]
        congr 2; omega
      by_cases a0 : z = tri+j*3
      · subst a0
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩]
        have : tri+j*3-tri = 3*j := by omega
        simp only [this, nsdTrVal]
        rw [if_pos (by omega)]
        congr 2; omega
      · rw [if_neg a2, if_neg a1, if_neg a0, hm]
        simp only [nsdTriMem]
        by_cases hz : tri ≤ z ∧ z < tri+3*(j+1)
        · rw [if_pos hz, if_pos ⟨hz.1, by omega⟩]
        · rw [if_neg hz, if_neg (by omega)]
    · exact hr.trans (by
        intro z hz
        simp only [Set.mem_insert_iff]
        right; right; right
        exact hz)
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases a2 : z = ((tri+j*3+2 : ℕ) : ℤ)
      · rw [a2]; simp
      by_cases a1 : z = ((tri+j*3+1 : ℕ) : ℤ)
      · rw [a1]; simp
      by_cases a0 : z = ((tri+j*3 : ℕ) : ℤ)
      · rw [a0]; simp
      · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hc ?_)))
        simp only [m3cells, Set.mem_ofPred_eq]
        push_cast at a2 a1 a0 hz ⊢
        omega

theorem nsd_tri_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [] nsdTriBody [] 4 (v 3) n s0 = 43*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, nsdTriBody, Finset.sum_const]
  ring

theorem nsd_tri_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some nsdTri)
    (tri wt rt R : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (wid tag : ℕ → ℕ)
    (hw : ∀ j < R, μ (wt+j) = (wid j : ℤ)) (ht : ∀ j < R, μ (rt+j) = (tag j : ℤ))
    (hwd : wt+R ≤ tri) (htd : rt+R ≤ tri)
    (lw : ∀ j < R, ((wt+j : ℕ) : ℤ) ∈ r0) (lt : ∀ j < R, ((rt+j : ℕ) : ℤ) ∈ r0)
    (hsp : tri+3*R ≤ lim.space) (hsB : lim.space ≤ B) (hn : (R : ℤ) ≤ lim.word) :
    IMeets lim P p d [(tri : ℤ),(wt : ℤ),(rt : ℤ),(R : ℤ)] μ r0 (43*R+6)
      fun ret μ' r' => ret = (tri : ℤ) ∧ μ' = nsdTriMem μ tri wid tag R ∧ r0 ⊆ r' ∧
        m3cells tri (3*R) ⊆ r' := by
  have hit := nsd_tri_iter E tri wt rt R μ r0 wid tag hw ht hwd htd
  refine (m3proc3_imeets (d := d) E hB [] [] nsdTriBody 4 (v 3) R [tri, wt, rt, R] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [nsd_tri_cost]) ?_
  · trivial
  · simp [nsdTriBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.2.2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E nsdTriBody 4 (smRun E [] (m3init [tri, wt, rt, R] μ r0)) j = s at h0 h1 h2 h3 h4 hm hr hc ⊢
    have e1 : s.μ (wt+j) = (wid j : ℤ) := by
      rw [hm]; simp only [nsdTriMem]; rw [if_neg (by omega)]; exact hw j hj
    have e2 : s.μ (rt+j) = (tag j : ℤ) := by
      rw [hm]; simp only [nsdTriMem]; rw [if_neg (by omega)]; exact ht j hj
    have l1 := hr (lw j hj)
    have l2 := hr (lt j hj)
    simp only [smOk, nsdTriBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, h4, e1, e2, l1, l2,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, ite_true, ite_false, Int.toNat_natCast,
      and_true, Nat.cast_nonneg, true_and]
    and_intros <;> first | trivial | omega
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, hm, hr, hc⟩ := hit R le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F2: the leaves `ksum` and `aoffz`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `ksum(grp, ng)`: frame `[grp, ng, s]`, accumulator `3`. -/
def nsdKsBody : List Sm := [.ld 4 ((v 0 +' (v 2 *' k 5)) +' k 2), .set 3 (v 3 +' v 4)]
def nsdKs : Stmt := smStmt [] ;; (Stmt.for 2 (v 1) (smStmt nsdKsBody) ;; smStmt [.set 0 (v 3)])

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem nsd_ks_iter (E : SmEnv) (grp ng : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (kf : ℕ → ℕ)
    (hk : ∀ s < ng, μ (grp+5*s+2) = (kf s : ℤ)) :
    ∀ j ≤ ng, (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).ρ 0 = grp ∧
      (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).ρ 1 = ng ∧
      (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).ρ 2 = j ∧
      (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).ρ 3 =
        ∑ s ∈ Finset.range j, kf s ∧
      (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).μ = μ ∧
      (smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j = s at *
    have hkj : μ (grp + j*5 + 2) = (kf j : ℤ) := by
      rw [show grp + j*5 + 2 = grp+5*j+2 by ring]; exact hk j (by omega)
    simp only [smRun, nsdKsBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, hm, hr,
      Nat.reduceEqDiff, reduceIte, ite_true, ite_false, Int.toNat_natCast, hkj,
      Finset.sum_range_succ]
    and_intros <;> simp

theorem nsd_ks_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E [] nsdKsBody [.set 0 (v 3)] 2 (v 1) n s0 = 21*n+8 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, nsdKsBody, Finset.sum_const]
  ring

theorem nsd_ks_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some nsdKs)
    (grp ng : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (kf : ℕ → ℕ)
    (hk : ∀ s < ng, μ (grp+5*s+2) = (kf s : ℤ)) (lk : ∀ s < ng, ((grp+5*s+2 : ℕ) : ℤ) ∈ r0)
    (hsp : grp+5*ng ≤ lim.space) (hsB : lim.space ≤ B) (hS : ∑ s ∈ Finset.range ng, kf s ≤ B)
    (hn : (ng : ℤ) ≤ lim.word) :
    IMeets lim P p d [(grp : ℤ),(ng : ℤ)] μ r0 (21*ng+8)
      fun ret μ' r' => ret = ((∑ s ∈ Finset.range ng, kf s : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nsd_ks_iter E grp ng μ r0 kf hk
  refine (m3proc3_imeets (d := d) E hB [] [.set 0 (v 3)] nsdKsBody 2 (v 1) ng [grp, ng] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [nsd_ks_cost]) ?_
  · trivial
  · simp [nsdKsBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr⟩ := hit j hj.le
    generalize smIter E nsdKsBody 2 (smRun E [] (m3init [grp, ng] μ r0)) j = s at h0 h1 h2 h3 hm hr ⊢
    have l1 := lk j hj
    have hkj : μ (grp + j*5 + 2) = (kf j : ℤ) := by
      rw [show grp + j*5 + 2 = grp+5*j+2 by ring]; exact hk j hj
    have l1' : ((grp + j*5 + 2 : ℕ) : ℤ) ∈ r0 := by
      rw [show grp + j*5 + 2 = grp+5*j+2 by ring]; exact l1
    have hs1 : ∑ s ∈ Finset.range (j+1), kf s ≤ B := le_trans
      (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) hS
    rw [Finset.sum_range_succ] at hs1
    simp only [smOk, nsdKsBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, hm, hr, l1',
      Function.update_apply, Nat.reduceEqDiff, reduceIte, ite_true, ite_false, Int.toNat_natCast,
      hkj, and_true, Nat.cast_nonneg, true_and]
    and_intros <;> first | trivial | omega
  · simp only [smOk, Sm.ok, slRok]
    trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, h3', hm, hr⟩ := hit ng le_rfl
    simp only [smRun] at h0 h3' hm hr
    simp only [m3fin, smRun, Sm.step, slEv, Function.update_apply, Nat.reduceEqDiff,
      reduceIte, ite_true, ite_false] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, h3']
    · rw [h2, hm]
    · rw [← hr]; exact h3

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F3: the leaf `aoffz` (`cols = 0`: `aOff+2z ↦ [z₀, |rl z|]`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `aoffz(aOff, rOff, R, z₀)`: frame `[aOff, rOff, R, z₀, z]`. -/
def nsdAoBody : List Sm :=
  [.ld 5 ((v 1 +' (v 4 *' k 2)) +' k 1), .set 6 (v 4 *' k 2), .st (v 0 +' v 6) (v 3),
   .st ((v 0 +' v 6) +' k 1) (v 5)]
def nsdAo : Stmt := smStmt [] ;; (Stmt.for 4 (v 2) (smStmt nsdAoBody) ;; smStmt [])

/-- The memory after `j` rounds. -/
def nsdAoMem (μ : ℕ → ℤ) (aOff z0 : ℕ) (len : ℕ → ℕ) (j : ℕ) : ℕ → ℤ :=
  fun y => if aOff ≤ y ∧ y < aOff+2*j then
    (if (y-aOff) % 2 = 0 then (z0 : ℤ) else (len ((y-aOff)/2) : ℤ)) else μ y

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem nsd_ao_iter (E : SmEnv) (aOff rOff R z0 : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (len : ℕ → ℕ)
    (hl : ∀ j < R, μ (rOff+2*j+1) = (len j : ℤ)) (hd : rOff+2*R ≤ aOff) :
    ∀ j ≤ R, (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).ρ 0 = aOff ∧
      (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).ρ 1 = rOff ∧
      (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).ρ 2 = R ∧
      (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).ρ 3 = z0 ∧
      (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).ρ 4 = j ∧
      (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).μ =
        nsdAoMem μ aOff z0 len j ∧
      r0 ⊆ (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).r ∧
      m3cells aOff (2*j) ⊆ (smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [nsdAoMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j = s at *
    have e1 : s.μ (rOff+j*2+1) = (len j : ℤ) := by
      rw [hm]; simp only [nsdAoMem]; rw [if_neg (by omega)]
      rw [show rOff+j*2+1 = rOff+2*j+1 by ring]; exact hl j (by omega)
    simp only [smRun, nsdAoBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, e1,
      Int.toNat_natCast, Nat.reduceEqDiff, reduceIte, ite_true, ite_false]
    refine ⟨by simp, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · funext z
      simp only [nsdAoMem, Function.update_apply]
      by_cases a1 : z = aOff+j*2+1
      · subst a1
        rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]
        have : aOff+j*2+1-aOff = 2*j+1 := by omega
        simp only [this]
        rw [if_neg (by omega)]
        congr 2; omega
      by_cases a0 : z = aOff+j*2
      · subst a0
        rw [if_neg (by omega), if_pos rfl, if_pos ⟨by omega, by omega⟩]
        have : aOff+j*2-aOff = 2*j := by omega
        simp only [this]
        rw [if_pos (by omega)]
      · rw [if_neg a1, if_neg a0, hm]
        simp only [nsdAoMem]
        by_cases hz : aOff ≤ z ∧ z < aOff+2*(j+1)
        · rw [if_pos hz, if_pos ⟨hz.1, by omega⟩]
        · rw [if_neg hz, if_neg (by omega)]
    · exact hr.trans (by
        intro z hz
        simp only [Set.mem_insert_iff]
        right; right
        exact hz)
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases a1 : z = ((aOff+j*2+1 : ℕ) : ℤ)
      · rw [a1]; simp
      by_cases a0 : z = ((aOff+j*2 : ℕ) : ℤ)
      · rw [a0]; simp
      · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hc ?_))
        simp only [m3cells, Set.mem_ofPred_eq]
        push_cast at a1 a0 hz ⊢
        omega

theorem nsd_ao_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E [] nsdAoBody [] 4 (v 2) n s0 = 33*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, nsdAoBody, Finset.sum_const]
  ring

theorem nsd_ao_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some nsdAo)
    (aOff rOff R z0 : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (len : ℕ → ℕ)
    (hl : ∀ j < R, μ (rOff+2*j+1) = (len j : ℤ)) (hd : rOff+2*R ≤ aOff)
    (lr : ∀ j < R, ((rOff+2*j+1 : ℕ) : ℤ) ∈ r0)
    (hsp : aOff+2*R ≤ lim.space) (hsB : lim.space ≤ B) (hz0 : z0 ≤ B) (hn : (R : ℤ) ≤ lim.word) :
    IMeets lim P p d [(aOff : ℤ),(rOff : ℤ),(R : ℤ),(z0 : ℤ)] μ r0 (33*R+6)
      fun ret μ' r' => ret = (aOff : ℤ) ∧ μ' = nsdAoMem μ aOff z0 len R ∧ r0 ⊆ r' ∧
        m3cells aOff (2*R) ⊆ r' := by
  have hit := nsd_ao_iter E aOff rOff R z0 μ r0 len hl hd
  refine (m3proc3_imeets (d := d) E hB [] [] nsdAoBody 4 (v 2) R [aOff, rOff, R, z0] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [nsd_ao_cost]) ?_
  · trivial
  · simp [nsdAoBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E nsdAoBody 4 (smRun E [] (m3init [aOff, rOff, R, z0] μ r0)) j = s at h0 h1 h2 h3 h4 hm hr hc ⊢
    have e1 : s.μ (rOff+j*2+1) = (len j : ℤ) := by
      rw [hm]; simp only [nsdAoMem]; rw [if_neg (by omega)]
      rw [show rOff+j*2+1 = rOff+2*j+1 by ring]; exact hl j hj
    have l1 : ((rOff+j*2+1 : ℕ) : ℤ) ∈ s.r := hr (by
      rw [show rOff+j*2+1 = rOff+2*j+1 by ring]; exact lr j hj)
    simp only [smOk, nsdAoBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h2, h3, h4, e1, l1,
      Function.update_apply, Nat.reduceEqDiff, reduceIte, ite_true, ite_false, Int.toNat_natCast,
      and_true, Nat.cast_nonneg, true_and]
    and_intros <;> first | trivial | omega
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, hm, hr, hc⟩ := hit R le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, hc.trans h3⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F4: the leaf `rpfill`, the round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `rpfill(tri, R, rpA)`: for the sorted triples `(w, t, z)` at `tri`, `rpA+z ↦` the first `z` of
the run of `(w, t)`. Frame `[tri, R, rpA, j]`; `4 w`, `5 t`, `6 z`, `7, 8` the previous `w, t`,
`9` the run representative, `10` the new-run flag. -/
def nsdRpBody : List Sm :=
  [.ld 4 (v 0 +' (v 3 *' k 3)), .ld 5 ((v 0 +' (v 3 *' k 3)) +' k 1),
   .ld 6 ((v 0 +' (v 3 *' k 3)) +' k 2), .set 10 (k 0),
   .cset (.eq (v 3) (k 0)) 10 (k 1), .cset (.lt (v 4) (v 7)) 10 (k 1),
   .cset (.lt (v 7) (v 4)) 10 (k 1), .cset (.lt (v 5) (v 8)) 10 (k 1),
   .cset (.lt (v 8) (v 5)) 10 (k 1), .cset (.eq (v 10) (k 1)) 9 (v 6),
   .set 7 (v 4), .set 8 (v 5), .st (v 2 +' v 6) (v 9)]

def nsdRp : Stmt := smStmt [] ;; (Stmt.for 3 (v 1) (smStmt nsdRpBody) ;; smStmt [])

section

variable (E : SmEnv)

theorem nsd_rp_run (s : SlSt) (tri rpA j w t z pw pt rp : ℕ) (h0 : s.ρ 0 = tri)
    (h2 : s.ρ 2 = rpA) (h3 : s.ρ 3 = j) (h7 : s.ρ 7 = pw) (h8 : s.ρ 8 = pt) (h9 : s.ρ 9 = rp)
    (a1 : s.μ (tri+j*3) = w) (a2 : s.μ (tri+j*3+1) = t) (a3 : s.μ (tri+j*3+2) = z) :
    (smRun E nsdRpBody s).ρ 0 = tri ∧ (smRun E nsdRpBody s).ρ 1 = s.ρ 1 ∧
      (smRun E nsdRpBody s).ρ 2 = rpA ∧ (smRun E nsdRpBody s).ρ 3 = j ∧
      (smRun E nsdRpBody s).ρ 7 = w ∧ (smRun E nsdRpBody s).ρ 8 = t ∧
      (smRun E nsdRpBody s).ρ 9 = (if j = 0 ∨ w ≠ pw ∨ t ≠ pt then z else rp) ∧
      (smRun E nsdRpBody s).μ =
        Function.update s.μ (rpA+z) (((if j = 0 ∨ w ≠ pw ∨ t ≠ pt then z else rp : ℕ)) : ℤ) ∧
      (smRun E nsdRpBody s).r = insert ((rpA+z : ℕ) : ℤ) s.r := by
  by_cases hj : j = 0
  · subst hj
    simp only [zero_mul, add_zero] at a1 a2 a3
    simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
      a1, a2, a3]
  by_cases hw : w = pw
  · by_cases ht : t = pt
    · subst hw ht
      simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
        a1, a2, a3, hj]
    · rcases lt_or_gt_of_ne ht with hl | hl
      · simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
          a1, a2, a3, hj, ht, hl, hl.not_gt, hw]
      · simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
          a1, a2, a3, hj, ht, hl, hl.not_gt, hw]
  · rcases lt_or_gt_of_ne hw with hl | hl
    · simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
        a1, a2, a3, hj, hw, hl, hl.not_gt]
    · simp [smRun, nsdRpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h2, h3, h7, h8, h9,
        a1, a2, a3, hj, hw, hl, hl.not_gt]

/-- The run representative of sorted index `j` (the `z` of the run's first triple). -/
def nsdRep (tw tt tz : ℕ → ℕ) : ℕ → ℕ
  | 0 => tz 0
  | j+1 => if tw (j+1) = tw j ∧ tt (j+1) = tt j then nsdRep tw tt tz j else tz (j+1)

def nsdPrev (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => f j

/-- The memory after `j` rounds. -/
def nsdRpMem (μ : ℕ → ℤ) (rpA : ℕ) (tz rep : ℕ → ℕ) (j : ℕ) : ℕ → ℤ :=
  (List.range j).foldl (fun m i => Function.update m (rpA + tz i) (rep i : ℤ)) μ

theorem nsdRpMem_succ (μ : ℕ → ℤ) (rpA : ℕ) (tz rep : ℕ → ℕ) (j : ℕ) :
    nsdRpMem μ rpA tz rep (j+1) =
      Function.update (nsdRpMem μ rpA tz rep j) (rpA + tz j) (rep j : ℤ) := by
  simp [nsdRpMem, List.range_succ, List.foldl_append]

theorem nsdRpMem_ne (μ : ℕ → ℤ) (rpA : ℕ) (tz rep : ℕ → ℕ) (y : ℕ) :
    ∀ j, (∀ i < j, y ≠ rpA + tz i) → nsdRpMem μ rpA tz rep j y = μ y
  | 0, _ => by simp [nsdRpMem]
  | j+1, h => by
    rw [nsdRpMem_succ, Function.update_of_ne (h j (by omega))]
    exact nsdRpMem_ne μ rpA tz rep y j fun i hi => h i (by omega)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F5: the leaf `rpfill`, the loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem nsd_rp_iter (E : SmEnv) (tri R rpA : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (tw tt tz : ℕ → ℕ)
    (hw : ∀ j < R, μ (tri+j*3) = (tw j : ℤ)) (ht : ∀ j < R, μ (tri+j*3+1) = (tt j : ℤ))
    (hz : ∀ j < R, μ (tri+j*3+2) = (tz j : ℤ)) (hdis : ∀ i < R, tri+3*R ≤ rpA + tz i) :
    ∀ j ≤ R, (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 0 = tri ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 1 = R ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 2 = rpA ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 3 = j ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 7 = nsdPrev tw j ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 8 = nsdPrev tt j ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).ρ 9 =
        nsdPrev (nsdRep tw tt tz) j ∧
      (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).μ =
        nsdRpMem μ rpA tz (nsdRep tw tt tz) j ∧
      r0 ⊆ (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).r ∧
      ∀ i < j, ((rpA + tz i : ℕ) : ℤ) ∈ (smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp [nsdPrev], by simp [nsdPrev],
      by simp [nsdPrev], ?_, Set.Subset.refl _, fun i hi => absurd hi (by omega)⟩
    funext z; simp [nsdRpMem]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h7, h8, h9, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j = s at *
    have hne : ∀ c, c < 3 → ∀ i < j, tri+j*3+c ≠ rpA + tz i := fun c hc i hi => by
      have := hdis i (by omega); omega
    have a1 : s.μ (tri+j*3) = (tw j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 0 (by omega) i hi; omega)]
      exact hw j (by omega)
    have a2 : s.μ (tri+j*3+1) = (tt j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 1 (by omega) i hi; omega)]
      exact ht j (by omega)
    have a3 : s.μ (tri+j*3+2) = (tz j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 2 (by omega) i hi; omega)]
      exact hz j (by omega)
    obtain ⟨b0, b1, b2, b3, b7, b8, b9, bm, br⟩ := nsd_rp_run E s tri rpA j (tw j) (tt j) (tz j)
      (nsdPrev tw j) (nsdPrev tt j) (nsdPrev (nsdRep tw tt tz) j) h0 h2 h3 h7 h8 h9 a1 a2 a3
    have hrep : (if j = 0 ∨ tw j ≠ nsdPrev tw j ∨ tt j ≠ nsdPrev tt j then tz j
        else nsdPrev (nsdRep tw tt tz) j) = nsdRep tw tt tz j := by
      cases j with
      | zero => simp [nsdRep]
      | succ j' =>
        simp only [nsdPrev, nsdRep, Nat.succ_ne_zero, false_or]
        by_cases hc : tw (j'+1) = tw j' ∧ tt (j'+1) = tt j'
        · rw [if_pos hc, if_neg (by rintro (h | h) <;> [exact h hc.1; exact h hc.2])]
        · rw [if_neg hc, if_pos (not_and_or.1 hc)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [b0]
    · simp [b1, h1]
    · simp [b2]
    · simp [b3]
    · simp [b7, nsdPrev]
    · simp [b8, nsdPrev]
    · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte, b9, hrep]; rfl
    · rw [bm, hrep, hm, nsdRpMem_succ]
    · simp only [br]; exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      simp only [br]
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hc i (by omega))

theorem nsd_rp_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E [] nsdRpBody [] 3 (v 1) n s0 = 80*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Cn.cost, Expr.cost, nsdRpBody, Finset.sum_const]
  ring

theorem nsd_rp_ok (E : SmEnv) (s : SlSt) (B tri R rpA j w t z pw pt rp : ℕ) (hB : 3 ≤ B)
    (h0 : s.ρ 0 = tri) (h2 : s.ρ 2 = rpA) (h3 : s.ρ 3 = j) (h7 : s.ρ 7 = pw) (h8 : s.ρ 8 = pt)
    (h9 : s.ρ 9 = rp) (a1 : s.μ (tri+j*3) = w) (a2 : s.μ (tri+j*3+1) = t)
    (a3 : s.μ (tri+j*3+2) = z) (l1 : ((tri+j*3 : ℕ) : ℤ) ∈ s.r) (l2 : ((tri+j*3+1 : ℕ) : ℤ) ∈ s.r)
    (l3 : ((tri+j*3+2 : ℕ) : ℤ) ∈ s.r) (hsp : tri+j*3+2 < lim.space) (hsp2 : rpA+z < lim.space)
    (hsB : lim.space ≤ B) :
    smOk E lim P d B nsdRpBody s := by
  have l1' : (tri : ℤ) + (j : ℤ) * 3 ∈ s.r := by push_cast at l1; exact l1
  have l2' : (tri : ℤ) + (j : ℤ) * 3 + 1 ∈ s.r := by push_cast at l2; exact l2
  have l3' : (tri : ℤ) + (j : ℤ) * 3 + 2 ∈ s.r := by push_cast at l3; exact l3
  have hz : rpA + z ≤ B := by omega
  by_cases hj : j = 0
  · subst hj
    simp only [zero_mul, add_zero, Nat.cast_zero] at a1 a2 a3 l1' l2' l3' hsp
    simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
      h3, h7, h8, h9, a1, a2, a3, l1', l2', l3']
    omega
  by_cases hw : w = pw
  · by_cases ht : t = pt
    · subst hw ht
      simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
        h3, h7, h8, h9, a1, a2, a3, hj, l1', l2', l3']
      omega
    · rcases lt_or_gt_of_ne ht with hl | hl
      · simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
          h3, h7, h8, h9, a1, a2, a3, hj, ht, hl, hl.not_gt, hw, l1', l2', l3']
        omega
      · simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
          h3, h7, h8, h9, a1, a2, a3, hj, ht, hl, hl.not_gt, hw, l1', l2', l3']
        omega
  · rcases lt_or_gt_of_ne hw with hl | hl
    · simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
        h3, h7, h8, h9, a1, a2, a3, hj, hw, hl, hl.not_gt, l1', l2', l3']
      omega
    · simp [smOk, nsdRpBody, Sm.ok, Sm.step, Cn.ok, Cn.b, slRok, slEv, Function.update_apply, h0, h2,
        h3, h7, h8, h9, a1, a2, a3, hj, hw, hl, hl.not_gt, l1', l2', l3']
      omega

theorem nsd_rp_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some nsdRp)
    (tri R rpA : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (tw tt tz : ℕ → ℕ)
    (hw : ∀ j < R, μ (tri+j*3) = (tw j : ℤ)) (ht : ∀ j < R, μ (tri+j*3+1) = (tt j : ℤ))
    (hz : ∀ j < R, μ (tri+j*3+2) = (tz j : ℤ)) (hdis : ∀ i < R, tri+3*R ≤ rpA + tz i)
    (lt : ∀ i < 3*R, ((tri+i : ℕ) : ℤ) ∈ r0) (hsp : tri+3*R ≤ lim.space)
    (hz' : ∀ i < R, rpA + tz i < lim.space) (hsB : lim.space ≤ B) (hB3 : 3 ≤ B)
    (hn : (R : ℤ) ≤ lim.word) :
    IMeets lim P p d [(tri : ℤ),(R : ℤ),(rpA : ℤ)] μ r0 (80*R+6)
      fun ret μ' r' => ret = (tri : ℤ) ∧ μ' = nsdRpMem μ rpA tz (nsdRep tw tt tz) R ∧ r0 ⊆ r' ∧
        ∀ i < R, ((rpA + tz i : ℕ) : ℤ) ∈ r' := by
  have hit := nsd_rp_iter E tri R rpA μ r0 tw tt tz hw ht hz hdis
  refine (m3proc3_imeets (d := d) E hB [] [] nsdRpBody 3 (v 1) R [tri, R, rpA] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [nsd_rp_cost]) ?_
  · trivial
  · simp [nsdRpBody, Sm.dest]
  · intro j hj
    exact ⟨trivial, by simp only [slEv]; exact (hit j hj).2.1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h7, h8, h9, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E nsdRpBody 3 (smRun E [] (m3init [tri, R, rpA] μ r0)) j = s at h0 h1 h2 h3 h7 h8 h9 hm hr hc ⊢
    have hne : ∀ c, c < 3 → ∀ i < j, tri+j*3+c ≠ rpA + tz i := fun c hc i hi => by
      have := hdis i (by omega); omega
    have a1 : s.μ (tri+j*3) = (tw j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 0 (by omega) i hi; omega)]
      exact hw j hj
    have a2 : s.μ (tri+j*3+1) = (tt j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 1 (by omega) i hi; omega)]
      exact ht j hj
    have a3 : s.μ (tri+j*3+2) = (tz j : ℤ) := by
      rw [hm, nsdRpMem_ne _ _ _ _ _ _ (fun i hi => by have := hne 2 (by omega) i hi; omega)]
      exact hz j hj
    exact nsd_rp_ok E s B tri R rpA j (tw j) (tt j) (tz j) _ _ _ hB3 h0 h2 h3 h7 h8 h9 a1 a2 a3
      (hr (by simpa using lt (j*3) (by omega))) (hr (by have := lt (j*3+1) (by omega); rwa [← add_assoc] at this))
      (hr (by have := lt (j*3+2) (by omega); rwa [← add_assoc] at this)) (by omega) (hz' j hj) hsB
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, -, -, hm, hr, hc⟩ := hit R le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm hr hc
    exact ⟨by rw [h1, h0], by rw [h2, hm], hr.trans h3, fun i hi => h3 (hc i hi)⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F6: the sorted triples (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nsd_tri_lt (a b c a' b' c' : ℤ) :
    [a,b,c] < [a',b',c'] ↔ a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c < c'))) := by
  simp [List.cons_lt_cons_iff]

theorem nsd_tri_le (a b c a' b' c' : ℤ) :
    [a,b,c] ≤ [a',b',c'] ↔ a < a' ∨ (a = a' ∧ (b < b' ∨ (b = b' ∧ c ≤ c'))) := by
  rw [← not_lt, ← not_lt, nsd_tri_lt]
  omega

/-- The unsorted triples. -/
def nsdRows (wid tag : ℕ → ℕ) (R : ℕ) : List (List ℤ) :=
  (List.range R).map fun z => [(wid z : ℤ), (tag z : ℤ), (z : ℤ)]

/-- The sorted triples. -/
def nsdSrt (wid tag : ℕ → ℕ) (R : ℕ) : List (List ℤ) := h2Q3NSorted (nsdRows wid tag R)

/-- The words of the sorted triples. -/
def nsdTw (S : List (List ℤ)) (j : ℕ) : ℕ := ((S.getD j []).getD 0 0).toNat
def nsdTt (S : List (List ℤ)) (j : ℕ) : ℕ := ((S.getD j []).getD 1 0).toNat
def nsdTz (S : List (List ℤ)) (j : ℕ) : ℕ := ((S.getD j []).getD 2 0).toNat

/-- Reading the flattened list of triples. -/
theorem nsd_flat_get : ∀ (L : List (List ℤ)), (∀ x ∈ L, x.length = 3) → ∀ (j c : ℕ) (h : c < 3)
    (hj : j < L.length), L.flatten.getD (3*j+c) 0 = (L.getD j []).getD c 0
  | [], _, j, c, h, hj => by simp at hj
  | x :: L, hL, j, c, h, hj => by
    have hx : x.length = 3 := hL x (by simp)
    simp only [List.flatten_cons]
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    | succ j =>
      have ih := nsd_flat_get L (fun y hy => hL y (by simp [hy])) j c h (by simpa using hj)
      rw [List.getD_append_right _ _ _ _ (by omega)]
      simp only [hx, List.getD_cons_succ]
      rw [← ih]; congr 1; omega

theorem nsd_rows_len (wid tag : ℕ → ℕ) (R : ℕ) : (nsdRows wid tag R).length = R := by
  simp [nsdRows]

theorem nsd_rows_mem (wid tag : ℕ → ℕ) (R : ℕ) (x : List ℤ) (hx : x ∈ nsdRows wid tag R) :
    ∃ z < R, x = [(wid z : ℤ), (tag z : ℤ), (z : ℤ)] := by
  simp only [nsdRows, List.mem_map, List.mem_range] at hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact ⟨z, hz, rfl⟩

theorem nsd_srt_perm (wid tag : ℕ → ℕ) (R : ℕ) : (nsdSrt wid tag R).Perm (nsdRows wid tag R) :=
  List.perm_insertionSort _ _

theorem nsd_srt_len (wid tag : ℕ → ℕ) (R : ℕ) : (nsdSrt wid tag R).length = R :=
  (nsd_srt_perm wid tag R).length_eq.trans (nsd_rows_len wid tag R)

theorem nsd_srt_mem (wid tag : ℕ → ℕ) (R : ℕ) (x : List ℤ) (hx : x ∈ nsdSrt wid tag R) :
    ∃ z < R, x = [(wid z : ℤ), (tag z : ℤ), (z : ℤ)] :=
  nsd_rows_mem wid tag R x ((nsd_srt_perm wid tag R).subset hx)

/-- Entry `j` of the sorted list is a triple. -/
theorem nsd_srt_get (wid tag : ℕ → ℕ) (R : ℕ) (j : ℕ) (hj : j < R) :
    ∃ z < R, (nsdSrt wid tag R).getD j [] = [(wid z : ℤ), (tag z : ℤ), (z : ℤ)] := by
  have hl : j < (nsdSrt wid tag R).length := by rw [nsd_srt_len]; exact hj
  obtain ⟨z, hz, h⟩ := nsd_srt_mem wid tag R _ (List.getElem_mem hl)
  exact ⟨z, hz, by rw [List.getD_eq_getElem _ _ hl]; exact h⟩

theorem nsd_srt_tw (wid tag : ℕ → ℕ) (R : ℕ) (j : ℕ) (hj : j < R) :
    ∃ z < R, nsdTz (nsdSrt wid tag R) j = z ∧ nsdTw (nsdSrt wid tag R) j = wid z ∧
      nsdTt (nsdSrt wid tag R) j = tag z := by
  obtain ⟨z, hz, h⟩ := nsd_srt_get wid tag R j hj
  refine ⟨z, hz, ?_, ?_, ?_⟩ <;> (simp only [nsdTz, nsdTw, nsdTt, h]; simp)

theorem nsd_srt_flat_len (wid tag : ℕ → ℕ) (R : ℕ) : (nsdSrt wid tag R).flatten.length = 3*R := by
  have : ∀ x ∈ nsdSrt wid tag R, x.length = 3 := fun x hx => by
    obtain ⟨z, -, rfl⟩ := nsd_srt_mem wid tag R x hx
    rfl
  rw [List.length_flatten]
  have h2 : (nsdSrt wid tag R).map List.length = (nsdSrt wid tag R).map fun _ => 3 :=
    List.map_congr_left this
  rw [h2]
  simp [nsd_srt_len]; ring

/-- The sorted triples in memory. -/
theorem nsd_srt_seg (wid tag : ℕ → ℕ) (R : ℕ) (μ : ℕ → ℤ) (tri : ℕ)
    (h : Seg μ tri (nsdSrt wid tag R).flatten) :
    (∀ j < R, μ (tri+j*3) = (nsdTw (nsdSrt wid tag R) j : ℤ)) ∧
    (∀ j < R, μ (tri+j*3+1) = (nsdTt (nsdSrt wid tag R) j : ℤ)) ∧
    (∀ j < R, μ (tri+j*3+2) = (nsdTz (nsdSrt wid tag R) j : ℤ)) := by
  have hl : ∀ x ∈ nsdSrt wid tag R, x.length = 3 := fun x hx => by
    obtain ⟨z, -, rfl⟩ := nsd_srt_mem wid tag R x hx
    rfl
  have key : ∀ j < R, ∀ c < 3, μ (tri+j*3+c) = ((nsdSrt wid tag R).getD j []).getD c 0 := by
    intro j hj c hc
    have h3 := nsd_flat_get _ hl j c hc (by rw [nsd_srt_len]; exact hj)
    have h4 : 3*j+c < (nsdSrt wid tag R).flatten.length := by rw [nsd_srt_flat_len]; omega
    have := h (3*j+c) h4
    rw [show tri+j*3+c = tri+(3*j+c) by ring, this, ← h3, List.getD_eq_getElem _ _ h4]
  obtain ⟨-, -⟩ : True ∧ True := ⟨trivial, trivial⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · obtain ⟨z, hz, h1, h2, h3⟩ := nsd_srt_tw wid tag R j hj
    have := key j hj 0 (by omega)
    obtain ⟨z', hz', hh⟩ := nsd_srt_get wid tag R j hj
    simp only [add_zero] at this
    rw [this, hh]; simp only [nsdTw, hh]; simp
  · obtain ⟨z', hz', hh⟩ := nsd_srt_get wid tag R j hj
    rw [key j hj 1 (by omega), hh]; simp only [nsdTt, hh]; simp
  · obtain ⟨z', hz', hh⟩ := nsd_srt_get wid tag R j hj
    rw [key j hj 2 (by omega), hh]; simp only [nsdTz, hh]; simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F7: sortedness and the run representatives (pure)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The first request with the same word id and tag. -/
def nsdFirst (wid tag : ℕ → ℕ) (z : ℕ) : ℕ :=
  Nat.find (⟨z, rfl, rfl⟩ : ∃ z', wid z' = wid z ∧ tag z' = tag z)

theorem nsdFirst_spec (wid tag : ℕ → ℕ) (z : ℕ) :
    wid (nsdFirst wid tag z) = wid z ∧ tag (nsdFirst wid tag z) = tag z :=
  Nat.find_spec (⟨z, rfl, rfl⟩ : ∃ z', wid z' = wid z ∧ tag z' = tag z)

theorem nsdFirst_min (wid tag : ℕ → ℕ) (z z' : ℕ) (h1 : wid z' = wid z) (h2 : tag z' = tag z) :
    nsdFirst wid tag z ≤ z' :=
  Nat.find_min' (⟨z, rfl, rfl⟩ : ∃ z', wid z' = wid z ∧ tag z' = tag z) ⟨h1, h2⟩

theorem nsdFirst_le (wid tag : ℕ → ℕ) (z : ℕ) : nsdFirst wid tag z ≤ z :=
  nsdFirst_min wid tag z z rfl rfl

theorem nsdFirst_congr (wid tag : ℕ → ℕ) (z z' : ℕ) (h1 : wid z' = wid z) (h2 : tag z' = tag z) :
    nsdFirst wid tag z' = nsdFirst wid tag z := by
  have a := nsdFirst_spec wid tag z
  have b := nsdFirst_spec wid tag z'
  exact le_antisymm (nsdFirst_min wid tag z' _ (by rw [a.1, h1]) (by rw [a.2, h2]))
    (nsdFirst_min wid tag z _ (by rw [b.1, h1]) (by rw [b.2, h2]))

theorem nsdFirst_idem (wid tag : ℕ → ℕ) (z : ℕ) : nsdFirst wid tag (nsdFirst wid tag z) = nsdFirst wid tag z :=
  nsdFirst_congr wid tag z _ (nsdFirst_spec wid tag z).1 (nsdFirst_spec wid tag z).2

section

variable (wid tag : ℕ → ℕ) (R : ℕ)

theorem nsd_rows_nodup : (nsdRows wid tag R).Nodup := by
  unfold nsdRows
  refine List.Nodup.map (fun a b h => ?_) List.nodup_range
  have := congrArg (fun l => l.getD 2 0) h
  simpa using this

theorem nsd_srt_nodup : (nsdSrt wid tag R).Nodup :=
  (nsd_srt_perm wid tag R).nodup_iff.2 (nsd_rows_nodup wid tag R)

theorem nsd_srt_pw : (nsdSrt wid tag R).Pairwise (fun a b => a ≤ b) :=
  List.pairwise_insertionSort (fun a b : List ℤ => a ≤ b) _

/-- The order of the sorted triples. -/
theorem nsd_srt_ord (i j : ℕ) (hij : i < j) (hj : j < R) :
    nsdTw (nsdSrt wid tag R) i < nsdTw (nsdSrt wid tag R) j ∨
      (nsdTw (nsdSrt wid tag R) i = nsdTw (nsdSrt wid tag R) j ∧
        (nsdTt (nsdSrt wid tag R) i < nsdTt (nsdSrt wid tag R) j ∨
          (nsdTt (nsdSrt wid tag R) i = nsdTt (nsdSrt wid tag R) j ∧
            nsdTz (nsdSrt wid tag R) i ≤ nsdTz (nsdSrt wid tag R) j))) := by
  have hl : j < (nsdSrt wid tag R).length := by rw [nsd_srt_len]; exact hj
  have hl' : i < (nsdSrt wid tag R).length := by omega
  have hp := List.pairwise_iff_getElem.1 (nsd_srt_pw wid tag R) i j hl' hl hij
  obtain ⟨z, hz, hz1⟩ := nsd_srt_get wid tag R i (by omega)
  obtain ⟨z', hz', hz2⟩ := nsd_srt_get wid tag R j hj
  rw [List.getD_eq_getElem _ _ hl'] at hz1
  rw [List.getD_eq_getElem _ _ hl] at hz2
  rw [hz1, hz2, nsd_tri_le] at hp
  simp only [nsdTw, nsdTt, nsdTz, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hl', hz1, hz2]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Int.toNat_natCast]
  rcases hp with h | ⟨h, h2 | ⟨h2, h3⟩⟩
  · left; exact_mod_cast h
  · right; exact ⟨by exact_mod_cast h, Or.inl (by exact_mod_cast h2)⟩
  · right; exact ⟨by exact_mod_cast h, Or.inr ⟨by exact_mod_cast h2, by exact_mod_cast h3⟩⟩

theorem nsd_tz_lt (j : ℕ) (hj : j < R) : nsdTz (nsdSrt wid tag R) j < R := by
  obtain ⟨z, hz, h1, -⟩ := nsd_srt_tw wid tag R j hj
  omega

theorem nsd_entry (j : ℕ) (hj : j < R) :
    (nsdSrt wid tag R).getD j [] = [(wid (nsdTz (nsdSrt wid tag R) j) : ℤ),
      (tag (nsdTz (nsdSrt wid tag R) j) : ℤ), (nsdTz (nsdSrt wid tag R) j : ℤ)] := by
  obtain ⟨z, hz, h⟩ := nsd_srt_get wid tag R j hj
  have : nsdTz (nsdSrt wid tag R) j = z := by simp only [nsdTz, h]; simp
  rw [this]; exact h

theorem nsd_tz_inj (i j : ℕ) (hi : i < R) (hj : j < R)
    (h : nsdTz (nsdSrt wid tag R) i = nsdTz (nsdSrt wid tag R) j) : i = j := by
  have e1 := nsd_entry wid tag R i hi
  have e2 := nsd_entry wid tag R j hj
  have hl : j < (nsdSrt wid tag R).length := by rw [nsd_srt_len]; exact hj
  have hl' : i < (nsdSrt wid tag R).length := by rw [nsd_srt_len]; exact hi
  rw [List.getD_eq_getElem _ _ hl'] at e1
  rw [List.getD_eq_getElem _ _ hl] at e2
  rw [h] at e1
  exact (List.Nodup.getElem_inj_iff (nsd_srt_nodup wid tag R)).1 (e1.trans e2.symm)

theorem nsd_tz_surj (z : ℕ) (hz : z < R) : ∃ j < R, nsdTz (nsdSrt wid tag R) j = z := by
  have hm : [(wid z : ℤ), (tag z : ℤ), (z : ℤ)] ∈ nsdSrt wid tag R :=
    (nsd_srt_perm wid tag R).symm.subset (by
      simp only [nsdRows, List.mem_map, List.mem_range]; exact ⟨z, hz, rfl⟩)
  obtain ⟨j, hj, hjj⟩ := List.mem_iff_getElem.1 hm
  have hjR : j < R := by rw [nsd_srt_len] at hj; exact hj
  refine ⟨j, hjR, ?_⟩
  have := nsd_entry wid tag R j hjR
  rw [List.getD_eq_getElem _ _ hj, hjj] at this
  have h3 := congrArg (fun l => l.getD 2 0) this
  simpa using h3.symm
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F8: the run representatives of the sorted list
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable (wid tag : ℕ → ℕ) (R : ℕ)

theorem nsd_kmono (i j : ℕ) (hij : i ≤ j) (hj : j < R) :
    nsdTw (nsdSrt wid tag R) i < nsdTw (nsdSrt wid tag R) j ∨
      (nsdTw (nsdSrt wid tag R) i = nsdTw (nsdSrt wid tag R) j ∧
        nsdTt (nsdSrt wid tag R) i ≤ nsdTt (nsdSrt wid tag R) j) := by
  rcases Nat.eq_or_lt_of_le hij with rfl | h
  · right; exact ⟨rfl, le_rfl⟩
  · have := nsd_srt_ord wid tag R i j h hj
    omega

theorem nsd_rep_spec (j : ℕ) (hj : j < R) :
    ∃ i0 ≤ j, nsdRep (nsdTw (nsdSrt wid tag R)) (nsdTt (nsdSrt wid tag R))
        (nsdTz (nsdSrt wid tag R)) j = nsdTz (nsdSrt wid tag R) i0 ∧
      nsdTw (nsdSrt wid tag R) i0 = nsdTw (nsdSrt wid tag R) j ∧
      nsdTt (nsdSrt wid tag R) i0 = nsdTt (nsdSrt wid tag R) j ∧
      ∀ i < i0, ¬(nsdTw (nsdSrt wid tag R) i = nsdTw (nsdSrt wid tag R) j ∧
        nsdTt (nsdSrt wid tag R) i = nsdTt (nsdSrt wid tag R) j) := by
  induction j with
  | zero => exact ⟨0, le_rfl, rfl, rfl, rfl, fun i hi => absurd hi (by omega)⟩
  | succ j ih =>
    obtain ⟨i0, h1, h2, h3, h4, h5⟩ := ih (by omega)
    by_cases hc : nsdTw (nsdSrt wid tag R) (j+1) = nsdTw (nsdSrt wid tag R) j ∧
        nsdTt (nsdSrt wid tag R) (j+1) = nsdTt (nsdSrt wid tag R) j
    · refine ⟨i0, by omega, ?_, by rw [h3, hc.1], by rw [h4, hc.2], fun i hi => ?_⟩
      · simp only [nsdRep, if_pos hc]; exact h2
      · rw [hc.1, hc.2]; exact h5 i hi
    · refine ⟨j+1, le_rfl, ?_, rfl, rfl, fun i hi hh => ?_⟩
      · simp only [nsdRep, if_neg hc]
      · have a1 := nsd_kmono wid tag R i j (by omega) (by omega)
        have a2 := nsd_kmono wid tag R j (j+1) (by omega) hj
        apply hc
        omega

theorem nsd_rep_min (j : ℕ) (hj : j < R) (z' : ℕ) (hz' : z' < R)
    (h1 : wid z' = nsdTw (nsdSrt wid tag R) j) (h2 : tag z' = nsdTt (nsdSrt wid tag R) j) :
    nsdRep (nsdTw (nsdSrt wid tag R)) (nsdTt (nsdSrt wid tag R)) (nsdTz (nsdSrt wid tag R)) j ≤ z' := by
  obtain ⟨i0, h0, e, a1, a2, a3⟩ := nsd_rep_spec wid tag R j hj
  obtain ⟨i', hi', rfl⟩ := nsd_tz_surj wid tag R z' hz'
  obtain ⟨z, hz, b1, b2, b3⟩ := nsd_srt_tw wid tag R i' hi'
  rw [b1] at h1 h2
  rw [← b2] at h1
  rw [← b3] at h2
  rw [e]
  by_cases hle : i' < i0
  · exact absurd ⟨h1, h2⟩ (a3 i' hle)
  · rcases Nat.eq_or_lt_of_le (not_lt.1 hle) with rfl | hlt
    · exact le_rfl
    · have := nsd_srt_ord wid tag R i0 i' hlt hi'
      omega

theorem nsd_rep_eq (j : ℕ) (hj : j < R) :
    nsdRep (nsdTw (nsdSrt wid tag R)) (nsdTt (nsdSrt wid tag R)) (nsdTz (nsdSrt wid tag R)) j =
      nsdFirst wid tag (nsdTz (nsdSrt wid tag R) j) := by
  obtain ⟨i0, h0, e, a1, a2, a3⟩ := nsd_rep_spec wid tag R j hj
  obtain ⟨z, hz, b1, b2, b3⟩ := nsd_srt_tw wid tag R j hj
  obtain ⟨z0, hz0, c1, c2, c3⟩ := nsd_srt_tw wid tag R i0 (by omega)
  have hsp := nsdFirst_spec wid tag (nsdTz (nsdSrt wid tag R) j)
  have hle := nsdFirst_le wid tag (nsdTz (nsdSrt wid tag R) j)
  refine le_antisymm ?_ ?_
  · refine nsd_rep_min wid tag R j hj _ (by omega) ?_ ?_
    · rw [hsp.1, b1, b2]
    · rw [hsp.2, b1, b3]
  · rw [e]
    refine nsdFirst_min wid tag _ _ ?_ ?_
    · rw [c1, ← c2, a1, b2, b1]
    · rw [c1, ← c3, a2, b3, b1]

theorem nsdRpMem_at (μ : ℕ → ℤ) (rpA : ℕ) (tz rep : ℕ → ℕ) (n : ℕ)
    (hinj : ∀ i < n, ∀ i' < n, tz i = tz i' → i = i') (j : ℕ) :
    ∀ n' ≤ n, j < n' → nsdRpMem μ rpA tz rep n' (rpA + tz j) = (rep j : ℤ)
  | 0, _, h => by omega
  | n'+1, hn, hj => by
    rw [nsdRpMem_succ]
    by_cases hjn : j = n'
    · subst hjn; simp
    · rw [Function.update_of_ne (fun h => hjn (hinj j (by omega) n' (by omega) (by omega)))]
      exact nsdRpMem_at μ rpA tz rep n hinj j n' (by omega) (by omega)

/-- **The `rp` table**: `rpA+z ↦` the first request with the same word id and tag. -/
theorem nsd_rp_table (μ : ℕ → ℤ) (rpA : ℕ) (z : ℕ) (hz : z < R) :
    nsdRpMem μ rpA (nsdTz (nsdSrt wid tag R))
      (nsdRep (nsdTw (nsdSrt wid tag R)) (nsdTt (nsdSrt wid tag R)) (nsdTz (nsdSrt wid tag R))) R
      (rpA + z) = (nsdFirst wid tag z : ℤ) := by
  obtain ⟨j, hj, rfl⟩ := nsd_tz_surj wid tag R z hz
  rw [nsdRpMem_at μ rpA _ _ R (fun i hi i' hi' h => nsd_tz_inj wid tag R i i' hi hi' h) j R le_rfl hj,
    nsd_rep_eq wid tag R j hj]

/-- Outside the table the memory is unchanged. -/
theorem nsd_rp_out (μ : ℕ → ℤ) (rpA : ℕ) (y : ℕ) (hy : y < rpA ∨ rpA + R ≤ y) :
    nsdRpMem μ rpA (nsdTz (nsdSrt wid tag R))
      (nsdRep (nsdTw (nsdSrt wid tag R)) (nsdTt (nsdSrt wid tag R)) (nsdTz (nsdSrt wid tag R))) R y =
      μ y :=
  nsdRpMem_ne _ _ _ _ _ _ fun i hi => by
    have := nsd_tz_lt wid tag R i hi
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F9: the cells the driver reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- **The cells read by the prelude**, and the tables of word ids and tags. -/
structure NsdRd (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (space : ℕ)
    (rd ra ctx dsc rt wt lo : ℕ) : Prop where
  m1 : KRLd mem live space (k.r₁+1) k.o.r₀
  m2 : KRLd mem live space (k.r₁+2) k.ng
  m3 : KRLd mem live space (k.r₁+3) k.gdT
  m4 : KRLd mem live space (k.r₁+4) k.rOff
  m5 : KRLd mem live space (k.r₁+5) k.grp
  m6 : KRLd mem live space (k.o.r₀+1) rd
  m7 : KRLd mem live space (rd+1) ra
  m8 : KRLd mem live space (ra+1) ctx
  m9 : KRLd mem live space (ra+4) k.o.D.cols
  m10 : KRLd mem live space (rd+2) dsc
  m11 : KRLd mem live space (ctx+9) lo
  m12 : KRLd mem live space (ctx+10) (lo+h2QReqs x hp)
  m13 : KRLd mem live space (dsc+5) rt
  m14 : KRLd mem live space (dsc+8) wt
  req : ∀ z : Fin (h2QReqs x hp), mem (rt+z.val) = ((k.o.D.request z : ℕ) : ℤ) ∧
    ((rt+z.val : ℕ) : ℤ) ∈ live ∧ rt+z.val < k.o.fr₀
  wid : ∀ z z' : Fin (h2QReqs x hp), 0 ≤ mem (wt+z.val) ∧ ((wt+z.val : ℕ) : ℤ) ∈ live ∧
    wt+z.val < k.o.fr₀ ∧ (mem (wt+z.val) = mem (wt+z'.val) ↔ k.o.D.query z = k.o.D.query z')
  below : rd+2 < k.o.fr₀ ∧ ctx+10 < k.o.fr₀ ∧ ra+4 < k.o.fr₀ ∧ dsc+8 < k.o.fr₀ ∧
    k.o.r₀+1 < k.o.fr₀ ∧ rt+h2QReqs x hp ≤ k.o.fr₀ ∧ wt+h2QReqs x hp ≤ k.o.fr₀

theorem nsd_rd (k : H2Q3NKObj C x hp) (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (hsp : k.fr₁ ≤ lim.space) :
    ∃ rd ra ctx dsc rt wt lo, NsdRd k mem live lim.space rd ra ctx dsc rt wt lo := by
  obtain ⟨hRo, hr0r1, hSegK, hDenseK, hr1fr, -⟩ := h
  obtain ⟨hSeg0, hDense0, hr0fr, hBase, -⟩ := hRo
  obtain ⟨hfrd, hDA, hLn, hCat, hSh⟩ := hBase
  obtain ⟨hF0, hNat, -, -, -⟩ := hDA
  obtain ⟨ra, fra, dsc, geo, e, hSegR, hDenseR, hfra, hrdfr, hDictAt, hDNat, hGeo⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hbk, hbf, -⟩ := hDictAt
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, d0, d1, d2, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, -⟩ := hDNat
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have cx : ∀ i (hi : i < 14), mem (ctx+i) = (passContext x hp F0 stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCSeg i _
  have cl : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have c9 : mem (ctx+9) = (loBase x F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 9 (by norm_num)
  have c10 : mem (ctx+10) = (hiBase x hp F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 10 (by norm_num)
  have hw : hiBase x hp F0 = loBase x F0 + h2QReqs x hp := by
    simp only [hiBase, slabWidth, h2QReqs]
  have g1 : mem (k.o.rd+1) = ra := by simpa using hSegR 1 (by simp)
  have g2 : mem (k.o.rd+2) = dsc := by simpa using hSegR 2 (by simp)
  have a1 : mem (ra+1) = ctx := by simpa using cSeg 1 (by simp)
  have a4 : mem (ra+4) = k.o.D.cols := by simpa using cSeg 4 (by simp)
  have s5 : mem (dsc+5) = reqTab := by simpa using d0 5 (by simp)
  have s8 : mem (dsc+8) = widTab := by simpa using d0 8 (by simp)
  have r0m : mem (k.o.r₀+1) = k.o.rd := by simpa using hSeg0 1 (by simp)
  refine ⟨k.o.rd, ra, ctx, dsc, reqTab, widTab, loBase x F0, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨by simpa using hSegK 1 (by simp), sl _ 6 hDenseK 1 (by norm_num), by omega⟩
  · exact ⟨by simpa using hSegK 2 (by simp), sl _ 6 hDenseK 2 (by norm_num), by omega⟩
  · exact ⟨by simpa using hSegK 3 (by simp), sl _ 6 hDenseK 3 (by norm_num), by omega⟩
  · exact ⟨by simpa using hSegK 4 (by simp), sl _ 6 hDenseK 4 (by norm_num), by omega⟩
  · exact ⟨by simpa using hSegK 5 (by simp), sl _ 6 hDenseK 5 (by norm_num), by omega⟩
  · exact ⟨r0m, sl _ 7 hDense0 1 (by norm_num), by omega⟩
  · exact ⟨g1, sl _ 4 hDenseR 1 (by norm_num), by omega⟩
  · exact ⟨a1, sl _ 6 cSpan 1 (by norm_num), by omega⟩
  · exact ⟨a4, sl _ 6 cSpan 4 (by norm_num), by omega⟩
  · exact ⟨g2, sl _ 4 hDenseR 2 (by norm_num), by omega⟩
  · exact ⟨by rw [c9], cl 9 (by norm_num), by omega⟩
  · exact ⟨by rw [c10, hw], cl 10 (by norm_num), by omega⟩
  · exact ⟨s5, sl _ 9 d1 5 (by norm_num), by omega⟩
  · exact ⟨s8, sl _ 9 d1 8 (by norm_num), by omega⟩
  · intro z
    exact ⟨by exact_mod_cast (hreq z).1, sl _ _ e3 z.val z.isLt, by omega⟩
  · intro z z'
    exact ⟨(hwid z z').1, sl _ _ e5 z.val z.isLt, by have := z.isLt; omega, (hwid z z').2⟩
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F10: the procedure

Registers: `1 r₁`, `2 fr₁`, `3 r₀`, `4 ng`, `5 gdT`, `6 rOff`, `7 grp`, `8 rd`, `9 ra`, `10 ctx`,
`11 cols`, `12 R`, `13, 14` the bounds of the request range, `15 dsc`, `16 reqTab`, `17 widTab`,
`18 aOff`, `19 g` (= `z₀` for `cols = 0`), `20 tri`, `21 scr`, `22 T` (`2ng`), `23 F`, `24 a`, `25 K`,
`27 ptab`, loop: `28 z`, `29 rp z`, `30 |rl z|`, `31 aPtr`, `32 a₁`, `33 w`, `34 ptr`.
Layout: `aOff (2R) | g (10+TF) | tri (3R) | scr (3R; rp table, ptab) | tables`.
Library: `[driver, init, tri, ksum, rpfill, aoffz]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def nsdSeq : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: l => s ;; nsdSeq l

def nsdCz (p : ℕ) (args : List Expr) (x : ℕ) : Stmt := .call p args x ;; .set x (k 0)

def nsdPA : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 1 +' k 2), .ld 5 (v 1 +' k 3), .ld 6 (v 1 +' k 4),
   .ld 7 (v 1 +' k 5), .ld 8 (v 3 +' k 1), .ld 9 (v 8 +' k 1), .ld 10 (v 9 +' k 1),
   .ld 11 (v 9 +' k 4), .ld 15 (v 8 +' k 2), .ld 13 (v 10 +' k 9), .ld 14 (v 10 +' k 10),
   .set 12 (v 14 -' v 13), .ld 16 (v 15 +' k 5), .ld 17 (v 15 +' k 8), .set 18 (v 2),
   .set 19 (v 18 +' (v 12 +' v 12))]

def nsdZ1 : List Sm := [.set 22 (v 4 +' v 4)]
def nsdZ2 : List Sm := [.set 24 (v 19 +' v 22)]

/-- The record. -/
def nsdRecS : List Sm :=
  [.st (v 24) (v 24 +' k 7), .st (v 24 +' k 1) (v 3), .st (v 24 +' k 2) (v 4),
   .st (v 24 +' k 3) (v 5), .st (v 24 +' k 4) (v 6), .st (v 24 +' k 5) (v 7),
   .st (v 24 +' k 6) (v 18), .set 0 (v 24)]

def nsdPB1 : List Sm :=
  [.ld 22 (v 19), .ld 23 (v 19 +' k 1), .set 20 ((v 19 +' k 10) +' (v 22 *' v 23)),
   .set 21 (v 20 +' (v 12 *' k 3)), .set 24 (v 21 +' (v 12 *' k 3))]
def nsdPB2 : List Sm := [.set 27 (v 21 +' v 12)]

def nsdLP : List Sm := [.ld 29 (v 21 +' v 28)]
def nsdNewA : List Sm :=
  [.set 31 (v 24), .ld 30 ((v 6 +' (v 28 *' k 2)) +' k 1), .set 32 (v 31 +' (v 30 +' v 30)),
   .set 33 (v 32 +' v 25)]
def nsdNewB : List Sm := [.st (v 27 +' v 28) (v 31)]
def nsdPost : List Sm :=
  [.ld 34 (v 27 +' v 29), .ld 30 ((v 6 +' (v 28 *' k 2)) +' k 1),
   .st (v 18 +' (v 28 *' k 2)) (v 34), .st ((v 18 +' (v 28 *' k 2)) +' k 1) (v 30)]

def nsdNewS (A : H2Q3NSAddr) : Stmt :=
  nsdSeq [smStmt nsdNewA, .call A.row [v 1, v 19, v 28, v 31, v 32, v 33] 24, smStmt nsdNewB]

/-- The body of the loop over the requests. -/
def nsdLoopBody (A : H2Q3NSAddr) : Stmt :=
  nsdSeq [smStmt nsdLP, .ite (.eq (v 29) (v 28)) (nsdNewS A) .skip]

/-- The second loop: the entry of the request in the offset table. -/
def nsdPost2 : List Sm := nsdLP ++ nsdPost

def nsdZB (A : H2Q3NSAddr) : Stmt :=
  nsdSeq [smStmt nsdZ1, nsdCz (A.driver+1) [v 19, v 22, k 0] 23,
    nsdCz (A.driver+5) [v 18, v 6, v 12, v 19] 23, smStmt nsdZ2, smStmt nsdRecS]

def nsdPB (A : H2Q3NSAddr) : Stmt :=
  nsdSeq [nsdCz A.sglob [v 1, v 19] 23, smStmt nsdPB1, nsdCz (A.driver+2) [v 20, v 17, v 16, v 12] 25,
    nsdCz A.sort [v 12, k 3, v 20, v 21] 25, .call (A.driver+3) [v 7, v 4] 25,
    nsdCz (A.driver+4) [v 20, v 12, v 21] 26, smStmt nsdPB2,
    Stmt.for 28 (v 12) (nsdLoopBody A), Stmt.for 28 (v 12) (smStmt nsdPost2), smStmt nsdRecS]

/-- The procedure `driver`. -/
def nsdBody (A : H2Q3NSAddr) : Stmt :=
  smStmt nsdPA ;; .ite (.eq (v 11) (k 0)) (nsdZB A) (nsdPB A)

def nsdLib (A : H2Q3NSAddr) : Program := [nsdBody A, h2q3m3Init, nsdTri, nsdKs, nsdRp, nsdAo]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part F11: the environment and the prelude block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The hypotheses of `H2Q3NSDriverSpec`. -/
structure NsdEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  hrec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live
  std : Std lim
  dep : d+9 ≤ lim.depth
  sp : k.fr₁+h2Q3NSelCells k mem ≤ lim.space
  w1 : ((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word
  w2 : (0 < k.o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word)
  w4 : ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nsd_pa_ok (s : SlSt) (r1 fr1 r0 ng gdT rOff grp rd ra ctx cols dsc rt wt lo R : ℕ)
    (h1 : s.ρ 1 = r1) (h2 : s.ρ 2 = fr1)
    (m1 : KRLd s.μ s.r lim.space (r1+1) r0) (m2 : KRLd s.μ s.r lim.space (r1+2) ng)
    (m3 : KRLd s.μ s.r lim.space (r1+3) gdT) (m4 : KRLd s.μ s.r lim.space (r1+4) rOff)
    (m5 : KRLd s.μ s.r lim.space (r1+5) grp) (m6 : KRLd s.μ s.r lim.space (r0+1) rd)
    (m7 : KRLd s.μ s.r lim.space (rd+1) ra) (m8 : KRLd s.μ s.r lim.space (ra+1) ctx)
    (m9 : KRLd s.μ s.r lim.space (ra+4) cols) (m10 : KRLd s.μ s.r lim.space (rd+2) dsc)
    (m11 : KRLd s.μ s.r lim.space (ctx+9) lo) (m12 : KRLd s.μ s.r lim.space (ctx+10) (lo+R))
    (m13 : KRLd s.μ s.r lim.space (dsc+5) rt) (m14 : KRLd s.μ s.r lim.space (dsc+8) wt)
    (hB : lim.space ≤ B) (hB10 : 10 ≤ B) (hsp : fr1+2*R ≤ lim.space) (hR : R ≤ B) :
    smOk h2q3nkuE0 lim P d B nsdPA s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  obtain ⟨a3, l3, p3⟩ := m3
  obtain ⟨a4, l4, p4⟩ := m4
  obtain ⟨a5, l5, p5⟩ := m5
  obtain ⟨a6, l6, p6⟩ := m6
  obtain ⟨a7, l7, p7⟩ := m7
  obtain ⟨a8, l8, p8⟩ := m8
  obtain ⟨a9, l9, p9⟩ := m9
  obtain ⟨a10, l10, p10⟩ := m10
  obtain ⟨a11, l11, p11⟩ := m11
  obtain ⟨a12, l12, p12⟩ := m12
  obtain ⟨a13, l13, p13⟩ := m13
  obtain ⟨a14, l14, p14⟩ := m14
  simp only [nsdPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h1, h2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, a1, a2, a3, a4, a5,
    a6, a7, a8, a9, a10, a11, a12, a13, a14, Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem nsd_pa_run (s : SlSt) (r1 fr1 r0 ng gdT rOff grp rd ra ctx cols dsc rt wt lo R : ℕ)
    (h1 : s.ρ 1 = r1) (h2 : s.ρ 2 = fr1)
    (a1 : s.μ (r1+1) = r0) (a2 : s.μ (r1+2) = ng) (a3 : s.μ (r1+3) = gdT)
    (a4 : s.μ (r1+4) = rOff) (a5 : s.μ (r1+5) = grp) (a6 : s.μ (r0+1) = rd)
    (a7 : s.μ (rd+1) = ra) (a8 : s.μ (ra+1) = ctx) (a9 : s.μ (ra+4) = cols)
    (a10 : s.μ (rd+2) = dsc) (a11 : s.μ (ctx+9) = lo) (a12 : s.μ (ctx+10) = (lo+R : ℕ))
    (a13 : s.μ (dsc+5) = rt) (a14 : s.μ (dsc+8) = wt) :
    let t := smRun h2q3nkuE0 nsdPA s
    t.ρ 3 = r0 ∧ t.ρ 4 = ng ∧ t.ρ 5 = gdT ∧ t.ρ 6 = rOff ∧ t.ρ 7 = grp ∧ t.ρ 11 = cols ∧
      t.ρ 12 = R ∧ t.ρ 15 = dsc ∧ t.ρ 16 = rt ∧ t.ρ 17 = wt ∧ t.ρ 18 = fr1 ∧
      t.ρ 19 = fr1+(R+R) ∧
      (∀ x, (x < 3 ∨ 20 ≤ x) → t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [nsdPA, smRun, Sm.step_ld', Sm.step_set', slEv, h1, h2, a1, a2, a3, a4, a5, a6, a7, a8,
    a9, a10, a11, a12, a13, a14, Function.update_apply, Nat.reduceEqDiff, reduceIte,
    Int.toNat_natCast]
  and_intros <;> try simp
  intro x hx
  have : ∀ n : ℕ, (x < 3 ∨ 20 ≤ x) → x ≠ n ∨ n < 3 ∨ 20 ≤ n → True := fun _ _ _ => trivial
  rcases hx with hx | hx
  · simp [show x ≠ 19 by omega, show x ≠ 18 by omega, show x ≠ 17 by omega, show x ≠ 16 by omega,
      show x ≠ 12 by omega, show x ≠ 14 by omega, show x ≠ 13 by omega, show x ≠ 15 by omega,
      show x ≠ 11 by omega, show x ≠ 10 by omega, show x ≠ 9 by omega, show x ≠ 8 by omega,
      show x ≠ 7 by omega, show x ≠ 6 by omega, show x ≠ 5 by omega, show x ≠ 4 by omega,
      show x ≠ 3 by omega]
  · simp [show x ≠ 19 by omega, show x ≠ 18 by omega, show x ≠ 17 by omega, show x ≠ 16 by omega,
      show x ≠ 12 by omega, show x ≠ 14 by omega, show x ≠ 13 by omega, show x ≠ 15 by omega,
      show x ≠ 11 by omega, show x ≠ 10 by omega, show x ≠ 9 by omega, show x ≠ 8 by omega,
      show x ≠ 7 by omega, show x ≠ 6 by omega, show x ≠ 5 by omega, show x ≠ 4 by omega,
      show x ≠ 3 by omega]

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G1: sequencing combinators
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- A straight-line block followed by more. -/
theorem nsd_sm_seq (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt) (r0 : Set ℤ)
    (hr : s.r ⊆ r0) (hok : smOk h2q3nkuE0 lim P d B l s) {T1 T5 : ℕ}
    (hT : smCost h2q3nkuE0 l s ≤ T1) {REST : Stmt} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ r', (smRun h2q3nkuE0 l s).r ⊆ r' →
      IEnds lim P d REST (smRun h2q3nkuE0 l s).σ r' T5 Qf) :
    IEnds lim P d (smStmt l ;; REST) s.σ r0 (T1+T5) Qf :=
  h2q3nku_seq (T1 := T1) (T2 := T5)
    ((smIEnds h2q3nkuE0 hB l s r0 hr hok).mono hT (fun _ _ h => h))
    (fun σ' r' ⟨h1, h2⟩ => h1 ▸ hrest r' h2)

/-- A call (result in register `x`) followed by more. -/
theorem nsd_call_seq (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R)
    (hnn : ∀ ret μ' r', R ret μ' r' → 0 ≤ ret) {REST : Stmt} {T5 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d REST (⟨Function.update s.ρ x ret.toNat, μ', r'⟩ : SlSt).σ r' T5 Qf) :
    IEnds lim P d (.call p args x ;; REST) s.σ r0 (((args.map Expr.cost).sum+2+T')+T5) Qf :=
  h2q3nku_seq (h2q3nkr_call_nat hB p args x s r0 hargs hd hp hnn)
    (fun σ' r' ⟨ret, μ', hR, h⟩ => h ▸ hrest ret μ' r' hR)

/-- A call with discarded result followed by more. -/
theorem nsd_cz_seq (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d REST (⟨Function.update s.ρ x 0, μ', r'⟩ : SlSt).σ r' T5 Qf) :
    IEnds lim P d ((.call p args x ;; .set x (k 0)) ;; REST) s.σ r0
      ((((args.map Expr.cost).sum+2+T')+2)+T5) Qf :=
  h2q3nku_seq (h2q3nkr_call_zero hB p args x s r0 hargs hd hp)
    (fun σ' r' ⟨ret, μ', hR, h⟩ => h ▸ hrest ret μ' r' hR)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G2: layout, word ids, run representatives
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} (k : H2Q3NKObj C x hp)
  {mem : ℕ → ℤ} {live : Set ℤ}

/-! ## The layout -/

def nsdG : ℕ := k.fr₁+2*h2QReqs x hp
def nsdTop : ℕ := nsdG k+(10+k.o.T*k.o.F)
def nsdScr : ℕ := nsdTop k+3*h2QReqs x hp
def nsdPt : ℕ := nsdScr k+h2QReqs x hp
def nsdA0 : ℕ := nsdScr k+3*h2QReqs x hp
def nsdK (mem : ℕ → ℤ) : ℕ := ∑ s : Fin k.ng, k.keysOf mem s

/-! ## Word ids and tags -/

/-- The natural number stored at `a+z`. -/
def nsdNat (mem : ℕ → ℤ) (a z : ℕ) : ℕ := (mem (a+z)).toNat

variable {k}

theorem nsd_wid_eq {rd ra ctx dsc rt wt lo sp : ℕ} (h : NsdRd k mem live sp rd ra ctx dsc rt wt lo)
    (z : Fin (h2QReqs x hp)) : mem (wt+z.val) = (nsdNat mem wt z.val : ℤ) := by
  have := (h.wid z z).1
  simp only [nsdNat]; omega

theorem nsd_tag_eq' {rd ra ctx dsc rt wt lo sp : ℕ} (h : NsdRd k mem live sp rd ra ctx dsc rt wt lo)
    (z : Fin (h2QReqs x hp)) : mem (rt+z.val) = (nsdNat mem rt z.val : ℤ) ∧
      nsdNat mem rt z.val = k.o.D.request z := by
  have := (h.req z).1
  have e : nsdNat mem rt z.val = k.o.D.request z := by
    unfold nsdNat; rw [this]; exact Int.toNat_natCast _
  exact ⟨by rw [e]; exact this, e⟩

theorem nsd_wid_iff {rd ra ctx dsc rt wt lo sp : ℕ} (h : NsdRd k mem live sp rd ra ctx dsc rt wt lo)
    (z z' : Fin (h2QReqs x hp)) :
    nsdNat mem wt z.val = nsdNat mem wt z'.val ↔ k.o.D.query z = k.o.D.query z' := by
  rw [← (h.wid z z').2.2.2]
  rw [nsd_wid_eq h z, nsd_wid_eq h z']
  exact_mod_cast Iff.rfl

/-- The representative of a request: the first with the same word id and tag. -/
def nsdRq (rt wt : ℕ) (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) : Fin (h2QReqs x hp) :=
  ⟨nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val,
    lt_of_le_of_lt (nsdFirst_le _ _ _) z.isLt⟩

theorem nsd_rq_qr {rd ra ctx dsc rt wt lo sp : ℕ} (h : NsdRd k mem live sp rd ra ctx dsc rt wt lo)
    (z : Fin (h2QReqs x hp)) :
    k.o.D.query (nsdRq rt wt mem z) = k.o.D.query z ∧
      k.o.D.request (nsdRq rt wt mem z) = k.o.D.request z := by
  obtain ⟨h1, h2⟩ := nsdFirst_spec (nsdNat mem wt) (nsdNat mem rt) z.val
  refine ⟨(nsd_wid_iff h _ _).1 h1, ?_⟩
  rw [← (nsd_tag_eq' h _).2, ← (nsd_tag_eq' h z).2]
  exact h2


/-- The representatives among the first `j` requests. -/
def nsdReps (rt wt : ℕ) (mem : ℕ → ℤ) (j : ℕ) : Finset (Fin (h2QReqs x hp)) :=
  Finset.univ.filter fun z => z.val < j ∧ nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val = z.val

theorem nsd_reps_uniq {rd ra ctx dsc rt wt lo sp : ℕ}
    (h : NsdRd k mem live sp rd ra ctx dsc rt wt lo) (j : ℕ) :
    ∀ z ∈ nsdReps (x := x) (hp := hp) rt wt mem j, ∀ z' ∈ nsdReps (x := x) (hp := hp) rt wt mem j,
      k.o.D.query z = k.o.D.query z' → k.o.D.request z = k.o.D.request z' → z = z' := by
  intro z hz z' hz' hq hr
  simp only [nsdReps, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
  have e1 : nsdNat mem wt z.val = nsdNat mem wt z'.val := (nsd_wid_iff h z z').2 hq
  have e2 : nsdNat mem rt z.val = nsdNat mem rt z'.val := by
    rw [(nsd_tag_eq' h z).2, (nsd_tag_eq' h z').2, hr]
  have := nsdFirst_congr (nsdNat mem wt) (nsdNat mem rt) z.val z'.val e1.symm e2.symm
  exact Fin.ext (by omega)

theorem nsd_reps_succ (rt wt : ℕ) (mem : ℕ → ℤ) (j : ℕ) (hj : j < h2QReqs x hp) :
    nsdReps (x := x) (hp := hp) rt wt mem (j+1) =
      if nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j then
        insert ⟨j, hj⟩ (nsdReps rt wt mem j) else nsdReps rt wt mem j := by
  by_cases hf : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j
  · rw [if_pos hf]
    ext z
    simp only [nsdReps, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hz : z.val = j
      · left; exact Fin.ext hz
      · right; exact ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by simp, hf⟩
      · exact ⟨by omega, h2⟩
  · rw [if_neg hf]
    ext z
    simp only [nsdReps, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hz
      have : z.val = j := by omega
      rw [this] at h2; exact hf h2
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G3: the prelude stage and the register frame
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} (k : H2Q3NKObj C x hp)
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The registers after the prelude block. -/
structure NsdReg (rt wt dsc : ℕ) (t : SlSt) : Prop where
  r1 : t.ρ 1 = k.r₁
  r2 : t.ρ 2 = k.fr₁
  r3 : t.ρ 3 = k.o.r₀
  r4 : t.ρ 4 = k.ng
  r5 : t.ρ 5 = k.gdT
  r6 : t.ρ 6 = k.rOff
  r7 : t.ρ 7 = k.grp
  r11 : t.ρ 11 = k.o.D.cols
  r12 : t.ρ 12 = h2QReqs x hp
  r15 : t.ρ 15 = dsc
  r16 : t.ρ 16 = rt
  r17 : t.ρ 17 = wt
  r18 : t.ρ 18 = k.fr₁
  r19 : t.ρ 19 = nsdG k

variable {k}

/-- The words and space bounds in terms of `B = lim.word.toNat`. -/
theorem nsd_words (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word ∧ lim.space ≤ lim.word.toNat ∧ 10 ≤ lim.word.toNat := by
  have h100 : 100 ≤ lim.word := E.std.const_le
  have h5 := E.std.space_le
  refine ⟨by omega, by omega, by omega⟩

theorem nsd_cells_ge (mem : ℕ → ℤ) :
    7+8*h2QReqs x hp+(10+k.o.T*k.o.F)+h2Q3NRowWs k.o+16 ≤ h2Q3NSelCells k mem := by
  unfold h2Q3NSelCells
  omega

theorem nsd_s1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB10 : 10 ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx dsc rt wt lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo)
    (t0 : SlSt) (h1 : t0.ρ 1 = k.r₁) (h2 : t0.ρ 2 = k.fr₁) (tμ : t0.μ = mem) (tr : t0.r = live)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ t : SlSt, NsdReg k rt wt dsc t → t.μ = mem → t.r = live →
      (∀ y, (y < 3 ∨ 20 ≤ y) → t.ρ y = t0.ρ y) → ∀ r', t.r ⊆ r' →
      IEnds lim P d REST t.σ r' T5 Qf) :
    IEnds lim P d (smStmt nsdPA ;; REST) t0.σ live (100+T5) Qf := by
  have hsp := E.sp
  have hc := nsd_cells_ge (k := k) mem
  have hR : h2QReqs x hp ≤ B := by omega
  have hok := nsd_pa_ok (lim := lim) (P := P) (d := d) (B := B) t0 k.r₁ k.fr₁ k.o.r₀ k.ng k.gdT
    k.rOff k.grp rd ra ctx k.o.D.cols dsc rt wt lo (h2QReqs x hp) h1 h2
    (by rw [tμ, tr]; exact hr.m1) (by rw [tμ, tr]; exact hr.m2) (by rw [tμ, tr]; exact hr.m3)
    (by rw [tμ, tr]; exact hr.m4) (by rw [tμ, tr]; exact hr.m5) (by rw [tμ, tr]; exact hr.m6)
    (by rw [tμ, tr]; exact hr.m7) (by rw [tμ, tr]; exact hr.m8) (by rw [tμ, tr]; exact hr.m9)
    (by rw [tμ, tr]; exact hr.m10) (by rw [tμ, tr]; exact hr.m11) (by rw [tμ, tr]; exact hr.m12)
    (by rw [tμ, tr]; exact hr.m13) (by rw [tμ, tr]; exact hr.m14) hBsp hB10 (by omega) hR
  obtain ⟨q3, q4, q5, q6, q7, q11, q12, q15, q16, q17, q18, q19, qo, qm, qr⟩ :=
    nsd_pa_run t0 k.r₁ k.fr₁ k.o.r₀ k.ng k.gdT k.rOff k.grp rd ra ctx k.o.D.cols dsc rt wt lo
      (h2QReqs x hp) h1 h2 (by rw [tμ]; exact hr.m1.1) (by rw [tμ]; exact hr.m2.1) (by rw [tμ]; exact hr.m3.1) (by rw [tμ]; exact hr.m4.1) (by rw [tμ]; exact hr.m5.1) (by rw [tμ]; exact hr.m6.1) (by rw [tμ]; exact hr.m7.1) (by rw [tμ]; exact hr.m8.1) (by rw [tμ]; exact hr.m9.1) (by rw [tμ]; exact hr.m10.1) (by rw [tμ]; exact hr.m11.1) (by rw [tμ]; exact hr.m12.1) (by rw [tμ]; exact hr.m13.1) (by rw [tμ]; exact hr.m14.1)
  refine nsd_sm_seq hB nsdPA t0 live (by rw [tr]) hok (T1 := 100) (by simp [smCost, Sm.cost, nsdPA, Expr.cost]) fun r' hr' => ?_
  refine hrest _ ⟨?_, ?_, q3, q4, q5, q6, q7, q11, q12, q15, q16, q17, q18, ?_⟩ (qm.trans tμ) (qr.trans tr) qo r' hr'
  · rw [qo 1 (by omega), h1]
  · rw [qo 2 (by omega), h2]
  · rw [q19]; unfold nsdG; omega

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G4: the record block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nsd_rec_ok (s : SlSt) (rc r0 ng gdT rOff grp aOff : ℕ)
    (h24 : s.ρ 24 = rc) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h7 : s.ρ 7 = grp) (h18 : s.ρ 18 = aOff) (hsp : rc+7 ≤ lim.space)
    (hB : lim.space ≤ B) (hB5 : 8 ≤ B)
    (hv : max (max (max (max r0 ng) (max gdT rOff)) grp) aOff ≤ lim.space) :
    smOk h2q3nkuE0 lim P d B nsdRecS s := by
  simp only [nsdRecS, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, h24, h3, h4, h5,
    h6, h7, h18, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  and_intros <;> first | trivial | omega

theorem nsd_rec_run (s : SlSt) (rc r0 ng gdT rOff grp aOff : ℕ)
    (h24 : s.ρ 24 = rc) (h3 : s.ρ 3 = r0) (h4 : s.ρ 4 = ng) (h5 : s.ρ 5 = gdT)
    (h6 : s.ρ 6 = rOff) (h7 : s.ρ 7 = grp) (h18 : s.ρ 18 = aOff) :
    let t := smRun h2q3nkuE0 nsdRecS s
    t.ρ 0 = rc ∧ (∀ y, (y < rc ∨ rc+7 ≤ y) → t.μ y = s.μ y) ∧ t.μ rc = ((rc+7 : ℕ) : ℤ) ∧
      t.μ (rc+1) = r0 ∧ t.μ (rc+2) = ng ∧ t.μ (rc+3) = gdT ∧ t.μ (rc+4) = rOff ∧
      t.μ (rc+5) = grp ∧ t.μ (rc+6) = aOff ∧ (∀ i < 7, ((rc+i : ℕ) : ℤ) ∈ t.r) ∧ s.r ⊆ t.r := by
  simp only [nsdRecS, smRun, Sm.step_st_nku, Sm.step_set', slEv, h24, h3, h4, h5, h6, h7, h18,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero]
  refine ⟨by simp, fun y hy => ?_, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    fun i hi => ?_, fun z hz => by simp [hz]⟩
  · split_ifs <;> first | omega | rfl
  · simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G5: the result predicate and the record stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

/-- The result of the driver. -/
def NsdPost (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ'.loc 0 = rc ∧ k.fr₁ ≤ rc ∧ rc+7 ≤ k.fr₁+h2Q3NSelCells k mem ∧
    σ'.mem rc = ((rc+7 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r' ∧ (∀ z < k.fr₁, σ'.mem z = mem z) ∧
    H2Q3NSel C Q Nb M ε ps lim x hp hn source plan b hb σ'.mem r' rc (rc+7)

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- `H2Q3NSelAt` persists when only cells at or above `r'` change. -/
theorem nsd_selAt_frame (hrec : H2Q3NRecAt k.o k.gd mem live0 k.grp k.r₁)
    {μ μ' : ℕ → ℤ} {l l' : Set ℤ} {aOff r' : ℕ}
    (hs : H2Q3NSelAt k.o k.gd k.rl μ l k.grp aOff r') (hA : ∀ y < k.r₁, μ y = mem y)
    (hμ : ∀ y < r', μ' y = μ y) (hl : l ⊆ l') (hr1 : k.r₁ ≤ r') :
    H2Q3NSelAt k.o k.gd k.rl μ' l' k.grp aOff r' := by
  obtain ⟨hin, hz⟩ := hs
  refine ⟨h2q3s7c_in_mono hin hl le_rfl, fun z => ?_⟩
  obtain ⟨ap, h1, h2, h3⟩ := hz z
  refine ⟨ap, h1.congr fun i hi => hμ _ ?_, h2q3s7c_in_mono h2 hl le_rfl, fun t => ?_⟩
  · have := hin.2.1; simp at hi; have := z.isLt; omega
  obtain ⟨kp, sl, e1, e2, e3, e4, e5⟩ := h3 t
  refine ⟨kp, sl, e1.congr fun i hi => hμ _ ?_, e2.congr fun i hi => hμ _ ?_,
    h2q3s7c_in_mono e3 hl le_rfl, e4, fun hc kk => ?_⟩
  · have := h2.2.1; simp at hi; have := t.isLt; omega
  · have := e3.2.1; simp at hi; omega
  · have f1 := nsr_selCond_frame k.o k.gd k.rl hrec (B := μ) (fun y hy => hA y hy) z t kk
    have f2 := nsr_selCond_frame k.o k.gd k.rl hrec (B := μ')
      (fun y hy => (hμ y (by omega)).trans (hA y hy)) z t kk
    exact (e5 hc kk).trans (f1.symm.trans f2)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part C: `H2Q3NSel` from the tables and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The group records persist when the bound grows. -/
theorem nsd_recAt_mono {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {ng : ℕ} (gd : Fin ng → List ℤ) {mem : ℕ → ℤ} {live : Set ℤ}
    {grp fr fr' : ℕ} (h : H2Q3NRecAt o gd mem live grp fr) (hf : fr ≤ fr') :
    H2Q3NRecAt o gd mem live grp fr' := by
  obtain ⟨hin, hs⟩ := h
  refine ⟨h2q3s7c_in_mono hin (Set.Subset.refl _) hf, fun s => ?_⟩
  obtain ⟨t, τ, c, p, ω, keys, dp, kp, kl, hd, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hs s
  exact ⟨t, τ, c, p, ω, keys, dp, kp, kl, hd, h1, h2, h2q3s7c_in_mono h3 (Set.Subset.refl _) hf, h4,
    h5, h6, h2q3s7c_in_mono h7 (Set.Subset.refl _) hf, h8⟩

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
  {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- **The select record** from the keys record, the tables and the new record. -/
theorem nsd_sel_of (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (μ : ℕ → ℤ) (live' : Set ℤ) (aOff r' : ℕ)
    (hSame : ∀ z < k.fr₁, μ z = mem z) (hLive : live ⊆ live') (hr' : k.fr₁ ≤ r')
    (hrec : Seg μ r' [((r'+7 : ℕ) : ℤ),(k.o.r₀ : ℤ),(k.ng : ℤ),(k.gdT : ℤ),(k.rOff : ℤ),
      (k.grp : ℤ),(aOff : ℤ)])
    (hdense : oracleLightDenseSpan live' r' 7)
    (hsel : H2Q3NSelAt k.o k.gd k.rl μ live' k.grp aOff r') :
    H2Q3NSel C Q Nb M ε ps lim x hp hn source plan b hb μ live' r' (r'+7) := by
  have h' := nsr_krec_frame k h hSame hLive
  obtain ⟨hRo, hr0, hSeg, hDense, hr1, hSIn, hgdS, hgdL, hgdO, hrIn, hrz, hsur, hsum, hrec'⟩ := h'
  have hm := fun {a l : ℕ} (hh : H2Q3SIn live' 0 k.r₁ a l) =>
    h2q3s7c_in_mono hh (Set.Subset.refl _) (show k.r₁ ≤ r' by omega)
  refine ⟨k.o, k.ng, k.gdT, k.rOff, k.grp, aOff, k.gd, k.rl, k.rPtr, hRo, by omega, hrec, hdense,
    le_rfl, hm hSIn, fun s => ?_, hgdL, hgdO, hm hrIn, fun z => ?_, hsur, hsum,
    nsd_recAt_mono k.o k.gd hrec' (by omega), hsel⟩
  · exact (hgdS s)
  · obtain ⟨z1, z2, z3, z4, z5⟩ := hrz z
    exact ⟨z1, z2, hm z3, z4, z5⟩

/-- **`H2Q3NSelAt` for `cols = 0`**: every request points at one zero block (empty slot lists). -/
theorem nsd_selAt_zero (k : H2Q3NKObj C x hp)
    (μ : ℕ → ℤ) (live' : Set ℤ) (aOff r' z₀ m : ℕ)
    (hc0 : k.o.D.cols = 0) (hm : ∀ z, (k.rl z).length ≤ m) (hz : ∀ i < 2*m, μ (z₀+i) = 0)
    (hzd : oracleLightDenseSpan live' z₀ (2*m)) (hzr : z₀+2*m ≤ r')
    (hoff : ∀ z : Fin (h2QReqs x hp), Seg μ (aOff+2*z.val) [(z₀ : ℤ),((k.rl z).length : ℤ)])
    (hoffIn : H2Q3SIn live' 0 r' aOff (2*h2QReqs x hp)) :
    H2Q3NSelAt k.o k.gd k.rl μ live' k.grp aOff r' := by
  refine ⟨hoffIn, fun z => ⟨z₀, hoff z, ⟨Nat.zero_le _, by have := hm z; omega,
    h2q3nkd_dense_sub hzd le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hm z)) _)⟩, fun t => ?_⟩⟩
  have ht := t.isLt
  have hmz := hm z
  refine ⟨0, [], ?_, ?_, ⟨le_rfl, by simp, fun i hi0 hi => by simp at hi; omega⟩, List.nodup_nil,
    fun h => absurd h (by omega)⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simpa using hz (2*t.val) (by omega)
    · simpa [add_assoc] using hz (2*t.val+1) (by omega)
  · intro i hi; simp at hi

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G6: the record stage (`RecS`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The bounds on the record fields. -/
theorem nsd_vals (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    k.o.r₀ ≤ lim.space ∧ k.ng ≤ lim.space ∧ k.gdT ≤ lim.space ∧ k.rOff ≤ lim.space ∧
      k.grp ≤ lim.space ∧ k.fr₁ ≤ lim.space := by
  have hsp := E.sp
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum, hrecAt⟩ :=
    E.hrec
  have hr7 : k.o.r₀+7 ≤ k.o.fr₀ := hRo.2.2.1
  have hg := hSInG.2.1
  have hgrp := hrecAt.1.2.1
  have hn1 : k.ng ≤ k.ng*(3+2*k.o.F) := Nat.le_mul_of_pos_right _ (by omega)
  have hr := hSInR.2.1
  omega

theorem nsd_fin (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) (rc : ℕ)
    (h24 : t.ρ 24 = rc) (h3 : t.ρ 3 = k.o.r₀) (h4 : t.ρ 4 = k.ng) (h5 : t.ρ 5 = k.gdT)
    (h6 : t.ρ 6 = k.rOff) (h7 : t.ρ 7 = k.grp) (h18 : t.ρ 18 = k.fr₁)
    (hbelow : ∀ z < k.fr₁, t.μ z = mem z) (hlive : live ⊆ t.r) (hrc : k.fr₁ ≤ rc)
    (hrc7 : rc+7 ≤ k.fr₁+h2Q3NSelCells k mem)
    (hsel : H2Q3NSelAt k.o k.gd k.rl t.μ t.r k.grp k.fr₁ rc) :
    IEnds lim P d (smStmt nsdRecS) t.σ r1 200 (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  have hsp := E.sp
  obtain ⟨v1, v2, v3, v4, v5, v6⟩ := nsd_vals E
  have hv : max (max (max (max k.o.r₀ k.ng) (max k.gdT k.rOff)) k.grp) k.fr₁ ≤ lim.space :=
    max_le (max_le (max_le (max_le v1 v2) (max_le v3 v4)) v5) v6
  have hok := nsd_rec_ok (lim := lim) (P := P) (d := d) (B := B) t rc k.o.r₀ k.ng k.gdT k.rOff
    k.grp k.fr₁ h24 h3 h4 h5 h6 h7 h18 (by omega) hBsp (by have := nsd_cells_ge (k := k) mem; omega) hv
  obtain ⟨z0, zμ, z1, z2, z3, z4, z5, z6, z7, zc, zsub⟩ := nsd_rec_run t rc k.o.r₀ k.ng k.gdT k.rOff
    k.grp k.fr₁ h24 h3 h4 h5 h6 h7 h18
  refine (smIEnds h2q3nkuE0 hB nsdRecS t r1 hr1 hok).mono ?_ ?_
  · simp [smCost, Sm.cost, nsdRecS, Expr.cost]
  rintro σ' r' ⟨rfl, hr'⟩
  set tf := smRun h2q3nkuE0 nsdRecS t with htf
  have hSame : ∀ z < k.fr₁, tf.μ z = mem z := fun z hz => by
    rw [zμ z (Or.inl (by omega)), hbelow z hz]
  have hLive : live ⊆ r' := hlive.trans (zsub.trans hr')
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum, hrecAt⟩ :=
    E.hrec
  have hsel' := nsd_selAt_frame hrecAt hsel (fun y hy => hbelow y (by omega))
    (fun y hy => zμ y (Or.inl hy)) (zsub.trans hr') (by omega)
  refine ⟨rc, by simp [SlSt.σ, z0], hrc, hrc7, z1, hr' (zc 0 (by norm_num)), hSame, ?_⟩
  refine nsd_sel_of k E.hrec tf.μ r' k.fr₁ rc hSame hLive hrc ?_ ?_ hsel'
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp [z1, z2, z3, z4, z5, z6, z7]
  · intro i h0 hi
    lift i to ℕ using h0
    have := hr' (zc i (by exact_mod_cast hi))
    simpa using this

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G7: counting facts and the small blocks
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem nsd_ng_le (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    k.ng ≤ ∑ z, (k.rl z).length := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsur, -⟩ := h
  calc k.ng = (Finset.univ : Finset (Fin k.ng)).card := by simp
    _ ≤ (Finset.univ.biUnion fun z => (k.rl z).toFinset).card := by
        refine Finset.card_le_card fun s _ => ?_
        obtain ⟨z, hz⟩ := hsur s
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
        exact ⟨z, hz⟩
    _ ≤ ∑ z, ((k.rl z).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ z, (k.rl z).length := Finset.sum_le_sum fun z _ => List.toFinset_card_le _

theorem nsd_rl_le (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (z : Fin (h2QReqs x hp)) :
    (k.rl z).length ≤ k.ng := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrz, -⟩ := h
  have hnd : (k.rl z).Nodup := (hrz z).2.2.2.1.imp (fun h => ne_of_lt h)
  simpa using hnd.length_le_card


theorem nsd_z1_ok (s : SlSt) (ng : ℕ) (h4 : s.ρ 4 = ng) (h : ng+ng ≤ B) :
    smOk h2q3nkuE0 lim P d B nsdZ1 s := by
  simp only [nsdZ1, smOk, Sm.ok, Sm.step_set', slRok, slEv, h4]
  exact ⟨⟨trivial, trivial, h⟩, trivial⟩

theorem nsd_z1_run (s : SlSt) :
    (smRun h2q3nkuE0 nsdZ1 s).ρ 22 = s.ρ 4+s.ρ 4 ∧
      (∀ y, y ≠ 22 → (smRun h2q3nkuE0 nsdZ1 s).ρ y = s.ρ y) ∧ (smRun h2q3nkuE0 nsdZ1 s).μ = s.μ ∧
      (smRun h2q3nkuE0 nsdZ1 s).r = s.r := by
  simp [nsdZ1, smRun, Sm.step_set', slEv, Function.update_apply]
  intro y hy; simp [hy]

theorem nsd_z2_ok (s : SlSt) (g n : ℕ) (h19 : s.ρ 19 = g) (h22 : s.ρ 22 = n) (h : g+n ≤ B) :
    smOk h2q3nkuE0 lim P d B nsdZ2 s := by
  simp only [nsdZ2, smOk, Sm.ok, Sm.step_set', slRok, slEv, h19, h22]
  exact ⟨⟨trivial, trivial, h⟩, trivial⟩

theorem nsd_z2_run (s : SlSt) :
    (smRun h2q3nkuE0 nsdZ2 s).ρ 24 = s.ρ 19+s.ρ 22 ∧
      (∀ y, y ≠ 24 → (smRun h2q3nkuE0 nsdZ2 s).ρ y = s.ρ y) ∧ (smRun h2q3nkuE0 nsdZ2 s).μ = s.μ ∧
      (smRun h2q3nkuE0 nsdZ2 s).r = s.r := by
  simp [nsdZ2, smRun, Sm.step_set', slEv, Function.update_apply]
  intro y hy; simp [hy]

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G8: the branch `cols = 0`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The route length of request `j` (zero past the end). -/
def nsdLen (k : H2Q3NKObj C x hp) (j : ℕ) : ℕ :=
  if h : j < h2QReqs x hp then (k.rl ⟨j, h⟩).length else 0

/-- Reading the route length of a request from the record. -/
theorem nsd_len_cell (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (j : ℕ)
    (hj : j < h2QReqs x hp) : mem (k.rOff+2*j+1) = (nsdLen k j : ℤ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrz, -⟩ := h
  have := h2q3m1_seg_get (hrz ⟨j, hj⟩).1 1 (by simp)
  simp only [nsdLen, hj, dite_true]
  simpa [add_assoc] using this

theorem nsd_len_dense (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∀ j < h2QReqs x hp, ((k.rOff+2*j+1 : ℕ) : ℤ) ∈ live) ∧ k.rOff+2*h2QReqs x hp ≤ k.r₁ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hSInR, -⟩ := h
  refine ⟨fun j hj => ?_, hSInR.2.1⟩
  have hj2 : 2*j+1 < 2*h2QReqs x hp := by omega
  have := hSInR.2.2 (2*j+1) (by positivity) (by exact_mod_cast hj2)
  convert this using 2; push_cast; ring

theorem nsd_zb (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr}
    (hinit : P[A.driver+1]? = some h2q3m3Init) (hao : P[A.driver+5]? = some nsdAo)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx dsc rt wt lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo)
    (t : SlSt) (hreg : NsdReg k rt wt dsc t) (tμ : t.μ = mem) (tr : t.r = live)
    (hc0 : k.o.D.cols = 0) (r0 : Set ℤ) (hr0 : t.r ⊆ r0) :
    IEnds lim P d (nsdZB A) t.σ r0
      (10+((([v 19, v 22, Light.k 0].map Expr.cost).sum+2+(13*(k.ng+k.ng)+6))+2+
        ((([v 18, v 6, v 12, v 19].map Expr.cost).sum+2+(33*h2QReqs x hp+6))+2+(10+200))))
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  have hsp := E.sp
  have hsum := nsd_ng_le E.hrec
  unfold h2Q3NSelCells at hsp
  have hdep := E.dep
  obtain ⟨hlen, hlr⟩ := nsd_len_dense E.hrec
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum', hrecAt⟩ :=
    E.hrec
  set R := h2QReqs x hp with hR
  have hg : nsdG k = k.fr₁+2*R := rfl
  show IEnds lim P d (smStmt nsdZ1 ;; (nsdCz (A.driver+1) [v 19, v 22, Light.k 0] 23 ;;
    (nsdCz (A.driver+5) [v 18, v 6, v 12, v 19] 23 ;; (smStmt nsdZ2 ;; smStmt nsdRecS)))) _ _ _ _
  refine nsd_sm_seq hB nsdZ1 t r0 hr0 (nsd_z1_ok t k.ng hreg.r4 (by omega)) (T1 := 10)
    (by simp [smCost, Sm.cost, nsdZ1, Expr.cost]) fun r1 hr1 => ?_
  obtain ⟨a22, ane, aμ, ar⟩ := nsd_z1_run t
  set s1 := smRun h2q3nkuE0 nsdZ1 t with hs1
  have hg19 : s1.ρ 19 = k.fr₁+2*R := by rw [ane 19 (by omega), hreg.r19]; exact hg
  have hn22 : s1.ρ 22 = k.ng+k.ng := by rw [a22, hreg.r4]
  have hv1 : (([v 19, v 22, Light.k 0].map (slEv s1.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [((k.fr₁+2*R : ℕ) : ℤ), ((k.ng+k.ng : ℕ) : ℤ), ((0 : ℕ) : ℤ)] := by
    simp [slEv, hg19, hn22]
  have hini := h2q3m3Init_imeets (d := d+1) h2q3nkuE0 hB hinit (k.fr₁+2*R) (k.ng+k.ng) 0 s1.μ r1
    (by omega) hBsp (by omega) (le_trans (by exact_mod_cast (show k.ng+k.ng ≤ B by omega)) hB)
  refine nsd_cz_seq hB (A.driver+1) [v 19, v 22, Light.k 0] 23 s1 r1
    (by simp [slRok]) (by omega) (T' := 13*(k.ng+k.ng)+6) (R := _) (by rw [hv1]; exact hini)
    fun ret μ1 r2 hh => ?_
  obtain ⟨hret, hμ1, hrr1, hcells1⟩ := hh
  set s2 : SlSt := ⟨Function.update s1.ρ 23 0, μ1, r2⟩ with hs2
  have hρ2 : ∀ y, y ≠ 23 → s2.ρ y = s1.ρ y := fun y hy => by simp [hs2, Function.update_apply, hy]
  have e18 : s2.ρ 18 = k.fr₁ := by rw [hρ2 18 (by omega), ane 18 (by omega), hreg.r18]
  have e6 : s2.ρ 6 = k.rOff := by rw [hρ2 6 (by omega), ane 6 (by omega), hreg.r6]
  have e12 : s2.ρ 12 = R := by rw [hρ2 12 (by omega), ane 12 (by omega), hreg.r12]
  have e19 : s2.ρ 19 = k.fr₁+2*R := by rw [hρ2 19 (by omega), hg19]
  have hv2 : (([v 18, v 6, v 12, v 19].map (slEv s2.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.fr₁ : ℤ), (k.rOff : ℤ), (R : ℤ), ((k.fr₁+2*R : ℕ) : ℤ)] := by
    simp [slEv, e18, e6, e12, e19]
  have hs1μ : s1.μ = mem := aμ.trans tμ
  have hmem1 : ∀ y, y < k.fr₁+2*R → μ1 y = mem y := fun y hy => by
    rw [hμ1, hs1μ]
    simp only [m3initMem]; rw [if_neg (by omega)]
  have hao' := nsd_ao_imeets (d := d+1) (P := P) h2q3nkuE0 (p := A.driver+5) hB hao k.fr₁ k.rOff R
    (k.fr₁+2*R) μ1 r2 (nsdLen k) (fun j hj => by
      rw [hmem1 _ (by omega)]; exact nsd_len_cell E.hrec j hj) (by omega)
    (fun j hj => hrr1 (hr1 (by rw [ar, tr]; exact hlen j hj))) (by omega) hBsp (by omega)
    (le_trans (by exact_mod_cast (show R ≤ B by omega)) hB)
  refine nsd_cz_seq hB (A.driver+5) [v 18, v 6, v 12, v 19] 23 s2 r2 (by simp [slRok]) (by omega)
    (T' := 33*R+6) (R := _) (by rw [hv2]; exact hao') fun ret μ2 r3 hh => ?_
  obtain ⟨hret2, hμ2, hrr2, hcells2⟩ := hh
  set s3 : SlSt := ⟨Function.update s2.ρ 23 0, μ2, r3⟩ with hs3
  have hρ3 : ∀ y, y ≠ 23 → s3.ρ y = s1.ρ y := fun y hy => by
    simp [hs3, Function.update_apply, hy, hρ2 y hy]
  have f19 : s3.ρ 19 = k.fr₁+2*R := by rw [hρ3 19 (by omega), hg19]
  have f22 : s3.ρ 22 = k.ng+k.ng := by rw [hρ3 22 (by omega), hn22]
  refine nsd_sm_seq hB nsdZ2 s3 r3 le_rfl (nsd_z2_ok s3 (k.fr₁+2*R) (k.ng+k.ng) f19 f22 (by omega))
    (T1 := 10) (by simp [smCost, Sm.cost, nsdZ2, Expr.cost]) fun r4 hr4 => ?_
  obtain ⟨b24, bne, bμ, br⟩ := nsd_z2_run s3
  have g3 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 3 = k.o.r₀ := by
    rw [bne 3 (by omega), hρ3 3 (by omega), ane 3 (by omega), hreg.r3]
  have g4 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 4 = k.ng := by
    rw [bne 4 (by omega), hρ3 4 (by omega), ane 4 (by omega), hreg.r4]
  have g5 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 5 = k.gdT := by
    rw [bne 5 (by omega), hρ3 5 (by omega), ane 5 (by omega), hreg.r5]
  have g6 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 6 = k.rOff := by
    rw [bne 6 (by omega), hρ3 6 (by omega), ane 6 (by omega), hreg.r6]
  have g7 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 7 = k.grp := by
    rw [bne 7 (by omega), hρ3 7 (by omega), ane 7 (by omega), hreg.r7]
  have g18 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 18 = k.fr₁ := by
    rw [bne 18 (by omega), hρ3 18 (by omega), ane 18 (by omega), hreg.r18]
  have g24 : (smRun h2q3nkuE0 nsdZ2 s3).ρ 24 = k.fr₁+2*R+(k.ng+k.ng) := by rw [b24, f19, f22]
  have hμ3 : ∀ y, y < k.fr₁ → μ2 y = mem y := fun y hy => by
    rw [hμ2]; simp only [nsdAoMem]; rw [if_neg (by omega)]; exact hmem1 y (by omega)
  have hl3 : live ⊆ r3 := by
    intro e he
    rw [← tr, ← ar] at he
    exact hrr2 (hrr1 (hr1 he))
  refine nsd_fin hB hBsp E (smRun h2q3nkuE0 nsdZ2 s3) r4 hr4 (k.fr₁+2*R+(k.ng+k.ng)) g24 g3 g4 g5 g6
    g7 g18 (fun y hy => by rw [bμ]; exact hμ3 y hy) (by rw [br]; exact hl3) (by omega)
    (by unfold h2Q3NSelCells; omega) ?_
  rw [bμ, br]
  refine nsd_selAt_zero k μ2 r3 k.fr₁ (k.fr₁+2*R+(k.ng+k.ng)) (k.fr₁+2*R) k.ng hc0
    (fun z => nsd_rl_le E.hrec z) (fun i hi => ?_) ?_ (by omega) (fun z => ?_) ⟨Nat.zero_le _, by omega, ?_⟩
  · rw [hμ2]; simp only [nsdAoMem]; rw [if_neg (by omega), hμ1]
    simp only [m3initMem]; rw [if_pos (by omega)]; rfl
  · intro i hi0 hi
    refine hrr2 (hcells1 ?_)
    simp only [m3cells, Set.mem_setOf_eq]; push_cast at hi ⊢; constructor <;> omega
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hμ2]; simp only [nsdAoMem]
    rw [if_pos (by have := z.isLt; omega)]
    interval_cases i
    · simp
    · have e1 : (k.fr₁ + 2 * z.val + 1 - k.fr₁) % 2 = 1 := by omega
      have e2 : (k.fr₁ + 2 * z.val + 1 - k.fr₁) / 2 = z.val := by omega
      simp [nsdLen, e1, e2, z.isLt]
  · intro i hi0 hi
    refine hcells2 ?_
    have hi' : i < 2*(R:ℤ) := by exact_mod_cast hi
    simp only [m3cells, Set.mem_setOf_eq]; push_cast
    constructor <;> omega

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G9: the straight-line blocks of the loop body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-! ### `LP`: the representative of the request -/

theorem nsd_lp_ok (s : SlSt) (scr j f : ℕ) (h21 : s.ρ 21 = scr) (h28 : s.ρ 28 = j)
    (hB : scr+j ≤ B) (m : KRLd s.μ s.r lim.space (scr+j) f) :
    smOk h2q3nkuE0 lim P d B nsdLP s := by
  obtain ⟨a1, l1, p1⟩ := m
  simp only [nsdLP, smOk, Sm.ok, Sm.step_ld', slRok, slEv, h21, h28, a1, Function.update_apply]
  and_intros <;> first | trivial | omega | assumption
  all_goals simp [a1]

theorem nsd_lp_run (s : SlSt) (scr j f : ℕ) (h21 : s.ρ 21 = scr) (h28 : s.ρ 28 = j)
    (a1 : s.μ (scr+j) = f) :
    (smRun h2q3nkuE0 nsdLP s).ρ 29 = f ∧ (∀ y, y ≠ 29 → (smRun h2q3nkuE0 nsdLP s).ρ y = s.ρ y) ∧
      (smRun h2q3nkuE0 nsdLP s).μ = s.μ ∧ (smRun h2q3nkuE0 nsdLP s).r = s.r := by
  simp [nsdLP, smRun, Sm.step_ld', slEv, h21, h28, a1, Function.update_apply]
  intro y hy; simp [hy]

/-! ### `NewA` -/

theorem nsd_na_ok (s : SlSt) (rOff j a len K : ℕ) (h6 : s.ρ 6 = rOff) (h28 : s.ρ 28 = j)
    (h24 : s.ρ 24 = a) (h25 : s.ρ 25 = K) (hB : rOff+j*2+1 ≤ B) (hj : j*2 ≤ B) (h2 : 2 ≤ B)
    (hs : a+(len+len) ≤ B) (hs2 : a+(len+len)+K ≤ B)
    (m : KRLd s.μ s.r lim.space (rOff+j*2+1) len) :
    smOk h2q3nkuE0 lim P d B nsdNewA s := by
  obtain ⟨a1, l1, p1⟩ := m
  simp only [nsdNewA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h6, h28, h24, h25, a1,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> first | trivial | omega | assumption
  all_goals simp [a1]

theorem nsd_na_run (s : SlSt) (rOff j a len K : ℕ) (h6 : s.ρ 6 = rOff) (h28 : s.ρ 28 = j)
    (h24 : s.ρ 24 = a) (h25 : s.ρ 25 = K) (a1 : s.μ (rOff+j*2+1) = len) :
    let t := smRun h2q3nkuE0 nsdNewA s
    t.ρ 31 = a ∧ t.ρ 30 = len ∧ t.ρ 32 = a+(len+len) ∧ t.ρ 33 = a+(len+len)+K ∧
      (∀ y, y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → t.ρ y = s.ρ y) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [nsdNewA, smRun, Sm.step_ld', Sm.step_set', slEv, h6, h28, h24, h25, a1,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro y h30 h31 h32 h33; simp [h30, h31, h32, h33]

/-! ### `NewB`: the table entry of the new run -/

theorem nsd_nb_ok (s : SlSt) (pt j a : ℕ) (h27 : s.ρ 27 = pt) (h28 : s.ρ 28 = j) (h31 : s.ρ 31 = a)
    (hB : pt+j ≤ B) (hsp : pt+j < lim.space) : smOk h2q3nkuE0 lim P d B nsdNewB s := by
  simp only [nsdNewB, smOk, Sm.ok, Sm.step_st_nku, slRok, slEv, h27, h28, h31]
  and_intros <;> first | trivial | omega | assumption

theorem nsd_nb_run (s : SlSt) (pt j a : ℕ) (h27 : s.ρ 27 = pt) (h28 : s.ρ 28 = j) (h31 : s.ρ 31 = a) :
    (smRun h2q3nkuE0 nsdNewB s).ρ = s.ρ ∧
      (smRun h2q3nkuE0 nsdNewB s).μ = Function.update s.μ (pt+j) a ∧
      (smRun h2q3nkuE0 nsdNewB s).r = insert ((pt+j : ℕ) : ℤ) s.r := by
  simp [nsdNewB, smRun, Sm.step_st_nku, slEv, h27, h28, h31]

/-! ### `Post`: the entry of the request -/

theorem nsd_post_ok (s : SlSt) (pt rp rOff aOff j ap len : ℕ) (h27 : s.ρ 27 = pt) (h29 : s.ρ 29 = rp)
    (h6 : s.ρ 6 = rOff) (h18 : s.ρ 18 = aOff) (h28 : s.ρ 28 = j) (hB1 : pt+rp ≤ B)
    (hB2 : rOff+j*2+1 ≤ B) (hj : j*2 ≤ B) (h2 : 2 ≤ B) (hB3 : aOff+j*2+1 ≤ B)
    (hs1 : aOff+j*2 < lim.space) (hs2 : aOff+j*2+1 < lim.space)
    (m1 : KRLd s.μ s.r lim.space (pt+rp) ap) (m2 : KRLd s.μ s.r lim.space (rOff+j*2+1) len) :
    smOk h2q3nkuE0 lim P d B nsdPost s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  simp only [nsdPost, smOk, Sm.ok, Sm.step_ld', Sm.step_set', Sm.step_st_nku, slRok, slEv, h27, h29,
    h6, h18, h28, a1, a2, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> first | trivial | omega | assumption
  all_goals simp [a1, a2, Function.update_apply]
  all_goals first | assumption | skip
  all_goals omega

theorem nsd_post_run (s : SlSt) (pt rp rOff aOff j ap len : ℕ) (h27 : s.ρ 27 = pt) (h29 : s.ρ 29 = rp)
    (h6 : s.ρ 6 = rOff) (h18 : s.ρ 18 = aOff) (h28 : s.ρ 28 = j)
    (a1 : s.μ (pt+rp) = ap) (a2 : s.μ (rOff+j*2+1) = len) :
    let t := smRun h2q3nkuE0 nsdPost s
    (∀ y, y ≠ 30 → y ≠ 34 → t.ρ y = s.ρ y) ∧
      t.μ = Function.update (Function.update s.μ (aOff+j*2) ap) (aOff+j*2+1) len ∧
      t.r = insert ((aOff+j*2+1 : ℕ) : ℤ) (insert ((aOff+j*2 : ℕ) : ℤ) s.r) := by
  simp only [nsdPost, smRun, Sm.step_ld', Sm.step_st_nku, slEv, h27, h29, h6, h18, h28, a1, a2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  refine ⟨fun y h30 h34 => by simp [h30, h34], ?_, ?_⟩ <;> simp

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G10: the layout block `PB1`, the base invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nsd_pb1_ok (s : SlSt) (g T F R : ℕ) (h19 : s.ρ 19 = g) (h12 : s.ρ 12 = R)
    (m1 : KRLd s.μ s.r lim.space g T) (m2 : KRLd s.μ s.r lim.space (g+1) F)
    (hB : lim.space ≤ B) (hB3 : 3 ≤ B) (hend : g+10+T*F+3*R+3*R ≤ B) :
    smOk h2q3nkuE0 lim P d B nsdPB1 s := by
  obtain ⟨a1, l1, p1⟩ := m1
  obtain ⟨a2, l2, p2⟩ := m2
  have hR : R*3 ≤ B := by omega
  have hTF : T*F ≤ B := by omega
  simp only [nsdPB1, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h19, h12, a1, a2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, Int.toNat_natCast]
  and_intros <;> first | trivial | omega | assumption
  all_goals simp [a1, a2]

theorem nsd_pb1_run (s : SlSt) (g T F R : ℕ) (h19 : s.ρ 19 = g) (h12 : s.ρ 12 = R)
    (a1 : s.μ g = T) (a2 : s.μ (g+1) = F) :
    let t := smRun h2q3nkuE0 nsdPB1 s
    t.ρ 22 = T ∧ t.ρ 23 = F ∧ t.ρ 20 = g+10+T*F ∧ t.ρ 21 = g+10+T*F+R*3 ∧
      t.ρ 24 = g+10+T*F+R*3+R*3 ∧
      (∀ y, y ≠ 20 → y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → t.ρ y = s.ρ y) ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [nsdPB1, smRun, Sm.step_ld', Sm.step_set', slEv, h19, h12, a1, a2,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro y h20 h21 h22 h23 h24; simp [h20, h21, h22, h23, h24]

end

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} (k : H2Q3NKObj C x hp)
  (mem : ℕ → ℤ) (live : Set ℤ)

/-- The state invariant of the `cols > 0` branch: registers, frame, globals. -/
structure NsdBase (rt wt dsc : ℕ) (t : SlSt) : Prop where
  reg : NsdReg k rt wt dsc t
  r20 : t.ρ 20 = nsdTop k
  r21 : t.ρ 21 = nsdScr k
  r24 : t.ρ 24 = nsdA0 k
  below : ∀ y < k.fr₁, t.μ y = mem y
  sub : live ⊆ t.r
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t.μ t.r (nsdG k) (nsdTop k)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G11: stage A (`sglob` and the layout block)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ}

/-- The keys record at a later memory. -/
theorem nsd_env_at (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {μ : ℕ → ℤ}
    {r : Set ℤ} (hbelow : ∀ y < k.fr₁, μ y = mem y) (hsub : live ⊆ r) :
    H2Q3NKEnv C Q Nb M ε ps lim k μ r :=
  ⟨hn, source, plan, b, hb, nsr_krec_frame k E.hrec hbelow hsub⟩

/-- The global parts of the space. -/
theorem nsd_space_top (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    nsdTop k+3*h2QReqs x hp+3*h2QReqs x hp ≤ lim.space := by
  have hsp := E.sp
  unfold h2Q3NSelCells at hsp
  unfold nsdTop nsdG
  omega

theorem nsd_st_a (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr} {c1 : ℕ}
    (hSg : H2Q3NSglobSpec C Q Nb M ε ps c1 A P)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rt wt dsc : ℕ} (t : SlSt) (hreg : NsdReg k rt wt dsc t) (hbelow : ∀ y < k.fr₁, t.μ y = mem y)
    (hsub : live ⊆ t.r) (r0 : Set ℤ) (hr0 : t.r ⊆ r0) {REST : Stmt} {T5 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ t' : SlSt, NsdBase k mem live rt wt dsc t' → ∀ r', t'.r ⊆ r' →
      IEnds lim P d REST t'.σ r' T5 Qf) :
    IEnds lim P d (nsdCz A.sglob [v 1, v 19] 23 ;; (smStmt nsdPB1 ;; REST)) t.σ r0
      (((([v 1, v 19].map Expr.cost).sum+2+(c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)))+2)+(30+T5)) Qf := by
  have hspT := nsd_space_top E
  have hsp := E.sp
  have hdep := E.dep
  unfold nsdTop nsdG at hspT
  have hv : (([v 1, v 19].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.r₁ : ℤ), ((nsdG k : ℕ) : ℤ)] := by simp [slEv, hreg.r1, hreg.r19]
  have hr0' : live ⊆ r0 := hsub.trans hr0
  have hsg := hSg lim (d+1) k t.μ r0 (nsdG k) (nsd_env_at E hbelow hr0') E.std (by omega)
    (by unfold nsdG; omega) (by unfold nsdG; omega)
  refine nsd_cz_seq hB A.sglob [v 1, v 19] 23 t r0 (by simp [slRok]) (by omega)
    (T' := c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)) (R := _) (by rw [hv]; exact hsg)
    fun ret μ1 r2 hh => ?_
  obtain ⟨hso, hsub2, hglob⟩ := hh
  set s2 : SlSt := ⟨Function.update t.ρ 23 0, μ1, r2⟩ with hs2
  have hρ2 : ∀ y, y ≠ 23 → s2.ρ y = t.ρ y := fun y hy => by simp [hs2, Function.update_apply, hy]
  have hg := hglob
  obtain ⟨L', nmax', unitTab, nTab, cat, polTab, hSeg, hgIn, hfam, -⟩ := hg
  have sl : ∀ i < 10, ((nsdG k+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    have := hgIn.2.2 i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have a1 : μ1 (nsdG k) = k.o.T := by simpa using h2q3m1_seg_get hSeg 0 (by simp)
  have a2 : μ1 (nsdG k+1) = k.o.F := by simpa using h2q3m1_seg_get hSeg 1 (by simp)
  have hok := nsd_pb1_ok (lim := lim) (P := P) (d := d) (B := B) s2 (nsdG k) k.o.T k.o.F
    (h2QReqs x hp) (by rw [hρ2 19 (by omega), hreg.r19]) (by rw [hρ2 12 (by omega), hreg.r12])
    ⟨a1, sl 0 (by norm_num), by unfold nsdG; omega⟩ ⟨a2, sl 1 (by norm_num), by unfold nsdG; omega⟩
    hBsp (by omega) (by unfold nsdG; omega)
  obtain ⟨q22, q23, q20, q21, q24, qo, qm, qr⟩ := nsd_pb1_run s2 (nsdG k) k.o.T k.o.F
    (h2QReqs x hp) (by rw [hρ2 19 (by omega), hreg.r19]) (by rw [hρ2 12 (by omega), hreg.r12]) a1 a2
  refine nsd_sm_seq hB nsdPB1 s2 r2 le_rfl hok (T1 := 30)
    (by simp [smCost, Sm.cost, nsdPB1, Expr.cost]) fun r3 hr3 => hrest _ ?_ r3 hr3
  have hq : ∀ y, (y < 20 ∨ 25 ≤ y) → (smRun h2q3nkuE0 nsdPB1 s2).ρ y = t.ρ y := fun y hy => by
    rw [qo y (by omega) (by omega) (by omega) (by omega) (by omega), hρ2 y (by omega)]
  refine ⟨⟨hq 1 (by omega) |>.trans hreg.r1, hq 2 (by omega) |>.trans hreg.r2,
    hq 3 (by omega) |>.trans hreg.r3, hq 4 (by omega) |>.trans hreg.r4,
    hq 5 (by omega) |>.trans hreg.r5, hq 6 (by omega) |>.trans hreg.r6,
    hq 7 (by omega) |>.trans hreg.r7, hq 11 (by omega) |>.trans hreg.r11,
    hq 12 (by omega) |>.trans hreg.r12, hq 15 (by omega) |>.trans hreg.r15,
    hq 16 (by omega) |>.trans hreg.r16, hq 17 (by omega) |>.trans hreg.r17,
    hq 18 (by omega) |>.trans hreg.r18, hq 19 (by omega) |>.trans hreg.r19⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [q20]; unfold nsdTop; omega
  · rw [q21]; unfold nsdScr nsdTop; omega
  · rw [q24]; unfold nsdA0 nsdScr nsdTop; omega
  · intro y hy
    rw [qm]
    show μ1 y = mem y
    rw [hso y (Or.inl (by unfold nsdG; omega))]
    exact hbelow y hy
  · rw [qr]; exact hsub.trans (hr0.trans hsub2)
  · rw [qm, qr]; exact hglob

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G12: stage B (the triples and their sort)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

theorem nsd_rows_flat_len (wid tag : ℕ → ℕ) (R : ℕ) :
    (nsdRows wid tag R).flatten.length = 3*R := by
  have h : ∀ L : List ℕ, (L.map fun z => [(wid z : ℤ), (tag z : ℤ), (z : ℤ)]).flatten.length =
      3*L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]; simp; ring
  simpa [nsdRows] using h (List.range R)

theorem nsd_tri_seg (μ : ℕ → ℤ) (tri R : ℕ) (wid tag : ℕ → ℕ) :
    Seg (nsdTriMem μ tri wid tag R) tri (nsdRows wid tag R).flatten := by
  intro i hi
  have hlen := nsd_rows_flat_len wid tag R
  rw [hlen] at hi
  have hg := nsd_flat_get (nsdRows wid tag R) (fun x hx => by
    obtain ⟨z, -, rfl⟩ := nsd_rows_mem wid tag R x hx; rfl) (i/3) (i%3) (Nat.mod_lt _ (by norm_num))
    (by rw [nsd_rows_len]; omega)
  have hi3 : 3*(i/3)+i%3 = i := Nat.div_add_mod i 3
  rw [hi3] at hg
  rw [List.getElem_eq_getD (0 : ℤ), hg]
  simp only [nsdTriMem, nsdTrVal]
  rw [if_pos ⟨by omega, by omega⟩]
  have hz : i/3 < R := by omega
  have hrow : (nsdRows wid tag R).getD (i/3) [] = [(wid (i/3) : ℤ), (tag (i/3) : ℤ), ((i/3 : ℕ) : ℤ)] := by
    simp [nsdRows, hz]
  rw [hrow]
  have : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  rcases this with h | h | h <;> simp [h, show tri+i-tri = i by omega]

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

/-- The base invariant is stable under changes of non-layout registers and of memory above the
globals. -/
theorem nsd_base_step {t s : SlSt} (h : NsdBase k mem live rt wt dsc t)
    (hρ : ∀ y, y < 25 → s.ρ y = t.ρ y) (hμ : ∀ y < nsdTop k, s.μ y = t.μ y)
    (hr : t.r ⊆ s.r) : NsdBase k mem live rt wt dsc s := by
  have htop : k.fr₁ ≤ nsdTop k := by unfold nsdTop nsdG; omega
  refine ⟨⟨(hρ 1 (by omega)).trans h.reg.r1, (hρ 2 (by omega)).trans h.reg.r2,
    (hρ 3 (by omega)).trans h.reg.r3, (hρ 4 (by omega)).trans h.reg.r4,
    (hρ 5 (by omega)).trans h.reg.r5, (hρ 6 (by omega)).trans h.reg.r6,
    (hρ 7 (by omega)).trans h.reg.r7, (hρ 11 (by omega)).trans h.reg.r11,
    (hρ 12 (by omega)).trans h.reg.r12, (hρ 15 (by omega)).trans h.reg.r15,
    (hρ 16 (by omega)).trans h.reg.r16, (hρ 17 (by omega)).trans h.reg.r17,
    (hρ 18 (by omega)).trans h.reg.r18, (hρ 19 (by omega)).trans h.reg.r19⟩,
    (hρ 20 (by omega)).trans h.r20, (hρ 21 (by omega)).trans h.r21,
    (hρ 24 (by omega)).trans h.r24, fun y hy => (hμ y (by omega)).trans (h.below y hy),
    h.sub.trans hr, h2q3s7c_globAt_frame C h.glob (fun z hz => hμ z hz) hr le_rfl⟩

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G13: stage B (`tri` and `sort`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

theorem nsd_fr0_le (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    k.o.fr₀+6 ≤ k.fr₁ := by
  obtain ⟨hRo, hfr0, -, -, hr35, -⟩ := E.hrec
  omega

theorem nsd_st_b (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr} {c0 : ℕ}
    (htri : P[A.driver+2]? = some nsdTri) (hsort : H2Q3NSortSpec c0 A.sort P)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo)
    (t : SlSt) (hbase : NsdBase k mem live rt wt dsc t) (r0 : Set ℤ) (hr0 : t.r ⊆ r0)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ t' : SlSt, NsdBase k mem live rt wt dsc t' →
      Seg t'.μ (nsdTop k) (nsdSrt (nsdNat mem wt) (nsdNat mem rt) (h2QReqs x hp)).flatten →
      oracleLightDenseSpan t'.r (nsdTop k) (h2QReqs x hp*3) → ∀ r', t'.r ⊆ r' →
      IEnds lim P d REST t'.σ r' T5 Qf) :
    IEnds lim P d (nsdCz (A.driver+2) [v 20, v 17, v 16, v 12] 25 ;;
      (nsdCz A.sort [v 12, Light.k 3, v 20, v 21] 25 ;; REST)) t.σ r0
      ((([v 20, v 17, v 16, v 12].map Expr.cost).sum+2+(43*h2QReqs x hp+6)+2)+
        ((([v 12, Light.k 3, v 20, v 21].map Expr.cost).sum+2+
          c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+2)+T5)) Qf := by
  have hspT := nsd_space_top E
  have hdep := E.dep
  have hfr := nsd_fr0_le E
  set R := h2QReqs x hp with hR
  obtain ⟨-, -, -, -, -, hrt, hwt⟩ := hr.below
  have hg : nsdG k = k.fr₁+2*R := rfl
  have htop : nsdTop k = nsdG k+(10+k.o.T*k.o.F) := rfl
  have hsc : nsdScr k = nsdTop k+3*R := rfl
  have hhi : (∀ j < R, ((wt+j : ℕ) : ℤ) ∈ r0) ∧ (∀ j < R, ((rt+j : ℕ) : ℤ) ∈ r0) := by
    refine ⟨fun j hj => hr0 (hbase.sub (?_)), fun j hj => hr0 (hbase.sub ?_)⟩
    · exact (hr.wid ⟨j, hj⟩ ⟨j, hj⟩).2.1
    · exact (hr.req ⟨j, hj⟩).2.1
  have hv : (([v 20, v 17, v 16, v 12].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(nsdTop k : ℤ), (wt : ℤ), (rt : ℤ), (R : ℤ)] := by
    simp only [List.map_cons, List.map_nil, slEv, hbase.r20, hbase.reg.r17, hbase.reg.r16,
      hbase.reg.r12]
    rfl
  have hit := nsd_tri_imeets (d := d+1) (P := P) h2q3nkuE0 (p := A.driver+2) hB htri (nsdTop k) wt rt R
    t.μ r0 (nsdNat mem wt) (nsdNat mem rt) (fun j hj => by
      rw [hbase.below _ (by have := (hr.wid ⟨j, hj⟩ ⟨j, hj⟩).2.2.1; omega)]
      exact nsd_wid_eq hr ⟨j, hj⟩) (fun j hj => by
      rw [hbase.below _ (by have := (hr.req ⟨j, hj⟩).2.2; omega)]
      exact (nsd_tag_eq' hr ⟨j, hj⟩).1) (by omega) (by omega) hhi.1 hhi.2 (by omega) hBsp
    (le_trans (by exact_mod_cast (show R ≤ B by omega)) hB)
  refine nsd_cz_seq hB (A.driver+2) [v 20, v 17, v 16, v 12] 25 t r0 (by simp [slRok]) (by omega)
    (T' := 43*R+6) (R := _) (by rw [hv]; exact hit) fun ret μ1 r2 hh => ?_
  obtain ⟨hret, hμ1, hrr1, hcells1⟩ := hh
  set s2 : SlSt := ⟨Function.update t.ρ 25 0, μ1, r2⟩ with hs2
  have hb2 : NsdBase k mem live rt wt dsc s2 := by
    refine nsd_base_step hbase (fun y hy => by simp [hs2, Function.update_apply]; omega) (fun y hy => ?_)
      (hr0.trans hrr1)
    show μ1 y = t.μ y
    rw [hμ1]; simp only [nsdTriMem]; rw [if_neg (by omega)]
  have hρ2 : ∀ y, y < 25 → s2.ρ y = t.ρ y := fun y hy => by simp [hs2, Function.update_apply]; omega
  have hv2 : (([v 12, Light.k 3, v 20, v 21].map (slEv s2.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(R : ℤ), ((3:ℕ) : ℤ), (nsdTop k : ℤ), (nsdScr k : ℤ)] := by
    simp only [List.map_cons, List.map_nil, slEv, hρ2 12 (by omega), hρ2 20 (by omega),
      hρ2 21 (by omega), hbase.r20, hbase.r21, hbase.reg.r12]
    rfl
  have hdense1 : oracleLightDenseSpan r2 (nsdTop k) (R*3) := by
    intro i hi0 hi
    refine hcells1 ?_
    simp only [m3cells, Set.mem_setOf_eq]
    have : i < ((R*3 : ℕ) : ℤ) := hi
    push_cast at this ⊢
    constructor <;> omega
  have hsrt := hsort lim (d+1) R 3 (nsdTop k) (nsdScr k) (nsdRows (nsdNat mem wt) (nsdNat mem rt) R)
    μ1 r2 E.std (by omega) (by norm_num) (nsd_rows_len _ _ _)
    (fun row hrow => by obtain ⟨z, -, rfl⟩ := nsd_rows_mem _ _ _ row hrow; rfl)
    (by rw [hμ1]; exact nsd_tri_seg t.μ (nsdTop k) R _ _) hdense1 (by omega) (by omega)
    (le_trans (by exact_mod_cast (show R*3 ≤ B by omega)) hB)
  have hB3 : 3 ≤ B := by omega
  refine nsd_cz_seq hB A.sort [v 12, Light.k 3, v 20, v 21] 25 s2 r2 (by simp [slRok]; omega)
    (by omega) (T' := c0*((R+1)*(Nat.log 2 R+1)*(3+1))) (R := _) (by rw [hv2]; exact hsrt)
    fun ret μ3 r3 hh => ?_
  obtain ⟨hso, hrr3, hden3, hseg3⟩ := hh
  set s3 : SlSt := ⟨Function.update s2.ρ 25 0, μ3, r3⟩ with hs3
  have hb3 : NsdBase k mem live rt wt dsc s3 := by
    refine nsd_base_step hb2 (fun y hy => by simp [hs3, Function.update_apply]; omega)
      (fun y hy => ?_) hrr3
    show μ3 y = s2.μ y
    exact hso y ⟨Or.inl (by omega), Or.inl (by omega)⟩
  exact hrest s3 hb3 hseg3 hden3 r3 le_rfl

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G14: the key counts and the `ksum` call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

/-- The key count cell of a record, and its position. -/
theorem nsd_keys_cell (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    mem (k.grp+5*s.val+2) = (k.keysOf mem s : ℤ) ∧ k.grp+5*s.val+2 < k.r₁ ∧
      ((k.grp+5*s.val+2 : ℕ) : ℤ) ∈ live := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hrec⟩ := h
  obtain ⟨hin, hs⟩ := hrec
  obtain ⟨t0, τ, c, p, ω, keys, dp, kp0, kl, hd, h1, -⟩ := hs s
  have hA2 : mem (k.grp+5*s.val+2) = (keys : ℤ) := by
    simpa [add_assoc] using H2q3s5E.seg_get h1 (i := 2) (w := (keys : ℤ)) rfl
  have hl := hin.2.1
  have hs5 : (s.val+1)*5 ≤ k.ng*5 := Nat.mul_le_mul_right _ s.isLt
  rw [Nat.succ_mul] at hs5
  refine ⟨?_, by omega, ?_⟩
  · simp only [H2Q3NKObj.keysOf, hA2, Int.toNat_natCast]
  · have := hin.2.2 (5*s.val+2) (by positivity) (by push_cast; omega)
    convert this using 2; push_cast; ring

/-- The key counts as a function on `ℕ`. -/
def nsdKf (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (s : ℕ) : ℕ :=
  if h : s < k.ng then k.keysOf mem ⟨s, h⟩ else 0

theorem nsd_Kf_sum (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) :
    ∑ s ∈ Finset.range k.ng, nsdKf k mem s = nsdK k mem := by
  unfold nsdK
  rw [← Fin.sum_univ_eq_sum_range (nsdKf k mem) k.ng]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [nsdKf, s.isLt]

theorem nsd_K_le (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) :
    nsdK k mem ≤ lim.space := by
  have hsp := E.sp
  unfold h2Q3NSelCells at hsp
  unfold nsdK
  omega

theorem nsd_st_ks (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr}
    (hks : P[A.driver+3]? = some nsdKs)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (hbase : NsdBase k mem live rt wt dsc t) (r0 : Set ℤ) (hr0 : t.r ⊆ r0)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (t' : SlSt) (r' : Set ℤ), t'.μ = t.μ → t'.ρ 25 = nsdK k mem →
      (∀ y, y ≠ 25 → t'.ρ y = t.ρ y) → t'.r = r' → t.r ⊆ r' → r0 ⊆ r' →
      IEnds lim P d REST t'.σ r' T5 Qf) :
    IEnds lim P d (.call (A.driver+3) [v 7, v 4] 25 ;; REST) t.σ r0
      ((([v 7, v 4].map Expr.cost).sum+2+(21*k.ng+8))+T5) Qf := by
  have hsp := E.sp
  have hdep := E.dep
  have hsum := nsd_K_le E
  have hKs := nsd_Kf_sum k mem
  have hv : (([v 7, v 4].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.grp : ℤ), (k.ng : ℤ)] := by
    simp [slEv, hbase.reg.r7, hbase.reg.r4]
  obtain ⟨hRo, hfr0, hSeg3, hD3, hr35, hSInG, hgdS, hgdL, hgdO, hSInR, hrz, hsur, hsum', hrecAt⟩ :=
    E.hrec
  have hgrp5 : k.grp+5*k.ng ≤ k.r₁ := hrecAt.1.2.1
  have hng1 : k.ng ≤ k.r₁ := by omega
  have hit := nsd_ks_imeets (d := d+1) (P := P) h2q3nkuE0 (p := A.driver+3) hB hks k.grp k.ng t.μ r0 (nsdKf k mem)
    (fun s hs => by
      have := nsd_keys_cell E.hrec ⟨s, hs⟩
      rw [hbase.below (k.grp+5*s+2) (by have := (nsd_keys_cell E.hrec ⟨s, hs⟩).2.1; omega)]
      simp only [nsdKf, hs, dite_true]; exact this.1)
    (fun s hs => hr0 (hbase.sub (nsd_keys_cell E.hrec ⟨s, hs⟩).2.2))
    (by omega) hBsp
    (by rw [hKs]; omega) (le_trans (by exact_mod_cast (show k.ng ≤ B by omega)) hB)
  have hnn : ∀ (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ),
      (ret = ((∑ s ∈ Finset.range k.ng, nsdKf k mem s : ℕ) : ℤ) ∧ μ' = t.μ ∧ r0 ⊆ r') → 0 ≤ ret :=
    fun ret μ' r' h => by rw [h.1]; exact Int.natCast_nonneg _
  refine nsd_call_seq hB (A.driver+3) [v 7, v 4] 25 t r0 (by simp [slRok]) (by omega)
    (T' := 21*k.ng+8) (R := _) (by rw [hv]; exact hit) hnn fun ret μ1 r2 hh => ?_
  obtain ⟨hret, hμ1, hrr1⟩ := hh
  refine hrest ⟨Function.update t.ρ 25 ret.toNat, μ1, r2⟩ r2 hμ1 ?_ (fun y hy => by simp [Function.update_apply, hy]) rfl
    (hr0.trans hrr1) hrr1
  simp [hret, hKs]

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G15: stage C (`rpfill`, the loop invariant start)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nsd_pb2_ok (s : SlSt) (scr R : ℕ) (h21 : s.ρ 21 = scr) (h12 : s.ρ 12 = R)
    (h : scr+R ≤ B) : smOk h2q3nkuE0 lim P d B nsdPB2 s := by
  simp only [nsdPB2, smOk, Sm.ok, Sm.step_set', slRok, slEv, h21, h12]
  exact ⟨⟨trivial, trivial, h⟩, trivial⟩

theorem nsd_pb2_run (s : SlSt) :
    (smRun h2q3nkuE0 nsdPB2 s).ρ 27 = s.ρ 21+s.ρ 12 ∧
      (∀ y, y ≠ 27 → (smRun h2q3nkuE0 nsdPB2 s).ρ y = s.ρ y) ∧ (smRun h2q3nkuE0 nsdPB2 s).μ = s.μ ∧
      (smRun h2q3nkuE0 nsdPB2 s).r = s.r := by
  simp [nsdPB2, smRun, Sm.step_set', slEv, Function.update_apply]
  intro y hy; simp [hy]

end

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

/-- The state at the start of the loop over the requests. -/
structure NsdLS (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (rt wt dsc : ℕ) (t : SlSt) :
    Prop where
  base : NsdBase k mem live rt wt dsc t
  r25 : t.ρ 25 = nsdK k mem
  r27 : t.ρ 27 = nsdPt k
  rp : ∀ z < h2QReqs x hp, t.μ (nsdScr k+z) =
      (nsdFirst (nsdNat mem wt) (nsdNat mem rt) z : ℤ) ∧ ((nsdScr k+z : ℕ) : ℤ) ∈ t.r

theorem nsd_st_rp (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr}
    (hrp : P[A.driver+4]? = some nsdRp)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (hbase : NsdBase k mem live rt wt dsc t) (h25 : t.ρ 25 = nsdK k mem)
    (hseg : Seg t.μ (nsdTop k) (nsdSrt (nsdNat mem wt) (nsdNat mem rt) (h2QReqs x hp)).flatten)
    (hden : oracleLightDenseSpan t.r (nsdTop k) (h2QReqs x hp*3)) (r0 : Set ℤ) (hr0 : t.r ⊆ r0)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ t' : SlSt, NsdLS k mem live rt wt dsc t' → ∀ r', t'.r ⊆ r' →
      IEnds lim P d REST t'.σ r' T5 Qf) :
    IEnds lim P d (nsdCz (A.driver+4) [v 20, v 12, v 21] 26 ;; (smStmt nsdPB2 ;; REST)) t.σ r0
      ((([v 20, v 12, v 21].map Expr.cost).sum+2+(80*h2QReqs x hp+6)+2)+(10+T5)) Qf := by
  have hspT := nsd_space_top E
  have hdep := E.dep
  set R := h2QReqs x hp with hR
  have hsc : nsdScr k = nsdTop k+3*R := rfl
  have hv : (([v 20, v 12, v 21].map (slEv t.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(nsdTop k : ℤ), (R : ℤ), (nsdScr k : ℤ)] := by
    simp only [List.map_cons, List.map_nil, slEv, hbase.r20, hbase.reg.r12, hbase.r21]
    rfl
  obtain ⟨hw, ht, hz⟩ := nsd_srt_seg (nsdNat mem wt) (nsdNat mem rt) R t.μ (nsdTop k) hseg
  have hB3 : 3 ≤ B := by unfold nsdTop nsdG at hspT; omega
  have hit := nsd_rp_imeets (d := d+1) (P := P) h2q3nkuE0 (p := A.driver+4) hB hrp (nsdTop k) R
    (nsdScr k) t.μ r0 _ _ _ hw ht hz (fun i hi => by omega)
    (fun i hi => hr0 (by
      have := hden i (by positivity) (by exact_mod_cast (show i < R*3 by omega))
      convert this using 2; push_cast; ring))
    (by omega) (fun i hi => by have := nsd_tz_lt (nsdNat mem wt) (nsdNat mem rt) R i hi; omega) hBsp hB3
    (le_trans (by exact_mod_cast (show R ≤ B by omega)) hB)
  refine nsd_cz_seq hB (A.driver+4) [v 20, v 12, v 21] 26 t r0 (by simp [slRok]) (by omega)
    (T' := 80*R+6) (R := _) (by rw [hv]; exact hit) fun ret μ1 r2 hh => ?_
  obtain ⟨hret, hμ1, hrr1, hcells1⟩ := hh
  set s2 : SlSt := ⟨Function.update t.ρ 26 0, μ1, r2⟩ with hs2
  have hρ2 : ∀ y, y ≠ 26 → s2.ρ y = t.ρ y := fun y hy => by simp [hs2, Function.update_apply, hy]
  have hb2 : NsdBase k mem live rt wt dsc s2 := by
    refine nsd_base_step hbase (fun y hy => hρ2 y (by omega)) (fun y hy => ?_) (hr0.trans hrr1)
    show μ1 y = t.μ y
    rw [hμ1]
    exact nsd_rp_out (nsdNat mem wt) (nsdNat mem rt) R t.μ (nsdScr k) y (Or.inl (by omega))
  have hok := nsd_pb2_ok (lim := lim) (P := P) (d := d) (B := B) s2 (nsdScr k) R
    (by rw [hρ2 21 (by omega), hbase.r21]) (by rw [hρ2 12 (by omega), hbase.reg.r12])
    (by omega)
  obtain ⟨q27, qo, qm, qr⟩ := nsd_pb2_run s2
  refine nsd_sm_seq hB nsdPB2 s2 r2 le_rfl hok (T1 := 10)
    (by simp [smCost, Sm.cost, nsdPB2, Expr.cost]) fun r3 hr3 => hrest _ ⟨?_, ?_, ?_, ?_⟩ r3 hr3
  · refine nsd_base_step hb2 (fun y hy => qo y (by omega)) (fun y hy => by rw [qm]) (by rw [qr])
  · rw [qo 25 (by omega), hρ2 25 (by omega), h25]
  · rw [q27, hρ2 21 (by omega), hρ2 12 (by omega), hbase.r21, hbase.reg.r12]; rfl
  · intro z hz
    rw [qm, qr]
    refine ⟨?_, ?_⟩
    · show μ1 (nsdScr k+z) = _
      rw [hμ1]
      exact nsd_rp_table (nsdNat mem wt) (nsdNat mem rt) R t.μ (nsdScr k) z hz
    · obtain ⟨j, hj, hjz⟩ := nsd_tz_surj (nsdNat mem wt) (nsdNat mem rt) R z hz
      have := hcells1 j hj
      rw [hjz] at this
      exact this

theorem nsd_st_c (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr}
    (hks : P[A.driver+3]? = some nsdKs) (hrp : P[A.driver+4]? = some nsdRp)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (t : SlSt) (hbase : NsdBase k mem live rt wt dsc t)
    (hseg : Seg t.μ (nsdTop k) (nsdSrt (nsdNat mem wt) (nsdNat mem rt) (h2QReqs x hp)).flatten)
    (hden : oracleLightDenseSpan t.r (nsdTop k) (h2QReqs x hp*3)) (r0 : Set ℤ) (hr0 : t.r ⊆ r0)
    {REST : Stmt} {T5 : ℕ} {Qf : State → Set ℤ → Prop}
    (hrest : ∀ t' : SlSt, NsdLS k mem live rt wt dsc t' → ∀ r', t'.r ⊆ r' →
      IEnds lim P d REST t'.σ r' T5 Qf) :
    IEnds lim P d (.call (A.driver+3) [v 7, v 4] 25 ;; (nsdCz (A.driver+4) [v 20, v 12, v 21] 26 ;;
      (smStmt nsdPB2 ;; REST))) t.σ r0
      ((([v 7, v 4].map Expr.cost).sum+2+(21*k.ng+8))+
        ((([v 20, v 12, v 21].map Expr.cost).sum+2+(80*h2QReqs x hp+6)+2)+(10+T5))) Qf := by
  refine nsd_st_ks hB hBsp hks E t hbase r0 hr0 fun t' r' hμ h25 hρ hr hsub hsub0 => ?_
  have hb' : NsdBase k mem live rt wt dsc t' :=
    nsd_base_step hbase (fun y hy => hρ y (by omega)) (fun y hy => by rw [hμ]) (by rw [hr]; exact hsub)
  refine nsd_st_rp hB hBsp hrp E t' hb' h25 (by rw [hμ]; exact hseg)
    (by rw [hr]; exact h2q3_dense_mono hsub hden) r' (by rw [hr]) hrest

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G16: the loop invariant (first loop)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix H2q3s5

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {P : Program} {d B : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {k : H2Q3NKObj C x hp}
  {mem : ℕ → ℤ} {live : Set ℤ} {rt wt dsc : ℕ}

/-- `H2Q3NRowAt` persists when the cells below `r₁` and the table region are unchanged. -/
theorem nsd_rowAt_frame (hrec : H2Q3NRecAt k.o k.gd mem live0 k.grp k.r₁)
    {μ μ' : ℕ → ℤ} {l l' : Set ℤ} {z : Fin (h2QReqs x hp)} {ap lo hi : ℕ}
    (h : H2Q3NRowAt k μ l z ap lo hi) (hA : ∀ y < k.r₁, μ y = mem y)
    (hlen : ap+2*(k.rl z).length = lo) (hlo : lo ≤ hi)
    (hμ : ∀ y, (y < k.r₁ ∨ (ap ≤ y ∧ y < hi)) → μ' y = μ y) (hl : l ⊆ l') :
    H2Q3NRowAt k μ' l' z ap lo hi := by
  obtain ⟨hd, ht⟩ := h
  refine ⟨h2q3_dense_mono hl hd, fun t => ?_⟩
  obtain ⟨kp, sl, e1, e2, e3, e4, e5⟩ := ht t
  have ht2 := t.isLt
  refine ⟨kp, sl, e1.congr fun i hh => ?_, e2.congr fun i hh => ?_,
    h2q3s7c_in_mono e3 hl le_rfl, e4, fun kk => ?_⟩
  · simp only [List.length_cons, List.length_nil] at hh
    exact hμ _ (Or.inr ⟨by omega, by omega⟩)
  · have hh' : i < sl.length := by simpa using hh
    have := e3.1; have := e3.2.1
    exact hμ _ (Or.inr ⟨by omega, by omega⟩)
  · have f1 := nsr_selCond_frame k.o k.gd k.rl hrec (B := μ) (fun y hy => hA y hy) z t kk
    have f2 := nsr_selCond_frame k.o k.gd k.rl hrec (B := μ')
      (fun y hy => (hμ y (Or.inl hy)).trans (hA y hy)) z t kk
    exact (e5 kk).trans (f1.symm.trans f2)

variable (k mem rt wt)

/-- The cells of the first runs. -/
def nsdS (j : ℕ) : ℕ :=
  ∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem j, (2*(k.rl z).length+h2Q3NRowOut k mem z)

/-- The cells the loop invariant depends on. -/
def NsdDep (jr a y : ℕ) : Prop :=
  y < nsdTop k ∨ (nsdScr k ≤ y ∧ y < nsdPt k+jr) ∨ (nsdA0 k ≤ y ∧ y < a)

variable (live dsc)

/-- The invariant of the first loop (`jr` requests handled). -/
structure NsdLI (jr : ℕ) (t : SlSt) : Prop where
  reg : NsdReg k rt wt dsc t
  r20 : t.ρ 20 = nsdTop k
  r21 : t.ρ 21 = nsdScr k
  r25 : t.ρ 25 = nsdK k mem
  r27 : t.ρ 27 = nsdPt k
  below : ∀ y < k.fr₁, t.μ y = mem y
  sub : live ⊆ t.r
  glob : H2Q3SGlobAt C k.o.G k.o.sel k.o.NC t.μ t.r (nsdG k) (nsdTop k)
  rp : ∀ z < h2QReqs x hp, t.μ (nsdScr k+z) =
      (nsdFirst (nsdNat mem wt) (nsdNat mem rt) z : ℤ) ∧ ((nsdScr k+z : ℕ) : ℤ) ∈ t.r
  a_lo : nsdA0 k ≤ t.ρ 24
  a_hi : t.ρ 24 ≤ nsdA0 k+nsdS k mem rt wt jr
  runs : ∀ z : Fin (h2QReqs x hp), z.val < jr → nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val = z.val →
    ∃ ap lo hi : ℕ, nsdA0 k ≤ ap ∧ hi ≤ t.ρ 24 ∧ ap+2*(k.rl z).length = lo ∧ lo ≤ hi ∧
      H2Q3NRowAt k t.μ t.r z ap lo hi ∧ t.μ (nsdPt k+z) = ap ∧ ((nsdPt k+z : ℕ) : ℤ) ∈ t.r

variable {k mem live rt wt dsc}

theorem nsd_li_congr (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {jr jr' : ℕ}
    {t : SlSt} (h : NsdLI k mem live rt wt dsc jr t) (hjr : jr ≤ jr') (hjr' : jr' ≤ h2QReqs x hp)
    (s : SlSt)
    (hρ : ∀ y, y ≤ 27 → y ≠ 24 → s.ρ y = t.ρ y) (ha : t.ρ 24 ≤ s.ρ 24)
    (hah : s.ρ 24 ≤ nsdA0 k+nsdS k mem rt wt jr')
    (hμ : ∀ y, NsdDep k jr (t.ρ 24) y → s.μ y = t.μ y) (hr : t.r ⊆ s.r)
    (hnew : ∀ z : Fin (h2QReqs x hp), jr ≤ z.val → z.val < jr' →
      nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val = z.val →
      ∃ ap lo hi : ℕ, nsdA0 k ≤ ap ∧ hi ≤ s.ρ 24 ∧ ap+2*(k.rl z).length = lo ∧ lo ≤ hi ∧
        H2Q3NRowAt k s.μ s.r z ap lo hi ∧ s.μ (nsdPt k+z) = ap ∧
          ((nsdPt k+z : ℕ) : ℤ) ∈ s.r) :
    NsdLI k mem live rt wt dsc jr' s := by
  have htop : k.fr₁ ≤ nsdTop k := by unfold nsdTop nsdG; omega
  obtain ⟨-, -, -, -, hr35, -⟩ := E.hrec
  have htop' : k.r₁ ≤ nsdTop k := by unfold nsdTop nsdG; omega
  have hpt : nsdPt k+h2QReqs x hp ≤ nsdA0 k := by unfold nsdPt nsdA0 nsdScr; omega
  have hptn : nsdScr k+h2QReqs x hp ≤ nsdPt k := by unfold nsdPt; omega
  have hjr2 : jr ≤ h2QReqs x hp := by omega
  refine ⟨⟨(hρ 1 (by omega) (by omega)).trans h.reg.r1, (hρ 2 (by omega) (by omega)).trans h.reg.r2,
    (hρ 3 (by omega) (by omega)).trans h.reg.r3, (hρ 4 (by omega) (by omega)).trans h.reg.r4,
    (hρ 5 (by omega) (by omega)).trans h.reg.r5, (hρ 6 (by omega) (by omega)).trans h.reg.r6,
    (hρ 7 (by omega) (by omega)).trans h.reg.r7, (hρ 11 (by omega) (by omega)).trans h.reg.r11,
    (hρ 12 (by omega) (by omega)).trans h.reg.r12, (hρ 15 (by omega) (by omega)).trans h.reg.r15,
    (hρ 16 (by omega) (by omega)).trans h.reg.r16, (hρ 17 (by omega) (by omega)).trans h.reg.r17,
    (hρ 18 (by omega) (by omega)).trans h.reg.r18, (hρ 19 (by omega) (by omega)).trans h.reg.r19⟩,
    (hρ 20 (by omega) (by omega)).trans h.r20, (hρ 21 (by omega) (by omega)).trans h.r21,
    (hρ 25 (by omega) (by omega)).trans h.r25, (hρ 27 (by omega) (by omega)).trans h.r27,
    fun y hy => (hμ y (Or.inl (by omega))).trans (h.below y hy), h.sub.trans hr,
    h2q3s7c_globAt_frame C h.glob (fun z hz => hμ z (Or.inl hz)) hr le_rfl,
    fun z hz => ?_, by have := h.a_lo; omega, hah, fun z hz hl => ?_⟩
  · obtain ⟨e1, e2⟩ := h.rp z hz
    exact ⟨(hμ _ (Or.inr (Or.inl ⟨by omega, by omega⟩))).trans e1, hr e2⟩
  · by_cases hzj : z.val < jr
    · obtain ⟨ap, lo, hi, e1, e2, e3, e4, e5, e6, e7⟩ := h.runs z hzj hl
      refine ⟨ap, lo, hi, e1, by omega, e3, e4, ?_, ?_, hr e7⟩
      · refine nsd_rowAt_frame E.hrec.2.2.2.2.2.2.2.2.2.2.2.2.2 e5 (fun y hy => h.below y (by omega))
          e3 e4 (fun y hy => ?_) hr
        rcases hy with hy | hy
        · exact hμ y (Or.inl (by omega))
        · exact hμ y (Or.inr (Or.inr ⟨by omega, by omega⟩))
      · rw [hμ _ (Or.inr (Or.inl ⟨by unfold nsdPt; omega, by omega⟩))]; exact e6
    · exact hnew z (by omega) hz hl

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
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the code and the locals

Locals `0 M, 1 s, 2 pw, 3 out, 4 A, 5 Bs, 6 Z, 7 h, 8 N, 9 tmp` with `N = 2^M`, `A = out+N`,
`Bs = A+M`, `Z = Bs+M`. `bits` is `l2gBitsBody` (at `b+1`), `xr` is `l2gXorBody` (at `b+2`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The loop body. -/
def h2xBody (bits xr : ℕ) : Stmt :=
  .call bits [v 7, v 2, v 4, v 0] 9 ;;
  .call xr [v 2, v 4, v 5, v 6, v 0] 9 ;;
  .store (v 3 +' v 7) (v 9)

def h2q3k1atXorBody (bits xr : ℕ) : Stmt :=
  .set 8 (M (v 2 +' v 0)) ;;
  .set 4 (v 3 +' v 8) ;; .set 5 (v 4 +' v 0) ;; .set 6 (v 5 +' v 0) ;;
  .call bits [v 1, v 2, v 5, v 0] 9 ;;
  .call bits [k 0, v 2, v 6, v 0] 9 ;;
  Stmt.for 7 (v 8) (h2xBody bits xr)

def h2q3k1atXorLib (b : ℕ) : Program := [h2q3k1atXorBody (b+1) (b+2), l2gBitsBody, l2gXorBody]

/-- The locals of the loop. -/
def H2XL (σ : State) (M s pw out : ℕ) : Prop :=
  σ.loc 0 = M ∧ σ.loc 1 = s ∧ σ.loc 2 = pw ∧ σ.loc 3 = out ∧ σ.loc 4 = ((out+2^M : ℕ) : ℤ) ∧
  σ.loc 5 = ((out+2^M+M : ℕ) : ℤ) ∧ σ.loc 6 = ((out+2^M+M+M : ℕ) : ℤ) ∧ σ.loc 8 = ((2^M : ℕ) : ℤ)

theorem H2XL.of_loc {σ σ' : State} {M s pw out x : ℕ} (h : H2XL σ M s pw out)
    (hx : x = 7 ∨ x = 9) (hl : ∀ y, y ≠ x → σ'.loc y = σ.loc y) : H2XL σ' M s pw out := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a8⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first
    | (rw [hl _ (by omega)]; assumption)

end

end Frontier
end APSPResearch

end
