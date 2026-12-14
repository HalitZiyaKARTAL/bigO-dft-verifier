import Submission.M112
import Submission.M120
import Submission.M123
import Submission.M125
import Submission.M130
import Submission.M132
import Submission.M144
import Submission.M146
import Submission.M29
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M79
import Submission.M81
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: block `hdr` (the header reads), core step lemma
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The header reads of MAIN: registers `7..20`. -/
theorem mrp_hdr_core {σ : State} {r : Set ℤ}
    {r0 rd ra dsc geo count cols tags bank sites F grp pol smpT NC : ℕ}
    (hS : Std lim) (g0 : σ.loc 0 = r0)
    (m1 : σ.mem (r0+1) = rd) (m2 : σ.mem (rd+1) = ra) (m3 : σ.mem (rd+2) = dsc)
    (m4 : σ.mem (rd+3) = geo) (m5 : σ.mem (ra+5) = count) (m6 : σ.mem (ra+4) = cols)
    (m7 : σ.mem (ra+3) = tags) (m8 : σ.mem (ra+2) = bank) (m9 : σ.mem dsc = sites)
    (m10 : σ.mem geo = F) (m11 : σ.mem (r0+8) = grp) (m12 : σ.mem (r0+5) = pol)
    (m13 : σ.mem (r0+6) = smpT) (m14 : σ.mem pol = NC)
    (L1 : ((r0+1 : ℕ) : ℤ) ∈ r) (L2 : ((rd+1 : ℕ) : ℤ) ∈ r) (L3 : ((rd+2 : ℕ) : ℤ) ∈ r)
    (L4 : ((rd+3 : ℕ) : ℤ) ∈ r) (L5 : ((ra+5 : ℕ) : ℤ) ∈ r) (L6 : ((ra+4 : ℕ) : ℤ) ∈ r)
    (L7 : ((ra+3 : ℕ) : ℤ) ∈ r) (L8 : ((ra+2 : ℕ) : ℤ) ∈ r) (L9 : (dsc : ℤ) ∈ r)
    (L10 : (geo : ℤ) ∈ r) (L11 : ((r0+8 : ℕ) : ℤ) ∈ r) (L12 : ((r0+5 : ℕ) : ℤ) ∈ r)
    (L13 : ((r0+6 : ℕ) : ℤ) ∈ r) (L14 : (pol : ℤ) ∈ r)
    (s1 : r0+8 < lim.space) (s2 : rd+3 < lim.space) (s3 : ra+5 < lim.space)
    (s4 : dsc < lim.space) (s5 : geo < lim.space) (s6 : pol < lim.space) :
    IEnds lim P d h2q3mrHdr σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 7 ∨ 20 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 7 = rd ∧ σ'.loc 8 = ra ∧ σ'.loc 9 = dsc ∧ σ'.loc 10 = geo ∧ σ'.loc 11 = count ∧
      σ'.loc 12 = cols ∧ σ'.loc 13 = tags ∧ σ'.loc 14 = bank ∧ σ'.loc 15 = sites ∧
      σ'.loc 16 = F ∧ σ'.loc 17 = grp ∧ σ'.loc 18 = pol ∧ σ'.loc 19 = smpT ∧ σ'.loc 20 = NC := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3mrHdr
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m1)
    (by ngk_side [g0]) (by ngk_side [g0, L1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side [g0]) (by ngk_side [g0, L2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side [g0]) (by ngk_side [g0, L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact m4)
    (by ngk_side [g0]) (by ngk_side [g0, L4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (count : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m5)
    (by ngk_side [g0]) (by ngk_side [g0, L5]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cols : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m6)
    (by ngk_side [g0]) (by ngk_side [g0, L6]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (tags : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m7)
    (by ngk_side [g0]) (by ngk_side [g0, L7]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (bank : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact m8)
    (by ngk_side [g0]) (by ngk_side [g0, L8]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (sites : ℤ) (by rw [ngk_ldval0 (x := 9) (A := dsc) (by simp [Function.update_apply])]; exact m9)
    (by ngk_side [g0]) (by ngk_side [g0, L9]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (x := 10) (A := geo) (by simp [Function.update_apply])]; exact m10)
    (by ngk_side [g0]) (by ngk_side [g0, L10]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (grp : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m11)
    (by ngk_side [g0]) (by ngk_side [g0, L11]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pol : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m12)
    (by ngk_side [g0]) (by ngk_side [g0, L12]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (smpT : ℤ) (by rw [ngk_ldval (A := r0) (by simp [Function.update_apply, g0])]; exact m13)
    (by ngk_side [g0]) (by ngk_side [g0, L13]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (NC : ℤ) (by rw [ngk_ldval0 (x := 18) (A := pol) (by simp [Function.update_apply])]; exact m14)
    (by ngk_side [g0]) (by ngk_side [g0, L14]) (by ngk_side []) ?_
  refine ⟨rfl, rfl, fun i hi => ?_, ?_⟩
  · simp only [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 7 by omega, show i ≠ 8 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega, show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega, show i ≠ 16 by omega, show i ≠ 17 by omega, show i ≠ 18 by omega, show i ≠ 19 by omega, show i ≠ 20 by omega]
  · simp [Function.update_apply]

section Env

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

set_option maxHeartbeats 4000000 in
/-- `hdr` from the environment: registers `7..20` hold the header values. -/
theorem mrp_hdr_env {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hS : Std lim) (hfr : o.fr₀ ≤ lim.space)
    {σ : State} (hσm : σ.mem = mem) (g0 : σ.loc 0 = o.r₀) :
    IEnds lim P d h2q3mrHdr σ live 200 fun σ' r' =>
      σ'.mem = mem ∧ r' = live ∧ (∀ i, (i < 7 ∨ 20 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 7 = o.rd ∧ σ'.loc 11 = o.D.count ∧ σ'.loc 12 = o.D.cols ∧ σ'.loc 13 = o.D.tags ∧
      σ'.loc 14 = o.D.bank ∧ σ'.loc 15 = h2QSites x hp ∧ σ'.loc 16 = o.F ∧ σ'.loc 17 = o.grp ∧
      σ'.loc 18 = o.pol ∧ σ'.loc 19 = o.smpT ∧ σ'.loc 20 = o.NC := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpol, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, hDN0, hgcap, -, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  unfold H2ADictAt at hDA
  obtain ⟨ctx, hsegA, hdA, -, -, hrb, hbk, -⟩ := hDA
  obtain ⟨nG, st, ct, eG, c6, c7, c8, c9, hd9, hf9, hmono, hs, hc, hst, hsd, hct, hcd, hnG⟩ :=
    m2_dn_unpack o.D e mem live dsc o.rd hDN
  obtain ⟨pT, c10, c11, hd7, hf7, -⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, -⟩ := hpol
  have c1 : mem (o.r₀+1) = (o.rd : ℤ) := by simpa using hseg0 1 (by simp)
  have c2 : mem (o.rd+1) = (ra : ℤ) := by simpa using hsegr 1 (by simp)
  have c3 : mem (o.rd+2) = (dsc : ℤ) := by simpa using hsegr 2 (by simp)
  have c4 : mem (o.rd+3) = (geo : ℤ) := by simpa using hsegr 3 (by simp)
  have c5 : mem (ra+5) = (o.D.count : ℤ) := by simpa using hsegA 5 (by simp)
  have c5a : mem (ra+4) = (o.D.cols : ℤ) := by simpa using hsegA 4 (by simp)
  have c5b : mem (ra+3) = (o.D.tags : ℤ) := by simpa using hsegA 3 (by simp)
  have c5c : mem (ra+2) = (o.D.bank : ℤ) := by simpa using hsegA 2 (by simp)
  have c12 : mem (o.r₀+8) = (o.grp : ℤ) := by simpa using hseg0 8 (by simp)
  have c13 : mem (o.r₀+5) = (o.pol : ℤ) := by simpa using hseg0 5 (by simp)
  have c14 : mem (o.r₀+6) = (o.smpT : ℤ) := by simpa using hseg0 6 (by simp)
  have c15 : mem o.pol = (o.NC : ℤ) := by simpa using hsegP 0 (by simp)
  have d1 := m2_dense_mem hd11 (i := 1) (by norm_num)
  have d5 := m2_dense_mem hd11 (i := 5) (by norm_num)
  have d6 := m2_dense_mem hd11 (i := 6) (by norm_num)
  have d8 := m2_dense_mem hd11 (i := 8) (by norm_num)
  have h1 := m2_dense_mem hdr4 (i := 1) (by norm_num)
  have h2 := m2_dense_mem hdr4 (i := 2) (by norm_num)
  have h3 := m2_dense_mem hdr4 (i := 3) (by norm_num)
  have a5 := m2_dense_mem hdA (i := 5) (by norm_num)
  have a4 := m2_dense_mem hdA (i := 4) (by norm_num)
  have a3 := m2_dense_mem hdA (i := 3) (by norm_num)
  have a2 := m2_dense_mem hdA (i := 2) (by norm_num)
  have e9 := m2_dense_mem hd9 (i := 0) (by norm_num)
  have e7 := m2_dense_mem hd7 (i := 0) (by norm_num)
  have p0 := m2_dense_mem hdP (i := 0) (by norm_num)
  simp only [add_zero] at e9 e7 p0
  have hsp := hS.space_le
  refine (mrp_hdr_core (σ := σ) (r := live) (d := d) (P := P) hS g0 (by rw [hσm]; exact c1)
    (by rw [hσm]; exact c2) (by rw [hσm]; exact c3) (by rw [hσm]; exact c4) (by rw [hσm]; exact c5)
    (by rw [hσm]; exact c5a) (by rw [hσm]; exact c5b) (by rw [hσm]; exact c5c)
    (by rw [hσm]; exact c6) (by rw [hσm]; exact c10) (by rw [hσm]; exact c12)
    (by rw [hσm]; exact c13) (by rw [hσm]; exact c14) (by rw [hσm]; exact c15)
    d1 h1 h2 h3 a5 a4 a3 a2 e9 e7 d8 d5 d6 p0
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono le_rfl ?_
  rintro σ' r' ⟨hm, hr, hl, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20⟩
  exact ⟨by rw [hm, hσm], hr, hl, l7, l11, l12, l13, l14, by simpa using l15, l16, l17, l18, l19, l20⟩

end Env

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
# H2 / Q3, marg `run` `pre`: blocks `cls` and `lay` (core step lemma)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Value of a load whose address expression evaluates to `a`. -/
theorem mrp_ld_val {σ : State} {e : Expr} {a : ℕ} (h : e.val σ = (a : ℤ)) :
    (M e).val σ = σ.mem a := by
  simp only [Expr.val, h, Int.toNat_natCast]

set_option maxHeartbeats 4000000 in
/-- CLS: registers `21..25`. -/
theorem mrp_cls_core {σ : State} {r : Set ℤ}
    {s₀ us F grp smpT NC dp τ code L : ℕ}
    (hS : Std lim) (g1 : σ.loc 1 = s₀) (g3 : σ.loc 3 = us)
    (g16 : σ.loc 16 = F) (g17 : σ.loc 17 = grp)
    (g19 : σ.loc 19 = smpT) (g20 : σ.loc 20 = NC)
    (m1 : σ.mem (grp+5*s₀+3) = dp) (m2 : σ.mem dp = τ) (m3 : σ.mem (dp+1) = code)
    (m4 : σ.mem (us+2) = L)
    (L1 : ((grp+5*s₀+3 : ℕ) : ℤ) ∈ r) (L2 : (dp : ℤ) ∈ r) (L3 : ((dp+1 : ℕ) : ℤ) ∈ r)
    (L4 : ((us+2 : ℕ) : ℤ) ∈ r)
    (s1 : grp+5*s₀+3 < lim.space) (s2 : dp+1 < lim.space) (s3 : us+2 < lim.space)
    (hsb : smpT+(τ*NC+code)*F ≤ lim.space) (hF1 : 1 ≤ F) :
    IEnds lim P d h2q3mrCls σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 21 ∨ 25 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 21 = dp ∧ σ'.loc 22 = τ ∧ σ'.loc 23 = code ∧ σ'.loc 24 = L ∧
      σ'.loc 25 = ((smpT+(τ*NC+code)*F : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3mrCls
  refine IEnds.ngkSetV (dp : ℤ) (by
      rw [mrp_ld_val (a := grp+5*s₀+3) (by simp [Expr.val, Op.eval, g17, g1])]; exact m1)
    (by ngk_side [g1, g17]) (by ngk_side [g1, g17, L1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (τ : ℤ) (by rw [ngk_ldval0 (x := 21) (A := dp) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side []) (by ngk_side [L2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (code : ℤ) (by rw [ngk_ldval (x := 21) (A := dp) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side []) (by ngk_side [L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by
      rw [mrp_ld_val (a := us+2) (by simp [Expr.val, Op.eval, Function.update_apply, g3])]; exact m4)
    (by ngk_side [g3]) (by ngk_side [g3, L4]) (by ngk_side []) ?_
  have e25 : (v 19 +' (v 22 *' v 20 +' v 23) *' v 16 : Expr).val
      ({ σ with loc := Function.update (Function.update (Function.update (Function.update σ.loc 21 (dp:ℤ)) 22 (τ:ℤ)) 23 (code:ℤ)) 24 (L:ℤ) } : State) = ((smpT+(τ*NC+code)*F : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, Function.update_apply, g19, g20, g16]
  refine IEnds.ngkSetLV (((smpT+(τ*NC+code)*F : ℕ)) : ℤ) e25 ?_ ?_ ?_ ?_
  · have n1 : τ*NC+code ≤ (τ*NC+code)*F := Nat.le_mul_of_pos_right _ hF1
    have n2 : τ*NC ≤ τ*NC+code := Nat.le_add_right _ _
    have n3 : (τ*NC+code)*F ≤ smpT+(τ*NC+code)*F := Nat.le_add_left _ _
    have q1 : ((τ*NC : ℕ) : ℤ) ≤ lim.word := by omega
    have q2 : ((τ*NC+code : ℕ) : ℤ) ≤ lim.word := by omega
    have q3 : (((τ*NC+code)*F : ℕ) : ℤ) ≤ lim.word := by omega
    have q4 : ((smpT+(τ*NC+code)*F : ℕ) : ℤ) ≤ lim.word := by omega
    simp only [Nat.cast_mul, Nat.cast_add] at q1 q2 q3 q4
    simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g19, g20, g16, abs_le, -abs_mul]
    have a1 : (0:ℤ) ≤ (τ:ℤ)*NC := by positivity
    have a2 : (0:ℤ) ≤ (τ:ℤ)*NC+code := by positivity
    have a3 : (0:ℤ) ≤ ((τ:ℤ)*NC+code)*F := by positivity
    have a4 : (0:ℤ) ≤ (smpT:ℤ)+((τ:ℤ)*NC+code)*F := by positivity
    refine ⟨⟨⟨⟨?_, q1⟩, ?_, q2⟩, ?_, q3⟩, ?_, q4⟩ <;> linarith
  · simp [OracleNativeExpressionReads, Function.update_apply]
  · simp [Expr.cost]
  · refine ⟨rfl, rfl, fun i hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 21 by omega, show i ≠ 22 by omega, show i ≠ 23 by omega, show i ≠ 24 by omega, show i ≠ 25 by omega]

set_option maxHeartbeats 4000000 in
/-- LAY: registers `26..30`. -/
theorem mrp_lay_core {σ : State} {r : Set ℤ} {w count sites F : ℕ}
    (hS : Std lim) (g6 : σ.loc 6 = w) (g11 : σ.loc 11 = count) (g15 : σ.loc 15 = sites)
    (g16 : σ.loc 16 = F) (hlay : w+4+count*F+sites+count+8*F ≤ lim.space) :
    IEnds lim P d h2q3mrLayS σ r 200 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ (∀ i, (i < 26 ∨ 30 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 26 = w ∧ σ'.loc 27 = ((w+4 : ℕ) : ℤ) ∧
      σ'.loc 28 = ((w+4+count*F+sites : ℕ) : ℤ) ∧ σ'.loc 29 = ((w+4+count*F+sites+count : ℕ) : ℤ) ∧
      σ'.loc 30 = ((w+4+count*F+sites+count+8*F : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have q1 : ((w+4 : ℕ) : ℤ) ≤ lim.word := by omega
  have q2 : ((w+4+count*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q3 : ((count*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q4 : ((w+4+count*F+sites : ℕ) : ℤ) ≤ lim.word := by omega
  have q5 : ((w+4+count*F+sites+count : ℕ) : ℤ) ≤ lim.word := by omega
  have q6 : ((8*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q7 : ((w+4+count*F+sites+count+8*F : ℕ) : ℤ) ≤ lim.word := by omega
  have q0 : (w : ℤ) ≤ lim.word := by omega
  push_cast at q1 q2 q3 q4 q5 q6 q7
  have a1 : (0:ℤ) ≤ (count:ℤ)*F := by positivity
  have n1 : (0:ℤ) ≤ w := by positivity
  have n2 : (0:ℤ) ≤ sites := by positivity
  have n3 : (0:ℤ) ≤ count := by positivity
  have n4 : (0:ℤ) ≤ F := by positivity
  unfold h2q3mrLayS
  refine IEnds.ngkSetV (w : ℤ) (by simp [Expr.val, g6]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, g6])
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g6, abs_le]; (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4+count*F+sites : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g6, g11, g15, g16] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g6, g11, g15, g16, abs_le, -abs_mul]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((w+4+count*F+sites+count : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g11] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g11, abs_le]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((w+4+count*F+sites+count+8*F : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g16] <;> ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, g16, abs_le]
        (repeat' apply And.intro) <;> linarith)
    (by ngk_side []) (by ngk_side []) ?_
  refine ⟨rfl, rfl, fun i hi => ?_, ?_⟩
  · simp [Function.update_apply]
    rcases hi with hi | hi <;> simp [show i ≠ 26 by omega, show i ≠ 27 by omega, show i ≠ 28 by omega, show i ≠ 29 by omega, show i ≠ 30 by omega]
  · simp [Function.update_apply]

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
# H2 / Q3, marg `run` `pre`: `Σ_f n_f = sites` from the environment
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The unit sites of the rows partition the sites. -/
theorem mrp_unitSites_sum (nI F : ℕ) (row : ℕ → ℤ) (h : ∀ i < nI, ∃ f : Fin F, row i = (f.val : ℤ)) :
    ∑ f : Fin F, (h2MUnitSites nI row f.val).length = nI := by
  classical
  have e : ∀ f : Fin F, (h2MUnitSites nI row f.val).length =
      ((Finset.range nI).filter fun i => row i = (f.val : ℤ)).card := by
    intro f
    simp only [h2MUnitSites]
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    congr 1
    ext i; simp
  simp only [e]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have : ∀ i ∈ Finset.range nI, ∑ f : Fin F, (if row i = (f.val : ℤ) then 1 else 0) = 1 := by
    intro i hi
    obtain ⟨f, hf⟩ := h i (Finset.mem_range.mp hi)
    rw [Finset.sum_eq_single f]
    · simp [hf]
    · intro g _ hg
      rw [hf]
      have : (f.val : ℤ) ≠ g.val := fun hh => hg (Fin.ext (by exact_mod_cast hh.symm))
      simp [this]
    · simp
  rw [Finset.sum_congr rfl this]
  simp

section Env

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- `Σ_f n_f = sites` (the units of a partition row partition the sites). -/
theorem mrp_sum_n {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (τ : Fin o.T) :
    ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨-, -, -, hbase, -⟩ := hrec
  obtain ⟨-, hDict, -⟩ := hbase
  obtain ⟨-, hDN0, -⟩ := hDict
  obtain ⟨ra, fra, dsc, geo, e, hsegr, hdr4, hfra, hf4, hDA, hDN, hGM⟩ := hDN0
  obtain ⟨pT, c10, c11, hd7, hf7, hpart, -, -, hunit⟩ := m2_gm_unpack o.G e mem live geo o.rd hGM
  have := mrp_unitSites_sum (h2QSites x hp) o.F (fun i => mem (pT+τ.val*h2QSites x hp+i))
    (fun i hi => by simpa using hpart τ ⟨i, hi⟩)
  rw [← this]
  exact Finset.sum_congr rfl fun f _ => (hunit τ f).1.symm

end Env

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: blocks `cls`, `lay` from the environment
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)

/-- The sample-table address of a class is below the table end. -/
theorem mrp_smp_bound (τ code NC T F : ℕ) (hτ : τ < T) (hc : code < NC) :
    (τ*NC+code)*F+F ≤ T*NC*F := by
  have h1 : τ*NC+code+1 ≤ T*NC := by
    have : (τ+1)*NC ≤ T*NC := Nat.mul_le_mul_right _ hτ
    nlinarith
  calc (τ*NC+code)*F+F = (τ*NC+code+1)*F := by ring
    _ ≤ T*NC*F := Nat.mul_le_mul_right _ h1

set_option maxHeartbeats 4000000 in
/-- CLS and LAY from the environment. -/
theorem mrp_cls_env {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (s₀ s₁ us top w : ℕ)
    (hE : H2Q3MEnv C Q Nb M ε ps lim o mem live) (hS : Std lim) (hfr : o.fr₀ ≤ lim.space)
    (hC : H2Q3MRCls o τ cl mem s₀ s₁) (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (hs01 : s₀ < s₁) (htop : top ≤ lim.space)
    (hws : w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space)
    {σ : State} (hσm : σ.mem = mem) (g1 : σ.loc 1 = s₀) (g3 : σ.loc 3 = us) (g6 : σ.loc 6 = w)
    (g11 : σ.loc 11 = o.D.count) (g15 : σ.loc 15 = h2QSites x hp) (g16 : σ.loc 16 = o.F)
    (g17 : σ.loc 17 = o.grp) (g19 : σ.loc 19 = o.smpT) (g20 : σ.loc 20 = o.NC) :
    IEnds lim P d (h2q3mrCls ;; h2q3mrLayS) σ live 400 fun σ' r' =>
      σ'.mem = mem ∧ r' = live ∧ (∀ i, (i < 21 ∨ 30 < i) → σ'.loc i = σ.loc i) ∧
      (∀ s : Fin o.ng, s.val = s₀ → σ'.loc 21 = o.descPtr s) ∧ σ'.loc 22 = τ.val ∧
      σ'.loc 23 = h2Q3ClsCode (o.G.fam τ) cl ∧ σ'.loc 24 = o.L ∧
      σ'.loc 25 = ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F : ℕ) : ℤ) ∧
      σ'.loc 26 = w ∧ σ'.loc 27 = ((w+4 : ℕ) : ℤ) ∧
      σ'.loc 28 = ((w+4+o.D.count*o.F+h2QSites x hp : ℕ) : ℤ) ∧
      σ'.loc 29 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count : ℕ) : ℤ) ∧
      σ'.loc 30 = ((w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F : ℕ) : ℤ) := by
  have hsum := mrp_sum_n C Q Nb M ε ps o mem live hE τ
  obtain ⟨hv, h01, h1n, hdesc⟩ := hC
  have hsng : s₀ < o.ng := by omega
  set s : Fin o.ng := ⟨s₀, hsng⟩ with hsdef
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  obtain ⟨-, hgf, hgd, -, -, -, -, hrecs, -⟩ := hR
  obtain ⟨polTab, entTab, hsegP, hdP, hfP, hNCle, -⟩ := hpolAt
  obtain ⟨hsmf, -, -⟩ := hsmpAt
  have hs0 : s₀ ≤ s.val := le_rfl
  have hs1 : s.val < s₁ := hs01
  have hcode : h2Q3ClsCode (o.G.fam τ) cl < o.NC := by
    have := h2q3s7c_clsCode_lt (o.G.fam τ) cl
    rw [hNC]
    have e1 := (hLn τ).1
    have e2 := (hLn τ).2
    rw [e1, e2] at this
    exact this
  have hsp3 : o.r₀+11 ≤ lim.space := by omega
  have m1 : mem (o.grp+5*s₀+3) = (o.descPtr s : ℤ) := by
    have := (hrecs s).1 3 (by simp)
    simpa using this
  have m2 := (hdesc s hs0 hs1).1
  have m3 := (hdesc s hs0 hs1).2
  obtain ⟨hctx, -⟩ := hU ⟨0, hF0⟩
  obtain ⟨catJ, catL, hcseg, hcin, -⟩ := hctx
  have m4 : mem (us+2) = (o.L : ℤ) := by
    have := hcseg 2 (by simp [h2Q3SCtxWords])
    simp only [h2Q3SCtxWords] at this
    simpa [(o.G.fam τ).hL, (hLn τ).1] using this
  have L1 : ((o.grp+5*s₀+3 : ℕ) : ℤ) ∈ live := by
    have hh : 5*s₀+3 < 5*o.ng := by omega
    have h := m2_dense_mem hgd (i := 5*s₀+3) hh
    simpa [add_assoc] using h
  have hd : oracleLightDenseSpan live (o.descPtr s) (2+2*o.F) := by
    have := (hrecs s).2.2.1
    exact_mod_cast this
  have L2 : ((o.descPtr s : ℕ) : ℤ) ∈ live := by
    simpa using m2_dense_mem hd (i := 0) (show 0 < 2+2*o.F by omega)
  have L3 : ((o.descPtr s+1 : ℕ) : ℤ) ∈ live := m2_dense_mem hd (i := 1) (show 1 < 2+2*o.F by omega)
  have L4 : ((us+2 : ℕ) : ℤ) ∈ live := by
    have h := m2_dense_mem (a := us+0*h2Q3SCtxW (o.G.fam τ).L) (l := h2Q3SCtxW ((o.G.fam τ).U ⟨0, hF0⟩).L)
      (by simpa using hcin.2.2) (i := 2) (by simp only [h2Q3SCtxW]; omega)
    simpa using h
  have s1 : o.grp+5*s₀+3 < lim.space := by have := hgf; omega
  have s2 : o.descPtr s+1 < lim.space := by have := (hrecs s).2.1; omega
  have s3 : us+2 < lim.space := by
    have := hcin.2.1
    simp only [Nat.zero_mul, Nat.add_zero] at this
    simp only [h2Q3SCtxW] at this
    have := (hcin.1)
    omega
  have hTn : τ.val < o.T := τ.isLt
  have hsb0 := mrp_smp_bound τ.val (h2Q3ClsCode (o.G.fam τ) cl) o.NC o.T o.F τ.isLt hcode
  have hsb : o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F ≤ lim.space := by
    have : o.smpT+o.T*o.NC*o.F ≤ o.r₀ := hsmf
    omega
  have hF1 : 1 ≤ o.F := hF0
  have hlay : w+4+o.D.count*o.F+h2QSites x hp+o.D.count+8*o.F ≤ lim.space := by
    refine le_trans ?_ hws
    simp only [h2Q3MWs]
    rw [← hsum]
    have h8 : 8*o.F ≤ ∑ f, (h2Q3SCtxW (o.G.fam τ).L+(((o.G.fam τ).U f).n+((o.G.fam τ).U f).L+8)+8+
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length*
          (5^((o.G.fam τ).U f).n+h2Q3MDin (o.G.fam τ) cl f)+
        h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) := by
      calc 8*o.F = ∑ f : Fin o.F, 8 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun f _ => by omega
    have e : o.D.count*(o.F+1) = o.D.count*o.F+o.D.count := by ring
    omega
  have hcls := mrp_cls_core (σ := σ) (r := live) (d := d) (P := P) hS g1 g3 g16 g17 g19 g20
    (by rw [hσm]; exact m1) (by rw [hσm]; exact m2) (by rw [hσm]; exact m3) (by rw [hσm]; exact m4)
    L1 L2 L3 L4 s1 s2 s3 hsb hF1
  refine IEnds.seq 200 hcls ?_ (by omega)
  rintro σ1 r1 ⟨hm1, hr1, hl1, l21, l22, l23, l24, l25⟩
  subst hr1
  refine (mrp_lay_core (σ := σ1) (r := r1) (d := d) (P := P) hS (by rw [hl1 6 (by omega)]; exact g6)
    (by rw [hl1 11 (by omega)]; exact g11) (by rw [hl1 15 (by omega)]; exact g15)
    (by rw [hl1 16 (by omega)]; exact g16) hlay).mono (by omega) ?_
  rintro σ2 r2 ⟨hm2, hr2, hl2, l26, l27, l28, l29, l30⟩
  refine ⟨by rw [hm2, hm1, hσm], hr2, fun i hi => ?_, fun s' hs' => ?_, ?_, ?_, ?_, ?_, l26, l27, l28, l29, l30⟩
  · rw [hl2 i (by omega), hl1 i (by omega)]
  · have : s' = s := Fin.ext (by simpa using hs')
    subst this
    rw [hl2 21 (by omega), l21]
  · rw [hl2 22 (by omega), l22]
  · rw [hl2 23 (by omega), l23]
  · rw [hl2 24 (by omega), l24]
  · rw [hl2 25 (by omega), l25]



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
# H2 / Q3, marg `run` `pre`: block `dims`, the `5^n` loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop `for 47 (n) { 46 := 46·5 }` leaves `5^n` in register 46. -/
theorem mrp_pow_loop {σ : State} {r : Set ℤ} {n : ℕ} (hS : Std lim)
    (g42 : σ.loc 42 = n) (g46 : σ.loc 46 = 1) (hw : ((5^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5))) σ r (20*n+20) fun σ' r' =>
      σ' = ⟨Function.update (Function.update σ.loc 46 ((5^n : ℕ) : ℤ)) 47 (n : ℤ), σ.mem⟩ ∧ r' = r := by
  have hc := hS.const_le
  refine IEnds.for (fun j σ' r' => σ'.loc 46 = ((5^j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 42 = n ∧ ∀ i, i ≠ 46 → i ≠ 47 → σ'.loc i = σ.loc i) n 5 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨by simp [Function.update_apply, g46], rfl, rfl, by simp [Function.update_apply, g42], ?_⟩
    intro i h1 h2; simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · rintro j σ1 r1 hj hl ⟨h46, hm, hr, h42, hrest⟩
    have h5 : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hj
    have h5' : ((5^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    refine IEnds.ngkSetLV (((5^(j+1) : ℕ) : ℤ)) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp [Expr.val, Op.eval, h46, pow_succ]
    · simp [Expr.Safe, Expr.val, Op.eval, h46, abs_le, pow_succ] at h5' ⊢
      refine ⟨?_, ?_⟩ <;> first | nlinarith | omega
    · exact reads_reg (by simp [oracleNativeRegisterExpr])
    · refine ⟨hl, ?_, hm, hr, ?_, ?_⟩
      · simp [Function.update_apply]
      · simp [Function.update_apply, h42]
      · intro i h1 h2
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hrest i h1 h2
  · rintro σ1 r1 hl ⟨h46, hm, hr, h42, hrest⟩
    refine ⟨?_, hr⟩
    rcases σ1 with ⟨l1, m1⟩
    simp only at hm hl h46 hrest
    subst hm
    congr 1
    funext i
    by_cases h1 : i = 47
    · subst h1; simp [hl]
    · by_cases h2 : i = 46
      · subst h2; simp [h46]
      · simp [Function.update_apply, h1, h2, hrest i h2 h1]
  · rintro j σ1 r1 hj hl ⟨h46, hm, hr, h42, hrest⟩
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, h42, abs_le]
    · simp [Expr.val, h42]
  · have : n < 5^n := Nat.lt_pow_self (by norm_num)
    exact le_trans (by exact_mod_cast this.le) hw
  · simp [Expr.cost]; omega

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
# H2 / Q3, marg `run` `pre`: block `dims`, the two conditionals of a round
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The load of `din` from the `NTAB` table. -/
theorem mrp_ite45 {σ : State} {r : Set ℤ} {T n mm kt : ℕ} (hS : Std lim)
    (g42 : σ.loc 42 = n) (g44 : σ.loc 44 = mm) (g30 : σ.loc 30 = kt) (g45 : σ.loc 45 = 0)
    (hmm : mm ≤ n+1) (hsp : kt+m3ntSize n ≤ lim.space)
    (hmem : mm ≤ n → σ.mem (kt+(n*(n+2)+(mm+1))) = ((m3Nq n (mm+1) : ℕ) : ℤ))
    (hlive : mm ≤ n → ((kt+(n*(n+2)+(mm+1)) : ℕ) : ℤ) ∈ r) (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (v 44) (v 42 +' k 1))
        (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 45 (((if mm ≤ n then m3Nq n (mm+1) else 0 : ℕ)) : ℤ), σ.mem⟩ ∧
        r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hsz : m3ntSize n = (n+1)*(n+2)+1 := rfl
  have hnn : n*(n+2) + (n+2) = (n+1)*(n+2) := by ring
  have hsp' : kt+((n+1)*(n+2)+1) ≤ lim.space := by rw [← hsz]; exact hsp
  have hn1 : n+1 ≤ (n+1)*(n+2) := Nat.le_mul_of_pos_right _ (by omega)
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g42, g44, abs_le]; omega)
    (condReads_reg (a := v 44) (b := v 42 +' k 1) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have hc' : mm ≤ n := by simp [Cond.Holds, Expr.val, Op.eval, g42, g44] at hc; omega
    have hv : (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1)).val σ =
        ((m3Nq n (mm+1) : ℕ) : ℤ) := by
      rw [← hmem hc']
      simp only [Expr.val, Op.eval, g42, g44, g30]
      have key : ∀ x : ℤ, x = ((kt+(n*(n+2)+(mm+1)):ℕ):ℤ) →
          σ.mem x.toNat = σ.mem (kt+(n*(n+2)+(mm+1))) := by
        rintro x rfl; rw [Int.toNat_natCast]
      exact key _ (by push_cast; ring)
    refine IEnds.ngkSetLV _ hv ?_ ?_ (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    · simp [Expr.Safe, Expr.val, Op.eval, Limits.Addr, abs_le, -abs_mul, g42, g44, g30]
      have e1 : ((n:ℤ) * ((n:ℤ)+2)) = ((n*(n+2) : ℕ):ℤ) := by push_cast; ring
      omega
    · have := hlive hc'
      simp [OracleNativeExpressionReads, Expr.val, Op.eval, g42, g44, g30]
      convert this using 1
      push_cast; ring
    · simp [hc']
  · intro hc
    have hc' : ¬ mm ≤ n := by simp [Cond.Holds, Expr.val, Op.eval, g42, g44] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [hc', ite_false, Nat.cast_zero]
    rcases σ with ⟨l, m⟩
    simp only at g45 ⊢
    congr 1
    funext i
    by_cases h : i = 45
    · subst h; simp [g45]
    · simp [Function.update_apply, h]


/-- The flag and the running product. -/
theorem mrp_ite52 {σ : State} {r : Set ℤ} {T Dn D0 Z0 : ℕ} (hS : Std lim)
    (g45 : σ.loc 45 = Dn) (g51 : σ.loc 51 = D0) (g52 : σ.loc 52 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1)
    (hwD : ((D0*Dn : ℕ) : ℤ) ≤ lim.word) (hwD0 : (D0 : ℤ) ≤ lim.word) (hwDn : (Dn : ℤ) ≤ lim.word)
    (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (v 45) (k 1)) (.set 52 (k 1))
        (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45)))) σ r T fun σ' r' =>
      σ' = ⟨Function.update (Function.update σ.loc 52 ((if Dn = 0 then 1 else Z0 : ℕ) : ℤ)) 51
        ((if Dn = 0 ∨ Z0 = 1 then D0 else D0*Dn : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr45 := condReads_reg (σ := σ) (r := r) (a := v 45) (b := k 1) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  have hr52 := condReads_reg (σ := σ) (r := r) (a := k 0) (b := v 52) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g45, abs_le]; omega) hr45.1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have h0 : Dn = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g45] at hc; omega
    subst h0
    refine IEnds.ngkSetLV 1 (by simp [Expr.val]) (by simp [Expr.Safe, abs_le]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    rcases σ with ⟨l, m⟩
    simp only at g45 g51 g52 ⊢
    congr 1
    funext i
    by_cases h1 : i = 51
    · subst h1; simp [g51]
    · by_cases h2 : i = 52
      · subst h2; simp
      · simp [Function.update_apply, h1, h2]
  · intro hc
    have h0 : 1 ≤ Dn := by simp [Cond.Holds, Expr.val, Op.eval, g45] at hc; omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g52, abs_le]; omega) hr52.1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
    · intro hc2
      have h1 : Z0 = 1 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc2; omega
      refine IEnds.skip ⟨?_, rfl⟩
      subst h1
      have : Dn ≠ 0 := by omega
      simp only [this, ite_false, false_or, true_or, ite_true, Nat.cast_one, ite_false]
      rcases σ with ⟨l, m⟩
      simp only at g45 g51 g52 ⊢
      congr 1
      funext i
      by_cases h1 : i = 51
      · subst h1; simp [g51]
      · by_cases h2 : i = 52
        · subst h2; simp [g52]
        · simp [Function.update_apply, h1, h2]
    · intro hc2
      have h1 : Z0 = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc2; omega
      subst h1
      have : Dn ≠ 0 := by omega
      refine IEnds.ngkSetLV ((D0*Dn : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g45, g51]) ?_ ?_
        (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
      · simp [Expr.Safe, Expr.val, Op.eval, g45, g51, abs_le, -abs_mul]
        have e1 : ((D0:ℤ) * (Dn:ℤ)) = ((D0*Dn : ℕ):ℤ) := by push_cast; ring
        omega
      · exact reads_reg (by simp [oracleNativeRegisterExpr])
      · simp only [this, ite_false, Nat.cast_zero]
        simp
        rcases σ with ⟨l, m⟩
        simp only at g45 g51 g52 ⊢
        congr 1
        funext i
        by_cases h1 : i = 51
        · subst h1; simp
        · by_cases h2 : i = 52
          · subst h2; simp [g52]
          · simp [Function.update_apply, h1, h2]


/-- The result `IN = Π din` (`0` if some `din = 0`). -/
theorem mrp_ite31 {σ : State} {r : Set ℤ} {T F Z D : ℕ} {Df : ℕ → ℕ} (hS : Std lim)
    (g52 : σ.loc 52 = Z) (g51 : σ.loc 51 = D) (hz01 : Z = 0 ∨ Z = 1)
    (hzi : Z = 0 ↔ ∀ f < F, 1 ≤ Df f) (hdp : Z = 0 → D = ∏ f ∈ Finset.range F, Df f)
    (hT : 60 ≤ T) :
    IEnds lim P d (.ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 31 ((∏ f ∈ Finset.range F, Df f : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr52 := condReads_reg (σ := σ) (r := r) (a := k 0) (b := v 52) (by simp [oracleNativeRegisterExpr])
    (by simp [oracleNativeRegisterExpr])
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g52, abs_le]; omega) hr52.1 ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have h1 : Z ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc; omega
    have h2 : ¬ ∀ f < F, 1 ≤ Df f := fun h => h1 (hzi.2 h)
    have h3 : ∏ f ∈ Finset.range F, Df f = 0 := by
      push Not at h2
      obtain ⟨f, hf, hf0⟩ := h2
      exact Finset.prod_eq_zero (Finset.mem_range.2 hf) (by omega)
    refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    simp [h3]
  · intro hc
    have h1 : Z = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g52] at hc; omega
    refine IEnds.ngkSetLV (D : ℤ) (by simp [Expr.val, g51]) (by simp [Expr.Safe]) (reads_reg (by simp [oracleNativeRegisterExpr]))
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    rw [hdp h1]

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
# H2 / Q3, marg `run` `pre`: block `dims`, one unit's round
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The padded input dimension of a unit from its size, bound and `Σρ`. -/
def mrpDin (n h s : ℕ) : ℕ := if m3rhoVal n h s ≤ n then m3Nq n (m3rhoVal n h s+1) else 0

/-- The round of the `dims` loop (the body of `for 40`). -/
def mrpDimsBody (A : H2Q3MAddr) : Stmt :=
    .set 42 (M (v 41)) ;; .set 43 (M (v 41 +' k 5)) ;;
    .call (A.run+2) [v 41] 44 ;;
    .call (A.run+3) [v 30, v 42] 39 ;;
    .set 45 (k 0) ;;
    .ite (.lt (v 44) (v 42 +' k 1)) (.set 45 (M (v 30 +' v 42 *' (v 42 +' k 2) +' v 44 +' k 1))) .skip ;;
    .set 46 (k 1) ;; Stmt.for 47 (v 42) (.set 46 (v 46 *' k 5)) ;;
    .store (v 29 +' v 40) (v 45) ;; .store (v 29 +' k 2 *' v 16 +' v 40) (v 45) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1) (v 43) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1) (v 46) ;;
    .set 48 (v 48 +' v 43 *' v 46) ;; .set 49 (v 49 +' v 45 *' v 43) ;;
    .set 50 (v 50 +' ((v 42 +' k 2) *' (v 42 +' k 2) +' k 4 *' (v 42 +' v 24 +' k 4) +' k 16)) ;;
    .ite (.lt (v 45) (k 1)) (.set 52 (k 1)) (.ite (.lt (k 0) (v 52)) .skip (.set 51 (v 51 *' v 45))) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))

theorem mrp_dims_eq (A : H2Q3MAddr) : h2q3mrDims A =
    (.set 48 (k 0) ;; .set 49 (k 0) ;; .set 50 (k 0) ;; .set 51 (k 1) ;; .set 52 (k 0) ;;
    .set 41 (v 3) ;; Stmt.for 40 (v 16) (mrpDimsBody A) ;;
    .store (v 26) (v 48) ;; .store (v 26 +' k 1) (v 49) ;; .store (v 26 +' k 2) (v 50) ;;
    .ite (.lt (k 0) (v 52)) (.set 31 (k 0)) (.set 31 (v 51))) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := p(args) ; s` on an arbitrary state. -/
theorem IEnds.mrpCallThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

/-- `x := p(args)` (last) on an arbitrary state. -/
theorem IEnds.mrpCallL {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q :=
  IEnds.call hp ha hv hra hd hT h



set_option maxHeartbeats 4000000 in
/-- One round of the `dims` loop: unit `u`, size `n`. -/
theorem mrp_dims_step (A : H2Q3MAddr) (hS : Std lim) (hd : d+1 < lim.depth)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    {σ : State} {r : Set ℤ} {F L sm kt u j n h cat A0 B0 C0 D0 Z0 Dn T : ℕ} {ρv : ℕ → ℕ}
    (hDn : mrpDin n h (∑ d ∈ Finset.range (L+1), ρv d) = Dn)
    (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = L) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt)
    (g40 : σ.loc 40 = j) (g41 : σ.loc 41 = u) (g48 : σ.loc 48 = A0) (g49 : σ.loc 49 = B0)
    (g50 : σ.loc 50 = C0) (g51 : σ.loc 51 = D0) (g52 : σ.loc 52 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1)
    (hc : M3RhoCtx σ.mem r u n h L ρv) (hcat : σ.mem (u+5) = cat)
    (hj : j < F) (hsm : sm+8*F ≤ kt) (hkt : kt+m3ntSize n ≤ lim.space) (hu : u+(14+3*L) ≤ kt)
    (hh : h ≤ n) (hρ : ∀ d ≤ L, ρv d ≤ n) (hw : ((5^(n+1) : ℕ) : ℤ) ≤ lim.word)
    (hdin5 : Dn ≤ 5^n)
    (hwcat : (cat : ℤ) ≤ lim.word) (hwA : ((A0+cat*5^n : ℕ) : ℤ) ≤ lim.word)
    (hwB : ((B0+Dn*cat : ℕ) : ℤ) ≤ lim.word)
    (hwC : ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) ≤ lim.word)
    (hwD : ((D0*Dn : ℕ) : ℤ) ≤ lim.word)
    (hwD0 : (D0 : ℤ) ≤ lim.word)
    (hT : 40*(L+1)+60*((n+1)*(n+2))+20*n+700 ≤ T) :
    IEnds lim P d (mrpDimsBody A) σ r T fun σ' r' =>
      (∀ i, (i < 39 ∨ i = 40 ∨ 52 < i) → σ'.loc i = σ.loc i) ∧ σ'.loc 41 = ((u+(14+3*L) : ℕ) : ℤ) ∧
      σ'.loc 48 = ((A0+cat*5^n : ℕ) : ℤ) ∧
      σ'.loc 49 = ((B0+Dn*cat : ℕ) : ℤ) ∧
      σ'.loc 50 = ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) ∧
      σ'.loc 52 = ((if Dn = 0 then 1 else Z0 : ℕ) : ℤ) ∧
      σ'.loc 51 = ((if Dn = 0 ∨ Z0 = 1 then D0
        else D0*Dn : ℕ) : ℤ) ∧
      σ'.mem = Function.update (Function.update (Function.update (Function.update
        (m3ntFinal σ.mem kt n) (sm+j) ((Dn : ℕ) : ℤ))
        (sm+2*F+j) ((Dn : ℕ) : ℤ))
        (sm+3*F+3*j+1) (cat : ℤ)) (sm+6*F+2*j+1) ((5^n : ℕ) : ℤ) ∧
      r ⊆ r' ∧ ((sm+j : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+j : ℕ) : ℤ) ∈ r' ∧
      ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r' := by
  subst hDn
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hLu : ((u : ℕ) : ℤ) ∈ r := hc.live u le_rfl (by omega)
  have hLu5 : ((u+5 : ℕ) : ℤ) ∈ r := hc.live (u+5) (by omega) (by omega)
  unfold mrpDimsBody
  refine IEnds.ngkSetV (n : ℤ) (by rw [ngk_ldval0 g41]; exact hc.n_)
    (by ngk_side [g41]) (by ngk_side [g41]) (by ngk_side []) ?_
  have hsz1 : 1 ≤ m3ntSize n := by unfold m3ntSize; omega
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by
    rw [Int.toNat_of_nonneg (by omega)]
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have hn1 : n+1 ≤ 5^(n+1) := Nat.le_of_lt (Nat.lt_pow_self (by norm_num))
  have hn2 := m3_two_n n
  have hnB : 5^(n+1) ≤ lim.word.toNat := (Int.le_toNat (by omega)).2 hw
  have hdin5' := hdin5
  set Dn := mrpDin n h (∑ d ∈ Finset.range (L+1), ρv d) with hDn
  set mm := m3rhoVal n h (∑ d ∈ Finset.range (L+1), ρv d) with hmm
  have hmm1 : mm ≤ n+1 := by
    rw [hmm]; unfold m3rhoVal; split_ifs <;> omega
  refine IEnds.ngkSetV (cat : ℤ) (by rw [ngk_ldval (A := u) (by simp [Function.update_apply, g41])]; exact hcat)
    (by ngk_side [g41]) (by ngk_side [g41, hLu5]) (by ngk_side []) ?_
  refine IEnds.mrpCallThen (r := r) (vals := [(u : ℤ)]) (T' := 40*(L+1)+70)
    (R := fun ret μ' r' => ret = ((mm : ℕ) : ℤ) ∧ μ' = σ.mem ∧ r ⊆ r') ?_ ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · exact (h2q3m3Rho_imeets m3EZ (P := P) (lim := lim) (d := d+1) (B := lim.word.toNat) hB hRho hc
      (by omega) hsB (by omega) (by omega) hρ (by omega) (by omega)).mono le_rfl (fun _ _ _ h => h)
  · intro e he; simp only [List.mem_singleton] at he; subst he; ngk_side [g41]
  · simp [Expr.val, g41, Function.update_apply]
  · intro e he; simp only [List.mem_singleton] at he; subst he
    exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ1 r1 ⟨rfl, rfl, hr1⟩
  refine IEnds.mrpCallThen (r := r1) (vals := [(kt : ℤ), (n : ℤ)]) (T' := 60*((n+1)*(n+2))+100)
    (R := fun ret μ' r' => ret = (kt : ℤ) ∧ μ' = m3ntFinal σ.mem kt n ∧ r1 ⊆ r' ∧
      m3cells kt (m3ntSize n) ⊆ r') ?_ ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · exact (h2q3m3Ntab_imeets (A.run+4) (P := P) (lim := lim) (d := d+1) hB hNt hZ (by omega) kt n σ.mem r1
      hkt hsB (by omega) (by
        have := hkt; unfold m3ntSize at this; push_cast
        have e : ((n:ℤ)+1)*((n:ℤ)+2) = (n:ℤ)*((n:ℤ)+2) + ((n:ℤ)+2) := by ring
        have e' : (((n+1)*(n+2) : ℕ) : ℤ) = ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by push_cast; rfl
        zify at this
        push_cast at this
        omega)).mono le_rfl (fun _ _ _ h => h)
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> ngk_side [g30]
  · simp [Expr.val, g30, Function.update_apply]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ2 r2 ⟨rfl, rfl, hr2, hr2c⟩
  have hcell : mm ≤ n → ((kt+(n*(n+2)+(mm+1)) : ℕ) : ℤ) ∈ r2 := by
    intro hmn
    refine hr2c ?_
    simp only [m3cells, Set.mem_ofPred_eq, m3ntSize]
    push_cast
    have : mm*1 ≤ n*1 := by omega
    have e : ((n:ℤ)+1)*((n:ℤ)+2) = (n:ℤ)*((n:ℤ)+2) + ((n:ℤ)+2) := by ring
    have hn0 : (0:ℤ) ≤ (n:ℤ)*((n:ℤ)+2) := Int.mul_nonneg (Int.natCast_nonneg n) (by omega)
    constructor <;> omega
  have hmem0 : mm ≤ n → m3ntFinal σ.mem kt n (kt+(n*(n+2)+(mm+1))) = ((m3Nq n (mm+1) : ℕ) : ℤ) := by
    intro hmn
    have := m3ntFinal_get σ.mem kt n n (mm+1) le_rfl (by omega)
    rw [show kt+(n*(n+2)+(mm+1)) = kt+(n*(n+2)+(mm+1)) from rfl]
    exact this
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 60 (mrp_ite45 (n := n) (mm := mm) (kt := kt) hS (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, g30]) (by simp [Function.update_apply]) hmm1 hkt hmem0 hcell le_rfl) ?_ (by simp [Expr.cost]; omega)
  rintro σ3 r3 ⟨rfl, rfl⟩
  have hDn' : (if mm ≤ n then m3Nq n (mm+1) else 0) = Dn := rfl
  rw [hDn']
  have hw5 : ((5^n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)) hw
  have hwDn : (Dn : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hdin5) hw5
  have hsmj : sm+6*F+2*j+1 < lim.space := by omega
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (20*n+20) (mrp_pow_loop (n := n) hS (by simp [Function.update_apply])
    (by simp [Function.update_apply]) hw5) ?_ (by simp [Expr.cost]; omega)
  rintro σ4 r4 ⟨rfl, rfl⟩
  refine IEnds.ngkStoreV (sm+j) (Dn : ℤ) (by simp [Expr.val, Op.eval, g29, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+2*F+j) (Dn : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j+1) (cat : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+6*F+2*j+1) ((5^n : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g29, g40, g16, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g40, g16]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  have eA : ((cat:ℤ) * (5:ℤ)^n) = ((cat*5^n : ℕ) : ℤ) := by push_cast; ring
  have eB : ((Dn:ℤ) * (cat:ℤ)) = ((Dn*cat : ℕ) : ℤ) := by push_cast; ring
  have eC : (((n:ℤ)+2)*((n:ℤ)+2) + 4*((n:ℤ)+L+4)+16) = (((n+2)^2+4*(n+L+4)+16 : ℕ) : ℤ) := by push_cast; ring
  have hpA : ((cat*5^n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwA
  have hpB : ((Dn*cat : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwB
  have hpC : (((n+2)^2+4*(n+L+4)+16 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hwC
  refine IEnds.ngkSetV ((A0+cat*5^n : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g48, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g48, Function.update_apply]; omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((B0+Dn*cat : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g49, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g49, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((C0+((n+2)^2+4*(n+L+4)+16) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g50, g24, Function.update_apply]; push_cast; ring)
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g50, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq 60 (mrp_ite52 (Dn := Dn) (D0 := D0) (Z0 := Z0) hS (by simp [Function.update_apply])
    (by simp [Function.update_apply, g51]) (by simp [Function.update_apply, g52]) hZ01 hwD hwD0 hwDn le_rfl)
    ?_ (by simp [Expr.cost]; omega)
  rintro σ5 r5 ⟨rfl, rfl⟩
  refine IEnds.ngkSetLV ((u+(14+3*L) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, g41, g24, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g41, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have h39 : i ≠ 39 := by omega
    have h41 : i ≠ 41 := by omega
    have h42 : i ≠ 42 := by omega
    have h43 : i ≠ 43 := by omega
    have h44 : i ≠ 44 := by omega
    have h45 : i ≠ 45 := by omega
    have h46 : i ≠ 46 := by omega
    have h47 : i ≠ 47 := by omega
    have h48 : i ≠ 48 := by omega
    have h49 : i ≠ 49 := by omega
    have h50 : i ≠ 50 := by omega
    have h51 : i ≠ 51 := by omega
    have h52 : i ≠ 52 := by omega
    simp [Function.update_apply, h39, h41, h42, h43, h44, h45, h46, h47, h48, h49, h50, h51, h52]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · rfl
  · intro z hz
    simp only [Set.mem_insert_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (hr2 (hr1 hz)))))
  · simp
  · simp
  · simp
  · simp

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
# H2 / Q3, marg `run` `pre`: block `dims`, the loop invariant and its step
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The catalog size of unit `f`, read from its context. -/
def mrpC (R : PaP) (f : ℕ) : ℕ := (R.μ0 (R.us+f*m3ctxW R.L+5)).toNat

/-- The scratch size of unit `f`. -/
def mrpSc (R : PaP) (f : ℕ) : ℕ := h2Q3MScr (R.nf f) R.L

/-- The loop invariant of `dims` after `j` units. -/
structure MrpInv (R : PaP) (live : Set ℤ) (F rr sm kt : ℕ) (σ0 : State) (j : ℕ) (σ : State) (r : Set ℤ) : Prop where
  o : ∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ.loc i = σ0.loc i
  g3 : σ.loc 3 = R.us
  g16 : σ.loc 16 = F
  g24 : σ.loc 24 = R.L
  g26 : σ.loc 26 = rr
  g29 : σ.loc 29 = sm
  g30 : σ.loc 30 = kt
  g41 : σ.loc 41 = ((R.us+j*m3ctxW R.L : ℕ) : ℤ)
  g48 : σ.loc 48 = ((∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f) : ℕ) : ℤ)
  g49 : σ.loc 49 = ((∑ f ∈ Finset.range j, R.Df f*mrpC R f : ℕ) : ℤ)
  g50 : σ.loc 50 = ((∑ f ∈ Finset.range j, mrpSc R f : ℕ) : ℤ)
  fl : ∃ Z D : ℕ, σ.loc 52 = Z ∧ σ.loc 51 = D ∧ (Z = 0 ∨ Z = 1) ∧ (Z = 0 ↔ ∀ f < j, 1 ≤ R.Df f) ∧
    D ≤ ∏ f ∈ Finset.range j, 5^(R.nf f) ∧ (Z = 0 → D = ∏ f ∈ Finset.range j, R.Df f)
  m1 : ∀ y, (y < sm ∨ sm+8*F ≤ y) → (y < kt ∨ kt+∑ f ∈ Finset.range F, mrpSc R f ≤ y) →
    σ.mem y = R.μ0 y
  m2 : ∀ f < j, σ.mem (sm+f) = (R.Df f : ℕ) ∧ σ.mem (sm+2*F+f) = (R.Df f : ℕ) ∧
    σ.mem (sm+3*F+3*f+1) = (mrpC R f : ℕ) ∧ σ.mem (sm+6*F+2*f+1) = ((5^(R.nf f) : ℕ) : ℤ)
  lv : live ⊆ r
  lv2 : ∀ f < j, ((sm+f : ℕ) : ℤ) ∈ r ∧ ((sm+2*F+f : ℕ) : ℤ) ∈ r ∧
    ((sm+3*F+3*f+1 : ℕ) : ℤ) ∈ r ∧ ((sm+6*F+2*f+1 : ℕ) : ℤ) ∈ r

theorem mrp_ntSize_le (n L : ℕ) : m3ntSize n ≤ h2Q3MScr n L := by
  unfold m3ntSize h2Q3MScr; nlinarith

theorem m3ntFinal_out {μ : ℕ → ℤ} {kt n y : ℕ} (h : y < kt ∨ kt+m3ntSize n ≤ y) :
    m3ntFinal μ kt n y = μ y := by
  simp only [m3ntFinal, m3ntMem]
  rw [if_neg (by omega)]

section

variable {R : PaP} {live : Set ℤ} {F rr sm kt j : ℕ} {σ0 : State}

/-- One round preserves the invariant. -/
theorem MrpInv.step {σ σ' : State} {r r' : Set ℤ} {Z D : ℕ} (hI : MrpInv R live F rr sm kt σ0 j σ r)
    (hj : j < F) (hsm : sm+8*F ≤ kt)
    (hz01 : Z = 0 ∨ Z = 1) (hzi : Z = 0 ↔ ∀ f < j, 1 ≤ R.Df f)
    (hdb : D ≤ ∏ f ∈ Finset.range j, 5^(R.nf f))
    (hdp : Z = 0 → D = ∏ f ∈ Finset.range j, R.Df f) (hDle : R.Df j ≤ 5^(R.nf j))
    (l : ∀ i, (i < 39 ∨ i = 40 ∨ 52 < i) → σ'.loc i = σ.loc i)
    (h41 : σ'.loc 41 = ((R.us+j*m3ctxW R.L+(14+3*R.L) : ℕ) : ℤ))
    (h48 : σ'.loc 48 = ((∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f)+mrpC R j*5^(R.nf j) : ℕ) : ℤ))
    (h49 : σ'.loc 49 = ((∑ f ∈ Finset.range j, R.Df f*mrpC R f+R.Df j*mrpC R j : ℕ) : ℤ))
    (h50 : σ'.loc 50 = ((∑ f ∈ Finset.range j, mrpSc R f+mrpSc R j : ℕ) : ℤ))
    (h52 : σ'.loc 52 = ((if R.Df j = 0 then 1 else Z : ℕ) : ℤ))
    (h51 : σ'.loc 51 = ((if R.Df j = 0 ∨ Z = 1 then D else D*R.Df j : ℕ) : ℤ))
    (hmem : σ'.mem = Function.update (Function.update (Function.update (Function.update
        (m3ntFinal σ.mem kt (R.nf j)) (sm+j) ((R.Df j : ℕ) : ℤ))
        (sm+2*F+j) ((R.Df j : ℕ) : ℤ)) (sm+3*F+3*j+1) ((mrpC R j : ℕ) : ℤ))
        (sm+6*F+2*j+1) ((5^(R.nf j) : ℕ) : ℤ))
    (hr : r ⊆ r') (c1 : ((sm+j : ℕ) : ℤ) ∈ r') (c2 : ((sm+2*F+j : ℕ) : ℤ) ∈ r')
    (c3 : ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r') (c4 : ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r') :
    MrpInv R live F rr sm kt σ0 (j+1) { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  have hnt : m3ntSize (R.nf j) ≤ ∑ f ∈ Finset.range F, mrpSc R f :=
    le_trans (mrp_ntSize_le (R.nf j) R.L) (Finset.single_le_sum (f := fun f => mrpSc R f) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj))
  have key : ∀ y, y ≠ sm+j → y ≠ sm+2*F+j → y ≠ sm+3*F+3*j+1 → y ≠ sm+6*F+2*j+1 →
      (y < kt ∨ kt+m3ntSize (R.nf j) ≤ y) → σ'.mem y = σ.mem y := by
    intro y h1 h2 h3 h4 h5
    rw [hmem]; simp only [Function.update_apply, h1, h2, h3, h4, ite_false]
    exact m3ntFinal_out h5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [Function.update_apply, l i (by omega), hI.o i hi, show i ≠ 40 by omega]
  · simp [Function.update_apply, l 3 (by omega), hI.g3]
  · simp [Function.update_apply, l 16 (by omega), hI.g16]
  · simp [Function.update_apply, l 24 (by omega), hI.g24]
  · simp [Function.update_apply, l 26 (by omega), hI.g26]
  · simp [Function.update_apply, l 29 (by omega), hI.g29]
  · simp [Function.update_apply, l 30 (by omega), hI.g30]
  · simp [Function.update_apply, h41]; unfold m3ctxW; push_cast; ring
  · simp [Function.update_apply, h48, Finset.sum_range_succ]
  · simp [Function.update_apply, h49, Finset.sum_range_succ]
  · simp [Function.update_apply, h50, Finset.sum_range_succ]
  · refine ⟨if R.Df j = 0 then 1 else Z, if R.Df j = 0 ∨ Z = 1 then D else D*R.Df j, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h52]
    · simp [Function.update_apply, h51]
    · split_ifs <;> omega
    · rw [Nat.forall_lt_succ_right]
      by_cases h0 : R.Df j = 0
      · simp only [h0, if_true]; constructor
        · intro h; omega
        · intro h; have := h.2; omega
      · simp only [h0, if_false]; rw [hzi]; constructor
        · intro h; exact ⟨h, by omega⟩
        · intro h; exact h.1
    · rw [Finset.prod_range_succ]
      split_ifs
      · exact le_trans hdb (Nat.le_mul_of_pos_right _ (by positivity))
      · exact Nat.mul_le_mul hdb hDle
    · intro hz
      have h0 : R.Df j ≠ 0 := by intro h; simp [h] at hz
      have hz0 : Z = 0 := by simpa [h0] using hz
      rw [Finset.prod_range_succ, ← hdp hz0]
      simp [h0, hz0]
  · intro y hy1 hy2
    simp only [Function.update_apply]
    rw [key y (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hI.m1 y hy1 hy2
  · intro f hf
    have n1 : sm+j ≠ sm+6*F+2*j+1 := by omega
    have n2 : sm+j ≠ sm+3*F+3*j+1 := by omega
    have n3 : sm+j ≠ sm+2*F+j := by omega
    have n4 : sm+2*F+j ≠ sm+6*F+2*j+1 := by omega
    have n5 : sm+2*F+j ≠ sm+3*F+3*j+1 := by omega
    have n6 : sm+3*F+3*j+1 ≠ sm+6*F+2*j+1 := by omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := hI.m2 f hf
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e1
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e2
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e3
      · rw [key _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e4
    · refine ⟨?_, ?_, ?_, ?_⟩
      · simp [hmem, Function.update_apply, n1, n2, n3]
      · simp [hmem, Function.update_apply, n4, n5, n3.symm]
      · have n6' : ¬ (sm+3*F+3*f = sm+6*F+2*f) := by omega
        have n6'' : ¬ (sm+3*f+3*F = sm+6*F+2*f) := by omega
        simp [hmem, Function.update_apply, n6, n6', n6'', n2.symm, n5.symm]
      · simp [hmem, Function.update_apply]
  · exact hI.lv.trans hr
  · intro f hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
    · obtain ⟨e1, e2, e3, e4⟩ := hI.lv2 f hf
      exact ⟨hr e1, hr e2, hr e3, hr e4⟩
    · exact ⟨c1, c2, c3, c4⟩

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
# H2 / Q3, marg `run` `pre`: block `dims`, the loop over units (helpers)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrp_partial (g h : ℕ → ℕ) (hgh : ∀ f, g f ≤ h f) {m F : ℕ} (hm : m ≤ F) :
    ∑ f ∈ Finset.range m, g f ≤ ∑ f ∈ Finset.range F, h f :=
  le_trans (Finset.sum_le_sum fun f _ => hgh f)
    (Finset.sum_le_sum_of_subset (Finset.range_mono hm))

theorem mrp_prod_le (nf : ℕ → ℕ) {m F : ℕ} (hm : m ≤ F) :
    ∏ f ∈ Finset.range m, 5^(nf f) ≤ 5^(∑ f ∈ Finset.range F, nf f) := by
  rw [Finset.prod_pow_eq_pow_sum]
  exact Nat.pow_le_pow_right (by norm_num)
    (le_trans (le_refl _) (mrp_partial nf nf (fun _ => le_rfl) hm))

section

variable {R : PaP} {live : Set ℤ} {N j : ℕ}

theorem mrp_din_eq (hc : M3PaCtx R live N) (hj : j < N) :
    mrpDin (R.nf j) (R.hf j) (∑ d ∈ Finset.range (R.L+1), (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) =
      R.Df j := by
  have hL0 : (R.μ0 (R.us+j*m3ctxW R.L+2)).toNat = R.L := by rw [hc.L_ j hj]; simp
  unfold mrpDin PaP.Df PaP.mf m3rhoSum
  rw [hL0]

theorem mrp_rhoCtx {μ : ℕ → ℤ} {r : Set ℤ} (hc : M3PaCtx R live N) (hj : j < N) (hr : live ⊆ r)
    (hμ : ∀ z, R.us+j*m3ctxW R.L ≤ z → z < R.us+j*m3ctxW R.L+m3ctxW R.L → μ z = R.μ0 z) :
    M3RhoCtx μ r (R.us+j*m3ctxW R.L) (R.nf j) (R.hf j) R.L
      (fun d => (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat) :=
  have hW : m3ctxW R.L = 14+3*R.L := rfl
  ⟨by rw [hμ _ le_rfl (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_n j hj)).symm,
   by rw [hμ _ (by omega) (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_h j hj)).symm,
   by rw [hμ _ (by omega) (by omega)]; exact hc.L_ j hj,
   fun d hd' => by
     rw [hμ _ (by omega) (by omega)]; exact (Int.toNat_of_nonneg (hc.nn_ρ j hj d hd')).symm,
   fun z h1 h2 => hr (hc.live j hj z h1 (by omega))⟩


/-- The clock of one round. -/
def mrpDimsT (n L : ℕ) : ℕ := 40*(L+1)+60*((n+1)*(n+2))+20*n+700

set_option maxHeartbeats 4000000 in
/-- One round of `dims`, from the invariant. -/
theorem mrp_dims_round {lim : Limits} {P : Program} {d : ℕ} (A : H2Q3MAddr) (hS : Std lim)
    (hd : d+1 < lim.depth) (hRho : P[A.run+2]? = some h2q3m3Rho)
    (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4))) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {F rr sm kt : ℕ} {σ σ0 : State} {r : Set ℤ}
    (hc : M3PaCtx R live F) (hcnn : ∀ f < F, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+5))
    (hDle : ∀ f < F, R.Df f ≤ 5^(R.nf f)) (hsm : sm+8*F ≤ kt) (hus : R.us+F*m3ctxW R.L ≤ sm)
    (hwsum : kt+∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) ≤ lim.space)
    (hS5 : ((5^((∑ f ∈ Finset.range F, R.nf f)+1) : ℕ) : ℤ) ≤ lim.word)
    (hj : j < F) (hI : MrpInv R live F rr sm kt σ0 j σ r) (g40 : σ.loc 40 = j) :
    IEnds lim P d (mrpDimsBody A) σ r (mrpDimsT (R.nf j) R.L) fun σ' r' =>
      σ'.loc 40 = j ∧ MrpInv R live F rr sm kt σ0 (j+1)
        { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  obtain ⟨Z, D, hz, hd', hz01, hzi, hdb, hdp⟩ := hI.fl
  have hspw := hS.space_le
  have hW : m3ctxW R.L = 14+3*R.L := rfl
  have hjF : (j+1)*m3ctxW R.L ≤ F*m3ctxW R.L := Nat.mul_le_mul_right _ hj
  have hjF' : (j+1)*m3ctxW R.L = j*m3ctxW R.L+m3ctxW R.L := by ring
  have hu : R.us+j*m3ctxW R.L+(14+3*R.L) ≤ kt := by omega
  set Wt := ∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) with hWt
  have hterm : ∀ g : ℕ → ℕ, (∀ f, g f ≤ mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) →
      ∑ f ∈ Finset.range (j+1), g f ≤ Wt := fun g hg => mrp_partial g _ hg (by omega)
  have hA := hterm (fun f => mrpC R f*5^(R.nf f)) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*R.Df f)])
  have hB := hterm (fun f => R.Df f*mrpC R f) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*5^(R.nf f))])
  have hC := hterm (fun f => mrpSc R f) (fun f => by nlinarith [Nat.zero_le (mrpC R f*(5^(R.nf f)+R.Df f))])
  rw [Finset.sum_range_succ] at hA hB hC
  have hnt := mrp_ntSize_le (R.nf j) R.L
  have hscj : mrpSc R j ≤ Wt := by simp only [mrpSc] at hC ⊢; omega
  have hD5 : ∏ f ∈ Finset.range j, 5^(R.nf f) ≤ 5^(∑ f ∈ Finset.range F, R.nf f) := mrp_prod_le _ (by omega)
  have hD5' : (∏ f ∈ Finset.range j, 5^(R.nf f))*5^(R.nf j) ≤ 5^(∑ f ∈ Finset.range F, R.nf f) := by
    rw [← Finset.prod_range_succ]; exact mrp_prod_le _ (by omega)
  have hpw : ((5^(∑ f ∈ Finset.range F, R.nf f) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)) hS5
  have hnle : R.nf j ≤ ∑ f ∈ Finset.range F, R.nf f :=
    Finset.single_le_sum (f := R.nf) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  have hw5 : ((5^(R.nf j+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : R.nf j+1 ≤ (∑ f ∈ Finset.range F, R.nf f)+1)) hS5
  have hdinj := mrp_din_eq hc hj
  have hDj := hDle j hj
  have hnn : 1 ≤ 5^(R.nf j) := Nat.one_le_pow _ _ (by norm_num)
  have nat_le : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hc1 : mrpC R j ≤ mrpC R j*5^(R.nf j) := Nat.le_mul_of_pos_right _ hnn
  have hscdef : mrpSc R j = (R.nf j+2)^2+4*(R.nf j+R.L+4)+16 := rfl
  have hDD := Nat.mul_le_mul hdb hDj
  have hst := mrp_dims_step A hS hd hRho hNt hZ (σ := σ) (r := r) (F := F) (L := R.L) (sm := sm) (kt := kt)
    (u := R.us+j*m3ctxW R.L) (j := j) (n := R.nf j) (h := R.hf j) (cat := mrpC R j)
    (A0 := ∑ f ∈ Finset.range j, mrpC R f*5^(R.nf f)) (B0 := ∑ f ∈ Finset.range j, R.Df f*mrpC R f)
    (C0 := ∑ f ∈ Finset.range j, mrpSc R f) (D0 := D) (Z0 := Z) (Dn := R.Df j) (T := mrpDimsT (R.nf j) R.L)
    (ρv := fun d => (R.μ0 (R.us+j*m3ctxW R.L+11+d)).toNat)
    (by beta_reduce; exact hdinj)
    hI.g16 hI.g24 hI.g29 hI.g30 g40 hI.g41 hI.g48 hI.g49 hI.g50 hd' hz hz01
    (mrp_rhoCtx hc hj hI.lv (fun z h1 h2 => hI.m1 z (Or.inl (by omega)) (Or.inl (by omega))))
    (by rw [hI.m1 _ (Or.inl (by omega)) (Or.inl (by omega))]; exact (Int.toNat_of_nonneg (hcnn j hj)).symm)
    hj hsm (by have := hnt; have := hscj; unfold mrpSc at this; omega) hu (hc.hn j hj)
    (fun d hd => hc.ρn j hj d hd) hw5 hDj (nat_le _ (by omega)) (nat_le _ (by omega))
    (nat_le _ (by omega)) (nat_le _ (by omega))
    (le_trans (by exact_mod_cast le_trans hDD hD5') hpw)
    (le_trans (by exact_mod_cast le_trans hdb hD5) hpw) le_rfl
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p41, p48, p49, p50, p52, p51, pmem, hr, c1, c2, c3, c4⟩
  refine ⟨by rw [l 40 (by omega), g40], MrpInv.step hI hj hsm hz01 hzi hdb hdp hDj l p41 p48 p49 p50 p52 p51 pmem hr c1 c2 c3 c4⟩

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
# H2 / Q3, marg `run` `pre`: block `dims`, the loop and the epilogue (register form)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrp_dimsT_le (n L : ℕ) : mrpDimsT n L+8 ≤ 60*h2Q3MScr n L := by
  unfold mrpDimsT h2Q3MScr; nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- The block `dims`, in terms of the context reader `R`. -/
theorem mrp_dims_R (A : H2Q3MAddr) (hS : Std lim)
    (hd : d+1 < lim.depth) (hRho : P[A.run+2]? = some h2q3m3Rho)
    (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4))) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {R : PaP} {live : Set ℤ} {F rr sm kt : ℕ} {σ : State}
    (hc : M3PaCtx R live F) (hcnn : ∀ f < F, 0 ≤ R.μ0 (R.us+f*m3ctxW R.L+5))
    (hDle : ∀ f < F, R.Df f ≤ 5^(R.nf f)) (hrr : rr+3 ≤ sm) (hsm : sm+8*F ≤ kt)
    (hus : R.us+F*m3ctxW R.L ≤ rr)
    (hwsum : kt+∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) ≤ lim.space)
    (hS5 : ((5^((∑ f ∈ Finset.range F, R.nf f)+1) : ℕ) : ℤ) ≤ lim.word)
    (hσm : σ.mem = R.μ0) (g3 : σ.loc 3 = R.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = R.L)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f ∈ Finset.range F, mrpSc R f)+100) fun σ' r' =>
      (∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 31 = ((∏ f ∈ Finset.range F, R.Df f : ℕ) : ℤ) ∧
      σ'.mem rr = ((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ) : ℤ) ∧
      σ'.mem (rr+1) = ((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ) : ℤ) ∧
      σ'.mem (rr+2) = ((∑ f ∈ Finset.range F, mrpSc R f : ℕ) : ℤ) ∧
      (∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*F ≤ y) →
        (y < kt ∨ kt+∑ f ∈ Finset.range F, mrpSc R f ≤ y) → σ'.mem y = R.μ0 y) ∧
      (∀ f < F, σ'.mem (sm+f) = (R.Df f : ℕ) ∧ σ'.mem (sm+2*F+f) = (R.Df f : ℕ) ∧
        σ'.mem (sm+3*F+3*f+1) = (mrpC R f : ℕ) ∧ σ'.mem (sm+6*F+2*f+1) = ((5^(R.nf f) : ℕ) : ℤ)) ∧
      live ⊆ r' ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ ((rr+1 : ℕ) : ℤ) ∈ r' ∧ ((rr+2 : ℕ) : ℤ) ∈ r' ∧
      (∀ f < F, ((sm+f : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+f : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*F+3*f+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*f+1 : ℕ) : ℤ) ∈ r') := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) hspw
  rw [mrp_dims_eq]
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkSetV (R.us : ℤ) (by simp [Expr.val, g3]) (by simp [Expr.Safe, g3, abs_le] <;> omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost] <;> omega) ?_
  have hsumb : ∑ j ∈ Finset.range F, ((v 16).cost+mrpDimsT (R.nf j) R.L+7)+(v 16).cost+5 ≤
      60*(∑ f ∈ Finset.range F, mrpSc R f)+6 := by
    simp only [Expr.cost, Finset.mul_sum]
    have := Finset.sum_le_sum (s := Finset.range F) (f := fun j => 1+mrpDimsT (R.nf j) R.L+7)
      (g := fun j => 60*mrpSc R j) (fun j _ => by have := mrp_dimsT_le (R.nf j) R.L; unfold mrpSc; omega)
    omega
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = ∑ j ∈ Finset.range F, ((v 16).cost+mrpDimsT (R.nf j) R.L+7)+(v 16).cost+5 :=
    ⟨_, rfl⟩
  have hsumb' : T1 ≤ 60*(∑ f ∈ Finset.range F, mrpSc R f)+6 := hT1 ▸ hsumb
  refine IEnds.seq (Q₁ := fun σ' r' => MrpInv R live F rr sm kt σ F σ' r') T1
    (H2QS.IEnds.forSum (lim := lim) (P := P) (d := d) (fun j σ' r' => MrpInv R live F rr sm kt σ j σ' r') F
      (fun j => mrpDimsT (R.nf j) R.L) ?_ ?_ ?_ ?_ hFw hT1.ge) ?_ (by simp [Expr.cost]; omega)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp [Function.update_apply, show i ≠ 48 by omega, show i ≠ 49 by omega, show i ≠ 50 by omega,
        show i ≠ 51 by omega, show i ≠ 52 by omega, show i ≠ 41 by omega, show i ≠ 40 by omega]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g16]
    · simp [Function.update_apply, g24]
    · simp [Function.update_apply, g26]
    · simp [Function.update_apply, g29]
    · simp [Function.update_apply, g30]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · exact ⟨0, 1, by simp [Function.update_apply], by simp [Function.update_apply], Or.inl rfl,
        by simp, by simp, by simp⟩
    · intro y _ _; simp [hσm]
    · intro f hf; omega
    · exact Set.Subset.rfl
    · intro f hf; omega
  · intro j σ1 r1 hj hl hI
    exact mrp_dims_round A hS hd hRho hNt hZ hc hcnn hDle (by omega) (by omega) hwsum hS5 hj hI hl
  · intro σ1 r1 _ hI; exact hI
  · intro j σ1 r1 hj hl hI
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, hI.g16, abs_le]
    · simp [Expr.val, hI.g16]
  intro σ1 r1 hI
  obtain ⟨Z, D, hz, hd', hz01, hzi, hdb, hdp⟩ := hI.fl
  have nat_le : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  set Wt := ∑ f ∈ Finset.range F, (mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) with hWt
  have hterm : ∀ g : ℕ → ℕ, (∀ f, g f ≤ mrpC R f*(5^(R.nf f)+R.Df f)+mrpSc R f) →
      ∑ f ∈ Finset.range F, g f ≤ Wt := fun g hg => mrp_partial g _ hg le_rfl
  have hA := hterm (fun f => mrpC R f*5^(R.nf f)) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*R.Df f)])
  have hB := hterm (fun f => R.Df f*mrpC R f) (fun f => by nlinarith [Nat.zero_le (mrpSc R f), Nat.zero_le (mrpC R f*5^(R.nf f))])
  have hC := hterm (fun f => mrpSc R f) (fun f => by nlinarith [Nat.zero_le (mrpC R f*(5^(R.nf f)+R.Df f))])
  have hrrsp : rr+3 ≤ lim.space := by omega
  have hsub := hI.lv
  have hAw := nat_le _ (by omega : ∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) ≤ lim.space)
  have hBw := nat_le _ (by omega : ∑ f ∈ Finset.range F, R.Df f*mrpC R f ≤ lim.space)
  have hCw := nat_le _ (by omega : ∑ f ∈ Finset.range F, mrpSc R f ≤ lim.space)
  refine IEnds.ngkStoreV rr (((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26]) (by simp [Expr.val, hI.g48]) (by simp [Expr.Safe, hI.g26, abs_le] <;> omega)
    (by simp [Expr.Safe]) (by omega) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkStoreV (rr+1) (((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26, Function.update_apply]) (by simp [Expr.val, hI.g49])
    (by simp [Expr.Safe, hI.g26, abs_le] <;> omega) (by simp [Expr.Safe]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.ngkStoreV (rr+2) (((∑ f ∈ Finset.range F, mrpSc R f : ℕ)) : ℤ)
    (by simp [Expr.val, hI.g26, Function.update_apply]) (by simp [Expr.val, hI.g50])
    (by simp [Expr.Safe, hI.g26, abs_le] <;> omega) (by simp [Expr.Safe]) (by omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.mono (mrp_ite31 (F := F) (Df := R.Df) (Z := Z) (D := D) hS (by simpa using hz)
    (by simpa using hd') hz01 hzi hdp (le_refl 60)) ?_ ?_
  · simp [Expr.cost, Cond.cost]; omega
  rintro σ' r' ⟨rfl, rfl⟩
  have hs : ∀ y, y ≠ rr → y ≠ rr+1 → y ≠ rr+2 → (Function.update (Function.update (Function.update σ1.mem rr
      ((∑ f ∈ Finset.range F, mrpC R f*5^(R.nf f) : ℕ) : ℤ)) (rr+1) ((∑ f ∈ Finset.range F, R.Df f*mrpC R f : ℕ) : ℤ))
      (rr+2) ((∑ f ∈ Finset.range F, mrpSc R f : ℕ) : ℤ)) y = σ1.mem y := by
    intro y h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [Function.update_apply, show i ≠ 31 by omega, hI.o i hi]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y h1 h2 h3
    simp only []
    rw [hs y (by omega) (by omega) (by omega)]
    exact hI.m1 y h2 h3
  · intro f hf
    obtain ⟨e1, e2, e3, e4⟩ := hI.m2 f hf
    simp only []
    rw [hs _ (by omega) (by omega) (by omega), hs _ (by omega) (by omega) (by omega),
      hs _ (by omega) (by omega) (by omega), hs _ (by omega) (by omega) (by omega)]
    exact ⟨e1, e2, e3, e4⟩
  · exact hI.lv.trans (fun z hz => by simp [hz])
  · simp
  · simp
  · simp
  · intro f hf
    obtain ⟨e1, e2, e3, e4⟩ := hI.lv2 f hf
    have up : ∀ {z : ℤ}, z ∈ r1 → z ∈ insert (((rr+2 : ℕ)) : ℤ) (insert (((rr+1 : ℕ)) : ℤ) (insert ((rr : ℕ) : ℤ) r1)) :=
      fun h => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ h))
    exact ⟨up e1, up e2, up e3, up e4⟩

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
# H2 / Q3, marg `run` `pre`: block `dims`, the family form

POST SHAPE of `dims` (`mrp_dims`): from registers `3 us, 16 F, 24 L, 26 rr, 29 sm, 30 kt` and
`σ.mem = mem`, `live ⊆ r`:
* registers `< 31`, `31 < i < 39` and `> 52` unchanged, `loc 31 = ∏ f, din f` (`h2Q3MDin`);
* memory: `rr = Σ cat·5^n`, `rr+1 = Σ din·cat`, `rr+2 = Σ h2Q3MScr n L`
  (`cat f = |catalog (uact f).j|`); per unit `f`: `sm+f` and `sm+2F+f` hold `din f`, `sm+3F+3f+1`
  holds `cat f`, `sm+6F+2f+1` holds `5^n f`; everything outside `[rr,rr+3) ∪ [sm,sm+8F) ∪
  [kt, kt+Σ scr)` is unchanged; live: `live ⊆ r'`, and the cells above are live.
Cost `60·Σ_f h2Q3MScr n_f L + 100`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls} {mem : ℕ → ℤ}
  {live : Set ℤ} {us top : ℕ}

/-- The catalog size of a unit. -/
def mrpCat (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (f : Fin F) : ℕ :=
  ((fam.U f).catalog (fam.uact pol cl f).j).length

theorem mrp_cat_cell (hU : H2Q3MUnits fam pol cl mem live us top) (f : Fin F) :
    mem (us+f.val*m3ctxW fam.L+5) = ((mrpCat fam pol cl f : ℕ) : ℤ) := by
  obtain ⟨catJ, catL, hcseg, hcin, -⟩ := (hU f).1
  have := hcseg 5 (by simp [h2Q3SCtxWords])
  rw [← m3ctxW_eq]
  simpa [h2Q3SCtxWords, mrpCat] using this

theorem mrp_din_le (cl : fam.Cls) (f : Fin F) : h2Q3MDin fam cl f ≤ 5^((fam.U f).n) := by
  unfold h2Q3MDin h2Q3MProf
  calc _ ≤ (allWords (fam.U f).n).length := List.length_filter_le _ _
    _ = _ := length_allWords _

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- **dims**: the block `h2q3mrDims`, from the unit contexts. -/
theorem mrp_dims (A : H2Q3MAddr) (hS : Std lim) (hd : d+1 < lim.depth)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero) {rr sm kt : ℕ} {σ : State}
    (hU : H2Q3MUnits fam pol cl mem live us top) (hF : 1 ≤ F) (htop : top ≤ rr)
    (hrr : rr+3 ≤ sm) (hsm : sm+8*F ≤ kt)
    (hwsum : kt+∑ f, (mrpCat fam pol cl f*(5^((fam.U f).n)+h2Q3MDin fam cl f)+
      h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (hS5 : ((5^((∑ f, (fam.U f).n)+1) : ℕ) : ℤ) ≤ lim.word)
    (hσm : σ.mem = mem) (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f, h2Q3MScr (fam.U f).n fam.L)+100) fun σ' r' =>
      (∀ i, (i < 31 ∨ (31 < i ∧ i < 39) ∨ 52 < i) → σ'.loc i = σ.loc i) ∧
      σ'.loc 31 = ((∏ f, h2Q3MDin fam cl f : ℕ) : ℤ) ∧
      σ'.mem rr = ((∑ f, mrpCat fam pol cl f*5^((fam.U f).n) : ℕ) : ℤ) ∧
      σ'.mem (rr+1) = ((∑ f, h2Q3MDin fam cl f*mrpCat fam pol cl f : ℕ) : ℤ) ∧
      σ'.mem (rr+2) = ((∑ f, h2Q3MScr (fam.U f).n fam.L : ℕ) : ℤ) ∧
      (∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*F ≤ y) →
        (y < kt ∨ kt+∑ f, h2Q3MScr (fam.U f).n fam.L ≤ y) → σ'.mem y = mem y) ∧
      (∀ f : Fin F, σ'.mem (sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧
        σ'.mem (sm+2*F+f.val) = (h2Q3MDin fam cl f : ℕ) ∧
        σ'.mem (sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
        σ'.mem (sm+6*F+2*f.val+1) = ((5^((fam.U f).n) : ℕ) : ℤ)) ∧
      live ⊆ r' ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ ((rr+1 : ℕ) : ℤ) ∈ r' ∧ ((rr+2 : ℕ) : ℤ) ∈ r' ∧
      (∀ f : Fin F, ((sm+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+2*F+f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ r') := by
  have hcx := m3fam_ctx hU (ws := kt) (by omega)
  have hn : ∀ f : Fin F, (m3R fam mem us kt).nf f.val = (fam.U f).n := fun f => m3fam_nf hU f.val f.isLt
  have hD : ∀ f : Fin F, (m3R fam mem us kt).Df f.val = h2Q3MDin fam cl f := fun f => m3fam_Df hU f.val f.isLt
  have hC : ∀ f : Fin F, mrpC (m3R fam mem us kt) f.val = mrpCat fam pol cl f := fun f => by
    unfold mrpC; simp only [m3R]; rw [mrp_cat_cell hU f]; simp
  have hSc : ∀ f : Fin F, mrpSc (m3R fam mem us kt) f.val = h2Q3MScr (fam.U f).n fam.L := fun f => by
    unfold mrpSc; rw [hn f]; rfl
  have hlast : us+F*m3ctxW fam.L ≤ rr := by
    have hF' : F-1 < F := by omega
    have := (m3fam_rd hU (F-1) hF').top_
    have hLL : (fam.U ⟨F-1, hF'⟩).L = fam.L := fam.hL _
    rw [hLL, m3ctxW_eq] at this
    have e : F*m3ctxW fam.L = (F-1)*m3ctxW fam.L+m3ctxW fam.L := by
      rw [← Nat.succ_mul]; congr 1; omega
    omega
  have hst := mrp_dims_R A hS hd hRho hNt hZ (R := m3R fam mem us kt) (rr := rr) (sm := sm) (kt := kt)
    hcx (fun f hf => by
      have := mrp_cat_cell hU ⟨f, hf⟩
      show 0 ≤ mem (us+f*m3ctxW fam.L+5)
      rw [this]; positivity)
    (fun f hf => by
      have := mrp_din_le cl ⟨f, hf⟩
      rw [← hD ⟨f, hf⟩, ← hn ⟨f, hf⟩] at this; exact this)
    hrr hsm hlast (by
      rw [Finset.sum_range]
      convert hwsum using 3 with f
      rw [hC f, hn f, hD f, hSc f]) (by
      rw [Finset.sum_range]; simpa [hn] using hS5) (σ := σ) (by rw [hσm]; rfl) g3 g16 g24 g26 g29 g30
  have eA : ∑ f ∈ Finset.range F, mrpC (m3R fam mem us kt) f*5^((m3R fam mem us kt).nf f) =
      ∑ f, mrpCat fam pol cl f*5^((fam.U f).n) := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hC f, hn f])
  have eB : ∑ f ∈ Finset.range F, (m3R fam mem us kt).Df f*mrpC (m3R fam mem us kt) f =
      ∑ f, h2Q3MDin fam cl f*mrpCat fam pol cl f := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hC f, hD f])
  have eC : ∑ f ∈ Finset.range F, mrpSc (m3R fam mem us kt) f = ∑ f, h2Q3MScr (fam.U f).n fam.L := by
    rw [Finset.sum_range]; exact Finset.sum_congr rfl (fun f _ => by rw [hSc f])
  have eP : ∏ f ∈ Finset.range F, (m3R fam mem us kt).Df f = ∏ f, h2Q3MDin fam cl f := by
    rw [Finset.prod_range]; exact Finset.prod_congr rfl (fun f _ => by rw [hD f])
  rw [eC] at hst
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p31, pA, pB, pC, pm, p2, lv, c0, c1, c2, c3⟩
  rw [eA] at pA
  rw [eB] at pB
  rw [eP] at p31
  refine ⟨l, p31, pA, pB, pC, ?_, ?_, lv, c0, c1, c2, ?_⟩
  · intro y h1 h2 h3; rw [pm y h1 h2 h3]; exact hσm ▸ rfl
  · intro f
    obtain ⟨e1, e2, e3, e4⟩ := p2 f.val f.isLt
    rw [hD f] at e1 e2; rw [hC f] at e3; rw [hn f] at e4
    exact ⟨e1, e2, e3, e4⟩
  · intro f; exact c3 f.val f.isLt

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
# H2 / Q3, marg `run` `pre`: block `units` (corrected product), definitions and frame lemmas

The block `mrpUnits` here computes the product after the loop, only when no `dout` is `0`.
Replacement text for `h2q3mrUnits` in MargRunFmt (the loop line `.ite (.lt (v 44) (k 1)) ...`
becomes `.ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip`, and the epilogue is the `.ite` below):
see `mrpUnits`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The round of the `units` loop (the body of `for 40`). -/
def mrpUnitsBody (A : H2Q3MAddr) : Stmt :=
    .set 47 (M (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 1)) ;;
    .set 48 (M (v 29 +' k 6 *' v 16 +' k 2 *' v 40 +' k 1)) ;;
    .set 49 (M (v 29 +' v 40)) ;; .set 50 (M (v 25 +' v 40)) ;;
    .call A.keyTab [v 41, v 50, v 42, v 33] 44 ;;
    .store (v 29 +' v 16 +' v 40) (v 44) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40) (v 43) ;;
    .store (v 29 +' k 3 *' v 16 +' k 3 *' v 40 +' k 2) (v 44) ;;
    .store (v 29 +' k 6 *' v 16 +' k 2 *' v 40) (v 42) ;;
    .call A.umap [v 41, v 42, v 43, v 33] 39 ;;
    .ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip ;;
    .set 42 (v 42 +' v 47 *' v 48) ;; .set 43 (v 43 +' v 49 *' v 47) ;;
    .set 41 (v 41 +' (k 14 +' k 3 *' v 24))

/-- UNITS, corrected: `OUT = ∏ dout` is formed after the loop, only if no `dout` is `0`. -/
def mrpUnits (A : H2Q3MAddr) : Stmt :=
  .set 41 (v 3) ;; .set 42 (v 30) ;; .set 43 (v 32) ;; .set 45 (k 1) ;; .set 46 (k 0) ;;
  Stmt.for 40 (v 16) (mrpUnitsBody A) ;;
  .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
    (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))

section

variable {U : UnitSpec}

theorem mru_slots_len (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) :
    (h2Q3MSlots U Ac ρ S).length ≤ (U.catalog Ac.j).length*5^U.n := by
  classical
  unfold h2Q3MSlots
  rw [List.length_flatMap]
  have h1 : ∀ p : Fin (U.catalog Ac.j).length,
      ((((allWords U.n).filter fun γ => ∃ ω ∈ S p, Ac.KeyFits ρ p ω (γ, Ac.canonKey ρ)).map
        fun γ => (p.val, h2Q3WordCode γ))).length ≤ 5^U.n := fun p => by
    rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by rw [length_allWords])
  calc _ ≤ ((List.finRange (U.catalog Ac.j).length).map fun _ => 5^U.n).sum := by
        apply List.sum_le_sum
        intro p hp
        exact h1 p
    _ = _ := by simp

theorem mru_pw_le (n L : ℕ) : 5^n ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : 5^n ≤ 2^(14*n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have h2 : 2^(14*n) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  calc 5^n ≤ 2^(14*n+10) := le_trans h1 h2
    _ = 1*2^(14*n+10) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h3

theorem mru_prof_le (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) : (h2Q3MProf U ρ).length ≤ 5^U.n := by
  unfold h2Q3MProf
  calc _ ≤ (allWords U.n).length := List.length_filter_le _ _
    _ = _ := length_allWords _

/-- The tables of one unit: slot table at `kt`, map table at `um`, in memory `μ`, live in `r`. -/
def MruTabs (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) (μ : ℕ → ℤ)
    (r : Set ℤ) (kt um : ℕ) : Prop :=
  H2Q3MKeyTab U Ac ρ S μ kt ∧
  H2Q3SIn r 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
  (∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
    μ (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p) ∧
  H2Q3SIn r 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
    ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length)

theorem mru_kt_frame {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {μ μ' : ℕ → ℤ} {kt : ℕ}
    (h : H2Q3MKeyTab U Ac ρ S μ kt)
    (hk : ∀ y, kt ≤ y → y < kt+(U.catalog Ac.j).length*5^U.n → μ' y = μ y) :
    H2Q3MKeyTab U Ac ρ S μ' kt := by
  intro p γ
  have hc := h2q3m5_code_lt γ
  have hp : p.val < (U.catalog Ac.j).length := p.isLt
  have : p.val*5^U.n+h2Q3WordCode γ < (U.catalog Ac.j).length*5^U.n := by nlinarith
  rw [hk _ (by omega) (by omega)]; exact h p γ

theorem MruTabs.frame {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {kt um : ℕ} (h : MruTabs U Ac ρ S μ r kt um) (hr : r ⊆ r')
    (hk : ∀ y, kt ≤ y → y < kt+(U.catalog Ac.j).length*5^U.n → μ' y = μ y)
    (hu : ∀ y, um ≤ y → y < um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length → μ' y = μ y) :
    MruTabs U Ac ρ S μ' r' kt um := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun p γ => ?_, h2q3s7c_in_mono h2 hr le_rfl, fun i p => ?_, h2q3s7c_in_mono h4 hr le_rfl⟩
  · have hc := h2q3m5_code_lt γ
    have hp : p.val < (U.catalog Ac.j).length := p.isLt
    have : p.val*5^U.n+h2Q3WordCode γ < (U.catalog Ac.j).length*5^U.n := by nlinarith
    rw [hk _ (by omega) (by omega)]; exact h1 p γ
  · have hi := i.isLt
    have hp : p.val < (U.catalog Ac.j).length := p.isLt
    have : i.val*(U.catalog Ac.j).length+p.val < (h2Q3MProf U ρ).length*(U.catalog Ac.j).length := by
      nlinarith
    rw [hu _ (by omega) (by omega)]; exact h3 i p

/-- The sample data of a unit persists when memory below `top` is unchanged. -/
theorem mru_smpAt_frame {Ac : UnitAct U} {S : Ac.Sample} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {sb top top' : ℕ}
    (h : H2Q3MSmpAt U Ac S μ r sb top) (hSame : ∀ z < top, μ' z = μ z) (hr : r ⊆ r')
    (ht : top ≤ top') : H2Q3MSmpAt U Ac S μ' r' sb top' := by
  obtain ⟨i1, i2⟩ := h
  refine ⟨h2q3s7c_in_mono i1 hr ht, fun p => ?_⟩
  obtain ⟨ptr, s1, s2, i3⟩ := i2 p
  have b1 := i1.2.1
  have b3 := i3.2.1
  have hp : p.val < (U.catalog Ac.j).length := p.isLt
  refine ⟨ptr, s1.congr fun i hi => hSame _ ?_, s2.congr fun i hi => hSame _ ?_,
    h2q3s7c_in_mono i3 hr ht⟩
  · simp at hi; omega
  · simp at hi; omega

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
# H2 / Q3, marg `run` `pre`: block `units`, the zero flag and the product loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The load of a register-computed address. -/
theorem mru_ld {σ : State} {e : Expr} {a : ℕ} (h : e.val σ = (a : ℤ)) : (M e).val σ = σ.mem a := by
  simp only [Expr.val, h]; rw [Int.toNat_natCast]

/-- The zero flag of a round. -/
theorem mru_ite46 {σ : State} {r : Set ℤ} {T Z0 x : ℕ} (hS : Std lim)
    (g44 : σ.loc 44 = x) (g46 : σ.loc 46 = Z0) (hZ01 : Z0 = 0 ∨ Z0 = 1) (hx : (x : ℤ) ≤ lim.word)
    (hT : 20 ≤ T) :
    IEnds lim P d (.ite (.lt (v 44) (k 1)) (.set 46 (k 1)) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 46 (((if x = 0 then 1 else Z0 : ℕ)) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g44, abs_le]; omega)
    (condReads_reg (a := v 44) (b := k 1) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hc
    have hc' : x = 0 := by simp [Cond.Holds, Expr.val, Op.eval, g44] at hc; omega
    refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]; omega) ⟨?_, rfl⟩
    simp [hc']
  · intro hc
    have hc' : x ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, g44] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [hc', ite_false]
    rcases σ with ⟨l, m⟩
    simp only at g46 ⊢
    congr 1
    funext i
    by_cases h : i = 46
    · subst h; simp [g46]
    · simp [Function.update_apply, h]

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
# H2 / Q3, marg `run` `pre`: block `units`, one round (unit `j`)

Round shape (`mru_round`): registers `16 F, 24 L, 25 sbt, 29 sm, 33 sc, 40 j, 41 u, 42 kt_j, 43 um_j,
46 Z`; loads `sm+3F+3j+1 = cat`, `sm+6F+2j+1 = 5^n`, `sm+j = din`, `sbt+j = sb`. Writes the slot table
at `[kt_j, kt_j+cat·5^n)`, the map at `[um_j, um_j+din·cat)`, scratch `[sc, sc+scr)`, and
`sm+F+j = dout`, `sm+3F+3j = um_j`, `sm+3F+3j+2 = dout`, `sm+6F+2j = kt_j`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
/-- One round of the `units` loop. -/
theorem mru_round (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {S : Ac.Sample} {σ : State} {r : Set ℤ}
    {F j sm sbt sc u top ktj umj Z sb T : ℕ}
    (hword : ((h2Q3SUnitWord U.n U.L : ℕ) : ℤ) ≤ lim.word)
    (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = U.L) (g25 : σ.loc 25 = sbt) (g29 : σ.loc 29 = sm)
    (g33 : σ.loc 33 = sc) (g40 : σ.loc 40 = j) (g41 : σ.loc 41 = u) (g42 : σ.loc 42 = ktj)
    (g43 : σ.loc 43 = umj) (g46 : σ.loc 46 = Z) (hZ01 : Z = 0 ∨ Z = 1)
    (m47 : σ.mem (sm+3*F+3*j+1) = ((U.catalog Ac.j).length : ℕ))
    (m48 : σ.mem (sm+6*F+2*j+1) = ((5^U.n : ℕ) : ℤ))
    (m49 : σ.mem (sm+j) = ((h2Q3MProf U ρ).length : ℕ))
    (m50 : σ.mem (sbt+j) = (sb : ℤ))
    (L47 : ((sm+3*F+3*j+1 : ℕ) : ℤ) ∈ r) (L48 : ((sm+6*F+2*j+1 : ℕ) : ℤ) ∈ r)
    (L49 : ((sm+j : ℕ) : ℤ) ∈ r) (L50 : ((sbt+j : ℕ) : ℤ) ∈ r)
    (hctx : H2Q3SCtxAt U Ac ρ σ.mem r u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hsmp : H2Q3MSmpAt U Ac S σ.mem r sb top)
    (hj : j < F) (htop : top ≤ sm) (hsm : sm+8*F ≤ ktj)
    (hk : ktj+(U.catalog Ac.j).length*5^U.n ≤ umj)
    (hu : umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ sc)
    (hws : sc+h2Q3MScr U.n U.L ≤ lim.space) (hsbt : sbt+j < lim.space)
    (hT : c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n))+
      c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1)))+600 ≤ T) :
    IEnds lim P d (mrpUnitsBody A) σ r T fun σ' r' =>
      (∀ i, i ≠ 39 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 →
        i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 41 = ((u+(14+3*U.L) : ℕ) : ℤ) ∧
      σ'.loc 42 = ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) ∧
      σ'.loc 43 = ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) ∧
      σ'.loc 46 = ((if (h2Q3MSlots U Ac ρ S).length = 0 then 1 else Z : ℕ) : ℤ) ∧
      SameOn (fun y => (y < ktj ∨ ktj+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
        (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
        (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) ∧ y ≠ sm+F+j ∧ y ≠ sm+3*F+3*j ∧
        y ≠ sm+3*F+3*j+2 ∧ y ≠ sm+6*F+2*j) σ.mem σ'.mem ∧
      σ'.mem (sm+F+j) = ((h2Q3MSlots U Ac ρ S).length : ℕ) ∧ σ'.mem (sm+3*F+3*j) = (umj : ℤ) ∧
      σ'.mem (sm+3*F+3*j+2) = ((h2Q3MSlots U Ac ρ S).length : ℕ) ∧
      σ'.mem (sm+6*F+2*j) = (ktj : ℤ) ∧ r ⊆ r' ∧
      ((sm+F+j : ℕ) : ℤ) ∈ r' ∧ ((sm+3*F+3*j : ℕ) : ℤ) ∈ r' ∧ ((sm+3*F+3*j+2 : ℕ) : ℤ) ∈ r' ∧
      ((sm+6*F+2*j : ℕ) : ℤ) ∈ r' ∧ MruTabs U Ac ρ S σ'.mem r' ktj umj := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hlim : H2Q3SUnitLim U lim (d+1) 2 := ⟨hS, by omega, hword⟩
  have hsbw : sb+2*(U.catalog Ac.j).length ≤ top := hsmp.1.2.1
  have hscr : 0 ≤ h2Q3MScr U.n U.L := Nat.zero_le _
  have hu41 : u+(14+3*U.L) ≤ top := by
    obtain ⟨cJ, cL, -, hin, -⟩ := hctx
    have := hin.2.1
    rw [m3ctxW_eq] at this; exact this
  generalize hK : c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+
    (∑ p : Ac.Pre, (S p).length)*2^U.n)) = K at hT
  generalize hK' : c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*
    ((U.catalog Ac.j).length+1))) = K' at hT
  unfold mrpUnitsBody
  have hcat1 : ((U.catalog Ac.j).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : (U.catalog Ac.j).length ≤ lim.space)) hspw
  have hkw : ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ktj+(U.catalog Ac.j).length*5^U.n ≤ lim.space)) hspw
  have huw : ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ lim.space)) hspw
  have hew : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have e47 : ((sm : ℤ)+3*F+3*j+1) = ((sm+3*F+3*j+1 : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV (((U.catalog Ac.j).length : ℕ) : ℤ)
    (by rw [mru_ld (a := sm+3*F+3*j+1) (by simp [Expr.val, Op.eval, g29, g16, g40]; try (push_cast; ring))]; exact m47)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L47]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((5^U.n : ℕ)) : ℤ)
    (by rw [mru_ld (a := sm+6*F+2*j+1) (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply]; try (push_cast; ring))]; exact m48)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L48]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((h2Q3MProf U ρ).length : ℕ) : ℤ)
    (by rw [mru_ld (a := sm+j) (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply]; try (push_cast; ring))]; exact m49)
    (by ngk_side [g29, g16, g40]) (by ngk_side [g29, g16, g40, L49]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (sb : ℤ)
    (by rw [mru_ld (a := sbt+j) (by simp [Expr.val, Op.eval, g25, g40, Function.update_apply]; try (push_cast; ring))]; exact m50)
    (by ngk_side [g25, g40]) (by ngk_side [g25, g40, L50]) (by simp [Expr.cost]; omega) ?_
  have hkt0 : top ≤ ktj := by omega
  have hkc : ktj+(U.catalog Ac.j).length*5^U.n ≤ sc := by omega
  refine IEnds.mrpCallThen (r := r) (p := A.keyTab) (x := 44)
    (hp := (hKT lim (d+1) U Ac ρ S σ.mem r u top sb ktj sc hlim hctx hbnd hsmp hkt0 hkc hws).mono
      (T' := K) (le_of_eq hK) (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> ngk_side [g41, g42, g33, g16, g24, g25, g29, g40]
  · simp [Expr.val, g41, g42, g33, Function.update_apply]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret μ1 r1 ⟨hret, hS1, hr1, hin1, hkt1⟩
  subst hret
  have hdo := mru_slots_len U Ac ρ S
  have hdow : (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ) ≤ lim.word :=
    hew _ (by have := Nat.mul_le_mul_left ((U.catalog Ac.j).length) (Nat.one_le_pow U.n 5 (by norm_num)); omega)
  have hsmF : sm+6*F+2*j+1 < lim.space := by omega
  refine IEnds.ngkStoreV (sm+F+j) (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g16, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j) (umj : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply, g43]) (by ngk_side [g29, g16, g40]) (by ngk_side [g43])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+3*F+3*j+2) (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply]) (by ngk_side [g29, g16, g40]) (by ngk_side [])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkStoreV (sm+6*F+2*j) (ktj : ℤ)
    (by simp [Expr.val, Op.eval, g29, g16, g40, Function.update_apply])
    (by simp [Expr.val, Function.update_apply, g42]) (by ngk_side [g29, g16, g40]) (by ngk_side [g42])
    (by omega) (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
    (by simp [Expr.cost]; omega) ?_
  set μ4 : ℕ → ℤ := Function.update (Function.update (Function.update (Function.update μ1 (sm+F+j)
    (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)) (sm+3*F+3*j) (umj : ℤ)) (sm+3*F+3*j+2)
    (((h2Q3MSlots U Ac ρ S).length : ℕ) : ℤ)) (sm+6*F+2*j) (ktj : ℤ) with hμ4
  set r4 : Set ℤ := insert ((sm+6*F+2*j : ℕ) : ℤ) (insert ((sm+3*F+3*j+2 : ℕ) : ℤ)
    (insert ((sm+3*F+3*j : ℕ) : ℤ) (insert ((sm+F+j : ℕ) : ℤ) r1))) with hr4
  have hμ4y : ∀ y, y ≠ sm+F+j → y ≠ sm+3*F+3*j → y ≠ sm+3*F+3*j+2 → y ≠ sm+6*F+2*j →
      μ4 y = μ1 y := by
    intro y h1 h2 h3 h4
    simp [hμ4, Function.update_apply, h1, h2, h3, h4]
  have hr14 : r1 ⊆ r4 := fun z hz => by simp [hr4, hz]
  have hlow : ∀ z, z < top → μ4 z = σ.mem z := by
    intro z hz
    rw [hμ4y z (by omega) (by omega) (by omega) (by omega)]
    exact hS1 z ⟨Or.inl (by omega), Or.inl (by omega)⟩
  have hctx4 : H2Q3SCtxAt U Ac ρ μ4 r4 u (ktj+(U.catalog Ac.j).length*5^U.n) :=
    nsr_ctxAt_frame hctx hlow (hr1.trans hr14) (by omega)
  have hkt4 : H2Q3MKeyTab U Ac ρ S μ4 ktj :=
    mru_kt_frame hkt1 (fun y h1 h2 => hμ4y y (by omega) (by omega) (by omega) (by omega))
  refine IEnds.mrpCallThen (r := r4) (p := A.umap) (x := 39)
    (hp := (hUM lim (d+1) U Ac ρ S μ4 r4 u (ktj+(U.catalog Ac.j).length*5^U.n) ktj umj sc hlim
      hctx4 hbnd hkt4 (h2q3s7c_in_mono hin1 hr14 le_rfl) (by omega) hu hws).mono
      (T' := K') (le_of_eq hK') (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> ngk_side [g41, g42, g43, g33, g16, g24, g25, g29, g40]
  · simp [Expr.val, g41, g42, g43, g33, Function.update_apply]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  rintro ret2 μ5 r5 ⟨hS5, hr5, hin5, hmap5⟩
  have hμ5y : ∀ y, (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) →
      (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) → μ5 y = μ4 y := fun y h1 h2 => hS5 y ⟨h1, h2⟩
  have hr45 : r4 ⊆ r5 := hr5
  refine IEnds.seq 20 (mru_ite46 (x := (h2Q3MSlots U Ac ρ S).length) hS
    (by simp [Function.update_apply]) (by simp [Function.update_apply, g46]) hZ01 hdow le_rfl) ?_ (by simp [Expr.cost]; omega)
  rintro σ6 r6 ⟨rfl, rfl⟩
  have hpw : ((5^U.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast mru_pw_le U.n U.L) hword
  have hcw : (((U.catalog Ac.j).length : ℕ) : ℤ) ≤ lim.word := hcat1
  have hdw : (((h2Q3MProf U ρ).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast mru_prof_le U ρ) hpw
  have eA2 : (((U.catalog Ac.j).length : ℤ) * (5:ℤ)^U.n) = (((U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) := by push_cast; ring
  have eB2 : (((h2Q3MProf U ρ).length : ℤ) * (((U.catalog Ac.j).length : ℕ) : ℤ)) = (((h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) := by push_cast; ring
  have eA : (((U.catalog Ac.j).length : ℤ) * ((5^U.n : ℕ) : ℤ)) =
      (((U.catalog Ac.j).length*5^U.n : ℕ) : ℤ) := by push_cast; ring
  have eB : (((h2Q3MProf U ρ).length : ℤ) * (((U.catalog Ac.j).length : ℕ) : ℤ)) =
      (((h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV ((ktj+(U.catalog Ac.j).length*5^U.n : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g42, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g42, Function.update_apply]; rw [eA2]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV ((umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g43, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g43, Function.update_apply]; rw [eB2]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetLV ((u+(14+3*U.L) : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g41, g24, Function.update_apply])
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, g41, g24, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; omega) ?_
  have hcell : ∀ y, (y < umj ∨ umj+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) →
      (y < sc ∨ sc+h2Q3MScr U.n U.L ≤ y) → μ5 y = μ4 y := hμ5y
  have n12 : sm+F+j ≠ sm+3*F+3*j := by omega
  have n13 : sm+F+j ≠ sm+3*F+3*j+2 := by omega
  have n14 : sm+F+j ≠ sm+6*F+2*j := by omega
  have n23 : sm+3*F+3*j ≠ sm+3*F+3*j+2 := by omega
  have n24 : sm+3*F+3*j ≠ sm+6*F+2*j := by omega
  have n34 : sm+3*F+3*j+2 ≠ sm+6*F+2*j := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h39 h41 h42 h43 h44 h46 h47 h48 h49 h50
    simp [Function.update_apply, h39, h41, h42, h43, h44, h46, h47, h48, h49, h50]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := hy
    show μ5 y = σ.mem y
    rw [hμ5y y k2 k3, hμ4y y k4 k5 k6 k7]
    exact hS1 y ⟨k1, k3⟩
  · show μ5 (sm+F+j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n12, n13, n14]
  · show μ5 (sm+3*F+3*j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n12.symm, n23, n24]
  · show μ5 (sm+3*F+3*j+2) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply, n13.symm, n23.symm, n34]
  · show μ5 (sm+6*F+2*j) = _
    rw [hμ5y _ (Or.inl (by omega)) (Or.inl (by omega)), hμ4]
    simp [Function.update_apply]
  · exact hr1.trans (hr14.trans hr45)
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · exact hr45 (by simp [hr4])
  · refine ⟨mru_kt_frame hkt1 (fun y h1 h2 => ?_), h2q3s7c_in_mono hin1 (hr14.trans hr45) le_rfl,
      hmap5, hin5⟩
    show μ5 y = μ1 y
    rw [hμ5y y (Or.inl (by omega)) (Or.inl (by omega)), hμ4y y (by omega) (by omega) (by omega) (by omega)]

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
# H2 / Q3, marg `run` `pre`: block `units`, family-level data and the loop invariant
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol)

/-- `ℕ`-indexed per-unit quantities (`0` out of range). -/
def mruCat (j : ℕ) : ℕ := if h : j < F then mrpCat fam pol cl ⟨j, h⟩ else 0
def mruPw (j : ℕ) : ℕ := if h : j < F then 5^(fam.U ⟨j, h⟩).n else 0
def mruDin (j : ℕ) : ℕ := if h : j < F then h2Q3MDin fam cl ⟨j, h⟩ else 0
def mruDout (j : ℕ) : ℕ := if h : j < F then h2Q3MDout fam pol smp cl ⟨j, h⟩ else 0
def mruScr (j : ℕ) : ℕ := if h : j < F then h2Q3MScr (fam.U ⟨j, h⟩).n fam.L else 0

def mruOff (g : ℕ → ℕ) (b j : ℕ) : ℕ := b+∑ i ∈ Finset.range j, g i

/-- The slot table of unit `j`: `kt₀ + Σ_{i<j} cat·5^n`. -/
def mruKt (kt₀ j : ℕ) : ℕ := mruOff (fun i => mruCat fam pol cl i*mruPw fam i) kt₀ j
/-- The map table of unit `j`: `um₀ + Σ_{i<j} din·cat`. -/
def mruUm (um₀ j : ℕ) : ℕ := mruOff (fun i => mruDin fam cl i*mruCat fam pol cl i) um₀ j

theorem mruCat_fin (f : Fin F) : mruCat fam pol cl f.val = mrpCat fam pol cl f := by
  simp [mruCat, f.isLt]
theorem mruPw_fin (f : Fin F) : mruPw fam f.val = 5^(fam.U f).n := by simp [mruPw, f.isLt]
theorem mruDin_fin (f : Fin F) : mruDin fam cl f.val = h2Q3MDin fam cl f := by simp [mruDin, f.isLt]
theorem mruDout_fin (f : Fin F) : mruDout fam pol cl smp f.val = h2Q3MDout fam pol smp cl f := by
  simp [mruDout, f.isLt]
theorem mruScr_fin (f : Fin F) : mruScr fam f.val = h2Q3MScr (fam.U f).n fam.L := by
  simp [mruScr, f.isLt]

end

theorem mruOff_succ (g : ℕ → ℕ) (b j : ℕ) : mruOff g b (j+1) = mruOff g b j+g j := by
  simp [mruOff, Finset.sum_range_succ]; ring

theorem mruOff_mono (g : ℕ → ℕ) (b : ℕ) {j k : ℕ} (h : j ≤ k) : mruOff g b j ≤ mruOff g b k := by
  unfold mruOff
  have := Finset.sum_le_sum_of_subset (f := g) (Finset.range_mono h)
  omega

/-- The static parameters of the block. -/
structure MruP where
  us : ℕ
  top : ℕ
  sbt : ℕ
  sm : ℕ
  kt0 : ℕ
  um0 : ℕ
  sc : ℕ
  SC : ℕ

section

variable {F : ℕ} (lim : Limits) (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls)
  (smp : fam.Smp pol) (X : MruP) (mem : ℕ → ℤ) (live : Set ℤ)

/-- The static hypotheses of the block. -/
structure MruCfg : Prop where
  hU : H2Q3MUnits fam pol cl mem live X.us X.top
  hSmp : ∀ f : Fin F, ∃ sb : ℕ, mem (X.sbt+f.val) = (sb : ℤ) ∧ ((X.sbt+f.val : ℕ) : ℤ) ∈ live ∧
    H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) mem live sb X.top
  hword : ∀ f, ((h2Q3SUnitWord (fam.U f).n (fam.U f).L : ℕ) : ℤ) ≤ lim.word
  hcat : ∀ f : Fin F, mem (X.sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
    ((X.sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ live
  hpw : ∀ f : Fin F, mem (X.sm+6*F+2*f.val+1) = ((5^(fam.U f).n : ℕ) : ℤ) ∧
    ((X.sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ live
  hdin : ∀ f : Fin F, mem (X.sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧ ((X.sm+f.val : ℕ) : ℤ) ∈ live
  top_sm : X.top ≤ X.sm
  us_top : X.us ≤ X.top
  sm_kt : X.sm+8*F ≤ X.kt0
  um_eq : X.um0 = mruKt fam pol cl X.kt0 F
  sc_eq : X.sc = mruUm fam pol cl X.um0 F
  SC_eq : X.SC = ∑ i ∈ Finset.range F, mruScr fam i
  sp : X.sc+X.SC ≤ lim.space
  sbt_top : X.sbt+F ≤ X.top

/-- The loop invariant of `units` after `j` rounds. -/
structure MruInv (σ0 : State) (j : ℕ) (σ : State) (r : Set ℤ) : Prop where
  o : ∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
    i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ.loc i = σ0.loc i
  g41 : σ.loc 41 = ((X.us+j*(14+3*fam.L) : ℕ) : ℤ)
  g42 : σ.loc 42 = ((mruKt fam pol cl X.kt0 j : ℕ) : ℤ)
  g43 : σ.loc 43 = ((mruUm fam pol cl X.um0 j : ℕ) : ℤ)
  fl : ∃ Z : ℕ, σ.loc 46 = Z ∧ (Z = 0 ∨ Z = 1) ∧ (Z = 0 ↔ ∀ f < j, 1 ≤ mruDout fam pol cl smp f)
  m1 : ∀ y, (y < X.kt0 ∨ mruKt fam pol cl X.kt0 j ≤ y) → (y < X.um0 ∨ mruUm fam pol cl X.um0 j ≤ y) →
    (y < X.sc ∨ X.sc+X.SC ≤ y) →
    (∀ f < j, y ≠ X.sm+F+f ∧ y ≠ X.sm+3*F+3*f ∧ y ≠ X.sm+3*F+3*f+2 ∧ y ≠ X.sm+6*F+2*f) →
    σ.mem y = mem y
  tb : ∀ f : Fin F, f.val < j →
    MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ.mem r
      (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
    σ.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
    σ.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
    σ.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
    σ.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
    ((X.sm+F+f.val : ℕ) : ℤ) ∈ r ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r ∧
    ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r
  lv : live ⊆ r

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
# H2 / Q3, marg `run` `pre`: block `units`, the loop step in family form
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The clock of one round of `units`. -/
def mruRoundT (c4 c5 : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample) : ℕ :=
  c4*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n))+
  c5*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1)))+600

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

theorem mru_le_off (g : ℕ → ℕ) (b j : ℕ) : b ≤ mruOff g b j := by unfold mruOff; omega

set_option maxHeartbeats 8000000 in
/-- One round of `units`, in family form. -/
theorem mru_step (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ0 σ : State} {r : Set ℤ} {j : ℕ} (hj : j < F)
    (g16 : σ0.loc 16 = F) (g24 : σ0.loc 24 = fam.L) (g25 : σ0.loc 25 = X.sbt)
    (g29 : σ0.loc 29 = X.sm) (g33 : σ0.loc 33 = X.sc) (g40 : σ.loc 40 = j)
    (hI : MruInv fam pol cl smp X mem live σ0 j σ r) :
    IEnds lim P d (mrpUnitsBody A) σ r
      (mruRoundT c4 c5 (fam.U ⟨j, hj⟩) (fam.uact pol cl ⟨j, hj⟩) (fam.clsρ cl ⟨j, hj⟩) (smp cl ⟨j, hj⟩))
      fun σ' r' => σ'.loc 40 = j ∧
        MruInv fam pol cl smp X mem live σ0 (j+1)
          { σ' with loc := Function.update σ'.loc 40 ((j : ℤ)+1) } r' := by
  have hspw := hS.space_le
  set f : Fin F := ⟨j, hj⟩ with hf
  obtain ⟨sb, m50', L50', hsmp0⟩ := cfg.hSmp f
  obtain ⟨Z, hZ, hZ01, hZi⟩ := hI.fl
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hktj0 : X.kt0 ≤ mruKt fam pol cl X.kt0 j := mru_le_off _ _ _
  have hktS : mruKt fam pol cl X.kt0 (j+1) =
      mruKt fam pol cl X.kt0 j+mruCat fam pol cl j*mruPw fam j := mruOff_succ _ _ _
  have humS : mruUm fam pol cl X.um0 (j+1) =
      mruUm fam pol cl X.um0 j+mruDin fam cl j*mruCat fam pol cl j := mruOff_succ _ _ _
  have hktF : mruKt fam pol cl X.kt0 (j+1) ≤ X.um0 := by
    rw [cfg.um_eq]; exact mruOff_mono _ _ (by omega)
  have humF : mruUm fam pol cl X.um0 (j+1) ≤ X.sc := by
    rw [cfg.sc_eq]; exact mruOff_mono _ _ (by omega)
  have humj0 : X.um0 ≤ mruUm fam pol cl X.um0 j := mru_le_off _ _ _
  have hscr : mruScr fam j ≤ X.SC := by
    rw [cfg.SC_eq]
    exact Finset.single_le_sum (f := fun i => mruScr fam i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hj)
  have eCat : mruCat fam pol cl j = ((fam.U f).catalog (fam.uact pol cl f).j).length :=
    mruCat_fin fam pol cl f
  have ePw : mruPw fam j = 5^(fam.U f).n := mruPw_fin fam f
  have eDin : mruDin fam cl j = (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length := mruDin_fin fam cl f
  have eDout : mruDout fam pol cl smp j = (h2Q3MSlots (fam.U f) (fam.uact pol cl f)
      (fam.clsρ cl f) (smp cl f)).length := mruDout_fin fam pol cl smp f
  have eScr : mruScr fam j = h2Q3MScr (fam.U f).n (fam.U f).L := by
    rw [show j = f.val from rfl, mruScr_fin, fam.hL f]
  have eL : (fam.U f).L = fam.L := fam.hL f
  have hlow : ∀ y, y < X.kt0 → (∀ f' < j, y ≠ X.sm+F+f' ∧ y ≠ X.sm+3*F+3*f' ∧
      y ≠ X.sm+3*F+3*f'+2 ∧ y ≠ X.sm+6*F+2*f') → σ.mem y = mem y := fun y h1 h2 =>
    hI.m1 y (Or.inl h1) (Or.inl (by omega)) (Or.inl (by omega)) h2
  have hsame : ∀ z, z < X.top → σ.mem z = mem z := fun z hz =>
    hlow z (by have := cfg.top_sm; have := cfg.sm_kt; omega)
      (fun f' hf' => ⟨by have := cfg.top_sm; omega, by have := cfg.top_sm; omega,
        by have := cfg.top_sm; omega, by have := cfg.top_sm; omega⟩)
  have hctx : H2Q3SCtxAt (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) σ.mem r
      (X.us+j*(14+3*fam.L)) X.top := by
    have h0 := (cfg.hU f).1
    rw [show X.us+f.val*h2Q3SCtxW fam.L = X.us+j*(14+3*fam.L) by rw [m3ctxW_eq]; rfl] at h0
    exact nsr_ctxAt_frame h0 hsame hI.lv le_rfl
  have hsmp : H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) σ.mem r sb X.top :=
    mru_smpAt_frame hsmp0 hsame hI.lv le_rfl
  have hm : ∀ y, y < X.kt0 → (∀ f' < j, y ≠ X.sm+F+f' ∧ y ≠ X.sm+3*F+3*f' ∧
      y ≠ X.sm+3*F+3*f'+2 ∧ y ≠ X.sm+6*F+2*f') → σ.mem y = mem y := hlow
  have hbt := cfg.sbt_top
  have hst := mru_round A hKT hUM hS hd (σ := σ) (r := r) (F := F) (j := j) (sm := X.sm)
    (sbt := X.sbt) (sc := X.sc) (u := X.us+j*(14+3*fam.L)) (top := X.top)
    (ktj := mruKt fam pol cl X.kt0 j) (umj := mruUm fam pol cl X.um0 j) (Z := Z) (sb := sb)
    (T := mruRoundT c4 c5 (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f))
    (cfg.hword f) (by rw [hI.o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16)
    (by rw [hI.o 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), g24, eL])
    (by rw [hI.o 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g25)
    (by rw [hI.o 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g29)
    (by rw [hI.o 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g33)
    g40 hI.g41 hI.g42 hI.g43 hZ hZ01
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hcat f).1)
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hpw f).1)
    (by rw [hm _ (by have := cfg.sm_kt; omega) (fun f' hf' => ⟨by omega, by omega, by omega, by omega⟩)]
        exact (cfg.hdin f).1)
    (by rw [hm _ (by have := cfg.sm_kt; have := cfg.top_sm; omega) (fun f' hf' => ⟨by have := cfg.top_sm; omega, by have := cfg.top_sm; omega, by have := cfg.top_sm; omega, by have := cfg.top_sm; omega⟩)]
        exact m50')
    (hI.lv (cfg.hcat f).2) (hI.lv (cfg.hpw f).2) (hI.lv (cfg.hdin f).2) (hI.lv L50')
    hctx (cfg.hU f).2 hsmp hj cfg.top_sm (by have := cfg.sm_kt; omega)
    (by have := hktS; rw [eCat, ePw] at this; omega)
    (by have := humS; rw [eCat, eDin] at this; omega)
    (by have := cfg.sp; rw [eScr] at hscr; omega) (by have := cfg.top_sm; have := cfg.sm_kt; have := cfg.sp; omega) le_rfl
  refine hst.mono le_rfl ?_
  rintro σ' r' ⟨l, p41, p42, p43, p46, pm, c1, c2, c3, c4', hr, k1, k2, k3, k4, tabs⟩
  have l40 : σ'.loc 40 = j := by
    rw [l 40 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]; exact g40
  refine ⟨l40, ?_⟩
  have hdw : (mruDout fam pol cl smp j) = (h2Q3MSlots (fam.U f) (fam.uact pol cl f)
      (fam.clsρ cl f) (smp cl f)).length := eDout
  have hr' : r ⊆ r' := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
    simp only [Function.update_apply, if_neg h40]
    rw [l i h39 h41 h42 h43 h44 h46 h47 h48 h49 h50]
    exact hI.o i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
  · simp only [Function.update_apply, if_neg (show (41:ℕ) ≠ 40 by decide)]
    rw [p41, eL]; congr 1; ring
  · simp only [Function.update_apply, if_neg (show (42:ℕ) ≠ 40 by decide)]
    rw [p42, hktS, eCat, ePw]
  · simp only [Function.update_apply, if_neg (show (43:ℕ) ≠ 40 by decide)]
    rw [p43, humS, eCat, eDin]
  · refine ⟨if (h2Q3MSlots (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f)).length = 0
      then 1 else Z, ?_, ?_, ?_⟩
    · simp only [Function.update_apply, if_neg (show (46:ℕ) ≠ 40 by decide)]
      exact p46
    · split_ifs <;> omega
    · rw [Nat.forall_lt_succ_right, ← hdw]
      by_cases h0 : mruDout fam pol cl smp j = 0
      · simp only [h0, if_true]; constructor
        · intro h; omega
        · intro h; have := h.2; omega
      · simp only [h0, if_false]; rw [hZi]; constructor
        · intro h; exact ⟨h, by omega⟩
        · intro h; exact h.1
  · intro y h1 h2 h3 h4
    have hc := h4 j (by omega)
    have t1 := hktS
    rw [eCat, ePw] at t1
    have t2 := humS
    rw [eCat, eDin] at t2
    rw [eScr] at hscr
    rw [pm y ⟨by omega, by omega, by omega, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩]
    exact hI.m1 y (by omega) (by omega) h3 (fun f' hf' => h4 f' (by omega))
  · intro f' hf'
    have hf1 : f'.val < j+1 := hf'
    have t1 := hktS
    rw [eCat, ePw] at t1
    have t2 := humS
    rw [eCat, eDin] at t2
    rw [eScr] at hscr
    have hKs : ∀ y, (y < mruKt fam pol cl X.kt0 j ∨ mruKt fam pol cl X.kt0 j +
        ((fam.U f).catalog (fam.uact pol cl f).j).length*5^(fam.U f).n ≤ y) →
        (y < mruUm fam pol cl X.um0 j ∨ mruUm fam pol cl X.um0 j +
        (h2Q3MProf (fam.U f) (fam.clsρ cl f)).length*((fam.U f).catalog (fam.uact pol cl f).j).length ≤ y) →
        (y < X.sc ∨ X.sc+h2Q3MScr (fam.U f).n (fam.U f).L ≤ y) → y ≠ X.sm+F+j →
        y ≠ X.sm+3*F+3*j → y ≠ X.sm+3*F+3*j+2 → y ≠ X.sm+6*F+2*j → σ'.mem y = σ.mem y :=
      fun y a b c d e g h => pm y ⟨a, b, c, d, e, g, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hf1 with hlt | heq
    · obtain ⟨tb1, e1, e2, e3, e4, q1, q2, q3, q4⟩ := hI.tb f' hlt
      have a1 : mruKt fam pol cl X.kt0 (f'.val+1) = mruKt fam pol cl X.kt0 f'.val +
          ((fam.U f').catalog (fam.uact pol cl f').j).length*5^(fam.U f').n := by
        unfold mruKt; rw [mruOff_succ, mruCat_fin, mruPw_fin]; rfl
      have a2 : mruUm fam pol cl X.um0 (f'.val+1) = mruUm fam pol cl X.um0 f'.val +
          (h2Q3MProf (fam.U f') (fam.clsρ cl f')).length*
            ((fam.U f').catalog (fam.uact pol cl f').j).length := by
        unfold mruUm; rw [mruOff_succ, mruDin_fin, mruCat_fin]; rfl
      have b1 : mruKt fam pol cl X.kt0 (f'.val+1) ≤ mruKt fam pol cl X.kt0 j := by
        unfold mruKt; exact mruOff_mono _ _ (by omega)
      have b2 : mruUm fam pol cl X.um0 (f'.val+1) ≤ mruUm fam pol cl X.um0 j := by
        unfold mruUm; exact mruOff_mono _ _ (by omega)
      have c1' : X.kt0 ≤ mruKt fam pol cl X.kt0 f'.val := mru_le_off _ _ _
      have c2' : X.um0 ≤ mruUm fam pol cl X.um0 f'.val := mru_le_off _ _ _
      have hsk := cfg.sm_kt
      have hf'F := f'.isLt
      refine ⟨tb1.frame hr' (fun y y1 y2 => ?_) (fun y y1 y2 => ?_), ?_, ?_, ?_, ?_,
        hr' q1, hr' q2, hr' q3, hr' q4⟩
      · exact hKs y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · exact hKs y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e1
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e2
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e3
      · rw [hKs _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e4
    · have hff : f' = f := Fin.ext heq
      subst hff
      refine ⟨tabs, ?_, c2, ?_, c4', k1, k2, k3, k4⟩
      · show σ'.mem (X.sm+F+j) = ((mruDout fam pol cl smp j : ℕ) : ℤ)
        rw [eDout]; exact c1
      · show σ'.mem (X.sm+3*F+3*j+2) = ((mruDout fam pol cl smp j : ℕ) : ℤ)
        rw [eDout]; exact c3
  · exact hI.lv.trans hr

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
# H2 / Q3, marg `run` `pre`: block `units`, the loop over units
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The clock of round `j` (`0` out of range). -/
def mruRT (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol) (c4 c5 : ℕ)
    (j : ℕ) : ℕ :=
  if h : j < F then mruRoundT c4 c5 (fam.U ⟨j, h⟩) (fam.uact pol cl ⟨j, h⟩) (fam.clsρ cl ⟨j, h⟩)
    (smp cl ⟨j, h⟩) else 0

set_option maxHeartbeats 4000000 in
/-- The `for 40` loop of `units`. -/
theorem mru_loop (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ : State}
    (g3 : σ.loc 3 = X.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L) (g25 : σ.loc 25 = X.sbt)
    (g29 : σ.loc 29 = X.sm) (g33 : σ.loc 33 = X.sc) (g41 : σ.loc 41 = X.us)
    (g42 : σ.loc 42 = X.kt0) (g43 : σ.loc 43 = X.um0) (g46 : σ.loc 46 = 0) (hσm : σ.mem = mem) :
    IEnds lim P d (Stmt.for 40 (v 16) (mrpUnitsBody A)) σ live
      (∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6) fun σ' r' =>
        σ'.loc 40 = F ∧ MruInv fam pol cl smp X mem live σ F σ' r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sm_kt; have := cfg.sp; omega : F ≤ lim.space)) hspw
  have heq : ∀ j, (v 16).cost+mruRT fam pol cl smp c4 c5 j+7 = mruRT fam pol cl smp c4 c5 j+8 := by
    intro j; simp [Expr.cost]; omega
  have g16' : ∀ σ1 : State, (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 →
      i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ1.loc i = σ.loc i) → σ1.loc 16 = F := fun σ1 h => by
    rw [h 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => MruInv fam pol cl smp X mem live σ j σ' r') F
    (fun j => mruRT fam pol cl smp c4 c5 j) ?_ ?_ ?_ ?_ hFw
    (by rw [Finset.sum_congr rfl (fun j _ => heq j)]; simp [Expr.cost]) 
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i h34 h39 h40 h41 h42 h43 h44 h45 h46 h47 h48 h49 h50
      simp [Function.update_apply, h40]
    · simp [Function.update_apply, g41]
    · simp [Function.update_apply, g42, mruKt, mruOff]
    · simp [Function.update_apply, g43, mruUm, mruOff]
    · exact ⟨0, by simp [Function.update_apply, g46], Or.inl rfl, by simp⟩
    · intro y _ _ _ _; simp [hσm]
    · intro f hf; simp at hf
    · exact Set.Subset.rfl
  · intro j σ1 r1 hj hl hI
    refine (mru_step A hKT hUM hS hd cfg hj (σ0 := σ) g16 g24 g25 g29 g33 hl hI).mono
      (le_of_eq (by simp [mruRT, hj])) (fun _ _ h => h)
  · intro σ1 r1 hl hI; exact ⟨hl, hI⟩
  · intro j σ1 r1 hj hl hI
    have h16 := g16' σ1 hI.o
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp [Expr.Safe, h16, abs_le]; try omega
    · simp [Expr.val, h16]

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
# H2 / Q3, marg `run` `pre`: block `units`, the epilogue (`OUT = ∏ dout`, `0` if some `dout = 0`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

theorem mru_prod_fin (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol) :
    ∏ f ∈ Finset.range F, mruDout fam pol cl smp f = ∏ f, h2Q3MDout fam pol smp cl f := by
  rw [Finset.prod_range]
  exact Finset.prod_congr rfl (fun f _ => mruDout_fin fam pol cl smp f)

set_option maxHeartbeats 4000000 in
/-- The epilogue of `units`. -/
theorem mru_epi (hS : Std lim) (cfg : MruCfg lim fam pol cl smp X mem live) {σ0 σ1 : State}
    {r1 : Set ℤ} (hI : MruInv fam pol cl smp X mem live σ0 F σ1 r1) (g16 : σ1.loc 16 = F)
    (g29 : σ1.loc 29 = X.sm)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.ite (.lt (k 0) (v 46)) (.set 34 (k 0))
      (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40))))) σ1 r1
      (F*40+100) fun σ' r' =>
        (∀ i, i ≠ 34 → i ≠ 40 → σ'.loc i = σ1.loc i) ∧
        σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧ σ'.mem = σ1.mem ∧ r' = r1 := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  obtain ⟨Z, hZ, hZ01, hZi⟩ := hI.fl
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sm_kt; have := cfg.sp; omega : F ≤ lim.space)) hspw
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, hZ, abs_le]; try omega)
    (condReads_reg (a := k 0) (b := v 46) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; try omega)
  · intro hc
    have hc' : Z ≠ 0 := by simp [Cond.Holds, Expr.val, Op.eval, hZ] at hc; omega
    have hnz : ¬ ∀ f < F, 1 ≤ mruDout fam pol cl smp f := fun h => hc' (hZi.2 (by
      intro f hf; exact h f (by omega)))
    push_neg at hnz
    obtain ⟨f0, hf0, hf0z⟩ := hnz
    have hp0 : (∏ f, h2Q3MDout fam pol smp cl f) = 0 :=
      Finset.prod_eq_zero (i := ⟨f0, hf0⟩) (Finset.mem_univ _) (by
        have := mruDout_fin fam pol cl smp ⟨f0, hf0⟩; simp at this; omega)
    refine IEnds.ngkSetLV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
      (by simp [Expr.cost]; try omega) ⟨?_, ?_, rfl, rfl⟩
    · intro i h34 h40; simp [Function.update_apply, h34]
    · simp [hp0]
  · intro hc
    have hZ0 : Z = 0 := by simp [Cond.Holds, Expr.val, Op.eval, hZ] at hc; omega
    have hall : ∀ f < F, 1 ≤ mruDout fam pol cl smp f := fun f hf => (hZi.1 hZ0) f (by omega)
    have hPF : ∏ f ∈ Finset.range F, mruDout fam pol cl smp f ≤ lim.word.toNat := by
      rw [mru_prod_fin]; exact (Int.le_toNat (by omega)).2 hout
    refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
      (by simp [Expr.cost]; try omega) ?_
    refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
      (fun j σ' r' => σ'.loc 34 = ((∏ f ∈ Finset.range j, mruDout fam pol cl smp f : ℕ) : ℤ) ∧
        σ'.loc 29 = X.sm ∧ σ'.loc 16 = F ∧ σ'.mem = σ1.mem ∧ r' = r1 ∧
        ∀ i, i ≠ 34 → i ≠ 40 → σ'.loc i = σ1.loc i) F (fun _ => 30) ?_ ?_ ?_ ?_ hFw
      (by simp [Expr.cost]; nlinarith)
    · refine ⟨by simp [Function.update_apply], by simp [Function.update_apply, g29],
        by simp [Function.update_apply, g16], rfl, rfl, ?_⟩
      intro i h34 h40; simp [Function.update_apply, h34, h40]
    · intro j σ2 r2 hj hl ⟨i34, i29, i16, im, ir, io⟩
      subst ir
      have hcell := (hI.tb ⟨j, hj⟩ hj)
      have hmj : σ2.mem (X.sm+F+j) = ((mruDout fam pol cl smp j : ℕ) : ℤ) := by rw [im]; exact hcell.2.1
      have hrj : ((X.sm+F+j : ℕ) : ℤ) ∈ r2 := hcell.2.2.2.2.2.1
      have hmono : ∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f ≤
          ∏ f ∈ Finset.range F, mruDout fam pol cl smp f :=
        Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
          (fun i hi _ => hall i (Finset.mem_range.1 hi))
      have hsm : X.sm+F+j < lim.space := by have := cfg.sm_kt; have := cfg.sp; omega
      have ePm : ((∏ f ∈ Finset.range j, mruDout fam pol cl smp f : ℕ) : ℤ) *
          ((mruDout fam pol cl smp j : ℕ) : ℤ) =
          ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ) := by
        rw [Finset.prod_range_succ]; push_cast; ring
      have hPFz : ((∏ f ∈ Finset.range F, mruDout fam pol cl smp f : ℕ) : ℤ) ≤ lim.word := by
        rw [mru_prod_fin]; exact hout
      have hPW : ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast hmono) hPFz
      have hv : σ2.mem (((X.sm : ℤ)+(F : ℤ)+(j : ℤ)).toNat) = σ2.mem (X.sm+F+j) := by
        congr 1; try omega
      refine IEnds.ngkSetLV ((∏ f ∈ Finset.range (j+1), mruDout fam pol cl smp f : ℕ) : ℤ)
        (by rw [← ePm]; simp only [Expr.val, Op.eval, i34, i29, i16, hl]; rw [hv, hmj])
        (by simp only [Expr.Safe, Expr.val, Op.eval, i34, i29, i16, hl, hv, hmj, abs_le, Limits.Addr]
            simp only [true_and]; rw [ePm]; omega)
        (by simp only [OracleNativeExpressionReads, Expr.val, Op.eval, i29, i16, hl, i34]
            simp only [true_and]; exact_mod_cast hrj) (by simp [Expr.cost]; try omega) ?_
      refine ⟨by simp [Function.update_apply, hl], by simp [Function.update_apply], by simp [Function.update_apply, i29], by simp [Function.update_apply, i16], im, rfl, ?_⟩
      intro i h34 h40; simp [Function.update_apply, h34, h40, io i h34 h40]
    · intro σ2 r2 hl ⟨i34, i29, i16, im, ir, io⟩
      exact ⟨io, by rw [i34, mru_prod_fin], im, ir⟩
    · intro j σ2 r2 hj hl ⟨i34, i29, i16, im, ir, io⟩
      refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
      · simp [Expr.Safe, i16, abs_le]; try omega
      · simp [Expr.val, i16]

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
# H2 / Q3, marg `run` `pre`: block `units` (family form), `mru_units`

PRE shape (registers; frame `3 us, 16 F, 24 L, 25 sbt, 29 sm, 30 kt₀, 32 um₀, 33 sc`; `σ.mem = mem`;
live set `live`; static data `MruCfg`, in MargRunU4Inv): see `mru_units`.
POST shape: registers other than `34, 39..50` unchanged; `loc 34 = ∏ dout` (so `OUT = 0` iff some
`dout = 0`); memory unchanged outside `[kt₀, sc+SC)` and the four cell families
`sm+F+f` (dout), `sm+3F+3f` (um_f), `sm+3F+3f+2` (dout), `sm+6F+2f` (kt_f); per unit `f`:
`MruTabs` (slot table at `mruKt kt₀ f`, map table at `mruUm um₀ f`), the four cell values and
liveness. `kt_f = kt₀ + Σ_{i<f} cat_i 5^{n_i}`, `um_f = um₀ + Σ_{i<f} din_i cat_i`.
Clock: `mruUnitsT` (`Σ_f (c4·keyTab_f + c5·umap_f + 648) + 150`).
Corrected block: `mrpUnits` (MargRunU1Defs) replaces `h2q3mrUnits` of MargRunFmt.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls} {smp : fam.Smp pol} {X : MruP} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The clock of `units`. -/
def mruUnitsT (fam : Mix.UnitFam F) (pol : fam.Policy) (cl : fam.Cls) (smp : fam.Smp pol)
    (c4 c5 : ℕ) : ℕ :=
  ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+48)+150

set_option maxHeartbeats 4000000 in
/-- The loop and the epilogue, after the prologue. -/
theorem mru_rest (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ1 : State}
    (g3 : σ1.loc 3 = X.us) (g16 : σ1.loc 16 = F) (g24 : σ1.loc 24 = fam.L) (g25 : σ1.loc 25 = X.sbt)
    (g29 : σ1.loc 29 = X.sm) (g33 : σ1.loc 33 = X.sc) (g41 : σ1.loc 41 = X.us)
    (g42 : σ1.loc 42 = X.kt0) (g43 : σ1.loc 43 = X.um0) (g46 : σ1.loc 46 = 0) (hσm : σ1.mem = mem)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 40 (v 16) (mrpUnitsBody A) ;;
      .ite (.lt (k 0) (v 46)) (.set 34 (k 0))
        (.set 34 (k 1) ;; Stmt.for 40 (v 16) (.set 34 (v 34 *' M (v 29 +' v 16 +' v 40)))))
      σ1 live (∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6+(F*40+100))
      (fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
        i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ1.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧
      (∀ y, (y < X.kt0 ∨ X.sc+X.SC ≤ y) → (∀ f : Fin F, y ≠ X.sm+F+f.val ∧
        y ≠ X.sm+3*F+3*f.val ∧ y ≠ X.sm+3*F+3*f.val+2 ∧ y ≠ X.sm+6*F+2*f.val) →
        σ'.mem y = mem y) ∧ live ⊆ r' ∧
      ∀ f : Fin F,
        MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ'.mem r'
          (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
        σ'.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
        ((X.sm+F+f.val : ℕ) : ℤ) ∈ r' ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r') := by
  refine IEnds.seq (Q₁ := fun σ' r' => σ'.loc 40 = F ∧ MruInv fam pol cl smp X mem live σ1 F σ' r')
    _ (mru_loop A hKT hUM hS hd cfg g3 g16 g24 g25 g29 g33 g41 g42 g43 g46 hσm) ?_ (Nat.le_add_right _ _)
  rintro σ2 r2 ⟨-, hI⟩
  have hl16 : σ2.loc 16 = F := by
    rw [hI.o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g16
  have hl29 : σ2.loc 29 = X.sm := by
    rw [hI.o 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g29
  refine (mru_epi hS cfg hI hl16 hl29 hout).mono (by omega) ?_
  rintro σ' r' ⟨io, h34, hm, hr⟩
  subst hr
  refine ⟨?_, h34, ?_, hI.lv, ?_⟩
  · intro i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
    rw [io i a34 a40]; exact hI.o i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
  · intro y hy hc
    rw [hm]
    have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
    have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
    have e1 : mruKt fam pol cl X.kt0 F = X.um0 := cfg.um_eq.symm
    have e2 : mruUm fam pol cl X.um0 F = X.sc := cfg.sc_eq.symm
    exact hI.m1 y (by omega) (by omega) (by omega) (fun f hf => hc ⟨f, hf⟩)
  · intro f
    obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := hI.tb f f.isLt
    rw [hm]
    exact ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩

set_option maxHeartbeats 4000000 in
/-- **units** (family form). -/
theorem mru_units (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (cfg : MruCfg lim fam pol cl smp X mem live) {σ : State}
    (g3 : σ.loc 3 = X.us) (g16 : σ.loc 16 = F) (g24 : σ.loc 24 = fam.L) (g25 : σ.loc 25 = X.sbt)
    (g29 : σ.loc 29 = X.sm) (g30 : σ.loc 30 = X.kt0) (g32 : σ.loc 32 = X.um0)
    (g33 : σ.loc 33 = X.sc) (hσm : σ.mem = mem)
    (hout : ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (mrpUnits A) σ live (mruUnitsT fam pol cl smp c4 c5) fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 →
        i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout fam pol smp cl f : ℕ) : ℤ) ∧
      (∀ y, (y < X.kt0 ∨ X.sc+X.SC ≤ y) → (∀ f : Fin F, y ≠ X.sm+F+f.val ∧
        y ≠ X.sm+3*F+3*f.val ∧ y ≠ X.sm+3*F+3*f.val+2 ∧ y ≠ X.sm+6*F+2*f.val) →
        σ'.mem y = mem y) ∧ live ⊆ r' ∧
      ∀ f : Fin F,
        MruTabs (fam.U f) (fam.uact pol cl f) (fam.clsρ cl f) (smp cl f) σ'.mem r'
          (mruKt fam pol cl X.kt0 f.val) (mruUm fam pol cl X.um0 f.val) ∧
        σ'.mem (X.sm+F+f.val) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val) = (mruUm fam pol cl X.um0 f.val : ℕ) ∧
        σ'.mem (X.sm+3*F+3*f.val+2) = (mruDout fam pol cl smp f.val : ℕ) ∧
        σ'.mem (X.sm+6*F+2*f.val) = (mruKt fam pol cl X.kt0 f.val : ℕ) ∧
        ((X.sm+F+f.val : ℕ) : ℤ) ∈ r' ∧ ((X.sm+3*F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((X.sm+3*F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((X.sm+6*F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hkt0um : X.kt0 ≤ X.um0 := by rw [cfg.um_eq]; exact mru_le_off _ _ _
  have hum0sc : X.um0 ≤ X.sc := by rw [cfg.sc_eq]; exact mru_le_off _ _ _
  have hkw : ((X.kt0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; omega : X.kt0 ≤ lim.space)) hspw
  have huw : ((X.um0 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; omega : X.um0 ≤ lim.space)) hspw
  have hsw : ((X.us : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := cfg.sp; have := cfg.top_sm; have := cfg.sm_kt; have := cfg.us_top
        omega : X.us ≤ lim.space)) hspw
  have hT150 : 150 ≤ mruUnitsT fam pol cl smp c4 c5 := Nat.le_add_left _ _
  unfold mrpUnits
  refine IEnds.ngkSetV (X.us : ℤ) (by simp [Expr.val, g3]) (by simp [Expr.Safe, g3, abs_le]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (X.kt0 : ℤ) (by simp [Expr.val, g30, Function.update_apply])
    (by simp [Expr.Safe, g30, abs_le, Function.update_apply]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (X.um0 : ℤ) (by simp [Expr.val, g32, Function.update_apply])
    (by simp [Expr.Safe, g32, abs_le, Function.update_apply]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
    (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by simp [Expr.Safe]; try omega) trivial
    (by simp [Expr.cost]; try omega) ?_
  have hsum : ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+6+(F*40+100)+20 ≤
      mruUnitsT fam pol cl smp c4 c5 := by
    unfold mruUnitsT
    have : ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+48) =
        ∑ j ∈ Finset.range F, (mruRT fam pol cl smp c4 c5 j+8)+F*40 := by
      rw [show F*40 = ∑ j ∈ Finset.range F, 40 by simp, ← Finset.sum_add_distrib]
    omega
  refine (mru_rest A hKT hUM hS hd cfg (σ1 := _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hout).mono
    (by simp [Expr.cost]; omega) ?_
  · simp [Function.update_apply, g3]
  · simp [Function.update_apply, g16]
  · simp [Function.update_apply, g24]
  · simp [Function.update_apply, g25]
  · simp [Function.update_apply, g29]
  · simp [Function.update_apply, g33]
  · simp [Function.update_apply, g3]
  · simp [Function.update_apply, g30]
  · simp [Function.update_apply, g32]
  · simp [Function.update_apply]
  · simp [hσm]
  · rintro σ' r' ⟨io, h34, hm, hl, tb⟩
    refine ⟨fun i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_, h34, hm, hl, tb⟩
    rw [io i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50]
    simp [Function.update_apply, a41, a42, a43, a45, a46]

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
# H2 / Q3, marg `run` `pre`: block `setup`, the tail (`V`, the buffers, ZERO)

`mrs_tail`: the last five statements of `h2q3mrSetup`:
`35 := IN; if IN < OUT then 35 := OUT; 36 := sc + M[rr+2]; 37 := 36 + 35; ZERO(36, 2·35)`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `35 := max IN OUT`. -/
theorem mrs_ite35 {σ : State} {r : Set ℤ} {T IN OUT : ℕ} (hS : Std lim)
    (g31 : σ.loc 31 = IN) (g34 : σ.loc 34 = OUT) (g35 : σ.loc 35 = IN)
    (hIN : (IN : ℤ) ≤ lim.word) (hOUT : (OUT : ℤ) ≤ lim.word) (hT : 20 ≤ T) :
    IEnds lim P d (.ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip) σ r T fun σ' r' =>
      σ' = ⟨Function.update σ.loc 35 ((max IN OUT : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, g31, g34, abs_le]; try omega)
    (condReads_reg (a := v 31) (b := v 34) (by simp [oracleNativeRegisterExpr])
      (by simp [oracleNativeRegisterExpr])).1 ?_ ?_ (by simp [Cond.cost, Expr.cost]; try omega)
  · intro hc
    have hc' : IN < OUT := by simp [Cond.Holds, Expr.val, g31, g34] at hc; omega
    refine IEnds.ngkSetLV (OUT : ℤ) (by simp [Expr.val, g34]) (by simp [Expr.Safe, g34, abs_le]; try omega)
      (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ⟨?_, rfl⟩
    rw [max_eq_right hc'.le]
  · intro hc
    have hc' : OUT ≤ IN := by simp [Cond.Holds, Expr.val, g31, g34] at hc; omega
    refine IEnds.skip ⟨?_, rfl⟩
    rcases σ with ⟨l, m⟩
    simp only at g35 ⊢
    congr 1
    funext i
    by_cases h : i = 35
    · subst h; simp [g35, max_eq_left hc']
    · simp [Function.update_apply, h]

set_option maxHeartbeats 4000000 in
/-- The tail of `setup`. -/
theorem mrs_tail (A : H2Q3MAddr) (hS : Std lim) (hd : d < lim.depth)
    (hZ : P[A.run+4]? = some h2q3m3Zero) {σ : State} {r : Set ℤ} {rr sc SC IN OUT T : ℕ}
    (g26 : σ.loc 26 = rr) (g31 : σ.loc 31 = IN) (g33 : σ.loc 33 = sc) (g34 : σ.loc 34 = OUT)
    (hm : σ.mem (rr+2) = (SC : ℤ)) (hL : ((rr+2 : ℕ) : ℤ) ∈ r)
    (hrr : rr+3 ≤ lim.space) (hsp : sc+SC+2*max IN OUT ≤ lim.space)
    (hT : 13*(2*max IN OUT)+6+100 ≤ T) :
    IEnds lim P d (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39) σ r T fun σ' r' =>
      (∀ i, i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 35 = ((max IN OUT : ℕ) : ℤ) ∧ σ'.loc 36 = ((sc+SC : ℕ) : ℤ) ∧
      σ'.loc 37 = ((sc+SC+max IN OUT : ℕ) : ℤ) ∧
      σ'.mem = m3zeroMem σ.mem (sc+SC) (2*max IN OUT) ∧ r ⊆ r' ∧
      ∀ z : ℕ, sc+SC ≤ z → z < sc+SC+2*max IN OUT → (z : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hw : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hIN : (IN : ℤ) ≤ lim.word := hw _ (by have := le_max_left IN OUT; omega)
  have hOUT : (OUT : ℤ) ≤ lim.word := hw _ (by have := le_max_right IN OUT; omega)
  refine IEnds.ngkSetV (IN : ℤ) (by simp [Expr.val, g31]) (by simp [Expr.Safe, g31, abs_le]; try omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.seq 20 (mrs_ite35 (IN := IN) (OUT := OUT) hS (by simp [Function.update_apply, g31])
    (by simp [Function.update_apply, g34]) (by simp [Function.update_apply]) hIN hOUT le_rfl) ?_
    (by simp [Expr.cost]; try omega)
  rintro σ1 r1 ⟨rfl, rfl⟩
  have hV := le_max_left IN OUT
  have e36 : ((sc : ℤ)+(SC : ℤ)) = ((sc+SC : ℕ) : ℤ) := by push_cast; ring
  have hmt : σ.mem (((rr : ℤ)+2).toNat) = (SC : ℤ) := by
    rw [show ((rr : ℤ)+2).toNat = rr+2 by omega]; exact hm
  have hSC : (SC : ℤ) ≤ lim.word := hw _ (by omega)
  have hscw : ((sc+SC : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  refine IEnds.ngkSetV ((sc+SC : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g33, g26]; rw [hmt])
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, g33, g26]
        rw [hmt]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply, g33, g26]
        exact_mod_cast hL) (by simp [Expr.cost]; try omega) ?_
  have hmx : (max IN OUT : ℕ) ≤ lim.space := by omega
  refine IEnds.ngkSetV ((sc+SC+max IN OUT : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply]; try (push_cast; ring))
    (by simp [Expr.Safe, Expr.val, Op.eval, abs_le, -abs_mul, Function.update_apply]; omega)
    (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]; try omega) ?_
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg (by omega)]
  have hsB : lim.space ≤ lim.word.toNat := by omega
  have h2V : ((2*max IN OUT : ℕ) : ℤ) ≤ lim.word := hw _ (by omega)
  refine IEnds.mrpCallL (r := r1) (vals := [((sc+SC : ℕ) : ℤ), ((2*max IN OUT : ℕ) : ℤ)])
    (T' := 13*(2*max IN OUT)+6)
    (R := fun ret μ' r' => ret = ((sc+SC : ℕ) : ℤ) ∧ μ' = m3zeroMem σ.mem (sc+SC) (2*max IN OUT) ∧
      r1 ⊆ r' ∧ m3cells (sc+SC) (2*max IN OUT) ⊆ r') ?_ ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; try omega) ?_
  · exact h2q3m3Zero_imeets m3EZ (P := P) (lim := lim) (d := d+1) hB hZ (sc+SC) (2*max IN OUT) σ.mem r1
      hsp hsB h2V
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, Function.update_apply]; try omega
    · simp [Expr.Safe, Function.update_apply, abs_le]; omega
  · simp [Expr.val, Function.update_apply]; try (push_cast; ring)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨rfl, rfl, hr, hc⟩
    refine ⟨?_, ?_, ?_, ?_, rfl, hr, ?_⟩
    · intro i h35 h36 h37 h39
      simp [Function.update_apply, h35, h36, h37, h39]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · simp [Function.update_apply]
    · intro z hz1 hz2
      apply hc
      simp only [m3cells, Set.mem_setOf_eq]
      push_cast; constructor <;> omega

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
# H2 / Q3, marg `run` `pre`: block `setup`, `bidx` (the two address sets and the call)

`mrs_bidx`: `32 := kt₀ + M[rr]; 33 := 32 + M[rr+1]; bidx(us, F, bw, bi, count, 33)`.
Pre: unit contexts at `top₀` (frame: memory below `top₀` unchanged, live grows), the word table at
`bw` (`H2Q3SIn r 0 top bw (count·F)`, rows `W r`), `top ≤ bi`, `bi+count ≤ sc`, `sc = kt₀+K+Mq`.
Post: registers `32 = kt₀+K = um₀`, `33 = sc`; memory changed only in `[bi, bi+count) ∪ [sc, sc+Σscr)`;
`bi[r] = h2Q3MBIdx fam cl (W r)`, live.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy}
  {cl : fam.Cls}

set_option maxHeartbeats 4000000 in
/-- `bidx`, with its two address sets. -/
theorem mrs_bidx (A : H2Q3MAddr) {c3 : ℕ} (hBi : H2Q3MBidxSpec c3 A P) (hS : Std lim)
    (hd : d+3 ≤ lim.depth) {mem0 : ℕ → ℤ} {live0 r : Set ℤ}
    {us top0 top bw bi count rr kt0 K Mq sc T : ℕ} (W : Fin count → fam.UW) {σ : State}
    (hU : H2Q3MUnits fam pol cl mem0 live0 us top0) (hsame : ∀ z < top0, σ.mem z = mem0 z)
    (hr : live0 ⊆ r) (htop : top0 ≤ top)
    (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = F) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw)
    (g28 : σ.loc 28 = bi) (g11 : σ.loc 11 = count) (g30 : σ.loc 30 = kt0)
    (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (hW : ∀ (r : Fin count) (f : Fin F), σ.mem (bw+r.val*F+f.val) = (h2Q3WordCode (W r f) : ℤ))
    (hbwIn : H2Q3SIn r 0 top bw (count*F)) (htb : top ≤ bi) (hbi : bi+count ≤ sc)
    (hrr : rr+2 ≤ lim.space) (hus : us ≤ lim.space) (hF : F ≤ lim.space) (hsc : sc = kt0+K+Mq) (hws : sc+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ lim.space)
    (h5 : ∀ f, ((5^((fam.U f).n+1) : ℕ) : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin fam cl f : ℕ)) : ℤ) ≤ lim.word)
    (hT : c3*((count+1)*(∑ f, ((fam.U f).n+2)+1)+∑ f, ((fam.U f).n+2)^2+F*(fam.L+1))+100 ≤ T) :
    IEnds lim P d (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt0+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
      SameOn (fun y => (y < bi ∨ bi+count ≤ y) ∧
        (y < sc ∨ sc+(∑ f, h2Q3MScr (fam.U f).n fam.L) ≤ y)) σ.mem σ'.mem ∧ r ⊆ r' ∧
      H2Q3SIn r' 0 (bi+count) bi count ∧
      ∀ r : Fin count, σ'.mem (bi+r.val) = h2Q3MBIdx fam cl (W r) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hw : ∀ k : ℕ, k ≤ lim.space → (k : ℤ) ≤ lim.word := fun k hk => le_trans (by exact_mod_cast hk) hspw
  have hmt1 : σ.mem (((rr : ℤ)).toNat) = (K : ℤ) := by rw [show (rr : ℤ).toNat = rr by omega]; exact mK
  have hmt2 : σ.mem (((rr : ℤ)+1).toNat) = (Mq : ℤ) := by
    rw [show ((rr : ℤ)+1).toNat = rr+1 by omega]; exact mM
  have hsp : sc ≤ lim.space := by omega
  refine IEnds.ngkSetV ((kt0+K : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, g30, g26]; rw [mK]; try (push_cast; ring))
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, g30, g26]; rw [mK]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, g30, g26]; exact_mod_cast LK)
    (by simp [Expr.cost]; try omega) ?_
  have e1 : ((kt0 : ℤ)+(K : ℤ)) = ((kt0+K : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.ngkSetV (sc : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, g26]; rw [mM]; subst hsc; push_cast; ring)
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, g26]
        rw [mM]; omega)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply, g26]
        exact_mod_cast LM)
    (by simp [Expr.cost]; try omega) ?_
  have hU' : H2Q3MUnits fam pol cl σ.mem r us top := fun f =>
    ⟨nsr_ctxAt_frame (hU f).1 hsame hr htop, (hU f).2⟩
  refine IEnds.mrpCallL (r := r) (p := A.bidx) (x := 39)
    (hp := (hBi lim (d+1) fam pol cl σ.mem r us top bw bi count sc W hS (by omega) hU' hW hbwIn htb
      hbi hws h5 hprod).mono le_rfl (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega)
    (by simp [Expr.cost]; try omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g3, g16, g27, g28, g11]
  · simp [Expr.val, Function.update_apply, g3, g16, g27, g28, g11]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨hs, hrr, hin, hb⟩
    refine ⟨?_, ?_, ?_, hs, hrr, hin, hb⟩
    · intro i h32 h33 h39
      simp [Function.update_apply, h32, h33, h39]
    · simp [Function.update_apply]
    · simp [Function.update_apply]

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
# H2 / Q3, marg `run` `pre`: block `setup`, `bases` (the call)

`mrs_bases`: `bases(r₀, τ, bw)` from registers `0, 22, 27` (cost `c2·((count+1)(sites+1)²)+50`).
Post: registers other than `39` unchanged; memory changed only in `[bw, bw+count·F+sites)`
(`SameOutside`); `live ⊆ r'`; `bw` table in `[0, bw+count·F)` live; row `rank β` holds the word codes
of `o.G.bw τ β`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 4000000 in
theorem mrs_bases (A : H2Q3MAddr) {c2 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hS : Std lim) (hd : d+3 ≤ lim.depth) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3MObj C x hp) {live : Set ℤ} (τ : Fin o.T) {bw T : ℕ} {σ : State}
    (hEnv : H2Q3MEnv C Q Nb Mn ε ps lim o σ.mem live) (g0 : σ.loc 0 = o.r₀)
    (g22 : σ.loc 22 = τ.val) (g27 : σ.loc 27 = bw) (hbw : o.fr₀ ≤ bw)
    (hsp : bw+o.D.count*o.F+h2QSites x hp ≤ lim.space)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hr0 : (o.r₀ : ℤ) ≤ lim.word)
    (hτ : (τ.val : ℤ) ≤ lim.word)
    (hT : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T) :
    IEnds lim P d (.call A.bases [v 0, v 22, v 27] 39) σ live T fun σ' r' =>
      (∀ i, i ≠ 39 → σ'.loc i = σ.loc i) ∧
      SameOutside σ.mem σ'.mem bw (o.D.count*o.F+h2QSites x hp) ∧ live ⊆ r' ∧
      H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      ∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  refine IEnds.mrpCallL (r := live) (p := A.bases) (x := 39)
    (T' := c2*((o.D.count+1)*(h2QSites x hp+1)^2)) (hp := (hB lim (d+1) o σ.mem live τ bw hEnv hS (by omega) hbw hsp h5).mono le_rfl
      (fun _ _ _ h => h)) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; try omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp [Expr.Safe, g0, abs_le]; try omega
    · simp [Expr.Safe, g22, abs_le]; try omega
    · simp [Expr.Safe, g27, abs_le]; try omega
  · simp [Expr.val, g0, g22, g27]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg (by simp [oracleNativeRegisterExpr])
  · rintro ret μ' r' ⟨hs, hr, hin, hb⟩
    refine ⟨?_, hs, hr, hin, hb⟩
    intro i hi; simp [Function.update_apply, hi]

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
# H2 / Q3, marg `run` `pre`: helpers of the chain (`mrc_`)

`mrc_smp`: the sample tables of the class from the environment (`MruCfg.hSmp`).
`mrc_units_frame`: the unit contexts persist when the memory below `top` is unchanged.
`mrc_mruKt`/`mrc_mruUm`: `mruKt`/`mruUm` at `F` as sums over `Fin F`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section


section

theorem mrc_units_frame {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}
    {μ μ' : ℕ → ℤ} {live r : Set ℤ} {us top top' : ℕ}
    (h : H2Q3MUnits fam pol cl μ live us top) (hSame : ∀ z < top, μ' z = μ z) (hr : live ⊆ r)
    (ht : top ≤ top') : H2Q3MUnits fam pol cl μ' r us top' :=
  fun f => ⟨nsr_ctxAt_frame (h f).1 hSame hr ht, (h f).2⟩

theorem mrc_smp (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T)
    (cl : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor cl) {top : ℕ} (htop : o.r₀ ≤ top) :
    o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+o.F ≤ top ∧
    ∀ f : Fin o.F, ∃ sb : ℕ,
      mem (o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val) = (sb : ℤ) ∧
      ((o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) (o.smp τ cl f)
        mem live sb top := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hsmf, hsmd, hsm3⟩ := hsmpAt
  have hcode : h2Q3ClsCode (o.G.fam τ) cl < o.NC := by
    have := h2q3s7c_clsCode_lt (o.G.fam τ) cl
    rw [hNC]
    have e1 := (hLn τ).1
    have e2 := (hLn τ).2
    rw [e1, e2] at this
    exact this
  have hsb0 := mrp_smp_bound τ.val (h2Q3ClsCode (o.G.fam τ) cl) o.NC o.T o.F τ.isLt hcode
  refine ⟨by omega, fun f => ?_⟩
  obtain ⟨base, e1, e2, e3, e4⟩ := hsm3 τ cl hv f
  refine ⟨base, e1, ?_, ?_, ?_⟩
  · have := m2_dense_mem hsmd (i := (τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F+f.val)
      (by have := f.isLt; omega)
    simpa [add_assoc] using this
  · exact ⟨Nat.zero_le _, by omega, e3⟩
  · intro p
    obtain ⟨ptr, t1, t2, t3, t4⟩ := e4 p
    exact ⟨ptr, t1, t2, ⟨Nat.zero_le _, by omega, t4⟩⟩

/-- Append `t` to the right spine of `s` (re-association of `;;`). -/
def Stmt.cat : Stmt → Stmt → Stmt
  | .seq a b, t => .seq a (Stmt.cat b t)
  | s, t => .seq s t

theorem mrc_exec_cat {lim : Limits} {P : Program} {d : ℕ} : ∀ (s t : Stmt) {σ σ' : State} {c : ℕ}
    {r r' : Set ℤ}, OracleNativeInitializedExec lim P d (s ;; t) σ σ' c r r' →
    OracleNativeInitializedExec lim P d (Stmt.cat s t) σ σ' c r r' := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro t σ σ' c r r' h
    cases h with
    | seq e1 e2 =>
      cases e1 with
      | seq ea eb =>
        have := ihb t (.seq eb e2)
        have h3 := OracleNativeInitializedExec.seq ea this
        simpa [Stmt.cat, add_assoc] using h3
  | _ => intro t σ σ' c r r' h; exact h

theorem IEnds.seqC {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop} (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (Stmt.cat s₁ s₂) σ r T Q := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := IEnds.seq T₁ h₁ h₂ hT
  exact ⟨σ', c, r', mrc_exec_cat _ _ he, hc, hq⟩

theorem mrc_exec_uncat {lim : Limits} {P : Program} {d : ℕ} : ∀ (s t : Stmt) {σ σ' : State} {c : ℕ}
    {r r' : Set ℤ}, OracleNativeInitializedExec lim P d (Stmt.cat s t) σ σ' c r r' →
    OracleNativeInitializedExec lim P d (s ;; t) σ σ' c r r' := by
  intro s
  induction s with
  | seq a b iha ihb =>
    intro t σ σ' c r r' h
    cases h with
    | seq e1 e2 =>
      have := ihb t e2
      cases this with
      | seq eb ec =>
        have := OracleNativeInitializedExec.seq (OracleNativeInitializedExec.seq e1 eb) ec
        simpa [add_assoc] using this
  | _ => intro t σ σ' c r r' h; exact h

theorem mrc_exec_seq_mono {lim : Limits} {P : Program} {d : ℕ} {a X Y : Stmt}
    (hXY : ∀ {σ σ' : State} {c : ℕ} {r r' : Set ℤ}, OracleNativeInitializedExec lim P d X σ σ' c r r' →
      OracleNativeInitializedExec lim P d Y σ σ' c r r')
    {σ σ' : State} {c : ℕ} {r r' : Set ℤ} (h : OracleNativeInitializedExec lim P d (a ;; X) σ σ' c r r') :
    OracleNativeInitializedExec lim P d (a ;; Y) σ σ' c r r' := by
  cases h with
  | seq e1 e2 => exact .seq e1 (hXY e2)

theorem IEnds.seqA {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a b c : Stmt} {Q : State → Set ℤ → Prop} (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop}
    (h₁ : IEnds lim P d (a ;; b) σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d c σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (a ;; (b ;; c)) σ r T Q := by
  obtain ⟨σ', n, r', he, hc, hq⟩ := IEnds.seq T₁ h₁ h₂ hT
  refine ⟨σ', n, r', ?_, hc, hq⟩
  cases he with
  | seq e1 e3 =>
    cases e1 with
    | seq ea eb =>
      have := OracleNativeInitializedExec.seq ea (OracleNativeInitializedExec.seq eb e3)
      simpa [add_assoc] using this


/-- `h2q3mrSetup` from the flattened form proved in `mrc_setup`. -/
theorem IEnds.setup_of_cat {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {Q : State → Set ℤ → Prop} (A : H2Q3MAddr)
    (h : IEnds lim P d (Stmt.cat (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39))
      (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39))) σ r T Q) :
    IEnds lim P d (h2q3mrSetup A) σ r T Q := by
  obtain ⟨σ', n, r', he, hc, hq⟩ := h
  refine ⟨σ', n, r', ?_, hc, hq⟩
  have hU : ∀ {σ σ' : State} {c : ℕ} {r r' : Set ℤ},
      OracleNativeInitializedExec lim P d (Stmt.cat (mrpUnits A) (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ σ' c r r' →
      OracleNativeInitializedExec lim P d (h2q3mrUnits A ;; (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ σ' c r r' := fun h => mrc_exec_uncat _ _ h
  exact mrc_exec_seq_mono (a := .call A.bases [v 0, v 22, v 27] 39) (X := _) (Y := _)
    (fun h1 => mrc_exec_seq_mono (fun h2 => mrc_exec_seq_mono (fun h3 => mrc_exec_seq_mono hU h3) h2) h1) he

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
# H2 / Q3, marg `run` `pre`: setup, `bases` then `bidx` (`mrc_ab`)

Pre: the state after `dims` (memory `σ.mem` agrees with `mem` outside `[rr,rr+3) ∪ [sm,sm+8F) ∪
[kt,kt+SC)`, the three sums at `rr`). Layout `bw = rr+4`, `bi = bw+count·F+sites`, `sm = bi+count`,
`kt = sm+8F`, `sc = kt+K+Mq`. Post: registers `32 = kt+K`, `33 = sc`; memory changed only in
`[bw, sm) ∪ [sc, sc+SC)`; the word table at `bw` (rows `W r := o.G.bw τ (rank⁻¹ r)`), `bi[r] = h2Q3MBIdx`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

open Classical in
/-- `D.rank` as an equivalence. -/
def mrcRankE {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : D.Base ≃ Fin D.count :=
  letI := D.fin
  letI := D.ord
  alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl

theorem mrcRankE_apply {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) (β : D.Base) :
    mrcRankE D β = D.rank β := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 4000000 in
theorem mrc_ab (A : H2Q3MAddr) {c2 c3 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {mem : ℕ → ℤ} {live r : Set ℤ} {us top rr bw bi sm kt K Mq sc T1 T2 T : ℕ}
    {σ : State}
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live)
    (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (htop : top ≤ rr) (hfr : o.fr₀ ≤ top) (hbw : bw = rr+4)
    (hbi : bi = bw+o.D.count*o.F+h2QSites x hp) (hsm : sm = bi+o.D.count) (hkt : kt = sm+8*o.F)
    (hsc : sc = kt+K+Mq)
    (hus : us ≤ lim.space) (hws : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space)
    (hsame : ∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*o.F ≤ y) →
      (y < kt ∨ kt+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y)
    (hr : live ⊆ r) (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (g0 : σ.loc 0 = o.r₀) (g3 : σ.loc 3 = us) (g11 : σ.loc 11 = o.D.count) (g16 : σ.loc 16 = o.F)
    (g22 : σ.loc 22 = τ.val) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw) (g28 : σ.loc 28 = bi)
    (g30 : σ.loc 30 = kt)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hτ : (τ.val : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word)
    (hT1 : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T1)
    (hT2 : c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100 ≤ T2) (hT : T1+T2 ≤ T) :
    IEnds lim P d (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39)) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 39 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
      SameOn (fun y => (y < bw ∨ sm ≤ y) ∧
        (y < sc ∨ sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y)) σ.mem σ'.mem ∧
      r ⊆ r' ∧ H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      (∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)) ∧
      H2Q3SIn r' 0 (bi+o.D.count) bi o.D.count ∧
      ∀ r : Fin o.D.count, σ'.mem (bi+r.val) =
        h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r) f) := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  have hr11 : o.r₀+11 ≤ o.fr₀ := by
    obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
    exact hrec.2.2.1
  have hlay : bw+o.D.count*o.F+h2QSites x hp ≤ lim.space := by omega
  have hr0 : (o.r₀ : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : o.r₀ ≤ lim.space)) hspw
  have hbelow : ∀ y < o.fr₀, σ.mem y = mem y := fun y hy => hsame y (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by omega))
  have hE1 := h2Q3MR_env_frame_done C Q Nb Mn ε ps lim o mem σ.mem live r hE hbelow hr
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live hE τ
  refine IEnds.seqC T1 (mrs_bases A hB hS hd o τ (σ := σ) hE1 g0 g22 g27 (by omega) hlay h5 hr0 hτ hT1) ?_
    (by omega)
  rintro σ2 r2 ⟨hl2, hso, hr2, hin, hb2⟩
  have hbelow2 : ∀ z, z < top → σ2.mem z = mem z := fun z hz => by
    rw [hso z (Or.inl (by omega))]; exact hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hr2' : live ⊆ r2 := hr.trans hr2
  have hn5 : ∀ f, (((5^(((o.G.fam τ).U f).n+1) : ℕ)) : ℤ) ≤ lim.word := fun f => by
    refine le_trans ?_ h5
    have : ((o.G.fam τ).U f).n ≤ h2QSites x hp := by
      rw [← hsum]; exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ f)
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW : ∀ (r : Fin o.D.count) (f : Fin o.F), σ2.mem (bw+r.val*o.F+f.val) =
      (h2Q3WordCode (o.G.bw τ ((mrcRankE o.D).symm r) f) : ℤ) := fun r f => by
    have := hb2 ((mrcRankE o.D).symm r) f
    rwa [← mrcRankE_apply, Equiv.apply_symm_apply] at this
  have hmk : σ2.mem rr = (K : ℤ) := by rw [hso rr (Or.inl (by omega))]; exact mK
  have hmm : σ2.mem (rr+1) = (Mq : ℤ) := by rw [hso (rr+1) (Or.inl (by omega))]; exact mM
  refine (mrs_bidx A hBi hS hd (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (cl := cl)
    (mem0 := mem) (live0 := live) (r := r2) (us := us) (top0 := top) (top := bw+o.D.count*o.F) (bw := bw)
    (bi := bi) (count := o.D.count) (rr := rr) (kt0 := kt) (K := K) (Mq := Mq) (sc := sc)
    (fun r => fun f => o.G.bw τ ((mrcRankE o.D).symm r) f) (σ := σ2) hU hbelow2 hr2' (by omega)
    (by rw [hl2 3 (by omega)]; exact g3) (by rw [hl2 16 (by omega)]; exact g16)
    (by rw [hl2 26 (by omega)]; exact g26) (by rw [hl2 27 (by omega)]; exact g27)
    (by rw [hl2 28 (by omega)]; exact g28) (by rw [hl2 11 (by omega)]; exact g11)
    (by rw [hl2 30 (by omega)]; exact g30) hmk hmm (hr2 LK) (hr2 LM) hW hin (by omega) (by omega)
    (by omega) hus (by omega) hsc hws hn5 hprod (T := T-T1) (by omega)).mono (le_refl _) ?_
  rintro σ3 r3 ⟨hl3, hk32, hk33, hs3, hr3, hin3, hbv⟩
  refine ⟨fun i h32 h33 h39 => by rw [hl3 i h32 h33 h39, hl2 i h39], hk32, hk33, fun y hy => ?_,
    hr2.trans hr3, ?_, fun β f => ?_, hin3, hbv⟩
  · rw [hs3 y ⟨by omega, hy.2⟩]
    exact hso y (by omega)
  · exact h2q3s7c_in_mono hin hr3 le_rfl
  · have hlt : (o.D.rank β).val*o.F+f.val < o.D.count*o.F := by
      have h1 := Nat.mul_le_mul_right o.F (show (o.D.rank β).val+1 ≤ o.D.count from (o.D.rank β).isLt)
      have h2 := f.isLt
      linarith only [h1, h2]
    rw [hs3 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩]
    exact hb2 β f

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
# H2 / Q3, marg `run` `pre`: setup, the `units` configuration (`mrc_cfg`)

`mrc_cfg`: the static hypotheses `MruCfg` of `mru_units` in the memory `μ` after `bases`/`bidx`
(which changed only `[bw, sm) ∪ [sc, ..)`), from the environment and the `dims` cells.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {cl : fam.Cls}

theorem mrc_mruKt {kt : ℕ} : mruKt fam pol cl kt F = kt+∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n := by
  unfold mruKt mruOff
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruCat fam pol cl i*mruPw fam i) F]
  simp [mruCat_fin, mruPw_fin]

theorem mrc_mruUm {um : ℕ} : mruUm fam pol cl um F = um+∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f := by
  unfold mruUm mruOff
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruDin fam cl i*mruCat fam pol cl i) F]
  simp [mruCat_fin, mruDin_fin]

theorem mrc_scr : ∑ i ∈ Finset.range F, mruScr fam i = ∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => mruScr fam i) F]
  simp [mruScr_fin]

variable {lim : Limits} {smp : fam.Smp pol} {X : MruP}

/-- `MruCfg` in a memory `μ` that agrees with `mem` below `top`, from the pieces. -/
theorem mrc_cfg {mem μ : ℕ → ℤ} {live r : Set ℤ} {us top sbt sm kt K Mq SC : ℕ}
    (hU : H2Q3MUnits fam pol cl mem live us top) (hSame : ∀ z < top, μ z = mem z) (hr : live ⊆ r)
    (hSmp : ∀ f : Fin F, ∃ sb : ℕ, mem (sbt+f.val) = (sb : ℤ) ∧ ((sbt+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt (fam.U f) (fam.uact pol cl f) (smp cl f) mem live sb top)
    (hsbt : sbt+F ≤ top)
    (hword : ∀ f, ((h2Q3SUnitWord (fam.U f).n (fam.U f).L : ℕ) : ℤ) ≤ lim.word)
    (hcat : ∀ f : Fin F, μ (sm+3*F+3*f.val+1) = (mrpCat fam pol cl f : ℕ) ∧
      ((sm+3*F+3*f.val+1 : ℕ) : ℤ) ∈ r)
    (hpw : ∀ f : Fin F, μ (sm+6*F+2*f.val+1) = ((5^(fam.U f).n : ℕ) : ℤ) ∧
      ((sm+6*F+2*f.val+1 : ℕ) : ℤ) ∈ r)
    (hdin : ∀ f : Fin F, μ (sm+f.val) = (h2Q3MDin fam cl f : ℕ) ∧ ((sm+f.val : ℕ) : ℤ) ∈ r)
    (htsm : top ≤ sm) (hus : us ≤ top) (hkt : sm+8*F ≤ kt)
    (hK : K = ∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)
    (hMq : Mq = ∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)
    (hSC : SC = ∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)
    (hsp : kt+K+Mq+SC ≤ lim.space) :
    MruCfg lim fam pol cl smp ⟨us, top, sbt, sm, kt, kt+K, kt+K+Mq, SC⟩ μ r where
  hU := mrc_units_frame hU hSame hr le_rfl
  hSmp := fun f => by
    obtain ⟨sb, e1, e2, e3⟩ := hSmp f
    exact ⟨sb, by show μ (sbt+f.val) = _; rw [hSame _ (by have := f.isLt; omega)]; exact e1, hr e2,
      mru_smpAt_frame e3 hSame hr le_rfl⟩
  hword := hword
  hcat := hcat
  hpw := hpw
  hdin := hdin
  top_sm := htsm
  us_top := hus
  sm_kt := hkt
  um_eq := by show kt+K = _; rw [mrc_mruKt, hK]
  sc_eq := by show kt+K+Mq = _; rw [mrc_mruUm]; show kt+K+Mq = kt+K+_; rw [hMq]
  SC_eq := by show SC = _; rw [mrc_scr, hSC]
  sp := by simpa using hsp
  sbt_top := hsbt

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
# H2 / Q3, marg `run` `pre`: block `setup` (`mrc_setup`)

`mrc_setup`: `bases ;; (32,33 := ..) ;; bidx ;; units ;; tail`, the whole of `h2q3mrSetup` (with the
corrected `mrpUnits`), from the state after `dims`. Post: registers `32 = kt+K`, `33 = sc`,
`34 = ∏ dout`, `35 = V = max IN OUT`, `36 = sc+SC`, `37 = sc+SC+V`, all others except `39..50` kept;
memory changed only in `[bw, sm) ∪ [kt, sc+SC+2V)` and the four `units` cell families; the word table
and `bi`; the unit tables (`MruTabs`); the buffers `[sc+SC, sc+SC+2V)` are `0` and live.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 8000000 in
/-- The `units` and `tail` part of `setup`, after `ab`. -/
theorem mrc_ut (A : H2Q3MAddr) {c4 c5 : ℕ} (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {μ : ℕ → ℤ} {r : Set ℤ} {us top sbt rr sm kt K Mq T4 T : ℕ} {σ : State}
    (cfg : MruCfg lim (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ)
      ⟨us, top, sbt, sm, kt, kt+K, kt+K+Mq, ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L⟩ μ r)
    (hσm : σ.mem = μ)
    (g3 : σ.loc 3 = us) (g16 : σ.loc 16 = o.F) (g24 : σ.loc 24 = (o.G.fam τ).L) (g25 : σ.loc 25 = sbt)
    (g26 : σ.loc 26 = rr) (g29 : σ.loc 29 = sm) (g30 : σ.loc 30 = kt) (g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ))
    (g32 : σ.loc 32 = ((kt+K : ℕ) : ℤ)) (g33 : σ.loc 33 = (kt+K+Mq : ℕ))
    (hmS : μ (rr+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ))
    (hLS : ((rr+2 : ℕ) : ℤ) ∈ r) (hrr : rr+3 ≤ lim.space) (hrs : rr+3 ≤ sm)
    (hsp2 : kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
      2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f) (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f)
      ≤ lim.space)
    (hT4 : 13*(2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f))+6+100 ≤ T4)
    (hT : mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+T4 ≤ T) :
    IEnds lim P d (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39)) σ r T fun σ' r' =>
      (∀ i, i ≠ 34 → i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 → i ≠ 43 → i ≠ 44 →
        i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 34 = ((∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f : ℕ) : ℤ) ∧
      σ'.loc 35 = ((max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      σ'.loc 36 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) : ℕ) : ℤ) ∧
      σ'.loc 37 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      (∀ y, (y < kt ∨ kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) ≤ y) →
        (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧
          y ≠ sm+6*o.F+2*f.val) → σ'.mem y = μ y) ∧
      (∀ z, kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ z →
        z < kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
          2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
          (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) →
        σ'.mem z = 0 ∧ (z : ℤ) ∈ r') ∧ r ⊆ r' ∧
      ∀ f : Fin o.F,
        MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ'.mem r'
          (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val)
          (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val) ∧
        σ'.mem (sm+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val : ℕ) ∧
        ((sm+o.F+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+3*o.F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*o.F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hc100 := hS.const_le
  set SC := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L with hSCdef
  set IN := ∏ f, h2Q3MDin (o.G.fam τ) cl f with hINdef
  set OUT := ∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f with hOUTdef
  have hout : ((OUT : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by have := le_max_right IN OUT; omega : OUT ≤ lim.space)) hspw
  have hsmkt : sm+8*o.F ≤ kt := cfg.sm_kt
  refine IEnds.seqC (mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5)
    (mru_units A hKT hUM hS hd cfg g3 g16 g24 g25 g29 g30 g32 g33 hσm hout) ?_ (by omega)
  rintro σ4 r4 ⟨hl4, h34, hm4, hr4, htb⟩
  have hm4' : ∀ y, (y < kt ∨ kt+K+Mq+SC ≤ y) → (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧
      y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧ y ≠ sm+6*o.F+2*f.val) → σ4.mem y = μ y := hm4
  have hmS4 : σ4.mem (rr+2) = (SC : ℤ) := by
    rw [hm4' (rr+2) (Or.inl (by omega)) (fun f => ⟨by omega, by omega, by omega, by omega⟩)]; exact hmS
  have hl4' : ∀ i, 26 ≠ i → True := fun _ _ => trivial
  refine (mrs_tail A hS (by omega) hZ (σ := σ4) (r := r4) (rr := rr) (sc := kt+K+Mq) (SC := SC)
    (IN := IN) (OUT := OUT) (T := T-mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5)
    (by rw [hl4 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g26)
    (by rw [hl4 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g31)
    (by rw [hl4 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)]; exact g33)
    h34 hmS4 (hr4 hLS) hrr (by omega) (by omega)).mono (le_refl _) ?_
  rintro σ5 r5 ⟨hl5, h35, h36, h37, hm5, hr5, hz5⟩
  refine ⟨fun i a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_, ?_, h35, h36, h37,
    ?_, fun z hz1 hz2 => ?_, hr4.trans hr5, fun f => ?_⟩
  · rw [hl5 i a35 a36 a37 a39]; exact hl4 i a34 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50
  · rw [hl5 34 (by omega) (by omega) (by omega) (by omega)]; exact h34
  · intro y hy hf
    rw [hm5]
    simp only [m3zeroMem]
    rw [if_neg (by omega)]
    exact hm4' y (by omega) hf
  · refine ⟨?_, hz5 z hz1 (by omega)⟩
    rw [hm5]; simp only [m3zeroMem]; rw [if_pos ⟨hz1, by omega⟩]
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := htb f
    have fl := f.isLt
    have hscF : kt+K+Mq = mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) o.F := cfg.sc_eq
    have hkF : kt+K = mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt o.F := cfg.um_eq
    have hk1 := mruOff_mono (fun i => mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i*mruPw (o.G.fam τ) i)
      kt (show f.val+1 ≤ o.F by omega)
    have hk2 := mruOff_succ (fun i => mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i*mruPw (o.G.fam τ) i)
      kt f.val
    have hu1 := mruOff_mono (fun i => mruDin (o.G.fam τ) cl i*mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i)
      (kt+K) (show f.val+1 ≤ o.F by omega)
    have hu2 := mruOff_succ (fun i => mruDin (o.G.fam τ) cl i*mruCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl i)
      (kt+K) f.val
    simp only [mruCat_fin, mruPw_fin, mruDin_fin] at hk2 hu2
    have hsame5 : ∀ y, y < kt+K+Mq+SC → σ5.mem y = σ4.mem y := fun y hy => by
      rw [hm5]; simp only [m3zeroMem]; rw [if_neg (by omega)]
    have hkr : mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val +
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length*5^((o.G.fam τ).U f).n
        ≤ kt+K := by
      have e1 : mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f =
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length := rfl
      rw [e1] at hk2
      unfold mruKt at hkF ⊢
      omega
    have hur : mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val +
        (h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).length*
          (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length
        ≤ kt+K+Mq := by
      have e1 : mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f =
        (((o.G.fam τ).U f).catalog ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f).j).length := rfl
      have e2 : h2Q3MDin (o.G.fam τ) cl f =
        (h2Q3MProf ((o.G.fam τ).U f) ((o.G.fam τ).clsρ cl f)).length := rfl
      rw [e1, e2] at hu2
      unfold mruUm at hscF ⊢
      omega
    refine ⟨t1.frame hr5 (fun y a b => hsame5 y (lt_of_lt_of_le b (le_trans hkr (by omega))))
        (fun y a b => hsame5 y (lt_of_lt_of_le b (le_trans hur (by omega)))),
      ?_, ?_, ?_, ?_, hr5 t6, hr5 t7, hr5 t8, hr5 t9⟩
    · rw [hsame5 _ (by omega)]; exact t2
    · rw [hsame5 _ (by omega)]; exact t3
    · rw [hsame5 _ (by omega)]; exact t4
    · rw [hsame5 _ (by omega)]; exact t5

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
# H2 / Q3, marg `run` `pre`: block `setup` composed (`mrc_setup`)

`mrc_setup`: `bases ;; (32,33 := ..) ;; bidx ;; units ;; tail` from the state after `dims`
(`mrc_ab` then `mrc_ut`). Layout: `bw = rr+4`, `bi = bw+count·F+sites`, `sm = bi+count`, `kt = sm+8F`,
`sc = kt+K+Mq` (`K, Mq, SC` the three sums at `rr, rr+1, rr+2`). Post: registers `32 = kt+K`,
`33 = sc`, `34 = ∏ dout`, `35 = V`, `36 = sc+SC`, `37 = sc+SC+V`, others except `39..50` kept; memory
changed only in `[bw, sm) ∪ [kt, sc+SC+2V)` and the four `units` cell families; the word table, `bi`
(`bi[r] = h2Q3MBIdx (W r)`, `W r = o.G.bw τ (rank⁻¹ r)`), the unit tables `MruTabs`; buffers zero and live.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open OmegaLite
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}

set_option maxHeartbeats 8000000 in
theorem mrc_setup (A : H2Q3MAddr) {c2 c3 c4 c5 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hZ : P[A.run+4]? = some h2q3m3Zero) (hS : Std lim) (hd : d+3 ≤ lim.depth)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp) (τ : Fin o.T)
    {cl : (o.G.fam τ).Cls} {mem : ℕ → ℤ} {live r : Set ℤ} {us top sbt rr bw bi sm kt K Mq sc T1 T2 T4 T : ℕ}
    {σ : State}
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live)
    (hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top)
    (htop : top ≤ rr) (hfr : o.fr₀ ≤ top) (hbw : bw = rr+4)
    (hbi : bi = bw+o.D.count*o.F+h2QSites x hp) (hsm : sm = bi+o.D.count) (hkt : kt = sm+8*o.F)
    (hsc : sc = kt+K+Mq)
    (hus : us ≤ top) (hws : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space)
    (hsame : ∀ y, (y < rr ∨ rr+3 ≤ y) → (y < sm ∨ sm+8*o.F ≤ y) →
      (y < kt ∨ kt+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y)
    (hr : live ⊆ r) (mK : σ.mem rr = (K : ℤ)) (mM : σ.mem (rr+1) = (Mq : ℤ))
    (LK : ((rr : ℕ) : ℤ) ∈ r) (LM : ((rr+1 : ℕ) : ℤ) ∈ r)
    (g0 : σ.loc 0 = o.r₀) (g3 : σ.loc 3 = us) (g11 : σ.loc 11 = o.D.count) (g16 : σ.loc 16 = o.F)
    (g22 : σ.loc 22 = τ.val) (g26 : σ.loc 26 = rr) (g27 : σ.loc 27 = bw) (g28 : σ.loc 28 = bi)
    (g30 : σ.loc 30 = kt)
    (h5 : (((5^(h2QSites x hp+1) : ℕ)) : ℤ) ≤ lim.word) (hτ : (τ.val : ℤ) ≤ lim.word)
    (hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word)
    (g24 : σ.loc 24 = (o.G.fam τ).L) (g25 : σ.loc 25 = sbt) (g29 : σ.loc 29 = sm)
    (g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ))
    (hsbt : sbt+o.F ≤ top)
    (hSmp : ∀ f : Fin o.F, ∃ sb : ℕ, mem (sbt+f.val) = (sb : ℤ) ∧ ((sbt+f.val : ℕ) : ℤ) ∈ live ∧
      H2Q3MSmpAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f) (o.smp τ cl f) mem live sb top)
    (hword : ∀ f, ((h2Q3SUnitWord ((o.G.fam τ).U f).n ((o.G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word)
    (hcat : ∀ f : Fin o.F, σ.mem (sm+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
      ((sm+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r)
    (hpw : ∀ f : Fin o.F, σ.mem (sm+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ) ∧
      ((sm+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r)
    (hdin : ∀ f : Fin o.F, σ.mem (sm+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧ ((sm+f.val : ℕ) : ℤ) ∈ r)
    (hK : K = ∑ f : Fin o.F, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n)
    (hMq : Mq = ∑ f : Fin o.F, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f)
    (hmS : σ.mem (rr+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ))
    (hLS : ((rr+2 : ℕ) : ℤ) ∈ r) (hrr : rr+3 ≤ lim.space)
    (hsp2 : sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
      2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f) (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f)
      ≤ lim.space)
    (hT4 : 13*(2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
      (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f))+6+100 ≤ T4)
    (hT1 : c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50 ≤ T1)
    (hT2 : c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100 ≤ T2) (hT : T1+T2+mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+T4 ≤ T) :
    IEnds lim P d (Stmt.cat (Stmt.cat (.call A.bases [v 0, v 22, v 27] 39)
      (.set 32 (v 30 +' M (v 26)) ;; .set 33 (v 32 +' M (v 26 +' k 1)) ;;
      .call A.bidx [v 3, v 16, v 27, v 28, v 11, v 33] 39))
      (Stmt.cat (mrpUnits A)
      (.set 35 (v 31) ;; .ite (.lt (v 31) (v 34)) (.set 35 (v 34)) .skip ;;
      .set 36 (v 33 +' M (v 26 +' k 2)) ;; .set 37 (v 36 +' v 35) ;;
      .call (A.run+4) [v 36, v 35 +' v 35] 39))) σ r T fun σ' r' =>
      (∀ i, i ≠ 32 → i ≠ 33 → i ≠ 34 → i ≠ 35 → i ≠ 36 → i ≠ 37 → i ≠ 39 → i ≠ 40 → i ≠ 41 → i ≠ 42 →
        i ≠ 43 → i ≠ 44 → i ≠ 45 → i ≠ 46 → i ≠ 47 → i ≠ 48 → i ≠ 49 → i ≠ 50 → σ'.loc i = σ.loc i) ∧
      σ'.loc 32 = ((kt+K : ℕ) : ℤ) ∧ σ'.loc 33 = (sc : ℤ) ∧
          σ'.loc 34 = ((∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f : ℕ) : ℤ) ∧
      σ'.loc 35 = ((max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      σ'.loc 36 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) : ℕ) : ℤ) ∧
      σ'.loc 37 = ((kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) : ℕ) : ℤ) ∧
      (∀ y, (y < bw ∨ sm ≤ y) → (y < kt ∨ kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
        2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
        (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) ≤ y) →
        (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧ y ≠ sm+3*o.F+3*f.val+2 ∧
          y ≠ sm+6*o.F+2*f.val) → σ'.mem y = σ.mem y) ∧
      (∀ z, kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ z →
        z < kt+K+Mq+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+
          2*max (∏ f, h2Q3MDin (o.G.fam τ) cl f)
          (∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f) →
        σ'.mem z = 0 ∧ (z : ℤ) ∈ r') ∧ r ⊆ r' ∧
      H2Q3SIn r' 0 (bw+o.D.count*o.F) bw (o.D.count*o.F) ∧
      (∀ (β : o.D.Base) (f : Fin o.F),
        σ'.mem (bw+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)) ∧
      H2Q3SIn r' 0 (bi+o.D.count) bi o.D.count ∧
      (∀ r : Fin o.D.count, σ'.mem (bi+r.val) =
        h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r) f)) ∧
      ∀ f : Fin o.F,
        MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
          ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ'.mem r'
          (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val)
          (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val) ∧
        σ'.mem (sm+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (kt+K) f.val : ℕ) ∧
        σ'.mem (sm+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
        σ'.mem (sm+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl kt f.val : ℕ) ∧
        ((sm+o.F+f.val : ℕ) : ℤ) ∈ r' ∧ ((sm+3*o.F+3*f.val : ℕ) : ℤ) ∈ r' ∧
        ((sm+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r' ∧ ((sm+6*o.F+2*f.val : ℕ) : ℤ) ∈ r' := by
  have hspw := hS.space_le
  have hsmkt : sm = bi+o.D.count := hsm
  refine IEnds.seqC (T1+T2) (mrc_ab A hB hBi hS hd o τ (T1 := T1) (T2 := T2) (T := T1+T2) hE hU htop hfr
    hbw hbi hsm hkt hsc (by omega) hws hsame hr mK mM LK LM g0 g3 g11 g16 g22 g26 g27 g28 g30 h5 hτ hprod
    hT1 hT2 le_rfl) ?_ (by omega)
  rintro σ3 r3 ⟨hl3, hk32, hk33, hs3, hr3, hin3, hbw3, hin3', hbv3⟩
  have hs3' : ∀ y, (y < bw ∨ sm ≤ y) → (y < sc ∨ sc+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) →
      σ3.mem y = σ.mem y := fun y h1 h2 => hs3 y ⟨h1, h2⟩
  have hSame3 : ∀ z < top, σ3.mem z = mem z := fun z hz => by
    rw [hs3' z (Or.inl (by omega)) (Or.inl (by omega))]
    exact hsame z (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  have hlive3 : live ⊆ r3 := hr.trans hr3
  have hsmkt' : sm+8*o.F ≤ kt := by omega
  have cfg := mrc_cfg (smp := o.smp τ) (sbt := sbt) (sm := sm) (kt := kt) (K := K)
    (Mq := Mq) (SC := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) hU hSame3 hlive3 hSmp hsbt hword
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hcat f).1,
      hr3 (hcat f).2⟩)
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hpw f).1,
      hr3 (hpw f).2⟩)
    (fun f => ⟨by rw [hs3' _ (Or.inr (by have := f.isLt; omega)) (Or.inl (by have := f.isLt; omega))]; exact (hdin f).1,
      hr3 (hdin f).2⟩)
    (by omega) hus hsmkt' hK hMq rfl (by omega)
  refine (mrc_ut A hKT hUM hS hd hZ o τ (σ := σ3) (r := r3) (μ := σ3.mem) (T := T-(T1+T2)) (T4 := T4)
    cfg rfl (by rw [hl3 3 (by omega) (by omega) (by omega)]; exact g3)
    (by rw [hl3 16 (by omega) (by omega) (by omega)]; exact g16)
    (by rw [hl3 24 (by omega) (by omega) (by omega)]; exact g24)
    (by rw [hl3 25 (by omega) (by omega) (by omega)]; exact g25)
    (by rw [hl3 26 (by omega) (by omega) (by omega)]; exact g26)
    (by rw [hl3 29 (by omega) (by omega) (by omega)]; exact g29)
    (by rw [hl3 30 (by omega) (by omega) (by omega)]; exact g30)
    (by rw [hl3 31 (by omega) (by omega) (by omega)]; exact g31) hk32 (by rw [hk33, hsc])
    (by rw [hs3' _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hmS) (hr3 hLS) hrr (by omega) (by rw [hsc] at hsp2; exact hsp2) hT4
    (by omega)).mono (le_refl _) ?_
  rintro σ' r' ⟨hl, h34, h35, h36, h37, hm, hz, hr', htb⟩
  have hmf : ∀ y, (y < kt) → (∀ f : Fin o.F, y ≠ sm+o.F+f.val ∧ y ≠ sm+3*o.F+3*f.val ∧
      y ≠ sm+3*o.F+3*f.val+2 ∧ y ≠ sm+6*o.F+2*f.val) → σ'.mem y = σ3.mem y := fun y hy hf => hm y (Or.inl hy) hf
  have hlow : ∀ y, y < sm → σ'.mem y = σ3.mem y := fun y hy => hmf y (by omega)
    (fun f => ⟨by omega, by omega, by omega, by omega⟩)
  refine ⟨fun i a32 a33 a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50 => ?_,
    ?_, ?_, h34, h35, h36, h37, fun y hy1 hy2 hf => ?_, hz, hr3.trans hr', ?_, fun β f => ?_, ?_,
    fun r => ?_, htb⟩
  · rw [hl i a34 a35 a36 a37 a39 a40 a41 a42 a43 a44 a45 a46 a47 a48 a49 a50]
    exact hl3 i a32 a33 a39
  · rw [hl 32 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk32
  · rw [hl 33 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hk33
  · rw [hm y hy2 hf]
    refine hs3' y hy1 ?_
    rcases hy2 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · exact h2q3s7c_in_mono hin3 hr' le_rfl
  · have hlt : (o.D.rank β).val*o.F+f.val < o.D.count*o.F := by
      have := (o.D.rank β).isLt; have := f.isLt; nl_lite
    rw [hlow _ (by omega)]
    exact hbw3 β f
  · exact h2q3s7c_in_mono hin3' hr' le_rfl
  · rw [hlow _ (by have := r.isLt; omega)]
    exact hbv3 r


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
# H2 / Q3, marg `run` `pre`: arithmetic of the layout (`mrc_ws_le`, `mrc_unitword_mono`)

`mrc_ws_le`: the layout of `setup` (`rr = w`, `bw = w+4`, ..., `sc = kt+K+Mq`, `+SC`, the two buffers
`2·max IN OUT`) fits `w + h2Q3MWs`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem mrc_unitword_mono {n m : ℕ} (L : ℕ) (h : n ≤ m) : h2Q3SUnitWord n L ≤ h2Q3SUnitWord m L := by
  unfold h2Q3SUnitWord
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by norm_num) (by omega))

section

variable {F : ℕ} {fam : Mix.UnitFam F} {pol : fam.Policy} {smp : fam.Smp pol} {cl : fam.Cls}

/-- The layout of `setup` fits the workspace bound `h2Q3MWs`. -/
theorem mrc_ws_le {count sites w : ℕ} (hsum : ∑ f, (fam.U f).n = sites) :
    w+4+count*F+sites+count+8*F+(∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)+
      (∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)+(∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)+
      2*max (∏ f, h2Q3MDin fam cl f) (∏ f, h2Q3MDout fam pol smp cl f) ≤
    w+h2Q3MWs fam pol smp cl count := by
  unfold h2Q3MWs
  have h8 : ∑ f : Fin F, (mrpCat fam pol cl f*5^(fam.U f).n+h2Q3MDin fam cl f*mrpCat fam pol cl f+
      h2Q3MScr (fam.U f).n fam.L+8) ≤ ∑ f : Fin F, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
        ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f)+
        h2Q3MScr (fam.U f).n fam.L) := by
    refine Finset.sum_le_sum fun f _ => ?_
    have e : mrpCat fam pol cl f = ((fam.U f).catalog (fam.uact pol cl f).j).length := rfl
    rw [e]
    have : ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f) =
      ((fam.U f).catalog (fam.uact pol cl f).j).length*5^(fam.U f).n+
      h2Q3MDin fam cl f*((fam.U f).catalog (fam.uact pol cl f).j).length := by ring
    omega
  have hl : ∑ f : Fin F, (mrpCat fam pol cl f*5^(fam.U f).n+h2Q3MDin fam cl f*mrpCat fam pol cl f+
      h2Q3MScr (fam.U f).n fam.L+8) = (∑ f : Fin F, mrpCat fam pol cl f*5^(fam.U f).n)+
      (∑ f : Fin F, h2Q3MDin fam cl f*mrpCat fam pol cl f)+(∑ f : Fin F, h2Q3MScr (fam.U f).n fam.L)+8*F := by
    simp only [Finset.sum_add_distrib]; simp [mul_comm]
  have e : count*(F+1) = count*F+count := by ring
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
# H2 / Q3, marg `run` `pre`: the input bundle and the state after `dims` (`MrcS1`)

`MrcIn`: the hypotheses of `h2Q3MR_pre` (after `intro`) as one structure.
`MrcRegs`: registers of MAIN after HDR, CLS, LAY. `MrcS1`: registers and memory after DIMS.
`mrc_dims_stage`: `h2q3mrDims` from `MrcRegs` (cost `60·ΣScr+100`).
Layout from `w`: `rr = w`, `bw = w+4`, `bi = bw+count·F+sites`, `sm = bi+count`, `kt = sm+8F`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The layout addresses. -/
def mrcBi (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := w+4+o.D.count*o.F+h2QSites x hp
def mrcSm (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := mrcBi o w+o.D.count
def mrcKt (o : H2Q3MObj C x hp) (w : ℕ) : ℕ := mrcSm o w+8*o.F

/-- The sample-table address of the class. -/
def mrcSbt (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  o.smpT+(τ.val*o.NC+h2Q3ClsCode (o.G.fam τ) cl)*o.F

/-- Registers after HDR, CLS, LAY. -/
structure MrcRegs (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us grp' a w : ℕ) (σ : State) : Prop where
  fr : ∀ i < 7, σ.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0
  g11 : σ.loc 11 = o.D.count
  g12 : σ.loc 12 = o.D.cols
  g13 : σ.loc 13 = o.D.tags
  g14 : σ.loc 14 = o.D.bank
  g16 : σ.loc 16 = o.F
  g17 : σ.loc 17 = o.grp
  g22 : σ.loc 22 = τ.val
  g24 : σ.loc 24 = (o.G.fam τ).L
  g25 : σ.loc 25 = mrcSbt o τ cl
  g26 : σ.loc 26 = w
  g27 : σ.loc 27 = (w+4 : ℕ)
  g28 : σ.loc 28 = mrcBi o w
  g29 : σ.loc 29 = mrcSm o w
  g30 : σ.loc 30 = mrcKt o w

/-- The input bundle: the hypotheses of `h2Q3MR_pre`. -/
structure MrcIn (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits) (d : ℕ)
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (s₀ s₁ us top grp' a w : ℕ) : Prop where
  hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live
  hS : Std lim
  hd : d+4 ≤ lim.depth
  hC : H2Q3MRCls o τ cl mem s₀ s₁
  hU : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) cl mem live us top
  hgf : o.fr₀ ≤ grp'
  hgt : grp'+4*o.ng ≤ top
  hta : top ≤ a
  haw : a+h2q3mrTot o s₀ s₁ ≤ w
  hws : w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ lim.space
  h5w : (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word)
  hBW : H2Q3MBankWord o.D mem lim
  hUW : ((h2Q3SUnitWord (h2QSites x hp) o.L : ℕ) : ℤ) ≤ lim.word
  hfix : H2Q3MROwnFix o mem

/-- State after DIMS. -/
structure MrcS1 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop where
  regs : MrcRegs o τ cl s₀ s₁ us grp' a w σ
  g31 : σ.loc 31 = ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ)
  mK : σ.mem w = ((∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  mM : σ.mem (w+1) = ((∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) : ℤ)
  mS : σ.mem (w+2) = ((∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L : ℕ) : ℤ)
  same : ∀ y, (y < w ∨ w+3 ≤ y) → (y < mrcSm o w ∨ mrcSm o w+8*o.F ≤ y) →
    (y < mrcKt o w ∨ mrcKt o w+(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ y) → σ.mem y = mem y
  hdin : ∀ f : Fin o.F, σ.mem (mrcSm o w+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+2*o.F+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  live : live ⊆ r
  LK : ((w : ℕ) : ℤ) ∈ r
  LM : ((w+1 : ℕ) : ℤ) ∈ r
  LS : ((w+2 : ℕ) : ℤ) ∈ r
  hlive : ∀ f : Fin o.F, ((mrcSm o w+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+2*o.F+f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r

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
# H2 / Q3, marg `run` `pre`: the `dims` stage (`mrc_dims_stage`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem MrcIn.hfr {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    o.fr₀ ≤ lim.space := by
  have h1 := I.hws
  have h2 : 0 ≤ h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := Nat.zero_le _
  have := I.hgf; have := I.hgt; have := I.hta; have := I.haw
  omega

theorem MrcIn.hF {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) : 1 ≤ o.F := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := I.hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  exact hF0

/-- The layout of `dims`: the memory it needs. -/
theorem mrc_dims_wsum {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
    {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) :
    mrcKt o w+∑ f, (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*(5^((o.G.fam τ).U f).n+
      h2Q3MDin (o.G.fam τ) cl f)+h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) ≤ lim.space := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have h := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have h2 : ∑ f, (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*(5^((o.G.fam τ).U f).n+
      h2Q3MDin (o.G.fam τ) cl f)+h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) =
      (∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n)+
      (∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f)+
      (∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L) := by
    simp only [Finset.sum_add_distrib, mul_add]
    rw [add_assoc, add_comm (∑ f, mrpCat _ _ cl f * h2Q3MDin _ cl f)]
    simp only [mul_comm]
    ring
  have := I.hws
  unfold mrcKt mrcSm mrcBi
  omega

set_option maxHeartbeats 4000000 in
theorem mrc_dims_stage (A : H2Q3MAddr) {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {τ : Fin o.T} {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (hRho : P[A.run+2]? = some h2q3m3Rho) (hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)))
    (hZ : P[A.run+4]? = some h2q3m3Zero) {σ : State}
    (hσm : σ.mem = mem) (R : MrcRegs o τ cl s₀ s₁ us grp' a w σ) :
    IEnds lim P d (h2q3mrDims A) σ live (60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)
      fun σ' r' => MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ' r' := by
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hS5 : ((5^((∑ f, ((o.G.fam τ).U f).n)+1) : ℕ) : ℤ) ≤ lim.word := by rw [hsum]; exact I.h5w
  have hg3 : σ.loc 3 = us := by rw [R.fr 3 (by norm_num)]; rfl
  refine (mrp_dims A I.hS (by have := I.hd; omega) hRho hNt hZ (rr := w) (sm := mrcSm o w)
    (kt := mrcKt o w) (σ := σ) I.hU I.hF (by have := I.hta; have := I.hgt; have := I.haw; omega)
    (by unfold mrcSm mrcBi; omega) (by unfold mrcKt; omega) (mrc_dims_wsum I) hS5 hσm hg3 R.g16
    R.g24 R.g26 R.g29 R.g30).mono le_rfl ?_
  rintro σ' r' ⟨hl, h31, mK, mM, mS, hm, hdd, lv, c0, c1, c2, c3⟩
  have hk : ∀ i, i < 31 → σ'.loc i = σ.loc i := fun i hi => hl i (Or.inl hi)
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h31, mK, mM, mS, hm,
    fun f => ?_, lv, c0, c1, c2, fun f => ?_⟩
  · rw [hk i (by omega)]; exact R.fr i hi
  · rw [hk 11 (by omega)]; exact R.g11
  · rw [hk 12 (by omega)]; exact R.g12
  · rw [hk 13 (by omega)]; exact R.g13
  · rw [hk 14 (by omega)]; exact R.g14
  · rw [hk 16 (by omega)]; exact R.g16
  · rw [hk 17 (by omega)]; exact R.g17
  · rw [hk 22 (by omega)]; exact R.g22
  · rw [hk 24 (by omega)]; exact R.g24
  · rw [hk 25 (by omega)]; exact R.g25
  · rw [hk 26 (by omega)]; exact R.g26
  · rw [hk 27 (by omega)]; exact R.g27
  · rw [hk 28 (by omega)]; exact R.g28
  · rw [hk 29 (by omega)]; exact R.g29
  · rw [hk 30 (by omega)]; exact R.g30
  · obtain ⟨e1, e2, e3, e4⟩ := hdd f
    exact ⟨e1, e2, e3, e4⟩
  · obtain ⟨e1, e2, e3, e4⟩ := c3 f
    exact ⟨e1, e2, e3, e4⟩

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
# H2 / Q3, marg `run` `pre`: the `setup` stage (`mrc_setup_stage`) and the state `MrcS2`

`MrcS2`: registers and memory after SETUP (`kt₀ = mrcKt`, `um₀ = kt₀+K`, `sc = um₀+Mq`, `a₁ = sc+ΣScr`,
`a₂ = a₁+V`). Memory is `mem` below `w` and from `w+Ws` on.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The sums of the layout. -/
def mrcK (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f*5^((o.G.fam τ).U f).n
def mrcMq (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∑ f, h2Q3MDin (o.G.fam τ) cl f*mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f
def mrcSC (o : H2Q3MObj C x hp) (τ : Fin o.T) : ℕ := ∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L
def mrcIN (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ := ∏ f, h2Q3MDin (o.G.fam τ) cl f
def mrcOUT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ :=
  ∏ f, h2Q3MDout (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl f
def mrcV (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) : ℕ := max (mrcIN o τ cl) (mrcOUT o τ cl)
/-- `a₁ = sc+ΣScr`. -/
def mrcA1 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (w : ℕ) : ℕ :=
  mrcKt o w+mrcK o τ cl+mrcMq o τ cl+mrcSC o τ

/-- State after SETUP. -/
structure MrcS2 (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (mem : ℕ → ℤ)
    (live : Set ℤ) (s₀ s₁ us grp' a w : ℕ) (σ : State) (r : Set ℤ) : Prop where
  regs : MrcRegs o τ cl s₀ s₁ us grp' a w σ
  g31 : σ.loc 31 = mrcIN o τ cl
  g34 : σ.loc 34 = mrcOUT o τ cl
  g35 : σ.loc 35 = mrcV o τ cl
  g36 : σ.loc 36 = mrcA1 o τ cl w
  g37 : σ.loc 37 = mrcA1 o τ cl w+mrcV o τ cl
  low : ∀ y, y < w → σ.mem y = mem y
  high : ∀ y, w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count ≤ y → σ.mem y = mem y
  live : live ⊆ r
  buf : ∀ z, mrcA1 o τ cl w ≤ z → z < mrcA1 o τ cl w+2*mrcV o τ cl → σ.mem z = 0 ∧ (z : ℤ) ∈ r
  bw_in : H2Q3SIn r 0 (w+4+o.D.count*o.F) (w+4) (o.D.count*o.F)
  bw_val : ∀ (β : o.D.Base) (f : Fin o.F),
    σ.mem (w+4+(o.D.rank β).val*o.F+f.val) = (h2Q3WordCode (o.G.bw τ β f) : ℤ)
  bi_in : H2Q3SIn r 0 (mrcBi o w+o.D.count) (mrcBi o w) o.D.count
  bi_val : ∀ r' : Fin o.D.count, σ.mem (mrcBi o w+r'.val) =
    h2Q3MBIdx (o.G.fam τ) cl (fun f => o.G.bw τ ((mrcRankE o.D).symm r') f)
  tabs : ∀ f : Fin o.F,
    MruTabs ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ)) cl f)
      ((o.G.fam τ).clsρ cl f) (o.smp τ cl f) σ.mem r
      (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w) f.val)
      (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w+mrcK o τ cl) f.val)
  cells : ∀ f : Fin o.F,
    σ.mem (mrcSm o w+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+o.F+f.val) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
    σ.mem (mrcSm o w+2*o.F+f.val) = (h2Q3MDin (o.G.fam τ) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val) = (mruUm (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w+mrcK o τ cl) f.val : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+1) = (mrpCat (o.G.fam τ) (selPolicy C (o.sel τ)) cl f : ℕ) ∧
    σ.mem (mrcSm o w+3*o.F+3*f.val+2) = (mruDout (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) f.val : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val) = (mruKt (o.G.fam τ) (selPolicy C (o.sel τ)) cl (mrcKt o w) f.val : ℕ) ∧
    σ.mem (mrcSm o w+6*o.F+2*f.val+1) = ((5^((o.G.fam τ).U f).n : ℕ) : ℤ)
  clive : ∀ f : Fin o.F,
    ((mrcSm o w+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+o.F+f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+2*o.F+f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+3*o.F+3*f.val : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+3*o.F+3*f.val+1 : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+3*o.F+3*f.val+2 : ℕ) : ℤ) ∈ r ∧
    ((mrcSm o w+6*o.F+2*f.val : ℕ) : ℤ) ∈ r ∧ ((mrcSm o w+6*o.F+2*f.val+1 : ℕ) : ℤ) ∈ r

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
# H2 / Q3, marg `run` `pre`: facts from the environment used by `setup` (`mrc_env_*`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_famL (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) : (o.G.fam τ).L = o.L := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, -⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  exact (hLn τ).1

theorem mrc_r0_fr (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) : o.r₀+11 ≤ o.fr₀ := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, -⟩ := hrec
  exact hf11

/-- `τ` is below `r₀` (the sample table has `T·NC·F ≥ T` cells below `r₀`). -/
theorem mrc_tau_lt (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) : τ.val < o.r₀ := by
  obtain ⟨hn, source, plan, bb, hb, hrec⟩ := hE
  obtain ⟨hseg0, hd11, hf11, hbase, hpolAt, -, hsmpAt, -, hR, hNC⟩ := hrec
  obtain ⟨hfrd, hDict, hLn, -⟩ := hbase
  obtain ⟨hF0, -⟩ := hDict
  obtain ⟨hsmf, -, -⟩ := hsmpAt
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have h1 : o.T*1*1 ≤ o.T*o.NC*o.F := Nat.mul_le_mul (Nat.mul_le_mul le_rfl hNC1) hF0
  have := τ.isLt
  omega

theorem mrc_prod_din {F : ℕ} (fam : Mix.UnitFam F) (cl : fam.Cls) {sites : ℕ}
    (hsum : ∑ f, (fam.U f).n = sites) : ∏ f, h2Q3MDin fam cl f ≤ 5^sites := by
  rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun f _ => mrp_din_le cl f

theorem mrc_unit_word {F : ℕ} (fam : Mix.UnitFam F) {sites L : ℕ} (hL : fam.L = L)
    (hsum : ∑ f, (fam.U f).n = sites) (f : Fin F) :
    h2Q3SUnitWord (fam.U f).n (fam.U f).L ≤ h2Q3SUnitWord sites L := by
  have h1 : (fam.U f).n ≤ sites := by
    rw [← hsum]; exact Finset.single_le_sum (f := fun f => (fam.U f).n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  have h2 : (fam.U f).L = L := by rw [← hL]; exact (fam.hL f)
  rw [h2]
  exact mrc_unitword_mono L h1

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
# H2 / Q3, marg `run` `pre`: the `setup` stage (`mrc_setup_stage`)

From `MrcS1` (after DIMS) to `MrcS2` (after SETUP). Clock `mrcSetupT`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The clock of `setup`. -/
def mrcSetupT (o : H2Q3MObj C x hp) (τ : Fin o.T) (cl : (o.G.fam τ).Cls) (c2 c3 c4 c5 : ℕ) : ℕ :=
  (c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50)+
  (c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100)+
  mruUnitsT (o.G.fam τ) (selPolicy C (o.sel τ)) cl (o.smp τ) c4 c5+
  (13*(2*max (mrcIN o τ cl) (mrcOUT o τ cl))+6+100)

set_option maxHeartbeats 8000000 in
theorem mrc_setup_stage (A : H2Q3MAddr) {c2 c3 c4 c5 : ℕ} (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P)
    (hBi : H2Q3MBidxSpec c3 A P) (hKT : H2Q3MKeyTabSpec c4 A P)
    (hUM : H2Q3MUmapSpec c5 A P) (hZ : P[A.run+4]? = some h2q3m3Zero)
    {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ}
    {τ : Fin o.T} {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) {σ : State} {r : Set ℤ}
    (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r) :
    IEnds lim P d (h2q3mrSetup A) σ r (mrcSetupT o τ cl c2 c3 c4 c5)
      fun σ' r' => MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ' r' := by
  have hS := I.hS
  have hsum := mrp_sum_n C Q Nb Mn ε ps o mem live I.hE τ
  have hws2 := mrc_ws_le (fam := o.G.fam τ) (pol := selPolicy C (o.sel τ)) (smp := o.smp τ) (cl := cl)
    (count := o.D.count) (w := w) hsum
  have hwsI := I.hws
  have htop : top ≤ w := by have := I.hta; have := I.haw; omega
  have hr0 := mrc_r0_fr o mem live I.hE
  have hsmp := mrc_smp C Q Nb Mn ε ps o mem live I.hE τ cl I.hC.1 (top := top) (by have := I.hgf; have := I.hgt; omega)
  have hus : us ≤ top := by
    have h := (I.hU ⟨0, I.hF⟩).1
    obtain ⟨catJ, catL, hcseg, hcin, -⟩ := h
    have := hcin.2.1
    omega
  have hspw := hS.space_le
  have hτ : (τ.val : ℤ) ≤ lim.word := by
    have := mrc_tau_lt o mem live I.hE τ
    have : τ.val ≤ lim.space := by have := I.hfr; omega
    exact le_trans (by exact_mod_cast this) hspw
  have hprod : (((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ I.h5w
    have h1 := mrc_prod_din (o.G.fam τ) cl hsum
    have h2 : 5^(h2QSites x hp) ≤ 5^(h2QSites x hp+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast le_trans h1 h2
  have hword : ∀ f, ((h2Q3SUnitWord ((o.G.fam τ).U f).n ((o.G.fam τ).U f).L : ℕ) : ℤ) ≤ lim.word :=
    fun f => le_trans (by exact_mod_cast mrc_unit_word (o.G.fam τ) (mrc_famL o mem live I.hE τ) hsum f) I.hUW
  have hg0 : σ.loc 0 = o.r₀ := by rw [S.regs.fr 0 (by norm_num)]; rfl
  have hg3 : σ.loc 3 = us := by rw [S.regs.fr 3 (by norm_num)]; rfl
  have hsmkt : mrcSm o w+8*o.F = mrcKt o w := rfl
  have key := mrc_setup (d := d) A hB hBi hKT hUM hZ hS (by have := I.hd; omega) o τ (cl := cl) (mem := mem)
    (live := live) (r := r) (us := us) (top := top) (sbt := mrcSbt o τ cl) (rr := w) (bw := w+4)
    (bi := mrcBi o w) (sm := mrcSm o w) (kt := mrcKt o w) (K := mrcK o τ cl) (Mq := mrcMq o τ cl)
    (sc := mrcKt o w+mrcK o τ cl+mrcMq o τ cl) (T1 := c2*((o.D.count+1)*(h2QSites x hp+1)^2)+50)
    (T2 := c3*((o.D.count+1)*(∑ f, (((o.G.fam τ).U f).n+2)+1)+∑ f, (((o.G.fam τ).U f).n+2)^2+
      o.F*((o.G.fam τ).L+1))+100)
    (T4 := 13*(2*max (mrcIN o τ cl) (mrcOUT o τ cl))+6+100)
    (T := mrcSetupT o τ cl c2 c3 c4 c5) (σ := σ) I.hE I.hU htop (by have := I.hgf; have := I.hgt; omega)
    rfl rfl rfl rfl rfl hus
    (by unfold mrcKt mrcSm mrcBi mrcK mrcMq; omega) S.same S.live S.mK S.mM S.LK S.LM
    hg0 hg3 S.regs.g11 S.regs.g16 S.regs.g22 S.regs.g26 S.regs.g27 S.regs.g28 S.regs.g30
    I.h5w hτ hprod S.regs.g24 S.regs.g25 S.regs.g29 S.g31
    (by have := hsmp.1; unfold mrcSbt; omega) hsmp.2 hword
    (fun f => ⟨(S.hdin f).2.2.1, S.hlive f |>.2.2.1⟩) (fun f => ⟨(S.hdin f).2.2.2, S.hlive f |>.2.2.2⟩)
    (fun f => ⟨(S.hdin f).1, S.hlive f |>.1⟩) rfl rfl S.mS S.LS
    (by have := I.hws; omega) (by unfold mrcKt mrcSm mrcBi mrcK mrcMq; omega)
    le_rfl le_rfl le_rfl le_rfl
  refine IEnds.setup_of_cat A (key.mono le_rfl ?_)
  rintro σ' r' ⟨hl, h32, h33, h34, h35, h36, h37, hm, hz, hr', hin1, hbw, hin2, hbi, htab⟩
  have hlk : ∀ i, i < 32 → σ'.loc i = σ.loc i := fun i hi =>
    hl i (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have hlo : ∀ y, y < w → σ'.mem y = mem y := fun y hy => by
    rw [hm y (Or.inl (by omega)) (Or.inl (by unfold mrcKt mrcSm mrcBi; omega))
      (fun f => ⟨by unfold mrcSm mrcBi; omega, by unfold mrcSm mrcBi; omega, by unfold mrcSm mrcBi; omega,
        by unfold mrcSm mrcBi; omega⟩)]
    exact S.same y (Or.inl hy) (Or.inl (by unfold mrcSm mrcBi; omega)) (Or.inl (by unfold mrcKt mrcSm mrcBi; omega))
  have hkeep : ∀ y, mrcSm o w ≤ y → y < mrcSm o w+8*o.F → (∀ f' : Fin o.F, y ≠ mrcSm o w+o.F+f'.val ∧
      y ≠ mrcSm o w+3*o.F+3*f'.val ∧ y ≠ mrcSm o w+3*o.F+3*f'.val+2 ∧ y ≠ mrcSm o w+6*o.F+2*f'.val) →
      σ'.mem y = σ.mem y := fun y h1 h2 h3 =>
    hm y (Or.inr h1) (Or.inl (by unfold mrcKt; omega)) h3
  refine ⟨⟨fun i hi => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, h34, h35, h36, h37,
    hlo, fun y hy => ?_, S.live.trans hr', fun z h1 h2 => hz z h1 h2, hin1, hbw, hin2, hbi,
    fun f => (htab f).1, fun f => ?_, fun f => ?_⟩
  · rw [hlk i (by omega)]; exact S.regs.fr i hi
  · rw [hlk 11 (by omega)]; exact S.regs.g11
  · rw [hlk 12 (by omega)]; exact S.regs.g12
  · rw [hlk 13 (by omega)]; exact S.regs.g13
  · rw [hlk 14 (by omega)]; exact S.regs.g14
  · rw [hlk 16 (by omega)]; exact S.regs.g16
  · rw [hlk 17 (by omega)]; exact S.regs.g17
  · rw [hlk 22 (by omega)]; exact S.regs.g22
  · rw [hlk 24 (by omega)]; exact S.regs.g24
  · rw [hlk 25 (by omega)]; exact S.regs.g25
  · rw [hlk 26 (by omega)]; exact S.regs.g26
  · rw [hlk 27 (by omega)]; exact S.regs.g27
  · rw [hlk 28 (by omega)]; exact S.regs.g28
  · rw [hlk 29 (by omega)]; exact S.regs.g29
  · rw [hlk 30 (by omega)]; exact S.regs.g30
  · rw [hlk 31 (by omega)]; exact S.g31
  · have hend : mrcA1 o τ cl w+2*mrcV o τ cl ≤
        w+h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count := by
      unfold mrcA1 mrcV mrcIN mrcOUT mrcSC mrcK mrcMq mrcKt mrcSm mrcBi; omega
    have hsmy : mrcKt o w+mrcK o τ cl+mrcMq o τ cl+mrcSC o τ+2*mrcV o τ cl ≤ y := hend.trans hy
    have e1 := hm y (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
      (Or.inr hsmy)
      (fun f => ⟨by unfold mrcKt mrcSm mrcBi at *; omega, by unfold mrcKt mrcSm mrcBi at *; omega,
        by unfold mrcKt mrcSm mrcBi at *; omega, by unfold mrcKt mrcSm mrcBi at *; omega⟩)
    rw [e1]
    exact S.same y (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
      (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega)) (Or.inr (by unfold mrcKt mrcSm mrcBi at *; omega))
  · have fl := f.isLt
    obtain ⟨t1, t2, t3, t4, t5, l1, l2, l3, l4⟩ := htab f
    have hk : ∀ y, mrcSm o w ≤ y → y < mrcSm o w+8*o.F → (∀ f' : Fin o.F, y ≠ mrcSm o w+o.F+f'.val ∧
        y ≠ mrcSm o w+3*o.F+3*f'.val ∧ y ≠ mrcSm o w+3*o.F+3*f'.val+2 ∧ y ≠ mrcSm o w+6*o.F+2*f'.val) →
        σ'.mem y = σ.mem y := hkeep
    refine ⟨?_, t2, ?_, t3, ?_, t4, t5, ?_⟩
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.2.1
    · rw [hk _ (by omega) (by omega) (fun f' => ⟨by have := f'.isLt; omega, by have := f'.isLt; omega,
        by have := f'.isLt; omega, by have := f'.isLt; omega⟩)]
      exact (S.hdin f).2.2.2
  · obtain ⟨t1, t2, t3, t4, t5, l1, l2, l3, l4⟩ := htab f
    exact ⟨hr' (S.hlive f).1, l1, hr' (S.hlive f).2.1, l2, hr' (S.hlive f).2.2.1, l3, l4,
      hr' (S.hlive f).2.2.2⟩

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
# H2 / Q3, marg `run` `pre`: the dimension facts behind the volume bounds

`∏ din ≤ MargIn`, `∏ dout ≤ MargOut`, and `MargCat = Σ_f |catalog|`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- A filter of `allWords` has the length of the card of its subtype. -/
theorem mrc_len_filter (n : ℕ) (P : Word n → Prop) [DecidablePred P] :
    ((allWords n).filter fun w => P w).length = Fintype.card {w : Word n // P w} := by
  rw [Fintype.card_subtype, ← List.toFinset_card_of_nodup ((nodup_allWords n).filter _)]
  congr 1
  ext w
  simp [mem_allWords]

theorem mrc_in_le {F : ℕ} (fam : UnitFam F) (c : fam.Cls) :
    ∏ f, h2Q3MDin fam c f ≤ h2Q3MargIn fam c := by
  refine le_of_eq ?_
  unfold h2Q3MDin h2Q3MProf h2Q3MargIn
  simp_rw [mrc_len_filter]
  rw [← Fintype.card_pi]
  exact Fintype.card_congr Equiv.subtypePiEquivPi.symm

open Classical in
theorem mrc_slots_le (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (h2Q3MSlots U A ρ S).length ≤
      ∑ g : A.Grp S, Fintype.card {κ : UnitAct.RawKey U // A.FitsG ρ S g κ} := by
  unfold h2Q3MSlots
  rw [List.length_flatMap, Fintype.sum_option]
  refine le_add_left ?_
  rw [Fintype.sum_sigma]
  simp only [List.length_map]
  rw [← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [mrc_len_filter, ← Fintype.card_sigma]
  refine Fintype.card_le_of_injective
    (fun γ => ⟨⟨γ.2.choose, List.mem_toFinset.2 γ.2.choose_spec.1⟩,
      ⟨(γ.1, A.canonKey ρ), γ.2.choose_spec.2⟩⟩) ?_
  intro a b h
  have h2 := congrArg (fun x => x.2.1.1) h
  exact Subtype.ext h2

theorem mrc_out_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (c : fam.Cls) :
    ∏ f, h2Q3MDout fam pol smp c f ≤ h2Q3MargOut fam pol smp c := by
  unfold h2Q3MDout h2Q3MargOut
  exact Finset.prod_le_prod' fun f _ => mrc_slots_le _ _ _ _

theorem mrc_cat_eq {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) :
    h2Q3MargCat fam pol c = ∑ f, mrpCat fam pol c f := by
  unfold h2Q3MargCat mrpCat
  simp only [UnitAct.Pre, Fintype.card_fin]

theorem mrc_cat_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) (f : Fin F) :
    mrpCat fam pol c f ≤ h2Q3MargCat fam pol c := by
  rw [mrc_cat_eq]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run` `pre`: the `keyTab` list-length bound (`h2q3mrKT ≤ 3·Σ h2Q3SUW`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem mrc_kt_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol) (cl : fam.Cls)
    (hS : ∀ f p, (smp cl f p).length ≤ 5^(fam.U f).n+5^(fam.U f).n*5^(fam.U f).n) :
    ∑ f, ((fam.U f).n+1)*(fam.L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*2^(fam.U f).n ≤
      3*∑ f, h2Q3SUW (fam.U f) := by
  have key : ∀ f, ((fam.U f).n+1)*(fam.L+2)*(∑ p : (fam.uact pol cl f).Pre, (smp cl f p).length)*
      2^(fam.U f).n ≤ 3*h2Q3SUW (fam.U f) := by
    intro f
    set U := fam.U f with hU
    set A := fam.uact pol cl f with hA
    have hLf : fam.L = U.L := (fam.hL f).symm
    have hcat : (U.catalog A.j).length ≤ h2Q3SCatS U :=
      Finset.single_le_sum (f := fun t => (U.catalog t).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le A.hj))
    have h5 : 5^U.n ≤ 25^U.n := Nat.pow_le_pow_left (by norm_num) _
    have h55 : 5^U.n*5^U.n = 25^U.n := by rw [← mul_pow] ; norm_num
    have hB : 5^U.n+5^U.n*5^U.n ≤ 2*25^U.n := by omega
    have hsum : (∑ p : A.Pre, (smp cl f p).length) ≤ (U.catalog A.j).length*(2*25^U.n) := by
      calc _ ≤ ∑ _p : A.Pre, (2*25^U.n) := Finset.sum_le_sum (fun p _ => (hS f p).trans hB)
        _ = _ := by simp [UnitAct.Pre]; rfl
    have h50 : 25^U.n*2^U.n = 50^U.n := by rw [← mul_pow]; norm_num
    have h625 : 50^U.n ≤ 625^U.n := Nat.pow_le_pow_left (by norm_num) _
    have hn1 : U.n+1 ≤ (U.n+1)^2 := by nlinarith
    set c := (U.catalog A.j).length
    set K := h2Q3SCatS U
    have hcK : c ≤ K+1 := by omega
    calc (U.n+1)*(fam.L+2)*(∑ p : A.Pre, (smp cl f p).length)*2^U.n
        ≤ (U.n+1)*(U.L+2)*(c*(2*25^U.n))*2^U.n := by
          rw [hLf]; gcongr
      _ = (U.n+1)*(U.L+2)*(2*c)*(25^U.n*2^U.n) := by ring
      _ ≤ (U.n+1)^2*(U.L+2)*(2*(K+1))*625^U.n := by
          rw [h50]; gcongr
      _ ≤ 3*h2Q3SUW U := by
          unfold h2Q3SUW
          have : 0 ≤ (K+1)*(U.n+1)^2*(U.L+2)*625^U.n := Nat.zero_le _
          nlinarith
  calc _ ≤ ∑ f, 3*h2Q3SUW (fam.U f) := Finset.sum_le_sum (fun f _ => key f)
    _ = _ := by rw [Finset.mul_sum]

theorem mrc_kt_le' (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (cl : (o.G.fam τ).Cls)
    (hS : ∀ f p, (o.smp τ cl f p).length ≤
      5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n) :
    h2q3mrKT o τ cl ≤ 3*∑ f, h2Q3SUW ((o.G.fam τ).U f) := by
  have := mrc_kt_le (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl hS
  rw [mrc_famL o mem live hE τ] at this
  exact this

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
# H2 / Q3, bank F1a band: the driver `bTop` (the plan facts with the shift count `R`)

The facts of `h2q3k1ag_facts` together with `R = mem[fb+1] = |shiftsR|` (a copy of its proof).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

theorem h2q3k1atr_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc) :
    ∃ F : H2G1Rec ps plan mem live o.r₀ oc, mem (F.fb+1) = (plan.shiftsR.length : ℤ) ∧
      ((F.fb+1 : ℕ) : ℤ) ∈ live := by
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtx, -⟩ := hRed
  obtain ⟨fr0, stop, hPI⟩ := hCtx
  obtain ⟨hSI, -, hstopctx, hSegC, hSpC, -⟩ := hPI
  obtain ⟨-, hPS, hPG, -⟩ := hSI
  obtain ⟨lp, rpp, rc, rp, hSegP, hL1, hR1, hreg, hSegReg, p1, p2, p3, p4, hSpP⟩ := hPS
  have hfbv : mem₀ (ctx+12) = ((freeBase x hp fr0 : ℕ) : ℤ) := by
    have := hSegC 12 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using this
  have hpc : plan.regions.card ≤ ps.pairC := hPG.2.2.2.2.2.1
  have hrcle : rc ≤ ps.pairC := by rw [hreg, Finset.card_range] at hpc; exact hpc
  have tr : ∀ z < oc, ∀ v : ℤ, mem₀ z = v → ((z : ℕ) : ℤ) ∈ live₀ → mem z = v ∧ ((z : ℕ) : ℤ) ∈ live :=
    fun z hz v h1 h2 => ⟨by rw [hbel z hz]; exact h1, hlv h2⟩
  have hlz : ∀ z, freeBase x hp fr0 ≤ z → z < stop → ((z : ℕ) : ℤ) ∈ live₀ := fun z h1 h2 => by
    have := hSpP ((z - freeBase x hp fr0 : ℕ) : ℤ) (by positivity) (by omega)
    rwa [show (freeBase x hp fr0 : ℤ) + ((z - freeBase x hp fr0 : ℕ) : ℤ) = ((z : ℕ) : ℤ) by
      push_cast [Nat.cast_sub h1]; ring] at this
  have bo : ctx+14 ≤ oc := by omega
  have sg : ∀ i, (hi : i < 6) → mem₀ (freeBase x hp fr0 + i) =
      (([plan.shiftsL.length,plan.shiftsR.length,lp,rpp,rc,rp] : List ℕ).getD i 0 : ℕ) := by
    intro i hi
    have := hSegP i (by simpa using hi)
    rw [this]; interval_cases i <;> simp
  have hsc : ∀ i < 6, ((freeBase x hp fr0 + i : ℕ) : ℤ) ∈ live₀ := fun i hi => hlz _ (by omega) (by omega)
  refine ⟨⟨o.rw, o.r₁, ctx, freeBase x hp fr0, stop, lp, rpp, rc, rp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hreg, hrcle, ?_, ?_, ?_, ?_, ?_, by omega, by omega, by omega, by omega, bo, hstopctx, by omega, hPG.1, hPG.2.1⟩, ?_, ?_⟩
  · exact tr _ (by omega) _ hrf.1 (by simpa using hSp 1 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSegW 1 (by simp)) ?_
    simpa using hSpW 1 (by norm_num) (by norm_num)
  · refine tr _ (by omega) _ (by simpa using hSegR 1 (by simp)) ?_
    simpa using hSpR 1 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ hfbv (by simpa using hSpC 12 (by norm_num) (by norm_num))
  · refine tr _ (by omega) _ (by simpa using hSeg 7 (by simp)) ?_
    simpa using hSp 7 (by norm_num) (by norm_num)
  · exact tr _ (by omega) _ (by simpa using sg 4 (by norm_num)) (hsc 4 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 5 (by norm_num)) (hsc 5 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 2 (by norm_num)) (hsc 2 (by norm_num))
  · exact tr _ (by omega) _ (by simpa using sg 3 (by norm_num)) (hsc 3 (by norm_num))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 0 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 1 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro q hq
    have := hSegReg q (by simpa [hreg] using hq) 2 (by simp)
    exact tr _ (by omega) _ (by simpa using this) (hlz _ (by omega) (by omega))
  · intro t ht
    have := hL1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))
  · intro t ht
    have := hR1 ⟨t,ht⟩
    exact tr _ (by omega) _ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht] using this)
      (hlz _ (by omega) (by omega))
  · exact (tr _ (by omega) _ (by simpa using sg 1 (by norm_num)) (hsc 1 (by norm_num))).1
  · exact (tr _ (by omega) _ (by simpa using sg 1 (by norm_num)) (hsc 1 (by norm_num))).2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the arithmetic (small contexts)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2xa_space {M pw out sp : ℕ} (hsp : out+(2^M+3*M) ≤ sp) (hpsp : pw+(M+1) ≤ sp) :
    pw+M ≤ sp ∧ out+2^M+M ≤ sp ∧ out+2^M+M+M ≤ sp ∧ out+2^M+M+M+M ≤ sp := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem h2xa_dis {M pw out : ℕ} (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) :
    (out+2^M+M ≤ pw ∨ pw+M ≤ out+2^M) ∧ (out+2^M+M+M ≤ pw ∨ pw+M ≤ out+2^M+M) ∧
    (out+2^M+M+M+M ≤ pw ∨ pw+M ≤ out+2^M+M+M) := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_⟩ <;> omega


theorem h2xa_store {M pw out j : ℕ} (hj : j < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) :
    (out+j < pw ∨ pw+M ≤ out+j) ∧ (out+j < out+2^M+M ∨ out+2^M+M+M ≤ out+j) ∧
    (out+j < out+2^M+M+M ∨ out+2^M+M+M+M ≤ out+j) ∧ out+j < out+2^M ∧ out+j < out+(2^M+3*M) := by
  have := Nat.two_pow_pos M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem h2xa_idx {M out j sp : ℕ} (hj : j < 2^M) (hsp : out+(2^M+3*M) ≤ sp) : out+j < sp := by
  omega


theorem h2xa_fr2 {M out z : ℕ} (h : z < out ∨ out+(2^M+3*M) ≤ z) :
    z < out+2^M+M ∨ out+2^M+M+M ≤ z := by
  have := Nat.two_pow_pos M
  omega

theorem h2xa_fr3 {M out z : ℕ} (h : z < out ∨ out+(2^M+3*M) ≤ z) :
    z < out+2^M+M+M ∨ out+2^M+M+M+M ≤ z := by
  have := Nat.two_pow_pos M
  omega

theorem h2xa_cost {M N : ℕ} (hN : 1 ≤ N) :
    70*M+80 + ((80*M+60+8)*N+6) ≤ 400*(M*N+N) := by
  nlinarith [Nat.mul_le_mul_left M hN]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the loop invariant and one round
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant after `j` rounds. -/
def H2XI (M s pw out : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2XL σ M s pw out ∧
  GRd σ.mem r pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
  GRd σ.mem r (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
  GRd σ.mem r (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
  (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → σ.mem z = mem z) ∧ live ⊆ r ∧
  ∀ t < j, σ.mem (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r

theorem GRd.store {μ μ' : ℕ → ℤ} {r : Set ℤ} {p n q : ℕ} {f : ℕ → ℤ} (h : GRd μ r p n f)
    (hq : q < p ∨ p+n ≤ q) (ho : ∀ y, y ≠ q → μ' y = μ y) : GRd μ' (insert (q : ℤ) r) p n f :=
  fun t ht => ⟨by rw [ho _ (by omega)]; exact (h t ht).1, Set.mem_insert_of_mem _ (h t ht).2⟩

/-- After the bits call: the invariant minus the `A` array. -/
theorem h2xi_mid {M s pw out j : ℕ} {mem μ' : ℕ → ℤ} {live r r' : Set ℤ} {σ : State}
    (hI : H2XI M s pw out mem live j σ r)
    (hW : GWr σ.mem μ' r r' (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)))
    (hd : (out+2^M+M ≤ pw ∨ pw+M ≤ out+2^M)) (hj : j < 2^M) (hz : 0 < 2^M) :
    GRd μ' r' pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
    GRd μ' r' (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
    GRd μ' r' (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
    (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → μ' z = mem z) ∧ live ⊆ r' ∧
    ∀ t < j, μ' (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r' := by
  obtain ⟨-, rpw, rBs, rZ, hfr, hsub, hout⟩ := hI
  refine ⟨GRd.of_wr rpw hW hd.symm, GRd.of_wr rBs hW (Or.inr (by omega)), GRd.of_wr rZ hW (Or.inr (by omega)),
    fun z hz' => ?_, hsub.trans hW.2.2.1, fun t ht => ?_⟩
  · rw [hW.2.1 z (by omega), hfr z hz']
  · rw [hW.2.1 (out+t) (Or.inl (by omega))]
    exact ⟨(hout t ht).1, hW.2.2.1 (hout t ht).2⟩

/-- After the store. -/
theorem h2xi_fin {M s pw out j : ℕ} {mem μ μ' : ℕ → ℤ} {live r : Set ℤ} {σ : State}
    (hL : H2XL σ M s pw out)
    (h : GRd μ r pw M (fun t => ((2^t : ℕ) : ℤ)) ∧
      GRd μ r (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) ∧
      GRd μ r (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) ∧
      (∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → μ z = mem z) ∧ live ⊆ r ∧
      ∀ t < j, μ (out+t) = ((t ^^^ s : ℕ) : ℤ) ∧ ((out+t : ℕ) : ℤ) ∈ r)
    (hμ : σ.mem = μ') (hμ1 : μ' (out+j) = ((j ^^^ s : ℕ) : ℤ)) (ho : ∀ y, y ≠ out+j → μ' y = μ y)
    (hst : (out+j < pw ∨ pw+M ≤ out+j) ∧ (out+j < out+2^M+M ∨ out+2^M+M+M ≤ out+j) ∧
      (out+j < out+2^M+M+M ∨ out+2^M+M+M+M ≤ out+j) ∧ out+j < out+(2^M+3*M)) :
    H2XI M s pw out mem live (j+1) ⟨σ.loc, μ'⟩ (insert ((out+j : ℕ) : ℤ) r) := by
  obtain ⟨rpw, rBs, rZ, hfr, hsub, hout⟩ := h
  refine ⟨hL, rpw.store hst.1 ho, rBs.store hst.2.1 ho, rZ.store hst.2.2.1 ho, fun y hy => ?_,
    hsub.trans (Set.subset_insert _ _), fun t ht => ?_⟩
  · show μ' y = mem y
    rw [ho y (by omega), hfr y hy]
  · show μ' (out+t) = _ ∧ _
    by_cases htj : t = j
    · subst htj; exact ⟨hμ1, Set.mem_insert _ _⟩
    · rw [ho _ (by omega)]
      exact ⟨(hout t (by omega)).1, Set.mem_insert_of_mem _ (hout t (by omega)).2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, one loop round as an `IEnds`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xi_step {lim : Limits} {P : Program} {d b M s pw out : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hb1 : P[b+1]? = some l2gBitsBody) (hb2 : P[b+2]? = some l2gXorBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwM : ((2^M : ℕ) : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hs : s < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) (hsp : out+(2^M+3*M) ≤ lim.space)
    (hpsp : pw+(M+1) ≤ lim.space) {j : ℕ} (hj : j < 2^M) {σ : State} {r : Set ℤ}
    (h7 : σ.loc 7 = j) (hI : H2XI M s pw out mem live j σ r) :
    IEnds lim P d (h2xBody (b+1) (b+2)) σ r (80*M+60) (fun σ' r' => σ'.loc 7 = j ∧
      H2XI M s pw out mem live (j+1) { σ' with loc := Function.update σ'.loc 7 ((j : ℤ)+1) } r') := by
  have hsa := h2xa_space hsp hpsp
  have hda := h2xa_dis hdis
  have hst := h2xa_store hj hdis
  have hz : 0 < 2^M := Nat.two_pow_pos M
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  have h4 : (4 : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  have hI0 := hI
  obtain ⟨L, rpw, rBs, rZ, -⟩ := hI
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ := L
  unfold h2xBody
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ.mem μ' r r' (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)))
    (l2gBits_imeets hb1 hj rpw hsa.1 hsa.2.1 hda.1 hsw hwM)
    (.cons (ESR.var h7) (.cons (ESR.var x2) (.cons (ESR.var x4) (.cons (ESR.var x0) .nil)))) hd
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret μ1 r1 hR1 σ1 h9 hl1 hm1
  have hm1' : σ1.mem = μ1 := hm1
  have m1 := h2xi_mid hI0 hR1 hda.1 hj hz
  rw [← hm1'] at m1
  obtain ⟨m1a, m1b, m1c, m1d, m1e, m1f⟩ := m1
  have L1 : H2XL σ1 M s pw out := H2XL.of_loc ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ (Or.inr rfl) hl1
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ := L1
  have y7 : σ1.loc 7 = j := by rw [hl1 7 (by decide)]; exact h7
  have hAr : GRd σ1.mem r1 (out+2^M) M (fun t => ((l2gBit j t : ℕ) : ℤ)) := by
    rw [hm1']; exact hR1.rd
  refine IEnds.callG (x := 9) (T' := 42*M+12)
    (R := fun ret μ' r' => ret = ((j ^^^ s ^^^ 0 : ℕ) : ℤ) ∧ μ' = σ1.mem ∧ r' = r1)
    (l2gXor_imeets hb2 hj hs hz m1a hAr m1b m1c hsa.1 hsa.2.1 hsa.2.2.1 hsa.2.2.2 hsw hwM h4)
    (.cons (ESR.var y2) (.cons (ESR.var y4) (.cons (ESR.var y5) (.cons (ESR.var y6) (.cons (ESR.var y0) .nil)))))
    hd (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  rintro ret μ2 r2 ⟨hret, rfl, rfl⟩ σ2 h9' hl2 hm2
  have hm2' : σ2.mem = σ1.mem := hm2
  have L2 : H2XL σ2 M s pw out := H2XL.of_loc ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ (Or.inr rfl) hl2
  have z3 : σ2.loc 3 = out := L2.2.2.2.1
  have z7 : σ2.loc 7 = j := by rw [hl2 7 (by decide)]; exact y7
  have hxs : j ^^^ s ^^^ 0 = j ^^^ s := Nat.xor_zero _
  rw [hxs] at hret
  refine IEnds.l2vsStoreL (b := out+j)
    (ESR.addN (za := out) (zb := j) (ESR.var z3) (ESR.var z7) (hW _ (h2xa_idx hj hsp).le))
    (ESR.var (by rw [h9', hret]) : ESR lim σ2 _ (v 9) ((j ^^^ s : ℕ) : ℤ)) (h2xa_idx hj hsp)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro σf hlf hmf hof
  have f7 : σf.loc 7 = j := by rw [hlf]; exact z7
  have Lf : H2XL ⟨Function.update σf.loc 7 ((j : ℤ)+1), σf.mem⟩ M s pw out :=
    H2XL.of_loc (σ := σ2) L2 (Or.inl rfl) (fun y hy => by
      show Function.update σf.loc 7 ((j : ℤ)+1) y = σ2.loc y
      rw [Function.update_of_ne hy, hlf])
  refine ⟨f7, h2xi_fin (σ := ⟨Function.update σf.loc 7 ((j : ℤ)+1), σf.mem⟩) (μ := σ1.mem) (j := j)
    Lf ⟨m1a, m1b, m1c, m1d, m1e, m1f⟩ rfl hmf (fun y hy => by rw [hof y hy, hm2'])
    ⟨hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.2⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor`, the loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xi_loop {lim : Limits} {P : Program} {d b M s pw out : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hb1 : P[b+1]? = some l2gBitsBody) (hb2 : P[b+2]? = some l2gXorBody) (hd : d < lim.depth)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hwM : ((2^M : ℕ) : ℤ) ≤ lim.word) (h8 : (8 : ℤ) ≤ lim.word)
    (hs : s < 2^M) (hdis : pw+(M+1) ≤ out ∨ out+(2^M+3*M) ≤ pw) (hsp : out+(2^M+3*M) ≤ lim.space)
    (hpsp : pw+(M+1) ≤ lim.space) {σ : State} {r : Set ℤ}
    (hI : H2XI M s pw out mem live 0 σ r) :
    IEnds lim P d (Stmt.for 7 (v 8) (h2xBody (b+1) (b+2))) σ r ((80*M+60+8)*2^M+6)
      (fun σ' r' => H2XI M s pw out mem live (2^M) σ' r') := by
  obtain ⟨L, rest⟩ := hI
  have x8 := L.2.2.2.2.2.2.2
  refine IEnds.forVar (i := 7) (I := fun j σ' r' => H2XI M s pw out mem live j σ' r') (2^M)
    (fun _ => 80*M+60) ?_ ?_ ?_ ?_ hwM ?_
  · exact ⟨H2XL.of_loc (σ := σ) L (Or.inl rfl) (fun y hy => by
      show Function.update σ.loc 7 0 y = σ.loc y
      rw [Function.update_of_ne hy]), rest⟩
  · intro j σ' r' hj h7 hI'
    exact h2xi_step hb1 hb2 hd hsw hwM h8 hs hdis hsp hpsp hj h7 hI'
  · intro σ' r' _ hI'; exact hI'
  · intro j σ' r' hj h7 hI'
    exact ESR.var hI'.1.2.2.2.2.2.2.2
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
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
# H2 / Q3, bank F1a band: `h2q3k1at_xor` (the proof)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2xl_pw {mem : ℕ → ℤ} {live : Set ℤ} {pw n : ℕ} (hs : Seg mem pw (powList 2 n))
    (hd : oracleLightDenseSpan live pw (n : ℕ)) : GRd mem live pw n (fun t => ((2^t : ℕ) : ℤ)) := by
  intro t ht
  refine ⟨by simpa [powList] using hs t (by simpa using ht), ?_⟩
  have := hd t (by positivity) (by exact_mod_cast ht)
  simpa using this

set_option maxHeartbeats 8000000 in
theorem h2q3k1at_xor_prefix (b : ℕ) (P : Program) (hI : Installed P b (h2q3k1atXorLib b)) :
    H2Q3K1atXorSpec 400 b P := by
  have h0 : P[b]? = some (h2q3k1atXorBody (b+1) (b+2)) := by
    simpa [h2q3k1atXorLib] using hI 0 (by simp [h2q3k1atXorLib])
  have h1 : P[b+1]? = some l2gBitsBody := by
    simpa [h2q3k1atXorLib] using hI 1 (by simp [h2q3k1atXorLib])
  have h2 : P[b+2]? = some l2gXorBody := by
    simpa [h2q3k1atXorLib] using hI 2 (by simp [h2q3k1atXorLib])
  intro lim d M s pw out mem live hS hd hw hs hseg hden hdis hsp hpsp
  rw [show (M+1)*2^M = M*2^M+2^M by ring]
  have hMP : M ≤ M*2^M := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos M)
  refine IMeets.of_body h0 ?_
  unfold h2q3k1atXorBody
  have hc := h2xa_cost (M := M) (N := 2^M) (Nat.two_pow_pos M)
  generalize hY : (80*M+60+8)*2^M+6 = Y at hc
  refine IEnds.mono (T := 70*M+80+Y) ?_ hc (fun _ _ h => h)
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hS.space_le
  have hN : 2^M ≤ 2^M+3*M := by omega
  have hMN : M ≤ 2^M := (Nat.lt_two_pow_self).le
  have hwN : ∀ z : ℕ, z ≤ 2^(M+1) → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have hpwM := h2xl_pw hseg hden
  set σ0 : State := ⟨frame [(M : ℤ),(s : ℤ),(pw : ℤ),(out : ℤ)], mem⟩ with hσ0
  have f0 : σ0.loc 0 = M := by simp [hσ0, frame]
  have f1 : σ0.loc 1 = s := by simp [hσ0, frame]
  have f2 : σ0.loc 2 = pw := by simp [hσ0, frame]
  have f3 : σ0.loc 3 = out := by simp [hσ0, frame]
  have hpM := hpwM M (by omega)
  refine IEnds.setG (x := 8) (z := ((2^M : ℕ) : ℤ))
    (ESR.load (ESR.addN (za := pw) (zb := M) (ESR.var f2) (ESR.var f0) (hW _ (by omega))) (by omega) hpM.1 hpM.2)
    (by simp only [Expr.cost]; omega) fun σ1 h8 hl1 hm1 => ?_
  have g0 : σ1.loc 0 = M := by rw [hl1 0 (by decide)]; exact f0
  have g1 : σ1.loc 1 = s := by rw [hl1 1 (by decide)]; exact f1
  have g2 : σ1.loc 2 = pw := by rw [hl1 2 (by decide)]; exact f2
  have g3 : σ1.loc 3 = out := by rw [hl1 3 (by decide)]; exact f3
  have hm1' : σ1.mem = mem := hm1
  refine IEnds.setG (x := 4) (z := ((out+2^M : ℕ) : ℤ))
    (ESR.addN (za := out) (zb := 2^M) (ESR.var g3) (ESR.var h8) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 h4 hl2 hm2 => ?_
  have k0 : σ2.loc 0 = M := by rw [hl2 0 (by decide)]; exact g0
  have k1 : σ2.loc 1 = s := by rw [hl2 1 (by decide)]; exact g1
  have k2 : σ2.loc 2 = pw := by rw [hl2 2 (by decide)]; exact g2
  have k3 : σ2.loc 3 = out := by rw [hl2 3 (by decide)]; exact g3
  have k8 : σ2.loc 8 = ((2^M : ℕ) : ℤ) := by rw [hl2 8 (by decide)]; exact h8
  refine IEnds.setG (x := 5) (z := ((out+2^M+M : ℕ) : ℤ))
    (ESR.addN (za := out+2^M) (zb := M) (ESR.var h4) (ESR.var k0) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 h5 hl3 hm3 => ?_
  have l0 : σ3.loc 0 = M := by rw [hl3 0 (by decide)]; exact k0
  have l1 : σ3.loc 1 = s := by rw [hl3 1 (by decide)]; exact k1
  have l2 : σ3.loc 2 = pw := by rw [hl3 2 (by decide)]; exact k2
  have l3 : σ3.loc 3 = out := by rw [hl3 3 (by decide)]; exact k3
  have l4 : σ3.loc 4 = ((out+2^M : ℕ) : ℤ) := by rw [hl3 4 (by decide)]; exact h4
  have l8 : σ3.loc 8 = ((2^M : ℕ) : ℤ) := by rw [hl3 8 (by decide)]; exact k8
  refine IEnds.setG (x := 6) (z := ((out+2^M+M+M : ℕ) : ℤ))
    (ESR.addN (za := out+2^M+M) (zb := M) (ESR.var h5) (ESR.var l0) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ4 h6 hl4 hm4 => ?_
  have XL : H2XL σ4 M s pw out := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h6, ?_⟩
    · rw [hl4 0 (by decide)]; exact l0
    · rw [hl4 1 (by decide)]; exact l1
    · rw [hl4 2 (by decide)]; exact l2
    · rw [hl4 3 (by decide)]; exact l3
    · rw [hl4 4 (by decide)]; exact l4
    · rw [hl4 5 (by decide)]; exact h5
    · rw [hl4 8 (by decide)]; exact l8
  have hm4' : σ4.mem = mem := by rw [hm4, hm3, hm2, hm1']
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ := XL
  have hwM : ((2^M : ℕ) : ℤ) ≤ lim.word := hwN _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rpw : GRd σ4.mem live pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm4']; exact hpwM.mono subset_rfl (by omega)
  have hsa := h2xa_space hsp hpsp
  have hda := h2xa_dis hdis
  have hz : 0 < 2^M := Nat.two_pow_pos M
  have h8 : (8 : ℤ) ≤ lim.word := by have := hS.const_le; linarith
  have hdep : d < lim.depth := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by norm_num)) hd
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ4.mem μ' live r' (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)))
    (l2gBits_imeets h1 hs rpw hsa.1 hsa.2.2.1 hda.2.1 hS.space_le hwM)
    (.cons (ESR.var x1) (.cons (ESR.var x2) (.cons (ESR.var x5) (.cons (ESR.var x0) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro ret μ5 r5 hR5 σ5 h9 hl5 hm5
  have XL5 : H2XL σ5 M s pw out := H2XL.of_loc ⟨x0, x1, x2, x3, x4, x5, x6, x8⟩ (Or.inr rfl) hl5
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ := XL5
  have rpw5 : GRd σ5.mem r5 pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm5]; exact GRd.of_wr rpw hR5 hda.2.1.symm
  have hk0 : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h8
  refine IEnds.callG (x := 9) (T' := 32*M+6)
    (R := fun _ μ' r' => GWr σ5.mem μ' r5 r' (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)))
    (l2gBits_imeets h1 hz rpw5 hsa.1 hsa.2.2.2 hda.2.2 hS.space_le hwM)
    (.cons (ESR.const (n := 0) hk0) (.cons (ESR.var y2) (.cons (ESR.var y6) (.cons (ESR.var y0) .nil))))
    hdep (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro ret μ6 r6 hR6 σ6 h9' hl6 hm6
  have XL6 : H2XL σ6 M s pw out := H2XL.of_loc ⟨y0, y1, y2, y3, y4, y5, y6, y8⟩ (Or.inr rfl) hl6
  have hm6' : σ6.mem = μ6 := hm6
  have rpw6 : GRd σ6.mem r6 pw M (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm6']; exact GRd.of_wr rpw5 hR6 hda.2.2.symm
  have rBs5 : GRd σ5.mem r5 (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) := by
    rw [hm5]; exact hR5.rd
  have rBs6 : GRd σ6.mem r6 (out+2^M+M) M (fun t => ((l2gBit s t : ℕ) : ℤ)) := by
    rw [hm6']; exact GRd.of_wr rBs5 hR6 (Or.inl le_rfl)
  have rZ6 : GRd σ6.mem r6 (out+2^M+M+M) M (fun t => ((l2gBit 0 t : ℕ) : ℤ)) := by
    rw [hm6']; exact hR6.rd
  have hfr6 : ∀ z, (z < out ∨ out+(2^M+3*M) ≤ z) → σ6.mem z = mem z := fun z hz => by
    rw [hm6', hR6.2.1 z (h2xa_fr3 hz), hm5, hR5.2.1 z (h2xa_fr2 hz), hm4']
  have hsub6 : live ⊆ r6 := hR5.2.2.1.trans hR6.2.2.1
  have hI6 : H2XI M s pw out mem live 0 σ6 r6 :=
    ⟨XL6, rpw6, rBs6, rZ6, hfr6, hsub6, fun t ht => absurd ht (Nat.not_lt_zero _)⟩
  refine IEnds.mono (h2xi_loop (b := b) h1 h2 hdep hS.space_le hwM h8 hs hdis hsp hpsp hI6)
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost, Nat.sub_sub]; clear * - hY hc; omega) ?_
  intro σ' r' hI'
  obtain ⟨-, -, -, -, hfr, hsub, hout⟩ := hI'
  refine ⟨fun y hy => hfr y (by unfold Outside at hy; omega), hsub, ?_, fun h hh => (hout h hh).1⟩
  intro i hi0 hi1
  lift i to ℕ using hi0
  have := (hout i (by exact_mod_cast hi1)).2
  simpa using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_xor` (done)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- (xor) `h2q3k1at_xor`. -/
theorem h2q3k1at_xor_done : stub_pi% @h2q3k1at_xor.stmt :=
  ⟨400, ⟨fun A => h2q3k1atXorLib A, 3, fun _ => rfl, ![0], fun A P b hown hinst _ => by
    have hb : A = b := by simpa using hown 0
    subst hb
    exact h2q3k1at_xor_prefix A P hinst⟩⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: uniform continuity of the excesses and rates (`h2q3op_cont_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

open private continuous_actionBudgetExcess from Submission.M6

noncomputable section

/-- The mean profile as a function. -/
def h2q3opx_mv (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (a : PriceTreeReplay.MenuAction C.g C.tree) (p : Fin F₀ → Fin (L₀+1) → ℝ) :
    Fin (L₀+1) → ℝ := fun d =>
  (∑ f ∈ Finset.univ.filter (fun f => sel f = a), p f d)/
      (Finset.univ.filter fun f => sel f = a).card


theorem h2q3opx_mv_cont (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)
    (a : PriceTreeReplay.MenuAction C.g C.tree) :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => h2q3opx_mv C sel a p) :=
  continuous_pi fun d => (continuous_finsetSum _ fun f _ =>
    (continuous_apply d).comp (continuous_apply f)).div_const _

theorem h2q3opx_grp (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).group) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 2
  have hk' : (act.k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  refine (h.div_const (act.k : ℝ)).congr fun x => ?_
  have e : (actionRates g act (List.ofFn x)).group * (act.k : ℝ) =
      (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[2]?.getD 0 := by
    show _ = (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[2]?.getD 0
    simp [Mix.mixCosts, Mix.actionRates, mul_comm]
  rw [← e]; field_simp

theorem h2q3opx_tab (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).table) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 0
  refine (h.sub ((continuous_const (y := (((Mix.mixOmega act.a act.k+g.xi-act.k-1 : ℚ)) : ℝ))).mul
    (h2q3opx_grp g act hk n))).congr fun x => ?_
  show _ = _
  have e : (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[0]?.getD 0 = (actionRates g act (List.ofFn x)).table +
      (((actionRates g act (List.ofFn x)).W-act.k-1 : ℚ) : ℝ) *
        (actionRates g act (List.ofFn x)).group := by
    show (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[0]?.getD 0 = _
    simp [Mix.mixCosts, Mix.actionRates]
  have hW : (actionRates g act (List.ofFn x)).W = Mix.mixOmega act.a act.k+g.xi := rfl
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e, hW]
  ring

theorem h2q3opx_rte (g : PriceTreeReplay.Geometry) (act : PriceTreeReplay.Action)
    (hk : 0 < act.k) (n : ℕ) :
    Continuous (fun x : Fin n → ℝ => (actionRates g act (List.ofFn x)).route) := by
  have h := ActionReplay.continuous_replayActionCosts n g.sizes g.sizes g.c g.v act.depth
    act.owners act.a act.k g.xi 1
  refine (h.sub ((continuous_const (y := (((Mix.mixOmega act.a act.k+g.xi-act.k-act.a : ℚ)) : ℝ))).mul
    (h2q3opx_grp g act hk n))).congr fun x => ?_
  show _ = _
  have e : (ActionReplay.replayActionCosts g.sizes g.sizes g.c g.v act.depth act.owners act.a act.k
        g.xi (List.ofFn x))[1]?.getD 0 = (actionRates g act (List.ofFn x)).route +
      (((actionRates g act (List.ofFn x)).W-act.k-act.a : ℚ) : ℝ) *
        (actionRates g act (List.ofFn x)).group := by
    show (Mix.mixCosts _ _ _ _ _ _ _ _ _ _)[1]?.getD 0 = _
    simp [Mix.mixCosts, Mix.actionRates]
  have hW : (actionRates g act (List.ofFn x)).W = Mix.mixOmega act.a act.k+g.xi := rfl
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [e, hW]
  ring

theorem h2q3opx_kpos (C : MixCert) (b : PriceTreeReplay.MenuAction C.g C.tree) :
    0 < b.action.k := by
  have := (C.hshape b).2.2.1
  exact lt_of_lt_of_le one_pos this

variable (C : MixCert) {F₀ L₀ : ℕ} (sel : Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree)

theorem h2q3opx_exc_cont (i : Fin 3) :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => h2Q3OPExc C sel p i) := by
  unfold h2Q3OPExc
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (continuous_actionBudgetExcess C.g _ a.action i).comp (h2q3opx_mv_cont C sel a)

theorem h2q3opx_Z_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).Z) := by
  unfold h2Q3OPRate
  simp only [Mix.mixZBar]
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact continuous_const.max ((h2q3opx_grp C.g a.action (h2q3opx_kpos C a) _).comp
    (h2q3opx_mv_cont C sel a))

theorem h2q3opx_T_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).table) := by
  unfold h2Q3OPRate
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (h2q3opx_tab C.g a.action (h2q3opx_kpos C a) _).comp (h2q3opx_mv_cont C sel a)

theorem h2q3opx_R_cont :
    Continuous (fun p : Fin F₀ → Fin (L₀+1) → ℝ => (h2Q3OPRate C sel p).route) := by
  unfold h2Q3OPRate
  refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
  exact (h2q3opx_rte C.g a.action (h2q3opx_kpos C a) _).comp (h2q3opx_mv_cont C sel a)

/-- All the quantities, indexed by the policy and the coordinate. -/
def h2q3opx_Phi (C : MixCert) (F₀ L₀ : ℕ) (p : Fin F₀ → Fin (L₀+1) → ℝ) :
    ((Fin F₀ → PriceTreeReplay.MenuAction C.g C.tree) × (Fin 3 ⊕ Fin 3)) → ℝ
  | (sel, Sum.inl i) => h2Q3OPExc C sel p i
  | (sel, Sum.inr j) =>
    if j = 0 then (h2Q3OPRate C sel p).Z else if j = 1 then (h2Q3OPRate C sel p).table
    else (h2Q3OPRate C sel p).route

theorem h2q3opx_Phi_cont (C : MixCert) (F₀ L₀ : ℕ) :
    Continuous (h2q3opx_Phi C F₀ L₀) := by
  refine continuous_pi fun ⟨sel, j⟩ => ?_
  rcases j with i | j
  · exact h2q3opx_exc_cont C sel i
  · show Continuous fun p => if j = 0 then _ else if j = 1 then _ else _
    by_cases h0 : j = 0
    · simpa [h0] using h2q3opx_Z_cont C sel
    · by_cases h1 : j = 1
      · simpa [h0, h1] using h2q3opx_T_cont C sel
      · simpa [h0, h1] using h2q3opx_R_cont C sel

theorem h2q3op_cont_done : stub_pi% @h2q3op_cont.stmt := by
  intro C F₀ L₀ η hη
  let K : Set (Fin F₀ → Fin (L₀+1) → ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc 0 1
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hu := hK.uniformContinuousOn_of_continuous (h2q3opx_Phi_cont C F₀ L₀).continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  have hmem : ∀ q : Fin F₀ → Fin (L₀+1) → ℝ, (∀ f d, 0 ≤ q f d ∧ q f d ≤ 1) → q ∈ K := by
    intro q hq f _ d _
    exact hq f d
  refine ⟨δ/2, by positivity, fun sel p p' hp hp' hd => ?_⟩
  have hdist : dist p p' < δ := by
    rw [dist_pi_lt_iff hδ]
    intro f
    rw [dist_pi_lt_iff hδ]
    intro d
    rw [Real.dist_eq]
    have := hd f d
    rw [abs_lt] at *
    constructor <;> linarith [abs_le.mp this]
  have hc := hδ' p (hmem p hp) p' (hmem p' hp') hdist
  rw [dist_pi_lt_iff hη] at hc
  have g : ∀ j, |h2q3opx_Phi C F₀ L₀ p (sel, j) - h2q3opx_Phi C F₀ L₀ p' (sel, j)| ≤ η := by
    intro j
    have := hc (sel, j)
    rw [Real.dist_eq] at this
    exact this.le
  refine ⟨fun i => g (Sum.inl i), ?_, ?_, ?_⟩
  · simpa [h2q3opx_Phi] using g (Sum.inr 0)
  · simpa [h2q3opx_Phi] using g (Sum.inr 1)
  · simpa [h2q3opx_Phi] using g (Sum.inr 2)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the grid key (radix injectivity, digit closeness)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx_radix (B : ℕ) : ∀ (N : ℕ) (g g' : Fin N → ℕ), (∀ j, g j < B) → (∀ j, g' j < B) →
    ∑ j, g j * B^j.val = ∑ j, g' j * B^j.val → g = g' := by
  intro N
  induction N with
  | zero => intro g g' _ _ _; exact Subsingleton.elim _ _
  | succ N ih =>
    intro g g' hg hg' h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ] at h
    have hB : 0 < B := (Nat.zero_le _).trans_lt (hg 0)
    have e1 : ∀ g : Fin (N+1) → ℕ, ∑ j : Fin N, g j.succ * (B^j.val * B) =
        B * ∑ j : Fin N, g j.succ * B^j.val := by
      intro g; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, e1] at h
    have h0 : g 0 = g' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0), Nat.mod_eq_of_lt (hg' 0)] using this
    have h1 : ∑ j : Fin N, g j.succ * B^j.val = ∑ j : Fin N, g' j.succ * B^j.val := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left hB (by omega)
    have := ih (fun j => g j.succ) (fun j => g' j.succ) (fun j => hg _) (fun j => hg' _) h1
    funext j
    exact Fin.cases h0 (fun j => congrFun this j) j

theorem h2q3opx_digits (F M B : ℕ) (g g' : Fin F → Fin M → ℕ) (hg : ∀ f d, g f d < B)
    (hg' : ∀ f d, g' f d < B)
    (h : ∑ f, ∑ d, g f d * B^(f.val*M+d.val) = ∑ f, ∑ d, g' f d * B^(f.val*M+d.val)) :
    g = g' := by
  have key : ∀ g : Fin F → Fin M → ℕ, ∑ f, ∑ d, g f d * B^(f.val*M+d.val) =
      ∑ j : Fin (F*M), g (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 * B^j.val := by
    intro g
    rw [← Fintype.sum_prod_type' (fun f d => g f d * B^(f.val*M+d.val))]
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin F × Fin M ≃ Fin (F*M))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    congr 2
    ring
  rw [key, key] at h
  have := h2q3opx_radix B (F*M) _ _ (fun j => hg _ _) (fun j => hg' _ _) h
  funext f d
  have := congrFun this (finProdFinEquiv (f, d))
  simpa using this

theorem h2q3opx_pg (Gr c h : ℕ) (hc : c ≤ h) :
    ((min Gr (c*Gr/h) : ℕ) : ℝ) ≤ (c : ℝ)/h*Gr ∧ (c : ℝ)/h*Gr < ((min Gr (c*Gr/h) : ℕ) : ℝ)+1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · have : c = 0 := by omega
    subst this
    simp
  · have hmin : min Gr (c*Gr/h) = c*Gr/h := by
      apply min_eq_right
      rw [Nat.div_le_iff_le_mul_add_pred hh]
      nlinarith
    rw [hmin]
    have hf : ⌊((c*Gr : ℕ) : ℝ)/(h : ℝ)⌋₊ = c*Gr/h := Nat.floor_div_eq_div (K := ℝ) (c*Gr) h
    have e : (c : ℝ)/h*Gr = ((c*Gr : ℕ) : ℝ)/(h : ℝ) := by push_cast; ring
    rw [e, ← hf]
    have h0 : (0:ℝ) ≤ ((c*Gr : ℕ) : ℝ)/(h : ℝ) := by positivity
    exact ⟨Nat.floor_le h0, Nat.lt_floor_add_one _⟩

theorem h2q3opx_close (Gr : ℕ) (hGr : 0 < Gr) (c c' h h' : ℕ) (hc : c ≤ h) (hc' : c' ≤ h')
    (heq : min Gr (c*Gr/h) = min Gr (c'*Gr/h')) :
    |(c : ℝ)/h - (c' : ℝ)/h'| ≤ 1/Gr := by
  obtain ⟨a1, a2⟩ := h2q3opx_pg Gr c h hc
  obtain ⟨b1, b2⟩ := h2q3opx_pg Gr c' h' hc'
  rw [heq] at a1 a2
  have hG : (0:ℝ) < Gr := by exact_mod_cast hGr
  rw [le_div_iff₀ hG]
  have h1 : |(c : ℝ)/h*Gr - (c' : ℝ)/h'*Gr| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
  rw [← sub_mul, abs_mul, abs_of_pos hG] at h1
  exact h1.le

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the bridge from classes to normalized profiles
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The normalized profile of a class. -/
def h2q3opx_pn {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀) (c : fam.Cls) :
    Fin F → Fin (L₀+1) → ℝ :=
  fun f d => ((c f (Fin.cast (by rw [hL]) d) : ℕ) : ℝ)/((fam.U f).h : ℝ)

theorem h2q3opx_mean_eq {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls)
    (a : PriceTreeReplay.MenuAction C.g C.tree) :
    meanProf fam sel c a = h2Q3OPMean C sel (h2q3opx_pn fam hL c) a := by
  subst hL
  rfl

theorem h2q3opx_good_iff {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) (ε : ℝ) :
    PolicyGood C fam sel c ε ↔ ∀ i, h2Q3OPExc C sel (h2q3opx_pn fam hL c) i ≤ ε := by
  unfold PolicyGood h2Q3OPExc
  simp only [h2q3opx_mean_eq fam hL sel c]

theorem h2q3opx_rate_eq {C : MixCert} {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) :
    (classRate C fam sel c).Z = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).Z ∧
    (classRate C fam sel c).table = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).table ∧
    (classRate C fam sel c).route = (h2Q3OPRate C sel (h2q3opx_pn fam hL c)).route := by
  unfold classRate h2Q3OPRate
  simp only [h2q3opx_mean_eq fam hL sel c, and_self]

theorem h2q3opx_cle {F : ℕ} (fam : Mix.UnitFam F) {anchor : ℕ} {c : fam.Cls}
    (hv : fam.ValidCls anchor c) (f : Fin F) (d : Fin (fam.L+1)) :
    (c f d : ℕ) ≤ (fam.U f).h := by
  have := hv.2 f ⟨d.val, by have := fam.hL f; have := d.isLt; omega⟩
  exact this.trans (mixPolicy_shellSize_le _ _)

theorem h2q3opx_pn_mem {F : ℕ} (fam : Mix.UnitFam F) {L₀ : ℕ} (hL : fam.L = L₀) {anchor : ℕ}
    {c : fam.Cls} (hv : fam.ValidCls anchor c) (f : Fin F) (d : Fin (L₀+1)) :
    0 ≤ h2q3opx_pn fam hL c f d ∧ h2q3opx_pn fam hL c f d ≤ 1 := by
  unfold h2q3opx_pn
  have hle := h2q3opx_cle fam hv f (Fin.cast (by rw [hL]) d)
  refine ⟨by positivity, ?_⟩
  rcases Nat.eq_zero_or_pos (fam.U f).h with h0 | h0
  · rw [h0]; simp
  · rw [div_le_one (by exact_mod_cast h0)]
    exact_mod_cast hle

theorem h2q3opx_key_cast {F : ℕ} (B : ℕ) {L₀ : ℕ} (L : ℕ) (hL : L = L₀) (g : Fin F → Fin (L+1) → ℕ) :
    ∑ f : Fin F, ∑ d : Fin (L+1), g f d * B^(f.val*(L+1)+d.val) =
    ∑ f : Fin F, ∑ d : Fin (L₀+1), g f (Fin.cast (by rw [hL]) d) * B^(f.val*(L₀+1)+d.val) := by
  subst hL
  rfl

/-- Same key means close normalized profiles. -/
theorem h2q3opx_key_close {F : ℕ} (Gr : ℕ) (hGr : 0 < Gr) {L₀ : ℕ} (fam fam' : Mix.UnitFam F)
    (hL : fam.L = L₀) (hL' : fam'.L = L₀) {a a' : ℕ} {c : fam.Cls} {c' : fam'.Cls}
    (hv : fam.ValidCls a c) (hv' : fam'.ValidCls a' c')
    (hk : h2Q3OPKey Gr fam c = h2Q3OPKey Gr fam' c') (f : Fin F) (d : Fin (L₀+1)) :
    |h2q3opx_pn fam hL c f d - h2q3opx_pn fam' hL' c' f d| ≤ 1/Gr := by
  unfold h2Q3OPKey at hk
  rw [h2q3opx_key_cast (Gr+1) fam.L hL (fun f d => min Gr ((c f d : ℕ)*Gr/(fam.U f).h)),
    h2q3opx_key_cast (Gr+1) fam'.L hL' (fun f d => min Gr ((c' f d : ℕ)*Gr/(fam'.U f).h))] at hk
  have := congrFun (congrFun (h2q3opx_digits F (L₀+1) (Gr+1) _ _
    (fun f d => Nat.lt_succ_of_le (min_le_left _ _))
    (fun f d => Nat.lt_succ_of_le (min_le_left _ _)) hk) f) d
  exact h2q3opx_close Gr hGr _ _ _ _ (h2q3opx_cle fam hv f _) (h2q3opx_cle fam' hv' f _) this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the menu of an accepted certificate is nonempty
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

open private menu_actions_valid from Submission.M6

noncomputable section

theorem h2q3opx_menu_ne (C : MixCert) : Nonempty (PriceTreeReplay.MenuAction C.g C.tree) := by
  have hv0 : (0:ℝ) ≤ C.g.v := Rat.cast_nonneg.mpr C.hv
  have hv1 : (C.g.v : ℝ) ≤ 1 := by exact_mod_cast C.hv'
  have hsizeSum : ∑ d, (C.g.sizes.get d : ℝ) = 1 := by
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, C.hs, Rat.cast_one]
  have hs0 (d) : 0 ≤ (C.g.sizes.get d : ℝ) := Rat.cast_nonneg.mpr (C.nonneg d)
  have hvalid : List.Forall₂ (fun (c : ℚ) (x : ℝ) => 0 ≤ x ∧ x ≤ (c : ℝ)) C.g.sizes
      (List.ofFn fun d : Fin C.g.sizes.length => (C.g.v : ℝ) * (C.g.sizes.get d : ℝ)) := by
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    have := hs0 ⟨i, h1⟩
    simp only [List.get_eq_getElem, List.getElem_ofFn]
    refine ⟨mul_nonneg hv0 this, ?_⟩
    change (C.g.v : ℝ) * (C.g.sizes[i] : ℝ) ≤ (C.g.sizes[i] : ℝ)
    have h3 : (0:ℝ) ≤ (C.g.sizes[i] : ℝ) := this
    nlinarith
  have hsum : (List.ofFn fun d : Fin C.g.sizes.length => (C.g.v : ℝ) * (C.g.sizes.get d : ℝ)).sum =
      (C.g.v : ℝ) := by
    rw [List.sum_ofFn, ← Finset.mul_sum, hsizeSum, mul_one]
  obtain ⟨actions, hmem, -⟩ := PriceTreeReplay.checkDecoded_sound C.g C.tree C.accepted _ hvalid
    C.hc C.hxi C.hs hsum (fun i => if i = 0 then 1 else 0)
    (fun i => by split_ifs <;> norm_num) (by simp)
  have hm : actions ∈ PriceTreeReplay.decodedMenu C.g C.tree := hmem
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hne := (menu_actions_valid C.g C.tree actions hm).1
  have hpos : 0 < ((PriceTreeReplay.decodedMenu C.g C.tree).get i).length := by
    rw [hi]; exact List.length_pos_iff.mpr hne
  exact ⟨⟨i, ⟨0, hpos⟩⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`: the grid rule (`h2q3op_rule_done`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3op_rule_done : stub_pi% @h2q3op_rule.stmt := by
  intro C M ε F Nh hDomR hPolE hε
  obtain ⟨κ, hκ, hD⟩ := hDomR
  obtain ⟨δ, hδ, hcont⟩ := h2q3op_cont_done C F (C.g.sizes.length-1) (min (ε/2) κ)
    (lt_min (by positivity) hκ)
  obtain ⟨n, hn⟩ := exists_nat_gt (1/δ)
  have hGr : 0 < n+1 := Nat.succ_pos _
  have hGrδ : 1/((n+1 : ℕ) : ℝ) ≤ δ := by
    have h1 := (div_lt_iff₀ hδ).mp hn
    have hpos : (0:ℝ) < ((n+1 : ℕ) : ℝ) := by exact_mod_cast hGr
    rw [div_le_iff₀ hpos]
    push_cast
    nlinarith
  have hcell : ∀ k : ℕ, ∃ (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (e : ℕ),
      (∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k) →
      ∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k ∧
        PolicyGood C fam sel c (ε/2) ∧ ∃ h : e < M.entries.length, ∀ r : ClassRate,
          |r.Z-(classRate C fam sel c).Z| ≤ κ → |r.table-(classRate C fam sel c).table| ≤ κ →
          |r.route-(classRate C fam sel c).route| ≤ κ →
          Dominates ε M.U M.rate (M.entries.get ⟨e, h⟩) r := by
    intro k
    by_cases hk : ∃ (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls), (∀ f, Nh ≤ (fam.U f).h) ∧
        UnitMatches C fam anchor ∧ fam.ValidCls anchor c ∧ h2Q3OPKey (n+1) fam c = k
    · obtain ⟨fam, anchor, c, hNh, hUM, hv, hkey⟩ := hk
      obtain ⟨sel, hsel⟩ := hPolE fam anchor hNh hUM
      have hg := hsel c hv
      obtain ⟨i, hi⟩ := hD fam anchor (sel c) c hNh hUM hv hg
      exact ⟨sel c, i.val, fun _ => ⟨fam, anchor, c, hNh, hUM, hv, hkey, hg, i.isLt, hi⟩⟩
    · obtain ⟨b⟩ := h2q3opx_menu_ne C
      exact ⟨fun _ => b, 0, fun h => absurd h hk⟩
  choose selT entT hcell using hcell
  let R : H2Q3OPRule C F (C.g.sizes.length-1) :=
    ⟨n+1, hGr, selT, entT, (h2q3opx_menu_ne C).some⟩
  refine ⟨R, ?_⟩
  intro F' fam anchor c hF hNh hUM hv
  subst hF
  have hL : fam.L = C.g.sizes.length-1 := by have := hUM.1; omega
  obtain ⟨fam₀, anchor₀, c₀, hNh₀, hUM₀, hv₀, hk₀, hg₀, hlt, hdom⟩ :=
    hcell (h2Q3OPKey (n+1) fam c) ⟨fam, anchor, c, hNh, hUM, hv, rfl⟩
  have hL₀ : fam₀.L = C.g.sizes.length-1 := by have := hUM₀.1; omega
  have hsel : h2Q3OPSel R fam c = selT (h2Q3OPKey (n+1) fam c) := by
    funext f
    simp [h2Q3OPSel, R, hL]
  have hent : h2Q3OPEnt R fam c = entT (h2Q3OPKey (n+1) fam c) := by
    simp [h2Q3OPEnt, R, hL]
  have hc := hcont (selT (h2Q3OPKey (n+1) fam c)) (h2q3opx_pn fam hL c)
    (h2q3opx_pn fam₀ hL₀ c₀) (fun f d => h2q3opx_pn_mem fam hL hv f d)
    (fun f d => h2q3opx_pn_mem fam₀ hL₀ hv₀ f d) (fun f d =>
      (h2q3opx_key_close (n+1) hGr fam fam₀ hL hL₀ hv hv₀ hk₀.symm f d).trans hGrδ)
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  have hη1 : min (ε/2) κ ≤ ε/2 := min_le_left _ _
  have hη2 : min (ε/2) κ ≤ κ := min_le_right _ _
  rw [hsel]
  refine ⟨?_, ?_⟩
  · rw [h2q3opx_good_iff fam hL]
    have h0 := (h2q3opx_good_iff fam₀ hL₀ _ _ _).mp hg₀
    intro i
    have := abs_le.mp (hc1 i)
    linarith [h0 i]
  · rw [hent]
    refine ⟨hlt, hdom _ ?_ ?_ ?_⟩
    · rw [(h2q3opx_rate_eq fam hL _ c).1, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).1]
      exact hc2.trans hη2
    · rw [(h2q3opx_rate_eq fam hL _ c).2.1, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).2.1]
      exact hc3.trans hη2
    · rw [(h2q3opx_rate_eq fam hL _ c).2.2, (h2q3opx_rate_eq fam₀ hL₀ _ c₀).2.2]
      exact hc4.trans hη2

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y1 `plits`: straight-line stores of a literal list (`h2q3op_y1_lits_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- A literal as an expression. -/
def h2q3opxLit (z : ℤ) : Expr := if 0 ≤ z then k z.toNat else k 0 -' k z.natAbs

/-- The stores of `l` from offset `i`. -/
def h2q3opxStores : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, z :: l => .store (v 0 +' k i) (h2q3opxLit z) ;; h2q3opxStores (i+1) l

theorem h2q3opx_lit_cost (z : ℤ) : (h2q3opxLit z).cost ≤ 3 := by
  unfold h2q3opxLit; split_ifs <;> simp [Expr.cost]

theorem h2q3opx_lit_gives {lim : Limits} {σ : State} {z : ℤ} (h : |z| ≤ lim.word) :
    (h2q3opxLit z).Gives lim σ z := by
  unfold h2q3opxLit
  split_ifs with hz
  · have := gk (lim := lim) (σ := σ) (n := z.toNat) (by rw [Int.toNat_of_nonneg hz]; exact (le_abs_self z).trans h)
    simpa [Int.toNat_of_nonneg hz] using this
  · have hz' : z < 0 := by omega
    have h1 := gk (lim := lim) (σ := σ) (n := 0) (by have := (abs_nonneg z).trans h; simpa using this)
    have h2 := gk (lim := lim) (σ := σ) (n := z.natAbs) (by rw [Int.natCast_natAbs]; exact h)
    have := gsub h1 h2 (by simp [Int.natCast_natAbs]; exact h)
    simpa [Int.ofNat_natAbs_of_nonpos hz'.le] using this

theorem h2q3opx_lit_reads {σ : State} {r : Set ℤ} (z : ℤ) :
    OracleNativeExpressionReads σ r (h2q3opxLit z) := by
  unfold h2q3opxLit; split_ifs
  · exact rk _
  · exact rop (rk _) (rk _)

theorem h2q3opx_stores_ends {lim : Limits} {P : Program} {d : ℕ} (hs : Std lim) (out : ℕ) :
    ∀ (l : List ℤ) (i : ℕ) (μ : ℕ → ℤ) (r : Set ℤ), out+i+l.length ≤ lim.space →
      (∀ z ∈ l, |z| ≤ lim.word) →
      IEnds lim P d (h2q3opxStores i l) ⟨frame [(out : ℤ)], μ⟩ r (7*l.length)
        (fun σ' r' => σ'.loc = frame [(out : ℤ)] ∧
          (∀ y, (y < out+i ∨ out+i+l.length ≤ y) → σ'.mem y = μ y) ∧
          (∀ j (hj : j < l.length), σ'.mem (out+i+j) = l[j]) ∧ r ⊆ r' ∧
          ∀ j, j < l.length → ((out+i+j : ℕ) : ℤ) ∈ r')
  | [], i, μ, r, _, _ => by
    refine IEnds.skip ⟨rfl, fun y _ => rfl, fun j hj => by simp at hj, Set.Subset.rfl, fun j hj => by simp at hj⟩
  | z :: l, i, μ, r, hsp, hz => by
    simp only [List.length_cons] at hsp ⊢
    have hw := hs.space_le
    have hiw : ((out+i : ℕ) : ℤ) ≤ lim.word := by
      have : out+i ≤ lim.space := by omega
      exact (by exact_mod_cast this : ((out+i : ℕ) : ℤ) ≤ lim.space).trans hw
    have hi' : (i : ℤ) ≤ lim.word := by
      have : i ≤ out+i := by omega
      exact (by exact_mod_cast this : (i : ℤ) ≤ ((out+i : ℕ) : ℤ)).trans hiw
    have hza := hz z (List.mem_cons_self ..)
    have hadr : (v 0 +' k i).Gives lim ⟨frame [(out : ℤ)], μ⟩ ((out+i : ℕ) : ℤ) := by
      have := gadd (gv (lim := lim) (σ := ⟨frame [(out : ℤ)], μ⟩) 0) (gk hi') (by
        simp [frame]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hiw)
      simpa [frame] using this
    refine IEnds.storeToThen (out+i) z ⟨hadr, h2q3opx_lit_gives hza, by omega⟩
      (rop (rv 0) (rk _)) (h2q3opx_lit_reads z) (by
        have := h2q3opx_lit_cost z
        simp [Expr.cost]; omega) ?_
    have ih := h2q3opx_stores_ends (P := P) (d := d) hs out l (i+1) (Function.update μ (out+i) z) (insert ((out+i : ℕ) : ℤ) r)
      (by omega) (fun w hw => hz w (List.mem_cons_of_mem _ hw))
    refine ih.mono (by have := h2q3opx_lit_cost z; simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun y hy => ?_, fun j hj => ?_, fun w hw => h4 (Set.mem_insert_of_mem _ hw), fun j hj => ?_⟩
    · rw [h2 y (by omega), Function.update_apply, if_neg (by omega)]
    · rcases j with _ | j
      · simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [h2 (out+i) (by omega)]; simp
      · simp only [List.getElem_cons_succ]
        have := h3 j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
    · rcases j with _ | j
      · exact h4 (Set.mem_insert _ _)
      · have := h5 j (by simpa using hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this

def h2q3opxY1Part (lits : List ℤ) :
    H2Q3OPPart 1 (fun A _ => A.lits) (fun _ _ => True) (H2Q3OPLitsSpec 7 lits) where
  lib _ := [h2q3opxStores 0 lits]
  len := 1
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.lits = base := by simpa using h 0
    have hp : P[A.lits]? = some (h2q3opxStores 0 lits) := by
      rw [hb]; simpa using hI 0 (by simp)
    intro lim d μ r out hsp hstd hd hw
    refine IMeets.of_body hp ?_
    have hw' : ∀ z ∈ lits, |z| ≤ lim.word := fun z hz => by
      rw [Int.abs_eq_natAbs]; exact hw z hz
    have := h2q3opx_stores_ends (P := P) (d := d) hstd out lits 0 μ r (by simpa using hsp) hw'
    refine this.mono (by omega) ?_
    rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
    refine ⟨?_, h4, ?_, ?_⟩
    · intro y hy
      simp only [Outside] at hy
      exact h2 y (by omega)
    · intro i hi hi2
      have := h5 i.toNat (by omega)
      have e : ((out + 0 + i.toNat : ℕ) : ℤ) = out + i := by omega
      rw [e] at this
      simpa using this
    · intro i hi
      simpa using h3 i hi

theorem h2q3op_y1_lits_done : stub_pi% @h2q3op_y1_lits.stmt :=
  ⟨7, fun lits => ⟨h2q3opxY1Part lits⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `shells`: formats and procedure specifications

The shells stage `H2ADicted' → H2Q3OCat` (`frontierH2Q3O_shells`) writes
* per `(τ,f,t ≤ L)` the nested catalog `((G.fam τ).U f).catalog t` (`H2Q3OCatAt`, histories in
  fixed-width words `h2Q3HistWords L`), and
* per request `z` and unit `f`: the shell index of every unit site and the prefix index at every
  depth (`H2Q3OShellAt`),
then the record `[fr,rd,cat,sh,pre]`.

| part | procedure | calls | size |
|---|---|---|---|
| X1 | `ssub(n, par, k, out)`: the masks of `maskCandidates (sites \ par) k` (`enumerateMaskSublists` order: skip the first site, then take it) | – | S/M |
| X2 | `sgreedy(n, ca, nc, qa, nq, R, ws, out)`: `runGreedyMasks cs R qs.toFinset` (scores by `coveredQueries`, ties to the first candidate as `List.argmax`, `dropCovered` on a copy of the pool) | – | M |
| X3 | `schild(n, h, b, par, ws, out)`: `buildMaskChildren (finRange n) par h b`: two `ssub` calls (candidates `b-|par|`, pool `h-|par|`), `localMaskRounds` (binomials as the `ssub` counts; one division by repeated subtraction), `sgreedy`, then `par ∪ ·` | X1, X2 | S |
| X4 | `scat(n, L, u, ws, idx, out)`: all levels `t ≤ L` of `buildNestedMaskCatalog`: level `t` expands every history of level `t-1` (`schild`), writes `[child, parent.1, parent.2…]` padded to `L+2` | X3 | M |
| X5 | `sreq(r₀, z, cat, sh, pre, ws)`: request `z`: per unit the query letters (`qunit`'s letter part: descriptor + partition rows), the private mask, `fullPath` (first level-`L` history inside it), the shells (`-1` for sites in none) and the prefix index at every depth (`finIdxOf?` of `histTrunc`) | – | M |
| X6 | `sdrv`: read the a2 record and the geometry header, per `(τ,f)` `scat`, per `z` `sreq`, then the record | X4, X5 | M |
| math | `h2Q3OS_cost` (regular-set clock, with `hFε`), `h2Q3OS_caps` (every input) | | M, S |

**Reuse.**
* Catalog semantics: `maskCandidates`, `runGreedyMasks`, `localMaskRounds(_le)`,
  `buildMaskChildren(_spec)`, `buildNestedMaskCatalog(_spec)`, the counted variants
  `runGreedyMasksCounted_spec` and `buildNestedMaskCatalogCounted` (MaskCatalog), which give the
  test counts `≤ 9(n+2)·8^n` per parent.
* Cost: `h2Q3S_cost_done` (`2^{O(n_f)} ≤ Dm^{O(|c|/F)}` with `hFε`), `h2q3nic_absorb` (requests
  times `Dm^{1/(5·10^11)}`), `h2q3nsc_absorb`; caps: `h2Q3S_caps_done` (`2^{sites} ≤ (4sp)^{11}`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Objects -/

/-- The objects of the shells stage: the a2 dictionary and geometry, the uniform `L` and `nmax`
of the geometry header, the a2 record `r₀` and its frontier `fr₀`. -/
structure H2Q3OSObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) where
  D : H2ADict x hp
  hc : D.AnchorsCapped
  F : ℕ
  T : ℕ
  G : H2MGeom D hc F T
  L : ℕ
  nmax : ℕ
  r₀ : ℕ
  fr₀ : ℕ

namespace H2Q3OSObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)

/-- The input facts: a2's output at `r₀` and the uniform `L`, `nmax`. -/
def Rec (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) : Prop :=
  H2ADictedAt' C Q ps o.D o.hc o.G lim hn source plan b hb mem live o.r₀ o.fr₀ ∧
    ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax

/-- The unit of `(τ, f)`. -/
abbrev U (τ : Fin o.T) (f : Fin o.F) : UnitSpec := (o.G.fam τ).U f

/-- The partition picked by request `z`. -/
def tau (z : Fin (h2QReqs x hp)) : Fin o.T := o.G.pick (o.D.query z)

end H2Q3OSObj

/-- `H2ADicted'` is `H2Q3OSObj.Rec` for some objects. -/
theorem h2q3os_pre_iff {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2ADicted' C Q ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ o : H2Q3OSObj C x hp, o.r₀ = r ∧ o.fr₀ = fr ∧
        o.Rec Q ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨D,hc,F,T,G,h⟩
    have h' := h
    obtain ⟨-,⟨-,-,-,-,e,-,-,-,-,-,-,⟨L,nmax,-,-,-,-,-,-,hLn,-⟩⟩,-⟩ := h'
    exact ⟨⟨D,hc,F,T,G,L,nmax,r,fr⟩,rfl,rfl,h,hLn⟩
  · rintro ⟨o,rfl,rfl,h,-⟩
    exact ⟨o.D,o.hc,o.F,o.T,o.G,h⟩

/-! ## Sizes, work and words -/

/-- Work of the nested catalog of a unit with `n` sites and depth `L`: per level, per parent
`≤ 9(n+2)·8^n` tests (`localMaskStepCap`) and `≤ (n+2)^L·2^n` parents (`h2Q3S_cat_len`), plus
the history words. -/
def h2Q3OSCatW (n L : ℕ) : ℕ := (L+2)^2*(n+2)^(L+2)*16^n

/-- Work of `schild` (one parent). -/
def h2Q3OSChildW (n : ℕ) : ℕ := 16*(n+2)^2*8^n

/-- Work of one unit of one request: `fullPath` and the prefix indices scan the catalogs
(`≤ (n+2)^t·2^n` histories of `L+2` words at depth `t`), the shells `n·(L+1)`. -/
def h2Q3OSReqW (n L : ℕ) : ℕ := (L+3)^3*(n+2)^(L+2)*2^n

/-- The scratch of `scat`/`schild` for units of at most `S` sites: candidates, pool, its copy and
the children, each `≤ (S+2)·2^S` masks. -/
def h2Q3OSWs (S : ℕ) : ℕ := 16*(S+2)*4^S

/-- The catalog cells of one unit. -/
def h2Q3OSCatCellsU (U : UnitSpec) : ℕ := ∑ t : Fin (U.L+1), (U.L+2)*(U.catalog t.val).length

/-- The per-request scratch of `sreq`. -/
def h2Q3OSReqWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  4*(h2QSites x hp+o.L+2)

/-- The work of request `z`. -/
def h2Q3OSReqWz {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) : ℕ :=
  (∑ f, h2Q3OSReqW (o.U (o.tau z) f).n o.L)+(h2QSites x hp+1)*(o.F+1)

/-- The stage work. -/
def h2Q3OSWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  (∑ τ, ∑ f, h2Q3OSCatW (o.U τ f).n o.L)+(∑ z, h2Q3OSReqWz o z)+o.T*o.F*(o.L+2)+
    h2QReqs x hp*(o.F+1)*(o.nmax+o.L+2)+1

/-- The stage cells: catalog index and catalogs, shell and prefix tables, scratch, record. -/
def h2Q3OSCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) :
    ℕ :=
  16+o.T*o.F*(o.L+1)*2+(∑ τ, ∑ f, h2Q3OSCatCellsU (o.U τ f))+
    h2QReqs x hp*o.F*(o.nmax+o.L+1)+h2Q3OSWs (h2QSites x hp)+h2Q3OSReqWs o+
    (h2QSites x hp+2)*2^(h2QSites x hp)

/-- The word bound: masks `< 2^{sites}`, the test counts, and the pointers. -/
def h2Q3OSWord (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  16^(h2QSites x hp)+(x.n+h2QSites x hp+2)^2

/-! ## Linking -/

/-- Entry addresses of the shells procedures. -/
structure H2Q3OSAddr where
  ssub : ℕ
  sgreedy : ℕ
  schild : ℕ
  scat : ℕ
  sreq : ℕ
  driver : ℕ

/-- A relocatable part of the shells library (as `H2Q3NIPart`). -/
structure H2Q3OSPart (m : ℕ) (own : H2Q3OSAddr → Fin m → ℕ)
    (Need Give : H2Q3OSAddr → Program → Prop) where
  lib : H2Q3OSAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3OSAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-! ## Specifications -/

/-- The masks of a list of site sets. -/
def h2Q3OSMasks {n : ℕ} (l : List (Finset (Fin n))) : List ℤ := l.map fun s => (h2Q3Mask s : ℤ)

/-- The sites outside `par`, in increasing order (the `rest` of `buildMaskChildren`). -/
def h2Q3OSRest {n : ℕ} (par : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∉ par)

/-- (X1) `ssub(n, par, k, out)`: the masks of `maskCandidates (rest par) k` at `out`; returns
their number (`C(|rest|, k) ≤ 2^n`). -/
def H2Q3OSSubSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n k : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r : Set ℤ) (out : ℕ),
    out+2^n ≤ lim.space → Std lim → d+2 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.ssub d [(n : ℤ),(h2Q3Mask par : ℤ),(k : ℤ),(out : ℤ)] μ r (c*((n+1)*2^n+1))
      (fun ret μ' r' => ret = ((maskCandidates (h2Q3OSRest par) k).length : ℤ) ∧
        SameOutside μ μ' out (2^n) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (maskCandidates (h2Q3OSRest par) k).length ∧
        Seg μ' out (h2Q3OSMasks (maskCandidates (h2Q3OSRest par) k)))

/-- (X2) `sgreedy(n, ca, nc, qa, nq, R, ws, out)`: `runGreedyMasks cs R qs.toFinset` at `out`
(the pool is copied to `[ws, ws+|qs|)` and shrunk there); returns its length. -/
def H2Q3OSGreedySpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n R : ℕ) (cs qs : List (Finset (Fin n))) (μ : ℕ → ℤ) (r : Set ℤ)
    (ca qa ws out : ℕ), qs.Nodup → Seg μ ca (h2Q3OSMasks cs) → Seg μ qa (h2Q3OSMasks qs) →
    oracleLightDenseSpan r ca cs.length → oracleLightDenseSpan r qa qs.length →
    ca+cs.length ≤ ws → qa+qs.length ≤ ws → ws+qs.length ≤ out → out+R ≤ lim.space →
    Std lim → d+2 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.sgreedy d [(n : ℤ),(ca : ℤ),(cs.length : ℤ),(qa : ℤ),(qs.length : ℤ),(R : ℤ),
      (ws : ℤ),(out : ℤ)] μ r (c*((n+1)*(R+1)*(cs.length+1)*(qs.length+1)))
      (fun ret μ' r' => ret = ((runGreedyMasks cs R qs.toFinset).length : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+qs.length ≤ y) ∧ (y < out ∨ out+R ≤ y)) μ μ' ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' out (runGreedyMasks cs R qs.toFinset).length ∧
        Seg μ' out (h2Q3OSMasks (runGreedyMasks cs R qs.toFinset)))

/-- (X3) `schild(n, h, b, par, ws, out)`: `buildMaskChildren (finRange n) par h b` at `out`
(`≤ localMaskRounds ≤ (n+2)·2^n` masks, `localMaskRounds_le`); returns its length. -/
def H2Q3OSChildSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d n h b : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r : Set ℤ) (ws out : ℕ),
    par.card ≤ b → b ≤ h → h ≤ n → ws+h2Q3OSWs n ≤ out → out+(n+2)*2^n ≤ lim.space →
    Std lim → d+4 ≤ lim.depth → ((16^n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.schild d [(n : ℤ),(h : ℤ),(b : ℤ),(h2Q3Mask par : ℤ),(ws : ℤ),(out : ℤ)] μ r
      (c*h2Q3OSChildW n)
      (fun ret μ' r' => ret = ((buildMaskChildren (List.finRange n) par h b).length : ℤ) ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs n ≤ y) ∧ (y < out ∨ out+(n+2)*2^n ≤ y)) μ μ' ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' out (buildMaskChildren (List.finRange n) par h b).length ∧
        Seg μ' out (h2Q3OSMasks (buildMaskChildren (List.finRange n) par h b)))

/-- (X4) `scat(n, L, u, ws, idx, out)`: with the unit spec `[h, sizes 0..L]` at `u`, all levels
of the nested catalog: per `t ≤ L` the pair `[ptr_t, |catalog t|]` at `idx+2t` and the
histories at `ptr_t`, all in `[out, e)`; returns `e`. -/
def H2Q3OSCatSpec (c : ℕ) (A : H2Q3OSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (μ : ℕ → ℤ) (r : Set ℤ) (u ws idx out : ℕ),
    Seg μ u ((U.h : ℤ) :: (List.range (U.L+1)).map fun t => ((U.sizes t : ℕ) : ℤ)) →
    oracleLightDenseSpan r u (U.L+2) → u+(U.L+2) ≤ ws → ws+h2Q3OSWs U.n ≤ idx →
    idx+2*(U.L+1) ≤ out → out+h2Q3OSCatCellsU U+(U.n+2)*2^U.n ≤ lim.space →
    Std lim → d+6 ≤ lim.depth → ((16^U.n : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.scat d [(U.n : ℤ),(U.L : ℤ),(u : ℤ),(ws : ℤ),(idx : ℤ),(out : ℤ)] μ r
      (c*h2Q3OSCatW U.n U.L)
      (fun ret μ' r' => ∃ e : ℕ, ret = (e : ℤ) ∧ out ≤ e ∧ e ≤ out+h2Q3OSCatCellsU U ∧
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSWs U.n ≤ y) ∧
          (y < idx ∨ idx+2*(U.L+1) ≤ y) ∧ (y < out ∨ e+(U.n+2)*2^U.n ≤ y)) μ μ' ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' idx (2*(U.L+1)) ∧
        ∀ t : Fin (U.L+1), ∃ ptr : ℕ,
          Seg μ' (idx+2*t.val) [(ptr : ℤ),((U.catalog t.val).length : ℤ)] ∧
          Seg μ' ptr ((U.catalog t.val).flatMap (h2Q3HistWords U.L)) ∧ out ≤ ptr ∧
          ptr+(U.L+2)*(U.catalog t.val).length ≤ e ∧
          oracleLightDenseSpan r' ptr ((U.L+2)*(U.catalog t.val).length))

/-- (X5) `sreq(r₀, z, cat, sh, pre, ws)`: the shells and the prefix indices of request `z`,
every unit (`H2Q3OShellAt` at `z`), with the catalogs of `H2Q3OCatAt` at `cat` (below `ws`).
Writes only the `z`-slices of `sh` and `pre` and its scratch. -/
def H2Q3OSReqSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3OSAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat sh pre ws e : ℕ) (z : Fin (h2QReqs x hp)),
    o.Rec Q ps lim hn source plan b hb mem live → H2Q3OCatAt o.G o.L mem live cat e →
    o.fr₀ ≤ cat → e ≤ sh → sh+h2QReqs x hp*o.F*o.nmax ≤ pre →
    pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws →
    ws+h2Q3OSReqWs o ≤ lim.space → Std lim → d+4 ≤ lim.depth →
    ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.sreq d [(o.r₀ : ℤ),(z.val : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ)] mem live
      (c*(h2Q3OSReqWz o z+(o.F+1)*(o.nmax+o.L+2)))
      (fun _ μ' r' =>
        SameOn (fun y => (y < ws ∨ ws+h2Q3OSReqWs o ≤ y) ∧
          (y < sh+z.val*o.F*o.nmax ∨ sh+(z.val+1)*o.F*o.nmax ≤ y) ∧
          (y < pre+z.val*o.F*(o.L+1) ∨ pre+(z.val+1)*o.F*(o.L+1) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (sh+z.val*o.F*o.nmax) (o.F*o.nmax) ∧
        oracleLightDenseSpan r' (pre+z.val*o.F*(o.L+1)) (o.F*(o.L+1)) ∧
        ∀ f : Fin o.F,
          (∀ (j : Fin (o.U (o.tau z) f).n) (e : Fin ((o.U (o.tau z) f).L+1)),
            j ∈ (o.U (o.tau z) f).shell (o.G.qword (o.tau z) (o.D.query z) f) e ↔
              μ' (sh+(z.val*o.F+f.val)*o.nmax+j.val) = (e.val : ℤ)) ∧
          ∀ t : Fin (o.L+1), μ' (pre+(z.val*o.F+f.val)*(o.L+1)+t.val) =
            h2Q3Prefix (o.U (o.tau z) f) t.val (o.G.qword (o.tau z) (o.D.query z) f))

/-- (X6) **The stage body** at `driver`. Cells below `fr₀` are unchanged; the record is the top
five cells. -/
def H2Q3OSDriverSpec (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3OSAddr)
    (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3OSObj C x hp),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    o.fr₀+h2Q3OSCells o ≤ lim.space → ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3OSWork o+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ o.fr₀ ≤ r' ∧ r'+5 ≤ o.fr₀+h2Q3OSCells o ∧
        out.mem r' = ((r'+5 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < o.fr₀, out.mem z = mem z) ∧
        H2Q3OCat C Q ps lim x hp hn source plan b hb out.mem live' r' (r'+5)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
* X1 `h2q3os_x1_ssub` (S/M, ~250), X2 `h2q3os_x2_sgreedy` (M, ~350), X3 `h2q3os_x3_schild`
  (S, ~250), X4 `h2q3os_x4_scat` (M, ~350), X5 `h2q3os_x5_sreq` (M, ~400; may split off the
  `fullPath`/prefix scan), X6 `h2q3os_x6_driver` (M, ~350);
* math: `h2q3os_cost` (M, ~250), `h2q3os_caps` (S, ~150).

Proved here: `h2q3os_kit`, `H2Q3OSKit.driver_spec`, `h2q3osStage`,
`frontierH2Q3O_shells_of_parts : type_of% @frontierH2Q3O_shells`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (X1, S/M) `ssub`. -/
def h2q3os_x1_ssub.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.ssub) (fun _ _ => True) (H2Q3OSSubSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (X2, M) `sgreedy`. -/
def h2q3os_x2_sgreedy.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.sgreedy) (fun _ _ => True) (H2Q3OSGreedySpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (X3, S) `schild`, calling `ssub` and `sgreedy`. -/
def h2q3os_x3_schild.stmt (c1 c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.schild)
      (fun A P => H2Q3OSSubSpec c1 A P ∧ H2Q3OSGreedySpec c2 A P) (H2Q3OSChildSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (X4, M) `scat`, calling `schild`. -/
def h2q3os_x4_scat.stmt (c3 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.scat) (H2Q3OSChildSpec c3) (H2Q3OSCatSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (X5, M) `sreq`. -/
def h2q3os_x5_sreq.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3OSPart 1 (fun A _ => A.sreq) (fun _ _ => True) (H2Q3OSReqSpec C Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (X6, M) the driver, calling `scat` and `sreq`. Layout from `fr₀`: the catalog index
`T·F·(L+1)·2`, the catalogs, `sh`, `pre`, the scratch `h2Q3OSWs sites`, finally the record. -/
def h2q3os_x6_driver.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c4 c5 : ℕ) (_ :
    ∃ c : ℕ, Nonempty (H2Q3OSPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OSCatSpec c4 A P ∧ H2Q3OSReqSpec C Q ps c5 A P)
      (H2Q3OSDriverSpec C Q ps c))) :
    Prop := True

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (M) **The regular-set clock.** On the regular set of `max Q.N N` (`F = Q.F`, `Sized`,
`UnitMatches`): `n_f ≤ |c|·h_f+2`, `h_f ≤ mass/F+1`, so `16^{n_f}·(n_f+2)^{L+2} ≤
O(1)·Dm^{6|c|/F}·polylog ≤ Dm^{ε/8}` (`hFε`, as `h2Q3S_cost_done`); `T ≤ |I|^{F-1}`; the request
terms are `reqs·F·Dm^{ε/8}·polylog`, absorbed by `h2q3nic_absorb` (`ε/8 ≤ 1/(5·10^11)`). -/
def h2q3os_cost.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (ε : ℝ) (hε : 0 < ε)
    (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) (_ : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OSWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) **Every-input caps** from `H2MGeoCap` (`F ≤ sites`, `L+1 ≤ |sizes|`,
`T·(nmax+1)^{F(L+1)} ≤ n+sites+1`), `n_f ≤ sites` (partition rows, `H2MGeomAt`) and
`2^{sites} ≤ (4sp)^{11}` (as `h2Q3S_caps_done`). -/
def h2q3os_caps.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OSWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSWord x hp ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    Prop := True

/-! ## The kit -/

/-- All shells parts with their constants. -/
structure H2Q3OSKit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) where
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  X1 : H2Q3OSPart 1 (fun A _ => A.ssub) (fun _ _ => True) (H2Q3OSSubSpec c1)
  X2 : H2Q3OSPart 1 (fun A _ => A.sgreedy) (fun _ _ => True) (H2Q3OSGreedySpec c2)
  X3 : H2Q3OSPart 1 (fun A _ => A.schild)
    (fun A P => H2Q3OSSubSpec c1 A P ∧ H2Q3OSGreedySpec c2 A P) (H2Q3OSChildSpec c3)
  X4 : H2Q3OSPart 1 (fun A _ => A.scat) (H2Q3OSChildSpec c3) (H2Q3OSCatSpec c4)
  X5 : H2Q3OSPart 1 (fun A _ => A.sreq) (fun _ _ => True) (H2Q3OSReqSpec C Q ps c5)
  X6 : H2Q3OSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3OSCatSpec c4 A P ∧ H2Q3OSReqSpec C Q ps c5 A P) (H2Q3OSDriverSpec C Q ps c6)


namespace H2Q3OSKit

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3OSKit C Q ps)

/-- Slot offsets of the six libraries. -/
def o2 : ℕ := K.X1.len
def o3 : ℕ := K.o2+K.X2.len
def o4 : ℕ := K.o3+K.X3.len
def o5 : ℕ := K.o4+K.X4.len
def o6 : ℕ := K.o5+K.X5.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3OSAddr where
  ssub := base+K.X1.ent 0
  sgreedy := base+K.o2+K.X2.ent 0
  schild := base+K.o3+K.X3.ent 0
  scat := base+K.o4+K.X4.ent 0
  sreq := base+K.o5+K.X5.ent 0
  driver := base+K.o6+K.X6.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X1.lib (K.addr base) ++ (K.X2.lib (K.addr base) ++ (K.X3.lib (K.addr base) ++
    (K.X4.lib (K.addr base) ++ (K.X5.lib (K.addr base) ++ K.X6.lib (K.addr base)))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3OSDriverSpec C Q ps K.c6 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h⟩ := h2Q3S_installed_append h
  obtain ⟨h3, h⟩ := h2Q3S_installed_append h
  obtain ⟨h4, h⟩ := h2Q3S_installed_append h
  obtain ⟨h5, h6⟩ := h2Q3S_installed_append h
  simp only [K.X1.hlen, K.X2.hlen, K.X3.hlen, K.X4.hlen, K.X5.hlen] at h2 h3 h4 h5 h6
  have g1 : H2Q3OSSubSpec K.c1 A P := K.X1.spec A P base (fun i => by fin_cases i; rfl) h1 trivial
  have g2 : H2Q3OSGreedySpec K.c2 A P := K.X2.spec A P (base+K.o2)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2]) h2) trivial
  have g3 : H2Q3OSChildSpec K.c3 A P := K.X3.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) h3)
    ⟨g1, g2⟩
  have g4 : H2Q3OSCatSpec K.c4 A P := K.X4.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) h4) g3
  have g5 : H2Q3OSReqSpec C Q ps K.c5 A P := K.X5.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) h5) trivial
  exact K.X6.spec A P (base+K.o6) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h6) ⟨g4, g5⟩

end H2Q3OSKit

/-! ## The stage -/

set_option maxHeartbeats 4000000 in
def h2q3osStage (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (K : H2Q3OSKit C Q ps)
    (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3OSWork o ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3OSObj C x hp), o.Rec Q ps lim hn source plan b hb mem live →
      h2Q3OSWork o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSCells o ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3OSWord x hp ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2ADicted' C Q ps) (H2Q3OCat C Q ps) where
  lib := K.lib
  entry := K.o6+K.X6.ent 0
  K := K.c6*(K₁+1)
  N := N
  g pars := K.c6*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, rfl, rfl, hRec⟩ := h2q3os_pre_iff.mp hPre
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
    refine ⟨body, ?_, out, t, live', r', r'+5, ?_, hexec, hret, hfr, by omega,
      (show r'+5 ≤ o.fr₀+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3OSKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3OSWork o ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live o hRec hRg
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c6*(K₁*(h2Env pars+1)+1) ≤ K.c6*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c6 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c6*(polyBound s k pars+1)) (K.c6*(K₁+1)*(h2Env pars+1))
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
# shells caps: the atoms of the a2 record (`h2q3osx_atoms`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Atoms of the shells object: `0 < F ≤ sites`, `0 < T ≤ n+sites+1`, `L+1 ≤ |sizes|`,
`nmax+1 ≤ n+sites+1`, `n_f ≤ sites`. -/
theorem h2q3osx_atoms {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3OSObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live) :
    0 < o.F ∧ o.F ≤ h2QSites x hp ∧ 0 < o.T ∧ o.L+1 ≤ C.g.sizes.length ∧
    o.T ≤ x.n+h2QSites x hp+1 ∧ o.nmax+1 ≤ x.n+h2QSites x hp+1 ∧
    (∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) := by
  obtain ⟨⟨hF, hNat, hcap, -, -⟩, hLn⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hgeo⟩ := hNat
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
  have hpow : o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := by
    calc o.nmax+1 = (o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  refine ⟨hF, hcap.1, hT, hLℓ, ?_, ?_, ?_⟩
  · calc o.T = o.T*1 := (mul_one _).symm
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  · calc o.nmax+1 ≤ (o.nmax+1)^(o.F*(o.L+1)) := hpow
      _ ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  · intro τ f
    obtain ⟨φ, -⟩ := h2q3nsm_geoEquiv o.G e mem live geo _ hgeo τ
    have hs : ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp := by
      have := Fintype.card_congr φ
      simpa using this
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the list math of `ssub` (table by prefix doubling, filter by popcount)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

set_option maxHeartbeats 100000
noncomputable section

/-- All sublists in the `enumerateMaskSublists` order (skip the head first). -/
def osxAll {S : Type} : List S → List (List S)
  | [] => [[]]
  | a :: l => osxAll l ++ (osxAll l).map (List.cons a)

theorem osx_cands_cons {S : Type} [DecidableEq S] (a : S) (l : List S) (d : ℕ) :
    maskCandidates (a :: l) (d+1) = maskCandidates l (d+1) ++ (maskCandidates l d).map (insert a) := by
  unfold maskCandidates
  show List.map List.toFinset (_ ++ List.map (List.cons a) _) = _
  simp [List.map_map, Function.comp_def, List.toFinset_cons]

theorem osx_cands_zero {S : Type} [DecidableEq S] (l : List S) : maskCandidates l 0 = [∅] := by
  cases l <;> rfl

theorem osx_cands_nil {S : Type} [DecidableEq S] (d : ℕ) : maskCandidates ([] : List S) (d+1) = [] := rfl

theorem osx_mem {S : Type} : ∀ (l : List S) (e : List S), e ∈ osxAll l → ∀ x ∈ e, x ∈ l
  | [], e, he, x, hx => by simp [osxAll] at he; subst he; simp at hx
  | a :: l, e, he, x, hx => by
      simp only [osxAll, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · exact List.mem_cons_of_mem _ (osx_mem l e he x hx)
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (osx_mem l e' he' x hx)

/-- The encoding of a sublist: mask plus `2^n` times its length. -/
def osxEnc (n : ℕ) (e : List (Fin n)) : ℕ := h2Q3Mask e.toFinset + 2^n*e.length

/-- The table the native code builds: prefix doubling over the sites, last site first. -/
def osxTab (n : ℕ) : List (Fin n) → List ℕ
  | [] => [0]
  | a :: l => osxTab n l ++ (osxTab n l).map (· + (2^a.val+2^n))

theorem osx_tab_eq (n : ℕ) : ∀ l : List (Fin n), l.Nodup → osxTab n l = (osxAll l).map (osxEnc n)
  | [], _ => by simp [osxTab, osxAll, osxEnc, h2Q3Mask]
  | a :: l, h => by
      have ih := osx_tab_eq n l (List.nodup_cons.mp h).2
      have ha : a ∉ l := (List.nodup_cons.mp h).1
      simp only [osxTab, osxAll, List.map_append, List.map_map, ih]
      congr 1
      refine List.map_congr_left fun e he => ?_
      have hae : a ∉ e := fun hh => ha (osx_mem l e he a hh)
      simp only [Function.comp, osxEnc, List.toFinset_cons, List.length_cons]
      rw [h2Q3Mask, h2Q3Mask, Finset.sum_insert (by simpa using hae)]
      ring

theorem osx_enc_lt (n : ℕ) (e : List (Fin n)) : h2Q3Mask e.toFinset < 2^n := h2q3s2a_mask_lt _

/-- The masks of `maskCandidates` from the table: the entries in `[2^n d, 2^n (d+1))`. -/
theorem osx_cands (n : ℕ) : ∀ (l : List (Fin n)) (d : ℕ), l.Nodup →
    (maskCandidates l d).map (fun s => h2Q3Mask s) =
      ((osxAll l).filter (fun e => e.length = d)).map (fun e => h2Q3Mask e.toFinset) := by
  intro l
  induction l with
  | nil =>
    intro d _
    cases d with
    | zero => simp [osx_cands_zero, osxAll]
    | succ d => simp [osx_cands_nil, osxAll]
  | cons a l ih =>
    intro d h
    have ha : a ∉ l := (List.nodup_cons.mp h).1
    have h2 := (List.nodup_cons.mp h).2
    cases d with
    | zero =>
      have := ih 0 h2
      rw [osx_cands_zero] at this ⊢
      simp only [osxAll, List.filter_append, List.filter_map, List.map_append, List.map_map]
      rw [← this]
      have : List.filter ((fun e => decide (e.length = 0)) ∘ List.cons a) (osxAll l) = [] := by
        rw [List.filter_eq_nil_iff]; intro e _; simp
      rw [this]; simp
    | succ d =>
      rw [osx_cands_cons, List.map_append, ih (d+1) h2]
      simp only [osxAll, List.filter_append, List.filter_map, List.map_append, List.map_map]
      congr 1
      have hf : List.filter ((fun e => decide (e.length = d+1)) ∘ List.cons a) (osxAll l) =
          List.filter (fun e => decide (e.length = d)) (osxAll l) := by
        refine List.filter_congr fun e _ => ?_
        simp
      rw [hf]
      have hC : ∀ s ∈ maskCandidates l d, h2Q3Mask (insert a s) = h2Q3Mask s + 2^a.val := by
        intro s hs
        have := (mem_maskCandidates l h2 d s).mp hs
        have hsub := (Finset.mem_powersetCard.mp this).1
        have has : a ∉ s := fun hh => ha (by simpa using hsub hh)
        simp only [h2Q3Mask]
        rw [Finset.sum_insert has]; ring
      have hF : ∀ e ∈ List.filter (fun e => decide (e.length = d)) (osxAll l),
          h2Q3Mask (a :: e).toFinset = h2Q3Mask e.toFinset + 2^a.val := by
        intro e he
        have hae : a ∉ e := fun hh => ha (osx_mem l e (List.mem_filter.mp he).1 a hh)
        simp only [h2Q3Mask, List.toFinset_cons]
        rw [Finset.sum_insert (by simpa using hae)]; ring
      have e1 : List.map ((fun s => h2Q3Mask s) ∘ insert a) (maskCandidates l d) =
          (List.map (fun s => h2Q3Mask s) (maskCandidates l d)).map (· + 2^a.val) := by
        rw [List.map_map]; exact List.map_congr_left fun s hs => hC s hs
      have e2 : List.map ((fun e => h2Q3Mask e.toFinset) ∘ List.cons a)
          (List.filter (fun e => decide (e.length = d)) (osxAll l)) =
          (List.map (fun e => h2Q3Mask e.toFinset)
            (List.filter (fun e => decide (e.length = d)) (osxAll l))).map (· + 2^a.val) := by
        rw [List.map_map]; exact List.map_congr_left fun s hs => hF s hs
      rw [e1, e2, ih d h2]

/-- **The `ssub` list.** The masks of `maskCandidates l d` are the table entries in
`[2^n d, 2^n d+2^n)`, shifted down. -/
theorem osx_final (n : ℕ) (l : List (Fin n)) (d : ℕ) (hl : l.Nodup) :
    (maskCandidates l d).map (fun s => h2Q3Mask s) =
      ((osxTab n l).filter (fun e => 2^n*d ≤ e ∧ e < 2^n*d+2^n)).map (· - 2^n*d) := by
  rw [osx_cands n l d hl, osx_tab_eq n l hl, List.filter_map, List.map_map]
  have hf : List.filter (fun e => decide (e.length = d)) (osxAll l) =
      List.filter ((fun e => decide (2^n*d ≤ e ∧ e < 2^n*d+2^n)) ∘ osxEnc n) (osxAll l) := by
    refine List.filter_congr fun e _ => ?_
    have := osx_enc_lt n e
    show decide _ = decide (2^n*d ≤ osxEnc n e ∧ osxEnc n e < 2^n*d+2^n)
    rw [decide_eq_decide]
    unfold osxEnc
    constructor
    · intro h; subst h; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : e.length + 1 ≤ d := h
        nlinarith
      · have : d + 1 ≤ e.length := h
        nlinarith
  rw [← hf]
  refine List.map_congr_left fun e he => ?_
  have := (List.mem_filter.mp he).2
  have hd : e.length = d := of_decide_eq_true this
  show h2Q3Mask e.toFinset = osxEnc n e - 2^n*d
  unfold osxEnc
  rw [hd]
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
# shells X1: the procedure `pow2(n) = 2^n`

Locals `0 n, 1 N, 2 i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1PowPre : List Sm := [.set 1 (k 1)]
def h2q3osx1PowBody : List Sm := [.set 1 (v 1 +' v 1)]
def h2q3osx1PowPost : List Sm := [.set 0 (v 1)]

def h2q3osx1Pow : Stmt :=
  smStmt h2q3osx1PowPre ;; (Stmt.for 2 (v 0) (smStmt h2q3osx1PowBody) ;; smStmt h2q3osx1PowPost)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_pow_iter (E : SmEnv) (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, ∀ s, s = smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j →
      s.ρ 0 = n ∧ s.ρ 1 = 2^j ∧ s.ρ 2 = j ∧ s.μ = μ ∧ s.r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    simp [smIter, smRun, h2q3osx1PowPre, Sm.step, m3init, slEv]
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j = s' at *
    simp only [smRun, h2q3osx1PowBody, Sm.step, slEv, h0, h1, h2]
    simp [Function.update_apply, h0, h1, hm, hr, pow_succ]
    omega

theorem h2q3osx1_pow_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Pow) (n : ℕ) (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(n : ℤ)] μ r0 (13*n+14)
      fun ret μ' r' => ret = ((2^n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3osx1_pow_iter E n μ r0
  have hrun := fun j (hj : j ≤ n) => hit j hj _ rfl
  have h := m3proc3_imeets (lim := lim) (P := P) (d := d) E hB h2q3osx1PowPre h2q3osx1PowPost
    h2q3osx1PowBody 2 (v 0) n [n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine (by simpa using h : IMeets lim P p d [(n : ℤ)] μ r0 _ _).mono ?_ ?_
    · unfold m3cost
      simp only [smCost, Sm.cost, Expr.cost, h2q3osx1PowPre, h2q3osx1PowPost, h2q3osx1PowBody,
        Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨a0, a1, a2, am, ar⟩ := hrun n le_rfl
      unfold m3fin at h1 h2 h3
      simp only [smRun, h2q3osx1PowPost, Sm.step, slEv, Function.update_apply, a1, am, ar,
        ite_true] at h1 h2 h3
      exact ⟨h1, h2, h3⟩
  · simp [h2q3osx1PowPre, smOk, Sm.ok, slRok]; exact le_trans Nat.one_le_two_pow hnB
  · simp [h2q3osx1PowBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, -, -, -, -⟩ := hrun j hj
    exact ⟨by trivial, a0⟩
  · intro j hj
    obtain ⟨a0, a1, a2, am, ar⟩ := hrun j (by omega)
    generalize smIter E h2q3osx1PowBody 2 (smRun E h2q3osx1PowPre (m3init [n] μ r0)) j = s' at *
    have : 2^j+2^j ≤ B := by
      calc 2^j+2^j = 2^(j+1) := by ring
        _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) hj
        _ ≤ B := hnB
    simp only [smOk, h2q3osx1PowBody, Sm.ok, slRok, slEv, a1, and_true]
    exact ⟨trivial, trivial, this⟩
  · simp [h2q3osx1PowPost, smOk, Sm.ok, slRok]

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
# shells X1: the procedure `copy(a, off, m, qe)`: `mem[a+off+i] := mem[a+i] + qe` for `i < m ≤ off`

Locals `0 a, 1 off, 2 m, 3 qe, 4 i, 5 t`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1CopyBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .st ((v 0 +' v 1) +' v 4) (v 5 +' v 3)]

def h2q3osx1Copy : Stmt :=
  smStmt [] ;; (Stmt.for 4 (v 2) (smStmt h2q3osx1CopyBody) ;; smStmt [])

/-- The memory after copying the first `j` cells. -/
def h2q3osx1CopyMem (μ : ℕ → ℤ) (a off j qe : ℕ) : ℕ → ℤ :=
  fun z => if a+off ≤ z ∧ z < a+off+j then (((μ (z-off)).toNat + qe : ℕ) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_copy_iter (E : SmEnv) (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ m, ∀ s, s = smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j →
      s.ρ 0 = a ∧ s.ρ 1 = off ∧ s.ρ 2 = m ∧ s.ρ 3 = qe ∧ s.ρ 4 = j ∧
      s.μ = h2q3osx1CopyMem μ a off j qe ∧ r0 ⊆ s.r ∧ m3cells (a+off) j ⊆ s.r := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    refine ⟨by simp [smIter, smRun, m3init], by simp [smIter, smRun, m3init],
      by simp [smIter, smRun, m3init], by simp [smIter, smRun, m3init],
      by simp [smIter, smRun, m3init], ?_, by simp [smIter, smRun, m3init], ?_⟩
    · funext z; simp [smIter, smRun, m3init, h2q3osx1CopyMem]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, h3, h4, hm', hr, hc⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j = s' at *
    simp only [smRun, h2q3osx1CopyBody, Sm.step, slEv, Function.update_apply, h0, h1, h3, h4]
    refine ⟨by simp, by simp, by simp [h2], by simp, by simp, ?_, ?_, ?_⟩
    · have hrd : s'.μ (a+j) = μ (a+j) := by
        rw [hm']; simp only [h2q3osx1CopyMem]; rw [if_neg (by omega)]
      funext z
      simp only [Function.update_apply, hrd, hm', h2q3osx1CopyMem, ite_true]
      simp only [show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
        show ¬ ((4:ℕ) = 5) by omega, show ¬ ((3:ℕ) = 5) by omega, ite_false, ite_true]
      by_cases hz : z = a+off+j
      · subst hz
        have : a+off+j-off = a+j := by omega
        simp [this, hrd]
      · rw [if_neg hz]
        by_cases h : a+off ≤ z ∧ z < a+off+j
        · rw [if_pos h, if_pos ⟨h.1, by omega⟩]
        · rw [if_neg h, if_neg (by omega)]
    · intro z hz; exact Set.mem_insert_of_mem _ (hr hz)
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((a+off+j : ℕ) : ℤ)
      · subst h; simp only [show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
          show ¬ ((4:ℕ) = 5) by omega, ite_false, h0, h1, h4]
        exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3osx1_copy_cost (E : SmEnv) (s0 : SlSt) (n : ℕ) :
    m3cost E [] h2q3osx1CopyBody [] 4 (v 2) n s0 = 22*n+6 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3osx1CopyBody, Finset.sum_const]
  ring

theorem h2q3osx1_copy_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Copy) (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : a+off+m ≤ lim.space) (hsB : lim.space ≤ B) (hnn : ∀ i < m, 0 ≤ μ (a+i))
    (hv : ∀ i < m, (μ (a+i)).toNat + qe ≤ B) (hin : m3cells a m ⊆ r0)
    (hn : (m : ℤ) ≤ lim.word) :
    IMeets lim P p d [(a : ℤ),(off : ℤ),(m : ℤ),(qe : ℤ)] μ r0 (22*m+6)
      fun ret μ' r' => ret = (a : ℤ) ∧ μ' = h2q3osx1CopyMem μ a off m qe ∧ r0 ⊆ r' ∧
        m3cells (a+off) m ⊆ r' := by
  have hit := h2q3osx1_copy_iter E a off m qe hm μ r0
  refine (m3proc3_imeets (d := d) E hB [] [] h2q3osx1CopyBody 4 (v 2) m [a, off, m, qe] μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3osx1_copy_cost]) ?_
  · trivial
  · simp [h2q3osx1CopyBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := hit j hj _ rfl
    exact ⟨trivial, by simp only [slEv]; exact h2⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, hm', hr, hc⟩ := hit j hj.le _ rfl
    generalize smIter E h2q3osx1CopyBody 4 (smRun E [] (m3init [a, off, m, qe] μ r0)) j = s at *
    have hrd : s.μ (a+j) = μ (a+j) := by
      rw [hm']; simp only [h2q3osx1CopyMem]; rw [if_neg (by omega)]
    simp only [smOk, h2q3osx1CopyBody, Sm.ok, Sm.step, slRok, slEv, h0, h1, h3, h4, and_true,
      Function.update_apply, show ¬ ((0:ℕ) = 5) by omega, show ¬ ((1:ℕ) = 5) by omega,
      show ¬ ((4:ℕ) = 5) by omega, show ¬ ((3:ℕ) = 5) by omega, ite_false, ite_true, true_and]
    have hmem : ((a+j : ℕ) : ℤ) ∈ s.r := hr (hin (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
    rw [hrd]
    exact ⟨⟨by omega, by omega, hmem, hnn j hj⟩, ⟨by omega, by omega⟩, hv j hj, by omega⟩
  · trivial
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, hm', hr, hc⟩ := hit m le_rfl _ rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0 hm' hr hc
    rw [h0] at h1 ; rw [hm'] at h2
    exact ⟨h1, h2, hr.trans h3, hc.trans h3⟩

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
# shells X1: the procedure `cmp(out, cur, N, Nk)`

Keeps the entries `e` of `[out, out+cur)` with `Nk ≤ e < Nk+N`, packed to the front as `e - Nk`;
returns their number. Locals `0 out, 1 cur, 2 N, 3 Nk, 4 i, 5 e, 6 d, 7 cnt, 8 wa, 9 wv`. A miss
rewrites cell `out+i` with its own value (so the memory is a closed form).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3osx1CmpPre : List Sm := [.set 7 (k 0)]
def h2q3osx1CmpBody : List Sm :=
  [.ld 5 (v 0 +' v 4), .set 6 (v 2), .cset (.lt (v 3) (v 5 +' k 1)) 6 (v 5 -' v 3),
   .set 8 (v 0 +' v 4), .set 9 (v 5),
   .cset (.lt (v 6) (v 2)) 8 (v 0 +' v 7), .cset (.lt (v 6) (v 2)) 9 (v 6),
   .st (v 8) (v 9), .cset (.lt (v 6) (v 2)) 7 (v 7 +' k 1)]
def h2q3osx1CmpPost : List Sm := [.set 0 (v 7)]

def h2q3osx1Cmp : Stmt :=
  smStmt h2q3osx1CmpPre ;; (Stmt.for 4 (v 1) (smStmt h2q3osx1CmpBody) ;; smStmt h2q3osx1CmpPost)

/-- The kept entries among the first `j` cells. -/
def h2q3osx1CmpLs (μ : ℕ → ℤ) (out j N Nk : ℕ) : List ℕ :=
  ((((List.range j).map fun i => (μ (out+i)).toNat).filter fun e => decide (Nk ≤ e ∧ e < Nk+N)).map
    (· - Nk))

/-- The memory after the pass: the list at the front. -/
def h2q3osx1CmpMem (μ : ℕ → ℤ) (out : ℕ) (L : List ℕ) : ℕ → ℤ :=
  fun z => if out ≤ z ∧ z < out+L.length then ((L.getD (z-out) 0 : ℕ) : ℤ) else μ z

theorem h2q3osx1_cmpLs_succ (μ : ℕ → ℤ) (out j N Nk : ℕ) :
    h2q3osx1CmpLs μ out (j+1) N Nk = h2q3osx1CmpLs μ out j N Nk ++
      (if Nk ≤ (μ (out+j)).toNat ∧ (μ (out+j)).toNat < Nk+N then [(μ (out+j)).toNat - Nk] else []) := by
  unfold h2q3osx1CmpLs
  rw [List.range_succ, List.map_append, List.filter_append, List.map_append]
  by_cases h : Nk ≤ (μ (out+j)).toNat ∧ (μ (out+j)).toNat < Nk+N <;> simp [h]

theorem h2q3osx1_cmpLs_len (μ : ℕ → ℤ) (out j N Nk : ℕ) : (h2q3osx1CmpLs μ out j N Nk).length ≤ j := by
  unfold h2q3osx1CmpLs
  simp only [List.length_map]
  refine le_trans (List.length_filter_le _ _) (by simp)

theorem h2q3osx1_cmpMem_snoc (μ : ℕ → ℤ) (out : ℕ) (L : List ℕ) (x : ℕ) :
    h2q3osx1CmpMem μ out (L ++ [x]) = Function.update (h2q3osx1CmpMem μ out L) (out+L.length) (x : ℤ) := by
  funext z
  simp only [h2q3osx1CmpMem, Function.update_apply, List.length_append, List.length_singleton]
  by_cases h1 : z = out+L.length
  · subst h1
    simp [List.getD_eq_getElem?_getD]
  · rw [if_neg h1]
    by_cases h2 : out ≤ z ∧ z < out+L.length
    · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show z-out < L.length by omega)]
    · rw [if_neg h2, if_neg (by omega)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3osx1_cmp_iter (E : SmEnv) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hnn : ∀ i < cur, 0 ≤ μ (out+i)) :
    ∀ j ≤ cur, ∀ s, s = smIter E h2q3osx1CmpBody 4 (smRun E h2q3osx1CmpPre
        (m3init [out, cur, N, Nk] μ r0)) j →
      s.ρ 0 = out ∧ s.ρ 1 = cur ∧ s.ρ 2 = N ∧ s.ρ 3 = Nk ∧ s.ρ 4 = j ∧
      s.ρ 7 = (h2q3osx1CmpLs μ out j N Nk).length ∧
      s.μ = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out j N Nk) ∧ r0 ⊆ s.r ∧
      m3cells out (h2q3osx1CmpLs μ out j N Nk).length ⊆ s.r := by
  intro j
  induction j with
  | zero =>
    intro _ s hs
    subst hs
    refine ⟨by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step],
      by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step],
      by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step, slEv, h2q3osx1CmpLs], ?_, by simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step], ?_⟩
    · funext z; simp [smIter, smRun, m3init, h2q3osx1CmpPre, Sm.step, h2q3osx1CmpMem, h2q3osx1CmpLs]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq, h2q3osx1CmpLs] at hz; simp at hz; omega
  | succ j ih =>
    intro hj s hs
    obtain ⟨h0, h1, h2, h3, h4, h7, hm', hr, hc⟩ := ih (by omega) _ rfl
    subst hs
    simp only [smIter]
    generalize smIter E h2q3osx1CmpBody 4 (smRun E h2q3osx1CmpPre (m3init [out, cur, N, Nk] μ r0)) j = s' at *
    have hlen := h2q3osx1_cmpLs_len μ out j N Nk
    have hrd : s'.μ (out+j) = μ (out+j) := by
      rw [hm']; simp only [h2q3osx1CmpMem]; rw [if_neg (by omega)]
    have hnj := hnn j (by omega)
    rw [h2q3osx1_cmpLs_succ]
    have hrd' : (s'.μ (out+j)).toNat = (μ (out+j)).toNat := by rw [hrd]
    generalize he : (μ (out+j)).toNat = e at *
    by_cases hA : Nk ≤ e ∧ e < Nk+N
    · have hA1 : Nk < e+1 := by omega
      have hA2 : e - Nk < N := by omega
      rw [if_pos hA]
      simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
      refine ⟨by rw [h2q3osx1_cmpMem_snoc, hm'], fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
      intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((out + (h2q3osx1CmpLs μ out j N Nk).length : ℕ) : ℤ)
      · subst h; push_cast; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
    · rw [if_neg hA]
      have hmem : Function.update s'.μ (out+j) (e : ℤ) = s'.μ := by
        have hv : μ (out+j) = (e : ℤ) := by omega
        funext z
        by_cases hz : z = out+j
        · subst hz; simp [hrd, hv]
        · simp [Function.update_apply, hz]
      by_cases hge : Nk ≤ e
      · have hA1 : Nk < e+1 := by omega
        have hA2 : ¬ e - Nk < N := by omega
        simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
        rw [hmem]
        exact ⟨hm', fun z hz => Set.mem_insert_of_mem _ (hr hz), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
      · have hA1 : ¬ Nk < e+1 := by omega
        simp [smRun, h2q3osx1CmpBody, Sm.step, slEv, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1]
        rw [hmem]
        exact ⟨hm', fun z hz => Set.mem_insert_of_mem _ (hr hz), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩

theorem h2q3osx1_cmp_ok (E : SmEnv) (lim : Limits) (P : Program) (d B out cur N Nk j : ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ) (s' : SlSt) (hj : j < cur)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r0)
    (h0 : s'.ρ 0 = out) (h1 : s'.ρ 1 = cur) (h2 : s'.ρ 2 = N) (h3 : s'.ρ 3 = Nk) (h4 : s'.ρ 4 = j)
    (h7 : s'.ρ 7 = (h2q3osx1CmpLs μ out j N Nk).length)
    (hm' : s'.μ = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out j N Nk)) (hr : r0 ⊆ s'.r) :
    smOk E lim P d B h2q3osx1CmpBody s' := by
  have hlen := h2q3osx1_cmpLs_len μ out j N Nk
  have hrd : s'.μ (out+j) = μ (out+j) := by
    rw [hm']; simp only [h2q3osx1CmpMem]; rw [if_neg (by omega)]
  have hrd' : (s'.μ (out+j)).toNat = (μ (out+j)).toNat := by rw [hrd]
  have hmem : ((out+j : ℕ) : ℤ) ∈ s'.r := hr (hin (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
  have hnj := hnn j hj
  have hvj := hv j hj
  generalize he : (μ (out+j)).toNat = e at *
  by_cases hA : Nk ≤ e ∧ e < Nk+N
  · have hA1 : Nk < e+1 := by omega
    have hA2 : e - Nk < N := by omega
    simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
    refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
    omega
  · by_cases hge : Nk ≤ e
    · have hA1 : Nk < e+1 := by omega
      have hA2 : ¬ e - Nk < N := by omega
      simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1, hA2]
      refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
      omega
    · have hA1 : ¬ Nk < e+1 := by omega
      simp [smOk, h2q3osx1CmpBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, h0, h1, h2, h3, h4, h7, hrd', hA1]
      refine ⟨⟨by omega, by omega, by exact_mod_cast hmem, by rw [hrd]; exact hnj⟩, ?_⟩
      omega

theorem h2q3osx1_cmp_cost (E : SmEnv) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost E h2q3osx1CmpPre h2q3osx1CmpBody h2q3osx1CmpPost 4 (v 1) cur
      (m3init [out, cur, N, Nk] μ r0) = 56*cur+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3osx1CmpBody, h2q3osx1CmpPre, h2q3osx1CmpPost,
    Finset.sum_const]
  ring

theorem h2q3osx1_cmp_imeets (E : SmEnv) {p : ℕ} {B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some h2q3osx1Cmp) (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r0) (hn : (cur : ℤ) ≤ lim.word) :
    IMeets lim P p d [(out : ℤ),(cur : ℤ),(N : ℤ),(Nk : ℤ)] μ r0 (56*cur+10)
      fun ret μ' r' => ret = ((h2q3osx1CmpLs μ out cur N Nk).length : ℤ) ∧
        μ' = h2q3osx1CmpMem μ out (h2q3osx1CmpLs μ out cur N Nk) ∧ r0 ⊆ r' ∧
        m3cells out (h2q3osx1CmpLs μ out cur N Nk).length ⊆ r' := by
  have hit := h2q3osx1_cmp_iter E out cur N Nk μ r0 hnn
  refine (m3proc3_imeets (d := d) E hB h2q3osx1CmpPre h2q3osx1CmpPost h2q3osx1CmpBody 4 (v 1) cur
    [out, cur, N, Nk] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (by rw [h2q3osx1_cmp_cost]) ?_
  · simp [h2q3osx1CmpPre, smOk, Sm.ok, slRok]; try exact hB1
  · simp [h2q3osx1CmpBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, -⟩ := hit j hj _ rfl
    exact ⟨trivial, by simp only [slEv]; exact h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h7, hm', hr, hc⟩ := hit j hj.le _ rfl
    exact h2q3osx1_cmp_ok E lim P d B out cur N Nk j μ r0 _ hj hsp hsB hB1 hv hnn hin h0 h1 h2 h3 h4
      h7 hm' hr
  · simp [h2q3osx1CmpPost, smOk, Sm.ok, slRok]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, -, -, -, -, h7, hm', hr, hc⟩ := hit cur le_rfl _ rfl
    simp only [m3fin, smRun, h2q3osx1CmpPost, Sm.step, slEv, Function.update_apply,
      ite_true] at h1 h2 h3
    rw [h7] at h1; rw [hm'] at h2
    exact ⟨h1, h2, hr.trans h3, hc.trans h3⟩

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
# shells X1: the table by suffixes of the sites, and the final filter

`osxTb par t` is `osxTab` over the non-`par` sites `≥ t`; the machine holds `osxTb par (n-j)`
after `j` rounds.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def osxSuf {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : List (Fin n) :=
  ((List.finRange n).drop t).filter (· ∉ par)

def osxTb {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : List ℕ := osxTab n (osxSuf par t)

theorem osxSuf_zero {n : ℕ} (par : Finset (Fin n)) : osxSuf par 0 = h2Q3OSRest par := by
  simp [osxSuf, h2Q3OSRest]

theorem osxSuf_n {n : ℕ} (par : Finset (Fin n)) : osxSuf par n = [] := by
  simp [osxSuf, List.drop_eq_nil_of_le]

theorem osxSuf_succ {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    osxSuf par t = if (⟨t, ht⟩ : Fin n) ∈ par then osxSuf par (t+1) else ⟨t, ht⟩ :: osxSuf par (t+1) := by
  have h : (List.finRange n).drop t = ⟨t, ht⟩ :: (List.finRange n).drop (t+1) := by
    rw [List.drop_eq_getElem_cons (by simpa using ht)]
    simp
  unfold osxSuf
  rw [h]
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par <;> simp [List.filter_cons, hp]

theorem osxTb_succ {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    osxTb par t = if (⟨t, ht⟩ : Fin n) ∈ par then osxTb par (t+1) else
      osxTb par (t+1) ++ (osxTb par (t+1)).map (· + (2^t+2^n)) := by
  unfold osxTb
  rw [osxSuf_succ par t ht]
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par <;> simp [hp, osxTab]

theorem osxTb_n {n : ℕ} (par : Finset (Fin n)) : osxTb par n = [0] := by
  simp [osxTb, osxSuf_n, osxTab]

theorem osxTab_len (n : ℕ) : ∀ l : List (Fin n), (osxTab n l).length = 2^l.length
  | [] => rfl
  | a :: l => by simp [osxTab, osxTab_len n l]; ring

theorem osxSuf_len {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxSuf par t).length ≤ n - t := by
  unfold osxSuf
  refine le_trans (List.length_filter_le _ _) ?_
  simp

theorem osxTb_len_le {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxTb par t).length ≤ 2^(n-t) := by
  unfold osxTb
  rw [osxTab_len]
  exact Nat.pow_le_pow_right (by norm_num) (osxSuf_len par t)

theorem osxSuf_nodup {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : (osxSuf par t).Nodup :=
  (List.nodup_finRange n |>.sublist (List.drop_sublist _ _)).filter _

theorem osxAll_len {S : Type} : ∀ (l : List S) (e : List S), e ∈ osxAll l → e.length ≤ l.length
  | [], e, he => by simp [osxAll] at he; simp [he]
  | a :: l, e, he => by
      simp only [osxAll, List.mem_append, List.mem_map] at he
      rcases he with he | ⟨e', he', rfl⟩
      · have := osxAll_len l e he; simp; omega
      · have := osxAll_len l e' he'; simp; omega

theorem osxTab_lt (n : ℕ) (l : List (Fin n)) (hl : l.Nodup) :
    ∀ e ∈ osxTab n l, e < 2^n*(l.length+1) := by
  intro e he
  rw [osx_tab_eq n l hl, List.mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  have h1 := osx_enc_lt n s
  have h2 := osxAll_len l s hs
  unfold osxEnc
  nlinarith

theorem osxTb_lt {n : ℕ} (par : Finset (Fin n)) (t : ℕ) : ∀ e ∈ osxTb par t, e < 2^n*(n+1) := by
  intro e he
  have := osxTab_lt n _ (osxSuf_nodup par t) e he
  have h2 : (osxSuf par t).length ≤ n := le_trans (osxSuf_len par t) (by omega)
  calc e < 2^n*((osxSuf par t).length+1) := this
    _ ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ (by omega)

theorem osx_cands_empty {S : Type} [DecidableEq S] : ∀ (l : List S) (d : ℕ), l.length < d →
    maskCandidates l d = []
  | [], d+1, _ => rfl
  | [], 0, h => absurd h (by simp)
  | a :: l, 0, h => absurd h (by simp)
  | a :: l, d+1, h => by
      rw [osx_cands_cons, osx_cands_empty l (d+1) (by simp at h; omega),
        osx_cands_empty l d (by simp at h; omega)]
      rfl

/-- The `ssub` list with the clamped count `kc`. -/
theorem osx_final_clamp (n k : ℕ) (par : Finset (Fin n)) :
    (maskCandidates (h2Q3OSRest par) k).map (fun s => h2Q3Mask s) =
      (((osxTb par 0).filter (fun e => decide (2^n*(min k (n+1)) ≤ e ∧
        e < 2^n*(min k (n+1))+2^n))).map (· - 2^n*(min k (n+1)))) := by
  have hnd : (h2Q3OSRest par).Nodup := by
    rw [← osxSuf_zero]; exact osxSuf_nodup par 0
  have hlen : (h2Q3OSRest par).length ≤ n := by
    rw [← osxSuf_zero]; simpa using osxSuf_len par 0
  by_cases hk : k ≤ n+1
  · rw [min_eq_left hk, osxTb, osxSuf_zero, osx_final n _ k hnd]
  · have h1 : maskCandidates (h2Q3OSRest par) k = [] := osx_cands_empty _ _ (by omega)
    rw [h1, min_eq_right (by omega)]
    simp only [List.map_nil]
    symm
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
    intro e he
    have := osxTb_lt par 0 e he
    simp only [osxTb_lt, decide_eq_true_eq, not_and, not_lt]
    intro h; omega

theorem osx_rem {n : ℕ} (par : Finset (Fin n)) (t : ℕ) (ht : t < n) :
    (2^t < h2Q3Mask par % 2^(t+1) + 1 ↔ (⟨t, ht⟩ : Fin n) ∈ par) ∧
      h2Q3Mask par % 2^(t+1) - (if (⟨t, ht⟩ : Fin n) ∈ par then 2^t else 0) =
        h2Q3Mask par % 2^t := by
  have hb := h2q3s2a_mask_bit par t ht
  have hs : h2Q3Mask par % 2^(t+1) = h2Q3Mask par % 2^t + 2^t * (h2Q3Mask par / 2^t % 2) :=
    Nat.mod_pow_succ
  have hlt : h2Q3Mask par % 2^t < 2^t := Nat.mod_lt _ (by positivity)
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
  · rw [if_pos hp] at hb ⊢
    rw [hb] at hs
    simp only [hp, iff_true, if_true]
    constructor <;> omega
  · rw [if_neg hp] at hb ⊢
    rw [hb] at hs
    simp only [hp, iff_false, if_false]
    constructor <;> omega

theorem h2q3osx1_copy_zero (μ : ℕ → ℤ) (a off qe : ℕ) : h2q3osx1CopyMem μ a off 0 qe = μ := by
  funext z; simp [h2q3osx1CopyMem]

theorem h2q3osx1_copy_cmpMem (μ : ℕ → ℤ) (out qe : ℕ) (L : List ℕ) :
    h2q3osx1CopyMem (h2q3osx1CmpMem μ out L) out L.length L.length qe =
      h2q3osx1CmpMem μ out (L ++ L.map (· + qe)) := by
  funext z
  simp only [h2q3osx1CopyMem, h2q3osx1CmpMem, List.length_append, List.length_map]
  by_cases h1 : out+L.length ≤ z ∧ z < out+L.length+L.length
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩, if_pos ⟨by omega, by omega⟩]
    have : z - L.length - out < L.length := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (show L.length ≤ z-out by omega),
      show z - L.length - out = z - out - L.length by omega, this,
      List.getElem?_eq_getElem (show z-out-L.length < L.length by omega)]
  · rw [if_neg h1]
    by_cases h2 : out ≤ z ∧ z < out+L.length
    · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show z-out < L.length by omega)]
    · rw [if_neg h2, if_neg (by omega)]

theorem h2q3osx1_cmpLs_cmpMem (μ : ℕ → ℤ) (out N Nk : ℕ) (T : List ℕ) :
    h2q3osx1CmpLs (h2q3osx1CmpMem μ out T) out T.length N Nk =
      ((T.filter fun e => decide (Nk ≤ e ∧ e < Nk+N)).map (· - Nk)) := by
  unfold h2q3osx1CmpLs
  have : ((List.range T.length).map fun i => ((h2q3osx1CmpMem μ out T) (out+i)).toNat) = T := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range] at h2 ⊢
    simp only [h2q3osx1CmpMem]
    rw [if_pos ⟨by omega, by simp at h1; omega⟩]
    simp [List.getD_eq_getElem?_getD, show out+i-out = i by omega, List.getElem?_eq_getElem h2]
  rw [this]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X1: the library, the main procedure and the call adapters

Library at `b`: `b` main (`ssub`), `b+1` pow2, `b+2` half, `b+3` copy, `b+4` cmp. Main locals:
`0 n, 1 par mask, 2 k, 3 out, 4 N, 5 2·pw, 6 pw, 7 rem, 8 bit, 9 cur, 10 qe, 11 m, 12 kc,
13 N·kc, 14 i, 15 (call result)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

def h2q3osx1MainPre (b : ℕ) : List Sm :=
  [.call (b+1) [v 0] 4, .set 5 (v 4), .set 7 (v 1), .set 9 (k 1), .st (v 3) (k 0),
   .set 12 (v 2), .cset (.lt (v 0 +' k 1) (v 2)) 12 (v 0 +' k 1), .set 13 (v 4 *' v 12)]

def h2q3osx1MainBody (b : ℕ) : List Sm :=
  [.call (b+2) [v 5] 6, .set 8 (k 0), .cset (.lt (v 6) (v 7 +' k 1)) 8 (k 1),
   .set 7 (v 7 -' (v 8 *' v 6)), .set 10 (v 6 +' v 4), .set 11 (v 9 *' (k 1 -' v 8)),
   .call (b+3) [v 3, v 9, v 11, v 10] 15, .set 9 (v 9 +' v 11), .set 5 (v 6)]

def h2q3osx1MainPost (b : ℕ) : List Sm := [.call (b+4) [v 3, v 9, v 4, v 13] 15, .set 0 (v 15)]

def h2q3osx1Main (b : ℕ) : Stmt :=
  smStmt (h2q3osx1MainPre b) ;; (Stmt.for 14 (v 0) (smStmt (h2q3osx1MainBody b)) ;;
    smStmt (h2q3osx1MainPost b))

def h2q3osx1Lib (b : ℕ) : Program :=
  [h2q3osx1Main b, h2q3osx1Pow, h2q3k1lHalf, h2q3osx1Copy, h2q3osx1Cmp]

def h2q3osx1E (b : ℕ) : SmEnv where
  O p vals μ := if p = b+1 then 2^(vals.getD 0 0) else if p = b+2 then vals.getD 0 0 / 2
    else if p = b+3 then vals.getD 0 0 else
      (h2q3osx1CmpLs μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0)).length
  Mf p vals μ := if p = b+1 ∨ p = b+2 then μ else if p = b+3 then
      h2q3osx1CopyMem μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0)
    else h2q3osx1CmpMem μ (vals.getD 0 0)
      (h2q3osx1CmpLs μ (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0))
  Rf p vals r := if p = b+3 then r ∪ m3cells (vals.getD 0 0 + vals.getD 1 0) (vals.getD 2 0) else r
  Tc p vals := if p = b+1 then 13*vals.getD 0 0+14 else if p = b+2 then 60*(vals.getD 0 0/2)+40
    else if p = b+3 then 22*vals.getD 2 0+6 else 56*vals.getD 1 0+10

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_ad_pow (hB : (B : ℤ) ≤ lim.word) (hp : P[b+1]? = some h2q3osx1Pow) (n : ℕ)
    (hnB : 2^n ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P (b+1) d [(n : ℤ)] μ r0 ((h2q3osx1E b).Tc (b+1) [n])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+1) [n] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+1) [n] μ ∧ (h2q3osx1E b).Rf (b+1) [n] r ⊆ r' := by
  refine (h2q3osx1_pow_imeets (h2q3osx1E b) hB hp n hnB μ r0 hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simp only [h2q3osx1E, List.getD_cons_zero]
  simpa using hr.trans h3

theorem h2q3osx1_ad_half (hB : (B : ℤ) ≤ lim.word) (hp : P[b+2]? = some h2q3k1lHalf) (L : ℕ)
    (hBL : 4*L+4 ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P (b+2) d [((2*L : ℕ) : ℤ)] μ r0 ((h2q3osx1E b).Tc (b+2) [2*L])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+2) [2*L] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+2) [2*L] μ ∧ (h2q3osx1E b).Rf (b+2) [2*L] r ⊆ r' := by
  refine (h2q3k1l_half_imeets (h2q3osx1E b) hB hp L hBL μ r0 hn).mono
    (by simp [h2q3osx1E, Nat.mul_div_cancel_left]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simpa [h2q3osx1E] using hr.trans h3

theorem h2q3osx1_ad_copy (hB : (B : ℤ) ≤ lim.word) (hp : P[b+3]? = some h2q3osx1Copy)
    (a off m qe : ℕ) (hm : m ≤ off) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hsp : a+off+m ≤ lim.space) (hsB : lim.space ≤ B) (hnn : ∀ i < m, 0 ≤ μ (a+i))
    (hv : ∀ i < m, (μ (a+i)).toNat + qe ≤ B) (hin : m3cells a m ⊆ r) (hn : (m : ℤ) ≤ lim.word) :
    IMeets lim P (b+3) d [(a : ℤ),(off : ℤ),(m : ℤ),(qe : ℤ)] μ r0
      ((h2q3osx1E b).Tc (b+3) [a, off, m, qe])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+3) [a, off, m, qe] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+3) [a, off, m, qe] μ ∧
        (h2q3osx1E b).Rf (b+3) [a, off, m, qe] r ⊆ r' := by
  refine (h2q3osx1_copy_imeets (h2q3osx1E b) hB hp a off m qe hm μ r0 hsp hsB hnn hv
    (hin.trans hr) hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simp only [h2q3osx1E, List.getD_cons_zero, List.getD_cons_succ, if_true]
  exact Set.union_subset (hr.trans h3) h4

theorem h2q3osx1_ad_cmp (hB : (B : ℤ) ≤ lim.word) (hp : P[b+4]? = some h2q3osx1Cmp)
    (out cur N Nk : ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hsp : out+cur ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < cur, (μ (out+i)).toNat + 1 ≤ B) (hnn : ∀ i < cur, 0 ≤ μ (out+i))
    (hin : m3cells out cur ⊆ r) (hn : (cur : ℤ) ≤ lim.word) :
    IMeets lim P (b+4) d [(out : ℤ),(cur : ℤ),(N : ℤ),(Nk : ℤ)] μ r0
      ((h2q3osx1E b).Tc (b+4) [out, cur, N, Nk])
      fun ret μ' r' => ret = (((h2q3osx1E b).O (b+4) [out, cur, N, Nk] μ : ℕ) : ℤ) ∧
        μ' = (h2q3osx1E b).Mf (b+4) [out, cur, N, Nk] μ ∧
        (h2q3osx1E b).Rf (b+4) [out, cur, N, Nk] r ⊆ r' := by
  refine (h2q3osx1_cmp_imeets (h2q3osx1E b) hB hp out cur N Nk μ r0 hsp hsB hB1 hv hnn
    (hin.trans hr) hn).mono (by simp [h2q3osx1E]) ?_
  rintro ret μ' r' ⟨h1, h2, h3, h4⟩
  refine ⟨by simpa [h2q3osx1E] using h1, by simpa [h2q3osx1E] using h2, ?_⟩
  simpa [h2q3osx1E] using hr.trans h3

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
# shells X1: the call steps (`Sm.step`, `Sm.ok`) of the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_step_pow (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+1) [v 0] 4) s =
      ⟨Function.update s.ρ 4 (2^(s.ρ 0)), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_half (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+2) [v 5] 6) s =
      ⟨Function.update s.ρ 6 (s.ρ 5 / 2), s.μ, s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_copy (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+3) [v 3, v 9, v 11, v 10] 15) s =
      ⟨Function.update s.ρ 15 (s.ρ 3), h2q3osx1CopyMem s.μ (s.ρ 3) (s.ρ 9) (s.ρ 11) (s.ρ 10),
        s.r ∪ m3cells (s.ρ 3 + s.ρ 9) (s.ρ 11)⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_step_cmp (s : SlSt) :
    Sm.step (h2q3osx1E b) (.call (b+4) [v 3, v 9, v 4, v 13] 15) s =
      ⟨Function.update s.ρ 15 (h2q3osx1CmpLs s.μ (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13)).length,
        h2q3osx1CmpMem s.μ (s.ρ 3) (h2q3osx1CmpLs s.μ (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13)), s.r⟩ := by
  simp [Sm.step, slEv, h2q3osx1E]

theorem h2q3osx1_ok_pow (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+1]? = some h2q3osx1Pow) (hnB : 2^(s.ρ 0) ≤ B) (hn : ((s.ρ 0 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+1) [v 0] 4) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_pow (d := d+1) hB hp (s.ρ 0) hnB s.μ s.r r0 hr0 hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

theorem h2q3osx1_ok_half (s : SlSt) (L : ℕ) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+2]? = some h2q3k1lHalf) (h5 : s.ρ 5 = 2*L) (hBL : 4*L+4 ≤ B)
    (hn : ((2*L : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+2) [v 5] 6) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_half (d := d+1) hB hp L hBL s.μ s.r r0 hr0 hn
  simpa only [List.map_cons, List.map_nil, slEv, h5] using this

theorem h2q3osx1_ok_copy (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+3]? = some h2q3osx1Copy) (hm : s.ρ 11 ≤ s.ρ 9)
    (hsp : s.ρ 3 + s.ρ 9 + s.ρ 11 ≤ lim.space) (hsB : lim.space ≤ B)
    (hnn : ∀ i < s.ρ 11, 0 ≤ s.μ (s.ρ 3 + i))
    (hv : ∀ i < s.ρ 11, (s.μ (s.ρ 3 + i)).toNat + s.ρ 10 ≤ B) (hin : m3cells (s.ρ 3) (s.ρ 11) ⊆ s.r)
    (hn : ((s.ρ 11 : ℕ) : ℤ) ≤ lim.word) (hr3 : s.ρ 3 ≤ B) (hr9 : s.ρ 9 ≤ B) (hr11 : s.ρ 11 ≤ B)
    (hr10 : s.ρ 10 ≤ B) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+3) [v 3, v 9, v 11, v 10] 15) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_copy (d := d+1) hB hp (s.ρ 3) (s.ρ 9) (s.ρ 11) (s.ρ 10) hm s.μ s.r r0 hr0
    hsp hsB hnn hv hin hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

theorem h2q3osx1_ok_cmp (s : SlSt) (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp : P[b+4]? = some h2q3osx1Cmp)
    (hsp : s.ρ 3 + s.ρ 9 ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hv : ∀ i < s.ρ 9, (s.μ (s.ρ 3 + i)).toNat + 1 ≤ B) (hnn : ∀ i < s.ρ 9, 0 ≤ s.μ (s.ρ 3 + i))
    (hin : m3cells (s.ρ 3) (s.ρ 9) ⊆ s.r) (hn : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word)
    (hr3 : s.ρ 3 ≤ B) (hr9 : s.ρ 9 ≤ B) (hr4 : s.ρ 4 ≤ B) (hr13 : s.ρ 13 ≤ B) :
    Sm.ok (h2q3osx1E b) lim P d B (.call (b+4) [v 3, v 9, v 4, v 13] 15) s := by
  refine ⟨by simp [slRok], hdep, by simp [h2q3osx1E], fun r0 hr0 => ?_⟩
  have := h2q3osx1_ad_cmp (d := d+1) hB hp (s.ρ 3) (s.ρ 9) (s.ρ 4) (s.ρ 13) s.μ s.r r0 hr0
    hsp hsB hB1 hv hnn hin hn
  simpa only [List.map_cons, List.map_nil, slEv] using this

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
# shells X1: the invariant and one round of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The state with the table of the sites `≥ t` built. -/
def h2q3osx1Inv (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (s : SlSt) : Prop :=
  s.ρ 0 = n ∧ s.ρ 1 = h2Q3Mask par ∧ s.ρ 2 = k ∧ s.ρ 3 = out ∧ s.ρ 4 = 2^n ∧ s.ρ 5 = 2^t ∧
  s.ρ 7 = h2Q3Mask par % 2^t ∧ s.ρ 9 = (osxTb par t).length ∧ s.ρ 12 = min k (n+1) ∧
  s.ρ 13 = 2^n * min k (n+1) ∧ s.μ = h2q3osx1CmpMem μ out (osxTb par t) ∧ r0 ⊆ s.r ∧
  m3cells out (osxTb par t).length ⊆ s.r

theorem m3cells_double (out L : ℕ) (r : Set ℤ) (h : m3cells out L ⊆ r) :
    m3cells out (L+L) ⊆ r ∪ m3cells (out+L) L := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq, Set.mem_union] at hz ⊢
  by_cases h' : z < out + L
  · left; exact h (by simp only [m3cells, Set.mem_ofPred_eq]; exact ⟨hz.1, by omega⟩)
  · right; push_cast; constructor <;> omega

theorem m3cells_zero_sub (x : ℕ) (r : Set ℤ) : m3cells x 0 ⊆ r := by
  intro z hz
  simp only [m3cells, Set.mem_ofPred_eq] at hz
  omega

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_tab_val (μ : ℕ → ℤ) (out : ℕ) (T : List ℕ) (i : ℕ) (hi : i < T.length) :
    h2q3osx1CmpMem μ out T (out+i) = ((T.getD i 0 : ℕ) : ℤ) := by
  simp [h2q3osx1CmpMem, hi]

theorem h2q3osx1_step_bit0 (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B)
    (hp : (⟨t, ht⟩ : Fin n) ∉ par) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  have hlen := osxTb_len_le par (t+1)
  have h2n : 2^t * 2 ≤ 2^n := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2 : 2 * (osxTb par (t+1)).length ≤ 2^n := by
    have : 2^(n-(t+1)) * 2 ≤ 2^n := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hremlt : h2Q3Mask par % 2^(t+1) < 2^(t+1) := Nat.mod_lt _ (by positivity)
  have hpt : 2^(t+1) = 2^t * 2 := pow_succ _ _
  have hval : ∀ i < (osxTb par (t+1)).length, s.μ (out+i) = (((osxTb par (t+1)).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par (t+1)).length, (osxTb par (t+1)).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par (t+1) _ (List.getElem_mem hi)
  simp only [hp, iff_false] at hb1
  have hT := osxTb_succ par t ht
  rw [if_neg hp] at hT hb2
  refine ⟨?_, ?_⟩
  swap
  · rw [h2q3osx1Inv, hT]
    simp [smRun, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1, h0, h1, h2, h12, h13]
    exact ⟨by simpa using hb2, by rw [hm]; exact h2q3osx1_copy_cmpMem μ out _ _,
      fun z hz => Set.mem_union_left _ (hr hz), m3cells_double out _ _ hc⟩
  simp [smOk, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
    slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h2q3osx1_ok_half s (2^t) hB hdep hp2 (by rw [h5, hpt]; ring) ?_ ?_
    · omega
    · omega
  · simp [Sm.ok, slRok]
  · simp [Sm.ok, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, hb1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h4]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · refine h2q3osx1_ok_copy _ hB hdep hp3 ?_ ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [slEv, Function.update_apply, h9, h3, h4]
    · omega
    · intro i hi; rw [hval i hi]; positivity
    · intro i hi; rw [hval i hi, Int.toNat_natCast]; have := hlt i hi; omega
    · exact hc
    · have : (osxTb par (t+1)).length ≤ B := by omega
      omega
    · omega
    · omega
    · omega
    · omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · simp [Sm.ok, slRok]


theorem h2q3osx1_step_bit1 (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B)
    (hp : (⟨t, ht⟩ : Fin n) ∈ par) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  have hlen := osxTb_len_le par (t+1)
  have h2n : 2^t * 2 ≤ 2^n := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL2 : 2 * (osxTb par (t+1)).length ≤ 2^n := by
    have : 2^(n-(t+1)) * 2 ≤ 2^n := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hremlt : h2Q3Mask par % 2^(t+1) < 2^(t+1) := Nat.mod_lt _ (by positivity)
  have hpt : 2^(t+1) = 2^t * 2 := pow_succ _ _
  have hval : ∀ i < (osxTb par (t+1)).length, s.μ (out+i) = (((osxTb par (t+1)).getD i 0 : ℕ) : ℤ) := by
    intro i hi; rw [hm]; exact h2q3osx1_tab_val μ out _ i hi
  have hlt : ∀ i < (osxTb par (t+1)).length, (osxTb par (t+1)).getD i 0 < 2^n*(n+1) := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact osxTb_lt par (t+1) _ (List.getElem_mem hi)
  simp only [hp, iff_true] at hb1
  have hT := osxTb_succ par t ht
  rw [if_pos hp] at hT hb2
  refine ⟨?_, ?_⟩
  swap
  · rw [h2q3osx1Inv, hT]
    simp [smRun, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1, h0, h1, h2, h12, h13,
      h2q3osx1_copy_zero]
    exact ⟨hb2, hm, fun z hz => Set.mem_union_left _ (hr hz),
      fun z hz => Set.mem_union_left _ (hc hz)⟩
  simp [smOk, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
    slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h2q3osx1_ok_half s (2^t) hB hdep hp2 (by rw [h5, hpt]; ring) ?_ ?_
    · omega
    · omega
  · simp [Sm.ok, slRok]
  · simp [Sm.ok, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, hb1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h4]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · refine h2q3osx1_ok_copy _ hB hdep hp3 ?_ ?_ hsB ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp [slEv, Function.update_apply, h9, h3, h4]
    · omega
    · exact m3cells_zero_sub _ _
    · exact le_trans (Int.natCast_nonneg B) hB
    · omega
    · omega
    · omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h9]
    omega
  · simp [Sm.ok, slRok]

theorem h2q3osx1_Tc_half (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+2) vals = 60*(vals.getD 0 0/2)+40 := by simp [h2q3osx1E]

theorem h2q3osx1_Tc_copy (b : ℕ) (vals : List ℕ) :
    (h2q3osx1E b).Tc (b+3) vals = 22*vals.getD 2 0+6 := by simp [h2q3osx1E]

theorem h2q3osx1_step_cost (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s) :
    smCost (h2q3osx1E b) (h2q3osx1MainBody b) s ≤
      200 + 60*2^t + 22*(osxTb par (t+1)).length := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  have hdiv : 2^(t+1)/2 = 2^t := by rw [pow_succ]; omega
  obtain ⟨hb1, hb2⟩ := osx_rem par t ht
  by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
  · simp only [hp, iff_true] at hb1
    simp [smCost, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1,
      h2q3osx1_Tc_half, h2q3osx1_Tc_copy]
    omega
  · simp only [hp, iff_false] at hb1
    simp [smCost, h2q3osx1MainBody, h2q3osx1_step_half, h2q3osx1_step_copy, Sm.step.eq_1, Sm.step.eq_5,
      Sm.cost, Expr.cost, Cn.cost, slEv, Cn.b, Function.update_apply, h5, h7, h4, h9, h3, hdiv, hb1,
      h2q3osx1_Tc_half, h2q3osx1_Tc_copy]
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
# shells X1: the prefix of the main procedure (power, registers, first cell)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_pre (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainPre b)
        (m3init [n, h2Q3Mask par, k, out] μ r0) ∧
      h2q3osx1Inv n k out par μ r0 n
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) := by
  have hpm := h2q3s2a_mask_lt par
  have h2n : n < 2^n := Nat.lt_two_pow_self
  have hN1 : 1 ≤ 2^n := Nat.one_le_two_pow
  have hmk : min k (n+1) ≤ n+1 := min_le_right _ _
  have hNk : 2^n * min k (n+1) ≤ 2^n*(n+1) := Nat.mul_le_mul_left _ hmk
  have hwB : (2^n : ℕ) ≤ B := by omega
  have hnB : ((n : ℕ) : ℤ) ≤ lim.word := by
    have : n ≤ B := by omega
    exact le_trans (by exact_mod_cast this) hB
  have hcase : (n+1 < k ∧ min k (n+1) = n+1) ∨ (¬ n+1 < k ∧ min k (n+1) = k) := by omega
  rcases hcase with ⟨hk, hmin⟩ | ⟨hk, hmin⟩ <;> rw [hmin] at hNk <;> constructor
  all_goals first
    | (simp only [smOk, h2q3osx1MainPre]
       refine ⟨?_, ?_⟩
       · refine h2q3osx1_ok_pow _ hB hdep hp1 ?_ ?_ <;> simp [m3init]
         · omega
         · exact hnB
       · simp [h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3, Sm.step.eq_5, Sm.ok, slRok, slEv, Cn.ok,
           Cn.b, m3init, Function.update_apply, hk, hmin]
         omega)
    | (simp [h2q3osx1Inv, smRun, h2q3osx1MainPre, h2q3osx1_step_pow, Sm.step.eq_1, Sm.step.eq_3,
        Sm.step.eq_5, slEv, Cn.b, m3init, Function.update_apply, hk, hmin]
       rw [osxTb_n]
       refine ⟨(Nat.mod_eq_of_lt hpm).symm, rfl, ?_, ?_⟩
       · funext z
         by_cases hz : z = out
         · subst hz; simp [h2q3osx1CmpMem]
         · simp [h2q3osx1CmpMem, Function.update_apply, hz]
           intro h1 h2; omega
       · intro z hz
         simp only [m3cells, Set.mem_ofPred_eq, List.length_singleton] at hz
         have : z = (out : ℤ) := by omega
         rw [this]; exact Set.mem_insert _ _)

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
# shells X1: the main loop and the final call
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {b B : ℕ}

theorem h2q3osx1_stepAll (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (ht : t < n) (s : SlSt) (hI : h2q3osx1Inv n k out par μ r0 (t+1) s)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    smOk (h2q3osx1E b) lim P d B (h2q3osx1MainBody b) s ∧
      h2q3osx1Inv n k out par μ r0 t (smRun (h2q3osx1E b) (h2q3osx1MainBody b) s) ∧
      smCost (h2q3osx1E b) (h2q3osx1MainBody b) s ≤ 200 + 60*2^t + 22*(osxTb par (t+1)).length := by
  refine ⟨?_, ?_, h2q3osx1_step_cost n k out par μ r0 t ht s hI⟩
  · by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
    · exact (h2q3osx1_step_bit1 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).1
    · exact (h2q3osx1_step_bit0 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).1
  · by_cases hp : (⟨t, ht⟩ : Fin n) ∈ par
    · exact (h2q3osx1_step_bit1 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).2
    · exact (h2q3osx1_step_bit0 n k out par μ r0 t ht s hI hB hdep hp2 hp3 hsp hsB hBig hp).2

theorem h2q3osx1_inv_upd (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ) (t : ℕ)
    (s : SlSt) (x v : ℕ) (hx : x = 14) (hI : h2q3osx1Inv n k out par μ r0 t s) :
    h2q3osx1Inv n k out par μ r0 t { s with ρ := Function.update s.ρ x v } := by
  subst hx
  obtain ⟨h0, h1, h2, h3, h4, h5, h7, h9, h12, h13, hm, hr, hc⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm, hr, hc⟩ <;>
    simpa [Function.update_apply]

theorem h2q3osx1_loop (n k out : ℕ) (par : Finset (Fin n)) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hB : (B : ℤ) ≤ lim.word) (hdep : d < lim.depth) (hp1 : P[b+1]? = some h2q3osx1Pow)
    (hp2 : P[b+2]? = some h2q3k1lHalf) (hp3 : P[b+3]? = some h2q3osx1Copy)
    (hsp : out+2^n ≤ lim.space) (hsB : lim.space ≤ B) (hBig : 2^n*(n+1)+5*2^n+4 ≤ B) :
    ∀ j ≤ n, h2q3osx1Inv n k out par μ r0 (n-j)
      (smIter (h2q3osx1E b) (h2q3osx1MainBody b) 14
        (smRun (h2q3osx1E b) (h2q3osx1MainPre b) (m3init [n, h2Q3Mask par, k, out] μ r0)) j) := by
  have hpre := (h2q3osx1_pre (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
    hB hdep hp1 hsp hsB hBig).2
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, Nat.sub_zero]
    exact h2q3osx1_inv_upd n k out par μ r0 n _ 14 0 rfl hpre
  | succ j ih =>
    intro hj
    have hI := ih (by omega)
    have hn : n - j = (n-(j+1)) + 1 := by omega
    rw [hn] at hI
    have := (h2q3osx1_stepAll (b := b) (B := B) (lim := lim) (P := P) (d := d) n k out par μ r0
      (n-(j+1)) (by omega) _ hI hB hdep hp2 hp3 hsp hsB hBig).2.1
    simp only [smIter]
    exact h2q3osx1_inv_upd n k out par μ r0 _ _ 14 (j+1) rfl this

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
# shells X1: word bounds and the geometric sums of the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3osx1_big (n W : ℕ) (h16 : 16^n ≤ W) (h100 : 100 ≤ W) :
    2^n*(n+1)+5*2^n+4 ≤ W := by
  by_cases hn : n ≤ 3
  · interval_cases n <;> omega
  · have h1' : n-1 < 8^(n-1) := Nat.lt_pow_self (show 1 < 8 by norm_num)
    have h1 : n ≤ 8^(n-1) := by omega
    have h8 : 8*8^(n-1) = 8^n := by
      rw [← pow_succ']; congr 1; omega
    have h2 : n+7 ≤ 8^n := by omega
    have h3 : 16^n = 2^n*8^n := by
      rw [← mul_pow]; norm_num
    have h4 : 4 ≤ 2^n := by
      calc 4 = 2^2 := by norm_num
        _ ≤ 2^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2^n*(n+1)+5*2^n+4 ≤ 2^n*(n+7) := by nlinarith
      _ ≤ 2^n*8^n := Nat.mul_le_mul_left _ (by omega)
      _ = 16^n := h3.symm
      _ ≤ W := h16

theorem h2q3osx1_geo (n : ℕ) : (∑ j ∈ Finset.range n, 2^j) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem h2q3osx1_geo' (n : ℕ) : (∑ j ∈ Finset.range n, 2^(n-1-j)) + 1 = 2^n := by
  have := h2q3osx1_geo n
  rw [← this]
  congr 1
  exact (Finset.sum_range_reflect (fun j => 2^j) n)

/-- The clock of the loop. -/
theorem h2q3osx1_sum (n C : ℕ) (f : ℕ → ℕ) (hf : ∀ j < n, f j ≤ C + 60*2^(n-1-j) + 22*2^j) :
    (∑ j ∈ Finset.range n, f j) ≤ C*n + 82*2^n := by
  calc (∑ j ∈ Finset.range n, f j) ≤ ∑ j ∈ Finset.range n, (C + 60*2^(n-1-j) + 22*2^j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.mp hj)
    _ = C*n + 60*(∑ j ∈ Finset.range n, 2^(n-1-j)) + 22*(∑ j ∈ Finset.range n, 2^j) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        simp [mul_comm]
    _ ≤ C*n + 82*2^n := by
        have h1 := h2q3osx1_geo n
        have h2 := h2q3osx1_geo' n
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
# H2 / Q3, bank F1a band: `h2q3k1at_band_eq`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1at_band_eq_done : stub_pi% @h2q3k1at_band_eq.stmt := by
  intro x _ hp hn source plan b hb z right
  have hs : (finProdFinEquiv.symm z).1.val/(x.n*x.n) =
      (h2q3k1aSlab z*(x.n*x.n))/(x.n*x.n) := by
    have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
    rw [Nat.mul_div_cancel _ hnn]; rfl
  unfold h2q3k1aBand h2q3k1atGated h2q3k1a2Phys h2q3k1aBandNo
  cases right
  · refine congrArg (fun B => walshRegionalSourceGatedBand false B _ _ _ _ _ _ _ _) ?_
    exact l2bk_physicalWalshBand_congr hp hs _ _ _ _ _
  · refine congrArg (fun B => walshRegionalSourceGatedBand true B _ _ _ _ _ _ _ _) ?_
    exact l2bk_physicalWalshBand_congr hp hs _ _ _ _ _

end

end Frontier
end APSPResearch


end
