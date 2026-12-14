import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Submission.M112
import Submission.M120
import Submission.M131
import Submission.M132
import Submission.M144
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M71
import Submission.M75
import Submission.M76
import Submission.M79
import Submission.M81
import Submission.M82
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G17: sums of run sizes and the space bound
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

theorem nsd_keysOf_eq (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) {μ : ℕ → ℤ}
    (hμ : ∀ y < k.fr₁, μ y = mem y) (s : Fin k.ng) : k.keysOf μ s = k.keysOf mem s := by
  have := (nsd_keys_cell h s).2.1
  obtain ⟨-, -, -, -, hr35, -⟩ := h
  simp only [H2Q3NKObj.keysOf]
  rw [hμ _ (by omega)]

theorem nsd_rowOut_eq (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) {μ : ℕ → ℤ}
    (hμ : ∀ y < k.fr₁, μ y = mem y) (z : Fin (h2QReqs x hp)) :
    h2Q3NRowOut k μ z = h2Q3NRowOut k mem z := by
  unfold h2Q3NRowOut
  congr 1
  exact List.map_congr_left fun s _ => nsd_keysOf_eq h hμ s

theorem nsd_rowOut_le_K (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live)
    (z : Fin (h2QReqs x hp)) : h2Q3NRowOut k mem z ≤ nsdK k mem := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrz, -⟩ := h
  have hnd : (k.rl z).Nodup := (hrz z).2.2.2.1.imp (fun h => ne_of_lt h)
  unfold h2Q3NRowOut nsdK
  rw [← List.sum_toFinset (fun s => k.keysOf mem s) hnd]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem nsd_S_new (j : ℕ) (hj : j < h2QReqs x hp)
    (hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j) :
    nsdS k mem rt wt (j+1) = nsdS k mem rt wt j+
      (2*(k.rl ⟨j, hj⟩).length+h2Q3NRowOut k mem ⟨j, hj⟩) := by
  unfold nsdS
  rw [nsd_reps_succ rt wt mem j hj, if_pos hl, Finset.sum_insert]
  · ring
  · simp [nsdReps]

theorem nsd_S_skip (j : ℕ) (hj : j < h2QReqs x hp)
    (hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j ≠ j) :
    nsdS k mem rt wt (j+1) = nsdS k mem rt wt j := by
  unfold nsdS
  rw [nsd_reps_succ rt wt mem j hj, if_neg hl]

theorem nsd_S_le (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (j : ℕ) :
    nsdS k mem rt wt j ≤ ∑ s, k.rows s*(k.keysOf mem s+2) := by
  have := nsd_rows_cells k h (nsdReps (x := x) (hp := hp) rt wt mem j) (nsd_reps_uniq hr j) mem
  unfold nsdS
  exact this

/-- The space needed by the row call of a new run. -/
theorem nsd_space_new (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (j : ℕ)
    (hj : j < h2QReqs x hp) (hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j) (a : ℕ)
    (ha : a ≤ nsdA0 k+nsdS k mem rt wt j) :
    a+2*(k.rl ⟨j, hj⟩).length+nsdK k mem+h2Q3NRowWs k.o+h2Q3NRowOut k mem ⟨j, hj⟩ ≤ lim.space := by
  have hsp := E.sp
  unfold h2Q3NSelCells at hsp
  have h1 := nsd_S_le E.hrec hr (j+1)
  rw [nsd_S_new j hj hl] at h1
  have h0 : nsdA0 k = k.fr₁+8*h2QReqs x hp+(10+k.o.T*k.o.F) := by
    unfold nsdA0 nsdScr nsdTop nsdG; omega
  unfold nsdK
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G18: the new-run branch of the first loop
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

theorem nsd_rowWork_eq (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) {μ : ℕ → ℤ}
    (hμ : ∀ y < k.fr₁, μ y = mem y) (z : Fin (h2QReqs x hp)) :
    h2Q3NRowWork k μ z = h2Q3NRowWork k mem z := by
  unfold h2Q3NRowWork
  congr 3
  exact List.map_congr_left fun s _ => by rw [nsd_keysOf_eq h hμ s]

theorem nsd_newA_cost (s : SlSt) : smCost h2q3nkuE0 nsdNewA s ≤ 40 := by
  simp [smCost, Sm.cost, nsdNewA, Expr.cost]

theorem nsd_newB_cost (s : SlSt) : smCost h2q3nkuE0 nsdNewB s ≤ 20 := by
  simp [smCost, Sm.cost, nsdNewB, Expr.cost]

theorem nsd_lp_cost (s : SlSt) : smCost h2q3nkuE0 nsdLP s ≤ 10 := by
  simp [smCost, Sm.cost, nsdLP, Expr.cost]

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G19: one round of the first loop (old run)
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

/-- The cost of a round of the first loop. -/
def nsdRB (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (rt wt c j : ℕ) : ℕ :=
  200 + if h : j < h2QReqs x hp then
    (if nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j then c*h2Q3NRowWork k mem ⟨j, h⟩ else 0)
  else 0

theorem nsd_lp_step (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {jr : ℕ}
    {t : SlSt} (hI : NsdLI k mem live rt wt dsc jr t) (j : ℕ) (hj : j < h2QReqs x hp)
    (h28 : t.ρ 28 = j) :
    smOk h2q3nkuE0 lim P d B nsdLP t ∧
    (smRun h2q3nkuE0 nsdLP t).ρ 29 = nsdFirst (nsdNat mem wt) (nsdNat mem rt) j ∧
    (∀ y, y ≠ 29 → (smRun h2q3nkuE0 nsdLP t).ρ y = t.ρ y) ∧
    (smRun h2q3nkuE0 nsdLP t).μ = t.μ ∧ (smRun h2q3nkuE0 nsdLP t).r = t.r := by
  have hsT := nsd_space_top E
  have hrp := hI.rp j hj
  have hsc : nsdScr k = nsdTop k+3*h2QReqs x hp := rfl
  obtain ⟨e1, e2, e3, e4⟩ := nsd_lp_run t (nsdScr k) j _ hI.r21 h28 hrp.1
  refine ⟨nsd_lp_ok t (nsdScr k) j _ hI.r21 h28 (by omega) ⟨hrp.1, hrp.2, by omega⟩, e1, e2, e3, e4⟩

theorem nsd_round_old (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr}
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {j : ℕ}
    {t : SlSt} (hI : NsdLI k mem live rt wt dsc j t) (hj : j < h2QReqs x hp)
    (hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j ≠ j) (h28 : t.ρ 28 = j)
    (r1 : Set ℤ) (hr1 : t.r ⊆ r1) (c : ℕ) :
    IEnds lim P d (nsdLoopBody A) t.σ r1 (nsdRB k mem rt wt c j) fun σ' r' =>
      ∃ t', NsdLI k mem live rt wt dsc (j+1) t' ∧ t'.ρ 28 = j ∧ σ' = t'.σ ∧ t'.r ⊆ r' := by
  obtain ⟨hok, e1, e2, e3, e4⟩ := nsd_lp_step hB hBsp E hI j hj h28
  have hrb : nsdRB k mem rt wt c j = 200 := by simp [nsdRB, hj, hl]
  rw [hrb]
  unfold nsdLoopBody nsdSeq
  refine IEnds.mono (nsd_sm_seq hB nsdLP t r1 hr1 hok (T1 := 10) (T5 := 190)
    (nsd_lp_cost t) (fun r' hr' => ?_)) (by omega) (fun _ _ h => h)
  have h29 : (smRun h2q3nkuE0 nsdLP t).σ.loc 29 =
      ((nsdFirst (nsdNat mem wt) (nsdNat mem rt) j : ℕ) : ℤ) := by
    show (((smRun h2q3nkuE0 nsdLP t).ρ 29 : ℕ) : ℤ) = _
    rw [e1]
  have h28' : (smRun h2q3nkuE0 nsdLP t).σ.loc 28 = (j : ℤ) := by
    show (((smRun h2q3nkuE0 nsdLP t).ρ 28 : ℕ) : ℤ) = _
    rw [e2 28 (by norm_num), h28]
  refine IEnds.iteL (t := ((nsdFirst (nsdNat mem wt) (nsdNat mem rt) j : ℕ) : ℤ) = (j : ℤ))
    (ICR.eq (IPR.var h29) (IPR.var h28')) (fun ht => absurd (by exact_mod_cast ht) hl)
    (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  refine IEnds.skip ⟨smRun h2q3nkuE0 nsdLP t, ?_, by rw [e2 28 (by norm_num), h28], rfl, hr'⟩
  have hjj : j + 1 ≤ h2QReqs x hp := by omega
  refine nsd_li_congr E hI (Nat.le_succ j) hjj _ (fun y hy h24 => e2 y (by omega)) (by rw [e2 24 (by norm_num)])
    (by rw [e2 24 (by norm_num), nsd_S_skip j hj hl]; exact hI.a_hi) (fun y _ => by rw [e3]) (by rw [e4])
    (fun z hz1 hz2 hz3 => ?_)
  have : z.val = j := by omega
  exact absurd (this ▸ hz3) hl
  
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G20: one round of the first loop (new run)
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

theorem nsd_round_new (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr} {c : ℕ}
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c A P)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols) {j : ℕ}
    {t : SlSt} (hI : NsdLI k mem live rt wt dsc j t) (hj : j < h2QReqs x hp)
    (hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j) (h28 : t.ρ 28 = j)
    (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (nsdLoopBody A) t.σ r1 (nsdRB k mem rt wt c j) fun σ' r' =>
      ∃ t', NsdLI k mem live rt wt dsc (j+1) t' ∧ t'.ρ 28 = j ∧ σ' = t'.σ ∧ t'.r ⊆ r' := by
  classical
  obtain ⟨hok, e1, e2, e3, e4⟩ := nsd_lp_step (P := P) (d := d) hB hBsp E hI j hj h28
  have hrb : nsdRB k mem rt wt c j = 200 + c*h2Q3NRowWork k mem ⟨j, hj⟩ := by
    simp [nsdRB, hj, hl]
  rw [hrb]
  have hsT := nsd_space_top E
  have hsc : nsdScr k = nsdTop k+3*h2QReqs x hp := rfl
  have hdep := E.dep
  have hR := hI.reg
  set a0 := t.ρ 24 with ha0
  have hAlo := hI.a_lo
  have hAhi := hI.a_hi
  have hsp := nsd_space_new E hr j hj hl a0 hAhi
  have hlen : mem (k.rOff+2*j+1) = (nsdLen k j : ℤ) := nsd_len_cell E.hrec j hj
  have hlen' : nsdLen k j = (k.rl ⟨j, hj⟩).length := by simp [nsdLen, hj]
  obtain ⟨hdn, hdr⟩ := nsd_len_dense E.hrec
  have hr35 : k.r₁+6 ≤ k.fr₁ := E.hrec.2.2.2.2.1
  have hfrsp : k.fr₁ < lim.space := by have := E.sp; unfold h2Q3NSelCells at this; omega
  have hlenμ : t.μ (k.rOff+j*2+1) = ((k.rl ⟨j, hj⟩).length : ℤ) := by
    rw [hI.below _ (by omega), show k.rOff+j*2+1 = k.rOff+2*j+1 by ring, hlen, hlen']
  have hmem : ((k.rOff+j*2+1 : ℕ) : ℤ) ∈ t.r := hI.sub (by
    have := hdn j hj; rwa [show k.rOff+j*2+1 = k.rOff+2*j+1 by ring])
  set len := (k.rl ⟨j, hj⟩).length with hlen2
  set K := nsdK k mem with hK
  set RO := h2Q3NRowOut k mem ⟨j, hj⟩ with hRO
  have hROK : RO ≤ K := nsd_rowOut_le_K E.hrec ⟨j, hj⟩
  set s1 := smRun h2q3nkuE0 nsdLP t with hs1
  have s16 : s1.ρ 6 = k.rOff := by rw [e2 6 (by norm_num)]; exact hR.r6
  have s128 : s1.ρ 28 = j := by rw [e2 28 (by norm_num)]; exact h28
  have s124 : s1.ρ 24 = a0 := e2 24 (by norm_num)
  have s125 : s1.ρ 25 = K := by rw [e2 25 (by norm_num)]; exact hI.r25
  have hnaok := nsd_na_ok (P := P) (d := d) (lim := lim) (B := B) s1 k.rOff j a0 len K s16 s128 s124 s125
    (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨by rw [e3]; exact hlenμ, by rw [e4]; exact hmem, by omega⟩
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := nsd_na_run s1 k.rOff j a0 len K s16 s128 s124 s125
    (by rw [e3]; exact hlenμ)
  set s2 := smRun h2q3nkuE0 nsdNewA s1 with hs2
  have h29 : s1.σ.loc 29 = ((nsdFirst (nsdNat mem wt) (nsdNat mem rt) j : ℕ) : ℤ) := by
    show ((s1.ρ 29 : ℕ) : ℤ) = _
    rw [e1]
  have h28' : s1.σ.loc 28 = (j : ℤ) := by
    show ((s1.ρ 28 : ℕ) : ℤ) = _
    rw [s128]
  unfold nsdLoopBody nsdSeq
  refine IEnds.mono (nsd_sm_seq hB nsdLP t r1 hr1 hok (T1 := 10) (T5 := 190+c*h2Q3NRowWork k mem ⟨j, hj⟩)
    (nsd_lp_cost t) (fun r' hr' => ?_)) (by omega) (fun _ _ h => h)
  refine IEnds.iteL (t := ((nsdFirst (nsdNat mem wt) (nsdNat mem rt) j : ℕ) : ℤ) = (j : ℤ))
    (ICR.eq (IPR.var h29) (IPR.var h28')) (fun ht => ?_) (fun ht => absurd (by rw [hl]) ht)
    (by simp [Cond.cost, Expr.cost]; omega)
  unfold nsdNewS nsdSeq
  refine IEnds.mono (nsd_sm_seq hB nsdNewA s1 r' (by rw [e4]; exact hr') hnaok (T1 := 40)
    (T5 := 28+c*h2Q3NRowWork k mem ⟨j, hj⟩) (nsd_newA_cost _) (fun r2 hr2 => ?_)) (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  obtain ⟨hF0, hT0, -⟩ := nsr_obj_facts k.o E.hrec.1
  have hsub2 : t.r ⊆ r2 := fun y hy => hr2 (by rw [n7, e4]; exact hy)
  have hn5 : ∀ y, y ≠ 24 → y ≠ 29 → y ≠ 30 → y ≠ 31 → y ≠ 32 → y ≠ 33 → s2.ρ y = t.ρ y := fun y h1 h2 h3 h4 h5 h6 =>
    (n5 y h3 h4 h5 h6).trans (e2 y h2)
  have s21 : s2.ρ 1 = k.r₁ := by rw [hn5 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR.r1
  have s219 : s2.ρ 19 = nsdG k := by rw [hn5 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hR.r19
  have s228 : s2.ρ 28 = j := by rw [hn5 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h28
  have hv : (([v 1, v 19, v 28, v 31, v 32, v 33].map (slEv s2.ρ)).map (fun z : ℕ => (z : ℤ))) =
      [(k.r₁ : ℤ), (nsdG k : ℤ), (j : ℤ), (a0 : ℤ), ((a0+(len+len) : ℕ) : ℤ),
        ((a0+(len+len)+K : ℕ) : ℤ)] := by
    simp only [List.map_cons, List.map_nil, slEv, s21, s219, s228, n1, n3, n4, n2]
  have hKE : H2Q3NKEnv C Q Nb M ε ps lim k t.μ r2 :=
    ⟨hn, source, plan, b, hb, nsr_krec_frame k E.hrec (fun z hz => hI.below z hz) (hI.sub.trans hsub2)⟩
  have hgl := h2q3s7c_globAt_frame C hI.glob (fun z hz => rfl) hsub2 le_rfl
  have hROμ : h2Q3NRowOut k t.μ ⟨j, hj⟩ = RO := nsd_rowOut_eq E.hrec hI.below _
  have hRWμ : h2Q3NRowWork k t.μ ⟨j, hj⟩ = h2Q3NRowWork k mem ⟨j, hj⟩ := nsd_rowWork_eq E.hrec hI.below _
  have hit := hrow lim (d+1) k t.μ r2 ⟨j, hj⟩ (nsdG k) (nsdTop k) a0 (a0+(len+len)) (a0+(len+len)+K)
    hKE E.std (by omega) hcols hgl (by unfold nsdG; omega) (by unfold nsdTop nsdG nsdA0 nsdScr at *; omega)
    (by omega) (by rw [hROμ]; omega) (by rw [hROμ]; omega) E.w1 (E.w2 hT0) E.w4
  rw [hRWμ] at hit
  refine IEnds.mono (nsd_call_seq hB A.row [v 1, v 19, v 28, v 31, v 32, v 33] 24 s2 r2
    (by simp [slRok]) (by omega) (T' := c*h2Q3NRowWork k mem ⟨j, hj⟩) (R := _) (by rw [hv]; exact hit)
    (by rintro ret μ' r' ⟨a', rfl, -⟩; exact Int.natCast_nonneg _) (REST := smStmt nsdNewB) (T5 := 20)
    (fun ret μ' r'' hR' => ?_)) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  obtain ⟨a', rfl, ha1, ha2, hsame, hliv, hrowat⟩ := hR'
  rw [hROμ] at ha2
  simp only [Int.toNat_natCast]
  set s3 : SlSt := ⟨Function.update s2.ρ 24 a', μ', r''⟩ with hs3
  have s327 : s3.ρ 27 = nsdPt k := by
    show Function.update s2.ρ 24 a' 27 = _
    rw [Function.update_of_ne (by norm_num), hn5 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact hI.r27
  have s328 : s3.ρ 28 = j := by
    show Function.update s2.ρ 24 a' 28 = _
    rw [Function.update_of_ne (by norm_num)]; exact s228
  have s331 : s3.ρ 31 = a0 := by
    show Function.update s2.ρ 24 a' 31 = _
    rw [Function.update_of_ne (by norm_num)]; exact n1
  have hptj : nsdPt k+j < lim.space := by unfold nsdPt; omega
  have hnb := nsd_nb_ok (P := P) (d := d) (lim := lim) (B := B) s3 (nsdPt k) j a0 s327 s328 s331
    (by omega) hptj
  obtain ⟨q1, q2, q3⟩ := nsd_nb_run s3 (nsdPt k) j a0 s327 s328 s331
  refine IEnds.mono (smIEnds h2q3nkuE0 hB nsdNewB s3 r'' (subset_refl _) hnb) (nsd_newB_cost _) ?_
  rintro σ' r3 ⟨rfl, hr3⟩
  refine ⟨smRun h2q3nkuE0 nsdNewB s3, ?_, by rw [q1]; exact s328, rfl, hr3⟩
  have t24 : (smRun h2q3nkuE0 nsdNewB s3).ρ 24 = a' := by
    rw [q1]; show Function.update s2.ρ 24 a' 24 = _; simp
  have hjj : j + 1 ≤ h2QReqs x hp := by omega
  have hSj : nsdS k mem rt wt (j+1) = nsdS k mem rt wt j+(2*len+RO) := nsd_S_new j hj hl
  have ePt : nsdPt k = nsdScr k+h2QReqs x hp := rfl
  have eA0 : nsdA0 k = nsdScr k+3*h2QReqs x hp := rfl
  have eTop : nsdTop k = nsdG k+(10+k.o.T*k.o.F) := rfl
  have eG : nsdG k = k.fr₁+2*h2QReqs x hp := rfl
  have hlt : a0+(len+len) ≤ a' := ha1
  have hy2 : ∀ y, y ≠ nsdPt k+j → (smRun h2q3nkuE0 nsdNewB s3).μ y = μ' y := fun y hy => by
    rw [q2, Function.update_of_ne hy]
  refine nsd_li_congr E hI (Nat.le_succ j) hjj _ (fun y hy h24 => ?_) (by rw [t24]; omega)
    (by rw [t24, hSj]; omega) (fun y hy => ?_) (fun y hy => ?_) (fun z hz1 hz2 hz3 => ?_)
  · rw [q1]; show Function.update s2.ρ 24 a' y = _
    rw [Function.update_of_ne h24]
    exact hn5 y h24 (by omega) (by omega) (by omega) (by omega) (by omega)
  · unfold NsdDep at hy
    have hy' : y ≠ nsdPt k+j := by omega
    rw [hy2 y hy']
    refine hsame y ⟨Or.inl ?_, Or.inl ?_⟩ <;> omega
  · rw [q3]
    exact Set.mem_insert_of_mem _ (hliv (hr2 (by rw [n7, e4]; exact hy)))
  · obtain rfl : z = ⟨j, hj⟩ := Fin.ext (show z.val = j by omega)
    refine ⟨a0, a0+(len+len), a', hAlo, by rw [t24], by omega, by omega, ?_, ?_, ?_⟩
    · have hne : ∀ y, (y < k.r₁ ∨ (a0 ≤ y ∧ y < a')) → y ≠ nsdPt k+j := fun y hy => by omega
      refine nsd_rowAt_frame E.hrec.2.2.2.2.2.2.2.2.2.2.2.2.2 hrowat
        (fun y hy => (hsame y ⟨Or.inl (by omega), Or.inl (by omega)⟩).trans (hI.below y (by omega)))
        (by omega) (by omega) (fun y hy => hy2 y (hne y hy)) ?_
      rw [q3]; exact Set.subset_insert _ _
    · rw [q2]; simp
    · rw [q3]; simp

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G21: the first loop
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

theorem nsd_li_init (t : SlSt) (h : NsdLS k mem live rt wt dsc t) :
    NsdLI k mem live rt wt dsc 0 t := by
  have hb := h.base
  refine ⟨hb.reg, hb.r20, hb.r21, h.r25, h.r27, hb.below, hb.sub, hb.glob, h.rp, by rw [hb.r24],
    by rw [hb.r24]; simp [nsdS, nsdReps], fun z hz => absurd hz (by omega)⟩

theorem nsd_sum_rb (c : ℕ) (m : ℕ) (hm : m ≤ h2QReqs x hp) :
    ∑ j ∈ Finset.range m, nsdRB k mem rt wt c j =
      200*m + c*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem m, h2Q3NRowWork k mem z := by
  induction m with
  | zero => simp [nsdReps]
  | succ m ih =>
    have hm' : m < h2QReqs x hp := by omega
    rw [Finset.sum_range_succ, ih (by omega), nsd_reps_succ rt wt mem m hm']
    by_cases hf : nsdFirst (nsdNat mem wt) (nsdNat mem rt) m = m
    · rw [if_pos hf, Finset.sum_insert (by simp [nsdReps])]
      simp only [nsdRB, hm', dite_true, hf, if_true]
      ring
    · rw [if_neg hf]
      simp only [nsdRB, hm', dite_true, hf, if_false]
      ring

theorem nsd_loop1 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr} {c : ℕ}
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c A P)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols)
    (t : SlSt) (hLS : NsdLS k mem live rt wt dsc t) (r0 : Set ℤ) (hr0 : t.r ⊆ r0) :
    IEnds lim P d (Stmt.for 28 (v 12) (nsdLoopBody A)) t.σ r0
      ((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+nsdRB k mem rt wt c j+7))+(v 12).cost+5)
      fun σ' r' => ∃ t', NsdLI k mem live rt wt dsc (h2QReqs x hp) t' ∧ σ' = t'.σ ∧ t'.r ⊆ r' := by
  have hw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word := by
    have := E.std.space_le; have := nsd_space_top E; unfold nsdTop nsdG at *; omega
  have hLI0 := nsd_li_init t hLS
  have hjj := fun j (hj : j < h2QReqs x hp) => hj
  refine IEnds.mono (h2q3nkr_for hB 28 (v 12) (h2QReqs x hp) (nsdLoopBody A) t r0 hr0
    (fun j t => NsdLI k mem live rt wt dsc j t ∧ t.ρ 28 = j ∧ j ≤ h2QReqs x hp)
    (fun j t => NsdLI k mem live rt wt dsc (j+1) t ∧ t.ρ 28 = j ∧ j < h2QReqs x hp)
    (fun j => nsdRB k mem rt wt c j) ?_ (fun j t h => h.2.1) ?_ ?_ ?_ hw) le_rfl
    (fun σ r ⟨t', h1, h2, h3⟩ => ⟨t', h1.1, h2, h3⟩)
  · refine ⟨nsd_li_congr E hLI0 le_rfl (by omega) _ (fun y hy h24 => ?_) le_rfl (by simpa using hLI0.a_hi)
      (fun y _ => rfl) subset_rfl (fun z h1 h2 => by omega), by simp, by omega⟩
    simp [Function.update_apply, show y ≠ 28 by omega]
  · rintro j hj t ⟨hI, h28, -⟩ r1 hr1
    by_cases hl : nsdFirst (nsdNat mem wt) (nsdNat mem rt) j = j
    · refine (nsd_round_new hB hBsp hrow E hr hcols hI hj hl h28 r1 hr1).mono le_rfl ?_
      rintro σ' r' ⟨t', h1, h2, h3, h4⟩
      exact ⟨t', ⟨h1, h2, hj⟩, h2, h3, h4⟩
    · refine (nsd_round_old (c := c) hB hBsp E hI hj hl h28 r1 hr1).mono le_rfl ?_
      rintro σ' r' ⟨t', h1, h2, h3, h4⟩
      exact ⟨t', ⟨h1, h2, hj⟩, h2, h3, h4⟩
  · rintro j t ⟨hI, h28, hj⟩ -
    refine ⟨nsd_li_congr E hI le_rfl (by omega) _ (fun y hy h24 => ?_) le_rfl hI.a_hi
      (fun y _ => rfl) subset_rfl (fun z h1 h2 => by omega), by simp, by omega⟩
    simp [Function.update_apply, show y ≠ 28 by omega]
  · rintro j hj t ⟨hI, h28, -⟩
    refine ⟨?_, ?_⟩
    · simp [slRok]
    · simp [slEv, hI.reg.r12]
  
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G22: the second loop (the offset table)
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

variable (k mem live rt wt dsc)

/-- The invariant of the second loop (`jr` entries of the offset table written). -/
structure NsdLJ (a jr : ℕ) (t : SlSt) : Prop where
  reg : NsdReg k rt wt dsc t
  r21 : t.ρ 21 = nsdScr k
  r24 : t.ρ 24 = a
  r27 : t.ρ 27 = nsdPt k
  below : ∀ y < k.fr₁, t.μ y = mem y
  sub : live ⊆ t.r
  rp : ∀ z < h2QReqs x hp, t.μ (nsdScr k+z) =
      (nsdFirst (nsdNat mem wt) (nsdNat mem rt) z : ℤ) ∧ ((nsdScr k+z : ℕ) : ℤ) ∈ t.r
  runs : ∀ z : Fin (h2QReqs x hp), nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val = z.val →
    ∃ ap lo hi : ℕ, nsdA0 k ≤ ap ∧ hi ≤ a ∧ ap+2*(k.rl z).length = lo ∧ lo ≤ hi ∧
      H2Q3NRowAt k t.μ t.r z ap lo hi ∧ t.μ (nsdPt k+z) = ap ∧ ((nsdPt k+z : ℕ) : ℤ) ∈ t.r
  wr : ∀ z : Fin (h2QReqs x hp), z.val < jr →
    t.μ (k.fr₁+2*z.val) = t.μ (nsdPt k+nsdFirst (nsdNat mem wt) (nsdNat mem rt) z.val) ∧
    t.μ (k.fr₁+2*z.val+1) = ((k.rl z).length : ℤ) ∧
    ((k.fr₁+2*z.val : ℕ) : ℤ) ∈ t.r ∧ ((k.fr₁+2*z.val+1 : ℕ) : ℤ) ∈ t.r

variable {k mem live rt wt dsc}

theorem nsd_lj_init (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {t : SlSt}
    (h : NsdLI k mem live rt wt dsc (h2QReqs x hp) t) : NsdLJ k mem live rt wt dsc (t.ρ 24) 0 t :=
  ⟨h.reg, h.r21, rfl, h.r27, h.below, h.sub, h.rp, fun z hz => by
    obtain ⟨ap, lo, hi, e1, e2, e3, e4, e5, e6, e7⟩ := h.runs z z.isLt hz
    exact ⟨ap, lo, hi, e1, e2, e3, e4, e5, e6, e7⟩, fun z hz => absurd hz (by omega)⟩


theorem nsd_round2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {a j : ℕ}
    {t : SlSt} (hJ : NsdLJ k mem live rt wt dsc a j t) (hj : j < h2QReqs x hp)
    (h28 : t.ρ 28 = j) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (smStmt nsdPost2) t.σ r1 100 fun σ' r' =>
      ∃ t', NsdLJ k mem live rt wt dsc a (j+1) t' ∧ t'.ρ 28 = j ∧ σ' = t'.σ ∧ t'.r ⊆ r' := by
  classical
  have hsT := nsd_space_top E
  have hsc : nsdScr k = nsdTop k+3*h2QReqs x hp := rfl
  have ePt : nsdPt k = nsdScr k+h2QReqs x hp := rfl
  have eA0 : nsdA0 k = nsdScr k+3*h2QReqs x hp := rfl
  have eTop : nsdTop k = nsdG k+(10+k.o.T*k.o.F) := rfl
  have eG : nsdG k = k.fr₁+2*h2QReqs x hp := rfl
  have hR := hJ.reg
  have hr35 : k.r₁+6 ≤ k.fr₁ := E.hrec.2.2.2.2.1
  obtain ⟨hdn, hdr⟩ := nsd_len_dense E.hrec
  set f := nsdFirst (nsdNat mem wt) (nsdNat mem rt) j with hf
  have hfj : f ≤ j := nsdFirst_le _ _ _
  have hrp := hJ.rp j hj
  obtain ⟨e1, e2, e3, e4⟩ := nsd_lp_run t (nsdScr k) j f hJ.r21 h28 hrp.1
  have hok1 : smOk h2q3nkuE0 lim P d B nsdLP t :=
    nsd_lp_ok t (nsdScr k) j f hJ.r21 h28 (by omega) ⟨hrp.1, hrp.2, by omega⟩
  obtain ⟨ap, lo, hi, g1, g2, g3, g4, g5, g6, g7⟩ := hJ.runs ⟨f, by omega⟩ (nsdFirst_idem _ _ _)
  have hlen : t.μ (k.rOff+j*2+1) = ((k.rl ⟨j, hj⟩).length : ℤ) := by
    rw [hJ.below _ (by omega), show k.rOff+j*2+1 = k.rOff+2*j+1 by ring, nsd_len_cell E.hrec j hj]
    simp [nsdLen, hj]
  have hlenm : ((k.rOff+j*2+1 : ℕ) : ℤ) ∈ t.r := hJ.sub (by
    have := hdn j hj; rwa [show k.rOff+j*2+1 = k.rOff+2*j+1 by ring])
  set s1 := smRun h2q3nkuE0 nsdLP t with hs1
  have s127 : s1.ρ 27 = nsdPt k := by rw [e2 27 (by norm_num)]; exact hJ.r27
  have s16 : s1.ρ 6 = k.rOff := by rw [e2 6 (by norm_num)]; exact hR.r6
  have s118 : s1.ρ 18 = k.fr₁ := by rw [e2 18 (by norm_num)]; exact hR.r18
  have s128 : s1.ρ 28 = j := by rw [e2 28 (by norm_num)]; exact h28
  have hok2 := nsd_post_ok (P := P) (d := d) (lim := lim) (B := B) s1 (nsdPt k) f k.rOff k.fr₁ j ap
    (k.rl ⟨j, hj⟩).length s127 e1 s16 s118 s128 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) ⟨by rw [e3]; exact g6, by rw [e4]; exact g7, by omega⟩
    ⟨by rw [e3]; exact hlen, by rw [e4]; exact hlenm, by omega⟩
  obtain ⟨q1, q2, q3⟩ := nsd_post_run s1 (nsdPt k) f k.rOff k.fr₁ j ap (k.rl ⟨j, hj⟩).length s127 e1 s16
    s118 s128 (by rw [e3]; exact g6) (by rw [e3]; exact hlen)
  have hcost : smCost h2q3nkuE0 nsdPost2 t ≤ 100 := by
    simp [smCost, Sm.cost, nsdPost2, nsdLP, nsdPost, Expr.cost]
  refine IEnds.mono (smIEnds h2q3nkuE0 hB nsdPost2 t r1 hr1
    ((h2q3nku_smOk_append h2q3nkuE0 nsdLP nsdPost t).2 ⟨hok1, hok2⟩)) hcost ?_
  rintro σ' r3 ⟨rfl, hr3⟩
  have hrun : smRun h2q3nkuE0 nsdPost2 t = smRun h2q3nkuE0 nsdPost s1 := smRun_append _ _ _ _
  rw [hrun] at hr3 ⊢
  set t' := smRun h2q3nkuE0 nsdPost s1 with ht'
  have hρ : ∀ y, y ≠ 29 → y ≠ 30 → y ≠ 34 → t'.ρ y = t.ρ y := fun y h1 h2 h3 =>
    (q1 y h2 h3).trans (e2 y h1)
  have hμ : ∀ y, y ≠ k.fr₁+j*2 → y ≠ k.fr₁+j*2+1 → t'.μ y = t.μ y := fun y h1 h2 => by
    rw [q2]; simp only [Function.update_apply]; rw [if_neg h2, if_neg h1, e3]
  have hμ1 : t'.μ (k.fr₁+j*2) = ap := by
    rw [q2]; simp [Function.update_apply]
  have hμ2 : t'.μ (k.fr₁+j*2+1) = ((k.rl ⟨j, hj⟩).length : ℤ) := by
    rw [q2]; simp
  have hrr : ∀ y, y ∈ t.r → y ∈ t'.r := fun y hy => by
    rw [q3]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (by rw [e4]; exact hy))
  refine ⟨t', ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, rfl, hr3⟩
  · exact (hρ 1 (by norm_num) (by norm_num) (by norm_num)).trans hR.r1
  · exact (hρ 2 (by norm_num) (by norm_num) (by norm_num)).trans hR.r2
  · exact (hρ 3 (by norm_num) (by norm_num) (by norm_num)).trans hR.r3
  · exact (hρ 4 (by norm_num) (by norm_num) (by norm_num)).trans hR.r4
  · exact (hρ 5 (by norm_num) (by norm_num) (by norm_num)).trans hR.r5
  · exact (hρ 6 (by norm_num) (by norm_num) (by norm_num)).trans hR.r6
  · exact (hρ 7 (by norm_num) (by norm_num) (by norm_num)).trans hR.r7
  · exact (hρ 11 (by norm_num) (by norm_num) (by norm_num)).trans hR.r11
  · exact (hρ 12 (by norm_num) (by norm_num) (by norm_num)).trans hR.r12
  · exact (hρ 15 (by norm_num) (by norm_num) (by norm_num)).trans hR.r15
  · exact (hρ 16 (by norm_num) (by norm_num) (by norm_num)).trans hR.r16
  · exact (hρ 17 (by norm_num) (by norm_num) (by norm_num)).trans hR.r17
  · exact (hρ 18 (by norm_num) (by norm_num) (by norm_num)).trans hR.r18
  · exact (hρ 19 (by norm_num) (by norm_num) (by norm_num)).trans hR.r19
  · exact (hρ 21 (by norm_num) (by norm_num) (by norm_num)).trans hJ.r21
  · exact (hρ 24 (by norm_num) (by norm_num) (by norm_num)).trans hJ.r24
  · exact (hρ 27 (by norm_num) (by norm_num) (by norm_num)).trans hJ.r27
  · intro y hy
    rw [hμ y (by omega) (by omega)]; exact hJ.below y hy
  · exact hJ.sub.trans fun y hy => hrr y hy
  · intro z hz
    obtain ⟨c1, c2⟩ := hJ.rp z hz
    exact ⟨by rw [hμ _ (by omega) (by omega)]; exact c1, hrr _ c2⟩
  · intro z hz
    obtain ⟨ap2, lo2, hi2, c1, c2, c3, c4, c5, c6, c7⟩ := hJ.runs z hz
    refine ⟨ap2, lo2, hi2, c1, c2, c3, c4, ?_, ?_, hrr _ c7⟩
    · refine nsd_rowAt_frame E.hrec.2.2.2.2.2.2.2.2.2.2.2.2.2 c5 (fun y hy => hJ.below y (by omega))
        c3 c4 (fun y hy => ?_) (fun y hy => hrr y hy)
      rcases hy with hy | hy
      · exact hμ y (by omega) (by omega)
      · exact hμ y (by omega) (by omega)
    · rw [hμ _ (by omega) (by omega)]; exact c6
  · intro z hz
    by_cases hzj : z.val = j
    · have hz' : z = ⟨j, hj⟩ := Fin.ext hzj
      subst hz'
      refine ⟨?_, ?_, ?_, ?_⟩
      · show t'.μ (k.fr₁+2*j) = _
        rw [show k.fr₁+2*j = k.fr₁+j*2 by ring, hμ1, hμ _ (by omega) (by omega)]; exact g6.symm
      · show t'.μ (k.fr₁+2*j+1) = _
        rw [show k.fr₁+2*j+1 = k.fr₁+j*2+1 by ring, hμ2]
      · show ((k.fr₁+2*j : ℕ) : ℤ) ∈ t'.r
        rw [q3, show k.fr₁+2*j = k.fr₁+j*2 by ring]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · show ((k.fr₁+2*j+1 : ℕ) : ℤ) ∈ t'.r
        rw [q3, show k.fr₁+2*j+1 = k.fr₁+j*2+1 by ring]
        exact Set.mem_insert _ _
    · obtain ⟨w1, w2, w3, w4⟩ := hJ.wr z (by omega)
      refine ⟨?_, ?_, hrr _ w3, hrr _ w4⟩
      · rw [hμ _ (by omega) (by omega), hμ _ (by omega) (by omega)]; exact w1
      · rw [hμ _ (by omega) (by omega)]; exact w2
  · rw [hρ 28 (by norm_num) (by norm_num) (by norm_num)]; exact h28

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G23: the second loop and the record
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

theorem nsd_lj_rho {a jr : ℕ} {t s : SlSt} (h : NsdLJ k mem live rt wt dsc a jr t)
    (hρ : ∀ y, y ≤ 27 → s.ρ y = t.ρ y) (hμ : s.μ = t.μ) (hr : s.r = t.r) :
    NsdLJ k mem live rt wt dsc a jr s := by
  obtain ⟨sρ, sμ, sr⟩ := s
  simp only at hρ hμ hr
  subst hμ hr
  exact ⟨⟨(hρ 1 (by omega)).trans h.reg.r1, (hρ 2 (by omega)).trans h.reg.r2,
    (hρ 3 (by omega)).trans h.reg.r3, (hρ 4 (by omega)).trans h.reg.r4,
    (hρ 5 (by omega)).trans h.reg.r5, (hρ 6 (by omega)).trans h.reg.r6,
    (hρ 7 (by omega)).trans h.reg.r7, (hρ 11 (by omega)).trans h.reg.r11,
    (hρ 12 (by omega)).trans h.reg.r12, (hρ 15 (by omega)).trans h.reg.r15,
    (hρ 16 (by omega)).trans h.reg.r16, (hρ 17 (by omega)).trans h.reg.r17,
    (hρ 18 (by omega)).trans h.reg.r18, (hρ 19 (by omega)).trans h.reg.r19⟩,
    (hρ 21 (by omega)).trans h.r21, (hρ 24 (by omega)).trans h.r24,
    (hρ 27 (by omega)).trans h.r27, h.below, h.sub, h.rp, h.runs, h.wr⟩

theorem nsd_loop2 (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {a : ℕ}
    (t : SlSt) (hJ : NsdLJ k mem live rt wt dsc a 0 t) (r0 : Set ℤ) (hr0 : t.r ⊆ r0) :
    IEnds lim P d (Stmt.for 28 (v 12) (smStmt nsdPost2)) t.σ r0
      ((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+100+7))+(v 12).cost+5)
      fun σ' r' => ∃ t', NsdLJ k mem live rt wt dsc a (h2QReqs x hp) t' ∧ σ' = t'.σ ∧ t'.r ⊆ r' := by
  have hw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word := by
    have := E.std.space_le; have := nsd_space_top E; unfold nsdTop nsdG at *; omega
  refine IEnds.mono (h2q3nkr_for hB 28 (v 12) (h2QReqs x hp) (smStmt nsdPost2) t r0 hr0
    (fun j t => NsdLJ k mem live rt wt dsc a j t ∧ t.ρ 28 = j ∧ j ≤ h2QReqs x hp)
    (fun j t => NsdLJ k mem live rt wt dsc a (j+1) t ∧ t.ρ 28 = j ∧ j < h2QReqs x hp)
    (fun j => 100) ?_ (fun j t h => h.2.1) ?_ ?_ ?_ hw) le_rfl
    (fun σ r ⟨t', h1, h2, h3⟩ => ⟨t', h1.1, h2, h3⟩)
  · exact ⟨nsd_lj_rho hJ (fun y hy => by simp [Function.update_apply, show y ≠ 28 by omega]) rfl rfl,
      by simp, by omega⟩
  · rintro j hj t ⟨hI, h28, -⟩ r1 hr1
    refine (nsd_round2 hB hBsp E hI hj h28 r1 hr1).mono le_rfl ?_
    rintro σ' r' ⟨t', h1, h2, h3, h4⟩
    exact ⟨t', ⟨h1, h2, hj⟩, h2, h3, h4⟩
  · rintro j t ⟨hI, h28, hj⟩ -
    exact ⟨nsd_lj_rho hI (fun y hy => by simp [Function.update_apply, show y ≠ 28 by omega]) rfl rfl,
      by simp, by omega⟩
  · rintro j hj t ⟨hI, h28, -⟩
    refine ⟨?_, ?_⟩
    · simp [slRok]
    · simp [slEv, hI.reg.r12]

theorem nsd_fin_pos (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols) {a : ℕ}
    (hAlo : nsdA0 k ≤ a) (hAhi : a ≤ nsdA0 k+nsdS k mem rt wt (h2QReqs x hp))
    (t : SlSt) (hJ : NsdLJ k mem live rt wt dsc a (h2QReqs x hp) t) (r1 : Set ℤ) (hr1 : t.r ⊆ r1) :
    IEnds lim P d (smStmt nsdRecS) t.σ r1 200 (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  classical
  have hR := hJ.reg
  have eA0 : nsdA0 k = nsdScr k+3*h2QReqs x hp := rfl
  have hsc : nsdScr k = nsdTop k+3*h2QReqs x hp := rfl
  have eTop : nsdTop k = nsdG k+(10+k.o.T*k.o.F) := rfl
  have eG : nsdG k = k.fr₁+2*h2QReqs x hp := rfl
  have H : ∀ z : Fin (h2QReqs x hp), ∃ ap lo hi : ℕ, nsdA0 k ≤ ap ∧ hi ≤ a ∧
      ap+2*(k.rl (nsdRq rt wt mem z)).length = lo ∧ lo ≤ hi ∧
      H2Q3NRowAt k t.μ t.r (nsdRq rt wt mem z) ap lo hi ∧
      t.μ (nsdPt k+(nsdRq rt wt mem z).val) = ap ∧ ((nsdPt k+(nsdRq rt wt mem z).val : ℕ) : ℤ) ∈ t.r :=
    fun z => hJ.runs (nsdRq rt wt mem z) (by
      show nsdFirst _ _ (nsdFirst _ _ z.val) = nsdFirst _ _ z.val; exact nsdFirst_idem _ _ _)
  choose ap lo' hi' h1 h2 h3 h4 h5 h6 h7 using H
  have hrl : ∀ z, k.rl (nsdRq rt wt mem z) = k.rl z := fun z =>
    nsd_rl_eq_of_rec k E.hrec (nsd_rq_qr hr z).1 (nsd_rq_qr hr z).2
  have hsel : H2Q3NSelAt k.o k.gd k.rl t.μ t.r k.grp k.fr₁ a := by
    refine nsd_selAt k E.hrec k.fr₁ a t.μ t.r hcols (nsdRq rt wt mem) ap (fun z => (nsd_rq_qr hr z).1)
      (fun z => (nsd_rq_qr hr z).2) (fun z => ⟨lo' z, hi' z, h2 z, h5 z⟩) (fun z => ?_) ?_
      (fun z => by have := h2 z; have := h3 z; have := h4 z; rw [← hrl z]; omega)
    · obtain ⟨w1, w2, -, -⟩ := hJ.wr z z.isLt
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      have hi2 : i = 0 ∨ i = 1 := by omega
      rcases hi2 with rfl | rfl
      · simpa [nsdRq, h6 z] using w1.trans (h6 z)
      · simpa using w2
    · have hSle := nsd_S_le E.hrec hr (h2QReqs x hp)
      have hlt : a ≤ lim.space := by
        have := E.sp; unfold h2Q3NSelCells at this; omega
      refine ⟨by omega, by omega, fun i hi0 hi1 => ?_⟩
      lift i to ℕ using hi0
      have hi' : i < 2*h2QReqs x hp := by exact_mod_cast hi1
      have hz : i/2 < h2QReqs x hp := by omega
      obtain ⟨-, -, w3, w4⟩ := hJ.wr ⟨i/2, hz⟩ hz
      by_cases hpar : i % 2 = 0
      · have e : ((k.fr₁ : ℕ) : ℤ) + (i : ℤ) = ((k.fr₁+2*(i/2) : ℕ) : ℤ) := by push_cast; omega
        rw [e]; exact w3
      · have e : ((k.fr₁ : ℕ) : ℤ) + (i : ℤ) = ((k.fr₁+2*(i/2)+1 : ℕ) : ℤ) := by push_cast; omega
        rw [e]; exact w4
  exact nsd_fin hB hBsp E t r1 hr1 a hJ.r24 hR.r3 hR.r4 hR.r5 hR.r6 hR.r7 hR.r18 hJ.below hJ.sub
    (by omega) (by
      have hSle := nsd_S_le E.hrec hr (h2QReqs x hp)
      unfold h2Q3NSelCells; omega) hsel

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G24: the tail of the `0 < cols` branch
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

theorem nsd_tail (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) {A : H2Q3NSAddr} {c : ℕ}
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c A P)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols)
    (t : SlSt) (hLS : NsdLS k mem live rt wt dsc t) (r0 : Set ℤ) (hr0 : t.r ⊆ r0) :
    IEnds lim P d (Stmt.for 28 (v 12) (nsdLoopBody A) ;;
      (Stmt.for 28 (v 12) (smStmt nsdPost2) ;; smStmt nsdRecS)) t.σ r0
      (((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+nsdRB k mem rt wt c j+7))+(v 12).cost+5)+
        (((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+100+7))+(v 12).cost+5)+200))
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine h2q3nku_seq (nsd_loop1 hB hBsp hrow E hr hcols t hLS r0 hr0) ?_
  rintro σ' r' ⟨t1, hLI, rfl, hr1⟩
  refine h2q3nku_seq (nsd_loop2 hB hBsp E t1 (nsd_lj_init E hLI) r' hr1) ?_
  rintro σ'' r'' ⟨t2, hLJ, rfl, hr2⟩
  have hS := nsd_S_le E.hrec hr (h2QReqs x hp)
  exact nsd_fin_pos hB hBsp E hr hcols hLI.a_lo hLI.a_hi t2 hLJ r'' hr2

theorem nsd_tail_cost (c : ℕ) :
    ((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+nsdRB k mem rt wt c j+7))+(v 12).cost+5)+
        (((∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+100+7))+(v 12).cost+5)+200) =
      316*h2QReqs x hp+c*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp),
        h2Q3NRowWork k mem z+212 := by
  have h1 := nsd_sum_rb (k := k) (mem := mem) (rt := rt) (wt := wt) c (h2QReqs x hp) le_rfl
  have h2 : ∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+nsdRB k mem rt wt c j+7) =
      ∑ j ∈ Finset.range (h2QReqs x hp), nsdRB k mem rt wt c j+8*h2QReqs x hp := by
    simp only [Expr.cost]
    rw [Finset.sum_congr rfl (fun j _ => show 1+nsdRB k mem rt wt c j+7 = nsdRB k mem rt wt c j+8 by omega),
      Finset.sum_add_distrib]
    simp [mul_comm]
  have h3 : ∑ j ∈ Finset.range (h2QReqs x hp), ((v 12).cost+100+7) = 108*h2QReqs x hp := by
    simp [Expr.cost, mul_comm]
  rw [h2, h3, h1]
  simp only [Expr.cost]
  ring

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G25: the `0 < cols` branch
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

/-- The time bound of the `0 < cols` branch. -/
def nsdBpos (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (rt wt c0 c1 c5 : ℕ) : ℕ :=
  410+c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)+c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+
    439*h2QReqs x hp+21*k.ng+
    c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z

theorem nsd_pos (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB10 : 10 ≤ B)
    {A : H2Q3NSAddr} {c0 c1 c5 : ℕ}
    (hsort : H2Q3NSortSpec c0 A.sort P) (hSg : H2Q3NSglobSpec C Q Nb M ε ps c1 A P)
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (htri : P[A.driver+2]? = some nsdTri) (hks : P[A.driver+3]? = some nsdKs)
    (hrp : P[A.driver+4]? = some nsdRp)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hcols : 0 < k.o.D.cols)
    (t0 : SlSt) (h1 : t0.ρ 1 = k.r₁) (h2 : t0.ρ 2 = k.fr₁) (tμ : t0.μ = mem) (tr : t0.r = live) :
    IEnds lim P d (smStmt nsdPA ;; .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) t0.σ live
      (nsdBpos k mem rt wt c0 c1 c5)
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine IEnds.mono (nsd_s1 hB hBsp hB10 E hr t0 h1 h2 tμ tr (T5 := 310+c1*(k.o.T*(h2QSites x hp+k.o.F+1)+1)+
      c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+439*h2QReqs x hp+21*k.ng+
      c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z)
    (REST := .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) ?_) (by unfold nsdBpos; omega) (fun _ _ h => h)
  intro t hreg tμ' tr' hρ r' hr'
  have h11 : t.σ.loc 11 = ((k.o.D.cols : ℕ) : ℤ) := by
    show ((t.ρ 11 : ℕ) : ℤ) = _
    rw [hreg.r11]
  have h0 : ((k.o.D.cols : ℕ) : ℤ) ≠ ((0 : ℕ) : ℤ) := by
    have : k.o.D.cols ≠ 0 := by omega
    exact_mod_cast this
  refine IEnds.iteL (t := ((k.o.D.cols : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
    (ICR.eq (IPR.var h11) (IPR.const (n := 0) (by have := E.std.const_le; omega)))
    (fun ht => absurd ht h0) (fun _ => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  simp only [nsdPB, nsdSeq]
  have hcost := nsd_tail_cost (k := k) (mem := mem) (rt := rt) (wt := wt) c5
  refine IEnds.mono (nsd_st_a hB hBsp hSg E t hreg (fun y hy => by rw [tμ']) (by rw [tr']) r' hr'
    (T5 := 22+43*h2QReqs x hp+c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1))+(35+21*k.ng+80*h2QReqs x hp+(316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212))) fun t1 hb1 r1 hr1 => ?_)
    (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  refine IEnds.mono (nsd_st_b hB hBsp htri hsort E hr t1 hb1 r1 hr1
    (T5 := 35+21*k.ng+80*h2QReqs x hp+(316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212)) fun t2 hb2 hseg hden r2 hr2 => ?_)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  refine IEnds.mono (nsd_st_c hB hBsp hks hrp E t2 hb2 hseg hden r2 hr2
    (T5 := 316*h2QReqs x hp+c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z+212) fun t3 hLS r3 hr3 => ?_) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  exact IEnds.mono (nsd_tail hB hBsp hrow E hr hcols t3 hLS r3 hr3) (by rw [hcost]) (fun _ _ h => h)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G26: the `cols = 0` branch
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

theorem nsd_neg (hB : (B : ℤ) ≤ lim.word) (hBsp : lim.space ≤ B) (hB10 : 10 ≤ B)
    {A : H2Q3NSAddr}
    (hinit : P[A.driver+1]? = some h2q3m3Init) (hao : P[A.driver+5]? = some nsdAo)
    (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live) {rd ra ctx lo : ℕ}
    (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo) (hc0 : k.o.D.cols = 0)
    (t0 : SlSt) (h1 : t0.ρ 1 = k.r₁) (h2 : t0.ρ 2 = k.fr₁) (tμ : t0.μ = mem) (tr : t0.r = live) :
    IEnds lim P d (smStmt nsdPA ;; .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) t0.σ live
      (360+26*k.ng+33*h2QReqs x hp)
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
  refine IEnds.mono (nsd_s1 hB hBsp hB10 E hr t0 h1 h2 tμ tr (T5 := 260+26*k.ng+33*h2QReqs x hp)
    (REST := .ite (.eq (v 11) (Light.k 0)) (nsdZB A) (nsdPB A)) ?_) (by omega) (fun _ _ h => h)
  intro t hreg tμ' tr' hρ r' hr'
  have h11 : t.σ.loc 11 = ((k.o.D.cols : ℕ) : ℤ) := by
    show ((t.ρ 11 : ℕ) : ℤ) = _
    rw [hreg.r11]
  refine IEnds.iteL (t := ((k.o.D.cols : ℕ) : ℤ) = ((0 : ℕ) : ℤ))
    (ICR.eq (IPR.var h11) (IPR.const (n := 0) (by have := E.std.const_le; omega)))
    (fun _ => ?_) (fun ht => absurd (by rw [hc0]) ht) (by simp [Cond.cost, Expr.cost]; omega)
  have hz := nsd_zb hB hBsp hinit hao E hr t hreg tμ' tr' hc0 r' hr'
  refine IEnds.mono hz (by simp [Expr.cost]; omega) (fun _ _ h => h)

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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G27: the cost bounds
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

theorem nsd_rows_pos (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    1 ≤ k.rows s := by
  classical
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hsur, -⟩ := h
  obtain ⟨z, hz⟩ := hsur s
  unfold H2Q3NKObj.rows
  refine Finset.card_pos.2 ⟨k.o.D.query z, Finset.mem_image.2 ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, rfl⟩⟩

theorem nsd_ng_le_rows (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (f : Fin k.ng → ℕ)
    (hf : ∀ s, 1 ≤ f s) : k.ng ≤ ∑ s, k.rows s*f s := by
  calc k.ng = ∑ s : Fin k.ng, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun s _ => by
      have := nsd_rows_pos h s; have := hf s; nlinarith

/-- The work facts used by both branches. -/
theorem nsd_work_facts (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    h2QReqs x hp+1 ≤ (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) ∧
    (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1) ≤
      2*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)) := by
  set a := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1) with ha
  have h1 : 1 ≤ a := Nat.mul_pos (by omega) (by omega)
  have h2 : 1 ≤ a ∧ a ≥ h2QReqs x hp+1 := ⟨h1, by
    rw [ha]; exact Nat.le_mul_of_pos_right _ (by omega)⟩
  have h3 : 2 ≤ (k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) := by
    have : 1 ≤ (k.o.F+1)*(h2QSites x hp+1) := Nat.mul_pos (by omega) (by omega)
    nlinarith
  have e : a*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2) = a*((k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)) := by
    ring
  rw [e]
  refine ⟨?_, ?_⟩
  · nlinarith [h2.2]
  · nlinarith

theorem nsd_bpos_le (c0 c1 c5 : ℕ) (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    {rd ra ctx lo : ℕ} (hr : NsdRd k mem live lim.space rd ra ctx dsc rt wt lo)
    (hcols : 0 < k.o.D.cols) :
    nsdBpos k mem rt wt c0 c1 c5 ≤ (2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1) := by
  obtain ⟨hw1, hw2⟩ := nsd_work_facts E.hrec
  have hrw := nsd_rows_work k E.hrec (nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp))
    (nsd_reps_uniq hr _) mem
  have hng := nsd_ng_le_rows E.hrec (fun s => h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)
    (fun s => by omega)
  unfold nsdBpos h2Q3NSelWork
  rw [if_pos hcols]
  set W0 := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)
  set S := ∑ s, k.rows s*(h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)
  set Tt := k.o.T*(h2QSites x hp+k.o.F+1)
  set W := W0+S+Tt+1 with hW
  have a1 : c1*(Tt+1) ≤ c1*W := Nat.mul_le_mul_left _ (by omega)
  have a2 : c0*((h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(3+1)) ≤ c0*(2*W) :=
    Nat.mul_le_mul_left _ (by omega)
  have a3 : c5*∑ z ∈ nsdReps (x := x) (hp := hp) rt wt mem (h2QReqs x hp), h2Q3NRowWork k mem z ≤ c5*W :=
    Nat.mul_le_mul_left _ (by omega)
  have e : (2*c0+c1+c5+1000)*(W+1) = 2*(c0*W)+c1*W+c5*W+1000*W+(2*c0+c1+c5+1000) := by ring
  have e2 : c0*(2*W) = 2*(c0*W) := by ring
  rw [e]
  omega

theorem nsd_bneg_le (c0 c1 c5 : ℕ) (E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live)
    (hcols : ¬ 0 < k.o.D.cols) :
    360+26*k.ng+33*h2QReqs x hp ≤ (2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1) := by
  obtain ⟨hw1, hw2⟩ := nsd_work_facts E.hrec
  unfold h2Q3NSelWork
  rw [if_neg hcols]
  set W0 := (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)
  have e : (2*c0+c1+c5+1000)*(W0+k.ng+k.o.T*(h2QSites x hp+k.o.F+1)+1+1) ≥
      1000*(W0+k.ng+k.o.T*(h2QSites x hp+k.o.F+1)+1+1) :=
    Nat.mul_le_mul_right _ (by omega)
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
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G28: the driver spec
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

theorem nsd_spec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c0 c1 c5 : ℕ) (A : H2Q3NSAddr) (P : Program)
    (hP : P[A.driver]? = some (nsdBody A)) (hinit : P[A.driver+1]? = some h2q3m3Init)
    (htri : P[A.driver+2]? = some nsdTri) (hks : P[A.driver+3]? = some nsdKs)
    (hrp : P[A.driver+4]? = some nsdRp) (hao : P[A.driver+5]? = some nsdAo)
    (hsort : H2Q3NSortSpec c0 A.sort P) (hSg : H2Q3NSglobSpec C Q Nb M ε ps c1 A P)
    (hrow : H2Q3NRowSpec C Q Nb M ε ps c5 A P) :
    H2Q3NSDriverSpec C Q Nb M ε ps (2*c0+c1+c5+1000) A P := by
  intro lim d x _ hp hn source plan b hb mem live k hRec hS hd hroom hw1 hw2 hw4
  refine ⟨nsdBody A, hP, ?_⟩
  obtain ⟨hF0, hT0, -⟩ := nsr_obj_facts k.o hRec.1
  have E : NsdEnv C Q Nb M ε ps lim d hn source plan b hb k mem live :=
    ⟨hRec, hS, hd, hroom, hw1, hw2, hw4⟩
  obtain ⟨hB, hBsp, hB10⟩ := nsd_words E
  have hfr : k.fr₁ ≤ lim.space := by
    have := E.sp; omega
  obtain ⟨rd, ra, ctx, dsc, rt, wt, lo, hr⟩ := nsd_rd k hRec hfr
  set t0 : SlSt := m3init [b, k.r₁, k.fr₁] mem live with ht0
  have h1 : t0.ρ 1 = k.r₁ := by simp [ht0, m3init]
  have h2 : t0.ρ 2 = k.fr₁ := by simp [ht0, m3init]
  have hσ : t0.σ = ⟨frame [(b : ℤ), (k.r₁ : ℤ), (k.fr₁ : ℤ)], mem⟩ := by
    rw [ht0, m3init_σ]; simp
  have hI : IEnds lim P d (nsdBody A) ⟨frame [(b : ℤ), (k.r₁ : ℤ), (k.fr₁ : ℤ)], mem⟩ live
      ((2*c0+c1+c5+1000)*(h2Q3NSelWork k mem+1))
      (NsdPost C Q Nb M ε ps lim hn source plan b hb k mem) := by
    rw [← hσ]
    unfold nsdBody
    by_cases hc : 0 < k.o.D.cols
    · exact IEnds.mono (nsd_pos hB hBsp hB10 hsort hSg hrow htri hks hrp E hr hc t0 h1 h2 rfl rfl)
        (nsd_bpos_le c0 c1 c5 E hr hc) (fun _ _ h => h)
    · exact IEnds.mono (nsd_neg hB hBsp hB10 hinit hao E hr (by omega) t0 h1 h2 rfl rfl)
        (nsd_bneg_le c0 c1 c5 E hc) (fun _ _ h => h)
  obtain ⟨σ', c, r', hex, hc, hq⟩ := hI
  obtain ⟨rc, l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩ := hq
  exact ⟨σ', c, r', rc, hc, hex, by simpa using l0, hf1, hf2, hm0, hlive, hbase, hkeys⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 select K6 `driver` (prefix `nsd_`), part G29: the part and `h2q3nsel_s6_driver_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsdPart (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c0 c1 c5 : ℕ) : H2Q3NSPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NSglobSpec C Q Nb M ε ps c1 A P ∧
      H2Q3NRowSpec C Q Nb M ε ps c5 A P)
    (H2Q3NSDriverSpec C Q Nb M ε ps (2*c0+c1+c5+1000)) where
  lib A := nsdLib A
  len := 6
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hneed
    have hA : A.driver = base := by simpa using hown 0
    subst hA
    obtain ⟨n1, n2, n3⟩ := hneed
    have g : ∀ i (hi : i < 6), P[A.driver+i]? = (nsdLib A)[i]? := fun i hi => hinst i hi
    exact nsd_spec C Q Nb M ε ps c0 c1 c5 A P (by simpa [nsdLib] using g 0 (by norm_num))
      (by simpa [nsdLib] using g 1 (by norm_num)) (by simpa [nsdLib] using g 2 (by norm_num))
      (by simpa [nsdLib] using g 3 (by norm_num)) (by simpa [nsdLib] using g 4 (by norm_num))
      (by simpa [nsdLib] using g 5 (by norm_num)) n1 n2 n3

/-- (S6, M) -/
theorem h2q3nsel_s6_driver_done : stub_pi% @h2q3nsel_s6_driver.stmt :=
  fun C Q Nb M ε ps c0 c1 c5 => ⟨2*c0+c1+c5+1000, ⟨nsdPart C Q Nb M ε ps c0 c1 c5⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, inline blocks `copys`, `tagblk`, `blocks`: the copy hypotheses

The hypotheses of `h2Q3MR_copyD`, split into the part that is the same for every record of a block
(`MRQCpG`: slot-table descriptors `ktp`, output dims `dp`, output array `ya`), the part of one
record (`MRQCpR`: descriptor, key list, slot validity), and the apartness of all read regions from
the value range `[v, vend)` (`MRQCpAp`). Copying writes only into `[v, vend)`, so these hold again
in every memory that is `MRQFrozen` (equal outside `[v, vend)`): `mrq_cpG_tr`, `mrq_cpR_tr`,
`mrq_copyval_tr`.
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

/-- `μ` agrees with `mem` outside the value range `[v, vend)`. -/
def MRQFrozen (μ mem : ℕ → ℤ) (v vend : ℕ) : Prop := ∀ y, (y < v ∨ vend ≤ y) → μ y = mem y

/-- The span `[x, x+len)` is disjoint from the value range `[v, vend)`. -/
def MRQAp (v vend x len : ℕ) : Prop := x+len ≤ v ∨ vend ≤ x

/-- The slot-table cell of key slot `t`, unit `f`. -/
def mrqSlot {F : ℕ} (mem : ℕ → ℤ) (kt pw : Fin F → ℕ) (desc kp t : ℕ) (f : Fin F) : ℕ :=
  kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat

/-- Record-independent hypotheses of `copy'`. -/
def MRQCpG (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (ktp dp ya : ℕ) : Prop :=
  (∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)]) ∧
  Seg mem dp (List.ofFn fun f => (dout f : ℤ)) ∧ ktp+2*F ≤ lim.space ∧ dp+F ≤ lim.space ∧
  oracleLightDenseSpan live ktp (2*F) ∧ oracleLightDenseSpan live dp F ∧
  oracleLightDenseSpan live ya (∏ f, dout f) ∧ ya+∏ f, dout f ≤ lim.space ∧
  (∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)

/-- Per-record hypotheses of `copy'` (descriptor, key list, slot validity). -/
def MRQCpR (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (kt pw dout : Fin F → ℕ)
    (desc kp keys : ℕ) : Prop :=
  oracleLightDenseSpan live desc (2+2*F) ∧ desc+(2+2*F) ≤ lim.space ∧
  (∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val)) ∧
  oracleLightDenseSpan live kp (keys*(2*F)) ∧ kp+keys*(2*F) ≤ lim.space ∧
  ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
    ((mrqSlot mem kt pw desc kp t f : ℕ) : ℤ) ∈ live ∧ mrqSlot mem kt pw desc kp t f < lim.space ∧
    (0 ≤ mem (mrqSlot mem kt pw desc kp t f) →
      (mem (mrqSlot mem kt pw desc kp t f)).toNat < dout f)

/-- Apartness of the global read regions from `[v, vend)`. -/
def MRQCpApG (v vend : ℕ) {F : ℕ} (dout : Fin F → ℕ) (ktp dp ya : ℕ) : Prop :=
  MRQAp v vend ktp (2*F) ∧ MRQAp v vend dp F ∧ MRQAp v vend ya (∏ f, dout f)

/-- Apartness of the read regions of one record from `[v, vend)`. -/
def MRQCpApR (v vend : ℕ) {F : ℕ} (mem : ℕ → ℤ) (kt pw : Fin F → ℕ) (desc kp keys : ℕ) : Prop :=
  MRQAp v vend desc (2+2*F) ∧ MRQAp v vend kp (keys*(2*F)) ∧
  ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
    mrqSlot mem kt pw desc kp t f < v ∨ vend ≤ mrqSlot mem kt pw desc kp t f

theorem MRQAp.fr {v vend x len : ℕ} (h : MRQAp v vend x len) {μ mem : ℕ → ℤ}
    (hf : MRQFrozen μ mem v vend) {i : ℕ} (hi : i < len) : μ (x+i) = mem (x+i) :=
  hf _ (by unfold MRQAp at h; omega)

theorem mrq_oracleSpan_mono {live r : Set ℤ} (h : live ⊆ r) {a l : ℤ}
    (hs : oracleLightDenseSpan live a l) : oracleLightDenseSpan r a l :=
  fun i h0 h1 => h (hs i h0 h1)

theorem mrq_cpG_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {ktp dp ya v vend : ℕ} (H : MRQCpG lim mem live kt pw dout ktp dp ya)
    (A : MRQCpApG v vend dout ktp dp ya) (hf : MRQFrozen μ mem v vend) (hr : live ⊆ r) :
    MRQCpG lim μ r kt pw dout ktp dp ya := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨fun f i hi => ?_, fun i hi => ?_, h3, h4, mrq_oracleSpan_mono hr h5,
    mrq_oracleSpan_mono hr h6, mrq_oracleSpan_mono hr h7, h8, fun i hi => ?_⟩
  · have : i < 2 := by simpa using hi
    rw [← h1 f i hi]
    have := a1.fr hf (i := 2*f.val+i) (by omega)
    rwa [← add_assoc] at this
  · rw [← h2 i hi]
    exact a2.fr hf (by simpa using hi)
  · rw [a3.fr hf hi]; exact h9 i hi

theorem mrq_desc_tr {F v vend desc : ℕ} {mem μ : ℕ → ℤ} (a : MRQAp v vend desc (2+2*F))
    (hf : MRQFrozen μ mem v vend) (f : Fin F) : μ (desc+2+2*f.val) = mem (desc+2+2*f.val) := by
  have := a.fr hf (i := 2+2*f.val) (by omega)
  rwa [← add_assoc] at this

theorem mrq_kp_tr {F v vend kp keys : ℕ} {mem μ : ℕ → ℤ} (a : MRQAp v vend kp (keys*(2*F)))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) (f : Fin F) :
    μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val) := by
  have h1 : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
  have := a.fr hf (i := t*(2*F)+2*f.val) (by nlinarith [f.isLt])
  rwa [← add_assoc] at this

theorem mrq_slot_tr {F v vend desc kp keys : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ}
    (a : MRQAp v vend desc (2+2*F)) (b : MRQAp v vend kp (keys*(2*F)))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) (f : Fin F) :
    mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
  unfold mrqSlot; rw [mrq_desc_tr a hf, mrq_kp_tr b hf ht]

theorem mrq_cpR_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys v vend : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (A : MRQCpApR v vend mem kt pw desc kp keys) (hf : MRQFrozen μ mem v vend) (hr : live ⊆ r) :
    MRQCpR lim μ r kt pw dout desc kp keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨mrq_oracleSpan_mono hr h1, h2, fun f => by rw [mrq_desc_tr a1 hf]; exact h3 f,
    mrq_oracleSpan_mono hr h4, h5, fun t ht f hc => ?_⟩
  rw [mrq_kp_tr a2 hf ht] at hc
  rw [mrq_slot_tr a1 a2 hf ht]
  obtain ⟨c1, c2, c3⟩ := h6 t ht f hc
  refine ⟨hr c1, c2, fun hn => ?_⟩
  have hs : μ (mrqSlot mem kt pw desc kp t f) = mem (mrqSlot mem kt pw desc kp t f) :=
    hf _ (a3 t ht f hc)
  rw [hs] at hn ⊢
  exact c3 hn

theorem mrq_copyval_tr {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys ya v vend : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (A : MRQCpApR v vend mem kt pw desc kp keys) (G : MRQAp v vend ya (∏ f, dout f))
    (hf : MRQFrozen μ mem v vend) {t : ℕ} (ht : t < keys) :
    h2Q3MCopyVal μ desc kp kt pw dout ya t = h2Q3MCopyVal mem desc kp kt pw dout ya t := by
  obtain ⟨-, -, -, -, -, h6⟩ := H
  obtain ⟨a1, a2, a3⟩ := A
  have e1 : ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val) :=
    fun f => mrq_kp_tr a2 hf ht f
  have e2 : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val) := fun f => mrq_desc_tr a1 hf f
  unfold h2Q3MCopyVal
  simp only [e1]
  by_cases hc : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val)
  · have e3 : ∀ f : Fin F, μ (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) = mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat) := fun f => hf _ (a3 t ht f (hc f))
    simp only [e2, e3, if_pos hc]
    by_cases hd : ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
        (mem (kp+t*(2*F)+2*f.val)).toNat)
    · simp only [if_pos hd]
      have hbox : (fun f : Fin F => (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
          (mem (kp+t*(2*F)+2*f.val)).toNat)).toNat) ∈ h2Q3MBox dout := by
        simp only [Fintype.mem_piFinset, Finset.mem_range]
        intro f
        exact (h6 t ht f (hc f)).2.2 (hd f)
      have hlt := m7_rad_lt dout _ hbox
      exact hf _ (by have := G; unfold MRQAp at this; omega)
    · simp only [if_neg hd]
  · simp only [if_neg hc]

theorem mrq_apR_tr {F : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v vend : ℕ}
    (A : MRQCpApR v vend mem kt pw desc kp keys) (hf : MRQFrozen μ mem v vend) :
    MRQCpApR v vend μ kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨a1, a2, fun t ht f hc => ?_⟩
  rw [mrq_kp_tr a2 hf ht] at hc
  rw [mrq_slot_tr a1 a2 hf ht]
  exact a3 t ht f hc

theorem mrq_cpR_agree {lim : Limits} {F : ℕ} {mem μ : ℕ → ℤ} {live r : Set ℤ} {kt pw dout : Fin F → ℕ}
    {desc kp keys : ℕ} (H : MRQCpR lim mem live kt pw dout desc kp keys)
    (hd : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val))
    (hk : ∀ t < keys, ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val))
    (hs : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      μ (mrqSlot mem kt pw desc kp t f) = mem (mrqSlot mem kt pw desc kp t f)) (hr : live ⊆ r) :
    MRQCpR lim μ r kt pw dout desc kp keys := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := H
  refine ⟨mrq_oracleSpan_mono hr h1, h2, fun f => by rw [hd f]; exact h3 f,
    mrq_oracleSpan_mono hr h4, h5, fun t ht f hc => ?_⟩
  rw [hk t ht] at hc
  have e : mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
    unfold mrqSlot; rw [hd f, hk t ht]
  rw [e]
  obtain ⟨c1, c2, c3⟩ := h6 t ht f hc
  refine ⟨hr c1, c2, fun hn => ?_⟩
  rw [hs t ht f hc] at hn ⊢
  exact c3 hn

theorem mrq_apR_agree {F : ℕ} {mem μ : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v vend : ℕ}
    (A : MRQCpApR v vend mem kt pw desc kp keys)
    (hd : ∀ f : Fin F, μ (desc+2+2*f.val) = mem (desc+2+2*f.val))
    (hk : ∀ t < keys, ∀ f : Fin F, μ (kp+t*(2*F)+2*f.val) = mem (kp+t*(2*F)+2*f.val)) :
    MRQCpApR v vend μ kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := A
  refine ⟨a1, a2, fun t ht f hc => ?_⟩
  rw [hk t ht] at hc
  have e : mrqSlot μ kt pw desc kp t f = mrqSlot mem kt pw desc kp t f := by
    unfold mrqSlot; rw [hd f, hk t ht]
  rw [e]
  exact a3 t ht f hc

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `copys`: one round of the record loop

One iteration of `h2q3mrCopys` for the record `s+j` (see `mrq_copys_round`).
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

/-- The body of the `COPYS` loop. -/
def mrqCpBody (A : H2Q3MAddr) : Stmt :=
  .set 67 (v 17 +' k 5 *' (v 56 +' v 65)) ;;
  .set 68 (M (v 67 +' k 3)) ;; .set 69 (M (v 67 +' k 4)) ;; .set 70 (M (v 67 +' k 2)) ;;
  .call (A.run+1) [v 16, v 68, v 69, v 70, v 29 +' k 6 *' v 16, v 63, v 29 +' v 16, v 66, v 12, v 61] 39 ;;
  .set 66 (v 66 +' v 70 *' v 12)

theorem mrq_copys_unfold (A : H2Q3MAddr) :
    h2q3mrCopys A = (.set 66 (v 57) ;; Stmt.for 65 (v 59 -' v 56) (mrqCpBody A)) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := p(args) ; s` for an arbitrary state (a relational callee post). -/
theorem IEnds.mrqCallThen {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.call (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩) hp ha hv hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

theorem mrq_ap_vp {vlo vend x len vp n : ℕ} (h : MRQAp vlo vend x len) (h1 : vlo ≤ vp)
    (h2 : vp+n ≤ vend) : x+len ≤ vp ∨ vp+n ≤ x := by
  unfold MRQAp at h; omega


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
# H2 / Q3, marg `run`, inline block `copys` (`h2q3mrCopys`)

Pre of `mrq_copys` (state `σ`, live set `r ⊇ live`; value pointers `vp s' = vp s + Σ_{s ≤ i < s'}
keys i * cols`): registers `16 F, 17 grp, 29 sm, 12 cols, 56 s, 59 e, 57 = vp s, 61 cc, 63 ya`;
records `[tag, entry, keys, desc, kp]` at `grp + 5 s'` (live, below `vp s`); `sm = dp`-table base:
`dp = sm + F` holds `dout`, `ktp = sm + 6F` holds `[kt f, 5^n_f]`; spans live; slot facts
(`MRQCpR`); read regions disjoint from the value range `[vp s, vp e)` (`MRQCpApG/R`).
Post: only `65..70`, `39` change (`66 = vp e`); memory changes only at the cells
`vp s' + t·cols + cc`, which hold `h2Q3MCopyVal σ.mem …`, and are live.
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

theorem mrq_vp_mono {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols) :
    ∀ j, s ≤ j → j ≤ e → ∀ i, s ≤ i → i ≤ j → vp i ≤ vp j := by
  intro j
  induction j with
  | zero => intro h1 h2 i h3 h4; obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ j ih =>
    intro h1 h2 i h3 h4
    rcases Nat.eq_or_lt_of_le h4 with rfl | h5
    · exact le_rfl
    · have := ih (by omega) (by omega) i h3 (by omega)
      have := hvp j (by omega) (by omega)
      omega

section

variable {lim : Limits} {P : Program} {d : ℕ}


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
# H2 / Q3, marg `run`, block `tagblk`: definitions and arithmetic lemmas

`MRQTabs`: the unit tables at the stage after SETUP (memory `mem`, live set `live`): the dimension
vectors `dz = din` at `sm+2F`, `dq = dout` at `sm+F`, the descriptors `tp = [um,cat,dout]` at
`sm+3F`, the slot tables `ktp = [kt,5^n]` at `sm+6F`, the map tables `um`, the buffers `a₁, a₂`.
`mrqXk`: the aggregated array of one column (`agg`'s post). `mrqCVal`: the value of key slot `t`.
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

/-- The unit tables and buffers after SETUP. -/
structure MRQTabs (lim : Limits) {F : ℕ} (mem : ℕ → ℤ) (live : Set ℤ) (sm a1 a2 V : ℕ)
    (din dout um cat kt pw : Fin F → ℕ) : Prop where
  din_pos : ∀ f, 1 ≤ din f
  dz_seg : Seg mem (sm+2*F) (List.ofFn fun f => (din f : ℤ))
  dz_span : oracleLightDenseSpan live (sm+2*F) F
  dq_seg : Seg mem (sm+F) (List.ofFn fun f => (dout f : ℤ))
  dq_span : oracleLightDenseSpan live (sm+F) F
  tp_seg : ∀ f : Fin F, Seg mem (sm+3*F+3*f.val) [(um f : ℤ),(cat f : ℤ),(dout f : ℤ)]
  tp_in : H2Q3SIn live 0 a1 (sm+3*F) (3*F)
  kt_seg : ∀ f : Fin F, Seg mem (sm+6*F+2*f.val) [(kt f : ℤ),(pw f : ℤ)]
  kt_span : oracleLightDenseSpan live (sm+6*F) (2*F)
  um_in : ∀ f, H2Q3SIn live 0 a1 (um f) (din f*cat f)
  um_lt : ∀ f, ∀ i < din f, ∀ p < cat f, mem (um f+i*cat f+p) < dout f
  cnt_le : ∀ f j, ∀ i < din f, h2Q3MCnt mem (um f) (cat f) j i ≤ 1
  um_ge : ∀ f, sm+8*F ≤ um f
  V_ge : max (∏ f, din f) (∏ f, dout f) ≤ V
  buf_in : H2Q3SIn live 0 (a1+V) a1 V
  sm_le : sm+8*F ≤ a1
  a_le : a1+V ≤ a2
  a2_le : a2+V ≤ lim.space

/-- The aggregated array of a column at index `k` (the post of `agg`). -/
def mrqXk (mem : ℕ → ℤ) (bi count cb st : ℕ) (k : ℕ) : ℤ :=
  ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0

/-- The value `copy` writes for key slot `t`, as the Kronecker sum of the aggregated array. -/
def mrqCVal {F : ℕ} (mem : ℕ → ℤ) (din : Fin F → ℕ) (um cat kt pw : Fin F → ℕ)
    (x : (Fin F → ℕ) → ℤ) (desc kp t : ℕ) : ℤ :=
  if ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) then
    if ∀ f : Fin F, 0 ≤ mem (mrqSlot mem kt pw desc kp t f) then
      h2Q3MKr din (fun f => h2Q3MCnt mem (um f) (cat f)) Finset.univ x
        (fun f => (mem (mrqSlot mem kt pw desc kp t f)).toNat)
    else 0
  else 0

/-- `h2Q3MRad` is injective on the box. -/
theorem mrq_rad_inj {F : ℕ} (dims : Fin F → ℕ) :
    Set.InjOn (h2Q3MRad dims) (h2Q3MBox dims : Set (Fin F → ℕ)) := by
  refine Finset.injOn_of_surjOn_of_card_le (t := Finset.range (∏ g, dims g)) (h2Q3MRad dims) (fun k hk => ?_) (fun o ho => ?_) ?_
  · have := m7_rad_lt dims k hk
    simp only [Finset.coe_range, Set.mem_Iio]; exact this
  · simp only [Finset.coe_range, Set.mem_Iio] at ho
    obtain ⟨k, hk, e⟩ := m7_rad_surj dims o ho
    exact ⟨k, hk, e⟩
  · simp [Fintype.card_piFinset]

/-- `kron`'s word bound on the aggregated array. -/
theorem mrq_box_sum {F : ℕ} (din : Fin F → ℕ) (mem : ℕ → ℤ) (bi count cb st : ℕ) :
    ∑ i ∈ h2Q3MBox din, |mrqXk mem bi count cb st (h2Q3MRad din i)| ≤
      ∑ r ∈ Finset.range count, |mem (cb+st*r)| := by
  calc ∑ i ∈ h2Q3MBox din, |mrqXk mem bi count cb st (h2Q3MRad din i)|
      ≤ ∑ i ∈ h2Q3MBox din, ∑ r ∈ Finset.range count,
          if mem (bi+r) = (h2Q3MRad din i : ℤ) then |mem (cb+st*r)| else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold mrqXk
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        split_ifs <;> simp
    _ = ∑ r ∈ Finset.range count, ∑ i ∈ h2Q3MBox din,
          if mem (bi+r) = (h2Q3MRad din i : ℤ) then |mem (cb+st*r)| else 0 := Finset.sum_comm
    _ ≤ ∑ r ∈ Finset.range count, |mem (cb+st*r)| := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        have : ((Finset.filter (fun i => mem (bi+r) = (h2Q3MRad din i : ℤ)) (h2Q3MBox din)).card : ℤ) ≤ 1 := by
          have h1 : (Finset.filter (fun i => mem (bi+r) = (h2Q3MRad din i : ℤ)) (h2Q3MBox din)).card ≤ 1 := by
            rw [Finset.card_le_one]
            intro a ha b hb
            simp only [Finset.mem_filter] at ha hb
            exact mrq_rad_inj din ha.1 hb.1 (by exact_mod_cast ha.2.symm.trans hb.2)
          exact_mod_cast h1
        nlinarith [abs_nonneg (mem (cb+st*r))]

/-- `|Kr| ≤ Σ |x|` for `0/1` matrices. -/
theorem mrq_kr_abs {F : ℕ} (din : Fin F → ℕ) (A : Fin F → ℕ → ℕ → ℕ) (hA : ∀ f j, ∀ i < din f, A f j i ≤ 1)
    (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) :
    |h2Q3MKr din A Finset.univ x k| ≤ ∑ i ∈ h2Q3MBox din, |x i| := by
  unfold h2Q3MKr
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' : ∀ f, i f < din f := fun f => by
    simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.1 hi f
  split_ifs
  · rw [abs_mul]
    have : |∏ f, ((A f (k f) (i f) : ℕ) : ℤ)| ≤ 1 := by
      rw [← Nat.cast_prod, abs_of_nonneg (Nat.cast_nonneg _)]
      have : ∏ f, A f (k f) (i f) ≤ 1 := Finset.prod_le_one' fun f _ => hA f _ _ (hi' f)
      exact_mod_cast this
    nlinarith [abs_nonneg (x i)]
  · simp

/-- The static data of one tag block `[s, e)` (all facts about the memory `M0` after SETUP). -/
structure MRQBlk (lim : Limits) (M0 : ℕ → ℤ) (live : Set ℤ) where
  F : ℕ
  count : ℕ
  cols : ℕ
  bi : ℕ
  sm : ℕ
  a1 : ℕ
  a2 : ℕ
  V : ℕ
  IN : ℕ
  base : ℕ
  grp : ℕ
  s : ℕ
  e : ℕ
  /-- start of the whole value range (cells `[v0, vp e)` may differ from `M0`) -/
  v0 : ℕ
  din : Fin F → ℕ
  dout : Fin F → ℕ
  um : Fin F → ℕ
  cat : Fin F → ℕ
  kt : Fin F → ℕ
  pw : Fin F → ℕ
  keys : ℕ → ℕ
  desc : ℕ → ℕ
  kp : ℕ → ℕ
  vp : ℕ → ℕ
  tabs : MRQTabs lim M0 live sm a1 a2 V din dout um cat kt pw
  hIN : IN = ∏ f, din f
  base_le : base+cols ≤ lim.space
  cc_le : cols*count ≤ lim.space
  bi_in : H2Q3SIn live 0 a1 bi count
  bi_val : ∀ r < count, M0 (bi+r) = -1 ∨ (0 ≤ M0 (bi+r) ∧ M0 (bi+r) < IN)
  bi_K : vp e ≤ bi ∧ bi+count ≤ sm
  bank_lt : ∀ r < count, ∀ cc < cols, base+cc+cols*r < v0
  bank_live : ∀ r < count, ∀ cc < cols, ((base+cc+cols*r : ℕ) : ℤ) ∈ live
  bank_w : ∀ cc < cols, ∑ r ∈ Finset.range count, |M0 (base+cc+cols*r)| ≤ lim.word
  hse : s ≤ e
  hv0 : v0 ≤ vp s
  hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols
  hvend : vp e ≤ sm
  hgrp : grp+5*e ≤ v0
  hrec : ∀ s', s ≤ s' → s' < e → M0 (grp+5*s'+2) = keys s' ∧ M0 (grp+5*s'+3) = desc s' ∧
    M0 (grp+5*s'+4) = kp s' ∧ ((grp+5*s'+2 : ℕ) : ℤ) ∈ live ∧ ((grp+5*s'+3 : ℕ) : ℤ) ∈ live ∧
    ((grp+5*s'+4 : ℕ) : ℤ) ∈ live
  hdk : ∀ s', s ≤ s' → s' < e → desc s'+(2+2*F) ≤ v0 ∧ kp s'+keys s'*(2*F) ≤ v0
  HR : ∀ s', s ≤ s' → s' < e → MRQCpR lim M0 live kt pw dout (desc s') (kp s') (keys s')
  AR : ∀ s', s ≤ s' → s' < e → MRQCpApR (vp s) (vp e) M0 kt pw (desc s') (kp s') (keys s')
  hslV : ∀ s', s ≤ s' → s' < e → ∀ t < keys s', ∀ f : Fin F, 0 ≤ M0 (kp s'+t*(2*F)+2*f.val) →
    mrqSlot M0 kt pw (desc s') (kp s') t f < v0 ∨ vp e ≤ mrqSlot M0 kt pw (desc s') (kp s') t f
  hslK : ∀ s', s ≤ s' → s' < e → ∀ t < keys s', ∀ f : Fin F, 0 ≤ M0 (kp s'+t*(2*F)+2*f.val) →
    (mrqSlot M0 kt pw (desc s') (kp s') t f < sm ∨ sm+F ≤ mrqSlot M0 kt pw (desc s') (kp s') t f) ∧
    (mrqSlot M0 kt pw (desc s') (kp s') t f < a1 ∨ a2+V ≤ mrqSlot M0 kt pw (desc s') (kp s') t f)

/-- The registers of MAIN at the start of a column (`61 = cc`) of the tag block `C`. -/
def MRQBlk.Regs {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (σ : State) : Prop :=
  σ.loc 11 = C.count ∧ σ.loc 12 = C.cols ∧ σ.loc 16 = C.F ∧ σ.loc 17 = C.grp ∧ σ.loc 28 = C.bi ∧
  σ.loc 29 = C.sm ∧ σ.loc 31 = C.IN ∧ σ.loc 35 = C.V ∧ σ.loc 36 = C.a1 ∧ σ.loc 37 = C.a2 ∧
  σ.loc 56 = C.s ∧ σ.loc 57 = C.vp C.s ∧ σ.loc 59 = C.e ∧ σ.loc 62 = C.base

/-- The part of memory that no column step touches except the value range: scratch `dp`,
buffers, value range. -/
def MRQBlk.KB {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (y : ℕ) : Prop :=
  (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.v0 ∨ C.vp C.e ≤ y)

/-- What a block leaves unchanged: only dp, the buffers and the value range `[vp s, vp e)` change. -/
def MRQBlk.KBw {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (y : ℕ) : Prop :=
  (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.vp C.s ∨ C.vp C.e ≤ y)

theorem MRQBlk.KB_KBw {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) {y : ℕ}
    (h : C.KB y) : C.KBw y := ⟨h.1, h.2.1, by rcases h.2.2 with h | h; exacts [Or.inl (by have := C.hv0; omega), Or.inr h]⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: `copy`'s value is the Kronecker value `mrqCVal`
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

theorem mrq_kr_congr {F : ℕ} (din : Fin F → ℕ) (A A' : Fin F → ℕ → ℕ → ℕ)
    (hA : ∀ f j i, i < din f → A f j i = A' f j i) (x : (Fin F → ℕ) → ℤ) (k : Fin F → ℕ) :
    h2Q3MKr din A Finset.univ x k = h2Q3MKr din A' Finset.univ x k := by
  unfold h2Q3MKr
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : ∀ f, i f < din f := fun f => by
    simpa [Fintype.mem_piFinset] using Fintype.mem_piFinset.1 hi f
  simp only [Finset.mem_univ, not_true_eq_false, false_implies, implies_true, if_true]
  rw [Finset.prod_congr rfl fun f _ => by rw [hA f (k f) (i f) (hi' f)]]

theorem mrq_cnt_congr {mem μ : ℕ → ℤ} {um cat din : ℕ}
    (h : ∀ i < din, ∀ p < cat, μ (um+i*cat+p) = mem (um+i*cat+p)) (j i : ℕ) (hi : i < din) :
    h2Q3MCnt μ um cat j i = h2Q3MCnt mem um cat j i := by
  unfold h2Q3MCnt
  congr 1
  refine List.filter_congr fun p hp => ?_
  have := h i hi p (List.mem_range.1 hp)
  simp [this]

/-- `copy`'s value (in the memory `μ3` after `kron`) is the Kronecker value `mrqCVal` (in the
memory `M0`), given agreement of the read cells. -/
theorem mrq_copyval_kron {F : ℕ} {M0 μ2 μ3 : ℕ → ℤ} {din dout um cat kt pw : Fin F → ℕ}
    {x : (Fin F → ℕ) → ℤ} {desc kp keys ya t : ℕ} (ht : t < keys)
    (hArr : H2Q3MArr dout (h2Q3MKr din (fun f => h2Q3MCnt μ2 (um f) (cat f)) Finset.univ x) μ3 ya)
    (hcnt : ∀ f, ∀ i < din f, ∀ p < cat f, μ2 (um f+i*cat f+p) = M0 (um f+i*cat f+p))
    (hkp : ∀ f : Fin F, μ3 (kp+t*(2*F)+2*f.val) = M0 (kp+t*(2*F)+2*f.val))
    (hdesc : ∀ f : Fin F, μ3 (desc+2+2*f.val) = M0 (desc+2+2*f.val))
    (hsl : (∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)) →
      ∀ f : Fin F, μ3 (mrqSlot M0 kt pw desc kp t f) = M0 (mrqSlot M0 kt pw desc kp t f))
    (hdig : (∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)) →
      (∀ f : Fin F, 0 ≤ M0 (mrqSlot M0 kt pw desc kp t f)) →
      ∀ f : Fin F, (M0 (mrqSlot M0 kt pw desc kp t f)).toNat < dout f) :
    h2Q3MCopyVal μ3 desc kp kt pw dout ya t = mrqCVal M0 din um cat kt pw x desc kp t := by
  unfold h2Q3MCopyVal mrqCVal
  unfold mrqSlot at hsl hdig ⊢
  simp only [hkp]
  by_cases hc : ∀ f : Fin F, 0 ≤ M0 (kp+t*(2*F)+2*f.val)
  · have e3 : ∀ f : Fin F, μ3 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat) = M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat) := by
      intro f
      have := hsl hc f
      simpa only [hdesc] using this
    simp only [hdesc, e3, hc, implies_true, ite_true]
    by_cases hd : ∀ f : Fin F, 0 ≤ M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
        (M0 (kp+t*(2*F)+2*f.val)).toNat)
    · simp only [hd, implies_true, ite_true]
      have hbox : (fun f : Fin F => (M0 (kt f+(M0 (desc+2+2*f.val)).toNat*pw f+
          (M0 (kp+t*(2*F)+2*f.val)).toNat)).toNat) ∈ h2Q3MBox dout := by
        simp only [Fintype.mem_piFinset, Finset.mem_range]
        exact hdig hc hd
      rw [hArr _ hbox]
      exact mrq_kr_congr din _ _ (fun f j i hi => by
        exact mrq_cnt_congr (fun i' hi' p hp => hcnt f i' hi' p hp) j i hi) _ _
    · simp only [hd, ite_false]
  · simp only [hc, ite_false]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the reset `dp := dz`

`for 64 < F: mem[sm+i] := mem[sm+2F+i]` (the per-column reset of kron's dimension vector).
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

/-- The reset loop of `h2q3mrTagblk`. -/
def mrqReset : Stmt :=
  Stmt.for 64 (v 16) (.store (v 29 +' v 64) (M (v 29 +' k 2 *' v 16 +' v 64)))

set_option maxHeartbeats 4000000 in
theorem mrq_reset (hS : Std lim) {σ : State} {r : Set ℤ} {F sm : ℕ}
    (r16 : σ.loc 16 = F) (r29 : σ.loc 29 = sm) (hsm : sm+3*F ≤ lim.space)
    (hz : ∀ i < F, ((sm+2*F+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d mrqReset σ r (40*F+20) fun σ' r' =>
      (∀ x, x ≠ 64 → σ'.loc x = σ.loc x) ∧
      SameOn (fun y => y < sm ∨ sm+F ≤ y) σ.mem σ'.mem ∧ r ⊆ r' ∧
      (∀ i < F, σ'.mem (sm+i) = σ.mem (sm+2*F+i) ∧ ((sm+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold mrqReset
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 64 → σj.loc x = σ.loc x) ∧
      (∀ y, (y < sm ∨ sm+j ≤ y) → σj.mem y = σ.mem y) ∧ r ⊆ rj ∧
      ∀ i < j, σj.mem (sm+i) = σ.mem (sm+2*F+i) ∧ ((sm+i : ℕ) : ℤ) ∈ rj)
    F (fun _ => 20) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, fun y hy => rfl, Set.Subset.rfl, fun i hi => absurd hi (by omega)⟩
    simp [Function.update_apply, hx]
  · rintro j σj rj hj hl64 ⟨hpres, hm, hr, hcells⟩
    have g16 : σj.loc 16 = F := by rw [hpres 16 (by norm_num)]; exact r16
    have g29 : σj.loc 29 = sm := by rw [hpres 29 (by norm_num)]; exact r29
    have hrd : ((sm+2*F+j : ℕ) : ℤ) ∈ rj := hr (hz j hj)
    have hv : σj.mem (sm+2*F+j) = σ.mem (sm+2*F+j) := hm _ (Or.inr (by omega))
    refine IEnds.ngkStoreLV (sm+j) (σj.mem (sm+2*F+j)) (by ngk_side [g29, hl64])
      (by simp only [Expr.val, Op.eval, g29, g16, hl64]; congr 1)
      (by ngk_side [g29, hl64]) (by ngk_side [g29, g16, hl64, hrd]) (by omega)
      (by ngk_side [g29, hl64]) (by ngk_side [g29, g16, hl64, hrd]) (by simp [Expr.cost]) ?_
    refine ⟨hl64, ⟨fun x hx => ?_, fun y hy => ?_, hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩⟩
    · simp [Function.update_apply, hx, hpres x hx]
    · dsimp only
      rw [Function.update_of_ne (by omega), hm y (by omega)]
    · dsimp only
      by_cases hij : i = j
      · rw [hij]
        simp [hv]
      · obtain ⟨h1, h2⟩ := hcells i (by omega)
        refine ⟨?_, Set.mem_insert_of_mem _ h2⟩
        rw [Function.update_of_ne (by omega), h1]
  · rintro σ' r' h64 ⟨hpres, hm, hr, hcells⟩
    exact ⟨hpres, fun y hy => hm y (by omega), hr, hcells⟩
  · rintro j σj rj hj hl64 ⟨hpres, hm, hr, hcells⟩
    have g16 : σj.loc 16 = F := by rw [hpres 16 (by norm_num)]; exact r16
    exact ⟨by ngk_side [g16], by simp [Expr.val, g16], by ngk_side [g16]⟩
  · omega
  · have : v 16 = v 16 := rfl
    simp [Expr.cost]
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
# H2 / Q3, marg `run`, block `tagblk`: the `agg` call of a column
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

theorem mrq_span_mono {live r : Set ℤ} (h : live ⊆ r) {a b hi : ℕ}
    (hs : H2Q3SIn live 0 hi a b) : H2Q3SIn r 0 hi a b :=
  ⟨hs.1, hs.2.1, mrq_oracleSpan_mono h hs.2.2⟩

/-- `agg(bi, count, base+cc, cols, a₁, IN)` then `rest`, for the column `cc` of the block `C`. -/
theorem mrq_agg_then (A : H2Q3MAddr) {c6 : ℕ} (hAgg : H2Q3MAggSpec c6 A P) (hS : Std lim)
    (hd : d+3 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ} (hcc : cc < C.cols) (hr : C.Regs σ) (r61 : σ.loc 61 = cc)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) {rest : Stmt} {Q : State → Set ℤ → Prop}
    {T T₂ : ℕ} (hT : c6*(C.count+C.IN+1)+30+T₂ ≤ T)
    (h : ∀ (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ), SameOutside σ.mem μ' C.a1 C.IN → r ⊆ r' →
      H2Q3SIn r' 0 (C.a1+C.IN) C.a1 C.IN →
      (∀ k < C.IN, μ' (C.a1+k) = mrqXk M0 C.bi C.count (C.base+cc) C.cols k) →
      IEnds lim P d rest ⟨Function.update σ.loc 39 ret, μ'⟩ r' T₂ Q) :
    IEnds lim P d (.call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;; rest) σ r T Q := by
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hw := hS.space_le
  have hc := hS.const_le
  have T := C.tabs
  have hsm8 := T.sm_le
  have hIN : C.IN ≤ C.V := by rw [C.hIN]; exact le_trans (le_max_left _ _) T.V_ge
  have hse := C.hvend
  have hmono : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hsame : ∀ y, C.KB y → σ.mem y = M0 y := hμ
  have hbK : ∀ r < C.count, σ.mem (C.bi+r) = M0 (C.bi+r) := fun r hr =>
    hsame _ ⟨by have := C.bi_K; omega, by have := C.bi_K; omega, Or.inr (by have := C.bi_K; omega)⟩
  have hv0 := C.hv0
  have hcl : ∀ r < C.count, C.base+cc+C.cols*r < C.v0 := fun r hr => C.bank_lt r hr cc hcc
  have hcK : ∀ r < C.count, σ.mem (C.base+cc+C.cols*r) = M0 (C.base+cc+C.cols*r) := fun r hr =>
    hsame _ ⟨by have := hcl r hr; omega, by have := hcl r hr; omega, Or.inl (hcl r hr)⟩
  have hp := hAgg lim (d+1) σ.mem r C.bi C.count (C.base+cc) C.cols C.a1 C.IN C.a1 hS (by omega)
    (mrq_span_mono hlive C.bi_in)
    (fun r' hr' => ⟨by have := hcl r' hr'; omega, hlive (C.bank_live r' hr' cc hcc)⟩)
    (fun r' hr' => by
      rw [hbK r' hr']
      rcases C.bi_val r' hr' with h | h
      · exact Or.inl h
      · exact Or.inr h)
    (by
      rw [Finset.sum_congr rfl fun r' hr' => by rw [hcK r' (Finset.mem_range.1 hr')]]
      exact C.bank_w cc hcc)
    le_rfl (by have := T.a_le; have := T.a2_le; omega)
  have hbl := C.base_le
  refine IEnds.mrqCallThen hp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [g11, g12, g28, g31, g36, g62, r61]
  · simp [Expr.val, Op.eval, g11, g12, g28, g31, g36, g62, r61]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [g11, g12, g28, g31, g36, g62, r61]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · intro ret μ' r' ⟨hs, hl, hin, hv⟩
    refine (h ret μ' r' hs hl hin ?_).mono
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
      (fun _ _ h => h)
    intro k hk
    rw [hv k hk]
    unfold mrqXk
    refine Finset.sum_congr rfl fun r' hr' => ?_
    have := Finset.mem_range.1 hr'
    rw [hbK r' this, hcK r' this]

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
# H2 / Q3, marg `run`, block `tagblk`: the `kron` call of a column

`MRQKronSpec` is now just `H2Q3MKronSpec` (whose count bound was restricted to `i < din f`, S1).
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

/-- Now equal to `H2Q3MKronSpec` (spec fix S1: the `0/1` bound only on the box `i < din f`). -/
abbrev MRQKronSpec (c : ℕ) (A : H2Q3MAddr) (P : Program) : Prop := H2Q3MKronSpec c A P

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `tagblk`: the `kron` call of a column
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

theorem mrq_span_nat {r : Set ℤ} {a F : ℕ} (h : ∀ i < F, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a F := fun i h0 h1 => by
  have e : (a : ℤ)+i = ((a+i.toNat : ℕ) : ℤ) := by push_cast; omega
  rw [e]; exact h _ (by omega)

theorem mrq_seg_tr {M0 μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg M0 a l)
    (hg : ∀ i < l.length, μ (a+i) = M0 (a+i)) : Seg μ a l := fun i hi => (hg i hi).trans (h i hi)

/-- The aggregated array of column `cc` as a function of the unit indices. -/
def MRQBlk.X {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (cc : ℕ) :
    (Fin C.F → ℕ) → ℤ := fun i => mrqXk M0 C.bi C.count (C.base+cc) C.cols (h2Q3MRad C.din i)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrq_kron_then (A : H2Q3MAddr) {c8 : ℕ} (hKron : MRQKronSpec c8 A P) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ}
    (g16 : σ.loc 16 = C.F) (g29 : σ.loc 29 = C.sm) (g35 : σ.loc 35 = C.V) (g36 : σ.loc 36 = C.a1)
    (g37 : σ.loc 37 = C.a2) (hlive : live ⊆ r)
    (hag : ∀ y, C.sm+C.F ≤ y → y < C.a1 → σ.mem y = M0 y)
    (hdp : ∀ i < C.F, σ.mem (C.sm+i) = M0 (C.sm+2*C.F+i) ∧ ((C.sm+i : ℕ) : ℤ) ∈ r)
    (harr : ∀ k < C.IN, σ.mem (C.a1+k) = mrqXk M0 C.bi C.count (C.base+cc) C.cols k)
    (hX : ∑ r ∈ Finset.range C.count, |M0 (C.base+cc+C.cols*r)| ≤ lim.word)
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T T₂ : ℕ}
    (hT : c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+30+T₂ ≤ T)
    (h : ∀ (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ), (ret = C.a1 ∨ ret = C.a2) →
      SameOn (fun y => (y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.sm ∨ C.sm+C.F ≤ y)) σ.mem μ' → r ⊆ r' →
      H2Q3SIn r' 0 (C.a2+C.V) ret.toNat (∏ f, C.dout f) →
      (∀ i < ∏ f, C.dout f, |μ' (ret.toNat+i)| ≤ lim.word) →
      H2Q3MArr C.dout (h2Q3MKr C.din (fun f => h2Q3MCnt σ.mem (C.um f) (C.cat f)) Finset.univ
        (C.X cc)) μ' ret.toNat →
      IEnds lim P d rest ⟨Function.update σ.loc 63 ret, μ'⟩ r' T₂ Q) :
    IEnds lim P d (.call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;; rest)
      σ r T Q := by
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hsm8 := T0.sm_le
  have hs3 : C.sm+3*C.F ≤ lim.space := by have := T0.a_le; have := T0.a2_le; omega
  have hxw : ∑ i ∈ h2Q3MBox C.din, |C.X cc i| ≤ lim.word :=
    (mrq_box_sum C.din M0 C.bi C.count (C.base+cc) C.cols).trans hX
  have hcnt1 : ∀ f j, ∀ i < C.din f, h2Q3MCnt σ.mem (C.um f) (C.cat f) j i ≤ 1 := fun f j i hi => by
    rw [mrq_cnt_congr (mem := M0) (din := C.din f) (fun i' hi' p hp => hag _ (by
      have := T0.um_ge f; omega) (by
      have := (T0.um_in f).2.1
      have : i'*C.cat f+p < C.din f*C.cat f := by nlinarith
      omega)) j i hi]
    exact T0.cnt_le f j i hi
  have hp := hKron lim (d+1) C.F σ.mem r C.din C.dout C.um C.cat (C.X cc) C.sm (C.sm+3*C.F)
    C.a1 C.a2 C.V C.a1 hS (by omega) T0.din_pos
    (fun i hi => by rw [(hdp i (by simpa using hi)).1]; exact T0.dz_seg i hi)
    (mrq_span_nat fun i hi => (hdp i hi).2)
    (fun f => mrq_seg_tr (T0.tp_seg f) (fun i hi => hag _ (by omega) (by
      have := f.isLt; simp at hi; omega)))
    (mrq_span_mono hlive T0.tp_in) (fun f => mrq_span_mono hlive (T0.um_in f))
    (fun f i hi p hp => by
      rw [hag _ (by have := T0.um_ge f; omega) (by
        have := (T0.um_in f).2.1
        have : i*C.cat f+p < C.din f*C.cat f := by nlinarith
        omega)]
      exact T0.um_lt f i hi p hp)
    hcnt1 (Or.inr (by omega)) (fun f => Or.inr (by have := T0.um_ge f; omega))
    (fun f => Or.inr (by have := T0.um_ge f; omega))
    (fun k hk => by
      rw [harr _ (by rw [C.hIN]; exact m7_rad_lt C.din k hk)]; rfl)
    T0.V_ge (mrq_span_mono hlive T0.buf_in) le_rfl T0.a_le T0.a2_le (by omega) hxw
  refine IEnds.mrqCallThen hp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g16, g29, g35, g36, g37]
  · simp [Expr.val, Op.eval, g16, g29, g35, g36, g37]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> ngk_side [g16, g29, g35, g36, g37]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · intro ret μ' r' ⟨hret, hsame, hlv, hin, harr'⟩
    have hret0 : 0 ≤ ret := by rcases hret with h | h <;> rw [h] <;> positivity
    refine (h ret μ' r' hret (fun y hy => hsame y ⟨hy.1, by omega⟩) hlv hin ?_ harr').mono
      (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
      (fun _ _ h => h)
    intro i hi
    obtain ⟨k, hk, e⟩ := m7_rad_surj C.dout i hi
    have := harr' k hk
    rw [e] at this
    rw [this]
    exact (mrq_kr_abs C.din _ hcnt1 _ k).trans hxw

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
# H2 / Q3, marg `run`, block `tagblk`: one column `agg ;; reset ;; kron ;; copys`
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

theorem mrq_span_get {r : Set ℤ} {a F : ℕ} (h : oracleLightDenseSpan r a F) {i : ℕ} (hi : i < F) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by omega) (by omega)
  simpa using this

/-- The body of the column loop of `h2q3mrTagblk`. -/
def mrqColBody (A : H2Q3MAddr) : Stmt :=
  .call A.agg [v 28, v 11, v 62 +' v 61, v 12, v 36, v 31] 39 ;;
  mrqReset ;;
  .call A.kron [v 16, v 29, v 29 +' k 3 *' v 16, v 36, v 37, v 35] 63 ;;
  h2q3mrCopys A

/-- The steps of one column. -/
def MRQBlk.colT {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (c6 c8 : ℕ) : ℕ :=
  c6*(C.count+C.IN+1)+(40*C.F+20)+c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+
    (∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+100

section

variable {lim : Limits} {P : Program} {d : ℕ}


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
# H2 / Q3, marg `run`, block `tagblk`: the loop over the columns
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

theorem mrq_regs_pres {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} {C : MRQBlk lim M0 live}
    {σ σ' : State} (hr : C.Regs σ)
    (h : ∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) : C.Regs σ' := by
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | (rw [h 11 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 12 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 16 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 17 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 28 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 29 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 31 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 35 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 36 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 37 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 56 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 57 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 59 (by norm_num) (by norm_num) (by norm_num)]; assumption)
    | (rw [h 62 (by norm_num) (by norm_num) (by norm_num)]; assumption)

/-- The cells of a tag block lie in `[vp s, vp e)`. -/
theorem mrq_cell_bounds {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    {s' t cc : ℕ} (h1 : s ≤ s') (h2 : s' < e) (ht : t < keys s') (hcc : cc < cols) :
    vp s ≤ vp s'+t*cols+cc ∧ vp s'+t*cols+cc < vp e := by
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have b1 : (t+1)*cols ≤ keys s'*cols := Nat.mul_le_mul_right _ ht
  have := hvp s' h1 h2
  have := mono s' h1 (by omega) s le_rfl h1
  have := mono e (by omega) le_rfl (s'+1) (by omega) h2
  constructor <;> nlinarith

/-- Cells of different columns are different. -/
theorem mrq_cell_ne {vp keys : ℕ → ℕ} {s e cols : ℕ}
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    {s1 s2 t1 t2 c1 c2 : ℕ} (h1 : s ≤ s1) (h1' : s1 < e) (h2 : s ≤ s2) (h2' : s2 < e)
    (ht1 : t1 < keys s1) (ht2 : t2 < keys s2) (hc1 : c1 < cols) (hc2 : c2 < cols)
    (heq : vp s1+t1*cols+c1 = vp s2+t2*cols+c2) : c1 = c2 := by
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have b1 : (t1+1)*cols ≤ keys s1*cols := Nat.mul_le_mul_right _ ht1
  have b2 : (t2+1)*cols ≤ keys s2*cols := Nat.mul_le_mul_right _ ht2
  rcases lt_trichotomy s1 s2 with h | rfl | h
  · have := hvp s1 h1 h1'
    have := mono s2 h2 (by omega) (s1+1) (by omega) (by omega)
    nlinarith
  · have : t1*cols+c1 = t2*cols+c2 := by omega
    have h3 := Nat.add_mul_mod_self_right c1 t1 cols
    have h4 := Nat.add_mul_mod_self_right c2 t2 cols
    have e1 : (c1 + t1*cols) % cols = c1 := by rw [h3]; exact Nat.mod_eq_of_lt hc1
    have e2 : (c2 + t2*cols) % cols = c2 := by rw [h4]; exact Nat.mod_eq_of_lt hc2
    rw [← e1, ← e2]; congr 1; omega
  · have := hvp s2 h2 h2'
    have := mono s1 h1 (by omega) (s2+1) (by omega) (by omega)
    nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}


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
# H2 / Q3, marg `run`, inline block `tagblk` (`h2q3mrTagblk`): the whole tag block

Pre (all about `M0`, the memory after SETUP, in `MRQBlk`): the unit tables (`MRQTabs`: `dz = din`
at `sm+2F`, `dq = dout` at `sm+F`, `tp` at `sm+3F`, `ktp` at `sm+6F`, maps `um f ≥ sm+8F`,
buffers `a₁, a₂`), `bi`, the bank cells `base + cc + cols·r` (`base = bank + t·cols·count`),
the records `[tag, entry, keys, desc, kp]` of `[s, e)` at `grp + 5 s'`, the value pointers
`vp s' = vp s + Σ_{s ≤ i < s'} keys i · cols`; the value range `[vp s, vp e)` lies below `sm`.
The current memory `σ.mem` agrees with `M0` on `C.KB` (outside `dp`, the buffers, the values).
Registers: `C.Regs0` (`11 count, 12 cols, 14 bank, 16 F, 17 grp, 28 bi, 29 sm, 31 IN, 35 V,
36 a₁, 37 a₂, 56 s, 57 = vp s, 58 = t, 59 e`).
Post: `57 = vp e`, memory changed only outside `C.KB` (dp, buffers, values), and every value cell
`vp s' + t·cols + cc` (`cc < cols`) is live and holds `mrqCVal M0 … (C.X cc) …`.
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

/-- The registers at the start of `h2q3mrTagblk` (`62` is not set yet). -/
def MRQBlk.Regs0 {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (σ : State)
    (bank t : ℕ) : Prop :=
  σ.loc 11 = C.count ∧ σ.loc 12 = C.cols ∧ σ.loc 16 = C.F ∧ σ.loc 17 = C.grp ∧ σ.loc 28 = C.bi ∧
  σ.loc 29 = C.sm ∧ σ.loc 31 = C.IN ∧ σ.loc 35 = C.V ∧ σ.loc 36 = C.a1 ∧ σ.loc 37 = C.a2 ∧
  σ.loc 56 = C.s ∧ σ.loc 57 = C.vp C.s ∧ σ.loc 59 = C.e ∧ σ.loc 14 = bank ∧ σ.loc 58 = t ∧
  C.base = bank+t*(C.cols*C.count)

/-- The steps of a tag block. -/
def MRQBlk.tagT {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (c6 c8 : ℕ) : ℕ :=
  C.cols*(C.colT c6 c8+20)+50*(C.e-C.s)+100

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The final loop of `h2q3mrTagblk`: `57 := vp e`. -/
theorem mrq_tag_adv {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live) (hS : Std lim)
    {σ : State} {r : Set ℤ} (hr : C.Regs σ) (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 64 (v 59 -' v 56)
      (.set 57 (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12))) σ r
      (50*(C.e-C.s)+20) fun σ' r' =>
      (∀ x, x ≠ 57 → x ≠ 64 → σ'.loc x = σ.loc x) ∧ σ'.loc 57 = ((C.vp C.e : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hse := C.hse
  have hsv : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hve := C.hvend
  have h8 := C.tabs.sm_le
  have hgl := C.hgrp
  have hv0 := C.hv0
  have hvs : C.vp C.e ≤ lim.space := by have := C.hvend; have := C.tabs.sm_le; have := C.tabs.a_le
                                        have := C.tabs.a2_le; omega
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 57 → x ≠ 64 → σj.loc x = σ.loc x) ∧
      σj.loc 57 = ((C.vp (C.s+j) : ℕ) : ℤ) ∧ σj.mem = σ.mem ∧ rj = r)
    (C.e-C.s) (fun _ => 30) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 h2 => ?_, by simpa [Function.update_apply] using g57, rfl, rfl⟩
    simp [Function.update_apply, h2]
  · rintro j σj rj hj hl64 ⟨hpres, h57, hm, hrj⟩
    subst hrj
    have h17 : σj.loc 17 = C.grp := by rw [hpres 17 (by norm_num) (by norm_num)]; exact g17
    have h56 : σj.loc 56 = C.s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact g56
    have h12 : σj.loc 12 = C.cols := by rw [hpres 12 (by norm_num) (by norm_num)]; exact g12
    obtain ⟨e2, -, -, l2, -, -⟩ := C.hrec (C.s+j) (by omega) (by omega)
    have hk : σj.mem (C.grp+5*(C.s+j)+2) = C.keys (C.s+j) := by
      rw [hm, hμ _ ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]; exact e2
    have hvv : C.vp (C.s+j+1) = C.vp (C.s+j)+C.keys (C.s+j)*C.cols := C.hvp _ (by omega) (by omega)
    have hlt : C.grp+5*(C.s+j)+2 < lim.space := by omega
    have hv : (M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2)).val σj = (C.keys (C.s+j) : ℤ) := by
      simp only [Expr.val, Op.eval, h17, h56, hl64]
      rw [← hk]; congr 1
    have hv1 : C.vp (C.s+j+1) ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl (C.s+j+1) (by omega) (by omega)
    have hkc : C.keys (C.s+j)*C.cols ≤ C.vp C.e := by omega
    have hmx : ∀ X : ℤ, X = ((C.grp+5*(C.s+j)+2 : ℕ) : ℤ) → σj.mem X.toNat = C.keys (C.s+j) := by
      intro X hX; rw [hX, Int.toNat_natCast]; exact hk
    have hkcz : (C.keys (C.s+j) : ℤ)*C.cols ≤ lim.space := by
      have : ((C.keys (C.s+j)*C.cols : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
      simpa using this
    have hkc0 : (0 : ℤ) ≤ (C.keys (C.s+j) : ℤ)*C.cols := by positivity
    have hS57 : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).Safe lim σj := by
      simp only [Expr.Safe, Limits.Addr, Op.eval, Expr.val, h17, h56, hl64, h57, h12, abs_le]
      rw [hmx]
      · have := hvv
        have h57' : ((C.vp (C.s+j) : ℕ) : ℤ) + (C.keys (C.s+j) : ℤ)*C.cols ≤ lim.space := by
          have : C.vp (C.s+j) + C.keys (C.s+j)*C.cols ≤ lim.space := by omega
          exact_mod_cast this
        repeat' (first | exact trivial | constructor)
        all_goals first | omega | nlinarith [hkcz, hkc0, h57', hw, hc]
      · push_cast; ring
    have hR57 : OracleNativeExpressionReads σj rj (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12) := by
      simp only [OracleNativeExpressionReads, Expr.val, Op.eval, h17, h56, hl64, and_true, true_and]
      have := hlive l2
      convert this using 1
      push_cast; ring
    have hval : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).val σj =
        ((C.vp (C.s+j+1) : ℕ) : ℤ) := by
      have : (v 57 +' M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2) *' v 12).val σj =
          σj.loc 57 + (M (v 17 +' k 5 *' (v 56 +' v 64) +' k 2)).val σj * σj.loc 12 := rfl
      rw [this, hv, h57, h12, hvv]; push_cast; ring
    refine IEnds.ngkSetLV (((C.vp (C.s+j+1) : ℕ) : ℤ)) hval hS57 hR57 (by simp [Expr.cost]) ?_
    refine ⟨hl64, fun x h1 h2 => ?_, by simp [Nat.add_assoc], hm, rfl⟩
    simp [Function.update_apply, h1, h2, hpres x h1 h2]
  · rintro σ' r' h64 ⟨hpres, h57, hm, hrj⟩
    refine ⟨hpres, ?_, hm, hrj⟩
    rw [h57]; congr 2; omega
  · rintro j σj rj hj hl64 ⟨hpres, h57, hm, hrj⟩
    have h59 : σj.loc 59 = C.e := by rw [hpres 59 (by norm_num) (by norm_num)]; exact g59
    have h56 : σj.loc 56 = C.s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact g56
    refine ⟨by ngk_side [h59, h56], by simp [Expr.val, Op.eval, h59, h56]; omega,
      by ngk_side [h59, h56]⟩
  · have := C.hvend; have := C.tabs.sm_le; have := C.tabs.a_le; have := C.tabs.a2_le
    have : C.e ≤ lim.space := by omega
    omega
  · have e1 : (v 59 -' v 56).cost = 3 := rfl
    simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul]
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
# H2 / Q3, marg `run`, inline block `tagblk`: the composition `mrq_tagblk`
(shapes: see the header of `MargRunQTagblk`)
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
# H2 / Q3, marg `run`, block `blocks`: loop skeleton and the inner scan

`mrq_while_ind`: a `while` loop run by well-founded induction on a ghost index.
`mrqEnd`: the end of the maximal run of equal tags starting at `s`.
`mrq_scan`: the inner scan loop of `h2q3mrBlocks` ends at `59 = mrqEnd tag s1 s`.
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

/-- A `while` loop by strong induction on a measure of a ghost index `i`. -/
theorem mrq_while_ind {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (J : ℕ → State → Set ℤ → Prop) (μ T b : ℕ → ℕ) (R : ℕ → ℕ → Prop)
    (hs : ∀ i σ r, J i σ r →
      (c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧ Q σ r ∧ c.cost+1 ≤ T i) ∨
      (c.Safe lim σ ∧ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
        IEnds lim P d s σ r (b i) (fun σ' r' => ∃ i', R i i' ∧ J i' σ' r') ∧
        ∀ i', R i i' → c.cost+1+b i+T i' ≤ T i ∧ μ i' < μ i)) :
    ∀ i σ r, J i σ r → IEnds lim P d (.while c s) σ r (T i) Q := by
  suffices h : ∀ n i σ r, μ i = n → J i σ r → IEnds lim P d (.while c s) σ r (T i) Q from
    fun i σ r hJ => h _ i σ r rfl hJ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i σ r hn hJ
    rcases hs i σ r hJ with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simpa using h5, h4⟩
    · obtain ⟨σ', k₁, r', he₁, hk₁, i', hR, hJ'⟩ := h4
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ :=
        ih (μ i') (by have := (h5 i' hR).2; omega) i' σ' r' rfl hJ'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      have := (h5 i' hR).1
      omega

end

open Classical in
/-- The end of the maximal run of tags equal to `tag s` starting at `s` (within `[s, s1)`). -/
def mrqEnd (tag : ℕ → ℕ) (s1 s : ℕ) : ℕ :=
  if h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) then Nat.find h else s+1

theorem mrqEnd_spec (tag : ℕ → ℕ) (s1 s : ℕ) :
    s < mrqEnd tag s1 s ∧ (s1 ≤ mrqEnd tag s1 s ∨ tag (mrqEnd tag s1 s) ≠ tag s) ∧
      ∀ j, s < j → j < mrqEnd tag s1 s → j < s1 ∧ tag j = tag s := by
  have h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) := ⟨max (s+1) s1, by omega, Or.inl (le_max_right _ _)⟩
  unfold mrqEnd
  rw [dif_pos h]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj1 hj2 => ?_⟩
  have := Nat.find_min h hj2
  push_neg at this
  have := this hj1
  omega

theorem mrqEnd_le (tag : ℕ → ℕ) {s1 s : ℕ} (hs : s < s1) : mrqEnd tag s1 s ≤ s1 := by
  have h : ∃ j, s < j ∧ (s1 ≤ j ∨ tag j ≠ tag s) := ⟨s1, hs, Or.inl le_rfl⟩
  unfold mrqEnd
  rw [dif_pos h]
  exact Nat.find_min' h ⟨hs, Or.inl le_rfl⟩

/-- The inner scan of `h2q3mrBlocks`. -/
def mrqScan : Stmt :=
  .while (.lt (k 0) (v 60))
    (.ite (.lt (v 59) (v 2))
      (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
      (.set 60 (k 0)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem mrq_scan (hS : Std lim) (tag : ℕ → ℕ) {s s1 grp : ℕ} {σ0 σ : State} {r : Set ℤ}
    (hs : s < s1) (hgr : grp+5*s1 ≤ lim.space)
    (htag : ∀ j, s ≤ j → j < s1 → σ0.mem (grp+5*j) = tag j ∧ ((grp+5*j : ℕ) : ℤ) ∈ r)
    (h2 : σ0.loc 2 = s1) (h17 : σ0.loc 17 = grp) (h58 : σ0.loc 58 = tag s)
    {p : ℕ} (hp : s < p) (hpe : p ≤ mrqEnd tag s1 s)
    (hst : (∀ x, x ≠ 59 → x ≠ 60 → σ.loc x = σ0.loc x) ∧ σ.loc 59 = p ∧ σ.loc 60 = 1 ∧
      σ.mem = σ0.mem) :
    IEnds lim P d mrqScan σ r (40*(mrqEnd tag s1 s - p)+50) fun σ' r' =>
      (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.loc 59 = mrqEnd tag s1 s ∧
      σ'.mem = σ0.mem ∧ r' = r := by
  obtain ⟨he1, he2, he3⟩ := mrqEnd_spec tag s1 s
  have hes1 := mrqEnd_le tag hs
  set e := mrqEnd tag s1 s with he
  have hw := hS.space_le
  have hc := hS.const_le
  have hw0 : 0 ≤ lim.word := by omega
  have hgr' : ∀ j, j < s1 → grp+5*j ≤ lim.space := fun j hj => by omega
  obtain ⟨hpr, h59, h60, hm⟩ := hst
  have key := mrq_while_ind (lim := lim) (P := P) (d := d) (c := .lt (k 0) (v 60))
    (s := (.ite (.lt (v 59) (v 2))
      (.ite (.eq (M (v 17 +' k 5 *' v 59)) (v 58)) (.set 59 (v 59 +' k 1)) (.set 60 (k 0)))
      (.set 60 (k 0))))
    (Q := fun σ' r' => (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.loc 59 = e ∧
      σ'.mem = σ0.mem ∧ r' = r)
    (J := fun q σ' r' => (q ≤ e ∧ s < q ∧ σ'.loc 60 = 1 ∧ σ'.loc 59 = q ∨
        q = e+1 ∧ σ'.loc 60 = 0 ∧ σ'.loc 59 = e) ∧
      (∀ x, x ≠ 59 → x ≠ 60 → σ'.loc x = σ0.loc x) ∧ σ'.mem = σ0.mem ∧ r' = r)
    (μ := fun q => e+1-q) (T := fun q => 40*(e+1-q)+10) (b := fun _ => 30)
    (R := fun q q' => q' = q+1 ∨ (q = e ∧ q' = e+1)) ?_ p σ r
    ⟨Or.inl ⟨hpe, hp, h60, h59⟩, hpr, hm, rfl⟩
  · refine key.mono (by omega) (fun _ _ h => h)
  rintro q σ' r' ⟨hJ, hpr', hm', hr'⟩
  subst hr'
  rcases hJ with ⟨hqe, hsq, h60', h59'⟩ | ⟨hq, h60', h59'⟩
  · right
    have h2' : σ'.loc 2 = s1 := by rw [hpr' 2 (by norm_num) (by norm_num)]; exact h2
    have h17' : σ'.loc 17 = grp := by rw [hpr' 17 (by norm_num) (by norm_num)]; exact h17
    have h58' : σ'.loc 58 = tag s := by rw [hpr' 58 (by norm_num) (by norm_num)]; exact h58
    have hcn : ((0 : ℤ) < σ'.loc 60) := by omega
    refine ⟨by ngk_side [h60'], by ngk_side [h60'], by ngk_side [h60'], ?_, fun i' hR => ?_⟩
    · have hset : ∀ (z : ℤ) (x : ℕ), Expr.Safe lim σ' (k 0) → True := fun _ _ _ => trivial
      refine IEnds.ite (c := .lt (v 59) (v 2)) (by ngk_side [h59', h2']) (by ngk_side [h59', h2'])
        (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
      · have hq1 : q < s1 := by simpa [Cond.Holds, h59', h2'] using hc
        obtain ⟨hmq, hlq⟩ : q < s1 ∧ True := ⟨hq1, trivial⟩
        have hT := htag q (by omega) hq1
        have hl : ((grp : ℤ)+5*q) ∈ r' := by simpa using hT.2
        have hqv : (M (v 17 +' k 5 *' v 59)).val σ' = (tag q : ℤ) := by
          have := hT.1
          rw [← hm'] at this
          simp only [Expr.val, Op.eval, h17', h59']
          have e : ((grp : ℤ)+((5:ℕ):ℤ)*q) = ((grp+5*q : ℕ) : ℤ) := by push_cast; ring
          rw [e, Int.toNat_natCast]
          exact this
        have hsafe := hgr' q hq1
        refine IEnds.ite (c := .eq (M (v 17 +' k 5 *' v 59)) (v 58))
          (by ngk_side [h59', h17', h58']) (by ngk_side [h59', h17', h58', hl])
          (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Cond.cost, Expr.cost])
        · have hq2 : tag q = tag s := by
            have : (M (v 17 +' k 5 *' v 59)).val σ' = (v 58).val σ' := by simpa [Cond.Holds] using hc2
            have h58v : (v 58).val σ' = (tag s : ℤ) := h58'
            rw [hqv, h58v] at this
            exact_mod_cast this
          refine IEnds.ngkSetLV ((q+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, h59']) (by ngk_side [h59'])
            (by ngk_side [h59']) (by simp [Expr.cost]) ?_
          refine ⟨q+1, Or.inl rfl, Or.inl ⟨?_, by omega, by simpa using h60', by simp⟩, fun x h1 h2 => ?_, hm', rfl⟩
          · by_contra hne
            have : q = e := by omega
            subst this
            rcases he2 with h | h
            · omega
            · exact h hq2
          · simp [Function.update_apply, h1, hpr' x h1 h2]
        · have hq2 : tag q ≠ tag s := by
            intro h
            apply hc2
            have : (M (v 17 +' k 5 *' v 59)).val σ' = (v 58).val σ' := by
              have h58v : (v 58).val σ' = (tag s : ℤ) := h58'
              rw [hqv, h58v, h]
            simpa [Cond.Holds] using this
          have hqe' : q = e := by
            by_contra hne
            exact hq2 (he3 q hsq (by omega)).2
          refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
          refine ⟨e+1, Or.inr ⟨hqe', rfl⟩, Or.inr ⟨rfl, by simp, by simp [hqe', h59']⟩, fun x h1 h2 => ?_, hm', rfl⟩
          simp [Function.update_apply, h1, h2, hpr' x h1 h2]
      · have hq1 : ¬ q < s1 := by simpa [Cond.Holds, h59', h2'] using hc
        have hqe' : q = e := by
          by_contra hne
          have := (he3 q hsq (by omega)).1
          omega
        refine IEnds.ngkSetLV 0 (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
        refine ⟨e+1, Or.inr ⟨hqe', rfl⟩, Or.inr ⟨rfl, by simp, by simp [hqe', h59']⟩, fun x h1 h2 => ?_, hm', rfl⟩
        simp [Function.update_apply, h1, h2, hpr' x h1 h2]
    · rcases hR with rfl | ⟨rfl, rfl⟩
      · simp only [Cond.cost, Expr.cost]; omega
      · simp only [Cond.cost, Expr.cost]; omega
  · left
    refine ⟨by ngk_side [h60'], by ngk_side [h60'], by ngk_side [h60'], ⟨hpr', by simpa using h59', hm', rfl⟩, ?_⟩
    simp [hq, Cond.cost, Expr.cost]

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
# H2 / Q3, marg `run`, block `blocks`: the global context and its tag blocks

`MRQAll`: an `MRQBlk` for the whole range `[s₀, s₁)` (with `v0 = vp s₀`), the tag of every record, and
the bank facts for every tag `t < tags` (`base_t = bank + t·(cols·count)`).
`MRQAll.blk`: the `MRQBlk` of a sub-range `[s, e)` with the base of `tag s`.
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

theorem mrq_apR_mono {F : ℕ} {mem : ℕ → ℤ} {kt pw : Fin F → ℕ} {desc kp keys v v' vend vend' : ℕ}
    (h : MRQCpApR v vend mem kt pw desc kp keys) (h1 : v ≤ v') (h2 : vend' ≤ vend) :
    MRQCpApR v' vend' mem kt pw desc kp keys := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨?_, ?_, fun t ht f hc => ?_⟩
  · unfold MRQAp at a1 ⊢; omega
  · unfold MRQAp at a2 ⊢; omega
  · have := a3 t ht f hc; omega

/-- The global data of the blocks loop. `C` is an `MRQBlk` for the whole range `[C.s, C.e)`. -/
structure MRQAll (lim : Limits) (M0 : ℕ → ℤ) (live : Set ℤ) where
  C : MRQBlk lim M0 live
  bank : ℕ
  tags : ℕ
  tag : ℕ → ℕ
  hv0 : C.v0 = C.vp C.s
  htag : ∀ s', C.s ≤ s' → s' < C.e → M0 (C.grp+5*s') = (tag s' : ℤ) ∧
    ((C.grp+5*s' : ℕ) : ℤ) ∈ live ∧ tag s' < tags
  hmono : ∀ i j, C.s ≤ i → i ≤ j → j < C.e → tag i ≤ tag j
  hbase_le : ∀ t < tags, bank+t*(C.cols*C.count)+C.cols ≤ lim.space
  hbl : ∀ t < tags, ∀ r < C.count, ∀ cc < C.cols, bank+t*(C.cols*C.count)+cc+C.cols*r < C.v0
  hblive : ∀ t < tags, ∀ r < C.count, ∀ cc < C.cols,
    ((bank+t*(C.cols*C.count)+cc+C.cols*r : ℕ) : ℤ) ∈ live
  hbw : ∀ t < tags, ∀ cc < C.cols,
    ∑ r ∈ Finset.range C.count, |M0 (bank+t*(C.cols*C.count)+cc+C.cols*r)| ≤ lim.word

variable {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ}

theorem MRQAll.vmono (A : MRQAll lim M0 live) {i j : ℕ} (h1 : A.C.s ≤ i) (h2 : i ≤ j)
    (h3 : j ≤ A.C.e) : A.C.vp i ≤ A.C.vp j :=
  mrq_vp_mono A.C.hvp j (by omega) h3 i h1 h2

/-- The tag block `[s, e)` of the range. -/
def MRQAll.blk (A : MRQAll lim M0 live) (s e : ℕ) (h1 : A.C.s ≤ s) (h2 : s ≤ e) (h3 : e ≤ A.C.e)
    (ht : A.tag s < A.tags) : MRQBlk lim M0 live :=
  { A.C with
    s := s, e := e, base := A.bank + A.tag s * (A.C.cols*A.C.count)
    base_le := A.hbase_le _ ht
    bi_K := ⟨by
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      have := A.C.bi_K.1; omega, A.C.bi_K.2⟩
    bank_lt := fun r hr cc hcc => A.hbl _ ht r hr cc hcc
    bank_live := fun r hr cc hcc => A.hblive _ ht r hr cc hcc
    bank_w := fun cc hcc => A.hbw _ ht cc hcc
    hse := h2
    hv0 := by have := A.hv0; have := A.vmono (i := A.C.s) (j := s) le_rfl h1 (by omega); omega
    hvp := fun s' a b => A.C.hvp s' (by omega) (by omega)
    hvend := by
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      have := A.C.hvend; omega
    hgrp := by have := A.C.hgrp; omega
    hrec := fun s' a b => A.C.hrec s' (by omega) (by omega)
    hdk := fun s' a b => A.C.hdk s' (by omega) (by omega)
    HR := fun s' a b => A.C.HR s' (by omega) (by omega)
    AR := fun s' a b => mrq_apR_mono (A.C.AR s' (by omega) (by omega))
      (A.vmono le_rfl h1 (by omega)) (A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl)
    hslV := fun s' a b t ht' f hc => by
      have := A.C.hslV s' (by omega) (by omega) t ht' f hc
      have := A.vmono (i := e) (j := A.C.e) (by omega) h3 le_rfl
      omega
    hslK := fun s' a b => A.C.hslK s' (by omega) (by omega) }

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: the loop invariant and the time bound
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

variable {lim : Limits} {M0 : ℕ → ℤ} {live : Set ℤ}

/-- Memory cells that the blocks before position `i` do not touch (`dp`, buffers, values `[vp s₀, vp i)`). -/
def MRQAll.KBp (A : MRQAll lim M0 live) (i y : ℕ) : Prop :=
  (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) ∧ (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) ∧
    (y < A.C.vp A.C.s ∨ A.C.vp i ≤ y)

/-- The value `copy` writes at slot `t` of record `s'`, column `cc` (tag block of `s'`). -/
def MRQAll.Val (A : MRQAll lim M0 live) (s' cc t : ℕ) : ℤ :=
  mrqCVal M0 A.C.din A.C.um A.C.cat A.C.kt A.C.pw
    (fun i => mrqXk M0 A.C.bi A.C.count (A.bank+A.tag s'*(A.C.cols*A.C.count)+cc) A.C.cols
      (h2Q3MRad A.C.din i)) (A.C.desc s') (A.C.kp s') t

/-- The invariant of the blocks loop at position `i` (from the start state `σ0`, `r0`). -/
structure MRQInv (A : MRQAll lim M0 live) (σ0 : State) (r0 : Set ℤ) (i : ℕ) (σ : State)
    (r : Set ℤ) : Prop where
  lo : A.C.s ≤ i
  hi : i ≤ A.C.e
  regs : ∀ x, x ≠ 39 → x ≠ 56 → x ≠ 57 → x ≠ 58 → x ≠ 59 → x ≠ 60 → x ≠ 61 → x ≠ 62 → x ≠ 64 →
    (x < 63 ∨ 70 < x) → σ.loc x = σ0.loc x
  r56 : σ.loc 56 = i
  r57 : σ.loc 57 = ((A.C.vp i : ℕ) : ℤ)
  mem : ∀ y, A.KBp i y → σ0.mem y = σ.mem y
  live : r0 ⊆ r
  cells : ∀ s', A.C.s ≤ s' → s' < i → ∀ cc < A.C.cols, ∀ t < A.C.keys s',
    ((A.C.vp s'+t*A.C.cols+cc : ℕ) : ℤ) ∈ r ∧ σ.mem (A.C.vp s'+t*A.C.cols+cc) = A.Val s' cc t

/-- Per-record weight of the column time. -/
def MRQAll.w (A : MRQAll lim M0 live) (i : ℕ) : ℕ := 400*((A.C.keys i+1)*(A.C.F+1))+100
def MRQAll.u (A : MRQAll lim M0 live) (i : ℕ) : ℕ := A.C.cols*A.w i+90
def MRQAll.G (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ :=
  c6*(A.C.count+A.C.IN+1)+(40*A.C.F+20)+c8*((∑ f, A.C.cat f+A.C.F+1)*A.C.V+(A.C.F+1)^2)+200
/-- The per-block constant. -/
def MRQAll.K0 (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ := A.C.cols*(A.G c6 c8+20)+300
/-- The steps of the body of the blocks loop for the block starting at `i`. -/
def MRQAll.bT (A : MRQAll lim M0 live) (c6 c8 i : ℕ) : ℕ :=
  A.K0 c6 c8+∑ j ∈ Finset.Ico i (mrqEnd A.tag A.C.e i), A.u j
/-- **The steps of `h2q3mrBlocks`.** -/
def MRQAll.T (A : MRQAll lim M0 live) (c6 c8 : ℕ) : ℕ :=
  A.tags*(A.K0 c6 c8+10)+∑ j ∈ Finset.Ico A.C.s A.C.e, A.u j+60

theorem MRQAll.u_sum (A : MRQAll lim M0 live) (s e : ℕ) :
    ∑ j ∈ Finset.Ico s e, A.u j = A.C.cols*∑ j ∈ Finset.range (e-s), A.w (s+j) + 90*(e-s) := by
  rw [Finset.sum_Ico_eq_sum_range]
  unfold MRQAll.u
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

theorem MRQAll.tagT_eq (A : MRQAll lim M0 live) (c6 c8 : ℕ) {s e : ℕ} (h1 : A.C.s ≤ s)
    (h2 : s ≤ e) (h3 : e ≤ A.C.e) (ht : A.tag s < A.tags) :
    (A.blk s e h1 h2 h3 ht).tagT c6 c8 = A.C.cols*(A.G c6 c8+20)+
      A.C.cols*∑ j ∈ Finset.range (e-s), A.w (s+j)+50*(e-s)+100 := by
  unfold MRQBlk.tagT MRQBlk.colT MRQAll.blk MRQAll.G MRQAll.w
  simp only
  ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `run`, block `blocks`: one iteration of the loop (`mrq_blocks_body`)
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

/-- The body of the outer loop of `h2q3mrBlocks`. -/
def mrqBody (A : H2Q3MAddr) : Stmt :=
  .set 58 (M (v 17 +' k 5 *' v 56)) ;; .set 59 (v 56 +' k 1) ;; .set 60 (k 1) ;;
    mrqScan ;; h2q3mrTagblk A ;; .set 56 (v 59)

theorem h2q3mrBlocks_eq (A : H2Q3MAddr) : h2q3mrBlocks A =
    (.set 56 (v 1) ;; .set 57 (v 5) ;; .while (.lt (v 56) (v 2)) (mrqBody A)) := rfl

section

variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}

/-- The registers that `mrq_tagblk` needs, about the start state `σ0`. -/
structure MRQRegs0 (A : MRQAll lim M0 live) (σ0 : State) : Prop where
  g2 : σ0.loc 2 = ((A.C.e : ℕ) : ℤ)
  g11 : σ0.loc 11 = A.C.count
  g12 : σ0.loc 12 = A.C.cols
  g14 : σ0.loc 14 = A.bank
  g16 : σ0.loc 16 = A.C.F
  g17 : σ0.loc 17 = A.C.grp
  g28 : σ0.loc 28 = A.C.bi
  g29 : σ0.loc 29 = A.C.sm
  g31 : σ0.loc 31 = A.C.IN
  g35 : σ0.loc 35 = A.C.V
  g36 : σ0.loc 36 = A.C.a1
  g37 : σ0.loc 37 = A.C.a2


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
# H2 / Q3, marg `run`, inline block `blocks` (`h2q3mrBlocks`)

Pre (for the chain author). `M0` is the memory at the start of BLOCKS (e.g. `M0 := σ0.mem`; only the
cells outside `dp = [sm, sm+F)` and the buffers `[a1, a2+V)` have to agree, `hμ0`). Data: `A : MRQAll lim M0 live`
(`MargRunQBlocksCtx`): an `MRQBlk` `A.C` for the whole range `[s₀, s₁) = [A.C.s, A.C.e)` with
`A.C.v0 = vp s₀` (all of the static facts of `MRQBlk`, with `base` unused), the tag function `A.tag`
(`M0 (grp+5 s') = tag s'`, live, `tag s' < tags`, nondecreasing on `[s₀, s₁)`), and for every `t < tags`
the bank facts for `base_t = bank + t·(cols·count)` (`hbase_le`, `hbl : cells < v0`, `hblive`, `hbw`).
Registers of `σ0` (`MRQRegs0`): `2 = s₁, 11 count, 12 cols, 14 bank, 16 F, 17 grp, 28 bi, 29 sm,
31 IN, 35 V, 36 a₁, 37 a₂`, plus `1 = s₀`, `5 = vp s₀`. `live ⊆ r0`.
Post (`MRQInv A σ0 r0 s₁ σ' r'`): regs other than `39, 56..62, 64, 63..70` unchanged, `57 = vp s₁`,
memory unchanged outside `dp`, the buffers and `[vp s₀, vp s₁)` (`σ0.mem y = σ'.mem y` for `A.KBp s₁ y`),
`r0 ⊆ r'`, and for every record `s' ∈ [s₀, s₁)`, `cc < cols`, `t < keys s'` the cell
`vp s' + t·cols + cc` is live and holds `A.Val s' cc t` (= `mrqCVal M0 … (X of the tag block of s')`).
Steps: `A.T c6 c8 = tags·(K0+10) + Σ_{s₀ ≤ j < s₁} (cols·w j + 90) + 60`
(`w j = 400((keys j+1)(F+1))+100`, `K0 = cols·(G+20)+300`, `G` as in `MRQAll.G`).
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

variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}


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
# H2 / Q3, `policy`, Y2/Y3 helper `ppow(B, N)`: `B^N` by a counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `ppow(B, N)`: registers `2` accumulator, `3` counter. -/
def h2q3opx2PowBody : Stmt :=
  .set 2 (k 1) ;; Stmt.for 3 (v 1) (.set 2 (v 2 *' v 0)) ;; .set 0 (v 2)

theorem h2q3opx2_pow_meets {lim : Limits} {P : Program} {d p : ℕ} (hp : P[p]? = some h2q3opx2PowBody)
    (hS : Std lim) (B N : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hB : ((B^N : ℕ) : ℤ) ≤ lim.word)
    (hB1 : 1 ≤ B) (hBw : (B : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(B : ℤ),(N : ℤ)] μ r (14*N+40)
      (fun ret μ' r' => ret = ((B^N : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hw := hS.const_le
  have hle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hB
  refine IMeets.of_body hp ?_
  unfold h2q3opx2PowBody
  refine IEnds.setToThen 1 (gk (n := 1) (by push_cast; omega)) (rk _) (by simp [Expr.cost]) ?_
  refine IEnds.seq (12*N+6) (IEnds.for (i := 3) (hi := v 1)
    (Q := fun σ' r' => σ' = ⟨frame [(B : ℤ),(N : ℤ),((B^N : ℕ) : ℤ),(N : ℤ)], μ⟩ ∧ r ⊆ r')
    (fun j σ r' => σ = ⟨frame [(B : ℤ),(N : ℤ),((B^j : ℕ) : ℤ),(j : ℤ)], μ⟩ ∧ r ⊆ r') N 4 ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; omega)) ?_ (by simp [Expr.cost]; omega)
  · refine ⟨?_, subset_rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro j σ r' hj hl ⟨rfl, hr⟩
    have hj1 := hle (j+1) (by omega)
    refine IEnds.setTo (z := ((B^(j+1) : ℕ) : ℤ)) ?_ (rop (rv _) (rv _)) (by simp [Expr.cost]) ?_
    · have := gmul (lim := lim) (σ := ⟨frame [(B : ℤ),(N : ℤ),((B^j : ℕ) : ℤ),(j : ℤ)], μ⟩) (gv 2) (gv 0) (by
        simp [frame]; have := hj1; push_cast at this; rw [pow_succ] at this; exact this)
      simpa [frame, pow_succ] using this
    · refine ⟨by simp [frame, setLocal], ?_, hr⟩
      rw [update_frame_setLocal]
      simp [setLocal]
  · rintro σ r' hl ⟨rfl, hr⟩
    exact ⟨rfl, hr⟩
  · rintro j σ r' hj hl ⟨rfl, hr⟩
    exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
  · rintro σ' r' ⟨rfl, hr⟩
    refine IEnds.setTo (z := ((B^N : ℕ) : ℤ)) (by simpa [frame] using gv (lim := lim) (σ := ⟨frame [(B : ℤ),(N : ℤ),((B^N : ℕ) : ℤ),(N : ℤ)], μ⟩) 2) (rv _) (by simp [Expr.cost]; omega) ⟨by simp [frame, setLocal], rfl, hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y3: the layout, the slot predicates and the frame lemmas of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}

/-- The layout: header at `fr₀`, the literal tables, `polTab`, `entTab`, the scratch, the record. -/
def h2q3opx3Lt (o : H2Q3OPObj C x hp) : ℕ := o.fr₀+3
def h2q3opx3Pol (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Lt o+(h2Q3OPLits R).length
def h2q3opx3Ent (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Pol R o+o.T*o.NC*o.F*2
def h2q3opx3Ws (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Ent R o+o.T*o.NC
def h2q3opx3Rec (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) : ℕ :=
  h2q3opx3Ws R o+(o.F*(o.L+1)+4)

theorem h2q3opx3_rec_le (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) :
    h2q3opx3Rec R o+6 ≤ o.fr₀+h2Q3OPCells R o := by
  unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt h2Q3OPCells
  have : o.T*o.NC*(2*o.F+1) = o.T*o.NC*o.F*2+o.T*o.NC := by ring
  omega

/-- What one `(τ, code)` call leaves. -/
def H2Q3OPSlot (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab : ℕ) (τ : Fin o.T) (code : ℕ) : Prop :=
  oracleLightDenseSpan live (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
  oracleLightDenseSpan live (entTab+τ.val*o.NC+code) 1 ∧
  mem (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
  ∀ f : Fin o.F, Seg mem (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
    [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
      ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)]

/-- The slots below the linear index `k` are done. -/
def H2Q3OPDone (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab k : ℕ) : Prop :=
  ∀ (τ : Fin o.T) (code : ℕ), code < o.NC → τ.val*o.NC+code < k →
    H2Q3OPSlot R o mem live polTab entTab τ code

theorem h2q3opx3_done_zero (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (polTab entTab : ℕ) : H2Q3OPDone R o mem live polTab entTab 0 :=
  fun τ code _ h => absurd h (by omega)

theorem h2q3opx3_idx_unique {a b c d N : ℕ} (h : a*N+b = c*N+d) (hb : b < N) (hd : d < N) :
    a = c ∧ b = d := by
  have h1 : (a*N+b)/N = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
  have h2 : (c*N+d)/N = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]; simp
  have : a = c := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem h2q3opx3_rec_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} (o : H2Q3OPObj C x hp)
    (h : o.Rec Q ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q ps lim hn source plan b hb mem' live' := by
  obtain ⟨r1, r2, r3, r4⟩ := h
  exact ⟨r1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive r2, r3,
    h2q3s7c_base_frame r4 (fun z hz => hSame z (by omega)) hLive le_rfl⟩

/-- One more slot. -/
theorem h2q3opx3_done_step (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {polTab entTab ws : ℕ} (τ : Fin o.T) (j : ℕ) (hj : j < o.NC)
    (hF : 0 < o.F) (hpe : polTab+o.T*o.NC*o.F*2 ≤ ws) (hew : entTab+o.T*o.NC ≤ ws)
    (hep : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (h : H2Q3OPDone R o mem live polTab entTab (τ.val*o.NC+j))
    (hK : SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
      (y < polTab+(τ.val*o.NC+j)*o.F*2 ∨ polTab+(τ.val*o.NC+j+1)*o.F*2 ≤ y) ∧
      y ≠ entTab+τ.val*o.NC+j) mem mem')
    (hl : live ⊆ live') (hs : H2Q3OPSlot R o mem' live' polTab entTab τ j) :
    H2Q3OPDone R o mem' live' polTab entTab (τ.val*o.NC+j+1) := by
  intro τ' c hc hlt
  by_cases heq : τ'.val*o.NC+c = τ.val*o.NC+j
  · obtain ⟨h1, h2⟩ := h2q3opx3_idx_unique heq hc hj
    have : τ' = τ := Fin.ext h1
    subst this; subst h2
    exact hs
  · have hlt' : τ'.val*o.NC+c < τ.val*o.NC+j := by omega
    obtain ⟨s1, s2, s3, s4⟩ := h τ' c hc hlt'
    have hT : τ'.val*o.NC+c < o.T*o.NC := h2q3_idx_lt τ'.isLt hc
    have e1 : ((τ'.val*o.NC+c)*o.F+o.F)*2 ≤ ((τ.val*o.NC+j)*o.F)*2 := by
      have := Nat.mul_le_mul_right o.F (show τ'.val*o.NC+c+1 ≤ τ.val*o.NC+j by omega)
      nlinarith
    have e2 : (τ.val*o.NC+j+1) ≤ o.T*o.NC := h2q3_idx_lt τ.isLt hj
    have e3 : ((τ.val*o.NC+j)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
      have := Nat.mul_le_mul_right o.F e2
      nlinarith
    have e4 : (τ.val*o.NC+j+1)*o.F*2 = ((τ.val*o.NC+j)*o.F+o.F)*2 := by ring
    refine ⟨h2q3_dense_mono hl s1, h2q3_dense_mono hl s2, ?_, fun f => ?_⟩
    · rw [hK _ ⟨by omega, by omega, by omega⟩]; exact s3
    · have hf := f.isLt
      refine (s4 f).congr fun i hi => ?_
      simp at hi
      have : ((τ'.val*o.NC+c)*o.F+f.val)*2+2 ≤ ((τ'.val*o.NC+c)*o.F+o.F)*2 := by omega
      refine hK _ ⟨?_, ?_, ?_⟩ <;> omega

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
# H2 / Q3, `policy`, Y2/Y3: the cells of the record that the procedures read
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The reads of the record, the geometry header and the unit table. -/
theorem h2q3opx2_reads (o : H2Q3OPObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live) :
    ∃ geo unitTab : ℕ,
      mem (o.r₀+1) = o.rd ∧ mem (o.r₀+2) = o.cat ∧ mem (o.r₀+3) = o.sh ∧ mem (o.r₀+4) = o.pre ∧
      (∀ i < 5, ((o.r₀+i : ℕ) : ℤ) ∈ live) ∧
      mem (o.rd+3) = geo ∧ ((o.rd+3 : ℕ) : ℤ) ∈ live ∧ o.rd+4 ≤ o.r₀ ∧
      mem geo = o.F ∧ mem (geo+1) = o.T ∧ mem (geo+2) = o.L ∧ mem (geo+3) = o.nmax ∧
      mem (geo+6) = unitTab ∧ (∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ live) ∧ geo+7 ≤ o.r₀ ∧
      unitTab+o.T*o.F*(o.L+2) ≤ o.r₀ ∧
      (∀ (τ : Fin o.T) (f : Fin o.F), mem (unitTab+(τ.val*o.F+f.val)*(o.L+2)) =
        (((o.G.fam τ).U f).h : ℤ) ∧ ((unitTab+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) ∈ live) := by
  have hRec := h
  obtain ⟨hs, hd, hr5, hBase⟩ := h
  obtain ⟨hfr, hDic, hLn, -, -⟩ := hBase
  obtain ⟨-, hNat, -, -, -⟩ := hDic
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, g1, g2, g3, g4, -, -, g7, -, g9, -, g11, -, g13, g14⟩ := n7
  have hT : 0 < o.T := (h2q3opx_atoms o hRec).2.2.1
  have hL : L' = o.L := ((g4 ⟨0, hT⟩).1).symm.trans (hLn ⟨0, hT⟩).1
  have hN : nmax' = o.nmax := ((g4 ⟨0, hT⟩).2).symm.trans (hLn ⟨0, hT⟩).2
  subst hL hN
  have hget : ∀ (m : ℕ → ℤ) (a : ℕ) (l : List ℤ) (i : ℕ) (hi : i < l.length), Seg m a l → m (a+i) = l[i] :=
    fun m a l i hi h => h i hi
  refine ⟨geo, unitTab, hs 1 (by simp), hs 2 (by simp), hs 3 (by simp), hs 4 (by simp), fun i hi => ?_,
    n1 3 (by simp), n2 3 (by norm_num) (by norm_num), by omega, hget _ _ _ 0 (by simp) g1,
    hget _ _ _ 1 (by simp) g1, hget _ _ _ 2 (by simp) g1, hget _ _ _ 3 (by simp) g1,
    hget _ _ _ 6 (by simp) g1, fun i hi => ?_, by omega, by omega, fun τ f => ?_⟩
  · have := hd i (by omega) (by omega); simpa using this
  · have := g2 i (by omega) (by omega); simpa using this
  · have hlt : (τ.val*o.F+f.val)*(o.L+2) < o.T*o.F*(o.L+2) :=
      h2q3_idx_lt (h2q3_idx_lt τ.isLt f.isLt) (by omega : 0 < o.L+2)
    refine ⟨?_, ?_⟩
    · have := (hget _ _ _ 0 (by simp) (g7 τ f))
      simpa using this
    · have := g14 ((τ.val*o.F+f.val)*(o.L+2) : ℕ) (by positivity) (by exact_mod_cast hlt)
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
# H2 / Q3, `policy`, Y3: the reads of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Reads: `3 rd`, `4 cat`, `5 sh`, `6 pre`, `7 geo`, `8 F`, `9 T`, `10 L`, `11 nmax`, `12 B`,
`13 N`. -/
def h2q3opx3Rd : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 3)) ;;
  .set 6 (M (v 1 +' k 4)) ;; .set 7 (M (v 3 +' k 3)) ;; .set 8 (M (v 7)) ;;
  .set 9 (M (v 7 +' k 1)) ;; .set 10 (M (v 7 +' k 2)) ;; .set 11 (M (v 7 +' k 3)) ;;
  .set 12 (v 11 +' k 1) ;; .set 13 (v 8 *' (v 10 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Rd_run {σ : State} {r : Set ℤ} {r₀ rd cat sh pre geo F T L nmax : ℕ}
    (hS : Std lim) (h1 : σ.loc 1 = r₀)
    (a1 : σ.mem (r₀+1) = rd) (a2 : σ.mem (r₀+2) = cat) (a3 : σ.mem (r₀+3) = sh)
    (a4 : σ.mem (r₀+4) = pre) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r) (l2 : ((r₀+2 : ℕ) : ℤ) ∈ r)
    (l3 : ((r₀+3 : ℕ) : ℤ) ∈ r) (l4 : ((r₀+4 : ℕ) : ℤ) ∈ r)
    (b1 : σ.mem (rd+3) = geo) (m1 : ((rd+3 : ℕ) : ℤ) ∈ r)
    (c0 : σ.mem geo = F) (c1 : σ.mem (geo+1) = T) (c2 : σ.mem (geo+2) = L)
    (c3 : σ.mem (geo+3) = nmax) (n0 : (geo : ℤ) ∈ r) (n1 : ((geo+1 : ℕ) : ℤ) ∈ r)
    (n2 : ((geo+2 : ℕ) : ℤ) ∈ r) (n3 : ((geo+3 : ℕ) : ℤ) ∈ r)
    (hs1 : r₀+4 < lim.space) (hs2 : rd+3 < lim.space) (hs3 : geo+3 < lim.space)
    (hB : nmax+1 ≤ lim.space) (hF : 0 < F) (hN : F*(L+1) ≤ lim.space) :
    IEnds lim P d h2q3opx3Rd σ r 300 fun σ' r' =>
      (∀ x, x < 3 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = rd ∧
      σ'.loc 4 = cat ∧ σ'.loc 5 = sh ∧ σ'.loc 6 = pre ∧ σ'.loc 7 = geo ∧ σ'.loc 8 = F ∧
      σ'.loc 9 = T ∧ σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = ((nmax+1 : ℕ) : ℤ) ∧
      σ'.loc 13 = ((F*(L+1) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Rd
  have hNn : (0 : ℤ) ≤ ((F*(L+1) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hNn2 : (0 : ℤ) ≤ (F : ℤ)*((L : ℤ)+1) := by positivity
  have hL1 : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hNz : ((F*(L+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hw
  have hNz' : (F : ℤ)*((L : ℤ)+1) ≤ lim.word := by push_cast at hNz; exact hNz
  have hLz : (L : ℤ)+1 ≤ lim.word := le_trans (by exact_mod_cast hL1) hNz
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) h1]; exact a1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (cat : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (sh : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a3)
    (by ngk_side [h1]) (by ngk_side [h1, l3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pre : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact a4)
    (by ngk_side [h1]) (by ngk_side [h1, l4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact b1)
    (by ngk_side []) (by ngk_side [m1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact c0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c1)
    (by ngk_side []) (by ngk_side [n1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((nmax+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((F*(L+1) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side [hNz', hLz, hNn]) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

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
# H2 / Q3, `policy`, Y3: the layout and the header of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- Layout (`15 pol`, `16 lt`, `17 polTab`, `18 entTab`, `19 ws`, `20 rec`) and the header
`[NC, polTab, entTab]` at `pol`. -/
def h2q3opx3Lay (len : ℕ) : Stmt :=
  .set 15 (v 2) ;; .set 16 (v 2 +' k 3) ;; .set 17 (v 16 +' k len) ;;
  .set 18 (v 17 +' (((v 9 *' v 14) *' v 8) *' k 2)) ;; .set 19 (v 18 +' (v 9 *' v 14)) ;;
  .set 20 (v 19 +' (v 13 +' k 4)) ;;
  .store (v 15) (v 14) ;; .store (v 15 +' k 1) (v 17) ;; .store (v 15 +' k 2) (v 18)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Lay_run {σ : State} {r : Set ℤ} {fr₀ len T F N NC : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h8 : σ.loc 8 = F) (h9 : σ.loc 9 = T) (h13 : σ.loc 13 = N)
    (h14 : σ.loc 14 = NC)
    (hsp : fr₀+3+len+T*NC*F*2+T*NC+(N+4)+6 ≤ lim.space) (hlen : len ≤ lim.space) :
    IEnds lim P d (h2q3opx3Lay len) σ r 400 fun σ' r' =>
      (∀ x, (x < 15 ∨ 20 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 15 = fr₀ ∧ σ'.loc 16 = ((fr₀+3 : ℕ) : ℤ) ∧
      σ'.loc 17 = ((fr₀+3+len : ℕ) : ℤ) ∧ σ'.loc 18 = ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr₀+3+len+T*NC*F*2+T*NC : ℕ) : ℤ) ∧
      σ'.loc 20 = ((fr₀+3+len+T*NC*F*2+T*NC+(N+4) : ℕ) : ℤ) ∧
      σ'.mem = Function.update (Function.update (Function.update σ.mem fr₀ NC) (fr₀+1)
        ((fr₀+3+len : ℕ) : ℤ)) (fr₀+2) ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) ∧
      r' = insert ((fr₀+2 : ℕ) : ℤ) (insert ((fr₀+1 : ℕ) : ℤ) (insert (fr₀ : ℤ) r)) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Lay
  have c1 : T*NC ≤ lim.space := by omega
  have c2 : T*NC*F ≤ lim.space := by omega
  have c3 : T*NC*F*2 ≤ lim.space := by omega
  have b1 : (T:ℤ)*NC ≤ lim.word := le_trans (by exact_mod_cast c1) hw
  have b2 : (T:ℤ)*NC*F ≤ lim.word := le_trans (by exact_mod_cast c2) hw
  have b3 : (T:ℤ)*NC*F*2 ≤ lim.word := le_trans (by exact_mod_cast c3) hw
  have n1 : (0:ℤ) ≤ (T:ℤ)*NC := by positivity
  have n2 : (0:ℤ) ≤ (T:ℤ)*NC*F := by positivity
  have n3 : (0:ℤ) ≤ (T:ℤ)*NC*F*2 := by positivity
  have s1 : ((fr₀+3+len+T*NC*F*2+T*NC+(N+4)+6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkSetV (fr₀ : ℤ) (by simp [Expr.val, h2]) (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2])
    (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2])
    (by ngk_side [h2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h14])
    (by ngk_side [h2, h8, h9, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2+T*NC : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h14])
    (by ngk_side [h2, h8, h9, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((fr₀+3+len+T*NC*F*2+T*NC+(N+4) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h2, h8, h9, h13, h14])
    (by ngk_side [h2, h8, h9, h13, h14]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV fr₀ (NC : ℤ) (by simp [Expr.val, Function.update_apply]) (by simp [Expr.val, Function.update_apply, h14])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (fr₀+1) ((fr₀+3+len : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]) (by simp [Expr.val, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreLV (fr₀+2) ((fr₀+3+len+T*NC*F*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]) (by simp [Expr.val, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply]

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
# H2 / Q3, `policy`, Y3: the record of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The record `[rec+6, rd, cat, sh, pre, pol]` at `rec` (`20`), returned in `0`. -/
def h2q3opx3Fin : Stmt :=
  .store (v 20) (v 20 +' k 6) ;; .store (v 20 +' k 1) (v 3) ;; .store (v 20 +' k 2) (v 4) ;;
  .store (v 20 +' k 3) (v 5) ;; .store (v 20 +' k 4) (v 6) ;; .store (v 20 +' k 5) (v 15) ;;
  .set 0 (v 20)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3Fin_run {σ : State} {r : Set ℤ} {rc rd cat sh pre pol : ℕ} (hS : Std lim)
    (h20 : σ.loc 20 = rc) (h3 : σ.loc 3 = rd) (h4 : σ.loc 4 = cat) (h5 : σ.loc 5 = sh)
    (h6 : σ.loc 6 = pre) (h15 : σ.loc 15 = pol) (hsp : rc+6 ≤ lim.space) :
    IEnds lim P d h2q3opx3Fin σ r 200 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+6 ≤ y) → σ'.mem y = σ.mem y) ∧
      Seg σ'.mem rc [((rc+6 : ℕ) : ℤ),(rd : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(pol : ℤ)] ∧
      r ⊆ r' ∧ ∀ i < 6, ((rc+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx3Fin
  have s1 : ((rc+6 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkStoreV rc ((rc+6 : ℕ) : ℤ) (by simp [Expr.val, h20]) (by simp [Expr.val, Op.eval, h20])
    (by ngk_side [h20]) (by ngk_side [h20]) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+1) (rd : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h3])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+2) (cat : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h4])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+3) (sh : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h5])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+4) (pre : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h6])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkStoreV (rc+5) (pol : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h20]) (by simp [Expr.val, Function.update_apply, h15])
    (by ngk_side [h20]) (by ngk_side []) (by omega) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by simp [Expr.val, Function.update_apply, h20]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨by simp, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have hi6 : i < 6 := by simpa using hi
    interval_cases i <;> simp [Function.update_apply]
  · intro z hz
    simp only [Set.mem_insert_iff]
    tauto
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
# H2 / Q3, `policy`, Y3: the postcondition from the slots, the header and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- All the slots are dense. -/
theorem h2q3opx3_dense_pol (o : H2Q3OPObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ} {polTab entTab : ℕ}
    (hF : 0 < o.F) (hNC : 0 < o.NC) (h : H2Q3OPDone R o mem live polTab entTab (o.T*o.NC)) :
    oracleLightDenseSpan live polTab (o.T*o.NC*o.F*2) ∧ oracleLightDenseSpan live entTab (o.T*o.NC) := by
  have hslot : ∀ q, q < o.T*o.NC → ∃ τ : Fin o.T, ∃ code, code < o.NC ∧ q = τ.val*o.NC+code := by
    intro q hq
    refine ⟨⟨q/o.NC, (Nat.div_lt_iff_lt_mul hNC).mpr hq⟩, q%o.NC, Nat.mod_lt _ hNC, ?_⟩
    simp only
    rw [Nat.mul_comm]; exact (Nat.div_add_mod q o.NC).symm
  constructor
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < o.T*o.NC*o.F*2 := by exact_mod_cast hi
    have hF2 : 0 < o.F*2 := by omega
    have hq : n/(o.F*2) < o.T*o.NC := by
      rw [Nat.div_lt_iff_lt_mul hF2]; nlinarith
    obtain ⟨τ, code, hc, hq'⟩ := hslot _ hq
    have h1 := (h τ code hc (by omega)).1
    have e := Nat.div_add_mod n (o.F*2)
    have hm := Nat.mod_lt n hF2
    have h2 := h1 ((n%(o.F*2) : ℕ) : ℤ) (by positivity) (by push_cast; exact_mod_cast hm)
    have key : (τ.val*o.NC+code)*o.F*2 + n%(o.F*2) = n := by
      rw [← hq']; nlinarith [e]
    have key' : (((τ.val*o.NC+code)*o.F*2 + n%(o.F*2) : ℕ) : ℤ) = n := by exact_mod_cast key
    push_cast at key'
    have : (polTab : ℤ) + n = polTab + (τ.val*o.NC+code)*o.F*2 + ((n%(o.F*2) : ℕ) : ℤ) := by
      push_cast; linarith
    rw [this]; exact h2
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n < o.T*o.NC := by exact_mod_cast hi
    obtain ⟨τ, code, hc, hq'⟩ := hslot _ hn
    have h1 := (h τ code hc (by omega)).2.1 0 (le_refl _) (by norm_num)
    have : (entTab : ℤ) + n = entTab + (τ.val : ℤ)*o.NC+code + 0 := by
      push_cast [hq']; ring
    rw [this]; exact h1

variable {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}

/-- The postcondition of the stage. -/
theorem h2q3opx3_post (o : H2Q3OPObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {polTab entTab rc : ℕ} (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live')
    (hhdr : Seg mem' o.fr₀ [(o.NC : ℤ),(polTab : ℤ),(entTab : ℤ)])
    (hhl : oracleLightDenseSpan live' o.fr₀ 3) (hlay1 : o.fr₀+3 ≤ polTab)
    (hlay2 : polTab+o.T*o.NC*o.F*2 ≤ entTab) (hlay3 : entTab+o.T*o.NC ≤ rc)
    (hDone : H2Q3OPDone R o mem' live' polTab entTab (o.T*o.NC))
    (hrec : Seg mem' rc [((rc+6 : ℕ) : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),(o.fr₀ : ℤ)])
    (hrl : oracleLightDenseSpan live' rc 6) :
    H2Q3OPPost C Q ps R lim hn source plan b hb o mem' live' rc (rc+6) := by
  obtain ⟨hF, -, hT, -, -, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  obtain ⟨hd1, hd2⟩ := h2q3opx3_dense_pol (R := R) o hF hNC hDone
  obtain ⟨-, -, hr5, hBase⟩ := hRec
  have hr₀ : o.r₀ ≤ o.fr₀ := by omega
  refine ⟨o.fr₀, hrec, hrl, le_rfl, ?_, polTab, entTab, hhdr, hhl, by omega, ?_, by omega,
    hd1, by omega, hd2, ?_⟩
  · exact h2q3s7c_base_frame hBase (fun z hz => hSame z (by omega)) hLive (by omega)
  · intro τ
    have hL := hBase.2.2.1 τ
    unfold h2Q3NC H2Q3OPObj.NC
    rw [hL.1, hL.2]
  · intro τ c hv
    have hL := hBase.2.2.1 τ
    have hcode : h2Q3ClsCode (o.G.fam τ) c < o.NC := by
      have := h2q3s7c_clsCode_lt (o.G.fam τ) c
      unfold H2Q3OPObj.NC; rw [hL.1, hL.2] at this; exact this
    have hs := hDone τ _ hcode (h2q3_idx_lt τ.isLt hcode)
    unfold H2Q3OPSlot at hs
    rw [h2Q3S_clsOf_code_done] at hs
    exact ⟨hs.2.2.1, hs.2.2.2⟩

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
# H2 / Q3, `policy`, Y2/Y3: the word bound gives the sizes the procedures use
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3opx3_word_nc (o : H2Q3OPObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    o.NC*(o.NC+1) ≤ h2Q3OPWord R x hp ∧ o.NC*(o.nmax+1) ≤ h2Q3OPWord R x hp ∧
    o.T*o.NC*(o.NC+1) ≤ h2Q3OPWord R x hp := by
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have h1 : (x.n+h2QSites x hp+2)^2 ≤ h2Q3OPWord R x hp := by
    unfold h2Q3OPWord
    have : 1 ≤ h2Q3OPS R+R.Gr+2 := by omega
    nlinarith [Nat.zero_le (((h2Q3OPLits R).map Int.natAbs).sum), Nat.zero_le (R.dflt.1.val+R.dflt.2.val),
      Nat.zero_le ((x.n+h2QSites x hp+2)^2)]
  have hNC : o.NC ≤ x.n+h2QSites x hp+1 := le_trans (Nat.le_mul_of_pos_left _ hT) hcap
  have h2 : (o.NC+1)*(o.NC+1) ≤ (x.n+h2QSites x hp+2)^2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le o.NC, Nat.zero_le o.T]

theorem h2q3opx3_word_lits (o : H2Q3OPObj C x hp) :
    ∀ v ∈ h2Q3OPLits R, v.natAbs ≤ h2Q3OPWord R x hp := by
  intro v hv
  unfold h2Q3OPWord
  have : v.natAbs ≤ ((h2Q3OPLits R).map Int.natAbs).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)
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
# H2 / Q3, `policy`, Y3: the inner loop `prow` over the class codes of one partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `prow(r₀, lt, polTab, entTab, τ, ws, NC)`: `pcls` for every code `< NC` (counter `7`, result `8`). -/
def h2q3opx3ProwBody (A : H2Q3OPAddr) : Stmt :=
  Stmt.for 7 (v 6) (.call A.pcls [v 0, v 1, v 2, v 3, v 4, v 7, v 5] 8)

theorem h2q3opx3_frame_ge (l : List ℤ) (x : ℕ) (h : l.length ≤ x) : frame l x = 0 := by
  unfold frame
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- The cells that the slots, the scratch and the record leave alone. -/
def h2q3opx3Prot (polTab entTab ws pe tnc wend : ℕ) (y : ℕ) : Prop :=
  y < polTab ∨ (pe ≤ y ∧ y < entTab) ∨ (entTab+tnc ≤ y ∧ y < ws) ∨ wend ≤ y

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem h2q3opx3_prow_meets (A : H2Q3OPAddr) {c2 pr : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hP : P[pr]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (lt polTab entTab ws : ℕ) (τ : Fin o.T)
    (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab) (hfp : o.fr₀ ≤ polTab)
    (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab) (hew : entTab+o.T*o.NC ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (hNC : 0 < o.NC)
    (hdone : H2Q3OPDone R o mem live polTab entTab (τ.val*o.NC))
    (hNw : (o.NC : ℤ) ≤ lim.word) :
    IMeets lim P pr d [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(ws : ℤ),(o.NC : ℤ)]
      mem live (o.NC*(c2*h2Q3OPClsW o R.Gr+20)+10)
      (fun _ μ' r' => H2Q3OPDone R o μ' r' polTab entTab (τ.val*o.NC+o.NC) ∧ live ⊆ r' ∧
        ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
          (ws+o.F*(o.L+1)+4) y → μ' y = mem y) := by
  refine IMeets.of_body hP ?_
  unfold h2q3opx3ProwBody
  have hF0 : 0 < o.F := (h2q3opx_atoms o hRec).1
  have hw0 := hS.const_le
  have hspw := hS.space_le
  have hKP : ∀ j, j < o.NC → ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
      (ws+o.F*(o.L+1)+4) y → ((y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
      (y < polTab+(τ.val*o.NC+j)*o.F*2 ∨ polTab+(τ.val*o.NC+j+1)*o.F*2 ≤ y) ∧
      y ≠ entTab+τ.val*o.NC+j) := by
    intro j hj y hy
    have e2 : (τ.val*o.NC+j+1) ≤ o.T*o.NC := h2q3_idx_lt τ.isLt hj
    have e3 : (τ.val*o.NC+j+1)*o.F*2 ≤ o.T*o.NC*o.F*2 := by
      have := Nat.mul_le_mul_right (o.F*2) e2
      nlinarith
    have e5 : τ.val*o.NC+j < o.T*o.NC := by omega
    unfold h2q3opx3Prot at hy
    refine ⟨by omega, by omega, by omega⟩
  refine IEnds.for (i := 7) (hi := v 6)
    (fun j σ r' => (∀ x, x ≠ 8 → σ.loc x = frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),
        (τ.val : ℤ),(ws : ℤ),(o.NC : ℤ),(j : ℤ)] x) ∧
      H2Q3OPDone R o σ.mem r' polTab entTab (τ.val*o.NC+j) ∧ live ⊆ r' ∧
      ∀ y, h2q3opx3Prot polTab entTab ws (polTab+o.T*o.NC*o.F*2) (o.T*o.NC)
        (ws+o.F*(o.L+1)+4) y → σ.mem y = mem y) o.NC (c2*h2Q3OPClsW o R.Gr+9) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨fun x hx => ?_, by simpa using hdone, subset_rfl, fun y _ => rfl⟩
    rw [update_frame_setLocal]
    simp [setLocal]
  · rintro j σ r' hj hl ⟨h1, h2, h3, h4⟩
    have hprot : ∀ y, y < polTab → σ.mem y = mem y := fun y hy => h4 y (Or.inl hy)
    have hRec' : o.Rec Q ps lim hn source plan b hb σ.mem r' :=
      h2q3opx3_rec_frame o hRec (fun z hz => hprot z (by omega)) h3
    have hlits' : Seg σ.mem lt (h2Q3OPLits R) := hlits.congr fun i hi => hprot _ (by omega)
    have hcall := hcls lim (d+1) o hn source plan b hb σ.mem r' lt polTab entTab ws τ j hRec' hlits'
      (h2q3_dense_mono h3 hld) hj hfl hfp (by omega) (by omega) hlp (by omega) hew (by omega) hpe hsp hS (by omega) hw
    refine IEnds.call (args := [v 0, v 1, v 2, v 3, v 4, v 7, v 5]) (vals := [(o.r₀ : ℤ),(lt : ℤ),
      (polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(j : ℤ),(ws : ℤ)]) hcall (fun e he => ?_) ?_
      (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val, h1 0 (by omega), h1 1 (by omega), h1 2 (by omega), h1 3 (by omega),
        h1 4 (by omega), h1 5 (by omega), hl, frame]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r'' ⟨hK, hlv, s1, s2, s3, s4⟩
      refine ⟨by simp [Function.update_apply, hl], fun x hx => ?_, ?_, h3.trans hlv, fun y hy => ?_⟩
      · by_cases h7 : x = 7
        · subst h7; simp [frame]
        · simp only [Function.update_apply, if_neg h7, if_neg hx]
          rw [h1 x hx]
          rcases Nat.lt_or_ge x 8 with hlt | hge
          · interval_cases x <;> simp [frame] at h7 ⊢
          · rw [h2q3opx3_frame_ge _ x (by simp; omega), h2q3opx3_frame_ge _ x (by simp; omega)]
      · exact h2q3opx3_done_step R o τ j hj hF0 (by omega) hew hpe h2 hK hlv ⟨s1, s2, s3, s4⟩
      · show μ' y = mem y
        rw [hK y (hKP j hj y hy)]; exact h4 y hy
  · rintro σ r' hl ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa using h2, h3, h4⟩
  · rintro j σ r' hj hl ⟨h1, h2, h3, h4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, h1 6 (by omega), frame]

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
# H2 / Q3, `policy`, Y3: the prefix of the driver (reads, `ppow`, layout, `plits`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The driver body. -/
def h2q3opx3Body (A : H2Q3OPAddr) (len : ℕ) : Stmt :=
  h2q3opx3Rd ;; .call (A.driver+1) [v 12, v 13] 14 ;; h2q3opx3Lay len ;; .call A.lits [v 16] 21 ;;
  Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
  h2q3opx3Fin

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The state entering the loop. -/
structure H2Q3OPMid (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (σ : State) (r' : Set ℤ) : Prop where
  l1 : σ.loc 1 = o.r₀
  l3 : σ.loc 3 = o.rd
  l4 : σ.loc 4 = o.cat
  l5 : σ.loc 5 = o.sh
  l6 : σ.loc 6 = o.pre
  l9 : σ.loc 9 = o.T
  l14 : σ.loc 14 = o.NC
  l15 : σ.loc 15 = o.fr₀
  l16 : σ.loc 16 = h2q3opx3Lt o
  l17 : σ.loc 17 = h2q3opx3Pol R o
  l18 : σ.loc 18 = h2q3opx3Ent R o
  l19 : σ.loc 19 = h2q3opx3Ws R o
  l20 : σ.loc 20 = h2q3opx3Rec R o
  below : ∀ z < o.fr₀, σ.mem z = mem z
  hdr : Seg σ.mem o.fr₀ [(o.NC : ℤ),(h2q3opx3Pol R o : ℤ),(h2q3opx3Ent R o : ℤ)]
  hdrl : oracleLightDenseSpan r' o.fr₀ 3
  lits : Seg σ.mem (h2q3opx3Lt o) (h2Q3OPLits R)
  litsl : oracleLightDenseSpan r' (h2q3opx3Lt o) (h2Q3OPLits R).length
  sub : live ⊆ r'
  keep : ∀ y, h2q3opx3Pol R o ≤ y → σ.mem y = mem y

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
# H2 / Q3, `policy`, Y3: the prefix of the driver, proof
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem h2q3opx3_pre {A : H2Q3OPAddr} {c1 : ℕ} (hlits : H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P)
    (hpow : P[A.driver+1]? = some h2q3opx2PowBody) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) {REST : Stmt} {T5 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ (σ : State) (r' : Set ℤ), H2Q3OPMid R o mem live σ r' →
      IEnds lim P d REST σ r' T5 Qf) :
    IEnds lim P d (h2q3opx3Rd ;; .call (A.driver+1) [v 12, v 13] 14 ;; h2q3opx3Lay (h2Q3OPLits R).length ;;
      .call A.lits [v 16] 21 ;; REST) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (c1*((h2Q3OPLits R).length+1)+14*(o.F*(o.L+1))+1200+T5) Qf := by
  obtain ⟨hF, -, hT, -, hcap, hpow', -⟩ := h2q3opx_atoms o hRec
  obtain ⟨geo, ut, a1, a2, a3, a4, al, b1, bl, b2, c0, c1', c2, c3, c6, cl, c7, c8, hU⟩ :=
    h2q3opx2_reads o hRec
  have hNC : 0 < o.NC := by omega
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hcells := h2q3opx3_rec_le R o
  have hC := hsp
  unfold h2Q3OPCells at hC
  have hwd : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hsw := hS.space_le
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hsw
  have hr5 := hRec.2.2.1
  have hTN : o.NC ≤ o.T*o.NC := Nat.le_mul_of_pos_left _ hT
  have hTN2 : o.T*o.NC ≤ o.T*o.NC*(2*o.F+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hNCsp : o.NC ≤ lim.space := by omega
  have hnm : o.nmax+1 ≤ lim.space := by omega
  -- reads
  refine IEnds.seq 300 (h2q3opx3Rd_run (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩) (r := live) hS (by simp [frame]) a1 a2 a3 a4
    (al 1 (by norm_num)) (al 2 (by norm_num)) (al 3 (by norm_num)) (al 4 (by norm_num)) b1 bl c0 c1' c2 c3
    (by simpa using cl 0 (by norm_num)) (cl 1 (by norm_num)) (cl 2 (by norm_num)) (cl 3 (by norm_num))
    (by omega) (by omega) (by omega) hnm hF (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨hl012, hm1, rfl, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13⟩
  have hNCw : (o.NC : ℤ) ≤ lim.word := hwd _ (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) w1)
  have hBw : ((o.nmax+1 : ℕ) : ℤ) ≤ lim.word := hspz _ hnm
  have hNw : ((o.F*(o.L+1) : ℕ) : ℤ) ≤ lim.word := hspz _ (by omega)
  have hpm := h2q3opx2_pow_meets (lim := lim) (P := P) (d := d+1) hpow hS (o.nmax+1) (o.F*(o.L+1))
    σ1.mem r1 (by exact_mod_cast hNCw) (by omega) hBw hNw
  refine IEnds.seq (14*(o.F*(o.L+1))+40+2+2) (IEnds.call (args := [v 12, v 13])
    (vals := [((o.nmax+1 : ℕ) : ℤ),((o.F*(o.L+1) : ℕ) : ℤ)]) (T' := 14*(o.F*(o.L+1))+40)
    (R := fun ret μ' r' => ret = ((o.nmax+1)^(o.F*(o.L+1)) : ℕ) ∧ μ' = σ1.mem ∧ r1 ⊆ r')
    (Q := fun σ' r' => σ' = ⟨Function.update σ1.loc 14 (o.NC : ℤ), σ1.mem⟩ ∧ r1 ⊆ r') hpm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' ⟨h1, h2, h3⟩ => ⟨by rw [h1, h2]; rfl, h3⟩)) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  · simp [Expr.val, l12, l13]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  rintro σ2 r2 ⟨rfl, hr2⟩
  have e : o.T*o.NC*(2*o.F+1) = o.T*o.NC*o.F*2+o.T*o.NC := by ring
  have hlay := h2q3opx3Lay_run (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ1.loc 14 (o.NC : ℤ), σ1.mem⟩) (r := r2) (fr₀ := o.fr₀)
    (len := (h2Q3OPLits R).length) (T := o.T) (F := o.F) (N := o.F*(o.L+1)) (NC := o.NC) hS
    (by simp [Function.update_apply, hl012 2 (by norm_num), frame]) (by simp [Function.update_apply, l8])
    (by simp [Function.update_apply, l9]) (by simp [Function.update_apply, l13])
    (by simp [Function.update_apply]) (by omega) (by omega)
  refine IEnds.seq 400 hlay ?_ (by omega)
  rintro σ3 r3 ⟨k1, k15, k16, k17, k18, k19, k20, kmem, krl⟩
  have g : ∀ x, x < 15 → x ≠ 14 → σ3.loc x = σ1.loc x := by
    intro x hx hx14; rw [k1 x (Or.inl hx)]; simp [Function.update_apply, hx14]
  have hlm := hlits lim (d+1) σ3.mem r3 (o.fr₀+3) (by omega) hS (by omega)
    (fun v hv => hwd _ (h2q3opx3_word_lits o v hv))
  refine IEnds.seq (c1*((h2Q3OPLits R).length+1)+3) (IEnds.call (args := [v 16])
    (vals := [((o.fr₀+3 : ℕ) : ℤ)]) (T' := c1*((h2Q3OPLits R).length+1))
    (R := fun _ μ' r' => SameOutside σ3.mem μ' (o.fr₀+3) (h2Q3OPLits R).length ∧ r3 ⊆ r' ∧
      oracleLightDenseSpan r' (o.fr₀+3) (h2Q3OPLits R).length ∧ Seg μ' (o.fr₀+3) (h2Q3OPLits R))
    (Q := fun σ' r' => ∃ ret μ', (SameOutside σ3.mem μ' (o.fr₀+3) (h2Q3OPLits R).length ∧ r3 ⊆ r' ∧
      oracleLightDenseSpan r' (o.fr₀+3) (h2Q3OPLits R).length ∧ Seg μ' (o.fr₀+3) (h2Q3OPLits R)) ∧
      σ' = ⟨Function.update σ3.loc 21 ret, μ'⟩) hlm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' h => ⟨ret, μ', h, rfl⟩)) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl <;> trivial
  · simp [Expr.val, k16]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl <;> trivial
  rintro σ4 r4 ⟨ret, μ', ⟨hsame, hr34, hdl, hseg⟩, rfl⟩
  refine (hrest _ _ ?_).mono (by omega) (fun _ _ h => h)
  have hloc : ∀ x, x ≠ 21 → (⟨Function.update σ3.loc 21 ret, μ'⟩ : State).loc x = σ3.loc x := by
    intro x hx; simp [Function.update_apply, hx]
  have hm1' : σ1.mem = mem := by rw [hm1]
  have hbel : ∀ z, z < o.fr₀ → μ' z = mem z := by
    intro z hz
    rw [hsame z (Or.inl (by omega)), kmem]
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact congrFun hm1 z
  have hhd : ∀ i, i < 3 → μ' (o.fr₀+i) = σ3.mem (o.fr₀+i) := fun i hi =>
    hsame _ (Or.inl (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbel, ?_, ?_, hseg, hdl, ?_, ?_⟩
  · rw [hloc 1 (by omega), g 1 (by omega) (by omega), hl012 1 (by omega)]; simp [frame]
  · rw [hloc 3 (by omega), g 3 (by omega) (by omega)]; exact l3
  · rw [hloc 4 (by omega), g 4 (by omega) (by omega)]; exact l4
  · rw [hloc 5 (by omega), g 5 (by omega) (by omega)]; exact l5
  · rw [hloc 6 (by omega), g 6 (by omega) (by omega)]; exact l6
  · rw [hloc 9 (by omega), g 9 (by omega) (by omega)]; exact l9
  · rw [hloc 14 (by omega), k1 14 (by omega)]; simp
  · rw [hloc 15 (by omega)]; exact k15
  · rw [hloc 16 (by omega)]; simpa [h2q3opx3Lt] using k16
  · rw [hloc 17 (by omega)]; simpa [h2q3opx3Pol, h2q3opx3Lt] using k17
  · rw [hloc 18 (by omega)]; simpa [h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt] using k18
  · rw [hloc 19 (by omega)]; simpa [h2q3opx3Ws, h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt] using k19
  · rw [hloc 20 (by omega)]; simp only [h2q3opx3Rec, h2q3opx3Ws, h2q3opx3Ent, h2q3opx3Pol, h2q3opx3Lt]; simpa using k20
  · intro i hi
    have hi3 : i < 3 := by simpa using hi
    show μ' (o.fr₀+i) = _
    rw [hhd i hi3, kmem]
    interval_cases i <;> simp [Function.update_apply, h2q3opx3Pol, h2q3opx3Ent, h2q3opx3Lt] <;> rfl
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn3 : n < 3 := by exact_mod_cast hi
    apply hr34
    rw [krl]
    interval_cases n <;> simp
  · intro z hz
    apply hr34
    rw [krl]
    simp [hr2 hz]
  · intro y hy
    unfold h2q3opx3Pol h2q3opx3Lt at hy
    show μ' y = _
    rw [hsame y (Or.inr hy), kmem]
    simp only [Function.update_apply]
    split_ifs <;> first | omega | exact congrFun hm1 y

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
# H2 / Q3, `policy`, Y3: the loop over the partitions and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The loop over `τ`: `prow` for every partition. -/
theorem h2q3opx3_loop {A : H2Q3OPAddr} {c2 : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hprow : P[A.driver+2]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (σ : State) (r' : Set ℤ)
    (hmid : H2Q3OPMid R o mem live σ r') :
    IEnds lim P d (Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23))
      σ r' (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+10)
      fun σ' r'' => (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        H2Q3OPDone R o σ'.mem r'' (h2q3opx3Pol R o) (h2q3opx3Ent R o) (o.T*o.NC) ∧ r' ⊆ r'' ∧
        ∀ y, h2q3opx3Prot (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o)
          (h2q3opx3Pol R o+o.T*o.NC*o.F*2) (o.T*o.NC) (h2q3opx3Ws R o+o.F*(o.L+1)+4) y →
          σ'.mem y = σ.mem y := by
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  have hcells := h2q3opx3_rec_le R o
  have hsw := hS.space_le
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hNw : (o.NC : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by nlinarith [w1] : o.NC ≤ h2Q3OPWord R x hp)) hw
  have hrec6 : h2q3opx3Ws R o+o.F*(o.L+1)+4 ≤ lim.space := by
    unfold h2q3opx3Rec at hcells; omega
  have hTW : o.T ≤ h2Q3OPWord R x hp :=
    le_trans (le_trans (Nat.le_mul_of_pos_right _ hNC) (Nat.le_mul_of_pos_right _ (by omega))) w3
  refine IEnds.for (i := 22) (hi := v 9)
    (fun j σ' r'' => (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.loc 22 = j ∧
      H2Q3OPDone R o σ'.mem r'' (h2q3opx3Pol R o) (h2q3opx3Ent R o) (j*o.NC) ∧ r' ⊆ r'' ∧
      ∀ y, h2q3opx3Prot (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o)
        (h2q3opx3Pol R o+o.T*o.NC*o.F*2) (o.T*o.NC) (h2q3opx3Ws R o+o.F*(o.L+1)+4) y →
        σ'.mem y = σ.mem y) o.T (o.NC*(c2*h2Q3OPClsW o R.Gr+20)+19) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h22 h23 => by simp [Function.update_apply, h22], by simp, by simpa using h2q3opx3_done_zero R o σ.mem r' _ _, subset_rfl, fun y _ => rfl⟩
  · rintro j σ' r'' hj hl ⟨h1, h22, h3, h4, h5⟩
    have hbel : ∀ z, z < o.fr₀ → σ'.mem z = mem z := fun z hz =>
      (h5 z (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))).trans (hmid.below z hz)
    have hRec' : o.Rec Q ps lim hn source plan b hb σ'.mem r'' :=
      h2q3opx3_rec_frame o hRec hbel (hmid.sub.trans h4)
    have hlits' : Seg σ'.mem (h2q3opx3Lt o) (h2Q3OPLits R) := hmid.lits.congr fun i hi =>
      h5 _ (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))
    have hld := h2q3_dense_mono h4 hmid.litsl
    have hpm := h2q3opx3_prow_meets (d := d+1) A hcls hprow o hn source plan b hb σ'.mem r''
      (h2q3opx3Lt o) (h2q3opx3Pol R o) (h2q3opx3Ent R o) (h2q3opx3Ws R o) ⟨j, hj⟩ hRec' hlits' hld
      (by unfold h2q3opx3Lt; omega) (by unfold h2q3opx3Pol; omega) (by unfold h2q3opx3Pol h2q3opx3Lt; omega)
      (by unfold h2q3opx3Ent; omega) (by unfold h2q3opx3Ws; omega) hrec6 hS (by omega) hw hNC h3 hNw
    refine IEnds.call (args := [v 1, v 16, v 17, v 18, v 22, v 19, v 14])
      (vals := [(o.r₀ : ℤ),(h2q3opx3Lt o : ℤ),(h2q3opx3Pol R o : ℤ),(h2q3opx3Ent R o : ℤ),(j : ℤ),
        (h2q3opx3Ws R o : ℤ),(o.NC : ℤ)]) hpm (fun e he => ?_) ?_ (fun e he => ?_) (by omega)
      (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · have e1 := h1 1 (by omega) (by omega)
      have e16 := h1 16 (by omega) (by omega)
      have e17 := h1 17 (by omega) (by omega)
      have e18 := h1 18 (by omega) (by omega)
      have e19 := h1 19 (by omega) (by omega)
      have e14 := h1 14 (by omega) (by omega)
      simp [Expr.val, e1, e16, e17, e18, e19, e14, h22, hmid.l1, hmid.l16, hmid.l17, hmid.l18,
        hmid.l19, hmid.l14]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r''' ⟨hdn, hl3, hpr⟩
      refine ⟨by simpa [Function.update_apply] using h22, fun x h22' h23' => ?_, by simp, ?_, h4.trans hl3, fun y hy => ?_⟩
      · simp [Function.update_apply, h22', h23']
        exact h1 x h22' h23'
      · show H2Q3OPDone R o μ' r''' _ _ _
        have e : (j+1)*o.NC = j*o.NC+o.NC := by ring
        rw [e]; exact hdn
      · show μ' y = _
        rw [hpr y hy]; exact h5 y hy
  · rintro σ' r'' hl ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, by simpa using h3, h4, h5⟩
  · rintro j σ' r'' hj hl ⟨h1, h2, h3, h4, h5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, h1 9 (by omega) (by omega), hmid.l9]
  · exact le_trans (by exact_mod_cast (hTW)) hw
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, `policy`, Y3: the loop followed by the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}
  {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The result of the driver. -/
def H2Q3OPFinal (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (R : H2Q3OPRule C F₀ L₀)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (σ : State) (r : Set ℤ) : Prop :=
  ∃ rc : ℕ, σ.loc 0 = rc ∧ o.fr₀ ≤ rc ∧ rc+6 ≤ o.fr₀+h2Q3OPCells R o ∧
    σ.mem rc = ((rc+6 : ℕ) : ℤ) ∧ (rc : ℤ) ∈ r ∧ (∀ z < o.fr₀, σ.mem z = mem z) ∧
    H2Q3OPPost C Q ps R lim hn source plan b hb o σ.mem r rc (rc+6)

theorem h2q3opx3_done_mono (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {polTab entTab k : ℕ} (h : H2Q3OPDone R o mem live polTab entTab k)
    (hNC : 0 < o.NC) (hF : 0 < o.F) (hk : k ≤ o.T*o.NC)
    (hs : ∀ y, y < polTab+k*o.F*2 → mem' y = mem y) (he : ∀ y, y < entTab+k → entTab ≤ y → mem' y = mem y)
    (hl : live ⊆ live') : H2Q3OPDone R o mem' live' polTab entTab k := by
  intro τ code hc hlt
  obtain ⟨s1, s2, s3, s4⟩ := h τ code hc hlt
  have e1 : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ k*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ k by omega)
    nlinarith
  refine ⟨h2q3_dense_mono hl s1, h2q3_dense_mono hl s2, ?_, fun f => ?_⟩
  · rw [he _ (by omega) (by omega)]; exact s3
  · refine (s4 f).congr fun i hi => hs _ ?_
    have hf := f.isLt
    simp at hi
    have : ((τ.val*o.NC+code)*o.F+f.val)*2+2 ≤ ((τ.val*o.NC+code)*o.F+o.F)*2 := by omega
    omega

theorem h2q3opx3_rest {A : H2Q3OPAddr} {c2 : ℕ} (hcls : H2Q3OPClsSpec C Q ps R c2 A P)
    (hprow : P[A.driver+2]? = some (h2q3opx3ProwBody A)) (o : H2Q3OPObj C x hp) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hsp : o.fr₀+h2Q3OPCells R o ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (σ : State) (r' : Set ℤ)
    (hmid : H2Q3OPMid R o mem live σ r') :
    IEnds lim P d (Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
      h2q3opx3Fin) σ r' (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+300)
      (H2Q3OPFinal C Q ps R lim hn source plan b hb o mem) := by
  have hcells := h2q3opx3_rec_le R o
  obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  have hNC : 0 < o.NC := by omega
  refine IEnds.seq (o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+10)
    (h2q3opx3_loop hcls hprow o hn source plan b hb mem live hRec hS hd hsp hw σ r' hmid) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hdone, hsub, hprot⟩
  have hfin := h2q3opx3Fin_run (lim := lim) (P := P) (d := d) (σ := σ1) (r := r1)
    (rc := h2q3opx3Rec R o) (rd := o.rd) (cat := o.cat) (sh := o.sh) (pre := o.pre) (pol := o.fr₀) hS
    (by rw [hl1 20 (by omega) (by omega)]; exact hmid.l20) (by rw [hl1 3 (by omega) (by omega)]; exact hmid.l3)
    (by rw [hl1 4 (by omega) (by omega)]; exact hmid.l4) (by rw [hl1 5 (by omega) (by omega)]; exact hmid.l5)
    (by rw [hl1 6 (by omega) (by omega)]; exact hmid.l6) (by rw [hl1 15 (by omega) (by omega)]; exact hmid.l15)
    (by omega)
  refine (hfin.mono (by omega) ?_)
  rintro σ2 r2 ⟨f0, fsame, fseg, fsub, flive⟩
  have hbel : ∀ z, z < o.fr₀ → σ2.mem z = mem z := fun z hz =>
    (fsame z (Or.inl (by unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega))).trans
    ((hprot z (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))).trans (hmid.below z hz))
  refine ⟨h2q3opx3Rec R o, f0, ?_, hcells, ?_, ?_, hbel, ?_⟩
  · unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega
  · have := fseg 0 (by simp); simpa using this
  · have := flive 0 (by norm_num); simpa using this
  · have hrc : h2q3opx3Ent R o+o.T*o.NC ≤ h2q3opx3Rec R o := by
      unfold h2q3opx3Rec h2q3opx3Ws; omega
    refine h2q3opx3_post (R := R) o hRec (polTab := h2q3opx3Pol R o) (entTab := h2q3opx3Ent R o)
      (rc := h2q3opx3Rec R o) hbel (hmid.sub.trans (hsub.trans fsub)) ?_
      (h2q3_dense_mono (hsub.trans fsub) hmid.hdrl) (by unfold h2q3opx3Pol h2q3opx3Lt; omega)
      (by unfold h2q3opx3Ent; omega) (by unfold h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt at *; omega) ?_ fseg ?_
    · intro i hi
      have hi3 : i < 3 := by simpa using hi
      rw [fsame _ (Or.inl (by unfold h2q3opx3Rec h2q3opx3Ws h2q3opx3Ent h2q3opx3Pol h2q3opx3Lt; omega)),
        hprot _ (Or.inl (by unfold h2q3opx3Pol h2q3opx3Lt; omega))]
      exact hmid.hdr i hi
    · refine h2q3opx3_done_mono R o hdone hNC hF le_rfl (fun y hy => ?_) (fun y hy _ => ?_) fsub
      · exact fsame y (Or.inl (by
          have hEd : h2q3opx3Ent R o = h2q3opx3Pol R o+o.T*o.NC*o.F*2 := rfl
          omega))
      · exact fsame y (Or.inl (by omega))
    · intro i h0 hi
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      have := flive n (by exact_mod_cast hi)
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
# H2 / Q3, `policy`, Y3: the driver (`h2q3op_y3_driver_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx3_time (T NC K len N c1 c2 : ℕ) (hT : 1 ≤ T) (hNC : 1 ≤ NC) :
    c1*(len+1)+14*N+1200+(T*(NC*(c2*K+20)+30)+300) ≤
      (c1+c2+1600)*(T*NC*(K+1)+len+N+1+1) := by
  have h1 : 1 ≤ T*NC := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : T ≤ T*NC := Nat.le_mul_of_pos_right _ hNC
  have h3 : T*NC*(c2*K) ≤ c2*(T*NC*(K+1)) := by nlinarith [Nat.zero_le (c2*(T*NC))]
  nlinarith [Nat.zero_le (c1*(len+1)), Nat.zero_le (T*NC*K), Nat.zero_le (c1*(T*NC*(K+1))),
    Nat.zero_le (c2*len), Nat.zero_le (c1*N), Nat.zero_le (c2*N), Nat.zero_le (c1*len), Nat.zero_le (c2*(T*NC*(K+1))),
    Nat.zero_le (c1+c2)]

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ} {R : H2Q3OPRule C F₀ L₀}

/-- The driver part. -/
def h2q3opx3Part (c1 c2 : ℕ) :
    H2Q3OPPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3OPLitsSpec c1 (h2Q3OPLits R) A P ∧ H2Q3OPClsSpec C Q ps R c2 A P)
      (H2Q3OPDriverSpec C Q ps R (c1+c2+1600)) where
  lib A := [h2q3opx3Body A (h2Q3OPLits R).length, h2q3opx2PowBody, h2q3opx3ProwBody A]
  len := 3
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI hNeed := by
    obtain ⟨hlits, hcls⟩ := hNeed
    have hb : A.driver = base := by simpa using h 0
    have hP0 : P[A.driver]? = some (h2q3opx3Body A (h2Q3OPLits R).length) := by
      rw [hb]; simpa using hI 0 (by simp)
    have hP1 : P[A.driver+1]? = some h2q3opx2PowBody := by
      rw [hb]; simpa using hI 1 (by simp)
    have hP2 : P[A.driver+2]? = some (h2q3opx3ProwBody A) := by
      rw [hb]; simpa using hI 2 (by simp)
    intro lim d x _ hp hn source plan b hb' mem live o hRec hS hd hsp hw
    refine ⟨_, hP0, ?_⟩
    have hmain := h2q3opx3_pre (R := R) hlits hP1 o hn source plan b hb' mem live hRec hS hd hsp hw
      (REST := Stmt.for 22 (v 9) (.call (A.driver+2) [v 1, v 16, v 17, v 18, v 22, v 19, v 14] 23) ;;
        h2q3opx3Fin)
      (T5 := o.T*(o.NC*(c2*h2Q3OPClsW o R.Gr+20)+30)+300) (Qf := H2Q3OPFinal C Q ps R lim hn source plan b hb' o mem)
      (fun σ r' hmid => h2q3opx3_rest hcls hP2 o hn source plan b hb' mem live hRec hS hd hsp hw σ r' hmid)
    obtain ⟨hF, -, hT, -, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
    obtain ⟨σ', t, r', hexec, ht, rc, h0, hrc1, hrc2, hrc3, hrc4, hrc5, hrc6⟩ := hmain
    refine ⟨σ', t, r', rc, ?_, hexec, h0, hrc1, hrc2, hrc3, hrc4, hrc5, hrc6⟩
    refine le_trans ht ?_
    have := h2q3opx3_time o.T o.NC (h2Q3OPClsW o R.Gr) (h2Q3OPLits R).length (o.F*(o.L+1)) c1 c2 hT
      (by omega)
    unfold h2Q3OPWork
    refine le_trans this (Nat.mul_le_mul_left _ ?_)
    nlinarith

theorem h2q3op_y3_driver_done : stub_pi% @h2q3op_y3_driver.stmt :=
  fun C Q ps F₀ L₀ R c1 c2 => ⟨c1+c2+1600, ⟨h2q3opx3Part c1 c2⟩⟩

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
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the code

Locals: `0 M, 1 k, 2 tb, 3 rk, 4 src, 5 gt, 6 s, 7 t, 8 pw, 9 scr, 10 side`, then the constants
`11 NM=2^M, 12 NK=2^k, 13 NL=2^L, 14 NM², 15 NK², 16 4^L, 17 scr2 = scr+2^M+3M`, the loop variables
`18 m, 19 c (or the zero loop), 20 h1, 21 h2`, and `22 w` (the write pointer), `23 rank`,
`24 sb0 = src+rank·NK²·NM²`, `25 gbm = gt+rank·NM`, `26 sbc = sb0+c·NM²`, `27 sb1 = sbc+X1[h1]`,
`28 gb = gbm+(1-side)·h1`, `29` (call result).
The writes go to `tb, tb+1, …` in the flat order `(m, c, h1, h2)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The `h2` round: one cell. -/
def h2q3k1atcR4 : Stmt :=
  .ite (M (v 28 +' v 10 *' v 21) =' k 0) (.store (v 22) (k 0))
    (.store (v 22) (M (v 27 +' v 11 *' M (v 17 +' v 21)))) ;;
  .set 22 (v 22 +' k 1)

/-- The `h1` round. -/
def h2q3k1atcR3 : Stmt :=
  .set 27 (v 26 +' M (v 9 +' v 20)) ;;
  .set 28 (v 25 +' (k 1 -' v 10) *' v 20) ;;
  Stmt.for 21 (v 11) h2q3k1atcR4

/-- The `c` round. -/
def h2q3k1atcR2 : Stmt :=
  .set 26 (v 24 +' v 19 *' v 14) ;;
  Stmt.for 20 (v 11) h2q3k1atcR3

/-- The block of a good mask. -/
def h2q3k1atcMain : Stmt :=
  .set 24 (v 4 +' v 23 *' v 15 *' v 14) ;;
  .set 25 (v 5 +' v 23 *' v 11) ;;
  Stmt.for 19 (v 15) h2q3k1atcR2

/-- One zero cell. -/
def h2q3k1atcZ : Stmt := .store (v 22) (k 0) ;; .set 22 (v 22 +' k 1)

/-- The `m` round. -/
def h2q3k1atcR1 : Stmt :=
  .set 23 (M (v 3 +' v 18)) ;;
  .ite (v 23 <' k 0) (Stmt.for 19 (v 16) h2q3k1atcZ) h2q3k1atcMain

/-- The procedure, calling the `xor` procedure at `x`. -/
def h2q3k1atcBody (x : ℕ) : Stmt :=
  .set 11 (M (v 8 +' v 0)) ;; .set 12 (M (v 8 +' v 1)) ;;
  .set 13 (M (v 8 +' v 0 +' v 1)) ;;
  .set 14 (v 11 *' v 11) ;; .set 15 (v 12 *' v 12) ;; .set 16 (v 13 *' v 13) ;;
  .set 17 (v 9 +' v 11 +' v 0 +' v 0 +' v 0) ;;
  .call x [v 0, v 6, v 8, v 9] 29 ;;
  .call x [v 0, v 7, v 8, v 17] 29 ;;
  .set 22 (v 2) ;;
  Stmt.for 18 (v 13) h2q3k1atcR1

/-- The library: the procedure, then the `xor` library at its own address. -/
def h2q3k1atcLib {c0 : ℕ}
    (X : H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atXorSpec c0)) (A : ℕ) : Program :=
  [h2q3k1atcBody (A+1+X.ent 0)] ++ X.lib (A+1+X.ent 0)

/-- The data of a run: the arguments, the rank values, the memory after the `xor` calls. -/
structure H2CD where
  M : ℕ
  k : ℕ
  tb : ℕ
  rk : ℕ
  src : ℕ
  gt : ℕ
  s : ℕ
  t : ℕ
  pw : ℕ
  scr : ℕ
  side : ℕ
  B : ℕ
  rkv : ℕ → ℤ
  μ0 : ℕ → ℤ

/-- The values of the first `18` locals. -/
def h2cLst (D : H2CD) : List ℤ :=
  [(D.M : ℤ),(D.k : ℤ),(D.tb : ℤ),(D.rk : ℤ),(D.src : ℤ),(D.gt : ℤ),
    (D.s : ℤ),(D.t : ℤ),(D.pw : ℤ),(D.scr : ℤ),(D.side : ℤ),((2^D.M : ℕ) : ℤ),((2^D.k : ℕ) : ℤ),
    ((2^(D.M+D.k) : ℕ) : ℤ),((2^D.M*2^D.M : ℕ) : ℤ),((2^D.k*2^D.k : ℕ) : ℤ),
    ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ),((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ)]

/-- The first `n` locals. -/
def H2CLn (n : ℕ) (σ : State) (D : H2CD) : Prop := ∀ i < n, σ.loc i = frame (h2cLst D) i

/-- The first `18` locals. -/
def H2CL (σ : State) (D : H2CD) : Prop := H2CLn 18 σ D

theorem H2CL.of_loc {σ σ' : State} {D : H2CD} (h : H2CL σ D)
    (hl : ∀ y, y < 18 → σ'.loc y = σ.loc y) : H2CL σ' D :=
  fun i hi => by rw [hl i hi]; exact h i hi

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the arithmetic (pure `ℕ`)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

/-- The flat index of a cell. -/
def h2caIdx (C A m c h1 h2 : ℕ) : ℕ := m*(C*(A*A))+c*(A*A)+h1*A+h2

theorem h2ca_dm {q r N : ℕ} (h : r < N) : (q*N+r)/N = q ∧ (q*N+r)%N = r := by
  have hN : 0 < N := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right]
  exact ⟨by rw [Nat.div_eq_of_lt h]; simp, Nat.mod_eq_of_lt h⟩

theorem h2ca_dec {C A m c h1 h2 : ℕ} (hc : c < C) (h1' : h1 < A) (h2' : h2 < A) :
    h2caIdx C A m c h1 h2 / (C*(A*A)) = m ∧ h2caIdx C A m c h1 h2 % (C*(A*A)) / (A*A) = c ∧
    h2caIdx C A m c h1 h2 % (A*A) / A = h1 ∧ h2caIdx C A m c h1 h2 % A = h2 := by
  have hA : 0 < A := by omega
  have hAA : h1*A+h2 < A*A := by nlinarith
  have hS : c*(A*A)+(h1*A+h2) < C*(A*A) := by nlinarith
  have e1 : h2caIdx C A m c h1 h2 = m*(C*(A*A))+(c*(A*A)+(h1*A+h2)) := by
    unfold h2caIdx; ring
  have e2 : h2caIdx C A m c h1 h2 = (m*C+c)*(A*A)+(h1*A+h2) := by unfold h2caIdx; ring
  have e3 : h2caIdx C A m c h1 h2 = (m*C*A+c*A+h1)*A+h2 := by unfold h2caIdx; ring
  have d1 := h2ca_dm (q := m) hS
  have d2 := h2ca_dm (q := c) hAA
  have d3 := h2ca_dm (q := h1) h2'
  have d4 := h2ca_dm (q := m*C+c) hAA
  have d5 := h2ca_dm (q := m*C*A+c*A+h1) h2'
  rw [← e1] at d1
  rw [← e2] at d4
  rw [← e3] at d5
  refine ⟨d1.1, ?_, ?_, d5.2⟩
  · rw [d1.2]; exact d2.1
  · rw [d4.2]; exact d3.1

theorem h2ca_four (M k : ℕ) : 4^(M+k) = 2^k*2^k*(2^M*2^M) := by
  rw [pow_add, ← mul_pow, ← mul_pow]; norm_num; ring

theorem h2ca_eight (M k : ℕ) : 2^(M+k)*(2^k*2^k*(2^M*2^M)) = 8^(M+k) := by
  rw [pow_add]
  have : (8:ℕ)^(M+k) = (2^3)^(M+k) := by norm_num
  rw [this, ← pow_mul, show 3*(M+k) = M+M+M+(k+k+k) by ring, pow_add, pow_add, pow_add, pow_add, pow_add]
  ring

theorem h2ca_gate_eq {side gt rr A h1 j : ℕ} (h : side ≤ 1) :
    gt+rr*A+(1-side)*h1+side*j = gt+rr*A+(if side = 1 then j else h1) := by
  rcases (by omega : side = 0 ∨ side = 1) with e | e <;> subst e <;> simp

theorem h2ca_rA_lt {rr B A x : ℕ} (hr : rr < B) (hx : x < A) : rr*A+x < B*A := by
  nlinarith

theorem h2ca_src_lt {rr B C A c x1 x2 : ℕ} (hr : rr < B) (hc : c < C) (h1 : x1 < A) (h2 : x2 < A) :
    (rr*C+c)*(A*A)+x1+A*x2 < B*(C*(A*A)) := by
  have e1 : x1+A*x2 < A*A := by nlinarith
  have e2 : rr*C+c < B*C := by nlinarith
  nlinarith

theorem h2ca_idx_lt {NL C A m c h1 h2 : ℕ} (hm : m < NL) (hc : c < C) (h1' : h1 < A) (h2' : h2 < A) :
    h2caIdx C A m c h1 h2 < NL*(C*(A*A)) := by
  unfold h2caIdx
  have e1 : h1*A+h2 < A*A := by nlinarith
  have e2 : c*(A*A)+(h1*A+h2) < C*(A*A) := by nlinarith
  have e3 : (m+1)*(C*(A*A)) ≤ NL*(C*(A*A)) := Nat.mul_le_mul_right _ hm
  have e4 : (m+1)*(C*(A*A)) = m*(C*(A*A)) + C*(A*A) := by ring
  omega


theorem h2ca_xor_lt {x y n : ℕ} (hx : x < 2^n) (hy : y < 2^n) : x ^^^ y < 2^n :=
  Nat.xor_lt_two_pow hx hy

theorem h2ca_sq_le (M k : ℕ) : 2^M*2^M ≤ 8^(M+k) := by
  have : 2^M*2^M = 4^M := by rw [← mul_pow]; norm_num
  rw [this]
  calc 4^M ≤ 8^M := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 8^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem h2ca_a_le (M k : ℕ) : 2^M ≤ 8^(M+k) := by
  have := h2ca_sq_le M k
  have := Nat.two_pow_pos M
  nlinarith

theorem h2ca_idx_h1 {C A m c h1 : ℕ} : h2caIdx C A m c h1 A = h2caIdx C A m c (h1+1) 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_c {C A m c : ℕ} : h2caIdx C A m c A 0 = h2caIdx C A m (c+1) 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_m {C A m : ℕ} : h2caIdx C A m C 0 0 = h2caIdx C A (m+1) 0 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_src_lt0 {rr B C A c x1 : ℕ} (hr : rr < B) (hc : c < C) (h1 : x1 < A) :
    (rr*C+c)*(A*A)+x1 < B*(C*(A*A)) := by
  have := h2ca_src_lt (A := A) (x2 := 0) hr hc h1 (by omega)
  simpa using this

theorem h2ca_mul_le {a b c : ℕ} (h : a ≤ 1) (hb : b ≤ c) : a*b ≤ c := by
  nlinarith

theorem h2ca_k_le (M k : ℕ) : 2^k*2^k ≤ 8^(M+k) := by
  have : 2^k*2^k = 4^k := by rw [← mul_pow]; norm_num
  rw [this]
  calc 4^k ≤ 8^k := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 8^(M+k) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem h2ca_L_le (M k : ℕ) : 2^(M+k) ≤ 8^(M+k) :=
  Nat.pow_le_pow_left (by norm_num) _

theorem h2ca_S3_le (M k : ℕ) : 2^k*2^k*(2^M*2^M) ≤ 8^(M+k) := by
  rw [← h2ca_four]
  exact Nat.pow_le_pow_left (by norm_num) _

theorem h2ca_z_lt {NL C A m z : ℕ} (hm : m < NL) (hz : z < C*(A*A)) :
    h2caIdx C A m 0 0 0 + z < NL*(C*(A*A)) := by
  unfold h2caIdx
  have e3 : (m+1)*(C*(A*A)) ≤ NL*(C*(A*A)) := Nat.mul_le_mul_right _ hm
  have e4 : (m+1)*(C*(A*A)) = m*(C*(A*A)) + C*(A*A) := by ring
  omega

theorem h2ca_idx_z {C A m : ℕ} : h2caIdx C A m 0 0 0 + C*(A*A) = h2caIdx C A (m+1) 0 0 0 := by
  unfold h2caIdx; ring

theorem h2ca_idx_zero3 {C A m z : ℕ} : h2caIdx C A m 0 0 0 + z = m*(C*(A*A)) + z := by
  unfold h2caIdx; ring

theorem h2ca_main24 {rr B C A : ℕ} (hr : rr < B) (hC : 0 < C) (hA : 0 < A) :
    rr*C ≤ rr*C*(A*A) ∧ rr*C*(A*A) < B*(C*(A*A)) := by
  have hAA : 0 < A*A := Nat.mul_pos hA hA
  refine ⟨Nat.le_mul_of_pos_right _ hAA, ?_⟩
  have : rr*(C*(A*A)) < B*(C*(A*A)) := Nat.mul_lt_mul_of_pos_right hr (Nat.mul_pos hC hAA)
  calc rr*C*(A*A) = rr*(C*(A*A)) := by ring
    _ < _ := this

theorem h2ca_four1 (M : ℕ) : 4^M = 2^M*2^M := by
  rw [← mul_pow]; norm_num

theorem h2ca_idx_spec {M k m nb a h1 h2 : ℕ} :
    m*4^(M+k)+(nb*2^k+a)*4^M+h1*2^M+h2 = h2caIdx (2^k*2^k) (2^M) m (nb*2^k+a) h1 h2 := by
  unfold h2caIdx
  rw [h2ca_four, h2ca_four1]

theorem h2ca_src_spec {M k rr nb a x1 x2 src : ℕ} :
    src+(((rr*2^k+nb)*2^k+a)*4^M+x1+2^M*x2) =
      src+(rr*(2^k*2^k)+(nb*2^k+a))*(2^M*2^M)+x1+2^M*x2 := by
  rw [h2ca_four1]; ring

theorem h2ca_c_lt {k nb a : ℕ} (hnb : nb < 2^k) (ha : a < 2^k) : nb*2^k+a < 2^k*2^k := by
  nlinarith

theorem h2ca_sqL (M k : ℕ) : 2^(M+k)*2^(M+k) = 2^k*2^k*(2^M*2^M) := by
  rw [pow_add]; ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the facts and the written prefix
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The static facts of a run (about the memory `μ0` after the `xor` calls and its live set). -/
structure H2CK (lim : Limits) (D : H2CD) (r0 : Set ℤ) : Prop where
  std : Std lim
  word : ((2^(3*(D.M+D.k)+3) : ℕ) : ℤ) ≤ lim.word
  s_lt : D.s < 2^D.M
  t_lt : D.t < 2^D.M
  side_le : D.side ≤ 1
  rk : ∀ m < 2^(D.M+D.k), D.μ0 (D.rk+m) = D.rkv m ∧ ((D.rk+m : ℕ) : ℤ) ∈ r0 ∧
    D.rkv m < (D.B : ℤ)
  src : ∀ i < D.B*4^(D.M+D.k), ((D.src+i : ℕ) : ℤ) ∈ r0
  gt : ∀ i < D.B*2^D.M, ((D.gt+i : ℕ) : ℤ) ∈ r0 ∧ (D.μ0 (D.gt+i) = 0 ∨ D.μ0 (D.gt+i) = 1)
  x1 : ∀ h < 2^D.M, D.μ0 (D.scr+h) = ((h ^^^ D.s : ℕ) : ℤ) ∧ ((D.scr+h : ℕ) : ℤ) ∈ r0
  x2 : ∀ h < 2^D.M, D.μ0 (D.scr+(2^D.M+3*D.M)+h) = ((h ^^^ D.t : ℕ) : ℤ) ∧
    ((D.scr+(2^D.M+3*D.M)+h : ℕ) : ℤ) ∈ r0
  o_rk : D.tb+8^(D.M+D.k) ≤ D.rk
  o_src : D.tb+8^(D.M+D.k) ≤ D.src
  o_gt : D.tb+8^(D.M+D.k) ≤ D.gt
  o_scr : D.tb+8^(D.M+D.k) ≤ D.scr
  e_rk : D.rk+2^(D.M+D.k) ≤ D.scr
  e_src : D.src+D.B*4^(D.M+D.k) ≤ D.scr
  e_gt : D.gt+D.B*2^D.M ≤ D.scr
  space : D.scr+2*(2^D.M+3*D.M) ≤ lim.space
  space_tb : D.tb+8^(D.M+D.k) ≤ lim.space

/-- The value of a cell. -/
def h2cV (D : H2CD) (m c h1 h2 : ℕ) : ℤ :=
  if D.rkv m < 0 then 0 else
    if D.μ0 (D.gt+(D.rkv m).toNat*2^D.M+(if D.side = 1 then h2 else h1)) = 0 then 0
    else D.μ0 (D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
      2^D.M*(h2 ^^^ D.t))

/-- The value of the flat cell `i`. -/
def h2cF (D : H2CD) (i : ℕ) : ℤ :=
  h2cV D (i/(2^D.k*2^D.k*(2^D.M*2^D.M))) (i%(2^D.k*2^D.k*(2^D.M*2^D.M))/(2^D.M*2^D.M))
    (i%(2^D.M*2^D.M)/2^D.M) (i%2^D.M)

/-- The flat index. -/
abbrev H2CD.idx (D : H2CD) (m c h1 h2 : ℕ) : ℕ := h2caIdx (2^D.k*2^D.k) (2^D.M) m c h1 h2

theorem h2cF_idx (D : H2CD) {m c h1 h2 : ℕ} (hc : c < 2^D.k*2^D.k) (h1' : h1 < 2^D.M)
    (h2' : h2 < 2^D.M) : h2cF D (D.idx m c h1 h2) = h2cV D m c h1 h2 := by
  obtain ⟨a, b, c', d⟩ := h2ca_dec (m := m) hc h1' h2'
  unfold h2cF
  rw [show 2^D.M*2^D.M = 2^D.M*2^D.M from rfl]
  unfold H2CD.idx
  rw [a, b, c', d]

/-- The written prefix `tb … tb+len-1` carries `F`, and nothing else changed. -/
def H2CW (F : ℕ → ℤ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (tb len : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  (∀ i < len, μ (tb+i) = F i ∧ ((tb+i : ℕ) : ℤ) ∈ r) ∧
    (∀ y, (y < tb ∨ tb+len ≤ y) → μ y = μ0 y) ∧ r0 ⊆ r

theorem H2CW.snoc {F μ0 r0 tb len μ μ' r} (h : H2CW F μ0 r0 tb len μ r) (hv : μ' (tb+len) = F len)
    (ho : ∀ y, y ≠ tb+len → μ' y = μ y) :
    H2CW F μ0 r0 tb (len+1) μ' (insert ((tb+len : ℕ) : ℤ) r) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun i hi => ?_, fun y hy => ?_, h3.trans (Set.subset_insert _ _)⟩
  · by_cases e : i = len
    · subst e; exact ⟨hv, Set.mem_insert _ _⟩
    · rw [ho _ (by omega)]
      exact ⟨(h1 i (by omega)).1, Set.mem_insert_of_mem _ (h1 i (by omega)).2⟩
  · rw [ho _ (by omega)]; exact h2 y (by omega)

theorem H2CW.start {F μ0 r0 tb μ r} (h : ∀ y, μ y = μ0 y) (hr : r0 ⊆ r) :
    H2CW F μ0 r0 tb 0 μ r :=
  ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun y _ => h y, hr⟩

/-- Reading a cell of `μ0` above the written prefix. -/
theorem H2CW.ld {F μ0 r0 tb len μ r z} (h : H2CW F μ0 r0 tb len μ r) (hz : tb+len ≤ z)
    (hl : ((z : ℕ) : ℤ) ∈ r0) : μ z = μ0 z ∧ ((z : ℕ) : ℤ) ∈ r :=
  ⟨h.2.1 z (Or.inr hz), h.2.2 hl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the generic counting loop and the frames
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The locals outside `S` agree. -/
def H2CAg (S : Finset ℕ) (σ σ' : State) : Prop := ∀ y, y ∉ S → σ'.loc y = σ.loc y


theorem H2CAg.trans {S S' T : Finset ℕ} {σ σ1 σ2 : State} (h1 : H2CAg S σ σ1)
    (h2 : H2CAg S' σ1 σ2) (hT : S ∪ S' ⊆ T) : H2CAg T σ σ2 := fun y hy => by
  rw [h2 y (fun h => hy (hT (Finset.mem_union_right _ h))),
    h1 y (fun h => hy (hT (Finset.mem_union_left _ h)))]


theorem H2CAg.upd {S : Finset ℕ} {σ σ' : State} (h : H2CAg S σ σ') {x : ℕ} (hx : x ∈ S) (z : ℤ) :
    H2CAg S σ ⟨Function.update σ'.loc x z, σ'.mem⟩ := fun y hy => by
  show Function.update σ'.loc x z y = _
  rw [Function.update_of_ne (fun e => hy (by rw [e]; exact hx))]; exact h y hy

theorem H2CAg.of_set {S : Finset ℕ} {σ σ' : State} {x : ℕ} (hx : x ∈ S)
    (h : ∀ y, y ≠ x → σ'.loc y = σ.loc y) : H2CAg S σ σ' := fun y hy =>
  h y (fun e => hy (by rw [e]; exact hx))

/-- A counting loop with a round bound, an invariant that is blind to the loop variable. -/
theorem h2c_for {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {n B T : ℕ} (Inv : ℕ → State → Set ℤ → Prop)
    (start : Inv 0 ⟨Function.update σ.loc i 0, σ.mem⟩ r)
    (upd : ∀ j σ' r' z, Inv j σ' r' → Inv j ⟨Function.update σ'.loc i z, σ'.mem⟩ r')
    (round : ∀ j σ' r', j < n → σ'.loc i = (j : ℤ) → Inv j σ' r' →
      IEnds lim P d body σ' r' B (fun σ'' r'' => σ''.loc i = (j : ℤ) ∧ Inv (j+1) σ'' r''))
    (bound : ∀ j σ' r', j ≤ n → Inv j σ' r' → ESR lim σ' r' hi (n : ℤ))
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+B+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T (fun σ' r' => Inv n σ' r') := by
  refine IEnds.forVar (i := i) (hi := hi) (I := Inv) n (fun _ => B) start
    (fun j σ' r' hj h hI => (round j σ' r' hj h hI).mono le_rfl
      (fun σ'' r'' hq => ⟨hq.1, upd _ _ _ _ hq.2⟩))
    (fun _ _ _ hI => hI) (fun j σ' r' hj _ hI => bound j σ' r' hj hI) hn ?_
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  exact hT

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the innermost round (one cell)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem H2CL.l {σ : State} {D : H2CD} (h : H2CL σ D) {i : ℕ} (hi : i < 18) :
    σ.loc i = frame [(D.M : ℤ),(D.k : ℤ),(D.tb : ℤ),(D.rk : ℤ),(D.src : ℤ),(D.gt : ℤ),
    (D.s : ℤ),(D.t : ℤ),(D.pw : ℤ),(D.scr : ℤ),(D.side : ℤ),((2^D.M : ℕ) : ℤ),((2^D.k : ℕ) : ℤ),
    ((2^(D.M+D.k) : ℕ) : ℤ),((2^D.M*2^D.M : ℕ) : ℤ),((2^D.k*2^D.k : ℕ) : ℤ),
    ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ),((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ)] i := h i hi

theorem IEnds.h2cStore {lim : Limits} {P : Program} {d : ℕ} {F μ0 : ℕ → ℤ} {r0 : Set ℤ}
    {tb len : ℕ} {σ : State} {r : Set ℤ} {a e : Expr} {T : ℕ}
    (hw : H2CW F μ0 r0 tb len σ.mem r) (ha : ESR lim σ r a ((tb+len : ℕ) : ℤ))
    (he : ESR lim σ r e (F len)) (hb : tb+len < lim.space) (hT : a.cost+e.cost+1 ≤ T) :
    IEnds lim P d (.store a e) σ r T
      (fun σ' r' => σ'.loc = σ.loc ∧ H2CW F μ0 r0 tb (len+1) σ'.mem r') :=
  IEnds.l2vsStoreL ha he hb hT fun σ' hl hm ho => ⟨hl, hw.snoc hm ho⟩

/-- The pointer step `w := w+1`. -/
theorem IEnds.h2cPtr {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {w : ℕ}
    {T : ℕ} {Q : State → Set ℤ → Prop} (h22 : σ.loc 22 = (w : ℤ)) (hw : w+1 ≤ lim.space)
    (h1 : (1 : ℤ) ≤ lim.word) (hsp : (lim.space : ℤ) ≤ lim.word) (hT : 5 ≤ T)
    (h : ∀ σ' : State, σ'.loc 22 = ((w+1 : ℕ) : ℤ) → (∀ y, y ≠ 22 → σ'.loc y = σ.loc y) →
      σ'.mem = σ.mem → Q σ' r) :
    IEnds lim P d (.set 22 (v 22 +' k 1)) σ r T Q := by
  refine IEnds.l2vsSetL (z := ((w+1 : ℕ) : ℤ))
    (ESR.addN (za := w) (zb := 1) (ESR.var h22) (ESR.const (n := 1) h1) ?_) (by simp only [Expr.cost]; omega) h
  push_cast; have : ((w : ℤ)+1) ≤ lim.space := by exact_mod_cast hw
  omega

/-- The invariant of the `h2` loop. -/
def H2CI4 (D : H2CD) (r0 : Set ℤ) (m c h1 rr j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c h1 j) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c h1 j : ℕ) : ℤ) ∧
  σ.loc 27 = ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s) : ℕ) : ℤ) ∧
  σ.loc 28 = ((D.gt+rr*2^D.M+(1-D.side)*h1 : ℕ) : ℤ)

theorem H2CI4.upd {D r0 m c h1 rr j σ r} (h : H2CI4 D r0 m c h1 rr j σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h27' : x ≠ 27) (h28' : x ≠ 28) (z : ℤ) : H2CI4 D r0 m c h1 rr j ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 27 = _
    rw [Function.update_of_ne (Ne.symm h27')]; exact d
  · show Function.update σ.loc x z 28 = _
    rw [Function.update_of_ne (Ne.symm h28')]; exact e

theorem h2c_round4 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c h1 rr j : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hh : h1 < 2^D.M) (hj : j < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h21 : σ.loc 21 = (j : ℤ)) (hI : H2CI4 D r0 m c h1 rr j σ r) :
    IEnds lim P d h2q3k1atcR4 σ r 60 (fun σ' r' => σ'.loc 21 = (j : ℤ) ∧
      H2CI4 D r0 m c h1 rr (j+1) σ' r' ∧ H2CAg {22} σ σ') := by
  obtain ⟨hL, hCW, h22, h27, h28⟩ := hI
  have l10 : σ.loc 10 = D.side := by simpa [frame] using hL.l (i := 10) (by decide)
  have l11 : σ.loc 11 = ((2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 11) (by decide)
  have l17 : σ.loc 17 = ((D.scr+(2^D.M+3*D.M) : ℕ) : ℤ) := by
    simpa [frame] using hL.l (i := 17) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m c h1 j < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hh hj
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hAs := h2ca_a_le D.M D.k
  have hAA := h2ca_sq_le D.M D.k
  have hxor1 : (h1 ^^^ D.s) < 2^D.M := h2ca_xor_lt hh hK.s_lt
  have hxor2 : (j ^^^ D.t) < 2^D.M := h2ca_xor_lt hj hK.t_lt
  -- the gate cell
  have hxg : (if D.side = 1 then j else h1) < 2^D.M := by split_ifs <;> assumption
  have hgate := h2ca_gate_eq (gt := D.gt) (rr := rr) (A := 2^D.M) (h1 := h1) (j := j) hK.side_le
  generalize hx : (if D.side = 1 then j else h1) = x at hxg hgate
  have hGlt : rr*2^D.M+x < D.B*2^D.M := h2ca_rA_lt hrB hxg
  have hG := hK.gt _ hGlt
  have hGe : D.gt+rr*2^D.M+x = D.gt+(rr*2^D.M+x) := by omega
  have hGsp : D.gt+(rr*2^D.M+x) < lim.space := by
    have := hK.e_gt; have := hK.space; have := Nat.two_pow_pos D.M; omega
  have hGo : D.tb+D.idx m c h1 j ≤ D.gt+(rr*2^D.M+x) := by
    have := hK.o_gt; omega
  obtain ⟨hGm, hGl⟩ := hCW.ld hGo hG.1
  have ea : ESR lim σ r (v 28 +' v 10 *' v 21)
      ((D.gt+rr*2^D.M+(1-D.side)*h1+D.side*j : ℕ) : ℤ) := ESR.addN (ESR.var h28) (ESR.mulN (ESR.var l10) (ESR.var h21)
    (hWd _ (by have := hK.side_le; have := Nat.mul_le_mul this hj.le; omega)))
    (hWd _ (by rw [hgate]; omega))
  rw [hgate, hGe] at ea
  have ea' : ESR lim σ r (M (v 28 +' v 10 *' v 21)) (D.μ0 (D.gt+(rr*2^D.M+x))) := ESR.load ea hGsp hGm hGl
  -- the source cell
  have hX2 := hK.x2 j hj
  have hX2o : D.tb+D.idx m c h1 j ≤ D.scr+(2^D.M+3*D.M)+j := by have := hK.o_scr; omega
  obtain ⟨hX2m, hX2l⟩ := hCW.ld hX2o hX2.2
  have hX2sp : D.scr+(2^D.M+3*D.M)+j < lim.space := by
    have := hK.space; have := Nat.two_pow_pos D.M; omega
  have ex2 := ESR.load (ESR.addN (ESR.var l17) (ESR.var h21) (hWd _ hX2sp.le)) hX2sp hX2m hX2l
  rw [hX2.1] at ex2
  have hSlt := h2ca_src_lt (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) hrB hc hxor1 hxor2
  rw [← h2ca_four] at hSlt
  have hS := hK.src _ hSlt
  have hSe : D.src+((rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t)) =
      D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) := by omega
  rw [hSe] at hS
  have hSsp : D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) <
      lim.space := by
    have := hK.e_src; have := hK.space; have := Nat.two_pow_pos D.M
    rw [← hSe]; omega
  have hSo : D.tb+D.idx m c h1 j ≤
      D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t) := by
    have := hK.o_src; omega
  obtain ⟨hSm, hSl⟩ := hCW.ld hSo hS
  have em := ESR.mulN (ESR.var l11) ex2 (hWd _ (by
    have := Nat.mul_le_mul (le_refl (2^D.M)) hxor2.le
    omega))
  have es := ESR.addN (ESR.var h27) em (hWd _ hSsp.le)
  have es' := ESR.load es hSsp hSm hSl
  have hF : h2cF D (D.idx m c h1 j) = h2cV D m c h1 j := h2cF_idx D hc hh hj
  have hV : h2cV D m c h1 j = if D.μ0 (D.gt+(rr*2^D.M+x)) = 0 then 0 else
      D.μ0 (D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(h1 ^^^ D.s)+2^D.M*(j ^^^ D.t)) := by
    unfold h2cV
    rw [hrr]
    simp only [Int.toNat_natCast, hx, hGe]
    simp
  have hb : D.tb+D.idx m c h1 j < lim.space := by omega
  have hidx : D.idx m c h1 (j+1) = D.idx m c h1 j + 1 := by unfold H2CD.idx h2caIdx; omega
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ' r' => σ'.loc = σ.loc ∧
    H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c h1 j+1) σ'.mem r') ?_ ?_ (by omega)
  · refine IEnds.l2vsIteEq ea' (ESR.const h0w) (fun h => ?_) (fun h => ?_)
      (by simp only [Expr.cost]; omega)
    · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
      rw [hF, hV, if_pos (by exact_mod_cast h)]
      exact ESR.const h0w
    · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
      rw [hF, hV, if_neg (by exact_mod_cast h)]
      exact es'
  · rintro σ' r' ⟨hl, hW'⟩
    refine IEnds.h2cPtr (w := D.tb+D.idx m c h1 j) (by rw [hl]; exact h22) (by omega) h1w hsw
      (by omega) fun σ'' h22'' hl'' hm'' => ?_
    have e21 : σ''.loc 21 = (j : ℤ) := by rw [hl'' 21 (by decide), hl]; exact h21
    refine ⟨e21, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl'' y (by omega), hl]
    · rw [hm'']; rw [hidx]; exact hW'
    · rw [hidx, h22'']; push_cast; ring
    · rw [hl'' 27 (by decide), hl]; exact h27
    · rw [hl'' 28 (by decide), hl]; exact h28
    · exact fun y hy => by rw [hl'' y (by simpa using hy), hl]

theorem h2c_loop4 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c h1 rr : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hh : h1 < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (hI : H2CI4 D r0 m c h1 rr 0 σ r) :
    IEnds lim P d (Stmt.for 21 (v 11) h2q3k1atcR4) σ r (2^D.M*68+6)
      (fun σ' r' => H2CI4 D r0 m c h1 rr (2^D.M) σ' r' ∧ H2CAg {21,22} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_a_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 21) (n := 2^D.M) (B := 60)
    (fun j σ' r' => H2CI4 D r0 m c h1 rr j σ' r' ∧ H2CAg {21,22} σ σ')
    ⟨hI.upd 21 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 21 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_ (by simp only [Expr.cost]; omega)
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 21 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h21 hq
    refine (h2c_round4 hK hm hc hh hj hrr h21 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l11 : σ'.loc 11 = ((2^D.M : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 11) (by decide)
    exact ESR.var l11
  · exact le_trans (by exact_mod_cast (by omega : 2^D.M ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `h1` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `h1` loop. -/
def H2CI3 (D : H2CD) (r0 : Set ℤ) (m c rr j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c j 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c j 0 : ℕ) : ℤ) ∧
  σ.loc 26 = ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M) : ℕ) : ℤ) ∧
  σ.loc 25 = ((D.gt+rr*2^D.M : ℕ) : ℤ)

theorem H2CI3.upd {D r0 m c rr j σ r} (h : H2CI3 D r0 m c rr j σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h26' : x ≠ 26) (h25' : x ≠ 25) (z : ℤ) :
    H2CI3 D r0 m c rr j ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 26 = _
    rw [Function.update_of_ne (Ne.symm h26')]; exact d
  · show Function.update σ.loc x z 25 = _
    rw [Function.update_of_ne (Ne.symm h25')]; exact e

theorem h2c_round3 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c rr j : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hj : j < 2^D.M) (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h20 : σ.loc 20 = (j : ℤ)) (hI : H2CI3 D r0 m c rr j σ r) :
    IEnds lim P d h2q3k1atcR3 σ r (2^D.M*68+46) (fun σ' r' => σ'.loc 20 = (j : ℤ) ∧
      H2CI3 D r0 m c rr (j+1) σ' r' ∧ H2CAg {21,22,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22, h26, h25⟩ := hI
  have l9 : σ.loc 9 = D.scr := by simpa [frame] using hL.l (i := 9) (by decide)
  have l10 : σ.loc 10 = D.side := by simpa [frame] using hL.l (i := 10) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m c j 0 < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hj (Nat.two_pow_pos D.M)
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hspace := hK.space
  have hpos := Nat.two_pow_pos D.M
  have hxor1 : (j ^^^ D.s) < 2^D.M := h2ca_xor_lt hj hK.s_lt
  -- the first table cell
  have hX1 := hK.x1 j hj
  have hX1o : D.tb+D.idx m c j 0 ≤ D.scr+j := by have := hK.o_scr; omega
  obtain ⟨hX1m, hX1l⟩ := hCW.ld hX1o hX1.2
  have hX1sp : D.scr+j < lim.space := by omega
  have ex1 : ESR lim σ r (M (v 9 +' v 20)) ((j ^^^ D.s : ℕ) : ℤ) := by
    have := ESR.load (ESR.addN (ESR.var l9) (ESR.var h20) (hWd _ hX1sp.le)) hX1sp hX1m hX1l
    rwa [hX1.1] at this
  have hS1 := h2ca_src_lt0 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) hrB hc hxor1
  rw [← h2ca_four] at hS1
  have hS1' : D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(j ^^^ D.s) < lim.space := by
    have := hK.e_src; omega
  have es1 : ESR lim σ r (v 26 +' M (v 9 +' v 20))
      ((D.src+(rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M)+(j ^^^ D.s) : ℕ) : ℤ) :=
    ESR.addN (ESR.var h26) ex1 (hWd _ hS1'.le)
  refine IEnds.setG (x := 27) es1 (by simp only [Expr.cost]; omega) fun σ1 h27 hl1 hm1 => ?_
  -- the gate base
  have hgl : rr*2^D.M+j < D.B*2^D.M := h2ca_rA_lt hrB hj
  have hgb : D.gt+rr*2^D.M+(1-D.side)*j < lim.space := by
    have := h2ca_mul_le (a := 1-D.side) (b := j) (c := j) (by omega) le_rfl
    have := hK.e_gt; omega
  have e1s : ESR lim σ1 r (k 1 -' v 10) ((1-D.side : ℕ) : ℤ) :=
    ESR.subN (za := 1) (zb := D.side) (ESR.const (n := 1) h1w) (ESR.var (by rw [hl1 10 (by decide)]; exact l10))
      hK.side_le h1w
  have e1m : ESR lim σ1 r ((k 1 -' v 10) *' v 20) (((1-D.side)*j : ℕ) : ℤ) :=
    ESR.mulN e1s (ESR.var (by rw [hl1 20 (by decide)]; exact h20))
      (hWd _ (by have := h2ca_mul_le (a := 1-D.side) (b := j) (c := j) (by omega) le_rfl; omega))
  have e1a : ESR lim σ1 r (v 25 +' (k 1 -' v 10) *' v 20)
      ((D.gt+rr*2^D.M+(1-D.side)*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hl1 25 (by decide)]; exact h25)) e1m (hWd _ hgb.le)
  refine IEnds.setG (x := 28) e1a (by simp only [Expr.cost]; omega) fun σ2 h28 hl2 hm2 => ?_
  have hI4 : H2CI4 D r0 m c j rr 0 σ2 r := by
    refine ⟨?_, ?_, ?_, ?_, h28⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl2 y (by omega), hl1 y (by omega)]
    · rw [hm2, hm1]; simpa using hCW
    · rw [hl2 22 (by decide), hl1 22 (by decide), h22]
    · rw [hl2 27 (by decide), h27]
  refine (h2c_loop4 hK hm hc hj hrr hI4).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {27} σ σ1 := H2CAg.of_set (by simp) hl1
  have hag2 : H2CAg {28} σ1 σ2 := H2CAg.of_set (by simp) hl2
  have hag12 : H2CAg {27,28} σ σ2 := hag1.trans hag2 (by decide)
  have hall : H2CAg {21,22,27,28} σ σ' := hag12.trans hag (by decide)
  have e : D.idx m c (j+1) 0 = D.idx m c j (2^D.M) := h2ca_idx_h1.symm
  have hl : ∀ y, y ∉ ({21,22,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hall⟩
  · rw [hl 20 (by decide)]; exact h20
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]
  · rw [hl 26 (by decide)]; exact h26
  · rw [hl 25 (by decide)]; exact h25

/-- The time of the `h1` loop. -/
def h2cT3 (A : ℕ) : ℕ := A*(A*68+54)+6

theorem h2c_loop3 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m c rr : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ} (hI : H2CI3 D r0 m c rr 0 σ r) :
    IEnds lim P d (Stmt.for 20 (v 11) h2q3k1atcR3) σ r (h2cT3 (2^D.M))
      (fun σ' r' => H2CI3 D r0 m c rr (2^D.M) σ' r' ∧ H2CAg {20,21,22,27,28} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_a_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 20) (n := 2^D.M) (B := 2^D.M*68+46)
    (fun j σ' r' => H2CI3 D r0 m c rr j σ' r' ∧ H2CAg {20,21,22,27,28} σ σ')
    ⟨hI.upd 20 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 20 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
    (le_of_eq (by unfold h2cT3; simp only [Expr.cost]; ring))
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 20 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h20 hq
    refine (h2c_round3 hK hm hc hj hrr h20 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l11 : σ'.loc 11 = ((2^D.M : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 11) (by decide)
    exact ESR.var l11
  · exact le_trans (by exact_mod_cast (by omega : 2^D.M ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `c` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `c` loop. -/
def H2CI2 (D : H2CD) (r0 : Set ℤ) (m rr c : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m c 0 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m c 0 0 : ℕ) : ℤ) ∧
  σ.loc 24 = ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M) : ℕ) : ℤ) ∧
  σ.loc 25 = ((D.gt+rr*2^D.M : ℕ) : ℤ)

theorem H2CI2.upd {D r0 m rr c σ r} (h : H2CI2 D r0 m rr c σ r) (x : ℕ) (hx : 18 ≤ x)
    (h22' : x ≠ 22) (h24' : x ≠ 24) (h25' : x ≠ 25) (z : ℤ) :
    H2CI2 D r0 m rr c ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c', d, e⟩ := h
  refine ⟨fun i hi => ?_, b, ?_, ?_, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'
  · show Function.update σ.loc x z 24 = _
    rw [Function.update_of_ne (Ne.symm h24')]; exact d
  · show Function.update σ.loc x z 25 = _
    rw [Function.update_of_ne (Ne.symm h25')]; exact e

theorem h2c_round2 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr c : ℕ} (hm : m < 2^(D.M+D.k)) (hc : c < 2^D.k*2^D.k)
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ}
    (h19 : σ.loc 19 = (c : ℤ)) (hI : H2CI2 D r0 m rr c σ r) :
    IEnds lim P d h2q3k1atcR2 σ r (h2cT3 (2^D.M)+10) (fun σ' r' => σ'.loc 19 = (c : ℤ) ∧
      H2CI2 D r0 m rr (c+1) σ' r' ∧ H2CAg {20,21,22,26,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22, h24, h25⟩ := hI
  have l14 : σ.loc 14 = ((2^D.M*2^D.M : ℕ) : ℤ) := by
    simpa [frame] using hL.l (i := 14) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hspace := hK.space
  have hS := h2ca_src_lt0 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) (c := c) (x1 := 0)
    hrB hc (Nat.two_pow_pos D.M)
  rw [← h2ca_four] at hS
  have hS' : D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) < lim.space := by
    have := hK.e_src
    have e : (rr*(2^D.k*2^D.k)+c)*(2^D.M*2^D.M) =
      rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) := by ring
    rw [e] at hS
    omega
  have hmul : c*(2^D.M*2^D.M) ≤ D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) := by omega
  have e26 : ESR lim σ r (v 24 +' v 19 *' v 14)
      ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M)+c*(2^D.M*2^D.M) : ℕ) : ℤ) :=
    ESR.addN (ESR.var h24) (ESR.mulN (ESR.var h19) (ESR.var l14) (hWd _ (by omega))) (hWd _ hS'.le)
  refine IEnds.setG (x := 26) e26 (by simp only [Expr.cost]; omega) fun σ1 h26 hl1 hm1 => ?_
  have hI3 : H2CI3 D r0 m c rr 0 σ1 r := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl1 y (by omega)]
    · rw [hm1]; exact hCW
    · rw [hl1 22 (by decide), h22]
    · rw [h26]; congr 1; ring
    · rw [hl1 25 (by decide), h25]
  refine (h2c_loop3 hK hm hc hrr hI3).mono (by simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {26} σ σ1 := H2CAg.of_set (by simp) hl1
  have hall : H2CAg {20,21,22,26,27,28} σ σ' := hag1.trans hag (by decide)
  have hl : ∀ y, y ∉ ({20,21,22,26,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  have e : D.idx m (c+1) 0 0 = D.idx m c (2^D.M) 0 := h2ca_idx_c.symm
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, hall⟩
  · rw [hl 19 (by decide)]; exact h19
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]
  · rw [hl 24 (by decide)]; exact h24
  · exact hq.2.2.2.2

/-- The time of the `c` loop. -/
def h2cT2 (A C : ℕ) : ℕ := C*(h2cT3 A+18)+6

theorem h2c_loop2 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr : ℕ} (hm : m < 2^(D.M+D.k))
    (hrr : D.rkv m = (rr : ℤ)) {σ : State} {r : Set ℤ} (hI : H2CI2 D r0 m rr 0 σ r) :
    IEnds lim P d (Stmt.for 19 (v 15) h2q3k1atcR2) σ r (h2cT2 (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI2 D r0 m rr (2^D.k*2^D.k) σ' r' ∧ H2CAg {19,20,21,22,26,27,28} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_k_le D.M D.k
  have hsp8 := hK.space_tb
  refine h2c_for (i := 19) (n := 2^D.k*2^D.k) (B := h2cT3 (2^D.M)+10)
    (fun c σ' r' => H2CI2 D r0 m rr c σ' r' ∧ H2CAg {19,20,21,22,26,27,28} σ σ')
    ⟨hI.upd 19 (by omega) (by omega) (by omega) (by omega) _, fun y hy => by
      show Function.update σ.loc 19 0 y = _
      rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
    (le_of_eq (by unfold h2cT2; simp only [Expr.cost]; ring))
  · intro j σ' r' z hq
    exact ⟨hq.1.upd 19 (by omega) (by omega) (by omega) (by omega) z, hq.2.upd (by simp) z⟩
  · intro j σ' r' hj h19 hq
    refine (h2c_round2 hK hm hj hrr h19 hq.1).mono le_rfl ?_
    rintro σ'' r'' ⟨a, b, c'⟩
    exact ⟨a, b, hq.2.trans c' (by decide)⟩
  · intro j σ' r' hj hq
    have l15 : σ'.loc 15 = ((2^D.k*2^D.k : ℕ) : ℤ) := by
      simpa [frame] using hq.1.1.l (i := 15) (by decide)
    exact ESR.var l15
  · exact le_trans (by exact_mod_cast (by omega : 2^D.k*2^D.k ≤ lim.space)) hsw

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the block of one mask
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the `m` loop. -/
def H2CI1 (D : H2CD) (r0 : Set ℤ) (m : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0) σ.mem r ∧
  σ.loc 22 = ((D.tb+D.idx m 0 0 0 : ℕ) : ℤ)

theorem H2CI1.upd {D r0 m σ r} (h : H2CI1 D r0 m σ r) (x : ℕ) (hx : 18 ≤ x) (h22' : x ≠ 22)
    (z : ℤ) : H2CI1 D r0 m ⟨Function.update σ.loc x z, σ.mem⟩ r := by
  obtain ⟨a, b, c'⟩ := h
  refine ⟨fun i hi => ?_, b, ?_⟩
  · show Function.update σ.loc x z i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x z 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'

/-- The time of a good block. -/
def h2cTm (A C : ℕ) : ℕ := h2cT2 A C+30

/-- A block of a good mask (rank `rr`). -/
theorem h2c_main {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m rr : ℕ} (hm : m < 2^(D.M+D.k)) (hrr : D.rkv m = (rr : ℤ))
    {σ : State} {r : Set ℤ} (h23 : σ.loc 23 = (rr : ℤ)) (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d h2q3k1atcMain σ r (h2cTm (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (m+1) σ' r' ∧ H2CAg {19,20,21,22,24,25,26,27,28} σ σ') := by
  obtain ⟨hL, hCW, h22⟩ := hI
  have l4 : σ.loc 4 = D.src := by simpa [frame] using hL.l (i := 4) (by decide)
  have l5 : σ.loc 5 = D.gt := by simpa [frame] using hL.l (i := 5) (by decide)
  have l11 : σ.loc 11 = ((2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 11) (by decide)
  have l14 : σ.loc 14 = ((2^D.M*2^D.M : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 14) (by decide)
  have l15 : σ.loc 15 = ((2^D.k*2^D.k : ℕ) : ℤ) := by simpa [frame] using hL.l (i := 15) (by decide)
  have hrk := hK.rk m hm
  rw [hrr] at hrk
  have hrB : rr < D.B := by exact_mod_cast hrk.2.2
  have hsw := hK.std.space_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hspace := hK.space
  have hpos := Nat.two_pow_pos D.M
  have hposk : 0 < 2^D.k*2^D.k := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hm24 := h2ca_main24 (rr := rr) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M) hrB hposk hpos
  rw [← h2ca_four] at hm24
  have hsrc := hK.e_src
  have hgt := hK.e_gt
  have hgl : rr*2^D.M+0 < D.B*2^D.M := h2ca_rA_lt hrB hpos
  have e24 : ESR lim σ r (v 4 +' v 23 *' v 15 *' v 14)
      ((D.src+rr*(2^D.k*2^D.k)*(2^D.M*2^D.M) : ℕ) : ℤ) :=
    ESR.addN (ESR.var l4) (ESR.mulN (ESR.mulN (ESR.var h23) (ESR.var l15) (hWd _ (by omega)))
      (ESR.var l14) (hWd _ (by omega))) (hWd _ (by omega))
  refine IEnds.setG (x := 24) e24 (by unfold h2cTm; simp only [Expr.cost]; omega) fun σ1 h24 hl1 hm1 => ?_
  have e25 : ESR lim σ1 r (v 5 +' v 23 *' v 11) ((D.gt+rr*2^D.M : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by rw [hl1 5 (by decide)]; exact l5))
      (ESR.mulN (ESR.var (by rw [hl1 23 (by decide)]; exact h23))
        (ESR.var (by rw [hl1 11 (by decide)]; exact l11)) (hWd _ (by omega))) (hWd _ (by omega))
  refine IEnds.setG (x := 25) e25 (by unfold h2cTm; simp only [Expr.cost]; omega) fun σ2 h25 hl2 hm2 => ?_
  have hI2 : H2CI2 D r0 m rr 0 σ2 r := by
    refine ⟨?_, ?_, ?_, ?_, h25⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl2 y (by omega), hl1 y (by omega)]
    · rw [hm2, hm1]; exact hCW
    · rw [hl2 22 (by decide), hl1 22 (by decide), h22]
    · rw [hl2 24 (by decide), h24]
  refine (h2c_loop2 hK hm hrr hI2).mono (by unfold h2cTm; simp only [Expr.cost]; omega) ?_
  rintro σ' r' ⟨hq, hag⟩
  have hag1 : H2CAg {24} σ σ1 := H2CAg.of_set (by simp) hl1
  have hag2 : H2CAg {25} σ1 σ2 := H2CAg.of_set (by simp) hl2
  have hag12 : H2CAg {24,25} σ σ2 := hag1.trans hag2 (by decide)
  have hall : H2CAg {19,20,21,22,24,25,26,27,28} σ σ' := hag12.trans hag (by decide)
  have hl : ∀ y, y ∉ ({19,20,21,22,24,25,26,27,28} : Finset ℕ) → σ'.loc y = σ.loc y := hall
  have e : D.idx (m+1) 0 0 0 = D.idx m (2^D.k*2^D.k) 0 0 := h2ca_idx_m.symm
  refine ⟨⟨?_, ?_, ?_⟩, hall⟩
  · refine hL.of_loc fun y hy => ?_
    rw [hl y (by simp; omega)]
  · rw [e]; exact hq.2.1
  · rw [e, hq.2.2.1]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `m` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The invariant of the zero loop. -/
def H2CIz (D : H2CD) (r0 : Set ℤ) (m z : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2CL σ D ∧ H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0 + z) σ.mem r ∧
  σ.loc 22 = ((D.tb+(D.idx m 0 0 0 + z) : ℕ) : ℤ)

theorem H2CIz.upd {D r0 m z σ r} (h : H2CIz D r0 m z σ r) (x : ℕ) (hx : 18 ≤ x) (h22' : x ≠ 22)
    (v : ℤ) : H2CIz D r0 m z ⟨Function.update σ.loc x v, σ.mem⟩ r := by
  obtain ⟨a, b, c'⟩ := h
  refine ⟨fun i hi => ?_, b, ?_⟩
  · show Function.update σ.loc x v i = _
    rw [Function.update_of_ne (by omega)]; exact a i hi
  · show Function.update σ.loc x v 22 = _
    rw [Function.update_of_ne (Ne.symm h22')]; exact c'

theorem h2cF_zero (D : H2CD) {m z : ℕ} (hneg : D.rkv m < 0)
    (hz : z < 2^D.k*2^D.k*(2^D.M*2^D.M)) : h2cF D (D.idx m 0 0 0 + z) = 0 := by
  unfold h2cF
  rw [h2ca_idx_zero3, (h2ca_dm (q := m) hz).1]
  unfold h2cV
  simp [hneg]

theorem h2c_roundz {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m z : ℕ} (hm : m < 2^(D.M+D.k)) (hneg : D.rkv m < 0)
    (hz : z < 2^D.k*2^D.k*(2^D.M*2^D.M)) {σ : State} {r : Set ℤ} (hI : H2CIz D r0 m z σ r) :
    IEnds lim P d h2q3k1atcZ σ r 20 (fun σ' r' => H2CIz D r0 m (z+1) σ' r' ∧ H2CAg {22} σ σ') := by
  obtain ⟨hL, hCW, h22⟩ := hI
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have h1w : (1 : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m 0 0 0 + z < 8^(D.M+D.k) := by
    have := h2ca_z_lt (NL := 2^(D.M+D.k)) (A := 2^D.M) (C := 2^D.k*2^D.k) hm hz
    rwa [h2ca_eight] at this
  have hsp8 := hK.space_tb
  have hb : D.tb+(D.idx m 0 0 0 + z) < lim.space := by omega
  refine IEnds.l2vsSeq (T₁ := 10) (Q₁ := fun σ' r' => σ'.loc = σ.loc ∧
    H2CW (h2cF D) D.μ0 r0 D.tb (D.idx m 0 0 0 + z+1) σ'.mem r') ?_ ?_ (by omega)
  · refine IEnds.h2cStore hCW (ESR.var h22) ?_ hb (by simp only [Expr.cost]; omega)
    rw [h2cF_zero D hneg hz]
    exact ESR.const h0w
  · rintro σ' r' ⟨hl, hW'⟩
    refine IEnds.h2cPtr (w := D.tb+(D.idx m 0 0 0 + z)) (by rw [hl]; exact h22) (by omega) h1w hsw
      (by omega) fun σ'' h22'' hl'' hm'' => ?_
    refine ⟨⟨?_, ?_, ?_⟩, fun y hy => by rw [hl'' y (by simpa using hy), hl]⟩
    · refine hL.of_loc fun y hy => ?_
      rw [hl'' y (by omega), hl]
    · rw [hm'']; exact hW'
    · rw [h22'']; push_cast; ring

/-- The time of the zero loop. -/
def h2cTz (S : ℕ) : ℕ := S*28+6

theorem h2c_loopz {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m : ℕ} (hm : m < 2^(D.M+D.k)) (hneg : D.rkv m < 0)
    {σ : State} {r : Set ℤ} (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d (Stmt.for 19 (v 16) h2q3k1atcZ) σ r (h2cTz (2^D.k*2^D.k*(2^D.M*2^D.M)))
      (fun σ' r' => H2CI1 D r0 (m+1) σ' r' ∧ H2CAg {19,22} σ σ') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_S3_le D.M D.k
  have hsp8 := hK.space_tb
  have hI0 : H2CIz D r0 m 0 σ r := by
    obtain ⟨a, b, c'⟩ := hI
    exact ⟨a, by simpa using b, by simpa using c'⟩
  have key : IEnds lim P d (Stmt.for 19 (v 16) h2q3k1atcZ) σ r (h2cTz (2^D.k*2^D.k*(2^D.M*2^D.M)))
      (fun σ' r' => H2CIz D r0 m (2^D.k*2^D.k*(2^D.M*2^D.M)) σ' r' ∧ H2CAg {19,22} σ σ') := by
    refine h2c_for (i := 19) (n := 2^D.k*2^D.k*(2^D.M*2^D.M)) (B := 20)
      (fun z σ' r' => H2CIz D r0 m z σ' r' ∧ H2CAg {19,22} σ σ')
      ⟨hI0.upd 19 (by omega) (by omega) _, fun y hy => by
        show Function.update σ.loc 19 0 y = _
        rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
      (le_of_eq (by unfold h2cTz; simp only [Expr.cost]; try ring))
    · intro j σ' r' z hq
      exact ⟨hq.1.upd 19 (by omega) (by omega) z, hq.2.upd (by simp) z⟩
    · intro j σ' r' hj h19 hq
      refine (h2c_roundz hK hm hneg hj hq.1).mono le_rfl ?_
      rintro σ'' r'' ⟨a, c'⟩
      exact ⟨by rw [c' 19 (by decide)]; exact h19, a, hq.2.trans c' (by decide)⟩
    · intro j σ' r' hj hq
      have l16 : σ'.loc 16 = ((2^D.k*2^D.k*(2^D.M*2^D.M) : ℕ) : ℤ) := by
        simpa [frame] using hq.1.1.l (i := 16) (by decide)
      exact ESR.var l16
    · exact le_trans (by exact_mod_cast (by omega : 2^D.k*2^D.k*(2^D.M*2^D.M) ≤ lim.space)) hsw
  refine key.mono le_rfl ?_
  rintro σ' r' ⟨⟨a, b, c'⟩, hag⟩
  have e : D.idx (m+1) 0 0 0 = D.idx m 0 0 0 + 2^D.k*2^D.k*(2^D.M*2^D.M) := h2ca_idx_z.symm
  exact ⟨⟨a, by rw [e]; exact b, by rw [e]; exact c'⟩, hag⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the `m` round and loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

/-- The time of one `m` round. -/
def h2cT1 (A C : ℕ) : ℕ := h2cTz (C*(A*A))+h2cTm A C+40

theorem h2c_round1 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {m : ℕ} (hm : m < 2^(D.M+D.k)) {σ : State} {r : Set ℤ}
    (h18 : σ.loc 18 = (m : ℤ)) (hI : H2CI1 D r0 m σ r) :
    IEnds lim P d h2q3k1atcR1 σ r (h2cT1 (2^D.M) (2^D.k*2^D.k)) (fun σ' r' =>
      σ'.loc 18 = (m : ℤ) ∧ H2CI1 D r0 (m+1) σ' r' ∧
      H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ') := by
  have hI0 := hI
  obtain ⟨hL, hCW, h22⟩ := hI
  have l3 : σ.loc 3 = D.rk := by simpa [frame] using hL.l (i := 3) (by decide)
  have hrk := hK.rk m hm
  have hsw := hK.std.space_le
  have h100 := hK.std.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h100
  have hlen : D.idx m 0 0 0 < 8^(D.M+D.k) := by
    have := h2ca_z_lt (NL := 2^(D.M+D.k)) (A := 2^D.M) (C := 2^D.k*2^D.k) hm
      (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
        (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) (z := 0)
    rw [h2ca_eight] at this
    simpa using this
  have hsp8 := hK.space_tb
  have hrksp : D.rk+m < lim.space := by
    have := hK.e_rk; have := hK.space; have := Nat.two_pow_pos D.M
    have : m < 2^(D.M+D.k) := hm
    omega
  have hrko : D.tb+D.idx m 0 0 0 ≤ D.rk+m := by have := hK.o_rk; omega
  obtain ⟨hrm, hrl⟩ := hCW.ld hrko hrk.2.1
  have e23 : ESR lim σ r (M (v 3 +' v 18)) (D.rkv m) := by
    have := ESR.load (ESR.addN (ESR.var l3) (ESR.var h18) (hWd _ hrksp.le)) hrksp hrm hrl
    rwa [hrk.1] at this
  refine IEnds.setG (x := 23) e23 (by unfold h2cT1; simp only [Expr.cost]; omega)
    fun σ1 h23 hl1 hm1 => ?_
  have hI1 : H2CI1 D r0 m σ1 r := by
    refine ⟨hL.of_loc fun y hy => ?_, by rw [hm1]; exact hCW, ?_⟩
    · rw [hl1 y (by omega)]
    · rw [hl1 22 (by decide)]; exact h22
  have hag1 : H2CAg {23} σ σ1 := H2CAg.of_set (by simp) hl1
  refine IEnds.l2vsIteLt (ESR.var h23) (ESR.const h0w) (fun hneg => ?_) (fun hnn => ?_)
    (by unfold h2cT1; simp only [Expr.cost, Cond.cost]; omega)
  · have hneg' : D.rkv m < 0 := by simpa using hneg
    refine (h2c_loopz hK hm hneg' hI1).mono (by unfold h2cT1; simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hq, hag⟩
    have hall : H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ' :=
      hag1.trans hag (by decide)
    exact ⟨by rw [hall 18 (by decide)]; exact h18, hq, hall⟩
  · have hnn' : 0 ≤ D.rkv m := by simpa using hnn
    have hrr : D.rkv m = ((D.rkv m).toNat : ℤ) := (Int.toNat_of_nonneg hnn').symm
    refine (h2c_main hK hm hrr (by rw [h23]; exact hrr) hI1).mono
      (by unfold h2cT1; simp only [Expr.cost]; omega) ?_
    rintro σ' r' ⟨hq, hag⟩
    have hall : H2CAg {19,20,21,22,23,24,25,26,27,28} σ σ' :=
      hag1.trans hag (by decide)
    exact ⟨by rw [hall 18 (by decide)]; exact h18, hq, hall⟩

/-- The time of the `m` loop. -/
def h2cTL (NL A C : ℕ) : ℕ := NL*(h2cT1 A C+8)+6

theorem h2c_loop1 {lim : Limits} {P : Program} {d : ℕ} {D : H2CD} {r0 : Set ℤ}
    (hK : H2CK lim D r0) {σ : State} {r : Set ℤ} (hI : H2CI1 D r0 0 σ r) :
    IEnds lim P d (Stmt.for 18 (v 13) h2q3k1atcR1) σ r
      (h2cTL (2^(D.M+D.k)) (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (2^(D.M+D.k)) σ' r') := by
  have hsw := hK.std.space_le
  have hAs := h2ca_L_le D.M D.k
  have hsp8 := hK.space_tb
  have key : IEnds lim P d (Stmt.for 18 (v 13) h2q3k1atcR1) σ r
      (h2cTL (2^(D.M+D.k)) (2^D.M) (2^D.k*2^D.k))
      (fun σ' r' => H2CI1 D r0 (2^(D.M+D.k)) σ' r' ∧
        H2CAg {18,19,20,21,22,23,24,25,26,27,28} σ σ') := by
    refine h2c_for (i := 18) (n := 2^(D.M+D.k)) (B := h2cT1 (2^D.M) (2^D.k*2^D.k))
      (fun m σ' r' => H2CI1 D r0 m σ' r' ∧ H2CAg {18,19,20,21,22,23,24,25,26,27,28} σ σ')
      ⟨hI.upd 18 (by omega) (by omega) _, fun y hy => by
        show Function.update σ.loc 18 0 y = _
        rw [Function.update_of_ne (by simp at hy; exact hy.1)]⟩ ?_ ?_ ?_ ?_
      (le_of_eq (by unfold h2cTL; simp only [Expr.cost]; try ring))
    · intro j σ' r' z hq
      exact ⟨hq.1.upd 18 (by omega) (by omega) z, hq.2.upd (by simp) z⟩
    · intro j σ' r' hj h18 hq
      refine (h2c_round1 hK hj h18 hq.1).mono le_rfl ?_
      rintro σ'' r'' ⟨a, b, c'⟩
      exact ⟨a, b, hq.2.trans c' (by decide)⟩
    · intro j σ' r' hj hq
      have l13 : σ'.loc 13 = ((2^(D.M+D.k) : ℕ) : ℤ) := by
        simpa [frame] using hq.1.1.l (i := 13) (by decide)
      exact ESR.var l13
    · exact le_trans (by exact_mod_cast (by omega : 2^(D.M+D.k) ≤ lim.space)) hsw
  exact key.mono le_rfl fun σ' r' h => h.1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the postcondition from the written prefix
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_post_cell {lim : Limits} {D : H2CD} {r0 : Set ℤ} (hK : H2CK lim D r0) {mem : ℕ → ℤ}
    (hμ : ∀ y, (y < D.scr ∨ D.scr+2*(2^D.M+3*D.M) ≤ y) → D.μ0 y = mem y) {μ' : ℕ → ℤ}
    {r' : Set ℤ} (hW : H2CW (h2cF D) D.μ0 r0 D.tb (8^(D.M+D.k)) μ' r') :
    ∀ m < 2^(D.M+D.k), ∀ nb < 2^D.k, ∀ a < 2^D.k, ∀ h1 < 2^D.M, ∀ h2 < 2^D.M,
      μ' (D.tb+(m*4^(D.M+D.k)+(nb*2^D.k+a)*4^D.M+h1*2^D.M+h2)) =
        if D.rkv m < 0 then 0 else
          mem (D.gt+(D.rkv m).toNat*2^D.M+(if D.side = 1 then h2 else h1)) *
          mem (D.src+((((D.rkv m).toNat*2^D.k+nb)*2^D.k+a)*4^D.M+(h1 ^^^ D.s)+
            2^D.M*(h2 ^^^ D.t))) := by
  intro m hm nb hnb a ha h1 hh1 h2 hh2
  have hc := h2ca_c_lt hnb ha
  rw [h2ca_idx_spec]
  have hlt : D.idx m (nb*2^D.k+a) h1 h2 < 8^(D.M+D.k) := by
    have := h2ca_idx_lt (NL := 2^(D.M+D.k)) hm hc hh1 hh2
    rwa [h2ca_eight] at this
  have hcell := (hW.1 _ hlt).1
  rw [h2cF_idx D hc hh1 hh2] at hcell
  rw [hcell]
  by_cases hneg : D.rkv m < 0
  · simp [h2cV, hneg]
  · have hnn : 0 ≤ D.rkv m := not_lt.mp hneg
    have hrk := hK.rk m hm
    have hrB : (D.rkv m).toNat < D.B := by
      have := hrk.2.2; omega
    have hx : (if D.side = 1 then h2 else h1) < 2^D.M := by split_ifs <;> assumption
    generalize hxe : (if D.side = 1 then h2 else h1) = x at hx
    have hGlt := h2ca_rA_lt hrB hx
    have hG := hK.gt _ hGlt
    have hGe : D.gt+(D.rkv m).toNat*2^D.M+x = D.gt+((D.rkv m).toNat*2^D.M+x) := by omega
    have hGsc : D.gt+((D.rkv m).toNat*2^D.M+x) < D.scr := by have := hK.e_gt; omega
    have hx1 : (h1 ^^^ D.s) < 2^D.M := h2ca_xor_lt hh1 hK.s_lt
    have hx2 : (h2 ^^^ D.t) < 2^D.M := h2ca_xor_lt hh2 hK.t_lt
    have hSlt := h2ca_src_lt (rr := (D.rkv m).toNat) (B := D.B) (C := 2^D.k*2^D.k) (A := 2^D.M)
      (c := nb*2^D.k+a) hrB hc hx1 hx2
    rw [← h2ca_four] at hSlt
    have hSsc : D.src+(((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t)) < D.scr := by have := hK.e_src; omega
    rw [h2ca_src_spec]
    have hSe : D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t) = D.src+(((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+
        (h1 ^^^ D.s)+2^D.M*(h2 ^^^ D.t)) := by omega
    have hSsc' : D.src+((D.rkv m).toNat*(2^D.k*2^D.k)+(nb*2^D.k+a))*(2^D.M*2^D.M)+(h1 ^^^ D.s)+
        2^D.M*(h2 ^^^ D.t) < D.scr := by rw [hSe]; exact hSsc
    have hmS := (hμ _ (Or.inl hSsc')).symm
    have hmG := (hμ (D.gt+(D.rkv m).toNat*2^D.M+x) (Or.inl (by omega))).symm
    simp only [h2cV, if_neg hneg, hxe]
    rw [hmS, hmG, hGe]
    rcases hG.2 with h | h <;> simp [h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the time bound
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2c_time {NL A C : ℕ} (hNL : 1 ≤ NL) (hA : 1 ≤ A) (hC : 1 ≤ C) :
    h2cTL NL A C ≤ 300*(NL*(C*(A*A))) := by
  have hAA : 1 ≤ A*A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hS : 1 ≤ C*(A*A) := Nat.mul_le_mul hC hAA
  have hN : 1 ≤ NL*(C*(A*A)) := Nat.mul_le_mul hNL hS
  have h3 : h2cT3 A ≤ 128*(A*A) := by
    unfold h2cT3; nlinarith
  have h2 : h2cT2 A C ≤ 152*(C*(A*A)) := by
    unfold h2cT2; nlinarith
  have h1 : h2cT1 A C ≤ 256*(C*(A*A)) := by
    unfold h2cT1 h2cTm h2cTz; nlinarith
  unfold h2cTL
  nlinarith

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the procedure body (setup, two `xor` calls, loops)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_pow_get {μ : ℕ → ℤ} {pw n i : ℕ} (hpw : Seg μ pw (powList 2 n)) (hi : i < n) :
    μ (pw+i) = ((2^i : ℕ) : ℤ) := by
  have := hpw i (by simpa [powList] using hi)
  simpa [powList] using this

theorem h2c_pow_seg {μ : ℕ → ℤ} {pw n m : ℕ} (hpw : Seg μ pw (powList 2 n)) (hm : m ≤ n) :
    Seg μ pw (powList 2 m) := by
  intro i hi
  have := hpw i (by simp [powList] at hi ⊢; omega)
  simpa [powList] using this

theorem h2c_dense {r : Set ℤ} {b n : ℕ} {N : ℤ} (hN : N = (n : ℤ)) (h : oracleLightDenseSpan r (b : ℤ) N) :
    ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r := fun i hi => by
  have := h (i : ℤ) (by positivity) (by rw [hN]; exact_mod_cast hi)
  simpa using this

theorem h2c_dense' {r : Set ℤ} {b n : ℕ} {N : ℤ} (hN : N = (n : ℤ))
    (h : ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r) : oracleLightDenseSpan r (b : ℤ) N := by
  intro i hi0 hi1
  lift i to ℕ using hi0
  rw [hN] at hi1
  simpa using h i (by exact_mod_cast hi1)

theorem h2c_stage {n : ℕ} {σ σ' : State} {D : H2CD} {z : ℤ} (hn : H2CLn n σ D)
    (hz : frame (h2cLst D) n = z) (h : σ'.loc n = z) (hl : ∀ y, y ≠ n → σ'.loc y = σ.loc y) :
    H2CLn (n+1) σ' D := fun i hi => by
  by_cases e : i = n
  · subst e; rw [h, hz]
  · rw [hl i e]; exact hn i (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the facts after the two `xor` calls
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2c_K {lim : Limits} {M k tb rk src gt s t pw scr side B : ℕ} {rkv mem μ1 μ2 : ℕ → ℤ}
    {live r1 r2 : Set ℤ} (hS : Std lim) (hw : ((2^(3*(M+k)+3) : ℕ) : ℤ) ≤ lim.word)
    (hs : s < 2^M) (ht : t < 2^M) (hside : side ≤ 1)
    (hrk : ∀ m < 2^(M+k), mem (rk+m) = rkv m ∧ rkv m < (B : ℤ))
    (hrkd : oracleLightDenseSpan live (rk : ℤ) ((2 : ℤ)^(M+k)))
    (hsrcd : oracleLightDenseSpan live (src : ℤ) ((B : ℤ)*(4 : ℤ)^(M+k)))
    (hgtd : oracleLightDenseSpan live (gt : ℤ) ((B : ℤ)*(2 : ℤ)^M))
    (hgate : ∀ i < B*2^M, mem (gt+i) = 0 ∨ mem (gt+i) = 1)
    (o_rk : tb+8^(M+k) ≤ rk) (o_src : tb+8^(M+k) ≤ src) (o_gt : tb+8^(M+k) ≤ gt)
    (o_scr : tb+8^(M+k) ≤ scr) (e_rk : rk+2^(M+k) ≤ scr) (e_src : src+B*4^(M+k) ≤ scr)
    (e_gt : gt+B*2^M ≤ scr) (hsp : scr+2*(2^M+3*M) ≤ lim.space) (hsptb : tb+8^(M+k) ≤ lim.space)
    (hR1 : (∀ y, Outside scr (2^M+3*M) y → μ1 y = mem y) ∧ live ⊆ r1 ∧
      oracleLightDenseSpan r1 (scr : ℤ) ((2^M : ℕ) : ℤ) ∧ ∀ h < 2^M, μ1 (scr+h) = ((h ^^^ s : ℕ) : ℤ))
    (hR2 : (∀ y, Outside (scr+(2^M+3*M)) (2^M+3*M) y → μ2 y = μ1 y) ∧ r1 ⊆ r2 ∧
      oracleLightDenseSpan r2 ((scr+(2^M+3*M) : ℕ) : ℤ) ((2^M : ℕ) : ℤ) ∧
      ∀ h < 2^M, μ2 (scr+(2^M+3*M)+h) = ((h ^^^ t : ℕ) : ℤ)) :
    H2CK lim ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩ r2 ∧
      (∀ y, (y < scr ∨ scr+2*(2^M+3*M) ≤ y) → μ2 y = mem y) ∧ live ⊆ r2 := by
  have hpos := Nat.two_pow_pos M
  have hfr : ∀ y, (y < scr ∨ scr+2*(2^M+3*M) ≤ y) → μ2 y = mem y := fun y hy => by
    rw [hR2.1 y (by unfold Outside; omega), hR1.1 y (by unfold Outside; omega)]
  have hsub : live ⊆ r2 := hR1.2.1.trans hR2.2.1
  have hrk' := h2c_dense (b := rk) (n := 2^(M+k)) (N := (2 : ℤ)^(M+k)) (by push_cast; rfl) hrkd
  have hsrc' := h2c_dense (b := src) (n := B*4^(M+k)) (N := (B : ℤ)*(4 : ℤ)^(M+k))
    (by push_cast; rfl) hsrcd
  have hgt' := h2c_dense (b := gt) (n := B*2^M) (N := (B : ℤ)*(2 : ℤ)^M) (by push_cast; rfl) hgtd
  have hx1 := h2c_dense (b := scr) (n := 2^M) (N := ((2^M : ℕ) : ℤ)) rfl hR1.2.2.1
  have hx2 := h2c_dense (b := scr+(2^M+3*M)) (n := 2^M) (N := ((2^M : ℕ) : ℤ)) rfl hR2.2.2.1
  refine ⟨⟨hS, hw, hs, ht, hside, fun m hm => ?_, fun i hi => hsub (hsrc' i hi),
    fun i hi => ⟨hsub (hgt' i hi), ?_⟩, fun h hh => ?_, fun h hh => ?_, o_rk, o_src, o_gt, o_scr,
    e_rk, e_src, e_gt, hsp, hsptb⟩, hfr, hsub⟩
  · have hm : m < 2^(M+k) := hm
    refine ⟨?_, hsub (hrk' m hm), (hrk m hm).2⟩
    show μ2 (rk+m) = rkv m
    rw [hfr (rk+m) (Or.inl (by omega)), (hrk m hm).1]
  · have hi : i < B*2^M := hi
    show μ2 (gt+i) = 0 ∨ μ2 (gt+i) = 1
    rw [hfr (gt+i) (Or.inl (by omega))]; exact hgate i hi
  · have hh : h < 2^M := hh
    refine ⟨?_, hR2.2.1 (hx1 h hh)⟩
    show μ2 (scr+h) = _
    rw [hR2.1 (scr+h) (by unfold Outside; omega), hR1.2.2.2 h hh]
  · have hh : h < 2^M := hh
    exact ⟨hR2.2.2.2 h hh, hx2 h hh⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop`, the procedure (setup and two `xor` calls)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2c_run {c0 x p : ℕ} {P : Program} (hbody : P[p]? = some (h2q3k1atcBody x))
    (hX : H2Q3K1atXorSpec c0 x P) : H2Q3K1atCellsSpec (2*c0+500) p P := by
  intro lim d M k tb rk src gt s t pw scr side B rkv mem live hS hd hw hs ht hside hseg hden hrk
    hrkd hsrcd hgtd hgate o_pw o_rk o_src o_gt e_pw e_rk e_src e_gt hsp hsptb
  refine IMeets.of_body hbody ?_
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hWd : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hA8 := h2ca_a_le M k
  have hAA8 := h2ca_sq_le M k
  have hK8 := h2ca_k_le M k
  have hL8 := h2ca_L_le M k
  have hS8 := h2ca_S3_le M k
  have hpos := Nat.two_pow_pos M
  have hspM : scr+(2^M+3*M) ≤ lim.space := by omega
  have hTL := h2c_time (NL := 2^(M+k)) (A := 2^M) (C := 2^k*2^k) (Nat.two_pow_pos _)
    hpos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))
  rw [h2ca_eight] at hTL
  have hXb : c0*((M+1)*2^M) ≤ c0*((M+k+1)*8^(M+k)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  have h8pos : 1 ≤ 8^(M+k) := Nat.one_le_pow _ _ (by norm_num)
  refine IEnds.mono (T := 110 + 2*(c0*((M+1)*2^M)) +
    h2cTL (2^(M+k)) (2^M) (2^k*2^k)) ?_ ?_ (fun _ _ h => h)
  swap
  · clear * - hTL hXb h8pos
    have h1 : 8^(M+k) ≤ (M+k+1)*8^(M+k) := Nat.le_mul_of_pos_left _ (by omega)
    have e : (2*c0+500)*((M+k+1)*8^(M+k)) =
      2*(c0*((M+k+1)*8^(M+k))) + 500*((M+k+1)*8^(M+k)) := by ring
    rw [e]
    omega
  unfold h2q3k1atcBody
  -- the powers
  have hpw := fun i (hi : i < M+k+1) => h2c_pow_get hseg hi
  have hpwd := h2c_dense (b := pw) (n := M+k+1) (N := (M : ℤ)+k+1) (by push_cast; ring) hden
  -- the locals
  let D0 : H2CD := ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, mem⟩
  have L0 : H2CLn 11 ⟨frame [(M : ℤ),(k : ℤ),(tb : ℤ),(rk : ℤ),(src : ℤ),(gt : ℤ),(s : ℤ),(t : ℤ),
      (pw : ℤ),(scr : ℤ),(side : ℤ)], mem⟩ D0 := fun i hi => by
    interval_cases i <;> rfl
  have hspc : ∀ z : ℕ, z ≤ 8^(M+k) → z ≤ lim.space := fun z hz => by omega
  -- set 11
  refine IEnds.setG (x := 11) (z := ((2^M : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (z := (pw : ℤ)) (L0 8 (by decide))) (ESR.var (z := (M : ℤ)) (L0 0 (by decide)))
      (hWd _ (by omega))) (by omega) (hpw M (by omega)) (hpwd M (by omega)))
    (by simp only [Expr.cost]; omega) fun σ1 g1 hl1 hm1 => ?_
  have L1 := h2c_stage L0 (D := D0) rfl g1 hl1
  -- set 12
  refine IEnds.setG (x := 12) (z := ((2^k : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.var (z := (pw : ℤ)) (L1 8 (by decide))) (ESR.var (z := (k : ℤ)) (L1 1 (by decide)))
      (hWd _ (by omega))) (by omega) (by rw [hm1]; exact hpw k (by omega)) (hpwd k (by omega)))
    (by simp only [Expr.cost]; omega) fun σ2 g2 hl2 hm2 => ?_
  have L2 := h2c_stage L1 (D := D0) rfl g2 hl2
  -- set 13
  refine IEnds.setG (x := 13) (z := ((2^(M+k) : ℕ) : ℤ))
    (ESR.load (ESR.addN (ESR.addN (ESR.var (z := (pw : ℤ)) (L2 8 (by decide))) (ESR.var (z := (M : ℤ)) (L2 0 (by decide)))
      (hWd _ (by omega))) (ESR.var (z := (k : ℤ)) (L2 1 (by decide))) (hWd _ (by omega))) (by omega)
      (by rw [hm2, hm1, Nat.add_assoc]; exact hpw (M+k) (by omega))
      (by rw [Nat.add_assoc]; exact hpwd (M+k) (by omega)))
    (by simp only [Expr.cost]; omega) fun σ3 g3 hl3 hm3 => ?_
  have L3 := h2c_stage L2 (D := D0) rfl g3 hl3
  -- set 14, 15, 16
  refine IEnds.setG (x := 14) (z := ((2^M*2^M : ℕ) : ℤ))
    (ESR.mulN (ESR.var (z := ((2^M : ℕ) : ℤ)) (L3 11 (by decide))) (ESR.var (z := ((2^M : ℕ) : ℤ)) (L3 11 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ4 g4 hl4 hm4 => ?_
  have L4 := h2c_stage L3 (D := D0) rfl g4 hl4
  refine IEnds.setG (x := 15) (z := ((2^k*2^k : ℕ) : ℤ))
    (ESR.mulN (ESR.var (z := ((2^k : ℕ) : ℤ)) (L4 12 (by decide))) (ESR.var (z := ((2^k : ℕ) : ℤ)) (L4 12 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ5 g5 hl5 hm5 => ?_
  have L5 := h2c_stage L4 (D := D0) rfl g5 hl5
  refine IEnds.setG (x := 16) (z := ((2^k*2^k*(2^M*2^M) : ℕ) : ℤ))
    (by
      rw [← h2ca_sqL]
      exact ESR.mulN (ESR.var (z := ((2^(M+k) : ℕ) : ℤ)) (L5 13 (by decide)))
        (ESR.var (z := ((2^(M+k) : ℕ) : ℤ)) (L5 13 (by decide)))
        (hWd _ (by rw [h2ca_sqL]; omega)))
    (by simp only [Expr.cost]; omega) fun σ6 g6 hl6 hm6 => ?_
  have L6 := h2c_stage L5 (D := D0) rfl g6 hl6
  refine IEnds.setG (x := 17) (z := ((scr+(2^M+3*M) : ℕ) : ℤ))
    (by
      rw [show scr+(2^M+3*M) = scr+2^M+M+M+M by omega]
      exact ESR.addN (ESR.addN (ESR.addN (ESR.addN (ESR.var (z := (scr : ℤ)) (L6 9 (by decide)))
        (ESR.var (z := ((2^M : ℕ) : ℤ)) (L6 11 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
        (ESR.var (z := (M : ℤ)) (L6 0 (by decide))) (hWd _ (by omega)))
    (by simp only [Expr.cost]; omega) fun σ7 g7 hl7 hm7 => ?_
  have L7 := h2c_stage L6 (D := D0) rfl g7 hl7
  have hmem7 : σ7.mem = mem := by rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have hdep : d < lim.depth := by omega
  have hw1 : ((2^(M+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw
  have hseg1 : Seg mem pw (powList 2 (M+1)) := h2c_pow_seg hseg (by omega)
  have hden1 : oracleLightDenseSpan live (pw : ℤ) ((M : ℤ)+1) := fun i h0 h1 =>
    hden i h0 (by have : (0 : ℤ) ≤ k := by positivity
                  linarith)
  -- call 1
  have hc1 := hX lim (d+1) M s pw scr σ7.mem live hS (by omega) hw1 hs (by rw [hmem7]; exact hseg1)
    hden1 (Or.inl (by omega)) (by omega) (by omega)
  refine IEnds.callG (x := 29) hc1
    (.cons (ESR.var (z := (M : ℤ)) (L7 0 (by decide)))
      (.cons (ESR.var (z := (s : ℤ)) (L7 6 (by decide)))
        (.cons (ESR.var (z := (pw : ℤ)) (L7 8 (by decide)))
          (.cons (ESR.var (z := (scr : ℤ)) (L7 9 (by decide))) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret μ1 r1 hR1 σ8 g8 hl8 hm8
  rw [hmem7] at hR1
  have L8 : H2CLn 18 σ8 D0 := fun i hi => by rw [hl8 i (by omega)]; exact L7 i hi
  -- call 2
  have hpwf : ∀ i, i < M+1 → μ1 (pw+i) = mem (pw+i) := fun i hi =>
    hR1.1 _ (by unfold Outside; omega)
  have hseg2 : Seg σ8.mem pw (powList 2 (M+1)) := by
    rw [hm8]; intro i hi
    rw [hpwf i (by simp [powList] at hi; omega)]; exact hseg1 i hi
  have hden2 : oracleLightDenseSpan r1 (pw : ℤ) ((M : ℤ)+1) := fun i h0 h1 =>
    hR1.2.1 (hden1 i h0 h1)
  have hc2 := hX lim (d+1) M t pw (scr+(2^M+3*M)) σ8.mem r1 hS (by omega) hw1 ht hseg2 hden2
    (Or.inl (by omega)) (by omega) (by omega)
  refine IEnds.callG (x := 29) hc2
    (.cons (ESR.var (z := (M : ℤ)) (L8 0 (by decide)))
      (.cons (ESR.var (z := (t : ℤ)) (L8 7 (by decide)))
        (.cons (ESR.var (z := (pw : ℤ)) (L8 8 (by decide)))
          (.cons (ESR.var (z := ((scr+(2^M+3*M) : ℕ) : ℤ)) (L8 17 (by decide))) .nil)))) hdep
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega) ?_
  intro ret2 μ2 r2 hR2 σ9 g9 hl9 hm9
  rw [hm8] at hR2
  have L9 : H2CLn 18 σ9 D0 := fun i hi => by rw [hl9 i (by omega)]; exact L8 i hi
  obtain ⟨hK, hfr, hsub⟩ := h2c_K hS hw hs ht hside hrk hrkd hsrcd hgtd hgate o_rk o_src o_gt
    (by omega) e_rk e_src e_gt hsp hsptb hR1 hR2
  -- set 22
  refine IEnds.setG (x := 22) (z := (tb : ℤ)) (ESR.var (z := (tb : ℤ)) (L9 2 (by decide)))
    (by simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega)
    fun σ10 g10 hl10 hm10 => ?_
  have L10 : H2CLn 18 σ10 D0 := fun i hi => by rw [hl10 i (by omega)]; exact L9 i hi
  have hI : H2CI1 ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩ r2 0 σ10 r2 := by
    refine ⟨L10, ?_, ?_⟩
    · have e0 : h2caIdx (2^k*2^k) (2^M) 0 0 0 0 = 0 := by simp [h2caIdx]
      show H2CW _ μ2 r2 tb (h2caIdx (2^k*2^k) (2^M) 0 0 0 0) σ10.mem r2
      rw [e0]
      exact H2CW.start (fun y => by rw [hm10, hm9]) subset_rfl
    · have e0 : h2caIdx (2^k*2^k) (2^M) 0 0 0 0 = 0 := by simp [h2caIdx]
      show σ10.loc 22 = ((tb + h2caIdx (2^k*2^k) (2^M) 0 0 0 0 : ℕ) : ℤ)
      rw [g10, e0]; simp
  have hloop := h2c_loop1 (P := P) (d := d) hK hI
  refine hloop.mono ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · rintro σ' r' ⟨-, hW, -⟩
    have e8 : h2caIdx (2^k*2^k) (2^M) (2^(M+k)) 0 0 0 = 8^(M+k) := by
      rw [← h2ca_eight]; simp [h2caIdx]
    have hW' : H2CW (h2cF ⟨M, k, tb, rk, src, gt, s, t, pw, scr, side, B, rkv, μ2⟩) μ2 r2 tb
        (8^(M+k)) σ'.mem r' := by
      rw [← e8]; exact hW
    refine ⟨fun y hy hy2 => ?_, hsub.trans hW'.2.2, ?_, ?_⟩
    · rw [hW'.2.1 y (by unfold Outside at hy; omega)]; exact hfr y hy2
    · exact h2c_dense' (b := tb) (n := 8^(M+k)) (N := (8 : ℤ)^(M+k)) (by push_cast; rfl)
        (fun i hi => (hW'.1 i hi).2)
    · exact h2c_post_cell hK (mem := mem) hfr hW'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_cellsLoop` (done)

The procedure builds `X1[h] = h ^^^ s` and `X2[h] = h ^^^ t` by two calls to the installed `xor`
(at `scr` and `scr+2^M+3M`), then runs four nested loops `(m, c, h1, h2)` writing the cells in flat
order from `tb`. A cell is `0` when `rk[m] < 0` or the gate is `0`, else the source cell (the gate
is `0` or `1`). The loop invariant `H2CW` is "the flat prefix `tb … tb+len-1` carries `h2cF`", one
`h2c_for` wrapper per level (`H2CI4, H2CI3, H2CI2, H2CI1, H2CIz`), with the frames `H2CAg`.
Cost `(2*c0+500)*((L+1)*8^L)`; depth `d+8`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- (cells loop) `h2q3k1at_cellsLoop`. -/
theorem h2q3k1at_cellsLoop_done : stub_pi% @h2q3k1at_cellsLoop.stmt := by
  intro c0 X
  refine ⟨2*c0+500, ⟨⟨fun A => h2q3k1atcLib X A, 1+X.len, fun A => ?_, ![0],
    fun A P b hown hinst _ => ?_⟩⟩⟩
  · simp [h2q3k1atcLib, X.hlen]; omega
  · have hb : A = b := by simpa using hown 0
    subst hb
    obtain ⟨h1, h2⟩ := h2Q3K_installed_append (l₁ := [h2q3k1atcBody (A+1+X.ent 0)])
      (l₂ := X.lib (A+1+X.ent 0)) hinst
    have h0 : P[A]? = some (h2q3k1atcBody (A+1+X.ent 0)) := by simpa using h1 0 (by simp)
    have hXs : H2Q3K1atXorSpec c0 (A+1+X.ent 0) P :=
      X.spec (A+1+X.ent 0) P (A+1) (fun i => by
        have : i = 0 := Subsingleton.elim i 0
        subst this; simp) (by simpa using h2) trivial
    exact h2c_run h0 hXs


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the leaf of rank `j` sits in the block of its mask (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem ord_leaf_card {I : Type*} [Fintype I] (leaf : I → Option (Bool × Bool)) :
    (ordinaryLeafSites leaf).card = Fintype.card I - (alignedBasePrivateSites leaf).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => (leaf i).isSome)
  have h2 : (Finset.univ.filter fun i => ¬ (leaf i).isSome = true) = alignedBasePrivateSites leaf := by
    ext i; simp [alignedBasePrivateSites]
  rw [h2] at h
  simp only [Finset.card_univ] at h
  unfold ordinaryLeafSites
  convert (Nat.eq_sub_of_add_eq h)

/-- The leaf of rank `j` has `card I - |mask|` ordinary sites, for every mask whose block holds `j`. -/
theorem ord_leaf_block {I G : Type*} [Fintype I] [LinearOrder I] (sites : G → Finset I)
    (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) (c : Fin (2 ^ Fintype.card I))
    (h1 : (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c.castSucc ≤ j.val)
    (h2 : j.val < (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c.succ) :
    (ordinaryLeafSites
      ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val).card =
      Fintype.card I - (alignedMaskCode.symm c).card := by
  set offs := alignedBlockOffsets (alignedMaskBlockSize sites cap) with hoffs
  set rk := alignedCappedBaseOffsetRank sites cap offs rfl with hrk
  set β := rk.symm j with hβ
  have hj : (rk β).val = j.val := by rw [hβ, Equiv.apply_symm_apply]
  have hrank := h2q3m2_rank_val sites cap offs rfl β
  have hj' : (alignedCappedBaseOffsetRank sites cap offs rfl β).val = j.val := hj
  rw [hj'] at hrank
  obtain ⟨hk1, hk2⟩ := h2q3m2_key_snd sites cap β
  set c0 := alignedMaskCode (alignedBasePrivateSites β.val) with hc0
  have hlt := (alignedCappedBaseOffsetKey sites cap β).2.isLt
  have hcode : (alignedCappedBaseOffsetKey sites cap β).1 = c0 := hk1
  have hs : offs.get c0.succ = offs.get c0.castSucc + alignedMaskBlockSize sites cap c0 :=
    alignedBlockOffsets_succ _ c0
  have hlt' : (alignedLabelRank _ (fun j : Fin (Fintype.card I - (alignedBasePrivateSites β.val).card) =>
        (β.val ((alignedOrdinarySiteRank (alignedBasePrivateSites β.val)).symm j).val).getD
          (false, false))).val < alignedMaskBlockSize sites cap c0 := by
    rw [← hk2]; exact hlt.trans_eq (by rw [hcode])
  have hmono : Monotone offs.get := Fin.monotone_iff_le_succ.mpr (by
    intro code; rw [alignedBlockOffsets_succ]; exact Nat.le_add_right _ _)
  have hlo : offs.get c0.castSucc ≤ j.val := by omega
  have hhi : j.val < offs.get c0.succ := by omega
  have hcc : c = c0 := by
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h) : c.val ≠ c0.val) with hl | hl
    · have : offs.get c.succ ≤ offs.get c0.castSucc := hmono (by
        simp only [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]; omega)
      omega
    · have : offs.get c0.succ ≤ offs.get c.castSucc := hmono (by
        simp only [Fin.le_def, Fin.val_succ, Fin.coe_castSucc]; omega)
      omega
  rw [ord_leaf_card, hcc, hc0, Equiv.symm_apply_apply]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the popcount of a mask code (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The number of ones of the binary expansion. -/
def ordPc : ℕ → ℕ
  | 0 => 0
  | m+1 => ordPc ((m+1)/2) + (m+1)%2
termination_by m => m
decreasing_by omega

theorem ordPc_rec (a : ℕ) : ordPc a = ordPc (a/2) + a%2 := by
  cases a with
  | zero => simp [ordPc]
  | succ m => rw [ordPc]

theorem ordPc_le (m : ℕ) : ordPc m ≤ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [ordPc]
    · rw [ordPc_rec]; have := ih (m/2) (by omega); omega

theorem ordPc_pow_add (m : ℕ) : ∀ a < 2^m, ordPc (2^m+a) = ordPc a + 1 := by
  induction m with
  | zero => intro a ha; obtain rfl : a = 0 := by omega
            simp [ordPc_rec 1, ordPc]
  | succ m ih =>
    intro a ha
    have h1 : (2^(m+1)+a)/2 = 2^m+a/2 := by rw [pow_succ]; omega
    have h2 : (2^(m+1)+a)%2 = a%2 := by rw [pow_succ]; omega
    rw [ordPc_rec (2^(m+1)+a), h1, h2, ih (a/2) (by rw [pow_succ] at ha; omega), ordPc_rec a]
    ring

theorem ordPc_le_log (n : ℕ) : ∀ m < 2^n, ordPc m ≤ n := by
  induction n with
  | zero => intro m hm; obtain rfl : m = 0 := by simpa using hm
            simp [ordPc]
  | succ n ih =>
    intro m hm
    rw [ordPc_rec]
    have := ih (m/2) (by rw [pow_succ] at hm; omega)
    omega

theorem ord_mono_le {offs : ℕ → ℕ} {P : ℕ} (h : ∀ m < P, offs m ≤ offs (m+1)) :
    ∀ m ≤ P, offs m ≤ offs P := by
  suffices ∀ d m, m + d = P → offs m ≤ offs P from fun m hm => this (P-m) m (by omega)
  intro d
  induction d with
  | zero => intro m hm; obtain rfl : m = P := by omega
            exact le_rfl
  | succ d ih => intro m hm; exact (h m (by omega)).trans (ih (m+1) (by omega))

theorem ordPc_sum (S : Finset ℕ) : ordPc (∑ k ∈ S, 2^k) = S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp [ordPc]
  | insert m S hlt ih =>
    have hm : m ∉ S := fun h => lt_irrefl _ (hlt m h)
    rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
    have hlt' : ∑ k ∈ S, 2^k < 2^m := by
      have : ∑ k ∈ S, 2^k ≤ ∑ k ∈ Finset.range m, 2^k :=
        Finset.sum_le_sum_of_subset (fun k hk => Finset.mem_range.mpr (hlt k hk))
      have h2 : ∑ k ∈ Finset.range m, 2^k < 2^m := by
        rw [Nat.geomSum_eq (le_refl 2)]
        have := Nat.one_le_two_pow (n := m)
        omega
      omega
    rw [ordPc_pow_add m _ hlt', ih]

theorem ordPc_mask_card {I : Type*} [Fintype I] [LinearOrder I] (c : Fin (2 ^ Fintype.card I)) :
    (alignedMaskCode.symm c).card = ordPc c.val := by
  have h := h2q3m2_maskCode_val (alignedMaskCode.symm c)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  have hinj : Set.InjOn (fun i : I => (h2q3m2Ordered I i).val) (alignedMaskCode.symm c : Set I) :=
    fun a _ b _ hab => (h2q3m2Ordered I).injective (Fin.ext hab)
  rw [← Finset.sum_image (f := fun k => 2^k) (g := fun i : I => (h2q3m2Ordered I i).val) hinj,
    ordPc_sum, Finset.card_image_of_injOn hinj]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `ord`: the first two loops (`2^sites`, the popcount table)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Loop A (counter 20): `P := 2·P` (register 12). -/
def ordABody : List Sm := [.set 12 (v 12 +' v 12)]

/-- Loop B (counter 20; table base 13, `h = j/2` in 21, parity `j%2` in 22): writes
`T[j+1] = T[(j+1)/2] + (j+1)%2`. -/
def ordBBody : List Sm :=
  [.set 23 (v 21 +' v 22), .set 24 (k 1 -' v 22), .ld 25 (v 13 +' v 23),
   .st ((v 13 +' v 20) +' k 1) (v 25 +' v 24), .set 21 (v 23), .set 22 (v 24)]

def ordBMem (μ : ℕ → ℤ) (Tb j : ℕ) : ℕ → ℤ :=
  fun z => if Tb ≤ z ∧ z ≤ Tb+j then ((ordPc (z-Tb) : ℕ) : ℤ) else μ z

section

variable (E : SmEnv)

theorem ord_a_iter (s0 : SlSt) (h12 : s0.ρ 12 = 1) :
    ∀ j, (∀ x, x ≠ 20 → x ≠ 12 → (smIter E ordABody 20 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ordABody 20 s0 j).ρ 20 = j ∧ (smIter E ordABody 20 s0 j).ρ 12 = 2^j ∧
      (smIter E ordABody 20 s0 j).μ = s0.μ ∧ (smIter E ordABody 20 s0 j).r = s0.r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    exact ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [h12], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih
    simp only [smIter]
    generalize smIter E ordABody 20 s0 j = s at *
    simp only [smRun, ordABody, Sm.step, slEv, Function.update_apply, h2]
    refine ⟨fun x hx h12' => by simp [hx, h12', h0 x hx h12'], by simp, by simp [pow_succ]; ring, hm, hr⟩

theorem ord_b_iter (s0 : SlSt) (Tb : ℕ) (h13 : s0.ρ 13 = Tb) (h21 : s0.ρ 21 = 0) (h22 : s0.ρ 22 = 0)
    (hT0 : s0.μ Tb = 0) (hr0 : (Tb : ℤ) ∈ s0.r) :
    ∀ j, (∀ x, x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → x ≠ 24 → x ≠ 25 →
        (smIter E ordBBody 20 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ordBBody 20 s0 j).ρ 20 = j ∧ (smIter E ordBBody 20 s0 j).ρ 21 = j/2 ∧
      (smIter E ordBBody 20 s0 j).ρ 22 = j%2 ∧
      (smIter E ordBBody 20 s0 j).μ = ordBMem s0.μ Tb j ∧
      s0.r ⊆ (smIter E ordBBody 20 s0 j).r ∧ m3cells Tb (j+1) ⊆ (smIter E ordBBody 20 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx _ _ _ _ _ => by simp [Function.update_apply, hx], by simp, by simp [h21],
      by simp [h22], ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp only [ordBMem]; split_ifs with h
      · obtain rfl : z = Tb := by omega
        simp [hT0, ordPc]
      · rfl
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      obtain rfl : z = Tb := by omega
      exact hr0
  | succ j ih =>
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E ordBBody 20 s0 j = s at *
    have e13 : s.ρ 13 = Tb := by rw [h0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num), h13]
    have hd : (j+1)/2 = j/2+j%2 := by omega
    have hdl : (j+1)/2 ≤ j := by omega
    have hrd : s.μ (Tb+(j+1)/2) = ((ordPc ((j+1)/2) : ℕ) : ℤ) := by
      rw [hm]; simp only [ordBMem]; rw [if_pos ⟨by omega, by omega⟩]; simp
    have hpar : 1-j%2 = (j+1)%2 := by omega
    simp +decide only [smRun, ordBBody, Sm.step, slEv, Function.update_apply, h1, h2, h3, e13, hrd,
      Int.toNat_natCast, add_assoc, ite_true, ite_false]
    rw [hd] at hrd
    rw [hrd, Int.toNat_natCast]
    refine ⟨fun x a b c d e f => ?_, trivial, hd.symm, hpar, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · simp only [a, b, c, d, e, f, if_false]
      exact h0 x a b c d e f
    · funext z
      by_cases hz : z = Tb+(j+1)
      · subst hz
        rw [Function.update_self]
        simp only [ordBMem, if_pos (show Tb ≤ Tb+(j+1) ∧ Tb+(j+1) ≤ Tb+(j+1) from ⟨by omega, le_rfl⟩)]
        rw [Nat.add_sub_cancel_left, ordPc_rec (j+1), hd, ← hpar]
      · rw [Function.update_of_ne hz, hm]; simp only [ordBMem]
        by_cases h3 : Tb ≤ z ∧ z ≤ Tb+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((Tb+(j+1) : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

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
# H2 / Q3, bank `tabs`, `ord`: the fill loop

One flat loop of `N+P` steps over the state `(c, jj)` (register 28, 29): the mask `c` and the
rank `jj`. A step writes the value of mask `c` at `ordT+jj`, then either advances `c` (when the
block of `c` is exhausted: `offs (c+1) ≤ jj`) or advances `jj`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ordCBody : List Sm :=
  [.ld 30 ((v 10 +' v 28) +' k 1), .ld 31 (v 13 +' v 28), .set 32 (v 5 -' v 31),
   .set 33 (k 0), .cset (.lt (v 16) (v 32 +' k 1)) 33 (v 32 -' v 16), .st (v 14 +' v 29) (v 33),
   .cset (.lt (v 30) (v 29 +' k 1)) 28 (v 28 +' k 1),
   .cset (.lt (v 29) (v 30)) 29 (v 29 +' k 1)]

/-- The fill invariant at state `(c, jj)`. -/
def OrdCInv (μ0 μ : ℕ → ℤ) (offs val : ℕ → ℕ) (P N Ot c jj : ℕ) : Prop :=
  c ≤ P ∧ jj ≤ N ∧ (c < P → offs c ≤ jj ∧ jj ≤ offs (c+1)) ∧ (c = P → jj = N) ∧
  (∀ j' < jj, ∃ c' < P, offs c' ≤ j' ∧ j' < offs (c'+1) ∧
    μ (Ot+j') = ((val c' : ℕ) : ℤ)) ∧
  (∀ z, (z < Ot ∨ Ot+N < z) → μ z = μ0 z)

section

variable (E : SmEnv)

theorem ord_c_iter (s0 : SlSt) (S Of Tb Ot tw P N : ℕ) (offs pcv val : ℕ → ℕ)
    (hval : ∀ c, (if tw < S - pcv c + 1 then S - pcv c - tw else 0) = val c)
    (h5 : s0.ρ 5 = S) (h10 : s0.ρ 10 = Of) (h13 : s0.ρ 13 = Tb) (h14 : s0.ρ 14 = Ot)
    (h16 : s0.ρ 16 = tw) (h28 : s0.ρ 28 = 0) (h29 : s0.ρ 29 = 0)
    (hoff : ∀ m ≤ P, s0.μ (Of+m) = offs m) (hpc : ∀ m < P, s0.μ (Tb+m) = pcv m)
    (hmono : ∀ m < P, offs m ≤ offs (m+1)) (h0 : offs 0 = 0) (hP : offs P = N)
    (hbd : ∀ m ≤ P, offs m ≤ N)
    (hOf : Of+P < Ot) (hTb : Tb+P ≤ Ot) (hP1 : 0 < P) :
    ∀ t, t ≤ N+P → ∃ c jj,
      (∀ x, x ≠ 20 → x ≠ 28 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 → x ≠ 33 →
        (smIter E ordCBody 20 s0 t).ρ x = s0.ρ x) ∧
      (smIter E ordCBody 20 s0 t).ρ 20 = t ∧ (smIter E ordCBody 20 s0 t).ρ 28 = c ∧
      (smIter E ordCBody 20 s0 t).ρ 29 = jj ∧ c+jj = t ∧
      OrdCInv s0.μ (smIter E ordCBody 20 s0 t).μ offs val P N Ot c jj ∧
      s0.r ⊆ (smIter E ordCBody 20 s0 t).r ∧ m3cells Ot jj ⊆ (smIter E ordCBody 20 s0 t).r := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [smIter]
    refine ⟨0, 0, fun x hx _ _ _ _ _ _ => by simp [Function.update_apply, hx], by simp, by simp [h28],
      by simp [h29], rfl, ⟨Nat.zero_le _, Nat.zero_le _, fun _ => ⟨le_of_eq h0, Nat.zero_le _⟩,
        fun h => by omega, fun j hj => absurd hj (by omega), fun z _ => rfl⟩, Set.Subset.refl _, ?_⟩
    intro z hz
    simp only [m3cells, Set.mem_ofPred_eq] at hz
    omega
  | succ t ih =>
    intro htl
    obtain ⟨c, jj, g0, g1, g2, g3, g4, ⟨i1, i2, i3, i4, i5, i6⟩, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E ordCBody 20 s0 t = s at *
    have hcP : c < P := by
      by_contra hh
      have := i4 (by omega); omega
    obtain ⟨j1, j2⟩ := i3 hcP
    have e5 : s.ρ 5 = S := by rw [g0 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h5]
    have e10 : s.ρ 10 = Of := by rw [g0 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h10]
    have e13 : s.ρ 13 = Tb := by rw [g0 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h13]
    have e14 : s.ρ 14 = Ot := by rw [g0 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h14]
    have e16 : s.ρ 16 = tw := by rw [g0 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), h16]
    have m1 : s.μ (Of+(c+1)) = offs (c+1) := by
      rw [i6 _ (Or.inl (by omega)), hoff _ (by omega)]
    have m2 : s.μ (Tb+c) = pcv c := by
      rw [i6 _ (Or.inl (by omega)), hpc _ hcP]
    by_cases htw : tw < S - pcv c + 1
    · have hvc : val c = S - pcv c - tw := by rw [← hval c, if_pos htw]
      by_cases hadv : offs (c+1) < jj+1
      · have hlt2 : ¬ jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c+1, jj, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega, ⟨by omega, i2, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro hc1
          exact ⟨by omega, le_trans (by omega) (hmono (c+1) hc1)⟩
        · intro hc1
          have : offs (c+1) = N := by rw [show c+1 = P by omega]; exact hP
          omega
        · intro j' hj'
          obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' hj'
          exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
      · have hlt2 : jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c, jj+1, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega,
          ⟨i1, by have := hbd (c+1) (by omega); omega, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), ?_⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro _
          exact ⟨by omega, by omega⟩
        · intro h; omega
        · intro j' hj'
          by_cases hjj : j' = jj
          · subst hjj
            exact ⟨c, hcP, j1, hlt2, by simp [hvc]⟩
          · obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
            exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
        · intro z hz
          simp only [m3cells, Set.mem_ofPred_eq] at hz
          by_cases h : z = ((Ot+jj : ℕ) : ℤ)
          · subst h; exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ (hc ?_)
            simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

    · have hvc : val c = 0 := by rw [← hval c, if_neg htw]
      by_cases hadv : offs (c+1) < jj+1
      · have hlt2 : ¬ jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c+1, jj, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega, ⟨by omega, i2, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), fun z hz => Set.mem_insert_of_mem _ (hc hz)⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro hc1
          exact ⟨by omega, le_trans (by omega) (hmono (c+1) hc1)⟩
        · intro hc1
          have : offs (c+1) = N := by rw [show c+1 = P by omega]; exact hP
          omega
        · intro j' hj'
          obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' hj'
          exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
      · have hlt2 : jj < offs (c+1) := by omega
        simp +decide only [smRun, ordCBody, Sm.step, slEv, Cn.b, Function.update_apply, g1, g2, g3, e5,
          e10, e13, e14, e16, add_assoc, m1, m2, Int.toNat_natCast, ite_true, ite_false, if_true,
          if_false, hadv, hlt2, decide_true, decide_false, decide_eq_true_eq, htw]
        refine ⟨c, jj+1, fun x a b c' d e f g => ?_, trivial, rfl, rfl, by omega,
          ⟨i1, by have := hbd (c+1) (by omega); omega, ?_, ?_, ?_, ?_⟩,
          hr.trans (Set.subset_insert _ _), ?_⟩
        · simp only [a, b, c', d, e, f, g, if_false]
          exact g0 x a b c' d e f g
        · intro _
          exact ⟨by omega, by omega⟩
        · intro h; omega
        · intro j' hj'
          by_cases hjj : j' = jj
          · subst hjj
            exact ⟨c, hcP, j1, hlt2, by simp [hvc]⟩
          · obtain ⟨c', hc', k1, k2, k3⟩ := i5 j' (by omega)
            exact ⟨c', hc', k1, k2, by rw [Function.update_of_ne (by omega), k3]⟩
        · intro z hz
          rw [Function.update_of_ne (by omega), i6 z hz]
        · intro z hz
          simp only [m3cells, Set.mem_ofPred_eq] at hz
          by_cases h : z = ((Ot+jj : ℕ) : ℤ)
          · subst h; exact Set.mem_insert _ _
          · refine Set.mem_insert_of_mem _ (hc ?_)
            simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega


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
# H2 / Q3, bank F1a band: `bTop`, the work area fits
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1at_pows (M k : ℕ) :
    2^M ≤ 2^(M+k) ∧ 4^(M+k) ≤ 8^(M+k) ∧ 2^(M+k)*2^(M+k) ≤ 8^(M+k) ∧
    2^(M+k)*4^(M+k) = 8^(M+k) ∧ 2^(M+k) ≤ 8^(M+k) ∧ 4^M ≤ 4^(M+k) ∧ 1 ≤ 2^(M+k) := by
  have e4 : (4:ℕ)^(M+k) = 2^(M+k)*2^(M+k) := by rw [← mul_pow]; norm_num
  have e8 : (8:ℕ)^(M+k) = 2^(M+k)*4^(M+k) := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 2^(M+k) := Nat.one_le_two_pow
  refine ⟨Nat.pow_le_pow_right (by norm_num) (by omega), Nat.pow_le_pow_left (by norm_num) _, ?_, e8.symm,
    ?_, Nat.pow_le_pow_right (by norm_num) (by omega), h1⟩
  · rw [← e4, e8]; nlinarith [Nat.zero_le (4^(M+k))]
  · rw [e8, e4]; nlinarith [Nat.zero_le (2^(M+k)*2^(M+k))]

/-- The driver's work area fits in the octx frame. -/
theorem h2q3k1at_room (oc M k cnt : ℕ) (hc : 8^(M+k) ≤ cnt) :
    h2q3k1atEnd (h2q3k1aWk oc (2*(M+k)) cnt) (M+k) M ≤
      oc+(64*(cnt+1)*(2*(M+k)+8)^2+4096*(2*(M+k)+8)^2) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  unfold h2q3k1atEnd h2q3k1atScrP h2q3k1atGateP h2q3k1atSrcP h2q3k1atCatP h2q3k1a2CatLen
    h2q3k1atSrcMax h2q3k1atGateMax h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc planPairC
  have hT : 64 ≤ (2*(M+k)+8)^2 := by
    have := Nat.pow_le_pow_left (by omega : 8 ≤ 2*(M+k)+8) 2
    simpa using this
  have hL : (M+k)+2 ≤ (2*(M+k)+8)^2 := by nlinarith
  have hS : (2*(M+k))*(2*(M+k)) ≤ (2*(M+k)+8)^2 := by nlinarith
  have hML : M ≤ M+k := by omega
  generalize (2*(M+k)+8)^2 = T at *
  generalize 8^(M+k) = X at *
  generalize 4^(M+k) = Y at *
  generalize 2^(M+k) = Z at *
  generalize 2^M = W at *
  generalize 4^M = V at *
  generalize M+k = L at *
  have hcT : cnt*64 ≤ cnt*T := Nat.mul_le_mul_left _ hT
  have hLT : 332*(L+2) ≤ 332*T := by omega
  norm_num
  nlinarith [Nat.zero_le (cnt*T), Nat.zero_le (T*T), Nat.mul_le_mul_left 3 hML]

theorem h2q3k1at_srcLen_le (M k B : ℕ) (hB : B ≤ 2^(M+k)) :
    h2q3k1a2SrcLen M k B ≤ h2q3k1atSrcMax (M+k) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  unfold h2q3k1a2SrcLen h2q3k1atSrcMax
  have := Nat.mul_le_mul_right (4^(M+k)) hB
  omega

theorem h2q3k1at_gateLen_le (L B pairC : ℕ) (hB : B ≤ 2^L) (hp : pairC ≤ planPairC) :
    h2q3k1a2GateLen L B pairC ≤ h2q3k1atGateMax L := by
  unfold h2q3k1a2GateLen h2q3k1atGateMax
  have h1 := Nat.mul_le_mul_right (2^L) hB
  have h2 := Nat.mul_le_mul_right (L+2) (Nat.add_le_add_right hp 8)
  omega

theorem h2q3k1at_sorted_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ 2^(mid x hp+outer x hp) := by
  rw [h2q3k1ab_sorted_len]; exact l2wbv_pcB_le x hp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the arithmetic of the key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- One counting step: `min j (a/h) + [(j+1)h ≤ a] = min (j+1) (a/h)`. -/
theorem h2q3opx2_count_step (j a h : ℕ) (hh : 0 < h) :
    min j (a/h) + (if (j+1)*h ≤ a then 1 else 0) = min (j+1) (a/h) := by
  have : (j+1)*h ≤ a ↔ j+1 ≤ a/h := (Nat.le_div_iff_mul_le hh).symm
  by_cases hc : (j+1)*h ≤ a
  · have := this.mp hc
    rw [if_pos hc]; omega
  · have := mt this.mpr hc
    rw [if_neg hc]; omega

/-- The key term at flat position `i`. -/
def h2q3opx2Term (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (i : ℕ) : ℕ :=
  min Gr (dg i*Gr/gh (i/(L+1)))*(Gr+1)^i

/-- The key prefix sum. -/
def h2q3opx2KeyPre (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range m, h2q3opx2Term Gr L dg gh i

theorem h2q3opx2_key_lt (Gr L : ℕ) (dg : ℕ → ℕ) (gh : ℕ → ℕ) (m : ℕ) :
    h2q3opx2KeyPre Gr L dg gh m < (Gr+1)^m := by
  induction m with
  | zero => simp [h2q3opx2KeyPre]
  | succ m ih =>
    have e : h2q3opx2KeyPre Gr L dg gh (m+1) = h2q3opx2KeyPre Gr L dg gh m + h2q3opx2Term Gr L dg gh m :=
      Finset.sum_range_succ _ _
    have : min Gr (dg m*Gr/gh (m/(L+1))) ≤ Gr := min_le_left _ _
    have h2 := Nat.mul_le_mul_right ((Gr+1)^m) this
    rw [e, pow_succ]
    unfold h2q3opx2Term
    nlinarith

theorem h2q3opx2_sum_fin (F L : ℕ) (g : ℕ → ℕ) :
    ∑ f : Fin F, ∑ d : Fin (L+1), g (f.val*(L+1)+d.val) = ∑ i ∈ Finset.range (F*(L+1)), g i := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun d => g (F*(L+1)+d)) (L+1)

/-- The grid cell is the key prefix sum. -/
theorem h2q3opx2_key_eq {F : ℕ} (Gr : ℕ) (fam : Mix.UnitFam F) (c : fam.Cls) :
    h2Q3OPKey Gr fam c = h2q3opx2KeyPre Gr fam.L
      (fun i => if h : i/(fam.L+1) < F then (c ⟨i/(fam.L+1),h⟩ ⟨i%(fam.L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : ℕ) else 0)
      (fun f => if h : f < F then (fam.U ⟨f,h⟩).h else 0) (F*(fam.L+1)) := by
  unfold h2Q3OPKey h2q3opx2KeyPre
  rw [← h2q3opx2_sum_fin]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun d _ => ?_
  unfold h2q3opx2Term
  have h1 : (f.val*(fam.L+1)+d.val)/(fam.L+1) = f.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt d.isLt]; simp
  have h2 : (f.val*(fam.L+1)+d.val)%(fam.L+1) = d.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.isLt]
  have hf : f.val < F := f.isLt
  have e1 : (if h : (f.val*(fam.L+1)+d.val)/(fam.L+1) < F then
      (c ⟨(f.val*(fam.L+1)+d.val)/(fam.L+1),h⟩ ⟨(f.val*(fam.L+1)+d.val)%(fam.L+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ : ℕ) else 0)
      = (c f d : ℕ) := by
    rw [dif_pos (by rw [h1]; exact hf)]
    have key : ∀ (a : Fin F) (b : Fin (fam.L+1)), a = f → b = d → (c a b : ℕ) = c f d := by
      rintro _ _ rfl rfl; rfl
    exact key _ _ (Fin.ext h1) (Fin.ext h2)
  beta_reduce
  rw [e1]
  simp only [h1, dif_pos hf, Fin.eta]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: indexing the literal tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3opx2_flatMap_get {α β : Type} (g : α → List β) (m : ℕ) (hg : ∀ a, (g a).length = m) :
    ∀ (l : List α) (i j : ℕ) (hi : i < l.length) (hj : j < m),
      ∃ h : i*m+j < (l.flatMap g).length, (l.flatMap g)[i*m+j] = (g l[i])[j]'(by rw [hg]; exact hj)
  | [], i, j, hi, hj => by simp at hi
  | a :: l, i, j, hi, hj => by
    cases i with
    | zero =>
      have hlen : j < (g a).length := by rw [hg]; exact hj
      refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left hlen]
    | succ i =>
      have hi' : i < l.length := by simpa using hi
      obtain ⟨h, e⟩ := h2q3opx2_flatMap_get g m hg l i j hi' hj
      have hl : (g a).length = m := hg a
      have hsub : (i+1)*m+j = (g a).length + (i*m+j) := by rw [hl]; ring
      refine ⟨by simp only [List.flatMap_cons, List.length_append]; omega, ?_⟩
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by omega)]
      simp only [hsub]
      simpa [hl] using e

variable {C : MixCert} {F₀ L₀ : ℕ}

theorem h2q3opx2_lits_sel (R : H2Q3OPRule C F₀ L₀) (k : ℕ) (hk : k < h2Q3OPS R) (f : Fin F₀) (e : Fin 2) :
    ∃ h : (k*F₀+f.val)*2+e.val < (h2Q3OPLits R).length,
      (h2Q3OPLits R)[(k*F₀+f.val)*2+e.val] =
        (if e.val = 0 then ((R.selT k f).1.val : ℤ) else ((R.selT k f).2.val : ℤ)) := by
  set g : ℕ → List ℤ := fun k => (List.finRange F₀).flatMap fun f =>
    [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)] with hg
  have hin : ∀ k, (g k).length = 2*F₀ := by
    intro k; simp [hg, List.length_flatMap]; ring
  have hrk : k < (List.range (h2Q3OPS R)).length := by simpa using hk
  have hj : f.val*2+e.val < 2*F₀ := by have := f.isLt; have := e.isLt; omega
  obtain ⟨h1, e1⟩ := h2q3opx2_flatMap_get g (2*F₀) hin (List.range (h2Q3OPS R)) k (f.val*2+e.val) hrk hj
  have hrf : f.val < (List.finRange F₀).length := by simpa using f.isLt
  obtain ⟨h2, e2⟩ := h2q3opx2_flatMap_get (fun f : Fin F₀ => [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)])
    2 (fun _ => rfl) (List.finRange F₀) f.val e.val hrf e.isLt
  have idx : (k*F₀+f.val)*2+e.val = k*(2*F₀)+(f.val*2+e.val) := by ring
  have hlen : (k*F₀+f.val)*2+e.val < ((List.range (h2Q3OPS R)).flatMap g).length := by rw [idx]; exact h1
  refine ⟨by unfold h2Q3OPLits; rw [List.length_append]; exact Nat.lt_add_right _ hlen, ?_⟩
  unfold h2Q3OPLits
  rw [List.getElem_append_left hlen]
  simp only [idx]
  rw [e1]
  simp only [List.getElem_range, List.getElem_finRange]
  simp only [hg]
  rw [e2]
  have hf : (List.finRange F₀)[f.val] = f := by simp [List.getElem_finRange]
  fin_cases e
  · simp [hf]
  · simp
    rw [hf]

theorem h2q3opx2_lits_ent (R : H2Q3OPRule C F₀ L₀) (k : ℕ) (hk : k < h2Q3OPS R) :
    ∃ h : 2*F₀*h2Q3OPS R+k < (h2Q3OPLits R).length,
      (h2Q3OPLits R)[2*F₀*h2Q3OPS R+k] = (R.entT k : ℤ) := by
  have hl : ((List.range (h2Q3OPS R)).flatMap (fun k => (List.finRange F₀).flatMap fun f =>
      [((R.selT k f).1.val : ℤ),((R.selT k f).2.val : ℤ)])).length = 2*F₀*h2Q3OPS R := by
    simp [List.length_flatMap]; ring
  refine ⟨by unfold h2Q3OPLits; simp only [List.length_append, hl, List.length_map, List.length_range]; omega, ?_⟩
  unfold h2Q3OPLits
  rw [List.getElem_append_right (by omega)]
  simp [hl]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X2: nested counting loops over `Sm` blocks

`pre0 ; for io (pre ; for ii body ; post) ; post0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem smIter_ρ_ne (body : List Sm) (i x : ℕ) (hx : x ≠ i) (hb : ∀ a ∈ body, a.dest ≠ some x)
    (s0 : SlSt) : ∀ k, (smIter E body i s0 k).ρ x = s0.ρ x
  | 0 => by simp [smIter, Function.update_apply, hx]
  | k+1 => by
      simp only [smIter, Function.update_apply, if_neg hx]
      rw [smRun_ρ_ne E body _ hb]; exact smIter_ρ_ne body i x hx hb s0 k

/-- The outer iteration step. -/
def osxNestStp (pre body post : List Sm) (ii nI : ℕ) (s : SlSt) : SlSt :=
  smRun E post (smIter E body ii (smRun E pre s) nI)

theorem osxNest_iends (hB : (B : ℤ) ≤ lim.word) (pre0 post0 pre body post : List Sm) (io ii : ℕ)
    (hio hii : Expr) (nO nI : ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hpre0 : smOk E lim P d B pre0 s0)
    (hdpre : ∀ a ∈ pre, a.dest ≠ some io) (hdpost : ∀ a ∈ post, a.dest ≠ some io)
    (hdbody : ∀ a ∈ body, a.dest ≠ some io) (hne : ii ≠ io) (hbi : ∀ a ∈ body, a.dest ≠ some ii)
    (hhiO : ∀ j ≤ nO, slRok (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j).ρ B hio ∧
      slEv (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j).ρ hio = nO)
    (hin : ∀ j < nO, let s := nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j
      smOk E lim P d B pre s ∧
      (∀ k ≤ nI, slRok (smIter E body ii (smRun E pre s) k).ρ B hii ∧
        slEv (smIter E body ii (smRun E pre s) k).ρ hii = nI) ∧
      (∀ k < nI, smOk E lim P d B body (smIter E body ii (smRun E pre s) k)) ∧
      smOk E lim P d B post (smIter E body ii (smRun E pre s) nI))
    (hpost0 : smOk E lim P d B post0
      (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO))
    (hnO : (nO : ℤ) ≤ lim.word) (hnI : (nI : ℤ) ≤ lim.word) :
    IEnds lim P d (smStmt pre0 ;; (Stmt.for io hio (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;;
        smStmt post)) ;; smStmt post0)) s0.σ r0
      (smCost E pre0 s0 + (((∑ j ∈ Finset.range nO, (hio.cost +
        m3cost E pre body post ii hii nI
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) j) + 7)) + hio.cost + 5) +
        smCost E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)))
      fun σ' r' => σ' = (smRun E post0
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)).σ ∧
        (smRun E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)).r ⊆ r' := by
  refine IEnds.seq _ (smIEnds E hB pre0 s0 r0 hr0 hpre0) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (nikFor_iends (lim := lim) (P := P) (d := d) (B := B) hB io hio nO
    (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;; smStmt post))
    (osxNestStp E pre body post ii nI) (fun s => m3cost E pre body post ii hii nI s)
    (smRun E pre0 s0) r1 hr1 ?_ hhiO ?_ hnO) ?_ (by omega)
  · intro s
    unfold osxNestStp
    rw [smRun_ρ_ne E post _ hdpost, smIter_ρ_ne E body ii io (Ne.symm hne) hdbody,
      smRun_ρ_ne E pre _ hdpre]
  · intro j hj r hr
    obtain ⟨h1, h2, h3, h4⟩ := hin j hj
    exact smProc3_iends E hB pre post body ii hii nI _ r hr h1 hbi h2 h3 h4 hnI
  · rintro σ2 r2 ⟨rfl, hr2⟩
    refine (smIEnds E hB post0 _ r2 hr2 hpost0).mono (by omega) ?_
    exact fun _ _ h => h

/-- The final state of a nested procedure. -/
def osxNestFin (pre0 post0 pre body post : List Sm) (io ii nI nO : ℕ) (s0 : SlSt) : SlSt :=
  smRun E post0 (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 s0) nO)

theorem osxNest_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre0 post0 pre body post : List Sm)
    (io ii : ℕ) (hio hii : Expr) (nO nI : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre0 ;; (Stmt.for io hio (smStmt pre ;; (Stmt.for ii hii (smStmt body) ;;
        smStmt post)) ;; smStmt post0)))
    (hpre0 : smOk E lim P d B pre0 (m3init vals μ r0))
    (hdpre : ∀ a ∈ pre, a.dest ≠ some io) (hdpost : ∀ a ∈ post, a.dest ≠ some io)
    (hdbody : ∀ a ∈ body, a.dest ≠ some io) (hne : ii ≠ io) (hbi : ∀ a ∈ body, a.dest ≠ some ii)
    (hhiO : ∀ j ≤ nO, slRok (nikIter (osxNestStp E pre body post ii nI) io
        (smRun E pre0 (m3init vals μ r0)) j).ρ B hio ∧
      slEv (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j).ρ hio = nO)
    (hin : ∀ j < nO, let s := nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j
      smOk E lim P d B pre s ∧
      (∀ k ≤ nI, slRok (smIter E body ii (smRun E pre s) k).ρ B hii ∧
        slEv (smIter E body ii (smRun E pre s) k).ρ hii = nI) ∧
      (∀ k < nI, smOk E lim P d B body (smIter E body ii (smRun E pre s) k)) ∧
      smOk E lim P d B post (smIter E body ii (smRun E pre s) nI))
    (hpost0 : smOk E lim P d B post0
      (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) nO))
    (hnO : (nO : ℤ) ≤ lim.word) (hnI : (nI : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (smCost E pre0 (m3init vals μ r0) + (((∑ j ∈ Finset.range nO, (hio.cost +
        m3cost E pre body post ii hii nI
          (nikIter (osxNestStp E pre body post ii nI) io (smRun E pre0 (m3init vals μ r0)) j) + 7)) +
        hio.cost + 5) +
        smCost E post0 (nikIter (osxNestStp E pre body post ii nI) io
          (smRun E pre0 (m3init vals μ r0)) nO)))
      fun ret μ' r' => ret = (((osxNestFin E pre0 post0 pre body post io ii nI nO
          (m3init vals μ r0)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (osxNestFin E pre0 post0 pre body post io ii nI nO (m3init vals μ r0)).μ ∧
        (osxNestFin E pre0 post0 pre body post io ii nI nO (m3init vals μ r0)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  have h := osxNest_iends E hB pre0 post0 pre body post io ii hio hii nO nI (m3init vals μ r0) r0
    (Set.Subset.refl _) hpre0 hdpre hdpost hdbody hne hbi hhiO hin hpost0 hnO hnI
  rw [m3init_σ] at h
  refine h.mono le_rfl ?_
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

end

end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
/-- One record of `h2q3mrCopys`: registers `16 F, 17 grp, 29 sm, 12 cols, 56 s, 61 cc, 63 ya`,
`65 = j`, `66 = vp (s+j)`; the record `[tag, entry, keys, desc, kp]` at `grp+5(s+j)`.
Afterwards only `39, 66..70` change; `66` is advanced by `keys·cols`. -/
theorem mrq_copys_round (A : H2Q3MAddr) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d < lim.depth) {σ : State} {r : Set ℤ}
    {F grp sm cols cc ya s j vlo vend vp keys desc kp : ℕ} {kt pw dout : Fin F → ℕ}
    (r16 : σ.loc 16 = F) (r17 : σ.loc 17 = grp) (r29 : σ.loc 29 = sm) (r12 : σ.loc 12 = cols)
    (r56 : σ.loc 56 = s) (r61 : σ.loc 61 = cc) (r63 : σ.loc 63 = ya) (r65 : σ.loc 65 = j)
    (r66 : σ.loc 66 = vp)
    (m2 : σ.mem (grp+5*(s+j)+2) = keys) (m3 : σ.mem (grp+5*(s+j)+3) = desc)
    (m4 : σ.mem (grp+5*(s+j)+4) = kp)
    (L2 : ((grp+5*(s+j)+2 : ℕ) : ℤ) ∈ r) (L3 : ((grp+5*(s+j)+3 : ℕ) : ℤ) ∈ r)
    (L4 : ((grp+5*(s+j)+4 : ℕ) : ℤ) ∈ r) (s4 : grp+5*(s+j)+4 < lim.space)
    (HG : MRQCpG lim σ.mem r kt pw dout (sm+6*F) (sm+F) ya)
    (HR : MRQCpR lim σ.mem r kt pw dout desc kp keys)
    (AG : MRQCpApG vlo vend dout (sm+6*F) (sm+F) ya) (AR : MRQCpApR vlo vend σ.mem kt pw desc kp keys)
    (hcc : cc < cols) (hv : vlo ≤ vp) (hve : vp+keys*cols ≤ vend) (hvs : vend ≤ lim.space)
    (hsm : sm+8*F ≤ lim.space) :
    IEnds lim P d (mrqCpBody A) σ r (400*((keys+1)*(F+1))+80) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 66 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 66 = ((vp+keys*cols : ℕ) : ℤ) ∧
      SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨ ∀ t < keys, y ≠ vp+t*cols+cc) σ.mem σ'.mem ∧
      r ⊆ r' ∧ (∀ t < keys, ((vp+t*cols+cc : ℕ) : ℤ) ∈ r') ∧
      ∀ t < keys, σ'.mem (vp+t*cols+cc) = h2Q3MCopyVal σ.mem desc kp kt pw dout ya t := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := HG
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := HR
  obtain ⟨a1, a2, a3⟩ := AG
  obtain ⟨b1, b2, b3⟩ := AR
  have hF8 : F ≤ lim.space := by omega
  unfold mrqCpBody
  refine IEnds.ngkSetV ((grp+5*(s+j) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, r17, r56, r65])
    (by ngk_side [r17, r56, r65]) (by ngk_side [r17, r56, r65]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (desc : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m3)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (kp : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m4)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (keys : ℤ) (by rw [ngk_ldval (A := grp+5*(s+j)) (by simp [Function.update_apply])]; exact m2)
    (by ngk_side [r17, r56, r65]) (by ngk_side [L2]) (by ngk_side []) ?_
  have hk1 : ∀ x, ((Function.update (Function.update (Function.update (Function.update σ.loc 67
      ((grp+5*(s+j) : ℕ) : ℤ)) 68 (desc : ℤ)) 69 (kp : ℤ)) 70 (keys : ℤ)) x) = σ.loc x ∨ x = 67 ∨ x = 68 ∨ x = 69 ∨ x = 70 := by
    intro x; simp only [Function.update_apply]; split_ifs <;> simp_all
  have hcols1 : 1 ≤ cols := by
    have := hcc; omega
  have hvp : vp+keys*cols ≤ lim.space := by omega
  have hCopy := h2Q3MR_copyD_done (d := d+1) hC F σ.mem r kt pw dout desc kp keys (sm+6*F) ya (sm+F) vp
    cols cc hS g1 g2 (mrq_ap_vp a1 hv hve) (mrq_ap_vp a2 hv hve) g3 g4 hcc hvp g5 g6 q1 q2 q3 q4 q5
    g7 g8 g9 q6 (mrq_ap_vp b2 hv hve) (mrq_ap_vp b1 hv hve) (mrq_ap_vp a3 hv hve)
    (fun t ht f hf => by
      have h := b3 t ht f hf
      unfold mrqSlot at h
      omega)
  refine IEnds.mrqCallThen hCopy ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [r16, r29, r63, r66, r12, r61]
  · simp [Expr.val, Op.eval, Function.update_apply, r16, r29, r63, r66, r12, r61]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      ngk_side [r16, r29, r63, r66, r12, r61]
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    obtain ⟨hs, hl, hcl, hvl⟩ := hR
    refine IEnds.ngkSetLV (((vp+keys*cols : ℕ) : ℤ)) (by simp [Expr.val, Op.eval, r12, r66]) (by ngk_side [r12, r66]) (by ngk_side [r12, r66])
      (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx39 hx => ?_, by simp, hs, hl, hcl, hvl⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
set_option maxHeartbeats 8000000 in
theorem mrq_copys (A : H2Q3MAddr) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d < lim.depth) {σ : State} {r live : Set ℤ}
    {F grp sm cols cc ya s e : ℕ} {kt pw dout : Fin F → ℕ} {keys desc kp vp : ℕ → ℕ}
    (r16 : σ.loc 16 = F) (r17 : σ.loc 17 = grp) (r29 : σ.loc 29 = sm) (r12 : σ.loc 12 = cols)
    (r56 : σ.loc 56 = s) (r59 : σ.loc 59 = e) (r57 : σ.loc 57 = vp s) (r61 : σ.loc 61 = cc)
    (r63 : σ.loc 63 = ya) (hse : s ≤ e)
    (hvp : ∀ s', s ≤ s' → s' < e → vp (s'+1) = vp s' + keys s' * cols)
    (hvs : vp e ≤ lim.space) (hgrp : grp+5*e ≤ vp s) (hsm : sm+8*F ≤ lim.space) (hcc : cc < cols)
    (hlive : live ⊆ r)
    (hrec : ∀ s', s ≤ s' → s' < e → σ.mem (grp+5*s'+2) = keys s' ∧ σ.mem (grp+5*s'+3) = desc s' ∧
      σ.mem (grp+5*s'+4) = kp s' ∧ ((grp+5*s'+2 : ℕ) : ℤ) ∈ live ∧ ((grp+5*s'+3 : ℕ) : ℤ) ∈ live ∧
      ((grp+5*s'+4 : ℕ) : ℤ) ∈ live)
    (HG : MRQCpG lim σ.mem live kt pw dout (sm+6*F) (sm+F) ya)
    (AG : MRQCpApG (vp s) (vp e) dout (sm+6*F) (sm+F) ya)
    (HR : ∀ s', s ≤ s' → s' < e → MRQCpR lim σ.mem live kt pw dout (desc s') (kp s') (keys s'))
    (AR : ∀ s', s ≤ s' → s' < e →
      MRQCpApR (vp s) (vp e) σ.mem kt pw (desc s') (kp s') (keys s')) :
    IEnds lim P d (h2q3mrCopys A) σ r
      (∑ j ∈ Finset.range (e-s), (400*((keys (s+j)+1)*(F+1))+100) + 100) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 65 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 66 = (vp e : ℕ) ∧
      SameOn (fun y => y < vp s ∨ vp e ≤ y ∨
        ∀ s', s ≤ s' → s' < e → ∀ t < keys s', y ≠ vp s'+t*cols+cc) σ.mem σ'.mem ∧
      r ⊆ r' ∧ (∀ s', s ≤ s' → s' < e → ∀ t < keys s', ((vp s'+t*cols+cc : ℕ) : ℤ) ∈ r') ∧
      ∀ s', s ≤ s' → s' < e → ∀ t < keys s',
        σ'.mem (vp s'+t*cols+cc) = h2Q3MCopyVal σ.mem (desc s') (kp s') kt pw dout ya t := by
  have hw := hS.space_le
  have hc := hS.const_le
  have mono := mrq_vp_mono (s := s) (e := e) (cols := cols) hvp
  have hsv : vp s ≤ vp e := mono e hse le_rfl s le_rfl hse
  have hse' : e ≤ lim.space := by omega
  rw [mrq_copys_unfold]
  refine IEnds.ngkSetV ((vp s : ℕ) : ℤ) (by simp [Expr.val, r57]) (by ngk_side [r57])
    (by ngk_side [r57]) (by ngk_side []) ?_
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 39 → (x < 65 ∨ 70 < x) → σj.loc x = σ.loc x) ∧
      σj.loc 66 = ((vp (s+j) : ℕ) : ℤ) ∧
      SameOn (fun y => y < vp s ∨ vp e ≤ y ∨ ∀ i < j, ∀ t < keys (s+i), y ≠ vp (s+i)+t*cols+cc)
        σ.mem σj.mem ∧ r ⊆ rj ∧
      ∀ i < j, ∀ t < keys (s+i), ((vp (s+i)+t*cols+cc : ℕ) : ℤ) ∈ rj ∧
        σj.mem (vp (s+i)+t*cols+cc) = h2Q3MCopyVal σ.mem (desc (s+i)) (kp (s+i)) kt pw dout ya t)
    (e-s) (fun j => 400*((keys (s+j)+1)*(F+1))+80) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx39 hx => ?_, by simp, fun y hy => rfl, Set.Subset.rfl, fun i hi => absurd hi (by omega)⟩
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · rintro j σj rj hj hl65 ⟨hpres, h66, hsame, hr, hcells⟩
    have hfz : MRQFrozen σj.mem σ.mem (vp s) (vp e) := fun y hy =>
      hsame y (by rcases hy with h | h <;> simp [h])
    have hlr : live ⊆ rj := hlive.trans hr
    have hsj : s+j < e := by omega
    have hmv : vp s ≤ vp (s+j) := mono (s+j) (by omega) (by omega) s le_rfl (by omega)
    have hve : vp (s+j)+keys (s+j)*cols ≤ vp e := by
      rw [← hvp (s+j) (by omega) hsj]; exact mono e (by omega) le_rfl (s+j+1) (by omega) hsj
    obtain ⟨m2, m3, m4, L2, L3, L4⟩ := hrec (s+j) (by omega) hsj
    have hlt : grp+5*(s+j)+4 < vp s := by omega
    have hp := fun x (h1 : x ≠ 39) (h2 : x < 65 ∨ 70 < x) => (hpres x h1 h2)
    have key := mrq_copys_round A hC hS hd (σ := σj) (r := rj) (F := F) (grp := grp) (sm := sm)
      (cols := cols) (cc := cc) (ya := ya) (s := s) (j := j) (vlo := vp s) (vend := vp e)
      (vp := vp (s+j)) (keys := keys (s+j)) (desc := desc (s+j)) (kp := kp (s+j))
      (kt := kt) (pw := pw) (dout := dout)
      (by rw [hp 16 (by norm_num) (by norm_num)]; exact r16)
      (by rw [hp 17 (by norm_num) (by norm_num)]; exact r17)
      (by rw [hp 29 (by norm_num) (by norm_num)]; exact r29)
      (by rw [hp 12 (by norm_num) (by norm_num)]; exact r12)
      (by rw [hp 56 (by norm_num) (by norm_num)]; exact r56)
      (by rw [hp 61 (by norm_num) (by norm_num)]; exact r61)
      (by rw [hp 63 (by norm_num) (by norm_num)]; exact r63) hl65 h66
      (by rw [hfz _ (Or.inl (by omega))]; exact m2)
      (by rw [hfz _ (Or.inl (by omega))]; exact m3)
      (by rw [hfz _ (Or.inl (by omega))]; exact m4)
      (hlr L2) (hlr L3) (hlr L4) (by omega)
      (mrq_cpG_tr HG AG hfz hlr) (mrq_cpR_tr (HR _ (by omega) hsj) (AR _ (by omega) hsj) hfz hlr)
      AG (mrq_apR_tr (AR _ (by omega) hsj) hfz) hcc hmv hve hvs hsm
    refine key.mono le_rfl ?_
    rintro σ' r' ⟨hq, hq66, hqs, hqr, hqc, hqv⟩
    refine ⟨by rw [hq 65 (by norm_num) (by norm_num)]; exact hl65, fun x hx39 hx => ?_,
      by dsimp only; rw [Function.update_of_ne (by norm_num), hq66, show s+(j+1) = s+j+1 from rfl, hvp (s+j) (by omega) hsj],
      fun y hy => ?_, hr.trans hqr, fun i hi t ht => ?_⟩
    · have hx65 : x ≠ 65 := by omega
      dsimp only
      rw [Function.update_of_ne hx65, hq x hx39 (by omega), hpres x hx39 hx]
    · dsimp only
      have h1 : σ'.mem y = σj.mem y := by
        refine hqs y ?_
        rcases hy with h | h | h
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (h j (by omega)))
      rw [h1]
      refine hsame y ?_
      rcases hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (fun i hi => h i (by omega)))
    · dsimp only
      by_cases hij : i = j
      · subst hij
        refine ⟨hqc t ht, ?_⟩
        rw [hqv t ht]
        exact mrq_copyval_tr (HR _ (by omega) hsj) (AR _ (by omega) hsj) AG.2.2 hfz ht
      · have hi' : i < j := by omega
        obtain ⟨hin, hval⟩ := hcells i hi' t ht
        refine ⟨hqr hin, ?_⟩
        have hk := hvp (s+i) (by omega) (by omega)
        have h1 : (t+1)*cols ≤ keys (s+i)*cols := Nat.mul_le_mul_right _ ht
        have h2 := mono (s+j) (by omega) (by omega) (s+i+1) (by omega) (by omega)
        rw [hqs _ (Or.inl (by nlinarith)), hval]
  · rintro σ' r' h65 ⟨hpres, h66, hsame, hr, hcells⟩
    have hn : s+(e-s) = e := by omega
    rw [hn] at h66
    refine ⟨hpres, h66, fun y hy => hsame y ?_, hr, fun s' h1 h2 t ht => ?_, fun s' h1 h2 t ht => ?_⟩
    · rcases hy with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (fun i hi t ht => h (s+i) (by omega) (by omega) t ht))
    · obtain ⟨i, rfl⟩ : ∃ i, s' = s+i := ⟨s'-s, by omega⟩
      exact (hcells i (by omega) t ht).1
    · obtain ⟨i, rfl⟩ : ∃ i, s' = s+i := ⟨s'-s, by omega⟩
      exact (hcells i (by omega) t ht).2
  · rintro j σj rj hj hl65 ⟨hpres, h66, hsame, hr, hcells⟩
    have h59 : σj.loc 59 = e := by rw [hpres 59 (by norm_num) (by norm_num)]; exact r59
    have h56 : σj.loc 56 = s := by rw [hpres 56 (by norm_num) (by norm_num)]; exact r56
    refine ⟨by ngk_side [h59, h56], by simp [Expr.val, Op.eval, h59, h56]; omega,
      by ngk_side [h59, h56]⟩
  · have := hse'
    omega
  · have : ∑ j ∈ Finset.range (e-s), ((v 59 -' v 56).cost + (400*((keys (s+j)+1)*(F+1))+80) + 7) ≤
        ∑ j ∈ Finset.range (e-s), (400*((keys (s+j)+1)*(F+1))+100) :=
      Finset.sum_le_sum (fun j _ => by simp [Expr.cost]; omega)
    have c1 : (v 59 -' v 56).cost = 3 := rfl
    have c2 : (v 57).cost = 1 := rfl
    rw [c1] at this ⊢
    rw [c2]
    omega
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
set_option maxHeartbeats 8000000 in
theorem mrq_col (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {cc : ℕ} (hcc : cc < C.cols) (hr : C.Regs σ) (r61 : σ.loc 61 = cc)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (mrqColBody A) σ r (C.colT c6 c8) fun σ' r' =>
      (∀ x, x ≠ 39 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧
      SameOn (fun y => (y < C.sm ∨ C.sm+C.F ≤ y) ∧ (y < C.a1 ∨ C.a2+C.V ≤ y) ∧
        (y < C.vp C.s ∨ C.vp C.e ≤ y ∨
          ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', y ≠ C.vp s'+t*C.cols+cc)) σ.mem σ'.mem ∧
      r ⊆ r' ∧ ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s',
        ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hr0 := hr
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hsm8 := T0.sm_le
  have ha12 := T0.a_le
  have ha2 := T0.a2_le
  have hmono : C.vp C.s ≤ C.vp C.e := mrq_vp_mono C.hvp C.e C.hse le_rfl C.s le_rfl C.hse
  have hve := C.hvend
  have hIN : C.IN ≤ C.V := by rw [C.hIN]; exact le_trans (le_max_left _ _) T0.V_ge
  unfold mrqColBody
  refine mrq_agg_then A hAgg hS (by omega) C hcc hr0 r61 hμ hlive
    (T₂ := (40*C.F+20)+(c8*((∑ f, C.cat f+C.F+1)*C.V+(C.F+1)^2)+
      ((∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+70)))
    (by unfold MRQBlk.colT; omega) ?_
  intro ret1 μ1 r1 hs1 hr1 hin1 hv1
  have hs1' : ∀ y, (y < C.a1 ∨ C.a1+C.IN ≤ y) → μ1 y = σ.mem y := fun y hy => hs1 y hy
  have ch1 : ∀ y, C.KB y → μ1 y = M0 y := fun y hy => by
    rw [hs1' y (by rcases hy.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])]
    exact hμ y hy
  have hl39 : ∀ x, x ≠ 39 → (Function.update σ.loc 39 ret1) x = σ.loc x := fun x hx => by
    simp [Function.update_apply, hx]
  refine IEnds.seq (40*C.F+20)
    (mrq_reset (σ := ⟨Function.update σ.loc 39 ret1, μ1⟩) (r := r1) hS (F := C.F) (sm := C.sm)
      (by simp [Function.update_apply, g16]) (by simp [Function.update_apply, g29]) (by omega)
      (fun i hi => hr1 (hlive (mrq_span_get T0.dz_span hi)))) ?_ (by omega)
  rintro σ2 r2 ⟨hp2, hs2, hr2, hc2⟩
  have hl2 : ∀ x, x ≠ 39 → x ≠ 64 → σ2.loc x = σ.loc x := fun x h1 h2 => by
    rw [hp2 x h2]; exact hl39 x h1
  have ch2 : ∀ y, C.sm+C.F ≤ y → y < C.a1 → σ2.mem y = M0 y := fun y h1 h2 => by
    have : σ2.mem y = μ1 y := hs2 y (Or.inr h1)
    rw [this]; exact ch1 y ⟨Or.inr h1, Or.inl h2, Or.inr (by omega)⟩
  refine mrq_kron_then A hKron hS hd C (σ := σ2) (r := r2) (cc := cc)
    (by rw [hl2 16 (by norm_num) (by norm_num)]; exact g16)
    (by rw [hl2 29 (by norm_num) (by norm_num)]; exact g29)
    (by rw [hl2 35 (by norm_num) (by norm_num)]; exact g35)
    (by rw [hl2 36 (by norm_num) (by norm_num)]; exact g36)
    (by rw [hl2 37 (by norm_num) (by norm_num)]; exact g37)
    (hlive.trans (hr1.trans hr2)) ch2
    (fun i hi => by
      obtain ⟨e1, e2⟩ := hc2 i hi
      refine ⟨by rw [e1]; exact (ch1 _ ⟨Or.inr (by omega), Or.inl (by omega), Or.inr (by omega)⟩), e2⟩)
    (fun k hk => by rw [hs2 _ (Or.inr (by omega))]; exact hv1 k hk)
    (C.bank_w cc hcc) (T₂ := (∑ j ∈ Finset.range (C.e-C.s), (400*((C.keys (C.s+j)+1)*(C.F+1))+100)+100)+40)
    (by omega) ?_
  intro ret3 μ3 r3 hret hs3 hr3 hin3 hw3 harr3
  have hret0 : 0 ≤ ret3 := by rcases hret with h | h <;> rw [h] <;> positivity
  have hya : ret3 = ((ret3.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hret0).symm
  have hya1 : C.a1 ≤ ret3.toNat := by rcases hret with h | h <;> rw [h] <;> simp <;> omega
  have hs3' : ∀ y, ((y < C.a1 ∨ C.a2+C.V ≤ y) ∧ (y < C.sm ∨ C.sm+C.F ≤ y)) → μ3 y = σ2.mem y :=
    fun y hy => hs3 y hy
  have ch3 : ∀ y, C.KB y → μ3 y = M0 y := fun y hy => by
    rw [hs3' y ⟨hy.2.1, hy.1⟩, hs2 y hy.1]; exact ch1 y hy
  have hl3 : ∀ x, x ≠ 39 → x ≠ 63 → x ≠ 64 → (Function.update σ2.loc 63 ret3) x = σ.loc x :=
    fun x h1 h2 h3 => by simp [Function.update_apply, h2, hl2 x h1 h3]
  have hr34 : r ⊆ r3 := hr1.trans (hr2.trans hr3)
  have hlv3 : live ⊆ r3 := hlive.trans hr34
  have hv0 := C.hv0
  have hsK : ∀ y, y < C.v0 → C.KB y := fun y hy => ⟨Or.inl (by omega), Or.inl (by omega), Or.inl hy⟩
  have hdk' : ∀ s', C.s ≤ s' → s' < C.e → C.desc s'+(2+2*C.F) ≤ C.v0 ∧
      C.kp s'+C.keys s'*(2*C.F) ≤ C.v0 := C.hdk
  have hd_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ f : Fin C.F,
      μ3 (C.desc s'+2+2*f.val) = M0 (C.desc s'+2+2*f.val) := fun s' h1 h2 f =>
    ch3 _ (hsK _ (by have := (hdk' s' h1 h2).1; have := f.isLt; omega))
  have hk_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', ∀ f : Fin C.F,
      μ3 (C.kp s'+t*(2*C.F)+2*f.val) = M0 (C.kp s'+t*(2*C.F)+2*f.val) := fun s' h1 h2 t ht f =>
    ch3 _ (hsK _ (by
      have := (hdk' s' h1 h2).2
      have h3 : (t+1)*(2*C.F) ≤ C.keys s'*(2*C.F) := Nat.mul_le_mul_right _ ht
      have := f.isLt
      nlinarith))
  have hs_ag : ∀ s', C.s ≤ s' → s' < C.e → ∀ t < C.keys s', ∀ f : Fin C.F,
      0 ≤ M0 (C.kp s'+t*(2*C.F)+2*f.val) →
      μ3 (mrqSlot M0 C.kt C.pw (C.desc s') (C.kp s') t f) =
        M0 (mrqSlot M0 C.kt C.pw (C.desc s') (C.kp s') t f) := fun s' h1 h2 t ht f hc =>
    ch3 _ ⟨(C.hslK s' h1 h2 t ht f hc).1, (C.hslK s' h1 h2 t ht f hc).2, C.hslV s' h1 h2 t ht f hc⟩
  have hcopy := mrq_copys (P := P) (d := d) A hC hS (by omega)
    (σ := ⟨Function.update σ2.loc 63 ret3, μ3⟩) (r := r3) (live := r3) (F := C.F) (grp := C.grp)
    (sm := C.sm) (cols := C.cols) (cc := cc) (ya := ret3.toNat) (s := C.s) (e := C.e)
    (kt := C.kt) (pw := C.pw) (dout := C.dout) (keys := C.keys) (desc := C.desc) (kp := C.kp)
    (vp := C.vp)
    (by show (Function.update σ2.loc 63 ret3) 16 = _; rw [hl3 16 (by norm_num) (by norm_num) (by norm_num)]; exact g16)
    (by show (Function.update σ2.loc 63 ret3) 17 = _; rw [hl3 17 (by norm_num) (by norm_num) (by norm_num)]; exact g17)
    (by show (Function.update σ2.loc 63 ret3) 29 = _; rw [hl3 29 (by norm_num) (by norm_num) (by norm_num)]; exact g29)
    (by show (Function.update σ2.loc 63 ret3) 12 = _; rw [hl3 12 (by norm_num) (by norm_num) (by norm_num)]; exact g12)
    (by show (Function.update σ2.loc 63 ret3) 56 = _; rw [hl3 56 (by norm_num) (by norm_num) (by norm_num)]; exact g56)
    (by show (Function.update σ2.loc 63 ret3) 59 = _; rw [hl3 59 (by norm_num) (by norm_num) (by norm_num)]; exact g59)
    (by show (Function.update σ2.loc 63 ret3) 57 = _; rw [hl3 57 (by norm_num) (by norm_num) (by norm_num)]; exact g57)
    (by show (Function.update σ2.loc 63 ret3) 61 = _; rw [hl3 61 (by norm_num) (by norm_num) (by norm_num)]; exact r61)
    (by show (Function.update σ2.loc 63 ret3) 63 = _; rw [Function.update_self]; exact hya) C.hse C.hvp (by omega) (C.hgrp.trans C.hv0) (by omega) hcc Set.Subset.rfl
    (fun s' h1 h2 => by
      have hg : ∀ k, k ≤ 4 → C.grp+5*s'+k < C.v0 := fun k hk => by
        have := C.hgrp; omega
      obtain ⟨e2, e3, e4, l2, l3, l4⟩ := C.hrec s' h1 h2
      exact ⟨by show μ3 (C.grp+5*s'+2) = _; rw [ch3 _ (hsK _ (hg 2 (by omega)))]; exact e2,
        by show μ3 (C.grp+5*s'+3) = _; rw [ch3 _ (hsK _ (hg 3 (by omega)))]; exact e3,
        by show μ3 (C.grp+5*s'+4) = _; rw [ch3 _ (hsK _ (hg 4 (by omega)))]; exact e4, hlv3 l2, hlv3 l3, hlv3 l4⟩)
    ⟨fun f => mrq_seg_tr (T0.kt_seg f) (fun i hi => ch3 _ ⟨Or.inr (by omega), Or.inl (by
        have := f.isLt; simp at hi; omega), Or.inr (by omega)⟩),
      mrq_seg_tr T0.dq_seg (fun i hi => ch3 _ ⟨Or.inr (by omega), Or.inl (by
        simp at hi; omega), Or.inr (by omega)⟩),
      by omega, by omega, mrq_oracleSpan_mono hlv3 T0.kt_span, mrq_oracleSpan_mono hlv3 T0.dq_span,
      (by simpa using hin3.2.2), by have := hin3.2.1; omega, hw3⟩
    ⟨Or.inr (by omega), Or.inr (by omega), Or.inr (by omega)⟩
    (fun s' h1 h2 => mrq_cpR_agree (C.HR s' h1 h2) (hd_ag s' h1 h2) (hk_ag s' h1 h2)
      (hs_ag s' h1 h2) hlv3)
    (fun s' h1 h2 => mrq_apR_agree (C.AR s' h1 h2) (hd_ag s' h1 h2) (hk_ag s' h1 h2))
  refine hcopy.mono (by omega) ?_
  rintro σ4 r4 ⟨hp4, h66, hs4, hr4, hc4, hv4⟩
  refine ⟨fun x hx39 hx => ?_, fun y hy => ?_, hr34.trans hr4, fun s' h1 h2 t ht => ?_⟩
  · rw [hp4 x hx39 (by omega)]
    show (Function.update σ2.loc 63 ret3) x = _
    exact hl3 x hx39 (by omega) (by omega)
  · have e4 : σ4.mem y = μ3 y := hs4 y hy.2.2
    rw [e4, hs3' y ⟨hy.2.1, hy.1⟩, hs2 y hy.1]
    exact hs1' y (by rcases hy.2.1 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)])
  · refine ⟨hc4 s' h1 h2 t ht, ?_⟩
    rw [hv4 s' h1 h2 t ht]
    refine mrq_copyval_kron (M0 := M0) (μ2 := σ2.mem) (μ3 := μ3) (din := C.din) (um := C.um)
      (cat := C.cat) (x := C.X cc) ht (by simpa using harr3) ?_ (hk_ag s' h1 h2 t ht)
      (hd_ag s' h1 h2) (fun hc f => hs_ag s' h1 h2 t ht f (hc f)) ?_
    · intro f i hi p hp
      have hmm := (T0.um_in f).2.1
      have : i*C.cat f+p < C.din f*C.cat f := by nlinarith
      have := T0.um_ge f
      exact ch2 _ (by omega) (by omega)
    · intro hc hd f
      exact ((C.HR s' h1 h2).2.2.2.2.2 t ht f (hc f)).2.2 (hd f)
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
set_option maxHeartbeats 8000000 in
/-- The loop over the columns of a tag block. -/
theorem mrq_cols (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} (hr : C.Regs σ) (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 61 (v 12) (mrqColBody A)) σ r (C.cols*(C.colT c6 c8+20)+20)
      fun σ' r' =>
      (∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σ'.loc x = σ.loc x) ∧
      SameOn C.KBw σ.mem σ'.mem ∧ r ⊆ r' ∧ ∀ cc < C.cols, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hw := hS.space_le
  have hc := hS.const_le
  have T0 := C.tabs
  have hr0 := hr
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g62⟩ := hr
  have hcolsw : C.cols ≤ lim.space := by
    have := C.base_le; omega
  refine IEnds.m8forSum (lim := lim) (P := P) (d := d)
    (fun j σj rj => (∀ x, x ≠ 39 → x ≠ 61 → (x < 63 ∨ 70 < x) → σj.loc x = σ.loc x) ∧
      SameOn C.KBw σ.mem σj.mem ∧ r ⊆ rj ∧ ∀ cc < j, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ rj ∧
        σj.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t)
    C.cols (fun _ => C.colT c6 c8) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h1 h2 h3 => ?_, fun y hy => rfl, Set.Subset.rfl, fun cc hcc => absurd hcc (by omega)⟩
    simp [Function.update_apply, h2]
  · rintro j σj rj hj hl61 ⟨hpres, hsame, hrj, hcells⟩
    have hRj : C.Regs σj := mrq_regs_pres hr0 hpres
    have hμj : SameOn C.KB M0 σj.mem := fun y hy => by rw [hsame y (MRQBlk.KB_KBw C hy)]; exact hμ y hy
    refine (mrq_col A hAgg hKron hC hS hd C hj hRj hl61 hμj (hlive.trans hrj)).mono le_rfl ?_
    rintro σ' r' ⟨hp', hs', hr', hc'⟩
    refine ⟨by rw [hp' 61 (by norm_num) (by norm_num)]; exact hl61, fun x h1 h2 h3 => ?_,
      fun y hy => ?_, hrj.trans hr', fun cc hcc s' h1 h2 t ht => ?_⟩
    · simp only [Function.update_apply, if_neg h2]
      rw [hp' x h1 h3, hpres x h1 h2 h3]
    · dsimp only
      rw [hs' y ⟨hy.1, hy.2.1, by rcases hy.2.2 with h | h <;> simp [h]⟩]
      exact hsame y hy
    · dsimp only
      by_cases hcj : cc = j
      · subst hcj
        exact hc' s' h1 h2 t ht
      · have hcj' : j < C.cols := hj
        obtain ⟨hin, hval⟩ := hcells cc (by omega) s' h1 h2 t ht
        refine ⟨hr' hin, ?_⟩
        obtain ⟨b1, b2⟩ := mrq_cell_bounds C.hvp h1 h2 ht (by omega : cc < C.cols)
        have hve := C.hvend
        have h8 := T0.sm_le
        rw [hs' _ ⟨Or.inl (by omega), Or.inl (by omega), Or.inr (Or.inr (fun s'' k1 k2 t'' kt heq =>
          hcj (mrq_cell_ne C.hvp h1 h2 k1 k2 ht kt (by omega) hcj' heq)))⟩, hval]
  · rintro σ' r' h61 ⟨hpres, hsame, hr', hcells⟩
    exact ⟨hpres, hsame, hr', hcells⟩
  · rintro j σj rj hj hl61 ⟨hpres, hsame, hr', hcells⟩
    have h12 : σj.loc 12 = C.cols := by rw [hpres 12 (by norm_num) (by norm_num) (by norm_num)]; exact g12
    exact ⟨by ngk_side [h12], by simp [Expr.val, h12], by ngk_side [h12]⟩
  · omega
  · have e1 : (v 12).cost = 1 := rfl
    simp only [e1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
/-- **`tagblk`**: `h2q3mrTagblk` for one tag block. -/
theorem mrq_tagblk (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) {M0 : ℕ → ℤ} {live : Set ℤ} (C : MRQBlk lim M0 live)
    {σ : State} {r : Set ℤ} {bank t : ℕ} (hr : C.Regs0 σ bank t)
    (hμ : SameOn C.KB M0 σ.mem) (hlive : live ⊆ r) :
    IEnds lim P d (h2q3mrTagblk A) σ r (C.tagT c6 c8) fun σ' r' =>
      (∀ x, x ≠ 39 → x ≠ 57 → x ≠ 61 → x ≠ 62 → x ≠ 64 → (x < 63 ∨ 70 < x) →
        σ'.loc x = σ.loc x) ∧ σ'.loc 57 = ((C.vp C.e : ℕ) : ℤ) ∧
      SameOn C.KBw σ.mem σ'.mem ∧ r ⊆ r' ∧ ∀ cc < C.cols, ∀ s', C.s ≤ s' → s' < C.e →
        ∀ t < C.keys s', ((C.vp s'+t*C.cols+cc : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (C.vp s'+t*C.cols+cc) =
          mrqCVal M0 C.din C.um C.cat C.kt C.pw (C.X cc) (C.desc s') (C.kp s') t := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59, g14, g58, hbase⟩ := hr
  unfold h2q3mrTagblk
  have hb1 := C.base_le
  have hb2 := C.cc_le
  rw [hbase] at hb1
  have hb3 : t*(C.cols*C.count) ≤ lim.space := by omega
  have hb4 : bank+t*(C.cols*C.count) ≤ lim.space := by omega
  have n1 : (0 : ℤ) ≤ ((C.cols*C.count : ℕ) : ℤ) := by positivity
  have n2 : (0 : ℤ) ≤ ((t*(C.cols*C.count) : ℕ) : ℤ) := by positivity
  have n3 : (0 : ℤ) ≤ ((bank+t*(C.cols*C.count) : ℕ) : ℤ) := by positivity
  have n4 : ((C.cols*C.count : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb2
  have n5 : ((t*(C.cols*C.count) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb3
  have n6 : ((bank+t*(C.cols*C.count) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hb4
  push_cast at n1 n2 n3 n4 n5 n6
  refine IEnds.ngkSetV ((C.base : ℕ) : ℤ) (by
      simp only [Expr.val, Op.eval, g14, g58, g12, g11, hbase]; push_cast; ring)
    (by
      simp only [Expr.Safe, Limits.Addr, Op.eval, Expr.val, abs_le, g14, g58, g12, g11]
      repeat' (first | exact trivial | constructor)
      all_goals first | omega | nlinarith [n1, n2, n3, n4, n5, n6, hw])
    (by simp only [OracleNativeExpressionReads]; trivial)
    (by simp only [Expr.cost]; unfold MRQBlk.tagT; omega) ?_
  have hr1 : C.Regs ⟨Function.update σ.loc 62 ((C.base : ℕ) : ℤ), σ.mem⟩ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Function.update_apply, g11, g12, g16, g17, g28, g29, g31, g35, g36, g37, g56, g57, g59]
  refine IEnds.seq (C.cols*(C.colT c6 c8+20)+20) (mrq_cols A hAgg hKron hC hS hd C hr1 hμ hlive) ?_
    (by simp only [Expr.cost]; unfold MRQBlk.tagT; omega)
  rintro σc rc ⟨hpc, hsc, hrc, hcc⟩
  have hRc : C.Regs σc := mrq_regs_pres hr1 hpc
  have hμc : SameOn C.KB M0 σc.mem := fun y hy => by rw [hsc y (MRQBlk.KB_KBw C hy)]; exact hμ y hy
  refine (mrq_tag_adv (P := P) (d := d) C hS hRc hμc (hlive.trans hrc)).mono ?_ ?_
  · simp only [Expr.cost]; unfold MRQBlk.tagT; omega
  rintro σ' r' ⟨hpa, h57, hma, hra⟩
  refine ⟨fun x h1 h2 h3 h4 h5 h6 => ?_, h57, fun y hy => ?_, hrc.trans hra.ge, fun cc hcc' s' h1 h2 t ht => ?_⟩
  · rw [hpa x h2 h5, hpc x h1 h3 h6]
    simp [Function.update_apply, h4]
  · rw [hma, hsc y hy]
  · rw [hma, hra]
    exact hcc cc hcc' s' h1 h2 t ht
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}
set_option maxHeartbeats 8000000 in
theorem mrq_blocks_body (Ad : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 Ad P)
    (hKron : MRQKronSpec c8 Ad P) (hC : P[Ad.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (A : MRQAll lim M0 live) {σ0 σ : State} {r0 r : Set ℤ} {i : ℕ}
    (hg : MRQRegs0 A σ0) (hμ0 : ∀ y, (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) →
      (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) → σ0.mem y = M0 y) (hlive : live ⊆ r0)
    (hinv : MRQInv A σ0 r0 i σ r) (hi : i < A.C.e) :
    IEnds lim P d (mrqBody Ad) σ r (A.bT c6 c8 i) fun σ' r' =>
      MRQInv A σ0 r0 (mrqEnd A.tag A.C.e i) σ' r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨he1, he2, he3⟩ := mrqEnd_spec A.tag A.C.e i
  have hes1 := mrqEnd_le A.tag hi
  obtain ⟨hli, hr0r, hcells⟩ := (⟨hinv.lo, hinv.live, hinv.cells⟩ :
    A.C.s ≤ i ∧ r0 ⊆ r ∧ _)
  set e := mrqEnd A.tag A.C.e i with he
  obtain ⟨ht1, ht2, ht3⟩ := A.htag i hinv.lo hi
  have hgrp := A.C.hgrp
  have hv0 := A.hv0
  have hvs := A.C.hvend
  have hsm := A.C.tabs.sm_le
  have ha := A.C.tabs.a_le
  have ha2 := A.C.tabs.a2_le
  have hvi : A.C.vp A.C.s ≤ A.C.vp i := A.vmono le_rfl hinv.lo hinv.hi
  have hve : A.C.vp i ≤ A.C.vp e := A.vmono hinv.lo (by omega) (by omega)
  have hvce : A.C.vp e ≤ A.C.vp A.C.e := A.vmono (by omega) (by omega) le_rfl
  have hbT : (A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8 + 40*(e-i)+200 = A.bT c6 c8 i := by
    rw [MRQAll.tagT_eq]
    unfold MRQAll.bT MRQAll.K0
    rw [MRQAll.u_sum]
    ring
  have hcellL : ∀ j, j < A.C.e → A.C.grp+5*j < A.C.vp A.C.s := fun j hj => by omega
  have hcellKB : ∀ j, j < A.C.e → A.KBp i (A.C.grp+5*j) := fun j hj =>
    ⟨Or.inl (by have := hcellL j hj; omega), Or.inl (by have := hcellL j hj; omega), Or.inl (hcellL j hj)⟩
  have hcm : ∀ j, A.C.s ≤ j → j < A.C.e → σ.mem (A.C.grp+5*j) = (A.tag j : ℤ) := fun j h1 h2 => by
    rw [← hinv.mem _ (hcellKB j h2), hμ0 _ (hcellKB j h2).1 (hcellKB j h2).2.1]
    exact (A.htag j h1 h2).1
  have hcl : ∀ j, A.C.s ≤ j → j < A.C.e → ((A.C.grp+5*j : ℕ) : ℤ) ∈ r := fun j h1 h2 =>
    hinv.live (hlive (by exact (A.htag j h1 h2).2.1))
  have hR : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
      x = 35 ∨ x = 36 ∨ x = 37) → σ.loc x = σ0.loc x := fun x hx => by
    refine hinv.regs x ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> omega
  have key : ∀ σ1 : State, σ1.loc 58 = (A.tag i : ℤ) → σ1.loc 59 = ((i+1 : ℕ) : ℤ) → σ1.loc 60 = 1 →
      (∀ x, x ≠ 58 → x ≠ 59 → x ≠ 60 → σ1.loc x = σ.loc x) → σ1.mem = σ.mem →
      IEnds lim P d (mrqScan ;; h2q3mrTagblk Ad ;; .set 56 (v 59)) σ1 r
        ((A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8+40*(e-i)+120)
        fun σ' r' => MRQInv A σ0 r0 e σ' r' := by
    intro σ1 h58 h59 h60 hpres hm1
    have hz : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
        x = 35 ∨ x = 36 ∨ x = 37) → σ1.loc x = σ0.loc x := fun x hx => by
      rw [hpres x (by omega) (by omega) (by omega)]; exact hR x hx
    have hscan := mrq_scan (P := P) (d := d) hS A.tag (s := i) (s1 := A.C.e) (grp := A.C.grp)
      (σ0 := σ1) (σ := σ1) (r := r) hi (by have := A.C.hgrp; omega)
      (fun j h1 h2 => ⟨by rw [hm1]; exact hcm j (by omega) h2, hcl j (by omega) h2⟩)
      (by rw [hz 2 (by omega)]; exact hg.g2) (by rw [hz 17 (by omega)]; exact hg.g17) h58
      (Nat.lt_succ_self i) (by omega) ⟨fun _ _ _ => rfl, h59, h60, rfl⟩
    refine IEnds.seq (40*(e-(i+1))+50) hscan ?_ (by omega)
    rintro σ2 r2 ⟨hp2, h59', hm2, hr2⟩
    subst hr2
    have hσ2 : ∀ x, x ≠ 58 → x ≠ 59 → x ≠ 60 → σ2.loc x = σ.loc x := fun x a b c => by
      rw [hp2 x b c, hpres x a b c]
    have hr0' : ∀ x, (x = 2 ∨ x = 11 ∨ x = 12 ∨ x = 14 ∨ x = 16 ∨ x = 17 ∨ x = 28 ∨ x = 29 ∨ x = 31 ∨
        x = 35 ∨ x = 36 ∨ x = 37) → σ2.loc x = σ0.loc x := fun x hx => by
      rw [hσ2 x (by omega) (by omega) (by omega), hR x hx]
    have hr0 : (A.blk i e hinv.lo (by omega) (by omega) ht3).Regs0 σ2 A.bank (A.tag i) :=
      ⟨by rw [hr0' 11 (by omega)]; exact hg.g11, by rw [hr0' 12 (by omega)]; exact hg.g12,
       by rw [hr0' 16 (by omega)]; exact hg.g16, by rw [hr0' 17 (by omega)]; exact hg.g17,
       by rw [hr0' 28 (by omega)]; exact hg.g28, by rw [hr0' 29 (by omega)]; exact hg.g29,
       by rw [hr0' 31 (by omega)]; exact hg.g31, by rw [hr0' 35 (by omega)]; exact hg.g35,
       by rw [hr0' 36 (by omega)]; exact hg.g36, by rw [hr0' 37 (by omega)]; exact hg.g37,
       by rw [hσ2 56 (by omega) (by omega) (by omega)]; exact hinv.r56,
       by rw [hσ2 57 (by omega) (by omega) (by omega)]; exact hinv.r57, h59',
       by rw [hr0' 14 (by omega)]; exact hg.g14,
       by rw [hp2 58 (by omega) (by omega)]; exact h58, rfl⟩
    have hμb : SameOn (A.blk i e hinv.lo (by omega) (by omega) ht3).KB M0 σ2.mem := fun y hy => by
      rw [hm2, hm1, ← hinv.mem y ⟨hy.1, hy.2.1, ?_⟩]
      · exact hμ0 y hy.1 hy.2.1
      · rcases hy.2.2 with h | h
        · exact Or.inl (by rw [← hv0]; exact h)
        · exact Or.inr (le_trans hve h)
    refine IEnds.seq ((A.blk i e hinv.lo (by omega) (by omega) ht3).tagT c6 c8)
      (mrq_tagblk Ad hAgg hKron hC hS hd _ hr0 hμb (hlive.trans hinv.live)) ?_ (by omega)
    rintro σ3 r3 ⟨hp3, h57, hm3, hr3, hcl3⟩
    refine IEnds.ngkSetLV ((e : ℕ) : ℤ) (by show σ3.loc 59 = _; rw [hp3 59 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h59')
      (by simp [Expr.Safe] <;> omega) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
    have hmem3 : ∀ y, ((y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) ∧ (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y)) →
        (y < A.C.vp i ∨ A.C.vp e ≤ y) → σ3.mem y = σ.mem y := fun y h1 h2 => by
      rw [hm3 y ⟨h1.1, h1.2, h2⟩, hm2, hm1]
    refine ⟨hinv.lo.trans (by omega), by omega, fun x h39 h56 h57' h58' h59'' h60' h61 h62 h64 hx => ?_,
      by simp, by simp [Function.update_apply]; exact h57, fun y hy => ?_, hinv.live.trans hr3,
      fun s' h1 h2 cc hcc t ht => ?_⟩
    · simp only [Function.update_apply, if_neg h56]
      rw [hp3 x h39 h57' h61 h62 h64 hx, hp2 x h59'' h60', hpres x h58' h59'' h60']
      exact hinv.regs x h39 h56 h57' h58' h59'' h60' h61 h62 h64 hx
    · show σ0.mem y = σ3.mem y
      rw [hmem3 y ⟨hy.1, hy.2.1⟩ (by rcases hy.2.2 with h | h <;> [exact Or.inl (by omega); exact Or.inr h])]
      exact hinv.mem y ⟨hy.1, hy.2.1, by rcases hy.2.2 with h | h <;> [exact Or.inl h; exact Or.inr (by omega)]⟩
    · by_cases hs' : s' < i
      · obtain ⟨hl, hv⟩ := hinv.cells s' h1 hs' cc hcc t ht
        obtain ⟨b1, b2⟩ := mrq_cell_bounds (vp := A.C.vp) (keys := A.C.keys) (s := A.C.s) (e := i)
          (cols := A.C.cols) (fun s'' a b => A.C.hvp s'' a (by omega)) h1 hs' ht hcc
        refine ⟨hr3 hl, ?_⟩
        show σ3.mem _ = _
        rw [hmem3 _ ⟨Or.inl (by omega), Or.inl (by omega)⟩ (Or.inl b2)]
        exact hv
      · have hi' : i ≤ s' := by omega
        have htg : A.tag s' = A.tag i := by
          rcases Nat.eq_or_lt_of_le hi' with h | h
          · rw [← h]
          · exact (he3 s' h h2).2
        obtain ⟨hl, hv⟩ := hcl3 cc hcc s' hi' h2 t ht
        refine ⟨hl, ?_⟩
        refine (hv : σ3.mem (A.C.vp s'+t*A.C.cols+cc) = _).trans ?_
        rw [MRQAll.Val, htg]
        rfl
  unfold mrqBody
  have h17 : σ.loc 17 = A.C.grp := by rw [hR 17 (by omega)]; exact hg.g17
  have h56 := hinv.r56
  have hl : ((A.C.grp : ℤ)+5*i) ∈ r := by simpa using hcl i hinv.lo hi
  have hgi : A.C.grp+5*i < lim.space := by omega
  refine IEnds.ngkSetV (A.tag i : ℤ) (by
      simp only [Expr.val, Op.eval, h17, h56]
      have e : ((A.C.grp : ℤ)+((5:ℕ):ℤ)*i) = ((A.C.grp+5*i : ℕ) : ℤ) := by push_cast; ring
      rw [e, Int.toNat_natCast]; exact hcm i hinv.lo hi)
    (by ngk_side [h17, h56]) (by ngk_side [h17, h56, hl]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (((i+1 : ℕ)) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h56])
    (by ngk_side [h56]) (by ngk_side [h56]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.ngkSetV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side [])
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.mono (key _ ?_ ?_ ?_ ?_ ?_) ?_ (fun _ _ h => h)
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro x a b c; simp [Function.update_apply, a, b, c]
  · rfl
  · simp [Expr.cost]; omega
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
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
variable {lim : Limits} {P : Program} {d : ℕ} {M0 : ℕ → ℤ} {live : Set ℤ}
set_option maxHeartbeats 8000000 in
theorem mrq_blocks (Ad : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 Ad P)
    (hKron : MRQKronSpec c8 Ad P) (hC : P[Ad.run+1]? = some h2q3m9Body) (hS : Std lim)
    (hd : d+4 ≤ lim.depth) (A : MRQAll lim M0 live) {σ0 : State} {r0 : Set ℤ}
    (hg : MRQRegs0 A σ0) (g1 : σ0.loc 1 = ((A.C.s : ℕ) : ℤ))
    (g5 : σ0.loc 5 = ((A.C.vp A.C.s : ℕ) : ℤ))
    (hμ0 : ∀ y, (y < A.C.sm ∨ A.C.sm+A.C.F ≤ y) →
      (y < A.C.a1 ∨ A.C.a2+A.C.V ≤ y) → σ0.mem y = M0 y) (hlive : live ⊆ r0) :
    IEnds lim P d (h2q3mrBlocks Ad) σ0 r0 (A.T c6 c8) fun σ' r' =>
      MRQInv A σ0 r0 A.C.e σ' r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hw0 : 0 ≤ lim.word := by omega
  have hse := A.C.hse
  have hs : ∀ i σ r, MRQInv A σ0 r0 i σ r →
      ((Cond.lt (v 56) (v 2)).Safe lim σ ∧ ¬ (Cond.lt (v 56) (v 2)).Holds σ ∧
        OracleNativeConditionReads σ r (Cond.lt (v 56) (v 2)) ∧ MRQInv A σ0 r0 A.C.e σ r ∧
        (Cond.lt (v 56) (v 2)).cost+1 ≤ (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
          ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10) ∨
      ((Cond.lt (v 56) (v 2)).Safe lim σ ∧ (Cond.lt (v 56) (v 2)).Holds σ ∧
        OracleNativeConditionReads σ r (Cond.lt (v 56) (v 2)) ∧
        IEnds lim P d (mrqBody Ad) σ r (A.bT c6 c8 i) (fun σ' r' => ∃ i', (i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) ∧
          MRQInv A σ0 r0 i' σ' r') ∧
        ∀ i', (i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) →
          (Cond.lt (v 56) (v 2)).cost+1+A.bT c6 c8 i +
            ((if i' < A.C.e then (A.tags-A.tag i')*(A.K0 c6 c8+10) else 0) +
              ∑ j ∈ Finset.Ico i' A.C.e, A.u j + 10) ≤
            (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
              ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10 ∧ A.C.e - i' < A.C.e - i) := by
    intro i σ r hinv
    have h2 : σ.loc 2 = A.C.e := by
      rw [hinv.regs 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hg.g2
    have h56 := hinv.r56
    by_cases hi : i < A.C.e
    · right
      refine ⟨by ngk_side [h56, h2], by ngk_side [h56, h2], by ngk_side [h56, h2],
        (mrq_blocks_body Ad hAgg hKron hC hS hd A hg hμ0 hlive hinv hi).mono le_rfl
          (fun σ' r' h => ⟨_, ⟨hi, rfl⟩, h⟩), ?_⟩
      rintro i' ⟨-, rfl⟩
      obtain ⟨he1, he2, he3⟩ := mrqEnd_spec A.tag A.C.e i
      have hes1 := mrqEnd_le A.tag hi
      refine ⟨?_, by omega⟩
      have hlo := hinv.lo
      have hhi := hinv.hi
      unfold MRQAll.bT
      generalize mrqEnd A.tag A.C.e i = e at he1 he2 he3 hes1 ⊢
      obtain ⟨ht1, -, ht3⟩ := A.htag i hinv.lo hi
      have hsplit : ∑ j ∈ Finset.Ico i A.C.e, A.u j =
          ∑ j ∈ Finset.Ico i e, A.u j + ∑ j ∈ Finset.Ico e A.C.e, A.u j :=
        (Finset.sum_Ico_consecutive _ he1.le hes1).symm
      rw [if_pos hi]
      by_cases hlt : e < A.C.e
      · rw [if_pos hlt]
        obtain ⟨-, -, ht3e⟩ := A.htag e (by omega) hlt
        have htl : A.tag i < A.tag e := lt_of_le_of_ne (A.hmono i e hinv.lo he1.le hlt)
          (by rcases he2 with h | h
              · omega
              · exact fun x => h x.symm)
        have hm : (A.tags - A.tag e + 1)*(A.K0 c6 c8+10) ≤ (A.tags - A.tag i)*(A.K0 c6 c8+10) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at hm
        simp only [Cond.cost, Expr.cost]
        omega
      · rw [if_neg hlt]
        have hee : e = A.C.e := by omega
        have hm : (A.K0 c6 c8+10) ≤ (A.tags - A.tag i)*(A.K0 c6 c8+10) :=
          Nat.le_mul_of_pos_left _ (by omega)
        have h0 : ∑ j ∈ Finset.Ico e A.C.e, A.u j = 0 := by rw [hee]; simp
        simp only [Cond.cost, Expr.cost]
        omega
    · left
      have : i = A.C.e := by have := hinv.hi; omega
      subst this
      refine ⟨by ngk_side [h56, h2], by ngk_side [h56, h2], by ngk_side [h56, h2], hinv, ?_⟩
      simp [Cond.cost, Expr.cost]
  rw [h2q3mrBlocks_eq]
  refine IEnds.ngkSetV ((A.C.s : ℕ) : ℤ) (by simpa [Expr.val] using g1) (by ngk_side [g1])
    (by ngk_side [g1]) (by simp [Expr.cost]; unfold MRQAll.T; omega) ?_
  refine IEnds.ngkSetV ((A.C.vp A.C.s : ℕ) : ℤ) (by simpa [Expr.val] using g5) (by ngk_side [g5])
    (by ngk_side [g5]) (by simp [Expr.cost]; unfold MRQAll.T; omega) ?_
  refine IEnds.mono (mrq_while_ind (lim := lim) (P := P) (d := d) (c := .lt (v 56) (v 2))
    (s := mrqBody Ad) (Q := fun σ' r' => MRQInv A σ0 r0 A.C.e σ' r')
    (J := fun i σ r => MRQInv A σ0 r0 i σ r) (μ := fun i => A.C.e - i)
    (T := fun i => (if i < A.C.e then (A.tags-A.tag i)*(A.K0 c6 c8+10) else 0) +
      ∑ j ∈ Finset.Ico i A.C.e, A.u j + 10)
    (b := fun i => A.bT c6 c8 i) (R := fun i i' => i < A.C.e ∧ i' = mrqEnd A.tag A.C.e i) hs
    A.C.s _ r0 ?_) ?_ (fun _ _ h => h)
  · refine ⟨le_rfl, hse, fun x h39 h56 h57 h58 h59 h60 h61 h62 h64 hx => ?_, by simp, by simp [Function.update_apply, g5],
      fun y hy => rfl, Set.Subset.rfl, fun s' h1 h2 => absurd h2 (by omega)⟩
    simp [Function.update_apply, h56, h57]
  · by_cases hlt : A.C.s < A.C.e
    · rw [if_pos hlt]
      simp only [MRQAll.T, Cond.cost, Expr.cost]
      have : (A.tags - A.tag A.C.s)*(A.K0 c6 c8+10) ≤ A.tags*(A.K0 c6 c8+10) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega
    · rw [if_neg hlt]
      have : A.C.e = A.C.s := by omega
      simp only [MRQAll.T, Cond.cost, Expr.cost, this]
      simp
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
set_option maxHeartbeats 8000000 in
/-- (glue) The bank from its parts. -/
theorem frontierL2WBF_bank_of (ps : PlanStage) (hD : Nonempty (L2WBDir ps)) (hV : Nonempty (L2WBVec ps))
    (hS : Nonempty L2WBSrc) : Nonempty (L2WBBank ps) := by
  obtain ⟨Dr⟩ := hD
  obtain ⟨V⟩ := hV
  obtain ⟨S⟩ := hS
  obtain ⟨s1,k1,h1⟩ := Dr.scratch_poly
  obtain ⟨s2,k2,h2⟩ := V.scratch_poly
  obtain ⟨s3,k3,h3⟩ := Dr.word_poly
  obtain ⟨s4,k4,h4⟩ := V.word_poly
  refine ⟨{
    lib := l2wbBankLib Dr V S
    entry := 0
    C := Dr.C+V.C+S.C+20
    depth := fun pars => V.depth pars+(Dr.depth+S.depth+1)
    depth_poly := l2wb_depth_poly _ V.depth_poly
    scratch := fun pars => 2*Dr.scratch pars+V.scratch pars
    scratch_poly := ?_
    word := fun pars => Dr.word pars+V.word pars+S.word
    word_poly := ?_
    spec := ?_ }⟩
  · refine ⟨s1+s2+1+1,k1+k2,fun pars => ?_⟩
    show 2*Dr.scratch pars+V.scratch pars ≤ _
    have a1 := polyBound_mono (show s1 ≤ s1+s2 by omega) (show k1 ≤ k1+k2 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s1+s2 by omega) (show k2 ≤ k1+k2 by omega) pars
    have e1 := h2Q_polyBound_succ (s1+s2) (k1+k2) pars
    have e2 := h2Q_polyBound_succ (s1+s2+1) (k1+k2) pars
    have := h1 pars; have := h2 pars
    omega
  · refine ⟨s3+s4+S.word+1+1,k3+k4,fun pars => ?_⟩
    show Dr.word pars+V.word pars+S.word ≤ _
    have a1 := polyBound_mono (show s3 ≤ s3+s4+S.word by omega) (show k3 ≤ k3+k4 by omega) pars
    have a2 := polyBound_mono (show s4 ≤ s3+s4+S.word by omega) (show k4 ≤ k3+k4 by omega) pars
    have a3 := h2Q_polyBound_ge (s3+s4+S.word) (k3+k4) pars
    have e1 := h2Q_polyBound_succ (s3+s4+S.word) (k3+k4) pars
    have e2 := h2Q_polyBound_succ (s3+s4+S.word+1) (k3+k4) pars
    have := h3 pars; have := h4 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e D hLaid hLay hOut hPlan hfe hDep
    hSp hsw hWd
  obtain ⟨hb0,hID,hIV,hIS⟩ := l2wbBankLib_installed Dr V S hInst
  have hWall : ((Dr.word (foldedScratchOracleTask.pars x)+V.word (foldedScratchOracleTask.pars x)+
      S.word : ℕ) : ℤ) ≤ lim.word := hWd
  push_cast at hWall
  have n1 := Int.natCast_nonneg (Dr.word (foldedScratchOracleTask.pars x))
  have n2 := Int.natCast_nonneg (V.word (foldedScratchOracleTask.pars x))
  have n3 := Int.natCast_nonneg S.word
  have hWD : (Dr.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWV : (V.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := by omega
  have hWS : (S.word : ℤ) ≤ lim.word := by omega
  have hTX : (Dr.C+V.C+S.C+20)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      Dr.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      V.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      S.C*((D.map l2wPanelWork).sum+1)+
      (S.C*l2wBankWork x hp plan+Dr.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        S.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        20*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by ring
  have hSp' : e+(2*Dr.scratch (foldedScratchOracleTask.pars x)+V.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hDep' : d+(V.depth (foldedScratchOracleTask.pars x)+(Dr.depth+S.depth+1)) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hDir := Dr.spec (base+1) P hID lim (d+1) x hp hn source plan mem live gh.lay _ r fr e D
    hLaid.1.2.2.1 hOut hPlan hfe (by omega) (by omega) hsw hWD
  refine IMeets.of_body hb0 ?_
  unfold l2wbBankBody
  refine IEnds.callToThen (l := [(r : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(e : ℤ)]) hDir ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side []
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨d₁,f₁,rfl,hf₁,hL1,hF1,hDirAt,hSz⟩
  have hDirAt' := hDirAt
  obtain ⟨m,dk,rk,hSeg1,hSp1,hed1,hd1f1,hedk,hdkf,hSpdk,herk,hrkf,hSprk,hWit,-,hRank⟩ := hDirAt'
  have hlow1 : ∀ z < e, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hlow1 z (by omega)) hL1
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hlow1 z (by omega)) hL1
  have hVec := V.spec (base+1+(Dr.lib (base+1)).length) P hIV lim (d+1) x hp hn source plan gh μ₁
    live₁ r fr e d₁ f₁ D hLaid1 hLay hOut hPlan1 hfe hDirAt (by omega) (by omega) hsw hWV
  refine IEnds.callToThen hVec ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨d₂,f₂,rfl,hf₂,hL2,hF2,hVecAt⟩
  have hVA := hVecAt m dk rk hSeg1
  obtain ⟨vt,hSeg2,hSp2,hf1d2,hd2f2,hf1vt,hvtf2,hSpvt,hVals⟩ := hVA
  have hk1 : ∀ z < f₁, μ₂ z = μ₁ z := fun z hz => hF2 z hz
  have hPlan2 := l2wPlanAt_transport hPlan1 (fun z hz => hk1 z (by omega)) hL2
  have hSeg1' : Seg μ₂ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] := fun i hi => by
    simp at hi; rw [hk1 _ (by omega)]; exact hSeg1 i (by simpa using hi)
  have hRank2 : ∀ j : Fin D.length, ∃ rp : ℕ, μ₂ (rk+j.val) = rp ∧ rp+D[j].cols.length ≤ f₂ ∧
      oracleLightDenseSpan live₂ rp D[j].cols.length ∧ ∀ v < D[j].cols.length, ∃ i < m, μ₂ (rp+v) = (i : ℤ) := by
    intro j
    obtain ⟨rp,a1,a2,a3,a4,a5⟩ := hRank j
    have := j.isLt
    refine ⟨rp,by rw [hk1 _ (by omega)]; exact a1,by omega,fun i b1 b2 => hL2 (a4 i b1 b2),fun v hv => ?_⟩
    obtain ⟨i,hi,c1,-⟩ := a5 v hv
    exact ⟨i,hi,by rw [hk1 _ (by omega)]; exact c1⟩
  have hSrc := S.spec (base+1+(Dr.lib (base+1)).length+(V.lib (base+1+(Dr.lib (base+1)).length)).length)
    P hIS lim (d+1) D μ₂ live₂ gh.lay _ r fr e d₁ f₁ d₂ f₂ m dk rk vt hPlan2 hfe hSeg1' hSeg2
    (fun i a b => hL2 (hSp1 i a b)) hSp2 hed1 hd1f1 hf1d2 hd2f2 (by omega) hvtf2
    (fun i a b => hL2 (hSprk i a b)) hSpvt hRank2
    (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hSrc ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₃ live₃ ⟨st,f,rfl,hf2st,hstf,hff,hmst,hlst,hL3,hF3,hSpst,hstf',hTab⟩
  refine IEnds.setTo (st : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hk2 : ∀ z < f₂, μ₃ z = μ₂ z := fun z hz => hF3 z (Or.inl hz)
  refine ⟨st,f,by simp [frame,setLocal],by omega,hstf,by beta_reduce; omega,hmst,hlst,
    hL1.trans (hL2.trans hL3),fun z hz => ?_,?_⟩
  · dsimp only
    rw [hF3 z (Or.inl (by omega)),hF2 z (by omega),hF1 z (Or.inl hz)]
  -- the column sources
  intro inst hW hG
  have hG3 := hG.2.2.1
  refine ⟨hSpst,by omega,hstf',fun j => ?_⟩
  obtain ⟨sp,rp,a1,a2,a3,a4,a5,a6,a7⟩ := hTab j
  obtain ⟨rp',b1,b2,b3,b4,b5⟩ := hRank j
  have hj := j.isLt
  have hrp : rp' = rp := by
    have : μ₂ (rk+j.val) = μ₁ (rk+j.val) := hk1 _ (by omega)
    rw [this,b1] at a2; exact_mod_cast a2
  subst rp'
  -- a column's vector
  have hcol : ∀ v < D[j].cols.length, ∃ (i : ℕ) (jw : Fin D.length) (vw : ℕ), i < m ∧
      μ₂ (rp+v) = (i : ℤ) ∧ vw < D[jw].cols.length ∧
      Seg μ₂ (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) ∧
      l2wbColKey D[j] v = l2wbColKey D[jw] vw := by
    intro v hv
    obtain ⟨i,hi,c1,c2⟩ := b5 v hv
    obtain ⟨jw,vw,hvw,hSegw⟩ := hWit i hi
    refine ⟨i,jw,vw,hi,by rw [hk1 _ (by omega)]; exact c1,hvw,fun t ht => ?_,c2 jw vw hSegw⟩
    have : t < 15 := by simpa [l2wbColKey,l2wGroupWords] using ht
    rw [hk1 _ (by omega)]; exact hSegw t ht
  have hc0 : 0 < D[j].cols.length := (hG3 j).2.2.2.1
  obtain ⟨i0,jw0,vw0,hi0,c0,hvw0,hSeg0,hkey0⟩ := hcol 0 hc0
  obtain ⟨q0,-,hinner0,-⟩ := hVals inst hW hG i0 hi0 jw0 vw0 hSeg0
  obtain ⟨i0',e0,e1⟩ := a6 hc0
  have hi0' : i0' = i0 := by
    rw [Nat.add_zero] at c0
    rw [c0] at e0; exact_mod_cast e0.symm
  subst i0'
  have hrf0 := frontierL2WBK_rowFree_done x hp hn source plan hW D hG j jw0 0 vw0 hc0 hvw0 hkey0
  refine ⟨sp,a1,?_,by omega,a4,a5,fun v => ?_⟩
  · change μ₃ (st+2+2*j.val) = _
    rw [e1,hinner0,hrf0.1]
  obtain ⟨i,jw,vw,hi,c1,hvw,hSegw,hkey⟩ := hcol v.val v.isLt
  obtain ⟨q,d1,d2,d3,d4,d5,d6⟩ := hVals inst hW hG i hi jw vw hSegw
  obtain ⟨i',g1,g2⟩ := a7 v.val v.isLt
  have hii : i' = i := by
    rw [c1] at g1; exact_mod_cast g1.symm
  subst i'
  have hrf := frontierL2WBK_rowFree_done x hp hn source plan hW D hG j jw v.val vw v.isLt hvw hkey
  refine ⟨q,by change μ₃ (sp+v.val) = _; rw [g2,d1],by omega,by rw [hrf0.1, ← hrf0.1, hrf.1]; omega,
    fun t b1' b2' => hL3 (by rw [hrf.1] at b2'; exact d5 t b1' b2'),fun c hc => ?_⟩
  rw [hrf.1] at hc
  change μ₃ (q+c) = _
  rw [hk2 _ (by omega),d6 c hc,hrf.2 c]
end
end Frontier
end APSPResearch

end
