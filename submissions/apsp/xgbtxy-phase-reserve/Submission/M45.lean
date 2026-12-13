module

public import Submission.M34
public import Submission.M35
public import Submission.M42
public import Submission.M43

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Theorem 17 for the all-edges host

The all-edges host obeys the bound of Theorem 17 with the parameters `D = ⌊n^{1/18}⌋`,
`g = ⌈D^{0.0315}⌉`: `claim_ae_theorem_17₂₆ : Claim.Theorem_17 aeModel strassen paramD₂₆ paramG₂₆`.
Beside the host of Theorem 17 it fills the `n²` marks, `O(n²)`, and makes at most `n²` more scans
of `O(√D/g)` steps, `O(n² √D/g)`; both are within the third term `n² D g`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## From a host to the claim -/

/-- `claim17_of_host` for the all-edges task. -/
theorem aeClaim17_of_host (MM : ℕ → ℝ) (D g : ℕ → ℕ) (time : (List ℕ → ℕ) → ℕ → ℕ → ℕ)
    (need : (List ℕ → Need) → ℕ → ℕ → Need)
    (host : ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves aeTask (Q ++ R) p' (time Tn) (need r) ∧ PolyNeed (need r))
    (bound : ObeysBound17 MM D g time) :
    Claim.Theorem_17 aeModel MM D g := by
  obtain ⟨C, hC, bound⟩ := bound
  refine ⟨C, hC, fun T hT => ?_⟩
  obtain ⟨Q, pS, Tn, r, hpoly, hsolves, hle⟩ := hT
  obtain ⟨R, p', hs, hp⟩ := host Q pS Tn r hpoly hsolves
  exact ⟨timeUpTo (time Tn), hs.solvedIn hp, fun n κ u h16 hDn hg1 hg hκ hu =>
    timeUpTo_le fun U hU =>
      bound Tn T hle n U κ h16 hDn hg1 hg hκ (hU.trans (max_le hu (by positivity)))⟩

/-! ## The need -/

/-- The need of the all-edges host is polynomial if that of the host of Theorem 17 is. -/
theorem aeHostNeed_poly {Dfun Gfun wD wG : ℕ → ℕ} {need : List ℕ → Need}
    (h : PolyNeed (hostNeed Dfun Gfun wD wG need)) :
    PolyNeed (aeHostNeed Dfun Gfun wD wG need) := by
  have hw : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).word :=
    h.word PolyBounded.fst PolyBounded.snd
  have hc : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).cells :=
    h.cells PolyBounded.fst PolyBounded.snd
  have hd : PolyBounded fun n U => (hostNeed Dfun Gfun wD wG need n U).depth :=
    h.depth PolyBounded.fst PolyBounded.snd
  unfold aeHostNeed
  poly_need [hw, hc, hd, PolyBounded.fst]

/-! ## The time -/

private theorem steps_tScanCall :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g)) fun θ => Real.sqrt θ.D / θ.g := by
  have hone : ∀ θ : CostParams, θ.Hyp → 1 ≤ Real.sqrt θ.D / θ.g := fun θ hθ =>
    (one_le_div hθ.g_pos).2 hθ.hgD
  have hpiece : Steps (fun θ => pieceSizeNat θ.D θ.g) fun θ => Real.sqrt θ.D / θ.g := by
    refine Dominated.of_le_const_mul (C := 2) (by norm_num) fun θ hθ => ?_
    have hlt : (pieceSizeNat θ.D θ.g : ℝ) * θ.g < (Nat.sqrt θ.D : ℝ) + θ.g := by
      exact_mod_cast Nat.ceilDiv_mul_lt (a := Nat.sqrt θ.D) hθ.hg
    rw [← mul_div_assoc, le_div_iff₀ hθ.g_pos]
    linarith [hlt, Real.nat_sqrt_le_real_sqrt (a := θ.D), hθ.hgD]
  exact (hpiece.const_mul.add (.const hone)).add (.const hone)

/-- A scan with the bookkeeping of the marks. -/
private theorem steps_tScanCall20 :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g) + 20) fun θ => Real.sqrt θ.D / θ.g :=
  steps_tScanCall.add (.const fun θ hθ => (one_le_div hθ.g_pos).2 hθ.hgD)

private theorem kappaOf_le_of_hyp {θ : CostParams} (hθ : θ.Hyp) : kappaOf θ.n θ.U ≤ θ.κ := by
  rcases Nat.eq_zero_or_pos θ.U with hU | hU
  · simp [kappaOf, hU, hθ.hκ]
  · exact kappaOf_le ((by norm_num : 2 ≤ 16).trans hθ.sixteen_le_n) hU hθ.hκ hθ.hUn

private theorem steps_falsePositiveBound :
    Steps (fun θ => falsePositiveBound θ.n θ.U θ.D + 1) fun θ =>
      θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n / Real.sqrt θ.D := by
  have hconst : 0 ≤ Hashing.falsePositiveConst :=
    zero_le_one.trans Hashing.one_le_falsePositiveConst
  refine Steps.add ?_ (.const fun θ hθ => ?_)
  · refine Dominated.of_le_const_mul hconst fun θ hθ => (Nat.floor_le ?_).trans ?_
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

/-- `n²` steps of `O(√D/g)` are within `n² D g`. -/
private theorem sqrt_div_mul_le_termBuild {θ : CostParams} (hθ : θ.Hyp) :
    Real.sqrt θ.D / θ.g * (θ.n : ℝ) ^ 2 ≤ termBuild θ.n θ.D θ.g := by
  have hg := hθ.one_le_g
  have hs := hθ.one_le_sqrt
  have hsq : Real.sqrt θ.D * Real.sqrt θ.D = θ.D := Real.mul_self_sqrt θ.D.cast_nonneg
  have h1 : Real.sqrt θ.D / θ.g ≤ Real.sqrt θ.D := div_le_self (by positivity) hg
  have h2 : Real.sqrt θ.D ≤ (θ.D : ℝ) * θ.g := by nlinarith
  rw [termBuild]
  have hn : 0 ≤ (θ.n : ℝ) ^ 2 := by positivity
  nlinarith

/-- **The scans of the all-edges host**: at most `F(p) + n²` scans of `O(√D/g)` steps. -/
private theorem steps_aeScans :
    Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) *
      (falsePositiveBound θ.n θ.U θ.D + θ.n * θ.n)) budget := by
  have h1 : Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) *
      (falsePositiveBound θ.n θ.U θ.D + 1)) budget := by
    refine (steps_tScanCall20.mul steps_falsePositiveBound).mono_right fun θ hθ =>
      le_trans (le_of_eq ?_) (termScans_le_budget θ)
    have hr : 0 < Real.sqrt θ.D := hθ.sqrt_pos
    have hg : (0 : ℝ) < θ.g := hθ.g_pos
    unfold termScans
    field_simp
  have hnn : StepsMon (fun θ => θ.n * θ.n) 2 0 0 := by growth [steps_n]
  have h2 : Steps (fun θ => (tScanCall (pieceSizeNat θ.D θ.g) + 20) * (θ.n * θ.n)) budget := by
    refine (steps_tScanCall20.mul (steps_of_softO hnn)).mono_right fun θ hθ => ?_
    have : costScale.mon ![2, 0, 0] θ = (θ.n : ℝ) ^ 2 := by
      simpa using mon_eq 2 0 0 θ
    rw [this]
    exact (sqrt_div_mul_le_termBuild hθ).trans (termBuild_le_budget hθ)
  refine (h1.add h2).mono_left fun θ hθ => ?_
  rw [← Nat.mul_add]
  gcongr
  have hn := hθ.one_le_n_nat
  have : 1 ≤ θ.n * θ.n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
  omega

private theorem steps_instances : Steps (fun θ => 4 * θ.n * θ.g) fun θ => (θ.n : ℝ) * θ.g :=
  (Steps.const_mul (Dominated.refl _ _)).mul (Dominated.refl _ _)

private theorem steps_tWrites :
    StepsMon (fun θ => tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWrites
  growth [steps_tWriteX, steps_tWriteY]

private theorem steps_instances_mul_tWrites :
    Steps (fun θ => 4 * θ.n * θ.g * tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) budget :=
  (steps_instances.mul (steps_of_softO steps_tWrites)).mono_right fun θ hθ =>
    le_trans (le_of_eq (by
      simp only [termBuild, mon_eq, pow_zero, mul_one, pow_one, Real.sq_sqrt θ.D.cast_nonneg]
      ring)) (termBuild_le_budget hθ)

/-- Reading the answers of one instance and setting the marks: a constant number of steps for each
query pair. -/
private theorem steps_tAEAnswers :
    Steps (fun θ => tAEAnswers (queryCapNat θ.n θ.D)) fun θ => (θ.n : ℝ) ^ 2 / Real.sqrt θ.D := by
  refine Steps.add (Steps.const_mul (Dominated.of_le fun θ hθ => cast_queryCapNat_le hθ))
    (.const fun θ hθ => ?_)
  rw [one_le_div hθ.sqrt_pos]
  exact hθ.sqrt_le_n.trans (le_self_pow₀ hθ.one_le_n two_ne_zero)

/-- The time of the all-edges host without the calls of the solver. -/
private noncomputable def aeRest (tD tG : ℕ → ℕ) (θ : CostParams) : ℕ :=
  fillTime (θ.n * θ.n) + 40 + hostSetup tD tG θ.n θ.D + aeHostMain (fun _ => 0) θ.n θ.U θ.D θ.g

private theorem supTime_zero (n D cap : ℕ) : supTime (fun _ => 0) n D cap = 0 := by
  simp [supTime]

private theorem not_smallCase_of_hyp {θ : CostParams} (hθ : θ.Hyp) : ¬ SmallCase θ.n θ.D θ.g := by
  have hg : θ.g ≤ Nat.sqrt θ.D := by
    rw [Nat.le_sqrt']
    exact_mod_cast (Real.le_sqrt θ.g.cast_nonneg θ.D.cast_nonneg).1 hθ.hgD
  have hD16 := hθ.hD16
  have hDn := hθ.hDn
  have hg1 := hθ.hg
  unfold SmallCase
  omega

private theorem aeHostTime_eq {θ : CostParams} (hθ : θ.Hyp) {Dfun Gfun : ℕ → ℕ} (tD tG : ℕ → ℕ)
    (Tn : List ℕ → ℕ) (hD : Dfun θ.n = θ.D) (hG : Gfun θ.D = θ.g) :
    aeHostTime Dfun Gfun tD tG Tn θ.n θ.U
      = 4 * θ.n * θ.g * supTime Tn θ.n θ.D (queryCapNat θ.n θ.D) + aeRest tD tG θ := by
  rw [aeHostTime, aeCoreTime, hD, hG, if_neg (not_smallCase_of_hyp hθ), aeRest, aeHostMain,
    aeHostMain, aeLoopBound, aeLoopBound, supTime_zero]
  ring

private noncomputable def restBound (θ : CostParams) : ℝ :=
  (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) + budget θ

private theorem Steps.toRest {t : CostParams → ℕ} (h : Steps t budget) : Steps t restBound :=
  h.mono_right fun θ _ => le_add_of_nonneg_left (by positivity)

private theorem steps_hostSetup {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (fun θ => hostSetup tD tG θ.n θ.D) budget :=
  hD.add hG
  |>.add (by growth [steps_sqrt] : StepsMon _ 0 1 0).withinBuild
  |>.add (Scale.SoftO.const _).withinBuild

private theorem steps_aeLoopBound :
    Steps (fun θ => aeLoopBound (fun _ => 0) θ.n θ.U θ.D θ.g) restBound :=
  steps_instances_mul_tWrites.toRest
  |>.mul_add ((Scale.SoftO.const 0).withinBuild.toRest.mono_left fun θ _ => by
    rw [supTime_zero, Nat.mul_zero])
  |>.mul_add ((steps_instances.mul steps_tAEAnswers).mono_right fun _ hθ =>
    le_add_of_nonneg_right (budget_nonneg hθ))
  |>.add steps_aeScans.toRest
  |>.add (Scale.SoftO.const _).withinBuild.toRest

private theorem steps_fill : Steps (fun θ => fillTime (θ.n * θ.n)) budget := by
  have h : StepsMon (fun θ => 13 * (θ.n * θ.n) + 6) 2 0 0 := by growth [steps_n]
  exact h.withinBuild

private theorem steps_aeRest {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (aeRest tD tG) restBound :=
  (steps_fill.toRest.add (Scale.SoftO.const _).withinBuild.toRest).add
    (steps_hostSetup hD hG).toRest |>.add <|
    steps_chooseTime.toRest
    |>.add steps_tQueryCapNat.withinBuild.toRest
    |>.add steps_tCeilDiv_piece.withinBuild.toRest
    |>.add steps_tCeilDiv_num.withinBuild.toRest
    |>.add steps_tBitLen.withinScans.toRest
    |>.add steps_tDblTable.withinScans.toRest
    |>.add ((Scale.SoftO.const _).mul steps_tResidues).withinScans.toRest
    |>.add steps_tClasses.withinBuild.toRest
    |>.add steps_tChunks.withinBuild.toRest
    |>.add steps_aeLoopBound
    |>.add (Scale.SoftO.const _).withinBuild.toRest

private theorem cast_supTime_le {Tn : List ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℝ}
    (hT : ∀ n D w w' : ℕ, 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w') {n D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (cap : ℕ) : ((supTime Tn n D cap : ℕ) : ℝ) ≤ T n D cap := by
  obtain ⟨w, hw, hsup⟩ : ∃ w ∈ Finset.range (cap + 1),
      (Finset.range (cap + 1)).sup (fun w => Tn [n, D, w]) = Tn [n, D, w] :=
    Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ _
  rw [supTime, hsup]
  exact hT n D w cap hn hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw))

/-- **The bound of Theorem 17 for the all-edges host.** -/
theorem obeysBound17_aeHostTime (D g : ℕ → ℕ) {Dfun Gfun tD tG : ℕ → ℕ}
    (hDf : ∀ n, Dfun n = D n) (hGf : ∀ n, 1 ≤ n → Gfun (D n) = g n)
    (hD : Steps (fun θ => tD θ.n) budget) (hG : Steps (fun θ => tG θ.D) budget) :
    ObeysBound17 strassen D g (aeHostTime Dfun Gfun tD tG) := by
  obtain ⟨C, hC, hsteps⟩ := steps_aeRest hD hG
  refine ⟨C, hC, fun Tn T hT n U κ h16 hDn hg1 hg hκ hU => ?_⟩
  have hθ : CostParams.Hyp ⟨n, D n, g n, U, κ⟩ := ⟨h16, hDn, hg1, hg, hκ, hU⟩
  have hn1 : 1 ≤ n := hθ.one_le_n_nat
  have hD1 : 1 ≤ D n := hθ.one_le_D_nat
  have hsolver := cast_supTime_le hT hn1 hD1 (queryCapNat n (D n))
  have hrest : (aeRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) :=
    hsteps _ hθ
  have hquery : 0 ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n))) := by positivity
  rw [aeHostTime_eq hθ tD tG Tn (hDf n) (hGf n hn1)]
  rw [queryCapNat_eq n hD1] at hsolver ⊢
  push_cast
  calc 4 * (n : ℝ) * g n * (supTime Tn n (D n) (queryCap n (D n)) : ℝ)
        + (aeRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ 4 * (n : ℝ) * g n * T n (D n) (queryCap n (D n))
        + C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) := by
        gcongr
    _ ≤ bound17 strassen D g C T n κ := by
        unfold bound17 budget
        linarith [hquery]

/-! ## The parameter routines `D = ⌊n^{1/18}⌋`, `g = ⌈D^{0.0315}⌉` -/

private def paramProcs (o : ℕ) : Program :=
  [powLtBody, rootCeilBody o, d26Body (o + 1), g26Body (o + 1)]

private def wD26 (n : ℕ) : ℕ := (n + 1) * (paramD₂₆Nat n + 1) + 19

private def wG26 (D : ℕ) : ℕ := D ^ 63 * paramG₂₆Nat D + 2001

private theorem paramProcs_get (Q R : Program) {i : ℕ} {body : Stmt}
    (h : (paramProcs Q.length)[i]? = some body) :
    (Q ++ paramProcs Q.length ++ R)[Q.length + i]? = some body := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact getElem?_append_of_eq_some h R

private theorem paramProc_d26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 2) paramD₂₆Nat tD26 wD26 := by
  intro lim d x μ _ _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 2) rfl, d26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hw (by omega)⟩

private theorem paramProc_g26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 3) paramG₂₆Nat tG26 wG26 := by
  intro lim d x μ hx _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 3) rfl, g26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hx hw (by omega)⟩

private theorem polyBounded_paramD₂₆Nat : PolyBounded fun n _ => paramD₂₆Nat n :=
  PolyBounded.fst.of_le fun n _ => paramD₂₆Nat_le n

private theorem polyBounded_paramG₂₆Nat {D : ℕ → ℕ} (hD : PolyBounded fun n _ => D n) :
    PolyBounded fun n _ => paramG₂₆Nat (D n) :=
  (by growth_poly [hD] : PolyBounded fun n _ => D n + 1).of_le fun n _ => by
    rcases Nat.eq_zero_or_pos (D n) with h0 | hpos
    · simp [h0, paramG₂₆Nat, rootCeil]
    · exact (paramG₂₆Nat_le hpos).trans (Nat.le_succ _)

private theorem polyBounded_wD26 : PolyBounded fun n _ => wD26 n := by
  unfold wD26
  growth_poly [polyBounded_paramD₂₆Nat]

private theorem polyBounded_wG26 : PolyBounded fun n _ => wG26 (paramD₂₆Nat n) := by
  unfold wG26
  growth_poly [polyBounded_paramD₂₆Nat, polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat]

private theorem steps_paramD₂₆Nat : StepsMon (fun θ => paramD₂₆Nat θ.n) 1 0 0 :=
  steps_n.of_le fun θ _ => paramD₂₆Nat_le θ.n

private theorem steps_tD26 : StepsMon (fun θ => tD26 θ.n) 1 0 0 := by
  unfold tD26
  growth [steps_paramD₂₆Nat]

private theorem steps_tG26 : StepsMon (fun θ => tG26 θ.D) 0 2 0 := by
  have hg : StepsMon (fun θ => paramG₂₆Nat θ.D) 0 2 0 :=
    steps_D.of_le fun _ hθ => paramG₂₆Nat_le hθ.one_le_D_nat
  unfold tG26
  growth [hg]

/-- **Theorem 17 for the all-edges host**, with `D := ⌊n^{1/18}⌋` and `g := ⌈D^{0.0315}⌉`. -/
theorem claim_ae_theorem_17₂₆ : Claim.Theorem_17 aeModel strassen paramD₂₆ paramG₂₆ := by
  refine aeClaim17_of_host strassen paramD₂₆ paramG₂₆
    (aeHostTime paramD₂₆Nat paramG₂₆Nat tD26 tG26)
    (aeHostNeed paramD₂₆Nat paramG₂₆Nat wD26 wG26) (fun Q pS Tn r hr hs => ?_)
    (obeysBound17_aeHostTime paramD₂₆ paramG₂₆ paramD₂₆Nat_eq (fun _ hn => paramG₂₆Nat_eq hn)
      steps_tD26.withinBuild steps_tG26.withinBuild)
  have h := ae_solves (P₀ := Q ++ paramProcs Q.length) (hs.append _) (paramProc_d26 Q)
    (paramProc_g26 Q) (fun _ hn => one_le_paramD₂₆Nat hn)
  rw [List.append_assoc] at h
  exact ⟨_, _, h, aeHostNeed_poly (hostNeed_poly polyBounded_paramD₂₆Nat
    (polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat) polyBounded_wD26 polyBounded_wG26 hr)⟩

end Light.Sec3

end
end

section

/-!
# The (min,+)-product from "all pairs", bit by bit

Theorem 21(b), after [VW18, Theorem 4.2].  The host below computes the
(min,+)-product over an arbitrary solver of the task "all pairs": for three matrices X, Y, V, which
pairs (i, j) have X[i,k] + Y[k,j] < V[i,j] for some k.

mp(n, U, a, b, c, fr).  All entries of the product lie between −2U and 2U.  The output array starts
as −2U everywhere.  Let R be least with 2^R > 4U; the powers 1, 2, …, 2^(R−1) are written to the R
cells from fr while R is found by doubling.  For t = R − 1, …, 0: V := lo + 2^t (the n² cells from
fr + R), the solver writes its flags to the next n² cells, and lo grows by 2^t where the flag is 0.
Before the round for t, lo ≤ C[i,j] < lo + 2^(t+1): lo is C[i,j] with the lowest t + 1 bits of
C[i,j] + 2U cleared (lows x (t + 1)).  The entries of V have absolute value at most 6U.

The result is isHost_mp : IsHost pairsTask mpTask mpTime mpNeed.  First the lists: the lower bounds
lows x t, which start as −2U (lows_top), end as the product (lows_zero), and change in a round as
bump changes them (lows_round, from bitLo_step).  Then the program: the powers of two (powers_spec),
a round (round_spec, with the invariant Inv), all rounds (rounds_spec), the host (mp_spec).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The program -/

/-- The number of rounds: the least R with 2^R > 4U. -/
def mpRounds (U : ℕ) : ℕ := Nat.log 2 (4 * U) + 1

namespace Mp

/-- The local variables of mp: the arguments n, U, a, b, c, fr (Free); n² (Area), 2U, 4U, −2U (Low)
and 6U; Count counts the powers up and then the rounds down; Power is the power of two; then the
addresses fr + R of V (Asked), fr + R + n² of the flags and fr + R + 2n², the free pointer of the
solver (SolverFree); and the results of the calls, which are not used. -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev U : ℕ := 1
@[inherit_doc N] abbrev A : ℕ := 2
@[inherit_doc N] abbrev B : ℕ := 3
@[inherit_doc N] abbrev C : ℕ := 4
@[inherit_doc N] abbrev Free : ℕ := 5
@[inherit_doc N] abbrev Area : ℕ := 6
@[inherit_doc N] abbrev TwoU : ℕ := 7
@[inherit_doc N] abbrev FourU : ℕ := 8
@[inherit_doc N] abbrev Low : ℕ := 9
@[inherit_doc N] abbrev SixU : ℕ := 10
@[inherit_doc N] abbrev Count : ℕ := 11
@[inherit_doc N] abbrev Power : ℕ := 12
@[inherit_doc N] abbrev Asked : ℕ := 13
@[inherit_doc N] abbrev Flags : ℕ := 14
@[inherit_doc N] abbrev SolverFree : ℕ := 15
@[inherit_doc N] abbrev Unused : ℕ := 16

end Mp

open Mp in
/-- The numbers n², 2U, 4U, −2U, 6U. -/
def mpConsts : Stmt :=
  .set Area (v N *' v N) ;;
  .set TwoU (v U +' v U) ;;
  .set FourU (v TwoU +' v TwoU) ;;
  .set Low (k 0 -' v TwoU) ;;
  .set SixU (v TwoU +' v FourU)

open Mp in
/-- The powers 1, 2, …, 2^(R−1) are written to the cells from fr, while R is found by doubling. -/
def mpPowers : Stmt :=
  .set Count (k 0) ;;
  .set Power (k 1) ;;
  .while (v Power ≤' v FourU) (
    .store (v Free +' v Count) (v Power) ;;
    .set Count (v Count +' k 1) ;;
    .set Power (v Power +' v Power))

open Mp in
/-- The round for t = Count − 1: V := lo + 2^t, the solver's flags, and lo grows by 2^t where the
flag is 0. -/
def mpRound (pPairs pAddc pBump : ℕ) : Stmt :=
  .set Count (v Count -' k 1) ;;
  .set Power (M (v Free +' v Count)) ;;
  .call pAddc [v Area, v Power, v C, v Asked] Unused ;;
  .call pPairs [v N, v SixU, v A, v B, v Asked, v Flags, v SolverFree] Unused ;;
  .call pBump [v Area, v Power, v Flags, v C] Unused

open Mp in
/-- mp(n, U, a, b, c, fr), over the procedures number pPairs (a solver of "all pairs"), pFill, pAddc
and pBump. -/
def mpBody (pPairs pFill pAddc pBump : ℕ) : Stmt :=
  mpConsts ;;
  mpPowers ;;
  .set Asked (v Free +' v Count) ;;
  .set Flags (v Asked +' v Area) ;;
  .set SolverFree (v Flags +' v Area) ;;
  .call pFill [v C, v Area, v Low] Unused ;;
  .while (k 0 <' v Count) (mpRound pPairs pAddc pBump)

/-- The number of steps of one round, given the time of the solver. -/
def Mp.roundTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ := T n (6 * U) + 49 * (n * n) + 42

/-- The time of the host, given the time of the solver: R calls at the bound 6U, and O(n²) steps for
each call. -/
def mpTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  mpRounds U * (T n (6 * U) + 49 * (n * n) + 70) + 13 * (n * n) + 60

/-- The need of the host, given the need of the solver: the numbers up to 8U + 1, room for the R
powers of two, for V and for the flags, and one more level of calls. -/
def mpNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := max (r n (6 * U)).word (8 * U + 1)
  cells := mpRounds U + 2 * (n * n) + (r n (6 * U)).cells
  depth := (r n (6 * U)).depth + 1

namespace Mp

/-! ## The number of rounds -/

/-- The powers of two below 2^R are at most 4U. -/
theorem pow_range {U i : ℕ} (hU : 1 ≤ U) (hi : i < mpRounds U) :
    0 < (2 : ℤ) ^ i ∧ (2 : ℤ) ^ i ≤ 4 * U := by
  have hle : 2 ^ i ≤ 4 * U := Nat.pow_le_of_le_log (by omega) (by simp only [mpRounds] at hi; omega)
  exact ⟨by positivity, by exact_mod_cast hle⟩

/-- 2^R is above 4U. -/
theorem lt_pow_rounds (U : ℕ) : 4 * (U : ℤ) < 2 ^ mpRounds U := by
  exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (4 * U)

/-! ## The lists of a round -/

variable {x : MatInst} {μ : ℕ → ℤ} {fr : ℕ}

/-- The lower bounds when t rounds remain: bitLo U t c for every entry c of the product, that is c
with the lowest t bits of c + 2U cleared.  So lo ≤ c < lo + 2^t. -/
def lows (x : MatInst) (t : ℕ) : List ℤ := (minPlusList x.n x.A x.B).map (bitLo x.U t)

/-- The matrix V of the round for t: the lower bounds plus 2^t. -/
def asked (x : MatInst) (t : ℕ) : List ℤ := (lows x (t + 1)).map (· + (2 : ℤ) ^ t)

/-- The flags that the solver returns in the round for t. -/
noncomputable def flags (x : MatInst) (t : ℕ) : List ℤ := pairFlags x.n x.A x.B (asked x t)

@[simp] theorem length_lows (x : MatInst) (t : ℕ) : (lows x t).length = x.n * x.n := by
  simp [lows, length_minPlusList]

@[simp] theorem length_asked (x : MatInst) (t : ℕ) : (asked x t).length = x.n * x.n := by
  simp [asked]

@[simp] theorem length_flags (x : MatInst) (t : ℕ) : (flags x t).length = x.n * x.n := by
  simp [flags, pairFlags]

/-- An entry of the lower bounds. -/
theorem getElem_lows (x : MatInst) (t q : ℕ) (hq : q < (lows x t).length) :
    (lows x t)[q] = bitLo x.U t (minPlusEntry x.n x.A x.B (q / x.n) (q % x.n)) := by
  simp [lows, minPlusList]

/-- The entries of the product lie between −2U and 2U. -/
theorem entry_range (hpre : x.Pre μ fr) (i j : ℕ) :
    -(2 * (x.U : ℤ)) ≤ minPlusEntry x.n x.A x.B i j ∧ minPlusEntry x.n x.A x.B i j ≤ 2 * x.U :=
  abs_le.1 (abs_minPlusEntry_le hpre.n_pos (by positivity) hpre.leA hpre.leB i j)

/-- The lower bounds lie between −2U and 2U. -/
theorem lows_range (hpre : x.Pre μ fr) (t q : ℕ) (hq : q < (lows x t).length) :
    -(2 * (x.U : ℤ)) ≤ (lows x t)[q] ∧ (lows x t)[q] ≤ 2 * x.U := by
  rw [getElem_lows]
  have hentry := entry_range hpre (q / x.n) (q % x.n)
  exact ⟨le_bitLo _ _ _, (bitLo_le hentry.1 _).trans hentry.2⟩

/-- At the beginning all lower bounds are −2U. -/
theorem lows_top (hpre : x.Pre μ fr) :
    lows x (mpRounds x.U) = List.replicate (x.n * x.n) (-(2 * (x.U : ℤ))) := by
  refine List.ext_getElem (by simp) fun q hq _ => ?_
  rw [getElem_lows, List.getElem_replicate]
  exact bitLo_top (by linarith [(entry_range hpre (q / x.n) (q % x.n)).2, lt_pow_rounds x.U])

/-- At the end the lower bounds are the product. -/
theorem lows_zero (hpre : x.Pre μ fr) : lows x 0 = minPlusList x.n x.A x.B := by
  refine List.ext_getElem (by simp [length_minPlusList]) fun q hq _ => ?_
  rw [getElem_lows, bitLo_zero (entry_range hpre _ _).1]
  simp [minPlusList]

/-- A flag of the round for t: is the entry of the product below the lower bound plus 2^t? -/
theorem getElem_flags (hpre : x.Pre μ fr) (t q : ℕ) (hq : q < (flags x t).length) :
    (flags x t)[q] = flag (minPlusEntry x.n x.A x.B (q / x.n) (q % x.n) <
      bitLo x.U (t + 1) (minPlusEntry x.n x.A x.B (q / x.n) (q % x.n)) + 2 ^ t) := by
  have hq' : q < x.n * x.n := by simpa using hq
  have hV : (asked x t).getD q 0 =
      bitLo x.U (t + 1) (minPlusEntry x.n x.A x.B (q / x.n) (q % x.n)) + 2 ^ t := by
    rw [List.getD_eq_getElem _ _ (by simpa using hq')]
    simp [asked, getElem_lows]
  simp only [flags, pairFlags, List.getElem_map, List.getElem_range, hV]
  exact flag_congr (exists_sum_lt_iff hpre.n_pos x.A x.B (q / x.n) (q % x.n) _)

/-- **One round**: each lower bound grows by 2^t where the flag is 0. -/
theorem lows_round (hpre : x.Pre μ fr) (t : ℕ) :
    List.zipWith (fun l f => l + (2 : ℤ) ^ t * (1 - f)) (lows x (t + 1)) (flags x t) =
      lows x t := by
  refine List.ext_getElem (by simp) fun q _ _ => ?_
  rw [List.getElem_zipWith, getElem_flags hpre, getElem_lows, getElem_lows,
    bitLo_step (entry_range hpre _ _).1 t]

/-- A flag is 0 or 1. -/
theorem flags_eq_zero_or_one (x : MatInst) (t : ℕ) : ∀ f ∈ flags x t, f = 0 ∨ f = 1 := by
  intro f hf
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 hf
  have := flag_mem (∃ k < x.n, x.A.getD (q / x.n * x.n + k) 0 + x.B.getD (k * x.n + q % x.n) 0 <
    (asked x t).getD q 0)
  omega

/-- The lower bounds have absolute value at most 2U. -/
theorem absLe_lows (hpre : x.Pre μ fr) (t : ℕ) : AbsLe (lows x t) (2 * x.U) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  exact abs_le.2 (lows_range hpre t q hq)

/-- The entries of V have absolute value at most 6U. -/
theorem abs_asked_le (hpre : x.Pre μ fr) {t : ℕ} (ht : t < mpRounds x.U) :
    ∀ y ∈ lows x (t + 1), |y + (2 : ℤ) ^ t| ≤ 6 * (x.U : ℤ) := by
  intro y hy
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hy
  have hpow := pow_range hpre.U_pos ht
  have hrange := lows_range hpre (t + 1) q hq
  exact abs_le.2 ⟨by omega, by omega⟩

/-! ## The surroundings -/

variable {P₀ R₀ : Program} {pPairs pFill pAddc pBump : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
  {lim : Limits} {d : ℕ}

/-- The surroundings of mp: a solver of "all pairs", and the three passes in the program. -/
structure Ctx (P₀ R₀ : Program) (pPairs pFill pAddc pBump : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) :
    Prop where
  sol : Solves pairsTask P₀ pPairs T r
  fill : (P₀ ++ R₀)[pFill]? = some fillBody
  addc : (P₀ ++ R₀)[pAddc]? = some addcBody
  bump : (P₀ ++ R₀)[pBump]? = some bumpBody

/-- What the limits have to allow for: the numbers of the solver and those up to 8U + 1; room for
the powers of two, V, the flags and the solver; one level of calls more than the solver needs. -/
structure Lim (lim : Limits) (d : ℕ) (r : ℕ → ℕ → Need) (x : MatInst) (fr : ℕ) : Prop where
  solver : ((r x.n (6 * x.U)).word : ℤ) ≤ lim.word
  word : 8 * (x.U : ℤ) + 1 ≤ lim.word
  cells : fr + (mpRounds x.U + 2 * (x.n * x.n) + (r x.n (6 * x.U)).cells) ≤ lim.space
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + ((r x.n (6 * x.U)).depth + 1) ≤ lim.depth

private theorem lim_of_ok (hok : (mpNeed r x.n x.U).Ok lim fr d) : Lim lim d r x fr where
  solver := le_trans (by exact_mod_cast le_max_left _ _) hok.word
  word := le_trans (by exact_mod_cast le_max_right (r x.n (6 * x.U)).word (8 * x.U + 1)) hok.word
  cells := hok.cells
  space := hok.space
  depth := hok.depth

/-- The first eleven local variables, which do not change after mpConsts. -/
abbrev consts (x : MatInst) (fr : ℕ) : List ℤ :=
  [x.n, x.U, x.a, x.b, x.c, fr, (x.n * x.n : ℕ), (2 * x.U : ℕ), (4 * x.U : ℕ), -(2 * (x.U : ℤ)),
    (6 * x.U : ℕ)]

/-- The local variables during the rounds. -/
abbrev locals (x : MatInst) (fr count : ℕ) (power unused : ℤ) : List ℤ :=
  consts x fr ++ [(count : ℤ), power, (fr + mpRounds x.U : ℕ),
    (fr + mpRounds x.U + x.n * x.n : ℕ), (fr + mpRounds x.U + x.n * x.n + x.n * x.n : ℕ), unused]

/-! ## Before the rounds -/

/-- mpConsts computes the five numbers. -/
theorem consts_spec {P : Program} (hpre : x.Pre μ fr) (hlim : Lim lim d r x fr) :
    Ends lim P d mpConsts ⟨frame [x.n, x.U, x.a, x.b, x.c, fr], μ⟩ 20 fun σ' =>
      σ' = ⟨frame (consts x fr), μ⟩ := by
  have hcells := hlim.cells
  light_facts hlim hpre
  unfold mpConsts
  refine Ends.setToThen (x.n * x.n : ℕ) ?_
  refine Ends.setToThen (2 * x.U : ℕ) ?_
  refine Ends.setToThen (4 * x.U : ℕ) ?_
  refine Ends.setToThen (-(2 * (x.U : ℤ))) ?_
  exact Ends.setTo (6 * x.U : ℕ) rfl

/-- mpPowers finds R and writes the powers of two to the R cells from fr. -/
theorem powers_spec {P : Program} (hpre : x.Pre μ fr) (hlim : Lim lim d r x fr) :
    Ends lim P d mpPowers ⟨frame (consts x fr), μ⟩ (19 * mpRounds x.U + 10) fun σ' =>
      σ' = ⟨frame (consts x fr ++ [(mpRounds x.U : ℤ), 2 ^ mpRounds x.U]),
        wrote μ fr (fun i => 2 ^ i) (mpRounds x.U)⟩ := by
  have hcells := hlim.cells
  light_facts hlim
  unfold mpPowers
  -- count := 0; power := 1
  light_set (0 : ℕ)
  light_set (2 ^ 0)
  -- while power ≤ 4U: mem[fr + count] := power; count := count + 1; power := power + power
  refine Ends.whileBlock (fun i σ => σ = ⟨frame (consts x fr ++ [(i : ℤ), 2 ^ i]),
    wrote μ fr (fun i => 2 ^ i) i⟩) (mpRounds x.U) (by rw [wrote_zero]; rfl) ?round ?done
  case round =>
    rintro i _ hi rfl
    have hpow := pow_range hpre.U_pos hi
    refine ⟨by light_side, by simp; omega, by light_side, ?_⟩
    rw [← wrote_succ]
    simp [update_frame_setLocal, pow_succ, mul_two]
  case done =>
    rintro _ rfl
    have hpow := lt_pow_rounds x.U
    exact ⟨by light_side, by simp; omega, rfl⟩

/-! ## A round -/

/-- The memory when t rounds remain: the lower bounds stand at c, the powers of two at fr, and below
the free pointer no cell outside c has changed. -/
structure Mem (x : MatInst) (μ : ℕ → ℤ) (fr t : ℕ) (μ' : ℕ → ℤ) : Prop where
  lo : Seg μ' x.c (lows x t)
  pows : ∀ i < mpRounds x.U, μ' (fr + i) = 2 ^ i
  kept : KeptBut μ μ' fr x.c (x.n * x.n)

/-- The state when t rounds remain. -/
def Inv (x : MatInst) (μ : ℕ → ℤ) (fr t : ℕ) (σ : State) : Prop :=
  ∃ (power unused : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (locals x fr t power unused), μ'⟩ ∧ Mem x μ fr t μ'

private theorem Inv.loc_count {t : ℕ} {σ : State} (hI : Inv x μ fr t σ) : σ.loc Count = t := by
  obtain ⟨_, _, _, rfl, -⟩ := hI
  rfl

/-- The instance that the solver gets in the round for t: the two matrices, V at fr + R, and the
place for the flags behind it. -/
def pairsInst (x : MatInst) (fr t : ℕ) : PairsInst :=
  ⟨x.n, 6 * x.U, x.a, x.b, fr + mpRounds x.U, fr + mpRounds x.U + x.n * x.n, x.A, x.B, asked x t⟩

/-- It is an instance, once V stands at its place and the two matrices are still at theirs. -/
theorem pairsInst_pre (hpre : x.Pre μ fr) {t : ℕ} (ht : t < mpRounds x.U) {μ' : ℕ → ℤ}
    (sA : Seg μ' x.a x.A) (sB : Seg μ' x.b x.B) (sV : Seg μ' (fr + mpRounds x.U) (asked x t)) :
    (pairsInst x fr t).Pre μ' (fr + mpRounds x.U + x.n * x.n + x.n * x.n) :=
  have hA := hpre.belowA
  have hB := hpre.belowB
  have hU := hpre.U_pos
  have hle : ∀ L : List ℤ, AbsLe L x.U → AbsLe L (6 * x.U : ℕ) := fun L hL y hy =>
    (hL y hy).trans (by push_cast; omega)
  { n_pos := hpre.n_pos
    U_pos := by change 1 ≤ 6 * x.U; omega
    lenX := hpre.lenA
    lenY := hpre.lenB
    lenV := length_asked x t
    segX := sA
    segY := sB
    segV := sV
    leX := hle _ hpre.leA
    leY := hle _ hpre.leB
    leV := fun y hy => by
      obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact (abs_asked_le hpre ht y' hy').trans (le_of_eq (by simp [pairsInst]))
    belowX := by simp only [pairsInst]; omega
    belowY := by simp only [pairsInst]; omega
    belowV := by simp only [pairsInst]; omega
    belowOut := by simp only [pairsInst]; omega
    apartX := by simp only [pairsInst]; omega
    apartY := by simp only [pairsInst]; omega
    apartV := by simp only [pairsInst]; omega }

/-- **One round** goes from the state with t + 1 remaining rounds to the state with t. -/
theorem round_spec (C : Ctx P₀ R₀ pPairs pFill pAddc pBump T r) (hpre : x.Pre μ fr)
    (hlim : Lim lim d r x fr) {t : ℕ} (ht : t < mpRounds x.U) {σ : State}
    (hI : Inv x μ fr (t + 1) σ) :
    Ends lim (P₀ ++ R₀) d (mpRound pPairs pAddc pBump) σ (roundTime T x.n x.U) (Inv x μ fr t) := by
  obtain ⟨power, unused, μ₀, rfl, hM⟩ := hI
  have hw := hlim.space
  have hlenLo := length_lows x (t + 1)
  light_facts hlim hpre hM
  unfold mpRound roundTime
  -- count := count - 1; power := mem[fr + count]
  light_set t
  light_set (2 ^ t) using hM.pows t ht
  -- addc(n², power, c, asked): V := lo + 2^t
  light_call (addc_meets C.addc (2 ^ t) (fr + mpRounds x.U) hM.lo (length_lows x _)
    (by omega) (by omega) fun y hy => (abs_asked_le hpre ht y hy).trans (by omega))
    with _ μ₁ ⟨sV, sameAddc⟩
  -- The solver writes its flags.
  refine Ends.callToThen (T' := T x.n (6 * x.U)) (C.sol.meets R₀ (pairsInst x fr t)
    (fr + mpRounds x.U + x.n * x.n + x.n * x.n) (pairsInst_pre hpre ht
      hpre.segA.keep hpre.segB.keep sV)
    ⟨hlim.solver, by simp only [pairsTask, pairsInst]; omega, hw,
      by simp only [pairsTask, pairsInst]; omega⟩) ?_ (by simp [pairsTask, pairsInst])
  rintro _ μ₂ ⟨sF, keptSolver⟩
  -- What the task promises, in terms of x: the flags, and no other change below the solver's free
  -- pointer.
  replace sF : Seg μ₂ (fr + mpRounds x.U + x.n * x.n) (flags x t) := sF
  replace keptSolver : KeptBut μ₁ μ₂ (fr + mpRounds x.U + x.n * x.n + x.n * x.n)
    (fr + mpRounds x.U + x.n * x.n) (x.n * x.n) := keptSolver
  -- bump(n², power, flags, c): lo grows by 2^t where the flag is 0
  have hpow := pow_range hpre.U_pos ht
  light_call (bump_meets C.bump (2 ^ t) sF hM.lo.keep ⟨length_flags x t, length_lows x _⟩
    (by omega) (by omega) (flags_eq_zero_or_one x t) (absLe_lows hpre _)
    ⟨by rw [abs_of_pos hpow.1]; omega, by omega⟩)
    with _ μ₃ ⟨hnew, sameBump⟩
  exact ⟨_, _, μ₃, rfl,
    { lo := lows_round hpre t ▸ hnew
      pows := fun i hi => (by light_keep : μ₃ (fr + i) = μ₀ (fr + i)).trans (hM.pows i hi)
      kept := by light_keep }⟩

/-- **The rounds** go from the state with R remaining rounds to the state with none. -/
theorem rounds_spec (C : Ctx P₀ R₀ pPairs pFill pAddc pBump T r) (hpre : x.Pre μ fr)
    (hlim : Lim lim d r x fr) {σ : State} (hI : Inv x μ fr (mpRounds x.U) σ) :
    Ends lim (P₀ ++ R₀) d (.while (k 0 <' v Count) (mpRound pPairs pAddc pBump)) σ
      (mpRounds x.U * (roundTime T x.n x.U + 4) + 4) (Inv x μ fr 0) := by
  have hzero : ((0 : ℕ) : ℤ) ≤ lim.word := by have := hlim.word; omega
  refine Ends.whileConst (fun j σ => Inv x μ fr (mpRounds x.U - j) σ) (mpRounds x.U)
    (roundTime T x.n x.U) (by simpa using hI) ?round ?done
    (by simp only [Cond.cost, Expr.cost]; exact le_of_eq (by ring))
  case round =>
    intro j σ₂ hj hI₂
    obtain ⟨t, ht⟩ : ∃ t, mpRounds x.U - j = t + 1 := ⟨mpRounds x.U - j - 1, by omega⟩
    rw [show mpRounds x.U - (j + 1) = t by omega]
    rw [ht] at hI₂
    exact ⟨⟨hzero, trivial⟩, by light_norm [hI₂.loc_count]; omega,
      round_spec C hpre hlim (by omega) hI₂⟩
  case done =>
    intro σ₂ hI₂
    rw [Nat.sub_self] at hI₂
    exact ⟨⟨hzero, trivial⟩, by light_norm [hI₂.loc_count]; omega, hI₂⟩

end Mp

/-! ## The host -/

open Mp in
/-- **The host is correct**, in every program that begins with the solver's program and has the
three passes. -/
theorem mp_spec {P₀ R₀ : Program} {pPairs pFill pAddc pBump : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (C : Ctx P₀ R₀ pPairs pFill pAddc pBump T r) {lim : Limits} {d : ℕ}
    {x : MatInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) (hok : (mpNeed r x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R₀) d (mpBody pPairs pFill pAddc pBump)
      ⟨frame (mpTask.args x ++ [(fr : ℤ)]), μ⟩ (mpTime T x.n x.U)
      fun σ' => mpTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hlim := lim_of_ok hok
  have hw := hlim.space
  have hcells := hlim.cells
  light_facts hlim hpre
  have harea : 1 ≤ x.n * x.n := Nat.mul_pos hpre.n_pos hpre.n_pos
  -- For the comparisons of times below: of the steps counted for each round, 24 pay for its power
  -- of two.
  have hsplit : mpRounds x.U * (T x.n (6 * x.U) + 49 * (x.n * x.n) + 70) =
      mpRounds x.U * (roundTime T x.n x.U + 4) + 24 * mpRounds x.U := by unfold roundTime; ring
  unfold mpBody mpTime
  -- The numbers n², 2U, 4U, −2U, 6U, and the powers of two.
  light_piece (consts_spec hpre hlim) with _ rfl
  light_piece (powers_spec hpre hlim) with _ rfl
  -- asked := fr + R; flags := asked + n²; solverFree := flags + n²
  light_set (fr + mpRounds x.U : ℕ)
  light_set (fr + mpRounds x.U + x.n * x.n : ℕ)
  light_set (fr + mpRounds x.U + x.n * x.n + x.n * x.n : ℕ)
  -- fill(c, n², −2U): the first lower bounds
  light_call (fill_meets C.fill (dst := x.c) (n := x.n * x.n) (x := -(2 * (x.U : ℤ))) hw
    (by omega)) with _ μ₁ ⟨sLo, sameFill⟩
  -- The rounds.
  refine (rounds_spec C hpre hlim ⟨_, _, μ₁, rfl,
    { lo := lows_top hpre ▸ sLo
      pows := fun i hi => (sameFill _ (by omega)).trans (wrote_done hi)
      kept := by light_keep }⟩).mono ?_ ?_
  · light_time
  · rintro _ ⟨_, _, μ', rfl, hM⟩
    exact ⟨lows_zero hpre ▸ hM.lo, hM.kept⟩

/-- The need of the host is polynomially bounded if the need of the solver is. -/
theorem polyNeed_mpNeed {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (mpNeed r) := by
  unfold mpNeed mpRounds
  poly_need [hr.word, hr.cells, hr.depth]

/-- **The (min,+)-product from "all pairs"**, as a host. -/
theorem isHost_mp : IsHost pairsTask mpTask mpTime mpNeed := by
  refine ⟨fun P p T r hs => ?_, fun r hr => polyNeed_mpNeed hr⟩
  refine ⟨[fillBody, addcBody, bumpBody, mpBody p P.length (P.length + 1) (P.length + 2)],
    P.length + 3, mpBody p P.length (P.length + 1) (P.length + 2), by simp,
    fun R lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact mp_spec ⟨hs, by simp, by simp, by simp⟩ hpre hok

end Light.Sec3

end
end

section

/-!
# Finding a negative triangle with an algorithm that decides whether there is one

[VW18, Lemma 4.1], a step of [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).
The host asks the solver of Negative Triangle about the whole instance.  If the answer is yes, it
keeps three offsets and a side length h such that the h × h × h sub-instance at these offsets has a
negative triangle.  While h > 1 it puts h' = ⌈h/2⌉, asks about the eight sub-instances of side h'
made of the lower half [o, o + h') or the upper half [o + h - h', o + h) of each of the three
ranges, and goes on with one for which the answer is yes.  All eight questions are asked, and the
last yes counts.

The result is isHost_find : IsHost ntTask findTask findTime findNeed.  The proof goes from the
inside to the outside: one question (probe_meets: three calls of subCopy, one of the solver); the
questions of a round (try_spec and tries_spec, with the invariant TryInv); a round (round_spec; that
one of the eight answers is yes is NegAt.split); the rounds (loop_spec, with the invariant LoopInv);
the search and the host (search_spec, find_spec).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-! ## The procedures -/

namespace Probe

/-- The local variables of probe: the arguments n, U, ab, bc, ac, the offsets a0, b0, c0, the side
h and fr (Free); then h² (Area), and the results of subCopy, which are not used. -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev U : ℕ := 1
@[inherit_doc N] abbrev AB : ℕ := 2
@[inherit_doc N] abbrev BC : ℕ := 3
@[inherit_doc N] abbrev AC : ℕ := 4
@[inherit_doc N] abbrev OffA : ℕ := 5
@[inherit_doc N] abbrev OffB : ℕ := 6
@[inherit_doc N] abbrev OffC : ℕ := 7
@[inherit_doc N] abbrev Side : ℕ := 8
@[inherit_doc N] abbrev Free : ℕ := 9
@[inherit_doc N] abbrev Area : ℕ := 10
@[inherit_doc N] abbrev Unused : ℕ := 11

end Probe

open Probe in
/-- probe(n, U, ab, bc, ac, a0, b0, c0, h, fr): copies the three h × h blocks of the sub-instance at
the offsets a0, b0, c0 to fr, fr + h², fr + 2h², and asks the solver of Negative Triangle about
them, with the free pointer fr + 3h².  The answer goes to local 0 and so is the result. -/
def probeBody (pNT pSub : ℕ) : Stmt :=
  .set Area (v Side *' v Side) ;;
  .call pSub [v N, v Side, v AB, v OffA, v OffB, v Free] Unused ;;
  .call pSub [v N, v Side, v BC, v OffB, v OffC, v Free +' v Area] Unused ;;
  .call pSub [v N, v Side, v AC, v OffA, v OffC, v Free +' v Area +' v Area] Unused ;;
  .call pNT [v Side, v U, v Free, v Free +' v Area, v Free +' v Area +' v Area,
    v Free +' v Area +' v Area +' v Area] 0

namespace Find

/-- The local variables of find: the arguments n, U, ab, bc, ac, res (Answer), fr (Free); the
offsets a0, b0, c0 and the side length h of the current sub-instance; the next side length h' (Half)
and δ = h - h' (Shift); the offsets na, nb, nc of the last sub-instance with the answer yes; the
last answer of probe or of the solver (Reply). -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev U : ℕ := 1
@[inherit_doc N] abbrev AB : ℕ := 2
@[inherit_doc N] abbrev BC : ℕ := 3
@[inherit_doc N] abbrev AC : ℕ := 4
@[inherit_doc N] abbrev Answer : ℕ := 5
@[inherit_doc N] abbrev Free : ℕ := 6
@[inherit_doc N] abbrev OffA : ℕ := 7
@[inherit_doc N] abbrev OffB : ℕ := 8
@[inherit_doc N] abbrev OffC : ℕ := 9
@[inherit_doc N] abbrev Side : ℕ := 10
@[inherit_doc N] abbrev Half : ℕ := 11
@[inherit_doc N] abbrev Shift : ℕ := 12
@[inherit_doc N] abbrev NewA : ℕ := 13
@[inherit_doc N] abbrev NewB : ℕ := 14
@[inherit_doc N] abbrev NewC : ℕ := 15
@[inherit_doc N] abbrev Reply : ℕ := 16

end Find

open Find in
/-- One question of a round of find: about the sub-instance of side h' whose offsets are those of
the round, moved by δ where the triple t has a 1.  If the answer is yes, the offsets are noted in
na, nb, nc. -/
def tryStmt (pProbe : ℕ) (t : ℕ × ℕ × ℕ) : Stmt :=
  .call pProbe [v N, v U, v AB, v BC, v AC, v OffA +' k t.1 *' v Shift,
    v OffB +' k t.2.1 *' v Shift, v OffC +' k t.2.2 *' v Shift, v Half, v Free] Reply ;;
  .ite (v Reply =' k 1)
    (.set NewA (v OffA +' k t.1 *' v Shift) ;; .set NewB (v OffB +' k t.2.1 *' v Shift) ;;
      .set NewC (v OffC +' k t.2.2 *' v Shift))
    .skip

/-- The questions for a list of triples, one after the other. -/
def triesStmt (pProbe : ℕ) : List (ℕ × ℕ × ℕ) → Stmt
  | [] => .skip
  | t :: ts => tryStmt pProbe t ;; triesStmt pProbe ts

open Find in
/-- h' := ⌈h/2⌉, by counting up. -/
def halfStmt : Stmt :=
  .set Half (k 0) ;;
  .while (v Half +' v Half <' v Side) (.set Half (v Half +' k 1))

open Find in
/-- One round of find: h' = ⌈h/2⌉, δ = h - h', the eight questions, the new offsets and the new
side length. -/
def roundStmt (pProbe : ℕ) : Stmt :=
  halfStmt ;;
  .set Shift (v Side -' v Half) ;;
  .set NewA (v OffA) ;; .set NewB (v OffB) ;; .set NewC (v OffC) ;;
  triesStmt pProbe octants ;;
  .set OffA (v NewA) ;; .set OffB (v NewB) ;; .set OffC (v NewC) ;; .set Side (v Half)

open Find in
/-- The search of find, once it is known that there is a negative triangle: rounds until the side
length is 1; then the offsets are the triangle, and the result is 1. -/
def searchStmt (pProbe : ℕ) : Stmt :=
  .set OffA (k 0) ;; .set OffB (k 0) ;; .set OffC (k 0) ;; .set Side (v N) ;;
  .while (k 1 <' v Side) (roundStmt pProbe) ;;
  .store (v Answer) (v OffA) ;;
  .store (v Answer +' k 1) (v OffB) ;;
  .store (v Answer +' k 2) (v OffC) ;;
  .set 0 (k 1)

open Find in
/-- find(n, U, ab, bc, ac, res, fr): asks about the whole instance; the result is 0 if the answer is
no, and else the search begins. -/
def findBody (pNT pProbe : ℕ) : Stmt :=
  .call pNT [v N, v U, v AB, v BC, v AC, v Free] Reply ;;
  .ite (v Reply =' k 0) (.set 0 (k 0)) (searchStmt pProbe)

/-! ## Time and need -/

/-- The number of steps of probe, if the solver takes T. -/
def probeTime (T : ℕ → ℕ → ℕ) (h U : ℕ) : ℕ := 3 * subCopyTime h + T h U + 54

/-- The number of steps of one question of a round, with the test of the answer. -/
def tryTime (T : ℕ → ℕ → ℕ) (h U : ℕ) : ℕ := probeTime T h U + 46

/-- A bound on the number of steps of the round that goes to the side length h: eight questions,
each with the copying of three blocks. -/
def roundBound (T : ℕ → ℕ → ℕ) (h U : ℕ) : ℕ := 8 * (T h U + 150 * h ^ 2 + 130)

/-- **The number of steps of find**, if the solver of Negative Triangle takes T: one question at
size n, and one round for each side length of the chain ⌈n/2⌉, ⌈⌈n/2⌉/2⌉, …, 1. -/
def findTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  40 + T n U + ((halvingChain n).map fun h => roundBound T h U).sum

/-- **What find needs**, if the solver needs r: room for three blocks, three more levels of calls,
and what the solver needs at any size up to n. -/
def findNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := n + 2 + (Finset.range (n + 1)).sup fun h => (r h U).word
  cells := (Finset.range (n + 1)).sup fun h => 3 * (h * h) + (r h U).cells
  depth := 3 + (Finset.range (n + 1)).sup fun h => (r h U).depth

/-- The procedures that the host appends to the program of a solver whose program has o procedures
and whose procedure number is p: copy, subCopy, probe, find, with the numbers o, o + 1, o + 2,
o + 3. -/
def findProcs (o p : ℕ) : Program :=
  [copyBody, subCopyBody o, probeBody p (o + 1), findBody p (o + 2)]

namespace Find

variable {P₀ R : Program} {p pProbe pSub pCopy : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}

/-! ## The surroundings -/

/-- The surroundings of find: a solver of Negative Triangle, and the procedures probe, subCopy, copy
in the program. -/
structure Ctx (P₀ R : Program) (p pProbe pSub pCopy : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) :
    Prop where
  sol : Solves ntTask P₀ p T r
  probe : (P₀ ++ R)[pProbe]? = some (probeBody p pSub)
  sub : (P₀ ++ R)[pSub]? = some (subCopyBody pCopy)
  copy : (P₀ ++ R)[pCopy]? = some copyBody

/-- What find needs covers what the solver needs at a size h ≤ n, behind three blocks and up to
three levels further down. -/
theorem ok_sub {n U fr h : ℕ} (hok : (findNeed r n U).Ok lim fr d) (hh : h ≤ n) {fr' d' : ℕ}
    (hfr : fr' ≤ fr + 3 * (h * h)) (hd : d' ≤ d + 3) : (r h U).Ok lim fr' d' := by
  have hm : h ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
  have hword := Finset.le_sup (f := fun h => (r h U).word) hm
  have hcells := Finset.le_sup (f := fun h => 3 * (h * h) + (r h U).cells) hm
  have hdepth := Finset.le_sup (f := fun h => (r h U).depth) hm
  refine hok.mono ?_ ?_ ?_ <;> simp only [findNeed] <;> omega

/-- What find needs covers the numbers up to n + 2 and three levels of calls. -/
private theorem word_depth_of_ok {n U fr : ℕ} (hok : (findNeed r n U).Ok lim fr d) :
    (n : ℤ) + 2 ≤ lim.word ∧ d + 3 ≤ lim.depth := by
  have hword := hok.word
  have hdepth := hok.depth
  simp only [findNeed] at hword hdepth
  omega

/-! ## One question -/

/-- The sub-instance of side h at the offsets a0, b0, c0, with its three blocks at fr, fr + h² and
fr + 2h². -/
def subInst (x : TriInst) (fr a0 b0 c0 h : ℕ) : TriInst :=
  ⟨h, x.U, fr, fr + h * h, fr + 2 * (h * h), subMat x.n h a0 b0 x.AB, subMat x.n h b0 c0 x.BC,
    subMat x.n h a0 c0 x.AC⟩

/-- The sub-instance is an instance, once its three blocks stand at their places. -/
theorem subInst_pre {x : TriInst} {μ μ' : ℕ → ℤ} {fr a0 b0 c0 h : ℕ} (hpre : x.Pre μ fr)
    (hh : 1 ≤ h) (sAB : Seg μ' fr (subMat x.n h a0 b0 x.AB))
    (sBC : Seg μ' (fr + h * h) (subMat x.n h b0 c0 x.BC))
    (sAC : Seg μ' (fr + h * h + h * h) (subMat x.n h a0 c0 x.AC)) :
    (subInst x fr a0 b0 c0 h).Pre μ' (fr + 3 * (h * h)) :=
  have hU : (0 : ℤ) ≤ (x.U : ℤ) := by positivity
  triPre_of_arrays hh hpre.U_pos
    { len := length_subMat .., seg := sAB, bound := abs_le_of_mem_subMat hU hpre.leAB }
    { len := length_subMat .., seg := sBC, bound := abs_le_of_mem_subMat hU hpre.leBC }
    { len := length_subMat .., bound := abs_le_of_mem_subMat hU hpre.leAC
      seg := (show fr + 2 * (h * h) = fr + h * h + h * h by omega) ▸ sAC }

/-- **probe** returns 1 if the sub-instance of side h at the offsets a0, b0, c0 has a negative
triangle, and 0 if not, and changes no cell below the free pointer. -/
theorem probe_meets (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ}
    (a0 b0 c0 h : ℕ) (hpre : x.Pre μ fr) (hh : 1 ≤ h)
    (hin : a0 + h ≤ x.n ∧ b0 + h ≤ x.n ∧ c0 + h ≤ x.n)
    (hok : (r h x.U).Ok lim (fr + 3 * (h * h)) (d + 1)) (hd : d + 1 < lim.depth) :
    Meets lim (P₀ ++ R) pProbe d [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, a0, b0, c0, h, fr] μ
      (probeTime T h x.U) fun res μ' =>
        res = flag (NegAt x.n x.AB x.BC x.AC a0 b0 c0 h) ∧ Kept μ μ' fr := by
  have hw := hok.space
  have hcells := hok.cells
  light_facts hpre
  refine .of_body C.probe ?_
  unfold probeBody probeTime
  -- area := h * h
  light_set (h * h : ℕ)
  -- subCopy(n, h, ab, a0, b0, fr)
  light_call (subCopy_meets C.sub C.copy h a0 b0 fr hpre.segAB hpre.lenAB (by omega)
    (by omega)) with _ μ₁ ⟨sAB, same₁⟩
  -- subCopy(n, h, bc, b0, c0, fr + area)
  light_call (subCopy_meets C.sub C.copy h b0 c0 (fr + h * h) hpre.segBC.keep hpre.lenBC
    (by omega) (by omega)) with _ μ₂ ⟨sBC, same₂⟩
  -- subCopy(n, h, ac, a0, c0, fr + area + area)
  light_call (subCopy_meets C.sub C.copy h a0 c0 (fr + h * h + h * h) hpre.segAC.keep
    hpre.lenAC (by omega) (by omega)) with _ μ₃ ⟨sAC, same₃⟩
  -- The solver is asked about the three blocks.
  refine Ends.callTo (T' := T h x.U) (C.sol.meets R (subInst x fr a0 b0 c0 h) (fr + 3 * (h * h))
    (subInst_pre hpre hh sAB.keep sBC.keep sAC) hok) ?_ (by light_side [ntTask, subInst])
  rintro _ μ₄ ⟨rfl, same₄⟩
  exact ⟨flag_congr (hasNegativeTriangle_subMat_iff ..), by light_keep⟩

/-! ## The questions of a round -/

/-- The state during the questions of a round: na, nb, nc are offsets of a sub-instance of side h',
and if Done holds (one of the questions asked so far had the answer yes), that sub-instance has a
negative triangle.  No cell below the free pointer has changed. -/
def TryInv (x : FindInst) (μ : ℕ → ℤ) (fr a0 b0 c0 h h' : ℕ) (Done : Prop) (σ : State) : Prop :=
  ∃ (na nb nc : ℕ) (reply : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.res, fr, a0, b0, c0, h, h', (h - h' : ℕ), na, nb, nc,
      reply], μ'⟩ ∧
    Kept μ μ' fr ∧ (na + h' ≤ x.n ∧ nb + h' ≤ x.n ∧ nc + h' ≤ x.n) ∧
    (Done → NegAt x.n x.AB x.BC x.AC na nb nc h')

private theorem TryInv.imp {x : FindInst} {μ : ℕ → ℤ} {fr a0 b0 c0 h h' : ℕ} {Done Done' : Prop}
    {σ : State} (H : TryInv x μ fr a0 b0 c0 h h' Done σ) (hD : Done' → Done) :
    TryInv x μ fr a0 b0 c0 h h' Done' σ := by
  obtain ⟨na, nb, nc, reply, μ', hσ, hk, hin, hneg⟩ := H
  exact ⟨na, nb, nc, reply, μ', hσ, hk, hin, fun hd => hneg (hD hd)⟩

/-- The sub-instance that the triple t stands for has a negative triangle. -/
def NegOct (x : FindInst) (a0 b0 c0 h h' : ℕ) (t : ℕ × ℕ × ℕ) : Prop :=
  NegAt x.n x.AB x.BC x.AC (a0 + t.1 * (h - h')) (b0 + t.2.1 * (h - h')) (c0 + t.2.2 * (h - h')) h'

/-- **One question** keeps the invariant, and notes the offsets of its sub-instance if the answer is
yes. -/
theorem try_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ : ℕ → ℤ}
    {fr a0 b0 c0 h h' : ℕ} (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d)
    (hh : 1 ≤ h' ∧ h' ≤ h) (hin : a0 + h ≤ x.n ∧ b0 + h ≤ x.n ∧ c0 + h ≤ x.n) {t : ℕ × ℕ × ℕ}
    (ht : t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1) {Done : Prop} {σ : State}
    (hI : TryInv x μ fr a0 b0 c0 h h' Done σ) :
    Ends lim (P₀ ++ R) d (tryStmt pProbe t) σ (tryTime T h' x.U)
      (TryInv x μ fr a0 b0 c0 h h' (Done ∨ NegOct x a0 b0 c0 h h' t)) := by
  obtain ⟨na, nb, nc, reply, μ', rfl, hk, hcand, hneg⟩ := hI
  obtain ⟨t₁, t₂, t₃⟩ := t
  obtain ⟨hword, hdepth⟩ := word_depth_of_ok hok
  -- Each offset moves by 0 or by δ = h - h'.
  obtain ⟨ht₁, ht₂, ht₃⟩ : t₁ ≤ 1 ∧ t₂ ≤ 1 ∧ t₃ ≤ 1 := ht
  have hδ₁ : t₁ * (h - h') ≤ h - h' := by simpa using Nat.mul_le_mul_right (h - h') ht₁
  have hδ₂ : t₂ * (h - h') ≤ h - h' := by simpa using Nat.mul_le_mul_right (h - h') ht₂
  have hδ₃ : t₃ * (h - h') ≤ h - h' := by simpa using Nat.mul_le_mul_right (h - h') ht₃
  unfold tryStmt tryTime
  -- reply := probe(n, U, ab, bc, ac, a0 + t₁ δ, b0 + t₂ δ, c0 + t₃ δ, h', fr)
  light_call (probe_meets C (a0 + t₁ * (h - h')) (b0 + t₂ * (h - h'))
    (c0 + t₃ * (h - h')) h' hpre.toPre.keep hh.1 (by omega)
    (ok_sub hok (by omega) le_rfl (by omega)) (by omega)) with _ μ'' ⟨rfl, hk'⟩
  -- if reply = 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · -- na := a0 + t₁ δ; nb := b0 + t₂ δ; nc := c0 + t₃ δ
    refine Ends.setToThen (a0 + t₁ * (h - h') : ℕ) ?_
    refine Ends.setToThen (b0 + t₂ * (h - h') : ℕ) ?_
    refine Ends.setTo (c0 + t₃ * (h - h') : ℕ) ?_
    exact ⟨_, _, _, _, μ'', rfl, hk.trans hk', by omega,
      fun _ => flag_eq_one_iff.1 (by simpa using hyes)⟩
  · refine Ends.skip ⟨na, nb, nc, _, μ'', rfl, hk.trans hk', hcand, ?_⟩
    rintro (hD | hD)
    · exact hneg hD
    · exact absurd (by simpa [NegOct] using flag_of hD) hno

/-- The questions for a list of triples keep the invariant: afterwards na, nb, nc are the offsets of
a sub-instance with a negative triangle, if one of the triples stands for such a sub-instance. -/
theorem tries_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ : ℕ → ℤ}
    {fr a0 b0 c0 h h' : ℕ} (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d)
    (hh : 1 ≤ h' ∧ h' ≤ h) (hin : a0 + h ≤ x.n ∧ b0 + h ≤ x.n ∧ c0 + h ≤ x.n)
    (ts : List (ℕ × ℕ × ℕ)) (hts : ∀ t ∈ ts, t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1) {Done : Prop}
    {σ : State} (hI : TryInv x μ fr a0 b0 c0 h h' Done σ) :
    Ends lim (P₀ ++ R) d (triesStmt pProbe ts) σ (ts.length * tryTime T h' x.U)
      (TryInv x μ fr a0 b0 c0 h h' (Done ∨ ∃ t ∈ ts, NegOct x a0 b0 c0 h h' t)) := by
  induction ts generalizing Done σ with
  | nil => exact Ends.skip (hI.imp (by simp))
  | cons t ts ih =>
    refine Ends.seq (tryTime T h' x.U) (ts.length * tryTime T h' x.U) ?_
      (by simp only [List.length_cons]; ring_nf; omega)
    refine (try_spec C hpre hok hh hin (hts t (by simp)) hI).mono le_rfl fun σ' hσ' => ?_
    refine (ih (fun t' ht' => hts t' (by simp [ht'])) hσ').mono le_rfl fun σ'' hσ'' => hσ''.imp ?_
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-! ## A round, and the search -/

/-- The state between two rounds: the sub-instance of side h at the offsets a0, b0, c0 has a
negative triangle, and no cell below the free pointer has changed.  The six locals that a round uses
hold anything. -/
def LoopInv (x : FindInst) (μ : ℕ → ℤ) (fr h : ℕ) (σ : State) : Prop :=
  ∃ (a0 b0 c0 : ℕ) (z₁ z₂ z₃ z₄ z₅ z₆ : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.res, fr, a0, b0, c0, h, z₁, z₂, z₃, z₄, z₅, z₆],
      μ'⟩ ∧
    Kept μ μ' fr ∧ (a0 + h ≤ x.n ∧ b0 + h ≤ x.n ∧ c0 + h ≤ x.n) ∧
    NegAt x.n x.AB x.BC x.AC a0 b0 c0 h

private theorem LoopInv.loc_side {x : FindInst} {μ : ℕ → ℤ} {fr h : ℕ} {σ : State}
    (hI : LoopInv x μ fr h σ) : σ.loc Side = h := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl, -⟩ := hI
  rfl

/-- halfStmt puts ⌈h/2⌉ into h' and changes nothing else. -/
theorem half_spec {P : Program} {loc μ : ℕ → ℤ} {h : ℕ} (hside : loc Side = h)
    (hword : (h : ℤ) + 2 ≤ lim.word) :
    Ends lim P d halfStmt ⟨loc, μ⟩ (10 * ((h + 1) / 2) + 8) fun σ' =>
      σ' = ⟨Function.update loc Half ((h + 1) / 2 : ℕ), μ⟩ := by
  unfold halfStmt
  -- h' := 0
  refine Ends.setThen ?_
  -- while h' + h' < h: h' := h' + 1
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc Half j, μ⟩) ((h + 1) / 2) (by simp)
    ?round ?done
  case round =>
    rintro j _ hj rfl
    exact ⟨by light_norm [Side, Half, hside, abs_le]; omega,
      by light_norm [Side, Half, hside]; omega, by light_norm [Stmt.BlockSafe, abs_le]; omega,
      by simp⟩
  case done =>
    rintro _ rfl
    exact ⟨by light_norm [Side, Half, hside, abs_le]; omega,
      by light_norm [Side, Half, hside]; omega, rfl⟩

/-- The number of steps of the round that goes to the side length h'. -/
def roundTime (T : ℕ → ℕ → ℕ) (h' U : ℕ) : ℕ := 8 * tryTime T h' U + 10 * h' + 26

private theorem roundTime_le (T : ℕ → ℕ → ℕ) (h' U : ℕ) :
    roundTime T h' U + 4 ≤ roundBound T h' U := by
  have hsq : h' ≤ h' ^ 2 := Nat.le_self_pow (by norm_num) h'
  have hcopy : h' * (16 * h' + 31) = 16 * h' ^ 2 + 31 * h' := by ring
  unfold roundTime roundBound tryTime probeTime subCopyTime
  rw [hcopy]
  omega

/-- **One round** goes from a sub-instance of side h ≥ 2 with a negative triangle to one of side
⌈h/2⌉. -/
theorem round_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ : ℕ → ℤ} {fr h : ℕ}
    (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d) (hh : 2 ≤ h) {σ : State}
    (hI : LoopInv x μ fr h σ) :
    Ends lim (P₀ ++ R) d (roundStmt pProbe) σ (roundTime T ((h + 1) / 2) x.U)
      (LoopInv x μ fr ((h + 1) / 2)) := by
  obtain ⟨a0, b0, c0, z₁, z₂, z₃, z₄, z₅, z₆, μ', rfl, hk, hin, hneg⟩ := hI
  obtain ⟨hword, -⟩ := word_depth_of_ok hok
  unfold roundStmt roundTime
  -- h' := ⌈h/2⌉
  light_piece (half_spec (h := h) rfl (by omega)) with _ rfl
  rw [update_frame_setLocal]
  generalize hh' : (h + 1) / 2 = h'
  -- δ := h - h'
  light_set (h - h' : ℕ)
  -- na := a0; nb := b0; nc := c0
  light_set a0
  light_set b0
  light_set c0
  -- The eight questions: one of them has the answer yes.
  refine Ends.next (8 * tryTime T h' x.U) ((tries_spec C hpre hok (h := h) (h' := h')
    ⟨by omega, by omega⟩ hin octants (fun _ => le_one_of_mem_octants) (Done := False)
    ⟨a0, b0, c0, z₆, μ', rfl, hk, by omega, False.elim⟩).mono (by simp [octants]) ?_)
  rintro _ ⟨na, nb, nc, reply, μ'', rfl, hk', hcand, hneg'⟩
  -- a0 := na; b0 := nb; c0 := nc; h := h'
  light_set na
  light_set nb
  light_set nc
  light_set h'
  exact ⟨na, nb, nc, _, _, _, _, _, _, μ'', rfl, hk', hcand,
    hneg' (.inr (hneg.split (by omega) (by omega)))⟩

/-- The number of steps of the search from the side length h on. -/
def loopTime (T : ℕ → ℕ → ℕ) (h U : ℕ) : ℕ :=
  ((halvingChain h).map fun h' => roundBound T h' U).sum + 4

/-- The rounds end with a sub-instance of side 1 that has a negative triangle. -/
theorem loop_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d) :
    ∀ (h : ℕ) (σ : State), 1 ≤ h → LoopInv x μ fr h σ →
      Ends lim (P₀ ++ R) d (.while (k 1 <' v Side) (roundStmt pProbe)) σ (loopTime T h x.U)
        (LoopInv x μ fr 1) := by
  obtain ⟨hword, -⟩ := word_depth_of_ok hok
  have one : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; omega
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro σ h1 hI
    by_cases hh : 2 ≤ h
    · -- One round, and then the rounds from ⌈h/2⌉ on.
      refine Ends.whileStep (roundTime T ((h + 1) / 2) x.U) (loopTime T ((h + 1) / 2) x.U)
        ⟨one, trivial⟩ (by light_norm [hI.loc_side]; omega)
        ((round_spec C hpre hok hh hI).mono le_rfl fun σ' hσ' => ih _ (by omega) σ' (by omega) hσ')
        ?_
      have := roundTime_le T ((h + 1) / 2) x.U
      simp only [loopTime, halvingChain_of_le hh, List.map_cons, List.sum_cons, Cond.cost,
        Expr.cost]
      omega
    · obtain rfl : h = 1 := by omega
      exact Ends.whileDone ⟨one, trivial⟩ (by light_norm [hI.loc_side]; omega) hI
        (by simp [loopTime])

/-! ## The host -/

/-- **The search** finds a negative triangle if there is one. -/
theorem search_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ μ' : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d) (hk : Kept μ μ' fr)
    (hyes : (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle) (reply : ℤ) :
    Ends lim (P₀ ++ R) d (searchStmt pProbe)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.res, fr, 0, 0, 0, 0, 0, 0, 0, 0, 0, reply], μ'⟩
      (loopTime T x.n x.U + 23) fun σ' => findTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  obtain ⟨hword, -⟩ := word_depth_of_ok hok
  have hcells := hok.cells
  light_facts hok hpre
  unfold searchStmt
  -- a0 := 0; b0 := 0; c0 := 0; h := n
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set x.n
  -- The rounds.
  light_piece (loop_spec C hpre hok x.n _ hpre.n_pos
    ⟨0, 0, 0, _, _, _, _, _, _, μ', rfl, hk, by omega,
      (hasNegativeTriangle_iff_negAt ..).1 hyes⟩)
    with _ ⟨a0, b0, c0, z₁, z₂, z₃, z₄, z₅, z₆, μ'', rfl, hk', hin, hneg⟩
  -- res[0] := a0; res[1] := b0; res[2] := c0; the result is 1
  light_store x.res a0
  light_store (x.res + 1) b0
  light_store (x.res + 2) c0
  light_set 1
  refine ⟨(flag_of hyes).symm, fun _ => ⟨⟨a0, by omega⟩, ⟨b0, by omega⟩, ⟨c0, by omega⟩, ?_, ?_, ?_,
    hneg.triangle ..⟩, by light_keep⟩
  · simp
  · simp
  · simp

/-- **find** returns 1 and writes a negative triangle to the cells from `res` if there is one, and
returns 0 if there is none (`findTask`), within `findTime` steps. -/
theorem find_spec (C : Ctx P₀ R p pProbe pSub pCopy T r) {x : FindInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (findNeed r x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (findBody p pProbe) ⟨frame (findTask.args x ++ [(fr : ℤ)]), μ⟩
      (findTime T x.n x.U) fun σ' => findTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  obtain ⟨hword, hdepth⟩ := word_depth_of_ok hok
  change Ends _ _ _ _ ⟨frame [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, x.res, fr], μ⟩ _ _
  unfold findBody findTime
  -- reply := solver(n, U, ab, bc, ac, fr)
  refine Ends.callToThen (T' := T x.n x.U) (C.sol.meets R x.toTriInst fr hpre.toPre
    (ok_sub hok le_rfl (by omega) (by omega))) ?_ (by simp [ntTask])
  rintro _ μ₀ ⟨rfl, hk⟩
  -- if reply = 0
  refine Ends.iteLast (fun hno => ?_) (fun hyes => ?_)
  · -- There is no negative triangle: the result is 0.
    refine Ends.setTo 0 ⟨?_, fun h01 => absurd h01 (by norm_num), by light_keep⟩
    simpa using hno.symm
  · -- There is one: the search finds it.
    refine (search_spec C hpre hok hk (by_contra fun hcon => hyes ?_) _).mono ?_ fun _ h => h
    · simpa using flag_of_not hcon
    · simp only [loopTime]
      light_time

/-! ## The need -/

/-- The need of find is polynomially bounded if the need of the solver is. -/
theorem polyNeed_find (hr : PolyNeed r) : PolyNeed (findNeed r) := by
  obtain ⟨s, e, hse⟩ := hr
  have hpoly := PolyBounded.polyBound PolyBounded.fst PolyBounded.snd s e
  have hle : ∀ {n h : ℕ}, h ∈ Finset.range (n + 1) → h ≤ n := fun hh =>
    Nat.le_of_lt_succ (Finset.mem_range.1 hh)
  refine PolyBounded.polyNeed ?_ ?_ ?_
  · refine PolyBounded.of_le (G := fun n U => n + 2 + _) (by growth_poly [hpoly]) fun n U =>
      Nat.add_le_add_left
        (Finset.sup_le fun h hh => (hse h U).1.trans (polyBound_cons_le (hle hh) ..)) _
  · refine PolyBounded.of_le (G := fun n U => 3 * (n * n) + _) (by growth_poly [hpoly]) fun n U =>
      Finset.sup_le fun h hh => Nat.add_le_add
        (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (hle hh) (hle hh)))
        ((hse h U).2.1.trans (polyBound_cons_le (hle hh) ..))
  · refine PolyBounded.of_le (G := fun n U => 3 + _) (by growth_poly [hpoly]) fun n U =>
      Nat.add_le_add_left
        (Finset.sup_le fun h hh => (hse h U).2.2.trans (polyBound_cons_le (hle hh) ..)) _

end Find

open Find

/-- **[VW18, Lemma 4.1]: finding a negative triangle from deciding whether there is one.** -/
theorem isHost_find : IsHost ntTask findTask findTime findNeed := by
  refine ⟨fun P p T r hsol => ⟨findProcs P.length p, P.length + 3, ?_⟩,
    fun r hr => polyNeed_find hr⟩
  refine ⟨findBody p (P.length + 2), by simp [findProcs], fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  have C : Ctx P (findProcs P.length p ++ R') p (P.length + 2) (P.length + 1) P.length T r :=
    ⟨hsol, by simp [findProcs], by simp [findProcs], by simp [findProcs]⟩
  exact find_spec C hpre hok

end Light.Sec3

end
end

section

/-!
# The (min,+)-product from Negative Triangle: the claim

[VW18, Theorem 4.2] in the form needed for Theorem 21(b).  The three hosts
(finding from deciding, all pairs from finding, the product from all pairs) are composed, and their
time functions are bounded with the two properties of a good running time: T(s)/s is nondecreasing,
and T(s) ≥ s² (1 + log u).

Each host has one bound, up to a constant factor: finding costs O(T(n)) (findTime_dominated: the
side lengths of the search add up to at most 2n, and T(h) ≤ (h/n) T(n)); all pairs cost
O(n² T(⌈n^{1/3}⌉)) (pairsTime_dominated: there are O(n²) rounds, rounds_le); the product costs
O(log u) calls (mpTime_dominated, mpRounds_le).  claim_VW18_Theorem_4_2 puts the three together.
-/

@[expose] public section

/-! ## Good running times -/

namespace ThreeSumApsp.GoodTime

variable {T : ℕ → ℝ → ℝ}

/-- A good running time is at least s². -/
theorem sq_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : (s : ℝ) ^ 2 ≤ T s u :=
  (le_mul_of_one_le_right (by positivity) (by linarith [logU_pos u])).trans (hT.1 s u hs)

/-- A good running time is at least 1. -/
theorem one_le (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) : 1 ≤ T s u :=
  (one_le_pow₀ (Nat.one_le_cast.2 hs)).trans (hT.sq_le hs u)

/-- T(h) ≤ h T(s)/s for h ≤ s. -/
theorem le_mul_div (hT : GoodTime T) {h s : ℕ} (hh : 1 ≤ h) (hs : h ≤ s) (u : ℝ) :
    T h u ≤ (h : ℝ) * (T s u / s) := by
  have hdiv := hT.2 u h s hh hs
  rwa [div_le_iff₀ (by exact_mod_cast hh), mul_comm] at hdiv

/-- C T is a good running time for C ≥ 1. -/
theorem const_mul (hT : GoodTime T) {C : ℝ} (hC : 1 ≤ C) : GoodTime fun s u => C * T s u := by
  refine ⟨fun s u hs => (hT.1 s u hs).trans (le_mul_of_one_le_left ?_ hC), fun u s₁ s₂ h₁ h₂ => ?_⟩
  · linarith [hT.one_le hs u]
  · simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hT.2 u s₁ s₂ h₁ h₂) (by linarith)

end ThreeSumApsp.GoodTime

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The least s with s³ ≥ n is ⌈n^{1/3}⌉. -/
theorem cbrtLeast_eq_cbrtCeil (n : ℕ) : cbrtLeast n = ThreeSumApsp.cbrtCeil n := by
  have key : ∀ s : ℕ, (n : ℝ) ^ (1 / 3 : ℝ) ≤ s ↔ n ≤ s ^ 3 := by
    intro s
    have h3 : ((s : ℝ) ^ 3) ^ (1 / 3 : ℝ) = s := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    constructor
    · intro h
      have : ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 ≤ (s : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
      norm_num at this
      exact_mod_cast this
    · intro h
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by norm_num)
  apply le_antisymm
  · exact cbrtLeast_le ((key _).1 (Nat.le_ceil _))
  · exact Nat.ceil_le.2 ((key _).2 (le_cbrtLeast_pow n))

namespace MinPlusFromNeg

/-! ## The parameters of a bound -/

/-- What a bound on the time of a host speaks about: a bound T on the time Tn of the solver, and an
instance of size n with a bound U ≤ u on its numbers. -/
structure Run where
  T : ℕ → ℝ → ℝ
  Tn : ℕ → ℕ → ℕ
  n : ℕ
  U : ℕ
  u : ℝ

/-- The solver keeps to its bound, and the instance is valid. -/
structure Run.Valid (p : Run) : Prop where
  solver : ∀ (n U : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ U → (U : ℝ) ≤ u → (p.Tn n U : ℝ) ≤ p.T n u
  n_pos : 1 ≤ p.n
  U_pos : 1 ≤ p.U
  U_le : (p.U : ℝ) ≤ p.u

/-- The run is valid, and the bound on the time of the solver is a good running time. -/
structure Run.Good (p : Run) : Prop extends p.Valid where
  good : GoodTime p.T

/-- The run is valid, and the bound on the time of the solver is at least n². -/
structure Run.Quadratic (p : Run) : Prop extends p.Valid where
  sq_le : ∀ u, (p.n : ℝ) ^ 2 ≤ p.T p.n u

/-- The solver on the instance of the run keeps to its bound. -/
theorem Run.Valid.solver_le {p : Run} (hp : p.Valid) : (p.Tn p.n p.U : ℝ) ≤ p.T p.n p.u :=
  hp.solver _ _ _ hp.n_pos hp.U_pos hp.U_le

/-! ## Finding from deciding -/

/-- The round of the search that goes to the side length n costs O(T(n)):
8 (Tn + 150 n² + 130) ≤ 8 (T + 150 T + 130 T). -/
theorem roundBound_dominated :
    Dominated Run.Good (fun p => (roundBound p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u :=
  ((((Dominated.of_le fun p hp => hp.solver_le).add
    ((Dominated.of_le fun p hp => hp.good.sq_le hp.n_pos _).const_mul (c := 150) (by norm_num))).add
    (.const 130 fun p hp => hp.good.one_le hp.n_pos _)).const_mul (c := 8) (by norm_num)).congr
    (fun p _ => by simp [roundBound]) fun _ _ => rfl

/-- The rounds of the search cost O(T(n)): T(h) ≤ h (T(n)/n), and the side lengths add up to at most
2n. -/
theorem search_dominated :
    Dominated Run.Good (fun p => (((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ))
      fun p => p.T p.n p.u := by
  obtain ⟨C, hC, hround⟩ := roundBound_dominated
  refine ⟨C * 2, by positivity, fun p hp => ?_⟩
  have hn : (0 : ℝ) < p.n := by exact_mod_cast hp.n_pos
  have hτ : 0 ≤ p.T p.n p.u := by linarith [hp.good.one_le hp.n_pos p.u]
  calc ((((halvingChain p.n).map fun h => roundBound p.Tn h p.U).sum : ℕ) : ℝ)
      = ((halvingChain p.n).map fun h => (roundBound p.Tn h p.U : ℝ)).sum := by
        rw [Nat.cast_list_sum, List.map_map]
        rfl
    _ ≤ ((halvingChain p.n).map fun h : ℕ => (h : ℝ) * (C * (p.T p.n p.u / p.n))).sum := by
        refine List.sum_le_sum fun h hh => ?_
        obtain ⟨hpos, hlt⟩ := bounds_of_mem_halvingChain hh
        calc (roundBound p.Tn h p.U : ℝ) ≤ C * p.T h p.u :=
              hround { p with n := h } { hp with n_pos := hpos }
          _ ≤ C * ((h : ℝ) * (p.T p.n p.u / p.n)) :=
              mul_le_mul_of_nonneg_left (hp.good.le_mul_div hpos hlt.le p.u) hC
          _ = (h : ℝ) * (C * (p.T p.n p.u / p.n)) := by ring
    _ = ((halvingChain p.n).sum : ℕ) * (C * (p.T p.n p.u / p.n)) := by
        rw [List.sum_map_mul_right, Nat.cast_list_sum]
    _ ≤ (2 * p.n : ℕ) * (C * (p.T p.n p.u / p.n)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast sum_halvingChain_le p.n) (by positivity)
    _ = C * 2 * p.T p.n p.u := by
        push_cast
        field_simp

/-- **Finding from deciding**: the time grows by a constant factor only. -/
theorem findTime_dominated :
    Dominated Run.Good (fun p => (findTime p.Tn p.n p.U : ℝ)) fun p => p.T p.n p.u := by
  refine (((Dominated.const 40 fun p hp => hp.good.one_le hp.n_pos _).add
    (.of_le fun p hp => hp.solver_le)).add search_dominated).congr (fun p _ => ?_) fun _ _ => rfl
  simp only [findTime]
  push_cast
  rfl

/-! ## All pairs from finding -/

/-- The number of rounds of "all pairs" is at most 9n². -/
theorem rounds_le {n : ℕ} (hn : 1 ≤ n) : blockCount n (cbrtLeast n) ^ 3 + n ^ 2 ≤ 9 * n ^ 2 := by
  have hcube : n ≤ cbrtLeast n ^ 3 := le_cbrtLeast_pow n
  have hblocks : blockCount n (cbrtLeast n) * cbrtLeast n ≤ 2 * n := by
    have := blockCount_mul_lt (n := n) (one_le_cbrtLeast hn)
    have := cbrtLeast_le_self n
    omega
  generalize cbrtLeast n = s at *
  generalize blockCount n s = p at *
  -- p³ n ≤ p³ s³ = (p s)³ ≤ (2n)³
  have hmul : p ^ 3 * n ≤ 8 * n ^ 2 * n :=
    calc p ^ 3 * n ≤ p ^ 3 * s ^ 3 := Nat.mul_le_mul_left _ hcube
      _ = (p * s) ^ 3 := by ring
      _ ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left hblocks 3
      _ = 8 * n ^ 2 * n := by ring
  have := Nat.le_of_mul_le_mul_right hmul hn
  omega

/-- **All pairs from finding**: O(n²) questions at the size ⌈n^{1/3}⌉. -/
theorem pairsTime_dominated :
    Dominated Run.Good (fun p => (pairsTime p.Tn p.n p.U : ℝ))
      fun p => (p.n : ℝ) ^ 2 * p.T (cbrtCeil p.n) (3 * p.u) := by
  have hs : ∀ p : Run, p.Good → 1 ≤ cbrtLeast p.n := fun p hp => one_le_cbrtLeast hp.n_pos
  -- powers of n and of T(s), where s = ⌈n^{1/3}⌉
  let s : Scale Run (Fin 2) := .ofBases Run.Good
    ![fun p => p.n, fun p => p.T (cbrtLeast p.n) (3 * p.u)] fun i p hp => by
      fin_cases i
      exacts [Nat.one_le_cast.2 hp.n_pos, hp.good.one_le (hs p hp) _]
  have hn : s.SoftO (fun p => p.n) _ := .of_le_base 0 fun _ _ => le_rfl
  -- One round costs O(T(s)).
  have hsq : s.SoftO (fun p => cbrtLeast p.n ^ 2) _ :=
    .of_le_base 1 fun p hp => by exact_mod_cast hp.good.sq_le (hs p hp) (3 * p.u)
  have hsolver : s.SoftO (fun p => p.Tn (cbrtLeast p.n) (2 * p.U + 1)) _ :=
    .of_le_base 1 fun p hp => hp.solver _ _ _ (hs p hp) (by omega) (by
      have hU : (1 : ℝ) ≤ p.U := by exact_mod_cast hp.U_pos
      push_cast
      linarith [hp.U_le])
  -- There are O(n²) rounds.
  have hrounds : s.SoftO (fun p => blockCount p.n (cbrtLeast p.n) ^ 3 + p.n ^ 2) ![2, 0] :=
    (by growth [hn] : s.SoftO (fun p => 9 * p.n ^ 2) ![2, 0]).of_le fun p hp => rounds_le hp.n_pos
  have htime : s.SoftO (fun p => pairsTime p.Tn p.n p.U) ![2, 1] := by
    unfold pairsTime
    growth [hrounds, hn, hsq, hsolver]
  refine (htime.dominated fun _ _ => rfl).congr (fun _ _ => rfl) fun p _ => ?_
  rw [← cbrtLeast_eq_cbrtCeil]
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]

/-! ## The product from all pairs -/

/-- The number of rounds of the search is O(log u). -/
theorem mpRounds_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (mpRounds U : ℝ) ≤ 8 * logU u := by
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hhalf := Real.one_half_lt_log_two
  have hpow : 2 ^ Nat.log 2 (4 * U) ≤ 4 * U := Nat.pow_log_le_self 2 (by omega)
  -- ⌊log₂ 4U⌋ log 2 ≤ log 4U = 2 log 2 + log U
  have hlog : (Nat.log 2 (4 * U) : ℝ) * Real.log 2 ≤ Real.log (4 * U) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_four] at hlog
  have hUu : Real.log U ≤ logU u := (Real.log_le_log (by positivity) hu).trans
    (log_le_logU (by linarith))
  have h2u := log_two_le_logU u
  have hleft : (Nat.log 2 (4 * U) : ℝ) * (1 / 2) ≤ (Nat.log 2 (4 * U) : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hhalf.le (Nat.cast_nonneg _)
  simp only [mpRounds]
  push_cast
  -- ⌊log₂ 4U⌋ / 2 ≤ 3 logU u, and 1 ≤ 2 logU u
  linarith

/-- **The product from all pairs**: O(log u) calls, if a call takes at least n² steps. -/
theorem mpTime_dominated :
    Dominated Run.Quadratic (fun p => (mpTime p.Tn p.n p.U : ℝ))
      fun p => p.T p.n (6 * p.u) * logU p.u := by
  -- powers of T(n) and of 2 log u, which is at least 1
  let s : Scale Run (Fin 2) := .ofBases Run.Quadratic
    ![fun p => p.T p.n (6 * p.u), fun p => 2 * logU p.u] fun i p hp => by
      fin_cases i
      · exact (one_le_pow₀ (Nat.one_le_cast.2 hp.n_pos)).trans (hp.sq_le _)
      · change 1 ≤ 2 * logU p.u
        linarith [log_two_le_logU p.u, Real.one_half_lt_log_two]
  -- A round, and the steps before the rounds, cost O(T(n)).
  have hsq : s.SoftO (fun p => p.n * p.n) _ :=
    .of_le_base 0 fun p hp => by exact_mod_cast (sq (p.n : ℝ)).ge.trans (hp.sq_le (6 * p.u))
  have hsolver : s.SoftO (fun p => p.Tn p.n (6 * p.U)) _ :=
    .of_le_base 0 fun p hp => hp.solver p.n (6 * p.U) (6 * p.u) hp.n_pos
      (by have := hp.U_pos; omega) (by push_cast; linarith [hp.U_le])
  have hrounds : s.SoftO (fun p => mpRounds p.U) _ :=
    .of_dominated_base 1 <| .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      change _ ≤ 4 * (2 * logU p.u)
      linarith [mpRounds_le hp.U_pos hp.U_le]
  have htime : s.SoftO (fun p => mpTime p.Tn p.n p.U) ![1, 1] := by
    unfold mpTime
    growth [hsq, hsolver, hrounds]
  refine (htime.dominated fun _ _ => rfl).trans (.of_le_const_mul (C := 2) (by norm_num)
    fun p _ => le_of_eq ?_)
  simp [Scale.mon, s, Scale.ofBases, Fin.prod_univ_two]
  ring

end MinPlusFromNeg

open MinPlusFromNeg in
/-- **[VW18, Theorem 4.2]: the (min,+)-product from Negative Triangle.** -/
theorem claim_VW18_Theorem_4_2 : Claim.VW18_Theorem_4_2 lightModel := by
  obtain ⟨C₁, hC₁, hfind⟩ := findTime_dominated
  obtain ⟨C₂, hC₂, hpairs⟩ := pairsTime_dominated
  obtain ⟨C₃, hC₃, hmp⟩ := mpTime_dominated
  refine ⟨18, C₃ * ((C₂ + 1) * (C₁ + 1)), by norm_num, by positivity, fun T hT hneg => ?_⟩
  -- Finding, in time (C₁ + 1) T(n), which is a good running time again.
  have hgood := hT.const_mul (le_add_of_nonneg_left hC₁ : 1 ≤ C₁ + 1)
  have hone : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 ≤ (C₁ + 1) * T (cbrtCeil n) u := fun n u hn =>
    hgood.one_le (one_le_cbrtCeil hn) u
  have hfindSolved : SolvedIn findTask fun n u => (C₁ + 1) * T n u :=
    isHost_find.solvedIn hneg fun Tn hTn n U u hn hU hu =>
      (hfind ⟨T, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hT⟩).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith [hT.one_le hn u]))
  -- All pairs.
  have hpairsSolved : SolvedIn pairsTask fun n u =>
      (C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u))) :=
    isHost_pairs.solvedIn hfindSolved fun Tn hTn n U u hn hU hu =>
      (hpairs ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, hgood⟩).trans (mul_le_mul_of_nonneg_right
        (by linarith) (mul_nonneg (by positivity) (by linarith [hone n (3 * u) hn])))
  -- The product: a call for all pairs takes at least n² steps.
  have hmpSolved : SolvedIn mpTask fun n u =>
      C₃ * ((C₂ + 1) * ((n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * (6 * u)))) * logU u) := by
    refine isHost_mp.solvedIn hpairsSolved fun Tn hTn n U u hn hU hu =>
      hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩
    calc (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 * ((C₁ + 1) * T (cbrtCeil n) (3 * u')) :=
          le_mul_of_one_le_right (by positivity) (hone n _ hn)
      _ ≤ _ := le_mul_of_one_le_left
          (mul_nonneg (by positivity) (by linarith [hone n (3 * u') hn])) (by linarith)
  refine ⟨_, hmpSolved, fun n U _ _ => le_of_eq ?_⟩
  rw [show 3 * (6 * U) = 18 * U by ring]
  ring

end Light.Sec3

end
end

section

/-!
# Running-time claims of Section 3.4: Theorems 21 and 22

All lemmas are about an arbitrary interpretation `M : DetTimeModel` of "is solved in time T".  They
are deductions between running-time sentences: those of the paper for Theorem 22, and for
Theorem 21, which the paper cites, those of the route taken here.

* Theorem 21(a) from two reductions, [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]:
  `Theorem21a.of_CH20_VW13`.  The sizes, numbers of instances and extra times compose
  by the rules for `n^{a+o(1)}`.
* Theorem 21(b) for the (min,+)-product from [VW13, Theorem 3.3] and [VW18, Theorem 4.2]:
  `Theorem21b.minPlus_of_VW13_VW18`.  The time of the first reduction is again a good
  time (`GoodTime.mul_logU`), and `log (cU) = O(log U)` (`dominated_logU_mul`).
* Theorem 21(b) for APSP by repeated squaring: `Theorem21b.apsp_of_minPlus`, whose
  arithmetic is `dominated_repeatedSquaring`.
* "Plug Theorem 19 into Theorem 21": `threeSum_of_uniform_theorem_21a`,
  `minPlus_of_uniform_theorem_21b`, `apsp_of_uniform_theorem_21b`.
* Theorem 22: the roundings such as `n^{2-1/1296+o(1)} ≤ O(n^{1.99923})`
  (`Claim.SolvedAlongPow.mono`).
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Theorem 21(a) -/

/-- Theorem 21(a) from two reductions: [CH20, Theorem 5.1] followed by [VW13, Theorem 4.3]. -/
theorem Theorem21a.of_CH20_VW13 (M : DetTimeModel) (hCH : Claim.CH20_Theorem_5_1 M)
    (hVW : Claim.VW13_Theorem_4_3 M) : Claim.Theorem_21a M := by
  obtain ⟨c, E₂, Num₂, size₂, hc, hE₂, hNum₂, hsize₂, hsize₂_pos, hVW⟩ := hVW
  intro κ hκ
  obtain ⟨E₁, Num₁, mag₁, N, c', κ', hE₁, hNum₁, hN, hpos, hCH⟩ := hCH κ hκ
  have hN' := hN.isPowLittleO
  have hwords : IsPowLittleO (fun n : ℕ => 1 + logU (mag₁ n)) 0 :=
    ((isPowPolylog_const 1).add (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).isPowLittleO
  refine ⟨fun n => E₁ n + Num₁ n * (E₂ (N n) * (1 + logU (mag₁ n))), fun n => Num₁ n * Num₂ (N n),
    fun n => c * mag₁ n, fun n => size₂ (N n), c * c', κ', ?_, ?_, ?_, fun n hn => ?_,
    fun T hT => ?_⟩
  · -- the extra time: `Õ(n^{3/2}) + Õ(1) · N^{3/2+o(1)} · Õ(1)`
    exact hE₁.isPowLittleO.add ((hNum₁.isPowLittleO.mul
      ((hE₂.comp hN' (by norm_num) (by norm_num)).mul hwords)).mono (by norm_num))
  · -- the number of instances: `Õ(1) · O(N^{1/2})`
    exact (hNum₁.isPowLittleO.mul
      (hNum₂.isPowLittleO.comp hN' (by norm_num) (by norm_num))).mono (by norm_num)
  · -- their size: `O(N^{1/2})`
    exact (hsize₂.isPowLittleO.comp hN' (by norm_num) (by norm_num)).mono (by norm_num)
  · obtain ⟨hN1, hmag1, hmag⟩ := hpos n hn
    refine ⟨hsize₂_pos _ hN1, one_le_mul_of_one_le_of_one_le hc hmag1, ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hmag (zero_le_one.trans hc)
  · obtain ⟨T', hT', hb⟩ := hCH _ (hVW T hT)
    exact ⟨T', hT', fun n hn => (hb n hn).trans (le_of_eq (by ring))⟩

/-! ## Theorem 21(b): the (min,+)-product -/

/-- A good time is at least `1 + log u`. -/
theorem GoodTime.one_add_logU_le {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    1 + logU u ≤ T s u :=
  (le_mul_of_one_le_left (zero_le_one.trans (one_le_one_add_logU u))
    (one_le_pow₀ (Nat.one_le_cast.2 hs))).trans (hT.1 s u hs)

/-- A good time is nonnegative. -/
theorem GoodTime.nonneg {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {s : ℕ} (hs : 1 ≤ s) (u : ℝ) :
    0 ≤ T s u :=
  (zero_le_one.trans (one_le_one_add_logU u)).trans (hT.one_add_logU_le hs u)

/-- The time `C T(s) log U` that [VW13, Theorem 3.3] gives for Negative Triangle is again a good
time. -/
theorem GoodTime.mul_logU {T : ℕ → ℝ → ℝ} (hT : GoodTime T) {c C : ℝ} (hc : 1 ≤ c) (hC : 2 ≤ C) :
    GoodTime fun s U => C * (T s (c * U) * logU U) := by
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hT0 := hT.nonneg hs (c * u)
    have hhalf : 1 / 2 ≤ logU u := Real.one_half_lt_log_two.le.trans (log_two_le_logU u)
    calc (s : ℝ) ^ 2 * (1 + logU u) ≤ (s : ℝ) ^ 2 * (1 + logU (c * u)) := by
          gcongr
          exact logU_le_logU_mul hc u
      _ ≤ T s (c * u) := hT.1 s _ hs
      _ = 2 * (T s (c * u) * (1 / 2)) := by ring
      _ ≤ C * (T s (c * u) * logU u) := by gcongr
  · calc C * (T s₁ (c * u) * logU u) / s₁ = C * logU u * (T s₁ (c * u) / s₁) := by ring
      _ ≤ C * logU u * (T s₂ (c * u) / s₂) :=
          mul_le_mul_of_nonneg_left (hT.2 (c * u) s₁ s₂ hs₁ hs)
            (mul_nonneg (zero_le_two.trans hC) (logU_pos u).le)
      _ = C * (T s₂ (c * u) * logU u) / s₂ := by ring

/-- Theorem 21(b), (min,+)-product, from two reductions: [VW13, Theorem 3.3] followed by
[VW18, Theorem 4.2]. -/
theorem Theorem21b.minPlus_of_VW13_VW18 (M : DetTimeModel)
    (h33 : Claim.VW13_Theorem_3_3 M) (h42 : Claim.VW18_Theorem_4_2 M) :
    Claim.Theorem_21b_minPlus M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, h33⟩ := h33
  obtain ⟨c₂, C₂, hc₂, hC₂, h42⟩ := h42
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul hc₂
  refine ⟨c₁ * c₂, C₂ * (C₁ * B), one_le_mul_of_one_le_of_one_le hc₁ hc₂, fun T hT hex => ?_⟩
  obtain ⟨T'', hT'', hb⟩ := h42 _ (hT.mul_logU hc₁ hC₁) (h33 T hT hex)
  refine ⟨T'', hT'', fun n U hn hU => ?_⟩
  have hT0 := hT.nonneg (one_le_cbrtCeil hn) (c₁ * (c₂ * U))
  have hC₁0 : 0 ≤ C₁ := zero_le_two.trans hC₁
  have hlogU := (logU_pos U).le
  have hlogcU := (logU_pos (c₂ * U)).le
  calc T'' n U
      ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * logU (c₂ * U))) * logU U) :=
        hb n U hn hU
    _ ≤ C₂ * ((n : ℝ) ^ 2 * (C₁ * (T (cbrtCeil n) (c₁ * (c₂ * U)) * (B * logU U))) * logU U) := by
        gcongr
        exact hB U trivial
    _ = C₂ * (C₁ * B) * ((n : ℝ) ^ 2 * T (cbrtCeil n) (c₁ * c₂ * U) * logU U ^ 2) := by
        rw [mul_assoc c₁ c₂ U]
        ring

/-! ## Theorem 21(b): APSP -/

/-- The quantities in the arithmetic of repeated squaring. -/
private structure Squaring where
  /-- The number of vertices. -/
  n : ℕ
  /-- Stands for the time `T(⌈n^{1/3}⌉)`. -/
  V : ℝ
  /-- Stands for `log U`, where `U` bounds the entries. -/
  W : ℝ

/-- The arithmetic of repeated squaring:
`(⌈log₂ n⌉ + 1) (C n² V W² + C₀ n² (1 + W)) = O(n² V log³ n)`, if `0 ≤ W ≤ B log n` and
`V ≥ 1 + W`. -/
private theorem dominated_repeatedSquaring (C C₀ : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Dominated (fun p : Squaring => 2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V)
      (fun p => ((Nat.clog 2 p.n : ℝ) + 1) *
        (C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2) + C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W))))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 3 := by
  set dom : Squaring → Prop := fun p =>
    2 ≤ p.n ∧ 0 ≤ p.W ∧ p.W ≤ B * Real.log p.n ∧ 1 + p.W ≤ p.V
  have hV0 : ∀ p, dom p → 0 ≤ (p.n : ℝ) ^ 2 * p.V := fun p ⟨_, hW0, _, hV⟩ =>
    mul_nonneg (by positivity) ((add_nonneg zero_le_one hW0).trans hV)
  have hrounds : Dominated dom (fun p => (Nat.clog 2 p.n : ℝ) + 1) fun p => Real.log p.n :=
    (dominated_clog_add_one_log 2).comp Squaring.n fun _ hp => hp.1
  have hW : Dominated dom Squaring.W fun p => Real.log p.n :=
    .of_le_const_mul hB fun _ hp => hp.2.2.1
  have hone : Dominated dom (fun _ => (1 : ℝ)) fun p => Real.log p.n ^ 2 :=
    .of_le_const_mul (C := 4) (by norm_num) fun p hp => by
      nlinarith [Real.one_half_le_log_of_two_le (Nat.ofNat_le_cast.2 hp.1 : (2 : ℝ) ≤ p.n)]
  -- one product: `C n² V W² = O(n² V log² n)`
  have hproduct : Dominated dom (fun p => C * ((p.n : ℝ) ^ 2 * p.V * p.W ^ 2))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    ((hW.pow (fun _ hp => hp.2.1) 2).mul_left hV0).const_mul_of_nonneg C fun p hp =>
      mul_nonneg (hV0 p hp) (by positivity)
  -- writing a matrix: `C₀ n² (1 + W) ≤ C₀ n² V = O(n² V log² n)`
  have hwrite : Dominated dom (fun p => C₀ * ((p.n : ℝ) ^ 2 * (1 + p.W)))
      fun p => (p.n : ℝ) ^ 2 * p.V * Real.log p.n ^ 2 :=
    (((hone.mul_left hV0).congr (fun _ _ => mul_one _) fun _ _ => rfl).mono_left fun p hp =>
      mul_le_mul_of_nonneg_left hp.2.2.2 (by positivity)).const_mul_of_nonneg C₀ fun p hp =>
        mul_nonneg (by positivity) (add_nonneg zero_le_one hp.2.1)
  -- `⌈log₂ n⌉ + 1 = O(log n)` rounds
  exact (((hproduct.add hwrite).mul_left fun p _ => by positivity).trans
    (hrounds.mul_right fun p hp => mul_nonneg (hV0 p hp) (by positivity))).congr
      (fun _ _ => rfl) fun _ _ => by ring

/-- Theorem 21(b), APSP: repeated squaring on top of the
(min,+)-product. -/
theorem Theorem21b.apsp_of_minPlus (M : DetTimeModel) (h21 : Claim.Theorem_21b_minPlus M)
    (hsq : Claim.ApspFromMinPlus M) : Claim.Theorem_21b_apsp M := by
  obtain ⟨c, C, hc, h21⟩ := h21
  obtain ⟨ca, C₀, hca, hsq⟩ := hsq
  intro κ hκ
  obtain ⟨B, hB0, hB⟩ := dominated_logU_mul_rpow hca (by linarith : 0 ≤ κ + 1)
  obtain ⟨K, -, hK⟩ := dominated_repeatedSquaring C C₀ hB0
  refine ⟨c * ca, K, one_le_mul_of_one_le_of_one_le hc hca, fun T hT hex => ?_⟩
  obtain ⟨T', hT', hb⟩ := h21 T hT hex
  refine ⟨_, hsq T' hT', fun n hn => ?_⟩
  have hn1 : 1 ≤ n := one_le_two.trans hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one (Nat.cast_pos.2 hn1).ne', mul_comm]
  -- the finite entries are at most n^{κ+1} in absolute value
  have hproduct := hb n (ca * (n : ℝ) ^ (κ + 1)) hn1 (one_le_mul_of_one_le_of_one_le hca
    (Real.one_le_rpow (Nat.one_le_cast.2 hn1) (by linarith)))
  have hV : 1 + logU (ca * (n : ℝ) ^ (κ + 1)) ≤ T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))) :=
    (add_le_add_right (logU_le_logU_mul hc _) 1).trans
      (hT.one_add_logU_le (one_le_cbrtCeil hn1) _)
  have htotal := hK ⟨n, T (cbrtCeil n) (c * (ca * (n : ℝ) ^ (κ + 1))), _⟩
    ⟨hn, (logU_pos _).le, hB n hn, hV⟩
  rw [hpow, mul_assoc c ca]
  exact (mul_le_mul_of_nonneg_left (add_le_add_left hproduct _) (by positivity)).trans htotal

/-! ## "Plug Theorem 19 into Theorem 21"

The time of Theorem 19 is `uniformTime K δ e s u = K s^{3-δ} (log s + 1)^e (1 + log u)²`.
Theorem 21 evaluates it at sizes `s(n)` and bounds `u(n) ≤ c n^κ` on the numbers, and multiplies it
by powers of `n` and logarithms.  So each bound is a product of functions of known classes. -/

/-- The running time `K s^{3-δ} (log s + 1)^e (1 + log u)²` satisfies the requirements of
Theorem 21(b) as rendered by `GoodTime`: it is at least `s² (1 + log u)`, and divided by `s` it is
nondecreasing in `s` ("for which T(s)/s is nondecreasing"). -/
theorem goodTime_uniformTime {K δ : ℝ} (e : ℕ) (hK : 1 ≤ K) (hδ1 : δ ≤ 1) :
    GoodTime (uniformTime K δ e) := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  refine ⟨fun s u hs => ?_, fun u s₁ s₂ hs₁ hs => ?_⟩
  · have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
    have hwords := one_le_one_add_logU u
    have hpow : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ (3 - δ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
    have hlog := one_le_log_add_one_pow s e
    calc (s : ℝ) ^ 2 * (1 + logU u) = 1 * ((s : ℝ) ^ 2 * 1 * (1 + logU u) ^ 1) := by ring
      _ ≤ K * ((s : ℝ) ^ (3 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := by
          gcongr
          norm_num
  · -- `T(s)/s = K s^{2-δ} (log s + 1)^e (1 + log u)²`, and every factor is nondecreasing
    have hdiv : ∀ s : ℕ, 1 ≤ s → uniformTime K δ e s u / s
        = K * ((s : ℝ) ^ (2 - δ) * (Real.log s + 1) ^ e * (1 + logU u) ^ 2) := fun s hs => by
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 hs)
      rw [uniformTime, show 3 - δ = 2 - δ + 1 by ring, Real.rpow_add_one hs0]
      field_simp
    have hs₁' : (0 : ℝ) < s₁ := Nat.cast_pos.2 hs₁
    have hlog : 0 ≤ Real.log s₁ + 1 := add_nonneg (Real.log_natCast_nonneg s₁) zero_le_one
    rw [hdiv _ hs₁, hdiv _ (hs₁.trans hs)]
    gcongr
    linarith

/-- The time of Theorem 19 on `⌈n^{1/3}⌉` vertices per part, with weights up to `c n^κ`, is
`Õ(n^{1-δ/3})`. -/
theorem isPowPolylog_uniformTime_cbrtCeil (K : ℝ) {δ : ℝ} (e : ℕ) (hδ : δ ≤ 3) {c κ : ℝ}
    (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    IsPowPolylog (fun n : ℕ => uniformTime K δ e (cbrtCeil n) (c * (n : ℝ) ^ κ)) (1 - δ / 3) := by
  have hsize := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).comp
    (isBigOPow_ceil_rpow (μ := 1 / 3) (by norm_num)) (by linarith) (by norm_num)
  have hwords := ((isPowPolylog_const 1).add (isPowPolylog_logU_mul_rpow hc hκ)).pow 2
  exact ((hsize.mul hwords).const_mul K).mono (le_of_eq (by push_cast; ring))

/-- "Plug Theorem 19 into Theorem 21", 3SUM, in general form: with exponent `3 - δ` for Exact
Triangle the time for 3SUM is `n^{2-δ/2+o(1)}`. -/
theorem threeSum_of_uniform_theorem_21a (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21a M) :
    Claim.ThreeSumInLittleO M (2 - δ / 2) := by
  obtain ⟨K, -, hex⟩ := hu
  intro κ hκ
  obtain ⟨E, Num, mag, size, c', κ', hE, hNum, hsize, hpos, h⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h _ hex
  have hsizes := (isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).isPowLittleO.comp hsize
    (by linarith) (by norm_num)
  have hwords := (((isPowPolylog_const 1).add
    (isPowPolylog_logU_of_le fun n hn => (hpos n hn).2)).pow 2).isPowLittleO
  have htotal : IsPowLittleO (fun n => E n + Num n * uniformTime K δ e (size n) (mag n))
      (2 - δ / 2) :=
    (hE.mono (by linarith)).add
      ((hNum.mul ((hsizes.mul hwords).const_mul K)).mono (le_of_eq (by push_cast; ring)))
  exact ⟨T', hT', htotal.upperPowLittleO.mono_left (Filter.eventually_atTop.2 ⟨1, hb⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", (min,+)-product, in general form: with exponent `3 - δ` for
Exact Triangle the time is `O(n^{3-δ/3} (log n)^{O(1)})`. -/
theorem minPlus_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_minPlus M) :
    Claim.MinPlusInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  obtain ⟨c, C, hc, h21⟩ := h21
  intro κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have hone : ∀ n : ℕ, 1 ≤ n → 1 ≤ (n : ℝ) ^ κ := fun n hn =>
    Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc hκ)).mul
    ((isPowPolylog_logU_of_le (c := 1) fun n hn => ⟨hone n hn, (one_mul _).ge⟩).pow 2)).const_mul
    C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left
    (Filter.eventually_atTop.2 ⟨1, fun n hn => hb n _ hn (hone n hn)⟩)⟩

/-- "Plug Theorem 19 into Theorem 21", APSP, in general form. -/
theorem apsp_of_uniform_theorem_21b (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform M δ e) (h21 : Claim.Theorem_21b_apsp M) :
    Claim.ApspInPolylog M (3 - δ / 3) := by
  obtain ⟨K, hK, hex⟩ := hu
  intro κ hκ
  obtain ⟨c, C, hc, h21⟩ := h21 κ hκ
  obtain ⟨T', hT', hb⟩ := h21 _ (goodTime_uniformTime e hK hδ1) hex
  have htotal := ((((isBigOPow_natCast_pow 2).isPowPolylog.mul
    (isPowPolylog_uniformTime_cbrtCeil K (δ := δ) e (by linarith) hc (by linarith : 0 ≤ κ + 1))).mul
    (isPowPolylog_log_pow 3)).const_mul C).mono (b := 3 - δ / 3) (le_of_eq (by push_cast; ring))
  exact ⟨T', hT', htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨2, hb⟩)⟩

/-! ## Theorem 22 -/

/-- The roundings of Theorem 22, such as "n^{2-1/1296+o(1)} ≤ O(n^{1.99923})", at the level of
claims: an inclusion between two classes of running times carries over to the claims. -/
theorem Claim.SolvedAlongPow.mono {S : (ℕ → ℝ → ℝ) → Prop} {Cls Cls' : (ℕ → ℝ) → ℝ → Prop}
    {a b : ℝ} (h : Claim.SolvedAlongPow S Cls a) (hCls : ∀ f, Cls f a → Cls' f b) :
    Claim.SolvedAlongPow S Cls' b := fun κ hκ =>
  let ⟨T, hT, hb⟩ := h κ hκ
  ⟨T, hT, hCls _ hb⟩

end ThreeSumApsp

end
end
