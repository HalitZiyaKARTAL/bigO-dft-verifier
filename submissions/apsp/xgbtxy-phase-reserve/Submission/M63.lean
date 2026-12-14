import Submission.M30
import Submission.M35
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M5
import Submission.M58
import Submission.M59
import Submission.M60
import Submission.M62
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter APSP.PriceCertificate

/-- One complete block-major low request schedule. Additional band slots
must be supplied explicitly, with an injective label for every actual call. -/
structure WitnessLowRequests (x : OracleInst) (hp : 0 < x.p) (Job : Type*) (slots : ℕ) where
  calls : Finset Job
  index : Job → ℕ
  threshold : Job → ℕ
  len : Job → ℕ → ℕ
  route : Job → Fin (walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)) × Fin x.n × Fin x.n × Fin slots
  routeInjective : Set.InjOn route (↑calls : Set Job)
  thresholdPos : ∀ j ∈ calls, 0 < threshold j
  thresholdHalf : ∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits
  thresholdRate : ∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
    (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)
  thresholdFits : ∀ j ∈ calls, threshold j ≤ Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits)
  order : ∀ j ∈ calls, ∀ i : Fin (threshold j), Fin (len j i.val) ≃
    SelectorLowDotJob (oracleUnitPackedLayout x (index j) hp).middleBits i.val

def WitnessLowRequests.fuel {x : OracleInst} {hp : 0 < x.p} {Job : Type*} {slots : ℕ}
    (schedule : WitnessLowRequests x hp Job slots) : ℕ :=
  ∑ j ∈ schedule.calls, selectorLowEntryTime
    (Fintype.card (LowRunSite (oracleUnitPackedLayout x (schedule.index j) hp).middleBits))
    (schedule.threshold j) (schedule.len j)

theorem WitnessLowRequests.card_le {x : OracleInst} {hp : 0 < x.p} {Job : Type*} {slots : ℕ}
    (schedule : WitnessLowRequests x hp Job slots) (hn : 1 ≤ x.n) :
    (schedule.calls.card : ℝ) ≤ (2*slots)*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  have hf := Finset.card_le_card_of_injOn schedule.route (fun _ _ => Finset.mem_univ _) schedule.routeInjective
  rw [Finset.card_univ] at hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hf
  calc
    _ ≤ ((walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n : ℕ) : ℝ)*slots := by
      have h : schedule.calls.card ≤ (walshNativeBlockCount x.n (fullFoldWitnessBlock x.n)*x.n*x.n)*slots := by
        simpa only [Nat.mul_assoc] using hf
      exact_mod_cast h
    _ ≤ (2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent))*slots :=
      mul_le_mul_of_nonneg_right (selectorWitnessBlockMajorRequests_le hn) (by positivity)
    _ = _ := by ring


/-- The certified list of good restrictions and the shared shift cover
used by one packed trial. -/
structure WitnessAxisTranslations (x : OracleInst) (hp : 0 < x.p) where
  index : ℕ
  cap : ℕ
  requestBits : ℕ
  good : Finset (WalshBandBlock (oracleUnitPackedLayout x index hp).middleBits
    (oracleUnitPackedLayout x index hp).outerBits)
  matrix : Matrix (Fin (oracleUnitPackedLayout x index hp).middleBits)
    (Fin ((oracleUnitPackedLayout x index hp).middleBits+(oracleUnitPackedLayout x index hp).outerBits)) (ZMod 2)
  certified : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex
    (oracleUnitPackedLayout x index hp).middleBits (oracleUnitPackedLayout x index hp).outerBits Q) matrix = true

def WitnessAxisTranslations.fuel {x : OracleInst} {hp : 0 < x.p} (t : WitnessAxisTranslations x hp) : ℕ :=
  let shifts := (walshTranslationList t.good t.matrix t.cap t.requestBits).length
  t.good.card^2*walshTwoAxisTranslationTime (oracleUnitPackedLayout x t.index hp).middleBits shifts shifts

/-- Size parameters for the executable sparse high router. Shared inverse
construction is accounted for separately from its per-incidence work. -/
structure WitnessSparseHighRoute where
  a : ℕ
  b : ℕ
  depth : ℕ
  occurrences : ℕ
  rows : ℕ
  tags : ℕ
  groups : ℕ
  levelsC : ℕ
  levelsL : ℕ
  levelsR : ℕ
  localRate : ℝ

def WitnessSparseHighRoute.fuel (r : WitnessSparseHighRoute) : ℕ :=
  selectorHighSparseTagRoutingFuel r.a r.b r.depth r.occurrences r.rows r.tags r.groups
    r.levelsC r.levelsL r.levelsR - selectorSharedTensorInverseTime r.a r.b r.depth

abbrev WitnessSparseHighRoute.Priced (r : WitnessSparseHighRoute) (n degree : ℕ) (C phase : ℝ) : Prop :=
  r.localRate ≤ savedHighSparseReadBudget ∧
  r.rows ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n ∧
  r.tags ≤ r.occurrences ∧ r.groups ≤ r.occurrences ∧
  r.levelsC+r.levelsL+r.levelsR ≤ degree*(Nat.log 2 n+1) ∧
  (r.occurrences : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase r.localRate)

theorem walshWitnessSparseHighRouteFuel_le (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : WitnessSparseHighRoute) (phase : ℝ),
      0 ≤ phase → r.Priced n degree C phase →
      (r.fuel : ℝ) ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  refine ⟨1425+266*C+(70*(degree : ℝ)+915)*C*(2/Real.log 2),by positivity,?_⟩
  filter_upwards [selectorHighSparseTagRoutingFuel_saved degree C hC] with n hf
  intro r phase hphase ⟨hRate,hRows,hTags,hGroups,hLevels,hOccurrences⟩
  have h := hf r.a r.b r.depth r.occurrences r.rows r.tags r.groups r.levelsC r.levelsL r.levelsR
    phase r.localRate hphase hRate hRows hTags hGroups hLevels hOccurrences
  rw [selectorHighSparseTagRoutingFuel_eq] at h
  unfold WitnessSparseHighRoute.fuel
  rw [selectorHighSparseTagRoutingFuel_eq]
  simp only [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.cast_add] at h ⊢
  linarith

/-- The quotient pass visits one physical row per scheduled
incidence/column assignment, with the size of the word machine allowed
to vary with the trial. -/
structure WitnessHighQuotientSchedule (r : WitnessSparseHighRoute) where
  wordWidth : ℕ
  total : ℕ
  columns : ℕ
  bits : ℕ
  jobs : ℕ → SelectorTileScheduledJob wordWidth
  assignment : SelectorScheduledRow (total := total) jobs → Fin r.occurrences × Fin columns
  injective : Function.Injective assignment
  quotientBits : ∀ j < total, (jobs j).d.bits ≤ bits

def WitnessHighQuotientSchedule.fuel {r : WitnessSparseHighRoute}
    (s : WitnessHighQuotientSchedule r) : ℕ :=
  ∑ j ∈ Finset.range s.total, (16*(s.jobs j).d.bits+52)*(s.jobs j).b.count

abbrev WitnessHighQuotientSchedule.Priced {r : WitnessSparseHighRoute}
    (s : WitnessHighQuotientSchedule r) (n degree : ℕ) (C phase : ℝ) : Prop :=
  s.bits ≤ degree*(Nat.log 2 n+1)^2 ∧
  ((r.occurrences*s.columns : ℕ) : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase r.localRate)

theorem walshWitnessSparseHighReadsFuel_le (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (r : WitnessSparseHighRoute)
      (s : WitnessHighQuotientSchedule r) (phase : ℝ),
      0 ≤ phase → r.Priced n degree C phase → s.Priced n degree C phase →
      ((r.fuel+s.fuel : ℕ) : ℝ) ≤ K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  obtain ⟨routeC,hRoute,hRouteFuel⟩ := walshWitnessSparseHighRouteFuel_le degree C hC
  let quotientC : ℝ := (16*(degree : ℝ)+52)*C*(2/Real.log 2)^2
  refine ⟨routeC+quotientC,add_nonneg hRoute (by unfold quotientC; positivity),?_⟩
  filter_upwards [hRouteFuel,selectorScheduledSquaredReadFuel_saved degree C hC] with n hroute hquot
  intro r s phase hphase hr ⟨hBits,hRows⟩
  have h := hquot s.wordWidth s.total r.occurrences s.columns s.bits s.jobs s.assignment
    phase r.localRate s.injective hphase hr.1 s.quotientBits hBits hRows
  simpa only [Nat.cast_add,WitnessHighQuotientSchedule.fuel,add_mul,quotientC,Nat.cast_sum] using
    add_le_add (hroute r phase hphase hr) h





/-- A polynomial-logarithmic family of weight tables and the LCM
normalizer fit together in the normalization allowance. -/
theorem walshWitnessLCMNormalizeWithWeightsFuel_le {Table : Type*} (degree : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (phase : ℝ) (H : ℕ) (tables : Finset Table)
        (order privateCount : Table → ℕ),
        x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
        tables.card ≤ (Nat.log 2 n+1)^degree →
        (∀ j ∈ tables, privateCount j ≤ 6*(Nat.log 2 n+1)) →
        ((walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
          ∑ j ∈ tables, walshRedistributionWeightSetupTime (order j) (privateCount j)
            (2^(10*privateCount j)) (walshRedistributionWeightBits (privateCount j)) : ℕ) : ℝ) ≤
          K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨K,hK,hNormal⟩ := walshWitnessLCMNormalizeFuel_le
  let C := 2/Real.log 2
  let δ : ℝ := 1/10^13
  have hC : 0 ≤ C := by unfold C; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop ((degree+3 : ℕ) : ℝ)
      (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K+686000*C^(degree+3),by positivity,?_⟩
  filter_upwards [hNormal,hLog,eventually_ge_atTop (2 : ℕ)] with n hNormal hLog hn
  intro x phase H tables order privateCount hx hs hH hCard hSize
  let L := Nat.log 2 n+1
  let rate : ℝ := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hL : (L : ℝ) ≤ C*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,C] at h ⊢
    exact h
  have hRate : δ ≤ rate := by
    dsimp [rate]
    simp only [savedFullFoldPhaseSavings]
    norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hSmall : (Real.log n)^(degree+3) ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa only [Real.rpow_natCast, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ n) δ)] using hLog
  have hSum :
      (∑ j ∈ tables, walshRedistributionWeightSetupTime (order j) (privateCount j)
        (2^(10*privateCount j)) (walshRedistributionWeightBits (privateCount j))) ≤
        686000*L^(degree+3) := calc
    _ ≤ ∑ _ ∈ tables, 686000*L^3 := by
      apply Finset.sum_le_sum
      intro j hj
      refine (walshRedistributionWeightSetupTime_poly _ _).trans ?_
      have hjL := hSize j hj
      change privateCount j ≤ 6*L at hjL
      have hl : 1 ≤ L := by simp [L]
      calc
        _ ≤ 2000*(7*L)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = 686000*L^3 := by ring
    _ = tables.card*(686000*L^3) := by simp
    _ ≤ L^degree*(686000*L^3) := Nat.mul_le_mul_right _ hCard
    _ = _ := by rw [pow_add]; ring
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hGrowth : (L : ℝ)^(degree+3) ≤ C^(degree+3)*(n : ℝ)^rate := calc
    _ ≤ (C*Real.log n)^(degree+3) := pow_le_pow_left₀ (by positivity) hL _
    _ = C^(degree+3)*(Real.log n)^(degree+3) := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hSmall.trans (Real.rpow_le_rpow_of_exponent_le hnR hRate)) (by positivity)
  push_cast
  rw [← Nat.cast_sum, add_mul]
  apply add_le_add (hNormal x phase H hx hs hH)
  exact (by exact_mod_cast hSum : _ ≤ 686000*(L : ℝ)^(degree+3)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hGrowth (by norm_num))

/-- Weight tables depend only on target order and private-site count.
Caching by this pair gives a polynomial-logarithmic inventory. -/
theorem walshRedistributionWeightInventory_card_le {n : ℕ} (hn : 2 ≤ n)
    (tables : Finset (ℕ × ℕ))
    (hTable : ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) :
    tables.card ≤ (Nat.log 2 n+1)^8 := by
  let L := Nat.log 2 n+1
  have hlog : 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by simpa using hn)
  have hL : 2 ≤ L := by dsimp [L]; omega
  have hSide : 6*L+1 ≤ L^4 := by
    have hCube : 7 ≤ L^3 := (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_left hL _)
    calc
      _ ≤ 7*L := by omega
      _ ≤ L^3*L := Nat.mul_le_mul_right _ hCube
      _ = _ := (pow_succ L 3).symm
  have hSubset : tables ⊆ Finset.range (6*L+1) ×ˢ Finset.range (6*L+1) := by
    intro j hj
    have h := hTable j hj
    change _ ∧ j.2 ≤ 6*L at h
    rw [Finset.mem_product,Finset.mem_range,Finset.mem_range]
    omega
  calc
    _ ≤ (Finset.range (6*L+1) ×ˢ Finset.range (6*L+1)).card := Finset.card_le_card hSubset
    _ = (6*L+1)*(6*L+1) := by simp
    _ ≤ L^4*L^4 := Nat.mul_le_mul hSide hSide
    _ = _ := (pow_add L 4 4).symm




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate Filter
open scoped Matrix

/-- The actual host chooses its prime floor using the input bit length.
Its accumulated modulus fits the geometry assumptions of the packed oracle. -/
theorem walshHostTrialModulus_bounds (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) {ε : ℝ}
    (hε : 0 < ε) (hεsmall : ε ≤ 1/2) :
    ∀ᶠ n : ℕ in atTop, ∀ U, 1 ≤ U → 3*U ≤ n^degree →
      let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U)
        (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds)
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (n : ℝ)^phase ≤ factors.prod ∧ (factors.prod : ℝ) ≤ (n : ℝ)^(phase+ε) ∧
          factors.prod ≤ n := by
  filter_upwards [fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation hε,
    eventually_ge_atTop (1 : ℕ)] with n hPhase hn
  intro U hU hDegree floor factors hLen hPool phase
  obtain ⟨hLo,hHi⟩ := hPhase (3*U) hDegree (by omega) factors hLen hPool
  refine ⟨hLo,hHi,?_⟩
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    unfold phase
    calc
      _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hLen)
          (by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
      _ = _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hExp : phase+ε ≤ 1 := by norm_num [fullFoldWitnessBlockExponent] at hPhaseMax; linarith
  have h := hHi.trans (Real.rpow_le_rpow_of_exponent_le hnR hExp)
  rw [Real.rpow_one] at h
  exact_mod_cast h

/-- Translation tables for an actual host trial fit the saved encoder
allowance uniformly over polynomially bounded input weights. -/
theorem walshHostAxisTranslationsFuel_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ) (tables : WitnessAxisTranslations x hp),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ fullFoldWitnessBlock n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
            fullFoldWitnessPrimeRounds))) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (tables.fuel : ℝ) ≤ K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  let ε : ℝ := 1/1000
  let D : ℝ := (2/Real.log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 2 (show 0 < ε by norm_num [ε])).eventuallyLE
  refine ⟨69120000*D,by positivity,?_⟩
  filter_upwards [walshHostTrialModulus_bounds threshold inflation degree hThreshold hInflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε]),
    hLog,eventually_ge_atTop (2 : ℕ)] with n hMod hLog hn
  intro x hp factors tables hx hU hDegree hs hBlock hProd hLen hPool phase
  obtain ⟨_,hModPow,hModN⟩ := hMod x.U hU hDegree factors hLen hPool
  have hnX : 0 < x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hSize := fullFoldWitnessBlock_bounds (show 1 ≤ n by omega)
  have hsN : x.s ≤ x.n := by rw [hx]; exact hBlock.trans hSize.2.2.2
  have hpN : x.p ≤ x.n^2 := by
    rw [hx]
    exact hProd.trans (hModN.trans (by nlinarith))
  have hNative := walshUnitAllAxisTranslationsTime_le (index := tables.index) hp hnX hs hsN hpN
    tables.good tables.matrix tables.cap tables.requestBits tables.certified
  change tables.fuel ≤ _ at hNative
  have hP : (x.p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    (by exact_mod_cast hProd : (x.p : ℝ) ≤ factors.prod).trans hModPow
  have hS : (x.s : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hBlock : (x.s : ℝ) ≤ fullFoldWitnessBlock n).trans hSize.2.1
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num at h ⊢
    exact h
  have hLog' : (Real.log n)^2 ≤ (n : ℝ)^ε := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hPos.le ε)] using hLog
  have hLsq : (Nat.log 2 n+1 : ℝ)^2 ≤ D*(n : ℝ)^ε := calc
    _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hL _
    _ = D*(Real.log n)^2 := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLog' hD
  have hEta : (0 : ℝ) ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPhase0 : 0 ≤ phase := mul_nonneg hEta (by positivity)
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    have h := mul_le_mul_of_nonneg_left (show (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds by
      exact_mod_cast hLen) hEta
    norm_num [phase,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    exact h
  rw [hx] at hNative
  calc
    _ ≤ 17280000*(n : ℝ)^2*(x.s : ℝ)^2*(x.p : ℝ)^3*(Nat.log 2 n+1 : ℝ)^2 := by
      exact_mod_cast hNative
    _ ≤ 17280000*(n : ℝ)^2*(2*(n : ℝ)^fullFoldWitnessBlockExponent)^2*
          ((n : ℝ)^(phase+ε))^3*(D*(n : ℝ)^ε) := by gcongr
    _ = 69120000*D*(n : ℝ)^(2+2*fullFoldWitnessBlockExponent+3*phase+4*ε) := by
      have hExp : (2+2*fullFoldWitnessBlockExponent+3*phase+4*ε : ℝ) =
          2+fullFoldWitnessBlockExponent*2+(phase+ε)*3+ε := by ring
      have hR : (n : ℝ)^(2+2*fullFoldWitnessBlockExponent+3*phase+4*ε) =
          (n : ℝ)^2*((n : ℝ)^fullFoldWitnessBlockExponent)^2*((n : ℝ)^(phase+ε))^3*(n : ℝ)^ε := by
        rw [hExp,Real.rpow_add hPos,Real.rpow_add hPos,Real.rpow_add hPos,Real.rpow_two]
        rw [← Real.rpow_mul_natCast hPos.le fullFoldWitnessBlockExponent 2,
          ← Real.rpow_mul_natCast hPos.le (phase+ε) 3]
        norm_num
      rw [hR,mul_pow]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) (by positivity)
      have h := walshAllAxisTranslationRate_le_saved phase hPhase0 hPhaseMax
      linarith [show 4*ε ≤ (1:ℝ)/100 by norm_num [ε]]

theorem selectorLowChannels_of_phase {x : OracleInst} {index threshold : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (A phase : ℝ) (hA : 0 ≤ A) (hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (ht : 0 < threshold) (hhalf : threshold-1 ≤ (oracleUnitPackedLayout x index hp).middleBits)
    (hratio : ((threshold-1 : ℕ) : ℝ)/(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ) ≤
      (8024864471460624/10^17 : ℝ)) :
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    ((lowRunChannels (oracleUnitPackedLayout x index hp).middleBits threshold).card : ℝ) ≤
      (threshold : ℝ)*(8*A)^ψ*(x.n : ℝ)^((fullFoldWitnessBlockExponent+phase)*ψ) := by
  intro ψ
  let M := (oracleUnitPackedLayout x index hp).middleBits
  have hψ : 0 ≤ ψ := by
    unfold ψ binomialEntropy
    simp only [div_one, one_mul]
    apply div_nonneg _ (Real.log_nonneg (by norm_num))
    have he := Real.binEntropy_nonneg (p := (8024864471460624/10^17 : ℝ)) (by norm_num) (by norm_num)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      neg_mul, sub_eq_add_neg] using he
  have hnR : (0 : ℝ) < x.n := by exact_mod_cast (show 0 < x.n by omega)
  have hsR : (x.s : ℝ) ≤ 2*(x.n : ℝ)^fullFoldWitnessBlockExponent :=
    (by exact_mod_cast hblock : (x.s : ℝ) ≤ fullFoldWitnessBlock x.n).trans (fullFoldWitnessBlock_bounds hn).2.1
  have hpad := (oracleUnitPackedLayout_volume (index := index) (by omega) hs hp).2
  change 2^M*2^M < 4*x.s*x.p at hpad
  have hvolume : (2 : ℝ)^(2*M : ℕ) ≤ (8*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase) := by
    calc
      _ = (2 : ℝ)^M*(2 : ℝ)^M := by rw [two_mul, pow_add]
      _ ≤ 4*(x.s : ℝ)*x.p := by exact_mod_cast hpad.le
      _ ≤ 4*(2*(x.n : ℝ)^fullFoldWitnessBlockExponent)*(A*(x.n : ℝ)^phase) := by gcongr
      _ = _ := by rw [Real.rpow_add hnR]; ring
  calc
    _ ≤ (threshold : ℝ)*((2 : ℝ)^(2*M : ℕ))^ψ :=
      selectorLowChannels_le_entropyRate M threshold _ ht hhalf (by norm_num) hratio
    _ ≤ (threshold : ℝ)*((8*A)*(x.n : ℝ)^(fullFoldWitnessBlockExponent+phase))^ψ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hvolume hψ) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_mul hnR.le, mul_assoc]

theorem selectorLowScheduleCount_of_phase {Job : Type*} {x : OracleInst}
    (hp : 0 < x.p) (hn : 2 ≤ x.n) (hs : 0 < x.s) (hblock : x.s ≤ fullFoldWitnessBlock x.n)
    (hpn : x.p ≤ x.n^2) (A phase : ℝ) (hA : 0 ≤ A)
    (hpR : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (calls : Finset Job) (index threshold : Job → ℕ) (C baseRate : ℝ)
    (hcount : (calls.card : ℝ) ≤ C*(x.n : ℝ)^baseRate)
    (ht : ∀ j ∈ calls, 0 < threshold j)
    (hhalf : ∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits)
    (hratio : ∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
      (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)) :
    let ψ := binomialEntropy 1 (8024864471460624/10^17)
    (∑ j ∈ calls, ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ)) ≤
      (C*(14*(2/Real.log 2))*(8*A)^ψ)*(x.n : ℝ)^(baseRate+(fullFoldWitnessBlockExponent+phase)*ψ)*Real.log x.n := by
  intro ψ
  let L := Nat.log 2 x.n+1
  let exponent := (fullFoldWitnessBlockExponent+phase)*ψ
  let D := (14*(2/Real.log 2))*(8*A)^ψ
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < x.n := zero_lt_one.trans_le hnR
  have hsn : x.s ≤ x.n := hblock.trans (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log x.n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show x.n ≤ x.n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hterm (j : Job) (hj : j ∈ calls) :
      ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ) ≤
        D*(x.n : ℝ)^exponent*Real.log x.n := by
    let M := (oracleUnitPackedLayout x (index j) hp).middleBits
    let c := (lowRunChannels M (threshold j)).card
    have hc : 1 ≤ c := by
      apply Finset.one_le_card.mpr
      exact ⟨∅, by simp [lowRunChannels, ht j hj]⟩
    have hM : M ≤ 3*L := (walshUnitLocatorDim_le (index := index j) hp (by omega) hsn hpn).1
    have htL : threshold j ≤ 7*L := by
      have hf : threshold j-1 ≤ M := hhalf j hj
      have hL : 1 ≤ L := by unfold L; omega
      omega
    have htR : (threshold j : ℝ) ≤ 7*(L : ℝ) := by exact_mod_cast htL
    have hrate : (c : ℝ) ≤ (threshold j : ℝ)*(8*A)^ψ*(x.n : ℝ)^exponent :=
      selectorLowChannels_of_phase hp hn1 hs hblock A phase hA hpR
        (ht j hj) (hhalf j hj) (hratio j hj)
    have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
    change (c : ℝ)+1 ≤ _
    calc
      _ ≤ 2*(c : ℝ) := by linarith
      _ ≤ 2*((threshold j : ℝ)*(8*A)^ψ*(x.n : ℝ)^exponent) := by gcongr
      _ ≤ 2*(7*(2/Real.log 2*Real.log x.n)*(8*A)^ψ*(x.n : ℝ)^exponent) := by gcongr; exact htR.trans (by gcongr)
      _ = _ := by unfold D; ring
  calc
    _ ≤ ∑ _j ∈ calls, D*(x.n : ℝ)^exponent*Real.log x.n := Finset.sum_le_sum hterm
    _ = (calls.card : ℝ)*(D*(x.n : ℝ)^exponent*Real.log x.n) := by simp
    _ ≤ (C*(x.n : ℝ)^baseRate)*(D*(x.n : ℝ)^exponent*Real.log x.n) := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = _ := by rw [Real.rpow_add hn0]; unfold D exponent; ring

theorem selectorHostLowEntryFuel_le {Job : Type*} (thresholdGuard inflation degree : ℕ)
    (hcut : 2 ≤ thresholdGuard) (hinflation : 1 ≤ inflation) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ fullFoldWitnessBlock n → x.p ≤ factors.prod →
        factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard thresholdGuard inflation (3*x.U) (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
        ∀ (calls : Finset Job) (index threshold : Job → ℕ) (len : Job → ℕ → ℕ),
          (∀ j ∈ calls, 0 < threshold j) →
          (∀ j ∈ calls, threshold j-1 ≤ (oracleUnitPackedLayout x (index j) hp).middleBits) →
          (∀ j ∈ calls, ((threshold j-1 : ℕ) : ℝ)/
            (2*(oracleUnitPackedLayout x (index j) hp).middleBits : ℕ) ≤ (8024864471460624/10^17 : ℝ)) →
          (∀ j ∈ calls, threshold j ≤ Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits)) →
          (∀ j ∈ calls, ∀ i : Fin (threshold j), Fin (len j i.val) ≃
            SelectorLowDotJob (oracleUnitPackedLayout x (index j) hp).middleBits i.val) →
          let b := fullFoldWitnessBlockExponent
          let η := b/fullFoldWitnessPrimeRounds
          let phase := η*(factors.length : ℝ)
          (calls.card : ℝ) ≤ C*(n : ℝ)^(3-b) →
          (∑ j ∈ calls, (selectorLowEntryTime
            (Fintype.card (LowRunSite (oracleUnitPackedLayout x (index j) hp).middleBits))
            (threshold j) (len j) : ℝ)) ≤
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) := by
  let ε : ℝ := 1/10^14
  let δ : ℝ := 1/10^13
  let ψ := binomialEntropy 1 (8024864471460624/10^17)
  let C' := C*(14*(2/Real.log 2))*(8 : ℝ)^ψ
  let K := C'*(137200*(2/Real.log 2)^3)
  have hC' : 0 ≤ C' := by unfold C'; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  have hδ2 : 0 < δ/2 := half_pos (by norm_num [δ])
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ2).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  have hHost := walshHostTrialModulus_bounds thresholdGuard inflation degree hcut hinflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε])
  refine ⟨K,hK,?_⟩
  filter_upwards [hlogNat,hHost,eventually_ge_atTop (2 : ℕ),
    selectorLowEntryScheduleFuel_le (Job := Job) C' (δ/2) hC' hδ2] with n hnLog hHost hn hfuel
  intro x hp factors hx hU hDegree hs hblock hmodulus hlen hpool calls index threshold len ht hhalf hratio hc horder b η phase hcount
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnLog' : Real.log n ≤ (n : ℝ)^(δ/2) :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn0.le _)] using hnLog)
  obtain ⟨_,hModPow,hModN⟩ := hHost x.U hU hDegree factors hlen hpool
  have hpn : x.p ≤ n^2 := hmodulus.trans (hModN.trans (by nlinarith))
  have hpR : (x.p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    (by exact_mod_cast hmodulus : (x.p : ℝ) ≤ factors.prod).trans hModPow
  have hphase0 : 0 ≤ phase := by unfold phase η b fullFoldWitnessBlockExponent; positivity
  let rate := (3-b)+(b+phase+ε)*ψ
  have hrows := selectorLowScheduleCount_of_phase hp (by omega) hs (by simpa only [hx] using hblock)
    (by simpa only [hx] using hpn) 1 (phase+ε) (by norm_num)
    (by rw [hx,one_mul]; exact hpR) calls index threshold C (3-b)
    (by simpa only [hx] using hcount) ht hhalf hratio
  dsimp only at hrows
  rw [hx] at hrows
  simp only [mul_one, ← add_assoc] at hrows
  have hrows' : (∑ j ∈ calls,
       ((lowRunChannels (oracleUnitPackedLayout x (index j) hp).middleBits (threshold j)).card+1 : ℝ)) ≤
      C'*(n : ℝ)^(rate+δ/2) := by
    change _ ≤ C'*(n : ℝ)^rate*Real.log n at hrows
    calc
      _ ≤ C'*(n : ℝ)^rate*Real.log n := hrows
      _ ≤ C'*(n : ℝ)^rate*(n : ℝ)^(δ/2) := mul_le_mul_of_nonneg_left hnLog' (by positivity)
      _ = _ := by
        rw [show (n : ℝ)^(rate+δ/2) = (n : ℝ)^rate*(n : ℝ)^(δ/2) from Real.rpow_add hn0 _ _]
        ring
  have hsn := hblock.trans (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hrun := hfuel calls (fun j => (oracleUnitPackedLayout x (index j) hp).middleBits) threshold len
    (rate+δ/2) (fun j _ => by
      have hd := (walshUnitLocatorDim_le (index := index j) hp (by omega) (by simpa only [hx] using hsn)
        (by simpa only [hx] using hpn)).1
      simpa only [hx] using hd) hc horder hrows'
  refine hrun.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hK)
  have hrate := selectorLowChannelRate_le_saved phase 0 hphase0
  have hψ : ψ ≤ 1 := by
    unfold ψ binomialEntropy
    simp only [div_one, one_mul]
    apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).2
    simpa only [one_mul, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      neg_mul, sub_eq_add_neg] using (Real.binEntropy_le_log_two (p := (8024864471460624/10^17 : ℝ)))
  have hεψ : ε*ψ ≤ ε := by nlinarith [show 0 ≤ ε by norm_num [ε]]
  dsimp [rate]
  rw [show (b+phase+ε)*ψ = (b+phase)*ψ+ε*ψ by ring]
  have hη : η+δ+ε ≤ (1 : ℝ)/(2*10^12) := by
    norm_num [η,b,δ,ε,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  simp only [sub_zero] at hrate
  change 3-b+(b+phase)*ψ ≤ 3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩ at hrate
  change 3-b+((b+phase)*ψ+ε*ψ)+δ/2+δ/2 ≤
    3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)
  have hExtra : ε*ψ+δ ≤ -η+1/(2*10^12) := calc
    _ ≤ ε+δ := add_le_add hεψ le_rfl
    _ = η+δ+ε-η := by ring
    _ ≤ 1/(2*10^12)-η := sub_le_sub_right hη η
    _ = _ := by ring
  calc
    _ = (3-b+(b+phase)*ψ)+(ε*ψ+δ) := by ring
    _ ≤ _ := (add_le_add hrate hExtra).trans_eq (by ring)

/-- The raw cached encoder fits term seven for the native host's
input-dependent prime floors. -/
theorem walshHostRawPackedTrialTablesFuel_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ),
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s ≤ n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n)
            fullFoldWitnessPrimeRounds))) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (walshRawPackedTrialTablesTime x hp : ℝ) ≤ K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  let ε : ℝ := 1/1000
  obtain ⟨K,N,hK,hBatch⟩ := oracleWalshNativeLeftBatchFuel_of_volume 2 (by norm_num)
  obtain ⟨B,hB,hCache⟩ := walshTrialCacheTime_polynomial_weights 1 degree (by norm_num) (by positivity)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop N)
  refine ⟨10*K+B+2410,by positivity,?_⟩
  filter_upwards [walshHostTrialModulus_bounds threshold inflation degree hThreshold hInflation
    (show 0 < ε by norm_num [ε]) (show ε ≤ 1/2 by norm_num [ε]),
    hLarge,eventually_ge_atTop (1 : ℕ)] with n hMod hLarge hn
  intro x hp factors hx hU hDegree hs hsN hProd hLen hPool phase
  obtain ⟨_,hModP,hModN⟩ := hMod x.U hU hDegree factors hLen hPool
  have hN : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hPos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hpN : x.p ≤ n := hProd.trans hModN
  let layout := oracleUnitPackedLayout x 0 hp
  let bits := layout.outerBits
  let rate := 3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  have hEta : (0 : ℝ) ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPhase0 : 0 ≤ phase := mul_nonneg hEta (by positivity)
  have hPhaseMax : phase ≤ fullFoldWitnessBlockExponent := by
    have h := mul_le_mul_of_nonneg_left
      (show (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds by exact_mod_cast hLen) hEta
    norm_num [phase,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    exact h
  have hPsmall : (x.p : ℝ) ≤ (n : ℝ)^(1/20 : ℝ) := calc
    _ ≤ (factors.prod : ℝ) := by exact_mod_cast hProd
    _ ≤ (n : ℝ)^(phase+ε) := hModP
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hnR
      norm_num [fullFoldWitnessBlockExponent] at hPhaseMax
      unfold ε
      linarith
  have hSide : layout.side ≤ x.p := (oracleUnitSide_bounds hp).2.1
  have hOuter := layout.outerFits
  change x.n*layout.side ≤ 2^bits at hOuter
  have hRow : x.n ≤ 2^bits := (Nat.le_mul_of_pos_right _ layout.sidePos).trans hOuter
  have hSideFits : layout.side ≤ 2^bits :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < x.n)).trans hOuter
  have hSquare : x.p ≤ 2^(2*bits) := by
    rw [two_mul,pow_add]
    exact layout.squareFits.trans (Nat.mul_le_mul hSideFits hSideFits)
  have hPad := (oracleUnitPackedLayout_volume (x := x) (index := 0) (by omega) hs hp).1.le
  change 2^bits ≤ 2*x.n*layout.side at hPad
  have hVolN : x.n*x.p*2^bits ≤ 2*n^2*x.p^2 := calc
    _ ≤ x.n*x.p*(2*x.n*x.p) := Nat.mul_le_mul_left _ (hPad.trans (Nat.mul_le_mul_left _ hSide))
    _ = _ := by rw [hx]; ring
  have hVol : ((x.n*x.p*2^bits : ℕ) : ℝ) ≤ 2*(n : ℝ)^(21/10 : ℝ) := calc
    _ ≤ 2*(n : ℝ)^2*(x.p : ℝ)^2 := by exact_mod_cast hVolN
    _ ≤ 2*(n : ℝ)^2*((n : ℝ)^(1/20 : ℝ))^2 := by gcongr
    _ = _ := by
      rw [← Real.rpow_natCast ((n : ℝ)^(1/20 : ℝ)) 2, ← Real.rpow_mul hPos.le,
        ← Real.rpow_natCast (n : ℝ) 2,mul_assoc,← Real.rpow_add hPos]
      norm_num
  have hLeft := hBatch x.n x.p bits phase hN hp (by simpa only [hx] using hLarge) hPhase0 hRow
    (by simpa only [hx] using hVol)
  change (walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) ≤ _ at hLeft
  rw [hx] at hLeft
  have hRight : (walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ) ≤ 4*K*(n : ℝ)^rate := by
    have h := oracleWalshRightBatchTime_le_left (jobs := x.n*x.p) hRow hSquare
    exact (by exact_mod_cast h : _ ≤ 4*(walshLeftBatchTime (x.n*x.p) x.n bits : ℝ)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa only [hx] using hLeft) (by norm_num))
  have hRate : (21/10 : ℝ) ≤ rate := by
    have h := savedHighEncoder_volumeExponent hPhase0
    unfold rate
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at h ⊢
    linarith only [h]
  have hNpow : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hnR (by norm_num at hRate ⊢; linarith)
  have hNpow1 : (n : ℝ) ≤ (n : ℝ)^rate :=
    (le_self_pow₀ hnR (by decide : 2 ≠ 0)).trans hNpow
  have hDesc : ((x.n*x.p : ℕ) : ℝ) ≤ (n : ℝ)^rate := by
    have h : x.n*x.p ≤ n^2 := by rw [hx,pow_two]; gcongr
    exact (by exact_mod_cast h : _ ≤ (n : ℝ)^2).trans hNpow
  have hInv := walshNativeInverseSetupTime_le hp
  have hInvR :
      ((powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65 : ℕ) : ℝ) ≤
      400*(n : ℝ)^rate := by
    have h : 400*x.p^2 ≤ 400*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpN _)
    exact (by exact_mod_cast hInv.trans h : _ ≤ 400*(n : ℝ)^2).trans
      (mul_le_mul_of_nonneg_left hNpow (by norm_num))
  have hNative := walshNativeFixedTrialEncoderFuel_le x (by omega) hs hp
  have hNativeR : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤ (10*K+1110)*(n : ℝ)^rate := by
    have h : (walshNativeFixedTrialEncoderFuel x hp : ℝ) ≤
        2*(walshLeftBatchTime (x.n*x.p) x.n bits : ℝ)+
        2*(walshRightBatchTime (x.n*x.p) x.n x.p bits : ℝ)+710*((x.n*x.p : ℕ) : ℝ)+
        ((powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65 : ℕ) : ℝ) := by
      exact_mod_cast hNative
    have hl : (walshLeftBatchTime (x.n*x.p) x.n bits : ℝ) ≤ K*(n : ℝ)^rate := by
      simpa only [hx] using hLeft
    linarith only [h,hl,hRight,hDesc,hInvR]
  have hWeight : ((x.U+1 : ℕ) : ℝ) ≤ 1*(n : ℝ)^(degree : ℝ) := by
    rw [Real.rpow_natCast,one_mul]
    exact_mod_cast (show x.U+1 ≤ n^degree by omega)
  have hCacheR := hCache n x.U hn hWeight
  have hCacheRate := hCacheR.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) hB)
  have hPgeom : x.p ≤ x.n^2 := by rw [hx]; nlinarith
  have hRaw := walshRawPackedTrialTablesTime_le x hp (by omega) hs (by omega) hPgeom
  unfold walshCachedTrialTablesTime at hRaw
  have hRawR : (walshRawPackedTrialTablesTime x hp : ℝ) ≤
      ((walshTrialCacheTime n x.U+40 : ℕ) : ℝ)+(walshNativeFixedTrialEncoderFuel x hp : ℝ)+
        100+1200*(n : ℝ) := by
    rw [hx] at hRaw
    push_cast at hRaw ⊢
    exact_mod_cast (show walshRawPackedTrialTablesTime x hp ≤
      (walshTrialCacheTime n x.U+40)+walshNativeFixedTrialEncoderFuel x hp+100+1200*n by omega)
  have hOne : (1 : ℝ) ≤ (n : ℝ)^rate := hnR.trans hNpow1
  change _ ≤ (10*K+B+2410)*(n : ℝ)^rate
  linarith only [hRawR,hNativeR,hCacheRate,hOne,hNpow1]

/-- Sum the oracle's eleven operations at each input-dependent host phase. -/
theorem walshHostLCMWeightedOracleWork_le {Job : Type*} (slots threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation)
    (otherC routeC : ℝ) (hRouteC : 0 ≤ routeC) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (x : OracleInst) (hp : 0 < x.p) (factors : List ℕ)
        (low : WitnessLowRequests x hp Job slots) (translations : WitnessAxisTranslations x hp)
        (routing : WitnessSparseHighRoute) (quotients : WitnessHighQuotientSchedule routing)
        (H : ℕ) (tables : Finset (ℕ × ℕ)),
        (∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)) →
        x.n = n → 1 ≤ x.U → 3*x.U ≤ n^degree → 0 < x.s → x.s = fullFoldWitnessBlock n →
        x.p ≤ factors.prod → factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList
          (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*x.U) (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds))) →
        H ≤ 6*(Nat.log 2 n+1) →
        let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
        let phase := η*(factors.length : ℝ)
        routing.Priced n degree routeC phase → quotients.Priced n degree routeC phase →
        ∀ (other : Fin (savedFullFoldPhaseSavings phase).length → ℝ),
          (∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 → other term ≤ otherC *
            (n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12))) →
          (∑ term, if term.val = 2 then ((walshNormalizeLCMTime x.len x.s H
              (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
              ∑ j ∈ tables, walshRedistributionWeightSetupTime j.1 j.2
                (2^(10*j.2)) (walshRedistributionWeightBits j.2) : ℕ) : ℝ)
            else if term.val = 5 then other term + ((routing.fuel+quotients.fuel : ℕ) : ℝ)
            else if term.val = 7 then ((walshRawPackedTrialTablesTime x hp + translations.fuel : ℕ) : ℝ)
            else if term.val = 8 then (low.fuel : ℝ) else other term) ≤
          ∑ term : Fin (savedFullFoldPhaseSavings phase).length,
            K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get term-η+1/(2*10^12)) := by
  obtain ⟨Kenc,hEnc,hEncoder⟩ := walshHostRawPackedTrialTablesFuel_le threshold inflation degree hThreshold hInflation
  obtain ⟨Ktrans,hTrans,hTranslation⟩ := walshHostAxisTranslationsFuel_le threshold inflation degree hThreshold hInflation
  obtain ⟨Klow,hLow,hLowFuel⟩ := selectorHostLowEntryFuel_le (Job := Job)
    threshold inflation degree hThreshold hInflation (2*slots) (by positivity)
  obtain ⟨Knorm,hNorm,hNormalize⟩ := walshWitnessLCMNormalizeWithWeightsFuel_le (Table := ℕ × ℕ) 8
  obtain ⟨Kroute,hRoute,hRouting⟩ := walshWitnessSparseHighReadsFuel_le degree routeC hRouteC
  let K := max (Kenc+Ktrans) (max Klow (max Knorm (otherC+Kroute)))
  have hK : 0 ≤ K := (add_nonneg hEnc hTrans).trans (le_max_left ..)
  have hKenc : Kenc+Ktrans ≤ K := le_max_left ..
  have hKlow : Klow ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hKnorm : Knorm ≤ K := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hKroute : otherC+Kroute ≤ K :=
    (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hKother : otherC ≤ K := (le_add_of_nonneg_right hRoute).trans hKroute
  refine ⟨K,hK,?_⟩
  filter_upwards [hEncoder,hTranslation,hLowFuel,hNormalize,hRouting,eventually_ge_atTop (2 : ℕ)] with
    n hEncoder hTranslation hLowFuel hNormalize hRouting hn
  intro x hp factors low translations routing quotients H tables hTables hx hU hDegree hs hBlock hProd
    hLen hPool hH η phase hPricedRoute hPricedQuot other hOther
  have hnX : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsN : x.s ≤ n := hBlock.le.trans (fullFoldWitnessBlock_bounds (by omega : 1 ≤ n)).2.2.2
  have hη : 0 ≤ η := by dsimp [η]; norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hphase : 0 ≤ phase := mul_nonneg hη (by positivity)
  apply Finset.sum_le_sum
  intro term _
  by_cases h2 : term.val = 2
  · have he : term = ⟨2, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h2
    subst term
    simp only [if_pos h2]
    exact (hNormalize x phase H tables Prod.fst Prod.snd hx hBlock hH
      (walshRedistributionWeightInventory_card_le hn tables hTables) (fun j hj => (hTables j hj).2)).trans
      (mul_le_mul_of_nonneg_right hKnorm (by positivity))
  · by_cases h5 : term.val = 5
    · have he : term = ⟨5, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h5
      subst term
      simp only [if_neg h2,if_pos h5]
      have h := hRouting routing quotients phase hphase hPricedRoute hPricedQuot
      have h' : (((routing.fuel+quotients.fuel : ℕ)) : ℝ) ≤ Kroute*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨5, by simp [savedFullFoldPhaseSavings]⟩-η+1/(2*10^12)) := by
        refine h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hRoute)
        unfold savedHighSparsePerTrialReadExponent η
        linarith
      have hRest := hOther ⟨5, by simp [savedFullFoldPhaseSavings]⟩ h2
        (by change (5 : ℕ) ≠ 7; decide) (by change (5 : ℕ) ≠ 8; decide)
      exact (add_le_add hRest h').trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hKroute (by positivity))
    · by_cases h7 : term.val = 7
      · have he : term = ⟨7, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h7
        subst term
        simp only [if_neg h2,if_neg h5,if_pos h7,Nat.cast_add]
        have hE := hEncoder x hp factors hx hU hDegree hs hsN hProd hLen hPool
        have hT := hTranslation x hp factors translations hx hU hDegree hs hBlock.le hProd hLen hPool
        change (walshRawPackedTrialTablesTime x hp : ℝ) ≤ Kenc*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-η) at hE
        change (translations.fuel : ℝ) ≤ Ktrans*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-η) at hT
        refine (add_le_add hE hT).trans ?_
        rw [← add_mul]
        exact mul_le_mul hKenc (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
          (by positivity) hK
      · by_cases h8 : term.val = 8
        · have he : term = ⟨8, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h8
          subst term
          simp only [if_neg h2,if_neg h5,if_neg h7,if_pos h8]
          have hCount := low.card_le hnX
          rw [hx] at hCount
          have h := hLowFuel x hp factors hx hU hDegree hs hBlock.le hProd hLen hPool
            low.calls low.index low.threshold low.len low.thresholdPos low.thresholdHalf
            low.thresholdRate low.thresholdFits low.order hCount
          rw [WitnessLowRequests.fuel,Nat.cast_sum]
          exact h.trans (mul_le_mul_of_nonneg_right hKlow (by positivity))
        · simp only [if_neg h2,if_neg h5,if_neg h7,if_neg h8]
          exact (hOther term h2 h7 h8).trans (mul_le_mul_of_nonneg_right hKother (by positivity))

/-- Sizes, schedules and charges for the concrete invocation consumed by
the host reduction. The larger operations enter through their own cost
entries in the phase ledger. -/
structure WalshHostOracleWork (Job : Type*) (degree slots n U : ℕ)
    (factors : List ℕ) (otherC routeC : ℝ) where
  x : OracleInst
  size_eq : x.n = n
  weight_eq : x.U = U
  block_pos : 0 < x.s
  block_eq : x.s = fullFoldWitnessBlock n
  modulus_eq : x.p = factors.prod
  modulus_pos : 0 < x.p
  low : WitnessLowRequests x modulus_pos Job slots
  translations : WitnessAxisTranslations x modulus_pos
  routing : WitnessSparseHighRoute
  quotients : WitnessHighQuotientSchedule routing
  privateCount : ℕ
  private_le : privateCount ≤ 6*(Nat.log 2 n+1)
  tables : Finset (ℕ × ℕ)
  table_bounds : ∀ j ∈ tables, j.1 ≤ j.2 ∧ j.2 ≤ 6*(Nat.log 2 n+1)
  route_priced : routing.Priced n degree routeC
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))
  quotients_priced : quotients.Priced n degree routeC
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))
  other : Fin (savedFullFoldPhaseSavings
    (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).length → ℕ
  other_priced : ∀ term, term.val ≠ 2 → term.val ≠ 7 → term.val ≠ 8 →
    (other term : ℝ) ≤ otherC*(n : ℝ)^(3-(savedFullFoldPhaseSavings
      (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))).get term-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12))

noncomputable def WalshHostOracleWork.fuel {Job : Type*} {degree slots n U : ℕ}
    {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) : ℕ :=
  ∑ term, if term.val = 2 then walshNormalizeLCMTime work.x.len work.x.s work.privateCount
      (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) +
        ∑ j ∈ work.tables, walshRedistributionWeightSetupTime j.1 j.2
          (2^(10*j.2)) (walshRedistributionWeightBits j.2)
    else if term.val = 5 then work.other term+(work.routing.fuel+work.quotients.fuel)
    else if term.val = 7 then walshRawPackedTrialTablesTime work.x work.modulus_pos+work.translations.fuel
    else if term.val = 8 then work.low.fuel else work.other term

/-- Uniform work certificates for the host calls dispatched to a
particular evaluator. -/
def WalshHostWorkBound (Job : Type*) (time : List ℕ → ℕ) (runModulus : ℕ → Prop) : Prop :=
  ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots : ℕ) (otherC routeC : ℝ), 0 ≤ routeC ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
          runModulus factors.prod →
          ∃ work : WalshHostOracleWork Job degree slots n U factors otherC routeC,
            time [n,U,s,factors.prod] ≤ work.fuel

/-- Add a fixed per-call cost to the ordinary phase-3 ledger entry. The
phase-3 exponent is uniformly positive throughout the prime schedule, so
the extra constant is paid by increasing the common coefficient. -/
noncomputable def WalshHostOracleWork.addPhaseThreeCost {Job : Type*} {degree slots n U : ℕ}
    {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) (cost : ℕ)
    (hLen : factors.length ≤ fullFoldWitnessPrimeRounds) (hN : 1 ≤ n) :
    WalshHostOracleWork Job degree slots n U factors (otherC + cost) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then work.other term + cost else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hRate : 0 ≤ 3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hN
    have hPow : 1 ≤ (n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
      Real.one_le_rpow hn hRate
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hCost : (cost : ℝ) ≤ (cost : ℝ)*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
        calc
          (cost : ℝ) = (cost : ℝ)*1 := by ring
          _ ≤ (cost : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
            mul_le_mul_of_nonneg_left hPow (by positivity)
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCost
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))

/-- Charge a linear-in-input-size pass to phase ledger entry 3. This is
the rate needed by workspace initialization and other per-vertex passes. -/
noncomputable def WalshHostOracleWork.addPhaseThreeLinearCost {Job : Type*}
    {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (coefficient : ℕ) (hLen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hN : 1 ≤ n) : WalshHostOracleWork Job degree slots n U factors
      (otherC + coefficient) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then work.other term + coefficient*n else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hRate : 1 ≤ 3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hN
    have hPow : (n : ℝ) ≤ (n : ℝ)^
        (3-(savedFullFoldPhaseSavings phase).get
          ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
      have h := Real.rpow_le_rpow_of_exponent_le hn hRate
      simpa only [Real.rpow_one] using h
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hCostR : ((coefficient*n : ℕ) : ℝ) ≤ (coefficient : ℝ)*(n : ℝ)^
          (3-(savedFullFoldPhaseSavings phase).get
            ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
        have hc : (coefficient : ℝ) ≥ 0 := by positivity
        push_cast
        calc
          (coefficient : ℝ)*(n : ℝ) ≤ (coefficient : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get
                ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
            mul_le_mul_of_nonneg_left hPow hc
          _ = (coefficient : ℝ)*(n : ℝ)^
              (3-(savedFullFoldPhaseSavings phase).get
                ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
                fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := rfl
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCostR
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))


/-- A quadratic scan with one input-length logarithm fits the phase-3
allowance. The positive fixed exponent slack absorbs the logarithm. -/
noncomputable def WalshHostOracleWork.addPhaseThreeQuadraticLogCost {Job : Type*}
    {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (coefficient : ℕ) (hLen : factors.length ≤ fullFoldWitnessPrimeRounds)
    (hN : 2 ≤ n)
    (hL : ((Nat.log 2 n+1 : ℕ) : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^(1/10^14 : ℝ)) :
    WalshHostOracleWork Job degree slots n U factors
      (otherC + (coefficient : ℝ)*(2/Real.log 2)) routeC where
  x := work.x
  size_eq := work.size_eq
  weight_eq := work.weight_eq
  block_pos := work.block_pos
  block_eq := work.block_eq
  modulus_eq := work.modulus_eq
  modulus_pos := work.modulus_pos
  low := work.low
  translations := work.translations
  routing := work.routing
  quotients := work.quotients
  privateCount := work.privateCount
  private_le := work.private_le
  tables := work.tables
  table_bounds := work.table_bounds
  route_priced := work.route_priced
  quotients_priced := work.quotients_priced
  other term := if term.val = 3 then
    work.other term + coefficient*n^2*(Nat.log 2 n+1) else work.other term
  other_priced := by
    intro term h2 h7 h8
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    have hPhase : 0 ≤ phase ∧ phase ≤ fullFoldWitnessBlockExponent := by
      constructor
      · dsimp [phase]
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
      · dsimp [phase]
        have hη : 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
          norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
        calc
          _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*fullFoldWitnessPrimeRounds :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) hη
          _ = fullFoldWitnessBlockExponent := by
            norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    let δ : ℝ := 1/10^14
    have hRate : 2+δ ≤ 3-(savedFullFoldPhaseSavings phase).get
        ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12) := by
      simp only [savedFullFoldPhaseSavings]
      dsimp [phase,δ]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds] at hPhase ⊢
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hPow : (n : ℝ)^(2+δ) ≤ (n : ℝ)^
        (3-(savedFullFoldPhaseSavings phase).get
          ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
      Real.rpow_le_rpow_of_exponent_le hn hRate
    by_cases h3 : term.val = 3
    · simp only [h3, ite_true]
      have hOld := work.other_priced term h2 h7 h8
      have hN1 : 1 ≤ n := by omega
      have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN1
      have hnPos : (0 : ℝ) < n := by linarith
      have hCost : ((coefficient*n^2*(Nat.log 2 n+1) : ℕ) : ℝ) ≤
          (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(2+δ) := by
        push_cast
        have hL' : (Nat.log 2 n : ℝ)+1 ≤ (2/Real.log 2)*(n : ℝ)^δ := by
          simpa only [Nat.cast_add,Nat.cast_one] using hL
        calc
          (coefficient : ℝ)*(n : ℝ)^2*((Nat.log 2 n : ℝ)+1) ≤
              (coefficient : ℝ)*(n : ℝ)^2*((2/Real.log 2)*(n : ℝ)^δ) := by
            exact mul_le_mul_of_nonneg_left hL' (by positivity)
          _ = (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(2+δ) := by
            rw [Real.rpow_add hnPos]
            rw [Real.rpow_two]
            ring
      have hIndex : term = ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩ := Fin.ext h3
      subst term
      have hCost' : ((coefficient*n^2*(Nat.log 2 n+1) : ℕ) : ℝ) ≤
          (coefficient : ℝ)*(2/Real.log 2)*(n : ℝ)^(
            3-(savedFullFoldPhaseSavings phase).get
              ⟨3, by norm_num [savedFullFoldPhaseSavings]⟩-
              fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) :=
        hCost.trans (mul_le_mul_of_nonneg_left hPow (by positivity))
      simpa [savedFullFoldPhaseSavings, add_mul] using add_le_add hOld hCost'
    · simp only [h3, ite_false]
      have hOld := work.other_priced term h2 h7 h8
      exact hOld.trans (by
        rw [add_mul]
        exact le_add_of_nonneg_right (mul_nonneg (by positivity)
          (Real.rpow_nonneg (by positivity) _)))



theorem walshHostOracle_charge_of_work {Job : Type*} {time : List ℕ → ℕ} {runModulus : ℕ → Prop}
    (hWork : WalshHostWorkBound Job time runModulus)
    (hSkip : ∀ n U p : ℕ, ¬ runModulus p → time [n,U,fullFoldWitnessBlock n,p] = 0) :
    OracleLightScheduledCharge time 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,hRouteC,hWork⟩ := hWork threshold inflation degree hThreshold hInflation
  obtain ⟨K,hK,hBudget⟩ := walshHostLCMWeightedOracleWork_le (Job := Job) slots threshold inflation degree
    hThreshold hInflation otherC routeC hRouteC
  refine ⟨K,hK,?_⟩
  filter_upwards [hWork,hBudget] with n hWork hBudget
  intro U hU hDegree s guard floor factors hLen hPool phase
  simp only [oraclePhaseRate,sub_zero]
  by_cases hRun : runModulus factors.prod
  · obtain ⟨work,hFuel⟩ := hWork U hU hDegree factors hLen hPool hRun
    have hPool' : ∀ p ∈ factors, p ∈ foldedPrimePoolList
        (2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*work.x.U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds)) := by simpa only [work.weight_eq] using hPool
    have h := hBudget work.x work.modulus_pos factors work.low work.translations work.routing work.quotients
      work.privateCount work.tables work.table_bounds work.size_eq (by simpa [work.weight_eq] using hU)
      (by simpa [work.weight_eq] using hDegree) work.block_pos work.block_eq work.modulus_eq.le hLen hPool'
      work.private_le work.route_priced work.quotients_priced (fun term => (work.other term : ℝ)) work.other_priced
    refine (show (time [n,U,s,factors.prod] : ℝ) ≤ work.fuel by exact_mod_cast hFuel).trans ?_
    unfold WalshHostOracleWork.fuel
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun term _ => ?_) h
    split_ifs <;> push_cast <;> rfl
  · rw [show s = fullFoldWitnessBlock n from rfl, hSkip n U factors.prod hRun, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem walshRedistributionWeightStep_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshRedistributionWeightStep pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightStep pQuot) a b t ready final ∧
      a.loc 5+a.loc 0+a.loc 8 ∈ final := by
  unfold walshRedistributionWeightStep at h ⊢
  cases h with | seq hQuot hTail =>
  cases hQuot with | call hS hCode hDepth hRun =>
  rw [hq,Option.some.injEq] at hCode
  cases hCode
  have hQ := oracleLightExactQuotient_initialized (r := ready) hRun
    (by simpa [frame,Expr.val,oracleLightDenseSpan] using hPowers)
  cases hTail with | seq hStore hNext =>
  cases hStore with | store ha hv hAddr =>
  cases hNext with | call hs hCode hDepth' hRun' =>
  rw [hq,Option.some.injEq] at hCode
  cases hCode
  have hOther := oracleLightExactQuotient_initialized (r := insert (a.loc 5+a.loc 0+a.loc 8) ready) hRun' (by
    intro i hi hEnd
    simp [frame,Expr.val] at hEnd ⊢
    apply Set.mem_insert_of_mem
    exact hPowers i hi hEnd)
  refine ⟨_,.seq (.call hS (by simp [OracleNativeExpressionReads]) hq hDepth hQ)
    (.seq (.store ha hv hAddr (by trivial) (by trivial))
      (.call hs (by simp [OracleNativeExpressionReads]) hq hDepth' hOther)),?_⟩
  simp

private def walshRedistributionWeightLoop (pQuot : ℕ) : Stmt :=
  .while (v 8 <' v 6) (walshRedistributionWeightStep pQuot ;; .set 8 (v 8 +' k 1))

private theorem walshRedistributionWeightLoop_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ} {s : Stmt}
    {origin a b : State} {known ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t) (hCode : s = walshRedistributionWeightLoop pQuot)
    (hPowers : oracleLightDenseSpan known (origin.loc 3) (origin.loc 4))
    (hSubset : known ⊆ ready)
    (hLoc : ∀ i ≠ 7, i ≠ 8 → i ≠ 9 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 8)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 5+origin.loc 0) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 5+origin.loc 0) (origin.loc 6) := by
  unfold walshRedistributionWeightLoop at hCode
  induction h generalizing ready with
  | whileFalse hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 6 (by decide) (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hStepLoc (i : ℕ) (i7 : i ≠ 7) (i9 : i ≠ 9) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [walshRedistributionWeightStep,Stmt.assigns] using And.intro i9 i7)
    obtain ⟨r,hStepTrack,hWritten⟩ := walshRedistributionWeightStep_initialized hq hStep
      (by
        intro i hi hEnd
        rw [hLoc 3 (by decide) (by decide) (by decide)]
        exact hSubset (hPowers i hi (by simpa only [hLoc 4 (by decide) (by decide) (by decide)] using hEnd)))
    have hWritten' : origin.loc 5+origin.loc 0+before.loc 8 ∈ r := by
      simpa only [hLoc 5 (by decide) (by decide) (by decide),
        hLoc 0 (by decide) (by decide) (by decide)] using hWritten
    cases hInc with | set hIncSafe =>
    have hIdx := hStepLoc 8 (by decide) (by decide)
    obtain ⟨final,hTail,hResult⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h7 h8 h9 => by
        simpa only [Function.update_of_ne h8,hStepLoc i h7 h9] using hLoc i h7 h8 h9)
      (by simp [Expr.val,Op.eval,hIdx]; omega) (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hIdx] at hEnd
        by_cases heq : i = before.loc 8
        · simpa only [heq] using hWritten'
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hResult⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each physical destination word in the compact weight interval has
been initialized. Both quotient calls read a previously ready power
table and preserve earlier writes. -/
theorem oracleLightWalshRedistributionWeights_initialized
    {lim : Limits} {P : Program} {d t pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshRedistributionWeightsBody pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightsBody pQuot) a b t ready final ∧
      oracleLightDenseSpan final (a.loc 5+a.loc 0) (a.loc 1-a.loc 0+1) := by
  unfold walshRedistributionWeightsBody at h ⊢
  cases h with | seq hCount hTail =>
  cases hCount with | set hCount =>
  cases hTail with | seq hChoose hTail =>
  cases hChoose with | set hChoose =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := walshRedistributionWeightLoop_initialized hq hLoop rfl
    (origin := ⟨Function.update a.loc 6 ((v 1 -' v 0 +' k 1).val a),a.mem⟩)
    (known := ready) (ready := ready)
    (by simpa only [Function.update_of_ne (by decide : 3 ≠ 6),Function.update_of_ne (by decide : 4 ≠ 6)] using hPowers)
    Set.Subset.rfl (fun i h7 h8 _ => by simp only [Function.update_of_ne h7,Function.update_of_ne h8])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  have hRetTrack := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := live) (x := 0)
    hRet (by trivial)
  refine ⟨live,.seq (.set hCount (by trivial)) (.seq (.set hChoose (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hLoopTrack) hRetTrack)),?_⟩
  simpa [Expr.val,Op.eval] using hSpan


/-- Both calls use the same initialized table. The Euclidean LCM loop
leaves that table ready for the binomial weight producer. -/
theorem oracleLightWalshRedistributionWeightSetup_initialized
    {lim : Limits} {P : Program} {d t pLCM pWeights pGcd pMod pQuot : ℕ}
    {a b : State} {ready : Set ℤ}
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (h : Exec lim P d (walshRedistributionWeightSetupBody pLCM pWeights) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshRedistributionWeightSetupBody pLCM pWeights)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 5+a.loc 0) (a.loc 1-a.loc 0+1) := by
  unfold walshRedistributionWeightSetupBody at h ⊢
  cases h with | seq hLCM hWeight =>
  cases hLCM with | call hs hLink hd hRun =>
  rw [hl,Option.some.injEq] at hLink
  cases hLink
  obtain ⟨live,hFirst⟩ := oracleLightWalshLCM_initialized hm hg hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  cases hWeight with | call hs' hLink' hd' hRun' =>
  rw [hw,Option.some.injEq] at hLink'
  cases hLink'
  obtain ⟨final,hSecond,hOutput⟩ := oracleLightWalshRedistributionWeights_initialized hq hRun'
    (by intro j hj hEnd; apply hFirst.keeps; simpa [frame,Expr.val] using
      hPowers j hj (by simpa [frame,Expr.val] using hEnd))
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hl hd hFirst)
    (.call hs' (by simp [OracleNativeExpressionReads]) hw hd' hSecond),?_⟩
  simpa [frame,Expr.val] using hOutput

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[order,cutoff,weights,value]`. Read the order-indexed LCM weight
only for a retained leaf and return its signed weighted contribution. -/
def selectorHighRedistributionWeightReadBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (k 0))
    (.set 0 (M (v 2 +' v 0) *' v 3))

theorem selectorHighRedistributionWeightRead_meets
    {lim : Limits} {P : Program} {d entry order a t H dst : ℕ}
    {μ : ℕ → ℤ} {value : ℤ}
    (he : P[entry]? = some selectorHighRedistributionWeightReadBody)
    (hat : a ≤ t) (hOrder : order ≤ H)
    (hDst : dst+H+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hT : (t : ℤ) ≤ lim.word) (_hValue : |value| ≤ lim.word)
    (hRead : ∀ j < H-a+1, μ (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ))
    (hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word)
    (hWord : (Nat.lcmUpto H : ℤ)*|value| ≤ lim.word) :
    Meets lim P entry d [order,t,dst,value] μ 24
      (fun ret out => ret = (if t ≤ order then
        ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ)*value else 0) ∧ out = μ) := by
  have hAddress : dst+order < lim.space := by omega
  have hOrdWord : (order : ℤ) ≤ lim.word := by omega
  have hDstWord : (dst : ℤ) ≤ lim.word := by omega
  have hWord0 : 0 ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighRedistributionWeightReadBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hLt
    have h : ¬ t ≤ order := by
      simp [Expr.val,frame] at hLt
      omega
    light_set (0 : ℤ)
    simp [h]
  · intro hNot
    have h : t ≤ order := by
      simp [Expr.val,frame] at hNot
      omega
    have hA : a ≤ order := hat.trans h
    have hi : order-a < H-a+1 := by omega
    have hEq : a+(order-a) = order := by omega
    have hr : μ (dst+order) = ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ) := by
      simpa [Nat.add_assoc,hEq] using hRead (order-a) hi
    have hAddrZ : ((dst : ℤ)+order).toNat = dst+order := by
      rw [← Nat.cast_add,Int.toNat_natCast]
    have hAddrWord : (dst : ℤ)+order ≤ lim.word := by omega
    let w := Nat.lcmUpto H / order.choose a
    have hw : (w : ℤ) ≤ (Nat.lcmUpto H : ℤ) := by
      exact_mod_cast Nat.div_le_self _ _
    have hwAbs : |(w : ℤ)| ≤ lim.word := by
      rw [abs_of_nonneg (by positivity)]
      exact hw.trans hScale
    have hProduct : |(w : ℤ)*value| ≤ lim.word := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (w : ℤ))]
      exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans hWord
    dsimp only [w] at hwAbs hProduct
    have hProdLower := (abs_le.mp hProduct).1
    have hProdUpper := (abs_le.mp hProduct).2
    have hCast : ((Nat.lcmUpto H / order.choose a : ℕ) : ℤ) =
        (Nat.lcmUpto H : ℤ)/(order.choose a : ℤ) := by exact_mod_cast rfl
    rw [hCast] at hProdLower hProdUpper
    light_set ((w : ℤ)*value) using hr,hAddrZ,w,hProdLower,hProdUpper
    simp [h,w]


theorem selectorHighRedistributionWeightRead_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {σ σ' : State} {ready : Set ℤ}
    (hExec : Exec lim P d selectorHighRedistributionWeightReadBody σ σ' time)
    (hReady : σ.loc 1 ≤ σ.loc 0 → σ.loc 2+σ.loc 0 ∈ ready) :
    OracleNativeInitializedExec lim P d selectorHighRedistributionWeightReadBody
      σ σ' time ready ready := by
  unfold selectorHighRedistributionWeightReadBody at hExec ⊢
  cases hExec with
  | iteTrue hs hc hSet =>
    cases hSet with | set hv =>
    exact .iteTrue hs hc (by trivial) (.set hv (by trivial))
  | iteFalse hs hc hSet =>
    cases hSet with | set hv =>
    exact .iteFalse hs hc (by trivial) (.set hv (by
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using
        hReady (le_of_not_gt hc)))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[count,orders,values,cutoff,weights,dst]`. The caller
uses one shared weight table for the entire ranked seed interval. -/
def selectorHighRedistributionSeedSweepBody (pRead : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pRead [M (v 1 +' v 6),v 3,v 4,M (v 2 +' v 6)] 7 ;;
      .store (v 5 +' v 6) (v 7)) ;;
  .set 0 (k 0)

def selectorHighRedistributionSeedSweepTime (count : ℕ) : ℕ := 70*count+20

theorem selectorHighRedistributionSeedSweep_meets {lim : Limits} {P : Program}
    {d entry pRead count orders values t weights dst a H : ℕ} {μ : ℕ → ℤ}
    (order : ℕ → ℕ) (value : ℕ → ℤ)
    (he : P[entry]? = some (selectorHighRedistributionSeedSweepBody pRead))
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (hDepth : d < lim.depth) (hat : a ≤ t) (haH : a ≤ H)
    (hO : orders+count ≤ lim.space) (hV : values+count ≤ lim.space)
    (hD : dst+count ≤ lim.space) (hW : weights+H+1 ≤ lim.space)
    (hDO : Apart dst count orders count) (hDV : Apart dst count values count)
    (hDW : Apart dst count weights (H+1))
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hT : (t : ℤ) ≤ lim.word) (hScale : (Nat.lcmUpto H : ℤ) ≤ lim.word)
    (hInputs : ∀ i < count, order i ≤ H ∧ μ (orders+i) = (order i : ℤ) ∧
      μ (values+i) = value i ∧ |value i| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|value i| ≤ lim.word)
    (hWeights : ∀ j < H-a+1, μ (weights+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) :
    Meets lim P entry d [count,orders,values,t,weights,dst] μ
      (selectorHighRedistributionSeedSweepTime count) (fun ret out =>
        ret = 0 ∧
        (∀ i < count, out (dst+i) = (if t ≤ order i then
          ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*value i else 0)) ∧
        SameOutside μ out dst count) := by
  let seed (i : ℕ) : ℤ := if t ≤ order i then
    ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*value i else 0
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dst+i) = seed i) ∧ SameOutside μ mem dst count
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighRedistributionSeedSweepBody selectorHighRedistributionSeedSweepTime
  refine Ends.next (70*count+10)
    (Ends.forScratch [7] Inv count 60 ⟨by intro i hi; omega,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    obtain ⟨hOrder,hOrderRead,hValueRead,hValue,hWord⟩ := hInputs i hi
    have hOrMem := (h.2 (orders+i) (by unfold Outside Apart at *; omega)).trans hOrderRead
    have hValMem := (h.2 (values+i) (by unfold Outside Apart at *; omega)).trans hValueRead
    have hWMem (j : ℕ) (hj : j < H-a+1) :
        mem (weights+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ) :=
      (h.2 (weights+a+j) (by unfold Outside Apart at *; omega)).trans (hWeights j hj)
    have hRead := selectorHighRedistributionWeightRead_meets (d := d+1)
      hr hat hOrder hW hSpace hT hValue hWMem hScale hWord
    have hOA : ((orders : ℤ)+i).toNat = orders+i := by omega
    have hVA : ((values : ℤ)+i).toNat = values+i := by omega
    have hOW : (order i : ℤ) ≤ lim.word := by omega
    light_call hRead using hOrMem,hValMem,hOA,hVA,hOW,seed with ret after hRet
    obtain ⟨rfl,rfl⟩ := hRet
    refine Ends.storeTo (dst+i) (seed i) ?_
      (by light_side [seed,abs_mul,abs_of_nonneg]) (by light_time)
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by omega), h.1 j hj']
    · intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact h.2 z hz
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaRecord (j : ℕ) : Expr := v 1 +' (k 5 *' v 3 +' k j)
private def highZetaEntry (j : ℕ) : Expr := M (M (highZetaRecord j))

/-- ABI `[count,links,out]`. Every row lists the previous table's
base address and four child addresses. A finished position lists the
shared zero cell for all four child addresses. -/
def selectorHighZetaPassBody : Stmt :=
  .for 3 (v 0) (
    .store (v 2 +' v 3) (highZetaEntry 0 +' highZetaEntry 1 +' highZetaEntry 2 +'
      highZetaEntry 3 +' highZetaEntry 4)) ;;
  .set 0 (k 0)

def selectorHighZetaPassTime (count : ℕ) : ℕ := 70*count+20

theorem selectorHighZetaPass_meets {lim : Limits} {P : Program}
    {d entry count links dst : ℕ} {μ : ℕ → ℤ}
    (ptr : ℕ → Fin 5 → ℕ) (value : ℕ → Fin 5 → ℤ) (B : ℤ)
    (he : P[entry]? = some selectorHighZetaPassBody)
    (hLinks : links+5*count ≤ lim.space) (hDst : dst+count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 5 ≤ lim.word)
    (hApart : Apart dst count links (5*count)) (hBudget : 5*B ≤ lim.word)
    (hData : ∀ i < count, ∀ j : Fin 5,
      μ (links+(5*i+j.val)) = (ptr i j : ℤ) ∧ ptr i j < lim.space ∧
      Outside dst count (ptr i j) ∧ μ (ptr i j) = value i j ∧ |value i j| ≤ B) :
    Meets lim P entry d [count,links,dst] μ (selectorHighZetaPassTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i) = ∑ j : Fin 5, value i j) ∧ SameOutside μ out dst count) := by
  let Inv (n : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < n, mem (dst+i) = ∑ j : Fin 5,value i j) ∧ SameOutside μ mem dst count
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaPassBody selectorHighZetaPassTime
  refine Ends.next (70*count+10)
    (Ends.forScratch [] Inv count 60 ⟨by intro i hi; omega,SameOutside.refl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hRead (j : Fin 5) :
        mem ((links : ℤ)+(5*(i : ℤ)+(j.val : ℤ))).toNat = (ptr i j : ℤ) ∧
        ptr i j < lim.space ∧ mem (ptr i j) = value i j ∧
        -B ≤ value i j ∧ value i j ≤ B := by
      obtain ⟨hL,hP,hOut,hV,hB⟩ := hData i hi j
      have hAddr : ((links : ℤ)+(5*(i : ℤ)+(j.val : ℤ))).toNat = links+(5*i+j.val) := by omega
      rw [hAddr]
      refine ⟨(h.2 _ ?_).trans hL,hP,(h.2 _ hOut).trans hV,(abs_le.mp hB).1,(abs_le.mp hB).2⟩
      unfold Outside Apart at *
      omega
    have h0 := hRead 0
    have h1 := hRead 1
    have h2 := hRead 2
    have h3 := hRead 3
    have h4 := hRead 4
    have hv0 : (0 : Fin 5).val = 0 := rfl
    have hv1 : (1 : Fin 5).val = 1 := rfl
    have hv2 : (2 : Fin 5).val = 2 := rfl
    have hv3 : (3 : Fin 5).val = 3 := rfl
    have hv4 : (4 : Fin 5).val = 4 := rfl
    simp only [hv0,hv1,hv2,hv3,hv4,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one] at h0 h1 h2 h3 h4
    simp only [add_zero] at h0
    have hVal : (∑ j : Fin 5, value i j) =
        value i 0+value i 1+value i 2+value i 3+value i 4 := by
      simp [Fin.sum_univ_succ]
      ring
    have hAddr (j : ℕ) (hj : j < 5) :
        (links : ℤ)+(5*(i : ℤ)+(j : ℤ)) < lim.space := by omega
    have hAddr0 := hAddr 0 (by decide)
    have hAddr1 := hAddr 1 (by decide)
    have hAddr2 := hAddr 2 (by decide)
    have hAddr3 := hAddr 3 (by decide)
    have hAddr4 := hAddr 4 (by decide)
    refine Ends.storeTo (dst+i) (∑ j : Fin 5,value i j) ?_
      (by light_side [highZetaEntry,highZetaRecord,hVal,h0.1,h1.1,h2.1,h3.1,h4.1,
        h0.2.2.1,h1.2.2.1,h2.2.2.1,h3.2.2.1,h4.2.2.1]) (by light_time [highZetaEntry,highZetaRecord])
    dsimp only
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact Function.update_self ..
      · rw [Function.update_of_ne (by omega), h.1 j hj']
    · intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact h.2 z hz
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

def highZetaLabel : Fin 4 ≃ Bool × Bool :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)

def highZetaRankAddress {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin S)
    (coord : I) (src zeroCell : ℕ) (i : Fin S) : Fin 5 → ℕ :=
  Fin.cases (src+i.val) fun j =>
    if bases i coord = none then src+(lookup (Function.update (bases i) coord (some (highZetaLabel j)))).val
    else zeroCell

/-- A native pass on a ranked table computes the exact corresponding
coordinate update of `alignedZetaTable`. -/
theorem selectorHighZetaRankPass_meets {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d entry S links src dst zeroCell : ℕ} {μ : ℕ → ℤ}
    (bases : Fin S → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin S)
    (before : Fin S → ℤ) (coord : I) (B : ℤ)
    (hBase : ∀ i, lookup (bases i) = i)
    (he : P[entry]? = some selectorHighZetaPassBody)
    (hLinks : links+5*S ≤ lim.space) (hDst : dst+S ≤ lim.space) (hSrc : src+S ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 5 ≤ lim.word)
    (hApart : Apart dst S links (5*S)) (hApartSrc : Apart dst S src S)
    (hBudget : 5*B ≤ lim.word) (hB : 0 ≤ B)
    (hZero : zeroCell < lim.space ∧ Outside dst S zeroCell ∧ μ zeroCell = 0)
    (hBefore : ∀ i : Fin S, μ (src+i.val) = before i ∧ |before i| ≤ B)
    (hRecords : ∀ (i : Fin S) (j : Fin 5), μ (links+(5*i.val+j.val)) =
      (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ)) :
    Meets lim P entry d [S,links,dst] μ (selectorHighZetaPassTime S)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (dst+i.val) = alignedZetaStep coord (before ∘ lookup) (bases i)) ∧
        SameOutside μ out dst S) := by
  let ptr (i : ℕ) (j : Fin 5) :=
    if hi : i < S then highZetaRankAddress bases lookup coord src zeroCell ⟨i,hi⟩ j else zeroCell
  let value (i : ℕ) (j : Fin 5) := μ (ptr i j)
  refine (selectorHighZetaPass_meets ptr value B he hLinks hDst hSpace hSmall
    hApart hBudget ?_).mono le_rfl ?_
  · intro i hi j
    have hSrcRead (k : Fin S) :
        src+k.val < lim.space ∧ Outside dst S (src+k.val) ∧ |μ (src+k.val)| ≤ B := by
      refine ⟨by have := k.isLt; omega,?_,by rw [(hBefore k).1]; exact (hBefore k).2⟩
      unfold Outside Apart at *
      have := k.isLt
      omega
    have hRead : ptr i j < lim.space ∧ Outside dst S (ptr i j) ∧ |μ (ptr i j)| ≤ B := by
      simp only [ptr,dif_pos hi,highZetaRankAddress]
      cases j using Fin.cases with
      | zero => exact hSrcRead ⟨i,hi⟩
      | succ j =>
        simp only [Fin.cases_succ]
        split
        · exact hSrcRead _
        · exact ⟨hZero.1,hZero.2.1,by rw [hZero.2.2,abs_zero]; exact hB⟩
    exact ⟨by simpa only [ptr,dif_pos hi] using hRecords ⟨i,hi⟩ j,
      hRead.1,hRead.2.1,rfl,hRead.2.2⟩
  · rintro ret out ⟨hRet,hOut,hKeep⟩
    refine ⟨hRet,fun i => ?_,hKeep⟩
    rw [hOut i.val i.isLt,Fin.sum_univ_succ,alignedZetaStep]
    simp only [value,ptr,dif_pos i.isLt,highZetaRankAddress,Fin.cases_zero,Fin.cases_succ,
      Function.comp_apply,hBase i,(hBefore i).1]
    split <;> rename_i hCoord
    · simp only [(hBefore _).1]
      congr 1
      exact Equiv.sum_comp highZetaLabel
        (fun label => before (lookup (Function.update (bases i) coord (some label))))
    · simp [hZero.2.2]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

theorem alignedZetaStep_abs_le {I : Type*} [DecidableEq I]
    (coord : I) (value : (I → Option (Bool × Bool)) → ℤ) (base : I → Option (Bool × Bool)) {B : ℤ}
    (hB : 0 ≤ B) (hValue : ∀ word, |value word| ≤ B) :
    |alignedZetaStep coord value base| ≤ 5*B := by
  unfold alignedZetaStep
  split
  · calc
      _ ≤ |value base| + |∑ label : Bool × Bool, value (Function.update base coord (some label))| :=
        abs_add_le _ _
      _ ≤ B + ∑ _ : Bool × Bool, B := by
        apply add_le_add (hValue base)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun label _ => hValue _))
      _ = _ := by norm_num [Fintype.card_prod]; ring
  · exact (hValue base).trans (by omega)

theorem alignedZetaTable_abs_le {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I) {B : ℤ}
    (hB : 0 ≤ B) (hValue : ∀ j, |value (bases j)| ≤ B) (j : Fin S) :
    |(alignedZetaTable bases lookup value schedule).get j| ≤ 5^schedule.length*B := by
  induction schedule generalizing j with
  | nil => simpa only [alignedZetaTable,alignedVector_get_ofFn,List.length_nil,pow_zero,one_mul] using hValue j
  | cons i rest ih =>
    rw [alignedZetaTable,alignedVector_get_ofFn,List.length_cons,pow_succ',mul_assoc]
    apply alignedZetaStep_abs_le i _ _ (by positivity)
    exact fun word => ih (lookup word)

theorem alignedZetaTable_reverse_prefix {I : Type*} [DecidableEq I] {S : ℕ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I)
    {k : ℕ} (hk : k < schedule.length) (j : Fin S) :
    (alignedZetaTable bases lookup value (schedule.take (k+1)).reverse).get j =
      alignedZetaStep schedule[k]
        (fun word => (alignedZetaTable bases lookup value (schedule.take k).reverse).get (lookup word))
        (bases j) := by
  rw [← List.take_concat_get hk,List.concat_eq_append,List.reverse_append]
  simp only [List.reverse_singleton,List.singleton_append,alignedZetaTable,alignedVector_get_ofFn]

open Light Light.Filter2

/-- ABI `[rows,passes,links,arena]`. Layer zero contains the seed.
Each pass consumes the prior layer and writes the next layer once. -/
def selectorHighZetaScheduleBody (pPass : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pPass [v 0,v 2 +' (k 5 *' v 0 *' v 4),v 3 +' (v 0 *' (v 4 +' k 1))] 5) ;;
  .set 0 (k 0)

def selectorHighZetaScheduleTime (rows passes : ℕ) : ℕ :=
  passes*(selectorHighZetaPassTime rows+45)+20

theorem selectorHighZetaSchedule_meets {I : Type*} [DecidableEq I] {S : ℕ}
    {lim : Limits} {P : Program} {d entry pPass links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    (bases : Fin S → I → Option (Bool × Bool))
    (lookup : (I → Option (Bool × Bool)) → Fin S)
    (value : (I → Option (Bool × Bool)) → ℤ) (schedule : List I) (B : ℤ)
    (he : P[entry]? = some (selectorHighZetaScheduleBody pPass))
    (hp : P[pPass]? = some selectorHighZetaPassBody) (hDepth : d < lim.depth)
    (hLookup : ∀ j, lookup (bases j) = j)
    (hL : links+(5*S)*schedule.length ≤ lim.space)
    (hA : arena+S*(schedule.length+1) ≤ lim.space)
    (hSep : Apart arena (S*(schedule.length+1)) links ((5*S)*schedule.length))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5*S : ℕ) ≤ lim.word)
    (hConst : (5 : ℤ) ≤ lim.word) (hCount : (schedule.length : ℤ)+1 ≤ lim.word)
    (hB : 0 ≤ B) (hBudget : 5^schedule.length*B ≤ lim.word)
    (hZero : zeroCell < lim.space ∧ Outside arena (S*(schedule.length+1)) zeroCell ∧ μ zeroCell = 0)
    (hSeeds : ∀ i : Fin S, μ (arena+i.val) = value (bases i) ∧ |value (bases i)| ≤ B)
    (hLinks : ∀ k (hk : k < schedule.length) (i : Fin S) (j : Fin 5),
      μ (links+(5*S)*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+S*k) zeroCell i j : ℤ)) :
    Meets lim P entry d [S,schedule.length,links,arena] μ
      (selectorHighZetaScheduleTime S schedule.length)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (arena+S*schedule.length+i.val) =
          (alignedZetaTable bases lookup value schedule.reverse).get i) ∧
        SameOutside μ out arena (S*(schedule.length+1))) := by
  let n := schedule.length
  change links+(5*S)*n ≤ lim.space at hL
  change arena+S*(n+1) ≤ lim.space at hA
  change Apart arena (S*(n+1)) links ((5*S)*n) at hSep
  let row (k : ℕ) := arena+S*k
  let link (k : ℕ) := links+(5*S)*k
  let stage (k : ℕ) := alignedZetaTable bases lookup value (schedule.take k).reverse
  let Inv (k : ℕ) (mem : ℕ → ℤ) := (∀ i : Fin S, mem (row k+i.val) = (stage k).get i) ∧
    SameOutside μ mem arena (S*(n+1))
  have hInit : Inv 0 μ := by
    exact ⟨by intro i; simpa [row,stage,alignedZetaTable,alignedVector_get_ofFn] using (hSeeds i).1,
      SameOutside.refl⟩
  apply Meets.of_body he
  unfold selectorHighZetaScheduleBody selectorHighZetaScheduleTime
  refine Ends.next (n*(selectorHighZetaPassTime S+45)+10)
    (Ends.forScratch [5] Inv n (selectorHighZetaPassTime S+35) hInit
      ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro k loc mem hk h
    have hMul : S*(k+2) ≤ S*(n+1) := Nat.mul_le_mul_left _ (by omega)
    have hMulL : (5*S)*(k+1) ≤ (5*S)*n := Nat.mul_le_mul_left _ (by omega)
    have hR : row k+S = row (k+1) := by simp only [row,Nat.mul_succ,Nat.add_assoc]
    have hR' : row (k+1)+S = arena+S*(k+2) := by
      rw [show k+2 = (k+1)+1 by omega,Nat.mul_succ]; simp [row,Nat.add_assoc]
    have hL' : link k+5*S = links+(5*S)*(k+1) := by rw [Nat.mul_succ]; simp [link,Nat.add_assoc]
    have hSub : ∀ z, Outside arena (S*(n+1)) z → Outside (row (k+1)) S z := by
      intro z hz
      unfold Outside at *
      have hlo : arena ≤ row (k+1) := Nat.le_add_right ..
      omega
    have hLinkSep : Apart (row (k+1)) S (link k) (5*S) := by
      unfold Apart at *
      have hLoL : links ≤ link k := Nat.le_add_right ..
      have hLoR : arena ≤ row (k+1) := Nat.le_add_right ..
      omega
    have hRowSep : Apart (row (k+1)) S (row k) S := by
      unfold Apart
      omega
    have hPow : 5*(5^k*B) ≤ lim.word := by
      rw [← mul_assoc,← pow_succ']
      exact (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 5) (show k+1 ≤ n by omega)) hB).trans hBudget
    have hStage (i : Fin S) : |(stage k).get i| ≤ 5^k*B := by
      have hLength : (schedule.take k).reverse.length = k := by
        simp [List.length_take,Nat.min_eq_left (show k ≤ schedule.length from hk.le)]
      simpa only [hLength] using
        alignedZetaTable_abs_le bases lookup value (schedule.take k).reverse hB (fun i => (hSeeds i).2) i
    have hLink j (hj : j < 5*S) : Outside arena (S*(n+1)) (link k+j) := by
      unfold Outside Apart at *
      have hLo : links ≤ link k := Nat.le_add_right ..
      omega
    have hRun := selectorHighZetaRankPass_meets (d := d+1) bases lookup (stage k).get schedule[k]
      (5^k*B) hLookup hp (by omega) (by omega) (by omega) hSpace hConst hLinkSep hRowSep hPow
      (by positivity) ⟨hZero.1,hSub _ hZero.2.1,(h.2 _ hZero.2.1).trans hZero.2.2⟩
      (fun i => ⟨h.1 i,hStage i⟩)
      (fun i j => (h.2 _ (hLink _ (by
        have hM := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt i.isLt)
        rw [Nat.mul_succ] at hM
        have := j.isLt
        omega))).trans (hLinks k hk i j))
    have hLinkWord : (link k : ℤ) ≤ lim.word := by omega
    have hRowWord : (row (k+1) : ℤ) ≤ lim.word := by omega
    have hLinkCast : (link k : ℤ) = (links : ℤ)+5*S*k := by push_cast [link]; ring
    have hRowCast : (row (k+1) : ℤ) = (arena : ℤ)+S*((k : ℤ)+1) := by push_cast [row]; ring
    refine Ends.callTo hRun ?_ (by light_side [hLinkCast,hRowCast]) hDepth (by light_time)
    intro ret out hPost
    exact ⟨fun i => (hPost.2.1 i).trans
      (alignedZetaTable_reverse_prefix bases lookup value schedule hk i).symm,
      fun z hz => (hPost.2.2 z (hSub z hz)).trans (h.2 z hz)⟩
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,by simpa [stage,row,n] using h.1,h.2⟩ (by light_side) (by light_time [n])
  · intro
    light_side
  · simp only [Expr.cost]
    have hMul := Nat.mul_le_mul_left n (show 1+(selectorHighZetaPassTime S+35)+7 ≤
      selectorHighZetaPassTime S+45 by omega)
    omega
  · simp only [n]
    omega

open Classical in
/-- Run the canonical ranked capped table through all coordinates, in
the order used by its Lean specification. The seed arena is written
by the native ranked seed sweep. -/
theorem selectorHighCappedZetaSchedule_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pPass links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (seed : (I → Option (Bool × Bool)) → ℤ) (B : ℤ)
    (he : P[entry]? = some (selectorHighZetaScheduleBody pPass))
    (hp : P[pPass]? = some selectorHighZetaPassBody) (hDepth : d < lim.depth) :
    let S := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin S => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro group; simp⟩
    let lookup := fun base => if h : AlignedBaseWithinCaps sites cap base then ranking ⟨base,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List I).reverse
    let n := schedule.length
    links+5*S*n ≤ lim.space → arena+S*(n+1) ≤ lim.space →
    Apart arena (S*(n+1)) links (5*S*n) →
    (lim.space : ℤ) ≤ lim.word → (5*S : ℕ) ≤ lim.word →
    (5 : ℤ) ≤ lim.word → (n : ℤ)+1 ≤ lim.word →
    0 ≤ B → 5^n*B ≤ lim.word →
    (zeroCell < lim.space ∧ Outside arena (S*(n+1)) zeroCell ∧ μ zeroCell = 0) →
    (∀ i : Fin S, μ (arena+i.val) = seed (bases i) ∧ |seed (bases i)| ≤ B) →
    (∀ k (hk : k < n) (i : Fin S) (j : Fin 5),
      μ (links+5*S*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+S*k) zeroCell i j : ℤ)) →
    Meets lim P entry d [S,n,links,arena] μ (selectorHighZetaScheduleTime S n)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin S, out (arena+S*n+i.val) = (alignedCappedZetaTable sites cap seed).get i) ∧
        SameOutside μ out arena (S*(n+1))) := by
  intro S ranking bases fallback lookup schedule n hL hA hSep hSpace hSmall hConst hCount
    hB hBudget hZero hSeeds hLinks
  have hLookup (i : Fin S) : lookup (bases i) = i := by
    simp only [lookup,bases,dif_pos (ranking.symm i).property,Subtype.coe_eta,
      Equiv.apply_symm_apply]
  simpa only [schedule,List.reverse_reverse,alignedCappedZetaTable] using
    selectorHighZetaSchedule_meets bases lookup seed schedule B he hp hDepth hLookup hL hA hSep
      hSpace hSmall hConst hCount hB hBudget hZero hSeeds hLinks

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[src, offsets, maskCode, labelRank]`. The child pointer is
computed from the same mask offsets that define the capped rank. -/
def selectorHighZetaRankLookupBody : Stmt :=
  .set 0 (v 0 +' (M (v 1 +' v 2) +' v 3))

theorem selectorHighZetaRankLookup_meets {lim : Limits} {P : Program}
    {d entry src offsets code pos offset : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighZetaRankLookupBody)
    (hCell : offsets+code < lim.space) (hRank : src+offset+pos < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRead : μ (offsets+code) = (offset : ℤ)) :
    Meets lim P entry d [src,offsets,code,pos] μ 18
      (fun ret out => ret = ((src+offset+pos : ℕ) : ℤ) ∧ out = μ) := by
  have ha : ((offsets : ℤ)+code).toNat = offsets+code := by omega
  have hValue : (offset : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaRankLookupBody
  refine Ends.setTo ((src+offset+pos : ℕ) : ℤ) ⟨rfl,rfl⟩ ?_ (by light_time)
  light_side [ha,hRead,Nat.cast_add]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[src,row,offsets,keys,active,zeroCell,dst]`. The key row
contains four mask and label-rank pairs and is read on private sites.
Ordinary sites use the one shared zero cell. -/
def selectorHighZetaLinksBody (pRank : ℕ) : Stmt :=
  .store (v 6) (v 0 +' v 1) ;;
  .for 7 (k 4)
    (.ite (v 4 =' k 1)
      (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),
        M (v 3 +' (k 2 *' v 7 +' k 1))] 8)
      (.set 8 (v 5)) ;;
     .store (v 6 +' (v 7 +' k 1)) (v 8)) ;;
  .set 0 (k 0)

theorem selectorHighZetaLinks_meets {lim : Limits} {P : Program}
    {d entry pRank src row offsets keys zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (active : Bool) (code pos offset : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighZetaLinksBody pRank))
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d < lim.depth) (hDst : dst+5 ≤ lim.space)
    (hParent : src+row < lim.space) (hZero : zeroCell < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (8 : ℤ) ≤ lim.word)
    (_hOffsetsFit : offsets ≤ lim.space) (hKeysFit : keys+8 ≤ lim.space)
    (hKeys : Apart dst 5 keys 8)
    (hChild : active = true → ∀ i < 4,
      offsets+code i < lim.space ∧ Outside dst 5 (offsets+code i) ∧
      μ (keys+2*i) = (code i : ℤ) ∧ μ (keys+(2*i+1)) = (pos i : ℤ) ∧
      μ (offsets+code i) = (offset i : ℤ) ∧ src+offset i+pos i < lim.space) :
    Meets lim P entry d [src,row,offsets,keys,(if active then 1 else 0),zeroCell,dst] μ 300
      (fun ret out => ret = 0 ∧ out dst = ((src+row : ℕ) : ℤ) ∧
        (∀ i < 4, out (dst+(i+1)) =
          ((if active then src+offset i+pos i else zeroCell : ℕ) : ℤ)) ∧ SameOutside μ out dst 5) := by
  let args : List ℤ := [src,row,offsets,keys,(if active then 1 else 0),zeroCell,dst]
  let child (i : ℕ) : ℤ := ((if active then src+offset i+pos i else zeroCell : ℕ) : ℤ)
  let Inv (k : ℕ) (mem : ℕ → ℤ) := mem dst = ((src+row : ℕ) : ℤ) ∧
    (∀ i < k, mem (dst+(i+1)) = child i) ∧ SameOutside μ mem dst 5
  apply Meets.of_body he
  unfold selectorHighZetaLinksBody
  change Ends _ _ _ _ ⟨frame args,μ⟩ _ _
  refine Ends.storeToThen dst ((src+row : ℕ) : ℤ) ?_
    (by light_side [args,Nat.cast_add]) (by light_time)
  have hInit : Inv 0 (Function.update μ dst ((src+row : ℕ) : ℤ)) := by
    refine ⟨Function.update_self ..,by intro i hi; omega,?_⟩
    intro z hz
    rw [Function.update_of_ne (by unfold Outside at hz; omega)]
  refine Ends.next 270 (Ends.forScratch [8] Inv 4 56 hInit
      ?_ ?_ ?_ (by simp) (by simp) (by omega) ?_) ?_
  · intro i loc mem hi h
    let locals := setLocal (refreshLocals args loc [8]) 7 (i : ℤ)
    let post (σ : State) : Prop := σ = ⟨frame (setLocal locals 8 (child i)),mem⟩
    refine Ends.next 46 ((show Ends _ _ _ (.ite (v 4 =' k 1)
      (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),
        M (v 3 +' (k 2 *' v 7 +' k 1))] 8) (.set 8 (v 5))) _ 46 post from ?_).mono le_rfl ?_) ?_
    · refine Ends.iteLast ?_ ?_ (by cases active <;> light_side [args]) (by light_time)
      · intro hh
        have hAct : active = true := by cases active <;> simp_all [Cond.Holds,Expr.val,args,frame]
        obtain ⟨hc,hCo,hCode,hPos,hOff,hRank⟩ := hChild hAct i hi
        have hRead := (h.2.2 _ hCo).trans hOff
        have hm := (h.2.2 (keys+2*i) (by unfold Outside Apart at *; omega)).trans hCode
        have hl := (h.2.2 (keys+(2*i+1)) (by unfold Outside Apart at *; omega)).trans hPos
        have ha : ((keys : ℤ)+2*i).toNat = keys+2*i := by omega
        have hb : ((keys : ℤ)+(2*i+1)).toNat = keys+(2*i+1) := by omega
        have hcW : (code i : ℤ) ≤ lim.word := by omega
        have hpW : (pos i : ℤ) ≤ lim.word := by omega
        refine Ends.callTo (selectorHighZetaRankLookup_meets hr hc hRank hSpace hRead) ?_
          (by light_side [args,ha,hb,hm,hl]) hDepth (by light_time)
        rintro ret out ⟨rfl,rfl⟩
        simp [post,locals,child,hAct]
      · intro hh
        have hAct : active = false := by cases active <;> simp_all [Cond.Holds,Expr.val,args,frame]
        exact Ends.setTo (zeroCell : ℤ) (by simp [post,locals,child,hAct])
          (by light_side [args]) (by light_time)
    · rintro σ rfl
      have hBound : (if active then src+offset i+pos i else zeroCell : ℕ) < lim.space := by
        split
        · rename_i ha
          exact (hChild ha i hi).2.2.2.2.2
        · exact hZero
      have hVal : |child i| ≤ lim.word := by
        dsimp [child]
        rw [abs_of_nonneg (Int.natCast_nonneg _)]
        omega
      have h0 : frame (setLocal locals 8 (child i)) 8 = child i := by rw [frame_setLocal,if_pos rfl]
      refine Ends.storeTo (dst+(i+1)) (child i) ?_ (by light_side [h0,locals,args]) (by light_time)
      dsimp only
      refine ⟨by rw [Function.update_of_ne (by omega),h.1],?_,?_⟩
      · intro j hj
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
        · exact Function.update_self ..
        · rw [Function.update_of_ne (by omega),h.2.1 j hj']
      · intro z hz
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact h.2.2 z hz
    · decide
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

open Classical in
/-- The emitted row contains exactly the five native links expected by
the capped zeta pass. Source keys are mask/label positions in the
original ranked layout and the rank offset is read from shared memory. -/
theorem selectorHighCappedZetaLinks_meets {I G : Type} [Fintype I] [LinearOrder I]
    {lim : Limits} {P : Program} {d entry pRank src offsets keys zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : I) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaLinksBody pRank))
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d < lim.depth) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hKeysFit : keys+8 ≤ lim.space)
    (hKeys : Apart dst 5 keys 8)
    (hOff : offsets+2^Fintype.card I ≤ lim.space)
    (hOffSep : Apart dst 5 offsets (2^Fintype.card I))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card I),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false), by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let child := fun j : Fin 4 =>
      let word := Function.update (bases row) coord (some (highZetaLabel j))
      alignedCappedBaseOffsetKey sites cap
        ⟨word,alignedBaseWithinCaps_update sites cap _ (ranking.symm row).property coord (highZetaLabel j)⟩
    let active := decide (bases row coord = none)
    (active = true → ∀ j : Fin 4, μ (keys+2*j.val) = ((child j).1.val : ℤ) ∧
      μ (keys+(2*j.val+1)) = ((child j).2.val : ℤ)) →
    Meets lim P entry d [src,row.val,offsets,keys,(if active then 1 else 0),zeroCell,dst] μ 300
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        SameOutside μ out dst 5) := by
  intro ranking bases fallback lookup child active hChild
  let code (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).1.val else 0
  let pos (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).2.val else 0
  let offset (i : ℕ) := if hi : i < 4 then
    (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get (child ⟨i,hi⟩).1.castSucc else 0
  have hRank (j : Fin 4) :
      (lookup (Function.update (bases row) coord (some (highZetaLabel j)))).val =
        offset j.val+pos j.val := by
    simp only [lookup,offset,pos,dif_pos j.isLt]
    split
    · rfl
    · rename_i hbad
      exact (hbad (alignedBaseWithinCaps_update sites cap _
        (ranking.symm row).property coord (highZetaLabel j))).elim
  have hParent : src+row.val < lim.space := by have := row.isLt; omega
  refine (selectorHighZetaLinks_meets active code pos offset he hr hDepth hDst hParent
    hZero hSpace hSmall ((Nat.le_add_right ..).trans hOff) hKeysFit hKeys ?_).mono le_rfl ?_
  · intro hAct i hi
    let j : Fin 4 := ⟨i,hi⟩
    have hCell := (child j).1.isLt
    have hSlot := (lookup (Function.update (bases row) coord (some (highZetaLabel j)))).isLt
    rw [hRank j] at hSlot
    have hkeys := hChild hAct j
    simp only [code,pos,offset,dif_pos hi]
    refine ⟨by omega,?_,hkeys.1,hkeys.2,hOffsets (child j).1,?_⟩
    · unfold Outside Apart at *
      omega
    · simp only [offset,pos,j,dif_pos hi] at hSlot
      omega
  · rintro ret out ⟨hRet,hBase,hRows,hKeep⟩
    refine ⟨hRet,?_ ,hKeep⟩
    intro j
    cases j using Fin.cases with
    | zero => simpa only [Fin.val_zero,Nat.add_zero,highZetaRankAddress,Fin.cases_zero] using hBase
    | succ j =>
      have hRow := hRows j.val j.isLt
      simp only [Fin.val_succ,highZetaRankAddress,Fin.cases_succ,hRank j]
      simpa [active,Nat.add_assoc] using hRow

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[rows,src,offsets,keys,flags,zeroCell,dst]`. The sweep writes
five links per table row and reuses the mask-offset array. -/
def selectorHighZetaLinkSweepBody (pRow : ℕ) : Stmt :=
  .for 7 (v 0)
    (.call pRow [v 1,v 7,v 2,v 3 +' k 8 *' v 7,M (v 4 +' v 7),
      v 5,v 6 +' k 5 *' v 7] 8) ;;
  .set 0 (k 0)

def selectorHighZetaLinkSweepTime (S : ℕ) := 350*S+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A compressed slot either names its unique occupied copy or represents
a padded row. This is the semantic contract for a sparse gather table. -/
def selectorHighCompressedSlot {B : Type*} {width : ℕ}
    (copies : List B) (key : B → Fin width) (slot : Fin width) : Option B :=
  copies.find? fun b => key b == slot





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert compact zero-based ranks to positive affine address tags and
set the padded suffix to zero. The program only reads the compact prefix. -/
def selectorHighAxisTagsBody : Stmt :=
  .for 6 (v 0)
    (.ite (v 6 <' v 1)
      (.store (v 3 +' v 6) (v 4 +' v 5 *' M (v 2 +' v 6) +' k 1))
      (.store (v 3 +' v 6) (k 0))) ;;
  .set 0 (k 0)

def selectorHighAxisTagsTime (capacity : ℕ) : ℕ := 45*capacity+20

def selectorHighAxisTag (count base stride : ℕ) (rank : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < count then base+stride*rank i+1 else 0


/-- A padded tile axis is a compact slice of its occupied catalogue. -/
def selectorHighPaddedSlot {B : Type*} (entries : List B) (i : ℕ) : Option B :=
  entries[i]?



/-- Prepare the row and job axes from compact ranked streams. The row
stride is the number of jobs stored per redistributed coefficient row. -/
def selectorHighGroupedAxisTagsBody (pTag : ℕ) : Stmt :=
  .call pTag [v 0,v 1,v 2,v 3,v 4,v 5] 10 ;;
  .call pTag [v 6,v 7,v 8,v 9,k 0,k 1] 0

def selectorHighGroupedAxisTagsTime (rows cols : ℕ) : ℕ :=
  selectorHighAxisTagsTime rows+selectorHighAxisTagsTime cols+25


/-- Load an occupied group's compact slice from a CSR directory. The
slice may be empty. Its two bounds determine the live prefix of the
destination axis directly at runtime. -/
def selectorHighCSRAxisBody (pTag : ℕ) : Stmt :=
  .set 7 (M (v 2 +' v 1)) ;;
  .set 8 (M (v 2 +' v 1 +' k 1)) ;;
  .call pTag [v 0,v 8 -' v 7,v 3 +' v 7,v 4,v 5,v 6] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read the two grouped axes, expand their positive address tags, and
gather the padded rectangular high coefficient operand. -/
def selectorHighCSRInputsBody (pAxis pCompact : ℕ) : Stmt :=
  .call pAxis [v 0,v 2,v 3,v 4,v 5,v 6,v 7] 16 ;;
  .call pAxis [v 1,v 8,v 9,v 10,v 11,k 0,k 1] 16 ;;
  .call pCompact [v 0,v 1,v 5,v 11,v 12,v 13,v 14,v 15] 0

def selectorHighCSRInputsTime (rows cols : ℕ) : ℕ :=
  (selectorHighAxisTagsTime rows+40)+(selectorHighAxisTagsTime cols+40)+
    (rows*(34*cols+70)+110*(rows*cols)+140)+35







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run the CSR gather into its row-major scratch operand, then pack its
values into the rectangular kernel's contiguous tensor leaf order. -/
def selectorHighCSRTensorInputBody (pCSR pTensor : ℕ) : Stmt :=
  .call pCSR ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15].map v) 21 ;;
  .call pTensor [v 16,v 17,v 18,v 1,v 15,v 19,v 0 *' v 1,v 20] 0

def selectorHighCSRTensorInputTime (a b n : ℕ) : ℕ :=
  selectorHighCSRInputsTime (a^n) (b^n)+
    selectorTensorMapGenerateTime a b n+45*((a*b)^n)+130



/-- The tensor-indexed owner coefficient matrix represented by two compact
axes. A missing row or column marks padding. -/
def selectorHighCSRPaddedMatrix {B : Type*} {groups coeffs jobs a b n : ℕ}
    (width : Fin groups → ℕ) (copies : Fin groups → List B)
    (key : ∀ g, B → Fin (width g)) (source : B → Fin coeffs → Fin jobs → ℤ)
    (g : Fin groups) (c : Fin coeffs) (slots : ℕ → Option (Fin (width g)))
    (selected : ℕ → Option (Fin jobs)) : Matrix (Fin n → Fin a) (Fin n → Fin b) ℤ :=
  fun u v =>
    ((slots (finFunctionFinEquiv u).val).bind fun k =>
      (selected (finFunctionFinEquiv v).val).map fun fj =>
        compressedCoefficientMatrices width copies key source g c k fj).getD 0





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The bucket visitor supplies a context and a job index. Load that
job's immutable argument row and enter the shared three-stage pipeline. -/
def selectorHighCSRScheduleStepBody (pPipeline argc : ℕ) : Stmt :=
  .set 4 (v 0 +' k argc *' v 1) ;;
  .call pPipeline ((List.range argc).map fun i => M (v 4 +' k i)) 0

def selectorHighCSRScheduleLoadTime (argc : ℕ) : ℕ := 4*argc+12


/-- One fixed ABI is shared by all entries, although their shapes, matrix
values and stage fuel may vary. -/
structure SelectorHighCSRScheduleABI where
  pPipeline : ℕ
  pMeta : ℕ
  pLeft : ℕ
  pRight : ℕ
  discard : ℕ
  argc : ℕ
  metaArgs : List ℕ
  leftArgs : List ℕ
  rightArgs : List ℕ

namespace SelectorHighCSRScheduleABI

def stageTime (A : SelectorHighCSRScheduleABI) {w : ℕ}
    (J : SelectorTileScheduledJob w) (metaFuel leftFuel : ℕ) : ℕ :=
  selectorLightJobPipelineTime metaFuel leftFuel
    (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) A.metaArgs A.leftArgs A.rightArgs

def stepTime (A : SelectorHighCSRScheduleABI) {w : ℕ}
    (J : SelectorTileScheduledJob w) (metaFuel leftFuel : ℕ) : ℕ :=
  A.stageTime J metaFuel leftFuel+selectorHighCSRScheduleLoadTime A.argc

end SelectorHighCSRScheduleABI

/-- The actual high CSR stage supplies the right operand and its frame.
The other two stages have the exact descriptor and left-matrix contracts
used by the existing tile pipeline. -/
structure SelectorHighCSRScheduleStages {w : ℕ} (A : SelectorHighCSRScheduleABI)
    (J : SelectorTileScheduledJob w) (lim : Limits) (P : Program)
    (depth row metaFuel leftFuel : ℕ) (args : List ℤ) (μ : ℕ → ℤ) (saved : Set ℕ) : Prop where
  rowEnd : row+11 ≤ lim.space
  metaEnd : J.p.metadata.start+51 ≤ lim.space
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  metadata : Meets lim P A.pMeta (depth+1) (A.metaArgs.map (frame args)) μ metaFuel
    (fun _ out => J.LightDescriptorData lim out row ∧ ∀ z ∈ saved, out z = μ z)
  left : ∀ mem, J.LightDescriptorData lim mem row →
    Meets lim P A.pLeft (depth+1) (A.leftArgs.map (frame args)) mem leftFuel (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
        out (J.p.leftInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
      (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧ ∀ z ∈ saved, out z = mem z)
  right : ∀ mem, J.LightDescriptorData lim mem row →
    Meets lim P A.pRight (depth+1) (A.rightArgs.map (frame args)) mem
      (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
      (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
        out (J.p.rightInput+(finFunctionFinEquiv word).val) =
          selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
      (∀ z, J.LightDescriptorCell row z → out z = mem z) ∧
      (∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → out z = mem z) ∧
      ∀ z ∈ saved, out z = mem z)


/-- Schedule stage inputs and all earlier prepared jobs are stable across
the next preparation callback. -/
def selectorHighCSRScheduleSaved {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (rows : ℕ → ℕ) (immutable : Set ℕ) (j : ℕ) : Set ℕ :=
  immutable ∪ {z | ∃ i < j, (jobs i).LightPreparedCell (rows i) z}



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The sparse stream enumerates occupied selector cells as row-major
ranks. Clear the rectangular operand, then set those cells to one. -/
def selectorHighSelectorMarksBody : Stmt :=
  pass 4 (v 0) (v 3) (k 0) ;;
  .for 4 (v 1) (.store (v 3 +' M (v 2 +' v 4)) (k 1)) ;;
  .set 0 (k 0)

def selectorHighSelectorMarksTime (span live : ℕ) : ℕ :=
  13*span+35*live+35


/-- The common high selector uses one sparse mark pass followed by the
existing tensor packer. -/
def selectorHighSelectorInputBody (pMarks pTensor : ℕ) : Stmt :=
  .call pMarks [v 6,v 8,v 9,v 4] 10 ;;
  .call pTensor [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

def selectorHighSelectorInputTime (a b n live : ℕ) : ℕ :=
  selectorHighSelectorMarksTime ((a*b)^n) live+
    selectorTensorMapGenerateTime a b n+45*((a*b)^n)+120





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorHighConcreteMetadataTime {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
    selectorArenaInstallCoefficientsTime (J.p.coefficientWords J.F)+
    selectorJobDispatchRowTime+selectorJobScatterTime+640


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

/-- The data read by one fixed-ABI high job. These are addresses and
reference maps; their heap authenticity is carried by JobReady. -/
structure SelectorHighConcreteJobPlan {w : ℕ} (J : SelectorTileScheduledJob w) where
  pFormula : ℕ
  pGenerate : ℕ
  pShapes : ℕ
  pShape : ℕ
  pPlace : ℕ
  pEmit : ℕ
  pCoef : ℕ
  pRow : ℕ
  pScatter : ℕ
  scratch : ℕ
  live : ℕ
  leftScratch : ℕ
  leftMap : ℕ
  rank : ℕ → ℕ
  packed : Matrix (Fin J.p.depth → Fin J.p.inner) (Fin J.p.depth → Fin J.p.cols) ℤ
  keep : ℕ → Prop

/-- Per-job prerequisites after routing and encoding. The left and right
calls authenticate the sparse owner marks and the stored redistributed
coefficients, respectively. -/
structure SelectorHighConcreteJobReady {w : ℕ} {J : SelectorTileScheduledJob w}
    (plan : SelectorHighConcreteJobPlan J) (A : SelectorHighCSRScheduleABI)
    (lim : Limits) (P : Program) (d row : ℕ) (args : List ℤ)
    (μ : ℕ → ℤ) (saved : Set ℕ) : Prop where
  hRightMatrix : J.B = plan.packed
  hMetaArgs : A.metaArgs.map (frame args) = J.prepareArgs plan.scratch row
  hentry : P[A.pMeta]? = some (selectorArenaPrepareJobBody plan.pFormula plan.pRow plan.pScatter)
  hFormula : P[plan.pFormula]? = some (selectorArenaPrepareFormulaBody plan.pGenerate plan.pCoef)
  hGen : P[plan.pGenerate]? = some (selectorArenaGenerateMetadataBody plan.pShapes plan.pPlace)
  hShapes : P[plan.pShapes]? = some (selectorArenaShapesBody plan.pShape)
  hShape : P[plan.pShape]? = some selectorArenaShapeBody
  hPlace : P[plan.pPlace]? = some (selectorArenaMetadataFromShapesBody plan.pEmit)
  hEmit : P[plan.pEmit]? = some selectorArenaMetadataBody
  hCoef : P[plan.pCoef]? = some (selectorArenaInstallCoefficientsBody (J.p.coefficientWords J.F))
  hRow : P[plan.pRow]? = some selectorJobDispatchRowBody
  hScatter : P[plan.pScatter]? = some selectorJobScatterBody
  hScratch : plan.scratch+9 ≤ lim.space
  hArena : J.p.endAddress ≤ lim.space
  hRowPlace : row+11 ≤ J.p.start
  hScatterPlace : J.scatter.desc.toNat+6 ≤ J.p.start
  hApart : Apart row 11 J.scatter.desc.toNat 6
  hCoefficient : ∀ z ∈ J.p.coefficientWords J.F, |z| ≤ lim.word
  hAbi : ∀ z ∈ J.dispatchRowArgs row, |z| ≤ lim.word
  hBase : |J.scatter.base| ≤ lim.word
  hSavedClear : ∀ z ∈ saved,
      Outside plan.scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z
  hIds : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  hOffsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
      μ (J.offsets+J.request j).toNat = J.offset j
  hRouteClear : ∀ j < J.b.count, ∀ z,
      z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat →
      Outside plan.scratch 9 z ∧ Outside J.p.metadata.start 51 z ∧
      Outside J.p.leftCoef (J.p.coefficientWords J.F).length z ∧ Outside row 11 z ∧
      Outside J.scatter.desc.toNat 6 z
  hRowEnd : row+11 ≤ lim.space
  hMetaEnd : J.p.metadata.start+51 ≤ lim.space
  hScatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  hLeftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  hRightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  hLeftMatrix : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
      selectorTraceReadMatrices J.A J.B (Sum.inl word) =
        if ∃ i < plan.live, plan.rank i = selectorTensorRowMajor word then 1 else 0
  hLeftFrame : ∀ z, J.LightDescriptorCell row z ∨ z ∈ saved →
      Outside plan.leftScratch (J.p.leftWidth^J.p.depth) z ∧
      Outside plan.leftMap (J.p.leftWidth^J.p.depth) z ∧
      Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z
  hLeftRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pLeft (d+1) (A.leftArgs.map (frame args)) mem
        (selectorHighSelectorInputTime J.p.rows J.p.inner J.p.depth plan.live) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
            out (J.p.leftInput+(finFunctionFinEquiv word).val) =
              if ∃ i < plan.live, plan.rank i = selectorTensorRowMajor word then 1 else 0) ∧
          ∀ z, Outside plan.leftScratch (J.p.leftWidth^J.p.depth) z →
            Outside plan.leftMap (J.p.leftWidth^J.p.depth) z →
            Outside J.p.leftInput (J.p.leftWidth^J.p.depth) z → out z = mem z)
  hRightDescKeep : ∀ z, J.LightDescriptorCell row z → plan.keep z
  hRightLeftKeep : ∀ z, J.p.leftInput ≤ z → z < J.p.leftInput+J.p.leftWidth^J.p.depth → plan.keep z
  hRightSavedKeep : ∀ z ∈ saved, plan.keep z
  hRightRun : ∀ mem, J.LightDescriptorData lim mem row →
      Meets lim P A.pRight (d+1) (A.rightArgs.map (frame args)) mem
        (selectorHighCSRTensorInputTime J.p.inner J.p.cols J.p.depth) (fun _ out =>
          (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
            out (J.p.rightInput+(finFunctionFinEquiv word).val) =
              selectorTraceReadMatrices
                (0 : Matrix (Fin J.p.depth → Fin 1) (Fin J.p.depth → Fin J.p.inner) ℤ)
                plan.packed (Sum.inr word)) ∧
          ∀ z, plan.keep z → out z = mem z)




/-- A uniform coefficient for the actual three-stage visitor with a
fixed tensor formula and a fixed argument layout. -/
def selectorHighConcreteVisitCoeff (A : SelectorHighCSRScheduleABI) (i k j rank : ℕ) : ℕ :=
  105+(94*i*k+60*i+105)+(94*k*j+60*k+105)+1510+
  (9*(rank*(i*k)+rank*(k*j)+(i*j)*rank)+2+180+selectorArenaMetadataTime+
    selectorJobDispatchRowTime+selectorJobScatterTime+640+
    A.metaArgs.length+A.leftArgs.length+A.rightArgs.length+4*A.argc+18)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Translate a grouped occurrence slice to original request IDs. Store
the offset at the same original ID that the raw scatter consumes. Only
occupied entries of the offset region are written. -/
def selectorHighJobRouteBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' k 2 *' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 4 +' v 7) (v 9) ;;
    .store (v 5 +' v 9) (v 10)) ;;
  .set 0 (k 0)

def selectorHighJobRouteTime (count : ℕ) : ℕ := 85*count+20







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Gather the authenticated row-major tensor ranks of one owner bucket. -/
def selectorHighOwnerMarksBody : Stmt :=
  .for 5 (v 0) (
    .set 6 (M (v 1 +' v 5)) ;;
    .store (v 3 +' v 5) (M (v 2 +' v 6))) ;;
  .set 0 (k 0)

def selectorHighOwnerMarksTime (count : ℕ) : ℕ := 48*count+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read an occurrence ID and its paired rank columns, then emit a row-major mark. -/
def selectorHighPairedMarksBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (M (v 1 +' v 7)) ;;
    .set 9 (M (v 2 +' v 8)) ;;
    .set 10 (M (v 3 +' v 8)) ;;
    .store (v 4 +' v 7) (v 9 *' v 5 +' v 10)) ;;
  .set 0 (k 0)

def selectorHighPairedMarksTime (count : ℕ) : ℕ := 80*count+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch


/-- Emit one inner key per anchor and retain duplicates if different
anchors compress to the same key. The size is the anchor count, irrespective
of the number of keys in the rectangular tensor. -/
def selectorHighAnchorInnerKeys {Anchor B : Type*}
    (anchors : List Anchor) (base : Anchor → B) (key : B → ℕ) : List ℕ :=
  anchors.map (key ∘ base)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- For one subset, visit every packed base-four labeling in rank order.
The callback receives [support length, support pointer, label rank, context]. -/
def selectorHighAnchorLabelsBody (pEmit : ℕ) : Stmt :=
  .for 4 (v 0) (.call pEmit [v 1,v 2,v 4,v 3] 5) ;;
  .set 0 (k 0)

def selectorHighAnchorLabelsTime (order work : ℕ) : ℕ :=
  4^order*(work+18)+20


/-- Adapt the existing subset callback ABI. The context starts with the
fixed label count and remains available to the emit callback. -/
def selectorHighAnchorSubsetBody (pLabels : ℕ) : Stmt :=
  .call pLabels [M (v 2),v 0,v 1,v 2] 0


def selectorHighAnchorVisitTime (n order work : ℕ) : ℕ :=
  16*order+n.choose order*(selectorHighAnchorLabelsTime order work+60*order+145)+65


/-- The two loop counters index the anchor type bijectively. The
support equivalence uses the same sorted coordinates as the RAM visitor. -/
noncomputable def selectorHighAnchorLoopEquiv (n order : ℕ) :
    Fin (n.choose order) × Fin (4^order) ≃ AlignedHighBoxKey (Fin n) order := by
  let support : Fin (n.choose order) ≃ Set.powersetCard (Fin n) order :=
    ((SelectorSubset.enumerate n order).toEquiv.trans
      (SelectorSubset.embeddingEquiv n order)).trans Set.powersetCard.ofFinEmbEquiv
  let label : Fin 4 ≃ Bool × Bool :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)
  let labels (s : Set.powersetCard (Fin n) order) :
      Fin (4^order) ≃ (s.val → Bool × Bool) :=
    finFunctionFinEquiv.symm.trans
      (Equiv.arrowCongr (Set.powersetCard.orderIsoOfFin s).toEquiv label)
  exact (Equiv.prodCongr support (Equiv.refl _)).trans
    (Equiv.sigmaEquivProdOfEquiv fun s => (labels s).symm).symm

section

open APSP.PriceCertificate



end

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Resolve one private support coordinate, extract the least significant
base-four label, and install its positive code in a copied query word.
The quotient is returned for the next support coordinate. -/
def selectorHighAnchorDigitBody (pDiv : ℕ) : Stmt :=
  .set 7 (v 3 +' M (v 2 +' v 1)) ;;
  .call pDiv [v 0,k 4,v 4,v 5,v 6,v 7] 0 ;;
  .store (v 7) (M (v 7) +' k 1)

def selectorHighAnchorDigitTime (rank bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank 4 bits+25


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Visit the support in increasing order, threading the quotient through
the packed label stream. -/
def selectorHighAnchorWordLoopBody (pDigit : ℕ) : Stmt :=
  .for 8 (v 0) (
    .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7] 1) ;;
  .set 0 (k 0)

def selectorHighAnchorWordLoopTime (count tick : ℕ) : ℕ := count*(tick+25)+20


/-- Copy the authenticated query, then install every anchor digit. -/
def selectorHighAnchorWordBody (pCopy pLoop : ℕ) : Stmt :=
  .call pCopy [v 9,v 4,v 8] 10 ;;
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

def selectorHighAnchorDigitBudget (V bits : ℕ) : ℕ  :=
  43*(Nat.log 2 (V+1)+1)+exactQuotientTime bits+94



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Least eligible code in one bounded block. Initialize with an upper
sentinel, and encode every ineligible candidate by the same sentinel. -/
def selectorHighOwnerMinimumBody : Stmt :=
  .for 3 (v 0) (
    .set 4 (M (v 1 +' v 3)) ;;
    .ite (v 4 <' v 2) (.set 2 (v 4)) .skip) ;;
  .set 0 (v 2)

def selectorHighOwnerPrefixMin (value : ℕ → ℕ) (sentinel : ℕ) : ℕ → ℕ
  | 0 => sentinel
  | i+1 => min (value i) (selectorHighOwnerPrefixMin value sentinel i)

def selectorHighOwnerMinimumTime (count : ℕ) : ℕ := 38*count+20





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The sampled eligible mask table for one fixed numerical profile. -/
def eligibleMasks (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool)) :
    Finset (Fin (2^Fintype.card I)) :=
  letI : DecidablePred (fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
      (alignedBasePrivateSites base) ((alignedMaskCode (I := I)).symm m) p.remove p.add) :=
    fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  p.sampleMasks.filter fun m => AlignedOwnerMaskEligible (alignedBasePrivateSites query)
    (alignedBasePrivateSites base) ((alignedMaskCode (I := I)).symm m) p.remove p.add

/-- The sampled eligible label table is evaluated at the chosen mask. -/
def eligibleLabels (p : AlignedLocalOwnerProfile I) (query base : I → Option (Bool × Bool))
    (m : Fin (2^Fintype.card I)) : Finset ℕ :=
  let mask := (alignedMaskCode (I := I)).symm m
  (p.sampleLabels m).filter fun l =>
    alignedBasePrivateSites (alignedIndexedOwnerWord mask l) = mask ∧
    (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask l) base true).card =
      p.privateChanges ∧
    (alignedOwnerRelabelSites query (alignedIndexedOwnerWord mask l) base false).card =
      p.ordinaryChanges


end AlignedLocalOwnerProfile


namespace AlignedLocalOwnerProfile

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- A small block table can cache the whole owner search by its local
query/base word pair. These are exactly the five-letter word pairs and
there are no global owner tuples among the table axes. -/
theorem ownerLookupCard :
    Fintype.card ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool))) =
      25^Fintype.card I := by
  rw [Fintype.card_prod, Fintype.card_fun, ← mul_pow]
  simp

/-- Cache local canonical owners once for a fixed sampled numerical profile. -/
noncomputable def ownerLookupTable (p : AlignedLocalOwnerProfile I) :
    Vector (Option (Fin (2^Fintype.card I) × ℕ)) (25^Fintype.card I) :=
  let index := (Fintype.equivFin ((I → Option (Bool × Bool)) × (I → Option (Bool × Bool)))).trans
    (finCongr (ownerLookupCard (I := I)))
  Vector.ofFn fun i =>
    let words := index.symm i
    p.prepareOwner words.1 words.2


end AlignedLocalOwnerProfile

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Base-five word coding used by the fixed local lookup. -/
def selectorHighOwnerWordEquiv (size : ℕ) :
    (Fin size → Option (Bool × Bool)) ≃ Fin (5^size) :=
  let letter : Fin 5 ≃ Option (Bool × Bool) :=
    (finSuccEquiv 4).trans (Equiv.optionCongr
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
  (Equiv.arrowCongr (Equiv.refl _) letter.symm).trans finFunctionFinEquiv

/-- Native return code uses zero for an absent owner. -/
def selectorHighOwnerReturnCode {m : ℕ} : Option (Fin m × ℕ) → ℕ
  | none => 0
  | some (mask,label) => Nat.pair mask.val label+1

/-- Index a local owner table by the row-major pair of base-five codes. -/
def selectorHighOwnerTableLookupBody : Stmt :=
  .set 0 (M (v 3 +' (v 0 *' v 2 +' v 1)))


theorem selectorHighOwnerReturnCode_injective {m : ℕ} :
    Function.Injective (@selectorHighOwnerReturnCode m) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => simp [selectorHighOwnerReturnCode] at h
  | some a =>
    cases b with
    | none => simp [selectorHighOwnerReturnCode] at h
    | some b =>
      obtain ⟨am,al⟩ := a
      obtain ⟨bm,bl⟩ := b
      simp only [selectorHighOwnerReturnCode, Nat.add_right_cancel_iff] at h
      obtain ⟨hm,hl⟩ := Nat.pair_eq_pair.mp h
      cases Fin.ext hm
      cases hl
      rfl

/-- Adapt the local owner table to the gate's three arguments. Query and
base words have cached base-five indices immediately before their first
letter. The context supplies the table width and address. -/
def selectorHighOwnerContextLookupBody (pLookup : ℕ) : Stmt :=
  .call pLookup [M (v 0 -' k 1),M (v 1 -' k 1),M (v 2),M (v 2 +' k 1)] 0


/-- Appending one local owner digit in its own radix avoids allocating a
uniform digit range for blocks with smaller owner catalogs. -/
def selectorHighBlockOwnerCode (radix digit : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => selectorHighBlockOwnerCode radix digit n * radix n + digit n


theorem selectorHighBlockOwnerCode_injective (radix left right : ℕ → ℕ) (n : ℕ)
    (hLeft : ∀ i < n, left i < radix i) (hRight : ∀ i < n, right i < radix i)
    (hCode : selectorHighBlockOwnerCode radix left n =
      selectorHighBlockOwnerCode radix right n) :
    ∀ i < n, left i = right i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hL := hLeft n (Nat.lt_succ_self n)
    have hR := hRight n (Nat.lt_succ_self n)
    simp only [selectorHighBlockOwnerCode] at hCode
    have hLast := congrArg (· % radix n) hCode
    have hDigit : left n = right n := by
      simpa [Nat.add_mod, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt hR] using hLast
    rw [hDigit, Nat.add_right_cancel_iff] at hCode
    have hPrev := (Nat.mul_right_cancel_iff (by omega : 0 < radix n)).mp hCode
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hLt
    · exact hDigit
    · exact ih (fun j hj => hLeft j (Nat.lt_succ_of_lt hj))
        (fun j hj => hRight j (Nat.lt_succ_of_lt hj)) hPrev i hLt

/-- Each descriptor gives the query and base offsets, the local owner
context address, and the radix for that block. -/
def selectorHighBlockOwnerBody (pLocal blocks : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .for 3 (k blocks) (
    .set 6 (v 2 +' k 4 *' v 3) ;;
    .call pLocal [v 0 +' M (v 6),v 1 +' M (v 6 +' k 1),M (v 6 +' k 2)] 5 ;;
    .set 4 (v 4 *' M (v 6 +' k 3) +' v 5)) ;;
  .set 0 (v 4)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Evaluate the local owner for every base code at a fixed query code.
The evaluator receives [query code, base code, profile context]. -/
def selectorHighOwnerTableRowBody (pEval : ℕ) : Stmt :=
  .for 4 (v 0) (
    .call pEval [v 1,v 4,v 2] 5 ;;
    .store (v 3 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def selectorHighOwnerTableRowTime (width tick : ℕ) : ℕ := width*(tick+30)+20


/-- Write the entire block table in the same row-major order as lookup. -/
def selectorHighOwnerTableFillBody (pRow : ℕ) : Stmt :=
  .for 3 (v 0) (
    .call pRow [v 0,v 3,v 1,v 2 +' (v 3 *' v 0)] 4) ;;
  .set 0 (k 0)

def selectorHighOwnerTableFillTime (width tick : ℕ) : ℕ :=
  width*(selectorHighOwnerTableRowTime width tick+25)+20




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Test each candidate with a read-only callback, keeping the minimum
eligible code in a register. The sentinel denotes rejection. -/
def selectorHighOwnerScanBody (pTest : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pTest [v 2,v 3,v 4,v 5] 6 ;;
    .ite (v 6 <' v 1) (.set 1 (v 6)) .skip) ;;
  .set 0 (v 1)

def selectorHighOwnerScanTime (count tick : ℕ) : ℕ := count*(tick+40)+20

theorem selectorHighOwnerScan_meets {lim : Limits} {P : Program}
    {d entry pTest count query base ctx sentinel tick : ℕ} {μ : ℕ → ℤ} (value : ℕ → ℕ)
    (he : P[entry]? = some (selectorHighOwnerScanBody pTest))
    (hDepth : d < lim.depth) (hCount : (count : ℤ) ≤ lim.word)
    (hSentinel : (sentinel : ℤ) ≤ lim.word)
    (hWord : ∀ i < count, value i ≤ sentinel)
    (hTest : ∀ i < count, Meets lim P pTest (d+1) [query,base,ctx,i] μ tick
      (fun ret out => ret = (value i : ℤ) ∧ out = μ)) :
    Meets lim P entry d [count,sentinel,query,base,ctx] μ (selectorHighOwnerScanTime count tick)
      (fun ret out => ret = (selectorHighOwnerPrefixMin value sentinel count : ℤ) ∧ out = μ) := by
  let best := selectorHighOwnerPrefixMin value sentinel
  let args (i : ℕ) (scratch : ℤ) : List ℤ := [count,best i,query,base,ctx,i,scratch]
  let I (i : ℕ) (σ : State) := ∃ scratch, σ = ⟨frame (args i scratch),μ⟩
  have hBest (i : ℕ) : best i ≤ sentinel := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change min (value i) (best i) ≤ sentinel
      exact (min_le_right _ _).trans ih
  apply Meets.of_body he
  unfold selectorHighOwnerScanBody selectorHighOwnerScanTime
  refine Ends.pieceThen (T₁ := count*(tick+40)+10)
    (Ends.for (Q := I count) I count (tick+30) ?_ ?_ ?_ ?_ hCount ?_) ?_ ?_
  · refine ⟨0,?_⟩
    rw [update_frame_setLocal]
    change State.mk (frame (setLocal [↑count,↑sentinel,↑query,↑base,↑ctx] 5 0)) μ =
      State.mk (frame [↑count,↑sentinel,↑query,↑base,↑ctx,0,0]) μ
    rw [show setLocal ([↑count,↑sentinel,↑query,↑base,↑ctx] : List ℤ) 5 0 =
      [↑count,↑sentinel,↑query,↑base,↑ctx,0] by rfl]
    exact congrArg (fun z => State.mk z μ) (frame_append_zeros _ 1).symm
  · intro i _ hi _ h
    obtain ⟨scratch,rfl⟩ := h
    have hLe := hWord i hi
    have hb := hBest i
    have hv : (value i : ℤ) ≤ lim.word := by omega
    have hCall := hTest i hi
    light_call hCall using args with ret mid hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hlt
      have hz : (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hlt
      have hEq : best (i+1) = value i := min_eq_left (by exact_mod_cast hz.le)
      refine Ends.setTo (value i : ℤ) ?_ (by light_side [args]) (by light_time)
      refine ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
    · intro hn
      have hz : ¬ (value i : ℤ) < (best i : ℤ) := by
        simpa [args,Cond.Holds,Expr.val,Op.eval] using hn
      have hEq : best (i+1) = best i := min_eq_right (by exact_mod_cast le_of_not_gt hz)
      refine Ends.skip ⟨by simp [args,setLocal],(value i : ℤ),?_⟩
      simp [args,hEq,setLocal,update_frame_setLocal]
  · intro _ _ h
    exact h
  · intro i _ _ _ h
    obtain ⟨scratch,rfl⟩ := h
    light_side [args]
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left count (show 1+(tick+30)+7 ≤ tick+40 by omega)
    omega
  · intro _ h
    obtain ⟨scratch,rfl⟩ := h
    have h := hBest count
    exact Ends.setTo (best count : ℤ) ⟨rfl,rfl⟩
      (by light_side [args]) (by light_time)
  · omega


/-- The owner selector first minimizes sampled eligible masks. Label
search is then restricted to that mask, even if its eligible labels are empty. -/
def selectorHighOwnerEvalBody (pMask pLabel : ℕ) : Stmt :=
  .call pMask [v 0,v 1,v 2] 3 ;;
  .ite (v 3 =' M (v 2)) (.set 0 (k 0)) (.call pLabel [v 0,v 1,v 2,v 3] 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def ownerMaskBit (b : Bool) : ℤ := if b then 1 else 0

/-- Compute the three eligibility indicators for one site. This makes
one fixed read-only callback for each point of the candidate mask scan. -/
def selectorHighOwnerMaskSiteBody : Stmt :=
  .set 0 (v 2 *' (k 1 -' v 0) +'
    k 2 *' (v 1 *' (k 1 -' v 2)) +'
    k 4 *' (v 2 *' (k 1 -' v 1)))

def selectorHighOwnerMaskSiteCode (query base owner : Bool) : ℤ :=
  ownerMaskBit (owner && !query) + 2*ownerMaskBit (base && !owner) +
    4*ownerMaskBit (owner && !base)



/-- Return 1 for a relabel at a query-private site, 2 for a relabel
at a query-ordinary site, or zero when the retained letters agree. -/
def selectorHighOwnerLabelSiteBody : Stmt :=
  .ite (v 1 =' k 0) (.set 0 (k 0))
    (.ite (v 2 =' k 0) (.set 0 (k 0))
      (.ite (v 1 =' v 2) (.set 0 (k 0))
        (.ite (v 0 =' k 0) (.set 0 (k 1)) (.set 0 (k 2)))))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Read three decoded words in step and reduce their caller-chosen site scores. -/
def selectorHighOwnerSiteFoldBody (pSite : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 4 (v 0) (
    .call pSite [M (v 1 +' v 4),M (v 2 +' v 4),M (v 3 +' v 4)] 6 ;;
    .set 5 (v 5 +' v 6)) ;;
  .set 0 (v 5)

def selectorHighOwnerSiteFoldTime (size tick : ℕ) : ℕ := size*(tick+45)+30


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Extract one packed catalog digit at an explicitly supplied place.
The only low-memory write is the caller's designated scratch cell. -/
def selectorHighOwnerCatalogDigitBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .call pDiv [v 7,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (M (v 6))

def selectorHighOwnerCatalogDigitTime (rank place radix bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank place bits+
    selectorNatDivmodTime (rank/place) radix bits+35

theorem selectorHighOwnerCatalogDigit_meets
    {lim : Limits} {P : Program}
    {d entry pDiv pMod pQuot rank place radix fr powers bits tmp V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hd : d+1 < lim.depth)
    (hPlace : Emod.Pre lim place V fr) (hRadix : Emod.Pre lim radix V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hPlaceWord : (place : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hTmp : tmp < fr) (hDisjoint : Outside powers bits tmp) :
    Meets lim P entry d [rank,place,radix,fr,powers,bits,tmp] μ
      (selectorHighOwnerCatalogDigitTime rank place radix bits) (fun ret out =>
        ret = ((rank/place%radix : ℕ) : ℤ) ∧
        out tmp = ((rank/place%radix : ℕ) : ℤ) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  have hS := hPlace.space
  have hW := hPlace.word
  have hF := hPlace.free
  have hR := hRadix.word
  have hQ := Nat.div_le_self rank place
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDigitBody selectorHighOwnerCatalogDigitTime
  have hFirst := selectorNatDivmod_meets (d := d+1) hDiv hm hq (by omega)
    hPlace hRank (hQ.trans_lt hBits) hPlaceWord hPow hRegion hTmp
  light_call hFirst with quo mid hPost
  obtain ⟨rfl,_,hKeep⟩ := hPost
  have hPow' : Seg mid powers (powList 2 bits) := by
    apply hPow.congr
    intro j hj
    rw [length_powList] at hj
    exact hKeep _ (by omega) (by unfold Outside at hDisjoint; omega)
  have hSecond := selectorNatDivmod_meets (d := d+1) hDiv hm hq (by omega)
    hRadix (hQ.trans hRank) ((Nat.div_le_self _ _).trans_lt (hQ.trans_lt hBits))
    hRadixWord hPow' hRegion hTmp
  light_call hSecond with quo out hPost
  obtain ⟨rfl,hDigit,hKeep'⟩ := hPost
  have hDigitFit := (Nat.mod_le (rank/place) radix).trans (hQ.trans hRank)
  refine Ends.setTo (((rank/place%radix : ℕ) : ℤ)) ?_ (by light_side [hDigit]) (by light_time)
  exact ⟨rfl,hDigit,fun i hi hne => (hKeep' i hi hne).trans (hKeep i hi hne)⟩

/-- Base-five catalog digits use the same place order as the native
word rank. In particular zero decodes to the private marker. -/
theorem selectorHighOwnerWordEquiv_digit (size : ℕ) (rank : Fin (5^size)) (i : Fin size) :
    let label : Fin 5 ≃ Option (Bool × Bool) :=
      (finSuccEquiv 4).trans (Equiv.optionCongr
        (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
    (label.symm ((selectorHighOwnerWordEquiv size).symm rank i)).val =
      rank.val/5^i.val%5 := by
  intro label
  change (label.symm (label (finFunctionFinEquiv.symm rank i))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The compressed key hides base labels precisely at the owner's private
sites. The base-private mask is retained independently. -/
def selectorHighVisibleLabelBody : Stmt :=
  .ite (v 1 =' k 0) (.set 0 (k 0)) .skip


/-- Zero is the private-site marker and ordinary labels occupy cells one
through four. -/
def selectorHighAnchorLetterCode : Option (Bool × Bool) → ℤ
  | none => 0
  | some p => ((finProdFinEquiv (finTwoEquiv.symm p.1,finTwoEquiv.symm p.2)).val : ℤ)+1

@[simp] theorem selectorHighAnchorLetterCode_eq_zero (x : Option (Bool × Bool)) :
    selectorHighAnchorLetterCode x = 0 ↔ x = none := by
  cases x with
  | none => simp [selectorHighAnchorLetterCode]
  | some p =>
    have h : 0 ≤ ((finProdFinEquiv (finTwoEquiv.symm p.1,finTwoEquiv.symm p.2)).val : ℤ) := by
      positivity
    simp [selectorHighAnchorLetterCode]
    omega


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one packed catalog word into a contiguous native row. Each
digit extraction writes directly to its final cell. -/
def selectorHighOwnerCatalogDecodeBody (pDigit : ℕ) : Stmt :=
  .for 8 (v 0) (
    .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7 +' v 8] 9) ;;
  .set 0 (k 0)

def selectorHighOwnerCatalogDecodeTime (size tick : ℕ) : ℕ := size*(tick+30)+20

def selectorHighOwnerCatalogDigitBudget (V bits : ℕ) : ℕ :=
  2*(43*(Nat.log 2 (V+1)+1)+34+exactQuotientTime bits+35)+35

theorem selectorHighOwnerCatalogDigitTime_le {rank place radix bits V : ℕ}
    (h : rank ≤ V) :
    selectorHighOwnerCatalogDigitTime rank place radix bits ≤
      selectorHighOwnerCatalogDigitBudget V bits := by
  unfold selectorHighOwnerCatalogDigitTime selectorHighOwnerCatalogDigitBudget
    selectorNatDivmodTime emodTime
  have hPlace := emodRounds_le (M := place) h
  have hRadix := emodRounds_le (M := radix) ((Nat.div_le_self rank place).trans h)
  omega

theorem selectorHighOwnerCatalogDecode_meets {lim : Limits} {P : Program}
    {d entry pDigit pDiv pMod pQuot size rank places radix fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth)
    (hPlaces : ∀ i < size, Emod.Pre lim (radix^i) V fr)
    (hRadix : Emod.Pre lim radix V fr)
    (hRank : rank ≤ V) (hBits : rank < 2^bits)
    (hPlaceWord : ∀ i < size, ((radix^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (radix : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFit : places+size ≤ fr) (hDst : dst+size ≤ fr)
    (hSepPowers : Apart dst size powers bits) (hSepPlaces : Apart dst size places size)
    (hData : ∀ i < size, μ (places+i) = ((radix^i : ℕ) : ℤ)) :
    Meets lim P entry d [size,rank,places,radix,fr,powers,bits,dst] μ
      (selectorHighOwnerCatalogDecodeTime size (selectorHighOwnerCatalogDigitBudget V bits))
      (fun _ out =>
        (∀ i < size, out (dst+i) = ((rank/radix^i%radix : ℕ) : ℤ)) ∧
        ∀ j < fr, Outside dst size j → out j = μ j) := by
  let tick := selectorHighOwnerCatalogDigitBudget V bits
  let inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (dst+j) = ((rank/radix^j%radix : ℕ) : ℤ)) ∧
    ∀ j < fr, Outside dst size j → mem j = μ j
  have hSpace := hRadix.space
  have hScratch := hRadix.free
  have hSize : (size : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighOwnerCatalogDecodeBody selectorHighOwnerCatalogDecodeTime
  change Ends lim P d _ _ (size*(tick+30)+20) _
  refine Ends.next (size*(tick+30)+10)
    (Ends.forScratch [9] inv size (tick+20) ⟨by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hSize ?_) ?_
  · intro i loc mem hi h
    have hPlace := hPlaces i hi
    have hPlaceW := hPlace.word
    have hAddr : ((places : ℤ)+i).toNat = places+i := by omega
    have hRead := (h.2 (places+i) (by omega)
      (by unfold Apart Outside at *; omega)).trans (hData i hi)
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro j hj
      rw [length_powList] at hj
      exact h.2 _ (by omega) (by unfold Outside Apart at *; omega)
    have hTemp : Outside powers bits (dst+i) := by unfold Outside Apart at *; omega
    have hCall := (selectorHighOwnerCatalogDigit_meets (d := d+1) (tmp := dst+i)
      hDigit hDiv hm hq (by omega) hPlace hRadix hRank hBits
      (hPlaceWord i hi) hRadixWord hPow' hRegion (by omega) hTemp).mono
        (selectorHighOwnerCatalogDigitTime_le hRank) (fun _ _ hp => hp)
    refine Ends.callTo hCall ?_ (by light_side [hAddr,hRead,Nat.cast_add]) (by omega) (by light_time)
    rintro _ out ⟨_,hValue,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
      · exact hValue
      · exact (hFrame _ (by omega) (by omega)).trans (h.1 j hj')
    · intro z hz hout
      exact (hFrame _ hz (by unfold Outside at hout; omega)).trans (h.2 z hz hout)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left size (show 1+(tick+20)+7 ≤ tick+30 by omega)
    omega
  · omega

/-- Decode the complete rank catalog to fixed-width consecutive rows. -/
def selectorHighOwnerCatalogDecodeBatchBody (pRow : ℕ) : Stmt :=
  .for 9 (v 0) (
    .call pRow [v 1,M (v 2 +' v 9),v 3,v 4,v 5,v 6,v 7,v 8 +' v 9 *' v 1] 10) ;;
  .set 0 (k 0)

def selectorHighOwnerCatalogDecodeBatchTime (count size V bits : ℕ) : ℕ :=
  count*(selectorHighOwnerCatalogDecodeTime size (selectorHighOwnerCatalogDigitBudget V bits)+35)+20


/-- The base-five native row matches the letter convention of the
decoded-word quota checker. -/
theorem selectorHighOwnerCatalogDecode_letter (size : ℕ)
    (word : Fin size → Option (Bool × Bool)) (i : Fin size) :
    ((((selectorHighOwnerWordEquiv size) word).val/5^i.val%5 : ℕ) : ℤ) =
      selectorHighAnchorLetterCode (word i) := by
  let letter : Fin 5 ≃ Option (Bool × Bool) :=
    (finSuccEquiv 4).trans (Equiv.optionCongr
      (finProdFinEquiv.symm.trans (Equiv.prodCongr finTwoEquiv finTwoEquiv)))
  have code (a : Option (Bool × Bool)) :
      ((letter.symm a).val : ℤ) = selectorHighAnchorLetterCode a := by
    change ((letter.symm a).val : ℤ) = _
    revert a
    decide
  have hd := selectorHighOwnerWordEquiv_digit size ((selectorHighOwnerWordEquiv size) word) i
  change (letter.symm ((selectorHighOwnerWordEquiv size).symm
    ((selectorHighOwnerWordEquiv size) word) i)).val = _ at hd
  rw [Equiv.symm_apply_apply] at hd
  rw [← hd,code]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

theorem selectorAlignedWordRank_eq_native {A : Type*} {radix n : ℕ}
    (digit : A ≃ Fin radix) (w : Fin n → A) :
    alignedWordRank digit n w = finFunctionFinEquiv (fun i => digit (w i)) := by
  induction n with
  | zero =>
    exact @Subsingleton.elim _ ((finCongr (pow_zero radix)).subsingleton) _ _
  | succ n ih =>
    apply Fin.ext
    have hWord : (fun i => digit (w i)) =
      Fin.cons (digit (w 0)) (fun i => digit (w i.succ)) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [hWord,selectorRadix_cons,← ih (fun i => w i.succ)]
    simp [alignedWordRank,finProdFinEquiv]
    exact Or.inl rfl


theorem selectorAlignedMaskCode_fin_eq (n : ℕ) (mask : Finset (Fin n)) :
    ((alignedMaskCode (I := Fin n)) mask).val =
      (finFunctionFinEquiv (fun i : Fin n => finTwoEquiv.symm (decide (i ∈ mask)))).val := by
  let ordered : Fin n ≃ Fin (Fintype.card (Fin n)) :=
    (Equiv.subtypeUnivEquiv (p := fun i : Fin n => i ∈ (Finset.univ : Finset (Fin n)))
      (fun _ => Finset.mem_univ _)).symm.trans
      ((Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv)
  have hOrd (j : Fin (Fintype.card (Fin n))) : ordered.symm j = j.cast (Fintype.card_fin n) := by
    have hc : (Finset.univ : Finset (Fin n)).card = Fintype.card (Fin n) := Finset.card_univ
    have hEq := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n)))
      hc (f := fun j => j.cast (Fintype.card_fin n)) (fun _ => Finset.mem_univ _)
      (fun _ _ h => h)
    exact congrFun hEq.symm j
  change (alignedWordRank finTwoEquiv.symm _ (fun j => decide (ordered.symm j ∈ mask))).val = _
  rw [selectorAlignedWordRank_eq_native]
  simp_rw [hOrd]
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
  exact Fintype.sum_equiv (finCongr (Fintype.card_fin n)) _ _ (fun i => rfl)


theorem selectorAlignedMaskCode_digit (n : ℕ) (mask : Finset (Fin n)) (i : Fin n) :
    ((alignedMaskCode (I := Fin n)) mask).val/2^i.val%2 =
      if i ∈ mask then 1 else 0 := by
  rw [selectorAlignedMaskCode_fin_eq]
  let w (j : Fin n) := finTwoEquiv.symm (decide (j ∈ mask))
  have h : (finFunctionFinEquiv.symm (finFunctionFinEquiv w) i).val = (w i).val := by
    rw [Equiv.symm_apply_apply]
  change _ = if i ∈ mask then 1 else 0
  change (finFunctionFinEquiv w).val/2^i.val%2 = (w i).val at h
  rw [h]
  by_cases hi : i ∈ mask <;> simp [w,hi,finTwoEquiv]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Consume a least-significant-first native digit array and return its
positional rank. ABI `[length,radix,digits]`. -/
def selectorHighZetaPackDigitsBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 1) ;;
  .for 5 (v 0)
    (.set 3 (v 3 +' v 4 *' M (v 2 +' v 5)) ;;
     .set 4 (v 4 *' v 1)) ;;
  .set 0 (v 3)

theorem selectorHighZetaPackDigits_meets {lim : Limits} {P : Program}
    {d entry n radix src : ℕ} {μ : ℕ → ℤ}
    (digit : Fin n → Fin radix)
    (he : P[entry]? = some selectorHighZetaPackDigitsBody)
    (hSrc : src+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRadix : 0 < radix) (hRadixWord : (radix : ℤ) ≤ lim.word)
    (hOne : (1 : ℤ) ≤ lim.word) (hCap : ((radix^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : ∀ i : Fin n, μ (src+i.val) = ((digit i).val : ℤ)) :
    Meets lim P entry d [n,radix,src] μ (50*n+35)
      (fun ret out => ret = ((finFunctionFinEquiv digit).val : ℤ) ∧ out = μ) := by
  let vDigit (i : ℕ) := if hi : i < n then (digit ⟨i,hi⟩).val else 0
  let acc (j : ℕ) := ∑ i ∈ Finset.range j, radix^i*vDigit i
  have hStep (i : ℕ) : acc (i+1) = acc i+radix^i*vDigit i := Finset.sum_range_succ ..
  have hDigitBound (i : ℕ) : vDigit i < radix := by
    dsimp [vDigit]
    split
    · exact (digit _).isLt
    · exact hRadix
  have hAccBound (j : ℕ) : acc j < radix^j := by
    induction j with
    | zero => simp [acc]
    | succ i ih =>
      rw [hStep,pow_succ,Nat.mul_comm (radix^i) radix]
      have hm := Nat.mul_le_mul_left (radix^i) (Nat.succ_le_of_lt (hDigitBound i))
      rw [Nat.succ_eq_add_one,Nat.mul_add,Nat.mul_one,Nat.mul_comm (radix^i) radix] at hm
      omega
  have hRank : acc n = (finFunctionFinEquiv digit).val := by
    unfold acc
    rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl (fun i _ => by simp [vDigit,i.isLt,mul_comm])
  have hBound (i : ℕ) (hi : i ≤ n) : ((radix^i : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right hRadix hi)).trans hCap
  have hLength : (n : ℤ) ≤ lim.word := by omega
  let state (i : ℕ) : State := ⟨frame [n,radix,src,acc i,(radix^i : ℕ),i],μ⟩
  let Inv (i : ℕ) (σ : State) := σ = state i
  apply Meets.of_body he
  unfold selectorHighZetaPackDigitsBody
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  refine Ends.next (50*n+12)
    (Ends.for Inv n 40 ?_ ?_ ?_ ?_ hLength ?_) ?_
  · simp [Inv,state,acc,update_frame_setLocal,setLocal]
  · rintro i σ hi _ rfl
    have hPow := hBound i hi.le
    have hNextPow := hBound (i+1) (by omega)
    have hA : (acc i : ℤ) ≤ lim.word := by have := hAccBound i; omega
    have hA' : (acc (i+1) : ℤ) ≤ lim.word := by have := hAccBound (i+1); omega
    have hD : (vDigit i : ℤ) ≤ lim.word := by have := hDigitBound i; omega
    have hRead : μ (src+i) = (vDigit i : ℤ) := by simpa [vDigit,hi] using hDigits ⟨i,hi⟩
    have hAddr : ((src : ℤ)+i).toNat = src+i := by omega
    have hStepZ : (acc (i+1) : ℤ) = (acc i : ℤ)+((radix^i : ℕ) : ℤ)*(vDigit i : ℤ) := by
      rw [hStep,Nat.cast_add,Nat.cast_mul]
    have hPowZ : ((radix^(i+1) : ℕ) : ℤ) = ((radix^i : ℕ) : ℤ)*(radix : ℤ) := by
      rw [pow_succ,Nat.cast_mul]
    have hMul : ((radix^i : ℕ) : ℤ)*(vDigit i : ℤ) ≤ lim.word := by omega
    push_cast at hMul hStepZ hPowZ
    have hNextNonneg : 0 ≤ (radix : ℤ)^i*radix := by positivity
    have hNextMul : (radix : ℤ)^i*radix ≤ lim.word := by
      simpa only [Nat.cast_pow,pow_succ,Nat.cast_mul] using hNextPow
    light_set (acc (i+1) : ℤ) using state,hStepZ,hAddr,hRead
    refine Ends.setTo ((radix^(i+1) : ℕ) : ℤ) ?_
      (by light_side [state,hPowZ]) (by light_time)
    simp [Inv,state,update_frame_setLocal,setLocal]
  · rintro _ _ rfl
    have hRet : ((finFunctionFinEquiv digit).val : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (finFunctionFinEquiv digit).isLt.le).trans hCap
    exact Ends.setTo ((finFunctionFinEquiv digit).val : ℤ)
      ⟨rfl,rfl⟩ (by light_side [state,hRank]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Ordinary digits in precisely the order used by the capped base key. -/
def selectorHighOrdinaryDigits {I : Type*} [Fintype I] [LinearOrder I]
    (word : I → Option (Bool × Bool)) :
    Fin (Fintype.card I - (alignedBasePrivateSites word).card) → Fin 4 :=
  fun j => highZetaLabel.symm <|
    (word ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val).getD (false,false)

theorem selectorHighCappedKey_mask {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetKey sites cap word).1 = alignedMaskCode (alignedBasePrivateSites word.val) := rfl

theorem selectorHighCappedKey_labels {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetKey sites cap word).2.val =
      (finFunctionFinEquiv (selectorHighOrdinaryDigits word.val)).val := by
  let m := alignedBasePrivateSites word.val
  let labels (j : Fin (Fintype.card I - m.card)) : Bool × Bool :=
    (word.val ((alignedOrdinarySiteRank m).symm j).val).getD (false,false)
  have h := selectorAlignedWordRank_eq_native highZetaLabel.symm labels
  have hc : (alignedCappedBaseOffsetKey sites cap word).2.val =
      (alignedWordRank highZetaLabel.symm _ labels).val := by
    let valid := fun code : Fin (2^Fintype.card I) =>
      ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm code)).card ≤ cap group
    let e : {mask : Finset I // ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group} ≃
        Subtype valid := alignedMaskCode.subtypeEquiv (by intro mask; simp)
    let key := alignedCappedBaseKeyEquiv sites cap word
    let mapped := e key.1
    have heq : e.symm mapped = key.1 := e.symm_apply_apply _
    have hTransport {a b : {mask : Finset I // ∀ group,
        ((sites group).filter (· ∈ mask)).card ≤ cap group}}
        (hab : a = b) (f : {i : I // i ∉ a.val} → Bool × Bool) :
        (alignedLabelRank _ (fun j =>
          (hab ▸ f) ((alignedOrdinarySiteRank b.val).symm j))).val =
        (alignedLabelRank _ (fun j => f ((alignedOrdinarySiteRank a.val).symm j))).val := by
      subst b
      rfl
    let packed := alignedLabelRank _ (fun j =>
      (heq.symm ▸ key.2) ((alignedOrdinarySiteRank (e.symm mapped).val).symm j))
    let code := mapped.val
    have hs : 4^(Fintype.card I - (e.symm mapped).val.card) = alignedMaskBlockSize sites cap code := by
      exact (if_pos mapped.property).symm
    have hp : (alignedCappedBaseOffsetKey sites cap word).2 = Fin.cast hs packed := rfl
    rw [hp,Fin.val_cast]
    exact (hTransport heq.symm key.2).trans (by rfl)
  rw [hc,h]
  rfl

/-- ABI `[sites,ordinary,maskDigits,labelDigits,dst]`. Both ranks
are computed before the key record is stored. -/
def selectorHighZetaPackKeyBody (pPack : ℕ) : Stmt :=
  .call pPack [v 0,k 2,v 2] 5 ;;
  .call pPack [v 1,k 4,v 3] 6 ;;
  .store (v 4) (v 5) ;;
  .store (v 4 +' k 1) (v 6) ;;
  .set 0 (k 0)

theorem selectorHighCappedKeyPackedPair_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pPack maskSrc labelSrc dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaPackKeyBody pPack))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hMask : maskSrc+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hMaskDigits : ∀ i : Fin n, μ (maskSrc+i.val) = if word.val i = none then 1 else 0) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card
    let key := alignedCappedBaseOffsetKey sites cap word
    labelSrc+m ≤ lim.space → ((4^m : ℕ) : ℤ) ≤ lim.word →
    (∀ i : Fin m, μ (labelSrc+i.val) = ((selectorHighOrdinaryDigits word.val i).val : ℤ)) →
    Meets lim P entry d [n,m,maskSrc,labelSrc,dst] μ (50*n+50*m+135)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        SameOutside μ out dst 2) := by
  intro m key hLabels hLabelCap hLabelDigits
  let maskDigits (i : Fin n) := finTwoEquiv.symm (decide (i ∈ alignedBasePrivateSites word.val))
  have hMaskData (i : Fin n) : μ (maskSrc+i.val) = ((maskDigits i).val : ℤ) := by
    by_cases hi : word.val i = none
    · simpa [maskDigits,alignedBasePrivateSites,hi,finTwoEquiv] using hMaskDigits i
    · simpa [maskDigits,alignedBasePrivateSites,hi,finTwoEquiv] using hMaskDigits i
  have hMC : (2 : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hM := selectorHighZetaPackDigits_meets (d := d+1) maskDigits hp hMask hSpace (by decide)
    hMC hOne hMaskCap hMaskData
  have hL := selectorHighZetaPackDigits_meets (d := d+1) (selectorHighOrdinaryDigits word.val)
    hp hLabels hSpace (by decide) hSmall hOne hLabelCap hLabelDigits
  have hMKey : (finFunctionFinEquiv maskDigits).val = key.1.val := by
    change _ = (alignedCappedBaseOffsetKey sites cap word).1.val
    rw [selectorHighCappedKey_mask]
    exact (selectorAlignedMaskCode_fin_eq _ _).symm
  have hLKey : (finFunctionFinEquiv (selectorHighOrdinaryDigits word.val)).val = key.2.val :=
    (selectorHighCappedKey_labels sites cap word).symm
  have hMWord : (key.1.val : ℤ) ≤ lim.word := by
    rw [← hMKey]
    exact (Nat.cast_le.mpr (finFunctionFinEquiv maskDigits).isLt.le).trans hMaskCap
  have hLWord : (key.2.val : ℤ) ≤ lim.word := by
    rw [← hLKey]
    exact (Nat.cast_le.mpr (finFunctionFinEquiv _).isLt.le).trans hLabelCap
  have hLen : (m : ℤ) ≤ lim.word := by omega
  have hLen' : ((n-(alignedBasePrivateSites word.val).card : ℕ) : ℤ) ≤ lim.word := by
    simpa [m] using hLen
  apply Meets.of_body he
  unfold selectorHighZetaPackKeyBody
  light_call hM using hMKey with r mid hRet
  obtain ⟨rfl,rfl⟩ := hRet
  light_call hL using hLKey,m,Fintype.card_fin with r mid hRet
  obtain ⟨rfl,rfl⟩ := hRet
  light_store dst (key.1.val : ℤ) using hMKey
  light_store (dst+1) (key.2.val : ℤ) using hLKey
  refine Ends.setTo 0 ⟨rfl,?_,Function.update_self ..,?_⟩ (by light_side) (by light_time)
  · dsimp only
    rw [Function.update_of_ne (show dst ≠ dst+1 by omega),Function.update_self]
  · intro z hz
    have h1 : z ≠ dst+1 := by unfold Outside at hz; omega
    have h0 : z ≠ dst := by unfold Outside at hz; omega
    dsimp only
    rw [Function.update_of_ne h1,Function.update_of_ne h0]


/-- The same decoded word supplies the ordinary base-four digits by dropping
private sites and subtracting one from each surviving base-five digit. -/
theorem selectorHighPackedWord_labelDigit {n : ℕ}
    (word : Fin n → Option (Bool × Bool))
    (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word).card)) :
    let i := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val
    let digit := (selectorHighOwnerWordEquiv n word).val / 5^i.val % 5
    (digit : ℤ)-1 = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
  intro i digit
  have h := selectorHighOwnerCatalogDecode_letter n word i
  change (digit : ℤ) = selectorHighAnchorLetterCode (word i) at h
  have hi : i ∉ alignedBasePrivateSites word :=
    ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).property
  have hNonempty : word i ≠ none := by
    intro hn
    exact hi (by simp [alignedBasePrivateSites,hn])
  cases hWord : word i with
  | none => exact (hNonempty hWord).elim
  | some label =>
    rcases label with ⟨a,b⟩
    rw [h]
    change selectorHighAnchorLetterCode (word i)-1 =
      ((highZetaLabel.symm ((word i).getD (false,false))).val : ℤ)
    rw [hWord]
    cases a <;> cases b <;> decide

theorem selectorHighOrdinarySite_strictMono {I : Type*} [Fintype I] [LinearOrder I]
    (mask : Finset I) :
    StrictMono (fun j => ((alignedOrdinarySiteRank mask).symm j).val) := by
  intro a b hab
  exact ((maskᶜ).orderIsoOfFin (Finset.card_compl mask)).strictMono hab

/-- A left-to-right native compaction can use a running ordinary count
as its destination rank in the compressed ordinary-label array. -/
theorem selectorHighOrdinarySite_prefix {n : ℕ} (word : Fin n → Option (Bool × Bool))
    (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word).card)) :
    let site := fun k => ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm k).val
    (Finset.univ.filter (fun i => i < site j ∧ word i ≠ none)).card = j.val := by
  intro site
  let mask := alignedBasePrivateSites word
  have hMono : StrictMono site := selectorHighOrdinarySite_strictMono mask
  have hOutside (k) : word (site k) ≠ none := by
    intro h
    have he := ((alignedOrdinarySiteRank mask).symm k).property
    apply he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  have hCard : (Finset.univ.filter (fun i => i < site j ∧ word i ≠ none)).card =
      (Finset.univ.filter (fun k => k < j)).card := by
    symm
    refine Finset.card_bij (fun k _ => site k) ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMono (Finset.mem_filter.mp hk).2,hOutside k⟩
    · intro a _ b _ hab
      exact hMono.injective hab
    · intro i hi
      obtain ⟨hLt,hWord⟩ := (Finset.mem_filter.mp hi).2
      have hMask : i ∉ mask := by simp [mask,alignedBasePrivateSites,hWord]
      let k := alignedOrdinarySiteRank mask ⟨i,hMask⟩
      have hSite : site k = i := by
        change ((alignedOrdinarySiteRank mask).symm (alignedOrdinarySiteRank mask ⟨i,hMask⟩)).val = i
        rw [Equiv.symm_apply_apply]
      exact ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hMono.lt_iff_lt.mp (hSite ▸ hLt)⟩,hSite⟩
  rw [hCard]
  have hIio : Finset.univ.filter (fun k => k < j) = Finset.Iio j := by ext k; simp
  rw [hIio]
  exact Fin.card_Iio j

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Number of ordinary letters preceding a site in the decoded word. -/
def selectorHighOrdinaryPrefix {n : ℕ} (word : Fin n → Option (Bool × Bool)) (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i => i.val < k ∧ word i ≠ none)).card

theorem selectorHighOrdinaryPrefix_step {n : ℕ} (word : Fin n → Option (Bool × Bool))
    {k : ℕ} (hk : k < n) :
    selectorHighOrdinaryPrefix word (k+1) =
      selectorHighOrdinaryPrefix word k + if word ⟨k,hk⟩ = none then 0 else 1 := by
  classical
  unfold selectorHighOrdinaryPrefix
  let atK : Fin n := ⟨k,hk⟩
  by_cases hz : word atK = none
  · have hSet : (Finset.univ.filter (fun i : Fin n => i.val < k+1 ∧ word i ≠ none)) =
        Finset.univ.filter (fun i : Fin n => i.val < k ∧ word i ≠ none) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨hi,hne⟩
        refine ⟨?_,hne⟩
        by_contra hn
        have he : i = atK := Fin.ext (by dsimp [atK]; omega)
        exact hne (he.symm ▸ hz)
      · exact fun h => ⟨by omega,h.2⟩
    rw [hSet]
    simp [atK] at hz
    simp [hz]
  · have hSet : (Finset.univ.filter (fun i : Fin n => i.val < k+1 ∧ word i ≠ none)) =
        insert atK (Finset.univ.filter (fun i : Fin n => i.val < k ∧ word i ≠ none)) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨hi,hne⟩
        by_cases hlt : i.val < k
        · exact Or.inr ⟨hlt,hne⟩
        · exact Or.inl (Fin.ext (by dsimp [atK]; omega))
      · rintro (rfl | ⟨hi,hne⟩)
        · exact ⟨Nat.lt_succ_self _,hz⟩
        · exact ⟨by omega,hne⟩
    rw [hSet,Finset.card_insert_of_notMem (by simp [atK])]
    simp [atK] at hz
    simp [hz]

theorem selectorHighOrdinaryPrefix_le {n : ℕ} (word : Fin n → Option (Bool × Bool)) (k : ℕ) :
    selectorHighOrdinaryPrefix word k ≤ Fintype.card (Fin n) - (alignedBasePrivateSites word).card := by
  rw [← Finset.card_compl]
  apply Finset.card_le_card
  intro i hi
  have hn := (Finset.mem_filter.mp hi).2.2
  simpa [alignedBasePrivateSites] using hn

theorem selectorHighOrdinaryPrefix_final {n : ℕ} (word : Fin n → Option (Bool × Bool)) :
    selectorHighOrdinaryPrefix word n = Fintype.card (Fin n) - (alignedBasePrivateSites word).card := by
  rw [← Finset.card_compl]
  unfold selectorHighOrdinaryPrefix
  congr 1
  ext i
  simp [alignedBasePrivateSites]

/-- ABI `[sites,decoded,mask,ordinary]`. A private site leaves the
ordinary cursor unchanged. Its temporary write is either overwritten
by the next ordinary site or lands in the extra scratch cell. -/
def selectorHighZetaDigitCompactBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0)
    (.set 6 (M (v 1 +' v 5)) ;;
     .ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)) ;;
     .store (v 2 +' v 5) (v 7) ;;
     .store (v 3 +' v 4) (v 6 -' k 1) ;;
     .set 4 (v 4 +' (k 1 -' v 7))) ;;
  .set 0 (v 4)

theorem selectorHighZetaDigitCompact_meets {n : ℕ}
    {lim : Limits} {P : Program} {d entry src mask digits : ℕ} {μ : ℕ → ℤ}
    (word : Fin n → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighZetaDigitCompactBody)
    (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (word i)) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word).card
    digits+m+1 ≤ lim.space →
    Apart mask n digits (m+1) → Apart mask n src n → Apart digits (m+1) src n →
    Meets lim P entry d [n,src,mask,digits] μ (65*n+25)
      (fun ret out => ret = (m : ℤ) ∧
        (∀ i : Fin n, out (mask+i.val) = if word i = none then 1 else 0) ∧
        (∀ j : Fin m, out (digits+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) ∧
        ∀ x, Outside mask n x → Outside digits (m+1) x → out x = μ x) := by
  intro m hDigits hSep hMaskSrc hDigitsSrc
  let beforeCount := selectorHighOrdinaryPrefix word
  let site (j : Fin m) := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val
  let flag (i : Fin n) : ℤ := if word i = none then 1 else 0
  let args : List ℤ := [n,src,mask,digits]
  let state (k : ℕ) (raw bit : ℤ) (mem : ℕ → ℤ) :=
    State.mk (frame (args ++ [(beforeCount k : ℤ),(k : ℤ),raw,bit])) mem
  let Inv (k : ℕ) (σ : State) := ∃ raw bit mem, σ = state k raw bit mem ∧
    (∀ i : Fin n, i.val < k → mem (mask+i.val) = flag i) ∧
    (∀ j : Fin m, (site j).val < k → mem (digits+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) ∧
    ∀ x, Outside mask n x → Outside digits (m+1) x → mem x = μ x
  have hPrefixMono : Monotone beforeCount := by
    intro i j hij
    apply Finset.card_le_card
    intro x hx
    have h := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1.trans_le hij,h.2⟩
  have hPrefix (j : ℕ) : beforeCount j ≤ m := selectorHighOrdinaryPrefix_le word j
  have hSitePrefix (j : Fin m) : beforeCount (site j).val = j.val := by
    simpa only [beforeCount,selectorHighOrdinaryPrefix,Fin.lt_def,site] using selectorHighOrdinarySite_prefix word j
  have hSiteNormal (j : Fin m) : word (site j) ≠ none := by
    intro hh
    have h := ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).property
    exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
  have hLabel (j : Fin m) :
      selectorHighAnchorLetterCode (word (site j))-1 = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
    rw [← selectorHighPackedWord_labelDigit word j]
    rw [selectorHighOwnerCatalogDecode_letter]
  have hCount : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaDigitCompactBody
  light_set (0 : ℤ)
  refine Ends.next (65*n+10) (Ends.for Inv n 54 ?_ ?_ ?_ ?_ hCount ?_) ?_
  · refine ⟨0,0,μ,?_,by intro i hi; omega,by intro j hj; omega,fun _ _ _ => rfl⟩
    simp [state,args,beforeCount,selectorHighOrdinaryPrefix,update_frame_setLocal,setLocal]
    exact (frame_append_zeros [↑n,↑src,↑mask,↑digits,0,0] 2).symm
  · rintro idx σ hk _ ⟨raw,bit,mem,rfl,hMaskPrev,hLabelsPrev,hFrame⟩
    let i : Fin n := ⟨idx,hk⟩
    let x := selectorHighAnchorLetterCode (word i)
    have hRawRead : mem (src+idx) = x :=
      (hFrame _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)).trans (hRaw i)
    have hRawAddr : ((src : ℤ)+idx).toNat = src+idx := by omega
    have hX : 0 ≤ x ∧ x ≤ 4 := by
      dsimp [x]
      cases hx : word i with
      | none => decide
      | some a =>
        rcases a with ⟨a,b⟩
        cases a <;> cases b <;> decide
    have hP := hPrefix idx
    have hP' := hPrefix (idx+1)
    have hNext : (beforeCount (idx+1) : ℤ) = (beforeCount idx : ℤ)+(1-flag i) := by
      have h := selectorHighOrdinaryPrefix_step word hk
      by_cases hi : word i = none <;> simpa [beforeCount,flag,i,hi] using congrArg (fun a : ℕ => (a : ℤ)) h
    have hFlag : 0 ≤ flag i ∧ flag i ≤ 1 := by dsimp [flag]; split <;> omega
    change Ends _ _ _ _ ⟨frame (args ++ [(beforeCount idx : ℤ),(idx : ℤ),raw,bit]),mem⟩ _ _
    light_set x using state,args,hRawRead,hRawAddr
    let mid := setLocal (args ++ [(beforeCount idx : ℤ),(idx : ℤ),raw,bit]) 6 x
    let post (σ' : State) := σ' = ⟨frame (setLocal mid 7 (flag i)),mem⟩
    refine Ends.next 10 ((show Ends _ _ _ (.ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)))
      _ 10 post from ?_).mono le_rfl ?_) (by light_time)
    · refine Ends.iteLast ?_ ?_ (by light_side [args,mid]) (by light_time)
      · intro hh
        have hZero : x = 0 := by simpa [Cond.Holds,Expr.val,mid,args,frame_setLocal] using hh
        have hNone : word i = none := (selectorHighAnchorLetterCode_eq_zero _).mp hZero
        exact Ends.setTo 1 (by simp [post,mid,flag,hNone]) (by light_side) (by light_time)
      · intro hh
        have hZero : x ≠ 0 := by simpa [Cond.Holds,Expr.val,mid,args,frame_setLocal] using hh
        have hNone : word i ≠ none := fun h => hZero ((selectorHighAnchorLetterCode_eq_zero _).mpr h)
        exact Ends.setTo 0 (by simp [post,mid,flag,hNone]) (by light_side) (by light_time)
    · rintro _ rfl
      light_store (mask+idx) (flag i) using args,mid
      light_store (digits+beforeCount idx) (x-1) using args,mid
      refine Ends.setTo (beforeCount (idx+1) : ℤ) ?_ (by light_side [args,mid,hNext]) (by light_time)
      dsimp only
      refine ⟨by simp [args,mid],x,flag i,Function.update (Function.update mem (mask+idx) (flag i)) (digits+beforeCount idx) (x-1),?_,?_,?_,?_⟩
      · simp [state,args,mid,setLocal,update_frame_setLocal]
      · intro j hj
        have hNe : mask+j.val ≠ digits+beforeCount idx := by unfold Apart at hSep; have := j.isLt; omega
        rw [Function.update_of_ne hNe]
        by_cases he : j = i
        · subst j
          exact Function.update_self ..
        · have hj' : j.val < idx := by
            have hne := Fin.val_ne_of_ne he
            change j.val ≠ idx at hne
            omega
          rw [Function.update_of_ne (by omega),hMaskPrev j hj']
      · intro j hj
        by_cases he : (site j).val = idx
        · have hSite : site j = i := Fin.ext he
          have hPj : beforeCount idx = j.val := he ▸ hSitePrefix j
          rw [← hPj,Function.update_self,← hLabel j,hSite]
        · have hLt : (site j).val < idx := by omega
          have hOrd := selectorHighOrdinaryPrefix_step word (site j).isLt
          have hOne : beforeCount ((site j).val+1) = j.val+1 := by
            simpa only [← hSitePrefix j,if_neg (hSiteNormal j)] using hOrd
          have hMon := hPrefixMono (show (site j).val+1 ≤ idx by omega)
          rw [hOne] at hMon
          have hNe : digits+j.val ≠ mask+idx := by unfold Apart at hSep; have := j.isLt; omega
          rw [Function.update_of_ne (by omega),Function.update_of_ne hNe,hLabelsPrev j hLt]
      · intro z hm hd
        have hNeM : z ≠ mask+idx := by unfold Outside at hm; omega
        have hNeD : z ≠ digits+beforeCount idx := by unfold Outside at hd; omega
        rw [Function.update_of_ne hNeD,Function.update_of_ne hNeM,hFrame z hm hd]
  · rintro _ _ ⟨raw,bit,mem,rfl,hm,hd,hf⟩
    have hDone : beforeCount n = m := selectorHighOrdinaryPrefix_final word
    exact Ends.setTo (m : ℤ) ⟨rfl,fun i => hm i i.isLt,fun j => hd j (site j).isLt,hf⟩
      (by light_side [state,args,hDone]) (by light_time)
  · rintro _ _ _ _ ⟨raw,bit,mem,rfl,_,_,_⟩
    light_side [state,args]
  · light_time
  · light_time

/-- ABI `[sites,decoded,maskScratch,labelScratch,dst]`. Scan the
decoded leaf once and write the canonical two-word capped key. -/
def selectorHighZetaCompactKeyBody (pCompact pKey : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3] 5 ;;
  .call pKey [v 0,v 5,v 2,v 3,v 4] 0

theorem selectorHighZetaCompactKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pCompact pKey pPack src mask digits dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaCompactKeyBody pCompact pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hKey : P[pKey]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+1 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (word.val i)) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card
    let key := alignedCappedBaseOffsetKey sites cap word
    ((4^m : ℕ) : ℤ) ≤ lim.word → digits+m+1 ≤ lim.space →
    Apart mask n digits (m+1) → Apart mask n src n → Apart digits (m+1) src n →
    Meets lim P entry d [n,src,mask,digits,dst] μ (165*n+180)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        ∀ x, Outside mask n x → Outside digits (m+1) x → Outside dst 2 x → out x = μ x) := by
  intro m key hLabelCap hDigits hSep hMaskSrc hDigitsSrc
  have hM : m ≤ n := by simp [m]
  have hmFit : (m : ℤ) ≤ lim.word := by omega
  have hCompact := selectorHighZetaDigitCompact_meets (d := d+1) word.val hc hSrc hMask hSpace hSmall
    hRaw hDigits hSep hMaskSrc hDigitsSrc
  apply Meets.of_body he
  unfold selectorHighZetaCompactKeyBody
  light_call hCompact with ret mid hResult
  obtain ⟨rfl,hBits,hLabels,hFrame⟩ := hResult
  have hRun := selectorHighCappedKeyPackedPair_meets (d := d+1) sites cap word hKey hPack
    hDepth hMask hDst hSpace hSmall hMaskCap hBits (by omega) hLabelCap hLabels
  refine Ends.callTo hRun ?_ (by light_side [m]) (by omega) (by light_time)
  rintro ret out ⟨hRet,hA,hB,hPres⟩
  exact ⟨hRet,hA,hB,fun x hx hy hz => (hPres x hz).trans (hFrame x hx hy)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,dst,coord,label]`.
Temporarily replace one decoded letter to build the child's key, then
restore that slot so the next child can reuse the same parent buffer. -/
def selectorHighZetaChildKeyBody (pKey : ℕ) : Stmt :=
  .set 7 (M (v 1 +' v 5)) ;;
  .store (v 1 +' v 5) (v 6 +' k 1) ;;
  .call pKey [v 0,v 1,v 2,v 3,v 4] 0 ;;
  .store (v 1 +' v 5) (v 7)

theorem selectorHighZetaChildKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pKey pCompact pPair pPack src mask digits dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n) (label : Fin 4)
    (he : P[entry]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+2 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hDst : dst+2 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (4 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hDstSrc : Apart dst 2 src n)
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i)) :
    let child : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨Function.update parent.val coord (some (highZetaLabel label)),
        alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩
    let key := alignedCappedBaseOffsetKey sites cap child
    Meets lim P entry d [n,src,mask,digits,dst,coord.val,label.val] μ (165*n+230)
      (fun ret out => ret = 0 ∧ out dst = (key.1.val : ℤ) ∧ out (dst+1) = (key.2.val : ℤ) ∧
        (∀ i : Fin n, out (src+i.val) = μ (src+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside dst 2 x → out x = μ x) := by
  intro child key
  let old := selectorHighAnchorLetterCode (parent.val coord)
  let cell := src+coord.val
  let new : ℤ := (label.val : ℤ)+1
  let edited := Function.update μ cell new
  let m := Fintype.card (Fin n) - (alignedBasePrivateSites child.val).card
  have hOld : 0 ≤ old ∧ old ≤ 4 := by
    dsimp only [old]
    cases hp : parent.val coord with
    | none => decide
    | some w =>
      rcases w with ⟨a,b⟩
      cases a <;> cases b <;> decide
  have hCode : selectorHighAnchorLetterCode (some (highZetaLabel label)) = new := by
    revert label
    decide
  have hRawEdit (i : Fin n) : edited (src+i.val) = selectorHighAnchorLetterCode (child.val i) := by
    by_cases hi : i = coord
    · subst i
      simpa [edited,cell,child] using hCode.symm
    · have hNe : src+i.val ≠ cell := by
        unfold cell
        exact fun h => hi (Fin.ext (Nat.add_left_cancel h))
      simpa only [edited,Function.update_of_ne hNe,child,Function.update_of_ne hi] using hRaw i
  have hm : m ≤ n := by simp [m]
  have hp : ((4^m : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hm)).trans hLabelCap
  have hSep' : Apart mask n digits (m+1) := by unfold Apart at *; omega
  have hDigitsSrc' : Apart digits (m+1) src n := by unfold Apart at *; omega
  have hCell : cell < lim.space := by have := coord.isLt; omega
  have hCellZ : ((src : ℤ)+coord.val).toNat = cell := by dsimp [cell]; omega
  have hNewWord : new ≤ lim.word := by have := label.isLt; dsimp [new]; omega
  have hRead : μ cell = old := hRaw coord
  have hKeyRun := selectorHighZetaCompactKey_meets (d := d+1) sites cap child hKey hCompact
    hPair hPack hDepth hSrc hMask hDst hSpace hSmall hMaskCap hRawEdit hp (by omega)
    hSep' hMaskSrc hDigitsSrc'
  have hKey0 : dst ≠ cell := by unfold Apart at hDstSrc; have := coord.isLt; omega
  have hKey1 : dst+1 ≠ cell := by unfold Apart at hDstSrc; have := coord.isLt; omega
  apply Meets.of_body he
  unfold selectorHighZetaChildKeyBody
  light_set old using hRead,hCellZ,cell
  light_store cell new using cell,new
  light_call hKeyRun using edited with ret out hResult
  obtain ⟨rfl,hK0,hK1,hFrame⟩ := hResult
  refine Ends.storeTo cell old ?_ (by light_side [cell,Nat.cast_add]) (by light_time)
  dsimp only
  refine ⟨rfl,by rw [Function.update_of_ne hKey0,hK0],by rw [Function.update_of_ne hKey1,hK1],?_,?_⟩
  · intro i
    by_cases hi : i = coord
    · subst i
      exact (Function.update_self ..).trans hRead.symm
    · have hi' : i.val ≠ coord.val := Fin.val_ne_of_ne hi
      have hn : src+i.val ≠ cell := by dsimp [cell]; omega
      have hiLt := i.isLt
      rw [Function.update_of_ne hn,hFrame _ (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)]
      exact Function.update_of_ne hn new μ
  · intro x hm' hd hv
    by_cases hi : x = cell
    · subst x
      exact (Function.update_self ..).trans hRead.symm
    · rw [Function.update_of_ne hi,hFrame _ hm' (by unfold Outside at *; omega) hv]
      exact Function.update_of_ne hi new μ

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,keys,coord]`. Emit
the four child keys in increasing label order, reusing one parent. -/
def selectorHighZetaChildKeysBody (pChild : ℕ) : Stmt :=
  .for 6 (k 4)
    (.call pChild [v 0,v 1,v 2,v 3,v 4 +' k 2 *' v 6,v 5,v 6] 7) ;;
  .set 0 (k 0)

theorem selectorHighZetaChildKeys_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChild pKey pCompact pPair pPack src mask digits keys : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+3 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word) (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hKeysSrc : Apart keys 8 src n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i)) :
    let key := fun label : Fin 4 => alignedCappedBaseOffsetKey sites cap
      ⟨Function.update parent.val coord (some (highZetaLabel label)),
        alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩
    Meets lim P entry d [n,src,mask,digits,keys,coord.val] μ (660*n+1100)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 4, out (keys+2*j.val) = ((key j).1.val : ℤ) ∧
          out (keys+2*j.val+1) = ((key j).2.val : ℤ)) ∧
        (∀ i : Fin n, out (src+i.val) = μ (src+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → out x = μ x) := by
  intro key
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j : Fin 4, j.val < k → mem (keys+2*j.val) = ((key j).1.val : ℤ) ∧
      mem (keys+2*j.val+1) = ((key j).2.val : ℤ)) ∧
    (∀ i : Fin n, mem (src+i.val) = μ (src+i.val)) ∧
    ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → mem x = μ x
  have hCoord := coord.isLt
  have hFour : (4 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaChildKeysBody
  refine Ends.next (660*n+1090)
    (Ends.forScratch [7] Inv 4 (165*n+260)
      ⟨by intro j hj; omega,fun _ => rfl,fun _ _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hFour ?_) ?_
  · intro k loc mem hk h
    let label : Fin 4 := ⟨k,hk⟩
    have hSrc' : Apart (keys+2*k) 2 src n := by unfold Apart at *; omega
    have hRun := selectorHighZetaChildKey_meets (d := d+1) sites cap parent coord label
      hChild hKey hCompact hPair hPack hDepth hSrc hMask (by omega) hSpace hFour hMaskCap hLabelCap
      hDigits hSep hMaskSrc hDigitsSrc hSrc' (fun i => (h.2.1 i).trans (hRaw i))
    refine Ends.callTo hRun ?_ (by light_side [label,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro ret out ⟨hRet,hCode,hPos,hKeepSrc,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,fun i => (hKeepSrc i).trans (h.2.1 i),?_⟩
    · intro j hj
      have hJ := j.isLt
      by_cases hEq : j = label
      · subst j
        exact ⟨hCode,hPos⟩
      · have hNe := Fin.val_ne_of_ne hEq
        change j.val ≠ k at hNe
        have hLt : j.val < k := by omega
        exact ⟨(hKeep _ (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside; omega)).trans (h.1 j hLt).1,
          (hKeep _ (by unfold Outside Apart at *; omega)
          (by unfold Outside Apart at *; omega) (by unfold Outside; omega)).trans (h.1 j hLt).2⟩
    · intro x hm hd hK
      exact (hKeep x hm hd (by unfold Outside at *; omega)).trans (h.2.2 x hm hd hK)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,fun j => h.1 j j.isLt,h.2⟩ (by light_side) (by light_time)
  · intro
    light_side
  · light_side
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,decoded,maskScratch,labelScratch,keyScratch,coord,
zetaSource,parentRank,offsets,zero,links]`. Generate native keys and then
emit the five pointers for the current capped pass. -/
def selectorHighZetaLinksFromDigitsBody (pChildren pLinks : ℕ) : Stmt :=
  .call pChildren [v 0,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .ite (M (v 1 +' v 5) =' k 0) (.set 11 (k 1)) (.set 11 (k 0)) ;;
  .call pLinks [v 6,v 7,v 8,v 4,v 11,v 9,v 10] 0

open Classical in
theorem selectorHighZetaLinksFromDigits_meets {G : Type} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChildren pChild pKey pCompact pPair pPack pLinks pRank decoded mask digits keys
      src offsets zeroCell dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+4 < lim.depth) (hDecoded : decoded+n ≤ lim.space)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+2^Fintype.card (Fin n) ≤ lim.space)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    (∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (bases row i)) →
    Meets lim P entry d [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,zeroCell,dst] μ
      (660*n+1500)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = μ (decoded+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro ranking bases fallback lookup hRaw
  let args : List ℤ := [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,zeroCell,dst]
  let digit := selectorHighAnchorLetterCode (bases row coord)
  let active : Bool := decide (bases row coord = none)
  have hCoord := coord.isLt
  have hRankBound := row.isLt
  have hDstOffset : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right ..).trans hOff)).trans hSpace
  have hDigit : 0 ≤ digit ∧ digit ≤ 4 := by
    dsimp only [digit]
    cases h : bases row coord with
    | none => decide
    | some p =>
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
  have hCell : ((decoded : ℤ)+coord.val).toNat = decoded+coord.val := by omega
  have hRun := selectorHighZetaChildKeys_meets (d := d+1) sites cap (ranking.symm row) coord
    hChildren hChild hKey hCompact hPair hPack hDepth hDecoded hMask hKeys hSpace hSmall
    hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hRaw
  apply Meets.of_body he
  unfold selectorHighZetaLinksFromDigitsBody
  change Ends lim P d _ ⟨frame args,μ⟩ _ _
  light_call hRun using args with ret mem hPost
  obtain ⟨rfl,hPairs,hKeepRaw,hKeep⟩ := hPost
  have hCurrent : mem (decoded+coord.val) = digit := (hKeepRaw coord).trans (hRaw coord)
  have hCurrentOff (code : Fin (2^Fintype.card (Fin n))) :
      mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
    have hi := code.isLt
    exact (hKeep _ (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
      (by unfold Outside Apart at *; omega)).trans (hOffsets code)
  have hRunLinks := selectorHighCappedZetaLinks_meets (d := d+1) sites cap coord row
    hLinks hRank (by omega) hDst hZero hSpace hSmall hKeys hDstKeys hOff hDstOff hSrc hCurrentOff
    (fun _ j => ⟨(hPairs j).1,by simpa only [Nat.add_assoc] using (hPairs j).2⟩)
  let mid := setLocal args 0 0
  let bit : ℤ := if active then 1 else 0
  let post (σ : State) := σ = ⟨frame (setLocal mid 11 bit),mem⟩
  refine Ends.next 20 ((show Ends _ _ _ (.ite (M (v 1 +' v 5) =' k 0)
    (.set 11 (k 1)) (.set 11 (k 0))) _ 20 post from ?_).mono le_rfl ?_) (by light_time)
  · refine Ends.iteLast ?_ ?_ (by light_side [args,hCell,hCurrent]) (by light_time)
    · intro hh
      have hZeroDigit : digit = 0 := by simpa [Cond.Holds,Expr.val,Op.eval,args,frame,setLocal,hCell,hCurrent] using hh
      have hNone := (selectorHighAnchorLetterCode_eq_zero _).mp hZeroDigit
      exact Ends.setTo 1 (by simp [post,mid,bit,active,hNone]) (by light_side) (by light_time)
    · intro hh
      have hNonzero : digit ≠ 0 := by simpa [Cond.Holds,Expr.val,Op.eval,args,frame,setLocal,hCell,hCurrent] using hh
      have hSome : bases row coord ≠ none := fun h => hNonzero ((selectorHighAnchorLetterCode_eq_zero _).mpr h)
      exact Ends.setTo 0 (by simp [post,mid,bit,active,hSome]) (by light_side) (by light_time)
  · rintro _ rfl
    have hBit : 0 ≤ bit ∧ bit ≤ 1 := by dsimp only [bit]; split <;> omega
    refine Ends.callTo hRunLinks ?_ (by light_side [mid,args,bit,active,bases,ranking]) (by omega) (by light_time)
    rintro ret out ⟨hRet,hOut,hPres⟩
    exact ⟨hRet,hOut,fun i => (hPres _ (by
      have := i.isLt
      unfold Outside Apart at *
      omega)).trans (hKeepRaw i),fun x hm hd hk ho => (hPres x ho).trans (hKeep x hm hd hk)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,baseFive,places,free,powers,bits,decoded,maskScratch,
labelScratch,keyScratch,coord,zetaSource,parentRank,offsets,zero,links]`. -/
def selectorHighZetaPackedLinksBody (pDecode pLinks : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 2,k 5,v 3,v 4,v 5,v 6] 16 ;;
  .call pLinks [v 0,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

def selectorHighZetaPackedLinksTime (n V bits : ℕ) :=
  selectorHighOwnerCatalogDecodeTime n (selectorHighOwnerCatalogDigitBudget V bits)+660*n+1540



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[rank,levels,blocks,offsets,powers,dst]`. Upper-bound search
skips empty mask blocks sharing the same offset. Store the mask code
and return the rank inside the selected block. -/
def selectorHighZetaBlockLocateBody (pLookup : ℕ) : Stmt :=
  .call pLookup [v 1,v 2 +' k 1,v 3,v 0 +' k 1,v 4] 6 ;;
  .set 6 (v 6 -' k 1) ;;
  .set 7 (M (v 3 +' v 6)) ;;
  .store (v 5) (v 6) ;;
  .set 0 (v 0 -' v 7)

theorem selectorHighZetaBlockLocate_meets {lim : Limits} {P : Program}
    {d entry pLookup pStep levels blocks offsets powers dst : ℕ} {μ : ℕ → ℤ}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j, size j))
    (he : P[entry]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+1 < lim.depth) (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space) (hDst : dst < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j, size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ)) :
    let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
    Meets lim P entry d [rank.val,levels,blocks,offsets,powers,dst] μ (70*levels+85)
      (fun ret out => ret = (key.2.val : ℤ) ∧ out dst = (key.1.val : ℤ) ∧
        ∀ x ≠ dst, out x = μ x) := by
  intro key
  let table := alignedBlockOffsets size
  let code := key.1
  let start := table.get code.castSucc
  have hInterval : start ≤ rank.val ∧ rank.val < table.get code.succ := by
    unfold start code key alignedBlockDecode
    dsimp only
    exact (alignedFindBlock ..).property
  have hLocal : key.2.val = rank.val-start := rfl
  have hMono : Monotone table.get := Fin.monotone_iff_le_succ.mpr (by
    intro i
    change (alignedBlockOffsets size).get i.castSucc ≤ (alignedBlockOffsets size).get i.succ
    rw [alignedBlockOffsets_succ]
    omega)
  have hCode := code.isLt
  have hRank := rank.isLt
  have hTarget : |(rank.val : ℤ)+1| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    omega
  have hSearch (j : ℕ) (hj : j < blocks+1) :
      |μ (offsets+j)| ≤ lim.word ∧
        (μ (offsets+j) < (rank.val : ℤ)+1 ↔ j < code.val+1) := by
    let i : Fin (blocks+1) := ⟨j,hj⟩
    have hGet := hCells i
    change μ (offsets+j) = (table.get i : ℤ) at hGet
    rw [hGet]
    constructor
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr (alignedBlockOffsets_le_total size i)).trans hSize
    · constructor
      · intro h
        by_contra hn
        have hNext : code.succ ≤ i := by
          change code.val+1 ≤ j
          omega
        have hHi := hMono hNext
        omega
      · intro h
        have hi : i ≤ code.castSucc := by
          change j ≤ code.val
          omega
        have hLo := hMono hi
        change table.get i ≤ start at hLo
        omega
  have hRun := selectorMaskLookup_meets (d := d+1) hl hs (by omega : code.val+1 ≤ blocks+1)
    hBits hLevels hFit hOffsets hPowers hPow hSearch hTarget hSpace hOne (by omega)
  have hCount : ((blocks+1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hCodeWord : (code.val : ℤ) ≤ lim.word := by omega
  have hAddr : ((offsets : ℤ)+code.val).toNat = offsets+code.val := by omega
  have hRead : μ (offsets+code.val) = (start : ℤ) := hCells code.castSucc
  have hStartWord : (start : ℤ) ≤ lim.word := by omega
  have hLocalWord : (key.2.val : ℤ) ≤ lim.word := by omega
  have hDifference : (key.2.val : ℤ) = (rank.val : ℤ)-start := by
    rw [hLocal,Nat.cast_sub hInterval.1]
  apply Meets.of_body he
  unfold selectorHighZetaBlockLocateBody
  light_call hRun with ret mem hReturn
  obtain ⟨rfl,rfl⟩ := hReturn
  light_set (code.val : ℤ) using Nat.cast_add
  light_set (start : ℤ) using hRead,hAddr
  light_store dst (code.val : ℤ)
  exact Ends.setTo (key.2.val : ℤ) ⟨rfl,Function.update_self ..,fun _ hne => Function.update_of_ne hne ..⟩
    (by light_side [hDifference]) (by light_time)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,maskDigits,labelDigits,decoded]`. Inverse of ordinary
digit compaction. Read a label only at an ordinary site. -/
def selectorHighZetaParentDigitsBody : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 0)
    (.ite (M (v 1 +' v 5) =' k 1)
      (.store (v 3 +' v 5) (k 0))
      (.store (v 3 +' v 5) (M (v 2 +' v 4) +' k 1) ;;
       .set 4 (v 4 +' k 1))) ;;
  .set 0 (k 0)

theorem selectorHighZetaParentDigits_meets {n : ℕ} {lim : Limits} {P : Program}
    {d entry mask labels dst : ℕ} {μ : ℕ → ℤ}
    (word : Fin n → Option (Bool × Bool))
    (he : P[entry]? = some selectorHighZetaParentDigitsBody)
    (hMask : mask+n ≤ lim.space) (hDst : dst+n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hApartMask : Apart dst n mask n)
    (hMaskData : ∀ i : Fin n, μ (mask+i.val) = if word i = none then 1 else 0) :
    let m := Fintype.card (Fin n) - (alignedBasePrivateSites word).card
    labels+m ≤ lim.space → Apart dst n labels m →
    (∀ j : Fin m, μ (labels+j.val) = ((selectorHighOrdinaryDigits word j).val : ℤ)) →
    Meets lim P entry d [n,mask,labels,dst] μ (60*n+25)
      (fun ret out => ret = 0 ∧
        (∀ i : Fin n, out (dst+i.val) = selectorHighAnchorLetterCode (word i)) ∧
        SameOutside μ out dst n) := by
  intro m hLabels hApartLabels hLabelsData
  let beforeCount := selectorHighOrdinaryPrefix word
  let raw (i : Fin n) := selectorHighAnchorLetterCode (word i)
  let state (j : ℕ) (mem : ℕ → ℤ) := State.mk (frame [n,mask,labels,dst,beforeCount j,j]) mem
  let Inv (j : ℕ) (σ : State) := ∃ mem, σ = state j mem ∧
    (∀ i : Fin n, i.val < j → mem (dst+i.val) = raw i) ∧ SameOutside μ mem dst n
  have hCount : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaParentDigitsBody
  light_set (0 : ℤ)
  refine Ends.next (60*n+10) (Ends.for Inv n 48 ?_ ?_ ?_ ?_ hCount ?_) ?_
  · refine ⟨μ,?_,by intro i hi; omega,SameOutside.refl⟩
    simp [state,beforeCount,selectorHighOrdinaryPrefix,update_frame_setLocal,setLocal]
  · rintro k σ hk _ ⟨mem,rfl,hPrev,hKeep⟩
    let i : Fin n := ⟨k,hk⟩
    have hMaskRead : mem (mask+k) = if word i = none then 1 else 0 :=
      (hKeep _ (by unfold Outside Apart at *; omega)).trans (hMaskData i)
    have hMaskAddr : ((mask : ℤ)+k).toNat = mask+k := by omega
    have hCur := selectorHighOrdinaryPrefix_le word k
    have hNext := selectorHighOrdinaryPrefix_le word (k+1)
    have hFrameStep : ∀ y : Fin n, y.val < k+1 →
        Function.update mem (dst+k) (raw i) (dst+y.val) = raw y := by
      intro y hy
      by_cases hEq : y = i
      · subst y
        exact Function.update_self ..
      · have hNe := Fin.val_ne_of_ne hEq
        change y.val ≠ k at hNe
        rw [Function.update_of_ne (by omega),hPrev y (by omega)]
    have hFrameOutside : SameOutside μ (Function.update mem (dst+k) (raw i)) dst n := by
      intro z hz
      rw [Function.update_of_ne (by unfold Outside at hz; omega)]
      exact hKeep z hz
    refine Ends.iteLast ?_ ?_ (by light_side [state,hMaskAddr,hMaskRead]) (by light_time)
    · intro hh
      have hPrivate : word i = none := by
        by_contra hSome
        have h : (0 : ℤ) = 1 := by
          simp [Cond.Holds,Expr.val,Op.eval,state,hMaskAddr,hMaskRead,hSome] at hh
        omega
      have hRaw0 : raw i = 0 := by simp [raw,hPrivate,selectorHighAnchorLetterCode]
      have hPos : beforeCount (k+1) = beforeCount k := by
        simpa [beforeCount,i,hPrivate] using selectorHighOrdinaryPrefix_step word hk
      refine Ends.storeTo (dst+k) 0 ?_ (by light_side [state]) (by light_time)
      refine ⟨rfl,Function.update mem (dst+k) 0,?_,?_,?_⟩
      · simp [state,hPos,update_frame_setLocal,setLocal]
      · simpa only [hRaw0] using hFrameStep
      · simpa only [hRaw0] using hFrameOutside
    · intro hh
      have hOrdinary : word i ≠ none := by
        intro hPrivate
        exact hh (by simp [Cond.Holds,Expr.val,Op.eval,state,hMaskAddr,hMaskRead,hPrivate])
      have hMem : i ∉ alignedBasePrivateSites word := by simp [alignedBasePrivateSites,hOrdinary]
      let j : Fin m := alignedOrdinarySiteRank (alignedBasePrivateSites word) ⟨i,hMem⟩
      have hSite : ((alignedOrdinarySiteRank (alignedBasePrivateSites word)).symm j).val = i := by
        simp [j]
      have hOrd : beforeCount k = j.val := by
        simpa only [hSite,Fin.lt_def,selectorHighOrdinaryPrefix,beforeCount,i] using
          selectorHighOrdinarySite_prefix word j
      have hPos : (beforeCount (k+1) : ℤ) = (beforeCount k : ℤ)+1 := by
        have hN := selectorHighOrdinaryPrefix_step word hk
        simpa [beforeCount,i,hOrdinary] using congrArg (fun x : ℕ => (x : ℤ)) hN
      have hRawValue : raw i = ((selectorHighOrdinaryDigits word j).val : ℤ)+1 := by
        have h := selectorHighPackedWord_labelDigit word j
        dsimp only at h
        rw [selectorHighOwnerCatalogDecode_letter,hSite] at h
        dsimp [raw]
        omega
      have hRead : mem (labels+beforeCount k) = ((selectorHighOrdinaryDigits word j).val : ℤ) := by
        rw [hOrd,hKeep _ (by unfold Outside Apart at *; have := j.isLt; omega),hLabelsData j]
      have hAddr : ((labels : ℤ)+(beforeCount k : ℤ)).toNat = labels+beforeCount k := by omega
      have hj := j.isLt
      have hVal := (selectorHighOrdinaryDigits word j).isLt
      light_store (dst+k) (raw i) using state,hAddr,hRead,hRawValue
      refine Ends.setTo (beforeCount (k+1) : ℤ) ?_ (by light_side [state,hPos]) (by light_time)
      refine ⟨rfl,Function.update mem (dst+k) (raw i),?_,hFrameStep,hFrameOutside⟩
      simp [state,update_frame_setLocal,setLocal]
  · rintro _ _ ⟨mem,rfl,hPrev,hKeep⟩
    exact Ends.setTo 0 ⟨rfl,fun i => hPrev i i.isLt,hKeep⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,maskCode,labelRank,places₂,places₄,free,powers,bits,
maskDigits,labelDigits,decoded]`. Decode both positional tapes,
then interleave coordinates in the canonical ambient order. -/
def selectorHighZetaDecodeKeyBody (pDecode pMerge : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 3,k 2,v 5,v 6,v 7,v 8] 11 ;;
  .call pDecode [v 0,v 2,v 4,k 4,v 5,v 6,v 7,v 9] 11 ;;
  .call pMerge [v 0,v 8,v 9,v 10] 0

def selectorHighZetaDecodeKeyTime (n V bits : ℕ) : ℕ :=
  2*selectorHighOwnerCatalogDecodeTime n (selectorHighOwnerCatalogDigitBudget V bits)+60*n+75

theorem selectorHighZetaDecodeKey_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot pMerge p2 p4 fr powers bits mask labels dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {base // AlignedBaseWithinCaps sites cap base})
    (he : P[entry]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hd : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hDepth : d+3 < lim.depth)
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr) (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskFit : mask+n ≤ fr) (hLabelsFit : labels+n ≤ fr) (hDstFit : dst+n ≤ fr)
    (hMaskPowers : Apart mask n powers bits) (hLabelsPowers : Apart labels n powers bits)
    (hMaskPlaces2 : Apart mask n p2 n) (hMaskPlaces4 : Apart mask n p4 n)
    (hLabelsPlaces4 : Apart labels n p4 n) (hLabelsMask : Apart labels n mask n)
    (hDstMask : Apart dst n mask n) (hDstLabels : Apart dst n labels n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ)) :
    let key := alignedCappedBaseOffsetKey sites cap word
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,mask,labels,dst] μ
      (selectorHighZetaDecodeKeyTime n V bits) (fun ret out => ret = 0 ∧
        (∀ i : Fin n, out (dst+i.val) = selectorHighAnchorLetterCode (word.val i)) ∧
        ∀ x < fr, Outside mask n x → Outside labels n x → Outside dst n x → out x = μ x) := by
  intro key hC hL hCB hLB
  have hRadix2Word : (2 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    have h : 0 ≤ (2 : ℤ)^bits := by positivity
    omega
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hWord := hRadix4.word
  have hSmall : (4 : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num) : (1 : ℤ) ≤ 2^bits)).trans hRadixWord
  have hDecodeMask := selectorHighOwnerCatalogDecode_meets (d := d+1) hd hDigit hDiv hm hq hDepth
    hPlaces2 hRadix2 hC hCB hPlace2Word hRadix2Word hPow hRegion hPlaces2Fit hMaskFit
    hMaskPowers hMaskPlaces2 hData2
  have hLabelN : Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card ≤ n := by simp
  apply Meets.of_body he
  unfold selectorHighZetaDecodeKeyBody selectorHighZetaDecodeKeyTime
  light_call hDecodeMask with ret afterMask hMaskPost
  have hPow' : Seg afterMask powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hMaskPost.2 _ (by omega) (by unfold Outside Apart at *; omega))
  have hData4' (i : ℕ) (hi : i < n) : afterMask (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hMaskPost.2 _ (by omega) (by unfold Outside Apart at *; omega)).trans (hData4 i hi)
  have hDecodeLabels := selectorHighOwnerCatalogDecode_meets (d := d+1) hd hDigit hDiv hm hq hDepth
    hPlaces4 hRadix4 hL hLB hPlace4Word hRadixWord hPow' hRegion hPlaces4Fit hLabelsFit
    hLabelsPowers hLabelsPlaces4 hData4'
  light_call hDecodeLabels with ret mem hLabelPost
  have hRawMask (i : Fin n) : mem (mask+i.val) = if word.val i = none then 1 else 0 := by
    rw [hLabelPost.2 _ (by have := i.isLt; omega) (by have := i.isLt; unfold Outside Apart at *; omega),
      hMaskPost.1 i.val i.isLt]
    change ((((alignedCappedBaseOffsetKey sites cap word).1.val/2^i.val%2 : ℕ) : ℤ)) = _
    rw [selectorHighCappedKey_mask,selectorAlignedMaskCode_digit]
    simp [alignedBasePrivateSites]
  have hRawLabels (j : Fin (Fintype.card (Fin n) - (alignedBasePrivateSites word.val).card)) :
      mem (labels+j.val) = ((selectorHighOrdinaryDigits word.val j).val : ℤ) := by
    rw [hLabelPost.1 j.val (j.isLt.trans_le hLabelN)]
    change ((((alignedCappedBaseOffsetKey sites cap word).2.val/4^j.val%4 : ℕ) : ℤ)) = _
    rw [selectorHighCappedKey_labels]
    congr 1
    exact congrArg Fin.val (congrFun (Equiv.symm_apply_apply finFunctionFinEquiv
      (selectorHighOrdinaryDigits word.val)) j)
  have hRun := selectorHighZetaParentDigits_meets (d := d+1) word.val hMerge
    (by omega) (by omega) hSpace hSmall hDstMask hRawMask (by omega)
    (by unfold Apart at *; omega) hRawLabels
  refine Ends.callTo hRun ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hRaw,hKeep⟩
  exact ⟨hRet,hRaw,fun x hx hM hL hD =>
    (hKeep x hD).trans ((hLabelPost.2 x hx hL).trans (hMaskPost.2 x hx hM))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- ABI `[sites,rank,levels,blocks,offsets,powers,slot,places₂,places₄,
free,bits,maskTape,labelTape,decoded,maskScratch,labelScratch,keyScratch,
coord,zetaSource,zero,links]`. Chase the dense rank and emit its links. -/
def selectorHighZetaRankedLinksBody (pLocate pDecode pLinks : ℕ) : Stmt :=
  .call pLocate [v 1,v 2,v 3,v 4,v 5,v 6] 21 ;;
  .call pDecode [v 0,M (v 6),v 21,v 7,v 8,v 9,v 5,v 10,v 11,v 12,v 13] 21 ;;
  .call pLinks [v 0,v 13,v 14,v 15,v 16,v 17,v 18,v 1,v 4,v 19,v 20] 0

def selectorHighZetaRankedLinksTime (n levels V bits : ℕ) : ℕ :=
  70*levels+selectorHighZetaDecodeKeyTime n V bits+660*n+1670

theorem selectorHighZetaRankedLinks_meets {n : ℕ} {lim : Limits} {P : Program}
    {d entry pLocate pLookup pStep pDecode pLinks levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j, size j))
    (postDecode : (ℕ → ℤ) → Prop) (post : ℤ → (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinks))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d+2 < lim.depth) (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space) (hSlot : slot < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j, size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ))
    (hAddrWord : ∀ x ∈ ([n,p2,p4,fr,bits,maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst] : List ℕ),
      (x : ℤ) ≤ lim.word)
    (hDecode : let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
      Meets lim P pDecode (d+1) [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,maskTape,labelTape,decoded]
        (Function.update μ slot (key.1.val : ℤ)) (selectorHighZetaDecodeKeyTime n V bits)
        (fun _ out => postDecode out))
    (hLinks : ∀ mem, postDecode mem →
      Meets lim P pLinks (d+1) [n,decoded,mask,digits,keys,coord,src,rank.val,offsets,zeroCell,dst]
        mem (660*n+1520) post) :
    Meets lim P entry d [n,rank.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits) post := by
  let key := alignedBlockDecode (alignedBlockOffsets size) rfl rank
  have hLocate := selectorHighZetaBlockLocate_meets (d := d+1) size rank hl hLookup hs hDepth
    hOffsets hPowers hSlot hSpace hOne hBits hFit hLevels hSize hPow hCells
  have hN := hAddrWord n (by simp)
  have h2 := hAddrWord p2 (by simp)
  have h4 := hAddrWord p4 (by simp)
  have hF := hAddrWord fr (by simp)
  have hB := hAddrWord bits (by simp)
  have hMT := hAddrWord maskTape (by simp)
  have hLT := hAddrWord labelTape (by simp)
  have hDC := hAddrWord decoded (by simp)
  have hM := hAddrWord mask (by simp)
  have hD := hAddrWord digits (by simp)
  have hK := hAddrWord keys (by simp)
  have hC := hAddrWord coord (by simp)
  have hS := hAddrWord src (by simp)
  have hZ := hAddrWord zeroCell (by simp)
  have hDst := hAddrWord dst (by simp)
  have hRank := rank.isLt
  have hCode := key.1.isLt
  have hPos := key.2.isLt
  have hPosTotal : size key.1 ≤ ∑ i, size i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  apply Meets.of_body he
  unfold selectorHighZetaRankedLinksBody selectorHighZetaRankedLinksTime
  light_call hLocate with ret mem hRun
  obtain ⟨rfl,hWritten,hFrame⟩ := hRun
  have hMem : mem = Function.update μ slot (key.1.val : ℤ) := by
    funext x
    by_cases hx : x = slot
    · subst x
      rw [Function.update_self]
      exact hWritten
    · rw [Function.update_of_ne hx,hFrame x hx]
  have hDecode' : Meets lim P pDecode (d+1) [n,key.1.val,key.2.val,p2,p4,fr,powers,bits,maskTape,labelTape,decoded]
        mem (selectorHighZetaDecodeKeyTime n V bits) (fun _ out => postDecode out) := hMem ▸ hDecode
  light_call hDecode' using hWritten,key with ret out hOut
  exact Ends.callTo (hLinks out hOut) (by simp) (by light_side) (by omega) (by light_time)

/-- The lower-bound decoder returns precisely the two-part key of the
canonical parent for a dense capped table index. -/
theorem selectorHighZetaRankedParentKey {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (rank : Fin (∑ j, alignedMaskBlockSize sites cap j)) :
    let offsets := alignedBlockOffsets (alignedMaskBlockSize sites cap)
    let ranking := alignedCappedBaseOffsetRank sites cap offsets rfl
    alignedCappedBaseOffsetKey sites cap (ranking.symm rank) = alignedBlockDecode offsets rfl rank := by
  intro offsets ranking
  change (alignedCappedBaseOffsetKey sites cap) ((alignedCappedBaseOffsetKey sites cap).symm
    (alignedBlockDecode offsets rfl rank)) = _
  exact Equiv.apply_symm_apply _ _

private theorem boundedAdd_ne_of_outside {base count offset x : ℕ}
    (hx : Outside base count x) (hi : offset < count) : base+offset ≠ x := by
  unfold Outside at hx
  omega

set_option maxHeartbeats 450000 in
open Classical in
/-- Native dense rank through key decoding and pointer production. No
decoded word or eight-word child key record is required on entry. -/
theorem selectorHighCappedRankedLinks_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+5 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let S : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,row.val,levels,S,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin 5, out (dst+j.val) = (highZetaRankAddress bases lookup coord src zeroCell row j : ℤ)) ∧
        ∀ x < fr, x ≠ slot → Outside maskTape n x → Outside labelTape n x → Outside decoded n x →
          Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro S ranking bases fallback lookup key hC hL hCB hLB
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  change offsets+(S+1) ≤ fr at hOff
  have hOffBase : offsets+S ≤ fr := by omega
  have hRank := row.isLt
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let updated := Function.update μ slot (key.1.val : ℤ)
  let ready (mem : ℕ → ℤ) : Prop :=
    (∀ i : Fin n, mem (decoded+i.val) = selectorHighAnchorLetterCode (bases row i)) ∧
    ∀ x < fr, Outside maskTape n x → Outside labelTape n x → Outside decoded n x → mem x = updated x
  refine selectorHighZetaRankedLinks_meets (alignedMaskBlockSize sites cap) row ready _ he hl hLookup hs
    (by omega) (by omega) hPowers hSlot hSpace (by omega) hBinary hFit hLevels (by omega)
    hPowSearch hOffsets ?_ ?_ ?_
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · dsimp only
    rw [← hKeyEq]
    have hPow' : Seg updated powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      have hNe : powers+i ≠ slot := boundedAdd_ne_of_outside hSlotPow hi
      exact Function.update_of_ne hNe (key.1.val : ℤ) μ)
    have hData2' (i : ℕ) (hi : i < n) : updated (p2+i) = ((2^i : ℕ) : ℤ) := by
      have hNe : p2+i ≠ slot := boundedAdd_ne_of_outside hSlotP2 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : updated (p4+i) = ((4^i : ℕ) : ℤ) := by
      have hNe : p4+i ≠ slot := boundedAdd_ne_of_outside hSlotP4 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData4 i hi)
    exact (selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd hDecode hDigit
      hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
      hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded
      hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask
      hDecodedLabels hData2' hData4' hC hL hCB hLB).mono le_rfl (fun _ _ h => h.2)
  · rintro mem ⟨hRaw,hKeep⟩
    have hOff' (code : Fin S) : mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      have hj := code.isLt
      rw [hKeep _ (by omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)]
      have hNe : offsets+code.val ≠ slot := boundedAdd_ne_of_outside hSlotOff hj
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hOffsets code.castSucc)
    refine (selectorHighZetaLinksFromDigits_meets sites cap coord row hLinkRow hChildren hChild
      hKey hCompact hPair hPack hLinks hRankLookup (by omega) (by omega) hMask hDigits hKeys
      hDst hZero hSpace hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hDstKeys hDstRaw (by omega) hDstOff hMaskOff hDigitsOff hKeysOff hSrc hOff'
      hRaw).mono (by omega) ?_
    rintro ret out ⟨hRet,hLinks',hRestore,hFrame⟩
    refine ⟨hRet,hLinks',fun x hx hs' hMT hLT hDec hM hL hK hDst' => ?_⟩
    rw [hFrame x hM hL hK hDst',hKeep x hx hMT hLT hDec]
    exact Function.update_of_ne hs' (key.1.val : ℤ) μ

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Call the ranked row worker in native ordinal order. Its second
argument is the current rank and its last argument is the row output.
ABI equals the ranked worker's ABI with row count in place of rank. -/
def selectorHighZetaRankedSweepBody (pRow : ℕ) : Stmt :=
  .for 21 (v 1) (.call pRow
    [v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20 +' k 5 *' v 21] 22) ;;
  .set 0 (k 0)

def selectorHighZetaRankedSweepArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src zeroCell dst : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
    maskTape,labelTape,decoded,mask,digits,keys,coord,src,zeroCell,dst]

def selectorHighZetaRankedSweepTime (n count levels V bits : ℕ) :=
  count*(selectorHighZetaRankedLinksTime n levels V bits+52)+20

theorem selectorHighZetaRankedSweep_meets
    {lim : Limits} {P : Program}
    {d entry pRow n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (link : ℕ → Fin 5 → ℕ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighZetaRankedSweepBody pRow))
    (hDepth : d < lim.depth) (hDst : dst+5*count ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hArg : ∀ x ∈ selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src zeroCell dst, x ≤ lim.word)
    (hApart : ∀ x, scratch x → Outside dst (5*count) x)
    (hJob : ∀ k < count, ∀ mem,
      (∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighZetaRankedSweepArgs n k levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord src zeroCell (dst+5*k))
        mem (selectorHighZetaRankedLinksTime n levels V bits) (fun _ out =>
          (∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
          ∀ x, Outside (dst+5*k) 5 x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src zeroCell dst) μ
      (selectorHighZetaRankedSweepTime n count levels V bits) (fun ret out =>
        ret = 0 ∧ (∀ k < count, ∀ j : Fin 5, out (dst+5*k+j.val) = (link k j : ℤ)) ∧
        ∀ x, Outside dst (5*count) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighZetaRankedLinksTime n levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < k, ∀ j : Fin 5, mem (dst+5*i+j.val) = (link i j : ℤ)) ∧
    ∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x
  have hCount : (count : ℤ) ≤ lim.word := by omega
  simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have := hArg n (by simp)
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg decoded (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  have := hArg coord (by simp)
  have := hArg src (by simp)
  have := hArg zeroCell (by simp)
  apply Meets.of_body he
  unfold selectorHighZetaRankedSweepBody selectorHighZetaRankedSweepArgs selectorHighZetaRankedSweepTime
  refine Ends.next (count*(tick+52)+10)
    (Ends.forScratch [22] Inv count (tick+42) ⟨by intro i hi; omega,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro k loc mem hk hPrev
    have hRun := hJob k hk mem hPrev.2
    refine Ends.callTo hRun ?_ (by light_side [selectorHighZetaRankedSweepArgs,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro ret out ⟨hOut,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,fun x hx hS => (hKeep x (by unfold Outside at *; omega) hS).trans (hPrev.2 x hx hS)⟩
    intro i hi j
    have hj := j.isLt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hi'
    · exact hOut j
    · have hS : ¬ scratch (dst+5*i+j.val) := by
        intro hS
        have h := hApart _ hS
        unfold Outside at h
        omega
      exact (hKeep _ (by unfold Outside; omega) hS).trans (hPrev.1 i hi' j)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left count (show 1+(tick+42)+7 ≤ tick+52 by omega)
    omega
  · light_time [tick]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem subApart {a width offset width' b w w' : ℕ}
    (h : Apart a width b w) (ha : offset+width' ≤ width) (hb : w' ≤ w) :
    Apart (a+offset) width' b w' := by
  unfold Apart at *
  omega

private theorem offsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 800000 in
open Classical in
/-- Every row is generated from its native dense ordinal. All passes can
reuse the same mask offsets, decoder tables and scratch. -/
theorem selectorHighCappedRankedLinkSweep_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun j : Fin count => (ranking.symm j).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside dst (5*count) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Outside dst (5*count) slot →
    Apart dst (5*count) powers bits → Apart dst (5*count) p2 n → Apart dst (5*count) p4 n →
    Apart dst (5*count) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart dst (5*count) powers levels →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src zeroCell dst) μ
      (selectorHighZetaRankedSweepTime n count levels V bits) (fun ret out =>
        ret = 0 ∧
        (∀ i : Fin count, ∀ j : Fin 5, out (dst+5*i.val+j.val) =
          (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ)) ∧
        ∀ x, Outside dst (5*count) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking bases fallback lookup scratch hScratch hScratchOff hSlot' hDstPow hDstP2 hDstP4
    hDstOffsets hScratchPow hScratchSearch hSearchFit hDstSearch hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change dst+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hCounts : (count : ℤ) ≤ lim.word := by omega
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let link (k : ℕ) (j : Fin 5) :=
    if hk : k < count then highZetaRankAddress bases lookup coord src zeroCell ⟨k,hk⟩ j else zeroCell
  refine (selectorHighZetaRankedSweep_meets link scratch he (by omega) (by omega) hSpace
    (by omega) ?_ hScratch ?_).mono le_rfl ?_
  · intro x hx
    change x ∈ ([n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] : List ℤ) at hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
  · intro k hk mem hKeep
    let row : Fin count := ⟨k,hk⟩
    have hMul : 5*k+5 ≤ 5*count := by omega
    have hDstK : (dst+5*k)+5 ≤ lim.space := by omega
    have hKD : Apart (dst+5*k) 5 keys 8 := subApart hDstKeys hMul le_rfl
    have hRD : Apart (dst+5*k) 5 decoded n := subApart hDstRaw hMul le_rfl
    have hOD : Apart (dst+5*k) 5 offsets blocks := subApart hDstOff hMul le_rfl
    have hKeepPow (a len off : ℕ) (hFit : a+len ≤ fr) (hApart : Apart dst (5*count) a len)
        (hi : off < len) (hProtect : ¬ scratch (a+off)) : mem (a+off) = μ (a+off) :=
      hKeep _ (offsetOutside hApart hi) hProtect
    have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) := by
      have ht : powers+i < fr := by omega
      refine (hKeep _ (offsetOutside hDstSearch hi)
        (hScratchSearch _ ht (by unfold Outside; omega))).trans (hPowSearch i hi)
    have hCurrentOff (i : Fin (blocks+1)) :
        mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
      have hi := i.isLt
      have hNo : ¬ scratch (offsets+i.val) := by
        intro hh
        rcases hScratchOff _ hh with hOut | hF
        · unfold Outside at hOut
          omega
        · omega
      exact (hKeepPow offsets (blocks+1) i.val hOff hDstOffsets hi hNo).trans (hOffsets i)
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      exact hKeepPow powers bits i hRegion hDstPow hi
        (hScratchPow _ (by omega) (Or.inl (by unfold Outside; omega))))
    have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
      (hKeepPow p2 n i hPlaces2Fit hDstP2 hi
        (hScratchPow _ (by omega) (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
      (hKeepPow p4 n i hPlaces4Fit hDstP4 hi
        (hScratchPow _ (by omega) (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
    obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit row
    have hRun := selectorHighCappedRankedLinks_meets sites cap coord row hRow hl hLookup hs
      hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
      hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2
      hRadix4 hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits
      hKeys hDstK hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits hKD hRD hOff hOD hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff hSrc hCurrentOff hC hL hCB hLB
    refine hRun.mono le_rfl ?_
    rintro ret out ⟨hRet,hLinks',hFrame⟩
    refine ⟨fun j => by simpa only [link,row,dif_pos hk,Nat.add_assoc] using hLinks' j,?_⟩
    intro x hOut hS
    have hx : x < fr := not_le.mp (fun h => hS (Or.inl h))
    have hsl : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
    have hmt : Outside maskTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inl h))))
    have hlt : Outside labelTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hdec : Outside decoded n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hm' : Outside mask n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hd' : Outside digits (n+1) x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    have hk' : Outside keys 8 x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    exact hFrame x hx hsl hmt hlt hdec hm' hd' hk' hOut
  · rintro ret out ⟨hRet,hLinks',hKeep⟩
    exact ⟨hRet,fun i j => by simpa only [link,dif_pos i.isLt] using hLinks' i.val i.isLt j,hKeep⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Walk coordinates in reverse ambient order. ABI is the ranked sweep's
arguments with one coordinate omitted and the source/link origins retained. -/
def selectorHighZetaLinkScheduleBody (pSweep : ℕ) : Stmt :=
  .for 20 (v 0) (.call pSweep
    [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
      v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)] 21) ;;
  .set 0 (k 0)

def selectorHighZetaLinkScheduleArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena zeroCell links : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
    maskTape,labelTape,decoded,mask,digits,keys,arena,zeroCell,links]

def selectorHighZetaLinkScheduleTime (n count levels V bits : ℕ) : ℕ :=
  n*(selectorHighZetaRankedSweepTime n count levels V bits+65)+20

theorem selectorHighZetaLinkSchedule_meets
    {lim : Limits} {P : Program}
    {d entry pSweep n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ}
    (link : ℕ → ℕ → Fin 5 → ℕ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hDepth : d < lim.depth) (hLinks : links+5*count*n ≤ lim.space)
    (hArena : arena+count*n ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : ((5*count : ℕ) : ℤ) ≤ lim.word)
    (hFive : (5 : ℤ) ≤ lim.word)
    (hArg : ∀ x ∈ selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links, x ≤ lim.word)
    (hApart : ∀ x, scratch x → Outside links (5*count*n) x)
    (hJob : ∀ k < n, ∀ mem,
      (∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x) →
      Meets lim P pSweep (d+1)
        (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys (n-1-k) (arena+count*k) zeroCell (links+5*count*k))
        mem (selectorHighZetaRankedSweepTime n count levels V bits) (fun _ out =>
          (∀ i < count, ∀ j : Fin 5, out (links+5*count*k+5*i+j.val) = (link k i j : ℤ)) ∧
          ∀ x, Outside (links+5*count*k) (5*count) x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links) μ
      (selectorHighZetaLinkScheduleTime n count levels V bits) (fun ret out =>
        ret = 0 ∧ (∀ k < n, ∀ i < count, ∀ j : Fin 5, out (links+5*count*k+5*i+j.val) = (link k i j : ℤ)) ∧
        ∀ x, Outside links (5*count*n) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighZetaRankedSweepTime n count levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ l < k, ∀ i < count, ∀ j : Fin 5, mem (links+5*count*l+5*i+j.val) = (link l i j : ℤ)) ∧
    ∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x
  have hN := hArg n (by simp [selectorHighZetaLinkScheduleArgs])
  have hCount := hArg count (by simp [selectorHighZetaLinkScheduleArgs])
  have hLevels := hArg levels (by simp [selectorHighZetaLinkScheduleArgs])
  have hBlocks := hArg blocks (by simp [selectorHighZetaLinkScheduleArgs])
  have hOff := hArg offsets (by simp [selectorHighZetaLinkScheduleArgs])
  have hPow := hArg powers (by simp [selectorHighZetaLinkScheduleArgs])
  have hSlot := hArg slot (by simp [selectorHighZetaLinkScheduleArgs])
  have hP2 := hArg p2 (by simp [selectorHighZetaLinkScheduleArgs])
  have hP4 := hArg p4 (by simp [selectorHighZetaLinkScheduleArgs])
  have hFr := hArg fr (by simp [selectorHighZetaLinkScheduleArgs])
  have hBits := hArg bits (by simp [selectorHighZetaLinkScheduleArgs])
  have hMT := hArg maskTape (by simp [selectorHighZetaLinkScheduleArgs])
  have hLT := hArg labelTape (by simp [selectorHighZetaLinkScheduleArgs])
  have hDec := hArg decoded (by simp [selectorHighZetaLinkScheduleArgs])
  have hMask := hArg mask (by simp [selectorHighZetaLinkScheduleArgs])
  have hDigits := hArg digits (by simp [selectorHighZetaLinkScheduleArgs])
  have hKeys := hArg keys (by simp [selectorHighZetaLinkScheduleArgs])
  have hZero := hArg zeroCell (by simp [selectorHighZetaLinkScheduleArgs])
  apply Meets.of_body he
  unfold selectorHighZetaLinkScheduleBody selectorHighZetaLinkScheduleArgs selectorHighZetaLinkScheduleTime
  refine Ends.next (n*(tick+65)+10)
    (Ends.forScratch [21] Inv n (tick+55) ⟨by intro i hi; omega,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro idx loc mem hi hPrev
    have hBoundA := Nat.mul_le_mul_left count (show idx ≤ n by omega)
    have hBoundL := Nat.mul_le_mul_left (5*count) (show idx+1 ≤ n by omega)
    rw [Nat.mul_succ] at hBoundL
    have hCoord : ((n-1-idx : ℕ) : ℤ) = (n : ℤ)-1-idx := by
      rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    have hSrc : ((arena+count*idx : ℕ) : ℤ) ≤ lim.word := by omega
    have hDst : ((links+5*count*idx : ℕ) : ℤ) ≤ lim.word := by omega
    have hLinkWord : (links : ℤ)+5*(count : ℤ)*idx ≤ lim.word := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hDst
    have hPackedNonneg : 0 ≤ (5 : ℤ)*count*idx := by positivity
    have hPacked : (5 : ℤ)*count*idx ≤ lim.word := by
      push_cast at hDst
      omega
    have hRun := hJob idx hi mem hPrev.2
    refine Ends.callTo hRun ?_
      (by light_side [selectorHighZetaRankedSweepArgs,hCoord,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro ret out ⟨hOut,hKeep⟩
    change Inv (idx+1) out
    refine ⟨?_,fun x hx hS => (hKeep x (by unfold Outside at *; omega) hS).trans (hPrev.2 x hx hS)⟩
    intro k hk i hi' j
    have hj := j.isLt
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hk'
    · exact hOut i hi' j
    · have hBefore := Nat.mul_le_mul_left (5*count) (Nat.succ_le_of_lt hk')
      have hK := Nat.mul_le_mul_left (5*count) (Nat.le_of_lt hk')
      rw [Nat.mul_succ] at hBefore
      have hS : ¬ scratch (links+5*count*k+5*i+j.val) := by
        intro hS
        have h := hApart _ hS
        unfold Outside at h
        omega
      exact (hKeep _ (by unfold Outside; omega) hS).trans (hPrev.1 k hk' i hi' j)
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left n (show 1+(tick+55)+7 ≤ tick+65 by omega)
    omega
  · light_time [tick]

theorem selectorHighZetaLinkSchedule_coord {n k : ℕ} (hk : k < n) :
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    (schedule[k]'(by
      change k < (Finset.univ.sort : List (Fin n)).reverse.length
      rw [Fin.sort_univ,List.length_reverse,List.length_finRange]
      exact hk)).val = n-1-k := by
  intro schedule
  have hSort : (Finset.univ.sort : List (Fin n)) = List.finRange n := Fin.sort_univ n
  simp only [schedule,hSort,List.getElem_reverse,List.length_finRange,List.getElem_finRange,Fin.val_cast]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem linkRegionSubApart {base width offset width' anchor len : ℕ}
    (h : Apart base width anchor len) (hWidth : offset+width' ≤ width) :
    Apart (base+offset) width' anchor len := by
  unfold Apart at *
  omega

private theorem linkRegionSubOutside {base width offset width' x : ℕ}
    (h : Outside base width x) (hWidth : offset+width' ≤ width) :
    Outside (base+offset) width' x := by
  unfold Outside at *
  omega

private theorem linkRegionOffsetOutside {base width anchor len i : ℕ}
    (h : Apart base width anchor len) (hi : i < len) :
    Outside base width (anchor+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- Build one contiguous native link region for the full capped zeta
schedule. There is no supplied per-coordinate runner or link data. -/
theorem selectorHighCappedZetaLinkSchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    ((5*count : ℕ) : ℤ) ≤ lim.word →
    (∀ x, scratch x → Outside links (5*count*n) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
       key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena zeroCell links) μ
      (selectorHighZetaLinkScheduleTime n count levels V bits) (fun ret out =>
        ret = 0 ∧
        (∀ k : Fin schedule.length, ∀ i : Fin count, ∀ j : Fin 5,
          out (links+5*count*k.val+(5*i.val+j.val)) =
            (highZetaRankAddress bases lookup schedule[k.val] (arena+count*k.val) zeroCell i j : ℤ)) ∧
        ∀ x, Outside links (5*count*n) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking bases fallback lookup schedule scratch hCountSmall hScratch hScratchOff
    hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hLength : schedule.length = n := by simp [schedule,Fin.sort_univ]
  change offsets+(blocks+1) ≤ fr at hOff
  change links+5*count*n ≤ fr at hRegionLinks
  change arena+count*n ≤ lim.space at hArena
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let addr (k : ℕ) (i : ℕ) (j : Fin 5) :=
    if hk : k < schedule.length then if hi : i < count then
      highZetaRankAddress bases lookup schedule[k] (arena+count*k) zeroCell ⟨i,hi⟩ j
    else zeroCell else zeroCell
  refine (selectorHighZetaLinkSchedule_meets addr scratch he (by omega)
    (hRegionLinks.trans hFrSpace) hArena hSpace hCountSmall (by omega) ?_ hScratch ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighZetaLinkScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega
  · intro k hk mem hKeep
    have hK : k < schedule.length := by omega
    let coord := schedule[k]
    have hCoord : coord.val = n-1-k := selectorHighZetaLinkSchedule_coord hk
    have hMul := Nat.mul_le_mul_left (5*count) (show k+1 ≤ n by omega)
    rw [Nat.mul_succ] at hMul
    have hMulA := Nat.mul_le_mul_left count (show k+1 ≤ n by omega)
    rw [Nat.mul_succ] at hMulA
    have hAt (x) (h : Outside links (5*count*n) x) : Outside (links+5*count*k) (5*count) x :=
      linkRegionSubOutside h hMul
    have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkSearch hi) (hScratchSearch _ (by omega)
        (by unfold Outside; omega))).trans (hPowSearch i hi)
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      exact hKeep _ (linkRegionOffsetOutside hLinkPow hi)
        (hScratchPow _ (by omega) (Or.inl (by unfold Outside; omega))))
    have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkP2 hi)
        (hScratchPow _ (by omega) (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
      (hKeep _ (linkRegionOffsetOutside hLinkP4 hi)
        (hScratchPow _ (by omega) (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
    have hOff' (i : Fin (blocks+1)) :
        mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
      have hi := i.isLt
      have hClean : ¬ scratch (offsets+i.val) := by
        intro hs'
        rcases hScratchOff _ hs' with hOut | hOver
        · unfold Outside at hOut
          omega
        · omega
      exact (hKeep _ (linkRegionOffsetOutside hLinkOffsets hi) hClean).trans (hOffsets i)
    have hRun := selectorHighCappedRankedLinkSweep_meets (src := arena+count*k) (dst := links+5*count*k) sites cap coord hSweep hRow hl hLookup hs
      hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
      hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits
      hKeys (by omega) hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask
      hKeysDigits (linkRegionSubApart hDstKeys hMul) (linkRegionSubApart hDstRaw hMul) hOff
      (linkRegionSubApart hDstOff hMul) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff (by omega) hOff'
      (fun x h => hAt _ (hScratch _ h)) hScratchOff (hAt _ (hScratch _ (Or.inr (Or.inl rfl))))
      (linkRegionSubApart hLinkPow hMul) (linkRegionSubApart hLinkP2 hMul) (linkRegionSubApart hLinkP4 hMul)
      (linkRegionSubApart hLinkOffsets hMul) hScratchPow hScratchSearch hSearchFit
      (linkRegionSubApart hLinkSearch hMul) hKeyFit
    rw [← hCoord]
    refine hRun.mono le_rfl ?_
    rintro ret out ⟨hr,hLinksMem,hFrame⟩
    refine ⟨fun i hi j => ?_,hFrame⟩
    simpa only [addr,dif_pos hK,dif_pos hi] using hLinksMem ⟨i,hi⟩ j
  · rintro ret out ⟨hRet,hLinks',hKeep⟩
    refine ⟨hRet,fun k i j => ?_,hKeep⟩
    have hk : k.val < n := by have := k.isLt; omega
    simpa only [addr,dif_pos k.isLt,dif_pos i.isLt,Nat.add_assoc] using
      hLinks' k.val hk i.val i.isLt j



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighZetaLookupStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorMaskLookupStepBody a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 3) (a.loc 2))
    (hLo : 0 ≤ a.loc 0) (hStride : 0 < a.loc 1) :
    OracleNativeInitializedExec lim P d selectorMaskLookupStepBody a b t ready ready ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 0 := by
  unfold selectorMaskLookupStepBody at h ⊢
  cases h with
  | iteTrue hs hc h2 =>
    have hc' : a.loc 0+a.loc 1 ≤ a.loc 2 := by simpa [Cond.Holds,Expr.val,Op.eval] using hc
    have hRead := hTable (a.loc 0+a.loc 1-1) (by omega) (by omega)
    have hTest : OracleNativeConditionReads a ready
        (M (v 3 +' (v 0 +' v 1 -' k 1)) <' v 4) := by
      simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    cases h2 with
    | iteTrue hx hy hSet =>
      cases hSet with | set hSafe =>
      exact ⟨.iteTrue hs hc (by trivial) (.iteTrue hx hy hTest (.set hSafe (by trivial))),
        rfl,by simp [Expr.val,Op.eval]; omega⟩
    | iteFalse hx hy hSkip =>
      cases hSkip
      exact ⟨.iteTrue hs hc (by trivial) (.iteFalse hx hy hTest .skip),rfl,hLo⟩
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc (by trivial) .skip,rfl,hLo⟩

private def highZetaLookupReadyStep (pStep : ℕ) : Stmt :=
  .call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5

private theorem oracleLightHighZetaLookupCall_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (highZetaLookupReadyStep pStep) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 2) (a.loc 1))
    (hPlace : a.loc 4+(a.loc 0-a.loc 6-1) ∈ ready)
    (hPositive : 0 < a.mem (a.loc 4+(a.loc 0-a.loc 6-1)).toNat)
    (hLo : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d (highZetaLookupReadyStep pStep) a b t ready ready ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 5 := by
  unfold highZetaLookupReadyStep at h ⊢
  cases h with | call hSafe he hDepth hRun =>
  rw [hs,Option.some.injEq] at he
  cases he
  obtain ⟨hTracked,hMem,hPos⟩ := oracleLightHighZetaLookupStep_initialized hRun
    (by simpa [frame,Expr.val] using hTable)
    (by simpa [frame,Expr.val] using hLo)
    (by simpa [frame,Expr.val,Op.eval] using hPositive)
  exact ⟨.call hSafe (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,hPlace]) hs hDepth hTracked,
    hMem,by simpa using hPos⟩

private def highZetaLookupReadyLoop (pStep : ℕ) : Stmt :=
  .while (v 6 <' v 0) (highZetaLookupReadyStep pStep ;; .set 6 (v 6 +' k 1))

private theorem oracleLightHighZetaLookupLoop_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {s : Stmt} {origin a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaLookupReadyLoop pStep)
    (hTable : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 1))
    (hPlaces : oracleLightDenseSpan ready (origin.loc 4) (origin.loc 0))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < origin.loc 0 → 0 < origin.mem (origin.loc 4+i).toNat)
    (hLoc : ∀ i ≠ 5, i ≠ 6 → a.loc i = origin.loc i)
    (hMem : a.mem = origin.mem)
    (hLo : 0 ≤ a.loc 5) (hStart : 0 ≤ a.loc 6) :
    OracleNativeInitializedExec lim P d s a b t ready ready ∧ b.mem = a.mem := by
  unfold highZetaLookupReadyLoop at hCode
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs' hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 6 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    have hI0 : 0 ≤ origin.loc 0-before.loc 6-1 := by omega
    have hI1 : origin.loc 0-before.loc 6-1 < origin.loc 0 := by omega
    obtain ⟨hStepTrack,hStepMem,hStepLo⟩ := oracleLightHighZetaLookupCall_initialized hs hStep
      (by simpa only [hLoc 2 (by decide) (by decide),hLoc 1 (by decide) (by decide)] using hTable)
      (by
        rw [hLoc 4 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact hPlaces _ hI0 hI1)
      (by
        rw [hMem,hLoc 4 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact hValues _ hI0 hI1) hLo
    have hStepLoc (i : ℕ) (hi : i ≠ 5) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaLookupReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 6 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨hTail,hTailMem⟩ := ih rfl
      (fun i h5 h6 => by simpa only [Function.update_of_ne h6,hStepLoc i h5] using hLoc i h5 h6)
      (hStepMem.trans hMem) (by simpa using hStepLo)
      (by simp [Expr.val,Op.eval,hI]; omega)
    exact ⟨.whileTrue hs' hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hTailMem.trans hStepMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Binary lifting uses the initialized offset and power spans, with
strictly positive loaded strides. It does not write to heap memory. -/
theorem oracleLightHighZetaLookup_initialized {lim : Limits} {P : Program}
    {d t pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (selectorMaskLookupBody pStep) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 2) (a.loc 1))
    (hPlaces : oracleLightDenseSpan ready (a.loc 4) (a.loc 0))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < a.mem (a.loc 4+i).toNat)
    (hLo : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d (selectorMaskLookupBody pStep) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorMaskLookupBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨hLoopTrack,hLoopMem⟩ := oracleLightHighZetaLookupLoop_initialized hs hLoop rfl
    (origin := a) hTable hPlaces hValues
    (by intro i _ h6; simp only [Function.update_of_ne h6])
    rfl (by simpa using hLo) (by simp [Expr.val])
  exact ⟨.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hLoopMem⟩

/-- Exact search semantics supplies the cut bound for the final offset
read. The structural proof consumes no uninitialized lookup workspace. -/
theorem oracleLightHighZetaBlockLocate_initialized {lim : Limits} {P : Program}
    {d t pLookup pStep : ℕ} {a b : State} {ready : Set ℤ}
    (hl : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (h : Exec lim P d (selectorHighZetaBlockLocateBody pLookup) a b t)
    (hTable : oracleLightDenseSpan ready (a.loc 3) (a.loc 2+1))
    (hPlaces : oracleLightDenseSpan ready (a.loc 4) (a.loc 1))
    (hValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 1 → 0 < a.mem (a.loc 4+i).toNat)
    (hCut : ∀ state cost, Exec lim P (d+1) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 1,a.loc 2+1,a.loc 3,a.loc 0+1,a.loc 4],a.mem⟩ state cost →
      1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 2+1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaBlockLocateBody pLookup)
      a b t ready final ∧ a.loc 5 ∈ final := by
  unfold selectorHighZetaBlockLocateBody at h ⊢
  cases h with | seq hCall hTail =>
  cases hCall with | call hSafe hEntry hDepth hRun =>
  rw [hl,Option.some.injEq] at hEntry
  cases hEntry
  have ⟨hTrack,_⟩ := oracleLightHighZetaLookup_initialized (ready := ready) hs hRun
    (by simpa [frame,Expr.val,Op.eval] using hTable)
    (by simpa [frame,Expr.val] using hPlaces)
    (by simpa [frame,Expr.val] using hValues) (by simp [frame])
  have hBound := hCut _ _ (by simpa [Expr.val,Op.eval] using hRun)
  cases hTail with | seq hCode hTail =>
  cases hCode with | set hCodeSafe =>
  cases hTail with | seq hOffset hTail =>
  cases hOffset with | set hOffsetSafe =>
  cases hTail with | seq hStore hRet =>
  cases hStore with | store ha hv hAddr =>
  cases hRet with | set hRetSafe =>
  refine ⟨_,.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hl hDepth hTrack)
    (.seq (.set hCodeSafe (by trivial)) (.seq (.set hOffsetSafe ?_)
      (.seq (.store ha hv hAddr (by trivial) (by trivial)) (.set hRetSafe (by trivial))))),?_⟩
  · simp only [OracleNativeExpressionReads,Expr.val,Op.eval,Function.update_self,
      Function.update_of_ne (by decide : 3 ≠ 6),true_and, and_true]
    apply hTable
    · omega
    · omega
  · simp [Expr.val,Function.update_of_ne]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighOwnerCatalogDigit_initialized {lim : Limits} {P : Program}
    {d t pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighOwnerCatalogDigitBody pDiv) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 4) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighOwnerCatalogDigitBody pDiv)
      a b t ready final ∧ a.loc 6 ∈ final := by
  unfold selectorHighOwnerCatalogDigitBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | call hs he hDepth hRun =>
  rw [hd,Option.some.injEq] at he
  cases he
  obtain ⟨r₁,hTrack,_⟩ := selectorNatDivmod_initialized hm hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  cases hTail with | seq hSecond hRet =>
  cases hSecond with | call hs' he' hDepth' hRun' =>
  rw [hd,Option.some.injEq] at he'
  cases he'
  have hPow' : oracleLightDenseSpan r₁ (a.loc 4) (a.loc 5) :=
    fun i hi hj => hTrack.keeps (hPowers i hi hj)
  obtain ⟨final,hTrack',hOut⟩ := selectorNatDivmod_initialized hm hq hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPow')
  cases hRet with | set hSafe =>
  have hOut' : a.loc 6 ∈ final := by simpa [frame,Expr.val,Function.update_of_ne] using hOut
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hd hDepth hTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hd hDepth' hTrack')
      (.set hSafe ?_)),hOut'⟩
  simpa [OracleNativeExpressionReads,Expr.val,Function.update_of_ne] using hOut'

private def highOwnerCatalogReadyStep (pDigit : ℕ) : Stmt :=
  .call pDigit [v 1,M (v 2 +' v 8),v 3,v 4,v 5,v 6,v 7 +' v 8] 9

private theorem oracleLightHighOwnerCatalogStep_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (highOwnerCatalogReadyStep pDigit) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 6))
    (hPlace : a.loc 2+a.loc 8 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d (highOwnerCatalogReadyStep pDigit)
      a b t ready final ∧ a.loc 7+a.loc 8 ∈ final := by
  unfold highOwnerCatalogReadyStep at h ⊢
  cases h with | call hs he hDepth hRun =>
  rw [hDigit,Option.some.injEq] at he
  cases he
  obtain ⟨final,hTrack,hOut⟩ := oracleLightHighOwnerCatalogDigit_initialized hd hm hq hRun
    (by simpa [frame,Expr.val] using hPowers)
  refine ⟨final,.call hs ?_ hDigit hDepth hTrack,by simpa [frame,Expr.val,Op.eval] using hOut⟩
  simp [OracleNativeExpressionReads,Expr.val,Op.eval,hPlace]

private def highOwnerCatalogReadyLoop (pDigit : ℕ) : Stmt :=
  .while (v 8 <' v 0) (highOwnerCatalogReadyStep pDigit ;; .set 8 (v 8 +' k 1))

private theorem oracleLightHighOwnerCatalogLoop_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d s a b t) (hCode : s = highOwnerCatalogReadyLoop pDigit)
    (hPowers : oracleLightDenseSpan known (origin.loc 5) (origin.loc 6))
    (hPlaces : oracleLightDenseSpan known (origin.loc 2) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 8, i ≠ 9 → a.loc i = origin.loc i)
    (hStart : 0 ≤ a.loc 8) (hPrefix : oracleLightDenseSpan ready (origin.loc 7) (a.loc 8)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 7) (origin.loc 0) := by
  unfold highOwnerCatalogReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 8 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    obtain ⟨live,hStepTrack,hWritten⟩ := oracleLightHighOwnerCatalogStep_initialized
      hDigit hd hm hq hStep
      (by
        rw [hLoc 5 (by decide) (by decide),hLoc 6 (by decide) (by decide)]
        exact fun i hi hEnd => hSubset (hPowers i hi hEnd))
      (by rw [hLoc 2 (by decide) (by decide)]; exact hSubset (hPlaces _ hStart hBound))
    have hWritten' : origin.loc 7+before.loc 8 ∈ live := by
      simpa only [hLoc 7 (by decide) (by decide)] using hWritten
    have hStepLoc (i : ℕ) (hi : i ≠ 9) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highOwnerCatalogReadyStep,Stmt.assigns] using hi)
    cases hInc with | set hIncSafe =>
    have hI := hStepLoc 8 (by decide)
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h8 h9 => by simpa only [Function.update_of_ne h8,hStepLoc i h9] using hLoc i h8 h9)
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 8
        · simpa only [heq] using hWritten'
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The catalog decoder initializes its complete digit tape from the
initialized place and binary power tables. -/
theorem oracleLightHighOwnerCatalogDecode_initialized {lim : Limits} {P : Program}
    {d t pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hd : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorHighOwnerCatalogDecodeBody pDigit) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 6))
    (hPlaces : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighOwnerCatalogDecodeBody pDigit)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 7) (a.loc 0) := by
  unfold selectorHighOwnerCatalogDecodeBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighOwnerCatalogLoop_initialized hDigit hd hm hq hLoop rfl
    (origin := a) (known := ready) (ready := ready) hPowers hPlaces Set.Subset.rfl
    (by intro i h8 _; simp only [Function.update_of_ne h8])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaParentReadyStep : Stmt :=
  .ite (M (v 1 +' v 5) =' k 1)
    (.store (v 3 +' v 5) (k 0))
    (.store (v 3 +' v 5) (M (v 2 +' v 4) +' k 1) ;;
     .set 4 (v 4 +' k 1))

private theorem oracleLightHighZetaParentStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaParentReadyStep a b t)
    (hMask : a.loc 1+a.loc 5 ∈ ready) (hLabel : a.loc 2+a.loc 4 ∈ ready) :
    OracleNativeInitializedExec lim P d highZetaParentReadyStep a b t ready
      (insert (a.loc 3+a.loc 5) ready) ∧
    a.loc 4 ≤ b.loc 4 ∧ b.loc 4 ≤ a.loc 4+1 := by
  unfold highZetaParentReadyStep at h ⊢
  cases h with
  | iteTrue hs hc hStore =>
    cases hStore with | store ha he hAddr =>
    exact ⟨.iteTrue hs hc (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
      Expr.val,Op.eval] using hMask) (.store ha he hAddr (by trivial) (by trivial)),le_rfl,by dsimp; omega⟩
  | iteFalse hs hc hNext =>
    cases hNext with | seq hStore hAdd =>
    cases hStore with | store ha he hAddr =>
    cases hAdd with | set hAddSafe =>
    refine ⟨.iteFalse hs hc (by simpa [OracleNativeConditionReads,OracleNativeExpressionReads,
      Expr.val,Op.eval] using hMask)
      (.seq (.store ha he hAddr (by trivial) ?_) (.set hAddSafe (by trivial))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hLabel
    · simp [Expr.val,Op.eval]

private def highZetaParentReadyLoop : Stmt :=
  .while (v 5 <' v 0) (highZetaParentReadyStep ;; .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaParentLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaParentReadyLoop)
    (hMask : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hLabels : oracleLightDenseSpan known (origin.loc 2) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 4, i ≠ 5 → a.loc i = origin.loc i)
    (hCursor : 0 ≤ a.loc 4 ∧ a.loc 4 ≤ a.loc 5)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 3) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 3) (origin.loc 0) := by
  unfold highZetaParentReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hStep hInc =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide)] using hc
    obtain ⟨hStepTrack,hCursor'⟩ := oracleLightHighZetaParentStep_initialized hStep
      (by rw [hLoc 1 (by decide) (by decide)]; exact hSubset (hMask _ (by omega) hBound))
      (by rw [hLoc 2 (by decide) (by decide)]; exact hSubset (hLabels _ (by omega) (by omega)))
    have hStepLoc (i : ℕ) (hi : i ≠ 4) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaParentReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 5 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h4 h5 => by simpa only [Function.update_of_ne h5,hStepLoc i h4] using hLoc i h4 h5)
      (by simp only [Function.update_of_ne (by decide : 4 ≠ 5),Function.update_self,Expr.val,Op.eval,hI]
          omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 5
        · rw [heq,← hLoc 3 (by decide) (by decide)]
          exact Set.mem_insert _ _
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The merge reads only initialized mask and label tapes. A label
cursor cannot advance past the ambient site cursor. -/
theorem oracleLightHighZetaParentDigits_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaParentDigitsBody a b t)
    (hMask : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hLabels : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaParentDigitsBody
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 3) (a.loc 0) := by
  unfold selectorHighZetaParentDigitsBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighZetaParentLoop_initialized hLoop rfl
    (origin := a) (known := ready) (ready := ready) hMask hLabels Set.Subset.rfl
    (by intro i h4 h5; simp only [Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.set hZero (by trivial)) (.seq (.seq (.set hIdx (by trivial)) hLoopTrack)
    (.set hRet (by trivial))),hSpan⟩

/-- Both positional decodes initialize the tapes needed by the merge.
The merged parent buffer is ready for the child and link readers. -/
theorem oracleLightHighZetaDecodeKey_initialized {lim : Limits} {P : Program}
    {d t pDecode pMerge pDigit pDiv pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (h : Exec lim P d (selectorHighZetaDecodeKeyBody pDecode pMerge) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 6) (a.loc 7))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 3) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 4) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaDecodeKeyBody pDecode pMerge)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) (a.loc 0) := by
  unfold selectorHighZetaDecodeKeyBody at h ⊢
  cases h with | seq hMask hTail =>
  cases hMask with | call hs hm' hDepth hRun =>
  rw [hDecode,Option.some.injEq] at hm'
  cases hm'
  obtain ⟨r₁,hMaskTrack,hMaskOut⟩ := oracleLightHighOwnerCatalogDecode_initialized
    hDigit hDiv hm hq hRun (by simpa [frame,Expr.val] using hPowers) (by simpa [frame,Expr.val] using hPlaces2)
  cases hTail with | seq hLabel hMergeRun =>
  cases hLabel with | call hs' he' hDepth' hRun' =>
  rw [hDecode,Option.some.injEq] at he'
  cases he'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 6) (a.loc 7) :=
    fun i hi hj => hMaskTrack.keeps (hPowers i hi hj)
  have hPlaces4' : oracleLightDenseSpan r₁ (a.loc 4) (a.loc 0) :=
    fun i hi hj => hMaskTrack.keeps (hPlaces4 i hi hj)
  obtain ⟨r₂,hLabelTrack,hLabelOut⟩ := oracleLightHighOwnerCatalogDecode_initialized hDigit hDiv hm hq hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces4')
  cases hMergeRun with | call hSafe hEntry hMergeDepth hMergeExec =>
  rw [hMerge,Option.some.injEq] at hEntry
  cases hEntry
  have hMaskSpan : oracleLightDenseSpan r₂ (a.loc 8) (a.loc 0) := by
    intro i hi hj
    apply hLabelTrack.keeps
    exact hMaskOut i hi (by simpa [frame,Expr.val] using hj)
  have hLabelSpan : oracleLightDenseSpan r₂ (a.loc 9) (a.loc 0) := by
    simpa [frame,Expr.val,Function.update_of_ne] using hLabelOut
  obtain ⟨final,hMergeTrack,hOut⟩ := oracleLightHighZetaParentDigits_initialized hMergeExec
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMaskSpan)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabelSpan)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hDecode hDepth hMaskTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hDecode hDepth' hLabelTrack)
      (.call hSafe (by simp [OracleNativeExpressionReads]) hMerge hMergeDepth hMergeTrack)),
    by simpa [frame,Expr.val,Function.update_of_ne] using hOut⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightZetaRankLookup_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaRankLookupBody a b t)
    (hOffset : a.loc 1+a.loc 2 ∈ ready) :
    OracleNativeInitializedExec lim P d selectorHighZetaRankLookupBody a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorHighZetaRankLookupBody at h ⊢
  cases h with | set hs =>
  exact ⟨.set hs (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hOffset),rfl⟩

private def highZetaLinkReadyBranch (pRank : ℕ) : Stmt :=
  .ite (v 4 =' k 1)
    (.call pRank [v 0,v 2,M (v 3 +' k 2 *' v 7),M (v 3 +' (k 2 *' v 7 +' k 1))] 8)
    (.set 8 (v 5))

private def highZetaLinkReadyStep (pRank : ℕ) : Stmt :=
  highZetaLinkReadyBranch pRank ;;
  .store (v 6 +' (v 7 +' k 1)) (v 8)

private theorem oracleLightZetaLinkStep_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (highZetaLinkReadyStep pRank) a b t)
    (hKey : a.loc 4 = 1 →
      a.loc 3+2*a.loc 7 ∈ ready ∧ a.loc 3+(2*a.loc 7+1) ∈ ready ∧
      a.loc 2+a.mem (a.loc 3+2*a.loc 7).toNat ∈ ready) :
    OracleNativeInitializedExec lim P d (highZetaLinkReadyStep pRank) a b t ready
      (insert (a.loc 6+(a.loc 7+1)) ready) ∧
    ∀ x ≠ (a.loc 6+(a.loc 7+1)).toNat, b.mem x = a.mem x := by
  unfold highZetaLinkReadyStep at h ⊢
  cases h with | @seq _ _ c _ _ _ tBranch _ hBranch hStore =>
  have hLoc (i : ℕ) (hi : i ≠ 8) : c.loc i = a.loc i :=
    hBranch.loc_eq_of_notMem_assigns (y := i) (by simpa [highZetaLinkReadyBranch,Stmt.assigns] using hi)
  have hBranch' : OracleNativeInitializedExec lim P d (highZetaLinkReadyBranch pRank) a c tBranch ready ready ∧ c.mem = a.mem := by
    unfold highZetaLinkReadyBranch at hBranch ⊢
    cases hBranch with
    | iteTrue hs hc hCall =>
      have hActive : a.loc 4 = 1 := hc
      obtain ⟨hMask,hLabel,hOffset⟩ := hKey hActive
      cases hCall with | call hSafe hEntry hDepth hRun =>
      rw [hr,Option.some.injEq] at hEntry
      cases hEntry
      have hColumn := oracleLightZetaRankLookup_initialized hRun
        (by simpa [frame,Expr.val,Op.eval] using hOffset)
      exact ⟨.iteTrue hs hc (by trivial) (.call hSafe (by
        simp [OracleNativeExpressionReads,Expr.val,Op.eval,hMask,hLabel]) hr hDepth hColumn.1),hColumn.2⟩
    | iteFalse hs hc hSet =>
      cases hSet with | set hSafe =>
      exact ⟨.iteFalse hs hc (by trivial) (.set hSafe (by trivial)),rfl⟩
  cases hStore with | store hAddr hValue hDest =>
  have hDst : (v 6 +' (v 7 +' k 1)).val c = a.loc 6+(a.loc 7+1) := by
    simp [Expr.val,Op.eval,hLoc 6 (by decide),hLoc 7 (by decide)]
  refine ⟨?_,?_⟩
  · rw [← hDst]
    exact .seq hBranch'.1 (.store hAddr hValue hDest (by trivial) (by trivial))
  · intro x hx
    dsimp only
    rw [hDst,Function.update_of_ne hx,hBranch'.2]

private def highZetaLinkReadyLoop (pRank : ℕ) : Stmt :=
  .while (v 7 <' k 4) (highZetaLinkReadyStep pRank ;; .set 7 (v 7 +' k 1))

private theorem oracleLightZetaLinkLoop_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaLinkReadyLoop pRank)
    (hKey : origin.loc 4 = 1 → ∀ i : ℤ, 0 ≤ i → i < 4 →
      origin.loc 3+2*i ∈ known ∧ origin.loc 3+(2*i+1) ∈ known ∧
        origin.loc 2+origin.mem (origin.loc 3+2*i).toNat ∈ known)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (origin.loc 3+2*i).toNat ≠ (origin.loc 6+j).toNat)
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 7, i ≠ 8 → a.loc i = origin.loc i)
    (hMaskMem : ∀ i : ℤ, 0 ≤ i → i < 4 →
      a.mem (origin.loc 3+2*i).toNat = origin.mem (origin.loc 3+2*i).toNat)
    (hStart : 0 ≤ a.loc 7)
    (hPrefix : oracleLightDenseSpan ready (origin.loc 6) (a.loc 7+1)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 6) 5 := by
  unfold highZetaLinkReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    change ¬ before.loc 7 < 4 at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    have hBound : before.loc 7 < 4 := hc
    have hKey' : before.loc 4 = 1 →
        before.loc 3+2*before.loc 7 ∈ ready ∧ before.loc 3+(2*before.loc 7+1) ∈ ready ∧
          before.loc 2+before.mem (before.loc 3+2*before.loc 7).toNat ∈ ready := by
      rw [hLoc 4 (by decide) (by decide),hLoc 3 (by decide) (by decide),
        hLoc 2 (by decide) (by decide),hMaskMem _ hStart hBound]
      intro ha
      obtain ⟨h0,h1,h2⟩ := hKey ha _ hStart hBound
      exact ⟨hSubset h0,hSubset h1,hSubset h2⟩
    obtain ⟨hStepTrack,hStepMem⟩ := oracleLightZetaLinkStep_initialized hr hStep hKey'
    have hStepLoc (i : ℕ) (hi : i ≠ 8) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaLinkReadyStep,highZetaLinkReadyBranch,Stmt.assigns] using hi)
    have hI := hStepLoc 7 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h7 h8 => by simpa only [Function.update_of_ne h7,hStepLoc i h8] using hLoc i h7 h8)
      (by
        intro i hi hEnd
        refine (hStepMem _ ?_).trans (hMaskMem i hi hEnd)
        rw [hLoc 6 (by decide) (by decide)]
        exact hApart i (before.loc 7+1) hi hEnd (by omega) (by omega))
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 7+1
        · rw [heq,← hLoc 6 (by decide) (by decide)]
          exact Set.mem_insert _ _
        · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every five-word output cell is written. On the private branch the
rank lookup reads only initialized key pairs and their selected mask offsets. -/
theorem oracleLightZetaLinks_initialized {lim : Limits} {P : Program}
    {d t pRank : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaLinksBody pRank) a b t)
    (hKey : a.loc 4 = 1 → ∀ i : ℤ, 0 ≤ i → i < 4 →
      a.loc 3+2*i ∈ ready ∧ a.loc 3+(2*i+1) ∈ ready ∧
        a.loc 2+a.mem (a.loc 3+2*i).toNat ∈ ready)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 3+2*i).toNat ≠ (a.loc 6+j).toNat) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinksBody pRank)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 6) 5 := by
  unfold selectorHighZetaLinksBody at h ⊢
  cases h with | seq hFirst hTail =>
  cases hFirst with | store ha hv hAddr =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightZetaLinkLoop_initialized hr hLoop rfl
    (origin := a) (known := ready) (ready := insert (a.loc 6) ready) hKey hApart
    (Set.subset_insert ..)
    (by intro i h7 _; simp only [Function.update_of_ne h7])
    (by
      intro i hi hEnd
      have hNe := hApart i 0 hi hEnd (by decide) (by decide)
      simpa [Expr.val] using
        (Function.update_of_ne (by simpa using hNe) ((v 0 +' v 1).val a) a.mem))
    (by simp [Expr.val]) (by
      intro i hi hEnd
      have he : i = 0 := by simp [Expr.val] at hEnd; omega
      subst i
      simp)
  exact ⟨live,.seq (.store ha hv hAddr (by trivial) (by trivial))
    (.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial))),hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaCompactReadyStep : Stmt :=
  .set 6 (M (v 1 +' v 5)) ;;
  .ite (v 6 =' k 0) (.set 7 (k 1)) (.set 7 (k 0)) ;;
  .store (v 2 +' v 5) (v 7) ;;
  .store (v 3 +' v 4) (v 6 -' k 1) ;;
  .set 4 (v 4 +' (k 1 -' v 7))

private theorem oracleLightHighZetaCompactStep_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaCompactReadyStep a b t)
    (hRead : a.loc 1+a.loc 5 ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d highZetaCompactReadyStep a b t ready final ∧
      a.loc 2+a.loc 5 ∈ final ∧ a.loc 3+a.loc 4 ∈ final ∧
      a.loc 4 ≤ b.loc 4 ∧ b.loc 4 ≤ a.loc 4+1 := by
  unfold highZetaCompactReadyStep at h ⊢
  cases h with | seq hLoad hTail =>
  cases hLoad with | set hLoadSafe =>
  cases hTail with | seq hFlag hTail =>
  cases hFlag with
  | iteTrue hs hc hSet =>
    cases hSet with | set hSafe =>
    cases hTail with | seq hMask hTail =>
    cases hMask with | store ha he hAddr =>
    cases hTail with | seq hLabel hEnd =>
    cases hLabel with | store hla hle hlAddr =>
    cases hEnd with | set hInc =>
    refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.iteTrue hs hc (by trivial) (.set hSafe (by trivial)))
      (.seq (.store ha he hAddr (by trivial) (by trivial))
        (.seq (.store hla hle hlAddr (by trivial) (by trivial)) (.set hInc (by trivial))))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    · simp [Expr.val,Op.eval,Function.update_of_ne]
  | iteFalse hs hc hSet =>
    cases hSet with | set hSafe =>
    cases hTail with | seq hMask hTail =>
    cases hMask with | store ha he hAddr =>
    cases hTail with | seq hLabel hEnd =>
    cases hLabel with | store hla hle hlAddr =>
    cases hEnd with | set hInc =>
    refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.iteFalse hs hc (by trivial) (.set hSafe (by trivial)))
      (.seq (.store ha he hAddr (by trivial) (by trivial))
        (.seq (.store hla hle hlAddr (by trivial) (by trivial)) (.set hInc (by trivial))))),?_⟩
    · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead
    · simp [Expr.val,Op.eval,Function.update_of_ne]

private def highZetaCompactReadyLoop : Stmt :=
  .while (v 5 <' v 0) (highZetaCompactReadyStep ;; .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaCompactLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {known ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaCompactReadyLoop)
    (hRaw : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 4, i ≠ 5 → i ≠ 6 → i ≠ 7 → a.loc i = origin.loc i)
    (hCursor : 0 ≤ a.loc 4 ∧ 0 ≤ a.loc 5)
    (hMask : oracleLightDenseSpan ready (origin.loc 2) (a.loc 5))
    (hLabels : oracleLightDenseSpan ready (origin.loc 3) (a.loc 4)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 2) (origin.loc 0) ∧
      oracleLightDenseSpan final (origin.loc 3) (b.loc 4) := by
  unfold highZetaCompactReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_,hLabels⟩
    intro i hi hEnd
    simp only [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide) (by decide)] at hf
    exact hMask i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hStep hInc =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide) (by decide)] using hc
    obtain ⟨live,hStepTrack,hWrittenMask,hWrittenLabel,hLo,hHi⟩ :=
      oracleLightHighZetaCompactStep_initialized hStep (by
        rw [hLoc 1 (by decide) (by decide) (by decide) (by decide)]
        exact hSubset (hRaw _ hCursor.2 hBound))
    have hWrittenMask' : origin.loc 2+before.loc 5 ∈ live := by
      simpa only [hLoc 2 (by decide) (by decide) (by decide) (by decide)] using hWrittenMask
    have hWrittenLabel' : origin.loc 3+before.loc 4 ∈ live := by
      simpa only [hLoc 3 (by decide) (by decide) (by decide) (by decide)] using hWrittenLabel
    have hStepLoc (i : ℕ) (h4 : i ≠ 4) (h6 : i ≠ 6) (h7 : i ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaCompactReadyStep,Stmt.assigns] using ⟨h6,h7,h4⟩)
    have hI := hStepLoc 5 (by decide) (by decide) (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hMaskOut,hLabelsOut⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h4 h5 h6 h7 => by simpa only [Function.update_of_ne h5,hStepLoc i h4 h6 h7] using hLoc i h4 h5 h6 h7)
      (by simp only [Function.update_of_ne (by decide : 4 ≠ 5),Function.update_self,Expr.val,Op.eval,hI]
          omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = before.loc 5
        · simpa only [heq] using hWrittenMask'
        · exact hStepTrack.keeps (hMask i hi (by omega)))
      (by
        intro i hi hEnd
        simp only [Function.update_of_ne (by decide : 4 ≠ 5)] at hEnd
        by_cases heq : i = before.loc 4
        · simpa only [heq] using hWrittenLabel'
        · exact hStepTrack.keeps (hLabels i hi (by omega)))
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hMaskOut,hLabelsOut⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaDigitCompact_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaDigitCompactBody a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaDigitCompactBody
      a b t ready final ∧
      oracleLightDenseSpan final (a.loc 2) (a.loc 0) ∧ oracleLightDenseSpan final (a.loc 3) (b.loc 0) := by
  unfold selectorHighZetaDigitCompactBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hMask,hLabels⟩ := oracleLightHighZetaCompactLoop_initialized hLoop rfl
    (origin := a) (known := ready) (ready := ready) hRaw Set.Subset.rfl
    (by intro i h4 h5 _ _; simp only [Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.set hZero (by trivial)) (.seq (.seq (.set hIdx (by trivial)) hLoopTrack)
    (.set hRet (by trivial))),hMask,by simpa [Expr.val] using hLabels⟩

private def highZetaPackReadyLoop : Stmt :=
  .while (v 5 <' v 0)
    ((.set 3 (v 3 +' v 4 *' M (v 2 +' v 5)) ;; .set 4 (v 4 *' v 1)) ;;
      .set 5 (v 5 +' k 1))

private theorem oracleLightHighZetaPackLoop_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {s : Stmt} {origin a b : State} {ready : Set ℤ}
    (h : Exec lim P d s a b t) (hCode : s = highZetaPackReadyLoop)
    (hDigits : oracleLightDenseSpan ready (origin.loc 2) (origin.loc 0))
    (hLoc : ∀ i ≠ 3, i ≠ 4 → i ≠ 5 → a.loc i = origin.loc i)
    (hIdx : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d s a b t ready ready := by
  unfold highZetaPackReadyLoop at hCode
  induction h with
  | whileFalse hs hf =>
    cases hCode
    exact .whileFalse hs hf (by trivial)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hPair hInc =>
    cases hPair with | seq hFirst hSecond =>
    cases hFirst with | set hFirstSafe =>
    cases hSecond with | set hSecondSafe =>
    cases hInc with | set hIncSafe =>
    have hBound : before.loc 5 < origin.loc 0 := by
      simpa [Cond.Holds,Expr.val,hLoc 0 (by decide) (by decide) (by decide)] using hc
    have hRead : before.loc 2+before.loc 5 ∈ ready := by
      rw [hLoc 2 (by decide) (by decide) (by decide)]
      exact hDigits _ hIdx hBound
    have hTail := ih rfl
      (fun i h3 h4 h5 => by simpa only [Function.update_of_ne h3,Function.update_of_ne h4,
        Function.update_of_ne h5] using hLoc i h3 h4 h5)
      (by simp [Expr.val,Op.eval]; omega)
    exact .whileTrue hs hc (by trivial)
      (.seq (.seq (.set hFirstSafe (by
        simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRead))
        (.set hSecondSafe (by trivial))) (.set hIncSafe (by trivial))) hTail
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaPackDigits_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaPackDigitsBody a b t)
    (hDigits : oracleLightDenseSpan ready (a.loc 2) (a.loc 0)) :
    OracleNativeInitializedExec lim P d selectorHighZetaPackDigitsBody a b t ready ready := by
  unfold selectorHighZetaPackDigitsBody at h ⊢
  cases h with | seq hZero hTail =>
  cases hZero with | set hZero =>
  cases hTail with | seq hOne hTail =>
  cases hOne with | set hOne =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  have hLoopTrack := oracleLightHighZetaPackLoop_initialized hLoop rfl (origin := a) hDigits
    (by intro i h3 h4 h5; simp only [Function.update_of_ne h3,Function.update_of_ne h4,Function.update_of_ne h5])
    (by simp [Expr.val])
  exact .seq (.set hZero (by trivial)) (.seq (.set hOne (by trivial))
    (.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial))))

theorem oracleLightHighZetaPackKey_initialized {lim : Limits} {P : Program}
    {d t pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaPackKeyBody pPack) a b t)
    (hMask : oracleLightDenseSpan ready (a.loc 2) (a.loc 0))
    (hLabels : oracleLightDenseSpan ready (a.loc 3) (a.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaPackKeyBody pPack)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaPackKeyBody at h ⊢
  cases h with | seq hMaskCall hTail =>
  cases hMaskCall with | call hs hmf hDepth hRun =>
  rw [hp,Option.some.injEq] at hmf
  cases hmf
  have hMaskTrack := oracleLightHighZetaPackDigits_initialized hRun
    (by simpa [frame,Expr.val] using hMask)
  cases hTail with | seq hLabelCall hTail =>
  cases hLabelCall with | call hs' he' hDepth' hRun' =>
  rw [hp,Option.some.injEq] at he'
  cases he'
  have hLabelTrack := oracleLightHighZetaPackDigits_initialized hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabels)
  cases hTail with | seq hFirst hTail =>
  cases hFirst with | store hfa hfv hfDst =>
  cases hTail with | seq hSecond hRet =>
  cases hSecond with | store hsa hsv hsDst =>
  cases hRet with | set hRet =>
  refine ⟨_,.seq (.call hs (by simp [OracleNativeExpressionReads]) hp hDepth hMaskTrack)
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hp hDepth' hLabelTrack)
      (.seq (.store hfa hfv hfDst (by trivial) (by trivial))
        (.seq (.store hsa hsv hsDst (by trivial) (by trivial)) (.set hRet (by trivial))))),?_⟩
  simp [Expr.val,Op.eval,Function.update_of_ne]

/-- The first call's returned ordinary count governs the second call's
ready span. No initialization is needed for trailing ordinary scratch. -/
theorem oracleLightHighZetaCompactKey_initialized {lim : Limits} {P : Program}
    {d t pCompact pKey pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hk : P[pKey]? = some (selectorHighZetaPackKeyBody pPack))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaCompactKeyBody pCompact pKey) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaCompactKeyBody pCompact pKey)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaCompactKeyBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hs he hDepth hRun =>
  rw [hc,Option.some.injEq] at he
  cases he
  obtain ⟨live,hCompact,hMask,hLabels⟩ := oracleLightHighZetaDigitCompact_initialized hRun
    (by simpa [frame,Expr.val] using hRaw)
  cases hSecond with | call hs' he' hDepth' hRun' =>
  rw [hk,Option.some.injEq] at he'
  cases he'
  obtain ⟨final,hPack,h0,h1⟩ := oracleLightHighZetaPackKey_initialized hp hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hMask)
    (by simpa [frame,Expr.val,Function.update_of_ne] using hLabels)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hc hDepth hCompact)
    (.call hs' (by simp [OracleNativeExpressionReads]) hk hDepth' hPack),
    by simpa [frame,Expr.val,Function.update_of_ne] using h0,
    by simpa [frame,Expr.val,Function.update_of_ne] using h1⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightHighZetaChildKey_initialized {lim : Limits} {P : Program}
    {d t pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaChildKeyBody pKey) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaChildKeyBody pKey)
      a b t ready final ∧ a.loc 4 ∈ final ∧ a.loc 4+1 ∈ final := by
  unfold selectorHighZetaChildKeyBody at h ⊢
  cases h with | seq hLoad hTail =>
  cases hLoad with | set hLoadSafe =>
  cases hTail with | seq hStore hTail =>
  cases hStore with | store hAddr hValue hDst =>
  cases hTail with | seq hCall hRestore =>
  cases hCall with | call hs he hDepth hRun =>
  rw [hKey,Option.some.injEq] at he
  cases he
  have hRaw' : oracleLightDenseSpan (insert (a.loc 1+a.loc 5) ready) (a.loc 1) (a.loc 0) :=
    fun i hi hj => Set.mem_insert_of_mem _ (hRaw i hi hj)
  obtain ⟨final,hTrack,h0,h1⟩ := oracleLightHighZetaCompactKey_initialized hc hPair hp hRun
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRaw')
  cases hRestore with | store hra hrv hrDst =>
  refine ⟨_,.seq (.set hLoadSafe ?_) (.seq (.store hAddr hValue hDst (by trivial) (by trivial))
    (.seq (.call hs (by simp [OracleNativeExpressionReads]) hKey hDepth hTrack)
      (.store hra hrv hrDst (by trivial) (by trivial)))),?_⟩
  · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hRaw _ hCoord.1 hCoord.2
  · exact ⟨Set.mem_insert_of_mem _ (by simpa [frame,Expr.val,Function.update_of_ne] using h0),
      Set.mem_insert_of_mem _ (by simpa [frame,Expr.val,Function.update_of_ne] using h1)⟩

private def highZetaChildrenReadyStep (pChild : ℕ) : Stmt :=
  .call pChild [v 0,v 1,v 2,v 3,v 4 +' k 2 *' v 6,v 5,v 6] 7

private theorem oracleLightHighZetaChildrenStep_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (highZetaChildrenReadyStep pChild) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (highZetaChildrenReadyStep pChild)
      a b t ready final ∧ a.loc 4+2*a.loc 6 ∈ final ∧ a.loc 4+2*a.loc 6+1 ∈ final := by
  unfold highZetaChildrenReadyStep at h ⊢
  cases h with | call hs he hDepth hRun =>
  rw [hChild,Option.some.injEq] at he
  cases he
  obtain ⟨final,hTrack,h0,h1⟩ := oracleLightHighZetaChildKey_initialized hc hPair hKey hp hRun
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
  exact ⟨final,.call hs (by simp [OracleNativeExpressionReads]) hChild hDepth hTrack,
    by simpa [frame,Expr.val,Op.eval] using h0,by simpa [frame,Expr.val,Op.eval] using h1⟩

private def highZetaChildrenReadyLoop (pChild : ℕ) : Stmt :=
  .while (v 6 <' k 4) (highZetaChildrenReadyStep pChild ;; .set 6 (v 6 +' k 1))

private theorem oracleLightHighZetaChildrenLoop_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {s : Stmt}
    {origin a b : State} {known ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d s a b t) (hCode : s = highZetaChildrenReadyLoop pChild)
    (hRaw : oracleLightDenseSpan known (origin.loc 1) (origin.loc 0))
    (hCoord : 0 ≤ origin.loc 5 ∧ origin.loc 5 < origin.loc 0)
    (hSubset : known ⊆ ready) (hLoc : ∀ i ≠ 6, i ≠ 7 → a.loc i = origin.loc i)
    (hIdx : 0 ≤ a.loc 6) (hPrefix : oracleLightDenseSpan ready (origin.loc 4) (2*a.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final (origin.loc 4) 8 := by
  unfold highZetaChildrenReadyLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_⟩
    intro i hi hEnd
    change ¬ before.loc 6 < 4 at hf
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body t₁ t₂ hs hc' hRound _ _ ih =>
    cases hCode
    cases hRound with | seq hStep hInc =>
    obtain ⟨live,hStepTrack,hFirst,hSecond⟩ := oracleLightHighZetaChildrenStep_initialized
      hChild hc hPair hKey hp hStep
      (by
        rw [hLoc 1 (by decide) (by decide),hLoc 0 (by decide) (by decide)]
        exact fun i hi hEnd => hSubset (hRaw i hi hEnd))
      (by simpa only [hLoc 5 (by decide) (by decide),hLoc 0 (by decide) (by decide)] using hCoord)
    have hFirst' : origin.loc 4+2*before.loc 6 ∈ live := by
      simpa only [hLoc 4 (by decide) (by decide)] using hFirst
    have hSecond' : origin.loc 4+2*before.loc 6+1 ∈ live := by
      simpa only [hLoc 4 (by decide) (by decide)] using hSecond
    have hStepLoc (i : ℕ) (hi : i ≠ 7) :=
      hStep.loc_eq_of_notMem_assigns (y := i)
        (by simpa [highZetaChildrenReadyStep,Stmt.assigns] using hi)
    have hI := hStepLoc 6 (by decide)
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail,hSpan⟩ := ih rfl (hSubset.trans hStepTrack.keeps)
      (fun i h6 h7 => by simpa only [Function.update_of_ne h6,hStepLoc i h7] using hLoc i h6 h7)
      (by simp [Expr.val,Op.eval,hI]; omega)
      (by
        intro i hi hEnd
        simp only [Function.update_self,Expr.val,Op.eval,hI] at hEnd
        by_cases heq : i = 2*before.loc 6
        · simpa only [heq] using hFirst'
        · by_cases heq' : i = 2*before.loc 6+1
          · simpa only [heq',add_assoc] using hSecond'
          · exact hStepTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨final,.whileTrue hs hc' (by trivial) (.seq hStepTrack (.set hIncSafe (by trivial))) hTail,
      hSpan⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightHighZetaChildKeys_initialized {lim : Limits} {P : Program}
    {d t pChild pKey pCompact pPair pPack : ℕ} {a b : State} {ready : Set ℤ}
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaChildKeysBody pChild)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 4) 8 := by
  unfold selectorHighZetaChildKeysBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hIdx hLoop =>
  cases hIdx with | set hIdx =>
  cases hRet with | set hRet =>
  obtain ⟨live,hLoopTrack,hSpan⟩ := oracleLightHighZetaChildrenLoop_initialized
    hChild hc hPair hKey hp hLoop rfl (origin := a) (known := ready) (ready := ready) hRaw hCoord
    Set.Subset.rfl (by intro i h6 _; simp only [Function.update_of_ne h6])
    (by simp [Expr.val]) (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
  exact ⟨live,.seq (.seq (.set hIdx (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def highZetaPrivateTest : Stmt :=
  .ite (M (v 1 +' v 5) =' k 0) (.set 11 (k 1)) (.set 11 (k 0))

private theorem oracleLightHighZetaPrivateTest_initialized {lim : Limits} {P : Program}
    {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d highZetaPrivateTest a b t) (hRaw : a.loc 1+a.loc 5 ∈ ready) :
    OracleNativeInitializedExec lim P d highZetaPrivateTest a b t ready ready ∧ b.mem = a.mem := by
  unfold highZetaPrivateTest at h ⊢
  have hTest : OracleNativeConditionReads a ready (M (v 1 +' v 5) =' k 0) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval] using hRaw
  cases h with
  | iteTrue hs hc hSet =>
    cases hSet with | set hSafe =>
    exact ⟨.iteTrue hs hc hTest (.set hSafe (by trivial)),rfl⟩
  | iteFalse hs hc hSet =>
    cases hSet with | set hSafe =>
    exact ⟨.iteFalse hs hc hTest (.set hSafe (by trivial)),rfl⟩

/-- The child writer authenticates initialized key records. Numeric
range of the emitted mask keys is the semantic input to the bounded
offset read in the linked row. -/
theorem oracleLightHighZetaLinksFromDigits_initialized {lim : Limits} {P : Program}
    {d t pChildren pChild pKey pCompact pPair pPack pLinks pRank : ℕ}
    {a b : State} {ready : Set ℤ} {blocks : ℤ}
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaLinksFromDigitsBody pChildren pLinks) a b t)
    (hRaw : oracleLightDenseSpan ready (a.loc 1) (a.loc 0))
    (hCoord : 0 ≤ a.loc 5 ∧ a.loc 5 < a.loc 0)
    (hOffsets : oracleLightDenseSpan ready (a.loc 8) blocks)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 4+2*i).toNat ≠ (a.loc 10+j).toNat)
    (hCodeFits : ∀ b cost, Exec lim P (d+1) (selectorHighZetaChildKeysBody pChild)
      ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5],a.mem⟩ b cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ b.mem (a.loc 4+2*i).toNat ∧ b.mem (a.loc 4+2*i).toNat < blocks) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinksFromDigitsBody pChildren pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 10) 5 := by
  unfold selectorHighZetaLinksFromDigitsBody at h ⊢
  cases h with | seq hChildCall hTail =>
  cases hChildCall with | call hs he hDepth hRun =>
  rw [hChildren,Option.some.injEq] at he
  cases he
  have hCode := hCodeFits _ _ (by simpa [Expr.val] using hRun)
  obtain ⟨live,hChildTrack,hKeySpan⟩ := oracleLightHighZetaChildKeys_initialized
    hChild hc hPair hKey hp hRun
    (by simpa [frame,Expr.val] using hRaw)
    (by simpa [frame,Expr.val] using hCoord)
  cases hTail with | @seq _ pre after _ _ _ _ _ hTest hLinkCall =>
  have hRawHere : a.loc 1+a.loc 5 ∈ live := hChildTrack.keeps (hRaw _ hCoord.1 hCoord.2)
  obtain ⟨hTestTrack,hMem⟩ := oracleLightHighZetaPrivateTest_initialized hTest
    (by simpa only [Function.update_of_ne (by decide : 1 ≠ 0),Function.update_of_ne (by decide : 5 ≠ 0)] using hRawHere)
  have hReg' (i : ℕ) (hi : i ≠ 11) (hi' : i ≠ 0) : after.loc i = a.loc i := by
    have hReg := hTest.loc_eq_of_notMem_assigns (y := i) (by simpa [Stmt.assigns] using hi)
    simpa only [Function.update_of_ne hi'] using hReg
  cases hLinkCall with | call hs' he' hDepth' hRun' =>
  rw [hLinks,Option.some.injEq] at he'
  cases he'
  have hKeySpan' : oracleLightDenseSpan live (a.loc 4) 8 := by
    simpa [frame,Expr.val] using hKeySpan
  obtain ⟨final,hLinksTrack,hSpan⟩ := oracleLightZetaLinks_initialized hRank hRun'
    (by
      intro _ i hi hEnd
      change after.loc 4+2*i ∈ live ∧ after.loc 4+(2*i+1) ∈ live ∧
        after.loc 8+after.mem (after.loc 4+2*i).toNat ∈ live
      rw [hReg' 4 (by decide) (by decide),hReg' 8 (by decide) (by decide),hMem]
      obtain ⟨hm0,hm1⟩ := hCode i hi hEnd
      exact ⟨hKeySpan' _ (by omega) (by omega),hKeySpan' _ (by omega) (by omega),
        hChildTrack.keeps (hOffsets _ hm0 hm1)⟩)
    (by simpa [frame,Expr.val,hReg' 4 (by decide) (by decide),hReg' 10 (by decide) (by decide)] using hApart)
  exact ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hChildren hDepth hChildTrack)
    (.seq hTestTrack (.call hs' (by simp [OracleNativeExpressionReads]) hLinks hDepth' hLinksTrack)),
    by simpa [frame,Expr.val,hReg' 10 (by decide) (by decide)] using hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Shared dense-rank locate and decode, followed by a linked row writer. -/
theorem oracleLightHighRankedRow_initialized {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecodeKey pDecode pDigit pDiv pMod pQuot pMerge pLinks : ℕ} {rowBody : Stmt}
    {a b : State} {ready : Set ℤ}
    (hLocate : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDecodeKey : P[pDecodeKey]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinks : P[pLinks]? = some rowBody)
    (h : Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks) a b t)
    (hOffset : oracleLightDenseSpan ready (a.loc 4) (a.loc 3+1))
    (hSearchPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 2))
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → 0 < a.mem (a.loc 5+i).toNat)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 10))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 7) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 8) (a.loc 0))
    (hCut : ∀ state cost, Exec lim P (d+2) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 2,a.loc 3+1,a.loc 4,a.loc 1+1,a.loc 5],a.mem⟩ state cost →
        1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 3+1)
    (hRow : ∀ located locateTime,
      Exec lim P (d+1) (selectorHighZetaBlockLocateBody pLookup)
        ⟨frame [a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ located locateTime →
      ∀ decoded decodeTime, Exec lim P (d+1) (selectorHighZetaDecodeKeyBody pDecode pMerge)
        ⟨frame [a.loc 0,located.mem (a.loc 6).toNat,located.loc 0,a.loc 7,a.loc 8,a.loc 9,
          a.loc 5,a.loc 10,a.loc 11,a.loc 12,a.loc 13],located.mem⟩ decoded decodeTime →
      ∀ {state : State} {cost : ℕ} {live : Set ℤ},
      oracleLightDenseSpan live (a.loc 13) (a.loc 0) →
      oracleLightDenseSpan live (a.loc 4) (a.loc 3) →
      Exec lim P (d+1) rowBody ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,
        a.loc 17,a.loc 18,a.loc 1,a.loc 4,a.loc 19,a.loc 20],decoded.mem⟩ state cost →
      ∃ final, OracleNativeInitializedExec lim P (d+1) rowBody
        ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17,a.loc 18,a.loc 1,
          a.loc 4,a.loc 19,a.loc 20],decoded.mem⟩ state cost live final ∧
        oracleLightDenseSpan final (a.loc 20) 5) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) 5 ∧
        oracleLightDenseSpan final (a.loc 13) (a.loc 0) := by
  unfold selectorHighZetaRankedLinksBody at h ⊢
  cases h with | seq hLocateCall hTail =>
  cases hLocateCall with | call hs hCode hDepth hRun =>
  rw [hLocate,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨r₁,hLocateTrack,hSlot⟩ := oracleLightHighZetaBlockLocate_initialized hLookup hStep hRun
    (by simpa [frame,Expr.val,Op.eval] using hOffset)
    (by simpa [frame,Expr.val] using hSearchPowers)
    (by simpa [frame,Expr.val] using hPowerValues)
    (by simpa [frame,Expr.val,Op.eval,Nat.add_assoc] using hCut)
  cases hTail with | seq hDecodeCall hLinkCall =>
  cases hDecodeCall with | call hs' he' hDepth' hRun' =>
  rw [hDecodeKey,Option.some.injEq] at he'
  cases he'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 5) (a.loc 10) :=
    fun i hi hj => hLocateTrack.keeps (hPowers i hi hj)
  have hPlaces2' : oracleLightDenseSpan r₁ (a.loc 7) (a.loc 0) :=
    fun i hi hj => hLocateTrack.keeps (hPlaces2 i hi hj)
  have hPlaces4' : oracleLightDenseSpan r₁ (a.loc 8) (a.loc 0) :=
    fun i hi hj => hLocateTrack.keeps (hPlaces4 i hi hj)
  obtain ⟨r₂,hDecodeTrack,hRaw⟩ := oracleLightHighZetaDecodeKey_initialized hDecode hDigit hDiv hm hq hMerge hRun'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPowers')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces2')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hPlaces4')
  cases hLinkCall with | call hSafe hEntry hFinalDepth hRunFinal =>
  rw [hLinks,Option.some.injEq] at hEntry
  cases hEntry
  have hOffsets' : oracleLightDenseSpan r₂ (a.loc 4) (a.loc 3) :=
    fun i hi hj => hDecodeTrack.keeps (hLocateTrack.keeps (hOffset i hi (by omega)))
  obtain ⟨final,hLinksTrack,hSpan⟩ := hRow _ _ (by simpa [Expr.val] using hRun) _ _
    (by simpa [Expr.val,Function.update_of_ne] using hRun')
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRaw) hOffsets'
    (by simpa [frame,Expr.val,Function.update_of_ne] using hRunFinal)
  have hLinksFinal := hLinksTrack
  refine ⟨final,.seq (.call hs (by simp [OracleNativeExpressionReads]) hLocate hDepth hLocateTrack)
    (.seq (.call hs' ?_ hDecodeKey hDepth' hDecodeTrack)
      (.call hSafe (by simp [OracleNativeExpressionReads]) hLinks hFinalDepth
        (by simpa [Expr.val,Function.update_of_ne] using hLinksTrack))),hSpan,?_⟩
  · have hReady : a.loc 6 ∈ r₁ := by simpa [frame,Expr.val] using hSlot
    simp [OracleNativeExpressionReads,Expr.val,Function.update_of_ne,hReady]
  · intro i hi hI
    apply hLinksFinal.keeps
    exact (show oracleLightDenseSpan r₂ (a.loc 13) (a.loc 0) by
      simpa [frame,Expr.val,Function.update_of_ne] using hRaw) i hi hI

/-- Actual dense rank decode followed by native link generation.
The two numeric premises are exactly the semantic range properties
of the offset search and the four child codes. -/
theorem oracleLightHighZetaRankedLinks_initialized {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecodeKey pDecode pDigit pDiv pMod pQuot pMerge pLinks
      pChildren pChild pCompactKey pCompact pPair pPack pWrite pRank : ℕ}
    {a b : State} {ready : Set ℤ}
    (hLocate : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hStep : P[pStep]? = some selectorMaskLookupStepBody)
    (hDecodeKey : P[pDecodeKey]? = some (selectorHighZetaDecodeKeyBody pDecode pMerge))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksFromDigitsBody pChildren pWrite))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pCompactKey))
    (hc : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hKey : P[pCompactKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hp : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hWrite : P[pWrite]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (h : Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks) a b t)
    (hOffset : oracleLightDenseSpan ready (a.loc 4) (a.loc 3+1))
    (hSearchPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 2))
    (hPowerValues : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → 0 < a.mem (a.loc 5+i).toNat)
    (hPowers : oracleLightDenseSpan ready (a.loc 5) (a.loc 10))
    (hPlaces2 : oracleLightDenseSpan ready (a.loc 7) (a.loc 0))
    (hPlaces4 : oracleLightDenseSpan ready (a.loc 8) (a.loc 0))
    (hCoord : 0 ≤ a.loc 17 ∧ a.loc 17 < a.loc 0)
    (hApart : ∀ i j : ℤ, 0 ≤ i → i < 4 → 0 ≤ j → j < 5 →
      (a.loc 16+2*i).toNat ≠ (a.loc 20+j).toNat)
    (hCut : ∀ state cost, Exec lim P (d+2) (selectorMaskLookupBody pStep)
      ⟨frame [a.loc 2,a.loc 3+1,a.loc 4,a.loc 1+1,a.loc 5],a.mem⟩ state cost →
        1 ≤ state.loc 0 ∧ state.loc 0 ≤ a.loc 3+1)
    (hChildCodes : ∀ located locateTime,
      Exec lim P (d+1) (selectorHighZetaBlockLocateBody pLookup)
        ⟨frame [a.loc 1,a.loc 2,a.loc 3,a.loc 4,a.loc 5,a.loc 6],a.mem⟩ located locateTime →
      ∀ decoded decodeTime, Exec lim P (d+1) (selectorHighZetaDecodeKeyBody pDecode pMerge)
        ⟨frame [a.loc 0,located.mem (a.loc 6).toNat,located.loc 0,a.loc 7,a.loc 8,a.loc 9,
          a.loc 5,a.loc 10,a.loc 11,a.loc 12,a.loc 13],located.mem⟩ decoded decodeTime →
      ∀ state cost, Exec lim P (d+2) (selectorHighZetaChildKeysBody pChild)
        ⟨frame [a.loc 0,a.loc 13,a.loc 14,a.loc 15,a.loc 16,a.loc 17],decoded.mem⟩ state cost →
      ∀ i : ℤ, 0 ≤ i → i < 4 →
        0 ≤ state.mem (a.loc 16+2*i).toNat ∧ state.mem (a.loc 16+2*i).toNat < a.loc 3) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecodeKey pLinks)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) 5 := by
  obtain ⟨final,hTrack,hSpan,_⟩ := oracleLightHighRankedRow_initialized hLocate hLookup hStep
    hDecodeKey hDecode hDigit hDiv hm hq hMerge hLinks h hOffset hSearchPowers hPowerValues
    hPowers hPlaces2 hPlaces4 hCut (by
      intro located locateTime hLocated decoded decodeTime hDecoded state work live hRaw hOffsets hRun
      have hCodes := hChildCodes _ _ hLocated _ _ hDecoded
      exact oracleLightHighZetaLinksFromDigits_initialized
        hChildren hChild hc hPair hKey hp hWrite hRank hRun
        (by simpa [frame] using hRaw) (by simpa [frame] using hCoord)
        (by simpa [frame] using hOffsets) (by simpa [frame] using hApart)
        (by simpa [frame,Nat.add_assoc] using hCodes))
  exact ⟨final,hTrack,hSpan⟩

theorem oracleLightHighZetaCut_of_meets {lim : Limits} {P : Program}
    {d t entry pStep fuel : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {b : State}
    {cut blocks : ℤ}
    (he : P[entry]? = some (selectorMaskLookupBody pStep))
    (hBound : 1 ≤ cut ∧ cut ≤ blocks+1)
    (hSpec : Meets lim P entry d args μ fuel (fun result _ => result = cut))
    (h : Exec lim P d (selectorMaskLookupBody pStep) ⟨frame args,μ⟩ b t) :
    1 ≤ b.loc 0 ∧ b.loc 0 ≤ blocks+1 := by
  obtain ⟨code,hCode,reference,spent,hRef,hTime,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  simpa only [hPost] using hBound

/-- Transfer canonical child-code bounds to the keys actually written
by the native child-key calls. -/
theorem oracleLightHighZetaChildCodes_of_meets {lim : Limits} {P : Program}
    {d t entry pChild fuel keys blocks : ℕ} {args : List ℤ} {μ : ℕ → ℤ} {b : State}
    (code : Fin 4 → Fin blocks)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hSpec : Meets lim P entry d args μ fuel
      (fun _ mem => ∀ i : Fin 4, mem (keys+2*i.val) = ((code i).val : ℤ)))
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild) ⟨frame args,μ⟩ b t) :
    ∀ i : ℤ, 0 ≤ i → i < 4 → 0 ≤ b.mem ((keys : ℤ)+2*i).toNat ∧
      b.mem ((keys : ℤ)+2*i).toNat < blocks := by
  obtain ⟨body,hCode,reference,spent,hRef,hTime,hPost⟩ := hSpec
  rw [he,Option.some.injEq] at hCode
  subst body
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hRef h
  intro i hi hEnd
  let j : Fin 4 := ⟨i.toNat,by omega⟩
  have hAddr : ((keys : ℤ)+2*i).toNat = keys+2*j.val := by dsimp [j]; omega
  rw [hAddr,hPost]
  exact ⟨Int.natCast_nonneg _,by exact_mod_cast (code j).isLt⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

def oracleLightDenseCountedLoop (idx limit : ℕ) (work : Stmt) : Stmt :=
  .while (v idx <' v limit) (work ;; .set idx (v idx +' k 1))

theorem oracleLightDenseCountedLoop_initialized {lim : Limits} {P : Program}
    {d t idx limit : ℕ} {work s : Stmt} {a b : State} {known ready : Set ℤ} {base width count : ℤ}
    (inv : State → Prop)
    (h : Exec lim P d s a b t) (hCode : s = oracleLightDenseCountedLoop idx limit work)
    (hWidth : 0 ≤ width) (hInv : inv a) (hSubset : known ⊆ ready)
    (hIdx : 0 ≤ a.loc idx) (hLimit : a.loc limit = count)
    (hPrefix : oracleLightDenseSpan ready base (width*a.loc idx))
    (hJob : ∀ {a b t ready}, inv a → known ⊆ ready → 0 ≤ a.loc idx → a.loc idx < count → a.loc limit = count →
      oracleLightDenseSpan ready base (width*a.loc idx) → Exec lim P d work a b t →
      ∃ final, OracleNativeInitializedExec lim P d work a b t ready final ∧
        oracleLightDenseSpan final (base+width*a.loc idx) width ∧
        b.loc idx = a.loc idx ∧ (Function.update b.loc idx (a.loc idx+1)) limit = count ∧
        inv {b with loc := Function.update b.loc idx (a.loc idx+1)}) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      oracleLightDenseSpan final base (width*count) ∧ inv b := by
  unfold oracleLightDenseCountedLoop at hCode
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    refine ⟨ready,.whileFalse hs hf (by trivial),?_,hInv⟩
    intro i hi hEnd
    have hStop : count ≤ before.loc idx := by
      simpa [Cond.Holds,Expr.val,hLimit] using hf
    exact hPrefix i hi (hEnd.trans_le (mul_le_mul_of_nonneg_left hStop hWidth))
  | @whileTrue dep before mid after c body t₁ t₂ hs hc hRound _ _ ih =>
    cases hCode
    cases hRound with | @seq _ _ next _ _ _ _ _ hRun hInc =>
    have hBound : before.loc idx < count := by simpa [Cond.Holds,Expr.val,hLimit] using hc
    obtain ⟨live,hTrack,hSpan,hSame,hLimit',hInv'⟩ := hJob hInv hSubset hIdx hBound hLimit hPrefix hRun
    cases hInc with | set hIncSafe =>
    have hAfterIdx : (v idx +' k 1).val next = before.loc idx+1 := by
      simp [Expr.val,Op.eval,hSame]
    obtain ⟨final,hTail,hAll,hEnd⟩ := ih rfl (by simpa only [hAfterIdx] using hInv')
      (hSubset.trans hTrack.keeps) (by simp only [Function.update_self,hAfterIdx]; omega)
      (by simpa only [hAfterIdx] using hLimit') (by
        intro i hi hend
        simp only [Function.update_self,hAfterIdx,mul_add,mul_one] at hend
        by_cases hPast : i < width*before.loc idx
        · exact hTrack.keeps (hPrefix i hi hPast)
        · convert hSpan (i-width*before.loc idx) (by omega) (by omega) using 1
          ring) hJob
    exact ⟨final,.whileTrue hs hc (by trivial) (.seq hTrack (.set hIncSafe (by trivial))) hTail,
      hAll,hEnd⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private def highZetaRankedSweepCall (pRow : ℕ) : Stmt :=
  .call pRow [v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 17,v 18,v 19,v 20 +' k 5 *' v 21] 22

/-- Lift a structurally initialized row worker to the contiguous whole
coordinate. The invariant can carry the semantic input tables. -/
theorem oracleLightHighZetaRankedSweep_initialized {lim : Limits} {P : Program}
    {d t pRow : ℕ} {rowBody : Stmt} {a b : State} {ready : Set ℤ}
    (inv : (ℕ → ℤ) → Prop)
    (he : P[pRow]? = some rowBody)
    (h : Exec lim P d (selectorHighZetaRankedSweepBody pRow) a b t)
    (hInv : inv a.mem)
    (hRow : ∀ {before after t live}, inv before.mem → ready ⊆ live →
      0 ≤ before.loc 21 → before.loc 21 < a.loc 1 →
      (∀ i ≠ 21, i ≠ 22 → before.loc i = a.loc i) →
      Exec lim P (d+1) rowBody
        ⟨frame ([v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
          v 17,v 18,v 19,v 20 +' k 5 *' v 21].map (·.val before)),before.mem⟩ after t →
      ∃ final, OracleNativeInitializedExec lim P (d+1) rowBody
        ⟨frame ([v 0,v 21,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
          v 17,v 18,v 19,v 20 +' k 5 *' v 21].map (·.val before)),before.mem⟩ after t live final ∧
        oracleLightDenseSpan final (a.loc 20+5*before.loc 21) 5 ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedSweepBody pRow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 20) (5*a.loc 1) ∧ inv b.mem := by
  unfold selectorHighZetaRankedSweepBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let stable (s : State) := inv s.mem ∧
    ∀ i ≠ 21, i ≠ 22 → s.loc i = a.loc i
  -- Keep the set supplied to every call as part of the loop contract.
  have hWorker : ∀ {u v fuel live}, stable u → ready ⊆ live → 0 ≤ u.loc 21 → u.loc 21 < a.loc 1 →
      u.loc 1 = a.loc 1 → Exec lim P d (highZetaRankedSweepCall pRow) u v fuel →
      ∃ final, OracleNativeInitializedExec lim P d (highZetaRankedSweepCall pRow) u v fuel live final ∧
        oracleLightDenseSpan final (a.loc 20+5*u.loc 21) 5 ∧
        v.loc 21 = u.loc 21 ∧ (Function.update v.loc 21 (u.loc 21+1)) 1 = a.loc 1 ∧
        stable {v with loc := Function.update v.loc 21 (u.loc 21+1)} := by
    intro u v fuel live hU hIncl hLo hHi hLim hJob
    unfold highZetaRankedSweepCall at hJob ⊢
    cases hJob with | call hs hCode hDepth hRun =>
    rw [he,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack,hSpan,hInv'⟩ := hRow hU.1 hIncl hLo hHi hU.2 hRun
    refine ⟨final,.call hs (by simp [OracleNativeExpressionReads]) he hDepth hTrack,hSpan,?_,?_,?_⟩
    · simp
    · simpa using hLim
    · refine ⟨hInv',?_⟩
      intro i h21 h22
      simp only [Function.update_of_ne h21,Function.update_of_ne h22,hU.2 i h21 h22]
  obtain ⟨final,hLoopTrack,hSpan,hAfter⟩ := oracleLightDenseCountedLoop_initialized
    stable hLoop rfl (base := a.loc 20) (width := 5) (count := a.loc 1)
    (by decide) ⟨hInv,fun i h21 _ => by simp only [Function.update_of_ne h21]⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (fun hs hr hi hl hlim _ hrun => hWorker hs hr hi hl hlim hrun)
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan,hAfter.1⟩

private def highZetaLinkScheduleCall (pSweep : ℕ) : Stmt :=
  .call pSweep [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)] 21

/-- Lift a structurally initialized coordinate worker to the entire
contiguous link region. The invariant can carry the semantic input tables. -/
theorem oracleLightHighZetaLinkSchedule_initialized {lim : Limits} {P : Program}
    {d t pSweep : ℕ} {sweepBody : Stmt} {a b : State} {ready : Set ℤ}
    (inv : (ℕ → ℤ) → Prop)
    (he : P[pSweep]? = some sweepBody)
    (h : Exec lim P d (selectorHighZetaLinkScheduleBody pSweep) a b t)
    (hInv : inv a.mem) (hRows : 0 ≤ a.loc 1)
    (hSweep : ∀ {before after t live}, inv before.mem → ready ⊆ live →
      0 ≤ before.loc 20 → before.loc 20 < a.loc 0 →
      (∀ i ≠ 20, i ≠ 21 → before.loc i = a.loc i) →
      Exec lim P (d+1) sweepBody
        ⟨frame ([v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)].map (·.val before)),before.mem⟩ after t →
      ∃ final, OracleNativeInitializedExec lim P (d+1) sweepBody
        ⟨frame ([v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 0 -' k 1 -' v 20,v 17 +' v 1 *' v 20,v 18,v 19 +' (k 5 *' v 1 *' v 20)].map (·.val before)),before.mem⟩ after t live final ∧
        oracleLightDenseSpan final (a.loc 19+(5*a.loc 1)*before.loc 20) (5*a.loc 1) ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 19) ((5*a.loc 1)*a.loc 0) ∧ inv b.mem := by
  unfold selectorHighZetaLinkScheduleBody at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  let stable (s : State) := inv s.mem ∧
    ∀ i ≠ 20, i ≠ 21 → s.loc i = a.loc i
  -- Keep the set supplied to every call as part of the loop contract.
  have hWorker : ∀ {u v fuel live}, stable u → ready ⊆ live → 0 ≤ u.loc 20 → u.loc 20 < a.loc 0 →
      u.loc 0 = a.loc 0 → Exec lim P d (highZetaLinkScheduleCall pSweep) u v fuel →
      ∃ final, OracleNativeInitializedExec lim P d (highZetaLinkScheduleCall pSweep) u v fuel live final ∧
        oracleLightDenseSpan final (a.loc 19+(5*a.loc 1)*u.loc 20) (5*a.loc 1) ∧
        v.loc 20 = u.loc 20 ∧ (Function.update v.loc 20 (u.loc 20+1)) 0 = a.loc 0 ∧
        stable {v with loc := Function.update v.loc 20 (u.loc 20+1)} := by
    intro u v fuel live hU hIncl hLo hHi hLim hJob
    unfold highZetaLinkScheduleCall at hJob ⊢
    cases hJob with | call hs hCode hDepth hRun =>
    rw [he,Option.some.injEq] at hCode
    cases hCode
    obtain ⟨final,hTrack,hSpan,hInv'⟩ := hSweep hU.1 hIncl hLo hHi hU.2 hRun
    refine ⟨final,.call hs (by simp [OracleNativeExpressionReads]) he hDepth hTrack,hSpan,?_,?_,?_⟩
    · simp
    · simpa using hLim
    · refine ⟨hInv',?_⟩
      intro i h20 h21
      simp only [Function.update_of_ne h20,Function.update_of_ne h21,hU.2 i h20 h21]
  obtain ⟨final,hLoopTrack,hSpan,hAfter⟩ := oracleLightDenseCountedLoop_initialized
    stable hLoop rfl (base := a.loc 19) (width := 5*a.loc 1) (count := a.loc 0)
    (by omega) ⟨hInv,fun i h20 _ => by simp only [Function.update_of_ne h20]⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Expr.val])
    (by intro i hi hEnd; simp [Expr.val] at hEnd; omega)
    (fun hs hr hi hl hlim _ hrun => hWorker hs hr hi hl hlim hrun)
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hLoopTrack) (.set hRet (by trivial)),hSpan,hAfter.1⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Filter APSP.PriceCertificate



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Relative machine resources for the full initialized packed setup.
The word bound covers both dense arithmetic and signed input reduction. -/
def oracleLightPackedDenseRequestNeed (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let p := pars[3]?.getD 0
  ⟨n^28+4*U+4*p+16,
    4*(n*n)+n^13+walshDenseUnitDivBits n+(Nat.log 2 (max U p+1)+2),15⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- Supply the linked setup with its canonical request offset, side and
bit limit. Only the compact catalog cardinality is an extra input. -/
def oracleLightPackedDenseRequestNativeEntryBody : Stmt :=
  .call 0 [v 6,k 4,k 2,v 7] 9 ;;
  .call 39 [v 0] 10 ;;
  .call 38 [v 0,k 13] 11 ;;
  .call 46 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    (v 7 +' k 2 *' (v 0 *' v 0)) +' v 11,v 9,v 10] 0

def oracleLightPackedDenseRequestNativeEntryProcedures : Program :=
  oracleLightPackedDenseRequestSetupProcedures ++ [oracleLightPackedDenseRequestNativeEntryBody]

def oracleLightPackedDenseRequestNativeEntryTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  walshPackingLogTime (Nat.clog 4 x.p)+blockBitsTime x.n+(20*13+15)+
    oracleLightPackedDenseRequestSetupTime x hp good (walshDenseUnitDivBits x.n)+35





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- Native packed entry, followed by the LCM normalizer and its helpers. -/
def oracleLightLCMNormalizeProcedures : Program :=
  oracleLightPackedDenseRequestNativeEntryProcedures ++
    [walshGcdBody 4,walshLCMBody 48 32,walshScaleLowBody,walshNormalizeLCMBody 49 50 34]





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- The weight tables and normalization share the binary powers. The
extra two entries cover the largest possible weight-table width. -/
def oracleLightLCMPowerCount (n : ℕ) : ℕ := 60*Nat.size n+3

def oracleLightLCMPowerSetupBody : Stmt :=
  .call 30 [v 0] 2 ;;
  .set 2 (k 60 *' v 2 +' k 3) ;;
  .call 31 [v 1,v 2,k 2] 3 ;;
  .set 0 (v 2)

def oracleLightLCMPowerSetupProcedures : Program :=
  oracleLightLCMNormalizeProcedures ++ [oracleLightLCMPowerSetupBody]

theorem oracleLightLCMPowerCount_eq {n : ℕ} (hn : 0 < n) :
    oracleLightLCMPowerCount n = 60*(Nat.log 2 n+1)+3 := by
  have hsize : Nat.size n = Nat.log 2 n+1 := by
    apply Nat.le_antisymm
    · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    · by_contra h
      have he : Nat.size n ≤ Nat.log 2 n := by omega
      have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) he
      exact (not_lt_of_ge (hPow.trans (Nat.pow_log_le_self 2 (by omega)))) (Nat.lt_size_self n)
  simp only [oracleLightLCMPowerCount,hsize]

theorem oracleLightLCMPowerCount_word {n : ℕ} (hn : 0 < n) :
    (2 : ℤ)^oracleLightLCMPowerCount n ≤ (2*n : ℤ)^132 := by
  rw [oracleLightLCMPowerCount_eq hn]
  let L := Nat.log 2 n+1
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hBase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have h : 2^(60*L+3) ≤ (2*n)^132 := calc
    _ ≤ 2^(L*132) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^L)^132 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  exact_mod_cast h

def oracleLightLCMPowerSetupTime (n : ℕ) : ℕ :=
  blockBitsTime n+powTableTime (oracleLightLCMPowerCount n)+55




/-- All legal weight-table queries and the normalizer use prefixes of
the same initialized table. -/
theorem oracleLightLCMPowers_restrict {n H dst : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (hn : 0 < n) (hH : H ≤ 6*(Nat.log 2 n+1))
    (hSeg : Seg μ dst (powList 2 (oracleLightLCMPowerCount n)))
    (hLive : oracleLightDenseSpan ready dst (oracleLightLCMPowerCount n)) :
    let bits := 60*(Nat.log 2 n+1)+1
    Seg μ dst (powList 2 bits) ∧ oracleLightDenseSpan ready dst bits ∧
    Seg μ dst (powList 2 (walshRedistributionWeightBits H)) ∧
    oracleLightDenseSpan ready dst (walshRedistributionWeightBits H) := by
  intro bits
  have hPrefix (k : ℕ) (hk : k ≤ oracleLightLCMPowerCount n) :
      Seg μ dst (powList 2 k) ∧ oracleLightDenseSpan ready dst k := by
    constructor
    · intro i hi
      have hi' : i < (powList 2 (oracleLightLCMPowerCount n)).length := by
        rw [length_powList] at hi ⊢
        exact hi.trans_le hk
      simpa [powList] using hSeg.get hi'
    · intro i hi hEnd
      exact hLive i hi (hEnd.trans_le (by exact_mod_cast hk))
  have hA : bits ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    dsimp [bits]
    omega
  have hB : walshRedistributionWeightBits H ≤ oracleLightLCMPowerCount n := by
    rw [oracleLightLCMPowerCount_eq hn]
    unfold walshRedistributionWeightBits
    omega
  exact ⟨(hPrefix _ hA).1,(hPrefix _ hA).2,(hPrefix _ hB).1,(hPrefix _ hB).2⟩

theorem oracleLightLCMPowerSetupTime_eq {n : ℕ} (hn : 0 < n) :
    oracleLightLCMPowerSetupTime n = 1040*(Nat.log 2 n+1)+128 := by
  have hsize : Nat.size n = Nat.log 2 n+1 := by
    have h := oracleLightLCMPowerCount_eq hn
    unfold oracleLightLCMPowerCount at h
    omega
  unfold oracleLightLCMPowerSetupTime blockBitsTime powTableTime
  rw [oracleLightLCMPowerCount_eq hn,hsize]
  omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- A native entry for creating one weight table and retaining the
shared powers for later weight tables and exact normalization. -/
def oracleLightLCMWeightEntryBody : Stmt :=
  .call 52 [v 0,v 1] 6 ;;
  .call 54 [v 2,v 3,v 4,v 1,k 10 *' v 3 +' k 3,v 5] 0

def oracleLightLCMWeightEntryProcedures : Program :=
  oracleLightLCMPowerSetupProcedures ++
    [walshRedistributionWeightsBody 32,walshRedistributionWeightSetupBody 49 53,
      oracleLightLCMWeightEntryBody]

def oracleLightLCMWeightEntryTime (n a H : ℕ) : ℕ :=
  oracleLightLCMPowerSetupTime n+
    walshRedistributionWeightSetupTime a H (2^(10*H)) (walshRedistributionWeightBits H)+40




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

/-- Interpret the raw heap only on addresses that the Light compiler
relates. Clear the abstract, unreachable tail to satisfy boundedness. -/
def selectorLowReentryHeap {w : ℕ} (space : ℕ) (raw : ℤ → BitVec w) (i : ℕ) : ℤ :=
  if i < space then (raw (i : ℤ)).toInt else 0



end APSPResearch

end
