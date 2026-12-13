/- Modified from Joseph Bebel's Big O Speedrun APSP submission #339.
   The finite phase reserve pays for the host and final reduction. -/
import Submission.M31
import Submission.M32
import Submission.M35
import Submission.M36
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M48
import Submission.M54

set_option autoImplicit true
set_option maxHeartbeats 800000

/-
The statement simulation follows Submission.ThreeSumApsp.Lang.Compiler.Simulation
(Copyright (c) 2026 Anthropic, PBC, Apache-2.0). The additional invariant
tracks initialized raw addresses and connects them to native heap reads.
-/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter ThreeSumApsp Light

/-- Exact endpoint after absorbing the uniform positive phase reserve. -/
def fullFoldAPSPExponent : ℚ := 2991351881891369 / 1000000000000000

/-- Lift the new all-edges solver through the pinned APSP reduction. The
quadratic padding supplies the reduction's lower bound on its time function. -/
theorem fullFoldAPSP_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ}
    (ha : 2 ≤ a) (ha' : a < (fullFoldAPSPExponent : ℝ))
    (hT : SolvedIn Light.Sec3.aeTask T)
    (hcost : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, T n (c * (n : ℝ) ^ (κ + 1)) ≤ C * (n : ℝ) ^ a) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  let padded (n : ℕ) (u : ℝ) := max ((n : ℝ) ^ 2) (T n u)
  have hPadded : SolvedIn Light.Sec3.aeTask padded := hT.mono fun n u _ _ => le_max_right _ _
  have hGrowth (c κ : ℝ) (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
      IsPowPolylog (fun n : ℕ => padded n (c * (n : ℝ) ^ (κ + 1))) a := by
    obtain ⟨C, hC⟩ := hcost c κ hc hκ
    apply Light.Filter2.isPowPolylog_of_eventually_le (C := max 1 C)
    filter_upwards [hC, eventually_ge_atTop 1] with n hn hOne
    have hBase : (1 : ℝ) ≤ n := by exact_mod_cast hOne
    have hSq : (n : ℝ)^2 ≤ (n : ℝ)^a := by
      have h := Real.rpow_le_rpow_of_exponent_le hBase ha
      simpa only [Real.rpow_two] using h
    refine ⟨(sq_nonneg _).trans (le_max_left _ _), max_le ?_ ?_⟩
    · calc
        (n : ℝ)^2 ≤ (n : ℝ)^a := hSq
        _ ≤ max 1 C * (n : ℝ)^a := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
    · exact hn.trans <|
        mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) C) (Real.rpow_nonneg (by positivity) _)
  have hAPSP := Light.Filter2.apsp_of_ae ha hPadded (fun _ _ _ => le_max_left _ _) hGrowth
  exact (hAPSP.solvedInTime ha').endStatement rfl (by norm_num [fullFoldAPSPExponent])


/-- The executable solver can use a natural-valued fuel function. It
suffices to bound it uniformly for positive input magnitudes along the
polynomial windows required by the upstream reduction. -/
theorem fullFoldAPSP_of_nativeAE {P : Program} {entry : ℕ}
    {fuel : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need} {a : ℝ}
    (ha : 2 ≤ a) (ha' : a < (fullFoldAPSPExponent : ℝ))
    (hSolve : Solves Light.Sec3.aeTask P entry fuel need) (hNeed : PolyNeed need)
    (hFuel : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ → ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, 1 ≤ U → (U : ℝ) ≤ c * (n : ℝ) ^ (κ + 1) →
        (fuel n U : ℝ) ≤ C * (n : ℝ) ^ a) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  let positiveFuel (n U : ℕ) := if U = 0 then 0 else fuel n U
  have hSolve' : SolvedIn Light.Sec3.aeTask (timeUpTo positiveFuel) := by
    refine ⟨P, entry, fuel, need, hNeed, hSolve, ?_⟩
    intro n U u _ hU hu
    simpa only [positiveFuel, if_neg (by omega : U ≠ 0)] using le_timeUpTo positiveFuel n hu
  apply fullFoldAPSP_of_ae ha ha' hSolve'
  intro c κ hc hκ
  obtain ⟨C, hC⟩ := hFuel c κ hc hκ
  refine ⟨max 0 C, ?_⟩
  filter_upwards [hC] with n hn
  have hPow : 0 ≤ (n : ℝ)^a := Real.rpow_nonneg (by positivity) _
  have hMag : 0 ≤ c * (n : ℝ) ^ (κ + 1) :=
    mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _)
  apply timeUpTo_le
  intro U hu
  rw [max_eq_left hMag] at hu
  by_cases hU : U = 0
  · simp only [positiveFuel, if_pos hU, Nat.cast_zero]
    exact mul_nonneg (le_max_left _ _) hPow
  · simp only [positiveFuel, if_neg hU]
    exact (hn U (by omega) hu).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hPow)

/-- Natural polynomial windows are sufficient for the pinned reduction.
The remaining exponent reserve absorbs the reduction's polylogarithms. -/
theorem fullFoldAPSP_of_certifiedAE {P : Program} {entry : ℕ}
    (δ : ℝ) (hδ : 0 < δ) (hcap : δ ≤ 1/1000)
    {fuel : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hSolve : Solves Light.Sec3.aeTask P entry fuel need) (hNeed : PolyNeed need)
    (hFuel : ∀ degree : ℕ, ∃ C : ℝ,
      ∀ᶠ n : ℕ in atTop, ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        (fuel n U : ℝ) ≤ C*(n : ℝ)^(2991351881891369/10^15-δ : ℝ)) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  refine fullFoldAPSP_of_nativeAE (a := 2991351881891369/10^15-δ)
    (by linarith only [hcap])
    (by norm_num [fullFoldAPSPExponent]; linarith only [hδ])
    hSolve hNeed ?_
  intro c κ hc hκ
  obtain ⟨degree,hDegree⟩ := exists_nat_ge (κ+1)
  obtain ⟨C,hC⟩ := hFuel (degree+1)
  have hLarge := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (3*c))
  refine ⟨C,?_⟩
  filter_upwards [hC,hLarge,eventually_ge_atTop (1 : ℕ)] with n hn hlarge hn1
  intro U hU hu
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hPow := Real.rpow_le_rpow_of_exponent_le hnR hDegree
  rw [Real.rpow_natCast] at hPow
  have hBound : 3*(U : ℝ) ≤ (n : ℝ)^(degree+1) := by
    calc
      _ ≤ (3*c)*(n : ℝ)^(κ+1) := by linarith only [hu]
      _ ≤ (n : ℝ)*(n : ℝ)^degree :=
        mul_le_mul hlarge hPow (Real.rpow_nonneg (by positivity) _) (by positivity)
      _ = _ := by rw [pow_succ']
  exact hn U hU (by exact_mod_cast hBound)

/-- A modular-count oracle with the certified phase costs suffices for
the leaderboard APSP statement, using the fixed native host and the
previously verified all-edges reduction. -/
theorem fullFoldAPSP_of_scheduledOracle {P : Program} {pOracle : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need}
    (hSolve : SolvesN Light.Filter2.oracleTask P pOracle To need) (hNeed : PolyNeedN need)
    (hFuel : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
          let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
          let phase := η*(factors.length : ℝ)
          (To [n,U,s,factors.prod] : ℝ) ≤
            ∑ term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length,
              C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get term-
                η+1/(2*10^12))) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  obtain ⟨threshold,inflation,hT,hI,strength,power,hHost⟩ := fullFoldHost_solves hSolve hNeed
  -- Choose the reserve before the input degree, magnitude and factor list.
  obtain ⟨δ,hδ,hcap,hmargin⟩ := fullFoldPhaseReserve
  refine fullFoldAPSP_of_certifiedAE δ hδ hcap hHost (fullFoldHostNeed_poly threshold inflation strength power) ?_
  intro degree
  obtain ⟨C,hC,hOracle⟩ := hFuel threshold inflation degree hT hI
  obtain ⟨K,_,hHostTime⟩ :=
    fullFoldNativeCharge_certified_le threshold inflation degree hT δ hδ hcap (11*C) (by positivity)
  refine ⟨K,?_⟩
  filter_upwards [hOracle,hHostTime,eventually_ge_atTop (1 : ℕ)] with n horacle hhost hn
  intro U hu hU
  let s := fullFoldWitnessBlock n
  let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
  let floor : ℕ := 2^Nat.clog 2 guard
  let Q := (foldedPrimePoolList floor).length
  have hp : 0 < floor := by dsimp only [floor]; positivity
  have hQ : Q ≤ floor := foldedPrimePoolList_length_le hp
  let E : ℝ := 2991351881891869/10^15-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds-1/(2*10^12)-3*δ
  have hTime : (fullFoldHostOracleTime To n U s floor : ℝ) ≤ (11*C)*(n : ℝ)^E := by
    apply fullFoldHostOracleTime_upper To (by positivity)
    intro m hm
    have hR : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
    rw [← hR] at hm
    exact fullFoldScheduledOracleTime_le δ hmargin hn hC (fun m => To [n,U,s,m])
      (horacle U hu hU) m hm
  exact hhost (3*U) hU (Nat.clog 2 guard) Q hQ _ hTime

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter
open scoped Topology BigOperators


/-- The copied payload and count of block divisions fit the
initialization term of the saved certificate. -/
theorem oracleLightBlockPayload_le {n : ℕ} (hn : 1 ≤ n) :
    let s := fullFoldWitnessBlock n
    let blocks := (n+s-1)/s
    (blocks : ℝ)*(n : ℝ)^2 ≤
      2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  intro s blocks
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hLower,_,hPos,hUpper⟩ := fullFoldWitnessBlock_bounds hn
  change 1 ≤ s at hPos
  change s ≤ n at hUpper
  have hlo : (n : ℝ)^fullFoldWitnessBlockExponent ≤ s := hLower
  have hMul : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
  have hMulR : (blocks : ℝ)*(s : ℝ) ≤ 2*n := by
    exact_mod_cast hMul.trans (by omega : n+s-1 ≤ 2*n)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n : ℝ)^fullFoldWitnessBlockExponent)
  calc
    (blocks : ℝ)*(n : ℝ)^2*(n : ℝ)^fullFoldWitnessBlockExponent ≤
        ((blocks : ℝ)*(s : ℝ))*(n : ℝ)^2 := by
      rw [mul_right_comm]
      gcongr
    _ ≤ 2*n*(n : ℝ)^2 := by gcongr
    _ = _ := by
      rw [mul_assoc 2, mul_assoc 2, ← Real.rpow_add (by positivity), sub_add_cancel]
      simp only [Real.rpow_ofNat]
      ring


noncomputable def oraclePhaseRate (phase : ℝ)
    (i : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length) : ℝ :=
  3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get i -
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)


/-- The per-phase charge expected by the native prime schedule,
with `δ` power reserved for the implementation overhead. -/
def OracleLightScheduledCharge (time : List ℕ → ℕ) (δ : ℝ) : Prop :=
  ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (time [n,U,s,factors.prod] : ℝ) ≤
          ∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-δ)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

private def oracleKernelWordProcedures : OracleWordProcedures where
  one := 0
  arithmetic
    | .add => 1
    | .sub => 2
    | .mul => 3
  load := 4
  store := 5
  branch := 6
  wrap := 7
  mod := 8
  zero := 19

/-- Link the fixed raw code to the generated dispatcher and the native
heap adapter. The scratch evaluator is procedure sixteen. -/
def oracleLightKernelProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  [oracleLightWordOneBody,
   oracleLightWordArithmeticBody 7 .add,
   oracleLightWordArithmeticBody 7 .sub,
   oracleLightWordArithmeticBody 7 .mul,
   oracleLightWordLoadBody,
   oracleLightWordStoreBody,
   oracleLightWordBranchBody,
   oracleLightWordWrapBody 8,
   emodBody,
   copyBody,
   fullFoldPowerBody,
   dyadicCeilBody,
   divBody,
   oracleLightHeaderBody,
   oracleLightWordDispatchBody oracleKernelWordProcedures raw,
   oracleLightWordUntilBody 14,
   oracleLightOracleEntryBody 10 11 12 13 17 power raw.length,
   oracleLightScratchBridgeBody 18 15 9,
   oracleLightLoadMatricesBody 9,
   oracleLightWordZeroBody]


/-- Fixed code is admissible if every branch stays in the segment and
its literal addresses fit the chosen constant width exponent. -/
structure OracleLightRawCodeFits (raw : List EndStatement.Instr) (power : ℕ) : Prop where
  jump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → target ≤ raw.length
  noAccept : EndStatement.Instr.accept ∉ raw
  literal : ∀ ins ∈ raw, ∀ a ∈ oracleWordLiteralAddresses ins, a.natAbs < 2^power

/-- The minimum width exponent requested by the fixed address list
and the input/output layout. -/
def oracleLightRequiredPower (raw : List EndStatement.Instr) : ℕ :=
  max 4 (Nat.clog 2 (((raw.flatMap oracleWordLiteralAddresses).map Int.natAbs).foldr max 0+1))









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter
open scoped Topology BigOperators

/-- The prime schedule never selects two. Empty products initialize
the oracle at one, while all nonempty products admit Walsh inversion. -/
theorem oracleLightScheduledProduct_odd (cutoff inflation U s rounds : ℕ)
    (hI : 1 ≤ inflation) (hU : 1 ≤ U) (factors : List ℕ)
    (hPool : ∀ p ∈ factors, p ∈ foldedPrimePoolList
      (2^Nat.clog 2 (scheduleCutoffGuard cutoff inflation (3*U) s rounds))) :
    Odd factors.prod := by
  let guard := scheduleCutoffGuard cutoff inflation (3*U) s rounds
  let floor : ℕ := 2^Nat.clog 2 guard
  have hBits : 1 ≤ scheduleGapBits inflation (3*U) :=
    Nat.mul_pos (by omega) (Nat.size_pos.2 (by omega))
  have hg : 8 ≤ guard := by
    unfold guard scheduleCutoffGuard
    exact (by omega : 8 ≤ 8*scheduleGapBits inflation (3*U)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hf : 8 ≤ floor := hg.trans (Nat.le_pow_clog (by decide) _)
  induction factors with
  | nil => simp
  | cons p ps ih =>
    have ⟨hp,hLo,_⟩ := (mem_foldedPrimePoolList (by omega : 0 < floor)).mp (hPool p (by simp))
    have ho := hp.odd_of_ne_two (by omega)
    simpa only [List.prod_cons] using ho.mul (ih fun q hq => hPool q (List.mem_cons_of_mem _ hq))

/-- Reuse the native modulus-one initialization at the host ABI. The
kernel is entered only on calls where the modulus exceeds one. -/
def oracleLightModulusProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  appendFoldedOracle (oracleLightKernelProgram raw power) 16 ++
    [walshRuntimeBlockCountBody,oracleOneFillBody,oracleOneBlockBody 23,
      oracleModulusOneBody 22 24,oracleModulusDispatchBody 25 21]

def oracleLightModulusTime (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  (if pars[3]?.getD 0 = 1 then oracleModulusOneTime (pars[0]?.getD 0) (pars[2]?.getD 0)
    else foldedOracleTime (oracleLightKernelTime rawLength power fuel) pars)+35

def oracleLightModulusNeed (rawLength power : ℕ) (pars : List ℕ) : Need :=
  let r := foldedOracleNeed (oracleLightKernelNeed rawLength power) pars
  { r with depth := r.depth+1 }




/-- At modulus one the raw kernel is skipped entirely. -/
def oracleLightNonunitFuel (fuel : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  if pars[3]?.getD 0 = 1 then 0 else fuel pars

theorem oracleLightModulusOne_charge {n : ℕ} (hn : 1 ≤ n) :
    ((oracleModulusOneTime n (fullFoldWitnessBlock n)+35 : ℕ) : ℝ) ≤
      381*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let s := fullFoldWitnessBlock n
  let b := (n+s-1)/s
  let E := 3-fullFoldWitnessBlockExponent
  have hPayload := oracleLightBlockPayload_le hn
  change (b : ℝ)*(n : ℝ)^2 ≤ 2*(n : ℝ)^E at hPayload
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : (b : ℝ) ≤ (b : ℝ)*(n : ℝ)^2 := by
    simpa using mul_le_mul_of_nonneg_left (one_le_pow₀ hnR) (by positivity : 0 ≤ (b : ℝ))
  have hOne : 1 ≤ (n : ℝ)^E :=
    Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
  change ((13*(b*(n*n))+110*b+100+35 : ℕ) : ℝ) ≤ _
  push_cast
  rw [← pow_two]
  linarith only [hPayload,hb,hOne]



/-- Dispatch unsupported moduli to the exact direct implementation.
The parity check shares the caller's free pointer. -/
def oracleParityDispatchBody (pMod pOdd pEven : ℕ) : Stmt :=
  .ite (v 0 <' v 6)
    (.call pEven [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
    (.call pMod [v 6,k 2,v 8] 9 ;;
      .ite (v 9 =' k 0)
        (.call pEven [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
        (.call pOdd [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0))

def oracleParityDispatchTime (n p oddTime evenTime : ℕ) : ℕ :=
  (if n < p then evenTime else emodTime p 2+(if Even p then evenTime else oddTime))+90

theorem oracleParityDispatch_meets {lim : Limits} {P : Program}
    {d entry pMod pOdd pEven fr oddTime evenTime : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleParityDispatchBody pMod pOdd pEven))
    (hm : P[pMod]? = some emodBody) (hMod : Emod.Pre lim 2 x.p fr)
    (hDepth : d < lim.depth)
    (hArgs : ∀ a ∈ oracleTask.args x ++ [(fr : ℤ)], |a| ≤ lim.word)
    (hOdd : ∀ mem, Kept μ mem fr → x.p ≤ x.n ∧ ¬ Even x.p →
      Meets lim P pOdd (d+1) (oracleTask.args x ++ [(fr : ℤ)]) mem
        oddTime (oracleTask.Post x μ fr))
    (hEven : ∀ mem, Kept μ mem fr → x.n < x.p ∨ Even x.p →
      Meets lim P pEven (d+1) (oracleTask.args x ++ [(fr : ℤ)]) mem
        evenTime (oracleTask.Post x μ fr)) :
    Meets lim P entry d (oracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleParityDispatchTime x.n x.p oddTime evenTime) (oracleTask.Post x μ fr) := by
  have hModWord := hMod.word
  have hr := emod_meets (d := d+1) (μ := μ) (x := (x.p : ℤ)) hm hMod
    (by rw [abs_of_nonneg (by positivity)])
  simp only [Int.natAbs_natCast] at hr
  have hArg (a : ℤ) (ha : a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ)) :=
    abs_le.mp (hArgs a (by simpa [oracleTask] using ha))
  have hN := hArg x.n (by simp)
  have hU := hArg x.U (by simp)
  have hAB := hArg x.ab (by simp)
  have hBC := hArg x.bc (by simp)
  have hAC := hArg x.ac (by simp)
  have hS := hArg x.s (by simp)
  have hP := hArg x.p (by simp)
  have hCnt := hArg x.cnt (by simp)
  have hFr := hArg fr (by simp)
  apply Meets.of_body he
  unfold oracleParityDispatchBody oracleParityDispatchTime
  change Ends lim P d _ ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr],μ⟩ _ _
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hBig : x.n < x.p := by exact_mod_cast (show (x.n : ℤ) < x.p from h)
    rw [if_pos hBig]
    exact Ends.callTo (hEven μ (fun _ _ => rfl) (.inl hBig)) (fun _ _ h => h)
      (by light_side [oracleTask]) hDepth (by light_time)
  · intro h
    have hSmall : x.p ≤ x.n := by
      have hh : ¬ (x.n : ℤ) < x.p := h
      exact_mod_cast le_of_not_gt hh
    rw [if_neg (not_lt_of_ge hSmall)]
    light_call hr with ret mem ⟨hRet,hKeep⟩
    have hParity : ret = 0 ↔ Even x.p := by
      rw [hRet,even_iff_two_dvd,← Int.natCast_dvd_natCast]
      exact ⟨Int.dvd_of_emod_eq_zero,Int.emod_eq_zero_of_dvd⟩
    have hRetlo : 0 ≤ ret := hRet ▸ Int.emod_nonneg _ (by decide)
    have hRethi : ret < 2 := hRet ▸ Int.emod_lt_of_pos _ (by decide)
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      have h0 : ret = 0 := h
      have hE := hParity.mp h0
      rw [if_pos hE]
      exact Ends.callTo (hEven mem hKeep (.inr hE)) (fun _ _ h => h)
        (by light_side [oracleTask]) hDepth (by light_time)
    · intro h
      have h0 : ret ≠ 0 := h
      have hO : ¬ Even x.p := fun he => h0 (hParity.mpr he)
      rw [if_neg hO]
      exact Ends.callTo (hOdd mem hKeep ⟨hSmall,hO⟩) (fun _ _ h => h)
        (by light_side [oracleTask]) hDepth (by light_time)

/-- On actual trials the direct branch is unreachable. The dispatch
charge is bounded by a linear term even with arbitrary input weights. -/
theorem oracleParityDispatch_scheduled_le {n p oddTime evenTime : ℕ}
    (hn : 1 ≤ n) (hp : p ≤ n) (hOdd : Odd p) :
    oracleParityDispatchTime n p oddTime evenTime ≤ oddTime+253*n := by
  have hRounds := emodRounds_le (M := 2) (Nat.le_refl p)
  have hLog := Nat.log_le_self 2 (p+1)
  have hNotEven : ¬ Even p := by
    rintro ⟨k,hk⟩
    obtain ⟨j,hj⟩ := hOdd
    omega
  simp only [oracleParityDispatchTime,if_neg (not_lt_of_ge hp),if_neg hNotEven,emodTime]
  omega

def oracleParityTime (oddTime evenTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  oracleParityDispatchTime (pars[0]?.getD 0) (pars[3]?.getD 0) (oddTime pars) (evenTime pars)

def oracleParityNeed (oddNeed evenNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let o := oddNeed pars
  let e := evenNeed pars
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  { word := o.word+e.word+(n+U+s+5*p+25)
    cells := o.cells+e.cells+(p+3)
    depth := o.depth+e.depth+1 }

theorem oracleParityNeed_poly {oddNeed evenNeed : List ℕ → Need}
    (ho : PolyNeedN oddNeed) (he : PolyNeedN evenNeed) :
    PolyNeedN (oracleParityNeed oddNeed evenNeed) := by
  obtain ⟨a,k,ho⟩ := ho
  obtain ⟨b,j,he⟩ := he
  refine ⟨1+((1+(a+b))+6),(k+j)+1,fun ps => ?_⟩
  let Q := (ps.map (· + 1)).prod
  have hn : ps[0]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 0
  have hU : ps[1]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 1
  have hs : ps[2]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 2
  have hp : ps[3]?.getD 0+1 ≤ Q := oracleParam_le_prod ps 3
  have hOver : ps[0]?.getD 0+ps[1]?.getD 0+ps[2]?.getD 0+5*(ps[3]?.getD 0)+25 ≤
      polyBound 6 1 ps := by
    change _ ≤ 64*Q^1
    rw [pow_one]
    omega
  have hCell : ps[3]?.getD 0+3 ≤ polyBound 6 1 ps := by
    change _ ≤ 64*Q^1
    rw [pow_one]
    omega
  have hDepth : 1 ≤ polyBound 6 1 ps := one_le_polyBound ..
  obtain ⟨how,hoc,hod⟩ := ho ps
  obtain ⟨hew,hec,hed⟩ := he ps
  exact ⟨add_le_polyBound (add_le_polyBound how hew) hOver,
    add_le_polyBound (add_le_polyBound hoc hec) hCell,
    add_le_polyBound (add_le_polyBound hod hed) hDepth⟩

/-- Both branches have the same upstream ABI. Their restricted
correctness proofs combine into an oracle valid at every modulus. -/
theorem oracleParityDispatch_solves {P : Program} {entry pMod pOdd pEven : ℕ}
    {oddTime evenTime : List ℕ → ℕ} {oddNeed evenNeed : List ℕ → Need}
    (he : P[entry]? = some (oracleParityDispatchBody pMod pOdd pEven))
    (hm : P[pMod]? = some emodBody)
    (hOdd : SolvesN (oracleTaskWhen (fun x => x.p ≤ x.n ∧ ¬ Even x.p)) P pOdd oddTime oddNeed)
    (hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P pEven evenTime evenNeed) :
    SolvesN oracleTask P entry (oracleParityTime oddTime evenTime) (oracleParityNeed oddNeed evenNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr hx hNeed
  let o := oddNeed (oracleTask.pars x)
  let e := evenNeed (oracleTask.pars x)
  have hw := hNeed.word
  change ((o.word+e.word+(x.n+x.U+x.s+5*x.p+25) : ℕ) : ℤ) ≤ lim.word at hw
  have hc := hNeed.cells
  change fr+(o.cells+e.cells+(x.p+3)) ≤ lim.space at hc
  have hd := hNeed.depth
  change d+(o.depth+e.depth+1) ≤ lim.depth at hd
  have hFree : fr ≤ lim.space := by omega
  have ho : o.Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr (by omega)).trans hw,by omega,hNeed.space,by omega⟩
  have he' : e.Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr (by omega)).trans hw,by omega,hNeed.space,by omega⟩
  have hMod : Emod.Pre lim 2 x.p fr := by
    have hl := Nat.log_le_self 2 (x.p+1)
    refine ⟨by decide,hNeed.space,?_,by omega⟩
    push_cast at hw
    exact (show (4 : ℤ)*x.p+4*2+16 ≤
      o.word+e.word+(x.n+x.U+x.s+5*x.p+25) by omega).trans hw
  have hArgs : ∀ a ∈ oracleTask.args x ++ [(fr : ℤ)], |a| ≤ lim.word := by
    intro a ha
    change a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ) at ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hcnt := hx.belowCnt
    have hf := hNeed.space
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals first | exact (Int.ofNat_le.mpr (by omega)).trans hw |
      exact (Int.ofNat_le.mpr (by omega)).trans hf
  have hPre (mem : ℕ → ℤ) (hKeep : Kept μ mem fr) : x.Pre mem fr :=
    {hx with toPre := hx.toPre.keep hKeep}
  have hPost (mem : ℕ → ℤ) (hKeep : Kept μ mem fr) (ret : ℤ) (out : ℕ → ℤ)
      (h : oracleTask.Post x mem fr ret out) : oracleTask.Post x μ fr ret out :=
    ⟨h.1,fun i hi => (h.2 i hi).trans (hKeep i hi.1)⟩
  have hr := oracleParityDispatch_meets (getElem?_append_of_eq_some he R)
    (getElem?_append_of_eq_some hm R) hMod (by omega : d < lim.depth) hArgs
    (fun mem hk h => (hOdd.meets R x ⟨hPre mem hk,h⟩ ho).mono le_rfl (hPost mem hk))
    (fun mem hk h => (hEven.meets R x ⟨hPre mem hk,h⟩ he').mono le_rfl (hPost mem hk))
  obtain ⟨body,hb,hEnd⟩ := hr
  have heq := Option.some.inj (hb.symm.trans (getElem?_append_of_eq_some he R))
  subst body
  exact hEnd

/-- The arbitrary even-branch time disappears from every scheduled
charge. Parity checking fits the initialization term. -/
theorem oracleParityTime_schedule {oddTime evenTime : List ℕ → ℕ}
    (hOdd : OracleLightScheduledCharge oddTime 0) :
    OracleLightScheduledCharge (oracleParityTime oddTime evenTime) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hOdd threshold inflation degree hT hI
  have hPhase := fullFoldNativeTrialPhase_le threshold inflation degree hT hI (ε := 1/2)
    (by norm_num)
  refine ⟨C+253,by positivity,?_⟩
  filter_upwards [hCharge,hPhase,eventually_ge_atTop (1 : ℕ)] with n hTime hMod hn
  intro U hu hU s guard floor factors hLen hPool phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : (factors.length : ℝ) ≤ fullFoldWitnessPrimeRounds := by exact_mod_cast hLen
  have hPhase' : phase+1/2 ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left hl
      (show 0 ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds by
        norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds])
    calc
      _ ≤ (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds)*fullFoldWitnessPrimeRounds+1/2 :=
        add_le_add_left hh _
      _ ≤ _ := by norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hp : factors.prod ≤ n := by
    have ha := (hMod (3*U) hU (by omega) factors hLen hPool).2
    have hb := Real.rpow_le_rpow_of_exponent_le hnR hPhase'
    rw [Real.rpow_one] at hb
    exact_mod_cast ha.trans hb
  have hOdd' := oracleLightScheduledProduct_odd threshold inflation U s fullFoldWitnessPrimeRounds
    hI hu factors hPool
  have hDispatch := oracleParityDispatch_scheduled_le
    (oddTime := oddTime [n,U,s,factors.prod]) (evenTime := evenTime [n,U,s,factors.prod])
    hn hp hOdd'
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  have hRate : (1 : ℝ) ≤ oraclePhaseRate phase i₀ := by
    norm_num [i₀,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : (253 : ℝ)*n ≤ ∑ i, 253*(n : ℝ)^oraclePhaseRate phase i := by
    have hr := Real.rpow_le_rpow_of_exponent_le hnR hRate
    rw [Real.rpow_one] at hr
    exact (mul_le_mul_of_nonneg_left hr (by norm_num)).trans
      (Finset.single_le_sum (f := fun i => 253*(n : ℝ)^oraclePhaseRate phase i)
        (fun _ _ => by positivity) (Finset.mem_univ i₀))
  simp only [sub_zero] at hTime ⊢
  have hDispatchR : (oracleParityTime oddTime evenTime [n,U,s,factors.prod] : ℝ) ≤
      (oddTime [n,U,s,factors.prod] : ℝ)+253*n := by
    change ((oracleParityDispatchTime n factors.prod _ _ : ℕ) : ℝ) ≤ _
    exact_mod_cast hDispatch
  refine hDispatchR.trans ((add_le_add (hTime U hu hU factors hLen hPool) hExtra).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def oracleLightFallbackProcedures : Program :=
  [oracleDirectTriangleBody 8, oracleDirectBlockBody 27, oracleDirectTickBody 12 28,
    oracleDirectFallbackBody 12 29, foldedOracleBody 30 9, oracleParityDispatchBody 8 26 31]

/-- One linked oracle with native unit initialization, the raw fast
branch for odd nonunit moduli, and the direct fallback for unsupported moduli. -/
def oracleLightCompleteProgram (raw : List EndStatement.Instr) (power : ℕ) : Program :=
  oracleLightModulusProgram raw power ++ oracleLightFallbackProcedures

theorem oracleDirectFallbackNeed_poly : PolyNeedN oracleDirectFallbackNeed := by
  refine ⟨6,3,fun ps => ?_⟩
  let Q := (ps.map (· + 1)).prod
  let n := ps[0]?.getD 0
  let U := ps[1]?.getD 0
  let p := ps[3]?.getD 0
  have hn : n+1 ≤ Q := oracleParam_le_prod ps 0
  have hU : U+1 ≤ Q := oracleParam_le_prod ps 1
  have hp : p+1 ≤ Q := oracleParam_le_prod ps 3
  have hq : 0 < Q := by omega
  have hQ : Q ≤ Q^3 := by simpa only [pow_one] using Nat.pow_le_pow_right hq (by decide : 1 ≤ 3)
  have hN3 : n^3 ≤ Q^3 := Nat.pow_le_pow_left (by omega) 3
  have hNN : n*n ≤ Q^3 := by
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (show n ≤ Q by omega) 2).trans
      (Nat.pow_le_pow_right hq (by decide))
  have h1 : 1 ≤ Q^3 := by omega
  have hLog := Nat.log_le_self 2 (3*U+1)
  refine ⟨?_,?_,?_⟩
  · change max (n^3+n*n+3*n+2) (12*U+4*p+16) ≤ 64*Q^3
    exact max_le (by omega) (by omega)
  · change n^3+(Nat.log 2 (3*U+1)+2) ≤ 64*Q^3
    omega
  · change 4 ≤ 64*Q^3
    omega


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter

def oracleNativeModulusTime (manyTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  (if pars[3]?.getD 0 = 1 then oracleModulusOneTime (pars[0]?.getD 0) (pars[2]?.getD 0)
    else manyTime pars)+35

def oracleNativeModulusNeed (manyNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let base := manyNeed pars
  { base with word := base.word+(pars.map (·+1)).prod, depth := base.depth+3 }

theorem oracleNativeModulusNeed_poly {manyNeed : List ℕ → Need} (h : PolyNeedN manyNeed) :
    PolyNeedN (oracleNativeModulusNeed manyNeed) := by
  obtain ⟨s,k,h⟩ := h
  let k' := max k 1
  refine ⟨s+2,k',fun ps => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h ps
  let bound := polyBound s k' ps
  have hLe : polyBound s k ps ≤ bound := polyBound_mono le_rfl (le_max_left ..) ps
  have hProd : (ps.map (·+1)).prod ≤ bound := by
    exact (show (ps.map (·+1)).prod = polyBound 0 1 ps by simp [polyBound]).le.trans
      (polyBound_mono (Nat.zero_le _) (le_max_right ..) ps)
  have hOne : 1 ≤ bound := one_le_polyBound s k' ps
  have hUp : polyBound (s+2) k' ps = 4*bound := by
    rw [Nat.add_comm s 2, ← polyBound_mul s 2 k' ps]
    unfold bound
    omega
  change (manyNeed ps).word+(ps.map (·+1)).prod ≤ _ ∧
    (manyNeed ps).cells ≤ _ ∧ (manyNeed ps).depth+3 ≤ _
  rw [hUp]
  have hw' := hw.trans hLe
  have hc' := hc.trans hLe
  have hd' := hd.trans hLe
  omega

/-- For a native odd-modulus oracle, delegate the unit trial to the
existing exact zero-count entry. The native evaluator keeps its own clock. -/
theorem oracleNativeModulusDispatch_solves_when {P : Program}
    {entry pOne pMany pCount pBlock pFill : ℕ}
    {manyTime : List ℕ → ℕ} {manyNeed : List ℕ → Need} {guard : OracleInst → Prop}
    (he : P[entry]? = some (oracleModulusDispatchBody pOne pMany))
    (hOneCode : P[pOne]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hMany : SolvesN (oracleTaskWhen (fun x => guard x ∧ 1 < x.p)) P pMany manyTime manyNeed) :
    SolvesN (oracleTaskWhen guard) P entry (oracleNativeModulusTime manyTime)
      (oracleNativeModulusNeed manyNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr ⟨hx,hGuard⟩ hNeed
  let pars := oracleTask.pars x
  let B := (pars.map (·+1)).prod
  have hn : x.n+1 ≤ B := oracleParam_le_prod pars 0
  have hU : x.U+1 ≤ B := oracleParam_le_prod pars 1
  have hs : x.s+1 ≤ B := oracleParam_le_prod pars 2
  have hp : x.p+1 ≤ B := oracleParam_le_prod pars 3
  have hw := hNeed.word
  change ((manyNeed pars).word+B : ℕ) ≤ lim.word at hw
  have hB : (B : ℤ) ≤ lim.word := by push_cast at hw; omega
  have hc : fr+(manyNeed pars).cells ≤ lim.space := hNeed.cells
  have hd : d+((manyNeed pars).depth+3) ≤ lim.depth := hNeed.depth
  have hGenNeed : (manyNeed pars).Ok lim fr (d+1) :=
    ⟨(by push_cast at hw; omega),hc,hNeed.space,by omega⟩
  have hFree : fr ≤ lim.space := by omega
  have hFreeW : (fr : ℤ) ≤ lim.word := (by exact_mod_cast hFree : (fr : ℤ) ≤ lim.space).trans hNeed.space
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hArgs : ∀ a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ), |a| ≤ lim.word := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hcnt := hx.belowCnt
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals rw [abs_of_nonneg (by positivity)]
    all_goals omega
  have hh := oracleModulusDispatch_meets (getElem?_append_of_eq_some he R)
    (getElem?_append_of_eq_some hOneCode R) (getElem?_append_of_eq_some hCount R)
    (getElem?_append_of_eq_some hBlock R) (getElem?_append_of_eq_some hFill R)
    (fun hp => hMany.meets R x ⟨hx,hGuard,hp⟩ hGenNeed)
    hx hNeed.space hFree hOne (by omega) hArgs
  obtain ⟨body,hb,hEnds⟩ := hh
  have hEq := Option.some.inj (hb.symm.trans (getElem?_append_of_eq_some he R))
  subst body
  exact hEnds

/-- The native unit branch fits the same normalization charge as the
raw-code entry, with no interpreter overhead on the nonunit call. -/
theorem oracleNativeModulusTime_schedule {manyTime : List ℕ → ℕ}
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel manyTime) 0) :
    OracleLightScheduledCharge (oracleNativeModulusTime manyTime) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hFuel threshold inflation degree hT hI
  refine ⟨C+381,by positivity,?_⟩
  filter_upwards [hCharge,eventually_ge_atTop (1 : ℕ)] with n hc hn
  intro U hu hDeg s guard floor factors hf hPool phase
  let i₀ : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  let E := 3-fullFoldWitnessBlockExponent
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : E ≤ oraclePhaseRate phase i₀ := by
    norm_num [E,i₀,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hPay : 381*(n : ℝ)^E ≤ ∑ i, 381*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by norm_num)).trans
    exact Finset.single_le_sum (f := fun i => 381*(n : ℝ)^oraclePhaseRate phase i)
      (fun _ _ => by positivity) (Finset.mem_univ i₀)
  have hOne := oracleLightModulusOne_charge hn
  have hT : (oracleNativeModulusTime manyTime [n,U,s,factors.prod] : ℝ) ≤
      (oracleLightNonunitFuel manyTime [n,U,s,factors.prod] : ℝ)+381*(n : ℝ)^E := by
    by_cases hp : factors.prod = 1
    · simpa [oracleNativeModulusTime,oracleLightNonunitFuel,hp,s] using hOne
    · have h35 : (35 : ℝ) ≤ 381*(n : ℝ)^E := by
        have hbase : 1 ≤ (n : ℝ)^E :=
          Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
        nlinarith
      simpa [oracleNativeModulusTime,oracleLightNonunitFuel,hp,Nat.cast_add] using
        add_le_add (le_rfl : (manyTime [n,U,s,factors.prod] : ℝ) ≤ _) h35
  simp only [sub_zero] at hc ⊢
  refine hT.trans ((add_le_add (hc U hu hDeg factors hf hPool) hPay).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl

/-- Append the existing payload copy, modulus-one initializer, and
general direct fallback to a native scratch evaluator. -/
def oracleNativeCompleteProcedures (base pEval : ℕ) : Program :=
  [copyBody,foldedOracleBody pEval base,
    walshRuntimeBlockCountBody,oracleOneFillBody,oracleOneBlockBody (base+3),
    oracleModulusOneBody (base+2) (base+4),oracleModulusDispatchBody (base+5) (base+1),
    emodBody,divBody,oracleDirectTriangleBody (base+7),oracleDirectBlockBody (base+9),
    oracleDirectTickBody (base+8) (base+10),oracleDirectFallbackBody (base+8) (base+11),
    foldedOracleBody (base+12) base,oracleParityDispatchBody (base+7) (base+6) (base+13)]

def oracleNativeCompleteProgram (core : Program) (pEval : ℕ) : Program :=
  core ++ oracleNativeCompleteProcedures core.length pEval

private theorem oracleNativeCompleteProgram_get (core : Program) (pEval i : ℕ) :
    (oracleNativeCompleteProgram core pEval)[core.length+i]? =
      (oracleNativeCompleteProcedures core.length pEval)[i]? := by
  unfold oracleNativeCompleteProgram
  rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]

theorem oracleNativeCompleteProgram_solves {core : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (hEval : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      core pEval evalTime evalNeed) :
    SolvesN oracleTask (oracleNativeCompleteProgram core pEval) (core.length+14)
      (oracleParityTime (oracleNativeModulusTime (foldedOracleTime evalTime))
        (foldedOracleTime oracleDirectFallbackTime))
      (oracleParityNeed (oracleNativeModulusNeed (foldedOracleNeed evalNeed))
        (foldedOracleNeed oracleDirectFallbackNeed)) := by
  let base := core.length
  let P := oracleNativeCompleteProgram core pEval
  have hCopy : P[base]? = some copyBody := by
    simpa [P,base,oracleNativeCompleteProcedures] using oracleNativeCompleteProgram_get core pEval 0
  have hLift : P[base+1]? = some (foldedOracleBody pEval base) :=
    (oracleNativeCompleteProgram_get core pEval 1).trans rfl
  have hFast := foldedOracle_solves_when (hEval.append (oracleNativeCompleteProcedures base pEval)) hCopy hLift
  have hUnit := oracleNativeModulusDispatch_solves_when
    ((oracleNativeCompleteProgram_get core pEval 6).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 5).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 2).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 4).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 3).trans rfl) hFast
  have hEmod : P[base+7]? = some emodBody := (oracleNativeCompleteProgram_get core pEval 7).trans rfl
  have hFallback := oracleDirectFallback_solves (entry := base+13) (pEval := base+12)
    ((oracleNativeCompleteProgram_get core pEval 12).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 8).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 11).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 10).trans rfl)
    ((oracleNativeCompleteProgram_get core pEval 9).trans rfl)
    hEmod hCopy ((oracleNativeCompleteProgram_get core pEval 13).trans rfl)
  have hEven : SolvesN (oracleTaskWhen (fun x => x.n < x.p ∨ Even x.p)) P (base+13)
      (foldedOracleTime oracleDirectFallbackTime) (foldedOracleNeed oracleDirectFallbackNeed) := by
    obtain ⟨body,hBody,hEnds⟩ := hFallback
    exact ⟨body,hBody,fun R lim d x μ fr h need => hEnds R lim d x μ fr h.1 need⟩
  exact oracleParityDispatch_solves ((oracleNativeCompleteProgram_get core pEval 14).trans rfl)
    hEmod hUnit hEven

/-- The payload copy and call overhead fit term two without any power
loss for the already native scratch evaluator. -/
theorem oracleNativeFoldedTime_schedule {evalTime : List ℕ → ℕ}
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel evalTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (foldedOracleTime evalTime)) 0 := by
  intro threshold inflation degree hT hI
  obtain ⟨C,hC,hCharge⟩ := hFuel threshold inflation degree hT hI
  refine ⟨C+53,by positivity,?_⟩
  filter_upwards [hCharge,eventually_ge_atTop (1 : ℕ)] with n hc hn
  intro U hu hDeg s guard floor factors hLen hPool phase
  let E := 3-fullFoldWitnessBlockExponent
  let term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length :=
    ⟨2,by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate : E ≤ oraclePhaseRate phase term := by
    norm_num [E,term,oraclePhaseRate,APSP.PriceCertificate.savedFullFoldPhaseSavings,
      fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : 53*(n : ℝ)^E ≤ ∑ i, 53*(n : ℝ)^oraclePhaseRate phase i := by
    apply (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate) (by norm_num)).trans
    exact Finset.single_le_sum (f := fun i => 53*(n : ℝ)^oraclePhaseRate phase i)
      (fun _ _ => by positivity) (Finset.mem_univ term)
  have hPayload := oracleLightBlockPayload_le hn
  have hOne : 1 ≤ (n : ℝ)^E :=
    Real.one_le_rpow hnR (by norm_num [E,fullFoldWitnessBlockExponent])
  have hCopy : ((16*((n+s-1)/s*(n*n))+21 : ℕ) : ℝ) ≤ 53*(n : ℝ)^E := by
    change (((n+s-1)/s : ℕ) : ℝ)*(n : ℝ)^2 ≤ 2*(n : ℝ)^E at hPayload
    push_cast
    nlinarith only [hPayload,hOne]
  have hLift :
      (oracleLightNonunitFuel (foldedOracleTime evalTime) [n,U,s,factors.prod] : ℝ) ≤
        (oracleLightNonunitFuel evalTime [n,U,s,factors.prod] : ℝ)+53*(n : ℝ)^E := by
    by_cases hp : factors.prod = 1
    · simp [oracleLightNonunitFuel,hp]
      positivity
    · have hCount : foldedOracleTime evalTime [n,U,s,factors.prod] =
          evalTime [n,U,s,factors.prod]+(16*((n+s-1)/s*(n*n))+21) := by
        unfold foldedOracleTime copyTime
        change evalTime [n,U,s,factors.prod]+(16*((n+s-1)/s*(n*n))+6)+15 = _
        omega
      simp only [oracleLightNonunitFuel,List.getElem?_cons_succ,List.getElem?_cons_zero,
        Option.getD_some,if_neg hp,hCount,Nat.cast_add]
      simpa only [Nat.cast_add] using add_le_add (le_rfl : (evalTime [n,U,s,factors.prod] : ℝ) ≤ _) hCopy
  simp only [sub_zero] at hc ⊢
  refine hLift.trans ((add_le_add (hc U hu hDeg factors hLen hPool) hExtra).trans_eq ?_)
  rw [← Finset.sum_add_distrib]
  simp only [add_mul]
  rfl

/-- A proved native evaluator for odd nonunit calls, with its charged
clock, is sufficient for all input moduli and the APSP endpoint. -/
theorem fullFoldAPSP_of_nativeOddScratch {core : Program} {pEval : ℕ}
    {evalTime : List ℕ → ℕ} {evalNeed : List ℕ → Need}
    (hEval : SolvesN (foldedScratchOracleTaskWhen (fun x => (x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p))
      core pEval evalTime evalNeed)
    (hNeed : PolyNeedN evalNeed)
    (hFuel : OracleLightScheduledCharge (oracleLightNonunitFuel evalTime) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  apply fullFoldAPSP_of_scheduledOracle (oracleNativeCompleteProgram_solves hEval)
    (oracleParityNeed_poly (oracleNativeModulusNeed_poly (foldedOracleNeed_poly hNeed))
      (foldedOracleNeed_poly oracleDirectFallbackNeed_poly))
  simpa only [OracleLightScheduledCharge,oraclePhaseRate,sub_zero] using
    oracleParityTime_schedule (evenTime := foldedOracleTime oracleDirectFallbackTime)
      (oracleNativeModulusTime_schedule (oracleNativeFoldedTime_schedule hFuel))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- This is the regime needed by the physical middle geometry. Calls
outside it can use the exact direct counter. -/
def oracleLightPhysicalTrialFits (cutoff n s p : ℕ) : Prop :=
  cutoff ≤ n ∧ (s*p)^4 ≤ n

instance (cutoff n s p : ℕ) : Decidable (oracleLightPhysicalTrialFits cutoff n s p) :=
  inferInstanceAs (Decidable (cutoff ≤ n ∧ (s*p)^4 ≤ n))

/-- The checked geometric precondition yields the precise packed middle
bound needed by the count finisher, even outside the prime schedule. -/
theorem oracleLightPhysicalTrialFits_middle {cutoff n s p : ℕ} (hCut : 4 ≤ cutoff)
    (hFit : oracleLightPhysicalTrialFits cutoff n s p) :
    3*Nat.clog 4 (s*p) ≤ Nat.log 2 n+1 := by
  let L := Nat.log 2 n+1
  have hL : 3 ≤ L := by
    have h := Nat.log_mono_right (b := 2) (hCut.trans hFit.1)
    change Nat.log 2 4 ≤ Nat.log 2 n at h
    have hC : Nat.log 2 4 = 2 := by decide
    unfold L
    omega
  have hDepth : s*p ≤ 4^(L/3) := (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp (calc
    _ ≤ n := hFit.2
    _ ≤ 2^L := (Nat.lt_pow_succ_log_self (by decide) n).le
    _ ≤ 2^(2*(L/3)*4) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (4^(L/3))^4 := by simp only [pow_mul]; rfl)
  have hM := (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr hDepth
  change 3*Nat.clog 4 (s*p) ≤ L
  omega

private def physicalDispatchArgs : List Expr := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7]

def oracleLightPhysicalGuardDispatchBody (cutoff pFast pFallback : ℕ) : Stmt :=
  .ite (v 0 <' k cutoff)
    (.call pFallback physicalDispatchArgs 0)
    (.set 8 (v 5 *' v 6) ;;
      .set 8 (v 8 *' v 8) ;;
      .set 8 (v 8 *' v 8) ;;
      .ite (v 0 <' v 8) (.call pFallback physicalDispatchArgs 0) (.call pFast physicalDispatchArgs 0))

def oracleLightPhysicalGuardDispatchTime (cutoff : ℕ) (fast fallback : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  (if oracleLightPhysicalTrialFits cutoff (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)
    then fast pars else fallback pars)+80


def oracleLightPhysicalGuardDispatchNeed (cutoff : ℕ) (fast fallback : List ℕ → Need)
    (pars : List ℕ) : Need :=
  let f := fast pars
  let g := fallback pars
  { word := max (max f.word g.word) (max cutoff ((pars.map (·+1)).prod^8))
    cells := max f.cells g.cells
    depth := max f.depth g.depth+1 }

theorem oracleLightPhysicalGuardDispatchNeed_poly (cutoff : ℕ) {fast fallback : List ℕ → Need}
    (hF : PolyNeedN fast) (hG : PolyNeedN fallback) :
    PolyNeedN (oracleLightPhysicalGuardDispatchNeed cutoff fast fallback) := by
  obtain ⟨a,b,ha⟩ := hF
  obtain ⟨c,e,hc⟩ := hG
  let s := max (max a c) cutoff
  let k := max (max b e) 8
  refine ⟨s+1,k,fun ps => ?_⟩
  let B := polyBound s k ps
  have hFast := polyBound_mono (show a ≤ s by unfold s; exact (le_max_left _ _).trans (le_max_left _ _))
    (show b ≤ k by unfold k; exact (le_max_left _ _).trans (le_max_left _ _)) ps
  have hFallback := polyBound_mono (show c ≤ s by unfold s; exact (le_max_right _ _).trans (le_max_left _ _))
    (show e ≤ k by unfold k; exact (le_max_right _ _).trans (le_max_left _ _)) ps
  have hCut : cutoff ≤ B := by
    refine (Nat.lt_two_pow_self (n := cutoff)).le.trans ?_
    have h := polyBound_mono (show cutoff ≤ s from le_max_right (max a c) cutoff)
      (Nat.zero_le k) ps
    simpa [B,polyBound] using h
  have hQ : (ps.map (·+1)).prod^8 ≤ B := by
    have h := polyBound_mono (Nat.zero_le s) (show 8 ≤ k from le_max_right (max b e) 8) ps
    simpa [B,polyBound] using h
  have hB : B ≤ polyBound (s+1) k ps := polyBound_mono (by omega) le_rfl ps
  have hD : B+1 ≤ polyBound (s+1) k ps := by
    rw [Nat.add_comm s 1,← polyBound_mul]
    have := one_le_polyBound s k ps
    change _ ≤ 2*B
    omega
  obtain ⟨hfW,hfC,hfD⟩ := ha ps
  obtain ⟨hgW,hgC,hgD⟩ := hc ps
  exact ⟨(max_le (max_le (hfW.trans hFast) (hgW.trans hFallback)) (max_le hCut hQ)).trans hB,
    (max_le (hfC.trans hFast) (hgC.trans hFallback)).trans hB,
    (Nat.add_le_add_right (max_le (hfD.trans hFast) (hgD.trans hFallback)) 1).trans hD⟩

set_option maxHeartbeats 1500000 in
theorem oracleLightPhysicalGuardDispatch_solves
    {P : Program} {entry pFast pFallback cutoff : ℕ} {guard : OracleInst → Prop}
    {fast fallback : List ℕ → ℕ} {fastNeed fallbackNeed : List ℕ → Need}
    (he : P[entry]? = some (oracleLightPhysicalGuardDispatchBody cutoff pFast pFallback))
    (hf : SolvesN (foldedScratchOracleTaskWhen
      (fun x => guard x ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p)) P pFast fast fastNeed)
    (hg : SolvesN foldedScratchOracleTask P pFallback fallback fallbackNeed) :
    SolvesN (foldedScratchOracleTaskWhen guard) P entry
      (oracleLightPhysicalGuardDispatchTime cutoff fast fallback)
      (oracleLightPhysicalGuardDispatchNeed cutoff fastNeed fallbackNeed) := by
  refine ⟨_,he,?_⟩
  intro R lim d x mem fr hPre hNeed
  let ps := foldedScratchOracleTask.pars x
  let Q := (ps.map (·+1)).prod
  have hWd : ((max (max (fastNeed ps).word (fallbackNeed ps).word) (max cutoff (Q^8)) : ℕ) : ℤ) ≤ lim.word :=
    hNeed.word
  have hCells : fr+max (fastNeed ps).cells (fallbackNeed ps).cells ≤ lim.space := hNeed.cells
  have hDep : d+(max (fastNeed ps).depth (fallbackNeed ps).depth+1) ≤ lim.depth := hNeed.depth
  have hFD := le_max_left (fastNeed ps).depth (fallbackNeed ps).depth
  have hGD := le_max_right (fastNeed ps).depth (fallbackNeed ps).depth
  have hDepth : d < lim.depth := by omega
  have hF : (fastNeed ps).Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr ((le_max_left (fastNeed ps).word _).trans (le_max_left _ _))).trans hWd,
      (Nat.add_le_add_left (le_max_left (fastNeed ps).cells _) _).trans hCells,hNeed.space,by omega⟩
  have hG : (fallbackNeed ps).Ok lim fr (d+1) :=
    ⟨(Int.ofNat_le.mpr ((le_max_right _ (fallbackNeed ps).word).trans (le_max_left _ _))).trans hWd,
      (Nat.add_le_add_left (le_max_right _ (fallbackNeed ps).cells) _).trans hCells,hNeed.space,by omega⟩
  have hSlow := hg.meets R x hPre.1 hG
  have hCut : (cutoff : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_left cutoff _).trans (le_max_right _ _))).trans hWd
  have hQ : ((Q^8 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((le_max_right _ (Q^8)).trans (le_max_right _ _))).trans hWd
  have hs : x.s ≤ Q := by
    have h := oracleParam_le_prod ps 2
    change x.s+1 ≤ Q at h
    omega
  have hp : x.p ≤ Q := by
    have h := oracleParam_le_prod ps 3
    change x.p+1 ≤ Q at h
    omega
  have hOne : 1 ≤ Q := hs.trans' hPre.1.2.1
  have hProd : x.s*x.p ≤ Q^2 := by rw [pow_two]; exact Nat.mul_le_mul hs hp
  have hSquare : (x.s*x.p)^2 ≤ Q^4 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hProd 2
  have hFourth : (x.s*x.p)^4 ≤ Q^8 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hProd 4
  have h1 : (x.s : ℤ)*x.p ≤ lim.word :=
    (by exact_mod_cast hProd.trans (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 2 ≤ 8)) :
      (x.s : ℤ)*x.p ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  have h2 : ((x.s : ℤ)*x.p)^2 ≤ lim.word :=
    (by exact_mod_cast hSquare.trans (Nat.pow_le_pow_right (by omega : 0 < Q) (by decide : 4 ≤ 8)) :
      ((x.s : ℤ)*x.p)^2 ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  have h4 : ((x.s : ℤ)*x.p)^4 ≤ lim.word := (by exact_mod_cast hFourth :
    ((x.s : ℤ)*x.p)^4 ≤ ((Q^8 : ℕ) : ℤ)).trans hQ
  let l : List ℤ := [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr]
  let t := (if oracleLightPhysicalTrialFits cutoff x.n x.s x.p then fast ps else fallback ps)+80
  change Ends lim (P++R) d (oracleLightPhysicalGuardDispatchBody cutoff pFast pFallback)
    ⟨frame l,mem⟩ t (fun out => foldedScratchOracleTask.Post x mem fr (out.loc 0) out.mem)
  unfold oracleLightPhysicalGuardDispatchBody
  refine Ends.iteLast ?_ ?_ (by light_side [l]) (by unfold t; light_time)
  · intro hBranch
    have hSmall : x.n < cutoff := by simpa [Cond.Holds,Expr.val,frame,l] using hBranch
    have hSkip : ¬ oracleLightPhysicalTrialFits cutoff x.n x.s x.p := fun h => (Nat.not_le_of_gt hSmall) h.1
    unfold t
    rw [if_neg hSkip]
    exact Ends.callTo hSlow (fun _ _ h => by simpa [l,setLocal] using h) (by light_side [l,physicalDispatchArgs,foldedScratchOracleTask])
      hDepth (by light_time [physicalDispatchArgs,ps])
  · intro hBranch
    have hLarge : cutoff ≤ x.n := by simpa [Cond.Holds,Expr.val,frame,l] using hBranch
    have h1lo : 0 ≤ (x.s : ℤ)*x.p := by positivity
    have h2lo : 0 ≤ ((x.s : ℤ)*x.p)^2 := by positivity
    have h4lo : 0 ≤ ((x.s : ℤ)*x.p)^4 := by positivity
    light_set ((x.s : ℤ)*x.p) using l
    have hMulSquare : (x.s : ℤ)*x.p*((x.s : ℤ)*x.p) = ((x.s : ℤ)*x.p)^2 := by ring
    light_set (((x.s : ℤ)*x.p)^2) using l,hMulSquare
    have hSquareSquare : ((x.s : ℤ)*x.p)^2*((x.s : ℤ)*x.p)^2 = ((x.s : ℤ)*x.p)^4 := by ring
    have hAbs := abs_of_nonneg h1lo
    light_set (((x.s : ℤ)*x.p)^4) using l,hSquareSquare,hAbs
    refine Ends.iteLast ?_ ?_ (by light_side [l]) (by unfold t; light_time)
    · intro hBranch
      have hLargeProduct : x.n < (x.s*x.p)^4 := by
        exact_mod_cast (by simpa [Cond.Holds,Expr.val,frame,setLocal,l] using hBranch :
          (x.n : ℤ) < ((x.s : ℤ)*x.p)^4)
      have hSkip : ¬ oracleLightPhysicalTrialFits cutoff x.n x.s x.p :=
        fun h => (Nat.not_le_of_gt hLargeProduct) h.2
      unfold t
      rw [if_neg hSkip]
      exact Ends.callTo hSlow (fun _ _ h => by simpa [l,setLocal] using h) (by light_side [l,physicalDispatchArgs,foldedScratchOracleTask])
        hDepth (by light_time [physicalDispatchArgs,ps])
    · intro hBranch
      have hFit : oracleLightPhysicalTrialFits cutoff x.n x.s x.p := ⟨hLarge,by
        exact_mod_cast (by simpa [Cond.Holds,Expr.val,frame,setLocal,l] using hBranch :
          ((x.s : ℤ)*x.p)^4 ≤ (x.n : ℤ))⟩
      have hRun : Meets lim (P++R) pFast (d+1) (foldedScratchOracleTask.args x ++ [(fr : ℤ)])
          mem (fast ps) (foldedScratchOracleTask.Post x mem fr) :=
        hf.meets R x ⟨hPre.1,hPre.2,hFit⟩ hF
      unfold t
      rw [if_pos hFit]
      exact Ends.callTo hRun (fun _ _ h => by simpa [l,setLocal] using h)
        (by light_side [l,physicalDispatchArgs,foldedScratchOracleTaskWhen,foldedScratchOracleTask])
        hDepth (by light_time [physicalDispatchArgs,ps])

open Filter in
/-- The schedule keeps the fourth power of the block size times the trial modulus within the input size. -/
theorem oracleLightHostPhysicalTrialFourth_le (threshold inflation degree : ℕ)
    (hThreshold : 2 ≤ threshold) (hInflation : 1 ≤ inflation) :
    ∀ᶠ n : ℕ in atTop, ∀ (U p : ℕ) (factors : List ℕ),
      1 ≤ U → 3*U ≤ n^degree → p ≤ factors.prod →
      factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ q ∈ factors, q ∈ foldedPrimePoolList (2^Nat.clog 2
        (scheduleCutoffGuard threshold inflation (3*U) (fullFoldWitnessBlock n)
          fullFoldWitnessPrimeRounds))) → (fullFoldWitnessBlock n*p)^4 ≤ n := by
  let ε : ℝ := 1/100
  filter_upwards [fullFoldNativeTrialPhase_le threshold inflation degree hThreshold hInflation
    (ε := ε) (by norm_num [ε]),eventually_ge_atTop (256 : ℕ)] with n hMod hn
  intro U p factors hU hDegree hProd hLen hPool
  let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hPhase : phase ≤ fullFoldWitnessBlockExponent := calc
    _ ≤ fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(fullFoldWitnessPrimeRounds : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hLen) (by unfold fullFoldWitnessBlockExponent; positivity)
    _ = _ := by norm_num [fullFoldWitnessPrimeRounds,fullFoldWitnessBlockExponent]
  have hsR : (fullFoldWitnessBlock n : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent :=
     (fullFoldWitnessBlock_bounds hn1).2.1
  have hpR : (p : ℝ) ≤ (n : ℝ)^(phase+ε) :=
    ((Nat.cast_le (α := ℝ)).mpr hProd).trans (hMod (3*U) hDegree (by omega) factors hLen hPool).2
  have hTwo : (2 : ℝ) ≤ (n : ℝ)^(1/8 : ℝ) := calc
    _ = (2 : ℝ)^(8*(1/8) : ℝ) := by norm_num
    _ = (256 : ℝ)^(1/8 : ℝ) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),show (8 : ℝ) = (8 : ℕ) from rfl,Real.rpow_natCast]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num)
  have hMul : ((fullFoldWitnessBlock n*p : ℕ) : ℝ) ≤ (n : ℝ)^(1/4 : ℝ) := calc
    _ ≤ (2*(n : ℝ)^fullFoldWitnessBlockExponent)*((n : ℝ)^(phase+ε)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hsR hpR (by positivity) (by positivity)
    _ ≤ ((n : ℝ)^(1/8 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent)*((n : ℝ)^(phase+ε)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTwo (by positivity)) (by positivity)
    _ = (n : ℝ)^(1/8+fullFoldWitnessBlockExponent+(phase+ε)) := by
      simp only [Real.rpow_add hnPos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hnR (by
      norm_num [ε,fullFoldWitnessBlockExponent] at hPhase ⊢
      linarith)
  have hFourth : (fullFoldWitnessBlock n*p)^4 ≤ n := by
    have h := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (fullFoldWitnessBlock n*p)) hMul 4
    have hPower : ((n : ℝ)^(1/4 : ℝ))^4 = n := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hnPos.le]
      norm_num
    rw [hPower] at h
    exact_mod_cast h
  exact hFourth

open Filter in
/-- The direct fallback is never charged on sufficiently large scheduled
instances. The guard's constant cost is absorbed by the existing phase charge. -/
theorem oracleLightPhysicalGuardDispatch_charge (cutoff : ℕ)
    {fast fallback : List ℕ → ℕ}
    (hFast : OracleLightScheduledCharge (oracleLightNonunitFuel fast) 0) :
    OracleLightScheduledCharge
      (oracleLightNonunitFuel (oracleLightPhysicalGuardDispatchTime cutoff fast fallback)) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hFast⟩ := hFast threshold inflation degree hThreshold hInflation
  refine ⟨C+80,by positivity,?_⟩
  filter_upwards [hFast, oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation, eventually_ge_atTop (max cutoff 1)] with n hFast hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  by_cases hUnit : factors.prod = 1
  · change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_pos hUnit, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have hFit : oracleLightPhysicalTrialFits cutoff n s factors.prod :=
      ⟨(le_max_left _ _).trans hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩
    have hBase := hFast U hU hDegree factors hLen hPool
    change ((if factors.prod = 1 then 0 else fast [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hBase
    rw [if_neg hUnit] at hBase
    change ((if factors.prod = 1 then 0 else
      (if oracleLightPhysicalTrialFits cutoff n s factors.prod then fast [n,U,s,factors.prod]
        else fallback [n,U,s,factors.prod])+80 : ℕ) : ℝ) ≤ _
    rw [if_neg hUnit,if_pos hFit]
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hRate : 0 ≤ oraclePhaseRate phase slot-0 := by
      dsimp [oraclePhaseRate,slot,savedFullFoldPhaseSavings]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hOne := Real.one_le_rpow
      (by exact_mod_cast (le_max_right cutoff 1 |>.trans hn) : (1 : ℝ) ≤ n) hRate
    have hOver : (80 : ℝ) ≤ ∑ i, 80*(n : ℝ)^(oraclePhaseRate phase i-0) :=
      (by linarith only [hOne] : (80 : ℝ) ≤ 80*(n : ℝ)^(oraclePhaseRate phase slot-0)).trans
        (Finset.single_le_sum (f := fun i => (80 : ℝ)*(n : ℝ)^(oraclePhaseRate phase i-0))
          (fun _ _ => by positivity) (Finset.mem_univ slot))
    push_cast
    simpa only [add_mul,Finset.sum_add_distrib] using add_le_add hBase hOver

/-- Link the geometric guard to the existing direct counter and its
arithmetic routines. The fast solver stays at its original entry. -/
def oracleLightPhysicalGuardProcedures (base cutoff pFast : ℕ) : Program :=
  [emodBody, divBody, oracleDirectTriangleBody base, oracleDirectBlockBody (base+2),
    oracleDirectTickBody (base+1) (base+3), oracleDirectFallbackBody (base+1) (base+4),
    oracleLightPhysicalGuardDispatchBody cutoff pFast (base+5)]

def oracleLightPhysicalGuardProgram (core : Program) (cutoff pFast : ℕ) : Program :=
  core ++ oracleLightPhysicalGuardProcedures core.length cutoff pFast

private theorem oracleLightPhysicalGuardProgram_get (core : Program) (cutoff pFast i : ℕ) :
    (oracleLightPhysicalGuardProgram core cutoff pFast)[core.length+i]? =
      (oracleLightPhysicalGuardProcedures core.length cutoff pFast)[i]? := by
  unfold oracleLightPhysicalGuardProgram
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem oracleLightPhysicalGuardProgram_solves
    {core : Program} {cutoff pFast : ℕ} {guard : OracleInst → Prop}
    {fast : List ℕ → ℕ} {need : List ℕ → Need}
    (hFast : SolvesN (foldedScratchOracleTaskWhen
      (fun x => guard x ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p)) core pFast fast need) :
    SolvesN (foldedScratchOracleTaskWhen guard)
      (oracleLightPhysicalGuardProgram core cutoff pFast) (core.length+6)
      (oracleLightPhysicalGuardDispatchTime cutoff fast oracleDirectFallbackTime)
      (oracleLightPhysicalGuardDispatchNeed cutoff need oracleDirectFallbackNeed) := by
  have hSlot := oracleLightPhysicalGuardProgram_get core cutoff pFast
  exact oracleLightPhysicalGuardDispatch_solves ((hSlot 6).trans rfl)
    (hFast.append (oracleLightPhysicalGuardProcedures core.length cutoff pFast))
    (oracleDirectFallback_scratch_solves ((hSlot 5).trans rfl) ((hSlot 1).trans rfl)
      ((hSlot 4).trans rfl) ((hSlot 3).trans rfl) ((hSlot 2).trans rfl) ((hSlot 0).trans rfl))

theorem fullFoldAPSP_of_physicalGuardProgram
    {core : Program} {cutoff pFast : ℕ} {fast : List ℕ → ℕ} {need : List ℕ → Need}
    (hFast : SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      core pFast fast need)
    (hNeed : PolyNeedN need)
    (hCharge : OracleLightScheduledCharge (oracleLightNonunitFuel fast) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_nativeOddScratch (oracleLightPhysicalGuardProgram_solves hFast)
    (oracleLightPhysicalGuardDispatchNeed_poly cutoff hNeed oracleDirectFallbackNeed_poly)
    (oracleLightPhysicalGuardDispatch_charge cutoff hCharge)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- Read obligations of a straight-line raw fragment. -/
def OracleWordStraightReads {w : ℕ} :
    List Instr → (ℤ → BitVec w) → Set ℤ → Prop
  | [], _, _ => True
  | i::is, mem, ready =>
    OracleWordReadsInitialized mem ready i ∧
      OracleWordStraightReads is (effect i mem) (oracleWordInitializedAfter mem ready i)

def oracleWordStraightInitialized {w : ℕ} :
    List Instr → (ℤ → BitVec w) → Set ℤ → Set ℤ
  | [], _, ready => ready
  | i::is, mem, ready =>
    oracleWordStraightInitialized is (effect i mem) (oracleWordInitializedAfter mem ready i)


/-- The device-independent oracle input prelude initializes the borrowed
compiler constants and derives the operand, output and scratch
addresses from the two loader length words. -/
def oracleLightKernelBootstrap : List Instr :=
  headStraight ++
  [.one 89, .add 89 89 89, .add 89 89 89, .add 89 89 89, .add 89 89 89,
   .add 89 89 89, .add 89 89 89, .add 89 89 89,
   .add 90 89 87, .add 91 90 87, .add 92 91 87, .add 93 92 88]










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)







/-- Load the first frame's two arguments from the oracle header, then
run the compiler's existing constant, pool and frame initialization. -/
def oracleLightCompilerStart (F N : ℕ) : List Instr :=
  [.add cARG1 83 cZERO, .add cARG2 86 cZERO] ++ headStraight ++ startStraight F N

theorem oracleLightCompilerStart_length (F N : ℕ) :
    (oracleLightCompilerStart F N).length = N+F+9 := by
  simp [oracleLightCompilerStart,headStraight,startStraight,poolCode,frameCode,zeroCode]
  omega









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- Place the main statement at 16 and reserve one jump to the exit
before laying out the procedures. The dispatcher and startup follow. -/
def oracleCompilerBodiesPos (F : ℕ) (main : Stmt) : ℕ := 16+main.size F+1

def oracleCompilerLayout (P : Program) (F : ℕ) (main : Stmt) : CodeLayout :=
  let pos := oracleCompilerBodiesPos F main
  ⟨F,entries F P pos,endPos F P pos⟩

def oracleCompilerStartupPC (G : CodeLayout) : ℕ := G.disp+2*G.disp

def oracleCompilerExitPC (G : CodeLayout) : ℕ := oracleCompilerStartupPC G+(G.disp+G.F+9)+1

def oracleCompilerCode (P : Program) (F : ℕ) (main : Stmt) : List Instr :=
  let G := oracleCompilerLayout P F main
  oracleLightKernelBootstrap ++ [.bltz cNEG (oracleCompilerStartupPC G)] ++
    compileStmt G main 16 ++ [.bltz cNEG (oracleCompilerExitPC G)] ++
    bodiesCode G P (oracleCompilerBodiesPos F main) ++ dispatcher G.disp ++
    oracleLightCompilerStart F G.disp ++ [.bltz cNEG 16]

private theorem oracleCompilerBodies_end (G : CodeLayout) (P : Program) (pos : ℕ) :
    pos+(bodiesCode G P pos).length = endPos G.F P pos := by
  induction P generalizing pos with
  | nil => rfl
  | cons b bs ih =>
    have h := ih (pos+b.size G.F+epilogueSize)
    simp only [bodiesCode,endPos,List.length_append,length_compileStmt,length_epilogue]
    omega

private theorem oracleCompilerBodies_member {raw : List Instr} {G : CodeLayout}
    {P : Program} {pos p : ℕ} {b : Stmt}
    (hAt : CodeAt raw pos (bodiesCode G P pos)) (hGet : P[p]? = some b) :
    ∃ e, (entries G.F P pos)[p]? = some e ∧
      CodeAt raw e (compileStmt G b e ++ epilogue G) ∧
      e+b.size G.F+epilogueSize ≤ endPos G.F P pos := by
  induction P generalizing pos p with
  | nil => simp at hGet
  | cons c cs ih =>
    change CodeAt raw pos ((compileStmt G c pos ++ epilogue G) ++
      bodiesCode G cs (pos+c.size G.F+epilogueSize)) at hAt
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hGet
      subst c
      have hend := oracleCompilerBodies_end G cs (pos+b.size G.F+epilogueSize)
      exact ⟨pos,rfl,hAt.left,by change _ ≤ endPos G.F cs _; omega⟩
    | succ p =>
      have hTail : CodeAt raw (pos+c.size G.F+epilogueSize)
          (bodiesCode G cs (pos+c.size G.F+epilogueSize)) := hAt.right.cast_pos (by
        simp only [List.length_append,length_compileStmt,length_epilogue]
        omega)
      exact ih hTail hGet

structure OracleCompilerCodePositions (P : Program) (F : ℕ) (main : Stmt) : Prop where
  bootstrap : CodeAt (oracleCompilerCode P F main) 0 oracleLightKernelBootstrap
  enter : CodeAt (oracleCompilerCode P F main) 15
    [.bltz cNEG (oracleCompilerStartupPC (oracleCompilerLayout P F main))]
  mainAt : CodeAt (oracleCompilerCode P F main) 16 (compileStmt (oracleCompilerLayout P F main) main 16)
  leave : CodeAt (oracleCompilerCode P F main) (16+main.size F)
    [.bltz cNEG (oracleCompilerExitPC (oracleCompilerLayout P F main))]
  bodies : CodeAt (oracleCompilerCode P F main) (oracleCompilerBodiesPos F main)
    (bodiesCode (oracleCompilerLayout P F main) P (oracleCompilerBodiesPos F main))
  dispatch : CodeAt (oracleCompilerCode P F main) (oracleCompilerLayout P F main).disp
    (dispatcher (oracleCompilerLayout P F main).disp)
  startup : CodeAt (oracleCompilerCode P F main) (oracleCompilerStartupPC (oracleCompilerLayout P F main))
    (oracleLightCompilerStart F (oracleCompilerLayout P F main).disp)
  startReturn : CodeAt (oracleCompilerCode P F main)
    (oracleCompilerStartupPC (oracleCompilerLayout P F main)+((oracleCompilerLayout P F main).disp+F+9))
    [.bltz cNEG 16]
  exit : (oracleCompilerCode P F main).length = oracleCompilerExitPC (oracleCompilerLayout P F main)

theorem oracleCompilerCode_positions (P : Program) (F : ℕ) (main : Stmt) :
    OracleCompilerCodePositions P F main := by
  let G := oracleCompilerLayout P F main
  let start := oracleCompilerStartupPC G
  let exit := oracleCompilerExitPC G
  let mainCode := compileStmt G main 16
  let procCode := bodiesCode G P (oracleCompilerBodiesPos F main)
  let dispCode := dispatcher G.disp
  let startCode := oracleLightCompilerStart F G.disp
  let raw := oracleCompilerCode P F main
  have hMain : mainCode.length = main.size F := length_compileStmt ..
  have hBodies : oracleCompilerBodiesPos F main+procCode.length = G.disp := oracleCompilerBodies_end ..
  have hDisp : dispCode.length = 2*G.disp := length_dispatcher _
  have hStart : startCode.length = G.disp+F+9 := oracleLightCompilerStart_length ..
  have hRaw : raw = oracleLightKernelBootstrap ++
      ([.bltz cNEG start] ++ (mainCode ++ ([.bltz cNEG exit] ++ (procCode ++
        (dispCode ++ (startCode ++ [.bltz cNEG 16])))))) := by simp [raw,oracleCompilerCode,List.append_assoc,
          G,start,exit,mainCode,procCode,dispCode,startCode]
  have h0' := (codeAt_self raw : CodeAt raw 0 raw)
  conv at h0' => arg 3; rw [hRaw]
  have h1 := h0'.right.cast_pos (show 0+oracleLightKernelBootstrap.length = 15 from rfl)
  have h2 := h1.right.cast_pos (show 15+([Instr.bltz cNEG start]).length = 16 from rfl)
  have h3 := h2.right.cast_pos (congrArg (16+·) hMain)
  have h4 := h3.right.cast_pos (show 16+main.size F+([Instr.bltz cNEG exit]).length =
      oracleCompilerBodiesPos F main from rfl)
  have h5 := h4.right.cast_pos hBodies
  have h6 := h5.right.cast_pos (show G.disp+dispCode.length = start by rw [hDisp]; rfl)
  have h7 := h6.right.cast_pos (congrArg (start+·) hStart)
  refine ⟨h0'.left,h1.left,h2.left,h3.left,h4.left,h5.left,h6.left,h7,?_⟩
  change raw.length = exit
  rw [hRaw]
  simp only [List.length_append,List.length_singleton,hMain,hDisp,hStart]
  change 15+_ = _
  dsimp only [exit,oracleCompilerExitPC,oracleCompilerStartupPC]
  unfold oracleCompilerBodiesPos at hBodies
  have hF : G.F = F := rfl
  omega

/-- Reuse the upstream compiler simulation with the generated program
positions. The width and word/stack limits are explicit parameters. -/
def oracleCompilerSetting {w : ℕ} (P : Program) (F : ℕ) (main : Stmt)
    (lim : Limits) (Q : ℕ)
    (hFit : Fits w lim (oracleCompilerLayout P F main).disp Q)
    (hOffsets : 2*(F+1) ≤ (oracleCompilerLayout P F main).disp)
    (hWidth : ∀ b ∈ P, b.width ≤ F) : Setting w where
  toSizes := ⟨oracleCompilerLayout P F main,lim,Q,hFit,hOffsets⟩
  P := P
  code := oracleCompilerCode P F main
  bodyAt := fun _ _ hGet =>
    oracleCompilerBodies_member (oracleCompilerCode_positions P F main).bodies hGet
  dispatcherAt := (oracleCompilerCode_positions P F main).dispatch
  width := hWidth


/-- Charge the fixed startup once and the compiled continuation by the
upstream simulation multiplier. The final jump consumes one step. -/
def oracleCompilerFuel (P : Program) (F : ℕ) (main : Stmt) (time : ℕ) : ℕ :=
  let G := oracleCompilerLayout P F main
  16+(G.disp+F+9)+1+stepsPerStep G.disp*time+1


/-- The finite static check needs only code addresses. No execution
or asymptotic argument is evaluated by the checker. -/
def oracleRawControlCheck (raw : List Instr) : Bool :=
  raw.all fun i => match i with
    | .accept => false
    | .bltz _ target => decide (target ≤ raw.length)
    | _ => true


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam

/-- Compute the packing record in scratch from the loaded block size
and the free address established by the raw prelude. -/
def oracleLightPackingStmt (pPacking : ℕ) : Stmt :=
  .call pPacking [v 1,M (k 85),v 2,M (k 93)] 0

def oracleLightPackingProcedures : Program :=
  [walshPackingLogBody,walshRuntimeShapeBody 0,walshRuntimeBlockCountBody,
    walshRuntimeTrialPackingBody 1 2]

def oracleLightPackingEntryTime (x : OracleInst) : ℕ :=
  walshRuntimeShapeTime x.n x.s x.p + walshRuntimeBlockCountTime (walshNativeBlockCount x.n x.s)+65

/-- The native packing record and its memory frame. -/
def OracleLightPackingResult (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ)
    (dst : ℕ) (out : State) : Prop :=
  let layout := oracleUnitPackedLayout x 0 hp
  out.loc 0 = (layout.side : ℤ) ∧ out.mem dst = (Nat.clog 4 x.p : ℤ) ∧
  out.mem (dst+2) = (layout.side : ℤ) ∧ out.mem (dst+3) = (layout.outerBits : ℤ) ∧
  out.mem (dst+4) = ((2^layout.outerBits : ℕ) : ℤ) ∧
  out.mem (dst+6) = (layout.middleBits : ℤ) ∧
  out.mem (dst+9) = (walshNativeBlockCount x.n x.s : ℤ) ∧ SameOutside μ out.mem dst 10 ∧
  out.loc = frame [layout.side,x.n,x.p]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

/-- Cache intervals follow the ten-word packing record. The modular
remainder routine uses the immediately following temporary interval. -/
def oracleLightCacheStmt (pCache : ℕ) : Stmt :=
  .set 4 (M (k 87)) ;;
  .set 5 (M (k 93) +' k 10) ;;
  .set 6 (v 5 +' v 4) ;;
  .set 7 (v 6 +' v 4) ;;
  .call pCache [M (k 90),M (k 91),v 5,v 6,M (k 83),M (k 86),v 7] 8

def oracleLightCacheProcedures : Program :=
  oracleLightPackingProcedures ++ [emodBody,oracleOperandResiduesBody 4,walshTrialCacheBody 5]

def oracleLightCacheEntryTime (x : OracleInst) : ℕ :=
  oracleLightPackingEntryTime x+walshTrialCacheTime x.n x.U+100

def OracleLightCacheResult (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (out : State) : Prop :=
  let N := x.n*x.n
  let dst := 128+3*N+x.len
  let left := dst+10
  let right := left+N
  let fr := right+N
  ∃ packed : State, OracleLightPackingResult x hp μ dst packed ∧
    WalshTrialCachesReady packed.mem out.mem (128+N) (128+2*N) left right x.n x.p fr




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Workspace following the live caches. The buffers are laid out in
the order descriptor, support, powers, inverse powers, left, right. -/
structure OracleLightCoefficientArena where
  descriptor : ℕ
  support : ℕ
  powers : ℕ
  inverse : ℕ
  left : ℕ
  right : ℕ
  free : ℕ

def oracleLightCoefficientArena (base n s p bits stride : ℕ) : OracleLightCoefficientArena :=
  let support := base+2*(s*p)
  let powers := support+n
  let inverse := powers+bits
  let left := inverse+Nat.size p
  let volume := n*p*stride
  let right := left+volume
  ⟨base,support,powers,inverse,left,right,right+volume⟩

def oracleLightCoefficientArenaWords (a : OracleLightCoefficientArena) (p : ℕ) : List ℤ :=
  [a.descriptor,a.support,a.powers,a.inverse,a.left,a.right,a.free,Nat.size p]

/-- Compute and serialize the layout in the reserved header slots.
The input is `[n,s,p,packing,base]`. -/
def oracleLightCoefficientArenaBody (pBits : ℕ) : Stmt :=
  .call pBits [v 2] 5 ;;
  .set 6 (v 4 +' (k 2 *' (v 1 *' v 2))) ;;
  .set 7 (v 6 +' v 0) ;;
  .set 8 (v 7 +' M (v 3 +' k 3)) ;;
  .set 9 (v 8 +' v 5) ;;
  .set 10 ((v 0 *' v 2) *' M (v 3 +' k 4)) ;;
  .set 11 (v 9 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;;
  .store (k 94) (v 4) ;;
  .store (k 95) (v 6) ;;
  .store (k 96) (v 7) ;;
  .store (k 97) (v 8) ;;
  .store (k 98) (v 9) ;;
  .store (k 99) (v 11) ;;
  .store (k 100) (v 12) ;;
  .store (k 101) (v 5)

def oracleLightCoefficientArenaTime (p : ℕ) : ℕ := blockBitsTime p+100


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read the existing packing and arena records when invoking the
two-sided encoder. The packing computation is shared. -/
def oracleLightCoefficientCall (pTables : ℕ) : Stmt :=
  .call pTables [M (k 94),v 0,v 1,v 2,v 4,v 5,M (k 95),M (v 3 +' k 2),
    M (k 98),M (k 99),M (v 3 +' k 3),M (k 96),M (v 3 +' k 4),
    M (v 3 +' k 9),M (v 3),M (k 100),M (k 97),M (k 101)] 0

def oracleLightCoefficientStageBody : Stmt :=
  .call 8 [v 0,v 1,v 2,v 3,v 6] 7 ;;
  oracleLightCoefficientCall 39

/-- Link the two verified table builders, sharing their existing
remainder, power-table, and transform routines. -/
def oracleLightCoefficientProcedures : Program :=
  oracleLightCacheProcedures ++
    [blockBitsBody, oracleLightCoefficientArenaBody 7,
     powTableBody, walshButterflyBlockBody, walshButterflyStageBody 10,
     walshButterflyLoopBody 11, walshButterflyInitBody 9 12,
     fillBody, walshSupportScatterBody, walshEncodeSupportBody 14 15 13,
     oracleSparseDigitEmitBody, oracleSparseLeftSeedBody,
     oracleSparseLeftSupportBody 18 17, oracleSparseLeftRowsBody 19,
     walshLeftEncoderBody 20 16, walshLeftBatchBody 21,
     walshMiddleDescriptorsBody, walshMiddleNativeBlockBody 23,
     walshNativeLeftBatchBody 24 22, walshAllLeftBlocksBody 25,
     oracleSparseRightSeedBody 4, oracleSparseRightSupportBody 27 17,
     oracleSparseRightRowsBody 28, oracleWalshRightEncodeBody 29 16,
     walshRightBatchBody 30, walshNativeRightBatchBody 24 31, walshAllRightBlocksBody 32,
     exactQuotientBody, oracleOddHalfBody 4 34, oraclePowTwoInverseBody 35,
     walshTrialInversePrepareBody 9 36, walshUnitAllRightBlocksBody 37 33,
     walshTrialTablesBody 26 38,oracleLightCoefficientStageBody]





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

def oracleLightCoefficientEntry : Stmt :=
  (oracleLightPackingStmt 3 ;; oracleLightCacheStmt 6) ;;
  .call 40 [M (k 83), M (k 85), M (k 86), M (k 93), M (k 93) +' k 10,
    (M (k 93) +' k 10) +' M (k 87), ((M (k 93) +' k 10) +' M (k 87)) +' M (k 87)] 0

def oracleLightCoefficientEntryTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  oracleLightCacheEntryTime x + oracleLightCoefficientArenaTime x.p +
    walshNativeFixedTrialEncoderFuel x hp + 250

def OracleLightCoefficientEntryResult (x : OracleInst) [NeZero x.p] (hs : 0 < x.s)
    (hp : 0 < x.p) (μ : ℕ → ℤ) (out : State) : Prop :=
  let dst := 128+3*(x.n*x.n)+x.len
  let cacheL := dst+10
  let cacheR := cacheL+x.n*x.n
  let base := dst+10+2*(x.n*x.n)
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  let stride := 2^bits
  let a := oracleLightCoefficientArena base x.n x.s x.p bits stride
  (∀ i < x.n*x.p*stride, out.mem (a.left+i) = oracleWalshUnitFlatTable hs hp μ false i) ∧
  (∀ i < x.n*x.p*stride, out.mem (a.right+i) = oracleWalshUnitFlatTable hs hp μ true i) ∧
  Seg out.mem 94 (oracleLightCoefficientArenaWords a x.p) ∧
  (∀ i < dst, Outside 94 8 i → out.mem i = μ i) ∧
  (∃ packed, OracleLightPackingResult x hp μ dst packed ∧
    ∀ j < 10, out.mem (dst+j) = packed.mem (dst+j)) ∧
  (∀ i < x.n*x.n, out.mem (cacheL+i) = μ (x.bc+i) % (x.p : ℤ)) ∧
  (∀ i < x.n*x.n, out.mem (cacheR+i) = (-μ (x.ac+i)) % (x.p : ℤ))


/-- Append the existing coefficient lookup at the first free procedure slot.
Its input descriptor uses the same vertex, residue and frequency order as the tables. -/
def oracleLightCoefficientLookupProcedures : Program :=
  oracleLightCoefficientProcedures ++ [walshNativeLookupBody]


/-- Start a lookup from a decoded vertex, residue, and frequency. The
coefficient table pointer and stride come from the live trial records. -/
def oracleLightCoefficientLookupStmt (right : Bool) : Stmt :=
  .call 41 [M (k (if right then 99 else 98)), M (k 83), M (k 86),
    M (M (k 93) +' k 4), v 0, v 1, v 2] 0



/-- A fixed compilation of the standalone prefix. -/
def oracleLightCoefficientRaw :=
  oracleCompilerCode oracleLightCoefficientProcedures 19 oracleLightCoefficientEntry





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

/-- The heap reads of a native expression at the current state.
Locals are already initialized by the compiler's frame prologue. -/
def OracleNativeExpressionReads (σ : State) (ready : Set ℤ) : Expr → Prop
  | .const _ | .var _ => True
  | .op _ a b => OracleNativeExpressionReads σ ready a ∧ OracleNativeExpressionReads σ ready b
  | .load a => OracleNativeExpressionReads σ ready a ∧ a.val σ ∈ ready

theorem OracleNativeExpressionReads.mono {σ : State} {r s : Set ℤ} {e : Expr}
    (h : OracleNativeExpressionReads σ r e) (hrs : r ⊆ s) :
    OracleNativeExpressionReads σ s e := by
  induction e with
  | const | var => trivial
  | op o a b ha hb => exact ⟨ha h.1,hb h.2⟩
  | load a ha => exact ⟨ha h.1,hrs h.2⟩

/-- Initialized cells guaranteed by the compiler at an expression boundary. -/
structure OracleCompilerFrameInitialized {W : ℕ} (Z : Sizes W) (q : ℕ) (r : Set ℤ) : Prop where
  one : cONE ∈ r
  fp : cFP ∈ r
  pool : ∀ n ≤ Z.disp, cPool n ∈ r
  loc : ∀ j < Z.F, cStack (q+j) ∈ r





private def oracleDirectDestination : Instr → Option ℤ
  | .one i | .add i _ _ | .sub i _ _ | .mul i _ _ | .load i _ => some i
  | _ => none







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)














end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)




/-- The compiled branch consumes a native heap-read obligation and returns
an initialized trace for the branch it actually takes. -/
def OracleCompilerConditionRun {W : ℕ} (raw : List Instr) (F pc span target : ℕ)
    (m : ℤ → BitVec W) (r : Set ℤ) (p : Prop) : Prop :=
  ∃ (m' : ℤ → BitVec W) (r' : Set ℤ) (n : ℕ), n ≤ span ∧ r ⊆ r' ∧
    AgreeOutside (Scratch F) m m' ∧ OracleWordInitializationTrace raw n ⟨pc,m⟩ r r' ∧
    (p → Steps raw n ⟨pc,m⟩ ⟨pc+span,m'⟩) ∧
    (¬p → Steps raw n ⟨pc,m⟩ ⟨target,m'⟩)




def OracleNativeConditionReads (σ : State) (r : Set ℤ) : Cond → Prop
  | .lt a b | .eq a b => OracleNativeExpressionReads σ r a ∧ OracleNativeExpressionReads σ r b




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem oracleNativeExec_unique
    {lim : Limits} {P : Program} {d t₁ t₂ : ℕ} {s : Stmt} {σ out₁ out₂ : State}
    (h₁ : Exec lim P d s σ out₁ t₁) (h₂ : Exec lim P d s σ out₂ t₂) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  induction h₁ generalizing out₂ t₂ with
  | skip => cases h₂; exact ⟨rfl,rfl⟩
  | set => cases h₂; exact ⟨rfl,rfl⟩
  | store => cases h₂; exact ⟨rfl,rfl⟩
  | seq _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq hA hB =>
      obtain ⟨rfl,rfl⟩ := ih₁ hA
      obtain ⟨rfl,rfl⟩ := ih₂ hB
      exact ⟨rfl,rfl⟩
  | iteTrue _ hc _ ih =>
    cases h₂ with
    | iteFalse _ hFalse _ => exact (hFalse hc).elim
    | iteTrue _ _ h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩
  | iteFalse _ hc _ ih =>
    cases h₂ with
    | iteTrue _ hTrue _ => exact (hc hTrue).elim
    | iteFalse _ _ h =>
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩
  | whileFalse _ hc =>
    cases h₂ with
    | whileFalse => exact ⟨rfl,rfl⟩
    | whileTrue _ hTrue _ _ => exact (hc hTrue).elim
  | whileTrue _ hc _ _ ih₁ ih₂ =>
    cases h₂ with
    | whileFalse _ hFalse => exact (hFalse hc).elim
    | whileTrue _ _ hA hB =>
      obtain ⟨rfl,rfl⟩ := ih₁ hA
      obtain ⟨rfl,rfl⟩ := ih₂ hB
      exact ⟨rfl,rfl⟩
  | call _ hp _ _ ih =>
    cases h₂ with
    | call _ hq _ h =>
      rw [hp,Option.some.injEq] at hq
      cases hq
      obtain ⟨rfl,rfl⟩ := ih h
      exact ⟨rfl,rfl⟩

/-- A native execution in which each heap read is covered by the incoming
initialized set or by a prior store, including stores inside callees.
The sets are proof data and add no instructions. -/
inductive OracleNativeInitializedExec (lim : Limits) (P : Program) :
    ℕ → Stmt → State → State → ℕ → Set ℤ → Set ℤ → Prop
  | skip {d σ r} : OracleNativeInitializedExec lim P d .skip σ σ 0 r r
  | set {d σ x e r} : e.Safe lim σ → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.set x e) σ
        { σ with loc := Function.update σ.loc x (e.val σ) } (e.cost+1) r r
  | store {d σ a e r} : a.Safe lim σ → e.Safe lim σ → lim.Addr (a.val σ) →
      OracleNativeExpressionReads σ r a → OracleNativeExpressionReads σ r e →
      OracleNativeInitializedExec lim P d (.store a e) σ
        { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
        (a.cost+e.cost+1) r (insert (a.val σ) r)
  | seq {d σ σ' σ'' s₁ s₂ t₁ t₂ r r' r''} :
      OracleNativeInitializedExec lim P d s₁ σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d s₂ σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.seq s₁ s₂) σ σ'' (t₁+t₂) r r''
  | iteTrue {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₁ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | iteFalse {d σ σ' c s₁ s₂ t r r'} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s₂ σ σ' t r r' →
      OracleNativeInitializedExec lim P d (.ite c s₁ s₂) σ σ' (c.cost+1+t) r r'
  | whileFalse {d σ c s r} :
      c.Safe lim σ → ¬ c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d (.while c s) σ σ (c.cost+1) r r
  | whileTrue {d σ σ' σ'' c s t₁ t₂ r r' r''} :
      c.Safe lim σ → c.Holds σ → OracleNativeConditionReads σ r c →
      OracleNativeInitializedExec lim P d s σ σ' t₁ r r' →
      OracleNativeInitializedExec lim P d (.while c s) σ' σ'' t₂ r' r'' →
      OracleNativeInitializedExec lim P d (.while c s) σ σ'' (c.cost+1+t₁+t₂) r r''
  | call {d σ σ' p args x body t r r'} :
      (∀ e ∈ args, e.Safe lim σ) → (∀ e ∈ args, OracleNativeExpressionReads σ r e) →
      P[p]? = some body → d < lim.depth →
      OracleNativeInitializedExec lim P (d+1) body ⟨frame (args.map (·.val σ)),σ.mem⟩ σ' t r r' →
      OracleNativeInitializedExec lim P d (.call p args x) σ
        ⟨Function.update σ.loc x (σ'.loc 0),σ'.mem⟩ ((args.map Expr.cost).sum+2+t) r r'

theorem OracleNativeInitializedExec.exec
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') :
    Exec lim P d s σ σ' t := by
  induction h with
  | skip => exact .skip
  | set hs _ => exact .set hs
  | store ha he haddr _ _ => exact .store ha he haddr
  | seq _ _ h₁ h₂ => exact .seq h₁ h₂
  | iteTrue hs hc _ _ ih => exact .iteTrue hs hc ih
  | iteFalse hs hc _ _ ih => exact .iteFalse hs hc ih
  | whileFalse hs hc _ => exact .whileFalse hs hc
  | whileTrue hs hc _ _ _ h₁ h₂ => exact .whileTrue hs hc h₁ h₂
  | call hs _ hp hd _ ih => exact .call hs hp hd ih

theorem OracleNativeInitializedExec.keeps
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') : r ⊆ r' := by
  induction h with
  | skip | set | whileFalse => exact Set.Subset.rfl
  | store => exact Set.subset_insert ..
  | seq _ _ h₁ h₂ | whileTrue _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  | iteTrue _ _ _ _ ih | iteFalse _ _ _ _ ih | call _ _ _ _ _ ih => exact ih

/-- A finite syntactic check for expressions that read registers only. -/
def oracleNativeRegisterExpr : Expr → Bool
  | .const _ | .var _ => true
  | .load _ => false
  | .op _ a b => oracleNativeRegisterExpr a && oracleNativeRegisterExpr b

theorem oracleNativeRegisterExpr_reads {e : Expr} (h : oracleNativeRegisterExpr e = true)
    (σ : State) (r : Set ℤ) : OracleNativeExpressionReads σ r e := by
  induction e with
  | const | var => trivial
  | load _ => exact Bool.noConfusion h
  | op o a b hA hB =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨hA ha,hB hb⟩

def oracleNativeRegisterCond : Cond → Bool
  | .lt a b | .eq a b => oracleNativeRegisterExpr a && oracleNativeRegisterExpr b

private theorem oracleNativeRegisterCond_reads {c : Cond} (h : oracleNativeRegisterCond c = true)
    (σ : State) (r : Set ℤ) : OracleNativeConditionReads σ r c := by
  cases c <;> exact ⟨oracleNativeRegisterExpr_reads (Bool.and_eq_true_iff.mp h).1 σ r,
    oracleNativeRegisterExpr_reads (Bool.and_eq_true_iff.mp h).2 σ r⟩

/-- Check a routine that may write the heap and call a selected set of
routines. The linked callee checks are supplied separately. -/
def oracleNativeNoHeapReads (allowed : ℕ → Bool) : Stmt → Bool
  | .skip => true
  | .set _ e => oracleNativeRegisterExpr e
  | .store a e => oracleNativeRegisterExpr a && oracleNativeRegisterExpr e
  | .seq s t => oracleNativeNoHeapReads allowed s && oracleNativeNoHeapReads allowed t
  | .ite c s t => oracleNativeRegisterCond c &&
      (oracleNativeNoHeapReads allowed s && oracleNativeNoHeapReads allowed t)
  | .while c s => oracleNativeRegisterCond c && oracleNativeNoHeapReads allowed s
  | .call p args _ => allowed p && args.all oracleNativeRegisterExpr

theorem oracleNativeInitializedExec_of_noHeapReads
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State}
    {allowed : ℕ → Bool} (h : Exec lim P d s σ σ' t)
    (hProc : ∀ p body, allowed p = true → P[p]? = some body →
      oracleNativeNoHeapReads allowed body = true)
    (hCode : oracleNativeNoHeapReads allowed s = true) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' := by
  induction h generalizing r with
  | skip => exact ⟨r,.skip⟩
  | set hs => exact ⟨r,.set hs (oracleNativeRegisterExpr_reads hCode _ _)⟩
  | store ha he haddr =>
    obtain ⟨hra,hre⟩ := Bool.and_eq_true_iff.mp hCode
    exact ⟨_,.store ha he haddr (oracleNativeRegisterExpr_reads hra _ _)
      (oracleNativeRegisterExpr_reads hre _ _)⟩
  | seq _ _ h₁ h₂ =>
    obtain ⟨hc₁,hc₂⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r₁,hr₁⟩ := h₁ hc₁ r
    obtain ⟨r₂,hr₂⟩ := h₂ hc₂ r₁
    exact ⟨r₂,.seq hr₁ hr₂⟩
  | iteTrue hs hc _ ih =>
    obtain ⟨hCond,hBranch⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (Bool.and_eq_true_iff.mp hBranch).1 r
    exact ⟨r',.iteTrue hs hc (oracleNativeRegisterCond_reads hCond _ _) hr'⟩
  | iteFalse hs hc _ ih =>
    obtain ⟨hCond,hBranch⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (Bool.and_eq_true_iff.mp hBranch).2 r
    exact ⟨r',.iteFalse hs hc (oracleNativeRegisterCond_reads hCond _ _) hr'⟩
  | whileFalse hs hc =>
    exact ⟨r,.whileFalse hs hc (oracleNativeRegisterCond_reads (Bool.and_eq_true_iff.mp hCode).1 _ _)⟩
  | whileTrue hs hc _ _ h₁ h₂ =>
    obtain ⟨hCond,hBody⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r₁,hr₁⟩ := h₁ hBody r
    obtain ⟨r₂,hr₂⟩ := h₂ hCode r₁
    exact ⟨r₂,.whileTrue hs hc (oracleNativeRegisterCond_reads hCond _ _) hr₁ hr₂⟩
  | call hs hp hd _ ih =>
    obtain ⟨hAllowed,hArgs⟩ := Bool.and_eq_true_iff.mp hCode
    obtain ⟨r',hr'⟩ := ih (hProc _ _ hAllowed hp) r
    exact ⟨r',.call hs (fun e he => oracleNativeRegisterExpr_reads
      (List.all_eq_true.mp hArgs e he) _ _) hp hd hr'⟩


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private theorem oracleRegisterExpr_val_eq {σ τ : State} {e : Expr}
    (h : oracleNativeRegisterExpr e = true) (hl : σ.loc = τ.loc) :
    e.val σ = e.val τ := by
  induction e with
  | const => rfl
  | var => simp only [Expr.val,hl]
  | load => exact Bool.noConfusion h
  | op o a b ha hb =>
    obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp h
    simp only [Expr.val,ha hA,hb hB]

/-- A sequence of register-addressed stores writes all listed addresses
before proceeding to its tail. -/
def oracleNativeStorePrefix : List (Expr × Expr) → Stmt → Stmt
  | [], tail => tail
  | (address,value)::rest, tail => .store address value ;; oracleNativeStorePrefix rest tail

theorem oracleNativeStorePrefix_written
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    {writes : List (Expr × Expr)} {tail : Stmt}
    (h : OracleNativeInitializedExec lim P d (oracleNativeStorePrefix writes tail) σ σ' t r r')
    (hAddr : ∀ w ∈ writes, oracleNativeRegisterExpr w.1 = true) :
    ∀ w ∈ writes, w.1.val σ ∈ r' := by
  induction writes generalizing σ t r with
  | nil => simp
  | cons w ws ih =>
    rcases w with ⟨a,e⟩
    simp only [oracleNativeStorePrefix] at h
    cases h with
    | seq hStore hTail =>
      cases hStore
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hMem
      · exact hTail.keeps (Set.mem_insert _ _)
      · have hEval := oracleRegisterExpr_val_eq (hAddr w (List.mem_cons_of_mem _ hMem))
          (by rfl : σ.loc = ({σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ)}).loc)
        rw [hEval]
        exact ih hTail (fun u hu => hAddr u (List.mem_cons_of_mem _ hu)) w hMem

theorem oraclePackingLog_written
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d walshPackingLogBody σ σ' t r r') :
    ∀ i : ℕ, i < 3 → σ.loc 3+i ∈ r' := by
  unfold walshPackingLogBody at h
  cases h with
  | seq h₁ h =>
    cases h with
    | seq h₂ h =>
      cases h with
      | seq h₃ h =>
        cases h with
        | seq hLoop hStores =>
          have ha := h₁.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hb := h₂.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hc := h₃.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hd := hLoop.exec.loc_eq_of_notMem_assigns (y := 3) (by simp [Stmt.assigns])
          have hLoc := hd.trans (hc.trans (hb.trans ha))
          have hW := oracleNativeStorePrefix_written
            (writes := [(v 3,v 4),(v 3 +' k 1,v 5),(v 3 +' k 2,v 6)])
            (tail := .set 0 (v 6)) hStores (by
              intro w hw
              simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
              rcases hw with rfl|rfl|rfl <;> decide)
          intro i hi
          interval_cases i
          · simpa [Expr.val,hLoc] using hW (v 3,v 4) (by simp)
          · simpa [Expr.val,Op.eval,hLoc] using hW (v 3 +' k 1,v 5) (by simp)
          · simpa [Expr.val,Op.eval,hLoc] using hW (v 3 +' k 2,v 6) (by simp)




private def oracleCoefficientArenaStores : List (Expr × Expr) :=
  [(k 94,v 4),(k 95,v 6),(k 96,v 7),(k 97,v 8),(k 98,v 9),(k 99,v 11),(k 100,v 12)]



def oracleLightCoefficientArguments : List Expr :=
  [M (k 94),v 0,v 1,v 2,v 4,v 5,M (k 95),M (v 3 +' k 2),
    M (k 98),M (k 99),M (v 3 +' k 3),M (k 96),M (v 3 +' k 4),
    M (v 3 +' k 9),M (v 3),M (k 100),M (k 97),M (k 101)]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Emod

/-- Every offset below the current count has been initialized. The base
comes from the routine's live free-pointer register. -/
private def emodInitializedPrefix (σ : State) (r : Set ℤ) : Prop :=
  ∀ j : ℤ, 0 ≤ j → j < σ.loc Count → σ.loc Free+j ∈ r

private theorem emodTableRound_initializedPrefix
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d emodTableRound σ σ' t r r')
    (hCount : 0 ≤ σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    0 ≤ σ'.loc Count ∧ emodInitializedPrefix σ' r' := by
  unfold emodTableRound at h
  cases h with
  | seq hStore hTail =>
    cases hStore
    cases hTail with
    | seq hInc hDouble =>
      cases hInc
      cases hDouble
      simp only [emodInitializedPrefix,Expr.val,Function.update_of_ne
        (show Mult ≠ Count by decide),Function.update_self]
      constructor
      · change 0 ≤ σ.loc Count+1
        omega
      · intro j hj hj'
        change j < σ.loc Count+1 at hj'
        change σ.loc Free+j ∈ insert (σ.loc Free+σ.loc Count) r
        by_cases he : j = σ.loc Count
        · subst j
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hPrefix j hj (by omega))

private theorem emodTable_initializedPrefix
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = emodTable) (hCount : 0 ≤ σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    emodInitializedPrefix σ' r' := by
  unfold emodTable at hCode
  induction h with
  | whileFalse => exact hPrefix
  | whileTrue _ _ _ hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hc,hp⟩ := emodTableRound_initializedPrefix hRound hCount hPrefix
    exact ihTail rfl hc hp
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem emodReduceRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d emodReduceRound σ σ' t)
    (hCount : 0 < σ.loc Count) (hPrefix : emodInitializedPrefix σ r) :
    OracleNativeInitializedExec lim P d emodReduceRound σ σ' t r r ∧
      0 ≤ σ'.loc Count ∧ emodInitializedPrefix σ' r := by
  unfold emodReduceRound at h ⊢
  cases h with
  | seq hDec hTest =>
    cases hDec with
    | set hs =>
      have hCell : σ.loc Free+(σ.loc Count-1) ∈ r :=
        hPrefix _ (by omega) (by omega)
      refine ⟨OracleNativeInitializedExec.seq (.set hs (by trivial)) ?_,?_⟩
      · cases hTest with
        | iteTrue hSafe hYes hSub =>
          cases hSub with
          | set hSet =>
            exact .iteTrue hSafe hYes (by
              simpa [Cond.le,OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free]
                using hCell) (.set hSet (by
                  simpa [OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free] using hCell))
        | iteFalse hSafe hNo hSkip =>
          cases hSkip
          exact .iteFalse hSafe hNo (by
            simpa [Cond.le,OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval,Count,Free]
              using hCell) .skip
      · simp only [Count] at hCount
        cases hTest with
        | iteTrue hSafe hYes hSub =>
          cases hSub
          simp only [emodInitializedPrefix,Expr.val,Op.eval,Count,Rest,Free]
          simp [Function.update_of_ne]
          exact ⟨by omega,fun j hj hlt => hPrefix j hj (by change j < σ.loc 4; omega)⟩
        | iteFalse hSafe hNo hSkip =>
          cases hSkip
          simp only [emodInitializedPrefix,Expr.val,Op.eval,Count,Free]
          simp [Function.update_of_ne]
          exact ⟨by omega,fun j hj hlt => hPrefix j hj (by change j < σ.loc 4; omega)⟩

private theorem emodReduce_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = emodReduce)
    (hPrefix : emodInitializedPrefix σ r) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold emodReduce at hCode
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc (by trivial)
  | whileTrue hs hc hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hr,_,hp⟩ := emodReduceRound_initialized hRound (by exact hc) hPrefix
    exact .whileTrue hs hc (by trivial) hr (ihTail rfl hp)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem oracleRegisterStmtLift
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hc : oracleNativeNoHeapReads (fun _ => false) s = true) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads h (fun _ _ hAllowed _ => Bool.noConfusion hAllowed) hc r

/-- The existing remainder execution first writes the doubling table and
only then reads the entries. No initialized heap is required at entry. -/
theorem oracleLightEmod_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d emodBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d emodBody σ σ' t r r' := by
  unfold emodBody at h ⊢
  cases h with
  | seq hAbs hTail =>
    obtain ⟨r₁,hAbs'⟩ := oracleRegisterStmtLift (r := r) hAbs (by decide)
    cases hTail with
    | seq hCount hTail =>
      cases hCount with
      | set hs =>
        have hCount' := OracleNativeInitializedExec.set (P := P) (d := d) (x := Count) (r := r₁) hs (by trivial)
        cases hTail with
        | seq hMult hTail =>
          cases hMult with
          | set hm =>
            have hMult' := OracleNativeInitializedExec.set (P := P) (d := d) (x := Mult) (r := r₁) hm (by trivial)
            cases hTail with
            | seq hTable hTail =>
              obtain ⟨r₂,hTable'⟩ := oracleRegisterStmtLift (r := r₁) hTable (by decide)
              have hInit := emodTable_initializedPrefix hTable' rfl (by change (0 : ℤ) ≤ 0; decide)
                (fun j hj hlt => by
                  change j < 0 at hlt
                  omega)
              cases hTail with
              | seq hReduce hSign =>
                have hReduce' := emodReduce_initialized hReduce rfl hInit
                obtain ⟨r₃,hSign'⟩ := oracleRegisterStmtLift (r := r₂) hSign (by decide)
                exact ⟨r₃,.seq hAbs' (.seq hCount' (.seq hMult' (.seq hTable' (.seq hReduce' hSign'))))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Light.Compiler ThreeSumApsp.WordRam
open EndStatement (Instr)

def OracleCompilerTrackedSimulates {W : ℕ} (S : Setting W)
    (d : ℕ) (s : Stmt) (σ σ' : State) (t : ℕ) (native native' : Set ℤ) : Prop :=
  ∀ (pos q : ℕ) (m : ℤ → BitVec W) (ready : Set ℤ),
    Start S d s σ pos q m →
    OracleCompilerFrameInitialized S.toSizes q ready →
    cZERO ∈ ready → cNEG ∈ ready → native ⊆ ready →
    ∃ (out : ℤ → BitVec W) (n : ℕ) (final : Set ℤ),
      Finished S s σ' t pos q m out n ∧
      OracleWordInitializationTrace S.code n ⟨pos,m⟩ ready final ∧
      ready ⊆ final ∧ native' ⊆ final





variable {W : ℕ} {S : Setting W} {d : ℕ} {σ σ' σ₁ σ₂ : State}















/-- Check placement of arguments in the compiler's temporary cells along
with the set of linked procedures for which this check will be reused. -/
def oracleCompilerCallsFit (F : ℕ) (allowed : ℕ → Bool) : Stmt → Bool
  | .seq a b | .ite _ a b => oracleCompilerCallsFit F allowed a && oracleCompilerCallsFit F allowed b
  | .while _ body => oracleCompilerCallsFit F allowed body
  | .call p args _ => allowed p &&
      (List.finRange args.length).all (fun i => decide (i.val+args[i.val].height ≤ F+2))
  | _ => true









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam

private def oracleResidueRound (pMod : ℕ) : Stmt :=
  (.call pMod [v 4 *' M (v 0 +' v 6),v 3,v 5] 7 ;;
   .store (v 1 +' v 6) (v 7)) ;;
  .set 6 (v 6 +' k 1)

private def oracleResidueScan (pMod : ℕ) : Stmt :=
  .while (v 6 <' v 2) (oracleResidueRound pMod)

private def oracleInitializedRange (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r











end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Run a native counting loop with an invariant on its actual register,
memory, and initialized state. The bound expression is register-only. -/
theorem oracleNativeFor_initialized
    {lim : Limits} {P : Program} {d t m idx : ℕ} {before after : State} {r : Set ℤ}
    (bound : Expr) (body : Stmt)
    (Inv : ℕ → State → Set ℤ → Prop)
    (h : Exec lim P d (.for idx bound body) before after t)
    (hInitial : Inv 0 ⟨Function.update before.loc idx 0,before.mem⟩ r)
    (hShape : ∀ i state live, Inv i state live → state.loc idx = (i : ℤ) ∧
      bound.val state = (m : ℤ) ∧ OracleNativeExpressionReads state live bound)
    (hNext : ∀ j < m, ∀ a b work live, Inv j a live →
      Exec lim P d body a b work →
      ∃ ready, OracleNativeInitializedExec lim P d body a b work live ready ∧
        Inv (j+1) ⟨Function.update b.loc idx ((v idx +' k 1).val b),b.mem⟩ ready) :
    ∃ ready, OracleNativeInitializedExec lim P d (.for idx bound body) before after t r ready ∧
      Inv m after ready := by
  have loop {dep work : ℕ} {a b : State} {code : Stmt}
      (he : Exec lim P dep code a b work) (hDep : dep = d)
      (heq : code = .while (v idx <' bound) (body ;; .set idx (v idx +' k 1)))
      (j : ℕ) (hj : j ≤ m) (live : Set ℤ) (hInv : Inv j a live) :
      ∃ ready, OracleNativeInitializedExec lim P dep code a b work live ready ∧ Inv m b ready := by
    clear h hInitial
    induction he generalizing live j with
    | @whileFalse dep a c step hs hc =>
      cases heq
      obtain ⟨hi,hm,hRead⟩ := hShape j a live hInv
      have hc' : ¬ a.loc idx < bound.val a := hc
      have hjEq : j = m := by omega
      exact ⟨live,.whileFalse hs hc ⟨trivial,hRead⟩,hjEq ▸ hInv⟩
    | @whileTrue dep a mid b c step t₁ t₂ hs hc hStep _ _ ih =>
      cases heq
      obtain ⟨hi,hm,hRead⟩ := hShape j a live hInv
      have hc' : a.loc idx < bound.val a := hc
      have hj' : j < m := by omega
      cases hStep with | seq hBody hInc =>
      cases hInc with | set hInc =>
      subst dep
      obtain ⟨ready,hStep,hNextInv⟩ := hNext j hj' a _ _ live hInv hBody
      obtain ⟨final,hRest,hPost⟩ := ih rfl rfl (j+1) (by omega) ready hNextInv
      exact ⟨final,.whileTrue hs hc ⟨trivial,hRead⟩
        (.seq hStep (.set hInc (by trivial))) hRest,hPost⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases heq
  cases h with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hTrack,hPost⟩ := loop hLoop rfl rfl 0 (by omega) r hInitial
  exact ⟨ready,.seq (.set hInit (by trivial)) hTrack,hPost⟩

private def oracleStoreLoop (idx len : ℕ) (a e : Expr) : Stmt :=
  .while (v idx <' v len) (.store a e ;; .set idx (v idx +' k 1))

private theorem oracleStoreLoop_initialized
    {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr}
    {s : Stmt} {origin σ σ' : State} {known ready : Set ℤ}
    (hx : idx ≠ len) (want : ℤ → Set ℤ)
    (h : Exec lim P d s σ σ' t) (hCode : s = oracleStoreLoop idx len a e)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = origin.loc j) → known ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < origin.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e ∧
      want (τ.loc idx) ⊆ insert (a.val τ) live)
    (hLoc : ∀ j ≠ idx, σ.loc j = origin.loc j)
    (hKnown : known ⊆ ready) (hStart : 0 ≤ σ.loc idx)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < σ.loc idx → want i ⊆ ready) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < origin.loc len → want i ⊆ final := by
  unfold oracleStoreLoop at hCode
  induction h generalizing ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    refine ⟨ready,.whileFalse hSafe hFalse (by trivial),?_⟩
    intro i hi hlo
    simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hx)] at hFalse
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body k₁ k₂ hSafe hTrue hRound _ _ ih =>
    cases hCode
    cases hRound with
    | seq hStore hInc =>
      cases hStore with
      | store ha he haAddr =>
        cases hInc with
        | set hInc =>
          have hi : _ := hTrue
          simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hx)] at hi
          obtain ⟨hra,hre,hWant⟩ := hReads _ ready hLoc hKnown hStart hi
          have hStep := OracleNativeInitializedExec.seq
            (OracleNativeInitializedExec.store (P := P) (r := ready) (d := dep) ha he haAddr hra hre)
            (OracleNativeInitializedExec.set (x := idx) (by exact hInc) (by trivial))
          obtain ⟨live,hTail,hResult⟩ := ih rfl
            (fun j hj => by simpa only [Function.update_of_ne hj] using hLoc j hj)
            (hKnown.trans (Set.subset_insert ..)) (by simp [Expr.val,Op.eval]; omega) (by
              intro i hI hBefore
              simp only [Expr.val,Op.eval,Function.update_self] at hBefore
              by_cases hNow : i = before.loc idx
              · rw [hNow]
                exact hWant
              · exact (hPrefix i hI (by omega)).trans (Set.subset_insert ..))
          exact ⟨live,.whileTrue hSafe hTrue (by trivial) hStep hTail,hResult⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- A single-store counting loop checks each address at the iteration
where it is used. Its postcondition retains every requested write. -/
theorem oracleTrackedStoreFor_initialized
    {lim : Limits} {P : Program} {idx len d t : ℕ} {a e : Expr}
    {σ σ' : State} {ready : Set ℤ} (hNe : idx ≠ len) (want : ℤ → Set ℤ)
    (h : Exec lim P d (.for idx (v len) (.store a e)) σ σ' t)
    (hReads : ∀ τ live, (∀ j ≠ idx, τ.loc j = σ.loc j) → ready ⊆ live →
      0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      OracleNativeExpressionReads τ live a ∧ OracleNativeExpressionReads τ live e ∧
      want (τ.loc idx) ⊆ insert (a.val τ) live) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.store a e)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  cases h with
  | seq hInit hLoop =>
    cases hInit with
    | set hSet =>
      obtain ⟨final,hLoop',hWrites⟩ := oracleStoreLoop_initialized hNe want hLoop rfl hReads
        (fun j hj => by simp only [Function.update_of_ne hj]) Set.Subset.rfl
        (by simp [Expr.val])
        (fun i hi hlt => by simp [Expr.val] at hlt; omega)
      exact ⟨final,.seq (.set hSet (by trivial)) hLoop',hWrites⟩

/-- The zero-fill used by the encoder initializes its entire contiguous
Walsh arena without reading any prior heap value. -/
theorem oracleLightFill_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d fillBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d fillBody σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r' := by
  change Exec lim P d (.for 3 (v 1) (.store (v 0 +' v 3) (v 2))) σ σ' t at h
  obtain ⟨r',hInit,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({σ.loc 0+i} : Set ℤ)) h (ready := r) (by
      intro τ live hLoc _ _ _
      refine ⟨by trivial,by trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc 0 (by decide)]
      exact Set.mem_insert _ _)
  exact ⟨r',hInit,fun i hi hlt => hWrites i hi hlt (Set.mem_singleton _)⟩

/-- The support scatter reads only the initialized list of live ranks.
Its stores leave the initialized Walsh arena available to the transform. -/
theorem oracleLightSupportScatter_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshSupportScatterBody σ σ' t)
    (hSupport : ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d walshSupportScatterBody σ σ' t r r' := by
  unfold walshSupportScatterBody at h ⊢
  cases h with
  | seq hLoop hExit =>
    obtain ⟨r',hInit,_⟩ := oracleTrackedStoreFor_initialized (by decide) (fun _ => ∅)
      hLoop (ready := r) (by
        intro τ live hLoc hKeep hi hlo
        have he := hKeep (hSupport _ hi hlo)
        exact ⟨by simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc 0 (by decide)]
          using he,by trivial,Set.empty_subset _⟩)
    cases hExit with
    | set hs => exact ⟨r',.seq hInit (.set hs (by trivial))⟩

theorem oracleLightFillCall_initialized
    {lim : Limits} {P : Program} {d t pFill target : ℕ} {args : List Expr}
    {σ σ' : State} {r : Set ℤ} (hFill : P[pFill]? = some fillBody)
    (h : Exec lim P d (.call pFill args target) σ σ' t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads σ r e) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pFill args target) σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < frame (args.map (·.val σ)) 1 →
        frame (args.map (·.val σ)) 0+i ∈ r' := by
  cases h with
  | call hs hp hd hBody =>
    rw [hFill,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hRun,hWrite⟩ := oracleLightFill_initialized (r := r) hBody
    exact ⟨r',.call hs hArgs hFill hd hRun,hWrite⟩

theorem oracleLightScatterCall_initialized
    {lim : Limits} {P : Program} {d t pScatter target : ℕ} {args : List Expr}
    {σ σ' : State} {r : Set ℤ} (hScatter : P[pScatter]? = some walshSupportScatterBody)
    (h : Exec lim P d (.call pScatter args target) σ σ' t)
    (hArgs : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hLive : ∀ i : ℤ, 0 ≤ i → i < frame (args.map (·.val σ)) 1 →
      frame (args.map (·.val σ)) 0+i ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d (.call pScatter args target) σ σ' t r r' := by
  cases h with
  | call hs hp hd hBody =>
    rw [hScatter,Option.some.injEq] at hp
    cases hp
    obtain ⟨r',hRun⟩ := oracleLightSupportScatter_initialized hBody hLive
    exact ⟨r',.call hs hArgs hScatter hd hRun⟩




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def sparseWritten (r : Set ℤ) (base count : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < count → base+i ∈ r







private def sparseAppendStep (p row count ret : ℕ) (args : List Expr) : Stmt :=
  (.call p args ret ;; .set count (v count +' v ret)) ;;
  .set row (v row +' k 1)

private def sparseAppendLoop (p row count ret : ℕ) (args : List Expr) : Stmt :=
  .while (v row <' v 1) (sparseAppendStep p row count ret args)

private def sparseStable (origin σ : State) (row count ret : ℕ) : Prop :=
  ∀ j, j ≠ row → j ≠ count → j ≠ ret → σ.loc j = origin.loc j




private def sparseLeftRowArgs : List Expr :=
  [v 0 +' v 8 *' v 1 +' v 2,v 3,v 4,v 5 +' v 7,v 8 *' v 6,v 6]

private def sparseRightRowArgs : List Expr :=
  [v 0 +' v 10 *' v 1 +' v 2,v 3,v 4,v 5,v 6,v 7 +' v 9,v 10 *' v 8,v 8]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def walshInitJob (p : ℕ) (args : List Expr) : Stmt :=
  .set 10 (v 3 +' k 2 *' v 9) ;; .call p args 13

private def walshInitJobLoop (p : ℕ) (args : List Expr) : Stmt :=
  .while (v 9 <' v 8) (walshInitJob p args ;; .set 9 (v 9 +' k 1))

def walshJobStable (origin σ : State) : Prop :=
  ∀ i, i ≠ 9 → i ≠ 10 → i ≠ 13 → σ.loc i = origin.loc i



/-- Argument lists of the existing two coefficient job loops. -/
def oracleWalshBatchJobArgs (right : Bool) : List Expr :=
  if right then
    [v 0,v 1,M (v 10),M (v 10 +' k 1),v 14,v 2,v 15,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11]
  else
    [v 0,v 1,M (v 10),M (v 10 +' k 1),v 2,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Initialized addresses in a contiguous word interval. -/
def OracleWalshInitializedRange (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r

theorem OracleWalshInitializedRange.mono {r s : Set ℤ} {base len : ℤ}
    (h : OracleWalshInitializedRange r base len) (hrs : r ⊆ s) :
    OracleWalshInitializedRange s base len :=
  fun i hi hj => hrs (h i hi hj)

private def walshInitBlockRound : Stmt :=
  (.set 3 (M (v 0 +' v 2)) ;;
    .set 4 (M (v 0 +' v 1 +' v 2)) ;;
    .store (v 0 +' v 2) (v 3 +' v 4) ;;
    .store (v 0 +' v 1 +' v 2) (v 3 -' v 4)) ;;
  .set 2 (v 2 +' k 1)

private def walshInitBlockLoop : Stmt :=
  .while (v 2 <' v 1) walshInitBlockRound

private theorem walshInitBlockRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshInitBlockRound σ σ' t)
    (hCounter : 0 ≤ σ.loc 2) (hStep : σ.loc 2 < σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d walshInitBlockRound σ σ' t r r ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2+1 := by
  have left : σ.loc 0+σ.loc 2 ∈ r := hRange _ hCounter (by omega)
  have right : σ.loc 0+σ.loc 1+σ.loc 2 ∈ r := by
    rw [add_assoc]
    exact hRange _ (by omega) (by omega)
  unfold walshInitBlockRound at h ⊢
  cases h with
  | seq hFirst hStepExec =>
    cases hFirst with
    | seq hLoadL hTail =>
      cases hTail with
      | seq hLoadR hStores =>
        cases hStores with
        | seq hStoreL hStoreR =>
          cases hLoadL with | set hL =>
            cases hLoadR with | set hR =>
              cases hStoreL with | store hA hV hOK =>
                cases hStoreR with | store hA2 hV2 hOK2 =>
                  cases hStepExec with | set hInc =>
                    have hPrimL := OracleNativeInitializedExec.set (P := P) (d := d) (r := r) (x := 3) hL
                      (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,left])
                    have hPrimR := OracleNativeInitializedExec.set (P := P) (d := d) (r := r) (x := 4) hR
                      (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,right,Function.update_of_ne])
                    have hWriteL := OracleNativeInitializedExec.store (P := P) (d := d) (r := r)
                      hA hV hOK (by trivial) (by trivial)
                    have hWriteR := OracleNativeInitializedExec.store (P := P) (d := d) (r := r)
                      hA2 hV2 hOK2 (by trivial) (by trivial)
                    have hWriteL' : _ := hWriteL
                    have hWriteR' : _ := hWriteR
                    simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 0 ≠ 4),
                      Function.update_of_ne (by decide : 0 ≠ 3),Function.update_of_ne (by decide : 1 ≠ 4),
                      Function.update_of_ne (by decide : 1 ≠ 3),Function.update_of_ne (by decide : 2 ≠ 4),
                      Function.update_of_ne (by decide : 2 ≠ 3)] at hWriteL' hWriteR'
                    rw [Set.insert_eq_of_mem left] at hWriteL'
                    rw [Set.insert_eq_of_mem right] at hWriteR'
                    refine ⟨.seq (.seq hPrimL (.seq hPrimR (.seq hWriteL' hWriteR')))
                      (.set hInc (by trivial)),?_⟩
                    simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem walshInitBlockLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = walshInitBlockLoop)
    (hCounter : 0 ≤ σ.loc 2)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold walshInitBlockLoop at hCode
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hRound',hBase,hWidth,hNext⟩ :=
      walshInitBlockRound_initialized hRound hCounter (by exact hy) hRange
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl
      (by rw [hNext]; omega) (by rw [hBase,hWidth]; exact hRange))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The block only reads its two initialized halves and its stores
do not enlarge the initialized set. -/
theorem oracleWalshButterflyBlock_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d walshButterflyBlockBody σ σ' t)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (2*σ.loc 1)) :
    OracleNativeInitializedExec lim P d walshButterflyBlockBody σ σ' t r r := by
  unfold walshButterflyBlockBody at h ⊢
  cases h with
  | seq hLoop hReturn =>
    cases hLoop with
    | seq hZero hWhile =>
      cases hZero with | set hZero =>
        cases hReturn with | set hReturn =>
          exact .seq (.seq (.set hZero (by trivial))
            (walshInitBlockLoop_initialized hWhile rfl (by simp [Expr.val])
              (by simpa [Expr.val,Function.update_of_ne] using hRange))) (.set hReturn (by trivial))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def walshInitStageRound (pBlock : ℕ) : Stmt :=
  .call pBlock [v 0 +' v 4 *' v 3,v 1] 5 ;; .set 4 (v 4 +' k 1)

private def walshInitStageLoop (pBlock : ℕ) : Stmt :=
  .while (v 4 <' v 2) (walshInitStageRound pBlock)

private theorem walshInitStageRound_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshInitStageRound pBlock) σ σ' t)
    (hWidth : 0 ≤ σ.loc 1) (hCounter : 0 ≤ σ.loc 4) (hStep : σ.loc 4 < σ.loc 2)
    (hStride : σ.loc 3 = 2*σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*σ.loc 3)) :
    OracleNativeInitializedExec lim P d (walshInitStageRound pBlock) σ σ' t r r ∧
      σ'.loc 0 = σ.loc 0 ∧ σ'.loc 1 = σ.loc 1 ∧ σ'.loc 2 = σ.loc 2 ∧
      σ'.loc 3 = σ.loc 3 ∧ σ'.loc 4 = σ.loc 4+1 := by
  have hNonneg : 0 ≤ σ.loc 3 := by omega
  have hBlockRange : OracleWalshInitializedRange r
      (σ.loc 0+σ.loc 4*σ.loc 3) (2*σ.loc 1) := by
    intro i hi hlt
    rw [add_assoc]
    refine hRange _ (add_nonneg (mul_nonneg hCounter hNonneg) hi) ?_
    have hMul := mul_le_mul_of_nonneg_right (show σ.loc 4+1 ≤ σ.loc 2 by omega) hNonneg
    rw [add_mul,one_mul] at hMul
    omega
  unfold walshInitStageRound at h ⊢
  cases h with
  | seq hCall hInc =>
    cases hCall with
    | call hArgs hEntry hDepth hRun =>
      rw [hBlock, Option.some.injEq] at hEntry
      subst_vars
      have hRun' := oracleWalshButterflyBlock_initialized (r := r) hRun
        (by simpa [frame,Expr.val,Op.eval] using hBlockRange)
      cases hInc with
      | set hI =>
        refine ⟨.seq (.call hArgs ?_ hBlock hDepth hRun') (.set hI (by trivial)),?_⟩
        · intro e he
          simp at he
          rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
        · simp [Expr.val,Op.eval,Function.update_of_ne]

private theorem walshInitStageLoop_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody) (h : Exec lim P d s σ σ' t)
    (hCode : s = walshInitStageLoop pBlock)
    (hWidth : 0 ≤ σ.loc 1) (hCounter : 0 ≤ σ.loc 4)
    (hStride : σ.loc 3 = 2*σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*σ.loc 3)) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  unfold walshInitStageLoop at hCode
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨hRound',hBase,hWidth',hBlocks,hStride',hNext⟩ :=
      walshInitStageRound_initialized hBlock hRound hWidth hCounter (by exact hy) hStride hRange
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl
      (by rwa [hWidth']) (by rw [hNext]; omega) (by rwa [hStride',hWidth'])
      (by rwa [hBase,hBlocks,hStride']))
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Each call in a butterfly stage stays inside the initialized arena.
The stage returns exactly the same initialized set. -/
theorem oracleWalshButterflyStage_initialized
    {lim : Limits} {P : Program} {d t pBlock : ℕ} {σ σ' : State} {r : Set ℤ}
    (hBlock : P[pBlock]? = some walshButterflyBlockBody)
    (h : Exec lim P d (walshButterflyStageBody pBlock) σ σ' t)
    (hWidth : 0 ≤ σ.loc 1)
    (hRange : OracleWalshInitializedRange r (σ.loc 0) (σ.loc 2*(2*σ.loc 1))) :
    OracleNativeInitializedExec lim P d (walshButterflyStageBody pBlock) σ σ' t r r := by
  unfold walshButterflyStageBody at h ⊢
  cases h with
  | seq hSet hTail =>
    cases hSet with
    | set hSet =>
      cases hTail with
      | seq hFor hReturn =>
        cases hFor with
        | seq hZero hLoop =>
          cases hZero with
          | set hZero =>
            cases hReturn with
            | set hReturn =>
              refine .seq (.set hSet (by trivial)) (.seq
                (.seq (.set hZero (by trivial))
                  (walshInitStageLoop_initialized hBlock hLoop rfl
                    (by simpa [Expr.val,Function.update_of_ne] using hWidth)
                    (by simp [Expr.val])
                    (by simp [Expr.val,Op.eval,Function.update_of_ne,two_mul])
                    (by simpa [Expr.val,Op.eval,Function.update_of_ne,two_mul] using hRange)))
                (.set hReturn (by trivial)))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.PowTable

private def oraclePowerInitRound : Stmt :=
  powTableRound ;; .set Expo (v Expo +' k 1)

private def oraclePowerInitLoop : Stmt :=
  .while (v Expo <' v Len) oraclePowerInitRound

private def oraclePowerPrefix (σ : State) (r : Set ℤ) : Prop :=
  0 ≤ σ.loc Expo ∧ σ.loc Expo ≤ σ.loc Len ∧
  σ.loc Power = (σ.loc Base)^((σ.loc Expo).toNat) ∧
  ∀ j : ℕ, (j : ℤ) < σ.loc Expo →
    σ.loc Dest+j ∈ r ∧
      σ.mem ((σ.loc Dest+j).toNat) = (σ.loc Base)^j

private theorem oraclePowerInitRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d oraclePowerInitRound σ σ' t)
    (hStep : σ.loc Expo < σ.loc Len) (hDest : 0 ≤ σ.loc Dest)
    (hPrefix : oraclePowerPrefix σ r) :
    ∃ r', OracleNativeInitializedExec lim P d oraclePowerInitRound σ σ' t r r' ∧
      σ'.loc Dest = σ.loc Dest ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Base = σ.loc Base ∧
      oraclePowerPrefix σ' r' ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  obtain ⟨hExpo,hLE,hPower,hPrev⟩ := hPrefix
  unfold oraclePowerInitRound powTableRound at h ⊢
  cases h with
  | seq hRound hTick =>
    cases hRound with
    | seq hStore hMul =>
      cases hStore with
      | store hAddr hVal hSafe =>
        cases hMul with
        | set hMul =>
          cases hTick with
          | set hTick =>
            refine ⟨insert (σ.loc Dest+σ.loc Expo) r,
              .seq (.seq (.store hAddr hVal hSafe (by trivial) (by trivial))
                (.set hMul (by trivial))) (.set hTick (by trivial)),?_⟩
            have hNat : (σ.loc Expo+1).toNat = (σ.loc Expo).toNat+1 := by omega
            have hExpCast : ((σ.loc Expo).toNat : ℤ) = σ.loc Expo := Int.toNat_of_nonneg hExpo
            simp only [oraclePowerPrefix,Expr.val,Op.eval,Dest,Len,Base,Expo,Power,
              Function.update_of_ne (by decide : 0 ≠ 3),Function.update_of_ne (by decide : 0 ≠ 4),
              Function.update_of_ne (by decide : 1 ≠ 3),Function.update_of_ne (by decide : 1 ≠ 4),
              Function.update_of_ne (by decide : 2 ≠ 3),Function.update_of_ne (by decide : 2 ≠ 4),
              Function.update_of_ne (by decide : 3 ≠ 4),Function.update_of_ne (by decide : 4 ≠ 3),
              Function.update_self,true_and] at *
            refine ⟨⟨by omega,by omega,by change σ.loc 4 * σ.loc 2 = σ.loc 2 ^ (σ.loc 3 + (1 : ℤ)).toNat; rw [hNat,pow_succ,hPower],?_⟩,?_⟩
            · intro j hj
              by_cases hEq : (j : ℤ) = σ.loc 3
              · rw [hEq,Function.update_self]
                have hj' : j = (σ.loc 3).toNat := by omega
                exact ⟨Set.mem_insert ..,hPower.trans (by rw [hj'])⟩
              · have hRead := hPrev j (by omega)
                have hNe : (σ.loc 0+(j : ℤ)).toNat ≠ (σ.loc 0+σ.loc 3).toNat := by omega
                rw [Function.update_of_ne hNe]
                exact ⟨Set.mem_insert_of_mem _ hRead.1,hRead.2⟩
            · intro z hz
              rcases Set.mem_insert_iff.mp hz with hEq | hOld
              · exact Or.inr (by subst z; change σ.loc 0 ≤ σ.loc 0+σ.loc 3 ∧ _; omega)
              · exact Or.inl hOld

private theorem oraclePowerInitLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = oraclePowerInitLoop)
    (hDest : 0 ≤ σ.loc Dest) (hPrefix : oraclePowerPrefix σ r) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' ∧
      σ'.loc Dest = σ.loc Dest ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Base = σ.loc Base ∧
      σ'.loc Expo = σ.loc Len ∧ oraclePowerPrefix σ' r' ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  unfold oraclePowerInitLoop at hCode
  induction h generalizing r with
  | @whileFalse _ state _ _ hs hn =>
    cases hCode
    have hn' : ¬ state.loc Expo < state.loc Len := hn
    exact ⟨r,.whileFalse hs hn (by trivial),rfl,rfl,rfl,by have := hPrefix.2.1; omega,hPrefix,
      Set.subset_union_left⟩
  | whileTrue hs hy hRound _ _ ihTail =>
    cases hCode
    obtain ⟨q,hRound',hb,hLen,hBase,hRoundInv,hRoundSubset⟩ :=
      oraclePowerInitRound_initialized hRound (by exact hy) hDest hPrefix
    obtain ⟨r',hTail,hb',hLen',hBase',hExpo,hFinal,hSubset⟩ :=
      ihTail (r := q) rfl (by rwa [hb]) hRoundInv
    refine ⟨r',.whileTrue hs hy (by trivial) hRound' hTail,hb'.trans hb,hLen'.trans hLen,hBase'.trans hBase,
      hExpo.trans hLen,hFinal,?_⟩
    intro x hx
    rcases hSubset hx with hq | hq
    · exact hRoundSubset hq
    · exact Or.inr (by simpa only [hb,hLen] using hq)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The actual power-table trace reads no heap input and initializes its
entire output interval, with the exact power at each cell. -/
theorem oracleNativePowerTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d powTableBody σ σ' t)
    (hDest : 0 ≤ σ.loc Dest) (hLen : 0 ≤ σ.loc Len) :
    ∃ r', OracleNativeInitializedExec lim P d powTableBody σ σ' t r r' ∧
      (∀ j : ℕ, (j : ℤ) < σ.loc Len → σ.loc Dest+j ∈ r' ∧
        σ'.mem ((σ.loc Dest+j).toNat) = (σ.loc Base)^j) ∧
      r' ⊆ r ∪ {x | σ.loc Dest ≤ x ∧ x < σ.loc Dest+σ.loc Len} := by
  unfold powTableBody at h ⊢
  cases h with
  | seq hOne hFor =>
    cases hOne with
    | set hOne =>
      cases hFor with
      | seq hZero hLoop =>
        cases hZero with
        | set hZero =>
          obtain ⟨r', hLoop',hD,hL,hB,hE,hPower,hFrame⟩ :=
            oraclePowerInitLoop_initialized (r := r) hLoop rfl
              (by simpa [Expr.val,Dest,Expo,Power,Function.update_of_ne] using hDest)
              (by simp [oraclePowerPrefix,Expr.val,Expo,Len,Power,Base,Function.update_of_ne,hLen])
          refine ⟨r',.seq (.set hOne (by trivial)) (.seq (.set hZero (by trivial)) hLoop'),?_,?_⟩
          · intro j hj
            have h := hPower.2.2.2 j
            simp [Expr.val,Dest,Len,Base,Expo,Power,Function.update_of_ne] at hD hL hB hE
            rw [hD,hE,hB] at h
            exact h hj
          · simpa [Expr.val,Dest,Len,Expo,Power,Function.update_of_ne] using hFrame

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def walshInitControllerRound (pStage : ℕ) : Stmt :=
  (.set 6 (M (v 2 +' (v 1 -' k 1 -' v 4))) ;;
    .call pStage [v 0,v 3,v 6] 5 ;;
    .set 3 (v 3 +' v 3)) ;;
  .set 4 (v 4 +' k 1)

private def walshInitControllerLoop (pStage : ℕ) : Stmt :=
  .while (v 4 <' v 1) (walshInitControllerRound pStage)

private def walshControllerReady (σ : State) (base bits powers : ℕ) : Prop :=
  σ.loc 0 = (base : ℤ) ∧ σ.loc 1 = (bits : ℤ) ∧ σ.loc 2 = (powers : ℤ) ∧
    (∃ j : ℕ, j ≤ bits ∧ σ.loc 4 = (j : ℤ) ∧ σ.loc 3 = (2 : ℤ)^j) ∧
    ∀ i < bits, σ.mem (powers+i) = (2 : ℤ)^i




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def oracleMiddleDescriptorRowAddr (dst vertex p residue : ℤ) : ℤ :=
  dst+2*(vertex*p+residue)

private def oracleMiddleDescriptorRowRound : Stmt :=
  .set 6 (v 0 +' k 2 *' (v 4 *' v 3 +' v 5)) ;;
    .store (v 6) (v 1 +' v 4) ;;
    .store (v 6 +' k 1) (v 5)

private def oracleMiddleDescriptorInnerLoop : Stmt :=
  .while (v 5 <' v 3) (.seq oracleMiddleDescriptorRowRound (.set 5 (v 5 +' k 1)))

private def oracleMiddleDescriptorInner : Stmt :=
  .seq (.set 5 (k 0)) oracleMiddleDescriptorInnerLoop

private def oracleMiddleDescriptorOuterLoop : Stmt :=
  .while (v 4 <' v 2) (.seq oracleMiddleDescriptorInner (.set 4 (v 4 +' k 1)))

private def oracleMiddleResidueCells (dst vertex p lo hi : ℤ) : Set ℤ :=
  {z | ∃ i : ℤ, lo ≤ i ∧ i < hi ∧
    (z = oracleMiddleDescriptorRowAddr dst vertex p i ∨ z = oracleMiddleDescriptorRowAddr dst vertex p i+1)}

private def oracleMiddleVertexCells (dst p lo hi : ℤ) : Set ℤ :=
  {z | ∃ j : ℤ, lo ≤ j ∧ j < hi ∧ z ∈ oracleMiddleResidueCells dst j p 0 p}












end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A verified native procedure specification applies to the result of
the actual call in a larger execution. -/
theorem oracleLightNativeCall_post
    {lim : Limits} {P : Program} {d t p retSlot T : ℕ} {args : List Expr} {σ out : State}
    {Q : ℤ → (ℕ → ℤ) → Prop}
    (hMeets : Meets lim P p (d+1) (args.map (·.val σ)) σ.mem T Q)
    (hRun : Exec lim P d (.call p args retSlot) σ out t) :
    Q (out.loc retSlot) out.mem := by
  obtain ⟨_,hCode,hEnds⟩ := hMeets
  obtain ⟨ref,tRef,hRef,_,hPost⟩ := hEnds
  cases hRun with
  | call hSafe hActual hDepth hBody =>
    rw [hCode,Option.some.injEq] at hActual
    cases hActual
    obtain ⟨rfl,_⟩ := oracleNativeExec_unique hRef hBody
    simpa using hPost




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The interval of live powers as seen through the two current
quotient registers. It shrinks with each successful loop test. -/
private def exactQuotientInitializedPowers (σ : State) (r : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 2+i ∈ r

private theorem exactQuotientBit_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d exactQuotientBit σ σ' t)
    (hCount : 0 < σ.loc 3) (hPower : exactQuotientInitializedPowers σ r) :
    OracleNativeInitializedExec lim P d exactQuotientBit σ σ' t r r ∧
      exactQuotientInitializedPowers σ' r := by
  have hCell : σ.loc 2+(σ.loc 3-1) ∈ r := hPower _ (by omega) (by omega)
  unfold exactQuotientBit at h ⊢
  cases h with
  | seq hDec hTail =>
    cases hDec with
    | set hDecSafe =>
      cases hTail with
      | seq hLoad hTail =>
        cases hLoad with
        | set hLoadSafe =>
          cases hTail with
          | seq hMul hBranch =>
            cases hMul with
            | set hMulSafe =>
              refine ⟨.seq (.set hDecSafe (by trivial)) (.seq (.set hLoadSafe ?_)
                (.seq (.set hMulSafe (by trivial)) ?_)),?_⟩
              · simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hCell
              · cases hBranch with
                | iteTrue hSafe hLess hSkip =>
                  cases hSkip
                  exact .iteTrue hSafe hLess (by trivial) .skip
                | iteFalse hSafe hEnough hSubtract =>
                  cases hSubtract with
                  | seq hRest hAdd =>
                    cases hRest
                    cases hAdd
                    exact .iteFalse hSafe hEnough (by trivial) (.seq (.set ‹_› (by trivial)) (.set ‹_› (by trivial)))
              · have hBase := hBranch.loc_eq_of_notMem_assigns (y := 2) (by decide)
                have hCount' := hBranch.loc_eq_of_notMem_assigns (y := 3) (by decide)
                simp only [exactQuotientInitializedPowers] at hPower ⊢
                simp [Expr.val,Op.eval] at hBase hCount'
                intro i hi hj
                rw [hBase]
                exact hPower i hi (by omega)

private theorem exactQuotientLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d s σ σ' t) (hCode : s = .while (k 0 <' v 3) exactQuotientBit)
    (hPower : exactQuotientInitializedPowers σ r) :
    OracleNativeInitializedExec lim P d s σ σ' t r r := by
  induction h with
  | whileFalse hs hn =>
    cases hCode
    exact .whileFalse hs hn (by trivial)
  | whileTrue hs hy hRound hTail ihRound ihTail =>
    cases hCode
    obtain ⟨hRound',hPower'⟩ := exactQuotientBit_initialized hRound (by exact hy) hPower
    exact .whileTrue hs hy (by trivial) hRound' (ihTail rfl hPower')
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The exact quotient reads only its incoming powers of two. -/
theorem oracleLightExactQuotient_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d exactQuotientBody σ σ' t)
    (hPower : ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 2+i ∈ r) :
    OracleNativeInitializedExec lim P d exactQuotientBody σ σ' t r r := by
  unfold exactQuotientBody at h ⊢
  cases h with
  | seq hInit hTail =>
    cases hInit with
    | set hInitSafe =>
      cases hTail with
      | seq hLoop hResult =>
        cases hResult with
        | set hResultSafe =>
          exact .seq (.set hInitSafe (by trivial)) (.seq
            (exactQuotientLoop_initialized hLoop rfl (by simpa [exactQuotientInitializedPowers] using hPower))
            (.set hResultSafe (by trivial)))


private def oraclePowTwoInverseLoop (pHalf : ℕ) : Stmt :=
  .while (v 6 <' v 1)
    (.call pHalf [v 5,v 0,v 2,v 3,v 4] 5 ;; .set 6 (v 6 +' k 1))



open Light.PowTable in
private def oraclePowerTablePrefix (σ : State) (r : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < σ.loc Expo → σ.loc Dest+i ∈ r

open Light.PowTable in
private theorem oraclePowerTableRound_prefix
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d
      (.seq powTableRound (.set Expo (v Expo +' k 1))) σ σ' t r r')
    (hCount : 0 ≤ σ.loc Expo) (hPrefix : oraclePowerTablePrefix σ r) :
    0 ≤ σ'.loc Expo ∧ oraclePowerTablePrefix σ' r' ∧ σ'.loc Len = σ.loc Len ∧ σ'.loc Dest = σ.loc Dest := by
  unfold powTableRound at h
  cases h with
  | seq hRound hIncrement =>
    cases hRound with
    | seq hStore hPower =>
      cases hStore
      cases hPower
      cases hIncrement
      change 0 ≤ σ.loc 3 at hCount
      change ∀ i : ℤ, 0 ≤ i → i < σ.loc 3 → σ.loc 0+i ∈ r at hPrefix
      simp [oraclePowerTablePrefix,Expr.val,Op.eval,Dest,Len,Expo,Power,Base,Function.update_of_ne]
      refine ⟨by omega,?_⟩
      intro i hi hlt
      by_cases he : i = σ.loc 3
      · exact Or.inl (by simpa [he])
      · exact Or.inr (hPrefix i hi (by omega))

open Light.PowTable in
private theorem oraclePowerTableLoop_prefix
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r')
    (hCode : s = .while (v Expo <' v Len) (.seq powTableRound (.set Expo (v Expo +' k 1))))
    (hCount : 0 ≤ σ.loc Expo) (hPrefix : oraclePowerTablePrefix σ r) :
    ∀ i : ℤ, 0 ≤ i → i < σ.loc Len → σ.loc Dest+i ∈ r' := by
  induction h with
  | whileFalse _ hn _ =>
    cases hCode
    intro i hi hlt
    exact hPrefix i hi (by
      simp only [Cond.Holds,Expr.val] at hn
      omega)
  | whileTrue _ _ _ hRound _ ihRound ihTail =>
    cases hCode
    obtain ⟨hCount',hPrefix',hLen,hDest⟩ := oraclePowerTableRound_prefix hRound hCount hPrefix
    simpa only [hLen,hDest] using ihTail rfl hCount' hPrefix'
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The reusable native power-table producer reads no heap values and
initializes its entire destination interval. -/
theorem oracleLightPowTable_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State} {r : Set ℤ}
    (h : Exec lim P d powTableBody σ σ' t) :
    ∃ r', OracleNativeInitializedExec lim P d powTableBody σ σ' t r r' ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc 1 → σ.loc 0+i ∈ r' := by
  obtain ⟨r',hInit⟩ := oracleNativeInitializedExec_of_noHeapReads h
    (fun _ _ hAllowed _ => Bool.noConfusion hAllowed) (by decide : oracleNativeNoHeapReads (fun _ => false) powTableBody = true) r
  refine ⟨r',hInit,?_⟩
  unfold powTableBody Stmt.for at hInit
  cases hInit with
  | seq hInitPower hFor =>
    cases hInitPower
    cases hFor with
    | seq hCounter hLoop =>
      cases hCounter
      have hTable := oraclePowerTableLoop_prefix hLoop rfl
        (by change (0 : ℤ) ≤ 0; decide) (fun i hi hlt => by change i < 0 at hlt; omega)
      simpa [Light.PowTable.Len,Light.PowTable.Dest,Expr.val] using hTable


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The right simulator gets the inverse returned by the actual
initialization call, and the powers generated on that same execution. -/
def oracleLightWalshRightScanArgs (σ : State) (inverse : ℤ) : List ℤ :=
  [σ.loc 0,0,σ.loc 2,σ.loc 3,σ.loc 4,σ.loc 5,σ.loc 6,σ.loc 7,σ.loc 8,
    σ.loc 9,σ.loc 10,inverse,σ.loc 12,σ.loc 13,σ.loc 14]

def oracleLightWalshSpanInitialized (base count : ℤ) (ready : Set ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < count → base+i ∈ ready


def oracleLightWalshTrialLeftArgs (σ : State) : List ℤ :=
  [σ.loc 0,0,σ.loc 1,σ.loc 2,σ.loc 3,σ.loc 4,σ.loc 6,σ.loc 7,σ.loc 8,
    σ.loc 10,σ.loc 11,σ.loc 12,σ.loc 13]

def oracleLightWalshTrialRightArgs (σ : State) : List ℤ :=
  [σ.loc 0,0,σ.loc 1,σ.loc 2,σ.loc 3,σ.loc 5,σ.loc 6,σ.loc 7,σ.loc 9,
    σ.loc 10,σ.loc 11,σ.loc 14,σ.loc 15,σ.loc 12,σ.loc 13,σ.loc 16,σ.loc 17]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def oracleNativeCallLoop (idx len p ret : ℕ) (args : List Expr) : Stmt :=
  .while (v idx <' v len) (.call p args ret ;; .set idx (v idx +' k 1))

private theorem oracleTrackedCallLoop_memory_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {s callee : Stmt} {origin σ σ' : State} {known ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d s σ σ' t) (hCode : s = oracleNativeCallLoop idx len p ret args)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = origin.loc j) →
      known ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < origin.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem)
    (hInv : inv σ.mem) (hLoc : ∀ j ≠ idx, j ≠ ret → σ.loc j = origin.loc j)
    (hKnown : known ⊆ ready) (hStart : 0 ≤ σ.loc idx)
    (hPrefix : ∀ i : ℤ, 0 ≤ i → i < σ.loc idx → want i ⊆ ready) :
    ∃ final, OracleNativeInitializedExec lim P d s σ σ' t ready final ∧
      (∀ i : ℤ, 0 ≤ i → i < origin.loc len → want i ⊆ final) ∧ inv σ'.mem := by
  unfold oracleNativeCallLoop at hCode
  induction h generalizing ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    refine ⟨ready,.whileFalse hSafe hFalse (by trivial),?_,hInv⟩
    intro i hi hlo
    simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hIdx) (Ne.symm hRet)] at hFalse
    exact hPrefix i hi (by omega)
  | @whileTrue dep before mid after c body k₁ k₂ hSafe hTrue hRound _ _ ih =>
    cases hCode
    cases hRound with
    | seq hCall hInc =>
      cases hCall with
      | call hArgs hGet hDepth hSub =>
        rw [hLink,Option.some.injEq] at hGet
        cases hGet
        cases hInc with
        | set hInc =>
          have hi : _ := hTrue
          simp only [Cond.Holds,Expr.val,hLoc len (Ne.symm hIdx) (Ne.symm hRet)] at hi
          obtain ⟨hReads,live,hCall',hWant,hNextInv⟩ := hStep before _ ready _ hLoc hKnown hStart hi hInv hSub
          have hRound' := OracleNativeInitializedExec.seq
            (OracleNativeInitializedExec.call (x := ret) hArgs hReads hLink hDepth hCall')
            (OracleNativeInitializedExec.set (x := idx) hInc (by trivial))
          obtain ⟨final,hLoop',hFinal,hFrame⟩ := ih rfl hStep hNextInv
            (fun j hj hr => by simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr)
            (hKnown.trans hCall'.keeps)
            (by simp [Expr.val,Op.eval,Function.update_of_ne hSep]; omega) (by
              intro i hI hBefore
              simp only [Expr.val,Op.eval,Function.update_self,Function.update_of_ne hSep] at hBefore
              by_cases hNow : i = before.loc idx
              · rw [hNow]
                exact hWant
              · exact (hPrefix i hI (by omega)).trans hCall'.keeps)
          exact ⟨final,.whileTrue hSafe hTrue (by trivial) hRound' hLoop',hFinal,hFrame⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- A counted native call loop tracks each actual callee. The caller's
unchanged locals and the written range of every completed iteration
are available at the handoff. -/
theorem oracleTrackedCallFor_withFrame_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t) (hInv : inv σ.mem)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      (∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final) ∧ inv σ'.mem := by
  cases h with
  | seq hInit hLoop =>
    cases hInit with
    | set hSet =>
      obtain ⟨final,hLoop',hWrites,hFrame⟩ := oracleTrackedCallLoop_memory_initialized hIdx hRet hSep want inv hLink
        hLoop rfl hStep hInv (fun _ hj _ => by simp only [Function.update_of_ne hj]) Set.Subset.rfl
        (by simp [Expr.val]) (fun i hi hlt => by simp [Expr.val] at hlt; omega)
      exact ⟨final,.seq (.set hSet (by trivial)) hLoop',hWrites,hFrame⟩

theorem oracleTrackedCallFor_memory_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (inv : (ℕ → ℤ) → Prop) (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t) (hInv : inv σ.mem)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len → inv τ.mem →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final ∧ inv after.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  obtain ⟨final,hTrack,hOut,_⟩ := oracleTrackedCallFor_withFrame_initialized hIdx hRet hSep
    want inv hLink h hInv hStep
  exact ⟨final,hTrack,hOut⟩

theorem oracleTrackedCallFor_initialized
    {lim : Limits} {P : Program} {idx len p ret d t : ℕ} {args : List Expr}
    {callee : Stmt} {σ σ' : State} {ready : Set ℤ}
    (hIdx : idx ≠ len) (hRet : ret ≠ len) (hSep : idx ≠ ret) (want : ℤ → Set ℤ)
    (hLink : P[p]? = some callee)
    (h : Exec lim P d (.for idx (v len) (.call p args ret)) σ σ' t)
    (hStep : ∀ τ after live work, (∀ j ≠ idx, j ≠ ret → τ.loc j = σ.loc j) →
      ready ⊆ live → 0 ≤ τ.loc idx → τ.loc idx < σ.loc len →
      Exec lim P (d+1) callee ⟨frame (args.map (·.val τ)),τ.mem⟩ after work →
      (∀ e ∈ args, OracleNativeExpressionReads τ live e) ∧
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame (args.map (·.val τ)),τ.mem⟩ after work live final ∧ want (τ.loc idx) ⊆ final) :
    ∃ final, OracleNativeInitializedExec lim P d (.for idx (v len) (.call p args ret)) σ σ' t ready final ∧
      ∀ i : ℤ, 0 ≤ i → i < σ.loc len → want i ⊆ final := by
  apply oracleTrackedCallFor_memory_initialized hIdx hRet hSep want (fun _ => True) hLink h trivial
  intro τ after live work hLoc hKeep hlo hhi _ hRun
  obtain ⟨hRead,final,hInit,hOut⟩ := hStep τ after live work hLoc hKeep hlo hhi hRun
  exact ⟨hRead,final,hInit,hOut,trivial⟩

def oracleLightWalshLeftBlockExprs : List Expr :=
  [v 0,v 13,v 2,v 3,v 4,v 5,v 6,v 7,v 8 +' v 13 *' v 3 *' v 4 *' v 11,v 9,v 10,v 11]

def oracleLightWalshRightBlockExprs : List Expr :=
  [v 0,v 15,v 2,v 3,v 4,v 5,v 6,v 7,v 8 +' v 15 *' v 3 *' v 4 *' v 13,v 9,v 10,v 11,v 12,v 13]






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam

/-- The lookup's scalar inputs and table pointers are initialized by the
same prefix that fills the two tables. -/
def oracleLightCoefficientLookupReady (packing : ℕ) (ready : Set ℤ) : Prop :=
  ({83,86,93,98,99} : Set ℤ) ⊆ ready ∧ (packing : ℤ)+4 ∈ ready




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light






end APSPResearch

end
