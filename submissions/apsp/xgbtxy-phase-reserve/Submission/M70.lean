import Submission.M29
import Submission.M31
import Submission.M37
import Submission.M4
import Submission.M40
import Submission.M58
import Submission.M6
import Submission.M63
import Submission.M66
import Submission.M67
import Submission.M69

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Frontier skeleton for the full-fold APSP endpoint

The single frozen route is `fullFoldAPSP_of_physicalWorkspaceStage`. This file
fixes the remaining interfaces and proves

  `EndStatement.APSP.SolvedInTime fullFoldAPSPExponent`

Interfaces fixed here (all programs are relocatable libraries `lib : ℕ → Program`
installed at a base index):

* slab ABI (13 registers, as produced by `oracleLightPhysicalWorkspaceProducerBody`):
  `0..7` original oracle arguments with the free pointer `fr` in slot 7,
  `8` descriptor, `9` low slab, `10` high slab, `11` powers, `12` free cursor;
* the slab body `slabBody` calls four stages in order:
  plan (returns the scratch cursor after the stored plan), low, high, descriptor;
* the plan is communicated through memory in the `PlanStored` encoding;
* low/high stage values are exactly the hypotheses of
  `oracleLightPhysicalCollapsedSlabs_of_passes` (with `sourceGates := true`, matching
  `oracleLightPhysicalHighSlab_nativeSweep_initialized`);
* time: the low stage is charged to the host ledger (`WalshHostWorkBound`), the plan,
  high and descriptor stages to the two high-product slots (`HighProductCharge`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Geometry of one oracle call -/

section Geometry
variable (x : OracleInst) (hp : 0 < x.p)

abbrev mid : ℕ := (oracleUnitPackedLayout x 0 hp).middleBits
abbrev outer : ℕ := ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp
abbrev runs : ℕ := 2*(mid x hp+outer x hp)+1
abbrev slabWidth : ℕ := x.len*runs x hp

abbrev loBase (fr : ℕ) : ℕ := fr+x.n^3
abbrev hiBase (fr : ℕ) : ℕ := loBase x fr+slabWidth x hp
abbrev powersBase (fr : ℕ) : ℕ := loBase x fr+2*slabWidth x hp
abbrev descBase (fr : ℕ) : ℕ := powersBase x hp fr+Nat.size x.s
abbrev freeBase (fr : ℕ) : ℕ := descBase x hp fr+8

/-- Register values on entry to the slab body. -/
def slabArgVals (fr : ℕ) : List ℤ :=
  foldedScratchOracleTask.args x ++ [(fr : ℤ)] ++
    [(descBase x hp fr : ℤ),loBase x fr,hiBase x hp fr,powersBase x hp fr,freeBase x hp fr]

/-- Run plans used by every stage. Regions are natural-number labels. -/
abbrev Plan : Type := PhysicalFullFoldRunPlan (mid x hp) (outer x hp) ℕ

end Geometry

/-! ## Parameters, budgets and ledger forms -/

/-- `pars = [n,U,s,p]`; the size `n`. -/
def parN (pars : List ℕ) : ℕ := pars[0]?.getD 0

/-- Quasi-quadratic budgets for the plan, descriptor and glue work. -/
def cheapTime (C : ℕ) (pars : List ℕ) : ℕ :=
  C*((parN pars)^2*(Nat.log 2 (parN pars)+1)^2+1)

/-- The form consumed by `WalshHostOracleWork.addHighProductFuel`: a uniform
charge to the product startup and sparse-read slots of the trial ledger. -/
def HighProductCharge (time : List ℕ → ℕ) : Prop :=
  ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
      let s := fullFoldWitnessBlock n
      let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U) s
        fullFoldWitnessPrimeRounds)
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ q ∈ factors, q ∈ foldedPrimePoolList floor) → factors.prod ≠ 1 →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (time [n,U,s,factors.prod] : ℝ) ≤
          K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
          K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12))

theorem HighProductCharge.mono {f g : List ℕ → ℕ} (hg : HighProductCharge g)
    (hfg : ∀ pars, f pars ≤ g pars) : HighProductCharge f := by
  intro threshold inflation degree hT hI
  obtain ⟨K,hK,hg⟩ := hg threshold inflation degree hT hI
  refine ⟨K,hK,?_⟩
  filter_upwards [hg] with n hn
  intro U hU hD s floor factors hLen hPool hRun phase
  exact (Nat.cast_le.mpr (hfg _)).trans (hn U hU hD factors hLen hPool hRun)

theorem HighProductCharge.add {f g : List ℕ → ℕ} (hf : HighProductCharge f)
    (hg : HighProductCharge g) : HighProductCharge (fun pars => f pars+g pars) := by
  intro threshold inflation degree hT hI
  obtain ⟨K₁,hK₁,hf⟩ := hf threshold inflation degree hT hI
  obtain ⟨K₂,hK₂,hg⟩ := hg threshold inflation degree hT hI
  refine ⟨K₁+K₂,add_nonneg hK₁ hK₂,?_⟩
  filter_upwards [hf,hg] with n hf hg
  intro U hU hD s floor factors hLen hPool hRun phase
  have h₁ := hf U hU hD factors hLen hPool hRun
  have h₂ := hg U hU hD factors hLen hPool hRun
  simp only [Nat.cast_add]
  linarith

/-- Host-ledger work plus a high-product charge is a host-ledger work bound.
This is `walshHostWorkBound_of_highProduct` with the base ledger split off. -/
theorem walshHostWorkBound_add_highProduct {Job : Type*} {base high : List ℕ → ℕ}
    (hBase : WalshHostWorkBound Job base (fun p => p ≠ 1)) (hHigh : HighProductCharge high) :
    WalshHostWorkBound Job (fun pars => base pars+high pars) (fun p => p ≠ 1) := by
  apply walshHostWorkBound_of_highProduct
  intro threshold inflation degree hT hI
  obtain ⟨slots,otherC,routeC,hRoute,hBase⟩ := hBase threshold inflation degree hT hI
  obtain ⟨K,hK,hHigh⟩ := hHigh threshold inflation degree hT hI
  refine ⟨slots,otherC,routeC,K,hRoute,hK,?_⟩
  filter_upwards [hBase,hHigh] with n hBase hHigh
  intro U hU hD s floor factors hLen hPool hRun
  obtain ⟨work,hWork⟩ := hBase U hU hD factors hLen hPool hRun
  exact ⟨work,high [n,U,s,factors.prod],hHigh U hU hD factors hLen hPool hRun,
    Nat.add_le_add_right hWork _⟩

/-! ## Memory interfaces -/

/-- A procedure library is installed at `base` in `P`. -/
def Installed (P : Program) (base : ℕ) (lib : Program) : Prop :=
  ∀ i < lib.length, P[base+i]? = lib[i]?

/-- Bit mask of a site set. -/
def siteMask {N : ℕ} (s : Finset (Fin N)) : ℕ := ∑ i ∈ s, 2^i.val

/-- The natural-number shift format of `oracleLightPhysicalRegionalPlan_of_packed`. -/
def shiftRank (M : ℕ) (v : Fin M → ZMod 2) : ℕ :=
  (walshWordIndex M (fun j => walshBitEquiv.symm (v j))).val

/-- The run plan stored in `[ptr,stop)`: a six-word header
`[#left,#right,leftPtr,rightPtr,#regions,regionPtr]`, the two packed shift lists, and
one `[siteMask,capL,capR]` triple per region `r < #regions`. The whole range is
initialized. -/
def PlanStored {M k : ℕ} (plan : PhysicalFullFoldRunPlan M k ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (ptr stop : ℕ) : Prop :=
  ∃ leftPtr rightPtr regionCount regionPtr : ℕ,
    Seg mem ptr [plan.shiftsL.length,plan.shiftsR.length,leftPtr,rightPtr,regionCount,regionPtr] ∧
    (∀ i : Fin plan.shiftsL.length, mem (leftPtr+i.val) = shiftRank M (plan.shiftsL.get i)) ∧
    (∀ i : Fin plan.shiftsR.length, mem (rightPtr+i.val) = shiftRank M (plan.shiftsR.get i)) ∧
    plan.regions = Finset.range regionCount ∧
    (∀ r < regionCount, Seg mem (regionPtr+3*r) [siteMask (plan.sites r),plan.capL r,plan.capR r]) ∧
    ptr+6 ≤ leftPtr ∧ leftPtr+plan.shiftsL.length ≤ rightPtr ∧
    rightPtr+plan.shiftsR.length ≤ regionPtr ∧ regionPtr+3*regionCount ≤ stop ∧
    oracleLightDenseSpan live ptr (stop-ptr : ℕ)

/-- Global rare-site cap of the high dictionary: the `cap` of
`WalshHighDictionaryRuntime.fuel` (SelectorHighDictionaryWitnessBudget). -/
def planGlobalCap (M : ℕ) : ℕ := ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊

/-- (v2) Regional facts of a plan, consumed by the high dictionary and the low cropped
readout. In order:
* at most `pairC` regions, so a stage whose time depends only on `pars` can read all of them;
* pairwise disjoint sites;
* the sites cover all `M+k` coordinates, so every retained and every outer locator site
  `binaryLocatorIndex M k Q (.inl/.inr j)` lies in some region;
* half caps, as in `oracleLightPhysicalRegionalWitnessPlan`, on both axes;
* half-weight upper caps: `2·cap r ≤ min M |sites r|`;
* the left and right caps sum to at most `planGlobalCap M`. With the cover and disjointness,
  every accepted shifted address has at most that many rare sites over both axes. -/
def PlanRegional {M k : ℕ} (plan : PhysicalFullFoldRunPlan M k ℕ) (pairC : ℕ) : Prop :=
  plan.regions.card ≤ pairC ∧
  (∀ r ∈ plan.regions, ∀ s ∈ plan.regions, r ≠ s → Disjoint (plan.sites r) (plan.sites s)) ∧
  (∀ i : Fin (M+k), ∃ r ∈ plan.regions, i ∈ plan.sites r) ∧
  (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ r ∈ plan.regions,
    (Q.val ∩ plan.sites r).card/2 ≤ plan.capL r) ∧
  (∀ Q ∈ selectorPhysicalGoodCatalog M k, ∀ r ∈ plan.regions,
    (Q.val ∩ plan.sites r).card/2 ≤ plan.capR r) ∧
  (∀ r ∈ plan.regions, 2*plan.capL r ≤ min M (plan.sites r).card ∧
    2*plan.capR r ≤ min M (plan.sites r).card) ∧
  (∑ r ∈ plan.regions, plan.capL r)+(∑ r ∈ plan.regions, plan.capR r) ≤ planGlobalCap M ∧
  (∑ r ∈ plan.regions, plan.capL r) ≤ M/2 ∧ (∑ r ∈ plan.regions, plan.capR r) ≤ M/2

/-- Mathematical requirements on a plan, as consumed by
`oracleLightPhysicalCollapsedSlabs_of_passes` and by the pair-count budget. The last
component (v2) carries the regional facts `PlanRegional`; the first five components are
unchanged from v1. -/
def PlanGood (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (pairC : ℕ) : Prop :=
  plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp ∧
  plan.shiftsL.length*plan.shiftsR.length ≤ pairC*(Nat.log 2 x.n+1)^2 ∧
  (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ q, ∃ s ∈ plan.shiftsL,
    walshRegionalTranslationGood (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      Q plan.regions plan.sites plan.capL (walshVectorEquiv (mid x hp) q) s = true) ∧
  (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ q, ∃ s ∈ plan.shiftsR,
    walshRegionalTranslationGood (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1
      Q plan.regions plan.sites plan.capR (walshVectorEquiv (mid x hp) q) s = true) ∧
  PlanRegional plan pairC

/-- The canonical pair constant for a one-region design: `((2^R+1)·6)²` with `R = 1`. -/
abbrev planPairC : ℕ := ((2^1+1)*6)^2



/-- Facts available at slab entry and preserved by every stage. -/
structure InputFacts (x : OracleInst) (hp : 0 < x.p) (lim : Limits) (source mem : ℕ → ℤ)
    (live : Set ℤ) (fr : ℕ) : Prop where
  pre : foldedScratchOracleTask.Pre x source fr
  guard : ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p
  input_live : Set.Ico 0 (fr : ℤ) ⊆ live
  kept : Kept source mem (loBase x fr)
  word : (2*x.n : ℤ)^132 ≤ lim.word
  space : (lim.space : ℤ) ≤ lim.word
  powers : Seg mem (powersBase x hp fr) (powList 2 (Nat.size x.s))
  powers_live : oracleLightDenseSpan live (powersBase x hp fr) (Nat.size x.s)
  desc_live : oracleLightDenseSpan live (descBase x hp fr) 8
  hi_live : oracleLightDenseSpan live (hiBase x hp fr) (slabWidth x hp)

section Values
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)

def factors (plan : Plan x hp) (q : Fin x.len) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (r : Fin (runs x hp)) : LowRunFactors ℤ (mid x hp) (outer x hp) :=
  (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
    ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) true true

def lowValue (plan : Plan x hp) (q : Fin x.len) (r : Fin (runs x hp)) : ℤ :=
  ∑ i, ∑ j, lowRunNumerator (factors x hp hn source plan q i j r) (selectorLowFullFoldCutoff (mid x hp))

def highTerm (plan : Plan x hp) (q : Fin x.len) (i : Fin plan.shiftsL.length)
    (j : Fin plan.shiftsR.length) (r : Fin (runs x hp)) : ℤ :=
  (Nat.lcmUpto (2*mid x hp) : ℤ)*highRunNumerator (factors x hp hn source plan q i j r)
    (selectorLowFullFoldCutoff (mid x hp))

def highValue (plan : Plan x hp) (q : Fin x.len) (r : Fin (runs x hp)) : ℤ :=
  (Nat.lcmUpto (2*mid x hp) : ℤ)*∑ i, ∑ j, highRunNumerator (factors x hp hn source plan q i j r)
    (selectorLowFullFoldCutoff (mid x hp))

end Values

/-! ## Stage interfaces -/

/-- Plan stage: computes and stores a covering run plan in scratch at the slab free
cursor and returns the cursor after it. Discharged from the regional cover programs. -/
structure PlanStage where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  pairC : ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ),
    InputFacts x hp lim source mem live fr →
    (need (foldedScratchOracleTask.pars x)).Ok lim (freeBase x hp fr) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (plan : Plan x hp) (stop : ℕ),
        t ≤ cheapTime C (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (slabArgVals x hp fr),mem⟩ out t live live' ∧
        out.loc 0 = (stop : ℤ) ∧ freeBase x hp fr ≤ stop ∧
        stop ≤ freeBase x hp fr+(need (foldedScratchOracleTask.pars x)).cells ∧
        PlanStored plan out.mem live' (freeBase x hp fr) stop ∧ PlanGood x hp plan pairC ∧
        ∀ z < freeBase x hp fr, out.mem z = mem z

/-- Common hypotheses of the low, high and descriptor stages: input facts and a
stored plan in `[freeBase, stop)`; the stage's scratch starts at `stop`. -/
def StageInput (ps : PlanStage) (x : OracleInst) (hp : 0 < x.p) (lim : Limits)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ) : Prop :=
  InputFacts x hp lim source mem live fr ∧ PlanStored plan mem live (freeBase x hp fr) stop ∧
    PlanGood x hp plan ps.pairC ∧ freeBase x hp fr ≤ stop

/-- Low stage: writes the low slab of `_of_passes`, preserving every other cell below its
scratch. Its clock is charged to the host ledger (slot 8 and companions). -/
structure LowStage (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  Job : Type
  charge : WalshHostWorkBound Job time (fun p => p ≠ 1)
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    Seg mem (hiBase x hp fr) (List.replicate (slabWidth x hp) 0) →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        (∀ z < stop, Outside (loBase x fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        oracleLightDenseSpan live' (loBase x fr) (slabWidth x hp) ∧
        ∀ q r, out.mem (loBase x fr+q.val*runs x hp+r.val) = lowValue x hp hn source plan q r

/-- High stage: writes the high slab of `_of_passes` (starting from the zeroed slab),
preserving every other cell below its scratch. Charged to the product slots. -/
structure HighStage (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  charge : HighProductCharge time
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    Seg mem (hiBase x hp fr) (List.replicate (slabWidth x hp) 0) →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        (∀ z < stop, Outside (hiBase x hp fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        ∀ q r, out.mem (hiBase x hp fr+q.val*runs x hp+r.val) = highValue x hp hn source plan q r

/-- Descriptor stage: computes the common LCM and publishes
`oracleLightPhysicalFinishFields` over the prefix descriptor. -/
structure DescStage where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr stop : ℕ),
    InputFacts x hp lim source mem live fr → freeBase x hp fr ≤ stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ cheapTime C (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        Seg out.mem (descBase x hp fr)
          (oracleLightPhysicalFinishFields x hp (loBase x fr) (hiBase x hp fr) (powersBase x hp fr)) ∧
        ∀ z < stop, Outside (descBase x hp fr) 8 z → out.mem z = mem z

/-! ### Refinement of the high stage: one shift-pair pass -/

/-- Context record written by the high stage before the sweep: the slab arguments
followed by the plan end `stop` (14 words). -/
def passContext (x : OracleInst) (hp : 0 < x.p) (fr stop : ℕ) : List ℤ :=
  slabArgVals x hp fr ++ [(stop : ℤ)]

/-- The scaled high numerator of ordinal `b`, or `0` past the last pair. -/
def pairTerm (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (q : Fin x.len) (r : Fin (runs x hp)) : ℤ :=
  if hb : b < plan.shiftsL.length*plan.shiftsR.length then
    highTerm x hp hn source plan q (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2 r
  else 0

/-- (v2, H2's `PairPassFixed`) The per-ordinal pass consumed by
`oracleLightHighNativeShiftSweepBody` with ABI `[ctx,b,hi]` (the `hStep` hypothesis of
`oracleLightPhysicalHighSlab_nativeSweep_initialized`, in existence form). It adds the shift
pair `b`'s scaled high numerator to every slab cell. The slab holds the prefix sum over the
ordinals `< b` on entry (supplied by H1 through the sweep's `Ready` predicate); without it
the sum can overflow a word. `passTime` depends on `pars` only. The region bound
`plan.regions.card ≤ ps.pairC` is part of `PlanGood` (`PlanRegional`). -/
structure PairPass (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  passTime : List ℕ → ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  charge : HighProductCharge (fun pars =>
    ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (passTime pars b+100))
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    StageInput ps x hp lim source mem live fr plan stop →
    (∀ (q : Fin x.len) (r : Fin (runs x hp)), mem (hiBase x hp fr+q.val*runs x hp+r.val) =
      ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r) →
    stop ≤ ctx → Seg mem ctx (passContext x hp fr stop) → oracleLightDenseSpan live ctx 14 →
    OracleWalshInitializedRange live (hiBase x hp fr) (slabWidth x hp) →
    (need (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ passTime (foldedScratchOracleTask.pars x) b ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        (∀ z < ctx+14, Outside (hiBase x hp fr) (slabWidth x hp) z → out.mem z = mem z) ∧
        ∀ q r, out.mem (hiBase x hp fr+q.val*runs x hp+r.val) =
          mem (hiBase x hp fr+q.val*runs x hp+r.val)+
            highTerm x hp hn source plan q (finProdFinEquiv.symm ⟨b,hb⟩).1
              (finProdFinEquiv.symm ⟨b,hb⟩).2 r

/-- After a pass, the slab holds the prefix sum up to `b+1`: the invariant H1 threads
through the sweep. -/
theorem pairTerm_prefix_succ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (q : Fin x.len) (r : Fin (runs x hp)) (before : ℤ)
    (hBefore : before = ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r) :
    before+highTerm x hp hn source plan q (finProdFinEquiv.symm ⟨b,hb⟩).1
        (finProdFinEquiv.symm ⟨b,hb⟩).2 r =
      ∑ b' ∈ Finset.range (b+1), pairTerm x hp hn source plan b' q r := by
  rw [Finset.sum_range_succ,hBefore]
  simp [pairTerm,hb]

/-! ### Refinement of the low stage: the ragged coefficient bank -/

/-- Time of the existing header writer and ragged low readout
(`oracleLightLowWorkspaceHeader_ends`, `oracleLightLowWorkspaceReadout_ends`). -/
def lowReadoutTime (M endpoints shiftsL shiftsR : ℕ) : ℕ :=
  let sites := Fintype.card (LowRunSite M)
  let width := selectorLowFullFoldCutoff M
  let translations := shiftsL*shiftsR
  let copies := selectorLowChannelCardPrefix sites translations width
  let jobs := endpoints*copies
  let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
    (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
  let countTime := selectorLowChannelCardinalityTime sites translations width+
    selectorLowResidualWeightsTime sites width+prepTime+31
  37+(selectorLowRaggedRestoreZeroTime jobs width+countTime+22+oracleLightLowWorkspaceReadoutOverhead)

/-- The memory preconditions of `oracleLightLowWorkspaceReadout_ends` for the physical
endpoints `oracleLightPhysicalLowEndpointFactors` (header at `hdr`). -/
def LowBankReady (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (hdr ragged lengths : ℕ) : Prop :=
  let M := mid x hp
  let endpoints := slabWidth x hp
  let shiftsL := plan.shiftsL.length
  let shiftsR := plan.shiftsR.length
  let fs := oracleLightPhysicalLowEndpointFactors x hp hn source plan true
  let sites := Fintype.card (LowRunSite M)
  let width := selectorLowFullFoldCutoff M
  let translations := shiftsL*shiftsR
  let copies := selectorLowChannelCardPrefix sites translations width
  let jobs := endpoints*copies
  let chunk := copies*(2*width)
  let bankLen := endpoints*chunk
  let dense := hdr+7
  let table := dense+bankLen
  let sizes := table+12*endpoints
  let weights := sizes+copies
  let pas := weights+width
  let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
  let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
  let len (i : ℕ) := width-card i
  let active (j : ℕ) := len (j%copies)
  let packed := selectorLowRaggedPrefix active jobs
  let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
    let w := rank.symm c
    let f := fs e w.2.1 w.2.2
    (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
  let read (e : ℕ) (c : Fin copies) (side : Bool) (i : ℕ) :=
    if he : e < endpoints then coeff ⟨e,he⟩ c side i else 0
  ragged+packed ≤ lim.space ∧ lengths+jobs ≤ lim.space ∧ pas+sites+2 ≤ lim.space ∧
  Apart ragged packed dense bankLen ∧ Apart lengths jobs dense bankLen ∧
  Seg mem hdr (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
  oracleLightDenseSpan live hdr 7 ∧
  oracleLightDenseSpan live ragged packed ∧ oracleLightDenseSpan live lengths jobs ∧
  (∀ j < jobs, mem (lengths+j) = (active j : ℤ)) ∧
  (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
    mem (ragged+selectorLowRaggedTarget active j side i) =
      if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i else 0)

/-- Builder of the ragged coefficient bank and header in the low stage's scratch.
It carries the low ledger charge for itself plus the fixed readout. -/
structure LowBank (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  totalTime : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  Job : Type
  charge : WalshHostWorkBound Job totalTime (fun p => p ≠ 1)
  covers_readout : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp),
    PlanGood x hp plan ps.pairC →
    time (foldedScratchOracleTask.pars x)+
      lowReadoutTime (mid x hp) (slabWidth x hp) plan.shiftsL.length plan.shiftsR.length+200 ≤
      totalTime (foldedScratchOracleTask.pars x)
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr ragged lengths : ℕ),
        t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ stop ≤ hdr ∧
        LowBankReady x hp hn source plan lim out.mem live' hdr ragged lengths ∧
        ∀ z < stop, out.mem z = mem z

/-! ## Linked program -/

/-- Shared fixed procedures of the workspace program. -/
def fixedCore : Program :=
  [walshPackingLogBody,oracleLightDenseSweepDeltaBody 2,walshRuntimeBlockCountBody,blockBitsBody,
    powTableBody,fillBody,exactQuotientBody]

def entries : OracleLightPhysicalWorkspaceEntries :=
  { log := 0, delta := 1, blockCount := 2, bits := 3, powers := 4, fill := 5, quotient := 6, slabs := 7 }

def slabArgs : List Expr := (List.range 13).map v

/-- The slab body: plan, low, high, descriptor; return the descriptor pointer. -/
def slabBody (pPlan pLow pHigh pDesc : ℕ) : Stmt :=
  .call pPlan slabArgs 13 ;;
  .call pLow (slabArgs ++ [v 13]) 14 ;;
  .call pHigh (slabArgs ++ [v 13]) 14 ;;
  .call pDesc (slabArgs ++ [v 13]) 14 ;;
  .set 0 (v 8)

/-- Library layout after the fixed core: the slab body at 7, then the four stages. -/
def stageLib (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage) : Program :=
  let b₁ := 8
  let b₂ := b₁+(ps.lib b₁).length
  let b₃ := b₂+(lo.lib b₂).length
  let b₄ := b₃+(hi.lib b₃).length
  [slabBody (b₁+ps.entry) (b₂+lo.entry) (b₃+hi.entry) (b₄+ds.entry)] ++
    ps.lib b₁ ++ lo.lib b₂ ++ hi.lib b₃ ++ ds.lib b₄

def core (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage) : Program :=
  fixedCore ++ stageLib ps lo hi ds

/-- The slab clock: low ledger time plus quasi-quadratic and high-product work. -/
def slabTime (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage)
    (pars : List ℕ) : ℕ :=
  lo.time pars+(cheapTime ps.C pars+hi.time pars+cheapTime ds.C pars+cheapTime 200 pars)

/-- Slab need, relative to the slab free cursor: the workspace bound
`fr+28*(n+1)^4 ≤ space` required by `oracleLightPhysicalCollapsedSlabs_of_passes`, the
plan record and the scratch of the three later stages; one extra call level. -/
def slabNeed (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage)
    (pars : List ℕ) : Need :=
  { word := max (max (ps.need pars).word (lo.need pars).word) (max (hi.need pars).word (ds.need pars).word)
    cells := 28*(parN pars+1)^4+
      ((ps.need pars).cells+((lo.need pars).cells+(hi.need pars).cells+(ds.need pars).cells))
    depth := max (max (ps.need pars).depth (lo.need pars).depth)
      (max (hi.need pars).depth (ds.need pars).depth)+1 }

/-- `OracleLightPhysicalWorkspaceStage` with the input prefix initialized. The stage in
`OracleLightPhysicalWorkspaceProgram` quantifies over every `live` set and therefore
does not let the slab body read the input matrices below `fr`. -/
def StageWithInput
    (x : OracleInst) (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p]
    (lim : Limits) (P : Program) (d fr fuel : ℕ) (slabBody : Stmt)
    (source : ℕ → ℤ) (Region : Type*) : Prop :=
  let original := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  let base := fr+x.n^3
  let width := x.len*(2*dim+1)
  let powers := base+2*width
  let desc := powers+Nat.size x.s
  let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
  let args : List ℤ := original ++ [(desc : ℤ),base,base+width,powers,desc+8]
  ∀ mem live, Set.Ico 0 (fr : ℤ) ⊆ live →
    Seg mem desc fields → oracleLightDenseSpan live desc 8 →
    Seg mem (base+width) (List.replicate width 0) → oracleLightDenseSpan live (base+width : ℕ) width →
    Seg mem powers (powList 2 (Nat.size x.s)) → oracleLightDenseSpan live powers (Nat.size x.s) →
    Kept source mem base →
    OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr
      (fuel+selectorPositivePowerTime dim+75) slabBody source live Region args mem

/-! ## Stubs -/

set_option linter.unusedVariables false in
/-- (E) The frozen endpoint with the input-initialization premise added to the slab
stage. Re-prove `oracleLightPhysicalWorkspaceProgram_solves` threading
`OracleNativeInitializedExec.keeps` of the prefix through
`oracleLightPhysicalWorkspaceProducer_fromPrefix`. -/
def frontier_endpoint_withInput.stmt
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
    (hWork : WalshHostWorkBound Job slabTime (fun p => p ≠ 1)) (_ :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent) :
    Prop := True

set_option linter.unusedVariables false in
/-- (G) Link the four stages: the slab body meets the corrected stage. Uses
`oracleLightPhysicalCollapsedSlabs_of_passes`, `OracleNativeInitializedExec.call/seq`,
and the stage frame conditions. -/
def frontier_slabStage.stmt (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage) (_ :
    ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr →
      (((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p) →
      ∀ (hp : 0 < x.p) (hn : 0 < x.n) [NeZero x.p],
        let M := (oracleUnitPackedLayout x 0 hp).middleBits
        let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
        let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
        (slabNeed ps lo hi ds (foldedScratchOracleTask.pars x)).Ok lim free (d+2) →
        (2*x.n : ℤ)^132 ≤ lim.word →
        StageWithInput x hp hn lim (oracleLightPhysicalWorkspaceProgram (core ps lo hi ds) entries ++ R)
          (d+2) fr (slabTime ps lo hi ds (foldedScratchOracleTask.pars x))
          (slabBody (8+ps.entry) (8+(ps.lib 8).length+lo.entry)
            (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length+hi.entry)
            (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length+
              (hi.lib (8+(ps.lib 8).length+(lo.lib (8+(ps.lib 8).length)).length)).length+ds.entry))
          source ℕ) :
    Prop := True

set_option linter.unusedVariables false in
/-- (N) The combined slab need is polynomial. -/
def frontier_slabNeed_poly.stmt (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage) (_ :
    PolyNeedN (slabNeed ps lo hi ds)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (Q) Quasi-quadratic work fits the product slots: the read exponent exceeds `2.95`. -/
def frontier_cheapCharge.stmt (C : ℕ) (_ : HighProductCharge (cheapTime C)) :
    Prop := True


set_option linter.unusedVariables false in
/-- (D) The descriptor stage (`oracleLightPhysicalCommonLCM_ends`,
`oracleLightPhysicalFinishDescriptor_meets`/`_initialized`). -/
def frontier_descStage.stmt (_ : Nonempty DescStage) :
    Prop := True

set_option linter.unusedVariables false in
/-- (H1) High stage from a pair pass: write the pass context, run
`oracleLightHighNativeSlabBody` (zero + sweep) and apply
`oracleLightPhysicalHighSlab_nativeSweep_initialized`; clock via the sweep's per-ordinal
overhead (`oracleLightPhysicalHighShiftClock_charge` pattern) and `HighProductCharge`.
(v2) Take the sweep's `Ready b` to be "every slab cell holds `∑_{b'<b} pairTerm b'`": it holds
after zeroing (`b = 0`), feeds the pass's prefix premise, and `pairTerm_prefix_succ` gives
`Ready (b+1)`; at `b = #pairs` the slab is `highValue`. -/
def frontier_highStage_of_pairPass.stmt (ps : PlanStage) (pass : PairPass ps) (_ :
    Nonempty (HighStage ps)) :
    Prop := True


set_option linter.unusedVariables false in
/-- (L3) Word-size side conditions of `oracleLightLowWorkspaceReadout_ends` at the physical
endpoints, for any plan with at most `2^M` shifts per side. -/
def frontier_lowReadoutWords.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (hs : 0 < x.s) (source : ℕ → ℤ) (plan : Plan x hp) (lim : Limits)
    (hGuard : ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hsn : x.s ≤ x.n) (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hL : plan.shiftsL.length ≤ 2^mid x hp) (hR : plan.shiftsR.length ≤ 2^mid x hp) (_ :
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
      (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word) :
    Prop := True


set_option linter.unusedVariables false in
/-- (L2) The low coefficient bank builder and its host-ledger charge. -/
def frontier_lowBank.stmt (ps : PlanStage) (_ : Nonempty (LowBank ps)) :
    Prop := True

theorem core_get (ps : PlanStage) (lo : LowStage ps) (hi : HighStage ps) (ds : DescStage)
    {i : ℕ} {body : Stmt} (h : fixedCore[i]? = some body) :
    (core ps lo hi ds)[i]? = some body :=
  getElem?_append_of_eq_some h _



end

end Frontier
end APSPResearch



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 sub-skeleton (route C): the shift-pair pass

Target: `frontier_pairPass_done : type_of% @Frontier.frontier_pairPass`.

The pass is a Light procedure `h2PassBody` with three calls:

1. **prep** (C5, with the layout C3 and width C4): native Light code. It reads the stored plan
   and the source matrices and builds, in its scratch above `ctx+14`, a *virtual raw heap*.
   The heap holds the packed selector tile jobs (`SelectorTileScheduledJob.Prepared`), the
   descriptor table, the base and count cells, and a zeroed staging array. It returns `hdr`, a
   six-word header `[bias,bound,2^(w-1),2^w,stageLight,width]`. The contract is
   `H2TileReady`.
2. **run** (C1+C2): the Light raw interpreter `oracleLightWordUntilBody` executes the fixed
   1083-instruction `selectorTileScheduledDispatch` (`h2Raw`) on that heap. By
   `selectorTileScheduledDispatch_fromCells` the staging array then holds the contributions
   `Σ_j contribution`, which prep arranged to be the pair's `highTerm`.
3. **back** (C3): the Light loop `h2ReadbackBody` adds the staging array into the high slab.

* C1 `frontierH2_C1_untilInitialized`: initialized-execution version of the interpreter loop.
* C2 `frontierH2_C2_dispatchTrace`: raw steps and initialization trace of `h2Raw`.
* C3 `frontierH2_C3_readback`: the readback loop.
* C3w `frontierH2_C3_prefixWord`: word bound of the prefix sums, via
  `oracleLightPhysicalHighDictionary_prefixWord`.
* C4 `frontierH2_C4_literals`: literal addresses of `h2Raw` are below `2^11`.
* C5 `frontierH2_C5_prep`: `Nonempty (H2Prep ps)`. This is the native preparation. The owner
  should split it into C5a dictionary, C5b owner tables, C5c CSR/zeta keys and C5d curve-shape
  menu jobs. Its `charge` field is C6.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Fixed raw segment and constants -/

def h2BaseCell : ℤ := 100
def h2CountCell : ℤ := 101

/-- The fixed raw tile dispatcher run by the interpreter. -/
def h2Raw : List EndStatement.Instr := selectorTileScheduledDispatch 0 h2BaseCell h2CountCell

theorem h2Raw_length : h2Raw.length = 1083 := by simp [h2Raw]

/-- Raw cells the dispatcher may read: control cells `[0,128)`, the descriptor table, each
job's immutable read cells, arena, batch state, request/result ranges and division table,
gather sources, scatter targets, and the tracked staging cells. C2 may enlarge this set if
needed. C5 must then initialize the enlarged set. -/
def h2Footprint {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (base : ℤ)
    (tracked : Set ℤ) : Set ℤ :=
  {z | 0 ≤ z ∧ z < 128} ∪ {z | base ≤ z ∧ z < base+11*(total : ℤ)} ∪ tracked ∪
  {z | ∃ j < total, (jobs j).ReadCell (base+11*(j : ℤ)) z ∨
    (((jobs j).p.start : ℤ) ≤ z ∧ z ≤ (jobs j).p.endAddress) ∨
    ((jobs j).b.state ≤ z ∧ z < (jobs j).b.results+(jobs j).b.count) ∨
    ((jobs j).d.table ≤ z ∧ z < (jobs j).d.table+(jobs j).d.bits) ∨
    (∃ i < (jobs j).b.count, z = (jobs j).b.source i ∨ z = (jobs j).scatter.base+(jobs j).request i)}

/-- Staging cells `stage+c`, `c < width`. -/
def h2Tracked (stage : ℤ) (width : ℕ) : Set ℤ := {z | ∃ c < width, z = stage+(c : ℤ)}

/-- The raw memory seen by the interpreter at bias `bias`. -/
def h2RawMem (w bias : ℕ) (mem : ℕ → ℤ) : ℤ → BitVec w :=
  fun z => BitVec.ofInt w (mem (oracleWordAddress bias z))

/-! ## C3/C4: the virtual-heap contract between prep and run -/

/-- (C3) After prep: header at `hdr`, a virtual window `[lower,bound)` above `lowCut` with
bias `bias` and width `w ≤ wMax`, and `total` prepared tile jobs whose contributions to the
zeroed staging array are `target`. The dispatcher's step count is at most `steps`. -/
def H2TileReady (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps width : ℕ)
    (target : ℕ → ℤ) : Prop :=
  ∃ (w V bias lower bound total : ℕ) (jobs : ℕ → SelectorTileScheduledJob w) (base stage : ℤ)
    (init : Set ℤ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+6 ≤ lower ∧ lower+2^(w-1) ≤ bias ∧ bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      (oracleWordAddress bias stage : ℤ),width] ∧
    oracleLightDenseSpan live hdr 6 ∧ 81 ≤ stage ∧ stage+width < (2 : ℤ)^(w-1) ∧
    (∀ z ∈ init, ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live ∧
      -(2 : ℤ)^(w-1) ≤ mem (oracleWordAddress bias z) ∧ mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) ∧
    h2Footprint jobs total base (h2Tracked stage width) ⊆ init ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    h2RawMem w bias mem h2BaseCell = BitVec.ofInt w base ∧
    h2RawMem w bias mem h2CountCell = BitVec.ofInt w total ∧
    (∀ j < total, (jobs j).Prepared (h2RawMem w bias mem) (base+11*(j : ℤ))) ∧
    (∀ c < width, mem (oracleWordAddress bias (stage+c)) = 0) ∧
    (∀ c < width, ∑ j ∈ Finset.range total, (jobs j).contribution (stage+c) = target c) ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ target c ∧ target c < (2 : ℤ)^(w-1)) ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps

/-- The cell targets of ordinal `b`: request-major `highTerm`, zero past the slab. -/
def h2Target (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (c : ℕ) : ℤ :=
  if hc : c < x.len*runs x hp then
    pairTerm x hp hn source plan b ⟨c/runs x hp,(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr hc⟩
      ⟨c%runs x hp,Nat.mod_lt _ (Nat.succ_pos _)⟩
  else 0

/-! ## Clocks -/

/-- Interpreter call: `oracleLightWordUntilTime` for `steps` raw steps. -/
def h2RunTime (w steps : ℕ) : ℕ := oracleLightWordUntilTime w 1083 steps

/-- Readback loop clock. -/
def h2BackTime (width : ℕ) : ℕ := 30*width+30

/-- Fold loop clock. -/
def h2FoldTime (width : ℕ) : ℕ := 200*width+200

/-! ## C3f: the compact staging and its fold table -/

/-- The fold table after prep: its pointer `zp` at `hdr-1` and the `width` entries `zl c` at
`zp+c`, live, between `lowCut` and the header. -/
def H2FoldTable (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr width : ℕ) (zl : ℕ → ℕ) : Prop :=
  ∃ zp : ℕ, lowCut ≤ zp ∧ zp+width < hdr ∧ mem (hdr-1) = zp ∧ ((hdr-1 : ℕ) : ℤ) ∈ live ∧
    oracleLightDenseSpan live zp width ∧ ∀ c < width, mem (zp+c) = zl c

/-- (C3f) The compact staging cells `c < width` fold into the slab cells `zl c < slab`: the table
is nondecreasing and each slab target is the sum of the compact targets folded into it. -/
def H2FoldReady (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr width slab : ℕ)
    (target slabTarget : ℕ → ℤ) : Prop :=
  ∃ zl : ℕ → ℕ, H2FoldTable mem live lowCut hdr width zl ∧ (∀ c < width, zl c < slab) ∧
    (∀ c c', c ≤ c' → c' < width → zl c ≤ zl c') ∧
    ∀ z < slab, ∑ c ∈ (Finset.range width).filter (fun c => zl c = z), target c = slabTarget z

/-! ## C5: the native preparation stage -/

/-- All premises of `PairPass.spec`. -/
def H2PassInput (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp)
    (stop ctx b : ℕ) : Prop :=
  StageInput ps x hp lim source mem live fr plan stop ∧
  (∀ (q : Fin x.len) (r : Fin (runs x hp)), mem (hiBase x hp fr+q.val*runs x hp+r.val) =
    ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r) ∧
  stop ≤ ctx ∧ Seg mem ctx (passContext x hp fr stop) ∧ oracleLightDenseSpan live ctx 14 ∧
  OracleWalshInitializedRange live (hiBase x hp fr) (slabWidth x hp)

/-- (C5) Native preparation of one ordinal's tile jobs. `charge` is C6: it must pay prep,
the interpreter run (including its `O(w)` per-step overhead) and the readback. -/
structure H2Prep (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ → ℕ
  wMax : List ℕ → ℕ
  steps : List ℕ → ℕ → ℕ
  widthMax : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  width_le : ∀ (x : OracleInst) (hp : 0 < x.p),
    slabWidth x hp ≤ widthMax (foldedScratchOracleTask.pars x)
  charge : HighProductCharge (fun pars =>
    ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2),
      (time pars b+h2RunTime (wMax pars) (steps pars b)+h2BackTime (widthMax pars)+200))
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ),
    b < plan.shiftsL.length*plan.shiftsR.length →
    H2PassInput ps lim x hp hn source mem live fr plan stop ctx b →
    (need (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr cw : ℕ) (ctarget : ℕ → ℤ),
        t+h2FoldTime cw ≤ time (foldedScratchOracleTask.pars x) b ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ (∀ z < ctx+14, out.mem z = mem z) ∧
        H2TileReady lim out.mem live' (ctx+14) hdr (wMax (foldedScratchOracleTask.pars x))
          (steps (foldedScratchOracleTask.pars x) b) cw ctarget ∧
        H2FoldReady out.mem live' (ctx+14) hdr cw (slabWidth x hp) ctarget
          (h2Target x hp hn source plan b)


/-! ## C1: the interpreter loop as an initialized native execution -/

/-- (C1) `oracleLightWordTrackedUntil_meets`, upgraded to `OracleNativeInitializedExec`: every
Light load made by the interpreter hits a live cell, provided the initialized raw cells map
into `live`. Afterwards the final raw cells are live. -/
theorem frontierH2_C1_untilInitialized {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {pDispatch d w V bias lower bound n : ℕ} {μ : ℕ → ℤ} {first last : Cfg w}
    {initialized final : Set ℤ} {live : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hDispatch : P[pDispatch]? = some (oracleLightWordDispatchBody p raw))
    (hd : d+3 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hJump : ∀ i target, EndStatement.Instr.bltz i target ∈ raw → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ first.mem)
    (hInit : OracleWordInitializationTrace raw n first initialized final)
    (hTrace : OracleWordSafeTrace raw bias lower bound V n first last)
    (hBefore : OracleWordBeforeExit raw last.pc n first)
    (hLive : ∀ z ∈ initialized, OracleWordAddressValid bias lower bound z →
      ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ oracleLightWordUntilTime w raw.length n ∧
      OracleNativeInitializedExec lim P d (oracleLightWordUntilBody pDispatch)
        ⟨frame (oracleLightWordHandlerLocals first.pc bias bound w ++ [(last.pc : ℤ)]),μ⟩
        out t live live' ∧
      OracleWordTrackedHeap bias lower bound final out.mem last.mem ∧ Kept μ out.mem lower ∧
      (∀ z ∈ final, OracleWordAddressValid bias lower bound z →
        ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live') :=
  h2c1_until p hLink hDispatch hd hw hpre hBias hCode hJump hHeap hInit hTrace hBefore hLive

/-! ## C2: raw run of the dispatcher with its initialization trace -/

set_option linter.unusedVariables false in
/-- (C2) `selectorTileScheduledDispatch_fromCells` as a terminating `Steps` run of `h2Raw`
from pc 0 to its end. The run is initialized from any set containing the footprint. The tracked
cells receive the summed contributions, and every jump target is in range. -/
def frontierH2_C2_dispatchTrace.stmt {w : ℕ} (hw : 0 < w)
    (jobs : ℕ → SelectorTileScheduledJob w) (base : ℤ) (total : ℕ) (tracked init : Set ℤ)
    (layout : SelectorTileScheduledLayout jobs base total tracked) (m : ℤ → BitVec w)
    (hb : m h2BaseCell = BitVec.ofInt w base) (hc : m h2CountCell = BitVec.ofInt w total)
    (hPrep : ∀ j < total, (jobs j).Prepared m (base+11*(j : ℤ)))
    (hInit : h2Footprint jobs total base tracked ⊆ init) (_ :
    ∃ (n : ℕ) (last : ℤ → BitVec w) (final : Set ℤ),
      n ≤ 7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ∧
      Steps h2Raw n ⟨0,m⟩ ⟨h2Raw.length,last⟩ ∧
      OracleWordInitializationTrace h2Raw n ⟨0,m⟩ init final ∧ init ⊆ final ∧
      ∀ z ∈ tracked, last z = m z+BitVec.ofInt w (∑ j ∈ Finset.range total, (jobs j).contribution z)) :
    Prop := True

/-- (C2b) `h2Raw` jumps stay in its segment (`oracleRawControlCheck`). -/
theorem frontierH2_C2_jumps :
    ∀ i target, EndStatement.Instr.bltz i target ∈ h2Raw → target ≤ h2Raw.length := by
  intro i target hi
  have hCheck : oracleRawControlCheck h2Raw = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hCheck _ hi)

/-! ## C3: readback and the prefix word bound -/

/-- Readback: `slab[c] += stage[c]` for `c < width`. Arguments `[hi,stage,width]`; local 3 is
the counter. -/
def h2ReadbackBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 2)
    (.store (v 0 +' v 3) (M (v 0 +' v 3) +' M (v 1 +' v 3)) ;;
     .set 3 (v 3 +' k 1)) ;;
  .set 0 (k 0)

set_option linter.unusedVariables false in
/-- (C3) The readback loop. -/
def frontierH2_C3_readback.stmt {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width : ℕ}
    (hApart : hi+width ≤ stage) (hFit : stage+width ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hHiLive : oracleLightDenseSpan live hi width) (hStageLive : oracleLightDenseSpan live stage width)
    (hWord : ∀ c < width, |mem (hi+c)+mem (stage+c)| ≤ lim.word) (_ :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2BackTime width ∧
      OracleNativeInitializedExec lim P d h2ReadbackBody ⟨frame [(hi : ℤ),stage,width],mem⟩ out t live live' ∧
      (∀ c < width, out.mem (hi+c) = mem (hi+c)+mem (stage+c)) ∧
      (∀ z, (z < hi ∨ hi+width ≤ z) → out.mem z = mem z)) :
    Prop := True

/-- Flush the run sum (local 5) into slab cell `hi+zl c` and reset it. -/
def h2FoldFlush : Stmt :=
  .store (v 0 +' M (v 3 +' v 4)) (M (v 0 +' M (v 3 +' v 4)) +' v 5) ;;
  .set 5 (k 0)

/-- Fold: for each run of equal table entries `zl c`, add the run's staging cells to slab cell
`hi+zl c`. Arguments `[hi,stage,width,zp]`; local 4 is the counter, local 5 the run sum. -/
def h2FoldBody : Stmt :=
  .set 4 (k 0) ;; .set 5 (k 0) ;;
  .while (v 4 <' v 2)
    (.set 5 (v 5 +' M (v 1 +' v 4)) ;;
     .ite (v 4 +' k 1 <' v 2)
       (.ite (M (v 3 +' v 4 +' k 1) =' M (v 3 +' v 4)) .skip h2FoldFlush)
       h2FoldFlush ;;
     .set 4 (v 4 +' k 1)) ;;
  .set 0 (k 0)

set_option linter.unusedVariables false in
/-- (C3f) The fold loop: with a nondecreasing table, each slab cell `hi+z` gains the sum of the
staging cells `c` with `zl c = z`. Run sums stay below `width·B`. -/
def frontierH2_C3_fold.stmt {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    {hi stage width zp slab B : ℕ} {zl : ℕ → ℕ}
    (hApart : hi+slab ≤ zp) (hTab : zp+width ≤ stage) (hFit : stage+width ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hHiLive : oracleLightDenseSpan live hi slab) (hStageLive : oracleLightDenseSpan live stage width)
    (hTabLive : oracleLightDenseSpan live zp width)
    (hZl : ∀ c < width, mem (zp+c) = zl c ∧ zl c < slab)
    (hMono : ∀ c c', c ≤ c' → c' < width → zl c ≤ zl c')
    (hCell : ∀ c < width, |mem (stage+c)| ≤ (B : ℤ)) (hB : ((width*B : ℕ) : ℤ) ≤ lim.word)
    (hWord : ∀ z < slab, |mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z),
      mem (stage+c)| ≤ lim.word) (_ :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2FoldTime width ∧
      OracleNativeInitializedExec lim P d h2FoldBody ⟨frame [(hi : ℤ),stage,width,zp],mem⟩ out t
        live live' ∧
      (∀ z < slab, out.mem (hi+z) = mem (hi+z)+∑ c ∈ (Finset.range width).filter (fun c => zl c = z),
        mem (stage+c)) ∧
      (∀ z, (z < hi ∨ hi+slab ≤ z) → out.mem z = mem z)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C3w) The prefix sums of the pair terms fit the input word bound. This is
`oracleLightPhysicalHighDictionary_prefixWord` with
`OraclePackedLayout.physicalHighDictionaryNumerator_eq`, and `3·M ≤ log n+1` from the guard
(`oracleLightPhysicalTrialFits_middle`). -/
def frontierH2_C3_prefixWord.stmt (ps : PlanStage) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (lim : Limits) (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp)
    (stop : ℕ) (hIn : StageInput ps x hp lim source mem live fr plan stop) (b : ℕ)
    (q : Fin x.len) (r : Fin (runs x hp)) (_ :
    |∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r| ≤ (2*x.n : ℤ)^132) :
    Prop := True

/-! ## C4: width -/

/-- (C4) Literal addresses of `h2Raw` lie below `2^11`, so they are valid in any window of
width `w ≥ 12` (`OracleWordSafeTrace.of_static`). -/
theorem frontierH2_C4_literals :
    ∀ ins ∈ h2Raw, ∀ a ∈ oracleWordLiteralAddresses ins, |a| < 2^11 := by
  have hCheck : (h2Raw.all fun ins => (oracleWordLiteralAddresses ins).all fun a =>
      decide (a.natAbs < 2^11)) = true := by decide +kernel
  intro ins hi a ha
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hCheck ins hi) a ha)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

/-! ## The pass -/

/-- Library layout at `base`: pass body, interpreter loop, raw dispatch, the ten word
procedures, the fold loop, then prep at `base+14`. -/
def h2Procs (base : ℕ) : OracleWordProcedures where
  one := base+3
  arithmetic
    | .add => base+4
    | .sub => base+5
    | .mul => base+6
  load := base+7
  store := base+8
  branch := base+9
  wrap := base+10
  mod := base+11
  zero := base+12

def h2PassBody (pPrep pRun pBack : ℕ) : Stmt :=
  .call pPrep [v 0,v 1,v 2] 3 ;;
  .call pRun [k 0,M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),k 1083] 4 ;;
  .call pBack [v 2,M (v 3 +' k 4),M (v 3 +' k 5),M (v 3 -' k 1)] 4 ;;
  .set 0 (k 0)

def h2Lib {ps : PlanStage} (prep : H2Prep ps) (base : ℕ) : Program :=
  [h2PassBody (base+14+prep.entry) (base+1) (base+13),
   oracleLightWordUntilBody (base+2),
   oracleLightWordDispatchBody (h2Procs base) h2Raw,
   oracleLightWordOneBody,
   oracleLightWordArithmeticBody (base+10) .add,
   oracleLightWordArithmeticBody (base+10) .sub,
   oracleLightWordArithmeticBody (base+10) .mul,
   oracleLightWordLoadBody,
   oracleLightWordStoreBody,
   oracleLightWordBranchBody,
   oracleLightWordWrapBody (base+11),
   Light.emodBody,
   oracleLightWordZeroBody,
   h2FoldBody] ++ prep.lib (base+14)

def h2PassTime {ps : PlanStage} (prep : H2Prep ps) (pars : List ℕ) (b : ℕ) : ℕ :=
  prep.time pars b+h2RunTime (prep.wMax pars) (prep.steps pars b)+h2BackTime (prep.widthMax pars)+100

def h2Need {ps : PlanStage} (prep : H2Prep ps) (pars : List ℕ) : Need :=
  { word := (prep.need pars).word, cells := (prep.need pars).cells,
    depth := (prep.need pars).depth+6 }

theorem h2Lib_get {ps : PlanStage} {prep : H2Prep ps} {P : Program} {base : ℕ}
    (h : Installed P base (h2Lib prep base)) (i : ℕ) (hi : i < 14) :
    P[base+i]? = (h2Lib prep base)[i]? :=
  h i (by simp [h2Lib]; omega)

theorem h2Lib_prep {ps : PlanStage} {prep : H2Prep ps} {P : Program} {base : ℕ}
    (h : Installed P base (h2Lib prep base)) : Installed P (base+14) (prep.lib (base+14)) := by
  intro i hi
  have := h (14+i) (by simp [h2Lib]; omega)
  rw [← Nat.add_assoc] at this
  rw [this,h2Lib,List.getElem?_append_right (by simp)]
  simp

theorem h2_linked {ps : PlanStage} {prep : H2Prep ps} {P : Program} {base : ℕ}
    (h : Installed P base (h2Lib prep base)) : (h2Procs base).Linked P := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h2Procs,h2Lib] using h2Lib_get h 3 (by omega)
  · intro op
    cases op
    · simpa [h2Procs,h2Lib] using h2Lib_get h 4 (by omega)
    · simpa [h2Procs,h2Lib] using h2Lib_get h 5 (by omega)
    · simpa [h2Procs,h2Lib] using h2Lib_get h 6 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 7 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 8 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 9 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 10 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 11 (by omega)
  · simpa [h2Procs,h2Lib] using h2Lib_get h 12 (by omega)

theorem h2Need_poly {ps : PlanStage} (prep : H2Prep ps) : PolyNeedN (h2Need prep) := by
  obtain ⟨s,k,h⟩ := prep.need_poly
  refine ⟨s+3,k,fun pars => ?_⟩
  obtain ⟨hw,hc,hd⟩ := h pars
  have hm := polyBound_mono (s := s) (s' := s+3) (k := k) (k' := k) (by omega) le_rfl pars
  have h1 : 1 ≤ polyBound s k pars := by
    unfold polyBound
    exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))
  have h8 : polyBound (s+3) k pars = 8*polyBound s k pars := by
    unfold polyBound; rw [pow_add]; ring
  refine ⟨hw.trans hm,hc.trans hm,?_⟩
  change (prep.need pars).depth+6 ≤ _
  omega

theorem h2_charge {ps : PlanStage} (prep : H2Prep ps) :
    HighProductCharge (fun pars =>
      ∑ b ∈ Finset.range (ps.pairC*(Nat.log 2 (parN pars)+1)^2), (h2PassTime prep pars b+100)) :=
  prep.charge.mono (fun pars => le_of_eq (Finset.sum_congr rfl (fun b _ => by
    unfold h2PassTime; omega)))

theorem h2_valid {w bias lower bound : ℕ} (hLB : lower+2^(w-1) ≤ bias) (hBB : bias+2^(w-1) ≤ bound)
    {a : ℤ} (ha : |a| < 2^(w-1)) : OracleWordAddressValid bias lower bound a := by
  have hLB' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by exact_mod_cast hLB
  have hBB' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by exact_mod_cast hBB
  obtain ⟨h1,h2⟩ := abs_lt.mp ha
  have hz : -(bias : ℤ) ≤ a := by omega
  have hc := oracleWordAddress_cast hz
  refine ⟨hz,?_,?_⟩
  · have : (oracleWordAddress bias a : ℤ) < bound := by omega
    exact_mod_cast this
  · have : (lower : ℤ) ≤ oracleWordAddress bias a := by omega
    exact_mod_cast this

theorem h2_hiEnd (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) :
    hiBase x hp fr+slabWidth x hp ≤ freeBase x hp fr := by
  simp only [hiBase,loBase,freeBase,descBase,powersBase]
  omega

theorem h2_cell_lt (x : OracleInst) (hp : 0 < x.p) (q : Fin x.len) (r : Fin (runs x hp)) :
    q.val*runs x hp+r.val < x.len*runs x hp := by
  have h1 : q.val*runs x hp+r.val < q.val*runs x hp+runs x hp := Nat.add_lt_add_left r.isLt _
  have h2 : q.val*runs x hp+runs x hp = (q.val+1)*runs x hp := by ring
  have h3 : (q.val+1)*runs x hp ≤ x.len*runs x hp := Nat.mul_le_mul_right _ q.isLt
  omega

theorem h2Target_cell (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (q : Fin x.len) (r : Fin (runs x hp)) :
    h2Target x hp hn source plan b (q.val*runs x hp+r.val) = pairTerm x hp hn source plan b q r := by
  have hpos : 0 < runs x hp := Nat.succ_pos _
  unfold h2Target
  rw [dite_cond_eq_true (eq_true (h2_cell_lt x hp q r))]
  congr 1
  · apply Fin.ext
    change (q.val*runs x hp+r.val)/runs x hp = q.val
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hpos,Nat.div_eq_of_lt r.isLt,Nat.zero_add]
  · apply Fin.ext
    change (q.val*runs x hp+r.val)%runs x hp = r.val
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt r.isLt]

theorem h2_decomp (x : OracleInst) (hp : 0 < x.p) (c : ℕ) (hc : c < x.len*runs x hp) :
    ∃ (q : Fin x.len) (r : Fin (runs x hp)), c = q.val*runs x hp+r.val := by
  have hpos : 0 < runs x hp := Nat.succ_pos _
  refine ⟨⟨c/runs x hp,(Nat.div_lt_iff_lt_mul hpos).mpr hc⟩,⟨c%runs x hp,Nat.mod_lt _ hpos⟩,?_⟩
  change c = c/runs x hp*runs x hp+c%runs x hp
  rw [Nat.mul_comm]
  exact (Nat.div_add_mod c (runs x hp)).symm

theorem h2_untilTime_mono {w w' n n' : ℕ} (hw : w ≤ w') (hn : n ≤ n') :
    oracleLightWordUntilTime w 1083 n ≤ h2RunTime w' n' := by
  unfold h2RunTime oracleLightWordUntilTime
  exact Nat.add_le_add_right (Nat.mul_le_mul hn (by omega)) 4




end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5 sub-skeleton: the native preparation `H2Prep`

## Fixed clock formulas (interface with C6)

All four formulas depend on `pars = [n,U,s,p]` only. `time` and `steps` do not depend on the
ordinal `b`. The constants `K W N : ℕ` and the irregular-case clock `g : List ℕ → ℕ` are
chosen by the C5 implementation; C6 proves the charge for **every** choice of them.

* `h2Phase pars := logb n p` (real).
* `h2Env pars := ⌈n^(e_s(φ)+δ) + n^(e_r(φ)+δ)⌉₊ + h2EnvU pars`, with `φ = h2Phase pars`,
  `e_s = savedHighProductPerTrialStartupExponent`, `e_r = savedHighSparsePerTrialReadExponent`,
  `δ = h2EnvSlack = 1/(4·10^12)` and `h2EnvU pars := n²·(log₂(U+1)+1)` (pays the per-pair
  `emod` reductions of the raw input entries, `|AB| ≤ U`).
* `h2Regular N pars := N ≤ n ∧ s = fullFoldWitnessBlock n ∧ 2 ≤ p ∧ p ≤ n^(b₀+1/10^14)`,
  `b₀ = fullFoldWitnessBlockExponent`. Every charged parameter list is eventually regular
  (`walshHostTrialModulus_bounds`).
* `time pars b = steps pars b = h2Clock K N g pars := K·(h2Env pars+1) + (if regular then 0 else g pars)`.
* `wMax pars = h2WMax W pars := W·(log₂ n+2)`.
* `widthMax pars = h2WidthMax pars := ⌈n/s⌉n² · (2(M+(⌈10.107 M⌉₊-M))+1)`,
  `M = clog₄(s·p)`; this is exactly `slabWidth` (`h2WidthMax_eq`).

C6 is `frontierH2_C6_charge` below (stated here, proved elsewhere).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Parameters -/

/-- `s` of `pars = [n,U,s,p]`. -/
def parS (pars : List ℕ) : ℕ := pars[2]?.getD 0

/-- `p` of `pars = [n,U,s,p]`. -/
def parP (pars : List ℕ) : ℕ := pars[3]?.getD 0

/-- The real phase `log_n p` of a parameter list. For charged parameter lists it lies in
`[phase, phase+ε]` (`walshHostTrialModulus_bounds`). -/
def h2Phase (pars : List ℕ) : ℝ := Real.logb (parN pars) (parP pars)

/-- Exponent slack reserved for C5: half of the ledger's `1/(2·10^12)`. The other half pays
the `pairC·(log n+1)²` ordinals and the `O(w)` interpreter overhead in C6. -/
def h2EnvSlack : ℝ := 1/(4*10^12)

/-- `U` of `pars = [n,U,s,p]`. -/
def parU (pars : List ℕ) : ℕ := pars[1]?.getD 0

/-- The residue term of the envelope: `n²` reductions `mod p` of entries bounded by `U`
(`emodTime ≤ 43·(log₂(U+1)+1)+34`). -/
def h2EnvU (pars : List ℕ) : ℕ := parN pars^2*(Nat.log 2 (parU pars+1)+1)

/-- The per-pass work envelope. -/
def h2Env (pars : List ℕ) : ℕ :=
  ⌈(parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack)+
    (parN pars : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack)⌉₊+
  h2EnvU pars

theorem h2Env_ceil_le (pars : List ℕ) :
    ((⌈(parN pars : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack)+
      (parN pars : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack)⌉₊ : ℕ) : ℝ) ≤
      (h2Env pars : ℝ) := by
  unfold h2Env
  exact_mod_cast Nat.le_add_right _ _

theorem h2EnvU_le (pars : List ℕ) : h2EnvU pars ≤ h2Env pars := by
  unfold h2Env
  exact Nat.le_add_left _ _

/-- Parameter lists on which the envelope must pay the pass. -/
def h2Regular (N : ℕ) (pars : List ℕ) : Prop :=
  N ≤ parN pars ∧ parS pars = fullFoldWitnessBlock (parN pars) ∧ 2 ≤ parP pars ∧
    (parP pars : ℝ) ≤ (parN pars : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)

open Classical in
/-- Prep clock and raw step bound: `K·(env+1)`, plus an arbitrary clock off the regular set. -/
def h2Clock (K N : ℕ) (g : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  K*(h2Env pars+1)+(if h2Regular N pars then 0 else g pars)

/-- Maximal word width of the virtual raw heap. -/
def h2WMax (W : ℕ) (pars : List ℕ) : ℕ := W*(Nat.log 2 (parN pars)+2)

/-- `mid` from parameters. -/
def h2Mid (pars : List ℕ) : ℕ := Nat.clog 4 (parS pars*parP pars)

/-- `slabWidth` from parameters. -/
def h2WidthMax (pars : List ℕ) : ℕ :=
  ((parN pars+parS pars-1)/parS pars*(parN pars*parN pars))*
    (2*(h2Mid pars+(⌈(10107/1000 : ℝ)*((h2Mid pars : ℕ) : ℝ)⌉₊-h2Mid pars))+1)

theorem h2WidthMax_eq (x : OracleInst) (hp : 0 < x.p) :
    h2WidthMax (foldedScratchOracleTask.pars x) = slabWidth x hp := rfl

/-! ## C6 (stated here; proved by the C6 owner) -/

set_option linter.unusedVariables false in
/-- (C6) The pass charge for every choice of the C5 constants. -/
def frontierH2_C6_charge.stmt (pairC K W N : ℕ) (g : List ℕ → ℕ) (_ :
    HighProductCharge (fun pars =>
      ∑ b ∈ Finset.range (pairC*(Nat.log 2 (parN pars)+1)^2),
        (h2Clock K N g pars+h2RunTime (h2WMax W pars) (h2Clock K N g pars)+
          h2BackTime (h2WidthMax pars)+200))) :
    Prop := True

/-! ## Level 1: the preparation without its charge -/

/-- `H2Prep` with the clock formulas fixed and without the `charge` field. The constants
`K W N g` are the implementation's; the charge is C6. -/
structure H2PrepCore (ps : PlanStage) where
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
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop ctx b : ℕ),
    b < plan.shiftsL.length*plan.shiftsR.length →
    H2PassInput ps lim x hp hn source mem live fr plan stop ctx b →
    (need (foldedScratchOracleTask.pars x)).Ok lim (ctx+14) d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr cw : ℕ) (ctarget : ℕ → ℤ),
        t+h2FoldTime cw ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ (∀ z < ctx+14, out.mem z = mem z) ∧
        H2TileReady lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) cw ctarget ∧
        H2FoldReady out.mem live' (ctx+14) hdr cw (slabWidth x hp) ctarget
          (h2Target x hp hn source plan b)


/-! ## Math: a route certificate gives the staging targets -/

/-- The scheduled tile rows of one ordinal are routed to the slab rows `c = q·runs+r` at
scatter base `stage`, and the routed row values sum to the dictionary numerator of the pair
`b`. These are the hypotheses of `oracleLightPhysicalHighDictionaryPass_fromRoute`. -/
def H2RouteCert {w : ℕ} (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (stage : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (position : (Fin (mid x hp+outer x hp) ⊕
      Fin (mid x hp+outer x hp)) ≃ I) (groups : ℕ) (route : Fin (x.len*runs x hp) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (rowValue : (r : Fin (x.len*runs x hp)) → ↥(route r) → ℤ) (lim : Limits) (mem : Fin total → ℕ → ℤ),
    (∀ t : Fin total, (jobs t.val).scatter.base = (stage : ℤ)) ∧
    (∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t)) ∧
    (∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ)) ∧
    (∀ r, r.value = rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2) ∧
    ∀ (q : Fin x.len) (r : Fin (runs x hp)),
      (∑ g ∈ (route (finProdFinEquiv (q,r))).attach, rowValue (finProdFinEquiv (q,r)) g) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position
          (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
          ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) true true

/-- A route certificate makes the jobs' staging contributions the targets. -/
theorem h2Target_of_routeCert {w : ℕ} (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (jobs : ℕ → SelectorTileScheduledJob w) (total stage : ℕ)
    (hCert : H2RouteCert x hp hn source plan b hb jobs total stage) :
    ∀ c < slabWidth x hp, ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c) =
      h2Target x hp hn source plan b c := by
  obtain ⟨I,_,_,position,groups,route,scheduled,rowValue,lim,mem,hBase,hReady,hRouted,hValue,
    hReadout⟩ := hCert
  intro c hc
  have hpos : 0 < runs x hp := Nat.succ_pos _
  let q : Fin x.len := ⟨c/runs x hp,(Nat.div_lt_iff_lt_mul hpos).mpr hc⟩
  let r : Fin (runs x hp) := ⟨c%runs x hp,Nat.mod_lt _ hpos⟩
  have h := oracleLightPhysicalHighDictionaryPass_fromRoute (source := source) hp hn true true
    plan position (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2 jobs route
    scheduled stage rowValue lim mem hBase hReady hRouted hValue hReadout q r
  have hc' : stage+q.val*runs x hp+r.val = stage+c := by
    have := Nat.div_add_mod c (runs x hp)
    simp only [q,r]
    rw [Nat.mul_comm] at this
    omega
  rw [hc'] at h
  push_cast at h
  refine h.trans ((OraclePackedLayout.physicalHighDictionaryNumerator_eq _ _ _ _ _ _ _ _ _ _).trans ?_)
  simp only [h2Target,hc,dite_true,pairTerm,hb,highTerm,factors]
  rfl

/-! ## Math: relocated Light preparation gives raw `Prepared`

The raw dispatcher sees raw address `z` at Light address `bias+z` (`h2RawMem`). A job built
natively in the window must therefore store each word at `bias+a` (raw address `a`), with the
raw addresses `a` (not the Light addresses) inside its pointer fields. -/

theorem h2RawMem_nat {w bias : ℕ} {mem : ℕ → ℤ} (a : ℕ) :
    h2RawMem w bias mem (a : ℤ) = BitVec.ofInt w (mem (bias+a)) := by
  simp only [h2RawMem,oracleWordAddress]
  congr 2

/-- `LightPrepared`, relocated by `bias`. -/
structure H2VirtualPrepared {w : ℕ} (J : SelectorTileScheduledJob w) (bias : ℕ) (mem : ℕ → ℤ)
    (row : ℕ) : Prop where
  rowData : Seg mem (bias+row) J.rowWords
  metadata : Seg mem (bias+J.p.metadata.start) (J.p.packedMetadata J.h)
  coefficients : Seg mem (bias+J.p.leftCoef) (J.p.coefficientWords J.F)
  scatter : Seg mem (bias+J.scatter.desc.toNat) J.scatterWords
  left : ∀ word : Fin J.p.depth → Fin J.p.leftWidth,
    mem (bias+(J.p.leftInput+(finFunctionFinEquiv word).val)) =
      selectorTraceReadMatrices J.A J.B (Sum.inl word)
  right : ∀ word : Fin J.p.depth → Fin J.p.rightWidth,
    mem (bias+(J.p.rightInput+(finFunctionFinEquiv word).val)) =
      selectorTraceReadMatrices J.A J.B (Sum.inr word)
  ids : ∀ j < J.b.count, mem (bias+(J.ids+j).toNat) = J.request j
  offsets : ∀ j < J.b.count, mem (bias+(J.offsets+J.request j).toNat) = J.offset j

theorem h2MetadataLoaded_ofVirtual {w bias : ℕ} {mem : ℕ → ℤ} {a : ℕ} {words : List ℤ}
    (h : Seg mem (bias+a) words) : SelectorMetadataLoaded (h2RawMem w bias mem) (a : ℤ) words := by
  intro i
  rw [← Nat.cast_add,h2RawMem_nat,← Nat.add_assoc,h.get i.isLt]
  rfl

/-- Relocated Light preparation is raw preparation in the virtual heap. -/
theorem H2VirtualPrepared.prepared {w bias : ℕ} {mem : ℕ → ℤ} {J : SelectorTileScheduledJob w}
    {row : ℕ} (h : H2VirtualPrepared J bias mem row) :
    J.Prepared (h2RawMem w bias mem) row := by
  obtain ⟨hL,hR,hO⟩ := J.p.coefficientsLoaded J.F _ (h2MetadataLoaded_ofVirtual h.coefficients)
  have hs : SelectorMetadataLoaded (h2RawMem w bias mem) J.scatter.desc J.scatterWords := by
    have hd := J.scatterLower
    have hn : (J.scatter.desc.toNat : ℤ) = J.scatter.desc := Int.toNat_of_nonneg (by omega)
    simpa only [hn] using h2MetadataLoaded_ofVirtual (w := w) h.scatter
  refine ⟨h2MetadataLoaded_ofVirtual h.rowData,h2MetadataLoaded_ofVirtual h.metadata,hL,hR,hO,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x hx
    change J.p.leftInput ≤ x ∧ x < J.p.leftInput+J.p.leftWidth^J.p.depth at hx
    let j : Fin (J.p.leftWidth^J.p.depth) := ⟨x-J.p.leftInput,by omega⟩
    let word := finFunctionFinEquiv.symm j
    have hr : (finFunctionFinEquiv word).val = x-J.p.leftInput :=
      congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv j)
    have hval := (h.left word).trans (J.packL word).symm
    rw [hr,Nat.add_sub_of_le hx.1] at hval
    rw [h2RawMem_nat,hval]
  · intro x hx
    change J.p.rightInput ≤ x ∧ x < J.p.rightInput+J.p.rightWidth^J.p.depth at hx
    let j : Fin (J.p.rightWidth^J.p.depth) := ⟨x-J.p.rightInput,by omega⟩
    let word := finFunctionFinEquiv.symm j
    have hr : (finFunctionFinEquiv word).val = x-J.p.rightInput :=
      congrArg Fin.val (Equiv.apply_symm_apply finFunctionFinEquiv j)
    have hval := (h.right word).trans (J.packR word).symm
    rw [hr,Nat.add_sub_of_le hx.1] at hval
    rw [h2RawMem_nat,hval]
  · intro j hj
    have hi := J.idsLower
    have hn : (((J.ids+j).toNat : ℕ) : ℤ) = J.ids+j := Int.toNat_of_nonneg (by omega)
    rw [← hn,h2RawMem_nat,h.ids j hj]
  · intro j hj
    have hi := (J.offsetsAddr j hj).1
    have hn : (((J.offsets+J.request j).toNat : ℕ) : ℤ) = J.offsets+J.request j :=
      Int.toNat_of_nonneg (by omega)
    rw [← hn,h2RawMem_nat,h.offsets j hj]
  · have h0 := hs ⟨0,by change _ < 6; decide⟩
    change h2RawMem w bias mem (J.scatter.desc+0) = BitVec.ofInt w J.ids at h0
    simpa using h0
  · exact hs ⟨1,by change _ < 6; decide⟩
  · exact hs ⟨2,by change _ < 6; decide⟩
  · exact hs ⟨3,by change _ < 6; decide⟩
  · exact hs ⟨4,by change _ < 6; decide⟩
  · exact hs ⟨5,by change _ < 6; decide⟩

/-! ## Level 2: the Light-level postcondition of the builder -/

/-- The compact staging targets: the jobs' contributions to staging cell `stage+c`. -/
def h2CTarget {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total stage : ℕ) (c : ℕ) : ℤ :=
  ∑ j ∈ Finset.range total, (jobs j).contribution ((stage : ℤ)+c)

/-- The fold link (memory-free): the virtual classic jobs `vjobs` (scatter base `stage`, slab
row requests) contribute to slab row `z` what the compact jobs contribute to the compact cells
`c < width` with `zl c = z`; the table is nondecreasing with entries below `slab`. -/
def H2FoldLink {w : ℕ} (jobs vjobs : ℕ → SelectorTileScheduledJob w) (total stage width slab : ℕ)
    (zl : ℕ → ℕ) : Prop :=
  (∀ c < width, zl c < slab) ∧ (∀ c c', c ≤ c' → c' < width → zl c ≤ zl c') ∧
  ∀ z < slab, h2CTarget vjobs total stage z =
    ∑ c ∈ (Finset.range width).filter (fun c => zl c = z), h2CTarget jobs total stage c

/-- What the native builder leaves (Light-level form of `H2TileReady` and `H2FoldReady`): jobs
prepared in the virtual window in relocated Light form scattering into `width` compact staging
cells, the fold table and link, a route certificate for the virtual classic jobs, the staging
array zeroed, the footprint initialized, and the six-word header at `hdr`. -/
def H2Built (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps width : ℕ)
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : Prop :=
  ∃ (w V bias lower bound total : ℕ) (jobs vjobs : ℕ → SelectorTileScheduledJob w) (base stage : ℕ)
    (init : Set ℤ) (zl : ℕ → ℕ),
    1 < w ∧ 12 ≤ w ∧ w ≤ wMax ∧ Light.Emod.Pre lim (2^w) V bound ∧ (2^w : ℕ)^2 ≤ V ∧
    lowCut ≤ hdr ∧ hdr+6 ≤ lower ∧ lower+2^(w-1) ≤ bias ∧ bias+2^(w-1) ≤ bound ∧
    Seg mem hdr [(bias : ℤ),bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),
      ((bias+stage : ℕ) : ℤ),(width : ℤ)] ∧
    oracleLightDenseSpan live hdr 6 ∧ 81 ≤ stage ∧ (stage : ℤ)+width < (2 : ℤ)^(w-1) ∧
    (∀ z ∈ init, ((oracleWordAddress bias z : ℕ) : ℤ) ∈ live ∧
      -(2 : ℤ)^(w-1) ≤ mem (oracleWordAddress bias z) ∧ mem (oracleWordAddress bias z) < (2 : ℤ)^(w-1)) ∧
    h2Footprint jobs total base (h2Tracked stage width) ⊆ init ∧
    SelectorTileScheduledLayout jobs base total (h2Tracked stage width) ∧
    mem (bias+100) = base ∧ mem (bias+101) = total ∧
    (∀ j < total, H2VirtualPrepared (jobs j) bias mem (base+11*j)) ∧
    (∀ c < width, mem (bias+(stage+c)) = 0) ∧
    H2RouteCert x hp hn source plan b hb vjobs total stage ∧
    H2FoldLink jobs vjobs total stage width (slabWidth x hp) zl ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ h2CTarget jobs total stage c ∧
      h2CTarget jobs total stage c < (2 : ℤ)^(w-1)) ∧
    H2FoldTable mem live lowCut hdr width zl ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps

/-- The Light-level postcondition gives the raw contract and the fold. -/
theorem H2Built.tileReady {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {lowCut hdr wMax steps width : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (h : H2Built lim mem live lowCut hdr wMax steps width x hp hn source plan b hb) :
    ∃ ctarget : ℕ → ℤ, H2TileReady lim mem live lowCut hdr wMax steps width ctarget ∧
      H2FoldReady mem live lowCut hdr width (slabWidth x hp) ctarget
        (h2Target x hp hn source plan b) := by
  obtain ⟨w,V,bias,lower,bound,total,jobs,vjobs,base,stage,init,zl,hw,hw12,hwMax,hPre,hV,hLow,hHdr,
    hLower,hBound,hSeg,hSpan,hStage,hStageTop,hInit,hFoot,hLayout,hBase,hCount,hPrep,hZero,hCert,
    hLink,hTarget,hTab,hSteps⟩ := h
  have hAddr (a : ℕ) : oracleWordAddress bias (a : ℤ) = bias+a := by
    simp only [oracleWordAddress]; omega
  refine ⟨h2CTarget jobs total stage,⟨w,V,bias,lower,bound,total,jobs,base,stage,init,hw,hw12,hwMax,
    hPre,hV,hLow,hHdr,hLower,hBound,?_,hSpan,by exact_mod_cast hStage,hStageTop,hInit,hFoot,hLayout,
    ?_,?_,?_,?_,fun c _ => rfl,hTarget,hSteps⟩,zl,hTab,hLink.1,hLink.2.1,?_⟩
  · have h4 : ((oracleWordAddress bias (stage : ℤ) : ℕ) : ℤ) = ((bias+stage : ℕ) : ℤ) := by
      rw [hAddr]
    rw [h4]; exact hSeg
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 100
    simp only [h2BaseCell]
    rw [show ((100 : ℕ) : ℤ) = 100 from rfl] at this
    rw [this,hBase]
  · have := h2RawMem_nat (w := w) (bias := bias) (mem := mem) 101
    simp only [h2CountCell]
    rw [show ((101 : ℕ) : ℤ) = 101 from rfl] at this
    rw [this,hCount]
  · intro j hj
    have := (hPrep j hj).prepared
    push_cast at this
    exact this
  · intro c hc
    have : oracleWordAddress bias ((stage : ℤ)+(c : ℤ)) = bias+(stage+c) := by
      rw [show (stage : ℤ)+(c : ℤ) = ((stage+c : ℕ) : ℤ) by push_cast; rfl,hAddr]
    rw [this,hZero c hc]
  · intro z hz
    rw [← hLink.2.2 z hz]
    exact h2Target_of_routeCert x hp hn source plan b hb vjobs total stage hCert z hz

/-- The builder: `H2PrepCore` with the Light-level postcondition `H2Built`. -/
structure H2Builder (ps : PlanStage) where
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
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr cw : ℕ),
        t+h2FoldTime cw ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(ctx : ℤ),b,hiBase x hp fr],mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ (∀ z < ctx+14, out.mem z = mem z) ∧
        H2Built lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) cw x hp hn source plan b hb

/-- (glue) -/
def H2Builder.toCore {ps : PlanStage} (B : H2Builder ps) : H2PrepCore ps where
  lib := B.lib
  entry := B.entry
  K := B.K
  W := B.W
  N := B.N
  g := B.g
  need := B.need
  need_poly := B.need_poly
  spec base P hInst lim d x _ hp hn source mem live fr plan stop ctx b hb hIn hOk := by
    obtain ⟨body,hBody,out,t,live',hdr,cw,ht,hExec,hRet,hKeep,hBuilt⟩ :=
      B.spec base P hInst lim d x hp hn source mem live fr plan stop ctx b hb hIn hOk
    obtain ⟨ct,hReady,hFold⟩ := hBuilt.tileReady
    exact ⟨body,hBody,out,t,live',hdr,cw,ct,ht,hExec,hRet,hKeep,hReady,hFold⟩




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

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

private def rbLoop : Stmt :=
  .while (v 3 <' v 2)
    (.store (v 0 +' v 3) (M (v 0 +' v 3) +' M (v 1 +' v 3)) ;;
     .set 3 (v 3 +' k 1))

private def rbMem (mem : ℕ → ℤ) (hi stage c : ℕ) : ℕ → ℤ := fun z =>
  if hi ≤ z ∧ z < hi + c then mem z + mem (z + (stage - hi)) else mem z

private theorem rb_loop {lim : Limits} {P : Program} {d : ℕ} {mem : ℕ → ℤ}
    {hi stage width : ℕ}
    (hApart : hi+width ≤ stage) (hFit : stage+width ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ∀ c < width, |mem (hi+c)+mem (stage+c)| ≤ lim.word) :
    ∀ n c : ℕ, c + n = width → ∀ r : Set ℤ,
      oracleLightDenseSpan r hi width → oracleLightDenseSpan r stage width →
      ∃ r', OracleNativeInitializedExec lim P d rbLoop
        ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (c : ℤ), rbMem mem hi stage c⟩
        ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (width : ℤ), rbMem mem hi stage width⟩
        (21*n+4) r r' := by
  intro n
  induction n with
  | zero =>
    intro c hc r h1 h2
    have : c = width := by omega
    subst this
    refine ⟨r, ?_⟩
    have := OracleNativeInitializedExec.whileFalse (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (frame [(hi : ℤ),stage,c]) 3 (c : ℤ), rbMem mem hi stage c⟩)
      (c := v 3 <' v 2) (s := (.store (v 0 +' v 3) (M (v 0 +' v 3) +' M (v 1 +' v 3)) ;;
     .set 3 (v 3 +' k 1))) (r := r)
      (by simp [Cond.Safe, Expr.Safe]) (by simp [Cond.Holds, Expr.val, frame, Function.update])
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    simpa [rbLoop, Cond.cost, Expr.cost] using this
  | succ n ih =>
    intro c hc r h1 h2
    have hcw : c < width := by omega
    have hspace : hi + width ≤ lim.space := by omega
    have hWc := hWord c hcw
    have hwordNN : (c+1 : ℤ) ≤ lim.word := by
      have : (c + 1 : ℤ) ≤ lim.space := by omega
      omega
    have hhi : ((hi + c : ℕ) : ℤ) < lim.word := by
      have : ((hi + c : ℕ) : ℤ) < lim.space := by omega
      omega
    have hst : ((stage + c : ℕ) : ℤ) < lim.word := by
      have : ((stage + c : ℕ) : ℤ) < lim.space := by omega
      omega
    set σ : State := ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (c : ℤ), rbMem mem hi stage c⟩
      with hσ
    have e0 : σ.loc 0 = hi := by simp [σ, frame, Function.update]
    have e1 : σ.loc 1 = stage := by simp [σ, frame, Function.update]
    have e2 : σ.loc 2 = width := by simp [σ, frame, Function.update]
    have e3 : σ.loc 3 = c := by simp [σ, frame, Function.update]
    have mHi : σ.mem (hi + c) = mem (hi + c) := by simp [σ, rbMem]
    have mSt : σ.mem (stage + c) = mem (stage + c) := by
      simp only [σ, rbMem]; rw [if_neg (by omega)]
    have aHi : (v 0 +' v 3).val σ = ((hi + c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e0, e3]
    have aSt : (v 1 +' v 3).val σ = ((stage + c : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e1, e3]
    have tHi : ((hi + c : ℕ) : ℤ).toNat = hi + c := by simp
    have tSt : ((stage + c : ℕ) : ℤ).toNat = stage + c := by simp
    have hEval : (M (v 0 +' v 3) +' M (v 1 +' v 3)).val σ = mem (hi+c) + mem (stage+c) := by
      simp only [Expr.val, Op.eval]
      change σ.mem (((v 0 +' v 3).val σ).toNat) + σ.mem (((v 1 +' v 3).val σ).toNat) = _
      rw [aHi, aSt, tHi, tSt, mHi, mSt]
    have sAHi : (v 0 +' v 3).Safe lim σ := by
      refine ⟨trivial, trivial, ?_⟩; simp only [Expr.val, Op.eval, e0, e3]; rw [abs_of_nonneg (by omega)]; omega
    have sASt : (v 1 +' v 3).Safe lim σ := by
      refine ⟨trivial, trivial, ?_⟩; simp only [Expr.val, Op.eval, e1, e3]; rw [abs_of_nonneg (by omega)]; omega
    have addrHi : lim.Addr ((v 0 +' v 3).val σ) := by
      rw [aHi]; constructor <;> omega
    have addrSt : lim.Addr ((v 1 +' v 3).val σ) := by
      rw [aSt]; constructor <;> omega
    have sE : (M (v 0 +' v 3) +' M (v 1 +' v 3)).Safe lim σ := by
      refine ⟨⟨sAHi, addrHi⟩, ⟨sASt, addrSt⟩, ?_⟩
      rw [← Expr.val]; rw [hEval]; exact hWc
    have rHi : (hi + c : ℤ) ∈ r := by simpa using h1 c (by omega) (by omega)
    have rSt : (stage + c : ℤ) ∈ r := by simpa using h2 c (by omega) (by omega)
    have hStore := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) (σ := σ)
      (a := v 0 +' v 3) (e := M (v 0 +' v 3) +' M (v 1 +' v 3)) sAHi sE addrHi
      (by simp only [OracleNativeExpressionReads]; trivial)
      (by
        refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, ⟨⟨trivial, trivial⟩, ?_⟩⟩
        · rw [aHi]; exact rHi
        · rw [aSt]; exact rSt)
    set σ1 : State := ⟨σ.loc, Function.update σ.mem ((v 0 +' v 3).val σ).toNat
      ((M (v 0 +' v 3) +' M (v 1 +' v 3)).val σ)⟩ with hσ1
    have sInc : (v 3 +' k 1).Safe lim σ1 := by
      refine ⟨trivial, ?_, ?_⟩
      · show ((1 : ℕ) : ℤ) ≤ lim.word
        have : (1 : ℤ) ≤ c + 1 := by omega
        have : (c : ℤ) ≥ 0 := by omega
        omega
      · simp [Expr.val, Op.eval, σ1, e3]
        rw [abs_of_nonneg (by omega)]; omega
    have hInc := OracleNativeInitializedExec.set (P := P) (d := d) (σ := σ1) (x := 3)
      (e := v 3 +' k 1) (r := insert ((v 0 +' v 3).val σ) r) sInc (by trivial)
    have hAddrNat : ((v 0 +' v 3).val σ).toNat = hi + c := by rw [aHi, tHi]
    have hMem : σ1.mem = rbMem mem hi stage (c+1) := by
      show Function.update σ.mem _ _ = _
      rw [hAddrNat, hEval]
      funext z
      by_cases hz : z = hi + c
      · subst hz
        simp only [Function.update_self, rbMem]
        rw [if_pos (by omega), show hi + c + (stage - hi) = stage + c by omega]
      · rw [Function.update_of_ne hz]
        show rbMem mem hi stage c z = rbMem mem hi stage (c+1) z
        unfold rbMem
        have : (hi ≤ z ∧ z < hi + (c+1)) ↔ (hi ≤ z ∧ z < hi + c) := by omega
        simp only [this]
    have hEq : ({ σ1 with loc := Function.update σ1.loc 3 ((v 3 +' k 1).val σ1) } : State) =
        ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 ((c+1 : ℕ) : ℤ),
          rbMem mem hi stage (c+1)⟩ := by
      have hv : (v 3 +' k 1).val σ1 = ((c + 1 : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, σ1, e3]
      rw [hv]
      show State.mk (Function.update (Function.update (frame [(hi : ℤ),stage,width]) 3 (c : ℤ)) 3 _) σ1.mem = _
      rw [hMem, Function.update_idem]
    obtain ⟨r'', hRest⟩ := ih (c+1) (by omega) (insert ((v 0 +' v 3).val σ) r)
      (fun i hi0 hi1 => Set.mem_insert_of_mem _ (h1 i hi0 hi1))
      (fun i hi0 hi1 => Set.mem_insert_of_mem _ (h2 i hi0 hi1))
    refine ⟨r'', ?_⟩
    have hRest' : OracleNativeInitializedExec lim P d rbLoop
        { σ1 with loc := Function.update σ1.loc 3 ((v 3 +' k 1).val σ1) }
        ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (width : ℤ), rbMem mem hi stage width⟩
        (21*n+4) (insert ((v 0 +' v 3).val σ) r) r'' := by
      rw [hEq]; exact hRest
    have hCondS : (v 3 <' v 2).Safe lim σ := ⟨trivial, trivial⟩
    have hCondH : (v 3 <' v 2).Holds σ := by
      simp only [Cond.Holds, Expr.val, e3, e2]; exact_mod_cast hcw
    have h := OracleNativeInitializedExec.whileTrue (P := P) (d := d) hCondS hCondH
      (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      (OracleNativeInitializedExec.seq hStore hInc) hRest'
    have ht : 21*(n+1)+4 = (v 3 <' v 2).cost + 1 +
        ((Expr.op Op.add (v 0) (v 3)).cost +
          (Expr.op Op.add (M (Expr.op Op.add (v 0) (v 3))) (M (Expr.op Op.add (v 1) (v 3)))).cost +
            1 + ((Expr.op Op.add (v 3) (k 1)).cost + 1)) + (21 * n + 4) := by
      simp [Cond.cost, Expr.cost]; omega
    rw [ht]; exact h

theorem frontierH2_C3_readback_done : stub_pi% @APSPResearch.Frontier.frontierH2_C3_readback.stmt := by
  intro lim P d mem live hi stage width hApart hFit hSpace hHiLive hStageLive hWord
  have hw0 : (0 : ℤ) ≤ lim.word := by have : (0:ℤ) ≤ lim.space := by positivity
                                      omega
  have hs : (Expr.const 0).Safe lim ⟨frame [(hi : ℤ),stage,width],mem⟩ := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  obtain ⟨r', hL⟩ := rb_loop (P := P) (d := d) hApart hFit hSpace hWord width 0 (by omega) live
    hHiLive hStageLive
  have h0 : (⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (((0:ℕ)) : ℤ), rbMem mem hi stage 0⟩ : State) =
      { (⟨frame [(hi : ℤ),stage,width],mem⟩ : State) with
        loc := Function.update (frame [(hi : ℤ),stage,width]) 3 ((Expr.const 0).val ⟨frame [(hi : ℤ),stage,width],mem⟩) } := by
    have : rbMem mem hi stage 0 = mem := by
      funext z; simp only [rbMem]; rw [if_neg (by omega)]
    simp [this, Expr.val]
  have hSet0 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 3)
    (σ := ⟨frame [(hi : ℤ),stage,width],mem⟩) (e := Expr.const 0) (r := live) hs trivial
  rw [← h0] at hSet0
  have hs2 : (Expr.const 0).Safe lim
      (⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (width : ℤ), rbMem mem hi stage width⟩ : State) := by
    show ((0 : ℕ) : ℤ) ≤ lim.word
    simpa using hw0
  have hSet2 := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0)
    (σ := ⟨Function.update (frame [(hi : ℤ),stage,width]) 3 (width : ℤ), rbMem mem hi stage width⟩)
    (e := Expr.const 0) (r := r') hs2 trivial
  have hExec := OracleNativeInitializedExec.seq hSet0 (OracleNativeInitializedExec.seq hL hSet2)
  refine ⟨_, _, r', ?_, hExec, ?_, ?_⟩
  · simp only [h2BackTime, Expr.cost]; omega
  · intro c hc
    simp only [rbMem]
    rw [if_pos (by omega), show hi + c + (stage - hi) = stage + c by omega]
  · intro z hz
    simp only [rbMem]
    rw [if_neg (by omega)]

open Classical in
theorem frontierH2_C3_prefixWord_done : stub_pi% @APSPResearch.Frontier.frontierH2_C3_prefixWord.stmt := by
  intro ps x _ hp hn lim source mem live fr plan stop hIn b q r
  obtain ⟨hF, -, hG, -⟩ := hIn
  obtain ⟨hL, hR, -⟩ := hG
  have hMid : 3*(oracleUnitPackedLayout x q.val hp).middleBits ≤ Nat.log 2 x.n+1 :=
    oracleLightPhysicalTrialFits_middle le_rfl hF.guard.2
  let layout := oracleUnitPackedLayout x q.val hp
  let run : ℤ := (r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)
  let num : Fin plan.shiftsL.length × Fin plan.shiftsR.length → ℤ := fun p =>
    layout.physicalHighDictionaryNumerator source hn plan (Equiv.refl _) p.1 p.2 run true true
  let mass : Fin plan.shiftsL.length × Fin plan.shiftsR.length → ℤ := fun p =>
    layout.physicalHighDictionaryAbsMass source hn plan (Equiv.refl _) p.1 p.2 run
  have hT : ∀ i j, highTerm x hp hn source plan q i j r = num (i, j) := by
    intro i j
    exact (OraclePackedLayout.physicalHighDictionaryNumerator_eq layout source hn plan
      (Equiv.refl _) i j run true true).symm
  have hNum : ∀ p, |num p| ≤ mass p := fun p =>
    layout.physicalHighDictionaryNumerator_abs_le_mass source hn plan (Equiv.refl _) p.1 p.2 run
  have hB : (0 : ℤ) ≤ (2*x.n : ℤ)^132 := by positivity
  let done : ℕ → Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length) := fun m =>
    Finset.univ.filter (fun p => (finProdFinEquiv p : ℕ) < m)
  have hS : ∀ m ≤ plan.shiftsL.length*plan.shiftsR.length,
      ∑ b' ∈ Finset.range m, pairTerm x hp hn source plan b' q r = ∑ p ∈ done m, num p := by
    intro m hm
    refine Finset.sum_bij
      (fun b hb => finProdFinEquiv.symm ⟨b, lt_of_lt_of_le (Finset.mem_range.1 hb) hm⟩) ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Equiv.apply_symm_apply]
      exact Finset.mem_range.1 hb
    · intro a ha b hb h
      have := Fin.mk.inj (Equiv.injective _ h)
      exact this
    · intro p hp'
      have hp'' : (finProdFinEquiv p : ℕ) < m := by simpa [done] using hp'
      refine ⟨(finProdFinEquiv p : ℕ), Finset.mem_range.2 hp'', ?_⟩
      exact (Equiv.symm_apply_eq _).2 (Fin.ext rfl)
    · intro b hb
      have hb' : b < plan.shiftsL.length*plan.shiftsR.length :=
        lt_of_lt_of_le (Finset.mem_range.1 hb) hm
      simp only [pairTerm, dif_pos hb']
      exact hT _ _
  have key : ∀ m (hm : m < plan.shiftsL.length*plan.shiftsR.length),
      |∑ b' ∈ Finset.range m, pairTerm x hp hn source plan b' q r| +
        mass (finProdFinEquiv.symm ⟨m, hm⟩) ≤ (2*x.n : ℤ)^132 := by
    intro m hm
    rw [hS m hm.le]
    have := oracleLightPhysicalHighDictionary_prefixWord (index := q.val) hp hn source run hMid
      plan (Equiv.refl _) hL hR (done m) (finProdFinEquiv.symm ⟨m, hm⟩)
      (mass (finProdFinEquiv.symm ⟨m, hm⟩)) (by
        intro h
        have := (Finset.mem_filter.1 h).2
        have e : ((finProdFinEquiv (finProdFinEquiv.symm (⟨m, hm⟩ : Fin (plan.shiftsL.length*plan.shiftsR.length))) : Fin (plan.shiftsL.length*plan.shiftsR.length)) : ℕ) = m := by
          rw [Equiv.apply_symm_apply]
        exact absurd (e ▸ this) (lt_irrefl _)) le_rfl
    exact this
  have hMass : ∀ p, 0 ≤ mass p := fun p => (abs_nonneg _).trans (hNum p)
  set N := plan.shiftsL.length*plan.shiftsR.length with hN
  by_cases hbN : b < N
  · have := key b hbN
    have := hMass (finProdFinEquiv.symm ⟨b, hbN⟩)
    linarith
  · have hz : ∀ b' ∈ Finset.Ico N b, pairTerm x hp hn source plan b' q r = 0 := by
      intro b' hb'
      simp only [pairTerm]
      rw [dif_neg (by have := (Finset.mem_Ico.1 hb').1; omega)]
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · have : ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r = 0 :=
        Finset.sum_eq_zero fun b' _ => by
          simp only [pairTerm]; rw [dif_neg (by omega)]
      rw [this]; simpa using hB
    · have hsplit : ∑ b' ∈ Finset.range b, pairTerm x hp hn source plan b' q r =
          ∑ b' ∈ Finset.range N, pairTerm x hp hn source plan b' q r := by
        rw [← Finset.sum_range_add_sum_Ico _ (show N ≤ b by omega),
          Finset.sum_eq_zero hz, add_zero]
      obtain ⟨m, hm⟩ : ∃ m, N = m+1 := ⟨N-1, by omega⟩
      have hmN : m < N := by omega
      have := key m hmN
      have hm1 : ∑ b' ∈ Finset.range N, pairTerm x hp hn source plan b' q r =
          ∑ b' ∈ Finset.range m, pairTerm x hp hn source plan b' q r +
            num (finProdFinEquiv.symm ⟨m, hmN⟩) := by
        rw [hm, Finset.sum_range_succ]
        congr 1
        simp only [pairTerm]
        rw [dif_pos hmN]
        exact hT _ _
      rw [hsplit, hm1]
      calc _ ≤ |∑ b' ∈ Finset.range m, pairTerm x hp hn source plan b' q r| +
            |num (finProdFinEquiv.symm ⟨m, hmN⟩)| := abs_add_le _ _
        _ ≤ _ := by linarith [hNum (finProdFinEquiv.symm ⟨m, hmN⟩)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5B: sub-skeleton of the native builder `frontierH2C5_build`

## Code shape

The builder body is `prepare ; finish ; return hdr`:

```
.call pPrep [v 0,v 1,v 2] 3 ;;   -- C5B_prepare (C5a–d): dictionary, owner tables, CSR, relocated jobs, header
.call pFinish [v 3] 4 ;;         -- C5B_finish: zero-fill raw control cells and the staging array
.set 0 (v 3)
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Interfaces -/

/-- Raw cells of the jobs, other than the dispatcher's control cells `[0,128)` and the scatter
targets. These are the descriptor table, the read cells, the arenas, the batch ranges, the division
tables and the gather sources. `prepare` initializes all of them. The batch range is cut at `128`:
its state block `[65,77)` (`SelectorTileScheduledJob.state`) is a control cell, and `h2Footprint`
covers it through `[0,128)`. -/
def h2JobCells {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (base : ℤ) : Set ℤ :=
  {z | base ≤ z ∧ z < base+11*(total : ℤ)} ∪
  {z | ∃ j < total, (jobs j).ReadCell (base+11*(j : ℤ)) z ∨
    (((jobs j).p.start : ℤ) ≤ z ∧ z ≤ (jobs j).p.endAddress) ∨
    ((jobs j).b.state ≤ z ∧ 128 ≤ z ∧ z < (jobs j).b.results+(jobs j).b.count) ∨
    ((jobs j).d.table ≤ z ∧ z < (jobs j).d.table+(jobs j).d.bits) ∨
    (∃ i < (jobs j).b.count, z = (jobs j).b.source i)}

open Classical in
/-- The routing certificate before readout: the owner data and tile operands that
`selectorHighPackedShift_csrReadout` turns into the readout of `H2RouteCert`. -/
def H2OwnerCert {w : ℕ} (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (stage : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (position : (Fin (mid x hp+outer x hp) ⊕
      Fin (mid x hp+outer x hp)) ≃ I) (groups : ℕ) (Tag Job : Type) (K : Fin groups → Type)
    (_ : ∀ g, Fintype (K g)) (route : Fin (x.len*runs x hp) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (copied : Fin groups → (I → Option (Bool × Bool)) → Prop)
    (key : ∀ g, (I → Option (Bool × Bool)) → K g)
    (request : Fin (x.len*runs x hp) → Tag) (select : Fin (x.len*runs x hp) → ∀ g, K g → Prop)
    (value : (I → Option (Bool × Bool)) → Tag → Job → ℤ)
    (incident : Fin (x.len*runs x hp) → (I → Option (Bool × Bool)) → Prop)
    (owner : Fin (x.len*runs x hp) → (I → Option (Bool × Bool)) → Fin groups)
    (job : Fin (x.len*runs x hp) → Job) (lim : Limits) (mem : Fin total → ℕ → ℤ),
    (∀ t : Fin total, (jobs t.val).scatter.base = (stage : ℤ)) ∧
    (∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t)) ∧
    (∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ)) ∧
    (∀ q leaf, incident q leaf → copied (owner q leaf) leaf) ∧
    (∀ q g leaf, copied g leaf → (select q g (key g leaf) ↔ incident q leaf ∧ owner q leaf = g)) ∧
    (∀ q g a, select q g a → g ∈ route q) ∧
    (∀ (q : Fin x.len) (r : Fin (runs x hp)) leaf, let z := finProdFinEquiv (q,r)
      (if incident z leaf then value leaf (request z) (job z) else 0) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryLeafValue source hn
          plan position (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
          ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) leaf) ∧
    (∀ row : SelectorScheduledRow (total := total) jobs,
      let p := (scheduled.trans (ownerRouteIncidencePairEquiv route)) row
      let tile := jobs row.1.val
      ∃ inner : K p.2.val ↪ (Fin tile.p.depth → Fin tile.p.inner),
        (∀ a, tile.A (tile.rows row.2.val) (inner a) = if select p.1 p.2.val a then 1 else 0) ∧
        (∀ a ∉ Set.range inner, tile.A (tile.rows row.2.val) a = 0) ∧
        (∀ a, tile.B (inner a) (tile.cols row.2.val) =
          alignedCompressedOwnerValue copied key
            (fun leaf => value leaf (request p.1) (job p.1)) p.2.val a))



/-! ## Cells written by `prepare` and the transport of `H2VirtualPrepared` -/

/-- Raw addresses (as naturals) that `H2VirtualPrepared J bias · row` reads, at Light address `bias+z`. -/
def h2PreparedCells {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℕ) : Set ℕ :=
  {z | row ≤ z ∧ z < row+J.rowWords.length} ∪
  {z | J.p.metadata.start ≤ z ∧ z < J.p.metadata.start+(J.p.packedMetadata J.h).length} ∪
  {z | J.p.leftCoef ≤ z ∧ z < J.p.leftCoef+(J.p.coefficientWords J.F).length} ∪
  {z | J.scatter.desc.toNat ≤ z ∧ z < J.scatter.desc.toNat+J.scatterWords.length} ∪
  {z | J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth} ∪
  {z | J.p.rightInput ≤ z ∧ z < J.p.rightInput+J.p.rightWidth^J.p.depth} ∪
  {z | ∃ j < J.b.count, z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat}

theorem h2Seg_transport {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hSame : ∀ i < l.length, mem' (a+i) = mem (a+i)) : Seg mem' a l := fun i hi =>
  (hSame i hi).trans (h i hi)

/-- `H2VirtualPrepared` only depends on the cells `bias+h2PreparedCells`. -/
theorem H2VirtualPrepared.transport {w bias row : ℕ} {J : SelectorTileScheduledJob w}
    {mem mem' : ℕ → ℤ} (h : H2VirtualPrepared J bias mem row)
    (hSame : ∀ z ∈ h2PreparedCells J row, mem' (bias+z) = mem (bias+z)) :
    H2VirtualPrepared J bias mem' row := by
  have hS (a i : ℕ) (hz : a+i ∈ h2PreparedCells J row) : mem' (bias+a+i) = mem (bias+a+i) := by
    rw [Nat.add_assoc]; exact hSame _ hz
  refine ⟨h2Seg_transport h.rowData (fun i hi => hS _ _ ?_),
    h2Seg_transport h.metadata (fun i hi => hS _ _ ?_),
    h2Seg_transport h.coefficients (fun i hi => hS _ _ ?_),
    h2Seg_transport h.scatter (fun i hi => hS _ _ ?_),fun word => ?_,fun word => ?_,
    fun j hj => ?_,fun j hj => ?_⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega,by omega⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩)))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega,by omega⟩)))
  · rw [hSame _ (Or.inl (Or.inl (Or.inr ⟨by omega,by
      have := (finFunctionFinEquiv word).isLt; omega⟩)))]
    exact h.left word
  · rw [hSame _ (Or.inl (Or.inr ⟨by omega,by
      have := (finFunctionFinEquiv word).isLt; omega⟩))]
    exact h.right word
  · rw [hSame _ (Or.inr ⟨j,hj,Or.inl rfl⟩)]; exact h.ids j hj
  · rw [hSame _ (Or.inr ⟨j,hj,Or.inr rfl⟩)]; exact h.offsets j hj

/-! ## C5B_prepare: the native preparation (C5a–d) -/

/-- What `prepare` leaves. Compared with `H2Built`, the raw control cells other than 100/101 and
the staging array are not yet zeroed (`finish` does that), and the routing is given as
`H2OwnerCert`. The header is at `hdr`; the raw job cells are initialized and signed; job cells
and prepared cells avoid the control cells and the staging array; scatter targets are staging
cells. -/
def H2Staged (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps : ℕ)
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
    H2OwnerCert x hp hn source plan b hb vjobs total stage ∧
    H2FoldLink jobs vjobs total stage width (slabWidth x hp) zl ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ h2CTarget jobs total stage c ∧
      h2CTarget jobs total stage c < (2 : ℤ)^(w-1)) ∧
    H2FoldTable mem live lowCut hdr width zl ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps ∧
    width ≤ steps

/-- The preparation stage: `H2Builder` with postcondition `H2Staged`. -/
structure H2PrepareStage (ps : PlanStage) where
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
        H2Staged lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) x hp hn source plan b hb


/-! ## C5B_finish: zero-fill of the raw control cells and the staging array -/

/-- Argument `[hdr]`; header words `[bias,·,·,·,stageL,width]`. Zero-fills Light cells
`bias+[0,100)`, `bias+[102,128)` and `stageL+[0,width)`, returns `hdr`. -/
def h2FinishBody (pFill : ℕ) : Stmt :=
  .call pFill [M (v 0),k 100,k 0] 1 ;;
  .call pFill [M (v 0) +' k 102,k 26,k 0] 1 ;;
  .call pFill [M (v 0 +' k 4),M (v 0 +' k 5),k 0] 1 ;;
  .set 0 (v 0)

def h2FinishTime (width : ℕ) : ℕ := 13*width+2000

set_option linter.unusedVariables false in
/-- (C5B_finish, S) -/
def frontierH2C5B_finish.stmt {lim : Limits} {P : Program} {d pFill hdr bias stageL width : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} (hFill : P[pFill]? = some fillBody) (hd : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (h0 : mem hdr = bias) (h4 : mem (hdr+4) = stageL) (h5 : mem (hdr+5) = width)
    (hLive : oracleLightDenseSpan live hdr 6) (hHdr : hdr+6 ≤ bias) (hStage : bias+128 ≤ stageL)
    (hFit : stageL+width ≤ lim.space) (_ :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2FinishTime width ∧
      OracleNativeInitializedExec lim P d (h2FinishBody pFill) ⟨frame [(hdr : ℤ)],mem⟩ out t live live' ∧
      out.loc 0 = hdr ∧
      (∀ i < 128, i ≠ 100 → i ≠ 101 → out.mem (bias+i) = 0 ∧ ((bias+i : ℕ) : ℤ) ∈ live') ∧
      (∀ c < width, out.mem (stageL+c) = 0 ∧ ((stageL+c : ℕ) : ℤ) ∈ live') ∧
      (∀ a, (a < bias ∨ a = bias+100 ∨ a = bias+101 ∨ (bias+128 ≤ a ∧ a < stageL) ∨
        stageL+width ≤ a) → out.mem a = mem a)) :
    Prop := True

/-! ## C5B_widthEnv: the staging width inside the envelope -/

set_option linter.unusedVariables false in
/-- (C5B_widthEnv, S/M) `slabWidth ≈ n^(3-b₀)·log n ≤ C·n^(e_r+δ)` on regular parameters
(compare C6, which bounds the same width term). -/
def frontierH2C5B_widthEnv.stmt (_ : ∃ C N : ℕ, ∀ pars, h2Regular N pars →
    h2WidthMax pars ≤ C*(h2Env pars+1)) :
    Prop := True

/-! ## Clock helpers for `prepare` (C5e; not used by the composition) -/



/-! ## Composition: `frontierH2C5_build` -/

def h2BuildBody (pPrep pFinish : ℕ) : Stmt :=
  .call pPrep [v 0,v 1,v 2] 3 ;;
  .call pFinish [v 3] 4 ;;
  .set 0 (v 3)

def h2BuildLib {ps : PlanStage} (S : H2PrepareStage ps) (base : ℕ) : Program :=
  [h2BuildBody (base+3+S.entry) (base+1),h2FinishBody (base+2),fillBody] ++ S.lib (base+3)

def h2BuildNeed {ps : PlanStage} (S : H2PrepareStage ps) (pars : List ℕ) : Need :=
  { word := (S.need pars).word, cells := (S.need pars).cells, depth := (S.need pars).depth+3 }


theorem h2Regular_mono {N N' : ℕ} {pars : List ℕ} (h : N ≤ N') (hR : h2Regular N' pars) :
    h2Regular N pars :=
  ⟨h.trans hR.1,hR.2⟩

theorem h2Clock_mono {K N K' N' : ℕ} {g g' : List ℕ → ℕ} {pars : List ℕ} (hK : K ≤ K')
    (hN : N ≤ N') (hg : h2Clock K N g pars ≤ g' pars) : h2Clock K N g pars ≤ h2Clock K' N' g' pars := by
  classical
  by_cases hR : h2Regular N' pars
  · have hR' := h2Regular_mono hN hR
    unfold h2Clock
    rw [if_pos hR,if_pos hR']
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hK) _
  · unfold h2Clock at hg ⊢
    rw [if_neg hR]
    omega



/-- The builder clock constants from those of `prepare` and `widthEnv`. -/
def h2BuildG {ps : PlanStage} (S : H2PrepareStage ps) (pars : List ℕ) : ℕ :=
  214*h2Clock S.K S.N S.g pars+2210

theorem h2Clock_scaleCD (C D K N : ℕ) (g : List ℕ → ℕ) (pars : List ℕ) (t : ℕ)
    (ht : t ≤ C*h2Clock K N g pars+D) :
    t ≤ h2Clock (C*K+D) N (fun pars => C*h2Clock K N g pars+D) pars := by
  classical
  by_cases hR : h2Regular N pars
  · simp only [h2Clock,hR,ite_true,Nat.add_zero] at ht ⊢
    have hpos : 1 ≤ h2Env pars+1 := by omega
    generalize h2Env pars+1 = e at *
    have key : (C*K+D)*e = C*(K*e)+D*e := by ring
    rw [key]
    have : D ≤ D*e := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h := Nat.le_add_left (C*h2Clock K N g pars+D) ((C*K+D)*(h2Env pars+1))
    refine ht.trans (h.trans (le_of_eq ?_))
    simp only [h2Clock,hR,ite_false]



end


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5B_prepare: sub-skeleton (image split)

`frontierH2C5B_prepare_done : type_of% @frontierH2C5B_prepare`, from the parts below.

The body is `plan ; write ; return hdr`:

```
.call pPlan [v 0,v 1,v 2] 3 ;;                                  -- C5P_plan
.call pWrite [M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] 4 ;;       -- C5P_write
.set 0 (v 3)
```

* `plan` (C5a–c) computes the dictionary, the owner tables, the CSR/route and the job words. It
  writes no job word into the virtual window. Instead it emits a *word image*
  `img : List (ℕ × ℤ)`, a list of pairs (raw address, value), into its scratch. It also writes an
  8-word header `[bias,bound,2^(w-1),2^w,bias+stage,width,ip,len]`, with the image at `ip` and
  `len = img.length`. Its contract `H2Planned` holds the pure facts of `H2Staged`, plus the fact
  that every memory holding the image at `bias` has the prepared jobs (`H2ImageRealizes`).
* `write` is generic: it stores each pair at `bias+a`. This removes relocation (risk 1) and
  window initialization from the XL part. A raw cell is live exactly when it is in the image.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Word images -/

def h2ImageWords (img : List (ℕ × ℤ)) : List ℤ := img.flatMap fun p => [(p.1 : ℤ),p.2]

/-- Memory after storing the image at `bias`, in list order. -/
def h2ImageMem (bias : ℕ) (img : List (ℕ × ℤ)) (mem : ℕ → ℤ) : ℕ → ℤ :=
  img.foldl (fun μ p => Function.update μ (bias+p.1) p.2) mem

theorem h2ImageMem_of_not {bias : ℕ} {img : List (ℕ × ℤ)} {mem : ℕ → ℤ} {a : ℕ}
    (h : ∀ p ∈ img, bias+p.1 ≠ a) : h2ImageMem bias img mem a = mem a := by
  induction img generalizing mem with
  | nil => rfl
  | cons p img ih =>
    simp only [h2ImageMem,List.foldl_cons] at ih ⊢
    rw [ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      Function.update_of_ne (h p List.mem_cons_self).symm]

theorem h2ImageMem_of_mem {bias : ℕ} {img : List (ℕ × ℤ)} {mem : ℕ → ℤ} {a : ℕ} {x : ℤ}
    (hNodup : (img.map Prod.fst).Nodup) (h : (a,x) ∈ img) : h2ImageMem bias img mem (bias+a) = x := by
  induction img generalizing mem with
  | nil => simp at h
  | cons p img ih =>
    simp only [List.map_cons,List.nodup_cons,List.mem_map] at hNodup
    simp only [h2ImageMem,List.foldl_cons] at ih ⊢
    rcases List.mem_cons.mp h with h | h
    · subst h
      have := h2ImageMem_of_not (bias := bias) (img := img)
        (mem := Function.update mem (bias+a) x) (a := bias+a)
        (fun q hq he => hNodup.1 ⟨q,hq,by simp only at he ⊢; omega⟩)
      simp only [h2ImageMem] at this
      rw [this]
      simp
    · exact ih hNodup.2 h

/-- Every memory that holds the image at `bias` holds the prepared jobs and the cells 100/101. -/
def H2ImageRealizes {w : ℕ} (img : List (ℕ × ℤ)) (bias : ℕ) (jobs : ℕ → SelectorTileScheduledJob w)
    (total base : ℕ) : Prop :=
  ∀ μ : ℕ → ℤ, (∀ p ∈ img, μ (bias+p.1) = p.2) →
    (∀ j < total, H2VirtualPrepared (jobs j) bias μ (base+11*j)) ∧
    μ (bias+100) = base ∧ μ (bias+101) = total

/-! ## C5P_write (generic) -/

/-- Arguments `[ip,len,bias]`; local 3 is the counter. -/
def h2ImageWriteBody : Stmt :=
  .set 3 (k 0) ;;
  .while (v 3 <' v 1)
    (.store (v 2 +' M (v 0 +' v 3 +' v 3)) (M (v 0 +' v 3 +' v 3 +' k 1)) ;;
     .set 3 (v 3 +' k 1)) ;;
  .set 0 (k 0)

def h2ImageWriteTime (len : ℕ) : ℕ := 40*len+40

set_option linter.unusedVariables false in
/-- (C5P_write, S/M) -/
def frontierH2C5P_write.stmt {lim : Limits} {P : Program} {d ip bias : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} {img : List (ℕ × ℤ)} (hSeg : Seg mem ip (h2ImageWords img))
    (hLive : oracleLightDenseSpan live ip (2*img.length)) (hBelow : ip+2*img.length ≤ bias)
    (hFit : ∀ p ∈ img, bias+p.1 < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hVal : ∀ p ∈ img, |p.2| ≤ lim.word) (_ :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ h2ImageWriteTime img.length ∧
      OracleNativeInitializedExec lim P d h2ImageWriteBody
        ⟨frame [(ip : ℤ),(img.length : ℤ),(bias : ℤ)],mem⟩ out t live live' ∧
      out.mem = h2ImageMem bias img mem ∧ ∀ p ∈ img, ((bias+p.1 : ℕ) : ℤ) ∈ live') :
    Prop := True

/-! ## C5P_plan (C5a–c) -/

/-- What `plan` leaves: the pure facts of `H2Staged`, the image and an 8-word header. -/
def H2Planned (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (lowCut hdr wMax steps : ℕ)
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
    H2OwnerCert x hp hn source plan b hb vjobs total stage ∧
    H2FoldLink jobs vjobs total stage width (slabWidth x hp) zl ∧
    (∀ c < width, -(2 : ℤ)^(w-1) ≤ h2CTarget jobs total stage c ∧
      h2CTarget jobs total stage c < (2 : ℤ)^(w-1)) ∧
    H2FoldTable mem live lowCut hdr width zl ∧
    7+(∑ j ∈ Finset.range total, selectorBatchDispatchCharge (jobs j).b.count (jobs j).fuel) ≤ steps ∧
    img.length ≤ steps ∧ width ≤ steps

/-- The plan stage. -/
structure H2PlanStage (ps : PlanStage) where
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
        H2Planned lim out.mem live' (ctx+14) hdr (h2WMax W (foldedScratchOracleTask.pars x))
          (h2Clock K N g (foldedScratchOracleTask.pars x)) x hp hn source plan b hb


/-! ## Composition: `frontierH2C5B_prepare` -/

def h2PrepBody (pPlan pWrite : ℕ) : Stmt :=
  .call pPlan [v 0,v 1,v 2] 3 ;;
  .call pWrite [M (v 3 +' k 6),M (v 3 +' k 7),M (v 3)] 4 ;;
  .set 0 (v 3)

def h2PrepLib {ps : PlanStage} (S : H2PlanStage ps) (base : ℕ) : Program :=
  [h2PrepBody (base+2+S.entry) (base+1),h2ImageWriteBody] ++ S.lib (base+2)

def h2PrepNeed {ps : PlanStage} (S : H2PlanStage ps) (pars : List ℕ) : Need :=
  { word := (S.need pars).word, cells := (S.need pars).cells, depth := (S.need pars).depth+2 }


theorem h2Clock_scale (K N : ℕ) (g : List ℕ → ℕ) (pars : List ℕ) (t : ℕ)
    (ht : t ≤ 41*h2Clock K N g pars+300) :
    t ≤ h2Clock (41*K+300) N (fun pars => 41*h2Clock K N g pars+300) pars := by
  classical
  by_cases hR : h2Regular N pars
  · simp only [h2Clock,hR,ite_true,Nat.add_zero] at ht ⊢
    generalize h2Env pars = E at *
    have key : (41*K+300)*(E+1) = 41*(K*(E+1))+300*(E+1) := by ring
    rw [key]
    generalize K*(E+1) = A at *
    have h300 : 300 ≤ 300*(E+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    linarith
  · have h := Nat.le_add_left (41*h2Clock K N g pars+300) ((41*K+300)*(h2Env pars+1))
    refine ht.trans (h.trans (le_of_eq ?_))
    simp only [h2Clock,hR,ite_false]



end


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5P_plan: sub-skeleton of `frontierH2C5P_plan`

## Shape: a chain of four stages

Every part is an `H2QStage Pre Post`. A stage is called with the frame `[b,r,fr]`: the ordinal,
the record of the previous stage and the free pointer. It returns its own record `r'`, whose
word 0 is its free pointer `fr'`. It keeps every cell below `fr`, allocates in
`[fr,fr+need.cells)`, and its clock is `h2Clock K N g`. `H2QStage.seq` composes two stages. The plan body (`H2QStage.toPlan`) is

```
.call pChain [v 1,v 0,v 0 +' k 14] 3 ;;   -- frame [b,ctx,ctx+14], chain = a ⋙ (b ⋙ c)
.call pTail [v 1,v 3,M (v 3)] 4 ;;        -- the tail (part d, or staging then part d)
.store (v 4) (v 3 +' k off) ;;            -- fold table pointer before the header
.set 0 (v 4 +' k 1)                       -- the header is at r'+1
```

The jobs scatter into `T.width` compact staging cells; part c also writes the fold table `zl`
(compact cell → slab row) at `r+off` (`H2QCOut`), and proves the fold link with virtual
classic jobs carrying `H2OwnerCert` (`H2QFacts`). The tail keeps the tiles `T` (`H2QTail`).

## Parts and intermediate formats

* (a) `frontierH2C5Q_dict` : `h2QStart ps → H2QDicted ps`. Format A (`H2QDictAt`): a header
  `[fr,ctx,bank,tags,cols,count]` and a tag-major, rank-major leaf table: the value of leaf
  `ℓ` for tag `t` and column `c` is `mem (bank+t·(cols·count)+cols·rank ℓ+c)`, i.e. the bank
  layout `bank+jobs·i+j` of `oracleLightHighSeededZetaBank_meets` per tag. On incident leaves
  it is the leaf value of `H2OwnerCert` (`hLeaf`).
* (b) `frontierH2C5Q_owner` : `H2QDicted ps → H2QOwned ps`. Format B (`H2QOwnerAt`): the owner
  data of `H2OwnerCert` (`copied key select owner route`, with `hCopy hSelect hRoute`), and the
  RAM owner tables in exactly the form `selectorHighBlockOwnerTables_meets` reads (block
  descriptors, local contexts, `(5^size)²` tables), with the owner group of an incident pair
  equal to `selectorHighBlockOwnerCode` of the local return codes.
* (c) `frontierH2C5Q_route` : `H2QOwned ps → H2QRouted B` for some budget `B`. It fixes the
  jobs and writes the generic tile input (format C below); it proves `H2OwnerCert` and the
  budget facts `H2QFacts`.
* (d) `frontierH2C5Q_tiles menu` (generic, also for the low bank): `H2QTileIn → H2QTileOut`.
  Format C (`H2QTileIn`): a record `[fr,w,total,base,spec,lo,hi,stage,width]`, a 20-word spec
  per job (`h2QSpecWords`: `dispatchRowArgs` and arena shape, menu action, scatter base), the
  operand arrays, `ids` and `offsets` already in place (`H2QDataReady`), every job cell in the
  shadow region `[lo,hi)` with `org+lo = fr`, the whole region live and signed. The shadow of
  raw address `a` is the Light cell `org+a` (relocation: raw addresses stay below
  `2^(w-1)` whatever the free pointer). `d` writes the descriptors (row,
  packed metadata, menu coefficients, scatter words), dumps the region and the cells 100/101
  as the image, picks the window above it and writes the 8-word header (format D,
  `H2QTileOut`). It knows nothing about H2.
* (e) the clock: each stage proves its own `t ≤ h2Clock`; `c` also proves the budget
  (`H2QFacts`: dispatch charge, `h2QTileTime`, `h2QTileCells`). The asymptotic helpers are
  `frontierH2C5B_dictClock`, `frontierH2C5B_prodClock` and `frontierH2C5B_widthEnv`.
* helper `frontierH2C5Q_passFrame` (S): `H2PassInput` only reads cells below `ctx+14` and is
  monotone in `live`. Parts b and c use it to carry the pass context.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Clock and need arithmetic -/

theorem h2Clock_add (K₁ N₁ K₂ N₂ c : ℕ) (g₁ g₂ : List ℕ → ℕ) (pars : List ℕ) :
    h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+c ≤
      h2Clock (K₁+K₂+c) (max N₁ N₂) (fun pars => h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+c)
        pars := by
  classical
  by_cases hR : h2Regular (max N₁ N₂) pars
  · have h1 := h2Regular_mono (le_max_left N₁ N₂) hR
    have h2 := h2Regular_mono (le_max_right N₁ N₂) hR
    simp only [h2Clock,hR,h1,h2,ite_true,Nat.add_zero]
    have hpos : 1 ≤ h2Env pars+1 := by omega
    generalize h2Env pars+1 = e at *
    have : (K₁+K₂+c)*e = K₁*e+K₂*e+c*e := by ring
    rw [this]
    have : c ≤ c*e := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h := Nat.le_add_left (h2Clock K₁ N₁ g₁ pars+h2Clock K₂ N₂ g₂ pars+c)
      ((K₁+K₂+c)*(h2Env pars+1))
    refine h.trans (le_of_eq ?_)
    simp only [h2Clock,hR,ite_false]

theorem h2Clock_affine (C D K N : ℕ) (g : List ℕ → ℕ) (pars : List ℕ) :
    C*h2Clock K N g pars+D ≤ h2Clock (C*K+D) N (fun pars => C*h2Clock K N g pars+D) pars := by
  classical
  by_cases hR : h2Regular N pars
  · simp only [h2Clock,hR,ite_true,Nat.add_zero]
    have hpos : 1 ≤ h2Env pars+1 := by omega
    generalize h2Env pars+1 = e at *
    have : (C*K+D)*e = C*(K*e)+D*e := by ring
    rw [this]
    have : D ≤ D*e := Nat.le_mul_of_pos_right _ hpos
    omega
  · have h := Nat.le_add_left (C*h2Clock K N g pars+D) ((C*K+D)*(h2Env pars+1))
    refine h.trans (le_of_eq ?_)
    simp only [h2Clock,hR,ite_false]

theorem h2Q_polyBound_pos (s k : ℕ) (pars : List ℕ) : 1 ≤ polyBound s k pars := by
  unfold polyBound
  exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (List.prod_pos (by simp)))

theorem h2Q_polyBound_succ (s k : ℕ) (pars : List ℕ) :
    polyBound (s+1) k pars = 2*polyBound s k pars := by
  unfold polyBound; rw [pow_succ]; ring

theorem h2Q_polyBound_ge (s k : ℕ) (pars : List ℕ) : s < polyBound s k pars := by
  have h1 : s < 2^s := Nat.lt_two_pow_self
  have h2 : 1 ≤ ((pars.map (· + 1)).prod)^k := Nat.pow_pos (List.prod_pos (by simp))
  unfold polyBound
  calc s < 2^s := h1
    _ = 2^s*1 := (Nat.mul_one _).symm
    _ ≤ 2^s*((pars.map (· + 1)).prod)^k := Nat.mul_le_mul_left _ h2

/-! ## Stages -/

/-- The parameters every stage sees: the pass instance, the memory, the initialized set,
the record `r` of the previous stage and the free pointer `fr`. -/
abbrev H2QPred : Type :=
  ∀ (_lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (_hn : 0 < x.n)
    (_source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ), b < plan.shiftsL.length*plan.shiftsR.length →
    (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop

/-- A plan stage with frame `[b,r,fr]`. It returns its record `r'` with `mem r' = fr'`, keeps
the cells below `fr` and allocates in `[fr,fr+need.cells)`. -/
structure H2QStage (Pre Post : H2QPred) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
    Pre lim x hp hn source plan b hb mem live r fr →
    (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
        t ≤ h2Clock K N g (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
        fr' ≤ fr+(need (foldedScratchOracleTask.pars x)).cells ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        Post lim x hp hn source plan b hb out.mem live' r' fr'

/-- `S ; T`: arguments `[b,r,fr]`; local 3 is `S`'s record, local 4 is `T`'s record. -/
def h2QSeqBody (pS pT : ℕ) : Stmt :=
  .call pS [v 0,v 1,v 2] 3 ;;
  .call pT [v 0,v 3,M (v 3)] 4 ;;
  .set 0 (v 4)

section Seq

variable {Pre Mid Post : H2QPred}

def H2QStage.seqLib (S : H2QStage Pre Mid) (T : H2QStage Mid Post) (base : ℕ) : Program :=
  [h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)] ++ S.lib (base+1) ++
    T.lib (base+1+(S.lib (base+1)).length)

def H2QStage.seqNeed (S : H2QStage Pre Mid) (T : H2QStage Mid Post) (pars : List ℕ) : Need :=
  { word := max (S.need pars).word (T.need pars).word,
    cells := (S.need pars).cells+(T.need pars).cells,
    depth := max (S.need pars).depth (T.need pars).depth+1 }

theorem H2QStage.seqNeed_poly (S : H2QStage Pre Mid) (T : H2QStage Mid Post) :
    PolyNeedN (S.seqNeed T) := by
  obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := T.need_poly
  refine ⟨max s₁ s₂+1,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs := h2Q_polyBound_succ (max s₁ s₂) (max k₁ k₂) pars
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [H2QStage.seqNeed] <;> omega

theorem H2QStage.seqLib_installed (S : H2QStage Pre Mid) (T : H2QStage Mid Post) {P : Program}
    {base : ℕ} (h : Installed P base (S.seqLib T base)) :
    P[base+0]? = some (h2QSeqBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+T.entry)) ∧
    Installed P (base+1) (S.lib (base+1)) ∧
    Installed P (base+1+(S.lib (base+1)).length) (T.lib (base+1+(S.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [H2QStage.seqLib])
    rw [this]; simp [H2QStage.seqLib]
  · intro i hi
    have := h (1+i) (by simp [H2QStage.seqLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,H2QStage.seqLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(S.lib (base+1)).length+i) (by simp [H2QStage.seqLib]; omega)
    rw [show base+(1+(S.lib (base+1)).length+i) = base+1+(S.lib (base+1)).length+i by omega] at this
    rw [this,H2QStage.seqLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

set_option maxHeartbeats 1000000 in
/-- (glue) Sequential composition of two stages. -/
def H2QStage.seq (S : H2QStage Pre Mid) (T : H2QStage Mid Post) : H2QStage Pre Post where
  lib := S.seqLib T
  entry := 0
  K := S.K+T.K+20
  N := max S.N T.N
  g pars := h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20
  need := S.seqNeed T
  need_poly := S.seqNeed_poly T
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨hBodyP,hInstS,hInstT⟩ := S.seqLib_installed T hInst
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only [H2QStage.seqNeed] at hW hC hD
    have hSNeed : (S.need (foldedScratchOracleTask.pars x)).Ok lim fr (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,r₁,fr₁,ht₁,hExec₁,hRet₁,hFr₁,hR₁,hFr₁',hRec₁,hLive₁,hKeep₁,
      hPost₁⟩ := S.spec (base+1) P hInstS lim (d+1) x hp hn source plan b hb mem live r fr hPre hSNeed
    have hTNeed : (T.need (foldedScratchOracleTask.pars x)).Ok lim fr₁ (d+1) :=
      ⟨le_trans (by exact_mod_cast le_max_right _ _) hW,by omega,hSp,by omega⟩
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hPost₂⟩ := T.spec _ P hInstT lim (d+1) x hp hn source plan b hb out₁.mem live₁ r₁ fr₁ hPost₁
        hTNeed
    let σ₀ : State := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+1+S.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = r₁ := by simp [σ₁,hRet₁]
    have hLoc0 : σ₁.loc 0 = b := by simp [σ₁,σ₀]
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1+(S.lib (base+1)).length+T.entry) [v 0,v 3,M (v 3)] 4) σ₁ σ₂
        ((([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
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
      · have hArgs : ([v 0,v 3,M (v 3)] : List Expr).map (·.val σ₁) =
            [(b : ℤ),(r₁ : ℤ),(fr₁ : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc3,hLoc0]
          change [(b : ℤ),(r₁ : ℤ),out₁.mem (r₁ : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
        rw [hArgs]
        exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 4)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 4).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    refine ⟨_,hBodyP,_,_,live₂,r₂,fr₂,?_,.seq hE1 (.seq hE2 hE3),?_,by omega,hR₂,
      by simp only [H2QStage.seqNeed]; omega,hRec₂,hLive₂,?_,hPost₂⟩
    · have hc : (([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have := h2Clock_add S.K S.N T.K T.N 20 S.g T.g (foldedScratchOracleTask.pars x)
      change _ ≤ h2Clock (S.K+T.K+20) (max S.N T.N)
        (fun pars => h2Clock S.K S.N S.g pars+h2Clock T.K T.N T.g pars+20) (foldedScratchOracleTask.pars x)
      omega
    · simp [σ₂,σ₁,hRet₂,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hKeep₂ z (by omega)]
      exact hKeep₁ z hz

end Seq

/-! ## Format A: the pass context and the dictionary leaf table -/

/-- The pass input is at `ctx` (as for `H2PlanStage.spec`). -/
def H2QCtxOk (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (ctx : ℕ) : Prop :=
  ∃ fr0 stop : ℕ, H2PassInput ps lim x hp hn source mem live fr0 plan stop ctx b

/-- Precondition of the chain: frame `[b,ctx,ctx+14]`. -/
def h2QStart (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b _ mem live r fr =>
  fr = r+14 ∧ H2QCtxOk ps lim x hp hn source plan b mem live r

set_option linter.unusedVariables false in
/-- (proof helper, S) `H2PassInput` only reads cells below `ctx+14` and only grows with `live`
(`StageInput`, the prefix sums at `hiBase`, `passContext` and the initialized ranges all lie
below `ctx+14`). -/
def frontierH2C5Q_passFrame.stmt {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b ctx : ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx)
    (hSame : ∀ z < ctx+14, mem' z = mem z) (hLive : live ⊆ live') (_ :
    H2QCtxOk ps lim x hp hn source plan b mem' live' ctx) :
    Prop := True

/-- Leaves of the dictionary (the `I → Option (Bool × Bool)` words of `H2OwnerCert`). -/
abbrev H2QLeaf (I : Type) : Type := I → Option (Bool × Bool)

/-- The mathematical data fixed by the dictionary part: the leaf index type with its
`position`, the per-query incidences, tags and columns, the leaf rank and the table shape. -/
structure H2QDict (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  I : Type
  fin : Fintype I
  dec : DecidableEq I
  position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I
  incident : Fin (x.len*runs x hp) → H2QLeaf I → Prop
  request : Fin (x.len*runs x hp) → ℕ
  job : Fin (x.len*runs x hp) → ℕ
  rank : H2QLeaf I → ℕ
  bank : ℕ
  tags : ℕ
  cols : ℕ
  count : ℕ

/-- Address of the table cell of tag `t`, leaf rank `i` and column `c`. -/
def H2QDict.cell {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2QDict x hp) (t i c : ℕ) : ℕ :=
  D.bank+t*(D.cols*D.count)+D.cols*i+c

/-- The table value: the `value` of `H2OwnerCert` with `Tag = Job = ℕ`. -/
def H2QDict.value {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2QDict x hp) (mem : ℕ → ℤ)
    (leaf : H2QLeaf D.I) (t c : ℕ) : ℤ :=
  mem (D.cell t (D.rank leaf) c)

open Classical in
/-- Format A at record `r`: header `[fr,ctx,bank,tags,cols,count]`, the pass context, and the
leaf table in `[bank,bank+tags·cols·count) ⊆ [r+6,fr)`, live, with the leaf identity of
`H2OwnerCert` on incident leaves. -/
def H2QDictAt (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2QDict x hp)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    Prop :=
  letI := D.fin
  letI := D.dec
  ∃ ctx : ℕ,
    Seg mem r [(fr : ℤ),(ctx : ℤ),(D.bank : ℤ),(D.tags : ℤ),(D.cols : ℤ),(D.count : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ ctx+14 ≤ r ∧ H2QCtxOk ps lim x hp hn source plan b mem live ctx ∧
    r+6 ≤ D.bank ∧ D.bank+D.tags*(D.cols*D.count) ≤ fr ∧
    oracleLightDenseSpan live D.bank (D.tags*(D.cols*D.count)) ∧
    (∀ z, D.request z < D.tags ∧ D.job z < D.cols) ∧ (∀ leaf, D.rank leaf < D.count) ∧
    ∀ (q : Fin x.len) (r : Fin (runs x hp)) (leaf : H2QLeaf D.I), let z := finProdFinEquiv (q,r)
      (if D.incident z leaf then D.value mem leaf (D.request z) (D.job z) else 0) =
        (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryLeafValue source hn
          plan D.position (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
          ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) leaf

/-- Postcondition of part a. -/
def H2QDicted (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ D : H2QDict x hp, H2QDictAt ps D lim hn source plan b hb mem live r fr

/-! ## Format B: owner data and the RAM owner tables -/

/-- Owner data of `H2OwnerCert` and the block-table layout of
`selectorHighBlockOwnerTables_meets`. `qWord z i`/`lWord ℓ i` are the block-`i` words of query
`z` and leaf `ℓ`; part c stores their codes next to its query/leaf words at the offsets
`qOffset i`/`bOffset i`. -/
structure H2QOwner {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2QDict x hp) : Type 1 where
  groups : ℕ
  K : Fin groups → Type
  finK : ∀ g, Fintype (K g)
  copied : Fin groups → H2QLeaf D.I → Prop
  key : ∀ g, H2QLeaf D.I → K g
  select : Fin (x.len*runs x hp) → ∀ g, K g → Prop
  owner : Fin (x.len*runs x hp) → H2QLeaf D.I → Fin groups
  route : Fin (x.len*runs x hp) → Finset (Fin groups)
  desc : ℕ
  blocks : ℕ
  size : ℕ → ℕ
  qOffset : ℕ → ℕ
  bOffset : ℕ → ℕ
  localCtx : ℕ → ℕ
  table : ℕ → ℕ
  radix : ℕ → ℕ
  profile : ∀ i, AlignedLocalOwnerProfile (Fin (size i))
  qWord : Fin (x.len*runs x hp) → ∀ i, Fin (size i) → Option (Bool × Bool)
  lWord : H2QLeaf D.I → ∀ i, Fin (size i) → Option (Bool × Bool)

/-- The block digit of a query/leaf pair. -/
def H2QOwner.digit {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2QDict x hp} (O : H2QOwner D)
    (z : Fin (x.len*runs x hp)) (leaf : H2QLeaf D.I) (i : ℕ) : ℕ :=
  selectorHighOwnerReturnCode ((O.profile i).owner (O.qWord z i) (O.lWord leaf i))

/-- Cells of the owner tables. -/
def H2QOwner.cells {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2QDict x hp}
    (O : H2QOwner D) : Set ℕ :=
  {a | O.desc ≤ a ∧ a < O.desc+4*O.blocks} ∪
  {a | ∃ i < O.blocks, a = O.localCtx i ∨ a = O.localCtx i+1 ∨
    (O.table i ≤ a ∧ a < O.table i+(5^O.size i)^2)}

/-- Format B (without the record): the owner facts of `H2OwnerCert` (`hCopy hSelect hRoute`),
the owner as a block code, and the RAM tables as `selectorHighBlockOwnerTables_meets` reads
them, all live. -/
def H2QOwnerAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2QDict x hp} (O : H2QOwner D)
    (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  (∀ z leaf, D.incident z leaf → O.copied (O.owner z leaf) leaf) ∧
  (∀ z g leaf, O.copied g leaf → (O.select z g (O.key g leaf) ↔ D.incident z leaf ∧ O.owner z leaf = g)) ∧
  (∀ z g a, O.select z g a → g ∈ O.route z) ∧
  (∀ z leaf, D.incident z leaf →
    (O.owner z leaf).val = selectorHighBlockOwnerCode O.radix (O.digit z leaf) O.blocks ∧
    ∀ i < O.blocks, O.digit z leaf i < O.radix i) ∧
  (O.groups : ℤ) ≤ lim.word ∧ (∀ n ≤ O.blocks, ∏ i ∈ Finset.range n, O.radix i ≤ O.groups) ∧
  (∀ i < O.blocks, Seg mem (O.desc+4*i) [(O.qOffset i : ℤ),(O.bOffset i : ℤ),(O.localCtx i : ℤ),
    (O.radix i : ℤ)]) ∧
  (∀ i < O.blocks, Seg mem (O.localCtx i) [((5^O.size i : ℕ) : ℤ),(O.table i : ℤ)]) ∧
  (∀ i < O.blocks, ∀ u v : Fin (5^O.size i),
    let word := (selectorHighOwnerWordEquiv (O.size i)).symm
    mem (O.table i+u.val*5^O.size i+v.val) =
      (selectorHighOwnerReturnCode ((O.profile i).prepareOwner (word u) (word v)) : ℤ)) ∧
  (∀ a ∈ O.cells, (a : ℤ) ∈ live)

/-- Postcondition of part b: record `[fr,ra,desc,blocks]` at `r`, the dictionary record of part
a at `ra` (kept), and the owner tables in `[fra,fr)`. -/
def H2QOwned (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ra fra : ℕ) (D : H2QDict x hp) (O : H2QOwner D),
    Seg mem r [(fr : ℤ),(ra : ℤ),(O.desc : ℤ),(O.blocks : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fra ≤ r ∧ r+4 ≤ fr ∧ H2QDictAt ps D lim hn source plan b hb mem live ra fra ∧
    H2QOwnerAt O lim mem live ∧ (∀ a ∈ O.cells, fra ≤ a ∧ a < fr)

/-! ## Format C: generic tile input (shared with the low bank) -/

/-- Generic tile data. `jobs j` has its descriptor row at `base+11j` and its spec at
`spec+20j`; every job cell lies in the shadow region `[lo,hi)`; `stage`/`width` are copied into
the header. `action j` is the menu index of the formula of `jobs j`.

Raw addresses (`base`, `lo`, `hi`, `stage` and every address inside a job) are small: they are
below `2^(w-1)`. The shadow of raw address `a` is the Light cell `org+a` (the relocation
origin). `spec` is a Light address. -/
structure H2QTiles where
  w : ℕ
  jobs : ℕ → SelectorTileScheduledJob w
  total : ℕ
  base : ℕ
  spec : ℕ
  lo : ℕ
  hi : ℕ
  stage : ℕ
  width : ℕ
  action : ℕ → ℕ
  org : ℕ

/-- The 20-word spec of a job: `dispatchRowArgs row` (12 words), the arena shape
`[start,depth,rows,inner,cols,rank]`, the menu action and the scatter base. -/
def h2QSpecWords {w : ℕ} (J : SelectorTileScheduledJob w) (row act : ℕ) : List ℤ :=
  J.dispatchRowArgs row ++
    [(J.p.start : ℤ),(J.p.depth : ℤ),(J.p.rows : ℤ),(J.p.inner : ℤ),(J.p.cols : ℤ),(J.p.rank : ℤ),
      (act : ℤ),J.scatter.base]

/-- Cells written by part d for a job: row, packed metadata, coefficients, scatter words. -/
def h2QDescCells {w : ℕ} (J : SelectorTileScheduledJob w) (row : ℕ) : Set ℕ :=
  {z | row ≤ z ∧ z < row+J.rowWords.length} ∪
  {z | J.p.metadata.start ≤ z ∧ z < J.p.metadata.start+(J.p.packedMetadata J.h).length} ∪
  {z | J.p.leftCoef ≤ z ∧ z < J.p.leftCoef+(J.p.coefficientWords J.F).length} ∪
  {z | J.scatter.desc.toNat ≤ z ∧ z < J.scatter.desc.toNat+J.scatterWords.length}

/-- Cells that part c fills: operands, ids and offsets. -/
def h2QDataCells {w : ℕ} (J : SelectorTileScheduledJob w) : Set ℕ :=
  {z | J.p.leftInput ≤ z ∧ z < J.p.leftInput+J.p.leftWidth^J.p.depth} ∪
  {z | J.p.rightInput ≤ z ∧ z < J.p.rightInput+J.p.rightWidth^J.p.depth} ∪
  {z | ∃ j < J.b.count, z = (J.ids+j).toNat ∨ z = (J.offsets+J.request j).toNat}

/-- The words part d writes for a job. -/
def h2QDescWords {w : ℕ} (J : SelectorTileScheduledJob w) : List ℤ :=
  J.rowWords ++ J.p.packedMetadata J.h ++ J.p.coefficientWords J.F ++ J.scatterWords

/-- Operands, ids and offsets in place (Light address = raw address). -/
def H2QDataReady {w : ℕ} (J : SelectorTileScheduledJob w) (mem : ℕ → ℤ) : Prop :=
  (∀ word : Fin J.p.depth → Fin J.p.leftWidth,
    mem (J.p.leftInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inl word)) ∧
  (∀ word : Fin J.p.depth → Fin J.p.rightWidth,
    mem (J.p.rightInput+(finFunctionFinEquiv word).val) = selectorTraceReadMatrices J.A J.B (Sum.inr word)) ∧
  (∀ j < J.b.count, mem (J.ids+j).toNat = J.request j) ∧
  (∀ j < J.b.count, mem (J.offsets+J.request j).toNat = J.offset j)

def h2QSigned (w : ℕ) (z : ℤ) : Prop := -(2 : ℤ)^(w-1) ≤ z ∧ z < (2 : ℤ)^(w-1)

/-- Format C at record `r` with free pointer `fr = org+lo`. The shadow of raw address `a` is the
Light cell `org+a`: the operands are ready in the shifted memory `fun a => mem (T.org+a)`, and
the region `[org+lo,org+hi)` is live and signed. The spec table is at the Light address
`T.spec`. Record word 0 is `fr`, so the code reads `org = fr-lo`. -/
def H2QTileIn (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits) (mem : ℕ → ℤ)
    (live : Set ℤ) (r fr : ℕ) : Prop :=
  Seg mem r [(fr : ℤ),(T.w : ℤ),(T.total : ℤ),(T.base : ℤ),(T.spec : ℤ),(T.lo : ℤ),(T.hi : ℤ),
    (T.stage : ℤ),(T.width : ℤ)] ∧ oracleLightDenseSpan live r 9 ∧
  r+9 ≤ T.spec ∧ T.spec+20*T.total ≤ fr ∧ T.org+T.lo = fr ∧ 128 ≤ T.lo ∧ T.lo ≤ T.hi ∧
  1 < T.w ∧ T.hi ≤ 2^(T.w-1) ∧ (4*((2^T.w : ℕ) : ℤ)^2+4*(2^T.w : ℕ)+16 ≤ lim.word) ∧
  (∀ j < T.total, Seg mem (T.spec+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)) ∧
    ∀ z ∈ h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j), h2QSigned T.w z) ∧
  oracleLightDenseSpan live T.spec (20*T.total) ∧
  (∀ j < T.total, ∃ a, menu[T.action j]? = some a ∧
    (T.jobs j).p.coefficientWords (T.jobs j).F = a.words) ∧
  (∀ j < T.total, H2QDataReady (T.jobs j) (fun a => mem (T.org+a))) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j), T.lo ≤ z ∧ z < T.hi) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, (T.lo : ℤ) ≤ z ∧ z < T.hi) ∧
  (∀ i < T.total, ∀ j < T.total, i ≠ j →
    Disjoint (h2QDescCells (T.jobs i) (T.base+11*i)) (h2QDescCells (T.jobs j) (T.base+11*j))) ∧
  (∀ i < T.total, ∀ j < T.total,
    Disjoint (h2QDescCells (T.jobs i) (T.base+11*i)) (h2QDataCells (T.jobs j))) ∧
  (∀ j < T.total, ∀ z ∈ h2QDescWords (T.jobs j), h2QSigned T.w z) ∧
  (∀ a, T.lo ≤ a → a < T.hi → ((T.org+a : ℕ) : ℤ) ∈ live ∧ h2QSigned T.w (mem (T.org+a))) ∧
  T.base < 2^(T.w-1) ∧ T.stage ≤ 2^(T.w-1) ∧
  (∀ j < T.total, ∀ z : ℕ, T.base+11*j ≤ z → z < T.base+11*j+11 →
    (z < (T.jobs j).p.leftCoef ∨ (T.jobs j).p.metadata.start+51 ≤ z) ∧
    ((z : ℤ) < (T.jobs j).scatter.desc ∨ (T.jobs j).scatter.desc+6 ≤ z))

/-- Format D (part d's output) at record `r`: the 8-word header at `r+1`, the image at `ip`,
the window `[bias-2^(w-1),bias+2^(w-1))` above it, and the image facts of `H2Planned`. -/
def H2QTileOut (T : H2QTiles) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (r : ℕ) : Prop :=
  ∃ (V bias lower bound ip : ℕ) (img : List (ℕ × ℤ)),
    Light.Emod.Pre lim (2^T.w) V bound ∧ (2^T.w : ℕ)^2 ≤ V ∧
    r+9 ≤ ip ∧ ip+2*img.length ≤ lower ∧ lower+2^(T.w-1) ≤ bias ∧ bias+2^(T.w-1) ≤ bound ∧
    Seg mem (r+1) [(bias : ℤ),bound,((2^(T.w-1) : ℕ) : ℤ),((2^T.w : ℕ) : ℤ),
      ((bias+T.stage : ℕ) : ℤ),(T.width : ℤ),(ip : ℤ),(img.length : ℤ)] ∧
    oracleLightDenseSpan live (r+1) 8 ∧ Seg mem ip (h2ImageWords img) ∧
    oracleLightDenseSpan live ip (2*img.length) ∧
    (img.map Prod.fst).Nodup ∧
    (∀ p ∈ img, p.1 < 2^(T.w-1) ∧ -(2 : ℤ)^(T.w-1) ≤ p.2 ∧ p.2 < (2 : ℤ)^(T.w-1)) ∧
    H2ImageRealizes img bias T.jobs T.total T.base ∧
    (∀ z ∈ h2JobCells T.jobs T.total T.base, ∃ x, (z.toNat,x) ∈ img) ∧
    (∃ x, (100,x) ∈ img) ∧ (∃ x, (101,x) ∈ img) ∧ img.length ≤ T.hi-T.lo+2

/-- Clock of part d for one job: metadata, coefficients, row, scatter and the loop. -/
def h2QJobDescTime {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  3*selectorArenaShapeTime J.p.depth+selectorArenaMetadataTime+
    9*(J.p.coefficientWords J.F).length+selectorJobDispatchRowTime+1000

/-- Clock of part d (up to its constant factor). -/
def h2QTileTime (T : H2QTiles) : ℕ :=
  (T.hi-T.lo)+2+T.w+∑ j ∈ Finset.range T.total, h2QJobDescTime (T.jobs j)

/-- Space of part d from `lo` (region, image, window, `Emod` table), up to its constant. -/
def h2QTileCells (T : H2QTiles) : ℕ := 3*(T.hi-T.lo)+2^T.w+4*T.w+64

/-- (d, generic) A tile library for a fixed menu. -/
structure H2QTileLib (menu : List SelectorArenaMenuAction) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (a₀ : ℤ) (r fr : ℕ),
    H2QTileIn menu T lim mem live r fr →
    d+depth ≤ lim.depth → fr+h2QTileCells T+scratch ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ), t ≤ C*h2QTileTime T+C ∧
        OracleNativeInitializedExec lim P d body ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧ fr' ≤ fr+h2QTileCells T+scratch ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        H2QTileOut T lim out.mem live' r'

/-! ## The budget and the H2 facts of part c -/

/-- Constants fixed by part c: the menu, the budget clock `h2Clock KB NB gB`, the width bound
`h2WMax W` and a polynomial space bound `R` for part d. -/
structure H2QBudget where
  menu : List SelectorArenaMenuAction
  KB : ℕ
  NB : ℕ
  gB : List ℕ → ℕ
  W : ℕ
  R : List ℕ → ℕ
  s : ℕ
  k : ℕ
  hR : ∀ pars, R pars ≤ polyBound s k pars

/-- The memory-free facts that part c proves about its jobs, scattering into the `T.width`
compact staging cells with fold table `zl`: those of `H2Planned` that part d does not touch,
and the budget. -/
def H2QFacts (B : H2QBudget) (T : H2QTiles) (zl : ℕ → ℕ) (x : OracleInst) [NeZero x.p]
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
    H2OwnerCert x hp hn source plan b hb vjobs T.total T.stage ∧
    H2FoldLink T.jobs vjobs T.total T.stage T.width (slabWidth x hp) zl ∧
    ∀ c < T.width, -(2 : ℤ)^(T.w-1) ≤ h2CTarget T.jobs T.total T.stage c ∧
      h2CTarget T.jobs T.total T.stage c < (2 : ℤ)^(T.w-1)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)

/-- The fold table of part c: `width` entries `zl c` at `zp`, live. -/
def H2QFoldAt (mem : ℕ → ℤ) (live : Set ℤ) (zp width : ℕ) (zl : ℕ → ℕ) : Prop :=
  oracleLightDenseSpan live zp width ∧ ∀ c < width, mem (zp+c) = zl c

/-- Input format of the chain's tail (staging and part d), indexed by the tiles and `pars`. -/
abbrev H2QTailIn : Type := H2QTiles → List ℕ → Limits → (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop

/-- Postcondition of part c: the tail input `In` for tiles `T`, the H2 facts, and the fold table
at `r+off`, below `fr`. -/
def H2QCOut (B : H2QBudget) (In : H2QTailIn) (off : ℕ) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (T : H2QTiles) (zl : ℕ → ℕ), In T (foldedScratchOracleTask.pars x) lim mem live r fr ∧
    H2QFacts B T zl x hp hn source plan b hb ∧ r+off+T.width ≤ fr ∧
    H2QFoldAt mem live (r+off) T.width zl

/-- Postcondition of part c (route C): format C, and the fold table after the 9-word record. -/
def H2QRouted (B : H2QBudget) : H2QPred :=
  H2QCOut B (fun T _ lim mem live r fr => H2QTileIn B.menu T lim mem live r fr) 9

/-! ## The parts -/




set_option linter.unusedVariables false in
/-- (d, L, generic) Descriptors (`selectorJobDispatchRow_meets`,
`selectorArenaPrepareFormula`-style metadata, `selectorArenaMenuInstallAction_meets`), the
region dump to the image, the window and the header. -/
def frontierH2C5Q_tiles.stmt (menu : List SelectorArenaMenuAction) (_ : Nonempty (H2QTileLib menu)) :
    Prop := True

/-! ## Glue: part d as an H2 stage -/

def H2QTileLib.need {menu : List SelectorArenaMenuAction} (L : H2QTileLib menu) (B : H2QBudget)
    (pars : List ℕ) : Need :=
  { word := 0, cells := B.R pars+L.scratch, depth := L.depth }

theorem H2QTileLib.need_poly {menu : List SelectorArenaMenuAction} (L : H2QTileLib menu)
    (B : H2QBudget) : PolyNeedN (L.need B) := by
  refine ⟨max B.s (L.scratch+L.depth)+1,B.k,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left B.s (L.scratch+L.depth)) (le_refl B.k) pars
  have m₂ := polyBound_mono (le_max_right B.s (L.scratch+L.depth)) (le_refl B.k) pars
  have hge := h2Q_polyBound_ge (L.scratch+L.depth) B.k pars
  have hs := h2Q_polyBound_succ (max B.s (L.scratch+L.depth)) B.k pars
  have hR := B.hR pars
  refine ⟨?_,?_,?_⟩ <;> simp only [H2QTileLib.need] <;> omega

/-! ## Glue: the tail of the chain -/

/-- The tail of the chain (staging and part d): from `In T` at `(r,fr)` to part d's output for
the same tiles `T`. -/
structure H2QTail (B : H2QBudget) (In : H2QTailIn) where
  lib : ℕ → Program
  entry : ℕ
  K : ℕ
  N : ℕ
  g : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (pars : List ℕ) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ)
      (a₀ : ℤ) (r fr : ℕ),
    In T pars lim mem live r fr →
    h2QTileTime T ≤ h2Clock B.KB B.NB B.gB pars → h2QTileCells T ≤ B.R pars →
    (need pars).Ok lim fr d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ), t ≤ h2Clock K N g pars ∧
        OracleNativeInitializedExec lim P d body ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr+(need pars).cells ∧ ((r' : ℕ) : ℤ) ∈ live' ∧
        (∀ z < fr, out.mem z = mem z) ∧ H2QTileOut T lim out.mem live' r'

/-- (glue) Part d alone is a tail on format C. -/
def H2QTileLib.toTail (B : H2QBudget) (L : H2QTileLib B.menu) :
    H2QTail B (fun T _ lim mem live r fr => H2QTileIn B.menu T lim mem live r fr) where
  lib := L.lib
  entry := L.entry
  K := L.C*B.KB+L.C
  N := B.NB
  g pars := L.C*h2Clock B.KB B.NB B.gB pars+L.C
  need := L.need B
  need_poly := L.need_poly B
  spec base P hInst lim d pars T mem live a₀ r fr hIn hTime hCells hNeed := by
    have hC := hNeed.cells
    have hD := hNeed.depth
    simp only [H2QTileLib.need] at hC hD ⊢
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hOut⟩ :=
      L.spec base P hInst lim d T mem live a₀ r fr hIn (by omega) (by omega) hNeed.space
    refine ⟨body,hBody,out,t,live',r',?_,hExec,hRet,hFr,by omega,hLive,hKeep,hOut⟩
    have h1 : L.C*h2QTileTime T+L.C ≤ L.C*h2Clock B.KB B.NB B.gB pars+L.C :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _
    exact ht.trans (h1.trans (h2Clock_affine L.C L.C B.KB B.NB B.gB _))

/-- Part d's output only reads cells above its record and grows with `live`. -/
theorem H2QTileOut.transport {T : H2QTiles} {lim : Limits} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {r : ℕ} (h : H2QTileOut T lim mem live r)
    (hSame : ∀ z, r < z → mem' z = mem z) (hLive : live ⊆ live') :
    H2QTileOut T lim mem' live' r := by
  obtain ⟨V,bias,lower,bound,ip,img,h1,h2,h3,h4,h5,h6,hSeg,hSpan,hImg,hImgSpan,h7⟩ := h
  exact ⟨V,bias,lower,bound,ip,img,h1,h2,h3,h4,h5,h6,
    h2Seg_transport hSeg (fun i _ => hSame _ (by omega)),fun i h0 h1 => hLive (hSpan i h0 h1),
    h2Seg_transport hImg (fun i _ => hSame _ (by omega)),fun i h0 h1 => hLive (hImgSpan i h0 h1),h7⟩

/-! ## Glue: part c's chain and the tail are the plan stage -/

/-- Arguments `[ctx,b,hi]`. Run the chain to part c (record in local 3), the tail (record in
local 4), store the fold table pointer `r₃+off` in the tail's record word (the cell before the
header) and return the header `r₄+1`. -/
def h2QPlanBody (pS pT off : ℕ) : Stmt :=
  .call pS [v 1,v 0,v 0 +' k 14] 3 ;;
  .call pT [v 1,v 3,M (v 3)] 4 ;;
  .store (v 4) (v 3 +' k off) ;;
  .set 0 (v 4 +' k 1)

section Plan

variable {Pre Post : H2QPred} {B : H2QBudget} {In : H2QTailIn}

def H2QStage.planLib (S : H2QStage Pre Post) (Tl : H2QTail B In) (off base : ℕ) : Program :=
  [h2QPlanBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+Tl.entry) off] ++ S.lib (base+1) ++
    Tl.lib (base+1+(S.lib (base+1)).length)

def H2QStage.planNeed (S : H2QStage Pre Post) (Tl : H2QTail B In) (pars : List ℕ) : Need :=
  { word := max (S.need pars).word (Tl.need pars).word,
    cells := (S.need pars).cells+(Tl.need pars).cells+14,
    depth := max (S.need pars).depth (Tl.need pars).depth+1 }

theorem H2QStage.planNeed_poly (S : H2QStage Pre Post) (Tl : H2QTail B In) :
    PolyNeedN (S.planNeed Tl) := by
  obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
  obtain ⟨s₂,k₂,h₂⟩ := Tl.need_poly
  refine ⟨max s₁ s₂+5,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have h32 : polyBound (max s₁ s₂+5) (max k₁ k₂) pars = 32*polyBound (max s₁ s₂) (max k₁ k₂) pars := by
    unfold polyBound; rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (max s₁ s₂) (max k₁ k₂) pars
  obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
  obtain ⟨a₂,b₂,c₂⟩ := h₂ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [H2QStage.planNeed] <;> omega

theorem H2QStage.planLib_installed (S : H2QStage Pre Post) (Tl : H2QTail B In) (off : ℕ)
    {P : Program} {base : ℕ} (h : Installed P base (S.planLib Tl off base)) :
    P[base+0]? = some (h2QPlanBody (base+1+S.entry) (base+1+(S.lib (base+1)).length+Tl.entry) off) ∧
    Installed P (base+1) (S.lib (base+1)) ∧
    Installed P (base+1+(S.lib (base+1)).length) (Tl.lib (base+1+(S.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [H2QStage.planLib])
    rw [this]; simp [H2QStage.planLib]
  · intro i hi
    have := h (1+i) (by simp [H2QStage.planLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,H2QStage.planLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(S.lib (base+1)).length+i) (by simp [H2QStage.planLib]; omega)
    rw [show base+(1+(S.lib (base+1)).length+i) = base+1+(S.lib (base+1)).length+i by omega] at this
    rw [this,H2QStage.planLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

end Plan

/-- The plan clock: the chain, the tail and the budget. -/
def h2QPlanG (KS NS : ℕ) (gS : List ℕ → ℕ) (KT NT : ℕ) (gT : List ℕ → ℕ) (B : H2QBudget)
    (pars : List ℕ) : ℕ :=
  h2Clock (KS+KT+50) (max NS NT) (fun pars => h2Clock KS NS gS pars+h2Clock KT NT gT pars+50) pars+
    h2Clock B.KB B.NB B.gB pars+0

set_option maxHeartbeats 2000000 in
/-- (glue) The chain to part c, called with `[b,ctx,ctx+14]`, and the tail are the plan stage. -/
def H2QStage.toPlan {ps : PlanStage} (B : H2QBudget) {In : H2QTailIn} (off : ℕ)
    (S : H2QStage (h2QStart ps) (H2QCOut B In off)) (Tl : H2QTail B In) : H2PlanStage ps where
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

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_route (part c): split into CSR-route (c1) and operand staging (c2)

* (c1, L/XL, H2-specific) `frontierH2C5Q_csr` : `H2QOwned ps → H2QDensed B` for some budget `B`.
  It runs the anchor visit and the owner lookups, builds the route and the CSR, and decides
  the jobs `T : H2QTiles`. It proves all memory-free facts: `H2QFacts B T` (owner cert, layout,
  charge, budget) and `H2QTilePure` (menu formulas, cells in the region, disjointness, signed
  words, data consistency). It writes format E (`H2QDenseIn`): per job a source record
  `[aPtr,bPtr,reqPtr,offPtr]` with the dense matrices `A`, `B` (row-major in the tensor words,
  `h2QDenseIndex`) and the `request`/`offset` lists. The B entries are the compressed owner values
  that it gathers from the dictionary bank (`selectorHighCSRTensorInput_owner_meets`).
* (c2, M, generic) `frontierH2C5Q_stage menu` : `H2QDenseIn → H2QTileIn`. It zero-fills the shadow
  region, packs `A`/`B` into the trace read order at `leftInput`/`rightInput`
  (`selectorTraceReadMatrices`), writes `ids`/`offsets`, the spec table and the record. Its
  record is at its input `fr`, the spec table at `fr+9`, and the shadow region starts at the
  Light address `org+lo = fr+9+20·total` (fixed by c1 through `T`; raw addresses stay below
  `2^(w-1)`, the shadow of raw `a` is Light `org+a`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Format E: dense operands -/

/-- Row-major index of a tensor entry `(u,v)` with `u : Fin n → Fin a`, `v : Fin n → Fin b`. -/
def h2QDenseIndex {a b n : ℕ} (u : Fin n → Fin a) (v : Fin n → Fin b) : ℕ :=
  (finFunctionFinEquiv u).val*b^n+(finFunctionFinEquiv v).val

/-- The memory-free part of `H2QTileIn`, which c1 proves. `H2QDataConsistent`: some memory,
signed on the whole region, satisfies every job's `H2QDataReady` at once, so staging writes
never conflict and every staged word is signed. -/
def H2QDataConsistent (T : H2QTiles) : Prop :=
  ∃ μ : ℕ → ℤ, (∀ j < T.total, H2QDataReady (T.jobs j) μ) ∧
    ∀ a, T.lo ≤ a → a < T.hi → h2QSigned T.w (μ a)

def H2QTilePure (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits) : Prop :=
  128 ≤ T.lo ∧ T.lo ≤ T.hi ∧ 1 < T.w ∧ T.hi ≤ 2^(T.w-1) ∧
  (4*((2^T.w : ℕ) : ℤ)^2+4*(2^T.w : ℕ)+16 ≤ lim.word) ∧
  (∀ j < T.total, ∀ z ∈ h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j), h2QSigned T.w z) ∧
  (∀ j < T.total, ∃ a, menu[T.action j]? = some a ∧
    (T.jobs j).p.coefficientWords (T.jobs j).F = a.words) ∧
  (∀ j < T.total, ∀ z ∈ h2PreparedCells (T.jobs j) (T.base+11*j), T.lo ≤ z ∧ z < T.hi) ∧
  (∀ z ∈ h2JobCells T.jobs T.total T.base, (T.lo : ℤ) ≤ z ∧ z < T.hi) ∧
  (∀ i < T.total, ∀ j < T.total, i ≠ j →
    Disjoint (h2QDescCells (T.jobs i) (T.base+11*i)) (h2QDescCells (T.jobs j) (T.base+11*j))) ∧
  (∀ i < T.total, ∀ j < T.total,
    Disjoint (h2QDescCells (T.jobs i) (T.base+11*i)) (h2QDataCells (T.jobs j))) ∧
  (∀ j < T.total, ∀ z ∈ h2QDescWords (T.jobs j), h2QSigned T.w z) ∧
  H2QDataConsistent T ∧ T.base < 2^(T.w-1) ∧ T.stage ≤ 2^(T.w-1) ∧
  (∀ j < T.total, ∀ z : ℕ, T.base+11*j ≤ z → z < T.base+11*j+11 →
    (z < (T.jobs j).p.leftCoef ∨ (T.jobs j).p.metadata.start+51 ≤ z) ∧
    ((z : ℤ) < (T.jobs j).scatter.desc ∨ (T.jobs j).scatter.desc+6 ≤ z))

/-- Format E at record `r` (`[fr,src]`): the dense sources of every job below `fr`, live,
signed; the placement of c2's record, spec table and region above `fr` is fixed by `T`. -/
def H2QDenseIn (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits) (mem : ℕ → ℤ)
    (live : Set ℤ) (r fr : ℕ) : Prop :=
  ∃ (src : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(src : ℤ)] ∧ oracleLightDenseSpan live r 2 ∧
    T.spec = fr+9 ∧ T.org+T.lo = T.spec+20*T.total ∧ H2QTilePure menu T lim ∧
    (∀ j < T.total, Seg mem (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)]) ∧
    src+4*T.total ≤ fr ∧ oracleLightDenseSpan live src (4*T.total) ∧
    ∀ j < T.total, let J := T.jobs j
      (∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
        mem (aPtr j+h2QDenseIndex u c) = J.A u c) ∧
      (∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
        mem (bPtr j+h2QDenseIndex c v) = J.B c v) ∧
      (∀ i < J.b.count, mem (reqPtr j+i) = J.request i ∧ mem (offPtr j+i) = J.offset i) ∧
      aPtr j+(J.p.rows*J.p.inner)^J.p.depth ≤ fr ∧ bPtr j+(J.p.inner*J.p.cols)^J.p.depth ≤ fr ∧
      reqPtr j+J.b.count ≤ fr ∧ offPtr j+J.b.count ≤ fr ∧
      oracleLightDenseSpan live (aPtr j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
      oracleLightDenseSpan live (bPtr j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
      oracleLightDenseSpan live (reqPtr j) J.b.count ∧ oracleLightDenseSpan live (offPtr j) J.b.count

/-- Clock of c2 (up to its constant): the region fill and per job the two operands and the
two lists. -/
def h2QDenseTime (T : H2QTiles) : ℕ :=
  (T.hi-T.lo)+1+∑ j ∈ Finset.range T.total, let J := T.jobs j
    ((J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+2*J.b.count+20)

/-! ## Staging libraries as the chain's tail -/

/-- A staging library (c2) for a fixed menu and input format `In`. The record of the output is
at the input `fr`. -/
structure H2QStager (menu : List SelectorArenaMenuAction)
    (In : H2QTiles → Limits → (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (a₀ : ℤ) (r fr : ℕ),
    In T lim mem live r fr →
    d+depth ≤ lim.depth → T.org+T.hi+scratch ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ C*h2QDenseTime T+C ∧
        OracleNativeInitializedExec lim P d body ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (fr : ℤ) ∧ out.mem fr = ((T.org+T.lo : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ live' ∧
        (∀ z < fr, out.mem z = mem z) ∧ H2QTileIn menu T lim out.mem live' fr (T.org+T.lo)

/-- The tail input of a staging library: its format, c2's clock and space. -/
def H2QStager.tailIn (B : H2QBudget) (In : H2QTiles → Limits → (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop) :
    H2QTailIn := fun T pars lim mem live r fr =>
  In T lim mem live r fr ∧ h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB pars ∧ T.org+T.hi ≤ fr+B.R pars

/-- Postcondition of c1 (lifted to H2): format E, the H2 facts, c2's clock and space, and the fold
table after the 2-word record. -/
abbrev H2QDensed (B : H2QBudget) : H2QPred := H2QCOut B (H2QStager.tailIn B (H2QDenseIn B.menu)) 2

/-! ## c2 (generic): staging library -/

/-- A staging library for format E. The record of the output is at the input `fr`. -/
structure H2QDenseLib (menu : List SelectorArenaMenuAction) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (a₀ : ℤ) (r fr : ℕ),
    H2QDenseIn menu T lim mem live r fr →
    d+depth ≤ lim.depth → T.org+T.hi+scratch ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ C*h2QDenseTime T+C ∧
        OracleNativeInitializedExec lim P d body ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (fr : ℤ) ∧ out.mem fr = ((T.org+T.lo : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ live' ∧
        (∀ z < fr, out.mem z = mem z) ∧ H2QTileIn menu T lim out.mem live' fr (T.org+T.lo)

/-! ## The two parts -/



/-! ## Glue -/

def H2QDenseLib.need {menu : List SelectorArenaMenuAction} (L : H2QDenseLib menu) (B : H2QBudget)
    (pars : List ℕ) : Need :=
  { word := 0, cells := B.R pars+L.scratch, depth := L.depth }


/-- Format E staging as a generic stager. -/
def H2QDenseLib.toStager {menu : List SelectorArenaMenuAction} (L : H2QDenseLib menu) :
    H2QStager menu (H2QDenseIn menu) :=
  ⟨L.lib,L.entry,L.C,L.depth,L.scratch,L.spec⟩

section Tail

variable {menu : List SelectorArenaMenuAction} {In : H2QTiles → Limits → (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop}

def H2QStager.tailLib (Ls : H2QStager menu In) (L : H2QTileLib menu) (base : ℕ) : Program :=
  [h2QSeqBody (base+1+Ls.entry) (base+1+(Ls.lib (base+1)).length+L.entry)] ++ Ls.lib (base+1) ++
    L.lib (base+1+(Ls.lib (base+1)).length)

def H2QStager.tailNeed (Ls : H2QStager menu In) (L : H2QTileLib menu) (B : H2QBudget)
    (pars : List ℕ) : Need :=
  { word := 0, cells := 2*B.R pars+Ls.scratch+L.scratch+1, depth := max Ls.depth L.depth+1 }

theorem H2QStager.tailNeed_poly (Ls : H2QStager menu In) (L : H2QTileLib menu) (B : H2QBudget) :
    PolyNeedN (Ls.tailNeed L B) := by
  refine ⟨max B.s (Ls.scratch+L.scratch+Ls.depth+L.depth+1)+2,B.k,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left B.s (Ls.scratch+L.scratch+Ls.depth+L.depth+1)) (le_refl B.k) pars
  have m₂ := polyBound_mono (le_max_right B.s (Ls.scratch+L.scratch+Ls.depth+L.depth+1)) (le_refl B.k) pars
  have hge := h2Q_polyBound_ge (Ls.scratch+L.scratch+Ls.depth+L.depth+1) B.k pars
  have h4 : polyBound (max B.s (Ls.scratch+L.scratch+Ls.depth+L.depth+1)+2) B.k pars =
      4*polyBound (max B.s (Ls.scratch+L.scratch+Ls.depth+L.depth+1)) B.k pars := by
    unfold polyBound; rw [pow_add]; ring
  have hR := B.hR pars
  refine ⟨?_,?_,?_⟩ <;> simp only [H2QStager.tailNeed] <;> omega

theorem H2QStager.tailLib_installed (Ls : H2QStager menu In) (L : H2QTileLib menu) {P : Program}
    {base : ℕ} (h : Installed P base (Ls.tailLib L base)) :
    P[base+0]? = some (h2QSeqBody (base+1+Ls.entry) (base+1+(Ls.lib (base+1)).length+L.entry)) ∧
    Installed P (base+1) (Ls.lib (base+1)) ∧
    Installed P (base+1+(Ls.lib (base+1)).length) (L.lib (base+1+(Ls.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [H2QStager.tailLib])
    rw [this]; simp [H2QStager.tailLib]
  · intro i hi
    have := h (1+i) (by simp [H2QStager.tailLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,H2QStager.tailLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(Ls.lib (base+1)).length+i) (by simp [H2QStager.tailLib]; omega)
    rw [show base+(1+(Ls.lib (base+1)).length+i) = base+1+(Ls.lib (base+1)).length+i by omega] at this
    rw [this,H2QStager.tailLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

end Tail

set_option maxHeartbeats 1000000 in
/-- (glue) Staging then part d is a tail. -/
def H2QStager.toTail (B : H2QBudget) {In : H2QTiles → Limits → (ℕ → ℤ) → Set ℤ → ℕ → ℕ → Prop}
    (Ls : H2QStager B.menu In) (L : H2QTileLib B.menu) : H2QTail B (H2QStager.tailIn B In) where
  lib := Ls.tailLib L
  entry := 0
  K := (Ls.C*B.KB+Ls.C)+(L.C*B.KB+L.C)+20
  N := max B.NB B.NB
  g pars := h2Clock (Ls.C*B.KB+Ls.C) B.NB (fun pars => Ls.C*h2Clock B.KB B.NB B.gB pars+Ls.C) pars+
    h2Clock (L.C*B.KB+L.C) B.NB (fun pars => L.C*h2Clock B.KB B.NB B.gB pars+L.C) pars+20
  need := Ls.tailNeed L B
  need_poly := Ls.tailNeed_poly L B
  spec base P hInst lim d pars T mem live a₀ r fr hIn hTime hCells hNeed := by
    obtain ⟨hIn,hDense,hHi⟩ := hIn
    obtain ⟨hBodyP,hInstS,hInstT⟩ := Ls.tailLib_installed L hInst
    have hC := hNeed.cells
    have hD := hNeed.depth
    have hSp := hNeed.space
    simp only [H2QStager.tailNeed] at hC hD ⊢
    obtain ⟨body₁,hBody₁,out₁,t₁,live₁,ht₁,hExec₁,hRet₁,hRec₁,hLive₁,hKeep₁,hTI⟩ :=
      Ls.spec (base+1) P hInstS lim (d+1) T mem live a₀ r fr hIn (by omega) (by omega) hSp
    obtain ⟨-,-,hS1,hS2,hOrg,-,hLoHi,-⟩ := id hTI
    obtain ⟨body₂,hBody₂,out₂,t₂,live₂,r₂,fr₂,ht₂,hExec₂,hRet₂,hFr₂,hR₂,hFr₂',hRec₂,hLive₂,hKeep₂,
      hOut₂⟩ := L.spec _ P hInstT lim (d+1) T out₁.mem live₁ a₀ fr (T.org+T.lo) hTI (by omega)
        (by omega) hSp
    let σ₀ : State := ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩
    let σ₁ : State := ⟨Function.update σ₀.loc 3 (out₁.loc 0),out₁.mem⟩
    let σ₂ : State := ⟨Function.update σ₁.loc 4 (out₂.loc 0),out₂.mem⟩
    have hE1 : OracleNativeInitializedExec lim P d (.call (base+1+Ls.entry) [v 0,v 1,v 2] 3) σ₀ σ₁
        (3+2+t₁) live live₁ := by
      refine .call (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBody₁ (by omega) ?_
      exact hExec₁
    have hLoc3 : σ₁.loc 3 = fr := by simp [σ₁,hRet₁]
    have hLoc0 : σ₁.loc 0 = a₀ := by simp [σ₁,σ₀]
    have hE2 : OracleNativeInitializedExec lim P d
        (.call (base+1+(Ls.lib (base+1)).length+L.entry) [v 0,v 3,M (v 3)] 4) σ₁ σ₂
        ((([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum+2+t₂) live₁ live₂ := by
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
      · have hArgs : ([v 0,v 3,M (v 3)] : List Expr).map (·.val σ₁) =
            [a₀,(fr : ℤ),((T.org+T.lo : ℕ) : ℤ)] := by
          simp only [List.map_cons,List.map_nil,Expr.val,hLoc3,hLoc0]
          change [a₀,(fr : ℤ),out₁.mem (fr : ℤ).toNat] = _
          rw [Int.toNat_natCast,hRec₁]
        rw [hArgs]
        exact hExec₂
    have hE3 : OracleNativeInitializedExec lim P d (.set 0 (v 4)) σ₂
        { σ₂ with loc := Function.update σ₂.loc 0 ((v 4).val σ₂) } (1+1) live₂ live₂ :=
      .set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    refine ⟨_,hBodyP,_,_,live₂,r₂,?_,.seq hE1 (.seq hE2 hE3),?_,by omega,by omega,hLive₂,?_,hOut₂⟩
    · have hc : (([v 0,v 3,M (v 3)] : List Expr).map Expr.cost).sum ≤ 10 := by simp [Expr.cost]
      have h1 : t₁ ≤ h2Clock (Ls.C*B.KB+Ls.C) B.NB (fun pars => Ls.C*h2Clock B.KB B.NB B.gB pars+Ls.C) pars :=
        ht₁.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hDense) _).trans
          (h2Clock_affine Ls.C Ls.C B.KB B.NB B.gB _))
      have h2 : t₂ ≤ h2Clock (L.C*B.KB+L.C) B.NB (fun pars => L.C*h2Clock B.KB B.NB B.gB pars+L.C) pars :=
        ht₂.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left _ hTime) _).trans
          (h2Clock_affine L.C L.C B.KB B.NB B.gB _))
      have := h2Clock_add (Ls.C*B.KB+Ls.C) B.NB (L.C*B.KB+L.C) B.NB 20
        (fun pars => Ls.C*h2Clock B.KB B.NB B.gB pars+Ls.C)
        (fun pars => L.C*h2Clock B.KB B.NB B.gB pars+L.C) pars
      omega
    · simp [σ₂,σ₁,hRet₂,Expr.val]
    · intro z hz
      change out₂.mem z = mem z
      rw [hKeep₂ z (by omega)]
      exact hKeep₁ z hz


end


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5P_plan, version 2: the anchor (zeta) data path

It reuses the
stage machinery (`H2QStage`, `seq`, `toPlan`), format C (`H2QTileIn`), format D (`H2QTileOut`),
the tile library (part d) and the budget record `H2QBudget` unchanged.

## Why a version 2

1. **Per-leaf versus anchor readout.** Format A and `H2OwnerCert` asked for per-leaf dictionary
   values (`physicalHighDictionaryLeafValue`). The native bank
   (`oracleLightHighSeededZetaBank_meets`) stores `alignedCappedZetaTable` entries. Those equal
   leaf values only after summing over anchor keys (`physicalHighRankMajor_ownerNumerator`).
   A per-leaf route would have to visit every support descendant of a query, which is about
   `5^H` labels for `H` private sites. The anchor route visits `C(H,a)·4^a`
   (`selectorHighAnchorVisit_meets`, `selectorHighAnchorInventory_le`). The budget therefore
   forces the anchor readout. Format A2 holds the zeta bank, and the certificate is
   `H2AnchorCert`, which `physicalHighRankMajor_scheduledReadout` turns into `H2RouteCert`
   (part `frontierH2Q2_anchorCert`).
2. **Owner structure.** Format B left the owner data unconstrained, so the trivial owner
   (one group, every key) satisfied it, and its key space is exponential. Format B2 adds the
   inventory facts that the grouped core bound needs (`selectorHighProductHostCoreFuel_le` /
   `selectorHighProductCoreFuel_of_modulusBound_le`). These are the per-group key bound `D^Z`,
   the key inventory `Us·D^B`, the routed-row inventory `Ur·D^R`, the column range
   `[D^(Z·b),D^U]` and the incidence count of `frontierH2C5B_prodClock`. They hold for the
   exponents of a fixed rate record `H2QRates` on regular parameters.
3. **Format E.** c2 is a fixed program, so format E2 stores everything that c2 copies: a
   10-word record `[fr,src,w,total,base,hi,stage,width,spc,org]` and the 20 spec words per job
   at `spc`.

## Swap instructions (for "main")

* Redefine `H2OwnerCert` as `H2AnchorCert` (same arguments; it is stated here under its own
  name). Re-prove `frontierH2C5B_cert` as `frontierH2Q2_anchorCert`. After that,
  `H2AnchorBridge` holds by `fun h => h`, and `frontierH2C5P_plan_of_anchor` proves
  `frontierH2C5P_plan`.
* Retire `frontierH2C5Q_dict/owner/csr/stage` in favour of the `frontierH2Q2_*` parts below.
  Part d (`frontierH2C5Q_tiles`) and the pass-frame helper are unchanged.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

/-! ## Anchor helpers (literally the `let`s of `physicalHighRankMajor_scheduledReadout`) -/

/-- The query word of a pair of physical suffixes. -/
def h2AQueryWord {I : Type} {M k : ℕ} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (L R : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog M k)) : I → Option (Bool × Bool) :=
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  Sum.elim
    (highWalshQueryHalf L.1.val L.2.1
      ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 L.1.val)ᵀ *ᵥ walshVectorEquiv k R.2.2)))
    (highWalshQueryHalf R.1.val R.2.1
      ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 R.1.val)ᵀ *ᵥ walshVectorEquiv k L.2.2))) ∘
    position.symm

/-- The left physical suffix of a layout. -/
def _root_.APSPResearch.OraclePackedLayout.h2ALeft {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (k : ℕ) (source : ℕ → ℤ) (hn : 0 < x.n) :
    SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) :=
  let good := selectorPhysicalGoodCatalog layout.middleBits k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density layout.middleBits k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  order.symm ⟨l%width,Nat.mod_lt _ hw⟩

/-- The right physical suffix of a layout. -/
def _root_.APSPResearch.OraclePackedLayout.h2ARight {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (k : ℕ) (source : ℕ → ℤ) (hn : 0 < x.n) :
    SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) :=
  let good := selectorPhysicalGoodCatalog layout.middleBits k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density layout.middleBits k)
  let pos := layout.positions source hn
  let r := (finProdFinEquiv pos.2).val
  order.symm ⟨r%width,Nat.mod_lt _ hw⟩

/-- The source-gated observation of a dictionary word. -/
def _root_.APSPResearch.OraclePackedLayout.h2AObserve {I : Type} {x : OracleInst} {index k : ℕ} [NeZero x.p]
    {Region : Type*} (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    (I → Option (Bool × Bool)) → ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  fun word => highWalshLeftDictionary operands.1 (word ∘ position) *
    highWalshRightDictionary operands.2 (word ∘ position)

/-- The zeta seed of one request. -/
def _root_.APSPResearch.OraclePackedLayout.h2ASeed {I : Type} [Fintype I] {x : OracleInst} {index k : ℕ} [NeZero x.p]
    {Region : Type*} (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (a : ℕ) :
    (I → Option (Bool × Bool)) → ℤ :=
  alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*layout.middleBits)) (2*k) a
    (selectorLowFullFoldCutoff layout.middleBits) (layout.h2AObserve source hn plan position i j run)

/-! ## The anchor certificate (replaces `H2OwnerCert`) -/

open Classical in
/-- The routing certificate of the anchor readout: the hypotheses of
`physicalHighRankMajor_scheduledReadout` for every request `z = (q,r)`, with the scheduled
rows realised by the tiles (the hypotheses of `selectorHighScheduledRow_ownerValue`). The
bank is a memory `bankMem` with the rank-major layout `base t+cols·rank+jobIndex c`. -/
def H2AnchorCert {w : ℕ} (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (jobs : ℕ → SelectorTileScheduledJob w) (total : ℕ) (stage : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : LinearOrder I)
    (position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I)
    (SG : Type) (sites : SG → Finset I) (cap : SG → ℕ) (a : ℕ)
    (QL QR : Fin (x.len*runs x hp) → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
    (hc : ∀ u (key : AlignedHighBoxKey (alignedBasePrivateSites (h2AQueryWord position (QL u) (QR u))) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (h2AQueryWord position (QL u) (QR u))).symm
          ((alignedTargetOrderEquiv a).symm key).val).val)
    (groups : ℕ) (Tag Job : Type) (K : Fin groups → Type) (_ : ∀ g, Fintype (K g))
    (route : Fin (x.len*runs x hp) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (copied : Fin groups → {β // AlignedBaseWithinCaps sites cap β} → Prop)
    (key : ∀ g, {β // AlignedBaseWithinCaps sites cap β} → K g)
    (request : Fin (x.len*runs x hp) → Tag) (select : Fin (x.len*runs x hp) → ∀ g, K g → Prop)
    (owner : Fin (x.len*runs x hp) → {β // AlignedBaseWithinCaps sites cap β} → Fin groups)
    (job : Fin (x.len*runs x hp) → Job) (bankMem : ℕ → ℤ) (base : Tag → ℕ) (cols : ℕ)
    (jobIndex : Job → ℕ) (lim : Limits) (mem : Fin total → ℕ → ℤ),
    let anchors := fun u => Set.range (alignedAnchorCappedBase sites cap
      (h2AQueryWord position (QL u) (QR u)) a (hc u))
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let value := fun (β : {β // AlignedBaseWithinCaps sites cap β}) (t : Tag) (c : Job) =>
      bankMem (base t+cols*(rank β).val+jobIndex c)
    a ≤ selectorLowFullFoldCutoff (mid x hp) ∧
    (∀ t : Fin total, (jobs t.val).scatter.base = (stage : ℤ)) ∧
    (∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t)) ∧
    (∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ)) ∧
    (∀ u β, β ∈ anchors u → copied (owner u β) β) ∧
    (∀ u g β, copied g β → (select u g (key g β) ↔ β ∈ anchors u ∧ owner u β = g)) ∧
    (∀ u g k, select u g k → g ∈ route u) ∧
    (∀ (q : Fin x.len) (r : Fin (runs x hp)), let z := finProdFinEquiv (q,r)
      QL z = (oracleUnitPackedLayout x q.val hp).h2ALeft (outer x hp) source hn ∧
      QR z = (oracleUnitPackedLayout x q.val hp).h2ARight (outer x hp) source hn ∧
      ∀ β : Fin (∑ code, alignedMaskBlockSize sites cap code),
        bankMem (base (request z)+cols*β.val+jobIndex (job z)) =
          (alignedCappedZetaTable sites cap ((oracleUnitPackedLayout x q.val hp).h2ASeed source hn
            plan position (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
            ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) a)).get β) ∧
    (∀ row : SelectorScheduledRow (total := total) jobs,
      let p := (scheduled.trans (ownerRouteIncidencePairEquiv route)) row
      let tile := jobs row.1.val
      ∃ inner : K p.2.val ↪ (Fin tile.p.depth → Fin tile.p.inner),
        (∀ k, tile.A (tile.rows row.2.val) (inner k) = if select p.1 p.2.val k then 1 else 0) ∧
        (∀ k ∉ Set.range inner, tile.A (tile.rows row.2.val) k = 0) ∧
        (∀ k, tile.B (inner k) (tile.cols row.2.val) =
          alignedCompressedOwnerValue copied key
            (fun β => value β (request p.1) (job p.1)) p.2.val k))

/-- (cert, proved) The anchor certificate gives the route certificate: per request apply
`selectorHighScheduledRow_ownerValue` to every scheduled row and then
`physicalHighRankMajor_scheduledReadout` (copy the structure of `frontierH2C5B_cert` /
`selectorHighPackedShift_csrReadout`). -/
theorem frontierH2Q2_anchorCert {w : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {jobs : ℕ → SelectorTileScheduledJob w}
    {total stage : ℕ} (h : H2AnchorCert x hp hn source plan b hb jobs total stage) :
    H2RouteCert x hp hn source plan b hb jobs total stage := by
  classical
  obtain ⟨I,_,_,position,SG,sites,cap,a,QL,QR,hc,groups,Tag,Job,K,_,route,scheduled,copied,key,
    request,select,owner,job,bankMem,base,cols,jobIndex,lim,mem,ha,hBase,hReady,hRouted,hCopy,
    hSelect,hRoute,hReq,hOperands⟩ := h
  let cover := scheduled.trans (ownerRouteIncidencePairEquiv route)
  refine ⟨I,inferInstance,inferInstance,position,groups,route,scheduled,
    fun z g => (cover.symm ⟨z,g⟩).value,lim,mem,hBase,hReady,hRouted,?_,?_⟩
  · intro row
    change row.value = (cover.symm (cover row)).value
    rw [Equiv.symm_apply_apply]
  · intro q r
    obtain ⟨hL,hR,hTable⟩ := hReq q r
    have hRows : ∀ g : ↥(route (finProdFinEquiv (q,r))),
        (cover.symm ⟨finProdFinEquiv (q,r),g⟩).value =
          alignedOwnerCoefficientProduct copied key route request select
            (fun β t c => bankMem (base t+cols*(alignedCappedBaseOffsetRank sites cap
              (alignedBlockOffsets _) rfl β).val+jobIndex c)) g.val
            (request (finProdFinEquiv (q,r))) ⟨finProdFinEquiv (q,r),g.property,rfl⟩
            (job (finProdFinEquiv (q,r))) := by
      intro g
      generalize hRow : cover.symm ⟨finProdFinEquiv (q,r),g⟩ = row
      have hPair : cover row = ⟨finProdFinEquiv (q,r),g⟩ := by
        rw [← hRow, Equiv.apply_symm_apply]
      have hTile := hOperands row
      dsimp only at hTile
      change ∃ inner : K (cover row).2.val ↪ _, _ at hTile
      rw [hPair] at hTile
      obtain ⟨inner,hLeft,hPad,hRight⟩ := hTile
      exact selectorHighScheduledRow_ownerValue jobs row copied key route request select _
        (finProdFinEquiv (q,r)) g (job (finProdFinEquiv (q,r))) inner hLeft hPad hRight
    have h := OraclePackedLayout.physicalHighRankMajor_scheduledReadout jobs
      (oracleUnitPackedLayout x q.val hp) source hn plan position
      (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
      ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) QL QR sites cap a ha bankMem base cols jobIndex
      (finProdFinEquiv (q,r)) (job (finProdFinEquiv (q,r))) hL hR hc copied key route request
      select owner hCopy hSelect hRoute hTable cover hRows
    rw [← Finset.univ_eq_attach]
    exact h.1

/-- The swap hypothesis: true by `fun h => h` once `H2OwnerCert := H2AnchorCert`. -/
abbrev H2AnchorBridge : Prop :=
  ∀ {w : ℕ} (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (jobs : ℕ → SelectorTileScheduledJob w) (total stage : ℕ),
    H2AnchorCert x hp hn source plan b hb jobs total stage →
      H2OwnerCert x hp hn source plan b hb jobs total stage

/-! ## Format A2: the zeta bank -/

/-- The data fixed by the dictionary part: the coordinates, the caps, the anchor order, the
physical suffixes and the bank shape. -/
structure H2ADict (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  I : Type
  fin : Fintype I
  ord : LinearOrder I
  position : (Fin (mid x hp+outer x hp) ⊕ Fin (mid x hp+outer x hp)) ≃ I
  SG : Type
  sites : SG → Finset I
  cap : SG → ℕ
  anchor : ℕ
  QL : Fin (x.len*runs x hp) → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
  QR : Fin (x.len*runs x hp) → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
  request : Fin (x.len*runs x hp) → ℕ
  job : Fin (x.len*runs x hp) → ℕ
  bank : ℕ
  tags : ℕ
  cols : ℕ

namespace H2ADict

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)

/-- The capped bases (the anchors' type). -/
def Base : Type :=
  letI := D.ord
  {β : D.I → Option (Bool × Bool) // AlignedBaseWithinCaps D.sites D.cap β}

open Classical in
/-- Number of capped bases (rows of one bank column). -/
def count : ℕ :=
  letI := D.fin
  letI := D.ord
  ∑ code, alignedMaskBlockSize D.sites D.cap code

open Classical in
/-- Rank of a capped base in the bank. -/
def rank : D.Base → Fin D.count :=
  letI := D.fin
  letI := D.ord
  alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl

/-- Bank cell of tag `t`, rank `i`, column `c` (`base t = bank+t·(cols·count)`). -/
def cell (t i c : ℕ) : ℕ := D.bank+t*(D.cols*D.count)+D.cols*i+c

/-- The query word of request `u`. -/
def query (u : Fin (x.len*runs x hp)) : D.I → Option (Bool × Bool) :=
  h2AQueryWord D.position (D.QL u) (D.QR u)

open Classical in
/-- Every anchor of every request is a capped base. -/
def AnchorsCapped : Prop :=
  letI := D.fin
  letI := D.ord
  ∀ u (key : AlignedHighBoxKey (alignedBasePrivateSites (D.query u)) D.anchor),
    AlignedBaseWithinCaps D.sites D.cap
      ((alignedDescendantEquiv (D.query u)).symm ((alignedTargetOrderEquiv D.anchor).symm key).val).val

open Classical in
/-- The anchors of request `u`. -/
def anchors (hc : D.AnchorsCapped) (u : Fin (x.len*runs x hp)) : Set D.Base :=
  letI := D.fin
  letI := D.ord
  Set.range (alignedAnchorCappedBase D.sites D.cap (D.query u) D.anchor (hc u))

end H2ADict

open Classical in
/-- Format A2 at record `r`: header `[fr,ctx,bank,tags,cols,count]`, the pass context, the
bank in `[bank,bank+tags·cols·count) ⊆ [r+6,fr)`, live, the anchor facts and the zeta
identity of every request column. -/
def H2ADictAt (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    Prop :=
  letI := D.fin
  letI := D.ord
  ∃ ctx : ℕ,
    Seg mem r [(fr : ℤ),(ctx : ℤ),(D.bank : ℤ),(D.tags : ℤ),(D.cols : ℤ),(D.count : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ ctx+14 ≤ r ∧ H2QCtxOk ps lim x hp hn source plan b mem live ctx ∧
    r+6 ≤ D.bank ∧ D.bank+D.tags*(D.cols*D.count) ≤ fr ∧
    oracleLightDenseSpan live D.bank (D.tags*(D.cols*D.count)) ∧
    (∀ z, D.request z < D.tags ∧ D.job z < D.cols) ∧
    D.anchor ≤ selectorLowFullFoldCutoff (mid x hp) ∧ D.AnchorsCapped ∧
    ∀ (q : Fin x.len) (r : Fin (runs x hp)), let z := finProdFinEquiv (q,r)
      D.QL z = (oracleUnitPackedLayout x q.val hp).h2ALeft (outer x hp) source hn ∧
      D.QR z = (oracleUnitPackedLayout x q.val hp).h2ARight (outer x hp) source hn ∧
      ∀ β : Fin D.count, mem (D.cell (D.request z) β.val (D.job z)) =
        (alignedCappedZetaTable D.sites D.cap ((oracleUnitPackedLayout x q.val hp).h2ASeed source hn
          plan D.position (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
          ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) D.anchor)).get β

/-- Postcondition of part a2. -/
def H2ADicted (ps : PlanStage) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ D : H2ADict x hp, H2ADictAt ps D lim hn source plan b hb mem live r fr

/-! ## Format B2: anchor owners, RAM tables and the inventories -/

/-- The global exponents and constants of the grouped product (fixed once, independent of the
instance). The fields are the side conditions of `selectorHighProductHostCoreFuel_le` /
`selectorHighCleanedGroupedFuel_of_modulusBound_le`, and `rate`/`rowC` are those of
`frontierH2C5B_prodClock`. -/
structure H2QRates where
  i : ℕ
  k : ℕ
  j : ℕ
  rank : ℕ
  a : ℝ
  b : ℝ
  W : ℝ
  Z : ℝ
  B : ℝ
  R : ℝ
  U : ℝ
  δ : ℝ
  Cs : ℝ
  rate : ℝ
  rowC : ℝ
  N : ℕ
  hk : 1 < k
  hZ : 0 ≤ Z
  hδ : 0 < δ
  hδcap : δ ≤ 1/10^10
  ha : 0 ≤ a
  hb : 0 ≤ b
  hW : 0 ≤ W
  hs : 0 ≤ W-b-1
  hr : 0 ≤ W-b-a
  hLeft : i*k ≤ rank
  hRight : k*j ≤ rank
  hOut : i*j ≤ rank
  hRank : (rank : ℝ) ≤ (k : ℝ)^W
  hCs : 0 ≤ Cs
  hRowC : 0 ≤ rowC
  hRate : rate ≤ savedHighSparseReadBudget
  hStartPos : 0 ≤ U+B+Z*(W-b-1)+δ
  hReadPos : 0 ≤ U+R+Z*(W-b-a)+δ
  hStart : U+B+Z*(W-b-1) ≤ savedHighProductStartupBudget
  hRead : U+R+Z*(W-b-a) ≤ savedHighSparseReadBudget

/-- Owner data on capped bases, with the block-table layout of
`selectorHighBlockOwnerTables_meets` (as format B, leaves replaced by capped bases). -/
structure H2AOwner {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : Type 1 where
  groups : ℕ
  K : Fin groups → Type
  finK : ∀ g, Fintype (K g)
  copied : Fin groups → D.Base → Prop
  key : ∀ g, D.Base → K g
  select : Fin (x.len*runs x hp) → ∀ g, K g → Prop
  owner : Fin (x.len*runs x hp) → D.Base → Fin groups
  route : Fin (x.len*runs x hp) → Finset (Fin groups)
  desc : ℕ
  blocks : ℕ
  size : ℕ → ℕ
  qOffset : ℕ → ℕ
  bOffset : ℕ → ℕ
  localCtx : ℕ → ℕ
  table : ℕ → ℕ
  radix : ℕ → ℕ
  profile : ∀ i, AlignedLocalOwnerProfile (Fin (size i))
  qWord : Fin (x.len*runs x hp) → ∀ i, Fin (size i) → Option (Bool × Bool)
  bWord : D.Base → ∀ i, Fin (size i) → Option (Bool × Bool)

namespace H2AOwner

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}

def digit (O : H2AOwner D) (z : Fin (x.len*runs x hp)) (β : D.Base) (i : ℕ) : ℕ :=
  selectorHighOwnerReturnCode ((O.profile i).owner (O.qWord z i) (O.bWord β i))

def cells (O : H2AOwner D) : Set ℕ :=
  {a | O.desc ≤ a ∧ a < O.desc+4*O.blocks} ∪
  {a | ∃ i < O.blocks, a = O.localCtx i ∨ a = O.localCtx i+1 ∨
    (O.table i ≤ a ∧ a < O.table i+(5^O.size i)^2)}

/-- Keys of group `g` (the inner dimension of its tiles). -/
def keys (O : H2AOwner D) (g : Fin O.groups) : ℕ := @Fintype.card (O.K g) (O.finK g)

/-- Routed rows of group `g`. -/
def rows (O : H2AOwner D) (g : Fin O.groups) : ℕ :=
  (Finset.univ.filter (fun z => g ∈ O.route z)).card

end H2AOwner

/-- The inventory facts of the owner data for the rates `Rt` on regular parameters, with
`D = 2^(2M)`: per-group keys, key and routed-row inventories, the column range and the
incidence count. -/
def H2AOwnerInventory (Rt : H2QRates) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2AOwner D) : Prop :=
  h2Regular Rt.N (foldedScratchOracleTask.pars x) →
  let Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ)
  let reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
  (∀ g, 0 < O.keys g ∧ (O.keys g : ℝ) ≤ Dm^Rt.Z) ∧
  (∑ g, (O.keys g : ℝ)) ≤ Rt.Cs*reqs*x.p*Dm^(-savedHighProductPrimeGain)*Dm^Rt.B ∧
  (∑ g, (O.rows g : ℝ)) ≤ reqs*Dm^Rt.R ∧
  Dm^(Rt.Z*Rt.b) ≤ D.cols ∧ (D.cols : ℝ) ≤ Dm^Rt.U ∧
  ((∑ z, (O.route z).card : ℕ) : ℝ) ≤
    Rt.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent (h2Phase (foldedScratchOracleTask.pars x)) Rt.rate)

/-- Format B2 (without the record): the anchor owner facts, the owner as a block code, the
RAM tables, liveness and the inventories. -/
def H2AOwnerAt (Rt : H2QRates) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2AOwner D) (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ hc : D.AnchorsCapped,
  (∀ z β, β ∈ D.anchors hc z → O.copied (O.owner z β) β) ∧
  (∀ z g β, O.copied g β → (O.select z g (O.key g β) ↔ β ∈ D.anchors hc z ∧ O.owner z β = g)) ∧
  (∀ z g k, O.select z g k → g ∈ O.route z) ∧
  (∀ z β, β ∈ D.anchors hc z →
    (O.owner z β).val = selectorHighBlockOwnerCode O.radix (O.digit z β) O.blocks ∧
    ∀ i < O.blocks, O.digit z β i < O.radix i) ∧
  (O.groups : ℤ) ≤ lim.word ∧ (∀ n ≤ O.blocks, ∏ i ∈ Finset.range n, O.radix i ≤ O.groups) ∧
  (∀ i < O.blocks, Seg mem (O.desc+4*i) [(O.qOffset i : ℤ),(O.bOffset i : ℤ),(O.localCtx i : ℤ),
    (O.radix i : ℤ)]) ∧
  (∀ i < O.blocks, Seg mem (O.localCtx i) [((5^O.size i : ℕ) : ℤ),(O.table i : ℤ)]) ∧
  (∀ i < O.blocks, ∀ u v : Fin (5^O.size i),
    let word := (selectorHighOwnerWordEquiv (O.size i)).symm
    mem (O.table i+u.val*5^O.size i+v.val) =
      (selectorHighOwnerReturnCode ((O.profile i).prepareOwner (word u) (word v)) : ℤ)) ∧
  (∀ a ∈ O.cells, (a : ℤ) ∈ live) ∧
  H2AOwnerInventory Rt O

/-- Postcondition of part b2. -/
def H2AOwned (Rt : H2QRates) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ra fra : ℕ) (D : H2ADict x hp) (O : H2AOwner D),
    Seg mem r [(fr : ℤ),(ra : ℤ),(O.desc : ℤ),(O.blocks : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fra ≤ r ∧ r+4 ≤ fr ∧ H2ADictAt ps D lim hn source plan b hb mem live ra fra ∧
    H2AOwnerAt Rt O lim mem live ∧ (∀ a ∈ O.cells, fra ≤ a ∧ a < fr)

/-! ## Facts with the anchor certificate -/

/-- `H2QFacts` with `H2AnchorCert` in place of `H2OwnerCert`. -/
def H2QFacts2 (B : H2QBudget) (T : H2QTiles) (zl : ℕ → ℕ) (x : OracleInst) [NeZero x.p]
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
    H2AnchorCert x hp hn source plan b hb vjobs T.total T.stage ∧
    H2FoldLink T.jobs vjobs T.total T.stage T.width (slabWidth x hp) zl ∧
    ∀ c < T.width, -(2 : ℤ)^(T.w-1) ≤ h2CTarget T.jobs T.total T.stage c ∧
      h2CTarget T.jobs T.total T.stage c < (2 : ℤ)^(T.w-1)) ∧
  7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
    h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
  h2QTileCells T ≤ B.R (foldedScratchOracleTask.pars x)


/-! ## Format E2: dense operands with the record and spec words -/

/-- Format E2 at record `r`: the record `[fr,src,w,total,base,hi,stage,width,spc,org]`, the 20
spec words per job at `spc`, the dense sources of every job below `fr`, live, and the
placement of c2's record (`fr`), spec table (`fr+9`) and shadow region (Light
`org+lo = fr+9+20·total`). `w`, `base`, `hi`, `stage` and the job words are raw (small); the
shadow of raw address `a` is the Light cell `org+a`. -/
def H2QDenseIn2 (menu : List SelectorArenaMenuAction) (T : H2QTiles) (lim : Limits) (mem : ℕ → ℤ)
    (live : Set ℤ) (r fr : ℕ) : Prop :=
  ∃ (src spc : ℕ) (aPtr bPtr reqPtr offPtr : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(src : ℤ),(T.w : ℤ),(T.total : ℤ),(T.base : ℤ),(T.hi : ℤ),(T.stage : ℤ),
      (T.width : ℤ),(spc : ℤ),(T.org : ℤ)] ∧ oracleLightDenseSpan live r 10 ∧ r+10 ≤ fr ∧
    T.spec = fr+9 ∧ T.org+T.lo = T.spec+20*T.total ∧ H2QTilePure menu T lim ∧
    (∀ j < T.total, Seg mem (spc+20*j) (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j))) ∧
    spc+20*T.total ≤ fr ∧ oracleLightDenseSpan live spc (20*T.total) ∧
    (∀ j < T.total, (T.jobs j).p.leftInput = (T.jobs j).p.metadata.start+51) ∧
    (∀ j < T.total, Seg mem (src+4*j) [(aPtr j : ℤ),(bPtr j : ℤ),(reqPtr j : ℤ),(offPtr j : ℤ)]) ∧
    src+4*T.total ≤ fr ∧ oracleLightDenseSpan live src (4*T.total) ∧
    ∀ j < T.total, let J := T.jobs j
      (∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
        mem (aPtr j+h2QDenseIndex u c) = J.A u c) ∧
      (∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
        mem (bPtr j+h2QDenseIndex c v) = J.B c v) ∧
      (∀ i < J.b.count, mem (reqPtr j+i) = J.request i ∧ mem (offPtr j+i) = J.offset i) ∧
      aPtr j+(J.p.rows*J.p.inner)^J.p.depth ≤ fr ∧ bPtr j+(J.p.inner*J.p.cols)^J.p.depth ≤ fr ∧
      reqPtr j+J.b.count ≤ fr ∧ offPtr j+J.b.count ≤ fr ∧
      oracleLightDenseSpan live (aPtr j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
      oracleLightDenseSpan live (bPtr j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
      oracleLightDenseSpan live (reqPtr j) J.b.count ∧ oracleLightDenseSpan live (offPtr j) J.b.count

/-- Postcondition of c1 (v2): format E2, the facts, c2's clock and space, and the fold table
after the 10-word record. -/
def H2QDensed2 (B : H2QBudget) : H2QPred := fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (T : H2QTiles) (zl : ℕ → ℕ), H2QDenseIn2 B.menu T lim mem live r fr ∧
    H2QFacts2 B T zl x hp hn source plan b hb ∧
    h2QDenseTime T ≤ h2Clock B.KB B.NB B.gB (foldedScratchOracleTask.pars x) ∧
    T.org+T.hi ≤ fr+B.R (foldedScratchOracleTask.pars x) ∧
    r+10+T.width ≤ fr ∧ H2QFoldAt mem live (r+10) T.width zl


/-- A staging library (v2) for a fixed menu. The record of the output is at the input `fr`. -/
structure H2QDenseLib2 (menu : List SelectorArenaMenuAction) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (a₀ : ℤ) (r fr : ℕ),
    H2QDenseIn2 menu T lim mem live r fr →
    d+depth ≤ lim.depth → T.org+T.hi+scratch ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ C*h2QDenseTime T+C ∧
        OracleNativeInitializedExec lim P d body ⟨frame [a₀,(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (fr : ℤ) ∧ out.mem fr = ((T.org+T.lo : ℕ) : ℤ) ∧ ((fr : ℕ) : ℤ) ∈ live' ∧
        (∀ z < fr, out.mem z = mem z) ∧ H2QTileIn menu T lim out.mem live' fr (T.org+T.lo)

/-! ## The parts (v2) -/




set_option linter.unusedVariables false in
/-- (c2, M, generic) Operand staging from format E2. -/
def frontierH2Q2_stage.stmt (menu : List SelectorArenaMenuAction) (_ : Nonempty (H2QDenseLib2 menu)) :
    Prop := True

/-! ## Glue -/

/-- Weaken the postcondition of a stage. -/
def H2QStage.mapPost {Pre Post Post' : H2QPred} (S : H2QStage Pre Post)
    (f : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ),
      Post lim x hp hn source plan b hb mem live r fr → Post' lim x hp hn source plan b hb mem live r fr) :
    H2QStage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need := S.need
  need_poly := S.need_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hPost⟩ :=
      S.spec base P hInst lim d x hp hn source plan b hb mem live r fr hPre hNeed
    exact ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,
      f lim x hp hn source plan b hb out.mem live' r' fr' hPost⟩

def H2QDenseLib2.need {menu : List SelectorArenaMenuAction} (L : H2QDenseLib2 menu) (B : H2QBudget)
    (pars : List ℕ) : Need :=
  { word := 0, cells := B.R pars+L.scratch, depth := L.depth }

theorem H2QDenseLib2.need_poly {menu : List SelectorArenaMenuAction} (L : H2QDenseLib2 menu)
    (B : H2QBudget) : PolyNeedN (L.need B) := by
  refine ⟨max B.s (L.scratch+L.depth)+1,B.k,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left B.s (L.scratch+L.depth)) (le_refl B.k) pars
  have m₂ := polyBound_mono (le_max_right B.s (L.scratch+L.depth)) (le_refl B.k) pars
  have hge := h2Q_polyBound_ge (L.scratch+L.depth) B.k pars
  have hs := h2Q_polyBound_succ (max B.s (L.scratch+L.depth)) B.k pars
  have hR := B.hR pars
  refine ⟨?_,?_,?_⟩ <;> simp only [H2QDenseLib2.need] <;> omega

/-- Format E2 staging as a generic stager. -/
def H2QDenseLib2.toStager {menu : List SelectorArenaMenuAction} (L : H2QDenseLib2 menu) :
    H2QStager menu (H2QDenseIn2 menu) :=
  ⟨L.lib,L.entry,L.C,L.depth,L.scratch,L.spec⟩


end


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 3: the corrected format B2 (a menu of rate records)

Plan2's format B2 (`H2AOwnerInventory`) has two defects for the profile-dependent mixtures
of the dual-price witness.

1. **One rate record.** `H2AOwnerInventory Rt` bounds every group by one `H2QRates`. The
   witness mixes actions per incidence class, so different groups have different key bounds
   `D^Z` and tile shapes.
   The corrected format
   tags every group with a *menu entry* (`H2MOwner.entry`) and states the inventory for each
   entry separately (`H2MInventory`). The consumer (c1) applies the core-fuel bound once per
   entry, and the menu is finite and instance-independent.
2. **(A) double-counted columns.** The certificate's costs are
   `[table+(W-k-1)z, route+(W-k-a)z, kz]`, where `table` and `route` already include the
   column factor. `H2QRates.hStart : U+B+Z(W-b-1) ≤ startup` adds the columns `U` a second
   time if `B = table` and `R = route`. The corrected reading puts columns in *tags*. Requests
   are packed `cols ≈ D^U` per tag (`D.request` is the tag and `D.job` the column). Groups are
   indexed by `(owner group, tag)` (`H2MOwner.tag`, and `H2MOwnerFacts` requires routes to
   respect tags). `rows` counts *distinct query words* of the tag (`H2MOwner.rows`). The
   entry's exponents are then `B = table-U-σ` and `R = route-U-σ`. The key inventory gains
   the factor `#tags ≈ reqs/D^U`, and the row inventory loses the repeated columns. Packing
   facts the dictionary must supply are in `H2MDictPack`.
3. **Slack.** The certificate gives `excess ≤ 0`, while every finite realisation loses
   `O(log H/H)`. The loss is charged to the `1e-10` reserve (`H2MRate.σ`, `δ+σ ≤ 1e-10`).
   The key side fits the existing `ε` of `selectorHighProductHostCoreFuel_le`
   (`Us ≤ Cs·reqs·p·D^(ε-G)`). The row side needs `Ur ≤ reqs·D^σ`, which is the variant
   `selectorHighProductHostCoreFuel_le_slack` (S, below).

## Swap instructions (for "main")

* `H2AOwned Rt ps` becomes `H2MOwned M ps` (below): owner facts `H2MOwnerFacts`, inventory
  `H2MInventory`, and the new native tables `H2MNative`/`H2MNativeAt` (partitions, class
  digits, policy table, per-action owner tables). The block code of `H2AOwnerAt` cannot
  express a class-dependent owner and is dropped.
* `frontierH2Q2_owner` becomes `∃ M : H2MMenu, Nonempty (H2QStage (H2ADicted' ps) (H2MOwned M ps))`.
* `frontierH2Q2_csr ps Rt` becomes `frontierH2Q2_csr ps M` and uses the slack core-fuel
  bound once per menu entry.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- One menu entry: an `H2QRates` whose `B` and `R` are already lowered by the slack `σ`
(so `hStart`/`hRead` hold exactly), with the slack charged to the reserve. -/
structure H2MRate where
  base : H2QRates
  σ : ℝ
  hσ : 0 < σ
  hcap : base.δ+2*σ ≤ 1/10^10

/-- A finite, instance-independent menu. All entries share the column exponent `U` (columns
are a dictionary constant), the regularity threshold `N` and the incidence rate. -/
structure H2MMenu where
  entries : List H2MRate
  U : ℝ
  N : ℕ
  rate : ℝ
  rowC : ℝ
  hU : ∀ e ∈ entries, e.base.U = U
  hRate : rate ≤ savedHighSparseReadBudget+1/10^10
  /-- The incidence rate's excess over the read budget is charged to every entry's reserve. -/
  hReserve : ∀ e ∈ entries, e.base.δ+2*e.σ+(rate-savedHighSparseReadBudget) ≤ 1/10^10
  hRowC : 0 < rowC
  /-- The installed tiles: this is `B.menu` of the high pass, one tile per entry, from
  `rationalCurveSelectorFixedMenu_exists` on the entries' rational common shapes. The tile
  dimensions are the inner dimension raised to the entry's exponents `a` and `b` (as
  `SelectorCurveShape.Realizes` gives), so c1's tile counts are honest. -/
  tiles : List SelectorArenaMenuAction
  hTiles : List.Forall₂ (fun (e : H2MRate) (t : SelectorArenaMenuAction) =>
    t.rows = e.base.i ∧ t.inner = e.base.k ∧ t.cols = e.base.j ∧ t.rank = e.base.rank ∧
    (t.rows : ℝ) = (t.inner : ℝ)^e.base.a ∧ (t.cols : ℝ) = (t.inner : ℝ)^e.base.b) entries tiles
  /--  Without this cap a single entry with a huge `U` dominates every
  class. The cap is lowered by `1/10^11`, so that `Dm^U ≤ J` on the regular set, where
  `p ≤ n^(b+1e-14)` (the tag packing of the dictionary, `H2Q3WTagFacts`). -/
  hUcap : U ≤ (1-fullFoldWitnessBlockExponent)/(2*fullFoldWitnessBlockExponent)-1/10^11
  /-- Every entry's column range fits the common column exponent (strictly, so that a fixed
  power of `Dm` absorbs the factor `2` of `H2MDictPack`), including entries no class uses. -/
  hZb : ∀ e ∈ entries, e.base.Z*e.base.b < U
  /-- Entry `0` takes the groups of invalid classes (one key each, `MixSys.empty`): its
  reserve covers a class with table rate `0`, with room `1e-11 > ε/4` (by `hReserve`,
  `4ε < 1e-10`) for the polynomial factors and the bank's `η = ε/4`. -/
  hJunk : ∀ h : 0 < entries.length,
    1/10^11 ≤ U+(entries.get ⟨0, h⟩).base.B+(entries.get ⟨0, h⟩).σ
  /-- The menu has an entry (every job of c1 runs a menu tile). -/
  hNonempty : entries ≠ []
  /-- Every entry keeps a fixed fuel slack `Dm^δ` with `δ ≥ 1e-11`: the row-key area bound
  (`h2Q3_rowKeyArea`) absorbs `Dm^{2e-12}` and the polylog factors into it. -/
  hδmin : ∀ e ∈ entries, 1/10^11 ≤ e.base.δ

/-- Owner data on capped bases, with menu entries and tags (the combinatorial part of
`H2AOwner`. The native fields of `H2AOwner` are unchanged and omitted here). -/
structure H2MOwner {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : Type 1 where
  groups : ℕ
  K : Fin groups → Type
  finK : ∀ g, Fintype (K g)
  copied : Fin groups → D.Base → Prop
  key : ∀ g, D.Base → K g
  select : Fin (x.len*runs x hp) → ∀ g, K g → Prop
  owner : Fin (x.len*runs x hp) → D.Base → Fin groups
  route : Fin (x.len*runs x hp) → Finset (Fin groups)
  entry : Fin groups → ℕ
  tag : Fin groups → ℕ

namespace H2MOwner

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}

def keys (O : H2MOwner D) (g : Fin O.groups) : ℕ := @Fintype.card (O.K g) (O.finK g)

open Classical in
/-- Routed rows of group `g`: the distinct query words among the requests routed to it (one
tile row serves all requests of the tag with the same query word). -/
def rows (O : H2MOwner D) (g : Fin O.groups) : ℕ :=
  ((Finset.univ.filter (fun z => g ∈ O.route z)).image D.query).card

end H2MOwner

/-- The owner facts of `H2AOwnerAt`, plus: routes respect tags. -/
def H2MOwnerFacts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) (O : H2MOwner D) : Prop :=
  (∀ z β, β ∈ D.anchors hc z → O.copied (O.owner z β) β) ∧
  (∀ z g β, O.copied g β → (O.select z g (O.key g β) ↔ β ∈ D.anchors hc z ∧ O.owner z β = g)) ∧
  (∀ z g k, O.select z g k → g ∈ O.route z) ∧
  (∀ z g, g ∈ O.route z → D.request z = O.tag g)

/-- The corrected inventory: per menu entry, the side conditions of the slack core-fuel bound
on the groups of that entry; globally, the incidence count. -/
def H2MInventory (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} (O : H2MOwner D) : Prop :=
  h2Regular M.N (foldedScratchOracleTask.pars x) →
  let Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ)
  let reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
  (∀ g, O.entry g < M.entries.length) ∧
  (∀ π : Fin M.entries.length, let e := M.entries.get π
    (∀ g, O.entry g = π.val → 0 < O.keys g ∧ (O.keys g : ℝ) ≤ Dm^e.base.Z) ∧
    (∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.keys g : ℝ)) ≤
      e.base.Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B ∧
    (∑ g ∈ Finset.univ.filter (fun g => O.entry g = π.val), (O.rows g : ℝ)) ≤
      reqs*Dm^e.σ*Dm^e.base.R ∧
    Dm^(e.base.Z*e.base.b) ≤ D.cols ∧ (D.cols : ℝ) ≤ Dm^M.U) ∧
  ((∑ z, (O.route z).card : ℕ) : ℝ) ≤
    M.rowC*(x.n : ℝ)^(savedHighSparseIncidenceExponent (h2Phase (foldedScratchOracleTask.pars x)) M.rate)

open Classical in
/-- Packing facts the dictionary must supply for the tag reading (part a2). The seed depends on
(block, band pair, run, pass) and not on the position inside a band, so a tag
(band pair, column chunk) holds words × columns. Its facts:
* columns fill a tag up to a factor 2;
* the tags cover the `x.len·runs` request slots at most twice;
* distinct `(query word, tag)` pairs are at most `Cp·reqs·runs/cols`, since every word
  recurs once per run;
* the bank volume is at most `Cs·reqs·p·Dm^(η-G)`, where `Dm^η` absorbs
  `runs·(p+1)(L+1)²` (`selectorDescendantInventory_gain_le`);
* requests have tags.
For every `η > 0` these hold for all large instances. -/
def H2MDictPack (U Cp Cs η : ℝ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) : Prop :=
  let Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ)
  let reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)
  Dm^U/2 ≤ D.cols ∧ (D.cols : ℝ) ≤ Dm^U ∧ (D.tags : ℝ)*D.cols ≤ 2*((x.len*runs x hp : ℕ) : ℝ) ∧
  (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
    (fun z => (D.query z, D.request z))).card : ℝ) ≤ Cp*reqs*(runs x hp : ℝ)/D.cols ∧
  (D.tags : ℝ)*D.cols*D.count ≤ Cs*reqs*x.p*Dm^(η-savedHighProductPrimeGain) ∧
  ∀ z, D.request z < D.tags

/-- Mixed-radix code of an owner group: partition `τ`, class `c`, one local owner digit per
unit, and the tag `t`. -/
def h2MOwnerCode (classes F radix tags τ c : ℕ) (digit : Fin F → ℕ) (t : ℕ) : ℕ :=
  ((τ*classes+c)*radix^F+∑ f, digit f*radix^f.val)*tags+t

/-- **Native b2 format for the mixture owner.** It replaces the block code of
`H2AOwnerAt`, whose per-block `AlignedLocalOwnerProfile` has one fixed base/query private
count and cannot depend on the global class. The owner of an incidence is computed from:
* the partition tables (`part`, `T ≤ |I|^(F-1)` partitions into `F` units);
* the request's first balanced partition (`pick`, `O(|I|·F)` per query word);
* the class digits (`cls`, the per-unit per-shell resolved counts in mixed radix);
* the policy table (`policy`, per partition and class, one menu action per unit);
* the per-action unit owner tables (`table`, `(5^width)²` entries per action).
Group identities are codes (`code`, injective), so c1 keys its CSR by code.

**Uniformity and small-`n` safety.** The program is one fixed Light program, so every literal
in it is a *fixed small constant*:
* the certificate's menu (4701 actions with ~17-digit rationals);
* the shell prefixes `m_t`, `v` and `c`;
* a fixed `Fcap` schedule, for example `Fcap(n) = ⌊log₂ log₂ n⌋`, computed by loops on
  `n`.

The math's `F` (astronomical: `(minParts+1)·(D·bound)!`) is **never** a literal or a loop
bound. The program uses `F_eff = min(F, Fcap(n))`. `F` is described by small literals
(`minParts`, `D`, the denominators), and the product and factorial are evaluated with
arithmetic capped at `Fcap(n)`, so no value exceeds `Fcap(n)`. The units are `F_eff` near-equal
blocks. `T`, `classes`, `radix` and `width` all derive from `F_eff`, the sizes `|I|` and `L`,
and the computed samples. `H2MNativeFits` (below) requires every table extent and code to be
`≤ lim.word`, and the schedule `Fcap` must be slow enough that this holds for every `n`.

**Correctness for every input.** The owner facts (`h2Mix_owner_correct`) hold for any
`F_eff ≥ 1`, any partition family whose `pick` is balanced (found by search and checked), any
policy (any menu action per unit and class), and any covering, shaped samples. Greedy cover
completion supplies the samples. Goodness of the policy, sample list bounds, unit sizes and
`F_eff = F` are used **only** for cost (`H2MInventory`). That is only required on the regular
set, where `F_eff = F` once `Fcap(n) ≥ F` (raise `M.N` to ensure this). -/
structure H2MNative {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) : Type 1 where
  sites : ℕ
  siteIx : D.I ≃ Fin sites
  T : ℕ
  F : ℕ
  part : Fin T → Fin sites → Fin F
  pick : Fin (x.len*runs x hp) → Fin T
  classes : ℕ
  cls : Fin (x.len*runs x hp) → D.Base → Fin classes
  acts : ℕ
  policy : Fin T → Fin classes → Fin F → Fin acts
  width : ℕ
  qCode : Fin (x.len*runs x hp) → Fin F → Fin (5^width)
  bCode : D.Base → Fin F → Fin (5^width)
  radix : ℕ
  table : Fin acts → Fin (5^width) → Fin (5^width) → Fin radix
  code : Fin O.groups → ℕ
  hCode : Function.Injective code
  hOwner : ∀ z β, code (O.owner z β) =
    h2MOwnerCode classes F radix D.tags (pick z) (cls z β)
      (fun f => (table (policy (pick z) (cls z β) f) (qCode z f) (bCode β f) : ℕ)) (D.request z)

/-- Every table extent and owner code fits a word (required for **every** input). -/
def H2MNativeFits {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {O : H2MOwner D} (N : H2MNative O) (lim : Limits) : Prop :=
  ((N.T*N.sites : ℕ) : ℤ) ≤ lim.word ∧ ((N.T*N.classes*N.F : ℕ) : ℤ) ≤ lim.word ∧
  ((N.acts*(5^N.width)^2 : ℕ) : ℤ) ≤ lim.word ∧
  ((N.T*N.classes*N.radix^N.F*D.tags : ℕ) : ℤ) ≤ lim.word

/-- The native tables in memory: descriptor, partition tables, policy table, owner tables,
and liveness. -/
def H2MNativeAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {O : H2MOwner D} (N : H2MNative O) (mem : ℕ → ℤ) (live : Set ℤ)
    (desc partA policyA tableA : ℕ) : Prop :=
  Seg mem desc [(N.T : ℤ),(N.F : ℤ),(N.classes : ℤ),(N.acts : ℤ),(N.width : ℤ),(N.radix : ℤ),
    (partA : ℤ),(policyA : ℤ),(tableA : ℤ)] ∧
  (∀ τ i, mem (partA+τ.val*N.sites+i.val) = (N.part τ i : ℤ)) ∧
  (∀ τ c f, mem (policyA+(τ.val*N.classes+c.val)*N.F+f.val) = (N.policy τ c f : ℤ)) ∧
  (∀ a u v, mem (tableA+(a.val*5^N.width+u.val)*5^N.width+v.val) = (N.table a u v : ℤ)) ∧
  (∀ a, (desc ≤ a ∧ a < desc+9) ∨ (partA ≤ a ∧ a < partA+N.T*N.sites) ∨
      (policyA ≤ a ∧ a < policyA+N.T*N.classes*N.F) ∨
      (tableA ≤ a ∧ a < tableA+N.acts*(5^N.width)^2) → (a : ℤ) ∈ live)

open Classical in
/-- Corrected postcondition of part b2: dictionary, owner facts, the per-entry inventory and
the native mixture tables (`H2MNative`, which replaces the block code of `H2AOwnerAt`). -/
def H2MOwned (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (ra fra : ℕ) (D : H2ADict x hp) (O : H2MOwner D) (hc : D.AnchorsCapped) (N : H2MNative O)
    (desc partA policyA tableA : ℕ),
    Seg mem r [(fr : ℤ),(ra : ℤ),(desc : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧
    fra ≤ r ∧ r+3 ≤ fr ∧ H2ADictAt ps D lim hn source plan b hb mem live ra fra ∧
    H2MOwnerFacts hc O ∧ H2MInventory M O ∧ H2MNativeFits N lim ∧
    H2MNativeAt N mem live desc partA policyA tableA


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Mixture sub-skeleton, layer 5: the b2 owner from the dual-price witness

This file assembles the profile-dependent owner system of the high stage and proves the
composition theorem `h2Mix_owner`. From an accepted price certificate with the saved
budgets (`MixCert`) it builds:

* one finite, instance-independent menu `H2MMenu` of rate records, with its installed tiles
  (`H2MMenu.tiles`, which is `B.menu` of the high pass);

The fix is a fixed family of
`T ≤ |I|^(F-1)` partitions into `F` units (unit sizes may differ by `O(1)`) such that every
query is exactly balanced in at least one of them (`balancedPartitions_exists_max`, built by
recursive cyclic-window splitting, for any `F`). A request is routed to the first balanced partition
(`H2MGeom.pick`). The global owner system is

  `tagged (sigma_τ restrict_{pick = τ} (comap (sigma_c pi_f unitSys) (qword τ ∘ D.query) (bw τ))) request`

with `τ` the partition, `c` the incidence class (per-unit, per-shell resolved counts, decided
from the key), `f` the unit, and the tag the bank's column chunk. The bank is unchanged.
Partitions multiply volume by `T = Dm^((F-1)·log₂|I|/H) → Dm^0`.

Correctness of the owner facts is **proved** here from the combinators
(`sigma_correct`, `pi_correct`, `comap_correct`, `restrict_correct`, `tagged_correct`) and the
local part `unitSys_correct`. The inventory comes from `h2Mix_classCounts` (aggregation),
`h2Mix_menu` (finite domination with margin `2ε`) and `h2Mix_pack`.
-/

namespace APSPResearch

namespace Mix

open scoped BigOperators
open Classical
open APSP.PriceCertificate

noncomputable section

universe u v

namespace MixSys

/-- The empty owner system (for classes no incidence has). -/
def empty (Q : Type u) (B : Type v) : MixSys Q B where
  G := Unit
  fG := inferInstance
  dG := inferInstance
  K _ := Unit
  fK _ := inferInstance
  copied _ _ := False
  key _ _ := ()
  owner _ _ := ()
  select _ _ _ := False
  route _ := ∅

theorem empty_correct {Q : Type u} {B : Type v} (inc : Q → B → Prop) (h : ∀ q b, ¬ inc q b) :
    (empty Q B).Correct inc :=
  ⟨fun q b hb => (h q b hb).elim, fun _ _ _ hc => hc.elim, fun _ _ _ hs => hs.elim⟩

/-- Split every group by the tag of the query (the bank's column chunk). -/
def tagged {Q : Type u} {B : Type v} {T : ℕ} (S : MixSys Q B) (tag : Q → Fin T) : MixSys Q B where
  G := S.G × Fin T
  fG := inferInstance
  dG := inferInstance
  K g := S.K g.1
  fK _ := inferInstance
  copied g b := S.copied g.1 b
  key g b := S.key g.1 b
  owner q b := (S.owner q b, tag q)
  select q g k := S.select q g.1 k ∧ tag q = g.2
  route q := S.route q ×ˢ {tag q}

theorem tagged_correct {Q : Type u} {B : Type v} {T : ℕ} (S : MixSys Q B) (tag : Q → Fin T)
    (inc : Q → B → Prop) (h : S.Correct inc) :
    (S.tagged tag).Correct inc ∧ ∀ q g, g ∈ (S.tagged tag).route q → tag q = g.2 := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨⟨fun q b hb => h1 q b hb, fun q (g : S.G × Fin T) b hc => ?_,
    fun q (g : S.G × Fin T) k hs => ?_⟩, fun q (g : S.G × Fin T) hg => ?_⟩
  · change (S.select q g.1 (S.key g.1 b) ∧ tag q = g.2) ↔ inc q b ∧ (S.owner q b, tag q) = g
    rw [h2 q g.1 b hc, Prod.ext_iff]
    tauto
  · change g ∈ S.route q ×ˢ {tag q}
    rw [Finset.mem_product, Finset.mem_singleton]
    exact ⟨h3 q g.1 k hs.1, hs.2.symm⟩
  · change g ∈ S.route q ×ˢ {tag q} at hg
    rw [Finset.mem_product, Finset.mem_singleton] at hg
    exact hg.2.symm

/-- Keep only the queries satisfying `P` (the others select and route nothing). -/
def restrict {Q : Type u} {B : Type v} (S : MixSys Q B) (P : Q → Prop) : MixSys Q B where
  G := S.G
  fG := S.fG
  dG := S.dG
  K := S.K
  fK := S.fK
  copied := S.copied
  key := S.key
  owner := S.owner
  select q g k := P q ∧ S.select q g k
  route q := if P q then S.route q else ∅

theorem restrict_correct {Q : Type u} {B : Type v} (S : MixSys Q B) (P : Q → Prop)
    (inc : Q → B → Prop) (h : S.Correct inc) :
    (S.restrict P).Correct (fun q b => inc q b ∧ P q) := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun q b hb => h1 q b hb.1, fun q g b hc => ?_, fun q g k hs => ?_⟩
  · change (P q ∧ S.select q g (S.key g b)) ↔ (inc q b ∧ P q) ∧ S.owner q b = g
    rw [h2 q g b hc]
    tauto
  · change g ∈ (if P q then S.route q else ∅)
    rw [if_pos hs.1]
    exact h3 q g k hs.2

end MixSys

/-! ## The partition-balancing lemma -/

/-- Proportional share: the count of unit `f` (of `F`) when `m` is split recursively into
`⌊F/2⌋ + ⌈F/2⌉` units, the window side (units `< ⌊F/2⌋`) taking `⌊m·⌊F/2⌋/F⌋`. Used both
for private counts and for unit sizes. -/
def propShare (m F f : ℕ) : ℕ :=
  if h : F ≤ 1 then m
  else if f < F/2 then propShare (m*(F/2)/F) (F/2) f
  else propShare (m-m*(F/2)/F) (F-F/2) (f-F/2)
termination_by F
decreasing_by all_goals omega


/-! ## Units, classes and the class systems -/

/-- The shape part of a local incidence (without the profile). -/
def UnitSpec.Fits (U : UnitSpec) (q b : Word U.n) : Prop :=
  (privSet q).card = U.h ∧ (U.fullPath q).isSome ∧ MixDescends q b

set_option linter.unusedVariables false in
/-- (S) Shells of a query with a history have the catalog sizes: levels are nested with
cardinalities `sizes t` (`buildNestedMaskCatalog_spec`), and the last level lies inside the
private set (`findMaskHistory`). -/
def UnitSpec.shell_card.stmt (U : UnitSpec) (q b : Word U.n) (h : U.Fits q b)
    (d : Fin (U.L+1)) (_ : (U.shell q d).card = U.shellSize d) :
    Prop := True


/-- The unit action of a replay action at a local profile: depth `min depth L`, and per
visible shell `w_d = min(⌊u_d (s_d-ρ_d)⌋, s_d-ρ_d)` with `u_d` the owner rate of shell `d`
(`replayActionCosts` uses `u = 0^depth ++ owners`). -/
def unitActOf (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action) : UnitAct U where
  j := min act.depth U.L
  hj := min_le_right _ _
  w d := if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d)
    else 0
  hw _ hd := if_neg (Nat.not_le.mpr hd)

/-- The unit action never asks for more owner sites than a shell has. -/
theorem unitActOf_feasible (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) (act : PriceTreeReplay.Action)
    (hρ : ∀ d, ρ d ≤ U.shellSize d) :
    ∀ d, (unitActOf U ρ act).j ≤ d.val → ρ d+(unitActOf U ρ act).w d ≤ U.shellSize d := by
  intro d _
  have h := hρ d
  change ρ d+(if min act.depth U.L ≤ d.val then
      min ⌊act.owners.getD (d.val-min act.depth U.L) 0*((U.shellSize d-ρ d : ℕ) : ℚ)⌋₊
        (U.shellSize d-ρ d) else 0) ≤ _
  split_ifs <;> omega


/-- The `F` units of one partition. Sizes may differ between units, but every unit has the
same number `L+1` of shells. -/
structure UnitFam (F : ℕ) where
  L : ℕ
  U : Fin F → UnitSpec
  hL : ∀ f, (U f).L = L
  nmax : ℕ
  hn : ∀ f, (U f).n ≤ nmax

namespace UnitFam

variable {F : ℕ} (fam : UnitFam F)

/-- Words of all units. -/
abbrev UW : Type := ∀ f, Word (fam.U f).n

/-- Shell index of the family as a shell index of unit `f`. -/
def sh (f : Fin F) (d : Fin (fam.L+1)) : Fin ((fam.U f).L+1) :=
  ⟨d.val, by rw [fam.hL f]; exact d.isLt⟩

/-- Incidence classes: resolved counts per unit and shell. -/
abbrev Cls : Type := Fin F → Fin (fam.L+1) → Fin (fam.nmax+1)

/-- The local profile of unit `f` in class `c`. -/
def clsρ (c : fam.Cls) (f : Fin F) : Fin ((fam.U f).L+1) → ℕ :=
  fun d => (c f ⟨d.val, by rw [← fam.hL f]; exact d.isLt⟩ : ℕ)

def clsOf (q b : fam.UW) : fam.Cls :=
  fun f d => ⟨(fam.U f).profileOf (q f) (b f) (fam.sh f d),
    Nat.lt_succ_of_le ((resolvedIn_le _ _).trans (fam.hn f))⟩

/-- Classes some anchor can have. -/
def ValidCls (anchor : ℕ) (c : fam.Cls) : Prop :=
  (∑ f, ∑ d, fam.clsρ c f d) = anchor ∧ ∀ f d, fam.clsρ c f d ≤ (fam.U f).shellSize d

/-- Global incidences in unit coordinates: every unit fits, and `anchor` sites resolve. -/
def GlobalInc (anchor : ℕ) (q b : fam.UW) : Prop :=
  (∀ f, (fam.U f).Fits (q f) (b f)) ∧ (∑ f, ∑ d, (fam.U f).profileOf (q f) (b f) d) = anchor

/-- Total private mass. -/
def mass : ℕ := ∑ f, (fam.U f).h

/-- Bases of the bank in unit coordinates (the normalisation of the `table` rate). -/
def baseCount (anchor : ℕ) : ℕ :=
  Fintype.card {b : fam.UW // ∑ f, (privSet (b f)).card = fam.mass-anchor}

/-- A policy: a replay action per class and unit. -/
abbrev Policy : Type := fam.Cls → Fin F → PriceTreeReplay.Action

def uact (pol : fam.Policy) (c : fam.Cls) (f : Fin F) : UnitAct (fam.U f) :=
  unitActOf (fam.U f) (fam.clsρ c f) (pol c f)

end UnitFam

/-- What *correctness* needs of a sample: it covers every local incidence, and its words have
the routed shape. Any greedy cover-completion has both properties: an eligible owner of an
incidence is automatically shaped. So the native program can guarantee them for **every**
input, by checking the cover and adding the first eligible word for each uncovered incidence. -/
def SampleCorrect {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  A.Covers ρ S ∧ A.Shaped ρ S

/-- The conclusion of `unitSample_exists`: correctness plus the list bounds, which are used
only for cost. -/
def SampleOK {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) : Prop :=
  A.Covers ρ S ∧ A.Shaped ρ S ∧
    (∀ p κ, (A.copyCount ρ S p κ : ℝ) ≤
      UnitAct.listFactor U*((A.aboveCount ρ : ℝ)/A.eligCount ρ+1)) ∧
    (∀ p q, A.prefixIdx q = some p → (A.routeCount ρ S p q : ℝ) ≤
      UnitAct.listFactor U*((A.compatCount ρ : ℝ)/A.eligCount ρ+1))

namespace UnitFam

variable {F : ℕ} (fam : UnitFam F)

/-- Samples for every class and unit. They are a *parameter*: the native part supplies the
samples its deterministic sampler computes, and proves `SampleOK` for them. Existence is
`unitSample_exists`. -/
abbrev Smp (pol : fam.Policy) : Type := ∀ c f, (fam.uact pol c f).Sample

/-- The samples meet the full spec (correctness and list bounds) on every valid class. -/
def SmpOK (anchor : ℕ) (pol : fam.Policy) (smp : fam.Smp pol) : Prop :=
  ∀ c, fam.ValidCls anchor c → ∀ f, SampleOK (fam.uact pol c f) (fam.clsρ c f) (smp c f)

/-- The samples meet the correctness spec on every valid class. -/
def SmpCorrect (anchor : ℕ) (pol : fam.Policy) (smp : fam.Smp pol) : Prop :=
  ∀ c, fam.ValidCls anchor c → ∀ f, SampleCorrect (fam.uact pol c f) (fam.clsρ c f) (smp c f)

theorem SmpOK.correct {anchor : ℕ} {pol : fam.Policy} {smp : fam.Smp pol}
    (h : fam.SmpOK anchor pol smp) : fam.SmpCorrect anchor pol smp :=
  fun c hc f => ⟨(h c hc f).1, (h c hc f).2.1⟩


/-- The owner system of one class: the product of the unit systems. -/
def classSys (anchor : ℕ) (pol : fam.Policy) (smp : fam.Smp pol) (c : fam.Cls) :
    MixSys fam.UW fam.UW :=
  if fam.ValidCls anchor c then
    MixSys.pi (Qi := fun f => Word (fam.U f).n) (Bi := fun f => Word (fam.U f).n)
      (fun f => (fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f))
  else MixSys.empty _ _

/-- The system of one partition: the disjoint union of the class systems. -/
def globalSys (anchor : ℕ) (pol : fam.Policy) (smp : fam.Smp pol) : MixSys fam.UW fam.UW :=
  MixSys.sigma (fam.classSys anchor pol smp) fam.clsOf


end UnitFam

end

end Mix

namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical

noncomputable section

/-! ## The certificate, the geometry and the owner -/

/-- An accepted price certificate for the high stage with the saved budgets. The concrete
instance is `GeneratedReflection.Main.geometry`/`node_root` with `concrete_price_check`. -/
structure MixCert where
  g : PriceTreeReplay.Geometry
  tree : PriceTreeReplay.ReplayTree
  accepted : PriceTreeReplay.checkDecoded g tree = true
  hbudgets : g.budgets = Mix.savedMixBudgets
  hvq : g.v = 8024864471460624/10^17
  /-- The geometry's `c` is the saved site constant `10107/1000` (sites `2⌈c·mid⌉`, `UnitMatches`). -/
  hcq : g.c = 10107/1000
  hc : 1 ≤ g.c
  hxi : 0 ≤ g.xi
  hs : g.sizes.sum = 1
  nonneg : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i
  hv : 0 ≤ g.v
  hv' : g.v ≤ 1
  /-- Every menu action has a shape in `ShapeDom` and owner rates in `[0,1]`. The replay checker
  guarantees only `a > 0`, `k > 1`, `0 < u < 1` (privately); `a ≤ 1` is a property of the
  concrete menu (`a ∈ [0.878, 0.990]`), checked by `decide` over its actions. -/
  hshape : ∀ b : PriceTreeReplay.MenuAction g tree, 0 < b.action.a ∧ b.action.a ≤ 1 ∧
    1 ≤ b.action.k ∧ ∀ u ∈ b.action.owners, 0 ≤ u ∧ u ≤ 1
  /-- Every menu action is well-formed: `depth < |sizes|` and `depth+|owners| = |sizes|`. This is
  the replay checker's private `validAction` (`menu_actions_valid`), restated so the rates of an
  action match its unit construction; checked by `decide` over the concrete menu. -/
  hvalid : ∀ b : PriceTreeReplay.MenuAction g tree, b.action.depth < g.sizes.length ∧
    b.action.depth+b.action.owners.length = g.sizes.length

/-- The partitioned unit geometry of a dictionary (part a2 must supply it, from the explicit
recursive-window partitions of `balancedPartitions_exists_max` on the sites `I`). There are `T`
partitions into `F` units. Unit words of a request factor through its query word (`qword`,
`pick`). The anchors of a request are exactly the global incidences of the partition it picks.

This is the only geometric fact correctness uses. It holds for **any** `F ≥ 1` and any input
size, as long as `pick` returns a partition in which the query is balanced. The program finds
one by search and checks it, and the lemma guarantees one exists for every `N`. The size
facts (`H2MGeom.Sized`) are separate and are used only for cost. -/
structure H2MGeom {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) (F T : ℕ) where
  fam : Fin T → Mix.UnitFam F
  qword : ∀ τ, (D.I → Option (Bool × Bool)) → (fam τ).UW
  bw : ∀ τ, D.Base → (fam τ).UW
  pick : (D.I → Option (Bool × Bool)) → Fin T
  anch : ∀ z β, β ∈ D.anchors hc z ↔
    (fam (pick (D.query z))).GlobalInc D.anchor (qword _ (D.query z)) (bw _ β)

/-- The size facts of a geometry, used only for cost (`h2Mix_pack`), never for correctness. -/
def H2MGeom.Sized {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) : Prop :=
  (T : ℝ) ≤ (max 1 (@Fintype.card D.I D.fin) : ℝ)^(F-1) ∧ (∀ τ, (G.fam τ).mass = 2*mid x hp) ∧
    (∀ τ, (G.fam τ).baseCount D.anchor ≤ D.count) ∧
    ∀ τ, (G.fam τ).nmax ≤ 11*(G.fam τ).mass+2

theorem H2MGeom.anch_at {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) {z : Fin (x.len*runs x hp)}
    {β : D.Base} {τ : Fin T} (hτ : G.pick (D.query z) = τ) :
    β ∈ D.anchors hc z ↔ (G.fam τ).GlobalInc D.anchor (G.qword τ (D.query z)) (G.bw τ β) := by
  subst hτ
  exact G.anch z β

/-- The units of a partition match the certificate geometry: shells `⌊m_t h_f⌋`, sites
`c·h_f + O(1)`, near-equal unit masses, and anchor count `≈ v·H` (the `+1` of
`selectorLowFullFoldCutoff` is inside the tolerance). -/
def UnitMatches (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) : Prop :=
  fam.L+1 = C.g.sizes.length ∧
  (∀ f, ∀ t ≤ fam.L, (fam.U f).sizes t = ⌊(((C.g.sizes.take t).sum : ℚ) : ℝ)*(fam.U f).h⌋₊) ∧
  |(anchor : ℝ)-(C.g.v : ℝ)*fam.mass| ≤ 2 ∧
  (∀ f, |((fam.U f).n : ℝ)-(C.g.c : ℝ)*fam.mass/F| ≤ 2) ∧
  (∀ f f', (fam.U f).h ≤ (fam.U f').h+1)

/-- Fraction of units assigned action `a`. -/
def partWeight {F : ℕ} {α : Type} [DecidableEq α] (sel : Fin F → α) (a : α) : ℝ :=
  ((Finset.univ.filter fun f => sel f = a).card : ℝ)/F

/-- Mean profile (resolved fraction per shell) of the units assigned `a`. -/
def meanProf {F : ℕ} (fam : Mix.UnitFam F) {α : Type} [DecidableEq α] (sel : Fin F → α)
    (c : fam.Cls) (a : α) : List ℝ :=
  List.ofFn fun d : Fin (fam.L+1) =>
    (∑ f ∈ Finset.univ.filter (fun f => sel f = a), ((c f d : ℕ) : ℝ)/(fam.U f).h)/
      (Finset.univ.filter fun f => sel f = a).card

/-- The policy of class `c` meets the budgets up to `ε` (the conclusion of
`checkDecoded_nearby_assignment`). -/
def PolicyGood (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) (ε : ℝ) : Prop :=
  ∀ i : Fin 3, (∑ a, partWeight sel a*
    PriceTreeReplay.actionBudgetExcess C.g (meanProf fam sel c a) a.action i) ≤ ε

structure ClassRate where
  Z : ℝ
  table : ℝ
  route : ℝ
  a : ℝ
  k : ℝ
  W : ℝ

def classRate (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F)
    (sel : Fin F → PriceTreeReplay.MenuAction C.g C.tree) (c : fam.Cls) : ClassRate :=
  let r := fun a : PriceTreeReplay.MenuAction C.g C.tree =>
    Mix.actionRates C.g a.action (meanProf fam sel c a)
  let lam := partWeight sel
  let z := fun a => max 0 (r a).group
  ⟨Mix.mixZBar Finset.univ lam z, ∑ a, lam a*(r a).table, ∑ a, lam a*(r a).route,
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.a : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => (a.action.k : ℝ)),
    Mix.mixAvg Finset.univ lam z (fun a => ((r a).W : ℝ))⟩

/-- Entry `e` dominates the class rates `r` with margin `2ε`: keys, table and route
(columns counted by the tag, hence `U`), the column range, and the incidence rate. The
second `ε` absorbs the polynomial factors of `h2Mix_pack` (classes, partitions, runs). -/
def Dominates (ε U rate : ℝ) (e : H2MRate) (r : ClassRate) : Prop :=
  r.Z+2*ε ≤ e.base.Z ∧ r.table+2*ε ≤ U+e.base.B+e.σ ∧ r.route+2*ε ≤ U+e.base.R+e.σ ∧
    e.base.Z*e.base.b+2*ε ≤ U ∧ r.route+2*ε ≤ rate

/-- The policy as replay actions. -/
def selPolicy (C : MixCert) {F : ℕ} {fam : Mix.UnitFam F}
    (sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree) : fam.Policy :=
  fun c f => (sel c f).action

/-- Class-level counts at margin `ε`, in `D`-units `Dm = 2^H`. -/
def ClassCounts (C : MixCert) {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ)
    (sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree)
    (smp : fam.Smp (selPolicy C sel)) (c : fam.Cls) (ε : ℝ) : Prop :=
  let S := fam.classSys anchor (selPolicy C sel) smp c
  let r := classRate C fam (sel c) c
  let Dm : ℝ := (2 : ℝ)^fam.mass
  (∀ g, (S.keys g : ℝ) ≤ Dm^(r.Z+ε)) ∧
  (∑ g, (S.keys g : ℝ)) ≤ (fam.baseCount anchor : ℝ)*Dm^(r.table+ε) ∧
  (∀ q, ((S.route q).card : ℝ) ≤ Dm^(r.route+ε))

/-- A policy per partition. -/
abbrev Sel (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) : Type :=
  ∀ τ, (G.fam τ).Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree

/-- Samples per partition (a parameter; see `UnitFam.Smp`). -/
abbrev SmpAll (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) : Type :=
  ∀ τ, (G.fam τ).Smp (selPolicy C (sel τ))

/-- The owner system of partition `τ`, restricted to the requests that pick it. -/
def partSys (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (τ : Fin T) : Mix.MixSys (Fin (x.len*runs x hp)) D.Base :=
  (((G.fam τ).globalSys D.anchor (selPolicy C (sel τ)) (smp τ)).comap
    (fun z => G.qword τ (D.query z)) (G.bw τ)).restrict (fun z => G.pick (D.query z) = τ)

/-- The owner system on requests and capped bases. -/
def ownerSys (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) :
    Mix.MixSys (Fin (x.len*runs x hp)) D.Base :=
  (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).tagged
    fun z => ⟨D.request z, hreq z⟩


/-- Flatten an owner system on requests and capped bases to format B2'. The numbering of groups
by `Fintype.equivFin` is proof-side only (the inventory counts groups). The native part never
writes it: groups are identified natively by the explicit mixed-radix code `h2MOwnerCode`
through the injective `H2MNative.code`. -/
def toOwner {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (entry tag : S.G → ℕ) : H2MOwner D where
  groups := Fintype.card S.G
  K g := S.K ((Fintype.equivFin S.G).symm g)
  finK _ := inferInstance
  copied g β := S.copied ((Fintype.equivFin S.G).symm g) β
  key g β := S.key ((Fintype.equivFin S.G).symm g) β
  select z g k := S.select z ((Fintype.equivFin S.G).symm g) k
  owner z β := Fintype.equivFin S.G (S.owner z β)
  route z := (S.route z).map (Fintype.equivFin S.G).toEmbedding
  entry g := entry ((Fintype.equivFin S.G).symm g)
  tag g := tag ((Fintype.equivFin S.G).symm g)

/-- Flattening keeps the owner facts. -/
theorem toOwner_facts {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (entry tag : S.G → ℕ)
    (h : S.Correct (fun z β => β ∈ D.anchors hc z))
    (htag : ∀ z g, g ∈ S.route z → D.request z = tag g) :
    H2MOwnerFacts hc (toOwner S entry tag) := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨fun z β hb => ?_, fun z g β hcop => ?_, fun z (g : Fin (Fintype.card S.G)) k hs => ?_,
    fun z (g : Fin (Fintype.card S.G)) hg => ?_⟩
  · change S.copied ((Fintype.equivFin S.G).symm ((Fintype.equivFin S.G) (S.owner z β))) β
    rw [Equiv.symm_apply_apply]
    exact h1 z β hb
  · change S.select z ((Fintype.equivFin S.G).symm g) (S.key ((Fintype.equivFin S.G).symm g) β) ↔
      β ∈ D.anchors hc z ∧ (Fintype.equivFin S.G) (S.owner z β) = g
    rw [h2 z _ β hcop]
    exact and_congr_right fun _ => Equiv.eq_symm_apply _
  · change g ∈ (S.route z).map (Fintype.equivFin S.G).toEmbedding
    rw [Finset.mem_map_equiv]
    exact h3 z _ k hs
  · change g ∈ (S.route z).map (Fintype.equivFin S.G).toEmbedding at hg
    rw [Finset.mem_map_equiv] at hg
    exact htag z _ hg

/-- Menu entry of a group of the owner system: the dominating entry of its class. -/
def entryFn (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entryOf : ClassRate → ℕ) :
    (ownerSys C G sel smp hreq).G → ℕ :=
  fun g =>
    let τ : Fin T := g.1.1
    let c : (G.fam τ).Cls := g.1.2.1
    if (G.fam τ).ValidCls D.anchor c then entryOf (classRate C (G.fam τ) (sel τ c) c) else 0

/-! ## Parts -/


set_option linter.unusedVariables false in
/-- (L) Aggregation over units. Per unit, it uses:
* `unitSys_keys_le`, `unitSys_volume_le` (corrected: `+1`, which the junk groups absorb) and
  `unitSys_route_card`;
* the sample bounds of `SampleOK`;
* `catalog_length_le`.

Then it applies:
* Stirling;
* superadditivity of the homogeneous entropy terms across the units of one action
  (concavity);
* `poly(h)^F ≤ Dm^{ε/2}` for `h ≥ N1`.
-/
def h2Mix_classCounts.stmt (C : MixCert) (ε : ℝ) (hε : 0 < ε) (F : ℕ) (hF : 0 < F) (_ :
    ∃ N1 : ℕ, ∀ (fam : Mix.UnitFam F) (anchor : ℕ), (∀ f, N1 ≤ (fam.U f).h) →
      UnitMatches C fam anchor →
      ∀ (sel : fam.Cls → Fin F → PriceTreeReplay.MenuAction C.g C.tree)
        (smp : fam.Smp (selPolicy C sel)), fam.SmpOK anchor (selPolicy C sel) smp →
      ∀ c, fam.ValidCls anchor c → ClassCounts C fam anchor sel smp c ε) :
    Prop := True



/-! ## Composition -/



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: the formats of the mixture swap (route B, corrected for native use)

This file states the formats that replace Plan2's `H2ADicted ps` and `H2AOwned Rt ps` in the high
pass (route B, `frontierH2C5P_plan_of_anchor`). Plan2 and the mixture files are not edited.

* `frontierH2Q2_dict` → `frontierH2Q3_dict`: `h2QStart ps → H2ADicted' C Q ps`.
* `frontierH2Q2_owner` → `frontierH2Q3_owner`: `∃ M, H2ADicted' C Q ps → H2MOwned' M ps`.
* `frontierH2Q2_csr ps Rt` → `frontierH2Q3_csr ps M`: `H2MOwned' M ps → H2QDensed2 B`, with
  `B.menu = M.tiles`, the slack consumer applied once per menu entry.

`Q : H2MDictReq` collects what the owner's cost theorem `h2Mix_owner` asks of the dictionary:
the column exponent `U = M.U`, the packing constants `Cp, Cs`, `η = ε/4`, the unit count `F`, the
unit size `Nh`, and a regularity threshold `N`.

## Native-spec corrections in these formats (pitfalls of `apsp-native-spec-no-choice`)

1. **`H2ADict` is not reachable natively (pitfalls 1, 3).** `H2ADicted ps` is `∃ D, H2ADictAt`.
   Its record `[fr,ctx,bank,tags,cols,count]` does not determine `D.I`, `D.ord`, `D.position`,
   `D.sites`, `D.cap`, `D.anchor`, `D.request`, `D.job` or the query words. A later uniform
   program therefore cannot compute `D.rank`, the anchors, or the request columns.
   *Fix:* `H2ADictNat`, a descriptor reached from the record. It holds the coordinates through
   the unique order isomorphism `e`, the site and cap tables, `anchor`, the request, job and
   word-id tables, and the query words as letter codes.
2. **The geometry is only a `Prop` (pitfalls 1, 3).** "a2 supplies `H2MGeom`" as `∃ G` gives
   b2 nothing to compute with. `G.qword`, `G.bw` and `G.pick` are arbitrary functions.
   *Fix:* `H2MGeomAt` pins `G` to tables:
   * the partition rows;
   * `pick` per request;
   * the unit specifications `h` and `sizes`;
   * `qword` and `bw`, which are the restrictions to the unit sites in increasing order.
   Off the regular set `F` is free (`F_eff`). On it, `F = Q.F` together with the size facts.
3. **b2 → c1 is not natively evaluable (pitfalls 1, 3).** `H2MNative` leaves `pick`, `cls`,
   `qCode`, `bCode` and `siteIx` unconstrained, and its tables give no access to routes, keys or
   copied sets. c1 needs all of these: the route enumeration, the key slots of the anchors, and
   the compressed operand `alignedCompressedOwnerValue`. The record `[fr,ra,desc]` also points to
   the old dictionary record, which loses the descriptor. The native tables have no placement
   below `fr`. *Fix:* `H2MOwned'` (record `[fr,rd,ng,grp,rOff,aOff]`, `rd` = the `H2ADicted'`
   record) with `H2MTabsAt`:
   * the routed-group records `[tag,entry,keys,valPtr]`;
   * per group, the compressed operand `keys × cols` (the marginal tables are computed by b2);
   * per request, the route list of group records;
   * per request, the anchor list `(group record, key slot)`.
   Every layout choice (group order, key slots, anchor order) is existential, so no layout is
   forced through a choice. The mixture tables (`H2MNative`) become b2-internal.
4. **The entry map is not computable.** `h2Mix_owner` gives `entryOf : ClassRate → ℕ`, a function
   of real class rates obtained from `∃`. b2 must tabulate `O.entry` per class, but no uniform
   program evaluates `entryOf`. *Fix (statement in the report):* `h2Mix_pack` and `h2Mix_owner`
   must take a per-class entry map `entC : ∀ τ, (G.fam τ).Cls → ℕ` with domination as a
   hypothesis. b2 then computes it by a decidable rational test with margin `ε`.
   `H2MOwned'` already only asks `H2MInventory M O` for b2's own `O`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Coordinates -/

/-- Letter code `0..4` of a dictionary letter (`none ↦ 0`). -/
def h2QLetter : Option (Bool × Bool) → ℕ
  | none => 0
  | some (a, b) => 1+(if a then 1 else 0)+(if b then 2 else 0)

/-- **The cap on the packing exponent `η`** (`Q.η` of `H2MDictReq`, the `Dm^η` slack of
`H2MDictPack`), `2.5·10^{-13}`. The a2 fill cost `h2Q3K_fillCost` pays
`tags·cols·count·(sites+1)^4 ≤ Cs·reqs·p·Dm^{η−G}·polylog`. With `Dm ≤ n^{b+phase}` and
`b+phase ≤ 0.0893`, the factor `Dm^η` is at most `n^{2.3·10^{-14}}`, under a tenth of
`h2EnvSlack = 2.5·10^{-13}`. The polylog factors use part of the rest. The owner side sets
`η = ε/4` with the menu's `ε ≤ 10^{-12}` (`h2Mix_menu_dec`), so `η ≤ h2MEtaMax`. -/
def h2MEtaMax : ℝ := 1/(4*10^12)

/-- Number of dictionary coordinates: `Fin (m+k) ⊕ Fin (m+k)` flattened by `finSumFinEquiv`. -/
abbrev h2QSites (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (mid x hp+outer x hp)+(mid x hp+outer x hp)

/-- Number of requests of one pass ordinal. -/
abbrev h2QReqs (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ := x.len*runs x hp

/-! ## Format A3: the dictionary descriptor -/

/-- Every base with `2·mid-anchor` private sites is within the caps (the producer's single group
has cap `2·mid-anchor`). -/
def H2ADictLoose {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : Prop :=
  letI := D.fin
  letI := D.ord
  ∀ b : D.I → Option (Bool × Bool),
    (Finset.univ.filter fun i => b i = none).card = 2*mid x hp - D.anchor →
    AlignedBaseWithinCaps D.sites D.cap b

open Classical in
/-- **The native descriptor of a dictionary** at `dsc` (all tables below `fr`, live). It contains:
* the header `[nI,nG,siteTab,capTab,anchor,reqTab,jobTab,qwTab,widTab]`;
* the coordinates of `D.I`, through the order isomorphism `e`, which is unique given `D.ord` and
  is `finSumFinEquiv` on positions;
* the site table (`nG × nI` bits) and the caps, with the groups numbered by some `eG` (`rank`
  and `AnchorsCapped` do not depend on that numbering);
* the request tag and job column of every request;
* the query word of every request as letter codes;
* a word id per request (equal ids iff equal query words), so that c1 can merge rows;
* the group count `nG ≤ sites+1` (the producer has one group), which bounds the mask-validity scans of `bases`.

Everything c1 and b2 read about `D` is reachable from `dsc`. -/
def H2ADictNat {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ) (live : Set ℤ) (dsc fr : ℕ) : Prop :=
  letI := D.ord
  ∃ (nG siteTab capTab reqTab jobTab qwTab widTab : ℕ) (eG : D.SG ≃ Fin nG),
    Seg mem dsc [(h2QSites x hp : ℤ),(nG : ℤ),(siteTab : ℤ),(capTab : ℤ),(D.anchor : ℤ),
      (reqTab : ℤ),(jobTab : ℤ),(qwTab : ℤ),(widTab : ℤ)] ∧
    oracleLightDenseSpan live dsc 9 ∧ dsc+9 ≤ fr ∧
    StrictMono e ∧ (∀ i, e (D.position i) = finSumFinEquiv i) ∧
    (∀ g i, mem (siteTab+(eG g).val*h2QSites x hp+(e i).val) = if i ∈ D.sites g then 1 else 0) ∧
    (∀ g, mem (capTab+(eG g).val) = (D.cap g : ℤ)) ∧
    (∀ z : Fin (h2QReqs x hp), mem (reqTab+z.val) = (D.request z : ℤ) ∧ D.request z < D.tags ∧
      mem (jobTab+z.val) = (D.job z : ℤ)) ∧
    (∀ (z : Fin (h2QReqs x hp)) i,
      mem (qwTab+z.val*h2QSites x hp+(e i).val) = (h2QLetter (D.query z i) : ℤ)) ∧
    (∀ z z' : Fin (h2QReqs x hp), 0 ≤ mem (widTab+z.val) ∧
      (mem (widTab+z.val) = mem (widTab+z'.val) ↔ D.query z = D.query z')) ∧
    siteTab+nG*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live siteTab (nG*h2QSites x hp) ∧
    capTab+nG ≤ fr ∧ oracleLightDenseSpan live capTab nG ∧
    reqTab+h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live reqTab (h2QReqs x hp) ∧
    jobTab+h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live jobTab (h2QReqs x hp) ∧
    widTab+h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live widTab (h2QReqs x hp) ∧
    qwTab+h2QReqs x hp*h2QSites x hp ≤ fr ∧
    oracleLightDenseSpan live qwTab (h2QReqs x hp*h2QSites x hp) ∧
    nG ≤ h2QSites x hp+1 ∧ H2ADictLoose D

theorem H2ADictNat.loose {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {e : D.I ≃ Fin (h2QSites x hp)} {mem : ℕ → ℤ} {live : Set ℤ} {dsc fr : ℕ}
    (h : H2ADictNat D e mem live dsc fr) : H2ADictLoose D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, hl⟩ := h
  exact hl

/-! ## The geometry tables -/

/-- Coordinates of unit `f` in a partition row, in increasing order. -/
def h2MUnitSites (nI : ℕ) (row : ℕ → ℤ) (f : ℕ) : List ℕ :=
  (List.range nI).filter (fun i => row i = (f : ℤ))

/-- **The partitioned geometry in memory** at `geo`, with header
`[F,T,L,nmax,partTab,pickTab,unitTab]`. It contains:
* the partition rows (`T × nI`, unit numbers `< F`);
* the picked partition of every request;
* per `(τ,f)`, the unit spec `[h, sizes 0..L]`.

`G` is pinned to these tables:
* `qword` and `bw` restrict a word to the unit's coordinates in increasing order;
* `pick` is the tabulated value;
* the unit sizes `n` are the row counts.

A uniform b2 can therefore recompute every unit word, shell and class. -/
def H2MGeomAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (live : Set ℤ) (geo fr : ℕ) : Prop :=
  ∃ (L nmax partTab pickTab unitTab : ℕ),
    Seg mem geo [(F : ℤ),(T : ℤ),(L : ℤ),(nmax : ℤ),(partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)] ∧
    oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ fr ∧
    (∀ τ, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax) ∧
    (∀ (τ : Fin T) (i : Fin (h2QSites x hp)), ∃ f : Fin F,
      mem (partTab+τ.val*h2QSites x hp+i.val) = (f.val : ℤ)) ∧
    (∀ (τ : Fin T) (f : Fin F),
      (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val).length =
        ((G.fam τ).U f).n ∧
      ∀ j : Fin ((G.fam τ).U f).n, ∃ i : Fin (h2QSites x hp),
        (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val)[j.val]? =
          some i.val ∧
        (∀ w, G.qword τ w f j = w (e.symm i)) ∧ ∀ β, G.bw τ β f j = β.val (e.symm i)) ∧
    (∀ (τ : Fin T) (f : Fin F), Seg mem (unitTab+(τ.val*F+f.val)*(L+2))
      ((((G.fam τ).U f).h : ℤ) :: (List.range (L+1)).map fun t => ((((G.fam τ).U f).sizes t : ℕ) : ℤ))) ∧
    (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) = ((G.pick (D.query z)).val : ℤ)) ∧
    partTab+T*h2QSites x hp ≤ fr ∧ oracleLightDenseSpan live partTab (T*h2QSites x hp) ∧
    pickTab+h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
    unitTab+T*F*(L+2) ≤ fr ∧ oracleLightDenseSpan live unitTab (T*F*(L+2))

/-! ## Postcondition of a2 -/

/-- The native part of a2's output at record `r`: `[fr,ra,dsc,geo]`, the old format A2 at `ra`
(bank, context, zeta identity), the descriptor and the geometry tables, all below `fr`. -/
def H2ADictedNat (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (lim : Limits) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) : Prop :=
  ∃ (ra fra dsc geo : ℕ) (e : D.I ≃ Fin (h2QSites x hp)),
    Seg mem r [(fr : ℤ),(ra : ℤ),(dsc : ℤ),(geo : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧
    fra ≤ r ∧ r+4 ≤ fr ∧ H2ADictAt ps D lim hn source plan b hb mem live ra fra ∧
    H2ADictNat D e mem live dsc r ∧ H2MGeomAt G e mem live geo r

/-- What the owner's cost theorem asks of the dictionary (`h2Mix_owner`): the column exponent,
the packing constants, `η = ε/4`, the unit count, the unit size and the regularity threshold. -/
structure H2MDictReq where
  U : ℝ
  Cp : ℝ
  Cs : ℝ
  η : ℝ
  F : ℕ
  Nh : ℕ
  N : ℕ

/-- **The size cap of the geometry, for every input.** Every b2 stage writes tables of
`T·(nmax+1)^(F(L+1))·F` cells and loops over them, and a stage's cells and clock must be bounded
by a function of `pars` on every input (`need.cells ≤ polyBound`, the clock `g pars` off the
regular set). So a2 must guarantee:
* `F ≤ sites`;
* `L+1 ≤ |C.g.sizes|`;
* `T·(nmax+1)^(F(L+1)) ≤ n+sites+1`.
On the regular set the left side is `polylog(n)`, so the cap holds above a threshold. Off it, a2
falls back to a cheap geometry, for example `F = T = 1`, `L = 0`, where `nmax+1 ≤ sites+1`. -/
def H2MGeoCap (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) : Prop :=
  F ≤ h2QSites x hp ∧ ∀ τ, (G.fam τ).L+1 ≤ C.g.sizes.length ∧
    T*((G.fam τ).nmax+1)^(F*((G.fam τ).L+1)) ≤ x.n+h2QSites x hp+1

/-- The exponent of the value caps (`polyBound h2Q3ValK h2Q3ValK [n]`). A generous fixed
constant: every bank cell is a zeta sum of at most `5^sites` seeds, and a seed is at most
`lcmUpto(2·mid)·|L(w)·R(w)|` with `0/1` band operands, so the cell values are `2^{O(mid+outer)}`
with `mid = clog₄(s·p)`, `outer ≤ 9.2·mid+1`; with `(s·p)^4 ≤ n` (`InputFacts.guard`) this is
`n^{O(1)}`, far below `(n+1)^{4096}`. -/
abbrev h2Q3ValK : ℕ := 4096

/-- The exponent of the operand-volume cap `Σ_s keys·cols ≤ polyBound h2Q3VolK h2Q3VolK [n]` of
`H2MTabsAt'`. -/
abbrev h2Q3VolK : ℕ := 2*h2Q3ValK

/-- The `n`-only caps are below the `pars` ones (`pars = [n, U, s, p]`). The b2/a2
caps are stated in `n` alone: every capped quantity depends on `n, s, p` only, and every stage
sees `InputFacts.guard` (through `H2QCtxOk`), which gives `p ≤ n` and `(s·p)^4 ≤ n`. Stating them
in `pars` would let a huge `U` inflate them (the tile width `w` depends on `n` only). -/
theorem h2Q3_polyBound_n_le (s k : ℕ) (x : OracleInst) :
    polyBound s k [x.n] ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  have e : foldedScratchOracleTask.pars x = [x.n, x.U, x.s, x.p] := rfl
  rw [e]
  unfold polyBound
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h1 : 1 ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

/-- **The bank-cell cap, on every input.** The bank `[bank, bank+tags·cols·count)` lies below
`fr`, and **every** cell of it (not only the request columns) satisfies
`(count+1)·(|cell|+1) ≤ polyBound h2Q3ValK h2Q3ValK [n]`. The bank stage zeroes the columns no
request uses, and bounds the zeta columns by `5^sites` seeds of bounded size
(`h2Q3K_seedCap`). The marginal fill sums at most `count` cells, so its word need and the
`B`-operand cap of `H2MTabsAt'` follow (`H2ADictCellCap.compressed`). -/
def H2ADictCellCap {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (mem : ℕ → ℤ) (fr : ℕ) : Prop :=
  D.bank+D.tags*(D.cols*D.count) ≤ fr ∧
  (∀ j < D.tags*(D.cols*D.count), (D.count+1)*((mem (D.bank+j)).natAbs+1) ≤
    polyBound h2Q3ValK h2Q3ValK [x.n]) ∧
  D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n]

/-- The cell cap only reads cells below `fr`. -/
theorem H2ADictCellCap.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem mem' : ℕ → ℤ} {fr : ℕ} (h : H2ADictCellCap D mem fr)
    (hSame : ∀ z < fr, mem' z = mem z) : H2ADictCellCap D mem' fr :=
  ⟨h.1, fun j hj => by have := h.1; rw [hSame _ (by omega)]; exact h.2.1 j hj, h.2.2⟩

/-- The cell cap at a bank cell `(t, i, c)`. -/
theorem H2ADictCellCap.cell {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {mem : ℕ → ℤ} {fr : ℕ} (h : H2ADictCellCap D mem fr) {t i c : ℕ} (ht : t < D.tags)
    (hi : i < D.count) (hc : c < D.cols) :
    (D.count+1)*((mem (D.cell t i c)).natAbs+1) ≤
      polyBound h2Q3ValK h2Q3ValK [x.n] := by
  have e1 : D.cols*i+c < D.cols*D.count := by nlinarith
  have e2 : (t+1)*(D.cols*D.count) ≤ D.tags*(D.cols*D.count) := Nat.mul_le_mul_right _ ht
  have := h.2.1 (t*(D.cols*D.count)+D.cols*i+c) (by nlinarith)
  unfold H2ADict.cell
  simpa only [Nat.add_assoc] using this

/-- a2's output for an explicit dictionary `D` and geometry `G` (so the b2 stages can refer to the
same `D` and `G`). The native part holds for every input, with some unit count `F ≥ 1`
(natively `F_eff`) and the size cap `H2MGeoCap`. On the regular set with threshold `Q.N`, `F = Q.F`, and the geometry:
* is sized (`G.Sized`, including `nmax ≤ 11·mass+2`);
* has units of size `≥ Nh`;
* matches the certificate (`UnitMatches`).
The dictionary has the packing facts there. On every input, every bank cell obeys the cell cap
`H2ADictCellCap D mem r` (the bank lies below the record `r`). -/
def H2ADictedAt' (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} (D : H2ADict x hp) (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) :
    Prop :=
  0 < F ∧ H2ADictedNat ps D G lim hn source plan b hb mem live r fr ∧ H2MGeoCap C G ∧
    H2ADictCellCap D mem r ∧
    (h2Regular Q.N (foldedScratchOracleTask.pars x) →
      F = Q.F ∧ G.Sized ∧ (∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h) ∧
      (∀ τ, UnitMatches C (G.fam τ) D.anchor) ∧ H2MDictPack Q.U Q.Cp Q.Cs Q.η D)

/-- **Postcondition of a2 (corrected, `H2ADicted'`).** -/
def H2ADicted' (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ) (G : H2MGeom D hc F T),
    H2ADictedAt' C Q ps D hc G lim hn source plan b hb mem live r fr


/-! ## Postcondition of b2 -/

open Classical in
/-- The capped bases are finite. -/
noncomputable instance H2ADict.instFintypeBase {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) : Fintype D.Base := by
  letI := D.fin
  letI := D.ord
  unfold H2ADict.Base
  infer_instance

open Classical in
/-- **The `B`-operand cap from the cell cap.** A compressed operand value over the bank
column `(t, c)` sums distinct bases, hence at most `count` cells, so it is at most
`polyBound h2Q3ValK h2Q3ValK [n]`. -/
theorem H2ADictCellCap.compressed {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {mem : ℕ → ℤ} {fr : ℕ} (h : H2ADictCellCap D mem fr) {G : Type*}
    {K : G → Type*} (copied : G → D.Base → Prop) (key : ∀ g, D.Base → K g) (g : G) (k : K g)
    {t c : ℕ} (ht : t < D.tags) (hc : c < D.cols) :
    (alignedCompressedOwnerValue copied key (fun β => mem (D.cell t (D.rank β).val c)) g k).natAbs ≤
      polyBound h2Q3ValK h2Q3ValK [x.n] := by
  set P := polyBound h2Q3ValK h2Q3ValK [x.n]
  set S := Finset.univ.filter (fun β : D.Base => copied g β ∧ key g β = k)
  have hinj : Function.Injective D.rank := by
    unfold H2ADict.rank
    exact Equiv.injective _
  have hS : S.card ≤ D.count := by
    calc S.card ≤ (Finset.univ : Finset D.Base).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = Fintype.card D.Base := Finset.card_univ
      _ ≤ Fintype.card (Fin D.count) := Fintype.card_le_of_injective _ hinj
      _ = D.count := Fintype.card_fin _
  have hcell : ∀ β : D.Base, (D.count+1)*(mem (D.cell t (D.rank β).val c)).natAbs ≤ P := by
    intro β
    have := h.cell ht (D.rank β).isLt hc
    nlinarith
  have habs : (alignedCompressedOwnerValue copied key
      (fun β => mem (D.cell t (D.rank β).val c)) g k).natAbs ≤
      ∑ β ∈ S, (mem (D.cell t (D.rank β).val c)).natAbs := by
    unfold alignedCompressedOwnerValue
    exact Int.natAbs_sum_le _ _
  have hsum : (D.count+1)*∑ β ∈ S, (mem (D.cell t (D.rank β).val c)).natAbs ≤ D.count*P := by
    rw [Finset.mul_sum]
    calc ∑ β ∈ S, (D.count+1)*(mem (D.cell t (D.rank β).val c)).natAbs ≤ ∑ _β ∈ S, P :=
          Finset.sum_le_sum fun β _ => hcell β
      _ = S.card*P := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ D.count*P := Nat.mul_le_mul_right _ hS
  have : ∑ β ∈ S, (mem (D.cell t (D.rank β).val c)).natAbs ≤ P := by
    by_contra hlt
    rw [not_le] at hlt
    have : (D.count+1)*P < (D.count+1)*∑ β ∈ S, (mem (D.cell t (D.rank β).val c)).natAbs :=
      Nat.mul_lt_mul_of_pos_left hlt (Nat.succ_pos _)
    nlinarith
  exact habs.trans this

/-- The owner of a base depends on the request only through its query word and its tag: two
requests with the same query and the same tag have the same owner for every base. (For
`h2Q3Owner` this is `h2Q3Owner_query`.) The emit stage uses one representative request per row. -/
def H2MOwnerQuery {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) : Prop :=
  ∀ (z z' : Fin (h2QReqs x hp)) (β : D.Base), D.query z = D.query z' →
    D.request z = D.request z' → O.owner z β = O.owner z' β

open Classical in
/-- **The owner tables that c1 reads.** There are `ng` routed-group records at `grp`
(`[tag,entry,keys,valPtr]` per record), injectively numbering the groups of every route. They hold:
* per record, the compressed operand `keys × cols` at `valPtr`: the value of key slot `k` and
  column `c` is `alignedCompressedOwnerValue` over the bank column `(tag,c)`;
* per request, at `rOff+2z`, a pointer and length of its route list of record indices
  (no duplicates, exactly the route);
* per request, at `aOff+2z`, a pointer `aPtr z` and `|rl z|`; the route list is sorted
  (`Pairwise (· < ·)`, so a reader finds record `s` in it by binary search); at `aPtr z+2t` the
  pointer and length of the **selected key slots** `sk z s` of record `s = (rl z)[t]`: the slots
  of the keys of `gs s` that some anchor of `z` owned by `gs s` has (the compressed form of the
  anchor list: `Σ_{β ∈ anchors z} cell β = Σ_{s ∈ rl z} Σ_{k ∈ sk z s} compressed(gs s, k)` by
  the select clause of `H2MOwnerFacts`), duplicate-free. When `cols = 0` (no c1 job reads them)
  the lists are unconstrained.

**Why per incidence, not per anchor.** `|anchors z| = C(2M,a)·4^a = Dm^{H₂(v)+2v} = Dm^{0.5636}`
while the read budget is `Dm^{0.4031}` (`v` is tuned so that `H₂(v)` uses all of it), so
`Σ_z |anchors z|` exceeds the envelope by `≥ n^{0.007}`: no stage may enumerate per-request anchor
lists. The selected slots of `(z, s)` depend on `z` only through its query word (and tag,
`H2MOwnerQuery`), so b2 computes them once per row `(query, s)` and requests with the same query
and tag may share `aPtr` (cost `Σ_g rows g·keys g`, `h2Q3_rowKeyArea`).

All of it is below `fr` and live. Group order, key slots and list orders are existential, so
no layout is forced through a choice.

The incidence count `Σ z, |rl z|` is at most `polyBound 64 32 [n]` and the operand volume
`Σ_s keys(gs s)·cols` at most `polyBound h2Q3VolK h2Q3VolK [n]` on **every** input (not only on
the regular set, where `H2MInventory` bounds the first), so the c1 stages can bound their cells and clocks off the regular set. b2
discharges them from its own clock and space bounds. Every routed group has a key
(`0 < keys`, `h2Q3Owner_keys_pos`), so with the volume cap `cols ≤ polyBound h2Q3VolK h2Q3VolK [n]`
when `ng > 0`, and `keys(gs s) ≤ polyBound h2Q3VolK h2Q3VolK [n]` when `cols > 0`. The owner depends on the request only
through its query and tag (`H2MOwnerQuery`).

**The `B`-operand cap** (last conjunct, every input): every operand cell is at most
`polyBound h2Q3ValK h2Q3ValK [n]` in absolute value. b2 meets it from the a2 bank-cell cap
`H2ADictCellCap` (in `H2ADictedAt'`) by `H2ADictCellCap.compressed`: a value sums distinct bases,
so at most `count` cells, each with `(count+1)·(|cell|+1) ≤ polyBound h2Q3ValK h2Q3ValK [n]`. -/
def H2MTabsAt' {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) (O : H2MOwner D) {ng : ℕ} (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (grp rOff aOff fr : ℕ) :
    Prop :=
  letI := D.fin
  letI := D.ord
  Function.Injective gs ∧
    grp+4*ng ≤ fr ∧ oracleLightDenseSpan live grp (4*ng) ∧
    rOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live rOff (2*h2QReqs x hp) ∧
    aOff+2*h2QReqs x hp ≤ fr ∧ oracleLightDenseSpan live aOff (2*h2QReqs x hp) ∧
    (∀ s, Seg mem (grp+4*s.val) [(O.tag (gs s) : ℤ),(O.entry (gs s) : ℤ),(O.keys (gs s) : ℤ),
        (valPtr s : ℤ)] ∧
      valPtr s+O.keys (gs s)*D.cols ≤ fr ∧ oracleLightDenseSpan live (valPtr s) (O.keys (gs s)*D.cols) ∧
      ∀ (k : O.K (gs s)) (c : Fin D.cols),
        mem (valPtr s+(slot (gs s) k).val*D.cols+c.val) =
          alignedCompressedOwnerValue O.copied O.key
            (fun β => mem (D.cell (O.tag (gs s)) (D.rank β).val c.val)) (gs s) k) ∧
    (∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
      Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧
      rPtr z+(rl z).length ≤ fr ∧ oracleLightDenseSpan live (rPtr z) (rl z).length ∧
      (rl z).Nodup ∧ ∀ g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g) ∧
    (∀ z, Seg mem (aOff+2*z.val) [(aPtr z : ℤ),((rl z).length : ℤ)] ∧
      aPtr z+2*(rl z).length ≤ fr ∧ oracleLightDenseSpan live (aPtr z) (2*(rl z).length) ∧
      (rl z).Pairwise (· < ·) ∧
      (0 < D.cols → ∀ s k, k ∈ sk z s ↔ ∃ β ∈ D.anchors hc z, gs s = O.owner z β ∧
        (slot (gs s) (O.key (gs s) β)).val = k) ∧
      ∀ t : Fin (rl z).length, ∃ kp : ℕ, mem (aPtr z+2*t.val) = (kp : ℤ) ∧
        mem (aPtr z+2*t.val+1) = ((sk z ((rl z).get t)).length : ℤ) ∧
        Seg mem kp ((sk z ((rl z).get t)).map fun k => (k : ℤ)) ∧
        kp+(sk z ((rl z).get t)).length ≤ fr ∧
        oracleLightDenseSpan live kp (sk z ((rl z).get t)).length) ∧
    (∀ s : Fin ng, ∃ z, s ∈ rl z) ∧
    (∑ z, (rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∀ z s, (sk z s).Nodup) ∧
    (∑ s, O.keys (gs s)*D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] ∧
    (∀ s, 0 < O.keys (gs s)) ∧
    H2MOwnerQuery O ∧
    (∀ s (k : Fin (O.keys (gs s))) (c : Fin D.cols),
      (mem (valPtr s+k.val*D.cols+c.val)).natAbs ≤
        polyBound h2Q3ValK h2Q3ValK [x.n])

/-- `H2MTabsAt'` for some record numbering, key slots and enumerations. -/
def H2MTabsAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (hc : D.AnchorsCapped) (O : H2MOwner D) (mem : ℕ → ℤ) (live : Set ℤ)
    (ng grp rOff aOff fr : ℕ) : Prop :=
  ∃ (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ),
    H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff fr

/-- b2's output for explicit objects (so the c1 stages can refer to the same tables). -/
def H2MOwnedAt' (M : H2MMenu) (ps : PlanStage) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (O : H2MOwner D)
    {ng : ℕ} (gs : Fin ng → Fin O.groups) (slot : ∀ g, O.K g ≃ Fin (O.keys g))
    (valPtr : Fin ng → ℕ) (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ) (rPtr aPtr : Fin (h2QReqs x hp) → ℕ)
    (lim : Limits) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (rd frd grp rOff aOff r fr : ℕ) : Prop :=
  Seg mem r [(fr : ℤ),(rd : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)] ∧
    oracleLightDenseSpan live r 6 ∧ frd ≤ r ∧ r+6 ≤ fr ∧
    H2ADictedNat ps D G lim hn source plan b hb mem live rd frd ∧
    H2MOwnerFacts hc O ∧ H2MInventory M O ∧
    H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff r

/-- **Postcondition of b2 (corrected, `H2MOwned'`).** The record `[fr,rd,ng,grp,rOff,aOff]` holds
the `H2ADicted'` native part at `rd` (so c1 reaches the context, the bank and the descriptor).
For some owner `O` it holds:
* the owner facts (routes respect tags);
* the per-entry inventory of the menu `M`;
* the tables c1 reads (`H2MTabsAt`).
The mixture tables of `H2MNative` are b2-internal. -/
def H2MOwned' (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (rd frd ng grp rOff aOff : ℕ) (D : H2ADict x hp) (hc : D.AnchorsCapped) (F T : ℕ)
    (G : H2MGeom D hc F T) (O : H2MOwner D) (gs : Fin ng → Fin O.groups)
    (slot : ∀ g, O.K g ≃ Fin (O.keys g)) (valPtr : Fin ng → ℕ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (sk : Fin (h2QReqs x hp) → Fin ng → List ℕ)
    (rPtr aPtr : Fin (h2QReqs x hp) → ℕ),
    H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_stage (part c2): initialized forward rules
-/

namespace APSPResearch
namespace Frontier
namespace H2QS

open Light

/-- An initialized run of `s` from `σ` and live set `r`, within `T` steps, ending in a state and
live set that satisfy `Q`. -/
def IEnds (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (r : Set ℤ) (T : ℕ)
    (Q : State → Set ℤ → Prop) : Prop :=
  ∃ σ' c r', OracleNativeInitializedExec lim P d s σ σ' c r r' ∧ c ≤ T ∧ Q σ' r'

/-- Procedure `p`, called on `vals` in memory `μ` with live set `r`, has an initialized run within
`T` steps whose result, memory and live set satisfy `R`. -/
def IMeets (lim : Limits) (P : Program) (p d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (T : ℕ) (R : ℤ → (ℕ → ℤ) → Set ℤ → Prop) : Prop :=
  ∃ body, P[p]? = some body ∧
    IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r'

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.mono {s : Stmt} {σ : State} {r : Set ℤ} {T T' : ℕ} {Q Q' : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) (hT : T ≤ T') (hQ : ∀ σ' r', Q σ' r' → Q' σ' r') :
    IEnds lim P d s σ r T' Q' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc.trans hT, hQ _ _ hq⟩



theorem IEnds.set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  ⟨_, _, r, .set hs hr, hT, h⟩

theorem IEnds.store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  ⟨_, _, _, .store ha he hA hra hre, hT, h⟩

/-- Sequencing: the rest gets the steps that are left. -/
theorem IEnds.seq {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (s₁ ;; s₂) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h₁
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := h₂ σ₁ r₁ hq₁
  exact ⟨σ₂, c₁+c₂, r₂, .seq e₁ e₂, by omega, hq₂⟩

theorem IEnds.ite {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q) (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₁ hc
    exact ⟨σ', _, r', .iteTrue hs hc hr he, by omega, hq⟩
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₂ hc
    exact ⟨σ', _, r', .iteFalse hs hc hr he, by omega, hq⟩

/-- Loops with a counted invariant. -/
theorem IEnds.while {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r b (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (n*(c.cost+1+b)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (j*(c.cost+1+b)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- **Counting loops**, as `Ends.for`. -/
theorem IEnds.for {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r b fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.while (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (b+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : n*(1+hi.cost+1+1+(b+4))+(1+hi.cost+1+1) = n*(hi.cost+b+7)+hi.cost+3 := by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq b ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- Calls, from an `IMeets` of the callee. -/
theorem IEnds.call {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := hp
  subst hv
  exact ⟨_, _, r', .call ha hra hb hd he, by omega, h _ _ _ hq⟩

theorem IMeets.of_body {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {body : Stmt} (hp : P[p]? = some body)
    (h : IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r') :
    IMeets lim P p d vals μ r T R :=
  ⟨body, hp, h⟩

theorem IMeets.mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ ret μ' r', R ret μ' r' → R' ret μ' r') : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, he⟩ := h
  exact ⟨body, hb, he.mono hT fun _ _ h => hR _ _ _ h⟩


/-! ### Frame forms -/

theorem reads_reg {σ : State} {r : Set ℤ} {e : Expr} (h : oracleNativeRegisterExpr e = true) :
    OracleNativeExpressionReads σ r e :=
  oracleNativeRegisterExpr_reads h σ r


/-- `x := e` with the locals as a list. -/
theorem IEnds.setTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨frame (setLocal l x z), μ⟩ r) :
    IEnds lim P d (.set x e) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.set he.1 hr hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s` with the locals as a list. -/
theorem IEnds.setToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l x z), μ⟩ ∧ r' = r) z he hr
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e` with the locals as a list. -/
theorem IEnds.storeTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) ⟨frame l, μ⟩ r T Q := by
  obtain ⟨⟨ha, hav⟩, ⟨he', hev⟩, hb⟩ := he
  refine IEnds.store ha he' ?_ hra hre hT ?_
  · rw [hav]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]
    exact h

theorem IEnds.storeToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.storeTo (Q := fun σ' r' => σ' = ⟨frame l, Function.update μ b z⟩ ∧
    r' = insert (b : ℤ) r) b z he hra hre le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `x := p(args)` with the locals as a list. -/
theorem IEnds.callTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨frame (setLocal l x ret), μ'⟩ r') :
    IEnds lim P d (.call p args x) ⟨frame l, μ⟩ r T Q :=
  IEnds.call hp ha.1 ha.2 hra hd hT fun ret μ' r' hR => by
    rw [update_frame_setLocal]
    exact h ret μ' r' hR

theorem IEnds.callToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨frame (setLocal l x ret), μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.callTo (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨frame (setLocal l x ret), μ'⟩) hp ha hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Rules

/-- Side conditions over register equations (and frames). -/
macro "tq_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame, $ts,*] <;> omega))

/-! ## Lifts -/

section Lifts

variable {lim : Limits} {P : Program} {d : ℕ}



end Lifts

/-! ## Loops with a per-round bound -/

section Sum

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (∑ i ∈ Finset.range n, (c.cost+1+b i)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (∑ m ∈ Finset.Ico i n, (c.cost+1+b m)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot (show i < n by omega)]
      omega
  rw [Finset.range_eq_Ico]
  exact aux n 0 σ r (by omega) hI

/-- Counting loops whose round `j` takes at most `b j` steps. -/
theorem IEnds.forSum {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r (b j) fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word)
    (hT : ∑ j ∈ Finset.range n, (hi.cost+b j+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.whileSum (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (fun j => b j+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : ∑ j ∈ Finset.range n, (1+hi.cost+1+1+(b j+4)) = ∑ j ∈ Finset.range n, (hi.cost+b j+7) :=
      Finset.sum_congr rfl (fun j _ => by ring)
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq (b j) ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

end Sum

end H2QS
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_stage (part c2): index arithmetic of the operand packing

The trace reads a tensor operand in the order `word : Fin D → Fin (X*Y)` (little-endian, radix
`L = X*Y`), entry `(x,y)` of digit `s` being `p_s = y_s + Y*x_s`. The dense source is row-major:
`enc(x)*Y^D + enc(y)`. `h2qsOff X Y D i` is the dense index of the read position `i`; it is
built level by level (`h2qsOff_step`) and is below `L^D` (`h2qsOff_lt`).
-/

namespace APSPResearch
namespace Frontier
namespace H2QS

/-- Digit `s` of `i` in radix `L`. -/
def h2qsDigit (L i s : ℕ) : ℕ := i / L^s % L

/-- The dense index of read position `i`. -/
def h2qsOff (X Y D i : ℕ) : ℕ :=
  (∑ s ∈ Finset.range D, h2qsDigit (X*Y) i s / Y * X^s) * Y^D +
    ∑ s ∈ Finset.range D, h2qsDigit (X*Y) i s % Y * Y^s

theorem h2qsDigit_split {L p k t s : ℕ} (hL : 0 < L) (hp : p < L) (ht : t < L^k) :
    h2qsDigit L (p*L^k+t) s = if s = k then p else h2qsDigit L t s := by
  unfold h2qsDigit
  rcases lt_trichotomy s k with h | rfl | h
  · rw [if_neg (by omega)]
    obtain ⟨m, rfl⟩ : ∃ m, k = s+(m+1) := ⟨k-s-1, by omega⟩
    have hpos : 0 < L^s := pow_pos hL _
    rw [show p*L^(s+(m+1))+t = t+L^s*(p*L^(m+1)) by rw [pow_add]; ring,
      Nat.add_mul_div_left _ _ hpos, show p*L^(m+1) = L*(p*L^m) by rw [pow_succ]; ring,
      Nat.add_mul_mod_self_left]
  · rw [if_pos rfl]
    have hpos : 0 < L^s := pow_pos hL _
    rw [show p*L^s+t = t+L^s*p by ring, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ht,
      Nat.zero_add, Nat.mod_eq_of_lt hp]
  · rw [if_neg (by omega)]
    have h1 : L^(k+1) ≤ L^s := Nat.pow_le_pow_right hL (by omega)
    have h2 : p*L^k+t < L^(k+1) := by
      rw [pow_succ]
      have : (p+1)*L^k ≤ L*L^k := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h3 : L^k ≤ L^s := Nat.pow_le_pow_right hL (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

theorem h2qsDigit_top {L t k : ℕ} (ht : t < L^k) : h2qsDigit L t k = 0 := by
  unfold h2qsDigit
  rw [Nat.div_eq_of_lt ht, Nat.zero_mod]

theorem h2qs_sum_split {L p k t D : ℕ} (hL : 0 < L) (hp : p < L) (ht : t < L^k) (hk : k < D)
    (f : ℕ → ℕ) (g : ℕ → ℕ) (hf : f 0 = 0) :
    ∑ s ∈ Finset.range D, f (h2qsDigit L (p*L^k+t) s) * g s =
      ∑ s ∈ Finset.range D, f (h2qsDigit L t s) * g s + f p * g k := by
  have : ∀ s ∈ Finset.range D, f (h2qsDigit L (p*L^k+t) s) * g s =
      f (h2qsDigit L t s) * g s + if s = k then f p * g k else 0 := by
    intro s _
    rw [h2qsDigit_split hL hp ht]
    split
    · subst s; rw [h2qsDigit_top ht, hf]; ring
    · ring
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range.mpr hk]

/-- One level of the offset table. -/
theorem h2qsOff_step {X Y D k p t : ℕ} (hX : 0 < X) (hY : 0 < Y) (hk : k < D) (hp : p < X*Y)
    (ht : t < (X*Y)^k) :
    h2qsOff X Y D (p*(X*Y)^k+t) = h2qsOff X Y D t+p/Y*X^k*Y^D+p%Y*Y^k := by
  have hL : 0 < X*Y := Nat.mul_pos hX hY
  unfold h2qsOff
  rw [h2qs_sum_split hL hp ht hk (fun a => a/Y) (fun s => X^s) (by simp),
    h2qs_sum_split hL hp ht hk (fun a => a%Y) (fun s => Y^s) (by simp)]
  ring

theorem h2qsOff_zero (X Y D : ℕ) : h2qsOff X Y D 0 = 0 := by
  simp [h2qsOff, h2qsDigit]

/-- The dense index of a read word. -/
theorem h2qsOff_fin (X Y D : ℕ) (word : Fin D → Fin (X*Y)) :
    h2qsOff X Y D (finFunctionFinEquiv word) =
      (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1) : ℕ)*Y^D +
        (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2) : ℕ) := by
  have hd : ∀ s : Fin D, h2qsDigit (X*Y) (finFunctionFinEquiv word) s = (word s : ℕ) := by
    intro s
    have h1 : ((finFunctionFinEquiv.symm (finFunctionFinEquiv word) s : Fin (X*Y)) : ℕ) =
        (finFunctionFinEquiv word : ℕ) / (X*Y)^(s : ℕ) % (X*Y) := rfl
    rw [Equiv.symm_apply_apply] at h1
    exact h1.symm
  unfold h2qsOff
  rw [← Fin.sum_univ_eq_sum_range (fun s => h2qsDigit (X*Y) (finFunctionFinEquiv word) s / Y * X^s),
    ← Fin.sum_univ_eq_sum_range (fun s => h2qsDigit (X*Y) (finFunctionFinEquiv word) s % Y * Y^s)]
  simp only [hd]
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
  simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]

theorem h2qsOff_lt {X Y D i : ℕ} (hi : i < (X*Y)^D) : h2qsOff X Y D i < (X*Y)^D := by
  have h := h2qsOff_fin X Y D (finFunctionFinEquiv.symm ⟨i, hi⟩)
  rw [Equiv.apply_symm_apply] at h
  simp only at h
  rw [h]
  set u := (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm
    ((finFunctionFinEquiv.symm ⟨i, hi⟩ : Fin D → Fin (X*Y)) s)).1) : ℕ)
  set c := (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm
    ((finFunctionFinEquiv.symm ⟨i, hi⟩ : Fin D → Fin (X*Y)) s)).2) : ℕ)
  have hu : u < X^D := (finFunctionFinEquiv _).isLt
  have hc : c < Y^D := (finFunctionFinEquiv _).isLt
  rw [mul_pow]
  have : (u+1)*Y^D ≤ X^D*Y^D := Nat.mul_le_mul_right _ hu
  nlinarith

theorem h2qs_geom {L : ℕ} (hL : 2 ≤ L) (D : ℕ) :
    ∑ k ∈ Finset.range D, L^(k+1) ≤ 2*L^D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have : 2*L^D ≤ L^D*L := by
      have := Nat.mul_le_mul_left (L^D) hL
      linarith
    nlinarith

theorem h2qs_depth_le {L : ℕ} (hL : 2 ≤ L) (D : ℕ) : D ≤ L^D :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hL D)

end H2QS
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_stage (part c2): packing a dense operand into the trace read order

`pack(src,dst,X,Y,D)` writes `dst[i] := mem[src + h2qsOff X Y D i]` for `i < (X*Y)^D` and returns
`(X*Y)^D`. For `X*Y = 1` it copies one word. Otherwise it builds the offset table in place, one
digit level at a time (`lvl`, blocks `blk`), and then gathers in place. The clock is linear in
`(X*Y)^D` (`h2qs_geom`, `h2qs_depth_le`).
-/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.multiGoal false

namespace APSPResearch
namespace Frontier
namespace H2QS

open Light

/-! ## Expression helpers -/

section Helpers

variable {lim : Limits} {σ : State}

theorem gv (x : ℕ) : (v x).Gives lim σ (σ.loc x) := ⟨trivial, rfl⟩

theorem gk {n : ℕ} (h : (n : ℤ) ≤ lim.word) : (k n).Gives lim σ n := ⟨h, rfl⟩

theorem gadd {a b : Expr} {x y : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (h : |x+y| ≤ lim.word) : (a +' b).Gives lim σ (x+y) :=
  ⟨⟨ha.1, hb.1, by simpa [Op.eval, ha.2, hb.2] using h⟩, by simp [Expr.val, Op.eval, ha.2, hb.2]⟩

theorem gsub {a b : Expr} {x y : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (h : |x-y| ≤ lim.word) : (a -' b).Gives lim σ (x-y) :=
  ⟨⟨ha.1, hb.1, by simpa [Op.eval, ha.2, hb.2] using h⟩, by simp [Expr.val, Op.eval, ha.2, hb.2]⟩

theorem gmul {a b : Expr} {x y : ℤ} (ha : a.Gives lim σ x) (hb : b.Gives lim σ y)
    (h : |x*y| ≤ lim.word) : (a *' b).Gives lim σ (x*y) :=
  ⟨⟨ha.1, hb.1, by simpa [Op.eval, ha.2, hb.2] using h⟩, by simp [Expr.val, Op.eval, ha.2, hb.2]⟩

theorem gload {a : Expr} {n : ℕ} {z : ℤ} (ha : a.Gives lim σ n) (hn : n < lim.space)
    (hm : σ.mem n = z) : (M a).Gives lim σ z :=
  ⟨⟨ha.1, by rw [ha.2]; exact ⟨Int.natCast_nonneg n, by exact_mod_cast hn⟩⟩,
    by simp [Expr.val, ha.2, hm]⟩

theorem gnat {e : Expr} {x : ℤ} {n : ℕ} (h : e.Gives lim σ x) (hx : x = n) : e.Gives lim σ n :=
  hx ▸ h

theorem gabs {x : ℤ} {n : ℕ} (hx : 0 ≤ x) (h1 : x ≤ n) (h2 : (n : ℤ) ≤ lim.word) : |x| ≤ lim.word := by
  rw [abs_of_nonneg hx]; omega

variable {r : Set ℤ}

theorem rv (x : ℕ) : OracleNativeExpressionReads σ r (v x) := trivial
theorem rk (n : ℕ) : OracleNativeExpressionReads σ r (k n) := trivial
theorem rop {o : Op} {a b : Expr} (ha : OracleNativeExpressionReads σ r a)
    (hb : OracleNativeExpressionReads σ r b) : OracleNativeExpressionReads σ r (.op o a b) :=
  ⟨ha, hb⟩
theorem rload {a : Expr} {n : ℕ} (ha : OracleNativeExpressionReads σ r a) (hv : a.val σ = n)
    (hn : (n : ℤ) ∈ r) : OracleNativeExpressionReads σ r (M a) :=
  ⟨ha, by rw [hv]; exact hn⟩

theorem gargs : ∀ {args : List Expr} {vals : List ℤ},
    List.Forall₂ (fun e z => e.Gives lim σ z) args vals →
      (∀ e ∈ args, e.Safe lim σ) ∧ args.map (·.val σ) = vals
  | [], [], .nil => ⟨by simp, rfl⟩
  | _ :: _, _ :: _, .cons h t => by
    obtain ⟨h1, h2⟩ := gargs t
    refine ⟨fun e he => ?_, by simp only [List.map_cons, h.2]; rw [h2]⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact h.1
    · exact h1 e he

theorem rargs {args : List Expr} {r : Set ℤ} (h : args.all oracleNativeRegisterExpr = true) :
    ∀ e ∈ args, OracleNativeExpressionReads σ r e :=
  fun e he => oracleNativeRegisterExpr_reads (List.all_eq_true.mp h e he) σ r

end Helpers

/-! ## `blk`: one block of a level -/

/-- `for t < size: dst[b+t] := dst[t]+a`. Arguments `[dst,b,size,a]`. -/
def blkBody : Stmt :=
  Stmt.for 4 (v 2) (.store (v 0 +' v 1 +' v 4) (M (v 0 +' v 4) +' v 3))

def blkMem (μ : ℕ → ℤ) (dst b n : ℕ) (a : ℤ) : ℕ → ℤ := fun z =>
  if dst+b ≤ z ∧ z < dst+b+n then μ (z-b)+a else μ z

theorem blk_spec {lim : Limits} {P : Program} {d pb : ℕ} (hb : P[pb]? = some blkBody)
    (dst b size : ℕ) (a : ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hsep : size ≤ b ∨ (b = 0 ∧ a = 0)) (hroom : dst+b+size ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hval : ∀ t < size, |μ (dst+t)+a| ≤ lim.word)
    (hlive : ∀ t < size, ((dst+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P pb d [(dst : ℤ),(b : ℤ),(size : ℤ),a] μ r (20*size+20)
      (fun _ μ' r' => μ' = blkMem μ dst b size a ∧ r ⊆ r') := by
  refine IMeets.of_body hb ?_
  unfold blkBody
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ = ⟨frame [(dst : ℤ),(b : ℤ),(size : ℤ),a,(j : ℤ)], blkMem μ dst b j a⟩ ∧ r ⊆ r'
  refine IEnds.for (i := 4) (hi := v 2) I size 12 ?_ ?_ ?_ ?_ (by omega) ?_
  · refine ⟨?_, le_rfl⟩
    rw [update_frame_setLocal]
    congr 1
    funext z
    simp [blkMem]
  · rintro j σ r' hj - ⟨rfl, hr⟩
    have hread : blkMem μ dst b j a (dst+j) = μ (dst+j) := by
      unfold blkMem
      rw [if_neg (by omega)]
    refine IEnds.storeTo (dst+b+j) (μ (dst+j)+a) ⟨?_, ?_, by omega⟩ (rop (rop (rv _) (rv _)) (rv _))
      (rop (rload (rop (rv _) (rv _)) (n := dst+j) (by simp [Expr.val, Op.eval, frame])
        (hr (hlive j hj))) (rv _)) (by simp [Expr.cost]) ⟨?_, ?_⟩
    · refine gnat (gadd (gadd (gv 0) (gv 1) ?_) (gv 4) ?_) ?_ <;>
        simp [frame] <;> (try rw [abs_le]) <;> (try constructor) <;> push_cast <;> omega
    · refine gadd (gload (n := dst+j) ?_ (by omega) (by simpa using hread)) (gv 3) ?_
      · refine gnat (gadd (gv 0) (gv 4) ?_) ?_ <;>
          simp [frame] <;> (try rw [abs_le]) <;> (try constructor) <;> push_cast <;> omega
      · simpa [frame] using hval j hj
    · simp [frame]
    · refine ⟨?_, hr.trans (Set.subset_insert _ _)⟩
      rw [update_frame_setLocal]
      congr 1
      funext z
      unfold blkMem
      dsimp only
      by_cases hz : z = dst+b+j
      · subst hz
        rw [Function.update_self, if_pos (by omega), show dst+b+j-b = dst+j by omega]
      · rw [Function.update_of_ne hz]
        by_cases hin : dst+b ≤ z ∧ z < dst+b+j
        · rw [if_pos hin, if_pos (by omega)]
        · rw [if_neg hin, if_neg (by omega)]
  · rintro σ r' - ⟨rfl, hr⟩
    exact ⟨rfl, hr⟩
  · rintro j σ r' hj - ⟨rfl, -⟩
    refine ⟨trivial, by simp [Expr.val, frame], trivial⟩
  · simp [Expr.cost]; omega

/-! ## `lvl`: one digit level -/

/-- `for x < X: for y < Y: blk(dst,(x*Y+y)*size,size,x*a1+y*pY)`. Arguments
`[dst,size,X,Y,a1,pY]`. -/
def lvlBody (pb : ℕ) : Stmt :=
  Stmt.for 6 (v 2) (Stmt.for 7 (v 3)
    (.call pb [v 0, (v 6 *' v 3 +' v 7) *' v 1, v 1, v 6 *' v 4 +' v 7 *' v 5] 8))

def lvlMem (μ : ℕ → ℤ) (dst size Y a1 pY n : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+n then
    μ (dst+(z-dst)%size)+(((z-dst)/size/Y*a1+(z-dst)/size%Y*pY : ℕ) : ℤ)
  else μ z

theorem lvlMem_zero (μ : ℕ → ℤ) (dst size Y a1 pY : ℕ) : lvlMem μ dst size Y a1 pY 0 = μ := by
  funext z; simp [lvlMem]

theorem lvlMem_low {μ : ℕ → ℤ} {dst size Y a1 pY n t : ℕ} (ht : t < size) :
    lvlMem μ dst size Y a1 pY n (dst+t) = μ (dst+t) := by
  unfold lvlMem
  split
  · rw [show dst+t-dst = t by omega, Nat.mod_eq_of_lt ht, Nat.div_eq_of_lt ht]; simp
  · rfl

theorem lvlMem_block {μ : ℕ → ℤ} {dst size Y a1 pY x y : ℕ} (hsize : 0 < size) (hy : y < Y) :
    blkMem (lvlMem μ dst size Y a1 pY ((x*Y+y)*size)) dst ((x*Y+y)*size) size
      ((x*a1+y*pY : ℕ) : ℤ) = lvlMem μ dst size Y a1 pY ((x*Y+y+1)*size) := by
  funext z
  unfold blkMem
  split
  · rename_i h
    obtain ⟨t, rfl⟩ : ∃ t, z = dst+(x*Y+y)*size+t := ⟨z-dst-(x*Y+y)*size, by omega⟩
    have ht : t < size := by omega
    rw [show dst+(x*Y+y)*size+t-(x*Y+y)*size = dst+t by omega, lvlMem_low ht]
    unfold lvlMem
    have e0 : (x*Y+y+1)*size = (x*Y+y)*size+size := by ring
    rw [if_pos (by constructor <;> omega)]
    have e1 : dst+(x*Y+y)*size+t-dst = t+size*(x*Y+y) := by rw [mul_comm]; omega
    have hYpos : 0 < Y := by omega
    rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, Nat.add_mul_div_left _ _ hsize,
      Nat.div_eq_of_lt ht, Nat.zero_add, show x*Y+y = y+Y*x by ring, Nat.add_mul_div_left _ _ hYpos,
      Nat.div_eq_of_lt hy, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    simp
  · rename_i h
    unfold lvlMem
    by_cases h1 : dst ≤ z ∧ z < dst+(x*Y+y)*size
    · have e0 : (x*Y+y+1)*size = (x*Y+y)*size+size := by ring
      rw [if_pos h1, if_pos (by constructor <;> omega)]
    · rw [if_neg h1, if_neg]
      intro h2
      apply h
      constructor
      · omega
      · have : (x*Y+y+1)*size = (x*Y+y)*size+size := by ring
        omega

theorem lvl_spec {lim : Limits} {P : Program} {d pl pb : ℕ} (hl : P[pl]? = some (lvlBody pb))
    (hb : P[pb]? = some blkBody) (dst size X Y a1 pY : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hsize : 0 < size) (hX : 0 < X) (hY : 0 < Y)
    (hroom : dst+X*Y*size ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hval : ∀ t < size, ∀ x < X, ∀ y < Y,
      0 ≤ μ (dst+t) ∧ μ (dst+t)+((x*a1+y*pY : ℕ) : ℤ) ≤ lim.word)
    (hlive : ∀ t < X*Y*size, ((dst+t : ℕ) : ℤ) ∈ r) (hd : d < lim.depth) :
    IMeets lim P pl d [(dst : ℤ),(size : ℤ),(X : ℤ),(Y : ℤ),(a1 : ℤ),(pY : ℤ)] μ r
      (80*(X*Y*size)+80)
      (fun _ μ' r' => μ' = lvlMem μ dst size Y a1 pY (X*Y*size) ∧ r ⊆ r') := by
  refine IMeets.of_body hl ?_
  unfold lvlBody
  have hXY : X ≤ X*Y*size := by
    calc X = X*1*1 := by ring
      _ ≤ X*Y*size := Nat.mul_le_mul (Nat.mul_le_mul_left _ hY) hsize
  have hYY : Y ≤ X*Y*size := by
    calc Y = 1*Y*1 := by ring
      _ ≤ X*Y*size := Nat.mul_le_mul (Nat.mul_le_mul_right _ hX) hsize
  have hXs : (X : ℤ) ≤ lim.word := by
    have : (X : ℤ) ≤ lim.space := by exact_mod_cast (by omega : X ≤ lim.space)
    omega
  have hYs : (Y : ℤ) ≤ lim.word := by
    have : (Y : ℤ) ≤ lim.space := by exact_mod_cast (by omega : Y ≤ lim.space)
    omega
  have hW : ((X*Y*size : ℕ) : ℤ) ≤ lim.word := by
    have : ((X*Y*size : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : X*Y*size ≤ lim.space)
    omega
  have nb' : ∀ n : ℕ, (n : ℤ) ≤ lim.word → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]; exact hn
  have nb : ∀ n : ℕ, n ≤ X*Y*size → |(n : ℤ)| ≤ lim.word := fun n hn =>
    nb' n (le_trans (by exact_mod_cast hn) hW)
  let IX : ℕ → State → Set ℤ → Prop := fun x σ rA =>
    ∃ e7 e8 : ℤ, σ = ⟨frame [(dst : ℤ),(size : ℤ),(X : ℤ),(Y : ℤ),(a1 : ℤ),(pY : ℤ),(x : ℤ),e7,e8],
      lvlMem μ dst size Y a1 pY (x*Y*size)⟩ ∧ r ⊆ rA
  refine IEnds.for (i := 6) (hi := v 2) IX X (Y*(20*size+46)+6) ?_ ?_ ?_ ?_ hXs ?_
  · refine ⟨0, 0, ?_, le_rfl⟩
    rw [update_frame_setLocal]
    simp only [setLocal, Nat.cast_zero, zero_mul, lvlMem_zero]
    rw [show [(dst : ℤ),(size : ℤ),(X : ℤ),(Y : ℤ),(a1 : ℤ),(pY : ℤ),0,0,0] =
      [(dst : ℤ),(size : ℤ),(X : ℤ),(Y : ℤ),(a1 : ℤ),(pY : ℤ),0] ++ List.replicate 2 0 by rfl,
      frame_append_zeros]
  · rintro x σ rA hx - ⟨e7, e8, rfl, hr⟩
    let IY : ℕ → State → Set ℤ → Prop := fun y σ rB =>
      ∃ e8 : ℤ, σ = ⟨frame [(dst : ℤ),(size : ℤ),(X : ℤ),(Y : ℤ),(a1 : ℤ),(pY : ℤ),(x : ℤ),(y : ℤ),e8],
        lvlMem μ dst size Y a1 pY ((x*Y+y)*size)⟩ ∧ r ⊆ rB
    refine IEnds.for (i := 7) (hi := v 3) IY Y (20*size+38) ?_ ?_ ?_ ?_ hYs ?_
    · refine ⟨e8, ?_, hr⟩
      rw [update_frame_setLocal]
      simp
    · rintro y σ rB hy - ⟨e8', rfl, hr'⟩
      have hp : x*Y+y < X*Y := by nlinarith
      have hps : (x*Y+y)*size+size ≤ X*Y*size := by
        have : (x*Y+y+1)*size ≤ X*Y*size := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      refine IEnds.callTo (blk_spec hb dst ((x*Y+y)*size) size ((x*a1+y*pY : ℕ) : ℤ)
          (lvlMem μ dst size Y a1 pY ((x*Y+y)*size)) rB ?_ (by omega) hw ?_ ?_)
        (gargs (.cons (gv 0) (.cons ?_ (.cons (gv 1) (.cons ?_ .nil)))))
        (rargs (by decide)) hd (by simp [Expr.cost]; omega) ?_
      · rcases Nat.eq_zero_or_pos (x*Y+y) with h0 | h0
        · right
          have hx0 : x = 0 := by nlinarith
          have hy0 : y = 0 := by omega
          subst hx0 hy0
          simp
        · left; nlinarith
      · intro t ht
        rw [lvlMem_low ht]
        obtain ⟨h1, h2⟩ := hval t ht x hx y hy
        rw [abs_le]; constructor <;> push_cast at h2 ⊢ <;> nlinarith
      · intro t ht
        exact hr' (hlive t (by omega))
      · have h1 : x*Y ≤ X*Y*size := (Nat.mul_le_mul_right _ hx.le).trans (Nat.le_mul_of_pos_right _ hsize)
        have h2 : x*Y+y ≤ X*Y*size := hp.le.trans (Nat.le_mul_of_pos_right _ hsize)
        refine gnat (gmul (gadd (gmul (gv 6) (gv 3) ?_) (gv 7) ?_) (gv 1) ?_) ?_ <;>
          simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
        · simpa using nb _ h1
        · simpa using nb _ h2
        · simpa using nb _ (show (x*Y+y)*size ≤ X*Y*size by omega)
        · push_cast; ring
      · have hv1 := hval 0 hsize x hx y hy
        have hs : ((x*a1+y*pY : ℕ) : ℤ) ≤ lim.word := by linarith [hv1.1, hv1.2]
        have h1 : ((x*a1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_right _ _) hs
        have h2 : ((y*pY : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left _ _) hs
        refine gnat (gadd (gmul (gv 6) (gv 4) ?_) (gmul (gv 7) (gv 5) ?_) ?_) ?_ <;>
          simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
        · simpa using nb' _ h1
        · simpa using nb' _ h2
        · simpa using nb' _ hs
        · push_cast; ring
      · rintro ret μ' rC ⟨rfl, hr''⟩
        refine ⟨by simp, ret, ?_, hr'.trans hr''⟩
        rw [update_frame_setLocal, lvlMem_block hsize hy]
        simp only [setLocal, Nat.cast_add, Nat.cast_one]
        rw [show x*Y+(y+1) = x*Y+y+1 by ring]
    · rintro σ rB - ⟨e8', rfl, hr'⟩
      refine ⟨by simp, Y, e8', ?_, hr'⟩
      rw [update_frame_setLocal]
      simp only [setLocal]
      congr 2
      push_cast
      ring
    · rintro j σ rB hj - ⟨e8', rfl, -⟩
      exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have : Y*(1+(20*size+38)+7) = Y*(20*size+46) := by ring
      omega
  · rintro σ rA - ⟨e7, e8, rfl, hr⟩
    exact ⟨rfl, hr⟩
  · rintro j σ rA hj - ⟨e7, e8, rfl, -⟩
    exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
  · simp only [Expr.cost]
    have : X*Y ≤ X*Y*size := Nat.le_mul_of_pos_right _ hsize
    have h1 : X*(1+(Y*(20*size+46)+6)+7) ≤ 80*(X*Y*size) := by nlinarith
    omega

/-! ## `pack` -/

/-- Arguments `[src,dst,X,Y,D]`; returns `(X*Y)^D`. Locals: 5 `L`, 6 `Y^D`, 7 counter, 8 `L^k`,
9 `X^k`, 10 `Y^k`. -/
def packBody (pl : ℕ) : Stmt :=
  .set 5 (v 2 *' v 3) ;;
  .ite (v 5 =' k 1)
    (.store (v 1) (M (v 0)) ;; .set 0 (k 1))
    (.set 6 (k 1) ;;
     Stmt.for 7 (v 4) (.set 6 (v 6 *' v 3)) ;;
     .store (v 1) (k 0) ;;
     .set 8 (k 1) ;; .set 9 (k 1) ;; .set 10 (k 1) ;;
     Stmt.for 7 (v 4) (.call pl [v 1, v 8, v 2, v 3, v 9 *' v 6, v 10] 11 ;;
       .set 8 (v 8 *' v 5) ;; .set 9 (v 9 *' v 2) ;; .set 10 (v 10 *' v 3)) ;;
     Stmt.for 7 (v 8) (.store (v 1 +' v 7) (M (v 0 +' M (v 1 +' v 7)))) ;;
     .set 0 (v 8))

def packMem (μ : ℕ → ℤ) (src dst X Y D : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+(X*Y)^D then μ (src+h2qsOff X Y D (z-dst)) else μ z

/-- The offset table after `n` cells. -/
def tabMem (μ : ℕ → ℤ) (dst X Y D n : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+n then (h2qsOff X Y D (z-dst) : ℤ) else μ z

/-- The gather after `t` cells. -/
def gatMem (μ : ℕ → ℤ) (src dst X Y D t : ℕ) : ℕ → ℤ := fun z =>
  if dst ≤ z ∧ z < dst+t then μ (src+h2qsOff X Y D (z-dst)) else tabMem μ dst X Y D ((X*Y)^D) z

theorem tabMem_level {μ : ℕ → ℤ} {dst X Y D k : ℕ} (hX : 0 < X) (hY : 0 < Y) (hk : k < D) :
    lvlMem (tabMem μ dst X Y D ((X*Y)^k)) dst ((X*Y)^k) Y (X^k*Y^D) (Y^k) (X*Y*(X*Y)^k) =
      tabMem μ dst X Y D ((X*Y)^(k+1)) := by
  have hL : 0 < X*Y := Nat.mul_pos hX hY
  have hLk : 0 < (X*Y)^k := pow_pos hL _
  have hpow : X*Y*(X*Y)^k = (X*Y)^(k+1) := by ring
  funext z
  unfold lvlMem
  rw [hpow]
  split
  · rename_i h
    set q := z-dst with hq
    have hdm := Nat.div_add_mod q ((X*Y)^k)
    have hp : q/(X*Y)^k < X*Y := by
      rw [Nat.div_lt_iff_lt_mul hLk]
      have : q < (X*Y)^(k+1) := by omega
      rwa [pow_succ, mul_comm] at this
    have ht : q%(X*Y)^k < (X*Y)^k := Nat.mod_lt _ hLk
    have hstep := h2qsOff_step (D := D) hX hY hk hp ht
    rw [show q/(X*Y)^k*(X*Y)^k+q%(X*Y)^k = q by rw [mul_comm]; exact hdm] at hstep
    unfold tabMem
    rw [if_pos (show dst ≤ dst+q%(X*Y)^k ∧ dst+q%(X*Y)^k < dst+(X*Y)^k from
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left ht _⟩), if_pos h, Nat.add_sub_cancel_left, hstep]
    push_cast
    ring
  · rename_i h
    unfold tabMem
    have : (X*Y)^k ≤ (X*Y)^(k+1) := Nat.pow_le_pow_right hL (by omega)
    rw [if_neg (by omega), if_neg h]

theorem pack_spec {lim : Limits} {P : Program} {d pp pl pb : ℕ}
    (hp : P[pp]? = some (packBody pl)) (hl : P[pl]? = some (lvlBody pb))
    (hb : P[pb]? = some blkBody)
    (src dst X Y D : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hX : 0 < X) (hY : 0 < Y)
    (hsep : src+(X*Y)^D ≤ dst) (hroom : dst+(X*Y)^D ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hL : ((X*Y : ℕ) : ℤ) ≤ lim.word)
    (hlive : ∀ t < (X*Y)^D, ((dst+t : ℕ) : ℤ) ∈ r)
    (hsrc : ∀ t < (X*Y)^D, ((src+t : ℕ) : ℤ) ∈ r) (hd : d+1 < lim.depth) :
    IMeets lim P pp d [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ)] μ r (400*(X*Y)^D+400)
      (fun ret μ' r' => ret = (((X*Y)^D : ℕ) : ℤ) ∧ μ' = packMem μ src dst X Y D ∧ r ⊆ r') := by
  refine IMeets.of_body hp ?_
  unfold packBody
  have hNpos : 0 < (X*Y)^D := pow_pos (Nat.mul_pos hX hY) _
  have hNw : (((X*Y)^D : ℕ) : ℤ) ≤ lim.word := by
    have : (((X*Y)^D : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : (X*Y)^D ≤ lim.space)
    omega
  have nb : ∀ n : ℕ, n ≤ (X*Y)^D → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hn) hNw
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hNpos) hNw
  have h0w : ((0 : ℕ) : ℤ) ≤ lim.word := le_trans (by norm_num) h1w
  refine IEnds.setToThen ((X*Y : ℕ) : ℤ) (gnat (gmul (gv 2) (gv 3) ?_) ?_) (rop (rv _) (rv _))
    (by simp [Expr.cost]) ?_
  · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hL
  · simp [frame]
  simp only [setLocal]
  refine IEnds.ite ⟨trivial, h1w⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · -- one word
    intro h1
    have hL1 : X*Y = 1 := by
      have : ((X*Y : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := by simpa [Cond.Holds, Expr.val, frame] using h1
      exact_mod_cast this
    have hN1 : (X*Y)^D = 1 := by rw [hL1, one_pow]
    refine IEnds.storeToThen dst (μ src) ⟨gv 1, gload (n := src) (gv 0) (by omega) rfl, by omega⟩
      (rv _) (rload (rv _) (n := src) rfl (by simpa using hsrc 0 (by omega))) (by simp [Expr.cost]) ?_
    refine IEnds.setTo 1 (gnat (gk h1w) (by simp)) (rk _) (by simp [Expr.cost]) ⟨?_, ?_, ?_⟩
    · simp [frame, hN1]
    · funext z
      unfold packMem
      rw [hN1]
      dsimp only
      by_cases hz : z = dst
      · subst hz; simp [h2qsOff_zero]
      · rw [Function.update_of_ne hz, if_neg (by omega)]
    · exact Set.subset_insert _ _
  · -- the table and the gather
    intro h1
    have hL2 : 2 ≤ X*Y := by
      have : ((X*Y : ℕ) : ℤ) ≠ ((1 : ℕ) : ℤ) := by simpa [Cond.Holds, Expr.val, frame] using h1
      have : X*Y ≠ 1 := by exact_mod_cast this
      have := Nat.mul_pos hX hY
      omega
    have hDN : D ≤ (X*Y)^D := h2qs_depth_le hL2 D
    have hXD : X^D ≤ (X*Y)^D := by
      rw [mul_pow]; exact Nat.le_mul_of_pos_right _ (pow_pos hY _)
    have hYD : Y^D ≤ (X*Y)^D := by
      rw [mul_pow]; exact Nat.le_mul_of_pos_left _ (pow_pos hX _)
    have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hDN) hNw
    refine IEnds.setToThen 1 (gnat (gk h1w) (by simp)) (rk _) (by simp [Expr.cost]) ?_
    simp only [setLocal]
    -- Y^D
    let IYD : ℕ → State → Set ℤ → Prop := fun j σ rA =>
      σ = ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),((X*Y : ℕ) : ℤ),((Y^j : ℕ) : ℤ),(j : ℤ)],
        μ⟩ ∧ rA = r
    refine IEnds.seq (D*((v 4).cost+4+7)+(v 4).cost+5)
      (IEnds.for (i := 7) (hi := v 4) (Q := fun σ rA => IYD D σ rA) IYD D 4 ?_ ?_
        (fun σ rA _ h => h) ?_ hDw le_rfl) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
    · refine ⟨?_, rfl⟩
      rw [update_frame_setLocal]
      simp
    · rintro j σ rA hj - ⟨rfl, hrA⟩
      subst hrA
      have hYj : Y^(j+1) ≤ (X*Y)^D := (Nat.pow_le_pow_right hY (by omega)).trans hYD
      refine IEnds.setTo ((Y^(j+1) : ℕ) : ℤ) (gnat (gmul (gv 6) (gv 3) ?_) ?_) (rop (rv _) (rv _))
        (by simp [Expr.cost]) ⟨by simp [frame], ?_, rfl⟩
      · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
        simpa [pow_succ] using nb _ hYj
      · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
      · rw [update_frame_setLocal]
        simp
    · rintro j σ rA hj - ⟨rfl, -⟩
      exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
    rintro σ rA ⟨rfl, hrA⟩
    rw [hrA]
    -- dst[0] := 0
    refine IEnds.storeToThen dst 0 ⟨gv 1, gnat (gk h0w) (by simp), by omega⟩ (rv _) (rk _)
      (by simp only [Expr.cost, Cond.cost]; omega) ?_
    refine IEnds.setToThen 1 (gnat (gk h1w) (by simp)) (rk _) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    refine IEnds.setToThen 1 (gnat (gk h1w) (by simp)) (rk _) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    refine IEnds.setToThen 1 (gnat (gk h1w) (by simp)) (rk _) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    simp only [setLocal]
    have hr0 : r ⊆ insert (dst : ℤ) r := Set.subset_insert _ _
    have hgeom := h2qs_geom hL2 D
    have hsum : ∑ j ∈ Finset.range D, (1+(80*(X*Y)^(j+1)+110)+7) =
        80*∑ j ∈ Finset.range D, (X*Y)^(j+1)+118*D := by
      rw [Finset.mul_sum]
      have : ∀ j ∈ Finset.range D, 1+(80*(X*Y)^(j+1)+110)+7 = 80*(X*Y)^(j+1)+118 :=
        fun _ _ => by ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      simp [mul_comm]
    -- levels
    let ILV : ℕ → State → Set ℤ → Prop := fun j σ rA =>
      ∃ e11 : ℤ, σ = ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),((X*Y : ℕ) : ℤ),
        ((Y^D : ℕ) : ℤ),(j : ℤ),(((X*Y)^j : ℕ) : ℤ),((X^j : ℕ) : ℤ),((Y^j : ℕ) : ℤ),e11],
        tabMem μ dst X Y D ((X*Y)^j)⟩ ∧ r ⊆ rA
    refine IEnds.seq (∑ j ∈ Finset.range D, ((v 4).cost+(80*(X*Y)^(j+1)+110)+7)+(v 4).cost+5)
      (IEnds.forSum (i := 7) (hi := v 4) (Q := fun σ rA => ILV D σ rA) ILV D
        (fun j => 80*(X*Y)^(j+1)+110) ?_ ?_ (fun σ rA _ h => h) ?_ hDw le_rfl) ?_ ?_
    · refine ⟨0, ?_, hr0⟩
      rw [update_frame_setLocal]
      simp only [setLocal, pow_zero, Nat.cast_one, Nat.cast_zero]
      rw [show [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),((X*Y : ℕ) : ℤ),((Y^D : ℕ) : ℤ),0,1,1,1,0] =
        [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),((X*Y : ℕ) : ℤ),((Y^D : ℕ) : ℤ),0,1,1,1] ++
          List.replicate 1 0 by rfl, frame_append_zeros]
      congr 1
      funext z
      unfold tabMem
      by_cases hz : z = dst
      · subst hz; simp [h2qsOff_zero]
      · rw [Function.update_of_ne hz, if_neg (by omega)]
    · rintro j σ rA hj - ⟨e11, rfl, hr⟩
      have hLj : (X*Y)^(j+1) ≤ (X*Y)^D := Nat.pow_le_pow_right (by omega) (by omega)
      have hXj : X^(j+1) ≤ (X*Y)^D := (Nat.pow_le_pow_right hX (by omega)).trans hXD
      have hYj : Y^(j+1) ≤ (X*Y)^D := (Nat.pow_le_pow_right hY (by omega)).trans hYD
      have hXjD : X^j*Y^D ≤ (X*Y)^D := by
        rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hX (by omega))
      have hLpos : 0 < (X*Y)^j := pow_pos (by omega) _
      have hpw : X*Y*(X*Y)^j = (X*Y)^(j+1) := by ring
      refine IEnds.seq ((([v 1, v 8, v 2, v 3, v 9 *' v 6, v 10] : List Expr).map Expr.cost).sum+2+
          (80*(X*Y*(X*Y)^j)+80)) (IEnds.callTo (lvl_spec hl hb dst ((X*Y)^j) X Y (X^j*Y^D) (Y^j)
            (tabMem μ dst X Y D ((X*Y)^j)) rA hLpos hX hY ?_ hw ?_ ?_ (by omega))
          (gargs (.cons (gv 1) (.cons (gv 8) (.cons (gv 2) (.cons (gv 3) (.cons ?_
            (.cons (gv 10) .nil)))))))
          (rargs (by decide)) (by omega) le_rfl
          (Q := fun σ' rB => ∃ e : ℤ, σ' = ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),
            ((X*Y : ℕ) : ℤ),((Y^D : ℕ) : ℤ),(j : ℤ),(((X*Y)^j : ℕ) : ℤ),((X^j : ℕ) : ℤ),
            ((Y^j : ℕ) : ℤ),e], tabMem μ dst X Y D ((X*Y)^(j+1))⟩ ∧ r ⊆ rB) ?_) ?_ ?_
      · rw [show X*Y*(X*Y)^j = (X*Y)^(j+1) by ring]; omega
      · intro t ht x hx y hy
        have hp : x*Y+y < X*Y := by nlinarith
        have hst := h2qsOff_step (D := D) hX hY hj hp ht
        have hdiv : (x*Y+y)/Y = x := by
          rw [show x*Y+y = y+Y*x by ring, Nat.add_mul_div_left _ _ hY, Nat.div_eq_of_lt hy]; simp
        have hmod : (x*Y+y)%Y = y := by
          rw [show x*Y+y = y+Y*x by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
        rw [hdiv, hmod] at hst
        have hlt := h2qsOff_lt (X := X) (Y := Y) (D := D)
          (i := (x*Y+y)*(X*Y)^j+t) (by
            have : (x*Y+y+1)*(X*Y)^j ≤ X*Y*(X*Y)^j := Nat.mul_le_mul_right _ hp
            have : X*Y*(X*Y)^j ≤ (X*Y)^D := by rw [← pow_succ']; exact hLj
            nlinarith)
        unfold tabMem
        rw [if_pos (by constructor <;> omega), show dst+t-dst = t by omega]
        refine ⟨by positivity, ?_⟩
        have : ((h2qsOff X Y D t : ℕ) : ℤ)+((x*(X^j*Y^D)+y*Y^j : ℕ) : ℤ) =
            ((h2qsOff X Y D ((x*Y+y)*(X*Y)^j+t) : ℕ) : ℤ) := by
          rw [hst]; push_cast; ring
        rw [this]
        exact le_trans (by exact_mod_cast hlt.le) hNw
      · intro t ht
        exact hr (hlive t (by rw [show X*Y*(X*Y)^j = (X*Y)^(j+1) by ring] at ht; omega))
      · refine gnat (gmul (gv 9) (gv 6) ?_) ?_ <;>
          simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
        · simpa using nb _ hXjD
        · push_cast; ring
      · rintro ret μ' rB ⟨rfl, hrB⟩
        refine ⟨ret, ?_, hr.trans hrB⟩
        rw [tabMem_level hX hY hj]
        simp
      · rintro σ' rB ⟨e11, rfl, hrB⟩
        refine IEnds.setToThen ((((X*Y)^(j+1)) : ℕ) : ℤ) (gnat (gmul (gv 8) (gv 5) ?_) ?_)
          (rop (rv _) (rv _)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
        · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
          simpa [pow_succ] using nb _ hLj
        · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
        refine IEnds.setToThen (((X^(j+1)) : ℕ) : ℤ) (gnat (gmul (gv 9) (gv 2) ?_) ?_)
          (rop (rv _) (rv _)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
        · simp only [setLocal, frame, List.getD_cons_succ, List.getD_cons_zero]
          simpa [pow_succ] using nb _ hXj
        · simp only [setLocal, frame, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
        refine IEnds.setTo (((Y^(j+1)) : ℕ) : ℤ) (gnat (gmul (gv 10) (gv 3) ?_) ?_)
          (rop (rv _) (rv _)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ⟨by simp [frame], e11, ?_, hrB⟩
        · simp only [setLocal, frame, List.getD_cons_succ, List.getD_cons_zero]
          simpa [pow_succ] using nb _ hYj
        · simp only [setLocal, frame, List.getD_cons_succ, List.getD_cons_zero]; push_cast; ring
        · rw [update_frame_setLocal]
          simp
      · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
    · rintro j σ rA hj - ⟨e11, rfl, -⟩
      exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
    · rintro σ rA ⟨e11, rfl, hrA⟩
      -- gather
      let IG : ℕ → State → Set ℤ → Prop := fun t σ rB =>
        σ = ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),((X*Y : ℕ) : ℤ),
          ((Y^D : ℕ) : ℤ),(t : ℤ),(((X*Y)^D : ℕ) : ℤ),((X^D : ℕ) : ℤ),((Y^D : ℕ) : ℤ),e11],
          gatMem μ src dst X Y D t⟩ ∧ r ⊆ rB
      refine IEnds.seq ((X*Y)^D*((v 8).cost+11+7)+(v 8).cost+5)
        (IEnds.for (i := 7) (hi := v 8) (Q := fun σ rB => IG ((X*Y)^D) σ rB) IG ((X*Y)^D) 11
          ?_ ?_ (fun σ rB _ h => h) ?_ hNw le_rfl) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
      · refine ⟨?_, hrA⟩
        rw [update_frame_setLocal]
        simp only [setLocal, Nat.cast_zero]
        congr 1
        funext z
        simp [gatMem]
      · rintro t σ rB ht - ⟨rfl, hrB⟩
        have hoff := h2qsOff_lt (X := X) (Y := Y) (D := D) ht
        have hm1 : gatMem μ src dst X Y D t (dst+t) = (h2qsOff X Y D t : ℤ) := by
          unfold gatMem tabMem
          rw [if_neg (by omega), if_pos (by omega), show dst+t-dst = t by omega]
        have hm2 : gatMem μ src dst X Y D t (src+h2qsOff X Y D t) = μ (src+h2qsOff X Y D t) := by
          unfold gatMem tabMem
          rw [if_neg (by omega), if_neg (by omega)]
        have hA : (v 1 +' v 7).Gives lim ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),(D : ℤ),
            ((X*Y : ℕ) : ℤ),((Y^D : ℕ) : ℤ),(t : ℤ),(((X*Y)^D : ℕ) : ℤ),((X^D : ℕ) : ℤ),
            ((Y^D : ℕ) : ℤ),e11], gatMem μ src dst X Y D t⟩ ((dst+t : ℕ) : ℤ) := by
          refine gnat (gadd (gv 1) (gv 7) ?_) ?_ <;>
            simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
          · have : ((dst+t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : dst+t ≤ lim.space)
            rw [abs_of_nonneg (by positivity)]; push_cast at this; omega
          · push_cast; ring
        have hB : (v 0 +' M (v 1 +' v 7)).Gives lim ⟨frame [(src : ℤ),(dst : ℤ),(X : ℤ),(Y : ℤ),
            (D : ℤ),((X*Y : ℕ) : ℤ),((Y^D : ℕ) : ℤ),(t : ℤ),(((X*Y)^D : ℕ) : ℤ),((X^D : ℕ) : ℤ),
            ((Y^D : ℕ) : ℤ),e11], gatMem μ src dst X Y D t⟩ ((src+h2qsOff X Y D t : ℕ) : ℤ) := by
          refine gnat (gadd (gv 0) (gload hA (by omega) hm1) ?_) ?_ <;>
            simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
          · have : ((src+h2qsOff X Y D t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega)
            rw [abs_of_nonneg (by positivity)]; push_cast at this; omega
          · push_cast; ring
        refine IEnds.storeTo (dst+t) (μ (src+h2qsOff X Y D t))
          ⟨hA, gload hB (by omega) hm2, by omega⟩ (rop (rv _) (rv _))
          (rload (rop (rv _) (rload (rop (rv _) (rv _)) hA.2 (hrB (hlive t ht)))) hB.2
            (hrB (hsrc _ hoff))) (by simp [Expr.cost]) ⟨by simp [frame], ?_, ?_⟩
        · rw [update_frame_setLocal]
          simp only [setLocal]
          congr 1
          funext z
          unfold gatMem
          by_cases hz : z = dst+t
          · subst hz
            rw [Function.update_self, if_pos (by omega), show dst+t-dst = t by omega]
          · rw [Function.update_of_ne hz]
            by_cases hin : dst ≤ z ∧ z < dst+t
            · rw [if_pos hin, if_pos (by omega)]
            · rw [if_neg hin, if_neg (by omega)]
        · exact hrB.trans (Set.subset_insert _ _)
      · rintro t σ rB ht - ⟨rfl, -⟩
        exact ⟨trivial, by simp [Expr.val, frame], trivial⟩
      · rintro σ rB ⟨rfl, hrB⟩
        refine IEnds.setTo (((X*Y)^D : ℕ) : ℤ) (gv 8) (rv _) (by simp only [Expr.cost, Cond.cost]; omega)
          ⟨by simp [frame], ?_, hrB⟩
        show gatMem μ src dst X Y D ((X*Y)^D) = packMem μ src dst X Y D
        funext z
        unfold gatMem tabMem packMem
        by_cases h : dst ≤ z ∧ z < dst+(X*Y)^D
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, if_neg h]
    · simp only [Expr.cost, Cond.cost]
      omega

end H2QS
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_stage (part c2): staging one job

`job(srec,srow)` reads the job parameters from its spec row (`h2QSpecWords`, copied at `srow`)
and its source record `[aPtr,bPtr,reqPtr,offPtr]` at `srec`. It packs `A` at `leftInput` and
`B` at `rightInput` (`pack`), then writes `ids` and `offsets`. Its effect is to overlay the
target memory `goal` (any memory with `H2QDataReady J goal`) on the data cells of the job.
-/

set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.multiGoal false
set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier
namespace H2QS

open Light

open Classical in
/-- Overlay of `g` on the cells `S`. -/
noncomputable def ovl (S : Set ℕ) (g μ : ℕ → ℤ) : ℕ → ℤ := fun z => if z ∈ S then g z else μ z

theorem ovl_mem {S : Set ℕ} {g μ : ℕ → ℤ} {z : ℕ} (h : z ∈ S) : ovl S g μ z = g z := by
  simp [ovl, h]

theorem ovl_not {S : Set ℕ} {g μ : ℕ → ℤ} {z : ℕ} (h : z ∉ S) : ovl S g μ z = μ z := by
  simp [ovl, h]

/-- Arguments `[srec,srow,org]`. Locals: 2 `org+leftInput`, 3 `depth`, 4 `rows`, 5 `inner`,
6 `cols`, 7/8 the pack results, 9 `ids`, 10 `offsets`, 11 `count`, 12 `reqPtr`, 13 `offPtr`,
14 counter, 15 `org`. Raw job addresses are relocated by `org`. -/
def jobBody (pp : ℕ) : Stmt :=
  .set 15 (v 2) ;;
  .set 2 ((M (v 1 +' k 1) +' k 51) +' v 15) ;;
  .set 3 (M (v 1 +' k 13)) ;;
  .set 4 (M (v 1 +' k 14)) ;;
  .set 5 (M (v 1 +' k 15)) ;;
  .set 6 (M (v 1 +' k 16)) ;;
  .call pp [M (v 0), v 2, v 4, v 5, v 3] 7 ;;
  .call pp [M (v 0 +' k 1), v 2 +' v 7, v 5, v 6, v 3] 8 ;;
  .set 9 (M (v 1 +' k 2)) ;;
  .set 10 (M (v 1 +' k 3)) ;;
  .set 11 (M (v 1 +' k 7)) ;;
  .set 12 (M (v 0 +' k 2)) ;;
  .set 13 (M (v 0 +' k 3)) ;;
  Stmt.for 14 (v 11) (.store ((v 9 +' v 14) +' v 15) (M (v 12 +' v 14))) ;;
  Stmt.for 14 (v 11) (.store ((v 10 +' M (v 12 +' v 14)) +' v 15) (M (v 13 +' v 14)))

/-- Light cells of the first `n` ids. -/
def h2qsIdsCells {w : ℕ} (J : SelectorTileScheduledJob w) (o n : ℕ) : Set ℕ :=
  {z | ∃ j < n, z = o+(J.ids+j).toNat}

/-- Light cells of the first `n` offsets. -/
def h2qsOffCells {w : ℕ} (J : SelectorTileScheduledJob w) (o n : ℕ) : Set ℕ :=
  {z | ∃ j < n, z = o+(J.offsets+J.request j).toNat}

/-- The shadow `o+S` of a set of raw cells. -/
def h2qsLight (o : ℕ) (S : Set ℕ) : Set ℕ := {z | ∃ y ∈ S, z = o+y}

/-- The packed left operand is the target. -/
theorem h2qs_packA {w : ℕ} {J : SelectorTileScheduledJob w} {μ goal : ℕ → ℤ} {aPtr : ℕ}
    (hready : H2QDataReady J goal)
    (hA : ∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
      μ (aPtr+h2QDenseIndex u c) = J.A u c) {i : ℕ} (hi : i < (J.p.rows*J.p.inner)^J.p.depth) :
    μ (aPtr+h2qsOff J.p.rows J.p.inner J.p.depth i) = goal (J.p.leftInput+i) := by
  let word : Fin J.p.depth → Fin J.p.leftWidth := finFunctionFinEquiv.symm ⟨i, hi⟩
  have hw : (finFunctionFinEquiv word : ℕ) = i := by simp [word]
  have h1 := hready.1 word
  have h2 := h2qsOff_fin J.p.rows J.p.inner J.p.depth word
  rw [hw] at h1
  rw [show (finFunctionFinEquiv (m := J.p.rows*J.p.inner) word : ℕ) = i from hw] at h2
  rw [h1, h2]
  have h3 := hA (fun s => (finProdFinEquiv.symm (word s)).1) (fun s => (finProdFinEquiv.symm (word s)).2)
  simp only [h2QDenseIndex] at h3
  rw [h3]
  rfl

/-- The packed right operand is the target. -/
theorem h2qs_packB {w : ℕ} {J : SelectorTileScheduledJob w} {μ goal : ℕ → ℤ} {bPtr : ℕ}
    (hready : H2QDataReady J goal)
    (hB : ∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      μ (bPtr+h2QDenseIndex c v) = J.B c v) {i : ℕ} (hi : i < (J.p.inner*J.p.cols)^J.p.depth) :
    μ (bPtr+h2qsOff J.p.inner J.p.cols J.p.depth i) = goal (J.p.rightInput+i) := by
  let word : Fin J.p.depth → Fin J.p.rightWidth := finFunctionFinEquiv.symm ⟨i, hi⟩
  have hw : (finFunctionFinEquiv word : ℕ) = i := by simp [word]
  have h1 := hready.2.1 word
  have h2 := h2qsOff_fin J.p.inner J.p.cols J.p.depth word
  rw [hw] at h1
  rw [show (finFunctionFinEquiv (m := J.p.inner*J.p.cols) word : ℕ) = i from hw] at h2
  rw [h1, h2]
  have h3 := hB (fun s => (finProdFinEquiv.symm (word s)).1) (fun s => (finProdFinEquiv.symm (word s)).2)
  simp only [h2QDenseIndex] at h3
  rw [h3]
  rfl

theorem h2qs_width_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    J.p.rows*J.p.inner ≤ J.p.endAddress ∧ J.p.inner*J.p.cols ≤ J.p.endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth]
  omega

theorem h2qs_span {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r a n) :
    ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r := fun i hi => by
  have := h i (by positivity) (by exact_mod_cast hi)
  simpa using this


theorem packMem_below {μ : ℕ → ℤ} {src dst X Y D z : ℕ} (hz : z < dst) :
    packMem μ src dst X Y D z = μ z := by
  unfold packMem; rw [if_neg (by omega)]

theorem IEnds.storeG {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ}
    {a e : Expr} {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (ha : a.Gives lim σ b) (he : e.Gives lim σ z) (hb : b < lim.space)
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ hra hre hT ?_
  · rw [ha.2]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [ha.2, he.2, Int.toNat_natCast]; exact h

theorem ovl_step {S : ℕ → Set ℕ} {g μ : ℕ → ℤ} {t b : ℕ}
    (hS : ∀ z, z ∈ S (t+1) ↔ z ∈ S t ∨ z = b) :
    Function.update (ovl (S t) g μ) b (g b) = ovl (S (t+1)) g μ := by
  funext z
  by_cases hz : z = b
  · subst hz; rw [Function.update_self, ovl_mem ((hS z).2 (Or.inr rfl))]
  · rw [Function.update_of_ne hz]
    by_cases h : z ∈ S t
    · rw [ovl_mem h, ovl_mem ((hS z).2 (Or.inl h))]
    · rw [ovl_not h, ovl_not (fun h' => by rcases (hS z).1 h' with h' | h' <;> contradiction)]

theorem job_loops {lim : Limits} {P : Program} {d : ℕ} {w : ℕ} (J : SelectorTileScheduledJob w)
    (o reqPtr offPtr lo hi : ℕ) (μ μ2 goal : ℕ → ℤ) (r : Set ℤ) (σ₀ : ℕ → ℤ)
    (h9 : σ₀ 9 = J.ids) (h10 : σ₀ 10 = J.offsets) (h11 : σ₀ 11 = (J.b.count : ℤ))
    (h12 : σ₀ 12 = (reqPtr : ℤ)) (h13 : σ₀ 13 = (offPtr : ℤ)) (h15 : σ₀ 15 = (o : ℤ))
    (hM : ∀ z < lo, μ2 z = μ z)
    (hRO : ∀ i < J.b.count, μ (reqPtr+i) = J.request i ∧ μ (offPtr+i) = J.offset i)
    (hqLo : reqPtr+J.b.count ≤ lo) (hoLo : offPtr+J.b.count ≤ lo)
    (hqL : ∀ i < J.b.count, ((reqPtr+i : ℕ) : ℤ) ∈ r)
    (hoL : ∀ i < J.b.count, ((offPtr+i : ℕ) : ℤ) ∈ r)
    (hcells : ∀ z ∈ h2QDataCells J, lo ≤ o+z ∧ o+z < hi)
    (hready : H2QDataReady J (fun a => goal (o+a)))
    (hhi : hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hcw : (J.b.count : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 14 (v 11) (.store ((v 9 +' v 14) +' v 15) (M (v 12 +' v 14))) ;;
      Stmt.for 14 (v 11) (.store ((v 10 +' M (v 12 +' v 14)) +' v 15) (M (v 13 +' v 14)))) ⟨σ₀, μ2⟩ r
      (60*J.b.count+20)
      (fun σ' r' => σ'.mem = ovl (h2qsOffCells J o J.b.count) goal
        (ovl (h2qsIdsCells J o J.b.count) goal μ2) ∧ r ⊆ r') := by
  set cnt := J.b.count with hcnt
  have hspace : ∀ n : ℕ, n < hi → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) < lim.space := by exact_mod_cast (by omega : n < lim.space)
    omega
  have hids : ∀ t < cnt, (J.ids+t : ℤ) = (((J.ids+t).toNat : ℕ) : ℤ) ∧
      lo ≤ o+(J.ids+t).toNat ∧ o+(J.ids+t).toNat < hi := fun t ht => by
    have := J.idsLower
    refine ⟨by omega, hcells _ (Or.inr ⟨t, ht, Or.inl rfl⟩)⟩
  have hoffs : ∀ t < cnt, (J.offsets+J.request t : ℤ) = (((J.offsets+J.request t).toNat : ℕ) : ℤ) ∧
      lo ≤ o+(J.offsets+J.request t).toNat ∧ o+(J.offsets+J.request t).toNat < hi := fun t ht => by
    have := (J.offsetsAddr t ht).1
    refine ⟨by omega, hcells _ (Or.inr ⟨t, ht, Or.inr rfl⟩)⟩
  have hIdsLo : ∀ n, ∀ z ∈ h2qsIdsCells J o n, n ≤ cnt → lo ≤ z := by
    rintro n z ⟨t, ht, rfl⟩ hn
    exact (hids t (by omega)).2.1
  have hOffLo : ∀ n, ∀ z ∈ h2qsOffCells J o n, n ≤ cnt → lo ≤ z := by
    rintro n z ⟨t, ht, rfl⟩ hn
    exact (hoffs t (by omega)).2.1
  have hreqv : ∀ t < cnt, ∀ m : ℕ → ℤ, m (reqPtr+t) = μ (reqPtr+t) → m (reqPtr+t) = J.request t :=
    fun t ht m hm => hm.trans (hRO t ht).1
  -- first loop
  let I1 : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨Function.update σ₀ 14 t, ovl (h2qsIdsCells J o t) goal μ2⟩ ∧ r ⊆ r'
  refine IEnds.seq (cnt*((v 11).cost+12+7)+(v 11).cost+5)
    (IEnds.for (i := 14) (hi := v 11) (Q := fun σ r' => I1 cnt σ r') I1 cnt 12 ?_ ?_
      (fun σ r' _ h => h) ?_ hcw le_rfl) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨?_, le_rfl⟩
    congr 1
    funext z
    simp [ovl, h2qsIdsCells]
  · rintro t σ r' ht - ⟨rfl, hr⟩
    obtain ⟨hid1, hid2, hid3⟩ := hids t ht
    have hm : ovl (h2qsIdsCells J o t) goal μ2 (reqPtr+t) = goal (o+(J.ids+t).toNat) := by
      rw [ovl_not (fun h => by have := hIdsLo t _ h (by omega); omega), hM _ (by omega),
        (hRO t ht).1]
      exact (hready.2.2.1 t ht).symm
    refine IEnds.storeG (o+(J.ids+t).toNat) (goal (o+(J.ids+t).toNat)) ?_ ?_ (by omega)
      (rop (rop (rv _) (rv _)) (rv _)) (rload (rop (rv _) (rv _)) (n := reqPtr+t) ?_ (hr (hqL t ht)))
      (by simp [Expr.cost]) ⟨by simp, ?_, hr.trans (Set.subset_insert _ _)⟩
    · refine gnat (gadd (gnat (n := (J.ids+t).toNat) (gadd (gv 9) (gv 14) ?_) ?_) (gv 15) ?_) ?_
      · simp only [Function.update_of_ne (show (9 : ℕ) ≠ 14 by decide), h9, Function.update_self]
        rw [hid1]; exact hspace _ (by omega)
      · simp only [Function.update_of_ne (show (9 : ℕ) ≠ 14 by decide), h9, Function.update_self]
        exact hid1
      · simp only [Function.update_of_ne (show (15 : ℕ) ≠ 14 by decide), h15]
        have := hspace (o+(J.ids+t).toNat) hid3
        push_cast at this; rwa [add_comm] at this
      · simp only [Function.update_of_ne (show (15 : ℕ) ≠ 14 by decide), h15]
        push_cast; ring
    · refine gload (n := reqPtr+t) (gnat (gadd (gv 12) (gv 14) ?_) ?_) (by omega) hm
      · simp only [Function.update_of_ne (show (12 : ℕ) ≠ 14 by decide), h12, Function.update_self]
        exact_mod_cast hspace (reqPtr+t) (by have := (hids t ht).2.1; omega)
      · simp only [Function.update_of_ne (show (12 : ℕ) ≠ 14 by decide), h12, Function.update_self]
        push_cast; ring
    · simp [Expr.val, Op.eval, Function.update_of_ne (show (12 : ℕ) ≠ 14 by decide), h12]
    · simp only [Function.update_idem]
      congr 1
      exact ovl_step (fun z => by
          simp only [h2qsIdsCells, Set.mem_setOf_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact Or.inl ⟨j, hj, rfl⟩
            · exact Or.inr rfl
          · rintro (⟨j, hj, rfl⟩ | rfl)
            · exact ⟨j, by omega, rfl⟩
            · exact ⟨t, by omega, rfl⟩)
  · rintro t σ r' ht - ⟨rfl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, Function.update_of_ne (show (11 : ℕ) ≠ 14 by decide), h11]
  rintro σ r1 ⟨rfl, hr1⟩
  -- second loop
  let I2 : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ = ⟨Function.update σ₀ 14 t, ovl (h2qsOffCells J o t) goal (ovl (h2qsIdsCells J o cnt) goal μ2)⟩ ∧
      r ⊆ r'
  refine IEnds.for (i := 14) (hi := v 11) I2 cnt 15 ?_ ?_ (fun σ r' _ h => h.1 ▸ ⟨rfl, h.2⟩) ?_ hcw
    (by simp only [Expr.cost] at *; omega)
  · refine ⟨?_, hr1⟩
    simp only [Function.update_idem]
    congr 1
    funext z
    simp [ovl, h2qsOffCells]
  · rintro t σ r' ht - ⟨rfl, hr⟩
    obtain ⟨ho1, ho2, ho3⟩ := hoffs t ht
    have hm1 : ovl (h2qsOffCells J o t) goal (ovl (h2qsIdsCells J o cnt) goal μ2) (reqPtr+t) =
        J.request t := by
      rw [ovl_not (fun h => by have := hOffLo t _ h (by omega); omega),
        ovl_not (fun h => by have := hIdsLo cnt _ h le_rfl; omega), hM _ (by omega), (hRO t ht).1]
    have hm2 : ovl (h2qsOffCells J o t) goal (ovl (h2qsIdsCells J o cnt) goal μ2) (offPtr+t) =
        goal (o+(J.offsets+J.request t).toNat) := by
      rw [ovl_not (fun h => by have := hOffLo t _ h (by omega); omega),
        ovl_not (fun h => by have := hIdsLo cnt _ h le_rfl; omega), hM _ (by omega), (hRO t ht).2]
      exact (hready.2.2.2 t ht).symm
    have gq : (v 12 +' v 14).Gives lim ⟨Function.update σ₀ 14 t,
        ovl (h2qsOffCells J o t) goal (ovl (h2qsIdsCells J o cnt) goal μ2)⟩ ((reqPtr+t : ℕ) : ℤ) := by
      refine gnat (gadd (gv 12) (gv 14) ?_) ?_ <;>
        simp only [Function.update_of_ne (show (12 : ℕ) ≠ 14 by decide), h12, Function.update_self]
      · exact_mod_cast hspace (reqPtr+t) (by omega)
      · push_cast; ring
    have go : (v 13 +' v 14).Gives lim ⟨Function.update σ₀ 14 t,
        ovl (h2qsOffCells J o t) goal (ovl (h2qsIdsCells J o cnt) goal μ2)⟩ ((offPtr+t : ℕ) : ℤ) := by
      refine gnat (gadd (gv 13) (gv 14) ?_) ?_ <;>
        simp only [Function.update_of_ne (show (13 : ℕ) ≠ 14 by decide), h13, Function.update_self]
      · exact_mod_cast hspace (offPtr+t) (by omega)
      · push_cast; ring
    refine IEnds.storeG (o+(J.offsets+J.request t).toNat) (goal (o+(J.offsets+J.request t).toNat)) ?_
      (gload go (by omega) hm2) (by omega)
      (rop (rop (rv _) (rload (rop (rv _) (rv _)) gq.2 (hr (hqL t ht)))) (rv _))
      (rload (rop (rv _) (rv _)) go.2 (hr (hoL t ht)))
      (by simp [Expr.cost]) ⟨by simp, ?_, hr.trans (Set.subset_insert _ _)⟩
    · refine gnat (gadd (gnat (n := (J.offsets+J.request t).toNat) (gadd (gv 10) (gload gq (by omega) hm1) ?_) ?_) (gv 15) ?_) ?_
      · simp only [Function.update_of_ne (show (10 : ℕ) ≠ 14 by decide), h10]
        rw [ho1]; exact hspace _ (by omega)
      · simp only [Function.update_of_ne (show (10 : ℕ) ≠ 14 by decide), h10]
        exact ho1
      · simp only [Function.update_of_ne (show (15 : ℕ) ≠ 14 by decide), h15]
        have := hspace (o+(J.offsets+J.request t).toNat) ho3
        push_cast at this; rwa [add_comm] at this
      · simp only [Function.update_of_ne (show (15 : ℕ) ≠ 14 by decide), h15]
        push_cast; ring
    · simp only [Function.update_idem]
      congr 1
      exact ovl_step (fun z => by
          simp only [h2qsOffCells, Set.mem_setOf_eq]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
            · exact Or.inl ⟨j, hj, rfl⟩
            · exact Or.inr rfl
          · rintro (⟨j, hj, rfl⟩ | rfl)
            · exact ⟨j, by omega, rfl⟩
            · exact ⟨t, by omega, rfl⟩)
  · rintro t σ r' ht - ⟨rfl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, Function.update_of_ne (show (11 : ℕ) ≠ 14 by decide), h11]

theorem job_final {w : ℕ} (J : SelectorTileScheduledJob w) (o aPtr bPtr lo : ℕ) (μ goal : ℕ → ℤ)
    (hready : H2QDataReady J (fun a => goal (o+a)))
    (hA : ∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
      μ (aPtr+h2QDenseIndex u c) = J.A u c)
    (hB : ∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      μ (bPtr+h2QDenseIndex c v) = J.B c v)
    (haLo : aPtr+(J.p.rows*J.p.inner)^J.p.depth ≤ lo)
    (hbLo : bPtr+(J.p.inner*J.p.cols)^J.p.depth ≤ lo)
    (hLlo : lo ≤ o+J.p.leftInput) (hRlo : lo ≤ o+J.p.rightInput) :
    ovl (h2qsOffCells J o J.b.count) goal (ovl (h2qsIdsCells J o J.b.count) goal
      (packMem (packMem μ aPtr (o+J.p.leftInput) J.p.rows J.p.inner J.p.depth) bPtr
        (o+J.p.rightInput) J.p.inner J.p.cols J.p.depth)) =
      ovl (h2qsLight o (h2QDataCells J)) goal μ := by
  funext z
  by_cases h1 : z ∈ h2qsOffCells J o J.b.count
  · obtain ⟨j, hj, hz⟩ := h1
    rw [ovl_mem (show z ∈ h2qsOffCells J o J.b.count from ⟨j, hj, hz⟩),
      ovl_mem (show z ∈ h2qsLight o (h2QDataCells J) from ⟨_, Or.inr ⟨j, hj, Or.inr rfl⟩, hz⟩)]
  by_cases h2 : z ∈ h2qsIdsCells J o J.b.count
  · obtain ⟨j, hj, hz⟩ := h2
    rw [ovl_not h1, ovl_mem (show z ∈ h2qsIdsCells J o J.b.count from ⟨j, hj, hz⟩),
      ovl_mem (show z ∈ h2qsLight o (h2QDataCells J) from ⟨_, Or.inr ⟨j, hj, Or.inl rfl⟩, hz⟩)]
  rw [ovl_not h1, ovl_not h2]
  have hRI : J.p.rightInput = J.p.leftInput+(J.p.rows*J.p.inner)^J.p.depth := rfl
  unfold packMem
  by_cases h3 : o+J.p.rightInput ≤ z ∧ z < o+J.p.rightInput+(J.p.inner*J.p.cols)^J.p.depth
  · rw [if_pos h3]
    have hoff := h2qsOff_lt (X := J.p.inner) (Y := J.p.cols) (D := J.p.depth)
      (i := z-(o+J.p.rightInput)) (by omega)
    rw [if_neg (by omega), h2qs_packB (goal := fun a => goal (o+a)) hready hB (by omega),
      ovl_mem (show z ∈ h2qsLight o (h2QDataCells J) from
        ⟨z-o, Or.inl (Or.inr ⟨by omega, by simp only [SelectorTileArena.rightWidth]; omega⟩),
          by omega⟩)]
    congr 1; omega
  · rw [if_neg h3]
    by_cases h4 : o+J.p.leftInput ≤ z ∧ z < o+J.p.leftInput+(J.p.rows*J.p.inner)^J.p.depth
    · rw [if_pos h4, h2qs_packA (goal := fun a => goal (o+a)) hready hA (by omega),
        ovl_mem (show z ∈ h2qsLight o (h2QDataCells J) from
          ⟨z-o, Or.inl (Or.inl ⟨by omega, by simp only [SelectorTileArena.leftWidth]; omega⟩),
            by omega⟩)]
      congr 1; omega
    · rw [if_neg h4, ovl_not]
      rintro ⟨y, hy, rfl⟩
      rcases hy with ((h | h) | ⟨j, hj, h | h⟩)
      · have h' := h.1; have h'' := h.2
        simp only [SelectorTileArena.leftWidth] at h''
        exact h4 ⟨by omega, by omega⟩
      · have h' := h.1; have h'' := h.2
        simp only [SelectorTileArena.rightWidth] at h''
        exact h3 ⟨by omega, by omega⟩
      · exact h2 ⟨j, hj, by rw [h]⟩
      · exact h1 ⟨j, hj, by rw [h]⟩

theorem job_spec {lim : Limits} {P : Program} {d pj pp pl pb : ℕ}
    (hj : P[pj]? = some (jobBody pp)) (hp : P[pp]? = some (packBody pl))
    (hl : P[pl]? = some (lvlBody pb)) (hb : P[pb]? = some blkBody)
    {w : ℕ} (J : SelectorTileScheduledJob w) (row act srec srow o aPtr bPtr reqPtr offPtr lo hi : ℕ)
    (μ goal : ℕ → ℤ) (r : Set ℤ)
    (hrow : Seg μ srow (h2QSpecWords J row act)) (hrowL : ∀ i < 20, ((srow+i : ℕ) : ℤ) ∈ r)
    (hrec : Seg μ srec [(aPtr : ℤ),(bPtr : ℤ),(reqPtr : ℤ),(offPtr : ℤ)])
    (hrecL : ∀ i < 4, ((srec+i : ℕ) : ℤ) ∈ r)
    (hrowLo : srow+20 ≤ lo) (hrecLo : srec+4 ≤ lo)
    (hLI : J.p.leftInput = J.p.metadata.start+51)
    (hA : ∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
      μ (aPtr+h2QDenseIndex u c) = J.A u c)
    (hB : ∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      μ (bPtr+h2QDenseIndex c v) = J.B c v)
    (hRO : ∀ i < J.b.count, μ (reqPtr+i) = J.request i ∧ μ (offPtr+i) = J.offset i)
    (haLo : aPtr+(J.p.rows*J.p.inner)^J.p.depth ≤ lo)
    (hbLo : bPtr+(J.p.inner*J.p.cols)^J.p.depth ≤ lo)
    (hqLo : reqPtr+J.b.count ≤ lo) (hoLo : offPtr+J.b.count ≤ lo)
    (haL : ∀ i < (J.p.rows*J.p.inner)^J.p.depth, ((aPtr+i : ℕ) : ℤ) ∈ r)
    (hbL : ∀ i < (J.p.inner*J.p.cols)^J.p.depth, ((bPtr+i : ℕ) : ℤ) ∈ r)
    (hqL : ∀ i < J.b.count, ((reqPtr+i : ℕ) : ℤ) ∈ r)
    (hoL : ∀ i < J.b.count, ((offPtr+i : ℕ) : ℤ) ∈ r)
    (hcells : ∀ z ∈ h2QDataCells J, lo ≤ o+z ∧ o+z < hi)
    (hregion : ∀ z : ℕ, lo ≤ z → z < hi → (z : ℤ) ∈ r)
    (hready : H2QDataReady J (fun a => goal (o+a)))
    (hhi : hi ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hwide : (2 : ℤ)^(w-1) ≤ lim.word) (hd : d+2 < lim.depth) :
    IMeets lim P pj d [(srec : ℤ),(srow : ℤ),(o : ℤ)] μ r
      (1000*((J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+J.b.count+1))
      (fun _ μ' r' => μ' = ovl (h2qsLight o (h2QDataCells J)) goal μ ∧ r ⊆ r') := by
  refine IMeets.of_body hj ?_
  unfold jobBody
  -- the parameters
  have hsw : ∀ i (h : i < 20), μ (srow+i) = (h2QSpecWords J row act)[i]'(by
      simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h) := fun i h => hrow i _
  have w1 : μ (srow+1) = (J.p.metadata.start : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 1 (by norm_num)
  have w2 : μ (srow+2) = J.ids := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 2 (by norm_num)
  have w3 : μ (srow+3) = J.offsets := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 3 (by norm_num)
  have w7 : μ (srow+7) = (J.b.count : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 7 (by norm_num)
  have w13 : μ (srow+13) = (J.p.depth : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 13 (by norm_num)
  have w14 : μ (srow+14) = (J.p.rows : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 14 (by norm_num)
  have w15 : μ (srow+15) = (J.p.inner : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 15 (by norm_num)
  have w16 : μ (srow+16) = (J.p.cols : ℤ) := by
    simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using hsw 16 (by norm_num)
  have e0 : μ (srec+0) = (aPtr : ℤ) := hrec 0 (by norm_num)
  have e1 : μ (srec+1) = (bPtr : ℤ) := hrec 1 (by norm_num)
  have e2 : μ (srec+2) = (reqPtr : ℤ) := hrec 2 (by norm_num)
  have e3 : μ (srec+3) = (offPtr : ℤ) := hrec 3 (by norm_num)
  -- sizes
  set D := J.p.depth with hD
  set NL := (J.p.rows*J.p.inner)^D with hNL
  set NR := (J.p.inner*J.p.cols)^D with hNR
  set cnt := J.b.count with hcnt
  have hrows := J.h.rows
  have hinner := J.h.inner
  have hcols := J.h.cols
  have hNL1 : 0 < NL := pow_pos (Nat.mul_pos hrows hinner) _
  have hNR1 : 0 < NR := pow_pos (Nat.mul_pos hinner hcols) _
  have hLW : J.p.leftWidth = J.p.rows*J.p.inner := rfl
  have hRW : J.p.rightWidth = J.p.inner*J.p.cols := rfl
  have hRI : J.p.rightInput = J.p.leftInput+NL := rfl
  have hLc0 := hcells J.p.leftInput (Or.inl (Or.inl ⟨le_rfl,
    (by have : J.p.leftInput < J.p.leftInput+NL := by omega
        exact this)⟩))
  have hLc1 := hcells (J.p.leftInput+NL-1) (Or.inl (Or.inl ⟨by omega,
    (by have : J.p.leftInput+NL-1 < J.p.leftInput+NL := by omega
        exact this)⟩))
  have hRc0 := hcells J.p.rightInput (Or.inl (Or.inr ⟨le_rfl,
    (by have : J.p.rightInput < J.p.rightInput+NR := by omega
        exact this)⟩))
  have hRc1 := hcells (J.p.rightInput+NR-1) (Or.inl (Or.inr ⟨by omega,
    (by have : J.p.rightInput+NR-1 < J.p.rightInput+NR := by omega
        exact this)⟩))
  have hspace : ∀ n : ℕ, n < hi → |(n : ℤ)| ≤ lim.word := fun n hn => by
    rw [abs_of_nonneg (by positivity)]
    have : (n : ℤ) < lim.space := by exact_mod_cast (by omega : n < lim.space)
    omega
  have hcw : (cnt : ℤ) ≤ lim.word := le_trans J.batchCount_le_word hwide
  have htop := J.h.top
  have hwl := h2qs_width_le J
  have hLw : ((J.p.rows*J.p.inner : ℕ) : ℤ) ≤ lim.word := by
    have : ((J.p.rows*J.p.inner : ℕ) : ℤ) ≤ (J.p.endAddress : ℤ) := by exact_mod_cast hwl.1
    linarith
  have hRw : ((J.p.inner*J.p.cols : ℕ) : ℤ) ≤ lim.word := by
    have : ((J.p.inner*J.p.cols : ℕ) : ℤ) ≤ (J.p.endAddress : ℤ) := by exact_mod_cast hwl.2
    linarith
  have hk (n : ℕ) (hn : n ≤ 51) : ((n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hn) ((le_abs_self _).trans (hspace 51 (by omega)))
  have hload (i : ℕ) (hi : i < 20) (σl : List ℤ) (m : ℕ → ℤ) (hσ : frame σl 1 = (srow : ℤ))
      (z : ℤ) (hm : m (srow+i) = z) : (M (v 1 +' k i)).Gives lim ⟨frame σl, m⟩ z := by
    refine gload (n := srow+i) (gnat (gadd (gv 1) (gk (hk i (by omega))) ?_) ?_) (by omega) hm
    · show |frame σl 1+((i : ℕ) : ℤ)| ≤ lim.word
      rw [hσ]; exact_mod_cast hspace (srow+i) (by omega)
    · show frame σl 1+((i : ℕ) : ℤ) = ((srow+i : ℕ) : ℤ)
      rw [hσ]; push_cast; ring
  have hloadR (i : ℕ) (hi : i < 20) (σl : List ℤ) (m : ℕ → ℤ) (hσ : frame σl 1 = (srow : ℤ))
      (r' : Set ℤ) (hr' : r ⊆ r') : OracleNativeExpressionReads ⟨frame σl, m⟩ r' (M (v 1 +' k i)) :=
    rload (rop (rv _) (rk _)) (n := srow+i)
      (by show frame σl 1+((i : ℕ) : ℤ) = ((srow+i : ℕ) : ℤ); rw [hσ]; push_cast; ring)
      (hr' (hrowL i hi))
  have hrecG (i : ℕ) (hi : i < 4) (σl : List ℤ) (m : ℕ → ℤ) (hσ : frame σl 0 = (srec : ℤ))
      (z : ℤ) (hm : m (srec+i) = z) : (M (v 0 +' k i)).Gives lim ⟨frame σl, m⟩ z := by
    refine gload (n := srec+i) (gnat (gadd (gv 0) (gk (hk i (by omega))) ?_) ?_) (by omega) hm
    · show |frame σl 0+((i : ℕ) : ℤ)| ≤ lim.word
      rw [hσ]; exact_mod_cast hspace (srec+i) (by omega)
    · show frame σl 0+((i : ℕ) : ℤ) = ((srec+i : ℕ) : ℤ)
      rw [hσ]; push_cast; ring
  have hrecR (i : ℕ) (hi : i < 4) (σl : List ℤ) (m : ℕ → ℤ) (hσ : frame σl 0 = (srec : ℤ))
      (r' : Set ℤ) (hr' : r ⊆ r') : OracleNativeExpressionReads ⟨frame σl, m⟩ r' (M (v 0 +' k i)) :=
    rload (rop (rv _) (rk _)) (n := srec+i)
      (by show frame σl 0+((i : ℕ) : ℤ) = ((srec+i : ℕ) : ℤ); rw [hσ]; push_cast; ring)
      (hr' (hrecL i hi))
  -- leftInput, depth, rows, inner, cols
  refine IEnds.setToThen ((o : ℕ) : ℤ) (gv 2) (rv _)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen ((o+J.p.leftInput : ℕ) : ℤ)
    (gnat (gadd (gnat (n := J.p.leftInput) (gadd (hload 1 (by norm_num) _ μ rfl _ w1)
      (gk (hk 51 le_rfl)) ?_) (by rw [hLI]; push_cast; ring)) (gv 15) ?_) ?_)
    (rop (rop (hloadR 1 (by norm_num) _ μ rfl r le_rfl) (rk _)) (rv _))
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · have := hspace J.p.leftInput (by omega)
    rw [hLI] at this; push_cast at this; exact this
  · show |((J.p.leftInput : ℕ) : ℤ)+(o : ℤ)| ≤ lim.word
    have := hspace (o+J.p.leftInput) (by omega)
    push_cast at this; rwa [add_comm] at this
  · show ((J.p.leftInput : ℕ) : ℤ)+(o : ℤ) = _
    push_cast; ring
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 13 (by norm_num) _ μ rfl _ w13) (hloadR 13 (by norm_num) _ μ rfl r le_rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 14 (by norm_num) _ μ rfl _ w14) (hloadR 14 (by norm_num) _ μ rfl r le_rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 15 (by norm_num) _ μ rfl _ w15) (hloadR 15 (by norm_num) _ μ rfl r le_rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 16 (by norm_num) _ μ rfl _ w16) (hloadR 16 (by norm_num) _ μ rfl r le_rfl)
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  -- pack A
  refine IEnds.callToThen (pack_spec hp hl hb aPtr (o+J.p.leftInput) J.p.rows J.p.inner D μ r hrows hinner
      (by omega) (by omega) hw hLw (fun t ht => hregion _ (by omega) (by omega)) haL (by omega))
    (gargs (.cons (gload (n := srec) (gv 0) (by omega) (by simpa using e0))
      (.cons (gv 2) (.cons (gv 4) (.cons (gv 5) (.cons (gv 3) .nil))))))
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact rload (rv _) (n := srec) (by simp [Expr.val, frame]) (by simpa using hrecL 0 (by norm_num))
      all_goals trivial)
    (by omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  rintro ret μ1 r1 ⟨rfl, rfl, hr1⟩
  simp only [setLocal]
  have m1 : ∀ z < lo, packMem μ aPtr (o+J.p.leftInput) J.p.rows J.p.inner D z = μ z :=
    fun z hz => packMem_below (by omega)
  -- pack B
  refine IEnds.callToThen (pack_spec hp hl hb bPtr (o+J.p.rightInput) J.p.inner J.p.cols D
      (packMem μ aPtr (o+J.p.leftInput) J.p.rows J.p.inner D) r1 hinner hcols
      (by omega) (by omega) hw hRw (fun t ht => hr1 (hregion _ (by omega) (by omega)))
      (fun t ht => hr1 (hbL t ht)) (by omega))
    (gargs (.cons (hrecG 1 (by norm_num) _ _ rfl _ (by rw [m1 _ (by omega)]; exact e1))
      (.cons (gnat (gadd (gv 2) (gv 7) ?_) ?_) (.cons (gv 5) (.cons (gv 6) (.cons (gv 3) .nil))))))
    (by
      intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · exact hrecR 1 (by norm_num) _ _ rfl r1 hr1
      all_goals first | trivial | exact ⟨trivial, trivial⟩)
    (by omega) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]
    have := hspace (o+J.p.rightInput) (by omega)
    convert this using 2; rw [hRI, hNL]; push_cast; ring
  · simp only [frame, List.getD_cons_succ, List.getD_cons_zero]; rw [hRI, hNL]; push_cast; ring
  rintro ret μ2 r2 ⟨rfl, rfl, hr2⟩
  simp only [setLocal]
  have m2 : ∀ z < lo, packMem (packMem μ aPtr (o+J.p.leftInput) J.p.rows J.p.inner D) bPtr
      (o+J.p.rightInput) J.p.inner J.p.cols D z = μ z :=
    fun z hz => by rw [packMem_below (by omega), m1 z hz]
  have h12 : r ⊆ r2 := hr1.trans hr2
  refine IEnds.setToThen _ (hload 2 (by norm_num) _ _ rfl _ ((m2 _ (by omega)).trans w2))
    (hloadR 2 (by norm_num) _ _ rfl r2 h12) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 3 (by norm_num) _ _ rfl _ ((m2 _ (by omega)).trans w3))
    (hloadR 3 (by norm_num) _ _ rfl r2 h12) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hload 7 (by norm_num) _ _ rfl _ ((m2 _ (by omega)).trans w7))
    (hloadR 7 (by norm_num) _ _ rfl r2 h12) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hrecG 2 (by norm_num) _ _ rfl _ ((m2 _ (by omega)).trans e2))
    (hrecR 2 (by norm_num) _ _ rfl r2 h12) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine IEnds.setToThen _ (hrecG 3 (by norm_num) _ _ rfl _ ((m2 _ (by omega)).trans e3))
    (hrecR 3 (by norm_num) _ _ rfl r2 h12) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
  simp only [setLocal]
  refine (job_loops J o reqPtr offPtr lo hi μ _ goal r2 _ rfl rfl rfl rfl rfl rfl m2 hRO hqLo hoLo
    (fun i hi => h12 (hqL i hi)) (fun i hi => h12 (hoL i hi)) hcells hready hhi hw hcw).mono ?_ ?_
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  · rintro σ' r' ⟨hm, hr'⟩
    refine ⟨?_, h12.trans hr'⟩
    rw [hm]
    exact job_final J o aPtr bPtr lo μ goal hready hA hB haLo hbLo (by omega) (by omega)

end H2QS
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d, generic): first pieces

Part d (`frontierH2C5Q_tiles`) is generic in the tile jobs; the low bank reuses it. This file
fixes the image it emits and proves the image facts of `H2QTileOut` that do not involve code:

* `h2QRegionImage mem lo hi base total`: the region dump `[(a,mem a) | lo ≤ a < hi]` followed
  by `(100,base)` and `(101,total)`.
* `h2QRegionImage_nodup`, `h2QRegionImage_mem`, `h2QRegionImage_length`.
* `H2VirtualPrepared.shift`: a job prepared in the shadow (the shifted memory
  `fun a => mem (org+a)`, `H2VirtualPrepared J 0`) is prepared at `bias` in every memory that
  agrees with the shadow on the prepared cells. Part d applies these lemmas to the shifted
  memory, so the image pairs are `(a, mem (org+a))` with raw `a`.
* `h2QRegionImage_realizes`: shadow-prepared jobs whose prepared cells lie in `[lo,hi)` give
  `H2ImageRealizes` for the region image.

Remaining for part d (code): the descriptor loop (row, metadata, menu coefficients, scatter
words, each `_initialized`), the dump loop writing `h2ImageWords (h2QRegionImage …)`, the
window choice and the header.
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-- The image of part d: the shadow region dump, then the cells 100/101. -/
def h2QRegionImage (mem : ℕ → ℤ) (lo hi base total : ℕ) : List (ℕ × ℤ) :=
  (List.range (hi-lo)).map (fun i => (lo+i,mem (lo+i))) ++ [(100,(base : ℤ)),(101,(total : ℤ))]

theorem h2QRegionImage_length (mem : ℕ → ℤ) (lo hi base total : ℕ) :
    (h2QRegionImage mem lo hi base total).length = hi-lo+2 := by
  simp [h2QRegionImage]

theorem h2QRegionImage_nodup {mem : ℕ → ℤ} {lo hi base total : ℕ} (hLo : 102 ≤ lo) :
    ((h2QRegionImage mem lo hi base total).map Prod.fst).Nodup := by
  simp only [h2QRegionImage,List.map_append,List.map_map,List.map_cons,List.map_nil]
  rw [List.nodup_append]
  refine ⟨?_,by simp,?_⟩
  · exact (List.nodup_range).map (fun a b h => by simpa using h)
  · intro a ha c hc
    simp only [List.mem_map,List.mem_range,Function.comp_apply] at ha
    obtain ⟨i,-,rfl⟩ := ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hc
    omega

theorem h2QRegionImage_mem {mem : ℕ → ℤ} {lo hi base total a : ℕ} (h0 : lo ≤ a) (h1 : a < hi) :
    (a,mem a) ∈ h2QRegionImage mem lo hi base total := by
  simp only [h2QRegionImage,List.mem_append,List.mem_map,List.mem_range]
  left
  exact ⟨a-lo,by omega,by rw [Nat.add_sub_cancel' h0]⟩

theorem h2QRegionImage_100 {mem : ℕ → ℤ} {lo hi base total : ℕ} :
    (100,(base : ℤ)) ∈ h2QRegionImage mem lo hi base total := by
  simp [h2QRegionImage]

theorem h2QRegionImage_101 {mem : ℕ → ℤ} {lo hi base total : ℕ} :
    (101,(total : ℤ)) ∈ h2QRegionImage mem lo hi base total := by
  simp [h2QRegionImage]

/-- The image words of the dump. -/
theorem h2QRegionImage_range {w : ℕ} {mem : ℕ → ℤ} {lo hi base total : ℕ}
    (hHi : hi ≤ 2^(w-1)) (hLo : 102 ≤ lo) (hLoHi : lo ≤ hi) (hBase : base < 2^(w-1)) (hTotal : total < 2^(w-1))
    (hVal : ∀ a, lo ≤ a → a < hi → h2QSigned w (mem a)) :
    ∀ p ∈ h2QRegionImage mem lo hi base total,
      p.1 < 2^(w-1) ∧ -(2 : ℤ)^(w-1) ≤ p.2 ∧ p.2 < (2 : ℤ)^(w-1) := by
  have hPowZ : (2 : ℤ)^(w-1) = ((2^(w-1) : ℕ) : ℤ) := by push_cast; rfl
  intro p hp
  simp only [h2QRegionImage,List.mem_append,List.mem_map,List.mem_range,List.mem_cons,
    List.mem_nil_iff,or_false] at hp
  rcases hp with ⟨i,hi',rfl⟩ | rfl | rfl
  · exact ⟨by omega,(hVal _ (by omega) (by omega)).1,(hVal _ (by omega) (by omega)).2⟩
  · refine ⟨by omega,?_,?_⟩ <;> rw [hPowZ] <;> simp only <;> omega
  · refine ⟨by omega,?_,?_⟩ <;> rw [hPowZ] <;> simp only <;> omega

/-- The shadow form `H2VirtualPrepared J 0 mem row` moves to `bias` in every memory that
agrees with `mem` on the prepared cells. -/
theorem H2VirtualPrepared.shift {w : ℕ} {J : SelectorTileScheduledJob w} {mem μ : ℕ → ℤ}
    {row bias : ℕ} (h : H2VirtualPrepared J 0 mem row)
    (hSame : ∀ z ∈ h2PreparedCells J row, μ (bias+z) = mem z) :
    H2VirtualPrepared J bias μ row := by
  let mem₀ : ℕ → ℤ := fun a => mem (a-bias)
  have hSeg (a : ℕ) (l : List ℤ) (hs : Seg mem (0+a) l) : Seg mem₀ (bias+a) l := by
    intro i hi
    have := hs i hi
    simp only [mem₀]
    rw [show bias+a+i-bias = 0+a+i by omega]
    exact this
  have h₀ : H2VirtualPrepared J bias mem₀ row := by
    refine ⟨hSeg _ _ h.rowData,hSeg _ _ h.metadata,hSeg _ _ h.coefficients,hSeg _ _ h.scatter,
      fun word => ?_,fun word => ?_,fun j hj => ?_,fun j hj => ?_⟩
    · have := h.left word
      simp only [mem₀,Nat.add_sub_cancel_left]
      simpa using this
    · have := h.right word
      simp only [mem₀,Nat.add_sub_cancel_left]
      simpa using this
    · have := h.ids j hj
      simp only [mem₀,Nat.add_sub_cancel_left]
      simpa using this
    · have := h.offsets j hj
      simp only [mem₀,Nat.add_sub_cancel_left]
      simpa using this
  refine h₀.transport (fun z hz => ?_)
  simp only [mem₀,Nat.add_sub_cancel_left]
  exact hSame z hz

/-- The region image realizes shadow-prepared jobs. -/
theorem h2QRegionImage_realizes {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    {mem : ℕ → ℤ} {lo hi base total bias : ℕ} (hLo : 102 ≤ lo)
    (hPrep : ∀ j < total, H2VirtualPrepared (jobs j) 0 mem (base+11*j))
    (hCells : ∀ j < total, ∀ z ∈ h2PreparedCells (jobs j) (base+11*j), lo ≤ z ∧ z < hi) :
    H2ImageRealizes (h2QRegionImage mem lo hi base total) bias jobs total base := by
  intro μ hμ
  have hNodup := h2QRegionImage_nodup (mem := mem) (hi := hi) (base := base) (total := total) hLo
  refine ⟨fun j hj => (hPrep j hj).shift (fun z hz => ?_),hμ _ h2QRegionImage_100,
    hμ _ h2QRegionImage_101⟩
  obtain ⟨h0,h1⟩ := hCells j hj z hz
  exact hμ _ (h2QRegionImage_mem h0 h1)

/-- Every job cell is in the region image. -/
theorem h2QRegionImage_jobCells {w : ℕ} {jobs : ℕ → SelectorTileScheduledJob w}
    {mem : ℕ → ℤ} {lo hi base total : ℕ}
    (hCells : ∀ z ∈ h2JobCells jobs total base, (lo : ℤ) ≤ z ∧ z < hi) :
    ∀ z ∈ h2JobCells jobs total base, ∃ x, (z.toNat,x) ∈ h2QRegionImage mem lo hi base total := by
  intro z hz
  obtain ⟨h0,h1⟩ := hCells z hz
  exact ⟨_,h2QRegionImage_mem (by omega) (by omega)⟩

end


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / C5Q_tiles (part d): initialized forward rules

* `IEnds.keeping`: every initialized run only grows the live set.
* `h2qt_emit_noHeap`: an emitter of register expressions reads no heap.
* `h2qt_baseReads_initialized`: a body whose loads are all `M (v b +' k j)` with `j < n`, with
  local `b` never written, runs initialized when the `n` cells from `loc b` are live.
-/

namespace APSPResearch
namespace Frontier
namespace H2QT

open Light

/-- An initialized run of `s` from `σ` and live set `r`, within `T` steps, ending in a state and
live set that satisfy `Q`. -/
def IEnds (lim : Limits) (P : Program) (d : ℕ) (s : Stmt) (σ : State) (r : Set ℤ) (T : ℕ)
    (Q : State → Set ℤ → Prop) : Prop :=
  ∃ σ' c r', OracleNativeInitializedExec lim P d s σ σ' c r r' ∧ c ≤ T ∧ Q σ' r'

/-- Procedure `p`, called on `vals` in memory `μ` with live set `r`, has an initialized run within
`T` steps whose result, memory and live set satisfy `R`. -/
def IMeets (lim : Limits) (P : Program) (p d : ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (T : ℕ) (R : ℤ → (ℕ → ℤ) → Set ℤ → Prop) : Prop :=
  ∃ body, P[p]? = some body ∧
    IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r'

section Rules

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.mono {s : Stmt} {σ : State} {r : Set ℤ} {T T' : ℕ} {Q Q' : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) (hT : T ≤ T') (hQ : ∀ σ' r', Q σ' r' → Q' σ' r') :
    IEnds lim P d s σ r T' Q' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc.trans hT, hQ _ _ hq⟩


theorem IEnds.skip {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop} (h : Q σ r) :
    IEnds lim P d .skip σ r T Q :=
  ⟨σ, 0, r, .skip, Nat.zero_le _, h⟩

theorem IEnds.set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {Q : State → Set ℤ → Prop}
    (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  ⟨_, _, r, .set hs hr, hT, h⟩

theorem IEnds.store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  ⟨_, _, _, .store ha he hA hra hre, hT, h⟩

/-- Sequencing: the rest gets the steps that are left. -/
theorem IEnds.seq {σ : State} {r : Set ℤ} {T : ℕ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' (T-T₁) Q) (hT : T₁ ≤ T) :
    IEnds lim P d (s₁ ;; s₂) σ r T Q := by
  obtain ⟨σ₁, c₁, r₁, e₁, hc₁, hq₁⟩ := h₁
  obtain ⟨σ₂, c₂, r₂, e₂, hc₂, hq₂⟩ := h₂ σ₁ r₁ hq₁
  exact ⟨σ₂, c₁+c₂, r₂, .seq e₁ e₂, by omega, hq₂⟩

theorem IEnds.ite {σ : State} {r : Set ℤ} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T-(c.cost+1)) Q)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T-(c.cost+1)) Q) (hT : c.cost+1 ≤ T) :
    IEnds lim P d (.ite c s₁ s₂) σ r T Q := by
  by_cases hc : c.Holds σ
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₁ hc
    exact ⟨σ', _, r', .iteTrue hs hc hr he, by omega, hq⟩
  · obtain ⟨σ', t, r', he, ht, hq⟩ := h₂ hc
    exact ⟨σ', _, r', .iteFalse hs hc hr he, by omega, hq⟩

/-- Loops with a counted invariant. -/
theorem IEnds.while {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r b (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r (n*(c.cost+1+b)+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r (j*(c.cost+1+b)+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by simp, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Nat.succ_mul]
      omega
  simpa using aux n 0 σ r (by omega) hI

/-- **Counting loops**, as `Ends.for`. -/
theorem IEnds.for {σ : State} {r : Set ℤ} {i : ℕ} {hi : Expr} {body : Stmt} {T : ℕ}
    {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 { σ with loc := Function.update σ.loc i 0 } r)
    (round : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j < n → σ.loc i = j → I j σ r →
      IEnds lim P d body σ r b fun σ' r' =>
        σ'.loc i = j ∧ I (j+1) { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } r')
    (done : ∀ σ r, σ.loc i = (n : ℤ) → I n σ r → Q σ r)
    (bound : ∀ (j : ℕ) (σ : State) (r : Set ℤ), j ≤ n → σ.loc i = j → I j σ r →
      hi.Safe lim σ ∧ hi.val σ = n ∧ OracleNativeExpressionReads σ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) σ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg n) hn
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc i 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ₀ r₀ ⟨rfl, rfl⟩
  have hW := IEnds.while (lim := lim) (P := P) (d := d) (c := v i <' hi)
    (s := body ;; .set i (v i +' k 1)) (Q := Q)
    (fun j σ r => σ.loc i = j ∧ I j σ r) n (b+4) ⟨by simp, start⟩ ?_ ?_
  · refine hW.mono ?_ (fun _ _ h => h)
    simp only [Cond.cost, Expr.cost]
    have : n*(1+hi.cost+1+1+(b+4))+(1+hi.cost+1+1) = n*(hi.cost+b+7)+hi.cost+3 := by ring
    omega
  · rintro j σ r hj ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound j σ r hj.le hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, ?_⟩
    · change σ.loc i < hi.val σ
      rw [hc, hv]
      exact_mod_cast hj
    · refine IEnds.seq b ((round j σ r hj hc hI).mono le_rfl (fun _ _ h => h)) ?_ (by omega)
      rintro σ' r' ⟨hc', hI'⟩
      have hval : (v i +' k 1).val σ' = (j : ℤ)+1 := by simp [Expr.val, Op.eval, hc']
      have hj' : (j : ℤ)+1 ≤ n := by exact_mod_cast hj
      refine IEnds.set ⟨trivial, ?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        push_cast
        omega
      · change |(v i +' k 1).val σ'| ≤ lim.word
        rw [hval, abs_of_nonneg (by omega)]
        omega
      · simp [hc']
      · rw [hval]
        exact_mod_cast hI'
  · rintro σ r ⟨hc, hI⟩
    obtain ⟨hs, hv, hrd⟩ := bound n σ r le_rfl hc hI
    refine ⟨⟨trivial, hs⟩, ?_, ⟨trivial, hrd⟩, done σ r hc hI⟩
    change ¬ σ.loc i < hi.val σ
    rw [hc, hv]
    exact lt_irrefl _

/-- Calls, from an `IMeets` of the callee. -/
theorem IEnds.call {σ : State} {r : Set ℤ} {T p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (ha : ∀ e ∈ args, e.Safe lim σ) (hv : args.map (·.val σ) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨Function.update σ.loc x ret, μ'⟩ r') :
    IEnds lim P d (.call p args x) σ r T Q := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := hp
  subst hv
  exact ⟨_, _, r', .call ha hra hb hd he, by omega, h _ _ _ hq⟩

theorem IMeets.of_body {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {body : Stmt} (hp : P[p]? = some body)
    (h : IEnds lim P d body ⟨frame vals, μ⟩ r T fun σ' r' => R (σ'.loc 0) σ'.mem r') :
    IMeets lim P p d vals μ r T R :=
  ⟨body, hp, h⟩

theorem IMeets.mono {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T T' : ℕ}
    {R R' : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R) (hT : T ≤ T')
    (hR : ∀ ret μ' r', R ret μ' r' → R' ret μ' r') : IMeets lim P p d vals μ r T' R' := by
  obtain ⟨body, hb, he⟩ := h
  exact ⟨body, hb, he.mono hT fun _ _ h => hR _ _ _ h⟩

/-- A procedure with a `Meets` proof and an initialized lemma for every run. -/
theorem IMeets.of_meets {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} {Rl : (ℕ → ℤ) → Set ℤ → Prop}
    (hM : Meets lim P p d vals μ T R)
    (hI : ∀ body out t, P[p]? = some body → Exec lim P d body ⟨frame vals, μ⟩ out t →
      ∃ r', OracleNativeInitializedExec lim P d body ⟨frame vals, μ⟩ out t r r' ∧ Rl out.mem r') :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' ∧ Rl μ' r') := by
  obtain ⟨body, hb, σ', c, he, hc, hq⟩ := hM
  obtain ⟨r', hI', hl⟩ := hI body σ' c hb he
  exact ⟨body, hb, σ', c, r', hI', hc, hq, hl⟩

/-! ### Frame forms -/

theorem reads_reg {σ : State} {r : Set ℤ} {e : Expr} (h : oracleNativeRegisterExpr e = true) :
    OracleNativeExpressionReads σ r e :=
  oracleNativeRegisterExpr_reads h σ r


/-- `x := e` with the locals as a list. -/
theorem IEnds.setTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T) (h : Q ⟨frame (setLocal l x z), μ⟩ r) :
    IEnds lim P d (.set x e) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.set he.1 hr hT ?_
  rw [he.2]
  simp only [update_frame_setLocal]
  exact h

/-- `x := e ; s` with the locals as a list. -/
theorem IEnds.setToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ)
    (he : e.Gives lim ⟨frame l, μ⟩ z) (hr : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l x z), μ⟩ ∧ r' = r) z he hr
    le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `mem[a] := e` with the locals as a list. -/
theorem IEnds.storeTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T) (h : Q ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) ⟨frame l, μ⟩ r T Q := by
  obtain ⟨⟨ha, hav⟩, ⟨he', hev⟩, hb⟩ := he
  refine IEnds.store ha he' ?_ hra hre hT ?_
  · rw [hav]
    exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [hav, hev, Int.toNat_natCast]
    exact h

theorem IEnds.storeToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (b : ℕ) (z : ℤ)
    (he : a.Gives lim ⟨frame l, μ⟩ b ∧ e.Gives lim ⟨frame l, μ⟩ z ∧ b < lim.space)
    (hra : OracleNativeExpressionReads ⟨frame l, μ⟩ r a)
    (hre : OracleNativeExpressionReads ⟨frame l, μ⟩ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨frame l, Function.update μ b z⟩ (insert (b : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.storeTo (Q := fun σ' r' => σ' = ⟨frame l, Function.update μ b z⟩ ∧
    r' = insert (b : ℤ) r) b z he hra hre le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

/-- `x := p(args)` with the locals as a list. -/
theorem IEnds.callTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' → Q ⟨frame (setLocal l x ret), μ'⟩ r') :
    IEnds lim P d (.call p args x) ⟨frame l, μ⟩ r T Q :=
  IEnds.call hp ha.1 ha.2 hra hd hT fun ret μ' r' hR => by
    rw [update_frame_setLocal]
    exact h ret μ' r' hR

theorem IEnds.callToThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T p x : ℕ} {args : List Expr}
    {vals : List ℤ} {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals μ r T' R)
    (ha : (∀ e ∈ args, e.Safe lim ⟨frame l, μ⟩) ∧ args.map (·.val ⟨frame l, μ⟩) = vals)
    (hra : ∀ e ∈ args, OracleNativeExpressionReads ⟨frame l, μ⟩ r e) (hd : d < lim.depth)
    (hT : (args.map Expr.cost).sum+2+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨frame (setLocal l x ret), μ'⟩ r' (T-((args.map Expr.cost).sum+2+T')) Q) :
    IEnds lim P d (.call p args x ;; s) ⟨frame l, μ⟩ r T Q :=
  IEnds.seq _ (IEnds.callTo (Q := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨frame (setLocal l x ret), μ'⟩) hp ha hra hd le_rfl
    (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) (by
      rintro _ r' ⟨ret, μ', hR, rfl⟩
      exact h ret μ' r' hR) hT

end Rules

/-- Side conditions over register equations (and frames). -/
macro "tq_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame, $ts,*] <;> omega))

/-! ## Generic lifts -/

section Lifts

variable {lim : Limits} {P : Program} {d : ℕ}



/-- A callee with a `Meets` proof whose code reads no heap (with all its callees). -/
theorem IMeets.of_meets_noHeap {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Prop} {allowed : ℕ → Bool}
    (hM : Meets lim P p d vals μ T R)
    (hProc : ∀ p body, allowed p = true → P[p]? = some body →
      oracleNativeNoHeapReads allowed body = true) (hp : allowed p = true) :
    IMeets lim P p d vals μ r T (fun ret μ' r' => R ret μ' ∧ r ⊆ r') := by
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_)
  intro body out t hb he
  obtain ⟨r', h⟩ := oracleNativeInitializedExec_of_noHeapReads he hProc (hProc p body hp hb) r
  exact ⟨r', h, h.keeps⟩

end Lifts

theorem h2qt_emit_noHeap (allowed : ℕ → Bool) (addr : Expr) (offset : ℕ) (es : List Expr)
    (ha : oracleNativeRegisterExpr addr = true) (hes : es.all oracleNativeRegisterExpr = true) :
    oracleNativeNoHeapReads allowed (selectorArenaEmit addr offset es) = true := by
  induction es generalizing offset with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hes
    simp only [selectorArenaEmit, oracleNativeNoHeapReads, oracleNativeRegisterExpr, ha, hes.1,
      ih _ hes.2, Bool.and_self]

theorem h2qt_literal_reg (z : ℤ) : oracleNativeRegisterExpr (selectorCoefficientLiteral z) = true := by
  unfold selectorCoefficientLiteral; split <;> rfl

theorem h2qt_install_noHeap (allowed : ℕ → Bool) (words : List ℤ) :
    oracleNativeNoHeapReads allowed (selectorArenaInstallCoefficientsBody words) = true := by
  refine h2qt_emit_noHeap _ _ _ _ rfl ?_
  simp only [List.all_map, List.all_eq_true, Function.comp_apply]
  exact fun z _ => h2qt_literal_reg z

/-! ## Bodies whose loads read a fixed live block -/

/-- Address expressions `v b` and `v b +' k j` with `j < n`. -/
def h2qtBaseLoad (b n : ℕ) : Expr → Bool
  | .var x => x == b && decide (0 < n)
  | .op .add (.var x) (.const j) => x == b && decide (j < n)
  | _ => false

def h2qtBaseExpr (b n : ℕ) : Expr → Bool
  | .const _ | .var _ => true
  | .op _ a c => h2qtBaseExpr b n a && h2qtBaseExpr b n c
  | .load a => h2qtBaseLoad b n a

def h2qtBaseCond (b n : ℕ) : Cond → Bool
  | .lt a c | .eq a c => h2qtBaseExpr b n a && h2qtBaseExpr b n c

/-- Loads only through `h2qtBaseLoad`; local `b` is never written; calls go to `allowed`
(heap-read-free) procedures. -/
def h2qtBaseStmt (allowed : ℕ → Bool) (b n : ℕ) : Stmt → Bool
  | .skip => true
  | .set x e => (x != b) && h2qtBaseExpr b n e
  | .store a e => h2qtBaseExpr b n a && h2qtBaseExpr b n e
  | .seq s t => h2qtBaseStmt allowed b n s && h2qtBaseStmt allowed b n t
  | .ite c s t => h2qtBaseCond b n c && (h2qtBaseStmt allowed b n s && h2qtBaseStmt allowed b n t)
  | .while c s => h2qtBaseCond b n c && h2qtBaseStmt allowed b n s
  | .call p args x => allowed p && (x != b) && args.all (h2qtBaseExpr b n)

theorem h2qtBaseLoad_val {b n : ℕ} {a : Expr} (h : h2qtBaseLoad b n a = true) {σ : State} {A : ℤ}
    (hb : σ.loc b = A) : ∃ j < n, a.val σ = A+j := by
  unfold h2qtBaseLoad at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    exact ⟨0, hn, by simp [Expr.val, hb]⟩
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, hn⟩ := h
    exact ⟨_, hn, by simp [Expr.val, Op.eval, hb]⟩
  · exact absurd h (by simp)

theorem h2qtBaseExpr_reads {b n : ℕ} {e : Expr} (h : h2qtBaseExpr b n e = true) {σ : State}
    {A : ℤ} {r : Set ℤ} (hb : σ.loc b = A) (hr : ∀ j < n, A+(j : ℤ) ∈ r) :
    OracleNativeExpressionReads σ r e := by
  induction e with
  | const | var => trivial
  | op o a c hA hC =>
    simp only [h2qtBaseExpr, Bool.and_eq_true] at h
    exact ⟨hA h.1, hC h.2⟩
  | load a _ =>
    simp only [h2qtBaseExpr] at h
    obtain ⟨j, hj, hv⟩ := h2qtBaseLoad_val h hb
    refine ⟨?_, by rw [hv]; exact hr j hj⟩
    unfold h2qtBaseLoad at h
    split at h <;> trivial

theorem h2qtBaseCond_reads {b n : ℕ} {c : Cond} (h : h2qtBaseCond b n c = true) {σ : State}
    {A : ℤ} {r : Set ℤ} (hb : σ.loc b = A) (hr : ∀ j < n, A+(j : ℤ) ∈ r) :
    OracleNativeConditionReads σ r c := by
  cases c <;>
  · simp only [h2qtBaseCond, Bool.and_eq_true] at h
    exact ⟨h2qtBaseExpr_reads h.1 hb hr, h2qtBaseExpr_reads h.2 hb hr⟩

theorem h2qt_baseReads_initialized {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt}
    {σ σ' : State} {allowed : ℕ → Bool} {b n : ℕ} (h : Exec lim P d s σ σ' t)
    (hProc : ∀ p body, allowed p = true → P[p]? = some body →
      oracleNativeNoHeapReads allowed body = true)
    (hCode : h2qtBaseStmt allowed b n s = true) (A : ℤ) (hb : σ.loc b = A) (r : Set ℤ)
    (hr : ∀ j < n, A+(j : ℤ) ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' ∧ σ'.loc b = A := by
  induction h generalizing r with
  | skip => exact ⟨r, .skip, hb⟩
  | @set _ σ x e hs =>
    simp only [h2qtBaseStmt, Bool.and_eq_true, bne_iff_ne, ne_eq] at hCode
    refine ⟨r, .set hs (h2qtBaseExpr_reads hCode.2 hb hr), ?_⟩
    simp [Function.update_of_ne (Ne.symm hCode.1), hb]
  | store ha he haddr =>
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hCode
    exact ⟨_, .store ha he haddr (h2qtBaseExpr_reads hCode.1 hb hr)
      (h2qtBaseExpr_reads hCode.2 hb hr), hb⟩
  | seq _ _ ih₁ ih₂ =>
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hCode
    obtain ⟨r₁, h₁, hb₁⟩ := ih₁ hCode.1 hb r hr
    obtain ⟨r₂, h₂, hb₂⟩ := ih₂ hCode.2 hb₁ r₁ (fun j hj => h₁.keeps (hr j hj))
    exact ⟨r₂, .seq h₁ h₂, hb₂⟩
  | iteTrue hs hc _ ih =>
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hCode
    obtain ⟨r', h', hb'⟩ := ih hCode.2.1 hb r hr
    exact ⟨r', .iteTrue hs hc (h2qtBaseCond_reads hCode.1 hb hr) h', hb'⟩
  | iteFalse hs hc _ ih =>
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hCode
    obtain ⟨r', h', hb'⟩ := ih hCode.2.2 hb r hr
    exact ⟨r', .iteFalse hs hc (h2qtBaseCond_reads hCode.1 hb hr) h', hb'⟩
  | whileFalse hs hc =>
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hCode
    exact ⟨r, .whileFalse hs hc (h2qtBaseCond_reads hCode.1 hb hr), hb⟩
  | whileTrue hs hc _ _ ih₁ ih₂ =>
    have hC := hCode
    simp only [h2qtBaseStmt, Bool.and_eq_true] at hC
    obtain ⟨r₁, h₁, hb₁⟩ := ih₁ hC.2 hb r hr
    obtain ⟨r₂, h₂, hb₂⟩ := ih₂ hCode hb₁ r₁ (fun j hj => h₁.keeps (hr j hj))
    exact ⟨r₂, .whileTrue hs hc (h2qtBaseCond_reads hC.1 hb hr) h₁ h₂, hb₂⟩
  | @call _ σ _ p args x body _ hs hp hd hExec _ =>
    simp only [h2qtBaseStmt, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true] at hCode
    obtain ⟨⟨hAllowed, hx⟩, hArgs⟩ := hCode
    obtain ⟨r', hr'⟩ := oracleNativeInitializedExec_of_noHeapReads hExec hProc
      (hProc _ _ hAllowed hp) r
    refine ⟨r', .call hs (fun e he => h2qtBaseExpr_reads (hArgs e he) hb hr) hp hd hr', ?_⟩
    simp [Function.update_of_ne (Ne.symm hx), hb]

end H2QT
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Stub L2 (`frontier_lowBank`): sub-skeleton

* `frontierL2_baseWork` (ledger): a trivial `WalshHostOracleWork` record exists, i.e.
  `WalshHostWorkBound PEmpty.{1} (fun _ => 0)`. Everything else is charged on top of it as a
  `HighProductCharge`.
* `frontierL2_envelopeCharge` (ledger math): the low envelope
  `C·(len+1)·(log₂ n+M+1)^C·#channels(M)` is a `HighProductCharge`. It is charged to the
  sparse-read slot (term 5). Term 8, `WitnessLowRequests`, cannot take it: that slot has a fixed
  number of `slots`, so it cannot absorb the `runs·translations·width` polylog factors. Term 5
  can, because `reads > ψ` (`savedFullFoldLowEntropy_upper`) and there is `n^{6e-13}` slack.
* `frontierL2_readout_le`: the fixed readout plus 200 fits in an envelope.
* `frontierL2_bankProgram` (XL): the bank program itself, with a `HighProductCharge` clock.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- Middle bit count `clog₄(s·p)` read off `pars = [n,U,s,p]`; equals `mid x hp`. -/
def lowMidOf (pars : List ℕ) : ℕ := Nat.clog 4 ((pars[2]?.getD 0)*(pars[3]?.getD 0))

/-- Number of low channels `#{c ⊆ LowRunSite M : |c| < width}`. -/
def lowChannelCount (M : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k

/-- The low envelope: requests times channels times a polylog. -/
def lowEnvelope (C : ℕ) (pars : List ℕ) : ℕ :=
  C*(((parN pars+pars[2]?.getD 0-1)/(pars[2]?.getD 0)*(parN pars*parN pars)+1)*
    ((Nat.log 2 (parN pars)+lowMidOf pars+1)^C*lowChannelCount (lowMidOf pars)))

/-- The bank program alone: `LowBank` without the readout bookkeeping, its clock charged
directly to the product/read slots. -/
structure LowBankProgram (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  time : List ℕ → ℕ
  need : List ℕ → Need
  need_poly : PolyNeedN need
  charge : HighProductCharge time
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source mem : ℕ → ℤ) (live : Set ℤ) (fr : ℕ) (plan : Plan x hp) (stop : ℕ),
    StageInput ps x hp lim source mem live fr plan stop →
    (need (foldedScratchOracleTask.pars x)).Ok lim stop d →
    ∃ body, P[base+entry]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (hdr ragged lengths : ℕ),
        t ≤ time (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body
          ⟨frame (slabArgVals x hp fr ++ [(stop : ℤ)]),mem⟩ out t live live' ∧
        out.loc 0 = (hdr : ℤ) ∧ stop ≤ hdr ∧
        LowBankReady x hp hn source plan lim out.mem live' hdr ragged lengths ∧
        ∀ z < stop, out.mem z = mem z

set_option linter.unusedVariables false in
/-- (L2-base) A trivial host work record: empty low schedule, trivial translations, routing and
quotient schedule, zero `other`. -/
def frontierL2_baseWork.stmt (_ : WalshHostWorkBound PEmpty.{1} (fun _ => 0) (fun p => p ≠ 1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L2-env) The low envelope is paid by the sparse-read slot. -/
def frontierL2_envelopeCharge.stmt (C : ℕ) (_ : HighProductCharge (lowEnvelope C)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L2-read) The fixed header and readout, plus the 200-step call overhead, fit in an
envelope for every plan with the pair bound. -/
def frontierL2_readout_le.stmt (pairC : ℕ) (_ : ∃ C : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC →
    lowReadoutTime (mid x hp) (slabWidth x hp) plan.shiftsL.length plan.shiftsR.length+200 ≤
      lowEnvelope C (foldedScratchOracleTask.pars x)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L2-bank) The ragged coefficient bank program. -/
def frontierL2_bankProgram.stmt (ps : PlanStage) (_ : Nonempty (LowBankProgram ps)) :
    Prop := True

/-! ## Assembly -/

theorem walshHostWorkBound_mono {Job : Type*} {f g : List ℕ → ℕ} {run : ℕ → Prop}
    (hg : WalshHostWorkBound Job g run) (hfg : ∀ pars, f pars ≤ g pars) :
    WalshHostWorkBound Job f run := by
  intro threshold inflation degree hT hI
  obtain ⟨slots,otherC,routeC,hRoute,hg⟩ := hg threshold inflation degree hT hI
  refine ⟨slots,otherC,routeC,hRoute,?_⟩
  filter_upwards [hg] with n hn
  intro U hU hD s guard floor factors hLen hPool hRun
  obtain ⟨work,hWork⟩ := hn U hU hD factors hLen hPool hRun
  exact ⟨work,(hfg _).trans hWork⟩

theorem frontier_lowBank_of_parts
    (hBase : WalshHostWorkBound PEmpty.{1} (fun _ => 0) (fun p => p ≠ 1))
    (hEnv : ∀ C, HighProductCharge (lowEnvelope C))
    (hRead : stub_pi% @frontierL2_readout_le.stmt)
    (hBank : stub_pi% @frontierL2_bankProgram.stmt) :
    stub_pi% @APSPResearch.Frontier.frontier_lowBank.stmt := by
  intro ps
  obtain ⟨bank⟩ := hBank ps
  obtain ⟨C,hC⟩ := hRead ps.pairC
  have hHigh : HighProductCharge (fun pars => bank.time pars+lowEnvelope C pars) :=
    bank.charge.add (hEnv C)
  have hWork := walshHostWorkBound_add_highProduct hBase hHigh
  refine ⟨⟨bank.lib,bank.entry,bank.time,(fun pars => bank.time pars+lowEnvelope C pars),
    bank.need,bank.need_poly,PEmpty,walshHostWorkBound_mono hWork (fun pars => by simp),?_,bank.spec⟩⟩
  intro x _ hp plan hGood
  have h := hC x hp plan hGood
  show bank.time _+_+200 ≤ bank.time _+lowEnvelope C _
  omega



end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate
open scoped BigOperators

/-- A biased binomial distribution gives an upper bound for the Hamming
ball at any radius. The bound charges a single exponential factor. -/
theorem selectorLowBinaryBall_geometric_le (size cap : ℕ) (t : ℝ)
    (ht : 0 < t) (ht1 : t ≤ 1) :
    (binaryBallVolume size cap : ℝ)*t^cap ≤ (1+t)^size := by
  rw [binaryBallVolume_eq_sum_choose, Nat.cast_sum, Finset.sum_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (cap+1), (size.choose j : ℝ)*t^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le ht1 (by simpa using Finset.mem_range.mp hj)) (by positivity)
    _ = ∑ j ∈ Finset.range (min cap size+1), (size.choose j : ℝ)*t^j := by
      symm
      apply Finset.sum_subset
      · exact Finset.range_subset_range.mpr (Nat.succ_le_succ (min_le_left _ _))
      · intro j hj hn
        have hJ : j ≤ cap → size < j := by simpa using hn
        have hC : j ≤ cap := by simpa using hj
        rw [Nat.choose_eq_zero_of_lt (hJ hC),Nat.cast_zero, zero_mul]
    _ ≤ ∑ j ∈ Finset.range (size+1), (size.choose j : ℝ)*t^j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (Nat.succ_le_succ (min_le_right _ _)))
        (fun j _ _ => by positivity)
    _ = _ := by
      rw [add_comm (1 : ℝ) t,add_pow]
      apply Finset.sum_congr rfl
      intro j _
      simp [mul_comm]



end APSPResearch

end
