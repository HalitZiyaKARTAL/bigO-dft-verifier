import Submission.M31
import Submission.M32
import Submission.M37
import Submission.M4
import Submission.M40
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The fixed physical reader code shared by the weighted low operand jobs. -/
structure SelectorLowConcreteOperandCode (P : Program) (entry : ℕ) (sourceGates : Bool := false) where
  pCount : ℕ
  pGood : ℕ
  pContextRead : ℕ
  pOperandLookup : ℕ
  pPack : ℕ
  pRead : ℕ
  pMask : ℕ
  pNormal : ℕ
  pFrequency : ℕ
  pFreqRow : ℕ
  pMaskKey : ℕ
  pMaskFind : ℕ
  pMaskSearch : ℕ
  pMaskStep : ℕ
  pRelay : ℕ
  pDecode : ℕ
  pDivmod : ℕ
  pMod : ℕ
  pQuot : ℕ
  pDescriptor : ℕ
  pWrite : ℕ
  pPrepared : ℕ
  pPrepare : ℕ
  pLookup : ℕ
  pRank : ℕ
  pRow : ℕ
  pContext : ℕ
  pRoute : ℕ
  pXor : ℕ
  pGate : ℕ
  pSink : ℕ
  he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead)
  hCount : P[pCount]? = some walshRawCountBody
  hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask)
  hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup)
  hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead)
  hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency)
  pSource : ℕ := pRelay
  hRead : if sourceGates then
    P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pSource) ∧
      P[pSource]? = some (walshSourceRouteRelayBody pRelay)
    else P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay)
  hMaskCode : P[pMask]? = some (walshGlobalGoodCatalogBody pMaskKey pMaskFind)
  hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody
  hMaskFind : P[pMaskFind]? = some (selectorMaskCatalogFindBody pMaskSearch)
  hMaskSearch : P[pMaskSearch]? = some (selectorMaskLookupBody pMaskStep)
  hMaskStep : P[pMaskStep]? = some selectorMaskLookupStepBody
  hNormalCode : P[pNormal]? = some walshCompactNormalRankBody
  hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow)
  hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody
  hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared)
  hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod)
  hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot)
  hMod : P[pMod]? = some emodBody
  hQuot : P[pQuot]? = some exactQuotientBody
  hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite)
  hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody
  hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup)
  hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody
  hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext)
  hRank : P[pRank]? = some (walshLocatorRankBody pRow)
  hRow : P[pRow]? = some walshLocatorParityRowBody
  hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute)
  hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate)
  hx : P[pXor]? = some walshMiddleXorBody
  hg : P[pGate]? = some (walshTranslationPairGateBody pSink)
  hSink : P[pSink]? = some walshPhysicalBandLookupBody

/-- Read-only regions needed by the physical operand reader. Fresh route
and lookup descriptors are excluded because the reader writes them. -/
def selectorLowConcreteOperandReadRegions
    (gamma xi powers left right base width shiftL shiftR lenL lenR
      decode bits maskCtx keys payload count maskPowers levels ctx weightPowers M k : ℕ) :
    List (ℕ × ℕ) :=
  [(gamma,M*(M+k)),(xi,k*(M+k)),(powers,M),
    (left,2^M),(right,2^M),(base,(2^M*2^M)*width),(shiftL,lenL),(shiftR,lenR),
    (decode,bits),(maskCtx,5),(keys,count),(payload,count),(maskPowers,levels),
    (ctx,43),(weightPowers,M+k+1)]





structure SelectorLowNativeOperandCode (P : Program) (entry : ℕ) where
  pCount : ℕ
  pGood : ℕ
  pContextRead : ℕ
  pOperandLookup : ℕ
  pPack : ℕ
  pRead : ℕ
  pMask : ℕ
  pNormal : ℕ
  pFrequency : ℕ
  pFreqRow : ℕ
  pMaskKey : ℕ
  pRelay : ℕ
  pDecode : ℕ
  pDivmod : ℕ
  pMod : ℕ
  pQuot : ℕ
  pDescriptor : ℕ
  pWrite : ℕ
  pPrepared : ℕ
  pPrepare : ℕ
  pLookup : ℕ
  pRank : ℕ
  pRow : ℕ
  pContext : ℕ
  pRoute : ℕ
  pXor : ℕ
  pGate : ℕ
  pSink : ℕ
  he : P[entry]? = some (walshGlobalOperandBody pCount pGood pContextRead)
  hCount : P[pCount]? = some walshRawCountBody
  hGuard : P[pGood]? = some (walshLocatorGoodGuardBody pMask)
  hContextRead : P[pContextRead]? = some (walshLocatorPhysicalContextBody pOperandLookup)
  hLookupEntry : P[pOperandLookup]? = some (walshLocatorPhysicalLookupBody pPack pRead)
  hPack : P[pPack]? = some (walshAcceptedPackedRankBody pMask pNormal pFrequency)
  hRead : P[pRead]? = some (walshRankedPhysicalLookupBody pDecode pRelay)
  hMaskCode : P[pMask]? = some (walshFixedPhaseMaskRankBody pMaskKey)
  hMaskKey : P[pMaskKey]? = some walshPrivateMaskKeyBody
  hNormalCode : P[pNormal]? = some walshCompactNormalRankBody
  hFrequencyCode : P[pFrequency]? = some (walshLocatorRankBody pFreqRow)
  hFrequencyRow : P[pFreqRow]? = some walshLocatorParityRowBody
  hRelay : P[pRelay]? = some (walshPhysicalLookupRelayBody pDescriptor pPrepared)
  hDecode : P[pDecode]? = some (selectorBandRouteBody pDivmod)
  hDiv : P[pDivmod]? = some (selectorNatDivmodBody pMod pQuot)
  hMod : P[pMod]? = some emodBody
  hQuot : P[pQuot]? = some exactQuotientBody
  hDescriptor : P[pDescriptor]? = some (walshPhysicalRouteDescriptorFromShiftsBody pWrite)
  hWrite : P[pWrite]? = some walshPhysicalRouteDescriptorBody
  hPrepared : P[pPrepared]? = some (walshPreparedPhysicalLookupBody pPrepare pLookup)
  hPrepare : P[pPrepare]? = some walshPhysicalLookupPrepareBody
  hLookupCode : P[pLookup]? = some (walshBandLocatorPairRanksBody pRank pContext)
  hRank : P[pRank]? = some (walshLocatorRankBody pRow)
  hRow : P[pRow]? = some walshLocatorParityRowBody
  hContext : P[pContext]? = some (walshPhysicalRouteContextBody pRoute)
  hRouteCode : P[pRoute]? = some (walshRoutedShiftedLookupBody pXor pGate)
  hx : P[pXor]? = some walshMiddleXorBody
  hg : P[pGate]? = some (walshTranslationPairGateBody pSink)
  hSink : P[pSink]? = some walshPhysicalBandLookupBody


/-- Static memory used by the phase-local weighted reader. -/
def selectorLowNativeOperandReadRegions
    (gamma xi powers left right base width shiftL shiftR lenL lenR
      decode bits maskCtx ctx weightPowers M k : ℕ) : List (ℕ × ℕ) :=
  [(gamma,M*(M+k)),(xi,k*(M+k)),(powers,M),
    (left,2^M),(right,2^M),(base,(2^M*2^M)*width),(shiftL,lenL),(shiftR,lenR),
    (decode,bits),(maskCtx,2),(ctx,43),(weightPowers,M+k+1)]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate
open scoped Matrix

/-- A native gate checks the two route tables at the inverse-shifted
middle coordinates. Its correctness depends only on the loaded ordinal
predicates. -/
def walshKeepLoadedTranslation {M : ℕ}
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (acceptL acceptR : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) (shifted : FoldMiddle M) : Bool :=
  decide (routeTranslation shiftsL acceptL ((walshMiddleShift (shiftsL.get i)).symm shifted.1) = some i.val ∧
    routeTranslation shiftsR acceptR ((walshMiddleShift (shiftsR.get j)).symm shifted.2) = some j.val)






/-- Build one constant ordinal row per shift. Every band and every
shift pair may reuse these rows. -/
def walshSourceGateConstantCatalogBody (pFill : ℕ) : Stmt :=
  .for 3 (v 2) (.call pFill [v 0 +' v 1 *' v 3,v 1,v 3] 4) ;;
  .set 0 (k 0)

def walshSourceGateConstantCatalogTime (M count : ℕ) : ℕ :=
  count*(fillTime (2^M)+55)+25























open Classical in
/-- The physical pointers to certify for a source-gated cell. A rejected
mask keeps the bases because the native guard skips the lookup. -/
noncomputable def walshSourceGatedRoutePointers {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) (right : Bool) (leftBase rightBase : ℕ) : ℕ × ℕ :=
  let rank :=
    if hc : (alignedNormalPrivate normal).card = M then
      if hg : (⟨alignedNormalPrivate normal,hc⟩ : WalshBandBlock M k) ∈ good then
        (selectorPhysicalGoodRank good ⟨⟨alignedNormalPrivate normal,hc⟩,hg⟩).val
      else 0
    else 0
  (if right then leftBase else leftBase+rank*2^M,
    if right then rightBase+rank*2^M else rightBase)








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A group owns a contiguous range of dense tile keys. Within that
range, the tile coordinates are packed row-major. -/
def selectorLowGroupedTileKey (first colTiles height width row col : ℕ) : ℕ :=
  first+(row/height)*colTiles+col/width



/-- Find the two tile coordinates and form the dense key. Both div/mod
calls reuse the same remainder scratch word. -/
def selectorLowGroupedTileKeyBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 2,v 6,v 7,v 8,v 9] 10 ;;
  .call pDiv [v 1,v 3,v 6,v 7,v 8,v 9] 11 ;;
  .set 0 (v 4 +' v 10 *' v 5 +' v 11)

def selectorLowGroupedTileKeyTime (row col height width bits : ℕ) : ℕ :=
  selectorNatDivmodTime row height bits+selectorNatDivmodTime col width bits+90


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Load a group's tile geometry from a four-word directory entry and
write one original-source-indexed tile key. The context
is `[groupOf,rowOf,colOf,geometry,fr,powers,bits,tmp]`. -/
def selectorLowGroupedTileKeyJobBody (pKey : ℕ) : Stmt :=
  .set 3 (M (M (v 0) +' v 1)) ;;
  .set 4 (M (v 0 +' k 3) +' k 4 *' v 3) ;;
  .call pKey [M (M (v 0 +' k 1) +' v 1),M (M (v 0 +' k 2) +' v 1),
    M (v 4 +' k 1),M (v 4 +' k 2),M (v 4),M (v 4 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),M (v 0 +' k 6),M (v 0 +' k 7)] 5 ;;
  .store (v 2) (v 5)

def selectorLowGroupedTileKeyJobTime (row col height width bits : ℕ) : ℕ :=
  selectorLowGroupedTileKeyTime row col height width bits+190



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- After deriving each tile key, use the native stable sorter to
materialize the exact tile request buckets. -/
def selectorLowGroupedTileBucketScheduleBody (pKeys pBuckets : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,k 1,k 0] 7 ;;
  .call pBuckets [v 2,v 3,v 4,v 1,v 5,v 6] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorLowTileGeometryPrefix (rowTiles colTiles : ℕ → ℕ) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, rowTiles i*colTiles i




/-- Convert each group shape `[height,width,rowTiles,colTiles]` into
the live routing geometry `[first,height,width,colTiles]`. The final
prefix is the exact key range of the stable tile sorter. -/
def selectorLowTileGeometryBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 0) ;;
  .while (v 3 <' v 1) (
    .set 5 (v 0 +' k 4 *' v 3) ;;
    .set 6 (v 2 +' k 4 *' v 3) ;;
    .set 7 (M (v 5 +' k 3)) ;;
    .store (v 6) (v 4) ;;
    .store (v 6 +' k 1) (M (v 5)) ;;
    .store (v 6 +' k 2) (M (v 5 +' k 1)) ;;
    .store (v 6 +' k 3) (v 7) ;;
    .set 4 (v 4 +' M (v 5 +' k 2) *' v 7) ;;
    .set 3 (v 3 +' k 1) ;;
    .set 5 (k 0) ;;
    .set 6 (k 0) ;;
    .set 7 (k 0)) ;;
  .set 0 (v 4)

def selectorLowTileGeometryTime (groups : ℕ) : ℕ := 220*groups+50


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Compute both ceil-divided tile counts for the group's chosen shape;
the result can feed the shared tile geometry prefix pass. -/
def selectorLowTileExtentsBody (pDiv : ℕ) : Stmt :=
  .set 9 (v 2 -' k 1) ;;
  .set 10 (v 3 -' k 1) ;;
  .call pDiv [v 0 +' v 9,v 2,v 4,v 5,v 6,v 7] 11 ;;
  .call pDiv [v 1 +' v 10,v 3,v 4,v 5,v 6,v 7] 12 ;;
  .store (v 8) (v 2) ;;
  .store (v 8 +' k 1) (v 3) ;;
  .store (v 8 +' k 2) (v 11) ;;
  .store (v 8 +' k 3) (v 12) ;;
  .set 0 (k 0)

def selectorLowTileExtentsTime (rows cols height width bits : ℕ) : ℕ :=
  selectorNatDivmodTime (rows+(height-1)) height bits+
    selectorNatDivmodTime (cols+(width-1)) width bits+180


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A geometry job loads the live shape row `[rows,cols,height,width]`.
Its shared context is `[shapes,fr,powers,bits,tmp]`. -/
def selectorLowTileExtentsJobBody (pExtents : ℕ) : Stmt :=
  .set 3 (M (v 0) +' k 4 *' v 1) ;;
  .call pExtents [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),M (v 3 +' k 3),
    M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),M (v 0 +' k 4),v 2] 0

def selectorLowTileExtentsJobTime (rows cols height width bits : ℕ) : ℕ :=
  selectorLowTileExtentsTime rows cols height width bits+130


def selectorLowTileExtentsSweepTime (rows cols height width : ℕ → ℕ) (groups bits : ℕ) : ℕ :=
  (∑ j ∈ Finset.range groups, (selectorLowTileExtentsJobTime (rows j) (cols j) (height j) (width j) bits+55))+5


/-- Compute each live shape's tile counts, then prefix them into one
disjoint tile key range per group. Return the total bucket count. -/
def selectorLowTileGeometryBuildBody (pExtentsSweep pGeometry : ℕ) : Stmt :=
  .call pExtentsSweep [v 0,v 1,v 2,k 4,k 0] 4 ;;
  .call pGeometry [v 1,v 2,v 3] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Use the native geometry builder's returned bucket count directly in
the stable tile sorter. Return that count to the dispatcher. -/
def selectorLowTileGeometrySortBody (pBuild pSchedule : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3] 10 ;;
  .call pSchedule [v 4,v 5,v 6,v 7,v 8,v 10,v 9] 11 ;;
  .set 0 (v 10)

def selectorLowTileGeometryFirst (rows cols height width : ℕ → ℕ) : ℕ → ℕ :=
  selectorLowTileGeometryPrefix (fun j => rows j ⌈/⌉ height j) (fun j => cols j ⌈/⌉ width j)

def selectorLowTileGeometryKey (rows cols height width group row col : ℕ → ℕ) (i : ℕ) : ℕ :=
  selectorLowGroupedTileKey (selectorLowTileGeometryFirst rows cols height width (group i))
    (cols (group i) ⌈/⌉ width (group i)) (height (group i)) (width (group i)) (row i) (col i)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Branch mass accumulation clears carry and loads working pointers from
the persistent accumulator base, term base, and negative digit count. -/
def samplerAddSetup : List EndStatement.Instr :=
  [.add 1 5 5, .add 18 9 5, .add 19 10 5, .add 20 11 5]

def samplerAddReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 11 else if z = 19 then m 10 else
  if z = 18 then m 9 else if z = 1 then 0 else m z


def samplerAddBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerAddSetup ++ radixWordAddLoop (entry+4)




/-- Load the high-end comparison pointers from two home bases and
the common negative digit count. -/
def samplerCompareSetup : List EndStatement.Instr :=
  [.sub 18 21 23, .sub 18 18 7, .sub 19 25 23, .sub 19 19 7, .add 20 23 5]

def samplerCompareReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 23 else
  if z = 19 then m 25 - m 23 - m 7 else
  if z = 18 then m 21 - m 23 - m 7 else m z



/-- Compare two branch accumulators directly from their home registers. -/
def samplerCompareBlock (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerCompareSetup ++ radixWordCompareLoop (entry+5) skipTarget takeTarget


/-- Initialize the divider for a cache slot. The home radix, slot
base and negative digit count occupy registers 24, 22 and 23. -/
def samplerDivideSetup : List EndStatement.Instr :=
  [.add 1 5 5, .add 2 16 5, .add 10 24 5,
    .sub 13 22 23, .sub 13 13 4, .add 17 23 5]

def samplerDivideReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 17 then m 23 else
  if z = 13 then m 22 - m 23 - m 4 else
  if z = 10 then m 24 else
  if z = 2 then m 16 else
  if z = 1 then 0 else m z


/-- A complete cache-slot skip call, including setup for the divider. -/
def samplerDivideBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerDivideSetup ++ radixWordLoop (entry+6)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Move from the divider's register convention to the accumulator's.
Cells 21–23 hold the persistent accumulator base, quotient base and
negative digit width. Cell 24 holds the radix. -/
def samplerBranchHome (chosen : Bool) : ℤ := if chosen then 25 else 21

def samplerQuotientSetup (chosen : Bool := false) : List EndStatement.Instr :=
  [.sub 5 5 5, .add 4 24 5, .one 7, .add 9 (samplerBranchHome chosen) 5, .add 10 22 5, .add 11 23 5]

def samplerQuotientReady {w : ℕ} (m : ℤ → BitVec w) (chosen : Bool) (z : ℤ) : BitVec w :=
  if z = 11 then m 23 else if z = 10 then m 22 else if z = 9 then m (samplerBranchHome chosen) else
  if z = 7 then 1 else if z = 4 then m 24 else if z = 5 then 0 else m z



def samplerQuotientAdd (entry : ℕ) (chosen : Bool := false) : List EndStatement.Instr :=
  samplerQuotientSetup chosen ++ samplerAddBlock (entry+6)




/-- Repeat a take-accumulation instruction block, with absolute branch
addresses in each copy. The sampler uses at most two copies. -/
def samplerTakeAdd (entry : ℕ) : ℕ → List EndStatement.Instr
  | 0 => []
  | n+1 => samplerQuotientAdd entry true ++ samplerTakeAdd (entry+26) n

theorem samplerQuotientAdd_length (entry : ℕ) (chosen : Bool) :
    (samplerQuotientAdd entry chosen).length = 26 := by
  simp [samplerQuotientAdd, samplerQuotientSetup, samplerAddBlock, samplerAddSetup,
    radixWordAddLoop, radixWordAddAtPointers, radixWordAddDigit]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A sampler event uses register 26 for its encoded take multiplicity.
Register 4 is one, register 8 is negative, and register 3 is scratch.
Each route retains the complete event input outside scratch. -/
def samplerEventDispatch (zeroTarget oneTarget twoTarget : ℕ) : List EndStatement.Instr :=
  [.sub 3 26 4, .bltz 3 zeroTarget, .sub 3 3 4, .bltz 3 oneTarget, .bltz 8 twoTarget]


/-- Share two addition copies across all three runtime paths. Dispatch to
the beginning of the suffix of length equal to the multiplicity. -/
def samplerRuntimeTake (entry : ℕ) : List EndStatement.Instr :=
  [.one 4] ++ samplerEventDispatch (entry+58) (entry+32) (entry+6) ++
    samplerTakeAdd (entry+6) 2




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Record cursor 27 addresses a three-word record: cache base, divisor
and take multiplicity. The loader advances directly to the next record. -/
def samplerEventRecordLoad : List EndStatement.Instr :=
  [.one 4, .sub 5 5 5, .load 22 27, .add 27 27 4, .load 16 27,
    .add 27 27 4, .load 26 27, .add 27 27 4]

def samplerEventRecordReady {w : ℕ} (m : ℤ → BitVec w) (record : ℤ) (z : ℤ) : BitVec w :=
  if z = 27 then BitVec.ofInt w (record+3) else
  if z = 26 then m (record+2) else
  if z = 16 then m (record+1) else
  if z = 22 then m record else
  if z = 5 then 0 else if z = 4 then 1 else m z


/-- The traversal keeps a negative count in register 28. Its tail updates
the count and branches directly to the common event entry while it is negative. -/
def samplerEventLoopTail (entry : ℕ) : List EndStatement.Instr :=
  [.one 4, .add 28 28 4, .bltz 28 entry]


/-- A fixed-size loop body loads one record and branches back to its entry
after the shared divide, skip and take code. -/
def samplerEventLoopBody (pc entry : ℕ) : List EndStatement.Instr :=
  samplerEventRecordLoad ++ samplerDivideBlock (pc+8) ++
    samplerQuotientAdd (pc+51) ++ samplerRuntimeTake (pc+77) ++ samplerEventLoopTail entry

private theorem samplerEventBody_length (pc entry : ℕ) :
    (samplerEventLoopBody pc entry).length = 138 := by
  simp [samplerEventLoopBody, samplerEventRecordLoad, samplerDivideBlock, samplerDivideSetup,
    radixWordLoop, radixWordLoopHead, radixWordLoopTail, radixWordIteration_length,
    samplerQuotientAdd_length, samplerRuntimeTake, samplerEventDispatch, samplerTakeAdd,
    samplerEventLoopTail]


/-- The observable state at an event boundary. Its digit-list
interpretations are discharged by the loop-body theorem. -/
structure SamplerTraversalState (w : ℕ) where
  memory : ℤ → BitVec w
  skipMass : ℕ
  takeMass : ℕ

/-- Fuel and the two increments contributed by a recorded event. -/
structure SamplerTraversalCharge where
  fuel : ℕ
  skip : ℕ
  take : ℕ

/-- Per-record execution and representation certificates for the same
fixed RAM body. Every iteration uses the unique backedge, except the
last, whose target is the exit. -/
inductive SamplerTraversalTrace {w : ℕ} (P : List EndStatement.Instr)
    (entry exit t : ℕ) :
    List SamplerTraversalCharge → SamplerTraversalState w → SamplerTraversalState w → Prop
  | done (state : SamplerTraversalState w) :
      SamplerTraversalTrace P entry exit t [] state state
  | step (charge : SamplerTraversalCharge) (tail : List SamplerTraversalCharge)
      (current next final : SamplerTraversalState w)
      (run : ∀ output,
        EndStatement.exec P (t+(tail.map SamplerTraversalCharge.fuel).sum)
          (if tail.isEmpty then exit else entry) next.memory = some output →
        EndStatement.exec P
          (t+((charge :: tail).map SamplerTraversalCharge.fuel).sum) entry current.memory =
          some output)
      (skip : next.skipMass = current.skipMass + charge.skip)
      (take : next.takeMass = current.takeMass + charge.take)
      (rest : SamplerTraversalTrace P entry exit t tail next final) :
      SamplerTraversalTrace P entry exit t (charge :: tail) current final


/-- The public entry checks for an empty record table before the first
load. All nonempty runs revisit the same 138-instruction loop body. -/
def samplerEventTraversal (pc : ℕ) : List EndStatement.Instr :=
  [.bltz 28 (pc+2), .bltz 8 (pc+140)] ++ samplerEventLoopBody (pc+2) (pc+2)

theorem samplerEventTraversal_length (pc : ℕ) : (samplerEventTraversal pc).length = 140 := by
  simp [samplerEventTraversal, samplerEventBody_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- One event's RAM cache and the data determining both branch weights. -/
structure SamplerCacheEvent (C : Type*) where
  base : ℤ
  digits : List ℕ
  weight : ℕ
  take : C → ℕ

/-- Fixed digit width and disjoint persistent regions. The records and
caches follow the two accumulators and the divider's scratch space. -/
structure SamplerTraversalLayout where
  left : ℤ
  right : ℤ
  table : ℤ
  cacheStart : ℤ
  width : ℕ
  depth : ℕ
  leftStart : 29 ≤ left
  leftEnd : left+width ≤ right
  rightEnd : right+width ≤ table
  tableEnd : table+depth ≤ cacheStart

def SamplerCacheEvent.read {w : ℕ} {C : Type*} (event : SamplerCacheEvent C)
    (m : ℤ → BitVec w) (digits : List ℕ) : Prop :=
  ∀ j (hj : j < digits.length),
    m (event.base+digits.length-1-j) = BitVec.ofInt w digits[j]

def samplerCacheRecords {w : ℕ} {C : Type*} (denominator rate : ℕ) (c : C)
    (m : ℤ → BitVec w) (record : ℤ) : List (SamplerCacheEvent C) → Prop
  | [] => True
  | event :: tail =>
    (m record = BitVec.ofInt w event.base ∧
      m (record+1) = BitVec.ofInt w ((denominator-rate+rate*event.take c : ℕ) : ℤ) ∧
      m (record+2) = BitVec.ofInt w (event.take c) ∧ event.read m event.digits) ∧
    samplerCacheRecords denominator rate c m (record+3) tail

def samplerErasedMass {C : Type*} [DecidableEq C] (remaining : Finset C) (c : C)
    (denominator rate cap bound : ℕ) (event : SamplerCacheEvent C) : ℕ :=
  alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound event.weight event.take

def samplerEventCharge {C : Type*} [DecidableEq C] (layout : SamplerTraversalLayout)
    (remaining : Finset C) (c : C) (denominator rate cap bound : ℕ)
    (event : SamplerCacheEvent C) : SamplerTraversalCharge :=
  let mass := samplerErasedMass remaining c denominator rate cap bound event
  ⟨((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
    ((15*layout.width+12)*event.take c+6) + 11, mass, event.take c*mass⟩

/-- All cache blocks are disjoint in the order of their event records.
The scratch table and accumulator buffers are geometrically disjoint. -/
def samplerCacheGeometry {C : Type*} (layout : SamplerTraversalLayout) (limit : ℤ) :
    List (SamplerCacheEvent C) → Prop
  | [] => True
  | event :: tail =>
    layout.cacheStart ≤ event.base ∧ event.base+layout.width < limit ∧
      (∀ later ∈ tail, event.base+layout.width ≤ later.base) ∧
      samplerCacheGeometry layout limit tail



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Clear the two sum buffers in one pass. The pointers are in registers
18 and 19, and register 20 holds the negative remaining length. -/
def samplerResetLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 (entry+8), .store 18 5, .store 19 5,
    .add 18 18 7, .add 19 19 7, .add 20 20 7, .bltz 8 entry]


/-- Set up the two reset pointers from the sampler's persistent branch
homes and negative digit width. -/
def samplerResetSetup : List EndStatement.Instr :=
  [.add 18 21 5, .add 19 25 5, .add 20 23 5]

def samplerResetReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 20 then m 23 else if z = 19 then m 25 else if z = 18 then m 21 else m z


def samplerResetBlock (entry : ℕ) : List EndStatement.Instr :=
  samplerResetSetup ++ samplerResetLoop (entry+3)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Restore comparison constants even if the traversal took the empty
path or skipped its final take addition. -/
def samplerDecisionCompare (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  [.sub 5 5 5, .one 7] ++ samplerCompareBlock (entry+2) skipTarget takeTarget

def samplerDecisionCompareReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 7 then 1 else if z = 5 then 0 else m z




/-- One candidate decision resets the two branch accumulators, traverses
all event records, and branches by the numerical comparison of the sums. -/
def samplerDecisionBlock (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerResetBlock entry ++ samplerEventTraversal (entry+11) ++
    samplerDecisionCompare (entry+151) skipTarget takeTarget



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Multiply an array of little-endian radix digits by a single factor,
keeping the final carry separately. -/
def samplerRadixMultiply (radix factor : ℕ) : List ℕ → ℕ → List ℕ × ℕ
  | [], carry => ([], carry)
  | digit :: rest, carry =>
    let current := digit*factor+carry
    let tail := samplerRadixMultiply radix factor rest (current / radix)
    (current % radix :: tail.1, tail.2)



/-- Fold positive word-sized factors into an existing radix array. -/
def samplerRadixProduct {C : Type*} (radix : ℕ) (factor : C → ℕ)
    (schedule : List C) (initial : List ℕ) : List ℕ :=
  schedule.foldl (fun digits c => (samplerRadixMultiply radix (factor c) digits 0).1) initial




/-- Prepare for one cache multiplication digit. Register 0 contains
the carry, 22 points to the digit, and 24 stores the radix. -/
def samplerMultiplyLoad : List EndStatement.Instr :=
  [.add 1 0 5, .sub 0 5 5, .add 2 24 5, .add 3 14 5,
    .add 6 14 5, .add 7 15 5, .load 11 22]

def samplerMultiplyReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 11 then m (m 22).toInt else
  if z = 7 then m 15 else if z = 6 ∨ z = 3 then m 14 else
  if z = 2 then m 24 else if z = 0 then 0 else if z = 1 then m 0 else m z


/-- Write the digit returned in register 1 and advance the cache cursor.
The next multiplication carry remains in register 0. -/
def samplerMultiplyStore : List EndStatement.Instr := [.store 22 1, .add 22 22 4]


/-- Perform an in-place multiplication step on the cache slot. -/
def samplerMultiplyAtPointer (entry : ℕ) : List EndStatement.Instr :=
  samplerMultiplyLoad ++ radixWordDividend ++ wordDivisionUnsigned (entry+9) ++ samplerMultiplyStore


/-- Registers that are held throughout a cache multiplication pass. -/
structure SamplerMultiplyRegisters {w : ℕ} (m : ℤ → BitVec w)
    (table : ℤ) (radix factor n : ℕ) : Prop where
  one : m 4 = BitVec.ofInt w 1
  zero : m 5 = 0
  jump : (m 8).toInt < 0
  multiplier : m 10 = BitVec.ofInt w factor
  depth : m 14 = BitVec.ofInt w (-(n : ℤ))
  pointer : m 15 = BitVec.ofInt w (table+n-1)
  base : m 24 = BitVec.ofInt w radix

/-- The fixed-size low-to-high multiplication loop uses register 29
as a negative digit count and register 22 as the cache cursor. -/
def samplerMultiplyLoop (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 29 (entry+2), .bltz 8 (entry+37)] ++ samplerMultiplyAtPointer (entry+2) ++
    [.add 29 29 4, .bltz 8 entry]

theorem samplerMultiplyAtPointer_length (entry : ℕ) :
    (samplerMultiplyAtPointer entry).length = 33 := by
  simp [samplerMultiplyAtPointer, samplerMultiplyLoad, radixWordDividend, wordDivisionUnsigned,
    wordDivisionBuildBlock, wordDivisionRewind, wordDivisionLoopBlock, samplerMultiplyStore]


/-- Read the next factor from its table and reset the carry, cache
cursor, and negative limb count. -/
def samplerFactorSetup : List EndStatement.Instr :=
  [.load 10 32, .add 22 30 5, .add 29 31 5, .sub 0 5 5]

def samplerFactorReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 0 then 0 else if z = 29 then m 31 else if z = 22 then m 30
  else if z = 10 then m (m 32).toInt else m z


/-- Read one factor, multiply the entire cache slot, and advance the
factor pointer. The slot base and width remain in their home registers. -/
def samplerApplyFactor (entry : ℕ) : List EndStatement.Instr :=
  samplerFactorSetup ++ samplerMultiplyLoop (entry+4) ++ [.add 32 32 4]


/-- Fixed-size loop over the runtime factor table. Register 33
contains the negative number of unprocessed factors. -/
def samplerApplyFactors (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2), .bltz 8 (entry+46)] ++ samplerApplyFactor (entry+2) ++
    [.add 33 33 4, .bltz 8 entry]

theorem samplerApplyFactor_length (entry : ℕ) : (samplerApplyFactor entry).length = 42 := by
  simp [samplerApplyFactor, samplerFactorSetup, samplerMultiplyLoop, samplerMultiplyAtPointer_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Multiply a digit by the runtime take multiplicity and add the carry.
The result is below twice the radix, so reduction uses one comparison and
at most one subtraction. -/
def samplerCommitDigit (entry : ℕ) : List EndStatement.Instr :=
  [.mul 0 2 26, .add 0 0 1, .sub 6 0 4, .sub 1 5 5,
    .bltz 6 (entry+7), .one 1, .add 0 6 5]


/-- A fixed in-place cache update. Unlike a general multiplication
routine this loop uses no division table, including for factors 0 and 2. -/
def samplerCommitCache (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 20 (entry+2), .bltz 8 (entry+14), .load 2 18] ++
    samplerCommitDigit (entry+3) ++
    [.store 18 0, .add 18 18 7, .add 20 20 7, .bltz 8 entry]



/-- Translate the event loader's homes to the linear commit loop. -/
def samplerCommitSetup : List EndStatement.Instr :=
  [.one 7, .add 4 24 5, .add 18 22 5, .add 20 23 5, .sub 1 5 5]

def samplerCommitReady {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 1 then 0 else if z = 20 then m 23 else if z = 18 then m 22 else
  if z = 4 then m 24 else if z = 7 then 1 else m z


/-- The commit step uses the same three-word event records as the
decision traversal. The divisor word is harmless in this pass. -/
def samplerCommitRecord (entry : ℕ) : List EndStatement.Instr :=
  samplerEventRecordLoad ++ samplerCommitSetup ++ samplerCommitCache (entry+13)

theorem samplerCommitRecord_length (entry : ℕ) : (samplerCommitRecord entry).length = 27 := by
  simp [samplerCommitRecord, samplerEventRecordLoad, samplerCommitSetup, samplerCommitCache,
    samplerCommitDigit]


/-- Commit every record in a fixed-size loop. An empty record array
exits before performing any load. -/
def samplerCommitTraversal (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 28 (entry+2), .bltz 8 (entry+32)] ++ samplerCommitRecord (entry+2) ++
    [.one 4, .add 28 28 4, .bltz 8 entry]

theorem samplerCommitTraversal_length (entry : ℕ) :
    (samplerCommitTraversal entry).length = 32 := by
  simp [samplerCommitTraversal, samplerCommitRecord_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The take branch returns to the first event and restores its event count. -/
def samplerCommitRewind : List EndStatement.Instr :=
  [.sub 5 5 5, .add 27 29 5, .add 28 30 5]

def samplerCommitRewound {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 28 then m 30 else if z = 27 then m 29 else if z = 5 then 0 else m z


theorem samplerDecisionBlock_length (entry skipTarget takeTarget : ℕ) :
    (samplerDecisionBlock entry skipTarget takeTarget).length = 170 := by
  simp [samplerDecisionBlock, samplerResetBlock, samplerResetLoop, samplerResetSetup,
    samplerEventTraversal_length, samplerDecisionCompare, samplerCompareBlock, samplerCompareSetup,
    radixWordCompareLoop, radixWordCompareDigit]

/-- Replace a cache's digits after exact division while retaining its
event metadata. -/
private def samplerCommitInput {C : Type*} (event : SamplerCacheEvent C) (digits : List ℕ) :
    SamplerCacheEvent C := { event with digits := digits }




/-- Compare the branch sums, then commit updated take weights only on
the take route. The skip route retains the already exact cache quotient. -/
def samplerCheckCommit (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerDecisionBlock entry skipTarget (entry+170) ++ samplerCommitRewind ++
    samplerCommitTraversal (entry+173) ++ [.bltz 8 takeTarget]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The next candidate's record table follows the current table. The
negative event count in register 30 supplies the three-word stride per
event. Restore the traversal cursor/count and the reset constants. -/
def samplerCandidateAdvance : List EndStatement.Instr :=
  [.sub 29 29 30, .sub 29 29 30, .sub 29 29 30, .sub 5 5 5,
    .one 7, .add 27 29 5, .add 28 30 5]

def samplerCandidateReady {w : ℕ} (m : ℤ → BitVec w) (record : ℤ) (n : ℕ)
    (z : ℤ) : BitVec w :=
  if z = 28 then m 30 else if z = 27 then BitVec.ofInt w (record+3*n)
  else if z = 7 then 1 else if z = 5 then 0
  else if z = 29 then BitVec.ofInt w (record+3*n) else m z


/-- Both branches use the same advance code, then continue along their
own entry, so a caller may record the chosen candidate on the take route. -/
def samplerCandidateAdvanceTo (target : ℕ) : List EndStatement.Instr :=
  samplerCandidateAdvance ++ [.bltz 8 target]


theorem samplerCheckCommit_length (entry skipTarget takeTarget : ℕ) :
    (samplerCheckCommit entry skipTarget takeTarget).length = 206 := by
  simp [samplerCheckCommit, samplerDecisionBlock_length, samplerCommitRewind,
    samplerCommitTraversal_length]

/-- A greedy sampler round finishes with the next candidate table ready
on both routes. Each route provides its own continuation target. -/
def samplerGreedyRound (entry skipTarget takeTarget : ℕ) : List EndStatement.Instr :=
  samplerCheckCommit entry (entry+206) (entry+214) ++
    samplerCandidateAdvanceTo skipTarget ++ samplerCandidateAdvanceTo takeTarget

theorem samplerGreedyRound_length (entry skipTarget takeTarget : ℕ) :
    (samplerGreedyRound entry skipTarget takeTarget).length = 222 := by
  simp [samplerGreedyRound, samplerCheckCommit_length, samplerCandidateAdvanceTo,
    samplerCandidateAdvance]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch




/-- Execution certificates for a sequence of greedy rounds. Each branch
uses the RAM address of its own continuation, and the operation budget
is charged once for each scheduled candidate. -/
inductive SamplerGreedyRAMTrace {C : Type*} [DecidableEq C] {w n : ℕ}
    (P : List EndStatement.Instr) (denominator rate : ℕ) (take : Fin n → C → ℕ)
    (exit t : ℕ) : List C → Vector ℕ n → ℕ → (ℤ → BitVec w) →
      List C → (ℤ → BitVec w) → ℕ → Prop
  | done (current : Vector ℕ n) (m : ℤ → BitVec w) :
      SamplerGreedyRAMTrace P denominator rate take exit t [] current exit m [] m 0
  | step (c : C) (tail : List C) (current : Vector ℕ n) (entry nextEntry : ℕ)
      (m next final : ℤ → BitVec w) (selected : List C) (steps restSteps : ℕ)
      (run : ∀ output, EndStatement.exec P (t+restSteps) nextEntry next = some output →
        EndStatement.exec P (t+restSteps+steps) entry m = some output)
      (rest :
        let skip := Vector.ofFn fun e => current.get e / (denominator-rate+rate*take e c)
        let chosen := Vector.ofFn fun e => skip.get e * take e c
        SamplerGreedyRAMTrace P denominator rate take exit t tail
          (if skip.toList.sum ≤ chosen.toList.sum then skip else chosen)
          nextEntry next selected final restSteps) :
      SamplerGreedyRAMTrace P denominator rate take exit t (c :: tail) current entry m
        (let skip := Vector.ofFn fun e => current.get e / (denominator-rate+rate*take e c)
         let chosen := Vector.ofFn fun e => skip.get e * take e c
         if skip.toList.sum ≤ chosen.toList.sum then selected else c :: selected)
        final (restSteps+steps)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The immutable metadata and changing prior weights of the pure
selector, independent of how the cache digits are stored. -/
structure SamplerScheduleWeight (C : Type*) where
  take : C → ℕ
  weight : ℕ

def SamplerCacheEvent.scheduleWeight {C : Type*} (event : SamplerCacheEvent C) :
    SamplerScheduleWeight C := ⟨event.take,event.weight⟩

def samplerScheduleBranches {C : Type*} [DecidableEq C] (denominator rate cap bound : ℕ)
    (remaining : Finset C) (c : C) (weights : List (SamplerScheduleWeight C)) : ℕ × ℕ :=
  let erased := fun w : SamplerScheduleWeight C =>
    alignedSamplingIntegerTerm (remaining.erase c) denominator rate cap bound w.weight w.take
  ((weights.map erased).sum, (weights.map fun w => w.take c * erased w).sum)

def samplerScheduleUpdate {C : Type*} (c : C) (takeBranch : Bool)
    (weight : SamplerScheduleWeight C) : SamplerScheduleWeight C :=
  { weight with weight := if takeBranch then weight.weight * weight.take c else weight.weight }

def samplerScheduleChoices {C : Type*} [DecidableEq C] (denominator rate cap bound : ℕ) :
    List C → List (SamplerScheduleWeight C) → List Bool
  | [], _ => []
  | c :: rest, weights =>
    let sums := samplerScheduleBranches denominator rate cap bound (c :: rest).toFinset c weights
    let takeBranch := decide (sums.2 < sums.1)
    takeBranch :: samplerScheduleChoices denominator rate cap bound rest
      (weights.map (samplerScheduleUpdate c takeBranch))

/-- Candidate record headers, separately from mutable cache digits. -/
def samplerCandidateHeaders {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (c : C) (record : ℤ) : List (SamplerCacheEvent C) → Prop
  | [] => True
  | e :: es =>
    (m record = BitVec.ofInt w e.base ∧
     m (record+1) = BitVec.ofInt w ((denominator-rate+rate*e.take c : ℕ) : ℤ) ∧
     m (record+2) = BitVec.ofInt w (e.take c)) ∧
    samplerCandidateHeaders denominator rate m c (record+3) es

def samplerScheduleHeaders {C : Type*} {w : ℕ} (denominator rate : ℕ)
    (m : ℤ → BitVec w) (record : ℤ) (events : List (SamplerCacheEvent C)) : List C → Prop
  | [] => True
  | c :: rest =>
    samplerCandidateHeaders denominator rate m c record events ∧
    samplerScheduleHeaders denominator rate m (record+3*(events.length : ℤ)) events rest

/-- One RAM bit per candidate. Both paths return to the same suffix. -/
def samplerScheduleCode (pc : ℕ) (out : ℤ) : ℕ → List EndStatement.Instr
  | 0 => []
  | n+1 =>
    samplerGreedyRound pc (pc+222) (pc+224) ++
      [.sub out out out, .bltz 8 (pc+225), .one out] ++
      samplerScheduleCode (pc+225) (out+1) n










/-- A uniform upper bound for one candidate, independent of its event
multiplicities and the selected branch. -/
def samplerScheduleRoundFuel (layout : SamplerTraversalLayout) (events : ℕ) : ℕ :=
  (7*layout.width+5) +
    (events * (((16*layout.depth+20)*layout.width+8) + (15*layout.width+12) +
      ((15*layout.width+12)*2+6) + 11)+2) +
    (11*layout.width+9) + ((14*layout.width+19)*events+6)+10


/-- Interpret the RAM's output bits as the selected candidate list. -/
def samplerScheduleSelected {C : Type*} : List C → List Bool → List C
  | c :: cs, b :: bs => if b then c :: samplerScheduleSelected cs bs else samplerScheduleSelected cs bs
  | _, _ => []




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The uniform selector uses register 31 for the negative candidate
count and register 32 for the next output bit. The candidate table
cursor and event count retain their existing homes. -/
def samplerUniformHead (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 31 (entry+2), .bltz 8 (entry+230)]

def samplerUniformReturn (entry : ℕ) : List EndStatement.Instr :=
  [.store 32 5, .bltz 8 (entry+227), .store 32 7,
    .add 32 32 7, .add 31 31 7, .bltz 8 entry]

/-- One instruction body is reused for every candidate. Each route
writes its bit through the output pointer and joins the same backedge. -/
def samplerUniformSchedule (entry : ℕ) : List EndStatement.Instr :=
  samplerUniformHead entry ++ samplerGreedyRound (entry+2) (entry+224) (entry+226) ++
    samplerUniformReturn entry

theorem samplerUniformSchedule_length (entry : ℕ) :
    (samplerUniformSchedule entry).length = 230 := by
  simp [samplerUniformSchedule, samplerUniformHead, samplerUniformReturn, samplerGreedyRound_length]

def samplerUniformNext {w : ℕ} (m : ℤ → BitVec w) (out : ℤ) (count : ℕ)
    (take : Bool) (z : ℤ) : BitVec w :=
  if z = 31 then BitVec.ofInt w (-(count : ℤ)+1)
  else if z = 32 then BitVec.ofInt w (out+1)
  else if z = out then BitVec.ofNat w take.toNat else m z





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Expand one candidate-major input pair (cache base, take count) to
the three-word candidate record used by the uniform selector. -/
def samplerEmitTriplet : List EndStatement.Instr :=
  [.load 3 32, .add 32 32 4, .load 2 32, .add 32 32 4,
    .mul 0 36 2, .add 0 37 0,
    .store 34 3, .add 34 34 4, .store 34 0, .add 34 34 4,
    .store 34 2, .add 34 34 4]

def samplerEmitTripletNext {w : ℕ} (m : ℤ → BitVec w) (source dest base : ℤ)
    (denominator rate take : ℕ) (z : ℤ) : BitVec w :=
  if z = 34 then BitVec.ofInt w (dest+3)
  else if z = dest+2 then BitVec.ofInt w take
  else if z = dest+1 then BitVec.ofInt w (denominator-rate+rate*take : ℕ)
  else if z = dest then BitVec.ofInt w base
  else if z = 0 then BitVec.ofInt w (denominator-rate+rate*take : ℕ)
  else if z = 32 then BitVec.ofInt w (source+2)
  else if z = 2 then BitVec.ofInt w take
  else if z = 3 then BitVec.ofInt w base else m z


/-- Candidate-major input order for the fixed record emitter. -/
def samplerScheduleInputRows {C : Type*} (events : List (SamplerCacheEvent C))
    (schedule : List C) : List (ℤ × ℕ) :=
  schedule.flatMap fun c => events.map fun e => (e.base,e.take c)

def samplerEmittedRows {w : ℕ} (denominator rate : ℕ) (m : ℤ → BitVec w)
    (dest : ℤ) : List (ℤ × ℕ) → Prop
  | [] => True
  | row :: rest =>
    (m dest = BitVec.ofInt w row.1 ∧
      m (dest+1) = BitVec.ofInt w (denominator-rate+rate*row.2 : ℕ) ∧
      m (dest+2) = BitVec.ofInt w row.2) ∧
    samplerEmittedRows denominator rate m (dest+3) rest

def samplerEmitRows (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2),.bltz 8 (entry+16)] ++ samplerEmitTriplet ++
    [.add 33 33 4,.bltz 8 entry]






/-- Compute the base Bernoulli factor once, then stream all candidate
headers in the same fixed 17-instruction block, irrespective of counts. -/
def samplerPrepareScheduleHeaders (entry : ℕ) : List EndStatement.Instr :=
  .sub 37 35 36 :: samplerEmitRows (entry+1)

theorem samplerPrepareScheduleHeaders_length (entry : ℕ) :
    (samplerPrepareScheduleHeaders entry).length = 17 := by
  simp [samplerPrepareScheduleHeaders,samplerEmitRows,samplerEmitTriplet]



/-- The same source cursor that streams raw input pairs becomes the
selection output cursor at the end of the input array. -/
def samplerEmitAndSelect (entry : ℕ) : List EndStatement.Instr :=
  samplerPrepareScheduleHeaders entry ++ samplerUniformSchedule (entry+17)

theorem samplerEmitAndSelect_length (entry : ℕ) : (samplerEmitAndSelect entry).length = 247 := by
  simp [samplerEmitAndSelect,samplerPrepareScheduleHeaders_length,samplerUniformSchedule_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Build a contiguous Bernoulli-factor table from the take multipliers.
Registers 32 and 34 are the input and output cursors and 33 is the
negative remaining count. Registers 36 and 37 hold the rate numerator
and its complement in the denominator. -/
def samplerFactorTable (entry : ℕ) : List EndStatement.Instr :=
  [.bltz 33 (entry+2), .bltz 8 (entry+10), .load 2 32, .mul 2 2 36,
    .add 2 2 37, .store 34 2, .add 32 32 4, .add 34 34 4, .add 33 33 4, .bltz 8 entry]



/-- Compute the complement from the runtime denominator and rate
numerator, then build the factor table. -/
def samplerPrepareFactorTable (entry : ℕ) : List EndStatement.Instr :=
  .sub 37 35 36 :: samplerFactorTable (entry+1)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Restore the factor-table start and negative factor count after
writing the factors. Registers 38 and 39 hold these home values. -/
def samplerFactorRewind : List EndStatement.Instr :=
  [.add 32 38 5, .add 33 39 5]

def samplerFactorRewound {w : ℕ} (m : ℤ → BitVec w) (z : ℤ) : BitVec w :=
  if z = 33 then m 39 else if z = 32 then m 38 else m z


/-- Build the factors and multiply the initialized slot in one fixed
program. The take values and the initial radix digits are its inputs. -/
def samplerCacheBuild (entry : ℕ) : List EndStatement.Instr :=
  samplerPrepareFactorTable entry ++ samplerFactorRewind ++ samplerApplyFactors (entry+13)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler

def selectorHighOwnerCacheMailboxRegisters : List ℤ :=
  [4,5,8,14,15,24,30,31,32,33,34,35,36,38,39]

def selectorHighOwnerCacheMailboxWords (source factors table base : ℤ)
    (denominator rate depth scan width count : ℕ) : List ℤ :=
  [1,0,-1,-(scan : ℤ),table+scan-1,((2 : ℕ)^depth : ℕ),base,-(width : ℤ),
    source,-(count : ℤ),factors,denominator,rate,factors,-(count : ℤ)]

def selectorHighOwnerCacheInvoke (entry : ℕ) : List EndStatement.Instr :=
  oracleRestoreHeapCells selectorHighOwnerCacheMailboxRegisters ++ samplerCacheBuild (entry+30)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Fetch the mailbox pointer from a genuine compiled Light local. -/
def selectorHighOwnerCacheCursor (localIdx : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load cADDR cADDR]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Advance a signed compiler-local countdown and revisit the same event
initializer while another event remains. -/
def selectorHighOwnerCacheRepeatAdvance (localIdx loopEntry : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load (cT 0) cADDR, .add (cT 0) (cT 0) cONE,
    .store cADDR (cT 0), .bltz (cT 0) loopEntry]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

def selectorHighOwnerCacheRepeatFuel (tick : ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => 0
  | left+1 => tick start+5+selectorHighOwnerCacheRepeatFuel tick (start+1) left

def selectorHighOwnerCacheRepeatState {w : ℕ} (q localIdx : ℕ) (remaining : ℤ)
    (m : ℤ → BitVec w) : ℤ → BitVec w :=
  Function.update
    (Function.update (Function.update m cADDR (wd w (cStack (q+localIdx)))) (cT 0) (wd w (remaining+1)))
    (cStack (q+localIdx)) (wd w (remaining+1))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- Load the backup cursor into the compiler temporary reserved by the
heap protection wrapper. -/
def selectorHighOwnerCacheBackupLoad (localIdx : ℕ) : List EndStatement.Instr :=
  [.sub cADDR cFP (cPool (2*localIdx)), .load (cT 0) cADDR]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- The raw cache multiplier reached through the live compiler heap. -/
def selectorHighOwnerCacheRawCore (mailboxIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheCursor mailboxIdx ++ selectorHighOwnerCacheInvoke (entry+2)

def selectorHighOwnerCacheProtected (backupIdx mailboxIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheBackupLoad backupIdx ++
    oracleProtectHeap oracleBorrowedCells (selectorHighOwnerCacheRawCore mailboxIdx) (entry+2)

@[simp] theorem selectorHighOwnerCacheRawCore_length (mailboxIdx entry : ℕ) :
    (selectorHighOwnerCacheRawCore mailboxIdx entry).length = 91 := by
  simp [selectorHighOwnerCacheRawCore,selectorHighOwnerCacheCursor,selectorHighOwnerCacheInvoke,
    selectorHighOwnerCacheMailboxRegisters,oracleRestoreHeapCells,samplerCacheBuild,samplerPrepareFactorTable,
    samplerFactorTable,samplerFactorRewind,samplerApplyFactors,samplerApplyFactor_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The fixed event-loop prefix recovers current event, cache slot, and
cover flag from the countdown and shared arrays. The candidate count lives
in slot 29 because the cache prefix returns its mailbox in slot 0. -/
def selectorHighOwnerCacheRepeatArgsBody : Stmt :=
  .set 0 (v 29) ;;
  .set 3 (v 26 +' v 25) ;;
  .set 15 (v 27 +' v 3 *' v 14) ;;
  .set 5 (M (v 28 +' v 3))

def selectorHighOwnerCacheRepeatArgs
    (v0 : ℤ) (count input events event takesAddr : ℕ) (cover : Bool)
    (cap margin eligible fr powDiv bits tmp depth width base powers mailbox factors scan table
      radix backup cacheOrigin coverBase : ℕ) (scratch22 scratch23 scratch24 remaining : ℤ) : List ℤ :=
  [v0,input,events,event,takesAddr,(if cover then 1 else 0),cap,margin,eligible,
    fr,powDiv,bits,tmp,depth,width,base,powers,mailbox,factors,scan,table,radix,
    scratch22,scratch23,scratch24,remaining,events,cacheOrigin,coverBase,count,backup]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOwnerCacheMailboxExprs : List Expr :=
  [k 1,k 0,(k 0 -' k 1),k 0 -' v 8,v 3 +' v 8 -' k 1,v 7,v 4,k 0 -' v 9,
    v 1,k 0 -' v 10,v 2,v 5,v 6,v 2,k 0 -' v 10]

/-- Materialize the signed raw sampler mailbox in the shared Light heap. -/
def selectorHighOwnerCacheMailboxWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerCacheMailboxExprs


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler

def selectorHighOwnerSelectMailboxRegisters : List ℤ :=
  [4,5,7,8,14,15,21,23,24,25,27,28,29,30,31,32,33,34,35,36]

def selectorHighOwnerSelectMailboxWords (layout : SamplerTraversalLayout)
    (denominator rate : ℕ) (source record : ℤ) (events candidates : ℕ) : List ℤ :=
  [1,0,1,-1,-(layout.depth : ℤ),layout.table+layout.depth-1,layout.left,-(layout.width : ℤ),
    ((2 : ℕ)^layout.depth : ℕ),layout.right,record,-(events : ℤ),record,-(events : ℤ),
    -(candidates : ℤ),source,-(events : ℤ)*candidates,record,denominator,rate]

def selectorHighOwnerSelectInvoke (entry : ℕ) : List EndStatement.Instr :=
  oracleRestoreHeapCells selectorHighOwnerSelectMailboxRegisters ++ samplerEmitAndSelect (entry+40)

@[simp] theorem selectorHighOwnerSelectInvoke_length (entry : ℕ) :
    (selectorHighOwnerSelectInvoke entry).length = 287 := by
  simp [selectorHighOwnerSelectInvoke,selectorHighOwnerSelectMailboxRegisters,oracleRestoreHeapCells,
    samplerEmitAndSelect_length]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Equality of the immutable event fields across cache materialization. -/
def selectorHighOwnerSameEvent {C : Type*} (a b : SamplerCacheEvent C) : Prop :=
  a.base = b.base ∧ a.weight = b.weight ∧ a.take = b.take




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Compiler


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler

def selectorHighOwnerSelectCursorInvoke (localIdx entry : ℕ) : List EndStatement.Instr :=
  selectorHighOwnerCacheCursor localIdx ++ selectorHighOwnerSelectInvoke (entry+2)


end APSPResearch

end
