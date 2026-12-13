import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M58
import Submission.M59
import Submission.M60
import Submission.M61
import Submission.M62
import Submission.M63
import Submission.M64

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The existing copy routine reads and writes a contiguous range. -/
theorem oracleLightCopy_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d copyBody a b t)
    (hSrc : OracleWalshInitializedRange r (a.loc 0) (a.loc 2)) :
    ∃ ready, OracleNativeInitializedExec lim P d copyBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 2) := by
  change Exec lim P d (.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3)))) a b t at h
  obtain ⟨ready,hTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) h (ready := r) (by
      intro next live hLoc hKeep hLo hHi
      refine ⟨by trivial,⟨by trivial,?_⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hKeep (hSrc (next.loc 3) hLo hHi)
      · rw [Set.singleton_subset_iff]
        simp only [Expr.val,Op.eval,hLoc 1 (by decide)]
        exact Set.mem_insert _ _)
  exact ⟨ready,hTrack,fun i hi hI => hWrites i hi hI (Set.mem_singleton _)⟩


private def storedPadArgs : List Expr := [v 6,v 2,v 3,v 4,v 1,v 5 +' v 6 *' v 1]


private def packTileRound : Stmt :=
  .set 4 (M (v 1 +' v 3)) ;;
  .ite (k 0 <' v 4)
    (.store (v 2 +' v 3) (M (v 4 -' k 1)))
    (.store (v 2 +' v 3) (k 0))

private theorem packTileRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d packTileRound a b t)
    (hCell : a.loc 1+a.loc 3 ∈ r)
    (hPointer : 0 < a.mem (a.loc 1+a.loc 3).toNat → a.mem (a.loc 1+a.loc 3).toNat-1 ∈ r) :
    OracleNativeInitializedExec lim P d packTileRound a b t r (insert (a.loc 2+a.loc 3) r) ∧
      ∀ z : ℕ, z ≠ (a.loc 2+a.loc 3).toNat → b.mem z = a.mem z := by
  unfold packTileRound at h ⊢
  cases h with | seq hRead hTail =>
  cases hRead with | set hRead =>
  cases hTail with
  | iteTrue hs hc hStore =>
    cases hStore with | store ha hv hf =>
    have hPos : 0 < a.mem (a.loc 1+a.loc 3).toNat := hc
    exact ⟨.seq (.set hRead ⟨⟨trivial,trivial⟩,hCell⟩) (.iteTrue hs hc (by trivial)
      (.store ha hv hf (by trivial) ⟨⟨trivial,trivial⟩,hPointer hPos⟩)),
      fun _ hz => Function.update_of_ne hz ..⟩
  | iteFalse hs hc hStore =>
    cases hStore with | store ha hv hf =>
    exact ⟨.seq (.set hRead ⟨⟨trivial,trivial⟩,hCell⟩) (.iteFalse hs hc (by trivial)
      (.store ha hv hf (by trivial) trivial)),fun _ hz => Function.update_of_ne hz ..⟩

private theorem packTileLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    {count table dst : ℤ} (source : ℤ → ℤ)
    (h : Exec lim P d code a b t)
    (hCode : code = .while (v 3 <' v 0) (packTileRound ;; .set 3 (v 3 +' k 1)))
    (hCount : a.loc 0 = count) (hTable : a.loc 1 = table) (hDst : a.loc 2 = dst)
    (hStart : 0 ≤ a.loc 3) (hTableNonneg : 0 ≤ table) (hDstNonneg : 0 ≤ dst)
    (hSep : table+count ≤ dst ∨ dst+count ≤ table)
    (hRead : OracleWalshInitializedRange r table count)
    (hMap : ∀ i : ℤ, 0 ≤ i → i < count → a.mem (table+i).toNat = source i)
    (hPointer : ∀ i : ℤ, 0 ≤ i → i < count → 0 < source i → source i-1 ∈ r)
    (hPrefix : OracleWalshInitializedRange r dst (a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready ∧
      OracleWalshInitializedRange ready dst count := by
  induction h generalizing r with
  | @whileFalse dep start c step hs hc =>
    cases hCode
    have hh : count ≤ start.loc 3 := by simp only [Cond.Holds,Expr.val,hCount] at hc; omega
    exact ⟨r,.whileFalse hs hc (by trivial),fun i hi hI => hPrefix i hi (by omega)⟩
  | @whileTrue dep start mid _ _ _ _ _ hs hc hRound _ _ ih =>
    cases hCode
    have hI : start.loc 3 < count := by simpa [Cond.Holds,Expr.val,hCount] using hc
    cases hRound with | seq hStep hInc =>
    have hLoc (j : ℕ) (hj : j ≠ 4) :=
      hStep.loc_eq_of_notMem_assigns (y := j) (by simp [packTileRound,Stmt.assigns,hj])
    obtain ⟨hTrack,hFrame⟩ := packTileRound_initialized hStep
      (by simpa [hTable] using hRead (start.loc 3) hStart hI) (by
        intro hPos
        rw [hTable,hMap _ hStart hI] at hPos ⊢
        exact hPointer _ hStart hI hPos)
    cases hInc with | set hInc =>
    obtain ⟨ready,hNext,hOut⟩ := ih rfl
      (by simpa [Function.update_of_ne] using (hLoc 0 (by decide)).trans hCount)
      (by simpa [Function.update_of_ne] using (hLoc 1 (by decide)).trans hTable)
      (by simpa [Function.update_of_ne] using (hLoc 2 (by decide)).trans hDst)
      (by simp [Expr.val,Op.eval,hLoc 3 (by decide)]; omega)
      (hRead.mono hTrack.keeps)
      (by
        intro i hi hLt
        refine (hFrame _ ?_).trans (hMap i hi hLt)
        rw [hDst]
        omega)
      (fun i hi hl hpos => hTrack.keeps (hPointer i hi hl hpos))
      (by
        intro i hi hLt
        simp [Expr.val,Op.eval,hLoc 3 (by decide)] at hLt
        by_cases hNew : i = start.loc 3
        · rw [hNew,← hDst]; exact Set.mem_insert _ _
        · exact hTrack.keeps (hPrefix i hi (by omega)))
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hTrack (.set hInc (by trivial))) hNext,hOut⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The existing packer reads only live table entries and the indicated
operand cells, and initializes the packed operand used by the tile. -/
theorem oracleLightSelectorPackTileOperand_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} (source : ℤ → ℤ)
    (h : Exec lim P d selectorPackTileOperandBody a b t)
    (hTableNonneg : 0 ≤ a.loc 1) (hDstNonneg : 0 ≤ a.loc 2)
    (hSep : a.loc 1+a.loc 0 ≤ a.loc 2 ∨ a.loc 2+a.loc 0 ≤ a.loc 1)
    (hRead : OracleWalshInitializedRange r (a.loc 1) (a.loc 0))
    (hMap : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → a.mem (a.loc 1+i).toNat = source i)
    (hPointer : ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → 0 < source i → source i-1 ∈ r) :
    ∃ ready, OracleNativeInitializedExec lim P d selectorPackTileOperandBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 0) := by
  unfold selectorPackTileOperandBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hs =>
  cases hRet with | set hr =>
  obtain ⟨ready,hTrack,hOut⟩ := packTileLoop_initialized source hLoop rfl rfl rfl rfl
    (by simp [Expr.val]) hTableNonneg hDstNonneg hSep hRead hMap hPointer
    (by intro i hLo hHi; simp [Expr.val] at hHi; omega)
  exact ⟨ready,.seq (.seq (.set hs trivial) hTrack) (.set hr trivial),hOut⟩


private def tensorRowStep (pCopy : ℕ) : Stmt :=
  .ite (k 0 <' v 6 +' v 8)
    (.call pCopy [v 1,v 2,v 2 +' (v 6 +' v 8) *' v 1,v 7 +' v 8 *' v 4] 9)
    .skip




private def tensorStageArgs : List Expr := [v 1,v 2,v 3,v 4,v 5,v 6]


private def tensorGenerateStep (pStage : ℕ) : Stmt :=
  .call pStage [v 1,v 2,v 6,v 5,v 7,v 8] 10 ;;
  .set 6 (v 6 *' (v 1 *' v 2)) ;;
  .set 7 (v 7 *' v 1) ;;
  .set 8 (v 8 *' v 2)






private def sharedRootJobExpr (i : ℕ) : Expr := M (v 3 +' k i)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Project one live tile's packed five-word records
`[localRow,localCol,copy,side,degree]` into the dispatcher ABI. The
result ID is derived from the ragged interval and the read offset from
the paired-radix inverse map. -/
def selectorLowGroupedRouteBody : Stmt :=
  .for 7 (v 0) (
    .set 8 (v 1 +' k 5 *' v 7) ;;
    .set 9 (M (v 8)) ;;
    .set 10 (M (v 8 +' k 1)) ;;
    .set 11 (M (v 2 +' (k 2 *' M (v 8 +' k 2) +' M (v 8 +' k 3))) +' M (v 8 +' k 4)) ;;
    .store (v 3 +' v 7) (v 11) ;;
    .store (v 4 +' v 11) (M (v 5 +' (v 9 *' v 6 +' v 10)))) ;;
  .set 0 (v 0)

def selectorLowGroupedRouteTime (count : ℕ) : ℕ := 160*count+25


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Build the output-axis tensor inverse once per tile, then project the
live request records. Ragged interval starts are shared across tiles. -/
def selectorLowGroupedRouteBuildBody (pMap pInv pRoute : ℕ) : Stmt :=
  .call pMap [v 0,v 1,v 2,v 3,k 0,v 5] 12 ;;
  .call pInv [v 4,k 0,v 5,v 6] 12 ;;
  .call pRoute [v 7,v 8,v 9,v 10,v 11,v 6,v 3] 0

def selectorLowGroupedRouteBuildTime (a b n count : ℕ) : ℕ :=
  selectorTensorMapGenerateTime a b n + selectorTensorInverseMapTime ((a*b)^n) +
    selectorLowGroupedRouteTime count + 130


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Finish a live full-fold route record after decoding its original
coefficient source rank. The first two cells hold tile-local ranks. -/
def selectorLowGroupedRouteTailBody : Stmt :=
  .store (v 0 +' k 2) (v 1) ;;
  .store (v 0 +' k 3) (v 2) ;;
  .store (v 0 +' k 4) (v 3) ;;
  .set 0 (k 0)


/-- Derive row and column offsets from the physical tile starts, then
decode the full-fold source rank to finish the packed route row.
ABI: [dst,globalRow,globalCol,rowStart,colStart,rank,span,fr,powers,bits,tmp]. -/
def selectorLowGroupedRouteRecordBody (pDecode : ℕ) : Stmt :=
  .store (v 0) (v 1 -' v 3) ;;
  .store (v 0 +' k 1) (v 2 -' v 4) ;;
  .call pDecode [v 5,v 6,k 1,v 7,v 8,v 9,v 10,v 0] 0

def selectorLowGroupedRouteRecordTime (rank span bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank span bits+selectorNatDivmodTime (rank/span) 2 bits+
    selectorNatDivmodTime (rank%span) 1 bits+270




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Drive the native route record producer directly from a sorted bucket
of original source ranks. The two global rank tables are indexed by that
original rank. Context layout:
`[ids,rowRanks,colRanks,rowStart,colStart,span,fr,powers,bits,tmp]`. -/
def selectorLowGroupedRouteRecordLoadBody (pRecord : ℕ) : Stmt :=
  .set 3 (M (M (v 0) +' v 1)) ;;
  .call pRecord [v 2,M (M (v 0 +' k 1) +' v 3),M (M (v 0 +' k 2) +' v 3),
    M (v 0 +' k 3),M (v 0 +' k 4),v 3,M (v 0 +' k 5),M (v 0 +' k 6),
    M (v 0 +' k 7),M (v 0 +' k 8),M (v 0 +' k 9)] 0

def selectorLowGroupedRouteRecordLoadTime (rank span bits : ℕ) : ℕ :=
  selectorLowGroupedRouteRecordTime rank span bits+160



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- A tile starts where the representative's rank minus remainder lies. -/
def selectorLowTileOrigin (rank side : ℕ) : ℕ := rank-rank%side





/-- Recover tile origins from an occupied-bucket representative's two
axis ranks. Only two remainders are required. -/
def selectorLowTileOriginsBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 2,v 4] 6 ;;
  .call pMod [v 1,v 3,v 4] 7 ;;
  .store (v 5) (v 0 -' v 6) ;;
  .store (v 5 +' k 1) (v 1 -' v 7) ;;
  .set 0 (k 0)

def selectorLowTileOriginsTime (row col height width : ℕ) : ℕ :=
  emodTime row height+emodTime col width+110


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Route context built from the representative of a nonempty bucket.
Load the group's chosen height and width and write the ten fields
consumed by the checked route-record sweep. -/
def selectorLowTileRouteContextBody (pOrigins : ℕ) : Stmt :=
  .set 11 (M (v 0)) ;;
  .set 12 (M (v 1 +' v 11)) ;;
  .set 13 (v 4 +' k 4 *' v 12) ;;
  .call pOrigins [M (v 2 +' v 11),M (v 3 +' v 11),M (v 13 +' k 1),M (v 13 +' k 2),
    v 6,v 10 +' k 3] 14 ;;
  .store (v 10) (v 0) ;;
  .store (v 10 +' k 1) (v 2) ;;
  .store (v 10 +' k 2) (v 3) ;;
  .store (v 10 +' k 5) (v 5) ;;
  .store (v 10 +' k 6) (v 6) ;;
  .store (v 10 +' k 7) (v 7) ;;
  .store (v 10 +' k 8) (v 8) ;;
  .store (v 10 +' k 9) (v 9) ;;
  .set 0 (v 12)

def selectorLowTileRouteContextTime (row col height width : ℕ) : ℕ :=
  selectorLowTileOriginsTime row col height width+230


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- For one occupied bucket, initialize its route context, decode its
rank records in stable order, and write native request IDs and offsets.
The same context, records, and inverse-map scratch can be reused. -/
def selectorLowTileRoutePipelineBody (pContext pRecords pRoute : ℕ) : Stmt :=
  .call pContext [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 23 ;;
  .call pRecords [v 10,v 11,v 12,k 5,k 0] 23 ;;
  .call pRoute [v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 12,v 11,v 13,v 14,v 15] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

private def selectorLowTileBucketRouteExpr (i : ℕ) : Expr :=
  if i = 0 then v 2 else if i = 12 then v 3
  else M (v 4 +' k (if i < 12 then i-1 else i-2))

/-- The sorted bucket visitor supplies original-ID span and bucket count.
Read the remaining route-pipeline arguments from the selected tile's
21-word configuration row. -/
def selectorLowTileBucketRouteBody (pPipeline : ℕ) : Stmt :=
  .set 4 (v 0 +' k 21 *' v 1) ;;
  .call pPipeline ((List.range 23).map selectorLowTileBucketRouteExpr) 0

def selectorLowTileBucketRouteArgs (μ : ℕ → ℤ) (config tile ids count : ℕ) : List ℤ :=
  (List.range 23).map fun i => if i = 0 then (ids : ℤ) else if i = 12 then (count : ℤ)
    else μ (config+21*tile+(if i < 12 then i-1 else i-2))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowTileArenaBucketExpr (i : ℕ) : Expr :=
  if i = 14 then v 1 else M (v 0 +' k (if i < 14 then i else i-1))

/-- The sorted occupied-bucket visitor supplies the live count at
runtime. Arena metadata and both raw dispatcher rows use that same
count through the existing preparation entrypoint. -/
def selectorLowTileArenaBucketBody (pPrepare : ℕ) : Stmt :=
  .call pPrepare ((List.range 20).map selectorLowTileArenaBucketExpr) 0

def selectorLowTileArenaBucketArgs (μ : ℕ → ℤ) (config count : ℕ) : List ℤ :=
  (List.range 20).map fun i => if i = 14 then (count : ℤ)
    else μ (config+(if i < 14 then i else i-1))

/-- Remove the dynamic count from the static arena argument record. -/
def SelectorTileScheduledJob.bucketArenaConfig {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch row : ℕ) : List ℤ :=
  (J.prepareArgs scratch row).take 14 ++ (J.prepareArgs scratch row).drop 15

@[simp] theorem SelectorTileScheduledJob.prepareArgs_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch row : ℕ) :
    (J.prepareArgs scratch row).length = 20 := rfl

@[simp] theorem SelectorTileScheduledJob.bucketArenaConfig_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch row : ℕ) :
    (J.bucketArenaConfig scratch row).length = 19 := rfl




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- A dispatchable tile's route arrays, produced from the sorted bucket. -/
structure SelectorTileScheduledJob.LightRouted {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) : Prop where
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j




/-- Execute the occupied bucket route, count-injected arena preparation,
and the paired operand builders in one call. -/
def selectorLowGroupedTileReadyBody (pBucket pArena pOperands : ℕ) : Stmt :=
  .call pBucket [v 0,v 1,v 2,v 3] 7 ;;
  .call pArena [v 4,v 3] 7 ;;
  .call pOperands [v 5,v 6] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the two distinct power tables and invoke the fixed decoder. -/
def selectorHighOwnerCatalogDecodeSetupBody (pPow pDecode : ℕ) : Stmt :=
  .call pPow [v 6,v 7,k 2] 9 ;;
  .call pPow [v 3,v 1,v 4] 9 ;;
  .call pDecode [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

def selectorHighOwnerCatalogDecodeSetupTime (count size V bits : ℕ) : ℕ :=
  powTableTime bits+powTableTime size+selectorHighOwnerCatalogDecodeBatchTime count size V bits+45


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



/-- Pass the actual compacted rank count into the catalog decoder. -/
def selectorHighOwnerSampledDecodeBody (pCompact pDecode : ℕ) : Stmt :=
  .call pCompact [v 0,v 1,v 2,v 3,k 1] 11 ;;
  .call pDecode [v 11,v 4,v 2,v 5,v 6,v 7,v 8,v 9,v 10] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp

/-- Compute the live request count for every tile from the sorted
bucket directory. Zero counts become absent entries in the compactor. -/
def selectorLowOccupiedTileCountsBody : Stmt :=
  .for 3 (v 0) (
    .store (v 2 +' v 3) (M (v 1 +' v 3 +' k 1) -' M (v 1 +' v 3))) ;;
  .set 0 (k 0)


/-- Materialize the list of occupied dense tile keys and retain each
tile's request count. The list is in the stable sort's key order. -/
def selectorLowOccupiedTilesBody (pCounts pCompact : ℕ) : Stmt :=
  .call pCounts [v 0,v 1,v 2] 5 ;;
  .call pCompact [v 2,v 0,v 3,v 4,k 1] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowTileCompactArenaExpr (i : ℕ) : Expr :=
  if i = 7 then v 1 +' k 11 *' v 2
  else if i = 14 then v 3
  else M (v 0 +' k (if i < 7 then i else if i < 14 then i-1 else i-2))

/-- Prepare the raw arena for one occupied tile. Insert its live
request count and its compact descriptor row, computed from the
occupied ordinal and the shared dispatch table base. -/
def selectorLowTileCompactArenaBody (pPrepare : ℕ) : Stmt :=
  .call pPrepare ((List.range 20).map selectorLowTileCompactArenaExpr) 0

def selectorLowTileCompactArenaArgs (μ : ℕ → ℤ) (config base ordinal count : ℕ) : List ℤ :=
  (List.range 20).map fun i => if i = 7 then ((base+11*ordinal : ℕ) : ℤ)
    else if i = 14 then (count : ℤ)
    else μ (config+(if i < 7 then i else if i < 14 then i-1 else i-2))

def SelectorTileScheduledJob.compactArenaConfig {w : ℕ} (J : SelectorTileScheduledJob w)
    (scratch : ℕ) : List ℤ :=
  let all := J.prepareArgs scratch 0
  all.take 7 ++ (all.drop 8).take 6 ++ all.drop 15

@[simp] theorem SelectorTileScheduledJob.compactArenaConfig_length {w : ℕ}
    (J : SelectorTileScheduledJob w) (scratch : ℕ) :
    (J.compactArenaConfig scratch).length = 18 := rfl



/-- Execute the occupied bucket route, count-injected arena preparation,
and the paired operand builders in one call. -/
def selectorLowGroupedTileCompactReadyBody (pBucket pArena pOperands : ℕ) : Stmt :=
  .call pBucket [v 0,v 1,v 2,v 3] 9 ;;
  .call pArena [v 4,v 5,v 6,v 3] 9 ;;
  .call pOperands [v 7,v 8] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def weightRow : Expr := v 0 +' k 4 *' v 4
private def weightA : Expr := M (weightRow +' k 2)
private def weightB : Expr := M (weightRow +' k 3)
private def weightUpdate : Expr :=
  v 3 *' (k 1 -' k 2 *' M (weightRow +' k 1) *' (weightA +' weightB -' weightA *' weightB))




private def finalGatherExpr : Expr :=
  v 4 +' M (v 2 +' v 5) *' M (v 3 +' M (v 1 +' v 5))




private def panelArgs (reg count : ℕ) : List Expr :=
  (List.range count).map fun i => M (v reg +' k i)









private def sparseExtendStep : Stmt :=
  .store (v 2 +' v 7) (M (v 0 +' v 7) +' v 5) ;;
  .store (v 3 +' v 7) (M (v 1 +' v 7) *' v 6)



private def sparseLayerArgs : List Expr :=
  [v 0,v 1,v 2 +' v 8 *' v 4,v 3 +' v 8 *' v 4,v 4,M (v 6 +' v 8),M (v 7 +' v 8)]


private def sparseDescriptor : Expr := v 5 +' k 3 *' v 9
private def sparseScheduleArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 6,v 10,M (sparseDescriptor +' k 1),M (sparseDescriptor +' k 2)]
def oracleLightSparseScheduleStep (pLayer : ℕ) : Stmt :=
  .set 10 (M sparseDescriptor) ;;
  .call pLayer sparseScheduleArgs 13 ;;
  .set 11 (v 0) ;; .set 12 (v 1) ;; .set 0 (v 2) ;; .set 1 (v 3) ;;
  .set 2 (v 11) ;; .set 3 (v 12) ;; .set 6 (v 6 *' v 10)





private def coordinateAxisArgs (opposite : Bool) : List Expr :=
  [v 1 +' k 5 *' v 2,k (if opposite then 1 else 0),
    M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3),v 3]

private def coordinateAxisLoop (pRow : ℕ) (opposite : Bool) : Stmt :=
  .while (k 0 <' v 2)
    (.set 2 (v 2 -' k 1) ;;
     .set 4 (v 0 +' k 4 *' v 2) ;;
     .call pRow (coordinateAxisArgs opposite) 5 ;;
     .set 3 (k (selectorLowCoordinateRadix opposite) *' v 3))




private def coordinateFlagsArgs : List Expr :=
  [v 1 +' k 4 *' v 3,M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3)]

private def coordinateFlagsStep (pLocal : ℕ) : Stmt :=
  .set 4 (v 0 +' k 4 *' v 3) ;; .call pLocal coordinateFlagsArgs 5





private def localSupportStep : Stmt :=
  .set 7 (M (v 0 +' v 5)) ;;
  .ite (v 7 =' k 0) .skip
    (.store (v 2 +' v 6) (v 5 *' v 4) ;;
     .store (v 3 +' v 6) (v 7) ;;
     .set 6 (v 6 +' k 1))







private def supportRecordArgs : List Expr := (List.range 8).map fun i => v (i+1)



private def supportWindowField (offset : ℕ) : Expr :=
  M (v 1 +' k 5 *' v 6 +' k offset)
def oracleLightSupportWindowArgs : List Expr :=
  [M (v 1 +' k 5 *' v 6),v 2,supportWindowField 1,supportWindowField 2,
    v 3 +' k 4 *' v 6,v 4 +' k 4 *' v 6,supportWindowField 3,supportWindowField 4,v 5 +' k 3 *' v 6]







private def concreteSparseState
    (rankA weightA rankB weightB dim descriptors : ℕ)
    (count : ℕ → ℕ) (stable : (ℕ → ℤ) → Prop) (state : State) : Prop :=
  ∃ i : ℕ, i ≤ dim ∧ state.loc 9 = (i : ℤ) ∧ state.loc 4 = (dim : ℤ) ∧
    state.loc 5 = (descriptors : ℤ) ∧ state.loc 6 = (count i : ℤ) ∧
    state.loc 0 = ((selectorLowPrivateBuffers rankA rankB i).1 : ℤ) ∧
    state.loc 1 = ((selectorLowPrivateBuffers weightA weightB i).1 : ℤ) ∧
    state.loc 2 = ((selectorLowPrivateBuffers rankA rankB i).2 : ℤ) ∧
    state.loc 3 = ((selectorLowPrivateBuffers weightA weightB i).2 : ℤ) ∧ stable state.mem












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

/-- A packed-mask request and its selected channel and degree describe
the same canonical coefficient job as the key sweep. -/
def SelectorLowPackedMaskRequest.toCanonicalJob {M k : ℕ}
    (q : SelectorLowPackedMaskRequest k) (src degree : ℕ)
    (channel : Finset (LowRunSite M)) : SelectorLowCanonicalJobSpec M k where
  src := src
  degree := degree
  inside := q.inside
  insideDecidable := q.insideDecidable
  cap := q.cap
  group := lowWindowMixedGroupKey q.inside q.labels
  slot := q.slot
  channel := channel



private def selectorLowGatherJobRecordExprs : List Expr :=
  [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 9 +' v 10,v 9 +' k 2 *' v 10,v 9 +' k 3 *' v 10,
    v 9 +' v 10,v 11,v 12 *' v 13,v 14,v 13,v 15,v 16]

/-- Derive the ping-pong bases and the root volume while emitting a row.
The input consists of the output base, the shared arena and root scalars,
then the three request-specific channel scalars. -/
def selectorLowGatherJobRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowGatherJobRecordExprs

def selectorLowGatherJobRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowGatherJobRecordExprs


private def selectorLowGatherJobSharedExprs : List Expr :=
  (List.range 13).map fun i => M (v 0 +' k i)

private def selectorLowGatherJobChannelExprs : List Expr :=
  (List.range 3).map fun i => M (v 3 +' k i)

/-- The shared input is thirteen common argument words followed by the
pointer to a three-word-per-request channel table. -/
def selectorLowGatherJobRecordLoadBody (pRow : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 13) +' k 3 *' v 1) ;;
  .call pRow (v 2::(selectorLowGatherJobSharedExprs ++ selectorLowGatherJobChannelExprs)) 0


def SelectorLowCanonicalJobArena.gatherCommons {lim : Limits} {k : ℕ} {keep : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep) (src base rootCount stride : ℕ) : List ℤ :=
  [src,A.flags,A.input,k,A.scratch,A.ranks,A.localWeights,A.descriptors,A.arena,A.capacity,
    base,rootCount,stride]

def SelectorLowCanonicalJobSpec.gatherChannel {M k : ℕ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) : List ℤ :=
  [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,q.channelFactor right]

def selectorLowGatherJobRecordsTime (count : ℕ) : ℕ :=
  count*(selectorLowGatherJobRecordTime+225)+5


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowOppositeFactorPrefix (rare : ℕ → Bool) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, if rare i then 1 else 2



/-- Compute the common-opposite scale from its packed Horner word.
The scan subtracts each set high bit, or doubles the scale for an
unset bit. It never writes memory. ABI `[packed,dim,powers]`. -/
def selectorLowPackedOppositeFactorBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1)
    (.set 5 (M (v 2 +' (v 1 -' (v 4 +' k 1)))) ;;
      .ite (v 0 <' v 5) (.set 3 (k 2 *' v 3)) (.set 0 (v 0 -' v 5))) ;;
  .set 0 (v 3)

def selectorLowPackedOppositeFactorTime (dim : ℕ) : ℕ := 55*dim+30



def selectorLowOppositeRareBit {M : ℕ} (right : Bool) (channel : Finset (LowRunSite M))
    (i : ℕ) : Bool :=
  if hi : i<M then decide ((if right then Sum.inl ⟨i,hi⟩ else Sum.inr ⟨i,hi⟩) ∈ channel) else false

/-- Read the factor of a packed opposite mask and write the compact
channel record, preserving all other cells. ABI
`[normalRank,degree,oppositeRank,powers,dim,dst]`. -/
def selectorLowPackedChannelRecordBody (pFactor : ℕ) : Stmt :=
  .call pFactor [v 2,v 4,v 3] 6 ;;
  .store (v 5) (v 0) ;;
  .store (v 5 +' k 1) (v 1) ;;
  .store (v 5 +' k 2) (v 6)

def selectorLowPackedChannelRecordTime (dim : ℕ) : ℕ :=
  selectorLowPackedOppositeFactorTime dim+45


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The source words of a channel request, including the packed mask of
the opposite half. The factor itself is computed by the job. -/
def SelectorLowCanonicalJobSpec.packedChannelArgs {M k : ℕ}
    (q : SelectorLowCanonicalJobSpec M k) (right : Bool) : List ℤ :=
  [(selectorLowPrivateChannelRank (q.normalRare right)).val,q.degree,
    ((selectorLowPackedCoordinateLane (selectorLowOppositeRareBit right q.channel) M : ℕ) : ℤ)]

/-- Load a request's packed masks from the source table named by context.
Context stores `[source,powers,dim]`; the sweep supplies `[context,row,dst]`. -/
def selectorLowPackedChannelJobBody (pRecord : ℕ) : Stmt :=
  .set 3 (M (v 0) +' k 3 *' v 1) ;;
  .call pRecord [M (v 3),M (v 3 +' k 1),M (v 3 +' k 2),
    M (v 0 +' k 1),M (v 0 +' k 2),v 2] 0

def selectorLowPackedChannelJobTime (dim : ℕ) : ℕ :=
  selectorLowPackedChannelRecordTime dim+90


def selectorLowPackedChannelBatchTime (dim count : ℕ) : ℕ :=
  count*(selectorLowPackedChannelJobTime dim+55)+5


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedFactorRound : Stmt :=
  .set 5 (M (v 2 +' (v 1 -' (v 4 +' k 1)))) ;;
  .ite (v 0 <' v 5) (.set 3 (k 2 *' v 3)) (.set 0 (v 0 -' v 5))










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowPackedBucketMemory (μ : ℕ → ℤ) (cfg ids start count : ℕ) :=
  Function.update (Function.update μ (cfg+62) (((ids+start : ℕ) : ℤ))) (cfg+63) (count : ℤ)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedBucketRowCopyArgs (width : ℕ) : List Expr :=
  [v 2 +' k width *' M (v 0 +' v 4),v 3 +' k width *' v 4,k width]

/-- Gather selected fixed-width records from the source table in bucket order. -/
def selectorLowPackedBucketRowsBody (pCopy width : ℕ) : Stmt :=
  .for 4 (v 1) (.call pCopy (packedBucketRowCopyArgs width) 5) ;;
  .set 0 (k 0)




def selectorLowPackedBucketRowsTime (width count : ℕ) : ℕ :=
  count*(copyTime width+65)+20





/-- Gather the key and channel records for the same stable bucket slice. -/
def selectorLowGatherPackedBucketBody (pKeys pChannels : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3] 6 ;;
  .call pChannels [v 0,v 1,v 4,v 5] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def gatheredPackedPhaseOffsets : List ℕ := [62,63,79,68,80,81]

private def gatheredPackedPhaseExprs : List Expr :=
  gatheredPackedPhaseOffsets.map fun i => M (v 0 +' k i)

def selectorLowGatheredPackedPhaseArgs (μ : ℕ → ℤ) (cfg : ℕ) : List ℤ :=
  gatheredPackedPhaseOffsets.map fun i => μ (cfg+i)

/-- Gather both packed input tables before entering the installed planner.
Slots 79 and 80 name the source tables. Slot 81 names the compact channel table. -/
def selectorLowGatheredPackedPhaseBody (pGather pBatch : ℕ) : Stmt :=
  .call pGather gatheredPackedPhaseExprs 3 ;;
  .call pBatch [v 0,v 1,v 2] 0






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate




namespace SelectorLowPackedMaskRequest

noncomputable def keyInput {k : ℕ} (q : SelectorLowPackedMaskRequest k) (scratch : ℕ) :
    SelectorLowPackedKeyInput k :=
  SelectorLowPackedKeyInput.ofMasks scratch q.inside q.cap q.labels q.slot


end SelectorLowPackedMaskRequest

/-- The descriptor and every backing range are available together. -/
structure SelectorLowPackedKeySourceReady {k : ℕ} (q : SelectorLowPackedKeyInput k)
    (mem : ℕ → ℤ) (live : Set ℤ) (addr powers radices : ℕ) : Prop where
  descriptor : Seg mem addr (q.args powers radices)
  descriptorLive : OracleWalshInitializedRange live addr 8
  loaded : q.Loaded mem
  labelsA : OracleWalshInitializedRange live q.labelsA (k+k : ℕ)
  labelsB : OracleWalshInitializedRange live q.labelsB (k+k : ℕ)
  window : OracleWalshInitializedRange live q.window (k+k : ℕ)
  sites : OracleWalshInitializedRange live q.sites q.slots








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



private def rankedLowDecodeRound (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,M (v 1 +' v 8),v 2,v 3,v 4,v 6] 9 ;;
  .set 0 (M (v 6)) ;;
  .store (v 5 +' v 8) (v 9)






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def lowVisitBucketCondition : Cond := M (v 1 +' v 4) <' M (v 1 +' v 4 +' k 1)

private def lowVisitBucketArguments : List Expr :=
  [v 3,v 4,v 2 +' M (v 1 +' v 4),M (v 1 +' v 4 +' k 1) -' M (v 1 +' v 4)]

private def lowVisitBucketRound (pTile : ℕ) : Stmt :=
  .ite lowVisitBucketCondition (.call pTile lowVisitBucketArguments 5) .skip ;;
  .set 4 (v 4 +' k 1)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

private def lowRestoreAddr : Expr := v 3 +' M (v 0 +' v 4)
private def lowRestoreValue : Expr := M (v 2 +' v 4)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light CountSort ThreeSumApsp

private def countSortFixed (A : CountSort.Args) (i : ℕ) (s : State) : Prop :=
  ∃ (c p : ℤ), s = A.state i c p s.mem

/-- Initialize the complete adaptive bucket count block before any read. -/
theorem oracleLightCountSortZero_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (h : Exec lim P d csZero (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csZero (A.state idx c p μ) out t r ready ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ OracleWalshInitializedRange live A.cnt i
  unfold csZero at h ⊢
  obtain ⟨ready,hTrack,_,hLive⟩ := oracleNativeFor_initialized (m := A.nb+1) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,
      by intro i hi hi'; simp at hi'; omega⟩ (fun i s live hInv => by
        obtain ⟨c,p,hs⟩ := hInv.1
        have hl := congrArg State.loc hs
        simp [frame,Expr.val,Op.eval,Nat.cast_add,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hMem := hInv.2
      have hLocState := congrArg State.loc hState
      cases hRun with | store hA hV hFit =>
      have hTrack := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by trivial)
      refine ⟨_,hTrack,⟨c,p,?_⟩,?_⟩
      · conv_lhs => rw [hState]
        simp [Expr.val,Op.eval,Nat.cast_add,update_frame_setLocal,hLocState,frame]
      · intro i hi hi'
        have he : (v Cnt +' v Idx).val before = (A.cnt : ℤ)+j := by
          simp [Expr.val,Op.eval,hLocState,frame]
        by_cases hI : i = j
        · rw [hI,← he]
          exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (hMem i hi (by omega)))
  exact ⟨ready,hTrack,hLive⟩


theorem oracleLightCountSortPrefix_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (hLive : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csPrefix (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csPrefix (A.state idx c p μ) out t r ready ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ r ⊆ live
  unfold csPrefix at h ⊢
  obtain ⟨ready,hTrack,_,hKeep⟩ := oracleNativeFor_initialized (m := A.nb) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,Set.Subset.rfl⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hLoc := congrArg State.loc hState
      have hPrev : (A.cnt : ℤ)+j ∈ live := hInv.2 (hLive j (by positivity) (by omega))
      have hCurrent : (A.cnt : ℤ)+j+1 ∈ live := by
        have he : (A.cnt : ℤ)+j+1 = (A.cnt : ℤ)+((j+1 : ℕ) : ℤ) := by omega
        rw [he]
        exact hInv.2 (hLive (j+1 : ℕ) (by positivity) (by omega))
      cases hRun with | store hA hV hFit =>
      have hStep := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by
          refine ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
          · simpa [Expr.val,Op.eval,hLoc,frame] using hCurrent
          · simpa [Expr.val,Op.eval,hLoc,frame] using hPrev)
      refine ⟨_,hStep,⟨c,p,?_⟩,hInv.2.trans (Set.subset_insert ..)⟩
      conv_lhs => rw [hState]
      simp [Expr.val,Op.eval,Nat.cast_add,update_frame_setLocal,hLoc,frame])
  exact ⟨ready,hTrack,hLive.mono hKeep⟩

private theorem countSortShiftLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {code : Stmt}
    (h : Exec lim P d code a b t)
    (hCode : code = .while (k 0 <' v Idx)
      (.store (v Cnt +' v Idx) (M (v Cnt +' v Idx -' k 1)) ;; .set Idx (v Idx -' k 1)))
    (nb : ℤ) (hIndex : a.loc Idx ≤ nb)
    (hLive : OracleWalshInitializedRange r (a.loc Cnt) (nb+1)) :
    ∃ ready, OracleNativeInitializedExec lim P d code a b t r ready := by
  induction h generalizing r with
  | whileFalse hs hc => cases hCode; exact ⟨r,.whileFalse hs hc (by trivial)⟩
  | @whileTrue dep before mid after c body work rest hs hc hRound _ _ ih =>
    cases hCode
    have hPos : 0 < before.loc Idx := hc
    have hAddress : before.loc Cnt+before.loc Idx-1 ∈ r := by
      have he : before.loc Cnt+before.loc Idx-1 = before.loc Cnt+(before.loc Idx-1) := by omega
      rw [he]
      exact hLive (before.loc Idx-1) (by omega) (by omega)
    cases hRound with | seq hStore hSet =>
    cases hStore with | store hA hV hFit =>
    cases hSet with | set hSet =>
    let live := insert (before.loc Cnt + before.loc Idx) r
    obtain ⟨ready,hTail⟩ := ih (r := live) rfl
      (by simp [Expr.val,Op.eval]; omega) (by
        simpa [Function.update_of_ne] using hLive.mono (Set.subset_insert (before.loc Cnt+before.loc Idx) r))
    have hStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := r)
      hA hV hFit (by trivial) (by
        exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,hAddress⟩)
    exact ⟨ready,.whileTrue hs hc (by trivial) (.seq hStore (.set hSet (by trivial))) hTail⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

theorem oracleLightCountSortShift_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (hLive : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csShift (A.state idx c p μ) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csShift (A.state idx c p μ) out t r ready := by
  unfold csShift at h ⊢
  cases h with | seq hInit h =>
  cases h with | seq hLoop hEnd =>
  cases hInit with | set hInit =>
  obtain ⟨ready,hTrace⟩ := countSortShiftLoop_initialized hLoop rfl A.nb
    (by simp [Expr.val,frame]) (by simpa [Nat.cast_add] using hLive)
  cases hEnd with | store hA hV hFit =>
  exact ⟨_,.seq (.set hInit (by trivial)) (.seq hTrace (.store hA hV hFit (by trivial) (by trivial)))⟩


private theorem countSortKey_reads
    {lim : Limits} {A : CountSort.Args} {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {live : Set ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    {i : ℕ} (hi : i < A.n) (c p : ℤ)
    (hSrc : OracleWalshInitializedRange live A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ live) :
    OracleNativeExpressionReads (A.state i c p mem) live csKey := by
  have hItem := pre.item same hi
  have hRead : mem ((A.src : ℤ)+(i : ℤ)).toNat = (it i : ℤ) := by
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hItem
  unfold csKey
  refine ⟨⟨⟨trivial,⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩⟩,trivial⟩,?_⟩
  · exact hSrc i (by positivity) (by exact_mod_cast hi)
  · simpa [Expr.val,Op.eval,frame,hRead,hItem,CountSort.Args.keyCell,Nat.cast_add,Nat.cast_mul]
      using hKeys i hi

theorem oracleLightCountSortCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (hCnt : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csCount (A.state idx c p mem) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csCount (A.state idx c p mem) out t r ready := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ A.Same μ s.mem ∧ r ⊆ live
  unfold csCount at h ⊢
  obtain ⟨ready,hTrack,_⟩ := oracleNativeFor_initialized (m := A.n) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,same,Set.Subset.rfl⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨c,p,hState⟩ := hInv.1
      have hLoc := congrArg State.loc hState
      have hKey : csKey.val before = (kf j : ℤ) := by
        have hVal := (csKey_gives pre hInv.2.1 hj c p).2
        rwa [← hState] at hVal
      have hCell : (v Cnt +' csKey +' k 1).val before = (A.cnt : ℤ)+kf j+1 := by
        change before.loc Cnt+csKey.val before+1 = _
        rw [hKey]
        simp [frame,hLoc]
      have hAddrNat : ((A.cnt : ℤ)+(kf j : ℤ)+1).toNat = A.cnt+(kf j+1) := by omega
      have hLt := pre.keyLt j hj
      have hReadCell : (A.cnt : ℤ)+kf j+1 ∈ live := by
        have he : (A.cnt : ℤ)+kf j+1 = (A.cnt : ℤ)+((kf j+1 : ℕ) : ℤ) := by omega
        rw [he]
        exact hInv.2.2 (hCnt (kf j+1 : ℕ) (by positivity) (by omega))
      have hReadKey : OracleNativeExpressionReads before live csKey := by
        let hR := countSortKey_reads pre hInv.2.1 hj c p (hSrc.mono hInv.2.2)
          (fun j hj => hInv.2.2 (hKeys j hj))
        rwa [← hState] at hR
      cases hRun with | seq hSet hStore =>
      cases hSet with | set hSet =>
      cases hStore with | store hA hV hFit =>
      have hStep := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
        hA hV hFit (by trivial) (by
          refine ⟨⟨trivial,?_⟩,trivial⟩
          simpa [Expr.val,Op.eval,Function.update_self,hLoc,hKey,frame] using hReadCell)
      refine ⟨_,.seq (.set hSet ⟨⟨trivial,hReadKey⟩,trivial⟩) hStep,
        ⟨((A.cnt : ℤ)+kf j+1),p,?_⟩,?_,hInv.2.2.trans (Set.subset_insert ..)⟩
      · have h := congrArg State.loc hState
        change {loc := Function.update (Function.update before.loc Cell _) Idx _,mem := _} =
          A.state (j+1 : ℕ) ((A.cnt : ℤ)+kf j+1) p _
        simp [Expr.val,Op.eval,Nat.cast_add,Function.update_of_ne,hKey,hLoc,frame,update_frame_setLocal]
      · change A.Same μ (Function.update before.mem _ _)
        have hz : (v Cell).val ⟨Function.update before.loc Cell ((v Cnt +' csKey +' k 1).val before),before.mem⟩ =
            (A.cnt : ℤ)+kf j+1 := by simp [Expr.val,Op.eval,hKey,hLoc,frame]
        rw [hz,hAddrNat]
        exact hInv.2.1.update (Or.inr ⟨by omega,by omega⟩) _)
  exact ⟨ready,hTrack⟩


theorem oracleLightCountSortPlace_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {A : CountSort.Args}
    {μ mem : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ} {idx c p : ℤ}
    (pre : CountSort.Pre lim μ A it kf) (same : A.Same μ mem)
    (hSummed : CsSummed A kf A.nb mem)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (hCnt : OracleWalshInitializedRange r A.cnt (((A.nb+1 : ℕ) : ℤ)))
    (h : Exec lim P d csPlace (A.state idx c p mem) out t) :
    ∃ ready, OracleNativeInitializedExec lim P d csPlace (A.state idx c p mem) out t r ready ∧
      OracleWalshInitializedRange ready A.dst A.n := by
  let Inv (i : ℕ) (s : State) (live : Set ℤ) :=
    countSortFixed A i s ∧ A.Same μ s.mem ∧ CsPlaced A it kf i s.mem ∧ r ⊆ live ∧
      ∀ j < i, (A.dst : ℤ)+sortPos kf A.n j ∈ live
  unfold csPlace at h ⊢
  obtain ⟨ready,hTrack,hReady⟩ := oracleNativeFor_initialized (m := A.n) _ _ Inv h
    ⟨⟨c,p,by simp [CountSort.Args.state,update_frame_setLocal]⟩,same,
      CsPlaced.start hSummed,Set.Subset.rfl,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
    (fun i s live hInv => by
      obtain ⟨c,p,hs⟩ := hInv.1
      have hl := congrArg State.loc hs
      simp [frame,Expr.val,OracleNativeExpressionReads,hl])
    (fun j hj before after work live hInv hRun => by
      obtain ⟨⟨c,p,hState⟩,hSame,hPlaced,hKeep,hEarlier⟩ := hInv
      have hLoc := congrArg State.loc hState
      have hKey : csKey.val before = (kf j : ℤ) := by
        have hVal := (csKey_gives pre hSame hj c p).2
        rwa [← hState] at hVal
      let cell := A.cnt+kf j
      let place := sortPos kf A.n j
      have hk := pre.keyLt j hj
      have hPos : place < A.n := sortPos_lt kf hj
      have hCell : (v Cnt +' csKey).val before = (cell : ℤ) := by
        simp [Expr.val,Op.eval,hKey,hLoc,frame,cell,Nat.cast_add]
      have hPlace : before.mem cell = (place : ℤ) := hPlaced.next _ hk
      have hPlace' : before.mem (A.cnt+kf j) = (place : ℤ) := hPlace
      have hItem := pre.item hSame hj
      have hCellLive : (cell : ℤ) ∈ live := by
        simpa [cell,Nat.cast_add] using hKeep (hCnt (kf j) (by positivity) (by omega))
      have hItemLive : (A.src : ℤ)+j ∈ live := hKeep (hSrc j (by positivity) (by exact_mod_cast hj))
      have hReadKey : OracleNativeExpressionReads before live csKey := by
        let hR := countSortKey_reads pre hSame hj c p (hSrc.mono hKeep)
          (fun j hj => hKeep (hKeys j hj))
        rwa [← hState] at hR
      cases hRun with | seq hSetCell h =>
      cases h with | seq hSetPlace h =>
      cases h with | seq hStoreDst hStoreCell =>
      cases hSetCell with | set hSetCell =>
      cases hSetPlace with | set hSetPlace =>
      cases hStoreDst with | store hA hV hFit =>
      cases hStoreCell with | store hA' hV' hFit' =>
      let base := before
      have hLoc' : before.loc = (A.state j c p base.mem).loc := hLoc
      let step1 : State := ⟨Function.update before.loc Cell (cell : ℤ),before.mem⟩
      let step2 : State := ⟨Function.update step1.loc Place (place : ℤ),before.mem⟩
      have hPlaceRead : (M (v Cell)).val step1 = (place : ℤ) := by
        simp [step1,Expr.val,hPlace]
      have hDstAddr : (v Dst +' v Place).val step2 = ((A.dst+place : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,step1,step2,hLoc',frame,Nat.cast_add]
      have hItemRead : (M (v Src +' v Idx)).val step2 = (it j : ℤ) := by
        simp [Expr.val,Op.eval,step1,step2,hLoc',frame,hItem]
      have hCellAddr : (v Cell).val step2 = (cell : ℤ) := by simp [Expr.val,step1,step2]
      have hCellValue : (v Place +' k 1).val step2 = ((place+1 : ℕ) : ℤ) := by
        simp [Expr.val,Op.eval,step2,Nat.cast_add]
      let step3 : State := ⟨step2.loc,Function.update before.mem (A.dst+place) (it j : ℤ)⟩
      let live3 := insert (((A.dst+place : ℕ) : ℤ)) live
      have hBody : OracleNativeInitializedExec lim P d
          (.set Cell (v Cnt +' csKey) ;; .set Place (M (v Cell)) ;;
            .store (v Dst +' v Place) (M (v Src +' v Idx)) ;;
            .store (v Cell) (v Place +' k 1)) before
          ⟨step2.loc,Function.update step3.mem cell ((place+1 : ℕ) : ℤ)⟩
          ((v Cnt +' csKey).cost+1+((M (v Cell)).cost+1+
            ((v Dst +' v Place).cost+(M (v Src +' v Idx)).cost+1+
              ((v Cell).cost+(v Place +' k 1).cost+1)))) live (insert (cell : ℤ) live3) := by
        have hx := OracleNativeInitializedExec.set (P := P) (d := d) (r := live) (x := Cell) hSetCell ⟨trivial,hReadKey⟩
        rw [hCell] at hx hSetPlace hA hV hFit hA' hV' hFit'
        have hy := OracleNativeInitializedExec.set (P := P) (d := d) (r := live) (x := Place) hSetPlace
          (by exact ⟨trivial,hCellLive⟩)
        change Expr.val step1 (M (v Cell)) = _ at hPlaceRead
        rw [hPlaceRead] at hy hA hV hFit hA' hV' hFit'
        have hz := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
          hA hV hFit (by trivial) (by
            refine ⟨⟨trivial,trivial⟩,?_⟩
            simpa [Expr.val,Op.eval,step1,step2,hLoc',frame] using hItemLive)
        rw [hDstAddr,hItemRead,Int.toNat_natCast] at hz hA' hV' hFit'
        have hw := OracleNativeInitializedExec.store (P := P) (d := d) (r := live3)
          hA' hV' hFit' (by trivial) (by trivial)
        have hw' : OracleNativeInitializedExec lim P d (.store (v Cell) (v Place +' k 1)) step3
            ⟨step2.loc,Function.update step3.mem cell ((place+1 : ℕ) : ℤ)⟩
            ((v Cell).cost+(v Place +' k 1).cost+1) live3 (insert (cell : ℤ) live3) := by
          simpa [Expr.val,Op.eval,step1,step2,step3,Nat.cast_add,Function.update_of_ne] using hw
        exact .seq hx (.seq hy (.seq hz hw'))
      have hSame' := (hSame.update (c := A.dst+place) (Or.inl ⟨by omega,by omega⟩) (it j : ℤ)).update
        (c := cell) (Or.inr ⟨by dsimp [cell]; omega,by dsimp [cell]; omega⟩) ((place+1 : ℕ) : ℤ)
      have hPlaced' := hPlaced.succ pre hj
      refine ⟨insert (cell : ℤ) live3,?_,⟨(cell : ℤ),(place : ℤ),?_⟩,?_,?_,?_,?_⟩
      · simpa [step1,step2,step3,live3,Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell] using hBody
      · simp [Expr.val,Op.eval,Nat.cast_add,hKey,hPlace',hItem,cell,hLoc',frame,update_frame_setLocal]
      · simpa [Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell] using hSame'
      · simpa [Expr.val,Op.eval,hLoc',frame,hKey,hPlace',hItem,Nat.cast_add,cell,place] using hPlaced'
      · exact (hKeep.trans (Set.subset_insert ..)).trans (Set.subset_insert ..)
      · intro x hx
        by_cases hEq : x = j
        · subst x
          exact Set.mem_insert_of_mem _ (by simpa [live3,place,Nat.cast_add] using (Set.mem_insert (((A.dst+place : ℕ) : ℤ)) live))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hEarlier x (by omega))))
  refine ⟨ready,hTrack,?_⟩
  intro i hi hl
  obtain ⟨j,hj,hPos⟩ := exists_sortPos_eq kf (show i.toNat < A.n by omega)
  have hNat : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi
  simpa [hPos,hNat] using hReady.2.2.2.2 j hj


/-- Native trace for the reused stable counting-sort implementation.
The existing semantic proof supplies the exact intermediate and final
count maps while this proof authenticates the actual heap accesses. -/
theorem oracleLightCountSort_initialized
    {lim : Limits} {P : Program} {d t entry : ℕ} {A : CountSort.Args}
    {μ : ℕ → ℤ} {it kf : ℕ → ℕ} {out : State} {r : Set ℤ}
    (he : P[entry]? = some countSortBody)
    (pre : CountSort.Pre lim μ A it kf)
    (hSrc : OracleWalshInitializedRange r A.src A.n)
    (hKeys : ∀ j < A.n, (A.keyCell (it j) : ℤ) ∈ r)
    (h : Exec lim P d countSortBody
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d countSortBody
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready A.dst A.n ∧
      OracleWalshInitializedRange ready A.cnt (((A.nb+1 : ℕ) : ℤ)) ∧
      CountSort.Post μ A it kf out.mem ∧ t ≤ countSortTime A.n A.nb := by
  obtain ⟨code,hCode,reference,_,hRef,hTime,hPost⟩ := countSort_meets (d := d) he pre
  rw [he,Option.some.injEq] at hCode
  subst code
  obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique h hRef
  have hInitial : CsState μ A 0 (fun _ => True)
      ⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ :=
    ⟨0,0,μ,by rw [← frame_append_zeros _ 3]; rfl,.refl,trivial⟩
  unfold countSortBody at h ⊢
  cases h with | @seq _ _ zeroedState _ _ _ _ _ hZero h =>
  cases h with | @seq _ _ countedState _ _ _ _ _ hCount h =>
  cases h with | @seq _ _ summedState _ _ _ _ _ hPrefix h =>
  cases h with | @seq _ _ placedState _ _ _ _ _ hPlace hShift =>
  have hStart : (⟨frame [A.n,A.src,A.dst,A.key,A.stride,A.off,A.nb,A.cnt],μ⟩ : State) =
      A.state 0 0 0 μ := by rw [← frame_append_zeros _ 3]; rfl
  obtain ⟨rZero,hTrackZero,hCntZero⟩ := oracleLightCountSortZero_initialized
    (A := A) (idx := 0) (c := 0) (p := 0) (by rwa [← hStart])
  obtain ⟨z,_,hz,_,hZeroState⟩ := csZero_ends (P := P) (d := d) pre hInitial
  have hZEq := (oracleNativeExec_unique hZero hz).1
  subst z
  obtain ⟨counted,_,hc,_,hCountState⟩ := csCount_ends (P := P) (d := d) pre hZeroState
  have hCEq := (oracleNativeExec_unique hCount hc).1
  subst counted
  obtain ⟨summed,_,hs,_,hSumState⟩ := csPrefix_ends (P := P) (d := d) pre hCountState
  have hSEq := (oracleNativeExec_unique hPrefix hs).1
  subst summed
  obtain ⟨placed,_,hp,_,hPlacedState⟩ := csPlace_ends (P := P) (d := d) pre hSumState
  have hPEq := (oracleNativeExec_unique hPlace hp).1
  subst placed
  obtain ⟨zc,zp,zm,hZeroEq,hZeroSame,_⟩ := hZeroState
  obtain ⟨cc,cp,cm,hCountEq,_,_⟩ := hCountState
  obtain ⟨sc,sp,sm,hSumEq,hSumSame,hSummed⟩ := hSumState
  obtain ⟨pc,pp,pm,hPlaceEq,_,_⟩ := hPlacedState
  rw [hZeroEq] at hCount hTrackZero
  rw [hCountEq] at hPrefix
  rw [hSumEq] at hPlace
  rw [hPlaceEq] at hShift
  obtain ⟨rCount,hTrackCount⟩ := oracleLightCountSortCount_initialized pre hZeroSame
    (hSrc.mono hTrackZero.keeps) (fun i hi => hTrackZero.keeps (hKeys i hi)) hCntZero hCount
  obtain ⟨rPrefix,hTrackPrefix,hCntPrefix⟩ := oracleLightCountSortPrefix_initialized
    (hCntZero.mono hTrackCount.keeps) hPrefix
  have hPrefixKeep := hTrackZero.keeps.trans (hTrackCount.keeps.trans hTrackPrefix.keeps)
  obtain ⟨rPlace,hTrackPlace,hDst⟩ := oracleLightCountSortPlace_initialized pre hSumSame hSummed
    (hSrc.mono hPrefixKeep) (fun i hi => hPrefixKeep (hKeys i hi)) hCntPrefix hPlace
  obtain ⟨ready,hTrackShift⟩ := oracleLightCountSortShift_initialized
    (hCntPrefix.mono hTrackPlace.keeps) hShift
  refine ⟨ready,.seq (σ' := zeroedState) (r' := rZero) ?_
    (.seq (σ' := countedState) (r' := rCount) ?_
      (.seq (σ' := summedState) (r' := rPrefix) ?_
        (.seq (σ' := placedState) (r' := rPlace) ?_ ?_))),
    hDst.mono hTrackShift.keeps,hCntPrefix.mono (hTrackPlace.keeps.trans hTrackShift.keeps),hPost,hTime⟩
  · rwa [hStart,hZeroEq]
  · rwa [hZeroEq]
  · rwa [hCountEq]
  · rwa [hSumEq]
  · rwa [hPlaceEq]







/-- At the boundary before phase i, the sorted output prefix contains
the exact coefficients for every smaller phase key. -/
structure SelectorLowSortedOutputProgress (keyOf : ℕ → ℕ) (n sorted : ℕ) (value : ℕ → ℤ)
    (phase : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : Prop where
  liveRange : OracleWalshInitializedRange live sorted (cntLt keyOf phase n : ℕ)
  exactValues : ∀ i < n, sortPos keyOf n i < cntLt keyOf phase n →
    mem (sorted+sortPos keyOf n i) = value i







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 APSP.PriceCertificate
open scoped Matrix



/-- The high dictionary uses the same translated and cropped raw values
as the physical regional low/high decomposition. -/
noncomputable def selectorHighCachedRegionalRawOperands
    {M k : ℕ} {Region : Type*} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    (WalshOperandWords (M+k) → ℤ) × (WalshOperandWords (M+k) → ℤ) :=
  if sourceGates then
    walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR i j run
  else
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let left' := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let right' := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  ⟨walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false (if phaseMasks then {QL} else good) Γ Ξ left' run w.1 w.2),
    walshRegionalCrop regions sites capR capL
      (fun w => walshGlobalOperand true (if phaseMasks then {QR} else good) Γ Ξ right' run w.1 w.2)⟩

open Classical in
/-- A dictionary numerator for a genuine cached regional translation is
the exact LCM-scaled high summand of the physical run. -/
theorem selectorHighSeededScatter_cachedRegionalRun
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (numerator : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let operands := selectorHighCachedRegionalRawOperands good Γ Ξ left right QL QR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    numerator = (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val) →
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      highRunNumerator
        (if sourceGates then selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR
          normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run
        else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks) cutoff := by
  intro operands signsL signsR query raw hNumerator
  have hCount : Fintype.card (alignedBasePrivateSites query) = 2*M :=
    (highWalshQuery_sharedCounts position QL QR normalL normalR signsL signsR).1
  have hScale : (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) =
      (Nat.lcmUpto (2*M) : ℤ) := by rw [hCount]
  rw [hScale] at hNumerator
  cases sourceGates <;>
    exact selectorHighSeededScatter_scalarRun position operands.1 operands.2 QL QR
      normalL normalR signsL signsR cutoff numerator hNumerator

/-- The high slab uses the precise request-major run rank of the
translated count loop. -/
def selectorHighCountRunCell {requests left right dim : ℕ}
    (hi : ℕ) (q : Fin requests) (i : Fin left) (j : Fin right) (r : Fin (2*dim+1)) : ℕ :=
  hi+q.val*(left*(right*(2*dim+1)))+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val


open Classical in
/-- Dictionary contraction of one physical query, translation pair and signed run. -/
noncomputable def selectorHighCachedRegionalDictionaryNumerator
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    ℤ :=
    let operands := selectorHighCachedRegionalRawOperands good Γ Ξ left right QL QR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
    let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
    let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query)) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val)

open Classical in
/-- The physical dictionary numerator and scalar high summand coincide
before any word-size conversion. -/
theorem selectorHighCachedRegionalDictionaryNumerator_eq
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ} {Region : Type*}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ left right QL QR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run cutoff phaseMasks sourceGates =
      (Nat.lcmUpto (2*M) : ℤ)*highRunNumerator
        (if sourceGates then selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR
          normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run
        else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks) cutoff := by
  exact selectorHighSeededScatter_cachedRegionalRun position good Γ Ξ left right QL QR
    normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run cutoff _ phaseMasks sourceGates rfl







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- Contract one original request over its routed owners using the rank-major bank. -/
theorem selectorHighRankMajor_ownerNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : Query → I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (raw : Tag → Job → (I → Option (Bool × Bool)) → ℤ)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job)
    (hc : ∀ u (i : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm i).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group)
    (hCopy : ∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b)
    (hSelect : ∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g))
    (hRoute : ∀ u g k, select u g k → g ∈ route u) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites (query q))
    let observe := raw (request q) col
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites (query q)).card a t observe
    let value := fun b tag j => mem (base tag+jobs*(rank b).val+jobIndex j)
    (∀ i : Fin count, mem (base (request q)+jobs*i.val+jobIndex col) = (alignedCappedZetaTable sites cap seed).get i) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), observe ((alignedDescendantEquiv (query q)).symm u).val := by
  intro count rank H observe seed value hTable
  let anchor := alignedAnchorCappedBase sites cap (query q) a (hc q)
  let incident := fun u b => b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u))
  rw [alignedOwnerCoefficientProduct_readout copied key route request select value incident owner
    hCopy hSelect hRoute q col]
  calc
    _ = ∑ i, value (anchor i) (request q) col := by
      symm
      apply Fintype.sum_of_injective anchor anchor.injective
      · intro b hb
        exact if_neg (show ¬ incident q b from hb)
      · intro i
        exact (if_pos (show incident q (anchor i) from ⟨i,rfl⟩)).symm
    _ = _ := by
      have hSum := alignedSharedRedistribution_lcmKeySum sites cap (query q) a t hat observe (hc q)
      dsimp only at hSum
      rw [← hSum]
      apply Finset.sum_congr rfl
      intro i _
      exact hTable (rank (anchor i))

open scoped Matrix in
open Classical in
/-- The rank-major owner readout consumes the seed column used by the
collapsed high slab. With source-local gates, the seed observation is
shared across all query masks in the band pair. -/
theorem selectorHighRankMajor_regionalNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {M k : ℕ} {Region : Type*} (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (QL QR : Query → WalshBandBlock M k) (normalL normalR aL aR : Query → Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (regionSites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a t : ℕ) (hat : a ≤ t)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) (sourceGates : Bool := false) :
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u) (normalL u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QL u))ᵀ *ᵥ walshVectorEquiv k (aR u))))
      (highWalshQueryHalf (QR u) (normalR u)
        ((walshVectorEquiv k).symm ((walshOuterRestriction Ξ (QR u))ᵀ *ᵥ walshVectorEquiv k (aL u)))) ∘
        position.symm
    let operands := if sourceGates then
      walshRegionalSourceGatedOperands good Γ Ξ left right
        shiftsL shiftsR regions regionSites capL capR i j run
      else selectorHighCachedRegionalRawOperands good Γ Ξ left right (QL q) (QR q)
        shiftsL shiftsR regions regionSites capL capR i j run true
    let observe := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary operands.1 (word ∘ position) *
        highWalshRightDictionary operands.2 (word ∘ position)
    ∀ (hc : ∀ u (b : AlignedHighBoxKey (alignedBasePrivateSites (query u)) a),
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv (query u)).symm ((alignedTargetOrderEquiv a).symm b).val).val)
    (copied : Group → {x // AlignedBaseWithinCaps sites cap x} → Prop)
    (key : ∀ g, {x // AlignedBaseWithinCaps sites cap x} → K g)
    (route : Query → Finset Group) (request : Query → Tag) (select : Query → ∀ g, K g → Prop)
    (owner : Query → {x // AlignedBaseWithinCaps sites cap x} → Group),
    (∀ u b, b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) →
      copied (owner u b) b) →
    (∀ u g b, copied g b →
      (select u g (key g b) ↔ b ∈ Set.range (alignedAnchorCappedBase sites cap (query u) a (hc u)) ∧
        owner u b = g)) →
    (∀ u g b, select u g b → g ∈ route u) →
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a t observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      selectorHighCachedRegionalDictionaryNumerator position good Γ Ξ left right (QL q) (QR q)
        (normalL q) (normalR q) (aL q) (aR q) shiftsL shiftsR regions regionSites capL capR
        i j run t true sourceGates := by
  intro query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  let signsL := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QL q))ᵀ *ᵥ walshVectorEquiv k (aR q))
  let signsR := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QR q))ᵀ *ᵥ walshVectorEquiv k (aL q))
  have hCounts : Fintype.card (alignedBasePrivateSites (query q)) = 2*M ∧
      (ordinaryLeafSites (query q)).card = 2*k :=
    highWalshQuery_sharedCounts position (QL q) (QR q) (normalL q) (normalR q) signsL signsR
  refine selectorHighRankMajor_ownerNumerator sites cap query a t hat (fun _ _ => observe)
    mem base jobs jobIndex q col hc copied key route request select owner hCopy hSelect hRoute ?_
  intro b
  rw [hCounts.1,hCounts.2]
  exact hTable b

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Copy one contiguous final zeta layer into its job column. The
destination starts at that column's offset in the rank-major bank. -/
def selectorHighZetaColumnStoreBody : Stmt :=
  .for 4 (v 0) (.store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4))) ;;
  .set 0 (k 0)

def selectorHighZetaColumnStoreTime (count : ℕ) : ℕ := 35*count+20

/-- The strided write preserves every other job column and every
source cell. -/
theorem selectorHighZetaColumnStore_meets
    {lim : Limits} {P : Program} {d entry count src dst jobs col : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorHighZetaColumnStoreBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hCol : col < jobs) (_hJobs : jobs ≤ lim.space)
    (hSrc : src+count ≤ lim.space) (hDst : dst+count*jobs ≤ lim.space)
    (_hStart : dst+col ≤ lim.space)
    (hApart : Apart src count dst (count*jobs))
    (hWord : ∀ i < count, |μ (src+i)| ≤ lim.word) :
    Meets lim P entry d [count,src,dst+col,jobs] μ (selectorHighZetaColumnStoreTime count)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i*jobs+col) = μ (src+i)) ∧
        ∀ z, (∀ i < count, z ≠ dst+i*jobs+col) → out z = μ z) := by
  let address (i : ℕ) := dst+i*jobs+col
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (address j) = μ (src+j)) ∧
    (∀ z, (∀ j < i, z ≠ address j) → mem z = μ z)
  have hAddrFit {i : ℕ} (hi : i < count) : address i < dst+count*jobs := by
    have hStep := Nat.mul_le_mul_right jobs (show i+1 ≤ count by omega)
    rw [Nat.add_mul,Nat.one_mul] at hStep
    unfold address
    omega
  have hInv : Inv 0 μ := ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighZetaColumnStoreBody selectorHighZetaColumnStoreTime
  refine Ends.next (35*count+10) (Ends.forScratch [] Inv count 24 hInv
    ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi hDone
    have hRead : mem (src+i) = μ (src+i) := by
      apply hDone.2
      intro j hj
      have hOut := hAddrFit (show j < count by omega)
      unfold address at *
      unfold Apart at hApart
      omega
    have hDstFit : address i < lim.space := (hAddrFit hi).trans_le hDst
    have hMulFit : i*jobs < lim.space := by unfold address at hDstFit; omega
    have hAddrZ : ((dst+col : ℕ) : ℤ)+(i : ℤ)*jobs = (address i : ℤ) := by
      push_cast
      unfold address
      push_cast
      ring
    have hReadZ : ((src : ℤ)+i).toNat = src+i := by omega
    have hWriteZ : ((dst+col : ℕ) : ℤ)+(i : ℤ)*jobs ≤ lim.word := hAddrZ ▸ (by omega)
    have hMulZ : (i : ℤ)*jobs ≤ lim.word := by
      exact_mod_cast (by omega : ((i*jobs : ℕ) : ℤ) ≤ lim.word)
    have hVal := abs_le.mp (hWord i hi)
    refine Ends.storeTo (address i) (μ (src+i)) ?_
      (by light_side [hAddrZ,hReadZ,hRead,hDstFit,hMulZ,Nat.cast_add]) (by light_time)
    change Inv (i+1) (Function.update mem (address i) (μ (src+i)))
    refine ⟨?_,?_⟩
    · intro j hj
      by_cases hj' : j = i
      · subst j
        simp
      · have hLt : j < i := by omega
        have hBefore := Nat.mul_lt_mul_of_pos_right hLt (by omega : 0 < jobs)
        have hNe : address j ≠ address i := by unfold address; omega
        rw [Function.update_of_ne hNe]
        exact hDone.1 j hLt
    · intro z hz
      rw [Function.update_of_ne (hz i (by omega))]
      exact hDone.2 z (fun j hj => hz j (by omega))
  · intro loc mem hEnd
    exact Ends.setTo 0 ⟨rfl,hEnd.1,hEnd.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    omega
  · light_time



private def highZetaColumnStoreStep : Stmt :=
  .store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4))

private def highZetaColumnStoreLoop : Stmt :=
  .while (v 4 <' v 0) (highZetaColumnStoreStep ;; .set 4 (v 4 +' k 1))

private theorem highZetaColumnStoreLoop_initialized
    {lim : Limits} {P : Program} {d time : ℕ} {body : Stmt} {before after : State}
    {count src dst jobs : ℤ}
    (h : Exec lim P d body before after time) (hBody : body = highZetaColumnStoreLoop)
    (hLoc : before.loc 0 = count ∧ before.loc 1 = src ∧ before.loc 2 = dst ∧ before.loc 3 = jobs)
    (hIdx : 0 ≤ before.loc 4)
    {ready : Set ℤ} (hSource : oracleLightDenseSpan ready src count) :
    ∃ final, OracleNativeInitializedExec lim P d body before after time ready final ∧
      ∀ i : ℤ, before.loc 4 ≤ i → i < count → dst+i*jobs ∈ final := by
  unfold highZetaColumnStoreLoop at hBody
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hBody
    refine ⟨ready,.whileFalse hSafe hStop (by trivial),?_⟩
    intro i hi hCount
    exact False.elim (hStop (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hCount))
  | @whileTrue dep a mid _ _ _ _ _ hSafe hYes hRound _ _ ih =>
    cases hBody
    have hi : a.loc 4 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hYes
    cases hRound with | seq hStore hInc =>
    unfold highZetaColumnStoreStep at hStore
    cases hStore with | store hAddr hValue hMem =>
    cases hInc with | set hIncSafe =>
    have hRead : OracleNativeExpressionReads a ready (M (v 1 +' v 4)) := by
      simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc.2.1] using hSource (a.loc 4) hIdx hi
    have hWrite : (v 2 +' (v 4 *' v 3)).val a = dst+a.loc 4*jobs := by
      simp [Expr.val,Op.eval,hLoc.2.2.1,hLoc.2.2.2]
    let live := insert (dst+a.loc 4*jobs) ready
    have hTrackStore := OracleNativeInitializedExec.store (P := P) (d := dep) (r := ready) hAddr hValue hMem
      (by trivial) hRead
    let mid : State := ⟨Function.update a.loc 4 (a.loc 4+1),
      Function.update a.mem ((v 2 +' (v 4 *' v 3)).val a).toNat ((M (v 1 +' v 4)).val a)⟩
    have hRawTrack := OracleNativeInitializedExec.seq hTrackStore
      (.set (x := 4) hIncSafe (by trivial))
    have hLiveEq : insert ((v 2 +' (v 4 *' v 3)).val a) ready = live := by
      rw [hWrite]
    have hTrack := hLiveEq ▸ hRawTrack
    have hLoc' : mid.loc 0 = count ∧ mid.loc 1 = src ∧ mid.loc 2 = dst ∧ mid.loc 3 = jobs := by
      simpa [mid,Expr.val] using hLoc
    obtain ⟨final,hTail,hRows⟩ := ih rfl hLoc' (by simp [Expr.val,Op.eval]; omega)
      (ready := live) (fun j hj hj' => Set.mem_insert_of_mem _ (hSource j hj hj'))
    refine ⟨final,.whileTrue hSafe hYes (by trivial) hTrack hTail,?_⟩
    intro i hlo hhi
    by_cases he : i = a.loc 4
    · subst i
      exact hTail.keeps (Set.mem_insert _ _)
    · exact hRows i (by simp [Expr.val,Op.eval]; omega) hhi
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The actual column copy reads only the initialized final layer and
adds every addressed coefficient to the ready set. -/
theorem selectorHighZetaColumnStore_initialized
    {lim : Limits} {P : Program} {d time count src dst jobs col : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorHighZetaColumnStoreBody
      ⟨frame [count,src,dst+col,jobs],μ⟩ out time)
    (hSource : oracleLightDenseSpan ready src count) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaColumnStoreBody
      ⟨frame [count,src,dst+col,jobs],μ⟩ out time ready final ∧
      ∀ i : Fin count, ((dst+i.val*jobs+col : ℕ) : ℤ) ∈ final := by
  unfold selectorHighZetaColumnStoreBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInitSafe =>
  cases hRet with | set hRetSafe =>
  obtain ⟨final,hLoop',hRows⟩ := highZetaColumnStoreLoop_initialized hLoop rfl
    (count := count) (src := src) (dst := dst+col) (jobs := jobs)
    (by simp [frame,Expr.val]) (by simp [Expr.val]) hSource
  refine ⟨final,.seq (.seq (.set (x := 4) hInitSafe trivial) hLoop') (.set (x := 0) hRetSafe trivial),?_⟩
  intro i
  have hi : (i.val : ℤ) < count := by exact_mod_cast i.isLt
  have hCell := hRows i.val (by simp [Expr.val]) hi
  push_cast
  convert hCell using 1
  ring

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Generate a final zeta table, then publish it in the job column of
the rank-major bank. The four copy arguments follow the zeta frame. -/
def oracleLightHighSeededZetaColumnBody (pZeta pStore : ℕ) : Stmt :=
  .call pZeta (selectorHighSeededDictionaryLocalArgs 0 116) 120 ;;
  .call pStore [v 116,v 117,v 118,v 119] 0

def oracleLightHighSeededZetaColumnArgs (zeta : List ℤ) (count src bank jobs col : ℕ) : List ℤ :=
  zeta++[(count : ℤ),src,((bank+col : ℕ) : ℤ),jobs]







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def highZetaColumnRecordArgs : List Expr :=
  ((List.range 116).map fun i => M (v 0 +' k i))++[v 1,v 2,v 3,v 4]

/-- The fixed-width record supplies the seeded zeta frame. The caller
supplies the copy parameters, including the current job's column. -/
def oracleLightHighSeededZetaRecordBody (pColumn : ℕ) : Stmt :=
  .call pColumn highZetaColumnRecordArgs 0

def oracleLightHighSeededZetaRecordTime (tick : ℕ) : ℕ := tick+470



/-- The bank sweep reuses the same contiguous zeta scratch for every
job and selects a fresh rank-major output column on each call. -/
def oracleLightHighSeededZetaBankBody (pRecord : ℕ) : Stmt :=
  .for 5 (v 0) (.call pRecord [v 2 +' (k 116 *' v 5),v 1,v 3,v 4 +' v 5,v 0] 6) ;;
  .set 0 (k 0)

def oracleLightHighSeededZetaBankTime (jobs tick : ℕ) : ℕ :=
  jobs*(oracleLightHighSeededZetaRecordTime tick+50)+20




private def highZetaBankJobArgs : List Expr :=
  [v 2 +' (k 116 *' v 5),v 1,v 3,v 4 +' v 5,v 0]

private def highZetaBankLoop (pRecord : ℕ) : Stmt :=
  .while (v 5 <' v 0) (.call pRecord highZetaBankJobArgs 6 ;; .set 5 (v 5 +' k 1))




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2




private def highAxisTagsStep : Stmt :=
  .ite (v 6 <' v 1)
    (.store (v 3 +' v 6) (v 4 +' v 5 *' M (v 2 +' v 6) +' k 1))
    (.store (v 3 +' v 6) (k 0))




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- A position in the last tile is live only when its reconstructed
rank lies within the original axis. -/
abbrev SelectorLiveTileAxis (n side : ℕ) :=
  {p : Fin (n ⌈/⌉ side) × Fin side // side*p.1.val+p.2.val < n}

/-- Quotient and remainder identify the unique tile and local position
of each actual rank, including the partial last tile. -/
def selectorLiveTileAxisEquiv (n side : ℕ) (hside : 0 < side) :
    Fin n ≃ SelectorLiveTileAxis n side where
  toFun i :=
    ⟨(⟨i.val/side,(Nat.div_lt_iff_lt_mul hside).mpr
        (i.isLt.trans_le (Nat.le_ceilDiv_mul hside))⟩,
      ⟨i.val%side,Nat.mod_lt _ hside⟩),
      by simpa only [Nat.div_add_mod] using i.isLt⟩
  invFun p := ⟨side*p.val.1.val+p.val.2.val,p.property⟩
  left_inv i := Fin.ext (Nat.div_add_mod _ _)
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change (side*p.val.1.val+p.val.2.val)/side = p.val.1.val
      rw [Nat.mul_add_div hside, Nat.div_eq_of_lt p.val.2.isLt, Nat.add_zero]
    · apply Fin.ext
      change (side*p.val.1.val+p.val.2.val)%side = p.val.2.val
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.val.2.isLt]

/-- Live positions of one two-dimensional tile. Rows and columns in
padding are absent from this type. -/
abbrev SelectorLiveTileRows (rows columns tileRows tileColumns : ℕ)
    (tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns)) :=
  {p : Fin tileRows × Fin tileColumns //
    tileRows*tile.1.val+p.1.val < rows ∧ tileColumns*tile.2.val+p.2.val < columns}

private def selectorTileAxesJoin (rows columns tileRows tileColumns : ℕ) :
    SelectorLiveTileAxis rows tileRows × SelectorLiveTileAxis columns tileColumns ≃
      Σ tile, SelectorLiveTileRows rows columns tileRows tileColumns tile where
  toFun p := ⟨(p.1.val.1,p.2.val.1),⟨(p.1.val.2,p.2.val.2),p.1.property,p.2.property⟩⟩
  invFun p := (⟨(p.1.1,p.2.val.1),p.2.property.1⟩,⟨(p.1.2,p.2.val.2),p.2.property.2⟩)
  left_inv := by rintro ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨⟨_,_⟩,_,_⟩⟩; rfl

/-- Tiling a rectangular readout creates one physical position per
original row/column pair, regardless of the partial tile dimensions. -/
def selectorRaggedTileEquiv (rows columns tileRows tileColumns : ℕ)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns) :
    Fin rows × Fin columns ≃ Σ tile, SelectorLiveTileRows rows columns tileRows tileColumns tile :=
  (Equiv.prodCongr (selectorLiveTileAxisEquiv rows tileRows hRow)
    (selectorLiveTileAxisEquiv columns tileColumns hCol)).trans
    (selectorTileAxesJoin rows columns tileRows tileColumns)


/-- Once the scheduler indexes tiles and their selected positions by
the ragged partition, the advertised selector rows inject into the
logical route incidences times job columns. -/
def selectorRaggedScheduledRowAssignment {w total incidences columns tileRows tileColumns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (hRow : 0 < tileRows) (hCol : 0 < tileColumns)
    (tiles : Fin total ↪ Fin (incidences ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns))
    (pos : ∀ job : Fin total,
      Fin (jobs job.val).b.count ↪ SelectorLiveTileRows incidences columns tileRows tileColumns (tiles job)) :
    SelectorScheduledRow (total := total) jobs ↪ Fin incidences × Fin columns :=
  ⟨fun r => (selectorRaggedTileEquiv incidences columns tileRows tileColumns hRow hCol).symm
      ⟨tiles r.1,pos r.1 r.2⟩,
    (selectorRaggedTileEquiv incidences columns tileRows tileColumns hRow hCol).symm.injective.comp
      (tiles.injective.sigma_map (fun job => (pos job).injective))⟩

abbrev SelectorGroupedTileKey {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) :=
  Σ g, Fin (rows g ⌈/⌉ tileRows g) × Fin (columns ⌈/⌉ tileColumns g)

abbrev SelectorGroupedLiveTileRows {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) (tile : SelectorGroupedTileKey rows columns tileRows tileColumns) :=
  SelectorLiveTileRows (rows tile.1) columns (tileRows tile.1) (tileColumns tile.1) tile.2

/-- Each group may choose its own tensor shape. Regrouping live positions
by the actual occupied tile creates no duplicate incidence/column pair. -/
def selectorGroupedRaggedTileEquiv {G : Type*} (rows : G → ℕ) (columns : ℕ)
    (tileRows tileColumns : G → ℕ) (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g) :
    (Σ g, Fin (rows g) × Fin columns) ≃
      Σ tile, SelectorGroupedLiveTileRows rows columns tileRows tileColumns tile :=
  (Equiv.sigmaCongrRight fun g =>
    selectorRaggedTileEquiv (rows g) columns (tileRows g) (tileColumns g) (hRows g) (hCols g)).trans
    (Equiv.sigmaAssoc (fun g tile => SelectorLiveTileRows (rows g) columns (tileRows g) (tileColumns g) tile)).symm

/-- Group-local ranks are precisely the populated buckets of the
existing canonical incidence vector. -/
def selectorOwnerGroupRows {requests groups : ℕ} (route : Fin requests → Finset (Fin groups))
    (g : Fin groups) : ℕ :=
  ((ownerRouteBuckets route).buckets[g.val]).size

def selectorOwnerGroupIncidenceEquiv {requests groups : ℕ}
    (route : Fin requests → Finset (Fin groups)) :
    (Σ g, Fin (selectorOwnerGroupRows route g)) ≃ Fin (ownerRouteIncidences route).length :=
  let tag := fun i => ((ownerRouteIncidenceVector route).get i).2
  (Equiv.sigmaCongrRight fun g =>
    SelectorCoefficientBuckets.indexedEquiv tag (ownerRouteBuckets route) rfl g).trans
    (Equiv.sigmaFiberEquiv tag)

/-- Each boundary tile clips its counters independently, so its
physical row count is a product of the two clipped lengths. -/
def selectorTileLiveLength (n side tile : ℕ) : ℕ :=
  min side (n-side*tile)

theorem selectorTileLiveLength_iff {n side tile i : ℕ} :
    i < selectorTileLiveLength n side tile ↔ i < side ∧ side*tile+i < n := by
  unfold selectorTileLiveLength
  rw [lt_min_iff]
  omega

def selectorLiveTileRowMajorEquiv (rows columns tileRows tileColumns : ℕ)
    (tile : Fin (rows ⌈/⌉ tileRows) × Fin (columns ⌈/⌉ tileColumns)) :
    Fin (selectorTileLiveLength rows tileRows tile.1.val *
      selectorTileLiveLength columns tileColumns tile.2.val) ≃
      SelectorLiveTileRows rows columns tileRows tileColumns tile :=
  finProdFinEquiv.symm.trans {
    toFun := fun p =>
      let hr := selectorTileLiveLength_iff.mp p.1.isLt
      let hc := selectorTileLiveLength_iff.mp p.2.isLt
      ⟨(⟨p.1.val,hr.1⟩,⟨p.2.val,hc.1⟩),hr.2,hc.2⟩
    invFun := fun p =>
      (⟨p.val.1.val,selectorTileLiveLength_iff.mpr ⟨p.val.1.isLt,p.property.1⟩⟩,
       ⟨p.val.2.val,selectorTileLiveLength_iff.mpr ⟨p.val.2.isLt,p.property.2⟩⟩)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }


/-- Construct the quotient ledger's assignment from actual owner-route
buckets and clipped tile coordinates, even when different groups use
different tile dimensions. -/
def selectorOwnerRaggedScheduledAssignment {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ↪
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (pos : ∀ job : Fin total, Fin (jobs job.val).b.count ↪
      SelectorGroupedLiveTileRows (selectorOwnerGroupRows route) columns tileRows tileColumns (tiles job)) :
    SelectorScheduledRow (total := total) jobs ↪
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let arrange := selectorGroupedRaggedTileEquiv (selectorOwnerGroupRows route)
    columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaProdDistrib (fun g => Fin (selectorOwnerGroupRows route g)) (Fin columns)).symm.trans
    (Equiv.prodCongr (selectorOwnerGroupIncidenceEquiv route) (Equiv.refl _))
  ⟨fun r => owner (arrange.symm ⟨tiles r.1,pos r.1 r.2⟩),
    owner.injective.comp (arrange.symm.injective.comp
      (tiles.injective.sigma_map (fun job => (pos job).injective)))⟩

/-- Instantiate the local-position embedding by consecutive row-major
enumeration with the clipped lengths already used by the scheduler. -/
def selectorOwnerRaggedRowMajorAssignment {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ↪
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ↪
      Fin (ownerRouteIncidences route).length × Fin columns :=
  selectorOwnerRaggedScheduledAssignment jobs route tileRows tileColumns hRows hCols tiles
    (fun job => let t := tiles job
      ((finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (selectorOwnerGroupRows route t.1)
        columns (tileRows t.1) (tileColumns t.1) t.2)).toEmbedding)

end APSPResearch

end
