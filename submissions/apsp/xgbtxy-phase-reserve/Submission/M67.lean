import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M58
import Submission.M60
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M65
import Submission.M66
import Submission.M68

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam
open scoped Matrix

/-- Accumulate the high slab in place by running one shift-pair pass
for each mixed-radix ordinal. -/
def oracleLightHighNativeShiftSweepBody (pPass : ℕ) : Stmt :=
  .for 3 (v 1) (.call pPass [v 0,v 3,v 2] 4)

/-- Read the record base and tile count for the current ordinal and
pass them, together with the shared slab address, to the tile consumer. -/
def oracleLightHighNativeShiftRecordBody (pTiles : ℕ) : Stmt :=
  .set 3 (v 0 +' k 2 *' v 1) ;;
  .call pTiles [M (v 3),M (v 3 +' k 1),v 2] 0




/-- Visit the sorted tile IDs in a shift's contiguous slice. -/
def oracleLightHighNativeTileSliceBody (pTile : ℕ) : Stmt :=
  .for 3 (v 1) (.call pTile [M (v 0 +' v 3),v 2] 4)




/-- Accumulate a sparse stream of (slab offset, contribution) rows.
Each row visits one accumulator cell, including when offsets repeat. -/
def selectorHighNativeSparseScatterStep : Stmt :=
  .set 4 (M (v 0 +' k 2 *' v 3)) ;;
  .store (v 2 +' v 4) (M (v 2 +' v 4) +' M (v 0 +' k 2 *' v 3 +' k 1))

def selectorHighNativeSparseScatterBody : Stmt :=
  .for 3 (v 1) selectorHighNativeSparseScatterStep






/-- Publish the routed IDs and decoded product values in the sparse scatter's row layout. -/
def selectorHighNativeContributionPackStep : Stmt :=
  .store (v 0 +' k 2 *' v 4) (M (v 1 +' v 4)) ;;
  .store (v 0 +' k 2 *' v 4 +' k 1) (M (v 2 +' v 4))

def selectorHighNativeContributionPackBody : Stmt :=
  .for 4 (v 3) selectorHighNativeContributionPackStep




/-- Pack routed IDs and selected product values, then scatter them into the high slab. -/
def selectorHighNativePackScatterBody (pPack pScatter : ℕ) : Stmt :=
  .call pPack [v 0,v 1,v 2,v 3] 5 ;;
  .call pScatter [v 0,v 3,v 4] 0








open Classical in
/-- Owner compression cannot increase total absolute contribution at a
request. Apply the same selector to absolute base values, then use the
exact owner readout to count each incident base once. -/
theorem selectorHighOwnerCoefficient_absMass
    {B G Q Tag Job : Type*} {K : G → Type*}
    [Fintype B] [Fintype G] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (incident : Q → B → Prop) (owner : Q → B → G)
    (hcopy : ∀ q b, incident q b → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ incident q b ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) :
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j|) ≤
      ∑ b, if incident q b then |value b (request q) j| else 0 := by
  let magnitude := fun b c job => |value b c job|
  rw [← alignedOwnerCoefficientProduct_readout copied key route request select magnitude
    incident owner hcopy hselect hroute q j]
  apply Finset.sum_le_sum
  intro g _
  simp only [alignedOwnerCoefficientProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  by_cases hk : select q g.val k
  · simp only [if_pos hk,one_mul,alignedCompressedOwnerValue,magnitude]
    exact Finset.abs_sum_le_sum_abs _ _
  · simp [hk]

open Classical in
/-- Redistribution does not increase total absolute mass. The same
nonnegative LCM weights applied to absolute labels dominate every table entry. -/
theorem selectorHighRankMajor_redistributedAbsMass
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (observe : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let H := Fintype.card (alignedBasePrivateSites query)
    let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites query).card a t observe
    (∑ i : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      |(alignedCappedZetaTable sites cap seed).get (rank (alignedAnchorCappedBase sites cap query a hc i))|) ≤
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv query).symm u).val| := by
  intro H rank seed
  let anchor := alignedAnchorCappedBase sites cap query a hc
  let absSeed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H)
    (ordinaryLeafSites query).card a t (fun u => |observe u|)
  have hEntry (i : AlignedHighBoxKey (alignedBasePrivateSites query) a) :
      |(alignedCappedZetaTable sites cap seed).get (rank (anchor i))| ≤
        (alignedCappedZetaTable sites cap absSeed).get (rank (anchor i)) := by
    dsimp only [seed,absSeed]
    unfold rank anchor
    rw [alignedCappedZetaTable_correct,alignedCappedZetaTable_correct,Equiv.symm_apply_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    unfold alignedSharedScaledRedistributionSeed
    dsimp only
    split_ifs
    · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    · simp
  calc
    _ ≤ ∑ i, (alignedCappedZetaTable sites cap absSeed).get (rank (anchor i)) :=
      Finset.sum_le_sum fun i _ => hEntry i
    _ = _ := alignedSharedRedistribution_lcmKeySum sites cap query a t hat (fun u => |observe u|) hc

open Classical in
/-- For an anchored owner query, bound the owner rows by the absolute mass of its anchor entries. -/
theorem selectorHighOwnerCoefficient_absMass_le_anchors
    {B G Q Tag Job : Type*} {K : G → Type*} {A : Q → Type*}
    [∀ q, Fintype (A q)] [Fintype B] [Fintype G] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (anchor : ∀ q, A q ↪ B) (owner : Q → B → G)
    (hcopy : ∀ q b, b ∈ Set.range (anchor q) → copied (owner q b) b)
    (hselect : ∀ q g b, copied g b →
      (select q g (key g b) ↔ b ∈ Set.range (anchor q) ∧ owner q b = g))
    (hroute : ∀ q g k, select q g k → g ∈ route q)
    (q : Q) (j : Job) :
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select
      value g.val (request q) ⟨q,g.property,rfl⟩ j|) ≤ ∑ a, |value (anchor q a) (request q) j| := by
  have hMass := selectorHighOwnerCoefficient_absMass copied key route request select value
    (fun q b => b ∈ Set.range (anchor q)) owner hcopy hselect hroute q j
  apply hMass.trans
  apply le_of_eq
  symm
  apply Fintype.sum_of_injective (anchor q) (anchor q).injective
  · intro b hb
    exact if_neg hb
  · intro a
    exact (if_pos (show (anchor q) a ∈ Set.range (anchor q) from ⟨a,rfl⟩)).symm

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- The published signed rank-major bank supplies the owner-row absolute
bound, with the actual redistribution rather than unweighted labels. -/
theorem selectorHighRankMajor_ownerAbsMass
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
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv (query q)).symm u).val| := by
  intro count rank H observe seed value hTable
  let anchor (u : Query) := alignedAnchorCappedBase sites cap (query u) a (hc u)
  have hOwner := selectorHighOwnerCoefficient_absMass_le_anchors copied key route request select
    value anchor owner hCopy hSelect hRoute q col
  refine hOwner.trans ?_
  have hBank :
      (∑ i : AlignedHighBoxKey (alignedBasePrivateSites (query q)) a,
        |value (anchor q i) (request q) col|) =
      ∑ i : AlignedHighBoxKey (alignedBasePrivateSites (query q)) a,
        |(alignedCappedZetaTable sites cap seed).get (rank (anchor q i))| := by
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg abs (hTable (rank (anchor q i)))
  rw [hBank]
  exact selectorHighRankMajor_redistributedAbsMass sites cap (query q) a t hat observe (hc q)

set_option maxRecDepth 1800 in
set_option maxHeartbeats 1500000 in
open Classical in
/-- The regional rank-major bank obeys the absolute dictionary bound
with its actual raw operands and common LCM scale. -/
theorem selectorHighRankMajor_regionalAbsMass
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
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      (Nat.lcmUpto (2*M) : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites (query q) → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), |observe ((alignedDescendantEquiv (query q)).symm u).val| := by
  intro query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  let signsL := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QL q))ᵀ *ᵥ walshVectorEquiv k (aR q))
  let signsR := (walshVectorEquiv k).symm
    ((walshOuterRestriction Ξ (QR q))ᵀ *ᵥ walshVectorEquiv k (aL q))
  have hCounts : Fintype.card (alignedBasePrivateSites (query q)) = 2*M ∧
      (ordinaryLeafSites (query q)).card = 2*k :=
    highWalshQuery_sharedCounts position (QL q) (QR q) (normalL q) (normalR q) signsL signsR
  have hMass := selectorHighRankMajor_ownerAbsMass sites cap query a t hat (fun _ _ => observe)
    mem base jobs jobIndex q col hc copied key route request select owner hCopy hSelect hRoute
    (by intro b; rw [hCounts.1,hCounts.2]; exact hTable b)
  simpa only [hCounts.1] using hMass


/-- Run the shift's contribution producer and consume its emitted row count. -/
def selectorHighNativeOwnerPassBody (pProduce pScatter : ℕ) : Stmt :=
  .call pProduce [v 0,v 1,v 2] 3 ;;
  .call pScatter [v 0,v 3,v 2] 0

/-- Publish the current tile's selector-output arrays for the owner pass. -/
def selectorHighNativeOwnerDescriptorBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (v 2) ;;
  .store (v 0 +' k 2) (v 3)


/-- Adapt a tile's separate ID and product arrays to the owner-pass row ABI.
The descriptor contains the ID base, product base and row count in that order. -/
def selectorHighNativePackedOwnerProducerBody (pPack : ℕ) : Stmt :=
  .set 4 (M (v 1 +' k 2)) ;;
  .call pPack [v 0,M (v 1),M (v 1 +' k 1),v 4] 3 ;;
  .set 0 (v 4)






/-- Look up a tile's five prepared arguments. The cell before the slab
stores the base of the immutable argument table. -/
def selectorHighNativeIndexedPreparedTileBody (pPrepared : ℕ) : Stmt :=
  .set 2 (M (v 1 -' k 1) +' k 5 *' v 0) ;;
  .call pPrepared [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),
    M (v 2 +' k 3),M (v 2 +' k 4),v 1] 0


/-- Publish the descriptor and execute the owner pass for a prepared tile. -/
def selectorHighNativePreparedTileBody (pDesc pOwner : ℕ) : Stmt :=
  .call pDesc [v 1,v 2,v 3,v 4] 6 ;;
  .call pOwner [v 0,v 1,v 5] 0



/-- Clear the raw kernel's fixed scratch and mailbox cells while retaining
the outer dispatcher controls at addresses 77 through 80. -/
def selectorHighClearTileScratch : List EndStatement.Instr :=
  (List.range 77).map fun a => .add (a : ℤ) cZERO cZERO



/-- Use the same compiled program for a callback whose native heap ends
before the raw selector arena. The code and the stack layout are identical. -/
def selectorHighCallbackSetting {w : ℕ} (S : Setting w)
    (heap : ℕ) (hHeap : heap ≤ S.lim.space) : Setting w :=
  { S with
    toSizes := { S.toSizes with
      lim := { S.lim with space := heap }
      fits := ⟨S.fits.word, by change 2 * (heap : ℤ) < (2 : ℤ)^w; have := S.fits.space; omega, S.fits.stack, S.fits.pool_lt⟩ } }







/-- Write the six native callback arguments at the record pointer in
the last word of the packed selector descriptor. -/
def selectorHighPackedArgsWriterBody : Stmt :=
  .set 4 (M (v 0 +' k 10)) ;;
  .store (v 4) (v 1) ;;
  .store (v 4 +' k 1) (v 2) ;;
  .store (v 4 +' k 2) (M (v 0 +' k 1)) ;;
  .store (v 4 +' k 3) (M (v 0 +' k 5)) ;;
  .store (v 4 +' k 4) (M (v 0 +' k 6)) ;;
  .store (v 4 +' k 5) (v 3)



/-- Populate the companion argument records in descriptor order. All
tiles in a shift borrow the same row buffer and descriptor scratch. -/
def selectorHighPackedArgsSweepBody (pWrite : ℕ) : Stmt :=
  .for 5 (v 1) (.call pWrite [v 0 +' k 11 *' v 5,v 2,v 3,v 4] 6)

/-- The six callback words of each tile follow its six scatter words.
Preservation is measured against just the callback words written by the sweep. -/
def SelectorHighCompanionOutside (records total z : ℕ) : Prop :=
  ∀ j < total, Outside (records+12*j) 6 z







/-- Load the callback arguments from an initialized six-word tile record.
The relay places its address in mailbox cell 64. -/
def selectorHighStageCallbackBody : Stmt :=
  .set 6 (M (k 64)) ;;
  .set 0 (M (v 6)) ;;
  .set 1 (M (v 6 +' k 1)) ;;
  .set 2 (M (v 6 +' k 2)) ;;
  .set 3 (M (v 6 +' k 3)) ;;
  .set 4 (M (v 6 +' k 4)) ;;
  .set 5 (M (v 6 +' k 5)) ;;
  .set 6 (k 0)






/-- A caller cell outside the cleaned tile's arena, available in either
the ordinary caller prefix or the untouched suffix. -/
def SelectorHighCleanedCallerCell {w : ℕ} (J : SelectorTileScheduledJob w)
    (stop z : ℕ) : Prop :=
  J.b.RuntimeCallerCell J.p.start (z : ℤ) ∨ stop ≤ z ∧ J.d.Protected z


/-- Link the staged high tile at an absolute dispatcher position. -/
def selectorHighStagedTileCode (G : CodeLayout) (pDesc entry pos : ℕ) : List EndStatement.Instr :=
  let stage := compileStmt G selectorHighStageCallbackBody pos
  let rawPos := pos+stage.length
  let callback := selectorHighNativePreparedTileBody pDesc entry
  stage ++ selectorTileRuntimeBatch rawPos ++ selectorHighClearTileScratch ++
    compileStmt G callback (rawPos+1015+77)


/-- Write the two cleanup arguments after the six scatter-continuation
arguments, leaving those arguments intact. -/
def selectorHighCleanupRecordTailBody : Stmt :=
  .store (v 0 +' k 6) (v 1) ;;
  .store (v 0 +' k 7) (v 2)


/-- Populate one complete companion record from the packed row and its
arena bounds. -/
def selectorHighPackedCleanedArgsWriterBody (pArgs pTail : ℕ) : Stmt :=
  .call pArgs [v 0,v 1,v 2,v 3] 6 ;;
  .call pTail [M (v 0 +' k 10),v 4,v 4 -' v 5] 6



/-- Populate the companion records in order using a table of arena bounds. -/
def selectorHighPackedCleanedArgsSweepBody (pWrite : ℕ) : Stmt :=
  .for 6 (v 1) (.call pWrite
    [v 0 +' k 11 *' v 6,v 2,v 3,v 4,M (v 5 +' k 2 *' v 6),M (v 5 +' k 2 *' v 6 +' k 1)] 7)

def SelectorHighCleanedCompanionOutside (records total z : ℕ) : Prop :=
  ∀ j < total, Outside (records+14*j) 8 z

def SelectorHighCleanedCompanionData (records rows desc hi : ℕ)
    (ids products count cut stop : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℤ) : Prop :=
  (∀ k : Fin 6, mem (records+14*j+k.val) =
    ([rows,desc,ids j,products j,count j,hi] : List ℤ)[k.val]) ∧
  mem (records+14*j+6) = (cut j : ℤ) ∧ mem (records+14*j+7) = -(↑(stop j-cut j) : ℤ)



/-- Reset the loop's return slot before the seven-local high dispatcher. -/
def selectorHighPackedCleanedArgsSweepEntryBody (pWrite : ℕ) : Stmt :=
  selectorHighPackedCleanedArgsSweepBody pWrite ;; .set 7 (k 0)


/-- Link the staged high tile at an absolute dispatcher position. -/
def selectorHighCleanedStagedTileCode (G : CodeLayout) (pDesc entry pos : ℕ) : List EndStatement.Instr :=
  let stage := compileStmt G selectorHighStageCallbackBody pos
  let rawPos := pos+stage.length
  let callback := selectorHighNativePreparedTileBody pDesc entry
  stage ++ selectorTileRuntimeBatch rawPos ++
    selectorHighPackedArenaCleanup (rawPos+1015) ++
    compileStmt G callback (rawPos+1106)


/-- Restrict the canonical owner incidences to the rows assigned to a tile. -/
noncomputable def selectorHighCoverageRoute {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) : Finset (Fin groups) := by
  classical
  exact ((route z).attach.filter fun g => (cover.symm ⟨z,g⟩).1 = j).image Subtype.val

theorem selectorHighCoverageRoute_mem {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) (g : Fin groups) :
    g ∈ selectorHighCoverageRoute route cover j z ↔
      ∃ hg : g ∈ route z, (cover.symm ⟨z,⟨g,hg⟩⟩).1 = j := by
  classical
  unfold selectorHighCoverageRoute
  constructor
  · intro h
    obtain ⟨g',hg',rfl⟩ := Finset.mem_image.mp h
    exact ⟨g'.property,(Finset.mem_filter.mp hg').2⟩
  · rintro ⟨hg,hj⟩
    exact Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,hj⟩,rfl⟩

/-- A tile's rows enumerate its restricted incidences without duplicates. -/
noncomputable def selectorHighCoverageLocal {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z))) (j : Fin total) :
    Fin (count j) ≃ (Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z)) := by
  classical
  let f (r : Fin (count j)) : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) :=
    let x := cover ⟨j,r⟩
    ⟨x.1,⟨x.2.val,(selectorHighCoverageRoute_mem route cover j x.1 x.2.val).mpr
      ⟨x.2.property,congrArg Sigma.fst (cover.symm_apply_apply ⟨j,r⟩)⟩⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro r r' h
    have he : cover ⟨j,r⟩ = cover ⟨j,r'⟩ :=
      Sigma.subtype_ext
        (congrArg (fun x : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) => x.1) h)
        (congrArg (fun x : Σ z : Fin width, ↥(selectorHighCoverageRoute route cover j z) => x.2.val) h)
    have := cover.injective he
    exact (Sigma.mk.inj_iff.mp this).2.eq
  · rintro ⟨z,g⟩
    obtain ⟨hg,hj⟩ := (selectorHighCoverageRoute_mem route cover j z g.val).mp g.property
    let x := cover.symm ⟨z,⟨g.val,hg⟩⟩
    have unpack (y : Σ k, Fin (count k)) (k : Fin total) (hk : y.1 = k) :
        (⟨k,hk ▸ y.2⟩ : Σ k, Fin (count k)) = y := by
      subst k
      rfl
    refine ⟨hj ▸ x.2,?_⟩
    have hx : cover ⟨j,hj ▸ x.2⟩ = ⟨z,⟨g.val,hg⟩⟩ := by
      rw [unpack x j hj]
      exact cover.apply_symm_apply _
    exact Sigma.subtype_ext (congrArg (fun x : Σ z : Fin width, ↥(route z) => x.1) hx)
      (congrArg (fun x : Σ z : Fin width, ↥(route z) => x.2.val) hx)

/-- The scatter order for an individual tile is induced by the checked
coverage of the complete schedule. -/
noncomputable def selectorHighCoverageOrder {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z))) (j : Fin total) :
    Fin (count j) ≃ Fin (ownerRouteIncidences (selectorHighCoverageRoute route cover j)).length :=
  (selectorHighCoverageLocal route cover j).trans
    (ownerRouteIncidencePairEquiv (selectorHighCoverageRoute route cover j)).symm



/-- Transport a routed coefficient through the restriction to a tile. -/
def selectorHighCoverageInclusion {total width groups : ℕ}
    {count : Fin total → ℕ} (route : Fin width → Finset (Fin groups))
    (cover : (Σ j, Fin (count j)) ≃ (Σ z : Fin width, ↥(route z)))
    (j : Fin total) (z : Fin width) (g : ↥(selectorHighCoverageRoute route cover j z)) :
    ↥(route z) :=
  ⟨g.val,by
    obtain ⟨hg,_⟩ := (selectorHighCoverageRoute_mem route cover j z g.val).mp g.property
    exact hg⟩





/-- Static heap placement for a packed high tile and its six-word argument record. -/
structure SelectorHighPackedTilePlacement {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    (rows desc record hi width : ℕ) (keep : ℕ → Prop) : Prop where
  resultsLower : 77 ≤ J.b.results
  recordAddress : J.scatter.desc+6 = (record : ℤ)
  recordFit : record+6 ≤ S.lim.space
  recordKeep : ∀ k : Fin 6, keep (record+k.val)
  caller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
    J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ)
  arena : S.lim.space ≤ J.p.start
  table : J.d.table+J.d.bits ≤ 81 ∨ (S.lim.space : ℤ) ≤ J.d.table
  arenaWord : (J.p.power : ℤ) ≤ S.lim.word
  descFit : desc+3 ≤ S.lim.space
  rowsFit : rows+2*J.b.count ≤ S.lim.space
  idsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count)
  productsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count)
  slabApart : Apart rows (2*J.b.count) hi width
  idsFit : J.ids.toNat+J.b.count ≤ S.lim.space
  productsFit : J.b.results.toNat+J.b.count ≤ S.lim.space
  slabFit : hi+width ≤ S.lim.space
  descIDs : Apart desc 3 J.ids.toNat J.b.count
  descProducts : Apart desc 3 J.b.results.toNat J.b.count
  descSlab : Apart desc 3 hi width
  keepCells : ∀ z, keep z →
    J.b.RuntimeCallerCell J.p.start (z : ℤ) ∧
    Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z
  rowsLower : 81 ≤ rows
  descLower : 81 ≤ desc

def selectorHighStagedTileFuel {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w) : ℕ :=
  stepsPerStep S.disp*45+stepsPerStep S.disp*(120*J.b.count+125)+77+
    ((16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+((10*J.b.count+2)+20)+26)


structure SelectorHighPackedCleanedPlacement {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w)
    (rows desc record hi width stop : ℕ) (current keep : ℕ → Prop) : Prop where
  resultsLower : 77 ≤ J.b.results
  recordAddress : J.scatter.desc+6 = (record : ℤ)
  recordFit : record+6 ≤ S.lim.space
  recordKeep : ∀ k : Fin 6, current (record+k.val)
  caller : ∀ z : Fin width, 81 ≤ ((hi+z.val : ℕ) : ℤ) ∧
    J.b.RuntimeCallerCell J.p.start ((hi+z.val : ℕ) : ℤ)
  arenaEnd : J.p.endAddress ≤ stop
  tailDiv : ∀ x : ℕ, stop ≤ x → x < S.lim.space → J.d.Protected x
  top : (stop : ℤ) < (2 : ℤ)^(w-1)
  idsEnd : J.ids+J.b.count ≤ (J.p.start : ℤ)
  productsEnd : J.b.results+J.b.count ≤ (J.p.start : ℤ)
  sourceWord : ∀ k < J.b.count, |J.b.source k| ≤ S.lim.word
  table : J.d.table+J.d.bits ≤ 81 ∨ (J.p.start : ℤ) ≤ J.d.table
  descFit : desc+3 ≤ S.lim.space
  rowsFit : rows+2*J.b.count ≤ S.lim.space
  idsApart : Apart J.ids.toNat J.b.count rows (2*J.b.count)
  productsApart : Apart J.b.results.toNat J.b.count rows (2*J.b.count)
  slabApart : Apart rows (2*J.b.count) hi width
  idsFit : J.ids.toNat+J.b.count ≤ S.lim.space
  productsFit : J.b.results.toNat+J.b.count ≤ S.lim.space
  slabFit : hi+width ≤ S.lim.space
  descIDs : Apart desc 3 J.ids.toNat J.b.count
  descProducts : Apart desc 3 J.b.results.toNat J.b.count
  descSlab : Apart desc 3 hi width
  keepCells : ∀ z, keep z →
    SelectorHighCleanedCallerCell J stop z ∧
    Outside rows (2*J.b.count) z ∧ Outside hi width z ∧ Outside desc 3 z
  rowsLower : 81 ≤ rows
  descLower : 81 ≤ desc

/-- Only the read cells of jobs that can still run need to survive a cleanup. -/
def SelectorHighPendingCells {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (base total : ℕ) (permanent : ℕ → Prop) (j a : ℕ) : Prop :=
  permanent a ∨ ∃ i, j ≤ i ∧ i < total ∧ (jobs i).ReadCell (base+11*(i : ℤ)) (a : ℤ)

/-- Place each arena after the preceding arenas and their division tables.
The division table for the current tile begins at its arena's end. -/
def selectorHighAscendingArena (shape : ℕ → SelectorTileArena) (divisionBits : ℕ → ℕ)
    (lowEnd j : ℕ) : SelectorTileArena :=
  { shape j with start := lowEnd+
    ∑ i ∈ Finset.range j, (({ shape i with start := 0 } : SelectorTileArena).endAddress+divisionBits i) }







def selectorHighCleanedStagedTileFuel {w : ℕ} (S : Setting w) (J : SelectorTileScheduledJob w) (stop : ℕ) : ℕ :=
  stepsPerStep S.disp*45+stepsPerStep S.disp*(120*J.b.count+125)+(5*(stop-J.p.start)+87)+
    ((16*J.d.bits+31)*J.b.count+2+J.p.runtimeCoreFuel J.h J.F+((10*J.b.count+2)+20)+26)





/-- The variable cost of one cleaned tile, including its visitor. -/
def SelectorTileScheduledJob.cleanedShiftTileCharge {w : ℕ}
    (J : SelectorTileScheduledJob w) (S : Setting w) (work : ℕ) : ℕ :=
  stepsPerStep S.disp*(work+310)+selectorBatchDispatchCharge J.b.count
    (selectorHighCleanedStagedTileFuel S J (J.p.endAddress+J.d.bits))


/-- Enumerate the tiles for one physical shift in group order and then
in the provided order of tiles within each group. -/
def selectorHighShiftTileList {G T : Type*} (groups : List G)
    (tiles : G → List T) (shift : G → ℕ) (q : ℕ) : List (Sigma fun _ : G => T) :=
  (groups.filter (fun g => shift g == q)).sigma tiles

theorem selectorHighShiftTileList_mem {G T : Type*} {groups : List G}
    {tiles : G → List T} {shift : G → ℕ} {q : ℕ} {p : Sigma fun _ : G => T} :
    p ∈ selectorHighShiftTileList groups tiles shift q ↔
      p.fst ∈ groups ∧ shift p.fst = q ∧ p.snd ∈ tiles p.fst := by
  rcases p with ⟨g,t⟩
  simp only [selectorHighShiftTileList, List.mem_sigma, List.mem_filter, beq_iff_eq, and_assoc]

/-- The list gives the exact dispatcher enumeration when its input
group and tile lists represent the corresponding finite sets. -/
noncomputable def selectorHighShiftTileList_equiv {G T : Type*}
    (groups : List G) (tiles : G → List T) (shift : G → ℕ) (q : ℕ)
    (groupSet : Finset G) (tileSet : G → Finset T)
    (hGroups : groups.Nodup) (hTiles : ∀ g, (tiles g).Nodup)
    (hGroupSet : ∀ g, g ∈ groups ↔ g ∈ groupSet)
    (hTileSet : ∀ g t, t ∈ tiles g ↔ t ∈ tileSet g) :
    Fin (selectorHighShiftTileList groups tiles shift q).length ≃
      {p // p ∈ (groupSet.filter (fun g => shift g = q)).sigma tileSet} := by
  classical
  exact
    ((hGroups.filter _).sigma hTiles).getEquiv _ |>.trans
    (Equiv.subtypeEquivRight fun p => by
      change p ∈ selectorHighShiftTileList groups tiles shift q ↔ _
      rcases p with ⟨g,t⟩
      rw [selectorHighShiftTileList_mem, Finset.mem_sigma, Finset.mem_filter,
        hGroupSet, hTileSet, and_assoc])

@[simp] theorem selectorHighShiftTileList_equiv_val {G T : Type*}
    (groups : List G) (tiles : G → List T) (shift : G → ℕ) (q : ℕ)
    (groupSet : Finset G) (tileSet : G → Finset T)
    (hGroups : groups.Nodup) (hTiles : ∀ g, (tiles g).Nodup)
    (hGroupSet : ∀ g, g ∈ groups ↔ g ∈ groupSet)
    (hTileSet : ∀ g t, t ∈ tiles g ↔ t ∈ tileSet g)
    (j : Fin (selectorHighShiftTileList groups tiles shift q).length) :
    (selectorHighShiftTileList_equiv groups tiles shift q groupSet tileSet
      hGroups hTiles hGroupSet hTileSet j).val =
        (selectorHighShiftTileList groups tiles shift q).get j := rfl


/-- Depth-independent coefficient for a cleaned tile, including a
depth-linear bound on the native visitor work. -/
def selectorHighCleanedMachineCoeff (i k j rank bitSlope tick visitCoeff : ℕ) : ℕ :=
  selectorArenaPreparedMachineCoeff i k j rank 0 1+
    (5*(53+3*rank*rank+4*rank)+87+5*(21+90*(1+2*rank)))+
    (21*bitSlope+41+78+tick*290+tick*(visitCoeff+310))




/-- Copy the arena endpoints from the immutable visitor argument rows to
the two-column table consumed by the cleaned record sweep. -/
def selectorHighCleanupBoundsBody (argc cutField stopField : ℕ) : Stmt :=
  .for 3 (v 1) (
    .set 4 (v 0 +' k argc *' v 3) ;;
    .store (v 2 +' k 2 *' v 3) (M (v 4 +' k cutField)) ;;
    .store (v 2 +' k 2 *' v 3 +' k 1) (M (v 4 +' k stopField)))




/-- Convert the boundaries of contiguous tile slices to the base and
count records read by the native shift dispatcher. -/
def oracleLightHighShiftCSRDescriptorsBody (stride : ℕ) : Stmt :=
  .for 4 (v 1) (
    .set 5 (M (v 0 +' v 4)) ;;
    .set 6 (M (v 0 +' v 4 +' k 1)) ;;
    .store (v 2 +' k 2 *' v 4) (v 3 +' k stride *' v 5) ;;
    .store (v 2 +' k 2 *' v 4 +' k 1) (v 6 -' v 5))



/-- Stably bucket tile IDs by shift and publish one view of the sorted
ID array per shift, including the empty views. -/
def oracleLightHighShiftBucketsBody (pBuckets pDescriptors : ℕ) : Stmt :=
  .call pBuckets [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pDescriptors [v 5,v 4,v 6,v 2] 0



section

open ThreeSumApsp

/-- The stable sort gives a bijection between the local positions of a
shift and the original tile IDs with that shift key. -/
noncomputable def selectorHighShiftBucketEquiv (shift : ℕ → ℕ) (n q : ℕ) :
    Fin (cntEq shift q n) ≃ {i : Fin n // shift i.val = q} := by
  have bounds (i : {i : Fin n // shift i.val = q}) :
      cntLt shift q n ≤ sortPos shift n i.val.val ∧
      sortPos shift n i.val.val < cntLt shift q n + cntEq shift q n := by
    simpa only [cntLt_succ_left] using
      (selectorSortPos_in_bucket_iff shift i.val.isLt).mpr i.property
  let f (i : {i : Fin n // shift i.val = q}) : Fin (cntEq shift q n) :=
    ⟨sortPos shift n i.val.val - cntLt shift q n,by have := bounds i; omega⟩
  have hf (i : {i : Fin n // shift i.val = q}) :
      cntLt shift q n + (f i).val = sortPos shift n i.val.val := by
    dsimp [f]
    have := bounds i
    omega
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro a b h
    apply Subtype.ext
    apply Fin.ext
    exact eq_of_sortPos_eq (kf := shift) a.val.isLt b.val.isLt (by rw [← hf a,← hf b,h])
  · intro j
    have hPos : cntLt shift q n + j.val < n := by
      have h := cntLt_le (kf := shift) (q+1) n
      rw [cntLt_succ_left] at h
      have := j.isLt
      omega
    obtain ⟨i,hi,hSort⟩ := exists_sortPos_eq shift hPos
    have hKey := (selectorSortPos_in_bucket_iff shift (b := q) hi).mp (by
      rw [hSort,cntLt_succ_left]
      have := j.isLt
      omega)
    let x : {i : Fin n // shift i.val = q} := ⟨⟨i,hi⟩,hKey⟩
    refine ⟨x,Fin.ext ?_⟩
    have h := hf x
    change cntLt shift q n+(f x).val = sortPos shift n i at h
    omega




/-- Enumerate shifts and their sorted tile positions as the original
tile IDs. This is the permutation used by the concrete bucket layout. -/
noncomputable def selectorHighShiftTileIndexEquiv {n passes : ℕ}
    (shift : Fin n → Fin passes) (key : ℕ → ℕ)
    (hKey : ∀ i : Fin n, key i.val = (shift i).val) :
    (Σ q : Fin passes, Fin (cntEq key q.val n)) ≃ Fin n :=
  (Equiv.sigmaCongrRight (fun q =>
    (selectorHighShiftBucketEquiv key n q.val).trans
      (Equiv.subtypeEquivRight (fun i => by rw [hKey i]; exact Fin.val_inj)))).trans
    (Equiv.sigmaFiberEquiv shift)

@[simp] theorem selectorHighShiftTileIndexEquiv_apply {n passes : ℕ}
    (shift : Fin n → Fin passes) (key : ℕ → ℕ)
    (hKey : ∀ i : Fin n, key i.val = (shift i).val)
    (q : Fin passes) (j : Fin (cntEq key q.val n)) :
    selectorHighShiftTileIndexEquiv shift key hKey ⟨q,j⟩ =
      (selectorHighShiftBucketEquiv key n q.val j).val := rfl

/-- Join the complete ragged tile traversals of the physical shifts.
The row count of a tile is the product of its two clipped dimensions. -/
noncomputable def selectorHighGlobalRaggedRouteCover
    {w n passes width groups : ℕ} (shift : Fin n → Fin passes)
    (key : ℕ → ℕ) (hKey : ∀ i : Fin n, key i.val = (shift i).val)
    (job : Fin n → SelectorTileScheduledJob w) (fallback : SelectorTileScheduledJob w)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (tileRows tileCols : Fin passes → Fin groups → ℕ)
    (hRows : ∀ q g, 0 < tileRows q g) (hCols : ∀ q g, 0 < tileCols q g)
    (tiles : ∀ q : Fin passes, Fin (cntEq key q.val n) ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows (route q)) 1 (tileRows q) (tileCols q))
    (hCount : ∀ q (j : Fin (cntEq key q.val n)),
      let t := tiles q j
      let i := (selectorHighShiftBucketEquiv key n q.val j).val
      (job i).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows (route q) t.1) (tileRows q t.1) t.2.1.val *
          selectorTileLiveLength 1 (tileCols q t.1) t.2.2.val) :
    (Σ i : Fin n, Fin (job i).b.count) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) := by
  let jobs (q : Fin passes) (j : ℕ) :=
    if hj : j < cntEq key q.val n then job (selectorHighShiftBucketEquiv key n q.val ⟨j,hj⟩).val else fallback
  let tileIndex := selectorHighShiftTileIndexEquiv shift key hKey
  let localCover (q : Fin passes) :
      (Σ j : Fin (cntEq key q.val n), Fin (job (selectorHighShiftBucketEquiv key n q.val j).val).b.count) ≃
        (Σ z : Fin width, ↥(route q z)) :=
    (Equiv.sigmaCongrRight (fun j => finCongr (by dsimp only [jobs]; rw [dif_pos j.isLt]))).trans
      ((selectorOwnerRaggedSingleColumnCoverage (jobs q) (route q) (tileRows q) (tileCols q)
        (hRows q) (hCols q) (tiles q) (by
          intro j
          dsimp only [jobs]; rw [dif_pos j.isLt]
          exact hCount q j)).trans
        (ownerRouteIncidencePairEquiv (route q)))
  exact ((Equiv.sigmaCongrLeft (β := fun i => Fin (job i).b.count) tileIndex).symm.trans
    (Equiv.sigmaAssoc (fun (q : Fin passes) (j : Fin (cntEq key q.val n)) => Fin (job (tileIndex ⟨q,j⟩)).b.count))).trans (Equiv.sigmaCongrRight localCover)


/-- Restrict a global row cover to one sorted shift slice. The global
cover records the shift of every routed incidence. -/
noncomputable def selectorHighSortedRouteCover
    {n passes width groups : ℕ}
    (shift : ℕ → ℕ) (count : Fin n → ℕ)
    (route : Fin passes → Fin width → Finset (Fin groups))
    (cover : (Σ i : Fin n, Fin (count i)) ≃ (Σ q : Fin passes, Σ z : Fin width, ↥(route q z)))
    (hShift : ∀ row, (cover row).fst.val = shift row.fst.val) (q : Fin passes) :
    (Σ j : Fin (cntEq shift q.val n), Fin (count (selectorHighShiftBucketEquiv shift n q.val j).val)) ≃
      (Σ z : Fin width, ↥(route q z)) := by
  let e := selectorHighShiftBucketEquiv shift n q.val
  let rows := Equiv.sigmaCongrLeft (β := fun i => Fin (count i.val)) e
  let liftRow (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      Σ i : Fin n, Fin (count i) := ⟨(rows u).fst.val,(rows u).snd⟩
  have hq (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      (cover (liftRow u)).fst = q := Fin.ext ((hShift _).trans (rows u).fst.property)
  let f (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      Σ z : Fin width, ↥(route q z) :=
    cast (congrArg (fun q => Σ z : Fin width, ↥(route q z)) (hq u)) (cover (liftRow u)).snd
  have hPair (u : Σ j : Fin (cntEq shift q.val n), Fin (count (e j).val)) :
      (⟨q,f u⟩ : Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) = cover (liftRow u) := by
    unfold f
    exact Sigma.ext (hq u).symm (cast_heq _ _)
  apply Equiv.ofBijective f
  constructor
  · intro a b hab
    have hRows : liftRow a = liftRow b := cover.injective (by rw [← hPair a,← hPair b,hab])
    apply rows.injective
    apply Sigma.ext
    · exact Subtype.ext (congrArg Sigma.fst hRows)
    · exact (Sigma.ext_iff.mp hRows).2
  · intro z
    let r := cover.symm ⟨q,z⟩
    have hR : cover r = ⟨q,z⟩ := cover.apply_symm_apply _
    have hr : shift r.fst.val = q.val :=
      (hShift r).symm.trans (congrArg (fun p => p.fst.val) hR)
    let u := rows.symm ⟨⟨r.fst,hr⟩,r.snd⟩
    have hU : liftRow u = r := by
      unfold liftRow u
      rw [rows.apply_symm_apply]
    refine ⟨u,?_⟩
    have hz : (⟨q,f u⟩ : Σ q : Fin passes, Σ z : Fin width, ↥(route q z)) = ⟨q,z⟩ :=
      (hPair u).trans (hU ▸ hR)
    exact eq_of_heq (Sigma.ext_iff.mp hz).2





end


/-- Group tile IDs, publish the resulting slices, and consume them in ordinal order. -/
def oracleLightHighNativeBucketsAndSweepBody (pSchedule pSweep : ℕ) : Stmt :=
  .call pSchedule [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .call pSweep [v 6,v 4,v 7] 0


/-- Publish the shift descriptors and sweep the already initialized slab. -/
def oracleLightHighNativePublishAndSweepBody (pPublish pSweep : ℕ) : Stmt :=
  .call pPublish [v 0,v 1,v 2] 4 ;;
  .call pSweep [v 2,v 1,v 3] 0


/-- Materialize the bounds table while retaining the six arguments of the
following companion-record sweep. -/
def selectorHighCleanupBoundsThenFrameBody (pBounds : ℕ) : Stmt :=
  .call pBounds [v 6,v 1,v 5] 7 ;; .set 6 (k 0) ;; .set 7 (k 0)









private theorem selectorHighAbsLocalWeight (a : Fin 4) (b : Fin 3) :
    (∑ l : Option (Bool × Bool), |(highNormalWeight l a : ℤ)| * |(highOppositeWeight l b : ℤ)|) ≤ 4 := by
  fin_cases a <;> fin_cases b <;> decide +kernel

open Classical in
/-- Bound the absolute dictionary mass even when all suffix labels are
included. This bound applies to any filtered subset used by the high path. -/
theorem selectorHighDictionary_absMass_le
    {L : ℕ} (left right : WalshOperandWords L → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hLeft : ∀ u, |left u| ≤ B) (hRight : ∀ u, |right u| ≤ B) :
    (∑ leaf : WalshSuffixLeaf L, |highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf|) ≤
      (12 : ℤ)^(2*L)*B^2*4^(2*L) := by
  let nl (u : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highNormalWeight (leaf (.inl i)) (u.1 i) : ℤ)|
  let ol (u : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highOppositeWeight (leaf (.inr i)) (u.2 i) : ℤ)|
  let nr (v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highNormalWeight (leaf (.inr i)) (v.1 i) : ℤ)|
  let orr (v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :=
    ∏ i : Fin L, |(highOppositeWeight (leaf (.inl i)) (v.2 i) : ℤ)|
  have hL (leaf : WalshSuffixLeaf L) :
      |highWalshLeftDictionary left leaf| ≤ ∑ u, |left u| *(nl u leaf*ol u leaf) := by
    unfold highWalshLeftDictionary
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,Finset.abs_prod,nl,ol,le_refl]
  have hR (leaf : WalshSuffixLeaf L) :
      |highWalshRightDictionary right leaf| ≤ ∑ v, |right v| *(orr v leaf*nr v leaf) := by
    unfold highWalshRightDictionary
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp only [abs_mul,Finset.abs_prod,orr,nr,le_refl]
  have hLeaf (u v : WalshOperandWords L) :
      (∑ leaf : WalshSuffixLeaf L, (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf)) ≤ (4 : ℤ)^(2*L) := by
    let K (p : Fin L ⊕ Fin L) (l : Option (Bool × Bool)) : ℤ :=
      match p with
      | .inl i => |(highNormalWeight l (u.1 i) : ℤ)| * |(highOppositeWeight l (v.2 i) : ℤ)|
      | .inr i => |(highNormalWeight l (v.1 i) : ℤ)| * |(highOppositeWeight l (u.2 i) : ℤ)|
    calc
      _ = ∑ leaf : WalshSuffixLeaf L, ∏ p, K p (leaf p) := by
        apply Finset.sum_congr rfl
        intro leaf _
        rw [Fintype.prod_sum_type]
        simp only [K,Finset.prod_mul_distrib,nl,ol,nr,orr]
        ring
      _ = ∏ p, ∑ l, K p l := (Fintype.prod_sum K).symm
      _ ≤ ∏ _ : Fin L ⊕ Fin L, (4 : ℤ) := by
        apply Finset.prod_le_prod
        · intro p _
          apply Finset.sum_nonneg
          intro l _
          cases p <;> simp [K] <;> positivity
        · intro p _
          cases p with
          | inl i => exact selectorHighAbsLocalWeight (u.1 i) (v.2 i)
          | inr i => exact selectorHighAbsLocalWeight (v.1 i) (u.2 i)
      _ = _ := by simp [two_mul]
  have hPos (u v : WalshOperandWords L) (leaf : WalshSuffixLeaf L) :
      0 ≤ (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf) := by
    unfold nl ol orr nr
    positivity
  have hCard : (Fintype.card (WalshOperandWords L) : ℤ) = (12 : ℤ)^L := by
    simp only [WalshOperandWords,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  calc
    _ ≤ ∑ leaf : WalshSuffixLeaf L,
        (∑ u : WalshOperandWords L, |left u| *(nl u leaf*ol u leaf)) *
        (∑ v : WalshOperandWords L, |right v| *(orr v leaf*nr v leaf)) := by
      apply Finset.sum_le_sum
      intro leaf _
      rw [abs_mul]
      exact mul_le_mul (hL leaf) (hR leaf) (abs_nonneg _) ((abs_nonneg _).trans (hL leaf))
    _ = ∑ u : WalshOperandWords L, ∑ v : WalshOperandWords L,
        (|left u| *|right v|) * ∑ leaf : WalshSuffixLeaf L,
          (nl u leaf*ol u leaf)*(orr v leaf*nr v leaf) := by
      simp_rw [Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro leaf _
      ring
    _ ≤ ∑ _u : WalshOperandWords L, ∑ _v : WalshOperandWords L, B^2*4^(2*L) := by
      apply Finset.sum_le_sum
      intro u _
      apply Finset.sum_le_sum
      intro v _
      rw [pow_two B]
      exact mul_le_mul (mul_le_mul (hLeft u) (hRight v) (abs_nonneg _) hB)
        (hLeaf u v) (Finset.sum_nonneg fun leaf _ => hPos u v leaf) (mul_nonneg hB hB)
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hCard]
      rw [two_mul,pow_add]
      ring

/-- The all-label dictionary bound still fits the existing physical
word budget after summing across both translation lists and scaling by the LCM. -/
theorem selectorHighDictionary_absMass_word
    {n M k left right : ℕ} (hn : 0 < n)
    (hM : 3*M ≤ Nat.log 2 n+1) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    (Nat.lcmUpto (2*M) : ℤ)*left*right*
      ((12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))) ≤ (2*n : ℤ)^132 := by
  have hLcm := walshRedistribution_lcm_poly_le (H := 2*M) hn (by omega)
  have hBase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hRaw : 12^(2*(M+k)) ≤ (2 : ℕ)^(8*(M+k)) := calc
    _ ≤ (2^4)^(2*(M+k)) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]; congr 1; omega
  have hMass : left*right*(12^(2*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k))) ≤
      (2*n)^65 := calc
    _ ≤ (2^M*2^M)*((2 : ℕ)^(8*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k))) := by gcongr
    _ = 2^(16*(M+k)) := by
      rw [show (4 : ℕ) = 2^2 by decide, mul_pow,← pow_mul,← pow_mul,← pow_mul]
      simp only [← pow_add]
      congr 1
      omega
    _ ≤ (2^(Nat.log 2 n+1))^65 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hNat : Nat.lcmUpto (2*M)*(left*right*
      (12^(2*(M+k))*(2^(M+k)*2^k)^2*4^(2*(M+k)))) ≤ (2*n)^132 := calc
    _ ≤ (2*n)^60*(2*n)^65 := Nat.mul_le_mul hLcm hMass
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hInt := Int.ofNat_le.mpr hNat
  push_cast at hInt
  simpa only [mul_assoc] using hInt

/-- Source gating and the regional crop preserve the physical raw-operand
bound before the dictionary products are evaluated. -/
theorem selectorHighRegionalSourceGatedOperands_abs_le
    {M k : ℕ} {Region : Type*} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (hLeft : ∀ Q n f h, |left Q n f h| ≤ 1)
    (hRight : ∀ Q n f h, |right Q n f h| ≤ 1) :
    let operands := walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR i j run
    (∀ u, |operands.1 u| ≤ (2 : ℤ)^(M+k)*2^k) ∧
    (∀ v, |operands.2 v| ≤ (2 : ℤ)^(M+k)*2^k) := by
  have hBand (side : Bool) (band : WalshBandTransform ℤ M k) (cap : Region → ℕ)
      (h : ∀ Q n f a, |band Q n f a| ≤ 1) (Q : WalshBandBlock M k) n f a :
      |walshRegionalSourceGatedBand side band Γ shiftsL shiftsR i j regions sites cap Q n f a| ≤
        (2 : ℤ)^k := by
    unfold walshRegionalSourceGatedBand walshMaskBandByBlock
    split_ifs
    all_goals first
      | (unfold walshTransformBand
         simpa only [walshTranslatedBand,Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] using
           walshCoefficient_abs_le (fun b => walshTranslatedBand band (shiftsL.get i) (shiftsR.get j) Q n b a)
             f (B := 1) (fun _ => h _ _ _ _))
      | simpa only [abs_zero] using (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
  exact ⟨selectorWalshRegionalOperand_abs_le false good Γ Ξ _ run regions sites capL capR
      _ (by positivity) (hBand false left capL hLeft),
    selectorWalshRegionalOperand_abs_le true good Γ Ξ _ run regions sites capR capL
      _ (by positivity) (hBand true right capR hRight)⟩

open Classical in
/-- Restricting to distinct descendants and transporting through the
position permutation leaves a subset of all dictionary labels. -/
theorem selectorHighFilteredDictionary_absMass_le
    {I : Type} [Fintype I] [DecidableEq I] {L : ℕ}
    (position : (Fin L ⊕ Fin L) ≃ I) (query : I → Option (Bool × Bool))
    (left right : WalshOperandWords L → ℤ) (keep : Finset (alignedBasePrivateSites query → Option (Bool × Bool)))
    (B : ℤ) (hB : 0 ≤ B) (hLeft : ∀ u, |left u| ≤ B) (hRight : ∀ v, |right v| ≤ B) :
    (∑ u ∈ keep,
      |highWalshLeftDictionary left (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary right (((alignedDescendantEquiv query).symm u).val ∘ position)|) ≤
      (12 : ℤ)^(2*L)*B^2*4^(2*L) := by
  let map : (alignedBasePrivateSites query → Option (Bool × Bool)) ↪ WalshSuffixLeaf L :=
    ⟨fun u => ((alignedDescendantEquiv query).symm u).val ∘ position, by
      intro u v h
      apply (alignedDescendantEquiv query).symm.injective
      apply Subtype.ext
      funext p
      simpa only [Function.comp_apply,Equiv.apply_symm_apply] using congrFun h (position.symm p)⟩
  let mass (leaf : WalshSuffixLeaf L) := |highWalshLeftDictionary left leaf * highWalshRightDictionary right leaf|
  have hMap := Finset.sum_map keep map mass
  change (∑ u ∈ keep, mass (map u)) ≤ _
  rw [← hMap]
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (keep.map map))
    (fun _ _ _ => abs_nonneg _)).trans (selectorHighDictionary_absMass_le left right B hB hLeft hRight)

/-- The dictionary value written by one shift for a canonical physical
request, using the same mask pair as the low path. -/
noncomputable def OraclePackedLayout.physicalHighDictionaryNumerator
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := true) (sourceGates : Bool := false) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  selectorHighCachedRegionalDictionaryNumerator position good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR
    i j run (selectorLowFullFoldCutoff M) phaseMasks sourceGates

noncomputable def OraclePackedLayout.physicalHighDictionaryAbsMass
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ walshVectorEquiv k QL.2.2)
  let query := Sum.elim (highWalshQueryHalf QL.1.val QL.2.1 signsL)
    (highWalshQueryHalf QR.1.val QR.2.1 signsR) ∘ position.symm
  (Nat.lcmUpto (2*M) : ℤ) *
    ∑ u ∈ Finset.univ.filter (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
        selectorLowFullFoldCutoff M ≤ (ordinaryLeafSites u).card),
      |highWalshLeftDictionary operands.1 (((alignedDescendantEquiv query).symm u).val ∘ position) *
        highWalshRightDictionary operands.2 (((alignedDescendantEquiv query).symm u).val ∘ position)|

/-- Bound the redistributed owner rows by the mass of the same physical dictionary. -/
theorem OraclePackedLayout.physicalHighRankMajor_ownerAbsMass
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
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
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, |alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col|) ≤
      layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  have hMass := selectorHighRankMajor_regionalAbsMass position good
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    (fun u => (QL u).1.val) (fun u => (QR u).1.val)
    (fun u => (QL u).2.1) (fun u => (QR u).2.1)
    (fun u => (QL u).2.2) (fun u => (QR u).2.2)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    sites cap a (selectorLowFullFoldCutoff M) hat mem base jobs jobIndex q col true
    hc copied key route request select owner hCopy hSelect hRoute hTable
  let mass (L R : SelectorPhysicalSuffix good) :=
    let query := Sum.elim
      (highWalshQueryHalf L.1.val L.2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 L.1.val)ᵀ *ᵥ walshVectorEquiv k R.2.2)))
      (highWalshQueryHalf R.1.val R.2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 R.1.val)ᵀ *ᵥ walshVectorEquiv k L.2.2))) ∘
        position.symm
    (Nat.lcmUpto (2*M) : ℤ) *
      ∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          selectorLowFullFoldCutoff M ≤ (ordinaryLeafSites u).card),
        |observe ((alignedDescendantEquiv query).symm u).val|
  have hPhysical : mass (QL q) (QR q) = mass leftSuffix rightSuffix :=
    congrArg₂ mass hLeft hRight
  exact hMass.trans (le_of_eq hPhysical)

open Classical in
/-- The rank-major zeta bank recovers the signed physical dictionary
numerator through the routed owner groups. -/
theorem OraclePackedLayout.physicalHighRankMajor_ownerNumerator
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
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
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    (∑ g ∈ (route q).attach, alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) =
      layout.physicalHighDictionaryNumerator source hn plan position i j run true true := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable
  have hReadout := selectorHighRankMajor_regionalNumerator position good
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).1
    (APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ).2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    (fun u => (QL u).1.val) (fun u => (QR u).1.val)
    (fun u => (QL u).2.1) (fun u => (QR u).2.1)
    (fun u => (QL u).2.2) (fun u => (QR u).2.2)
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
    sites cap a (selectorLowFullFoldCutoff M) hat mem base jobs jobIndex q col true
    hc copied key route request select owner hCopy hSelect hRoute hTable
  let numerator (L R : SelectorPhysicalSuffix good) :=
    selectorHighCachedRegionalDictionaryNumerator position good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      L.1.val R.1.val L.2.1 R.2.1 L.2.2 R.2.2
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
      (selectorLowFullFoldCutoff M) true true
  have hPhysical : numerator (QL q) (QR q) = numerator leftSuffix rightSuffix :=
    congrArg₂ numerator hLeft hRight
  exact hReadout.trans hPhysical

open Classical in
/-- A single physical dictionary label contributes only when it descends
from the request and meets the high cutoff. -/
noncomputable def OraclePackedLayout.physicalHighDictionaryLeafValue
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let M := layout.middleBits
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
  let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QL.1.val)ᵀ *ᵥ walshVectorEquiv k QR.2.2)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction pair.2 QR.1.val)ᵀ *ᵥ walshVectorEquiv k QL.2.2)
  let query := Sum.elim (highWalshQueryHalf QL.1.val QL.2.1 signsL)
    (highWalshQueryHalf QR.1.val QR.2.1 signsR) ∘ position.symm
  if AlignedDescends query word then
    if selectorLowFullFoldCutoff M ≤ (Finset.univ.filter (fun p => query p = none ∧ word p ≠ none)).card then
      (Nat.lcmUpto (2*M) : ℤ) *
        (highWalshLeftDictionary operands.1 (word ∘ position) *
          highWalshRightDictionary operands.2 (word ∘ position))
    else 0
  else 0




theorem OraclePackedLayout.physicalHighDictionaryAbsMass_le
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    let M := layout.middleBits
    layout.physicalHighDictionaryAbsMass source hn plan position i j run ≤
      (Nat.lcmUpto (2*M) : ℤ)*((12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))) := by
  intro M
  have hBand (side : Bool) (good : Finset (WalshBandBlock M k))
      (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
      (band : ℕ) (Q : WalshBandBlock M k) n f a :
      |layout.physicalWalshBand side source good order band Q n f a| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one side source good order band Q n f a with h | h <;> simp [h]
  unfold physicalHighDictionaryAbsMass
  dsimp only
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply selectorHighFilteredDictionary_absMass_le
  · positivity
  · exact (selectorHighRegionalSourceGatedOperands_abs_le _ _ _ _ _ _ _ _ _ _ _ i j run
      (hBand false _ _ _) (hBand true _ _ _)).1
  · exact (selectorHighRegionalSourceGatedOperands_abs_le _ _ _ _ _ _ _ _ _ _ _ i j run
      (hBand false _ _ _) (hBand true _ _ _)).2

/-- One physical request/run cell has a single word budget covering
the absolute contributions from all source-gated shift pairs. -/
theorem oracleLightPhysicalHighDictionaryAbsMass_word
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      (∑ i, ∑ j, layout.physicalHighDictionaryAbsMass source hn plan position i j run) ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight
  let L := Nat.log 2 x.n+1
  change 3*M ≤ L at hMiddle
  have hML : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hML,Nat.cast_nonneg (α := ℝ) L]
  have hDim : M+k ≤ 4*L := by unfold k; omega
  let B : ℤ := (12 : ℤ)^(2*(M+k))*((2 : ℤ)^(M+k)*2^k)^2*4^(2*(M+k))
  calc
    _ ≤ ∑ _i : Fin plan.shiftsL.length, ∑ _j : Fin plan.shiftsR.length,
        (Nat.lcmUpto (2*M) : ℤ)*B := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact layout.physicalHighDictionaryAbsMass_le source hn plan position i j run
    _ = (Nat.lcmUpto (2*M) : ℤ)*plan.shiftsL.length*plan.shiftsR.length*B := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    _ ≤ _ := selectorHighDictionary_absMass_word hn hMiddle hDim hLeft hRight

section

open ThreeSumApsp



end

/-- The signed physical contribution is dominated by its absolute dictionary mass. -/
theorem OraclePackedLayout.physicalHighDictionaryNumerator_abs_le_mass
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) :
    |layout.physicalHighDictionaryNumerator source hn plan position i j run true true| ≤
      layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  unfold physicalHighDictionaryNumerator selectorHighCachedRegionalDictionaryNumerator physicalHighDictionaryAbsMass
  dsimp only
  rw [(highWalshQuery_sharedCounts position _ _ _ _ _ _).1,abs_mul,
    abs_of_nonneg (show (0 : ℤ) ≤ Nat.lcmUpto (2*layout.middleBits) by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.abs_sum_le_sum_abs _ _

/-- Completed shifts plus any part of the current shift stay inside the
same physical word bound, even when completed shifts cancel. -/
theorem oracleLightPhysicalHighDictionary_prefixWord
    {I : Type} [Fintype I] [DecidableEq I] {x : OracleInst} {index : ℕ}
    [NeZero x.p] {Region : Type*} (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (run : ℤ)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    ∀ (plan : PhysicalFullFoldRunPlan M k Region) (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I),
      plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
      ∀ (done : Finset (Fin plan.shiftsL.length × Fin plan.shiftsR.length))
        (current : Fin plan.shiftsL.length × Fin plan.shiftsR.length) (charge : ℤ),
      current ∉ done →
      charge ≤ layout.physicalHighDictionaryAbsMass source hn plan position current.1 current.2 run →
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true|+
        charge ≤ (2*x.n : ℤ)^132 := by
  intro layout M k plan position hLeft hRight done current charge hFresh hCharge
  let mass (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) :=
    layout.physicalHighDictionaryAbsMass source hn plan position p.1 p.2 run
  have hNonneg (p : Fin plan.shiftsL.length × Fin plan.shiftsR.length) : 0 ≤ mass p :=
    (abs_nonneg _).trans (layout.physicalHighDictionaryNumerator_abs_le_mass source hn plan position p.1 p.2 run)
  have hCompleted :
      |∑ p ∈ done, layout.physicalHighDictionaryNumerator source hn plan position p.1 p.2 run true true| ≤
        ∑ p ∈ done, mass p :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
      layout.physicalHighDictionaryNumerator_abs_le_mass source hn plan position p.1 p.2 run)
  calc
    _ ≤ (∑ p ∈ done, mass p)+mass current := add_le_add hCompleted hCharge
    _ = ∑ p ∈ insert current done, mass p := by rw [Finset.sum_insert hFresh,add_comm]
    _ ≤ ∑ p, mass p :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ => hNonneg p)
    _ ≤ _ := by
      rw [Fintype.sum_prod_type]
      exact oracleLightPhysicalHighDictionaryAbsMass_word hp hn source run hMiddle plan position hLeft hRight





theorem OraclePackedLayout.physicalHighDictionaryNumerator_eq
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    layout.physicalHighDictionaryNumerator source hn plan position i j run phaseMasks sourceGates =
      (Nat.lcmUpto (2*layout.middleBits) : ℤ)*highRunNumerator
        (layout.physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates)
        (selectorLowFullFoldCutoff layout.middleBits) := by
  unfold OraclePackedLayout.physicalHighDictionaryNumerator OraclePackedLayout.physicalFullFoldRunFactors
  dsimp only
  exact selectorHighCachedRegionalDictionaryNumerator_eq position _ _ _ _ _ _ _ _ _ _ _
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run _ phaseMasks sourceGates


/-- Clear the shared signed-run slab once at entry to the shift sweep. -/
def selectorHighSignedRunZeroBody (pFill : ℕ) : Stmt :=
  .call pFill [v 0,v 1 *' v 2,k 0] 0



/-- Clear the high slab once, then accumulate all linked shift-pair passes. -/
def oracleLightHighNativeSlabBody (pZero pSweep : ℕ) : Stmt :=
  .call pZero [v 2,v 3,v 4] 5 ;;
  .call pSweep [v 0,v 1,v 2] 0





/-- One shift pass contributes exactly its matching original request.
The source index is the shift-local flat signed-run ordinal. -/
theorem selectorHighScatter_oneShift_lcmSum
    {w total requests groups dim H : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (hi : ℕ) (rowValue : (x : Fin (requests*(2*dim+1))) → ↥(route x) → ℤ)
    (high : Fin requests → Fin (2*dim+1) → ℤ)
    (hTarget : ∀ r, r.target = selectorHighSignedRunTarget hi
      (finProdFinEquiv.symm ((ownerRouteIncidencePairEquiv route) (scheduled r)).1))
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hReadout : ∀ q r,
      (∑ g : ↥(route (finProdFinEquiv (q,r))), rowValue (finProdFinEquiv (q,r)) g) =
        (Nat.lcmUpto H : ℤ) * high q r)
    (q : Fin requests) (r : Fin (2*dim+1)) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (selectorHighSignedRunTarget hi (q,r))) =
      (Nat.lcmUpto H : ℤ)*high q r := by
  classical
  let target (x : Fin (requests*(2*dim+1))) :=
    selectorHighSignedRunTarget hi ((finProdFinEquiv (m := requests) (n := 2*dim+1)).symm x)
  let z := selectorHighSignedRunTarget hi (q,r)
  let x := finProdFinEquiv (q,r)
  let point : {u // target u = z} := ⟨x,by
    change selectorHighSignedRunTarget hi (finProdFinEquiv.symm (finProdFinEquiv (q,r))) =
      selectorHighSignedRunTarget hi (q,r)
    rw [Equiv.symm_apply_apply]⟩
  let : Unique {u // target u = z} := ⟨⟨point⟩,fun u => by
    apply Subtype.ext
    exact ((selectorHighSignedRunTarget_injective hi).comp finProdFinEquiv.symm.injective)
      (u.property.trans point.property.symm)⟩
  rw [selectorHighScatter_sum_ownerCSR jobs route scheduled target rowValue hTarget hValue z,
    Fintype.sum_unique]
  exact hReadout q r



/-- Instantiate the shared-slab target from the real route writer's
emitted ID memory and the same CSR occurrence assigned by the manifest. -/
theorem selectorHighScatter_oneShift_fromRoute
    {w total requests groups dim H : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (hi : ℕ) (rowValue : (x : Fin (requests*(2*dim+1))) → ↥(route x) → ℤ)
    (high : Fin requests → Fin (2*dim+1) → ℤ)
    {lim : Limits} (mem : Fin total → ℕ → ℤ)
    (hBase : ∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ))
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (hReadout : ∀ q r,
      (∑ g : ↥(route (finProdFinEquiv (q,r))), rowValue (finProdFinEquiv (q,r)) g) =
        (Nat.lcmUpto H : ℤ) * high q r)
    (q : Fin requests) (r : Fin (2*dim+1)) :
    (∑ j ∈ Finset.range total, (jobs j).contribution (selectorHighSignedRunTarget hi (q,r))) =
      (Nat.lcmUpto H : ℤ)*high q r := by
  refine selectorHighScatter_oneShift_lcmSum jobs route scheduled hi rowValue high ?_ hValue hReadout q r
  intro row
  have hRecord := congrArg Prod.fst (ownerRouteIncidencePairEquiv_record route (scheduled row))
  simp only [selectorHighOwnerCSRRankPair,dif_pos (scheduled row).isLt] at hRecord
  have hRequest :
      ((ownerRouteIncidenceVector route).get (scheduled row)).1 =
        ((ownerRouteIncidencePairEquiv route) (scheduled row)).1 := Fin.ext hRecord
  rw [← hRequest]
  exact selectorHighJobRouteReady_signedRunTarget jobs hi route scheduled mem hBase hReady hRouted row

/-- The emitted route IDs and the owner readout give the physical
dictionary contribution at the accumulator's request-major address. -/
theorem oracleLightPhysicalHighDictionaryPass_fromRoute
    {I : Type} [Fintype I] [DecidableEq I]
    {x : OracleInst} [NeZero x.p] {source : ℕ → ℤ} {w total groups : ℕ} {Region : Type*}
    (hp : 0 < x.p) (hn : 0 < x.n) (phaseMasks : Bool := true) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let runs := 2*(M+k)+1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region)
      (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
      (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
      (jobs : ℕ → SelectorTileScheduledJob w)
      (route : Fin (x.len*runs) → Finset (Fin groups))
      (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
      (hi : ℕ) (rowValue : (r : Fin (x.len*runs)) → ↥(route r) → ℤ)
      (lim : Limits) (mem : Fin total → ℕ → ℤ),
    let observe (q : Fin x.len) (r : Fin runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalHighDictionaryNumerator source hn plan position i j
        ((r.val : ℤ)-((M+k : ℕ) : ℤ)) phaseMasks sourceGates
    (∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ)) →
    (∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t)) →
    (∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ)) →
    (∀ r, r.value = rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2) →
    (∀ q r, (∑ g ∈ (route (finProdFinEquiv (q,r))).attach, rowValue (finProdFinEquiv (q,r)) g) =
      observe q r) →
    ∀ (q : Fin x.len) (r : Fin runs),
      (∑ b ∈ Finset.range total, (jobs b).contribution ((hi+q.val*runs+r.val : ℕ) : ℤ)) =
        observe q r := by
  intro M k runs plan position i j jobs route scheduled hi rowValue lim mem observe
    hBase hReady hRouted hValue hReadout q r
  have hAddr : selectorHighSignedRunTarget hi (q,r) = ((hi+q.val*runs+r.val : ℕ) : ℤ) := by
    unfold selectorHighSignedRunTarget selectorHighCountRunCell
    rw [selectorTranslatedRunRank_val]
    simp [runs,Nat.add_assoc]
  have h := selectorHighScatter_oneShift_fromRoute (H := 0) jobs route scheduled hi rowValue
    observe mem hBase hReady hRouted hValue (fun q r => by
      simpa only [Finset.attach_eq_univ, walshRedistribution_lcm_zero, Nat.cast_one, one_mul]
        using hReadout q r) q r
  simpa only [hAddr, walshRedistribution_lcm_zero, Nat.cast_one, one_mul] using h


open Classical in
/-- A prepared tile's actual requested matrix entry is its owner
coefficient contraction. The left selector vanishes on padding. -/
theorem selectorHighScheduledRow_ownerValue
    {w total : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (r : SelectorScheduledRow (total := total) jobs)
    {B G Q Tag Job : Type*} {K : G → Type*}
    [Fintype B] [DecidableEq G] [∀ g, Fintype (K g)]
    (copied : G → B → Prop) (key : ∀ g, B → K g)
    (route : Q → Finset G) (request : Q → Tag)
    (select : Q → ∀ g, K g → Prop) (value : B → Tag → Job → ℤ)
    (q : Q) (g : ↥(route q)) (c : Job)
    (inner : K g.val ↪ (Fin (jobs r.1.val).p.depth → Fin (jobs r.1.val).p.inner))
    (hLeft : ∀ k, (jobs r.1.val).A ((jobs r.1.val).rows r.2.val) (inner k) =
      if select q g.val k then 1 else 0)
    (hPad : ∀ k ∉ Set.range inner, (jobs r.1.val).A ((jobs r.1.val).rows r.2.val) k = 0)
    (hRight : ∀ k, (jobs r.1.val).B (inner k) ((jobs r.1.val).cols r.2.val) =
      alignedCompressedOwnerValue copied key (fun b => value b (request q) c) g.val k) :
    r.value = alignedOwnerCoefficientProduct copied key route request select value g.val
      (request q) ⟨q,g.property,rfl⟩ c := by
  let left : Matrix {u // g.val ∈ route u ∧ request u = request q} (K g.val) ℤ :=
    fun u k => if select u.val g.val k then 1 else 0
  let right : Matrix (K g.val) Job ℤ :=
    fun k j => alignedCompressedOwnerValue copied key (fun b => value b (request q) j) g.val k
  let row : {u // g.val ∈ route u ∧ request u = request q} := ⟨q,g.property,rfl⟩
  change ((jobs r.1.val).A * (jobs r.1.val).B) ((jobs r.1.val).rows r.2.val)
    ((jobs r.1.val).cols r.2.val) = (left * right) row c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective inner inner.injective
  · intro k hk
    rw [hPad k hk,zero_mul]
  · intro k
    rw [hLeft k,hRight k]

/-- Check that each nonprivate query letter agrees with the
representative. A zero query letter permits any representative letter. -/
def selectorHighRepresentativeCompatibilityBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 2) (
    .ite (M (v 0 +' v 4) =' k 0) .skip
      (.ite (M (v 0 +' v 4) =' M (v 1 +' v 4)) .skip (.set 3 (k 0)))) ;;
  .set 0 (v 3)


/-- Test compatibility, the exact number of resolved private sites, and
then the owner selected for this representative. -/
def selectorHighRepresentativeGateBody (pCompatible pOwner : ℕ) : Stmt :=
  .call pCompatible [v 0,v 1,v 2] 8 ;;
  .ite (v 8 =' k 0) (.set 0 (k 0)) (
    .ite (v 3 -' v 4 =' v 5)
      (.call pOwner [v 0,v 1,v 6] 8 ;;
        .ite (v 8 =' v 7) (.set 0 (k 1)) (.set 0 (k 0)))
      (.set 0 (k 0)))





/-- Cache the base-five index in the word immediately before the letters. -/
def selectorHighOwnerWordCacheBody (pPack : ℕ) : Stmt :=
  .call pPack [v 1,k 5,v 0] 2 ;;
  .store (v 0 -' k 1) (v 2)



/-- Cache each scheduled word's rank using a directory of word pointers
and lengths. -/
def selectorHighOwnerWordCacheBatchBody (pCache : ℕ) : Stmt :=
  .for 3 (v 0) (.call pCache [M (v 1 +' v 3),M (v 2 +' v 3)] 4) ;;
  .set 0 (k 0)





/-- Each packed block has one cache cell followed by its letters. -/
def selectorHighOwnerPackedOffset (size : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (size j+1)





/-- Generate the packed word pointers from their lengths in one pass. -/
def selectorHighOwnerPackedDirectoryBody : Stmt :=
  .set 4 (v 3 +' k 1) ;;
  .for 5 (v 0) (
    .store (v 1 +' v 5) (v 4) ;;
    .set 4 (v 4 +' (M (v 2 +' v 5) +' k 1)))


/-- Copy contiguous aligned letters into the owner arena, reserving one
cache cell per block. Lengths are read in the shared block order. -/
def selectorHighOwnerPackedCopyBody (pCopy : ℕ) : Stmt :=
  .set 5 (v 1) ;;
  .set 6 (v 2 +' k 1) ;;
  .for 7 (v 0) (
    .set 8 (M (v 3 +' v 7)) ;;
    .call pCopy [v 5,v 6,v 8] 9 ;;
    .set 5 (v 5 +' v 8) ;;
    .set 6 (v 6 +' (v 8 +' k 1)))


/-- Build the pointer directory and immediately consume it to cache the
ranks of the compact block arena. -/
def selectorHighOwnerPackedPrepareBody (pDirectory pBatch : ℕ) : Stmt :=
  .call pDirectory [v 0,v 1,v 2,v 3] 4 ;;
  .call pBatch [v 0,v 1,v 2] 0


/-- Prepare the owner lookup directly from a contiguous aligned word. -/
def selectorHighOwnerPackedFromRawBody (pMove pPrepare : ℕ) : Stmt :=
  .call pMove [v 0,v 4,v 3,v 2] 5 ;;
  .call pPrepare [v 0,v 1,v 2,v 3] 0


private def selectorHighOwnerBlockDescriptorExprs : List Expr :=
  [v 3 -' v 1, v 4 -' v 2, v 5, v 6]

/-- The gate keeps its raw word pointers. Each owner descriptor holds
the offsets from those pointers to the packed local words. -/
def selectorHighOwnerBlockDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerBlockDescriptorExprs


/-- Read the packed word directories and emit the block descriptors
consumed by the native owner callback. -/
def selectorHighOwnerBlockDescriptorBatchBody (pRow : ℕ) : Stmt :=
  .for 8 (v 0) (.call pRow [
    v 1 +' k 4 *' v 8,v 2,v 3,M (v 4 +' v 8),M (v 5 +' v 8),M (v 6 +' v 8),M (v 7 +' v 8)] 9) ;;
  .set 0 (k 0)




/-- Extend the owner digits by zero beyond the block count so the same code
can be used by a Nat-indexed native loop. -/
def selectorHighRoutedOwnerDigits {blocks : ℕ} {maskCount : Fin blocks → ℕ}
    (owner : ∀ b, Σ _ : Fin (maskCount b), ℕ) (i : ℕ) : ℕ :=
  if h : i < blocks then
    selectorHighOwnerReturnCode (some ((owner ⟨i,h⟩).1,(owner ⟨i,h⟩).2))
  else 0

/-- The gate can compare a single word to identify a bounded routed owner. -/
def selectorHighRoutedOwnerEmbedding {blocks : ℕ} {maskCount : Fin blocks → ℕ}
    (radix : ℕ → ℕ) :
    {owner : ∀ b, Σ _ : Fin (maskCount b), ℕ //
      ∀ i < blocks, selectorHighRoutedOwnerDigits owner i < radix i} ↪ ℕ where
  toFun owner := selectorHighBlockOwnerCode radix (selectorHighRoutedOwnerDigits owner.val) blocks
  inj' := by
    intro a b h
    have he := selectorHighBlockOwnerCode_injective radix
      (selectorHighRoutedOwnerDigits a.val) (selectorHighRoutedOwnerDigits b.val)
      blocks a.property b.property h
    apply Subtype.ext
    funext i
    have hd := he i.val i.isLt
    simp only [selectorHighRoutedOwnerDigits, dif_pos i.isLt] at hd
    have hp := Option.some.inj (selectorHighOwnerReturnCode_injective hd)
    exact congrArg (fun x : Fin (maskCount i) × ℕ =>
      (⟨x.1,x.2⟩ : Σ _ : Fin (maskCount i), ℕ)) hp















/-- Fill the allocated selector operand in address order, calling the
representative test once per cell. -/
def selectorHighDenseOwnerSelectorBody (pTest : ℕ) : Stmt :=
  .for 3 (v 1) (.call pTest [v 0,v 3] 4 ;; .store (v 2 +' v 3) (v 4))





/-- Materialize the marks from the bucket's occurrence IDs and pack
the resulting selector operand in the same native procedure. -/
def selectorHighPairedSelectorBody (pPair pSelector : ℕ) : Stmt :=
  .call pPair [v 8,v 10,v 11,v 12,v 9,v 3,v 13] 14 ;;
  .call pSelector [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 0




section

open APSP.PriceCertificate



end






/-- Each valid emission counter of the native visitor belongs to one
query, one subset, and one labeling. Partition those counters by the
tile chosen at emission time. -/
def selectorHighAnchorTileCounters {rows H order tiles : ℕ}
    (destination : Fin rows × Fin (H.choose order) × Fin (4^order) → Option (Fin tiles))
    (i : Fin tiles) : Finset (Fin rows × Fin (H.choose order) × Fin (4^order)) :=
  Finset.univ.filter fun a => destination a = some i






/-- Keep the shift arguments in the caller's frame while the visitor
prepares its tiles, then put them in the packed sweep's entry slots. -/
def selectorHighVisitThenFrameBody (pVisit : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2,v 3] 8 ;;
  .set 1 (v 0) ;; .set 0 (v 4) ;; .set 2 (v 5) ;; .set 3 (v 6) ;; .set 4 (v 7) ;;
  .set 5 (k 0) ;; .set 6 (k 0) ;; .set 7 (k 0) ;; .set 8 (k 0)

/-- Prepare CSR tiles and retain the immutable context and bounds-table
destination for the cleaned dispatch prefix. -/
def selectorHighVisitThenCleanupFrameBody (pVisit : ℕ) : Stmt :=
  .call pVisit [v 0,v 1,v 2,v 3] 9 ;;
  .set 1 (v 0) ;; .set 0 (v 4) ;; .set 2 (v 5) ;; .set 4 (v 7) ;;
  .set 7 (v 3) ;; .set 3 (v 6) ;; .set 6 (v 7) ;; .set 5 (v 8) ;;
  .set 7 (k 0) ;; .set 8 (k 0) ;; .set 9 (k 0)











open Classical in
/-- Read the physical numerator and mass bound from scheduled entries
whose right operands use the native rank-major zeta bank. -/
theorem OraclePackedLayout.physicalHighRankMajor_scheduledReadout
    {I G Group Query Tag Job : Type} [Fintype I] [LinearOrder I]
    [Fintype Group] [DecidableEq Group] {K : Group → Type} [∀ g, Fintype (K g)]
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    {w total : ℕ} (tiles : ℕ → SelectorTileScheduledJob w)
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (position : (Fin (layout.middleBits+k) ⊕ Fin (layout.middleBits+k)) ≃ I)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (QL QR : Query → SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k))
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (a : ℕ) (hat : a ≤ selectorLowFullFoldCutoff layout.middleBits)
    (mem : ℕ → ℤ) (base : Tag → ℕ) (jobs : ℕ) (jobIndex : Job → ℕ)
    (q : Query) (col : Job) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions source hn
    let l := (finProdFinEquiv pos.1).val
    let r := (finProdFinEquiv pos.2).val
    let leftSuffix := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
    let rightSuffix := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
    let pair := APSP.PriceCertificate.deterministicBinaryLocatorMatrices M k Finset.univ
    QL q = leftSuffix → QR q = rightSuffix →
    let query := fun u => Sum.elim
      (highWalshQueryHalf (QL u).1.val (QL u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QL u).1.val)ᵀ *ᵥ walshVectorEquiv k (QR u).2.2)))
      (highWalshQueryHalf (QR u).1.val (QR u).2.1
        ((walshVectorEquiv k).symm ((walshOuterRestriction pair.2 (QR u).1.val)ᵀ *ᵥ walshVectorEquiv k (QL u).2.2))) ∘ position.symm
    let operands := walshRegionalSourceGatedOperands good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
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
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto (2*M)) (2*k) a (selectorLowFullFoldCutoff M) observe
    let value := fun b tag c => mem (base tag+jobs*(rank b).val+jobIndex c)
    (∀ b : Fin count, mem (base (request q)+jobs*b.val+jobIndex col) =
      (alignedCappedZetaTable sites cap seed).get b) →
    ∀ (cover : SelectorScheduledRow (total := total) tiles ≃ (u : Query) × ↥(route u)),
    (∀ g : ↥(route q), (cover.symm ⟨q,g⟩).value =
      alignedOwnerCoefficientProduct copied key route request select value g.val
        (request q) ⟨q,g.property,rfl⟩ col) →
    let rowValue := fun g : ↥(route q) => (cover.symm ⟨q,g⟩).value
    (∑ g, rowValue g) =
        layout.physicalHighDictionaryNumerator source hn plan position i j run true true ∧
      (∑ g, |rowValue g|) ≤
        layout.physicalHighDictionaryAbsMass source hn plan position i j run := by
  intro M good order width hw pos l r leftSuffix rightSuffix pair hLeft hRight
    query operands observe hc copied key route request select owner hCopy hSelect hRoute
    count rank seed value hTable cover hRows
  dsimp only
  simp only [hRows]
  exact ⟨layout.physicalHighRankMajor_ownerNumerator source hn plan position i j run
      QL QR sites cap a hat mem base jobs jobIndex q col hLeft hRight hc copied key route
      request select owner hCopy hSelect hRoute hTable,
    layout.physicalHighRankMajor_ownerAbsMass source hn plan position i j run
      QL QR sites cap a hat mem base jobs jobIndex q col hLeft hRight hc copied key route
      request select owner hCopy hSelect hRoute hTable⟩










/-- Translate the sweep counter to the set of physical shift pairs
already accumulated in the high slab. -/
def selectorHighShiftPrefix {left right b : ℕ} (hb : b ≤ left*right) :
    Finset (Fin left × Fin right) :=
  Finset.univ.map ((Fin.castLEEmb hb).trans finProdFinEquiv.symm.toEmbedding)






private abbrev physicalHighSweepMiddleBits (x : OracleInst) (hp : 0 < x.p) :=
  (oracleUnitPackedLayout x 0 hp).middleBits

private noncomputable abbrev physicalHighSweepExtensionBits (m : ℕ) := ⌈(10107/1000 : ℝ)*(m : ℝ)⌉₊ - m




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- The immutable ABI between the physical producers and the count
loop, in the native order expected following the scratch pointer. -/
noncomputable def oracleLightPhysicalFinishFields (x : OracleInst) (hp : 0 < x.p) (lo hi powers : ℕ) : List ℤ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  let H := 2*M
  [x.len,lo,hi,2*dim+1,((Nat.lcmUpto H*(4 : ℕ)^dim : ℕ) : ℤ),powers,Nat.size x.s,Nat.lcmUpto H]

private def physicalFinishDescriptorRegisters : List ℕ := (List.range 8).map (·+1)

/-- Store the contiguous finalizer descriptor using the existing
register-list emitter. -/
def oracleLightPhysicalFinishDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 (physicalFinishDescriptorRegisters.map v)

theorem oracleLightPhysicalFinishDescriptor_meets
    {lim : Limits} {P : Program} {d entry desc : ℕ} {μ : ℕ → ℤ}
    (fields : List ℤ) (hLen : fields.length = 8)
    (he : P[entry]? = some oracleLightPhysicalFinishDescriptorBody)
    (hFit : desc+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word) :
    Meets lim P entry d ((desc : ℤ)::fields) μ 42 (fun _ out =>
      Seg out desc fields ∧ SameOutside μ out desc 8) := by
  have hLength : (physicalFinishDescriptorRegisters.map v).length = fields.length := by
    simp [physicalFinishDescriptorRegisters,hLen]
  apply Meets.of_body he
  unfold oracleLightPhysicalFinishDescriptorBody
  refine (selectorArenaEmit_ends ((desc : ℤ)::fields) (v 0) desc 0
    (physicalFinishDescriptorRegisters.map v) fields μ hLength
    (by simpa [physicalFinishDescriptorRegisters] using hFit) hSpace (by intro; light_side) ?_).mono
      (by decide +kernel) ?_
  · intro i hi mem
    have hi' : i < fields.length := hLength ▸ hi
    have hWord := hFields fields[i] (List.getElem_mem hi')
    simp [physicalFinishDescriptorRegisters,Expr.Gives,frame,List.getD_eq_getElem?_getD,hi',abs_le] at *
  · intro out ho
    simpa [physicalFinishDescriptorRegisters] using ho

theorem oracleLightPhysicalFinishDescriptor_initialized
    {lim : Limits} {P : Program} {d entry desc : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (fields : List ℤ) (hLen : fields.length = 8)
    (he : P[entry]? = some oracleLightPhysicalFinishDescriptorBody)
    (hFit : desc+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ fields, |w| ≤ lim.word) :
    ∃ out t final, t ≤ 42 ∧ OracleNativeInitializedExec lim P d oracleLightPhysicalFinishDescriptorBody
      ⟨frame ((desc : ℤ)::fields),μ⟩ out t ready final ∧
      oracleLightDenseSpan final desc 8 ∧ Seg out.mem desc fields ∧ SameOutside μ out.mem desc 8 := by
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ :=
    oracleLightPhysicalFinishDescriptor_meets (d := d) (μ := μ) fields hLen he hFit hSpace hFields
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hLive⟩ := oracleLightStoreRegisterList_initialized
    (r := ready) (offset := 0) physicalFinishDescriptorRegisters hExec
  exact ⟨out,t,final,hTime,hTrack,by
    simpa [oracleLightDenseSpan,OracleWalshInitializedRange,frame,physicalFinishDescriptorRegisters] using hLive,
    hPost⟩

/-- Build the scaled divisor from the common LCM and the packed
dimension, then publish the finalizer descriptor in its fixed ABI. -/
def oracleLightPhysicalDescriptorFromScaleBody (pPower pWrite : ℕ) : Stmt :=
  .call pPower [k 4,v 4] 8 ;;
  .call pWrite [v 0,v 1,v 2,v 3,k 2 *' v 4 +' k 1,v 8 *' v 7,v 5,v 6,v 7] 9

theorem oracleLightPhysicalDescriptorFromScale_initialized
    {lim : Limits} {P : Program} {d desc len lo hi dim powers bits lcm pPower pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hPowerCode : P[pPower]? = some selectorPositivePowerBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : desc+8 ≤ lim.space) (hFour : (4 : ℤ) ≤ lim.word)
    (hLcm : 0 < lcm) (hDivisor : ((4^dim*lcm : ℕ) : ℤ) ≤ lim.word)
    (hFields : ∀ w ∈ ([len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm] : List ℤ),
      |w| ≤ lim.word) :
    ∃ out t final, t ≤ selectorPositivePowerTime dim+64 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalDescriptorFromScaleBody pPower pWrite)
        ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm],mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧
      Seg out.mem desc [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm] ∧
      SameOutside mem out.mem desc 8 ∧ oracleLightDenseSpan final desc 8 := by
  let fields : List ℤ := [len,lo,hi,2*dim+1,((4^dim*lcm : ℕ) : ℤ),powers,bits,lcm]
  have hRunWord : (2 : ℤ)*dim+1 ≤ lim.word := by
    have h := hFields ((2 : ℤ)*dim+1) (by simp)
    simpa [abs_of_nonneg (show 0 ≤ (2 : ℤ)*dim+1 by positivity)] using h
  have hScale : ((4^dim : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.le_mul_of_pos_right _ hLcm)).trans hDivisor
  obtain ⟨body,hCode,powered,t,hExec,ht,hRet,hMem⟩ :=
    selectorPositivePower_meets (d := d+1) (μ := mem) hPowerCode (by decide : 0 < (4 : ℕ))
      hFour (by omega : (dim : ℤ) ≤ lim.word) hScale
  rw [hPowerCode,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  let a : State := ⟨frame [desc,len,lo,hi,dim,powers,bits,lcm],mem⟩
  let b : State := ⟨Function.update a.loc 8 (powered.loc 0),powered.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [k 4,v 4]) (x := 8) (by simp [Expr.Safe,hFour]) (by simp [OracleNativeExpressionReads])
    hPowerCode hDepth (by simpa [a,Expr.val,frame] using hTrack)
  let args : List Expr := [v 0,v 1,v 2,v 3,k 2 *' v 4 +' k 1,v 8 *' v 7,v 5,v 6,v 7]
  have hArgs : args.map (·.val b) = (desc : ℤ)::fields := by
    simp [args,fields,b,a,Expr.val,Op.eval,frame,hRet,Nat.cast_mul]
  have hSafe : ∀ e ∈ args, e.Safe lim b := by
    have hDiv : (4 : ℤ)^dim*lcm ≤ lim.word := by exact_mod_cast hDivisor
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [b,a,Expr.Safe,Expr.val,Op.eval,frame,hRet,abs_le] <;> omega
  obtain ⟨written,u,final,hu,hTrackWrite,hReady,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := powered.mem) (ready := live)
      fields rfl hWrite hFit hSpace hFields
  have hPublish := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := b)
    (args := args) (x := 9) (r := live) hSafe (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hWrite hDepth
    (by rw [hArgs]; exact hTrackWrite)
  have hCost : (args.map Expr.cost).sum = 15 := by decide +kernel
  let out : State := ⟨Function.update b.loc 9 (written.loc 0),written.mem⟩
  refine ⟨out,_,final,?_,.seq hCall hPublish,?_,hSeg,?_,hReady⟩
  · change 4+t+((args.map Expr.cost).sum+2+u) ≤ _
    omega
  · simp [out,a,b,frame]
  · simpa only [hMem] using hOutside

/-- The producer returns a pointer to the eight finalizer arguments
following the scratch result address already held by the caller. -/
def oracleLightPhysicalFinishDescriptorArgs : List Expr :=
  v 7 :: (List.range 8).map (fun i => M (v 8 +' k i))

def oracleLightPhysicalCollapsedEntryBody (pBuild pFinish : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 8 ;;
  .call pFinish oracleLightPhysicalFinishDescriptorArgs 0

def oracleLightPhysicalCollapsedEntryTime (build finish : ℕ) : ℕ :=
  build+finish+80

private theorem oracleLightPhysicalFinishDescriptorArgs_val
    {fr desc : ℕ} {args fields : List ℤ} {mem : ℕ → ℤ}
    (hArgs : args[7]? = some (fr : ℤ)) (hLen : fields.length = 8)
    (hDesc : Seg mem desc fields) :
    oracleLightPhysicalFinishDescriptorArgs.map
      (·.val ⟨Function.update (frame args) 8 desc,mem⟩) = (fr : ℤ) :: fields := by
  rw [oracleLightPhysicalFinishDescriptorArgs,List.map_cons]
  congr 1
  · simp only [Expr.val,Function.update_of_ne (by decide : (7 : ℕ) ≠ 8)]
    simp [frame,List.getD_eq_getElem?_getD,hArgs]
  · apply List.ext_getElem
    · simp [hLen]
    intro j hj hField
    simp only [List.getElem_map,List.getElem_range,Expr.val,Op.eval,Function.update_self]
    rw [← Nat.cast_add,Int.toNat_natCast]
    exact hDesc j hField

/-- Link the actual scratch ABI to the published native finalizer
descriptor. The memory loads are checked against its initialized span. -/
theorem oracleLightPhysicalCollapsedEntry_initialized
    {lim : Limits} {P : Program} {d pBuild pFinish pRunFinish : ℕ}
    {fr buildFuel finishFuel : ℕ} {x : OracleInst} {source : ℕ → ℤ} {ready : Set ℤ} {buildBody : Stmt}
    (hb : P[pBuild]? = some buildBody)
    (hf : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBuild :
      let args := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
      ∃ (afterBuild : State) (t desc : ℕ) (live : Set ℤ) (fields : List ℤ),
        t ≤ buildFuel ∧
        OracleNativeInitializedExec lim P (d+1) buildBody ⟨frame args,source⟩ afterBuild t ready live ∧
        afterBuild.loc 0 = (desc : ℤ) ∧ fields.length = 8 ∧ desc+8 ≤ lim.space ∧
        Seg afterBuild.mem desc fields ∧ oracleLightDenseSpan live desc 8 ∧
        ∃ out u final, u ≤ finishFuel ∧
          OracleNativeInitializedExec lim P (d+1) (oracleLightTranslatedCountFinishBody pRunFinish)
            ⟨frame ((fr : ℤ)::fields),afterBuild.mem⟩ out u live final ∧
          oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem) :
    let args := foldedScratchOracleTask.args x ++ [(fr : ℤ)]
    ∃ out fuel final, fuel ≤ oracleLightPhysicalCollapsedEntryTime buildFuel finishFuel ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalCollapsedEntryBody pBuild pFinish)
        ⟨frame args,source⟩ out fuel ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  intro args
  obtain ⟨afterBuild,t,desc,live,fields,hTime,hRun,hPtr,hLen,hFit,hDesc,hLive,hFinish⟩ := hBuild
  obtain ⟨out,u,final,hU,hFinal,hResult,hPost⟩ := hFinish
  let initial : State := ⟨frame args,source⟩
  let middle : State := ⟨Function.update initial.loc 8 (afterBuild.loc 0),afterBuild.mem⟩
  have hFirst := OracleNativeInitializedExec.call (x := 8) (σ := initial)
    (args := [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7])
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hb hDepth (by exact hRun)
  have hArgs : oracleLightPhysicalFinishDescriptorArgs.map (·.val middle) = (fr : ℤ)::fields := by
    simp only [middle,initial,hPtr]
    exact oracleLightPhysicalFinishDescriptorArgs_val (by rfl) hLen hDesc
  have hSafe : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, e.Safe lim middle := by
    intro e he
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he
    rcases he with rfl | he
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he
      have hj := List.mem_range.mp hJ
      simp [middle,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hPtr,abs_le]
      omega
  have hReads : ∀ e ∈ oracleLightPhysicalFinishDescriptorArgs, OracleNativeExpressionReads middle live e := by
    intro e he
    rw [oracleLightPhysicalFinishDescriptorArgs,List.mem_cons] at he
    rcases he with rfl | he
    · trivial
    · obtain ⟨j,hJ,rfl⟩ := List.mem_map.mp he
      have hj := List.mem_range.mp hJ
      simpa [OracleNativeExpressionReads,middle,Expr.val,Op.eval,hPtr] using
        hLive j (by positivity) (by exact_mod_cast hj)
  have hLast := OracleNativeInitializedExec.call (x := 0) (σ := middle)
    hSafe hReads hf hDepth (by rwa [hArgs])
  refine ⟨_,_,final,?_,.seq hFirst hLast,hResult,?_⟩
  · have hCost : (oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum+12 ≤ 80 := by decide +kernel
    unfold oracleLightPhysicalCollapsedEntryTime
    change 8+2+t+((oracleLightPhysicalFinishDescriptorArgs.map Expr.cost).sum+2+u) ≤ _
    omega
  · simpa only [Function.update_self] using hPost

/-- The low and high slabs, power table, and descriptor are allocated
after the input and output prefixes. Intermediate work starts after this block. -/
def oracleLightPhysicalResultLayout (base requests runs bits : ℕ) : List ℕ :=
  let width := requests*runs
  [base,base+width,base+2*width,base+2*width+bits,base+2*width+bits+8]

def oracleLightPhysicalResultLayoutBody : Stmt :=
  .set 4 (v 1 *' v 2) ;;
  .set 5 (v 0 +' v 4) ;;
  .set 6 (v 5 +' v 4) ;;
  .set 7 (v 6 +' v 3) ;;
  .set 8 (v 7 +' k 8)

/-- The five register results are the two slab bases, power table,
descriptor, and first address available for subsequent scratch work. -/
theorem oracleLightPhysicalResultLayout_initialized
    {lim : Limits} {P : Program} {d base requests runs bits : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+bits+8 ≤ lim.space) :
    ∃ out t, t ≤ 20 ∧
      OracleNativeInitializedExec lim P d oracleLightPhysicalResultLayoutBody
        ⟨frame [base,requests,runs,bits],mem⟩ out t ready ready ∧
      out.mem = mem ∧ [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs bits).map (fun n => (n : ℤ)) := by
  let a : State := ⟨frame [base,requests,runs,bits],mem⟩
  let width : ℤ := (requests : ℤ)*runs
  let a₁ : State := ⟨Function.update a.loc 4 width,mem⟩
  let a₂ : State := ⟨Function.update a₁.loc 5 ((base : ℤ)+width),mem⟩
  let a₃ : State := ⟨Function.update a₂.loc 6 ((base : ℤ)+width+width),mem⟩
  let a₄ : State := ⟨Function.update a₃.loc 7 ((base : ℤ)+width+width+bits),mem⟩
  let a₅ : State := ⟨Function.update a₄.loc 8 ((base : ℤ)+width+width+bits+8),mem⟩
  have hBound : (base : ℤ)+width+width+bits+8 ≤ lim.word := by
    dsimp [width]
    have h := (Int.ofNat_le.mpr hFit).trans hSpace
    push_cast at h
    omega
  have hWidth : 0 ≤ width := by dsimp [width]; positivity
  have hSafe₁ : (v 1 *' v 2).Safe lim a := by
    simp [a,Expr.Safe,Expr.val,Op.eval,frame]
    change width ≤ lim.word
    omega
  have hSafe₂ : (v 0 +' v 4).Safe lim a₁ := by
    simp [a₁,a,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    omega
  have hSafe₃ : (v 5 +' v 4).Safe lim a₂ := by
    simp [a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,abs_le]
    omega
  have hSafe₄ : (v 6 +' v 3).Safe lim a₃ := by
    simp [a₃,a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,frame,abs_le]
    omega
  have hSafe₅ : (v 7 +' k 8).Safe lim a₄ := by
    simp [a₄,a₃,a₂,a₁,a,Expr.Safe,Expr.val,Op.eval,abs_le]
    omega
  refine ⟨a₅,20,by decide,?_,rfl,?_⟩
  · exact .seq (.set hSafe₁ (by simp [OracleNativeExpressionReads]))
      (.seq (.set hSafe₂ (by simp [OracleNativeExpressionReads]))
        (.seq (.set hSafe₃ (by simp [OracleNativeExpressionReads]))
          (.seq (.set hSafe₄ (by simp [OracleNativeExpressionReads]))
            (.set hSafe₅ (by simp [OracleNativeExpressionReads])))))
  · simp [a₅,a₄,a₃,a₂,a₁,a,width,frame,oracleLightPhysicalResultLayout,Nat.cast_add,Nat.cast_mul]
    ring

/-- Initialize the finalizer's binary powers directly in their
allocated interval. The result layout remains in the caller registers. -/
def oracleLightPhysicalResultSetupBody (pPowers : ℕ) : Stmt :=
  oracleLightPhysicalResultLayoutBody ;; .call pPowers [v 6,v 3,k 2] 9

theorem oracleLightPhysicalResultSetup_initialized
    {lim : Limits} {P : Program} {d base requests runs bits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[pPowers]? = some powTableBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+bits+8 ≤ lim.space)
    (hWord : (2 : ℤ)^bits ≤ lim.word) :
    let powers := base+2*(requests*runs)
    ∃ out t final, t ≤ powTableTime bits+26 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupBody pPowers)
        ⟨frame [base,requests,runs,bits],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs bits).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 bits) ∧ SameOutside mem out.mem powers bits ∧
      oracleLightDenseSpan final powers bits := by
  intro powers
  obtain ⟨mid,t,ht,hLayout,hMem,hRegs⟩ :=
    oracleLightPhysicalResultLayout_initialized (P := P) (d := d) (mem := mem) (ready := ready) hSpace hFit
  have hPowers : mid.loc 6 = (powers : ℤ) := by
    have h := congrArg (fun l : List ℤ => l[2]?.getD 0) hRegs
    simpa [powers,oracleLightPhysicalResultLayout] using h
  have hBits : mid.loc 3 = (bits : ℤ) := by
    unfold oracleLightPhysicalResultLayoutBody at hLayout
    cases hLayout with | seq h₁ hTail =>
    cases hTail with | seq h₂ hTail =>
    cases hTail with | seq h₃ hTail =>
    cases hTail with | seq h₄ h₅ =>
    cases h₁
    cases h₂
    cases h₃
    cases h₄
    cases h₅
    simp [frame]
  have hPowFit : powers+bits ≤ lim.space := by dsimp [powers]; omega
  obtain ⟨body,hBody,written,u,hExec,hu,hSeg,hFrame⟩ :=
    powTable_meets (d := d+1) (μ := mid.mem) (b := 2) hCode hSpace hPowFit
      (fun j hj => by push_cast; exact (pow_le_pow_right₀ (by decide) hj).trans hWord)
  rw [hCode,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hLive,_⟩ := oracleNativePowerTable_initialized (r := ready) hExec
    (by simp [Light.PowTable.Dest,frame]) (by simp [Light.PowTable.Len,frame])
  have hArgs : ([v 6,v 3,k 2] : List Expr).map (·.val mid) = [(powers : ℤ),bits,2] := by
    simp [Expr.val,hPowers,hBits]
  have hCall := OracleNativeInitializedExec.call
    (σ := mid) (x := 9) (args := [v 6,v 3,k 2])
    (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
    hCode hDepth (by rw [hArgs]; exact hTrack)
  refine ⟨_,_,final,?_,.seq hLayout hCall,?_,hSeg,?_,?_⟩
  · change t+(3+2+u) ≤ _
    omega
  · simpa [Function.update_of_ne] using hRegs
  · simpa only [hMem] using hFrame
  · intro j hj hj'
    have h := hLive j.toNat (by simpa [Light.PowTable.Len,frame,Int.toNat_of_nonneg hj] using hj')
    simpa [Light.PowTable.Dest,frame,Int.toNat_of_nonneg hj] using h.1

/-- Count binary digits from the block size on the native path, then
allocate the result ranges and generate the binary power table. -/
def oracleLightPhysicalResultSetupFromBlockBody (pBits pPowers : ℕ) : Stmt :=
  .call pBits [v 3] 3 ;; oracleLightPhysicalResultSetupBody pPowers

theorem oracleLightPhysicalResultSetupFromBlock_initialized
    {lim : Limits} {P : Program} {d base requests runs s pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hBitsCode : P[pBits]? = some blockBitsBody)
    (hPowerCode : P[pPowers]? = some powTableBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFit : base+2*(requests*runs)+Nat.size s+8 ≤ lim.space)
    (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let powers := base+2*(requests*runs)
    ∃ out t final, t ≤ blockBitsTime s+powTableTime (Nat.size s)+29 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromBlockBody pBits pPowers)
        ⟨frame [base,requests,runs,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ SameOutside mem out.mem powers (Nat.size s) ∧
      oracleLightDenseSpan final powers (Nat.size s) := by
  intro powers
  have hSize : (Nat.size s : ℤ) ≤ lim.word := by
    have h := (Int.ofNat_le.mpr (show Nat.size s ≤ lim.space by omega)).trans hSpace
    exact h
  obtain ⟨body,hBody,counted,t,hExec,ht,hCount,hMem⟩ :=
    blockBits_meets (d := d+1) (μ := mem) hBitsCode hWord hSize
  rw [hBitsCode,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun _ => false) hExec (by simp) (by decide) ready
  have hFirst := OracleNativeInitializedExec.call
    (σ := ⟨frame [base,requests,runs,s],mem⟩) (args := [v 3]) (x := 3)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hBitsCode hDepth
    (by simpa [Expr.val,frame] using hTrack)
  have hMiddle : Function.update (frame [(base : ℤ),requests,runs,s]) 3 (counted.loc 0) =
      frame [base,requests,runs,Nat.size s] := by
    rw [hCount,update_frame_setLocal]
    rfl
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hFrame,hSpan⟩ :=
    oracleLightPhysicalResultSetup_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hPowerCode hDepth hSpace hFit hWord
  refine ⟨out,3+t+u,final,?_,.seq hFirst ?_,hRegs,hTable,hFrame,hSpan⟩
  · omega
  · simpa only [hMiddle,hMem] using hSetup

/-- Replace the packed middle dimension in register two with the
number of signed runs used by both result slabs. -/
def oracleLightPhysicalResultRunsBody (pDelta : ℕ) : Stmt :=
  .call pDelta [v 2] 4 ;;
  .set 2 (k 2 *' (v 2 +' v 4) +' k 1) ;;
  .set 4 (k 0)

def oracleLightPhysicalResultSetupFromMiddleBody (pDelta pBits pPowers : ℕ) : Stmt :=
  oracleLightPhysicalResultRunsBody pDelta ;; oracleLightPhysicalResultSetupFromBlockBody pBits pPowers

set_option maxHeartbeats 600000 in
theorem oracleLightPhysicalResultSetupFromMiddle_initialized
    {lim : Limits} {P : Program} {d base requests M s pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hM : ((10107*M : ℕ) : ℤ) ≤ lim.word) (hConstant : (10107 : ℤ) ≤ lim.word)
    (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let k₀ := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    let runs := 2*(M+k₀)+1
    let powers := base+2*(requests*runs)
    (0 < requests) → (base+2*(requests*runs)+Nat.size s+8 ≤ lim.space) →
    ∃ out t final, t ≤ oracleLightDenseSweepDeltaTime M+blockBitsTime s+powTableTime (Nat.size s)+42 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers)
        ⟨frame [base,requests,M,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ SameOutside mem out.mem powers (Nat.size s) ∧
      oracleLightDenseSpan final powers (Nat.size s) := by
  intro k₀ runs powers hRequests hFit
  obtain ⟨body,hBody,delta,t,hRun,ht,hDeltaRet,hMem⟩ :=
    oracleLightDenseSweepDelta_meets (d := d+1) (μ := mem) hDelta hCount hDepth hM hConstant
  rw [hDelta,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads
    (allowed := fun p => decide (p = pCount)) hRun (by
      intro p body hAllowed hAt
      have hp : p = pCount := of_decide_eq_true hAllowed
      subst p
      rw [hCount,Option.some.injEq] at hAt
      subst body
      simp [walshRuntimeBlockCountBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr,
        oracleNativeRegisterCond]) (by simp [oracleLightDenseSweepDeltaBody,oracleNativeNoHeapReads,oracleNativeRegisterExpr])
      ready
  let initial : State := ⟨frame [base,requests,M,s],mem⟩
  let middle : State := ⟨Function.update initial.loc 4 (delta.loc 0),delta.mem⟩
  have hFirst := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (args := [v 2]) (x := 4)
    (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) hDelta (by omega)
    (by simpa [initial,Expr.val,frame] using hTrack)
  have hRunsFit : (runs : ℤ) ≤ lim.word := by
    have h := Nat.le_mul_of_pos_left (m := runs) hRequests
    exact (Int.ofNat_le.mpr (show runs ≤ lim.space by omega)).trans hSpace
  have hDeltaWord : delta.loc 0 = (k₀ : ℤ) := hDeltaRet
  have hRunsEq : (2 : ℤ)*(M+k₀)+1 = (runs : ℤ) := by
    simp [runs,Nat.cast_add,Nat.cast_mul]
  have hMidNonneg : 0 ≤ (M : ℤ)+k₀ := by positivity
  have hExpBound : (2 : ℤ)*(M+k₀)+1 ≤ lim.word := hRunsEq ▸ hRunsFit
  have hSafe : (k 2 *' (v 2 +' v 4) +' k 1).Safe lim middle := by
    simp [middle,initial,Expr.Safe,Expr.val,Op.eval,frame,hDeltaWord,abs_le,abs_of_nonneg hMidNonneg]
    omega
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 2) (r := live)
    hSafe (by simp [OracleNativeExpressionReads])
  let next : State := ⟨Function.update middle.loc 2 ((k 2 *' (v 2 +' v 4) +' k 1).val middle),middle.mem⟩
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4) (r := live)
    (σ := next) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update next.loc 4 0 = frame [base,requests,runs,s] := by
    have hVal : ((k 2 *' (v 2 +' v 4) +' k 1) : Expr).val middle = (runs : ℤ) := by
      simpa [middle,initial,Expr.val,Op.eval,frame,hDeltaWord] using hRunsEq
    change Function.update (Function.update (Function.update _ 4 _) 2 _) 4 0 = _
    rw [hVal]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;>
      simp [initial,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hFrame,hSpan⟩ :=
    oracleLightPhysicalResultSetupFromBlock_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hBits hPowers (by omega) hSpace hFit hWord
  refine ⟨out,3+t+(8+2)+u,final,?_,.seq (.seq hFirst (.seq hSet hClear)) ?_,hRegs,hTable,hFrame,hSpan⟩
  · omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromBlockBody pBits pPowers)
      ⟨Function.update next.loc 4 0,next.mem⟩ out u live final
    rw [hLoc]
    simpa only [next,middle,hMem] using hSetup

/-- Compute the packed middle dimension in the first three words of
the future result area. The slab producers can reuse those words. -/
def oracleLightPhysicalResultSetupFromTrialBody (pLog pDelta pBits pPowers : ℕ) : Stmt :=
  .call pLog [v 3 *' v 2,k 4,k 1,v 0] 4 ;;
  .set 2 (M (v 0)) ;;
  .set 4 (k 0) ;;
  oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupFromTrial_initialized
    {lim : Limits} {P : Program} {d base requests s p pLog pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let powers := base+2*(requests*runs)
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    0 < requests → base+2*(requests*runs)+Nat.size s+8 ≤ lim.space →
    ∃ out t final, t ≤ walshPackingLogTime mid+oracleLightDenseSweepDeltaTime mid+
          blockBitsTime s+powTableTime (Nat.size s)+55 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers)
        ⟨frame [base,requests,p,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i, Outside base 3 i → Outside powers (Nat.size s) i → out.mem i = mem i := by
  intro mid runs powers hPow hMid hRequests hFit
  have hValue : (s : ℤ)*p ≤ lim.word := by
    exact (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (s*p) :
      (s : ℤ)*p ≤ ((4^mid : ℕ) : ℤ)).trans hPow
  have hDest : base+3 ≤ lim.space := by omega
  obtain ⟨body,hCode,logged,t,hExec,ht,_,hMem,_,_,hFrame⟩ :=
    walshPackingLog_meets (d := d+1) (μ := mem) (target := s*p) (radix := 4) (secondary := 1)
      hLog (by decide) le_rfl (by decide)
      (by exact_mod_cast hValue) (by omega) hPow hDest hSpace
  change t ≤ walshPackingLogTime mid at ht
  rw [hLog,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  have hLive : (base : ℤ) ∈ live := by
    simpa [frame] using oraclePackingLog_written hTrack 0 (by decide)
  let a : State := ⟨frame [base,requests,p,s],mem⟩
  let b : State := ⟨Function.update a.loc 4 (logged.loc 0),logged.mem⟩
  let c : State := ⟨Function.update b.loc 2 ((M (v 0)).val b),logged.mem⟩
  have hArgs : ([v 3 *' v 2,k 4,k 1,v 0] : List Expr).map (·.val a) =
      [((s*p : ℕ) : ℤ),4,1,base] := by simp [a,frame,Expr.val,Op.eval,Nat.cast_mul]
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 3 *' v 2,k 4,k 1,v 0]) (x := 4)
    (by simp [a,frame,Expr.Safe,Expr.val,Op.eval]; omega)
    (by simp [OracleNativeExpressionReads]) hLog (by omega) (by rw [hArgs]; exact hTrack)
  have hLoad : (M (v 0)).val b = (mid : ℤ) := by
    simpa [b,a,frame,Expr.val] using hMem
  have hLoadSafe : (M (v 0)).Safe lim b := by
    simp [b,a,frame,Expr.Safe,Expr.val,Limits.Addr]
    omega
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 2) (r := live)
    hLoadSafe (by simpa [b,a,frame,OracleNativeExpressionReads,Expr.val] using hLive)
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (r := live) (σ := c) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update c.loc 4 0 = frame [base,requests,mid,s] := by
    change Function.update (Function.update (Function.update a.loc 4 _) 2 _) 4 0 = _
    rw [hLoad]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;> simp [a,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hKeep,hSpan⟩ :=
    oracleLightPhysicalResultSetupFromMiddle_initialized (P := P) (d := d) (mem := logged.mem)
      (ready := live) hDelta hCount hBits hPowers hDepth hSpace hMid hConstant hWord
      hRequests hFit
  refine ⟨out,8+t+(3+(2+u)),final,?_,.seq hCall (.seq hSet (.seq hClear ?_)),
    hRegs,hTable,hSpan,?_⟩
  · omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromMiddleBody pDelta pBits pPowers)
      ⟨Function.update c.loc 4 0,logged.mem⟩ out u live final
    rw [hLoc]
    exact hSetup
  · intro i hA hB
    exact (hKeep i hB).trans (hFrame i hA)

/-- Clock for sizing the two result slabs and preparing their power table. -/
def oracleLightPhysicalResultSetupTime (n s p : ℕ) : ℕ :=
  let mid := Nat.clog 4 (s*p)
  walshRuntimeBlockCountTime (walshNativeBlockCount n s)+walshPackingLogTime mid+
    oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67

/-- Derive the block-major request count from the native input
dimensions before laying out and initializing its result storage. -/
def oracleLightPhysicalResultSetupFromInputBody (pLog pDelta pCount pBits pPowers : ℕ) : Stmt :=
  .call pCount [v 1,v 3] 4 ;;
  .set 1 (v 4 *' (v 1 *' v 1)) ;;
  .set 4 (k 0) ;;
  oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupFromInput_initialized
    {lim : Limits} {P : Program} {d base n s p pLog pDelta pCount pBits pPowers : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let blocks := walshNativeBlockCount n s
    let requests := blocks*(n*n)
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let powers := base+2*(requests*runs)
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    base+2*(requests*runs)+Nat.size s+8 ≤ lim.space →
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime n s p ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromInputBody pLog pDelta pCount pBits pPowers)
        ⟨frame [base,n,p,s],mem⟩ out t ready final ∧
      [out.loc 0,out.loc 5,out.loc 6,out.loc 7,out.loc 8] =
        (oracleLightPhysicalResultLayout base requests runs (Nat.size s)).map (fun n => (n : ℤ)) ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i, Outside base 3 i → Outside powers (Nat.size s) i → out.mem i = mem i := by
  intro blocks requests mid runs powers hPow hMid hFit
  have hBlocks : 0 < blocks := by
    change 0 < (n+s-1)/s
    exact Nat.div_pos (by omega) hs
  have hRequests : 0 < requests := by dsimp [requests]; positivity
  have hReqSpace : requests ≤ lim.space := by
    have hRuns : 1 ≤ runs := by dsimp [runs]; omega
    have h := Nat.le_mul_of_pos_right requests (by omega : 0 < runs)
    omega
  have hSquare : n*n ≤ requests := Nat.le_mul_of_pos_left (n*n) hBlocks
  have hnSq : n ≤ n*n := Nat.le_mul_of_pos_right n hn
  have hNWord := (Int.ofNat_le.mpr (hnSq.trans (hSquare.trans hReqSpace))).trans hSpace
  have hSWord := (Int.ofNat_le.mpr hsn).trans hNWord
  obtain ⟨body,hCode,counted,t,hExec,ht,hRet,hMem⟩ :=
    walshRuntimeBlockCount_meets (d := d+1) (μ := mem) hCount hs hNWord hSWord
  change t ≤ walshRuntimeBlockCountTime blocks at ht
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨live,hTrack⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false)
    hExec (by simp) (by decide) ready
  let a : State := ⟨frame [base,n,p,s],mem⟩
  let b : State := ⟨Function.update a.loc 4 (counted.loc 0),counted.mem⟩
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a)
    (args := [v 1,v 3]) (x := 4) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hCount (by omega) (by simpa [a,frame,Expr.val] using hTrack)
  have hRet' : counted.loc 0 = (blocks : ℤ) := hRet
  have hSqWord : (n : ℤ)*n ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr (hSquare.trans hReqSpace)).trans hSpace
  have hReqWord : (blocks : ℤ)*(n*n) ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hReqSpace).trans hSpace
  have hSafe : (v 4 *' (v 1 *' v 1)).Safe lim b := by
    simp [b,a,frame,Expr.Safe,Expr.val,Op.eval,hRet',abs_of_nonneg (show 0 ≤ (n : ℤ) by positivity)]
    exact ⟨hSqWord,hReqWord⟩
  have hSet := OracleNativeInitializedExec.set (P := P) (d := d) (x := 1) (r := live)
    hSafe (by simp [OracleNativeExpressionReads])
  let c : State := ⟨Function.update b.loc 1 ((v 4 *' (v 1 *' v 1)).val b),counted.mem⟩
  have hClear := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 4)
    (r := live) (σ := c) (e := k 0) (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads])
  have hLoc : Function.update c.loc 4 0 = frame [base,requests,p,s] := by
    have hVal : (v 4 *' (v 1 *' v 1)).val b = (requests : ℤ) := by
      simp [a,b,frame,Expr.val,Op.eval,hRet',requests,Nat.cast_mul]
    change Function.update (Function.update (Function.update a.loc 4 _) 1 _) 4 0 = _
    rw [hVal]
    funext j
    rcases j with _ | _ | _ | _ | _ | j <;> simp [a,frame,Function.update_of_ne]
  obtain ⟨out,u,final,hu,hSetup,hRegs,hTable,hSpan,hFrame⟩ :=
    oracleLightPhysicalResultSetupFromTrial_initialized (P := P) (d := d) (mem := mem) (ready := live)
      hLog hDelta hCount hBits hPowers hDepth hSpace hConstant hWord
      hPow hMid hRequests hFit
  change u ≤ walshPackingLogTime mid+oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+55 at hu
  refine ⟨out,4+t+(6+(2+u)),final,?_,.seq hCall (.seq hSet (.seq hClear ?_)),
    hRegs,hTable,hSpan,hFrame⟩
  · change _ ≤ walshRuntimeBlockCountTime blocks+walshPackingLogTime mid+
        oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67
    omega
  · change OracleNativeInitializedExec lim P d (oracleLightPhysicalResultSetupFromTrialBody pLog pDelta pBits pPowers)
      ⟨Function.update c.loc 4 0,counted.mem⟩ out u live final
    rwa [hLoc,hMem]

/-- Publish the result workspace for the slab producers. The final
descriptor later replaces these eight words. -/
def oracleLightPhysicalResultSetupPublishBody (pLog pDelta pCount pBits pPowers pWrite : ℕ) : Stmt :=
  oracleLightPhysicalResultSetupFromInputBody pLog pDelta pCount pBits pPowers ;;
  .call pWrite [v 7,v 0,v 5,v 6,v 7,v 8,k 0,k 0,k 0] 9 ;;
  .set 0 (v 7)

set_option maxHeartbeats 800000 in
theorem oracleLightPhysicalResultSetupPublish_initialized
    {lim : Limits} {P : Program} {d base n s p pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n)
    (hConstant : (10107 : ℤ) ≤ lim.word) (hWord : (2 : ℤ)^Nat.size s ≤ lim.word) :
    let requests := walshNativeBlockCount n s*(n*n)
    let mid := Nat.clog 4 (s*p)
    let runs := 2*(mid+(⌈(10107/1000 : ℝ)*(mid : ℝ)⌉₊-mid))+1
    let width := requests*runs
    let powers := base+2*width
    let desc := powers+Nat.size s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ((4^mid : ℕ) : ℤ) ≤ lim.word → ((10107*mid : ℕ) : ℤ) ≤ lim.word →
    desc+8 ≤ lim.space →
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime n s p+55 ∧
      OracleNativeInitializedExec lim P d
        (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite)
        ⟨frame [base,n,p,s],mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem powers (powList 2 (Nat.size s)) ∧ oracleLightDenseSpan final powers (Nat.size s) ∧
      ∀ i < base, out.mem i = mem i := by
  intro requests mid runs width powers desc fields hPow hMid hFit
  obtain ⟨setup,t,live,ht,hSetup,hRegs,hTable,hLive,hFrame⟩ :=
    oracleLightPhysicalResultSetupFromInput_initialized (P := P) (d := d) (ready := ready) (mem := mem)
      hLog hDelta hCount hBits hPowers hDepth hSpace hn hs hsn hConstant hWord hPow hMid hFit
  have hVals : [setup.loc 0,setup.loc 5,setup.loc 6,setup.loc 7,setup.loc 8] =
      [(base : ℤ),((base+width : ℕ) : ℤ),powers,desc,((desc+8 : ℕ) : ℤ)] := by
    exact hRegs
  have hDesc : setup.loc 7 = (desc : ℤ) := by
    have h := congrArg (fun l : List ℤ => l[3]?.getD 0) hVals
    simpa using h
  have hFields : ∀ v ∈ fields, |v| ≤ lim.word := by
    have hBound := (Int.ofNat_le.mpr hFit).trans hSpace
    have hb : base ≤ powers := by dsimp [powers]; omega
    have hw : base+width ≤ powers := by dsimp [powers]; omega
    have hp : powers ≤ desc := by dsimp [desc]; omega
    intro v hv
    simp only [fields,List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rw [abs_of_nonneg (by positivity)] <;> omega
  obtain ⟨written,u,final,hu,hWriteTrack,hDescLive,hSeg,hOutside⟩ :=
    oracleLightPhysicalFinishDescriptor_initialized (d := d+1) (μ := setup.mem) (ready := live)
      fields rfl hWrite hFit hSpace hFields
  let args : List Expr := [v 7,v 0,v 5,v 6,v 7,v 8,k 0,k 0,k 0]
  have hArgs : args.map (·.val setup) = (desc : ℤ)::fields := by
    have h := congrArg (fun l : List ℤ => l++[0,0,0]) hVals
    simpa [args,fields,Expr.val,hDesc,Nat.cast_add] using congrArg (List.cons (desc : ℤ)) h
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := setup) (x := 9)
    (args := args) (r := live)
    (by
      have hZero : (0 : ℤ) ≤ lim.word := by omega
      simp [args,Expr.Safe,hZero])
    (by
      intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _)
    hWrite (by omega) (by rw [hArgs]; exact hWriteTrack)
  let published : State := ⟨Function.update setup.loc 9 (written.loc 0),written.mem⟩
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final) (x := 0)
    (σ := published) (e := v 7) (by trivial) (by trivial)
  let out : State := ⟨Function.update published.loc 0 ((v 7).val published),written.mem⟩
  have hCost : (args.map Expr.cost).sum = 9 := by decide +kernel
  refine ⟨out,t+((args.map Expr.cost).sum+2+u+2),final,?_,.seq hSetup (.seq hCall hSet),
    ?_,hSeg,hDescLive,?_,?_,?_⟩
  · omega
  · simpa [out,published,Expr.val] using hDesc
  · intro j hj
    have hj' : j < Nat.size s := by simpa using hj
    exact (hOutside (powers+j) (Or.inl (by dsimp [desc]; omega))).trans (hTable j hj)
  · intro j hj he
    exact hWriteTrack.keeps (hLive j hj he)
  · intro i hi
    have hb : base ≤ powers := by dsimp [powers]; omega
    have hd : powers ≤ desc := by dsimp [desc]; omega
    exact (hOutside i (Or.inl (by omega))).trans (hFrame i (Or.inl hi) (Or.inl (by omega)))

theorem oracleLightPhysicalResultSetupTime_le {n s p : ℕ}
    (_hn : 1 ≤ n) (hs : 0 < s) (hsn : s ≤ n)
    (hMiddle : 3*Nat.clog 4 (s*p) ≤ Nat.log 2 n+1) :
    oracleLightPhysicalResultSetupTime n s p ≤ 1000*n := by
  let mid := Nat.clog 4 (s*p)
  have hLog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hSize : Nat.size s ≤ Nat.log 2 n+1 :=
    (Nat.size_le_size hsn).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have hBlocks : walshNativeBlockCount n s ≤ n := by
    apply (ceilDiv_le_iff_le_mul hs).2
    exact Nat.le_mul_of_pos_left n hs
  have hOuter : walshNativeBlockCount (10107*mid) 1000 ≤ 11*mid+1 := by
    apply (ceilDiv_le_iff_le_mul (by decide : 0 < (1000 : ℕ))).2
    omega
  change 3*mid ≤ Nat.log 2 n+1 at hMiddle
  unfold oracleLightPhysicalResultSetupTime
  change walshRuntimeBlockCountTime (walshNativeBlockCount n s)+walshPackingLogTime mid+
    oracleLightDenseSweepDeltaTime mid+blockBitsTime s+powTableTime (Nat.size s)+67 ≤ _
  unfold oracleLightDenseSweepDeltaTime walshRuntimeBlockCountTime walshPackingLogTime blockBitsTime powTableTime
  omega

open Filter in
/-- Add result-buffer setup to an independently priced slab evaluator. -/
theorem oracleLightPhysicalResultSetup_charge {slabTime : List ℕ → ℕ}
    (hSlabs : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (fun pars =>
      oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+slabTime pars)) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hSlabs⟩ := hSlabs threshold inflation degree hThreshold hInflation
  refine ⟨1000+C,by positivity,?_⟩
  filter_upwards [hSlabs,oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hSlabs hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  change ((if factors.prod = 1 then 0 else
    oracleLightPhysicalResultSetupTime n s factors.prod+slabTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _
  by_cases hUnit : factors.prod = 1
  · rw [if_pos hUnit,Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · rw [if_neg hUnit,Nat.cast_add]
    have hCost := hSlabs U hU hDegree factors hLen hPool
    change ((if factors.prod = 1 then 0 else slabTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hCost
    rw [if_neg hUnit] at hCost
    have hn₁ : 1 ≤ n := by omega
    have hS₁ : 1 ≤ s := (fullFoldWitnessBlock_bounds hn₁).2.2.1
    have hSN := (fullFoldWitnessBlock_bounds hn₁).2.2.2
    have hFit : oracleLightPhysicalTrialFits 4 n s factors.prod :=
      ⟨hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩
    have hFuel := oracleLightPhysicalResultSetupTime_le hn₁ (by omega : 0 < s) hSN
      (oracleLightPhysicalTrialFits_middle le_rfl hFit)
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hRate : 1 ≤ oraclePhaseRate phase slot-0 := by
      norm_num [oraclePhaseRate,slot,savedFullFoldPhaseSavings,
        fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hGrow : (n : ℝ) ≤ (n : ℝ)^(oraclePhaseRate phase slot-0) := calc
      _ = (n : ℝ)^(1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn₁) hRate
    have hPay : (oracleLightPhysicalResultSetupTime n s factors.prod : ℝ) ≤
        ∑ i, 1000*(n : ℝ)^(oraclePhaseRate phase i-0) := calc
      _ ≤ 1000*(n : ℝ) := by exact_mod_cast hFuel
      _ ≤ 1000*(n : ℝ)^(oraclePhaseRate phase slot-0) := by gcongr
      _ ≤ _ := Finset.single_le_sum (f := fun i => (1000 : ℝ)*(n : ℝ)^(oraclePhaseRate phase i-0))
        (fun _ _ => by positivity) (Finset.mem_univ slot)
    simpa only [add_mul,Finset.sum_add_distrib] using add_le_add hPay hCost


/-- Clear the high slab using the two published slab bases. Their
difference is the exact number of signed-run words in one slab. -/
def oracleLightPhysicalWorkspaceZeroHighBody (pFill : ℕ) : Stmt :=
  .call pFill [M (v 0 +' k 1),M (v 0 +' k 1) -' M (v 0),k 0] 0

theorem oracleLightPhysicalWorkspaceZeroHigh_initialized
    {lim : Limits} {P : Program} {d desc lo width pFill : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ} {rest : List ℤ}
    (hFill : P[pFill]? = some fillBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hDesc : desc+2 ≤ lim.space) (hDst : lo+width+width ≤ lim.space)
    (hSeg : Seg mem desc ((lo : ℤ)::(↑(lo+width))::rest))
    (hReady : oracleLightDenseSpan ready desc 2) :
    ∃ out t final, t ≤ fillTime width+14 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalWorkspaceZeroHighBody pFill)
        ⟨frame [desc],mem⟩ out t ready final ∧
      Seg out.mem (lo+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (lo+width : ℕ) width ∧
      SameOutside mem out.mem (lo+width) width := by
  let a : State := ⟨frame [desc],mem⟩
  let args : List Expr := [M (v 0 +' k 1),M (v 0 +' k 1) -' M (v 0),k 0]
  have hZero : (0 : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hAddr₀ : Limits.Addr lim ((v 0).val a) := by
    simp [a,frame,Expr.val,Limits.Addr]
    omega
  have hAddr₁ : Limits.Addr lim ((v 0 +' k 1).val a) := by
    simp [a,frame,Expr.val,Op.eval,Limits.Addr]
    omega
  have hAddSafe : (v 0 +' k 1).Safe lim a := by
    simp [a,frame,Expr.Safe,Expr.val,Op.eval,abs_le,hOne]
    omega
  have hLo : (M (v 0)).val a = (lo : ℤ) := by
    simpa [a,frame,Expr.val] using hSeg 0 (by simp)
  have hHi : (M (v 0 +' k 1)).val a = ((lo+width : ℕ) : ℤ) := by
    simpa [a,frame,Expr.val,Op.eval] using hSeg 1 (by simp)
  have hWidth : (width : ℤ) ≤ lim.word := by omega
  have hArgs : args.map (·.val a) = [((lo+width : ℕ) : ℤ),width,0] := by
    simp [args,Expr.val,Op.eval,a,frame]
    have h₁ : mem (desc+1) = ((lo+width : ℕ) : ℤ) := by simpa using hSeg 1 (by simp)
    have h₀ : mem desc = (lo : ℤ) := by simpa using hSeg 0 (by simp)
    rw [h₁,h₀]
    simp
  have hSafe : ∀ e ∈ args, e.Safe lim a := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨hAddSafe,hAddr₁⟩
    · refine ⟨⟨hAddSafe,hAddr₁⟩,⟨trivial,hAddr₀⟩,?_⟩
      rw [show (Op.sub.eval ((M (v 0 +' k 1)).val a) ((M (v 0)).val a)) = (width : ℤ) by
        rw [hHi,hLo]; simp [Op.eval]]
      simpa using hWidth
    · exact hZero
  have hRead₀ : OracleNativeExpressionReads a ready (M (v 0)) := by
    exact ⟨trivial,by simpa [a,frame,Expr.val] using hReady 0 (by decide) (by decide)⟩
  have hRead₁ : OracleNativeExpressionReads a ready (M (v 0 +' k 1)) := by
    exact ⟨⟨trivial,trivial⟩,by simpa [a,frame,Expr.val,Op.eval] using hReady 1 (by decide) (by decide)⟩
  have hReads : ∀ e ∈ args, OracleNativeExpressionReads a ready e := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl
    · exact hRead₁
    · exact ⟨hRead₁,hRead₀⟩
    · trivial
  obtain ⟨body,hCode,written,t,hExec,ht,hValues,hFrame⟩ :=
    fill_meets (d := d+1) (μ := mem) (x := 0) hFill hSpace hDst
  rw [hFill,Option.some.injEq] at hCode
  cases hCode
  obtain ⟨final,hTrack,hLive⟩ := oracleLightFill_initialized (r := ready) hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := a) (x := 0)
    (args := args) hSafe hReads hFill hDepth (by rw [hArgs]; exact hTrack)
  let out : State := ⟨Function.update a.loc 0 (written.loc 0),written.mem⟩
  have hCost : (args.map Expr.cost).sum = 12 := by decide +kernel
  refine ⟨out,_,final,?_,hCall,hValues,?_,hFrame⟩
  · omega
  · simpa [oracleLightDenseSpan,frame,Nat.cast_add] using hLive

/-- Allocate the result workspace, then initialize the high slab before
any shift accumulates into it. The returned pointer stays live. -/
def oracleLightPhysicalScratchSetupZeroBody (pSetup pZero : ℕ) : Stmt :=
  .call pSetup ((List.range 8).map v) 8 ;;
  .call pZero [v 8] 9 ;;
  .set 0 (v 8)

theorem oracleLightPhysicalScratchSetupZero_initialized
    {lim : Limits} {P : Program} {d pSetup pZero pFill base width bits t desc : ℕ}
    {source : ℕ → ℤ} {ready live : Set ℤ} {original : List ℤ} {setupBody : Stmt} {setup : State}
    (hArity : original.length = 8)
    (hSetupCode : P[pSetup]? = some setupBody)
    (hZero : P[pZero]? = some (oracleLightPhysicalWorkspaceZeroHighBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRun : OracleNativeInitializedExec lim P (d+1) setupBody
      ⟨frame original,source⟩ setup t ready live)
    (hBase : setup.loc 0 = (desc : ℤ)) (hDescEq : desc = base+2*width+bits)
    (hFit : desc+8 ≤ lim.space)
    (hDesc : Seg setup.mem desc
      [base,((base+width : ℕ) : ℤ),((base+2*width : ℕ) : ℤ),desc,((desc+8 : ℕ) : ℤ),0,0,0])
    (hLive : oracleLightDenseSpan live desc 8)
    (hPow : Seg setup.mem (base+2*width) (powList 2 bits))
    (hPowLive : oracleLightDenseSpan live (base+2*width : ℕ) bits)
    (hKeep : Kept source setup.mem base) :
    ∃ out fuel final, fuel ≤ t+fillTime width+29 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalScratchSetupZeroBody pSetup pZero)
        ⟨frame original,source⟩ out fuel ready final ∧
      out.loc 0 = (desc : ℤ) ∧
      Seg out.mem desc
        [base,((base+width : ℕ) : ℤ),((base+2*width : ℕ) : ℤ),desc,((desc+8 : ℕ) : ℤ),0,0,0] ∧
      oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem (base+2*width) (powList 2 bits) ∧
      oracleLightDenseSpan final (base+2*width : ℕ) bits ∧ Kept source out.mem base := by
  let init : State := ⟨frame original,source⟩
  have hArgs : ((List.range 8).map v).map (·.val init) = original := by
    apply List.ext_getElem
    · simp [hArity]
    · intro i hi hj
      simp [init,frame,Expr.val,hj]
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := init) (x := 8)
    (args := (List.range 8).map v) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hSetupCode (by omega) (by rw [hArgs]; exact hRun)
  let middle : State := ⟨Function.update init.loc 8 (setup.loc 0),setup.mem⟩
  obtain ⟨cleared,u,final,hU,hTrack,hZeroSeg,hZeroLive,hFrame⟩ :=
    oracleLightPhysicalWorkspaceZeroHigh_initialized (d := d+1) hFill hDepth hSpace
      (by omega : desc+2 ≤ lim.space) (by omega : base+width+width ≤ lim.space) hDesc
      (fun j hj he => hLive j hj (by omega))
  have hSecond := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := middle) (x := 9)
    (args := [v 8]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    hZero (by omega) (by simpa [middle,Expr.val,hBase] using hTrack)
  let stored : State := ⟨Function.update middle.loc 9 (cleared.loc 0),cleared.mem⟩
  have hSet := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (r := final)
    (σ := stored) (x := 0) (e := v 8) (by trivial) (by trivial)
  let out : State := ⟨Function.update stored.loc 0 ((v 8).val stored),cleared.mem⟩
  have hCost : (((List.range 8).map v).map Expr.cost).sum = 8 := by decide +kernel
  refine ⟨out,_,final,?_,.seq hCall (.seq hSecond hSet),?_,?_,?_,hZeroSeg,hZeroLive,?_,?_,?_⟩
  · change (((List.range 8).map v).map Expr.cost).sum+2+t+(3+u+2) ≤ _
    omega
  · simpa [out,stored,middle,Expr.val] using hBase
  · intro j hj
    exact (hFrame (desc+j) (Or.inr (by omega))).trans (hDesc j hj)
  · intro j hj he
    exact hTrack.keeps (hLive j hj he)
  · intro j hj
    exact (hFrame (base+2*width+j) (Or.inr (by omega))).trans (hPow j hj)
  · intro j hj he
    exact hTrack.keeps (hPowLive j hj he)
  · intro i hi
    exact (hFrame i (Or.inl (by omega))).trans (hKeep i hi)

section
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
local notation "Mid" => OraclePackedLayout.middleBits (oracleUnitPackedLayout x 0 hp)
local notation "Outer" => (⌈(10107/1000 : ℝ)*(Mid : ℝ)⌉₊-Mid)
local notation "Runs" => (2*(Mid+Outer)+1)
local notation "Catalog" => selectorPhysicalGoodCatalog Mid Outer
local notation "InnerMap" => Prod.fst (deterministicBinaryLocatorMatrices Mid Outer Finset.univ)

omit [NeZero x.p] in
/-- The fixed output ranges use at most two request-by-run slabs and a
logarithmic power table. This bound excludes temporary producer work. -/
theorem oracleLightPhysicalResultLayout_words_le
    (hs : x.s ≤ x.n) (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1) :
    2*(x.len*Runs)+Nat.size x.s+8 ≤
      18*x.n^3*(Nat.log 2 x.n+1)+(Nat.log 2 x.n+1)+8 := by
  let L := Nat.log 2 x.n+1
  have hMR : 3*(Mid : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(Mid : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
  have hRuns : Runs ≤ 9*L := by unfold L at *; omega
  have hBits : Nat.size x.s ≤ L :=
    (Nat.size_le_size hs).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))
  have hLen : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  calc
    _ ≤ 2*(x.n^3*(9*L))+L+8 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul hLen hRuns)) hBits) _
    _ = _ := by dsimp [L]; ring

/-- Concrete output contract for the physical low and high producers.
Their native memory writes agree on request order, signed-run ordinal,
cutoff, and the one common LCM. -/
structure OracleLightPhysicalCollapsedSlabs (lim : Limits) (source mem : ℕ → ℤ)
    (fr : ℕ) (ready : Set ℤ) (Region : Type*) where
  plan : PhysicalFullFoldRunPlan Mid Outer Region
  lo : ℕ
  hi : ℕ
  powers : ℕ
  middle_small : 3*Mid ≤ Nat.log 2 x.n+1
  left_length : plan.shiftsL.length ≤ 2^Mid
  right_length : plan.shiftsR.length ≤ 2^Mid
  left_cover : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
    walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true
  right_cover : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
    walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true
  power_words : Seg mem powers (powList 2 (Nat.size x.s))
  powers_fit : powers+Nat.size x.s ≤ lim.space
  space_word : (lim.space : ℤ) ≤ lim.word
  count_word : (2*x.n : ℤ)^132 ≤ lim.word
  count_fit : fr+x.len ≤ lim.space
  runs_fit : Runs ≤ lim.space
  lo_fit : lo+x.len*Runs ≤ lim.space
  hi_fit : hi+x.len*Runs ≤ lim.space
  lo_disjoint : Apart fr x.len lo (x.len*Runs)
  hi_disjoint : Apart fr x.len hi (x.len*Runs)
  powers_disjoint : Apart fr x.len powers (Nat.size x.s)
  lo_live : oracleLightDenseSpan ready lo (x.len*Runs : ℕ)
  hi_live : oracleLightDenseSpan ready hi (x.len*Runs : ℕ)
  powers_live : oracleLightDenseSpan ready powers (Nat.size x.s)
  phaseMasks : Bool := false
  sourceGates : Bool := false
  lo_values : ∀ (q : Fin x.len) (r : Fin Runs), mem (lo+q.val*Runs+r.val) =
    ∑ i, ∑ j, lowRunNumerator
      ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) phaseMasks sourceGates)
      (selectorLowFullFoldCutoff Mid)
  hi_values : ∀ (q : Fin x.len) (r : Fin Runs), mem (hi+q.val*Runs+r.val) =
    (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator
      ((oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) phaseMasks sourceGates)
      (selectorLowFullFoldCutoff Mid)
  kept : Kept source mem fr

omit [NeZero x.p] in
theorem oracleLightPhysicalScratchWorkspace_fits {lim : Limits} {fr : ℕ}
    (hsn : x.s ≤ x.n) (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    fr+x.n^3+2*(x.len*Runs)+Nat.size x.s+8 ≤ lim.space := by
  have hLogBound : Nat.log 2 x.n+1 ≤ x.n+1 := Nat.succ_le_succ (Nat.log_le_self _ _)
  have hQuartic : x.n^3 ≤ (x.n+1)^4 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hSmall : x.n+1 ≤ (x.n+1)^4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < x.n+1 by omega) (by decide : 1 ≤ 4)
  have hBitsFit : Nat.size x.s ≤ x.n+1 :=
    ((Nat.size_le_size hsn).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) x.n))).trans hLogBound
  have hRange := oracleLightPhysicalResultLayout_words_le x hp hsn hMiddle
  rw [Nat.mul_assoc] at hRange
  have hBulk : x.n^3*(Nat.log 2 x.n+1) ≤ (x.n+1)^4 := calc
    _ ≤ (x.n+1)^3*(x.n+1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hLogBound
    _ = _ := (pow_succ _ _).symm
  omega

/-- Assemble the canonical slabs from a completed low pass and the
subsequent high pass. The high pass only needs to preserve the prefix
below its slab and retain the low pass's initialized cells. -/
theorem oracleLightPhysicalCollapsedSlabs_of_passes
    {lim : Limits} {source lowMem mem : ℕ → ℤ} {fr : ℕ}
    {lowReady ready : Set ℤ} {Region : Type*}
    (plan : PhysicalFullFoldRunPlan Mid Outer Region)
    (hSmall : 3*Mid ≤ Nat.log 2 x.n+1)
    (hLengths : plan.shiftsL.length ≤ 2^Mid ∧ plan.shiftsR.length ≤ 2^Mid)
    (hCoverL : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsL,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capL (walshVectorEquiv Mid q) s = true)
    (hCoverR : ∀ Q ∈ Catalog, ∀ q, ∃ s ∈ plan.shiftsR,
      walshRegionalTranslationGood InnerMap Q plan.regions plan.sites plan.capR (walshVectorEquiv Mid q) s = true)
    (hsn : x.s ≤ x.n) (hCells : fr+28*(x.n+1)^4 ≤ lim.space)
    (hs : 0 < x.s) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (sourceGates : Bool := false) :
    let lo := fr+x.n^3
    let width := x.len*Runs
    let hi := lo+width
    let powers := hi+width
    let factors (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : Fin Runs) :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
        ((r.val : ℤ)-((Mid+Outer : ℕ) : ℤ)) true sourceGates
    Kept source lowMem fr → Kept lowMem mem hi → lowReady ⊆ ready →
    oracleLightDenseSpan lowReady lo width → oracleLightDenseSpan ready hi width →
    oracleLightDenseSpan ready powers (Nat.size x.s) → Seg mem powers (powList 2 (Nat.size x.s)) →
    (∀ q r, lowMem (lo+q.val*Runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    (∀ q r, mem (hi+q.val*Runs+r.val) =
      (Nat.lcmUpto (2*Mid) : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j r) (selectorLowFullFoldCutoff Mid)) →
    ∃ slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mem fr ready Region,
      slabs.lo = lo ∧ slabs.hi = hi ∧ slabs.powers = powers := by
  intro lo width hi powers factors hLowKept hHighKept hLive hLoLive hHiLive hPowLive hPow hLow hHigh
  have hFit := oracleLightPhysicalScratchWorkspace_fits x hp hsn hSmall hCells
  have hPayload : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  have hLen : 0 < x.len := by
    change 0 < ((x.n+x.s-1)/x.s)*(x.n*x.n)
    exact Nat.mul_pos (Nat.div_pos (by omega) hs) (Nat.mul_pos hn hn)
  have hWidth (q : Fin x.len) (r : Fin Runs) : q.val*Runs+r.val < width := by
    calc
      _ < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
      _ ≤ width := Nat.mul_le_mul_right _ q.isLt
  have hRunFit : Runs ≤ width := by
    simpa [width] using Nat.mul_le_mul_right Runs (show 1 ≤ x.len by omega)
  refine ⟨{
    plan := plan, lo := lo, hi := hi, powers := powers
    middle_small := hSmall, left_length := hLengths.1, right_length := hLengths.2
    left_cover := hCoverL, right_cover := hCoverR
    power_words := hPow, space_word := hSpace, count_word := hWord
    powers_fit := by dsimp [powers,hi,lo,width]; omega
    count_fit := by dsimp [lo,width] at *; omega
    runs_fit := by dsimp [width] at *; omega
    lo_fit := by dsimp [lo,width]; omega
    hi_fit := by dsimp [hi,lo,width]; omega
    lo_disjoint := Or.inl (by dsimp [lo]; omega)
    hi_disjoint := Or.inl (by dsimp [hi,lo]; omega)
    powers_disjoint := Or.inl (by dsimp [powers,hi,lo]; omega)
    lo_live := fun j h₀ h₁ => hLive (hLoLive j h₀ h₁)
    hi_live := hHiLive, powers_live := hPowLive
    phaseMasks := true, sourceGates := sourceGates
    lo_values := fun q r => (hHighKept _ (by have := hWidth q r; dsimp [hi]; omega)).trans (hLow q r)
    hi_values := hHigh
    kept := fun z hz => (hHighKept z (by dsimp [hi,lo]; omega)).trans (hLowKept z hz)
  }, rfl, rfl, rfl⟩


/-- Reserve the block-major output immediately above the input prefix.
The published workspace starts beyond that reservation. -/
def oracleLightPhysicalResultScratchSetupBody (pSetup : ℕ) : Stmt :=
  .call pSetup [v 7 +' v 0 *' (v 0 *' v 0),v 0,v 6,v 5] 0

omit [NeZero x.p] in
set_option maxHeartbeats 700000 in
theorem oracleLightPhysicalResultScratchSetup_initialized
    {lim : Limits} {P : Program} {d fr pSetup pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hCode : P[pSetup]? = some (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite))
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x mem fr) (hn₂ : 2 ≤ x.n) (hpN : x.p ≤ x.n^2)
    (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime x.n x.s x.p+67 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalResultScratchSetupBody pSetup)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      (∀ i < base, out.mem i = mem i) := by
  intro base width powers desc fields
  have hs := hPre.2.1
  have hsn := hPre.2.2.1
  have hNWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word := by
    have hN : (1 : ℤ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
    push_cast
    exact ((pow_le_pow_left₀ (by positivity) (show (x.n : ℤ) ≤ 2*x.n by omega) 28).trans
      (pow_le_pow_right₀ (by omega) (by decide : 28 ≤ 132))).trans hWord
  obtain ⟨hConstant,_,_,hBitsWord,hMWord,hPowWord⟩ :=
    oracleLightDenseSweepPlanner_wordBounds hp hn₂ hs hsn hpN hNWord
  have hSmallWord : (2 : ℤ)^Nat.size x.s ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) (Nat.size_le_size hsn)).trans hBitsWord
  have hFit : desc+8 ≤ lim.space :=
    oracleLightPhysicalScratchWorkspace_fits x hp hsn hMiddle hCells
  obtain ⟨setup,t,final,ht,hSetup,hRet,hSeg,hLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalResultSetupPublish_initialized (d := d+1) (mem := mem) (ready := ready)
      hLog hDelta hCount hBits hPowers hWrite hDepth hSpace (by omega : 0 < x.n) hs hsn hConstant hSmallWord
      hPowWord hMWord hFit
  let initial : State := ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩
  let args : List Expr := [v 7 +' v 0 *' (v 0 *' v 0),v 0,v 6,v 5]
  have hArgs : args.map (·.val initial) = [(base : ℤ),x.n,x.p,x.s] := by
    simp [args,initial,foldedScratchOracleTask,Expr.val,Op.eval,frame,base,Nat.cast_add,pow_succ]
    ring
  have hBaseWord : (base : ℤ) ≤ lim.word := by
    exact (Int.ofNat_le.mpr (show base ≤ lim.space by dsimp [base]; omega)).trans hSpace
  have hNcube : (x.n : ℤ)*(x.n*x.n) ≤ lim.word := by
    have h : ((x.n^3 : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr (show x.n^3 ≤ base by dsimp [base]; omega)).trans hBaseWord
    simpa [Nat.cast_pow,pow_succ,mul_comm,mul_assoc] using h
  have hNsquare : (x.n : ℤ)*x.n ≤ lim.word := by
    have hN : (1 : ℤ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
    exact (le_mul_of_one_le_left (by positivity) hN).trans hNcube
  have hSafe : ∀ e ∈ args, e.Safe lim initial := by
    intro e he
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> simp [initial,foldedScratchOracleTask,Expr.Safe,Expr.val,Op.eval,frame]
    have hCast : (fr : ℤ)+x.n*(x.n*x.n) = (base : ℤ) := by
      simp [base,Nat.cast_add,pow_succ]
      ring
    rw [hCast]
    exact ⟨⟨hNsquare,hNcube⟩,by simpa using hBaseWord⟩
  have hRead : ∀ e ∈ args, OracleNativeExpressionReads initial ready e := by
    intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [args,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
  have hCall := OracleNativeInitializedExec.call (lim := lim) (d := d) (σ := initial) (x := 0)
    (args := args) hSafe hRead hCode (by omega) (by rw [hArgs]; exact hSetup)
  let out : State := ⟨Function.update initial.loc 0 (setup.loc 0),setup.mem⟩
  have hFuel : (args.map Expr.cost).sum = 10 := by decide +kernel
  refine ⟨out,_,final,?_,hCall,?_,hSeg,hLive,hPow,hPowLive,hKeep⟩
  · omega
  · change setup.loc 0 = (desc : ℤ) at hRet
    simpa only [out,Function.update_self] using hRet

omit [NeZero x.p] in
/-- The concrete scratch-ABI setup and high-slab initializer run as a
single producer prefix and return its live workspace descriptor. -/
theorem oracleLightPhysicalScratchSetupZero_fromInput
    {lim : Limits} {P : Program}
    {d fr pSetup pScratch pZero pFill pLog pDelta pCount pBits pPowers pWrite : ℕ}
    {mem : ℕ → ℤ} {ready : Set ℤ}
    (hSetup : P[pSetup]? = some (oracleLightPhysicalResultSetupPublishBody pLog pDelta pCount pBits pPowers pWrite))
    (hScratch : P[pScratch]? = some (oracleLightPhysicalResultScratchSetupBody pSetup))
    (hZero : P[pZero]? = some (oracleLightPhysicalWorkspaceZeroHighBody pFill))
    (hFill : P[pFill]? = some fillBody)
    (hLog : P[pLog]? = some walshPackingLogBody)
    (hDelta : P[pDelta]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBits : P[pBits]? = some blockBitsBody) (hPowers : P[pPowers]? = some powTableBody)
    (hWrite : P[pWrite]? = some oracleLightPhysicalFinishDescriptorBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x mem fr) (hn₂ : 2 ≤ x.n) (hpN : x.p ≤ x.n^2)
    (hMiddle : 3*Mid ≤ Nat.log 2 x.n+1)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word)
    (hCells : fr+28*(x.n+1)^4 ≤ lim.space) :
    let base := fr+x.n^3
    let width := x.len*Runs
    let powers := base+2*width
    let desc := powers+Nat.size x.s
    let fields : List ℤ := [base,base+width,powers,desc,desc+8,0,0,0]
    ∃ out t final, t ≤ oracleLightPhysicalResultSetupTime x.n x.s x.p+fillTime width+96 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalScratchSetupZeroBody pScratch pZero)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),mem⟩ out t ready final ∧
      out.loc 0 = (desc : ℤ) ∧ Seg out.mem desc fields ∧ oracleLightDenseSpan final desc 8 ∧
      Seg out.mem (base+width) (List.replicate width 0) ∧
      oracleLightDenseSpan final (base+width : ℕ) width ∧
      Seg out.mem powers (powList 2 (Nat.size x.s)) ∧ oracleLightDenseSpan final powers (Nat.size x.s) ∧
      Kept mem out.mem base := by
  intro base width powers desc fields
  obtain ⟨setup,t,live,ht,hRun,hRet,hDesc,hLive,hPow,hPowLive,hKeep⟩ :=
    oracleLightPhysicalResultScratchSetup_initialized x hp (d := d+1) (ready := ready)
      hSetup hLog hDelta hCount hBits hPowers hWrite (by omega) hSpace hPre hn₂ hpN hMiddle hWord hCells
  have hFit : desc+8 ≤ lim.space :=
    oracleLightPhysicalScratchWorkspace_fits x hp hPre.2.2.1 hMiddle hCells
  obtain ⟨out,u,final,hu,hTrack,hPtr,hSeg,hReady,hHigh,hHighLive,hPower,hPowerReady,hFrame⟩ :=
    oracleLightPhysicalScratchSetupZero_initialized (base := base) (width := width) (bits := Nat.size x.s)
      (by rfl) hScratch hZero hFill (by omega) hSpace hRun hRet rfl hFit hDesc hLive hPow hPowLive hKeep
  refine ⟨out,u,final,?_,hTrack,hPtr,hSeg,hReady,hHigh,hHighLive,hPower,hPowerReady,hFrame⟩
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem OracleLightPhysicalCollapsedSlabs.finish_ends
    {lim : Limits} {P : Program} {entry pRunFinish pSum pNormalize pQuot d fr : ℕ}
    {source mem : ℕ → ℤ} {ready : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source mem fr ready Region)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) :
    ∃ out u final, u ≤ oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s) ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pRunFinish)
        ⟨frame ((fr : ℤ)::oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers),mem⟩
        out u ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  refine oracleLightPhysicalCollapsedCountFinish_ends (x := x) (source := source) (mem := mem)
    (Region := Region) (lim := lim) (P := P) (d := d)
    (entry := entry) (pFinish := pRunFinish) (pSum := pSum) (pNormalize := pNormalize) (pQuot := pQuot)
    (fr := fr) (inputFr := fr) (lo := slabs.lo) (hi := slabs.hi) (powers := slabs.powers) (ready := ready)
    hp hn hPre.1 hPre.2.2.1 he hf hs hNormal hq hDepth
    slabs.power_words slabs.powers_fit slabs.space_word slabs.count_word slabs.count_fit slabs.kept slabs.phaseMasks slabs.sourceGates
    slabs.plan slabs.middle_small slabs.left_length slabs.right_length slabs.left_cover slabs.right_cover
    slabs.runs_fit slabs.lo_fit slabs.hi_fit slabs.lo_disjoint slabs.hi_disjoint slabs.powers_disjoint
    slabs.lo_live slabs.hi_live slabs.powers_live ?_ ?_
  · intro q r
    exact slabs.lo_values q r
  · intro q r
    exact slabs.hi_values q r



/-- Publish the scratch result address and finalizer descriptor pointer. -/
def oracleLightPhysicalFinishContextBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2]


/-- Publish the scaled finalizer descriptor and its continuation
context before the high sweep. Slot 15 returns the first free word
after the tile table and its sentinel. -/
def oracleLightPhysicalFinishSetupBody (pScale pContext contextReg : ℕ) : Stmt :=
  .call pScale [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 12 ;;
  .call pContext [v 8,v 9,v 0] 13 ;;
  .store (v 10 +' k 11 *' v 11) (v 8) ;;
  .set 15 (v 10 +' k 11 *' v 11 +' k 1) ;;
  .set contextReg (v 8)


/-- Reload the output address and the published descriptor pointer
from the two-word continuation context. -/
def oracleLightPhysicalFinishFrameBody (contextReg : ℕ) : Stmt :=
  .set 7 (M (v contextReg)) ;; .set 8 (M (v contextReg +' k 1))


/-- The packed dispatcher ends with its cursor one descriptor past
the final tile. Read the continuation pointer stored at that address. -/
def oracleLightPhysicalFinishFrameFromCursorBody (contextReg : ℕ) : Stmt :=
  .set contextReg (M (M (k 77))) ;; oracleLightPhysicalFinishFrameBody contextReg




/-- The result of a linked native producer, including the descriptor
read by the entry and the proof data for its two output slabs. -/
def OracleLightPhysicalCollapsedProducesFrom (lim : Limits) (P : Program)
    (d fr buildFuel : ℕ) (buildBody : Stmt) (source : ℕ → ℤ)
    (ready : Set ℤ) (Region : Type*) (args : List ℤ) (input : ℕ → ℤ) : Prop :=
  ∃ (afterBuild : State) (t desc : ℕ) (live : Set ℤ)
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source afterBuild.mem fr live Region),
    t ≤ buildFuel ∧
    OracleNativeInitializedExec lim P d buildBody
      ⟨frame args,input⟩ afterBuild t ready live ∧
    afterBuild.loc 0 = (desc : ℤ) ∧ desc+8 ≤ lim.space ∧
    Seg afterBuild.mem desc (oracleLightPhysicalFinishFields x hp slabs.lo slabs.hi slabs.powers) ∧
    oracleLightDenseSpan live desc 8

def OracleLightPhysicalCollapsedProduces (lim : Limits) (P : Program)
    (d fr buildFuel : ℕ) (buildBody : Stmt) (source : ℕ → ℤ)
    (ready : Set ℤ) (Region : Type*) : Prop :=
  OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr buildFuel buildBody source ready Region
    (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) source

def oracleLightPhysicalWorkspaceStageArgs : List Expr :=
  (List.range 9).map v ++ [M (v 8),M (v 8 +' k 1),M (v 8 +' k 2),M (v 8 +' k 4)]

/-- The slab producer receives the original oracle arguments followed
by the descriptor pointer, low and high bases, powers, and scratch cursor. -/
def oracleLightPhysicalWorkspaceProducerBody (pPrefix pSlabs : ℕ) : Stmt :=
  .call pPrefix ((List.range 8).map v) 8 ;;
  .call pSlabs oracleLightPhysicalWorkspaceStageArgs 0



private def OracleLightPhysicalCollapsedSlabs.afterWrite
    {lim : Limits} {fr dst words : ℕ} {source before after : ℕ → ℤ}
    {live final : Set ℤ} {Region : Type*}
    (slabs : OracleLightPhysicalCollapsedSlabs x hp hn lim source before fr live Region)
    (hOutside : SameOutside before after dst words) (hKeeps : live ⊆ final)
    (hFr : fr ≤ dst)
    (hLo : Apart dst words slabs.lo (x.len*Runs))
    (hHi : Apart dst words slabs.hi (x.len*Runs))
    (hPowers : Apart dst words slabs.powers (Nat.size x.s)) :
    OracleLightPhysicalCollapsedSlabs x hp hn lim source after fr final Region := by
  have hDiff {a n i : ℕ} (h : Apart dst words a n) (hi : i < n) :
      after (a+i) = before (a+i) := by
    apply hOutside
    change a+i < dst ∨ dst+words ≤ a+i
    rcases h with h | h <;> omega
  exact
    { slabs with
      power_words := fun i hi => (hDiff hPowers (by simpa using hi)).trans (slabs.power_words i hi)
      lo_live := fun j hj hj' => hKeeps (slabs.lo_live j hj hj')
      hi_live := fun j hj hj' => hKeeps (slabs.hi_live j hj hj')
      powers_live := fun j hj hj' => hKeeps (slabs.powers_live j hj hj')
      lo_values := fun q r => by
        rw [Nat.add_assoc, hDiff hLo (by
          calc
            q.val*Runs+r.val < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
            _ ≤ x.len*Runs := Nat.mul_le_mul_right _ (by omega))]
        simpa only [Nat.add_assoc] using slabs.lo_values q r
      hi_values := fun q r => by
        rw [Nat.add_assoc, hDiff hHi (by
          calc
            q.val*Runs+r.val < (q.val+1)*Runs := by rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_lt_add_left r.isLt _
            _ ≤ x.len*Runs := Nat.mul_le_mul_right _ (by omega))]
        simpa only [Nat.add_assoc] using slabs.hi_values q r
      kept := fun i hi => (hOutside i (show i < dst ∨ dst+words ≤ i from Or.inl (hi.trans_le hFr))).trans
        (slabs.kept i hi) }

/-- The producer publishes the descriptor from registers zero through eight.
The call leaves its pointer in register zero. -/
def oracleLightPhysicalPublishDescriptorBody (pWrite : ℕ) : Stmt :=
  .call pWrite ((List.range 9).map v) 9

/-- Publish the descriptor, then install the two caller slots used by
the compiled finalizer call. -/
def oracleLightPhysicalPublishThenFrameBody (pWrite : ℕ) : Stmt :=
  oracleLightPhysicalPublishDescriptorBody pWrite ;;
  .set 7 (v 10) ;; .set 8 (v 0)





set_option maxHeartbeats 1000000 in
/-- Wire the physical producers to the native finalizer. The only
producer postcondition is the initialized descriptor and its two
authenticated slabs. -/
theorem oracleLightPhysicalCollapsedEntry_fromSlabs_initialized
    {lim : Limits} {P : Program} {d pBuild pFinish pRunFinish pSum pNormalize pQuot fr buildFuel : ℕ}
    {source : ℕ → ℤ} {ready : Set ℤ} {Region : Type*} {buildBody : Stmt}
    (hb : P[pBuild]? = some buildBody)
    (he : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hf : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNormal : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hPre : foldedScratchOracleTask.Pre x source fr)
    (hBuild : OracleLightPhysicalCollapsedProduces x hp hn lim P (d+1) fr buildFuel buildBody
      source ready Region) :
    ∃ out fuel final,
      fuel ≤ oracleLightPhysicalCollapsedEntryTime buildFuel
        (oracleLightTranslatedCountFinishTime x.len Runs (Nat.size x.s)) ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalCollapsedEntryBody pBuild pFinish)
        ⟨frame (foldedScratchOracleTask.args x ++ [(fr : ℤ)]),source⟩ out fuel ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  obtain ⟨afterBuild,t,desc,live,slabs,hTime,hRun,hRet,hFit,hDesc,hLive⟩ := hBuild
  have hFinish := OracleLightPhysicalCollapsedSlabs.finish_ends x hp hn slabs hPre he hf hs hNormal hq
    (d := d+1) (by omega)
  exact oracleLightPhysicalCollapsedEntry_initialized hb he (by omega) hSpace
    ⟨afterBuild,t,desc,live,_,hTime,hRun,hRet,rfl,hFit,hDesc,hLive,hFinish⟩

end

/-- The oracle clock is the producer clock, the signed-run scan, and
the two linked calls. It is read from the original task parameters. -/
noncomputable def oracleLightPhysicalCollapsedClock (buildTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  let n := pars[0]?.getD 0
  let s := pars[2]?.getD 1
  let p := pars[3]?.getD 0
  let M := Nat.clog 4 (s*p)
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  oracleLightPhysicalCollapsedEntryTime (buildTime pars)
    (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s))

set_option maxHeartbeats 1000000 in
/-- A producer establishing the concrete slab contract gives the
existing scratch-oracle interface. This linkage is uniform under any
program suffix appended by the upstream dispatcher. -/
theorem oracleLightPhysicalCollapsedEntry_solves_when
    {P : Program} {entry pBuild pFinish pRunFinish pSum pNormalize pQuot : ℕ} {buildBody : Stmt}
    {buildTime : List ℕ → ℕ} {need : List ℕ → Need} {guard : OracleInst → Prop} {Region : Type*}
    (he : P[entry]? = some (oracleLightPhysicalCollapsedEntryBody pBuild pFinish))
    (hb : P[pBuild]? = some buildBody)
    (hf : P[pFinish]? = some (oracleLightTranslatedCountFinishBody pRunFinish))
    (hr : P[pRunFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hNeedDepth : ∀ pars, 4 ≤ (need pars).depth)
    (hProducer : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr → guard x →
      (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
      ∀ (hp : 0 < x.p) (hN : 0 < x.n) [NeZero x.p],
        OracleLightPhysicalCollapsedProduces x hp hN lim (P++R) (d+1) fr
          (buildTime (foldedScratchOracleTask.pars x)) buildBody source (Set.Ico 0 (fr : ℤ)) Region) :
    SolvesN (foldedScratchOracleTaskWhen guard) P entry
      (oracleLightPhysicalCollapsedClock buildTime) need := by
  refine ⟨_,he,?_⟩
  intro R lim d x source fr hPre hNeed
  have hSource : foldedScratchOracleTask.Pre x source fr := hPre.1
  have hGuard : guard x := hPre.2
  have hp : 0 < x.p := hSource.2.2.2
  have hN : 0 < x.n := hSource.1.n_pos
  let _ : NeZero x.p := ⟨by omega⟩
  have hDepth : d+3 < lim.depth := by
    have h := hNeed.depth
    have hFour := hNeedDepth (foldedScratchOracleTask.pars x)
    change d+(need (foldedScratchOracleTask.pars x)).depth ≤ lim.depth at h
    omega
  have hRun := hProducer R lim d x source fr hSource hGuard hNeed hp hN
  obtain ⟨out,t,_,hTime,hTrace,_,hPost⟩ := oracleLightPhysicalCollapsedEntry_fromSlabs_initialized x hp hN
    (getElem?_append_of_eq_some hb R) (getElem?_append_of_eq_some hf R)
    (getElem?_append_of_eq_some hr R) (getElem?_append_of_eq_some hs R)
    (getElem?_append_of_eq_some hn R) (getElem?_append_of_eq_some hq R)
    hDepth hNeed.space hSource hRun
  exact ⟨out,t,hTrace.exec,hTime,hPost⟩

/-- Append the concrete finalizer to the producer program, reusing the
producer's exact-quotient entry. The producer can publish its finalizer
descriptor with the first appended routine. -/
def oracleLightPhysicalCollapsedProgram (core : Program) (pBuild pQuot : ℕ) : Program :=
  let base := core.length
  core ++ [oracleLightPhysicalFinishDescriptorBody,
    selectorTranslatedRunSumBody,
    selectorTranslatedNormalizeBody pQuot,
    selectorTranslatedRunLCMFinishBody (base+1) (base+2),
    oracleLightTranslatedCountFinishBody (base+3),
    oracleLightPhysicalCollapsedEntryBody pBuild (base+4)]

/-- The fixed program accepts the producer’s guard and uses the concrete
paired-slab contract to prove the scratch evaluator. -/
theorem oracleLightPhysicalCollapsedProgram_solves
    {core : Program} {pBuild pQuot : ℕ} {buildBody : Stmt}
    {buildTime : List ℕ → ℕ} {need : List ℕ → Need} {Region : Type*}
    {guard : OracleInst → Prop}
    (hb : core[pBuild]? = some buildBody)
    (hq : core[pQuot]? = some exactQuotientBody)
    (hNeedDepth : ∀ pars, 4 ≤ (need pars).depth)
    (hProducer : ∀ (R : Program) (lim : Limits) (d : ℕ) (x : OracleInst) (source : ℕ → ℤ) (fr : ℕ),
      foldedScratchOracleTask.Pre x source fr → guard x →
      (need (foldedScratchOracleTask.pars x)).Ok lim fr d →
      ∀ (hp : 0 < x.p) (hN : 0 < x.n) [NeZero x.p],
        OracleLightPhysicalCollapsedProduces x hp hN lim
          (oracleLightPhysicalCollapsedProgram core pBuild pQuot ++ R) (d+1) fr
          (buildTime (foldedScratchOracleTask.pars x)) buildBody source (Set.Ico 0 (fr : ℤ)) Region) :
    SolvesN (foldedScratchOracleTaskWhen guard)
      (oracleLightPhysicalCollapsedProgram core pBuild pQuot) (core.length+5)
      (oracleLightPhysicalCollapsedClock buildTime) need := by
  refine oracleLightPhysicalCollapsedEntry_solves_when
    (pBuild := pBuild) (pFinish := core.length+4) (pRunFinish := core.length+3)
    (pSum := core.length+1) (pNormalize := core.length+2) (pQuot := pQuot)
    ?_ (getElem?_append_of_eq_some hb _) ?_ ?_ ?_ ?_ (getElem?_append_of_eq_some hq _)
    hNeedDepth hProducer
  all_goals
    unfold oracleLightPhysicalCollapsedProgram
    rw [List.getElem?_append_right (by omega)]
    simp

open Filter in
set_option maxHeartbeats 1000000 in
/-- The concrete entry clock and its layout-dependent signed-run count
fit the host budget once the producer work is charged. -/
private theorem oracleLightPhysicalCollapsedClock_charge_withExtra
    {buildTime : List ℕ → ℕ} {extra : ℕ → ℕ → ℕ → ℕ}
    (hBase : OracleLightScheduledCharge (oracleLightNonunitFuel buildTime) 0)
    (hExtra : ∀ n s p, 0 < n → 0 < s →
      let M := Nat.clog 4 (s*p)
      let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
      extra n s p ≤ oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s)+80) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock (fun pars =>
      buildTime pars+extra (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)))) 0 := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨C,hC,hBase⟩ := hBase threshold inflation degree hThreshold hInflation
  obtain ⟨D,hD,hFinish⟩ := oracleLightTranslatedCountFinish_fuel_le 5 1
  refine ⟨C+2*(D+80),by positivity,?_⟩
  filter_upwards [hBase,hFinish,oracleLightHostPhysicalTrialFourth_le threshold inflation degree
    hThreshold hInflation,eventually_ge_atTop (4 : ℕ)] with n hBase hFinish hFourth hn
  intro U hU hDegree s guard floor factors hLen hPool phase
  by_cases hp : factors.prod = 1
  · change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_pos hp, Nat.cast_zero]
    exact Finset.sum_nonneg (fun _ _ => by positivity)
  · have hM := oracleLightPhysicalTrialFits_middle (cutoff := 4) le_rfl
      (show oracleLightPhysicalTrialFits 4 n s factors.prod from
        ⟨hn,hFourth U factors.prod factors hU hDegree le_rfl hLen hPool⟩)
    let M := Nat.clog 4 (s*factors.prod)
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    let L := Nat.log 2 n+1
    change 3*M ≤ L at hM
    have hMR : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hM
    have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
      apply Nat.ceil_le.mpr
      push_cast
      nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
    have hDim : dim ≤ 4*L := by dsimp [dim]; change 3*M ≤ L at hM; omega
    have hL : 2 ≤ L := by
      have h := Nat.log_mono_right (b := 2) hn
      norm_num at h
      unfold L
      omega
    have hRuns : 2*dim+1 ≤ L^5 := calc
      _ ≤ 9*L := by omega
      _ ≤ L^4*L := Nat.mul_le_mul_right L ((by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left hL _))
      _ = _ := (pow_succ _ _).symm
    have hs : s ≤ n := (fullFoldWitnessBlock_bounds (by omega)).2.2.2
    have hBits : Nat.size s ≤ 1*L := by
      rw [Nat.one_mul]
      exact (Nat.size_le_size hs).trans (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
    let slot : Fin (savedFullFoldPhaseSavings phase).length := ⟨2,by simp [savedFullFoldPhaseSavings]⟩
    have hF := hFinish (walshNativeBlockCount n s*n*n) (2*dim+1) (Nat.size s) phase le_rfl hRuns hBits
    have hFin : (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s) : ℝ) ≤ D*(n : ℝ)^(oraclePhaseRate phase slot-0) := by
      simpa only [Nat.mul_assoc,oraclePhaseRate,sub_zero,slot] using hF
    have hSlot : 0 ≤ oraclePhaseRate phase slot-0 := by
      dsimp [oraclePhaseRate,slot,savedFullFoldPhaseSavings]
      norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
    have hOne := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega) : (1 : ℝ) ≤ n) hSlot
    have hExtra' := hExtra n s factors.prod (by omega)
      (show 0 < s from (fullFoldWitnessBlock_bounds (by omega)).2.2.1)
    change extra n s factors.prod ≤ oracleLightTranslatedCountFinishTime
      (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 at hExtra'
    have hExtraR : (extra n s factors.prod : ℝ) ≤
      oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 := by
      exact_mod_cast hExtra'
    have hFinish' : (extra n s factors.prod : ℝ) +
        (oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s) : ℝ)+80 ≤
        ∑ i, 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase i-0) := by
      refine (show _ ≤ 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase slot-0) by
        linarith only [hFin,hOne,hExtraR]).trans ?_
      exact Finset.single_le_sum (f := fun i => 2*(D+80)*(n : ℝ)^(oraclePhaseRate phase i-0))
        (fun _ _ => by positivity) (Finset.mem_univ slot)
    have hB := hBase U hU hDegree factors hLen hPool
    have hB' : (buildTime [n,U,s,factors.prod] : ℝ) ≤
        ∑ i, C*(n : ℝ)^(oraclePhaseRate phase i-0) := by
      change ((if factors.prod = 1 then 0 else buildTime [n,U,s,factors.prod] : ℕ) : ℝ) ≤ _ at hB
      rwa [if_neg hp] at hB
    change ((if factors.prod = 1 then 0 else _ : ℕ) : ℝ) ≤ _
    rw [if_neg hp]
    change ((buildTime [n,U,s,factors.prod]+extra n s factors.prod+oracleLightTranslatedCountFinishTime
      (walshNativeBlockCount n s*(n*n)) (2*dim+1) (Nat.size s)+80 : ℕ) : ℝ) ≤ _
    push_cast
    simpa only [add_mul,Finset.sum_add_distrib,add_assoc] using add_le_add hB' hFinish'




/-- The extra work for publishing the workspace, clearing the high
slab, forwarding the layout, and forming the scaled divisor. -/
noncomputable def oracleLightPhysicalWorkspaceOverheadTime (n s p : ℕ) : ℕ :=
  let M := Nat.clog 4 (s*p)
  let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
  fillTime (walshNativeBlockCount n s*(n*n)*(2*dim+1))+selectorPositivePowerTime dim+206

theorem oracleLightPhysicalWorkspaceOverheadTime_le (n s p : ℕ) (hn : 0 < n) (hs : 0 < s) :
    let M := Nat.clog 4 (s*p)
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    oracleLightPhysicalWorkspaceOverheadTime n s p ≤
      oracleLightTranslatedCountFinishTime (walshNativeBlockCount n s*(n*n))
        (2*dim+1) (Nat.size s)+80 := by
  intro M dim
  let requests := walshNativeBlockCount n s*(n*n)
  have hBlocks : 0 < walshNativeBlockCount n s := by
    change 0 < (n+s-1)/s
    exact Nat.div_pos (by omega) hs
  have hReq : 0 < requests := by dsimp [requests]; positivity
  have hDim : 24*dim ≤ requests*(24*dim) := Nat.le_mul_of_pos_left _ hReq
  have hConst : 175 ≤ requests*175 := Nat.le_mul_of_pos_left _ hReq
  change fillTime (requests*(2*dim+1))+selectorPositivePowerTime dim+206 ≤
    oracleLightTranslatedCountFinishTime requests (2*dim+1) (Nat.size s)+80
  unfold oracleLightTranslatedCountFinishTime selectorTranslatedRunSumTime fillTime selectorPositivePowerTime
  nlinarith only [hDim,hConst,Nat.zero_le (requests*exactQuotientTime (Nat.size s)),
    Nat.zero_le (requests*dim),Nat.zero_le requests]

/-- Charge the actual zero-initializing scratch setup and scaled
descriptor publication before the signed count finish. -/
theorem oracleLightPhysicalScratchPipeline_charge {slabTime : List ℕ → ℕ}
    (hSlabs : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    OracleLightScheduledCharge (oracleLightNonunitFuel (oracleLightPhysicalCollapsedClock (fun pars =>
      oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+
        slabTime pars+oracleLightPhysicalWorkspaceOverheadTime
          (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)))) 0 :=
  oracleLightPhysicalCollapsedClock_charge_withExtra (oracleLightPhysicalResultSetup_charge hSlabs)
    oracleLightPhysicalWorkspaceOverheadTime_le






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Entries reused by the physical workspace and the final normalizer. -/
structure OracleLightPhysicalWorkspaceEntries where
  log : ℕ
  delta : ℕ
  blockCount : ℕ
  bits : ℕ
  powers : ℕ
  fill : ℕ
  quotient : ℕ
  slabs : ℕ

def oracleLightPhysicalWorkspaceProcedures (base : ℕ) (e : OracleLightPhysicalWorkspaceEntries) : Program :=
  [oracleLightPhysicalResultSetupPublishBody e.log e.delta e.blockCount e.bits e.powers (base+5),
    oracleLightPhysicalResultScratchSetupBody base,
    oracleLightPhysicalWorkspaceZeroHighBody e.fill,
    oracleLightPhysicalScratchSetupZeroBody (base+1) (base+2),
    oracleLightPhysicalWorkspaceProducerBody (base+3) e.slabs]

/-- Install the workspace producer before the existing collapse/finalizer
routines. The shared descriptor writer is the first finalizer entry. -/
def oracleLightPhysicalWorkspaceProgram (core : Program) (e : OracleLightPhysicalWorkspaceEntries) : Program :=
  oracleLightPhysicalCollapsedProgram (core ++ oracleLightPhysicalWorkspaceProcedures core.length e)
    (core.length+4) e.quotient




noncomputable def oracleLightPhysicalWorkspaceBuildTime (slabTime : List ℕ → ℕ) (pars : List ℕ) : ℕ :=
  oracleLightPhysicalResultSetupTime (pars[0]?.getD 0) (pars[2]?.getD 0) (pars[3]?.getD 0)+
    slabTime pars+oracleLightPhysicalWorkspaceOverheadTime
      (pars[0]?.getD 0) (pars[2]?.getD 1) (pars[3]?.getD 0)

/-- The slab stage fills the prepared workspace and publishes its final
descriptor. Its clock may include the shared-LCM work, but the scaled
descriptor publication is reserved separately. -/
def OracleLightPhysicalWorkspaceStage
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
  ∀ mem live, Seg mem desc fields → oracleLightDenseSpan live desc 8 →
    Seg mem (base+width) (List.replicate width 0) → oracleLightDenseSpan live (base+width : ℕ) width →
    Seg mem powers (powList 2 (Nat.size x.s)) → oracleLightDenseSpan live powers (Nat.size x.s) →
    Kept source mem base →
    OracleLightPhysicalCollapsedProducesFrom x hp hn lim P d fr
      (fuel+selectorPositivePowerTime dim+75) slabBody source live Region args mem

/-- The supplied slab requirement is relative to the published free
cursor. Reserve the physical workspace before it and two call levels above it. -/
def oracleLightPhysicalWorkspaceNeed (slabNeed : List ℕ → Need) (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let slab := slabNeed pars
  { word := max slab.word ((2*n)^132)
    cells := 28*(n+1)^4+slab.cells
    depth := max 6 (slab.depth+2) }

theorem oracleLightPhysicalWorkspaceNeed_poly {slabNeed : List ℕ → Need}
    (hSlab : PolyNeedN slabNeed) : PolyNeedN (oracleLightPhysicalWorkspaceNeed slabNeed) := by
  obtain ⟨c,k,hSlab⟩ := hSlab
  let C := max c 132
  let K := max k 132
  refine ⟨C+1,K,fun pars => ?_⟩
  let n := pars[0]?.getD 0
  let Q := (pars.map (·+1)).prod
  let B := polyBound C K pars
  have hN : n+1 ≤ Q := oracleParam_le_prod pars 0
  have hSlab' : polyBound c k pars ≤ B :=
    polyBound_mono (le_max_left c 132) (le_max_left k 132) pars
  have hWord : (2*n)^132 ≤ B := calc
    _ ≤ (2*Q)^132 := Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (by omega)) _
    _ = polyBound 132 132 pars := by rw [mul_pow]; rfl
    _ ≤ _ := polyBound_mono (le_max_right c 132) (le_max_right k 132) pars
  have hSpace : 28*(n+1)^4 ≤ B := calc
    _ ≤ 2^5*Q^4 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hN _)
    _ = polyBound 5 4 pars := rfl
    _ ≤ _ := polyBound_mono ((by decide : 5 ≤ 132).trans (le_max_right c 132))
      ((by decide : 4 ≤ 132).trans (le_max_right k 132)) pars
  have hB : 6 ≤ B := calc
    _ ≤ polyBound 3 0 pars := by simp [polyBound]
    _ ≤ _ := polyBound_mono ((by decide : 3 ≤ 132).trans (le_max_right c 132)) (Nat.zero_le _) pars
  have hDouble : polyBound (C+1) K pars = 2*B := by
    rw [Nat.add_comm C 1,← polyBound_mul]
    rfl
  obtain ⟨hW,hS,hD⟩ := hSlab pars
  change max (slabNeed pars).word ((2*n)^132) ≤ _ ∧
    28*(n+1)^4+(slabNeed pars).cells ≤ _ ∧ max 6 ((slabNeed pars).depth+2) ≤ _
  rw [hDouble]
  have hWD := hW.trans hSlab'
  have hSD := hS.trans hSlab'
  have hDD := hD.trans hSlab'
  exact ⟨max_le (by omega) (by omega),by omega,max_le (by omega) (by omega)⟩

theorem oracleLightPhysicalWorkspaceNeed_depth (slabNeed : List ℕ → Need) (pars : List ℕ) :
    6 ≤ (oracleLightPhysicalWorkspaceNeed slabNeed pars).depth := le_max_left _ _

theorem oracleLightPhysicalWorkspaceNeed_word {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst}
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    (2*x.n : ℤ)^132 ≤ lim.word := by
  have h : (((2*x.n)^132 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right _ _)).trans hNeed.word
  exact_mod_cast h

theorem oracleLightPhysicalWorkspaceNeed_cells {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst}
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    fr+28*(x.n+1)^4 ≤ lim.space := by
  have h := hNeed.cells
  change fr+(28*(x.n+1)^4+(slabNeed (foldedScratchOracleTask.pars x)).cells) ≤ lim.space at h
  omega

/-- Transfer the slab's requirements to its actual free cursor and
callee depth. This accounts for the workspace exactly once. -/
theorem oracleLightPhysicalWorkspaceNeed_stage {slabNeed : List ℕ → Need}
    {lim : Limits} {d fr : ℕ} {x : OracleInst} (hp : 0 < x.p)
    (hsn : x.s ≤ x.n)
    (hMiddle : 3*(oracleUnitPackedLayout x 0 hp).middleBits ≤ Nat.log 2 x.n+1)
    (hNeed : (oracleLightPhysicalWorkspaceNeed slabNeed (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let dim := M+(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)
    let free := fr+x.n^3+2*(x.len*(2*dim+1))+Nat.size x.s+8
    (slabNeed (foldedScratchOracleTask.pars x)).Ok lim free (d+2) := by
  intro M dim free
  let slab := slabNeed (foldedScratchOracleTask.pars x)
  have hFree : free ≤ fr+28*(x.n+1)^4 :=
    oracleLightPhysicalScratchWorkspace_fits x hp (lim := { lim with space := fr+28*(x.n+1)^4 })
      hsn hMiddle le_rfl
  have hCells := hNeed.cells
  change fr+(28*(x.n+1)^4+slab.cells) ≤ lim.space at hCells
  have hDepth := hNeed.depth
  change d+max 6 (slab.depth+2) ≤ lim.depth at hDepth
  change slab.Ok lim free (d+2)
  refine ⟨(Int.ofNat_le.mpr (le_max_left _ _)).trans hNeed.word,by omega,hNeed.space,?_⟩
  have h := le_max_right 6 (slab.depth+2)
  omega



/-- The linked scratch program, with a verified slab stage and its
charged clock, yields the fixed unconditional APSP endpoint. -/
theorem fullFoldAPSP_of_physicalWorkspaceProgram
    {core : Program} {e : OracleLightPhysicalWorkspaceEntries} {cutoff : ℕ}
    {slabTime : List ℕ → ℕ} {slabNeed : List ℕ → Need}
    (hSolve : SolvesN (foldedScratchOracleTaskWhen (fun x =>
      ((x.p ≤ x.n ∧ ¬ Even x.p) ∧ 1 < x.p) ∧ oracleLightPhysicalTrialFits cutoff x.n x.s x.p))
      (oracleLightPhysicalWorkspaceProgram core e) (core.length+10)
      (oracleLightPhysicalCollapsedClock (oracleLightPhysicalWorkspaceBuildTime slabTime))
      (oracleLightPhysicalWorkspaceNeed slabNeed))
    (hNeed : PolyNeedN slabNeed)
    (hSlabCharge : OracleLightScheduledCharge (oracleLightNonunitFuel slabTime) 0) :
    EndStatement.APSP.SolvedInTime fullFoldAPSPExponent :=
  fullFoldAPSP_of_physicalGuardProgram hSolve (oracleLightPhysicalWorkspaceNeed_poly hNeed) (oracleLightPhysicalScratchPipeline_charge hSlabCharge)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2



/-- The endpoint launcher reads only its live twelve-word argument record
before handing the decoded state to the cyclic contraction. -/
theorem oracleLightSelectorLowEndpointLoad_initialized_post
    {lim : Limits} {P : Program} {d t pRun : ℕ} {worker : Stmt}
    {a b : State} {ready : Set ℤ}
    (post : (ℕ → ℤ) → Prop)
    (he : P[pRun]? = some worker)
    (h : Exec lim P d (selectorLowEndpointLoadBody pRun) a b t)
    (hRecord : oracleLightDenseSpan ready (a.loc 0+12*a.loc 1) 12)
    (hRun : ∀ {out : State} {fuel : ℕ},
      let args := (List.range 12).map fun i => a.mem ((a.loc 0+12*a.loc 1+(i : ℕ)).toNat)
      Exec lim P (d+1) worker ⟨frame args,a.mem⟩ out fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame args,a.mem⟩ out fuel ready final ∧ post out.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointLoadBody pRun)
      a b t ready final ∧ post b.mem := by
  unfold selectorLowEndpointLoadBody at h ⊢
  let args := (List.range 12).map fun i => M (v 2 +' k i)
  change Exec lim P d (.set 2 (v 0 +' k 12 *' v 1) ;; .call pRun args 0) a b t at h
  cases h with | seq hSet hCall =>
  cases hSet with | set hSafeSet =>
  cases hCall with | call hSafe hGet hDepth hExec =>
  rw [he,Option.some.injEq] at hGet
  cases hGet
  have hActual : args.map (fun e => e.val
      {a with loc := Function.update a.loc 2 ((v 0 +' k 12 *' v 1).val a)}) =
      (List.range 12).map (fun i => a.mem ((a.loc 0+12*a.loc 1+(i : ℕ)).toNat)) := by
    simp [args,List.map_map,Expr.val,Op.eval,Function.comp_def]
  obtain ⟨final,hTrack,hPost⟩ := hRun (by simpa only [hActual] using hExec)
  refine ⟨final,.seq (.set hSafeSet (by trivial)) (.call hSafe ?_ he hDepth ?_),hPost⟩
  · intro e hin
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hin
    have hi' : (i : ℤ) < 12 := by exact_mod_cast List.mem_range.mp hi
    refine ⟨by trivial,?_⟩
    simpa [Expr.val,Op.eval] using hRecord i (by positivity) hi'
  · change OracleNativeInitializedExec lim P (d+1) worker ⟨frame (args.map _),a.mem⟩ _ _ ready final
    simpa only [hActual] using hTrack





/-- The endpoint record emitter uses register-only expressions. -/
theorem oracleLightSelectorLowEndpointRecord_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowEndpointRecordBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d selectorLowEndpointRecordBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 12 := by
  obtain ⟨final,hTrack,hSpan⟩ :=
    oracleLightArenaEmit_initialized (r := ready) h (by decide)
  change oracleLightDenseSpan final (a.loc 0+0) 12 at hSpan
  exact ⟨final,hTrack,by simpa using hSpan⟩

/-- The actual record producer initializes the complete argument table
consumed by the endpoint sweep. -/
theorem oracleLightSelectorLowEndpointRecords_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {ready : Set ℤ}
    (hr : P[pRow]? = some selectorLowEndpointRecordBody)
    (h : Exec lim P d (selectorLowEndpointRecordsBody pRow) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowEndpointRecordsBody pRow)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (12*a.loc 0) := by
  unfold selectorLowEndpointRecordsBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (u : State) := ∀ j ≠ 15, j ≠ 16 → u.loc j = a.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := a.loc 1) (width := 12) (count := a.loc 0)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro before after fuel live hLoc _ _ _ hLimit _ hCall
      cases hCall with | call hSafe hGet hDepth hRun =>
      rw [hr,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨next,hTrack,hSpan⟩ := oracleLightSelectorLowEndpointRecord_initialized (ready := live) hRun
      refine ⟨next,.call hSafe ?_ hr hDepth hTrack,?_,?_,?_,?_⟩
      · intro e he
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
      · simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide) (by decide)] using hSpan
      · simp
      · simpa using hLimit
      · intro j hj hh
        simpa only [Function.update_of_ne hj,Function.update_of_ne hh] using hLoc j hj hh)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),hSpan⟩


/-- The read-only endpoint sweep keeps its coefficient and argument
tables live and unchanged while writing the request-major output slab. -/
theorem oracleLightSelectorLowGlobalReadout_readOnly_initialized
    {lim : Limits} {P : Program} {d t pRead : ℕ} {worker : Stmt}
    {σ out : State} {ready : Set ℤ}
    (he : P[pRead]? = some worker)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pRead) σ out t)
    (keep : Set ℕ)
    (hApart : ∀ i : ℤ, 0 ≤ i → i < σ.loc 0 → (σ.loc 2+i).toNat ∉ keep)
    (hRead : ∀ {a b : State} {fuel : ℕ} {live : Set ℤ}, ready ⊆ live →
      0 ≤ a.loc 3 → a.loc 3 < σ.loc 0 → a.loc 1 = σ.loc 1 →
      (∀ j ∈ keep, a.mem j = σ.mem j) →
      Exec lim P (d+1) worker ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel →
      ∃ final, OracleNativeInitializedExec lim P (d+1) worker
        ⟨frame [a.loc 1,a.loc 3],a.mem⟩ b fuel live final ∧ b.mem = a.mem) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pRead)
      σ out t ready final ∧ oracleLightDenseSpan final (σ.loc 2) (σ.loc 0) ∧
      ∀ j ∈ keep, out.mem j = σ.mem j := by
  unfold selectorLowGlobalReadoutBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := (∀ j ≠ 3, j ≠ 4 → a.loc j = σ.loc j) ∧
    ∀ j ∈ keep, a.mem j = σ.mem j
  obtain ⟨final,hTracked,hSpan,hFinal⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := σ.loc 2) (width := 1) (count := σ.loc 0)
    inv hLoop rfl (by decide)
    ⟨by intro j hj _; simp [Function.update_of_ne hj], by intros; rfl⟩ Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hInv hSub hi hI hLimit _ hRun
      have hLoc := hInv.1
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hSafe hGet hDepth hSubRun =>
      rw [he,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨readied,hTrack,hMem⟩ := hRead (a := a) hSub hi hI (hLoc 1 (by decide) (by decide))
        hInv.2 (by simpa [Expr.val] using hSubRun)
      cases hStore with | store hAddrSafe hValSafe hAddr =>
      have hCall' := OracleNativeInitializedExec.call (r := live) (r' := readied) (x := 4) hSafe (by
        intro e he'
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he'
          rcases he' with rfl|rfl <;> rfl) _ _) he hDepth
        (by simpa [Expr.val] using hTrack)
      refine ⟨_,.seq hCall' (.store hAddrSafe hValSafe hAddr (by constructor <;> trivial) trivial),?_,?_,?_,?_⟩
      · intro i hi' hlt
        have : i = 0 := by omega
        subst i
        simp [Expr.val,Op.eval,Function.update_of_ne,hLoc 2 (by decide) (by decide)]
      · simp
      · simpa [Function.update_of_ne] using hLimit
      · refine ⟨?_,?_⟩
        · intro j hj hr
          simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr
        · intro j hj
          have hSep : j ≠ (σ.loc 2+a.loc 3).toNat := by
            intro heq
            exact hApart _ hi hI (heq ▸ hj)
          simp [Expr.val,Op.eval,hLoc 2 (by decide) (by decide),Function.update_of_ne hSep,hMem,hInv.2 j hj])
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),
    by simpa only [one_mul] using hSpan,hFinal.2⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem lowReadOnlyLoop_initialized
    {lim : Limits} {P : Program} {d t idx limit : ℕ} {work : Stmt}
    {a b : State} {ready : Set ℤ} {count : ℤ}
    (inv : State → Prop) (h : Exec lim P d (oracleLightDenseCountedLoop idx limit work) a b t)
    (hInv : inv a) (hIdx : 0 ≤ a.loc idx) (hLimit : a.loc limit = count)
    (hStep : ∀ {before after : State} {fuel : ℕ}, inv before → 0 ≤ before.loc idx →
      before.loc idx < count → before.loc limit = count → Exec lim P d work before after fuel →
      OracleNativeInitializedExec lim P d work before after fuel ready ready ∧
      after.loc idx = before.loc idx ∧
      (Function.update after.loc idx (before.loc idx+1)) limit = count ∧
      inv {after with loc := Function.update after.loc idx (before.loc idx+1)}) :
    OracleNativeInitializedExec lim P d (oracleLightDenseCountedLoop idx limit work)
      a b t ready ready ∧ inv b := by
  generalize hc : oracleLightDenseCountedLoop idx limit work = code at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hc
    exact ⟨.whileFalse hs hf (by trivial),hInv⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs hf hRun _ _ ih =>
    cases hc
    cases hRun with | seq hWork hInc =>
    have hBound : before.loc idx < count := by simpa [Cond.Holds,Expr.val,hLimit] using hf
    obtain ⟨hTracked,hSame,hLimit',hNext⟩ := hStep hInv hIdx hBound hLimit hWork
    cases hInc with | set hSafe =>
    have hVal (s : State) (hEq : s.loc idx = before.loc idx) :
        (v idx +' k 1).val s = before.loc idx+1 := by simp [Expr.val,Op.eval,hEq]
    obtain ⟨hTail,hInvTail⟩ := ih (by simpa only [hVal _ hSame] using hNext)
      (by simp only [Function.update_self,hVal _ hSame]; omega)
      (by simpa only [hVal _ hSame] using hLimit') hStep rfl
    exact ⟨.whileTrue hs hf (by trivial) (.seq hTracked (.set hSafe (by trivial))) hTail,hInvTail⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hc

/-- Track both degree addresses in the original anti-diagonal dot product. -/
theorem oracleLightSelectorLowAntiDiagonalDot_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowAntiDiagonalDotBody a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1-i ∈ ready) :
    OracleNativeInitializedExec lim P d (selectorLowAntiDiagonalDotBody) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowAntiDiagonalDotBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 3, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 3 0) 4 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 4 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
    intro before after fuel hLoc0 hi hend hLimit hStep
    have hLoc := hLoc0.1
    cases hStep with | set hSafe =>
    refine ⟨.set hSafe ⟨trivial,⟨⟨by trivial,?_⟩,⟨by trivial,?_⟩⟩⟩,?_ ,?_ ,?_⟩
    · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hL _ hi hend
    · simpa [Expr.val,Op.eval,hLoc 1 (by decide)] using hR _ hi hend
    · simp
    · simpa using hLimit
    · refine ⟨?_,hLoc0.2⟩
      intro j hj
      simpa only [Function.update_of_ne (show j ≠ 3 by omega),Function.update_of_ne (show j ≠ 4 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- The scalar copy worker only reads the two active degree rows and their
residual weights. Every nested anti-diagonal stays within those spans. -/
theorem oracleLightSelectorLowMatchedScalarCopy_initialized
    {lim : Limits} {P : Program} {d t pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowMatchedScalarCopyBody pDot) a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : oracleLightDenseSpan ready (a.loc 1) (a.loc 2))
    (hW : oracleLightDenseSpan ready (a.loc 3) (a.loc 2)) :
    OracleNativeInitializedExec lim P d (selectorLowMatchedScalarCopyBody pDot) a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowMatchedScalarCopyBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 4, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 4 0) 5 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
    intro before after fuel hLoc0 hi hend hLimit hStep
    have hLoc := hLoc0.1
    cases hStep with | seq hCall hSet =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hd,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨hTrack,hMem⟩ := oracleLightSelectorLowAntiDiagonalDot_initialized (ready := ready) hRun (by
      intro i hi' hj
      simp [frame,Expr.val,Op.eval] at hj
      simpa [frame,Expr.val,hLoc 0 (by decide)] using hL i hi' (by omega)) (by
      intro i hi' hj
      simp [frame,Expr.val,Op.eval] at hj
      have hCell := hR (before.loc 5-i) (by omega) (by omega)
      simpa [frame,Expr.val,Op.eval,hLoc 1 (by decide),Int.add_sub_assoc] using hCell)
    cases hSet with | set hSafeSet =>
    refine ⟨.seq (.call hSafe ?_ hd hDepth hTrack) (.set hSafeSet ?_),?_,?_,?_⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · refine ⟨trivial,⟨⟨by trivial,?_⟩,trivial⟩⟩
      simpa [Expr.val,Op.eval,hLoc 3 (by decide)] using hW _ hi hend
    · simp
    · simpa using hLimit
    · refine ⟨?_,hMem.trans hLoc0.2⟩
      intro j hj
      simpa only [Function.update_of_ne (show j ≠ 4 by omega),Function.update_of_ne (show j ≠ 5 by omega),
        Function.update_of_ne (show j ≠ 6 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- At modulus one the restored bank already has the scalar batch's
layout. This contraction reads the live channel cards, both coefficient
rows, and residual weights without changing the heap. -/
theorem oracleLightSelectorLowMatchedScalarBatch_initialized
    {lim : Limits} {P : Program} {d t pCopy pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowMatchedScalarBatchBody pCopy) a b t)
    (card : ℤ → ℤ)
    (hCards : oracleLightDenseSpan ready (a.loc 4) (a.loc 2))
    (hCard : ∀ j, 0 ≤ j → j < a.loc 2 → a.mem (a.loc 4+j).toNat = card j)
    (hRows : ∀ j, 0 ≤ j → j < a.loc 2 →
      oracleLightDenseSpan ready (a.loc 0+2*j*a.loc 1) (a.loc 1-card j) ∧
      oracleLightDenseSpan ready (a.loc 0+2*j*a.loc 1+a.loc 3) (a.loc 1-card j) ∧
      oracleLightDenseSpan ready (a.loc 5+card j) (a.loc 1-card j)) :
    OracleNativeInitializedExec lim P d (selectorLowMatchedScalarBatchBody pCopy)
      a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowMatchedScalarBatchBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  let inv (u : State) := (∀ j < 6, u.loc j = a.loc j) ∧ u.mem = a.mem
  have hStart : inv ⟨Function.update (Function.update a.loc 6 0) 7 0,a.mem⟩ := by
    refine ⟨?_,rfl⟩
    intro j hj
    simp [Function.update_of_ne (show j ≠ 6 by omega),Function.update_of_ne (show j ≠ 7 by omega)]
  obtain ⟨hLoopTrack,hLast⟩ := lowReadOnlyLoop_initialized (ready := ready) inv hLoop
    (count := a.loc 2) hStart (by simp [Expr.val]) (by simp) (by
      intro before after fuel hInv hi hend hLimit hStep
      have hLoc (j : ℕ) (hj : j < 6) := hInv.1 j hj
      have hCell := hCard _ hi hend
      obtain ⟨hL,hR,hW⟩ := hRows _ hi hend
      cases hStep with | seq hAddr hTail =>
      cases hTail with | seq hSize hTail =>
      cases hTail with | seq hCall hAcc =>
      cases hAddr with | set hAddr =>
      cases hSize with | set hSize =>
      cases hCall with | call hSafe hGet hDepth hRun =>
      rw [hc,Option.some.injEq] at hGet
      cases hGet
      have hVal : before.mem (before.loc 4+before.loc 7).toNat = card (before.loc 7) := by
        simpa only [hInv.2,hLoc 4 (by decide)] using hCell
      obtain ⟨hTrack,hMemory⟩ := oracleLightSelectorLowMatchedScalarCopy_initialized hd hRun
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 0 (by decide),hLoc 1 (by decide)] using hL)
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 0 (by decide),hLoc 1 (by decide),hLoc 3 (by decide)] using hR)
        (by simpa [frame,Expr.val,Op.eval,hVal,hLoc 1 (by decide),hLoc 5 (by decide)] using hW)
      cases hAcc with | set hSafeAcc =>
      refine ⟨.seq (.set hAddr (by trivial)) (.seq (.set hSize ?_)
        (.seq (.call hSafe ?_ hc hDepth hTrack) (.set hSafeAcc (by trivial)))),?_,?_,?_⟩
      · refine ⟨by trivial,?_⟩
        simpa [Expr.val,Op.eval,hLoc 4 (by decide)] using hCards _ hi hend
      · intro x hx
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
          rcases hx with rfl|rfl|rfl|rfl <;> rfl) _ _
      · simp
      · simpa using hLimit
      · refine ⟨?_,hMemory.trans hInv.2⟩
        intro j hj
        simpa only [Function.update_of_ne (show j ≠ 6 by omega),Function.update_of_ne (show j ≠ 7 by omega),
          Function.update_of_ne (show j ≠ 8 by omega),Function.update_of_ne (show j ≠ 9 by omega),
          Function.update_of_ne (show j ≠ 10 by omega)] using hLoc j hj)
  exact ⟨.seq (.set hZero trivial) (.seq (.seq (.set hIndex trivial) hLoopTrack) (.set hReturn trivial)),hLast.2⟩

/-- Consume the established twelve-word endpoint ABI. At modulus one its
restored source pointer directly addresses the scalar contraction rows. -/
def selectorLowFullFoldScalarEndpointBody (pBatch : ℕ) : Stmt :=
  .call pBatch [v 2,v 7,v 0,v 7,v 9,v 10] 0

theorem selectorLowFullFoldScalarEndpoint_meets
    {lim : Limits} {P : Program} {d entry pBatch copies width sizes weights src ctx span lengths
      rows block jobs q tick : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hDepth : d < lim.depth)
    (hArgs : ∀ x ∈ [src,width,copies,sizes,weights], (x : ℤ) ≤ lim.word)
    (hRun : Meets lim P pBatch (d+1) [src,width,copies,width,sizes,weights] μ tick post) :
    Meets lim P entry d [copies,ctx,src,span,lengths,rows,block,width,jobs,sizes,weights,q]
      μ (tick+10) post := by
  have hSrc := hArgs src (by simp)
  have hWidth := hArgs width (by simp)
  have hCopies := hArgs copies (by simp)
  have hSize := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  apply Meets.of_body he
  exact Ends.callTo hRun (fun _ _ h => h) (by light_side) hDepth (by light_time)

theorem oracleLightSelectorLowFullFoldScalarEndpoint_initialized
    {lim : Limits} {P : Program} {d t pBatch pCopy pDot : ℕ} {a b : State} {ready : Set ℤ}
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowFullFoldScalarEndpointBody pBatch) a b t)
    (card : ℤ → ℤ)
    (hCards : oracleLightDenseSpan ready (a.loc 9) (a.loc 0))
    (hCard : ∀ j, 0 ≤ j → j < a.loc 0 → a.mem (a.loc 9+j).toNat = card j)
    (hRows : ∀ j, 0 ≤ j → j < a.loc 0 →
      oracleLightDenseSpan ready (a.loc 2+2*j*a.loc 7) (a.loc 7-card j) ∧
      oracleLightDenseSpan ready (a.loc 2+2*j*a.loc 7+a.loc 7) (a.loc 7-card j) ∧
      oracleLightDenseSpan ready (a.loc 10+card j) (a.loc 7-card j)) :
    OracleNativeInitializedExec lim P d (selectorLowFullFoldScalarEndpointBody pBatch)
      a b t ready ready ∧ b.mem = a.mem := by
  unfold selectorLowFullFoldScalarEndpointBody at h ⊢
  cases h with | call hSafe hGet hDepth hRun =>
  rw [hb,Option.some.injEq] at hGet
  cases hGet
  obtain ⟨hTrack,hMem⟩ := oracleLightSelectorLowMatchedScalarBatch_initialized hc hd hRun card
    (by simpa [frame,Expr.val] using hCards)
    (by simpa [frame,Expr.val] using hCard)
    (by simpa [frame,Expr.val] using hRows)
  refine ⟨.call hSafe ?_ hb hDepth hTrack,hMem⟩
  intro e he
  exact oracleNativeRegisterExpr_reads (by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators




/-- At modulus one the native scalar batch can contract the restored
bank in place. It reuses the shared channel-card and weight tables. -/
theorem selectorLowFullFoldBank_scalarBatch_meets
    {lim : Limits} {P : Program} {entry pCopy pDot d M k endpoints copies shiftsL shiftsR src sizes weights : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (e : Fin endpoints) (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let width := selectorLowFullFoldCutoff M
    let rows := src+e.val*(copies*(2*width))
    rows+2*copies*width ≤ lim.space → sizes+copies ≤ lim.space → weights+width ≤ lim.space →
    (∀ c : Fin copies, card c.val = (rank.symm c).1.val.card) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    (∀ i < width, μ (weights+i) = lowRunResidualWeight (Fintype.card (LowRunSite M)) i width) →
    (∀ (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ j < copies, ∀ i < width-card j,
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧ |μ (weights+card j+i)| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    Meets lim P entry d [rows,width,copies,width,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies width) (fun ret out =>
        ret = (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width) ∧ out = μ) := by
  intro width rows hRows hSizes hWeights hCard hCardMem hWeightsMem hBank hRead hD hC hBatch
  have hWidth : width ≤ Fintype.card (LowRunSite M) := by
    simpa [LowRunSite,Fintype.card_sum,two_mul] using (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hCardLt (j : ℕ) (hj : j < copies) : card j < width :=
    hCard ⟨j,hj⟩ ▸ (Finset.mem_filter.mp (rank.symm ⟨j,hj⟩).1.property).2
  refine (selectorLowMatchedScalarBatch_uniform_meets card B W he hCopy hDot hDepth hSpace hRows
    hSizes hWeights (fun j hj => ⟨hCardLt j hj,hCardMem j hj⟩) hB hW hBW hWW hRead hD hC hBatch).mono le_rfl ?_
  intro ret out hPost
  refine ⟨hPost.1.trans (selectorLowMatchedScalarBatch_numerator_eq (factors e) hWidth rank card
    hCard hWeightsMem ?_),hPost.2⟩
  intro w side i hi
  let degree : Fin width := ⟨i,lt_of_lt_of_le hi (Nat.sub_le ..)⟩
  have hLt : degree.val < width-card (rank w).val := by
    rw [hCard,Equiv.symm_apply_apply]
    exact hi
  have hVal := hBank (rank w) side degree hLt
  simp only [Equiv.symm_apply_apply] at hVal
  rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val] at hVal
  have hAddr : src+e.val*(copies*(2*(width*1)))+
        ((2*(rank w).val+(if side then (1 : Fin 2) else 0).val)*(width*1)+(0 : Fin 1).val+1*degree.val) =
      selectorLowScalarMatchedRow rows width (rank w).val side+i := by
    cases side <;> simp [selectorLowScalarMatchedRow,rows,degree] <;> ring
  rw [← hAddr]
  simpa only [Nat.add_assoc] using hVal

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators

/-- For modulus one the actual record loader passes each restored endpoint
slice directly to the read-only contraction. Its output block is in the
original ordinal order used by the scheduler. -/
theorem oracleLightFullFoldScalarReadout_meets
    {lim : Limits} {P : Program}
    {entry pLoad pRun pBatch pCopy pDot d M k endpoints copies shiftsL shiftsR src table sizes weights dst : ℕ}
    {μ : ℕ → ℤ} (hM : 0 < M)
    (rank : (↥(lowRunChannels M (selectorLowFullFoldCutoff M))) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+4 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let width := selectorLowFullFoldCutoff M
    let chunk := copies*(2*width)
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    src+endpoints*chunk ≤ lim.space → sizes+copies ≤ lim.space → weights+width ≤ lim.space →
    (copies : ℤ) ≤ lim.word →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (∀ e < endpoints, Seg μ (table+12*e) (words e)) →
    (∀ c : Fin copies, card c.val = (rank.symm c).1.val.card) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    (∀ i < width, μ (weights+i) = lowRunResidualWeight (Fintype.card (LowRunSite M)) i width) →
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ (e : Fin endpoints), ∀ j < copies, ∀ i < width-card j,
      let rows := src+e.val*chunk
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧ |μ (weights+card j+i)| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    Meets lim P entry d [endpoints,table,dst] μ
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)
      (fun _ out => (∀ e : Fin endpoints, out (dst+e.val) = value e) ∧
        SameOutside μ out dst endpoints) := by
  intro width chunk value words hDst hTable hSrc hSizes hWeights hCopies hSepT hSepB hSepC hSepW
    hValue hRecords hRankCard hCard hWeightsData hBank hRead hDotWord hCopyWord hBatchWord
  let val (e : ℕ) := if h : e < endpoints then value ⟨e,h⟩ else 0
  let ready (mem : ℕ → ℤ) := SameOutside μ mem dst endpoints
  have keep {mem : ℕ → ℤ} (hm : ready mem) {base count i : ℕ}
      (hSep : Apart dst endpoints base count) (hi : i < count) :
      mem (base+i) = μ (base+i) :=
    hm _ (by unfold Apart at hSep; unfold Outside; omega)
  have hStore : ∀ mem, ready mem → ∀ e < endpoints,
      ready (Function.update mem (dst+e) (val e)) := by
    intro mem hm e he' j hj
    rw [Function.update_of_ne (show j ≠ dst+e by unfold Outside at hj; omega)]
    exact hm j hj
  refine (selectorLowGlobalReadout_records_meets val words ready he hl (by omega) hDst hTable hSpace
    (fun e h => by simpa [val,h] using hValue ⟨e,h⟩) (fun _ _ => rfl) hStore
    (by intros; rfl) ?_ ?_).mono (by
      rw [show selectorLowMatchedScalarBatchTime copies width+10+150 =
        selectorLowMatchedScalarBatchTime copies width+160 by omega]) ?_
  · intro mem hm e h
    apply (hRecords e h).congr
    intro i hi
    change i < 12 at hi
    simpa [Nat.add_assoc] using keep hm hSepT (show 12*e+i < 12*endpoints by omega)
  · intro n hn mem hm
    let e : Fin endpoints := ⟨n,hn⟩
    let rows := src+e.val*chunk
    have hSub : e.val*chunk+chunk ≤ endpoints*chunk := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt e.isLt)
    have hRowBound : rows+2*copies*width ≤ lim.space := by
      have hChunk : 2*copies*width = chunk := by dsimp [chunk]; ring
      dsimp only [rows]
      omega
    have hReadKeep (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j) (side : Bool) :
        mem (selectorLowScalarMatchedRow rows width j side+i) =
        μ (selectorLowScalarMatchedRow rows width j side+i) := by
      have hM := Nat.mul_le_mul_right width (show 2*j+2 ≤ 2*copies by omega)
      rw [Nat.add_mul] at hM
      have hLocal : 2*j*width+(if side then width else 0)+i < chunk := by
        have hi' : i < width := lt_of_lt_of_le hi (Nat.sub_le ..)
        have hEq : 2*copies*width = chunk := by dsimp [chunk]; ring
        cases side <;> simp <;> omega
      simpa [selectorLowScalarMatchedRow,rows,Nat.add_assoc] using
        keep hm hSepB (show e.val*chunk+(2*j*width+(if side then width else 0)+i) <
          endpoints*chunk by omega)
    have hG (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j) :
        mem (weights+card j+i) = μ (weights+card j+i) := by
      simpa [Nat.add_assoc] using keep hm hSepW (show card j+i < width by omega)
    have hBankKeep (c : Fin copies) (side : Bool) (i : Fin width) :
        mem (src+(selectorLowGlobalSourceRank endpoints copies width 1
          (e,c,if side then 1 else 0,i,0)).val) =
        μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
          (e,c,if side then 1 else 0,i,0)).val) := by
      apply keep hm hSepB
      simpa [chunk,Nat.mul_one,Nat.mul_assoc] using
        (selectorLowGlobalSourceRank endpoints copies width 1 (e,c,if side then 1 else 0,i,0)).isLt
    have hInner := selectorLowFullFoldBank_scalarBatch_meets (μ := mem) hM rank factors e card B W
      hb hc hd (by omega : (d+3)+1 < lim.depth) hSpace hB hW hBW hWW
      hRowBound hSizes hWeights hRankCard
      (fun j hj => (keep hm hSepC hj).trans (hCard j hj))
      (fun i hi => (keep hm hSepW hi).trans (hWeightsData i hi))
      (fun c side i hi => (hBankKeep c side i).trans (hBank e c side i hi))
      (fun j hj i hi => by rw [hReadKeep j hj i hi false,hReadKeep j hj i hi true,hG j hj i hi]; exact hRead e j hj i hi)
      hDotWord hCopyWord hBatchWord
    have hWidth : (width : ℤ) ≤ lim.word := by omega
    have hArgs : ∀ x ∈ [rows,width,copies,sizes,weights], (x : ℤ) ≤ lim.word := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl <;> omega
    simp only [words,selectorLowEndpointRecordWords]
    rw [Nat.mul_comm chunk n]
    apply selectorLowFullFoldScalarEndpoint_meets hr (by omega) hArgs
    refine hInner.mono le_rfl ?_
    intro ret out hPost
    exact ⟨by simpa [val,hn,e] using hPost.1,hPost.2 ▸ hm,
      fun j _ => congrFun hPost.2 (dst+j)⟩
  · intro _ out hOut
    exact ⟨fun e => by simpa [val,e.isLt] using hOut.2 e.val e.isLt,hOut.1⟩

/-- The output sweep consumes only its verified input tables. Store
addresses are disjoint from every live coefficient, card, weight,
and endpoint-record cell. -/
theorem oracleLightFullFoldScalarReadout_initialized
    {lim : Limits} {P : Program}
    {pLoad pRun pBatch pCopy pDot d t endpoints copies width src table sizes weights dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (selectorLowGlobalReadoutBody pLoad) ⟨frame [endpoints,table,dst],μ⟩ out t)
    (card : ℕ → ℕ) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready table (12*endpoints : ℕ) →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ e < endpoints, Seg μ (table+12*e) (words e)) →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowGlobalReadoutBody pLoad)
      ⟨frame [endpoints,table,dst],μ⟩ out t ready final ∧ oracleLightDenseSpan final dst endpoints ∧
      SameOutside μ out.mem dst endpoints := by
  intro chunk words hSepT _ hSepC _ hLiveT hLiveB hLiveC hLiveW hRecords hCard
  let keep := {j : ℕ | Outside dst endpoints j}
  have hApart (i : ℤ) (hi : 0 ≤ i) (hEnd : i < (((frame [endpoints,table,dst]) 0))) :
      (((frame [endpoints,table,dst]) 2)+i).toNat ∉ keep := by
    change i < (endpoints : ℤ) at hEnd
    change ¬ Outside dst endpoints ((dst : ℤ)+i).toNat
    have hAddr : ((dst : ℤ)+i).toNat = dst+i.toNat := by omega
    have hEnd' : i.toNat < endpoints := by omega
    rw [hAddr]
    unfold Outside
    omega
  obtain ⟨final,hTrace,hSpan,hKeep⟩ :=
    oracleLightSelectorLowGlobalReadout_readOnly_initialized hl h keep hApart (by
      intro a b fuel live hSubset hi hEnd hCtx hKept hLoad
      have hCtx' : a.loc 1 = table := by simpa [frame] using hCtx
      have hEnd' : a.loc 3 < endpoints := by simpa [frame] using hEnd
      let e := (a.loc 3).toNat
      have hE : (e : ℤ) = a.loc 3 := Int.toNat_of_nonneg hi
      have he : e < endpoints := by omega
      let start : State := ⟨frame [a.loc 1,a.loc 3],a.mem⟩
      have hSeg : oracleLightDenseSpan live (start.loc 0+12*start.loc 1) 12 := by
        intro i hI hStop
        simpa [start,frame,hCtx',add_assoc,Nat.cast_mul] using
          hSubset (hLiveT (12*a.loc 3+i) (by omega) (by push_cast; omega))
      apply oracleLightSelectorLowEndpointLoad_initialized_post (fun mem => mem = a.mem) hr hLoad hSeg
      intro after ticks args hRun
      have hArgs : args = words e := by
        apply List.ext_getElem
        · simp [args,words,selectorLowEndpointRecordWords]
        · intro j hj hj'
          have hJ : j < 12 := by simpa [args] using hj
          have hAddr : ((a.loc 1+12*a.loc 3)+(j : ℤ)).toNat = table+12*e+j := by omega
          have hEndWord : 12*e+j < 12*endpoints := by omega
          have hOutside : table+12*e+j ∈ keep := by
            change Outside dst endpoints (table+12*e+j)
            unfold Outside
            unfold Apart at hSepT
            omega
          have hMem := hKept _ hOutside
          simpa [args,start,frame,hAddr] using hMem.trans ((hRecords e he).get hj')
      rw [hArgs] at hRun ⊢
      let rows := src+e*chunk
      let state : State := ⟨frame (words e),a.mem⟩
      have hLoc0 : state.loc 0 = copies := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc2 : state.loc 2 = rows := by
        simp [state,words,selectorLowEndpointRecordWords,frame,rows,mul_comm]
      have hLoc7 : state.loc 7 = width := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc9 : state.loc 9 = sizes := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hLoc10 : state.loc 10 = weights := by simp [state,words,selectorLowEndpointRecordWords,frame]
      have hRowBound : e*chunk+chunk ≤ endpoints*chunk := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt he)
      have hRowBound' : (e : ℤ)*chunk+chunk ≤ (endpoints : ℤ)*chunk := by exact_mod_cast hRowBound
      have hCard' (j : ℤ) (hj : 0 ≤ j) (hj' : j < copies) :
          a.mem ((sizes : ℤ)+j).toNat = (card j.toNat : ℤ) := by
        have hJ : j.toNat < copies := by omega
        have hAddr : ((sizes : ℤ)+j).toNat = sizes+j.toNat := by omega
        rw [hAddr]
        have hOutside : sizes+j.toNat ∈ keep := by
          change Outside dst endpoints (sizes+j.toNat)
          unfold Outside
          unfold Apart at hSepC
          omega
        exact (hKept _ hOutside).trans (hCard _ hJ)
      have hRows (j : ℤ) (hj : 0 ≤ j) (hj' : j < copies) :
          oracleLightDenseSpan live ((rows : ℤ)+2*j*width) (width-card j.toNat) ∧
          oracleLightDenseSpan live ((rows : ℤ)+2*j*width+width) (width-card j.toNat) ∧
          oracleLightDenseSpan live ((weights : ℤ)+card j.toNat) (width-card j.toNat) := by
        have hMul := mul_le_mul_of_nonneg_right (show 2*j+2 ≤ 2*(copies : ℤ) by omega)
          (by positivity : 0 ≤ (width : ℤ))
        rw [add_mul] at hMul
        have hChunk : (chunk : ℤ) = 2*(copies : ℤ)*width := by dsimp [chunk]; ring
        have hBase : 0 ≤ (e : ℤ)*chunk := by positivity
        have hLocal : 0 ≤ 2*j*(width : ℤ) := by positivity
        have hRow (offset : ℤ) (hOff : 0 ≤ offset) (hMax : offset ≤ width) :
            oracleLightDenseSpan live ((rows : ℤ)+2*j*width+offset) (width-card j.toNat) := by
          intro i hI hStop
          have hTotal : (e : ℤ)*chunk+(2*j*width+offset+i) < (endpoints : ℤ)*chunk := by omega
          have hCell := hSubset (hLiveB ((e : ℤ)*chunk+(2*j*width+offset+i))
            (by omega) (by exact_mod_cast hTotal))
          simpa [rows,Nat.cast_add,Nat.cast_mul,add_assoc] using hCell
        refine ⟨by simpa using hRow 0 (by decide) (by positivity),hRow width (by positivity) le_rfl,?_⟩
        intro i hI hStop
        have hCell := hSubset (hLiveW ((card j.toNat : ℤ)+i) (by positivity) (by omega))
        simpa only [add_assoc] using hCell
      obtain ⟨hWork,hMem⟩ := oracleLightSelectorLowFullFoldScalarEndpoint_initialized
        (a := state) hb hc hd hRun (fun j => card j.toNat)
        (by rw [hLoc9,hLoc0]; exact fun i hi hj => hSubset (hLiveC i hi hj))
        (by intro j hj hJ
            rw [hLoc9]
            exact hCard' j hj (hLoc0 ▸ hJ))
        (by simpa [hLoc2,hLoc7,hLoc10,hLoc0] using hRows)
      exact ⟨live,hWork,hMem⟩)
  exact ⟨final,hTrace,by simpa [frame] using hSpan,hKeep⟩


/-- Produce the scalar endpoint argument records with the existing native
record generator, then run the readout against the restored bank. -/
def oracleLightFullFoldScalarReadoutPrepareBody (pRecords pReadout : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,k 0,v 3,v 2 *' (k 2 *' v 4),v 4,k 0,k 0,k 0,v 4,k 0,v 5,v 6,k 1] 8 ;;
  .call pReadout [v 0,v 1,v 7] 0

theorem oracleLightFullFoldScalarReadoutPrepare_meets
    {lim : Limits} {P : Program}
    {entry pRecords pRow pReadout d endpoints table copies src width sizes weights dst tick : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout))
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hDepth : d+1 < lim.depth)
    (hTable : table+12*endpoints ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : 2 ≤ lim.word) (hTwice : 2*(width : ℤ) ≤ lim.word)
    (hLengths : copies*endpoints ≤ lim.space) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    src+chunk*endpoints ≤ lim.space →
    (∀ x ∈ [copies,src,chunk,width,sizes,weights,dst,1], (x : ℤ) ≤ lim.word) →
    (∀ mem, (∀ e < endpoints, Seg mem (table+12*e) (words e)) →
      SameOutside μ mem table (12*endpoints) →
      Meets lim P pReadout (d+1) [endpoints,table,dst] mem tick post) →
    Meets lim P entry d [endpoints,table,copies,src,width,sizes,weights,dst] μ
      (endpoints*(selectorLowEndpointRecordTime+100)+20+tick+90) post := by
  intro chunk words hBank hArgs hReadout
  have hZero : (0 : ℤ) ≤ lim.word := le_trans (by decide : (0 : ℤ) ≤ 1) (hArgs 1 (by simp))
  have hC := hArgs copies (by simp)
  have hDst := hArgs dst (by simp)
  have hSrc := hArgs src (by simp)
  have hWidth := hArgs width (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hChunk := hArgs chunk (by simp)
  have hCount : (endpoints : ℤ) ≤ lim.word := by omega
  have hT : (table : ℤ) ≤ lim.word := by omega
  have hChunk' : (copies : ℤ)*(2*width) ≤ lim.word := by
    simpa [chunk,Nat.cast_mul] using hChunk
  have hChunkNonneg : 0 ≤ (copies : ℤ)*(2*width) := by positivity
  have hProduce := selectorLowEndpointRecords_meets (μ := μ) (d := d+1)
    (copies := copies) (ctx := 0) (span := width) (lengths := 0) (rows := 0) (block := 0) (width := width)
    (jobs := 0) (sizes := sizes) (weights := weights) (q := 1)
    hRecords hRow (by omega) hTable hBank (by simpa using hLengths) hSpace
    (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact hZero | exact hC | exact hSrc | exact hChunk | exact hWidth |
          exact hSizes | exact hWeights | exact hArgs 1 (by simp))
  apply Meets.of_body he
  unfold oracleLightFullFoldScalarReadoutPrepareBody
  refine Ends.callToThen hProduce ?_ (by light_side [chunk,Nat.cast_mul]) (by omega) (by light_time)
  intro _ mem hPost
  exact Ends.callTo (hReadout mem hPost.1 hPost.2) (fun _ _ h => h) (by light_side) (by omega) (by light_time)


/-- The record writer's actual state supplies the authenticated records
used by the scalar reader. Its frame protects the shared channel cards,
and its initialized execution carries the existing bank and weight spans
into the reader. -/
theorem oracleLightFullFoldScalarReadoutPrepare_fromRecordContract_initialized
    {lim : Limits} {P : Program}
    {d t pRecords pRow pReadout pLoad pRun pBatch pCopy pDot
      endpoints table copies src width sizes weights dst recordTick : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hLow : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t)
    (card : ℕ → ℕ) :
    let chunk := copies*(2*width)
    let words (e : ℕ) := selectorLowEndpointRecordWords e copies 0 src chunk width 0 0 0 width 0 sizes weights 1
    (Meets lim P pRecords (d+1) [endpoints,table,copies,0,src,chunk,width,0,0,0,width,0,sizes,weights,1]
      μ recordTick (fun _ mem => (∀ e < endpoints, Seg mem (table+12*e) (words e)) ∧
        SameOutside μ mem table (12*endpoints))) →
    Apart table (12*endpoints) sizes copies →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints := by
  intro chunk words hSem hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  obtain ⟨body,hBody,record,recordFuel,hRecordExec,_,hExact⟩ := hSem
  rw [hRecords,Option.some.injEq] at hBody
  cases hBody
  unfold oracleLightFullFoldScalarReadoutPrepareBody at h ⊢
  cases h with | seq hFirst hLast =>
  cases hFirst with | call hSafeT hGetT hDepthT hExecT =>
  rw [hRecords,Option.some.injEq] at hGetT
  cases hGetT
  have hMatches := oracleNativeExec_unique hExecT
    (by simpa [frame,Expr.val,Op.eval,chunk,Nat.cast_mul] using hRecordExec)
  obtain ⟨live,hTrackT,hSpanT⟩ := oracleLightSelectorLowEndpointRecords_initialized
    (ready := ready) hRow hExecT
  have hSpanT' : oracleLightDenseSpan live table (12*endpoints : ℕ) := by
    simpa [frame,Expr.val,Nat.cast_mul] using hSpanT
  have hKeep := hTrackT.keeps
  cases hLast with | call hSafeL hGetL hDepthL hExecL =>
  rw [hLow,Option.some.injEq] at hGetL
  cases hGetL
  rcases hMatches with ⟨rfl,_⟩
  obtain ⟨final,hTrackL,hSpanL,_⟩ :=
    oracleLightFullFoldScalarReadout_initialized (width := width) (copies := copies)
      (src := src) (ready := live) hl hr hb hc hd
      (by simpa [frame,Expr.val,Function.update_of_ne] using hExecL) card
      hSepT hSepB hSepC hSepW hSpanT'
      (fun i hi hI => hKeep (hBank i hi hI))
      (fun i hi hI => hKeep (hSizes i hi hI))
      (fun i hi hI => hKeep (hWeights i hi hI))
      hExact.1 (fun i hi => (hExact.2 _ (by unfold Apart at hTC; unfold Outside; omega)).trans (hCard i hi))
  refine ⟨final,.seq (.call hSafeT ?_ hRecords hDepthT hTrackT) (.call hSafeL ?_ hLow hDepthL ?_),hSpanL⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · simpa [frame,Expr.val,Function.update_of_ne] using hTrackL

/-- Construct the endpoint records and contract the restored bank in the
same initialized trace, using the existing cardinal geometry for the
record writer. -/
theorem oracleLightFullFoldScalarReadoutPrepare_concrete_initialized
    {lim : Limits} {P : Program}
    {d t pRecords pRow pReadout pLoad pRun pBatch pCopy pDot endpoints table copies src width sizes weights dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (hLow : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (h : Exec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t)
    (card : ℕ → ℕ)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTable : table+12*endpoints ≤ lim.space) (hLengths : copies*endpoints ≤ lim.space) :
    let chunk := copies*(2*width)
    src+chunk*endpoints ≤ lim.space →
    (∀ x ∈ [copies,src,chunk,width,sizes,weights,1], (x : ℤ) ≤ lim.word) →
    Apart table (12*endpoints) sizes copies →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src (endpoints*chunk) →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src (endpoints*chunk : ℕ) →
    oracleLightDenseSpan ready sizes copies → oracleLightDenseSpan ready weights width →
    (∀ j < copies, μ (sizes+j) = (card j : ℤ)) →
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout)
      ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints := by
  intro chunk hSrc hArgs hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  apply oracleLightFullFoldScalarReadoutPrepare_fromRecordContract_initialized
    (recordTick := endpoints*(selectorLowEndpointRecordTime+100)+20) hRecords hRow hLow hl hr hb hc hd
    h card ?_ hTC hSepT hSepB hSepC hSepW hBank hSizes hWeights hCard
  refine selectorLowEndpointRecords_meets (copies := copies) (lengths := 0) hRecords hRow (by omega) hTable hSrc
    (by simpa using hLengths) hSpace ?_
  intro x hx
  have hZero : (0 : ℤ) ≤ lim.word := le_trans (by decide : (0 : ℤ) ≤ 1) (hArgs 1 (by simp))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact hZero | exact hArgs chunk (by simp) | exact hArgs _ (by simp)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial

/-- Run the shared graded-card and residual-weight producer once, then
build endpoint records and contract the restored full-fold bank. -/
def oracleLightFullFoldLowReadoutBody (pTables pPrepare : ℕ) : Stmt :=
  .call pTables [v 5,v 6,v 8,v 4,v 9,v 10] 11 ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0

set_option maxHeartbeats 1200000 in
theorem oracleLightFullFoldLowReadout_ends
    {lim : Limits} {P : Program}
    {d pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pReadout pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR src table sizes weights pas dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hM : 0 < M)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B W : ℤ)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pReadout))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pReadout]? = some (selectorLowGlobalReadoutBody pLoad))
    (hl : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hr : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+6 < lim.depth)
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
    let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    src+bankLen ≤ lim.space → dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    sizes+copies ≤ lim.space → weights+width ≤ lim.space → pas+(sites+2) ≤ lim.space →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart sizes copies weights width → Apart sizes copies pas (sites+2) →
    Apart weights width pas (sites+2) →
    Apart src bankLen sizes copies → Apart src bankLen weights width →
    Apart src bankLen pas (sites+2) → Apart src bankLen table (12*endpoints) →
    Apart table (12*endpoints) sizes copies → Apart table (12*endpoints) weights width →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints src bankLen →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready src bankLen →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (∀ (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width), i.val < width-card c.val →
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      μ (src+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i.val) →
    (∀ (e : Fin endpoints), ∀ j < copies, ∀ i < width-card j,
      let rows := src+e.val*chunk
      |μ (selectorLowScalarMatchedRow rows width j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows width j true+i)| ≤ B ∧
      |lowRunResidualWeight sites (card j+i) width| ≤ W) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations width +
        selectorLowResidualWeightsTime sites width+prepTime+31 ∧
      OracleNativeInitializedExec lim P d (oracleLightFullFoldLowReadoutBody pTables pPrepare)
        ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst,sites,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst endpoints ∧
      (∀ e : Fin endpoints, out.mem (dst+e.val) = value e) ∧
      (∀ i < bankLen, out.mem (src+i) = μ (src+i)) ∧
      ∀ z, Outside dst endpoints z → Outside table (12*endpoints) z → Outside sizes copies z →
        Outside weights width z → Outside pas (sites+2) z → out.mem z = μ z := by
  intro sites width translations copies chunk bankLen rank card value prepTime hSrc hDst hTable
    hSizes hWeight hPas hPow hShift hChunk hTwice hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT
    hDB hDC hDW hBankLive hValue hBank hRead hDotWord hCopyWord hBatchWord
  have hWidth : width ≤ sites := by
    simpa [sites,LowRunSite,Fintype.card_sum,two_mul] using (selectorLowFullFoldCutoff_legal hM).2.2.1
  have hWidthPos : 0 < width := (selectorLowFullFoldCutoff_legal hM).1
  have hSpace := std.space_le
  have hSrc' : src+chunk*endpoints ≤ lim.space := by simpa [bankLen,Nat.mul_comm] using hSrc
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  have hLength : copies*endpoints ≤ lim.space := by
    have hLe : copies ≤ chunk := by
      dsimp [chunk]; exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_comm copies endpoints]
    exact (Nat.mul_le_mul_left endpoints hLe).trans (by simpa [bankLen,Nat.mul_comm] using
      (Nat.le_trans (Nat.le_add_left bankLen src) hSrc))
  have hArgs : ∀ x ∈ [copies,src,chunk,width,sizes,weights,dst,1], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hRankCard (c : Fin copies) : card c.val = (rank.symm c).1.val.card := by
    simp [card,c.isLt]
  obtain ⟨mid,tT,live,hTimeT,hTrackT,hLiveC,hLiveW,hValC,hValW,hFrameT⟩ :=
    oracleLightSelectorLowReadoutTables_ends (μ := μ) (ready := ready) (d := d+1)
      (M := M) (shiftsL := shiftsL) (shiftsR := shiftsR) hCards hWeights hBinom hFill std
      (by omega) hWidth hSizes hWeight hPas hShift hCP hWP hCW hPow
  have hCardM (i : ℕ) (hi : i < copies) : mid.mem (sizes+i) = (card i : ℤ) := by
    simpa only [hRankCard ⟨i,hi⟩] using hValC ⟨i,hi⟩
  have hBankM (i : ℕ) (hi : i < bankLen) : mid.mem (src+i) = μ (src+i) := by
    apply hFrameT (src+i)
    · change Outside sizes copies (src+i)
      unfold Apart at hBC; unfold Outside; omega
    · unfold Apart at hBW'; unfold Outside; omega
    · change Outside pas (sites+2) (src+i)
      unfold Apart at hBP; unfold Outside; omega
  have hPrep : Meets lim P pPrepare (d+1) [endpoints,table,copies,src,width,sizes,weights,dst] mid.mem
      prepTime (fun _ mem => (∀ e : Fin endpoints, mem (dst+e.val) = value e) ∧
        (∀ i < bankLen, mem (src+i) = μ (src+i)) ∧
        ∀ z, Outside dst endpoints z → Outside table (12*endpoints) z → Outside sizes copies z →
          Outside weights width z → Outside pas (sites+2) z → mem z = μ z) := by
    apply oracleLightFullFoldScalarReadoutPrepare_meets hp hRecords hRow (by omega) hTable hSpace
      hTwo hTwice hLength hSrc' hArgs
    intro mem hRec hFrameR
    have hCard' (i : ℕ) (hi : i < copies) : mem (sizes+i) = (card i : ℤ) :=
      (hFrameR _ (by unfold Apart at hTC; unfold Outside; omega)).trans (hCardM i hi)
    have hWeight' (i : ℕ) (hi : i < width) : mem (weights+i) = lowRunResidualWeight sites i width :=
      (hFrameR _ (by unfold Apart at hTW; unfold Outside; omega)).trans (hValW i hi)
    have hBank' (i : ℕ) (hi : i < bankLen) : mem (src+i) = μ (src+i) :=
      (hFrameR _ (by unfold Apart at hBT; unfold Outside; omega)).trans (hBankM i hi)
    have hKeep (e : Fin endpoints) (j : ℕ) (hj : j < copies) (i : ℕ) (hi : i < width-card j)
        (side : Bool) :
        mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j side+i) =
          μ (selectorLowScalarMatchedRow (src+e.val*chunk) width j side+i) := by
      have hE : e.val*chunk+chunk ≤ bankLen := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt e.isLt)
      have hUpper := Nat.mul_le_mul_right width (show 2*j+2 ≤ 2*copies by omega)
      rw [Nat.add_mul] at hUpper
      have hCh : 2*copies*width = chunk := by dsimp [chunk]; ring
      have hI : i < width := lt_of_lt_of_le hi (Nat.sub_le ..)
      have hShifted : e.val*chunk + (2*j*width+(if side then width else 0)+i) < bankLen := by
        cases side <;> simp <;> omega
      simpa [selectorLowScalarMatchedRow,Nat.add_assoc] using hBank' _ hShifted
    have hReadout := oracleLightFullFoldScalarReadout_meets (μ := mem) hM rank factors card B W
      he hl hr hb hc hd (by omega : (d+2)+4 < lim.depth) hSpace hB hW hBW hWW
      hDst hTable hSrc hSizes hWeight hCopies hDT hDB hDC hDW hValue hRec hRankCard hCard' hWeight'
      (fun e c side i hi => (hBank' _ (by
        simpa [bankLen,chunk,Nat.mul_one,Nat.mul_assoc] using
          (selectorLowGlobalSourceRank endpoints copies width 1 (e,c,if side then 1 else 0,i,0)).isLt)).trans
          (hBank e c side i hi))
      (fun e j hj i hi => by
        change
          |mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j false+i)| ≤ B ∧
          |mem (selectorLowScalarMatchedRow (src+e.val*chunk) width j true+i)| ≤ B ∧
          |mem (weights+card j+i)| ≤ W
        rw [hKeep e j hj i hi false,hKeep e j hj i hi true,Nat.add_assoc weights (card j) i,hWeight' (card j+i) (by omega)]
        exact hRead e j hj i hi)
      hDotWord hCopyWord hBatchWord
    refine hReadout.mono le_rfl ?_
    intro _ out hPost
    refine ⟨hPost.1,?_,?_⟩
    · intro i hi
      exact (hPost.2 _ (by unfold Apart at hDB; unfold Outside; omega)).trans (hBank' i hi)
    · intro z hz hTable hCards hWeights hScratch
      exact (hPost.2 z hz).trans ((hFrameR z hTable).trans (hFrameT z hCards hWeights hScratch))
  obtain ⟨prepBody,hPrepCode,done,tP,hExecP,hTimeP,hPostP⟩ := hPrep
  rw [hp,Option.some.injEq] at hPrepCode
  cases hPrepCode
  have hRecordArgs : ∀ x ∈ [copies,src,chunk,width,sizes,weights,1], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have hLiveBank : oracleLightDenseSpan live src bankLen :=
    fun i hi hI => hTrackT.keeps (hBankLive i hi hI)
  have hLiveCards : oracleLightDenseSpan live sizes copies := hLiveC
  have hLiveWeights : oracleLightDenseSpan live weights width := hLiveW
  obtain ⟨final,hTrackP,hSpanP⟩ := oracleLightFullFoldScalarReadoutPrepare_concrete_initialized
    (ready := live) (endpoints := endpoints) (table := table) (copies := copies) (src := src)
    (width := width) (sizes := sizes) (weights := weights) (dst := dst)
    hRecords hRow he hl hr hb hc hd hExecP card (by omega) hSpace hTable hLength
    hSrc' hRecordArgs hTC hDT hDB hDC hDW hLiveBank hLiveCards hLiveWeights hCardM
  let start : State := ⟨frame [endpoints,table,copies,src,width,sizes,weights,dst,sites,translations,pas],μ⟩
  let center : State := ⟨Function.update start.loc 11 (mid.loc 0),mid.mem⟩
  let out : State := ⟨Function.update center.loc 0 (done.loc 0),done.mem⟩
  have hSiteWord : (sites : ℤ) ≤ lim.word := by omega
  have hPasWord : (pas : ℤ) ≤ lim.word := by omega
  have hSizesWord : (sizes : ℤ) ≤ lim.word := by omega
  have hWeightsWord : (weights : ℤ) ≤ lim.word := by omega
  have hWidthWord : (width : ℤ) ≤ lim.word := by omega
  have hEndpointWord : (endpoints : ℤ) ≤ lim.word := by omega
  have hTableWord : (table : ℤ) ≤ lim.word := by omega
  have hSrcWord : (src : ℤ) ≤ lim.word := by omega
  have hDstWord : (dst : ℤ) ≤ lim.word := by omega
  have hFirst : OracleNativeInitializedExec lim P d (.call pTables [v 5,v 6,v 8,v 4,v 9,v 10] 11)
      start center (8+tT) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact ht
    · omega
    · simpa [start,frame,Expr.val,sites,translations] using hTrackT
  have hSecond : OracleNativeInitializedExec lim P d (.call pPrepare [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0)
      center out (10+tP) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hp
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackP
  change tT ≤ selectorLowChannelCardinalityTime sites translations width +
    selectorLowResidualWeightsTime sites width+13 at hTimeT
  exact ⟨out,(8+tT)+(10+tP),final,by omega,.seq hFirst hSecond,hSpanP,hPostP⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2 Polynomial
open scoped BigOperators

/-- Pass the restored bank directly from the ragged decoder to the full
low readout. The last two arguments are the ragged bank and length bases. -/
def oracleLightRaggedToLowReadoutBody (pRestore pReadout : ℕ) : Stmt :=
  .call pRestore [v 11,v 3,v 0 *' v 2,v 4,v 12] 13 ;;
  .call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 0

/-- Compose the actual decoder and readout at the same native heap. -/
private theorem lowRaggedToReadout_compose
    {lim : Limits} {P : Program}
    {d pRestore pReadout pFill pPair pTables pPrepare
      endpoints table copies dense width sizes weights dst sites translations pas ragged lengths tR tL : ℕ}
    {μ : ℕ → ℤ} {restored low : State} {ready live final : Set ℤ}
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pFill pPair))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hDepth : d < lim.depth)
    (hWord : ∀ x ∈ [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
      ragged,lengths,endpoints*copies], (x : ℤ) ≤ lim.word)
    (hRestore : OracleNativeInitializedExec lim P (d+1) (selectorLowRaggedRestoreZeroBody pFill pPair)
      ⟨frame [ragged,dense,endpoints*copies,width,lengths],μ⟩ restored tR ready live)
    (hLow : OracleNativeInitializedExec lim P (d+1) (oracleLightFullFoldLowReadoutBody pTables pPrepare)
      ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas],restored.mem⟩
      low tL live final) :
    ∃ out, OracleNativeInitializedExec lim P d (oracleLightRaggedToLowReadoutBody pRestore pReadout)
      ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,ragged,lengths],μ⟩
      out ((9+tR)+(13+tL)) ready final ∧ out.mem = low.mem := by
  let start : State := ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
    ragged,lengths],μ⟩
  let mid : State := ⟨Function.update start.loc 13 (restored.loc 0),restored.mem⟩
  let out : State := ⟨Function.update mid.loc 0 (low.loc 0),low.mem⟩
  have hEndpoint := hWord endpoints (by simp)
  have hTable := hWord table (by simp)
  have hCopies := hWord copies (by simp)
  have hDense := hWord dense (by simp)
  have hWidth := hWord width (by simp)
  have hSizes := hWord sizes (by simp)
  have hWeights := hWord weights (by simp)
  have hDst := hWord dst (by simp)
  have hSites := hWord sites (by simp)
  have hTranslations := hWord translations (by simp)
  have hPas := hWord pas (by simp)
  have hRagged := hWord ragged (by simp)
  have hLengths := hWord lengths (by simp)
  have hJobs : (endpoints : ℤ)*copies ≤ lim.word := by
    simpa [Nat.cast_mul] using hWord (endpoints*copies) (by simp)
  have hJobs0 : 0 ≤ (endpoints : ℤ)*copies := by positivity
  have hFirst : OracleNativeInitializedExec lim P d
      (.call pRestore [v 11,v 3,v 0 *' v 2,v 4,v 12] 13) start mid (9+tR) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hr
    · exact hDepth
    · simpa [start,frame,Expr.val,Op.eval,Nat.cast_mul] using hRestore
  have hSecond : OracleNativeInitializedExec lim P d
      (.call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 0)
      mid out (13+tL) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> light_side [mid,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hl
    · exact hDepth
    · simpa [mid,start,frame,Expr.val] using hLow
  exact ⟨out,.seq hFirst hSecond,rfl⟩

set_option maxHeartbeats 1600000 in
/-- The actual ragged-to-low body restores the active coefficients,
builds the endpoint's tables and records, and writes the exact low
numerator at each original endpoint ordinal. -/
theorem oracleLightRaggedToLowReadout_ends
    {lim : Limits} {P : Program}
    {d pRestore pReadout pZero pRestoreCore pRestorePair pStrip
      pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pGlobal pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR ragged dense table sizes weights pas lengths dst : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hM : 0 < M)
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B : ℤ) (hB : 0 ≤ B) (hBW : B ≤ lim.word)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pZero pRestoreCore))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hZero : P[pZero]? = some fillBody)
    (hRestore : P[pRestoreCore]? = some (selectorLowRaggedRestoreBody pRestorePair))
    (hPair : P[pRestorePair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pGlobal))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+7 < lim.depth) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let jobs := endpoints*copies
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let rank := selectorLowGradedCopyRank M width shiftsL shiftsR
    let card (i : ℕ) := if hi : i < copies then (rank.symm ⟨i,hi⟩).1.val.card else 0
    let len (i : ℕ) := width-card i
    let active (j : ℕ) := len (j%copies)
    let packed := selectorLowRaggedPrefix active jobs
    let coeff (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) :=
      let w := rank.symm c
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    let read (e : ℕ) (c : Fin copies) (side : Bool) (i : ℕ) :=
      if he : e < endpoints then coeff ⟨e,he⟩ c side i else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let W := (2 : ℤ)^sites
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    let countTime := selectorLowChannelCardinalityTime sites translations width+
      selectorLowResidualWeightsTime sites width+prepTime+31
    ragged+packed ≤ lim.space → lengths+jobs ≤ lim.space →
    dense+bankLen ≤ lim.space → dst+endpoints ≤ lim.space → table+12*endpoints ≤ lim.space →
    sizes+copies ≤ lim.space → weights+width ≤ lim.space → pas+(sites+2) ≤ lim.space →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart ragged packed dense bankLen → Apart lengths jobs dense bankLen →
    Apart sizes copies weights width → Apart sizes copies pas (sites+2) →
    Apart weights width pas (sites+2) →
    Apart dense bankLen sizes copies → Apart dense bankLen weights width →
    Apart dense bankLen pas (sites+2) → Apart dense bankLen table (12*endpoints) →
    Apart table (12*endpoints) sizes copies → Apart table (12*endpoints) weights width →
    Apart dst endpoints table (12*endpoints) → Apart dst endpoints dense bankLen →
    Apart dst endpoints sizes copies → Apart dst endpoints weights width →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i else 0) →
    (∀ (e : Fin endpoints) (c : Fin copies) side i, i < len c.val → |coeff e c side i| ≤ B) →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width+countTime+22 ∧
      OracleNativeInitializedExec lim P d (oracleLightRaggedToLowReadoutBody pRestore pReadout)
        ⟨frame [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,ragged,lengths],μ⟩
        out t ready final ∧ oracleLightDenseSpan final dst endpoints ∧
        (∀ e : Fin endpoints, out.mem (dst+e.val) = value e) ∧
        ∀ z, Outside dst endpoints z → Outside dense bankLen z → Outside table (12*endpoints) z →
          Outside sizes copies z → Outside weights width z → Outside pas (sites+2) z →
          out.mem z = μ z := by
  intro sites width translations copies jobs chunk bankLen rank card len active packed coeff read value W
    prepTime countTime hRagged hLength hDense hDst hTable hSizes hWeight hPas hPow hShift hChunk hTwice
    hRD hLD hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT hDB hDC hDW hLiveR hLiveLen hLen hRead hCoeff hValue
    hDot hCopyWord hBatchWord
  have hSpace := std.space_le
  have hWidthPos : 0 < width := (selectorLowFullFoldCutoff_legal hM).1
  have hSmall : (2 : ℤ) ≤ lim.word := by omega
  have hEq : jobs*(2*width) = bankLen := by simp only [jobs,bankLen,chunk,Nat.mul_assoc]
  have hEq' : (endpoints*copies)*(2*width) = bankLen := hEq
  obtain ⟨restored,tR,live,hTimeR,hTraceR,hLiveB,hBank,hRestoreKeep⟩ :=
    oracleLightSelectorLowRaggedRestoreZero_ranked_ends (μ := μ) (ready := ready)
      (d := d+1) (requests := endpoints) (copies := copies) (width := width)
      (ragged := ragged) (dense := dense) (lengths := lengths) (fun _ c => len c)
      (fun e c side i (_ : ZMod 1) => read e c side i) hZero hRestore hPair hStrip
      (by omega : (d+1)+2 < lim.depth) hSpace hSmall hTwice hRagged
      (by simpa only [hEq'] using hDense) hLength (by simpa only [hEq'] using hRD)
      (by simpa only [hEq'] using hLD) hLiveR hLiveLen (fun j hj => ⟨Nat.sub_le ..,hLen j hj⟩) hRead
  have hBank' (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : Fin width) (hi : i.val < len c.val) :
      restored.mem (dense+(selectorLowGlobalSourceRank endpoints copies width 1
        (e,c,if side then 1 else 0,i,0)).val) = coeff e c side i.val := by
    simpa [read,e.isLt] using hBank e c side i hi
  have hReadRow (e : Fin endpoints) (c : Fin copies) (side : Bool) (i : ℕ) (hi : i < len c.val) :
      restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width c.val side+i) = coeff e c side i := by
    let index : Fin width := ⟨i,lt_of_lt_of_le hi (Nat.sub_le ..)⟩
    have h := hBank' e c side index hi
    rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val] at h
    have hAddr : dense+e.val*(copies*(2*(width*1)))+
        ((2*c.val+(if side then (1 : Fin 2) else 0).val)*(width*1)+(0 : Fin 1).val+1*index.val) =
      selectorLowScalarMatchedRow (dense+e.val*chunk) width c.val side+i := by
      cases side <;> simp [selectorLowScalarMatchedRow,chunk,index] <;> ring
    rw [← hAddr,← Nat.add_assoc]
    simpa only [Nat.add_assoc] using h
  have hReadWord (e : Fin endpoints) (i : ℕ) (hi : i < copies) (j : ℕ) (hj : j < len i) :
      |restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width i false+j)| ≤ B ∧
      |restored.mem (selectorLowScalarMatchedRow (dense+e.val*chunk) width i true+j)| ≤ B ∧
      |lowRunResidualWeight sites (card i+j) width| ≤ W := by
    exact ⟨by rw [hReadRow e ⟨i,hi⟩ false j hj]; exact hCoeff e ⟨i,hi⟩ false j hj,
      by rw [hReadRow e ⟨i,hi⟩ true j hj]; exact hCoeff e ⟨i,hi⟩ true j hj,
      lowRunResidualWeight_abs_le sites (card i+j) width⟩
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hWW : W ≤ lim.word := by exact_mod_cast hPow
  have hReadyB : oracleLightDenseSpan live dense bankLen := by simpa only [hEq'] using hLiveB
  obtain ⟨low,tL,final,hTimeL,hTraceL,hSpan,hExact,_,hReadoutKeep⟩ :=
    oracleLightFullFoldLowReadout_ends (d := d+1) (μ := restored.mem) (ready := live) hM factors B W
      ht hp hCards hWeights hBinom hFill hRecords hRow he hLoad hRun hb hc hd std (by omega)
      hB hW hBW hWW hDense hDst hTable hSizes hWeight hPas hPow hShift hChunk hTwice
      hCW hCP hWP hBC hBW' hBP hBT hTC hTW hDT hDB hDC hDW hReadyB hValue hBank' hReadWord
      hDot hCopyWord hBatchWord
  have hJobs : jobs ≤ bankLen := by
    rw [← hEq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSiteWord : (sites : ℤ) ≤ lim.word := by omega
  have hWord : ∀ x ∈ [endpoints,table,copies,dense,width,sizes,weights,dst,sites,translations,pas,
      ragged,lengths,endpoints*copies], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨out,hTrace,hMem⟩ := lowRaggedToReadout_compose hr hl (by omega) hWord hTraceR hTraceL
  change tL ≤ countTime at hTimeL
  change tR ≤ selectorLowRaggedRestoreZeroTime jobs width at hTimeR
  refine ⟨out,(9+tR)+(13+tL),final,by omega,hTrace,hSpan,(fun e => hMem ▸ hExact e),?_⟩
  intro z hd hDense hTable hSizes hWeight hPas
  rw [hMem]
  exact (hReadoutKeep z hd hTable hSizes hWeight hPas).trans (hRestoreKeep z (by simpa only [hEq'] using hDense))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The low producer's layout starts with a seven-word header, followed
by the width-strided coefficient bank, endpoint records, cards,
residual weights, and reusable Pascal row. -/
def oracleLightLowWorkspaceHeader
    (endpoints copies width sites translations ragged lengths : ℕ) : List ℤ :=
  [endpoints,copies,width,sites,translations,ragged,lengths]

def oracleLightLowWorkspaceArg (i : ℕ) : Expr := M (v 12 +' k i)

def oracleLightLowWorkspaceDense : Expr := v 12 +' k 7

def oracleLightLowWorkspaceTable : Expr :=
  oracleLightLowWorkspaceDense +'
    ((oracleLightLowWorkspaceArg 0 *' oracleLightLowWorkspaceArg 1) *' (k 2 *' oracleLightLowWorkspaceArg 2))

def oracleLightLowWorkspaceSizes : Expr := oracleLightLowWorkspaceTable +' k 12 *' oracleLightLowWorkspaceArg 0

def oracleLightLowWorkspaceWeights : Expr := oracleLightLowWorkspaceSizes +' oracleLightLowWorkspaceArg 1

def oracleLightLowWorkspacePascal : Expr := oracleLightLowWorkspaceWeights +' oracleLightLowWorkspaceArg 2

def oracleLightLowWorkspaceReadoutArgs : List Expr :=
  [oracleLightLowWorkspaceArg 0,oracleLightLowWorkspaceTable,oracleLightLowWorkspaceArg 1,
    oracleLightLowWorkspaceDense,oracleLightLowWorkspaceArg 2,oracleLightLowWorkspaceSizes,
    oracleLightLowWorkspaceWeights,v 9,oracleLightLowWorkspaceArg 3,oracleLightLowWorkspaceArg 4,
    oracleLightLowWorkspacePascal,oracleLightLowWorkspaceArg 5,oracleLightLowWorkspaceArg 6]

/-- The low readout consumes the prepared physical workspace ABI and
writes straight to its existing low slab base in slot nine. -/
def oracleLightLowWorkspaceReadoutBody (pLow : ℕ) : Stmt :=
  .call pLow oracleLightLowWorkspaceReadoutArgs 0

def oracleLightLowWorkspaceReadoutOverhead : ℕ :=
  (oracleLightLowWorkspaceReadoutArgs.map Expr.cost).sum+2

private theorem oracleLightLowWorkspaceArg_reads {a : State} {ready : Set ℤ} {i : ℕ}
    (h : oracleLightDenseSpan ready (a.loc 12) 7) (hi : i < 7) :
    OracleNativeExpressionReads a ready (oracleLightLowWorkspaceArg i) := by
  refine ⟨⟨trivial,trivial⟩,?_⟩
  exact h i (by positivity) (by exact_mod_cast hi)

set_option maxHeartbeats 1500000 in
/-- Derive workspace addresses from the actual header reads and execute
the ragged readout at that ABI. Every cell below free other than the low
output remains unchanged, and the workspace argument registers survive. -/
theorem oracleLightLowWorkspaceReadout_fromRun_ends
    {lim : Limits} {P : Program} {d pLow pRestore pReadout desc lo hi powers free
      endpoints copies width sites translations ragged lengths tick : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (original : List ℤ) (hOriginal : original.length = 8)
    (value : Fin endpoints → ℤ)
    (hCode : P[pLow]? = some (oracleLightRaggedToLowReadoutBody pRestore pReadout))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwelve : (12 : ℤ) ≤ lim.word)
    (hWPos : 0 < width) (hTwice : 2*(width : ℤ) ≤ lim.word) (hLowEnd : lo+endpoints ≤ free)
    (hHeader : Seg μ free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths))
    (hHeaderLive : oracleLightDenseSpan ready free 7) :
    let dense := free+7
    let table := dense+(endpoints*copies)*(2*width)
    let sizes := table+12*endpoints
    let weights := sizes+copies
    let pas := weights+width
    let args : List ℤ := original ++ ([(desc : ℤ),lo,hi,powers,free] : List ℤ)
    pas+sites+2 ≤ lim.space →
    (∃ low t final, t ≤ tick ∧
      OracleNativeInitializedExec lim P (d+1) (oracleLightRaggedToLowReadoutBody pRestore pReadout)
        ⟨frame [endpoints,table,copies,dense,width,sizes,weights,lo,sites,translations,pas,ragged,lengths],μ⟩
        low t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, low.mem (lo+e.val) = value e) ∧
      ∀ z, Outside lo endpoints z → Outside dense ((endpoints*copies)*(2*width)) z →
        Outside table (12*endpoints) z → Outside sizes copies z → Outside weights width z →
        Outside pas (sites+2) z → low.mem z = μ z) →
    ∃ out t final, t ≤ tick+oracleLightLowWorkspaceReadoutOverhead ∧
      OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
        ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, out.mem (lo+e.val) = value e) ∧
      (∀ z < free+7, Outside lo endpoints z → out.mem z = μ z) ∧
      ∀ j, 8 ≤ j → out.loc j = frame args j := by
  intro dense table sizes weights pas args hFit hWorker
  obtain ⟨low,t,final,hTime,hTrack,hSpan,hValue,hFrame⟩ := hWorker
  let start : State := ⟨frame args,μ⟩
  let out : State := ⟨Function.update start.loc 0 (low.loc 0),low.mem⟩
  have hFree : start.loc 12 = free := by
    simp [start,frame,args,List.getD_eq_getElem?_getD,hOriginal]
  have hLo : start.loc 9 = lo := by
    simp [start,frame,args,List.getD_eq_getElem?_getD,hOriginal]
  have hHeadEnd : free+7 ≤ lim.space := by dsimp [pas,weights,sizes,table,dense] at hFit; omega
  have hSafeArg (i : ℕ) (hi' : i < 7) : (oracleLightLowWorkspaceArg i).Safe lim start := by
    simp only [oracleLightLowWorkspaceArg,Expr.Safe,Expr.val,Op.eval,Limits.Addr,hFree,true_and]
    rw [abs_of_nonneg (by positivity)]
    omega
  let header := oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths
  have hArgValue (i : ℕ) (hi' : i < 7) :
      (oracleLightLowWorkspaceArg i).val start = header[i]'(by simpa [header,oracleLightLowWorkspaceHeader] using hi') := by
    have hi'' : i < header.length := by simpa [header,oracleLightLowWorkspaceHeader] using hi'
    change μ (start.loc 12+(i : ℤ)).toNat = header[i]
    rw [hFree,← Nat.cast_add,Int.toNat_natCast]
    exact hHeader.get hi''
  have a0 : (oracleLightLowWorkspaceArg 0).val start = (endpoints : ℤ) := hArgValue 0 (by decide)
  have a1 : (oracleLightLowWorkspaceArg 1).val start = (copies : ℤ) := hArgValue 1 (by decide)
  have a2 : (oracleLightLowWorkspaceArg 2).val start = (width : ℤ) := hArgValue 2 (by decide)
  have a3 : (oracleLightLowWorkspaceArg 3).val start = (sites : ℤ) := hArgValue 3 (by decide)
  have a4 : (oracleLightLowWorkspaceArg 4).val start = (translations : ℤ) := hArgValue 4 (by decide)
  have a5 : (oracleLightLowWorkspaceArg 5).val start = (ragged : ℤ) := hArgValue 5 (by decide)
  have a6 : (oracleLightLowWorkspaceArg 6).val start = (lengths : ℤ) := hArgValue 6 (by decide)
  have vDense : oracleLightLowWorkspaceDense.val start = (dense : ℤ) := by
    simp [oracleLightLowWorkspaceDense,Expr.val,Op.eval,hFree,dense]
  have vTable : oracleLightLowWorkspaceTable.val start = (table : ℤ) := by
    simp [oracleLightLowWorkspaceTable,Expr.val,Op.eval,vDense,a0,a1,a2,table,Nat.cast_add,Nat.cast_mul]
  have vSizes : oracleLightLowWorkspaceSizes.val start = (sizes : ℤ) := by
    simp [oracleLightLowWorkspaceSizes,Expr.val,Op.eval,vTable,a0,sizes,Nat.cast_add,Nat.cast_mul]
  have vWeights : oracleLightLowWorkspaceWeights.val start = (weights : ℤ) := by
    simp [oracleLightLowWorkspaceWeights,Expr.val,Op.eval,vSizes,a1,weights,Nat.cast_add]
  have vPas : oracleLightLowWorkspacePascal.val start = (pas : ℤ) := by
    simp [oracleLightLowWorkspacePascal,Expr.val,Op.eval,vWeights,a2,pas,Nat.cast_add]
  have hEval :
      oracleLightLowWorkspaceReadoutArgs.map (·.val start) =
      [(endpoints : ℤ),table,copies,dense,width,sizes,weights,lo,sites,translations,pas,ragged,lengths] := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.map_cons,List.map_nil,
      a0,a1,a2,a3,a4,a5,a6,vDense,vTable,vSizes,vWeights,vPas,Expr.val,hLo]
  have hReads (e : Expr) (he : e ∈ oracleLightLowWorkspaceReadoutArgs) :
      OracleNativeExpressionReads start ready e := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    have hInit (i : ℕ) (hi' : i < 7) := oracleLightLowWorkspaceArg_reads (a := start)
      (by simpa only [hFree] using hHeaderLive) hi'
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first
      | exact hInit _ (by decide)
      | simp only [oracleLightLowWorkspaceDense,oracleLightLowWorkspaceTable,oracleLightLowWorkspaceSizes,
          oracleLightLowWorkspaceWeights,oracleLightLowWorkspacePascal,OracleNativeExpressionReads]
        repeat' first | apply And.intro | exact hInit _ (by decide) | trivial
        all_goals
          simp only [Expr.val,Op.eval,hFree]
          exact hHeaderLive _ (by decide) (by decide)
  have hJobs : endpoints*copies ≤ (endpoints*copies)*(2*width) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hBind : (endpoints*copies)*(2*width) ≤ lim.space := by
    dsimp [pas,weights,sizes,table,dense] at hFit
    omega
  have hJobWord : ((endpoints*copies : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (hJobs.trans hBind)).trans hSpace
  have hWidthWord : ((2*width : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hTwice
  have hRecordWord : ((12*endpoints : ℕ) : ℤ) ≤ lim.word := by
    dsimp [pas,weights,sizes] at hFit
    omega
  have hBindWord : (((endpoints*copies)*(2*width) : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hBind).trans hSpace
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  have hDense : oracleLightLowWorkspaceDense.Safe lim start := by
    refine ⟨trivial,show (7 : ℤ) ≤ lim.word by omega,?_⟩
    change |oracleLightLowWorkspaceDense.val start| ≤ lim.word
    rw [vDense,abs_of_nonneg (by positivity)]
    dsimp [pas,weights,sizes,table] at hFit
    omega
  have hBank : ((oracleLightLowWorkspaceArg 0 *' oracleLightLowWorkspaceArg 1) *'
      (k 2 *' oracleLightLowWorkspaceArg 2)).Safe lim start := by
    refine ⟨⟨hSafeArg 0 (by decide),hSafeArg 1 (by decide),?_⟩,
      ⟨hTwo,hSafeArg 2 (by decide),?_⟩,?_⟩
    · rw [a0,a1,Op.eval,abs_of_nonneg (by positivity)]
      exact_mod_cast hJobWord
    · simp only [Expr.val,Op.eval,a2]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hWidthWord
    · simp only [Expr.val,Op.eval,a0,a1,a2]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hBindWord
  have hTable : oracleLightLowWorkspaceTable.Safe lim start := by
    refine ⟨hDense,hBank,?_⟩
    change |oracleLightLowWorkspaceTable.val start| ≤ lim.word
    rw [vTable,abs_of_nonneg (by positivity)]
    dsimp [pas,weights,sizes] at hFit
    omega
  have hSizes : oracleLightLowWorkspaceSizes.Safe lim start := by
    refine ⟨hTable,⟨hTwelve,hSafeArg 0 (by decide),?_⟩,?_⟩
    · simp only [Expr.val,Op.eval,a0]
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hRecordWord
    · change |oracleLightLowWorkspaceSizes.val start| ≤ lim.word
      rw [vSizes,abs_of_nonneg (by positivity)]
      dsimp [pas,weights] at hFit
      omega
  have hWeights : oracleLightLowWorkspaceWeights.Safe lim start := by
    refine ⟨hSizes,hSafeArg 1 (by decide),?_⟩
    change |oracleLightLowWorkspaceWeights.val start| ≤ lim.word
    rw [vWeights,abs_of_nonneg (by positivity)]
    dsimp [pas] at hFit
    omega
  have hPas : oracleLightLowWorkspacePascal.Safe lim start := by
    refine ⟨hWeights,hSafeArg 2 (by decide),?_⟩
    change |oracleLightLowWorkspacePascal.val start| ≤ lim.word
    rw [vPas,abs_of_nonneg (by positivity)]
    omega
  have hSafe (e : Expr) (he : e ∈ oracleLightLowWorkspaceReadoutArgs) : e.Safe lim start := by
    simp only [oracleLightLowWorkspaceReadoutArgs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact hSafeArg _ (by decide) | assumption | trivial
  have hCall : OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
      start out (oracleLightLowWorkspaceReadoutOverhead+t) ready final :=
    .call hSafe hReads hCode hDepth (by rw [hEval]; exact hTrack)
  refine ⟨out,_,final,by omega,hCall,hSpan,hValue,?_,?_⟩
  · intro z hz hOff
    apply hFrame z hOff
    all_goals unfold Outside
    all_goals dsimp [pas,weights,sizes,table,dense]; omega
  · intro j hj
    simp [out,start,Function.update_of_ne (show j ≠ 0 by omega)]


/-- Write the low header into the seven cells at the workspace cursor.
The caller can then use the original thirteen-word ABI unchanged. -/
def oracleLightLowWorkspaceHeaderBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4,v 5,v 6,v 7]

theorem oracleLightLowWorkspaceHeader_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d oracleLightLowWorkspaceHeaderBody a b t) :
    ∃ final, OracleNativeInitializedExec lim P d oracleLightLowWorkspaceHeaderBody a b t ready final ∧
      oracleLightDenseSpan final (a.loc 0) 7 := by
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightArenaEmit_initialized (r := ready) h (by decide)
  change oracleLightDenseSpan final (a.loc 0+0) 7 at hSpan
  exact ⟨final,hTrack,by simpa using hSpan⟩

set_option maxHeartbeats 1500000 in
/-- Run the concrete checked ragged restore and low readout in workspace
scratch. Only the low slab is written below the incoming scratch cursor. -/
theorem oracleLightLowWorkspaceReadout_ends
    {lim : Limits} {P : Program}
    {d pLow pRestore pReadout pZero pRestoreCore pRestorePair pStrip
      pTables pPrepare pCards pWeights pBinom pFill pRecords pRow pGlobal pLoad pRun pBatch pCopy pDot
      M k endpoints shiftsL shiftsR ragged lengths desc lo hi powers free : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (original : List ℤ) (hOriginal : original.length = 8)
    (hM : 0 < M)
    (hCode : P[pLow]? = some (oracleLightRaggedToLowReadoutBody pRestore pReadout))
    (factors : Fin endpoints → Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (B : ℤ) (hB : 0 ≤ B) (hBW : B ≤ lim.word)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreZeroBody pZero pRestoreCore))
    (hl : P[pReadout]? = some (oracleLightFullFoldLowReadoutBody pTables pPrepare))
    (hZero : P[pZero]? = some fillBody)
    (hRestore : P[pRestoreCore]? = some (selectorLowRaggedRestoreBody pRestorePair))
    (hPair : P[pRestorePair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (ht : P[pTables]? = some (oracleLightSelectorLowReadoutTablesBody pCards pWeights))
    (hp : P[pPrepare]? = some (oracleLightFullFoldScalarReadoutPrepareBody pRecords pGlobal))
    (hCards : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hWeights : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hBinom : P[pBinom]? = some Light.Sec2.binomBody) (hFill : P[pFill]? = some fillBody)
    (hRecords : P[pRecords]? = some (selectorLowEndpointRecordsBody pRow))
    (hRow : P[pRow]? = some selectorLowEndpointRecordBody)
    (he : P[pGlobal]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hRun : P[pRun]? = some (selectorLowFullFoldScalarEndpointBody pBatch))
    (hb : P[pBatch]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hc : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hd : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (std : Std lim) (hDepth : d+8 < lim.depth) (hTwelve : (12 : ℤ) ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let width := selectorLowFullFoldCutoff M
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations width
    let jobs := endpoints*copies
    let chunk := copies*(2*width)
    let bankLen := endpoints*chunk
    let dense := free+7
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
      let f := factors e w.2.1 w.2.2
      (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i
    let read (e : ℕ) (c : Fin copies) (side : Bool) (i : ℕ) :=
      if he : e < endpoints then coeff ⟨e,he⟩ c side i else 0
    let value (e : Fin endpoints) :=
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors e i j) width
    let W := (2 : ℤ)^sites
    let prepTime := endpoints*(selectorLowEndpointRecordTime+100)+20+
      (endpoints*(selectorLowMatchedScalarBatchTime copies width+160)+20)+90
    let countTime := selectorLowChannelCardinalityTime sites translations width+
      selectorLowResidualWeightsTime sites width+prepTime+31
    ragged+packed ≤ lim.space → lengths+jobs ≤ lim.space →
    pas+sites+2 ≤ lim.space → lo+endpoints ≤ free →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    (translations : ℤ) ≤ lim.word → (chunk : ℤ) ≤ lim.word → 2*(width : ℤ) ≤ lim.word →
    Apart ragged packed dense bankLen → Apart lengths jobs dense bankLen →
    Seg μ free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) →
    oracleLightDenseSpan ready free 7 →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i else 0) →
    (∀ (e : Fin endpoints) (c : Fin copies) side i, i < len c.val → |coeff e c side i| ≤ B) →
    (∀ e : Fin endpoints, |value e| ≤ lim.word) →
    (width : ℤ)*B^2 ≤ lim.word → (width : ℤ)^2*W*B^2 ≤ lim.word →
    (copies : ℤ)*((width : ℤ)^2*W*B^2) ≤ lim.word →
    let args : List ℤ := original ++ ([(desc : ℤ),lo,hi,powers,free] : List ℤ)
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width+countTime+22+
        oracleLightLowWorkspaceReadoutOverhead ∧
      OracleNativeInitializedExec lim P d (oracleLightLowWorkspaceReadoutBody pLow)
        ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final lo endpoints ∧
      (∀ e : Fin endpoints, out.mem (lo+e.val) = value e) ∧
      (∀ z < free+7, Outside lo endpoints z → out.mem z = μ z) ∧
      ∀ j, 8 ≤ j → out.loc j = frame args j := by
  intro sites width translations copies jobs chunk bankLen dense table sizes weights pas rank card len
    active packed coeff read value W prepTime countTime hRagged hLength hArena hLow hPow hShift hChunk
    hTwice hRD hLD hHeader hHeaderLive hRaggedLive hLengthsLive hLengthWords hRead hCoeff hValue
    hDot hCopy hBatch args
  have hDense : dense+bankLen ≤ lim.space := by dsimp [pas,weights,sizes,table] at hArena; omega
  have hTable : table+12*endpoints ≤ lim.space := by dsimp [pas,weights,sizes] at hArena; omega
  have hSizes : sizes+copies ≤ lim.space := by dsimp [pas,weights] at hArena; omega
  have hWeights' : weights+width ≤ lim.space := by dsimp [pas] at hArena; omega
  have hLo : lo+endpoints ≤ lim.space := by dsimp [pas,weights,sizes,table,dense] at hArena; omega
  have hPasFit : pas+(sites+2) ≤ lim.space := by omega
  have hCardPas : Apart sizes copies pas (sites+2) :=
    Or.inl (by dsimp only [pas,weights]; omega)
  have hBankCard : Apart dense bankLen sizes copies :=
    Or.inl (by dsimp only [sizes,table]; omega)
  have hBankWeights : Apart dense bankLen weights width :=
    Or.inl (by dsimp only [weights,sizes,table]; omega)
  have hBankPas : Apart dense bankLen pas (sites+2) :=
    Or.inl (by dsimp only [pas,weights,sizes,table]; omega)
  have hTableWeights : Apart table (12*endpoints) weights width :=
    Or.inl (by dsimp only [weights,sizes]; omega)
  have hLoDense : lo+endpoints ≤ dense := by dsimp only [dense]; omega
  have hLoTable : lo+endpoints ≤ table := by dsimp only [table]; omega
  have hLoSizes : lo+endpoints ≤ sizes := by dsimp only [sizes]; omega
  have hLoWeights : lo+endpoints ≤ weights := by dsimp only [weights]; omega
  have hRun := oracleLightRaggedToLowReadout_ends
    (d := d+1) (dense := dense) (ragged := ragged) (lengths := lengths)
    (table := table) (sizes := sizes) (weights := weights) (pas := pas) (dst := lo)
    hM factors B hB hBW hr hl hZero hRestore hPair hStrip ht hp hCards hWeights hBinom hFill hRecords
    hRow he hLoad hRun hb hc hd std (by omega)
    hRagged hLength hDense hLo hTable hSizes hWeights' hPasFit hPow hShift hChunk hTwice hRD hLD
    (Or.inl le_rfl) hCardPas (Or.inl le_rfl) hBankCard hBankWeights hBankPas (Or.inl le_rfl)
    (Or.inl le_rfl) hTableWeights (Or.inl hLoTable) (Or.inl hLoDense) (Or.inl hLoSizes) (Or.inl hLoWeights)
    hRaggedLive hLengthsLive hLengthWords hRead hCoeff hValue hDot hCopy hBatch
  have hEq : (endpoints*copies)*(2*width) = bankLen := by simp only [bankLen,chunk,Nat.mul_assoc]
  apply oracleLightLowWorkspaceReadout_fromRun_ends (desc := desc) (hi := hi) (powers := powers)
    (tick := selectorLowRaggedRestoreZeroTime jobs width+countTime+22)
    original hOriginal value hCode (by omega) std.space_le hTwelve
    (selectorLowFullFoldCutoff_legal hM).1 hTwice hLow hHeader hHeaderLive
  · rw [hEq]
    exact hArena
  · rw [hEq]
    exact hRun

/-- Produce the actual initialized header consumed at free. The writer
touches only those seven cells. -/
theorem oracleLightLowWorkspaceHeader_ends
    {lim : Limits} {P : Program} {d free endpoints copies width sites translations ragged lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hFit : free+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [endpoints,copies,width,sites,translations,ragged,lengths], (i : ℤ) ≤ lim.word) :
    ∃ out t final, t ≤ 37 ∧
      OracleNativeInitializedExec lim P d oracleLightLowWorkspaceHeaderBody
        ⟨frame [free,endpoints,copies,width,sites,translations,ragged,lengths],μ⟩ out t ready final ∧
      Seg out.mem free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
      oracleLightDenseSpan final free 7 ∧ SameOutside μ out.mem free 7 := by
  let args : List ℤ := [free,endpoints,copies,width,sites,translations,ragged,lengths]
  let words := oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths
  let es : List Expr := [v 1,v 2,v 3,v 4,v 5,v 6,v 7]
  have hAddr : (free : ℤ) ≤ lim.word := by omega
  have h1 := hArgs endpoints (by simp)
  have h2 := hArgs copies (by simp)
  have h3 := hArgs width (by simp)
  have h4 := hArgs sites (by simp)
  have h5 := hArgs translations (by simp)
  have h6 := hArgs ragged (by simp)
  have h7 := hArgs lengths (by simp)
  have hRun := selectorArenaEmit_ends (P := P) (d := d) args (v 0) free 0 es words μ rfl
    (by simpa [es] using hFit) hSpace (by intro mem; light_side [args]) (by
      intro i hi mem
      change i < 7 at hi
      interval_cases i <;> light_side [args,words,es,oracleLightLowWorkspaceHeader])
  obtain ⟨out,t,hExec,hTime,hPost⟩ := hRun
  obtain ⟨final,hTrack,hLive⟩ := oracleLightLowWorkspaceHeader_initialized (ready := ready) hExec
  refine ⟨out,t,final,hTime,?_,?_,?_,?_⟩
  · simpa only [args] using hTrack
  · simpa using hPost.1
  · simpa [args,frame] using hLive
  · simpa [es] using hPost.2

/-- Interpret the native low readout's flat endpoint as a block-major
request followed by its signed-run ordinal. -/
noncomputable def oracleLightPhysicalLowEndpointFactors
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    Fin (x.len*(2*(M+k)+1)) → Fin plan.shiftsL.length → Fin plan.shiftsR.length →
      LowRunFactors ℤ M k :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
  fun e i j =>
    let p := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm e
    (oracleUnitPackedLayout x p.1.val hp).physicalFullFoldRunFactors source hn plan i j
      ((p.2.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates

theorem oracleLightPhysicalLowEndpointFactors_at
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    ∀ (q : Fin x.len) (r : Fin (2*(M+k)+1)) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length),
      oracleLightPhysicalLowEndpointFactors x hp hn source plan sourceGates (finProdFinEquiv (q,r)) i j =
        (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hn plan i j
          ((r.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates := by
  intro M k q r i j
  let rank := finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)
  change (oracleUnitPackedLayout x (rank.symm (rank (q,r))).1.val hp).physicalFullFoldRunFactors
    source hn plan i j (((rank.symm (rank (q,r))).2.val : ℤ)-((M+k : ℕ) : ℤ)) true sourceGates = _
  rw [rank.symm_apply_apply]

/-- The coefficient bank for the physical low endpoints has a uniform
bound for either operand, including phase-local masks. -/
theorem oracleLightPhysicalLowEndpointFactors_coeff_abs_le
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) {Region : Type*}
    (plan : PhysicalFullFoldRunPlan (oracleUnitPackedLayout x 0 hp).middleBits
      (⌈(10107/1000 : ℝ)*((oracleUnitPackedLayout x 0 hp).middleBits : ℝ)⌉₊ -
        (oracleUnitPackedLayout x 0 hp).middleBits) Region) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M
    ∀ (e : Fin (x.len*(2*(M+k)+1))) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length)
      (side : Bool) (channel : Finset (LowRunSite M)) (degree : ℕ),
      let f := oracleLightPhysicalLowEndpointFactors x hp hn source plan sourceGates e i j
      |(lowRunChannelPolynomial side (if side then f.right else f.left) channel).coeff degree| ≤
        (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M) := by
  intro M k e i j side channel degree f
  let qr := (finProdFinEquiv (m := x.len) (n := 2*(M+k)+1)).symm e
  have h := (oracleUnitPackedLayout x qr.1.val hp).physicalFullFoldRunFactors_channel_abs_le
    source hn plan i j ((qr.2.val : ℤ)-((M+k : ℕ) : ℤ)) channel degree true sourceGates
  cases side
  · exact h.1
  · exact h.2


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light ThreeSumApsp APSP.PriceCertificate

/-- The compact catalog follows the exact combination-visitor order.
A zero result from the tester is omitted. -/
def selectorGoodCatalogPrefix (tag : ℕ → ℤ) (j : ℕ) : List ℤ :=
  ((List.range j).map tag).filter (fun z => 0 < z)

theorem selectorGoodCatalogPrefix_succ (tag : ℕ → ℤ) (j : ℕ) :
    selectorGoodCatalogPrefix tag (j+1) =
      selectorGoodCatalogPrefix tag j ++ (if 0 < tag j then [tag j] else []) := by
  rw [selectorGoodCatalogPrefix,List.range_succ,List.map_append,List.filter_append]
  by_cases h : 0 < tag j <;> simp [selectorGoodCatalogPrefix,h]

theorem selectorGoodCatalogPrefix_length (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length =
      ((Finset.range j).filter (fun i => 0 < tag i)).card := by
  induction j with
  | zero => simp [selectorGoodCatalogPrefix]
  | succ j ih =>
    rw [selectorGoodCatalogPrefix_succ,List.length_append,ih,Finset.range_add_one,Finset.filter_insert]
    have hn : j ∉ (Finset.range j).filter (fun i => 0 < tag i) := by simp
    by_cases h : 0 < tag j <;> simp [h,Finset.card_insert_of_notMem hn,Nat.add_comm]

private theorem selectorGoodCatalogPrefix_length_le (tag : ℕ → ℤ) (j : ℕ) :
    (selectorGoodCatalogPrefix tag j).length ≤ j := by
  rw [selectorGoodCatalogPrefix_length]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range j)

set_option maxHeartbeats 1800000 in
/-- An executable binomial sweep retains the exact good tags without a
preloaded decision column. The supplied online tester only writes its
own scratch and consumes the current subset through the native ABI. -/
theorem selectorVisitGoodCatalog_meets
    {lim : Limits} {P : Program}
    {d entry pInit pLoop pEmit pStep pPivot pSuffix pTest pSink k n ptr ctx cursor dst scratch span T : ℕ}
    {μ : ℕ → ℤ} (tag : ℕ → ℤ) (hk : k ≤ n)
    (he : P[entry]? = some (selectorInitVisitSubsetsBody pInit pLoop))
    (hInit : P[pInit]? = some selectorSubsetSuffixBody)
    (hLoop : P[pLoop]? = some (selectorVisitSubsetsBody pEmit pStep))
    (hStep : P[pStep]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (hEmit : P[pEmit]? = some (selectorEmitMaskVisitBody pTest pSink))
    (hSink : P[pSink]? = some selectorAppendMaskTagBody)
    (hPtr : ptr+k ≤ lim.space) (hN : (n : ℤ) ≤ lim.word)
    (hCtx : ctx+18 ≤ lim.space) (hCur : cursor < lim.space)
    (hDst : dst+n.choose k ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 17 ≤ lim.word)
    (hDepth : d+3 < lim.depth)
    (hCurDst : Apart cursor 1 dst (n.choose k))
    (hCurPtr : Apart cursor 1 ptr k)
    (hDstPtr : Apart dst (n.choose k) ptr k)
    (hCurScratch : Apart cursor 1 scratch span)
    (hDstScratch : Apart dst (n.choose k) scratch span)
    (hPtrScratch : Apart ptr k scratch span)
    (hCtxPtr : Apart ctx 18 ptr k) (hCtxScratch : Apart ctx 18 scratch span)
    (hCtxCur : Apart ctx 18 cursor 1) (hCtxDst : Apart ctx 18 dst (n.choose k))
    (hInitCur : μ cursor = 0)
    (hCurField : μ (ctx+16) = (cursor : ℤ)) (hDstField : μ (ctx+17) = (dst : ℤ))
    (hTag : ∀ j < n.choose k, |tag j| ≤ lim.word)
    (hTest : ∀ j < n.choose k, ∀ mem : ℕ → ℤ,
      (∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
        Outside dst (n.choose k) x → mem x = μ x) →
      (∀ i < k, mem (ptr+i) = ((selectorSubsetSequence hk j).coords i : ℤ)) →
      Meets lim P pTest (d+3) [k,ptr,ctx] mem T
        (fun ret out => ret = tag j ∧ SameOutside mem out scratch span)) :
    Meets lim P entry d [k,n,ptr,ctx] μ
      (16*k+n.choose k*(T+60*k+215)+65) (fun _ out =>
        SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag (n.choose k)) out ∧
        ∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
          Outside dst (n.choose k) x → out x = μ x) := by
  let stable (mem : ℕ → ℤ) := ∀ x, Outside ptr k x → Outside scratch span x → x ≠ cursor →
    Outside dst (n.choose k) x → mem x = μ x
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    SelectorTagStream cursor dst (selectorGoodCatalogPrefix tag j) mem ∧ stable mem
  have hInitInv (mem : ℕ → ℤ) (hf : SameOutside μ mem ptr k) : inv 0 mem := by
    refine ⟨⟨?_,by simp [selectorGoodCatalogPrefix]⟩,fun x hx _ _ _ => hf x hx⟩
    exact (hf _ (by unfold Apart at hCurPtr; unfold Outside; omega)).trans hInitCur
  have hStepInv (j : ℕ) (_ : j ≤ n.choose k) (mem out : ℕ → ℤ)
      (h : inv j mem) (hf : SameOutside mem out ptr k) : inv j out := by
    refine ⟨selectorTagStream_preserved h.1 hf
      (by unfold Apart at hCurPtr; omega) ?_,fun x hx hs hc hd => (hf x hx).trans (h.2 x hx hs hc hd)⟩
    have hj := (selectorGoodCatalogPrefix_length_le tag j).trans ‹j ≤ n.choose k›
    unfold Apart at hDstPtr ⊢
    omega
  have hRun := selectorVisitAllSubsets_meets (d := d) (ctx := ctx) (fun _ => T+80) inv he hInit hLoop hStep hPivot hSuffix
    hInitInv hk hPtr hN (by omega) hSpace (by omega) (by omega) ?_ hStepInv
  · refine hRun.mono ?_ (fun _ _ h => h)
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    exact le_of_eq (by ring)
  · intro j hj mem h hCoords
    have hCap := (selectorGoodCatalogPrefix_length_le tag j).trans_lt hj
    have hTagFrame := selectorEmitMaskTag_stream (lookupTime := T) (d := d+2) (add := k) (innerPtr := ptr) (selectorGoodCatalogPrefix tag j) (tag j)
      hEmit hSink hCtx hCur hDst (fun _ => hCap) hCurDst hCurScratch
      (by unfold Apart at hDstScratch ⊢; omega) hCtxScratch
      (μ := mem) (scratch := scratch) (span := span)
    have hCtxKeep (i : ℕ) (hi : i < 18) : mem (ctx+i) = μ (ctx+i) := by
      apply h.2
      all_goals unfold Apart at hCtxPtr hCtxScratch hCtxCur hCtxDst
      all_goals try unfold Outside
      all_goals omega
    have hCall := hTagFrame ((hCtxKeep 16 (by decide)).trans hCurField)
      ((hCtxKeep 17 (by decide)).trans hDstField) h.1 (by omega) (by omega) hSpace hSmall
      (hTag j hj) (by omega) (hTest j hj mem h.2 hCoords)
    refine hCall.mono (by omega) ?_
    intro _ out hResult
    obtain ⟨_,hStream,hFrame⟩ := hResult
    refine ⟨⟨by rwa [selectorGoodCatalogPrefix_succ],?_⟩,?_⟩
    · intro x hp hScr hc hd
      refine (hFrame x hScr (fun _ => ⟨hc,?_⟩)).trans (h.2 x hp hScr hc hd)
      unfold Outside at hd
      omega
    · intro i hi
      have hPAddr : Outside scratch span (ptr+i) := by unfold Apart Outside at *; omega
      have hPC : ptr+i ≠ cursor := by unfold Apart at hCurPtr; omega
      have hPD : ptr+i ≠ dst+(selectorGoodCatalogPrefix tag j).length := by
        unfold Apart at hDstPtr
        omega
      exact (hFrame _ hPAddr (fun _ => ⟨hPC,hPD⟩)).trans (hCoords i hi)


/-- Reset the live count before scanning the subset family and return the
actual count from the cursor. ABI adds the cursor to the visitor inputs. -/
def selectorBuildGoodCatalogBody (pVisit : ℕ) : Stmt :=
  .store (v 4) (k 0) ;;
  .call pVisit [v 0,v 1,v 2,v 3] 5 ;;
  .set 0 (M (v 4))

theorem selectorBuildGoodCatalog_meets
    {lim : Limits} {P : Program} {d entry pVisit k n ptr ctx cursor dst T : ℕ}
    {μ : ℕ → ℤ} {tags : List ℤ} {R : (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorBuildGoodCatalogBody pVisit))
    (hDepth : d < lim.depth) (hCur : cursor < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ w ∈ ([k,n,ptr,ctx] : List ℤ), |w| ≤ lim.word)
    (_hCount : (tags.length : ℤ) ≤ lim.word)
    (hVisit : Meets lim P pVisit (d+1) [k,n,ptr,ctx] (Function.update μ cursor 0) T
      (fun _ out => SelectorTagStream cursor dst tags out ∧ R out)) :
    Meets lim P entry d [k,n,ptr,ctx,cursor] μ (T+35)
      (fun ret out => ret = (tags.length : ℤ) ∧ SelectorTagStream cursor dst tags out ∧ R out) := by
  apply Meets.of_body he
  unfold selectorBuildGoodCatalogBody
  light_store cursor 0
  have hk : (k : ℤ) ≤ lim.word := (abs_le.mp (hArgs k (by simp))).2
  have hn : (n : ℤ) ≤ lim.word := (abs_le.mp (hArgs n (by simp))).2
  have hp : (ptr : ℤ) ≤ lim.word := (abs_le.mp (hArgs ptr (by simp))).2
  have hx : (ctx : ℤ) ≤ lim.word := (abs_le.mp (hArgs ctx (by simp))).2
  refine Ends.callToThen hVisit ?_ (by light_side) hDepth (by light_time)
  intro ret mem h
  have hRead := h.1.1
  exact Ends.setTo (tags.length : ℤ) ⟨rfl,h.1,h.2⟩ (by light_side [hRead]) (by light_time)


/-- Translate the actual subset visitor's rank into the mathematical
restriction consumed by the binary locator test. -/
noncomputable def selectorGoodLocatorRank (m k : ℕ) :
    Fin ((m+k).choose m) ≃ WalshBandBlock m k :=
  ((SelectorSubset.enumerate (m+k) m).toEquiv.trans
    (SelectorSubset.embeddingEquiv (m+k) m)).trans Set.powersetCard.ofFinEmbEquiv

theorem selectorGoodLocatorRank_mem {m k j : ℕ} (hm : m ≤ m+k)
    (hj : j < (m+k).choose m) (site : Fin (m+k)) :
    site ∈ (selectorGoodLocatorRank m k ⟨j,hj⟩).val ↔
      ∃ i < m, (selectorSubsetSequence hm j).coords i = site.val := by
  change site ∈ (Set.powersetCard.ofFinEmbEquiv
    (SelectorSubset.embeddingEquiv _ _ (SelectorSubset.enumerate _ _ ⟨j,hj⟩))).val ↔ _
  refine (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range _ site).trans ?_
  have hIndex : selectorSubsetSequence hm j = SelectorSubset.enumerate _ _ ⟨j,hj⟩ := by
    unfold selectorSubsetSequence
    congr 2
    exact min_eq_left (by omega)
  rw [hIndex]
  let a := SelectorSubset.enumerate (m+k) m ⟨j,hj⟩
  have hCoord (i : Fin m) : a.coords i.val = ((SelectorSubset.embeddingEquiv _ _ a) i).val := by
    rw [SelectorSubset.coords,dif_pos i.isLt]
    rfl
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨i.val,i.isLt,(hCoord i).trans (congrArg Fin.val hi)⟩
  · rintro ⟨i,hi,hSite⟩
    exact ⟨⟨i,hi⟩,Fin.ext ((hCoord ⟨i,hi⟩).symm.trans hSite)⟩

noncomputable def selectorGoodLocatorTag {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    (j : ℕ) : ℤ :=
  if h : j < (m+k).choose m then
    let s := selectorGoodLocatorRank m k ⟨j,h⟩
    if binaryLocatorGood matrices s then (selectorPhysicalGoodMask s : ℤ)+1 else 0
  else 0

theorem selectorGoodLocatorTag_positive {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k)
    {j : ℕ} (hj : j < (m+k).choose m) :
    0 < selectorGoodLocatorTag matrices j ↔ binaryLocatorGood matrices (selectorGoodLocatorRank m k ⟨j,hj⟩) = true := by
  unfold selectorGoodLocatorTag
  rw [dif_pos hj]
  cases he : binaryLocatorGood matrices (selectorGoodLocatorRank m k ⟨j,hj⟩) <;> simp [he]

/-- The runtime cursor at the end of the good-only scan equals the
cardinality of the mathematical good locator family. -/
theorem selectorGoodLocatorCatalog_card {m k : ℕ} (matrices : BinaryLocatorMatrixPair m k) :
    (selectorGoodCatalogPrefix (selectorGoodLocatorTag matrices) ((m+k).choose m)).length =
      (Finset.univ.filter (fun s : WalshBandBlock m k => binaryLocatorGood matrices s)).card := by
  classical
  rw [selectorGoodCatalogPrefix_length]
  let count := (m+k).choose m
  let rank := selectorGoodLocatorRank m k
  have hBound (j : ℕ) (hj : j ∈ (Finset.range count).filter (fun i => 0 < selectorGoodLocatorTag matrices i)) :
      j < count := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  refine Finset.card_bij (fun j hj => rank ⟨j,hBound j hj⟩) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (selectorGoodLocatorTag_positive matrices (hBound j hj)).mp
      (Finset.mem_filter.mp hj).2⟩
  · intro i hi j hj he
    exact congrArg Fin.val (rank.injective he)
  · intro s hs
    let j := rank.symm s
    have hj : j.val ∈ (Finset.range count).filter (fun i => 0 < selectorGoodLocatorTag matrices i) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt,?_⟩
      apply (selectorGoodLocatorTag_positive matrices j.isLt).mpr
      exact (rank.apply_symm_apply s).symm ▸ (Finset.mem_filter.mp hs).2
    exact ⟨j.val,hj,rank.apply_symm_apply s⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light


/-- Resolve and install one action from the resident fixed catalog.
The action index selects the coefficients at runtime. -/
def selectorArenaMenuInstallActionBody (pLookup pCopy : ℕ) : Stmt :=
  .call pLookup [v 0,v 1,v 2] 4 ;;
  .call pCopy [v 4,M (v 2),v 3] 0


end APSPResearch

end
