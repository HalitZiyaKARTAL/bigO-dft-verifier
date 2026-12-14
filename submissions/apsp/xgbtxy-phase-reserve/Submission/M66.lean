import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.RingNF
import Submission.M29
import Submission.M31
import Submission.M36
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M41
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M60
import Submission.M61
import Submission.M62
import Submission.M63
import Submission.M64
import Submission.M65
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2



private def expandTileTagArgs : List Expr :=
  [v 1,v 4 +' v 6 *' v 1,v 5 +' v 6 *' v 1,M (v 2 +' v 6),k 0,v 3]

private def expandTileTagLoop (p : ℕ) : Stmt :=
  .while (v 6 <' v 0) (.call p expandTileTagArgs 7 ;; .set 6 (v 6 +' k 1))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def highTileOperandMapStore : Stmt :=
  .ite (v 5 =' k 0) (.store (v 3 +' v 4) (k 0))
    (.ite (v 6 =' k 0) (.store (v 3 +' v 4) (k 0))
      (.store (v 3 +' v 4) (v 5 +' (v 6 -' k 1))))

private def highTileOperandMapStep : Stmt :=
  .set 5 (M (v 1 +' v 4)) ;;
  .set 6 (M (v 2 +' v 4)) ;;
  highTileOperandMapStore








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Build the rank-major bank, then execute a single concrete CSR tile
loader. The CSR descriptor is unchanged by the return into slot 19. -/
def oracleLightHighBankCSRBlockBody (pBank pCSR : ℕ) : Stmt :=
  .call pBank [v 7,v 16,v 17,v 18,v 6] 19 ;;
  .call pCSR (selectorHighSeededDictionaryLocalArgs 0 16) 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2



/-- Every CSR write is in one of these six tile-local spans. -/
def highCSRWorkspace (rows cols rowTags colTags rowTmp colTmp table dst : ℕ) : List (ℕ × ℕ) :=
  [(rowTags,rows),(colTags,cols),(rowTmp,rows*cols),(colTmp,rows*cols),
    (table,rows*cols),(dst,rows*cols)]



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
open Light Light.Compiler Light.Filter2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One Boolean count for each of the mask profile conditions. -/
def selectorHighOwnerMaskViolationBody : Stmt := .set 0 (v 2 *' (k 1 -' v 0))
def selectorHighOwnerMaskRemoveBody : Stmt := .set 0 (v 1 *' (k 1 -' v 2))
def selectorHighOwnerMaskAddBody : Stmt := .set 0 (v 2 *' (k 1 -' v 1))


/-- Compare all three read-only counts with the numerical profile and
return the original candidate code or the rejection sentinel. -/
def selectorHighOwnerMaskQuotaBody (pViolation pRemove pAdd : ℕ) : Stmt :=
  .call pViolation [v 0,v 1,v 2,v 3] 8 ;;
  .call pRemove [v 0,v 1,v 2,v 3] 9 ;;
  .call pAdd [v 0,v 1,v 2,v 3] 10 ;;
  .ite (v 8 =' k 0)
    (.ite (v 9 =' v 4)
      (.ite (v 10 =' v 5) (.set 0 (v 6)) (.set 0 (v 7)))
      (.set 0 (v 7)))
    (.set 0 (v 7))




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the site classifier to the indicator for one quota.
The two callbacks use the fixed tags 1 and 2. -/
def selectorHighOwnerLabelIndicatorBody (pClassify tag : ℕ) : Stmt :=
  .call pClassify [v 0,v 1,v 2] 3 ;;
  .ite (v 3 =' k tag) (.set 0 (k 1)) (.set 0 (k 0))

def selectorHighOwnerLabelSiteCode (q b o : ℤ) : ℤ :=
  if b = 0 ∨ o = 0 ∨ b = o then 0 else if q = 0 then 1 else 2


/-- Test the label profile with one fold per query-private status. The
chosen mask is supplied by the outer evaluator. -/
def selectorHighOwnerLabelQuotaBody (pPrivate pOrdinary : ℕ) : Stmt :=
  .call pPrivate [v 0,v 1,v 2,v 3] 8 ;;
  .call pOrdinary [v 0,v 1,v 2,v 3] 9 ;;
  .ite (v 8 =' v 4)
    (.ite (v 9 =' v 5) (.set 0 (v 6)) (.set 0 (v 7)))
    (.set 0 (v 7))







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



/-- Route sampler bits from schedule positions to native candidate ranks.
Completeness will cover every destination without a zero-fill pass. -/
def selectorHighSamplerFlagRouteBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' M (v 1 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)




/-- Feed the rank-indexed membership row into the fixed compact/decode
path without reloading or recomputing the sampled result. -/
def selectorHighSamplerCatalogBody (pRoute pDecode : ℕ) : Stmt :=
  .call pRoute [v 0,v 1,v 2,v 3] 14 ;;
  .call pDecode [v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The nontrivial conditioned branch uses one common denominator exponent.
Scale each event's weight to that exponent before the native sampler. -/
def selectorHighSamplerEventBound {C E : Type*} (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (schedule : List C)
    (eligible margin : ℕ) (event : E) : ℕ :=
  if cover event then 0 else
    alignedUniformSampleBoundInteger eligible margin (schedule.countP fun c => decide (hit event c))

def selectorHighSamplerEventTake {C E : Type*} (cover : E → Bool)
    (hit : E → C → Prop) [DecidableRel hit] (event : E) (candidate : C) : ℕ :=
  if hit event candidate then (if cover event then 0 else 2) else 1



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The header producer consumes [event cache address, take factor].
Translate the two authenticated bits without a branch. -/
def selectorHighOwnerEventPairBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (k 1 +' v 3 *' (k 1 -' k 2 *' v 2)) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Produce the sampler's complete input row for a single candidate. The
hit evaluator is called once per event and returns only a Boolean word. -/
def selectorHighOwnerEventCandidateBody (pHit pPair : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pHit [v 4,v 6,v 5] 7 ;;
    .call pPair [v 1 +' k 2 *' v 6,M (v 2 +' v 6),M (v 3 +' v 6),v 7] 8) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Candidate-major enumeration using the same contiguous row layout as
the raw sampler header emitter. -/
def selectorHighOwnerEventTableBody (pCandidate : ℕ) : Stmt :=
  .for 6 (v 0) (
    .call pCandidate [v 1,v 2 +' v 6 *' (k 2 *' v 1),v 3,v 4,v 6,v 5] 7) ;;
  .set 0 (k 0)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

abbrev SelectorHighOwnerLabelEvent (size : ℕ) :=
  ((Fin size → Option (Bool × Bool)) × (Fin size → Option (Bool × Bool))) ⊕
    ((Fin size → Option (Bool × Bool)) ⊕ (Fin size → Option (Bool × Bool)))

def selectorHighOwnerLabelEventWords {size : ℕ} (event : SelectorHighOwnerLabelEvent size) :
    (Fin size → Option (Bool × Bool)) × (Fin size → Option (Bool × Bool)) :=
  match event with
  | .inl (query,base) => (query,base)
  | .inr (.inl base) => (fun _ => none,base)
  | .inr (.inr query) => (query,query)

def selectorHighOwnerLabelEventQuotas {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (j₀ j₁ : ℕ) : ℕ × ℕ :=
  match event with
  | .inl _ => (j₀,j₁)
  | .inr (.inl _) => (j₀+j₁,0)
  | .inr (.inr _) => (0,j₁)

def selectorHighOwnerLabelEventHit {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (event : SelectorHighOwnerLabelEvent size) (owner : Fin size → Option (Bool × Bool)) : Prop :=
  match event with
  | .inl (query,base) => alignedBasePrivateSites owner = mask ∧
      (alignedOwnerRelabelSites query owner base true).card = j₀ ∧
      (alignedOwnerRelabelSites query owner base false).card = j₁
  | .inr cap => owner ∈ alignedProfileLabelLimit mask j₀ j₁ cap

instance {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ) :
    DecidableRel (selectorHighOwnerLabelEventHit mask j₀ j₁) := fun e w => by
  rcases e with ⟨q,b⟩ | e <;> unfold selectorHighOwnerLabelEventHit <;> infer_instance


/-- Context holds [site count, candidate words base, event descriptors base].
Each event descriptor holds [query word, base word, private quota, ordinary
quota]. Cap events use the same executable test with specialized rows. -/
def selectorHighOwnerLabelEventHitBody (pQuota : ℕ) : Stmt :=
  .set 3 (M (v 2)) ;;
  .set 4 (M (v 2 +' k 1) +' v 0 *' v 3) ;;
  .set 5 (M (v 2 +' k 2) +' k 4 *' v 1) ;;
  .call pQuota [v 3,M (v 5),M (v 5 +' k 1),v 4,M (v 5 +' k 2),M (v 5 +' k 3),k 1,k 0] 0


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

/-- Event descriptors begin with the two word pointers. Cover events have
tag zero; base and query caps have tags one and two respectively. -/
def selectorHighOwnerLabelEventDescriptorBody : Stmt :=
  .ite (v 0 =' k 0)
    (.set 12 (v 1) ;; .set 13 (v 2) ;; .set 14 (v 4) ;; .set 15 (v 5) ;; .set 16 (k 1))
    (.ite (v 0 =' k 1)
      (.set 12 (v 3) ;; .set 13 (v 2) ;; .set 14 (v 4 +' v 5) ;; .set 15 (k 0) ;; .set 16 (k 0))
      (.set 12 (v 1) ;; .set 13 (v 1) ;; .set 14 (k 0) ;; .set 15 (v 5) ;; .set 16 (k 0))) ;;
  .store (v 6) (v 12) ;;
  .store (v 6 +' k 1) (v 13) ;;
  .store (v 6 +' k 2) (v 14) ;;
  .store (v 6 +' k 3) (v 15) ;;
  .store (v 7) (v 8) ;;
  .store (v 9) (v 16) ;;
  .set 0 (k 0)

def selectorHighOwnerEventTag {size : ℕ} (event : SelectorHighOwnerLabelEvent size) : ℕ :=
  match event with
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def selectorHighOwnerEventDescriptorWords {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (q b zero j₀ j₁ : ℕ) : List ℤ :=
  let quotas := selectorHighOwnerLabelEventQuotas event j₀ j₁
  match event with
  | .inl _ => [q,b,quotas.1,quotas.2]
  | .inr (.inl _) => [zero,b,quotas.1,quotas.2]
  | .inr (.inr _) => [q,q,quotas.1,quotas.2]

def selectorHighOwnerEventCover {size : ℕ} (event : SelectorHighOwnerLabelEvent size) : Bool :=
  event.isLeft



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Construct row pointers, cover flags, and consecutive cache bases for
the native event table. Input records are [tag, query address, base address]. -/
def selectorHighOwnerLabelEventDescriptorBatchBody (pRow : ℕ) : Stmt :=
  .for 9 (v 0) (
    .set 10 (v 1 +' k 3 *' v 9) ;;
    .call pRow [M (v 10),M (v 10 +' k 1),M (v 10 +' k 2),v 2,v 3,v 4,
      v 5 +' k 4 *' v 9,v 6 +' v 9,v 8 +' v 9 *' v 11,v 7 +' v 9] 12) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light


/-- Emit the full rank catalog in increasing order. The saturated branch
does not need decision flags or a compaction scratch column. -/
def selectorHighOwnerAllRanksBody : Stmt :=
  .for 2 (v 0) (.store (v 1 +' v 2) (v 2)) ;;
  .set 0 (v 0)


/-- The saturated branch supplies the exact rank list to the same decoder
used by the conditioned branch. -/
def selectorHighOwnerAllDecodeBody (pRanks pDecode : ℕ) : Stmt :=
  .call pRanks [v 0,v 1] 9 ;;
  .call pDecode [v 9,v 2,v 1,v 3,v 4,v 5,v 6,v 7,v 8] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2




/-- Expand every label using its loop ordinal directly as the rank. -/
def selectorHighFixedOwnerAllRowsBody (pExpand : ℕ) : Stmt :=
  .for 10 (v 0) (
    .call pExpand [v 1,v 10,v 2,v 3,v 4 +' v 10 *' v 8,v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)

def selectorHighFixedOwnerAllRowsTime (count tick : ℕ) : ℕ :=
  count*(tick+40)+20



/-- Emit the label IDs consumed by the scanner, then build every paired
full word row in the same numeric order. -/
def selectorHighFixedOwnerAllCatalogBody (pRanks pRows : ℕ) : Stmt :=
  .call pRanks [v 0,v 10] 11 ;;
  .call pRows [v 11,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the decoded private-mask membership row into ordinary flags. -/
def selectorHighOwnerOrdinaryFlagsBody : Stmt :=
  .for 3 (v 0) (.store (v 2 +' v 3) (k 1 -' M (v 1 +' v 3))) ;;
  .set 0 (k 0)


/-- Clear the common word template once, to reuse across every expanded row. -/
def selectorHighOwnerZeroTemplateBody : Stmt :=
  .for 2 (v 0) (.store (v 1 +' v 2) (k 0)) ;;
  .set 0 (k 0)


/-- Prepare all shared inputs for fixed-label expansion. The compacted
count is used directly as the width of the identity support table. -/
def selectorHighOwnerOrdinaryPrepareBody (pFlags pCompact pRanks pZero : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,v 2] 7 ;;
  .call pCompact [v 2,v 0,v 3,v 4,k 1] 7 ;;
  .call pRanks [v 7,v 5] 7 ;;
  .call pZero [v 0,v 6] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Little-endian cache seed carrying one nonzero limb. -/
def selectorHighOwnerSeedDigits (width limb digit : ℕ) : List ℕ :=
  List.replicate limb 0 ++ digit :: List.replicate (width-limb-1) 0








/-- Reuse the verified zero fill and then load/write the single nonzero
limb from the already shared table of powers of two. -/
def selectorHighOwnerEventCacheSeedBody (pZero : ℕ) : Stmt :=
  .call pZero [v 0,v 1] 5 ;;
  .store (v 1 +' v 2) (M (v 3 +' v 4)) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Given the scaled weight exponent, use the existing native quotient block
to find its nonzero limb and then initialize the cache slice. -/
def selectorHighOwnerEventCacheInitBody (pDiv pSeed : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 2,v 3,v 4,v 5] 9 ;;
  .call pSeed [v 6,v 7,v 9,v 8,M (v 5)] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Collect the take factors for one event in candidate order. The sampler
uses a candidate-major source table, whereas cache initialization multiplies
all factors associated with the same event. -/
def selectorHighOwnerEventTakeGatherBody : Stmt :=
  .for 5 (v 0) (
    .store (v 4 +' v 5) (M (v 1 +' k 2 *' (v 5 *' v 2 +' v 3) +' k 1))) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Noncover events encode a hit as take=2. The same routine is safe for
cover events, whose weight exponent is independent of this count. -/
def selectorHighOwnerEventHitCountBody : Stmt :=
  .set 3 (k 0) ;;
  .for 2 (v 0) (
    .ite (M (v 1 +' v 2) =' k 2) (.set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

def selectorHighOwnerEventHits (take : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((Finset.range j).filter fun i => take i = 2).card



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the cap-event hit count into its scaled power-of-two exponent.
An incidence event has bound zero and returns the common cap unchanged. -/
def selectorHighOwnerEventExponentBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 =' k 1) (.set 0 (v 1)) (
    .call pDiv [v 2 *' v 4 +' (v 3 -' k 1),v 3,v 5,v 6,v 7,v 8] 9 ;;
    .set 0 (v 1 -' k 2 *' (v 9 +' v 2)))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Shared Light prefix for one conditioned cache entry. Counters, weight
exponent, and mailbox all come from the actual executable stages. -/
def selectorHighOwnerCacheLightPrepBody (pGather pCount pExp pSeed pMail : ℕ) : Stmt :=
  .call pGather [v 0,v 1,v 2,v 3,v 4] 24 ;;
  .call pCount [v 0,v 4] 22 ;;
  .call pExp [v 5,v 6,v 7,v 8,v 22,v 9,v 10,v 11,v 12] 23 ;;
  .call pSeed [v 23,v 13,v 9,v 10,v 11,v 12,v 14,v 15,v 16] 24 ;;
  .call pMail [v 17,v 4,v 18,v 20,v 15,v 8,v 7,v 21,v 19,v 14,v 0] 24 ;;
  .set 0 (v 17)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One fixed compiled block for all events, consisting of the countdown
projection followed by the verified cache preparation body. -/
def selectorHighOwnerCacheRepeatLightBody (pGather pCount pExp pSeed pMail : ℕ) : Stmt :=
  selectorHighOwnerCacheRepeatArgsBody ;;
  selectorHighOwnerCacheLightPrepBody pGather pCount pExp pSeed pMail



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


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def selectorHighOwnerSelectBorrowed : List ℤ :=
  (List.range 38).map (fun i : ℕ => (i : ℤ))

@[simp] theorem selectorHighOwnerSelectBorrowed_length :
    selectorHighOwnerSelectBorrowed.length = 38 := by simp [selectorHighOwnerSelectBorrowed]


/-- The 38 hardware words are saved into the caller-reserved prefix
38..75. The decision array begins at or after address 76. -/
def selectorHighOwnerSelectProtected (mailbox entry : ℕ) : List EndStatement.Instr :=
  [.add (cT 0) (cPool 38) cZERO] ++
    oracleProtectHeap selectorHighOwnerSelectBorrowed
      (selectorHighOwnerSelectCursorInvoke mailbox) (entry+1)

@[simp] theorem selectorHighOwnerSelectCursorInvoke_length (mailbox entry : ℕ) :
    (selectorHighOwnerSelectCursorInvoke mailbox entry).length = 289 := by
  simp [selectorHighOwnerSelectCursorInvoke,selectorHighOwnerCacheCursor]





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


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Consecutive scratch regions for one conditioned raw sampler invocation.
The header/decision array precedes its two accumulators. The emitted
record rows precede the actual initialized cache entries. -/
def selectorHighOwnerRawSelectLayout (source events candidates width depth : ℕ)
    (hSource : 81 ≤ source) : SamplerTraversalLayout where
  left := source+2*(events : ℤ)*candidates+candidates
  right := source+2*(events : ℤ)*candidates+candidates+width
  table := source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)
  cacheStart := source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)+depth
  width := width
  depth := depth
  leftStart := by
    have h : 0 ≤ 2*(events : ℤ)*candidates := by positivity
    omega
  leftEnd := le_rfl
  rightEnd := by omega
  tableEnd := le_rfl

def selectorHighOwnerRawCacheBase (source events candidates width depth : ℕ) : ℤ :=
  source+2*(events : ℤ)*candidates+candidates+2*(width : ℤ)+depth+3*(events : ℤ)*candidates





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorHighOwnerSelectMailboxExprs : List Expr :=
  [k 1,k 0,k 1,k 0 -' k 1,k 0 -' v 5,v 4 +' v 5 -' k 1,v 2,k 0 -' v 6,
    v 7,v 3,v 9,k 0 -' v 10,v 9,k 0 -' v 10,k 0 -' v 11,v 8,
    (k 0 -' v 10) *' v 11,v 9,v 12,v 13]

/-- Write the raw selector's own mailbox from its final physical layout. -/
def selectorHighOwnerSelectMailboxWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOwnerSelectMailboxExprs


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
open Light

/-- Shared post-cache arenas used by the repeated initializer. The cache
loop only writes the current slot and these bounded scratch regions. -/
structure SelectorHighOwnerCacheRoundLayout where
  cover : ℕ
  selectMailbox : ℕ
  powDiv : ℕ
  powers : ℕ
  takes : ℕ
  mail : ℕ
  remainder : ℕ
  factors : ℕ
  divider : ℕ
  backup : ℕ
  fr : ℕ

def selectorHighOwnerCacheRoundLayout (cacheEnd events candidates bits depth scan : ℕ) :
    SelectorHighOwnerCacheRoundLayout :=
  let cover := cacheEnd
  let selectMailbox := cover+events
  let powDiv := selectMailbox+20
  let powers := powDiv+bits
  let takes := powers+depth
  let mail := takes+candidates
  let remainder := mail+15
  let factors := remainder+1
  let divider := factors+candidates
  let backup := divider+scan
  ⟨cover,selectMailbox,powDiv,powers,takes,mail,remainder,factors,divider,backup,backup+81⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Fixed numeric and physical inputs of the cache initialization loop. -/
structure SelectorHighOwnerCacheConfig where
  input : ℕ
  count : ℕ
  events : ℕ
  origin : ℕ
  eligible : ℕ
  margin : ℕ
  cap : ℕ
  depth : ℕ
  width : ℕ
  bits : ℕ
  scan : ℕ

def SelectorHighOwnerCacheConfig.cacheEnd (c : SelectorHighOwnerCacheConfig) : ℕ :=
  c.origin+c.events*c.width

def SelectorHighOwnerCacheConfig.layout (c : SelectorHighOwnerCacheConfig) : SelectorHighOwnerCacheRoundLayout :=
  selectorHighOwnerCacheRoundLayout c.cacheEnd c.events c.count c.bits c.depth c.scan

def SelectorHighOwnerCacheConfig.base (c : SelectorHighOwnerCacheConfig) (event : ℕ) : ℕ :=
  c.origin+event*c.width

def SelectorHighOwnerCacheConfig.keep (c : SelectorHighOwnerCacheConfig) (event z : ℕ) : Prop :=
  z < c.base event ∨ c.cacheEnd ≤ z ∧ z < c.layout.takes

def SelectorHighOwnerCacheConfig.args (c : SelectorHighOwnerCacheConfig) (v0 a b e : ℤ)
    (oldEvent oldBase : ℕ) (oldCover : Bool) (remaining : ℤ) : List ℤ :=
  let L := c.layout
  selectorHighOwnerCacheRepeatArgs v0 c.count c.input c.events oldEvent L.takes oldCover
    c.cap c.margin c.eligible L.fr L.powDiv c.bits L.remainder c.depth c.width oldBase L.powers
    L.mail L.factors c.scan L.divider (2^c.depth) L.backup c.origin L.cover a b e remaining ++
    [((L.selectMailbox : ℕ) : ℤ)]

def SelectorHighOwnerCacheConfig.hits (c : SelectorHighOwnerCacheConfig) (take : ℕ → ℕ) : ℕ :=
  selectorHighOwnerEventHits take c.count

def SelectorHighOwnerCacheConfig.exponent (c : SelectorHighOwnerCacheConfig) (cover : Bool)
    (take : ℕ → ℕ) : ℕ :=
  c.cap-(if cover then 0 else alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take))

def SelectorHighOwnerCacheConfig.lightTime (c : SelectorHighOwnerCacheConfig) (cover : Bool)
    (take : ℕ → ℕ) : ℕ :=
  35+(100*c.count+30*c.width+
    selectorNatDivmodTime (c.margin*c.hits take+(c.eligible-1)) c.eligible c.bits+
    selectorNatDivmodTime (c.exponent cover take) c.depth c.bits+450)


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
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.nativeTakes (c : SelectorHighOwnerCacheConfig)
    (take : ℕ → ℕ) : List ℕ :=
  List.ofFn (fun i : Fin c.count => take i.val)

def SelectorHighOwnerCacheConfig.nativeDigits (c : SelectorHighOwnerCacheConfig)
    (cover : Bool) (take : ℕ → ℕ) : List ℕ :=
  selectorHighOwnerSeedDigits c.width (c.exponent cover take/c.depth)
    (2^(c.exponent cover take%c.depth))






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

/-- Keep the Light setup addresses; relocate only raw-only work areas past
the entire compiler heap. `fr` now marks the first free Light scratch cell. -/
def SelectorHighOwnerCacheConfig.splitLayout (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) : SelectorHighOwnerCacheRoundLayout :=
  { c.layout with
    fr := c.layout.remainder+1
    factors := space
    divider := space+c.count
    backup := space+c.count+c.scan }

def SelectorHighOwnerCacheConfig.splitArgs (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) (v0 a b e : ℤ) (oldEvent oldBase : ℕ)
    (oldCover : Bool) (remaining : ℤ) : List ℤ :=
  let L := c.splitLayout space
  selectorHighOwnerCacheRepeatArgs v0 c.count c.input c.events oldEvent L.takes oldCover
    c.cap c.margin c.eligible L.fr L.powDiv c.bits L.remainder c.depth c.width oldBase L.powers
    L.mail L.factors c.scan L.divider (2^c.depth) L.backup c.origin L.cover a b e remaining ++
    [((L.selectMailbox : ℕ) : ℤ)]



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

/-- The sampler event list uses the very same contiguous cache addresses as
the native initializer. The digits are supplied by the executed cache loop. -/
def SelectorHighOwnerCacheConfig.nativeEvents {C E : Type*} [DecidableEq C]
    (c : SelectorHighOwnerCacheConfig) (cover : E → Bool) (hit : E → C → Prop)
    [DecidableRel hit] (events : List E) (schedule : List C) : List (SamplerCacheEvent C) :=
  List.ofFn fun i : Fin events.length =>
    { base := c.base i.val
      digits := []
      weight := 2^(c.cap-selectorHighSamplerEventBound cover hit schedule c.eligible c.margin events[i])
      take := selectorHighSamplerEventTake cover hit events[i] }




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler

structure SelectorHighOwnerCacheProcedures where
  gather : ℕ
  count : ℕ
  exponent : ℕ
  seed : ℕ
  mailbox : ℕ
  divmod : ℕ
  emod : ℕ
  quotient : ℕ
  seedBlock : ℕ
  zero : ℕ

def SelectorHighOwnerCacheProcedures.round (p : SelectorHighOwnerCacheProcedures) : Stmt :=
  selectorHighOwnerCacheRepeatLightBody p.gather p.count p.exponent p.seed p.mailbox

structure SelectorHighOwnerCacheProcedures.Ready (p : SelectorHighOwnerCacheProcedures)
    (P : Program) : Prop where
  gather : P[p.gather]? = some selectorHighOwnerEventTakeGatherBody
  count : P[p.count]? = some selectorHighOwnerEventHitCountBody
  exponent : P[p.exponent]? = some (selectorHighOwnerEventExponentBody p.divmod)
  seed : P[p.seed]? = some (selectorHighOwnerEventCacheInitBody p.divmod p.seedBlock)
  mailbox : P[p.mailbox]? = some selectorHighOwnerCacheMailboxWriteBody
  divmod : P[p.divmod]? = some (selectorNatDivmodBody p.emod p.quotient)
  emod : P[p.emod]? = some emodBody
  quotient : P[p.quotient]? = some exactQuotientBody
  seedBlock : P[p.seedBlock]? = some (selectorHighOwnerEventCacheSeedBody p.zero)
  zero : P[p.zero]? = some selectorHighOwnerZeroTemplateBody

/-- Exactly the local arguments recorded between rounds, including arbitrary
values in the four result/work registers. -/
def SelectorHighOwnerCacheConfig.SplitFrame (c : SelectorHighOwnerCacheConfig)
    (space event : ℕ) (st : State) : Prop :=
  ∃ oldEvent oldBase : ℕ, ∃ oldCover : Bool,
    st.loc = frame (c.splitArgs space (st.loc 0) (st.loc 22) (st.loc 23) (st.loc 24)
      oldEvent oldBase oldCover ((event : ℤ)-c.events))





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

structure SelectorHighOwnerCacheConfig.LightReady (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (d V₀ V₁ : ℕ) : Prop where
  depthFit : d+2 < lim.depth
  modBound : Emod.Pre lim c.eligible V₀ (c.splitLayout lim.space).fr
  modExponent : Emod.Pre lim c.depth V₁ (c.splitLayout lim.space).fr
  rawWord : ((lim.space+c.count+c.scan : ℕ) : ℤ) ≤ lim.word
  source : c.input+2*(c.count*c.events) ≤ c.origin
  two : 2 ≤ lim.word
  countWord : (c.count : ℤ) ≤ lim.word
  widthWord : (c.width : ℤ) ≤ lim.word
  marginWord : (c.margin : ℤ) ≤ lim.word
  radixWord : ((2 : ℕ)^c.depth : ℤ) ≤ lim.word
  capWord : (c.cap : ℤ) ≤ lim.word
  maxBound : (c.eligible : ℤ)*(2 : ℤ)^c.bits ≤ lim.word
  maxExponent : (c.depth : ℤ)*(2 : ℤ)^c.bits ≤ lim.word

structure SelectorHighOwnerCacheConfig.LightEvent (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (V₀ V₁ event : ℕ) (cover : Bool) (take : ℕ → ℕ) (μ : ℕ → ℤ) : Prop where
  data : ∀ i < c.count, μ (c.input+2*(i*c.events+event)+1) = (take i : ℤ) ∧ take i ≤ 2
  divTable : Seg μ (c.splitLayout lim.space).powDiv (powList 2 c.bits)
  powers : Seg μ (c.splitLayout lim.space).powers (powList 2 c.depth)
  coverCell : μ ((c.splitLayout lim.space).cover+event) = if cover then 1 else 0
  bound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap
  rank : c.margin*c.hits take+(c.eligible-1) ≤ V₀
  rankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits
  exponent : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
      c.exponent cover take < c.width*c.depth

def SelectorHighOwnerCacheConfig.splitStepFuel (c : SelectorHighOwnerCacheConfig)
    (disp : ℕ) (cover : Bool) (take : ℕ → ℕ) : ℕ :=
  ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367+
    stepsPerStep disp*(c.lightTime cover take)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.static (c : SelectorHighOwnerCacheConfig) (z : ℕ) : Prop :=
  z < c.origin ∨ c.cacheEnd ≤ z ∧ z < c.layout.takes


def SelectorHighOwnerCacheConfig.SplitControl {w : ℕ} (c : SelectorHighOwnerCacheConfig)
    (S : Setting w) (p : SelectorHighOwnerCacheProcedures) (d pos q : ℕ)
    (reference : ℤ → BitVec w) (event : ℕ) (m : ℤ → BitVec w) : Prop :=
  (∃ st, Start S d p.round st pos q m ∧ c.SplitFrame S.lim.space event st) ∧
  ∀ z : ℕ, c.static z → m z = reference z



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

def SelectorHighOwnerCacheConfig.splitTick {C E : Type*} (c : SelectorHighOwnerCacheConfig)
    (disp : ℕ) (cover : E → Bool) (hit : E → C → Prop) [DecidableRel hit]
    (events : List E) (schedule : List C) (eventDefault : E) (candidateDefault : C) (i : ℕ) : ℕ :=
  c.splitStepFuel disp (cover (events.getD i eventDefault))
    (fun k => selectorHighSamplerEventTake cover hit (events.getD i eventDefault)
      (schedule.getD k candidateDefault))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler ThreeSumApsp.WordRam

structure SelectorHighOwnerCacheConfig.EventNumerics (c : SelectorHighOwnerCacheConfig)
    (V₀ V₁ : ℕ) (cover : Bool) (take : ℕ → ℕ) : Prop where
  bound : alignedUniformSampleBoundInteger c.eligible c.margin (c.hits take) ≤ c.cap
  rank : c.margin*c.hits take+(c.eligible-1) ≤ V₀
  rankBits : (c.margin*c.hits take+(c.eligible-1))/c.eligible < 2^c.bits
  exponent : c.exponent cover take ≤ V₁ ∧ c.exponent cover take/c.depth < 2^c.bits ∧
    c.exponent cover take < c.width*c.depth

structure SelectorHighOwnerCacheConfig.RawEvent (c : SelectorHighOwnerCacheConfig)
    {w : ℕ} (space event : ℕ) (cover : Bool) (take : ℕ → ℕ)
    (μ : ℤ → BitVec w) : Prop where
  data : ∀ i < c.count, μ ((c.input+2*(i*c.events+event)+1 : ℕ) : ℤ) = wd w (take i) ∧ take i ≤ 2
  divTable : ∀ i < c.bits, μ ((((c.splitLayout space).powDiv+i) : ℕ) : ℤ) = wd w (2^i : ℕ)
  powers : ∀ i < c.depth, μ ((((c.splitLayout space).powers+i) : ℕ) : ℤ) = wd w (2^i : ℕ)
  coverCell : μ ((((c.splitLayout space).cover+event) : ℕ) : ℤ) = wd w (if cover then 1 else 0)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler

/-- An event-independent fuel allowance for the exact cache initializer
and its protected raw multiply. -/
def SelectorHighOwnerCacheConfig.splitTickUpper (c : SelectorHighOwnerCacheConfig)
    (disp V₀ V₁ : ℕ) : ℕ :=
  ((16*c.scan+20)*c.width+10)*c.count+9*c.count+367+
    stepsPerStep disp*(100*c.count+30*c.width+43*Nat.log 2 (V₀+1)+
      43*Nat.log 2 (V₁+1)+58*c.bits+725)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The round's preserved frame supplies both power table addresses and the
final selector mailbox. The preparer restores its one return register. -/
def selectorHighOwnerCacheSplitPrepareBody (pPow pMail : ℕ) : Stmt :=
  .call pPow [v 10,v 11,k 2] 3 ;;
  .call pPow [v 16,v 13,k 2] 3 ;;
  .call pMail [v 31,k 0,v 0,v 22,v 23,v 13,v 14,v 21,v 1,v 24,v 26,v 29,v 8,v 7] 3 ;;
  .set 3 (k 0)

def SelectorHighOwnerCacheConfig.splitPrepareArgs (c : SelectorHighOwnerCacheConfig)
    (space : ℕ) (layout : SamplerTraversalLayout) (record : ℤ) : List ℤ :=
  c.splitArgs space layout.left layout.right layout.table record 0 0 false (-(c.events : ℤ))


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

/-- Invoke the native event table writer using its two extra context
arguments, then return the exact frame of the split-cache preparer. -/
def selectorHighOwnerCacheSplitEventPrepareBody (pEvent : ℕ) : Stmt :=
  .call pEvent [v 29,v 26,v 1,v 32,v 28,v 33] 3 ;;
  .set 3 (k 0) ;;
  .set 32 (k 0) ;;
  .set 33 (k 0)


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


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

abbrev SelectorHighOwnerLabelWord (size : ℕ) := Fin size → Option (Bool × Bool)

def selectorHighOwnerLabelSampleEvents {size : ℕ}
    (incidences : Finset (SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size))
    (bases queries : Finset (SelectorHighOwnerLabelWord size))
    (mask : Finset (Fin size)) (l d : ℕ) : Finset (SelectorHighOwnerLabelEvent size) :=
  letI : DecidablePred (fun p : SelectorHighOwnerLabelWord size × SelectorHighOwnerLabelWord size =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d) :=
      fun _ => by unfold AlignedOwnerMaskEligible; infer_instance
  (incidences.filter fun p =>
    AlignedOwnerMaskEligible (alignedBasePrivateSites p.1) (alignedBasePrivateSites p.2) mask l d).disjSum
      (bases.disjSum queries)

private def selectorHighOwnerSampleMembers {size : ℕ} (mask : Finset (Fin size)) (j₀ j₁ : ℕ)
    (e : SelectorHighOwnerLabelEvent size) : Finset (SelectorHighOwnerLabelWord size) :=
  Finset.univ.filter (selectorHighOwnerLabelEventHit mask j₀ j₁ e)






/-- Rank-space view of the sampled catalog, ready for stable compaction. -/
def selectorHighOwnerLabelRankSample {size : ℕ} (mask : Finset (Fin size))
    (sample : Finset (SelectorHighOwnerLabelWord size)) : Finset (Fin (4^(maskᶜ : Finset (Fin size)).card)) :=
  Finset.univ.filter (fun rank => alignedIndexedOwnerWord mask rank.val ∈ sample)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler ThreeSumApsp.WordRam

/-- The descriptor writer uses the zero word for base caps and shares
the query word on the two sides of a query cap. -/
def selectorHighOwnerEventWordAddresses {size : ℕ} (event : SelectorHighOwnerLabelEvent size)
    (q b zeroBase : ℕ) : ℕ × ℕ :=
  match event with
  | .inl _ => (q,b)
  | .inr (.inl _) => (zeroBase,b)
  | .inr (.inr _) => (q,q)



/-- Descriptor data consumed by the native candidate/event table. -/
structure SelectorHighOwnerDescriptorHeap {size : ℕ} (c : SelectorHighOwnerCacheConfig)
    (lim : Limits) (out : ℕ → ℤ) (event : ℕ → SelectorHighOwnerLabelEvent size)
    (address : ℕ → ℕ × ℕ) (j₀ j₁ desc bases : ℕ) : Prop where
  descriptor : ∀ i < c.events, Seg out (desc+4*i)
    [(address i).1,(address i).2,(selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).1,
      (selectorHighOwnerLabelEventQuotas (event i) j₀ j₁).2]
  base : ∀ i < c.events, out (bases+i) = (c.base i : ℤ) ∧ (c.base i : ℤ) ≤ lim.word
  cover : ∀ i < c.events, out ((c.splitLayout lim.space).cover+i) =
    if selectorHighOwnerEventCover (event i) then 1 else 0
  words : ∀ i < c.events, ∀ k : Fin size,
    out ((address i).1+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).1 k) ∧
    out ((address i).2+k.val) = selectorHighAnchorLetterCode ((selectorHighOwnerLabelEventWords (event i)).2 k)



/-- Generate descriptors, then generate the full candidate/event table
in the same procedure and with the same allocated descriptor arena. -/
def selectorHighOwnerLabelEventInputBody (pDescriptors pTable : ℕ) : Stmt :=
  .call pDescriptors [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,k 0,k 0,v 9] 13 ;;
  .call pTable [v 12,v 0,v 11,v 6,v 7,v 10] 0


/-- Finish both event-input passes and restore the frame of the next
compiler phase. -/
def selectorHighOwnerLabelEventInputPrepareBody (pInput : ℕ) : Stmt :=
  .call pInput [v 26,v 34,v 35,v 36,v 37,v 38,v 32,v 28,v 27,v 14,v 33,v 1,v 29] 3 ;;
  .set 3 (k 0) ;;
  .set 32 (k 0) ;; .set 33 (k 0) ;; .set 34 (k 0) ;; .set 35 (k 0) ;;
  .set 36 (k 0) ;; .set 37 (k 0) ;; .set 38 (k 0)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert one batch of rank pairs to the descriptor ABI. The tag is
constant over each incidence, base-cap, or query-cap batch. -/
def selectorHighOwnerEventTriplesBody : Stmt :=
  .for 7 (v 2) (
    .set 8 (v 0 +' k 2 *' v 7) ;;
    .set 9 (v 1 +' k 3 *' v 7) ;;
    .set 10 (v 4 +' v 6 *' M (v 8)) ;;
    .set 11 (v 5 +' v 6 *' M (v 8 +' k 1)) ;;
    .store (v 9) (v 3) ;;
    .store (v 9 +' k 1) (v 10) ;;
    .store (v 9 +' k 2) (v 11)) ;;
  .set 0 (k 0)




structure SelectorHighOwnerEventRankBatch where
  src : ℕ
  count : ℕ
  queryBase : ℕ
  baseBase : ℕ
  qRank : ℕ → ℕ
  bRank : ℕ → ℕ

def SelectorHighOwnerEventRankBatch.args (b : SelectorHighOwnerEventRankBatch) : List ℤ :=
  [b.src,b.count,b.queryBase,b.baseBase]

def SelectorHighOwnerEventRankBatch.q (b : SelectorHighOwnerEventRankBatch) (size i : ℕ) :=
  b.queryBase+size*b.qRank i

def SelectorHighOwnerEventRankBatch.b (b : SelectorHighOwnerEventRankBatch) (size i : ℕ) :=
  b.baseBase+size*b.bRank i

def SelectorHighOwnerEventRankBatch.Read (b : SelectorHighOwnerEventRankBatch) (mem : ℕ → ℤ) : Prop :=
  ∀ i < b.count, mem (b.src+2*i) = (b.qRank i : ℤ) ∧ mem (b.src+2*i+1) = (b.bRank i : ℤ)

structure SelectorHighOwnerEventRankBatch.Ready (b : SelectorHighOwnerEventRankBatch)
    (lim : Limits) (dst total size : ℕ) : Prop where
  input : b.src+2*b.count ≤ lim.space
  query : b.queryBase ≤ lim.space
  base : b.baseBase ≤ lim.space
  split : Apart b.src (2*b.count) dst (3*total)
  ranks : ∀ i < b.count, (b.qRank i : ℤ) ≤ lim.word ∧ (b.bRank i : ℤ) ≤ lim.word
  addresses : ∀ i < b.count, b.q size i ≤ lim.space ∧ b.b size i ≤ lim.space

def SelectorHighOwnerEventRankBatch.Written (b : SelectorHighOwnerEventRankBatch)
    (mem : ℕ → ℤ) (dst size tag : ℕ) : Prop :=
  ∀ i < b.count, Seg mem (dst+3*i) [tag,b.q size i,b.b size i]



/-- Emit the three event kinds in consecutive source intervals. Existing
rank producers may furnish the three disjoint input streams in any order. -/
def selectorHighOwnerEventTriplesAllBody (pBatch : ℕ) : Stmt :=
  .call pBatch [v 2,v 0,v 3,k 0,v 4,v 5,v 1] 14 ;;
  .set 15 (v 0 +' k 3 *' v 3) ;;
  .call pBatch [v 6,v 15,v 7,k 1,v 8,v 9,v 1] 14 ;;
  .set 15 (v 15 +' k 3 *' v 7) ;;
  .call pBatch [v 10,v 15,v 11,k 2,v 12,v 13,v 1] 0


/-- Map a global event index to its batch and local rank-pair index. -/
def selectorHighOwnerEventRankBatchAt
    (cover base query : SelectorHighOwnerEventRankBatch) (i : ℕ) :=
  if i < cover.count then (cover,i)
  else if i < cover.count+base.count then (base,i-cover.count)
  else (query,i-(cover.count+base.count))


/-- Interpret the physical incidence and cap batches as one semantic
event sequence, in the order their native writer uses. -/
def selectorHighOwnerEventsOfRankBatches {size : ℕ}
    (cover base query : SelectorHighOwnerEventRankBatch)
    (coverQ coverB baseB queryQ : ℕ → SelectorHighOwnerLabelWord size)
    (i : ℕ) : SelectorHighOwnerLabelEvent size :=
  if i < cover.count then .inl (coverQ (cover.qRank i),coverB (cover.bRank i))
  else if i < cover.count+base.count then .inr (.inl (baseB (base.bRank (i-cover.count))))
  else .inr (.inr (queryQ (query.qRank (i-(cover.count+base.count)))))


/-- Emit event triples and immediately consume them in the descriptor
and candidate/event table passes. -/
def selectorHighOwnerEventTriplesThenInputBody (pTriples pInput : ℕ) : Stmt :=
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 26 ;;
  .call pInput [v 14,v 0,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25] 0


/-- Generate the two cap streams by listing their catalog ranks. The
base-cap query address comes from the single zero word. The query-cap
pair points twice to the same query catalog row. -/
def selectorHighOwnerCapRankPairsBody : Stmt :=
  .for 3 (v 1) (
    .set 4 (v 0 +' k 2 *' v 3) ;;
    .store (v 4) (v 2 *' v 3) ;;
    .store (v 4 +' k 1) (v 3)) ;;
  .set 0 (k 0)

def selectorHighOwnerCapRankBatch (src count queryBase baseBase : ℕ) (queryCap : Bool) :
    SelectorHighOwnerEventRankBatch :=
  { src, count, queryBase, baseBase, qRank := fun i => if queryCap then i else 0, bRank := id }


def selectorHighOwnerCapRankStreamsBody (pRanks : ℕ) : Stmt :=
  .call pRanks [v 0,v 1,k 0] 4 ;;
  .call pRanks [v 2,v 3,k 1] 0



/-- Generate both cap streams before emitting the descriptor source,
using the same argument frame as the event-triple writer. -/
def selectorHighOwnerCapsThenTriplesBody (pCaps pTriples : ℕ) : Stmt :=
  .call pCaps [v 6,v 7,v 10,v 11] 14 ;;
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Candidate callback ABI [query rank, base rank, context, sampled ordinal].
The context stores size, the three decoded tables, label codes, quotas,
and the rejection sentinel. -/
def selectorHighOwnerLabelLaunchBody (pQuota : ℕ) : Stmt :=
  .set 4 (M (v 2)) ;;
  .set 5 (M (v 2 +' k 1) +' v 0 *' v 4) ;;
  .set 6 (M (v 2 +' k 2) +' v 1 *' v 4) ;;
  .set 7 (M (v 2 +' k 3) +' v 3 *' v 4) ;;
  .set 8 (M (M (v 2 +' k 4) +' v 3)) ;;
  .call pQuota [v 4,v 5,v 6,v 7,M (v 2 +' k 5),M (v 2 +' k 6),v 8,M (v 2 +' k 7)] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Filter the authenticated incidence rank pairs in their existing order.
The read-only gate returns one for an eligible pair and zero otherwise. -/
def selectorHighOwnerCoverStreamBody (pTest : ℕ) : Stmt :=
  .for 4 (v 1) (
    .call pTest [v 4,v 3] 6 ;;
    .ite (v 6 =' k 0) .skip
      (.store (v 2 +' k 2 *' v 5) (M (v 0 +' k 2 *' v 4)) ;;
       .store (v 2 +' k 2 *' v 5 +' k 1) (M (v 0 +' k 2 *' v 4 +' k 1)) ;;
       .set 5 (v 5 +' k 1))) ;;
  .set 0 (v 5)

def selectorHighOwnerCoverFlag (eligible : ℕ → Bool) (i : ℕ) : ℤ :=
  if eligible i then 1 else 0

def selectorHighOwnerCoverPrefix (eligible : ℕ → Bool) :=
  selectorLowLocalSupportCount (selectorHighOwnerCoverFlag eligible)


theorem selectorHighOwnerCoverPrefix_step {eligible : ℕ → Bool} {i : ℕ}
    (hi : eligible i = true) :
    selectorHighOwnerCoverPrefix eligible (i+1) = selectorHighOwnerCoverPrefix eligible i+1 := by
  simp [selectorHighOwnerCoverPrefix,selectorLowLocalSupportCount,selectorHighOwnerCoverFlag,hi]

noncomputable def selectorHighOwnerCoverIndex (eligible : ℕ → Bool) (n : ℕ) :
    {i : Fin n // eligible i.val = true} ≃ Fin (selectorHighOwnerCoverPrefix eligible n) := by
  let sz := selectorHighOwnerCoverPrefix eligible
  have hMono : Monotone sz := selectorLowLocalSupportCount_mono _
  let f (i : {i : Fin n // eligible i.val = true}) : Fin (sz n) :=
    ⟨sz i.val.val,by
      have hLE : sz (i.val.val+1) ≤ sz n := hMono (Nat.succ_le_of_lt i.val.isLt)
      have hStep : sz (i.val.val+1) = sz i.val.val+1 := selectorHighOwnerCoverPrefix_step i.property
      rw [hStep] at hLE
      exact Nat.lt_of_succ_le hLE⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro i j hij
    have hEq : sz i.val.val = sz j.val.val := congrArg Fin.val hij
    apply Subtype.ext
    apply Fin.ext
    apply le_antisymm
    · by_contra! hn
      have hLE : sz (j.val.val+1) ≤ sz i.val.val := hMono (Nat.succ_le_of_lt hn)
      have hStep : sz (j.val.val+1) = sz j.val.val+1 := selectorHighOwnerCoverPrefix_step j.property
      rw [hStep] at hLE
      exact (Nat.ne_of_lt (Nat.lt_of_succ_le hLE)) hEq.symm
    · by_contra! hn
      have hLE : sz (i.val.val+1) ≤ sz j.val.val := hMono (Nat.succ_le_of_lt hn)
      have hStep : sz (i.val.val+1) = sz i.val.val+1 := selectorHighOwnerCoverPrefix_step i.property
      rw [hStep] at hLE
      exact (Nat.ne_of_lt (Nat.lt_of_succ_le hLE)) hEq
  · intro j
    obtain ⟨i,hi,hw,hPos⟩ := selectorLowLocalSupportCount_covers
      (selectorHighOwnerCoverFlag eligible) n j.val j.isLt
    have hTrue : eligible i = true := by cases h : eligible i <;> simp_all [selectorHighOwnerCoverFlag]
    exact ⟨⟨⟨i,hi⟩,hTrue⟩,Fin.ext hPos⟩

noncomputable def selectorHighOwnerFilteredRankBatch (src n queryBase baseBase : ℕ)
    (qRank bRank : ℕ → ℕ) (eligible : ℕ → Bool) : SelectorHighOwnerEventRankBatch :=
  let read (rank : ℕ → ℕ) (i : ℕ) :=
    if hi : i < selectorHighOwnerCoverPrefix eligible n then
      rank ((selectorHighOwnerCoverIndex eligible n).symm ⟨i,hi⟩).val.val
    else 0
  { src, count := selectorHighOwnerCoverPrefix eligible n, queryBase, baseBase,
    qRank := read qRank, bRank := read bRank }


/-- Resolve an occurrence index to its two rank words and reuse the
native single-mask quota checker for the keep decision. -/
def selectorHighOwnerCoverMaskGateBody (pLaunch : ℕ) : Stmt :=
  .set 2 (M (v 1) +' k 2 *' v 0) ;;
  .call pLaunch [M (v 2),M (v 2 +' k 1),M (v 1 +' k 1),k 0] 0






/-- Pass the runtime cover count directly to the verified event-input
producer. Local three is filled by the compactor before the second call. -/
def selectorHighOwnerCoverThenTriplesBody (pCover pTriples : ℕ) : Stmt :=
  .call pCover [v 14,v 15,v 2,v 16] 3 ;;
  .call pTriples [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0


def selectorHighOwnerCSRRankPair {rows groups : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : ℕ) : ℕ × ℕ :=
  if hi : i < (ownerRouteIncidences route).length then
    let pair := (ownerRouteIncidenceVector route).get ⟨i,hi⟩
    (pair.1.val,pair.2.val)
  else (0,0)



/-- The cover filter reads the occurrence count from the final CSR
pointer. This keeps its loop bound tied to the actual emitter input. -/
def selectorHighOwnerCoverCSRThenFilterBody (pEmit pFilter : ℕ) : Stmt :=
  .call pEmit [v 0,v 1,v 2,v 3] 7 ;;
  .call pFilter [v 4,M (v 1 +' v 0),v 5,v 6] 0





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The native CSR stream lists each routed request/owner pair exactly once. -/
noncomputable def ownerRouteIncidencePairEquiv {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) :
    Fin (ownerRouteIncidences route).length ≃ Σ q : Fin rows, ↥(route q) := by
  let erase : (Σ q : Fin rows, ↥(route q)) → Fin rows × Fin groups :=
    fun x => (x.1, x.2.val)
  have erase_inj : Function.Injective erase := by
    rintro ⟨q,g⟩ ⟨q',g'⟩ h
    have eq : q = q' := congrArg Prod.fst h
    subst q'
    have eqg : g = g' := Subtype.ext (congrArg Prod.snd h)
    subst g'
    rfl
  let lift : Fin (ownerRouteIncidences route).length → Σ q : Fin rows, ↥(route q) :=
    fun i =>
      let p := (ownerRouteIncidences route).get i
      ⟨p.1, ⟨p.2, (ownerRouteIncidences_mem route _ _).mp
        (List.mem_iff_get.mpr ⟨i, rfl⟩)⟩⟩
  have get_eq (i : Fin (ownerRouteIncidences route).length) :
      erase (lift i) = (ownerRouteIncidences route).get i := by
    rfl
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro i j h
    have he := congrArg erase h
    rw [get_eq, get_eq] at he
    exact (ownerRouteIncidences_nodup route).get_inj_iff.mp he
  · rintro ⟨q,g⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((ownerRouteIncidences_mem route q g).mpr g.property)
    exact ⟨i, erase_inj (get_eq i |>.trans hi)⟩

/-- Scatter to a shared run cell partitions by the original requests in the
CSR stream before summing over their routed groups. -/
theorem selectorHighScatter_sum_ownerCSR {w total rows groups : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin rows → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    (targetOf : Fin rows → ℤ) (rowValue : (q : Fin rows) → ↥(route q) → ℤ)
    (hTarget : ∀ r, r.target = targetOf ((ownerRouteIncidencePairEquiv route) (scheduled r)).1)
    (hValue : ∀ r, r.value =
      rowValue ((ownerRouteIncidencePairEquiv route) (scheduled r)).1
        ((ownerRouteIncidencePairEquiv route) (scheduled r)).2)
    (z : ℤ) :
    (∑ j ∈ Finset.range total, (jobs j).contribution z) =
      ∑ q : {q : Fin rows // targetOf q = z}, ∑ g : ↥(route q.val), rowValue q.val g := by
  classical
  let e := scheduled.trans (ownerRouteIncidencePairEquiv route)
  let f : {r : SelectorScheduledRow (total := total) jobs // r.target = z} ≃
      {x : (Σ q : Fin rows, ↥(route q)) // targetOf x.1 = z} :=
    Equiv.subtypeEquiv e (fun r => by rw [hTarget r]; rfl)
  let g : {x : (Σ q : Fin rows, ↥(route q)) // targetOf x.1 = z} ≃
      Σ q : {q : Fin rows // targetOf q = z}, ↥(route q.val) :=
    { toFun := fun ⟨⟨q,r⟩,hq⟩ => ⟨⟨q,hq⟩,r⟩
      invFun := fun ⟨⟨q,hq⟩,r⟩ => ⟨⟨q,r⟩,hq⟩
      left_inv := by rintro ⟨⟨q,r⟩,hq⟩; rfl
      right_inv := by rintro ⟨⟨q,hq⟩,r⟩; rfl }
  rw [selectorHighScatter_sum]
  calc
    _ = ∑ x : Σ q : {q : Fin rows // targetOf q = z}, ↥(route q.val), rowValue x.1.val x.2 :=
      Fintype.sum_equiv (f.trans g) _ _ (fun r => hValue r.val)
    _ = _ := Fintype.sum_sigma _


theorem ownerRouteIncidencePairEquiv_record {rows groups : ℕ}
    (route : Fin rows → Finset (Fin groups)) (i : Fin (ownerRouteIncidences route).length) :
    selectorHighOwnerCSRRankPair route i =
      (((ownerRouteIncidencePairEquiv route) i).1.val,
        ((ownerRouteIncidencePairEquiv route) i).2.val.val) := by
  simp only [selectorHighOwnerCSRRankPair, dif_pos i.isLt]
  rfl

/-- The high scatter uses the same singleton-shift slab addresses as the
count loop, while retaining the original shifts in its routed rows. -/
def selectorHighSignedRunTarget {requests dim : ℕ} (hi : ℕ)
    (run : Fin requests × Fin (2*dim+1)) : ℤ :=
  selectorHighCountRunCell hi run.1 (0 : Fin 1) (0 : Fin 1) run.2

theorem selectorHighSignedRunTarget_injective {requests dim : ℕ} (hi : ℕ) :
    Function.Injective (selectorHighSignedRunTarget (requests := requests) (dim := dim) hi) := by
  intro a b he
  have hnat : selectorHighCountRunCell hi a.1 (0 : Fin 1) (0 : Fin 1) a.2 =
      selectorHighCountRunCell hi b.1 (0 : Fin 1) (0 : Fin 1) b.2 := by
    unfold selectorHighSignedRunTarget at he
    exact_mod_cast he
  have h := Nat.add_left_cancel (by
    simpa [selectorHighCountRunCell, selectorTranslatedRunRank_val, Nat.add_assoc] using hnat :
    hi+(a.1.val*(2*dim+1)+a.2.val) = hi+(b.1.val*(2*dim+1)+b.2.val))
  apply (finProdFinEquiv (m := requests) (n := 2*dim+1)).injective
  apply Fin.ext
  change a.2.val+(2*dim+1)*a.1.val = b.2.val+(2*dim+1)*b.1.val
  simpa [Nat.add_comm, Nat.mul_comm] using h


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp

/-- A complete traversal of the clipped tiles enumerates each canonical
CSR occurrence and column exactly once. -/
def selectorOwnerRaggedRowMajorCoverage {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows route) columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let arrange := selectorGroupedRaggedTileEquiv (selectorOwnerGroupRows route)
    columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaProdDistrib (fun g => Fin (selectorOwnerGroupRows route g)) (Fin columns)).symm.trans
    (Equiv.prodCongr (selectorOwnerGroupIncidenceEquiv route) (Equiv.refl _))
  let row := fun job : Fin total => let t := tiles job
    (finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (selectorOwnerGroupRows route t.1)
      columns (tileRows t.1) (tileColumns t.1) t.2)
  ((Equiv.sigmaCongr tiles row).trans arrange.symm).trans owner


/-- A shift batch with one selected job column covers exactly the native
owner incidence stream. -/
def selectorOwnerRaggedSingleColumnCoverage {w total requests groups : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (tileRows tileColumns : Fin groups → ℕ)
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃
      SelectorGroupedTileKey (selectorOwnerGroupRows route) 1 tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count =
        selectorTileLiveLength (selectorOwnerGroupRows route t.1) (tileRows t.1) t.2.1.val *
          selectorTileLiveLength 1 (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length :=
  (selectorOwnerRaggedRowMajorCoverage jobs route tileRows tileColumns hRows hCols tiles hCount).trans
    { toFun := Prod.fst
      invFun := fun i => (i,0)
      left_inv := by intro p; exact Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ => rfl }


/-- In a shift-local CSR namespace, the router's emitted request ordinal
already is the signed-run offset in the common output slab. -/
theorem selectorHighJobRouteReady_signedRunTarget
    {w total requests groups dim : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (hi : ℕ)
    (route : Fin (requests*(2*dim+1)) → Finset (Fin groups))
    (scheduled : SelectorScheduledRow (total := total) jobs ≃ Fin (ownerRouteIncidences route).length)
    {lim : Light.Limits} (mem : Fin total → ℕ → ℤ)
    (hBase : ∀ t : Fin total, (jobs t.val).scatter.base = (hi : ℤ))
    (hReady : ∀ t : Fin total, SelectorHighJobRouteReady (jobs t.val) lim (mem t))
    (hRouted : ∀ r : SelectorScheduledRow (total := total) jobs,
      mem r.1 ((jobs r.1.val).ids+r.2.val).toNat =
        (((ownerRouteIncidenceVector route).get (scheduled r)).1.val : ℤ))
    (r : SelectorScheduledRow (total := total) jobs) :
    r.target = selectorHighSignedRunTarget hi
      (finProdFinEquiv.symm ((ownerRouteIncidenceVector route).get (scheduled r)).1) := by
  let k := ((ownerRouteIncidenceVector route).get (scheduled r)).1
  let p := (finProdFinEquiv (m := requests) (n := 2*dim+1)).symm k
  have hIndex : p.1.val*(2*dim+1)+p.2.val = k.val := by
    have he := congrArg Fin.val
      ((finProdFinEquiv (m := requests) (n := 2*dim+1)).apply_symm_apply k)
    change p.2.val+(2*dim+1)*p.1.val = k.val at he
    rw [Nat.mul_comm p.1.val, Nat.add_comm]
    exact he
  change (jobs r.1.val).scatter.base+(jobs r.1.val).request r.2.val =
    selectorHighSignedRunTarget hi p
  have hID : (jobs r.1.val).request r.2.val = (k.val : ℤ) :=
    ((hReady r.1).1 _ r.2.isLt).2.symm.trans (hRouted r)
  rw [hBase, hID, selectorHighSignedRunTarget, selectorHighCountRunCell,
    selectorTranslatedRunRank_val]
  simp only [Fin.val_zero, zero_mul, zero_add, one_mul, Nat.add_assoc]
  rw [hIndex, Nat.cast_add]



/-- Row-major decoding using the actual position-to-incidence decoder
of each stable bucket, so no agreement with an independent bucket order
is needed. -/
def selectorHighSortedOwnerTileCoverage {w total requests groups columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (route : Fin requests → Finset (Fin groups))
    (rows tileRows tileColumns : Fin groups → ℕ)
    (physical : ∀ g, Fin (rows g) ≃
      {i : Fin (ownerRouteIncidences route).length // ((ownerRouteIncidenceVector route).get i).2 = g})
    (hRows : ∀ g, 0 < tileRows g) (hCols : ∀ g, 0 < tileColumns g)
    (tiles : Fin total ≃ SelectorGroupedTileKey rows columns tileRows tileColumns)
    (hCount : ∀ job : Fin total, let t := tiles job
      (jobs job.val).b.count = selectorTileLiveLength (rows t.1) (tileRows t.1) t.2.1.val *
        selectorTileLiveLength columns (tileColumns t.1) t.2.2.val) :
    SelectorScheduledRow (total := total) jobs ≃
      Fin (ownerRouteIncidences route).length × Fin columns :=
  let tag := fun i => ((ownerRouteIncidenceVector route).get i).2
  let arrange := selectorGroupedRaggedTileEquiv rows columns tileRows tileColumns hRows hCols
  let owner := (Equiv.sigmaCongrRight physical).trans (Equiv.sigmaFiberEquiv tag)
  let row := fun job : Fin total => let t := tiles job
    (finCongr (hCount job)).trans (selectorLiveTileRowMajorEquiv (rows t.1)
      columns (tileRows t.1) (tileColumns t.1) t.2)
  ((Equiv.sigmaCongr tiles row).trans arrange.symm).trans
    ((Equiv.sigmaProdDistrib (fun g => Fin (rows g)) (Fin columns)).symm.trans
      (Equiv.prodCongr owner (Equiv.refl _)))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Load the next occupied key/count and its sorted source segment.
The dense configuration tables are read by tile key, while the raw
dispatch row is written by compact ordinal. Shared context:
`[keys,sizes,prefixPtr,sortedIds,routeConfigs,arenaConfigs,dispatchBase,leftArgs,rightArgs]`. -/
def selectorLowGroupedOccupiedJobBody (pReady : ℕ) : Stmt :=
  .set 2 (M (M (v 0) +' v 1)) ;;
  .set 3 (M (M (v 0 +' k 1) +' v 1)) ;;
  .set 4 (M (v 0 +' k 3) +' M (M (v 0 +' k 2) +' v 2)) ;;
  .call pReady [M (v 0 +' k 4),v 2,v 4,v 3,M (v 0 +' k 5) +' k 18 *' v 2,
    M (v 0 +' k 6),v 1,M (v 0 +' k 7) +' k 18 *' v 2,M (v 0 +' k 8) +' k 13 *' v 2] 0


/-- Visit occupied keys by compact ordinal. The callback may preserve
all previous tensor operands in addition to their descriptor rows. -/
def selectorLowGroupedOccupiedSweepBody (pJob : ℕ) : Stmt :=
  .set 2 (k 0) ;;
  .while (v 2 <' v 1) (
    .call pJob [v 0,v 2,k 0] 3 ;;
    .set 2 (v 2 +' k 1))

def selectorLowGroupedOccupiedSweepTime (count : ℕ) (fuel : ℕ → ℕ) : ℕ :=
  (∑ j ∈ Finset.range count, (fuel j+50))+15


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler EndStatement ThreeSumApsp.WordRam
open scoped BigOperators




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler EndStatement
open scoped BigOperators

/-- Each nonpadding bank cell corresponds to exactly one live request.
Empty cells represent padded coefficients and stay zero. -/
structure SelectorLowBankOwnership {w : ℕ} (jobs : ℕ → SelectorTileScheduledJob w)
    (total bank length : ℕ) (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ) : Prop where
  source : ∀ b < length, ∀ j r, owner b = some (j,r) →
    j < total ∧ r < (jobs j).b.count ∧ value b = (jobs j).b.value r
  padding : ∀ b < length, owner b = none → value b = 0
  target : ∀ b < length, ∀ j < total, ∀ r < (jobs j).b.count,
    ((bank+b : ℕ) : ℤ) = (jobs j).scatter.base+(jobs j).request r ↔ owner b = some (j,r)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open EndStatement Light Light.Compiler ThreeSumApsp.WordRam

/-- Clear a positive interval. Cells 0 and 1 are the cursor and the
negative number of words remaining. The compiler's permanent constants
supply zero, increment, and the unconditional branch. -/
def selectorLowRawClearRange (entry : ℕ) : List Instr :=
  [.bltz 1 (entry+2), .bltz cNEG (entry+6), .store 0 cZERO,
    .add 0 0 cONE, .add 1 1 cONE, .bltz cNEG entry]

@[simp] theorem selectorLowRawClearRange_length (entry : ℕ) :
    (selectorLowRawClearRange entry).length = 6 := rfl







/-- Clear the fixed low mailbox after the suffix pass, including its cursor
and count registers. -/
def selectorLowRawClearRegisters (regs : List ℤ) : List Instr :=
  regs.map (fun z => .sub z z z)


def selectorLowRawMailboxRegisters : List ℤ := (List.range 81).map Nat.cast

def selectorRawWorkspaceCleanup (mailbox entry : ℕ) (ptrCell countCell : ℤ) : List Instr :=
  [.add 0 ptrCell cZERO,.add 1 countCell cZERO] ++
    selectorLowRawClearRange (entry+2) ++ selectorLowRawClearRegisters ((List.range mailbox).map Nat.cast)

@[simp] theorem selectorRawWorkspaceCleanup_length (mailbox entry : ℕ) (ptrCell countCell : ℤ) :
    (selectorRawWorkspaceCleanup mailbox entry ptrCell countCell).length = mailbox+8 := by
  simp [selectorRawWorkspaceCleanup,selectorLowRawClearRegisters]
  omega


def selectorLowRawCleanup (entry : ℕ) (ptrCell countCell : ℤ) : List Instr :=
  selectorRawWorkspaceCleanup 81 entry ptrCell countCell

@[simp] theorem selectorLowRawCleanup_length (entry : ℕ) (ptrCell countCell : ℤ) :
    (selectorLowRawCleanup entry ptrCell countCell).length = 89 := rfl



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open EndStatement Light Light.Compiler ThreeSumApsp.WordRam

/-- The relay leaves the next row address in cell 77. The preceding word
points to the current companion record, whose last two words hold the
arena start and the negated number of arena words. -/
def selectorHighLoadCleanupBounds : List Instr :=
  [.add 0 77 cNEG, .load 0 0, .add 1 0 (cPool 7), .add 0 0 (cPool 6),
    .load 1 1, .load 0 0]


/-- Read and reclaim the current tile's arena using its companion record.
The loader only changes the two registers consumed by the interval loop. -/
def selectorHighPackedArenaCleanup (entry : ℕ) : List Instr :=
  selectorHighLoadCleanupBounds ++ selectorRawWorkspaceCleanup 77 (entry+6) 0 1

@[simp] theorem selectorHighPackedArenaCleanup_length (entry : ℕ) :
    (selectorHighPackedArenaCleanup entry).length = 91 := by
  simp [selectorHighPackedArenaCleanup,selectorHighLoadCleanupBounds]



/-- The caller-resident row link and the two packed cleanup arguments. -/
structure SelectorHighCleanupReady {w : ℕ} (J : SelectorTileScheduledJob w)
    (m : ℤ → BitVec w) (row : ℤ) (record cut stop : ℕ) : Prop where
  rowLower : 81 ≤ row
  recordLower : 81 ≤ record
  rowFit : InRange w (row+10)
  ptrFit : InRange w ((record : ℤ)+6)
  countFit : InRange w ((record : ℤ)+7)
  linkCaller : J.b.RuntimeCallerCell J.p.start (row+10)
  ptrCaller : J.b.RuntimeCallerCell J.p.start ((record : ℤ)+6)
  countCaller : J.b.RuntimeCallerCell J.p.start ((record : ℤ)+7)
  link : m (row+10) = BitVec.ofInt w record
  ptr : m ((record : ℤ)+6) = BitVec.ofInt w cut
  count : m ((record : ℤ)+7) = BitVec.ofInt w (-(↑(stop-cut) : ℤ))






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate


/-- Transfer an executable grouped cost from the exact padded local
scale to the two saved trial exponents. Startup can spend the
descendant inventory allowance, while reads keep their original rate. -/
theorem selectorHighProductGroupedCost_of_modulusBound_le
    {x : OracleInst} {cost : ℝ} (hp : 0 < x.p) (index : ℕ)
    (phase A startup reads δ ε Cs Us Ur C : ℝ)
    (hn : 1 ≤ x.n) (hBlock : x.s = fullFoldWitnessBlock x.n)
    (hPhase : 0 ≤ phase) (hA : 1 ≤ A) (hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hδcap : δ+ε ≤ 1/10^10)
    (hStartPos : 0 ≤ startup+δ) (hReadPos : 0 ≤ reads+δ)
    (hStart : startup ≤ savedHighProductStartupBudget) (hRead : reads ≤ savedHighSparseReadBudget) :
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(ε-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) →
    cost ≤ C*(Us*D^(startup+δ)+Ur*D^(reads+δ)) →
    cost ≤ C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  intro D hUs hUr hBound
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hUsScaled : Us*D^(-ε) ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(-savedHighProductPrimeGain) := by
    have h := mul_le_mul_of_nonneg_right hUs (Real.rpow_nonneg hDpos.le (-ε))
    rw [mul_assoc _ (D^(ε-savedHighProductPrimeGain)), ← Real.rpow_add hDpos,
      show ε-savedHighProductPrimeGain+ -ε = -savedHighProductPrimeGain by ring] at h
    exact h
  have hReadBudget : reads-ε ≤ savedHighSparseReadBudget := by
    change reads ≤ _ at hRead
    linarith only [hRead,hε]
  have hStartNonneg : 0 ≤ startup+(δ+ε) := by
    change 0 ≤ startup+δ at hStartPos
    linarith only [hStartPos,hε]
  have eStartup : (Us*D^(-ε))*D^(startup+(δ+ε)) = Us*D^(startup+δ) := by
    rw [mul_assoc, ← Real.rpow_add hDpos, show -ε+(startup+(δ+ε)) = startup+δ by ring]
  have eReads : reads-ε+(δ+ε) = reads+δ := by ring
  have hTrial := selectorHighProductTrialShape_of_modulusBound_le (index := index) hn hp hBlock phase A
    hPhase hA hP startup (reads-ε) (δ+ε) Cs (Us*D^(-ε)) Ur
    hCs hStartNonneg (by rw [eReads]; exact hReadPos) hStart hReadBudget hδcap hUsScaled hUr
  change (Us*D^(-ε))*D^(startup+(δ+ε))+Ur*D^(reads-ε+(δ+ε)) ≤ _ at hTrial
  rw [eStartup,eReads] at hTrial
  exact hBound.trans (mul_le_mul_of_nonneg_left hTrial hC)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate


/-- Turn the joint core bound into two natural-valued host ledger entries
without charging the same fuel twice. Rounding adds at most one to each bound. -/
theorem selectorHighProductHostCore_split {core : ℕ} {startup reads : ℝ}
    (hStartup : 0 ≤ startup) (hReads : 0 ≤ reads)
    (hCore : (core : ℝ) ≤ startup+reads) :
    ∃ startupFuel readFuel : ℕ, startupFuel+readFuel = core ∧
      (startupFuel : ℝ) ≤ startup+1 ∧ (readFuel : ℝ) ≤ reads+1 := by
  let S := ⌈startup⌉₊
  let R := ⌈reads⌉₊
  have hRounded : core ≤ S+R := by
    exact_mod_cast hCore.trans (add_le_add (Nat.le_ceil startup) (Nat.le_ceil reads))
  let s := min core S
  have hS : s ≤ S := min_le_right _ _
  have hs : s ≤ core := min_le_left _ _
  have hR : core-s ≤ R := by
    unfold s
    omega
  refine ⟨s,core-s,by omega,?_,?_⟩
  · exact (Nat.cast_le.mpr hS).trans (Nat.ceil_lt_add_one hStartup).le
  · exact (Nat.cast_le.mpr hR).trans (Nat.ceil_lt_add_one hReads).le

/-- The saved host rates absorb the conversion from the real joint bound
to natural fuel entries with a uniform increment of the coefficient. -/
theorem selectorHighProductHostCore_split_saved {n core : ℕ} {phase K : ℝ}
    (hn : 1 ≤ n) (hPhase : 0 ≤ phase) (hK : 0 ≤ K)
    (hCore : (core : ℝ) ≤
      K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
      K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12))) :
    ∃ startupFuel readFuel : ℕ, startupFuel+readFuel = core ∧
      (startupFuel : ℝ) ≤ (K+1)*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12)) ∧
      (readFuel : ℝ) ≤ (K+1)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hStartBudget : 0 ≤ savedHighProductStartupBudget := by
    unfold savedHighProductStartupBudget
    exact_mod_cast (by decide +kernel : (0 : ℚ) ≤ _)
  have hStart : 0 ≤ savedHighProductPerTrialStartupExponent phase := by
    refine le_trans ?_ (savedHighProductStartupExponent_le phase 0 0 hPhase hStartBudget (by norm_num))
    rw [add_zero]
    change 0 ≤ 3-fullFoldWitnessBlockExponent+phase-
      (fullFoldWitnessBlockExponent+phase)*savedHighProductPrimeGain+(fullFoldWitnessBlockExponent+phase)*0
    have hg := mul_le_mul_of_nonneg_left savedHighProductPrimeGain_le_one (add_nonneg hb hPhase)
    norm_num [fullFoldWitnessBlockExponent] at hg ⊢
    linarith only [hg]
  have hRead : 0 ≤ savedHighSparsePerTrialReadExponent phase := by
    refine le_trans ?_ (savedHighSparseRowsExponent_le_read phase hPhase)
    norm_num [fullFoldWitnessBlockExponent]
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs := Real.one_le_rpow hnR (add_nonneg hStart (by norm_num : (0 : ℝ) ≤ 1/(2*10^12)))
  have hr := Real.one_le_rpow hnR (add_nonneg hRead (by norm_num : (0 : ℝ) ≤ 1/(2*10^12)))
  obtain ⟨s,r,hEq,hS,hR⟩ := selectorHighProductHostCore_split
    (mul_nonneg hK (zero_le_one.trans hs)) (mul_nonneg hK (zero_le_one.trans hr)) hCore
  refine ⟨s,r,hEq,hS.trans ?_,hR.trans ?_⟩
  · rw [add_mul,one_mul]
    exact add_le_add_right hs _
  · rw [add_mul,one_mul]
    exact add_le_add_right hr _

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The raw row bank injects into the same cap-constrained rank space
used by the dictionary schedule. -/
theorem selectorHighDictionaryRawRows_le_cappedCount {L : ℕ} {G : Type*}
    (sites : G → Finset (Fin (L+L))) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin (L+L)) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) :
    12^L ≤ ∑ code, alignedMaskBlockSize sites cap code := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  let raw := selectorHighDictionaryRawOrder L firstNormal
  let enc := selectorHighDictionaryRawEncoding sites cap (selectorHighDictionaryHalfNormal L firstNormal)
  let f := rank ∘ enc ∘ raw
  have hf : Function.Injective f :=
    rank.injective.comp (enc.injective.comp raw.injective)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The exact composed fuel of the power, descriptor, raw-row,
rank-map, and seed-scatter calls. -/
def selectorHighDictionaryPoweredSeedTime (L V bits binLen capLen operandFuel : ℕ)
    (firstNormal : Bool) : ℕ :=
  selectorHighDictionaryRawPowersTime L binLen +
    (selectorHighDictionaryRawDescriptorsTime (12^L) +
      (selectorHighDictionaryRawRowsTime (selectorHighDictionaryRawRadix firstNormal^L)
          (selectorHighDictionaryRawRadix (!firstNormal)^L)
          (selectorHighDictionaryRawRowTime L V bits) +
        selectorHighDictionarySeedMappedTime (L+L) capLen (12^L) operandFuel +115) +125) +160





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate




theorem oracleLightLCMSeedEntryTime_le {H count w : ℕ} (hw : 1 ≤ w)
    (hH : H ≤ 6*w) :
    oracleLightLCMSeedEntryTime H count ≤ 5000000*(count+1)*w^4 := by
  have hSize : H+1 ≤ 7*w := by omega
  have hCube := Nat.pow_le_pow_left hSize 3
  have hWeight := Nat.mul_le_mul hSize (Nat.add_le_add_right (Nat.mul_le_mul_left 2000 hCube) 60)
  have hw4 : 0 < w^4 := by positivity
  have hwBound : w ≤ w^4 := by
    rw [pow_succ]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  calc
    _ ≤ (7*w)*(2000*(7*w)^3+60)+20+(70*count+20)+55 := by
      unfold oracleLightLCMSeedEntryTime oracleLightLCMWeightSweepTime selectorHighRedistributionSeedSweepTime
      exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hWeight 20) _) 55
    _ = 4802000*w^4+420*w+(70*count+95) := by ring
    _ ≤ 4802000*w^4+420*w^4+(70*count+95)*w^4 := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 420 hwBound) _)
        (Nat.le_mul_of_pos_right _ hw4)
    _ ≤ _ := by
      rw [← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (by omega)




/-- Runtime parameters for the physical dictionary phase of a host trial. -/
structure WalshHighDictionaryRuntime where
  index : ℕ
  levels : ℕ
  rankBound : ℕ
  rankBits : ℕ
  binaryLength : ℕ
  maskLevels : ℕ
  lookupBits : ℕ
  copies : ℕ
  privateCount : ℕ
  firstNormal : Bool
  readerOverhead : ℕ := 0

noncomputable def WalshHighDictionaryRuntime.fuel (cfg : WalshHighDictionaryRuntime)
    (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let M := (oracleUnitPackedLayout x cfg.index hp).middleBits
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  let cap := ⌊(1-8024864471460624/10^17 : ℝ)*(2*(M : ℝ))⌋₊
  let S := ∑ code, alignedMaskBlockSize
    (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => cap) code
  let W := selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M (L-M))
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) W
  walshNativeBlockCount x.n x.s*bands^2*cfg.copies*
    (selectorHighDictionaryOrientedLimitTablesTime (2*L)+
      selectorHighDictionaryScheduleTime (2*L) S cfg.levels cfg.rankBound cfg.rankBits+60+
      selectorHighDictionaryPoweredSeedTime L cfg.rankBound cfg.rankBits cfg.binaryLength S
        (walshConcreteLocatorWeightedTime M (L-M) cfg.maskLevels cfg.lookupBits+cfg.readerOverhead) cfg.firstNormal+
      ((2*Light.powTableTime (2*L)+62)+(walshDenseSweepTime S 45+106)+
        ((selectorHighZetaColumnStoreTime S+(244+oracleLightHighSeededZetaRecordTime 0+70))+
          (selectorHighZetaLinkScheduleTime (2*L) S cfg.levels cfg.rankBound cfg.rankBits+
            selectorHighZetaScheduleTime S (2*L)))+oracleLightLCMSeedEntryTime cfg.privateCount S))

def WalshHighDictionaryRuntime.Fits (cfg : WalshHighDictionaryRuntime) (x : OracleInst)
    (hp : 0 < x.p) (binScale maskScale bitScale extraScale : ℕ) : Prop :=
  let M := (oracleUnitPackedLayout x cfg.index hp).middleBits
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  cfg.levels ≤ 2*L+2 ∧ cfg.rankBound ≤ 4^(2*L) ∧ cfg.rankBits ≤ 2*(2*L)+1 ∧
    cfg.binaryLength ≤ binScale*(L+L+1) ∧ cfg.maskLevels ≤ maskScale*(L+1) ∧
    cfg.lookupBits ≤ bitScale*(L+1) ∧ cfg.copies ≤ 2*(2*L+1) ∧
    cfg.privateCount ≤ 6*(Nat.log 2 x.n+1) ∧ cfg.readerOverhead ≤ extraScale*(L+L+1)^3



/-- Add the dictionary and redistribution fuel to the host's existing
startup slot while retaining the charges and configuration of every other phase. -/
noncomputable def WalshHostOracleWork.withHighDictionary
    {Job : Type*} {degree slots n U : ℕ} {factors : List ℕ} {otherC routeC C : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (cfg : WalshHighDictionaryRuntime) (hC : 0 ≤ C)
    (hFuel : (cfg.fuel work.x work.modulus_pos : ℝ) ≤ C*(n : ℝ)^(
      savedHighProductPerTrialStartupExponent
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ))+1/(2*10^12))) :
    WalshHostOracleWork Job degree slots n U factors (otherC+C) routeC where
  __ := work
  other term := work.other term + if term.val = 4 then cfg.fuel work.x work.modulus_pos else 0
  other_priced term h₂ h₇ h₈ := by
    classical
    rw [Nat.cast_add,add_mul]
    refine add_le_add (work.other_priced term h₂ h₇ h₈) ?_
    split_ifs with h
    · have hterm : term = ⟨4, by simp [savedFullFoldPhaseSavings]⟩ := Fin.ext h
      subst term
      exact hFuel
    · exact_mod_cast (show (0 : ℝ) ≤ _ from mul_nonneg hC (Real.rpow_nonneg (by positivity) _))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter Light.Filter2 APSP.PriceCertificate

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Put the exact product fuel in the startup and read slots of the trial
ledger. The routing and quotient costs already in the read slot are retained. -/
theorem WalshHostOracleWork.addHighProductFuel
    {Job : Type*} {degree slots n U core : ℕ} {factors : List ℕ} {otherC routeC K : ℝ}
    (work : WalshHostOracleWork Job degree slots n U factors otherC routeC)
    (hn : 1 ≤ n) (hK : 0 ≤ K) :
    let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
    (core : ℝ) ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
      K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) →
    ∃ charged : WalshHostOracleWork Job degree slots n U factors (otherC+(K+1)) routeC,
      charged.fuel = work.fuel+core := by
  classical
  intro phase hCore
  have hPhase : 0 ≤ phase := by unfold phase fullFoldWitnessBlockExponent; positivity
  obtain ⟨startupFuel,readFuel,hSplit,hStartup,hRead⟩ :=
    selectorHighProductHostCore_split_saved hn hPhase hK hCore
  let startup : Fin (savedFullFoldPhaseSavings phase).length := ⟨4, by simp [savedFullFoldPhaseSavings]⟩
  let reads : Fin (savedFullFoldPhaseSavings phase).length := ⟨5, by simp [savedFullFoldPhaseSavings]⟩
  let extra (term : Fin (savedFullFoldPhaseSavings phase).length) : ℕ :=
    (if term = startup then startupFuel else 0)+(if term = reads then readFuel else 0)
  let charged : WalshHostOracleWork Job degree slots n U factors (otherC+(K+1)) routeC := {
    __ := work
    other := fun term => work.other term+extra term
    other_priced := by
      intro term h₂ h₇ h₈
      rw [Nat.cast_add,add_mul]
      refine add_le_add (work.other_priced term h₂ h₇ h₈) ?_
      by_cases hStart : term = startup
      · subst term
        have hDistinct : startup ≠ reads := by
          intro he
          have hv := congrArg Fin.val he
          change (4 : ℕ) = 5 at hv
          omega
        rw [show extra startup = startupFuel by simp [extra,hDistinct]]
        exact hStartup
      · by_cases hReadTerm : term = reads
        · subst term
          rw [show extra reads = readFuel by simp [extra,hStart]]
          exact hRead
        · simp only [extra,if_neg hStart,if_neg hReadTerm,Nat.zero_add,Nat.cast_zero]
          positivity }
  refine ⟨charged,?_⟩
  have hExtra : (∑ term, extra term) = core := by
    simp only [extra,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    exact hSplit
  unfold WalshHostOracleWork.fuel
  rw [← hExtra,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro term _
  have hSpecial (hs : term.val = 2 ∨ term.val = 7 ∨ term.val = 8) : extra term = 0 := by
    have hS : term ≠ startup := by
      intro he
      have hv := congrArg Fin.val he
      change term.val = 4 at hv
      omega
    have hR : term ≠ reads := by
      intro he
      have hv := congrArg Fin.val he
      change term.val = 5 at hv
      omega
    simp [extra,hS,hR]
  dsimp only [charged]
  by_cases h₂ : term.val = 2
  · simp only [if_pos h₂,hSpecial (Or.inl h₂),Nat.add_zero]
  · rw [if_neg h₂,if_neg h₂]
    by_cases h₅ : term.val = 5
    · rw [if_pos h₅,if_pos h₅]
      ac_rfl
    · rw [if_neg h₅,if_neg h₅]
      by_cases h₇ : term.val = 7
      · rw [if_pos h₇,if_pos h₇,hSpecial (Or.inr (Or.inl h₇)),Nat.add_zero]
      · rw [if_neg h₇,if_neg h₇]
        by_cases h₈ : term.val = 8
        · rw [if_pos h₈,if_pos h₈,hSpecial (Or.inr (Or.inr h₈)),Nat.add_zero]
        · rw [if_neg h₈,if_neg h₈]


/-- Feed a joint high-product estimate into the actual prime-scheduled
host ledger. The existing work can already include dictionary fuel. -/
theorem walshHostWorkBound_of_highProduct {Job : Type*} {time : List ℕ → ℕ}
    (hWork : ∀ threshold inflation degree : ℕ, 2 ≤ threshold → 1 ≤ inflation →
      ∃ (slots : ℕ) (otherC routeC K : ℝ),
        0 ≤ routeC ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
        ∀ U : ℕ, 1 ≤ U → 3*U ≤ n^degree →
        let s := fullFoldWitnessBlock n
        let floor := 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation (3*U) s
          fullFoldWitnessPrimeRounds)
        ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
          (∀ q ∈ factors, q ∈ foldedPrimePoolList floor) → factors.prod ≠ 1 →
          ∃ (work : WalshHostOracleWork Job degree slots n U factors otherC routeC) (core : ℕ),
            let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
            (core : ℝ) ≤ K*(n : ℝ)^(savedHighProductPerTrialStartupExponent phase+1/(2*10^12))+
              K*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase+1/(2*10^12)) ∧
            time [n,U,s,factors.prod] ≤ work.fuel+core) :
    WalshHostWorkBound Job time (fun p => p ≠ 1) := by
  intro threshold inflation degree hThreshold hInflation
  obtain ⟨slots,otherC,routeC,K,hRoute,hK,hWork⟩ :=
    hWork threshold inflation degree hThreshold hInflation
  refine ⟨slots,otherC+(K+1),routeC,hRoute,?_⟩
  filter_upwards [hWork,eventually_ge_atTop (1 : ℕ)] with n hWork hn
  intro U hU hDegree s guard floor factors hLen hPool hRun
  obtain ⟨work,core,hCore,hTime⟩ := hWork U hU hDegree factors hLen hPool hRun
  obtain ⟨charged,hFuel⟩ := work.addHighProductFuel hn hK hCore
  exact ⟨charged, by rwa [hFuel]⟩


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open ThreeSumApsp


open Classical in
/-- Construct the exact optional owners of a bank from injective
scatter destinations. Values at destinations with no incident route
are zero. -/
theorem selectorLowBankOwnership_ofUniqueTargets {w : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w) (total bank length : ℕ)
    (hUnique : ∀ j < total, ∀ r < (jobs j).b.count, ∀ u < total, ∀ v < (jobs u).b.count,
      (jobs j).scatter.base+(jobs j).request r = (jobs u).scatter.base+(jobs u).request v →
      j = u ∧ r = v) :
    ∃ (owner : ℕ → Option (ℕ × ℕ)) (value : ℕ → ℤ),
      SelectorLowBankOwnership jobs total bank length owner value := by
  let Hit (b : ℕ) (p : ℕ × ℕ) :=
    p.1 < total ∧ p.2 < (jobs p.1).b.count ∧
      ((bank+b : ℕ) : ℤ) = (jobs p.1).scatter.base+(jobs p.1).request p.2
  let owner (b : ℕ) : Option (ℕ × ℕ) :=
    if h : ∃ p, Hit b p then some (Classical.choose h) else none
  let value (b : ℕ) : ℤ :=
    match owner b with
    | some (j,r) => (jobs j).b.value r
    | none => 0
  have hHit (b : ℕ) (p : ℕ × ℕ) : owner b = some p ↔ Hit b p := by
    unfold owner
    split
    · rename_i h
      have hc := Classical.choose_spec h
      constructor
      · intro hp
        rw [← Option.some.inj hp]
        exact hc
      · intro hp
        have hEqual := hUnique _ hc.1 _ hc.2.1 _ hp.1 _ hp.2.1 (hc.2.2.symm.trans hp.2.2)
        exact congrArg some (Prod.ext hEqual.1 hEqual.2)
    · rename_i h
      simp only [reduceCtorEq,false_iff]
      exact fun hp => h ⟨p,hp⟩
  refine ⟨owner,value,?_⟩
  constructor
  · intro b hb j r ho
    obtain ⟨hj,hr,_⟩ := (hHit b (j,r)).mp ho
    exact ⟨hj,hr,by simp [value,ho]⟩
  · intro b _ ho
    simp [value,ho]
  · intro b _ j hj r hr
    exact ⟨fun he => (hHit b (j,r)).mpr ⟨hj,hr,he⟩,fun he => ((hHit b (j,r)).mp he).2.2⟩







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Copy one live signed strip into its width-strided output interval.
The unused dense suffix is left alone. -/
def selectorLowRaggedRestoreStripBody : Stmt :=
  pass 3 (v 2) (v 1) (M (v 0 +' v 3)) ;;
  .set 0 (k 0)

theorem selectorLowRaggedRestoreStrip_meets {lim : Limits} {P : Program}
    {d entry src dst len : ℕ} {μ : ℕ → ℤ} (value : ℕ → ℤ)
    (he : P[entry]? = some selectorLowRaggedRestoreStripBody)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+len ≤ lim.space) (hDst : dst+len ≤ lim.space)
    (hApart : Apart src len dst len) (hRead : ∀ j < len, μ (src+j) = value j) :
    Meets lim P entry d [src,dst,len] μ (20*len+15) fun _ out =>
      (∀ j < len, out (dst+j) = value j) ∧ SameOutside μ out dst len := by
  apply Meets.of_body he
  unfold selectorLowRaggedRestoreStripBody
  refine Ends.next (20*len+6)
    (Ends.pass (c := 3) (x := 2) (y := 1) (n := len) (dst := dst) (e := M (v 0 +' v 3))
      value ?_ ?_ hw hDst rfl rfl (hT := by light_time)) (by omega)
  · intro j hj
    have hRead' : wrote μ dst value j (src+j) = value j :=
      (wrote_rest (by unfold Apart at hApart; unfold Outside; omega)).trans (hRead j hj)
    light_side [hRead']
  · refine Ends.setVal 0 ?_ (by light_side) (by light_time)
    exact ⟨fun _ hj => wrote_done (μ := μ) (dst := dst) (f := value) hj,
      sameOutside_wrote (μ := μ) (dst := dst) (f := value) (j := len) le_rfl⟩

/-- Restore both live sides of the same packed ragged copy. -/
def selectorLowRaggedRestorePairBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 0,v 1,v 2] 4 ;;
  .call pStrip [v 0 +' v 2,v 1 +' v 3,v 2] 0

set_option maxHeartbeats 1500000 in
theorem selectorLowRaggedRestorePair_meets {lim : Limits} {P : Program}
    {d entry pStrip src dst len width : ℕ} {μ : ℕ → ℤ} (value : Bool → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody) (hDepth : d < lim.depth)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hSrc : src+2*len ≤ lim.space) (hDst : dst+2*width ≤ lim.space)
    (hLen : len ≤ width)
    (hApart : Apart src (2*len) dst (2*width))
    (hRead : ∀ side : Bool, ∀ i < len, μ (src+(if side then len else 0)+i) = value side i) :
    Meets lim P entry d [src,dst,len,width] μ (40*len+100) fun _ out =>
      (∀ side : Bool, ∀ i < len, out (dst+(if side then width else 0)+i) = value side i) ∧
      SameOutside μ out dst (2*width) := by
  have hL : Apart src len dst len := by unfold Apart at *; omega
  have hR : Apart (src+len) len (dst+width) len := by unfold Apart at *; omega
  have hLeft := selectorLowRaggedRestoreStrip_meets (d := d+1) (value false) hStrip hw
    (by omega) (by omega) hL (fun j hj => by simpa using hRead false j hj)
  apply Meets.of_body he
  unfold selectorLowRaggedRestorePairBody
  light_call hLeft with ret mid hMid
  have hRead' (i : ℕ) (hi : i < len) : mid (src+len+i) = value true i := by
    have hs := hMid.2 (src+len+i) (by unfold Apart at hApart; unfold Outside; omega)
    exact hs.trans (by simpa using hRead true i hi)
  have hRight := selectorLowRaggedRestoreStrip_meets (d := d+1) (value true) hStrip hw
    (by omega) (by omega) hR hRead'
  refine Ends.callTo hRight ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro _ out hOut
  constructor
  · intro side i hi
    cases side
    · simpa using (hOut.2 (dst+i) (by unfold Outside; omega)).trans (hMid.1 i hi)
    · simpa using hOut.1 i hi
  · intro z hz
    unfold Outside at *
    exact (hOut.2 z (by omega)).trans (hMid.2 z (by omega))

/-- Restore all copy pairs by advancing one ragged source cursor.
ABI `[ragged,dense,copies,width,lengths]`. -/
def selectorLowRaggedRestoreBody (pPair : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .set 6 (v 0) ;;
  .while (v 5 <' v 2) (
    .set 7 (M (v 4 +' v 5)) ;;
    .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
    .set 6 (v 6 +' k 2 *' v 7) ;;
    .set 5 (v 5 +' k 1) ;;
    .set 7 (k 0) ;;
    .set 8 (k 0)) ;;
  .set 0 (k 0)

def selectorLowRaggedRestoreTime (copies width : ℕ) : ℕ := (40*width+250)*copies+85

set_option maxHeartbeats 2700000 in
theorem selectorLowRaggedRestore_meets {lim : Limits} {P : Program}
    {d entry pPair pStrip ragged dense copies width lengths : ℕ} {μ : ℕ → ℤ}
    (len : ℕ → ℕ) (value : ℕ → Bool → ℕ → ℤ)
    (he : P[entry]? = some (selectorLowRaggedRestoreBody pPair))
    (hPair : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hStrip : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hw : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word)
    (hSource : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDest : dense+(2*width)*copies ≤ lim.space) (hTable : lengths+copies ≤ lim.space)
    (hSepSource : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepTable : Apart lengths copies dense ((2*width)*copies))
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (hRead : ∀ j < copies, ∀ side : Bool, ∀ i < len j,
      μ (ragged+selectorLowRaggedTarget len j side i) = value j side i) :
    Meets lim P entry d [ragged,dense,copies,width,lengths] μ (selectorLowRaggedRestoreTime copies width)
      (fun _ out => (∀ j < copies, ∀ side : Bool, ∀ i < len j,
        out (dense+(2*width)*j+(if side then width else 0)+i) = value j side i) ∧
        SameOutside μ out dense ((2*width)*copies)) := by
  let pref := selectorLowRaggedPrefix len
  let Inv (j : ℕ) (σ : State) :=
    σ.loc = frame [ragged,dense,copies,width,lengths,j,ragged+pref j] ∧
    (∀ a < j, ∀ side : Bool, ∀ i < len a,
      σ.mem (dense+(2*width)*a+(if side then width else 0)+i) = value a side i) ∧
    SameOutside μ σ.mem dense ((2*width)*copies)
  have hZero : pref 0 = 0 := by simp [pref,selectorLowRaggedPrefix]
  have hCur (j : ℕ) (hj : j ≤ copies) : ragged+pref j ≤ lim.space :=
    (Nat.add_le_add_left (selectorLowRaggedPrefix_mono len hj) ragged).trans hSource
  let cost := 40*width+230
  change Apart ragged (pref copies) dense ((2*width)*copies) at hSepSource
  apply Meets.of_body he
  unfold selectorLowRaggedRestoreBody selectorLowRaggedRestoreTime
  light_set (0 : ℤ)
  light_set (ragged : ℤ)
  have hLoop : Ends lim P d
      (.while (v 5 <' v 2) (
        .set 7 (M (v 4 +' v 5)) ;;
        .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
        .set 6 (v 6 +' k 2 *' v 7) ;;
        .set 5 (v 5 +' k 1) ;;
        .set 7 (k 0) ;;
        .set 8 (k 0)))
      ⟨frame [ragged,dense,copies,width,lengths,0,ragged],μ⟩ ((40*width+250)*copies+35) (Inv copies) := by
    refine (Ends.while (Q := Inv copies) Inv copies (fun _ => cost) ?_ ?_ ?_).mono ?_ (fun _ h => h)
    · exact ⟨by simp [hZero],by simp [SameOn.refl]⟩
    · intro j σ hj hInv
      rcases σ with ⟨loc,mem⟩
      obtain ⟨hloc,hVals,hFrame⟩ := hInv
      change loc = frame [ragged,dense,copies,width,lengths,j,ragged+pref j] at hloc
      subst loc
      dsimp only at hVals hFrame
      let out := dense+(2*width)*j
      let cur := ragged+pref j
      have hSucc : pref (j+1) = pref j+2*len j := selectorLowRaggedPrefix_succ len j
      have hCurNext : cur+2*len j ≤ lim.space := by have h := hCur (j+1) (by omega); omega
      have hPr : pref j+2*len j ≤ pref copies := by
        have h := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
        change pref (j+1) ≤ pref copies at h
        omega
      have hLenJ := (hLen j hj).1
      have hOutEnd : out+2*width ≤ dense+(2*width)*copies := by
        have h := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hj)
        rw [Nat.mul_succ] at h
        dsimp [out]
        omega
      have hProduct : (2 : ℤ)*(width : ℤ)*j ≤ lim.word := by
        have ht : (2*width)*j ≤ lim.space := by dsimp [out] at hOutEnd; omega
        exact (by exact_mod_cast ht : (2 : ℤ)*(width : ℤ)*j ≤ (lim.space : ℤ)).trans hw
      have hProductNonneg : 0 ≤ (2 : ℤ)*(width : ℤ)*j := by positivity
      have hOutWord : (dense : ℤ)+2*(width : ℤ)*j ≤ lim.word := by
        have ht : out ≤ lim.space := by omega
        exact (by exact_mod_cast (show dense+(2*width)*j ≤ lim.space from ht) :
          (dense : ℤ)+2*(width : ℤ)*j ≤ (lim.space : ℤ)).trans hw
      have hReadLenNat : mem (lengths+j) = (len j : ℤ) :=
        (hFrame _ (by unfold Apart at hSepTable; unfold Outside; omega)).trans (hLen j hj).2
      have hReadLen : mem ((lengths : ℤ)+(j : ℤ)).toNat = (len j : ℤ) := by
        rw [show ((lengths : ℤ)+(j : ℤ)).toNat = lengths+j by omega]
        exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hLen j hj).2
      have hReadJ (side : Bool) (i : ℕ) (hi : i < len j) :
          mem (cur+(if side then len j else 0)+i) = value j side i := by
        have ht := selectorLowRaggedTarget_lt_end len j side hi
        change selectorLowRaggedTarget len j side i < pref (j+1) at ht
        have hb := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
        change pref (j+1) ≤ pref copies at hb
        have hAddress : cur+(if side then len j else 0)+i = ragged+selectorLowRaggedTarget len j side i := by
          simp only [cur,pref,selectorLowRaggedTarget]
          omega
        rw [hAddress]
        exact (hFrame _ (by unfold Apart Outside at *; omega)).trans (hRead j hj side i hi)
      have hApart : Apart cur (2*len j) out (2*width) := by
        unfold Apart at *
        dsimp [cur,out]
        omega
      have hp := selectorLowRaggedRestorePair_meets (d := d+1) (value j) hPair hStrip
        (by omega) hw hCurNext (hOutEnd.trans hDest) hLenJ hApart hReadJ
      refine ⟨by light_side,by light_side,?_⟩
      light_set (len j : ℤ) using hReadLen,hReadLenNat
      light_call hp using cur,out,Nat.cast_add,Nat.cast_mul with ret mid hPost
      light_set ((ragged+pref (j+1) : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul,hSucc
      light_set ((j+1 : ℕ) : ℤ) using Nat.cast_add
      light_set (0 : ℤ)
      refine Ends.setTo 0 ?_ (by light_side) (by light_time [cost])
      refine ⟨?_,?_,?_⟩
      · have h := frame_append_zeros ([ragged,dense,copies,width,lengths,
          (j : ℤ)+1,((ragged+pref (j+1) : ℕ) : ℤ)] : List ℤ) 2
        simpa [setLocal,Nat.cast_add] using h
      · intro a ha side i hi
        by_cases h : a = j
        · subst a
          exact hPost.1 side i hi
        · have hA : a < j := by omega
          have hh := (hLen a (by omega)).1
          have haEnd := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hA)
          rw [Nat.mul_succ] at haEnd
          exact (hPost.2 _ (by unfold Outside; dsimp [out]; split <;> omega)).trans
            (hVals a hA side i hi)
      · intro z hz
        exact (hPost.2 z (by unfold Outside at *; dsimp [out]; omega)).trans (hFrame z hz)
    · intro σ hInv
      have hloc := hInv.1
      change σ.loc = _ at hloc
      exact ⟨by light_side [hloc],by light_side [hloc],hInv⟩
    · simp [cost,Cond.cost,Expr.cost]
      have hMul := Nat.mul_le_mul_right copies (show 4+(40*width+230) ≤ 40*width+250 by omega)
      rw [Nat.mul_comm copies (4+(40*width+230))]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time)
  intro σ hσ
  rcases σ with ⟨loc,mem⟩
  obtain ⟨hloc,hResults,hPreserved⟩ := hσ
  change loc = frame [ragged,dense,copies,width,lengths,copies,ragged+pref copies] at hloc
  subst loc
  exact Ends.setTo 0 ⟨hResults,hPreserved⟩ (by light_side) (by light_time)

/-- The runtime width-strided restore addresses exactly the canonical
period-one endpoint rank, including the request-major order. -/
theorem selectorLowRaggedRestore_fullFoldRead {requests copies width dense : ℕ}
    {out : ℕ → ℤ} (len : ℕ → ℕ → ℕ)
    (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hRestore : ∀ j < requests*copies, ∀ side : Bool, ∀ i < len (j/copies) (j%copies),
      out (dense+(2*width)*j+(if side then width else 0)+i) =
        if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i 0 else 0) :
    ∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width),
      i.val < len r.val c.val →
      out (dense+(selectorLowGlobalSourceRank requests copies width 1
        (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0 := by
  intro r c side i hi
  let j := r.val*copies+c.val
  have hc : 0 < copies := Nat.zero_lt_of_lt c.isLt
  have hj : j < requests*copies := by
    have hh := Nat.mul_le_mul_right copies (Nat.succ_le_of_lt r.isLt)
    rw [Nat.succ_mul] at hh
    dsimp [j]
    omega
  have hd : j/copies = r.val := by
    dsimp [j]
    rw [Nat.mul_comm r.val copies,Nat.mul_add_div hc,Nat.div_eq_of_lt c.isLt,Nat.add_zero]
  have hm : j%copies = c.val := by
    dsimp [j]
    rw [Nat.mul_comm r.val copies,Nat.mul_add_mod,Nat.mod_eq_of_lt c.isLt]
  have h := hRestore j hj side i.val (by simpa [hd,hm] using hi)
  rw [hd,hm,dif_pos c.isLt] at h
  rw [selectorLowGlobalSourceRank_val,selectorLowCyclicSourceRank_val]
  cases side <;> simp [j] at h ⊢ <;> convert h using 2 <;> ring

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

theorem oracleLightSelectorLowRaggedRestoreStrip_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d selectorLowRaggedRestoreStripBody a b t)
    (hLive : oracleLightDenseSpan ready (a.loc 0) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorLowRaggedRestoreStripBody
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (a.loc 2) := by
  unfold selectorLowRaggedRestoreStripBody at h ⊢
  cases h with | seq hCopy hReturn =>
  change Exec lim P d (.for 3 (v 2) (.store (v 1 +' v 3) (M (v 0 +' v 3)))) a _ _ at hCopy
  obtain ⟨final,hTrack,hSpan⟩ := oracleTrackedStoreFor_initialized (ready := ready) (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hCopy (by
      intro u live hLoc hIncl hi hI
      refine ⟨by constructor <;> trivial,⟨by constructor <;> trivial,?_⟩,?_⟩
      · simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hIncl (hLive _ hi hI)
      · rw [Set.singleton_subset_iff]
        simp [Expr.val,Op.eval,hLoc 1 (by decide)])
  cases hReturn with | set hSafe =>
  exact ⟨final,.seq hTrack (.set hSafe trivial),fun i hi hI => hSpan i hi hI (Set.mem_singleton _)⟩

theorem oracleLightSelectorLowRaggedRestorePair_initialized
    {lim : Limits} {P : Program} {d t pStrip : ℕ} {a b : State} {ready : Set ℤ}
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (h : Exec lim P d (selectorLowRaggedRestorePairBody pStrip) a b t)
    (hL : oracleLightDenseSpan ready (a.loc 0) (a.loc 2))
    (hR : oracleLightDenseSpan ready (a.loc 0+a.loc 2) (a.loc 2)) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRaggedRestorePairBody pStrip)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 1) (a.loc 2) ∧
      oracleLightDenseSpan final (a.loc 1+a.loc 3) (a.loc 2) := by
  unfold selectorLowRaggedRestorePairBody at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | call hSafeL hGetL hDepthL hRunL =>
  rw [hs,Option.some.injEq] at hGetL
  cases hGetL
  obtain ⟨live,hTrackL,hSpanL⟩ := oracleLightSelectorLowRaggedRestoreStrip_initialized hRunL
    (by simpa [frame,Expr.val] using hL)
  cases hSecond with | call hSafeR hGetR hDepthR hRunR =>
  rw [hs,Option.some.injEq] at hGetR
  cases hGetR
  have hR' : oracleLightDenseSpan live (a.loc 0+a.loc 2) (a.loc 2) :=
    fun i hi hI => hTrackL.keeps (hR i hi hI)
  obtain ⟨final,hTrackR,hSpanR⟩ := oracleLightSelectorLowRaggedRestoreStrip_initialized hRunR
    (by simpa [frame,Expr.val,Op.eval] using hR')
  refine ⟨final,.seq (.call hSafeL ?_ hs hDepthL hTrackL) (.call hSafeR ?_ hs hDepthR hTrackR),?_,?_⟩
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> rfl) _ _
  · have hSpanL' : oracleLightDenseSpan live (a.loc 1) (a.loc 2) := by
      simpa [frame,Expr.val] using hSpanL
    exact fun i hi hI => hTrackR.keeps (hSpanL' i hi hI)
  · simpa [frame,Expr.val,Op.eval] using hSpanR

private def lowRaggedRestoreLoop (pPair : ℕ) : Stmt :=
  .while (v 5 <' v 2) (
    .set 7 (M (v 4 +' v 5)) ;;
    .call pPair [v 6,v 1 +' k 2 *' v 3 *' v 5,v 7,v 3] 8 ;;
    .set 6 (v 6 +' k 2 *' v 7) ;;
    .set 5 (v 5 +' k 1) ;;
    .set 7 (k 0) ;;
    .set 8 (k 0))

set_option maxHeartbeats 1500000 in
private theorem lowRaggedRestoreLoop_initialized
    {lim : Limits} {P : Program} {d t pPair pStrip ragged dense copies width lengths : ℕ}
    {a b : State} {known ready : Set ℤ}
    (len : ℕ → ℕ)
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan known ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan known lengths copies)
    (hLen : ∀ j < copies, len j ≤ width)
    (h : Exec lim P d (lowRaggedRestoreLoop pPair) a b t)
    (hSub : known ⊆ ready)
    (hLoc1 : a.loc 1 = dense) (hLoc2 : a.loc 2 = copies) (hLoc3 : a.loc 3 = width)
    (hLoc4 : a.loc 4 = lengths) (j : ℕ) (hJ : a.loc 5 = j)
    (hCur : a.loc 6 = ((ragged+selectorLowRaggedPrefix len j : ℕ) : ℤ))
    (hTable : ∀ i < copies, a.mem (lengths+i) = (len i : ℤ)) :
    ∃ final, OracleNativeInitializedExec lim P d (lowRaggedRestoreLoop pPair)
      a b t ready final := by
  generalize hCode : lowRaggedRestoreLoop pPair = s at h
  unfold lowRaggedRestoreLoop at hCode
  induction h generalizing j ready with
  | whileFalse hSafe hFalse =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hFalse (by trivial)⟩
  | @whileTrue dep before mid after c body fuel rest hSafe hTrue hStep hTail _ ih =>
    cases hCode
    have hj : j < copies := by
      have hj' : (j : ℤ) < copies := by simpa [Cond.Holds,Expr.val,hLoc2,hJ] using hTrue
      exact_mod_cast hj'
    let cur := ragged+selectorLowRaggedPrefix len j
    let dst := dense+(2*width)*j
    have hPref : selectorLowRaggedPrefix len j+2*len j ≤ selectorLowRaggedPrefix len copies := by
      rw [← selectorLowRaggedPrefix_succ]
      exact selectorLowRaggedPrefix_mono len (Nat.succ_le_of_lt hj)
    have hEndDst : dst+2*width ≤ dense+(2*width)*copies := by
      have hStep := Nat.mul_le_mul_left (2*width) (Nat.succ_le_of_lt hj)
      rw [Nat.mul_succ] at hStep
      dsimp [dst]
      omega
    cases hStep with | seq hLoad hRest =>
    cases hRest with | seq hCall hRest =>
    cases hRest with | seq hNext hRest =>
    cases hRest with | seq hInc hRest =>
    cases hRest with | seq hClearA hClearB =>
    cases hLoad with | set hLoad =>
    cases hCall with | call hSafeP hGetP hDepthP hRun =>
    rw [hp,Option.some.injEq] at hGetP
    cases hGetP
    have hCell : before.mem ((before.loc 4+before.loc 5).toNat) = (len j : ℤ) := by
      simpa only [hLoc4,hJ,← Nat.cast_add,Int.toNat_natCast] using hTable j hj
    have hArgs : [before.loc 6,before.loc 1+2*before.loc 3*before.loc 5,len j,before.loc 3] =
        [((cur : ℕ) : ℤ),dst,len j,width] := by
      simp [hCur,hLoc1,hLoc3,hJ,cur,dst,Nat.cast_mul,Nat.cast_add]
    have hRun' : ∃ next f, Exec lim P (dep+1) (selectorLowRaggedRestorePairBody pStrip)
        ⟨frame [cur,dst,len j,width],before.mem⟩ next f ∧
        SameOutside before.mem next.mem dst (2*width) := by
      have hSem := selectorLowRaggedRestorePair_meets (μ := before.mem) (d := dep+1)
        (src := cur) (dst := dst) (len := len j) (width := width)
        (fun side i => before.mem (cur+(if side then len j else 0)+i)) hp hs hDepth hSpace
        (by dsimp [cur]; omega) (by omega) (hLen j hj)
        (by unfold Apart at hSep ⊢; dsimp [cur]; omega) (by intros; rfl)
      obtain ⟨stmt,hStmt,next,fuel,hExec,_,hPost⟩ := hSem
      rw [hp,Option.some.injEq] at hStmt
      cases hStmt
      exact ⟨next,fuel,hExec,hPost.2⟩
    obtain ⟨next,f,hExec,hFrame⟩ := hRun'
    have hSame := oracleNativeExec_unique hRun
      (by simpa [Expr.val,Op.eval,hCell,hArgs] using hExec)
    rcases hSame with ⟨rfl,_⟩
    have hSrcSpan (offset : ℕ) (hOff : offset ≤ len j) :
        oracleLightDenseSpan ready ((cur : ℤ)+offset) (len j) := by
      intro i hi hI
      have hPref' : (selectorLowRaggedPrefix len j : ℤ)+2*len j ≤ selectorLowRaggedPrefix len copies := by
        exact_mod_cast hPref
      have hCellLive := hSub (hLive ((selectorLowRaggedPrefix len j : ℤ)+offset+i)
        (by positivity) (by omega))
      simpa [cur,Nat.cast_add,add_assoc] using hCellLive
    obtain ⟨live,hTrack,_,_⟩ := oracleLightSelectorLowRaggedRestorePair_initialized hs hRun
      (by simpa [frame,Expr.val,Op.eval,hCell,hArgs] using hSrcSpan 0 (by omega))
      (by simpa [frame,Expr.val,Op.eval,hCell,hArgs] using hSrcSpan (len j) le_rfl)
    cases hNext with | set hNext =>
    cases hInc with | set hInc =>
    cases hClearA with | set hClearA =>
    cases hClearB with | set hClearB =>
    obtain ⟨final,hTrackTail⟩ := ih (ready := live) hDepth (hSub.trans hTrack.keeps)
      (by simpa using hLoc1) (by simpa using hLoc2) (by simpa using hLoc3) (by simpa using hLoc4)
      (j+1) (by simp [Expr.val,Op.eval,hJ,Nat.cast_add])
      (by simp [Expr.val,Op.eval,hCell,hCur,selectorLowRaggedPrefix_succ,Nat.cast_add,Nat.cast_mul]; ring)
      (by
        intro i hi
        exact (hFrame _ (by unfold Apart at hSepLen; unfold Outside; omega)).trans (hTable i hi)) rfl
    refine ⟨final,.whileTrue hSafe hTrue (by trivial)
      (.seq (.set hLoad ⟨by trivial,?_⟩) (.seq (.call hSafeP ?_ hp hDepthP hTrack)
      (.seq (.set hNext (by trivial)) (.seq (.set hInc (by trivial)) (.seq (.set hClearA trivial)
        (.set hClearB trivial)))))) hTrackTail⟩
    · simpa [Expr.val,Op.eval,hLoc4,hJ] using hSub (hLiveLen j (by positivity) (by exact_mod_cast hj))
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The actual ragged restore reads only its live length table and the
two contiguous strips for each copy. -/
theorem oracleLightSelectorLowRaggedRestore_initialized
    {lim : Limits} {P : Program} {d t pPair pStrip ragged dense copies width lengths : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (len : ℕ → ℕ)
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan ready ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan ready lengths copies)
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (h : Exec lim P d (selectorLowRaggedRestoreBody pPair)
      ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreBody pPair)
      ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t ready final := by
  unfold selectorLowRaggedRestoreBody at h ⊢
  cases h with | seq hIndex hRest =>
  cases hRest with | seq hCursor hRest =>
  cases hRest with | seq hLoop hReturn =>
  cases hIndex with | set hIndex =>
  cases hCursor with | set hCursor =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack⟩ := lowRaggedRestoreLoop_initialized len hp hs hDepth hSpace hSrc hDst
    hSep hSepLen hLive hLiveLen (fun j hj => (hLen j hj).1) hLoop Set.Subset.rfl
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) 0
    (by simp [Expr.val]) (by simp [Expr.val,frame,selectorLowRaggedPrefix])
    (fun i hi => (hLen i hi).2)
  exact ⟨final,.seq (.set hIndex trivial) (.seq (.set hCursor trivial) (.seq hTrack (.set hReturn trivial)))⟩

/-- Initialize the whole dense destination before restoring the live
strips, so trailing padding cells are safe for any subsequent reader. -/
def selectorLowRaggedRestoreZeroBody (pFill pRestore : ℕ) : Stmt :=
  .call pFill [v 1,k 2 *' v 3 *' v 2,k 0] 9 ;;
  .call pRestore [v 0,v 1,v 2,v 3,v 4] 0

def selectorLowRaggedRestoreZeroTime (copies width : ℕ) : ℕ :=
  fillTime ((2*width)*copies)+selectorLowRaggedRestoreTime copies width+20


set_option maxHeartbeats 1500000 in
/-- Produce the actual width-strided bank from live ragged inputs and
record the whole dense region as initialized, with exact active cells. -/
theorem oracleLightSelectorLowRaggedRestoreZero_ends
    {lim : Limits} {P : Program} {d pFill pRestore pPair pStrip ragged dense copies width lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (len : ℕ → ℕ) (value : ℕ → Bool → ℕ → ℤ)
    (hf : P[pFill]? = some fillBody)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreBody pPair))
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word)
    (hSrc : ragged+selectorLowRaggedPrefix len copies ≤ lim.space)
    (hDst : dense+(2*width)*copies ≤ lim.space) (hTable : lengths+copies ≤ lim.space)
    (hSep : Apart ragged (selectorLowRaggedPrefix len copies) dense ((2*width)*copies))
    (hSepLen : Apart lengths copies dense ((2*width)*copies))
    (hLive : oracleLightDenseSpan ready ragged (selectorLowRaggedPrefix len copies))
    (hLiveLen : oracleLightDenseSpan ready lengths copies)
    (hLen : ∀ j < copies, len j ≤ width ∧ μ (lengths+j) = (len j : ℤ))
    (hRead : ∀ j < copies, ∀ side : Bool, ∀ i < len j,
      μ (ragged+selectorLowRaggedTarget len j side i) = value j side i) :
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime copies width ∧
      OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
        ⟨frame [ragged,dense,copies,width,lengths],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dense ((2*width)*copies : ℕ) ∧
      (∀ j < copies, ∀ side : Bool, ∀ i < len j,
        out.mem (dense+(2*width)*j+(if side then width else 0)+i) = value j side i) ∧
      SameOutside μ out.mem dense ((2*width)*copies) := by
  let size := (2*width)*copies
  have hKeep (mem : ℕ → ℤ) (hFrame : SameOutside μ mem dense size) :
      ∀ j < copies, len j ≤ width ∧ mem (lengths+j) = (len j : ℤ) := by
    intro j hj
    exact ⟨(hLen j hj).1,(hFrame _ (by unfold Apart at hSepLen; unfold Outside size; omega)).trans (hLen j hj).2⟩
  have hRaggedKeep (mem : ℕ → ℤ) (hFrame : SameOutside μ mem dense size) :
      ∀ j < copies, ∀ side : Bool, ∀ i < len j,
        mem (ragged+selectorLowRaggedTarget len j side i) = value j side i := by
    intro j hj side i hi
    have hPref := selectorLowRaggedPrefix_mono len (show j+1 ≤ copies by omega)
    rw [selectorLowRaggedPrefix_succ] at hPref
    have hInside : selectorLowRaggedTarget len j side i < selectorLowRaggedPrefix len copies := by
      unfold selectorLowRaggedTarget
      cases side <;> simp <;> omega
    exact (hFrame _ (by unfold Apart at hSep; unfold Outside size; omega)).trans (hRead j hj side i hi)
  have hFill := fill_meets (d := d+1) (μ := μ) (dst := dense) (n := size) (x := 0) hf hSpace hDst
  obtain ⟨fBody,hFillCode,filled,tF,hExecF,hTimeF,hPostF⟩ := hFill
  rw [hf,Option.some.injEq] at hFillCode
  cases hFillCode
  obtain ⟨live,hTrackF,hFilled⟩ := oracleLightFill_initialized (r := ready) hExecF
  have hFilled' : oracleLightDenseSpan live dense size := by simpa [oracleLightDenseSpan,frame] using hFilled
  have hRestore := selectorLowRaggedRestore_meets (d := d+1) (μ := filled.mem) len value hr hp hs
    (by omega) hSpace hSmall hWidth hSrc hDst hTable hSep hSepLen
      (hKeep _ hPostF.2) (hRaggedKeep _ hPostF.2)
  obtain ⟨rBody,hRCode,restored,tR,hExecR,hTimeR,hPostR⟩ := hRestore
  rw [hr,Option.some.injEq] at hRCode
  cases hRCode
  obtain ⟨final,hTrackR⟩ := oracleLightSelectorLowRaggedRestore_initialized (ready := live)
    len hp hs (by omega) hSpace hSrc hDst hSep hSepLen
    (fun i hi hI => hTrackF.keeps (hLive i hi hI))
    (fun i hi hI => hTrackF.keeps (hLiveLen i hi hI))
    (hKeep _ hPostF.2) hExecR
  let start : State := ⟨frame [ragged,dense,copies,width,lengths],μ⟩
  let center : State := ⟨Function.update start.loc 9 (filled.loc 0),filled.mem⟩
  let out : State := ⟨Function.update center.loc 0 (restored.loc 0),restored.mem⟩
  have hDense : (dense : ℤ) ≤ lim.word := by omega
  have hRagged : (ragged : ℤ) ≤ lim.word := by omega
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  have hLengths : (lengths : ℤ) ≤ lim.word := by omega
  have hWidth' : (width : ℤ) ≤ lim.word := by omega
  have hSize : (size : ℤ) ≤ lim.word := by omega
  have hSize' : 2*(width : ℤ)*copies ≤ lim.word := by simpa [size,Nat.cast_mul] using hSize
  have hSizePos : 0 ≤ 2*(width : ℤ)*copies := by positivity
  have hFillCall : OracleNativeInitializedExec lim P d (.call pFill [v 1,k 2 *' v 3 *' v 2,k 0] 9)
      start center (9+tF) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · exact hf
    · omega
    · simpa [start,frame,Expr.val,Op.eval,size,Nat.cast_mul] using hTrackF
  have hRestoreCall : OracleNativeInitializedExec lim P d (.call pRestore [v 0,v 1,v 2,v 3,v 4] 0)
      center out (7+tR) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hr
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackR
  refine ⟨out,(9+tF)+(7+tR),final,?_,.seq hFillCall hRestoreCall,
    fun i hi hI => hTrackR.keeps (hFilled' i hi hI),hPostR.1,?_⟩
  · unfold selectorLowRaggedRestoreZeroTime
    change tF ≤ fillTime size at hTimeF
    change (9+tF)+(7+tR) ≤ fillTime size + selectorLowRaggedRestoreTime copies width + 20
    omega
  · intro j hj
    exact (hPostR.2 _ hj).trans (hPostF.2 _ hj)

/-- Specialize the initialized restore to the canonical period-one bank
ordering consumed by the scalar low readout. -/
theorem oracleLightSelectorLowRaggedRestoreZero_ranked_ends
    {lim : Limits} {P : Program}
    {d pFill pRestore pPair pStrip ragged dense requests copies width lengths : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (len : ℕ → ℕ → ℕ) (read : ℕ → Fin copies → Bool → ℕ → ZMod 1 → ℤ)
    (hf : P[pFill]? = some fillBody)
    (hr : P[pRestore]? = some (selectorLowRaggedRestoreBody pPair))
    (hp : P[pPair]? = some (selectorLowRaggedRestorePairBody pStrip))
    (hs : P[pStrip]? = some selectorLowRaggedRestoreStripBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (2 : ℤ) ≤ lim.word) (hWidth : (2*(width : ℤ)) ≤ lim.word) :
    let jobs := requests*copies
    let active (j : ℕ) := len (j/copies) (j%copies)
    let gather (j : ℕ) (side : Bool) (i : ℕ) :=
      if hj : j%copies < copies then read (j/copies) ⟨j%copies,hj⟩ side i 0 else 0
    let size := jobs*(2*width)
    let packed := selectorLowRaggedPrefix active jobs
    ragged+packed ≤ lim.space → dense+size ≤ lim.space → lengths+jobs ≤ lim.space →
    Apart ragged packed dense size → Apart lengths jobs dense size →
    oracleLightDenseSpan ready ragged packed → oracleLightDenseSpan ready lengths jobs →
    (∀ j < jobs, active j ≤ width ∧ μ (lengths+j) = (active j : ℤ)) →
    (∀ j < jobs, ∀ side : Bool, ∀ i < active j,
      μ (ragged+selectorLowRaggedTarget active j side i) = gather j side i) →
    ∃ out t final, t ≤ selectorLowRaggedRestoreZeroTime jobs width ∧
      OracleNativeInitializedExec lim P d (selectorLowRaggedRestoreZeroBody pFill pRestore)
        ⟨frame [ragged,dense,jobs,width,lengths],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dense size ∧
      (∀ (r : Fin requests) (c : Fin copies) (side : Bool) (i : Fin width), i.val < len r.val c.val →
        out.mem (dense+(selectorLowGlobalSourceRank requests copies width 1
          (r,c,if side then 1 else 0,i,0)).val) = read r.val c side i.val 0) ∧
      SameOutside μ out.mem dense size := by
  intro jobs active gather size packed hSrc hDst hLenFit hSep hSepLen hSrcLive hLenLive hLen hRead
  have hSize : (2*width)*jobs = size := Nat.mul_comm ..
  obtain ⟨out,t,final,hTime,hTrace,hSpan,hOut,hKeep⟩ :=
    oracleLightSelectorLowRaggedRestoreZero_ends active gather hf hr hp hs hDepth hSpace hSmall hWidth
      hSrc (by rwa [hSize]) hLenFit (by rwa [hSize]) (by rwa [hSize]) hSrcLive hLenLive hLen hRead
  refine ⟨out,t,final,hTime,hTrace,by simpa only [hSize] using hSpan,?_,
    by simpa only [hSize] using hKeep⟩
  exact selectorLowRaggedRestore_fullFoldRead len read hOut

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler EndStatement ThreeSumApsp
open scoped BigOperators





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

/-- Decode one row of live strip lengths from the authenticated sizes of
the channel sets. Translation ordinals only affect the copy rank. -/
def selectorLowCopyLengthRowBody : Stmt :=
  pass 4 (v 2) (v 1) (v 3 -' M (v 0 +' v 4)) ;;
  .set 0 (k 0)

def selectorLowCopyLengthRowTime (copies : ℕ) : ℕ := 25*copies+20



/-- A length batch reuses the same authenticated copy cardinalities for
each request and writes one contiguous schedule row. -/
def selectorLowCopyLengthRequestBody (pRow : ℕ) : Stmt :=
  .call pRow [M (v 0),v 2,M (v 0 +' k 1),M (v 0 +' k 2)] 0


/-- Logical strip length for a ranked channel and translation copy. -/
def selectorLowCanonicalCopyLength {M cutoff copies shiftsL shiftsR : ℕ}
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (copy : ℕ) : ℕ :=
  if h : copy < copies then cutoff-(rank.symm ⟨copy,h⟩).1.val.card else 0



/-- Use the endpoint ABI when populating its logical length schedule. -/
def selectorLowCopyLengthPrefix (pBatch lengthCtx : ℕ) : Stmt :=
  .call pBatch [v 0,k lengthCtx,v 19,v 2] 22 ;;
  .set 22 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Sec2
open scoped BigOperators
open Classical

def selectorLowGradedSiteRank (M : ℕ) : LowRunSite M ≃ Fin (Fintype.card (LowRunSite M)) :=
  finSumFinEquiv.trans (finCongr (by simp [LowRunSite]))

/-- Group the canonical finite channel catalog by the number of selected
sites. Within a group, use the fixed-size subset visitor's order. -/
noncomputable def selectorLowGradedChannel (M cutoff : ℕ) :
    (Σ j : Fin cutoff, Fin ((Fintype.card (LowRunSite M)).choose j.val)) ≃ ↥(lowRunChannels M cutoff) := by
  let sites : Fin (Fintype.card (LowRunSite M)) ≃
      ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  let e (j : Fin cutoff) := selectorSubsetPackedRoute sites j.val
  refine (Equiv.sigmaCongrRight e).trans ?_
  refine
    { toFun := fun x => ⟨x.2.val,?_⟩
      invFun := fun x => ?_
      left_inv := ?_
      right_inv := ?_ }
  · have hx := (Finset.mem_powersetCard.mp x.2.property).2
    simp [lowRunChannels,hx,x.1.isLt]
  · have hx : x.val.card < cutoff := (Finset.mem_filter.mp x.property).2
    exact ⟨⟨x.val.card,hx⟩,⟨x.val,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,rfl⟩⟩⟩
  · rintro ⟨j,s⟩
    have h : (⟨s.val.card,(Finset.mem_filter.mp
        (show s.val ∈ lowRunChannels M cutoff by
          have hs := (Finset.mem_powersetCard.mp s.property).2
          simp [lowRunChannels,hs,j.isLt])).2⟩ : Fin cutoff) = j :=
      Fin.ext ((Finset.mem_powersetCard.mp s.property).2)
    exact Sigma.subtype_ext h rfl
  · intro x
    exact Subtype.ext rfl

@[simp] theorem selectorLowGradedChannel_card {M cutoff : ℕ}
    (s : Σ j : Fin cutoff, Fin ((Fintype.card (LowRunSite M)).choose j.val)) :
    (selectorLowGradedChannel M cutoff s).val.card = s.1.val := by
  exact (Finset.mem_powersetCard.mp
    ((selectorSubsetPackedRoute
      ((selectorLowGradedSiteRank M).symm.trans
        (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm) s.1.val s.2).property)).2

/-- Each size is repeated for every subset in its group and for every
ordered translation pair of that subset. -/
def selectorLowChannelCardPrefix (sites shifts cutoff : ℕ) : ℕ :=
  (∑ k ∈ Finset.range cutoff, sites.choose k)*shifts

theorem selectorLowChannelCardPrefix_succ (sites shifts k : ℕ) :
    selectorLowChannelCardPrefix sites shifts (k+1) =
      selectorLowChannelCardPrefix sites shifts k+sites.choose k*shifts := by
  simp [selectorLowChannelCardPrefix,Finset.sum_range_succ,Nat.add_mul]

theorem selectorLowChannelCardPrefix_mono (sites shifts : ℕ) :
    Monotone (selectorLowChannelCardPrefix sites shifts) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [selectorLowChannelCardPrefix_succ]
  exact Nat.le_add_right .. 

/-- Physical copy rank with channel groups outermost and translation
pairs innermost. -/
noncomputable def selectorLowGradedCopyRank (M cutoff shiftsL shiftsR : ℕ) :
    (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃
      Fin (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff) := by
  let n := Fintype.card (LowRunSite M)
  let graded : (↥(lowRunChannels M cutoff)) ≃ Fin (∑ k ∈ Finset.range cutoff, n.choose k) :=
    (selectorLowGradedChannel M cutoff).symm.trans
      (finSigmaFinEquiv.trans (finCongr (Fin.sum_univ_eq_sum_range (fun k => n.choose k) cutoff)))
  exact (Equiv.prodCongr graded finProdFinEquiv).trans finProdFinEquiv

theorem selectorLowGradedCopyRank_group {M cutoff shiftsL shiftsR : ℕ}
    (g : Fin cutoff) (k : Fin ((Fintype.card (LowRunSite M)).choose g.val))
    (l : Fin shiftsL) (r : Fin shiftsR) :
    let idx := (selectorLowGradedCopyRank M cutoff shiftsL shiftsR
      (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val
    selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val ≤ idx ∧
    idx < selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) (g.val+1) := by
  intro idx
  let n := Fintype.card (LowRunSite M)
  let W := shiftsL*shiftsR
  let offset := ∑ j ∈ Finset.range g.val, n.choose j
  let v := (finProdFinEquiv (l,r)).val
  have hv : v < W := (finProdFinEquiv (l,r)).isLt
  have hRank : idx = (offset+k.val)*W+v := by
    change v+W*(finSigmaFinEquiv ((selectorLowGradedChannel M cutoff).symm
      (selectorLowGradedChannel M cutoff ⟨g,k⟩))).val = (offset+k.val)*W+v
    rw [Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
    change v+W*((∑ j : Fin g.val, n.choose j.val)+k.val) = (offset+k.val)*W+v
    rw [Fin.sum_univ_eq_sum_range]
    dsimp [offset]
    ring
  rw [hRank,selectorLowChannelCardPrefix_succ]
  change offset*W ≤ (offset+k.val)*W+v ∧
    (offset+k.val)*W+v < offset*W+n.choose g.val*W
  rw [Nat.add_mul]
  constructor
  · omega
  · have hk : (k.val+1)*W ≤ n.choose g.val*W :=
      Nat.mul_le_mul_right W (Nat.succ_le_of_lt k.isLt)
    rw [Nat.add_mul,Nat.one_mul] at hk
    omega

/-- Emit one constant block for each channel size. The count of channels
in the block is the binomial coefficient of the same subset visitor. -/
def selectorLowChannelCardinalityBody (pBinom pFill : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 6 (v 2)
    (.call pBinom [v 1,v 6,v 4] 7 ;;
      .set 8 (v 7 *' v 3) ;;
      .call pFill [v 0 +' v 5,v 8,v 6] 9 ;;
      .set 5 (v 5 +' v 8)) ;;
  .set 0 (k 0)

def selectorLowChannelCardinalityTime (sites shifts cutoff : ℕ) : ℕ :=
  cutoff*(30*(sites+1)^2+13*selectorLowChannelCardPrefix sites shifts cutoff+130)+25

set_option maxHeartbeats 2500000 in
theorem selectorLowChannelCardinality_meets {lim : Limits} {P : Program}
    {d entry pBinom pFill dst sites cutoff shifts pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hBinom : P[pBinom]? = some binomBody) (hFill : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ sites+1)
    (hOut : dst+selectorLowChannelCardPrefix sites shifts cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space)
    (_hShift : (shifts : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix sites shifts cutoff) pas (sites+2))
    (hPow : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,sites,cutoff,shifts,pas] μ (selectorLowChannelCardinalityTime sites shifts cutoff)
      (fun _ out =>
        (∀ k < cutoff, ∀ r < sites.choose k*shifts,
          out (dst+selectorLowChannelCardPrefix sites shifts k+r) = (k : ℤ)) ∧
        SameOutside2 μ out dst (selectorLowChannelCardPrefix sites shifts cutoff) pas (sites+2)) := by
  let pref := selectorLowChannelCardPrefix sites shifts
  change dst+pref cutoff ≤ lim.space at hOut
  change Apart dst (pref cutoff) pas (sites+2) at hApart
  let extra := 30*(sites+1)^2+13*pref cutoff+120
  let inv (k : ℕ) (σ : State) :=
    ∃ q words ret : ℤ, σ.loc = frame [dst,sites,cutoff,shifts,pas,pref k,k,q,words,ret] ∧
      (∀ j < k, ∀ r < sites.choose j*shifts, σ.mem (dst+pref j+r) = (j : ℤ)) ∧
      SameOutside2 μ σ.mem dst (pref cutoff) pas (sites+2)
  have hSpace := std.space_le
  have hConst := std.const_le
  have hCutWord : (cutoff : ℤ) ≤ lim.word := by omega
  have hPref (j : ℕ) (hj : j ≤ cutoff) : pref j ≤ pref cutoff :=
    selectorLowChannelCardPrefix_mono sites shifts hj
  apply Meets.of_body he
  unfold selectorLowChannelCardinalityBody selectorLowChannelCardinalityTime
  light_set (0 : ℤ)
  refine Ends.next (cutoff*(extra+10)+10) (Ends.for inv cutoff extra ?_ ?_ ?_ ?_ hCutWord ?_) ?_
  · refine ⟨0,0,0,?_,by simp,SameOutside2.refl⟩
    have h :
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0,0,0,0,0] =
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0] :=
      frame_append_zeros [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0] 4
    simpa [pref,selectorLowChannelCardPrefix,setLocal,← update_frame_setLocal] using
      (show Function.update
        (frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0]) 6 0 =
        frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,0,0,0,0,0] from by
          rw [h]
          funext i
          by_cases hi : i = 6
          · subst i; rfl
          · simp [Function.update_of_ne hi])
  · intro k σ hk _ hInv
    rcases σ with ⟨loc,mem⟩
    obtain ⟨oldQ,oldWords,oldRet,hloc,hPrev,hMem⟩ := hInv
    change loc = frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,↑(pref k),↑k,oldQ,oldWords,oldRet] at hloc
    subst loc
    let count := sites.choose k*shifts
    have hStep : pref (k+1) = pref k+count := selectorLowChannelCardPrefix_succ sites shifts k
    have hEnd := hPref (k+1) (by omega)
    have hBound : dst+pref k+count ≤ lim.space := by omega
    have hWord : (count : ℤ) ≤ lim.word := by omega
    have hAddr : ((dst+pref k : ℕ) : ℤ) ≤ lim.word := by omega
    have hNextWord : (pref (k+1) : ℤ) ≤ lim.word := by omega
    have hCast : (count : ℤ) = (sites.choose k : ℤ)*(shifts : ℤ) := by simp [count]
    have hStepZ : (pref (k+1) : ℤ) = (pref k : ℤ)+(count : ℤ) := by exact_mod_cast hStep
    have hBinomRun : Meets lim P pBinom (d+1) [sites,k,pas] mem (30*(sites+1)^2)
        (fun ret out => ret = (sites.choose k : ℤ) ∧ SameOutside mem out pas (sites+2)) :=
      Meets.of_body hBinom (binom_spec (μ := mem) (L := sites) (m := k)
        (pas := pas) (d := d+1) std hPas (by omega) hPow)
    light_call hBinomRun with q bin hBin
    have hQ : q = (sites.choose k : ℤ) := hBin.1
    light_set (count : ℤ) using hQ,hCast
    have hFillRun := fill_meets (d := d+1) (μ := bin) (x := (k : ℤ)) hFill hSpace hBound
    have hCost : fillTime count ≤ 13*pref cutoff+6 := by simp [fillTime]; omega
    light_call hFillRun using hCost,Nat.cast_add with ret out hFillOut
    light_set (pref (k+1) : ℤ) using hStepZ
    refine ⟨by simp [setLocal,frame],q,count,ret,?_ ,?_ ,?_⟩
    · simp [setLocal,update_frame_setLocal]
    · intro j hj r hr
      by_cases heq : j = k
      · subst j
        have h := hFillOut.1.get (i := r) (by simpa using hr)
        simpa using h
      · have hj' : j < k := by omega
        have hPrevEnd := hPref k (by omega)
        have hPrior := (selectorLowChannelCardPrefix_mono sites shifts (show j+1 ≤ k by omega))
        change pref (j+1) ≤ pref k at hPrior
        rw [show pref (j+1) = pref j+sites.choose j*shifts from
          selectorLowChannelCardPrefix_succ sites shifts j] at hPrior
        have hDstOutside : Outside (dst+pref k) count (dst+pref j+r) := by
          unfold Outside
          omega
        have hPasOutside : Outside pas (sites+2) (dst+pref j+r) := by
          unfold Outside Apart at *
          omega
        exact (hFillOut.2 _ hDstOutside).trans ((hBin.2 _ hPasOutside).trans (hPrev j hj' r hr))
    · intro z ⟨hz,hPasZ⟩
      have hOutZ : Outside (dst+pref k) count z := by unfold Outside at *; omega
      exact (hFillOut.2 z hOutZ).trans ((hBin.2 z hPasZ).trans (hMem z ⟨hz,hPasZ⟩))
  · rintro ⟨loc,mem⟩ _ ⟨q,words,ret,hLoc,hData,hFrame⟩
    change loc = frame [↑dst,↑sites,↑cutoff,↑shifts,↑pas,↑(pref cutoff),↑cutoff,q,words,ret] at hLoc
    subst loc
    refine Ends.setTo 0 ?_ (by light_side) (by dsimp only [extra,pref]; light_time)
    exact ⟨hData,hFrame⟩
  · intro k σ hk _ hInv
    obtain ⟨q,words,ret,hLoc,hData,hFrame⟩ := hInv
    light_side [hLoc]
  · light_time
  · dsimp only [extra,pref]
    light_time

/-- Convert the emitted size groups into precisely the copy-ranked
channel-cardinality contract consumed by the native length batch. -/
theorem selectorLowGradedCopyCards {M cutoff shiftsL shiftsR dst : ℕ} (mem : ℕ → ℤ)
    (hRows : ∀ k < cutoff, ∀ r < (Fintype.card (LowRunSite M)).choose k*(shiftsL*shiftsR),
      mem (dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) k+r) = (k : ℤ)) :
    ∀ c, mem (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ) := by
  intro c
  let rank := selectorLowGradedCopyRank M cutoff shiftsL shiftsR
  let channel := (rank.symm c).1
  let l := (rank.symm c).2.1
  let r := (rank.symm c).2.2
  obtain ⟨⟨g,k⟩,hChannel⟩ := (selectorLowGradedChannel M cutoff).surjective channel
  have hIndex := rank.apply_symm_apply c
  change rank (channel,l,r) = c at hIndex
  rw [← hChannel] at hIndex
  have hGroup := selectorLowGradedCopyRank_group (M := M) g k l r
  change selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val ≤
      (rank (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val ∧ _ at hGroup
  rw [hIndex,selectorLowChannelCardPrefix_succ] at hGroup
  let base := selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) g.val
  let off := c.val-base
  have hOff : off < (Fintype.card (LowRunSite M)).choose g.val*(shiftsL*shiftsR) := by
    change base ≤ c.val ∧ c.val < base+(Fintype.card (LowRunSite M)).choose g.val*(shiftsL*shiftsR) at hGroup
    dsimp only [off]
    omega
  have hAddr : base+off = c.val := Nat.add_sub_of_le hGroup.1
  have hValue := hRows g.val g.isLt off hOff
  rw [Nat.add_assoc] at hValue
  change mem (dst+(base+off)) = (g.val : ℤ) at hValue
  rw [hAddr] at hValue
  change mem (dst+c.val) = (channel.val.card : ℤ)
  rw [← hChannel,selectorLowGradedChannel_card]
  exact hValue

/-- The native cardinality writer authenticates every word at the exact
copy ordinal shared by the graded finite channel catalog. -/
theorem selectorLowGradedCopyCardinality_meets {lim : Limits} {P : Program}
    {d entry pBinom pFill dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hBinom : P[pBinom]? = some binomBody) (hFill : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1)
    (hOut : dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff ≤ lim.space)
    (hPas : pas+(Fintype.card (LowRunSite M)+2) ≤ lim.space)
    (hShift : ((shiftsL*shiftsR : ℕ) : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      pas (Fintype.card (LowRunSite M)+2))
    (hPow : ((2^Fintype.card (LowRunSite M) : ℕ) : ℤ) ≤ lim.word) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    Meets lim P entry d [dst,sites,cutoff,translations,pas] μ
      (selectorLowChannelCardinalityTime sites translations cutoff) (fun _ out =>
        (∀ c : Fin copies,
          out (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
        SameOutside2 μ out dst copies pas (sites+2)) := by
  intro sites translations copies
  exact (selectorLowChannelCardinality_meets he hBinom hFill std hDepth hCut hOut hPas hShift hApart hPow).mono
    le_rfl (fun _ out h => ⟨selectorLowGradedCopyCards out h.1,h.2⟩)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
`catalog_length_le`, `unitSys_correct` and `unitSys_keys_le`.
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

namespace UnitSpec

variable (U : UnitSpec)

theorem finRange_toFinset_card : (List.finRange U.n).toFinset.card = U.n := by
  simp

theorem catalog_spec (t : ℕ) (ht : U.sizes t ≤ U.h) :
    ((U.catalog t).length : ℝ) ≤ ((U.n : ℝ)+2)^t *
      ((U.n.choose (U.sizes t) : ℝ) / U.h.choose (U.sizes t)) ∧
    (∀ path ∈ U.catalog t, path.1.card = U.sizes t ∧ path.2.length = t ∧
      (path.1 :: path.2).IsChain (fun child parent => parent ⊆ child)) := by
  have h := buildNestedMaskCatalog_spec (List.finRange U.n) (List.nodup_finRange U.n) U.h
    (by rw [finRange_toFinset_card]; exact U.hh) U.sizes U.hzero U.hmono t ht
  dsimp only at h
  rw [U.finRange_toFinset_card] at h
  exact ⟨h.1, fun path hp => (h.2.1 path hp).2⟩

/-- Levels of a catalog history are nested. -/
theorem histLevel_mono {t : ℕ} (ht : U.sizes t ≤ U.h) {fp : Hist U.n} (hfp : fp ∈ U.catalog t)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ t) : histLevel t fp a ⊆ histLevel t fp b := by
  obtain ⟨_, hlen, hchain⟩ := (U.catalog_spec t ht).2 fp hfp
  have hpw := (List.isChain_iff_pairwise.mp hchain)
  rw [List.pairwise_iff_getElem] at hpw
  have hl : ∀ c ≤ t, histLevel t fp c = (fp.1 :: fp.2).getD (t - c) ∅ := by
    intro c hc
    unfold histLevel
    split_ifs with h
    · subst h; simp
    · have : t - c = (t - 1 - c) + 1 := by omega
      rw [this]; simp
  rw [hl a (hab.trans hb), hl b hb]
  have hlen' : (fp.1 :: fp.2).length = t + 1 := by simp [hlen]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  rcases Nat.eq_or_lt_of_le hab with h | h
  · subst h; exact le_rfl
  · exact hpw (t - b) (t - a) (by omega) (by omega) (by omega)

theorem fullPath_spec {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp) :
    fp ∈ U.catalog U.L ∧ fp.1 ⊆ privSet q := by
  unfold fullPath findMaskHistory at h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some (p := fun path : Hist U.n => decide (path.1 ⊆ privSet q)) h)⟩

theorem histLevel_top {t : ℕ} (fp : Hist U.n) : histLevel t fp t = fp.1 := by
  simp [histLevel]

theorem shell_eq {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) : U.shell q d = if d.val < U.L then
      histLevel U.L fp (d.val+1) \ histLevel U.L fp d.val else privSet q \ histLevel U.L fp U.L := by
  unfold shell
  rw [h, histLevel_top]

/-- Shell `d` lies inside level `d+1` (or the private set) and avoids level `d`. -/
theorem shell_sub_priv {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) : U.shell q d ⊆ privSet q := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec h
  rw [U.shell_eq h]
  split_ifs with hd
  · refine Finset.sdiff_subset.trans ((U.histLevel_mono U.hsize hmem (by omega) le_rfl).trans ?_)
    rw [histLevel_top]; exact hsub
  · exact Finset.sdiff_subset

theorem shell_disj_level {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) {t : ℕ} (ht : t ≤ d.val) : Disjoint (U.shell q d) (histLevel U.L fp t) := by
  obtain ⟨hmem, -⟩ := U.fullPath_spec h
  rw [U.shell_eq h]
  split_ifs with hd
  · exact Finset.disjoint_of_subset_right (U.histLevel_mono U.hsize hmem ht hd.le)
      Finset.sdiff_disjoint
  · have hdL : d.val = U.L := by omega
    rw [hdL] at ht
    exact Finset.disjoint_of_subset_right (U.histLevel_mono U.hsize hmem ht le_rfl)
      Finset.sdiff_disjoint

theorem shell_sub_level {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (d : Fin (U.L+1)) {t : ℕ} (hdt : d.val < t) (ht : t ≤ U.L) :
    U.shell q d ⊆ histLevel U.L fp t := by
  obtain ⟨hmem, -⟩ := U.fullPath_spec h
  simp only [U.shell_eq h, show d.val < U.L by omega, ↓reduceIte]
  exact Finset.sdiff_subset.trans (U.histLevel_mono U.hsize hmem (by omega) ht)

theorem exists_step (f : ℕ → Finset (Fin U.n)) (i : Fin U.n) (j : ℕ) :
    ∀ L, j ≤ L → i ∉ f j → i ∈ f L → ∃ d, j ≤ d ∧ d < L ∧ i ∉ f d ∧ i ∈ f (d+1) := by
  intro L
  induction L with
  | zero =>
    intro hj h1 h2
    obtain rfl : j = 0 := by omega
    exact absurd h2 h1
  | succ L ih =>
    intro hj h1 h2
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · exact absurd h2 h1
    by_cases hL : i ∈ f L
    · obtain ⟨d, h3, h4, h5, h6⟩ := ih (by omega) h1 hL
      exact ⟨d, h3, by omega, h5, h6⟩
    · exact ⟨L, by omega, by omega, hL, h2⟩

/-- Private sites outside level `j` split along the shells `d ≥ j`. -/
theorem card_eq_sum_shell {q : Word U.n} {fp : Hist U.n} (h : U.fullPath q = some fp)
    (P : Fin U.n → Prop) [DecidablePred P] (j : ℕ) (hj : j ≤ U.L)
    (hP : ∀ i, P i → i ∈ privSet q ∧ i ∉ histLevel U.L fp j) :
    (Finset.univ.filter P).card = ∑ d : Fin (U.L+1), ((U.shell q d).filter P).card := by
  have hU : Finset.univ.filter P =
      (Finset.univ : Finset (Fin (U.L+1))).biUnion fun d => (U.shell q d).filter P := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · intro hi
      obtain ⟨hpriv, hj'⟩ := hP i hi
      by_cases hL : i ∈ histLevel U.L fp U.L
      · obtain ⟨d, h1, h2, h3, h4⟩ := U.exists_step (histLevel U.L fp) i j U.L hj hj' hL
        refine ⟨⟨d, by omega⟩, ?_, hi⟩
        rw [U.shell_eq h]
        simp only [show d < U.L from h2, ↓reduceIte, Finset.mem_sdiff]
        exact ⟨h4, h3⟩
      · refine ⟨Fin.last _, ?_, hi⟩
        rw [U.shell_eq h]
        simp only [Fin.val_last, lt_irrefl, ↓reduceIte, Finset.mem_sdiff]
        exact ⟨hpriv, hL⟩
    · rintro ⟨d, -, hd⟩; exact hd
  rw [hU, Finset.card_biUnion]
  intro d1 _ d2 _ hne
  apply Finset.disjoint_filter_filter
  have key : ∀ a b : Fin (U.L+1), a.val < b.val → Disjoint (U.shell q a) (U.shell q b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_left (U.shell_sub_level h a (t := a.val+1) (by omega)
      (by omega)) (U.shell_disj_level h b (t := a.val+1) (by omega)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact key _ _ hlt
  · exact (key _ _ hlt).symm

end UnitSpec

theorem UnitSpec.catalog_length_le_done : stub_pi% @UnitSpec.catalog_length_le.stmt := by
  intro U t ht
  exact (U.catalog_spec t ht).1

theorem histLevel_trunc {n : ℕ} (fp : Hist n) {L j t : ℕ} (htj : t ≤ j) (hjL : j ≤ L) :
    histLevel j (histTrunc L j fp) t = histLevel L fp t := by
  unfold histLevel histTrunc
  by_cases ht : t = j
  · subst ht; simp; rfl
  · have htL : t ≠ L := by omega
    simp only [ht, htL, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_drop]
    congr 2
    omega

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

theorem prefix_fullPath {q : Word U.n} {p : A.Pre} (hp : A.prefixIdx q = some p) :
    ∃ fp, U.fullPath q = some fp := by
  unfold prefixIdx at hp
  cases h : U.fullPath q with
  | none => rw [h] at hp; simp at hp
  | some fp => exact ⟨fp, rfl⟩

theorem pre_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) : A.pre p = histTrunc U.L A.j fp := by
  unfold prefixIdx at hp
  rw [hfp, Option.bind_some] at hp
  exact (List.finIdxOf?_eq_some_iff.mp hp).1

theorem erased_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) : A.erased p = histLevel U.L fp A.j := by
  unfold erased; rw [A.pre_eq hp hfp]; rfl

theorem pshell_eq {q : Word U.n} {p : A.Pre} {fp : Hist U.n} (hp : A.prefixIdx q = some p)
    (hfp : U.fullPath q = some fp) (d : Fin (U.L+1)) (hd : d.val < A.j) :
    A.pshell p d = U.shell q d := by
  unfold pshell
  rw [A.pre_eq hp hfp, histLevel_trunc _ (by omega) A.hj, histLevel_trunc _ (by omega) A.hj,
    U.shell_eq hfp]
  have : d.val < U.L := by have := A.hj; omega
  simp only [this, ↓reduceIte]

theorem erased_sub_priv {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) :
    A.erased p ⊆ privSet q := by
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  rw [A.erased_eq hp hfp]
  refine (U.histLevel_mono U.hsize hmem A.hj le_rfl).trans ?_
  rw [UnitSpec.histLevel_top]; exact hsub

theorem shell_disj_erased {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) (d : Fin (U.L+1))
    (hd : A.j ≤ d.val) : ∀ i ∈ U.shell q d, i ∉ A.erased p := by
  intro i hi he
  rw [A.erased_eq hp hfp] at he
  exact Finset.disjoint_left.mp (U.shell_disj_level hfp d hd) hi he

theorem rawKey_fst (p : A.Pre) (b : Word U.n) (i : Fin U.n) :
    (A.rawKey p b).1 i = if i ∈ A.erased p then none else b i := rfl

theorem resolved_visible {q : Word U.n} {p : A.Pre} {fp : Hist U.n}
    (hp : A.prefixIdx q = some p) (hfp : U.fullPath q = some fp) (d : Fin (U.L+1))
    (hd : A.j ≤ d.val) (b : Word U.n) :
    resolvedIn (U.shell q d) (A.rawKey p b).1 = resolvedIn (U.shell q d) b := by
  unfold resolvedIn
  congr 1
  apply Finset.filter_congr
  intro i hi
  simp only [rawKey_fst, A.shell_disj_erased hp hfp d hd i hi, ↓reduceIte]

/-- `ω` above `γ`: resolved sites split into those of `γ` and the added ones. -/
theorem resolved_split (s : Finset (Fin U.n)) (γ ω : Word U.n)
    (h : ∀ i l, γ i = some l → ω i = some l) :
    resolvedIn s ω = resolvedIn s γ + (s.filter fun i => γ i = none ∧ ω i ≠ none).card := by
  unfold resolvedIn
  rw [← Finset.card_filter_add_card_filter_not (s := s.filter fun i => ω i ≠ none)
    (fun i => γ i ≠ none), Finset.filter_filter, Finset.filter_filter]
  congr 2
  · apply Finset.filter_congr
    intro i _
    constructor
    · exact fun h' => h'.2
    · intro hg
      refine ⟨?_, hg⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hg
      rw [h i l hl]; simp
  · apply Finset.filter_congr
    intro i _
    tauto

/-- The key decides the incidence. -/
theorem keyInc_iff (ρ : Fin (U.L+1) → ℕ) {q : Word U.n} {p : A.Pre}
    (hp : A.prefixIdx q = some p) (b : Word U.n) :
    A.KeyInc ρ p q (A.rawKey p b) ↔ U.Inc ρ q b := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  have hpriv := A.erased_sub_priv hp hfp
  unfold KeyInc UnitSpec.Inc
  constructor
  · rintro ⟨h1, h2, h3, -, h5, h6⟩
    refine ⟨h1, h2, ?_, ?_⟩
    · intro i l hl
      have hi : i ∉ A.erased p := by
        intro he
        have := hpriv he
        simp [privSet, hl] at this
      have := h3 i hi l hl
      simpa only [rawKey_fst, hi, ↓reduceIte] using this
    · funext d
      by_cases hd : d.val < A.j
      · have := h5 d hd
        simp only [rawKey, hd, ↓reduceIte] at this
        rw [← this, A.pshell_eq hp hfp d hd]; rfl
      · have := h6 d (by omega)
        rw [A.resolved_visible hp hfp d (by omega)] at this
        exact this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · intro i hi l hl
      simp only [rawKey_fst, hi, ↓reduceIte]; exact h3 i l hl
    · intro i hi
      simp only [rawKey_fst, hi, ↓reduceIte]
    · intro d hd
      simp only [rawKey, hd, ↓reduceIte]
      rw [A.pshell_eq hp hfp d hd, ← h4]; rfl
    · intro d hd
      rw [A.resolved_visible hp hfp d hd, ← h4]; rfl

theorem ownerG_eq_some_iff (S : A.Sample) (q b : Word U.n) (p : A.Pre) (ω : A.Smp S p) :
    A.ownerG S q b = some ⟨p, ω⟩ ↔
      A.prefixIdx q = some p ∧ A.firstOwner S p q (A.rawKey p b).1 = some ω.1 := by
  unfold ownerG
  split
  · rename_i hp; simp [hp]
  · rename_i p' hp
    split
    · rename_i hf; simp only [hp, Option.some.injEq, reduceCtorEq, false_iff]
      rintro ⟨rfl, h⟩; rw [hf] at h; simp at h
    · rename_i ω' hf
      simp only [hp, Option.some.injEq]
      constructor
      · intro h
        cases h
        exact ⟨rfl, hf⟩
      · rintro ⟨rfl, h2⟩
        rw [hf] at h2
        cases h2
        rfl

end UnitAct

theorem UnitAct.unitSys_correct_done : stub_pi% @UnitAct.unitSys_correct.stmt := by
  intro U A ρ S hcov _hshape
  refine ⟨?_, ?_, ?_⟩
  · intro q b hinc
    obtain ⟨p, hp, ω, hω, helig⟩ := hcov q b hinc
    obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
    have hsome : (A.firstOwner S p q (A.rawKey p b).1).isSome :=
      List.find?_isSome.mpr ⟨ω, hω, decide_eq_true helig⟩
    obtain ⟨ω', hω'⟩ := Option.isSome_iff_exists.mp hsome
    have hmem : ω' ∈ S p := List.mem_of_find?_eq_some hω'
    have hel : A.Eligible p q (A.rawKey p b).1 ω' :=
      of_decide_eq_true (List.find?_some (p := fun ω => decide (A.Eligible p q (A.rawKey p b).1 ω)) hω')
    have howner : (A.unitSys ρ S).owner q b = some ⟨p, ⟨ω', List.mem_toFinset.mpr hmem⟩⟩ :=
      (A.ownerG_eq_some_iff S q b p _).mpr ⟨hp, hω'⟩
    rw [howner]
    show A.KeyFits ρ p ω' (A.rawKey p b)
    refine ⟨fun i hi => ⟨by simp [UnitAct.rawKey_fst, hi], hel.1 i hi⟩, hel.2.1, ?_, ?_, ?_⟩
    · rw [U.card_eq_sum_shell hfp _ A.j A.hj]
      · apply Finset.sum_congr rfl
        intro d _
        by_cases hd : A.j ≤ d.val
        · exact hel.2.2 d hd
        · rw [A.hw d (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i hi ⟨_, h2⟩
          have hs := U.shell_sub_level hfp d (t := A.j) (by omega) A.hj hi
          rw [← A.erased_eq hp hfp] at hs
          exact h2 (hel.1 i hs)
      · rintro i ⟨h1, h2⟩
        have hi : i ∉ A.erased p := fun he => h2 (hel.1 i he)
        refine ⟨?_, by rwa [← A.erased_eq hp hfp]⟩
        simp only [UnitAct.rawKey_fst, hi, ↓reduceIte] at h1
        simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and]
        cases hq : q i with
        | none => rfl
        | some l => rw [hinc.2.2.1 i l hq] at h1; exact absurd h1 (by simp)
    · intro d hd
      simp only [UnitAct.rawKey, hd, ↓reduceIte]
      rw [A.pshell_eq hp hfp d hd]
      exact congrFun hinc.2.2.2 d
    · intro d hd
      simp [UnitAct.rawKey, show ¬ d.val < A.j by omega]
  · rintro q g b hc
    rcases g with _ | ⟨p, ω⟩
    · exact hc.elim
    · have hkey : (A.unitSys ρ S).key (some ⟨p, ω⟩) b = some ⟨A.rawKey p b, hc⟩ := by
        simp only [UnitAct.unitSys]; exact dif_pos hc
      rw [hkey]
      show (∃ p' ω', (some ⟨p, ω⟩ : A.Grp S) = some ⟨p', ω'⟩ ∧ A.prefixIdx q = some p' ∧
          A.KeyInc ρ p' q (A.rawKey p b) ∧ A.firstOwner S p' q (A.rawKey p b).1 = some ω'.1) ↔
        U.Inc ρ q b ∧ A.ownerG S q b = some ⟨p, ω⟩
      rw [A.ownerG_eq_some_iff]
      constructor
      · rintro ⟨p', ω', heq, h1, h2, h3⟩
        cases heq
        exact ⟨(A.keyInc_iff ρ h1 b).mp h2, h1, h3⟩
      · rintro ⟨hi, h1, h3⟩
        exact ⟨p, ω, rfl, h1, (A.keyInc_iff ρ h1 b).mpr hi, h3⟩
  · rintro q g (_ | ⟨κ, hκ⟩) hs
    · exact hs.elim
    · obtain ⟨p, ω, rfl, hp, hki, hfo⟩ := hs
      obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
      have hel : A.Eligible p q κ.1 ω.1 :=
        of_decide_eq_true (List.find?_some (p := fun ω => decide (A.Eligible p q κ.1 ω)) hfo)
      change (some ⟨p, ω⟩ : A.Grp S) ∈ (match A.prefixIdx q with
        | none => ∅
        | some p => (Finset.univ.filter fun ω : A.Smp S p => A.RouteOK ρ p q ω.1).image
            fun ω => (some ⟨p, ω⟩ : A.Grp S))
      rw [hp]
      refine Finset.mem_image.mpr ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      refine ⟨hel.1, ?_, ?_⟩
      · intro i l hl
        have hi : i ∉ A.erased p := by
          intro he
          have := A.erased_sub_priv hp hfp he
          simp [privSet, hl] at this
        exact hel.2.1 i l (hki.2.2.1 i hi l hl)
      · intro d hd
        rw [UnitAct.resolved_split _ κ.1 ω.1 hel.2.1, hki.2.2.2.2.2 d hd, hel.2.2 d hd]


namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- A fitting key is fixed by the set of `ω`'s ordinary sites it unresolves. -/
theorem keyFits_eq {ρ : Fin (U.L+1) → ℕ} {p : A.Pre} {ω : Word U.n} {κ : RawKey U}
    (h : A.KeyFits ρ p ω κ) :
    κ = (fun i => if κ.1 i = none ∧ ω i ≠ none then none else ω i,
      fun d => if d.val < A.j then ⟨ρ d % (U.n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩ else 0) := by
  obtain ⟨-, h2, -, h4, h5⟩ := h
  refine Prod.ext (funext fun i => ?_) (funext fun d => ?_)
  · dsimp only
    cases hk : κ.1 i with
    | none =>
      by_cases hw : ω i = none
      · simp [hw]
      · simp [hw]
    | some l => simp [h2 i l hk]
  · dsimp only
    by_cases hd : d.val < A.j
    · simp only [hd, ↓reduceIte]
      apply Fin.ext
      rw [h4 d hd]
      have := (κ.2 d).isLt
      rw [h4 d hd] at this
      simp [Nat.mod_eq_of_lt this]
    · simp only [hd, ↓reduceIte]
      exact h5 d (by omega)

theorem card_keyFits_le (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n) :
    Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} ≤ (ordSet ω).card.choose A.wsum := by
  let T : Finset (Finset (Fin U.n)) := (ordSet ω).powersetCard A.wsum
  let f : {κ : RawKey U // A.KeyFits ρ p ω κ} → T := fun κ =>
    ⟨Finset.univ.filter fun i => κ.1.1 i = none ∧ ω i ≠ none, by
      refine Finset.mem_powersetCard.mpr ⟨?_, κ.2.2.2.1⟩
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp [ordSet, hi.2]⟩
  have hf : Function.Injective f := by
    intro κ κ' he
    have he' : ∀ i, (κ.1.1 i = none ∧ ω i ≠ none) ↔ (κ'.1.1 i = none ∧ ω i ≠ none) := by
      intro i
      have := congrArg (fun t : T => i ∈ t.1) he
      simpa [f] using this
    apply Subtype.ext
    rw [A.keyFits_eq κ.2, A.keyFits_eq κ'.2]
    refine Prod.ext (funext fun i => ?_) rfl
    dsimp only
    by_cases hc : κ.1.1 i = none ∧ ω i ≠ none
    · have hc' := (he' i).mp hc
      simp only [hc, hc']
    · have hc' : ¬(κ'.1.1 i = none ∧ ω i ≠ none) := fun h => hc ((he' i).mpr h)
      simp only [hc, hc', ↓reduceIte]
  calc Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} ≤ Fintype.card T :=
        Fintype.card_le_of_injective f hf
    _ = _ := by rw [Fintype.card_coe, Finset.card_powersetCard]

end UnitAct

theorem UnitAct.unitSys_keys_le_done : stub_pi% @UnitAct.unitSys_keys_le.stmt := by
  intro U A ρ S hshape p ω hω
  have hc := A.card_keyFits_le ρ p ω
  rw [((hshape p ω hω).2 : (ordSet ω).card = _)] at hc
  have : (A.unitSys ρ S).keys (some ⟨p, ⟨ω, List.mem_toFinset.mpr hω⟩⟩ : A.Grp S) =
      Fintype.card {κ : RawKey U // A.KeyFits ρ p ω κ} + 1 := by
    unfold MixSys.keys
    convert Fintype.card_option (α := {κ : RawKey U // A.KeyFits ρ p ω κ})
    rfl
  rw [this]
  omega

end
end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

private theorem rcn_q1 (m : ℕ) : (89*m^4)*((3*m)*(50^2)) = 667500*m^5 := by ring
private theorem rcn_q2 (m : ℕ) : (89*m^4)*((3*m)*(50^23)) = (89*3*50^23)*m^5 := by ring
private theorem rcn_q3 (m : ℕ) : (2^64*m^27)*m^5 = 2^64*m^32 := by ring
private theorem rcn_q4 (m : ℕ) : (89*m^4)*((25*m)*(2^130*m^15)) = (89*25*2^130)*m^20 := by ring
private theorem rcn_q5 (m : ℕ) : (2^64*m^12)*m^20 = 2^64*m^32 := by ring

theorem h2q3nmr_rc_num (n mid S F R : ℕ) (hn : 0 < n) (hS : S ≤ 21*mid+2) (hF : F ≤ S)
    (hR : R ≤ 89*n^4) (hmid : 1 ≤ mid → 2^(8*(mid-1)) ≤ n) (h1 : mid = 1 → 16 ≤ n) :
    R*((n+S+1)*(2^F*25^S)) ≤ 2^64*(n+1)^32 := by
  have hP : 2^F*25^S ≤ 50^S := by
    calc 2^F*25^S ≤ 2^S*25^S := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hF)
      _ = 50^S := by rw [← mul_pow]; norm_num
  have hm1 : 1 ≤ n+1 := by omega
  rcases Nat.eq_zero_or_pos mid with h0 | hpos
  · subst h0
    have hS2 : S ≤ 2 := by omega
    have h50 : 50^S ≤ 50^2 := Nat.pow_le_pow_right (by norm_num) hS2
    have a1 : n+S+1 ≤ 3*(n+1) := by omega
    have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
    have a3 : (n+1)^5 ≤ (n+1)^32 := Nat.pow_le_pow_right hm1 (by norm_num)
    calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((3*(n+1))*(50^2)) :=
          Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1 (hP.trans h50))
      _ = 667500*(n+1)^5 := rcn_q1 _
      _ ≤ 2^64*(n+1)^32 := Nat.mul_le_mul (by norm_num) a3
  · by_cases hm : mid = 1
    · subst hm
      have hn16 := h1 rfl
      have hS2 : S ≤ 23 := by omega
      have h50 : 50^S ≤ 50^23 := Nat.pow_le_pow_right (by norm_num) hS2
      have a1 : n+S+1 ≤ 2*(n+1) + 22 := by omega
      have a1' : n+S+1 ≤ 3*(n+1) := by omega
      have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      have a3 : 17^27 ≤ (n+1)^27 := Nat.pow_le_pow_left (by omega) _
      calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((3*(n+1))*(50^23)) :=
            Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1' (hP.trans h50))
        _ = (89*3*50^23)*(n+1)^5 := rcn_q2 _
        _ ≤ (2^64*17^27)*(n+1)^5 := Nat.mul_le_mul (by norm_num) le_rfl
        _ ≤ (2^64*(n+1)^27)*(n+1)^5 := Nat.mul_le_mul (Nat.mul_le_mul_left _ a3) le_rfl
        _ = 2^64*(n+1)^32 := rcn_q3 _
    · have h2m : 2 ≤ mid := by omega
      have hn' := hmid hpos
      have hn256 : 256 ≤ n := by
        have : 2^8 ≤ 2^(8*(mid-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hmn : mid ≤ n+1 := by
        have h8 : mid-1 < 2^(mid-1) := Nat.lt_two_pow_self
        have h9 : 2^(mid-1) ≤ 2^(8*(mid-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hq : ∃ q, mid = q+1 := ⟨mid-1, by omega⟩
      obtain ⟨q, rfl⟩ := hq
      simp only [Nat.add_sub_cancel] at hn'
      -- 50^S ≤ 2^130 * n^15
      have e1 : 50^S ≤ 50^(21*q+23) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 50^(21*q+23) = 50^23*(50^21)^q := by rw [← pow_mul, ← pow_add]; ring_nf
      have e3 : (50:ℕ)^21 ≤ (2^8)^15 := by norm_num
      have e4 : ((50:ℕ)^21)^q ≤ ((2^8)^15)^q := Nat.pow_le_pow_left e3 _
      have e5 : ((2^8)^15)^q = (2^(8*q))^15 := by rw [← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
      have e6 : (2^(8*q))^15 ≤ n^15 := Nat.pow_le_pow_left hn' _
      have e7 : (50:ℕ)^23 ≤ 2^130 := by norm_num
      have a1 : n+S+1 ≤ 25*(n+1) := by omega
      have a2 : n^4 ≤ (n+1)^4 := Nat.pow_le_pow_left (by omega) _
      have a2' : n^15 ≤ (n+1)^15 := Nat.pow_le_pow_left (by omega) _
      have a3 : 257^12 ≤ (n+1)^12 := Nat.pow_le_pow_left (by omega) _
      have hPP : 2^F*25^S ≤ 2^130*(n+1)^15 := by
        calc 2^F*25^S ≤ 50^S := hP
          _ ≤ 50^23*(50^21)^q := e1.trans e2.le
          _ ≤ 2^130*n^15 := Nat.mul_le_mul e7 ((e4.trans e5.le).trans e6)
          _ ≤ 2^130*(n+1)^15 := Nat.mul_le_mul_left _ a2'
      calc R*((n+S+1)*(2^F*25^S)) ≤ (89*(n+1)^4)*((25*(n+1))*(2^130*(n+1)^15)) :=
            Nat.mul_le_mul (hR.trans (Nat.mul_le_mul_left _ a2)) (Nat.mul_le_mul a1 hPP)
        _ = (89*25*2^130)*(n+1)^20 := rcn_q4 _
        _ ≤ (2^64*257^12)*(n+1)^20 := Nat.mul_le_mul (by norm_num) le_rfl
        _ ≤ (2^64*(n+1)^12)*(n+1)^20 := Nat.mul_le_mul (Nat.mul_le_mul_left _ a3) le_rfl
        _ = 2^64*(n+1)^32 := rcn_q5 _

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, emit tiles: the stored window vector is bounded

`ev_stored_abs_le`: if every coefficient of the raw polynomials is at most `R`, every stored entry
`selectorLowGroupedDegreeStored` is at most `4^(|N|+|O|)·R`. The forward basis, the outside
weights and the pair signs are integers of absolute value at most `1`.
-/

namespace APSPResearch
open Polynomial

noncomputable section

/-- A constant polynomial of absolute value at most `1`. -/
def EvSmall (p : ℤ[X]) : Prop := ∃ c : ℤ, |c| ≤ 1 ∧ p = C c

theorem EvSmall.mul {p q : ℤ[X]} (hp : EvSmall p) (hq : EvSmall q) : EvSmall (p*q) := by
  obtain ⟨a,ha,rfl⟩ := hp
  obtain ⟨b,hb,rfl⟩ := hq
  refine ⟨a*b,?_,(C_mul).symm⟩
  rw [abs_mul]
  exact mul_le_one₀ ha (abs_nonneg _) hb

theorem EvSmall.one : EvSmall (1 : ℤ[X]) := ⟨1,by simp,by simp⟩

theorem EvSmall.prod {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) (h : ∀ i ∈ s, EvSmall (f i)) :
    EvSmall (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using EvSmall.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ev_sum_bound {ι : Type*} [Fintype ι] (p q : ι → ℤ[X]) (R : ℤ)
    (hp : ∀ i, EvSmall (p i)) (hq : ∀ i n, |(q i).coeff n| ≤ R) (n : ℕ) :
    |(∑ i, p i * q i).coeff n| ≤ Fintype.card ι * R := by
  rw [finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : ι, R := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨c,hc,h⟩ := hp i
        rw [h, coeff_C_mul, abs_mul]
        calc |c| * |(q i).coeff n| ≤ 1 * R :=
              mul_le_mul hc (hq i n) (abs_nonneg _) zero_le_one
          _ = R := one_mul R
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem ev_normalBasis (l : Option Bool) (a : Fin 4) : EvSmall (lowWindowNormalBasis (R := ℤ[X]) l a) := by
  unfold lowWindowNormalBasis
  split_ifs
  · exact ⟨1,by simp,by simp⟩
  · exact ⟨0,by simp,by simp⟩

theorem ev_zero : EvSmall (0 : ℤ[X]) := ⟨0,by simp,by simp⟩

theorem ev_negOne : EvSmall (-1 : ℤ[X]) := ⟨-1,by simp,by simp⟩

theorem ev_oppositeBasis (l : Option Bool) (a : Fin 3) :
    EvSmall (lowWindowOppositeBasis (R := ℤ[X]) l a) := by
  rcases l with _ | b
  · fin_cases a <;> simp [lowWindowOppositeBasis] <;>
      first | exact EvSmall.one | exact ev_zero | exact ev_negOne
  · cases b <;> fin_cases a <;> simp [lowWindowOppositeBasis] <;>
      first | exact EvSmall.one | exact ev_zero | exact ev_negOne

theorem ev_mixedBasis {N O : Type*} (i : N ⊕ O) (l : Option Bool) (a : LowWindowLetter i) :
    EvSmall (lowWindowMixedBasis (R := ℤ[X]) i l a) := by
  cases i with
  | inl n => exact ev_normalBasis l a
  | inr o => exact ev_oppositeBasis l a

theorem ev_normalWeight (l : Bool × Bool) (a : Fin 4) :
    EvSmall (alignedNormalForm (some l) (fun b : Fin 4 => if b = a then (1 : ℤ[X]) else 0)) := by
  obtain ⟨u,v⟩ := l
  cases u <;> cases v <;> fin_cases a <;> simp [alignedNormalForm] <;>
    first | exact EvSmall.one | exact ev_zero | exact ev_negOne

theorem ev_oppositeWeight (l : Bool × Bool) (a : Fin 3) :
    EvSmall (alignedOppositeForm (some l) (fun b : Fin 3 => if b = a then (1 : ℤ[X]) else 0)) := by
  obtain ⟨u,v⟩ := l
  cases u <;> cases v <;> fin_cases a <;> simp [alignedOppositeForm] <;>
    first | exact EvSmall.one | exact ev_zero | exact ev_negOne

theorem ev_mixedWeight {N O : Type*} (labels : N ⊕ O → Bool × Bool) (i : N ⊕ O)
    (a : LowWindowLetter i) : EvSmall (lowWindowMixedWeight (R := ℤ[X]) labels i a) := by
  cases i with
  | inl n => exact ev_normalWeight _ a
  | inr o => exact ev_oppositeWeight _ a

theorem ev_card_pi {I : Type*} [Fintype I] [DecidableEq I] (A : I → Type*) [∀ i, Fintype (A i)]
    (h : ∀ i, Fintype.card (A i) ≤ 4) : Fintype.card ((i : I) → A i) ≤ 4^Fintype.card I := by
  rw [Fintype.card_pi]
  calc ∏ i, Fintype.card (A i) ≤ ∏ _i : I, 4 := Finset.prod_le_prod' (fun i _ => h i)
    _ = _ := by simp

theorem ev_card_letter {N O : Type*} (i : N ⊕ O) : Fintype.card (LowWindowLetter i) ≤ 4 := by
  cases i
  · exact (Fintype.card_fin 4).le
  · exact (Fintype.card_fin 3).le.trans (by norm_num)

theorem ev_forward_abs_le {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    (inside : N ⊕ O → Prop) [DecidablePred inside] (labels : N ⊕ O → Bool × Bool)
    (raw : ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X]) (R : ℤ)
    (hR : ∀ w n, |(raw w).coeff n| ≤ R) (word : {u // inside u} → Option Bool) (n : ℕ) :
    |(lowWindowForward (fun u : {u // inside u} => lowWindowMixedBasis (R := ℤ[X]) u.val)
      (lowWindowRestrictedRaw inside (fun u => lowWindowMixedWeight (R := ℤ[X]) labels u.val) raw)
      word).coeff n| ≤ 4^(Fintype.card N+Fintype.card O)*R := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR (fun u => ⟨0, by cases u <;> simp⟩) 0)
  unfold lowWindowForward
  have hOut : ∀ (letters : (i : {i // inside i}) → LowWindowLetter i.val) n,
      |(lowWindowRestrictedRaw inside (fun u => lowWindowMixedWeight (R := ℤ[X]) labels u.val) raw
        letters).coeff n| ≤ 4^(Fintype.card {i // ¬inside i})*R := by
    intro letters n
    unfold lowWindowRestrictedRaw
    refine (ev_sum_bound _ _ R (fun outside => EvSmall.prod _ _ fun i _ => ev_mixedWeight _ _ _)
      (fun outside n => hR _ n) n).trans ?_
    have hc := ev_card_pi (fun i : {i // ¬inside i} => LowWindowLetter i.val)
      (fun i => ev_card_letter _)
    have hc' : (Fintype.card ((i : {i // ¬inside i}) → LowWindowLetter i.val) : ℤ) ≤
        4^Fintype.card {i // ¬inside i} := by exact_mod_cast hc
    exact mul_le_mul_of_nonneg_right hc' hR0
  refine (ev_sum_bound _ _ _ (fun letters => EvSmall.prod _ _ fun i _ => ev_mixedBasis _ _ _)
    hOut n).trans ?_
  have h1' := ev_card_pi (fun i : {i // inside i} => LowWindowLetter i.val)
    (fun i => ev_card_letter _)
  have h1 : (Fintype.card ((i : {i // inside i}) → LowWindowLetter i.val) : ℤ) ≤
      4^Fintype.card {i // inside i} := by exact_mod_cast h1'
  have h2 : Fintype.card {i // inside i}+Fintype.card {i // ¬inside i} = Fintype.card N+Fintype.card O := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl inside), Fintype.card_sum]
  have hP : (0 : ℤ) ≤ 4^Fintype.card {i // ¬inside i}*R := by positivity
  calc _ ≤ (4 : ℤ)^Fintype.card {i // inside i} * (4^Fintype.card {i // ¬inside i}*R) :=
        mul_le_mul_of_nonneg_right h1 hP
    _ = _ := by rw [← mul_assoc, ← pow_add, h2]

theorem ev_stored_abs_le {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {inner jobs : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X]) (degree : Fin jobs → ℕ) (R : ℤ)
    (hR : ∀ job w n, |(raw job w).coeff n| ≤ R) (i : Fin inner) (job : Fin jobs) :
    |selectorLowGroupedDegreeStored inside cap coordinate group raw degree i job| ≤
      4^(Fintype.card N+Fintype.card O)*R := by
  unfold selectorLowGroupedDegreeStored lowWindowStoredVector
  obtain ⟨c,hc,hcp⟩ : EvSmall (∏ i ∈ (coordinate i).val, if group.1 i then (-1 : ℤ[X]) else 1) := by
    refine EvSmall.prod _ _ fun i _ => ?_
    split_ifs
    · exact ev_negOne
    · exact EvSmall.one
  rw [hcp, coeff_C_mul, abs_mul]
  have hF := ev_forward_abs_le inside (lowWindowMixedGroupAnchor inside group) (raw job) R
    (hR job) (lowWindowWord group.1 (coordinate i).val) (degree job)
  calc _ ≤ 1 * (4^(Fintype.card N+Fintype.card O)*R) := mul_le_mul hc hF (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

end

end APSPResearch


end
