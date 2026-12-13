import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.NumberTheory.Chebyshev
import Submission.M31
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M59
import Submission.M6
import Submission.M60

set_option autoImplicit true
set_option maxHeartbeats 800000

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

/-- Build the live selector panel, then place its zero-padded tensor
representation in the left-input span. -/
def selectorLowGroupedSelectorBuildPackBody (pBuild pPadPack : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 18 ;;
  .call pPadPack [v 9,v 10,v 11,v 12,v 13,v 7,v 2,v 5,v 14,v 15,v 16,v 17] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial
open scoped BigOperators

/-- The paired-radix tile operand represents the compact panel padded
with zeros over both physical axes. -/
def selectorLowGroupedPaddedMatrix {rows cols a b depth : ℕ}
    (M : Matrix (Fin rows) (Fin cols) ℤ) :
    Matrix (Fin depth → Fin a) (Fin depth → Fin b) ℤ :=
  fun x y => match selectorLowPrefixLive (live := rows) (finFunctionFinEquiv x),
      selectorLowPrefixLive (live := cols) (finFunctionFinEquiv y) with
    | some r, some c => M r c
    | _, _ => 0

theorem selectorLowGroupedPaddedMatrix_mul {rows inner cols a b c depth : ℕ}
    (A : Matrix (Fin rows) (Fin inner) ℤ) (B : Matrix (Fin inner) (Fin cols) ℤ)
    (hinner : inner ≤ b^depth) (hr : rows ≤ a^depth) (hc : cols ≤ c^depth)
    (r : Fin rows) (j : Fin cols) :
    (selectorLowGroupedPaddedMatrix (a := a) (b := b) (depth := depth) A *
      selectorLowGroupedPaddedMatrix (a := b) (b := c) (depth := depth) B)
      (finFunctionFinEquiv.symm (Fin.castLE hr r))
      (finFunctionFinEquiv.symm (Fin.castLE hc j)) = (A*B) r j := by
  unfold selectorLowGroupedPaddedMatrix
  simp only [Matrix.mul_apply,selectorLowPrefixLive]
  let f (z : Fin (b^depth)) :=
    (if hz : z.val < inner then A r ⟨z.val,hz⟩ else 0) *
      (if hz : z.val < inner then B ⟨z.val,hz⟩ j else 0)
  calc
    _ = ∑ z : Fin depth → Fin b, f (finFunctionFinEquiv z) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : (finFunctionFinEquiv z).val < inner
      · simp only [f,dif_pos h,Equiv.apply_symm_apply,Fin.val_castLE,Fin.isLt,dite_true,Fin.eta]
      · simp only [f,dif_neg h,Equiv.apply_symm_apply,Fin.val_castLE,Fin.isLt,dite_true]
    _ = ∑ z, f z := Equiv.sum_comp finFunctionFinEquiv f
    _ = _ := by
      have h := alignedPadInner_mul hinner A B r j
      let A' : Matrix (Fin rows) (Fin (b^depth)) ℤ :=
        fun x z => if hz : z.val < inner then A x ⟨z.val,hz⟩ else 0
      let B' : Matrix (Fin (b^depth)) (Fin cols) ℤ :=
        fun z y => if hz : z.val < inner then B ⟨z.val,hz⟩ y else 0
      change (A'*B') r j = (A*B) r j at h
      rw [Matrix.mul_apply] at h
      exact h

/-- When the raw scheduled tile uses the computed compact panels, each
live selected product is the requested folded coefficient. -/
theorem selectorLowGroupedPaddedTile_coeff {w N O : ℕ} {rows inner cols : ℕ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin N ⊕ Fin O → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin N ⊕ Fin O → Bool × Bool)
    (raw : Fin cols → ((u : Fin N ⊕ Fin O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin cols → ℕ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (r : Fin rows) (j : Fin cols)
    (hGroup : lowWindowMixedGroupKey inside (labels r) = group)
    (t : ℕ) (ht : t < J.b.count)
    (hr : J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows r))
    (hc : J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols j)) :
    J.b.value t = (lowWindowRestrictedMixedRead inside cap (labels r) (raw j)).coeff (degree j) := by
  rw [J.value t ht,hA,hB,hr,hc,selectorLowGroupedPaddedMatrix_mul _ _ hInner]
  exact selectorLowGroupedDegreeProduct_eq inside cap coordinate group labels raw degree r j hGroup

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate
open scoped Matrix

/-- Regional cropping is applied to the signed-run payload after the two
translated tables and their shared left gate have been chosen. -/
def selectorLowCroppedRegionalFullFoldFactors
    {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k) (QL QR : WalshBandBlock M k)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (capL capR : Region → ℕ)
    (normalL normalR signsL signsR : Fin k → Bool) (run : ℤ)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) : LowRunFactors ℤ M k :=
  let l := walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
    (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR)
  let r := walshTranslatedBand right (shiftsL.get i) (shiftsR.get j)
  let cropL := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false good Γ Ξ l run w.1 w.2)
  let cropR := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true good Γ Ξ r run w.1 w.2)
  lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
    QL QR normalL normalR signsL signsR

open Classical in
/-- The live product of a padded tensor tile is the requested regional
channel coefficient when its stored column uses the cropped translated root. -/
theorem selectorLowGroupedCroppedTile_coeff
    {w M k rows inner cols : ℕ} {Region : Type*}
    (J : SelectorTileScheduledJob w)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [decL : DecidablePred insideL] [decR : DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (side : Bool) (channel : Finset (LowRunSite M))
    (inside : Fin k ⊕ Fin k → Prop) [dec : DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin cols → LowRunOuterLetters k → ℤ[X]) (degree : Fin cols → ℕ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (r : Fin rows) (j : Fin cols)
    (hGroup : lowWindowMixedGroupKey inside (labels r) = group)
    (t : ℕ) (ht : t < J.b.count)
    (hr : J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows r))
    (hc : J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols j))
    (hInside : inside = if side then insideR else insideL)
    (hCap : cap = if side then capR rR+capL rL else capL rL+capR rR)
    (hLabel : labels r = if side
      then Sum.elim (fun j => (normalR j,signsR j)) (fun j => (normalL j,signsL j))
      else Sum.elim (fun j => (normalL j,signsL j)) (fun j => (normalR j,signsR j)))
    (hRaw : raw j = if side
      then lowRunChannelRoot true (fun a => walshRegionalCrop regions sites capR capL right
        (a.1 ∘ (binaryLocatorIndex M k QR).symm,a.2 ∘ (binaryLocatorIndex M k QL).symm)) channel
      else lowRunChannelRoot false (fun a => walshRegionalCrop regions sites capL capR left
        (a.1 ∘ (binaryLocatorIndex M k QL).symm,a.2 ∘ (binaryLocatorIndex M k QR).symm)) channel) :
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR normalL normalR signsL signsR
    J.b.value t = (lowRunChannelPolynomial side (if side then factors.right else factors.left)
      channel).coeff (degree j) := by
  rw [selectorLowGroupedPaddedTile_coeff J inside cap group coordinate labels raw degree
    hRows hInner hCols hA hB r j hGroup t ht hr hc]
  have hRegional := selectorLowRegionalWindow_operand left right QL QR normalL normalR signsL signsR
    regions sites capL capR rL rR hrL hrR insideL insideR hLN hLO hRN hRO channel
  dsimp only at hRegional ⊢
  cases side
  · simp only [Bool.false_eq_true,ite_false] at hInside hCap hLabel hRaw ⊢
    subst inside cap
    have hDec : dec = decL := Subsingleton.elim ..
    subst dec
    rw [hLabel,hRaw,hRegional.1]
  · simp only [ite_true] at hInside hCap hLabel hRaw ⊢
    subst inside cap
    have hDec : dec = decR := Subsingleton.elim ..
    subst dec
    rw [hLabel,hRaw,hRegional.2]

/-- Actual regional factors using the sorted cache of first-accept routes.
The input band tables are in native, pre-Walsh coordinates. -/
noncomputable def selectorLowCachedRegionalFoldFactors
    {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) : LowRunFactors R M k :=
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let left' := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let right' := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  let leftRaw := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false (if phaseMasks then {QL} else good) Γ Ξ left' run w.1 w.2)
  let rightRaw := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true (if phaseMasks then {QR} else good) Γ Ξ right' run w.1 w.2)
  lowRunRawFactors (fun a b => leftRaw (a,b)) (fun a b => rightRaw (a,b))
    QL QR normalL normalR signsL signsR

/-- Build low/high factors from shared source-gated operands. The
locator selects the contraction, while each operand reads the full catalog. -/
noncomputable def selectorLowSourceGatedRegionalFoldFactors
    {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) : LowRunFactors R M k :=
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  let raw := walshRegionalSourceGatedOperands good Γ Ξ left right
    shiftsL shiftsR regions sites capL capR i j run
  lowRunRawFactors (fun a b => raw.1 (a,b)) (fun a b => raw.2 (a,b))
    QL QR normalL normalR signsL signsR

open Classical in
theorem selectorLowCachedRegionalFold_lowHigh {R : Type} [CommRing R] {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform R M k) (QL QR : WalshBandBlock M k)
    (hL : QL ∈ good) (hR : QR ∈ good)
    (hgL : binaryLocatorGood (Γ,Ξ) QL = true) (hgR : binaryLocatorGood (Γ,Ξ) QR = true)
    (hrL : goodRestriction (binaryLocatorIndex M k QL) Γ = true)
    (hrR : goodRestriction (binaryLocatorIndex M k QR) Γ = true)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ)
    (coverL : ∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood Γ QL regions sites capL
      (walshVectorEquiv M q) s = true)
    (coverR : ∀ q, ∃ t ∈ shiftsR, walshRegionalTranslationGood Γ QR regions sites capR
      (walshVectorEquiv M q) t = true) (phaseMasks : Bool := false) :
    (∑ i : Fin shiftsL.length, ∑ j : Fin shiftsR.length,
      ∑ run ∈ Finset.Icc (-((M+k : ℕ) : ℤ)) (M+k : ℕ),
        let factors := selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
          shiftsL shiftsR regions sites capL capR i j run phaseMasks
        lowRunNumerator factors (cutoff i j run) + highRunNumerator factors (cutoff i j run)) =
      4^(M+k) * ∑ h, left QL normalL aL h * right QR normalR aR h := by
  cases phaseMasks
  · exact walshRegionalSortedCatalogLowHigh_correct good Γ Ξ left right QL QR hL hR hgL hgR hrL hrR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR cutoff coverL coverR
  · exact walshRegionalSortedCatalogLowHigh_singleton_correct good Γ Ξ left right QL QR
      hL hR hgL hgR hrL hrR normalL normalR aL aR shiftsL shiftsR regions sites capL capR
      cutoff coverL coverR

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Each region record holds its physical mask address and the two caps
in operand order. The gate multiplies the 0/1 results without heap writes. -/
def selectorLowRegionalCapsBody (pCap : ℕ) : Stmt :=
  .set 5 (k 1) ;;
  .for 7 (v 2)
    (.call pCap [v 0,v 1,M (v 4 +' k 3 *' v 7),v 3,
        M (v 4 +' k 3 *' v 7 +' k 1),M (v 4 +' k 3 *' v 7 +' k 2)] 6 ;;
      .set 5 (v 5 *' v 6) ;;
      .set 6 (k 0)) ;;
  .set 0 (v 5)

def selectorLowRegionalCapsTime (regions len : ℕ) : ℕ :=
  regions*(walshRegionalCapTime len+110)+30

def selectorLowRegionalCapPass {len : ℕ} (normal : Fin len → Fin 4)
    (opposite : Fin len → Fin 3) (sites : Finset (Fin len)) (capN capO : ℕ) : Prop :=
  (alignedNormalRare normal ∩ sites).card ≤ capN ∧
    (alignedOppositeRare opposite ∩ sites).card ≤ capO



/-- Keep the weighted reader ABI. The two words after its 43-field
context provide the crop record count and base. -/
def selectorLowRegionalCroppedOperandBody (pCaps pRead : ℕ) : Stmt :=
  .call pCaps [v 0,v 1,M (v 6 +' k 43),v 2,M (v 6 +' k 44)] 7 ;;
  .ite (v 7 =' k 1) (.call pRead [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0) (.set 0 (k 0))

def selectorLowRegionalCroppedOperandTime (regions len readTick : ℕ) : ℕ :=
  selectorLowRegionalCapsTime regions len+readTick+90


/-- The cropped physical scalar expressed in aligned channel-sweep coordinates. -/
def selectorLowCroppedAlignedRaw {M k : ℕ} {Region : Type*}
    (right : Bool) (run : ℤ) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2)) (band : WalshBandTransform ℤ M k)
    (QN QO : WalshBandBlock M k) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capN capO : Region → ℕ) :
    AlignedRawHalf M k → ℤ :=
  fun w => walshRegionalCrop regions sites capN capO
    (fun w => walshGlobalOperand right good Γ Ξ band run w.1 w.2)
    (w.1 ∘ (binaryLocatorIndex M k QN).symm,w.2 ∘ (binaryLocatorIndex M k QO).symm)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightLowRowExpr (j : ℕ) : Expr :=
  if j = 1 then v 1 else M (v 0 +' k (if j = 0 then 0 else j-1))















end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def regionalRound : Stmt :=
  .ite (M (v 1 +' v 5) =' k 1)
    (.ite (M (v 0 +' v 5) =' v 3) (.set 4 (v 4 +' k 1)) .skip)
    .skip

private theorem regionalRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d regionalRound a b t)
    (hMask : a.loc 1+a.loc 5 ∈ r) (hWord : a.loc 0+a.loc 5 ∈ r) :
    OracleNativeInitializedExec lim P d regionalRound a b t r r ∧
      ∀ i ≠ 4, b.loc i = a.loc i := by
  unfold regionalRound at h ⊢
  have hm : OracleNativeConditionReads a r (M (v 1 +' v 5) =' k 1) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval]
  have hw : OracleNativeConditionReads a r (M (v 0 +' v 5) =' v 3) := by
    simpa [OracleNativeConditionReads,OracleNativeExpressionReads,Expr.val,Op.eval]
  cases h with
  | iteFalse hs hc hSkip =>
    cases hSkip
    exact ⟨.iteFalse hs hc hm .skip, fun _ _ => rfl⟩
  | iteTrue hs hc hInner =>
    cases hInner with
    | iteFalse hs' hc' hSkip =>
      cases hSkip
      exact ⟨.iteTrue hs hc hm (.iteFalse hs' hc' hw .skip),fun _ _ => rfl⟩
    | iteTrue hs' hc' hSet =>
      cases hSet with
      | set hSafe =>
        exact ⟨.iteTrue hs hc hm (.iteTrue hs' hc' hw (.set hSafe ⟨trivial,trivial⟩)),
          fun i hi => Function.update_of_ne hi ..⟩

private theorem regionalLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {a b : State} {r : Set ℤ}
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 5 <' v 2) (.seq regionalRound (.set 5 (v 5 +' k 1))))
    (hStart : 0 ≤ a.loc 5)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1+i ∈ r ∧ a.loc 0+i ∈ r) :
    OracleNativeInitializedExec lim P d s a b t r r := by
  induction h with
  | whileFalse hs hc =>
    cases hCode
    exact .whileFalse hs hc ⟨trivial,trivial⟩
  | @whileTrue _ beg mid _ _ _ _ _ hs hc hRound hTail _ ihTail =>
    cases hCode
    have hlt : beg.loc 5 < beg.loc 2 := hc
    obtain ⟨hm,hw⟩ := hReady _ hStart hlt
    cases hRound with
    | seq hRound hInc =>
      obtain ⟨hRound',hLoc⟩ := regionalRound_initialized hRound hm hw
      cases hInc with
      | set hSafe =>
        refine .whileTrue hs hc ⟨trivial,trivial⟩ (.seq hRound' (.set hSafe ⟨trivial,trivial⟩)) (ihTail rfl ?_ ?_)
        · simp [Expr.val,Op.eval,hLoc 5 (by decide)]
          omega
        · intro i hi hEnd
          simpa [Function.update_of_ne,hLoc 0 (by decide),hLoc 1 (by decide)] using
            hReady i hi (by simpa [Function.update_of_ne,hLoc 2 (by decide)] using hEnd)
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Every regional scan read comes from the loaded symbol and region columns.
The calculation leaves the initialization set intact. -/
theorem walshRegionalCount_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshRegionalCountBody a b t)
    (hReady : ∀ i : ℤ, 0 ≤ i → i < a.loc 2 → a.loc 1+i ∈ r ∧ a.loc 0+i ∈ r) :
    OracleNativeInitializedExec lim P d walshRegionalCountBody a b t r r := by
  unfold walshRegionalCountBody Stmt.for at h ⊢
  cases h with
  | seq hFor hOut =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hSafe =>
        cases hOut with
        | set hOut =>
          refine .seq (.seq (.set hSafe trivial)
            (regionalLoop_initialized hLoop rfl (by simp [Expr.val]) ?_)) (.set hOut trivial)
          intro i hi hEnd
          simpa [Function.update_of_ne] using hReady i hi (by simpa [Function.update_of_ne] using hEnd)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightRegionalCapsRound (pCap : ℕ) : Stmt :=
  .call pCap [v 0,v 1,M (v 4 +' k 3 *' v 7),v 3,
      M (v 4 +' k 3 *' v 7 +' k 1),M (v 4 +' k 3 *' v 7 +' k 2)] 6 ;;
  .set 5 (v 5 *' v 6) ;;
  .set 6 (k 0)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light


private def oracleLightRadixUnpackRound (pDiv : ℕ) : Stmt :=
  .set 8 (v 6 -' k 1 -' v 7) ;;
  .call pDiv [v 0,v 1,v 2,v 3,v 4,v 5 +' v 8] 0















end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
namespace APSPResearch
open Light APSP.PriceCertificate

private def phaseBitRound : Stmt :=
  .set 4 (v 3 -' k 1 -' v 6) ;;
  .set 7 (M (v 1 +' v 4)) ;;
  .set 5 (k 0) ;;
  walshMiddleXorDropBody 0 ;;
  .store (v 2 +' v 4) (v 5)

private theorem phaseBitRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d phaseBitRound a b t)
    (hCell : a.loc 1+(a.loc 3-1-a.loc 6) ∈ r) :
    OracleNativeInitializedExec lim P d phaseBitRound a b t r
      (insert (a.loc 2+(a.loc 3-1-a.loc 6)) r) := by
  unfold phaseBitRound at h ⊢
  cases h with | seq hAt h =>
  cases hAt with | set hAt =>
  cases h with | seq hPow h =>
  cases hPow with | set hPow =>
  cases h with | seq hZero h =>
  cases hZero with | set hZero =>
  cases h with | @seq _ _ middle _ _ _ _ _ hDrop hStore =>
  have hD2 := hDrop.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
  have hD4 := hDrop.loc_eq_of_notMem_assigns (y := 4) (by decide +revert)
  have hDropFixed {u : ℕ} {first after : State} (hd : Exec lim P d (walshMiddleXorDropBody 0) first after u) :
      OracleNativeInitializedExec lim P d (walshMiddleXorDropBody 0) first after u r r := by
    unfold walshMiddleXorDropBody at hd ⊢
    cases hd with
    | iteTrue hs hc hSkip =>
      cases hSkip
      exact .iteTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]) .skip
    | iteFalse hs hc hSeq =>
      cases hSeq with | seq hA hB =>
      cases hA with | set hA =>
      cases hB with | set hB =>
      exact .iteFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq (.set hA (by simp [OracleNativeExpressionReads])) (.set hB (by simp [OracleNativeExpressionReads])))
  cases hStore with | store hAddr hValue hFit =>
  refine .seq (.set hAt (by simp [OracleNativeExpressionReads]))
    (.seq (.set hPow ?_) (.seq (.set hZero trivial) (.seq (hDropFixed hDrop) ?_)))
  · refine ⟨⟨trivial,trivial⟩,?_⟩
    simpa [Expr.val,Op.eval,Function.update_of_ne] using hCell
  · have ht : Expr.val middle (v 2 +' v 4) = a.loc 2+(a.loc 3-1-a.loc 6) := by
      simp [Expr.val,Op.eval,hD2,hD4,Function.update_of_ne]
    rw [← ht]
    exact .store hAddr hValue hFit (by simp [OracleNativeExpressionReads]) trivial

/-- The ranked phase's packed-mask decoder fills the entire bit scratch
by reading only its authenticated powers. -/
theorem oracleLightWalshPackedSelectorBits_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d walshPackedSelectorBitsBody a b t)
    (hPowers : OracleWalshInitializedRange r (a.loc 1) (a.loc 3)) :
    ∃ ready, OracleNativeInitializedExec lim P d walshPackedSelectorBitsBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 2) (a.loc 3) := by
  have loop {u : ℕ} {s : Stmt} {before after : State}
      (hr : Exec lim P d s before after u)
      (hCode : s = .while (v 6 <' v 3) (phaseBitRound ;; .set 6 (v 6 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hP : before.loc 1 = a.loc 1) (hD : before.loc 2 = a.loc 2)
      (hN : before.loc 3 = a.loc 3) (hI : 0 ≤ before.loc 6)
      (hHigh : ∀ j : ℤ, a.loc 3-before.loc 6 ≤ j → j < a.loc 3 → a.loc 2+j ∈ live) :
      ∃ ready, OracleNativeInitializedExec lim P d s before after u live ready ∧
        OracleWalshInitializedRange ready (a.loc 2) (a.loc 3) := by
    clear h
    induction hr generalizing live with
    | @whileFalse dep before cond body hs hc =>
      cases hCode
      have hc' : ¬ before.loc 6 < before.loc 3 := hc
      exact ⟨live,.whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]),
        fun j hj hl => hHigh j (by omega) hl⟩
    | @whileTrue dep before mid after cond body t₁ t₂ hs hc hRound _ _ ih =>
      cases hCode
      have hlt : before.loc 6 < before.loc 3 := hc
      cases hRound with | seq hStep hInc =>
      have h1 := hStep.loc_eq_of_notMem_assigns (y := 1) (by decide +revert)
      have h2 := hStep.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
      have h3 := hStep.loc_eq_of_notMem_assigns (y := 3) (by decide +revert)
      have h6 := hStep.loc_eq_of_notMem_assigns (y := 6) (by decide +revert)
      let writeAddr := before.loc 2+(before.loc 3-1-before.loc 6)
      have hCell : before.loc 1+(before.loc 3-1-before.loc 6) ∈ live := by
        rw [hP]
        exact hLive (hPowers _ (by omega) (by omega))
      have hTrack := phaseBitRound_initialized hStep hCell
      cases hInc with | set hInc =>
      obtain ⟨ready,hTail,hAll⟩ := ih rfl (insert writeAddr live) (hLive.trans (Set.subset_insert _ _))
        (by simpa [Function.update_of_ne,h1] using hP) (by simpa [Function.update_of_ne,h2] using hD)
        (by simpa [Function.update_of_ne,h3] using hN) (by simp [Expr.val,Op.eval,h6]; omega) (by
          intro j hj hl
          simp [Expr.val,Op.eval,h6] at hj
          by_cases he : j = before.loc 3-1-before.loc 6
          · apply Or.inl
            simp [writeAddr,he,hD]
          · exact Or.inr (hHigh j (by omega) hl))
      exact ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
        (.seq hTrack (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hAll⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshPackedSelectorBitsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hLive⟩ := loop hLoop rfl r Set.Subset.rfl
    (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne])
    (by simp [Expr.val]) (by intro j hj hl; simp [Expr.val] at hj; omega)
  exact ⟨ready,.seq (.seq (.set hZero trivial) hTrack) (.set hRet trivial),hLive⟩

set_option maxHeartbeats 2200000 in

private def phaseLocatorCount {n : ℕ} (s : Finset (Fin n)) (idx : ℕ) : ℕ :=
  (s.filter (fun i => n-idx ≤ i.val)).card

private theorem phaseLocatorCount_succ {n idx : ℕ} (s : Finset (Fin n)) (hi : idx < n) :
    phaseLocatorCount s (idx+1) =
      phaseLocatorCount s idx + if (⟨n-1-idx,by omega⟩ : Fin n) ∈ s then 1 else 0 := by
  let next : Fin n := ⟨n-1-idx,by omega⟩
  have hEq : s.filter (fun i => n-(idx+1) ≤ i.val) =
      if next ∈ s then insert next (s.filter (fun i => n-idx ≤ i.val))
      else s.filter (fun i => n-idx ≤ i.val) := by
    ext j
    simp only [Finset.mem_filter]
    by_cases hn : next ∈ s
    · simp only [hn,ite_true,Finset.mem_insert,Finset.mem_filter]
      constructor
      · intro ⟨hj,hl⟩
        by_cases he : j = next
        · exact Or.inl he
        · exact Or.inr ⟨hj,by
            have hh : j.val ≠ next.val := fun heq => he (Fin.ext heq)
            dsimp [next] at hh
            omega⟩
      · rintro (rfl | ⟨hj,hb⟩)
        · exact ⟨hn,by dsimp [next]; omega⟩
        · exact ⟨hj,by omega⟩
    · simp only [hn,ite_false,Finset.mem_filter]
      have he : j ∈ s → j.val ≠ next.val := by
        intro hj he
        exact hn (Fin.ext he ▸ hj)
      constructor
      · intro ⟨hj,hl⟩
        have hj' := he hj
        dsimp [next] at hj'
        exact ⟨hj,by omega⟩
      · exact fun ⟨hj,hl⟩ => ⟨hj,by omega⟩
  unfold phaseLocatorCount
  rw [hEq]
  change _ = _ + if next ∈ s then 1 else 0
  split
  · rename_i h
    rw [Finset.card_insert_of_notMem]
    intro hOld
    have hlt := (Finset.mem_filter.mp hOld).2
    dsimp [next] at hlt
    omega
  · rename_i h
    simp [h]

private def phaseLocatorRound : Stmt :=
  .set 7 (v 3 -' k 1 -' v 6) ;;
    .ite (M (v 0 +' v 7) =' k 1)
      (.store (v 1 +' v 4) (v 7) ;; .set 4 (v 4 +' k 1))
      (.store (v 2 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1))

/-- The selected and complement counters identify the actual packed
positions written by the ranked phase's locator-list builder. -/
theorem oracleLightWalshMaskLocatorLists_initialized
    {lim : Limits} {P : Program} {d t bits chosen excluded n : ℕ} {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (s : Finset (Fin n))
    (hBits : OracleWalshInitializedRange r bits n)
    (hBitChosen : Apart bits n chosen s.card) (hBitExcluded : Apart bits n excluded sᶜ.card)
    (hInput : ∀ j : Fin n, μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)))
    (h : Exec lim P d walshMaskLocatorListsBody ⟨frame [bits,chosen,excluded,n,0,0],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d walshMaskLocatorListsBody
      ⟨frame [bits,chosen,excluded,n,0,0],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready chosen s.card ∧ OracleWalshInitializedRange ready excluded sᶜ.card := by
  have loop {u : ℕ} {code : Stmt} {before after : State}
      (hr : Exec lim P d code before after u)
      (hCode : code = .while (v 6 <' v 3) (phaseLocatorRound ;; .set 6 (v 6 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live) (idx : ℕ) (hi : idx ≤ n)
      (h0 : before.loc 0 = bits) (h1 : before.loc 1 = chosen) (h2 : before.loc 2 = excluded)
      (h3 : before.loc 3 = n) (h4 : before.loc 4 = phaseLocatorCount s idx)
      (h5 : before.loc 5 = phaseLocatorCount sᶜ idx) (h6 : before.loc 6 = idx)
      (hBitNow : ∀ j : Fin n, before.mem (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)))
      (hChosen : OracleWalshInitializedRange live chosen (phaseLocatorCount s idx))
      (hExcluded : OracleWalshInitializedRange live excluded (phaseLocatorCount sᶜ idx)) :
      ∃ ready, OracleNativeInitializedExec lim P d code before after u live ready ∧
        OracleWalshInitializedRange ready chosen s.card ∧ OracleWalshInitializedRange ready excluded sᶜ.card := by
    clear h
    induction hr generalizing live idx with
    | @whileFalse dep before cond body hs hc =>
      cases hCode
      have hEnd : ¬ before.loc 6 < before.loc 3 := hc
      have hIdx : idx = n := by omega
      subst idx
      simpa [phaseLocatorCount] using
        (show ∃ ready, OracleNativeInitializedExec lim P dep _ before before _ live ready ∧
          OracleWalshInitializedRange ready chosen (phaseLocatorCount s n) ∧
          OracleWalshInitializedRange ready excluded (phaseLocatorCount sᶜ n) from
          ⟨live,.whileFalse hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads]),hChosen,hExcluded⟩)
    | @whileTrue dep before mid after cond body t₁ t₂ hs hc hRound _ _ ih =>
      cases hCode
      have hRun : before.loc 6 < before.loc 3 := hc
      have hI : idx < n := by omega
      let j : Fin n := ⟨n-1-idx,by omega⟩
      have hJ : before.loc 3-1-before.loc 6 = (j.val : ℤ) := by dsimp [j]; omega
      have hL : (bits : ℤ)+(j.val : ℤ) ∈ live := hLive (hBits j.val (by positivity) (by exact_mod_cast j.isLt))
      have hSuccS := phaseLocatorCount_succ s hI
      have hSuccC := phaseLocatorCount_succ sᶜ hI
      change phaseLocatorCount s (idx+1) = phaseLocatorCount s idx + if j ∈ s then 1 else 0 at hSuccS
      change phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx + if j ∈ sᶜ then 1 else 0 at hSuccC
      have hCountBound {q : Finset (Fin n)} : phaseLocatorCount q (idx+1) ≤ q.card := Finset.card_filter_le ..
      let condState : State := ⟨Function.update before.loc 7 (j.val : ℤ),before.mem⟩
      have hCondRead : OracleNativeConditionReads condState live (M (v 0 +' v 7) =' k 1) := by
        refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
        simpa [condState,Expr.val,Op.eval,Function.update_of_ne,h0] using hL
      have hCond : (M (v 0 +' v 7)).val condState = walshLocatorBitWord (decide (j ∈ s)) := by
        change before.mem (before.loc 0+(j.val : ℤ)).toNat = _
        rw [h0,← Nat.cast_add,Int.toNat_natCast]
        exact hBitNow j
      have hExtend {base count : ℕ} (hOld : OracleWalshInitializedRange live base count) :
          OracleWalshInitializedRange (insert ((base : ℤ)+count) live) base (((count+1 : ℕ) : ℤ)) := by
        intro off hOff hLt
        by_cases he : off = (count : ℤ)
        · rw [he]; exact Set.mem_insert _ _
        · exact Or.inr (hOld off hOff (by omega))
      have hKeepBits {base width cnt : ℕ} (hSep : Apart bits n base width) (hCount : cnt < width) (word : ℤ) :
          ∀ t : Fin n, Function.update before.mem (base+cnt) word (bits+t.val) =
            walshLocatorBitWord (decide (t ∈ s)) := by
        intro t
        rw [Function.update_of_ne (show bits+t.val ≠ base+cnt by
          have ht := t.isLt
          unfold Apart at hSep
          omega)]
        exact hBitNow t
      cases hRound with | seq hCore hInc =>
      unfold phaseLocatorRound at hCore
      cases hCore with | seq hIndex hBranch =>
      cases hIndex with | set hIndex =>
      cases hBranch with
      | iteTrue hSafe hTaken hStep =>
        have hIn : j ∈ s := by
          have hh : (M (v 0 +' v 7)).val condState = 1 := by
            change Cond.Holds condState (M (v 0 +' v 7) =' k 1)
            change Cond.Holds ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩
              (M (v 0 +' v 7) =' k 1) at hTaken
            rwa [hJ] at hTaken
          rw [hCond] at hh
          by_contra he
          simp [he,walshLocatorBitWord] at hh
        have hSC : phaseLocatorCount s (idx+1) = phaseLocatorCount s idx+1 := by simpa [hIn] using hSuccS
        have hCC : phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx := by simpa [hIn] using hSuccC
        have hFit : phaseLocatorCount s idx < s.card := by have hB := hCountBound (q := s); omega
        cases hStep with | seq hStore hAdd =>
        cases hStore with | store hAddr hValue hStoreFit =>
        cases hAdd with | set hAdd =>
        cases hInc with | set hInc =>
        let addr := (chosen : ℤ)+phaseLocatorCount s idx
        have hAddrNat : addr.toNat = chosen+phaseLocatorCount s idx := by unfold addr; omega
        dsimp [addr] at hAddrNat
        obtain ⟨ready,hTail,hS,hC⟩ := ih rfl (insert addr live) (hLive.trans (Set.subset_insert _ _)) (idx+1)
          (by omega) (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
          (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h4,hSC,Nat.cast_add])
          (by simp [Function.update_of_ne,h5,hCC])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h6,Nat.cast_add])
          (by simpa [Expr.val,Op.eval,Function.update_of_ne,h1,h4,hJ,hAddrNat] using
            hKeepBits hBitChosen hFit (j.val : ℤ))
          (by simpa [addr,hSC] using hExtend hChosen)
          (by simpa [hCC] using hExcluded.mono (Set.subset_insert addr live))
        refine ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
          (.seq (.seq (.set hIndex (by simp [OracleNativeExpressionReads])) (.iteTrue hSafe hTaken ?_
            (.seq ?_ (.set hAdd (by simp [OracleNativeExpressionReads])))))
             (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hS,hC⟩
        · change OracleNativeConditionReads
            ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩ live (M (v 0 +' v 7) =' k 1)
          rw [hJ]
          exact hCondRead
        · simpa [addr,Expr.val,Op.eval,Function.update_of_ne,h1,h4] using
            OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hValue hStoreFit
              (by simp [OracleNativeExpressionReads]) trivial
      | iteFalse hSafe hTaken hStep =>
        have hOut : j ∉ s := by
          have hh : (M (v 0 +' v 7)).val condState ≠ 1 := by
            change ¬ Cond.Holds condState (M (v 0 +' v 7) =' k 1)
            change ¬ Cond.Holds ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩
              (M (v 0 +' v 7) =' k 1) at hTaken
            rwa [hJ] at hTaken
          rw [hCond] at hh
          intro he
          simp [he,walshLocatorBitWord] at hh
        have hSC : phaseLocatorCount s (idx+1) = phaseLocatorCount s idx := by simpa [hOut] using hSuccS
        have hCC : phaseLocatorCount sᶜ (idx+1) = phaseLocatorCount sᶜ idx+1 := by simpa [hOut] using hSuccC
        have hFit : phaseLocatorCount sᶜ idx < sᶜ.card := by have hB := hCountBound (q := sᶜ); omega
        cases hStep with | seq hStore hAdd =>
        cases hStore with | store hAddr hValue hStoreFit =>
        cases hAdd with | set hAdd =>
        cases hInc with | set hInc =>
        let addr := (excluded : ℤ)+phaseLocatorCount sᶜ idx
        have hAddrNat : addr.toNat = excluded+phaseLocatorCount sᶜ idx := by unfold addr; omega
        dsimp [addr] at hAddrNat
        obtain ⟨ready,hTail,hS,hC⟩ := ih rfl (insert addr live) (hLive.trans (Set.subset_insert _ _)) (idx+1)
          (by omega) (by simp [Function.update_of_ne,h0]) (by simp [Function.update_of_ne,h1])
          (by simp [Function.update_of_ne,h2]) (by simp [Function.update_of_ne,h3])
          (by simp [Function.update_of_ne,h4,hSC])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h5,hCC,Nat.cast_add])
          (by simp [Expr.val,Op.eval,Function.update_of_ne,h6,Nat.cast_add])
          (by simpa [Expr.val,Op.eval,Function.update_of_ne,h2,h5,hJ,hAddrNat] using
            hKeepBits hBitExcluded hFit (j.val : ℤ))
          (by simpa [hSC] using hChosen.mono (Set.subset_insert addr live))
          (by simpa [addr,hCC] using hExtend hExcluded)
        refine ⟨ready,.whileTrue hs hc (by simp [OracleNativeConditionReads,OracleNativeExpressionReads])
          (.seq (.seq (.set hIndex (by simp [OracleNativeExpressionReads])) (.iteFalse hSafe hTaken ?_
            (.seq ?_ (.set hAdd (by simp [OracleNativeExpressionReads])))))
             (.set hInc (by simp [OracleNativeExpressionReads]))) hTail,hS,hC⟩
        · change OracleNativeConditionReads
            ⟨Function.update before.loc 7 (before.loc 3-1-before.loc 6),before.mem⟩ live (M (v 0 +' v 7) =' k 1)
          rw [hJ]
          exact hCondRead
        · simpa [addr,Expr.val,Op.eval,Function.update_of_ne,h2,h5] using
            OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hValue hStoreFit
              (by simp [OracleNativeExpressionReads]) trivial
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold walshMaskLocatorListsBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  have hZero (q : Finset (Fin n)) : phaseLocatorCount q 0 = 0 := by
    unfold phaseLocatorCount
    simp only [Nat.sub_zero,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact (Nat.not_le_of_gt i.isLt) (Finset.mem_filter.mp hi).2
  obtain ⟨ready,hTrack,hS,hC⟩ := loop hLoop rfl r Set.Subset.rfl 0 (by omega)
    (by simp [frame,Function.update_of_ne]) (by simp [frame,Function.update_of_ne])
    (by simp [frame,Function.update_of_ne]) (by simp [frame,Function.update_of_ne])
    (by simp [frame,Function.update_of_ne,hZero]) (by simp [frame,Function.update_of_ne,hZero])
    (by simp [Expr.val]) hInput (by intro i hi hl; simp [hZero] at hl; omega)
    (by intro i hi hl; simp [hZero] at hl; omega)
  exact ⟨ready,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hS,hC⟩

/-- Decode the actual packed mask and initialize the combined private
and suffix locator array. -/
theorem oracleLightWalshPackedMaskLocator_initialized
    {lim : Limits} {P : Program} {d t pBits pLists powers scratch dst M k : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (Q : WalshBandBlock M k)
    (hB : P[pBits]? = some walshPackedSelectorBitsBody) (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hPowSep : Apart powers (M+k) scratch (M+k))
    (hDstSep : Apart scratch (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word)
    (hPowerLive : OracleWalshInitializedRange r powers (M+k : ℕ))
    (h : Exec lim P d (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,powers,scratch,dst,M,k],μ⟩ out t) :
    ∃ ready, OracleNativeInitializedExec lim P d (walshPackedMaskLocatorBody pBits pLists)
      ⟨frame [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,powers,scratch,dst,M,k],μ⟩ out t r ready ∧
      OracleWalshInitializedRange ready dst (M+k : ℕ) := by
  unfold walshPackedMaskLocatorBody at h ⊢
  cases h with | seq hDecode hSplit =>
  cases hDecode with | @call _ _ decoded _ _ _ _ decodeTime hDecodeArgs hDecodeCode hDecodeDepth hDecodeRun =>
  rw [hB,Option.some.injEq] at hDecodeCode
  cases hDecodeCode
  let word := fun j : Fin (M+k) => decide (j ∈ Q.val)
  have hDecode' : Exec lim P (d+1) walshPackedSelectorBitsBody
      ⟨frame [(walshWordIndex (M+k) word).val,powers,scratch,(M+k : ℕ)],μ⟩ decoded decodeTime := by
    simpa [frame,Expr.val,Op.eval,Nat.cast_add,word] using hDecodeRun
  obtain ⟨bitLive,hBitTrack,hBitLive⟩ := oracleLightWalshPackedSelectorBits_initialized hDecode'
    (by simpa [frame] using hPowerLive)
  have hBitSem := walshPackedSelectorBits_meets (d := d+1) word hB hPowers hPow hScratch hPowSep hSpace hOne hBound
  obtain ⟨bitCode,hBitCode,expected,_,hExpected,_,hPost⟩ := hBitSem
  rw [hB,Option.some.injEq] at hBitCode
  subst bitCode
  have hEq := (oracleNativeExec_unique hExpected hDecode').1
  subst expected
  cases hSplit with | @call _ _ final _ _ _ _ splitTime hSplitArgs hSplitCode hSplitDepth hSplitRun =>
  rw [hL,Option.some.injEq] at hSplitCode
  cases hSplitCode
  have hSplit' : Exec lim P (d+1) walshMaskLocatorListsBody
      ⟨frame [scratch,dst,dst+M,((M+k : ℕ) : ℤ),0,0],decoded.mem⟩ final splitTime := by
    simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hSplitRun
  have hc : Q.val.card = M := Q.property
  have hcc : Q.valᶜ.card = k := by simp [Finset.card_compl,hc]
  have hBitA : Apart scratch (M+k) dst Q.val.card := by
    unfold Apart at hDstSep ⊢
    omega
  have hBitB : Apart scratch (M+k) (dst+M) Q.valᶜ.card := by
    unfold Apart at hDstSep ⊢
    omega
  obtain ⟨ready,hSplitTrack,hChosen,hExcluded⟩ := oracleLightWalshMaskLocatorLists_initialized Q.val
    (by simpa [frame] using hBitLive) hBitA hBitB hPost.2.1 hSplit'
  refine ⟨ready,.seq (r' := bitLive)
    (.call (σ' := decoded) hDecodeArgs (by simp [OracleNativeExpressionReads]) hB hDecodeDepth ?_)
    (.call (σ' := final) hSplitArgs (by simp [OracleNativeExpressionReads]) hL hSplitDepth ?_),?_⟩
  · simpa [frame,Expr.val,Op.eval,Nat.cast_add,word] using hBitTrack
  · simpa [frame,Expr.val,Op.eval,Function.update_of_ne,Nat.cast_add] using hSplitTrack
  · intro i hi hl
    by_cases hInner : i < M
    · exact hChosen i hi (by rwa [hc])
    · have hr := hExcluded (i-M) (by omega) (by omega)
      have he : (((dst+M : ℕ) : ℤ))+(i-M) = (dst : ℤ)+i := by push_cast; omega
      rwa [he] at hr

private def phaseScatterContextBody : Stmt :=
  .store (v 13) (v 6) ;;
  .store (v 13 +' k 1) (v 7) ;;
  .store (v 13 +' k 2) (v 11) ;;
  .store (v 13 +' k 3) (v 12) ;;
  .store (v 13 +' k 4) (v 8) ;;
  .store (v 13 +' k 5) (v 9) ;;
  .set 0 (k 0)











/-- The enclosing phase entry reads its configuration
and decoded record fields, then forwards the initializer's authenticated
memory and live regions to the batch call. -/
theorem oracleLightSelectorLowInitializedPhase_initialized
    {lim : Limits} {P : Program} {d t pSetup pBatch cfg record dst : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} {setup batch : Stmt}
    (phaseReady : (ℕ → ℤ) → Set ℤ → Prop)
    (hSetup : P[pSetup]? = some setup) (hBatch : P[pBatch]? = some batch)
    (hCfg : OracleWalshInitializedRange r cfg 44)
    (hRecord : OracleWalshInitializedRange r record 8)
    (h : Exec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t)
    (hPrepare : ∀ after work,
      Exec lim P (d+1) setup ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work →
      ∃ ready, OracleNativeInitializedExec lim P (d+1) setup
        ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ after work r ready ∧ phaseReady after.mem ready)
    (hRun : ∀ (before after : State) work ready, r ⊆ ready → phaseReady before.mem ready →
      Exec lim P (d+1) batch ⟨frame [cfg,record,dst],before.mem⟩ after work →
      ∃ ready', OracleNativeInitializedExec lim P (d+1) batch
        ⟨frame [cfg,record,dst],before.mem⟩ after work ready ready') :
    ∃ ready, OracleNativeInitializedExec lim P d (selectorLowInitializedPhaseBody pSetup pBatch)
      ⟨frame [cfg,record,dst],μ⟩ out t r ready := by
  let phaseExpr (j : ℕ) : Expr := if j = 31 then v 1 else
    match selectorLowPhaseHeaderField j with
    | some off => M (v 1 +' k off)
    | none => M (v 0 +' k (5+j))
  let a := State.mk (frame [cfg,record,dst]) μ
  have hHeader : ((List.range 39).map phaseExpr).map (·.val a) = selectorLowPhaseHeaderArgs μ cfg record := by
    simp only [selectorLowPhaseHeaderArgs,List.map_map]
    apply List.map_congr_left
    intro j hj
    by_cases hPointer : j = 31
    · simp [phaseExpr,a,frame,hPointer,Expr.val]
    · cases hField : selectorLowPhaseHeaderField j with
      | some off =>
        simp only [Function.comp_apply,phaseExpr,hPointer,hField,ite_false]
        change μ ((record : ℤ)+(off : ℤ)).toNat = μ (record+off)
        rw [← Nat.cast_add,Int.toNat_natCast]
      | none =>
        simp only [Function.comp_apply,phaseExpr,hPointer,hField,ite_false]
        change μ ((cfg : ℤ)+((5+j : ℕ) : ℤ)).toNat = μ (cfg+5+j)
        rw [← Nat.cast_add,Int.toNat_natCast,Nat.add_assoc]
  unfold selectorLowInitializedPhaseBody at h ⊢
  cases h with | seq hPrep hCall =>
  cases hPrep with | @call _ _ initialized _ _ _ _ prepTime hPrepArgs hPrepCode hPrepDepth hPrep =>
  rw [hSetup,Option.some.injEq] at hPrepCode
  cases hPrepCode
  have hPrep' : Exec lim P (d+1) setup ⟨frame (selectorLowPhaseHeaderArgs μ cfg record),μ⟩ initialized prepTime := by
    change Exec lim P (d+1) setup ⟨frame (((List.range 39).map phaseExpr).map (·.val a)),μ⟩
      initialized prepTime at hPrep
    rwa [hHeader] at hPrep
  obtain ⟨ready,hTracked,hReady⟩ := hPrepare initialized prepTime hPrep'
  cases hCall with | @call _ _ batchOut _ _ _ _ batchTime hBatchArgs hBatchCode hBatchDepth hCall =>
  rw [hBatch,Option.some.injEq] at hBatchCode
  cases hBatchCode
  obtain ⟨final,hBatchTrack⟩ := hRun initialized batchOut batchTime ready hTracked.keeps hReady
    (by simpa [frame,Expr.val,Function.update_of_ne] using hCall)
  refine ⟨final,.seq (r' := ready)
    (.call (σ' := initialized) hPrepArgs ?_ hSetup hPrepDepth ?_)
    (.call (σ' := batchOut) hBatchArgs (by simp [OracleNativeExpressionReads]) hBatch hBatchDepth ?_)⟩
  · intro e he
    change e ∈ (List.range 39).map phaseExpr at he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp he
    have hJ := List.mem_range.mp hj
    by_cases hPointer : j = 31
    · simp [phaseExpr,hPointer,OracleNativeExpressionReads]
    · cases hField : selectorLowPhaseHeaderField j with
      | some off =>
        have hOff : off < 8 := by
          unfold selectorLowPhaseHeaderField at hField
          split at hField <;> (simp at hField <;> omega)
        simp only [phaseExpr,hPointer,hField,ite_false]
        refine ⟨⟨trivial,trivial⟩,?_⟩
        change (record : ℤ)+off ∈ r
        exact hRecord off (by positivity) (by exact_mod_cast hOff)
      | none =>
        simp only [phaseExpr,hPointer,hField,ite_false]
        refine ⟨⟨trivial,trivial⟩,?_⟩
        change (cfg : ℤ)+((5+j : ℕ) : ℤ) ∈ r
        exact hCfg (5+j) (by positivity) (by omega)
  · change OracleNativeInitializedExec lim P (d+1) _ ⟨frame (((List.range 39).map phaseExpr).map (·.val a)),μ⟩ _ _ _ _
    rwa [hHeader]
  · simpa [frame,Expr.val,Function.update_of_ne] using hBatchTrack


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowPackedPhaseOffset (i : ℕ) : ℕ :=
  if i = 2 then 63 else if i < 2 then 68+i else 67+i

private def selectorLowPackedPhaseArg (i : ℕ) : Expr :=
  if i = 12 then v 2 else M (v 0 +' k (selectorLowPackedPhaseOffset i))

/-- Use the saved bucket count and a dedicated static configuration tail
to invoke the packed key, descriptor, and shared-root planner. -/
def selectorLowConfiguredPackedPhaseBody (pPacked : ℕ) : Stmt :=
  .call pPacked ((List.range 13).map selectorLowPackedPhaseArg) 0

def selectorLowConfiguredPackedPhaseArgs (μ : ℕ → ℤ) (cfg dst : ℕ) : List ℤ :=
  (List.range 13).map fun i =>
    if i = 12 then (dst : ℤ) else μ (cfg+selectorLowPackedPhaseOffset i)








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def packedPhaseConfigRegisters : List ℕ := (List.range 11).map (·+1)

/-- Install the static packed planner fields once, leaving the bucket
count and the phase decoder in their existing slots. -/
def selectorLowPackedPhaseConfigWriteBody : Stmt :=
  selectorArenaEmit (v 0) 68 (packedPhaseConfigRegisters.map v)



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

open Polynomial

private theorem selectorLowLinearFactor_coeff_abs_le (a b B : ℤ) (p : ℤ[X])
    (hB : 0 ≤ B) (hab : |a|+|b| ≤ 2)
    (hp : ∀ i, |p.coeff i| ≤ B) (i : ℕ) :
    |((C a+X*C b)*p).coeff i| ≤ 2*B := by
  rw [add_mul,coeff_add,coeff_C_mul,mul_assoc]
  cases i with
  | zero =>
    rw [coeff_X_mul_zero,add_zero,abs_mul]
    have ha : |a| ≤ 2 := by have := abs_nonneg b; omega
    exact mul_le_mul ha (hp _) (abs_nonneg _) (by norm_num)
  | succ i =>
    rw [coeff_X_mul,coeff_C_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ |a| * B + |b| * B := add_le_add
        (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hp _) (abs_nonneg _))
      _ = (|a|+|b|)*B := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hab hB

theorem selectorLowLinearProduct_coeff_abs_le {ι : Type*} [DecidableEq ι]
    (sites : Finset ι) (a b : ι → ℤ) (hab : ∀ i ∈ sites, |a i|+|b i| ≤ 2) (degree : ℕ) :
    |(∏ i ∈ sites, (C (a i)+X*C (b i))).coeff degree| ≤ (2 : ℤ)^sites.card := by
  induction sites using Finset.induction_on generalizing degree with
  | empty =>
    rw [Finset.prod_empty,Finset.card_empty,pow_zero,coeff_one]
    split <;> norm_num
  | @insert i sites hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ, mul_comm _ (2 : ℤ)]
    exact selectorLowLinearFactor_coeff_abs_le _ _ _ _ (by positivity)
      (hab _ (Finset.mem_insert_self ..))
      (fun d => ih (fun j hj => hab _ (Finset.mem_insert_of_mem hj)) d) degree

private def deltaInt {n : ℕ} (a i : Fin n) : ℤ := if i = a then 1 else 0

private def normalCoeffs (rare : Bool) (a : Fin 4) : ℤ × ℤ :=
  if rare then (deltaInt a 3,0) else
    (alignedNormalForm none (deltaInt a),deltaInt a 2)

private def oppositeCoeffs (rare : Bool) (a : Fin 3) : ℤ × ℤ :=
  if rare then (deltaInt a 2,0) else (alignedOppositeForm none (deltaInt a),0)

private theorem normalCoeffs_fit (rare : Bool) (a : Fin 4) :
    |(normalCoeffs rare a).1|+|(normalCoeffs rare a).2| ≤ 2 := by
  cases rare <;> fin_cases a <;> decide

private theorem oppositeCoeffs_fit (rare : Bool) (a : Fin 3) :
    |(oppositeCoeffs rare a).1|+|(oppositeCoeffs rare a).2| ≤ 2 := by
  cases rare <;> fin_cases a <;> decide

private theorem normalCoeffs_eq (rare : Bool) (a : Fin 4) :
    C (normalCoeffs rare a).1+X*C (normalCoeffs rare a).2 =
      alignedChannelNormal rare (deltaInt a) := by
  cases rare <;> simp [normalCoeffs,alignedChannelNormal,alignedChannelForms]

private theorem oppositeCoeffs_eq (rare : Bool) (a : Fin 3) :
    C (oppositeCoeffs rare a).1+X*C (oppositeCoeffs rare a).2 =
      alignedChannelOpposite rare (deltaInt a) := by
  cases rare <;> simp [oppositeCoeffs,alignedChannelOpposite,alignedChannelForms]

/-- The magnitude of a full-fold channel coefficient is bounded by
the raw operand magnitude times a fixed factor per inner site and word. -/
theorem selectorLowRunChannelCoeff_abs_le {M k : ℕ}
    (right : Bool) (operand : AlignedRawHalf M k → ℤ)
    (channel : Finset (LowRunSite M)) (degree : ℕ) (B : ℤ)
    (hOperand : ∀ a, |operand a| ≤ B) :
    |(lowRunChannelPolynomial right operand channel).coeff degree| ≤
      (Fintype.card (AlignedRawHalf M k) : ℤ)*B*2^(2*M) := by
  let swap : LowRunSite M → Bool := Sum.elim (fun _ => false) (fun _ => true)
  let coeffs (a : AlignedRawHalf M k) (i : LowRunSite M) :=
    if swap i = right then normalCoeffs (decide (i ∈ channel)) (a.1 (.inl (Sum.elim id id i)))
    else oppositeCoeffs (decide (i ∈ channel)) (a.2 (.inl (Sum.elim id id i)))
  let term (a : AlignedRawHalf M k) :=
    ∏ i : LowRunSite M, (C (coeffs a i).1+X*C (coeffs a i).2)
  have hPoly : lowRunChannelPolynomial right operand channel = ∑ a, C (operand a)*term a := by
    unfold lowRunChannelPolynomial
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    change (if swap i = right then
      alignedChannelNormal (decide (i ∈ channel)) (deltaInt (a.1 (.inl (Sum.elim id id i))))
      else alignedChannelOpposite (decide (i ∈ channel)) (deltaInt (a.2 (.inl (Sum.elim id id i))))) = _
    by_cases h : swap i = right
    · simp only [if_pos h,term,coeffs,normalCoeffs_eq]
    · simp only [if_neg h,term,coeffs,oppositeCoeffs_eq]
  have hTerm (a : AlignedRawHalf M k) : |(term a).coeff degree| ≤ (2 : ℤ)^(2*M) := by
    have h := selectorLowLinearProduct_coeff_abs_le (Finset.univ : Finset (LowRunSite M))
      (fun i => (coeffs a i).1) (fun i => (coeffs a i).2)
      (fun i _ => by
        by_cases h : swap i = right
        · simp only [coeffs,if_pos h]; exact normalCoeffs_fit _ _
        · simp only [coeffs,if_neg h]; exact oppositeCoeffs_fit _ _) degree
    simpa [term,LowRunSite,Fintype.card_sum,two_mul] using h
  rw [hPoly]
  simp only [finsetSum_coeff,coeff_C_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : AlignedRawHalf M k, B*2^(2*M) := by
      apply Finset.sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul (hOperand a) (hTerm a) (abs_nonneg _) ((abs_nonneg _).trans (hOperand a))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

/-- Cropping only zeros entries of the globally indexed raw band. -/
theorem selectorWalshRegionalOperand_abs_le
    {M k : ℕ} {Region : Type*} (reverse : Bool)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (run : ℤ)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k)))
    (normalCap oppositeCap : Region → ℕ) (B : ℤ) (hB : 0 ≤ B)
    (hBand : ∀ Q normal freq h, |band Q normal freq h| ≤ B)
    (w : WalshOperandWords (M+k)) :
    |walshRegionalCrop regions sites normalCap oppositeCap
        (fun v => walshGlobalOperand reverse good Γ Ξ band run v.1 v.2) w| ≤ (2 : ℤ)^(M+k)*B := by
  have hNonneg : 0 ≤ (2 : ℤ)^(M+k)*B := by positivity
  unfold walshRegionalCrop
  split
  · dsimp only
    unfold walshGlobalOperand
    split
    · have hRead : |walshGlobalRead reverse good Γ Ξ band w.1 w.2| ≤ B := by
        unfold walshGlobalRead
        split
        · dsimp only
          split
          · exact hBand _ _ _ _
          · simpa using hB
        · simpa using hB
      have hCard : (alignedNormalRare w.1).card ≤ M+k := by
        simpa using Finset.card_le_card (s := alignedNormalRare w.1)
          (Finset.subset_univ (alignedNormalRare w.1))
      rw [abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hCard) hRead (abs_nonneg _)
        (by positivity)
    · simpa using hNonneg
  · simpa using hNonneg

private theorem outerNormal_abs_le (label : Bool × Bool) (a : Fin 4) :
    |alignedNormalForm (some label) (deltaInt a)| ≤ (1 : ℤ) := by
  obtain ⟨x,y⟩ := label
  cases x <;> cases y <;> fin_cases a <;> decide

private theorem outerOpposite_abs_le (label : Bool × Bool) (a : Fin 3) :
    |alignedOppositeForm (some label) (deltaInt a)| ≤ (1 : ℤ) := by
  obtain ⟨x,y⟩ := label
  cases x <;> cases y <;> fin_cases a <;> decide

/-- The outer selector forms are signed bits on raw words. They do not
increase the bound inherited from the cropped and scaled band. -/
theorem selectorLowRunRawFactors_abs_le {M k : ℕ}
    (left right : (Fin (M+k) → Fin 4) → (Fin (M+k) → Fin 3) → ℤ)
    (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (B : ℤ)
    (hL : ∀ a b, |left a b| ≤ B) (hR : ∀ a b, |right a b| ≤ B) :
    let factors := lowRunRawFactors left right QL QR normalL normalR signsL signsR
    ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B := by
  intro factors a
  have hProd (normal other sign otherSign : Fin k → Bool) :
      |(∏ j : Fin k, alignedNormalForm (some (normal j,sign j))
          (deltaInt (a.1 (.inr j)))) *
        ∏ j : Fin k, alignedOppositeForm (some (other j,otherSign j))
          (deltaInt (a.2 (.inr j)))| ≤ (1 : ℤ) := by
    rw [abs_mul]
    have hN : |∏ j : Fin k, alignedNormalForm (some (normal j,sign j))
        (deltaInt (a.1 (.inr j)))| ≤ (1 : ℤ) := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
        (fun j _ => outerNormal_abs_le (normal j,sign j) (a.1 (.inr j)))
    have hO : |∏ j : Fin k, alignedOppositeForm (some (other j,otherSign j))
        (deltaInt (a.2 (.inr j)))| ≤ (1 : ℤ) := by
      rw [Finset.abs_prod]
      simpa using Finset.prod_le_prod (s := Finset.univ) (fun _ _ => abs_nonneg _)
        (fun j _ => outerOpposite_abs_le (other j,otherSign j) (a.2 (.inr j)))
    exact (mul_le_mul hN hO (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hNonneg : 0 ≤ B := (abs_nonneg _).trans (hL (fun _ => 0) (fun _ => 0))
  constructor
  · dsimp only [factors,lowRunRawFactors]
    rw [abs_mul]
    exact (mul_le_mul (hL _ _) (hProd normalL normalR signsL signsR) (abs_nonneg _)
      hNonneg).trans_eq (mul_one B)
  · dsimp only [factors,lowRunRawFactors]
    rw [abs_mul]
    exact (mul_le_mul (hR _ _) (hProd normalR normalL signsR signsL) (abs_nonneg _)
      hNonneg).trans_eq (mul_one B)

/-- Translation is a permutation, and every mask gate either
preserves or zeros its input before the Walsh transform. -/
theorem selectorWalshMaskedTranslatedBand_abs_le {M k : ℕ}
    (band : WalshBandTransform ℤ M k) (s t : Fin M → ZMod 2)
    (keep : ((Fin M → Bool) × (Fin M → Bool)) → Bool) (B : ℕ)
    (hBand : ∀ Q n f h, |band Q n f h| ≤ (B : ℤ)) :
    ∀ Q n f h, |walshTransformBand (walshMaskBand (walshTranslatedBand band s t) keep) Q n f h| ≤
      ((2^k*B : ℕ) : ℤ) := by
  intro Q n f h
  unfold walshTransformBand
  apply walshCoefficient_abs_le
  intro a
  unfold walshMaskBand
  split
  · exact hBand _ _ _ _
  · simp

/-- The RAM's route-masked cache has the same magnitude ceiling as
the ordinary Walsh transform, regardless of which routes are present. -/
theorem selectorWalshCachedRegionalCatalogBand_abs_le {M k blocks : ℕ}
    (band : WalshBandTransform ℤ M k) (block : Fin blocks → WalshBandBlock M k)
    (slot : WalshBandBlock M k → Option (Fin blocks))
    (routesL routesR : Vector (Option ℕ) (2^M))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (B : ℕ) (hBand : ∀ Q n f h, |band Q n f h| ≤ (B : ℤ)) :
    ∀ Q n f h, |walshCachedRegionalCatalogBand band block slot routesL routesR shiftsL shiftsR i j Q n f h| ≤
      ((2^k*B : ℕ) : ℤ) := by
  intro Q n f h
  unfold walshCachedRegionalCatalogBand
  split
  · simp
  · simp only [alignedVector_get_ofFn,walshCachedRegionalOperandTable,Equiv.symm_apply_apply,
      walshOperandTable_get]
    exact selectorWalshMaskedTranslatedBand_abs_le band (shiftsL.get i) (shiftsR.get j)
      (walshCachedTranslationMask routesL routesR shiftsL shiftsR i j) B hBand _ _ _ _


/-- The closed regional ceiling uses only linearly many bits in
the locator dimension and the original input word width. -/
theorem selectorLowRegionalChannelWord_le {M k B bits : ℕ}
    (hDim : M+k ≤ bits) (hBand : B ≤ 2^bits) :
    (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*B : ℕ) : ℤ))*2^(2*M) ≤
      (2 : ℤ)^(8*bits) := by
  have hBase : (12 : ℤ)^(M+k) ≤ (2 : ℤ)^(4*(M+k)) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hB : (B : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hBand
  push_cast
  calc
    _ ≤ (2 : ℤ)^(4*(M+k))*(2^(M+k)*(2^k*2^bits))*2^(2*M) := by gcongr
    _ = (2 : ℤ)^(4*(M+k)+(M+k)+k+bits+2*M) := by
      simp only [pow_add]
      ring
    _ ≤ (2 : ℤ)^(8*bits) := pow_le_pow_right₀ (by norm_num) (by omega)

/-- With logarithmic-size geometry and input words, the whole batch
satisfies the coefficient, weight, and accumulator word budgets at once. -/
theorem selectorLowRegionalBatchWord_le {M k inputBound jobs cutoff bits : ℕ}
    (hDim : M+k ≤ bits) (hInput : inputBound ≤ 2^bits)
    (hJobs : jobs ≤ 2^bits) (hCutoff : cutoff ≤ 2^bits) :
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*((2^k*inputBound : ℕ) : ℤ))*2^(2*M)
    let W := (2 : ℤ)^(2*M)
    B ≤ (2 : ℤ)^(21*bits) ∧ W ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (cutoff : ℤ)^2*W*B^2 ≤ (2 : ℤ)^(21*bits) ∧
      (jobs : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ (2 : ℤ)^(21*bits) := by
  intro B W
  have hB : B ≤ (2 : ℤ)^(8*bits) := selectorLowRegionalChannelWord_le hDim hInput
  have hB0 : 0 ≤ B := by dsimp only [B]; positivity
  have hW : W ≤ (2 : ℤ)^(2*bits) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hC : (cutoff : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hCutoff
  have hJ : (jobs : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hJobs
  refine ⟨hB.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    hW.trans (pow_le_pow_right₀ (by norm_num) (by omega)),?_,?_,?_⟩
  · calc
      _ ≤ (2 : ℤ)^bits*((2 : ℤ)^(8*bits))^2 := by gcongr
      _ ≤ (2 : ℤ)^(21*bits) := by
        rw [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _ ≤ ((2 : ℤ)^bits)^2*(2 : ℤ)^(2*bits)*((2 : ℤ)^(8*bits))^2 := by gcongr
      _ ≤ (2 : ℤ)^(21*bits) := by
        simp only [← pow_mul,← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
  · calc
      _ ≤ (2 : ℤ)^bits*(((2 : ℤ)^bits)^2*(2 : ℤ)^(2*bits)*((2 : ℤ)^(8*bits))^2) := by gcongr
      _ = (2 : ℤ)^(21*bits) := by
        simp only [← pow_mul,← pow_add]
        congr 1
        omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate Filter

/-- The full-fold scheduled cutoff keeps degrees at most floor(2 M v). -/
def selectorLowFullFoldCutoff (M : ℕ) : ℕ :=
  2*M*8024864471460624/10^17+1

theorem selectorLowFullFoldCutoff_legal {M : ℕ} (hM : 0 < M) :
    let t := selectorLowFullFoldCutoff M
    0 < t ∧ t-1 ≤ M ∧ t ≤ 2*M ∧
      ((t-1 : ℕ) : ℝ)/(2*M : ℕ) ≤ (8024864471460624/10^17 : ℝ) := by
  intro t
  let z := 2*M*8024864471460624/10^17
  have hZ : z*(10^17) ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hT : t = z+1 := rfl
  have hZM : z ≤ M := by
    norm_num at hZ
    omega
  have hF : ((z : ℕ) : ℝ)*10^17 ≤ 2*(M : ℝ)*8024864471460624 := by exact_mod_cast hZ
  have hPos : (0 : ℝ) < ((2*M : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2*M by omega)
  refine ⟨by omega,by omega,by omega,(div_le_iff₀ hPos).mpr ?_⟩
  rw [show t-1 = z by omega]
  push_cast
  nlinarith only [hF]

/-- This is the charge of both executed preparation passes and the
matched contraction for one endpoint request. -/
def selectorLowWitnessReadoutTime (copies q width : ℕ) : ℕ :=
  (copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
    selectorLowMatchedScalarBatchTime (copies*q) width+65






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The binomial denominators divide a common least common multiple. -/
theorem walshRedistribution_choose_dvd_lcm {a d H : ℕ} (ha : a ≤ d) (hd : d ≤ H) :
    d.choose a ∣ Nat.lcmUpto H := by
  apply (Chebyshev.choose_dvd_lcmUpto ha).trans
  unfold Nat.lcmUpto
  apply Finset.lcm_dvd
  intro j hj
  exact Finset.dvd_lcm (show j ∈ Finset.Icc 1 H by
    simp only [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1,hj.2.trans hd⟩)


/-- The common multiple uses a linear number of bits. -/
theorem walshRedistribution_lcm_le (H : ℕ) : Nat.lcmUpto H ≤ 2^(10*H) := by
  have hlog := Chebyshev.psi_le_const_mul_self (x := (H : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_log_lcmUpto] at hlog
  have htwo : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hfour : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hcoeff : Real.log 4 + 4 ≤ 10*Real.log 2 := by rw [hfour]; linarith
  have h : Real.log (Nat.lcmUpto H : ℝ) ≤ Real.log ((2 : ℝ)^(10*H)) := by
    rw [Real.log_pow]
    push_cast
    calc
      _ ≤ (Real.log 4+4)*(H : ℝ) := hlog
      _ ≤ (10*Real.log 2)*(H : ℝ) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = _ := by ring
  exact_mod_cast (Real.log_le_log_iff
    (by exact_mod_cast Nat.lcmUpto_pos H) (by positivity)).mp h

/-- The common multiple fits a polynomial magnitude bound at the
canonical private-site ceiling. -/
theorem walshRedistribution_lcm_poly_le {n H : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) : Nat.lcmUpto H ≤ (2*n)^60 := by
  have he : 10*H ≤ (Nat.log 2 n+1)*60 := by omega
  have hbase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  calc
    _ ≤ 2^(10*H) := walshRedistribution_lcm_le H
    _ ≤ 2^((Nat.log 2 n+1)*60) := Nat.pow_le_pow_right (by decide) he
    _ = (2^(Nat.log 2 n+1))^60 := pow_mul _ _ _
    _ ≤ (2*n)^60 := Nat.pow_le_pow_left hbase _

@[simp] theorem walshRedistribution_lcm_zero : Nat.lcmUpto 0 = 1 := by
  simp [Nat.lcmUpto]

/-- The executable loop extends the common multiple by one integer. -/
theorem walshRedistribution_lcm_succ (H : ℕ) :
    Nat.lcmUpto (H+1) = Nat.lcm (H+1) (Nat.lcmUpto H) := by
  have h : Finset.Icc 1 (H+1) = insert (H+1) (Finset.Icc 1 H) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold Nat.lcmUpto
  rw [h,Finset.lcm_insert]
  rfl

/-- The exact quotient routine can use this product and positive GCD
to implement one LCM update. -/
theorem walshRedistribution_lcmStep_exact (j : ℕ) :
    0 < Nat.gcd (Nat.lcmUpto j) (j+1) ∧
      Nat.lcmUpto j*(j+1) =
        Nat.gcd (Nat.lcmUpto j) (j+1) * Nat.lcmUpto (j+1) := by
  refine ⟨Nat.gcd_pos_of_pos_right _ (by omega),?_⟩
  rw [walshRedistribution_lcm_succ, Nat.lcm_comm]
  exact (Nat.gcd_mul_lcm _ _).symm


/-- The quotient probes and the scaled signed low and high values share
a polynomial magnitude envelope. -/
theorem walshRedistribution_lcmEnvelope_le {n H m k s : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hmk : m+k ≤ 6*(Nat.log 2 n+1))
    (hs : s ≤ n) :
    Nat.lcmUpto H * 2^(max (12*(m+k)) (2*(m+k)+Nat.size s)) ≤ (2*n)^132 := by
  let L := Nat.log 2 n+1
  have hsize : Nat.size s ≤ L :=
    (Nat.size_le_size hs).trans
      (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n))
  have he : max (12*(m+k)) (2*(m+k)+Nat.size s) ≤ L*72 := by
    apply max_le <;> omega
  have hbase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hpow : 2^(max (12*(m+k)) (2*(m+k)+Nat.size s)) ≤ (2*n)^72 := calc
    _ ≤ 2^(L*72) := Nat.pow_le_pow_right (by decide) he
    _ = (2^L)^72 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hbase _
  calc
    _ ≤ (2*n)^60*(2*n)^72 := Nat.mul_le_mul (walshRedistribution_lcm_poly_le hn hH) hpow
    _ = _ := (pow_add (2*n) 60 72).symm

/-- One Euclidean loop step; a finished pair stutters. The second
component is the measure for the finite executable loop. -/
def walshGcdStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2,p.1%p.2)

theorem walshGcdStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (walshGcdStep p).1 (walshGcdStep p).2 = Nat.gcd p.1 p.2 := by
  unfold walshGcdStep
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm p.2 (p.1%p.2), ← Nat.gcd_rec]
    exact Nat.gcd_comm _ _

open Light Light.Filter2

/-- Update the two Euclidean operands in place. The existing verified
remainder routine uses only scratch above the supplied free pointer. -/
def walshGcdStepBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 1,v 2] 3 ;;
  .set 0 (v 1) ;;
  .set 1 (v 3)

theorem walshGcdStep_ends
    {lim : Limits} {P : Program} {d pMod a b fr V : ℕ} {σ : State}
    (hm : P[pMod]? = some emodBody) (hdepth : d < lim.depth)
    (hmod : Emod.Pre lim b V fr) (ha : a ≤ V)
    (hA : σ.loc 0 = (a : ℤ)) (hB : σ.loc 1 = (b : ℤ)) (hFr : σ.loc 2 = (fr : ℤ)) :
    Ends lim P d (walshGcdStepBody pMod) σ (emodTime a b+40)
      (fun out => out.loc 0 = (b : ℤ) ∧ out.loc 1 = ((a%b : ℕ) : ℤ) ∧
        out.loc 2 = (fr : ℤ) ∧ Kept σ.mem out.mem fr) := by
  have habs : |(a : ℤ)| ≤ (V : ℤ) := by simpa using (show (a : ℤ) ≤ V by exact_mod_cast ha)
  obtain ⟨body,hCode,out,t,hExec,hTime,hRet,hKeep⟩ :=
    emod_meets (μ := σ.mem) (d := d+1) hm hmod habs
  rw [hm,Option.some.injEq] at hCode
  subst body
  have hRet' : out.loc 0 = ((a%b : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hRet
  unfold walshGcdStepBody
  refine Ends.seq (emodTime a b+5) 4 ?_ (by omega)
  refine Ends.call (emodTime a b) ?_ hm hdepth ?_ (by simp [Expr.cost, Nat.add_comm])
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp only [List.map_cons,List.map_nil,Expr.val,hA,hB,hFr]
    refine ⟨out,t,hExec,by simpa using hTime,?_⟩
    refine Ends.seq 2 2 ?_ (by decide)
    refine Ends.set trivial (by decide) ?_
    refine Ends.set trivial (by decide) ?_
    simp [Expr.val,Function.update_of_ne,hB,hFr,hRet',hKeep]

def walshGcdBody (pMod : ℕ) : Stmt := .while (k 0 <' v 1) (walshGcdStepBody pMod)

def walshGcdTime (b V : ℕ) : ℕ := b*(43*(Nat.log 2 (V+1)+1)+90)+10

theorem walshGcd_ends
    {lim : Limits} {P : Program} {d pMod a b fr V : ℕ} {σ : State}
    (hm : P[pMod]? = some emodBody) (hdepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (8*V+16 : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (ha : a ≤ V) (hb : b ≤ V)
    (hA : σ.loc 0 = (a : ℤ)) (hB : σ.loc 1 = (b : ℤ)) (hFr : σ.loc 2 = (fr : ℤ)) :
    Ends lim P d (walshGcdBody pMod) σ (walshGcdTime b V)
      (fun out => out.loc 0 = (Nat.gcd a b : ℤ) ∧ Kept σ.mem out.mem fr) := by
  induction b using Nat.strong_induction_on generalizing a σ with
  | h b ih =>
    have hbW : (b : ℤ) ≤ lim.word := by omega
    by_cases hz : b = 0
    · subst b
      unfold walshGcdBody
      refine Ends.whileDone ?_ ?_ ?_ ?_
      · exact ⟨by change (0 : ℤ) ≤ lim.word; omega,trivial⟩
      · simp [Cond.Holds,hB,Expr.val]
      · simpa using And.intro hA (show Kept σ.mem σ.mem fr from fun _ _ => rfl)
      · simp [walshGcdTime,Cond.cost,Expr.cost]
    · have hp : 0 < b := by omega
      have hPre : Emod.Pre lim b V fr := ⟨hp,hSpace,by omega,hFree⟩
      have hstep := walshGcdStep_ends hm hdepth hPre ha hA hB hFr
      unfold walshGcdBody
      refine Ends.whileStep (emodTime a b+40) (walshGcdTime (a%b) V)
        (by exact ⟨by change (0 : ℤ) ≤ lim.word; omega,trivial⟩) ?_ ?_ ?_
      · simpa [Cond.Holds,hB,Expr.val] using hp
      · refine hstep.mono le_rfl ?_
        intro out hOut
        obtain ⟨h0,h1,h2,hKeep⟩ := hOut
        have hlt := Nat.mod_lt a hp
        have hTail := ih _ hlt hb (hlt.le.trans hb) h0 h1 h2
        have hg : Nat.gcd b (a%b) = Nat.gcd a b := by
          have h := walshGcdStep_gcd (a,b)
          simpa [walshGcdStep,hz] using h
        exact hTail.mono le_rfl (fun _ h => ⟨by simpa only [hg] using h.1,hKeep.trans h.2⟩)
      · have hlt := Nat.mod_lt a hp
        have hc := emodRounds_le (M := b) ha
        unfold walshGcdTime
        simp only [emodTime,Cond.cost,Expr.cost]
        have hMul := Nat.mul_le_mul_right (43*(Nat.log 2 (V+1)+1)+90) (show a%b+1 ≤ b by omega)
        rw [Nat.add_mul,one_mul] at hMul
        omega

/-- The LCM loop shares one power table for exact quotient probes. -/
def walshLCMStepBody (pGcd pQuot : ℕ) : Stmt :=
  .call pGcd [v 4,v 5 +' k 1,v 1] 6 ;;
  .call pQuot [v 4 *' (v 5 +' k 1),v 6,v 2,v 3] 4

def walshLCMBody (pGcd pQuot : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 0) (walshLCMStepBody pGcd pQuot) ;;
  .set 0 (v 4)

def walshLCMTime (H V bits : ℕ) : ℕ :=
  H*(walshGcdTime H V+exactQuotientTime bits+88)+20

theorem walshLCM_meets {lim : Limits} {P : Program}
    {entry pGcd pMod pQuot d H fr powers bits V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d+1 < lim.depth)
    (hspace : (lim.space : ℤ) ≤ lim.word)
    (hword : (8*V+16 : ℤ) ≤ lim.word)
    (hprod : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hfree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hpow : Seg μ powers (powList 2 bits)) (hpowers : powers+bits ≤ fr)
    (hH : H ≤ V) (hVal : Nat.lcmUpto H ≤ V) (hBits : Nat.lcmUpto H < 2^bits) :
    Meets lim P entry d [H,fr,powers,bits] μ (walshLCMTime H V bits)
      (fun ret out => ret = (Nat.lcmUpto H : ℤ) ∧ Kept μ out fr) := by
  apply Meets.of_body he
  have hBounds (j : ℕ) (hj : j ≤ H) : Nat.lcmUpto j ≤ Nat.lcmUpto H := by
    apply Nat.le_of_dvd (Nat.lcmUpto_pos H)
    unfold Nat.lcmUpto
    apply Finset.lcm_dvd
    intro z hz
    exact Finset.dvd_lcm (show z ∈ Finset.Icc 1 H by
      simp only [Finset.mem_Icc] at hz ⊢
      exact ⟨hz.1,hz.2.trans hj⟩)
  have hHword : (H : ℤ) ≤ lim.word := by omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ mem g, σ = ⟨frame [H,fr,powers,bits,Nat.lcmUpto j,j,g],mem⟩ ∧ Kept μ mem fr
  unfold walshLCMBody walshLCMTime
  light_set (1 : ℤ)
  let stepTime := walshGcdTime H V+exactQuotientTime bits+80
  have hLoop : Ends lim P d (.for 5 (v 0) (walshLCMStepBody pGcd pQuot))
      ⟨frame [H,fr,powers,bits,1],μ⟩ (H*(stepTime+8)+6) (Inv H) := by
    refine Ends.for Inv H stepTime ?_ ?_ ?_ ?_ hHword (by simp [Expr.cost, show 1 + stepTime + 7 = stepTime + 8 by omega])
    · refine ⟨μ,0,?_,fun _ _ => rfl⟩
      simp only [update_frame_setLocal,walshRedistribution_lcm_zero,Nat.cast_one,Nat.cast_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [H,fr,powers,bits,1,0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨mem,g,rfl,hKeep⟩ := hInv
      let a := Nat.lcmUpto j
      let b := j+1
      let divisor := Nat.gcd a b
      let next := Nat.lcmUpto (j+1)
      have hb : b ≤ H := hj
      have ha : a ≤ V := (hBounds j hj.le).trans hVal
      have hNext : next < 2^bits := (hBounds (j+1) hj).trans_lt hBits
      have hGcd : Meets lim P pGcd (d+1) [a,b,fr] mem (walshGcdTime H V)
          (fun ret out => ret = (divisor : ℤ) ∧ Kept mem out fr) := by
        apply Meets.of_body hg
        refine (walshGcd_ends hm hdepth hspace hword hfree ha (hb.trans hH) rfl rfl rfl).mono ?_ ?_
        · unfold walshGcdTime
          gcongr
        · exact fun _ h => h
      obtain ⟨hdPos,hEq⟩ := walshRedistribution_lcmStep_exact j
      have hDivLe : (divisor : ℤ) ≤ (H+1 : ℤ) := by
        exact_mod_cast (Nat.gcd_le_right a (show 0 < b by omega)).trans
          (hb.trans (Nat.le_succ H))
      have hDivW := (mul_le_mul_of_nonneg_right hDivLe (by positivity : (0 : ℤ) ≤ 2^bits)).trans hprod
      have hEqZ : (a : ℤ)*b = (divisor : ℤ)*next := by exact_mod_cast hEq
      have hMulW : (a : ℤ)*b ≤ lim.word := by
        rw [hEqZ]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hNext.le) (by positivity)).trans hDivW
      have hbW : (b : ℤ) ≤ lim.word := (show (b : ℤ) ≤ H by exact_mod_cast hb).trans hHword
      have hMulAbs : |(Nat.lcmUpto j : ℤ)*((j : ℤ)+1)| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity)]
        simpa only [a,b,Nat.cast_add,Nat.cast_one] using hMulW
      unfold walshLCMStepBody
      light_call hGcd using a,b,hbW with val mem' hPost
      obtain ⟨rfl,hKeep'⟩ := hPost
      have hTab : Seg mem' powers (powList 2 bits) := hpow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact (hKeep.trans hKeep') _ (by omega))
      have hQuot := exactQuotient_meets (μ := mem') (d := d+1) hq hdPos hNext hTab
        (hpowers.trans (by omega : fr ≤ lim.space)) hspace hDivW
      have hEqCall : (Nat.lcmUpto j : ℤ)*((j : ℤ)+1) =
          (Nat.gcd (Nat.lcmUpto j) (j+1) : ℤ)*next := by
        simpa only [a,b,divisor,Nat.cast_add,Nat.cast_one] using hEqZ
      have hQuotAbs : |(Nat.gcd (Nat.lcmUpto j) (j+1) : ℤ)*next| ≤ lim.word :=
        hEqCall ▸ hMulAbs
      light_call hQuot using a,b,divisor,hEqCall,hQuotAbs,hbW with quot out hEqOut
      obtain ⟨rfl,hOut⟩ := hEqOut
      subst out
      refine ⟨rfl,mem',divisor,?_,hKeep.trans hKeep'⟩
      simp [update_frame_setLocal, Nat.cast_add, next]
    · exact fun _ _ h => h
    · rintro j σ hj _ ⟨mem,g,rfl,_⟩
      exact ⟨trivial,rfl⟩
  refine Ends.seq (H*(stepTime+8)+6) 2 (hLoop.mono le_rfl ?_) ?_
  swap
  · have h : stepTime+8 = walshGcdTime H V+exactQuotientTime bits+88 := by rfl
    rw [h]
    simp only [Expr.cost]
    omega
  rintro σ ⟨mem,g,rfl,hKeep⟩
  light_set (Nat.lcmUpto H : ℤ)
  exact ⟨rfl,hKeep⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def pairedNormArgs : List Expr := [M (v 1 +' v 7) +' M (v 2 +' v 7),v 4,v 5,v 6]

private def pairedNormRound (p : ℕ) : Stmt :=
  .seq (.seq (.call p pairedNormArgs 8) (.store (v 0 +' v 7) (v 8))) (.set 7 (v 7 +' k 1))

private def pairedNormLoop (p : ℕ) : Stmt := .while (v 7 <' v 3) (pairedNormRound p)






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



def oracleLightDenseBandArgs : List Expr :=
  [v 0,v 1,v 2,M (v 17 +' k 1),M (v 17 +' k 2),v 3,v 4,v 5,v 6,v 7,v 8,
    v 9,v 10,v 11,v 12,v 13]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

def oracleLightDenseIndicatorArgs : List Expr :=
  [v 0 +' v 16,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11]

private def oracleLightDenseBandStep (pIndicator : ℕ) : Stmt :=
  .call pIndicator oracleLightDenseIndicatorArgs 17 ;;
    .store (v 12 +' v 16) (v 17)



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
open Light

/-- The immutable metadata ranges and the two quotient power ranges used
during the dense sweep. -/
structure OracleLightDenseMetadataLayout where
  context : ℕ
  sideTable : ℕ
  blockTable : ℕ
  blocks : ℕ
  n : ℕ
  s : ℕ
  bc : ℕ
  ac : ℕ
  digitSide : ℕ
  powers : ℕ
  bits : ℕ
  encPowers : ℕ
  encBits : ℕ

structure OracleLightDenseMetadata (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (μ : ℕ → ℤ) : Prop where
  context : ∀ i < 21, μ (l.context+i) = words[i]!
  sides : μ l.sideTable = (l.bc : ℤ) ∧ μ (l.sideTable+1) = 1 ∧
    μ (l.sideTable+2) = (l.ac : ℤ) ∧ μ (l.sideTable+3) = -(l.digitSide : ℤ)
  blockRows : ∀ i < l.blocks, μ (l.blockTable+2*i) = ((i*l.s : ℕ) : ℤ) ∧
    μ (l.blockTable+2*i+1) = ((min l.s (l.n-i*l.s) : ℕ) : ℤ)

structure OracleLightDenseMetadataApart (l : OracleLightDenseMetadataLayout) : Prop where
  context : Apart l.powers l.bits l.context 21
  encContext : Apart l.encPowers l.encBits l.context 21
  side : Apart l.powers l.bits l.sideTable 4
  encSide : Apart l.encPowers l.encBits l.sideTable 4
  block : Apart l.powers l.bits l.blockTable (2*l.blocks)
  encBlock : Apart l.encPowers l.encBits l.blockTable (2*l.blocks)

structure OracleLightDensePoweredMetadata (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (μ : ℕ → ℤ) : Prop where
  metadata : OracleLightDenseMetadata l words μ
  powers : Seg μ l.powers (powList 2 l.bits)
  encPowers : Seg μ l.encPowers (powList 2 l.encBits)





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Values stable across all ranks of a physical trial. The Walsh
transform's own power table is temporary workspace for each rank. -/
structure OracleLightDenseSweepInvariant (l : OracleLightDenseMetadataLayout)
    (words : List ℤ) (source μ : ℕ → ℤ) : Prop where
  powered : OracleLightDensePoweredMetadata l words μ
  leftCache : ∀ i < l.n*l.n, μ (l.bc+i) = source (l.bc+i)
  rightCache : ∀ i < l.n*l.n, μ (l.ac+i) = source (l.ac+i)

/-- A ranked job's allowed writes cover its own output row and the
fixed Walsh, descriptor, and remainder scratch regions. -/
def OracleLightDenseRankFrame (a : WalshDenseSweepArena) (k row width : ℕ)
    (μ out : ℕ → ℤ) : Prop :=
  ∀ z < a.free, Outside row width z → Outside a.walshPowers k z →
    Outside a.encoderDescriptor 3 z → z ≠ a.temp →
    Outside a.decoderDescriptor 5 z → out z = μ z



/-- Explicit placement witnesses for the canonical contiguous trial arena. -/
structure OracleLightDenseMetadataPlaced (l : OracleLightDenseMetadataLayout)
    (a : WalshDenseSweepArena) (bits encBits : ℕ) : Prop where
  context : l.context = a.context
  side : l.sideTable = a.sideTable
  block : l.blockTable = a.blockTable
  powers : l.powers = a.decoderPowers
  encPowers : l.encPowers = a.encoderPowers
  bits_eq : l.bits = bits
  encBits_eq : l.encBits = encBits





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Scalar inputs to one physical trial, before allocating its canonical arena. -/
structure OracleLightDenseTrialGeometry where
  start : ℕ
  n : ℕ
  s : ℕ
  digitSide : ℕ
  bc : ℕ
  ac : ℕ
  slices : ℕ
  middleCap : ℕ
  bands : ℕ
  p : ℕ
  bits : ℕ
  encBits : ℕ
  k : ℕ
  bandWidth : ℕ

namespace OracleLightDenseTrialGeometry

def blocks (g : OracleLightDenseTrialGeometry) := walshNativeBlockCount g.n g.s

def count (g : OracleLightDenseTrialGeometry) := 2*g.blocks*g.bands*g.middleCap*g.slices

def width (g : OracleLightDenseTrialGeometry) : ℕ := 2^g.k

def arena (g : OracleLightDenseTrialGeometry) :=
  walshDenseSweepArena g.start g.blocks g.bits g.encBits g.k (g.count*g.width)

def layout (g : OracleLightDenseTrialGeometry) : OracleLightDenseMetadataLayout :=
  ⟨g.arena.context,g.arena.sideTable,g.arena.blockTable,g.blocks,g.n,g.s,g.bc,g.ac,
    g.digitSide,g.arena.decoderPowers,g.bits,g.arena.encoderPowers,g.encBits⟩

def words (g : OracleLightDenseTrialGeometry) : List ℤ :=
  walshDenseSweepContextWords g.slices g.middleCap g.bands g.blocks g.arena.free
    g.arena.decoderPowers g.bits g.arena.decoderDescriptor g.digitSide g.n g.p
    g.arena.encoderPowers g.encBits g.arena.temp g.width g.k g.arena.sideTable
    g.arena.blockTable g.arena.walshPowers g.bandWidth g.arena.encoderDescriptor

def setupArgs (g : OracleLightDenseTrialGeometry) : List ℤ :=
  [g.arena.context,g.n,g.s,g.digitSide,g.bc,g.ac,g.arena.sideTable,g.arena.blockTable,g.slices,
    g.middleCap,g.bands,g.arena.free,g.arena.decoderPowers,g.bits,g.arena.decoderDescriptor,g.p,
    g.arena.encoderPowers,g.encBits,g.arena.temp,g.width,g.k,g.arena.walshPowers,g.bandWidth,
    g.arena.encoderDescriptor]

def args (g : OracleLightDenseTrialGeometry) : List ℤ := g.setupArgs ++ [(g.arena.table : ℤ)]

def metadataReady (g : OracleLightDenseTrialGeometry) (r : Set ℤ) : Prop :=
  oracleLightDenseSpan r g.arena.context 21 ∧ oracleLightDenseSpan r g.arena.sideTable 4 ∧
    oracleLightDenseSpan r g.arena.blockTable (2*(g.blocks : ℤ))

def powersReady (g : OracleLightDenseTrialGeometry) (r : Set ℤ) : Prop :=
  oracleLightDenseSpan r g.arena.decoderPowers g.bits ∧ oracleLightDenseSpan r g.arena.encoderPowers g.encBits

end OracleLightDenseTrialGeometry


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def oracleLightPhysicalTrialGeometry {x : OracleInst} (hp : 0 < x.p)
    {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (start bc ac : ℕ) : OracleLightDenseTrialGeometry :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let side := oracleUnitSide x.p
  let bandWidth := selectorPhysicalBandWidth good
  ⟨start,x.n,x.s,side,bc,ac,good.card*2^k,2^M*2^M,
    selectorPhysicalBandCount (x.n*side) bandWidth,x.p,walshDenseUnitDivBits (x.n^11),
    walshDenseUnitDivBits x.n,k,bandWidth⟩

/-- Word and space obligations for the canonical dense trial and its
physical per-rank decoder and encoder calls. -/
structure OracleLightPhysicalTrialLimits (lim : Limits) (g : OracleLightDenseTrialGeometry) : Prop where
  localRoom : g.arena.free+(Nat.log 2 (walshDenseUnitMagnitude g.n g.p+1)+2) ≤ lim.space
  flatRoom : g.arena.free+(Nat.log 2 (g.n^11+1)+2) ≤ lim.space
  localWord : 8*(walshDenseUnitMagnitude g.n g.p : ℤ) ≤ lim.word
  flatWord : ((16*(g.n^11+1)^2 : ℕ) : ℤ) ≤ lim.word
  count : g.count ≤ g.n^11
  room : g.arena.free ≤ lim.space
  words : ∀ z ∈ g.words, |z| ≤ lim.word
  powBound : ((2^g.bits : ℕ) : ℤ) ≤ lim.word
  encPowBound : ((2^g.encBits : ℕ) : ℤ) ≤ lim.word
  sFit : (g.s : ℤ) ≤ lim.word
  small : 12 ≤ lim.word



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def denseSweepJobCtx (i : ℕ) : Expr := M (v 0 +' k i)

def oracleLightDenseSweepJobDecodeArgs : List Expr :=
  [v 1,denseSweepJobCtx 0,denseSweepJobCtx 1,denseSweepJobCtx 2,
    denseSweepJobCtx 3,denseSweepJobCtx 4,denseSweepJobCtx 5,denseSweepJobCtx 6,
    denseSweepJobCtx 7]

def oracleLightDenseSweepJobLaunchArgs : List Expr :=
  [M (v 4 +' k 2),denseSweepJobCtx 8,denseSweepJobCtx 9,M (v 5),denseSweepJobCtx 10,
    M (v 5 +' k 1),denseSweepJobCtx 4,denseSweepJobCtx 11,denseSweepJobCtx 12,
    denseSweepJobCtx 13,v 2,denseSweepJobCtx 14,denseSweepJobCtx 15,denseSweepJobCtx 18,
    M (v 4 +' k 3),M (v 6),M (v 6 +' k 1),M (v 4 +' k 4),denseSweepJobCtx 19,
    k 0,denseSweepJobCtx 20]




/-- Conditions on the emitted decoder record and live side and block tables.
The bounds on the decoded indices ensure that the subsequent pointer
arithmetic lands within those tables. -/
structure OracleLightDenseSweepJobRouting (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop where
  side_nonneg : 0 ≤ mem (mem (context+7).toNat).toNat
  side_lt : mem (mem (context+7).toNat).toNat < 2
  block_nonneg : 0 ≤ mem (mem (context+7).toNat+1).toNat
  block_lt : mem (mem (context+7).toNat+1).toNat < mem (context+3).toNat
  sides : oracleLightDenseSpan ready (mem (context+16).toNat) 4
  blocks : oracleLightDenseSpan ready (mem (context+17).toNat) (2*mem (context+3).toNat)

structure OracleLightDenseSweepJobTables (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop extends OracleLightDenseSweepJobRouting context mem ready where
  decoded : oracleLightDenseSpan ready (mem (context+7).toNat) 5


def OracleLightDenseSweepDecodePost (rank slices middleCap bands blocks fr dst : ℕ)
    (μ mem : ℕ → ℤ) : Prop :=
  mem dst = ((rank/slices/middleCap/bands/blocks : ℕ) : ℤ) ∧
  mem (dst+1) = ((rank/slices/middleCap/bands%blocks : ℕ) : ℤ) ∧
  mem (dst+2) = ((rank/slices/middleCap%bands : ℕ) : ℤ) ∧
  mem (dst+3) = ((rank/slices%middleCap : ℕ) : ℤ) ∧
  mem (dst+4) = ((rank%slices : ℕ) : ℤ) ∧
  ∀ z < fr, Outside dst 5 z → mem z = μ z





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

open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- The dense trial links the existing packing and residue procedures,
and shares division and transform routines among the sweep jobs. -/
def oracleLightDenseSweepProcedures : Program :=
  oracleLightCacheProcedures ++
    [exactQuotientBody, selectorNatDivmodBody 4 7,
      powTableBody, walshButterflyBlockBody, walshButterflyStageBody 10,
      walshButterflyLoopBody 11, walshButterflyInitBody 9 12,
      walshDenseSweepSideTableBody, walshDenseSweepBlockTableBody, walshDenseSweepContextBody,
      walshDenseSweepTablesBody 2 14 15, walshDenseSweepSetupBody 17 16,
      walshDenseSweepPowersBody 9, walshDenseSweepDecodeBody 8,
      walshBandMiddlePrepareBody 8, walshBandIndicatorBody 8 4, walshDenseBandBody 22 13,
      walshDenseBandRankedBody 21 23, walshDenseSweepLaunchBody 24,
      walshDenseSweepJobBody 20 25, walshDenseSweepBody 26,
      walshDenseSweepTrialBody 18 19 27, walshDenseSweepRawTrialBody 6 28]

def oracleLightDenseSweepNativeBody : Stmt := walshDenseSweepRawTrialBody 6 28

def oracleLightDenseSweepNativeTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let blocks := walshNativeBlockCount x.n x.s
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
  let count := 2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))
  let decodeV := x.n^11
  let bits := walshDenseUnitDivBits decodeV
  let divBits := walshDenseUnitDivBits x.n
  let V := walshDenseUnitMagnitude x.n x.p
  let tick := walshDenseBandRankedTime V x.p divBits (2^k)
    (walshDenseBandTime k (walshDenseBandIndicatorBudget divBits V))+
    (172*Nat.log 2 (decodeV+1)+116*bits+1005)
  walshDenseSweepRawTrialTime x.n x.U (walshDenseSweepTrialTime
    (walshDenseSweepSetupTime blocks) (walshDenseSweepPowersTime bits divBits)
    (walshDenseSweepTime count tick))






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

/-- A fixed call loads the raw dense trial ABI from one contiguous
28-word record whose address arrives in local zero. -/
def oracleLightDenseSweepRecordArgs : List Expr :=
  (List.range 28).map (fun i => M (v 0 +' k i))

def oracleLightDenseSweepRecordCallBody : Stmt :=
  .call 29 oracleLightDenseSweepRecordArgs 0

def oracleLightDenseSweepRecordCallOverhead : ℕ := 114

def oracleLightDenseSweepRecordCallTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  oracleLightDenseSweepRecordCallOverhead+oracleLightDenseSweepNativeTime x hp good





/-- The outer raw-trial record extends the existing trial geometry ABI
with the original matrix pointers and the first scratch address. -/
def oracleLightDenseSweepRecordWords (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  let start := cacheStart+2*(x.n*x.n)
  let g := oracleLightPhysicalTrialGeometry hp good start cacheStart (cacheStart+x.n*x.n)
  g.args ++ [(x.bc : ℤ),x.ac,start]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Inputs are the output record address, the matrix and cache addresses,
and the scalar geometry computed by the phase planner. -/
def oracleLightDenseSweepRecordWriteInputs (dst : ℕ) (x : OracleInst) (hp : 0 < x.p)
    {k : ℕ} (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,g.digitSide,g.blocks,g.slices,g.middleCap,g.bands,
    g.bits,g.encBits,k,g.width,g.bandWidth]

def oracleLightDenseSweepRecordWriteExprs : List Expr :=
  let area := v 1 *' v 1
  let ac := v 6 +' area
  let start := v 6 +' k 2 *' area
  let sides := start +' k 21
  let blocks := sides +' k 4
  let decoder := blocks +' k 2 *' v 8
  let encoder := decoder +' v 12
  let walsh := encoder +' v 13
  let encDesc := walsh +' v 14
  let decDesc := encDesc +' k 3
  let tmp := decDesc +' k 5
  let table := tmp +' k 1
  let free := table +' (k 2 *' v 8 *' v 11 *' v 10 *' v 9 *' v 15)
  [start,v 1,v 2,v 7,v 6,ac,sides,blocks,v 9,v 10,v 11,free,decoder,v 12,decDesc,v 3,
    encoder,v 13,tmp,v 15,v 14,walsh,v 16,encDesc,table,v 4,v 5,start]

def oracleLightDenseSweepRecordWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 oracleLightDenseSweepRecordWriteExprs





def oracleLightDenseSweepRecordWriteTime : ℕ :=
  selectorArenaEmitTime (v 0) oracleLightDenseSweepRecordWriteExprs






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

/-- The normalizer links at the length of any existing procedure list.
All its calls remain inside the five appended procedures. -/
def oracleLightNormalizeProcedures (base : ℕ) : Program :=
  [blockBitsBody,powTableBody,exactQuotientBody,normalizePairedCountsBody (base+2),
    prepareFoldedNormalizeBody base (base+1) (base+3)]

def oracleLightNormalizeNativeBody (base : ℕ) : Stmt :=
  prepareFoldedNormalizeBody base (base+1) (base+3)


private def oracleLightNormalizeAllowed (base p : ℕ) : Bool :=
  decide (p = base ∨ p = base+1 ∨ p = base+2 ∨ p = base+3)





/-- Append normalization directly after the fixed dense trial procedures.
Other native phases may still be linked after this block. -/
def oracleLightDenseSweepNormalizeProcedures : Program :=
  oracleLightDenseSweepProcedures ++ oracleLightNormalizeProcedures oracleLightDenseSweepProcedures.length



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate


/-- The record temporarily occupies the first cache cells. The reader
loads all arguments before either cache scan overwrites those cells. -/
def oracleLightDenseSweepRecordPhaseBody : Stmt :=
  .call 35 ((List.range 17).map v) 17 ;;
  .call 36 [v 0] 0

/-- Extend the dense and normalization prefix with the record writer,
reader and their composed entry. -/
def oracleLightDenseSweepRecordProcedures : Program :=
  oracleLightDenseSweepNormalizeProcedures ++
    [oracleLightDenseSweepRecordWriteBody,oracleLightDenseSweepRecordCallBody,
      oracleLightDenseSweepRecordPhaseBody]


def oracleLightDenseSweepRecordPhaseTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  oracleLightDenseSweepRecordWriteTime+oracleLightDenseSweepRecordCallTime x hp good+22

def OracleLightDenseSweepRecordPhaseResult
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) {k cacheStart : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (μ : ℕ → ℤ) (ret : ℤ) (out : ℕ → ℤ) : Prop :=
  let g := oracleLightPhysicalTrialGeometry hp good (cacheStart+2*(x.n*x.n))
    cacheStart (cacheStart+x.n*x.n)
  ret = (g.count : ℤ) ∧
    (∀ (right : Bool) (block : Fin g.blocks) (band : Fin g.bands),
      WalshPhysicalBandTableLoaded out
        (walshDenseSweepBandBase g.arena.table g.blocks g.bands g.middleCap g.slices g.width
          (finTwoEquiv.symm right).val block.val band.val) good
        ((oracleUnitPackedLayout x (block.val*(x.n*x.n)) hp).physicalWalshCoefficientTable
          right μ good band.val)) ∧
    Kept μ out cacheStart







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

theorem oracleLightDenseSweep_delta_eq (M : ℕ) :
    (10107*M ⌈/⌉ 1000)-M = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := by
  congr 1
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul (by decide : 0 < 1000)).2
    have h := Nat.le_ceil ((10107/1000 : ℝ)*(M : ℝ))
    have hc : (10107 : ℝ)*M ≤ 1000*(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℕ) := by linarith
    exact_mod_cast hc
  · apply Nat.ceil_le.mpr
    have h := le_smul_ceilDiv (a := 1000) (b := 10107*M) (by decide : 0 < (1000 : ℕ))
    change 10107*M ≤ 1000*(10107*M ⌈/⌉ 1000) at h
    have hc : (10107 : ℝ)*M ≤ 1000*((10107*M ⌈/⌉ 1000 : ℕ) : ℝ) := by exact_mod_cast h
    linarith only [hc]

/-- The witness's rounded aspect delta is produced from the native
middle-bit count, leaving memory untouched. -/
def oracleLightDenseSweepDeltaBody (pCount : ℕ) : Stmt :=
  .call pCount [k 10107 *' v 0,k 1000] 1 ;;
  .set 0 (v 1 -' v 0)

def oracleLightDenseSweepDeltaTime (M : ℕ) : ℕ :=
  walshRuntimeBlockCountTime (walshNativeBlockCount (10107*M) 1000)+15

theorem oracleLightDenseSweepDelta_meets
    {lim : Limits} {P : Program} {d entry pCount M : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightDenseSweepDeltaBody pCount))
    (hc : P[pCount]? = some walshRuntimeBlockCountBody)
    (hDepth : d < lim.depth)
    (hWord : ((10107*M : ℕ) : ℤ) ≤ lim.word)
    (hConst : (10107 : ℤ) ≤ lim.word) :
    Meets lim P entry d [M] μ (oracleLightDenseSweepDeltaTime M)
      (fun ret out => ret = ((⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M : ℕ) : ℤ) ∧ out = μ) := by
  let C := (10107*M ⌈/⌉ 1000)
  have hCount : walshNativeBlockCount (10107*M) 1000 = C := rfl
  have hLe : M ≤ C := by
    have h := le_smul_ceilDiv (a := 1000) (b := 10107*M) (by decide : 0 < (1000 : ℕ))
    change 10107*M ≤ 1000*C at h
    omega
  have hC : C ≤ 10107*M := (ceilDiv_le_iff_le_mul (by decide : 0 < 1000)).2 (by omega)
  have hCWord : (C : ℤ) ≤ lim.word := (by exact_mod_cast hC : (C : ℤ) ≤ (10107*M : ℕ)).trans hWord
  have hSub : (0 : ℤ) ≤ (C : ℤ)-M := by omega
  have hMul : (10107 : ℤ)*(M : ℤ) ≤ lim.word := by exact_mod_cast hWord
  apply Meets.of_body he
  unfold oracleLightDenseSweepDeltaBody oracleLightDenseSweepDeltaTime
  have hCall := walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hc
    (by decide : 0 < (1000 : ℕ)) hWord (by omega)
  light_call hCall using Nat.cast_mul with ret out hResult
  obtain ⟨hRet,hMem⟩ := hResult
  rw [hCount] at hRet
  light_set (((C-M : ℕ) : ℤ)) using hRet,Nat.cast_sub hLe
  refine ⟨?_,hMem⟩
  simpa [frame,setLocal,C] using oracleLightDenseSweep_delta_eq M


theorem oracleLightDenseSweepDivBits_size {n : ℕ} (hn : 0 < n) :
    walshDenseUnitDivBits n = n.size := by
  apply Nat.le_antisymm
  · exact Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.pow_log_le_self 2 hn.ne'))
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) n)

/-- Compute the scalar writer geometry from the physical side, native
middle dimension and catalog cardinality. All calls before the final
writer use registers only. -/
def oracleLightDenseSweepPlannerPrefixBody (pDelta pPower pCount pBits : ℕ) : Stmt :=
  .call pDelta [v 8] 10 ;;
  .call pPower [k 2,v 10] 11 ;;
  .call pPower [k 4,v 8] 12 ;;
  .call pCount [v 1,v 2] 13 ;;
  .set 14 (v 9 *' v 11) ;;
  .set 15 (v 14 *' v 11) ;;
  .call pCount [v 1 *' v 7,v 15] 16 ;;
  .call pPower [v 1,k 11] 17 ;;
  .call pBits [v 17] 18 ;;
  .call pBits [v 1] 19 ;;
  .skip

def oracleLightDenseSweepPlannerTailArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 13,v 14,v 12,v 16,v 18,v 19,v 10,v 11,v 15]

def oracleLightDenseSweepPlannerBody (pDelta pPower pCount pBits pTail : ℕ) : Stmt :=
  oracleLightDenseSweepPlannerPrefixBody pDelta pPower pCount pBits ;;
  .call pTail oracleLightDenseSweepPlannerTailArgs 0

def oracleLightDenseSweepPlannerInputs (dst : ℕ) (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart : ℕ) : List ℤ :=
  [dst,x.n,x.s,x.p,x.bc,x.ac,cacheStart,oracleUnitSide x.p,
    (oracleUnitPackedLayout x 0 hp).middleBits,good.card]

def oracleLightDenseSweepPlannerPrefixTime (n M k blocks bands : ℕ) : ℕ :=
  oracleLightDenseSweepDeltaTime M + (20*k+15) + (20*M+15) +
    walshRuntimeBlockCountTime blocks + walshRuntimeBlockCountTime bands +
    (20*11+15) + blockBitsTime (n^11) + blockBitsTime n +
    100


def oracleLightDenseSweepPlannerTime (n M k blocks bands tailTime : ℕ) : ℕ :=
  oracleLightDenseSweepPlannerPrefixTime n M k blocks bands+tailTime+19

def oracleLightDenseSweepLinkedPlannerBody : Stmt :=
  oracleLightDenseSweepPlannerBody 40 38 2 39 37

def oracleLightDenseSweepPlannerSuffix : Program :=
  [fullFoldPowerBody,blockBitsBody,oracleLightDenseSweepDeltaBody 2,oracleLightDenseSweepLinkedPlannerBody]

def oracleLightDenseSweepPlannerProcedures : Program :=
  oracleLightDenseSweepRecordProcedures ++ oracleLightDenseSweepPlannerSuffix




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Use the existing native packing output for the physical side and
middle dimension. The catalog stage supplies one scalar cardinality. -/
def oracleLightDenseSweepPackedPlannerBody : Stmt :=
  .call 3 [v 1,v 2,v 3,v 6] 8 ;;
  .call 41 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 8,M (v 6 +' k 6),v 7] 0

def oracleLightDenseSweepPackedPlannerProcedures : Program :=
  oracleLightDenseSweepPlannerProcedures ++ [oracleLightDenseSweepPackedPlannerBody]

def oracleLightDenseSweepPackedPlannerInputs (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) (cacheStart : ℕ) :
    List ℤ :=
  [cacheStart,x.n,x.s,x.p,x.bc,x.ac,cacheStart,good.card]

def oracleLightDenseSweepPackedPlannerTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) : ℕ :=
  let M := (oracleUnitPackedLayout x 0 hp).middleBits
  let blocks := walshNativeBlockCount x.n x.s
  let bands := selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (selectorPhysicalBandWidth good)
  walshRuntimeShapeTime x.n x.s x.p+walshRuntimeBlockCountTime blocks+50+
    oracleLightDenseSweepPlannerTime x.n M k blocks bands
      (oracleLightDenseSweepRecordPhaseTime x hp good)+21


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2

/-- Link the packed request input after the dense sweep planner. The
request scan shares the prefix's quotient, remainder, and power code. -/
def oracleLightPackedRequestProcedures : Program :=
  oracleLightDenseSweepPackedPlannerProcedures ++
    [oracleRequestKernelBody 4 7,oracleRequestTableBody 43,oraclePackedInputBody 9 44]






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 Filter APSP.PriceCertificate

private theorem densePlanner_side_le {n p : ℕ} (hp : 0 < p) (hpn : p ≤ n^2) :
    oracleUnitSide p ≤ 2*n := by
  by_contra! h
  have hs := (oracleUnitSide_bounds hp).2.2.2
  have hh := Nat.mul_le_mul h.le h.le
  nlinarith
    only [hs,hh,hpn]

private theorem densePlanner_middle_le {x : OracleInst} (hp : 0 < x.p) (hs : x.s ≤ x.n)
    (hn : 2 ≤ x.n) (hpn : x.p ≤ x.n^2) :
    (oracleUnitPackedLayout x 0 hp).middleBits ≤ 3*(x.n+1) := by
  have h := (walshUnitLocatorDim_le (index := 0) hp (by omega) hs hpn).1
  exact h.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.log_le_self 2 x.n)))


/-- Every word used by the fixed scalar planner fits the same word
limit already established for the physical sweep. -/
theorem oracleLightDenseSweepPlanner_wordBounds
    {lim : Limits} {x : OracleInst} (hp : 0 < x.p) (hn : 2 ≤ x.n)
    (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2)
    (hWord : ((x.n^28 : ℕ) : ℤ) ≤ lim.word) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    (10107 : ℤ) ≤ lim.word ∧
    ((x.n*oracleUnitSide x.p : ℕ) : ℤ) ≤ lim.word ∧
    (2 : ℤ)^(x.n^11).size ≤ lim.word ∧ (2 : ℤ)^x.n.size ≤ lim.word ∧
    ((10107*M : ℕ) : ℤ) ≤ lim.word ∧ ((4^M : ℕ) : ℤ) ≤ lim.word := by
  intro M
  have hN : 0 < x.n := by omega
  have hCast (i : ℕ) (h : i ≤ x.n^28) : (i : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr h).trans hWord
  have hConst := hCast 10107 ((by decide : (10107 : ℕ) ≤ 2^28).trans (Nat.pow_le_pow_left hn _))
  have hM := densePlanner_middle_le hp hsn hn hpn
  have h27 : 60642 ≤ x.n^27 := (by decide : (60642 : ℕ) ≤ 2^27).trans (Nat.pow_le_pow_left hn _)
  have hAxis : x.n*oracleUnitSide x.p ≤ x.n^28 := calc
    _ ≤ x.n*(2*x.n) := Nat.mul_le_mul_left _ (densePlanner_side_le hp hpn)
    _ = 2*x.n^2 := by ring
    _ ≤ x.n*x.n^2 := Nat.mul_le_mul_right _ hn
    _ = x.n^3 := by ring
    _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by decide)
  have hPoly : 10107*M ≤ x.n^28 := calc
    _ ≤ 60642*x.n := by change M ≤ 3*(x.n+1) at hM; omega
    _ ≤ x.n^27*x.n := Nat.mul_le_mul_right _ h27
    _ = x.n^28 := by ring
  have hMid : 4^M ≤ x.n^28 := calc
    _ = 2^M*2^M := by rw [← mul_pow]; rfl
    _ ≤ 4*x.s*x.p := (oracleUnitPackedLayout_volume (index := 0) hN hs hp).2.le
    _ ≤ 4*x.n*x.n^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ hsn) hpn
    _ = 4*x.n^3 := by ring
    _ ≤ x.n^2*x.n^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn 2)
    _ = x.n^5 := by ring
    _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by decide)
  have hPow (e : ℕ) (he : e < 28) : (2 : ℤ)^(x.n^e).size ≤ lim.word := by
    have hPos : 0 < x.n^e := pow_pos hN _
    have hh := (walshDenseUnitDivBits_pow hPos).2
    rw [oracleLightDenseSweepDivBits_size hPos] at hh
    have h : 2^(x.n^e).size ≤ x.n^28 := calc
      _ ≤ 2*x.n^e := hh
      _ ≤ x.n*x.n^e := Nat.mul_le_mul_right _ hn
      _ = x.n^(e+1) := by rw [pow_succ,Nat.mul_comm]
      _ ≤ x.n^28 := Nat.pow_le_pow_right hN (by omega)
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hCast _ h
  exact ⟨hConst,hCast _ hAxis,hPow 11 (by decide),by simpa only [pow_one] using hPow 1 (by decide),
    hCast _ hPoly,hCast _ hMid⟩








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

/-- Build the packed dense table, then the two request tables above it.
The request routine leaves the dense region intact. -/
def oracleLightPackedDenseRequestSetupBody : Stmt :=
  .call 42 [v 7,v 0,v 5,v 6,v 3,v 4,v 7,v 8] 12 ;;
  .call 45 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 9,v 10,v 11] 13 ;;
  .set 0 (v 12)

def oracleLightPackedDenseRequestSetupProcedures : Program :=
  oracleLightPackedRequestProcedures ++ [oracleLightPackedDenseRequestSetupBody]

def oracleLightPackedDenseRequestSetupInputs (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k))
    (cacheStart requestBase bits : ℕ) : List ℤ :=
  [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,cacheStart,good.card,requestBase,oracleUnitSide x.p,bits]

def oracleLightPackedDenseRequestSetupTime (x : OracleInst) (hp : 0 < x.p) {k : ℕ}
    (good : Finset (WalshBandBlock (oracleUnitPackedLayout x 0 hp).middleBits k)) (bits : ℕ) : ℕ :=
  oracleLightDenseSweepPackedPlannerTime x hp good+oraclePackedInputTime x.n x.U x.p bits+24





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Compiler Light.Filter2

private def scaleLowStep : Stmt :=
  .store (v 0 +' v 3) (v 2 *' M (v 0 +' v 3))




/-- The redistributed normalizer reuses the same exact quotient phase
and adds only the two native factorial-scaling procedures. -/
def oracleLightRedistributedNormalizeProcedures : Program :=
  oracleLightPackedDenseRequestSetupProcedures ++
    [walshFactorialScaleBody,walshScaleLowBody,walshNormalizeRedistributedBody 47 48 34]




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the common multiple, scale the low numerator, and normalize. -/
def walshNormalizeLCMBody (pLCM pLow pPrepare : ℕ) : Stmt :=
  .call pLCM [v 7,v 8,v 9,v 10] 11 ;;
  .call pLow [v 1,v 3,v 11] 12 ;;
  .set 11 (v 4 *' v 11) ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 11,v 5,v 6] 0

def walshNormalizeLCMTime (len s H V bits : ℕ) : ℕ :=
  walshLCMTime H V bits + walshScaleLowTime len + prepareFoldedNormalizeTime len s + 45


set_option maxHeartbeats 800000 in
theorem oracleLightWalshGcd_initialized {lim : Limits} {P : Program}
    {d t pMod : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody)
    (h : Exec lim P d (walshGcdBody pMod) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (walshGcdBody pMod) a b t ready final := by
  generalize he : walshGcdBody pMod = s at h
  induction h generalizing ready with
  | whileFalse hs hc =>
    change Stmt.while (k 0 <' v 1) (walshGcdStepBody pMod) = _ at he
    cases he
    exact ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩⟩
  | whileTrue hs hc hStep hTail _ ih =>
    change Stmt.while (k 0 <' v 1) (walshGcdStepBody pMod) = _ at he
    cases he
    unfold walshGcdStepBody at hStep
    cases hStep with | seq hCall hSets =>
    cases hCall with | call hcs hce hcd hcr =>
    rw [hm,Option.some.injEq] at hce
    cases hce
    obtain ⟨mid,hm'⟩ := oracleLightEmod_initialized (r := ready) hcr
    cases hSets with | seq hSet hSet' =>
    cases hSet with | set hs0 =>
    cases hSet' with | set hs1 =>
    obtain ⟨final,hTail'⟩ := ih (ready := mid) rfl
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.call hcs ?_ hm hcd hm') (.seq (.set hs0 trivial) (.set hs1 trivial))) hTail'⟩
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  | skip | set | store | seq | iteTrue | iteFalse | call =>
    unfold walshGcdBody at he
    cases he

private theorem walshLCMStep_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1)) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1)) a b t ready final ∧
      oracleLightDenseSpan final (b.loc 2) (b.loc 3) := by
  unfold walshLCMStepBody at h ⊢
  cases h with | seq hStep hIndex =>
  cases hStep with | seq hGcd hQuot =>
  cases hGcd with | call hgs hge hgd hgr =>
  rw [hg,Option.some.injEq] at hge
  cases hge
  obtain ⟨mid,hg'⟩ := oracleLightWalshGcd_initialized (ready := ready) hm hgr
  cases hQuot with | call hqs hqe hqd hqr =>
  rw [hq,Option.some.injEq] at hqe
  cases hqe
  have hLive : oracleLightDenseSpan mid (a.loc 2) (a.loc 3) :=
    fun i hi hEnd => hg'.keeps (hPowers i hi hEnd)
  have hq' := oracleLightExactQuotient_initialized hqr
    (by simpa [frame,Expr.val,Function.update_of_ne,oracleLightDenseSpan] using hLive)
  cases hIndex with | set hs =>
  refine ⟨mid,.seq (.seq (.call hgs ?_ hg hgd hg') (.call hqs ?_ hq hqd hq'))
    (.set hs ⟨trivial,trivial⟩),?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl <;> first | trivial | exact ⟨trivial,trivial⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> first | trivial | exact ⟨trivial,⟨trivial,trivial⟩⟩
  · simpa [Function.update_of_ne] using hLive

private theorem walshLCMLoop_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (.while (v 5 <' v 0)
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (.while (v 5 <' v 0)
      (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) a b t ready final := by
  generalize he : (Stmt.while (v 5 <' v 0)
    (walshLCMStepBody pGcd pQuot ;; .set 5 (v 5 +' k 1))) = s at h
  induction h generalizing ready with
  | whileFalse hs hc => cases he; exact ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩⟩
  | whileTrue hs hc hStep hTail _ ih =>
    cases he
    obtain ⟨mid,hStep',hLive⟩ := walshLCMStep_initialized hm hg hq hStep hPowers
    obtain ⟨final,hTail'⟩ := ih hLive rfl
    exact ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩ hStep' hTail'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightWalshLCM_initialized {lim : Limits} {P : Program}
    {d t pGcd pMod pQuot : ℕ} {a b : State} {ready : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hg : P[pGcd]? = some (walshGcdBody pMod))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (walshLCMBody pGcd pQuot) a b t)
    (hPowers : oracleLightDenseSpan ready (a.loc 2) (a.loc 3)) :
    ∃ final, OracleNativeInitializedExec lim P d (walshLCMBody pGcd pQuot) a b t ready final := by
  unfold walshLCMBody Stmt.for at h ⊢
  cases h with | seq hInit hTail =>
  cases hTail with | seq hFor hRet =>
  cases hFor with | seq hIndex hLoop =>
  cases hInit with | set hinit =>
  cases hIndex with | set hindex =>
  cases hRet with | set hret =>
  obtain ⟨final,hLoop'⟩ := walshLCMLoop_initialized hm hg hq hLoop
    (by simpa [Function.update_of_ne] using hPowers)
  exact ⟨final,.seq (.set hinit trivial) (.seq (.seq (.set hindex trivial) hLoop') (.set hret trivial))⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2

/-- The same polynomial bound covers the raw low accumulator, its
LCM-scaled value, the scaled high accumulator, and every quotient probe. -/
theorem walshLCMAccumulatorEnvelope {n H m k s : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hmk : m+k ≤ 6*(Nat.log 2 n+1)) (hs : s ≤ n) :
    (Nat.lcmUpto H : ℤ)*(2 : ℤ)^(12*(m+k)) ≤ (2*n : ℤ)^132 ∧
      (4 : ℤ)^(m+k)*Nat.lcmUpto H*(2 : ℤ)^Nat.size s ≤ (2*n : ℤ)^132 := by
  have h := walshRedistribution_lcmEnvelope_le hn hH hmk hs
  have h0 : Nat.lcmUpto H*2^(12*(m+k)) ≤ (2*n)^132 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_left ..))).trans h
  refine ⟨by exact_mod_cast h0,?_⟩
  have h1 : Nat.lcmUpto H*2^(2*(m+k)+Nat.size s) ≤ (2*n)^132 :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (le_max_right ..))).trans h
  have hEq : 4^(m+k)*Nat.lcmUpto H*2^Nat.size s =
      Nat.lcmUpto H*2^(2*(m+k)+Nat.size s) := by
    rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul, pow_add]
    ac_rfl
  exact_mod_cast hEq.le.trans h1



/-- LCM setup uses cubic logarithmic fuel with power-table width
chosen from the private-site bound. -/
theorem walshLCMTime_log_le {n H : ℕ} (hH : H ≤ 6*(Nat.log 2 n+1)) :
    let L := Nat.log 2 n+1
    walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 := by
  intro L
  change H ≤ 6*L at hH
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hlog : Nat.log 2 (2^(60*L)+1)+1 ≤ 62*L := by
    have h : Nat.log 2 (2^(60*L)+1) < 60*L+1 := by
      apply (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (by positivity)).2
      rw [pow_succ]
      have hbig : 2 ≤ 2^(60*L) := by
        simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 60*L by omega))
      omega
    omega
  have hpow2 : L^2 ≤ L^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow1 : L ≤ L^3 := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ 3 by decide))
  have hpow0 : 1 ≤ L^3 := Nat.succ_le_of_lt (by positivity)
  unfold walshLCMTime walshGcdTime exactQuotientTime
  calc
    _ ≤ (6*L)*((6*L)*(43*(62*L)+90)+10+ (29*(61*L)+8)+88)+20 := by
      have hbits : 60*L+1 ≤ 61*L := by omega
      gcongr
    _ = 95976*L^3+13854*L^2+636*L+20 := by ring
    _ ≤ 120000*L^3 := by omega

/-- Canonical parameters discharge all numeric premises of the native
LCM computation from a single polynomial word bound. -/
theorem walshLCM_parameters_fit {n H : ℕ} {word : ℤ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) (hWord : (2*n : ℤ)^132 ≤ word) :
    let L := Nat.log 2 n+1
    let V := (2 : ℕ)^(60*L)
    let bits := 60*L+1
    H ≤ V ∧ Nat.lcmUpto H ≤ V ∧ Nat.lcmUpto H < 2^bits ∧
      (8*V+16 : ℤ) ≤ word ∧ (H+1 : ℤ)*(2 : ℤ)^bits ≤ word := by
  intro L V bits
  change H ≤ 6*L at hH
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hbase : 2^L ≤ 2*n := by
    dsimp [L]
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hbig (a : ℕ) (ha : a ≤ L*132) : 2^a ≤ (2*n)^132 := calc
    _ ≤ 2^(L*132) := Nat.pow_le_pow_right (by decide) ha
    _ = (2^L)^132 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hbase _
  have hHpow : H+1 ≤ 2^(6*L) :=
    (Nat.add_le_add_right hH 1).trans (Nat.succ_le_of_lt (Nat.lt_pow_self (by decide)))
  have hHVal : H ≤ V := (Nat.le_succ H).trans
    (hHpow.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hLCM : Nat.lcmUpto H ≤ V := (walshRedistribution_lcm_le H).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨hHVal,hLCM,hLCM.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)),?_,?_⟩
  · have hsmall : 16 ≤ V := by
      change (2 : ℕ)^4 ≤ 2^(60*L)
      exact Nat.pow_le_pow_right (by decide) (show 4 ≤ 60*L by omega)
    have h : 8*V+16 ≤ (2*n)^132 := calc
      _ ≤ V*16 := by omega
      _ = 2^(60*L+4) := by rw [pow_add]; rfl
      _ ≤ _ := hbig _ (by omega)
    exact (by exact_mod_cast h : (8*V+16 : ℤ) ≤ (2*n : ℤ)^132).trans hWord
  · have h : (H+1)*2^bits ≤ (2*n)^132 := calc
      _ ≤ 2^(6*L)*2^bits := Nat.mul_le_mul_right _ hHpow
      _ = 2^(6*L+bits) := (pow_add ..).symm
      _ ≤ _ := hbig _ (by dsimp [bits]; omega)
    exact (by exact_mod_cast h : (H+1 : ℤ)*(2 : ℤ)^bits ≤ (2*n : ℤ)^132).trans hWord

open Filter APSP.PriceCertificate

/-- The canonical LCM normalizer retains the existing certified
normalization rate in every prime phase. -/
theorem walshWitnessLCMNormalizeFuel_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ (x : OracleInst) (phase : ℝ) (H : ℕ),
      x.n = n → x.s = fullFoldWitnessBlock n → H ≤ 6*(Nat.log 2 n+1) →
      (walshNormalizeLCMTime x.len x.s H (2^(60*(Nat.log 2 n+1))) (60*(Nat.log 2 n+1)+1) : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨K,hK,hBase⟩ := walshWitnessNormalizeFuel_le
  let C : ℝ := 2/Real.log 2
  let δ : ℝ := 1/10^13
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 3 (show 0 < δ by unfold δ; positivity)).eventuallyLE
  refine ⟨K+120000*C^3+1,by positivity,?_⟩
  filter_upwards [hBase,hlog,eventually_ge_atTop (2 : ℕ)] with n hBase hlog hn
  intro x phase H hx hs hH
  let L : ℕ := Nat.log 2 n+1
  let r : ℝ := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsmall : (Real.log n)^3 ≤ (n : ℝ)^δ := by
    have hThree : (Real.log n)^(3 : ℝ) = (Real.log n)^(3 : ℕ) := Real.rpow_natCast _ 3
    apply (le_abs_self _).trans
    simpa only [hThree, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ n) δ)] using hlog
  have hL : (L : ℝ) ≤ C*Real.log n := by
    have h := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,C] at h ⊢
    exact h
  have hRate : δ ≤ r := by
    dsimp [r]
    simp only [savedFullFoldPhaseSavings]
    norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hExtra : (L : ℝ)^3 ≤ C^3*(n : ℝ)^r := calc
    _ ≤ (C*Real.log n)^3 := pow_le_pow_left₀ (by positivity) hL _
    _ = C^3*(Real.log n)^3 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hsmall.trans (Real.rpow_le_rpow_of_exponent_le hnR hRate)) (by positivity)
  have hOne : (1 : ℝ) ≤ (n : ℝ)^r := Real.one_le_rpow hnR (by unfold δ at hRate; linarith)
  have hBudget := walshLCMTime_log_le (n := n) hH
  have hBase' := hBase x phase H hx hs hH
  have hTime : walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) ≤
      walshNormalizeRedistributedTime x.len x.s H+120000*L^3+1 := by
    unfold walshNormalizeLCMTime walshNormalizeRedistributedTime
    change walshLCMTime H (2^(60*L)) (60*L+1) ≤ 120000*L^3 at hBudget
    omega
  change (walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) : ℝ) ≤
    (K+120000*C^3+1)*(n : ℝ)^r
  have hTimeR : (walshNormalizeLCMTime x.len x.s H (2^(60*L)) (60*L+1) : ℝ) ≤
      (walshNormalizeRedistributedTime x.len x.s H : ℝ)+120000*(L : ℝ)^3+1 := by
    exact_mod_cast hTime
  change (walshNormalizeRedistributedTime x.len x.s H : ℝ) ≤ K*(n : ℝ)^r at hBase'
  have hResult := mul_le_mul_of_nonneg_left hExtra (show (0 : ℝ) ≤ 120000 by norm_num)
  linarith only [hTimeR,hBase',hResult,hOne]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Write the weights at the absolute orders a through H. The second
quotient advances the binomial recurrence without forming a factorial. -/
def walshRedistributionWeightStep (pQuot : ℕ) : Stmt :=
  .call pQuot [v 2,v 7,v 3,v 4] 9 ;;
  .store (v 5 +' v 0 +' v 8) (v 9) ;;
  .call pQuot [v 7 *' (v 0 +' v 8 +' k 1),v 8 +' k 1,v 3,v 4] 7

def walshRedistributionWeightsBody (pQuot : ℕ) : Stmt :=
  .set 6 (v 1 -' v 0 +' k 1) ;;
  .set 7 (k 1) ;;
  .for 8 (v 6) (walshRedistributionWeightStep pQuot) ;;
  .set 0 (k 0)

def walshRedistributionWeightsTime (a H bits : ℕ) : ℕ :=
  (H-a+1)*(2*exactQuotientTime bits+60)+20

/-- The exact integer weight can seed any row with the same private
count and target order. Orders below the threshold are handled by the
existing seed guard. -/
theorem walshRedistributionWeights_meets
    {lim : Limits} {P : Program} {d entry pQuot a H powers bits dst : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightsBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (ha : a ≤ H) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTable : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ lim.space)
    (hDst : dst+H+1 ≤ lim.space) (hApart : Apart (dst+a) (H-a+1) powers bits)
    (hBitLimit : H+2 ≤ bits) (hScaleLimit : Nat.lcmUpto H < 2^bits)
    (hWord : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [a,H,Nat.lcmUpto H,powers,bits,dst] μ
      (walshRedistributionWeightsTime a H bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        SameOutside μ out (dst+a) (H-a+1)) := by
  let scale := Nat.lcmUpto H
  let count := H-a+1
  let value (j : ℕ) := ((scale/(a+j).choose a : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ temp : ℤ, σ = ⟨frame [a,H,scale,powers,bits,dst,count,(a+j).choose a,j,temp],
      wrote μ (dst+a) value j⟩
  have hPowOne : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by decide)
  have hPowWord : (2 : ℤ)^bits ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPowOne).trans hWord
  have hCountWord : (count : ℤ) ≤ lim.word := by
    have h : count ≤ H+1 := by dsimp [count]; omega
    have hh := (Nat.lt_pow_self (n := H+1) (by decide : 1 < (2 : ℕ))).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show H+1 ≤ bits by omega))
    exact (by exact_mod_cast h.trans hh : (count : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
  have hDiff : (0 : ℤ) ≤ (H : ℤ)-a := by omega
  have hCountCast : (count : ℤ) = (H : ℤ)-a+1 := by
    simp [count,Nat.cast_sub ha]
  have hOne : (1 : ℤ) ≤ lim.word := hPowOne.trans hPowWord
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (by exact_mod_cast hScaleLimit.le : (scale : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
  have hChooseFit (d : ℕ) (hd : d ≤ H+1) : d.choose a < 2^bits := by
    exact ((Nat.choose_le_two_pow d a).trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hd)).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) (by omega))
  have hPowerTable (j : ℕ) (hj : j ≤ count) : Seg (wrote μ (dst+a) value j) powers (powList 2 bits) := by
    apply hTable.congr
    intro i hi
    rw [length_powList] at hi
    exact wrote_rest (by unfold Outside Apart at *; omega)
  have hStepTime : ∀ b : ℕ, 2*exactQuotientTime b+52+8 = 2*exactQuotientTime b+60 := by
    intro b
    omega
  apply Meets.of_body he
  unfold walshRedistributionWeightsBody walshRedistributionWeightsTime
  light_set (count : ℤ) using hCountCast
  light_set (1 : ℤ)
  let stepTime := 2*exactQuotientTime bits+52
  have hLoop : Ends lim P d (.for 8 (v 6) (walshRedistributionWeightStep pQuot))
      ⟨frame [a,H,scale,powers,bits,dst,count,1],μ⟩ (count*(stepTime+8)+6) (Inv count) := by
    refine Ends.for Inv count stepTime ?_ ?_ ?_ ?_ hCountWord (by simp [Expr.cost, show 1+stepTime+7 = stepTime+8 by omega])
    · refine ⟨0,?_⟩
      simp only [update_frame_setLocal,Nat.cast_zero,Nat.add_zero,Nat.choose_self,Nat.cast_one,wrote_zero]
      exact congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [a,H,scale,powers,bits,dst,count,1,0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨temp,rfl⟩ := hInv
      let ord := a+j
      let binom := ord.choose a
      let next := (ord+1).choose a
      let weight := scale/binom
      have hOrd : ord ≤ H := by dsimp [ord,count] at *; omega
      have hBinomPos : 0 < binom := Nat.choose_pos (Nat.le_add_right _ _)
      have hBinomFit : binom < 2^bits := hChooseFit ord (by omega)
      have hNextFit : next < 2^bits := hChooseFit (ord+1) (by omega)
      have hWeightFit : weight < 2^bits := (Nat.div_le_self _ _).trans_lt hScaleLimit
      have hDiv : binom ∣ scale := walshRedistribution_choose_dvd_lcm (Nat.le_add_right _ _) hOrd
      have hWeightEq : (binom : ℤ)*weight = (scale : ℤ) := by
        exact_mod_cast (Nat.mul_comm _ _).trans (Nat.div_mul_cancel hDiv)
      have hBinomWord : (binom : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hBinomFit.le) (by positivity)).trans hWord
      have hWeightSpec := exactQuotient_meets (d := d+1) hq hBinomPos hWeightFit
        (hPowerTable j hj.le) hPowEnd hSpace hBinomWord
      have hNextEq : (binom : ℤ)*((ord : ℤ)+1) = ((j : ℤ)+1)*(next : ℤ) := by
        have h := Nat.choose_mul_succ_eq ord a
        have hSub : ord+1-a = j+1 := by dsimp [ord]; omega
        rw [hSub,Nat.mul_comm (Nat.choose (ord+1) a)] at h
        exact_mod_cast h
      have hIndexFit : j+1 ≤ 2^bits := by
        have hh : j+1 ≤ H+1 := by dsimp [count] at *; omega
        exact hh.trans ((Nat.lt_pow_self (n := H+1) (by decide : 1 < 2)).le.trans
          (Nat.pow_le_pow_right (by decide) (by omega)))
      have hIndexW : ((j : ℤ)+1)*(2 : ℤ)^bits ≤ lim.word :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hIndexFit) (by positivity)).trans hWord
      have hNextW : |(binom : ℤ)*((ord : ℤ)+1)| ≤ lim.word := by
        rw [abs_of_nonneg (by positivity),hNextEq]
        exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hNextFit.le) (by positivity)).trans hIndexW
      have hOrdWord : ((ord : ℤ)+1) ≤ lim.word := by
        have hz : ((ord : ℤ)+1) ≤ (2 : ℤ)^bits := by
          exact_mod_cast ((show ord+1 ≤ H+1 by omega).trans
            ((Nat.lt_pow_self (n := H+1) (by decide : 1 < 2)).le.trans
              (Nat.pow_le_pow_right (by decide) (by omega))))
        exact hz.trans hPowWord
      have hWriteAddress : dst+a+j < lim.space := by dsimp [count] at *; omega
      have hAddressWord : ((dst+a+j : ℕ) : ℤ) ≤ lim.word := (Int.ofNat_le.mpr hWriteAddress.le).trans hSpace
      have hAddressPrefixWord : ((dst+a : ℕ) : ℤ) ≤ lim.word := by omega
      have hWeightWord : (weight : ℤ) ≤ lim.word :=
        (by exact_mod_cast hWeightFit.le : (weight : ℤ) ≤ (2 : ℤ)^bits).trans hPowWord
      unfold walshRedistributionWeightStep
      light_call hWeightSpec using scale,ord,binom,hWeightEq with ret mem hRet
      obtain ⟨rfl,rfl⟩ := hRet
      light_store (dst+a+j) (weight : ℤ) using Nat.cast_add
      have hNextSpec := exactQuotient_meets (d := d+1) (scale := j+1) (quotient := next)
        hq (by omega) hNextFit (hPowerTable (j+1) hj) hPowEnd hSpace (by simpa using hIndexW)
      have hWrote : Function.update (wrote μ (dst+a) value j) (dst+a+j) (weight : ℤ) =
          wrote μ (dst+a) value (j+1) := wrote_succ
      rw [← hWrote] at hNextSpec
      have hNextNonneg : 0 ≤ ((a+j).choose a : ℤ)*((a : ℤ)+j+1) := by positivity
      have hNextAbs : |((a+j).choose a : ℤ)*((a : ℤ)+j+1)| ≤ lim.word := by
        simpa [ord,binom,Nat.cast_add] using hNextW
      have hNextEq' : ((a+j).choose a : ℤ)*((a : ℤ)+j+1) = ((j : ℤ)+1)*(next : ℤ) := by
        simpa [ord,binom,Nat.cast_add] using hNextEq
      have hOrdWord' : (a : ℤ)+j+1 ≤ lim.word := by
        simpa [ord,Nat.cast_add] using hOrdWord
      have hNextProd0 : 0 ≤ ((j : ℤ)+1)*(next : ℤ) := by positivity
      have hNextProdWord : ((j : ℤ)+1)*(next : ℤ) ≤ lim.word := by
        rw [← hNextEq',← abs_of_nonneg hNextNonneg]
        exact hNextAbs
      light_call hNextSpec using hNextEq',hNextAbs,hOrdWord,hWrote,Nat.cast_add with ret mem hRet
      obtain ⟨rfl,rfl⟩ := hRet
      refine ⟨rfl,weight,?_⟩
      simp [update_frame_setLocal,Nat.cast_add,next,ord,add_assoc]
      simpa only [Nat.add_assoc] using hWrote
    · exact fun _ _ h => h
    · rintro j σ hj _ ⟨temp,rfl⟩
      exact ⟨trivial,rfl⟩
  have hLoopTime : count*(stepTime+8)+6 = (H-a+1)*(2*exactQuotientTime bits+60)+6 := by
    simp only [stepTime,count,hStepTime]
  rw [hLoopTime] at hLoop
  refine Ends.pieceThen hLoop ?_ ?_
  · rintro σ ⟨temp,rfl⟩
    light_set (0 : ℤ)
    refine ⟨rfl,?_,?_⟩
    · intro j hj
      exact wrote_done (μ := μ) (dst := dst+a) (f := value) hj
    · intro j hj
      exact wrote_rest (μ := μ) (f := value) (show Outside (dst+a) count j from hj)
  · simp only [Expr.cost]
    omega

/-- Make a single LCM and reuse it for the entire order-indexed table. -/
def walshRedistributionWeightSetupBody (pLCM pWeights : ℕ) : Stmt :=
  .call pLCM [v 1,v 2,v 3,v 4] 6 ;;
  .call pWeights [v 0,v 1,v 6,v 3,v 4,v 5] 0

def walshRedistributionWeightSetupTime (a H V bits : ℕ) : ℕ :=
  walshLCMTime H V bits+walshRedistributionWeightsTime a H bits+20

theorem walshRedistributionWeightSetup_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hModWord : (8*V+16 : ℤ) ≤ lim.word)
    (hFree : fr+(Nat.log 2 (V+1)+2) ≤ lim.space)
    (hTable : Seg μ powers (powList 2 bits)) (hPowEnd : powers+bits ≤ fr)
    (hDst : dst+H+1 ≤ fr) (hApart : Apart (dst+a) (H-a+1) powers bits)
    (hBitLimit : H+2 ≤ bits) (hScaleLimit : Nat.lcmUpto H < 2^bits)
    (hVal : Nat.lcmUpto H ≤ V) (hH : H ≤ V)
    (hWord : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word) :
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (walshRedistributionWeightSetupTime a H V bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  have hHBits : H+1 ≤ 2^bits :=
    (Nat.lt_pow_self (n := H+1) (by decide : 1 < (2 : ℕ))).le.trans
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega))
  have hProduct : (H+1 : ℤ)*(2 : ℤ)^bits ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hHBits) (by positivity)).trans hWord
  have hLCM := walshLCM_meets (d := d+1) hl hg hm hq (by omega)
    hSpace hModWord hProduct hFree hTable hPowEnd hH hVal hScaleLimit
  apply Meets.of_body he
  unfold walshRedistributionWeightSetupBody walshRedistributionWeightSetupTime
  light_call hLCM with scale mem hScale
  obtain ⟨hScale,hKeep⟩ := hScale
  have hTable' : Seg mem powers (powList 2 bits) :=
    hTable.of_kept hKeep (by simpa only [length_powList] using hPowEnd)
  have hWeights := walshRedistributionWeights_meets (d := d+1) hw hq ha (by omega) hSpace
    hTable' (hPowEnd.trans (by omega)) (hDst.trans (by omega)) hApart hBitLimit hScaleLimit hWord
  refine Ends.callTo hWeights ?_ (by light_side [hScale]) (by omega) (by light_time)
  rintro ret out ⟨hRet,hData,hKeep'⟩
  exact ⟨hRet,hData,fun _ h => (hKeep' _ h.2).trans (hKeep _ h.1)⟩

def walshRedistributionWeightBits (H : ℕ) : ℕ := 10*H+3

/-- The order-indexed weight setup fits a cubic bound in the number of
private sites, including Euclidean common-multiple construction. -/
theorem walshRedistributionWeightSetupTime_poly (a H : ℕ) :
    walshRedistributionWeightSetupTime a H (2^(10*H)) (walshRedistributionWeightBits H) ≤
      2000*(H+1)^3 := by
  let V := 2^(10*H)
  have hLog : Nat.log 2 (V+1) ≤ 10*H+1 := by
    apply Nat.le_of_lt_succ
    have hpos : 0 < V+1 := Nat.zero_lt_succ _
    apply (Nat.log_lt_iff_lt_pow (by decide) hpos.ne').2
    change V+1 < 2^(10*H+2)
    rw [pow_add]
    change V+1 < V*4
    have h : 0 < V := by dsimp [V]; positivity
    omega
  have hGcd : walshGcdTime H V ≤ H*(430*H+176)+10 := by
    unfold walshGcdTime
    exact Nat.add_le_add_right (Nat.mul_le_mul_left H (by omega)) 10
  unfold walshRedistributionWeightSetupTime
  calc
    _ ≤ (H*(H*(430*H+176)+10+(290*H+95)+88)+20)+
        ((H+1)*(2*(290*H+95)+60)+20)+20 := by
      apply Nat.add_le_add_right
      apply Nat.add_le_add
      · unfold walshLCMTime
        apply Nat.add_le_add_right
        apply Nat.mul_le_mul_left
        have hq : exactQuotientTime (walshRedistributionWeightBits H) = 290*H+95 := by
          unfold exactQuotientTime walshRedistributionWeightBits
          ring
        rw [hq]
        exact Nat.add_le_add_right (Nat.add_le_add_right hGcd _) _
      · unfold walshRedistributionWeightsTime
        apply Nat.add_le_add_right
        have hq : exactQuotientTime (walshRedistributionWeightBits H) = 290*H+95 := by
          unfold exactQuotientTime walshRedistributionWeightBits
          ring
        rw [hq]
        exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by nlinarith

/-- For logarithmically many private sites, all table arithmetic fits
a polynomial word magnitude. -/
theorem walshRedistributionWeightSetup_word_le {n H : ℕ} (hn : 0 < n)
    (hH : H ≤ 6*(Nat.log 2 n+1)) :
    2^(2*walshRedistributionWeightBits H) ≤ (2*n)^126 := by
  have hbits : 2*walshRedistributionWeightBits H ≤ 126*walshDenseUnitDivBits n := by
    unfold walshRedistributionWeightBits walshDenseUnitDivBits
    omega
  calc
    _ ≤ 2^(126*walshDenseUnitDivBits n) := Nat.pow_le_pow_right (by decide) hbits
    _ = (2^walshDenseUnitDivBits n)^126 := by rw [Nat.mul_comm,pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (walshDenseUnitDivBits_pow hn).2 126

/-- Canonical power width and mod bound for the LCM-and-weight setup. -/
theorem walshRedistributionWeightSetup_canonical_exact_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := walshRedistributionWeightBits H
    let V := 2^(10*H)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    dst+H+1 ≤ fr → Apart (dst+a) (H-a+1) powers bits →
    (2 : ℤ)^(2*bits) ≤ lim.word →
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (walshRedistributionWeightSetupTime a H V bits)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  intro bits V hFree hTable hPowEnd hDst hApart hWord
  have hV : (1 : ℤ) ≤ V := by
    exact_mod_cast (Nat.one_le_pow _ _ (by decide) : 1 ≤ V)
  have hPow : (2 : ℤ)^bits = 8*(V : ℤ) := by
    simp only [bits,walshRedistributionWeightBits,pow_add,V,Nat.cast_pow,Nat.cast_ofNat]
    ring
  have hProduct : (2 : ℤ)^bits*(2 : ℤ)^bits ≤ lim.word := by
    simpa only [two_mul,pow_add] using hWord
  have hMod : (8*V+16 : ℤ) ≤ lim.word := by
    apply le_trans _ hProduct
    rw [hPow]
    nlinarith [mul_nonneg (sub_nonneg.mpr hV) (sub_nonneg.mpr hV)]
  have hVal : Nat.lcmUpto H ≤ V := walshRedistribution_lcm_le H
  have hH : H ≤ V := (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hLimit : Nat.lcmUpto H < 2^bits := hVal.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by dsimp [bits,walshRedistributionWeightBits]; omega))
  exact walshRedistributionWeightSetup_meets he hl hg hm hq hw ha hDepth hSpace hMod hFree
    hTable hPowEnd hDst hApart (by dsimp [bits,walshRedistributionWeightBits]; omega)
    hLimit hVal hH hProduct

theorem walshRedistributionWeightSetup_canonical_meets
    {lim : Limits} {P : Program}
    {d entry pLCM pWeights pGcd pMod pQuot a H fr powers dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (walshRedistributionWeightSetupBody pLCM pWeights))
    (hl : P[pLCM]? = some (walshLCMBody pGcd pQuot))
    (hg : P[pGcd]? = some (walshGcdBody pMod)) (hm : P[pMod]? = some emodBody)
    (hq : P[pQuot]? = some exactQuotientBody)
    (hw : P[pWeights]? = some (walshRedistributionWeightsBody pQuot))
    (ha : a ≤ H) (hDepth : d+2 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := walshRedistributionWeightBits H
    let V := 2^(10*H)
    fr+(Nat.log 2 (V+1)+2) ≤ lim.space →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    dst+H+1 ≤ fr → Apart (dst+a) (H-a+1) powers bits →
    (2 : ℤ)^(2*bits) ≤ lim.word →
    Meets lim P entry d [a,H,fr,powers,bits,dst] μ (2000*(H+1)^3)
      (fun ret out => ret = 0 ∧
        (∀ j < H-a+1, out (dst+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        KeptBut μ out fr (dst+a) (H-a+1)) := by
  intro bits V hFree hTable hPowEnd hDst hApart hWord
  exact (walshRedistributionWeightSetup_canonical_exact_meets he hl hg hm hq hw ha hDepth
    hSpace hFree hTable hPowEnd hDst hApart hWord).mono
    (walshRedistributionWeightSetupTime_poly a H) (fun _ _ h => h)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter APSP.PriceCertificate


/-- A materialized row is charged to a route incidence and job column.
Injectivity is on physical rows, so repeated coefficient addresses still
count separately. -/
theorem selectorScheduledRowCount_le {w total incidences columns : ℕ}
    (jobs : ℕ → SelectorTileScheduledJob w)
    (assign : SelectorScheduledRow (total := total) jobs → Fin incidences × Fin columns)
    (hAssign : Function.Injective assign) :
    (∑ j ∈ Finset.range total, (jobs j).b.count) ≤ incidences*columns := by
  have hc := Fintype.card_le_of_injective assign hAssign
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [SelectorScheduledRow, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range] using hc





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Filter APSP.PriceCertificate

/-- A squared logarithmic quotient-width cap can be paid from any positive
exponent allowance. This permits widths large enough for factorial scaling. -/
theorem selectorHighProductSquaredReadFuel_le (degree : ℕ) (C δ : ℝ)
    (_hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (rate : ℝ),
      bits ≤ degree*(Nat.log 2 n+1)^2 →
      (rows : ℝ) ≤ C*(n : ℝ)^rate →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(rate+δ) := by
  let D : ℝ := (2/Real.log 2)^2
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnsmall hn
  intro bits rows rate hbits hrows
  let L := Nat.log 2 n+1
  have hLone : 1 ≤ L^2 := Nat.succ_le_of_lt (by unfold L; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : (Real.log n)^2 ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le δ)] using hnsmall
  have hlogLevel := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num [L] at hlogLevel ⊢; exact hlogLevel
  have hl : (L : ℝ)^2 ≤ D*(n : ℝ)^δ := calc
    _ ≤ (2/Real.log 2*Real.log n)^2 := pow_le_pow_left₀ (by positivity) hL 2
    _ = D*(Real.log n)^2 := by unfold D; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsmall hD
  have hb : 16*bits+52 ≤ (16*degree+52)*L^2 := by
    have hbase : 52 ≤ 52*L^2 := by simpa using Nat.mul_le_mul_left 52 hLone
    change bits ≤ degree*L^2 at hbits
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  calc
    _ ≤ (16*(degree : ℝ)+52)*(L : ℝ)^2*rows := by exact_mod_cast Nat.mul_le_mul_right rows hb
    _ ≤ (16*(degree : ℝ)+52)*(D*(n : ℝ)^δ)*(C*(n : ℝ)^rate) := by gcongr
    _ = _ := by rw [Real.rpow_add hpos]; unfold D; ring

theorem selectorHighProductSquaredReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (bits rows : ℕ) (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      bits ≤ degree*(Nat.log 2 n+1)^2 →
      (rows : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (((16*bits+52)*rows : ℕ) : ℝ) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductSquaredReadFuel_le degree C (1/10^13) hC (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with n hbound hn
  intro bits rows phase localRate hphase hRate hbits hrows
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate' := savedHighSparseIncidenceExponent_le_read phase localRate (1/10^13) hphase hRate le_rfl
  exact (hbound bits rows _ hbits hrows).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hRate') (by positivity))

/-- Apply the squared-logarithmic bound to the actual heterogeneous
dispatch rows, including repetitions of a physical coefficient. -/
theorem selectorScheduledSquaredReadFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (w total incidences columns qBits : ℕ)
      (jobs : ℕ → SelectorTileScheduledJob w)
      (assign : SelectorScheduledRow (total := total) jobs → Fin incidences × Fin columns)
      (phase localRate : ℝ),
      Function.Injective assign →
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      (∀ j < total, (jobs j).d.bits ≤ qBits) →
      qBits ≤ degree*(Nat.log 2 n+1)^2 →
      ((incidences*columns : ℕ) : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (∑ j ∈ Finset.range total, (((16*(jobs j).d.bits+52)*(jobs j).b.count : ℕ) : ℝ)) ≤
        ((16*(degree : ℝ)+52)*C*(2/Real.log 2)^2)*(n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  filter_upwards [selectorHighProductSquaredReadFuel_saved degree C hC] with n hbudget
  intro w total incidences columns qBits jobs assign phase localRate
    hAssign hphase hRate hBits hqBits hcount
  have hCard := selectorScheduledRowCount_le jobs assign hAssign
  have hCount : ((∑ j ∈ Finset.range total, (jobs j).b.count : ℕ) : ℝ) ≤
      C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) :=
    (Nat.cast_le.mpr hCard).trans hcount
  have hSum : (∑ j ∈ Finset.range total, (16*(jobs j).d.bits+52)*(jobs j).b.count) ≤
      (16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hbit := hBits j (Finset.mem_range.mp hj)
    gcongr
  refine (show _ ≤ (((16*qBits+52)*(∑ j ∈ Finset.range total, (jobs j).b.count) : ℕ) : ℝ) by
    exact_mod_cast hSum).trans ?_
  exact hbudget qBits _ phase localRate hphase hRate hqBits hCount


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Classical in
/-- The intermediate descendants recover the high total at any common scale. -/
theorem alignedLabeledRedistribution_scaledSum {I : Type*} [Fintype I] [DecidableEq I]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ) :
    (∑ b : I → Option (Bool × Bool),
      ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card),
        if (ordinaryLeafSites b).card = a ∧ AlignedDescends b u then
          (( scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u
        else 0) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := alignedIntermediateDescendant_card u a
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcard
  rw [hcard]
  have hweight := Nat.div_mul_cancel (hDiv _ (Finset.mem_filter.mp hu).2
    (Finset.card_le_univ (ordinaryLeafSites u)))
  have hcast : ((ordinaryLeafSites u).card.choose a : ℤ) *
      ((scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) =
        (scale : ℤ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans hweight
  rw [← mul_assoc, hcast]

/-- Seed only terminal orders at or above the cutoff and apply the exact
integer redistribution weight before the coordinate passes. -/
def alignedScaledRedistributionSeed {I : Type*} [Fintype I]
    (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ) (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card
  if t ≤ d then ((scale / d.choose a : ℕ) : ℤ) * value word else 0

open Classical in
theorem alignedCappedScaledRedistribution_entry
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (j : Fin (∑ code, alignedMaskBlockSize sites cap code)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let base := (ranking.symm j).val
    (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get j =
      ∑ u ∈ Finset.univ.filter (fun u => AlignedDescends base u ∧ t ≤ (ordinaryLeafSites u).card),
        ((scale / (ordinaryLeafSites u).card.choose a : ℕ) : ℤ) * value u := by
  dsimp only
  rw [alignedCappedZetaTable_correct]
  unfold alignedScaledRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]

open Classical in
/-- Aggregating the concrete redistribution table at the target order
recovers the scaled high total. The cap hypothesis is needed
only for the bases that this query actually reads. -/
theorem alignedCappedScaledRedistribution_sum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)
    (∑ b : I → Option (Bool × Bool),
      if hb : (ordinaryLeafSites b).card = a then table.get (ranking ⟨b, hcaps b hb⟩) else 0) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedLabeledRedistribution_scaledSum scale a t hDiv value]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rename_i hb
    rw [alignedCappedScaledRedistribution_entry]
    simp only [Equiv.symm_apply_apply, hb, true_and]
    rw [← Finset.sum_filter, Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
  · rename_i hb
    simp [hb]

open Classical in
/-- The redistribution query needs exactly the target-order keys. Each key
supplies a resolved-site set and its labels to the concrete table lookup. -/
theorem alignedCappedScaledRedistribution_keySum
    {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card I → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hcaps : ∀ base, (ordinaryLeafSites base).card = a → AlignedBaseWithinCaps sites cap base) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let table := alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)
    (∑ key : AlignedHighBoxKey I a,
      let base := (alignedTargetOrderEquiv a).symm key
      table.get (ranking ⟨base.val, hcaps base.val base.property⟩)) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter (fun u => t ≤ (ordinaryLeafSites u).card), value u := by
  dsimp only
  rw [← alignedTargetOrder_sum a (fun base =>
    (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
        ⟨base.val, hcaps base.val base.property⟩))]
  have hs := alignedCappedScaledRedistribution_sum sites cap scale a t hDiv value hcaps
  dsimp only at hs
  rw [← hs]
  let f := fun b : I → Option (Bool × Bool) =>
    if hb : (ordinaryLeafSites b).card = a then
      (alignedCappedZetaTable sites cap (alignedScaledRedistributionSeed scale a t value)).get
        (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          ⟨b, hcaps b hb⟩)
    else 0
  calc
    _ = ∑ b : {b : I → Option (Bool × Bool) // (ordinaryLeafSites b).card = a}, f b.val := by
      apply Finset.sum_congr rfl
      intro b _
      simp [f, b.property]
    _ = ∑ b ∈ Finset.univ.filter (fun b => (ordinaryLeafSites b).card = a), f b :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ b, f b := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro b _ hb
      have hn : (ordinaryLeafSites b).card ≠ a := by simpa using hb
      simp [f, hn]

/-- Queries with the same scale and baseline order share this
seed on full words. Its threshold is measured in newly resolved sites. -/
def alignedSharedScaledRedistributionSeed {I : Type*} [Fintype I]
    (scale baseline a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (word : I → Option (Bool × Bool)) : ℤ :=
  let d := (ordinaryLeafSites word).card - baseline
  if t ≤ d then ((scale / d.choose a : ℕ) : ℤ) * value word else 0

theorem alignedSharedScaledRedistributionSeed_restrict {I : Type*} [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (u : {word // AlignedDescends query word}) :
    alignedSharedScaledRedistributionSeed scale
      (ordinaryLeafSites query).card a t value u.val =
    alignedScaledRedistributionSeed scale a t (fun localWord =>
      value ((alignedDescendantEquiv query).symm localWord).val) (alignedDescendantEquiv query u) := by
  unfold alignedSharedScaledRedistributionSeed alignedScaledRedistributionSeed
  simp only [alignedDescendantEquiv_order, Equiv.symm_apply_apply]

open Classical in
/-- An entry of the full-word transform agrees with the descendant sum on
the query's private coordinates. -/
theorem alignedSharedScaledRedistribution_descendant_sum {I : Type*}
    [Fintype I] [DecidableEq I]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ)
    (value : (I → Option (Bool × Bool)) → ℤ) (base : {word // AlignedDescends query word}) :
    (∑ u ∈ Finset.univ.filter (AlignedDescends base.val),
      alignedSharedScaledRedistributionSeed scale
        (ordinaryLeafSites query).card a t value u) =
    ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
      alignedScaledRedistributionSeed scale a t
        (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  let seed := alignedSharedScaledRedistributionSeed scale
    (ordinaryLeafSites query).card a t value
  let restricted := alignedScaledRedistributionSeed scale a t
    (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val)
  have hsub : Finset.univ.filter (AlignedDescends base.val) ⊆
      Finset.univ.filter (AlignedDescends query) := by
    intro u hu
    have hb := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i label hi =>
      hb i label (base.property i label hi)⟩
  change (∑ u ∈ Finset.univ.filter (AlignedDescends base.val), seed u) = _
  calc
    _ = ∑ u ∈ Finset.univ.filter (AlignedDescends query),
        if AlignedDescends base.val u then seed u else 0 := by
      rw [← Finset.sum_filter, Finset.filter_filter]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hu => ⟨(Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu⟩))).2, hu⟩, And.right⟩
    _ = ∑ u : {u // AlignedDescends query u},
        if AlignedDescends base.val u.val then seed u.val else 0 :=
      Finset.sum_subtype _ (by simp) _
    _ = ∑ u, if AlignedDescends (alignedDescendantEquiv query base) u then restricted u else 0 := by
      apply Fintype.sum_equiv (alignedDescendantEquiv query)
      intro u
      rw [← alignedDescendantEquiv_rel query base u]
      simp only [alignedSharedScaledRedistributionSeed_restrict query scale a t value u, seed, restricted]
    _ = _ := by rw [Finset.sum_filter]

open Classical in
theorem alignedSharedScaledRedistribution_table_entry {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ) (value : (I → Option (Bool × Bool)) → ℤ)
    (base : {word // AlignedDescends query word}) (hc : AlignedBaseWithinCaps sites cap base.val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed scale
      (ordinaryLeafSites query).card a t value
    (alignedCappedZetaTable sites cap seed).get (ranking ⟨base.val, hc⟩) =
      ∑ u ∈ Finset.univ.filter (AlignedDescends (alignedDescendantEquiv query base)),
        alignedScaledRedistributionSeed scale a t
          (fun localWord => value ((alignedDescendantEquiv query).symm localWord).val) u := by
  dsimp only
  rw [alignedCappedZetaTable_correct, Equiv.symm_apply_apply]
  exact alignedSharedScaledRedistribution_descendant_sum query scale a t value base

open Classical in
/-- A query reads the shared table at its compatible target-order bases.
The weights depend only on the common scale and baseline used to seed
the table. -/
theorem alignedSharedScaledRedistribution_keySum {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (scale a t : ℕ)
    (hDiv : ∀ d, t ≤ d → d ≤ Fintype.card (alignedBasePrivateSites query) → d.choose a ∣ scale)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let seed := alignedSharedScaledRedistributionSeed scale (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (scale : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val := by
  let J := ↥(alignedBasePrivateSites query)
  let localSites := fun _ : Unit => (Finset.univ : Finset J)
  let localCap := fun _ : Unit => Fintype.card J - a
  let localValue := fun word : J → Option (Bool × Bool) =>
    value ((alignedDescendantEquiv query).symm word).val
  have hlocal := alignedCappedScaledRedistribution_keySum localSites localCap scale a t hDiv localValue
    (fun b hb => alignedTargetOrder_withinGlobalCap b a hb)
  dsimp only at hlocal ⊢
  refine Eq.trans ?_ hlocal
  apply Finset.sum_congr rfl
  intro key _
  rw [alignedSharedScaledRedistribution_table_entry, alignedCappedScaledRedistribution_entry]
  simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  unfold alignedScaledRedistributionSeed
  rw [← Finset.sum_filter, Finset.filter_filter]
  rfl

open Classical in
/-- A query reads the shared table at its compatible target-order bases.
The LCM scale depends only on the private count and has linear bit size. -/
theorem alignedSharedRedistribution_lcmKeySum {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (query : I → Option (Bool × Bool)) (a t : ℕ) (hat : a ≤ t)
    (value : (I → Option (Bool × Bool)) → ℤ)
    (hc : ∀ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      AlignedBaseWithinCaps sites cap
        ((alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val).val) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let H := Fintype.card (alignedBasePrivateSites query)
    let seed := alignedSharedScaledRedistributionSeed (Nat.lcmUpto H) (ordinaryLeafSites query).card a t value
    let table := alignedCappedZetaTable sites cap seed
    (∑ key : AlignedHighBoxKey (alignedBasePrivateSites query) a,
      let base := (alignedDescendantEquiv query).symm ((alignedTargetOrderEquiv a).symm key).val
      table.get (ranking ⟨base.val, hc key⟩)) =
      (Nat.lcmUpto H : ℤ) *
        ∑ u ∈ Finset.univ.filter
          (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
            t ≤ (ordinaryLeafSites u).card), value ((alignedDescendantEquiv query).symm u).val :=
  alignedSharedScaledRedistribution_keySum sites cap query
    (Nat.lcmUpto (Fintype.card (alignedBasePrivateSites query))) a t
    (fun _ htd hd => walshRedistribution_choose_dvd_lcm (hat.trans htd) hd) value hc



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light.Compiler ThreeSumApsp.WordRam


end APSPResearch

end
