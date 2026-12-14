import Submission.M32
import Submission.M35
import Submission.M38
import Submission.M4
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- Read an ordered cyclic window on one ordinary half. -/
def selectorLowCyclicWindowIndex {k width : ℕ} (hWidth : width ≤ k)
    (start : Fin k) (j : Fin width) : Fin k :=
  start+⟨j.val,j.isLt.trans_le hWidth⟩

/-- Counting predicate hits in the actual cyclic address order. -/
def selectorLowCyclicWindowCount {k width : ℕ} (hWidth : width ≤ k)
    (rare : Fin k → Bool) (start : Fin k) : ℕ :=
  ∑ j : Fin width, if rare (selectorLowCyclicWindowIndex hWidth start j) then 1 else 0

/-- Every ordinary coordinate appears in exactly one window start for
each fixed window slot. This is the integer averaging identity. -/
theorem selectorLowCyclicWindowCounts_sum {k width : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool) :
    (∑ start : Fin k, selectorLowCyclicWindowCount hWidth rare start) =
      width*(∑ j : Fin k, if rare j then 1 else 0) := by
  unfold selectorLowCyclicWindowCount
  rw [Finset.sum_comm]
  have hEach (j : Fin width) :
      (∑ i : Fin k, if rare (selectorLowCyclicWindowIndex hWidth i j) then 1 else 0) =
        ∑ i : Fin k, if rare i then 1 else 0 := by
    let offset : Fin k := ⟨j.val,j.isLt.trans_le hWidth⟩
    exact Fintype.sum_equiv (Equiv.addRight offset) _ _ (fun _ => rfl)
  simp_rw [hEach]
  simp

/-- The exact floor of the average is a valid cap for some start.
This holds also at width zero. -/
theorem selectorLowCyclicWindow_exists {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) :
    ∃ start, selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k := by
  by_contra h
  push Not at h
  have hSum : k*(budget*width/k+1) ≤ ∑ start : Fin k, selectorLowCyclicWindowCount hWidth rare start := by
    calc
      _ = ∑ _start : Fin k, (budget*width/k+1) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun start _ => Nat.succ_le_of_lt (h start))
  rw [selectorLowCyclicWindowCounts_sum] at hSum
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hn : budget*width < (budget*width/k+1)*k :=
    (Nat.div_lt_iff_lt_mul hk).mp (Nat.lt_succ_self _)
  exact (not_lt_of_ge (hSum.trans (by simpa only [Nat.mul_comm] using Nat.mul_le_mul_left width hBudget)))
    (by simpa only [Nat.mul_comm] using hn)

/-- The unique canonical component is the least good start. -/
def selectorLowCyclicWindowOwner {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) : Fin k :=
  ((Finset.univ : Finset (Fin k)).filter fun start =>
    selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k).min'
      (by obtain ⟨start,h⟩ := selectorLowCyclicWindow_exists hWidth rare hBudget
          exact ⟨start,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

theorem selectorLowCyclicWindowOwner_spec {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (rare : Fin k → Bool)
    (hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget) :
    let owner := selectorLowCyclicWindowOwner hWidth rare hBudget
    selectorLowCyclicWindowCount hWidth rare owner ≤ budget*width/k ∧
      ∀ start < owner, budget*width/k < selectorLowCyclicWindowCount hWidth rare start := by
  intro owner
  let valid := (Finset.univ : Finset (Fin k)).filter fun start =>
    selectorLowCyclicWindowCount hWidth rare start ≤ budget*width/k
  have hNonempty : valid.Nonempty := by
    obtain ⟨start,h⟩ := selectorLowCyclicWindow_exists hWidth rare hBudget
    exact ⟨start,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  change selectorLowCyclicWindowCount hWidth rare (valid.min' hNonempty) ≤ budget*width/k ∧ _
  refine ⟨(Finset.mem_filter.mp (Finset.min'_mem valid hNonempty)).2,?_⟩
  intro start hStart
  apply lt_of_not_ge
  intro hCap
  exact (not_le_of_gt hStart) (Finset.min'_le valid start (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hCap⟩))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Polynomial

open Classical in
private theorem selectorLowRareSum_card {I J : Type*} [Fintype I] [Fintype J]
    (p : I → Prop) (q : J → Prop) [DecidablePred p] [DecidablePred q] :
    (Finset.univ.filter (Sum.elim p q)).card =
      (Finset.univ.filter p).card+(Finset.univ.filter q).card := by
  have h : Finset.univ.filter (Sum.elim p q) =
      (Finset.univ.filter p).disjSum (Finset.univ.filter q) := by
    ext i
    cases i <;> simp
  rw [h,Finset.card_disjSum]

open Classical in
/-- The channel consumes one unit of the normal rare budget at every
selected private normal position. The ordinary half therefore carries
at most the global cap minus the corresponding private channel count. -/
theorem selectorLowChannelRoot_normalRemaining {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) (normalCap : ℕ)
    (hNormal : ∀ w, raw w ≠ 0 → (alignedNormalRare w.1).card ≤ normalCap) :
    let used := ((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inr i else Sum.inl i) ∈ channel)).card
    let outerRare := ((Finset.univ : Finset (Fin k)).filter (fun j => outer (.inl j) = (3 : Fin 4))).card
    normalCap-used < outerRare → lowRunChannelRoot right raw channel outer = 0 := by
  intro used outerRare hOuter
  rw [lowRunChannelRoot_privateFactored]
  suffices hZero : (∑ normal : Fin M → Fin 4,
        C (raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer)) *
          ∏ i : Fin M,
            lowRunPrivateNormalWeight (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel))
              (normal i)) = 0 by rw [hZero,mul_zero]
  apply Finset.sum_eq_zero
  intro normal _
  let word := lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer
  by_cases hZero : raw word = 0
  · change C (raw word) * _ = 0
    rw [hZero,map_zero,zero_mul]
  by_cases hRequired : ∀ i : Fin M,
      (if right then Sum.inr i else Sum.inl i) ∈ channel → normal i = 3
  · have hUsed : used ≤ (Finset.univ.filter (fun i => normal i = 3)).card := by
      apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hRequired i (Finset.mem_filter.mp hi).2⟩
    have hCap := hNormal word hZero
    have hSplit : alignedNormalRare word.1 = Finset.univ.filter
        (Sum.elim (fun i => normal i = 3) (fun j => outer (.inl j) = (3 : Fin 4))) := by
      ext i
      unfold alignedNormalRare
      rw [Finset.mem_filter,Finset.mem_filter]
      cases i <;> rfl
    rw [hSplit,selectorLowRareSum_card] at hCap
    change normalCap-used < outerRare at hOuter
    dsimp [outerRare] at hOuter
    omega
  · push Not at hRequired
    obtain ⟨i,hUse,hLetter⟩ := hRequired
    have hFactor : lowRunPrivateNormalWeight
        (decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)) (normal i) = 0 := by
      simp [lowRunPrivateNormalWeight,alignedChannelNormal,alignedChannelForms,hUse,Ne.symm hLetter]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hFactor,mul_zero]

open Classical in
/-- The opposite private half is fixed by the chosen channel, so its
remaining budget is known without examining any normal summand. -/
theorem selectorLowChannelRoot_oppositeRemaining {M k : ℕ}
    (right : Bool) (raw : AlignedRawHalf M k → ℤ) (channel : Finset (LowRunSite M))
    (outer : LowRunOuterLetters k) (oppositeCap : ℕ)
    (hOpposite : ∀ w, raw w ≠ 0 → (alignedOppositeRare w.2).card ≤ oppositeCap) :
    let used := ((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∈ channel)).card
    let outerRare := ((Finset.univ : Finset (Fin k)).filter (fun j => outer (.inr j) = (2 : Fin 3))).card
    oppositeCap-used < outerRare → lowRunChannelRoot right raw channel outer = 0 := by
  intro used outerRare hOuter
  have hRaw (normal : Fin M → Fin 4) :
      raw (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer) = 0 := by
    by_contra hn
    have hCap := hOpposite _ hn
    have hSplit : alignedOppositeRare (lowRunJoinOuter (normal,lowRunPrivateOpposite right channel) outer).2 =
        Finset.univ.filter (Sum.elim (fun i => lowRunPrivateOpposite right channel i = 2)
          (fun j => outer (.inr j) = (2 : Fin 3))) := by
      ext i
      unfold alignedOppositeRare
      rw [Finset.mem_filter,Finset.mem_filter]
      cases i <;> rfl
    rw [hSplit,selectorLowRareSum_card] at hCap
    have hUsed : (Finset.univ.filter (fun i => lowRunPrivateOpposite right channel i = 2)).card = used := by
      dsimp [used]
      congr 1
      ext i
      by_cases h : (if right then Sum.inl i else Sum.inr i) ∈ channel <;>
        simp [lowRunPrivateOpposite,h]
    rw [hUsed] at hCap
    dsimp [outerRare] at hOuter
    omega
  rw [lowRunChannelRoot_privateFactored]
  simp [hRaw]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Select a single ordinary axis of the mixed normal/opposite word. -/
def selectorLowCyclicAxis {k : ℕ} (opposite : Bool) (i : Fin k) : Fin k ⊕ Fin k :=
  if opposite then .inr i else .inl i

theorem selectorLowCyclicAxis_injective {k : ℕ} (opposite : Bool) :
    Function.Injective (selectorLowCyclicAxis (k := k) opposite) := by
  cases opposite
  · exact Sum.inl_injective
  · exact Sum.inr_injective

private def selectorLowMixedCyclicEmbed {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) : Fin width ↪ (Fin k ⊕ Fin k) where
  toFun j := selectorLowCyclicAxis opposite (selectorLowCyclicWindowIndex hWidth start j)
  inj' := by
    intro i j h
    have hidx := selectorLowCyclicAxis_injective opposite h
    change start+(⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
      start+⟨j.val,j.isLt.trans_le hWidth⟩ at hidx
    have hv := congrArg Fin.val ((Equiv.addLeft start).injective
      (show (Equiv.addLeft start) (⟨i.val,i.isLt.trans_le hWidth⟩ : Fin k) =
        (Equiv.addLeft start) ⟨j.val,j.isLt.trans_le hWidth⟩ from hidx))
    exact Fin.ext hv

/-- The concrete mixed-window sites retain the order of the cyclic
start on the selected half. -/
def selectorLowMixedCyclicSites {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) : Finset (Fin k ⊕ Fin k) :=
  Finset.univ.map (selectorLowMixedCyclicEmbed hWidth opposite start)

/-- The finite selector's local rare count equals the cyclic scan's
count in raw address order. -/
theorem selectorLowMixedCyclicSites_count {k width : ℕ} [NeZero k] (hWidth : width ≤ k)
    (opposite : Bool) (start : Fin k) (word : LowRunOuterLetters k)
    (siteFintype : Fintype {i // i ∈ selectorLowMixedCyclicSites hWidth opposite start}) :
    let sites := selectorLowMixedCyclicSites hWidth opposite start
    letI := siteFintype
    let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
      (word (selectorLowCyclicAxis opposite i)))
    ((Finset.univ : Finset {i // i ∈ sites}).filter (fun i => lowWindowMixedRare i.val (word i.val))).card =
      selectorLowCyclicWindowCount hWidth rare start := by
  classical
  intro sites rare
  let e := selectorLowMixedCyclicEmbed hWidth opposite start
  let f : Fin width → ↥sites := fun j => ⟨e j, by
    change e j ∈ Finset.univ.map e
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
  have hBij : Function.Bijective f := by
    constructor
    · intro i j h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨i,hi⟩
      obtain ⟨j,_,h⟩ := Finset.mem_map.mp hi
      exact ⟨j,Subtype.ext h⟩
  trans ∑ i : {i // i ∈ sites}, if lowWindowMixedRare i.val (word i.val) then 1 else 0
  · exact (Finset.sum_boole (R := ℕ) _ _).symm
  unfold selectorLowCyclicWindowCount
  apply Fintype.sum_equiv (Equiv.ofBijective f hBij).symm
  intro i
  have he : f ((Equiv.ofBijective f hBij).symm i) = i :=
    (Equiv.ofBijective f hBij).apply_symm_apply i
  have hv := congrArg Subtype.val he
  change selectorLowCyclicAxis opposite
    (selectorLowCyclicWindowIndex hWidth start ((Equiv.ofBijective f hBij).symm i)) = i.val at hv
  simpa only [rare,decide_eq_true_eq] using
    (congrArg (fun x => if lowWindowMixedRare x (word x) then 1 else 0) hv).symm

/-- A source word with sufficient global support budget belongs to
the least good cyclic window, and contributes zero to other windows. -/
def selectorLowCyclicComponent {R : Type*} [Zero R] {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (opposite : Bool) (start : Fin k)
    (data : LowRunOuterLetters k → R) (word : LowRunOuterLetters k) : R :=
  let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
    (word (selectorLowCyclicAxis opposite i)))
  if h : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget then
    if selectorLowCyclicWindowOwner hWidth rare h = start then data word else 0
  else 0

/-- Reading each owned component at its actual floor-average radius
and summing the reads recovers the full mixed outer contraction. -/
theorem selectorLowCyclicComponents_read {R : Type*} [CommRing R]
    {k width budget : ℕ} [NeZero k]
    (hWidth : width ≤ k) (opposite : Bool) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (data : LowRunOuterLetters k → R)
    (hData : ∀ word : LowRunOuterLetters k, budget <
      (∑ j : Fin k, if lowWindowMixedRare (selectorLowCyclicAxis opposite j)
        (word (selectorLowCyclicAxis opposite j)) then 1 else 0) → data word = 0) :
    (∑ start : Fin k, lowWindowRestrictedMixedRead
      (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (budget*width/k)
      labels (selectorLowCyclicComponent (budget := budget) hWidth opposite start data)) =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*data word := by
  classical
  have hLocal (start : Fin k) :
      lowWindowRestrictedMixedRead
        (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (budget*width/k)
        labels (selectorLowCyclicComponent (budget := budget) hWidth opposite start data) =
      ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*
        selectorLowCyclicComponent (budget := budget) hWidth opposite start data word := by
    apply lowWindowRestrictedMixed_correct
    intro inside hCount outside
    let pred := fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start
    let word : LowRunOuterLetters k := (lowWindowSplit pred).symm (inside,outside)
    let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
      (word (selectorLowCyclicAxis opposite i)))
    have hInside (i : Subtype pred) : word i.val = inside i :=
      congrFun (congrArg Prod.fst ((lowWindowSplit pred).apply_symm_apply (inside,outside))) i
    simp_rw [← hInside] at hCount
    rw [selectorLowMixedCyclicSites_count hWidth opposite start word
      (Subtype.fintype fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start)] at hCount
    change budget*width/k < selectorLowCyclicWindowCount hWidth rare start at hCount
    change selectorLowCyclicComponent (budget := budget) hWidth opposite start data word = 0
    unfold selectorLowCyclicComponent
    dsimp only
    split
    · rename_i hBudget
      split
      · rename_i hOwner
        have hGood := (selectorLowCyclicWindowOwner_spec hWidth rare hBudget).1
        rw [hOwner] at hGood
        exact (not_le_of_gt hCount hGood).elim
      · rfl
    · rfl
  simp_rw [hLocal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro word _
  rw [← Finset.mul_sum]
  congr 1
  let rare := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opposite i)
    (word (selectorLowCyclicAxis opposite i)))
  by_cases hBudget : (∑ j : Fin k, if rare j then 1 else 0) ≤ budget
  · unfold selectorLowCyclicComponent
    dsimp only
    simp only [show (∑ j : Fin k, if decide (lowWindowMixedRare (selectorLowCyclicAxis opposite j)
      (word (selectorLowCyclicAxis opposite j))) then 1 else 0) = (∑ j : Fin k, if rare j then 1 else 0) from rfl,
      dif_pos hBudget]
    change (∑ start : Fin k, if selectorLowCyclicWindowOwner hWidth rare hBudget = start
      then data word else 0) = data word
    rw [Finset.sum_eq_single (selectorLowCyclicWindowOwner hWidth rare hBudget)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · unfold selectorLowCyclicComponent
    dsimp only
    simp only [show (∑ j : Fin k, if decide (lowWindowMixedRare (selectorLowCyclicAxis opposite j)
      (word (selectorLowCyclicAxis opposite j))) then 1 else 0) = (∑ j : Fin k, if rare j then 1 else 0) from rfl,
      dif_neg hBudget,Finset.sum_const_zero]
    symm
    apply hData
    simpa only [rare, decide_eq_true_eq] using lt_of_not_ge hBudget

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators
open Polynomial

/-- Number of private rare channel letters spent on the chosen axis. -/
def selectorLowChannelAxisUsed {M : ℕ} (right opposite : Bool)
    (channel : Finset (LowRunSite M)) : ℕ :=
  ((Finset.univ : Finset (Fin M)).filter (fun i =>
    selectorLowCyclicAxis (right != opposite) i ∈ channel)).card

/-- Select the larger channel count, keeping the normal axis on ties. -/
def selectorLowCyclicChannelAxis {M : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) : Bool :=
  decide (selectorLowChannelAxisUsed right false channel < selectorLowChannelAxisUsed right true channel)

theorem selectorLowCyclicChannelAxis_used {M : ℕ} (right : Bool)
    (channel : Finset (LowRunSite M)) :
    selectorLowChannelAxisUsed right (selectorLowCyclicChannelAxis right channel) channel =
      max (selectorLowChannelAxisUsed right false channel)
        (selectorLowChannelAxisUsed right true channel) := by
  unfold selectorLowCyclicChannelAxis
  by_cases h : selectorLowChannelAxisUsed right false channel <
    selectorLowChannelAxisUsed right true channel
  · simp [h,max_eq_right h.le]
  · simp [h,max_eq_left (le_of_not_gt h)]

/-- For the actual cropped channel root, subtract the private channel
count and partition the ordinary word by its first valid window. The
sum of the local restricted reads recovers the entire signed channel
contraction. This implements the exact low window decomposition at
the chosen integer width and uniform global rare cap. -/
theorem selectorLowCyclicCroppedChannel_read {M k width : ℕ} [NeZero k]
    (hWidth : width ≤ k) (right : Bool) (cap : ℕ)
    (operand : WalshOperandWords (M+k) → ℤ)
    (normalPosition oppositePosition : Fin M ⊕ Fin k ≃ Fin (M+k))
    (channel : Finset (LowRunSite M)) (labels : Fin k ⊕ Fin k → Bool × Bool) :
    let raw : AlignedRawHalf M k → ℤ := fun w =>
      highWalshCrop cap cap operand (w.1 ∘ normalPosition.symm,w.2 ∘ oppositePosition.symm)
    let data := lowRunChannelRoot right raw channel
    let opposite := selectorLowCyclicChannelAxis right channel
    let remaining := cap-selectorLowChannelAxisUsed right opposite channel
    (∑ start : Fin k, lowWindowRestrictedMixedRead
      (fun i => i ∈ selectorLowMixedCyclicSites hWidth opposite start) (remaining*width/k)
      labels (selectorLowCyclicComponent (budget := remaining) hWidth opposite start data)) =
    ∑ word, (∏ i, lowWindowMixedWeight labels i (word i))*data word := by
  intro raw data opposite remaining
  apply selectorLowCyclicComponents_read
  intro word hCount
  have hCrop (w : AlignedRawHalf M k) (hw : raw w ≠ 0) :
      (alignedNormalRare w.1).card ≤ cap ∧ (alignedOppositeRare w.2).card ≤ cap := by
    dsimp only [raw,highWalshCrop] at hw
    rw [walshRare_normal_card,walshRare_opposite_card] at hw
    split at hw
    · assumption
    · exact (hw rfl).elim
  change cap-selectorLowChannelAxisUsed right opposite channel < _ at hCount
  by_cases hAxis : opposite = true
  · apply selectorLowChannelRoot_oppositeRemaining right raw channel word cap (fun w hw => (hCrop w hw).2)
    rw [Finset.sum_boole] at hCount
    rw [hAxis] at hCount
    cases right <;> simp [selectorLowChannelAxisUsed,selectorLowCyclicAxis,lowWindowMixedRare] at hCount ⊢ <;>
      convert hCount using 2 <;> congr 1
  · have hFalse : opposite = false := by simpa using hAxis
    apply selectorLowChannelRoot_normalRemaining right raw channel word cap (fun w hw => (hCrop w hw).1)
    rw [Finset.sum_boole] at hCount
    rw [hFalse] at hCount
    cases right <;> simp [selectorLowChannelAxisUsed,selectorLowCyclicAxis,lowWindowMixedRare] at hCount ⊢ <;>
      convert hCount using 2 <;> congr 1

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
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

/-- Publish one cyclic owner ordinal per packed raw source word. Axis
width and cap are shared by a channel. The sentinel len rejects a raw
word that has no admissible component. -/
def selectorLowCyclicOwnerTableBody (pOwner : ℕ) : Stmt :=
  .for 7 (v 2)
    (.call pOwner [v 0 +' v 3 *' v 7,v 3,v 4,v 5,v 6] 8 ;;
      .store (v 1 +' v 7) (v 8)) ;;
  .set 0 (k 0)

def selectorLowCyclicOwnerTableTime (rows len width : ℕ) : ℕ :=
  rows*(selectorLowCyclicFirstTime len width+80)+30




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Compute the owner of each original source row, then materialize the
stable directory of cyclic components. The last bucket is the sentinel
len. A caller with supported rows can omit its empty slice. -/
def selectorLowCyclicOwnerBucketsBody (pOwners pBuckets : ℕ) : Stmt :=
  .call pOwners [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pBuckets [v 2,v 7,v 8,v 1,v 3 +' k 1,v 9] 0

def selectorLowCyclicOwnerBucketsTime (rows len width : ℕ) : ℕ :=
  selectorLowCyclicOwnerTableTime rows len width+13*rows+countSortTime rows (len+1)+115




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Materialize the signed payload belonging to each original source ID
in its sorted component position. Only the destination payload span is
written, so the owner directory and raw source rows remain reusable. -/
def selectorLowCyclicOwnerPayloadBody : Stmt :=
  .for 4 (v 0) (.store (v 3 +' v 4) (M (v 2 +' M (v 1 +' v 4)))) ;;
  .set 0 (k 0)

def selectorLowCyclicOwnerPayloadTime (rows : ℕ) : ℕ := 34*rows+20


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp
open scoped BigOperators

/-- Run the owner scan and stable sort, then materialize signed raw
coefficients in the resulting component order. -/
def selectorLowCyclicGroupedSourceBody (pPartition pPayload : ℕ) : Stmt :=
  .call pPartition [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 12 ;;
  .call pPayload [v 2,v 8,v 10,v 11] 0

def selectorLowCyclicGroupedSourceTime (rows len width : ℕ) : ℕ :=
  selectorLowCyclicOwnerBucketsTime rows len width+selectorLowCyclicOwnerPayloadTime rows+105



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Scatter a signed slice back to the original dense coefficient
addresses. The source IDs are unique even if the source words repeat. -/
def selectorLowCyclicComponentScatterBody : Stmt :=
  .for 4 (v 0) (
    .store (v 3 +' M (v 1 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowCyclicComponentScatterTime (count : ℕ) : ℕ := 39*count+20


/-- Initialize one reusable dense input bank from a protected signed
slice. This restores the existing source-order encoder layout. -/
def selectorLowCyclicComponentBankBody (pFill pScatter : ℕ) : Stmt :=
  .call pFill [v 3,v 4,k 0] 5 ;;
  .call pScatter [v 0,v 1,v 2,v 3] 0

def selectorLowCyclicComponentBankTime (rows count : ℕ) : ℕ :=
  fillTime rows+selectorLowCyclicComponentScatterTime count+65


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Use the stored component boundaries as the actual bank preparation
arguments. Neither the slice length nor its position is preloaded. -/
def selectorLowCyclicComponentDirectoryBody (pBank : ℕ) : Stmt :=
  .set 6 (M (v 0 +' v 1)) ;;
  .set 7 (M (v 0 +' v 1 +' k 1)) ;;
  .call pBank [v 7 -' v 6,v 2 +' v 6,v 3 +' v 6,v 4,v 5] 0

def selectorLowCyclicComponentDirectoryTime (rows count : ℕ) : ℕ :=
  selectorLowCyclicComponentBankTime rows count+85


end APSPResearch

end
