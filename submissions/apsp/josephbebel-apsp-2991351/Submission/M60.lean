import Submission.M32
import Submission.M35
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M59
import Submission.M61
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Scatter two complete radix streams using their authenticated logical-to-physical
locator tables. The shared context contains the two source bases, followed by
the two locator bases and then the two output bases. -/
def selectorLowCartesianRawScatterJob : Stmt :=
  .set 2 (M (v 0) +' v 1) ;;
  .set 3 (M (v 0 +' k 1) +' v 1) ;;
  .set 4 (M (v 0 +' k 2) +' v 1) ;;
  .set 5 (M (v 0 +' k 3) +' v 1) ;;
  .set 6 (M (v 0 +' k 4) +' M (v 4)) ;;
  .set 7 (M (v 0 +' k 5) +' M (v 5)) ;;
  .store (v 6) (M (v 2)) ;;
  .store (v 7) (M (v 3)) ;;
  .set 0 (k 0)

def selectorLowCartesianRawScatterJobTime : ℕ := 100




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Unpack both complete logical words, then scatter to their respective
physical locator orders. The two ranks are value arguments. -/
def selectorLowCartesianUnpackScatterBody (pUnpack pScatter : ℕ) : Stmt :=
  .call pUnpack [v 0,k 4,v 2,v 3,v 4,v 5,v 7] 9 ;;
  .call pUnpack [v 1,k 3,v 2,v 3,v 4,v 6,v 7] 9 ;;
  .call pScatter [v 7,v 8] 0 ;;
  .set 0 (k 0)

def selectorLowCartesianUnpackScatterTime (n rankBits bits : ℕ) : ℕ :=
  2*selectorLowRadixUnpackTime n rankBits bits+
    walshRawSelectorSweepTime n selectorLowCartesianRawScatterJobTime+100



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode a packed selector word into the bit cells used by the raw word
scatter. The high-to-low scan reuses the verified single-bit remainder step. -/
def walshPackedSelectorBitsBody : Stmt :=
  .for 6 (v 3)
    (.set 4 (v 3 -' k 1 -' v 6) ;;
      .set 7 (M (v 1 +' v 4)) ;;
      .set 5 (k 0) ;;
      walshMiddleXorDropBody 0 ;;
      .store (v 2 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def walshPackedSelectorBitsTime (bits : ℕ) : ℕ := 75*bits+20

private theorem walshSelectorPrefix_succ {bits : ℕ} (w : Fin bits → Bool) (j : Fin bits) :
    (walshFrequencyPrefix w (j.val+1) : ℤ) =
      (walshFrequencyPrefix w j.val : ℤ) + if w j then (2 : ℤ)^j.val else 0 := by
  have hh : walshFrequencyPrefix w (j.val+1) =
      walshFrequencyPrefix w j.val + if w j then 2^j.val else 0 := by
    unfold walshFrequencyPrefix
    rw [Finset.sum_range_succ, dif_pos j.isLt]
  rw [hh]
  cases w j <;> simp

theorem walshPackedSelectorBits_meets
    {lim : Limits} {P : Program} {d entry powers dst bits : ℕ} {μ : ℕ → ℤ}
    (w : Fin bits → Bool)
    (he : P[entry]? = some walshPackedSelectorBitsBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hDst : dst+bits ≤ lim.space)
    (hApart : Apart powers bits dst bits)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits w).val,powers,dst,bits] μ
      (walshPackedSelectorBitsTime bits) (fun ret out =>
        ret = 0 ∧ (∀ i : Fin bits, out (dst+i.val) = walshLocatorBitWord (w i)) ∧
        SameOutside μ out dst bits) := by
  apply Meets.of_body he
  let state (j : ℕ) (ix flag weight : ℤ) (mem : ℕ → ℤ) := State.mk
    (frame [walshFrequencyPrefix w (bits-j),powers,dst,bits,ix,flag,j,weight]) mem
  let Inv := fun j σ => ∃ ix flag weight mem, σ = state j ix flag weight mem ∧
    (∀ i : Fin bits, bits-j ≤ i.val → mem (dst+i.val) = walshLocatorBitWord (w i)) ∧
    SameOutside μ mem dst bits
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hLimit (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj :
      ((2^j : ℕ) : ℤ) ≤ ((2^bits : ℕ) : ℤ)).trans hBound
  have hPre (j : ℕ) (hj : j ≤ bits) :
      (walshFrequencyPrefix w j : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshFrequencyPrefix_lt w j).le : _ ≤ ((2^j : ℕ) : ℤ)).trans (hLimit j hj)
  unfold walshPackedSelectorBitsBody walshPackedSelectorBitsTime
  refine Ends.next (75*bits+10) (Ends.for Inv bits 65 ?_ ?_ ?_ ?_ hBits ?_) ?_
  · refine ⟨0,0,0,μ,?_,?_,fun _ _ => rfl⟩
    · simp [state,update_frame_setLocal,setLocal,walshFrequencyPrefix_full]
      exact (frame_append_zeros [↑↑((walshWordIndex bits) w),↑powers,↑dst,↑bits,0,0,0] 1).symm
    · intro i hi
      have := i.isLt
      omega
  · rintro i σ hi _ ⟨ix,flag,weight,mem,rfl,hDone,hFrame⟩
    let j : Fin bits := ⟨bits-1-i, by omega⟩
    have hlen : bits-i = j.val+1 := by dsimp [j]; omega
    have hnext : bits-(i+1) = j.val := by dsimp [j]; omega
    let pw := (2 : ℕ)^j.val
    have hCell : mem (powers+j.val) = (pw : ℤ) := by
      rw [hFrame _ (by have := j.isLt; unfold Outside; unfold Apart at hApart; omega)]
      exact hPowers _ j.isLt
    have hjZ : ((bits : ℤ)-1-i) = (j.val : ℤ) := by dsimp [j]; omega
    have hCellZ : mem ((powers : ℤ)+(j.val : ℤ)).toNat = (pw : ℤ) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hCell
    have hPower : (pw : ℤ) ≤ lim.word := hLimit _ j.isLt.le
    have hj := j.isLt
    have hPow0 : 0 ≤ (pw : ℤ) := by positivity
    light_set (j.val : ℤ) using state,hjZ
    light_set (pw : ℤ) using state,hCellZ,hCell
    light_set 0 using state
    have hPrefix : (walshFrequencyPrefix w (bits-i) : ℤ) =
        walshFrequencyPrefix w j.val + if w j then (pw : ℤ) else 0 := by
      rw [hlen,walshSelectorPrefix_succ w j]
      norm_cast
    let loc := frame [walshFrequencyPrefix w (bits-i),powers,dst,bits,(j.val : ℤ),0,i,(pw : ℤ)]
    change Ends _ _ _ _ ⟨loc,mem⟩ _ _
    have huFit := hPre (bits-i) (Nat.sub_le _ _)
    have hDrop := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 0)
      (loc := loc) (μ := mem) (walshFrequencyPrefix w j.val) pw (w j) false
      (by decide) (by decide) (by simpa [loc] using hPrefix) rfl rfl
      (walshFrequencyPrefix_lt w j.val) hPower
      (by simpa [loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using huFit) hOne
    refine Ends.pieceThen hDrop ?_ (by light_time)
    rintro _ rfl
    let loc' := Function.update (Function.update loc 0 (walshFrequencyPrefix w j.val : ℤ)) 5
      (walshLocatorBitWord (false ^^ w j))
    have hVal : 0 ≤ walshLocatorBitWord (w j) ∧ walshLocatorBitWord (w j) ≤ lim.word := by
      cases w j <;> simp [walshLocatorBitWord] <;> omega
    change Ends _ _ _ (Stmt.store (v 2 +' v 4) (v 5)) ⟨loc',mem⟩ _ _
    have hDstVal : Expr.val ⟨loc',mem⟩ (v 2 +' v 4) = ((dst+j.val : ℕ) : ℤ) := by
      simp [loc',loc,Expr.val,Nat.cast_add]
    have hBitVal : Expr.val ⟨loc',mem⟩ (v 5) = walshLocatorBitWord (w j) := by
      simp [loc',loc,Expr.val]
    refine Ends.storeLast ?_ (by light_side [loc',loc,Nat.cast_add]) (by light_time)
    rw [hDstVal, Int.toNat_natCast, hBitVal]
    refine ⟨rfl, (j.val : ℤ), walshLocatorBitWord (w j), (pw : ℤ),Function.update mem (dst+j.val) (walshLocatorBitWord (w j)),?_,?_,?_⟩
    · simp [state,loc',loc,update_frame_setLocal,hnext,Nat.cast_add]
    · intro q hq
      by_cases hEq : q = j
      · subst q
        simp
      · have hNe := Fin.val_ne_of_ne hEq
        rw [Function.update_of_ne (by omega)]
        exact hDone q (by omega)
    · intro z hz
      unfold Outside at hz
      rw [Function.update_of_ne (by omega)]
      exact hFrame z hz
  · rintro _ _ ⟨ix,flag,weight,mem,rfl,hDone,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,fun i => hDone i (by omega),hFrame⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨ix,flag,weight,mem,rfl,_,_⟩
    light_side [state]
  · light_time
  · light_time

/-- The locator positions are exactly the selected indices in decreasing
physical order, as produced by a high-to-low mask scan. -/
theorem walshRawLocator_inner_list {M k : ℕ} (Q : WalshBandBlock M k) (i : Fin M) :
    binaryLocatorIndex M k Q (.inl i) =
      (retainedIndices Q.val).get ⟨i.val, by
        rw [retainedIndices_length, Q.property]
        exact i.isLt⟩ := by
  rfl

/-- The suffix addresses use the decreasing scan of the complementary
positions of the same mask. -/
theorem walshRawLocator_suffix_list {M k : ℕ} (Q : WalshBandBlock M k) (i : Fin k) :
    binaryLocatorIndex M k Q (.inr i) =
      (retainedIndices Q.valᶜ).get ⟨i.val, by
        rw [retainedIndices_length]
        have h : Q.valᶜ.card = k := by simp [Finset.card_compl,Q.property]
        rw [h]
        exact i.isLt⟩ := by
  rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Read the decoded mask in descending position order and append each
position to exactly one of the selected and complementary lists. -/
def walshMaskLocatorListsBody : Stmt :=
  .for 6 (v 3)
    (.set 7 (v 3 -' k 1 -' v 6) ;;
      .ite (M (v 0 +' v 7) =' k 1)
        (.store (v 1 +' v 4) (v 7) ;; .set 4 (v 4 +' k 1))
        (.store (v 2 +' v 5) (v 7) ;; .set 5 (v 5 +' k 1))) ;;
  .set 0 (k 0)

def walshMaskLocatorListsTime (n : ℕ) : ℕ := 75*n+20

private def maskLocatorPrefix {n : ℕ} (s : Finset (Fin n)) (i : ℕ) : List (Fin n) :=
  (((List.finRange n).reverse).take i).filter fun j => decide (j ∈ s)

private theorem maskLocatorPrefix_append {n : ℕ} (s : Finset (Fin n)) {i : ℕ} (hi : i < n) :
    maskLocatorPrefix s (i+1) =
      maskLocatorPrefix s i ++ (if ⟨n-1-i,by omega⟩ ∈ s then [⟨n-1-i,by omega⟩] else []) := by
  have hh : i < ((List.finRange n).reverse).length := by simpa using hi
  unfold maskLocatorPrefix
  rw [List.take_succ_eq_append_getElem hh,List.filter_append]
  have hj : (List.finRange n).reverse[i] = ⟨n-1-i,by omega⟩ := by
    apply Fin.ext
    simp [List.getElem_reverse]
  rw [hj]
  by_cases h : (⟨n-1-i,by omega⟩ : Fin n) ∈ s <;> simp [h]

private theorem maskLocatorPrefix_full {n : ℕ} (s : Finset (Fin n)) :
    maskLocatorPrefix s n = retainedIndices s := by
  unfold maskLocatorPrefix retainedIndices
  rw [List.take_of_length_le (by simp), List.filter_reverse]

private theorem maskLocatorPrefix_len {n : ℕ} (s : Finset (Fin n)) {i : ℕ} (_hi : i ≤ n) :
    (maskLocatorPrefix s i).length ≤ s.card := by
  have hSub : (maskLocatorPrefix s i).Sublist (maskLocatorPrefix s n) := by
    apply List.Sublist.filter
    have hTake : (List.finRange n).reverse.take n = (List.finRange n).reverse :=
      List.take_of_length_le (by simp)
    rw [hTake]
    exact List.take_sublist _ _
  rw [maskLocatorPrefix_full] at hSub
  simpa [retainedIndices_length] using hSub.length_le

private theorem walshLocatorSeg_snoc {mem : ℕ → ℤ} {addr : ℕ} {xs : List ℤ}
    (h : Seg mem addr xs) (x : ℤ) :
    Seg (Function.update mem (addr+xs.length) x) addr (xs++[x]) := by
  intro j hj
  by_cases hOld : j < xs.length
  · rw [Function.update_of_ne (by omega)]
    simpa [List.getD_eq_getElem?_getD,hOld,
      List.getElem?_append_left hOld] using h j hOld
  · have hEq : j = xs.length := by simp at hj; omega
    subst j
    simp

private theorem walshLocatorSeg_update {mem : ℕ → ℤ} {addr dst : ℕ} {xs : List ℤ}
    (h : Seg mem addr xs) (hOut : Outside addr xs.length dst) (x : ℤ) :
    Seg (Function.update mem dst x) addr xs := by
  intro j hj
  unfold Outside at hOut
  rw [Function.update_of_ne (by omega)]
  exact h j hj

theorem walshMaskLocatorLists_meets
    {lim : Limits} {P : Program} {d entry bits chosen excluded n : ℕ} {μ : ℕ → ℤ}
    (s : Finset (Fin n))
    (he : P[entry]? = some walshMaskLocatorListsBody)
    (hBits : bits+n ≤ lim.space) (hChosen : chosen+s.card ≤ lim.space)
    (hExcluded : excluded+sᶜ.card ≤ lim.space)
    (hSep : Apart chosen s.card excluded sᶜ.card)
    (hBitChosen : Apart bits n chosen s.card)
    (hBitExcluded : Apart bits n excluded sᶜ.card)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInput : ∀ j : Fin n, μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ s))) :
    Meets lim P entry d [bits,chosen,excluded,n,0,0] μ (walshMaskLocatorListsTime n)
      (fun ret out => ret = 0 ∧
        Seg out chosen ((retainedIndices s).map fun j => (j.val : ℤ)) ∧
        Seg out excluded ((retainedIndices sᶜ).map fun j => (j.val : ℤ)) ∧
        ∀ z, Outside chosen s.card z → Outside excluded sᶜ.card z → out z = μ z) := by
  let a := fun i => (maskLocatorPrefix s i).map fun j => (j.val : ℤ)
  let b := fun i => (maskLocatorPrefix sᶜ i).map fun j => (j.val : ℤ)
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame [bits,chosen,excluded,n,(a i).length,
      (b i).length,i,scratch],mem⟩ ∧ Seg mem chosen (a i) ∧ Seg mem excluded (b i) ∧
      ∀ z, Outside chosen s.card z → Outside excluded sᶜ.card z → mem z = μ z
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold walshMaskLocatorListsBody walshMaskLocatorListsTime
  refine Ends.next (75*n+10) (Ends.for Inv n 65 ?_ ?_ ?_ ?_ hN ?_) ?_
  · refine ⟨0,μ,?_,?_,?_,fun _ _ _ => rfl⟩
    · simp [a,b,maskLocatorPrefix,update_frame_setLocal,setLocal]
      exact (frame_append_zeros [↑bits,↑chosen,↑excluded,↑n,0,0,0] 1).symm
    · simp [a,maskLocatorPrefix,Seg.nil]
    · simp [b,maskLocatorPrefix,Seg.nil]
  · rintro i σ hi _ ⟨scratch,mem,rfl,ha,hb,hFrame⟩
    let j : Fin n := ⟨n-1-i,by omega⟩
    have hj := j.isLt
    have hjZ : (n : ℤ)-1-i = (j.val : ℤ) := by dsimp [j]; omega
    have hInput' : mem (bits+j.val) = walshLocatorBitWord (decide (j ∈ s)) := by
      rw [hFrame _ (by unfold Outside; unfold Apart at hBitChosen; omega)
        (by unfold Outside; unfold Apart at hBitExcluded; omega)]
      exact hInput j
    have hInputZ : mem ((bits : ℤ)+(j.val : ℤ)).toNat =
        walshLocatorBitWord (decide (j ∈ s)) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
      exact hInput'
    have haLen : (a i).length ≤ s.card := by
      simpa [a] using maskLocatorPrefix_len s hi.le
    have hbLen : (b i).length ≤ sᶜ.card := by
      simpa [b] using maskLocatorPrefix_len sᶜ hi.le
    have haNext : (a (i+1)).length ≤ s.card := by
      simpa [a] using maskLocatorPrefix_len s (show i+1 ≤ n by omega)
    have hbNext : (b (i+1)).length ≤ sᶜ.card := by
      simpa [b] using maskLocatorPrefix_len sᶜ (show i+1 ≤ n by omega)
    have hFlag : 0 ≤ walshLocatorBitWord (decide (j ∈ s)) ∧
        walshLocatorBitWord (decide (j ∈ s)) ≤ lim.word := by
      by_cases h : j ∈ s <;> simp [walshLocatorBitWord,h,hOne]; omega
    light_set (j.val : ℤ) using hjZ
    refine Ends.iteLast ?_ ?_ (by light_side [hInputZ,hInput']) (by light_time)
    · intro hc
      have hm : j ∈ s := by
        by_contra hn
        have hz : walshLocatorBitWord (decide (j ∈ s)) = 0 := by simp [hn,walshLocatorBitWord]
        simp [Cond.Holds,Expr.val,frame,setLocal,hInput',hz] at hc
      have hA : a (i+1) = a i ++ [(j.val : ℤ)] := by
        simp [a,maskLocatorPrefix_append s hi,j,hm]
      have hB : b (i+1) = b i := by
        simp [b,maskLocatorPrefix_append sᶜ hi,j,hm]
      have hLen : (a (i+1)).length = (a i).length+1 := by simp [hA]
      light_store (chosen+(a i).length) (j.val : ℤ) using Nat.cast_add
      refine Ends.setTo (((a i).length+1 : ℕ) : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      refine ⟨rfl,(j.val : ℤ),Function.update mem (chosen+(a i).length) (j.val : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,hLen,hB,Nat.cast_add]
      · rw [hA]
        exact walshLocatorSeg_snoc ha _
      · rw [hB]
        exact walshLocatorSeg_update hb (by unfold Outside; unfold Apart at hSep; omega) _
      · intro z hz hz'
        rw [Function.update_of_ne (by unfold Outside at hz; omega)]
        exact hFrame z hz hz'
    · intro hc
      have hm : j ∉ s := by
        intro hh
        have hz : walshLocatorBitWord (decide (j ∈ s)) = 1 := by simp [hh,walshLocatorBitWord]
        simp [Cond.Holds,Expr.val,frame,setLocal,hInput',hz] at hc
      have hA : a (i+1) = a i := by
        simp [a,maskLocatorPrefix_append s hi,j,hm]
      have hB : b (i+1) = b i ++ [(j.val : ℤ)] := by
        simp [b,maskLocatorPrefix_append sᶜ hi,j,hm]
      have hLen : (b (i+1)).length = (b i).length+1 := by simp [hB]
      light_store (excluded+(b i).length) (j.val : ℤ) using Nat.cast_add
      refine Ends.setTo (((b i).length+1 : ℕ) : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
      refine ⟨rfl,(j.val : ℤ),Function.update mem (excluded+(b i).length) (j.val : ℤ),?_,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,hLen,hA,Nat.cast_add]
      · rw [hA]
        exact walshLocatorSeg_update ha (by unfold Outside; unfold Apart at hSep; omega) _
      · rw [hB]
        exact walshLocatorSeg_snoc hb _
      · intro z hz hz'
        rw [Function.update_of_ne (by unfold Outside at hz'; omega)]
        exact hFrame z hz hz'
  · rintro _ _ ⟨scratch,mem,rfl,ha,hb,hFrame⟩
    exact Ends.setTo 0 ⟨rfl,by simpa [a,maskLocatorPrefix_full] using ha,
      by simpa [b,maskLocatorPrefix_full] using hb,hFrame⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨scratch,mem,rfl,_,_,_⟩
    light_side
  · light_time
  · light_time

/-- Place the two lists next to each other to obtain precisely the array
of locator addresses read by the raw selector row producer. -/
theorem walshMaskLocatorArray_meets
    {lim : Limits} {P : Program} {d entry bits dst M k : ℕ} {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k)
    (he : P[entry]? = some walshMaskLocatorListsBody)
    (hBits : bits+(M+k) ≤ lim.space) (hDst : dst+(M+k) ≤ lim.space)
    (hApart : Apart bits (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hInput : ∀ j : Fin (M+k), μ (bits+j.val) = walshLocatorBitWord (decide (j ∈ Q.val))) :
    Meets lim P entry d [bits,dst,((dst+M : ℕ) : ℤ),((M+k : ℕ) : ℤ),0,0] μ
      (walshMaskLocatorListsTime (M+k)) (fun ret out => ret = 0 ∧
        (∀ j : Fin (M+k), out (dst+j.val) =
          ((binaryLocatorIndex M k Q (finSumFinEquiv.symm j)).val : ℤ)) ∧
        SameOutside μ out dst (M+k)) := by
  have hc : Q.val.card = M := Q.property
  have hcc : Q.valᶜ.card = k := by simp [Finset.card_compl,hc]
  have hSep : Apart dst Q.val.card (dst+M) Q.valᶜ.card := by
    unfold Apart
    omega
  have hBitA : Apart bits (M+k) dst Q.val.card := by
    unfold Apart at hApart ⊢
    omega
  have hBitB : Apart bits (M+k) (dst+M) Q.valᶜ.card := by
    unfold Apart at hApart ⊢
    omega
  refine (walshMaskLocatorLists_meets Q.val he hBits (by omega) (by omega)
    hSep hBitA hBitB hSpace hOne hInput).mono le_rfl ?_
  intro ret out h
  obtain ⟨hRet,ha,hb,hFrame⟩ := h
  refine ⟨hRet,?_,?_⟩
  · intro j
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
    rw [Equiv.symm_apply_apply]
    cases j with
    | inl i =>
      have hi : i.val < ((retainedIndices Q.val).map fun j => (j.val : ℤ)).length := by
        simp [retainedIndices_length,hc]
      rw [walshRawLocator_inner_list]
      simpa using ha i.val hi
    | inr i =>
      have hi : i.val < ((retainedIndices Q.valᶜ).map fun j => (j.val : ℤ)).length := by
        simp [retainedIndices_length,hcc]
      rw [walshRawLocator_suffix_list]
      simpa [Nat.add_assoc] using hb i.val hi
  · intro z hz
    apply hFrame z <;> unfold Outside at * <;> omega

/-- Decode the word-rank representation of a mask and build its packed
locator array with the existing high-to-low scan. -/
def walshPackedMaskLocatorBody (pBits pLists : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 4 +' v 5] 6 ;;
  .call pLists [v 2,v 3,v 3 +' v 4,v 4 +' v 5,k 0,k 0] 0

def walshPackedMaskLocatorTime (M k : ℕ) : ℕ :=
  walshPackedSelectorBitsTime (M+k)+walshMaskLocatorListsTime (M+k)+65

theorem walshPackedMaskLocator_meets
    {lim : Limits} {P : Program} {d entry pBits pLists powers scratch dst M k : ℕ}
    {μ : ℕ → ℤ}
    (Q : WalshBandBlock M k)
    (he : P[entry]? = some (walshPackedMaskLocatorBody pBits pLists))
    (hB : P[pBits]? = some walshPackedSelectorBitsBody)
    (hL : P[pLists]? = some walshMaskLocatorListsBody)
    (hDepth : d < lim.depth)
    (hPowers : ∀ i < M+k, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPow : powers+(M+k) ≤ lim.space) (hScratch : scratch+(M+k) ≤ lim.space)
    (hDst : dst+(M+k) ≤ lim.space)
    (hPowSep : Apart powers (M+k) scratch (M+k))
    (hDstSep : Apart scratch (M+k) dst (M+k))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hBound : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex (M+k) (fun j => decide (j ∈ Q.val))).val,
      powers,scratch,dst,M,k] μ (walshPackedMaskLocatorTime M k) (fun ret out =>
        ret = 0 ∧ (∀ j : Fin (M+k), out (dst+j.val) =
          ((binaryLocatorIndex M k Q (finSumFinEquiv.symm j)).val : ℤ)) ∧
        ∀ z, Outside scratch (M+k) z → Outside dst (M+k) z → out z = μ z) := by
  apply Meets.of_body he
  unfold walshPackedMaskLocatorBody walshPackedMaskLocatorTime
  let word := fun j : Fin (M+k) => decide (j ∈ Q.val)
  have hRank : ((walshWordIndex (M+k) word).val : ℤ) ≤ lim.word := by
    have h := (walshWordIndex (M+k) word).isLt
    omega
  have hBits := walshPackedSelectorBits_meets (d := d+1) word hB hPowers hPow hScratch
    hPowSep hSpace hOne hBound
  light_call hBits using word,Nat.cast_add with ret mem hPost
  obtain ⟨_,hDecoded,hFrame⟩ := hPost
  have hList := walshMaskLocatorArray_meets (d := d+1) Q hL hScratch hDst hDstSep hSpace
    hOne hDecoded
  refine Ends.callTo hList ?_ (by light_side [Nat.cast_add]) hDepth (by light_time)
  intro r out h
  exact ⟨h.1,h.2.1,fun z hs hd => (h.2.2 z hd).trans (hFrame z hs)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Convert the actual Cartesian row and private-column indices into
physical raw words. The pack call and the unpack/scatter communicate
through a two-word rank buffer. -/
def selectorLowCartesianRawWordsBody (pPack pDecode : ℕ) : Stmt :=
  .call pPack [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pDecode [M (v 8),M (v 8 +' k 1),v 5,v 6,v 7,v 9,v 10,v 11,v 12] 0


/-- Disjoint storage for the two packed ranks, the two flat digit streams,
the two physical words, and the metadata they read. -/
def SelectorLowCartesianRawLayout
    (n fr bits ranks srcN srcO dstN dstO locN locO ctx powers : ℕ) : Prop :=
  let metadata := [(ctx,6),(powers,bits),(locN,n),(locO,n)]
  let output := [(ranks,2),(srcN,n),(srcO,n),(dstN,n),(dstO,n)]
  (∀ base len, (base,len) ∈ metadata++output → base+len ≤ fr) ∧
  (∀ base len ptr sz, (base,len) ∈ metadata → (ptr,sz) ∈ output → Apart base len ptr sz) ∧
  output.Pairwise (fun u v => Apart u.1 u.2 v.1 v.2)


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

open Light APSP.PriceCertificate

/-- Reserve one shared bit scratch array, two locator arrays, and a
six-cell scatter context in this order. The two locator words are
computed from the packed masks in the caller arguments. -/
def selectorLowCartesianRawSetupBody (pLocator : ℕ) : Stmt :=
  .set 10 (v 4 +' v 5) ;;
  .set 11 (v 3 +' v 10) ;;
  .set 12 (v 11 +' v 10) ;;
  .set 13 (v 12 +' v 10) ;;
  .call pLocator [v 0,v 2,v 3,v 11,v 4,v 5] 14 ;;
  .call pLocator [v 1,v 2,v 3,v 12,v 4,v 5] 14 ;;
  .store (v 13) (v 6) ;;
  .store (v 13 +' k 1) (v 7) ;;
  .store (v 13 +' k 2) (v 11) ;;
  .store (v 13 +' k 3) (v 12) ;;
  .store (v 13 +' k 4) (v 8) ;;
  .store (v 13 +' k 5) (v 9) ;;
  .set 0 (k 0)

def selectorLowCartesianRawSetupTime (M k : ℕ) : ℕ :=
  2*walshPackedMaskLocatorTime M k+200


/-- Decode the two locator arrays from the masks in a six-word phase
metadata record. The remaining arguments match the raw scatter setup. -/
def selectorLowCartesianRawSetupFromMetaBody (pRaw : ℕ) : Stmt :=
  .call pRaw [M (v 0 +' k 2),M (v 0 +' k 3),v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Prepare one Cartesian row's physical word buffers and immediately
consume them with the weighted reader. The last six arguments supply the
two output word bases and the reader's fixed request data. -/
def selectorLowCartesianOperandBody (pWords pRead : ℕ) : Stmt :=
  .call pWords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 19 ;;
  .call pRead [v 13,v 14,v 11,v 15,v 16,v 17,v 18] 0

def selectorLowCartesianOperandTime (M k a rankBits bits maskLevels : ℕ) : ℕ :=
  selectorLowCartesianPackTime k a bits+
    selectorLowCartesianUnpackScatterTime (M+k) rankBits bits+80+
    walshConcreteLocatorWeightedTime M k maskLevels bits+50





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowOperandRowExpr (j : ℕ) : Expr :=
  if j = 1 then v 1 else M (v 0 +' k (if j = 0 then 0 else j-1))

/-- Load the shared row arguments and insert the current private index.
The sweep gives each call its final raw-buffer address. -/
def selectorLowOperandRowJobBody (pRead : ℕ) : Stmt :=
  .call pRead ((List.range 19).map selectorLowOperandRowExpr) 3 ;;
  .store (v 2) (v 3) ;;
  .set 0 (k 0)

def selectorLowOperandRowArgs (mem : ℕ → ℤ) (ctx i : ℕ) : List ℤ :=
  (List.range 19).map fun j => if j = 1 then i else mem (ctx+(if j = 0 then 0 else j-1))




/-- Reuse a context immediately before the raw buffer. Save and restore
its outer-rank word so the root sweep can keep its original frame. -/
def selectorLowCartesianSharedInputBody (pInput : ℕ) : Stmt :=
  .set 6 (M (v 1 -' k 18)) ;;
  .store (v 1 -' k 18) (v 0) ;;
  .call pInput [v 1 -' k 18,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .store (v 1 -' k 18) (v 6)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- Convert the existing frequency decoder's signs to dense Boolean words
in place, without inspecting any padded entries. -/
def walshSignsToBitsBody : Stmt :=
  .for 2 (v 1)
    (.ite (M (v 0 +' v 2) <' k 0)
      (.store (v 0 +' v 2) (k 1))
      (.store (v 0 +' v 2) (k 0))) ;;
  .set 0 (k 0)

theorem walshSignsToBits_meets
    {lim : Limits} {P : Program} {d entry dst bits : ℕ} {μ : ℕ → ℤ}
    (word : Fin bits → Bool)
    (he : P[entry]? = some walshSignsToBitsBody)
    (hRead : ∀ i : Fin bits, μ (dst+i.val) = if word i then -1 else 1)
    (hRegion : dst+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [dst,bits] μ (35*bits+20) (fun _ out =>
      (∀ i : Fin bits, out (dst+i.val) = walshLocatorBitWord (word i)) ∧
      SameOutside μ out dst bits) := by
  apply Meets.of_body he
  let f : ℕ → ℤ := fun j => if hj : j < bits then walshLocatorBitWord (word ⟨j,hj⟩) else 0
  let Inv := fun j (mem : ℕ → ℤ) => mem = wrote μ dst f j
  unfold walshSignsToBitsBody
  refine Ends.next _ (Ends.forFrame Inv bits wrote_zero.symm ?_ ?_
    (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hInv
    let i : Fin bits := ⟨j,hj⟩
    have heq : mem (dst+j) = if word i then -1 else 1 := by
      change mem = _ at hInv
      rw [hInv,wrote_rest (by unfold Outside; omega)]
      exact hRead i
    have heqZ : mem ((dst : ℤ)+(j : ℤ)).toNat = if word i then -1 else 1 := by
      change mem ((dst+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using heq
    have hv : |mem (dst+j)| ≤ lim.word := by rw [heq]; split <;> simp <;> omega
    have hvZ : |mem ((dst : ℤ)+(j : ℤ)).toNat| ≤ lim.word := by rw [heqZ]; split <;> simp <;> omega
    have hw1 : f j = walshLocatorBitWord (word i) := by simp [f,hj,i]
    refine Ends.iteLast ?_ ?_ (by light_side [heqZ,heq]) (by light_time)
    · intro hh
      have ht : word i = true := by
        have hm : mem (dst+j) < 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Int.toNat_add,Int.toNat_natCast] using hh
        rw [heq] at hm
        cases hw : word i <;> simp [hw] at hm ⊢
      refine Ends.storeTo (dst+j) 1 ⟨rfl,?_⟩ (by light_side) (by light_time)
      change Function.update mem (dst+j) 1 = wrote μ dst f (j+1)
      rw [hInv, ← wrote_succ]
      simp [hw1, ht, walshLocatorBitWord]
    · intro hh
      have ht : word i = false := by
        have hm : ¬ mem (dst+j) < 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal,Int.toNat_add,Int.toNat_natCast] using hh
        rw [heq] at hm
        cases hw : word i <;> simp [hw] at hm ⊢
      refine Ends.storeTo (dst+j) 0 ⟨rfl,?_⟩ (by light_side) (by light_time)
      change Function.update mem (dst+j) 0 = wrote μ dst f (j+1)
      rw [hInv, ← wrote_succ]
      simp [hw1, ht, walshLocatorBitWord]
  · intro mem hInv
    change mem = wrote μ dst f bits at hInv
    refine Ends.setTo 0 ⟨?_,?_⟩ (by light_side) (by light_time)
    · intro i
      change mem (dst+i.val) = _
      rw [hInv]
      simpa [f,i.isLt] using (wrote_done (μ := μ) (dst := dst) (f := f) i.isLt)
    · change SameOutside μ mem dst bits
      rw [hInv]
      exact sameOutside_wrote (μ := μ) (dst := dst) (f := f) (j := bits) le_rfl

private def walshDenseBit (b : Bool) : Fin 2 := if b then 1 else 0

private theorem walshDenseBit_val (b : Bool) :
    ((walshDenseBit b).val : ℤ) = walshLocatorBitWord b := by
  cases b <;> rfl

private theorem walshDenseBit_test (b : Bool) :
    decide (walshDenseBit b = 1) = b := by
  cases b <;> decide


/-- Write the inverse-decoded bits in place. Regional counters can use
this column directly with masks in retained-coordinate order. -/
def walshInverseDecodeBody (pFactors pConvert pRank : ℕ) : Stmt :=
  .call pFactors [v 0,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pRank [v 4,v 1,v 3,k 1,v 3] 6 ;;
  .call pFactors [v 6,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .set 0 (k 0)

def walshInverseDecodeTime (bits : ℕ) : ℕ :=
  2*(70*bits+10)+2*(35*bits+20)+walshLocatorRankTime bits bits+150

theorem walshInverseDecode_meets
    {lim : Limits} {P : Program}
    {d entry pFactors pFactor pConvert pRank pRow scratch powers matrix bits : ℕ}
    {μ : ℕ → ℤ} (B : Matrix (Fin bits) (Fin bits) (ZMod 2)) (word : Fin bits → Bool)
    (he : P[entry]? = some (walshInverseDecodeBody pFactors pConvert pRank))
    (hFactors : P[pFactors]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hConvert : P[pConvert]? = some walshSignsToBitsBody)
    (hRank : P[pRank]? = some (walshLocatorRankBody pRow))
    (hRow : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d+1 < lim.depth)
    (hScratch : scratch+bits ≤ lim.space) (hPowers : powers+bits ≤ lim.space)
    (hMatrix : matrix+bits*bits ≤ lim.space)
    (hSepPowers : Apart scratch bits powers bits)
    (hSepMatrix : Apart scratch bits matrix (bits*bits))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hPowFit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hData : ∀ i j : Fin bits, μ (matrix+i.val*bits+j.val) = ((B i j).val : ℤ)) :
    Meets lim P entry d [(walshWordIndex bits word).val,scratch,powers,bits,matrix] μ
      (walshInverseDecodeTime bits) (fun ret out =>
        ret = 0 ∧
        (∀ j : Fin bits, out (scratch+j.val) =
          walshLocatorBitWord (decide ((B *ᵥ walshVectorEquiv bits word) j ≠ 0))) ∧
        SameOutside μ out scratch bits) := by
  apply Meets.of_body he
  have hPowersOutside (j : ℕ) (hj : j < bits) : Outside scratch bits (powers+j) := by
    unfold Apart at hSepPowers
    unfold Outside
    omega
  have hMatrixOutside (i j : Fin bits) : Outside scratch bits (matrix+i.val*bits+j.val) := by
    have hlt : i.val*bits+j.val < bits*bits := by
      have hh := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
      rw [Nat.succ_mul] at hh
      have := j.isLt
      omega
    unfold Apart at hSepMatrix
    unfold Outside
    omega
  let decoded := (walshVectorEquiv bits).symm (B *ᵥ walshVectorEquiv bits word)
  have hv : (fun j => walshBitEquiv (decide (walshDenseBit (word j) = 1))) =
      walshVectorEquiv bits word := by
    funext j
    change _ = walshBitEquiv (word j)
    rw [walshDenseBit_test]
  unfold walshInverseDecodeBody walshInverseDecodeTime
  light_call (walshFrequencyFactors_meets (d := d+1) word hFactors hFactor hScratch hPowers
    hSepPowers hSpace hPowFit hDepth hPow) with r1 m1 h1
  obtain ⟨hr1,hs1,hf1⟩ := h1
  subst r1
  light_call (walshSignsToBits_meets (d := d+1) word hConvert hs1 hScratch hSpace
    (by omega)) with r2 m2 h2
  obtain ⟨hw2,hf2⟩ := h2
  have hRead2 (j : Fin bits) : m2 (scratch+j.val) = ((walshDenseBit (word j)).val : ℤ) :=
    (hw2 j).trans (walshDenseBit_val _).symm
  have hp2 (j : ℕ) (hj : j < bits) : m2 (powers+j) = ((2^j : ℕ) : ℤ) :=
    (hf2 _ (hPowersOutside j hj)).trans ((hf1 _ (hPowersOutside j hj)).trans (hPow j hj))
  have hm2 (i j : Fin bits) : m2 (matrix+i.val*bits+j.val) = ((B i j).val : ℤ) :=
    (hf2 _ (hMatrixOutside i j)).trans ((hf1 _ (hMatrixOutside i j)).trans (hData i j))
  have hMat := walshLocatorRank_matvec_meets (d := d+1) (fun j => walshDenseBit (word j))
    B 1 hRank hRow hDepth hRead2 hm2 hTwo hScratch hMatrix hSpace (by omega) hPowFit
  dsimp only at hMat
  rw [hv] at hMat
  light_call hMat with r3 m3 h3
  obtain ⟨hr3,hm3⟩ := h3
  subst r3 m3
  light_call (walshFrequencyFactors_meets (d := d+1) decoded hFactors hFactor
    hScratch hPowers hSepPowers hSpace hPowFit hDepth hp2) using decoded with r4 m4 h4
  obtain ⟨hr4,hs4,hf4⟩ := h4
  subst r4
  light_call (walshSignsToBits_meets (d := d+1) decoded hConvert hs4 hScratch hSpace
    (by omega)) with r5 m5 h5
  obtain ⟨hw5,hf5⟩ := h5
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time)
  · intro j
    change m5 (scratch+j.val) = _
    rw [hw5]
    congr 1
    have hEq : walshBitEquiv (decoded j) = (B *ᵥ walshVectorEquiv bits word) j :=
      congrFun ((walshVectorEquiv bits).apply_symm_apply _) j
    rw [← hEq]
    generalize decoded j = a
    cases a <;> decide
  · exact fun j hj => (hf5 _ hj).trans ((hf4 _ hj).trans ((hf2 _ hj).trans (hf1 _ hj)))

/-- One exact weight query, using a reusable dense scratch word. -/
def walshInverseWeightBody (pFactors pConvert pRank pCount : ℕ) : Stmt :=
  .call pFactors [v 0,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pRank [v 4,v 1,v 3,k 1,v 3] 6 ;;
  .call pFactors [v 6,v 1,v 2,v 3] 5 ;;
  .call pConvert [v 1,v 3] 5 ;;
  .call pCount [v 1,v 3,k 1] 0

def walshInverseWeightTime (bits : ℕ) : ℕ :=
  2*(70*bits+10)+2*(35*bits+20)+walshLocatorRankTime bits bits+
    walshRawCountTime bits+150


/-- The single-axis table is traversed in the native rank order. -/
def walshInverseWeightTableBody (pWeight : ℕ) : Stmt :=
  .for 6 (v 5)
    (.call pWeight [v 6,v 3,v 4,v 1,v 2] 7 ;;
      .store (v 0 +' v 6) (v 7)) ;;
  .set 0 (k 0)

def walshInverseWeightTableTime (bits : ℕ) : ℕ :=
  2^bits*(walshInverseWeightTime bits+35)+25


theorem walshInverseWeightTableTime_exact (bits : ℕ) :
    walshInverseWeightTableTime bits = 2^bits*(60*bits^2+325*bits+295)+25 := by
  unfold walshInverseWeightTableTime walshInverseWeightTime walshLocatorRankTime
    walshLocatorParityRowTime walshRawCountTime
  ring

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- Generate inverse weights and then publish first-hit ordinals on one axis. -/
def walshAxisTranslationBody (pWeights pOrdinals : ℕ) : Stmt :=
  .call pWeights [v 0,v 1,v 2,v 3,v 4,v 5] 10 ;;
  .call pOrdinals [v 6,v 5,v 7,v 8,v 9] 0

def walshAxisTranslationTime (bits shifts : ℕ) : ℕ :=
  walshInverseWeightTableTime bits+
    2^bits*(walshFindTranslationTime shifts (80*bits+75)+35)+60


theorem walshAxisTranslationTime_exact (bits shifts : ℕ) :
    walshAxisTranslationTime bits shifts =
      2^bits*(60*bits^2+325*bits+360+shifts*(80*bits+130))+85 := by
  unfold walshAxisTranslationTime walshFindTranslationTime
  rw [walshInverseWeightTableTime_exact]
  ring

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate Filter
open scoped Matrix

/-- A shared binary translation cover lists each selected shift at most once. -/
theorem walshTranslationList_length_alphabet {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (cap requestBits : ℕ)
    (hgood : ∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) :
    (walshTranslationList good Γ cap requestBits).length ≤ 2^M := by
  unfold walshTranslationList binaryTranslationCover
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    (translationCover_length_le_alphabet (binaryColumnCandidates M) (0 : Fin M → ZMod 2)
      (mem_binaryColumnCandidates M)
      (fun q shift => binaryTranslationGood (binaryLocatorIndex M k q.1) Γ 0
        (walshVectorEquiv M q.2) cap shift)
      (binaryBallVolume M cap) (translationCoverRounds (2^M) (binaryBallVolume M cap) requestBits)
      (walshTranslationRequests good) (binaryBallVolume_pos M cap)
      (fun q hq => (binaryTranslationGood_card (binaryLocatorIndex M k q.1) Γ
        (hgood q.1 (Finset.mem_product.mp hq).1) 0 (walshVectorEquiv M q.2) cap).ge))





private theorem walshGoodMaskCount_le {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    good.card ≤ 2^M*2^k := by
  classical
  have ht : good.card ≤ Fintype.card (Finset (Fin (M+k))) := by
    apply Finset.card_le_card_of_injOn (f := fun (Q : WalshBandBlock M k) => Q.val)
      (t := Finset.univ)
    · simp
    · intro x _ y _ equal
      exact Subtype.ext equal
  simpa only [Fintype.card_finset, Fintype.card_fin, pow_add] using ht



/-- Fuel for both ordinal tables, allowing an additional fixed dispatch cost. -/
def walshTwoAxisTranslationTime (M lenL lenR : ℕ) : ℕ :=
  walshAxisTranslationTime M lenL+walshAxisTranslationTime M lenR+50

theorem walshTwoAxisTranslationTime_le {M lenL lenR L : ℕ}
    (hM : M ≤ L) (hL : 1 ≤ L) :
    walshTwoAxisTranslationTime M lenL lenR ≤
      2500*(2^M)*(lenL+lenR+1)*L^2 := by
  have hML : M*M ≤ L*L := Nat.mul_le_mul hM hM
  have hLL : L ≤ L*L := by simpa using Nat.mul_le_mul_left L hL
  have hL2 : 1 ≤ L^2 := by rw [pow_two]; omega
  have hbase : 120*M^2+650*M+720 ≤ 1490*L^2 := by rw [pow_two,pow_two]; omega
  have hstep : 80*M+130 ≤ 210*L^2 := by rw [pow_two]; omega
  have hs := Nat.mul_le_mul_left (lenL+lenR) hstep
  have hcore : 120*M^2+650*M+720+(lenL+lenR)*(80*M+130) ≤
      1490*L^2 + (lenL+lenR)*(210*L^2) := Nat.add_le_add hbase hs
  have h220 : 220 ≤ 220*(2^M)*L^2 := by
    have hp : 1 ≤ (2 : ℕ)^M := Nat.succ_le_of_lt (by positivity)
    simpa using Nat.mul_le_mul (Nat.mul_le_mul_left 220 hp) hL2
  unfold walshTwoAxisTranslationTime
  rw [walshAxisTranslationTime_exact,walshAxisTranslationTime_exact]
  calc
    _ = 2^M*(120*M^2+650*M+720+(lenL+lenR)*(80*M+130))+220 := by ring
    _ ≤ 2^M*(1490*L^2+(lenL+lenR)*(210*L^2))+220*(2^M)*L^2 :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hcore) h220
    _ ≤ 2500*(2^M)*(lenL+lenR+1)*L^2 := by
      have h := Nat.mul_le_mul_right ((2^M)*L^2)
        (show 1710+(lenL+lenR)*210 ≤ 2500*(lenL+lenR+1) by omega)
      convert h using 1 <;> ring

/-- Actual unit-packed middle widths bound the two-axis fuel with an
explicit factor in the native trial dimensions. -/
theorem walshUnitTwoAxisTranslationTime_le {x : Light.Filter2.OracleInst} {index k : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hpn : x.p ≤ x.n^2) (good : Finset (WalshBandBlock
      (oracleUnitPackedLayout x index hp).middleBits k))
    (Γ : Matrix (Fin (oracleUnitPackedLayout x index hp).middleBits)
      (Fin ((oracleUnitPackedLayout x index hp).middleBits+k)) (ZMod 2))
    (cap requestBits : ℕ)
    (hgood : ∀ Q ∈ good, goodRestriction
      (binaryLocatorIndex (oracleUnitPackedLayout x index hp).middleBits k Q) Γ = true) :
    walshTwoAxisTranslationTime (oracleUnitPackedLayout x index hp).middleBits
      (walshTranslationList good Γ cap requestBits).length
      (walshTranslationList good Γ cap requestBits).length ≤
      270000*x.s*x.p*(Nat.log 2 x.n+1)^2 := by
  let M := (oracleUnitPackedLayout x index hp).middleBits
  let shifts := (walshTranslationList good Γ cap requestBits).length
  let L := Nat.log 2 x.n+1
  have hM : M ≤ 3*L := by
    have hpow : x.n^3 ≤ 2^(3*L) := by
      rw [Nat.mul_comm 3 L, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n).le 3
    have hnp : x.s*x.p ≤ x.n^3 := by
      calc
        _ ≤ x.n*x.n^2 := Nat.mul_le_mul hsn hpn
        _ = _ := by ring
    change Nat.clog 4 (x.s*x.p) ≤ 3*L
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
      ((hnp.trans hpow).trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _))
  have hL : 1 ≤ 3*L := by dsimp [L]; omega
  have hShift : shifts ≤ 2^M := walshTranslationList_length_alphabet good Γ cap requestBits hgood
  have hShiftSum : shifts+shifts+1 ≤ 3*(2^M) := by
    have hpow : 0 < (2 : ℕ)^M := by positivity
    omega
  have hwidth : 2^M*2^M ≤ 4*x.s*x.p :=
    (oracleUnitPackedLayout_volume (index := index) (by omega) hs hp).2.le
  change walshTwoAxisTranslationTime M shifts shifts ≤ 270000*x.s*x.p*L^2
  calc
    _ ≤ 2500*(2^M)*(shifts+shifts+1)*(3*L)^2 := walshTwoAxisTranslationTime_le hM hL
    _ ≤ 2500*(2^M)*(3*(2^M))*(3*L)^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hShiftSum)
    _ = 67500*(2^M*2^M)*L^2 := by ring
    _ ≤ 67500*(4*x.s*x.p)*L^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hwidth)
    _ = _ := by ring



/-- Even rebuilding the two axes independently for every ordered pair
of good restrictions stays within the padded volume bound. -/
theorem walshUnitAllAxisTranslationsTime_le {x : Light.Filter2.OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hn : 1 ≤ x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hpn : x.p ≤ x.n^2) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let k := layout.outerBits
    ∀ (good : Finset (WalshBandBlock M k)) (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
      (cap requestBits : ℕ),
    (∀ Q ∈ good, goodRestriction (binaryLocatorIndex M k Q) Γ = true) →
    let shifts := (walshTranslationList good Γ cap requestBits).length
    good.card^2*walshTwoAxisTranslationTime M shifts shifts ≤
      17280000*x.n^2*x.s^2*x.p^3*(Nat.log 2 x.n+1)^2 := by
  intro layout M k good Γ cap requestBits hgood shifts
  have hfuel := walshUnitTwoAxisTranslationTime_le hp hn hs hsn hpn good Γ cap requestBits hgood
  change walshTwoAxisTranslationTime M shifts shifts ≤ _ at hfuel
  have hcard := walshGoodMaskCount_le good
  obtain ⟨hOuter,hMiddle⟩ := oracleUnitPackedLayout_volume (index := index) (by omega) hs hp
  change 2^k < 2*x.n*oracleUnitSide x.p at hOuter
  change 2^M*2^M < 4*x.s*x.p at hMiddle
  have hSide := (oracleUnitSide_bounds hp).2.2.2.le
  have hOuterSq : (2^k)^2 ≤ 16*x.n^2*x.p := calc
    _ ≤ (2*x.n*oracleUnitSide x.p)^2 := Nat.pow_le_pow_left hOuter.le 2
    _ = 4*x.n^2*(oracleUnitSide x.p)^2 := by ring
    _ ≤ 4*x.n^2*(4*x.p) := Nat.mul_le_mul_left _ (by simpa only [pow_two] using hSide)
    _ = _ := by ring
  have hCardSq : good.card^2 ≤ 64*x.n^2*x.s*x.p^2 := calc
    _ ≤ (2^M*2^k)^2 := Nat.pow_le_pow_left hcard 2
    _ = (2^M*2^M)*(2^k)^2 := by ring
    _ ≤ (4*x.s*x.p)*(16*x.n^2*x.p) := Nat.mul_le_mul hMiddle.le hOuterSq
    _ = _ := by ring
  calc
    _ ≤ (64*x.n^2*x.s*x.p^2)*(270000*x.s*x.p*(Nat.log 2 x.n+1)^2) :=
      Nat.mul_le_mul hCardSq hfuel
    _ = _ := by ring



theorem walshAllAxisTranslationRate_le_saved (phase : ℝ)
    (hphase0 : 0 ≤ phase) (hphase : phase ≤ fullFoldWitnessBlockExponent) :
    2+2*fullFoldWitnessBlockExponent+3*phase+1/100 ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
  have hbudget := savedHighEncoder_volumeExponent hphase0
  have hrate :
      2+2*fullFoldWitnessBlockExponent+3*phase+1/100+
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds ≤ (9 : ℝ)/4 := by
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hphase ⊢
    linarith
  linarith only [hbudget, hrate]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The native route contains the sorted good-mask rank at offset one.
Read both ranks before writing the pair of ordinal-table pointers. -/
def walshPhysicalAxisPointersBody : Stmt :=
  .set 6 (v 2 +' M (v 0 +' k 1) *' v 4) ;;
  .set 7 (v 3 +' M (v 1 +' k 1) *' v 4) ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 7) ;;
  .set 0 (k 0)

def walshPhysicalAxisPointersTime : ℕ := 57


/-- Store the existing per-mask ordinal tables in sorted good-catalog order. -/
def WalshPhysicalAxisOrdinalCatalogLoaded {M k : ℕ} (mem : ℕ → ℤ)
    (base : ℕ) (good : Finset (WalshBandBlock M k))
    (shifts : List (Fin M → ZMod 2))
    (accept : ↥good → (Fin M → Bool) → (Fin M → ZMod 2) → Bool) : Prop :=
  ∀ Q, WalshTranslationTableLoaded mem (base+(selectorPhysicalGoodRank good Q).val*2^M)
    shifts (accept Q)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Generate the two logical-to-physical maps and their scatter arguments
from the actual masks, then produce the Cartesian raw words. -/
def selectorLowCartesianGeneratedWordsBody (pSetup pWords : ℕ) : Stmt :=
  .set 19 (v 14 +' k 3 *' v 11) ;;
  .call pSetup [v 12,v 13,v 6,v 14,v 15,v 16,v 9,v 10,v 17,v 18] 20 ;;
  .call pWords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 19] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Project two authenticated native routes to their bands, actual packed
masks, and per-axis translation-ordinal table bases. Runtime catalog order is
the physical good-mask rank, the quotient stored at native-route offset one. -/
def selectorLowNativeCartesianMetaBody : Stmt :=
  .set 7 (M (v 0)) ;;
  .set 8 (M (v 1)) ;;
  .set 9 (M (v 0 +' k 1)) ;;
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (M (v 2 +' v 9)) ;;
  .set 12 (M (v 2 +' v 10)) ;;
  .set 13 (v 3 +' v 9 *' v 5) ;;
  .set 14 (v 4 +' v 10 *' v 5) ;;
  .store (v 6) (v 7) ;;
  .store (v 6 +' k 1) (v 8) ;;
  .store (v 6 +' k 2) (v 11) ;;
  .store (v 6 +' k 3) (v 12) ;;
  .store (v 6 +' k 4) (v 13) ;;
  .store (v 6 +' k 5) (v 14) ;;
  .set 0 (k 0)

def selectorLowNativeCartesianMetaTime : ℕ := 160

def selectorLowNativeCartesianMetaWords (bandL bandR maskL maskR ptrL ptrR : ℕ) : List ℤ :=
  [bandL,bandR,maskL,maskR,ptrL,ptrR]


/-- Write the existing six-word phase metadata from a decoded phase and
the adjacent pair of masks returned by the native catalog lookup. -/
def selectorLowNativeMaskPairMetaBody : Stmt :=
  .set 6 (M (v 0 +' k 2)) ;;
  .set 7 (M (v 0 +' k 3)) ;;
  .set 8 (M (v 0 +' k 4)) ;;
  .set 9 (M (v 1)) ;;
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (v 2 +' v 7 *' v 4) ;;
  .set 12 (v 3 +' v 8 *' v 4) ;;
  .store (v 5) (v 6) ;;
  .store (v 5 +' k 1) (v 6) ;;
  .store (v 5 +' k 2) (v 9) ;;
  .store (v 5 +' k 3) (v 10) ;;
  .store (v 5 +' k 4) (v 11) ;;
  .store (v 5 +' k 5) (v 12) ;;
  .set 0 (k 0)


/-- Install the source-gated reader pointers in the native phase metadata.
The active side is indexed later by source-mask rank. The opposite side
uses the constant row for the current translation ordinal. -/
def selectorLowSourceGatedMetaPointersBody (right : Bool) : Stmt :=
  .set 5 (v 3 +' v 4 *' v 1) ;;
  .store (v 0 +' k 4) (if right then v 5 else v 2) ;;
  .store (v 0 +' k 5) (if right then v 2 else v 5) ;;
  .set 0 (k 0)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The low phase supplies geometry, pointers and the two enumerated
translation ordinals. Only the band and the two per-mask table bases
are read from the six-word projection of the native routes. -/
def selectorLowNativeReaderContextInputs
    (ctx natives normal opposite M k maskCtx gamma xi bandWidth route arena blocks block
      bands stride lookupCtx routeCtx shiftTableL shiftTableR powers i j routeFr decodePowers bits : ℕ)
    (right : Bool) : List ℤ :=
  [ctx,natives,normal,opposite,M,k,((M+k : ℕ) : ℤ),((4^k : ℕ) : ℤ),((2^k : ℕ) : ℤ),
    ((2^M : ℕ) : ℤ),maskCtx,gamma,xi,bandWidth,route,arena,walshLocatorBitWord right,
    blocks,block,bands,stride,lookupCtx,routeCtx,shiftTableL,shiftTableR,powers,i,j,routeFr,
    decodePowers,bits]

private def selectorLowNativeReaderContextExprs : List Expr :=
  [v 2,v 6,v 10,v 12,v 3,v 5,M (v 1 +' v 16),v 13,
    v 7,v 8,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 7,v 8,k 0,k 0,v 21,v 13,v 11,
    v 12,v 2,v 3,v 4,v 5,v 6,v 9,v 16,v 22,v 23,v 24,v 25,M (v 1 +' k 4),
    M (v 1 +' k 5),v 26,v 27,v 28,v 29,v 30]

def selectorLowNativeReaderContextBody (pWrite : ℕ) : Stmt :=
  .call pWrite (v 0 :: selectorLowNativeReaderContextExprs) 0

def selectorLowNativeReaderContextTime : ℕ := 290


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Project the native routes once. Then materialize the reader context
for a chosen side of the current block and translation pair. -/
def selectorLowNativeReaderSetupBody (pNative pContext : ℕ) : Stmt :=
  .call pNative ([31,32,33,34,35,9,1].map v) 36 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowNativeReaderSetupTime : ℕ :=
  selectorLowNativeCartesianMetaTime+selectorLowNativeReaderContextTime+60


/-- Patch the phase metadata using the inactive side's translation ordinal,
then materialize the source-gated reader context. -/
def selectorLowSourceGatedReaderSetupBody (pPatch pContext : ℕ) (right : Bool) : Stmt :=
  .call pPatch ([1,9,31,32,if right then 26 else 27].map v) 33 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowSourceGatedReaderSetupTime : ℕ :=
  48 + selectorLowNativeReaderContextTime + 60


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode the two native endpoint ranks with the physical sorted-band
router. Each result carries the band, actual sorted mask index and both
ordinary labels in the router's existing order. -/
def selectorLowNativeRoutePairBody (pRoute : ℕ) : Stmt :=
  .call pRoute [v 0,v 2,v 3,v 4,v 5,v 6,v 7] 9 ;;
  .call pRoute [v 1,v 2,v 3,v 4,v 5,v 6,v 8] 0 ;;
  .set 0 (k 0)

def selectorLowNativeRoutePairTime (rankL rankR width labels bits : ℕ) : ℕ :=
  selectorBandRouteTime rankL width labels bits+selectorBandRouteTime rankR width labels bits+65

noncomputable def selectorLowNativeRouteSuffix {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good) (rank : ℕ) :
    SelectorPhysicalSuffix good :=
  (selectorPhysicalSortedSuffixRank good).symm
    ⟨rank%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩

noncomputable def selectorLowNativeRouteWords {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (hw : 0 < selectorPhysicalBandWidth good) (rank : ℕ) : List ℤ :=
  let suffix := selectorLowNativeRouteSuffix good hw rank
  [((rank/selectorPhysicalBandWidth good : ℕ) : ℤ),
    (selectorPhysicalGoodRank good suffix.1).val,
    (walshWordIndex k suffix.2.1).val,(walshWordIndex k suffix.2.2).val]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The shared-context input uses the existing private-transform entry
with a Cartesian cell job in its dense sweep. -/
structure SelectorLowCartesianInputCode (P : Program) (entry : ℕ) where
  read : ℕ
  transform : ℕ
  job : ℕ
  operand : ℕ
  pow : ℕ
  driver : ℕ
  layer : ℕ
  stage : ℕ
  hEntry : P[entry]? = some (selectorLowPrivateInputBody read transform)
  hRead : P[read]? = some (walshDenseSweepBody job)
  hJob : P[job]? = some (selectorLowOperandRowJobBody operand)
  hTransform : P[transform]? = some (selectorLowPrivateInitBody pow driver)
  hPow : P[pow]? = some powTableBody
  hDriver : P[driver]? = some (selectorLowPrivateDriverBody layer)
  hLayer : P[layer]? = some (selectorLowPrivateLayerBody stage)
  hStage : P[stage]? = some selectorLowPrivateStageBody




























private def selectorLowCartesianPhaseArg (j : ℕ) : Expr :=
  if j = 5 then v 2 else M (v 3 +' k j)

/-- Load one root phase's batch arguments. The sweep supplies the actual
output address in the coefficient destination slot. -/
def selectorLowCartesianPhaseJobBody (pBatch : ℕ) : Stmt :=
  .set 3 (v 0 +' k 18 *' v 1) ;;
  .call pBatch ((List.range 18).map selectorLowCartesianPhaseArg) 0

def selectorLowCartesianPhaseJobArgs (μ : ℕ → ℤ) (table row dst : ℕ) : List ℤ :=
  (List.range 18).map fun j => if j = 5 then (dst : ℤ) else μ (table+18*row+j)




/-- The linear sweep uses the product order of sides, blocks, bands,
ordered masks, and the packed channel and translation coordinate. -/
def selectorLowCartesianPhaseRank (blocks bands masks copies : ℕ) :
    (Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin copies) ≃
      Fin (2*(blocks*(bands*(masks*(masks*copies))))) :=
  (Equiv.prodCongr (Equiv.refl _) (
    (Equiv.prodCongr (Equiv.refl _) (
      (Equiv.prodCongr (Equiv.refl _) (
        (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
      )).trans finProdFinEquiv
    )).trans finProdFinEquiv
  )).trans finProdFinEquiv

/-- One coordinate is reserved for each channel and each ordered pair of
translation ordinals, using the same product rank as the phase sweep. -/
def selectorLowCartesianPhaseCopyRank (channels shifts : ℕ) :
    (Fin channels × Fin shifts × Fin shifts) ≃ Fin (channels*shifts^2) :=
  ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (by rw [pow_two]))





/-- Decode from most to least significant coordinate. The quotient is
the next coordinate and the remainder is the next packed suffix. -/
def selectorLowPhaseDecodeBody (pDivmod : ℕ) : Stmt :=
  .store (v 6) (v 0) ;;
  .for 8 (v 7)
    (.call pDivmod [v 0,M (v 1 +' v 8),v 2,v 3,v 4,v 6] 9 ;;
     .set 0 (M (v 6)) ;;
     .store (v 5 +' v 8) (v 9)) ;;
  .set 0 (k 0)

def selectorLowPhaseDecodeSuffix (divisor : ℕ → ℕ) (rank : ℕ) : ℕ → ℕ
  | 0 => rank
  | j+1 => selectorLowPhaseDecodeSuffix divisor rank j % divisor j


def selectorLowPhaseDecodeTime (count rankBits bits : ℕ) : ℕ :=
  count*(43*rankBits+29*bits+200)+30



/-- Suffix divisors for the six phase coordinates and the two splits of
the final packed channel and translation coordinate. -/
def selectorLowCartesianPhaseDivisors (blocks bands masks channels shifts : ℕ) : List ℕ :=
  let copies := channels*shifts^2
  let tail := masks*(masks*copies)
  [blocks*(bands*tail),bands*tail,tail,masks*copies,copies,shifts*shifts,shifts]






/-- Words consumed by the phase callback after decoding the loop rank. -/
def selectorLowCartesianRankWords {blocks bands masks channels shifts : ℕ}
    (r : Fin (2*(blocks*(bands*(masks*(masks*(channels*shifts^2))))))) : List ℤ :=
  let p := (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)).symm r
  let c := (selectorLowCartesianPhaseCopyRank channels shifts).symm p.2.2.2.2.2
  [p.1.val,p.2.1.val,p.2.2.1.val,p.2.2.2.1.val,p.2.2.2.2.1.val,c.1.val,c.2.1.val,c.2.2.val]

/-- Decode into a single scratch record and pass it to the phase entry.
The sweep's output pointer is passed through separately. -/
def selectorLowRankedPhaseJobBody (pDecode pPhase : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 4)) ;;
  .call pDecode [v 1,M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    v 4,v 4 +' k 7,k 7] 5 ;;
  .call pPhase [v 0,v 4,v 2] 0





/-- Construct the two route headers used by the metadata reader directly
from the decoded phase. The selected side uses the phase band. Both
headers carry that band because the reader consults just the selected one. -/
def selectorLowRankedPhaseMetaBody (pMeta : ℕ) : Stmt :=
  .set 7 (M (v 0 +' k 2)) ;;
  .set 8 (M (v 0 +' k 3)) ;;
  .set 9 (M (v 0 +' k 4)) ;;
  .store (v 1) (v 7) ;;
  .store (v 1 +' k 1) (v 8) ;;
  .store (v 1 +' k 2) (v 7) ;;
  .store (v 1 +' k 3) (v 9) ;;
  .call pMeta [v 1,v 1 +' k 2,v 2,v 3,v 4,v 5,v 6] 0


/-- Generate the weighted reader context from a decoded dense phase. -/
def selectorLowRankedReaderSetupBody (pNative pContext : ℕ) : Stmt :=
  .call pNative ([31,32,33,34,35,9,1].map v) 36 ;;
  .call pContext ((List.range 31).map v) 0

def selectorLowRankedReaderSetupTime : ℕ :=
  selectorLowNativeCartesianMetaTime+90+selectorLowNativeReaderContextTime+60


/-- Use the ranked reader context to generate the shared locator arrays. -/
def selectorLowRankedPhysicalPhaseSetupBody (pReader pLocators : ℕ) : Stmt :=
  .call pReader ((List.range 36).map v) 39 ;;
  .call pLocators [M (v 1 +' k 2),M (v 1 +' k 3),v 29,v 36,v 4,v 5,v 37,v 38,v 2,v 3] 0 ;;
  .set 0 (k 0)

/-- Initialize the ranked phase and replace the reader's two query-mask
pointers with the catalog pointers used by the source-gated batch. -/
def selectorLowRankedSourceGatedPhaseSetupBody (pPhase pPatch : ℕ) (right : Bool) : Stmt :=
  .call pPhase ((List.range 39).map v) 41 ;;
  .call pPatch [v 0 +' k 32,v 9,v 39,v 40,if right then v 26 else v 27] 0


def selectorLowRankedPhysicalPhaseSetupTime (rankFuel M k : ℕ) : ℕ :=
  rankFuel+selectorLowCartesianRawSetupTime M k+130




/-- The reader header uses the decoded side, block, and translation
ordinals. Its phase pointer refers to the shared decoded record. -/
def selectorLowPhaseHeaderField (j : ℕ) : Option ℕ :=
  match j with
  | 16 => some 0
  | 18 => some 1
  | 26 => some 6
  | 27 => some 7
  | _ => none

private def selectorLowPhaseHeaderExpr (j : ℕ) : Expr :=
  if j = 31 then v 1 else
    match selectorLowPhaseHeaderField j with
    | some off => M (v 1 +' k off)
    | none => M (v 0 +' k (5+j))

def selectorLowPhaseHeaderArgs (μ : ℕ → ℤ) (cfg record : ℕ) : List ℤ :=
  (List.range 39).map fun j => if j = 31 then (record : ℤ) else
    match selectorLowPhaseHeaderField j with
    | some off => μ (record+off)
    | none => μ (cfg+5+j)

/-- Dispatch the physical initializer and then the batch for this phase.
The rank decoder and the output cursor use the same ABI. -/
def selectorLowInitializedPhaseBody (pSetup pBatch : ℕ) : Stmt :=
  .call pSetup ((List.range 39).map selectorLowPhaseHeaderExpr) 3 ;;
  .call pBatch [v 0,v 1,v 2] 0



/-- Select active and constant catalogs using the side in the decoded phase
header. The extra words are the active left/right and constant left/right bases. -/
def selectorLowSourceGatedPhaseBranchBody (pLeft pRight : ℕ) : Stmt :=
  .ite (v 16 =' k 1)
    (.call pRight (((List.range 39).map v) ++ [v 40,v 41]) 0)
    (.call pLeft (((List.range 39).map v) ++ [v 39,v 42]) 0)


/-- Catalog pointers live immediately after the packed occupied-phase
configuration. They are passed in the branch routine's header order. -/
def selectorLowSourceGatedPhaseHeaderArgs (μ : ℕ → ℤ) (cfg record : ℕ) : List ℤ :=
  selectorLowPhaseHeaderArgs μ cfg record ++ [82,83,84,85].map (fun off => μ (cfg+off))

def selectorLowSourceGatedInitializedPhaseBody (pSetup pBatch : ℕ) : Stmt :=
  .call pSetup (((List.range 39).map selectorLowPhaseHeaderExpr) ++
    [82,83,84,85].map (fun off => M (v 0 +' k off))) 3 ;;
  .call pBatch [v 0,v 1,v 2] 0







/-- The configured batch row follows the five decoder words and the
39 initializer fields. The reused loader inserts the output cursor. -/
def selectorLowConfiguredBatchBody (pJob : ℕ) : Stmt :=
  .call pJob [v 0 +' k 44,k 0,v 2] 0






/-- Install a phase's coefficient job span in the shared batch row. -/
def selectorLowConfigureBatchJobsBody : Stmt :=
  .store (v 0 +' k 48) (v 1) ;;
  .store (v 0 +' k 50) (v 2) ;;
  .set 0 (k 0)


/-- After configuring the job span, dispatch the existing batch loader.
The destination is still the ranked sweep's output cursor. -/
def selectorLowConfiguredJobsBatchBody (pConfig pBatch : ℕ) : Stmt :=
  .call pConfig [v 0,v 3,v 4] 5 ;;
  .call pBatch [v 0,v 1,v 2] 0



/-- Route requests to occupied phases using the verified stable counting
sort. The callback receives the variable-length slice of request IDs. -/
def selectorLowSortPhaseRequestsBody (pSort pVisit : ℕ) : Stmt :=
  .call pSort [v 0,v 1,v 2,v 3,v 4,v 5] 7 ;;
  .call pVisit [v 4,v 5,v 2,v 6] 0





/-- Gather the 19-word coefficient job rows for the request IDs in one
phase bucket. Each row keeps its pointers to the shared source data. -/
def selectorLowGatherPhaseJobsBody (pCopy : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pCopy [v 2 +' k 19 *' M (v 0 +' v 4),v 3 +' k 19 *' v 4,k 19] 5) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
def selectorLowGatherPhaseJobsTime (count : ℕ) : ℕ :=
  count*(copyTime 19+65)+20



/-- Gather the sorted slice into the shared job arena, then hand the exact
span to the configured batch. -/
def selectorLowGatheredPhaseBatchBody (pGather pBatch : ℕ) : Stmt :=
  .call pGather [v 3,v 4,v 5,v 6] 7 ;;
  .call pBatch [v 0,v 1,v 2,v 6,v 4] 0



/-- Install the current nonempty bucket's slice. Its output occupies the
same positions in the sorted output array as the slice in the ID array. -/
def selectorLowBucketRankedPhaseBody (pRanked : ℕ) : Stmt :=
  .store (v 0 +' k 62) (v 2) ;;
  .store (v 0 +' k 63) (v 3) ;;
  .set 4 (v 2 -' M (v 0 +' k 64)) ;;
  .call pRanked [v 0,v 1,M (v 0 +' k 65) +' v 4] 0


/-- Use the saved bucket slice to gather the canonical job rows, then
call the configured batch. The two arena addresses are shared inputs. -/
def selectorLowBucketGatheredBatchBody (pGathered : ℕ) : Stmt :=
  .call pGathered [v 0,v 1,v 2,M (v 0 +' k 62),M (v 0 +' k 63),
    M (v 0 +' k 66),M (v 0 +' k 67)] 0



/-- Restore original request order using the retained stable-sort IDs. -/
def selectorLowRestoreRequestOrderBody : Stmt :=
  .for 4 (v 1) (.store (v 3 +' M (v 0 +' v 4)) (M (v 2 +' v 4))) ;;
  .set 0 (k 0)



/-- Run occupied phases in sorted order and return the coefficients in
original request order. -/
def selectorLowSortPhaseRestoreBody (pGrouped pRestore : ℕ) : Stmt :=
  .call pGrouped [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 9 ;;
  .call pRestore [v 2,v 0,v 7,v 8] 0



/-- Form a counting-sort key in the same mixed-radix order as the
ranked phase decoder. -/
def selectorLowCartesianPhaseKeyBody : Stmt :=
  .set 0 (v 0 *' v 8 +' v 1) ;;
  .set 0 (v 0 *' v 9 +' v 2) ;;
  .set 0 (v 0 *' v 10 +' v 3) ;;
  .set 0 (v 0 *' v 10 +' v 4) ;;
  .set 0 (v 0 *' v 11 +' v 5) ;;
  .set 0 (v 0 *' v 12 +' v 6) ;;
  .set 0 (v 0 *' v 12 +' v 7)



private def selectorLowPhaseKeyRowExpr (j : ℕ) : Expr := M (v 10 +' k j)

/-- Generate one counting-sort key for each authenticated request row.
The five radices are shared by all rows. -/
def selectorLowCartesianPhaseKeysBody (pKey : ℕ) : Stmt :=
  .for 8 (v 0)
    (.set 10 (v 1 +' k 8 *' v 8) ;;
     .call pKey (((List.range 8).map selectorLowPhaseKeyRowExpr) ++ ([3,4,5,6,7].map v)) 9 ;;
     .store (v 2 +' v 8) (v 9)) ;;
  .set 0 (k 0)


def selectorLowCartesianPhaseKeyOf {blocks bands masks channels shifts : ℕ}
    (p : Fin 2 × Fin blocks × Fin bands × Fin masks × Fin masks × Fin channels × Fin shifts × Fin shifts) : ℕ :=
  let c := selectorLowCartesianPhaseCopyRank channels shifts p.2.2.2.2.2
  (selectorLowCartesianPhaseRank blocks bands masks (channels*shifts^2)
    (p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,c)).val




/-- Produce the routing keys once, then group, execute, and restore the
coefficient outputs to request order. -/
def selectorLowEncodeSortPhaseBody (pKeys pSorted : ℕ) : Stmt :=
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 15 ;;
  .call pSorted [v 0,v 8,v 9,v 2,v 10,v 11,v 12,v 13,v 14] 0



/-- Route one low request after native rank decoding. The two loaded
ordinal tables determine the translation fields of its phase row. -/
def selectorLowNativePhaseRowBody : Stmt :=
  .set 10 (M (v 1 +' k 1)) ;;
  .set 11 (M (v 2 +' k 1)) ;;
  .set 12 (M (v 15)) ;;
  .set 13 (M (v 3 +' v 10 *' v 5 +' v 8)) ;;
  .set 14 (M (v 4 +' v 11 *' v 5 +' v 9)) ;;
  .store (v 0) (v 16) ;;
  .store (v 0 +' k 1) (v 6) ;;
  .store (v 0 +' k 2) (v 12) ;;
  .store (v 0 +' k 3) (v 10) ;;
  .store (v 0 +' k 4) (v 11) ;;
  .store (v 0 +' k 5) (v 7) ;;
  .store (v 0 +' k 6) (v 13) ;;
  .store (v 0 +' k 7) (v 14) ;;
  .set 0 (k 0)



/-- Decode both endpoint ranks before emitting the corresponding low
phase row. The translation tables are shared across all requests. -/
def selectorLowNativeRouteRowBody (pPair pRow : ℕ) : Stmt :=
  .call pPair [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 19 ;;
  .call pRow [v 9,v 7,v 8,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    k 0,k 0,k 0,k 0,k 0,v 17,v 18] 0


/-- Load both endpoint ranks from the packed trial request table before
dispatching the route-row emitter. -/
def selectorLowNativeRouteRowFromTableBody (pRanked : ℕ) : Stmt :=
  .call pRanked ([M (v 17 +' v 19),M (v 18 +' v 19)] ++ (List.range 17).map v) 0




private def selectorLowRouteRowArg (j : ℕ) : Expr :=
  if j = 7 then v 2 else M (v 3 +' k j)

/-- Load one packed routing request. The sweep supplies its row output
address in the native router's destination slot. -/
def selectorLowRouteRowJobBody (pRoute : ℕ) : Stmt :=
  .set 3 (v 0 +' k 20 *' v 1) ;;
  .call pRoute ((List.range 20).map selectorLowRouteRowArg) 0

def selectorLowRouteRowJobArgs (μ : ℕ → ℤ) (table row dst : ℕ) : List ℤ :=
  (List.range 20).map fun j => if j = 7 then (dst : ℤ) else μ (table+20*row+j)





/-- Generate routed phase rows and run the coefficient pipeline on those
rows. The route callback takes a single request's packed input record. -/
def selectorLowRouteEncodeSortPhaseBody (pRows pEncoded : ℕ) : Stmt :=
  .call pRows [v 15,v 1,v 0,k 8,k 0] 16 ;;
  .call pEncoded ((List.range 15).map v) 0






/-- Emit the phase row for an explicitly scheduled translation pair.
The two ordinal fields index phase copies. The coefficient reader
applies their first-accept gates to the underlying middle terms. -/
def selectorLowNativePhaseCopyRowBody : Stmt :=
  .set 9 (M (v 1 +' k 1)) ;;
  .set 10 (M (v 2 +' k 1)) ;;
  .set 11 (M (v 5)) ;;
  .store (v 0) (v 6) ;;
  .store (v 0 +' k 1) (v 3) ;;
  .store (v 0 +' k 2) (v 11) ;;
  .store (v 0 +' k 3) (v 9) ;;
  .store (v 0 +' k 4) (v 10) ;;
  .store (v 0 +' k 5) (v 4) ;;
  .store (v 0 +' k 6) (v 7) ;;
  .store (v 0 +' k 7) (v 8) ;;
  .set 0 (k 0)



/-- Emit one row for each right ordinal at a fixed left ordinal. -/
def selectorLowTranslationStripBody (pRow : ℕ) : Stmt :=
  .for 9 (v 8)
    (.call pRow [v 0 +' k 8 *' v 9,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 9] 10) ;;
  .set 0 (k 0)



/-- Enumerate the full ordered pair of translation ordinals, in the
same row-major order used by the phase copy rank. -/
def selectorLowTranslationPairsBody (pStrip : ℕ) : Stmt :=
  .for 8 (v 7)
    (.call pStrip [v 0 +' k 8 *' v 7 *' v 8,v 1,v 2,v 3,v 4,v 5,v 6,v 8,v 7] 9) ;;
  .set 0 (k 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def denseSweepArgs : List Expr := [v 3,v 4,v 1 +' (v 4 *' v 2)]

private def denseSweepLoop (p : ℕ) : Stmt :=
  .while (v 4 <' v 0) (.seq (.call p denseSweepArgs 5) (.set 4 (v 4 +' k 1)))

private theorem denseSweepLoop_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job prog : Stmt}
    {a b : State} {ready : Set ℤ} {count base width ctx : ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d prog a b t) (hProg : prog = denseSweepLoop p)
    (hSetup : a.loc 0 = count ∧ a.loc 1 = base ∧ a.loc 2 = width ∧ a.loc 3 = ctx)
    (hStart : 0 ≤ a.loc 4) (hInv : Inv a.mem)
    (hJob : ∀ {i : ℤ} {μ : ℕ → ℤ} {out : State} {work : ℕ} {live : Set ℤ},
      0 ≤ i → i < count → ready ⊆ live → Inv μ →
      Exec lim P (d+1) job ⟨frame [ctx,i,base+i*width],μ⟩ out work →
      ∃ after, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [ctx,i,base+i*width],μ⟩ out work live after ∧
        oracleLightDenseSpan after (base+i*width) width ∧ Inv out.mem)
    {live : Set ℤ} (hLive : ready ⊆ live) :
    ∃ after, OracleNativeInitializedExec lim P d prog a b t live after ∧ Inv b.mem ∧
      ∀ i : ℤ, a.loc 4 ≤ i → i < count → oracleLightDenseSpan after (base+i*width) width := by
  induction h generalizing live with
  | whileFalse hs hc =>
    cases hProg
    refine ⟨live,.whileFalse hs hc ⟨trivial,trivial⟩,hInv,?_⟩
    change ¬ _ < _ at hc
    intro i hi hEnd
    exfalso
    apply hc
    exact lt_of_le_of_lt hi (by simpa only [Expr.val,hSetup.1] using hEnd)
  | @whileTrue _ a mid _ _ _ _ _ hs hc hStep hTail _ ihTail =>
    cases hProg
    have hEnd : a.loc 4 < count := by
      change a.loc 4 < a.loc 0 at hc
      rwa [hSetup.1] at hc
    cases hStep with | seq hCall hInc =>
    cases hCall with | @call _ _ called _ _ _ _ _ hSafe hLookup hDepth hRun =>
    rw [he,Option.some.injEq] at hLookup
    subst_vars
    have hFrame : denseSweepArgs.map (·.val a) = [ctx,a.loc 4,base+a.loc 4*width] := by
      simp [denseSweepArgs,Expr.val,Op.eval,hSetup.2.1,hSetup.2.2.1,hSetup.2.2.2]
    rw [hFrame] at hRun
    obtain ⟨after,hRun',hRow,hKeep⟩ := hJob hStart hEnd hLive hInv hRun
    have hCall' := OracleNativeInitializedExec.call (x := 5) (r := live) hSafe
      (by simp [denseSweepArgs,OracleNativeExpressionReads]) he hDepth (hFrame.symm ▸ hRun')
    cases hInc with | set hIncSafe =>
    let mid : State := ⟨Function.update (Function.update a.loc 5 (called.loc 0)) 4 (a.loc 4+1),called.mem⟩
    have hNext : mid.loc 4 = a.loc 4+1 := by
      simp [mid]
    have hSetup' : mid.loc 0 = count ∧ mid.loc 1 = base ∧ mid.loc 2 = width ∧ mid.loc 3 = ctx := by
      simpa [mid,Expr.val,Op.eval,Function.update_of_ne] using hSetup
    obtain ⟨finished,hTail',hInv',hRows⟩ := ihTail rfl hSetup' (show 0 ≤ mid.loc 4 by omega) hKeep (@hJob) (hLive.trans hRun'.keeps)
    refine ⟨finished,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq hCall' (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hInv',?_⟩
    intro i hi hLt j hj hWidth
    by_cases hEq : i = a.loc 4
    · subst i
      exact hTail'.keeps (hRow j hj hWidth)
    · exact hRows i (show mid.loc 4 ≤ i by omega) hLt j hj hWidth
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hProg

/-- The native sweep initializes the exact contiguous output row for
each flat vector rank, by following the executable call sequence. -/
theorem walshDenseSweep_initialized
    {lim : Limits} {P : Program} {d t p : ℕ} {job : Stmt}
    {a b : State} {ready : Set ℤ}
    (Inv : (ℕ → ℤ) → Prop)
    (he : P[p]? = some job)
    (h : Exec lim P d (walshDenseSweepBody p) a b t)
    (hJob : ∀ {i : ℤ} {μ : ℕ → ℤ} {out : State} {work : ℕ} {live : Set ℤ},
      0 ≤ i → i < a.loc 0 → ready ⊆ live → Inv μ →
      Exec lim P (d+1) job ⟨frame [a.loc 3,i,a.loc 1+i*a.loc 2],μ⟩ out work →
      ∃ after, OracleNativeInitializedExec lim P (d+1) job
        ⟨frame [a.loc 3,i,a.loc 1+i*a.loc 2],μ⟩ out work live after ∧
        oracleLightDenseSpan after (a.loc 1+i*a.loc 2) (a.loc 2) ∧ Inv out.mem) (hInv : Inv a.mem) :
    ∃ after, OracleNativeInitializedExec lim P d (walshDenseSweepBody p) a b t ready after ∧ Inv b.mem ∧
      ∀ i : ℤ, 0 ≤ i → i < a.loc 0 → oracleLightDenseSpan after (a.loc 1+i*a.loc 2) (a.loc 2) := by
  unfold walshDenseSweepBody Stmt.for at h ⊢
  cases h with | seq hFor hOut =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hSafe =>
  cases hOut with | set hOutSafe =>
  obtain ⟨after,hLoop',hInv',hRows⟩ := denseSweepLoop_initialized Inv he hLoop rfl
      (by simp [Function.update_of_ne]) (by simp [Expr.val]) hInv hJob Set.Subset.rfl
  refine ⟨after,.seq (.seq (.set hSafe trivial) hLoop') (.set hOutSafe trivial),hInv',?_⟩
  simpa [Expr.val] using hRows

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Count a raw symbol at the selected positions of a loaded region mask. -/
def walshRegionalCountBody : Stmt :=
  .for 5 (v 2)
    (.ite (M (v 1 +' v 5) =' k 1)
      (.ite (M (v 0 +' v 5) =' v 3) (.set 4 (v 4 +' k 1)) .skip)
      .skip) ;;
  .set 0 (v 4)

def walshRegionalCountTime (len : ℕ) : ℕ := 55*len+20

def walshRegionalCount (word : ℕ → ℕ) (region : ℕ → Bool) (symbol len : ℕ) : ℕ :=
  ((Finset.range len).filter (fun j => region j = true ∧ word j = symbol)).card

theorem walshRegionalCount_succ (word : ℕ → ℕ) (region : ℕ → Bool) (symbol j : ℕ) :
    walshRegionalCount word region symbol (j+1) =
      walshRegionalCount word region symbol j + if region j = true ∧ word j = symbol then 1 else 0 := by
  simp only [walshRegionalCount,Finset.card_filter,Finset.sum_range_succ]

theorem walshRegionalCount_meets {lim : Limits} {P : Program}
    {d entry ptr mask len symbol : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (region : ℕ → Bool)
    (he : P[entry]? = some walshRegionalCountBody)
    (hRead : ∀ j < len, μ (ptr+j) = (word j : ℤ))
    (hFit : ∀ j < len, (word j : ℤ) ≤ lim.word)
    (hRegion : ∀ j < len, μ (mask+j) = walshLocatorBitWord (region j))
    (hPtr : ptr+len ≤ lim.space) (hMask : mask+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (_hSymbol : (symbol : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [ptr,mask,len,symbol] μ (walshRegionalCountTime len) (fun ret out =>
      ret = (walshRegionalCount word region symbol len : ℤ) ∧ out = μ) := by
  let state := fun j count => State.mk (frame [ptr,mask,len,symbol,count,j]) μ
  apply Meets.of_body he
  unfold walshRegionalCountBody walshRegionalCountTime
  refine Ends.next (55*len+10)
    (Ends.for (fun j σ => σ = state j (walshRegionalCount word region symbol j)) len 45
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [ptr,mask,len,symbol]) 5 0, μ⟩ : State) = state 0 0
    congr 1
    funext i
    have hframe := frame_append_zeros [↑ptr,↑mask,↑len,↑symbol] 2
    rw [Function.update_apply]
    by_cases hi : i = 5
    · subst i
      rfl
    · simpa [state,hi] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have hval := hRead j hj
    have hbit := hRegion j hj
    have hw := hFit j hj
    have hc : walshRegionalCount word region symbol j ≤ j :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hAddr (base : ℕ) : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hBitW : -lim.word ≤ walshLocatorBitWord (region j) ∧
        walshLocatorBitWord (region j) ≤ lim.word := by
      cases region j <;> simp [walshLocatorBitWord] <;> omega
    refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hbit]) (by light_time)
    · intro h
      have hr : region j = true := by
        cases hb : region j <;> simp [state,Cond.Holds,Expr.val,frame,hbit,walshLocatorBitWord,hb] at h ⊢
      refine Ends.iteLast ?_ ?_ (by light_side [state,hAddr,hval]) (by light_time)
      · intro hw'
        have hv : word j = symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hval] using hw'
        refine Ends.setTo ((walshRegionalCount word region symbol j : ℤ)+1) ?_
          (by light_side [state]) (by light_time)
        simp [state,setLocal,update_frame_setLocal,walshRegionalCount_succ,hr,hv]
      · intro hw'
        have hv : word j ≠ symbol := by
          simpa [state,Cond.Holds,Expr.val,frame,hval] using hw'
        exact Ends.skip (by simp [state,update_frame_setLocal,setLocal,walshRegionalCount_succ,hv])
    · intro h
      have hr : region j ≠ true := by
        cases hb : region j <;> simp [state,Cond.Holds,Expr.val,frame,hbit,walshLocatorBitWord,hb] at h ⊢
      exact Ends.skip (by simp [state,update_frame_setLocal,setLocal,walshRegionalCount_succ,hr])
  · rintro _ _ rfl
    have hc : walshRegionalCount word region symbol len ≤ len :=
      (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    exact Ends.setTo (walshRegionalCount word region symbol len) ⟨rfl,rfl⟩ (by light_side [state]) (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time

/-- Match the numeric mask-and-symbol count to the regional rare-set
intersection used by the mathematical crop. -/
theorem walshRegionalCount_eq_card {len alphabet : ℕ}
    (word : Fin len → Fin alphabet) (symbol : Fin alphabet) (sites : Finset (Fin len)) :
    walshRegionalCount (fun j => if hj : j < len then (word ⟨j,hj⟩).val else 0)
      (fun j => if hj : j < len then decide (⟨j,hj⟩ ∈ sites) else false) symbol.val len =
      ((Finset.univ.filter (fun j => word j = symbol)) ∩ sites).card := by
  classical
  unfold walshRegionalCount
  have hSet : ((Finset.univ.filter (fun j => word j = symbol)) ∩ sites) =
      Finset.univ.filter (fun j => word j = symbol ∧ j ∈ sites) := by
    ext j
    simp
  rw [hSet,Finset.card_filter,Finset.card_filter]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.val_eq_val,and_comm]

/-- Test the normal and opposite rare caps against the same loaded
physical region. The two operand orientations can pass different caps. -/
def walshRegionalCapBody (pCount : ℕ) : Stmt :=
  .call pCount [v 0,v 2,v 3,k 3] 6 ;;
  .call pCount [v 1,v 2,v 3,k 2] 7 ;;
  .ite (v 4 <' v 6) (.set 0 (k 0))
    (.ite (v 5 <' v 7) (.set 0 (k 0)) (.set 0 (k 1)))

def walshRegionalCapTime (len : ℕ) : ℕ := 2*walshRegionalCountTime len+65


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Polynomial

/-- Assemble one scalar request/copy pair from matched side reads. -/
noncomputable def selectorLowPairedScalarPhaseRead {R : Type*} [CommRing R]
    (sites cutoff channelSize : ℕ) (read : Bool → ℕ → R) : R :=
  ∑ degree ∈ Finset.range cutoff,
    if channelSize ≤ degree then
      (lowRunResidualWeight sites degree cutoff : R) *
        ∑ i ∈ Finset.range (degree-channelSize+1),
          read false i * read true (degree-channelSize-i)
    else 0

open Classical in
theorem selectorLowPairedScalarPhaseRead_sum {R : Type*} [CommRing R] {M k : ℕ}
    (factors : LowRunFactors R M k) (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M)) :
    lowRunNumerator factors cutoff =
      ∑ channel ∈ lowRunChannels M cutoff,
        selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M)) cutoff channel.card
          (fun side i => (lowRunChannelPolynomial side
            (if side then factors.right else factors.left) channel).coeff i) := by
  rw [lowRunNumerator_eq factors cutoff hc]
  unfold selectorLowPairedScalarPhaseRead
  rw [Finset.sum_comm (s := lowRunChannels M cutoff)]
  apply Finset.sum_congr rfl
  intro degree hd
  have hdr := Finset.mem_range.mp hd
  rw [lowRunResidualPolynomial_coeff_sum factors degree cutoff hdr,Finset.mul_sum,← Finset.sum_filter]
  have hSet : (lowRunChannels M cutoff).filter (fun s => s.card ≤ degree) =
      (Finset.univ : Finset (LowRunSite M)).powerset.filter (fun s => s.card ≤ degree) := by
    ext s
    simp only [lowRunChannels,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
    exact ⟨And.right,fun hs => ⟨hs.trans_lt hdr,hs⟩⟩
  rw [hSet]
  rfl

open Classical in
/-- Restore the two scalar outputs of each copy to their common key and
contract complementary degrees. Only materialized channel degrees are read. -/
theorem selectorLowScalarTranslationIncidence_packed
    {R : Type*} [CommRing R] {M k shiftsL shiftsR copies : ℕ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors R M k)
    (cutoff : ℕ) (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (read : Fin copies → Bool → ℕ → R)
    (hRead : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      read (rank w) side i = (lowRunChannelPolynomial side
        (if side then f.right else f.left) w.1.val).coeff i) :
    (∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff) =
      ∑ c : Fin copies, selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M))
        cutoff (rank.symm c).1.val.card (read c) := by
  let T (i : Fin shiftsL) (j : Fin shiftsR) (channel : Finset (LowRunSite M)) :=
    selectorLowPairedScalarPhaseRead (Fintype.card (LowRunSite M)) cutoff channel.card
      (fun side d => (lowRunChannelPolynomial side
        (if side then (factors i j).right else (factors i j).left) channel).coeff d)
  let channels := lowRunChannels M cutoff
  simp_rw [selectorLowPairedScalarPhaseRead_sum _ cutoff hc]
  calc
    _ = ∑ i : Fin shiftsL, ∑ channel ∈ channels, ∑ j : Fin shiftsR, T i j channel := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ channel ∈ channels, ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, T i j channel :=
      Finset.sum_comm
    _ = ∑ w : (↥channels) × Fin shiftsL × Fin shiftsR, T w.2.1 w.2.2 w.1.val := by
      simp only [Fintype.sum_prod_type]
      exact (Finset.sum_coe_sort channels (fun channel => ∑ i : Fin shiftsL,
        ∑ j : Fin shiftsR, T i j channel)).symm
    _ = _ := by
      apply Fintype.sum_equiv rank
      intro w
      rw [Equiv.symm_apply_apply]
      unfold T selectorLowPairedScalarPhaseRead
      apply Finset.sum_congr rfl
      intro degree hd
      by_cases hCard : w.1.val.card ≤ degree
      · rw [if_pos hCard,if_pos hCard]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hi := Finset.mem_range.mp hi
        have hd := Finset.mem_range.mp hd
        have hf : i < cutoff-w.1.val.card := by omega
        have ht : degree-w.1.val.card-i < cutoff-w.1.val.card := by omega
        rw [hRead w false i hf,hRead w true (degree-w.1.val.card-i) ht]
      · rw [if_neg hCard,if_neg hCard]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- The two restored operands are both in increasing degree order.
At target degree count−1, the right address therefore runs backwards. -/
def selectorLowAntiDiagonalDotBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2) (.set 3 (v 3 +' M (v 0 +' v 4) *' M (v 1 -' v 4))) ;;
  .set 0 (v 3)

def selectorLowAntiDiagonalDotTime (count : ℕ) : ℕ := 48*count+25

theorem selectorLowAntiDiagonalDot_meets
    {lim : Limits} {P : Program} {d entry left rightLast count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowAntiDiagonalDotBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLeft : left+count ≤ lim.space) (hRight : rightLast < lim.space)
    (hCount : count ≤ rightLast+1)
    (hInputs : ∀ i < count, |μ (left+i)| ≤ lim.word ∧ |μ (rightLast-i)| ≤ lim.word)
    (hAcc : (∑ i ∈ Finset.range count, |μ (left+i)*μ (rightLast-i)|) ≤ lim.word) :
    Meets lim P entry d [left,rightLast,count] μ (selectorLowAntiDiagonalDotTime count)
      (fun ret out => ret = ∑ i ∈ Finset.range count, μ (left+i)*μ (rightLast-i) ∧ out = μ) := by
  let term (j : ℕ) := μ (left+j)*μ (rightLast-j)
  let total (j : ℕ) := ∑ i ∈ Finset.range j, term i
  have hTotal (j : ℕ) (hj : j ≤ count) : |total j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (term i))).trans hAcc)
  have hTerm (j : ℕ) (hj : j < count) : |term j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (term i)) (Finset.mem_range.mpr hj)).trans hAcc
  have hCountWord : (count : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [left,rightLast,count,total j,j],μ⟩
  apply Meets.of_body he
  unfold selectorLowAntiDiagonalDotBody selectorLowAntiDiagonalDotTime
  light_set (0 : ℤ)
  refine Ends.next (48*count+10)
    ((Ends.for (Q := Inv count) Inv count 38 ?_ ?_ ?_ ?_ hCountWord ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv,total,update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    have hL : ((left : ℤ)+(j : ℤ)).toNat = left+j := by omega
    have hR : ((rightLast : ℤ)-(j : ℤ)).toNat = rightLast-j := by omega
    have hStep : total (j+1) = total j + μ (left+j)*μ (rightLast-j) := Finset.sum_range_succ _ _
    obtain ⟨hl,hr⟩ := hInputs j hj
    have hlW := abs_le.mp hl
    have hrW := abs_le.mp hr
    have hsum0 := abs_le.mp (hTotal j hj.le)
    have hsum1 := abs_le.mp (hTotal (j+1) (by omega))
    have ht := abs_le.mp (hTerm j hj)
    dsimp only [term] at ht
    light_set (total (j+1)) using hStep,hL,hR,term
    simp [Inv,update_frame_setLocal,setLocal]
  · exact fun _ _ h => h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hw := abs_le.mp (hTotal count le_rfl)
    exact Ends.setTo (total count) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Contract the rows of one translated channel; the supplied weight
base points directly at the first surviving residual weight. -/
def selectorLowMatchedScalarCopyBody (pDot : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 2)
    (.call pDot [v 0,v 1 +' v 5,v 5 +' k 1] 6 ;;
     .set 4 (v 4 +' M (v 3 +' v 5) *' v 6)) ;;
  .set 0 (v 4)

def selectorLowMatchedScalarCopyTime (len : ℕ) : ℕ :=
  len*(selectorLowAntiDiagonalDotTime len+75)+25

def selectorLowMatchedScalarCopySum (μ : ℕ → ℤ) (left right weights len : ℕ) : ℤ :=
  ∑ j ∈ Finset.range len, μ (weights+j) *
    ∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+(j-i))

theorem selectorLowMatchedScalarCopy_meets
    {lim : Limits} {P : Program} {d entry pDot left right weights len : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hL : left+len ≤ lim.space) (hR : right+len ≤ lim.space) (hW : weights+len ≤ lim.space)
    (hRead : ∀ i < len, |μ (left+i)| ≤ lim.word ∧ |μ (right+i)| ≤ lim.word ∧
      |μ (weights+i)| ≤ lim.word)
    (hDotFit : ∀ j < len, (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range len, |μ (weights+j)| *
      (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|)) ≤ lim.word) :
    Meets lim P entry d [left,right,len,weights] μ (selectorLowMatchedScalarCopyTime len)
      (fun ret out => ret = selectorLowMatchedScalarCopySum μ left right weights len ∧ out = μ) := by
  let dot (j : ℕ) := ∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+(j-i))
  let absDot (j : ℕ) := ∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|
  let term (j : ℕ) := μ (weights+j)*dot j
  let bound (j : ℕ) := |μ (weights+j)| * absDot j
  let total (j : ℕ) := ∑ t ∈ Finset.range j, term t
  have hAbs (j : ℕ) : |dot j| ≤ absDot j := Finset.abs_sum_le_sum_abs _ _
  have hBD (j : ℕ) : 0 ≤ bound j :=
    mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hTerm (j : ℕ) : |term j| ≤ bound j := by
    dsimp [term,bound]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hAbs j) (abs_nonneg _)
  have hTotal (j : ℕ) (hj : j ≤ len) : |total j| ≤ lim.word := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _ => hTerm i)).trans
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hj)
      (fun i _ _ => hBD i)).trans hAcc
  have hEach (j : ℕ) (hj : j < len) : |term j| ≤ lim.word :=
    (hTerm j).trans ((Finset.single_le_sum (fun i _ => hBD i) (Finset.mem_range.mpr hj)).trans hAcc)
  let Inv (j : ℕ) (σ : State) := ∃ scratch : ℤ,
    σ = ⟨frame [left,right,len,weights,total j,j,scratch],μ⟩
  have hLen : (len : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowMatchedScalarCopyBody selectorLowMatchedScalarCopyTime
  light_set 0
  refine Ends.next (len*(selectorLowAntiDiagonalDotTime len+75)+10)
    (Ends.for Inv len (selectorLowAntiDiagonalDotTime len+65) ?_ ?_ ?_ ?_ hLen ?_) ?_
  · refine ⟨0,?_⟩
    simp only [total,Finset.range_zero,Finset.sum_empty,update_frame_setLocal,setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑left,↑right,↑len,↑weights,0,0] 1).symm
  · rintro j σ hj _ ⟨scratch,rfl⟩
    have hIndex (i : ℕ) (hi : i < j+1) : right+j-i = right+(j-i) := by omega
    have hAbsEq : (∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+j-i)|) = absDot j :=
      Finset.sum_congr rfl (fun i hi => by rw [hIndex i (Finset.mem_range.mp hi)])
    have hDotEq : (∑ i ∈ Finset.range (j+1), μ (left+i)*μ (right+j-i)) = dot j :=
      Finset.sum_congr rfl (fun i hi => by rw [hIndex i (Finset.mem_range.mp hi)])
    have hDotRun := selectorLowAntiDiagonalDot_meets (d := d+1) (μ := μ)
      (left := left) (rightLast := right+j) (count := j+1) hDot hSpace
      (by omega) (by omega) (by omega)
      (fun i hi => ⟨(hRead i (by omega)).1,by rw [hIndex i hi]; exact (hRead (j-i) (by omega)).2.1⟩)
      (hAbsEq.trans_le (hDotFit j hj))
    have hDot' : Meets lim P pDot (d+1) [left,((right+j : ℕ) : ℤ),((j+1 : ℕ) : ℤ)] μ
        (selectorLowAntiDiagonalDotTime len) (fun ret mem => ret = dot j ∧ mem = μ) :=
      hDotRun.mono (by unfold selectorLowAntiDiagonalDotTime; omega)
        (fun _ _ h => ⟨h.1.trans hDotEq,h.2⟩)
    have hD : |dot j| ≤ lim.word := (hAbs j).trans (hDotFit j hj)
    have hWeight := (hRead j hj).2.2
    have hWord0 := abs_le.mp (hTotal j hj.le)
    have hWord1 := abs_le.mp (hTotal (j+1) (by omega))
    have hTerm' := abs_le.mp (hEach j hj)
    dsimp only [term] at hTerm'
    have hStep : total (j+1) = total j + μ (weights+j)*dot j := Finset.sum_range_succ _ _
    have hMem : μ ((weights : ℤ)+(j : ℤ)).toNat = μ (weights+j) := by
      rw [← Nat.cast_add,Int.toNat_natCast]
    light_call hDot' using Inv,Nat.cast_add with ret mem hPost
    obtain ⟨hRet,rfl⟩ := hPost
    change ret = dot j at hRet
    subst ret
    light_set (total (j+1)) using hStep,hMem
    refine ⟨rfl,dot j,?_⟩
    simp [update_frame_setLocal,setLocal]
  · rintro _ _ ⟨scratch,rfl⟩
    have hw := abs_le.mp (hTotal len le_rfl)
    exact Ends.setTo (total len) ⟨rfl,rfl⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨scratch,rfl⟩
    light_side
  · light_time
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Left and right coefficients of each restored copy share a pair of
adjacent width-cutoff rows. Smaller channels leave trailing cells unused. -/
def selectorLowMatchedScalarBatchBody (pCopy : ℕ) : Stmt :=
  .set 6 (k 0) ;;
  .for 7 (v 2)
    (.set 8 (v 0 +' k 2 *' v 7 *' v 1) ;;
     .set 9 (M (v 4 +' v 7)) ;;
     .call pCopy [v 8,v 8 +' v 3,v 1 -' v 9,v 5 +' v 9] 10 ;;
     .set 6 (v 6 +' v 10)) ;;
  .set 0 (v 6)

def selectorLowMatchedScalarBatchTime (copies cutoff : ℕ) : ℕ :=
  copies*(selectorLowMatchedScalarCopyTime cutoff+80)+25

def selectorLowScalarMatchedRow (rows cutoff copy : ℕ) (side : Bool) : ℕ :=
  rows+2*copy*cutoff+(if side then cutoff else 0)

theorem selectorLowMatchedScalarBatch_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies sizes weights : ℕ}
    {μ : ℕ → ℤ} (card : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*copies*cutoff ≤ lim.space)
    (hSizes : sizes+copies ≤ lim.space) (hWeights : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hRead : ∀ j < copies, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ lim.word ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ lim.word ∧
      |μ (weights+card j+i)| ≤ lim.word)
    (hDotFit : ∀ j < copies, ∀ t < cutoff-card j,
      (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
        μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|) ≤ lim.word)
    (hCopyFit : ∀ j < copies,
      (∑ t ∈ Finset.range (cutoff-card j), |μ (weights+card j+t)| *
        (∑ i ∈ Finset.range (t+1), |μ (selectorLowScalarMatchedRow rows cutoff j false+i)*
          μ (selectorLowScalarMatchedRow rows cutoff j true+(t-i))|)) ≤ lim.word)
    (hAcc : (∑ j ∈ Finset.range copies, |selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)|) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies cutoff) (fun ret out =>
        ret = (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
          (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
          (weights+card j) (cutoff-card j)) ∧ out = μ) := by
  let L (j : ℕ) := selectorLowScalarMatchedRow rows cutoff j false
  let R (j : ℕ) := selectorLowScalarMatchedRow rows cutoff j true
  let value (j : ℕ) := selectorLowMatchedScalarCopySum μ (L j) (R j) (weights+card j) (cutoff-card j)
  let total (j : ℕ) := ∑ t ∈ Finset.range j, value t
  have hTotal (j : ℕ) (hj : j ≤ copies) : |total j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (value i))).trans hAcc)
  have hValue (j : ℕ) (hj : j < copies) : |value j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (value i)) (Finset.mem_range.mpr hj)).trans hAcc
  let Inv (j : ℕ) (σ : State) := ∃ a b c : ℤ,
    σ = ⟨frame [rows,cutoff,copies,cutoff,sizes,weights,total j,j,a,b,c],μ⟩
  have hCopies : (copies : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowMatchedScalarBatchBody selectorLowMatchedScalarBatchTime
  light_set 0
  refine Ends.next (copies*(selectorLowMatchedScalarCopyTime cutoff+80)+10)
    (Ends.for Inv copies (selectorLowMatchedScalarCopyTime cutoff+70) ?_ ?_ ?_ ?_ hCopies ?_) ?_
  · refine ⟨0,0,0,?_⟩
    simp only [total,Finset.range_zero,Finset.sum_empty,update_frame_setLocal,setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑rows,↑cutoff,↑copies,↑cutoff,↑sizes,↑weights,0,0] 3).symm
  · rintro j σ hj _ ⟨a,b,c,rfl⟩
    obtain ⟨hC,hCell⟩ := hCard j hj
    have hStep := Nat.mul_le_mul_right cutoff (show 2*j+2 ≤ 2*copies by omega)
    rw [Nat.add_mul] at hStep
    have hCpos : 0 < cutoff := by omega
    have hProd : 2*j ≤ 2*j*cutoff := Nat.le_mul_of_pos_right _ hCpos
    have hL' : L j = rows+2*j*cutoff := by rfl
    have hR' : R j = L j+cutoff := by rfl
    have hFit : R j+cutoff ≤ lim.space := by omega
    have hProdFit : (2 : ℤ)*(j : ℤ) ≤ lim.word := by omega
    have hMulFit : (2 : ℤ)*(j : ℤ)*cutoff ≤ lim.word := by
      have h : 2*j*cutoff ≤ lim.space := by omega
      exact (by exact_mod_cast h : (2 : ℤ)*(j : ℤ)*cutoff ≤ lim.space).trans hSpace
    have hMulNonneg : 0 ≤ (2 : ℤ)*(j : ℤ)*cutoff := by positivity
    have hAddrFit : (rows : ℤ)+2*(j : ℤ)*cutoff ≤ lim.word := by
      have h : rows+2*j*cutoff ≤ lim.space := by omega
      exact (by exact_mod_cast h : (rows : ℤ)+2*(j : ℤ)*cutoff ≤ lim.space).trans hSpace
    have hCast : ((sizes : ℤ)+(j : ℤ)).toNat = sizes+j := by omega
    have hCutCast : ((cutoff-card j : ℕ) : ℤ) = (cutoff : ℤ)-card j :=
      Nat.cast_sub (by omega)
    have hCall := selectorLowMatchedScalarCopy_meets (d := d+1) (μ := μ)
      hCopy hDot (by omega) hSpace
      (by omega : L j+(cutoff-card j) ≤ lim.space)
      (by omega : R j+(cutoff-card j) ≤ lim.space)
      (by omega : weights+card j+(cutoff-card j) ≤ lim.space)
      (hRead j hj) (hDotFit j hj) (hCopyFit j hj)
    have hCall' := hCall.mono
      (by
        unfold selectorLowMatchedScalarCopyTime selectorLowAntiDiagonalDotTime
        gcongr
        all_goals omega : _ ≤ selectorLowMatchedScalarCopyTime cutoff)
      (fun _ _ h => h)
    have hValueFit := abs_le.mp (hValue j hj)
    have hTotal0 := abs_le.mp (hTotal j hj.le)
    have hTotal1 := abs_le.mp (hTotal (j+1) (by omega))
    have hStep' : total (j+1) = total j+value j := Finset.sum_range_succ _ _
    light_set (L j : ℤ) using Inv,hL',Nat.cast_add,Nat.cast_mul
    light_set (card j : ℤ) using hCell,hCast
    light_call hCall' using Nat.cast_add,hR',hCutCast with ret mem hPost
    obtain ⟨hRet,rfl⟩ := hPost
    change ret = value j at hRet
    subst ret
    light_set (total (j+1)) using hStep'
    refine ⟨rfl,(L j : ℤ),(card j : ℤ),value j,?_⟩
    simp [update_frame_setLocal,setLocal]
  · rintro _ _ ⟨a,b,c,rfl⟩
    have hw := abs_le.mp (hTotal copies le_rfl)
    exact Ends.setTo (total copies) ⟨rfl,rfl⟩ (by light_side) (by light_time)
  · rintro _ _ _ _ ⟨a,b,c,rfl⟩
    light_side
  · light_time
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Polynomial

/-- The first accepting shift is defined at each original middle word. -/
def selectorLowMiddleShiftOrdinal {M : ℕ} (shifts : List (Fin M → ZMod 2))
    (accept : (Fin M → Bool) → (Fin M → ZMod 2) → Bool)
    (cover : ∀ q, ∃ t ∈ shifts, accept q t = true) (q : Fin M → Bool) : Fin shifts.length :=
  ⟨walshTranslationOrdinal shifts accept q, by
    obtain ⟨t,ht,hAccept⟩ := cover q
    exact List.findIdx_lt_length_of_exists ⟨t,ht,hAccept⟩⟩



open Classical in
/-- A channel copy contributes every needed split degree and cyclic
coefficient. The formal degree rule is independent of the middle
translation assignment. -/
noncomputable def selectorLowTranslationChannelRead {q M k : ℕ} [NeZero q]
    (factors : LowRunFactors (AddMonoidAlgebra ℤ (ZMod q)) M k)
    (cutoff : ℕ) (ell : ZMod q) (channel : Finset (LowRunSite M)) : ℤ :=
  ∑ degree ∈ Finset.range cutoff,
    if channel.card ≤ degree then
      lowRunResidualWeight (Fintype.card (LowRunSite M)) degree cutoff *
        ∑ i ∈ Finset.range (degree-channel.card+1),
          ∑ u : ZMod q,
            ((lowRunChannelPolynomial false factors.left channel).coeff i).coeff u *
              ((lowRunChannelPolynomial true factors.right channel).coeff (degree-channel.card-i)).coeff (ell-u)
    else 0



/-- Read both sides at one packed phase-copy key and multiply the matched
entries before summing. The side coordinate belongs to storage and
execution, but the product uses a common phase-copy coordinate. -/
noncomputable def selectorLowPairedPhaseRead {q : ℕ} [NeZero q]
    (sites cutoff channelSize : ℕ) (ell : ZMod q)
    (read : Bool → ℕ → ZMod q → ℤ) : ℤ :=
  ∑ degree ∈ Finset.range cutoff,
    if channelSize ≤ degree then
      lowRunResidualWeight sites degree cutoff *
        ∑ i ∈ Finset.range (degree-channelSize+1),
          ∑ u : ZMod q, read false i u * read true (degree-channelSize-i) (ell-u)
    else 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Inside each copy the scalar jobs follow the canonical residues. -/
def selectorLowCyclicJobRank (copies q : ℕ) [NeZero q] :
    Fin copies × ZMod q ≃ Fin (copies*q) :=
  (Equiv.prodCongr (Equiv.refl _) (ZMod.finEquiv q).toEquiv.symm).trans finProdFinEquiv



/-- Wrap once when the requested residue precedes the left residue. -/
def selectorLowCyclicComplementBody : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (v 2 -' (v 1 -' v 0))) (.set 0 (v 0 -' v 1))



/-- Fetch the right coefficient in a degree row stored by cyclic residue. -/
def selectorLowCyclicRightReadBody (pComplement : ℕ) : Stmt :=
  .call pComplement [v 1,v 2,v 3] 4 ;;
  .set 0 (M (v 0 +' v 4))



/-- Copy a fixed residue down the strided degree rows. -/
def selectorLowCyclicDegreeCopyBody : Stmt :=
  .for 4 (v 3) (.store (v 1 +' v 4) (M (v 0 +' v 2 *' v 4))) ;;
  .set 0 (k 0)


/-- Place the two selected residue columns in adjacent padded rows. -/
def selectorLowCyclicDegreePairBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 2,v 3,v 4] 6 ;;
  .call pCopy [v 1,v 2 +' v 5,v 3,v 4] 0


/-- Select the complementary residue and materialize both degree rows. -/
def selectorLowCyclicDegreePrepareBody (pComplement pPair : ℕ) : Stmt :=
  .call pComplement [v 3,v 4,v 5] 8 ;;
  .call pPair [v 0 +' v 4,v 1 +' v 8,v 2,v 5,v 6,v 7] 0



/-- Materialize every residue of one copy in the contraction batch layout. -/
def selectorLowCyclicDegreeSweepBody (pPrepare : ℕ) : Stmt :=
  .for 7 (v 4)
    (.call pPrepare [v 0,v 1,v 2 +' k 2 *' v 6 *' v 7,v 3,v 7,v 4,v 5,v 6] 8) ;;
  .set 0 (k 0)


/-- Launch each copy with its source descriptor and its own output block. -/
def selectorLowCyclicCopyBatchBody (pCopy : ℕ) : Stmt :=
  .for 4 (v 0)
    (.call pCopy [v 1,v 4,v 2 +' v 3 *' v 4] 5) ;;
  .set 0 (k 0)


/-- Load the common cyclic fields and one copy's source descriptor. -/
def selectorLowCyclicCopyLoadBody (pSweep : ℕ) : Stmt :=
  .set 3 (v 0 +' k 3 +' k 3 *' v 1) ;;
  .call pSweep [M (v 3),M (v 3 +' k 1),v 2,M (v 0),M (v 0 +' k 1),
    M (v 3 +' k 2),M (v 0 +' k 2)] 0





/-- Prepare and contract a complete cyclic request in one RAM entry. -/
def selectorLowCyclicReadoutBody (pSizes pBatch pContract : ℕ) : Stmt :=
  .call pSizes [v 0,v 1,v 6,v 8] 9 ;;
  .call pBatch [v 0,v 1,v 2,v 3] 8 ;;
  .call pContract [v 2,v 4,v 5,v 4,v 6,v 7] 0


/-- The contraction indexes a size word for each residue job. Store the
same channel cardinality throughout one copy's residue strip. -/
def selectorLowCyclicSizeStripBody : Stmt :=
  .set 4 (v 2 -' v 3) ;;
  .for 5 (v 1) (.store (v 0 +' v 5) (v 4)) ;;
  .set 0 (k 0)


/-- Read the degree length from the same descriptor as the row
preparer and write the corresponding contraction size strip. -/
def selectorLowCyclicSizeLoadBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 2,M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 5 +' k 3 *' v 1)] 0




/-- The stored weight at degree channelSize+t applies to the
anti-diagonal t in the two restored coefficient rows. -/
theorem selectorLowMatchedScalarCopySum_eq {μ : ℕ → ℤ}
    {left right weights sites cutoff channelSize : ℕ}
    (read : Bool → ℕ → ℤ)
    (hWeights : ∀ d < cutoff, μ (weights+d) = lowRunResidualWeight sites d cutoff)
    (hLeft : ∀ i < cutoff-channelSize, μ (left+i) = read false i)
    (hRight : ∀ i < cutoff-channelSize, μ (right+i) = read true i) :
    selectorLowMatchedScalarCopySum μ left right (weights+channelSize) (cutoff-channelSize) =
      selectorLowPairedScalarPhaseRead sites cutoff channelSize read := by
  unfold selectorLowPairedScalarPhaseRead selectorLowMatchedScalarCopySum
  rw [← Finset.sum_filter]
  have hSet : (Finset.range cutoff).filter (channelSize ≤ ·) = Finset.Ico channelSize cutoff := by
    ext d
    simp [and_comm]
  rw [hSet,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' := Finset.mem_range.mp ht
  rw [Nat.add_assoc,hWeights _ (by omega),show channelSize+t-channelSize = t by omega]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [hLeft _ (by omega),hRight _ (by omega)]

open Classical in
/-- Bind the restored adjacent rows to the mathematical copy inventory
and obtain exactly the translated low numerator of one native request. -/
theorem selectorLowMatchedScalarBatch_numerator_eq
    {M k shiftsL shiftsR copies rows cutoff weights : ℕ} {μ : ℕ → ℤ}
    (factors : Fin shiftsL → Fin shiftsR → LowRunFactors ℤ M k)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (rank : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR ≃ Fin copies)
    (card : ℕ → ℕ)
    (hCard : ∀ c : Fin copies, card c.val = (rank.symm c).1.val.card)
    (hWeights : ∀ d < cutoff, μ (weights+d) =
      lowRunResidualWeight (Fintype.card (LowRunSite M)) d cutoff)
    (hRows : ∀ (w : (↥(lowRunChannels M cutoff)) × Fin shiftsL × Fin shiftsR)
      (side : Bool) (i : ℕ), i < cutoff-w.1.val.card →
      let f := factors w.2.1 w.2.2
      μ (selectorLowScalarMatchedRow rows cutoff (rank w).val side+i) =
        (lowRunChannelPolynomial side (if side then f.right else f.left) w.1.val).coeff i) :
    (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
      (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
      (weights+card j) (cutoff-card j)) =
      ∑ i : Fin shiftsL, ∑ j : Fin shiftsR, lowRunNumerator (factors i j) cutoff := by
  let read (c : Fin copies) (side : Bool) (i : ℕ) :=
    μ (selectorLowScalarMatchedRow rows cutoff c.val side+i)
  rw [selectorLowScalarTranslationIncidence_packed factors cutoff hc rank read hRows,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro c _
  rw [hCard c]
  exact selectorLowMatchedScalarCopySum_eq (read c) hWeights (fun _ _ => rfl) (fun _ _ => rfl)


/-- Bound the absolute product sum for one anti-diagonal. -/
theorem selectorLowMatchedScalarDotAbs_le
    {μ : ℕ → ℤ} {left right degree : ℕ} {coeffBound : ℤ}
    (hCoeff : 0 ≤ coeffBound)
    (hInput : ∀ i ≤ degree, |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound) :
    (∑ i ∈ Finset.range (degree+1), |μ (left+i)*μ (right+(degree-i))|) ≤
      ((degree+1 : ℕ) : ℤ)*coeffBound^2 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range (degree+1), coeffBound^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hil := Finset.mem_range.mp hi
      rw [abs_mul,pow_two]
      exact mul_le_mul (hInput i (by omega)).1
        (hInput (degree-i) (Nat.sub_le ..)).2 (abs_nonneg _) hCoeff
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Uniform coefficient and weight bounds control every intermediate
weighted anti-diagonal sum. -/
theorem selectorLowMatchedScalarCopyAbs_le
    {μ : ℕ → ℤ} {left right weights len : ℕ} {coeffBound weightBound : ℤ}
    (hCoeff : 0 ≤ coeffBound) (hWeight : 0 ≤ weightBound)
    (hInputs : ∀ i < len,
      |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound ∧ |μ (weights+i)| ≤ weightBound) :
    (∑ j ∈ Finset.range len, |μ (weights+j)| *
      ∑ i ∈ Finset.range (j+1), |μ (left+i)*μ (right+(j-i))|) ≤
      (len : ℤ)^2*weightBound*coeffBound^2 := by
  calc
    _ ≤ ∑ _j ∈ Finset.range len, (len : ℤ)*weightBound*coeffBound^2 := by
      apply Finset.sum_le_sum
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      have hDot := selectorLowMatchedScalarDotAbs_le (μ := μ) (left := left)
        (right := right) (degree := j) hCoeff
        (fun i hi => ⟨(hInputs i (by omega)).1,(hInputs i (by omega)).2.1⟩)
      have hDot' := hDot.trans (mul_le_mul_of_nonneg_right
        (show ((j+1 : ℕ) : ℤ) ≤ len by exact_mod_cast Nat.succ_le_of_lt hjlt) (sq_nonneg _))
      have h := mul_le_mul (hInputs j hjlt).2.2 hDot' (Finset.sum_nonneg fun _ _ => abs_nonneg _) hWeight
      convert h using 1 <;> ring
    _ = _ := by simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]; ring

theorem selectorLowMatchedScalarCopySum_abs_le
    {μ : ℕ → ℤ} {left right weights len : ℕ} {coeffBound weightBound : ℤ}
    (hCoeff : 0 ≤ coeffBound) (hWeight : 0 ≤ weightBound)
    (hInputs : ∀ i < len,
      |μ (left+i)| ≤ coeffBound ∧ |μ (right+i)| ≤ coeffBound ∧ |μ (weights+i)| ≤ weightBound) :
    |selectorLowMatchedScalarCopySum μ left right weights len| ≤
      (len : ℤ)^2*weightBound*coeffBound^2 := by
  unfold selectorLowMatchedScalarCopySum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (selectorLowMatchedScalarCopyAbs_le hCoeff hWeight hInputs)
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)

/-- Supply the RAM batch's arithmetic preconditions from uniform input
bounds and budgets for a full-width row and the final accumulator. -/
theorem selectorLowMatchedScalarBatch_uniform_meets
    {lim : Limits} {P : Program} {d entry pCopy pDot rows cutoff copies sizes weights : ℕ}
    {μ : ℕ → ℤ} (card : ℕ → ℕ) (B W : ℤ)
    (he : P[entry]? = some (selectorLowMatchedScalarBatchBody pCopy))
    (hCopy : P[pCopy]? = some (selectorLowMatchedScalarCopyBody pDot))
    (hDot : P[pDot]? = some selectorLowAntiDiagonalDotBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRows : rows+2*copies*cutoff ≤ lim.space)
    (hSizes : sizes+copies ≤ lim.space) (hWeights : weights+cutoff ≤ lim.space)
    (hCard : ∀ j < copies, card j < cutoff ∧ μ (sizes+j) = (card j : ℤ))
    (hB : 0 ≤ B) (hW : 0 ≤ W) (hBW : B ≤ lim.word) (hWW : W ≤ lim.word)
    (hRead : ∀ j < copies, ∀ i < cutoff-card j,
      |μ (selectorLowScalarMatchedRow rows cutoff j false+i)| ≤ B ∧
      |μ (selectorLowScalarMatchedRow rows cutoff j true+i)| ≤ B ∧
      |μ (weights+card j+i)| ≤ W)
    (hDotWord : (cutoff : ℤ)*B^2 ≤ lim.word)
    (hCopyWord : (cutoff : ℤ)^2*W*B^2 ≤ lim.word)
    (hBatchWord : (copies : ℤ)*((cutoff : ℤ)^2*W*B^2) ≤ lim.word) :
    Meets lim P entry d [rows,cutoff,copies,cutoff,sizes,weights] μ
      (selectorLowMatchedScalarBatchTime copies cutoff) (fun ret out =>
        ret = (∑ j ∈ Finset.range copies, selectorLowMatchedScalarCopySum μ
          (selectorLowScalarMatchedRow rows cutoff j false) (selectorLowScalarMatchedRow rows cutoff j true)
          (weights+card j) (cutoff-card j)) ∧ out = μ) := by
  have hPoly (j : ℕ) :
      ((cutoff-card j : ℕ) : ℤ)^2*W*B^2 ≤ (cutoff : ℤ)^2*W*B^2 := by
    have ht : ((cutoff-card j : ℕ) : ℤ) ≤ cutoff := by exact_mod_cast Nat.sub_le cutoff (card j)
    gcongr
  refine selectorLowMatchedScalarBatch_meets card he hCopy hDot hDepth hSpace hRows hSizes hWeights
    hCard (fun j hj i hi => ?_) (fun j hj t ht => ?_) (fun j hj => ?_) ?_
  · obtain ⟨hL,hR,hWt⟩ := hRead j hj i hi
    exact ⟨hL.trans hBW,hR.trans hBW,hWt.trans hWW⟩
  · refine (selectorLowMatchedScalarDotAbs_le hB (fun i hi => ?_)).trans
      ((mul_le_mul_of_nonneg_right ?_ (sq_nonneg B)).trans hDotWord)
    · have h := hRead j hj i (by omega)
      exact ⟨h.1,h.2.1⟩
    · exact_mod_cast (show t+1 ≤ cutoff by omega)
  · exact (selectorLowMatchedScalarCopyAbs_le hB hW (hRead j hj)).trans
      ((hPoly j).trans hCopyWord)
  · calc
      _ ≤ ∑ _j ∈ Finset.range copies, (cutoff : ℤ)^2*W*B^2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (selectorLowMatchedScalarCopySum_abs_le hB hW (hRead j (Finset.mem_range.mp hj))).trans
          (hPoly j)
      _ ≤ _ := by simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using hBatchWord






/-- An original request ID for the grouped coefficient dispatcher.
Its restored position has a residue-contiguous row for each degree. -/
def selectorLowCyclicSourceRank (copies width q : ℕ) :
    Fin copies × Fin 2 × Fin width × Fin q ≃ Fin (copies*(2*(width*q))) :=
  (Equiv.prodCongr (Equiv.refl _)
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)).trans finProdFinEquiv

theorem selectorLowCyclicSourceRank_val {copies width q : ℕ}
    (copy : Fin copies) (side : Fin 2) (degree : Fin width) (u : Fin q) :
    (selectorLowCyclicSourceRank copies width q (copy,side,degree,u)).val =
      (2*copy.val+side.val)*(width*q)+u.val+q*degree.val := by
  change u.val+q*degree.val+(width*q)*side.val+(2*(width*q))*copy.val = _
  ring



/-- Decode a request ID and call the coefficient evaluator with
copy, side, degree, and residue. All three divisions reuse one scratch word. -/
def selectorLowCyclicSourceDispatchBody (pDiv pEval : ℕ) : Stmt :=
  .set 12 (v 7) ;;
  .call pDiv [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .set 8 (M (v 6)) ;;
  .call pDiv [v 7,k 2,v 3,v 4,v 5,v 6] 9 ;;
  .set 10 (M (v 6)) ;;
  .call pDiv [v 8,v 2,v 3,v 4,v 5,v 6] 11 ;;
  .call pEval [v 12,v 9,v 10,v 11,M (v 6)] 0



/-- The dense restore layout includes padding IDs. Evaluate only
degrees used by the copy and return zero in padding slots. -/
def selectorLowCyclicDegreeGuardBody (pEval : ℕ) : Stmt :=
  .ite (v 3 <' M (M (v 0) +' v 1))
    (.call pEval [v 0,v 1,v 2,v 3,v 4] 0) (.set 0 (k 0))



/-- One grouped phase key is shared by all degrees and residues of a
copy-side row. Reuse the verified strip writer to expand the keys. -/
def selectorLowCyclicPhaseKeyLoadBody (pStrip : ℕ) : Stmt :=
  .call pStrip [v 2,M (v 0),M (v 0 +' k 1 +' v 1),k 0] 0




private def selectorLowCyclicSourceDescriptorExprs : List Expr :=
  [v 1 +' k 2 *' v 2 *' v 3,v 1 +' (k 2 *' v 2 +' k 1) *' v 3,v 4]

/-- Emit the source bases and degree length for a copy in restore order. -/
def selectorLowCyclicSourceDescriptorBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCyclicSourceDescriptorExprs


/-- Write all three-word copy descriptors after the shared header. -/
def selectorLowCyclicSourceDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 5 (v 0)
    (.call pRow [v 1 +' k 3 *' v 5,v 2,v 5,v 3,M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)

def selectorLowCyclicSourceDescriptorTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowCyclicSourceDescriptorExprs




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

noncomputable def selectorLowGroupedDegreeSelector
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {rows inner : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → N ⊕ O → Bool × Bool) : Matrix (Fin rows) (Fin inner) ℤ :=
  fun q s => lowWindowSelectorRow cap
    (Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true)
    (coordinate s)

noncomputable def selectorLowGroupedDegreeStored
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {inner jobs : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin jobs → ℕ) : Matrix (Fin inner) (Fin jobs) ℤ :=
  fun s job => (lowWindowStoredVector cap group.1
    (lowWindowForward (fun u => lowWindowMixedBasis u.val)
      (lowWindowRestrictedRaw inside
        (fun u => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) u.val) (raw job)))
    (coordinate s)).coeff (degree job)

open Classical in
theorem selectorLowGroupedDegreeProduct_eq
    {N O : Type*} [Fintype N] [Fintype O] [DecidableEq N] [DecidableEq O]
    {rows inner jobs : ℕ} (inside : N ⊕ O → Prop) [DecidablePred inside] (cap : ℕ)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (group : LowWindowMixedGroup inside)
    (labels : Fin rows → N ⊕ O → Bool × Bool)
    (raw : Fin jobs → ((u : N ⊕ O) → LowWindowLetter u) → ℤ[X])
    (degree : Fin jobs → ℕ) (q : Fin rows) (job : Fin jobs)
    (hGroup : lowWindowMixedGroupKey inside (labels q) = group) :
    (selectorLowGroupedDegreeSelector inside cap coordinate labels *
      selectorLowGroupedDegreeStored inside cap coordinate group raw degree) q job =
      (lowWindowRestrictedMixedRead inside cap (labels q) (raw job)).coeff (degree job) := by
  have hread := lowWindowRestrictedMixedMatrix_group inside cap group labels raw ⟨q,hGroup⟩ job
  dsimp only at hread
  rw [← hread]
  let active := Finset.univ.filter fun u : {u // inside u} => lowWindowMixedActive (labels q) u.val = true
  let data (s : LowWindowCoordinate {u // inside u} cap) :=
    lowWindowStoredVector cap group.1
      (lowWindowForward (fun u => lowWindowMixedBasis u.val)
        (lowWindowRestrictedRaw inside
          (fun u => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) u.val) (raw job))) s
  let observe := (Polynomial.lcoeff ℤ (degree job)).toAddMonoidHom
  change (∑ s : Fin inner, lowWindowSelectorRow cap active (coordinate s) *
    observe (data (coordinate s))) =
    observe (∑ s : LowWindowCoordinate {u // inside u} cap,
      lowWindowSelectorRow cap active s * data s)
  rw [coordinate.sum_comp (fun s => lowWindowSelectorRow cap active s * observe (data s)),map_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases hs : s.val ⊆ active <;> simp [lowWindowSelectorRow,hs]


/-- A full-fold cyclic dispatcher has a unique residue. The evaluator
loads the routed scalar result for its side and degree. The shared context
is `[lengths,routeRows,results]`; each route row holds result offsets. -/
def selectorLowGroupedFoldedReadBody : Stmt :=
  .set 5 (M (M (v 0 +' k 1) +' (k 2 *' v 1 +' v 2))) ;;
  .set 6 (M (v 5 +' v 3)) ;;
  .set 0 (M (M (v 0 +' k 2) +' v 6))

def selectorLowGroupedFoldedReadTime : ℕ := 45




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The packed canonical root sweep already evaluates the scalar operand of
the grouped coefficient product. Its row index is the rare-set slot, and
its column supplies both the channel and the requested degree. -/
def selectorLowGroupedStoredJob {M k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {u // inside u} cap)
    (src degree : ℕ) (channel : Finset (LowRunSite M)) : SelectorLowCanonicalJobSpec M k :=
  ⟨src,degree,inside,inferInstance,cap,group,slot,channel⟩


/-- The native map-and-pack entry reads the prepared grouped row-major
operand and writes the radix-paired order consumed by the tile evaluator. -/
theorem selectorLowGroupedStoredTile_meets {lim : Limits} {P : Program}
    {d entry pGenerate pStage pRow pCopy pPack a b n src table dst M k inner cols : ℕ}
    {μ : ℕ → ℤ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (liveRow : Fin (a^n) → Option (Fin inner)) (liveCol : Fin (b^n) → Option (Fin cols))
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (he : P[entry]? = some (selectorGenerateAndPackTensorOperandBody pGenerate pPack))
    (hgenerate : P[pGenerate]? = some (selectorTensorMapGenerateBody pStage))
    (hstage : P[pStage]? = some (selectorTensorMapStageBody pRow))
    (hrow : P[pRow]? = some (selectorTensorMapRowBody pCopy))
    (hcopy : P[pCopy]? = some selectorTensorMapCopyBody)
    (hpack : P[pPack]? = some selectorPackTileOperandBody)
    (ha : 0 < a) (hb : 0 < b) (hN : (n : ℤ) ≤ lim.word)
    (hA : (a : ℤ) ≤ lim.word) (hB : (b : ℤ) ≤ lim.word) (hMul : ((a*b : ℕ) : ℤ) ≤ lim.word)
    (hTable : table+(a*b)^n ≤ lim.space) (hSrc : src+(a*b)^n ≤ lim.space)
    (hDst : dst+(a*b)^n ≤ lim.space)
    (hSrcMap : Apart src ((a*b)^n) table ((a*b)^n))
    (hDstMap : Apart dst ((a*b)^n) table ((a*b)^n))
    (hDstSrc : Apart dst ((a*b)^n) src ((a*b)^n))
    (hWord : ∀ j < (a*b)^n, |μ (src+j)| ≤ lim.word)
    (hLoaded : ∀ (i : Fin (a^n)) (j : Fin (b^n)), μ (src+(i.val*b^n+j.val)) =
      match liveRow i, liveCol j with
      | some r, some c =>
          (selectorLowGroupedStoredJob inside cap group (coordinate r) scratch (degree c) (channel c)).value right raw
      | _, _ => 0)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdepth : d+3 < lim.depth) :
    Meets lim P entry d [n,a,b,b^n,src,table,(a*b)^n,dst] μ
        (selectorTensorMapGenerateTime a b n+45*((a*b)^n)+90) (fun _ out =>
      (∀ word : Fin n → Fin (a*b), out (dst+(finFunctionFinEquiv word).val) =
        match liveRow (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).1)),
            liveCol (finFunctionFinEquiv (fun s => (finProdFinEquiv.symm (word s)).2)) with
        | some r, some c => selectorLowGroupedDegreeStored inside cap coordinate group
            (fun col => lowRunChannelRoot right raw (channel col)) degree r c
        | _, _ => 0) ∧
      ∀ z, Outside table ((a*b)^n) z → Outside dst ((a*b)^n) z → out z = μ z) := by
  refine (selectorGenerateAndPackTensorOperand_meets he hgenerate hstage hrow hcopy hpack
    ha hb hN hA hB hMul hTable hSrc hDst hSrcMap hDstMap hDstSrc hWord hw hdepth).mono le_rfl ?_
  intro _ out ⟨hValue,hFrame⟩
  refine ⟨fun word => ?_,hFrame⟩
  rw [hValue word]
  rw [selectorTensorRowMajor, hLoaded]
  split <;> rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Flatten canonical grouped source jobs in the exact row-major
order expected by the rectangular tile. -/
def selectorLowGroupedStoredRequest {M k inner cols : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (scratch : ℕ) (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (rank : Fin (inner*cols)) : SelectorLowCanonicalJobSpec M k :=
  let p := (finProdFinEquiv : Fin inner × Fin cols ≃ Fin (inner*cols)).symm rank
  selectorLowGroupedStoredJob inside cap group (coordinate p.1) scratch (degree p.2) (channel p.2)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2 ThreeSumApsp APSP.PriceCertificate Polynomial

/-- Expand the per-copy-side keys, then reuse the occupied-phase
sort, dispatch, and request-order restore. -/
def selectorLowCyclicGroupedRestoreBody (pExpand pRestore : ℕ) : Stmt :=
  .call pExpand [v 0,v 1,v 6,v 2] 13 ;;
  .call pRestore [v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0








/-- Batch the endpoint dimension outside the channel and translation
copies, while keeping the phase key free to be shared across endpoints. -/
def selectorLowGlobalSourceRank (requests copies width q : ℕ) :
    Fin requests × Fin copies × Fin 2 × Fin width × Fin q ≃
      Fin ((requests*copies)*(2*(width*q))) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
      (selectorLowCyclicSourceRank (requests*copies) width q))

theorem selectorLowGlobalSourceRank_val {requests copies width q : ℕ}
    (request : Fin requests) (copy : Fin copies) (side : Fin 2) (degree : Fin width) (u : Fin q) :
    (selectorLowGlobalSourceRank requests copies width q (request,copy,side,degree,u)).val =
      request.val*(copies*(2*(width*q)))+
        (selectorLowCyclicSourceRank copies width q (copy,side,degree,u)).val := by
  change (selectorLowCyclicSourceRank (requests*copies) width q
    (finProdFinEquiv (request,copy),side,degree,u)).val = _
  rw [selectorLowCyclicSourceRank_val,selectorLowCyclicSourceRank_val]
  change (2*(copy.val+copies*request.val)+side.val)*(width*q)+u.val+q*degree.val = _
  ring



/-- Read out each endpoint after the global coefficient restore. The
callback may reuse scratch, while the loop accumulates the final numerators. -/
def selectorLowGlobalReadoutBody (pRead : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRead [v 1,v 3] 4 ;; .store (v 2 +' v 3) (v 4)) ;;
  .set 0 (k 0)

theorem selectorLowGlobalReadout_meets
    {lim : Limits} {P : Program} {entry pRead d requests ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pRead))
    (hDepth : d < lim.depth) (hDst : dst+requests ≤ lim.space) (hCtx : ctx ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ready μ)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hRead : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRead (d+1) [ctx,i] mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst] μ (requests*(tick+50)+20)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  let inv (i : ℕ) (mem : ℕ → ℤ) := ready mem ∧ ∀ j < i, mem (dst+j) = value j
  have hCount : (requests : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowGlobalReadoutBody
  refine Ends.next (requests*(tick+50)+10) (Ends.forScratch [4] inv requests (tick+40)
    ⟨hInit,fun _ h => (Nat.not_lt_zero _ h).elim⟩ ?_ ?_ ?_
    (by simp) (by simp) hCount ?_) ?_
  · intro i loc mem hi h
    have hw := abs_le.mp (hValue i hi)
    refine Ends.callToThen (hRead i hi mem h.1) ?_ (by light_side) hDepth (by light_time)
    intro ret mid ⟨hRet,hReady,hKeep⟩
    subst ret
    refine Ends.storeTo (dst+i) (value i) ?_ (by light_side [Nat.cast_add]) (by light_time)
    refine ⟨hStore mid hReady i hi,?_⟩
    intro j hj
    by_cases hEq : j = i
    · subst j
      exact Function.update_self ..
    · change Function.update mid (dst+i) (value i) (dst+j) = value j
      rw [Function.update_of_ne (by omega)]
      exact (hKeep j (by omega)).trans (h.2 j (by omega))
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left requests (show 1+(tick+40)+7 ≤ tick+50 by omega)
    omega
  · light_time

/-- Build the residual weights once, then reuse them across all endpoints. -/
def selectorLowGlobalWeightedReadoutBody (pWeights pGlobal : ℕ) : Stmt :=
  .call pWeights [v 3,v 4,v 5,v 6] 7 ;;
  .call pGlobal [v 0,v 1,v 2] 0



/-- Produce the copy descriptors from one endpoint slice, then run
the verified readout on the newly written table. -/
def selectorLowEndpointSetupReadBody (pSetup pCore : ℕ) : Stmt :=
  .call pSetup [v 0,v 1 +' k 3,v 2,v 3,v 4] 12 ;;
  .call pCore [v 0,v 1,v 5,v 6,v 7,v 8,v 9,v 10,v 11] 0


private def selectorLowEndpointLoadExprs : List Expr :=
  (List.range 12).map fun i => M (v 2 +' k i)

/-- Load the endpoint's setup and readout argument record. -/
def selectorLowEndpointLoadBody (pRun : ℕ) : Stmt :=
  .set 2 (v 0 +' k 12 *' v 1) ;;
  .call pRun selectorLowEndpointLoadExprs 0

theorem selectorLowEndpointLoad_meets
    {lim : Limits} {P : Program} {d entry pRun ctx j tick : ℕ} {μ : ℕ → ℤ}
    {words : List ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorLowEndpointLoadBody pRun))
    (hDepth : d < lim.depth) (hFit : ctx+12*j+12 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hLen : words.length = 12)
    (hRecord : Seg μ (ctx+12*j) words)
    (hRun : Meets lim P pRun (d+1) words μ tick post) :
    Meets lim P entry d [ctx,j] μ (tick+100) post := by
  let addr := ctx+12*j
  let loc : List ℤ := [ctx,j,addr]
  have hAddr : (addr : ℤ) = (ctx : ℤ)+12*j := by simp [addr,Nat.cast_add,Nat.cast_mul]
  have hSmall : (12 : ℤ) ≤ lim.word := by omega
  have hPtr (i : ℕ) : ((addr : ℤ)+i).toNat = addr+i := by omega
  have hBound (i : ℕ) (hi : i < 12) : (addr : ℤ)+i < lim.space := by
    dsimp [addr]; omega
  have hSafe : ∀ e ∈ selectorLowEndpointLoadExprs, e.Safe lim ⟨frame loc,μ⟩ := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have hb := hBound i (List.mem_range.mp hi)
    simp [loc,Limits.Addr,abs_le]
    omega
  have hValues : selectorLowEndpointLoadExprs.map (fun e => e.val ⟨frame loc,μ⟩) = words := by
    apply List.ext_getElem
    · simp [selectorLowEndpointLoadExprs,hLen]
    · intro i hi hi'
      have h := hRecord.get hi'
      simpa [selectorLowEndpointLoadExprs,loc,Expr.val,Op.eval,hPtr i] using h
  have hTime : (selectorLowEndpointLoadExprs.map Expr.cost).sum ≤ 80 := by decide +kernel
  apply Meets.of_body he
  unfold selectorLowEndpointLoadBody
  light_set (addr : ℤ) using hAddr
  refine Ends.callTo hRun (fun _ _ h => h) ?_ hDepth ?_
  · exact ⟨hSafe,hValues⟩
  · simp only [Expr.cost]; omega

/-- Execute the global readout over authenticated endpoint records. -/
theorem selectorLowGlobalReadout_records_meets
    {lim : Limits} {P : Program} {entry pLoad pRun d requests ctx dst tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℤ) (words : ℕ → List ℤ) (ready : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorLowGlobalReadoutBody pLoad))
    (hLoad : P[pLoad]? = some (selectorLowEndpointLoadBody pRun))
    (hDepth : d+1 < lim.depth) (hDst : dst+requests ≤ lim.space)
    (hCtx : ctx+12*requests ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hValue : ∀ i < requests, |value i| ≤ lim.word)
    (hInit : ready μ)
    (hStore : ∀ mem, ready mem → ∀ i < requests, ready (Function.update mem (dst+i) (value i)))
    (hWords : ∀ i < requests, (words i).length = 12)
    (hRecords : ∀ mem, ready mem → ∀ i < requests, Seg mem (ctx+12*i) (words i))
    (hRun : ∀ i < requests, ∀ mem, ready mem →
      Meets lim P pRun (d+2) (words i) mem tick (fun ret out =>
        ret = value i ∧ ready out ∧ ∀ j < requests, out (dst+j) = mem (dst+j))) :
    Meets lim P entry d [requests,ctx,dst] μ (requests*(tick+150)+20)
      (fun _ out => ready out ∧ ∀ i < requests, out (dst+i) = value i) := by
  refine selectorLowGlobalReadout_meets value ready he (by omega) hDst (by omega) hSpace
    hValue hInit hStore ?_
  intro i hi mem hm
  exact selectorLowEndpointLoad_meets hLoad (by omega) (by omega) hSpace
    (hWords i hi) (hRecords mem hm i hi) (hRun i hi mem hm)

private def selectorLowEndpointRecordExprs : List Expr :=
  [v 2,v 3,v 4 +' v 5 *' v 1,v 6,v 7 +' v 2 *' v 1,v 8,v 9,v 10,v 11,v 12,v 13,v 14]

/-- Emit the common readout fields plus the two endpoint-local pointers. -/
def selectorLowEndpointRecordBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowEndpointRecordExprs

def selectorLowEndpointRecordTime : ℕ :=
  selectorArenaEmitTime (v 0) selectorLowEndpointRecordExprs

def selectorLowEndpointRecordWords (j copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ) :
    List ℤ :=
  [copies,ctx,(src+stride*j : ℕ),span,(lengths+copies*j : ℕ),rows,block,width,jobs,sizes,weights,q]

theorem selectorLowEndpointRecord_meets
    {lim : Limits} {P : Program}
    {d entry dst j copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowEndpointRecordBody)
    (hDst : dst+12 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q],
      (x : ℤ) ≤ lim.word)
    (hSrc : src+stride*j ≤ lim.space) (hLengths : lengths+copies*j ≤ lim.space) :
    Meets lim P entry d [dst,j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q]
      μ selectorLowEndpointRecordTime (fun _ out =>
        Seg out dst (selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q) ∧
        SameOutside μ out dst 12) := by
  let loc : List ℤ := [dst,j,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q]
  let words := selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q
  have hJ := hArgs j (by simp)
  have hC := hArgs copies (by simp)
  have hCtx := hArgs ctx (by simp)
  have hS := hArgs src (by simp)
  have hStride := hArgs stride (by simp)
  have hSpan := hArgs span (by simp)
  have hL := hArgs lengths (by simp)
  have hR := hArgs rows (by simp)
  have hBlock := hArgs block (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs jobs (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hQ := hArgs q (by simp)
  have hSource : (src : ℤ)+(stride : ℤ)*j ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hSrc).trans hSpace
  have hLength : (lengths : ℤ)+(copies : ℤ)*j ≤ lim.word := by
    exact_mod_cast (Int.ofNat_le.mpr hLengths).trans hSpace
  have hSourceP : 0 ≤ (stride : ℤ)*j := by positivity
  have hLengthP : 0 ≤ (copies : ℤ)*j := by positivity
  apply Meets.of_body he
  unfold selectorLowEndpointRecordBody selectorLowEndpointRecordTime
  refine (selectorArenaEmit_ends loc (v 0) dst 0 selectorLowEndpointRecordExprs words μ
    rfl (by simpa [selectorLowEndpointRecordExprs] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono le_rfl ?_
  · intro i hi mem
    have hi' : i < 12 := hi
    interval_cases i <;>
      light_side [loc,words,selectorLowEndpointRecordExprs,selectorLowEndpointRecordWords,
        Nat.cast_add,Nat.cast_mul]
  · intro out h
    simpa [selectorLowEndpointRecordExprs,words] using h

/-- Build the endpoint records from shared geometry and scratch bases. -/
def selectorLowEndpointRecordsBody (pRow : ℕ) : Stmt :=
  .for 15 (v 0) (.call pRow
    [v 1 +' k 12 *' v 15,v 15,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 16) ;;
  .set 0 (k 0)

set_option maxHeartbeats 1000000 in
theorem selectorLowEndpointRecords_meets
    {lim : Limits} {P : Program}
    {d entry pRow requests dst copies ctx src stride span lengths rows block width jobs sizes weights q : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowEndpointRecordsBody pRow))
    (hr : P[pRow]? = some selectorLowEndpointRecordBody)
    (hDepth : d < lim.depth) (hDst : dst+12*requests ≤ lim.space)
    (hSrc : src+stride*requests ≤ lim.space) (hLengths : lengths+copies*requests ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q],
      (x : ℤ) ≤ lim.word) :
    Meets lim P entry d [requests,dst,copies,ctx,src,stride,span,lengths,rows,block,width,jobs,sizes,weights,q] μ
      (requests*(selectorLowEndpointRecordTime+100)+20)
      (fun _ out => (∀ j < requests, Seg out (dst+12*j)
        (selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q)) ∧
        SameOutside μ out dst (12*requests)) := by
  let words j := selectorLowEndpointRecordWords j copies ctx src stride span lengths rows block width jobs sizes weights q
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, Seg mem (dst+12*i) (words i)) ∧ SameOutside μ mem dst (12*requests)
  have hCount : (requests : ℤ) ≤ lim.word := by omega
  have hC := hArgs copies (by simp)
  have hCtx := hArgs ctx (by simp)
  have hS := hArgs src (by simp)
  have hStride := hArgs stride (by simp)
  have hSpan := hArgs span (by simp)
  have hL := hArgs lengths (by simp)
  have hR := hArgs rows (by simp)
  have hBlock := hArgs block (by simp)
  have hWidth := hArgs width (by simp)
  have hJobs := hArgs jobs (by simp)
  have hSizes := hArgs sizes (by simp)
  have hWeights := hArgs weights (by simp)
  have hQ := hArgs q (by simp)
  apply Meets.of_body he
  unfold selectorLowEndpointRecordsBody
  refine Ends.next (requests*(selectorLowEndpointRecordTime+100)+10)
    (Ends.forScratch [16] inv requests (selectorLowEndpointRecordTime+80)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,SameOutside.refl⟩ ?_ ?_ ?_
      (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj h
    have hJ : (j : ℤ) ≤ lim.word := by omega
    have h12 : (12 : ℤ) ≤ lim.word := by omega
    have hS' := Nat.mul_le_mul_left stride hj.le
    have hL' := Nat.mul_le_mul_left copies hj.le
    have hRun := selectorLowEndpointRecord_meets (μ := mem) (d := d+1) (j := j) (dst := dst+12*j)
      (src := src) (stride := stride) (copies := copies) (ctx := ctx) (span := span) (lengths := lengths)
      (rows := rows) (block := block) (width := width) (jobs := jobs) (sizes := sizes)
      (weights := weights) (q := q)
      hr (by omega) hSpace (fun a ha => (List.mem_cons.mp ha).elim (fun h => h ▸ hJ) (hArgs a))
      (by omega) (by omega)
    refine Ends.callTo hRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth ?_
    · intro _ out ⟨hWritten,hFrame⟩
      refine ⟨?_,fun a ha => (hFrame a (by unfold Outside at *; omega)).trans (h.2 a ha)⟩
      intro i hi
      by_cases heq : i = j
      · subst i
        exact hWritten
      · apply (h.1 i (by omega)).congr
        intro a ha
        have ha' : a < 12 := ha
        exact hFrame _ (by unfold Outside; omega)
    · light_time
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left requests (show 1+(selectorLowEndpointRecordTime+80)+7 ≤
      selectorLowEndpointRecordTime+100 by omega)
    omega
  · light_time

/-- Make endpoint records once and run the shared-weight readout over them. -/
def selectorLowGlobalReadoutPrepareBody (pRecords pWeighted : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14] 19 ;;
  .call pWeighted [v 0,v 1,v 15,v 13,v 16,v 10,v 17] 0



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

/-- The common runtime spans protected by all endpoint calls. -/
def selectorLowEndpointInputRegions
    (table ctx src lengths requests copies width q : ℕ) : List (ℕ × ℕ) :=
  [(table,12*requests),(ctx,3),(src,(2*copies)*(width*q)*requests+q),(lengths,copies*requests)]

def selectorLowEndpointTick (copies q width : ℕ) : ℕ :=
  ((copies*(selectorLowCyclicSourceDescriptorTime+70)+20)+
    ((copies*(40*q+140)+20)+(copies*(q*(120*width+215)+150)+20)+
      selectorLowMatchedScalarBatchTime (copies*q) width+65)+65)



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

def selectorLowEndpointHeaderBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3]

def selectorLowEndpointHeaderTime : ℕ :=
  selectorArenaEmitTime (v 0) [v 1,v 2,v 3]


/-- Read the scheduled strip lengths, write the scalar endpoint header, then
enter the verified endpoint record generation and contraction routine. -/
def selectorLowEndpointInputSetupBody (pCopy pHeader pReadout : ℕ) : Stmt :=
  .call pCopy [v 0 *' v 2,v 19,v 7,k 0] 20 ;;
  .call pHeader [v 3,v 18,v 14,v 10] 20 ;;
  .call pReadout [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Include the single trailing residue row required by the endpoint address checks. -/
def selectorLowCoefficientBankSize (requests copies width q : ℕ) : ℕ :=
  (requests*copies)*(2*(width*q))+q

def selectorLowCoefficientBankZeroBody : Stmt :=
  pass 2 (v 0) (v 1) (k 0) ;;
  .set 0 (k 0)

def selectorLowCoefficientBankZeroTime (span : ℕ) : ℕ := 13*span+10




/-- Arguments 0–19 follow the endpoint setup ABI. The remaining words hold
the grouped-dispatch configuration and the dense dimensions. -/
def selectorLowCoefficientBankReadoutBody (pZero pDispatch pEndpoint : ℕ) : Stmt :=
  .call pZero [v 28 +' v 14,v 4] 30 ;;
  .call pDispatch [v 29,v 20,v 6,v 28,v 21,v 22,v 23,v 24,v 25,v 26,v 27,v 4] 30 ;;
  .call pEndpoint [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,
    v 15,v 16,v 17,v 18,v 19] 0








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

open Light ThreeSumApsp Polynomial








/-- The left table carries the regional first-accept gate for both axes.
Both operands read their payload at the same inverse-shifted middle pair. -/
def selectorLowRegionalFullFoldFactors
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
  walshLowRunFactors good Γ Ξ
    (walshMaskBand (walshTranslatedBand left (shiftsL.get i) (shiftsR.get j))
      (walshKeepRegionalTranslation Γ QL QR shiftsL shiftsR i j regions sites capL capR))
    (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
    QL QR normalL normalR signsL signsR run


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Copy the live prefix and clear just the remaining suffix of this row.
Entirely padded rows only execute the clear. -/
def selectorLowGroupedStoredPadRowBody (pCopy pFill : ℕ) : Stmt :=
  .ite (v 0 <' v 2)
    (.call pCopy [v 1 +' v 0 *' v 3,v 5,v 3] 6 ;;
     .call pFill [v 5 +' v 3,v 4 -' v 3,k 0] 0)
    (.call pFill [v 5,v 4,k 0] 0)

def selectorLowGroupedStoredPadRowTime (width : ℕ) : ℕ := 16*width+70


def selectorLowGroupedStoredPadBody (pRow : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pRow [v 6,v 2,v 3,v 4,v 1,v 5 +' v 6 *' v 1] 7) ;;
  .set 0 (k 0)

def selectorLowGroupedStoredPadTime (rows width : ℕ) : ℕ :=
  rows*(selectorLowGroupedStoredPadRowTime width+40)+20



def selectorLowPrefixLive {alloc live : ℕ} (i : Fin alloc) : Option (Fin live) :=
  if h : i.val < live then some ⟨i.val,h⟩ else none

/-- Bridge compact canonical coefficient storage to the tile layout.
Padding uses only linear copying and clearing; the last call supplies
the existing checked tensor-order permutation. -/
def selectorLowGroupedStoredPadPackBody (pPad pPack : ℕ) : Stmt :=
  .call pPad [v 3,v 4,v 5,v 6,v 7,v 8] 12 ;;
  .call pPack [v 0,v 1,v 2,v 4,v 8,v 9,v 10,v 11] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Evaluate the exact subset indicator from the active and rare lanes,
whose words are each zero or one. -/
def selectorLowGroupedPredicateBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 2) (
    .set 3 (v 3 *' (k 1 -' M (v 1 +' v 4) *' (k 1 -' M (v 0 +' v 4))))) ;;
  .set 0 (v 3)

def selectorLowGroupedPredicateTime (dim : ℕ) : ℕ := 60*dim+30

def selectorLowGroupedIndicator (active rare : ℕ → Bool) (dim : ℕ) : ℤ :=
  if ∀ i < dim, rare i = true → active i = true then 1 else 0





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The selector column job takes a shared active lane and uses the
column index to locate the corresponding rare lane. -/
def selectorLowGroupedSelectorCellBody (pTest : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .call pTest [M (v 0),M (v 0 +' k 1) +' v 1 *' v 3,v 3] 4 ;;
  .store (v 2) (v 4)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Produce one row from the tile context:
`[activeTable, rareTable, dimension, columns, rowContext]`. The only
scratch outside the row output is the three-word row context. -/
def selectorLowGroupedSelectorTileRowBody (pRow : ℕ) : Stmt :=
  .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 4)) ;;
  .store (v 4) (M (v 0) +' v 1 *' v 3) ;;
  .store (v 4 +' k 1) (M (v 0 +' k 1)) ;;
  .store (v 4 +' k 2) (v 3) ;;
  .call pRow [M (v 0 +' k 3),v 2,k 1,v 4] 0

def selectorLowGroupedSelectorTileRowTime (dim cols : ℕ) : ℕ :=
  walshDenseSweepTime cols (selectorLowGroupedPredicateTime dim+60)+100



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Produce a binary lane for the ordinary label outside the window.
The inside mask suppresses the otherwise unused ordinary bit. -/
def selectorLowMaskedAnchorLaneBody : Stmt :=
  .for 4 (v 2)
    (.set 3 (k 2 *' v 3 +' M (v 0 +' v 4) *' (k 1 -' M (v 1 +' v 4)))) ;;
  .set 0 (v 3)

def selectorLowMaskedAnchorLaneTime (dim : ℕ) : ℕ := 45*dim+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light



/-- Sum the powers corresponding to the sparse position list. ABI
`[sites,count,dim,powers]`; all inputs remain unchanged. -/
def selectorLowSparseSlotKeyBody : Stmt :=
  .for 5 (v 1) (
    .set 6 (M (v 0 +' v 5)) ;;
    .set 4 (v 4 +' M (v 3 +' (v 2 -' k 1 -' v 6)))) ;;
  .set 0 (v 4)

def selectorLowSparseSlotKeyTime (count : ℕ) : ℕ := 45*count+20


/-- Flatten the selected window coordinates directly into the binary
key's ambient order. The finite bijection may be supplied by a sparse
subset visitor. -/
def selectorLowSparseSlotSites {k count : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    {cap : ℕ} (slot : LowWindowCoordinate {i // inside i} cap)
    (enumerate : Fin count ≃ ↥slot.val) : Fin count ↪ Fin (k+k) :=
  enumerate.toEmbedding.trans
    ((Function.Embedding.subtype _).trans ((Function.Embedding.subtype _).trans
      finSumFinEquiv.toEmbedding))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light




/-- Emit the four assembled packed keys. -/
def selectorLowPackedKeyEmitBody : Stmt :=
  selectorArenaEmit (v 0) 0 [v 1,v 2,v 3,v 4]


/-- The two anchors retain the correct half and mask the other half.
The scalar placed in register 15 is the common binary join radix. -/
def selectorLowPackedKeyProducerBody (pRank pSlot pMasked pEmit : ℕ) : Stmt :=
  .call pRank [k 2 *' v 5,v 7,v 2] 9 ;;
  .call pSlot [v 3,v 4,k 2 *' v 5,v 6] 10 ;;
  .call pRank [v 5,v 7,v 0] 11 ;;
  .call pMasked [v 0 +' v 5,v 2 +' v 5,v 5] 12 ;;
  .call pMasked [v 1,v 2,v 5] 13 ;;
  .call pRank [v 5,v 7,v 1 +' v 5] 14 ;;
  .set 15 (M (v 6 +' v 5)) ;;
  .call pEmit [v 8,v 9,v 10,v 11 *' v 15 +' v 12,v 13 *' v 15 +' v 14] 0

def selectorLowPackedKeyProducerTime (k slots : ℕ) : ℕ :=
  3*(40*k+20)+(40*k+20)+selectorLowSparseSlotKeyTime slots+
    2*selectorLowMaskedAnchorLaneTime k+175

private def selectorLowFlatLabel {k : ℕ} (labels : Fin k ⊕ Fin k → Bool × Bool)
    (i : ℕ) : Bool × Bool :=
  if hi : i < k+k then labels (finSumFinEquiv.symm ⟨i,hi⟩) else (false,false)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Initialize the binary power and radix tables in caller-provided scratch
and produce all four keys. The nine-word key producer ABI is unchanged. -/
def selectorLowPackedKeySetupBody (pPower pFill pKeys : ℕ) : Stmt :=
  .call pPower [v 6,k 2 *' v 5 +' k 1,k 2] 9 ;;
  .call pFill [v 7,k 2 *' v 5,k 2] 9 ;;
  .call pKeys [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

def selectorLowPackedKeySetupTime (k slots : ℕ) : ℕ :=
  powTableTime (k+k+1)+fillTime (k+k)+selectorLowPackedKeyProducerTime k slots+55


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def selectorLowPackedKeyJobExpr (j : ℕ) : Expr :=
  if j = 8 then v 2 else M (v 3 +' k j)

/-- Each descriptor names the existing label, window, slot, and radix
inputs. The sweep supplies the final four-word destination directly. -/
def selectorLowPackedKeyJobBody (pKeys : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pKeys ((List.range 9).map selectorLowPackedKeyJobExpr) 0

def selectorLowPackedKeyJobArgs (mem : ℕ → ℤ) (context row dst : ℕ) : List ℤ :=
  (List.range 9).map fun j => if j = 8 then (dst : ℤ) else mem (context+8*row+j)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- One key-producing job uses the ordinary labels and the sparse subset
that defines its stored window slot. All jobs share the binary tables. -/
structure SelectorLowPackedKeyInput (k : ℕ) where
  labelsA : ℕ
  labelsB : ℕ
  window : ℕ
  sites : ℕ
  slots : ℕ
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  labels : Fin k ⊕ Fin k → Bool × Bool
  slot : LowWindowCoordinate {i // inside i} cap
  enumerate : Fin slots ≃ ↥slot.val

instance selectorLowPackedKeyInputDecidable {k : ℕ} (q : SelectorLowPackedKeyInput k) : DecidablePred q.inside :=
  q.insideDecidable

namespace SelectorLowPackedKeyInput

variable {k : ℕ} (q : SelectorLowPackedKeyInput k)

def args (powers radices : ℕ) : List ℤ :=
  [q.labelsA,q.labelsB,q.window,q.sites,q.slots,k,powers,radices]

def keys : List ℤ :=
  selectorLowPackedWindowSourceKeys q.inside q.cap (lowWindowMixedGroupKey q.inside q.labels) q.slot

@[simp] theorem keys_length : q.keys.length=4 := rfl

def Loaded (mem : ℕ → ℤ) : Prop :=
  (∀ i : Fin (k+k),
    mem (q.labelsA+i.val) = selectorLowCoordinateBit (q.labels (finSumFinEquiv.symm i)).1 ∧
    mem (q.labelsB+i.val) = selectorLowCoordinateBit (q.labels (finSumFinEquiv.symm i)).2 ∧
    mem (q.window+i.val) = selectorLowCoordinateBit (decide (q.inside (finSumFinEquiv.symm i)))) ∧
  ∀ j : Fin q.slots, mem (q.sites+j.val) = (((selectorLowSparseSlotSites q.slot q.enumerate) j).val : ℤ)

def InputCell (z : ℕ) : Prop :=
  ¬ Outside q.labelsA (k+k) z ∨ ¬ Outside q.labelsB (k+k) z ∨
  ¬ Outside q.window (k+k) z ∨ ¬ Outside q.sites q.slots z


def Fits (lim : Limits) : Prop :=
  q.labelsA+(k+k) ≤ lim.space ∧ q.labelsB+(k+k) ≤ lim.space ∧
  q.window+(k+k) ≤ lim.space ∧ q.sites+q.slots ≤ lim.space

end SelectorLowPackedKeyInput


def selectorLowCanonicalPackedKeyBatchTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedKeyInput k) : ℕ :=
  (∑ i : Fin count, (selectorLowPackedKeyProducerTime k (request i).slots+155))+5


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Decode ordinary label masks, a window mask, and a slot mask into six
consecutive buffers. The sparse slot inventory is the selected-position
list from the verified locator routine. ABI
`[packedA,packedB,packedWindow,packedSlot,powers,dim,scratch]`. -/
def selectorLowKeyInputsFromMasksBody (pBits pLists : ℕ) : Stmt :=
  .call pBits [v 0,v 4,v 6,v 5] 7 ;;
  .call pBits [v 1,v 4,v 6 +' v 5,v 5] 7 ;;
  .call pBits [v 2,v 4,v 6 +' k 2 *' v 5,v 5] 7 ;;
  .call pBits [v 3,v 4,v 6 +' k 3 *' v 5,v 5] 7 ;;
  .call pLists [v 6 +' k 3 *' v 5,v 6 +' k 4 *' v 5,v 6 +' k 5 *' v 5,v 5,k 0,k 0] 0

def selectorLowKeyInputsFromMasksTime (dim : ℕ) : ℕ :=
  4*walshPackedSelectorBitsTime dim+walshMaskLocatorListsTime dim+160


def selectorLowSlotFlatten {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) :
    {i // inside i} ↪ Fin (k+k) :=
  (Function.Embedding.subtype _).trans finSumFinEquiv.toEmbedding

def selectorLowFlatSlotMask {k cap : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    (slot : LowWindowCoordinate {i // inside i} cap) : Finset (Fin (k+k)) :=
  slot.val.map (selectorLowSlotFlatten inside)

noncomputable def selectorLowFlatSlotEnumeration {k cap : ℕ} {inside : Fin k ⊕ Fin k → Prop}
    (slot : LowWindowCoordinate {i // inside i} cap) :
    Fin (retainedIndices (selectorLowFlatSlotMask slot)).length ≃ ↥slot.val :=
  ((List.Nodup.getEquiv (retainedIndices (selectorLowFlatSlotMask slot))
    (retainedIndices_nodup _)).trans (Equiv.subtypeEquivRight (mem_retainedIndices _))).trans
      (Finset.equivMap (selectorLowSlotFlatten inside) slot.val).symm


/-- The decoded arrays directly instantiate the canonical packed-key row.
The sparse slot order is the runtime locator scan's order. -/
noncomputable def SelectorLowPackedKeyInput.ofMasks {k : ℕ}
    (scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) : SelectorLowPackedKeyInput k where
  labelsA := scratch
  labelsB := scratch+(k+k)
  window := scratch+2*(k+k)
  sites := scratch+4*(k+k)
  slots := (retainedIndices (selectorLowFlatSlotMask slot)).length
  inside := inside
  insideDecidable := inferInstance
  cap := cap
  labels := labels
  slot := slot
  enumerate := selectorLowFlatSlotEnumeration slot


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate

/-- Prepare the three label columns and the sparse slot from four packed
location words, then produce one canonical key row. The power table and
radix table occupy adjacent spans and may be shared by every job. -/
def selectorLowPackedMasksToKeysBody (pInput pKeys : ℕ) : Stmt :=
  .set 9 (k 2 *' v 5) ;;
  .call pInput [v 0,v 1,v 2,v 3,v 4,v 9,v 7] 10 ;;
  .call pKeys [v 7,v 7 +' v 9,v 7 +' k 2 *' v 9,v 7 +' k 4 *' v 9,
    v 6,v 5,v 4,v 4 +' v 9 +' k 1,v 8] 0

def selectorLowPackedMasksToKeysTime (k slots : ℕ) : ℕ :=
  selectorLowKeyInputsFromMasksTime (k+k)+selectorLowPackedKeyProducerTime k slots+90

/-- Eight packed runtime fields; the generic key sweep appends the
four-word output pointer as ninth argument. -/
noncomputable def selectorLowPackedMaskKeyArgs {k : ℕ}
    (powers scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) : List ℤ :=
  let dim := k+k
  let q := SelectorLowPackedKeyInput.ofMasks scratch inside cap labels slot
  [(walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).1)).val,
   (walshWordIndex dim (fun i => (labels (finSumFinEquiv.symm i)).2)).val,
   (walshWordIndex dim (fun i => decide (inside (finSumFinEquiv.symm i)))).val,
   (walshWordIndex dim (fun i => decide (i ∈ selectorLowFlatSlotMask slot))).val,
   powers,k,q.slots,scratch]

@[simp] theorem selectorLowPackedMaskKeyArgs_length {k : ℕ}
    (powers scratch : ℕ) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap : ℕ) (labels : Fin k ⊕ Fin k → Bool × Bool)
    (slot : LowWindowCoordinate {i // inside i} cap) :
    (selectorLowPackedMaskKeyArgs powers scratch inside cap labels slot).length=8 := rfl


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Assemble the active vector from the two ordinary label vectors.
Normal coordinates use the complemented second label. Opposite
coordinates use the first label. -/
def selectorLowGroupedActiveMixBody : Stmt :=
  .for 4 (v 3) (
    .store (v 2 +' v 4) (k 1 -' M (v 1 +' v 4)) ;;
    .store (v 2 +' v 3 +' v 4) (M (v 0 +' v 3 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowGroupedActiveMixTime (k : ℕ) : ℕ := 50*k+20


/-- Decode the first two packed fields of a live request and materialize
the selector's active lane. The two decoded fields reuse one scratch span
between all rows. ABI: [packedA,packedB,powers,k,scratch,destination]. -/
def selectorLowGroupedActiveFromMasksBody (pBits pMix : ℕ) : Stmt :=
  .set 6 (k 2 *' v 3) ;;
  .call pBits [v 0,v 2,v 4,v 6] 7 ;;
  .call pBits [v 1,v 2,v 4 +' v 6,v 6] 7 ;;
  .call pMix [v 4,v 4 +' v 6,v 5,v 3] 0

def selectorLowGroupedActiveFromMasksTime (k : ℕ) : ℕ :=
  2*walshPackedSelectorBitsTime (k+k)+selectorLowGroupedActiveMixTime k+100



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate


/-- Abstract fields of an incoming locator request. All bit arrays and the
sparse slot list are generated in one shared scratch arena during the sweep. -/
structure SelectorLowPackedMaskRequest (k : ℕ) where
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  labels : Fin k ⊕ Fin k → Bool × Bool
  slot : LowWindowCoordinate {i // inside i} cap

instance selectorLowPackedMaskRequestDecidable {k : ℕ}
    (q : SelectorLowPackedMaskRequest k) : DecidablePred q.inside := q.insideDecidable

namespace SelectorLowPackedMaskRequest

variable {k : ℕ} (q : SelectorLowPackedMaskRequest k)

noncomputable def args (powers scratch : ℕ) : List ℤ :=
  selectorLowPackedMaskKeyArgs powers scratch q.inside q.cap q.labels q.slot

def keys : List ℤ :=
  selectorLowPackedWindowSourceKeys q.inside q.cap (lowWindowMixedGroupKey q.inside q.labels) q.slot

def slots : ℕ := (retainedIndices (selectorLowFlatSlotMask q.slot)).length

end SelectorLowPackedMaskRequest

def selectorLowPackedMasksKeyBatchTime {k count : ℕ}
    (request : Fin count → SelectorLowPackedMaskRequest k) : ℕ :=
  (∑ i : Fin count, (selectorLowPackedMasksToKeysTime k (request i).slots+155))+5



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- The row loader consumes the very same eight-word live-window records
used by the canonical packed-key sweep. Only the two ordinary masks and
the common powers/layout fields are needed. -/
def selectorLowGroupedActiveScheduleJobBody (pActive : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pActive [M (v 3),M (v 3 +' k 1),M (v 3 +' k 4),
    M (v 3 +' k 5),M (v 3 +' k 7),v 2] 0

def selectorLowGroupedActiveScheduleJobTime (k : ℕ) : ℕ :=
  selectorLowGroupedActiveFromMasksTime k+75

/-- The rare lane is the fourth mask of the same packed record.
It does not read or modify the active lane scratch buffer. -/
def selectorLowGroupedRareScheduleJobBody (pBits : ℕ) : Stmt :=
  .set 3 (v 0 +' k 8 *' v 1) ;;
  .call pBits [M (v 3 +' k 3),M (v 3 +' k 4),v 2,k 2 *' M (v 3 +' k 5)] 0

def selectorLowGroupedRareScheduleJobTime (k : ℕ) : ℕ :=
  walshPackedSelectorBitsTime (k+k)+65



/-- This selects the particular fixed row kernel at compile time. The
live row descriptor format is identical for either lane family. -/
def selectorLowGroupedLaneScheduleBody (rare : Bool) (pActive pBits : ℕ) : Stmt :=
  if rare then selectorLowGroupedRareScheduleJobBody pBits
  else selectorLowGroupedActiveScheduleJobBody pActive

def selectorLowGroupedLaneScheduleTime (rare : Bool) (k : ℕ) : ℕ :=
  if rare then selectorLowGroupedRareScheduleJobTime k else selectorLowGroupedActiveScheduleJobTime k

def selectorLowGroupedLaneValue {k : ℕ} (rare : Bool) (req : SelectorLowPackedMaskRequest k)
    (i : Fin (k+k)) : ℤ :=
  walshLocatorBitWord (if rare then decide (i ∈ selectorLowFlatSlotMask req.slot)
    else lowWindowMixedActive req.labels (finSumFinEquiv.symm i))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- Build both lane tables from the live tile records, then materialize the
row-major selector. All three calls have fixed entrypoints. -/
def selectorLowGroupedLaneTileBody (pActive pRare pTile : ℕ) : Stmt :=
  .set 9 (k 2 *' v 8) ;;
  .call pActive [v 0,v 1,v 2,v 9,k 0] 10 ;;
  .call pRare [v 3,v 4,v 5,v 9,k 0] 10 ;;
  .call pTile [v 6,v 7,v 2,v 5,k 0] 0

def selectorLowGroupedLaneTileTime (rows cols k : ℕ) : ℕ :=
  rows*(selectorLowGroupedLaneScheduleTime false k+55)+5+
  (cols*(selectorLowGroupedLaneScheduleTime true k+55)+5)+
  (rows*(selectorLowGroupedSelectorTileRowTime (k+k) cols+55)+5)+90




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light


def oracleLightDenseTrialVectorCount (σ : State) (blocks : ℤ) : ℤ :=
  2*blocks*σ.loc 10*σ.loc 9*σ.loc 8


end APSPResearch

end
