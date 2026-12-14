import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M6
import Submission.M60
import Submission.M63
import Submission.M66

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Sec2 Light.Sec2.Binom

private theorem lowBinomFirstLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    {base levels size : ℤ}
    (h : Exec lim P d (.while (v Place <' v Levels +' k 1) (
      .store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1))) a b t)
    (hBase : a.loc Addr = base) (hLevels : a.loc Levels = levels)
    (hSize : a.loc Size = size) (hPos : 0 ≤ a.loc Place)
    (hPrefix : oracleLightDenseSpan ready base (a.loc Place)) :
    ∃ live, OracleNativeInitializedExec lim P d (.while (v Place <' v Levels +' k 1) (
      .store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1))) a b t ready live ∧
      oracleLightDenseSpan live base (levels+1) ∧ b.loc Addr = base ∧ b.loc Levels = levels ∧ b.loc Size = size := by
  generalize hCode : Stmt.while (v Place <' v Levels +' k 1)
    (.store (v Addr +' v Place) (k 0) ;; .set Place (v Place +' k 1)) = s at h
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    have hEnd : levels+1 ≤ before.loc Place := by simpa [Cond.Holds,Expr.val,Op.eval,hLevels] using hf
    exact ⟨ready,.whileFalse hs hf (by trivial),fun i hi hi' => hPrefix i hi (by omega),hBase,hLevels,hSize⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    cases hStep with | seq hStore hInc =>
    cases hStore with | store hAddr hZero hFits =>
    cases hInc with | set hSafe =>
    have hCell : (v Addr +' v Place).val before = base+before.loc Place := by
      simp [Expr.val,Op.eval,hBase]
    obtain ⟨live,hTrace,hSpan,hAddr',hLevels',hSize'⟩ := ih
      (ready := insert ((v Addr +' v Place).val before) ready)
      (by simpa [Function.update_of_ne] using hBase) (by simpa [Function.update_of_ne] using hLevels)
      (by simpa [Function.update_of_ne] using hSize) (by simp [Expr.val,Op.eval]; omega) (by
        intro i hi he
        change i < _ at he
        simp [Expr.val,Op.eval,Function.update_self] at he
        by_cases hEq : i = before.loc Place
        · exact Set.mem_insert_iff.mpr (Or.inl (by simpa only [hEq] using hCell.symm))
        · exact Set.mem_insert_of_mem _ (hPrefix i hi (by omega))) rfl
    exact ⟨live,.whileTrue hs ht (by trivial) (.seq (.store hAddr hZero hFits
      (by constructor <;> trivial) trivial) (.set hSafe (by trivial))) hTrace,hSpan,hAddr',hLevels',hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem lowBinomFirst_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d binomFirst a b t) :
    ∃ live, OracleNativeInitializedExec lim P d binomFirst a b t ready live ∧
      oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1) ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  unfold binomFirst at h ⊢
  cases h with | seq hStore hRest =>
  cases hStore with | store hAddr hOne hFits =>
  cases hRest with | seq hIndex hLoop =>
  cases hIndex with | set hStart =>
  obtain ⟨live,hTrack,hSpan,hBase,hLevels,hSize⟩ := lowBinomFirstLoop_initialized
    (ready := insert (a.loc Addr) ready) (base := a.loc Addr) (levels := a.loc Levels)
    (size := a.loc Size) hLoop (by simp) (by simp) (by simp)
    (by simp [Expr.val]) (by
      intro i hi hEnd
      simp [Expr.val] at hEnd
      have hZero : i = 0 := by omega
      subst i
      simp)
  exact ⟨live,.seq (.store hAddr hOne hFits trivial trivial)
    (.seq (.set hStart trivial) hTrack),hSpan,hBase,hLevels,hSize⟩

private theorem lowBinomInner_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {live : Set ℤ}
    (h : Exec lim P d binomInner a b t)
    (hPlace : a.loc Place ≤ a.loc Levels)
    (hSpan : oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1)) :
    OracleNativeInitializedExec lim P d binomInner a b t live live ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  unfold binomInner at h ⊢
  generalize hCode : Stmt.while (k 0 <' v Place) binomPlace = s at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl,rfl,rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hPos : 0 < before.loc Place := by simpa [Cond.Holds,Expr.val] using ht
    have hHere := hSpan (before.loc Place) (by omega) (by omega)
    have hPrev := hSpan (before.loc Place-1) (by omega) (by omega)
    unfold binomPlace at hStep
    cases hStep with | seq hStore hSet =>
    cases hStore with | store hAddr hVal hFits =>
    cases hSet with | set hSafe =>
    obtain ⟨hTrack,hBase',hLevels',hSize'⟩ := ih (by simp [Expr.val,Op.eval]; omega)
      (by simpa [Function.update_of_ne] using hSpan) rfl
    have hStore' := OracleNativeInitializedExec.store (P := P) (d := dep) (r := live) hAddr hVal hFits
      (by constructor <;> trivial) (by
        refine ⟨⟨by trivial,?_⟩,⟨by constructor <;> trivial,?_⟩⟩
        · simpa [Expr.val,Op.eval] using hHere
        · simpa [Expr.val,Op.eval,Int.add_sub_assoc] using hPrev)
    rw [Set.insert_eq_of_mem (by simpa [Expr.val,Op.eval] using hHere)] at hStore'
    exact ⟨.whileTrue hs ht (by trivial) (.seq hStore' (.set hSafe (by trivial))) hTrack,
      by simpa [Function.update_of_ne] using hBase',by simpa [Function.update_of_ne] using hLevels',
      by simpa [Function.update_of_ne] using hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private theorem lowBinomRows_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {live : Set ℤ}
    (h : Exec lim P d (.while (v Row <' v Levels) binomRow) a b t)
    (hSpan : oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1)) :
    OracleNativeInitializedExec lim P d (.while (v Row <' v Levels) binomRow) a b t live live ∧
      b.loc Addr = a.loc Addr ∧ b.loc Levels = a.loc Levels ∧ b.loc Size = a.loc Size := by
  generalize hCode : Stmt.while (v Row <' v Levels) binomRow = s at h
  induction h with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    exact ⟨.whileFalse hs hf (by trivial),rfl,rfl,rfl⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    unfold binomRow at hStep
    cases hStep with | seq hPlace hRest =>
    cases hRest with | seq hInner hInc =>
    cases hPlace with | set hPlace =>
    obtain ⟨hTrack,hBase,hLevels,hSize⟩ := lowBinomInner_initialized hInner
      (by simp [Expr.val]) (by simpa using hSpan)
    cases hInc with | set hSafe =>
    obtain ⟨hTrack',hBase',hLevels',hSize'⟩ := ih
      (by simpa [hBase,hLevels] using hSpan) rfl
    exact ⟨.whileTrue hs ht (by trivial) (.seq (.set hPlace trivial)
      (.seq hTrack (.set hSafe (by trivial)))) hTrack',
      by simpa [hBase] using hBase',by simpa [hLevels] using hLevels',by simpa [hSize] using hSize'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- The imported Pascal routine initializes row zero before reading the
triangle in place. This proof supplies the native memory trace used by
the channel-card and residual-weight producers. -/
theorem oracleLightBinom_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {ready : Set ℤ}
    (h : Exec lim P d binomBody a b t)
    (hS : 0 ≤ a.loc Size) (hSL : a.loc Size ≤ a.loc Levels) :
    ∃ live, OracleNativeInitializedExec lim P d binomBody a b t ready live ∧
      oracleLightDenseSpan live (a.loc Addr) (a.loc Levels+1) := by
  unfold binomBody at h ⊢
  cases h with | seq hFirst hRest =>
  cases hRest with | seq hRows hReturn =>
  obtain ⟨live,hTrackF,hSpan,hBase,hLevels,hSize⟩ := lowBinomFirst_initialized (ready := ready) hFirst
  obtain ⟨hTrackR,hBase',hLevels',hSize'⟩ := lowBinomRows_initialized hRows
    (by simpa [hBase,hLevels] using hSpan)
  cases hReturn with | set hSafe =>
  refine ⟨live,.seq hTrackF (.seq hTrackR (.set hSafe ⟨by trivial,?_⟩)),hSpan⟩
  simpa [Expr.val,Op.eval,hBase',hSize',hBase,hSize] using hSpan (a.loc Size) hS (by omega)

private def lowResidualWeightsWork (pBinom : ℕ) : Stmt :=
  .call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
  .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
  .set 4 (k 0 -' v 4)

private theorem lowResidualWeightsLoop_initialized
    {lim : Limits} {P : Program} {d t pBinom : ℕ} {a b : State} {ready : Set ℤ}
    {base sites cutoff : ℤ}
    (hb : P[pBinom]? = some binomBody)
    (h : Exec lim P d (oracleLightDenseCountedLoop 5 2 (lowResidualWeightsWork pBinom)) a b t)
    (hBase : a.loc 0 = base) (hSites : a.loc 1 = sites) (hCut : a.loc 2 = cutoff)
    (hLegal : cutoff ≤ sites) (hPos : 0 ≤ a.loc 5) (hMax : a.loc 5 ≤ cutoff)
    (hSuffix : oracleLightDenseSpan ready (base+(cutoff-a.loc 5)) (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightDenseCountedLoop 5 2 (lowResidualWeightsWork pBinom)) a b t ready final ∧
      oracleLightDenseSpan final base cutoff := by
  unfold oracleLightDenseCountedLoop at h ⊢
  generalize hCode : Stmt.while (v 5 <' v 2)
    (lowResidualWeightsWork pBinom ;; .set 5 (v 5 +' k 1)) = s at h
  induction h generalizing ready with
  | @whileFalse dep before c body hs hf =>
    cases hCode
    have hDone : before.loc 5 = cutoff := by
      have hEnd : cutoff ≤ before.loc 5 := by simpa [Cond.Holds,Expr.val,hCut] using hf
      omega
    exact ⟨ready,.whileFalse hs hf (by trivial),by simpa [hDone] using hSuffix⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hBound : before.loc 5 < cutoff := by simpa [Cond.Holds,Expr.val,hCut] using ht
    cases hStep with | seq hWork hInc =>
    unfold lowResidualWeightsWork at hWork
    cases hWork with | seq hCall hRest =>
    cases hRest with | seq hStore hSign =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hb,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨live,hTrace,_⟩ := oracleLightBinom_initialized (ready := ready) hRun
      (by simpa [frame,Expr.val] using hPos)
      (by simp [frame,Expr.val,Op.eval,hSites,hCut]; omega)
    cases hStore with | store hAddr hVal hFit =>
    cases hSign with | set hSign =>
    cases hInc with | set hInc =>
    let addr := base+(cutoff-1-before.loc 5)
    have hAddrVal : addr = (v 0 +' (v 2 -' k 1 -' v 5)).val before := by
      simp [addr,Expr.val,Op.eval,hBase,hCut]
    obtain ⟨final,hTrack,hSpan⟩ := ih (ready := insert addr live)
      (by simpa using hBase) (by simpa using hSites) (by simpa using hCut)
      (by simp [Expr.val,Op.eval]; omega) (by simp [Expr.val,Op.eval]; omega) (by
        intro i hi hI
        simp [Expr.val,Op.eval] at hI ⊢
        by_cases hZ : i = 0
        · exact Set.mem_insert_iff.mpr (Or.inl (by dsimp [addr]; omega))
        · have hCell := hTrace.keeps (hSuffix (i-1) (by omega) (by omega))
          apply Set.mem_insert_of_mem
          convert hCell using 1
          omega) rfl
    refine ⟨final,.whileTrue hs ht (by trivial) (.seq (.seq (.call hSafe ?_ hb hDepth hTrace)
      (.seq (.store hAddr hVal hFit (by repeat' constructor) (by trivial))
        (.set hSign (by trivial)))) (.set hInc (by trivial))) ?_,hSpan⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · rw [hAddrVal] at hTrack
      simpa [Expr.val,Op.eval] using hTrack
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track the actual alternating residual-weight producer. The native
Pascal subroutine initializes its own workspace on each call. -/
theorem oracleLightSelectorLowResidualWeights_initialized
    {lim : Limits} {P : Program} {d t pBinom : ℕ} {a b : State} {ready : Set ℤ}
    (hb : P[pBinom]? = some binomBody)
    (h : Exec lim P d (selectorLowResidualWeightsBody pBinom) a b t)
    (hCutoff : 0 ≤ a.loc 2 ∧ a.loc 2 ≤ a.loc 1) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowResidualWeightsBody pBinom)
      a b t ready final ∧ oracleLightDenseSpan final (a.loc 0) (a.loc 2) := by
  unfold selectorLowResidualWeightsBody at h ⊢
  cases h with | seq hSign hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hSign with | set hSign =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack,hSpan⟩ := lowResidualWeightsLoop_initialized (ready := ready) hb hLoop
    (show _ = a.loc 0 by simp) (show _ = a.loc 1 by simp) (show _ = a.loc 2 by simp)
    hCutoff.2 (by simp [Expr.val]) (by simpa [Expr.val] using hCutoff.1) (by
      intro i hi hI
      simp [Expr.val] at hI
      omega)
  exact ⟨final,.seq (.set hSign (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hTrack) (.set hReturn (by trivial))),hSpan⟩

/-- The initialized trace returns the exact residual weights and its
two-region frame permits reusing the restored coefficient bank. -/
theorem oracleLightSelectorLowResidualWeights_ends
    {lim : Limits} {P : Program}
    {d entry pBinom weights sites cutoff pas : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody) (std : Std lim) (hDepth : d < lim.depth)
    (hCut : cutoff ≤ sites) (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space) (hSep : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    ∃ out t final, t ≤ selectorLowResidualWeightsTime sites cutoff ∧
      OracleNativeInitializedExec lim P d (selectorLowResidualWeightsBody pBinom)
        ⟨frame [weights,sites,cutoff,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final weights cutoff ∧
      (∀ j < cutoff, out.mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
      SameOutside2 μ out.mem weights cutoff pas (sites+2) := by
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := selectorLowResidualWeights_meets he hb std hDepth
    hCut hWeights hPas hSep hWord (μ := μ)
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightSelectorLowResidualWeights_initialized
    (ready := ready) hb hExec (by simp [frame,hCut])
  exact ⟨out,t,final,hTime,hTrack,by simpa [frame] using hSpan,hPost⟩

private def lowChannelCardWork (pBinom pFill : ℕ) : Stmt :=
  .call pBinom [v 1,v 6,v 4] 7 ;;
  .set 8 (v 7 *' v 3) ;;
  .call pFill [v 0 +' v 5,v 8,v 6] 9 ;;
  .set 5 (v 5 +' v 8)

private theorem lowChannelCardLoop_initialized
    {lim : Limits} {P : Program} {d t pBinom pFill sites shifts cutoff pas : ℕ}
    {a b : State} {ready : Set ℤ} {base : ℤ}
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hPas : pas+(sites+2) ≤ lim.space) (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word)
    (hCut : cutoff ≤ sites+1)
    (h : Exec lim P d (oracleLightDenseCountedLoop 6 2 (lowChannelCardWork pBinom pFill)) a b t)
    (hBase : a.loc 0 = base) (hSites : a.loc 1 = sites) (hCutoff : a.loc 2 = cutoff)
    (hShifts : a.loc 3 = shifts) (hPasLoc : a.loc 4 = pas)
    (i : ℕ) (hI : a.loc 6 = i) (hi : i ≤ cutoff)
    (hOffset : a.loc 5 = selectorLowChannelCardPrefix sites shifts i)
    (hPrefix : oracleLightDenseSpan ready base (a.loc 5)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (oracleLightDenseCountedLoop 6 2 (lowChannelCardWork pBinom pFill)) a b t ready final ∧
      oracleLightDenseSpan final base (selectorLowChannelCardPrefix sites shifts cutoff) := by
  unfold oracleLightDenseCountedLoop at h ⊢
  generalize hCode : Stmt.while (v 6 <' v 2)
    (lowChannelCardWork pBinom pFill ;; .set 6 (v 6 +' k 1)) = s at h
  induction h generalizing i ready with
  | @whileFalse dep before c body hs hn =>
    cases hCode
    have hDone : i = cutoff := by
      have hEnd : (cutoff : ℤ) ≤ i := by simpa [Cond.Holds,Expr.val,hI,hCutoff] using hn
      omega
    exact ⟨ready,.whileFalse hs hn (by trivial),by simpa [hOffset,hDone] using hPrefix⟩
  | @whileTrue dep before mid after c body t₁ t₂ hs ht hStep hTail _ ih =>
    cases hCode
    have hBound : i < cutoff := by
      have ht' : (i : ℤ) < cutoff := by simpa [Cond.Holds,Expr.val,hI,hCutoff] using ht
      exact_mod_cast ht'
    have hiSites : i ≤ sites := by omega
    cases hStep with | seq hWork hInc =>
    unfold lowChannelCardWork at hWork
    cases hWork with | seq hCall hRest =>
    cases hRest with | seq hLen hRest =>
    cases hRest with | seq hFill hAdd =>
    cases hCall with | call hSafe hGet hDepth hRun =>
    rw [hb,Option.some.injEq] at hGet
    cases hGet
    obtain ⟨binomOut,binomFuel,hSpec,_,hPost⟩ := binom_spec
      (μ := before.mem) (L := sites) (m := i) (pas := pas) (d := dep+1) std hPas hiSites hWord
    have hEq := oracleNativeExec_unique hRun
      (by simpa [Expr.val,hSites,hI,hPasLoc] using hSpec)
    rcases hEq with ⟨rfl,_⟩
    have hVal := hPost.1
    obtain ⟨live,hBinom,_⟩ := oracleLightBinom_initialized (ready := ready) hRun
      (by simp [frame,Expr.val,hI])
      (by simpa [frame,Expr.val,hI,hSites] using (show (i : ℤ) ≤ sites by exact_mod_cast hiSites))
    cases hLen with | set hLen =>
    cases hFill with | call hFillSafe hFillGet hFillDepth hFillRun =>
    rw [hf,Option.some.injEq] at hFillGet
    cases hFillGet
    obtain ⟨readied,hFillTrack,hFillSpan⟩ := oracleLightFill_initialized (r := live) hFillRun
    have hFillSpan' : oracleLightDenseSpan readied (base+before.loc 5) (sites.choose i*shifts : ℕ) := by
      simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,hBase,hShifts,hVal,Nat.cast_mul] using hFillSpan
    cases hAdd with | set hAdd =>
    cases hInc with | set hInc =>
    have hProg : (selectorLowChannelCardPrefix sites shifts (i+1) : ℤ) =
        before.loc 5+(sites.choose i*shifts : ℕ) := by
      rw [selectorLowChannelCardPrefix_succ,Nat.cast_add,hOffset]
    obtain ⟨final,hTrack,hSpan⟩ := ih (ready := readied)
      (by simpa using hBase) (by simpa using hSites) (by simpa using hCutoff)
      (by simpa using hShifts) (by simpa using hPasLoc) (i+1)
      (by simp [Expr.val,Op.eval,hI]) (by omega)
      (by simpa [Expr.val,Op.eval,hShifts,hVal,Nat.cast_mul] using hProg.symm) (by
        intro z hz hEnd
        simp [Expr.val,Op.eval,hShifts,hVal] at hEnd
        by_cases hp : z < before.loc 5
        · exact hFillTrack.keeps (hBinom.keeps (hPrefix z hz hp))
        · have hCell := hFillSpan' (z-before.loc 5) (by omega) (by push_cast; omega)
          convert hCell using 1
          omega) rfl
    refine ⟨final,.whileTrue hs ht (by trivial) (.seq (.seq (.call hSafe ?_ hb hDepth hBinom)
      (.seq (.set hLen (by trivial)) (.seq (.call hFillSafe ?_ hf hFillDepth hFillTrack)
        (.set hAdd (by trivial))))) (.set hInc (by trivial))) hTrack,hSpan⟩
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl <;> rfl) _ _
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

/-- Track the shared channel-card table, written in the graded channel
order with every translation pair of a channel adjacent. -/
theorem oracleLightSelectorLowChannelCardinality_initialized
    {lim : Limits} {P : Program} {d t pBinom pFill dst sites shifts cutoff pas : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hPas : pas+(sites+2) ≤ lim.space)
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) (hCut : cutoff ≤ sites+1)
    (h : Exec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
      ⟨frame [dst,sites,cutoff,shifts,pas],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
      ⟨frame [dst,sites,cutoff,shifts,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst (selectorLowChannelCardPrefix sites shifts cutoff) := by
  unfold selectorLowChannelCardinalityBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hRest with | seq hFor hReturn =>
  cases hZero with | set hZero =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndex =>
  cases hReturn with | set hReturn =>
  obtain ⟨final,hTrack,hSpan⟩ := lowChannelCardLoop_initialized (ready := ready) (shifts := shifts) (cutoff := cutoff) hb hf std hPas hWord hCut hLoop
    (base := dst) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) 0 (by simp [Expr.val]) (by omega)
    (by simp [Expr.val,selectorLowChannelCardPrefix])
    (by intro i hi hI; simp [Expr.val] at hI; omega)
  exact ⟨final,.seq (.set hZero (by trivial))
    (.seq (.seq (.set hIndex (by trivial)) hTrack) (.set hReturn (by trivial))),hSpan⟩

/-- The shared graded card table supplies the exact scalar batch card
at every physical copy ordinal, with an initialized native trace. -/
theorem oracleLightSelectorLowGradedCopyCardinality_ends
    {lim : Limits} {P : Program}
    {d entry pBinom pFill dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    dst+copies ≤ lim.space → pas+(sites+2) ≤ lim.space →
    (translations : ℤ) ≤ lim.word → Apart dst copies pas (sites+2) →
    ((2^sites : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations cutoff ∧
      OracleNativeInitializedExec lim P d (selectorLowChannelCardinalityBody pBinom pFill)
        ⟨frame [dst,sites,cutoff,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final dst copies ∧
      (∀ c : Fin copies, out.mem (dst+c.val) =
        (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
      SameOutside2 μ out.mem dst copies pas (sites+2) := by
  intro sites translations copies hOut hPas hShift hApart hWord
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ :=
    selectorLowGradedCopyCardinality_meets (μ := μ) (M := M) (shiftsL := shiftsL) (shiftsR := shiftsR)
      he hb hf std hDepth hCut hOut hPas hShift hApart hWord
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightSelectorLowChannelCardinality_initialized
    (ready := ready) hb hf std hPas hWord hCut hExec
  exact ⟨out,t,final,hTime,hTrack,hSpan,hPost⟩

/-- Build both readout tables once, reusing the same Pascal workspace.
Arguments are the card and weight bases, sites, cutoff, translation-pair
count, and Pascal base. -/
def oracleLightSelectorLowReadoutTablesBody (pCards pWeights : ℕ) : Stmt :=
  .call pCards [v 0,v 2,v 3,v 4,v 5] 6 ;;
  .call pWeights [v 1,v 2,v 3,v 5] 0

theorem oracleLightSelectorLowReadoutTables_ends
    {lim : Limits} {P : Program}
    {d pCards pWeights pBinom pFill sizes weights M cutoff shiftsL shiftsR pas : ℕ}
    {μ : ℕ → ℤ} {ready : Set ℤ}
    (hc : P[pCards]? = some (selectorLowChannelCardinalityBody pBinom pFill))
    (hw : P[pWeights]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody) (hf : P[pFill]? = some fillBody)
    (std : Std lim) (hDepth : d+1 < lim.depth) :
    let sites := Fintype.card (LowRunSite M)
    let translations := shiftsL*shiftsR
    let copies := selectorLowChannelCardPrefix sites translations cutoff
    cutoff ≤ sites → sizes+copies ≤ lim.space → weights+cutoff ≤ lim.space →
    pas+(sites+2) ≤ lim.space → (translations : ℤ) ≤ lim.word →
    Apart sizes copies pas (sites+2) → Apart weights cutoff pas (sites+2) →
    Apart sizes copies weights cutoff → ((2^sites : ℕ) : ℤ) ≤ lim.word →
    ∃ out t final, t ≤ selectorLowChannelCardinalityTime sites translations cutoff +
        selectorLowResidualWeightsTime sites cutoff + 13 ∧
      OracleNativeInitializedExec lim P d (oracleLightSelectorLowReadoutTablesBody pCards pWeights)
        ⟨frame [sizes,weights,sites,cutoff,translations,pas],μ⟩ out t ready final ∧
      oracleLightDenseSpan final sizes copies ∧ oracleLightDenseSpan final weights cutoff ∧
      (∀ c : Fin copies, out.mem (sizes+c.val) =
        (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
      (∀ j < cutoff, out.mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
      (∀ j, Outside sizes copies j → Outside weights cutoff j → Outside pas (sites+2) j →
        out.mem j = μ j) := by
  intro sites translations copies hCut hSizes hWeights hPas hShift hCP hWP hCW hPow
  obtain ⟨cardOut,tC,live,hTimeC,hTrackC,hSpanC,hValC,hFrameC⟩ :=
    oracleLightSelectorLowGradedCopyCardinality_ends (ready := ready) (μ := μ) (M := M)
      (shiftsL := shiftsL) (shiftsR := shiftsR) hc hb hf std (by omega : d+1 < lim.depth)
      (by omega : cutoff ≤ Fintype.card (LowRunSite M)+1) hSizes hPas hShift hCP hPow
  obtain ⟨weightOut,tW,final,hTimeW,hTrackW,hSpanW,hValW,hFrameW⟩ :=
    oracleLightSelectorLowResidualWeights_ends (μ := cardOut.mem) (ready := live)
      hw hb std (by omega : d+1 < lim.depth) hCut hWeights hPas hWP hPow
  let start : State := ⟨frame [sizes,weights,sites,cutoff,translations,pas],μ⟩
  let center : State := ⟨Function.update start.loc 6 (cardOut.loc 0),cardOut.mem⟩
  let out : State := ⟨Function.update center.loc 0 (weightOut.loc 0),weightOut.mem⟩
  have hSpace := std.space_le
  have hSites : (sites : ℤ) ≤ lim.word := by omega
  have hCutoff : (cutoff : ℤ) ≤ lim.word := by omega
  have hSizesWord : (sizes : ℤ) ≤ lim.word := by omega
  have hWeightsWord : (weights : ℤ) ≤ lim.word := by omega
  have hPasWord : (pas : ℤ) ≤ lim.word := by omega
  have hFirst : OracleNativeInitializedExec lim P d (.call pCards [v 0,v 2,v 3,v 4,v 5] 6)
      start center (7+tC) ready live := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> light_side [start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hc
    · omega
    · simpa [start,frame,Expr.val,sites,translations] using hTrackC
  have hSecond : OracleNativeInitializedExec lim P d (.call pWeights [v 1,v 2,v 3,v 5] 0)
      center out (6+tW) live final := by
    apply OracleNativeInitializedExec.call
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl <;> light_side [center,start]
    · intro e he
      exact oracleNativeRegisterExpr_reads (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl <;> rfl) _ _
    · exact hw
    · omega
    · simpa [center,start,frame,Expr.val] using hTrackW
  change tC ≤ selectorLowChannelCardinalityTime sites translations cutoff at hTimeC
  refine ⟨out,(7+tC)+(6+tW),final,by omega,.seq hFirst hSecond,
    fun i hi hEnd => hTrackW.keeps (hSpanC i hi hEnd),hSpanW,?_,hValW,?_⟩
  · intro c
    have hC := c.isLt
    exact (hFrameW (sizes+c.val) ⟨by unfold Apart at hCW; unfold Outside; omega,
      by unfold Apart at hCP; unfold Outside; omega⟩).trans (hValC c)
  · intro j hSize hWeight hScratch
    exact (hFrameW _ ⟨hWeight,hScratch⟩).trans (hFrameC _ ⟨hSize,hScratch⟩)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open APSP.PriceCertificate
open scoped Matrix

/-- Order each retained and omitted coordinate by its local locator,
then pack the regional direct sum into physical coordinates. -/
def oracleLightProductLocatorIndex {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (Q : ∀ i, WalshBandBlock (m i) (k i)) : Fin M ⊕ Fin K ≃ Fin (M+K) :=
  (Equiv.sumCongr em.symm ek.symm).trans
    ((Equiv.sigmaSumDistrib (fun i => Fin (m i)) (fun i => Fin (k i))).symm.trans
      ((Equiv.sigmaCongrRight (fun i => binaryLocatorIndex (m i) (k i) (Q i))).trans ep))

/-- Retained columns of the packed direct-sum locator. -/
def oracleLightProductLocator {M K : ℕ} (e : Fin M ⊕ Fin K ≃ Fin (M+K)) :
    WalshBandBlock M K :=
  ⟨Finset.univ.map ⟨fun i => e (.inl i),fun _ _ h => Sum.inl.inj (e.injective h)⟩,by simp⟩

theorem oracleLightProductLocator_mem {M K : ℕ} (e : Fin M ⊕ Fin K ≃ Fin (M+K))
    (p : Fin (M+K)) : p ∈ (oracleLightProductLocator e).val ↔ ∃ i : Fin M, e (.inl i) = p := by
  simp only [oracleLightProductLocator, Finset.mem_map, Finset.mem_univ, true_and]
  rfl

theorem oracleLightProductLocator_local_mem {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (Q : ∀ i, WalshBandBlock (m i) (k i)) (i : I) (p : Fin (m i+k i)) :
    ep ⟨i,p⟩ ∈ (oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep Q)).val ↔
      p ∈ (Q i).val := by
  rw [oracleLightProductLocator_mem]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : ep ⟨(em.symm j).1,binaryLocatorIndex (m (em.symm j).1)
        (k (em.symm j).1) (Q (em.symm j).1) (.inl (em.symm j).2)⟩ = ep ⟨i,p⟩ := hj
    generalize hA : em.symm j = a at hj'
    rcases a with ⟨b,t⟩
    change ep ⟨b,binaryLocatorIndex (m b) (k b) (Q b) (.inl t)⟩ = ep ⟨i,p⟩ at hj'
    have hs := ep.injective hj'
    have hFirst : b = i := congrArg Sigma.fst hs
    subst i
    have he := (Sigma.mk.inj_iff.mp hs).2.eq
    rw [← he]
    exact binaryLocatorIndex_left _ _ _ _
  · intro hp
    obtain ⟨t,rfl⟩ := (binaryLocatorIndex (m i) (k i) (Q i)).surjective p
    cases t with
    | inl j =>
      refine ⟨em ⟨i,j⟩,?_⟩
      have he := em.symm_apply_apply ⟨i,j⟩
      change ep ⟨(em.symm (em ⟨i,j⟩)).1, binaryLocatorIndex _ _ (Q (em.symm (em ⟨i,j⟩)).1)
        (.inl (em.symm (em ⟨i,j⟩)).2)⟩ = _
      rw [he]
    | inr j => exact (binaryLocatorIndex_right _ _ _ _ hp).elim

open Classical in
/-- Pack the block-diagonal encoder matrices into the physical layout. -/
noncomputable def oracleLightProductLocatorMatrices {I : Type*} [DecidableEq I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (pair : ∀ i, BinaryLocatorMatrixPair (m i) (k i)) : BinaryLocatorMatrixPair M K :=
  (Matrix.reindex em ep (Matrix.blockDiagonal' fun i => (pair i).1),
   Matrix.reindex ek ep (Matrix.blockDiagonal' fun i => (pair i).2))


/-- A tuple of local catalog entries uniquely identifies its packed locator. -/
def oracleLightProductLocatorEmbedding {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    (∀ i, ↥(localCatalog i)) ↪ WalshBandBlock M K where
  toFun tuple := oracleLightProductLocator
    (oracleLightProductLocatorIndex em ek ep fun i => (tuple i).val)
  inj' := by
    intro left right h
    funext i
    apply Subtype.ext
    apply Subtype.ext
    ext p
    rw [← oracleLightProductLocator_local_mem em ek ep (fun j => (left j).val),
      ← oracleLightProductLocator_local_mem em ek ep (fun j => (right j).val)]
    exact Iff.of_eq (congrArg (fun Q : WalshBandBlock M K => ep ⟨i,p⟩ ∈ Q.val) h)

open Classical in
noncomputable def oracleLightProductCatalog {I : Type*} [Fintype I]
    {m k : I → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (localCatalog : ∀ i, Finset (WalshBandBlock (m i) (k i))) :
    Finset (WalshBandBlock M K) :=
  Finset.univ.map (oracleLightProductLocatorEmbedding em ek ep localCatalog)










/-- Read a product locator by making one local lookup in each of the two
catalogs. The packed rank uses the second catalog size as the radix. -/
def oracleLightProductCatalogRead {m k : Fin 2 → ℕ} {M K : ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin 2 → ℕ)
    (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (count 0 * count 1)) : WalshBandBlock M K :=
  let ij : Fin (count 0) × Fin (count 1) := finProdFinEquiv.symm rank
  let ranks := (piFinTwoEquiv (fun i => Fin (count i))).symm ij
  oracleLightProductLocator (oracleLightProductLocatorIndex em ek ep (fun i => read i (ranks i)))



open Light in
/-- ABI: [rank, rightCount, fr, powers, bits, dst, leftTable, rightTable].
Return the left locator mask and store the right mask at dst. -/
def oracleLightProductCatalogMasksBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 2,v 3,v 4,v 5] 8 ;;
  .set 0 (M (v 6 +' v 8)) ;;
  .store (v 5) (M (v 7 +' M (v 5)))




open Light in
/-- Return the packed physical mask. Argument 8 is the power of two
that shifts the second region above the first. -/
def oracleLightProductCatalogPackedMaskBody (pMasks : ℕ) : Stmt :=
  .call pMasks [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7] 0 ;;
  .set 0 (v 0 +' v 8 *' M (v 5))




/-- Keep the physical label-plane ABI while selecting locators in the order
of the regional reader. The route and operand tables can use this same order. -/
def oracleLightProductSuffixRank {M K blocks : ℕ} {good : Finset (WalshBandBlock M K)}
    (catalog : Fin blocks ≃ ↥good) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  let labels := (Equiv.prodCongr (walshWordIndex K) (walshWordIndex K)).trans finProdFinEquiv
  let packed := (Equiv.prodCongr catalog.symm labels).trans finProdFinEquiv
  packed.trans (finCongr (by
    have hBlocks : blocks = good.card := by
      simpa using Fintype.card_congr catalog
    rw [selectorPhysicalBandWidth, hBlocks, ← mul_pow]
    rfl))



/-- The physical sites of a region are the image of its local coordinates. -/
def oracleLightProductRegionSites {I : Type*} {m k : I → ℕ} {M K : ℕ}
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K)) (i : I) :
    Finset (Fin (M+K)) :=
  Finset.univ.map ⟨fun p => ep ⟨i,p⟩, fun _ _ h => (Sigma.mk.inj_iff.mp (ep.injective h)).2.eq⟩












/-- Balance the physical and private sizes independently, then take their
difference. Monotonicity ensures each region has room for its quota. -/
def oracleLightBalancedOrdinarySize (F M K : ℕ) (i : Fin F) : ℕ :=
  balancedPartSize F (M+K) i - balancedPartSize F M i

theorem oracleLightBalancedPart_siteSize (F M K : ℕ) (i : Fin F) :
    balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i =
      balancedPartSize F (M+K) i := by
  exact Nat.add_sub_of_le (balancedPartSize_mono (Nat.le_add_right M K) i)

def oracleLightBalancedPartSites (F M K : ℕ) [NeZero F] :
    (Σ i : Fin F, Fin (balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i)) ≃
      Fin (M+K) :=
  (Equiv.sigmaCongrRight (fun i => finCongr (oracleLightBalancedPart_siteSize F M K i))).trans
    (balancedPartsEquiv F (M+K)).symm

theorem oracleLightBalancedOrdinarySize_sum (F M K : ℕ) [NeZero F] :
    ∑ i : Fin F, oracleLightBalancedOrdinarySize F M K i = K := by
  have h : (∑ i : Fin F, (balancedPartSize F M i + oracleLightBalancedOrdinarySize F M K i)) =
      M+K := by
    simp_rw [oracleLightBalancedPart_siteSize]
    exact balancedPartSize_sum F (M+K)
  rw [Finset.sum_add_distrib, balancedPartSize_sum] at h
  exact Nat.add_left_cancel h


noncomputable def oracleLightBalancedOrdinaryIndex (F M K : ℕ) [NeZero F] :
    (Σ i : Fin F, Fin (oracleLightBalancedOrdinarySize F M K i)) ≃ Fin K :=
  Fintype.equivFinOfCardEq (by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      oracleLightBalancedOrdinarySize_sum F M K)

noncomputable def oracleLightBalancedGoodCatalog (F M K : ℕ) [NeZero F] :
    Finset (WalshBandBlock M K) :=
  oracleLightProductCatalog (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    (fun i => selectorPhysicalGoodCatalog (balancedPartSize F M i)
      (oracleLightBalancedOrdinarySize F M K i))


noncomputable def oracleLightBalancedLocatorMatrices (F M K : ℕ) [NeZero F] :
    BinaryLocatorMatrixPair M K :=
  oracleLightProductLocatorMatrices (balancedPartsEquiv F M).symm
    (oracleLightBalancedOrdinaryIndex F M K) (oracleLightBalancedPartSites F M K)
    (fun i => deterministicBinaryLocatorMatrices (balancedPartSize F M i)
      (oracleLightBalancedOrdinarySize F M K i) Finset.univ)




/-- A mixed-radix catalog rank selects one local entry in every geometric part. -/
def oracleLightFiniteProductCatalogRead {F M K : ℕ} {m k : Fin F → ℕ}
    (em : (Σ i, Fin (m i)) ≃ Fin M) (ek : (Σ i, Fin (k i)) ≃ Fin K)
    (ep : (Σ i, Fin (m i+k i)) ≃ Fin (M+K))
    (count : Fin F → ℕ) (read : ∀ i, Fin (count i) → WalshBandBlock (m i) (k i))
    (rank : Fin (∏ i, count i)) : WalshBandBlock M K :=
  oracleLightProductLocator
    (oracleLightProductLocatorIndex em ek ep (fun i => read i (finPiFinEquiv.symm rank i)))




open Light in
/-- ABI: [rank, prefixProduct, radix, fr, powers, bits, scratch].
Return the local catalog rank at one mixed-radix coordinate. -/
def oracleLightFiniteProductDigitBody (pDivmod pMod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 3,v 4,v 5,v 6] 7 ;;
  .call pMod [v 7,v 2,v 3] 0


open Light in
/-- The first seven arguments match the digit reader. Argument 7 is
the base of the current region's mask table. -/
def oracleLightFiniteProductReadMaskBody (pDigit : ℕ) : Stmt :=
  .call pDigit [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (M (v 7 +' v 8))





theorem oracleLightWalshWordIndex_eq_sum {n : ℕ} (word : Fin n → Bool) :
    (walshWordIndex n word).val = ∑ j : Fin n, (if word j then 2^j.val else 0) := by
  induction n with
  | zero =>
    have h : (walshWordIndex 0 word).val < 1 := (walshWordIndex 0 word).isLt
    simp only [Fin.sum_univ_zero]
    omega
  | succ n ih =>
    conv_lhs => rw [← Fin.snoc_init_self word, walshWordIndex_snoc, ih]
    rw [Fin.sum_univ_castSucc]
    rfl




open Light in
/-- The two descriptor arrays hold the selected local mask and the
power for each physical site. Use that site's output cell as scratch. -/
def oracleLightPhysicalMaskBitsBody (pBit : ℕ) : Stmt :=
  .for 7 (v 6) (
    .call pBit [M (v 0 +' v 7),M (v 1 +' v 7),k 2,v 2,v 3,v 4,v 5 +' v 7] 8 ;;
    .store (v 5 +' v 7) (v 8)) ;;
  .set 0 (k 0)



open Light in
/-- Generate site bits into the temporary buffer and return the packed word. -/
def oracleLightPhysicalMaskAssembleBody (pBits pPack : ℕ) : Stmt :=
  .call pBits [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 7 ;;
  .call pPack [v 5,v 3,v 6] 0



open Light in
/-- ABI: [regionMasks, regions, fr, powers, bits, masks, places, sites].
Each physical site reads one selected regional mask and its local place. -/
def oracleLightBalancedMaskDescriptorsBody (pDivmod : ℕ) : Stmt :=
  .for 8 (v 7) (
    .call pDivmod [v 8,v 1,v 2,v 3,v 4,v 6 +' v 8] 9 ;;
    .store (v 5 +' v 8) (M (v 0 +' M (v 6 +' v 8))) ;;
    .store (v 6 +' v 8) (M (v 3 +' v 9))) ;;
  .set 0 (k 0)


open Light in
/-- ABI: [rank, regions, counts, radixPlaces, tables, fr, powers, bits, dst].
Read one mask per region, using the destination cell as the lookup scratch. -/
def oracleLightFiniteProductReadMasksBody (pRead : ℕ) : Stmt :=
  .for 9 (v 1) (
    .call pRead [v 0,M (v 3 +' v 9),M (v 2 +' v 9),v 5,v 6,v 7,
      v 8 +' v 9,M (v 4 +' v 9)] 10 ;;
    .store (v 8 +' v 9) (v 10)) ;;
  .set 0 (k 0)


open Light in
/-- Produce a packed catalog mask using regional lookups, descriptor
expansion, and bit assembly in that order. -/
def oracleLightBalancedCatalogMaskBody (pRead pDescriptors pAssemble : ℕ) : Stmt :=
  .call pRead [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pDescriptors [v 8,v 1,v 5,v 6,v 7,v 9,v 10,v 12] 13 ;;
  .call pAssemble [v 9,v 10,v 5,v 6,v 7,v 11,v 12] 0


end APSPResearch

end
