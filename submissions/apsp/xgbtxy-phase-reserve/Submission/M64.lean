import Submission.M31
import Submission.M32
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M60
import Submission.M61
import Submission.M62
import Submission.M63
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- For a fixed private-site count, store all order-specific tables in
a square array. The unused lower part of each row is left alone. -/
def oracleLightLCMWeightSweepBody : Stmt :=
  .set 7 (v 0 +' k 1) ;;
  .for 5 (v 7)
    (.call 54 [v 5,v 0,v 3,v 1,v 2,v 4 +' v 5 *' (v 0 +' k 1)] 6) ;;
  .set 0 (k 0)

def oracleLightLCMWeightSweepProcedures : Program :=
  oracleLightLCMWeightEntryProcedures ++ [oracleLightLCMWeightSweepBody]

def oracleLightLCMWeightSweepTime (H : ℕ) : ℕ :=
  (H+1)*(2000*(H+1)^3+60)+20





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Run the all-order weight sweep and seed one ranked table from its
selected order row. Both helpers share the existing binary powers. -/
def oracleLightLCMSeedEntryBody : Stmt :=
  .call 56 [v 0,v 1,v 2,v 3,v 4] 11 ;;
  .call 58 [v 5,v 6,v 7,v 8,v 4 +' v 9 *' (v 0 +' k 1),v 10] 0

def oracleLightLCMSeedEntryProcedures : Program :=
  oracleLightLCMWeightSweepProcedures ++
    [selectorHighRedistributionWeightReadBody,selectorHighRedistributionSeedSweepBody 57,
      oracleLightLCMSeedEntryBody]

def oracleLightLCMSeedEntryTime (H count : ℕ) : ℕ :=
  oracleLightLCMWeightSweepTime H+selectorHighRedistributionSeedSweepTime count+55



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The actual high table entry runs the native seed writer, then
applies all prescribed capped zeta passes. -/
def oracleLightLCMSeedZetaBody : Stmt :=
  .call 59 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 13 ;;
  .call 61 [v 5,v 11,v 12,v 10] 0

def oracleLightLCMSeedZetaProcedures : Program :=
  oracleLightLCMSeedEntryProcedures ++
    [selectorHighZetaPassBody,selectorHighZetaScheduleBody 60,oracleLightLCMSeedZetaBody]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaRead (j : ℕ) : Expr := M (M (v 1 +' (k 5 *' v 3 +' k j)))

private def zetaValue : Expr :=
  zetaRead 0 +' zetaRead 1 +' zetaRead 2 +' zetaRead 3 +' zetaRead 4

private def zetaStep : Stmt := .store (v 2 +' v 3) zetaValue ;; .set 3 (v 3 +' k 1)

private def zetaLoop : Stmt := .while (v 3 <' v 0) zetaStep

private theorem zetaRead_initialized {σ : State} {ready : Set ℤ}
    {j count links : ℕ} {ptr : ℕ → ℕ → ℕ}
    (hLinks : σ.loc 1 = links) (hIdx : 0 ≤ σ.loc 3) (hEnd : σ.loc 3 < count)
    (hJ : j < 5)
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, σ.mem (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    OracleNativeExpressionReads σ ready (zetaRead j) := by
  let i := σ.loc 3 |>.toNat
  have hi : (i : ℤ) = σ.loc 3 := Int.toNat_of_nonneg hIdx
  have hiLt : i < count := by omega
  have hOff : 5*i+j < 5*count := by omega
  have hCell := hL ((5*i+j : ℕ) : ℤ) (by positivity) (by exact_mod_cast hOff)
  have hAddr : ((links : ℤ)+(5*(i : ℤ)+(j : ℤ))).toNat = links+5*i+j := by
    omega
  have hCell' : (links : ℤ)+(5*(i : ℤ)+(j : ℤ)) ∈ ready := by
    push_cast at hCell
    simpa [add_assoc] using hCell
  simp only [zetaRead,OracleNativeExpressionReads,Expr.val,Op.eval,hLinks,← hi,hAddr]
  simp only [Nat.cast_ofNat]
  rw [hAddr,hMem i hiLt j hJ]
  exact ⟨⟨⟨trivial,⟨⟨trivial,trivial⟩,trivial⟩⟩,hCell'⟩,hP i hiLt j hJ⟩

private theorem oracleLightZetaLoop_initialized
    {lim : Limits} {P : Program} {d time count links dst : ℕ}
    {a b : State} {ready : Set ℤ} {prog : Stmt}
    (ptr : ℕ → ℕ → ℕ)
    (h : Exec lim P d prog a b time) (he : prog = zetaLoop)
    (hLoc : a.loc 0 = count ∧ a.loc 1 = links ∧ a.loc 2 = dst)
    (hStart : 0 ≤ a.loc 3)
    (hSep : Apart dst count links (5*count))
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, a.mem (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d prog a b time ready final ∧
      SameOutside a.mem b.mem dst count ∧
      ∀ i : ℤ, a.loc 3 ≤ i → i < count → (dst : ℤ)+i ∈ final := by
  unfold zetaLoop at he
  induction h generalizing ready with
  | whileFalse hs hc =>
    cases he
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,SameOutside.refl,?_⟩
    intro i hi hEnd
    exact False.elim (hc (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hEnd))
  | @whileTrue depth a mid _ _ _ _ _ hs hc hStep hTail _ ih =>
    cases he
    have hEnd : a.loc 3 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hc
    let r := insert ((dst : ℤ)+a.loc 3) ready
    have hRead (j : ℕ) (hj : j < 5) := zetaRead_initialized hLoc.2.1 hStart hEnd hj hL hMem hP
    unfold zetaStep at hStep
    cases hStep with | seq hStore hInc =>
    cases hStore with | store hAddr hVal hSafe =>
    cases hInc with | set hInc =>
    have hAddrEq : (v 2 +' v 3).val a = (dst : ℤ)+a.loc 3 := by simp [Expr.val,Op.eval,hLoc.2.2]
    let next : State := ⟨Function.update a.loc 3 (a.loc 3+1),
      Function.update a.mem ((dst : ℤ)+a.loc 3).toNat (zetaValue.val a)⟩
    have hNext : next.loc 3 = a.loc 3+1 := by simp [next]
    have hLoc' : next.loc 0 = count ∧ next.loc 1 = links ∧ next.loc 2 = dst := by
      simpa [next,Function.update_of_ne] using hLoc
    have hMem' (i : ℕ) (hi : i < count) (k : ℕ) (hk : k < 5) :
        next.mem (links+5*i+k) = (ptr i k : ℤ) := by
      have hNe : links+5*i+k ≠ ((dst : ℤ)+a.loc 3).toNat := by
        rcases hSep with h | h <;> omega
      simp [next,Function.update_of_ne hNe,hMem i hi k hk]
    -- The output of the store extends the ready set by exactly one cell.
    have hL' : oracleLightDenseSpan r links (5*count : ℕ) :=
      fun i hi hj => Set.mem_insert_of_mem _ (hL i hi hj)
    have hP' : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ r :=
      fun i hi k hk => Set.mem_insert_of_mem _ (hP i hi k hk)
    have hLocTail : _ := hLoc'
    obtain ⟨final,hTailTrack,hOutside,hCells⟩ := ih (ready := r) rfl
      (by simpa [next,hAddrEq,Function.update_of_ne] using hLocTail)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      hL' (by simpa [next,hAddrEq,hLoc.2.2,Function.update_of_ne] using hMem') hP'
    have hTrack := OracleNativeInitializedExec.store (P := P) (d := depth) (r := ready)
      hAddr hVal hSafe ⟨trivial,trivial⟩
      (show OracleNativeExpressionReads a ready zetaValue from
        ⟨⟨⟨⟨hRead 0 (by decide),hRead 1 (by decide)⟩,hRead 2 (by decide)⟩,hRead 3 (by decide)⟩,
          hRead 4 (by decide)⟩)
    have hTrack' := hTrack
    rw [show insert ((v 2 +' v 3).val a) ready = r by rw [hAddrEq]] at hTrack'
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq hTrack' (.set hInc ⟨trivial,trivial⟩)) hTailTrack,?_,?_⟩
    · intro z hz
      refine (hOutside z hz).trans ?_
      have hNe : z ≠ ((dst : ℤ)+a.loc 3).toNat := by
        rcases hz with hz | hz <;> omega
      simp [Expr.val,Op.eval,hLoc.2.2,Function.update_of_ne hNe]
    · intro i hi hLt
      by_cases heq : i = a.loc 3
      · subst i
        exact hTailTrack.keeps (Set.mem_insert ..)
      · exact hCells i (by simp [Expr.val,Op.eval]; omega) hLt
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightZetaPass_initialized
    {lim : Limits} {P : Program} {d time count links dst : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ} (ptr : ℕ → ℕ → ℕ)
    (h : Exec lim P d selectorHighZetaPassBody ⟨frame [count,links,dst],μ⟩ out time)
    (hSep : Apart dst count links (5*count))
    (hL : oracleLightDenseSpan ready links (5*count : ℕ))
    (hMem : ∀ i < count, ∀ k < 5, μ (links+5*i+k) = (ptr i k : ℤ))
    (hP : ∀ i < count, ∀ k < 5, (ptr i k : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaPassBody
      ⟨frame [count,links,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count ∧ SameOutside μ out.mem dst count := by
  change Exec lim P d ((.set 3 (k 0) ;; zetaLoop) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d ((.set 3 (k 0) ;; zetaLoop) ;; .set 0 (k 0))
    ⟨frame [count,links,dst],μ⟩ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrack,hOutside,hSpan⟩ := oracleLightZetaLoop_initialized ptr hLoop rfl
    (by simp [frame,Expr.val,Function.update_of_ne]) (by simp [Expr.val]) hSep hL hMem hP
  refine ⟨final,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),?_,hOutside⟩
  intro i hi hEnd
  exact hSpan i (by simpa [Expr.val] using hi) hEnd

/-- The ranked links select either the previous layer or the shared
zero cell, so the earlier layer's initialized span suffices for all
five reads at each row. -/
theorem oracleLightZetaRankPass_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d time rows links src dst zeroCell : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (coord : I)
    (h : Exec lim P d selectorHighZetaPassBody ⟨frame [rows,links,dst],μ⟩ out time)
    (hSep : Apart dst rows links (5*rows))
    (hL : oracleLightDenseSpan ready links (5*rows : ℕ))
    (hMem : ∀ i : Fin rows, ∀ j : Fin 5,
      μ (links+5*i.val+j.val) = (highZetaRankAddress bases lookup coord src zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready src rows) (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d selectorHighZetaPassBody
      ⟨frame [rows,links,dst],μ⟩ out time ready final ∧ oracleLightDenseSpan final dst rows ∧
      SameOutside μ out.mem dst rows := by
  let ptr (i j : ℕ) := if hi : i < rows then
    if hj : j < 5 then highZetaRankAddress bases lookup coord src zeroCell ⟨i,hi⟩ ⟨j,hj⟩
    else zeroCell else zeroCell
  refine oracleLightZetaPass_initialized ptr h hSep hL ?_ ?_
  · intro i hi j hj
    simpa only [ptr,dif_pos hi,dif_pos hj] using hMem ⟨i,hi⟩ ⟨j,hj⟩
  · intro i hi j hj
    simp only [ptr,dif_pos hi,dif_pos hj]
    refine Fin.cases ?_ (fun child => ?_) (⟨j,hj⟩ : Fin 5)
    · simpa [highZetaRankAddress,Nat.cast_add] using
        hSrc (i : ℤ) (by positivity) (by exact_mod_cast hi)
    · simp only [highZetaRankAddress,Fin.cases_succ]
      split
      · rename_i hPrivate
        have := (lookup (Function.update (bases ⟨i,hi⟩) coord (some (highZetaLabel child)))).isLt
        push_cast
        exact hSrc _ (by positivity) (by exact_mod_cast this)
      · exact hZero

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaScheduleArgs : List Expr :=
  [v 0,v 2 +' (k 5 *' v 0 *' v 4),v 3 +' (v 0 *' (v 4 +' k 1))]

private def zetaScheduleLoop (pPass : ℕ) : Stmt :=
  .while (v 4 <' v 1) (.call pPass zetaScheduleArgs 5 ;; .set 4 (v 4 +' k 1))

private theorem oracleLightZetaScheduleLoop_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d pPass time rows links arena zeroCell : ℕ}
    {a b : State} {ready : Set ℤ} {prog : Stmt}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (schedule : List I)
    (hp : P[pPass]? = some selectorHighZetaPassBody)
    (h : Exec lim P d prog a b time) (hProg : prog = zetaScheduleLoop pPass)
    (hLoc : a.loc 0 = rows ∧ a.loc 1 = schedule.length ∧ a.loc 2 = links ∧ a.loc 3 = arena)
    (hStart : 0 ≤ a.loc 4) (hUpper : a.loc 4 ≤ schedule.length)
    (hApart : Apart arena (rows*(schedule.length+1)) links (5*rows*schedule.length))
    (hL : oracleLightDenseSpan ready links (5*rows*schedule.length : ℕ))
    (hMem : ∀ k (hk : k < schedule.length) (i : Fin rows) (j : Fin 5),
      a.mem (links+5*rows*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+rows*k) zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready (arena+rows*(a.loc 4).toNat : ℕ) rows)
    (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d prog a b time ready final ∧
      oracleLightDenseSpan final (arena+rows*schedule.length : ℕ) rows ∧
      SameOutside a.mem b.mem arena (rows*(schedule.length+1)) := by
  unfold zetaScheduleLoop at hProg
  induction h generalizing ready with
  | @whileFalse _ state _ _ hs hc =>
    cases hProg
    have hEnd : state.loc 4 = schedule.length := by
      change ¬ state.loc 4 < state.loc 1 at hc
      rw [hLoc.2.1] at hc
      omega
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,?_,SameOutside.refl⟩
    simpa only [hEnd,Int.toNat_natCast] using hSrc
  | @whileTrue depth a mid out _ _ _ _ hs hc hStep hTail _ ih =>
    cases hProg
    have hEnd : a.loc 4 < schedule.length := by
      change a.loc 4 < a.loc 1 at hc
      rwa [hLoc.2.1] at hc
    let k := (a.loc 4).toNat
    have hkCast : (k : ℤ) = a.loc 4 := Int.toNat_of_nonneg hStart
    have hk : k < schedule.length := by omega
    let layer := arena+rows*(k+1)
    let records := links+5*rows*k
    have hLayerEnd : layer+rows ≤ arena+rows*(schedule.length+1) := by
      have hh := Nat.mul_le_mul_left rows (show k+1+1 ≤ schedule.length+1 by omega)
      rw [Nat.mul_succ] at hh
      dsimp [layer]
      omega
    have hRecordsEnd : records+5*rows ≤ links+5*rows*schedule.length := by
      have hh := Nat.mul_le_mul_left (5*rows) (show k+1 ≤ schedule.length by omega)
      rw [Nat.mul_succ] at hh
      dsimp [records]
      omega
    have hApartRow : Apart layer rows records (5*rows) := by
      have hLoA : arena ≤ layer := Nat.le_add_right ..
      have hLoL : links ≤ records := Nat.le_add_right ..
      unfold Apart at *
      omega
    have hReadRecords : oracleLightDenseSpan ready records (5*rows : ℕ) := by
      intro i hi hEnd
      have hb : ((5*rows*k : ℕ) : ℤ)+i < ((5*rows*schedule.length : ℕ) : ℤ) := by
        have hh : 5*rows*k+5*rows ≤ 5*rows*schedule.length := by dsimp [records] at hRecordsEnd; omega
        have hCast : ((5*rows*k : ℕ) : ℤ)+((5*rows : ℕ) : ℤ) ≤ ((5*rows*schedule.length : ℕ) : ℤ) := by
          exact_mod_cast hh
        omega
      simpa only [records,Nat.cast_add,add_assoc] using
        hL (((5*rows*k : ℕ) : ℤ)+i) (by positivity) hb
    cases hStep with | seq hCall hInc =>
    cases hCall with | @call _ _ called _ _ _ _ passTime hSafe hCode hDepth hRun =>
    rw [hp,Option.some.injEq] at hCode
    cases hCode
    have hArgs : zetaScheduleArgs.map (·.val a) = [rows,records,layer] := by
      simp [zetaScheduleArgs,Expr.val,Op.eval,hLoc.1,hLoc.2.2.1,hLoc.2.2.2,
        records,layer,← hkCast,Nat.cast_add,Nat.cast_mul]
    rw [hArgs] at hRun
    obtain ⟨after,hPass,hNext,hFrame⟩ := oracleLightZetaRankPass_initialized
      bases lookup schedule[k] hRun hApartRow hReadRecords
      (by simpa only [records,Nat.add_assoc] using hMem k hk) hSrc hZero
    have hPass' : OracleNativeInitializedExec lim P (depth+1) selectorHighZetaPassBody
        ⟨frame (zetaScheduleArgs.map (·.val a)),a.mem⟩ called passTime ready after := by
      rw [hArgs]
      exact hPass
    have hCall' := OracleNativeInitializedExec.call (r := ready) (x := 5) hSafe
      (by simp [zetaScheduleArgs,OracleNativeExpressionReads]) hp hDepth hPass'
    cases hInc with | set hInc =>
    let next : State := ⟨Function.update (Function.update a.loc 5 (called.loc 0)) 4 (a.loc 4+1),called.mem⟩
    have hNewIdx : next.loc 4 = (k+1 : ℕ) := by simp [next,← hkCast,Nat.cast_add]
    have hNextLoc : next.loc 0 = rows ∧ next.loc 1 = schedule.length ∧
        next.loc 2 = links ∧ next.loc 3 = arena := by
      simpa [next,Function.update_of_ne] using hLoc
    have hOut (z : ℕ) (hz : Outside arena (rows*(schedule.length+1)) z) : Outside layer rows z := by
      have hLo : arena ≤ layer := Nat.le_add_right ..
      unfold Outside at *
      omega
    have hMem' (s : ℕ) (hs : s < schedule.length) (i : Fin rows) (j : Fin 5) :
        next.mem (links+5*rows*s+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[s] (arena+rows*s) zeroCell i j : ℤ) := by
      have hJ := j.isLt
      have hRow := Nat.mul_le_mul_left 5 (Nat.succ_le_of_lt i.isLt)
      rw [Nat.mul_succ] at hRow
      have hMul := Nat.mul_le_mul_left (5*rows) (show s+1 ≤ schedule.length by omega)
      rw [Nat.mul_succ] at hMul
      have hOff : Outside arena (rows*(schedule.length+1)) (links+5*rows*s+(5*i.val+j.val)) := by
        unfold Outside Apart at *
        omega
      exact (hFrame _ (hOut _ hOff)).trans (hMem s hs i j)
    have hLive := hPass.keeps
    obtain ⟨final,hTailTrack,hLast,hTailFrame⟩ := ih (ready := after) rfl
      (by simpa [next,Function.update_of_ne] using hNextLoc)
      (by simp [Expr.val,Op.eval]; omega)
      (by change next.loc 4 ≤ _; rw [hNewIdx]; omega)
      (fun i hi hj => hLive (hL i hi hj)) hMem'
      (by change oracleLightDenseSpan after (arena+rows*(next.loc 4).toNat : ℕ) rows
          rw [hNewIdx,Int.toNat_natCast]; exact hNext)
      (hLive hZero)
    exact ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩ (.seq hCall' (.set hInc ⟨trivial,trivial⟩)) hTailTrack,
      hLast,fun z hz => (hTailFrame z hz).trans (hFrame z (hOut z hz))⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hProg

theorem oracleLightZetaSchedule_initialized {I : Type*} [DecidableEq I]
    {lim : Limits} {P : Program} {d pPass time rows links arena zeroCell : ℕ} {μ : ℕ → ℤ}
    {out : State} {ready : Set ℤ}
    (bases : Fin rows → I → Option (Bool × Bool)) (lookup : (I → Option (Bool × Bool)) → Fin rows)
    (schedule : List I)
    (hp : P[pPass]? = some selectorHighZetaPassBody)
    (h : Exec lim P d (selectorHighZetaScheduleBody pPass) ⟨frame [rows,schedule.length,links,arena],μ⟩ out time)
    (hApart : Apart arena (rows*(schedule.length+1)) links (5*rows*schedule.length))
    (hL : oracleLightDenseSpan ready links (5*rows*schedule.length : ℕ))
    (hMem : ∀ k (hk : k < schedule.length) (i : Fin rows) (j : Fin 5),
      μ (links+5*rows*k+(5*i.val+j.val)) =
        (highZetaRankAddress bases lookup schedule[k] (arena+rows*k) zeroCell i j : ℤ))
    (hSrc : oracleLightDenseSpan ready arena rows)
    (hZero : (zeroCell : ℤ) ∈ ready) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaScheduleBody pPass)
      ⟨frame [rows,schedule.length,links,arena],μ⟩ out time ready final ∧
      oracleLightDenseSpan final (arena+rows*schedule.length : ℕ) rows ∧
      SameOutside μ out.mem arena (rows*(schedule.length+1)) := by
  change Exec lim P d ((.set 4 (k 0) ;; zetaScheduleLoop pPass) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d ((.set 4 (k 0) ;; zetaScheduleLoop pPass) ;; .set 0 (k 0))
    _ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrack,hLast,hFrame⟩ :=
    oracleLightZetaScheduleLoop_initialized bases lookup schedule hp hLoop rfl
      (by simp [frame,Expr.val,Function.update_of_ne]) (by simp [Expr.val])
      (by simp [Expr.val]) hApart hL hMem (by simpa [Expr.val] using hSrc) hZero
  exact ⟨final,.seq (.seq (.set hInit trivial) hTrack) (.set hRet trivial),hLast,hFrame⟩


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private def zetaSeedArgs : List Expr := [M (v 1 +' v 6),v 3,v 4,M (v 2 +' v 6)]

private def zetaSeedLoop (pRead : ℕ) : Stmt :=
  .while (v 6 <' v 0)
    ((.call pRead zetaSeedArgs 7 ;; .store (v 5 +' v 6) (v 7)) ;; .set 6 (v 6 +' k 1))

private theorem oracleLightZetaSeedLoop_initialized
    {lim : Limits} {P : Program} {d time pRead count orders values cutoff weight dst a H : ℕ}
    {start out : State} {ready : Set ℤ} {prog : Stmt}
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (h : Exec lim P d prog start out time) (he : prog = zetaSeedLoop pRead)
    (hLoc : start.loc 0 = count ∧ start.loc 1 = orders ∧ start.loc 2 = values ∧
      start.loc 3 = cutoff ∧ start.loc 4 = weight ∧ start.loc 5 = dst)
    (hIndex : 0 ≤ start.loc 6) (hat : a ≤ cutoff)
    (hSep : Apart dst count orders count)
    (hO : oracleLightDenseSpan ready orders count) (hV : oracleLightDenseSpan ready values count)
    (hW : oracleLightDenseSpan ready ((weight : ℤ)+a) ((H : ℤ)-a+1))
    (hOrd : ∀ i < count, start.mem (orders+i) ≤ H) :
    ∃ final, OracleNativeInitializedExec lim P d prog start out time ready final ∧
      SameOutside start.mem out.mem dst count ∧
      ∀ i : ℤ, start.loc 6 ≤ i → i < count → (dst : ℤ)+i ∈ final := by
  unfold zetaSeedLoop at he
  induction h generalizing ready with
  | @whileFalse _ σ _ _ hs hc =>
    cases he
    refine ⟨ready,.whileFalse hs hc ⟨trivial,trivial⟩,SameOutside.refl,?_⟩
    intro i hi hEnd
    exact False.elim (hc (by simpa [Cond.Holds,Expr.val,hLoc.1] using hi.trans_lt hEnd))
  | @whileTrue depth σ mid _ _ _ _ _ hs hc hStep hTail _ ih =>
    cases he
    have hEnd : σ.loc 6 < count := by simpa [Cond.Holds,Expr.val,hLoc.1] using hc
    let i := (σ.loc 6).toNat
    have hIC : (i : ℤ) = σ.loc 6 := Int.toNat_of_nonneg hIndex
    have hi : i < count := by omega
    have hO' := hO (σ.loc 6) hIndex hEnd
    have hV' := hV (σ.loc 6) hIndex hEnd
    have hAddr : ((orders : ℤ)+σ.loc 6).toNat = orders+i := by omega
    cases hStep with | seq hJob hTick =>
    cases hJob with | seq hCall hStore =>
    cases hCall with | @call _ _ called _ _ _ _ work hSafe hCode hDepth hRun =>
    rw [hr,Option.some.injEq] at hCode
    cases hCode
    have hKeepRead : OracleNativeInitializedExec lim P (depth+1) selectorHighRedistributionWeightReadBody
        ⟨frame (zetaSeedArgs.map (·.val σ)),σ.mem⟩ called work ready ready := by
      apply selectorHighRedistributionWeightRead_initialized hRun
      simp only [zetaSeedArgs,List.map_cons,List.map_nil,frame,List.getD_cons_succ,List.getD_cons_zero,
        Expr.val,Op.eval,hLoc.2.1,hLoc.2.2.2.1,hLoc.2.2.2.2.1,hAddr]
      intro hCut
      have hLo : (0 : ℤ) ≤ σ.mem (orders+i)-a := by omega
      have hHi : σ.mem (orders+i)-(a : ℤ) < (H : ℤ)-a+1 := by have := hOrd i hi; omega
      convert hW _ hLo hHi using 1
      omega
    have hCall' := OracleNativeInitializedExec.call (x := 7) (r := ready) hSafe
      (by
        intro e he
        simp only [zetaSeedArgs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,hLoc.2.1] using hO'⟩
        · trivial
        · trivial
        · exact ⟨⟨trivial,trivial⟩,by simpa [Expr.val,Op.eval,hLoc.2.2.1] using hV'⟩)
      hr hDepth hKeepRead
    have hMemEq : called.mem = σ.mem := by
      unfold selectorHighRedistributionWeightReadBody at hRun
      cases hRun with
      | iteTrue _ _ h => cases h; rfl
      | iteFalse _ _ h => cases h; rfl
    cases hStore with | store hsAddr hsVal hsBound =>
    cases hTick with | set hTick =>
    let nextReady := insert ((dst : ℤ)+σ.loc 6) ready
    have hDstAddr : (v 5 +' v 6).val ⟨Function.update σ.loc 7 (called.loc 0),called.mem⟩ =
        (dst : ℤ)+σ.loc 6 := by simp [Expr.val,Op.eval,hLoc.2.2.2.2.2,Function.update_of_ne]
    have hStore' := OracleNativeInitializedExec.store (P := P) (d := depth) (r := ready)
      hsAddr hsVal hsBound ⟨trivial,trivial⟩ trivial
    rw [show insert _ ready = nextReady by rw [hDstAddr]] at hStore'
    have hO'' : oracleLightDenseSpan nextReady orders count :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hO j hj hJ)
    have hV'' : oracleLightDenseSpan nextReady values count :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hV j hj hJ)
    have hW' : oracleLightDenseSpan nextReady ((weight : ℤ)+a) ((H : ℤ)-a+1) :=
      fun j hj hJ => Set.mem_insert_of_mem _ (hW j hj hJ)
    have hStable (z : ℕ) (hz : Outside dst count z) :
        Function.update called.mem ((dst : ℤ)+σ.loc 6).toNat (called.loc 0) z = σ.mem z := by
      have hNe : z ≠ ((dst : ℤ)+σ.loc 6).toNat := by
        rcases hz with hz | hz <;> omega
      rw [Function.update_of_ne hNe,hMemEq]
    obtain ⟨final,hTail,hKeep,hSpan⟩ := ih (ready := nextReady) rfl
      (by simpa [Function.update_of_ne,Expr.val,Op.eval] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
      hO'' hV'' hW' (by
        intro j hj
        have hz : Outside dst count (orders+j) := by unfold Outside Apart at *; omega
        simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc.2.2.2.2.2,hMemEq]
          using (hStable _ hz).trans_le (hOrd j hj))
    refine ⟨final,.whileTrue hs hc ⟨trivial,trivial⟩
      (.seq (.seq hCall' hStore') (.set hTick ⟨trivial,trivial⟩)) hTail,?_,?_⟩
    · intro z hz
      exact (hKeep z hz).trans (by simpa [Expr.val,Op.eval,Function.update_of_ne,hLoc.2.2.2.2.2] using hStable z hz)
    · intro j hj hJ
      by_cases heq : j = σ.loc 6
      · subst j
        exact hTail.keeps (Set.mem_insert ..)
      · exact hSpan j (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega) hJ
  | skip | set | store | seq | iteTrue | iteFalse | call => cases he

theorem oracleLightZetaSeedSweep_initialized
    {lim : Limits} {P : Program} {d time pRead count orders values cutoff weight dst a H : ℕ}
    {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (hr : P[pRead]? = some selectorHighRedistributionWeightReadBody)
    (h : Exec lim P d (selectorHighRedistributionSeedSweepBody pRead)
      ⟨frame [count,orders,values,cutoff,weight,dst],μ⟩ out time)
    (hat : a ≤ cutoff) (hSep : Apart dst count orders count)
    (hO : oracleLightDenseSpan ready orders count) (hV : oracleLightDenseSpan ready values count)
    (hW : oracleLightDenseSpan ready ((weight : ℤ)+a) ((H : ℤ)-a+1))
    (hOrd : ∀ i < count, μ (orders+i) ≤ H) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighRedistributionSeedSweepBody pRead)
      ⟨frame [count,orders,values,cutoff,weight,dst],μ⟩ out time ready final ∧
      oracleLightDenseSpan final dst count ∧ SameOutside μ out.mem dst count := by
  change Exec lim P d ((.set 6 (k 0) ;; zetaSeedLoop pRead) ;; .set 0 (k 0)) _ _ _ at h
  change ∃ final, OracleNativeInitializedExec lim P d
    ((.set 6 (k 0) ;; zetaSeedLoop pRead) ;; .set 0 (k 0)) _ out time ready final ∧ _
  cases h with | seq hFor hRet =>
  cases hFor with | seq hInit hLoop =>
  cases hInit with | set hInit =>
  cases hRet with | set hRet =>
  obtain ⟨final,hTrace,hKeep,hSpan⟩ := oracleLightZetaSeedLoop_initialized hr hLoop rfl
    (by simp [frame,Function.update_of_ne]) (by simp [Expr.val]) hat hSep hO hV hW hOrd
  refine ⟨final,.seq (.seq (.set hInit trivial) hTrace) (.set hRet trivial),?_,hKeep⟩
  intro j hj hEnd
  exact hSpan j (by simpa [Expr.val] using hj) hEnd



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read the two dictionary entries at the same capped rank. The context
contains the bases of the left and right dictionaries. -/
def oracleLightHighObservationBody : Stmt :=
  .store (v 2) (M (M (v 0) +' v 1) *' M (M (v 0 +' k 1) +' v 1)) ;;
  .set 0 (k 0)




/-- Materialize observations into the seed writer's value span before
running the existing seed and zeta calls. -/
def oracleLightHighObservedZetaBody : Stmt :=
  .call 64 [v 5,v 7,k 1,v 13] 14 ;;
  .call 62 [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 0

def oracleLightHighObservedZetaProcedures : Program :=
  oracleLightLCMSeedZetaProcedures ++
    [oracleLightHighObservationBody, walshDenseSweepBody 63, oracleLightHighObservedZetaBody]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Generate the two dictionaries before the sweep that reads matching ranks. -/
def oracleLightHighDictionaryPairBody (pLeft pRight pObserve : ℕ)
    (leftArgs rightArgs : List Expr) : Stmt :=
  .call pLeft leftArgs 4 ;;
  .call pRight rightArgs 5 ;;
  .call pObserve [v 0,v 1,k 1,v 2] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Labels are private, then the four ordinary pairs in lexicographic order. -/
def selectorHighDictionaryLabels : Fin 5 → Option (Bool × Bool) :=
  ![none, some (false,false), some (false,true), some (true,false), some (true,true)]

/-- Evaluate the five normal rows from four already loaded scalars. -/
def selectorHighNormalCoordinateExprs : List Expr :=
  [k 0 -' v 1 -' v 2 +' v 3, v 1 +' v 4, v 1, v 2 -' v 4, v 2]

/-- Evaluate the five opposite rows from three already loaded scalars. -/
def selectorHighOppositeCoordinateExprs : List Expr :=
  [v 1 +' v 1, v 1 +' v 2, v 1 -' v 2, v 1 +' v 2 -' v 3, v 1 -' v 2 +' v 3]

def selectorHighNormalCoordinateBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighNormalCoordinateExprs

def selectorHighOppositeCoordinateBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorHighOppositeCoordinateExprs

theorem selectorHighNormalCoordinate_meets
    {lim : Limits} {P : Program} {d entry dst : ℕ} {μ : ℕ → ℤ}
    (x : Fin 4 → ℤ) (B : ℤ) (hX : ∀ i, |x i| ≤ B)
    (he : P[entry]? = some selectorHighNormalCoordinateBody)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,x 0,x 1,x 2,x 3] μ 110
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l) x) ∧
        SameOutside μ out dst 5) := by
  let ws := List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l) x
  have h0 := abs_le.mp (hX 0)
  have h1 := abs_le.mp (hX 1)
  have h2 := abs_le.mp (hX 2)
  have h3 := abs_le.mp (hX 3)
  have hTime : selectorArenaEmitTime (v 0) selectorHighNormalCoordinateExprs ≤ 110 := by decide
  apply Meets.of_body he
  unfold selectorHighNormalCoordinateBody
  refine (selectorArenaEmit_ends [dst,x 0,x 1,x 2,x 3] (v 0) dst 0
    selectorHighNormalCoordinateExprs ws μ (by simp [selectorHighNormalCoordinateExprs,ws])
    (by simpa [selectorHighNormalCoordinateExprs]) hSpace
    (by intro; light_side) ?_).mono hTime ?_
  · intro i hi mem
    have hI : i < 5 := by simpa [selectorHighNormalCoordinateExprs] using hi
    interval_cases i <;>
      norm_num [ws,selectorHighNormalCoordinateExprs,selectorHighDictionaryLabels,alignedNormalForm,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,frame,List.get_eq_getElem,abs_le] <;> omega
  · intro s h
    simpa [ws,selectorHighNormalCoordinateExprs] using h

theorem selectorHighOppositeCoordinate_meets
    {lim : Limits} {P : Program} {d entry dst : ℕ} {μ : ℕ → ℤ}
    (y : Fin 3 → ℤ) (B : ℤ) (hY : ∀ i, |y i| ≤ B)
    (he : P[entry]? = some selectorHighOppositeCoordinateBody)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,y 0,y 1,y 2] μ 110
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l) y) ∧
        SameOutside μ out dst 5) := by
  let ws := List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l) y
  have h0 := abs_le.mp (hY 0)
  have h1 := abs_le.mp (hY 1)
  have h2 := abs_le.mp (hY 2)
  have hTime : selectorArenaEmitTime (v 0) selectorHighOppositeCoordinateExprs ≤ 110 := by decide
  apply Meets.of_body he
  unfold selectorHighOppositeCoordinateBody
  refine (selectorArenaEmit_ends [dst,y 0,y 1,y 2] (v 0) dst 0
    selectorHighOppositeCoordinateExprs ws μ (by simp [selectorHighOppositeCoordinateExprs,ws])
    (by simpa [selectorHighOppositeCoordinateExprs]) hSpace
    (by intro; light_side) ?_).mono hTime ?_
  · intro i hi mem
    have hI : i < 5 := by simpa [selectorHighOppositeCoordinateExprs] using hi
    interval_cases i <;>
      norm_num [ws,selectorHighOppositeCoordinateExprs,selectorHighDictionaryLabels,alignedOppositeForm,
        Expr.Gives,Expr.Safe,Expr.val,Op.eval,frame,List.get_eq_getElem,abs_le] <;> omega
  · intro s h
    simpa [ws,selectorHighOppositeCoordinateExprs] using h

theorem alignedNormalForm_eq_weighted_sum (label : Option (Bool × Bool)) (x : Fin 4 → ℤ) :
    alignedNormalForm label x = ∑ i, (highNormalWeight label i : ℤ) * x i := by
  cases label with
  | none =>
    simp [Fin.sum_univ_four,alignedNormalForm,highNormalWeight] <;> ring
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [Fin.sum_univ_four,alignedNormalForm,highNormalWeight] <;> ring

theorem alignedOppositeForm_eq_weighted_sum (label : Option (Bool × Bool)) (y : Fin 3 → ℤ) :
    alignedOppositeForm label y = ∑ i, (highOppositeWeight label i : ℤ) * y i := by
  cases label with
  | none =>
    simp [Fin.sum_univ_three,alignedOppositeForm,highOppositeWeight]
  | some p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [Fin.sum_univ_three,alignedOppositeForm,highOppositeWeight] <;> ring


@[simp] theorem selectorHighDictionaryLabels_code (i : Fin 5) :
    selectorHighAnchorLetterCode (selectorHighDictionaryLabels i) = (i.val : ℤ) := by
  fin_cases i <;> decide





/-- The fiber entries can be at arbitrary addresses. Intermediate levels
use this ABI when their capped blocks have unequal strides. -/
def selectorHighNormalFiberBody (p : ℕ) : Stmt :=
  .call p [v 0,M (v 1),M (v 2),M (v 3),M (v 4)] 0

def selectorHighOppositeFiberBody (p : ℕ) : Stmt :=
  .call p [v 0,M (v 1),M (v 2),M (v 3)] 0

theorem selectorHighNormalFiber_meets
    {lim : Limits} {P : Program} {d entry p dst : ℕ} {μ : ℕ → ℤ}
    (address : Fin 4 → ℕ) (B : ℤ)
    (hRead : ∀ i, address i < lim.space ∧ |μ (address i)| ≤ B)
    (he : P[entry]? = some (selectorHighNormalFiberBody p))
    (hp : P[p]? = some selectorHighNormalCoordinateBody) (hDepth : d < lim.depth)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,address 0,address 1,address 2,address 3] μ 145
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedNormalForm (selectorHighDictionaryLabels l)
          (fun i => μ (address i))) ∧ SameOutside μ out dst 5) := by
  have hA := (hRead 0).1
  have hB := (hRead 1).1
  have hC := (hRead 2).1
  have hD := (hRead 3).1
  have hx := abs_le.mp ((hRead 0).2)
  have hy := abs_le.mp ((hRead 1).2)
  have hz := abs_le.mp ((hRead 2).2)
  have hw := abs_le.mp ((hRead 3).2)
  have hm := selectorHighNormalCoordinate_meets (d := d+1) (μ := μ)
    (fun i => μ (address i)) B (fun i => (hRead i).2) hp hDst hSpace hWord
  apply Meets.of_body he
  unfold selectorHighNormalFiberBody
  exact Ends.callTo hm (fun _ _ h => h) (by light_side) hDepth (by light_time)

theorem selectorHighOppositeFiber_meets
    {lim : Limits} {P : Program} {d entry p dst : ℕ} {μ : ℕ → ℤ}
    (address : Fin 3 → ℕ) (B : ℤ)
    (hRead : ∀ i, address i < lim.space ∧ |μ (address i)| ≤ B)
    (he : P[entry]? = some (selectorHighOppositeFiberBody p))
    (hp : P[p]? = some selectorHighOppositeCoordinateBody) (hDepth : d < lim.depth)
    (hDst : dst+5 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : 3*B ≤ lim.word) :
    Meets lim P entry d [dst,address 0,address 1,address 2] μ 145
      (fun _ out =>
        Seg out dst (List.ofFn fun l => alignedOppositeForm (selectorHighDictionaryLabels l)
          (fun i => μ (address i))) ∧ SameOutside μ out dst 5) := by
  have hA := (hRead 0).1
  have hB := (hRead 1).1
  have hC := (hRead 2).1
  have hx := abs_le.mp ((hRead 0).2)
  have hy := abs_le.mp ((hRead 1).2)
  have hz := abs_le.mp ((hRead 2).2)
  have hm := selectorHighOppositeCoordinate_meets (d := d+1) (μ := μ)
    (fun i => μ (address i)) B (fun i => (hRead i).2) hp hDst hSpace hWord
  apply Meets.of_body he
  unfold selectorHighOppositeFiberBody
  exact Ends.callTo hm (fun _ _ h => h) (by light_side) hDepth (by light_time)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- A mixed tensor stage sums over raw coordinates at processed sites,
and fixes every still-raw coordinate to the requested word. -/
def selectorHighDictionaryMixed {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ)
    (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i)) : ℤ :=
  ∑ w, raw w * (∏ i ∈ processed, weight i (w i)) *
    if ∀ i ∉ processed, w i = query i then 1 else 0

private theorem selectorHighDictionaryMixed_agree {n : ℕ} {radix : Fin n → ℕ}
    (w query : ∀ i, Fin (radix i))
    (processed : Finset (Fin n)) (site : Fin n) (hSite : site ∉ processed)
    (letter : Fin (radix site)) :
    (∀ i ∉ processed, w i = Function.update query site letter i) ↔
      w site = letter ∧ (∀ i ∉ insert site processed, w i = query i) := by
  constructor
  · intro h
    refine ⟨by simpa using h site hSite,?_⟩
    intro i hi
    have hNe : i ≠ site := by
      intro he
      subst i
      simp at hi
    have hOut : i ∉ processed := fun hp => hi (Finset.mem_insert_of_mem hp)
    simpa [Function.update_of_ne hNe] using h i hOut
  · rintro ⟨hLetter,hRest⟩ i hi
    by_cases he : i = site
    · subst i
      simpa using hLetter
    · rw [Function.update_of_ne he]
      exact hRest i (by simp [he,hi])

/-- A local weighted sum on one still-raw coordinate computes the next
mixed tensor stage. The output label is encoded by the chosen local
weight row, so the statement works with different output alphabets at
different sites. -/
theorem selectorHighDictionaryMixed_insert {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (site : Fin n) (hSite : site ∉ processed)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight (insert site processed) query =
      ∑ a : Fin (radix site), weight site a *
        selectorHighDictionaryMixed radix raw weight processed (Function.update query site a) := by
  classical
  unfold selectorHighDictionaryMixed
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.prod_insert hSite]
  simp only [selectorHighDictionaryMixed_agree w query processed site hSite]
  by_cases hRest : ∀ i ∉ insert site processed, w i = query i
  · rw [if_pos hRest,mul_one,Finset.sum_eq_single (w site)]
    · rw [if_pos (show w site = w site ∧ _ from ⟨rfl,hRest⟩),mul_one]
      ring
    · intro a _ ha
      rw [if_neg (show ¬ (w site = a ∧ _) from fun h => ha h.1.symm)]
      ring
    · simp
  · rw [if_neg hRest,mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro a _
    rw [if_neg (show ¬ (w site = a ∧ _) from fun h => hRest h.2)]
    ring

@[simp] theorem selectorHighDictionaryMixed_empty {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight ∅ query = raw query := by
  classical
  unfold selectorHighDictionaryMixed
  rw [Finset.sum_eq_single query]
  · simp
  · intro w _ hw
    have hn : ¬ ∀ i, w i = query i := fun he => hw (funext he)
    simp [hn]
  · simp

@[simp] theorem selectorHighDictionaryMixed_univ {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (query : ∀ i, Fin (radix i)) :
    selectorHighDictionaryMixed radix raw weight Finset.univ query =
      ∑ w, raw w * (∏ i, weight i (w i)) := by
  classical
  simp [selectorHighDictionaryMixed]

/-- Only processed labels can affect a mixed-stage value. This lets the
native driver carry arbitrary placeholder labels for the still-raw coordinates. -/
theorem selectorHighDictionaryMixed_weight_congr {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (wa wb : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i))
    (h : ∀ i ∈ processed, ∀ a, wa i a = wb i a) :
    selectorHighDictionaryMixed radix raw wa processed query =
      selectorHighDictionaryMixed radix raw wb processed query := by
  unfold selectorHighDictionaryMixed
  apply Finset.sum_congr rfl
  intro w _
  congr 2
  exact Finset.prod_congr rfl (fun i hi => h i hi (w i))

/-- The query word is only read on unprocessed sites. -/
theorem selectorHighDictionaryMixed_query_congr {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (processed : Finset (Fin n)) (qa qb : ∀ i, Fin (radix i))
    (h : ∀ i ∉ processed, qa i = qb i) :
    selectorHighDictionaryMixed radix raw weight processed qa =
      selectorHighDictionaryMixed radix raw weight processed qb := by
  classical
  unfold selectorHighDictionaryMixed
  apply Finset.sum_congr rfl
  intro w _
  have he : (∀ i ∉ processed, w i = qa i) ↔ (∀ i ∉ processed, w i = qb i) :=
    ⟨fun hw i hi => (hw i hi).trans (h i hi),fun hw i hi => (hw i hi).trans (h i hi).symm⟩
  by_cases hAgree : ∀ i ∉ processed, w i = qa i
  · rw [if_pos hAgree,if_pos (he.mp hAgree)]
  · rw [if_neg hAgree,if_neg (fun hb => hAgree (he.mpr hb))]


/-- A mixed stage grows by at most the largest local absolute row sum
per processed axis. This bound holds uniformly in all raw addresses. -/
theorem selectorHighDictionaryMixed_abs_le {n : ℕ} (radix : Fin n → ℕ)
    (raw : (∀ i, Fin (radix i)) → ℤ) (weight : ∀ i, Fin (radix i) → ℤ)
    (B C : ℤ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hRaw : ∀ w, |raw w| ≤ B)
    (hWeight : ∀ i, (∑ a : Fin (radix i), |weight i a|) ≤ C)
    (processed : Finset (Fin n)) (query : ∀ i, Fin (radix i)) :
    |selectorHighDictionaryMixed radix raw weight processed query| ≤ B*C^processed.card := by
  classical
  induction processed using Finset.induction_on generalizing query with
  | empty => simpa using hRaw query
  | @insert site prior hSite ih =>
    rw [selectorHighDictionaryMixed_insert radix raw weight prior site hSite, Finset.card_insert_of_notMem hSite]
    calc
      _ ≤ ∑ a : Fin (radix site), |weight site a *
          selectorHighDictionaryMixed radix raw weight prior (Function.update query site a)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin (radix site), |weight site a| * (B*C^prior.card) := by
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (ih _) (abs_nonneg _)
      _ = (∑ a : Fin (radix site), |weight site a|) * (B*C^prior.card) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ C*(B*C^prior.card) := mul_le_mul_of_nonneg_right (hWeight site) (by positivity)
      _ = B*C^(prior.card+1) := by rw [pow_succ]; ring

theorem selectorHighNormalWeight_abs_sum (label : Option (Bool × Bool)) :
    (∑ a : Fin 4, |(highNormalWeight label a : ℤ)|) ≤ 3 := by
  rcases label with _ | ⟨a,b⟩
  · decide
  · cases a <;> cases b <;> decide

theorem selectorHighOppositeWeight_abs_sum (label : Option (Bool × Bool)) :
    (∑ a : Fin 3, |(highOppositeWeight label a : ℤ)|) ≤ 3 := by
  rcases label with _ | ⟨a,b⟩
  · decide
  · cases a <;> cases b <;> decide

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def selectorHighDictionaryLocal (normal : Bool) (label : Option (Bool × Bool))
    (x : Fin 4 → ℤ) : ℤ :=
  if normal then alignedNormalForm label x else alignedOppositeForm label (fun i => x i.castSucc)

private def dictionaryFiberPointer (j : ℕ) : Expr := M (v 0 +' k 5 *' v 1 +' k (j+1 : ℕ))

/-- The record starts with its parent address, then the four ordinary
source addresses. Normal
layers use all four pointers; opposite layers use the first three. -/
def selectorHighDictionaryLayerJobBody (normal : Bool) (p : ℕ) : Stmt :=
  .call p ([v 2,dictionaryFiberPointer 0,dictionaryFiberPointer 1,dictionaryFiberPointer 2] ++
    if normal then [dictionaryFiberPointer 3] else []) 0

theorem selectorHighDictionaryLayerJob_meets
    {lim : Limits} {P : Program} {d entry p coord records i dst : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (address : Fin 4 → ℕ) (B : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryLayerJobBody normal p))
    (hp : P[p]? = some (if normal then selectorHighNormalFiberBody coord else
      selectorHighOppositeFiberBody coord))
    (hc : P[coord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+1 < lim.depth)
    (hRec : records+5*i+5 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hPtr : ∀ j : Fin 4, μ (records+5*i+(j.val+1)) = (address j : ℤ))
    (hRead : ∀ j : Fin 4, normal = true ∨ j.val < 3 →
      address j < lim.space ∧ |μ (address j)| ≤ B) :
    Meets lim P entry d [records,i,dst] μ 200 (fun _ out =>
      Seg out dst (List.ofFn fun l => selectorHighDictionaryLocal normal
        (selectorHighDictionaryLabels l) (fun j => μ (address j))) ∧
      SameOutside μ out dst 5) := by
  have hP0 : μ (records+5*i+1) = (address 0 : ℤ) := hPtr 0
  have hP1 : μ (records+5*i+2) = (address 1 : ℤ) := hPtr 1
  have hP2 : μ (records+5*i+3) = (address 2 : ℤ) := hPtr 2
  have hP3 : μ (records+5*i+4) = (address 3 : ℤ) := hPtr 3
  have hR0 := (hRead 0 (Or.inr (by decide))).1
  have hR1 := (hRead 1 (Or.inr (by decide))).1
  have hR2 := (hRead 2 (Or.inr (by decide))).1
  have ha0 : ((records : ℤ)+5*i+1).toNat = records+5*i+1 := by omega
  have ha1 : ((records : ℤ)+5*i+2).toNat = records+5*i+2 := by omega
  have ha2 : ((records : ℤ)+5*i+3).toNat = records+5*i+3 := by omega
  have ha3 : ((records : ℤ)+5*i+4).toNat = records+5*i+4 := by omega
  apply Meets.of_body he
  cases normal
  · simp only [Bool.false_eq_true,ite_false] at hp hc
    have hChild := selectorHighOppositeFiber_meets (d := d+1) (μ := μ)
      (address ∘ Fin.castSucc) B (fun j => hRead j.castSucc (Or.inr j.isLt)) hp hc (by omega) hDst hSpace hWord
    unfold selectorHighDictionaryLayerJobBody
    simp only [Bool.false_eq_true,ite_false,List.append_nil]
    refine Ends.callTo hChild (fun _ _ h => ?_)
      (by light_side [dictionaryFiberPointer,ha0,ha1,ha2,hP0,hP1,hP2,Function.comp_def])
      (by omega) (by light_time [dictionaryFiberPointer])
    simpa only [selectorHighDictionaryLocal,Bool.false_eq_true,ite_false,Function.comp_apply] using h
  · simp only [ite_true] at hp hc
    have hR3 := (hRead 3 (Or.inl rfl)).1
    have hChild := selectorHighNormalFiber_meets (d := d+1) (μ := μ) address B (fun j => hRead j (Or.inl rfl)) hp hc
      (by omega) hDst hSpace hWord
    unfold selectorHighDictionaryLayerJobBody
    simp only [ite_true,List.cons_append,List.nil_append]
    refine Ends.callTo hChild (fun _ _ h => ?_)
      (by light_side [dictionaryFiberPointer,ha0,ha1,ha2,ha3,hP0,hP1,hP2,hP3])
      (by omega) (by light_time [dictionaryFiberPointer])
    simpa only [selectorHighDictionaryLocal,ite_true] using h


/-- Apply a layer and gather exactly the retained outputs into the next
rank order. The gather reuses the tile operand packer. -/
def selectorHighDictionaryPackedLayerBody (pLayer pPack : ℕ) : Stmt :=
  .call pLayer [v 0,v 1,k 5,v 2] 6 ;;
  .call pPack [v 3,v 4,v 5] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Unprocessed sites are provisionally ordinary. A prefix is retained
exactly when this completion meets all private-site caps. -/
def selectorHighDictionaryPrefixWord {I : Type*} [DecidableEq I]
    (processed : Finset I) (part : (i : ↥processed) → Option (Bool × Bool)) :
    I → Option (Bool × Bool) :=
  fun i => if h : i ∈ processed then part ⟨i,h⟩ else some (false,false)

abbrev SelectorHighDictionaryPrefix {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) :=
  {part : (i : ↥processed) → Option (Bool × Bool) //
    AlignedBaseWithinCaps sites cap (selectorHighDictionaryPrefixWord processed part)}

abbrev SelectorHighDictionaryLayerIndex {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ) :=
  SelectorHighDictionaryPrefix sites cap processed ×
    ((i : {i : I // i ∉ processed}) → Fin (radix i.val))

/-- Replacing any set of letters by ordinary letters can only decrease
private-site counts. -/
theorem alignedBaseWithinCaps_of_private_subset {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    {base changed : I → Option (Bool × Bool)} (hBase : AlignedBaseWithinCaps sites cap base)
    (hPrivate : ∀ i, changed i = none → base i = none) :
    AlignedBaseWithinCaps sites cap changed := by
  classical
  intro group
  exact (Finset.card_le_card (by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨hi.1,hPrivate i hi.2⟩)).trans (hBase group)

theorem selectorHighDictionaryPrefix_restrict {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (processed : Finset I) (word : {base // AlignedBaseWithinCaps sites cap base}) :
    AlignedBaseWithinCaps sites cap
      (selectorHighDictionaryPrefixWord processed (fun i => word.val i.val)) := by
  apply alignedBaseWithinCaps_of_private_subset word.property
  intro i hi
  by_cases h : i ∈ processed
  · simpa only [selectorHighDictionaryPrefixWord,dif_pos h] using hi
  · simp [selectorHighDictionaryPrefixWord,h] at hi

/-- Charge every intermediate scalar to a distinct retained full leaf.
The processed prefix supplies the existing labels. Each raw alphabet
has at most four letters and therefore fits in the ordinary labels. A
fiber index is covered by setting its active raw radix to one. -/
def selectorHighDictionaryLayerEmbedding {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) :
    SelectorHighDictionaryLayerIndex sites cap processed radix ↪
      {word // AlignedBaseWithinCaps sites cap word} := by
  let complete (x : SelectorHighDictionaryLayerIndex sites cap processed radix) :
      I → Option (Bool × Bool) := fun i =>
    if h : i ∈ processed then x.1.val ⟨i,h⟩
    else some (highZetaLabel ((x.2 ⟨i,h⟩).castLE (hRadix i)))
  refine ⟨fun x => ⟨complete x,?_⟩,?_⟩
  · apply alignedBaseWithinCaps_of_private_subset x.1.property
    intro i hi
    by_cases h : i ∈ processed
    · simpa only [complete,selectorHighDictionaryPrefixWord,dif_pos h] using hi
    · simp [complete,h] at hi
  · intro a b he
    have eqAt (i : I) : complete a i = complete b i := congrFun (congrArg Subtype.val he) i
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simpa only [complete,dif_pos i.property] using eqAt i.val
    · funext i
      apply Fin.ext
      have h := eqAt i.val
      rw [show complete a i.val = some (highZetaLabel
          ((a.2 i).castLE (hRadix i.val))) by simp only [complete,dif_neg i.property],
        show complete b i.val = some (highZetaLabel
          ((b.2 i).castLE (hRadix i.val))) by simp only [complete,dif_neg i.property],
        Option.some.injEq] at h
      exact congrArg (fun q : Fin 4 => q.val) (highZetaLabel.injective h)

/-- A canonical capped rank represents an intermediate index exactly when
all unprocessed digits are ordinary and lie in their raw alphabets.
This gives a direct rank-space traversal with no deduplication. -/
theorem selectorHighDictionaryLayerEmbedding_mem_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) ↔
      ∀ i : {i : I // i ∉ processed}, ∃ a : Fin (radix i.val),
        word.val i.val = some (highZetaLabel (a.castLE (hRadix i.val))) := by
  classical
  constructor
  · rintro ⟨idx,rfl⟩ i
    use idx.2 i
    change (if h : i.val ∈ processed then idx.1.val ⟨i.val,h⟩
      else some (highZetaLabel ((idx.2 ⟨i.val,h⟩).castLE (hRadix i.val)))) = _
    rw [dif_neg i.property]
  · intro hWord
    let part : SelectorHighDictionaryPrefix sites cap processed :=
      ⟨fun i => word.val i.val,selectorHighDictionaryPrefix_restrict processed word⟩
    let raw := fun i : {i : I // i ∉ processed} => Classical.choose (hWord i)
    refine ⟨(part,raw),Subtype.ext ?_⟩
    funext i
    change (if h : i ∈ processed then part.val ⟨i,h⟩
      else some (highZetaLabel ((raw ⟨i,h⟩).castLE (hRadix i)))) = word.val i
    by_cases h : i ∈ processed
    · rw [dif_pos h]
    · rw [dif_neg h]
      exact (Classical.choose_spec (hWord ⟨i,h⟩)).symm

def selectorHighDictionaryOrdinaryKey {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (active : I) (digit : Fin 4) :
    {word // AlignedBaseWithinCaps sites cap word} :=
  ⟨Function.update word.val active (some (highZetaLabel digit)), by
    apply alignedBaseWithinCaps_of_private_subset word.property
    intro i hi
    by_cases h : i = active
    · subst i
      simp at hi
    · simpa only [Function.update_of_ne h] using hi⟩

/-- Resetting the active digit to its first ordinary letter yields the
unique fiber key from which a retained output is packed. -/
abbrev selectorHighDictionaryFiberKey {I G : Type*} [DecidableEq I]
    {sites : G → Finset I} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (active : I) :=
  selectorHighDictionaryOrdinaryKey word active 0


theorem selectorHighDictionaryFiberKey_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) (active : I)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap (insert active processed) radix hRadix)) :
    let fiberRadix := Function.update radix active 1
    let hFiber : ∀ i, fiberRadix i ≤ 4 := fun i => by
      by_cases h : i = active
      · subst i
        simp [fiberRadix]
      · simpa only [fiberRadix,Function.update_of_ne h] using hRadix i
    selectorHighDictionaryFiberKey word active ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed fiberRadix hFiber) := by
  intro fiberRadix hFiber
  rw [selectorHighDictionaryLayerEmbedding_mem_range] at hWord ⊢
  rintro ⟨i,hi⟩
  by_cases h : i = active
  · subst i
    have hOne : fiberRadix active = 1 := by simp [fiberRadix]
    let digit : Fin (fiberRadix active) := ⟨0,by rw [hOne]; decide⟩
    refine ⟨digit,?_⟩
    simp [selectorHighDictionaryOrdinaryKey,digit]
  · have hNot : i ∉ insert active processed := by simp [h,hi]
    obtain ⟨digit,hDigit⟩ := hWord ⟨i,hNot⟩
    have hEq : fiberRadix i = radix i := Function.update_of_ne h _ _
    refine ⟨digit.cast hEq.symm,?_⟩
    change Function.update word.val active _ i = _
    rw [Function.update_of_ne h]
    exact hDigit

/-- The four ordinary variants of a fiber key supply its source pointers.
In a three-letter raw alphabet the fourth variant is omitted. -/
theorem selectorHighDictionaryLayer_source_range {I G : Type*} [DecidableEq I]
    (sites : G → Finset I) (cap : G → ℕ) (processed : Finset I) (radix : I → ℕ)
    (hRadix : ∀ i, radix i ≤ 4) (active : I)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap (insert active processed) radix hRadix))
    (digit : Fin (radix active)) :
    selectorHighDictionaryOrdinaryKey word active (digit.castLE (hRadix active)) ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) := by
  rw [selectorHighDictionaryLayerEmbedding_mem_range] at hWord ⊢
  rintro ⟨i,hi⟩
  by_cases h : i = active
  · subst i
    exact ⟨digit,by simp [selectorHighDictionaryOrdinaryKey]⟩
  · have hNot : i ∉ insert active processed := by simp [h,hi]
    obtain ⟨a,ha⟩ := hWord ⟨i,hNot⟩
    exact ⟨a,by simpa only [selectorHighDictionaryOrdinaryKey,Function.update_of_ne h] using ha⟩



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

def selectorHighDictionaryRawRadix (normal : Bool) : ℕ :=
  if normal then 4 else 3

theorem selectorHighDictionaryRawRadix_pos (normal : Bool) :
    0 < selectorHighDictionaryRawRadix normal := by cases normal <;> decide

theorem selectorHighDictionaryRawRadix_le (normal : Bool) :
    selectorHighDictionaryRawRadix normal ≤ 4 := by cases normal <;> decide

/-- Decode an ordinary raw digit. Values at processed sites are ignored. -/
def selectorHighDictionaryDecodeRaw (normal : Bool) (label : Option (Bool × Bool)) :
    Fin (selectorHighDictionaryRawRadix normal) :=
  ⟨(highZetaLabel.symm (label.getD (false,false))).val % selectorHighDictionaryRawRadix normal,
    Nat.mod_lt _ (selectorHighDictionaryRawRadix_pos normal)⟩

@[simp] theorem selectorHighDictionaryDecodeRaw_encode (normal : Bool)
    (a : Fin (selectorHighDictionaryRawRadix normal)) :
    selectorHighDictionaryDecodeRaw normal
      (some (highZetaLabel (a.castLE (selectorHighDictionaryRawRadix_le normal)))) = a := by
  apply Fin.ext
  simp [selectorHighDictionaryDecodeRaw,Nat.mod_eq_of_lt a.isLt]

def selectorHighDictionaryRawWeight (normal : Bool) (label : Option (Bool × Bool))
    (a : Fin (selectorHighDictionaryRawRadix normal)) : ℤ :=
  if h : normal then highNormalWeight label (a.cast (by simp [selectorHighDictionaryRawRadix,h]))
  else highOppositeWeight label (a.cast (by simp [selectorHighDictionaryRawRadix,h]))

/-- The native normal and opposite formulas are precisely their
radix-dependent weighted sums. The fourth pointer is irrelevant for an
opposite site. -/
theorem selectorHighDictionaryLocal_eq_raw_sum
    (normal : Bool) (label : Option (Bool × Bool)) (x : Fin 4 → ℤ) :
    selectorHighDictionaryLocal normal label x =
      ∑ a : Fin (selectorHighDictionaryRawRadix normal),
        selectorHighDictionaryRawWeight normal label a *
          x (a.castLE (selectorHighDictionaryRawRadix_le normal)) := by
  cases normal
  · rw [show selectorHighDictionaryLocal false label x =
      alignedOppositeForm label (fun i => x i.castSucc) from rfl,
      alignedOppositeForm_eq_weighted_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl
  · rw [show selectorHighDictionaryLocal true label x = alignedNormalForm label x from rfl,
      alignedNormalForm_eq_weighted_sum]
    apply Finset.sum_congr rfl
    intro i _
    rfl

/-- Mixed contraction read at a canonical capped word. Its processed
letters select weight rows and every still-raw ordinary letter selects
one raw digit. -/
def selectorHighDictionaryCanonicalValue {n : ℕ} (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (word : Fin n → Option (Bool × Bool)) : ℤ :=
  selectorHighDictionaryMixed (fun i => selectorHighDictionaryRawRadix (normal i)) raw
    (fun i => selectorHighDictionaryRawWeight (normal i) (word i)) processed
    (fun i => selectorHighDictionaryDecodeRaw (normal i) (word i))


private theorem selectorHighDictionaryCanonical_ordinary_value {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (a : Fin (selectorHighDictionaryRawRadix (normal active))) :
    selectorHighDictionaryCanonicalValue normal raw processed
        (selectorHighDictionaryOrdinaryKey word active (a.castLE (selectorHighDictionaryRawRadix_le _))).val =
      selectorHighDictionaryMixed (fun i => selectorHighDictionaryRawRadix (normal i)) raw
        (fun i => selectorHighDictionaryRawWeight (normal i) (word.val i)) processed
        (Function.update (fun i => selectorHighDictionaryDecodeRaw (normal i) (word.val i)) active a) := by
  unfold selectorHighDictionaryCanonicalValue
  rw [selectorHighDictionaryMixed_weight_congr _ _ _ (fun i =>
    selectorHighDictionaryRawWeight (normal i) (word.val i)) processed _ (by
      intro i hi b
      have hNe : i ≠ active := fun he => hActive (he ▸ hi)
      simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne hNe])]
  apply selectorHighDictionaryMixed_query_congr
  intro i _
  by_cases he : i = active
  · subst i
    simp [selectorHighDictionaryOrdinaryKey]
  · simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne he]

/-- The ordinary source variants of a canonical output word give the
native local formula for the next mixed contraction. This identifies
both normal and opposite packed-layer semantics. -/
theorem selectorHighDictionaryCanonicalValue_insert {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryCanonicalValue normal raw (insert active processed) word.val =
      selectorHighDictionaryLocal (normal active) (word.val active)
        (fun a => selectorHighDictionaryCanonicalValue normal raw processed
          (selectorHighDictionaryOrdinaryKey word active a).val) := by
  rw [selectorHighDictionaryLocal_eq_raw_sum,selectorHighDictionaryCanonicalValue,
    selectorHighDictionaryMixed_insert _ _ _ _ _ hActive]
  apply Finset.sum_congr rfl
  intro a _
  rw [selectorHighDictionaryCanonical_ordinary_value normal raw processed active hActive word a]

/-- Packed source reads indexed by retained canonical word suffice for
the local call. An opposite layer imposes no read condition on digit 3. -/
theorem selectorHighDictionaryCanonicalValue_of_reads {n : ℕ} {G : Type*}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (processed : Finset (Fin n)) (active : Fin n) (hActive : active ∉ processed)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (hWord : word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert active processed) (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))))
    (read : {word // AlignedBaseWithinCaps sites cap word} → ℤ)
    (hRead : ∀ w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))),
      read w = selectorHighDictionaryCanonicalValue normal raw processed w.val) :
    selectorHighDictionaryLocal (normal active) (word.val active)
        (fun a => read (selectorHighDictionaryOrdinaryKey word active a)) =
      selectorHighDictionaryCanonicalValue normal raw (insert active processed) word.val := by
  rw [selectorHighDictionaryCanonicalValue_insert normal raw processed active hActive word]
  simp only [selectorHighDictionaryLocal_eq_raw_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [hRead _ (selectorHighDictionaryLayer_source_range sites cap processed
    (fun i => selectorHighDictionaryRawRadix (normal i))
    (fun i => selectorHighDictionaryRawRadix_le (normal i)) active word hWord a)]

theorem selectorHighDictionaryCanonicalValue_abs_le {n : ℕ}
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ w, |raw w| ≤ B)
    (processed : Finset (Fin n)) (word : Fin n → Option (Bool × Bool)) :
    |selectorHighDictionaryCanonicalValue normal raw processed word| ≤ B*(3 : ℤ)^processed.card := by
  apply selectorHighDictionaryMixed_abs_le _ _ _ _ _ hB (by decide) hRaw
  intro i
  generalize h : normal i = b
  cases b
  · exact selectorHighOppositeWeight_abs_sum (word i)
  · exact selectorHighNormalWeight_abs_sum (word i)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The dictionary always reads the ordinary variants, including for an
ordinary parent. It uses the same five-word layout as the zeta links. -/
def selectorHighDictionaryRecordBody (pChildren pLinks : ℕ) : Stmt :=
  .call pChildren [v 0,v 1,v 2,v 3,v 4,v 5] 0 ;;
  .call pLinks [v 6,v 7,v 8,v 4,k 1,k 0,v 9] 0

open Classical in
theorem selectorHighDictionaryRecord_meets {G : Type} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pChildren pChild pKey pCompact pPair pPack pLinks pRank decoded mask digits keys
      src offsets dst : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRank))
    (hRank : P[pRank]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+4 < lim.depth) (hDecoded : decoded+n ≤ lim.space)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+2^Fintype.card (Fin n) ≤ lim.space)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)),
      μ (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ)) :
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let parent := ranking.symm row
    (∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) →
    Meets lim P entry d [n,decoded,mask,digits,keys,coord.val,src,row.val,offsets,dst] μ
      (660*n+1500)
      (fun ret out => ret = 0 ∧ out dst = ((src+row.val : ℕ) : ℤ) ∧
        (∀ j : Fin 4, out (dst+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = μ (decoded+i.val)) ∧
        ∀ x, Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro ranking parent hRaw
  let child := fun j : Fin 4 => alignedCappedBaseOffsetKey sites cap
    (selectorHighDictionaryOrdinaryKey parent coord j)
  let off (code : Fin (2^Fintype.card (Fin n))) :=
    (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc
  let code (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).1.val else 0
  let pos (i : ℕ) := if hi : i < 4 then (child ⟨i,hi⟩).2.val else 0
  let offset (i : ℕ) := if hi : i < 4 then off (child ⟨i,hi⟩).1 else 0
  have hEq (j : Fin 4) : (ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val =
      off (child j).1+(child j).2.val := rfl
  have hCoord := coord.isLt
  have hRow := row.isLt
  have hRun := selectorHighZetaChildKeys_meets (d := d+1) sites cap parent coord
    hChildren hChild hKey hCompact hPair hPack hDepth hDecoded hMask hKeys hSpace hSmall
    hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hRaw
  apply Meets.of_body he
  unfold selectorHighDictionaryRecordBody
  light_call hRun with ret mem hPost
  obtain ⟨rfl,hPairs,hKeepRaw,hKeep⟩ := hPost
  have hOffsetsFit : offsets ≤ lim.space := (Nat.le_add_right ..).trans hOff
  have hResolve := selectorHighZetaLinks_meets (μ := mem) (d := d+1) (row := row.val)
    (src := src) (offsets := offsets) (keys := keys) (dst := dst) (zeroCell := 0)
    true code pos offset hLinks hRank (by omega) hDst (by omega) (by omega) hSpace hSmall
    hOffsetsFit hKeys hDstKeys (by
      intro _ i hi
      let j : Fin 4 := ⟨i,hi⟩
      have hC := (child j).1.isLt
      have hR := (ranking (selectorHighDictionaryOrdinaryKey parent coord j)).isLt
      rw [hEq j] at hR
      change off (child j).1+(child j).2.val < (∑ c, alignedMaskBlockSize sites cap c) at hR
      have hOff₀ : Outside dst 5 (offsets+(child j).1.val) := by unfold Apart Outside at *; omega
      have hOff₁ : mem (offsets+(child j).1.val) = (off (child j).1 : ℤ) := by
        rw [hKeep _ (by unfold Apart Outside at *; omega) (by unfold Apart Outside at *; omega)
          (by unfold Apart Outside at *; omega)]
        exact hOffsets (child j).1
      simp only [code,pos,offset,dif_pos hi]
      change offsets+(child j).1.val < lim.space ∧ Outside dst 5 (offsets+(child j).1.val) ∧
        mem (keys+2*j.val) = ((child j).1.val : ℤ) ∧
        mem (keys+(2*j.val+1)) = ((child j).2.val : ℤ) ∧
        mem (offsets+(child j).1.val) = (off (child j).1 : ℤ) ∧
        src+off (child j).1+(child j).2.val < lim.space
      refine ⟨?_,hOff₀,(hPairs j).1,?_,hOff₁,?_⟩
      · exact (Nat.add_lt_add_left hC _).trans_le hOff
      · rw [← Nat.add_assoc keys (2*j.val) 1]
        exact (hPairs j).2
      · rw [Nat.add_assoc]
        exact (Nat.add_lt_add_left hR _).trans_le hSrc)
  refine Ends.callTo hResolve ?_ (by light_side) (by omega) (by light_time)
  rintro ret out ⟨hRet,hParent,hVariants,hPres⟩
  refine ⟨hRet,hParent,?_,?_,fun x hm hd hk ho => (hPres x ho).trans (hKeep x hm hd hk)⟩
  · intro j
    simpa only [↓reduceIte,code,pos,offset,dif_pos j.isLt,Fin.eta,hEq,Nat.add_assoc]
      using hVariants j.val j.isLt
  · intro i
    exact (hPres _ (by have := i.isLt; unfold Apart Outside at *; omega)).trans (hKeepRaw i)

/-- The first ordinary variant points to the expanded fiber row. The
original decoded letter selects which of its five values to pack. -/
def selectorHighDictionaryPackPointerBody : Stmt :=
  .store (v 5) (v 4 +' k 5 *' (M (v 0 +' k 1) -' v 3) +' M (v 1 +' v 2) +' k 1) ;;
  .set 0 (k 0)

theorem selectorHighDictionaryPackPointer_meets
    {lim : Limits} {P : Program} {d entry row decoded coord src expanded dst fibers fiber : ℕ}
    {μ : ℕ → ℤ} (letter : Fin 5)
    (he : P[entry]? = some selectorHighDictionaryPackPointerBody)
    (hRow : row+2 ≤ lim.space) (hDecoded : decoded+coord < lim.space)
    (hDst : dst < lim.space) (hExpanded : expanded+5*fibers ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hFiber : fiber < fibers) (hSource : src+fibers ≤ lim.space)
    (hRank : μ (row+1) = ((src+fiber : ℕ) : ℤ))
    (hLetter : μ (decoded+coord) = (letter.val : ℤ)) :
    let pointer := expanded+5*fiber+letter.val+1
    Meets lim P entry d [row,decoded,coord,src,expanded,dst] μ 60
      (fun ret out => ret = 0 ∧ out dst = (pointer : ℤ) ∧ SameOutside μ out dst 1) := by
  intro pointer
  have hCol := letter.isLt
  have h₁ : ((row : ℤ)+1).toNat = row+1 := by omega
  have h₂ : ((decoded : ℤ)+coord).toNat = decoded+coord := by omega
  have hPtr : (pointer : ℤ) ≤ lim.word := by dsimp [pointer]; omega
  apply Meets.of_body he
  unfold selectorHighDictionaryPackPointerBody
  light_store dst (pointer : ℤ) using h₁,h₂,hRank,hLetter,pointer,Nat.cast_add,Nat.cast_mul
  refine Ends.setTo 0 ⟨rfl,by simp,?_⟩ (by light_side) (by light_time)
  intro i hi
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

/-- Run the ordinary-variant resolver with source base zero, then use
its first rank and the retained letter to emit a packed source pointer. -/
def selectorHighDictionaryMappedRowBody (pRecord pPointer : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,k 0,v 6,v 7,v 8] 11 ;;
  .call pPointer [v 8,v 1,v 5,k 0,v 9,v 10] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Drop the zeta zero-sentinel argument when dispatching a dictionary
row through the common dense-rank adapter. -/
def selectorHighDictionaryRecordAdapterBody (pRecord : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 10] 0

theorem selectorHighDictionaryRecordAdapter_meets {lim : Limits} {P : Program}
    {d entry pRecord n decoded mask digits keys coord src rank offsets zeroCell dst : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hDepth : d < lim.depth)
    (hRecord : Meets lim P pRecord (d+1) [n,decoded,mask,digits,keys,coord,src,rank,offsets,dst]
      μ (660*n+1500) post)
    (hWords : ∀ x ∈ ([n,decoded,mask,digits,keys,coord,src,rank,offsets,dst] : List ℕ), (x : ℤ) ≤ lim.word) :
    Meets lim P entry d [n,decoded,mask,digits,keys,coord,src,rank,offsets,zeroCell,dst]
      μ (660*n+1520) post := by
  have := hWords n (by simp)
  have := hWords decoded (by simp)
  have := hWords mask (by simp)
  have := hWords digits (by simp)
  have := hWords keys (by simp)
  have := hWords coord (by simp)
  have := hWords src (by simp)
  have := hWords rank (by simp)
  have := hWords offsets (by simp)
  have := hWords dst (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryRecordAdapterBody
  exact Ends.callTo hRecord (by simp) (by light_side) hDepth (by light_time)

private theorem dictionaryBoundedAdd_ne_of_outside {base count offset x : ℕ}
    (hx : Outside base count x) (hi : offset < count) : base+offset ≠ x := by
  unfold Outside at hx
  omega

set_option maxHeartbeats 450000 in
open Classical in
/-- Native dense capped rank through parent decoding and dictionary
record production, using the same resolver as the zeta link path. -/
theorem selectorHighCappedRankedDictionary_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRecord pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
    (he : P[entry]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+6 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5 ≤ lim.space)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8) (hDstRaw : Apart dst 5 decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst 5 offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let S : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let parent := ranking.symm row
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    Meets lim P entry d [n,row.val,levels,S,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst] μ
      (selectorHighZetaRankedLinksTime n levels V bits)
      (fun ret out => ret = 0 ∧ out dst = ((src+row.val : ℕ) : ℤ) ∧
        (∀ j : Fin 4, out (dst+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey parent coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) ∧
        ∀ x < fr, x ≠ slot → Outside maskTape n x → Outside labelTape n x → Outside decoded n x →
          Outside mask n x → Outside digits (n+1) x → Outside keys 8 x → Outside dst 5 x →
          out x = μ x) := by
  intro S ranking parent key hC hL hCB hLB
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  change offsets+(S+1) ≤ fr at hOff
  have hOffBase : offsets+S ≤ fr := by omega
  have hRank := row.isLt
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let updated := Function.update μ slot (key.1.val : ℤ)
  let ready (mem : ℕ → ℤ) : Prop :=
    (∀ i : Fin n, mem (decoded+i.val) = selectorHighAnchorLetterCode (parent.val i)) ∧
    ∀ x < fr, Outside maskTape n x → Outside labelTape n x → Outside decoded n x → mem x = updated x
  refine selectorHighZetaRankedLinks_meets (alignedMaskBlockSize sites cap) row ready _ he hl hLookup hs
    (by omega) (by omega) hPowers hSlot hSpace (by omega) hBinary hFit hLevels (by omega)
    hPowSearch hOffsets ?_ ?_ ?_
  · intro x hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · dsimp only
    rw [← hKeyEq]
    have hPow' : Seg updated powers (powList 2 bits) := hPow.congr (by
      intro i hi
      rw [length_powList] at hi
      have hNe : powers+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotPow hi
      exact Function.update_of_ne hNe (key.1.val : ℤ) μ)
    have hData2' (i : ℕ) (hi : i < n) : updated (p2+i) = ((2^i : ℕ) : ℤ) := by
      have hNe : p2+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotP2 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData2 i hi)
    have hData4' (i : ℕ) (hi : i < n) : updated (p4+i) = ((4^i : ℕ) : ℤ) := by
      have hNe : p4+i ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotP4 hi
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hData4 i hi)
    exact (selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd hDecode hDigit
      hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
      hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded
      hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask
      hDecodedLabels hData2' hData4' hC hL hCB hLB).mono le_rfl (fun _ _ h => h.2)
  · rintro mem ⟨hRaw,hKeep⟩
    have hOff' (code : Fin S) : mem (offsets+code.val) =
        ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code.castSucc : ℤ) := by
      have hj := code.isLt
      rw [hKeep _ (by omega) (by unfold Outside Apart at *; omega) (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)]
      have hNe : offsets+code.val ≠ slot := dictionaryBoundedAdd_ne_of_outside hSlotOff hj
      exact (Function.update_of_ne hNe (key.1.val : ℤ) μ).trans (hOffsets code.castSucc)
    have hRunRow := selectorHighDictionaryRecord_meets (d := d+2) sites cap coord row hRecord
      hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup hDepth (by omega)
      hMask hDigits hKeys hDst hSpace hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw
      hKeysMask hKeysDigits hDstKeys hDstRaw (by omega) hDstOff hMaskOff hDigitsOff hKeysOff
      hSrc hOff' hRaw
    have hSrcWord : (src : ℤ) ≤ lim.word := by omega
    have hRowWord : (row.val : ℤ) ≤ lim.word := by omega
    refine (selectorHighDictionaryRecordAdapter_meets hLinkRow (by omega) hRunRow ?_).mono le_rfl ?_
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    rintro ret out ⟨hRet,hBase,hLinks',hRestore,hFrame⟩
    refine ⟨hRet,hBase,hLinks',fun i => (hRestore i).trans (hRaw i),fun x hx hs' hMT hLT hDec hM hL hK hDst' => ?_⟩
    rw [hFrame x hM hL hK hDst',hKeep x hx hMT hLT hDec]
    exact Function.update_of_ne hs' (key.1.val : ℤ) μ

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Limits 0 through 4 admit just ordinary digits up to that limit.
Limit 5 denotes a site that was already transformed. -/
def selectorHighDictionaryDigitAcceptBody : Stmt :=
  .set 4 (M (v 1 +' v 3)) ;;
  .set 5 (M (v 0 +' v 3)) ;;
  .ite (v 4 =' k 5) (.set 0 (k 1))
    (.ite (v 5 =' k 0) (.set 0 (k 0))
      (.ite (v 4 <' v 5) (.set 0 (k 0)) (.set 0 (k 1))))

theorem selectorHighDictionaryDigitAccept_meets
    {lim : Limits} {P : Program} {d entry decoded limits i bound : ℕ} {μ : ℕ → ℤ}
    {a : ℤ} (he : P[entry]? = some selectorHighDictionaryDigitAcceptBody)
    (hSrc : decoded+i < lim.space) (hLimit : limits+i < lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hA : 0 ≤ a ∧ a ≤ 4) (hBound : bound ≤ 5)
    (hRaw : μ (decoded+i) = a) (hRead : μ (limits+i) = (bound : ℤ)) :
    Meets lim P entry d [decoded,limits,0,i] μ 50 (fun ret out =>
      ret = (if bound = 5 ∨ (0 < a ∧ a ≤ (bound : ℤ)) then 1 else 0) ∧ out = μ) := by
  have hD : ((decoded : ℤ)+i).toNat = decoded+i := by omega
  have hL : ((limits : ℤ)+i).toNat = limits+i := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryDigitAcceptBody
  light_set (bound : ℤ) using hL,hRead
  light_set a using hD,hRaw
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hh : bound = 5 := by
      have h' : (bound : ℤ) = 5 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
      exact_mod_cast h'
    exact Ends.setTo 1 ⟨by simp [hh],rfl⟩ (by light_side) (by light_time)
  · intro h
    have hh : bound ≠ 5 := by
      intro e
      subst bound
      exact h (by simp [Cond.Holds,Expr.val,frame,setLocal])
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro z
      have hz : a = 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using z
      exact Ends.setTo 0 ⟨by simp [hh,hz],rfl⟩ (by light_side) (by light_time)
    · intro z
      have hz : a ≠ 0 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using z
      have ha : 0 < a := by omega
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro j
        have hj : (bound : ℤ) < a := by simpa [Cond.Holds,Expr.val,frame,setLocal] using j
        exact Ends.setTo 0 ⟨by simp [hh,not_le.mpr hj],rfl⟩ (by light_side) (by light_time)
      · intro j
        have hj : a ≤ (bound : ℤ) := by simpa [Cond.Holds,Expr.val,frame,setLocal] using j
        exact Ends.setTo 1 ⟨by simp [ha,hj],rfl⟩ (by light_side) (by light_time)

private theorem highZetaLabel_code (j : Fin 4) :
    selectorHighAnchorLetterCode (some (highZetaLabel j)) = (j.val : ℤ)+1 := by
  fin_cases j <;> decide

theorem selectorHighDictionaryLetter_code_bounds (x : Option (Bool × Bool)) :
    0 ≤ selectorHighAnchorLetterCode x ∧ selectorHighAnchorLetterCode x ≤ 4 := by
  cases x with
  | none => decide
  | some a =>
    obtain ⟨j,rfl⟩ := highZetaLabel.surjective a
    rw [highZetaLabel_code]
    have := j.isLt
    omega

theorem selectorHighDictionaryDigit_iff (a : Option (Bool × Bool)) {radix : ℕ}
    (hr : radix ≤ 4) :
    (0 < selectorHighAnchorLetterCode a ∧ selectorHighAnchorLetterCode a ≤ (radix : ℤ)) ↔
      ∃ j : Fin radix, a = some (highZetaLabel (j.castLE hr)) := by
  constructor
  · intro h
    cases a with
    | none => simp [selectorHighAnchorLetterCode] at h
    | some b =>
      obtain ⟨j,rfl⟩ := highZetaLabel.surjective b
      rw [highZetaLabel_code] at h
      refine ⟨⟨j.val,by omega⟩,?_⟩
      rfl
  · rintro ⟨j,rfl⟩
    rw [highZetaLabel_code]
    have := j.isLt
    change 0 < (j.val : ℤ)+1 ∧ (j.val : ℤ)+1 ≤ (radix : ℤ)
    omega

open Classical in
/-- Check decoded capped-row membership by a read-only scan. The existing
minimum loop computes the conjunction of its one-word checks. -/
theorem selectorHighDictionaryClassify_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pTest decoded limits : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (he : P[entry]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    Meets lim P entry d [n,1,decoded,limits,0] μ (selectorHighOwnerScanTime n 50)
      (fun ret out => out = μ ∧ ret =
        if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
        then 1 else 0) := by
  let valid (i : Fin n) := i ∈ processed ∨
    (0 < selectorHighAnchorLetterCode (word.val i) ∧
      selectorHighAnchorLetterCode (word.val i) ≤ (radix i : ℤ))
  let value (i : ℕ) : ℕ := if h : i < n then if valid ⟨i,h⟩ then 1 else 0 else 1
  have hValue (i : ℕ) : value i ≤ 1 := by
    dsimp [value]
    split
    · split <;> omega
    · omega
  have hMin (k : ℕ) :
      selectorHighOwnerPrefixMin value 1 k = (if ∀ j < k, value j = 1 then 1 else 0) := by
    induction k with
    | zero => simp [selectorHighOwnerPrefixMin]
    | succ k ih =>
      rw [selectorHighOwnerPrefixMin,ih]
      have hEq : (∀ j < k+1, value j = 1) ↔ value k = 1 ∧ ∀ j < k, value j = 1 := by
        constructor
        · intro h
          exact ⟨h k (by omega),fun j hj => h j (by omega)⟩
        · rintro ⟨h₁,h₂⟩ j hj
          rcases Nat.eq_or_lt_of_le (show j ≤ k by omega) with rfl|hj'
          · exact h₁
          · exact h₂ _ hj'
      by_cases hPrev : ∀ j < k, value j = 1
      · by_cases hCurrent : value k = 1
        · have hNext := hEq.mpr ⟨hCurrent,hPrev⟩
          simp only [if_pos hPrev,if_pos hNext,hCurrent,min_self]
        · have hNext : ¬ ∀ j < k+1, value j = 1 := fun h => hCurrent (hEq.mp h).1
          have hZero : value k = 0 := by have := hValue k; omega
          simp only [if_pos hPrev,if_neg hNext,hZero,Nat.zero_min]
      · have hNext : ¬ ∀ j < k+1, value j = 1 := fun h => hPrev (hEq.mp h).2
        simp only [if_neg hPrev,if_neg hNext,Nat.min_zero]
  have hMem :
      (∀ j < n, value j = 1) ↔ word ∈ Set.range
        (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix) := by
    rw [selectorHighDictionaryLayerEmbedding_mem_range]
    constructor
    · intro h i
      have hi := (h i.val i.val.isLt)
      have hv : valid ⟨i.val,i.val.isLt⟩ := by
        by_contra hn
        simp [value,i.val.isLt,hn] at hi
      exact (selectorHighDictionaryDigit_iff _ (hRadix i.val)).mp (hv.resolve_left i.property)
    · intro h j hj
      let i : Fin n := ⟨j,hj⟩
      have hv : valid i := by
        by_cases hi : i ∈ processed
        · exact Or.inl hi
        · exact Or.inr ((selectorHighDictionaryDigit_iff _ (hRadix i)).mpr (h ⟨i,hi⟩))
      simpa only [value,dif_pos hj] using (if_pos hv : (if valid i then 1 else 0 : ℕ) = 1)
  refine (selectorHighOwnerScan_meets value he hDepth (by omega) (by omega)
    (fun i _ => hValue i) ?_).mono le_rfl ?_
  · intro i hi
    let j : Fin n := ⟨i,hi⟩
    let limDigit := if j ∈ processed then 5 else radix j
    have hL : limDigit ≤ 5 := by dsimp [limDigit]; split; omega; have := hRadix j; omega
    have hStep := selectorHighDictionaryDigitAccept_meets (d := d+1) ht (by omega) (by omega)
      hSpace hFive (selectorHighDictionaryLetter_code_bounds (word.val j)) hL (hRaw j) (hLimits j)
    refine hStep.mono le_rfl ?_
    intro ret out ⟨hr,ho⟩
    refine ⟨?_,ho⟩
    rw [hr]
    simp only [value,dif_pos hi]
    change _ = ((if valid j then 1 else 0 : ℕ) : ℤ)
    by_cases hj : j ∈ processed
    · simp [valid,limDigit,hj]
    · have hNe : radix j ≠ 5 := by have := hRadix j; omega
      simp [valid,limDigit,hj,hNe]
  · rintro ret out ⟨hr,ho⟩
    refine ⟨ho,?_⟩
    rw [hr,hMin]
    by_cases h : ∀ j < n, value j = 1
    · rw [if_pos h,if_pos (hMem.mp h)]
      rfl
    · rw [if_neg h,if_neg (fun hm => h (hMem.mpr hm))]
      rfl

/-- Invalid capped ranks have zero pack pointers. The valid branch alone
reads the rank record and the original letter. -/
def selectorHighDictionaryGuardedPackBody (pClass pPointer : ℕ) : Stmt :=
  .call pClass [v 0,k 1,v 1,v 2,k 0] 8 ;;
  .ite (v 8 =' k 1) (.call pPointer [v 3,v 1,v 4,v 5,v 6,v 7] 0)
    (.store (v 7) (k 0) ;; .set 0 (k 0))

theorem selectorHighDictionaryGuardedPack_meets
    {lim : Limits} {P : Program} {d entry pClass pPointer n decoded limits row coord src expanded dst : ℕ}
    {μ : ℕ → ℤ} (valid : Prop) [Decidable valid] (pointer : ℤ)
    (he : P[entry]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hDst : dst < lim.space) (hN : (n : ℤ) ≤ lim.word) (hDecoded : (decoded : ℤ) ≤ lim.word)
    (hLimits : (limits : ℤ) ≤ lim.word)
    (hArgs : valid → (row : ℤ) ≤ lim.word ∧ (coord : ℤ) ≤ lim.word ∧ (src : ℤ) ≤ lim.word ∧ (expanded : ℤ) ≤ lim.word)
    (hClass : Meets lim P pClass (d+1) [n,1,decoded,limits,0] μ (selectorHighOwnerScanTime n 50)
      (fun ret out => out = μ ∧ ret = (if valid then 1 else 0)))
    (hPointer : valid → Meets lim P pPointer (d+1) [row,decoded,coord,src,expanded,dst] μ 60
      (fun ret out => ret = 0 ∧ out dst = pointer ∧ SameOutside μ out dst 1)) :
    Meets lim P entry d [n,decoded,limits,row,coord,src,expanded,dst] μ
      (selectorHighOwnerScanTime n 50+100)
      (fun ret out => ret = 0 ∧ out dst = (if valid then pointer else 0) ∧ SameOutside μ out dst 1) := by
  apply Meets.of_body he
  unfold selectorHighDictionaryGuardedPackBody
  light_call hClass with ret mem hPost
  obtain ⟨rfl,hRet⟩ := hPost
  have hBit : 0 ≤ ret ∧ ret ≤ 1 := by rw [hRet]; split <;> omega
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hIsOne : ret = 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
    have hV : valid := by by_contra hn; simp [hn,hIsOne] at hRet
    obtain ⟨hRow,hCoord,hSrc,hExpanded⟩ := hArgs hV
    exact Ends.callTo (hPointer hV) (fun _ _ p => by simpa [if_pos hV,frame,setLocal] using p)
      (by light_side) hDepth (by light_time)
  · intro h
    have hNotOne : ret ≠ 1 := by simpa [Cond.Holds,Expr.val,frame,setLocal] using h
    have hNV : ¬valid := fun hv => hNotOne (by simpa only [if_pos hv] using hRet)
    light_store dst (0 : ℤ)
    refine Ends.setTo 0 ⟨rfl,by simp [hNV],?_⟩ (by light_side) (by light_time)
    intro i hi
    exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

open Classical in
/-- A guarded pack row has precisely the pointer for its retained digit
and canonical fiber key, or zero for an index outside the active layer. -/
theorem selectorHighDictionaryCappedPack_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pClass pTest pPointer decoded limits row src expanded dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hp : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space)
    (hRow : row+2 ≤ lim.space) (hDst : dst < lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    let capped := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let fiber := (ranking (selectorHighDictionaryFiberKey word coord)).val
    let valid := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
    expanded+5*capped ≤ lim.space → src+capped ≤ lim.space →
    (valid → μ (row+1) = ((src+fiber : ℕ) : ℤ)) →
    Meets lim P entry d [n,decoded,limits,row,coord.val,src,expanded,dst] μ
      (selectorHighOwnerScanTime n 50+100)
      (fun ret out => ret = 0 ∧ out dst =
        (if valid then (expanded : ℤ)+5*fiber+selectorHighAnchorLetterCode (word.val coord)+1
          else 0) ∧ SameOutside μ out dst 1) := by
  intro capped ranking fiber valid hExpanded hSource hRank
  let code := selectorHighAnchorLetterCode (word.val coord)
  have hCode : 0 ≤ code ∧ code ≤ 4 := selectorHighDictionaryLetter_code_bounds _
  let letter : Fin 5 := ⟨code.toNat,by omega⟩
  have hDigit : (letter.val : ℤ) = code := Int.toNat_of_nonneg hCode.1
  let pointer : ℤ := (expanded : ℤ)+5*fiber+code+1
  have hClass := selectorHighDictionaryClassify_meets (d := d+1) sites cap processed radix hRadix
    word hc ht (by omega) hSpace hFive hRawFit hLimitsFit hRaw hLimits
  have hCoord := coord.isLt
  have hV := (ranking (selectorHighDictionaryFiberKey word coord)).isLt
  refine selectorHighDictionaryGuardedPack_meets (coord := coord.val) (expanded := expanded) (src := src)
    (row := row) (n := n) (decoded := decoded) (limits := limits) valid pointer he (by omega)
    hSpace (by omega) hDst (by omega) (by omega) (by omega) (fun _ => by omega) ?_ ?_
  · exact hClass
  · intro hv
    have hLetter : μ (decoded+coord.val) = (letter.val : ℤ) := (hRaw coord).trans hDigit.symm
    refine (selectorHighDictionaryPackPointer_meets letter hp hRow (by omega) hDst hExpanded
      hSpace hFive hV hSource (hRank hv) hLetter).mono le_rfl ?_
    rintro ret out ⟨hr,ho,hf⟩
    exact ⟨hr,by simpa only [pointer,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,hDigit] using ho,hf⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Context stores the record and guard table bases. An inactive rank
gets five zeros without reading its record or any source cells. -/
def selectorHighDictionaryGuardedJobBody (pJob pFill : ℕ) : Stmt :=
  .ite (M (M (v 0 +' k 1) +' v 1) =' k 1)
    (.call pJob [M (v 0),v 1,v 2] 0)
    (.call pFill [k 5,v 2,k 0] 0)

theorem selectorHighDictionaryGuardedJob_meets
    {lim : Limits} {P : Program} {d entry pJob pFill ctx records marks i dst : ℕ} {μ : ℕ → ℤ}
    (active : Bool) (value : Fin 5 → ℤ)
    (he : P[entry]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hf : P[pFill]? = some oracleOneFillBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hCtx : ctx+2 ≤ lim.space) (hMark : marks+i < lim.space) (hDst : dst+5 ≤ lim.space)
    (hMarks : μ (ctx+1) = (marks : ℤ)) (hRecords : μ ctx = (records : ℤ))
    (hRecordsFit : records ≤ lim.space)
    (hActive : μ (marks+i) = (if active then 1 else 0))
    (hJob : active = true → Meets lim P pJob (d+1) [records,i,dst] μ 200 (fun _ out =>
      Seg out dst (List.ofFn value) ∧ SameOutside μ out dst 5)) :
    Meets lim P entry d [ctx,i,dst] μ 240 (fun _ out =>
      (∀ l : Fin 5, out (dst+l.val) = if active then value l else 0) ∧
      SameOutside μ out dst 5) := by
  have hc : ((ctx : ℤ)+1).toNat = ctx+1 := by omega
  have hm : ((marks : ℤ)+i).toNat = marks+i := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryGuardedJobBody
  refine Ends.iteLast ?_ ?_ (by cases active <;> light_side [hc,hm,hMarks,hActive]) (by light_time)
  · intro h
    have hA : active = true := by
      have h' : (if active then (1 : ℤ) else 0) = 1 := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hc,hm,hMarks,hActive] using h
      cases active <;> simp_all
    refine Ends.callTo (hJob hA) ?_ (by light_side [hRecords]) hDepth (by light_time)
    rintro ret out ⟨hOut,hKeep⟩
    refine ⟨fun l => ?_,hKeep⟩
    have hGet := hOut.get (i := l.val) (by simpa only [List.length_ofFn] using l.isLt)
    simpa only [hA,ite_true,List.getElem_ofFn,Fin.eta] using hGet
  · intro h
    have hA : active = false := by
      have h' : ¬ (if active then (1 : ℤ) else 0) = 1 := by
        simpa [Cond.Holds,Expr.val,Op.eval,frame,hc,hm,hMarks,hActive] using h
      cases active <;> simp_all
    have hFill := oracleOneFill_meets (d := d+1) (μ := μ) (value := 0) hf hSpace hDst (by omega)
    refine Ends.callTo hFill ?_ (by light_side) hDepth (by light_time [oracleOneFillTime])
    rintro ret out ⟨_,hOut,hKeep⟩
    exact ⟨fun l => by simpa [hA] using hOut l.val l.isLt,hKeep⟩

/-- Execute a coordinate layer in canonical rank order and zero inactive
rows. Source reads are required only for active rows and used columns. -/
theorem selectorHighDictionaryGuardedLayer_meets
    {lim : Limits} {P : Program} {d entry pGuard pJob pFill pFiber pCoord
      ctx records marks dst count fr : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (active : ℕ → Bool) (address : ℕ → Fin 4 → ℕ) (B : ℤ)
    (he : P[entry]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr) (hRec : records+5*count ≤ fr)
    (hMarks : marks+count ≤ fr) (hDst : dst+count*5 ≤ fr)
    (hCtxSep : Apart dst (count*5) ctx 2)
    (hMarksSep : Apart dst (count*5) marks count)
    (hRecSep : Apart dst (count*5) records (5*count))
    (hContext : μ ctx = (records : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (hActive : ∀ i < count, μ (marks+i) = (if active i then 1 else 0))
    (hRead : ∀ i < count, active i = true → ∀ j : Fin 4,
      μ (records+5*i+(j.val+1)) = (address i j : ℤ) ∧
      (normal = true ∨ j.val < 3 →
        address i j < fr ∧ Outside dst (count*5) (address i j) ∧ |μ (address i j)| ≤ B)) :
    Meets lim P entry d [count,dst,5,ctx] μ (walshDenseSweepTime count 240)
      (fun ret out => ret = (count : ℤ) ∧
        (∀ i < count, ∀ l : Fin 5, out (dst+i*5+l.val) = if active i then
          selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
            (fun j => μ (address i j)) else 0) ∧
        ∀ z < fr, Outside dst (count*5) z → out z = μ z) := by
  let value (i : ℕ) (l : Fin 5) := selectorHighDictionaryLocal normal
    (selectorHighDictionaryLabels l) (fun j => μ (address i j))
  let output (i j : ℕ) := if h : j < 5 then if active i then value i ⟨j,h⟩ else 0 else 0
  refine (walshDenseSweep_meets output (fun _ => True) he (by omega) hSpace hFr hDst
    (by decide) (by omega) (fun _ _ _ => trivial) (tick := 240) ?_).mono le_rfl ?_
  · intro i hi mem hKeep
    have hKeep' (z : ℕ) (hZ : z < fr) (hO : Outside dst (count*5) z) : mem z = μ z :=
      hKeep z hZ hO trivial
    have hm : mem (ctx+1) = (marks : ℤ) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans hContext.2
    have hr : mem ctx = (records : ℤ) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans hContext.1
    have ha : mem (marks+i) = (if active i then 1 else 0) :=
      (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans (hActive i hi)
    have hRun := selectorHighDictionaryGuardedJob_meets (d := d+1) (μ := mem)
      (dst := dst+i*5) (active i) (value i) hg hz (by omega) hSpace hFive
      (by omega) (by omega) (by omega) hm hr (by omega) ha
    refine (hRun ?_).mono le_rfl ?_
    · intro hA
      have hPtr (j : Fin 4) : mem (records+5*i+(j.val+1)) = (address i j : ℤ) := by
        have := j.isLt
        exact (hKeep' _ (by omega) (by unfold Outside Apart at *; omega)).trans (hRead i hi hA j).1
      have hMem (j : Fin 4) (hu : normal = true ∨ j.val < 3) :
          mem (address i j) = μ (address i j) := by
        obtain ⟨hFit,hSep,_⟩ := (hRead i hi hA j).2 hu
        exact hKeep' _ hFit hSep
      refine (selectorHighDictionaryLayerJob_meets (d := d+2) (μ := mem) (dst := dst+i*5)
        normal (address i) B hj hf hc (by omega) (by omega) (by omega) hSpace hFive hWord hPtr
        (fun j hu => ⟨by have := ((hRead i hi hA j).2 hu).1; omega,
          by rw [hMem j hu]; exact ((hRead i hi hA j).2 hu).2.2⟩)).mono le_rfl ?_
      rintro ret out ⟨hData,hFrame⟩
      refine ⟨?_,hFrame⟩
      have hEq (l : Fin 5) : selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)
          (fun j => mem (address i j)) = value i l := by
        cases normal
        · have hh : (fun j : Fin 3 => mem (address i j.castSucc)) =
              fun j : Fin 3 => μ (address i j.castSucc) :=
            funext fun j => hMem j.castSucc (Or.inr j.isLt)
          simp only [value,selectorHighDictionaryLocal,Bool.false_eq_true,ite_false,hh]
        · have hh : (fun j : Fin 4 => mem (address i j)) = fun j => μ (address i j) :=
            funext fun j => hMem j (Or.inl rfl)
          simp only [value,selectorHighDictionaryLocal,ite_true,hh]
      simpa only [hEq] using hData
    · rintro ret out ⟨hData,hFrame⟩
      refine ⟨?_,fun z _ hz _ => hFrame z hz⟩
      intro f hf
      simpa only [output,dif_pos hf] using hData ⟨f,hf⟩
  · rintro ret out ⟨hRet,hData,hFrame⟩
    refine ⟨hRet,?_,fun z hz ho => hFrame z hz ho trivial⟩
    intro i hi l
    simpa only [output,value,dif_pos l.isLt,Fin.eta] using hData i hi l.val l.isLt

/-- A canonical-rank layer and its pack share the same rank capacity.
The pack map is zero at rejected ranks, and only retained outputs may
point into active fibers. -/
theorem selectorHighDictionaryGuardedPackedLayer_meets
    {lim : Limits} {P : Program} {d entry pLayer pPack capped expanded ctx map dst fr : ℕ}
    {μ : ℕ → ℤ} (active retained : ℕ → Bool)
    (row : ℕ → ℕ) (letter : ℕ → Fin 5) (value : ℕ → Fin 5 → ℤ)
    (he : P[entry]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hp : P[pPack]? = some selectorPackTileOperandBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hFr : fr ≤ lim.space) (hExpanded : expanded+capped*5 ≤ fr) (hCtx : ctx ≤ fr)
    (hMap : map+capped ≤ fr) (hDst : dst+capped ≤ fr)
    (hMapExpanded : Apart expanded (capped*5) map capped)
    (hDstExpanded : Apart dst capped expanded (capped*5)) (hDstMap : Apart dst capped map capped)
    (hRows : ∀ j < capped, retained j = true → row j < capped ∧ active (row j) = true)
    (hValue : ∀ j < capped, retained j = true → |value (row j) (letter j)| ≤ lim.word)
    (hPacked : ∀ j < capped, μ (map+j) =
      (if retained j then ((expanded+row j*5+(letter j).val+1 : ℕ) : ℤ) else 0))
    (hLayer : Meets lim P pLayer (d+1) [capped,expanded,5,ctx] μ
      (walshDenseSweepTime capped 240) (fun _ out =>
        (∀ i < capped, ∀ l : Fin 5, out (expanded+i*5+l.val) = if active i then value i l else 0) ∧
        ∀ z < fr, Outside expanded (capped*5) z → out z = μ z)) :
    Meets lim P entry d [capped,expanded,ctx,capped,map,dst] μ
      (325*capped+85) (fun _ out =>
        (∀ j < capped, out (dst+j) = if retained j then value (row j) (letter j) else 0) ∧
        ∀ z < fr, Outside expanded (capped*5) z → Outside dst capped z → out z = μ z) := by
  let source (j : ℕ) := if retained j then expanded+row j*5+(letter j).val+1 else 0
  have hSrc (j : ℕ) (hj : j < capped) : source j ≤ expanded+capped*5 := by
    dsimp [source]
    split
    · rename_i hR
      have := (hRows j hj hR).1
      have := (letter j).isLt
      omega
    · omega
  have hPositive (j : ℕ) (hj : 0 < source j) : retained j = true := by
    by_contra hn
    simp [source,hn] at hj
  have hCapped : capped ≤ lim.space := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryPackedLayerBody
  light_call hLayer using walshDenseSweepTime with ret mem hPost
  obtain ⟨hLayerOut,hKeep⟩ := hPost
  have hMapRead (j : ℕ) (hj : j < capped) : mem (map+j) = (source j : ℤ) := by
    rw [hKeep _ (by omega) (by unfold Apart Outside at *; omega),hPacked j hj]
    unfold source
    split <;> rfl
  have hRead (j : ℕ) (hj : j < capped) (hR : retained j = true) :
      mem (source j-1) = value (row j) (letter j) := by
    obtain ⟨hRank,hActive⟩ := hRows j hj hR
    simpa only [source,hR,ite_true,Nat.add_sub_cancel,hActive] using hLayerOut (row j) hRank (letter j)
  have hPack := selectorPackTileOperand_meets (d := d+1) (μ := mem) source hp hMapRead
    (fun j hj => (hSrc j hj).trans (hExpanded.trans hFr))
    (fun j hj hP => by have := hPositive j hP; rw [hRead j hj this]; exact hValue j hj this)
    (hMap.trans hFr) (hDst.trans hFr) hDstMap
    (fun j hj hp => by
      have hS := hSrc j hj
      have hStart : expanded ≤ source j-1 := by
        have hR := hPositive j hp
        simp only [source,hR,ite_true,Nat.add_sub_cancel]
        omega
      rcases hDstExpanded with h | h <;> omega)
    hSpace (by omega)
  refine Ends.callTo hPack ?_ (by light_side) hDepth (by light_time [walshDenseSweepTime])
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨?_,fun z hz hE hD => (hFrame z hD).trans (hKeep z hz hE)⟩
  intro j hj
  by_cases hR : retained j = true
  · have hNZ : source j ≠ 0 := by simp [source,hR]
    simpa only [hR,ite_true,if_neg hNZ,hRead j hj hR] using hOut j hj
  · have hZero : source j = 0 := by simp [source,hR]
    simpa [hR,hZero] using hOut j hj

/-- Persist one active-fiber flag in the mark table consumed by the
guarded layer. The decoded parent and limit table are left alone. -/
def selectorHighDictionaryMarkBody (pClass : ℕ) : Stmt :=
  .call pClass [v 0,k 1,v 1,v 2,k 0] 4 ;;
  .store (v 3) (v 4) ;;
  .set 0 (k 0)

open Classical in
theorem selectorHighDictionaryMark_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program} {d entry pClass pTest decoded limits dst : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (word : {word // AlignedBaseWithinCaps sites cap word})
    (he : P[entry]? = some (selectorHighDictionaryMarkBody pClass))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space) (hLimitsFit : limits+n ≤ lim.space) (hDst : dst < lim.space)
    (hRaw : ∀ i : Fin n, μ (decoded+i.val) = selectorHighAnchorLetterCode (word.val i))
    (hLimits : ∀ i : Fin n, μ (limits+i.val) = ((if i ∈ processed then 5 else radix i : ℕ) : ℤ)) :
    let valid := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hRadix)
    Meets lim P entry d [n,decoded,limits,dst] μ (selectorHighOwnerScanTime n 50+40)
      (fun ret out => ret = 0 ∧ out dst = (if valid then 1 else 0) ∧ SameOutside μ out dst 1) := by
  intro valid
  have hClass := selectorHighDictionaryClassify_meets (d := d+1) sites cap processed radix hRadix
    word hc ht (by omega) hSpace hFive hRawFit hLimitsFit hRaw hLimits
  apply Meets.of_body he
  unfold selectorHighDictionaryMarkBody
  light_call hClass with ret mem hPost
  obtain ⟨rfl,hRet⟩ := hPost
  have hBit : 0 ≤ ret ∧ ret ≤ 1 := by rw [hRet]; split <;> omega
  light_store dst ret
  refine Ends.setTo 0 ⟨rfl,(Function.update_self ..).trans hRet,?_⟩ (by light_side) (by light_time)
  intro i hi
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one canonical rank once. Its four source addresses, active
fiber flag and retained-output pointer go directly to the layer tables. -/
def selectorHighDictionaryPlanRowBody (pRecord pMark pMap : ℕ) : Stmt :=
  .call pRecord [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,k 0,v 20] 25 ;;
  .call pMark [v 0,v 13,v 19,v 22] 25 ;;
  .call pMap [v 0,v 13,v 21,v 20,v 17,v 18,v 24,v 23] 0

def selectorHighDictionaryPlanRowArgs
    (n rank levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys coord src fiberLimits row outputLimits mark map expanded : ℕ) : List ℤ :=
  [n,rank,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
    mask,digits,keys,coord,src,fiberLimits,row,outputLimits,mark,map,expanded]

def selectorHighDictionaryPlanRowTime (n levels V bits : ℕ) : ℕ :=
  selectorHighZetaRankedLinksTime n levels V bits + 2*selectorHighOwnerScanTime n 50+240

theorem selectorHighDictionaryPlanRowTime_eq (n levels V bits : ℕ) :
    selectorHighDictionaryPlanRowTime n levels V bits =
      n*(172*Nat.log 2 (V+1)+116*bits+1510)+70*levels+2065 := by
  unfold selectorHighDictionaryPlanRowTime selectorHighZetaRankedLinksTime
    selectorHighZetaDecodeKeyTime selectorHighOwnerCatalogDecodeTime selectorHighOwnerCatalogDigitBudget
    exactQuotientTime selectorHighOwnerScanTime
  ring

set_option maxHeartbeats 750000 in
open Classical in
theorem selectorHighDictionaryPlanRow_meets {G : Type*} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRecord pMark pMap pClass pTest pPointer levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits row outputLimits mark map expanded V : ℕ}
    {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (rank : Fin (∑ c, alignedMaskBlockSize sites cap c))
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlanRowBody pRecord pMark pMap))
    (hm : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hp : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hc : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (ht : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hDepth : d+2 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRawFit : decoded+n ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ lim.space) (hOLFit : outputLimits+n ≤ lim.space)
    (hMarkFit : mark < lim.space) (hMapFit : map < lim.space) (hRowFit : row+5 ≤ lim.space)
    (hMarkRow : Outside row 5 mark) (hMapRow : Outside row 5 map)
    (hMarkDecoded : Outside decoded n mark) (hMarkOutputLimits : Outside outputLimits n mark)
    (hMarkMap : mark ≠ map)
    (hKeepFL : ∀ i < n, keep (fiberLimits+i)) (hKeepOL : ∀ i < n, keep (outputLimits+i))
    (hFiberLimits : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOutputLimits : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ)) :
    let capped := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let word := ranking.symm rank
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    let fiber := (ranking (selectorHighDictionaryFiberKey word coord)).val
    let link := fun j : Fin 4 => (src+(ranking (selectorHighDictionaryOrdinaryKey word coord j)).val : ℕ)
    src+capped ≤ lim.space → expanded+5*capped ≤ lim.space →
    (∀ z ∈ selectorHighZetaRankedSweepArgs n rank.val levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src 0 row, z ≤ lim.word) →
    Meets lim P pRecord (d+1)
      (selectorHighZetaRankedSweepArgs n rank.val levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src 0 row)
      μ (selectorHighZetaRankedLinksTime n levels V bits) (fun _ out =>
        (∀ j : Fin 4, out (row+(j.val+1)) = (link j : ℤ)) ∧
        (∀ i : Fin n, out (decoded+i.val) = selectorHighAnchorLetterCode (word.val i)) ∧
        ∀ x, keep x → out x = μ x) →
    Meets lim P entry d (selectorHighDictionaryPlanRowArgs n rank.val levels blocks offsets powers slot
      p2 p4 fr bits maskTape labelTape decoded mask digits keys coord.val src fiberLimits row
      outputLimits mark map expanded) μ (selectorHighDictionaryPlanRowTime n levels V bits)
      (fun _ out =>
        (∀ j : Fin 4, out (row+(j.val+1)) = (link j : ℤ)) ∧
        out mark = (if active then 1 else 0) ∧
        out map = (if retained then
          (expanded : ℤ)+5*fiber+selectorHighAnchorLetterCode (word.val coord)+1 else 0) ∧
        ∀ x, keep x → Outside mark 1 x → Outside map 1 x → out x = μ x) := by
  intro capped blocks ranking word hFiberRadix active retained fiber link hSrc hExpanded hArg hRec
  have hn : (n : ℤ) ≤ lim.word := by omega
  have hRank := rank.isLt
  have hCoord := coord.isLt
  simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlanRowBody selectorHighDictionaryPlanRowArgs selectorHighDictionaryPlanRowTime
  light_call hRec using selectorHighZetaRankedSweepArgs with ret mem hPost
  obtain ⟨hLinks,hDecoded,hKeep⟩ := hPost
  have hFL (i : Fin n) : mem (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ) :=
    (hKeep _ (hKeepFL i.val i.isLt)).trans (hFiberLimits i)
  have hMk := selectorHighDictionaryMark_meets (d := d+1) sites cap processed
    (Function.update radix coord 1) hFiberRadix word hm hc ht (by omega) hSpace hFive
    hRawFit hFLFit hMarkFit hDecoded hFL
  light_call hMk with ret' marked hPost'
  obtain ⟨_,hMark,hKeepMark⟩ := hPost'
  have hOL (i : Fin n) : marked (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ) := by
    have hi := i.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans
      ((hKeep _ (hKeepOL i.val hi)).trans (hOutputLimits i))
  have hRaw (i : Fin n) : marked (decoded+i.val) = selectorHighAnchorLetterCode (word.val i) := by
    have hi := i.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans (hDecoded i)
  have hRecLinks (j : Fin 4) : marked (row+(j.val+1)) = (link j : ℤ) := by
    have hj := j.isLt
    exact (hKeepMark _ (by unfold Outside at *; omega)).trans (hLinks j)
  have hMap := selectorHighDictionaryCappedPack_meets (d := d+1) sites cap
    (insert coord processed) radix hRadix word coord hp hc ht hPointer (by omega) hSpace hFive
    hRawFit hOLFit (by omega) hMapFit hRaw hOL hExpanded hSrc (fun _ => hRecLinks 0)
  refine Ends.callTo hMap ?_ (by light_side) (by omega) (by light_time)
  rintro ret'' out ⟨_,hOutput,hKeepMap⟩
  refine ⟨?_,(hKeepMap _ (by unfold Outside; omega)).trans hMark,hOutput,?_⟩
  · intro j
    have hj := j.isLt
    exact (hKeepMap _ (by unfold Outside at *; omega)).trans (hRecLinks j)
  · intro x hx hm ho
    exact (hKeepMap x ho).trans ((hKeepMark x hm).trans (hKeep x hx))

/-- Traverse all dense ranks into disjoint row, mark and pack tables. -/
def selectorHighDictionaryPlanSweepBody (pRow : ℕ) : Stmt :=
  .for 25 (v 1) (.call pRow
    [v 0,v 25,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20 +' k 5 *' v 25,v 21,
      v 22 +' v 25,v 23 +' v 25,v 24] 26) ;;
  .set 0 (k 0)

def selectorHighDictionaryPlanFrame (scratch : ℕ → Prop)
    (rows marks maps count : ℕ) (x : ℕ) : Prop :=
  Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x ∧ ¬ scratch x

set_option maxHeartbeats 800000 in
theorem selectorHighDictionaryPlanSweep_meets
    {lim : Limits} {P : Program} {d entry pRow n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits
      marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (source : ℕ → Fin 4 → ℤ) (flag pointer : ℕ → ℤ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word)
    (hRows : rows+5*count ≤ lim.space) (hMarks : marks+count ≤ lim.space)
    (hMaps : maps+count ≤ lim.space)
    (hRM : Apart rows (5*count) marks count) (hRP : Apart rows (5*count) maps count)
    (hMP : Apart marks count maps count)
    (hScratch : ∀ x, scratch x → Outside rows (5*count) x ∧
      Outside marks count x ∧ Outside maps count x)
    (hArgs : ∀ z ∈ selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr
        bits maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits marks maps expanded,
      z ≤ lim.word)
    (hRun : ∀ i < count, ∀ mem,
      (∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighDictionaryPlanRowArgs n i levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord src fiberLimits (rows+5*i)
          outputLimits (marks+i) (maps+i) expanded)
        mem (selectorHighDictionaryPlanRowTime n levels V bits) (fun _ out =>
          (∀ j : Fin 4, out (rows+5*i+(j.val+1)) = source i j) ∧
          out (marks+i) = flag i ∧ out (maps+i) = pointer i ∧
          ∀ x, selectorHighDictionaryPlanFrame scratch (rows+5*i) (marks+i) (maps+i) 1 x →
            out x = mem x)) :
    Meets lim P entry d
      (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord src fiberLimits rows outputLimits marks maps expanded)
      μ (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20) (fun _ out =>
        (∀ i < count, ∀ j : Fin 4, out (rows+5*i+(j.val+1)) = source i j) ∧
        (∀ i < count, out (marks+i) = flag i ∧ out (maps+i) = pointer i) ∧
        ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → out x = μ x) := by
  let tick := selectorHighDictionaryPlanRowTime n levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < k, ∀ j : Fin 4, mem (rows+5*i+(j.val+1)) = source i j) ∧
    (∀ i < k, mem (marks+i) = flag i ∧ mem (maps+i) = pointer i) ∧
    ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x
  have hCount : (count : ℤ) ≤ lim.word := by omega
  have hStable (i : ℕ) (hi : i < count) (x : ℕ)
      (h : selectorHighDictionaryPlanFrame scratch rows marks maps count x) :
      selectorHighDictionaryPlanFrame scratch (rows+5*i) (marks+i) (maps+i) 1 x := by
    obtain ⟨hR,hM,hP,hS⟩ := h
    exact ⟨by unfold Outside at *; omega,by unfold Outside at *; omega,
      by unfold Outside at *; omega,hS⟩
  have hOld (i k : ℕ) (hi : i < k) (hk : k < count) (j : Fin 4) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1
        (rows+5*i+(j.val+1)) := by
    have hj := j.isLt
    have hN : ¬ scratch (rows+5*i+(j.val+1)) := by
      intro hs
      have hx := (hScratch _ hs).1
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside; omega,by unfold Outside Apart at *; omega,
      by unfold Outside Apart at *; omega,hN⟩
  have hOldMark (i k : ℕ) (hi : i < k) (hk : k < count) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 (marks+i) := by
    have hN : ¬ scratch (marks+i) := by
      intro hs
      have hx := (hScratch _ hs).2.1
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside Apart at *; omega,by unfold Outside; omega,
      by unfold Outside Apart at *; omega,hN⟩
  have hOldMap (i k : ℕ) (hi : i < k) (hk : k < count) :
      selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 (maps+i) := by
    have hN : ¬ scratch (maps+i) := by
      intro hs
      have hx := (hScratch _ hs).2.2
      unfold Outside at hx
      omega
    exact ⟨by unfold Outside Apart at *; omega,by unfold Outside Apart at *; omega,
      by unfold Outside; omega,hN⟩
  simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hArgs
  have := hArgs n (by simp)
  have := hArgs levels (by simp)
  have := hArgs blocks (by simp)
  have := hArgs offsets (by simp)
  have := hArgs powers (by simp)
  have := hArgs slot (by simp)
  have := hArgs p2 (by simp)
  have := hArgs p4 (by simp)
  have := hArgs fr (by simp)
  have := hArgs bits (by simp)
  have := hArgs maskTape (by simp)
  have := hArgs labelTape (by simp)
  have := hArgs decoded (by simp)
  have := hArgs mask (by simp)
  have := hArgs digits (by simp)
  have := hArgs keys (by simp)
  have := hArgs coord (by simp)
  have := hArgs src (by simp)
  have := hArgs fiberLimits (by simp)
  have := hArgs outputLimits (by simp)
  have := hArgs expanded (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlanSweepBody selectorHighDictionaryPlanRowArgs
  refine Ends.next (count*(tick+65)+10)
    (Ends.forScratch [26] Inv count (tick+55)
      ⟨by intro i hi; omega,by intro i hi; omega,fun _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro k loc mem hk hInv
    have hStep := hRun k hk mem hInv.2.2
    refine Ends.callTo hStep ?_
      (by light_side [selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time [tick])
    rintro _ out ⟨hSource,hMark,hMap,hKeep⟩
    change Inv (k+1) out
    refine ⟨?_,?_,fun x hx => (hKeep x (hStable k hk x hx)).trans (hInv.2.2 x hx)⟩
    · intro i hi j
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|hi'
      · exact hSource j
      · exact (hKeep _ (hOld i k hi' hk j)).trans (hInv.1 i hi' j)
    · intro i hi
      rcases Nat.eq_or_lt_of_le (show i ≤ k by omega) with rfl|hi'
      · exact ⟨hMark,hMap⟩
      · exact ⟨(hKeep _ (hOldMark i k hi' hk)).trans (hInv.2.1 i hi').1,
          (hKeep _ (hOldMap i k hi' hk)).trans (hInv.2.1 i hi').2⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left count (show 1+(tick+55)+7 ≤ tick+65 by omega)
    omega
  · light_time [tick]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

private theorem dictionarySubApart {a width offset width' b w : ℕ}
    (h : Apart a width b w) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b w := by
  rcases h with h|h <;> unfold Apart <;> omega (config := { splitDisjunctions := false })

private theorem dictionaryInside_not_outside {base len off : ℕ} (h : off < len) :
    ¬ Outside base len (base+off) := by
  rintro (h'|h') <;> omega

set_option maxHeartbeats 3000000 in
open Classical in
theorem selectorHighCappedDictionaryPlanRows_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+8 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    ∀ k (hk : k < count) mem,
      (∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → mem x = μ x) →
      Meets lim P pRow (d+1)
        (selectorHighDictionaryPlanRowArgs n k levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys coord.val src fiberLimits (rows+5*k)
          outputLimits (marks+k) (maps+k) expanded)
        mem (selectorHighDictionaryPlanRowTime n levels V bits) (fun _ out =>
          (∀ j : Fin 4, out (rows+5*k+(j.val+1)) =
            ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨k,hk⟩) coord j)).val : ℕ) : ℤ)) ∧
          out (marks+k) = (if active (ranking.symm ⟨k,hk⟩) then 1 else 0) ∧
          out (maps+k) = (if retained (ranking.symm ⟨k,hk⟩) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨k,hk⟩) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)+1 else 0) ∧
          ∀ x, selectorHighDictionaryPlanFrame scratch (rows+5*k) (marks+k) (maps+k) 1 x →
            out x = mem x) := by
  intro count blocks ranking scratch hFiberRadix active retained hMarks hMaps hExpanded
    hRM hRP hMP hScratch hProtect hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change rows+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  intro k hk mem hKeep
  let rank : Fin count := ⟨k,hk⟩
  let row := rows+5*k
  let mark := marks+k
  let map := maps+k
  let keep (x : ℕ) := Outside row 5 x ∧ ¬ scratch x
  have hFitRow : row+5 ≤ lim.space := by dsimp [row]; omega (config := { splitDisjunctions := false })
  have hLocal (x : ℕ) (hx : selectorHighDictionaryPlanFrame scratch rows marks maps count x) :
      keep x := by
    refine ⟨?_,hx.2.2.2⟩
    have h := hx.1
    unfold Outside at h ⊢
    dsimp [row]
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hMarkNoRaw : Outside decoded n mark := by
    by_contra hn
    have h := (hScratch mark (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hn)))))).2.1
    unfold Outside mark at h
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hMarkNoOutput : Outside outputLimits n mark := by
    by_contra hn
    have h := (hProtect mark (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hn))))))).2.1
    unfold Outside mark at h
    rcases h with h|h <;> omega (config := { splitDisjunctions := false })
  have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inl (dictionaryInside_not_outside hi))))).trans (hPowSearch i hi)
  have hCurrentOff (i : Fin (blocks+1)) :
      mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) :=
    (hKeep _ (hProtect _ (by
      have hi := i.isLt
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))))).trans (hOffsets i)
  have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    apply hKeep
    apply hProtect
    left
    exact dictionaryInside_not_outside hi)
  have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))).trans (hData2 i hi)
  have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hKeep _ (hProtect _ (by
      exact Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi))))))).trans (hData4 i hi)
  have hKF (i : ℕ) (hi : i < n) : selectorHighDictionaryPlanFrame scratch rows marks maps count
      (fiberLimits+i) := hProtect _ (by
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryInside_not_outside hi)))))))
  have hKO (i : ℕ) (hi : i < n) : selectorHighDictionaryPlanFrame scratch rows marks maps count
      (outputLimits+i) := hProtect _ (by
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dictionaryInside_not_outside hi)))))))
  obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit rank
  have hWidth : 5*k+5 ≤ 5*count := by omega (config := { splitDisjunctions := false })
  have hRun := selectorHighCappedRankedDictionary_meets (d := d+2) (μ := mem)
    (zeroCell := 0) (dst := row)
    sites cap coord rank hRanked hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hRecord
    hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega (config := { splitDisjunctions := false })) hSlot hPowers hLevels hBinary
    hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
    hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
    hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
    hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hFitRow (by omega (config := { splitDisjunctions := false })) hSmall hMaskCap hLabelCap hSep
    hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    (dictionarySubApart hDstKeys hWidth) (dictionarySubApart hDstRaw hWidth) hOff
    (dictionarySubApart hDstOff hWidth) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
    hSlotOff hSrc hCurrentOff hC hL hCB hLB
  refine (selectorHighDictionaryPlanRow_meets (d := d+1) (μ := mem) (V := V)
    (row := row) (mark := mark) (map := map) sites cap coord rank processed radix hRadix keep hRow
    hMark hMap hClass hTest hPointer (by omega (config := { splitDisjunctions := false })) hSpace (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false }))
    (by omega (config := { splitDisjunctions := false })) (by dsimp [mark]; omega (config := { splitDisjunctions := false })) (by dsimp [map]; omega (config := { splitDisjunctions := false })) hFitRow
    (by rcases hRM with h|h <;> unfold Outside row mark <;> omega (config := { splitDisjunctions := false }))
    (by rcases hRP with h|h <;> unfold Outside row map <;> omega (config := { splitDisjunctions := false }))
    hMarkNoRaw hMarkNoOutput (by rcases hMP with h|h <;> dsimp [mark,map] <;> omega (config := { splitDisjunctions := false }))
    (fun i hi => hLocal _ (hKF i hi)) (fun i hi => hLocal _ (hKO i hi))
    (fun i => (hKeep _ (hKF i.val i.isLt)).trans (hFL i))
    (fun i => (hKeep _ (hKO i.val i.isLt)).trans (hOL i)) hSrc hExpanded ?_ ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighZetaRankedSweepArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega (config := { splitDisjunctions := false })
  · refine hRun.mono le_rfl ?_
    rintro ret out ⟨_,_,hLinks',hRaw,hFrame⟩
    refine ⟨hLinks',hRaw,?_⟩
    intro x hx
    obtain ⟨hOut,hS⟩ := hx
    have hx' : x < fr := not_le.mp (fun h => hS (Or.inl h))
    have hSlot' : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
    have hMaskTape' : Outside maskTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inl h))))
    have hLabelTape' : Outside labelTape n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have hDecoded' : Outside decoded n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    have hMask' : Outside mask n x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    have hDigits' : Outside digits (n+1) x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
    have hKeys' : Outside keys 8 x := Classical.byContradiction
      (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
    exact hFrame x hx' hSlot' hMaskTape' hLabelTape' hDecoded' hMask' hDigits' hKeys' hOut
  · rintro ret out ⟨hL,hM,hP,hF⟩
    refine ⟨hL,?_,?_,fun x hx => hF x ⟨hx.1,hx.2.2.2⟩ hx.2.1 hx.2.2.1⟩
    · split
      · rename_i h
        exact hM.trans (if_pos h)
      · rename_i h
        exact hM.trans (if_neg h)
    · split
      · rename_i h
        exact hP.trans (if_pos h)
      · rename_i h
        exact hP.trans (if_neg h)

set_option maxHeartbeats 3000000 in
open Classical in
theorem selectorHighCappedDictionaryPlanSweep_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src fiberLimits rows outputLimits marks maps expanded V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (he : P[entry]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+8 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hSrc : src+(∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hFLFit : fiberLimits+n ≤ fr) (hOLFit : outputLimits+n ≤ fr)
    (hFL : ∀ i : Fin n, μ (fiberLimits+i.val) =
      ((if i ∈ processed then 5 else (Function.update radix coord 1) i : ℕ) : ℤ))
    (hOL : ∀ i : Fin n, μ (outputLimits+i.val) =
      ((if i ∈ insert coord processed then 5 else radix i : ℕ) : ℤ))
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ lim.space →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    (∀ x, scratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits n x ∨ ¬ Outside outputLimits n x) →
      selectorHighDictionaryPlanFrame scratch rows marks maps count x) →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    Meets lim P entry d
      (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits
        marks maps expanded) μ
      (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20)
      (fun _ out =>
        (∀ i : Fin count, ∀ j : Fin 4, out (rows+5*i.val+(j.val+1)) =
          ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm i) coord j)).val : ℕ) : ℤ)) ∧
        (∀ i : Fin count, out (marks+i.val) = (if active (ranking.symm i) then 1 else 0) ∧
          out (maps+i.val) = (if retained (ranking.symm i) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm i) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm i).val coord)+1 else 0)) ∧
        ∀ x, selectorHighDictionaryPlanFrame scratch rows marks maps count x → out x = μ x) := by
  intro count blocks ranking scratch hFiberRadix active retained hMarks hMaps hExpanded
    hRM hRP hMP hScratch hProtect hKeyFit
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  change offsets+(blocks+1) ≤ fr at hOff
  change rows+5*count ≤ fr at hDst
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff.trans hFrSpace))).trans hSpace
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord' : ((2^n : ℕ) : ℤ) ≤ lim.word := by simpa [blocks] using hBlockWord
  let link (k : ℕ) (j : Fin 4) : ℤ :=
    if hk : k < count then ((src+(ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨k,hk⟩)
      coord j)).val : ℕ) : ℤ) else 0
  let flag (k : ℕ) : ℤ := if hk : k < count then
    if active (ranking.symm ⟨k,hk⟩) then 1 else 0 else 0
  let ptr (k : ℕ) : ℤ := if hk : k < count then
    if retained (ranking.symm ⟨k,hk⟩) then
      (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨k,hk⟩) coord)).val : ℤ)
        +selectorHighAnchorLetterCode ((ranking.symm ⟨k,hk⟩).val coord)+1 else 0 else 0
  refine (selectorHighDictionaryPlanSweep_meets link flag ptr scratch he (by omega (config := { splitDisjunctions := false }))
    hSpace (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) hRM hRP hMP hScratch ?_ ?_).mono le_rfl ?_
  · intro x hx
    simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | assumption | omega (config := { splitDisjunctions := false })
  · intro k hk mem hKeep
    refine (selectorHighCappedDictionaryPlanRows_meets sites cap coord processed radix hRadix
      hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq
      hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
      hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
      hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys
      hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
      hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
      hSlotOff hSrc hFLFit hOLFit hFL hOL hOffsets hMarks hMaps hExpanded hRM hRP hMP hScratch hProtect
      hKeyFit k hk mem hKeep).mono le_rfl ?_
    rintro ret out ⟨hL,hM,hP,hF⟩
    refine ⟨by simpa only [link,dif_pos hk] using hL,?_,?_,hF⟩
    · simp only [flag,dif_pos hk]
      split
      · rename_i h
        exact hM.trans (if_pos h)
      · rename_i h
        exact hM.trans (if_neg h)
    · simp only [ptr,dif_pos hk]
      split
      · rename_i h
        exact hP.trans (if_pos h)
      · rename_i h
        exact hP.trans (if_neg h)
  · rintro ret out ⟨hSource,hMarkMap,hFrame⟩
    refine ⟨?_,?_,hFrame⟩
    · intro i j
      simpa only [link,dif_pos i.isLt,Fin.eta] using hSource i.val i.isLt j
    · intro i
      simpa only [flag,ptr,dif_pos i.isLt,Fin.eta] using hMarkMap i.val i.isLt

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Run the rank planner once and pass its records, marks and map to the
packed evaluator without re-decoding the input rows. -/
def selectorHighDictionaryPlannedLayerBody (pPlan pPacked : ℕ) : Stmt :=
  .call pPlan [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24] 27 ;;
  .call pPacked [v 1,v 24,v 25,v 1,v 23,v 26] 0

theorem selectorHighDictionaryLocal_abs_le (normal : Bool) (label : Option (Bool × Bool))
    (x : Fin 4 → ℤ) {B : ℤ} (hB : ∀ i, |x i| ≤ B) :
    |selectorHighDictionaryLocal normal label x| ≤ 3*B := by
  have h0 := abs_le.mp (hB 0)
  have h1 := abs_le.mp (hB 1)
  have h2 := abs_le.mp (hB 2)
  have h3 := abs_le.mp (hB 3)
  have h0' := abs_le.mp (hB ((0 : Fin 3).castAdd 1))
  have h1' := abs_le.mp (hB ((1 : Fin 3).castAdd 1))
  have h2' := abs_le.mp (hB ((2 : Fin 3).castAdd 1))
  cases normal <;> cases label with
  | none =>
    rw [abs_le]
    norm_num [selectorHighDictionaryLocal,alignedNormalForm,alignedOppositeForm,Fin.castSucc]
    omega
  | some p =>
    obtain ⟨a,b⟩ := p
    cases a <;> cases b <;> rw [abs_le] <;>
      norm_num [selectorHighDictionaryLocal,alignedNormalForm,alignedOppositeForm,Fin.castSucc] <;> omega

private def dictionaryCodeIndex (label : Option (Bool × Bool)) : Fin 5 :=
  ⟨(selectorHighAnchorLetterCode label).toNat,by
    have := selectorHighDictionaryLetter_code_bounds label
    omega⟩

private theorem dictionaryCodeIndex_value (label : Option (Bool × Bool)) :
    ((dictionaryCodeIndex label).val : ℤ) = selectorHighAnchorLetterCode label :=
  Int.toNat_of_nonneg (selectorHighDictionaryLetter_code_bounds label).1

private theorem dictionaryCodeIndex_label (label : Option (Bool × Bool)) :
    selectorHighDictionaryLabels (dictionaryCodeIndex label) = label := by
  cases label with
  | none => decide
  | some p => rcases p with ⟨a,b⟩; cases a <;> cases b <;> decide

set_option maxHeartbeats 2000000 in
open Classical in
theorem selectorHighDictionaryPlannedLayer_meets {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d entry pPlan pPacked pLayer pPack pGuard pJob pFill pFiber pCoord
      levels offsets powers slot p2 p4 fr bits maskTape labelTape decoded mask digits keys
      src fiberLimits rows outputLimits marks maps expanded ctx dst V : ℕ} {μ : ℕ → ℤ}
    (normal : Bool) (B : ℤ) (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (coord : Fin n) (processed : Finset (Fin n)) (radix : Fin n → ℕ) (hRadix : ∀ i, radix i ≤ 4)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryPlannedLayerBody pPlan pPacked))
    (hp : P[pPacked]? = some (selectorHighDictionaryPackedLayerBody pLayer pPack))
    (hPack : P[pPack]? = some selectorPackTileOperandBody)
    (hl : P[pLayer]? = some (walshDenseSweepBody pGuard))
    (hg : P[pGuard]? = some (selectorHighDictionaryGuardedJobBody pJob pFill))
    (hj : P[pJob]? = some (selectorHighDictionaryLayerJobBody normal pFiber))
    (hz : P[pFill]? = some oracleOneFillBody)
    (hf : P[pFiber]? = some (if normal then selectorHighNormalFiberBody pCoord else
      selectorHighOppositeFiberBody pCoord))
    (hc : P[pCoord]? = some (if normal then selectorHighNormalCoordinateBody else
      selectorHighOppositeCoordinateBody))
    (hDepth : d+5 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) (hWord : 3*B ≤ lim.word)
    (hFr : fr ≤ lim.space) (hCtx : ctx+2 ≤ fr)
    (hKeepCtx : keep ctx ∧ keep (ctx+1))
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let hFiberRadix : ∀ i, (Function.update radix coord 1) i ≤ 4 := fun i => by
      by_cases h : i = coord
      · subst i
        simp
      · simpa only [Function.update_of_ne h] using hRadix i
    let active := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed
      (Function.update radix coord 1) hFiberRadix)
    let retained := fun word => word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert coord processed) radix hRadix)
    let source := fun word j => src+(ranking (selectorHighDictionaryOrdinaryKey word coord j)).val
    let planArgs := selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys coord.val src fiberLimits rows outputLimits marks maps
      expanded
    let planTime := count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20
    rows+5*count ≤ fr → marks+count ≤ fr → maps+count ≤ fr →
    expanded+5*count ≤ fr → src+count ≤ fr → dst+count ≤ fr →
    Apart expanded (count*5) ctx 2 → Apart expanded (count*5) marks count →
    Apart expanded (count*5) rows (5*count) → Apart expanded (count*5) src count →
    Apart expanded (count*5) maps count → Apart dst count expanded (count*5) → Apart dst count maps count →
    (∀ i < count, keep (src+i) ∧ |μ (src+i)| ≤ B) →
    (∀ x ∈ planArgs, x ≤ lim.word) →
    Meets lim P pPlan (d+1) planArgs μ planTime (fun _ out =>
        (∀ i : Fin count, ∀ j : Fin 4, out (rows+5*i.val+(j.val+1)) = (source (ranking.symm i) j : ℤ)) ∧
        (∀ i : Fin count, out (marks+i.val) = (if active (ranking.symm i) then 1 else 0) ∧
          out (maps+i.val) = (if retained (ranking.symm i) then
            (expanded : ℤ)+5*((ranking (selectorHighDictionaryFiberKey (ranking.symm i) coord)).val : ℤ)
              +selectorHighAnchorLetterCode ((ranking.symm i).val coord)+1 else 0)) ∧
        ∀ x, keep x → out x = μ x) →
    Meets lim P entry d (planArgs ++ [(ctx : ℤ),dst]) μ (planTime+325*count+130)
      (fun _ out =>
        (∀ i : Fin count,
          let word := ranking.symm i
          out (dst+i.val) = if retained word then
            selectorHighDictionaryLocal normal (word.val coord)
              (fun j => μ (source (selectorHighDictionaryFiberKey word coord) j))
            else 0) ∧
        ∀ x < fr, keep x → Outside expanded (count*5) x → Outside dst count x → out x = μ x) := by
  intro count blocks ranking hFiberRadix active retained source planArgs planTime hRows hMarks hMaps
    hExpanded hSrc hDst hExpCtx hExpMarks hExpRows hExpSrc hExpMaps hDstExpanded hDstMaps hInput hArgs hPlan
  let row (i : ℕ) : ℕ := if h : i < count then
    (ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨i,h⟩) coord)).val else 0
  let letter (i : ℕ) : Fin 5 := if h : i < count then
    dictionaryCodeIndex ((ranking.symm ⟨i,h⟩).val coord) else 0
  let on (i : ℕ) : Bool := if h : i < count then decide (active (ranking.symm ⟨i,h⟩)) else false
  let want (i : ℕ) : Bool := if h : i < count then decide (retained (ranking.symm ⟨i,h⟩)) else false
  let address (i : ℕ) (j : Fin 4) : ℕ := if h : i < count then source (ranking.symm ⟨i,h⟩) j else 0
  let value (i : ℕ) (l : Fin 5) :=
    selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l) (fun j => μ (address i j))
  have hRowFits (i : ℕ) (hi : i < count) : row i < count := by
    simp only [row,dif_pos hi]
    exact (ranking (selectorHighDictionaryFiberKey (ranking.symm ⟨i,hi⟩) coord)).isLt
  have hAddr (i : ℕ) (hi : i < count) (j : Fin 4) :
      ∃ k < count, address i j = src+k := by
    let k := ranking (selectorHighDictionaryOrdinaryKey (ranking.symm ⟨i,hi⟩) coord j)
    exact ⟨k.val,k.isLt,by simp only [address,dif_pos hi,source,k]⟩
  have hWords (i : ℕ) (hi : i < count) (l : Fin 5) : |value i l| ≤ lim.word := by
    apply (selectorHighDictionaryLocal_abs_le normal _ _ (B := B) ?_).trans hWord
    intro j
    obtain ⟨k,hk,hEq⟩ := hAddr i hi j
    rw [hEq]
    exact (hInput k hk).2
  have hActiveRow (i : ℕ) (hi : i < count) (hR : want i = true) : on (row i) = true := by
    have ht : retained (ranking.symm ⟨i,hi⟩) := by simpa [want,hi] using hR
    have hA := selectorHighDictionaryFiberKey_range sites cap processed radix hRadix coord
      (ranking.symm ⟨i,hi⟩) ht
    unfold on
    rw [dif_pos (hRowFits i hi)]
    simp only [row,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
    exact decide_eq_true hA
  have hSpaceCount : (count : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCoord := coord.isLt
  simp only [planArgs,selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hArgs
  have := hArgs n (by simp)
  have := hArgs levels (by simp)
  have := hArgs blocks (by simp)
  have := hArgs offsets (by simp)
  have := hArgs powers (by simp)
  have := hArgs slot (by simp)
  have := hArgs p2 (by simp)
  have := hArgs p4 (by simp)
  have := hArgs fr (by simp)
  have := hArgs bits (by simp)
  have := hArgs maskTape (by simp)
  have := hArgs labelTape (by simp)
  have := hArgs decoded (by simp)
  have := hArgs mask (by simp)
  have := hArgs digits (by simp)
  have := hArgs keys (by simp)
  have := hArgs (coord.val : ℤ) (by simp)
  have := hArgs src (by simp)
  have := hArgs fiberLimits (by simp)
  have := hArgs outputLimits (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryPlannedLayerBody
  light_call hPlan using planArgs,selectorHighDictionaryPlanRowArgs with ret mem hPost
  obtain ⟨hRecords,hMarksMaps,hKeep⟩ := hPost
  have hContext' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
    ⟨(hKeep _ hKeepCtx.1).trans hContext.1,(hKeep _ hKeepCtx.2).trans hContext.2⟩
  have hMark (i : ℕ) (hi : i < count) : mem (marks+i) = (if on i then 1 else 0) := by
    simpa only [on,dif_pos hi,decide_eq_true_eq] using (hMarksMaps ⟨i,hi⟩).1
  have hLayer := selectorHighDictionaryGuardedLayer_meets (d := d+2) (μ := mem)
    normal on address B hl hg hj hz hf hc (by omega (config := { splitDisjunctions := false })) hSpace hFive hWord hFr hCtx hRows hMarks
    (by omega (config := { splitDisjunctions := false })) hExpCtx hExpMarks hExpRows hContext' hMark (by
      intro i hi _ j
      refine ⟨by simpa only [address,dif_pos hi] using hRecords ⟨i,hi⟩ j,?_⟩
      intro _
      obtain ⟨k,hk,hEq⟩ := hAddr i hi j
      rw [hEq,hKeep _ (hInput k hk).1]
      refine ⟨by omega (config := { splitDisjunctions := false }),?_,(hInput k hk).2⟩
      rcases hExpSrc with h|h <;> unfold Outside <;> omega (config := { splitDisjunctions := false }))
  have hValueEq (i : ℕ) (hi : i < count) (l : Fin 5) :
      selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l) (fun j => mem (address i j)) =
        value i l := by
    have hMem (j : Fin 4) : mem (address i j) = μ (address i j) := by
      obtain ⟨k,hk,hEq⟩ := hAddr i hi j
      rw [hEq,hKeep _ (hInput k hk).1]
    exact congrArg (selectorHighDictionaryLocal normal (selectorHighDictionaryLabels l)) (funext hMem)
  have hMap (i : ℕ) (hi : i < count) : mem (maps+i) =
      (if want i then ((expanded+row i*5+(letter i).val+1 : ℕ) : ℤ) else 0) := by
    have h := (hMarksMaps ⟨i,hi⟩).2
    simp only [want,row,letter,dif_pos hi,decide_eq_true_eq,Nat.cast_add,Nat.cast_mul,
      Nat.cast_one,Nat.cast_ofNat,dictionaryCodeIndex_value] at h ⊢
    simpa only [mul_comm (5 : ℤ)] using h
  have hEval := selectorHighDictionaryGuardedPackedLayer_meets (d := d+1) (μ := mem)
    on want row letter value hp hPack (by omega (config := { splitDisjunctions := false })) hSpace hFive hFr (by omega (config := { splitDisjunctions := false })) (by omega (config := { splitDisjunctions := false })) hMaps hDst
    hExpMaps hDstExpanded hDstMaps (fun i hi hv => ⟨hRowFits i hi,hActiveRow i hi hv⟩)
    (fun i hi _ => hWords _ (hRowFits i hi) _) hMap (hLayer.mono le_rfl (by
      rintro _ _ ⟨_,hVal,hFrame⟩
      exact ⟨fun i hi l => by simpa only [hValueEq i hi l] using hVal i hi l,hFrame⟩))
  refine Ends.callTo hEval ?_
    (by light_side [planArgs,selectorHighDictionaryPlanRowArgs]) (by omega (config := { splitDisjunctions := false })) (by light_time)
  rintro _ out ⟨hOut,hFrame⟩
  refine ⟨?_,fun x hx hk hE hD => (hFrame x hx hE hD).trans (hKeep x hk)⟩
  intro i
  have hi := i.isLt
  have hAddress (j : Fin 4) : address (row i.val) j =
      source (selectorHighDictionaryFiberKey (ranking.symm i) coord) j := by
    unfold address
    rw [dif_pos (hRowFits i.val hi)]
    simp only [row,dif_pos hi,Fin.eta,Equiv.symm_apply_apply]
  have hLabel : selectorHighDictionaryLabels (letter i.val) = (ranking.symm i).val coord := by
    simp only [letter,dif_pos hi,Fin.eta,dictionaryCodeIndex_label]
  have hValue : value (row i.val) (letter i.val) =
      selectorHighDictionaryLocal normal ((ranking.symm i).val coord)
        (fun j => μ (source (selectorHighDictionaryFiberKey (ranking.symm i) coord) j)) := by
    unfold value
    rw [hLabel]
    apply congrArg _
    funext j
    rw [hAddress]
  simpa only [want,dif_pos hi,Fin.eta,decide_eq_true_eq,hValue] using hOut i.val hi

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Stage `k` transforms coordinate `k` and reads the preceding
contiguous layer. The first and second coordinate intervals can use
different fixed local kernels. -/
def selectorHighDictionaryScheduleStageArgs : List Expr :=
  [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,
    v 26,v 17 +' v 1 *' v 26,v 18 +' v 0 *' v 26,v 19,v 20 +' v 0 *' v 26,
    v 21,v 22,v 23,v 24,v 17 +' v 1 *' (v 26 +' k 1)]

def selectorHighDictionaryScheduleBody (pFirst pSecond : ℕ) : Stmt :=
  .for 26 (v 0) (.ite (v 26 <' v 25)
    (.call pFirst selectorHighDictionaryScheduleStageArgs 27)
    (.call pSecond selectorHighDictionaryScheduleStageArgs 27)) ;;
  .set 0 (k 0)

def selectorHighDictionaryScheduleArgs
    (n count levels blocks offsets powers slot p2 p4 fr bits maskTape labelTape decoded
      mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut : ℕ) : List ℤ :=
  [n,count,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
    mask,digits,keys,arena,fiberLimits,rows,outputLimits,marks,maps,expanded,ctx,cut]

def selectorHighDictionaryPlannedLayerTime (n count levels V bits : ℕ) : ℕ :=
  count*(selectorHighDictionaryPlanRowTime n levels V bits+390)+150

theorem selectorHighDictionaryPlannedLayerTime_eq (n count levels V bits : ℕ) :
    selectorHighDictionaryPlannedLayerTime n count levels V bits =
      (count*(selectorHighDictionaryPlanRowTime n levels V bits+65)+20)+325*count+130 := by
  unfold selectorHighDictionaryPlannedLayerTime
  ring

def selectorHighDictionaryScheduleTime (n count levels V bits : ℕ) : ℕ :=
  n*(selectorHighDictionaryPlannedLayerTime n count levels V bits+125)+20

theorem selectorHighDictionaryScheduleTime_eq (n count levels V bits : ℕ) :
    selectorHighDictionaryScheduleTime n count levels V bits =
      n*(count*(n*(172*Nat.log 2 (V+1)+116*bits+1510)+70*levels+2455)+275)+20 := by
  unfold selectorHighDictionaryScheduleTime selectorHighDictionaryPlannedLayerTime
  rw [selectorHighDictionaryPlanRowTime_eq]

/-- A capped row key always fits a search range of `4^n` and
a digit table of `2*n+1` bits. -/
theorem selectorHighDictionarySchedule_keyBounds {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    let key := alignedCappedBaseOffsetKey sites cap word
    key.1.val ≤ 4^n ∧ key.2.val ≤ 4^n ∧
      key.1.val < 2^(2*n+1) ∧ key.2.val < 2^(2*n+1) := by
  intro key
  have hMask : key.1.val < 2^n := by simpa only [Fintype.card_fin] using key.1.isLt
  have hBlock : alignedMaskBlockSize sites cap key.1 ≤ 4^n := by
    simp only [alignedMaskBlockSize]
    split
    · exact Nat.pow_le_pow_right (by decide) (by simp)
    · exact Nat.zero_le _
  have hLabel := key.2.isLt.trans_le hBlock
  have hMask' : key.1.val ≤ 4^n := hMask.le.trans (Nat.pow_le_pow_left (by decide) _)
  have hBits : 4^n < 2^(2*n+1) := by
    have hPow : 2^(2*n) = 4^n := by rw [pow_mul]; rfl
    rw [pow_succ,hPow]
    have : 0 < (4 : ℕ)^n := by positivity
    omega
  exact ⟨hMask',hLabel.le,hMask'.trans_lt hBits,hLabel.trans hBits⟩

set_option maxHeartbeats 1200000 in
/-- Execute all planned dictionary layers at their actual arena
addresses. The proof maintains the preceding layer and any protected
tables required by the next planned call. -/
theorem selectorHighDictionarySchedule_meets
    {lim : Limits} {P : Program}
    {d entry pFirst pSecond n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
      marks maps expanded ctx cut V : ℕ}
    {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (scratch : ℕ → Prop)
    (he : P[entry]? = some (selectorHighDictionaryScheduleBody pFirst pSecond))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : 1 ≤ lim.word)
    (hArena : arena+count*(n+1) ≤ lim.space)
    (hFiberLimits : fiberLimits+n*n ≤ lim.space) (hOutputLimits : outputLimits+n*n ≤ lim.space)
    (hArg : ∀ x ∈ selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr
      bits maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
      marks maps expanded ctx cut, x ≤ lim.word)
    (hScratch : ∀ x, scratch x → Outside arena (count*(n+1)) x)
    (hInitial : ∀ i < count, μ (arena+i) = value 0 i)
    (hStage : ∀ k < n, ∀ mem,
      (∀ i < count, mem (arena+count*k+i) = value k i) →
      (∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → mem x = μ x) →
      Meets lim P (if k < cut then pFirst else pSecond) (d+1)
        (selectorHighDictionaryPlanRowArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys k (arena+count*k)
          (fiberLimits+n*k) rows (outputLimits+n*k) marks maps expanded ++
          [(ctx : ℤ),(arena+count*(k+1) : ℕ)])
        mem (selectorHighDictionaryPlannedLayerTime n count levels V bits)
        (fun _ out =>
          (∀ i < count, out (arena+count*(k+1)+i) = value (k+1) i) ∧
          ∀ x, Outside (arena+count*(k+1)) count x → ¬ scratch x → out x = mem x)) :
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut) μ
      (selectorHighDictionaryScheduleTime n count levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ k ≤ n, ∀ i < count, out (arena+count*k+i) = value k i) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → out x = μ x) := by
  let tick := selectorHighDictionaryPlannedLayerTime n count levels V bits
  let Inv (k : ℕ) (mem : ℕ → ℤ) :=
    (∀ j ≤ k, ∀ i < count, mem (arena+count*j+i) = value j i) ∧
    ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → mem x = μ x
  have hInit : Inv 0 μ := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro j hj i hi
    have : j = 0 := by omega
    subst j
    simpa only [Nat.mul_zero,Nat.add_zero] using hInitial i hi
  simp only [selectorHighDictionaryScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hArg
  have hn := hArg n (by simp)
  have := hArg count (by simp)
  have := hArg levels (by simp)
  have := hArg blocks (by simp)
  have := hArg offsets (by simp)
  have := hArg powers (by simp)
  have := hArg slot (by simp)
  have := hArg p2 (by simp)
  have := hArg p4 (by simp)
  have := hArg fr (by simp)
  have := hArg bits (by simp)
  have := hArg maskTape (by simp)
  have := hArg labelTape (by simp)
  have := hArg decoded (by simp)
  have := hArg mask (by simp)
  have := hArg digits (by simp)
  have := hArg keys (by simp)
  have := hArg rows (by simp)
  have := hArg marks (by simp)
  have := hArg maps (by simp)
  have := hArg expanded (by simp)
  have := hArg ctx (by simp)
  have := hArg cut (by simp)
  have finishSpan (k : ℕ) (hk : k < n) :
      arena+count*(k+1)+count ≤ arena+count*(n+1) := by
    have h := Nat.mul_le_mul_left count (show k+2 ≤ n+1 by omega)
    rw [show k+2 = k+1+1 by rfl,Nat.mul_add,Nat.mul_one] at h
    omega
  have finishBounds (k : ℕ) (hk : k < n) :
      arena+count*(k+1) ≤ lim.space ∧ arena+count*k ≤ lim.space ∧
      fiberLimits+n*k ≤ lim.space ∧ outputLimits+n*k ≤ lim.space := by
    have h₀ := finishSpan k hk
    have h₁ := Nat.mul_le_mul_left n hk.le
    have h₂ := Nat.mul_le_mul_left count (show k ≤ k+1 by omega)
    exact ⟨by omega,by omega,by omega,by omega⟩
  have step (k : ℕ) (hk : k < n) (mem out : ℕ → ℤ) (hInv : Inv k mem)
      (hData : ∀ i < count, out (arena+count*(k+1)+i) = value (k+1) i)
      (hKeep : ∀ x, Outside (arena+count*(k+1)) count x → ¬ scratch x → out x = mem x) :
      Inv (k+1) out := by
    refine ⟨?_,?_⟩
    · intro j hj i hi
      rcases Nat.eq_or_lt_of_le hj with rfl|hj'
      · exact hData i hi
      · have hMul := Nat.mul_le_mul_left count (show j ≤ k by omega)
        have hStart : arena+count*j+i < arena+count*(k+1) := by
          rw [Nat.mul_add,Nat.mul_one]
          omega
        have hS : ¬ scratch (arena+count*j+i) := by
          intro hS
          have h := hScratch _ hS
          have hBound := finishSpan k hk
          unfold Outside at h
          omega
        exact (hKeep _ (Or.inl hStart) hS).trans (hInv.1 j (by omega) i hi)
    · intro x hOutside hS
      have hBound := finishSpan k hk
      have h' : Outside (arena+count*(k+1)) count x := by
        rcases hOutside with h|h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      exact (hKeep _ h' hS).trans (hInv.2 x hOutside hS)
  apply Meets.of_body he
  unfold selectorHighDictionaryScheduleBody selectorHighDictionaryScheduleArgs
    selectorHighDictionaryScheduleTime
  refine Ends.next (n*(tick+125)+10)
    (Ends.forScratch [27] Inv n (tick+115) hInit ?_ ?_ ?_ (by simp) (by simp) hn ?_) ?_
  · intro k loc mem hk hInv
    obtain ⟨hA,hS,hF,hO⟩ := finishBounds k hk
    have hM : n*k ≤ n*n := Nat.mul_le_mul_left n hk.le
    have hPrev := Nat.mul_le_mul_left count (show k ≤ k+1 by omega)
    have hAInt : (arena : ℤ)+count*((k : ℤ)+1) ≤ lim.word := by
      have hh : ((arena+count*(k+1) : ℕ) : ℤ) ≤ lim.word := (Nat.cast_le.mpr hA).trans hSpace
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one] using hh
    have hProduct : 0 ≤ (count : ℤ)*((k : ℤ)+1) := by positivity
    have hRun := hStage k hk mem (hInv.1 k le_rfl) hInv.2
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time [tick])
    · intro h
      have hlt : k < cut := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using h
      rw [if_pos hlt] at hRun
      refine Ends.callTo hRun ?_ (by light_side [selectorHighDictionaryScheduleStageArgs,
        selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul,Nat.cast_one])
        hDepth (by light_time [tick,selectorHighDictionaryScheduleStageArgs])
      rintro _ out ⟨hData,hKeep⟩
      exact step k hk mem out hInv hData hKeep
    · intro h
      have hge : ¬ k < cut := by simpa [Cond.Holds,Expr.val,Op.eval,frame,setLocal] using h
      rw [if_neg hge] at hRun
      refine Ends.callTo hRun ?_ (by light_side [selectorHighDictionaryScheduleStageArgs,
        selectorHighDictionaryPlanRowArgs,Nat.cast_add,Nat.cast_mul,Nat.cast_one])
        hDepth (by light_time [tick,selectorHighDictionaryScheduleStageArgs])
      rintro _ out ⟨hData,hKeep⟩
      exact step k hk mem out hInv hData hKeep
  · intro loc mem h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time [tick])
  · intro
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left n (show 1+(tick+115)+7 ≤ tick+125 by omega)
    omega
  · light_time [tick]

/-- Precisely the coordinates visited before pass `k`. -/
def selectorHighDictionaryProcessed (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val < k)

theorem selectorHighDictionaryProcessed_succ {n : ℕ} (k : Fin n) :
    selectorHighDictionaryProcessed n (k.val+1) =
      insert k (selectorHighDictionaryProcessed n k.val) := by
  ext i
  simp only [selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (show i.val ≤ k.val by omega) with hEq | hLt
    · exact Or.inl (Fin.ext hEq)
    · exact Or.inr hLt
  · rintro (rfl | h) <;> omega

open Classical in
/-- In the common canonical rank arena inactive mixed indices are zero. -/
noncomputable def selectorHighDictionaryStageValue {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : ℕ) (word : {word // AlignedBaseWithinCaps sites cap word}) : ℤ :=
  if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (selectorHighDictionaryProcessed n k)
      (fun i => selectorHighDictionaryRawRadix (normal i))
      (fun i => selectorHighDictionaryRawRadix_le (normal i))) then
    selectorHighDictionaryCanonicalValue normal raw (selectorHighDictionaryProcessed n k) word.val
  else 0

private theorem dictionaryOrdinaryKey_fiberKey {G : Type*} {n : ℕ}
    {sites : G → Finset (Fin n)} {cap : G → ℕ}
    (word : {word // AlignedBaseWithinCaps sites cap word}) (coord : Fin n) (j : Fin 4) :
    selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word coord) coord j =
      selectorHighDictionaryOrdinaryKey word coord j := by
  apply Subtype.ext
  funext i
  by_cases h : i = coord
  · subst i
    simp [selectorHighDictionaryOrdinaryKey]
  · simp [selectorHighDictionaryOrdinaryKey,Function.update_of_ne h]

open Classical in
/-- The single-layer runtime postcondition is exactly the next mixed
tensor value, with the same canonical fiber address and padding rules. -/
theorem selectorHighDictionaryStageValue_succ {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : Fin n) (word : {word // AlignedBaseWithinCaps sites cap word}) :
    let processed := selectorHighDictionaryProcessed n k.val
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let hr := fun i => selectorHighDictionaryRawRadix_le (normal i)
    selectorHighDictionaryStageValue sites cap normal raw (k.val+1) word =
      if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
      then selectorHighDictionaryLocal (normal k) (word.val k)
        (fun j => selectorHighDictionaryStageValue sites cap normal raw k.val
          (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k j))
      else 0 := by
  intro processed radix hr
  unfold selectorHighDictionaryStageValue at ⊢
  rw [selectorHighDictionaryProcessed_succ k]
  by_cases hWord : word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap
      (insert k processed) radix hr)
  · rw [if_pos hWord,if_pos hWord]
    have hNot : k ∉ processed := by simp [processed,selectorHighDictionaryProcessed]
    rw [← selectorHighDictionaryCanonicalValue_of_reads normal raw processed k hNot word hWord
      (fun w => if w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap processed radix hr)
        then selectorHighDictionaryCanonicalValue normal raw processed w.val else 0)
      (fun _ hw => if_pos hw)]
    simp only [dictionaryOrdinaryKey_fiberKey]
    apply congrArg (selectorHighDictionaryLocal (normal k) (word.val k))
    funext j
    by_cases hv : selectorHighDictionaryOrdinaryKey word k j ∈ Set.range
      (selectorHighDictionaryLayerEmbedding sites cap processed radix hr)
    · rw [if_pos hv]
    · rw [if_neg hv]
  · rw [if_neg hWord,if_neg hWord]

open Classical in
/-- After all coordinates have been visited every capped row carries
the full dictionary contraction. -/
theorem selectorHighDictionaryStageValue_final {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (word : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryStageValue sites cap normal raw n word =
      selectorHighDictionaryCanonicalValue normal raw Finset.univ word.val := by
  have hFull : selectorHighDictionaryProcessed n n = Finset.univ := by
    ext i
    simp [selectorHighDictionaryProcessed,i.isLt]
  unfold selectorHighDictionaryStageValue
  rw [hFull]
  refine if_pos ?_
  rw [selectorHighDictionaryLayerEmbedding_mem_range]
  intro i
  exact False.elim (i.property (Finset.mem_univ _))

open Classical in
/-- With canonical packed input at the start of a coordinate pass, the
planned layer's exact local readout supplies the canonical next stage. -/
theorem selectorHighDictionaryStageValue_from_ranked_reads {G : Type*} {n : ℕ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool) (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (k : Fin n) (src : ℕ) (mem : ℕ → ℤ) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let processed := selectorHighDictionaryProcessed n k.val
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let hr := fun i => selectorHighDictionaryRawRadix_le (normal i)
    (∀ j : Fin count, mem (src+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw k.val (ranking.symm j)) →
    ∀ j : Fin count, let word := ranking.symm j
      (if word ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
        then selectorHighDictionaryLocal (normal k) (word.val k)
          (fun a => mem (src+
            (ranking (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a)).val))
        else 0) =
      selectorHighDictionaryStageValue sites cap normal raw (k.val+1) word := by
  intro count ranking processed radix hr hInput j word
  rw [selectorHighDictionaryStageValue_succ sites cap normal raw k word]
  have hRead (a : Fin 4) : mem (src+
      (ranking (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a)).val) =
      selectorHighDictionaryStageValue sites cap normal raw k.val
        (selectorHighDictionaryOrdinaryKey (selectorHighDictionaryFiberKey word k) k a) := by
    rw [hInput,Equiv.symm_apply_apply]
  simp only [hRead]
  by_cases h : word ∈ Set.range
    (selectorHighDictionaryLayerEmbedding sites cap (insert k processed) radix hr)
  · rw [if_pos h]
  · rw [if_neg h]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorHighDictionaryDigitLimitWithRadices (first second cut active pass digit : ℕ) : ℕ :=
  if digit < pass then 5
  else if digit = pass then active
  else if digit < cut then first else second

abbrev selectorHighDictionaryDigitLimit := selectorHighDictionaryDigitLimitWithRadices 4 3



/-- Materialize one pass row. ABI [destination, width, pass, normal cut,
active digit limit]. The active limit is 1 for fibers and 5 for outputs. -/
def selectorHighDictionaryLimitRowWithRadicesBody (first second : ℕ) : Stmt :=
  .for 5 (v 1)
    (.ite (v 5 <' v 2) (.store (v 0 +' v 5) (k 5))
      (.ite (v 5 =' v 2) (.store (v 0 +' v 5) (v 4))
        (.ite (v 5 <' v 3) (.store (v 0 +' v 5) (k first))
          (.store (v 0 +' v 5) (k second))))) ;;
  .set 0 (k 0)

abbrev selectorHighDictionaryLimitRowBody := selectorHighDictionaryLimitRowWithRadicesBody 4 3

def selectorHighDictionaryLimitRowTime (n : ℕ) := 65*n+25

set_option maxHeartbeats 1400000 in
theorem selectorHighDictionaryLimitRowWithRadices_meets
    {lim : Limits} {P : Program} {d entry dst n pass cut active first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDst : dst+n ≤ lim.space) (hPass : pass < n) (_hCut : cut ≤ n) (_hActive : active ≤ 5)
    (_hFirst : first ≤ 5) (_hSecond : second ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,pass,cut,active] μ (selectorHighDictionaryLimitRowTime n)
      (fun ret out => ret = 0 ∧
        (∀ i < n, out (dst+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active pass i : ℤ)) ∧
        SameOutside μ out dst n) := by
  let f (i : ℕ) := (selectorHighDictionaryDigitLimitWithRadices first second cut active pass i : ℤ)
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitRowWithRadicesBody selectorHighDictionaryLimitRowTime
  refine Ends.next (65*n+12)
    (Ends.forScratch [] (fun i mem => mem = wrote μ dst f i) n 55
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro i loc mem hi hm
    subst mem
    refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro hOn
      have hLt : i < pass := by simpa [Cond.Holds,Expr.val,frame] using hOn
      have hf : f i = 5 := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hLt]
      refine Ends.storeTo (dst+i) 5 ?_ (by light_side) (by light_time)
      rw [← hf]
      exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
    · intro hOff
      have hGe : ¬ i < pass := by simpa [Cond.Holds,Expr.val,frame] using hOff
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro hOn
        have hEq : i = pass := by simpa [Cond.Holds,Expr.val,frame] using hOn
        have hf : f i = (active : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hEq]
        refine Ends.storeTo (dst+i) (active : ℤ) ?_ (by light_side) (by light_time)
        rw [← hf]
        exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
      · intro hOff'
        have hNe : i ≠ pass := by simpa [Cond.Holds,Expr.val,frame] using hOff'
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro hOn
          have hLt : i < cut := by simpa [Cond.Holds,Expr.val,frame] using hOn
          have hf : f i = (first : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hGe,hNe,hLt]
          refine Ends.storeTo (dst+i) (first : ℤ) ?_ (by light_side) (by light_time)
          rw [← hf]
          exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
        · intro hOff''
          have hGe' : ¬ i < cut := by simpa [Cond.Holds,Expr.val,frame] using hOff''
          have hf : f i = (second : ℤ) := by simp [f,selectorHighDictionaryDigitLimitWithRadices,hGe,hNe,hGe']
          refine Ends.storeTo (dst+i) (second : ℤ) ?_ (by light_side) (by light_time)
          rw [← hf]
          exact wrote_succ (μ := μ) (dst := dst) (f := f) (j := i)
  · intro loc mem h
    subst mem
    exact Ends.setTo 0
      ⟨rfl,fun _ hi => wrote_done (μ := μ) (dst := dst) (f := f) hi,
        sameOutside_wrote (μ := μ) (dst := dst) (f := f) le_rfl⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Build all pass rows in row-major order. ABI [base, width, cut, active limit]. -/
def selectorHighDictionaryLimitSlabBody (pRow : ℕ) : Stmt :=
  .for 4 (v 1)
    (.call pRow [v 0 +' v 1 *' v 4,v 1,v 4,v 2,v 3] 5) ;;
  .set 0 (k 0)

def selectorHighDictionaryLimitSlabTime (n : ℕ) :=
  n*(selectorHighDictionaryLimitRowTime n+55)+25

set_option maxHeartbeats 1300000 in
theorem selectorHighDictionaryLimitSlabWithRadices_meets
    {lim : Limits} {P : Program} {d entry pRow dst n cut active first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDepth : d < lim.depth)
    (hDst : dst+n*n ≤ lim.space) (hCut : cut ≤ n) (hActive : active ≤ 5)
    (hFirst : first ≤ 5) (hSecond : second ≤ 5)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [dst,n,cut,active] μ (selectorHighDictionaryLimitSlabTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (dst+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active j i : ℤ)) ∧
        SameOutside μ out dst (n*n)) := by
  let inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ k < j, ∀ i < n, mem (dst+n*k+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut active k i : ℤ)) ∧
    SameOutside μ mem dst (n*n)
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  have hN : (n : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitSlabBody selectorHighDictionaryLimitSlabTime
  refine Ends.next (n*(selectorHighDictionaryLimitRowTime n+55)+12)
    (Ends.forScratch [5] inv n (selectorHighDictionaryLimitRowTime n+45)
      ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hN ?_) ?_
  · intro j loc mem hj hInv
    have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    refine Ends.callTo
      (selectorHighDictionaryLimitRowWithRadices_meets (d := d+1) (dst := dst+n*j) hRow
        (by omega) hj hCut hActive hFirst hSecond hSpace hFive)
      ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨_,hNew,hFrame⟩
    refine ⟨?_,fun z hz => (hFrame z (by unfold Outside at *; omega)).trans (hInv.2 z hz)⟩
    intro k hk i hi
    by_cases hEq : k = j
    · subst k
      exact hNew i hi
    · have hPrev := Nat.mul_le_mul_left n (show k+1 ≤ j by omega)
      rw [Nat.mul_succ] at hPrev
      exact (hFrame _ (Or.inl (by omega))).trans (hInv.1 k (by omega) i hi)
  · intro _ _ h
    exact Ends.setTo 0 ⟨rfl,h.1,h.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time


/-- Initialize both tables expected by the high dictionary schedule.
ABI [fiber limits, output limits, width, normal cut]. -/
def selectorHighDictionaryLimitTablesBody (pSlab : ℕ) : Stmt :=
  .call pSlab [v 0,v 2,v 3,k 1] 4 ;;
  .call pSlab [v 1,v 2,v 3,k 5] 0

def selectorHighDictionaryLimitTablesTime (n : ℕ) :=
  2*selectorHighDictionaryLimitSlabTime n+65

theorem selectorHighDictionaryLimitTablesWithRadices_meets
    {lim : Limits} {P : Program} {d entry pSlab pRow fibers outputs n cut first second : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitTablesBody pSlab))
    (hSlab : P[pSlab]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody first second))
    (hDepth : d+1 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hFirst : first ≤ 5) (hSecond : second ≤ 5)
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut] μ (selectorHighDictionaryLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryDigitLimitWithRadices first second cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) := by
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  apply Meets.of_body he
  unfold selectorHighDictionaryLimitTablesBody selectorHighDictionaryLimitTablesTime
  refine Ends.callToThen
    (selectorHighDictionaryLimitSlabWithRadices_meets (d := d+1) (dst := fibers) hSlab hRow hDepth
      hFibers hCut (by decide : 1 ≤ 5) hFirst hSecond hSpace hFive)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨_,hF,hFrameF⟩
  refine Ends.callTo
    (selectorHighDictionaryLimitSlabWithRadices_meets (d := d+1) (dst := outputs) hSlab hRow hDepth
      hOutputs hCut (by decide : 5 ≤ 5) hFirst hSecond hSpace hFive)
    ?_ (by light_side) (by omega) (by light_time)
  rintro outRet out ⟨hRet,hO,hFrameO⟩
  refine ⟨hRet,?_,hO,fun z hz => (hFrameO z hz.2).trans (hFrameF z hz.1)⟩
  intro j hj i hi
  have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
  rw [Nat.mul_succ] at hEnd
  exact (hFrameO _ (by unfold Apart Outside at *; omega)).trans (hF j hj i hi)

theorem selectorHighDictionaryLimitTables_meets
    {lim : Limits} {P : Program} {d entry pSlab pRow fibers outputs n cut : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryLimitTablesBody pSlab))
    (hSlab : P[pSlab]? = some (selectorHighDictionaryLimitSlabBody pRow))
    (hRow : P[pRow]? = some selectorHighDictionaryLimitRowBody)
    (hDepth : d+1 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut] μ (selectorHighDictionaryLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryDigitLimit cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryDigitLimit cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) :=
  selectorHighDictionaryLimitTablesWithRadices_meets he hSlab hRow hDepth hFibers hOutputs hApart
    (by decide : 4 ≤ 5) (by decide : 3 ≤ 5) hCut hSpace hFive


/-- Whether this digit belongs to the normal side of the phase. -/
def selectorHighDictionaryLimitNormal (firstNormal : Bool) (cut digit : ℕ) : Bool :=
  if digit < cut then firstNormal else !firstNormal

def selectorHighDictionaryOrientedDigitLimit (firstNormal : Bool) (cut active pass digit : ℕ) : ℕ :=
  if digit < pass then 5
  else if digit = pass then active
  else if selectorHighDictionaryLimitNormal firstNormal cut digit then 4 else 3

theorem selectorHighDictionaryOrientedDigitLimit_eq_radices (firstNormal : Bool)
    (cut active pass digit : ℕ) :
    selectorHighDictionaryOrientedDigitLimit firstNormal cut active pass digit =
      selectorHighDictionaryDigitLimitWithRadices (if firstNormal then 4 else 3)
        (if firstNormal then 3 else 4) cut active pass digit := by
  cases firstNormal <;> by_cases h : digit < cut <;>
    simp [selectorHighDictionaryOrientedDigitLimit,selectorHighDictionaryDigitLimitWithRadices,
      selectorHighDictionaryLimitNormal,h]

/-- Select one of the two statically linked table initializers. Each uses
the same slab controller and its two-radix row writer. The last argument
is the runtime orientation bit, with 1 selecting normal-first. -/
def selectorHighDictionaryOrientedLimitTablesBody (pNormal pOpposite : ℕ) : Stmt :=
  .ite (v 4 =' k 1) (.call pNormal [v 0,v 1,v 2,v 3] 0)
    (.call pOpposite [v 0,v 1,v 2,v 3] 0)

def selectorHighDictionaryOrientedLimitTablesTime (n : ℕ) :=
  selectorHighDictionaryLimitTablesTime n+30

theorem selectorHighDictionaryOrientedLimitTables_meets
    {lim : Limits} {P : Program}
    {d entry pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow fibers outputs n cut : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hDepth : d+2 < lim.depth)
    (hFibers : fibers+n*n ≤ lim.space) (hOutputs : outputs+n*n ≤ lim.space)
    (hApart : Apart fibers (n*n) outputs (n*n))
    (hCut : cut ≤ n) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFive : 5 ≤ lim.word) :
    Meets lim P entry d [fibers,outputs,n,cut,firstNormal.toNat] μ
      (selectorHighDictionaryOrientedLimitTablesTime n)
      (fun ret out => ret = 0 ∧
        (∀ j < n, ∀ i < n, out (fibers+n*j+i) = (selectorHighDictionaryOrientedDigitLimit firstNormal cut 1 j i : ℤ)) ∧
        (∀ j < n, ∀ i < n, out (outputs+n*j+i) = (selectorHighDictionaryOrientedDigitLimit firstNormal cut 5 j i : ℤ)) ∧
        SameOutside2 μ out fibers (n*n) outputs (n*n)) := by
  have hNN : n ≤ n*n := by cases n <;> simp [Nat.succ_mul]
  apply Meets.of_body he
  unfold selectorHighDictionaryOrientedLimitTablesBody selectorHighDictionaryOrientedLimitTablesTime
  have hBit : (firstNormal.toNat : ℤ) ≤ lim.word := by cases firstNormal <;> simp <;> omega
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hFirst : firstNormal = true := by
      cases firstNormal <;> simp [Cond.Holds,Expr.val,frame] at h ⊢
    subst firstNormal
    refine Ends.callTo (selectorHighDictionaryLimitTables_meets (d := d+1) hNormal hNormalSlab
      hNormalRow hDepth hFibers hOutputs hApart hCut hSpace hFive)
      ?_ (by light_side) (by omega) (by light_time)
    rintro ret out ⟨hRet,hFiber,hOutput,hKeep⟩
    exact ⟨hRet,by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hFiber,
      by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hOutput,hKeep⟩
  · intro h
    have hFirst : firstNormal = false := by
      cases firstNormal <;> simp [Cond.Holds,Expr.val,frame] at h ⊢
    subst firstNormal
    refine Ends.callTo (selectorHighDictionaryLimitTablesWithRadices_meets (d := d+1)
      hOpposite hOppositeSlab hOppositeRow hDepth hFibers hOutputs hApart
      (by decide : 3 ≤ 5) (by decide : 4 ≤ 5) hCut hSpace hFive)
      ?_ (by light_side) (by omega) (by light_time)
    rintro ret out ⟨hRet,hFiber,hOutput,hKeep⟩
    exact ⟨hRet,by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hFiber,
      by simpa [selectorHighDictionaryOrientedDigitLimit_eq_radices] using hOutput,hKeep⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open scoped BigOperators

/-- The two halves of the canonical suffix have opposite orientations. -/
def selectorHighDictionaryHalfNormal (L : ℕ) (firstNormal : Bool) (i : Fin (L+L)) : Bool :=
  selectorHighDictionaryLimitNormal firstNormal L i.val

@[simp] theorem selectorHighDictionaryHalfNormal_inl {L : ℕ} (firstNormal : Bool) (i : Fin L) :
    selectorHighDictionaryHalfNormal L firstNormal (finSumFinEquiv (.inl i)) = firstNormal := by
  simp [selectorHighDictionaryHalfNormal,selectorHighDictionaryLimitNormal,i.isLt]

@[simp] theorem selectorHighDictionaryHalfNormal_inr {L : ℕ} (firstNormal : Bool) (i : Fin L) :
    selectorHighDictionaryHalfNormal L firstNormal (finSumFinEquiv (.inr i)) = !firstNormal := by
  simp [selectorHighDictionaryHalfNormal,selectorHighDictionaryLimitNormal]

abbrev SelectorHighDictionaryHalfWords (L : ℕ) (firstNormal : Bool) :=
  (Fin L → Fin (selectorHighDictionaryRawRadix firstNormal)) ×
    (Fin L → Fin (selectorHighDictionaryRawRadix (!firstNormal)))

/-- Reindex the dependent raw word into the two homogeneous half-words. -/
def selectorHighDictionaryHalfWordEquiv (L : ℕ) (firstNormal : Bool) :
    (∀ i : Fin (L+L), Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L firstNormal i))) ≃ SelectorHighDictionaryHalfWords L firstNormal := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  exact ((Equiv.piCongrLeft R e).symm.trans
    (Equiv.sumPiEquivProdPi (fun i => R (e i)))).trans
    (Equiv.prodCongr
      (Equiv.piCongrRight (fun i => finCongr (congrArg selectorHighDictionaryRawRadix
        (selectorHighDictionaryHalfNormal_inl firstNormal i))))
      (Equiv.piCongrRight (fun i => finCongr (congrArg selectorHighDictionaryRawRadix
        (selectorHighDictionaryHalfNormal_inr firstNormal i)))))

private theorem selectorHighDictionaryRawWeight_cast (b c : Bool) (h : b = c)
    (label : Option (Bool × Bool)) (a : Fin (selectorHighDictionaryRawRadix b)) :
    selectorHighDictionaryRawWeight b label a =
      selectorHighDictionaryRawWeight c label (a.cast (congrArg selectorHighDictionaryRawRadix h)) := by
  subst c
  rfl

theorem selectorHighDictionaryCanonicalValue_halves {L : ℕ} (firstNormal : Bool)
    (operand : SelectorHighDictionaryHalfWords L firstNormal → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L firstNormal)
        (operand ∘ selectorHighDictionaryHalfWordEquiv L firstNormal) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) =
      ∑ a, operand a *
        ((∏ i, selectorHighDictionaryRawWeight firstNormal (leaf (.inl i)) (a.1 i)) *
          ∏ i, selectorHighDictionaryRawWeight (!firstNormal) (leaf (.inr i)) (a.2 i)) := by
  classical
  unfold selectorHighDictionaryCanonicalValue
  rw [selectorHighDictionaryMixed_univ]
  apply Fintype.sum_equiv (selectorHighDictionaryHalfWordEquiv L firstNormal)
  intro w
  rw [Fin.prod_univ_add]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [← finSumFinEquiv_apply_left,Function.comp_apply,Equiv.symm_apply_apply]
    exact selectorHighDictionaryRawWeight_cast _ _ (selectorHighDictionaryHalfNormal_inl firstNormal i)
      (leaf (.inl i)) _
  · apply Finset.prod_congr rfl
    intro i _
    rw [← finSumFinEquiv_apply_right,Function.comp_apply,Equiv.symm_apply_apply]
    exact selectorHighDictionaryRawWeight_cast _ _ (selectorHighDictionaryHalfNormal_inr firstNormal i)
      (leaf (.inr i)) _

theorem selectorHighDictionaryCanonicalValue_left {L : ℕ}
    (operand : WalshOperandWords L → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L true)
        (operand ∘ selectorHighDictionaryHalfWordEquiv L true) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) = highWalshLeftDictionary operand leaf := by
  exact (selectorHighDictionaryCanonicalValue_halves true (show SelectorHighDictionaryHalfWords L true → ℤ from operand) leaf).trans rfl

theorem selectorHighDictionaryCanonicalValue_right {L : ℕ}
    (operand : WalshOperandWords L → ℤ) (leaf : WalshSuffixLeaf L) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L false)
        ((operand ∘ Prod.swap) ∘ selectorHighDictionaryHalfWordEquiv L false) Finset.univ
        (leaf ∘ finSumFinEquiv.symm) = highWalshRightDictionary operand leaf := by
  refine (selectorHighDictionaryCanonicalValue_halves false
    (show SelectorHighDictionaryHalfWords L false → ℤ from operand ∘ Prod.swap) leaf).trans ?_
  unfold highWalshRightDictionary
  apply Fintype.sum_equiv (Equiv.prodComm _ _)
  intro a
  rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- Emit the two halves of a raw word in canonical ambient order. The
first and second radices are explicit to share the same code across
left and right. ABI [half length, first rank, second rank, first places,
second places, first radix, second radix, protected end, binary powers,
division bits, destination]. -/
def selectorHighDictionaryRawRowBody (pDecode : ℕ) : Stmt :=
  .call pDecode [v 0,v 1,v 3,v 5,v 7,v 8,v 9,v 10] 11 ;;
  .call pDecode [v 0,v 2,v 4,v 6,v 7,v 8,v 9,v 10 +' v 0] 0

def selectorHighDictionaryRawRowTime (L V bits : ℕ) :=
  2*selectorHighOwnerCatalogDecodeTime L (selectorHighOwnerCatalogDigitBudget V bits)+70

set_option maxHeartbeats 1500000 in
theorem selectorHighDictionaryRawRow_meets
    {lim : Limits} {P : Program}
    {d entry pDecode pDigit pDiv pMod pQuot L a b placesA placesB radixA radixB fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+3 < lim.depth)
    (hPlacesA : ∀ i < L, Emod.Pre lim (radixA^i) V fr)
    (hPlacesB : ∀ i < L, Emod.Pre lim (radixB^i) V fr)
    (hRadixA : Emod.Pre lim radixA V fr) (hRadixB : Emod.Pre lim radixB V fr)
    (hRankA : a ≤ V) (hRankB : b ≤ V) (hBitsA : a < 2^bits) (hBitsB : b < 2^bits)
    (hPlaceWordA : ∀ i < L, ((radixA^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlaceWordB : ∀ i < L, ((radixB^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWordA : (radixA : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWordB : (radixB : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlacesFitA : placesA+L ≤ fr) (hPlacesFitB : placesB+L ≤ fr) (hDst : dst+(L+L) ≤ fr)
    (hSepPowers : Apart dst (L+L) powers bits)
    (hSepPlacesA : Apart dst (L+L) placesA L)
    (hSepPlacesB : Apart dst (L+L) placesB L)
    (hReadA : ∀ i < L, μ (placesA+i) = ((radixA^i : ℕ) : ℤ))
    (hReadB : ∀ i < L, μ (placesB+i) = ((radixB^i : ℕ) : ℤ)) :
    Meets lim P entry d [L,a,b,placesA,placesB,radixA,radixB,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowTime L V bits)
      (fun _ out =>
        (∀ i < L, out (dst+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
        (∀ i < L, out (dst+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst (L+L) z → out z = μ z) := by
  have hSpace := hRadixA.space
  have hFr := hRadixA.free
  have hVA := hRadixA.word
  have hVB := hRadixB.word
  have hVB' : (V : ℤ) ≤ lim.word := by omega
  have hBitsW : (bits : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowBody selectorHighDictionaryRawRowTime
  refine Ends.callToThen
    (selectorHighOwnerCatalogDecode_meets (d := d+1) (dst := dst) hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesA hRadixA hRankA hBitsA hPlaceWordA hRadixWordA hPow hRegion
      hPlacesFitA (by omega) (by unfold Apart at *; omega) (by unfold Apart at *; omega) hReadA)
    ?_ (by light_side) (by omega) (by light_time)
  rintro ret mid ⟨hLeft,hFrameL⟩
  have hPow' : Seg mid powers (powList 2 bits) := by
    apply hPow.congr
    intro j hj
    rw [length_powList] at hj
    exact hFrameL _ (by omega) (by unfold Apart Outside at *; omega)
  have hReadB' (i : ℕ) (hi : i < L) : mid (placesB+i) = ((radixB^i : ℕ) : ℤ) :=
    (hFrameL _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadB i hi)
  refine Ends.callTo
    (selectorHighOwnerCatalogDecode_meets (d := d+1) (dst := dst+L) hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesB hRadixB hRankB hBitsB hPlaceWordB hRadixWordB hPow' hRegion
      hPlacesFitB (by omega) (by unfold Apart at *; omega) (by unfold Apart at *; omega) hReadB')
    ?_ (by light_side [Nat.cast_add]) (by omega) (by light_time)
  rintro done out ⟨hRight,hFrameR⟩
  exact ⟨fun i hi => (hFrameR _ (by omega) (Or.inl (by omega))).trans (hLeft i hi),
    hRight,fun z hz hs => (hFrameR z hz (by unfold Outside at *; omega)).trans
      (hFrameL z hz (by unfold Outside at *; omega))⟩

/-- Materialize all second ranks for a fixed first rank. The ABI is
the raw-row ABI with the second rank replaced by its count. -/
def selectorHighDictionaryRawRowsInnerBody (pRow : ℕ) : Stmt :=
  .for 11 (v 2)
    (.call pRow [v 0,v 1,v 11,v 3,v 4,v 5,v 6,v 7,v 8,v 9,
      v 10 +' (v 0 +' v 0) *' v 11] 12) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawRowsInnerTime (rightCount rowFuel : ℕ) :=
  rightCount*(rowFuel+65)+25

set_option maxHeartbeats 1800000 in
theorem selectorHighDictionaryRawRowsInner_meets
    {lim : Limits} {P : Program}
    {d entry pRow L a rightCount placesA placesB radixA radixB fr powers bits dst rowFuel : ℕ}
    {μ : ℕ → ℤ} (inv : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+(L+L)*rightCount ≤ fr)
    (hStride : ((L+L : ℕ) : ℤ) ≤ lim.word) (hCount : (rightCount : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [a,placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word)
    (hInit : inv μ)
    (hRow : ∀ j < rightCount, ∀ mem, inv mem →
      Meets lim P pRow (d+1)
        [L,a,j,placesA,placesB,radixA,radixB,fr,powers,bits,((dst+(L+L)*j : ℕ) : ℤ)] mem rowFuel
        (fun _ out => inv out ∧
          (∀ i < L, out (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
          (∀ i < L, out (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
          ∀ z < fr, Outside (dst+(L+L)*j) (L+L) z → out z = mem z)) :
    Meets lim P entry d [L,a,rightCount,placesA,placesB,radixA,radixB,fr,powers,bits,dst]
      μ (selectorHighDictionaryRawRowsInnerTime rightCount rowFuel)
      (fun ret out => ret = 0 ∧ inv out ∧
        (∀ j < rightCount, ∀ i < L, out (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
          out (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*rightCount) z → out z = μ z) := by
  let state (seen : ℕ) (mem : ℕ → ℤ) := inv mem ∧
    (∀ j < seen, ∀ i < L, mem (dst+(L+L)*j+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
      mem (dst+(L+L)*j+L+i) = ((j/radixB^i%radixB : ℕ) : ℤ)) ∧
    ∀ z < fr, Outside dst ((L+L)*rightCount) z → mem z = μ z
  have hA := hArgs a (by simp)
  have hPA := hArgs placesA (by simp)
  have hPB := hArgs placesB (by simp)
  have hRA := hArgs radixA (by simp)
  have hRB := hArgs radixB (by simp)
  have hPW := hArgs powers (by simp)
  have hBW := hArgs bits (by simp)
  clear hArgs
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowsInnerBody selectorHighDictionaryRawRowsInnerTime
  refine Ends.next (rightCount*(rowFuel+65)+12)
    (Ends.forScratch [12] state rightCount (rowFuel+55) ⟨hInit,by simp,fun _ _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hs
    have hEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    have hProd : (((L+L)*j : ℕ) : ℤ) ≤ lim.word := by omega
    have hProdZ : ((L : ℤ)+L)*j ≤ lim.word := by exact_mod_cast hProd
    have hTotalW : (dst : ℤ)+((L : ℤ)+L)*j ≤ lim.word := by
      exact_mod_cast (show ((dst+(L+L)*j : ℕ) : ℤ) ≤ lim.word by omega)
    have hProdNonneg : 0 ≤ ((L : ℤ)+L)*j := by positivity
    refine Ends.callTo (hRow j hj mem hs.1) ?_
      (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨hNext,hA',hB',hFrame⟩
    refine ⟨hNext,?_,fun z hz ho =>
      (hFrame z hz (by unfold Outside at *; omega)).trans (hs.2.2 z hz ho)⟩
    intro r hr i hi
    by_cases heq : r = j
    · subst r
      exact ⟨hA' i hi,hB' i hi⟩
    · have hBefore : r < j := by omega
      have hEarlier := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hBefore)
      rw [Nat.mul_succ] at hEarlier
      exact ⟨(hFrame _ (by omega) (Or.inl (by omega))).trans (hs.2.1 r hBefore i hi).1,
        (hFrame _ (by omega) (Or.inl (by omega))).trans (hs.2.1 r hBefore i hi).2⟩
  · intro _ _ hh
    exact Ends.setTo 0 ⟨rfl,hh.1,hh.2.1,hh.2.2⟩ (by light_side) (by light_time)
  · intros
    light_side
  · light_time
  · light_time

/-- Enumerate the left and right rank domains with right rank varying
fastest. Every pair writes one row of exactly twice the half length. -/
def selectorHighDictionaryRawRowsBody (pInner : ℕ) : Stmt :=
  .for 11 (v 1)
    (.call pInner [v 0,v 11,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,
      v 10 +' ((v 0 +' v 0) *' v 2) *' v 11] 12) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawRowsTime (leftCount rightCount rowFuel : ℕ) :=
  leftCount*(selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+65)+25

set_option maxHeartbeats 1900000 in
theorem selectorHighDictionaryRawRows_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow L leftCount rightCount placesA placesB radixA radixB fr powers bits dst rowFuel : ℕ}
    {μ : ℕ → ℤ} (inv : (ℕ → ℤ) → Prop)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFr : fr ≤ lim.space) (hDst : dst+(L+L)*(leftCount*rightCount) ≤ fr)
    (hStride : ((L+L : ℕ) : ℤ) ≤ lim.word)
    (hInnerStride : (((L+L)*rightCount : ℕ) : ℤ) ≤ lim.word)
    (hLeft : (leftCount : ℤ) ≤ lim.word) (hRight : (rightCount : ℤ) ≤ lim.word)
    (hArgs : ∀ x ∈ [placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word)
    (hInit : inv μ)
    (hRow : ∀ a < leftCount, ∀ b < rightCount, ∀ mem, inv mem →
      let row := dst+(L+L)*(a*rightCount+b)
      Meets lim P pRow (d+2)
        [L,a,b,placesA,placesB,radixA,radixB,fr,powers,bits,row] mem rowFuel
        (fun _ out => inv out ∧
          (∀ i < L, out (row+i) = ((a/radixA^i%radixA : ℕ) : ℤ)) ∧
          (∀ i < L, out (row+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
          ∀ z < fr, Outside row (L+L) z → out z = mem z)) :
    Meets lim P entry d [L,leftCount,rightCount,placesA,placesB,radixA,radixB,fr,powers,bits,dst]
      μ (selectorHighDictionaryRawRowsTime leftCount rightCount rowFuel)
      (fun ret out => ret = 0 ∧ inv out ∧
        (∀ a < leftCount, ∀ b < rightCount, ∀ i < L,
          out (dst+(L+L)*(a*rightCount+b)+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
          out (dst+(L+L)*(a*rightCount+b)+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*(leftCount*rightCount)) z → out z = μ z) := by
  let width := L+L
  let stride := width*rightCount
  let state (seen : ℕ) (mem : ℕ → ℤ) := inv mem ∧
    (∀ a < seen, ∀ b < rightCount, ∀ i < L,
      mem (dst+stride*a+width*b+i) = ((a/radixA^i%radixA : ℕ) : ℤ) ∧
      mem (dst+stride*a+width*b+L+i) = ((b/radixB^i%radixB : ℕ) : ℤ)) ∧
    ∀ z < fr, Outside dst (stride*leftCount) z → mem z = μ z
  have hLayout : dst+stride*leftCount ≤ fr := by
    simpa [stride,width,Nat.mul_assoc,Nat.mul_comm rightCount leftCount] using hDst
  have hPA := hArgs placesA (by simp)
  have hPB := hArgs placesB (by simp)
  have hRA := hArgs radixA (by simp)
  have hRB := hArgs radixB (by simp)
  have hPW := hArgs powers (by simp)
  have hBW := hArgs bits (by simp)
  apply Meets.of_body he
  unfold selectorHighDictionaryRawRowsBody selectorHighDictionaryRawRowsTime
  refine Ends.next (leftCount*(selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+65)+12)
    (Ends.forScratch [12] state leftCount (selectorHighDictionaryRawRowsInnerTime rightCount rowFuel+55)
      ⟨hInit,by simp,fun _ _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hLeft ?_) ?_
  · intro a loc mem ha hs
    let base := dst+stride*a
    have hEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt ha)
    rw [Nat.mul_succ] at hEnd
    have hBase : base+stride ≤ fr := by unfold base; omega
    have hA : (a : ℤ) ≤ lim.word := by omega
    have hInnerArgs : ∀ x ∈ [a,placesA,placesB,radixA,radixB,fr,powers,bits], (x : ℤ) ≤ lim.word := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hAddress (b : ℕ) : dst+(L+L)*(a*rightCount+b) = base+(L+L)*b := by
      unfold base stride width
      ring
    have hGo (b : ℕ) (hb : b < rightCount) (mem : ℕ → ℤ) (hm : inv mem) :=
      hRow a ha b hb mem hm
    simp only [hAddress] at hGo
    have hStrideNat : (stride : ℤ) ≤ lim.word := hInnerStride
    have hStrideZ : ((L : ℤ)+L)*rightCount ≤ lim.word := by exact_mod_cast hInnerStride
    have hStrideNN : 0 ≤ ((L : ℤ)+L)*rightCount := by positivity
    have hMul : ((stride*a : ℕ) : ℤ) ≤ lim.word := by omega
    have hMulZ : (((L : ℤ)+L)*rightCount)*a ≤ lim.word := by exact_mod_cast hMul
    have hTotalW : (dst : ℤ)+(((L : ℤ)+L)*rightCount)*a ≤ lim.word := by
      exact_mod_cast (show ((base : ℕ) : ℤ) ≤ lim.word by omega)
    have hMulNN : 0 ≤ (((L : ℤ)+L)*rightCount)*a := by positivity
    refine Ends.callTo
      (selectorHighDictionaryRawRowsInner_meets (d := d+1) (dst := base) inv hInner
        (by omega) hSpace hFr hBase hStride hRight hInnerArgs hs.1 hGo)
      ?_ (by light_side [base,stride,width,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro ret out ⟨_,hNext,hValues,hFrame⟩
    refine ⟨hNext,?_,fun z hz ho =>
      (hFrame z hz (by change Outside base stride z; unfold Outside at *; dsimp [base]; omega)).trans (hs.2.2 z hz ho)⟩
    intro r hr b hb i hi
    by_cases heq : r = a
    · subst r
      exact hValues b hb i hi
    · have hp : r < a := by omega
      have hrEnd := Nat.mul_le_mul_left stride (Nat.succ_le_of_lt hp)
      rw [Nat.mul_succ] at hrEnd
      have hbEnd := Nat.mul_le_mul_left width (Nat.succ_le_of_lt hb)
      rw [Nat.mul_succ] at hbEnd
      change width*b+width ≤ stride at hbEnd
      have hKeep (offset : ℕ) (ho : offset < width) :
          out (dst+stride*r+width*b+offset) = mem (dst+stride*r+width*b+offset) :=
        hFrame _ (by omega) (Or.inl (by unfold base; omega))
      refine ⟨(hKeep i (by unfold width; omega)).trans (hs.2.1 r hp b hb i hi).1,?_⟩
      simpa only [Nat.add_assoc] using
        (hKeep (L+i) (by unfold width; omega)).trans (by simpa only [Nat.add_assoc] using (hs.2.1 r hp b hb i hi).2)
  · intro _ _ hh
    refine Ends.setTo 0 ⟨rfl,hh.1,?_,?_⟩ (by light_side) (by light_time)
    · intro a ha b hb i hi
      have hEq : dst+(L+L)*(a*rightCount+b) = dst+stride*a+width*b := by
        unfold stride width
        ring
      rw [hEq]
      exact hh.2.1 a ha b hb i hi
    · simpa [stride,width,Nat.mul_assoc,Nat.mul_comm rightCount leftCount] using hh.2.2
  · intros
    light_side
  · light_time
  · light_time

theorem selectorHighDictionaryRawCount_eq (L : ℕ) (firstNormal : Bool) :
    selectorHighDictionaryRawRadix firstNormal^L *
      selectorHighDictionaryRawRadix (!firstNormal)^L = 12^L := by
  rw [← mul_pow]
  cases firstNormal <;> rfl

/-- Row-major order of the two half ranks, transported to the dependent
canonical raw alphabet. Every legitimate raw word occurs once. -/
def selectorHighDictionaryRawOrder (L : ℕ) (firstNormal : Bool) :
    Fin (12^L) ≃ (∀ i : Fin (L+L), Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L firstNormal i))) :=
  (finCongr (selectorHighDictionaryRawCount_eq L firstNormal).symm).trans
    (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finFunctionFinEquiv.symm finFunctionFinEquiv.symm).trans
        (selectorHighDictionaryHalfWordEquiv L firstNormal).symm))

theorem rawHalfWord_first_val {L : ℕ} (firstNormal : Bool)
    (w : SelectorHighDictionaryHalfWords L firstNormal) (i : Fin L) :
    (((selectorHighDictionaryHalfWordEquiv L firstNormal).symm w) (finSumFinEquiv (.inl i))).val =
      (w.1 i).val := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  change ((Equiv.piCongrLeft R e _ (e (.inl i))).val) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

theorem rawHalfWord_second_val {L : ℕ} (firstNormal : Bool)
    (w : SelectorHighDictionaryHalfWords L firstNormal) (i : Fin L) :
    (((selectorHighDictionaryHalfWordEquiv L firstNormal).symm w) (finSumFinEquiv (.inr i))).val =
      (w.2 i).val := by
  let R (i : Fin (L+L)) := Fin (selectorHighDictionaryRawRadix
    (selectorHighDictionaryHalfNormal L firstNormal i))
  let e : Fin L ⊕ Fin L ≃ Fin (L+L) := finSumFinEquiv
  change ((Equiv.piCongrLeft R e _ (e (.inr i))).val) = _
  rw [Equiv.piCongrLeft_apply_apply]
  rfl

/-- The two physical row slices agree exactly with the canonical mixed
radix digits, using the orientation-dependent right rank count. -/
theorem selectorHighDictionaryRawOrder_digit {L : ℕ} (firstNormal : Bool)
    (row : Fin (12^L)) (i : Fin L) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    ((selectorHighDictionaryRawOrder L firstNormal row (finSumFinEquiv (.inl i))).val =
      (row.val/rb^L)/ra^i.val%ra) ∧
    ((selectorHighDictionaryRawOrder L firstNormal row (finSumFinEquiv (.inr i))).val =
      (row.val%rb^L)/rb^i.val%rb) := by
  dsimp only
  unfold selectorHighDictionaryRawOrder
  simp only [Equiv.trans_apply,Equiv.prodCongr_apply,finProdFinEquiv_symm_apply]
  rw [rawHalfWord_first_val,rawHalfWord_second_val]
  exact ⟨rfl,rfl⟩

/-- Concrete raw-word bank producer for either orientation. Its nested
loop visits exactly 12^L pairs and emits the rank-map prepass's digit ABI. -/
theorem selectorHighDictionaryRawRowsConcrete_meets
    {lim : Limits} {P : Program}
    {d entry pInner pRow pDecode pDigit pDiv pMod pQuot L placesA placesB fr powers bits dst V : ℕ}
    {μ : ℕ → ℤ} (firstNormal : Bool)
    (he : P[entry]? = some (selectorHighDictionaryRawRowsBody pInner))
    (hInner : P[pInner]? = some (selectorHighDictionaryRawRowsInnerBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryRawRowBody pDecode))
    (hDecode : P[pDecode]? = some (selectorHighOwnerCatalogDecodeBody pDigit))
    (hDigit : P[pDigit]? = some (selectorHighOwnerCatalogDigitBody pDiv))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+5 < lim.depth) :
    let ra := selectorHighDictionaryRawRadix firstNormal
    let rb := selectorHighDictionaryRawRadix (!firstNormal)
    let A := ra^L
    let B := rb^L
    (∀ i < L, Emod.Pre lim (ra^i) V fr) →
    (∀ i < L, Emod.Pre lim (rb^i) V fr) →
    Emod.Pre lim ra V fr → Emod.Pre lim rb V fr →
    12^L ≤ V+1 → 12^L ≤ 2^bits →
    (∀ i < L, ((ra^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (∀ i < L, ((rb^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word) →
    (ra : ℤ)*(2 : ℤ)^bits ≤ lim.word → (rb : ℤ)*(2 : ℤ)^bits ≤ lim.word →
    Seg μ powers (powList 2 bits) → powers+bits ≤ fr →
    placesA+L ≤ fr → placesB+L ≤ fr → dst+(L+L)*12^L ≤ fr →
    Apart dst ((L+L)*12^L) powers bits →
    Apart dst ((L+L)*12^L) placesA L → Apart dst ((L+L)*12^L) placesB L →
    (∀ i < L, μ (placesA+i) = ((ra^i : ℕ) : ℤ)) →
    (∀ i < L, μ (placesB+i) = ((rb^i : ℕ) : ℤ)) →
    Meets lim P entry d [L,A,B,placesA,placesB,ra,rb,fr,powers,bits,dst] μ
      (selectorHighDictionaryRawRowsTime A B (selectorHighDictionaryRawRowTime L V bits))
      (fun ret out => ret = 0 ∧
        (∀ j : Fin (12^L), ∀ i : Fin (L+L), out (dst+(L+L)*j.val+i.val) =
          ((selectorHighDictionaryRawOrder L firstNormal j i).val : ℤ)) ∧
        ∀ z < fr, Outside dst ((L+L)*12^L) z → out z = μ z) := by
  intro ra rb A B hPlacesA hPlacesB hRadixA hRadixB hCount hBits hPlaceWordA hPlaceWordB
    hRadixWordA hRadixWordB hPow hPowRegion hFitA hFitB hDst hSepPow hSepA hSepB hReadA hReadB
  have hProd : A*B = 12^L := selectorHighDictionaryRawCount_eq L firstNormal
  have ha : 0 < A := pow_pos (selectorHighDictionaryRawRadix_pos firstNormal) _
  have hb : 0 < B := pow_pos (selectorHighDictionaryRawRadix_pos (!firstNormal)) _
  have hALe := (Nat.le_mul_of_pos_right A hb).trans_eq hProd
  have hBLe := (Nat.le_mul_of_pos_left B ha).trans_eq hProd
  have hSpace := hRadixA.space
  have hFr := hRadixA.free
  have hWordA := hRadixA.word
  have hWordB := hRadixB.word
  have hWidth : L+L ≤ (L+L)*12^L := Nat.le_mul_of_pos_right _ (by positivity)
  have hRightWidth := Nat.mul_le_mul_left (L+L) hBLe
  have hArgs : ∀ x ∈ [placesA,placesB,ra,rb,fr,powers,bits], (x : ℤ) ≤ lim.word := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  let inv (mem : ℕ → ℤ) := ∀ z < fr, Outside dst ((L+L)*12^L) z → mem z = μ z
  refine (selectorHighDictionaryRawRows_meets (dst := dst) inv he hInner (by omega)
    hSpace (by omega) (by rw [hProd]; exact hDst) (by omega) (by omega)
    (by omega) (by omega) hArgs (fun _ _ _ => rfl) ?_).mono le_rfl ?_
  · intro a ha' b hb' mem hInv row
    have hrank : a*B+b < 12^L := by
      have hRowEnd := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha')
      rw [Nat.succ_mul,hProd] at hRowEnd
      omega
    have hrEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt hrank)
    rw [Nat.mul_succ] at hrEnd
    have hRowEnd : row+(L+L) ≤ fr := by unfold row; omega
    have hRowOutside (z : ℕ) (hz : Outside dst ((L+L)*12^L) z) : Outside row (L+L) z := by
      unfold Outside at *
      dsimp [row]
      omega
    have hPow' : Seg mem powers (powList 2 bits) := by
      apply hPow.congr
      intro i hi
      rw [length_powList] at hi
      exact hInv _ (by omega) (by unfold Outside Apart at *; omega)
    have hReadA' (i : ℕ) (hi : i < L) : mem (placesA+i) = ((ra^i : ℕ) : ℤ) :=
      (hInv _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadA i hi)
    have hReadB' (i : ℕ) (hi : i < L) : mem (placesB+i) = ((rb^i : ℕ) : ℤ) :=
      (hInv _ (by omega) (by unfold Apart Outside at *; omega)).trans (hReadB i hi)
    have hSepPow' : Apart row (L+L) powers bits := by unfold Apart at *; dsimp [row]; omega
    have hSepA' : Apart row (L+L) placesA L := by unfold Apart at *; dsimp [row]; omega
    have hSepB' : Apart row (L+L) placesB L := by unfold Apart at *; dsimp [row]; omega
    refine (selectorHighDictionaryRawRow_meets (d := d+2) hRow hDecode hDigit hDiv hMod hQuot
      (by omega) hPlacesA hPlacesB hRadixA hRadixB (by omega) (by omega) (by omega) (by omega)
      hPlaceWordA hPlaceWordB hRadixWordA hRadixWordB hPow' hPowRegion hFitA hFitB hRowEnd
      hSepPow' hSepA' hSepB' hReadA' hReadB').mono le_rfl ?_
    rintro ret out ⟨hLeft,hRight,hFrame⟩
    exact ⟨fun z hz ho => (hFrame z hz (hRowOutside z ho)).trans (hInv z hz ho),
      hLeft,hRight,hFrame⟩
  · rintro ret out ⟨hRet,hI,hValues,_⟩
    refine ⟨hRet,?_,hI⟩
    intro j i
    let a := j.val/B
    let b := j.val%B
    have hj := j.isLt
    have ha' : a < A := (Nat.div_lt_iff_lt_mul hb).mpr (by rwa [hProd])
    have hb' : b < B := Nat.mod_lt _ hb
    have hSplit : a*B+b = j.val := by dsimp [a,b]; rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
    let ih := finSumFinEquiv.symm i
    have hi : finSumFinEquiv ih = i := finSumFinEquiv.apply_symm_apply i
    rw [← hi]
    rcases ih with iL | iR
    · rw [finSumFinEquiv_apply_left]
      have hh := (hValues a ha' b hb' iL.val iL.isLt).1
      rw [hSplit] at hh
      exact hh.trans (congrArg (fun z : ℕ => (z : ℤ))
        (selectorHighDictionaryRawOrder_digit firstNormal j iL).1.symm)
    · rw [finSumFinEquiv_apply_right]
      have hh := (hValues a ha' b hb' iR.val iR.isLt).2
      rw [hSplit] at hh
      simpa only [Nat.add_assoc,finSumFinEquiv_apply_right,Fin.val_natAdd] using
        hh.trans (congrArg (fun z : ℕ => (z : ℤ))
          (selectorHighDictionaryRawOrder_digit firstNormal j iR).2.symm)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The two radix-place tables and one shared binary powers table. The
binary span can cover both quotient extraction and signed-run weights.
ABI [first places, second places, binary powers, half length, binary length,
first radix, second radix]. -/
def selectorHighDictionaryRawPowersBody (pPow : ℕ) : Stmt :=
  .call pPow [v 0,v 3,v 5] 7 ;;
  .call pPow [v 1,v 3,v 6] 7 ;;
  .call pPow [v 2,v 4,k 2] 0

def selectorHighDictionaryRawPowersTime (L binLen : ℕ) :=
  2*powTableTime L+powTableTime binLen+75

theorem selectorHighDictionaryRawPowers_meets
    {lim : Limits} {P : Program} {d entry pPow placesA placesB powers L binLen ra rb : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorHighDictionaryRawPowersBody pPow))
    (hPow : P[pPow]? = some powTableBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hRA : 0 < ra) (hRB : 0 < rb) (_hRAMax : ra ≤ 4) (_hRBMax : rb ≤ 4)
    (hFitA : placesA+L ≤ placesB) (hFitB : placesB+L ≤ powers)
    (hFitBinary : powers+binLen ≤ lim.space)
    (hBoundA : ((ra^L : ℕ) : ℤ) ≤ lim.word)
    (hBoundB : ((rb^L : ℕ) : ℤ) ≤ lim.word)
    (hBoundBinary : ((2^binLen : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [placesA,placesB,powers,L,binLen,ra,rb] μ
      (selectorHighDictionaryRawPowersTime L binLen)
      (fun _ out => Seg out placesA (powList ra L) ∧
        Seg out placesB (powList rb L) ∧ Seg out powers (powList 2 binLen) ∧
        ∀ z, Outside placesA L z → Outside placesB L z → Outside powers binLen z → out z = μ z) := by
  have hBound (r width j : ℕ) (hR : 0 < r) (hj : j ≤ width) (hW : ((r^width : ℕ) : ℤ) ≤ lim.word) :
      ((r^j : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (Nat.pow_le_pow_right hR hj)).trans hW
  apply Meets.of_body he
  unfold selectorHighDictionaryRawPowersBody selectorHighDictionaryRawPowersTime
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := μ) (dst := placesA) (L := L)
    hPow hSpace (by omega) (fun j hj => hBound ra L j hRA hj hBoundA))
    ?_ (by light_side) hDepth (by light_time)
  rintro aux mid ⟨hLeft,hFrameL⟩
  refine Ends.callToThen (powTable_meets (d := d+1) (μ := mid) (dst := placesB) (L := L)
    hPow hSpace (by omega) (fun j hj => hBound rb L j hRB hj hBoundB))
    ?_ (by light_side) hDepth (by light_time)
  rintro aux' middle ⟨hRight,hFrameR⟩
  refine Ends.callTo
    (powTable_meets (d := d+1) (μ := middle) (dst := powers) (b := 2) (L := binLen)
      hPow hSpace hFitBinary (fun j hj => hBound 2 binLen j (by decide) hj hBoundBinary))
    ?_ (by light_side) hDepth (by light_time)
  rintro ret out ⟨hBinary,hFrameP⟩
  refine ⟨hLeft.congr ?_,hRight.congr ?_,hBinary,fun z ha hb hp =>
    (hFrameP z hp).trans ((hFrameR z hb).trans (hFrameL z ha))⟩
  · intro i hi
    rw [length_powList] at hi
    exact (hFrameP _ (Or.inl (by omega))).trans (hFrameR _ (Or.inl (by omega)))
  · intro i hi
    rw [length_powList] at hi
    exact hFrameP _ (Or.inl (by omega))

theorem selectorHighDictionaryRawPowers_read {μ : ℕ → ℤ} {base radix len : ℕ}
    (h : Seg μ base (powList radix len)) (i : ℕ) (hi : i < len) :
    μ (base+i) = ((radix^i : ℕ) : ℤ) := by
  have hh := h i (by rw [length_powList]; exact hi)
  simpa [powList] using hh

theorem selectorHighDictionaryRawPowers_prefix {μ : ℕ → ℤ} {base radix len bits : ℕ}
    (h : Seg μ base (powList radix len)) (hBits : bits ≤ len) :
    Seg μ base (powList radix bits) := by
  intro i hi
  have hi' : i < bits := by simpa only [length_powList] using hi
  simpa [powList] using selectorHighDictionaryRawPowers_read h i (hi'.trans_le hBits)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Materialize each raw word's capped destination by packing its
ambient digit row. ABI [digit rows, rank map, digits per row, row count]. -/
def selectorHighDictionarySeedMapBody (pPack : ℕ) : Stmt :=
  .for 4 (v 3)
    (.call pPack [v 2,k 4,v 0 +' v 2 *' v 4] 5 ;;
      .store (v 1 +' v 4) (v 5)) ;;
  .set 0 (k 0)

def selectorHighDictionarySeedMapTime (n count : ℕ) := count*(50*n+90)+25

set_option maxHeartbeats 1500000 in
theorem selectorHighDictionarySeedMap_baseFour_meets
    {lim : Limits} {P : Program} {d entry pPack digits map n count : ℕ} {μ : ℕ → ℤ}
    (word : Fin count → Fin n → Fin 4)
    (he : P[entry]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n*count ≤ lim.space) (hMap : map+count ≤ lim.space)
    (hSeparate : Apart map count digits (n*count))
    (hRead : ∀ j i, μ (digits+n*j.val+i.val) = (((word j i).val : ℕ) : ℤ)) :
    Meets lim P entry d [digits,map,n,count] μ (selectorHighDictionarySeedMapTime n count)
      (fun ret out => ret = 0 ∧
        (∀ j, out (map+j.val) = ((finFunctionFinEquiv (word j)).val : ℤ)) ∧
        SameOutside μ out map count) := by
  let addr (j : Fin count) := (finFunctionFinEquiv (word j)).val
  let value (i : ℕ) : ℤ := if hi : i < count then (addr ⟨i,hi⟩ : ℤ) else 0
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorHighDictionarySeedMapBody selectorHighDictionarySeedMapTime
  refine Ends.next (count*(50*n+90)+12)
    (Ends.forScratch [5] (fun i mem => mem = wrote μ map value i) count (50*n+80)
      wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    subst mem
    let i : Fin count := ⟨j,hj⟩
    have hEnd := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at hEnd
    have hDigit (k : Fin n) : wrote μ map value j (digits+n*j+k.val) = ((word i k).val : ℤ) := by
      have hk := k.isLt
      exact (wrote_rest (by unfold Apart Outside at *; omega)).trans (hRead i k)
    have hPackRun := selectorHighZetaPackDigits_meets (d := d+1)
      (word i) hPack (by omega) hSpace (by decide) hFour (by omega) hCap hDigit
    refine Ends.callToThen hPackRun ?_ (by light_side [Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    rintro ret out ⟨hRet,hOut⟩
    subst out
    subst ret
    have hVal : value j = (addr i : ℤ) := dif_pos hj
    have hWord : (addr i : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (finFunctionFinEquiv (word i)).isLt.le).trans hCap
    refine Ends.storeTo (map+j) (value j) (wrote_succ (μ := μ) (dst := map) (f := value) (j := j))
      (by light_side [hVal,addr]) (by light_time)
  · intro loc mem h
    subst mem
    refine Ends.setTo 0 ⟨rfl,?_,sameOutside_wrote (μ := μ) (dst := map) (f := value) le_rfl⟩
      (by light_side) (by light_time)
    intro j
    exact (wrote_done (μ := μ) (dst := map) (f := value) j.isLt).trans (dif_pos j.isLt)
  · intros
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
open scoped BigOperators

/-- Put every raw digit at its ordinary letter. All resulting words
satisfy every private-site cap. -/
def selectorHighDictionaryRawEncoding {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool) :
    (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) ↪
      {word // AlignedBaseWithinCaps sites cap word} := by
  let encode (a : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :=
    fun i => some (highZetaLabel ((a i).castLE (selectorHighDictionaryRawRadix_le (normal i))))
  refine ⟨fun a => ⟨encode a,by intro g; simp [encode]⟩,?_⟩
  intro a b he
  funext i
  have h := congrFun (congrArg Subtype.val he) i
  exact (selectorHighDictionaryDecodeRaw_encode (normal i) (a i)).symm.trans
    ((congrArg (selectorHighDictionaryDecodeRaw (normal i)) h).trans
      (selectorHighDictionaryDecodeRaw_encode (normal i) (b i)))

@[simp] theorem selectorHighDictionaryRawEncoding_decode {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) (i : Fin n) :
    selectorHighDictionaryDecodeRaw (normal i) ((selectorHighDictionaryRawEncoding sites cap normal w).val i) =
      w i := selectorHighDictionaryDecodeRaw_encode _ _

theorem selectorHighDictionaryRawEncoding_mem_range {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (w : {word // AlignedBaseWithinCaps sites cap word}) :
    w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal) ↔
      w ∈ Set.range (selectorHighDictionaryLayerEmbedding sites cap ∅
        (fun i => selectorHighDictionaryRawRadix (normal i))
        (fun i => selectorHighDictionaryRawRadix_le (normal i))) := by
  rw [selectorHighDictionaryLayerEmbedding_mem_range]
  constructor
  · rintro ⟨a,rfl⟩ i
    exact ⟨a i.val,rfl⟩
  · intro h
    let a := fun i : Fin n => Classical.choose (h ⟨i,Finset.notMem_empty i⟩)
    refine ⟨a,Subtype.ext ?_⟩
    funext i
    exact (Classical.choose_spec (h ⟨i,Finset.notMem_empty i⟩)).symm

/-- Zero-pad the stage-zero table over all capped leaves. The seed agrees
with the mixed semantic value exactly on the valid raw image. -/
noncomputable def selectorHighDictionaryStageZeroValue {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word}) : ℤ := by
  classical
  exact if w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal) then
    selectorHighDictionaryCanonicalValue normal raw ∅ w.val else 0

@[simp] theorem selectorHighDictionaryStageZeroValue_encode {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :
    selectorHighDictionaryStageZeroValue sites cap normal raw
      (selectorHighDictionaryRawEncoding sites cap normal w) = raw w := by
  unfold selectorHighDictionaryStageZeroValue
  rw [if_pos (Set.mem_range_self _)]
  simp [selectorHighDictionaryCanonicalValue]

theorem selectorHighDictionaryStageZeroValue_padding {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word})
    (hw : w ∉ Set.range (selectorHighDictionaryRawEncoding sites cap normal)) :
    selectorHighDictionaryStageZeroValue sites cap normal raw w = 0 := by
  unfold selectorHighDictionaryStageZeroValue
  rw [if_neg hw]

/-- Place the padded initial values in the actual capped rank array. -/
noncomputable def selectorHighDictionaryStageZeroTable {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ) :
    Fin (∑ code, alignedMaskBlockSize sites cap code) → ℤ :=
  fun j => selectorHighDictionaryStageZeroValue sites cap normal raw
    ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j)

/-- A zero-fill followed by one write for every raw word is a complete
stage-zero initialization contract, including the exact padded suffix. -/
theorem selectorHighDictionaryStageZeroTable_of_scatter {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (read : Fin (∑ code, alignedMaskBlockSize sites cap code) → ℤ)
    (hWrite : ∀ w, read (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
      (selectorHighDictionaryRawEncoding sites cap normal w)) = raw w)
    (hZero : ∀ j,
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j ∉
        Set.range (selectorHighDictionaryRawEncoding sites cap normal) → read j = 0) :
    read = selectorHighDictionaryStageZeroTable sites cap normal raw := by
  let rank := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
  funext j
  change read j = selectorHighDictionaryStageZeroValue sites cap normal raw (rank.symm j)
  by_cases h : rank.symm j ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal)
  · obtain ⟨w,hw⟩ := h
    have hj : rank (selectorHighDictionaryRawEncoding sites cap normal w) = j := by
      rw [hw,Equiv.apply_symm_apply]
    rw [← hw,selectorHighDictionaryStageZeroValue_encode,← hWrite w,hj]
  · rw [selectorHighDictionaryStageZeroValue_padding _ _ _ _ _ h,hZero j h]

/-- The schedule uses this precise padded value at pass zero. -/
theorem selectorHighDictionaryStageValue_zero {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (normal : Fin n → Bool)
    (raw : (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) → ℤ)
    (w : {word // AlignedBaseWithinCaps sites cap word}) :
    selectorHighDictionaryStageValue sites cap normal raw 0 w =
      selectorHighDictionaryStageZeroValue sites cap normal raw w := by
  unfold selectorHighDictionaryStageValue selectorHighDictionaryStageZeroValue
  have hEmpty : selectorHighDictionaryProcessed n 0 = ∅ := by
    ext i
    simp [selectorHighDictionaryProcessed]
  rw [hEmpty]
  have hEq := selectorHighDictionaryRawEncoding_mem_range sites cap normal w
  classical
  by_cases h : w ∈ Set.range (selectorHighDictionaryRawEncoding sites cap normal)
  · rw [if_pos (hEq.mp h),if_pos h]
  · rw [if_neg (fun hw => h (hEq.mpr hw)),if_neg h]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light APSP.PriceCertificate

/-- The exact physical coefficient cell for one raw word and signed run.
The other cases are structural zeros. -/
noncomputable def selectorHighDictionaryPhysicalSource {M k : ℕ}
    (base : ℕ) (right : Bool) (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (run : ℤ) (word : WalshOperandWords (M+k)) : Option ℕ :=
  if walshGlobalRun right word.1 word.2 = run then
    if hc : (alignedNormalPrivate word.1).card = M then
      let Q : WalshBandBlock M k := ⟨alignedNormalPrivate word.1,hc⟩
      if hg : Q ∈ good then
        let normal := fun j : Fin k => decide (word.1 (binaryLocatorIndex M k Q (.inr j)) = 1)
        let freq := walshRawAddress Ξ word.2 1
        let middle := (walshRawAddress Γ word.1 3,walshRawAddress Γ word.2 2)
        some (walshPhysicalBandCell base good ⟨Q,hg⟩ normal freq
          (if right then middle.swap else middle))
      else none
    else none
  else none



/-- Translate canonical raw words back to the normal/opposite ABI. For
a right operand the normal half comes second in canonical order. -/
def selectorHighDictionaryPhysicalRawWord {L : ℕ} (right : Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix
      (selectorHighDictionaryHalfNormal L (!right) i))) : WalshOperandWords L :=
  match right with
  | false => selectorHighDictionaryHalfWordEquiv L true w
  | true => (selectorHighDictionaryHalfWordEquiv L false w).swap

/-- Interpret the final coordinate layer in the same operand order used by
the Walsh observation sweep. The rank table can therefore be read directly. -/
theorem selectorHighDictionaryPhysicalCanonicalValue {L : ℕ}
    (right : Bool) (operand : WalshOperandWords L → ℤ)
    (leaf : Fin (L+L) → Option (Bool × Bool)) :
    selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L (!right))
      (operand ∘ selectorHighDictionaryPhysicalRawWord right) Finset.univ leaf =
      (if right then highWalshRightDictionary else highWalshLeftDictionary)
        operand (leaf ∘ finSumFinEquiv) := by
  have hLeaf : (leaf ∘ finSumFinEquiv) ∘ finSumFinEquiv.symm = leaf := by
    funext i
    simp
  cases right
  · change selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L true)
      (operand ∘ selectorHighDictionaryHalfWordEquiv L true) Finset.univ leaf =
      highWalshLeftDictionary operand (leaf ∘ finSumFinEquiv)
    simpa only [hLeaf] using selectorHighDictionaryCanonicalValue_left operand (leaf ∘ finSumFinEquiv)
  · change selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal L false)
      ((operand ∘ Prod.swap) ∘ selectorHighDictionaryHalfWordEquiv L false) Finset.univ leaf =
      highWalshRightDictionary operand (leaf ∘ finSumFinEquiv)
    simpa only [hLeaf] using selectorHighDictionaryCanonicalValue_right operand (leaf ∘ finSumFinEquiv)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

private theorem highDictionaryEmptyMaskRank {n : ℕ} :
    (alignedMaskCode (∅ : Finset (Fin n))).val = 0 := by
  unfold alignedMaskCode
  simp only [Equiv.trans_apply]
  rw [selectorAlignedWordRank_eq_native,finFunctionFinEquiv_apply]
  simp [finTwoEquiv]

/-- Stage-zero raw words live in the first, all-ordinary rank block.
Their offset is the ordinary base-four packing in ambient digit order,
including when some raw radices are three. -/
theorem selectorHighDictionaryRawEncoding_rank {n : ℕ} {G : Type*}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (w : ∀ i, Fin (selectorHighDictionaryRawRadix (normal i))) :
    (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
      (selectorHighDictionaryRawEncoding sites cap normal w)).val =
      (finFunctionFinEquiv (fun i => (w i).castLE (selectorHighDictionaryRawRadix_le (normal i)))).val := by
  let word := selectorHighDictionaryRawEncoding sites cap normal w
  let key := alignedCappedBaseOffsetKey sites cap word
  have hMask : alignedBasePrivateSites word.val = ∅ := by
    ext i
    simp [alignedBasePrivateSites,word,selectorHighDictionaryRawEncoding]
  have hCode : key.1.val = 0 := by
    unfold key
    rw [selectorHighCappedKey_mask,hMask,highDictionaryEmptyMaskRank]
  have hAddr : (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl word).val =
      (alignedBlockOffsets (alignedMaskBlockSize sites cap)).get key.1.castSucc + key.2.val := rfl
  rw [hAddr,show key.1.castSucc = 0 from Fin.ext hCode,alignedBlockOffsets_zero,zero_add]
  unfold key
  rw [selectorHighCappedKey_labels]
  let m := alignedBasePrivateSites word.val
  let e : Fin n ≃ Fin (Fintype.card (Fin n)-m.card) := finCongr (by simp [m,hMask])
  let site (i : Fin n) : Fin n := ((alignedOrdinarySiteRank m).symm (e i)).val
  have hStrict : StrictMono site := by
    intro i j hij
    apply selectorHighOrdinarySite_strictMono m
    exact hij
  have hSite : site = id := hStrict.eq_id
  rw [finFunctionFinEquiv_apply,finFunctionFinEquiv_apply]
  apply Fintype.sum_equiv e.symm
  intro i
  let j := e.symm i
  have hJ : e j = i := e.apply_symm_apply i
  have hAt : ((alignedOrdinarySiteRank m).symm i).val = j := by
    rw [← hJ]
    exact congrFun hSite j
  have hDigit : selectorHighOrdinaryDigits word.val i = (w j).castLE
      (selectorHighDictionaryRawRadix_le (normal j)) := by
    unfold selectorHighOrdinaryDigits
    change highZetaLabel.symm ((word.val (((alignedOrdinarySiteRank m).symm i).val)).getD _) = _
    rw [hAt]
    change highZetaLabel.symm (highZetaLabel _) = _
    exact highZetaLabel.symm_apply_apply _
  rw [hDigit]
  rfl


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Clear the capped arena, then apply the actual weighted-reader job
to each operand descriptor with its canonical destination.
ABI [capped base, capped length, raw count, descriptor rows, rank map]. -/
def selectorHighDictionarySeedScatterBody (pFill pRead : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 0] 6 ;;
  .for 5 (v 2)
    (.call pRead [v 3,v 5,v 0 +' M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)

def selectorHighDictionarySeedScatterTime (capLen count fuel : ℕ) :=
  fillTime capLen+count*(walshWeightedReadJobTime fuel+55)+60



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorHighDictionarySeedMap_meets
    {lim : Limits} {P : Program} {d entry pPack digits map n count : ℕ} {μ : ℕ → ℤ}
    {G : Type*} (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (normal : Fin n → Bool)
    (word : Fin count → (∀ i, Fin (selectorHighDictionaryRawRadix (normal i))))
    (he : P[entry]? = some (selectorHighDictionarySeedMapBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hFour : 4 ≤ lim.word)
    (hN : (n : ℤ) ≤ lim.word) (hCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hDigits : digits+n*count ≤ lim.space) (hMap : map+count ≤ lim.space)
    (hSeparate : Apart map count digits (n*count))
    (hRead : ∀ j i, μ (digits+n*j.val+i.val) = (((word j i).val : ℕ) : ℤ)) :
    Meets lim P entry d [digits,map,n,count] μ (selectorHighDictionarySeedMapTime n count)
      (fun ret out => ret = 0 ∧
        (∀ j, out (map+j.val) = ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
          (selectorHighDictionaryRawEncoding sites cap normal (word j))).val : ℤ)) ∧
        SameOutside μ out map count) := by
  simp only [selectorHighDictionaryRawEncoding_rank]
  exact selectorHighDictionarySeedMap_baseFour_meets
    (fun j i => (word j i).castLE (selectorHighDictionaryRawRadix_le (normal i)))
    he hPack hDepth hSpace hFour hN hCap hDigits hMap hSeparate hRead

/-- Derive the capped rank map from the digit rows and use it immediately
in the exact padded seed scatter. Scatter ABI plus [digit rows, digits per row]. -/
def selectorHighDictionarySeedMappedBody (pMap pScatter : ℕ) : Stmt :=
  .call pMap [v 5,v 4,v 6,v 2] 7 ;;
  .call pScatter [v 0,v 1,v 2,v 3,v 4] 0

def selectorHighDictionarySeedMappedTime (n capLen count fuel : ℕ) :=
  selectorHighDictionarySeedMapTime n count+selectorHighDictionarySeedScatterTime capLen count fuel+65


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Produce the mixed-radix digit bank, derive its canonical destinations,
and write the padded weighted seed. Uses the raw-rows ABI followed by
[capped destination, capped count, raw count, weighted descriptors, map, row width]. -/
def selectorHighDictionarySeedRawBody (pRows pSeed : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 17 ;;
  .call pSeed [v 11,v 12,v 13,v 14,v 15,v 10,v 16] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def selectorHighDictionaryRawNormalPtr (right : Bool) (digits L row : ℕ) :=
  digits+(L+L)*row+(if right then L else 0)

def selectorHighDictionaryRawOppositePtr (right : Bool) (digits L row : ℕ) :=
  digits+(L+L)*row+(if right then 0 else L)

/-- The generated canonical row physically contains the normal and opposite
words needed by the signed-run reader, with the halves swapped on the right. -/
theorem selectorHighDictionaryRawDescriptor_digits {L : ℕ}
    (right : Bool) (μ : ℕ → ℤ) (digits : ℕ)
    (hRows : ∀ j : Fin (12^L), ∀ i : Fin (L+L), μ (digits+(L+L)*j.val+i.val) =
      ((selectorHighDictionaryRawOrder L (!right) j i).val : ℤ))
    (j : Fin (12^L)) (i : Fin L) :
    let w := selectorHighDictionaryPhysicalRawWord right (selectorHighDictionaryRawOrder L (!right) j)
    μ (selectorHighDictionaryRawNormalPtr right digits L j.val+i.val) = ((w.1 i).val : ℤ) ∧
      μ (selectorHighDictionaryRawOppositePtr right digits L j.val+i.val) = ((w.2 i).val : ℤ) := by
  cases right
  · let raw := selectorHighDictionaryRawOrder L true j
    let w := selectorHighDictionaryHalfWordEquiv L true raw
    have ha := rawHalfWord_first_val true w i
    have hb := rawHalfWord_second_val true w i
    dsimp only [w] at ha hb
    rw [Equiv.symm_apply_apply] at ha hb
    constructor
    · simpa [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not] using
        (hRows j (finSumFinEquiv (.inl i))).trans (congrArg (fun z : ℕ => (z : ℤ)) ha)
    · simpa [selectorHighDictionaryRawOppositePtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (hRows j (finSumFinEquiv (.inr i))).trans (congrArg (fun z : ℕ => (z : ℤ)) hb)
  · let raw := selectorHighDictionaryRawOrder L false j
    let w := selectorHighDictionaryHalfWordEquiv L false raw
    have ha := rawHalfWord_first_val false w i
    have hb := rawHalfWord_second_val false w i
    dsimp only [w] at ha hb
    rw [Equiv.symm_apply_apply] at ha hb
    constructor
    · simpa [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        (hRows j (finSumFinEquiv (.inr i))).trans (congrArg (fun z : ℕ => (z : ℤ)) hb)
    · simpa [selectorHighDictionaryRawOppositePtr,selectorHighDictionaryPhysicalRawWord,w,raw,Bool.not] using
        (hRows j (finSumFinEquiv (.inl i))).trans (congrArg (fun z : ℕ => (z : ℤ)) ha)

/-- Write all signed-run descriptors by taking the two pointers directly
from each contiguous raw row. ABI [rows, digit bank, half length, count,
right bit, signed run, binary powers, physical lookup context]. -/
def selectorHighDictionaryRawDescriptorsBody (pRecord : ℕ) : Stmt :=
  .for 8 (v 3)
    (.set 9 (v 1 +' (v 2 +' v 2) *' v 8) ;;
      .call pRecord [v 0 +' k 7 *' v 8,
        v 9 +' v 4 *' v 2,v 9 +' (k 1 -' v 4) *' v 2,
        v 2,v 4,v 5,v 6,v 7] 10) ;;
  .set 0 (k 0)

def selectorHighDictionaryRawDescriptorsTime (count : ℕ) :=
  count*(selectorHighOperandRecordTime+95)+25


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- The raw-seed entry ABI followed by the orientation bit, signed run, and
physical context. The descriptor tape is generated before the digit bank:
this pass computes its pointers without inspecting their targets. -/
def selectorHighDictionarySeedPreparedRecordsBody (pDesc pSeedRaw : ℕ) : Stmt :=
  .call pDesc [v 14,v 10,v 0,v 13,v 17,v 18,v 8,v 19] 20 ;;
  .call pSeedRaw [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
    v 11,v 12,v 13,v 14,v 15,v 16] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open Classical

/-- Seed ABI including descriptor controls, followed by the shared binary power length. -/
def selectorHighDictionarySeedPoweredBody (pPowers pPrepared : ℕ) : Stmt :=
  .call pPowers [v 3,v 4,v 8,v 0,v 20,v 5,v 6] 21 ;;
  .call pPrepared [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,
    v 11,v 12,v 13,v 14,v 15,v 16,v 17,v 18,v 19] 0




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Classical








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Classical


/-- Uniform per-row fuel for the concrete accepted physical lookup. -/
def selectorHighDictionarySeedLookupFuel (M k levels bits : ℕ) : ℕ :=
  (45*(M+k)+70*levels+130+(90*(M+k)+25)+walshLocatorRankTime k (M+k)+75)+
    (216*bits+326+walshPhysicalLookupRelayTime
      (walshPreparedPhysicalLookupTime (walshRawPhysicalRouteFuel M k))+45)+55






/-- A single allocation check places both scalar-reader inputs below the
scratch boundary for every generated raw row. -/
theorem selectorHighDictionarySeedPointers_le
    {digits L count endAddr : ℕ} (right : Bool) (i : Fin count)
    (hDigits : digits+(L+L)*count ≤ endAddr) :
    selectorHighDictionaryRawNormalPtr right digits L i.val+L ≤ endAddr ∧
      selectorHighDictionaryRawOppositePtr right digits L i.val+L ≤ endAddr := by
  have hEnd := Nat.mul_le_mul_left (L+L) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at hEnd
  cases right <;> simp [selectorHighDictionaryRawNormalPtr,selectorHighDictionaryRawOppositePtr] <;> omega

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

/-- Layout of the regions written by the powered seed, before the dictionary
transform starts. The three power tables have their own individual lengths. -/
structure SelectorHighDictionarySeedWrites where
  placesA : ℕ
  placesB : ℕ
  L : ℕ
  powers : ℕ
  binLen : ℕ
  records : ℕ
  count : ℕ
  digits : ℕ
  map : ℕ
  dst : ℕ
  capLen : ℕ
  fr : ℕ

def SelectorHighDictionarySeedWrites.spans (s : SelectorHighDictionarySeedWrites) :
    List (ℕ × ℕ) :=
  [(s.placesA,s.L),(s.placesB,s.L),(s.powers,s.binLen),
    (s.records,7*s.count),(s.digits,(s.L+s.L)*s.count),(s.map,s.count),(s.dst,s.capLen)]

/-- The actual successive frame facts of power initialization, descriptor
materialization, and raw rows/map/scatter. -/
structure SelectorHighDictionarySeedFrame (s : SelectorHighDictionarySeedWrites)
    (initial powered described current : ℕ → ℤ) : Prop where
  powers : ∀ z, Outside s.placesA s.L z → Outside s.placesB s.L z →
    Outside s.powers s.binLen z → powered z = initial z
  records : SameOutside powered described s.records (7*s.count)
  raw : ∀ z < s.fr, Outside s.dst s.capLen z → Outside s.map s.count z →
    Outside s.digits ((s.L+s.L)*s.count) z → current z = described z








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2


private theorem dictionarySchedule_subApart {a len b off width w : ℕ}
    (h : Apart a len b width) (hFit : off+w ≤ width) : Apart a len (b+off) w := by
  rcases h with h|h <;> unfold Apart <;> omega (config := { splitDisjunctions := false })


private theorem dictionarySchedule_mem {a len j : ℕ} (hj : j < len) :
    ¬ Outside a len (a+j) := by
  rintro (h|h) <;> omega (config := { splitDisjunctions := false })

set_option maxRecDepth 1800 in
set_option maxHeartbeats 6500000 in
open Classical in
theorem selectorHighCappedDictionarySchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (he : P[entry]? = some (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal))))
    (hStageCode : ∀ b, P[pStage b]? = some (selectorHighDictionaryPlannedLayerBody pPlan (pPacked b)))
    (hPackedCode : ∀ b, P[pPacked b]? = some (selectorHighDictionaryPackedLayerBody (pLayer b) pTilePack))
    (hLayerCode : ∀ b, P[pLayer b]? = some (walshDenseSweepBody (pGuard b)))
    (hGuardCode : ∀ b, P[pGuard b]? = some (selectorHighDictionaryGuardedJobBody (pJob b) pFill))
    (hJobCode : ∀ b, P[pJob b]? = some (selectorHighDictionaryLayerJobBody b (pFiber b)))
    (hFiberCode : ∀ b, P[pFiber b]? = some (if b then selectorHighNormalFiberBody (pCoord b)
      else selectorHighOppositeFiberBody (pCoord b)))
    (hCoordCode : ∀ b, P[pCoord b]? = some
      (if b then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody))
    (hTilePack : P[pTilePack]? = some selectorPackTileOperandBody)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+10 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hFiberLimits : fiberLimits+n*n ≤ fr) (hOutputLimits : outputLimits+n*n ≤ fr)
    (hCtx : ctx+2 ≤ fr) (hCut : (cut : ℤ) ≤ lim.word)
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let normal := fun i : Fin n => if i.val < cut then firstNormal else !firstNormal
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let planScratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let scratch := fun x => planScratch x ∨ ¬ Outside rows (5*count) x ∨
      ¬ Outside marks count x ∨ ¬ Outside maps count x ∨ ¬ Outside expanded (5*count) x
    ∀ raw : (∀ i, Fin (radix i)) → ℤ, ∀ B : ℤ, 0 ≤ B → (∀ w, |raw w| ≤ B) →
    B*3^(n+1) ≤ lim.word →
    arena+count*(n+1) ≤ fr → marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ fr →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    Apart expanded (5*count) rows (5*count) → Apart expanded (5*count) marks count →
    Apart expanded (5*count) maps count → Apart expanded (5*count) ctx 2 →
    Apart expanded (5*count) arena (count*(n+1)) → Apart maps count arena (count*(n+1)) →
    (∀ x, planScratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, scratch x → Outside arena (count*(n+1)) x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena (count*(n+1)) x ∧ ¬ scratch x) →
    (∀ k i : Fin n, μ (fiberLimits+n*k.val+i.val) =
        ((if i.val < k.val then 5 else (Function.update radix k 1) i : ℕ) : ℤ)) →
    (∀ k i : Fin n, μ (outputLimits+n*k.val+i.val) =
        ((if i.val < k.val+1 then 5 else radix i : ℕ) : ℤ)) →
    4^n ≤ V → 2*n+1 ≤ bits →
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut) μ
      (selectorHighDictionaryScheduleTime n count levels V bits)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin count, out (arena+count*n+j.val) =
          selectorHighDictionaryCanonicalValue normal raw Finset.univ (ranking.symm j).val) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x → out x = μ x) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hFL hOL hV hBits hInitial
  let value (k i : ℕ) : ℤ := if hi : i < count then
    selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm ⟨i,hi⟩) else 0
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hOff' : offsets+(blocks+1) ≤ fr := hOff
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff'.trans hFrSpace))).trans hSpace
  have hBlocks : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hArg : ∀ x ∈ selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr
    bits maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps
    expanded ctx cut, x ≤ lim.word := by
    intro x hx
    simp only [selectorHighDictionaryScheduleArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | assumption | omega (config := { splitDisjunctions := false })
  refine (selectorHighDictionarySchedule_meets value scratch he (by omega) hSpace (by omega)
    (hArena.trans hFrSpace) (hFiberLimits.trans hFrSpace) (hOutputLimits.trans hFrSpace)
    hArg hScratch (fun i hi => by simpa only [value,dif_pos hi] using hInitial ⟨i,hi⟩) ?_).mono le_rfl ?_
  · intro k hk mem hInput hKeep
    let i : Fin n := ⟨k,hk⟩
    let processed := selectorHighDictionaryProcessed n k
    let src := arena+count*k
    let dst := arena+count*(k+1)
    let fLimits := fiberLimits+n*k
    let oLimits := outputLimits+n*k
    let keep (x : ℕ) := selectorHighDictionaryPlanFrame planScratch rows marks maps count x
    have hNotScratch (x : ℕ) (h : ¬ scratch x) : keep x := by
      exact ⟨Classical.byContradiction (fun z => h (Or.inr (Or.inl z))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inl z)))),
        Classical.byContradiction (fun z => h (Or.inr (Or.inr (Or.inr (Or.inl z))))),
        fun z => h (Or.inl z)⟩
    have hRead (x : ℕ) (hx : Outside arena (count*(n+1)) x ∧ ¬ scratch x) : mem x = μ x :=
      hKeep x hx.1 hx.2
    have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
      intro t ht
      rw [length_powList] at ht
      exact hRead _ (hStatic _ (Or.inl (dictionarySchedule_mem ht))))
    have hSearch (t : ℕ) (ht : t < levels) : mem (powers+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inl (dictionarySchedule_mem ht))))).trans (hPowSearch t ht)
    have h2 (t : ℕ) (ht : t < n) : mem (p2+t) = ((2^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem ht)))))).trans (hData2 t ht)
    have h4 (t : ℕ) (ht : t < n) : mem (p4+t) = ((4^t : ℕ) : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem ht))))))).trans (hData4 t ht)
    have hOffsets' (c : Fin (blocks+1)) :
        mem (offsets+c.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get c : ℤ) :=
      (hRead _ (hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionarySchedule_mem c.isLt)))))))).trans
        (hOffsets c)
    have hNK := Nat.mul_le_mul_left n (show k+1 ≤ n by omega)
    rw [Nat.mul_add,Nat.mul_one] at hNK
    have hF (x : ℕ) (hx : ¬ Outside fLimits n x) : ¬ Outside fiberLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside fLimits <;> omega (config := { splitDisjunctions := false })
    have hO (x : ℕ) (hx : ¬ Outside oLimits n x) : ¬ Outside outputLimits (n*n) x := by
      intro h
      apply hx
      rcases h with h|h <;> unfold Outside oLimits <;> omega (config := { splitDisjunctions := false })
    have hFL' (j : Fin n) : mem (fLimits+j.val) =
        ((if j ∈ processed then 5 else (Function.update radix i 1) j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (hF _ (dictionarySchedule_mem j.isLt))))))))
      rw [hRead _ hh]
      simpa only [fLimits,processed,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hFL i j
    have hOL' (j : Fin n) : mem (oLimits+j.val) =
        ((if j ∈ insert i processed then 5 else radix j : ℕ) : ℤ) := by
      have hh := hStatic _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl (hO _ (dictionarySchedule_mem j.isLt)))))))))
      rw [hRead _ hh]
      rw [← selectorHighDictionaryProcessed_succ i]
      simpa only [oLimits,i,selectorHighDictionaryProcessed,Finset.mem_filter,Finset.mem_univ,true_and]
        using hOL i j
    have hCtxKeep (t : ℕ) (ht : t < 2) := hStatic (ctx+t)
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dictionarySchedule_mem ht))))))))
    have hCtxLive : keep ctx ∧ keep (ctx+1) :=
      ⟨hNotScratch ctx (by simpa using (hCtxKeep 0 (by decide)).2),
        hNotScratch _ (hCtxKeep 1 (by decide)).2⟩
    have hContext' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
      ⟨(hRead _ (by simpa using hCtxKeep 0 (by decide))).trans hContext.1,
        (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
    have hSrcWidth := Nat.mul_le_mul_left count (show k+1 ≤ n+1 by omega)
    have hDstWidth := Nat.mul_le_mul_left count (show k+2 ≤ n+1 by omega)
    rw [Nat.mul_add,Nat.mul_one] at hSrcWidth
    rw [show k+2 = k+1+1 by rfl,Nat.mul_add,Nat.mul_one] at hDstWidth
    have hSrcFit : src+count ≤ fr := by dsimp [src]; omega (config := { splitDisjunctions := false })
    have hDstFit : dst+count ≤ fr := by dsimp [dst]; omega (config := { splitDisjunctions := false })
    have hInput' (j : Fin count) : mem (src+j.val) =
        selectorHighDictionaryStageValue sites cap normal raw k (ranking.symm j) := by
      simpa only [src,value,dif_pos j.isLt,Fin.eta] using hInput j.val j.isLt
    have hSrcKeep (j : ℕ) (hj : j < count) : keep (src+j) := by
      apply hNotScratch
      intro hS
      have h := hScratch _ hS
      rcases h with h|h <;> dsimp [src] at h <;> omega (config := { splitDisjunctions := false })
    have hMagnitude (j : ℕ) (hj : j < count) : |mem (src+j)| ≤ B*3^n := by
      rw [hInput' ⟨j,hj⟩]
      unfold selectorHighDictionaryStageValue
      split
      · refine (selectorHighDictionaryCanonicalValue_abs_le normal raw B hB hRaw _ _).trans ?_
        apply mul_le_mul_of_nonneg_left _ hB
        have hCard := Finset.card_le_univ (selectorHighDictionaryProcessed n k)
        exact pow_le_pow_right₀ (by decide) (by simpa only [Fintype.card_fin] using hCard)
      · rw [abs_zero]
        exact mul_nonneg hB (by positivity)
    have hStageWord : 3*(B*3^n) ≤ lim.word := by
      rw [pow_succ] at hWord
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hWord
    have hKeyFits (j : Fin count) :
        let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
        key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits := by
      dsimp only
      obtain ⟨h1,h2,h3,h4⟩ := selectorHighDictionarySchedule_keyBounds sites cap (ranking.symm j)
      have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) hBits
      exact ⟨h1.trans hV,h2.trans hV,h3.trans_le hPow,h4.trans_le hPow⟩
    have hPlanRun := selectorHighCappedDictionaryPlanSweep_meets (d := d+2) (μ := mem)
      (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      hPlan hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm
      hq hMerge hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup
      (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4
      hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
      hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
      hLabelsMask hDecodedMask hDecodedLabels h2 h4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst
      hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys
      hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff
      (hSrcFit.trans hFrSpace) (by dsimp [fLimits]; omega (config := { splitDisjunctions := false }))
      (by dsimp [oLimits]; omega (config := { splitDisjunctions := false })) hFL' hOL' hOffsets'
      hMarks hMaps (hExpanded.trans hFrSpace) hRM hRP hMP hScratchPlan (by
        intro x hx
        apply hNotScratch
        apply (hStatic x ?_).2
        rcases hx with h|h|h|h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hF x h))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hO x h)))))))) hKeyFits
    have hStageRun := selectorHighDictionaryPlannedLayer_meets (d := d+1) (μ := mem) (V := V)
      (dst := dst) (ctx := ctx) (src := src) (fiberLimits := fLimits) (outputLimits := oLimits)
      (pPlan := pPlan) (levels := levels) (offsets := offsets) (powers := powers) (slot := slot)
      (p2 := p2) (p4 := p4) (fr := fr) (bits := bits) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (keys := keys)
      (rows := rows) (marks := marks) (maps := maps) (expanded := expanded)
      (normal i) (B*3^n) sites cap i processed radix (fun j => selectorHighDictionaryRawRadix_le (normal j))
      keep (hStageCode _) (hPackedCode _) hTilePack (hLayerCode _) (hGuardCode _) (hJobCode _)
      hFill (hFiberCode _) (hCoordCode _) (by omega) hSpace (by omega) hStageWord hFrSpace hCtx
      hCtxLive hContext' hDst hMarks hMaps hExpanded hSrcFit hDstFit
      (by simpa only [Nat.mul_comm] using hEC) (by simpa only [Nat.mul_comm] using hEM)
      (by change Apart expanded (count*5) rows (5*count); rw [Nat.mul_comm count 5]; exact hER)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using dictionarySchedule_subApart hEA hSrcWidth)
      (by simpa only [Nat.mul_comm] using hEP)
      (by simpa only [Nat.mul_comm (5 : ℕ) count] using (dictionarySchedule_subApart hEA hDstWidth).symm)
      (dictionarySchedule_subApart hPA hDstWidth).symm (fun j hj => ⟨hSrcKeep j hj,hMagnitude j hj⟩)
      (by
        intro x hx
        simp only [selectorHighDictionaryPlanRowArgs,List.mem_cons,List.not_mem_nil,or_false] at hx
        have hF' : fLimits+n ≤ fr := by dsimp [fLimits]; omega (config := { splitDisjunctions := false })
        have hO' : oLimits+n ≤ fr := by dsimp [oLimits]; omega (config := { splitDisjunctions := false })
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
          rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | assumption | omega (config := { splitDisjunctions := false }))
      (by
        refine hPlanRun.mono le_rfl ?_
        rintro _ out ⟨hRecords,hMarksMaps,hFrame⟩
        refine ⟨?_,?_,hFrame⟩
        · intro j a
          exact hRecords j a
        · intro j
          obtain ⟨hm',hp'⟩ := hMarksMaps j
          constructor
          · have hr : ∀ j, (Function.update radix i 1) j ≤ 4 := by
              intro j
              by_cases h : j = i
              · subst j
                simp
              · simpa only [Function.update_of_ne h] using selectorHighDictionaryRawRadix_le (normal j)
            by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap processed (Function.update radix i 1) hr)
            · rw [if_pos h] at hm' ⊢
              exact hm'
            · rw [if_neg h] at hm' ⊢
              exact hm'
          · by_cases h : ranking.symm j ∈ Set.range
              (selectorHighDictionaryLayerEmbedding sites cap (insert i processed) radix
                (fun j => selectorHighDictionaryRawRadix_le (normal j)))
            · rw [if_pos h] at hp' ⊢
              exact hp'
            · rw [if_neg h] at hp' ⊢
              exact hp')
    have hProg : pStage (normal i) = (if k < cut then pStage firstNormal else pStage (!firstNormal)) := by
      by_cases h : k < cut <;> simp [normal,i,h]
    rw [hProg,← selectorHighDictionaryPlannedLayerTime_eq] at hStageRun
    refine hStageRun.mono le_rfl ?_
    rintro _ out ⟨hOutput,hFrame⟩
    refine ⟨?_,?_⟩
    · intro j hj
      have h := selectorHighDictionaryStageValue_from_ranked_reads sites cap normal raw i src mem hInput' ⟨j,hj⟩
      simpa only [value,dif_pos hj,dst,i] using (hOutput ⟨j,hj⟩).trans h
    · intro x hx hS
      apply hFrame x ?_ (hNotScratch x hS) ?_ hx
      · exact not_le.mp (fun h => hS (Or.inl (Or.inl h)))
      · have hh : Outside expanded (5*count) x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr h)))))
        simpa only [Nat.mul_comm (5 : ℕ) count] using hh
  · rintro ret out ⟨hRet,hData,hFrame⟩
    refine ⟨hRet,?_,hFrame⟩
    intro j
    have h := hData n le_rfl j.val j.isLt
    simpa only [value,dif_pos j.isLt,Fin.eta,selectorHighDictionaryStageValue_final] using h

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare both orientation-specific limit slabs once, then run the
checked concrete dictionary coordinate schedule. -/
def selectorHighPreparedDictionaryScheduleBody (pLimit pRun : ℕ) : Stmt :=
  .call pLimit [v 18,v 20,v 0,v 25,v 26] 27 ;;
  .call pRun [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 13,v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23,v 24,v 25] 0

private theorem dictionaryLimitInside {base len i : ℕ} (h : i < len) :
    ¬ Outside base len (base+i) := by
  rintro (h'|h') <;> omega

set_option maxRecDepth 1800 in
set_option maxHeartbeats 4200000 in
open Classical in
theorem selectorHighPreparedDictionarySchedule_meets {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pRun pLimit pNormal pOpposite pSlabNormal pSlabOpposite pNormalRow pOppositeRow pPlan pRow pRanked pRecord pMark pMap pClass pTest pPointer pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut V : ℕ} {μ : ℕ → ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (firstNormal : Bool) (pStage pPacked pLayer pGuard pJob pFiber pCoord : Bool → ℕ)
    (pTilePack pFill : ℕ)
    (he : P[entry]? = some (selectorHighPreparedDictionaryScheduleBody pLimit pRun))
    (hRun : P[pRun]? = some (selectorHighDictionaryScheduleBody (pStage firstNormal) (pStage (!firstNormal))))
    (hLimit : P[pLimit]? = some (selectorHighDictionaryOrientedLimitTablesBody pNormal pOpposite))
    (hNormal : P[pNormal]? = some (selectorHighDictionaryLimitTablesBody pSlabNormal))
    (hOpposite : P[pOpposite]? = some (selectorHighDictionaryLimitTablesBody pSlabOpposite))
    (hNormalSlab : P[pSlabNormal]? = some (selectorHighDictionaryLimitSlabBody pNormalRow))
    (hOppositeSlab : P[pSlabOpposite]? = some (selectorHighDictionaryLimitSlabBody pOppositeRow))
    (hNormalRow : P[pNormalRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3))
    (hOppositeRow : P[pOppositeRow]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4))
    (hStageCode : ∀ b, P[pStage b]? = some (selectorHighDictionaryPlannedLayerBody pPlan (pPacked b)))
    (hPackedCode : ∀ b, P[pPacked b]? = some (selectorHighDictionaryPackedLayerBody (pLayer b) pTilePack))
    (hLayerCode : ∀ b, P[pLayer b]? = some (walshDenseSweepBody (pGuard b)))
    (hGuardCode : ∀ b, P[pGuard b]? = some (selectorHighDictionaryGuardedJobBody (pJob b) pFill))
    (hJobCode : ∀ b, P[pJob b]? = some (selectorHighDictionaryLayerJobBody b (pFiber b)))
    (hFiberCode : ∀ b, P[pFiber b]? = some (if b then selectorHighNormalFiberBody (pCoord b)
      else selectorHighOppositeFiberBody (pCoord b)))
    (hCoordCode : ∀ b, P[pCoord b]? = some
      (if b then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody))
    (hTilePack : P[pTilePack]? = some selectorPackTileOperandBody)
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hPlan : P[pPlan]? = some (selectorHighDictionaryPlanSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighDictionaryPlanRowBody pRanked pMark pMap))
    (hRanked : P[pRanked]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
    (hMark : P[pMark]? = some (selectorHighDictionaryMarkBody pClass))
    (hMap : P[pMap]? = some (selectorHighDictionaryGuardedPackBody pClass pPointer))
    (hClass : P[pClass]? = some (selectorHighOwnerScanBody pTest))
    (hTest : P[pTest]? = some selectorHighDictionaryDigitAcceptBody)
    (hPointer : P[pPointer]? = some selectorHighDictionaryPackPointerBody)
    (hl : P[pLocate]? = some (selectorHighZetaBlockLocateBody pLookup))
    (hLookup : P[pLookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hd : P[pDecode]? = some (selectorHighZetaDecodeKeyBody pDigit pMerge))
    (hDecode : P[pDigit]? = some (selectorHighOwnerCatalogDecodeBody pDiv))
    (hDigit : P[pDiv]? = some (selectorHighOwnerCatalogDigitBody pMod))
    (hDiv : P[pMod]? = some (selectorNatDivmodBody pQuot pRank))
    (hm : P[pQuot]? = some emodBody)
    (hq : P[pRank]? = some exactQuotientBody)
    (hMerge : P[pMerge]? = some selectorHighZetaParentDigitsBody)
    (hLinkRow : P[pLinkRow]? = some (selectorHighDictionaryRecordAdapterBody pRecord))
    (hRecord : P[pRecord]? = some (selectorHighDictionaryRecordBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+11 < lim.depth) (hSlot : slot < lim.space)
    (hPowers : powers+levels ≤ lim.space) (hLevels : (levels : ℤ) ≤ lim.word)
    (hBinary : 2^Fintype.card (Fin n)+1 < 2^levels)
    (hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr)
    (hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr)
    (hRadix2 : Emod.Pre lim 2 V fr) (hRadix4 : Emod.Pre lim 4 V fr)
    (hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPow : Seg μ powers (powList 2 bits)) (hRegion : powers+bits ≤ fr)
    (hPlaces2Fit : p2+n ≤ fr) (hPlaces4Fit : p4+n ≤ fr)
    (hMaskTapeFit : maskTape+n ≤ fr) (hLabelTapeFit : labelTape+n ≤ fr) (hDecoded : decoded+n ≤ fr)
    (hMaskPowers : Apart maskTape n powers bits) (hLabelsPowers : Apart labelTape n powers bits)
    (hMaskPlaces2 : Apart maskTape n p2 n) (hMaskPlaces4 : Apart maskTape n p4 n)
    (hLabelsPlaces4 : Apart labelTape n p4 n) (hLabelsMask : Apart labelTape n maskTape n)
    (hDecodedMask : Apart decoded n maskTape n) (hDecodedLabels : Apart decoded n labelTape n)
    (hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ))
    (hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ))
    (hSlotPow : Outside powers bits slot) (hSlotP2 : Outside p2 n slot) (hSlotP4 : Outside p4 n slot)
    (hMask : mask+n ≤ lim.space) (hDigits : digits+n+1 ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hFiberLimits : fiberLimits+n*n ≤ fr) (hOutputLimits : outputLimits+n*n ≤ fr)
    (hCtx : ctx+2 ≤ fr) (hCut : cut ≤ n)
    (hLimitApart : Apart fiberLimits (n*n) outputLimits (n*n))
    (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ)) :
    let count := ∑ c, alignedMaskBlockSize sites cap c
    let blocks := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let normal := fun i : Fin n => if i.val < cut then firstNormal else !firstNormal
    let radix := fun i => selectorHighDictionaryRawRadix (normal i)
    let planScratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    let scratch := fun x => planScratch x ∨ ¬ Outside rows (5*count) x ∨
      ¬ Outside marks count x ∨ ¬ Outside maps count x ∨ ¬ Outside expanded (5*count) x
    ∀ raw : (∀ i, Fin (radix i)) → ℤ, ∀ B : ℤ, 0 ≤ B → (∀ w, |raw w| ≤ B) →
    B*3^(n+1) ≤ lim.word →
    arena+count*(n+1) ≤ fr → marks+count ≤ fr → maps+count ≤ fr → expanded+5*count ≤ fr →
    Apart rows (5*count) marks count → Apart rows (5*count) maps count → Apart marks count maps count →
    Apart expanded (5*count) rows (5*count) → Apart expanded (5*count) marks count →
    Apart expanded (5*count) maps count → Apart expanded (5*count) ctx 2 →
    Apart expanded (5*count) arena (count*(n+1)) → Apart maps count arena (count*(n+1)) →
    (∀ x, planScratch x → Outside rows (5*count) x ∧ Outside marks count x ∧ Outside maps count x) →
    (∀ x, scratch x → Outside arena (count*(n+1)) x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena (count*(n+1)) x ∧ ¬ scratch x) →
    (∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (blocks+1) x ∨
      ¬ Outside ctx 2 x ∨ ¬ Outside arena count x) →
      Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) →
    4^n ≤ V → 2*n+1 ≤ bits →
    (∀ j : Fin count, μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j)) →
    Meets lim P entry d
      (selectorHighDictionaryScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
        maskTape labelTape decoded mask digits keys arena fiberLimits rows outputLimits
        marks maps expanded ctx cut ++ [(firstNormal.toNat : ℤ)]) μ
      (selectorHighDictionaryOrientedLimitTablesTime n+selectorHighDictionaryScheduleTime n count levels V bits+60)
      (fun ret out => ret = 0 ∧
        (∀ j : Fin count, out (arena+count*n+j.val) =
          selectorHighDictionaryCanonicalValue normal raw Finset.univ (ranking.symm j).val) ∧
        ∀ x, Outside arena (count*(n+1)) x → ¬ scratch x →
          Outside fiberLimits (n*n) x → Outside outputLimits (n*n) x → out x = μ x) := by
  intro count blocks ranking normal radix planScratch scratch raw B hB hRaw hWord hArena hMarks
    hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hLimitKeep hV hBits hInitial
  have hSpace := hRadix4.space
  have hFrSpace : fr ≤ lim.space := (Nat.le_add_right fr _).trans hRadix4.free
  have hMode : (firstNormal.toNat : ℤ) ≤ lim.word := by
    cases firstNormal <;> simp <;> omega (config := { splitDisjunctions := false })
  have hNV : (n : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCutWord : (cut : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hCount : (count : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hBlockWord : (blocks : ℤ) ≤ lim.word := by omega (config := { splitDisjunctions := false })
  have hOff' : offsets+(blocks+1) ≤ fr := hOff
  have hOffWord : (offsets : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr ((Nat.le_add_right offsets (blocks+1)).trans (hOff'.trans hFrSpace))).trans hSpace
  have hLimitRun := selectorHighDictionaryOrientedLimitTables_meets (d := d+1) (μ := μ)
    firstNormal hLimit hNormal hOpposite hNormalSlab hOppositeSlab hNormalRow hOppositeRow
    (by omega) (hFiberLimits.trans hFrSpace) (hOutputLimits.trans hFrSpace) hLimitApart hCut hSpace (by omega)
  apply Meets.of_body he
  unfold selectorHighPreparedDictionaryScheduleBody
  light_call hLimitRun using selectorHighDictionaryScheduleArgs with ret mem hPost
  obtain ⟨_,hFiber,hOutput,hKeep⟩ := hPost
  have hRead (x : ℕ) (hx : Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x) : mem x = μ x :=
    hKeep x hx
  have hSearch (i : ℕ) (hi : i < levels) : mem (powers+i) = ((2^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inl (dictionaryLimitInside hi))))).trans (hPowSearch i hi)
  have hPow' : Seg mem powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact hRead _ (hLimitKeep _ (Or.inl (dictionaryLimitInside hi))))
  have hData2' (i : ℕ) (hi : i < n) : mem (p2+i) = ((2^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi)))))).trans (hData2 i hi)
  have hData4' (i : ℕ) (hi : i < n) : mem (p4+i) = ((4^i : ℕ) : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi))))))).trans (hData4 i hi)
  have hOffsets' (j : Fin (blocks+1)) :
      mem (offsets+j.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get j : ℤ) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside j.isLt)))))))).trans
      (hOffsets j)
  have hCtxKeep (i : ℕ) (hi : i < 2) :=
    hLimitKeep (ctx+i) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dictionaryLimitInside hi)))))))
  have hCtx' : mem ctx = (rows : ℤ) ∧ mem (ctx+1) = (marks : ℤ) :=
    ⟨(hRead _ (by simpa only [Nat.add_zero] using hCtxKeep 0 (by decide))).trans hContext.1,
      (hRead _ (hCtxKeep 1 (by decide))).trans hContext.2⟩
  have hFiber' (k j : Fin n) : mem (fiberLimits+n*k.val+j.val) =
      ((if j.val < k.val then 5 else (Function.update radix k 1) j : ℕ) : ℤ) := by
    rw [hFiber k.val k.isLt j.val j.isLt]
    by_cases hlt : j.val < k.val
    · simp [selectorHighDictionaryOrientedDigitLimit,hlt]
    · by_cases he : j = k
      · subst j
        simp [selectorHighDictionaryOrientedDigitLimit]
      · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
        simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,Function.update_of_ne he,
          selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
  have hOutput' (k j : Fin n) : mem (outputLimits+n*k.val+j.val) =
      ((if j.val < k.val+1 then 5 else radix j : ℕ) : ℤ) := by
    rw [hOutput k.val k.isLt j.val j.isLt]
    by_cases hlt : j.val < k.val
    · have hnext : j.val < k.val+1 := by omega (config := { splitDisjunctions := false })
      simp [selectorHighDictionaryOrientedDigitLimit,hlt,hnext]
    · by_cases he : j = k
      · subst j
        simp [selectorHighDictionaryOrientedDigitLimit]
      · have hn : j.val ≠ k.val := fun h => he (Fin.ext h)
        have hnext : ¬ j.val < k.val+1 :=
          Nat.not_lt.mpr (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hn)))
        simp [selectorHighDictionaryOrientedDigitLimit,hlt,hn,hnext,
          selectorHighDictionaryLimitNormal,radix,selectorHighDictionaryRawRadix,normal]
  have hInitial' (j : Fin count) : mem (arena+j.val) =
      selectorHighDictionaryStageValue sites cap normal raw 0 (ranking.symm j) :=
    (hRead _ (hLimitKeep _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (dictionaryLimitInside j.isLt))))))))).trans (hInitial j)
  have hActual := selectorHighCappedDictionarySchedule_meets (d := d+1) (μ := mem)
    (arena := arena) (fiberLimits := fiberLimits) (outputLimits := outputLimits)
    (ctx := ctx) (cut := cut) (levels := levels) (bits := bits) (expanded := expanded)
    sites cap firstNormal pStage pPacked pLayer pGuard pJob pFiber pCoord pTilePack pFill hRun
    hStageCode hPackedCode hLayerCode hGuardCode hJobCode hFiberCode hCoordCode hTilePack hFill hPlan
    hRow hRanked hMark hMap hClass hTest hPointer hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge
    hLinkRow hRecord hChildren hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega)
    hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word
    hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers
    hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels
    hData2' hData4' hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep
    hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff
    hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets'
    hFiberLimits hOutputLimits hCtx hCutWord hCtx'
    raw B hB hRaw hWord hArena hMarks hMaps hExpanded hRM hRP hMP hER hEM hEP hEC hEA hPA
    hScratchPlan hScratch hStatic hFiber' hOutput' hV hBits hInitial'
  have hCountSum : (∑ c, (alignedMaskBlockSize sites cap c : ℤ)) ≤ lim.word := by
    simpa [count] using hCount
  refine Ends.callTo hActual ?_
    (by light_side [selectorHighDictionaryScheduleArgs,count,blocks]) (by omega)
    (by light_time [count])
  rintro ret' out ⟨hRet,hDict,hFrame⟩
  exact ⟨hRet,hDict,fun x hA hS hF hO => (hFrame x hA hS).trans (hRead x ⟨hF,hO⟩)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorHighSeededDictionaryLocalArgs (offset count : ℕ) : List Expr :=
  (List.range count).map fun i => v (offset+i)

/-- Run the powered seed, build the two full-width place tables, then
run the prepared dictionary sweep. The seed and sweep ABIs occupy
consecutive, read-only local slots. -/
def selectorHighSeededDictionaryEntryBody (pSeed pPow pSweep : ℕ) : Stmt :=
  .call pSeed (selectorHighSeededDictionaryLocalArgs 0 21) 48 ;;
  .call pPow [v 28,v 21,k 2] 48 ;;
  .call pPow [v 29,v 21,k 4] 48 ;;
  .call pSweep (selectorHighSeededDictionaryLocalArgs 21 27) 0














end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The observation header is followed by two consecutive 48-word
seeded dictionary invocations. Slots 4 and 5 are return scratch. -/
def oracleLightHighSeededDictionaryPairBody (pLeft pRight pObserve : ℕ) : Stmt :=
  oracleLightHighDictionaryPairBody pLeft pRight pObserve
    (selectorHighSeededDictionaryLocalArgs 7 48) (selectorHighSeededDictionaryLocalArgs 55 48)

def oracleLightHighSeededDictionaryPairArgs (count dst ctx : ℕ) (left right : List ℤ) : List ℤ :=
  [(count : ℤ),dst,ctx,0,0,0,0]++left++right









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Produce the observation array once, then consume it directly in the
existing scaled seed and zeta worker. The 13-word zeta frame precedes
the 103-word seeded pair frame. -/
def oracleLightHighSeededZetaBody (pPair pZeta : ℕ) : Stmt :=
  .call pPair (selectorHighSeededDictionaryLocalArgs 13 103) 116 ;;
  .call pZeta (selectorHighSeededDictionaryLocalArgs 0 13) 0







/-- The four backing regions read by the scaled seed and the zeta passes. -/
def oracleLightHighSeededZetaBacking (powers bits orders count links linkLen zeroCell z : ℕ) : Prop :=
  ¬ Outside powers bits z ∨ ¬ Outside orders count z ∨ ¬ Outside links linkLen z ∨ z = zeroCell




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open scoped Matrix
open APSP.PriceCertificate (binaryLocatorIndex binaryLocatorGood goodRestriction)


/-- Combine the signed contributions before calling the exact quotient
routine on the nonnegative scaled result. -/
def selectorTranslatedNormalizeBody (pQuot : ℕ) : Stmt :=
  .call pQuot [v 0 +' v 1,v 2,v 3,v 4] 0

theorem selectorTranslatedNormalize_meets
    {lim : Limits} {P : Program} {entry pQuot d scale powers bits expected : ℕ}
    {μ : ℕ → ℤ} {low high : ℤ}
    (he : P[entry]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d < lim.depth)
    (hScale : 0 < scale) (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (scale : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLow : |low| ≤ lim.word) (hHigh : |high| ≤ lim.word)
    (hSum : low+high = (scale : ℤ)*expected) :
    Meets lim P entry d [low,high,scale,powers,bits] μ (exactQuotientTime bits+25)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hUpper : (expected : ℤ) ≤ (2 : ℤ)^bits := by exact_mod_cast hExpected.le
  have hProduct : (scale : ℤ)*(expected : ℤ) ≤ lim.word :=
    (mul_le_mul_of_nonneg_left hUpper (by positivity)).trans hWord
  have hNonneg : 0 ≤ (scale : ℤ)*(expected : ℤ) := by positivity
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : (scale : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := exactQuotient_meets (d := d+1) (quotient := expected)
    hq hScale hExpected hPowers hFit hSpace hWord
  apply Meets.of_body he
  unfold selectorTranslatedNormalizeBody
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)

/-- Normalize the two numerator slots produced by the selector paths. -/
def selectorTranslatedNormalizeLoadBody (pNormalize : ℕ) : Stmt :=
  .call pNormalize [M (v 0),M (v 1),v 2,v 3,v 4] 0


/-- Run both selector paths for a shared request descriptor and
normalize the returned numerators. -/
def selectorTranslatedRequestBody (pLow pHigh pNormalize : ℕ) : Stmt :=
  .call pLow [v 0] 5 ;;
  .call pHigh [v 0] 6 ;;
  .call pNormalize [v 5,v 6,v 1,v 2,v 3] 0


/-- Sum the signed partial numerators of the scheduled runs. -/
def selectorTranslatedRunSumBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 1) (.set 3 (v 3 +' M (v 0 +' v 4))) ;;
  .set 0 (v 3)

def selectorTranslatedRunSumTime (count : ℕ) : ℕ := 36*count+25

theorem selectorTranslatedRunSum_meets
    {lim : Limits} {P : Program} {d entry base count : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorTranslatedRunSumBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hfit : base+count ≤ lim.space)
    (hacc : (∑ j ∈ Finset.range count, |μ (base+j)|) ≤ lim.word) :
    Meets lim P entry d [base,count] μ (selectorTranslatedRunSumTime count) (fun ret mem =>
      ret = ∑ j ∈ Finset.range count, μ (base+j) ∧ mem = μ) := by
  let term (j : ℕ) := μ (base+j)
  let sum (j : ℕ) := ∑ i ∈ Finset.range j, term i
  have hsum (j : ℕ) (hj : j ≤ count) : |sum j| ≤ lim.word :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr hj) (fun i _ _ => abs_nonneg (term i))).trans hacc)
  have hterm (j : ℕ) (hj : j < count) : |term j| ≤ lim.word :=
    (Finset.single_le_sum (fun i _ => abs_nonneg (term i)) (Finset.mem_range.mpr hj)).trans hacc
  have hcount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [base,count,0,sum j,j],μ⟩
  unfold selectorTranslatedRunSumBody selectorTranslatedRunSumTime
  light_set (0 : ℤ)
  refine Ends.next (36*count+10)
    ((Ends.for (Q := Inv count) Inv count 26 ?_ ?_ ?_ ?_ hcount ?_).mono le_rfl ?_)
    (by light_time)
  · simp [Inv, sum, update_frame_setLocal]
  · intro j σ hj _ hInv
    subst σ
    have hL : ((base : ℤ)+(j : ℤ)).toNat = base+j := by omega
    have hstep : sum (j+1) = sum j + μ (base+j) := Finset.sum_range_succ _ _
    have hsum0 := abs_le.mp (hsum j hj.le)
    have hsum1 := abs_le.mp (hsum (j+1) (by omega))
    have ht := abs_le.mp (hterm j hj)
    dsimp only [term] at ht
    light_set (sum (j+1)) using hstep,hL,term
    simp [Inv, update_frame_setLocal, setLocal]
  · intro _ _ h
    exact h
  · intro j σ _ _ h
    subst σ
    light_side
  · light_time
  · intro σ h
    subst σ
    have hw := abs_le.mp (hsum count le_rfl)
    exact Ends.setTo (sum count) ⟨rfl,rfl⟩ (by light_side) (by light_time)

/-- Finish a locator request from the two materialized numerator lists. -/
def selectorTranslatedRunFinishBody (pSum pNormalize : ℕ) : Stmt :=
  .call pSum [v 0,v 1] 7 ;;
  .call pSum [v 2,v 3] 8 ;;
  .call pNormalize [v 7,v 8,v 4,v 5,v 6] 0


/-- Flatten left translation, right translation, and signed-run ordinal
in the order consumed by the linear numerator scan. -/
def selectorTranslatedRunRank (left right runs : ℕ) :
    Fin left × Fin right × Fin runs ≃ Fin (left*(right*runs)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

theorem selectorTranslatedRunRank_val {left right runs : ℕ}
    (i : Fin left) (j : Fin right) (r : Fin runs) :
    (selectorTranslatedRunRank left right runs (i,j,r)).val =
      (i.val*right+j.val)*runs+r.val := by
  change r.val+runs*j.val+(right*runs)*i.val = _
  ring

theorem selectorTranslatedRunRank_sum {left right runs base : ℕ} {μ : ℕ → ℤ}
    (value : Fin left → Fin right → Fin runs → ℤ)
    (hPlaced : ∀ i j r, μ (base+(selectorTranslatedRunRank left right runs (i,j,r)).val) =
      value i j r) :
    (∑ t ∈ Finset.range (left*(right*runs)), μ (base+t)) =
      ∑ i, ∑ j, ∑ r, value i j r := by
  rw [← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ x : Fin left × Fin right × Fin runs, value x.1 x.2.1 x.2.2 := by
      symm
      exact Fintype.sum_equiv (selectorTranslatedRunRank left right runs)
        (fun x => value x.1 x.2.1 x.2.2) (fun t => μ (base+t.val))
        (fun x => (hPlaced x.1 x.2.1 x.2.2).symm)
    _ = _ := by simp only [Fintype.sum_prod_type]

/-- The run ordinal is its signed value shifted by the dimension. -/
theorem selectorTranslatedRunOrdinal_sum (dim : ℕ) (value : ℤ → ℤ) :
    (∑ r : Fin (2*dim+1), value ((r.val : ℤ)-dim)) =
      ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, value r := by
  apply Finset.sum_bij (fun r _ => (r.val : ℤ)-dim)
  · intro r _
    have hr := r.isLt
    exact Finset.mem_Icc.mpr (by omega)
  · intro a _ b _ hab
    exact Fin.ext (by omega)
  · intro r hr
    have hr' := Finset.mem_Icc.mp hr
    let i : Fin (2*dim+1) := ⟨(r+dim).toNat,by omega⟩
    exact ⟨i,Finset.mem_univ _,by dsimp [i]; omega⟩
  · intros
    rfl

/-- Materialize the producer's signed result for each packed run ordinal. -/
def selectorTranslatedRunProduceBody (pRun : ℕ) : Stmt :=
  .for 3 (v 0) (.call pRun [v 1,v 3] 4 ;; .store (v 2 +' v 3) (v 4)) ;;
  .set 0 (k 0)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open EndStatement

open APSP.PriceCertificate (binaryLocatorIndex)

private theorem highWalshQueryHalf_private_card {M k : ℕ}
    (Q : WalshBandBlock M k) (normal signs : Fin k → Bool) :
    (alignedBasePrivateSites (highWalshQueryHalf Q normal signs)).card = M := by
  classical
  rw [alignedBasePrivateSites,Finset.card_filter,← (binaryLocatorIndex M k Q).sum_comp,
    Fintype.sum_sum_type]
  simp [highWalshQueryHalf,Function.comp_apply]

/-- The dictionary layouts only permute the coordinates. Every signed run
therefore uses the same private count and the same ordinary baseline. -/
theorem highWalshQuery_sharedCounts {I : Type} [Fintype I] {M k : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (QL QR : WalshBandBlock M k) (normalL normalR signsL signsR : Fin k → Bool) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    Fintype.card (alignedBasePrivateSites query) = 2*M ∧ (ordinaryLeafSites query).card = 2*k := by
  classical
  intro query
  have hPrivate : (alignedBasePrivateSites query).card = 2*M := by
    rw [alignedBasePrivateSites,Finset.card_filter,← position.sum_comp,Fintype.sum_sum_type]
    simp only [query,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]
    rw [← Finset.card_filter,← Finset.card_filter]
    change (alignedBasePrivateSites (highWalshQueryHalf QL normalL signsL)).card+
      (alignedBasePrivateSites (highWalshQueryHalf QR normalR signsR)).card = 2*M
    rw [highWalshQueryHalf_private_card,highWalshQueryHalf_private_card]
    omega
  refine ⟨by simpa only [Fintype.card_coe] using hPrivate,?_⟩
  have hTotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (p := fun i => query i = none)
  have hOrd : (Finset.univ.filter fun i => ¬query i = none) = ordinaryLeafSites query := by
    ext i
    cases h : query i <;> simp [ordinaryLeafSites,h]
  rw [hOrd] at hTotal
  change (alignedBasePrivateSites query).card + (ordinaryLeafSites query).card = _ at hTotal
  rw [hPrivate,Finset.card_univ,Fintype.card_congr position.symm,Fintype.card_sum,Fintype.card_fin] at hTotal
  omega


open Classical in
/-- At the full-fold scalar cost, the routed descendant sum is exactly
the high part of the signed run consumed by the quotient. -/
theorem selectorHighSeededScatter_scalarRun
    {I : Type} [Fintype I] [DecidableEq I] {M k : ℕ}
    (position : (Fin (M+k) ⊕ Fin (M+k)) ≃ I)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin k → Bool) (cutoff : ℕ) (numerator : ℤ) :
    let query := Sum.elim (highWalshQueryHalf QL normalL signsL)
      (highWalshQueryHalf QR normalR signsR) ∘ position.symm
    let raw := fun word : I → Option (Bool × Bool) =>
      highWalshLeftDictionary left (word ∘ position) * highWalshRightDictionary right (word ∘ position)
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      (∑ u ∈ Finset.univ.filter
        (fun u : alignedBasePrivateSites query → Option (Bool × Bool) =>
          cutoff ≤ (ordinaryLeafSites u).card),
        raw ((alignedDescendantEquiv query).symm u).val) →
    numerator = (Nat.lcmUpto (2*M) : ℤ) *
      highRunNumerator (lowRunRawFactors (fun a b => left (a,b)) (fun a b => right (a,b))
        QL QR normalL normalR signsL signsR) cutoff := by
  intro query raw hNumerator
  rw [hNumerator]
  congr 1
  exact (highWalshDictionary_cutoff_reindex position query cutoff left right id).trans
    (highRunNumerator_observe_reindex position left right QL QR normalL normalR signsL signsR
      cutoff (AddMonoidHom.id ℤ)).symm



/-- The low list contains raw coefficients, whereas the high list already
uses the trial's LCM. Multiply the low sum once before the exact quotient. -/
def selectorTranslatedRunLCMFinishBody (pSum pNormalize : ℕ) : Stmt :=
  .call pSum [v 0,v 1] 7 ;;
  .call pSum [v 2,v 3] 8 ;;
  .call pNormalize [v 9 *' v 7,v 8,v 4,v 5,v 6] 0

theorem selectorTranslatedRunLCMFinish_meets
    {lim : Limits} {P : Program} {entry pSum pNormalize pQuot d : ℕ}
    {lo ln hi hn H scale powers bits expected : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hNorm : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hScale : 0 < scale)
    (hExpected : expected < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hLo : lo+ln ≤ lim.space) (hHi : hi+hn ≤ lim.space)
    (hLowAbs : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, |μ (lo+j)|) ≤ lim.word)
    (hHighAbs : (∑ j ∈ Finset.range hn, |μ (hi+j)|) ≤ lim.word)
    (hSum : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, μ (lo+j))+
      (∑ j ∈ Finset.range hn, μ (hi+j)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*expected) :
    Meets lim P entry d [lo,ln,hi,hn,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,0,0,Nat.lcmUpto H] μ
      (selectorTranslatedRunSumTime ln+selectorTranslatedRunSumTime hn+exactQuotientTime bits+110)
      (fun ret out => ret = (expected : ℤ) ∧ out = μ) := by
  have hLcm : (1 : ℤ) ≤ Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
  have hAbs₀ : 0 ≤ ∑ j ∈ Finset.range ln, |μ (lo+j)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hRawLow := (le_mul_of_one_le_left hAbs₀ hLcm).trans hLowAbs
  have hLow : |(Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range ln, μ (lo+j))| ≤ lim.word := by
    rw [abs_mul,abs_of_nonneg (by omega : (0 : ℤ) ≤ Nat.lcmUpto H)]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by omega)).trans hLowAbs
  have hHigh := (Finset.abs_sum_le_sum_abs _ _).trans hHighAbs
  have hPower : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hScaleWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPower).trans hWord
  have hRunL := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hLo hRawLow
  have hRunH := selectorTranslatedRunSum_meets (d := d+1) hs hSpace hHi hHighAbs
  apply Meets.of_body he
  unfold selectorTranslatedRunLCMFinishBody
  light_call hRunL with low mid hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_call hRunH with high last hPost
  obtain ⟨rfl,rfl⟩ := hPost
  have hl := abs_le.mp hLow
  have hh := abs_le.mp hHigh
  have hCall := selectorTranslatedNormalize_meets (d := d+1) hNorm hq hDepth
    (Nat.mul_pos (Nat.lcmUpto_pos H) hScale) hExpected hPowers hFit hSpace hWord hLow hHigh hSum
  exact Ends.callTo hCall (by simp) (by light_side) (by omega) (by light_time)



/-- Scan and finish one pair of translated lists per block-major
request. A fixed power of the logarithmic list length fits the host
normalization slot uniformly in the prime phase. -/
theorem selectorTranslatedRunLCMFinish_fuel_le (degree bitScale : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (requests runs bits : ℕ) (phase : ℝ),
        requests ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
        runs ≤ (Nat.log 2 n+1)^degree → bits ≤ bitScale*(Nat.log 2 n+1) →
        ((requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110) : ℕ) : ℝ) ≤
          C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get
            ⟨2, by simp [APSP.PriceCertificate.savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  let δ : ℝ := 1/10^13
  let B : ℝ := 2/Real.log 2
  let K : ℕ := 240+29*bitScale
  have hδ : 0 < δ := by norm_num [δ]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hLog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop ((degree+1 : ℕ) : ℝ) hδ).eventuallyLE
  refine ⟨2*K*B^(degree+1),by positivity,?_⟩
  filter_upwards [hLog,Filter.eventually_ge_atTop (2 : ℕ)] with n hLog hn
  intro requests runs bits phase hRequests hRuns hBits
  let L := Nat.log 2 n+1
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnPos := zero_lt_one.trans_le hnR
  have hL : (L : ℝ) ≤ B*Real.log n := by
    have h := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L,B] at h ⊢
    exact h
  have hSmall : (Real.log n)^(degree+1) ≤ (n : ℝ)^δ := by
    apply (le_abs_self _).trans
    simpa only [Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hnPos.le δ)] using hLog
  have hPow : (L : ℝ)^(degree+1) ≤ B^(degree+1)*(n : ℝ)^δ := calc
    _ ≤ (B*Real.log n)^(degree+1) := pow_le_pow_left₀ (by positivity) hL _
    _ = B^(degree+1)*(Real.log n)^(degree+1) := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hSmall (by positivity)
  have hLone : 1 ≤ L := by unfold L; omega
  have hRun' : runs ≤ L^(degree+1) :=
    hRuns.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hL' : L ≤ L^(degree+1) := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by omega : 0 < L) (show 1 ≤ degree+1 by omega))
  have hBits' := hBits.trans (Nat.mul_le_mul_left bitScale hL')
  have hCost : 2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110 ≤ K*L^(degree+1) := by
    unfold selectorTranslatedRunSumTime exactQuotientTime K
    rw [Nat.add_mul,Nat.mul_assoc]
    have hOne := hLone.trans hL'
    have hScaled := Nat.mul_le_mul_left 29 hBits'
    omega
  have hRows := (Nat.cast_le (α := ℝ)).mpr hRequests
  have hRows' := hRows.trans (selectorWitnessBlockMajorRequests_le hn1)
  calc
    _ ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(K*((L : ℝ)^(degree+1))) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hRows' (by exact_mod_cast hCost) (Nat.cast_nonneg _) (by positivity)
    _ ≤ (2*(n : ℝ)^(3-fullFoldWitnessBlockExponent))*(K*(B^(degree+1)*(n : ℝ)^δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity)
    _ = (2*K*B^(degree+1))*(n : ℝ)^(3-fullFoldWitnessBlockExponent+δ) := by
      rw [Real.rpow_add hnPos]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) (by positivity)
      simp only [APSP.PriceCertificate.savedFullFoldPhaseSavings]
      norm_num [δ,fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Consume the request-major low and high slabs in block-major order and
publish the normalized count directly at the scratch result pointer. -/
def oracleLightTranslatedCountFinishBody (pFinish : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pFinish [v 2 +' (v 9 *' v 4),v 4,v 3 +' (v 9 *' v 4),v 4,v 5,v 6,v 7,k 0,k 0,v 8] 10 ;;
      .store (v 0 +' v 9) (v 10)) ;;
  .set 0 (v 1)

def oracleLightTranslatedCountFinishTime (requests runs bits : ℕ) : ℕ :=
  requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+20

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
theorem oracleLightTranslatedCountFinish_meets
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr lo hi runs H scale powers bits : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space) (_hRuns : runs ≤ lim.space)
    (hLo : lo+x.len*runs ≤ lim.space) (hHi : hi+x.len*runs ≤ lim.space)
    (hSepLo : Apart fr x.len lo (x.len*runs))
    (hSepHi : Apart fr x.len hi (x.len*runs))
    (hSepPowers : Apart fr x.len powers bits)
    (hLowAbs : ∀ i < x.len,
      (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, |μ (lo+i*runs+j)|) ≤ lim.word)
    (hHighAbs : ∀ i < x.len, (∑ j ∈ Finset.range runs, |μ (hi+i*runs+j)|) ≤ lim.word)
    (hSum : ∀ i < x.len,
      (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, μ (lo+i*runs+j))+
      (∑ j ∈ Finset.range runs, μ (hi+i*runs+j)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*
        (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i : ℤ))
    (hKept : Kept μ₀ μ fr) :
    Meets lim P entry d [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H] μ
      (oracleLightTranslatedCountFinishTime x.len runs bits)
      (foldedScratchOracleTask.Post x μ₀ fr) := by
  let value (i : ℕ) := blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC i
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, mem (fr+j) = value j) ∧ SameOutside μ mem fr i
  have hLen : (x.len : ℤ) ≤ lim.word := by omega
  have hPow : (1 : ℤ) ≤ (2 : ℤ)^bits := one_le_pow₀ (by norm_num)
  have hLcm : (1 : ℤ) ≤ Nat.lcmUpto H := by exact_mod_cast Nat.lcmUpto_pos H
  have hDivWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ) ≤ lim.word :=
    (le_mul_of_one_le_right (by positivity) hPow).trans hWord
  have hProbeWord : (2 : ℤ)^bits ≤ lim.word :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.mul_pos (Nat.lcmUpto_pos H) hScale)).trans hWord
  have hLcmWord : (Nat.lcmUpto H : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.le_mul_of_pos_right (Nat.lcmUpto H) hScale :
      (Nat.lcmUpto H : ℤ) ≤ ((Nat.lcmUpto H*scale : ℕ) : ℤ)).trans hDivWord
  have hPerRequest : 1+(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)+7 ≤
      2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175 := by omega
  have hLoopTime : x.len*(1+(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)+7)+1+5 ≤
      x.len*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+10 := by
    have hm := Nat.mul_le_mul_left x.len hPerRequest
    omega
  apply Meets.of_body he
  unfold oracleLightTranslatedCountFinishBody oracleLightTranslatedCountFinishTime
  refine Ends.next (x.len*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+175)+10)
    (Ends.forScratch [10] Inv x.len (2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+160)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩
      ?_ ?_ ?_ (by simp) (by simp) hLen ?_) ?_
  · intro i loc mem hi' hInv
    have hPrefix := Nat.mul_le_mul_right runs (Nat.succ_le_of_lt hi')
    rw [Nat.succ_mul] at hPrefix
    have hOff : ((i*runs : ℕ) : ℤ) ≤ lim.word := by omega
    have hLoEnd : lo+i*runs+runs ≤ lim.space := by omega
    have hHiEnd : hi+i*runs+runs ≤ lim.space := by omega
    have hLoRead (j : ℕ) (hj : j < runs) : mem (lo+i*runs+j) = μ (lo+i*runs+j) := by
      apply hInv.2
      unfold Apart at hSepLo
      unfold Outside
      omega
    have hHiRead (j : ℕ) (hj : j < runs) : mem (hi+i*runs+j) = μ (hi+i*runs+j) := by
      apply hInv.2
      unfold Apart at hSepHi
      unfold Outside
      omega
    have hPows := hPowers.congr (fun j hj => hInv.2 _ (by
      rw [show (powList 2 bits).length = bits by simp] at hj
      unfold Outside
      unfold Apart at hSepPowers
      omega))
    have hVal : value i < 2^bits :=
      (blockMajorModularCount_bounds x.n x.s x.p x.AB x.BC x.AC i).2.trans_lt hBlock
    have hValWord : (value i : ℤ) ≤ lim.word := by
      exact (by exact_mod_cast hVal.le : (value i : ℤ) ≤ (2 : ℤ)^bits).trans hProbeWord
    have hLowAbs' : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, |mem (lo+i*runs+j)|) ≤ lim.word := by
      rw [Finset.sum_congr rfl (fun j hj => congrArg abs (hLoRead j (Finset.mem_range.mp hj)))]
      exact hLowAbs i hi'
    have hHighAbs' : (∑ j ∈ Finset.range runs, |mem (hi+i*runs+j)|) ≤ lim.word := by
      rw [Finset.sum_congr rfl (fun j hj => congrArg abs (hHiRead j (Finset.mem_range.mp hj)))]
      exact hHighAbs i hi'
    have hSum' : (Nat.lcmUpto H : ℤ)*(∑ j ∈ Finset.range runs, mem (lo+i*runs+j))+
        (∑ j ∈ Finset.range runs, mem (hi+i*runs+j)) =
        ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(value i : ℤ) := by
      rw [Finset.sum_congr rfl (fun j hj => hLoRead j (Finset.mem_range.mp hj)),
        Finset.sum_congr rfl (fun j hj => hHiRead j (Finset.mem_range.mp hj))]
      exact hSum i hi'
    have hCall := selectorTranslatedRunLCMFinish_meets (d := d+1) hf hs hn hq (by omega)
      hScale hVal hPows hFit hSpace hWord hLoEnd hHiEnd hLowAbs' hHighAbs' hSum'
    light_call hCall using Nat.cast_add,Nat.cast_mul,hOff with ret out hPost
    obtain ⟨rfl,rfl⟩ := hPost
    refine Ends.storeTo (fr+i) (value i : ℤ) ?_ (by light_side [Nat.cast_add]) (by light_time)
    change Inv (i+1) (Function.update out (fr+i) (value i : ℤ))
    refine ⟨?_,?_⟩
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hEarlier
      · simp
      · rw [Function.update_of_ne (by omega)]
        exact hInv.1 j hEarlier
    · intro z hz
      unfold Outside at hz
      rw [Function.update_of_ne (by omega)]
      exact hInv.2 z (by unfold Outside; omega)
  · intro loc mem hDone
    refine Ends.setTo (x.len : ℤ) ?_ (by light_side) (by light_time)
    refine ⟨by simp,?_,?_⟩
    · intro i hi'
      have hi'' : i < x.len := by simpa only [upstreamCntList_length] using hi'
      simpa only [value,blockMajorModularCount_eq_cntOf,cntList,List.getElem_map,List.getElem_range] using
        hDone.1 i hi''
    · intro z hz
      exact (hDone.2 z (by unfold Outside; omega)).trans (hKept z hz)
  · intros
    light_side
  · simpa only [Expr.cost] using hLoopTime
  · omega

open Filter APSP.PriceCertificate in
/-- The exact output loop fits the same host phase as the per-request
normalizer, including the write to the oracle result. -/
theorem oracleLightTranslatedCountFinish_fuel_le (degree bitScale : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ (requests runs bits : ℕ) (phase : ℝ),
        requests ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
        runs ≤ (Nat.log 2 n+1)^degree → bits ≤ bitScale*(Nat.log 2 n+1) →
        (oracleLightTranslatedCountFinishTime requests runs bits : ℝ) ≤
          C*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
            ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
            fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)) := by
  obtain ⟨C,hC,hBudget⟩ := selectorTranslatedRunLCMFinish_fuel_le degree bitScale
  refine ⟨2*C+20,by positivity,?_⟩
  filter_upwards [hBudget,eventually_ge_atTop (1 : ℕ)] with n hBudget hn
  intro requests runs bits phase hRequests hRuns hBits
  let r := 3-(savedFullFoldPhaseSavings phase).get ⟨2, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+1/(2*10^12)
  have hr : 0 ≤ r := by
    dsimp [r,savedFullFoldPhaseSavings]
    norm_num [fullFoldWitnessBlockExponent,fullFoldWitnessPrimeRounds]
  have hOne := Real.one_le_rpow (by exact_mod_cast hn : (1 : ℝ) ≤ n) hr
  have h := hBudget requests runs bits phase hRequests hRuns hBits
  change _ ≤ C*(n : ℝ)^r at h
  change _ ≤ (2*C+20)*(n : ℝ)^r
  have hTime : oracleLightTranslatedCountFinishTime requests runs bits ≤
      2*(requests*(2*selectorTranslatedRunSumTime runs+exactQuotientTime bits+110))+20 := by
    unfold oracleLightTranslatedCountFinishTime
    rw [Nat.mul_left_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
  refine (Nat.cast_le.mpr hTime).trans ?_
  push_cast at h ⊢
  linarith only [h,hOne]

/-- Readiness of the input span suffices for the register-only sum
accumulator. The scan writes no heap cells. -/
theorem selectorTranslatedRunSum_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {σ out : State} {ready : Set ℤ}
    (h : Exec lim P d selectorTranslatedRunSumBody σ out t)
    (hInput : oracleLightDenseSpan ready (σ.loc 0) (σ.loc 1)) :
    ∃ final, OracleNativeInitializedExec lim P d selectorTranslatedRunSumBody σ out t ready final := by
  unfold selectorTranslatedRunSumBody at h ⊢
  cases h with | seq hZero hRest =>
  cases hZero with | set hZeroSafe =>
  cases hRest with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := a.loc 0 = σ.loc 0
  obtain ⟨final,hTrack,_,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := 0) (width := 0) (count := σ.loc 1)
    inv hLoop rfl (by decide)
    (by simp [inv,Function.update_of_ne]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hLoc hSub hi hEnd hLimit _ hRun
      cases hRun with | set hSafe =>
      change a.loc 0 = σ.loc 0 at hLoc
      have hRead := hSub (hInput (a.loc 4) hi hEnd)
      refine ⟨live,.set hSafe ?_,?_,?_,?_,?_⟩
      · simpa [OracleNativeExpressionReads,Expr.val,Op.eval,hLoc] using hRead
      · intro j hj hend; omega
      · simp
      · simpa using hLimit
      · simpa [inv,Function.update_of_ne] using hLoc)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.set hZeroSafe trivial) (.seq (.seq (.set hIndexSafe trivial) hTrack)
    (.set hReturnSafe trivial))⟩

theorem selectorTranslatedRunLCMFinish_initialized
    {lim : Limits} {P : Program} {d t pSum pNormalize pQuot : ℕ} {σ out : State} {ready : Set ℤ}
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorTranslatedRunLCMFinishBody pSum pNormalize) σ out t)
    (hLo : oracleLightDenseSpan ready (σ.loc 0) (σ.loc 1))
    (hHi : oracleLightDenseSpan ready (σ.loc 2) (σ.loc 3))
    (hPowers : oracleLightDenseSpan ready (σ.loc 5) (σ.loc 6)) :
    ∃ final, OracleNativeInitializedExec lim P d
      (selectorTranslatedRunLCMFinishBody pSum pNormalize) σ out t ready final := by
  unfold selectorTranslatedRunLCMFinishBody at h ⊢
  cases h with | seq hLow hRest =>
  cases hLow with | call hSafeL hGetL hDepthL hScanL =>
  rw [hs,Option.some.injEq] at hGetL
  cases hGetL
  obtain ⟨liveL,hTrackL⟩ := selectorTranslatedRunSum_initialized hScanL
    (by simpa [frame,Expr.val] using hLo)
  cases hRest with | seq hHigh hNorm =>
  cases hHigh with | call hSafeH hGetH hDepthH hScanH =>
  rw [hs,Option.some.injEq] at hGetH
  cases hGetH
  obtain ⟨liveH,hTrackH⟩ := selectorTranslatedRunSum_initialized hScanH (ready := liveL)
    (by simpa [oracleLightDenseSpan,frame,Expr.val,Function.update_of_ne] using
      (fun i hi hend => hTrackL.keeps (hHi i hi hend) : oracleLightDenseSpan liveL (σ.loc 2) (σ.loc 3)))
  cases hNorm with | call hSafeN hGetN hDepthN hNormalize =>
  rw [hn,Option.some.injEq] at hGetN
  cases hGetN
  unfold selectorTranslatedNormalizeBody at hNormalize
  cases hNormalize with | call hSafeQ hGetQ hDepthQ hDivide =>
  rw [hq,Option.some.injEq] at hGetQ
  cases hGetQ
  have hPowLive : oracleLightDenseSpan liveH (σ.loc 5) (σ.loc 6) :=
    fun i hi hend => hTrackH.keeps (hTrackL.keeps (hPowers i hi hend))
  have hTrackQ := oracleLightExactQuotient_initialized hDivide (r := liveH)
    (by simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,Function.update_of_ne] using hPowLive)
  refine ⟨liveH,.seq (.call hSafeL ?_ hs hDepthL hTrackL)
    (.seq (.call hSafeH ?_ hs hDepthH hTrackH)
      (.call hSafeN ?_ hn hDepthN (.call hSafeQ ?_ hq hDepthQ hTrackQ)))⟩
  all_goals
    intro e he
    exact oracleNativeRegisterExpr_reads (by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl <;> rfl) _ _

set_option maxHeartbeats 1200000 in
/-- The request loop reads only initialized numerator slabs and quotient
powers, and initializes every word in the block-major result segment. -/
theorem oracleLightTranslatedCountFinish_initialized
    {lim : Limits} {P : Program} {d t pFinish pSum pNormalize pQuot : ℕ} {σ out : State} {ready : Set ℤ}
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (oracleLightTranslatedCountFinishBody pFinish) σ out t)
    (hRuns : 0 ≤ σ.loc 4)
    (hLo : oracleLightDenseSpan ready (σ.loc 2) (σ.loc 1*σ.loc 4))
    (hHi : oracleLightDenseSpan ready (σ.loc 3) (σ.loc 1*σ.loc 4))
    (hPowers : oracleLightDenseSpan ready (σ.loc 6) (σ.loc 7)) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
      σ out t ready final ∧ oracleLightDenseSpan final (σ.loc 0) (σ.loc 1) := by
  unfold oracleLightTranslatedCountFinishBody at h ⊢
  cases h with | seq hFor hReturn =>
  cases hFor with | seq hIndex hLoop =>
  cases hIndex with | set hIndexSafe =>
  let inv (a : State) := ∀ j ≠ 9, j ≠ 10 → a.loc j = σ.loc j
  obtain ⟨final,hTracked,hSpan,_⟩ := oracleLightDenseCountedLoop_initialized
    (known := ready) (ready := ready) (base := σ.loc 0) (width := 1) (count := σ.loc 1)
    inv hLoop rfl (by decide)
    (by intro j hj _; simp [Function.update_of_ne hj]) Set.Subset.rfl
    (by simp [Expr.val]) (by simp [Function.update_of_ne])
    (by intro j hj hend; simp at hend; omega) (by
      intro a b fuel live hLoc hSub hi hI hLimit _ hRun
      have hSlot (j) (hj : j < 9) : a.loc j = σ.loc j := hLoc j (by omega) (by omega)
      have hSegment (base : ℤ) (hSource : oracleLightDenseSpan ready base (σ.loc 1*σ.loc 4)) :
          oracleLightDenseSpan live (base+a.loc 9*σ.loc 4) (σ.loc 4) := by
        intro i hi' hend
        have hNext := mul_le_mul_of_nonneg_right (show a.loc 9+1 ≤ σ.loc 1 by omega) hRuns
        rw [add_mul,one_mul] at hNext
        have h0 : 0 ≤ a.loc 9*σ.loc 4 := mul_nonneg hi hRuns
        have hMem := hSub (hSource (a.loc 9*σ.loc 4+i) (by omega) (by omega))
        simpa only [add_assoc] using hMem
      cases hRun with | seq hCall hStore =>
      cases hCall with | call hSafe hGet hDepth hSubRun =>
      rw [hf,Option.some.injEq] at hGet
      cases hGet
      obtain ⟨readied,hTrack⟩ := selectorTranslatedRunLCMFinish_initialized hs hn hq hSubRun
        (by simpa [frame,Expr.val,Op.eval,hSlot _ (by decide : 2 < 9),hSlot _ (by decide : 4 < 9)]
          using hSegment (σ.loc 2) hLo)
        (by simpa [frame,Expr.val,Op.eval,hSlot _ (by decide : 3 < 9),hSlot _ (by decide : 4 < 9)]
          using hSegment (σ.loc 3) hHi)
        (by simpa [oracleLightDenseSpan,frame,Expr.val,Op.eval,hSlot _ (by decide : 6 < 9),hSlot _ (by decide : 7 < 9)]
          using (fun i hi hend => hSub (hPowers i hi hend) : oracleLightDenseSpan live (σ.loc 6) (σ.loc 7)))
      cases hStore with | store hAddrSafe hValSafe hAddr =>
      have hCall' := OracleNativeInitializedExec.call (x := 10) hSafe (by
        intro e he
        exact oracleNativeRegisterExpr_reads (by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at he
          rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl) _ _) hf hDepth hTrack
      refine ⟨_,.seq hCall' (.store hAddrSafe hValSafe hAddr (by constructor <;> trivial) trivial),?_,?_,?_,?_⟩
      · intro i hi' hlt
        have : i = 0 := by omega
        subst i
        simp [Expr.val,Op.eval,Function.update_of_ne,hSlot _ (by decide : 0 < 9)]
      · simp
      · simpa [Function.update_of_ne] using hLimit
      · intro j hj hr
        simpa only [Function.update_of_ne hj,Function.update_of_ne hr] using hLoc j hj hr)
  cases hReturn with | set hReturnSafe =>
  exact ⟨final,.seq (.seq (.set hIndexSafe trivial) hTracked) (.set hReturnSafe trivial),
    by simpa only [one_mul] using hSpan⟩

/-- Combine the count semantics and initialized execution into the
scratch-oracle result consumed by the existing native dispatcher. -/
theorem oracleLightTranslatedCountFinish_ends
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr lo hi runs H scale powers bits : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hSemantic : Meets lim P entry d
      [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H] μ
      (oracleLightTranslatedCountFinishTime x.len runs bits) (foldedScratchOracleTask.Post x μ₀ fr))
    (hLo : oracleLightDenseSpan ready lo (x.len*runs : ℕ))
    (hHi : oracleLightDenseSpan ready hi (x.len*runs : ℕ))
    (hPowers : oracleLightDenseSpan ready powers bits) :
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro args
  obtain ⟨body,hBody,out,t,hExec,hTime,hPost⟩ := hSemantic
  rw [he,Option.some.injEq] at hBody
  cases hBody
  obtain ⟨final,hTracked,hSpan⟩ := oracleLightTranslatedCountFinish_initialized hf hs hn hq hExec
    (by simp [frame]) (by simpa [frame,Nat.cast_mul] using hLo)
    (by simpa [frame,Nat.cast_mul] using hHi) (by simpa [frame] using hPowers)
  exact ⟨out,t,final,hTime,hTracked,by simpa [frame] using hSpan,hPost⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate
open scoped Matrix

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
open Classical in
/-- The exact run factors consumed by the regional schedulers contract to
the block-major oracle count at the physical suffix selected for this request. -/
theorem OraclePackedLayout.physicalRegionalRunCounts
    {x : OracleInst} {index k fr : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) {mem : ℕ → ℤ} (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (cutoff : Fin shiftsL.length → Fin shiftsR.length → ℤ → ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let order := selectorPhysicalSortedSuffixRank good
    let width := selectorPhysicalBandWidth good
    let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
    let pos := layout.positions mem hn
    let leftRank := (finProdFinEquiv pos.1).val
    let rightRank := (finProdFinEquiv pos.2).val
    let leftAddr := order.symm ⟨leftRank%width,Nat.mod_lt _ hw⟩
    let rightAddr := order.symm ⟨rightRank%width,Nat.mod_lt _ hw⟩
    let pair := deterministicBinaryLocatorMatrices M k Finset.univ
    let QL := leftAddr.1.val
    let QR := rightAddr.1.val
    let left := layout.physicalWalshBand false mem good order (leftRank/width)
    let right := layout.physicalWalshBand true mem good order (rightRank/width)
    let factors i j run := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good pair.1 pair.2 left right QL QR
        leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good pair.1 pair.2 left right QL QR
      leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR
      i j run phaseMasks
    let low := fun i j r => lowRunNumerator (factors i j r) (cutoff i j r)
    let high := fun i j r => highRunNumerator (factors i j r) (cutoff i j r)
    let runSet := Finset.Icc (-(M+k : ℕ) : ℤ) (M+k : ℕ)
    (∀ q, ∃ s ∈ shiftsL, walshRegionalTranslationGood pair.1 QL regions sites capL
      (walshVectorEquiv M q) s = true) →
    (∀ q, ∃ s ∈ shiftsR, walshRegionalTranslationGood pair.1 QR regions sites capR
      (walshVectorEquiv M q) s = true) →
    (∑ i, ∑ j, ∑ r ∈ runSet, low i j r) + (∑ i, ∑ j, ∑ r ∈ runSet, high i j r) =
      (4 : ℤ)^(M+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro M good order width hw pos leftRank rightRank leftAddr rightAddr pair QL QR left right factors low high runSet
    hCoverL hCoverR
  have hL : QL ∈ good := leftAddr.1.property
  have hR : QR ∈ good := rightAddr.1.property
  have hgL : binaryLocatorGood pair QL = true := (Finset.mem_filter.mp hL).2
  have hgR : binaryLocatorGood pair QR = true := (Finset.mem_filter.mp hR).2
  have hrL := (binaryLocatorGood_iff_index pair QL _ (binaryLocatorIndex_left M k QL)
    (binaryLocatorIndex_right M k QL)).mp hgL
  have hrR := (binaryLocatorGood_iff_index pair QR _ (binaryLocatorIndex_left M k QR)
    (binaryLocatorIndex_right M k QR)).mp hgR
  rw [Bool.and_eq_true] at hrL hrR
  have hFold :
      (∑ i, ∑ j, ∑ r ∈ runSet, (low i j r + high i j r)) =
      (4 : ℤ)^(M+k) * ∑ h, left QL leftAddr.2.1 leftAddr.2.2 h *
        right QR rightAddr.2.1 rightAddr.2.2 h := by
    cases sourceGates
    · exact selectorLowCachedRegionalFold_lowHigh good pair.1 pair.2 left right QL QR hL hR
        hgL hgR hrL.1 hrR.1
        leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2 shiftsL shiftsR regions sites capL capR
        cutoff hCoverL hCoverR phaseMasks
    · exact walshRegionalSourceGatedLowHigh_correct good pair.1 pair.2 left right QL QR
        hL hR hgL hgR hrL.1 hrR.1 leftAddr.2.1 rightAddr.2.1 leftAddr.2.2 rightAddr.2.2
        shiftsL shiftsR regions sites capL capR cutoff hCoverL hCoverR
  let leaf : AlignedRawHalf M k × AlignedRawHalf M k → FoldLeaf k := fun _ _ => none
  let q := layout.physicalDeterministicRequest k mem hn order leaf
  have hCount := layout.physicalDeterministicRequest_count_fromMatrices k hPre hn 0 order leaf
  change q.low 0+q.high 0 = _ at hCount
  rw [q.low_add_high] at hCount
  simp only [← Finset.sum_add_distrib]
  exact hFold.trans hCount

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The physical crops and translation gates preserve the raw-factor bound. -/
theorem OraclePackedLayout.physicalRegionalRunFactors_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (leftBand rightBand : ℕ)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (layout.middleBits+k)) (ZMod 2))
    (QL QR : WalshBandBlock layout.middleBits k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let left := layout.physicalWalshBand false source good order leftBand
    let right := layout.physicalWalshBand true source good order rightBand
    let factors := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
        shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks
    ∀ a, |factors.left a| ≤ (2 : ℤ)^(M+k)*2^k ∧
      |factors.right a| ≤ (2 : ℤ)^(M+k)*2^k := by
  intro M left right factors
  have hL Q normal freq h : |left Q normal freq h| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one false source good order leftBand Q normal freq h with h0|h1
    · change left Q normal freq h = 0 at h0
      simp [h0]
    · change left Q normal freq h = 1 at h1
      simp [h1]
  have hR Q normal freq h : |right Q normal freq h| ≤ (1 : ℤ) := by
    rcases layout.physicalWalshBand_zero_or_one true source good order rightBand Q normal freq h with h0|h1
    · change right Q normal freq h = 0 at h0
      simp [h0]
    · change right Q normal freq h = 1 at h1
      simp [h1]
  let codes := walshCatalogCodes good
  let routesL := walshRegionalRouteTable Γ QL regions sites capL shiftsL
  let routesR := walshRegionalRouteTable Γ QR regions sites capR shiftsR
  let leftCached := walshCachedRegionalCatalogBand left
    (walshCatalogBlock good codes rfl) (walshCatalogSlot codes) routesL routesR shiftsL shiftsR i j
  let rightShifted := walshTransformBand (walshTranslatedBand right (shiftsL.get i) (shiftsR.get j))
  have hLeftBound : ∀ Q n f h, |leftCached Q n f h| ≤ (2 : ℤ)^k := by
    intro Q n f h
    simpa only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      selectorWalshCachedRegionalCatalogBand_abs_le left
        (walshCatalogBlock good codes rfl) (walshCatalogSlot codes)
        routesL routesR shiftsL shiftsR i j 1 hL Q n f h
  have hShiftBound (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (Q : WalshBandBlock M k) n f h :
      |walshTransformBand (walshTranslatedBand band (shiftsL.get i) (shiftsR.get j)) Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshTransformBand
    simpa only [Nat.mul_one,Nat.cast_pow,Nat.cast_ofNat] using
      walshCoefficient_abs_le (fun a => walshTranslatedBand band (shiftsL.get i) (shiftsR.get j) Q n a h)
        f (B := 1) (fun a => hBand _ _ _ _)
  have hGateBound (side : Bool) (band : WalshBandTransform ℤ M k)
      (hBand : ∀ Q n f h, |band Q n f h| ≤ (1 : ℤ)) (cap : Region → ℕ)
      (Q : WalshBandBlock M k) n f h :
      |walshRegionalSourceGatedBand side band Γ shiftsL shiftsR i j regions sites cap Q n f h| ≤ (2 : ℤ)^k := by
    unfold walshRegionalSourceGatedBand walshMaskBandByBlock
    split_ifs <;> first
      | exact hShiftBound band hBand Q n f h
      | simpa only [abs_zero] using (pow_nonneg (by decide : (0 : ℤ) ≤ 2) k)
  let leftBand := if sourceGates then walshRegionalSourceGatedBand false left Γ shiftsL shiftsR i j
    regions sites capL else leftCached
  let rightBand := if sourceGates then walshRegionalSourceGatedBand true right Γ shiftsL shiftsR i j
    regions sites capR else rightShifted
  let maskL := if !sourceGates && phaseMasks then {QL} else good
  let maskR := if !sourceGates && phaseMasks then {QR} else good
  have hLeftInput : ∀ Q n f h, |leftBand Q n f h| ≤ (2 : ℤ)^k := by
    cases sourceGates
    · exact hLeftBound
    · exact hGateBound false left hL capL
  have hRightInput : ∀ Q n f h, |rightBand Q n f h| ≤ (2 : ℤ)^k := by
    cases sourceGates
    · exact hShiftBound right hR
    · exact hGateBound true right hR capR
  let l := walshRegionalCrop regions sites capL capR
    (fun w => walshGlobalOperand false maskL Γ Ξ leftBand run w.1 w.2)
  let r := walshRegionalCrop regions sites capR capL
    (fun w => walshGlobalOperand true maskR Γ Ξ rightBand run w.1 w.2)
  let B : ℤ := 2^(M+k)*2^k
  have hPos : 0 ≤ (2 : ℤ)^k := by positivity
  let signsL := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QL)ᵀ *ᵥ walshVectorEquiv k aR)
  let signsR := (walshVectorEquiv k).symm ((walshOuterRestriction Ξ QR)ᵀ *ᵥ walshVectorEquiv k aL)
  have hfactors : factors =
      lowRunRawFactors (fun a b => l (a,b)) (fun a b => r (a,b)) QL QR normalL normalR signsL signsR := by
    cases sourceGates <;> rfl
  have hf : ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B := by
    rw [hfactors]
    exact selectorLowRunRawFactors_abs_le (fun a b => l (a,b)) (fun a b => r (a,b))
      QL QR normalL normalR signsL signsR B
      (fun a b => selectorWalshRegionalOperand_abs_le false maskL Γ Ξ _ run regions sites capL capR
        _ hPos hLeftInput (a,b))
      (fun a b => selectorWalshRegionalOperand_abs_le true maskR Γ Ξ _ run regions sites capR capL
        _ hPos hRightInput (a,b))
  exact hf

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The raw regional numerators of a physical band fit a uniform word
bound. The crop and the left translation gate only remove input terms. -/
theorem OraclePackedLayout.physicalRegionalRunNumerator_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (leftBand rightBand : ℕ)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (layout.middleBits+k)) (ZMod 2))
    (QL QR : WalshBandBlock layout.middleBits k)
    (normalL normalR aL aR : Fin k → Bool)
    (shiftsL shiftsR : List (Fin layout.middleBits → ZMod 2))
    (regions : Finset Region) (sites : Region → Finset (Fin (layout.middleBits+k)))
    (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ) (cutoff : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let left := layout.physicalWalshBand false source good order leftBand
    let right := layout.physicalWalshBand true source good order rightBand
    let factors := if sourceGates then
      selectorLowSourceGatedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
        shiftsL shiftsR regions sites capL capR i j run
      else selectorLowCachedRegionalFoldFactors good Γ Ξ left right QL QR normalL normalR aL aR
      shiftsL shiftsR regions sites capL capR i j run phaseMasks
    |lowRunNumerator factors cutoff| ≤ (2 : ℤ)^(14*(M+k)) ∧
      |highRunNumerator factors cutoff| ≤ (2 : ℤ)^(14*(M+k)) := by
  intro M left right factors
  let B : ℤ := 2^(M+k)*2^k
  have hf : ∀ a, |factors.left a| ≤ B ∧ |factors.right a| ≤ B :=
    layout.physicalRegionalRunFactors_abs_le source good order leftBand rightBand Γ Ξ QL QR
      normalL normalR aL aR shiftsL shiftsR regions sites capL capR i j run phaseMasks sourceGates
  obtain ⟨hLow,hHigh⟩ := lowHighRunNumerator_abs_le factors cutoff B
    (by unfold B; positivity) (fun a => (hf a).1) (fun a => (hf a).2)
  have hBase : (12 : ℤ)^(2*(M+k)) ≤ (2 : ℤ)^(8*(M+k)) := calc
    _ ≤ ((2 : ℤ)^4)^(2*(M+k)) :=
      pow_le_pow_left₀ (show (0 : ℤ) ≤ 12 by decide) (show (12 : ℤ) ≤ 2^4 by decide) _
    _ = _ := by
      rw [show 8*(M+k) = 4*(2*(M+k)) by omega]
      exact (pow_mul (2 : ℤ) 4 (2*(M+k))).symm
  have hAll : (12 : ℤ)^(2*(M+k))*B^2*4^(2*M) ≤ (2 : ℤ)^(14*(M+k)) := calc
    _ ≤ (2 : ℤ)^(8*(M+k))*B^2*4^(2*M) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBase (sq_nonneg B)) (by positivity)
    _ = (2 : ℤ)^(8*(M+k)+2*(M+k)+2*k+4*M) := by
      unfold B
      rw [mul_pow, ← pow_mul, ← pow_mul,show (4 : ℤ) = 2^2 by decide, ← pow_mul]
      simp only [pow_add]
      rw [Nat.mul_comm 2 (M+k),Nat.mul_comm 2 k]
      ring
    _ ≤ (2 : ℤ)^(14*(M+k)) := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by decide) (by omega)
  exact ⟨hLow.trans hAll,hHigh.trans hAll⟩

/-- The shared LCM and a complete request list of physical numerators
fit the same polynomial word envelope as the native accumulator. -/
theorem oracleLightPhysicalRunSlab_word {n M k runs : ℕ} (hn : 0 < n)
    (hM : M ≤ 3*(Nat.log 2 n+1)) (hDim : M+k ≤ 4*(Nat.log 2 n+1))
    (hRuns : runs ≤ 2^(16*(Nat.log 2 n+1))) :
    (Nat.lcmUpto (2*M) : ℤ)*runs*(2 : ℤ)^(14*(M+k)) ≤ (2*n : ℤ)^132 := by
  have hLcm := walshRedistribution_lcm_poly_le (H := 2*M) hn (by omega)
  have hBase : 2^(Nat.log 2 n+1) ≤ 2*n := by
    rw [pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  have hRuns' : runs ≤ (2*n)^16 := calc
    _ ≤ 2^(16*(Nat.log 2 n+1)) := hRuns
    _ = (2^(Nat.log 2 n+1))^16 := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hDim' : 2^(14*(M+k)) ≤ (2*n)^56 := calc
    _ ≤ 2^((Nat.log 2 n+1)*56) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = (2^(Nat.log 2 n+1))^56 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hBase _
  have hNat : Nat.lcmUpto (2*M)*runs*2^(14*(M+k)) ≤ (2*n)^132 := calc
    _ ≤ (2*n)^60*(2*n)^16*(2*n)^56 := by gcongr
    _ = _ := by rw [← pow_add,← pow_add]
  exact_mod_cast hNat

/-- Translation lists of distinct shifts and the signed-run window fit
the word envelope even at their full alphabet cardinality. -/
theorem oracleLightPhysicalRunSlab_length_le {M k L left right : ℕ} (hL : 0 < L)
    (hM : M ≤ 3*L) (hDim : M+k ≤ 4*L)
    (hLeft : left ≤ 2^M) (hRight : right ≤ 2^M) :
    left*(right*(2*(M+k)+1)) ≤ 2^(16*L) := by
  have hRuns : 2*(M+k)+1 ≤ 2^(M+k+1) := calc
    _ ≤ 2*(M+k+1) := by omega
    _ ≤ 2*2^(M+k) := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt Nat.lt_two_pow_self)
    _ = _ := by rw [pow_succ,Nat.mul_comm]
  calc
    _ ≤ 2^M*(2^M*2^(M+k+1)) := Nat.mul_le_mul hLeft (Nat.mul_le_mul hRight hRuns)
    _ = 2^(M+(M+(M+k+1))) := by rw [← pow_add,← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)



/-- Specialize both word guards of the count finish to the rounded
physical depth. The bound holds for every block-major request index. -/
theorem oracleLightPhysicalRunSlab_witness_word {x : OracleInst} {index runs : ℕ}
    (hp : 0 < x.p) (hn : 0 < x.n) (hs : x.s ≤ x.n)
    (hMiddle : 3*(oracleUnitPackedLayout x index hp).middleBits ≤ Nat.log 2 x.n+1)
    (hRuns : runs ≤ 2^(16*(Nat.log 2 x.n+1))) :
    let M := (oracleUnitPackedLayout x index hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    (Nat.lcmUpto (2*M) : ℤ)*runs*(2 : ℤ)^(14*(M+k)) ≤ (2*x.n : ℤ)^132 ∧
    (4 : ℤ)^(M+k)*Nat.lcmUpto (2*M)*(2 : ℤ)^Nat.size x.s ≤ (2*x.n : ℤ)^132 := by
  intro M k
  let L := Nat.log 2 x.n+1
  change 3*M ≤ L at hMiddle
  have hM : M ≤ 3*L := by omega
  have hML : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hML, Nat.cast_nonneg (α := ℝ) L]
  have hDim : M+k ≤ 4*L := by unfold k; omega
  exact ⟨oracleLightPhysicalRunSlab_word hn hM hDim hRuns,
    (walshLCMAccumulatorEnvelope (H := 2*M) (m := M) (k := k) hn (by omega) (by omega) hs).2⟩


/-- The schedulers may sum over the translation axes before writing
the signed-run slab, without changing the count identity. -/
theorem selectorTranslatedRunSum_collapse_axes {left right dim : ℕ}
    (value : Fin left → Fin right → ℤ → ℤ) :
    (∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, value i j r) =
      ∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, value i j r := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

theorem selectorTranslatedRun_collapse_axes_abs_le {left right : ℕ}
    (value : Fin left → Fin right → ℤ) {B : ℤ}
    (hB : ∀ i j, |value i j| ≤ B) :
    |∑ i, ∑ j, value i j| ≤ (left : ℤ)*right*B := calc
  _ ≤ ∑ i, |∑ j, value i j| := Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ _i : Fin left, ∑ _j : Fin right, B :=
    Finset.sum_le_sum (fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun j _ => hB i j)))
  _ = _ := by simp; ring

/-- Instantiate the finish layout with one translation entry on each
axis when both producer slabs have already summed the shift pairs. -/
theorem selectorTranslatedRun_collapse_axes_count {left right dim : ℕ}
    (low high : Fin left → Fin right → ℤ → ℤ) (count : ℤ)
    (hCount : (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, low i j r) +
      (∑ i, ∑ j, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, high i j r) = count) :
    (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, low i j r) +
      (∑ _i : Fin 1, ∑ _j : Fin 1, ∑ r ∈ Finset.Icc (-(dim : ℤ)) dim, ∑ i, ∑ j, high i j r) = count := by
  simpa only [Fin.sum_univ_one,selectorTranslatedRunSum_collapse_axes] using hCount

set_option maxHeartbeats 1000000 in
/-- Pass ranked scheduler output to the concrete count loop. The exact
run identities and per-coefficient bounds imply the slab invariants the
loop needs, without an independent assertion about sums of memory cells. -/
theorem oracleLightTranslatedCountFinish_fromRanked_ends
    {lim : Limits} {P : Program}
    {entry pFinish pSum pNormalize pQuot d fr lo hi H scale powers bits left right dim : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (low high : Fin x.len → Fin left → Fin right → ℤ → ℤ) (B : ℤ)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space)
    (hKept : Kept μ₀ μ fr) :
    let runs := left*(right*(2*dim+1))
    runs ≤ lim.space →
    lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) →
    Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    (∀ q i j r, |low q i j r| ≤ B ∧ |high q i j r| ≤ B) →
    (Nat.lcmUpto H : ℤ)*runs*B ≤ lim.word →
    (∀ q i j r, μ (lo+q.val*runs+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      low q i j ((r.val : ℤ)-dim)) →
    (∀ q i j r, μ (hi+q.val*runs+(selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val) =
      (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)) →
    (∀ q, let J := Finset.Icc (-(dim : ℤ)) dim
      (∑ i, ∑ j, ∑ r ∈ J, low q i j r)+(∑ i, ∑ j, ∑ r ∈ J, high q i j r) =
        (scale : ℤ)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ)) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro runs hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP hAbs hBound hLow hHigh hRawSum
  have hLcm : (0 : ℤ) ≤ Nat.lcmUpto H := by positivity
  have hLowAbs : ∀ q : Fin x.len,
      (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range runs, |μ (lo+q.val*runs+t)|) ≤ lim.word := by
    intro q
    have hTerms : (∑ t ∈ Finset.range runs, |μ (lo+q.val*runs+t)|) ≤ (runs : ℤ)*B := calc
      _ ≤ ∑ t ∈ Finset.range runs, B := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨⟨i,j,r⟩,heq⟩ := (selectorTranslatedRunRank left right (2*dim+1)).surjective
          ⟨t,Finset.mem_range.mp ht⟩
        rw [← show (selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val = t from
          congrArg Fin.val heq, hLow q i j r]
        exact (hAbs q i j _).1
      _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hTerms hLcm).trans (by rwa [← mul_assoc])
  have hHighAbs : ∀ q : Fin x.len,
      (∑ t ∈ Finset.range runs, |μ (hi+q.val*runs+t)|) ≤ lim.word := by
    intro q
    calc
      _ ≤ ∑ t ∈ Finset.range runs, (Nat.lcmUpto H : ℤ)*B := by
        apply Finset.sum_le_sum
        intro t ht
        obtain ⟨⟨i,j,r⟩,heq⟩ := (selectorTranslatedRunRank left right (2*dim+1)).surjective
          ⟨t,Finset.mem_range.mp ht⟩
        rw [← show (selectorTranslatedRunRank left right (2*dim+1) (i,j,r)).val = t from
          congrArg Fin.val heq, hHigh q i j r, abs_mul,abs_of_nonneg hLcm]
        exact mul_le_mul_of_nonneg_left (hAbs q i j _).2 hLcm
      _ = (Nat.lcmUpto H : ℤ)*runs*B := by simp; ring
      _ ≤ _ := hBound
  have hSum : ∀ q : Fin x.len,
      (Nat.lcmUpto H : ℤ)*(∑ t ∈ Finset.range runs, μ (lo+q.val*runs+t))+
        (∑ t ∈ Finset.range runs, μ (hi+q.val*runs+t)) = ((Nat.lcmUpto H*scale : ℕ) : ℤ)*
          (blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ) := by
    intro q
    rw [selectorTranslatedRunRank_sum (fun i j r => low q i j ((r.val : ℤ)-dim)) (hLow q),
      selectorTranslatedRunRank_sum (fun i j r => (Nat.lcmUpto H : ℤ)*high q i j ((r.val : ℤ)-dim)) (hHigh q)]
    simp_rw [← Finset.mul_sum,selectorTranslatedRunOrdinal_sum]
    rw [← mul_add,hRawSum q,Nat.cast_mul,mul_assoc]
  have hSemantic := oracleLightTranslatedCountFinish_meets he hf hs hn hq hDepth hScale hBlock
    hPowers hFit hSpace hWord hDst hRuns hLo hHi hSepLo hSepHi hSepP
    (fun i hi => hLowAbs ⟨i,hi⟩) (fun i hi => hHighAbs ⟨i,hi⟩) (fun i hi => hSum ⟨i,hi⟩) hKept
  exact oracleLightTranslatedCountFinish_ends he hf hs hn hq hSemantic hLiveLo hLiveHi hLiveP

set_option maxHeartbeats 1000000 in
/-- Consume one numerator per request and signed run, with the two
translation axes already accumulated by the low and high schedulers. -/
theorem oracleLightTranslatedCountFinish_fromCollapsed_ends
    {lim : Limits} {P : Program}
    {entry pFinish pSum pNormalize pQuot d fr lo hi H scale powers bits left right dim : ℕ}
    {x : OracleInst} {μ₀ μ : ℕ → ℤ} {ready : Set ℤ}
    (low high : Fin x.len → Fin left → Fin right → ℤ → ℤ) (B : ℤ)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hScale : 0 < scale) (hBlock : x.s < 2^bits)
    (hPowers : Seg μ powers (powList 2 bits))
    (hFit : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hDst : fr+x.len ≤ lim.space) (hKept : Kept μ₀ μ fr) :
    let runs := 2*dim+1
    runs ≤ lim.space →
    lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) →
    Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    (∀ q i j r, |low q i j r| ≤ B ∧ |high q i j r| ≤ B) →
    (Nat.lcmUpto H : ℤ)*(left*(right*runs) : ℕ)*B ≤ lim.word →
    (∀ (q : Fin x.len) (r : Fin runs), μ (lo+q.val*runs+r.val) =
      ∑ i, ∑ j, low q i j ((r.val : ℤ)-dim)) →
    (∀ (q : Fin x.len) (r : Fin runs), μ (hi+q.val*runs+r.val) =
      (Nat.lcmUpto H : ℤ)*∑ i, ∑ j, high q i j ((r.val : ℤ)-dim)) →
    (∀ q, let J := Finset.Icc (-(dim : ℤ)) dim
      (∑ i, ∑ j, ∑ r ∈ J, low q i j r)+(∑ i, ∑ j, ∑ r ∈ J, high q i j r) =
        (scale : ℤ)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC q.val : ℤ)) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,μ⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x μ₀ fr (out.loc 0) out.mem := by
  intro runs hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP hAbs hBound hLow hHigh hRawSum
  let loSum (q : Fin x.len) (_ _ : Fin 1) (r : ℤ) := ∑ i, ∑ j, low q i j r
  let hiSum (q : Fin x.len) (_ _ : Fin 1) (r : ℤ) := ∑ i, ∑ j, high q i j r
  have hAbs' q (i j : Fin 1) (r : ℤ) :
      |loSum q i j r| ≤ (left : ℤ)*right*B ∧ |hiSum q i j r| ≤ (left : ℤ)*right*B :=
    ⟨selectorTranslatedRun_collapse_axes_abs_le _ (fun a b => (hAbs q a b r).1),
      selectorTranslatedRun_collapse_axes_abs_le _ (fun a b => (hAbs q a b r).2)⟩
  have hBound' : (Nat.lcmUpto H : ℤ)*(1*(1*runs) : ℕ)*((left : ℤ)*right*B) ≤ lim.word := by
    convert hBound using 1
    push_cast
    ring
  have hRank (i j : Fin 1) (r : Fin runs) :
      (selectorTranslatedRunRank 1 1 runs (i,j,r)).val = r.val := by
    rw [selectorTranslatedRunRank_val,show i.val = 0 by omega,show j.val = 0 by omega]
    simp
  simpa only [Nat.one_mul] using oracleLightTranslatedCountFinish_fromRanked_ends
    loSum hiSum ((left : ℤ)*right*B) he hf hs hn hq hDepth hScale hBlock hPowers hFit hSpace hWord hDst hKept
    (by simpa only [Nat.one_mul] using hRuns)
    (by simpa only [Nat.one_mul] using hLo) (by simpa only [Nat.one_mul] using hHi)
    (by simpa only [Nat.one_mul] using hSepLo) (by simpa only [Nat.one_mul] using hSepHi) hSepP
    (by simpa only [Nat.one_mul] using hLiveLo) (by simpa only [Nat.one_mul] using hLiveHi)
    hLiveP hAbs' hBound'
    (fun q i j r => by
      simp only [Nat.one_mul]
      rw [show (selectorTranslatedRunRank 1 1 (2*dim+1) (i,j,r)).val = r.val from hRank i j r]
      exact hLow q r)
    (fun q i j r => by
      simp only [Nat.one_mul]
      rw [show (selectorTranslatedRunRank 1 1 (2*dim+1) (i,j,r)).val = r.val from hRank i j r]
      exact hHigh q r)
    (fun q => selectorTranslatedRun_collapse_axes_count (low q) (high q) _ (hRawSum q))

/-- The data shared by the native low and high regional run schedulers. -/
structure PhysicalFullFoldRunPlan (M k : ℕ) (Region : Type*) where
  shiftsL : List (Fin M → ZMod 2)
  shiftsR : List (Fin M → ZMod 2)
  regions : Finset Region
  sites : Region → Finset (Fin (M+k))
  capL : Region → ℕ
  capR : Region → ℕ

/-- The run factors at the physical band and suffix selected by a
block-major request. Both scheduler outputs use this operand pair. -/
noncomputable def OraclePackedLayout.physicalFullFoldRunFactors
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    LowRunFactors ℤ layout.middleBits k :=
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
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  if sourceGates then
    selectorLowSourceGatedRegionalFoldFactors good pair.1 pair.2
      (layout.physicalWalshBand false source good order (l/width))
      (layout.physicalWalshBand true source good order (r/width))
      QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
      plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run
  else selectorLowCachedRegionalFoldFactors good pair.1 pair.2
    (layout.physicalWalshBand false source good order (l/width))
    (layout.physicalWalshBand true source good order (r/width))
    QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run phaseMasks


set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The canonical packed request supplies both channel coefficient bounds
from its binary physical bands. -/
theorem OraclePackedLayout.physicalFullFoldRunFactors_channel_abs_le
    {x : OracleInst} {index k : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region)
    (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (run : ℤ)
    (channel : Finset (LowRunSite layout.middleBits)) (degree : ℕ) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let f := layout.physicalFullFoldRunFactors source hn plan i j run phaseMasks sourceGates
    let B := (12 : ℤ)^(M+k)*((2 : ℤ)^(M+k)*2^k)*2^(2*M)
    |(lowRunChannelPolynomial false f.left channel).coeff degree| ≤ B ∧
    |(lowRunChannelPolynomial true f.right channel).coeff degree| ≤ B := by
  intro M f B
  let good := selectorPhysicalGoodCatalog M k
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices M k Finset.univ
  have hf := layout.physicalRegionalRunFactors_abs_le source good order (l/width) (r/width)
    pair.1 pair.2 QL.1.val QR.1.val QL.2.1 QR.2.1 QL.2.2 QR.2.2
    plan.shiftsL plan.shiftsR plan.regions plan.sites plan.capL plan.capR i j run phaseMasks sourceGates
  have hCard : (Fintype.card (AlignedRawHalf M k) : ℤ) = (12 : ℤ)^(M+k) := by
    simp only [AlignedRawHalf,Fintype.card_prod,Fintype.card_fun,Fintype.card_sum,Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    norm_num
  constructor
  · have h := selectorLowRunChannelCoeff_abs_le false f.left channel degree _
      (fun a => (hf a).1)
    rw [hCard] at h
    exact h
  · have h := selectorLowRunChannelCoeff_abs_le true f.right channel degree _
      (fun a => (hf a).2)
    rw [hCard] at h
    exact h

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- Supply the arithmetic and word bounds for the canonical physical
run plan with the same cutoff used by both native schedulers. -/
theorem OraclePackedLayout.physicalFullFoldRunFactors_spec
    {x : OracleInst} {index k fr : ℕ} [NeZero x.p] {Region : Type*}
    (layout : OraclePackedLayout x index) {source : ℕ → ℤ}
    (hPre : x.toTriInst.Pre source fr) (hn : 0 < x.n)
    (plan : PhysicalFullFoldRunPlan layout.middleBits k Region) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := layout.middleBits
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    let cutoff := selectorLowFullFoldCutoff M
    let low := fun i j r => lowRunNumerator (layout.physicalFullFoldRunFactors source hn plan i j r phaseMasks sourceGates) cutoff
    let high := fun i j r => highRunNumerator (layout.physicalFullFoldRunFactors source hn plan i j r phaseMasks sourceGates) cutoff
    let runs := Finset.Icc (-(M+k : ℕ) : ℤ) (M+k : ℕ)
    ((∑ i, ∑ j, ∑ r ∈ runs, low i j r)+(∑ i, ∑ j, ∑ r ∈ runs, high i j r) =
      (4 : ℤ)^(M+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ)) ∧
    (∀ i j r, |low i j r| ≤ (2 : ℤ)^(14*(M+k)) ∧ |high i j r| ≤ (2 : ℤ)^(14*(M+k))) := by
  intro M good Γ hL hR cutoff low high runs
  let order := selectorPhysicalSortedSuffixRank good
  let width := selectorPhysicalBandWidth good
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density M k)
  let pos := layout.positions source hn
  let l := (finProdFinEquiv pos.1).val
  let r := (finProdFinEquiv pos.2).val
  let QL := order.symm ⟨l%width,Nat.mod_lt _ hw⟩
  let QR := order.symm ⟨r%width,Nat.mod_lt _ hw⟩
  constructor
  · exact layout.physicalRegionalRunCounts hPre hn plan.shiftsL plan.shiftsR plan.regions plan.sites
      plan.capL plan.capR (fun _ _ _ => cutoff) phaseMasks sourceGates (hL _ QL.1.property) (hR _ QR.1.property)
  · intro i j run
    exact layout.physicalRegionalRunNumerator_abs_le source good order (l/width) (r/width)
      Γ (deterministicBinaryLocatorMatrices M k Finset.univ).2 QL.1.val QR.1.val
      QL.2.1 QR.2.1 QL.2.2 QR.2.2 plan.shiftsL plan.shiftsR plan.regions plan.sites
      plan.capL plan.capR i j run cutoff phaseMasks sourceGates


set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
/-- Finish a canonical physical oracle trial once the two native
schedulers have published their signed-run slabs. The layout, cutoff,
numerator identities and word bounds are fixed by the physical plan. -/
theorem oracleLightPhysicalCollapsedCountFinish_ends
    {lim : Limits} {P : Program} {entry pFinish pSum pNormalize pQuot d fr inputFr lo hi powers : ℕ}
    {x : OracleInst} [NeZero x.p] {source mem : ℕ → ℤ} {ready : Set ℤ} {Region : Type*}
    (hp : 0 < x.p) (hN : 0 < x.n) (hPre : x.toTriInst.Pre source inputFr) (hSmallBlock : x.s ≤ x.n)
    (he : P[entry]? = some (oracleLightTranslatedCountFinishBody pFinish))
    (hf : P[pFinish]? = some (selectorTranslatedRunLCMFinishBody pSum pNormalize))
    (hs : P[pSum]? = some selectorTranslatedRunSumBody)
    (hn : P[pNormalize]? = some (selectorTranslatedNormalizeBody pQuot))
    (hq : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+2 < lim.depth) (hPowers : Seg mem powers (powList 2 (Nat.size x.s)))
    (hPowersFit : powers+Nat.size x.s ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hDst : fr+x.len ≤ lim.space)
    (hKept : Kept source mem fr) (phaseMasks : Bool := false) (sourceGates : Bool := false) :
    let M := (oracleUnitPackedLayout x 0 hp).middleBits
    let k := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ - M
    let dim := M+k
    let runs := 2*dim+1
    let H := 2*M
    let scale := (4 : ℕ)^dim
    let bits := Nat.size x.s
    let good := selectorPhysicalGoodCatalog M k
    let Γ := (deterministicBinaryLocatorMatrices M k Finset.univ).1
    ∀ (plan : PhysicalFullFoldRunPlan M k Region),
    3*M ≤ Nat.log 2 x.n+1 → plan.shiftsL.length ≤ 2^M → plan.shiftsR.length ≤ 2^M →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsL, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capL
      (walshVectorEquiv M q) s = true) →
    (∀ Q ∈ good, ∀ q, ∃ s ∈ plan.shiftsR, walshRegionalTranslationGood Γ Q plan.regions plan.sites plan.capR
      (walshVectorEquiv M q) s = true) →
    runs ≤ lim.space → lo+x.len*runs ≤ lim.space → hi+x.len*runs ≤ lim.space →
    Apart fr x.len lo (x.len*runs) → Apart fr x.len hi (x.len*runs) → Apart fr x.len powers bits →
    oracleLightDenseSpan ready lo (x.len*runs : ℕ) →
    oracleLightDenseSpan ready hi (x.len*runs : ℕ) →
    oracleLightDenseSpan ready powers bits →
    let factors (q : Fin x.len) i j r :=
      (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors source hN plan i j r phaseMasks sourceGates
    let cutoff := selectorLowFullFoldCutoff M
    (∀ (q : Fin x.len) (r : Fin runs), mem (lo+q.val*runs+r.val) =
      ∑ i, ∑ j, lowRunNumerator (factors q i j ((r.val : ℤ)-dim)) cutoff) →
    (∀ (q : Fin x.len) (r : Fin runs), mem (hi+q.val*runs+r.val) =
      (Nat.lcmUpto H : ℤ)*∑ i, ∑ j, highRunNumerator (factors q i j ((r.val : ℤ)-dim)) cutoff) →
    let args : List ℤ := [fr,x.len,lo,hi,runs,((Nat.lcmUpto H*scale : ℕ) : ℤ),powers,bits,Nat.lcmUpto H]
    ∃ out t final, t ≤ oracleLightTranslatedCountFinishTime x.len runs bits ∧
      OracleNativeInitializedExec lim P d (oracleLightTranslatedCountFinishBody pFinish)
        ⟨frame args,mem⟩ out t ready final ∧
      oracleLightDenseSpan final fr x.len ∧ foldedScratchOracleTask.Post x source fr (out.loc 0) out.mem := by
  intro M k dim runs H scale bits good Γ plan hMiddle hLeft hRight hCoverL hCoverR
    hRuns hLo hHi hSepLo hSepHi hSepP hLiveLo hLiveHi hLiveP factors cutoff hLow hHigh
  let L := Nat.log 2 x.n+1
  have hMR : 3*(M : ℝ) ≤ (L : ℝ) := by exact_mod_cast hMiddle
  have hCeil : ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ ≤ 4*L := by
    apply Nat.ceil_le.mpr
    push_cast
    nlinarith only [hMR,Nat.cast_nonneg (α := ℝ) L]
  have hDim : dim ≤ 4*L := by unfold dim k; omega
  have hLength : plan.shiftsL.length*(plan.shiftsR.length*runs) ≤ 2^(16*L) :=
    oracleLightPhysicalRunSlab_length_le (by unfold L; omega) (by omega) hDim hLeft hRight
  obtain ⟨hSumWord,hQuotWord⟩ := oracleLightPhysicalRunSlab_witness_word
    (index := 0) hp hN hSmallBlock hMiddle hLength
  have hDen : ((Nat.lcmUpto H*scale : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := by
    unfold H scale bits
    push_cast
    rw [mul_comm (Nat.lcmUpto (2*M) : ℤ)]
    exact hQuotWord.trans hWord
  let low (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : ℤ) :=
    lowRunNumerator (factors q i j r) cutoff
  let high (q : Fin x.len) (i : Fin plan.shiftsL.length) (j : Fin plan.shiftsR.length) (r : ℤ) :=
    highRunNumerator (factors q i j r) cutoff
  have hSpec (q : Fin x.len) := (oracleUnitPackedLayout x q.val hp).physicalFullFoldRunFactors_spec
    hPre hN plan phaseMasks sourceGates hCoverL hCoverR
  refine oracleLightTranslatedCountFinish_fromCollapsed_ends low high ((2 : ℤ)^(14*dim))
    he hf hs hn hq hDepth (by unfold scale; positivity) (Nat.lt_size_self x.s)
    hPowers hPowersFit hSpace hDen hDst hKept hRuns hLo hHi hSepLo hSepHi hSepP
    hLiveLo hLiveHi hLiveP (fun q => (hSpec q).2) (hSumWord.trans hWord)
    (fun q r => hLow q r) (fun q r => hHigh q r) ?_
  intro q
  unfold scale
  push_cast
  exact (hSpec q).1


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate




private def packedKeyInputRegisters : List ℕ := (List.range 8).map (·+1)

/-- Write the pointer-based descriptor for a canonical packed key input. -/
def selectorLowPackedKeyInputWriteBody : Stmt :=
  selectorArenaEmit (v 0) 0 (packedKeyInputRegisters.map v)




/-- Decode and store a source descriptor before the sorted bucket gathers it.
The calling frame follows the existing packed-mask job frame. -/
def selectorLowPackedKeySourceRecordBody (pDecode pWrite : ℕ) : Stmt :=
  .set 9 (k 2 *' v 5) ;;
  .call pDecode [v 0,v 1,v 2,v 3,v 4,v 9,v 7] 10 ;;
  .call pWrite [v 8,v 7,v 7 +' v 9,v 7 +' k 2 *' v 9,v 7 +' k 4 *' v 9,
    v 6,v 5,v 4,v 4 +' v 9 +' k 1] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def privateStageRound : Stmt :=
  .set 4 (M (v 0 +' v 3)) ;;
  .set 5 (M (v 0 +' v 2 +' v 3)) ;;
  .set 6 (M (v 0 +' k 2 *' v 2 +' v 3)) ;;
  .set 7 (M (v 0 +' k 3 *' v 2 +' v 3)) ;;
  .store (v 1 +' v 3) (v 7) ;;
  .store (v 1 +' v 2 +' v 3) (v 6 -' v 4 -' v 5) ;;
  .store (v 1 +' k 2 *' v 2 +' v 3) (v 6)




private def privateLayerArgs : List Expr :=
  [v 0 +' v 4 *' (k 4 *' v 2),v 1 +' v 4 *' (k 3 *' v 2),v 2]


private def privateDriverLoop (pLayer : ℕ) : Stmt :=
  .while (k 0 <' v 3)
    (.set 3 (v 3 -' k 1) ;;
     .call pLayer [v 0,v 1,v 4,M (v 2 +' v 3)] 6 ;;
     .set 5 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 5) ;;
     .set 4 (k 3 *' v 4))






private def privateScatterAddress : Expr := v 3 +' M (v 1 +' v 4)
private def privateScatterStep : Stmt :=
  .store privateScatterAddress (M privateScatterAddress +' M (v 0 +' v 4))



/-- The channel clearing routine initializes the destination it passes
to the read-modify-write scatter. -/
theorem oracleLightOracleOneFill_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d oracleOneFillBody a b t) :
    ∃ ready, OracleNativeInitializedExec lim P d oracleOneFillBody a b t r ready ∧
      OracleWalshInitializedRange ready (a.loc 1) (a.loc 0) := by
  unfold oracleOneFillBody at h ⊢
  cases h with | seq hFill hRet =>
  cases hRet with | set hRet =>
  obtain ⟨ready,hTrack,hWrite⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({a.loc 1+i} : Set ℤ)) hFill (ready := r) (by
      intro next known hLoc _ _ _
      refine ⟨by trivial,by trivial,?_⟩
      simpa [Expr.val,Op.eval,hLoc 1 (by decide)] using
        Set.singleton_subset_iff.mpr (Set.mem_insert (a.loc 1+next.loc 3) known))
  exact ⟨ready,.seq hTrack (.set hRet trivial),
    fun i hi hI => hWrite i hi hI (Set.mem_singleton _)⟩


private def privateRouteStep : Stmt :=
  .store (v 1 +' v 4) (M (v 0 +' v 4) +' v 3) ;;
  .store (v 1 +' v 2 +' v 4) (M (v 0 +' v 4)) ;;
  .store (v 1 +' v 2 +' v 2 +' v 4) (M (v 0 +' v 4) +' k 1)




private def privateRouteDriverLoop (pLayer : ℕ) : Stmt :=
  .while (k 0 <' v 2)
    (.call pLayer [v 0,v 1,v 4,v 5] 7 ;;
     .set 6 (v 0) ;;
     .set 0 (v 1) ;;
     .set 1 (v 6) ;;
     .set 2 (v 2 -' k 1) ;;
     .set 4 (k 3 *' v 4) ;;
     .set 5 (k 2 *' v 5))








private def outerContextArgs : List Expr :=
  [v 0 +' k 11 *' v 14,v 2,v 3,v 4,v 5,v 6 +' v 7 *' v 14,v 8,v 9,v 10,v 11,v 12,v 13]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate


/-- Execute the grouped root/panel producer, then zero-pad and pack its
row-major result for the fixed rectangular tile reader. -/
def selectorLowCroppedPanelBuildPackBody (pPopulate pPadPack : ℕ) : Stmt :=
  .call pPopulate [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17] 29 ;;
  .call pPadPack [v 18,v 19,v 20,v 21,v 22,v 5,v 23,v 24,v 25,v 26,v 27,v 28] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Populate the canonical compact coefficient jobs, then produce the
padded tensor operand. -/
def selectorLowGroupedStoredBuildPackBody (pPopulate pPadPack : ℕ) : Stmt :=
  .call pPopulate [v 0,v 1,v 2 *' v 3,k 1,k 0] 13 ;;
  .call pPadPack [v 4,v 5,v 6,v 7,v 8,v 1,v 2,v 3,v 9,v 10,v 11,v 12] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

private def selectorLowGroupedArgumentExpr (reg i : ℕ) : Expr :=
  M (v reg +' k i)

def selectorLowGroupedOperandArgs (μ : ℕ → ℤ) (base width : ℕ) : List ℤ :=
  (List.range width).map (fun i => μ (base+i))

/-- Invoke the native selector and native stored-coefficient builders from
their two fixed-width argument records. -/
def selectorLowGroupedTilePrepareBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft ((List.range 18).map (selectorLowGroupedArgumentExpr 0)) 2 ;;
  .call pRight ((List.range 13).map (selectorLowGroupedArgumentExpr 1)) 0



/-- The descriptors, constants, and routing information needed before
the two operand constructors have run. -/
structure SelectorTileScheduledJob.LightNonOperands {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (μ : ℕ → ℤ) (row : ℕ) : Prop where
  rowData : Seg μ row J.rowWords
  rowEnd : row+11 ≤ lim.space
  metadata : Seg μ J.p.metadata.start (J.p.packedMetadata J.h)
  metadataEnd : J.p.metadata.start+51 ≤ lim.space
  coefficients : Seg μ J.p.leftCoef (J.p.coefficientWords J.F)
  scatter : Seg μ J.scatter.desc.toNat J.scatterWords
  scatterEnd : J.scatter.desc.toNat+6 ≤ lim.space
  leftEnd : J.p.leftInput+J.p.leftWidth^J.p.depth ≤ lim.space
  rightEnd : J.p.rightInput+J.p.rightWidth^J.p.depth ≤ lim.space
  ids : ∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ μ (J.ids+j).toNat = J.request j
  offsets : ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    μ (J.offsets+J.request j).toNat = J.offset j




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light
open scoped BigOperators

def selectorLowRaggedPrefix (len : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 * ∑ i ∈ Finset.range j, len i

theorem selectorLowRaggedPrefix_succ (len : ℕ → ℕ) (j : ℕ) :
    selectorLowRaggedPrefix len (j+1) = selectorLowRaggedPrefix len j + 2*len j := by
  simp [selectorLowRaggedPrefix,Finset.sum_range_succ,Nat.mul_add]

theorem selectorLowRaggedPrefix_mono (len : ℕ → ℕ) :
    Monotone (selectorLowRaggedPrefix len) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [selectorLowRaggedPrefix_succ]
  omega

/-- The scatter target is independent of the tile owning the request. -/
def selectorLowRaggedTarget (len : ℕ → ℕ) (copy : ℕ) (side : Bool) (degree : ℕ) : ℕ :=
  selectorLowRaggedPrefix len copy + (if side then len copy else 0) + degree

theorem selectorLowRaggedTarget_lt_end (len : ℕ → ℕ) (copy : ℕ) (side : Bool) {degree : ℕ}
    (h : degree < len copy) :
    selectorLowRaggedTarget len copy side degree < selectorLowRaggedPrefix len (copy+1) := by
  rw [selectorLowRaggedPrefix_succ]
  cases side <;> simp [selectorLowRaggedTarget] <;> omega

theorem selectorLowRaggedTarget_lt_of_copy_lt (len : ℕ → ℕ)
    {i j x y : ℕ} (left right : Bool) (h : i < j) (hx : x < len i) :
    selectorLowRaggedTarget len i left x < selectorLowRaggedTarget len j right y :=
  (selectorLowRaggedTarget_lt_end len i left hx).trans_le
    ((selectorLowRaggedPrefix_mono len h).trans (by unfold selectorLowRaggedTarget; omega))

theorem selectorLowRaggedTarget_inj (len : ℕ → ℕ)
    {i j x y : ℕ} {left right : Bool} (hx : x < len i) (hy : y < len j)
    (he : selectorLowRaggedTarget len i left x = selectorLowRaggedTarget len j right y) :
    i = j ∧ left = right ∧ x = y := by
  have hCopy : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (ne_of_lt (selectorLowRaggedTarget_lt_of_copy_lt len left right h hx) he).elim
    · exact h
    · exact (ne_of_lt (selectorLowRaggedTarget_lt_of_copy_lt len right left h hy) he.symm).elim
  subst j
  cases left <;> cases right <;> simp [selectorLowRaggedTarget] at he ⊢ <;> omega

/-- Create two adjacent result intervals for each copy, using its actual
degree length. Return the exact number of required result words. -/
def selectorLowRaggedStartsBody : Stmt :=
  .set 3 (k 0) ;;
  .set 4 (k 0) ;;
  .while (v 3 <' v 1) (
    .set 5 (M (v 0 +' v 3)) ;;
    .set 6 (v 2 +' k 2 *' v 3) ;;
    .store (v 6) (v 4) ;;
    .store (v 6 +' k 1) (v 4 +' v 5) ;;
    .set 4 (v 4 +' k 2 *' v 5) ;;
    .set 3 (v 3 +' k 1) ;;
    .set 5 (k 0) ;;
    .set 6 (k 0)) ;;
  .set 0 (v 4)

def selectorLowRaggedStartsTime (copies : ℕ) : ℕ := 150*copies+50



/-- Read a prepared interval start and compute the request ID used by
the tile's output scatter. -/
def selectorLowRaggedTargetBody : Stmt :=
  .set 0 (M (v 0 +' (k 2 *' v 1 +' v 2)) +' v 3)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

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

/-- Attach live grouped requests to a physical tile. Requests from
different tiles may read the same matrix entry, but the scheduler writes
a unique result cell for each prescribed coefficient. -/
structure SelectorLowGroupedScheduledRoute {w : ℕ} (job : SelectorTileScheduledJob w)
    (len : ℕ → ℕ) (base : ℤ) where
  copy : ℕ → ℕ
  side : ℕ → Bool
  degree : ℕ → ℕ
  coefficient : ℕ → ℤ
  live : ∀ r < job.b.count, degree r < len (copy r)
  base_eq : job.scatter.base = base
  id_eq : ∀ r < job.b.count, job.request r = selectorLowRaggedTarget len (copy r) (side r) (degree r)
  product_eq : ∀ r < job.b.count, job.b.value r = coefficient r



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial APSP.PriceCertificate

private def selectorLowCroppedArg (reg offset : ℕ) : Expr := M (v reg +' k offset)


/-- The selector record remains 18 words. The cropped right panel needs
the 29-word root, padding, and pack record. -/
def selectorLowCroppedTilePrepareBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft ((List.range 18).map (selectorLowCroppedArg 0)) 2 ;;
  .call pRight ((List.range 29).map (selectorLowCroppedArg 1)) 0


/-- Cells of the scheduled tile that must survive both panel producers. -/
def SelectorTileScheduledJob.LowPanelMetadataCell {w : ℕ}
    (J : SelectorTileScheduledJob w) (row x : ℕ) : Prop :=
  (∃ j < J.rowWords.length, x = row+j) ∨
  (∃ j < (J.p.packedMetadata J.h).length, x = J.p.metadata.start+j) ∨
  (∃ j < (J.p.coefficientWords J.F).length, x = J.p.leftCoef+j) ∨
  (∃ j < J.scatterWords.length, x = J.scatter.desc.toNat+j) ∨
  (∃ j < J.b.count, x = (J.ids+j).toNat) ∨
  (∃ j < J.b.count, x = (J.offsets+J.request j).toNat)





/-- Authenticate the mathematical coefficient attached to every live
scatter row of a grouped tile. The runtime dispatcher's readback theorem
can consume this route after native operand preparation. -/
noncomputable def selectorLowGroupedChannelRoute
    {w M k rows inner cols : ℕ}
    (J : SelectorTileScheduledJob w)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside)
    (coordinate : Fin inner ≃ LowWindowCoordinate {u // inside u} cap)
    (labels : Fin rows → Fin k ⊕ Fin k → Bool × Bool)
    (raw : Fin cols → LowRunOuterLetters k → ℤ[X])
    (degree : Fin cols → ℕ) (channel : Fin cols → Finset (LowRunSite M))
    (side : Bool) (operand : Fin rows → Fin cols → AlignedRawHalf M k → ℤ)
    (rowOf : ℕ → Fin rows) (colOf : ℕ → Fin cols)
    (len copy : ℕ → ℕ) (resultBase : ℤ)
    (hRows : rows ≤ J.p.rows^J.p.depth) (hInner : inner ≤ J.p.inner^J.p.depth)
    (hCols : cols ≤ J.p.cols^J.p.depth)
    (hA : J.A = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeSelector inside cap coordinate labels))
    (hB : J.B = selectorLowGroupedPaddedMatrix
      (selectorLowGroupedDegreeStored inside cap coordinate group raw degree))
    (hGroup : ∀ t < J.b.count, lowWindowMixedGroupKey inside (labels (rowOf t)) = group)
    (hRow : ∀ t < J.b.count, J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows (rowOf t)))
    (hCol : ∀ t < J.b.count, J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols (colOf t)))
    (hWindow : ∀ t < J.b.count,
      lowWindowRestrictedMixedRead inside cap (labels (rowOf t)) (raw (colOf t)) =
        lowRunChannelPolynomial side (operand (rowOf t) (colOf t)) (channel (colOf t)))
    (hLive : ∀ t < J.b.count, degree (colOf t) < len (copy t))
    (hBase : J.scatter.base = resultBase)
    (hID : ∀ t < J.b.count,
      J.request t = selectorLowRaggedTarget len (copy t) side (degree (colOf t))) :
    SelectorLowGroupedScheduledRoute J len resultBase where
  copy := copy
  side := fun _ => side
  degree := fun t => degree (colOf t)
  coefficient := fun t => (lowRunChannelPolynomial side
    (operand (rowOf t) (colOf t)) (channel (colOf t))).coeff (degree (colOf t))
  live := hLive
  base_eq := hBase
  id_eq := hID
  product_eq := by
    intro t ht
    rw [selectorLowGroupedPaddedTile_coeff J inside cap group coordinate labels raw degree
      hRows hInner hCols hA hB (rowOf t) (colOf t) (hGroup t ht) t ht (hRow t ht) (hCol t ht),
      hWindow t ht]

/-- A grouped tile's routed output now carries the cropped regional
channel coefficient itself, including the row's actual outer labels. -/
noncomputable def selectorLowGroupedRegionalRoute
    {w M k rows inner cols : ℕ} {Region : Type*}
    (J : SelectorTileScheduledJob w)
    (left right : WalshOperandWords (M+k) → ℤ) (QL QR : WalshBandBlock M k)
    (normalL normalR signsL signsR : Fin rows → Fin k → Bool)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (rL rR : Region) (hrL : rL ∈ regions) (hrR : rR ∈ regions)
    (insideL insideR : Fin k ⊕ Fin k → Prop) [decL : DecidablePred insideL] [decR : DecidablePred insideR]
    (hLN : ∀ j, insideL (.inl j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (hLO : ∀ j, insideL (.inr j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRN : ∀ j, insideR (.inl j) → binaryLocatorIndex M k QR (.inr j) ∈ sites rR)
    (hRO : ∀ j, insideR (.inr j) → binaryLocatorIndex M k QL (.inr j) ∈ sites rL)
    (side : Bool) (channel : Fin cols → Finset (LowRunSite M))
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
    (rowOf : ℕ → Fin rows) (colOf : ℕ → Fin cols)
    (len copy : ℕ → ℕ) (resultBase : ℤ)
    (hGroup : ∀ t < J.b.count, lowWindowMixedGroupKey inside (labels (rowOf t)) = group)
    (hr : ∀ t < J.b.count, J.rows t = finFunctionFinEquiv.symm (Fin.castLE hRows (rowOf t)))
    (hc : ∀ t < J.b.count, J.cols t = finFunctionFinEquiv.symm (Fin.castLE hCols (colOf t)))
    (hInside : inside = if side then insideR else insideL)
    (hCap : cap = if side then capR rR+capL rL else capL rL+capR rR)
    (hLabel : ∀ r, labels r = if side
      then Sum.elim (fun j => (normalR r j,signsR r j)) (fun j => (normalL r j,signsL r j))
      else Sum.elim (fun j => (normalL r j,signsL r j)) (fun j => (normalR r j,signsR r j)))
    (hRaw : ∀ j, raw j = if side
      then lowRunChannelRoot true (fun a => walshRegionalCrop regions sites capR capL right
        (a.1 ∘ (binaryLocatorIndex M k QR).symm,a.2 ∘ (binaryLocatorIndex M k QL).symm)) (channel j)
      else lowRunChannelRoot false (fun a => walshRegionalCrop regions sites capL capR left
        (a.1 ∘ (binaryLocatorIndex M k QL).symm,a.2 ∘ (binaryLocatorIndex M k QR).symm)) (channel j))
    (hLive : ∀ t < J.b.count, degree (colOf t) < len (copy t))
    (hBase : J.scatter.base = resultBase)
    (hID : ∀ t < J.b.count, J.request t = selectorLowRaggedTarget len (copy t) side (degree (colOf t))) :
    SelectorLowGroupedScheduledRoute J len resultBase where
  copy := copy
  side := fun _ => side
  degree := fun t => degree (colOf t)
  coefficient := fun t =>
    let cropL := walshRegionalCrop regions sites capL capR left
    let cropR := walshRegionalCrop regions sites capR capL right
    let r := rowOf t
    let factors := lowRunRawFactors (fun a b => cropL (a,b)) (fun a b => cropR (a,b))
      QL QR (normalL r) (normalR r) (signsL r) (signsR r)
    (lowRunChannelPolynomial side (if side then factors.right else factors.left)
      (channel (colOf t))).coeff (degree (colOf t))
  live := hLive
  base_eq := hBase
  id_eq := hID
  product_eq := by
    intro t ht
    exact selectorLowGroupedCroppedTile_coeff J left right QL QR
      (normalL (rowOf t)) (normalR (rowOf t)) (signsL (rowOf t)) (signsR (rowOf t))
      regions sites capL capR rL rR hrL hrR insideL insideR hLN hLO hRN hRO side (channel (colOf t))
      inside cap group coordinate labels raw degree hRows hInner hCols hA hB (rowOf t) (colOf t)
      (hGroup t ht) t ht (hr t ht) (hc t ht) hInside hCap (hLabel (rowOf t)) (hRaw (colOf t))

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The two authenticated tables read during high-job metadata setup. -/
def SelectorHighJobRouteReady {w : ℕ} (J : SelectorTileScheduledJob w)
    (lim : Limits) (mem : ℕ → ℤ) : Prop :=
  (∀ j < J.b.count, Limits.Addr lim (J.ids+j) ∧ mem (J.ids+j).toNat = J.request j) ∧
  ∀ j < J.b.count, Limits.Addr lim (J.offsets+J.request j) ∧
    mem (J.offsets+J.request j).toNat = J.offset j


/-- Run the route writer and then the shared job-preparation pipeline.
Both calls project their arguments from the immutable job row. -/
def selectorHighJobRoutedPreparationBody (pRoute pPrepare discard : ℕ)
    (routeArgs prepareArgs : List ℕ) : Stmt :=
  .call pRoute (routeArgs.map v) discard ;;
  .call pPrepare (prepareArgs.map v) 0





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
/-!
* `SdRead`: `h2q3k1bs_readjob`, `IMeets` of `walshWeightedReadJobBody` from an `IMeets` of the reader.
* `SdLeaf`: `h2q3k1bs_powers/desc/rows/map`, reader-free procedures via `IMeets.of_meets` at
  `h2Q3KLim lim top` + `h2Q3K_imeets_restrict` (post includes upper frame `top <= z -> mu' z = mu z`).
* `SdScat`: `h2q3k1bs_scatter`, the scatter loop (fill, then per-row readjob) as `IMeets`; the
  reader is given per row as `hRd` (frame outside `[fr, fr+RW)`).
* `SdSeq`: `h2q3k1bs_two`, two consecutive calls (second writes local 0).
* `SdBridge`: `h2q3k1bs_reader`, `H2Q3KOperOK` -> reader `IMeets` at descriptor words of row `i`.
* `SdChain`: layout `SdLay` and stage relations `SdPow/SdDesc/SdRows/SdMap/SdScat`.

* `SdCanon`: `h2q3k1bs_canon` (scatter with canonical stage-zero values).
* `SdProg`: `SdProg` (21 procedure indices) and `SdInst P s` (bodies installed).
* `SdMapped`: `h2q3k1bs_vargs`, `h2q3k1bs_call2` (two calls with local args; `mapped` unused).
* `SdPost`: `SdPostM`, `SdPostF` (postconditions).
  Layout chain: `tb ≤ pa`, `pa+L ≤ pb`, `pb+L ≤ pw`, `pw+bl ≤ dst`,
  `dst+cap ≤ rc`, `rc+7*12^L ≤ mp`, `mp+12^L ≤ dig`, `dig+(L+L)*12^L ≤ fr`, `fr+ReadWs ≤ top`.
  Needs depth `d+18`.
-/

end
