import Submission.M31
import Submission.M32
import Submission.M37
import Submission.M38
import Submission.M4
import Submission.M40
import Submission.M41
import Submission.M58
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Compiler Light.Filter2 ThreeSumApsp.WordRam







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

private def walshLocatorParityRound : Stmt :=
  .ite (M (v 1 +' v 5) =' v 3)
    (.ite (M (v 0 +' v 5) =' k 1) (.set 4 (k 1 -' v 4)) .skip) .skip

private theorem walshLocatorParityRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hWord : a.loc 1+a.loc 5 ∈ r) (hRow : a.loc 0+a.loc 5 ∈ r)
    (h : Exec lim P d walshLocatorParityRound a b t) :
    OracleNativeInitializedExec lim P d walshLocatorParityRound a b t r r ∧ b.mem = a.mem ∧
      ∀ i ≠ 4, b.loc i = a.loc i := by
  unfold walshLocatorParityRound at h ⊢
  cases h with
  | iteFalse hs hc hs' =>
    cases hs'
    exact ⟨.iteFalse hs hc (by exact ⟨⟨⟨trivial,trivial⟩,hWord⟩,trivial⟩) .skip,rfl,fun _ _ => rfl⟩
  | iteTrue hs hc h =>
    have hw : OracleNativeConditionReads a r (M (v 1 +' v 5) =' v 3) := by
      exact ⟨⟨⟨trivial,trivial⟩,hWord⟩,trivial⟩
    have hr : OracleNativeConditionReads a r (M (v 0 +' v 5) =' k 1) := by
      exact ⟨⟨⟨trivial,trivial⟩,hRow⟩,trivial⟩
    cases h with
    | iteFalse hs' hc' h =>
      cases h
      exact ⟨.iteTrue hs hc hw (.iteFalse hs' hc' hr .skip),rfl,fun _ _ => rfl⟩
    | iteTrue hs' hc' h =>
      cases h with
      | set hSet =>
        exact ⟨.iteTrue hs hc hw (.iteTrue hs' hc' hr (.set hSet (by trivial))),rfl,
          fun _ hi => Function.update_of_ne hi ..⟩

private theorem walshLocatorParityLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 5 <' v 2) (walshLocatorParityRound ;; .set 5 (v 5 +' k 1)))
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRow : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (hIdx : 0 ≤ a.loc 5) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      have hi : before.loc 5 < before.loc 2 := hc
      obtain ⟨hCore',hMem,hLoc⟩ := walshLocatorParityRound_initialized
        (hWord _ hIdx hi) (hRow _ hIdx hi) hCore
      cases hInc with
      | set hSafe =>
        obtain ⟨hTail,hTailMem⟩ := ih rfl
          (by simpa [Function.update_of_ne,hLoc 1 (by decide),hLoc 2 (by decide)] using hWord)
          (by simpa [Function.update_of_ne,hLoc 0 (by decide),hLoc 2 (by decide)] using hRow)
          (by simp [Expr.val,Op.eval,hLoc 5 (by decide)]; omega)
        exact ⟨.whileTrue hs hc (by trivial) (.seq hCore' (.set hSafe (by trivial))) hTail,
          hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The parity loop reads its word and matrix row within the actual column
count and leaves all memory unchanged. -/
theorem oracleLightWalshLocatorParityRow_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRow : OracleWalshInitializedRange r (a.loc 0) (a.loc 2))
    (h : Exec lim P d walshLocatorParityRowBody a b t) :
    OracleNativeInitializedExec lim P d walshLocatorParityRowBody a b t r r ∧ b.mem = a.mem := by
  unfold walshLocatorParityRowBody at h ⊢
  cases h with
  | seq hFor hFinish =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hSafe =>
        obtain ⟨hLoop',hMem⟩ := walshLocatorParityLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hWord)
          (by simpa [Function.update_of_ne] using hRow)
          (by simp [Expr.val])
        cases hFinish with
        | set hFin => exact ⟨.seq (.seq (.set hSafe (by trivial)) hLoop') (.set hFin (by trivial)),hMem⟩


private def walshLocatorRankRound (pRow : ℕ) : Stmt :=
  .call pRow [v 0 +' v 7 *' v 2,v 1,v 2,v 3] 8 ;;
  .set 5 (v 5 +' v 8 *' v 6) ;;
  .set 6 (v 6 +' v 6)

private theorem walshLocatorRankLoop_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ} {body : Stmt}
    (hLink : P[pRow]? = some walshLocatorParityRowBody)
    (h : Exec lim P d body a b t)
    (hBody : body = .while (v 7 <' v 4) (walshLocatorRankRound pRow ;; .set 7 (v 7 +' k 1)))
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      OracleWalshInitializedRange r (a.loc 0+i*a.loc 2) (a.loc 2))
    (hIdx : 0 ≤ a.loc 7) :
    OracleNativeInitializedExec lim P d body a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      unfold walshLocatorRankRound at hCore
      cases hCore with
      | seq hCall hTail =>
        cases hCall with
        | call hSafe hCode hDepth hRun =>
          rw [hLink,Option.some.injEq] at hCode
          cases hCode
          have hI : before.loc 7 < before.loc 4 := hc
          obtain ⟨hRow,hMem⟩ := oracleLightWalshLocatorParityRow_initialized
            (by simpa [frame,Expr.val] using hWord)
            (by simpa [frame,Expr.val,Op.eval] using hRows _ hIdx hI) hRun
          cases hTail with
          | seq hAcc hDouble =>
            cases hAcc with
            | set hAccSafe =>
              cases hDouble with
              | set hDoubleSafe =>
                cases hInc with
                | set hIncSafe =>
                  obtain ⟨hTail',hTailMem⟩ := ih rfl
                    (by simpa [Function.update_of_ne] using hWord)
                    (by simpa [Function.update_of_ne] using hRows)
                    (by simp [Expr.val,Op.eval,Function.update_of_ne]; omega)
                  exact ⟨.whileTrue hs hc (by trivial) (.seq
                    (.seq (.call hSafe (by simp [OracleNativeExpressionReads]) hLink hDepth hRow)
                      (.seq (.set hAccSafe (by trivial)) (.set hDoubleSafe (by trivial))))
                    (.set hIncSafe (by trivial))) hTail',hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- Every row in the actual rank scan reads from the same initialized raw
word and its own initialized matrix row. -/
theorem oracleLightWalshLocatorRank_initialized
    {lim : Limits} {P : Program} {d t pRow : ℕ} {a b : State} {r : Set ℤ}
    (hLink : P[pRow]? = some walshLocatorParityRowBody)
    (hWord : OracleWalshInitializedRange r (a.loc 1) (a.loc 2))
    (hRows : ∀ i : ℤ, 0 ≤ i → i < a.loc 4 →
      OracleWalshInitializedRange r (a.loc 0+i*a.loc 2) (a.loc 2))
    (h : Exec lim P d (walshLocatorRankBody pRow) a b t) :
    OracleNativeInitializedExec lim P d (walshLocatorRankBody pRow) a b t r r ∧ b.mem = a.mem := by
  unfold walshLocatorRankBody at h ⊢
  cases h with
  | seq hPower hTail =>
    cases hPower with
    | set hPowerSafe =>
      cases hTail with
      | seq hFor hFinish =>
        cases hFor with
        | seq hInit hLoop =>
          cases hInit with
          | set hSafe =>
            obtain ⟨hLoop',hMem⟩ := walshLocatorRankLoop_initialized hLink hLoop rfl
              (by simpa [Function.update_of_ne] using hWord)
              (by simpa [Function.update_of_ne] using hRows)
              (by simp [Expr.val])
            cases hFinish with
            | set hFin =>
              exact ⟨.seq (.set hPowerSafe (by trivial))
                (.seq (.seq (.set hSafe (by trivial)) hLoop') (.set hFin (by trivial))),hMem⟩






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

def oracleLightDenseSpan (r : Set ℤ) (base len : ℤ) : Prop :=
  ∀ i : ℤ, 0 ≤ i → i < len → base+i ∈ r

theorem oracleLightArenaEmit_initialized
    {lim : Limits} {P : Program} {d t start : ℕ} {a b : State} {r : Set ℤ}
    {es : List Expr}
    (h : Exec lim P d (selectorArenaEmit (v 0) start es) a b t)
    (hTerms : ∀ e ∈ es, oracleNativeRegisterExpr e = true) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorArenaEmit (v 0) start es) a b t r r' ∧
      oracleLightDenseSpan r' (a.loc 0+start) es.length := by
  induction es generalizing t start a b r with
  | nil =>
    cases h with
    | set hs => exact ⟨r,.set hs trivial,by intro i hi he; simp at he; omega⟩
  | cons e es ih =>
    unfold selectorArenaEmit at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store ha he hAddr =>
        obtain ⟨r',hTail',hSpan⟩ := ih (r := insert (a.loc 0+start) r) hTail (fun f hf => hTerms f (List.mem_cons_of_mem _ hf))
        have hRead : OracleNativeExpressionReads a r e := by
          have ht := hTerms e List.mem_cons_self
          clear hTerms he hTail hTail' hSpan
          induction e <;> simp_all [oracleNativeRegisterExpr,OracleNativeExpressionReads]
        refine ⟨r',.seq (.store ha he hAddr ⟨trivial,trivial⟩ hRead) hTail',?_⟩
        intro i hi hEnd
        by_cases hZero : i = 0
        · subst i
          apply hTail'.keeps
          simp
        · have h := hSpan (i-1) (by omega) (by simp at hEnd; omega)
          convert h using 1
          simp
          omega




private def denseBlockRound : Stmt :=
  .set 5 (v 0 +' k 2 *' v 4) ;;
  .set 6 (v 4 *' v 2) ;;
  .set 7 (v 1 -' v 6) ;;
  .store (v 5) (v 6) ;;
  .ite (v 7 <' v 2) (.store (v 5 +' k 1) (v 7)) (.store (v 5 +' k 1) (v 2))

private def denseBlockLoop : Stmt :=
  .while (v 4 <' v 3) (.seq denseBlockRound (.set 4 (v 4 +' k 1)))








end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The four metadata fields read by quotient-table preparation.
The first table leaves the second table's pointer and length intact. -/
structure OracleLightDensePowerContext (context : ℤ) (mem : ℕ → ℤ)
    (ready : Set ℤ) : Prop where
  fields : ∀ i ∈ ([5,6,11,12] : List ℤ), context+i ∈ ready
  base_nonneg : 0 ≤ context
  dest_nonneg : 0 ≤ mem (context+5).toNat
  count_nonneg : 0 ≤ mem (context+6).toNat
  second : ∀ i ∈ ([11,12] : List ℤ), 0 ≤ mem (context+i).toNat ∧
    (context+i < mem (context+5).toNat ∨
     mem (context+5).toNat + mem (context+6).toNat ≤ context+i)



/-- The sweep can read both quotient tables described by the setup context. -/
def OracleLightDensePowerTables (context : ℤ) (mem : ℕ → ℤ) (ready : Set ℤ) : Prop :=
  (∀ j : ℕ, (j : ℤ) < mem (context+6).toNat → mem (context+5).toNat+j ∈ ready) ∧
  (∀ j : ℕ, (j : ℤ) < mem (context+12).toNat → mem (context+11).toNat+j ∈ ready)


def oracleLightDenseSweepTrialBefore (initial metadata powered : State) : State :=
  ⟨Function.update (Function.update initial.loc 25 (metadata.loc 0)) 26 (powered.loc 0),
    powered.mem⟩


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
open Light Light.Filter2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate










private theorem walshMiddleXorDrop_initialized
    {lim : Limits} {P : Program} {d t arg : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d (walshMiddleXorDropBody arg) a b t) :
    OracleNativeInitializedExec lim P d (walshMiddleXorDropBody arg) a b t r r ∧ b.mem = a.mem := by
  unfold walshMiddleXorDropBody at h ⊢
  cases h with
  | iteTrue hs hc hSkip =>
    cases hSkip
    exact ⟨.iteTrue hs hc (by trivial) .skip,rfl⟩
  | iteFalse hs hc hRound =>
    cases hRound with
    | seq hBit hParity =>
      cases hBit with
      | set hb =>
        cases hParity with
        | set hp =>
          exact ⟨.iteFalse hs hc (by trivial) (.seq (.set hb (by trivial)) (.set hp (by trivial))),rfl⟩

private def oracleLightWalshXorRound : Stmt :=
  .set 7 (M (v 2 +' (v 3 -' k 1 -' v 6))) ;;
  .set 5 (k 0) ;;
  walshMiddleXorDropBody 0 ;;
  walshMiddleXorDropBody 1 ;;
  .set 4 (v 4 +' v 5 *' v 7)

private theorem oracleLightWalshXorRound_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hCell : a.loc 2+(a.loc 3-1-a.loc 6) ∈ r)
    (h : Exec lim P d oracleLightWalshXorRound a b t) :
    OracleNativeInitializedExec lim P d oracleLightWalshXorRound a b t r r ∧ b.mem = a.mem := by
  unfold oracleLightWalshXorRound at h ⊢
  cases h with | seq hRead h =>
  cases hRead with | set hSafe =>
  cases h with | seq hInit h =>
  cases hInit with | set hInit =>
  cases h with | seq hDrop0 h =>
  cases h with | seq hDrop1 hAcc =>
  cases hAcc with | set hAcc =>
  obtain ⟨h0,ha⟩ := walshMiddleXorDrop_initialized (r := r) hDrop0
  obtain ⟨h1,hb⟩ := walshMiddleXorDrop_initialized (r := r) hDrop1
  exact ⟨.seq (.set hSafe (by simpa [OracleNativeExpressionReads,Expr.val,Op.eval] using hCell))
    (.seq (.set hInit (by trivial)) (.seq h0 (.seq h1 (.set hAcc (by trivial))))),hb.trans ha⟩

private theorem oracleLightWalshXorLoop_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ} {s : Stmt}
    (h : Exec lim P d s a b t)
    (hBody : s = .while (v 6 <' v 3) (oracleLightWalshXorRound ;; .set 6 (v 6 +' k 1)))
    (hReady : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (hIdx : 0 ≤ a.loc 6) :
    OracleNativeInitializedExec lim P d s a b t r r ∧ b.mem = a.mem := by
  induction h with
  | whileFalse hs hc => cases hBody; exact ⟨.whileFalse hs hc (by trivial),rfl⟩
  | @whileTrue dep before mid after c s k₁ k₂ hs hc hRound _ _ ih =>
    cases hBody
    cases hRound with
    | seq hCore hInc =>
      have h2 := hCore.loc_eq_of_notMem_assigns (y := 2) (by decide +revert)
      have h3 := hCore.loc_eq_of_notMem_assigns (y := 3) (by decide +revert)
      have h6 := hCore.loc_eq_of_notMem_assigns (y := 6) (by decide +revert)
      have hc' : before.loc 6 < before.loc 3 := hc
      obtain ⟨hCore',hMem⟩ := oracleLightWalshXorRound_initialized
        (hReady (before.loc 3-1-before.loc 6) (by omega) (by omega)) hCore
      cases hInc with
      | set hIncSafe =>
        obtain ⟨hTail,hTailMem⟩ := ih rfl
          (by simpa [Function.update_of_ne,h2,h3] using hReady)
          (by simp [Expr.val,Op.eval,h6]; omega)
        exact ⟨.whileTrue hs hc (by trivial) (.seq hCore' (.set hIncSafe (by trivial))) hTail,
          hTailMem.trans hMem⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hBody

/-- The shift routine walks the initialized powers from high to low and
keeps memory unchanged. -/
theorem oracleLightWalshMiddleXor_initialized
    {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (hReady : OracleWalshInitializedRange r (a.loc 2) (a.loc 3))
    (h : Exec lim P d walshMiddleXorBody a b t) :
    OracleNativeInitializedExec lim P d walshMiddleXorBody a b t r r ∧ b.mem = a.mem := by
  unfold walshMiddleXorBody at h ⊢
  cases h with
  | seq hFor hRet =>
    cases hFor with
    | seq hInit hLoop =>
      cases hInit with
      | set hInitSafe =>
        obtain ⟨hLoop',hMem⟩ := oracleLightWalshXorLoop_initialized hLoop rfl
          (by simpa [Function.update_of_ne] using hReady) (by simp [Expr.val])
        cases hRet with
        | set hRetSafe =>
          exact ⟨.seq (.seq (.set hInitSafe (by trivial)) hLoop') (.set hRetSafe (by trivial)),hMem⟩










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

theorem oracleLightStoreRegisterList_initialized
    {lim : Limits} {P : Program} {d t offset : ℕ} {a b : State} {r : Set ℤ}
    (slots : List ℕ)
    (h : Exec lim P d (selectorArenaEmit (v 0) offset (slots.map v)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d (selectorArenaEmit (v 0) offset (slots.map v))
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 0+offset) slots.length := by
  induction slots generalizing offset a b r t with
  | nil =>
    change Exec lim P d (.set 0 (k 0)) a b t at h
    cases h with
    | set hs => exact ⟨r,.set hs (by trivial),by intro i hi hj; simp at hj; omega⟩
  | cons slot slots ih =>
    simp only [List.map_cons,selectorArenaEmit] at h ⊢
    cases h with
    | seq hStore hTail =>
      cases hStore with
      | store hs hv ha =>
        obtain ⟨final,hTrack,hCells⟩ := ih (r := insert (a.loc 0+(offset : ℤ)) r) hTail
        have hFirst : a.loc 0+(offset : ℤ) ∈ final :=
          hTrack.keeps (Set.mem_insert _ _)
        refine ⟨final,.seq (.store hs hv ha (by trivial) (by trivial)) hTrack,?_⟩
        intro i hi hlo
        by_cases hi0 : i = 0
        · simpa [hi0] using hFirst
        · have hlt : i-1 < (slots.length : ℤ) := by simp at hlo; omega
          have hc := hCells (i-1) (by omega) hlt
          simpa [Nat.cast_add,add_assoc] using hc





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light

theorem selectorNatDivmod_initialized
    {lim : Limits} {P : Program} {d t pMod pQuot : ℕ} {a b : State} {r : Set ℤ}
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (h : Exec lim P d (selectorNatDivmodBody pMod pQuot) a b t)
    (hPowers : oracleLightDenseSpan r (a.loc 3) (a.loc 4)) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorNatDivmodBody pMod pQuot) a b t r r' ∧
      a.loc 5 ∈ r' := by
  unfold selectorNatDivmodBody at h ⊢
  cases h with | seq hRem hTail =>
  cases hRem with | call hs hm' hd hRemRun =>
  rw [hm,Option.some.injEq] at hm'
  cases hm'
  obtain ⟨r₁,hRem'⟩ := oracleLightEmod_initialized (r := r) hRemRun
  cases hTail with | seq hQuot hStore =>
  cases hQuot with | call hs' hq' hd' hQuotRun =>
  rw [hq,Option.some.injEq] at hq'
  cases hq'
  have hPowers' : oracleLightDenseSpan r₁ (a.loc 3) (a.loc 4) :=
    fun i hi hj => hRem'.keeps (hPowers i hi hj)
  have hQuot' := oracleLightExactQuotient_initialized (r := r₁) hQuotRun
    (by simpa [frame,Expr.val,Op.eval,Function.update_of_ne,oracleLightDenseSpan] using hPowers')
  cases hStore with | store ha he hAddr =>
  refine ⟨_,.seq (.call hs (by simp [OracleNativeExpressionReads]) hm hd hRem')
    (.seq (.call hs' (by simp [OracleNativeExpressionReads]) hq hd' hQuot')
      (.store ha he hAddr trivial trivial)),?_⟩
  simp [Expr.val,Function.update_of_ne]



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

private def oracleLightCompactNormalRound : Stmt :=
  .ite (M (v 0 +' (v 1 -' k 1 -' v 4)) <' k 2)
    (.set 2 (v 2 +' v 3 *' M (v 0 +' (v 1 -' k 1 -' v 4))) ;;
      .set 3 (k 2 *' v 3)) .skip





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightPrivateMaskRound : Stmt :=
  .ite (k 1 <' M (v 0 +' v 3)) (.set 2 (v 2 +' v 2 +' k 1)) (.set 2 (v 2 +' v 2))







private def oracleLightMaskLookupRound (pStep : ℕ) : Stmt :=
  .call pStep [v 5,M (v 4 +' (v 0 -' v 6 -' k 1)),v 1,v 2,v 3] 5










end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def oracleLightRawCountRound : Stmt :=
  .ite (M (v 0 +' v 4) =' v 2) (.set 3 (v 3 +' k 1)) .skip





private def oracleLightLocatorPhysicalContextExpr (i : ℕ) : Expr :=
  if i = 0 ∨ i = 25 then v 0
  else if i = 4 ∨ i = 26 then v 1
  else if i = 31 then v 2
  else M (v 3 +' k i)












end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Extend every sparse prefix by one supported outer digit. Its rank
contribution is added and its weight is multiplied into the prefix. -/
def selectorLowSparseExtendBody : Stmt :=
  .for 7 (v 4)
    (.store (v 2 +' v 7) (M (v 0 +' v 7) +' v 5) ;;
     .store (v 3 +' v 7) (M (v 1 +' v 7) *' v 6)) ;;
  .set 0 (k 0)

theorem selectorLowSparseExtend_meets {lim : Limits} {P : Program}
    {d entry srcRank srcWeight dstRank dstWeight count delta : ℕ} {μ : ℕ → ℤ}
    (index : ℕ → ℕ) (weight : ℕ → ℤ) (factor : ℤ)
    (he : P[entry]? = some selectorLowSparseExtendBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSR : srcRank+count ≤ lim.space) (hSW : srcWeight+count ≤ lim.space)
    (hDR : dstRank+count ≤ lim.space) (hDW : dstWeight+count ≤ lim.space)
    (hSep : Apart dstRank count dstWeight count)
    (hSource : ∀ j < count,
      (Outside dstRank count (srcRank+j) ∧ Outside dstWeight count (srcRank+j)) ∧
      (Outside dstRank count (srcWeight+j) ∧ Outside dstWeight count (srcWeight+j)))
    (hData : ∀ j < count, μ (srcRank+j) = (index j : ℤ) ∧ μ (srcWeight+j) = weight j)
    (hValues : ∀ j < count, (index j : ℤ)+delta ≤ lim.word ∧ |weight j*factor| ≤ lim.word) :
    Meets lim P entry d [srcRank,srcWeight,dstRank,dstWeight,count,delta,factor] μ (80*count+20)
      (fun _ out =>
        (∀ j < count, out (dstRank+j) = (index j : ℤ)+delta ∧
          out (dstWeight+j) = weight j*factor) ∧
        ∀ i, Outside dstRank count i → Outside dstWeight count i → out i = μ i) := by
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < j, mem (dstRank+i) = (index i : ℤ)+delta ∧ mem (dstWeight+i) = weight i*factor) ∧
      ∀ i, Outside dstRank count i → Outside dstWeight count i → mem i = μ i
  have hCount : (count : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSparseExtendBody
  refine Ends.next (80*count+10) (Ends.forScratch [] Inv count 70
    ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hCount ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hFrame⟩ := hInv
    obtain ⟨⟨hR1,hR2⟩,⟨hW1,hW2⟩⟩ := hSource j hj
    obtain ⟨hR,hW⟩ := hData j hj
    obtain ⟨hRFit,hWFit⟩ := hValues j hj
    have hWBounds := abs_le.mp hWFit
    have hRank : mem (srcRank+j) = (index j : ℤ) := (hFrame _ hR1 hR2).trans hR
    have hWeight : mem (srcWeight+j) = weight j := (hFrame _ hW1 hW2).trans hW
    have hWeightSep : srcWeight+j ≠ dstRank+j := by unfold Outside at hW1; omega
    have hRankAddr : ((srcRank : ℤ)+(j : ℤ)).toNat = srcRank+j := by omega
    have hWeightAddr : ((srcWeight : ℤ)+(j : ℤ)).toNat = srcWeight+j := by omega
    light_store (dstRank+j) ((index j : ℤ)+delta) using hRank,hRankAddr,Nat.cast_add
    light_store (dstWeight+j) (weight j*factor) using hWeight,hWeightAddr,Nat.cast_add,Function.update_of_ne hWeightSep
    refine ⟨?_,?_⟩
    · intro i hi
      have hDifferent : dstRank+i ≠ dstWeight+j := by unfold Apart at hSep; omega
      dsimp only
      by_cases hij : i = j
      · subst i
        simp [Function.update_of_ne hDifferent]
      · have hPrev := hWritten i (by omega)
        constructor
        · rw [Function.update_of_ne hDifferent,Function.update_of_ne (by omega),hPrev.1]
        · rw [Function.update_of_ne (by omega),Function.update_of_ne (by unfold Apart at hSep; omega),
            hPrev.2]
    · intro i hR hW
      dsimp only
      rw [Function.update_of_ne (by unfold Outside at hW; omega),
        Function.update_of_ne (by unfold Outside at hR; omega),hFrame i hR hW]
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- Enumerating a product of local supports creates no duplicate terms
when both the prior prefixes and the new digit choices are injective. -/
def selectorLowSparseExtendOrder {A B : Type*} {count choices : ℕ}
    (prior : Fin count ↪ A) (digit : Fin choices ↪ B) :
    Fin (choices*count) ↪ A × B where
  toFun t := (prior (finProdFinEquiv.symm t).2,digit (finProdFinEquiv.symm t).1)
  inj' := by
    intro x y h
    apply finProdFinEquiv.symm.injective
    exact Prod.ext (digit.injective (congrArg Prod.snd h))
      (prior.injective (congrArg Prod.fst h))


/-- Extend the schedule by every supported digit at one coordinate.
Each choice writes one contiguous slab in both output columns. -/
def selectorLowSparseLayerBody (pExtend : ℕ) : Stmt :=
  .for 8 (v 5)
    (.call pExtend [v 0,v 1,v 2 +' v 8 *' v 4,v 3 +' v 8 *' v 4,v 4,
      M (v 6 +' v 8),M (v 7 +' v 8)] 9) ;;
  .set 0 (k 0)

theorem selectorLowSparseLayer_meets {lim : Limits} {P : Program}
    {d entry pExtend srcRank srcWeight dstRank dstWeight count choices deltaPtr factorPtr : ℕ}
    {μ : ℕ → ℤ} (index delta : ℕ → ℕ) (weight factor : ℕ → ℤ)
    (he : P[entry]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSR : srcRank+count ≤ lim.space) (hSW : srcWeight+count ≤ lim.space)
    (hDR : dstRank+choices*count ≤ lim.space) (hDW : dstWeight+choices*count ≤ lim.space)
    (hD : deltaPtr+choices ≤ lim.space) (hF : factorPtr+choices ≤ lim.space)
    (hSep : Apart dstRank (choices*count) dstWeight (choices*count))
    (hSource : ∀ j < count,
      (Outside dstRank (choices*count) (srcRank+j) ∧ Outside dstWeight (choices*count) (srcRank+j)) ∧
      (Outside dstRank (choices*count) (srcWeight+j) ∧ Outside dstWeight (choices*count) (srcWeight+j)))
    (hChoice : ∀ j < choices,
      (Outside dstRank (choices*count) (deltaPtr+j) ∧ Outside dstWeight (choices*count) (deltaPtr+j)) ∧
      (Outside dstRank (choices*count) (factorPtr+j) ∧ Outside dstWeight (choices*count) (factorPtr+j)))
    (hData : ∀ j < count, μ (srcRank+j) = (index j : ℤ) ∧ μ (srcWeight+j) = weight j)
    (hDigits : ∀ i < choices, μ (deltaPtr+i) = (delta i : ℤ) ∧ μ (factorPtr+i) = factor i)
    (hValues : ∀ i < choices, ∀ j < count,
      (index j : ℤ)+delta i ≤ lim.word ∧ |weight j*factor i| ≤ lim.word) :
    Meets lim P entry d [srcRank,srcWeight,dstRank,dstWeight,count,choices,deltaPtr,factorPtr] μ
      (choices*(80*count+75)+20)
      (fun _ out =>
        (∀ i < choices, ∀ j < count, out (dstRank+i*count+j) = (index j : ℤ)+delta i ∧
          out (dstWeight+i*count+j) = weight j*factor i) ∧
        ∀ i, Outside dstRank (choices*count) i → Outside dstWeight (choices*count) i → out i = μ i) := by
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ a < i, ∀ j < count, mem (dstRank+a*count+j) = (index j : ℤ)+delta a ∧
      mem (dstWeight+a*count+j) = weight j*factor a) ∧
    ∀ a, Outside dstRank (choices*count) a → Outside dstWeight (choices*count) a → mem a = μ a
  have hChoices : (choices : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSparseLayerBody
  refine Ends.next (choices*(80*count+75)+10) (Ends.forScratch [9] Inv choices (80*count+65)
    ⟨by simp,fun _ _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hChoices ?_) ?_
  · intro i loc mem hi hInv
    obtain ⟨hWritten,hFrame⟩ := hInv
    have hEnd := Nat.mul_le_mul_right count (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hEnd
    have hOffset : 0 ≤ (i : ℤ)*(count : ℤ) := by positivity
    have hRankAddr : (dstRank : ℤ)+(i : ℤ)*(count : ℤ) ≤ lim.word := by
      exact_mod_cast (show ((dstRank+i*count : ℕ) : ℤ) ≤ lim.word by omega)
    have hWeightAddr : (dstWeight : ℤ)+(i : ℤ)*(count : ℤ) ≤ lim.word := by
      exact_mod_cast (show ((dstWeight+i*count : ℕ) : ℤ) ≤ lim.word by omega)
    have hOutsideR (a : ℕ) (ha : Outside dstRank (choices*count) a) :
        Outside (dstRank+i*count) count a := by unfold Outside at *; omega
    have hOutsideW (a : ℕ) (ha : Outside dstWeight (choices*count) a) :
        Outside (dstWeight+i*count) count a := by unfold Outside at *; omega
    have hInputs (j : ℕ) (hj : j < count) :
        (Outside (dstRank+i*count) count (srcRank+j) ∧
          Outside (dstWeight+i*count) count (srcRank+j)) ∧
        (Outside (dstRank+i*count) count (srcWeight+j) ∧
          Outside (dstWeight+i*count) count (srcWeight+j)) := by
      obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hSource j hj
      exact ⟨⟨hOutsideR _ h1,hOutsideW _ h2⟩,⟨hOutsideR _ h3,hOutsideW _ h4⟩⟩
    have hInputData (j : ℕ) (hj : j < count) :
        mem (srcRank+j) = (index j : ℤ) ∧ mem (srcWeight+j) = weight j := by
      obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hSource j hj
      exact ⟨(hFrame _ h1 h2).trans (hData j hj).1,(hFrame _ h3 h4).trans (hData j hj).2⟩
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := hChoice i hi
    have hDelta : mem ((deltaPtr : ℤ)+(i : ℤ)).toNat = (delta i : ℤ) := by
      rw [show ((deltaPtr : ℤ)+(i : ℤ)).toNat = deltaPtr+i by omega,hFrame _ h1 h2]
      exact (hDigits i hi).1
    have hFactor : mem ((factorPtr : ℤ)+(i : ℤ)).toNat = factor i := by
      rw [show ((factorPtr : ℤ)+(i : ℤ)).toNat = factorPtr+i by omega,hFrame _ h3 h4]
      exact (hDigits i hi).2
    have hDelta' : mem (deltaPtr+i) = (delta i : ℤ) :=
      (hFrame _ h1 h2).trans (hDigits i hi).1
    have hFactor' : mem (factorPtr+i) = factor i :=
      (hFrame _ h3 h4).trans (hDigits i hi).2
    have hCall := selectorLowSparseExtend_meets (d := d+1) (μ := mem)
      (dstRank := dstRank+i*count) (dstWeight := dstWeight+i*count)
      index weight (factor i) hExtend hSpace hSR hSW (by omega) (by omega)
      (by unfold Apart at *; omega) hInputs hInputData (hValues i hi)
    refine Ends.callTo hCall ?_
      (by light_side [hDelta,hFactor,hDelta',hFactor',Nat.cast_add,Nat.cast_mul])
      hDepth (by light_time)
    intro ret out hOut
    refine ⟨?_,?_⟩
    · intro a ha j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | ha'
      · exact hOut.1 j hj
      · have hPrev := Nat.mul_le_mul_right count (Nat.succ_le_of_lt ha')
        rw [Nat.succ_mul] at hPrev
        have hr : Outside (dstRank+i*count) count (dstRank+a*count+j) := Or.inl (by omega)
        have hw : Outside (dstWeight+i*count) count (dstWeight+a*count+j) := Or.inl (by omega)
        have hr' : Outside (dstWeight+i*count) count (dstRank+a*count+j) := by
          unfold Apart at hSep
          unfold Outside
          omega
        have hw' : Outside (dstRank+i*count) count (dstWeight+a*count+j) := by
          unfold Apart at hSep
          unfold Outside
          omega
        exact ⟨(hOut.2 _ hr hr').trans (hWritten a ha' j hj).1,
          (hOut.2 _ hw' hw).trans (hWritten a ha' j hj).2⟩
    · intro a ha hb
      exact (hOut.2 a (hOutsideR a ha) (hOutsideW a hb)).trans (hFrame a ha hb)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    have h := Nat.mul_le_mul_left choices (show 1+(80*count+65)+7 ≤ 80*count+75 by omega)
    omega
  · omega


private def sparseScheduleCoordinate (pLayer : ℕ) : Stmt :=
  .set 10 (M (v 5 +' k 3 *' v 9)) ;;
  .call pLayer [v 0,v 1,v 2,v 3,v 6,v 10,
    M (v 5 +' k 3 *' v 9 +' k 1),M (v 5 +' k 3 *' v 9 +' k 2)] 13 ;;
  .set 11 (v 0) ;;
  .set 12 (v 1) ;;
  .set 0 (v 2) ;;
  .set 1 (v 3) ;;
  .set 2 (v 11) ;;
  .set 3 (v 12) ;;
  .set 6 (v 6 *' v 10)

/-- Alternate the two column pairs while growing the sparse product. The
descriptor row gives the number of choices and their two column bases. -/
def selectorLowSparseScheduleBody (pLayer : ℕ) : Stmt :=
  .while (v 9 <' v 4)
    (sparseScheduleCoordinate pLayer ;; .set 9 (v 9 +' k 1))

theorem selectorLowSparseSchedule_meets {lim : Limits} {P : Program}
    {d entry pLayer rankA weightA rankB weightB dim descriptors : ℕ} {μ : ℕ → ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ)
    (indices : ℕ → ℕ → ℕ) (weights : ℕ → ℕ → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hCount : ∀ i ≤ dim, (count i : ℤ) ≤ lim.word)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hWords : ∀ i < dim, (choices i : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim,
      μ (descriptors+3*i) = (choices i : ℤ) ∧ μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hKeep : ∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j))
    (hInitial : ∀ j < count 0, μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j)
    (hLayer : ∀ i < dim, ∀ mem : ℕ → ℤ,
      (∀ z, keep z → mem z = μ z) →
      (∀ j < count i,
        mem ((selectorLowPrivateBuffers rankA rankB i).1+j) = (indices i j : ℤ) ∧
        mem ((selectorLowPrivateBuffers weightA weightB i).1+j) = weights i j) →
      Meets lim P pLayer (d+1)
        [(selectorLowPrivateBuffers rankA rankB i).1,(selectorLowPrivateBuffers weightA weightB i).1,
         (selectorLowPrivateBuffers rankA rankB i).2,(selectorLowPrivateBuffers weightA weightB i).2,
         count i,choices i,deltaPtr i,factorPtr i] mem (choices i*(80*count i+75)+20)
        (fun _ out => (∀ j < count (i+1),
          out ((selectorLowPrivateBuffers rankA rankB i).2+j) = (indices (i+1) j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB i).2+j) = weights (i+1) j) ∧
          ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,count 0] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  let r := selectorLowPrivateBuffers rankA rankB
  let w := selectorLowPrivateBuffers weightA weightB
  let args (i : ℕ) (a b c ret : ℤ) : List ℤ :=
    [(r i).1,(w i).1,(r i).2,(w i).2,dim,descriptors,count i,0,0,i,a,b,c,ret]
  let Inv (i : ℕ) (σ : State) :=
    ∃ (a b c ret : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args i a b c ret),mem⟩ ∧
      (∀ j < count i, mem ((r i).1+j) = (indices i j : ℤ) ∧ mem ((w i).1+j) = weights i j) ∧
      ∀ z, keep z → mem z = μ z
  let fuel (i : ℕ) := choices i*(80*count i+75)+100
  apply Meets.of_body he
  unfold selectorLowSparseScheduleBody
  refine (Ends.while (Q := Inv dim) Inv dim fuel ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨0,0,0,0,μ,?_,hInitial,fun _ _ => rfl⟩
    rw [show args 0 0 0 0 0 =
      ([rankA,weightA,rankB,weightB,dim,descriptors,count 0] : List ℤ) ++ List.replicate 7 0 by
        simp [args,r,w,selectorLowPrivateBuffers,List.replicate_succ]]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [rankA,weightA,rankB,weightB,dim,descriptors,count 0] 7).symm
  · intro i σ hi hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    have hRow (j : ℕ) (hj : j < 3) : mem (descriptors+3*i+j) = μ (descriptors+3*i+j) :=
      hFrame _ (hKeep i hi j hj)
    have hRead0 : mem (descriptors+3*i) = (choices i : ℤ) :=
      (by simpa using hRow 0 (by decide) : mem (descriptors+3*i) = μ (descriptors+3*i)).trans
        (hRead i hi).1
    have hRead1 := (hRow 1 (by decide)).trans (hRead i hi).2.1
    have hRead2 := (hRow 2 (by decide)).trans (hRead i hi).2.2
    have hAddr (j : ℤ) (hj : 0 ≤ j) :
        ((descriptors : ℤ)+3*(i : ℤ)+j).toNat = descriptors+3*i+j.toNat := by omega
    have hAddr0 : ((descriptors : ℤ)+3*(i : ℤ)).toNat = descriptors+3*i := by omega
    have hN := hCount i (by omega)
    have hN' := hCount (i+1) (by omega)
    have hC := hWords i hi
    have hMul : (count i : ℤ)*(choices i : ℤ) = (count (i+1) : ℤ) := by
      rw [hRec i hi,Nat.cast_mul,mul_comm]
    have hRemaining : fuel i = choices i*(80*count i+75)+100 := rfl
    have hCall := hLayer i hi mem hFrame hData
    refine ⟨by light_side [args],by light_side [args],?_⟩
    unfold sparseScheduleCoordinate
    light_set (choices i : ℤ) using args,hAddr0,hRead0
    light_call hCall using args,r,w,hAddr _ (by decide : (0 : ℤ) ≤ 1),hAddr _ (by decide : (0 : ℤ) ≤ 2),hRead1,hRead2 with ret' out hOut
    light_set ((r i).1 : ℤ) using args
    light_set ((w i).1 : ℤ) using args
    light_set ((r i).2 : ℤ) using args
    light_set ((w i).2 : ℤ) using args
    light_set ((r i).1 : ℤ) using args
    light_set ((w i).1 : ℤ) using args
    light_set (count (i+1) : ℤ) using args,hMul
    refine Ends.setTo ((i+1 : ℕ) : ℤ) ?_ (by light_side [args]) (by light_time)
    refine ⟨choices i,(r i).1,(w i).1,ret',out,?_,hOut.1,?_⟩
    · simp [args,r,w,selectorLowPrivateBuffers,setLocal]
    · exact fun z hz => (hOut.2 z hz).trans (hFrame z hz)
  · intro σ hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    exact ⟨by light_side [args],by light_side [args],⟨a,b,c,ret,mem,rfl,hData,hFrame⟩⟩
  · simp only [Cond.cost,Expr.cost]
    have hSum : ∑ i ∈ Finset.range dim, (1+1+1+1+fuel i) ≤
        ∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp [fuel]
      omega
    omega
  · intro σ hInv
    obtain ⟨a,b,c,ret,mem,rfl,hData,hFrame⟩ := hInv
    exact ⟨rfl,hData,hFrame⟩


/-- Run the fixed sparse layer at every coordinate. The recurrence is
specified on the contiguous choice slabs emitted by the layer. -/
theorem selectorLowSparseScheduleLayers_meets {lim : Limits} {P : Program}
    {d entry pLayer pExtend rankA weightA rankB weightB dim descriptors : ℕ} {μ : ℕ → ℤ}
    (count choices deltaPtr factorPtr : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (factor : ℕ → ℕ → ℤ) (indices : ℕ → ℕ → ℕ) (weights : ℕ → ℕ → ℤ)
    (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : (dim : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hCount : ∀ i ≤ dim, (count i : ℤ) ≤ lim.word)
    (hRec : ∀ i < dim, count (i+1) = choices i*count i)
    (hWords : ∀ i < dim, (choices i : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim,
      μ (descriptors+3*i) = (choices i : ℤ) ∧ μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ))
    (hKeep : ∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j))
    (hInitial : ∀ j < count 0, μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j)
    (hBuffers : ∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space)
    (hOutputSep : ∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i))
    (hInputSep : ∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j)))
    (hKeepSep : ∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z)
    (hLocal : ∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space)
    (hLocalKeep : ∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a))
    (hLocalData : ∀ i < dim, ∀ a < choices i,
      μ (deltaPtr i+a) = (delta i a : ℤ) ∧ μ (factorPtr i+a) = factor i a)
    (hValues : ∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word)
    (hTransition : ∀ i < dim, ∀ a < choices i, ∀ j < count i,
      indices (i+1) (a*count i+j) = indices i j+delta i a ∧
      weights (i+1) (a*count i+j) = weights i j*factor i a) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,count 0] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (indices dim j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weights dim j) ∧
        ∀ z, keep z → out z = μ z) := by
  refine selectorLowSparseSchedule_meets count choices deltaPtr factorPtr indices weights keep
    he (by omega) hSpace hSmall hDim hDescriptors hCount hRec hWords hRead hKeep hInitial ?_
  intro i hi mem hFrame hInput
  let r := selectorLowPrivateBuffers rankA rankB i
  let w := selectorLowPrivateBuffers weightA weightB i
  have hr : (selectorLowPrivateBuffers rankA rankB (i+1)).1 = r.2 := rfl
  have hw : (selectorLowPrivateBuffers weightA weightB (i+1)).1 = w.2 := rfl
  have hNext : r.2+choices i*count i ≤ lim.space ∧ w.2+choices i*count i ≤ lim.space := by
    rw [← hRec i hi,← hr,← hw]
    exact hBuffers (i+1) (by omega)
  have hSep : Apart r.2 (choices i*count i) w.2 (choices i*count i) := by
    rw [← hRec i hi,← hr,← hw]
    exact hOutputSep (i+1) (by omega)
  have hOutside (z : ℕ) (hz : keep z) :
      Outside r.2 (choices i*count i) z ∧ Outside w.2 (choices i*count i) z := by
    rw [← hRec i hi]
    exact hKeepSep i hi z hz
  have hSource (j : ℕ) (hj : j < count i) :
      (Outside r.2 (choices i*count i) (r.1+j) ∧
       Outside w.2 (choices i*count i) (r.1+j)) ∧
      (Outside r.2 (choices i*count i) (w.1+j) ∧
       Outside w.2 (choices i*count i) (w.1+j)) := by
    rw [← hRec i hi]
    exact hInputSep i hi j hj
  have hRun := selectorLowSparseLayer_meets (d := d+1) (μ := mem)
    (dstRank := r.2) (dstWeight := w.2) (indices i) (delta i) (weights i) (factor i)
    hLayer hExtend hDepth hSpace (hBuffers i (by omega)).1 (hBuffers i (by omega)).2
    hNext.1 hNext.2 (hLocal i hi).1 (hLocal i hi).2 hSep hSource
    (fun a ha => ⟨hOutside _ (hLocalKeep i hi a ha).1,hOutside _ (hLocalKeep i hi a ha).2⟩)
    hInput (fun a ha => ⟨(hFrame _ (hLocalKeep i hi a ha).1).trans (hLocalData i hi a ha).1,
      (hFrame _ (hLocalKeep i hi a ha).2).trans (hLocalData i hi a ha).2⟩) (hValues i hi)
  refine hRun.mono le_rfl ?_
  intro _ out h
  refine ⟨?_,fun z hz => h.2 z (hOutside z hz).1 (hOutside z hz).2⟩
  intro j hj
  rw [hRec i hi] at hj
  have hp : 0 < count i := by
    by_contra! hzero
    have heq : count i = 0 := by omega
    simp [heq] at hj
  let a := j / count i
  let b := j % count i
  have ha : a < choices i := by
    dsimp [a]
    rw [Nat.div_lt_iff_lt_mul hp]
    simpa [Nat.mul_comm] using hj
  have hb : b < count i := Nat.mod_lt _ hp
  have hAddr : a*count i+b = j := by
    simpa [a,b,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j (count i)
  have hData := h.1 a ha b hb
  have hStep := hTransition i hi a ha b hb
  rw [hAddr] at hStep
  change out (r.2+a*count i+b) = _ ∧ out (w.2+a*count i+b) = _ at hData
  rw [Nat.add_assoc,hAddr,Nat.add_assoc,hAddr] at hData
  exact ⟨hData.1.trans (by exact_mod_cast hStep.1.symm),hData.2.trans hStep.2.symm⟩

/-- The write position of a nonzero local digit is the number of
nonzero weights at smaller digits. -/
def selectorLowLocalSupportCount (weight : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | j+1 => selectorLowLocalSupportCount weight j + if weight j = 0 then 0 else 1

theorem selectorLowLocalSupportCount_le (weight : ℕ → ℤ) (n : ℕ) :
    selectorLowLocalSupportCount weight n ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih => unfold selectorLowLocalSupportCount; split <;> omega

theorem selectorLowLocalSupportCount_mono (weight : ℕ → ℤ) :
    Monotone (selectorLowLocalSupportCount weight) :=
  monotone_nat_of_le_succ fun j => by
    rw [selectorLowLocalSupportCount]
    split <;> omega


theorem selectorLowLocalSupportCount_covers (weight : ℕ → ℤ) (radix q : ℕ)
    (hq : q < selectorLowLocalSupportCount weight radix) :
    ∃ j < radix, weight j ≠ 0 ∧ selectorLowLocalSupportCount weight j = q := by
  induction radix with
  | zero => simp [selectorLowLocalSupportCount] at hq
  | succ radix ih =>
    by_cases h : q < selectorLowLocalSupportCount weight radix
    · obtain ⟨j,hj,hw,hj'⟩ := ih h
      exact ⟨j,by omega,hw,hj'⟩
    · rw [selectorLowLocalSupportCount] at hq
      split at hq
      · omega
      · exact ⟨radix,by omega,by assumption,by omega⟩

/-- Scan a coordinate's dense local weight row, writing only the supported
digits as rank contributions and weights. -/
def selectorLowLocalSupportBody : Stmt :=
  .for 5 (v 1)
    (.set 7 (M (v 0 +' v 5)) ;;
     .ite (v 7 =' k 0) .skip
       (.store (v 2 +' v 6) (v 5 *' v 4) ;;
        .store (v 3 +' v 6) (v 7) ;;
        .set 6 (v 6 +' k 1))) ;;
  .set 0 (v 6)

theorem selectorLowLocalSupport_meets {lim : Limits} {P : Program}
    {d entry src radix dstRank dstWeight stride : ℕ} {μ : ℕ → ℤ}
    (weight : ℕ → ℤ)
    (he : P[entry]? = some selectorLowLocalSupportBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hSrc : src+radix ≤ lim.space)
    (hDR : dstRank+radix ≤ lim.space) (hDW : dstWeight+radix ≤ lim.space)
    (hSep : Apart dstRank radix dstWeight radix)
    (hSR : Apart src radix dstRank radix) (hSW : Apart src radix dstWeight radix)
    (hData : ∀ j < radix, μ (src+j) = weight j ∧ |weight j| ≤ lim.word)
    (hStride : ((radix*stride : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [src,radix,dstRank,dstWeight,stride] μ (90*radix+20)
      (fun ret out => ret = (selectorLowLocalSupportCount weight radix : ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ a, Outside dstRank radix a → Outside dstWeight radix a → out a = μ a) := by
  let size := selectorLowLocalSupportCount weight
  let args (j : ℕ) (last : ℤ) : List ℤ :=
    [src,radix,dstRank,dstWeight,stride,j,size j,last]
  let Inv (j : ℕ) (σ : State) :=
    ∃ (last : ℤ) (mem : ℕ → ℤ), σ = ⟨frame (args j last),mem⟩ ∧
      (∀ a < j, weight a ≠ 0 →
        mem (dstRank+size a) = ((a*stride : ℕ) : ℤ) ∧ mem (dstWeight+size a) = weight a) ∧
      ∀ a, Outside dstRank radix a → Outside dstWeight radix a → mem a = μ a
  have hRadix : (radix : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowLocalSupportBody
  refine Ends.pieceThen (T₁ := 90*radix+10)
    (Ends.for (Q := Inv radix) Inv radix 80 ?_ ?_ ?_ ?_ hRadix ?_) ?_ ?_
  · refine ⟨0,μ,?_,by simp,fun _ _ _ => rfl⟩
    change (⟨Function.update (frame [↑src,↑radix,↑dstRank,↑dstWeight,↑stride]) 5 0,μ⟩ : State)
      = ⟨frame (args 0 0),μ⟩
    rw [update_frame_setLocal]
    exact congrArg (fun loc => State.mk loc μ)
      (frame_append_zeros [↑src,↑radix,↑dstRank,↑dstWeight,↑stride,0] 2).symm
  · intro j σ hj _ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    have hRank := selectorLowLocalSupportCount_le weight j
    have hRank' := selectorLowLocalSupportCount_le weight (j+1)
    change size j ≤ j at hRank
    change size (j+1) ≤ j+1 at hRank'
    have hRead : mem (src+j) = weight j :=
      (hFrame _ (by unfold Outside Apart at *; omega)
        (by unfold Outside Apart at *; omega)).trans (hData j hj).1
    have hAddr : ((src : ℤ)+(j : ℤ)).toNat = src+j := by omega
    have hProduct : ((j*stride : ℕ) : ℤ) ≤ lim.word :=
      (Nat.cast_le.mpr (Nat.mul_le_mul_right stride hj.le)).trans hStride
    have hProductZ : 0 ≤ (j : ℤ)*(stride : ℤ) := by positivity
    have hWeight := abs_le.mp (hData j hj).2
    light_set (weight j) using args,hAddr,hRead
    refine Ends.iteLast ?_ ?_ (by light_side [args]) (by light_time)
    · intro hZero
      have hz : weight j = 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval] using hZero
      have hs : size (j+1) = size j := by simp [size,selectorLowLocalSupportCount,hz]
      apply Ends.skip
      refine ⟨rfl,weight j,mem,?_,?_,hFrame⟩
      · simp [args,hs,update_frame_setLocal,setLocal]
      · intro a ha ha'
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hPrev
        · exact (ha' hz).elim
        · exact hWritten a hPrev ha'
    · intro hNonzero
      have hn : weight j ≠ 0 := by simpa [args,Cond.Holds,Expr.val,Op.eval] using hNonzero
      have hs : size (j+1) = size j+1 := by simp [size,selectorLowLocalSupportCount,hn]
      have hsZ : (size (j+1) : ℤ) = (size j : ℤ)+1 := by exact_mod_cast hs
      rw [Nat.cast_mul] at hProduct
      light_store (dstRank+size j) ((j*stride : ℕ) : ℤ) using args,Nat.cast_add,Nat.cast_mul
      light_store (dstWeight+size j) (weight j) using args,Nat.cast_add
      refine Ends.setTo (size (j+1) : ℤ) ?_ (by light_side [args,hsZ]) (by light_time)
      refine ⟨rfl,weight j,Function.update
        (Function.update mem (dstRank+size j) ((j*stride : ℕ) : ℤ))
        (dstWeight+size j) (weight j),?_,?_,?_⟩
      · simp [args,update_frame_setLocal,setLocal]
      · intro a ha ha'
        have hA : size a ≤ a := selectorLowLocalSupportCount_le weight a
        have hDiff : dstRank+size a ≠ dstWeight+size j := by
          unfold Apart at hSep
          omega
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ ha) with rfl | hPrev
        · simp [Function.update_of_ne hDiff]
        · have hOld := hWritten a hPrev ha'
          have hMono := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt hPrev)
          change size (a+1) ≤ size j at hMono
          have hNext : size (a+1) = size a+1 := by simp [size,selectorLowLocalSupportCount,ha']
          have hApart : dstWeight+size a ≠ dstRank+size j := by
            unfold Apart at hSep
            omega
          exact ⟨by rw [Function.update_of_ne hDiff,Function.update_of_ne (by omega),hOld.1],
            by rw [Function.update_of_ne (by omega),Function.update_of_ne hApart,hOld.2]⟩
      · intro a ha hb
        rw [Function.update_of_ne (by unfold Outside at hb; omega),
          Function.update_of_ne (by unfold Outside at ha; omega),hFrame a ha hb]
  · intro σ _ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    exact ⟨last,mem,rfl,hWritten,hFrame⟩
  · intro j σ hj _ hInv
    obtain ⟨last,mem,rfl,_,_⟩ := hInv
    light_side [args]
  · light_time
  · intro σ hInv
    obtain ⟨last,mem,rfl,hWritten,hFrame⟩ := hInv
    exact Ends.setTo (size radix : ℤ) ⟨rfl,hWritten,hFrame⟩
      (by light_side [args]) (by light_time)
  · light_time

inductive SelectorLowLocalRow
  | insideNormal
  | insideOpposite
  | outsideNormal
  | outsideOpposite

def selectorLowLocalRowBit (b : Bool) : ℤ := if b then 1 else 0

private def selectorLowLocalRowExprs : SelectorLowLocalRow → List Expr
  | .insideNormal => [v 1 *' (k 1 -' v 2),v 1 *' v 2,k 0,k 1 -' v 1]
  | .insideOpposite => [v 1,v 1 *' (k 1 -' k 2 *' v 2),v 1 -' k 1]
  | .outsideNormal => [k 1 -' v 1,v 1,k 0,(k 1 -' v 2) *' (k 1 -' k 2 *' v 1)]
  | .outsideOpposite => [k 1,k 1 -' k 2 *' v 2,v 1 *' (k 2 *' v 2 -' k 1)]

/-- In an inside row the flags specify whether the label is common and
its pair bit. Outside rows use the two ordinary-label bits directly. -/
def selectorLowLocalRowWords (kind : SelectorLowLocalRow) (a b : Bool) : List ℤ :=
  match kind with
  | .insideNormal => List.ofFn (lowWindowNormalBasis (if a then some b else none))
  | .insideOpposite => List.ofFn (lowWindowOppositeBasis (if a then some b else none))
  | .outsideNormal => List.ofFn fun j : Fin 4 =>
    alignedNormalForm (some (a,b)) (fun k => if k = j then 1 else 0)
  | .outsideOpposite => List.ofFn fun j : Fin 3 =>
    alignedOppositeForm (some (a,b)) (fun k => if k = j then 1 else 0)

def selectorLowLocalRowBody (kind : SelectorLowLocalRow) : Stmt :=
  selectorArenaEmit (v 0) 0 (selectorLowLocalRowExprs kind)

private theorem selectorLowLocalRow_length (kind : SelectorLowLocalRow) (a b : Bool) :
    (selectorLowLocalRowExprs kind).length = (selectorLowLocalRowWords kind a b).length := by
  cases kind <;> simp [selectorLowLocalRowExprs,selectorLowLocalRowWords]

set_option maxHeartbeats 800000 in
/-- Build the dense local row from two booleans with constant RAM cost. -/
theorem selectorLowLocalRow_meets {lim : Limits} {P : Program}
    {d entry dst : ℕ} {μ : ℕ → ℤ}
    (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalRowBody kind))
    (hDst : dst+(selectorLowLocalRowWords kind a b).length ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,selectorLowLocalRowBit a,selectorLowLocalRowBit b] μ 60
      (fun _ out => Seg out dst (selectorLowLocalRowWords kind a b) ∧
        SameOutside μ out dst (selectorLowLocalRowWords kind a b).length) := by
  let exprs := selectorLowLocalRowExprs kind
  let words := selectorLowLocalRowWords kind a b
  let loc : List ℤ := [dst,selectorLowLocalRowBit a,selectorLowLocalRowBit b]
  have hLen : exprs.length = words.length := selectorLowLocalRow_length kind a b
  have hTime : selectorArenaEmitTime (v 0) exprs ≤ 60 := by
    cases kind <;> decide
  apply Meets.of_body he
  unfold selectorLowLocalRowBody
  refine (selectorArenaEmit_ends loc (v 0) dst 0 exprs words μ hLen
    (by simpa only [Nat.add_zero,hLen] using hDst)
    hSpace (by intro; light_side [loc]) ?_).mono hTime ?_
  · intro i hi mem
    have hi' : i < 4 := by
      cases kind <;> simp [exprs,selectorLowLocalRowExprs] at hi <;> omega
    cases kind <;> cases a <;> cases b <;> interval_cases i
    all_goals have hiLocal := hi
    all_goals simp [exprs,selectorLowLocalRowExprs] at hiLocal
    all_goals norm_num [exprs,words,loc,selectorLowLocalRowExprs,selectorLowLocalRowWords,
        selectorLowLocalRowBit,lowWindowNormalBasis,lowWindowOppositeBasis,
        alignedNormalForm,alignedOppositeForm,Expr.Gives,abs_le,List.get_eq_getElem]
    all_goals repeat' apply And.intro
    all_goals first | omega | decide
  · intro out h
    simpa [hLen] using h

/-- Materialize a coordinate row and immediately compact its nonzero
digits into the two columns consumed by the sparse layer. -/
def selectorLowLocalSupportBuildBody (pRow pCompact : ℕ) : Stmt :=
  .call pRow [v 0,v 1,v 2] 7 ;;
  .call pCompact [v 0,v 6,v 3,v 4,v 5] 0

theorem selectorLowLocalSupportBuild_meets {lim : Limits} {P : Program}
    {d entry pRow pCompact scratch dstRank dstWeight stride : ℕ} {μ : ℕ → ℤ}
    (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalSupportBuildBody pRow pCompact))
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hTwo : (2 : ℤ) ≤ lim.word) :
    let words := selectorLowLocalRowWords kind a b
    let radix := words.length
    let weight := fun j => words[j]?.getD 0
    scratch+radix ≤ lim.space → dstRank+radix ≤ lim.space → dstWeight+radix ≤ lim.space →
    Apart dstRank radix dstWeight radix → Apart scratch radix dstRank radix →
    Apart scratch radix dstWeight radix →
    ((radix*stride : ℕ) : ℤ) ≤ lim.word →
    (∀ j < radix, |weight j| ≤ lim.word) →
    Meets lim P entry d [scratch,selectorLowLocalRowBit a,selectorLowLocalRowBit b,
      dstRank,dstWeight,stride,radix] μ (90*radix+125)
      (fun ret out => ret = (selectorLowLocalSupportCount weight radix : ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ j, Outside scratch radix j → Outside dstRank radix j → Outside dstWeight radix j →
          out j = μ j) := by
  intro words radix weight hScratch hDR hDW hSep hSR hSW hStride hValues
  have hRowCall := selectorLowLocalRow_meets (d := d+1) (μ := μ) kind a b
    hRow hScratch hSpace hTwo
  apply Meets.of_body he
  unfold selectorLowLocalSupportBuildBody
  refine Ends.callToThen hRowCall ?_ (by light_side) hDepth (by light_time)
  intro ret mem ⟨hWords,hFrame⟩
  have hData (j : ℕ) (hj : j < radix) : mem (scratch+j) = weight j ∧ |weight j| ≤ lim.word := by
    refine ⟨?_,hValues j hj⟩
    exact (hWords.get hj).trans (by simp [weight,words,List.getElem?_eq_getElem hj])
  have hRun := selectorLowLocalSupport_meets (d := d+1) weight hCompact hSpace
    (by omega) hScratch hDR hDW hSep hSR hSW hData hStride
  refine Ends.callTo hRun ?_ (by light_side) hDepth (by light_time)
  intro r out ⟨hCount,hDigits,hKept⟩
  exact ⟨hCount,hDigits,fun j hS hR hW => (hKept j hR hW).trans (hFrame j hS)⟩

/-- Build one coordinate's compact support and write the descriptor used
by the sparse schedule controller. -/
def selectorLowLocalSupportRecordBody (pBuild : ℕ) : Stmt :=
  .call pBuild [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .store (v 7) (v 8) ;;
  .store (v 7 +' k 1) (v 3) ;;
  .store (v 7 +' k 2) (v 4) ;;
  .set 0 (k 0)

theorem selectorLowLocalSupportRecord_meets {lim : Limits} {P : Program}
    {d entry pBuild pRow pCompact scratch dstRank dstWeight stride descriptor : ℕ}
    {μ : ℕ → ℤ} (kind : SelectorLowLocalRow) (a b : Bool)
    (he : P[entry]? = some (selectorLowLocalSupportRecordBody pBuild))
    (hBuild : P[pBuild]? = some (selectorLowLocalSupportBuildBody pRow pCompact))
    (hRow : P[pRow]? = some (selectorLowLocalRowBody kind))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hTwo : (2 : ℤ) ≤ lim.word) (hDesc : descriptor+3 ≤ lim.space) :
    let words := selectorLowLocalRowWords kind a b
    let radix := words.length
    let weight := fun j => words[j]?.getD 0
    let count := selectorLowLocalSupportCount weight radix
    scratch+radix ≤ lim.space → dstRank+radix ≤ lim.space → dstWeight+radix ≤ lim.space →
    Apart dstRank radix dstWeight radix → Apart scratch radix dstRank radix →
    Apart scratch radix dstWeight radix →
    Apart descriptor 3 dstRank radix → Apart descriptor 3 dstWeight radix →
    ((radix*stride : ℕ) : ℤ) ≤ lim.word →
    (∀ j < radix, |weight j| ≤ lim.word) →
    Meets lim P entry d [scratch,selectorLowLocalRowBit a,selectorLowLocalRowBit b,
      dstRank,dstWeight,stride,radix,descriptor] μ (90*radix+175)
      (fun _ out => Seg out descriptor ([count,dstRank,dstWeight] : List ℤ) ∧
        (∀ j < radix, weight j ≠ 0 →
          out (dstRank+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
          out (dstWeight+selectorLowLocalSupportCount weight j) = weight j) ∧
        ∀ j, Outside scratch radix j → Outside dstRank radix j → Outside dstWeight radix j →
          Outside descriptor 3 j → out j = μ j) := by
  intro words radix weight count hScratch hDR hDW hSep hSR hSW hDSR hDSW hStride hValues
  have hCall := selectorLowLocalSupportBuild_meets (d := d+1) (μ := μ) kind a b
    hBuild hRow hCompact hDepth hSpace hTwo hScratch hDR hDW hSep hSR hSW hStride hValues
  have hRadixEq : (selectorLowLocalRowWords kind a b).length = radix := rfl
  simp only [hRadixEq] at hCall
  have hCount : count ≤ radix := selectorLowLocalSupportCount_le weight radix
  have hCountFit : (count : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr (hCount.trans ((Nat.le_add_left ..).trans hScratch))).trans hSpace
  apply Meets.of_body he
  unfold selectorLowLocalSupportRecordBody
  refine Ends.callToThen hCall ?_ (by light_side) (by omega) (by light_time)
  intro ret mid ⟨hRet,hDigits,hFrame⟩
  change ret = (count : ℤ) at hRet
  subst ret
  light_store descriptor (count : ℤ)
  light_store (descriptor+1) (dstRank : ℤ)
  light_store (descriptor+2) (dstWeight : ℤ)
  refine Ends.setTo 0 ?_ (by light_side) (by light_time)
  refine ⟨?_,?_,?_⟩
  · intro j hj
    have hj' : j < 3 := hj
    interval_cases j <;> simp
  · intro j hj hNZ
    dsimp only [State.mem]
    have hOff := selectorLowLocalSupportCount_le weight j
    obtain ⟨hRank,hWeight⟩ := hDigits j hj hNZ
    have hR : ∀ k < 3, dstRank+selectorLowLocalSupportCount weight j ≠ descriptor+k := by
      intro k hk
      unfold Apart at hDSR
      omega
    have hW : ∀ k < 3, dstWeight+selectorLowLocalSupportCount weight j ≠ descriptor+k := by
      intro k hk
      unfold Apart at hDSW
      omega
    have hR0 : dstRank+selectorLowLocalSupportCount weight j ≠ descriptor := by
      simpa only [Nat.add_zero] using hR 0 (by decide)
    have hW0 : dstWeight+selectorLowLocalSupportCount weight j ≠ descriptor := by
      simpa only [Nat.add_zero] using hW 0 (by decide)
    exact ⟨by rw [Function.update_of_ne (hR 2 (by decide)),
        Function.update_of_ne (hR 1 (by decide)),Function.update_of_ne hR0]; exact hRank,
      by rw [Function.update_of_ne (hW 2 (by decide)),
        Function.update_of_ne (hW 1 (by decide)),Function.update_of_ne hW0]; exact hWeight⟩
  · intro j hS hR hW hD
    dsimp only [State.mem]
    have hNe (k : ℕ) (hk : k < 3) : j ≠ descriptor+k := by unfold Outside at hD; omega
    have h0 : j ≠ descriptor := by simpa only [Nat.add_zero] using hNe 0 (by decide)
    rw [Function.update_of_ne (hNe 2 (by decide)),Function.update_of_ne (hNe 1 (by decide)),
      Function.update_of_ne h0]
    exact hFrame j hS hR hW

def selectorLowLocalRowTag : SelectorLowLocalRow → ℕ
  | .insideNormal => 0
  | .insideOpposite => 1
  | .outsideNormal => 2
  | .outsideOpposite => 3

private def selectorLowSupportRecordCall (p : ℕ) : Stmt :=
  .call p [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0

/-- Dispatch the four finite row shapes using the coordinate's integer tag. -/
def selectorLowSupportDispatchBody (pIN pIO pON pOO : ℕ) : Stmt :=
  .ite (v 0 =' k 0) (selectorLowSupportRecordCall pIN)
    (.ite (v 0 =' k 1) (selectorLowSupportRecordCall pIO)
      (.ite (v 0 =' k 2) (selectorLowSupportRecordCall pON) (selectorLowSupportRecordCall pOO)))

theorem selectorLowSupportDispatch_meets {lim : Limits} {P : Program}
    {d entry pIN pIO pON pOO time : ℕ} {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (kind : SelectorLowLocalRow) (args : List ℤ) (hLen : args.length = 8)
    (he : P[entry]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hDepth : d < lim.depth) (hThree : (3 : ℤ) ≤ lim.word)
    (hRun : Meets lim P (match kind with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO) (d+1) args μ time post) :
    Meets lim P entry d ((selectorLowLocalRowTag kind : ℤ)::args) μ (time+35) post := by
  have ha (tag : ℤ) : [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8].map
      (·.val ⟨frame (tag::args),μ⟩) = args := by
    apply List.ext_getElem
    · simp [hLen]
    · intro i h1 h2
      have hi : i < 8 := by simpa [hLen] using h2
      interval_cases i <;> simp [frame,List.getD_eq_getElem?_getD,h2]
  have hSafe (tag : ℤ) : ∀ e ∈ [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8],
      e.Safe lim ⟨frame (tag::args),μ⟩ := by
    intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  apply Meets.of_body he
  unfold selectorLowSupportDispatchBody
  cases kind <;> simp only [selectorLowLocalRowTag] at *
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro _
      exact Ends.callTo hRun (fun r mem h => by simpa using h)
        ⟨hSafe _,ha _⟩ hDepth (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro _
        exact Ends.callTo hRun (fun r mem h => by simpa using h)
          ⟨hSafe _,ha _⟩ hDepth (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
      · intro _
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro _
          exact Ends.callTo hRun (fun r mem h => by simpa using h)
            ⟨hSafe _,ha _⟩ hDepth (by light_time)
        · intro h
          simp [Cond.Holds,Expr.val,Op.eval] at h
  · refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
    · intro h
      simp [Cond.Holds,Expr.val,Op.eval] at h
    · intro _
      refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
      · intro h
        simp [Cond.Holds,Expr.val,Op.eval] at h
      · intro _
        refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
        · intro h
          simp [Cond.Holds,Expr.val,Op.eval] at h
        · intro _
          exact Ends.callTo hRun (fun r mem h => by simpa using h)
            ⟨hSafe _,ha _⟩ hDepth (by light_time)

/-- Five input words describe each coordinate. The output contains a
three-word schedule descriptor and two four-word choice slabs per site. -/
def selectorLowSupportWindowBody (pDispatch : ℕ) : Stmt :=
  .for 6 (v 0)
    (.call pDispatch
      [M (v 1 +' k 5 *' v 6),v 2,M (v 1 +' k 5 *' v 6 +' k 1),
       M (v 1 +' k 5 *' v 6 +' k 2),v 3 +' k 4 *' v 6,v 4 +' k 4 *' v 6,
       M (v 1 +' k 5 *' v 6 +' k 3),M (v 1 +' k 5 *' v 6 +' k 4),v 5 +' k 3 *' v 6] 7) ;;
  .set 0 (k 0)

theorem selectorLowSupportWindow_meets {lim : Limits} {P : Program}
    {d entry pDispatch dim input scratch ranks weights descriptors : ℕ} {μ : ℕ → ℤ}
    (field : ℕ → ℕ → ℤ) (ready : ℕ → (ℕ → ℤ) → Prop) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSupportWindowBody pDispatch))
    (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hInput : input+5*dim ≤ lim.space)
    (hRank : ranks+4*dim ≤ lim.space) (hWeight : weights+4*dim ≤ lim.space)
    (hDesc : descriptors+3*dim ≤ lim.space)
    (hFields : ∀ i < dim, ∀ j < 5, μ (input+5*i+j) = field i j)
    (hKeep : ∀ i < dim, ∀ j < 5, keep (input+5*i+j))
    (hCall : ∀ i < dim, ∀ mem,
      (∀ z, keep z → mem z = μ z) → (∀ j < i, ready j mem) →
      Meets lim P pDispatch (d+1)
        [field i 0,scratch,field i 1,field i 2,((ranks+4*i : ℕ) : ℤ),((weights+4*i : ℕ) : ℤ),
          field i 3,field i 4,((descriptors+3*i : ℕ) : ℤ)] mem 570
        (fun _ out => (∀ j < i+1, ready j out) ∧ ∀ z, keep z → out z = mem z)) :
    Meets lim P entry d [dim,input,scratch,ranks,weights,descriptors] μ (640*dim+20)
      (fun _ out => (∀ j < dim, ready j out) ∧ ∀ z, keep z → out z = μ z) := by
  let Inv (i : ℕ) (mem : ℕ → ℤ) :=
    (∀ j < i, ready j mem) ∧ ∀ z, keep z → mem z = μ z
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSupportWindowBody
  refine Ends.next (640*dim+10) (Ends.forScratch [7] Inv dim 630
    ⟨by simp,fun _ _ => rfl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hDim ?_) ?_
  · intro i loc mem hi hInv
    have hLoad (j : ℕ) (hj : j < 5) : mem (input+5*i+j) = field i j :=
      (hInv.2 _ (hKeep i hi j hj)).trans (hFields i hi j hj)
    have hAddr (j : ℤ) (hj : 0 ≤ j) :
        ((input : ℤ)+5*(i : ℤ)+j).toNat = input+5*i+j.toNat := by omega
    have hAddr0 : ((input : ℤ)+5*(i : ℤ)).toNat = input+5*i := by omega
    have hLoad0 : mem (input+5*i) = field i 0 := by simpa using hLoad 0 (by decide)
    have hLoad1 := hLoad 1 (by decide)
    have hLoad2 := hLoad 2 (by decide)
    have hLoad3 := hLoad 3 (by decide)
    have hLoad4 := hLoad 4 (by decide)
    refine Ends.callTo (hCall i hi mem hInv.2 hInv.1) ?_
      (by light_side [hAddr0,hAddr _ (by decide : (0 : ℤ) ≤ 1),
        hAddr _ (by decide : (0 : ℤ) ≤ 2),hAddr _ (by decide : (0 : ℤ) ≤ 3),
        hAddr _ (by decide : (0 : ℤ) ≤ 4),hLoad0,hLoad1,hLoad2,hLoad3,hLoad4,
        Nat.cast_add,Nat.cast_mul]) hDepth (by light_time)
    intro ret out hOut
    exact ⟨hOut.1,fun z hz => (hOut.2 z hz).trans (hInv.2 z hz)⟩
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

def selectorLowSupportRowField (kind : SelectorLowLocalRow) (a b : Bool)
    (stride j : ℕ) : ℤ :=
  ([((selectorLowLocalRowTag kind : ℕ) : ℤ),selectorLowLocalRowBit a,
    selectorLowLocalRowBit b,(stride : ℤ),((selectorLowLocalRowWords kind a b).length : ℤ)] :
    List ℤ)[j]?.getD 0

def selectorLowSupportRecordLoaded (kind : SelectorLowLocalRow) (a b : Bool)
    (stride rankPtr weightPtr descriptor : ℕ) (mem : ℕ → ℤ) : Prop :=
  let words := selectorLowLocalRowWords kind a b
  let weight := fun j => words[j]?.getD 0
  Seg mem descriptor ([selectorLowLocalSupportCount weight words.length,rankPtr,weightPtr] : List ℤ) ∧
    ∀ j < words.length, weight j ≠ 0 →
      mem (rankPtr+selectorLowLocalSupportCount weight j) = ((j*stride : ℕ) : ℤ) ∧
      mem (weightPtr+selectorLowLocalSupportCount weight j) = weight j

theorem selectorLowLocalRowWords_length_le (kind : SelectorLowLocalRow) (a b : Bool) :
    (selectorLowLocalRowWords kind a b).length ≤ 4 := by
  cases kind <;> simp [selectorLowLocalRowWords]

theorem selectorLowLocalRowWords_abs_le (kind : SelectorLowLocalRow) (a b : Bool)
    (j : Fin (selectorLowLocalRowWords kind a b).length) :
    |(selectorLowLocalRowWords kind a b)[j.val]?.getD 0| ≤ (1 : ℤ) := by
  revert j
  cases kind <;> cases a <;> cases b <;> decide

/-- The window pass runs the concrete row builders and exposes exactly the
records and compact columns consumed by the sparse schedule controller. -/
theorem selectorLowSupportWindowRecords_meets {lim : Limits} {P : Program}
    {d entry pDispatch pIN pIO pON pOO pCompact dim input scratch ranks weights descriptors : ℕ}
    {μ : ℕ → ℤ} (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (stride : ℕ → ℕ)
    (pBuild pRow : SelectorLowLocalRow → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ k, P[(match k with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild k)))
    (hBuild : ∀ k, P[pBuild k]? = some (selectorLowLocalSupportBuildBody (pRow k) pCompact))
    (hRow : ∀ k, P[pRow k]? = some (selectorLowLocalRowBody k))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (hDepth : d+3 < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (5 : ℤ) ≤ lim.word)
    (hInput : input+5*dim ≤ lim.space) (hScratch : scratch+4 ≤ lim.space)
    (hRank : ranks+4*dim ≤ lim.space) (hWeight : weights+4*dim ≤ lim.space)
    (hDesc : descriptors+3*dim ≤ lim.space)
    (hSep : Apart ranks (4*dim) weights (4*dim))
    (hSR : Apart scratch 4 ranks (4*dim)) (hSW : Apart scratch 4 weights (4*dim))
    (hSD : Apart scratch 4 descriptors (3*dim))
    (hDR : Apart descriptors (3*dim) ranks (4*dim))
    (hDW : Apart descriptors (3*dim) weights (4*dim))
    (hFields : ∀ i < dim, ∀ j < 5,
      μ (input+5*i+j) = selectorLowSupportRowField (kind i) (a i) (b i) (stride i) j)
    (hKeep : ∀ i < dim, ∀ j < 5, keep (input+5*i+j))
    (hProtected : ∀ z, keep z →
      Outside ranks (4*dim) z ∧ Outside weights (4*dim) z ∧ Outside descriptors (3*dim) z)
    (hKeepScratch : ∀ z, keep z → Outside scratch 4 z)
    (hStride : ∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*stride i : ℕ) : ℤ)
      ≤ lim.word) :
    Meets lim P entry d [dim,input,scratch,ranks,weights,descriptors] μ (640*dim+20)
      (fun _ out => (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
        (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) out) ∧
        ∀ z, keep z → out z = μ z) := by
  refine selectorLowSupportWindow_meets _ _ keep he (by omega) hSpace hSmall hInput hRank hWeight
    hDesc hFields hKeep ?_
  intro i hi mem hFrame hReady
  let radix := (selectorLowLocalRowWords (kind i) (a i) (b i)).length
  have hRadix : radix ≤ 4 := selectorLowLocalRowWords_length_le (kind i) (a i) (b i)
  have hRun := selectorLowLocalSupportRecord_meets (d := d+2) (μ := mem)
    (scratch := scratch) (dstRank := ranks+4*i) (dstWeight := weights+4*i)
    (stride := stride i) (descriptor := descriptors+3*i) (kind i) (a i) (b i)
    (hRecord (kind i)) (hBuild (kind i)) (hRow (kind i)) hCompact (by omega) hSpace
    (by omega) (by omega)
    (by change scratch+radix ≤ lim.space; omega)
    (by change ranks+4*i+radix ≤ lim.space; omega)
    (by change weights+4*i+radix ≤ lim.space; omega)
    (by change Apart (ranks+4*i) radix (weights+4*i) radix; unfold Apart at *; omega)
    (by change Apart scratch radix (ranks+4*i) radix; unfold Apart at *; omega)
    (by change Apart scratch radix (weights+4*i) radix; unfold Apart at *; omega)
    (by change Apart (descriptors+3*i) 3 (ranks+4*i) radix; unfold Apart at *; omega)
    (by change Apart (descriptors+3*i) 3 (weights+4*i) radix; unfold Apart at *; omega)
    (hStride i hi) (fun j hj =>
      (selectorLowLocalRowWords_abs_le (kind i) (a i) (b i) ⟨j,hj⟩).trans (by omega))
  have hDispatchRun := selectorLowSupportDispatch_meets (kind i) _ rfl hDispatch (by omega) (by omega)
    hRun
  refine hDispatchRun.mono (by change 90*radix+175+35 ≤ 570; omega) ?_
  intro _ out ⟨hD,hDigits,hOut⟩
  have hSaved (z : ℕ) (hzS : Outside scratch 4 z)
      (hzR : Outside (ranks+4*i) 4 z) (hzW : Outside (weights+4*i) 4 z)
      (hzD : Outside (descriptors+3*i) 3 z) : out z = mem z := by
    apply hOut
    · change Outside scratch radix z
      unfold Outside at *
      omega
    · change Outside (ranks+4*i) radix z
      unfold Outside at *
      omega
    · change Outside (weights+4*i) radix z
      unfold Outside at *
      omega
    · exact hzD
  refine ⟨?_,?_⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hPrev
    · exact ⟨hD,hDigits⟩
    · obtain ⟨hPrevDesc,hPrevDigits⟩ := hReady j hPrev
      have hPrevWrites (z : ℕ)
          (hz : (descriptors+3*j ≤ z ∧ z < descriptors+3*j+3) ∨
            (ranks+4*j ≤ z ∧ z < ranks+4*j+4) ∨ (weights+4*j ≤ z ∧ z < weights+4*j+4)) :
          out z = mem z := by
        apply hSaved <;> unfold Outside <;> unfold Apart at * <;> omega
      refine ⟨hPrevDesc.congr (fun q hq => hPrevWrites _ (Or.inl (by
        change q < 3 at hq; omega))),?_⟩
      intro q hq hn
      have hBound := selectorLowLocalSupportCount_le
        (fun p => (selectorLowLocalRowWords (kind j) (a j) (b j))[p]?.getD 0) q
      have hFour := selectorLowLocalRowWords_length_le (kind j) (a j) (b j)
      obtain ⟨hr,hw⟩ := hPrevDigits q hq hn
      exact ⟨(hPrevWrites _ (Or.inr (Or.inl (by omega)))).trans hr,
        (hPrevWrites _ (Or.inr (Or.inr (by omega)))).trans hw⟩
  · intro z hz
    have hS := hKeepScratch z hz
    obtain ⟨hr,hw,hd⟩ := hProtected z hz
    exact hSaved z hS (by unfold Outside at *; omega)
      (by unfold Outside at *; omega) (by unfold Outside at *; omega)

/-- Decode dense digit indices from their compact positions. -/
noncomputable def selectorLowLocalSupportEquiv (weight : ℕ → ℤ) (radix : ℕ) :
    {j : Fin radix // weight j.val ≠ 0} ≃ Fin (selectorLowLocalSupportCount weight radix) := by
  let encode (j : {j : Fin radix // weight j.val ≠ 0}) : Fin (selectorLowLocalSupportCount weight radix) :=
    ⟨selectorLowLocalSupportCount weight j.val.val,by
      have h := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt j.val.isLt)
      rw [selectorLowLocalSupportCount,if_neg j.property] at h
      omega⟩
  refine Equiv.ofBijective encode ⟨?_,?_⟩
  · intro a b heq
    have hEq : selectorLowLocalSupportCount weight a.val.val =
        selectorLowLocalSupportCount weight b.val.val := congrArg Fin.val heq
    apply Subtype.ext
    apply Fin.ext
    by_contra! h
    rcases lt_or_gt_of_ne h with h | h
    · have hh := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt h)
      rw [selectorLowLocalSupportCount,if_neg a.property] at hh
      omega
    · have hh := selectorLowLocalSupportCount_mono weight (Nat.succ_le_of_lt h)
      rw [selectorLowLocalSupportCount,if_neg b.property] at hh
      omega
  · intro q
    obtain ⟨j,hj,hNZ,hq⟩ := selectorLowLocalSupportCount_covers weight radix q.val q.isLt
    exact ⟨⟨⟨j,hj⟩,hNZ⟩,Fin.ext hq⟩

theorem selectorLowLocalSupportEquiv_val (weight : ℕ → ℤ) (radix : ℕ)
    (j : {j : Fin radix // weight j.val ≠ 0}) :
    (selectorLowLocalSupportEquiv weight radix j).val = selectorLowLocalSupportCount weight j.val.val :=
  rfl

/-- Read a coordinate descriptor and its compact columns in the controller's
numeric order. Each address is justified by the decoded supported digit. -/
theorem selectorLowSupportRecordLoaded_read
    {kind : SelectorLowLocalRow} {a b : Bool} {stride rankPtr weightPtr descriptor : ℕ}
    {mem : ℕ → ℤ}
    (h : selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor mem) :
    let words := selectorLowLocalRowWords kind a b
    let weight := fun j => words[j]?.getD 0
    let count := selectorLowLocalSupportCount weight words.length
    mem descriptor = (count : ℤ) ∧ mem (descriptor+1) = (rankPtr : ℤ) ∧
      mem (descriptor+2) = (weightPtr : ℤ) ∧
      ∀ q : Fin count,
        let j := (selectorLowLocalSupportEquiv weight words.length).symm q
        mem (rankPtr+q.val) = ((j.val.val*stride : ℕ) : ℤ) ∧
          mem (weightPtr+q.val) = weight j.val.val := by
  intro words weight count
  have h0 := h.1.get (i := 0) (by change 0 < 3; decide)
  have h1 := h.1.get (i := 1) (by change 1 < 3; decide)
  have h2 := h.1.get (i := 2) (by change 2 < 3; decide)
  refine ⟨by simpa using h0,h1,h2,?_⟩
  intro q j
  have hQ : selectorLowLocalSupportCount weight j.val.val = q.val := by
    rw [← selectorLowLocalSupportEquiv_val weight words.length j]
    exact congrArg Fin.val ((selectorLowLocalSupportEquiv weight words.length).apply_symm_apply q)
  have hj := h.2 j.val.val j.val.isLt j.property
  change mem (rankPtr+selectorLowLocalSupportCount weight j.val.val) = _ ∧
    mem (weightPtr+selectorLowLocalSupportCount weight j.val.val) = _ at hj
  rwa [hQ] at hj


/-- Generate the sparse schedule, then read the coefficient using the
live rank and weight columns. The caller supplies the final count and the
weight buffer selected by the same parity as the rank buffer. -/
def selectorLowSparseGatherBody (pSchedule pGather : ℕ) : Stmt :=
  .call pSchedule [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 10 ;;
  .call pGather [v 7,v 10,v 8,v 9] 0

theorem selectorLowSparseGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base span scheduleTime : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (weight : ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+span ≤ lim.space)
    (hRange : ∀ j < terms, rank j < span)
    (hKeep : ∀ j < terms, keep (base+rank j))
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word)
    (hSchedule : Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = ∑ j ∈ Finset.range terms, weight j*μ (base+rank j) ∧
        ∀ z, keep z → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowSparseGatherBody
  refine Ends.callToThen hSchedule ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hRet,hData,hFrame⟩
  subst ret
  have hCell (j : ℕ) (hj : j < terms) : mid (base+rank j) = μ (base+rank j) :=
    hFrame _ (hKeep j hj)
  have hRun := selectorLowWeightedGather_meets (d := d+1) rank weight hGather hSpace
    hRank hWeight hBase (fun j hj => ⟨hRange j hj,(hData j hj).1,(hData j hj).2⟩)
    (fun j hj => by rw [hCell j hj]; exact hWord j hj) (by
      have hAbs : (∑ j ∈ Finset.range terms, |weight j * mid (base+rank j)|) =
          ∑ j ∈ Finset.range terms, |weight j * μ (base+rank j)| := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hCell j (Finset.mem_range.mp hj)]
      rw [hAbs]
      exact hSum)
  refine Ends.callTo hRun ?_ (by light_side) hDepth (by light_time)
  intro r out ⟨hResult,hOut⟩
  subst out
  refine ⟨hResult.trans ?_,hFrame⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [hCell j (Finset.mem_range.mp hj)]

/-- Gather the stored window coefficient from the live sparse schedule buffers. -/
theorem selectorLowSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base span scheduleTime : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (weight : ℕ → ℤ) (keep : ℕ → Prop)
    {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside)
    (root : LowRunOuterLetters k → ℤ[X]) (factor : ℤ)
    (hRoot : ∀ j : Fin terms, (root ((lowWindowSplit inside).symm (job j))).coeff degree =
      factor * μ (base+rank j.val))
    (hW : ∀ j : Fin terms, weight j.val =
      selectorLowRootWindowWeight inside cap group slot (job j)*factor)
    (hOmit : ∀ idx, (∀ j, job j ≠ idx) →
      selectorLowRootWindowWeight inside cap group slot idx *
        (root ((lowWindowSplit inside).symm idx)).coeff degree = 0)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+span ≤ lim.space)
    (hRange : ∀ j < terms, rank j < span)
    (hKeep : ∀ j < terms, keep (base+rank j))
    (hWord : ∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word)
    (hSum : (∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word)
    (hSchedule : Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) :
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            root)) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  refine (selectorLowSparseGather_meets rank weight keep he hGather hDepth hSpace
    hRank hWeight hBase hRange hKeep hWord hSum hSchedule).mono le_rfl ?_
  intro ret out ⟨hRet,hFrame⟩
  exact ⟨hRet.trans (selectorLowRootWindow_sum_eq inside cap degree group slot job rank weight
    root factor hRoot hW hOmit),hFrame⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

def selectorLowCoordinateKind (opposite inside : Bool) : SelectorLowLocalRow :=
  if inside then (if opposite then .insideOpposite else .insideNormal)
  else (if opposite then .outsideOpposite else .outsideNormal)

def selectorLowCoordinateFlagA (inside rare a : Bool) : Bool :=
  if inside then !rare else a

def selectorLowCoordinateFlagB (opposite inside a b : Bool) : Bool :=
  if inside && !opposite then a else b



/-- Materialize the opposite suffix first and pass its full radix as the
initial stride of the normal prefix. ABI `[input,dst,normal,opposite]`. -/
def selectorLowCoordinateScheduleBody (pOpposite pNormal : ℕ) : Stmt :=
  .call pOpposite [v 0 +' k 4 *' v 2,v 1 +' k 5 *' v 2,v 3,k 1] 4 ;;
  .call pNormal [v 0,v 1,v 2,v 4] 0

def selectorLowCoordinateScheduleTime (normal opposite : ℕ) : ℕ :=
  selectorLowCoordinateAxisTime normal+selectorLowCoordinateAxisTime opposite+70

def selectorLowCoordinateScheduleStride (normal opposite i : ℕ) : ℕ :=
  if i < normal then 4^(normal-(i+1))*3^opposite else 3^(normal+opposite-(i+1))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Materialize the opposite suffix first and pass its full radix as the
initial stride of the normal prefix. ABI `[input,dst,normal,opposite,scale]`. -/
def selectorLowCoordinateScaledScheduleBody (pOpposite pNormal : ℕ) : Stmt :=
  .call pOpposite [v 0 +' k 4 *' v 2,v 1 +' k 5 *' v 2,v 3,v 4] 5 ;;
  .call pNormal [v 0,v 1,v 2,v 5] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- The RAM layers enumerate a new coordinate outside the old prefix:
the new digit is the major coordinate in the compact index. -/
def selectorLowProductCount (choices : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => choices n * selectorLowProductCount choices n

theorem selectorLowProductCount_eq (choices : ℕ → ℕ) (n : ℕ) :
    selectorLowProductCount choices n = ∏ i ∈ Finset.range n, choices i := by
  induction n with
  | zero => simp [selectorLowProductCount]
  | succ n ih => rw [selectorLowProductCount,Finset.prod_range_succ,ih,Nat.mul_comm]

noncomputable def selectorLowProductWord (choices : ℕ → ℕ) : (n : ℕ) →
    Fin (selectorLowProductCount choices n) ≃ ((i : Fin n) → Fin (choices i.val))
  | 0 => by
    change Fin 1 ≃ _
    refine ⟨(fun _ i => i.elim0), (fun _ => 0), ?_, ?_⟩
    · intro i
      exact Subsingleton.elim _ _
    · intro w
      funext i
      exact i.elim0
  | n+1 => finProdFinEquiv.symm.trans
      ((Equiv.prodCongr (Equiv.refl _) (selectorLowProductWord choices n)).trans
        (Fin.snocEquiv (fun i : Fin (n+1) => Fin (choices i.val))))

theorem selectorLowProductWord_snoc (choices : ℕ → ℕ) {n : ℕ}
    (a : Fin (choices n)) (j : Fin (selectorLowProductCount choices n)) :
    selectorLowProductWord choices (n+1) (finProdFinEquiv (a,j)) =
      Fin.snoc (α := fun i : Fin (n+1) => Fin (choices i.val))
        (selectorLowProductWord choices n j) a := by
  rw [selectorLowProductWord]
  let e := @finProdFinEquiv (choices n) (selectorLowProductCount choices n)
  change (Fin.snocEquiv (fun i : Fin (n+1) => Fin (choices i.val)))
    ((Equiv.prodCongr (Equiv.refl (Fin (choices n))) (selectorLowProductWord choices n))
       (e.symm (e (a,j)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The concrete indices and weights satisfy the schedule controller's
arithmetic recurrence with index seed and signed weight seed. -/
theorem selectorLowProductWord_step (choices : ℕ → ℕ)
    (delta : ℕ → ℕ → ℕ) (factor : ℕ → ℕ → ℤ) (seed : ℕ) (scale : ℤ)
    {n : ℕ} (a : Fin (choices n)) (j : Fin (selectorLowProductCount choices n)) :
    let index := fun m (t : Fin (selectorLowProductCount choices m)) =>
      seed + ∑ i : Fin m, delta i.val (selectorLowProductWord choices m t i).val
    let weight := fun m (t : Fin (selectorLowProductCount choices m)) =>
      scale * ∏ i : Fin m, factor i.val (selectorLowProductWord choices m t i).val
    let t : Fin (selectorLowProductCount choices (n+1)) := finProdFinEquiv (a,j)
    t.val = a.val*selectorLowProductCount choices n+j.val ∧
      index (n+1) t = index n j+delta n a.val ∧
      weight (n+1) t = weight n j*factor n a.val := by
  intro index weight t
  have ht : t.val = a.val*selectorLowProductCount choices n+j.val := by
    change j.val+selectorLowProductCount choices n*a.val = _
    ac_rfl
  refine ⟨ht,?_,?_⟩
  · dsimp only [index,t]
    rw [selectorLowProductWord_snoc,Fin.sum_univ_castSucc]
    simp [Nat.add_assoc]
  · dsimp only [weight,t]
    rw [selectorLowProductWord_snoc,Fin.prod_univ_castSucc]
    simp [mul_assoc]

/-- Decode the supported local letters in the exact order compacted by
the RAM. The resulting outer words enumerate the full nonzero product. -/
noncomputable def selectorLowProductSupportEquiv
    (localWeight : ℕ → ℕ → ℤ) (radix : ℕ → ℕ) (n : ℕ) :
    Fin (selectorLowProductCount
      (fun i => selectorLowLocalSupportCount (localWeight i) (radix i)) n) ≃
      ((i : Fin n) → {a : Fin (radix i.val) // localWeight i.val a.val ≠ 0}) :=
  (selectorLowProductWord _ n).trans (Equiv.piCongrRight fun i =>
    (selectorLowLocalSupportEquiv (localWeight i.val) (radix i.val)).symm)

/-- Usual dense radix rank as the sum of the digit offsets used by the
sparse schedule. The raw-channel table uses the dense rank. -/
theorem selectorLowWordRank_sum {b n : ℕ} (word : Fin n → Fin b) :
    (selectorLowWordRank b n word).val =
      ∑ i : Fin n, (word i).val*b^(n-1-i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show word = Fin.cons (word 0) (Fin.tail word) from (Fin.cons_self_tail _).symm,
      selectorLowWordRank_cons,Fin.sum_univ_succ,ih]
    simp only [Fin.cons_zero,Fin.val_zero,Nat.add_sub_cancel,Nat.sub_zero,Fin.cons_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    have hi := i.isLt
    simp only [Fin.val_succ]
    omega

def selectorLowOuterWordRank {k : ℕ} : LowRunOuterLetters k ≃ Fin (4^k*3^k) :=
  (Equiv.sumPiEquivProdPi _).trans
    ((Equiv.prodCongr (selectorLowWordRank 4 k) (selectorLowWordRank 3 k)).trans finProdFinEquiv)

def selectorLowOuterWordPlace {k : ℕ} : Fin k ⊕ Fin k → ℕ
  | .inl i => 4^(k-1-i.val)*3^k
  | .inr i => 3^(k-1-i.val)

theorem selectorLowOuterWordRank_sum {k : ℕ} (word : LowRunOuterLetters k) :
    (selectorLowOuterWordRank word).val =
      ∑ i : Fin k ⊕ Fin k, (word i).val*selectorLowOuterWordPlace i := by
  let a : Fin k → Fin 4 := fun i => word (.inl i)
  let b : Fin k → Fin 3 := fun i => word (.inr i)
  change (selectorLowWordRank 3 k b).val + 3^k * (selectorLowWordRank 4 k a).val = _
  rw [selectorLowWordRank_sum a,selectorLowWordRank_sum b,Fintype.sum_sum_type,Finset.mul_sum]
  simp only [selectorLowOuterWordPlace]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change _ * ((a i).val * _) = (a i).val * _
  ac_rfl

/-- Scaling the mixed-radix digit places by a channel block span accounts
for the actual address recurrence, starting at its channel/degree offset. -/
theorem selectorLowRootWindowOffset_sum {M k stride degree : ℕ}
    (normalRare : Fin M → Bool) (outer : LowRunOuterLetters k) :
    selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val normalRare degree =
      ((selectorLowPrivateChannelRank normalRare).val*stride+degree) +
        ∑ i : Fin k ⊕ Fin k, (outer i).val*(selectorLowOuterWordPlace i*(2^M*stride)) := by
  unfold selectorLowRootWindowOffset
  rw [selectorLowOuterWordRank_sum,Finset.sum_mul]
  rw [Nat.add_assoc,Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_assoc]

/-- At each actual outer coordinate the applicable sparse row is determined
by its side of the window and by the same group anchor as the gather. -/
def selectorLowOuterLocalFactors {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (i : Fin k ⊕ Fin k) (digit : LowWindowLetter i) : ℤ :=
  if h : inside i then
    lowWindowMixedBasis i (lowWindowWord group.1 slot.val ⟨i,h⟩) digit
  else
    lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i digit

theorem selectorLowRootWindowWeight_prod {k : ℕ}
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (outer : LowRunOuterLetters k) :
    selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside outer) =
      (∏ i ∈ slot.val, if group.1 i then -1 else 1) *
        ∏ i : Fin k ⊕ Fin k, selectorLowOuterLocalFactors inside cap group slot i (outer i) := by
  classical
  let f := fun i => selectorLowOuterLocalFactors inside cap group slot i (outer i)
  have hSplit :
      (∏ i, f i) = (∏ i : {i // inside i}, f i.val) * ∏ i : {i // ¬inside i}, f i.val := by
    rw [← Equiv.prod_comp (Equiv.sumCompl inside) f,Fintype.prod_sum_type]
    rfl
  rw [hSplit]
  unfold selectorLowRootWindowWeight
  rw [mul_assoc]
  congr 1
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp [f,selectorLowOuterLocalFactors,lowWindowSplit,i.property]
  · apply Finset.prod_congr rfl
    intro i _
    simp [f,selectorLowOuterLocalFactors,lowWindowSplit,i.property]

/-- Concrete local row decoding agrees with the signed basis table for an
inner normal or opposite coordinate and with the ordinary anchor outside. -/
theorem selectorLowLocalRowWords_inNormal (label : Option Bool) (a : Fin 4) :
    (selectorLowLocalRowWords .insideNormal label.isSome (label.getD false))[a.val]?.getD 0 =
      lowWindowNormalBasis label a := by
  cases label with
  | none => fin_cases a <;> decide
  | some b => cases b <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_inOpposite (label : Option Bool) (a : Fin 3) :
    (selectorLowLocalRowWords .insideOpposite label.isSome (label.getD false))[a.val]?.getD 0 =
      lowWindowOppositeBasis label a := by
  cases label with
  | none => fin_cases a <;> decide
  | some b => cases b <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_outNormal (l : Bool × Bool) (a : Fin 4) :
    (selectorLowLocalRowWords .outsideNormal l.1 l.2)[a.val]?.getD 0 =
      alignedNormalForm (some l) (fun b => if b = a then 1 else 0) := by
  rcases l with ⟨l,r⟩
  cases l <;> cases r <;> fin_cases a <;> decide

theorem selectorLowLocalRowWords_outOpposite (l : Bool × Bool) (a : Fin 3) :
    (selectorLowLocalRowWords .outsideOpposite l.1 l.2)[a.val]?.getD 0 =
      alignedOppositeForm (some l) (fun b => if b = a then 1 else 0) := by
  rcases l with ⟨l,r⟩
  cases l <;> cases r <;> fin_cases a <;> decide

/-- The actual five-word window descriptor uses these row tags and bits.
The stride is supplied independently from the mixed-radix address formula. -/
def selectorLowOuterRow {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    SelectorLowLocalRow × Bool × Bool :=
  if h : inside i then
    let label := lowWindowWord group.1 slot.val ⟨i,h⟩
    (i.elim (fun _ => .insideNormal) (fun _ => .insideOpposite),
      label.isSome,label.getD false)
  else
    (i.elim (fun _ => .outsideNormal) (fun _ => .outsideOpposite),
      lowWindowMixedGroupAnchor inside group i)

theorem selectorLowOuterRow_exact {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    let r := selectorLowOuterRow inside cap group slot i
    let words := selectorLowLocalRowWords r.1 r.2.1 r.2.2
    words.length = i.elim (fun _ => 4) (fun _ => 3) ∧
      ∀ digit : LowWindowLetter i, words[digit.val]?.getD 0 =
        selectorLowOuterLocalFactors inside cap group slot i digit := by
  intro r words
  cases i with
  | inl i =>
    by_cases h : inside (.inl i)
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedBasis]
        using selectorLowLocalRowWords_inNormal (lowWindowWord group.1 slot.val ⟨.inl i,h⟩) digit
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedWeight]
        using selectorLowLocalRowWords_outNormal (lowWindowMixedGroupAnchor inside group (.inl i)) digit
  | inr i =>
    by_cases h : inside (.inr i)
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedBasis]
        using selectorLowLocalRowWords_inOpposite (lowWindowWord group.1 slot.val ⟨.inr i,h⟩) digit
    · refine ⟨by simp [words,r,selectorLowOuterRow,h,selectorLowLocalRowWords],?_⟩
      intro digit
      simpa [words,r,selectorLowOuterRow,selectorLowOuterLocalFactors,h,lowWindowMixedWeight]
        using selectorLowLocalRowWords_outOpposite (lowWindowMixedGroupAnchor inside group (.inr i)) digit

/-- Runtime rows follow a coordinate ordering, with an empty row outside
the stored dimension. This function only specifies the records' values. -/
def selectorLowOuterScheduleWords {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (i : ℕ) : List ℤ :=
  if hi : i < k+k then
    let r := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    selectorLowLocalRowWords r.1 r.2.1 r.2.2
  else []

/-- The layer enumeration covers each supported outer word once, and its
compact digit at each coordinate is the actual nonzero local letter. -/
noncomputable def selectorLowOuterScheduleSupport {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    Fin (selectorLowProductCount choices (k+k)) ≃
      {word : LowRunOuterLetters k //
        ∀ i, selectorLowOuterLocalFactors inside cap group slot i (word i) ≠ 0} := by
  intro words choices
  let w (i : ℕ) (j : ℕ) := (words i)[j]?.getD 0
  have he (i : Fin (k+k)) :
      let rad := (words i.val).length
      ∃ (e : Fin rad ≃ LowWindowLetter (order i)),
        (∀ d, (e d).val = d.val) ∧
        ∀ d, w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (e d) := by
    have h := selectorLowOuterRow_exact inside cap group slot (order i)
    have hf : (words i.val).length = (order i).elim (fun _ => 4) (fun _ => 3) := by
      simpa [words,selectorLowOuterScheduleWords,i.isLt] using h.1
    refine ⟨finCongr hf,fun _ => rfl,?_⟩
    intro d
    have hh := h.2 (finCongr hf d)
    change (words i.val)[(finCongr hf d).val]?.getD 0 = _
    simpa only [words,selectorLowOuterScheduleWords,dif_pos i.isLt] using hh
  let letter (i : Fin (k+k)) := Classical.choose (he i)
  have hLetter (i : Fin (k+k)) (d : Fin ((words i.val).length)) :
      w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (letter i d) :=
    (Classical.choose_spec (he i)).2 d
  let decode (i : Fin (k+k)) :
      {a : Fin ((words i.val).length) // w i.val a.val ≠ 0} ≃
      {a : LowWindowLetter (order i) // selectorLowOuterLocalFactors inside cap group slot (order i) a ≠ 0} :=
    (letter i).subtypeEquiv (fun d => by rw [hLetter])
  refine (selectorLowProductSupportEquiv w (fun i => (words i).length) (k+k)).trans ?_
  refine (Equiv.piCongrRight decode).trans ?_
  let F := fun i : Fin k ⊕ Fin k =>
    {a : LowWindowLetter i // selectorLowOuterLocalFactors inside cap group slot i a ≠ 0}
  refine (Equiv.piCongrLeft F order).trans ?_
  exact ⟨(fun v => ⟨fun i => (v i).val,fun i => (v i).property⟩),
    (fun v i => ⟨v.val i,v.property i⟩), (fun _ => rfl), (fun _ => rfl)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Total array-index views of the product schedule for the RAM theorem.
Only valid compact ranks are ever accessed. -/
noncomputable def selectorLowProductIndices (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (seed n j : ℕ) : ℕ :=
  if h : j < selectorLowProductCount choices n then
    seed + ∑ i : Fin n, delta i.val (selectorLowProductWord choices n ⟨j,h⟩ i).val
  else 0

noncomputable def selectorLowProductWeights (choices : ℕ → ℕ) (factor : ℕ → ℕ → ℤ)
    (seed : ℤ) (n j : ℕ) : ℤ :=
  if h : j < selectorLowProductCount choices n then
    seed * ∏ i : Fin n, factor i.val (selectorLowProductWord choices n ⟨j,h⟩ i).val
  else 0

theorem selectorLowProductArrays_step (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (factor : ℕ → ℕ → ℤ) (seed : ℕ) (scale : ℤ) {n a j : ℕ}
    (ha : a < choices n) (hj : j < selectorLowProductCount choices n) :
    selectorLowProductIndices choices delta seed (n+1) (a*selectorLowProductCount choices n+j) =
      selectorLowProductIndices choices delta seed n j + delta n a ∧
    selectorLowProductWeights choices factor scale (n+1) (a*selectorLowProductCount choices n+j) =
      selectorLowProductWeights choices factor scale n j * factor n a := by
  let t := @finProdFinEquiv (choices n) (selectorLowProductCount choices n) (⟨a,ha⟩,⟨j,hj⟩)
  have h := selectorLowProductWord_step choices delta factor seed scale ⟨a,ha⟩ ⟨j,hj⟩
  have ht : t.val = a*selectorLowProductCount choices n+j := h.1
  have hlt : t.val < selectorLowProductCount choices (n+1) := t.isLt
  rw [← ht]
  have he : (⟨t.val,hlt⟩ : Fin (selectorLowProductCount choices (n+1))) = t := Fin.ext rfl
  simpa only [selectorLowProductIndices,selectorLowProductWeights,dif_pos hlt,dif_pos hj,he,t]
    using h.2

@[simp] theorem selectorLowProductIndices_initial (choices : ℕ → ℕ) (delta : ℕ → ℕ → ℕ)
    (seed : ℕ) : selectorLowProductIndices choices delta seed 0 0 = seed := by
  simp [selectorLowProductIndices,selectorLowProductCount]

@[simp] theorem selectorLowProductWeights_initial (choices : ℕ → ℕ) (factor : ℕ → ℕ → ℤ)
    (scale : ℤ) : selectorLowProductWeights choices factor scale 0 0 = scale := by
  simp [selectorLowProductWeights,selectorLowProductCount]


theorem selectorLowOuterScheduleSupport_digit {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let rad := fun i => (words i).length
    let choices := fun i => selectorLowLocalSupportCount (w i) (rad i)
    ∀ (j : Fin (selectorLowProductCount choices (k+k))) (i : Fin (k+k)),
      let a := selectorLowProductSupportEquiv w rad (k+k) j i
      let word := (selectorLowOuterScheduleSupport order inside cap group slot j).val
      (word (order i)).val = a.val.val ∧
        selectorLowOuterLocalFactors inside cap group slot (order i) (word (order i)) = w i.val a.val.val := by
  intro words w rad choices j i digit word
  unfold word selectorLowOuterScheduleSupport
  simp only [Equiv.trans_apply,Equiv.coe_fn_mk,Equiv.piCongrLeft_apply_apply,Equiv.piCongrRight_apply,Pi.map,Equiv.subtypeEquiv_apply]
  have he : ∃ (e : Fin (rad i.val) ≃ LowWindowLetter (order i)),
      (∀ d, (e d).val = d.val) ∧
      ∀ d, w i.val d.val = selectorLowOuterLocalFactors inside cap group slot (order i) (e d) := by
    have h := selectorLowOuterRow_exact inside cap group slot (order i)
    have hf : rad i.val = (order i).elim (fun _ => 4) (fun _ => 3) := by
      simpa [rad,words,selectorLowOuterScheduleWords,i.isLt] using h.1
    refine ⟨finCongr hf,fun _ => rfl,?_⟩
    intro d
    change (words i.val)[(finCongr hf d).val]?.getD 0 = _
    simpa only [words,selectorLowOuterScheduleWords,dif_pos i.isLt] using h.2 (finCongr hf d)
  exact ⟨(Classical.choose_spec he).1 digit.val, ((Classical.choose_spec he).2 digit.val).symm⟩

noncomputable def selectorLowOuterScheduleJob {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    Fin (selectorLowProductCount choices (k+k)) ↪ SelectorLowRootWindowIndex inside :=
  ((selectorLowOuterScheduleSupport order inside cap group slot).toEmbedding.trans
    ⟨Subtype.val,Subtype.val_injective⟩).trans (lowWindowSplit inside).toEmbedding

theorem selectorLowOuterScheduleJob_omit {k : ℕ}
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (idx : SelectorLowRootWindowIndex inside)
    (hOmit : ∀ j, selectorLowOuterScheduleJob order inside cap group slot j ≠ idx) :
    selectorLowRootWindowWeight inside cap group slot idx = 0 := by
  by_contra h
  let w := (lowWindowSplit inside).symm idx
  have hW : selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside w) ≠ 0 := by
    simpa [w] using h
  rw [selectorLowRootWindowWeight_prod] at hW
  have hp : ∀ i, selectorLowOuterLocalFactors inside cap group slot i (w i) ≠ 0 := by
    intro i
    have h := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hW).2
    exact h i (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := (selectorLowOuterScheduleSupport order inside cap group slot).surjective ⟨w,hp⟩
  apply hOmit j
  change lowWindowSplit inside (((selectorLowOuterScheduleSupport order inside cap group slot) j).val) = idx
  rw [hj]
  exact Equiv.apply_symm_apply _ _

/-- The final product columns are the true physical read offsets and signed
outer-window weights, with seed factors for the selected private channel. -/
theorem selectorLowOuterScheduleColumns {M k stride degree : ℕ}
    (normalRare : Fin M → Bool) (channelFactor : ℤ)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap) :
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let delta := fun i q => if hi : i < k+k then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let factor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank normalRare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*channelFactor
    ∀ j : Fin (selectorLowProductCount choices (k+k)),
      let outer := (selectorLowOuterScheduleSupport order inside cap group slot j).val
      let job := selectorLowOuterScheduleJob order inside cap group slot j
      selectorLowProductIndices choices delta seed (k+k) j.val =
        selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val normalRare degree ∧
      selectorLowProductWeights choices factor scale (k+k) j.val =
        selectorLowRootWindowWeight inside cap group slot job*channelFactor := by
  intro words w choices digit delta factor seed scale j outer job
  have hLocal (i : Fin (k+k)) :
      let z := (selectorLowProductWord choices (k+k) j i).val
      (outer (order i)).val = digit i.val z ∧
        selectorLowOuterLocalFactors inside cap group slot (order i) (outer (order i)) = factor i.val z := by
    have hi := (selectorLowProductWord choices (k+k) j i).isLt
    simpa only [outer,digit,factor,selectorLowProductSupportEquiv,Equiv.trans_apply,
      Equiv.piCongrRight_apply,Pi.map,dif_pos hi] using
      selectorLowOuterScheduleSupport_digit order inside cap group slot j i
  constructor
  · rw [selectorLowRootWindowOffset_sum]
    rw [selectorLowProductIndices,dif_pos j.isLt]
    congr 1
    rw [← Equiv.sum_comp order]
    apply Finset.sum_congr rfl
    intro i _
    simp only [delta,dif_pos i.isLt,(hLocal i).1]
  · change _ = selectorLowRootWindowWeight inside cap group slot (lowWindowSplit inside outer)*channelFactor
    rw [selectorLowRootWindowWeight_prod]
    rw [selectorLowProductWeights,dif_pos j.isLt]
    rw [← Equiv.prod_comp order]
    have hProd :
        (∏ i : Fin (k+k), factor i.val (selectorLowProductWord choices (k+k) j i).val) =
          ∏ i : Fin (k+k), selectorLowOuterLocalFactors inside cap group slot (order i) (outer (order i)) :=
      Finset.prod_congr rfl (fun i _ => (hLocal i).2.symm)
    rw [hProd]
    dsimp only [scale,Function.comp_apply]
    ac_rfl

/-- The schedule controller consumes the genuine outer-window support
records and publishes exactly the arrays consumed by the packed gather. -/
theorem selectorLowSparseOuterSchedule_meets
    {lim : Limits} {P : Program} {d entry pLayer pExtend rankA weightA rankB weightB
      descriptors M k stride degree : ℕ} {μ : ℕ → ℤ}
    (normalRare : Fin M → Bool) (channelFactor : ℤ)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (group : LowWindowMixedGroup inside) (slot : LowWindowCoordinate {i // inside i} cap)
    (deltaPtr factorPtr : ℕ → ℕ) (keep : ℕ → Prop)
    (he : P[entry]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+1 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (3 : ℤ) ≤ lim.word) (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word)
    (hDescriptors : descriptors+3*(k+k) ≤ lim.space) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let factor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank normalRare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*channelFactor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices factor scale
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let rank := fun j => if h : j < count dim then selectorLowRootWindowOffset stride
      (selectorLowOuterWordRank ((lowWindowSplit inside).symm (job ⟨j,h⟩))).val normalRare degree else 0
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i : Fin dim, let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    μ rankA = (seed : ℤ) → μ weightA = scale →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*factor i a| ≤ lim.word) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1] μ
      ((∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10)
      (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < count dim,
          out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) =
            (if hj : j < count dim then
              selectorLowRootWindowWeight inside cap group slot (job ⟨j,hj⟩)*channelFactor else 0)) ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words w choices count digit place delta factor seed scale indices weights job rank
    hCount hWords hRecords hKeep hSeed hScale hBuffers hOutputSep hInputSep hKeepSep
    hLocal hLocalKeep hValues
  have hRead (i : ℕ) (hi : i < dim) :
      μ (descriptors+3*i) = (choices i : ℤ) ∧
      μ (descriptors+3*i+1) = (deltaPtr i : ℤ) ∧
      μ (descriptors+3*i+2) = (factorPtr i : ℤ) := by
    have h := selectorLowSupportRecordLoaded_read (hRecords ⟨i,hi⟩)
    have hi' : i < k+k := hi
    simpa only [choices,w,words,selectorLowOuterScheduleWords,dif_pos hi'] using
      And.intro h.1 (And.intro h.2.1 h.2.2.1)
  have hLocalData (i : ℕ) (hi : i < dim) (q : ℕ) (hq : q < choices i) :
      μ (deltaPtr i+q) = (delta i q : ℤ) ∧ μ (factorPtr i+q) = factor i q := by
    have h := (selectorLowSupportRecordLoaded_read (hRecords ⟨i,hi⟩)).2.2.2
    have hi' : i < k+k := hi
    let row := selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)
    let xs := selectorLowLocalRowWords row.1 row.2.1 row.2.2
    have hEq : words i = xs := by
      simp only [words,selectorLowOuterScheduleWords,dif_pos hi',row,xs]
    let C (ys : List ℤ) := selectorLowLocalSupportCount (fun j => ys[j]?.getD 0) ys.length
    let E (ys : List ℤ) := selectorLowLocalSupportEquiv (fun j => ys[j]?.getD 0) ys.length
    have hData (ys : List ℤ) (hy : ys = xs) (hq : q < C ys) :
        μ (deltaPtr i+q) = ((((E ys).symm ⟨q,hq⟩).val.val*place i : ℕ) : ℤ) ∧
          μ (factorPtr i+q) = ys[((E ys).symm ⟨q,hq⟩).val.val]?.getD 0 := by
      subst ys
      exact h ⟨q,hq⟩
    simp only [delta,factor,digit,dif_pos hi,dif_pos hq]
    simpa only [place,dif_pos hi] using hData (words i) hEq hq
  have hInit (j : ℕ) (hj : j < count 0) :
      μ (rankA+j) = (indices 0 j : ℤ) ∧ μ (weightA+j) = weights 0 j := by
    have hj' : j = 0 := by change j < 1 at hj; omega
    subst j
    simpa [indices,weights] using And.intro hSeed hScale
  have hRun := selectorLowSparseScheduleLayers_meets count choices deltaPtr factorPtr delta factor
    indices weights keep he hLayer hExtend hDepth hSpace hSmall hDim hDescriptors hCount
    (fun _ _ => rfl) hWords hRead hKeep hInit hBuffers hOutputSep hInputSep hKeepSep
    hLocal hLocalKeep hLocalData hValues
    (fun _ _ _ ha _ hj => selectorLowProductArrays_step choices delta factor seed scale ha hj)
  refine hRun.mono le_rfl ?_
  intro ret out h
  refine ⟨h.1,?_,h.2.2⟩
  intro j hj
  have hCol := selectorLowOuterScheduleColumns (stride := stride) (degree := degree) normalRare
    channelFactor order inside cap group slot ⟨j,hj⟩
  constructor
  · rw [(h.2.1 j hj).1]
    congr 1
    simpa only [indices,rank,dif_pos hj,job,selectorLowOuterScheduleJob,
      Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Function.Embedding.coeFn_mk,
      Equiv.symm_apply_apply] using hCol.1
  · rw [(h.2.1 j hj).2,dif_pos hj]
    exact hCol.2

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Emit the packed private channel roots, then build and consume the sparse
schedule for one requested window coefficient. -/
def selectorLowOuterGatherBody (pBlocks pGather : ℕ) : Stmt :=
  .call pBlocks [v 0,v 1,v 2,v 3,k 0] 13 ;;
  .call pGather [v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 1] 0



/-- Use the physical channel block layout to derive each sparse read address. -/
theorem selectorLowPackedSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB dim descriptors initial terms
      base count stride scheduleTime : ℕ} {μ : ℕ → ℤ}
    (weight : ℕ → ℤ) (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (job : Fin terms ↪ SelectorLowRootWindowIndex inside)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (outerRank : LowRunOuterLetters k → Fin count)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRank : (selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space)
    (hWeight : (selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space)
    (hBase : base+count*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let offset := fun outer => selectorLowRootWindowOffset stride (outerRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j : Fin terms, weight j.val = selectorLowRootWindowWeight inside cap group slot (job j)*factor) →
    (∀ idx, (∀ j, job j ≠ idx) → selectorLowRootWindowWeight inside cap group slot idx = 0) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,initial]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,initial,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro rare factor offset rank hPacked hW hOmit hKeep hWord hSum hSchedule
  have hRange : ∀ j < terms, rank j < count*(2^M*stride) := by
    intro j hj
    simpa only [rank,offset,dif_pos hj] using selectorLowRootWindowOffset_lt rare hDegree
      (outerRank ((lowWindowSplit inside).symm (job ⟨j,hj⟩))).isLt
  refine selectorLowSparseWindowGather_meets rank weight keep inside cap degree group slot job
    (lowRunChannelRoot right raw channel) factor ?_ hW ?_ he hGather hDepth hSpace
    hRank hWeight hBase hRange hKeep hWord hSum hSchedule
  · intro j
    simpa only [rank,dif_pos j.isLt] using hPacked ((lowWindowSplit inside).symm (job j))
  · intro idx h
    rw [hOmit idx h,zero_mul]







/-- The canonical compact schedule supplies every nonzero window term. -/
theorem selectorLowCanonicalSparseWindowGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride scheduleTime : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let choices := fun i => selectorLowLocalSupportCount (fun j => (words i)[j]?.getD 0) (words i).length
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (Meets lim P pSchedule (d+1) [rankA,weightA,rankB,weightB,dim,descriptors,1]
      μ scheduleTime (fun ret out => ret = ((selectorLowPrivateBuffers rankA rankB dim).1 : ℤ) ∧
        (∀ j < terms, out ((selectorLowPrivateBuffers rankA rankB dim).1+j) = (rank j : ℤ) ∧
          out ((selectorLowPrivateBuffers weightA weightB dim).1+j) = weight j) ∧
        ∀ z, keep z → out z = μ z)) →
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words choices terms job rare factor offset rank weight hRank hWeight
    hPacked hKeep hWord hSum hSchedule
  refine selectorLowPackedSparseWindowGather_meets weight keep right inside cap degree group slot job
    channel raw selectorLowOuterWordRank he hGather hDepth hSpace hRank hWeight hBase hDegree
    hPacked ?_ ?_ hKeep hWord hSum hSchedule
  · intro j
    exact dif_pos j.isLt
  · exact selectorLowOuterScheduleJob_omit order inside cap group slot

/-- The canonical compact schedule supplies every nonzero window term. -/
theorem selectorLowCanonicalRecordsGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (deltaPtr factorPtr : ℕ → ℕ)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+2 < lim.depth) (hSmall : (3 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ j < terms, keep (base+rank j)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    (∀ i : Fin dim, let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) μ) →
    (∀ i < dim, ∀ j < 3, keep (descriptors+3*i+j)) →
    μ rankA = (seed : ℤ) → μ weightA = scale →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, keep z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, keep (deltaPtr i+a) ∧ keep (factorPtr i+a)) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P entry d [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,
      (selectorLowPrivateBuffers weightA weightB dim).1,base] μ
      (scheduleTime+selectorLowWeightedGatherTime terms+35)
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim words rare factor w choices count digit place delta localFactor seed scale indices weights
    terms job offset rank weight hRank hWeight hPacked hKeep hWord hSum hCount hChoices hRecords
    hDescKeep hSeed hScale hBuffers hSep hInputSep hKeepSep hLocal hLocalKeep hValues scheduleTime
  have hRun := selectorLowSparseOuterSchedule_meets (d := d+1) (stride := stride)
    (degree := degree) (μ := μ) rare factor order inside cap group slot deltaPtr factorPtr keep
    hSchedule hLayer hExtend (by omega) hSpace hSmall hDim hDescriptors hCount hChoices
    hRecords hDescKeep hSeed hScale hBuffers hSep hInputSep hKeepSep hLocal hLocalKeep hValues
  exact selectorLowCanonicalSparseWindowGather_meets keep right inside cap degree group slot order
    channel raw he hGather (by omega) hSpace hBase hDegree hRank hWeight hPacked hKeep hWord hSum hRun

/-- Start the rank and weight product schedule with one empty word. -/
def selectorLowScheduleSeedBody : Stmt :=
  .store (v 0) (v 2) ;;
  .store (v 1) (v 3) ;;
  .set 0 (k 1)

theorem selectorLowScheduleSeed_meets {lim : Limits} {P : Program}
    {d entry rank weight seed : ℕ} {scale : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some selectorLowScheduleSeedBody)
    (hRank : rank < lim.space) (hWeight : weight < lim.space) (hSep : rank ≠ weight)
    (hWord : (seed : ℤ) ≤ lim.word) (hScale : |scale| ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word) :
    Meets lim P entry d [rank,weight,seed,scale] μ 15
      (fun ret out => ret = 1 ∧ out rank = (seed : ℤ) ∧ out weight = scale ∧
        ∀ z, z ≠ rank → z ≠ weight → out z = μ z) := by
  apply Meets.of_body he
  unfold selectorLowScheduleSeedBody
  light_store rank (seed : ℤ) using hRank,hWord
  light_store weight scale using hWeight,hScale
  refine Ends.setTo 1 ?_ (by light_side) (by light_time)
  refine ⟨rfl,by simp [hSep],by simp,?_⟩
  intro z hzRank hzWeight
  simp [hzRank,hzWeight]

/-- Build compact support records before evaluating a sparse window.
The record builder and the gather share the descriptor array. -/
def selectorLowSupportGatherBody (pRecords pSeed pGather : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5] 15 ;;
  .call pSeed [v 6,v 7,v 10,v 14] 15 ;;
  .call pGather [v 6,v 7,v 8,v 9,v 0,v 5,v 15,v 11,v 12,v 13] 0


/-- Turn input flag rows into support fields, then build and gather the
sparse window using the total coordinate count computed from both axes. -/
def selectorLowCoordinateGatherBody (pFields pSupportGather : ℕ) : Stmt :=
  .call pFields [v 0,v 1,v 2,v 3,v 16] 18 ;;
  .call pSupportGather [v 2 +' v 3,v 1,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 12,v 13,v 14,v 15,v 17] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Seed writes cannot invalidate a compact support record whose
descriptor and compact columns are outside both seed cells. -/
theorem SelectorLowSupportRecordLoaded.preserve_seed
    {kind : SelectorLowLocalRow} {a b : Bool} {stride rankPtr weightPtr descriptor rankA weightA : ℕ}
    {mid seeded : ℕ → ℤ}
    (h : selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor mid)
    (hFrame : ∀ z, z ≠ rankA → z ≠ weightA → seeded z = mid z)
    (hDesc : ∀ j < 3, descriptor+j ≠ rankA ∧ descriptor+j ≠ weightA)
    (hRank : ∀ j < 4, rankPtr+j ≠ rankA ∧ rankPtr+j ≠ weightA)
    (hWeight : ∀ j < 4, weightPtr+j ≠ rankA ∧ weightPtr+j ≠ weightA) :
    selectorLowSupportRecordLoaded kind a b stride rankPtr weightPtr descriptor seeded := by
  refine ⟨?_,?_⟩
  · intro j hj
    have hp := hDesc j (show j < 3 from hj)
    exact (hFrame _ hp.1 hp.2).trans (h.1 j hj)
  · intro j hj hj'
    let words := selectorLowLocalRowWords kind a b
    let w := fun (j : ℕ) => words[j]?.getD 0
    have hPos : selectorLowLocalSupportCount w j < 4 :=
      (selectorLowLocalSupportCount_le w j).trans_lt
        (hj.trans_le (selectorLowLocalRowWords_length_le kind a b))
    have hr := hRank _ hPos
    have hw := hWeight _ hPos
    exact ⟨(hFrame _ hr.1 hr.2).trans (h.2 j hj hj').1,
      (hFrame _ hw.1 hw.2).trans (h.2 j hj hj').2⟩


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch



/-- Canonical Boolean input for a stored-window coordinate. For an inside
coordinate only its selected label bit is relevant. Both supplied label
bits agree so that either radix picks the same label. -/
def selectorLowCoordinateWindowFlags {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    Bool × Bool × Bool × Bool :=
  if h : inside i then
    let label := lowWindowWord group.1 slot.val ⟨i,h⟩
    (true,label.isNone,label.getD false,label.getD false)
  else
    (false,false,lowWindowMixedGroupAnchor inside group i)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Serialize the group anchor and the rare-slot bit in flattened coordinate
order. A slot bit is relevant only within the window. -/
def selectorLowCoordinateWindowSource {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (i : Fin k ⊕ Fin k) :
    Bool × Bool × Bool × Bool :=
  (decide (inside i),if h : inside i then decide (⟨i,h⟩ ∈ slot.val) else false,
    lowWindowMixedGroupAnchor inside group i)

def selectorLowCoordinateFlagsFromAnchor (inside rare a b : Bool) : Bool × Bool × Bool × Bool :=
  (inside,inside && rare,
    if inside then !rare && (a || b) else a,
    if inside then !rare && (a || b) else b)


def selectorLowCoordinateFourBits (f : Bool × Bool × Bool × Bool) : List ℤ :=
  [selectorLowCoordinateBit f.1,selectorLowCoordinateBit f.2.1,
   selectorLowCoordinateBit f.2.2.1,selectorLowCoordinateBit f.2.2.2]

private def selectorLowCoordinateFlagsLocalExprs : List Expr :=
  [v 1,v 1 *' v 2,
    v 1 *' (k 1 -' v 2) *' (v 3 +' v 4 -' v 3 *' v 4) +' (k 1 -' v 1) *' v 3,
    v 1 *' (k 1 -' v 2) *' (v 3 +' v 4 -' v 3 *' v 4) +' (k 1 -' v 1) *' v 4]

/-- ABI `[dst,inside,slot,anchorA,anchorB]`. -/
def selectorLowCoordinateFlagsLocalBody : Stmt :=
  selectorArenaEmit (v 0) 0 selectorLowCoordinateFlagsLocalExprs


/-- Read canonical anchor records and emit canonical flags. The two spans
have four words per coordinate and are disjoint. -/
def selectorLowCoordinateFlagsBody (pLocal : ℕ) : Stmt :=
  .for 3 (v 2) (.set 4 (v 0 +' k 4 *' v 3) ;;
    .call pLocal [v 1 +' k 4 *' v 3,M (v 4),M (v 4 +' k 1),M (v 4 +' k 2),M (v 4 +' k 3)] 5) ;;
  .set 0 (k 0)

def selectorLowCoordinateFlagsTime (dim : ℕ) : ℕ := 165*dim+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Generate the canonical flags and execute the checked coordinate gather.
The extra first argument is the serialized group-and-slot source. -/
def selectorLowCoordinateFlagsGatherBody (pFlags pGather : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,k 2 *' v 3] 19 ;;
  .call pGather [v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17,v 18] 0

def selectorLowCoordinateFlagsGatherTime (k gatherTime : ℕ) : ℕ :=
  selectorLowCoordinateFlagsTime (k+k)+selectorLowCoordinateScheduleTime k k+gatherTime+110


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

open Light Polynomial

private def selectorLowSharedRootJobExpr (i : ℕ) : Expr := M (v 3 +' k i)

/-- Store one group/slot coefficient. Its 19 input fields are the
serialized gather's existing argument order. -/
def selectorLowSharedRootJobBody (pGather : ℕ) : Stmt :=
  .set 3 (v 0 +' k 19 *' v 1) ;;
  .call pGather ((List.range 19).map selectorLowSharedRootJobExpr) 4 ;;
  .store (v 2) (v 4) ;;
  .set 0 (k 0)

def selectorLowSharedRootJobArgs (mem : ℕ → ℤ) (context row : ℕ) : List ℤ :=
  (List.range 19).map fun i => mem (context+19*row+i)

def selectorLowSharedRootJobTime (fuel : ℕ) : ℕ := fuel+180



/-- One packed sweep serves every degree and every channel with the chosen
opposite private word. -/
def SelectorLowSharedRootsLoaded {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (base stride : ℕ) (mem : ℕ → ℤ) : Prop :=
  ∀ (outer : LowRunOuterLetters k) (channel : Finset (LowRunSite M)),
    lowRunPrivateOpposite right channel = opposite → ∀ degree < stride,
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    (lowRunChannelRoot right raw channel outer).coeff degree =
      factor * mem (base+selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree)


/-- The fixed top-level code calls the channel-root producer once, before
the coefficient sweep over its already materialized table. -/
def selectorLowSharedRootsBatchBody (pBins pJobs : ℕ) : Stmt :=
  .call pBins [v 0,v 1,v 2,v 3,k 0] 7 ;;
  .call pJobs [v 4,v 5,v 6,k 1,k 0] 0

def selectorLowSharedRootJobsTime (count : ℕ) (fuel : ℕ → ℕ) : ℕ :=
  (∑ j ∈ Finset.range count, (selectorLowSharedRootJobTime (fuel j)+55))+5




/-- The order used by the channel sweep is the same dense rank order used
by every consumer. Out-of-range indices do not occur in the loop. -/
def selectorLowSharedOuterWordAt (k i : ℕ) : LowRunOuterLetters k :=
  if hi : i < 4^k*3^k then selectorLowOuterWordRank.symm ⟨i,hi⟩
  else fun a => ⟨0,by cases a <;> simp⟩

@[simp] theorem selectorLowSharedOuterWordAt_rank {k : ℕ} (word : LowRunOuterLetters k) :
    selectorLowSharedOuterWordAt k (selectorLowOuterWordRank word).val = word := by
  rw [selectorLowSharedOuterWordAt,dif_pos (selectorLowOuterWordRank word).isLt]
  exact selectorLowOuterWordRank.symm_apply_apply word





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

private def seedRow : Expr := v 0 +' k 4 *' v 4
private def seedAnchorA : Expr := M (seedRow +' k 2)
private def seedAnchorB : Expr := M (seedRow +' k 3)

/-- ABI `[src,dim,channelFactor]`. Accumulate the sign of the selected
slot bits directly from the serialized group anchors. -/
def selectorLowWeightSeedBody : Stmt :=
  .set 3 (v 2) ;;
  .for 4 (v 1)
    (.set 3 (v 3 *' (k 1 -' k 2 *' M (seedRow +' k 1) *'
      (seedAnchorA +' seedAnchorB -' seedAnchorA *' seedAnchorB)))) ;;
  .set 0 (v 3)

def selectorLowWeightSeedSign (f : Bool × Bool × Bool × Bool) : ℤ :=
  if f.2.1 && (f.2.2.1 || f.2.2.2) then -1 else 1





/-- ABI `[channelRank,stride,degree]`. Compute the offset shared by
all terms of one coefficient request. -/
def selectorLowRankSeedBody : Stmt :=
  .set 0 (v 0 *' v 1 +' v 2)



/-- Compute both seed values from a serialized request before calling the
window gather. The final four inputs describe the selected channel and degree. -/
def selectorLowDerivedSeedGatherBody (pRank pWeight pGather : ℕ) : Stmt :=
  .call pRank [v 15,v 16,v 17] 19 ;;
  .call pWeight [v 0,k 2 *' v 3,v 18] 20 ;;
  .call pGather [v 0,v 1,v 2,v 3,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,
    v 19,v 12,v 13,v 14,v 20] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Multiply the first word of each compact support record. The empty
schedule has one term. ABI `[descriptors,dim]`. -/
def selectorLowSupportCountBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' M (v 0 +' k 3 *' v 3))) ;;
  .set 0 (v 2)

def selectorLowSupportCountTime (dim : ℕ) : ℕ := 25*dim+25

theorem selectorLowSupportCount_meets {lim : Limits} {P : Program}
    {d entry descriptors dim : ℕ} {μ : ℕ → ℤ} (count : ℕ → ℕ)
    (he : P[entry]? = some selectorLowSupportCountBody)
    (hAddr : descriptors+3*dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (3 : ℤ) ≤ lim.word)
    (hRead : ∀ i < dim, μ (descriptors+3*i) = (count i : ℤ))
    (hCount : ∀ i < dim, (count i : ℤ) ≤ lim.word)
    (hProd : ∀ j ≤ dim, ((∏ i ∈ Finset.range j, count i : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [descriptors,dim] μ (selectorLowSupportCountTime dim)
      (fun ret out => ret = ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ∧ out = μ) := by
  let prod (j : ℕ) := ∏ i ∈ Finset.range j, count i
  let args (j : ℕ) : List ℤ := [descriptors,dim,prod j,j]
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame (args j),μ⟩
  have hDim : (dim : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold selectorLowSupportCountBody selectorLowSupportCountTime
  light_set (1 : ℤ)
  refine Ends.pieceThen (T₁ := 25*dim+10)
    (Ends.for (Q := Inv dim) Inv dim 15 ?_ ?_ ?_ ?_ hDim ?_) ?_ ?_
  · change (⟨Function.update (frame [↑descriptors,↑dim,1]) 3 0,μ⟩ : State) =
      ⟨frame (args 0),μ⟩
    rw [update_frame_setLocal]
    simp [args,prod,setLocal]
  · intro j σ hj _ hInv
    change σ = _ at hInv
    subst σ
    have hLoad := hRead j hj
    have hBound := hCount j hj
    have hAddress : ((descriptors : ℤ)+3*(j : ℤ)).toNat = descriptors+3*j := by omega
    have hCurrent := hProd j hj.le
    have hNext := hProd (j+1) (by omega)
    have hStep : prod (j+1) = prod j*count j := Finset.prod_range_succ count j
    have hCastStep : (prod (j+1) : ℤ) = (prod j : ℤ)*(count j : ℤ) := by exact_mod_cast hStep
    have hFit : (prod j : ℤ)*(count j : ℤ) ≤ lim.word := by
      rw [← hCastStep]
      exact hNext
    have hPos : 0 ≤ (prod j : ℤ)*(count j : ℤ) := by positivity
    refine Ends.setTo (prod (j+1) : ℤ) ?_ (by light_side [args,hAddress,hLoad,hCastStep]) (by light_time)
    refine ⟨rfl,?_⟩
    simp [Inv,args,update_frame_setLocal,setLocal]
  · intro σ _
    simp [Inv]
  · intro j σ hj _ hInv
    change σ = _ at hInv
    subst σ
    light_side [args]
  · simp only [Expr.cost]
    omega
  · intro σ h
    change σ = _ at h
    subst σ
    have hFinal := hProd dim le_rfl
    exact Ends.setTo (prod dim : ℤ) ⟨rfl,rfl⟩ (by light_side [args]) (by light_time)
  · light_time

theorem selectorLowSupportCount_nonzero_prefix_le (count : ℕ → ℕ) {dim j : ℕ}
    (hj : j ≤ dim) (hPositive : ∀ i < dim, 0 < count i) :
    (∏ i ∈ Finset.range j, count i) ≤ ∏ i ∈ Finset.range dim, count i := by
  induction dim with
  | zero =>
    have : j=0 := by omega
    subst j
    exact le_rfl
  | succ dim ih =>
    by_cases h : j ≤ dim
    · refine (ih h (fun i hi => hPositive i (by omega))).trans ?_
      rw [Finset.prod_range_succ]
      have hp := hPositive dim (Nat.lt_succ_self _)
      simpa using Nat.mul_le_mul_left (∏ i ∈ Finset.range dim, count i) hp
    · have : j=dim+1 := by omega
      subst j
      exact le_rfl

/-- The compact rows built by the scheduler expose the needed first words. -/
theorem selectorLowSupportCount_records_meets {lim : Limits} {P : Program}
    {d entry descriptors dim : ℕ} {μ : ℕ → ℤ}
    (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool)
    (stride rankPtr weightPtr : ℕ → ℕ)
    (he : P[entry]? = some selectorLowSupportCountBody)
    (hAddr : descriptors+3*dim ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hRows : ∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i) (stride i)
      (rankPtr i) (weightPtr i) (descriptors+3*i) μ) :
    let count := fun i =>
      let words := selectorLowLocalRowWords (kind i) (a i) (b i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ≤ lim.word →
    Meets lim P entry d [descriptors,dim] μ (selectorLowSupportCountTime dim)
      (fun ret out => ret = ((∏ i ∈ Finset.range dim, count i : ℕ) : ℤ) ∧ out = μ) := by
  intro count hWord
  have hPositive (i : ℕ) : 0 < count i := by
    dsimp only [count]
    cases kind i <;> cases a i <;> cases b i <;> decide
  refine selectorLowSupportCount_meets count he hAddr hSpace (by omega) ?_ ?_ ?_
  · intro i hi
    exact (selectorLowSupportRecordLoaded_read (hRows i hi)).1
  · intro i hi
    have hle := selectorLowLocalSupportCount_le
      (fun j => (selectorLowLocalRowWords (kind i) (a i) (b i))[j]?.getD 0)
      (selectorLowLocalRowWords (kind i) (a i) (b i)).length
    have h4 := selectorLowLocalRowWords_length_le (kind i) (a i) (b i)
    change count i ≤ _ at hle
    omega
  · intro j hj
    exact (Nat.cast_le.mpr (selectorLowSupportCount_nonzero_prefix_le count hj
      (fun i _ => hPositive i))).trans hWord

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Build compact support records, count their Cartesian product, then
initialize the seed and evaluate the sparse gather. The term count is a
return value from the count pass, so it has no caller argument. -/
def selectorLowCountedSupportGatherBody (pRecords pCount pSeed pGather : ℕ) : Stmt :=
  .call pRecords [v 0,v 1,v 2,v 3,v 4,v 5] 15 ;;
  .call pCount [v 5,v 0] 14 ;;
  .call pSeed [v 6,v 7,v 10,v 13] 15 ;;
  .call pGather [v 6,v 7,v 8,v 9,v 0,v 5,v 15,v 14,v 11,v 12] 0

def selectorLowCountedSupportGatherTime (dim recordTime gatherTime : ℕ) : ℕ :=
  recordTime+selectorLowSupportCountTime dim+gatherTime+90

theorem selectorLowCountedSupportGather_meets
    {lim : Limits} {P : Program}
    {d entry pRecords pCount pSeed pGather dim input scratch ranks weights descriptors
      rankA weightA rankB weightB seed liveWeight base recordTime gatherTime : ℕ}
    {μ : ℕ → ℤ} {scale : ℤ} (kind : ℕ → SelectorLowLocalRow) (a b : ℕ → Bool) (stride : ℕ → ℕ)
    (keep : ℕ → Prop) (value : ℤ)
    (he : P[entry]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed pGather))
    (hCount : P[pCount]? = some selectorLowSupportCountBody)
    (hSeed : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hDepth : d < lim.depth) (hSeedRank : rankA < lim.space) (hSeedWeight : weightA < lim.space)
    (hSeedSep : rankA ≠ weightA) (hSeedWord : (seed : ℤ) ≤ lim.word)
    (hScale : |scale| ≤ lim.word) (hSmall : (4 : ℤ) ≤ lim.word)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*dim ≤ lim.space)
    (hSeedKeep : ∀ z, keep z → z ≠ rankA ∧ z ≠ weightA)
    (hRecords : Meets lim P pRecords (d+1) [dim,input,scratch,ranks,weights,descriptors]
      μ recordTime (fun _ mid =>
        (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
          (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) ∧
        ∀ z, keep z → mid z = μ z)) :
    let choices := fun i =>
      let words := selectorLowLocalRowWords (kind i) (a i) (b i)
      selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length
    let terms := selectorLowProductCount choices dim
    (terms : ℤ) ≤ lim.word →
    (∀ mid seeded,
      (∀ i < dim, selectorLowSupportRecordLoaded (kind i) (a i) (b i)
        (stride i) (ranks+4*i) (weights+4*i) (descriptors+3*i) mid) →
      (∀ z, keep z → mid z = μ z) →
      seeded rankA = (seed : ℤ) → seeded weightA = scale →
      (∀ z, z ≠ rankA → z ≠ weightA → seeded z = mid z) →
      Meets lim P pGather (d+1)
        [rankA,weightA,rankB,weightB,dim,descriptors,1,terms,liveWeight,base]
        seeded gatherTime (fun ret out => ret = value ∧ ∀ z, keep z → out z = seeded z)) →
    Meets lim P entry d
      [dim,input,scratch,ranks,weights,descriptors,rankA,weightA,rankB,weightB,
        seed,liveWeight,base,scale] μ (selectorLowCountedSupportGatherTime dim recordTime gatherTime)
      (fun ret out => ret = value ∧ ∀ z, keep z → out z = μ z) := by
  intro choices terms hTerms hGather
  have hTermsEq : terms = ∏ i ∈ Finset.range dim, choices i :=
    selectorLowProductCount_eq choices dim
  apply Meets.of_body he
  unfold selectorLowCountedSupportGatherBody selectorLowCountedSupportGatherTime
  refine Ends.callToThen hRecords ?_ (by light_side) hDepth (by light_time)
  intro ret mid ⟨hLoaded,hKeep⟩
  have hSize := selectorLowSupportCount_records_meets (d := d+1) (μ := mid)
    kind a b stride (fun i => ranks+4*i) (fun i => weights+4*i)
    hCount hDescriptors hSpace hSmall hLoaded
    (by simpa [hTermsEq,choices] using hTerms)
  refine Ends.callToThen hSize ?_ (by light_side) hDepth (by light_time)
  intro retCount counted hCounted
  obtain ⟨hRetCount,hCountNoWrites⟩ := hCounted
  subst counted
  have hRet : retCount = (terms : ℤ) := by simpa [hTermsEq,choices] using hRetCount
  have hInit := selectorLowScheduleSeed_meets (d := d+1) (μ := mid)
    hSeed hSeedRank hSeedWeight hSeedSep hSeedWord hScale (by omega)
  refine Ends.callToThen hInit ?_ (by light_side) hDepth (by light_time)
  rintro _ seeded ⟨rfl,hRank,hWeight,hSeedFrame⟩
  refine Ends.callTo (hGather mid seeded hLoaded hKeep hRank hWeight hSeedFrame) ?_
    (by light_side [hRet]) hDepth (by light_time)
  intro result out ⟨hValue,hFrame⟩
  exact ⟨hValue,fun z hz => (hFrame z hz).trans
    ((hSeedFrame z (hSeedKeep z hz).1 (hSeedKeep z hz).2).trans (hKeep z hz))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Execute the concrete support-record producer, initialize the empty
word seeds, and evaluate the canonical sparse gather. -/
theorem selectorLowCanonicalCountedSupportGather_meets {lim : Limits} {P : Program}
    {d entry pSchedule pGather rankA weightA rankB weightB descriptors
      base stride pLayer pExtend pMain pRecords pCount pSeed pDispatch pIN pIO pON pOO pCompact
      input scratch ranks localWeights : ℕ} {μ : ℕ → ℤ}
    (keep : ℕ → Prop)
    {M k : ℕ} (right : Bool) (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (cap degree : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap)
    (order : Fin (k+k) ≃ Fin k ⊕ Fin k)
    (channel : Finset (LowRunSite M)) (raw : AlignedRawHalf M k → ℤ)
    (pBuild pRow : SelectorLowLocalRow → ℕ)
    (hMain : P[pMain]? = some (selectorLowCountedSupportGatherBody pRecords pCount pSeed entry))
    (hCountBody : P[pCount]? = some selectorLowSupportCountBody)
    (hSeedBody : P[pSeed]? = some selectorLowScheduleSeedBody)
    (hRecordsBody : P[pRecords]? = some (selectorLowSupportWindowBody pDispatch))
    (hDispatch : P[pDispatch]? = some (selectorLowSupportDispatchBody pIN pIO pON pOO))
    (hRecord : ∀ t, P[(match t with
      | .insideNormal => pIN | .insideOpposite => pIO
      | .outsideNormal => pON | .outsideOpposite => pOO)]? =
        some (selectorLowLocalSupportRecordBody (pBuild t)))
    (hBuild : ∀ t, P[pBuild t]? = some (selectorLowLocalSupportBuildBody (pRow t) pCompact))
    (hRow : ∀ t, P[pRow t]? = some (selectorLowLocalRowBody t))
    (hCompact : P[pCompact]? = some selectorLowLocalSupportBody)
    (he : P[entry]? = some (selectorLowSparseGatherBody pSchedule pGather))
    (hGather : P[pGather]? = some selectorLowWeightedGatherBody)
    (hSchedule : P[pSchedule]? = some (selectorLowSparseScheduleBody pLayer))
    (hLayer : P[pLayer]? = some (selectorLowSparseLayerBody pExtend))
    (hExtend : P[pExtend]? = some selectorLowSparseExtendBody)
    (hDepth : d+4 < lim.depth) (hSmall : (5 : ℤ) ≤ lim.word)
    (hDim : ((k+k : ℕ) : ℤ) ≤ lim.word) (hDescriptors : descriptors+3*(k+k) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hBase : base+(4^k*3^k)*(2^M*stride) ≤ lim.space) (hDegree : degree < stride) :
    let dim := k+k
    let row := fun i => if hi : i < dim then selectorLowOuterRow inside cap group slot
      (order ⟨i,hi⟩) else (.insideNormal,false,false)
    let kind := fun i => (row i).1
    let a := fun i => (row i).2.1
    let b := fun i => (row i).2.2
    let protect := fun z => keep z ∨ ¬ Outside ranks (4*dim) z ∨
      ¬ Outside localWeights (4*dim) z ∨ ¬ Outside descriptors (3*dim) z
    let deltaPtr := fun i => ranks+4*i
    let factorPtr := fun i => localWeights+4*i
    let words := selectorLowOuterScheduleWords order inside cap group slot
    let rare := fun i : Fin M => decide ((if right then Sum.inr i else Sum.inl i) ∈ channel)
    let factor := (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
      (fun i => (if right then Sum.inl i else Sum.inr i) ∉ channel)).card
    let w := fun i j => (words i)[j]?.getD 0
    let choices := fun i => selectorLowLocalSupportCount (w i) (words i).length
    let count := selectorLowProductCount choices
    let digit := fun i q => if h : q < choices i then
      ((selectorLowLocalSupportEquiv (w i) (words i).length).symm ⟨q,h⟩).val.val else 0
    let place := fun i => if hi : i < dim then selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride) else 0
    let delta := fun i q => if hi : i < dim then digit i q *
      (selectorLowOuterWordPlace (order ⟨i,hi⟩)*(2^M*stride)) else 0
    let localFactor := fun i q => w i (digit i q)
    let seed := (selectorLowPrivateChannelRank rare).val*stride+degree
    let scale := (∏ i ∈ slot.val, if group.1 i then -1 else 1)*factor
    let indices := selectorLowProductIndices choices delta seed
    let weights := selectorLowProductWeights choices localFactor scale
    let terms := selectorLowProductCount choices dim
    let job := selectorLowOuterScheduleJob order inside cap group slot
    let offset := fun outer => selectorLowRootWindowOffset stride (selectorLowOuterWordRank outer).val rare degree
    let rank := fun j => if h : j < terms then offset ((lowWindowSplit inside).symm (job ⟨j,h⟩)) else 0
    let weight := fun j => if h : j < terms then
      selectorLowRootWindowWeight inside cap group slot (job ⟨j,h⟩)*factor else 0
    ((selectorLowPrivateBuffers rankA rankB dim).1+terms ≤ lim.space) →
    ((selectorLowPrivateBuffers weightA weightB dim).1+terms ≤ lim.space) →
    (∀ outer, (lowRunChannelRoot right raw channel outer).coeff degree = factor * μ (base+offset outer)) →
    (∀ outer, keep (base+offset outer)) →
    (∀ j < terms, |weight j| ≤ lim.word ∧ |μ (base+rank j)| ≤ lim.word) →
    ((∑ j ∈ Finset.range terms, |weight j*μ (base+rank j)|) ≤ lim.word) →
    (∀ i ≤ dim, (count i : ℤ) ≤ lim.word) →
    (∀ i < dim, (choices i : ℤ) ≤ lim.word) →
    input+5*dim ≤ lim.space → scratch+4 ≤ lim.space →
    ranks+4*dim ≤ lim.space → localWeights+4*dim ≤ lim.space →
    Apart ranks (4*dim) localWeights (4*dim) →
    Apart scratch 4 ranks (4*dim) → Apart scratch 4 localWeights (4*dim) →
    Apart scratch 4 descriptors (3*dim) →
    Apart descriptors (3*dim) ranks (4*dim) →
    Apart descriptors (3*dim) localWeights (4*dim) →
    (∀ i < dim, ∀ j < 5, μ (input+5*i+j) =
      selectorLowSupportRowField (kind i) (a i) (b i) (place i) j) →
    (∀ i < dim, ∀ j < 5, keep (input+5*i+j)) →
    (∀ z, keep z → Outside ranks (4*dim) z ∧ Outside localWeights (4*dim) z ∧
      Outside descriptors (3*dim) z) →
    (∀ z, keep z → Outside scratch 4 z) →
    (∀ i < dim, (((selectorLowLocalRowWords (kind i) (a i) (b i)).length*place i : ℕ) : ℤ)
      ≤ lim.word) →
    rankA < lim.space → weightA < lim.space → rankA ≠ weightA →
    (seed : ℤ) ≤ lim.word → |scale| ≤ lim.word →
    (∀ z, protect z → z ≠ rankA ∧ z ≠ weightA) →
    (∀ i ≤ dim,
      (selectorLowPrivateBuffers rankA rankB i).1+count i ≤ lim.space ∧
      (selectorLowPrivateBuffers weightA weightB i).1+count i ≤ lim.space) →
    (∀ i ≤ dim, Apart (selectorLowPrivateBuffers rankA rankB i).1 (count i)
        (selectorLowPrivateBuffers weightA weightB i).1 (count i)) →
    (∀ i < dim, ∀ j < count i,
      let r := selectorLowPrivateBuffers rankA rankB i
      let w := selectorLowPrivateBuffers weightA weightB i
      (Outside r.2 (count (i+1)) (r.1+j) ∧ Outside w.2 (count (i+1)) (r.1+j)) ∧
      (Outside r.2 (count (i+1)) (w.1+j) ∧ Outside w.2 (count (i+1)) (w.1+j))) →
    (∀ i < dim, ∀ z, protect z →
      Outside (selectorLowPrivateBuffers rankA rankB i).2 (count (i+1)) z ∧
        Outside (selectorLowPrivateBuffers weightA weightB i).2 (count (i+1)) z) →
    (∀ i < dim, deltaPtr i+choices i ≤ lim.space ∧ factorPtr i+choices i ≤ lim.space) →
    (∀ i < dim, ∀ a < choices i, ∀ j < count i,
      (indices i j : ℤ)+delta i a ≤ lim.word ∧ |weights i j*localFactor i a| ≤ lim.word) →
    let scheduleTime := (∑ i ∈ Finset.range dim, (choices i*(80*count i+75)+110))+10
    Meets lim P pMain d [dim,input,scratch,ranks,localWeights,descriptors,rankA,weightA,
      rankB,weightB,seed,(selectorLowPrivateBuffers weightA weightB dim).1,base,scale] μ
      (selectorLowCountedSupportGatherTime dim (640*dim+20)
        (scheduleTime+selectorLowWeightedGatherTime terms+35))
      (fun ret out => ret = (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree ∧
        ∀ z, keep z → out z = μ z) := by
  intro dim row kind a b protect deltaPtr factorPtr words rare factor w choices count digit place delta
    localFactor seed scale indices weights terms job offset rank weight
    hRank hWeight hPacked hRootKeep hWord hSum hCount hChoices
    hInput hScratch hR hW hSep hSR hSW hSD hDR hDW
    hFields hFieldKeep hProtected hKeepScratch hStride
    hSeedRank hSeedWeight hSeedSep hSeedWord hScale hSeedProtect
    hBuffers hOutSep hInSep hKeepSep hLocal hValues scheduleTime
  have hRecordRun := selectorLowSupportWindowRecords_meets
    (d := d+1) (μ := μ) kind a b place pBuild pRow keep
    hRecordsBody hDispatch hRecord hBuild hRow hCompact (by omega) hSpace hSmall hInput
    hScratch hR hW hDescriptors hSep hSR hSW hSD hDR hDW hFields hFieldKeep
    hProtected hKeepScratch hStride
  have hEq : selectorLowProductCount (fun i => let ws := selectorLowLocalRowWords (kind i) (a i) (b i)
        selectorLowLocalSupportCount (fun j => ws[j]?.getD 0) ws.length) dim = terms := by
    change _ = selectorLowProductCount choices dim
    rw [selectorLowProductCount_eq,selectorLowProductCount_eq]
    apply Finset.prod_congr rfl
    intro i hi
    have hilt : i < dim := Finset.mem_range.mp hi
    simp [words,w,choices,selectorLowOuterScheduleWords,row,kind,a,b,hilt,dim] at *
  let result := (lowWindowStoredVector cap group.1
        (lowWindowForward (fun i => lowWindowMixedBasis i.val)
          (lowWindowRestrictedRaw inside
            (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside group) i.val)
            (lowRunChannelRoot right raw channel))) slot).coeff degree
  have hMainSpec := selectorLowCountedSupportGather_meets (rankB := rankB) (weightB := weightB)
    (liveWeight := (selectorLowPrivateBuffers weightA weightB dim).1) (base := base)
    (gatherTime := scheduleTime+selectorLowWeightedGatherTime terms+35)
    kind a b place keep result hMain hCountBody hSeedBody
    (by omega) hSeedRank hSeedWeight hSeedSep hSeedWord hScale (by omega) hSpace hDescriptors
    (fun z hz => hSeedProtect z (Or.inl hz)) hRecordRun
  dsimp only at hMainSpec
  rw [hEq] at hMainSpec
  refine hMainSpec (hCount dim le_rfl) ?_
  intro mid seeded hRows hKeep hRankSeed hWeightSeed hSeedFrame
  have hExt (z : ℕ) (hz : keep z) : seeded z = μ z :=
    let h := hSeedProtect z (Or.inl hz)
    (hSeedFrame z h.1 h.2).trans (hKeep z hz)
  have hLive : ∀ j < terms, keep (base+rank j) := by
    intro j hj
    simpa only [rank,dif_pos hj] using
      hRootKeep ((lowWindowSplit inside).symm (job ⟨j,hj⟩))
  have hRows' (i : Fin dim) :
      let r := selectorLowOuterRow inside cap group slot (order i)
      selectorLowSupportRecordLoaded r.1 r.2.1 r.2.2 (place i.val)
        (deltaPtr i.val) (factorPtr i.val) (descriptors+3*i.val) seeded := by
    have hi := i.isLt
    have hLoaded := hRows i.val hi
    have h := SelectorLowSupportRecordLoaded.preserve_seed hLoaded hSeedFrame
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inl (by unfold Outside; omega))))
      (fun j hj => hSeedProtect _ (Or.inr (Or.inr (Or.inl (by unfold Outside; omega)))))
    simpa only [kind,a,b,row,dif_pos hi,deltaPtr,factorPtr] using h
  have hChoiceSmall (i : ℕ) (hi : i < dim) : choices i ≤ 4 := by
    have hi' : i < k+k := hi
    exact (selectorLowLocalSupportCount_le (w i) (words i).length).trans (by
      simpa only [words,selectorLowOuterScheduleWords,dif_pos hi'] using
        selectorLowLocalRowWords_length_le
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.1
          (selectorLowOuterRow inside cap group slot (order ⟨i,hi⟩)).2.2)
  have hD (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < 3) :
      protect (descriptors+3*i+j) := Or.inr (Or.inr (Or.inr (by unfold Outside; omega)))
  have hL (i : ℕ) (hi : i < dim) (j : ℕ) (hj : j < choices i) :
      protect (deltaPtr i+j) ∧ protect (factorPtr i+j) := by
    have hSmall := hChoiceSmall i hi
    exact ⟨Or.inr (Or.inl (by unfold Outside; dsimp [deltaPtr]; omega)),
      Or.inr (Or.inr (Or.inl (by unfold Outside; dsimp [factorPtr]; omega)))⟩
  have hPacked' (outer : LowRunOuterLetters k) :
      (lowRunChannelRoot right raw channel outer).coeff degree =
        factor * seeded (base+offset outer) := by rw [hExt _ (hRootKeep outer)]; exact hPacked outer
  have hWord' (j : ℕ) (hj : j < terms) :
      |weight j| ≤ lim.word ∧ |seeded (base+rank j)| ≤ lim.word := by
    rw [hExt _ (hLive j hj)]
    exact hWord j hj
  have hSum' : (∑ j ∈ Finset.range terms, |weight j*seeded (base+rank j)|) ≤ lim.word := by
    convert hSum using 1
    exact Finset.sum_congr rfl (fun j hj => by rw [hExt _ (hLive j (Finset.mem_range.mp hj))])
  refine (selectorLowCanonicalRecordsGather_meets (d := d+1) (μ := seeded)
    protect right inside cap degree group slot order channel raw deltaPtr factorPtr he hGather
    hSchedule hLayer hExtend (by omega) (by omega) hDim hDescriptors hSpace hBase hDegree
    hRank hWeight hPacked' (fun j hj => Or.inl (hLive j hj)) hWord' hSum'
    hCount hChoices hRows' hD hRankSeed hWeightSeed hBuffers hOutSep hInSep hKeepSep
    hLocal hL hValues).mono le_rfl ?_
  intro ret out h
  exact ⟨h.1,fun z hz => h.2 z (Or.inl hz)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert a group's serialized anchor and slot into the mixed-radix sparse
coordinate records. ABI `[src,flags,dst,k,scale]`. -/
def selectorLowCoordinateFlagsScheduleBody (pFlags pSchedule : ℕ) : Stmt :=
  .call pFlags [v 0,v 1,k 2 *' v 3] 5 ;;
  .call pSchedule [v 1,v 2,v 3,v 3,v 4] 0

def selectorLowCoordinateFlagsScheduleTime (k : ℕ) : ℕ :=
  selectorLowCoordinateFlagsTime (k+k)+selectorLowCoordinateScheduleTime k k+40


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch











/-- The four row encodings expose only the support sizes used by the
read ledger. Normal inside rows always have a singleton support. -/
theorem selectorLowLocalRowSupport_eq (kind : SelectorLowLocalRow) (a b : Bool) :
    let words := selectorLowLocalRowWords kind a b
    selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length =
      match kind with
      | .insideNormal => 1
      | .insideOpposite => if a then 2 else 1
      | .outsideNormal => if b then 1 else 2
      | .outsideOpposite => if a then 3 else 2 := by
  cases kind <;> cases a <;> cases b <;> decide


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

/-- Materialize canonical support fields and evaluate the counted gather.
The serialized job has no term-count argument. -/
def selectorLowSerializedCountedGatherBody (pCoordinate pMain : ℕ) : Stmt :=
  .call pCoordinate [v 0,v 1,v 2,v 3,v 16] 18 ;;
  .call pMain [v 3 +' v 4,v 2,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 17] 0

def selectorLowSerializedCountedGatherTime (k gatherTime : ℕ) : ℕ :=
  selectorLowCoordinateFlagsScheduleTime k+gatherTime+65



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The 19 serialized fields for one computed-seed, counted gather job.
The last four fields identify the channel and coefficient degree. -/
def selectorLowSharedDerivedSeedJobArgs
    (src flags fields k scratch ranks localWeights descriptors rankA weightA rankB weightB
      liveWeight base volume channelRank stride degree : ℕ) (channelFactor : ℤ) : List ℤ :=
  [src,flags,fields,k,scratch,ranks,localWeights,descriptors,rankA,weightA,rankB,weightB,
    liveWeight,base,volume,channelRank,stride,degree,channelFactor]

@[simp] theorem selectorLowSharedDerivedSeedJobArgs_length
    (src flags fields k scratch ranks localWeights descriptors rankA weightA rankB weightB
      liveWeight base volume channelRank stride degree : ℕ) (channelFactor : ℤ) :
    (selectorLowSharedDerivedSeedJobArgs src flags fields k scratch ranks localWeights descriptors
      rankA weightA rankB weightB liveWeight base volume channelRank stride degree channelFactor).length = 19 :=
  rfl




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

open Light Polynomial

/-- The common fixed procedure table used by every job of the shared-root
coefficient sweep. Only serialized operands vary from one job to another. -/
structure SelectorLowCanonicalJobCode (P : Program) where
  derived : ℕ
  rankSeed : ℕ
  weightSeed : ℕ
  top : ℕ
  flags : ℕ
  flagLocal : ℕ
  coordinate : ℕ
  fields : ℕ
  opposite : ℕ
  normal : ℕ
  coordinateRow : ℕ
  main : ℕ
  count : ℕ
  seed : ℕ
  records : ℕ
  dispatch : ℕ
  inNormal : ℕ
  inOpposite : ℕ
  outNormal : ℕ
  outOpposite : ℕ
  build : SelectorLowLocalRow → ℕ
  row : SelectorLowLocalRow → ℕ
  compact : ℕ
  sparse : ℕ
  gather : ℕ
  schedule : ℕ
  layer : ℕ
  extend : ℕ
  hDerived : P[derived]? = some (selectorLowDerivedSeedGatherBody rankSeed weightSeed top)
  hRankSeed : P[rankSeed]? = some selectorLowRankSeedBody
  hWeightSeed : P[weightSeed]? = some selectorLowWeightSeedBody
  hTop : P[top]? = some (selectorLowSerializedCountedGatherBody coordinate main)
  hFlags : P[flags]? = some (selectorLowCoordinateFlagsBody flagLocal)
  hFlagLocal : P[flagLocal]? = some selectorLowCoordinateFlagsLocalBody
  hCoordinate : P[coordinate]? = some (selectorLowCoordinateFlagsScheduleBody flags fields)
  hFields : P[fields]? = some (selectorLowCoordinateScaledScheduleBody opposite normal)
  hOpposite : P[opposite]? = some (selectorLowCoordinateAxisBody coordinateRow true)
  hNormal : P[normal]? = some (selectorLowCoordinateAxisBody coordinateRow false)
  hCoordinateRow : P[coordinateRow]? = some selectorLowCoordinateFieldsBody
  hMain : P[main]? = some (selectorLowCountedSupportGatherBody records count seed sparse)
  hCount : P[count]? = some selectorLowSupportCountBody
  hSeed : P[seed]? = some selectorLowScheduleSeedBody
  hRecords : P[records]? = some (selectorLowSupportWindowBody dispatch)
  hDispatch : P[dispatch]? = some (selectorLowSupportDispatchBody inNormal inOpposite outNormal outOpposite)
  hRecord : ∀ t, P[(match t with
    | .insideNormal => inNormal | .insideOpposite => inOpposite
    | .outsideNormal => outNormal | .outsideOpposite => outOpposite)]? =
      some (selectorLowLocalSupportRecordBody (build t))
  hBuild : ∀ t, P[build t]? = some (selectorLowLocalSupportBuildBody (row t) compact)
  hRow : ∀ t, P[row t]? = some (selectorLowLocalRowBody t)
  hCompact : P[compact]? = some selectorLowLocalSupportBody
  hSparse : P[sparse]? = some (selectorLowSparseGatherBody schedule gather)
  hGather : P[gather]? = some selectorLowWeightedGatherBody
  hSchedule : P[schedule]? = some (selectorLowSparseScheduleBody layer)
  hLayer : P[layer]? = some (selectorLowSparseLayerBody extend)
  hExtend : P[extend]? = some selectorLowSparseExtendBody

/-- Per-job mathematical data and the source of its serialized coordinates.
The scratch workspace and procedure table are shared by all requests. -/
structure SelectorLowCanonicalJobSpec (M k : ℕ) where
  src : ℕ
  degree : ℕ
  inside : Fin k ⊕ Fin k → Prop
  insideDecidable : DecidablePred inside
  cap : ℕ
  group : LowWindowMixedGroup inside
  slot : LowWindowCoordinate {i // inside i} cap
  channel : Finset (LowRunSite M)

instance {M k : ℕ} (q : SelectorLowCanonicalJobSpec M k) : DecidablePred q.inside :=
  q.insideDecidable

namespace SelectorLowCanonicalJobSpec

variable {M k : ℕ} (q : SelectorLowCanonicalJobSpec M k)

def order : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm

def choices (i : ℕ) : ℕ :=
  let words := selectorLowOuterScheduleWords order q.inside q.cap q.group q.slot i
  selectorLowLocalSupportCount (fun j => words[j]?.getD 0) words.length

def terms : ℕ := selectorLowProductCount q.choices (k+k)

def time : ℕ :=
  let dim := k+k
  let scheduleTime := (∑ i ∈ Finset.range dim,
    (q.choices i*(80*selectorLowProductCount q.choices i+75)+110))+10
  let gatherTime := selectorLowSerializedCountedGatherTime k
    (selectorLowCountedSupportGatherTime dim (640*dim+20)
      (scheduleTime+selectorLowWeightedGatherTime q.terms+35))
  90*dim+gatherTime+100

def normalRare (right : Bool) (i : Fin M) : Bool :=
  decide ((if right then Sum.inr i else Sum.inl i) ∈ q.channel)

def channelFactor (right : Bool) : ℤ :=
  (2 : ℤ)^((Finset.univ : Finset (Fin M)).filter
    (fun i => (if right then Sum.inl i else Sum.inr i) ∉ q.channel)).card

noncomputable def outer (i : Fin q.terms) : LowRunOuterLetters k :=
  (lowWindowSplit q.inside).symm (selectorLowOuterScheduleJob order q.inside q.cap q.group q.slot i)

noncomputable def weight (i : Fin q.terms) : ℤ :=
  selectorLowRootWindowWeight q.inside q.cap q.group q.slot
    (selectorLowOuterScheduleJob order q.inside q.cap q.group q.slot i)

noncomputable def value (right : Bool) (raw : AlignedRawHalf M k → ℤ) : ℤ :=
  (lowWindowStoredVector q.cap q.group.1
    (lowWindowForward (fun i => lowWindowMixedBasis i.val)
      (lowWindowRestrictedRaw q.inside
        (fun i => lowWindowMixedWeight (lowWindowMixedGroupAnchor q.inside q.group) i.val)
        (lowRunChannelRoot right raw q.channel))) q.slot).coeff q.degree

def Offset (right : Bool) (stride : ℕ) (word : LowRunOuterLetters k) : ℕ :=
  selectorLowRootWindowOffset stride (selectorLowOuterWordRank word).val (q.normalRare right) q.degree

/-- This word bound is expressed entirely in terms of the intended
channel-root coefficients, before any sweep has written memory. -/
def SumFits (lim : Limits) (right : Bool) (raw : AlignedRawHalf M k → ℤ) : Prop :=
  (∑ i : Fin q.terms, |q.weight i *
    (lowRunChannelRoot right raw q.channel (q.outer i)).coeff q.degree|) ≤ lim.word







end SelectorLowCanonicalJobSpec

/-- Shared scratch geometry. The protected predicate may include the
root table, the entire result interval, and caller-owned metadata. -/
structure SelectorLowCanonicalJobArena (lim : Limits) (k : ℕ) (keep : ℕ → Prop) where
  arena : ℕ
  capacity : ℕ
  flags : ℕ
  input : ℕ
  scratch : ℕ
  ranks : ℕ
  localWeights : ℕ
  descriptors : ℕ
  flagsFit : flags+4*(k+k) ≤ lim.space
  inputFit : input+5*(k+k) ≤ lim.space
  scratchFit : scratch+4 ≤ lim.space
  ranksFit : ranks+4*(k+k) ≤ lim.space
  weightsFit : localWeights+4*(k+k) ≤ lim.space
  descriptorsFit : descriptors+3*(k+k) ≤ lim.space
  arenaFit : arena+4*capacity ≤ lim.space
  flagsInput : Apart flags (4*(k+k)) input (5*(k+k))
  ranksWeights : Apart ranks (4*(k+k)) localWeights (4*(k+k))
  scratchRanks : Apart scratch 4 ranks (4*(k+k))
  scratchWeights : Apart scratch 4 localWeights (4*(k+k))
  scratchDescriptors : Apart scratch 4 descriptors (3*(k+k))
  descriptorsRanks : Apart descriptors (3*(k+k)) ranks (4*(k+k))
  descriptorsWeights : Apart descriptors (3*(k+k)) localWeights (4*(k+k))
  keepFlags : ∀ z, keep z → Outside flags (4*(k+k)) z
  keepInput : ∀ z, keep z → Outside input (5*(k+k)) z
  keepSupport : ∀ z, keep z ∨ ¬ Outside input (5*(k+k)) z →
    Outside ranks (4*(k+k)) z ∧ Outside localWeights (4*(k+k)) z ∧
      Outside descriptors (3*(k+k)) z
  keepScratch : ∀ z, keep z ∨ ¬ Outside input (5*(k+k)) z → Outside scratch 4 z
  keepArena : ∀ z, (keep z ∨ ¬ Outside input (5*(k+k)) z) ∨
    ¬ Outside ranks (4*(k+k)) z ∨ ¬ Outside localWeights (4*(k+k)) z ∨
    ¬ Outside descriptors (3*(k+k)) z → Outside arena (4*capacity) z

namespace SelectorLowCanonicalJobArena

variable {lim : Limits} {M k : ℕ} {keep : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep)

def args (q : SelectorLowCanonicalJobSpec M k) (right : Bool) (base stride : ℕ) : List ℤ :=
  selectorLowSharedDerivedSeedJobArgs q.src A.flags A.input k A.scratch A.ranks A.localWeights
    A.descriptors A.arena (A.arena+A.capacity) (A.arena+2*A.capacity) (A.arena+3*A.capacity)
    (selectorLowPrivateBuffers (A.arena+A.capacity) (A.arena+3*A.capacity) (k+k)).1
    base (2^M*stride) (selectorLowPrivateChannelRank (q.normalRare right)).val stride q.degree
    (q.channelFactor right)

end SelectorLowCanonicalJobArena


/-- Jobs preserve the packed root interval and every coefficient slot.
The batch's outer store writes the current coefficient after the job returns. -/
def selectorLowCanonicalBatchKeep (keep : ℕ → Prop) (base rootSpan dst count : ℕ)
    (z : ℕ) : Prop :=
  keep z ∨ (base ≤ z ∧ z < base+rootSpan) ∨ (dst ≤ z ∧ z < dst+count)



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


/-- Binary keys use the ordinary Horner order, with the first field as the
most significant bit. -/
def selectorLowPackedCoordinateLane (bit : ℕ → Bool) (n : ℕ) : ℕ :=
  selectorKeyRank (fun _ => 2) (fun i => if bit i then 1 else 0) n



/-- Emit one binary digit and return the unconsumed low bits. -/
def selectorLowPackedCoordinateBitBody : Stmt :=
  .ite (v 0 <' v 1)
    (.store (v 2) (k 0))
    (.store (v 2) (k 1) ;; .set 0 (v 0 -' v 1))


/-- Read the most significant remaining bit at each iteration and write
one strided output column. ABI `[packed,dim,powers,dstColumn]`. -/
def selectorLowPackedCoordinateLaneBody (pBit : ℕ) : Stmt :=
  .for 4 (v 1) (.call pBit
    [v 0,M (v 2 +' (v 1 -' (v 4 +' k 1))),v 3 +' k 4 *' v 4] 0)

def selectorLowPackedCoordinateLaneTime (dim : ℕ) : ℕ := 75*dim+15


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Decode four packed coordinate lanes into interleaved window-source
rows. ABI `[insideKey,slotKey,anchorAKey,anchorBKey,dim,powers,dst]`. -/
def selectorLowPackedCoordinateRowsBody (pLane : ℕ) : Stmt :=
  .call pLane [v 0,v 4,v 5,v 6] 7 ;;
  .call pLane [v 1,v 4,v 5,v 6 +' k 1] 7 ;;
  .call pLane [v 2,v 4,v 5,v 6 +' k 2] 7 ;;
  .call pLane [v 3,v 4,v 5,v 6 +' k 3] 0

def selectorLowPackedCoordinateRowsTime (dim : ℕ) : ℕ :=
  4*selectorLowPackedCoordinateLaneTime dim+65


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The existing finite group and slot determine four packed binary keys.
These are group-level inputs, each with one bit per coordinate. -/
def selectorLowPackedWindowSourceFields {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) (j : ℕ) : Bool × Bool × Bool × Bool :=
  if hj : j<k+k then
    selectorLowCoordinateWindowSource inside cap group slot (finSumFinEquiv.symm ⟨j,hj⟩)
  else (false,false,false,false)

def selectorLowPackedWindowSourceKeys {k : ℕ} (inside : Fin k ⊕ Fin k → Prop)
    [DecidablePred inside] (cap : ℕ) (group : LowWindowMixedGroup inside)
    (slot : LowWindowCoordinate {i // inside i} cap) : List ℤ :=
  let f := selectorLowPackedWindowSourceFields inside cap group slot
  [((selectorLowPackedCoordinateLane (fun j => (f j).1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.2.1) (k+k) : ℕ) : ℤ),
   ((selectorLowPackedCoordinateLane (fun j => (f j).2.2.2) (k+k) : ℕ) : ℤ)]


/-- The power table scratch is generated locally. The packed keys, dimension,
power-table scratch, and destination are the seven caller words. -/
def selectorLowPackedWindowSourceBody (pPower pRows : ℕ) : Stmt :=
  .call pPower [v 5,v 4,k 2] 7 ;;
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0

def selectorLowPackedWindowSourceTime (dim : ℕ) : ℕ :=
  powTableTime dim+selectorLowPackedCoordinateRowsTime dim+45


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Prepare a packed-coordinate job and call the existing coefficient
entry with its original ABI. The header words before `context` contain the
powers scratch pointer and the parallel four-column key-table pointer. -/
def selectorLowSharedPackedSourceJobBody (pSource pJob : ℕ) : Stmt :=
  .set 3 (v 0 +' k 19 *' v 1) ;;
  .set 4 (M (v 0 -' k 2)) ;;
  .set 5 (M (v 0 -' k 1) +' k 4 *' v 1) ;;
  .set 6 (M (v 3 +' k 3)) ;;
  .call pSource [M (v 5),M (v 5 +' k 1),M (v 5 +' k 2),M (v 5 +' k 3),
    k 2 *' v 6,v 4,M (v 3)] 7 ;;
  .call pJob [v 0,v 1,v 2] 0

def selectorLowSharedPackedSourceJobTime (k jobTime : ℕ) : ℕ :=
  selectorLowPackedWindowSourceTime (k+k)+jobTime+130







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Polynomial

namespace SelectorLowCanonicalJobArena

/-- The same allocation serves a job whose particular output cell is no
longer in its protected predicate. The physical argument row is unchanged. -/
def restrictKeep {lim : Limits} {k : ℕ} {keep smaller : ℕ → Prop}
    (A : SelectorLowCanonicalJobArena lim k keep) (h : ∀ z, smaller z → keep z) :
    SelectorLowCanonicalJobArena lim k smaller where
  arena := A.arena
  capacity := A.capacity
  flags := A.flags
  input := A.input
  scratch := A.scratch
  ranks := A.ranks
  localWeights := A.localWeights
  descriptors := A.descriptors
  flagsFit := A.flagsFit
  inputFit := A.inputFit
  scratchFit := A.scratchFit
  ranksFit := A.ranksFit
  weightsFit := A.weightsFit
  descriptorsFit := A.descriptorsFit
  arenaFit := A.arenaFit
  flagsInput := A.flagsInput
  ranksWeights := A.ranksWeights
  scratchRanks := A.scratchRanks
  scratchWeights := A.scratchWeights
  scratchDescriptors := A.scratchDescriptors
  descriptorsRanks := A.descriptorsRanks
  descriptorsWeights := A.descriptorsWeights
  keepFlags := fun z hz => A.keepFlags z (h z hz)
  keepInput := fun z hz => A.keepInput z (h z hz)
  keepSupport := fun z hz => A.keepSupport z (hz.imp_left (h z))
  keepScratch := fun z hz => A.keepScratch z (hz.imp_left (h z))
  keepArena := fun z hz => A.keepArena z (hz.imp_left (fun hp => hp.imp_left (h z)))

end SelectorLowCanonicalJobArena



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The routed private-bin procedures executed once before the canonical
coefficient jobs. -/
structure SelectorLowPackedRootCode (P : Program) where
  bins : ℕ
  block : ℕ
  routed : ℕ
  route : ℕ
  layer : ℕ
  channel : ℕ
  input : ℕ
  fill : ℕ
  scatter : ℕ
  hBins : P[bins]? = some (selectorLowOuterBlocksBody block)
  hBlock : P[block]? = some (selectorLowOuterBlockBody routed)
  hRouted : P[routed]? = some (selectorLowPrivateRoutedChannelBody route channel)
  hRoute : P[route]? = some (selectorLowPrivateRouteDriverBody layer)
  hLayer : P[layer]? = some selectorLowPrivateRouteLayerBody
  hChannel : P[channel]? = some (selectorLowPrivateChannelBody input fill scatter)
  hFill : P[fill]? = some oracleOneFillBody
  hScatter : P[scatter]? = some selectorLowPrivateScatterBody

/-- Input and workspace state of the packed-root producer. All output
root cells are produced by the sweep. -/
structure SelectorLowPackedRootLayout (lim : Limits) (M k context base stride : ℕ)
    (keep : ℕ → Prop) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3) where
  rsrc : ℕ
  rdst : ℕ
  src : ℕ
  dst : ℕ
  powers : ℕ
  fr : ℕ
  descriptors : ℕ → ℕ
  fuel : ℕ → ℕ
  z : ℕ → ℕ → ℤ
  hZ : ∀ a < 4^k*3^k, ∀ j : Fin (3^M), z a j.val =
    lowWindowForward (fun _ => selectorLowPrivateBasis)
      (fun normal => raw (lowRunJoinOuter (normal,opposite) (selectorLowSharedOuterWordAt k a)))
      (selectorLowPrivateLabelsAt M j)
  hRows : context+11*(4^k*3^k) ≤ lim.space
  hStride : M < stride
  hRSrc : rsrc+3^M ≤ lim.space
  hRDst : rdst+3^M ≤ lim.space
  hRSep : Apart rsrc (3^M) rdst (3^M)
  hSrc : src+4^M ≤ lim.space
  hDst : dst+4^M ≤ lim.space
  hPow : powers+M ≤ lim.space
  hDesc : ∀ a < (4^k*3^k), descriptors a ≤ lim.space
  hST : Apart src (4^M) base ((4^k*3^k)*(2^M*stride))
  hDT : Apart dst (4^M) base ((4^k*3^k)*(2^M*stride))
  hRT : Apart (selectorLowPrivateBuffers rsrc rdst M).1 (3^M)
    base ((4^k*3^k)*(2^M*stride))
  hKeepRows : ∀ a < (4^k*3^k), ∀ i < 11, keep (context+11*a+i)
  hFrame : ∀ i, (keep i ∨ base ≤ i ∧ i < base+(4^k*3^k)*(2^M*stride)) →
    i < fr ∧ Outside src (4^M) i ∧ Outside dst (4^M) i ∧ Outside powers M i ∧
      Outside rsrc (3^M) i ∧ Outside rdst (3^M) i
  hKeepOutput : ∀ i, keep i → Outside base ((4^k*3^k)*(2^M*stride)) i
  rawBound : ℕ
  hRaw : ∀ word, |raw word| ≤ (rawBound : ℤ)
  hWordBudget : ((3^M*(3^M*rawBound) : ℕ) : ℤ) ≤ lim.word

/-- The packed sweep additionally consumes authenticated context and
private input data in the current memory. -/
structure SelectorLowPackedRootReady (lim : Limits) {P : Program}
    (C : SelectorLowPackedRootCode P) (d M k context base stride : ℕ) (μ : ℕ → ℤ)
    (keep : ℕ → Prop) (raw : AlignedRawHalf M k → ℤ) (opposite : Fin M → Fin 3)
    extends SelectorLowPackedRootLayout lim M k context base stride keep raw opposite where
  hArgs : ∀ a < (4^k*3^k),
    selectorLowOuterBlockArgs μ context a (base+a*(2^M*stride)) =
      ([rsrc,rdst,M,stride,descriptors a,src,dst,powers,((4^M : ℕ) : ℤ),
        ((base+a*(2^M*stride) : ℕ) : ℤ),((2^M*stride : ℕ) : ℤ),((3^M : ℕ) : ℤ)] : List ℤ)
  hInput : ∀ a < (4^k*3^k), ∀ mid,
    (∀ i, keep i → mid i = μ i) →
    Meets lim P C.input (d+4) [descriptors a,src,dst,powers,M,((4^M : ℕ) : ℤ)] mid
      (selectorLowPrivateInputTime M (fuel a))
      (fun ret out => ret = ((selectorLowPrivateBuffers src dst M).1 : ℤ) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers src dst M).1+j) = z a j) ∧
        (∀ j < 3^M, out ((selectorLowPrivateBuffers rsrc rdst M).1+j) =
          mid ((selectorLowPrivateBuffers rsrc rdst M).1+j)) ∧
        ∀ i < fr, Outside src (4^M) i → Outside dst (4^M) i →
          Outside powers M i → out i = mid i)

def SelectorLowPackedRootLayout.time {lim : Limits} {M k context base stride : ℕ}
    {keep : ℕ → Prop} {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (L : SelectorLowPackedRootLayout lim M k context base stride keep raw opposite) : ℕ :=
  (∑ a ∈ Finset.range (4^k*3^k), (selectorLowPrivateRouteDriverTime M+
    selectorLowPrivateChannelTime M (L.fuel a) (2^M*stride)+55+155))+5




namespace SelectorLowPackedRootReady

variable {lim : Limits} {P : Program} {C : SelectorLowPackedRootCode P}
    {d M k context base stride : ℕ} {μ : ℕ → ℤ} {keep : ℕ → Prop}
    {raw : AlignedRawHalf M k → ℤ} {opposite : Fin M → Fin 3}
    (R : SelectorLowPackedRootReady lim C d M k context base stride μ keep raw opposite)


end SelectorLowPackedRootReady


/-- Generate the root sweep's argument rows before running the fixed
coefficient batch. The batch receives the same seven arguments as before. -/
def selectorLowContextCanonicalBatchBody (pContext pBatch : ℕ) : Stmt :=
  .call pContext [v 0,v 2,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 3,v 17] 18 ;;
  .call pBatch [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 0


/-- The newly written context must be protected during the batch,
along with the caller's existing data. -/
def selectorLowGeneratedContextKeep (keep : ℕ → Prop) (context outerCount : ℕ) (z : ℕ) : Prop :=
  keep z ∨ ¬ Outside context (11*outerCount) z



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Classical APSP.PriceCertificate

/-- A private input block varies the normal locator along its base-four
axis and uses one opposite locator for the entire block. -/
def selectorLowOperandRowBody (pRecord : ℕ) : Stmt :=
  .for 9 (v 1)
    (.call pRecord [v 3 +' k 7 *' v 9,M (v 2 +' v 9),v 0,v 4,v 5,v 6,v 7,v 8] 10) ;;
  .set 0 (k 0)



/-- Sweep the opposite locator list and its matching rows of normal locator pointers. -/
def selectorLowOperandDescriptorsBody (pRow : ℕ) : Stmt :=
  .for 10 (v 0)
    (.call pRow [M (v 2 +' v 10),v 1,v 3 +' v 10 *' v 1,v 4 +' v 10 *' (k 7 *' v 1),v 5,v 6,v 7,v 8,v 9] 11) ;;
  .set 0 (k 0)



/-- Materialize the weighted records and immediately consume them through
the outer-bin builder. The descriptor stride is seven words per raw cell. -/
def selectorLowDescriptorBuildBody (pDescriptors pBuild : ℕ) : Stmt :=
  .call pDescriptors [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 21 ;;
  .call pBuild [v 10,v 11,v 0,v 12,v 13,v 14,v 15,v 4,k 7 *' v 1,
    v 16,v 17,v 18,v 1,v 19,v 20] 0





/-- The physical read for a base-four cell evaluates the aligned operand
at the matching private word, with the block's outer letters held fixed. -/
noncomputable def selectorLowRawBlock {M k : ℕ} (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) (i : ℕ) : ℤ :=
  if hi : i < 4^M then
    raw (lowRunJoinOuter ((selectorLowWordRank 4 M).symm ⟨i,hi⟩,opposite) outer)
  else 0

@[simp] theorem selectorLowRawBlock_atRank {M k : ℕ} (raw : AlignedRawHalf M k → ℤ)
    (opposite : Fin M → Fin 3) (outer : LowRunOuterLetters k) (word : Fin M → Fin 4) :
    selectorLowRawBlock raw opposite outer (selectorLowWordRank 4 M word).val =
      raw (lowRunJoinOuter (word,opposite) outer) := by
  rw [selectorLowRawBlock,dif_pos (selectorLowWordRank 4 M word).isLt]
  exact congrArg (fun inner => raw (lowRunJoinOuter (inner,opposite) outer))
    ((selectorLowWordRank 4 M).symm_apply_apply word)


/-- Align the physical locator order to the private and outer coordinates
before reading the signed-run array. -/
def selectorLowAlignedRaw {M k : ℕ} (right : Bool) (run : ℤ)
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (band : WalshBandTransform ℤ M k) (QN QO : WalshBandBlock M k) :
    AlignedRawHalf M k → ℤ :=
  fun w => walshGlobalOperand right good Γ Ξ band run
    (w.1 ∘ (binaryLocatorIndex M k QN).symm)
    (w.2 ∘ (binaryLocatorIndex M k QO).symm)




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp APSP.PriceCertificate

/-- The fixed weighted gather and private-transform procedures used for
each block of the built-context root producer. -/
structure SelectorLowWeightedInputCode (P : Program) (entry : ℕ) where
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
  hJob : P[job]? = some (walshWeightedReadJobBody operand)
  hTransform : P[transform]? = some (selectorLowPrivateInitBody pow driver)
  hPow : P[pow]? = some powTableBody
  hDriver : P[driver]? = some (selectorLowPrivateDriverBody layer)
  hLayer : P[layer]? = some (selectorLowPrivateLayerBody stage)
  hStage : P[stage]? = some selectorLowPrivateStageBody



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light


/-- Packed ranks of the two complete words in pre-permutation coordinate
order. The final locator permutation will scatter these digits. -/
def selectorLowCartesianPackedRanks (_M k a i opposite : ℕ) : ℕ × ℕ :=
  (i*4^k+a/3^k, opposite*3^k+a%3^k)




/-- Divide the outer rank once and join each digit stream with its private
prefix. These are two actual raw-word ranks, prior to locator permutation. -/
def selectorLowCartesianPackBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 4,v 5,v 6,v 7,v 8 +' k 1] 9 ;;
  .store (v 8) (v 1 *' v 3 +' v 9) ;;
  .store (v 8 +' k 1) (v 2 *' v 4 +' M (v 8 +' k 1)) ;;
  .set 0 (k 0)

def selectorLowCartesianPackTime (k a bits : ℕ) : ℕ :=
  selectorNatDivmodTime a (3^k) bits+85


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light


/-- Read the least significant digit first, writing ranks in decreasing
logical coordinate order. -/
def selectorLowRadixUnpackBody (pDivmod : ℕ) : Stmt :=
  .for 7 (v 6)
      (.set 8 (v 6 -' k 1 -' v 7) ;;
       .call pDivmod [v 0,v 1,v 2,v 3,v 4,v 5 +' v 8] 0) ;;
  .set 0 (k 0)

def selectorLowRadixUnpackRoundTime (rankBits bits : ℕ) : ℕ :=
  43*rankBits+29*bits+200

def selectorLowRadixUnpackTime (n rankBits bits : ℕ) : ℕ :=
  n*(selectorLowRadixUnpackRoundTime rankBits bits+10)+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Select the two original native ranks from the packed oracle's two
request-table columns. The caller supplies the shared endpoint-pair index. -/
def selectorLowNativeReaderFromTableBody (pRanked : ℕ) : Stmt :=
  .call pRanked (((List.range 36).map v) ++ [M (v 36 +' v 38),M (v 37 +' v 38)]) 0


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
