import Submission.M4
import Submission.M72

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys: a word radix sort (`np` stable counting passes)

`h2q3crRadixBody np pc pp` from `[n, key, stride, cnt, nb, perm]`: write the identity at `perm`, then
for `t < np` one stable counting pass (`radixPass`, library) by the digit at `key+i·stride+t`
(digits `< nb`). The list at `perm` ends sorted by `Σ_{t<np} dig i t · nb^t`: offset `np-1` is
the most significant digit. Generalizes `selectorGoodCatalogRadixBody` (binary digits).
-/

namespace APSPResearch
open Light ThreeSumApsp

def h2q3crRadixBody (pCount pCopy : ℕ) : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6)) ;;
  .for 6 (v 8) (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) ;;
  .set 0 (k 0)

def h2q3crRadixTime (n np nb : ℕ) : ℕ := 24*n+np*(84*n+58*nb+215)+60

set_option maxHeartbeats 2400000 in
theorem h2q3crRadix_meets
    {lim : Limits} {P : Program} {d entry pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[entry]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb) :
    Meets lim P entry d [n,key,stride,cnt,nb,perm,0,0,np] μ (h2q3crRadixTime n np nb)
      (fun ret out => ret = 0 ∧ ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN out perm π ∧
        (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·) ∧
        (∀ z < perm, out z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → out z = μ z) := by
  let dg (i t : ℕ) : ℕ := if t < np then dig i t else 0
  let f (i : ℕ) : ℤ := i
  let inv (j : ℕ) (mem : ℕ → ℤ) := ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN mem perm π ∧
    (π.map (l2bkCode dg nb j)).Pairwise (· ≤ ·) ∧
    (∀ z < perm, mem z = μ z) ∧ ∀ z, cnt+nb+1 ≤ z → mem z = μ z
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have hKeyW : (key : ℤ) ≤ lim.word := by omega
  have hCntW : (cnt : ℤ) ≤ lim.word := by omega
  have hNbW : (nb : ℤ) ≤ lim.word := by omega
  have hPermW : (perm : ℤ) ≤ lim.word := by omega
  apply Meets.of_body he
  unfold h2q3crRadixBody h2q3crRadixTime
  let input : List ℤ := [n,key,stride,cnt,nb,perm,n,0,np]
  refine Ends.pieceThen (T₁ := 24*n+20)
    (R := fun σ => σ.loc = frame input ∧ σ.mem = wrote μ perm f n)
    (Ends.forScratch [] (fun j mem => mem = wrote μ perm f j) n 16 wrote_zero.symm
      ?_ ?_ ?_ (by simp) (by simp) hCount ?_) ?_ (by light_time)
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm) (f := f) (j := j))
      (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time
  · rintro ⟨_,initMem⟩ ⟨rfl,hInit⟩
    change initMem = wrote μ perm f n at hInit
    refine Ends.pieceThen (T₁ := np*(84*n+58*nb+215)+25)
      (Ends.forScratch (Q := fun σ => inv np σ.mem) [7] inv np (84*n+58*nb+200) ?_ ?_ ?_ ?_ ?_ ?_ hNp ?_) ?_
        (by light_time)
    · refine ⟨List.range n,List.Perm.refl _,?_,?_,?_,?_⟩
      · intro j hj
        have hj' : j < n := by simpa using hj
        simp [hInit,f,wrote_done (μ := μ) (dst := perm) (f := f) hj']
      · have h0 : l2bkCode dg nb 0 = fun _ => 0 := by funext i; simp [l2bkCode]
        rw [h0,List.pairwise_map]
        exact List.Pairwise.imp (fun _ => le_rfl) (List.pairwise_of_forall (R := fun _ _ => True) (by simp))
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inl hz)
      · intro z hz
        rw [hInit]
        exact wrote_rest (Or.inr (by omega))
    · intro j loc mem hj hInv
      obtain ⟨π,hπ,hSeg,hSorted,hKeep,hKeep'⟩ := hInv
      let kd (i : ℕ) : ℕ := dg i j
      let args : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
      have hLen : π.length = n := hπ.length_eq.trans List.length_range
      have hLt (i : ℕ) (hi : i ∈ π) : i < n := List.mem_range.mp (hπ.mem_iff.mp hi)
      have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
        have hs := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt hi)
        rw [Nat.succ_mul] at hs
        have := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
        omega
      have hKeyV (i : ℕ) (hi : i < n) : mem (key+i*stride+j) = (kd i : ℤ) := by
        rw [hKeep _ (hBefore i hi),hData i hi j hj]
        simp [kd,dg,hj]
      have hPre : RadixPass.Pre lim mem args π kd :=
        ⟨hSpace,hLen,hLt,hSeg,hBefore,hKeyV,fun i hi => by simp [args,kd,dg,hj]; exact hDig i hi j hj,
          hCnt,by dsimp [args]; omega,by dsimp [args]; omega⟩
      refine (radixPass_ends hc hp hPre (ekey := v 1) (estride := v 2) (eoff := v 6)
        (enb := v 4) (ecnt := v 3) rfl rfl
        (by light_side [args,input]) (by light_side [args,input]) (by light_side [args,input])
        (by light_side [args,input]) (by light_side [args,input])
        hDepth (by dsimp [args]; light_time)).mono le_rfl ?_
      intro out hPost
      obtain ⟨π',hStable,hSeg'⟩ := hPost.2.sorted
      refine ⟨π',hStable.perm.trans hπ,hSeg',?_,fun z hz => (hPost.2.same z (Or.inl hz)).trans (hKeep z hz),
        fun z hz => (hPost.2.same z (Or.inr (by dsimp [args]; omega))).trans (hKeep' z hz)⟩
      have hPair := hStable.sorted (B := nb^j)
        (fun i _ => l2bkCode_lt (fun t => by
          by_cases ht : t < np
          · simp only [dg,ht,ite_true]
            exact hDig i (hLt i ‹_›) t ht
          · simp only [dg,ht,ite_false]
            rcases Nat.eq_zero_or_pos nb with h0|h0
            · exfalso; exact absurd (hDig i (hLt i ‹_›) j hj) (by omega)
            · exact h0) j) hSorted
      have hNext (i : ℕ) : l2bkCode dg nb (j+1) i = kd i*nb^j+l2bkCode dg nb j i := by
        rw [l2bkCode,Finset.sum_range_succ,← l2bkCode,Nat.add_comm]
      have hfun : l2bkCode dg nb (j+1) = fun i => kd i*nb^j+l2bkCode dg nb j i := funext hNext
      rw [hfun]
      exact hPair
    · intro _ _ h
      exact h
    · intros
      light_side [input]
    · simp [radixPass,Stmt.assigns]
    · decide
    · light_time
    · rintro ⟨loc,mem⟩ h
      obtain ⟨π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩ := h
      exact Ends.setLast ⟨rfl,π,hPerm,hSeg,hSorted,hKeep,hKeep'⟩
        (by light_side [input]) (by light_time)

set_option maxHeartbeats 2600000 in
/-- One binary radix pass reads initialized keys and the old permutation,
then copies the freshly initialized stable counting-sort output back. -/
theorem h2q3crRadixPass_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy : ℕ} {a b : State} {ready : Set ℤ}
    {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hPre : RadixPass.Pre lim a.mem A π kd)
    (hABI : a.loc 0 = A.w ∧ a.loc 5 = A.perm ∧ a.loc 1 = A.key ∧ a.loc 2 = A.stride ∧
      a.loc 6 = A.off ∧ a.loc 3 = A.cnt ∧ a.loc 4 = A.nb)
    (hPerm : OracleWalshInitializedRange ready A.perm A.w)
    (hKeys : ∀ i < A.w, ((A.key+i*A.stride+A.off : ℕ) : ℤ) ∈ ready)
    (h : Exec lim P d (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t) :
    ∃ final, OracleNativeInitializedExec lim P d
      (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) a b t ready final ∧
      OracleWalshInitializedRange final A.perm A.w ∧
      (∃ π', IsStablePass kd π π' ∧ SegN b.mem A.perm π') ∧
      ∀ z < A.perm, b.mem z = a.mem z := by
  obtain ⟨hN,hP,hK,hS,hO,hC,hNb⟩ := hABI
  have hAllKeys (i : ℕ) (hi : i < A.sort.n) :
      (A.sort.keyCell (π.getD i 0) : ℤ) ∈ ready := by
    have hl : i < π.length := by rw [hPre.len]; exact hi
    have hlt : π.getD i 0 < A.w := by
      rw [List.getD_eq_getElem _ _ hl]
      exact hPre.lt _ (List.getElem_mem hl)
    exact hKeys _ hlt
  unfold radixPass at h ⊢
  cases h with | seq hFirst hSecond =>
  cases hFirst with | @call _ _ counted _ _ _ _ _ hSafe hCode hDepth hRun =>
  rw [hCount,Option.some.injEq] at hCode
  cases hCode
  have hStart :
      ([v 0,v 5,v 5 +' v 0,v 1,v 2,v 6,v 4,v 3] : List Expr).map (Expr.val a) =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] := by
    simp [Expr.val,Op.eval,hN,hP,hK,hS,hO,hC,hNb,Nat.cast_add]
  rw [show List.map (fun x => Expr.val a x)
      [v RadixPass.Num,v RadixPass.Perm,v RadixPass.Perm +' v RadixPass.Num,v 1,v 2,v 6,v 4,v 3] =
        [A.sort.n,A.sort.src,A.sort.dst,A.sort.key,A.sort.stride,A.sort.off,A.sort.nb,A.sort.cnt] from hStart] at hRun
  obtain ⟨rCount,hTrack,hTemp,_,hPost,_⟩ :=
    oracleLightCountSort_initialized hCount hPre.sort hPerm hAllKeys hRun
  have hPlaced (j : ℕ) (hj : j < π.length) :
      counted.mem (A.perm+A.w+sortPos (keyAt kd π) π.length j) = (π[j] : ℤ) := by
    have hh : j < A.sort.n := by rw [hPre.len] at hj; exact hj
    have hp := hPost.placed j hh
    simpa only [← hPre.len,List.getD_eq_getElem _ _ hj] using hp
  obtain ⟨π',hStable,hSorted⟩ := exists_stablePass hPlaced
  cases hSecond with | @call _ _ copied _ _ _ _ _ hSafe' hCode' hDepth' hRun' =>
  rw [hCopy,Option.some.injEq] at hCode'
  cases hCode'
  have hCopyArgs :
      ([v 5 +' v 0,v 5,v 0] : List Expr).map
        (Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩) =
        [↑(A.perm+A.w),↑A.perm,↑A.w] := by
    simp [Expr.val,Op.eval,Function.update_of_ne,hP,hN,Nat.cast_add]
  rw [show List.map
      (fun x => Expr.val ⟨Function.update a.loc 7 (counted.loc 0),counted.mem⟩ x)
      [v 5 +' v 0,v 5,v 0] = [↑(A.perm+A.w),↑A.perm,↑A.w] from hCopyArgs] at hRun'
  obtain ⟨final,hTrackCopy,hLive⟩ := oracleLightCopy_initialized hRun'
    (by simpa [frame] using hTemp)
  have hDisj : Apart (A.perm+A.w) A.w A.perm A.w := Or.inr le_rfl
  have hW : A.perm+2*A.w ≤ lim.space := by
    have hh := hPre.cntAfter
    have hi := hPre.cntIn
    have hj := hPre.space
    omega
  obtain ⟨_,hCode,ref,_,hRef,_,hCopied,hCopyFrame⟩ := copy_meets (d := d+1) (μ := counted.mem)
    hCopy hPre.hw (show A.perm+A.w+A.w ≤ lim.space by omega)
    (show A.perm+A.w ≤ lim.space by omega) hDisj
  rw [hCopy,Option.some.injEq] at hCode
  cases hCode
  rw [(oracleNativeExec_unique hRef hRun').1] at hCopied hCopyFrame
  refine ⟨final,.seq (.call (r' := rCount) hSafe (by simp [OracleNativeExpressionReads,radixPass]) hCount hDepth ?_)
    (.call (r := rCount) hSafe' (by simp [OracleNativeExpressionReads,radixPass]) hCopy hDepth' ?_),?_,?_,?_⟩
  · rw [hStart]
    exact hTrack
  · rw [hCopyArgs]
    exact hTrackCopy
  · simpa [OracleWalshInitializedRange,frame] using hLive
  · refine ⟨π',hStable,?_⟩
    intro j hj
    have hlen : π'.length = A.w := hStable.perm.length_eq.trans hPre.len
    have hlt : j < A.w := by simpa [hlen] using hj
    exact (hCopied j hlt).trans (hSorted j hj)
  · intro z hz
    have h1 : Outside A.sort.dst A.sort.n z := by
      change Outside (A.perm+A.w) A.w z
      exact Or.inl (by omega)
    have h2 : Outside A.sort.cnt (A.sort.nb+1) z := by
      change Outside A.cnt (A.nb+1) z
      exact Or.inl (by have := hPre.cntAfter; omega)
    exact (hCopyFrame z (Or.inl hz)).trans (hPost.same z ⟨h1,h2⟩)



theorem h2q3crRadixLoop_initialized
    {lim : Limits} {P : Program} {d t pCount pCopy np n key stride cnt nb perm : ℕ}
    {s : Stmt} {a b : State} {known ready : Set ℤ} {μ : ℕ → ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (h : Exec lim P d s a b t)
    (hCode : s = .while (v 6 <' v 8)
      (.seq (radixPass pCount pCopy (v 1) (v 2) (v 6) (v 4) (v 3)) (.set 6 (v 6 +' k 1))))
    (hLoc : a.loc 0 = n ∧ a.loc 1 = key ∧ a.loc 2 = stride ∧ a.loc 3 = cnt ∧ a.loc 4 = nb ∧
      a.loc 5 = perm ∧ a.loc 8 = np)
    (hStep : 0 ≤ a.loc 6)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm)
    (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hKnown : known ⊆ ready)
    (hDigit : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ known)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hFrame : ∀ z < perm, a.mem z = μ z)
    (hPermLive : OracleWalshInitializedRange ready perm n)
    (hPerm : ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN a.mem perm π) :
    ∃ final, OracleNativeInitializedExec lim P d s a b t ready final ∧
      OracleWalshInitializedRange final perm n ∧
      ∃ π : List ℕ, π.Perm (List.range n) ∧ SegN b.mem perm π := by
  induction h generalizing ready with
  | whileFalse hSafe hStop =>
    cases hCode
    exact ⟨ready,.whileFalse hSafe hStop ⟨trivial,trivial⟩,hPermLive,hPerm⟩
  | @whileTrue dep a mid _ _ _ _ _ hSafe hOn hRun hTail _ ihTail =>
    cases hCode
    have hj : a.loc 6 < np := by simpa [Cond.Holds,Expr.val,hLoc.2.2.2.2.2.2] using hOn
    obtain ⟨j,hjEq⟩ := Int.eq_ofNat_of_zero_le hStep
    have hj' : j < np := by exact_mod_cast (show (j : ℤ) < np by simpa [hjEq] using hj)
    let A : RadixPass.Args := ⟨n,perm,key,stride,j,nb,cnt,cnt+nb+1-perm⟩
    let kd (i : ℕ) : ℕ := dig i j
    obtain ⟨π,hπ,hSeg⟩ := hPerm
    have hBefore (i : ℕ) (hi : i < n) : key+i*stride+j < perm := by
      have hh := Nat.mul_le_mul_right stride (show i+1 ≤ n by omega)
      rw [Nat.add_mul,Nat.one_mul] at hh
      omega
    have hPre : RadixPass.Pre lim a.mem A π kd := by
      refine ⟨hSpace,hπ.length_eq.trans List.length_range,?_,hSeg,hBefore,?_,?_,hCnt,?_,?_⟩
      · intro i hi
        exact List.mem_range.mp (hπ.mem_iff.mp hi)
      · intro i hi
        change a.mem (key+i*stride+j) = (kd i : ℤ)
        rw [hFrame _ (hBefore i hi),hData i hi j hj']
      · intro i hi
        exact hDig i hi j hj'
      · dsimp [A]; omega
      · dsimp [A]; omega
    cases hRun with | @seq _ _ passOut _ _ _ _ _ hPass hInc =>
    obtain ⟨next,hTrack,hSpan,⟨π',hStable,hSeg'⟩,hStableFrame⟩ :=
      h2q3crRadixPass_initialized hCount hCopy hPre
        ⟨hLoc.1,hLoc.2.2.2.2.2.1,hLoc.2.1,hLoc.2.2.1,hjEq,hLoc.2.2.2.1,hLoc.2.2.2.2.1⟩ hPermLive
        (fun i hi => hKnown (hDigit i hi j hj')) hPass
    have hElse : ∀ i, i ≠ 7 → passOut.loc i = a.loc i := by
      intro i hi
      unfold radixPass at hPass
      cases hPass with | seq h1 h2 =>
      cases h1 with | call =>
      cases h2 with | call =>
      simpa [Function.update_of_ne,hi]
    cases hInc with | set hIncSafe =>
    obtain ⟨final,hTail',hFinal,hPerm'⟩ := ihTail (ready := next) rfl
      (by simpa [Function.update_of_ne,hElse] using hLoc)
      (by simp [Expr.val,Op.eval,Function.update_of_ne]; rw [hElse 6 (by decide)]; omega)
      (hKnown.trans hTrack.keeps)
      (fun z hz => (hStableFrame z hz).trans (hFrame z hz))
      hSpan ⟨π',hStable.perm.trans hπ,hSeg'⟩
    exact ⟨final,.whileTrue hSafe hOn ⟨trivial,trivial⟩
      (.seq hTrack (.set hIncSafe ⟨trivial,trivial⟩)) hTail',hFinal,hPerm'⟩
  | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode

private def h2q3crIdentity : Stmt :=
  .for 6 (v 0) (.store (v 5 +' v 6) (v 6))

private theorem h2q3crIdentity_ends
    {lim : Limits} {P : Program} {d n key stride cnt nb perm : ℕ} {μ : ℕ → ℤ}
    (hRoom : perm+n ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hMisc : ∀ z ∈ ([key,stride,cnt,nb] : List ℕ), (z : ℤ) ≤ lim.word) :
    Ends lim P d h2q3crIdentity ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ (24*n+20)
      (fun out => out.loc = frame [n,key,stride,cnt,nb,perm,n,0,np] ∧
        out.mem = wrote μ perm (fun i => (i : ℤ)) n) := by
  have hCount : (n : ℤ) ≤ lim.word := by omega
  have h1 := hMisc key (by simp)
  have h2 := hMisc stride (by simp)
  have h3 := hMisc cnt (by simp)
  have h4 := hMisc nb (by simp)
  unfold h2q3crIdentity
  refine Ends.forScratch [] (fun j mem => mem = wrote μ perm (fun i => (i : ℤ)) j) n 16
    wrote_zero.symm ?_ ?_ ?_ (by simp) (by simp) hCount ?_
  · intro j loc mem hj h
    subst mem
    exact Ends.storeTo (perm+j) (j : ℤ) (wrote_succ (μ := μ) (dst := perm)
      (f := fun i => (i : ℤ)) (j := j)) (by light_side) (by light_time)
  · intro _ _ h
    exact ⟨rfl,h⟩
  · intros
    light_side
  · light_time

/-- The radix body only reads initialized keys, and the final permutation is initialized. -/
theorem h2q3crRadix_initialized
    {lim : Limits} {P : Program} {d t np pCount pCopy n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {b : State} {ready : Set ℤ}
    (dig : ℕ → ℕ → ℕ)
    (hCount : P[pCount]? = some countSortBody) (hCopy : P[pCopy]? = some copyBody)
    (hRoom : cnt+nb+1 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hStride : np ≤ stride) (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt)
    (hStrideW : (stride : ℤ) ≤ lim.word)
    (hDigits : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ ready)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (h : Exec lim P d (h2q3crRadixBody pCount pCopy) ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (h2q3crRadixBody pCount pCopy)
      ⟨frame [n,key,stride,cnt,nb,perm,0,0,np],μ⟩ b t ready final ∧
      OracleWalshInitializedRange final perm n := by
  unfold h2q3crRadixBody at h ⊢
  cases h with | @seq _ _ initOut _ _ _ _ _ hInit hRest =>
  change Exec lim P d h2q3crIdentity _ _ _ at hInit
  obtain ⟨ref,_,hRef,_,hLoc,hWrote⟩ :=
    h2q3crIdentity_ends (P := P) (d := d) (n := n) (key := key) (stride := stride)
      (cnt := cnt) (nb := nb) (perm := perm) (μ := μ) (by omega) hSpace (by
        intro z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl|rfl|rfl <;> omega)
  rw [(oracleNativeExec_unique hRef hInit).1] at hLoc hWrote
  obtain ⟨first,hInitTrack,hWrites⟩ := oracleTrackedStoreFor_initialized (by decide)
    (fun i => ({(perm : ℤ)+i} : Set ℤ)) hInit (ready := ready) (by
      intro next live hLoc' _ _ _
      refine ⟨⟨trivial,trivial⟩,trivial,?_⟩
      rw [Set.singleton_subset_iff]
      simp only [Expr.val,Op.eval,hLoc' 5 (by decide)]
      exact Set.mem_insert _ _)
  have hInitReady : OracleWalshInitializedRange first perm n := by
    intro i hi hlt
    simpa [frame] using hWrites i hi (by simpa [frame] using hlt) (Set.mem_singleton _)
  have hInitSeg : SegN initOut.mem perm (List.range n) := by
    intro i hi
    have hi' : i < n := by simpa using hi
    simpa [hWrote] using (wrote_done (μ := μ) (dst := perm) (f := fun i => (i : ℤ)) hi')
  cases hRest with | seq hFor hRet =>
  unfold Stmt.for at hFor
  cases hFor with | seq hSet hLoop =>
  cases hSet with | set hSafe =>
  cases hRet with | set hDone =>
  obtain ⟨final,hTrack,hLive,-⟩ := h2q3crRadixLoop_initialized dig hCount hCopy hLoop rfl
    (by simp [Function.update_of_ne,hLoc,frame]) (by simp [Expr.val]) hSpace hStride hKey hCnt hRoom
    hInitTrack.keeps hDigits hData hDig (by intro z hz; exact hWrote ▸ wrote_rest (Or.inl hz))
    hInitReady ⟨List.range n,List.Perm.refl _,hInitSeg⟩
  exact ⟨final,.seq hInitTrack (.seq (.seq (.set hSafe trivial) hTrack) (.set hDone trivial)),hLive⟩

end APSPResearch

namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp

theorem h2q3crRadix_imeets {lim : Limits} {P : Program} {d p pCount pCopy np n key stride cnt nb perm : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (dig : ℕ → ℕ → ℕ)
    (he : P[p]? = some (h2q3crRadixBody pCount pCopy))
    (hc : P[pCount]? = some countSortBody) (hp : P[pCopy]? = some copyBody)
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hNp : (np : ℤ) ≤ lim.word) (hStride : np ≤ stride) (hStrideW : (stride : ℤ) ≤ lim.word)
    (hKey : key+n*stride ≤ perm) (hCnt : perm+2*n ≤ cnt) (hRoom : cnt+nb+1 ≤ lim.space)
    (hData : ∀ i < n, ∀ t < np, μ (key+i*stride+t) = (dig i t : ℤ))
    (hDig : ∀ i < n, ∀ t < np, dig i t < nb)
    (hLive : ∀ i < n, ∀ t < np, ((key+i*stride+t : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(n : ℤ),(key : ℤ),(stride : ℤ),(cnt : ℤ),(nb : ℤ),(perm : ℤ),0,0,(np : ℤ)] μ r
      (h2q3crRadixTime n np nb) (fun ret μ' r' => ret = 0 ∧
        (∃ π : List ℕ, π.Perm (List.range n) ∧ SegN μ' perm π ∧
          (π.map (l2bkCode (fun i t => if t < np then dig i t else 0) nb np)).Pairwise (· ≤ ·)) ∧
        (∀ z < perm, μ' z = μ z) ∧ (∀ z, cnt+nb+1 ≤ z → μ' z = μ z) ∧ r ⊆ r' ∧
        OracleWalshInitializedRange r' perm n) := by
  have hM := h2q3crRadix_meets (d := d) dig he hc hp hDepth hSpace hNp hStride hStrideW hKey hCnt hRoom
    hData hDig
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r' ∧ OracleWalshInitializedRange r' perm n)
    hM ?_).mono le_rfl ?_
  · intro body out t hb hex
    rw [he,Option.some.injEq] at hb
    subst hb
    obtain ⟨final,h,hl⟩ := h2q3crRadix_initialized (ready := r) dig hc hp hRoom hSpace hStride hKey hCnt
      hStrideW hLive hData hDig hex
    exact ⟨final,h,h.keeps,hl⟩
  · rintro _ μ' r' ⟨⟨h0,π,h1,h2,h3,h4,h5⟩,h6,h7⟩
    exact ⟨h0,⟨π,h1,h2,h3⟩,h4,h5,h6,h7⟩

end Frontier
end APSPResearch

end
