import Mathlib.Data.Nat.Prime.Basic
import Submission.M29
import Submission.M30
import Submission.M31
import Submission.M32
import Submission.M38
import Submission.M39
import Submission.M4
import Submission.M5
import Submission.M6
import Submission.M7
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem oracleDirectBlockStart_lt (x : OracleInst) (hs : 0 < x.s) {j : ℕ}
    (hj : j < (x.n+x.s-1)/x.s) : j*x.s < x.n := by
  have h := (Nat.le_div_iff_mul_le hs).mp (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  omega

theorem oracleDirectBlockCount_eq_cntOf (x : OracleInst) {i : ℕ} (hn : 0 < x.n) (hs : 0 < x.s)
    (hi : i < x.len) :
    let j := i/(x.n*x.n)
    let start := j*x.s
    oracleDirectBlockCount x (i%(x.n*x.n)) start (min x.s (x.n-start)) =
      cntOf x.n x.s x.p x.AB x.BC x.AC i := by
  intro j start
  have hNN : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hj : j < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hNN).2 hi
  have hs' : start < x.n := oracleDirectBlockStart_lt x hs hj
  unfold oracleDirectBlockCount cntOf
  refine Finset.card_bij (fun c _ => start+c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff] at hc
    change start+c ∈ (Finset.range x.n).filter
      (fun c => InBlock x.n x.s j c ∧ (x.p : ℤ) ∣ triSum x.n x.AB x.BC x.AC (i%(x.n*x.n)) c)
    rw [Finset.mem_filter,Finset.mem_range]
    change start+c < x.n ∧
      (start ≤ start+c ∧ start+c < (j+1)*x.s ∧ start+c < x.n) ∧ _
    rw [Nat.add_mul,Nat.one_mul]
    exact ⟨by omega,⟨by omega,by omega,by omega⟩,hc.2⟩
  · intro a ha b hb he
    omega
  · intro c hc
    simp only [Finset.mem_filter,Finset.mem_range,InBlock,Nat.add_mul,Nat.one_mul] at hc
    have hle : start ≤ c := hc.2.1.1
    have hEq : start+(c-start) = c := Nat.add_sub_of_le hle
    refine ⟨c-start,?_ ,hEq⟩
    simp only [Finset.mem_filter,Finset.mem_range,lt_min_iff,hEq]
    change (c-start < x.s ∧ c-start < x.n-start) ∧ _
    exact ⟨⟨by have := hc.2.1.2.1; change c < start+x.s at this; omega,by omega⟩,hc.2.2⟩

/-- Decode a block-major candidate and count only its actual middle strip. -/
def oracleDirectTickBody (pDiv pBlock : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;;
  .call pDiv [v 7,v 8] 9 ;;
  .set 10 (v 7 -' v 9 *' v 8) ;;
  .call pDiv [v 10,v 0] 11 ;;
  .set 12 (v 10 -' v 11 *' v 0) ;;
  .set 13 (v 9 *' v 4) ;;
  .set 14 (v 0 -' v 13) ;;
  .ite (v 4 <' v 14)
    (.call pBlock [v 1 +' v 10,(v 2 +' v 12 *' v 0) +' v 13,
      (v 3 +' v 11 *' v 0) +' v 13,v 5,v 6,v 4] 0)
    (.call pBlock [v 1 +' v 10,(v 2 +' v 12 *' v 0) +' v 13,
      (v 3 +' v 11 *' v 0) +' v 13,v 5,v 6,v 14] 0)

def oracleDirectTickTime (n U : ℕ) : ℕ :=
  oracleDirectBlockTime U n+200*(n+1)

set_option maxHeartbeats 3500000 in
theorem oracleDirectTick_meets {lim : Limits} {P : Program}
    {entry pDiv pBlock pTriangle pMod d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst) {i : ℕ}
    (he : P[entry]? = some (oracleDirectTickBody pDiv pBlock))
    (hDiv : P[pDiv]? = some divBody)
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) (hDepth : d+2 < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hs : 0 < x.s) (hPre : Emod.Pre lim x.p (3*x.U) fr)
    (hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word)
    (hi : i < x.len) :
    Meets lim P entry d [x.n,x.ab,x.bc,x.ac,x.s,x.p,fr,i] μ (oracleDirectTickTime x.n x.U)
      (fun ret out => ret = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) ∧ Kept μ out fr) := by
  let N := x.n*x.n
  let block := i/N
  let q := i%N
  let row := q/x.n
  let col := q%x.n
  let start := block*x.s
  let len := min x.s (x.n-start)
  have hn : 0 < x.n := hx.n_pos
  have hN : 0 < N := Nat.mul_pos hn hn
  have hq := Nat.mod_lt i hN
  have hBlockBound : block < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hN).2 hi
  have hBlockN : block ≤ x.n := by
    have hCube := blockMajorLength_le_cube x.n x.s
    have hBlocks : (x.n+x.s-1)/x.s ≤ x.n := by
      apply Nat.le_of_mul_le_mul_right (c := N)
      · change (x.n+x.s-1)/x.s*(x.n*x.n) ≤ x.n*(x.n*x.n)
        convert hCube using 1; ring
      · exact hN
    omega
  have hRow : row < x.n := (Nat.div_lt_iff_lt_mul hn).2 hq
  have hCol : col < x.n := Nat.mod_lt q hn
  have hStart : start < x.n := oracleDirectBlockStart_lt x hs hBlockBound
  have hEnd : start+len ≤ x.n := by dsimp [len]; omega
  have hLen : len ≤ x.n := by omega
  have hWord := hPre.word
  have hSpace := hPre.space
  have hFree := hPre.free
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hiWord : ((i+N+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hqWord : ((q+x.n+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hBlockMul : (block : ℤ)*(N : ℤ) ≤ i := by exact_mod_cast Nat.div_mul_le_self i N
  have hRowMul : (row : ℤ)*(x.n : ℤ) ≤ q := by exact_mod_cast Nat.div_mul_le_self q x.n
  have hQ : (i : ℤ)-(block : ℤ)*N = (q : ℤ) := by
    exact sub_eq_of_eq_add (by exact_mod_cast (show i = q + block*N by simpa [q,block,Nat.mul_comm] using (Nat.mod_add_div i N).symm))
  have hColEq : (q : ℤ)-(row : ℤ)*x.n = (col : ℤ) := by
    exact sub_eq_of_eq_add (by exact_mod_cast (show q = col + row*x.n by simpa [col,row,Nat.mul_comm] using (Nat.mod_add_div q x.n).symm))
  have hNval : (N : ℤ) = (x.n : ℤ)*(x.n : ℤ) := by simp [N]
  have hStartVal : (start : ℤ) = (block : ℤ)*x.s := by simp [start]
  have hRemain : ((x.n-start : ℕ) : ℤ) = (x.n : ℤ)-start := by omega
  have hColMul : col*x.n+start < N := by
    have h := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hCol)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left hStart _).trans_le h
  have hRowMul' : row*x.n+start < N := by
    have h := Nat.mul_le_mul_right x.n (Nat.succ_le_of_lt hRow)
    rw [Nat.succ_mul] at h
    exact (Nat.add_lt_add_left hStart _).trans_le h
  have hFirst := div_meets (d := d+1) (μ := μ) hDiv hN hiWord
  have hSecond := div_meets (d := d+1) (μ := μ) hDiv hn hqWord
  have hTick := oracleDirectBlock_meets x hBlock hTri hMod (d := d+1) (by omega)
    hx hPre (q := q) (start := start) (len := len) hq hEnd
  have hCount : oracleDirectBlockCount x q start len = cntOf x.n x.s x.p x.AB x.BC x.AC i :=
    oracleDirectBlockCount_eq_cntOf x hn hs hi
  have hT1 : tDiv i N ≤ 14*x.n+12 := by dsimp only [tDiv]; change block ≤ x.n at hBlockN; omega
  have hT2 : tDiv q x.n ≤ 14*x.n+12 := by dsimp only [tDiv]; omega
  have hT3 : oracleDirectBlockTime x.U len ≤ oracleDirectBlockTime x.U x.n := by
    unfold oracleDirectBlockTime
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hLen) _
  apply Meets.of_body he
  unfold oracleDirectTickBody oracleDirectTickTime
  light_set (N : ℤ) using hNval
  light_call hFirst using hT1 with b mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hBlockMul' : ((i : ℤ)/(N : ℤ))*(N : ℤ) ≤ i := by
    simpa [block,Int.natCast_ediv] using hBlockMul
  have hQ' : (i : ℤ)-((i : ℤ)/(N : ℤ))*(N : ℤ) = (q : ℤ) := by
    simpa [block,Int.natCast_ediv] using hQ
  light_set (q : ℤ) using hQ' 
  light_call hSecond using hT2 with r mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hRowMul' : ((q : ℤ)/(x.n : ℤ))*(x.n : ℤ) ≤ q := by
    simpa [row,Int.natCast_ediv] using hRowMul
  have hColEq' : (q : ℤ)-((q : ℤ)/(x.n : ℤ))*(x.n : ℤ) = (col : ℤ) := by
    simpa [row,Int.natCast_ediv] using hColEq
  have hStartVal' : (start : ℤ) = ((i : ℤ)/(N : ℤ))*(x.s : ℤ) := by
    simpa [block,Int.natCast_ediv] using hStartVal
  light_set (col : ℤ) using hColEq' 
  light_set (start : ℤ) using hStartVal'
  light_set ((x.n-start : ℕ) : ℤ) using hRemain
  have hTick' : Meets lim P pBlock (d+1)
      [x.ab+q,x.bc+col*x.n+start,x.ac+row*x.n+start,x.p,fr,len] mid
      (oracleDirectBlockTime x.U x.n)
      (fun ret out => ret = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) ∧ Kept mid out fr) :=
    hTick.mono hT3 (fun _ _ h => ⟨h.1.trans (congrArg Int.ofNat hCount),h.2⟩)
  have hMWord : (x.bc : ℤ)+(col : ℤ)*(x.n : ℤ)+start ≤ lim.word := by
    have hFit : x.bc+col*x.n+start ≤ lim.space := by omega
    exact (by exact_mod_cast hFit : (x.bc : ℤ)+(col : ℤ)*(x.n : ℤ)+start ≤ lim.space).trans hSpace
  have hRWord : (x.ac : ℤ)+((q : ℤ)/(x.n : ℤ))*(x.n : ℤ)+start ≤ lim.word := by
    have hFit : x.ac+row*x.n+start ≤ lim.space := by omega
    have hFitZ : (x.ac : ℤ)+(row : ℤ)*(x.n : ℤ)+start ≤ lim.space := by exact_mod_cast hFit
    simpa [row,Int.natCast_ediv] using hFitZ.trans hSpace
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro ha
    change (x.s : ℤ) < ((x.n-start : ℕ) : ℤ) at ha
    have h : x.s ≤ x.n-start := Int.ofNat_le.mp ha.le
    have hLenEq : len = x.s := Nat.min_eq_left h
    exact Ends.callTo hTick' (fun _ _ h => h)
      (by light_side [hLenEq,row,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv]) (by omega) (by light_time)
  · intro ha
    change ¬ (x.s : ℤ) < ((x.n-start : ℕ) : ℤ) at ha
    have h : x.n-start ≤ x.s := Int.ofNat_le.mp (le_of_not_gt ha)
    have hLenEq : len = x.n-start := Nat.min_eq_right h
    exact Ends.callTo hTick' (fun _ _ h => h)
      (by light_side [hLenEq,row,Nat.cast_add,Nat.cast_mul,Int.natCast_ediv]) (by omega) (by light_time)

/-- Scan all candidates in upstream block-major order, leaving the
payload at the incoming free address for the common oracle adapter. -/
def oracleDirectFallbackBody (pDiv pTick : ℕ) : Stmt :=
  .set 8 (v 0 *' v 0) ;;
  .call pDiv [(v 0 +' v 5) -' k 1,v 5] 9 ;;
  .set 10 (v 8 *' v 9) ;;
  .set 11 (v 7 +' v 10) ;;
  .for 12 (v 10)
    (.call pTick [v 0,v 2,v 3,v 4,v 5,v 6,v 11,v 12] 13 ;;
      .store (v 7 +' v 12) (v 13)) ;;
  .set 0 (v 10)

def oracleDirectFallbackTimeAt (n U s : ℕ) : ℕ :=
  tDiv (n+s-1) s+((n+s-1)/s*(n*n))*(oracleDirectTickTime n U+65)+120

set_option maxHeartbeats 4000000 in
theorem oracleDirectFallback_meets {lim : Limits} {P : Program}
    {entry pDiv pTick pBlock pTriangle pMod d fr : ℕ} {μ : ℕ → ℤ}
    (x : OracleInst)
    (he : P[entry]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) (hDepth : d+3 < lim.depth)
    (hx : x.toTriInst.Pre μ fr) (hs : 0 < x.s) (hsn : x.s ≤ x.n)
    (hPre : Emod.Pre lim x.p (3*x.U) (fr+x.len))
    (hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d (foldedScratchOracleTask.args x ++ [(fr : ℤ)]) μ
      (oracleDirectFallbackTimeAt x.n x.U x.s) (foldedScratchOracleTask.Post x μ fr) := by
  let N := x.n*x.n
  let blocks := (x.n+x.s-1)/x.s
  let len := x.len
  let value (i : ℕ) : ℤ := cntOf x.n x.s x.p x.AB x.BC x.AC i
  let I (j : ℕ) (mem : ℕ → ℤ) := (∀ i < j, mem (fr+i) = value i) ∧ Kept μ mem fr
  have hn := hx.n_pos
  have hNN : x.n ≤ N := by
    simpa only [N,Nat.mul_one] using Nat.mul_le_mul_left x.n hn
  have hDivWord : ((x.n+x.s-1+x.s+1 : ℕ) : ℤ) ≤ lim.word := by
    change ((x.len+N+3*x.n+2 : ℕ) : ℤ) ≤ lim.word at hWords
    omega
  have hLenWord : (len : ℤ) ≤ lim.word := by omega
  have hSpace := hPre.space
  have hFree := hPre.free
  have hWord := hPre.word
  have hBlockEq : (↑(x.n+x.s-1 : ℕ) : ℤ) = (x.n : ℤ)+x.s-1 := by omega
  have hCountEq : (len : ℤ) = (N : ℤ)*(blocks : ℤ) := by
    exact_mod_cast (show len = N*blocks by simp [len,OracleInst.len,blocks,N,Nat.mul_comm])
  have hNval : (N : ℤ) = (x.n : ℤ)*(x.n : ℤ) := by simp [N]
  have hDivRun := div_meets (d := d+1) (μ := μ) (a := x.n+x.s-1) hDiv hs hDivWord
  change Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,fr] μ
    (oracleDirectFallbackTimeAt x.n x.U x.s) (foldedScratchOracleTask.Post x μ fr)
  apply Meets.of_body he
  unfold oracleDirectFallbackBody oracleDirectFallbackTimeAt
  light_set (N : ℤ) using hNval
  light_call hDivRun using hBlockEq with ret mid hMid
  obtain ⟨rfl,rfl⟩ := hMid
  have hCountEq' : (len : ℤ) = (N : ℤ)*((↑(x.n+x.s-1 : ℕ) : ℤ)/(x.s : ℤ)) := by
    simpa [blocks,Int.natCast_ediv] using hCountEq
  light_set (len : ℤ) using hCountEq' 
  light_set ((fr+len : ℕ) : ℤ) using Nat.cast_add
  refine Ends.next (len*(oracleDirectTickTime x.n x.U+65)+10)
    (Ends.forScratch [13] I len (oracleDirectTickTime x.n x.U+50)
      ⟨fun _ h => (Nat.not_lt_zero _ h).elim,fun _ _ => rfl⟩ ?_ ?_ ?_
      (by simp) (by simp) hLenWord ?_) ?_
  · intro i loc mem hi hI
    have hTickRun := oracleDirectTick_meets (d := d+1) (i := i) x hTick hDiv hBlock hTri hMod
      (by omega) ((hx.keep hI.2).mono (Nat.le_add_right fr len)) hs hPre hWords hi
    have hCountBound := cntOf_le_s (n := x.n) (s := x.s) (AB := x.AB) (BC := x.BC) (AC := x.AC) x.p i
    have hRetWord : |value i| ≤ lim.word := by
      have hS : (x.s : ℤ) ≤ lim.word := by omega
      simpa [value,abs_of_nonneg] using (Int.ofNat_le.mpr hCountBound).trans hS
    light_call hTickRun using Nat.cast_add with ret out hOut
    have hRet : ret = value i := hOut.1
    light_store (fr+i) (value i) using hRet
    refine ⟨?_,hI.2.trans ?_⟩
    · intro k hk
      by_cases hk' : k = i
      · subst k
        exact Function.update_self ..
      · change Function.update out (fr+i) (value i) (fr+k) = value k
        rw [Function.update_of_ne (by omega)]
        exact (hOut.2 _ (by omega)).trans (hI.1 k (by omega))
    · intro j hj
      change Function.update out (fr+i) (value i) j = mem j
      rw [Function.update_of_ne (by omega)]
      exact hOut.2 _ (by omega)
  · intro loc mem hI
    refine Ends.setTo (len : ℤ) ?_ (by light_side) (by dsimp only [len,OracleInst.len]; light_time)
    refine ⟨by simp [len,frame,setLocal],?_,hI.2⟩
    intro i hi
    have hLen : i < x.len := by simpa [cntList,OracleInst.len] using hi
    simpa [cntList,value] using hI.1 i hLen
  · intros
    light_side
  · light_time
  · dsimp only [len,OracleInst.len]
    light_time

def oracleDirectFallbackTime (pars : List ℕ) : ℕ :=
  oracleDirectFallbackTimeAt (pars[0]?.getD 0) (pars[1]?.getD 0) (pars[2]?.getD 0)

def oracleDirectFallbackNeed (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let p := pars[3]?.getD 0
  { word := max (n^3+n*n+3*n+2) (12*U+4*p+16)
    cells := n^3+(Nat.log 2 (3*U+1)+2)
    depth := 4 }

theorem oracleDirectFallback_scratch_solves {P : Program}
    {entry pDiv pTick pBlock pTriangle pMod : ℕ}
    (he : P[entry]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody) :
    SolvesN foldedScratchOracleTask P entry oracleDirectFallbackTime oracleDirectFallbackNeed := by
  refine ⟨_,he,?_⟩
  intro R lim d x μ fr hpre hneed
  obtain ⟨hx,hs,hsn,hp⟩ := hpre
  have hLen : x.len ≤ x.n^3 := blockMajorLength_le_cube x.n x.s
  have hw : ((max (x.n^3+x.n*x.n+3*x.n+2) (12*x.U+4*x.p+16) : ℕ) : ℤ) ≤ lim.word := hneed.word
  have hc : fr+(x.n^3+(Nat.log 2 (3*x.U+1)+2)) ≤ lim.space := hneed.cells
  have hd : d+4 ≤ lim.depth := hneed.depth
  have hFirst : ((x.n^3+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_left ..)).trans hw
  have hSecond : ((12*x.U+4*x.p+16 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (le_max_right ..)).trans hw
  have hWords : ((x.len+x.n*x.n+3*x.n+2 : ℕ) : ℤ) ≤ lim.word := by omega
  have hPre : Emod.Pre lim x.p (3*x.U) (fr+x.len) := by
    refine ⟨hp,hneed.space,?_,by omega⟩
    push_cast at hSecond ⊢
    omega
  have hRun := oracleDirectFallback_meets x (d := d) (μ := μ)
    (getElem?_append_of_eq_some he R) (getElem?_append_of_eq_some hDiv R)
    (getElem?_append_of_eq_some hTick R) (getElem?_append_of_eq_some hBlock R)
    (getElem?_append_of_eq_some hTri R) (getElem?_append_of_eq_some hMod R)
    (by omega) hx hs hsn hPre hWords
  obtain ⟨body,hBody,hEnds⟩ := hRun
  have hEq := (getElem?_append_of_eq_some he R).symm.trans hBody
  exact (Option.some.inj hEq).symm ▸ hEnds

/-- The ordinary upstream oracle uses the same scratch solver and verified
linear payload copy, for every positive modulus. -/
theorem oracleDirectFallback_solves {P : Program}
    {entry pEval pCopy pDiv pTick pBlock pTriangle pMod : ℕ}
    (he : P[pEval]? = some (oracleDirectFallbackBody pDiv pTick))
    (hDiv : P[pDiv]? = some divBody)
    (hTick : P[pTick]? = some (oracleDirectTickBody pDiv pBlock))
    (hBlock : P[pBlock]? = some (oracleDirectBlockBody pTriangle))
    (hTri : P[pTriangle]? = some (oracleDirectTriangleBody pMod))
    (hMod : P[pMod]? = some emodBody)
    (hCopy : P[pCopy]? = some copyBody)
    (hEntry : P[entry]? = some (foldedOracleBody pEval pCopy)) :
    SolvesN oracleTask P entry (foldedOracleTime oracleDirectFallbackTime)
      (foldedOracleNeed oracleDirectFallbackNeed) :=
  foldedOracle_solves (oracleDirectFallback_scratch_solves he hDiv hTick hBlock hTri hMod) hCopy hEntry

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Convert an integer arithmetic result to the signed representative
used by the raw word machine. The remainder procedure borrows memory
only at and above the supplied scratch address. -/
def oracleLightWordWrapBody (pMod : ℕ) : Stmt :=
  .call pMod [v 0,v 2,v 3] 0 ;;
  .ite (v 0 <' v 1) .skip (.set 0 (v 0 -' v 2))

def oracleLightWordWrapTime (x : ℤ) (w : ℕ) : ℕ :=
  emodTime x.natAbs (2^w)+30

theorem oracleLightWordWrap_meets {lim : Limits} {P : Program}
    {entry pMod d w V fr : ℕ} {x : ℤ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some emodBody) (hd : d < lim.depth) (hw : 0 < w)
    (hpre : Emod.Pre lim (2^w) V fr) (hx : |x| ≤ (V : ℤ)) :
    Meets lim P entry d [x,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),fr] μ
      (oracleLightWordWrapTime x w)
      (fun ret out => ret = (BitVec.ofInt w x).toInt ∧ Kept μ out fr) := by
  apply Meets.of_body he
  let H : ℤ := ((2^(w-1) : ℕ) : ℤ)
  let M : ℤ := ((2^w : ℕ) : ℤ)
  have hM : M = 2*H := by
    have hw' : w-1+1 = w := by omega
    dsimp only [M,H]
    exact_mod_cast (calc
      (2 : ℕ)^w = 2^(w-1+1) := by rw [hw']
      _ = 2*2^(w-1) := pow_succ' ..)
  have hH : 0 < H := by dsimp [H]; positivity
  have hMo : 0 < M := by omega
  have hWord := hpre.word
  change 4*(V : ℤ)+4*M+16 ≤ lim.word at hWord
  have hSpace := hpre.space
  have hFree := hpre.free
  have hRem0 : 0 ≤ x%M := Int.emod_nonneg _ (by omega)
  have hRem1 : x%M < M := Int.emod_lt_of_pos _ hMo
  have hHalf : (M+1)/2 = H := by omega
  have hSigned : (BitVec.ofInt w x).toInt =
      if x%M < H then x%M else x%M-M := by
    rw [BitVec.toInt_ofInt]
    change (if x%M < (M+1)/2 then x%M else x%M-M) = _
    rw [hHalf]
  have hBounds : 0 ≤ x%(2 : ℤ)^w ∧ x%(2 : ℤ)^w < (2 : ℤ)^w ∧
      4*(V : ℤ)+4*(2 : ℤ)^w+16 ≤ lim.word := by
    simpa only [M,Nat.cast_pow,Nat.cast_ofNat] using And.intro hRem0 (And.intro hRem1 hWord)
  obtain ⟨hR0,hR1,hW⟩ := hBounds
  have hCast : M = (2 : ℤ)^w := by simp only [M,Nat.cast_pow,Nat.cast_ofNat]
  have hRemCast : x%M = x%(2 : ℤ)^w := congrArg (fun m : ℤ => x%m) hCast
  change Ends lim P d (oracleLightWordWrapBody pMod) ⟨frame [x,H,M,fr],μ⟩ _ _
  unfold oracleLightWordWrapBody oracleLightWordWrapTime
  have hMod := emod_meets (μ := μ) (d := d+1) hm hpre hx
  light_call hMod using M with rem mem hPost
  obtain ⟨hRet,hKeep⟩ := hPost
  have hRet' : rem = x%M := hRet
  subst rem
  light_if hl hh : x%M < H
  · light_skip
    exact ⟨by simpa [frame,setLocal,hSigned,hl],hKeep⟩
  · light_set (x%M-M) using M,hR0,hR1,hW,hCast,hRemCast
    exact ⟨by simpa [frame,setLocal,hSigned,hh],hKeep⟩

/-- Apply one word arithmetic instruction to the addressed cells of a
virtual machine heap. -/
def oracleLightWordArithmeticBody (pWrap : ℕ) (op : Op) : Stmt :=
  .call pWrap [.op op (M (v 1)) (M (v 2)),v 3,v 4,v 5] 6 ;;
  .store (v 0) (v 6)

def oracleLightWordArithmeticTime (op : Op) (a b : ℤ) (w : ℕ) : ℕ :=
  oracleLightWordWrapTime (op.eval a b) w+40

/-- The surrounding integer evaluation can hold any arithmetic
intermediate on two virtual words with a squared word bound. -/
theorem oracleWordArithmetic_abs_le (op : Op) {w : ℕ} (hw : 0 < w)
    (a b : BitVec w) : |op.eval a.toInt b.toInt| ≤ (((2^w : ℕ) : ℤ)^2) := by
  let H : ℤ := (2 : ℤ)^(w-1)
  let M : ℕ := 2^w
  have hH : 1 ≤ H := by dsimp [H]; exact one_le_pow₀ (by decide)
  have hM : (M : ℤ) = 2*H := by
    have he : w-1+1 = w := by omega
    dsimp only [M,H]
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_succ',he]
  have ha : |a.toInt| ≤ H := abs_le.mpr ⟨BitVec.le_toInt a,BitVec.toInt_lt.le⟩
  have hb : |b.toInt| ≤ H := abs_le.mpr ⟨BitVec.le_toInt b,BitVec.toInt_lt.le⟩
  have hSum : H+H ≤ (M : ℤ)^2 := by nlinarith only [hM,hH,sq_nonneg (H-1)]
  have hProd : H*H ≤ (M : ℤ)^2 := by nlinarith only [hM,sq_nonneg H]
  cases op
  · exact (abs_add_le ..).trans ((add_le_add ha hb).trans hSum)
  · rw [Op.eval,sub_eq_add_neg]
    exact (abs_add_le ..).trans ((add_le_add ha (by simpa only [abs_neg] using hb)).trans hSum)
  · rw [Op.eval,abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) (by omega)).trans hProd

/-- Arithmetic on signed virtual words has a linear charge in the
virtual word width, even when its intermediate product wraps. -/
theorem oracleLightWordArithmeticTime_le (op : Op) {w : ℕ} (hw : 0 < w)
    (a b : BitVec w) :
    oracleLightWordArithmeticTime op a.toInt b.toInt w ≤ 43*(w+1)+104 := by
  let M : ℕ := 2^w
  have hx : |op.eval a.toInt b.toInt| ≤ (M : ℤ)^2 := oracleWordArithmetic_abs_le op hw a b
  have hxNat : (op.eval a.toInt b.toInt).natAbs ≤ M*M := by
    exact_mod_cast (show ((op.eval a.toInt b.toInt).natAbs : ℤ) ≤ (M : ℤ)*(M : ℤ) by
      rw [Int.natCast_natAbs,← pow_two]
      exact hx)
  have hQ : (op.eval a.toInt b.toInt).natAbs/M ≤ M :=
    (Nat.div_le_div_right hxNat).trans (by
      rw [Nat.mul_div_cancel _ (by dsimp [M]; positivity)])
  have hBits : Nat.size ((op.eval a.toInt b.toInt).natAbs/M) ≤ w+1 :=
    Nat.size_le.mpr (lt_of_le_of_lt hQ (by
      dsimp only [M]
      exact Nat.pow_lt_pow_right (by decide) (by omega)))
  unfold oracleLightWordArithmeticTime oracleLightWordWrapTime emodTime emodRounds
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 43 hBits) 34) 30) 40

def oracleWordArithmetic (op : Op) {w : ℕ} (a b : BitVec w) : BitVec w :=
  match op with
  | .add => a+b
  | .sub => a-b
  | .mul => a*b

theorem oracleWordArithmetic_repr (op : Op) {w : ℕ} (a b : BitVec w) :
    BitVec.ofInt w (op.eval a.toInt b.toInt) = oracleWordArithmetic op a b := by
  cases op <;> simp [Op.eval,oracleWordArithmetic,Int.sub_eq_add_neg,
    BitVec.ofInt_add,BitVec.ofInt_mul,BitVec.ofInt_neg,BitVec.add_neg_eq_sub]

theorem oracleLightWordArithmetic_meets {lim : Limits} {P : Program}
    {entry pWrap pMod d w V fr dst lhs rhs : ℕ} {μ : ℕ → ℤ}
    (op : Op) (a b : BitVec w)
    (he : P[entry]? = some (oracleLightWordArithmeticBody pWrap op))
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some emodBody) (hd : d+1 < lim.depth) (hw : 0 < w)
    (hpre : Emod.Pre lim (2^w) V fr)
    (hDst : dst < fr) (hL : lhs < fr) (hR : rhs < fr)
    (ha : μ lhs = a.toInt) (hb : μ rhs = b.toInt)
    (hx : |op.eval a.toInt b.toInt| ≤ (V : ℤ)) :
    Meets lim P entry d [dst,lhs,rhs,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),fr] μ
      (oracleLightWordArithmeticTime op a.toInt b.toInt w)
      (fun _ out => out dst = (oracleWordArithmetic op a b).toInt ∧
        KeptBut μ out fr dst 1) := by
  apply Meets.of_body he
  unfold oracleLightWordArithmeticBody oracleLightWordArithmeticTime
  let x := op.eval a.toInt b.toInt
  let M : ℤ := ((2^w : ℕ) : ℤ)
  let H : ℤ := ((2^(w-1) : ℕ) : ℤ)
  have hWord := hpre.word
  change 4*(V : ℤ)+4*M+16 ≤ lim.word at hWord
  have hSpace := hpre.space
  have hFree := hpre.free
  have hHalf : H ≤ M := Nat.cast_le.2 (Nat.pow_le_pow_right (by decide) (by omega))
  have hM0 : 0 < M := by dsimp [M]; positivity
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hM1 : (2 : ℤ)^w = M := by simp only [M,Nat.cast_pow,Nat.cast_ofNat]
  have hH1 : (2 : ℤ)^(w-1) = H := by simp only [H,Nat.cast_pow,Nat.cast_ofNat]
  have hMod := oracleLightWordWrap_meets (μ := μ) (d := d+1)
    hWrap hm hd hw hpre hx
  light_head
  refine Ends.callToThen hMod ?_ ?_ (by omega) (by light_time)
  · rintro ret mem hPost
    obtain ⟨hRet,hKeep⟩ := hPost
    rw [oracleWordArithmetic_repr] at hRet
    have hRetFit : |ret| ≤ lim.word := by
      have hlu := BitVec.toInt_lt (x := oracleWordArithmetic op a b)
      have hll := BitVec.le_toInt (oracleWordArithmetic op a b)
      rw [hRet,abs_le]
      omega
    light_store dst ret
    refine ⟨by change Function.update mem dst ret dst = _; rwa [Function.update_self],?_⟩
    intro i ⟨hi,hOutside⟩
    change Function.update mem dst ret i = μ i
    rw [Function.update_of_ne (by omega),hKeep i hi]
  · constructor
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · change (True ∧ lim.Addr (lhs : ℤ)) ∧ (True ∧ lim.Addr (rhs : ℤ)) ∧
          |op.eval (μ lhs) (μ rhs)| ≤ lim.word
        rw [ha,hb]
        exact ⟨⟨trivial,by light_side⟩,⟨trivial,by light_side⟩,hx.trans (by omega)⟩
      · trivial
      · trivial
      · trivial
    · change [op.eval (μ lhs) (μ rhs),H,M,(fr : ℤ)] = _
      rw [ha,hb]

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Shift each signed virtual address into the nonnegative Light heap. -/
def oracleWordAddress (bias : ℕ) (z : ℤ) : ℕ :=
  ((bias : ℤ)+z).toNat

theorem oracleWordAddress_cast {bias : ℕ} {z : ℤ} (hz : -(bias : ℤ) ≤ z) :
    (oracleWordAddress bias z : ℤ) = (bias : ℤ)+z :=
  Int.toNat_of_nonneg (by omega)

theorem oracleWordAddress_inj {bias : ℕ} {x y : ℤ}
    (hx : -(bias : ℤ) ≤ x) (hy : -(bias : ℤ) ≤ y)
    (he : oracleWordAddress bias x = oracleWordAddress bias y) : x = y := by
  have h := congrArg (fun v : ℕ => (v : ℤ)) he
  rw [oracleWordAddress_cast hx,oracleWordAddress_cast hy] at h
  omega

/-- The relation only commits to cells written before they can be read. -/
def OracleWordTrackedHeap {w : ℕ} (bias lower bound : ℕ) (initialized : Set ℤ)
    (μ : ℕ → ℤ) (m : ℤ → BitVec w) : Prop :=
  ∀ z, -(bias : ℤ) ≤ z → oracleWordAddress bias z < bound →
    lower ≤ oracleWordAddress bias z → z ∈ initialized →
    μ (oracleWordAddress bias z) = (m z).toInt

def OracleWordHeap {w : ℕ} (bias lower bound : ℕ) (μ : ℕ → ℤ)
    (m : ℤ → BitVec w) : Prop :=
  ∀ z, -(bias : ℤ) ≤ z → oracleWordAddress bias z < bound → lower ≤ oracleWordAddress bias z →
    μ (oracleWordAddress bias z) = (m z).toInt



theorem OracleWordTrackedHeap.store {w bias lower bound : ℕ} {μ ν : ℕ → ℤ}
    {m : ℤ → BitVec w} {initialized : Set ℤ}
    {z : ℤ} (hHeap : OracleWordTrackedHeap bias lower bound initialized μ m)
    (hz : -(bias : ℤ) ≤ z) (word : BitVec w)
    (hWrite : ν (oracleWordAddress bias z) = word.toInt)
    (hKeep : KeptBut μ ν bound (oracleWordAddress bias z) 1) :
    OracleWordTrackedHeap bias lower bound (insert z initialized) ν (Function.update m z word) := by
  intro a ha hab hal hInit
  by_cases he : a = z
  · subst a
    simpa only [Function.update_self] using hWrite
  · have hne : oracleWordAddress bias a ≠ oracleWordAddress bias z :=
      fun h => he (oracleWordAddress_inj ha hz h)
    have hInit' : a ∈ initialized := by simpa [he] using hInit
    rw [Function.update_of_ne he]
    exact (hKeep _ ⟨hab,by have := hne; unfold Outside; omega⟩).trans (hHeap a ha hab hal hInit')


theorem oracleWordStore_kept {μ ν : ℕ → ℤ} {lower bound dst : ℕ}
    (hLower : lower ≤ dst) (hBound : dst < bound)
    (hKeep : KeptBut μ ν bound dst 1) : Kept μ ν lower := by
  intro i hi
  exact hKeep i ⟨by omega,by unfold Outside; omega⟩

/-- Read through a signed pointer stored in a virtual heap cell. -/
def oracleLightWordLoadBody : Stmt :=
  .store (v 0) (M (v 2 +' M (v 1)))

/-- Write through a signed pointer stored in a virtual heap cell. -/
def oracleLightWordStoreBody : Stmt :=
  .store (v 2 +' M (v 0)) (M (v 1))

def oracleLightWordOneBody : Stmt :=
  .store (v 0) (k 1)

def oracleLightWordZeroBody : Stmt :=
  .store (v 0) (k 0)

def oracleLightWordBranchBody : Stmt :=
  .ite (M (v 0) <' k 0) (.set 0 (v 1)) (.set 0 (v 2))

private theorem oracleWordStoreFrame {μ : ℕ → ℤ} {dst bound : ℕ} {value : ℤ} :
    KeptBut μ (Function.update μ dst value) bound dst 1 := by
  intro i ⟨_,hi⟩
  exact Function.update_of_ne (by unfold Outside at hi; omega) _ _

theorem oracleLightWordLoad_meets {lim : Limits} {P : Program}
    {entry d dst cell bias bound : ℕ} {μ : ℕ → ℤ} {address value : ℤ}
    (he : P[entry]? = some oracleLightWordLoadBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) (hCell : cell < bound)
    (ha : -(bias : ℤ) ≤ address) (hAddr : oracleWordAddress bias address < bound)
    (hPointer : μ cell = address)
    (hValue : μ (oracleWordAddress bias address) = value) :
    Meets lim P entry d [dst,cell,bias] μ 12 fun _ out =>
      out dst = value ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordLoadBody
  have ha' := oracleWordAddress_cast ha
  have hav : ((bias : ℤ)+address).toNat = oracleWordAddress bias address := rfl
  have hVal : μ (((bias : ℤ)+address).toNat) = value := hav ▸ hValue
  light_store dst value using hPointer,hVal
  exact ⟨Function.update_self .., oracleWordStoreFrame⟩

theorem oracleLightWordStore_meets {lim : Limits} {P : Program}
    {entry d ptr src bias bound : ℕ} {μ : ℕ → ℤ} {address value : ℤ}
    (he : P[entry]? = some oracleLightWordStoreBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hPtr : ptr < bound) (hSrc : src < bound)
    (ha : -(bias : ℤ) ≤ address) (hAddr : oracleWordAddress bias address < bound)
    (hPointer : μ ptr = address) (hValue : μ src = value) :
    Meets lim P entry d [ptr,src,bias] μ 12 fun _ out =>
      out (oracleWordAddress bias address) = value ∧
        KeptBut μ out bound (oracleWordAddress bias address) 1 := by
  apply Meets.of_body he
  unfold oracleLightWordStoreBody
  have ha' := oracleWordAddress_cast ha
  light_store (oracleWordAddress bias address) value using hPointer,hValue,ha'
  exact ⟨Function.update_self .., oracleWordStoreFrame⟩

theorem oracleLightWordOne_meets {lim : Limits} {P : Program}
    {entry d dst bound : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordOneBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) :
    Meets lim P entry d [dst] μ 3 fun _ out =>
      out dst = 1 ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordOneBody
  light_store dst (1 : ℤ)
  exact ⟨Function.update_self ..,oracleWordStoreFrame⟩

theorem oracleLightWordZero_meets {lim : Limits} {P : Program}
    {entry d dst bound : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordZeroBody)
    (hWords : (lim.space : ℤ) ≤ lim.word)
    (hBound : bound ≤ lim.space) (hDst : dst < bound) :
    Meets lim P entry d [dst] μ 3 fun _ out =>
      out dst = 0 ∧ KeptBut μ out bound dst 1 := by
  apply Meets.of_body he
  unfold oracleLightWordZeroBody
  light_store dst (0 : ℤ)
  exact ⟨Function.update_self ..,oracleWordStoreFrame⟩

theorem oracleLightWordBranch_meets {lim : Limits} {P : Program}
    {entry d cell jump next : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleLightWordBranchBody)
    (hCell : cell < lim.space)
    (hOne : 1 ≤ lim.word) :
    Meets lim P entry d [cell,jump,next] μ 8 fun ret out =>
      ret = (if μ cell < 0 then (jump : ℤ) else next) ∧ out = μ := by
  apply Meets.of_body he
  unfold oracleLightWordBranchBody
  light_if hNeg hPos : μ cell < 0
  · light_set (jump : ℤ)
    exact ⟨by simp [frame,setLocal,hNeg],rfl⟩
  · light_set (next : ℤ)
    exact ⟨by simp [frame,setLocal,hPos],rfl⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam

structure OracleWordProcedures where
  one : ℕ
  arithmetic : Op → ℕ
  load : ℕ
  store : ℕ
  branch : ℕ
  wrap : ℕ
  mod : ℕ
  zero : ℕ

def OracleWordProcedures.Linked (p : OracleWordProcedures) (P : Program) : Prop :=
  P[p.one]? = some oracleLightWordOneBody ∧
  (∀ op, P[p.arithmetic op]? = some (oracleLightWordArithmeticBody p.wrap op)) ∧
  P[p.load]? = some oracleLightWordLoadBody ∧
  P[p.store]? = some oracleLightWordStoreBody ∧
  P[p.branch]? = some oracleLightWordBranchBody ∧
  P[p.wrap]? = some (oracleLightWordWrapBody p.mod) ∧
  P[p.mod]? = some Light.emodBody ∧
  P[p.zero]? = some oracleLightWordZeroBody

def OracleWordAddressValid (bias lower bound : ℕ) (a : ℤ) : Prop :=
  -(bias : ℤ) ≤ a ∧ oracleWordAddress bias a < bound ∧ lower ≤ oracleWordAddress bias a

def oracleWordArithmeticArgs (bias bound w : ℕ) (i j k : ℤ) : List ℤ :=
  [oracleWordAddress bias i,oracleWordAddress bias j,oracleWordAddress bias k,
    ((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ),bound]

def OracleWordInstructionSafe {w : ℕ} (bias lower bound V : ℕ) (m : ℤ → BitVec w) :
    EndStatement.Instr → Prop
  | .one i => OracleWordAddressValid bias lower bound i
  | .add i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.add.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .sub i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.sub.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .mul i j k => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound k ∧ |Light.Op.mul.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)
  | .load i j => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound (m j).toInt
  | .store i j => OracleWordAddressValid bias lower bound i ∧ OracleWordAddressValid bias lower bound j ∧
      OracleWordAddressValid bias lower bound (m i).toInt
  | .bltz i _ => OracleWordAddressValid bias lower bound i
  | .accept | .reject => False

/-- Decode the procedure and operands of one nonhalting raw instruction.
The boolean marks the only instruction whose procedure returns a PC. -/
def oracleWordInstructionCall (p : OracleWordProcedures) (bias bound w pc : ℕ) :
    EndStatement.Instr → Option (ℕ × List ℤ × Bool)
  | .one i => some (p.one,[oracleWordAddress bias i],false)
  | .add i j k => some (p.arithmetic .add,oracleWordArithmeticArgs bias bound w i j k,false)
  | .sub i j k =>
    if j = k then some (p.zero,[oracleWordAddress bias i],false)
    else some (p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false)
  | .mul i j k => some (p.arithmetic .mul,oracleWordArithmeticArgs bias bound w i j k,false)
  | .load i j => some (p.load,[oracleWordAddress bias i,oracleWordAddress bias j,bias],false)
  | .store i j => some (p.store,[oracleWordAddress bias i,oracleWordAddress bias j,bias],false)
  | .bltz i jump => some (p.branch,[oracleWordAddress bias i,jump,((pc+1 : ℕ) : ℤ)],true)
  | .accept | .reject => none

/-- Raw operands whose existing values must be present before the step. -/
def OracleWordReadsInitialized {w : ℕ} (m : ℤ → BitVec w) (initialized : Set ℤ) :
    EndStatement.Instr → Prop
  | .add _ j k | .mul _ j k => j ∈ initialized ∧ k ∈ initialized
  | .sub _ j k => j = k ∨ (j ∈ initialized ∧ k ∈ initialized)
  | .load _ j => j ∈ initialized ∧ (m j).toInt ∈ initialized
  | .store i j => i ∈ initialized ∧ j ∈ initialized
  | .bltz i _ => i ∈ initialized
  | .one _ | .accept | .reject => True

/-- A write initializes the destination even if its old value was absent. -/
def oracleWordInitializedAfter {w : ℕ} (m : ℤ → BitVec w) (initialized : Set ℤ) :
    EndStatement.Instr → Set ℤ
  | .one i | .add i _ _ | .sub i _ _ | .mul i _ _ | .load i _ => insert i initialized
  | .store i _ => insert (m i).toInt initialized
  | .bltz .. | .accept | .reject => initialized

private theorem oracleWordArithmeticTransition {lim : Limits} {P : Program}
    {entry pWrap pMod d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {m : ℤ → BitVec w}
    {i j k : ℤ} {initialized : Set ℤ} (op : Op)
    (he : P[entry]? = some (oracleLightWordArithmeticBody pWrap op))
    (hWrap : P[pWrap]? = some (oracleLightWordWrapBody pMod))
    (hm : P[pMod]? = some Light.emodBody)
    (hd : d+1 < lim.depth) (hw : 0 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ m)
    (hRead : j ∈ initialized ∧ k ∈ initialized)
    (hi : OracleWordAddressValid bias lower bound i) (hj : OracleWordAddressValid bias lower bound j)
    (hk : OracleWordAddressValid bias lower bound k) (hV : |op.eval (m j).toInt (m k).toInt| ≤ (V : ℤ)) :
    Meets lim P entry d (oracleWordArithmeticArgs bias bound w i j k) μ (43*(w+1)+104)
      (fun _ out => OracleWordTrackedHeap bias lower bound (insert i initialized) out (Function.update m i (oracleWordArithmetic op (m j) (m k))) ∧
        Kept μ out lower) := by
  apply (oracleLightWordArithmetic_meets (μ := μ) op (m j) (m k) he hWrap hm hd hw hpre hi.2.1 hj.2.1 hk.2.1
    (hHeap j hj.1 hj.2.1 hj.2.2 hRead.1) (hHeap k hk.1 hk.2.1 hk.2.2 hRead.2) hV).mono (oracleLightWordArithmeticTime_le op hw _ _)
  rintro _ out ⟨hWrite,hKeep⟩
  exact ⟨hHeap.store hi.1 _ hWrite hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep⟩

/-- A decoded Light call implements one step of the raw semantics and
re-establishes the signed heap relation on every address in the arena. -/
theorem oracleWordTrackedInstructionStep_meets {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : Cfg w} {initialized : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+1 < lim.depth) (hw : 1 < w) (hpre : Light.Emod.Pre lim (2^w) V bound)
    (hOne : 1 ≤ lim.word) (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ entry args isBranch next,
      oracleWordInstructionCall p bias bound w c.pc (raw.getD c.pc .reject) =
        some (entry,args,isBranch) ∧ step raw c = .inl next ∧
      Meets lim P entry d args μ (43*(w+1)+104) (fun ret out =>
        OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out next.mem ∧
        Kept μ out lower ∧
          (if isBranch then ret = (next.pc : ℤ) else next.pc = c.pc+1)) := by
  obtain ⟨hOneEntry,hArith,hLoad,hStore,hBranch,hWrap,hMod,hZeroEntry⟩ := hLink
  have hBound : bound ≤ lim.space := hpre.free.trans' (Nat.le_add_right ..)
  cases hI : raw.getD c.pc .reject with
  | accept | reject => simp only [hI,OracleWordInstructionSafe] at hSafe
  | one i =>
    have hi : OracleWordAddressValid bias lower bound i := by
      simpa only [hI,OracleWordInstructionSafe] using hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i 1⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordOne_meets (μ := μ) hOneEntry hpre.space hBound hi.2.1).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hi.1 1 (by simpa [BitVec.toInt_one hw] using hWrite) hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
  | add i j k | mul i j k =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hk,hV⟩ := hSafe
    let op : Op := match raw.getD c.pc .reject with
      | .sub .. => .sub
      | .mul .. => .mul
      | _ => .add
    have hV' : |op.eval (c.mem j).toInt (c.mem k).toInt| ≤ (V : ℤ) := by
      dsimp only [op]
      rw [hI]
      exact hV
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i (oracleWordArithmetic op (c.mem j) (c.mem k))⟩,rfl,?_,?_⟩
    · simp only [step,hI,op,oracleWordArithmetic,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    have h := oracleWordArithmeticTransition op (hArith op) hWrap hMod hd (by omega) hpre hHeap hRead hi hj hk hV'
    simp only [op,hI] at h
    apply h.mono le_rfl
    rintro _ out ⟨h,hKeep⟩
    exact ⟨by simpa only [op,hI,oracleWordInitializedAfter] using h,hKeep,rfl⟩
  | sub i j k =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    obtain ⟨hi,hj,hk,hV⟩ := hSafe
    by_cases he : j = k
    · subst k
      refine ⟨p.zero,[oracleWordAddress bias i],false,⟨c.pc+1,Function.update c.mem i 0⟩,
        by simp [oracleWordInstructionCall],?_,?_⟩
      · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
        funext z
        rw [Function.update_apply,BitVec.sub_self]
        rfl
      apply (oracleLightWordZero_meets (μ := μ) hZeroEntry hpre.space hBound hi.2.1).mono (by omega)
      rintro _ out ⟨hWrite,hKeep⟩
      exact ⟨hHeap.store hi.1 0 (by simpa using hWrite) hKeep,
        oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
    · have hRead' : j ∈ initialized ∧ k ∈ initialized := by
        simpa only [hI,OracleWordReadsInitialized,he,false_or] using hRead
      refine ⟨p.arithmetic .sub,oracleWordArithmeticArgs bias bound w i j k,false,
        ⟨c.pc+1,Function.update c.mem i (oracleWordArithmetic .sub (c.mem j) (c.mem k))⟩,
        by simp [oracleWordInstructionCall,he],?_,?_⟩
      · simp only [step,hI,oracleWordArithmetic,Sum.inl.injEq,Cfg.mk.injEq,true_and]
        funext z
        rw [Function.update_apply]
      have h := oracleWordArithmeticTransition .sub (hArith .sub) hWrap hMod hd
        (by omega) hpre hHeap hRead' hi hj hk hV
      exact h.mono le_rfl (fun _ _ ⟨hOut,hKeep⟩ => ⟨hOut,hKeep,rfl⟩)
  | load i j =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hPtr⟩ := hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem i (c.mem (c.mem j).toInt)⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordLoad_meets hLoad hpre.space hBound hi.2.1 hj.2.1 hPtr.1 hPtr.2.1
      (hHeap j hj.1 hj.2.1 hj.2.2 hRead.1) (hHeap _ hPtr.1 hPtr.2.1 hPtr.2.2 hRead.2)).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hi.1 _ hWrite hKeep,oracleWordStore_kept hi.2.2 hi.2.1 hKeep,rfl⟩
  | store i j =>
    simp only [hI,OracleWordInstructionSafe] at hSafe
    simp only [hI,OracleWordReadsInitialized] at hRead
    obtain ⟨hi,hj,hPtr⟩ := hSafe
    refine ⟨_,_,_,⟨c.pc+1,Function.update c.mem (c.mem i).toInt (c.mem j)⟩,rfl,?_,?_⟩
    · simp only [step,hI,Sum.inl.injEq,Cfg.mk.injEq,true_and]
      funext z
      rw [Function.update_apply]
    apply (oracleLightWordStore_meets hStore hpre.space hBound hi.2.1 hj.2.1 hPtr.1 hPtr.2.1
      (hHeap i hi.1 hi.2.1 hi.2.2 hRead.1) (hHeap j hj.1 hj.2.1 hj.2.2 hRead.2)).mono (by omega)
    rintro _ out ⟨hWrite,hKeep⟩
    exact ⟨hHeap.store hPtr.1 _ hWrite hKeep,oracleWordStore_kept hPtr.2.2 hPtr.2.1 hKeep,rfl⟩
  | bltz i jump =>
    simp only [hI,OracleWordReadsInitialized] at hRead
    have hi : OracleWordAddressValid bias lower bound i := by
      simpa only [hI,OracleWordInstructionSafe] using hSafe
    refine ⟨_,_,_,⟨if (c.mem i).toInt < 0 then jump else c.pc+1,c.mem⟩,rfl,?_,?_⟩
    · simp only [step,hI]
    apply (oracleLightWordBranch_meets (μ := μ) hBranch (hi.2.1.trans_le hBound) hOne).mono (by omega)
    rintro ret _ ⟨hRet,rfl⟩
    refine ⟨hHeap,fun _ _ => rfl,?_⟩
    rw [hRet,hHeap i hi.1 hi.2.1 hi.2.2 hRead]
    change (if (c.mem i).toInt < 0 then (jump : ℤ) else (c.pc+1 : ℕ)) =
      ((if (c.mem i).toInt < 0 then jump else c.pc+1 : ℕ) : ℤ)
    by_cases ht : (c.mem i).toInt < 0 <;> simp only [ht,ite_true,ite_false]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Select a statement from a fixed instruction table by the value of
local zero. Each unsuccessful test leaves the machine state unchanged. -/
def oracleLightWordDispatch (base : ℕ) : List Stmt → Stmt
  | [] => .skip
  | handler :: rest =>
      .ite (.eq (v 0) (k base)) handler (oracleLightWordDispatch (base+1) rest)

theorem oracleLightWordDispatch_ends {lim : Limits} {P : Program} {d T : ℕ}
    {state : State} {Q : State → Prop} (handlers : List Stmt) {base pc : ℕ}
    (hpc : state.loc 0 = (pc : ℤ)) (hbase : base ≤ pc)
    (hIndex : pc < base+handlers.length)
    (hWord : ((base+handlers.length : ℕ) : ℤ) ≤ lim.word)
    (hHandler : Ends lim P d (handlers.getD (pc-base) .skip) state T Q) :
    Ends lim P d (oracleLightWordDispatch base handlers) state (T+4*handlers.length) Q := by
  induction handlers generalizing base with
  | nil => simp at hIndex; omega
  | cons handler rest ih =>
    rw [oracleLightWordDispatch]
    have hSafe : (Cond.eq (v 0) (k base)).Safe lim state := by
      change True ∧ (base : ℤ) ≤ lim.word
      push_cast at hWord
      exact ⟨trivial,by omega⟩
    refine Ends.ite (T+4*rest.length) hSafe ?_ ?_ (by
      change 4+(T+4*rest.length) ≤ T+4*(rest.length+1)
      omega)
    · intro ht
      change state.loc 0 = (base : ℤ) at ht
      rw [hpc] at ht
      have hp : pc = base := by exact_mod_cast ht
      subst pc
      have h := hHandler
      simp only [Nat.sub_self,List.getD_eq_getElem?_getD,List.getElem?_cons_zero,Option.getD_some] at h
      exact h.mono (by omega) (fun _ h => h)
    · intro hf
      change ¬ state.loc 0 = (base : ℤ) at hf
      rw [hpc] at hf
      have hNext : base+1 ≤ pc := by omega
      have hOffset : pc-base = (pc-(base+1))+1 := by omega
      have hTail : Ends lim P d (rest.getD (pc-(base+1)) .skip) state T Q := by
        rw [hOffset] at hHandler
        exact hHandler
      exact ih hNext (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hIndex)
        (by simpa only [List.length_cons,Nat.add_assoc,Nat.add_comm 1] using hWord) hTail

/-- The handler locals contain the program counter, heap bias, scratch
boundary, signed half range, and modulus, in that order. -/
def oracleLightWordHandlerLocals (pc bias bound w : ℕ) : List ℤ :=
  [pc,bias,bound,((2^(w-1) : ℕ) : ℤ),((2^w : ℕ) : ℤ)]

def oracleLightWordAddressExpr (z : ℤ) : Expr :=
  if 0 ≤ z then v 1 +' k z.natAbs else v 1 -' k z.natAbs

private theorem oracleLightWordAddressExpr_correct {lim : Limits} {μ : ℕ → ℤ}
    {pc bias lower bound w : ℕ} {z : ℤ}
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hz : OracleWordAddressValid bias lower bound z) :
    let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
    (oracleLightWordAddressExpr z).Safe lim σ ∧
      (oracleLightWordAddressExpr z).val σ = (oracleWordAddress bias z : ℤ) := by
  intro σ
  obtain ⟨hz₁,hz₂,_⟩ := hz
  have hAddr := oracleWordAddress_cast hz₁
  have hAddrWord : (oracleWordAddress bias z : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hz₂.le).trans hBound
  have hBiasVal : (v 1).val σ = (bias : ℤ) := rfl
  have hAddr0 : 0 ≤ (bias : ℤ)+z := by omega
  have hNatAbs := Int.natCast_natAbs z
  by_cases hSign : 0 ≤ z
  · rw [oracleLightWordAddressExpr,if_pos hSign]
    change (True ∧ (z.natAbs : ℤ) ≤ lim.word ∧
      |(v 1).val σ+(z.natAbs : ℤ)| ≤ lim.word) ∧
      (v 1).val σ+(z.natAbs : ℤ) = (oracleWordAddress bias z : ℤ)
    rw [hBiasVal,hNatAbs,abs_of_nonneg hSign,abs_of_nonneg hAddr0]
    exact ⟨⟨trivial,by omega,by omega⟩,hAddr.symm⟩
  · rw [oracleLightWordAddressExpr,if_neg hSign]
    change (True ∧ (z.natAbs : ℤ) ≤ lim.word ∧
      |(v 1).val σ-(z.natAbs : ℤ)| ≤ lim.word) ∧
      (v 1).val σ-(z.natAbs : ℤ) = (oracleWordAddress bias z : ℤ)
    rw [hBiasVal,hNatAbs,abs_of_neg (by omega : z < 0),sub_neg_eq_add,abs_of_nonneg hAddr0]
    exact ⟨⟨trivial,by omega,by omega⟩,hAddr.symm⟩

def oracleLightWordArithmeticExprs (i j k : ℤ) : List Expr :=
  [oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,oracleLightWordAddressExpr k,
    v 3,v 4,v 2]

/-- Emit the call operands as Light expressions. The bias and word
width remain runtime parameters of the generated program. -/
def oracleLightWordInstructionExprs (p : OracleWordProcedures) :
    EndStatement.Instr → Option (ℕ × List Expr × Bool)
  | .one i => some (p.one,[oracleLightWordAddressExpr i],false)
  | .add i j k => some (p.arithmetic .add,oracleLightWordArithmeticExprs i j k,false)
  | .sub i j k =>
    if j = k then some (p.zero,[oracleLightWordAddressExpr i],false)
    else some (p.arithmetic .sub,oracleLightWordArithmeticExprs i j k,false)
  | .mul i j k => some (p.arithmetic .mul,oracleLightWordArithmeticExprs i j k,false)
  | .load i j => some (p.load,[oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1],false)
  | .store i j => some (p.store,[oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1],false)
  | .bltz i jump => some (p.branch,[oracleLightWordAddressExpr i,k jump,v 0 +' k 1],true)
  | .accept | .reject => none

theorem oracleLightWordInstructionExprs_correct {lim : Limits} {μ : ℕ → ℤ}
    {pc bias lower bound w V entry : ℕ} {m : ℤ → BitVec w}
    {isBranch : Bool} {vals : List ℤ} {instr : EndStatement.Instr}
    (p : OracleWordProcedures)
    (hBias : (bias : ℤ) ≤ lim.word) (hBound : (bound : ℤ) ≤ lim.word)
    (hPC : ((pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, instr = .bltz i target → (target : ℤ) ≤ lim.word)
    (hSafe : OracleWordInstructionSafe bias lower bound V m instr)
    (hCall : oracleWordInstructionCall p bias bound w pc instr = some (entry,vals,isBranch)) :
    ∃ args, oracleLightWordInstructionExprs p instr = some (entry,args,isBranch) ∧
      let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
      (∀ e ∈ args, e.Safe lim σ) ∧ args.map (·.val σ) = vals := by
  let σ : State := ⟨frame (oracleLightWordHandlerLocals pc bias bound w),μ⟩
  have addr (z : ℤ) (hz : OracleWordAddressValid bias lower bound z) :
      (oracleLightWordAddressExpr z).Safe lim σ ∧
        (oracleLightWordAddressExpr z).val σ = (oracleWordAddress bias z : ℤ) :=
    oracleLightWordAddressExpr_correct hBias hBound hz
  cases instr with
  | accept | reject => cases hCall
  | one i =>
    cases hCall
    have hi := addr i hSafe
    exact ⟨_,rfl,by simpa only [List.mem_singleton,forall_eq] using hi.1,by
      change [(oracleLightWordAddressExpr i).val σ] = _
      rw [hi.2]⟩
  | add i j k | mul i j k =>
    cases hCall
    obtain ⟨hi,hj,hk,_⟩ := hSafe
    have i' := addr i hi
    have j' := addr j hj
    have k' := addr k hk
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [oracleLightWordArithmeticExprs,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl
      · exact i'.1
      · exact j'.1
      · exact k'.1
      · trivial
      · trivial
      · trivial
    · change (oracleLightWordArithmeticExprs i j k).map (·.val σ) = _
      simp only [oracleLightWordArithmeticExprs,oracleWordArithmeticArgs,List.map_cons,List.map_nil,
        i'.2,j'.2,k'.2]
      rfl
  | sub i j k =>
    by_cases h : j = k
    · simp only [oracleWordInstructionCall,h,if_true] at hCall
      obtain ⟨⟩ := hCall
      have hi := addr i hSafe.1
      exact ⟨[oracleLightWordAddressExpr i],by simp [oracleLightWordInstructionExprs,h],
        by simpa only [List.mem_singleton,forall_eq] using hi.1,by
          change [(oracleLightWordAddressExpr i).val σ] = _
          rw [hi.2]⟩
    · simp only [oracleWordInstructionCall,h,if_false] at hCall
      obtain ⟨⟩ := hCall
      obtain ⟨hi,hj,hk,_⟩ := hSafe
      have i' := addr i hi
      have j' := addr j hj
      have k' := addr k hk
      refine ⟨oracleLightWordArithmeticExprs i j k,by simp [oracleLightWordInstructionExprs,h],?_,?_⟩
      · intro e he
        simp only [oracleLightWordArithmeticExprs,List.mem_cons,List.not_mem_nil,or_false] at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl
        · exact i'.1
        · exact j'.1
        · exact k'.1
        · trivial
        · trivial
        · trivial
      · change (oracleLightWordArithmeticExprs i j k).map (·.val σ) = _
        simp only [oracleLightWordArithmeticExprs,oracleWordArithmeticArgs,List.map_cons,List.map_nil,
          i'.2,j'.2,k'.2]
        rfl
  | load i j | store i j =>
    cases hCall
    obtain ⟨hi,hj,_⟩ := hSafe
    have i' := addr i hi
    have j' := addr j hj
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact i'.1
      · exact j'.1
      · trivial
    · change [oracleLightWordAddressExpr i,oracleLightWordAddressExpr j,v 1].map (·.val σ) = _
      simp only [List.map_cons,List.map_nil,i'.2,j'.2]
      rfl
  | bltz i jump =>
    cases hCall
    have hi := addr i hSafe
    refine ⟨_,rfl,?_,?_⟩
    · intro e he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl
      · exact hi.1
      · exact hJump i jump rfl
      · change True ∧ (1 : ℤ) ≤ lim.word ∧ |(pc : ℤ)+1| ≤ lim.word
        push_cast at hPC
        exact ⟨trivial,by omega,by rwa [abs_of_nonneg (by positivity)]⟩
    · change [oracleLightWordAddressExpr i,k jump,v 0 +' k 1].map (·.val σ) = _
      simp only [List.map_cons,List.map_nil,hi.2]
      exact congrArg (fun x : ℤ => [(oracleWordAddress bias i : ℤ),jump,x])
        (Int.natCast_add pc 1).symm

def oracleLightWordHandler (p : OracleWordProcedures) (instr : EndStatement.Instr) : Stmt :=
  match oracleLightWordInstructionExprs p instr with
  | none => .skip
  | some (entry,args,isBranch) =>
    .call entry args 5 ;; .set 0 (if isBranch then v 5 else v 0 +' k 1)

private theorem oracleLightWordInstructionExprs_cost {p : OracleWordProcedures}
    {instr : EndStatement.Instr} {entry : ℕ} {args : List Expr} {flag : Bool}
    (he : oracleLightWordInstructionExprs p instr = some (entry,args,flag)) :
    (args.map Expr.cost).sum ≤ 15 := by
  have ha (i : ℤ) : (oracleLightWordAddressExpr i).cost = 3 := by
    unfold oracleLightWordAddressExpr
    split <;> rfl
  cases instr
  case sub i j k =>
    by_cases h : j = k
    · simp only [oracleLightWordInstructionExprs,if_pos h] at he
      cases he
      simp [ha,Expr.cost]
    · simp only [oracleLightWordInstructionExprs,if_neg h] at he
      cases he
      simp [oracleLightWordArithmeticExprs,ha,Expr.cost]
  all_goals
    cases he <;> simp [oracleLightWordArithmeticExprs,ha,Expr.cost]

theorem oracleLightWordTrackedHandler_ends {lim : Limits} {P : Program} {raw : List EndStatement.Instr}
    {d w V bias lower bound : ℕ} {μ : ℕ → ℤ} {c : ThreeSumApsp.WordRam.Cfg w} {initialized : Set ℤ}
    (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+2 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ next, ThreeSumApsp.WordRam.step raw c = .inl next ∧
      Ends lim P d (oracleLightWordHandler p (raw.getD c.pc .reject))
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩ (43*(w+1)+129)
      (fun out => OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out.mem next.mem ∧ Kept μ out.mem lower ∧
        ∃ tmp : ℤ, out.loc = frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [tmp])) := by
  have hOne : 1 ≤ lim.word := by push_cast at hPC; omega
  have hBound : (bound : ℤ) ≤ lim.word := by
    have h := hpre.free
    exact (Int.ofNat_le.mpr (by omega)).trans hpre.space
  obtain ⟨entry,vals,flag,next,hCall,hStep,hMeets⟩ :=
    oracleWordTrackedInstructionStep_meets (d := d+1) p hLink hd hw hpre hOne hHeap hRead hSafe
  obtain ⟨args,hExpr,hReady⟩ :=
    oracleLightWordInstructionExprs_correct p hBias hBound hPC hJump hSafe hCall
  have hCost := oracleLightWordInstructionExprs_cost hExpr
  refine ⟨next,hStep,?_⟩
  rw [oracleLightWordHandler,hExpr]
  simp only
  refine Ends.callToThen hMeets ?_ hReady (by omega) (by omega)
  rintro ret mem ⟨hMem,hKeep,hNext⟩
  cases flag
  · simp only [Bool.false_eq_true,ite_false] at hNext ⊢
    light_set ((c.pc : ℤ)+1) using oracleLightWordHandlerLocals
    refine ⟨hMem,hKeep,ret,?_⟩
    rw [hNext]
    simp [oracleLightWordHandlerLocals,setLocal]
  · simp only [ite_true] at hNext ⊢
    light_set ret using oracleLightWordHandlerLocals
    exact ⟨hMem,hKeep,ret,by simp [oracleLightWordHandlerLocals,setLocal,hNext]⟩

def oracleLightWordDispatchBody (p : OracleWordProcedures) (raw : List EndStatement.Instr) : Stmt :=
  oracleLightWordDispatch 0 (raw.map (oracleLightWordHandler p))

/-- The generated dispatcher runs the selected handler, with the cost
of the fixed dispatch table charged explicitly. -/
theorem oracleLightWordTrackedDispatchBody_ends {lim : Limits} {P : Program}
    {raw : List EndStatement.Instr} {d w V bias lower bound : ℕ} {μ : ℕ → ℤ}
    {c : ThreeSumApsp.WordRam.Cfg w} {initialized : Set ℤ} (p : OracleWordProcedures) (hLink : p.Linked P)
    (hd : d+2 < lim.depth) (hw : 1 < w) (hpre : Emod.Pre lim (2^w) V bound)
    (hBias : (bias : ℤ) ≤ lim.word) (hCode : (raw.length : ℤ) ≤ lim.word)
    (hIdx : c.pc < raw.length)
    (hJump : ∀ i target, raw.getD c.pc .reject = .bltz i target → (target : ℤ) ≤ lim.word)
    (hHeap : OracleWordTrackedHeap bias lower bound initialized μ c.mem)
    (hRead : OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject))
    (hSafe : OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject)) :
    ∃ next, ThreeSumApsp.WordRam.step raw c = .inl next ∧
      Ends lim P d (oracleLightWordDispatchBody p raw)
        ⟨frame (oracleLightWordHandlerLocals c.pc bias bound w),μ⟩
        (43*(w+1)+129+4*raw.length) (fun out =>
          OracleWordTrackedHeap bias lower bound
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) out.mem next.mem ∧ Kept μ out.mem lower ∧
            ∃ tmp : ℤ, out.loc = frame (oracleLightWordHandlerLocals next.pc bias bound w ++ [tmp])) := by
  have hPC : ((c.pc+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.succ_le_of_lt hIdx)).trans hCode
  obtain ⟨next,hStep,hEnds⟩ := oracleLightWordTrackedHandler_ends p hLink hd hw hpre hBias hPC hJump hHeap hRead hSafe
  refine ⟨next,hStep,?_⟩
  unfold oracleLightWordDispatchBody
  have hMap : (raw.map (oracleLightWordHandler p)).getD (c.pc-0) .skip =
      oracleLightWordHandler p (raw.getD c.pc .reject) := by
    simp only [Nat.sub_zero,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hIdx,
      Option.map_some,Option.getD_some]
  simpa only [List.length_map] using
    oracleLightWordDispatch_ends (raw.map (oracleLightWordHandler p)) (base := 0) (pc := c.pc)
      rfl (Nat.zero_le _) (by simpa only [List.length_map,Nat.zero_add] using hIdx)
      (by simpa only [List.length_map,Nat.zero_add] using hCode) (hMap ▸ hEnds)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam

/-- Raw steps whose instruction reads, writes, and arithmetic all fit
the virtual arena. -/
def OracleWordSafeTrace {w : ℕ} (raw : List EndStatement.Instr) (bias lower bound V : ℕ) :
    ℕ → Cfg w → Cfg w → Prop
  | 0, c, last => c = last
  | n+1, c, last =>
      c.pc < raw.length ∧
      OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject) ∧
      ∃ next, step raw c = .inl next ∧ OracleWordSafeTrace raw bias lower bound V n next last


/-- Upgrade a raw execution proof with a safety invariant. The caller
can authenticate the arena once and propagate its invariant at steps. -/
theorem OracleWordSafeTrace.of_steps {w : ℕ} {raw : List EndStatement.Instr}
    {bias lower bound V n : ℕ} {first last : Cfg w} (hSteps : Steps raw n first last)
    (I : Cfg w → Prop) (hFirst : I first)
    (hStep : ∀ c next, I c → step raw c = .inl next →
      c.pc < raw.length ∧
        OracleWordInstructionSafe bias lower bound V c.mem (raw.getD c.pc .reject) ∧ I next) :
    OracleWordSafeTrace raw bias lower bound V n first last := by
  induction n generalizing first with
  | zero => exact hSteps
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := hSteps
    obtain ⟨hp,hSafe,hNext⟩ := hStep first next hFirst hs
    exact ⟨hp,hSafe,next,hs,ih ht hNext⟩

/-- Addresses that occur literally in a raw instruction. Indirect
addresses are supplied by signed words at runtime. -/
def oracleWordLiteralAddresses : EndStatement.Instr → List ℤ
  | .one i | .bltz i _ => [i]
  | .load i j | .store i j => [i,j]
  | .add i j k | .sub i j k | .mul i j k => [i,j,k]
  | .accept | .reject => []

/-- A virtual arena containing the entire signed address range needs
only a static check of literal operands to certify raw execution. -/
theorem OracleWordSafeTrace.of_static {w : ℕ} {raw : List EndStatement.Instr}
    {bias lower bound V n : ℕ} {first last : Cfg w}
    (hw : 0 < w) (hBias : lower+2^(w-1) ≤ bias) (hBound : bias+2^(w-1) ≤ bound)
    (hV : (2^w : ℕ)^2 ≤ V)
    (hLiteral : ∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      OracleWordAddressValid bias lower bound a)
    (hSteps : Steps raw n first last) :
    OracleWordSafeTrace raw bias lower bound V n first last := by
  have validPointer (v : BitVec w) : OracleWordAddressValid bias lower bound v.toInt := by
    have hLo := BitVec.le_toInt v
    have hHi := BitVec.toInt_lt (x := v)
    have hBias' : (lower : ℤ)+(2 : ℤ)^(w-1) ≤ bias := by exact_mod_cast hBias
    have hBound' : (bias : ℤ)+(2 : ℤ)^(w-1) ≤ bound := by exact_mod_cast hBound
    have h : -(bias : ℤ) ≤ v.toInt := by omega
    have hAddr := oracleWordAddress_cast h
    refine ⟨h,?_,?_⟩
    · exact Int.ofNat_lt.mp (by omega)
    · exact Int.ofNat_le.mp (by omega)
  have validCalc (op : Op) (a b : BitVec w) :
      |op.eval a.toInt b.toInt| ≤ (V : ℤ) :=
    (oracleWordArithmetic_abs_le op hw a b).trans (by exact_mod_cast hV)
  apply OracleWordSafeTrace.of_steps hSteps (fun _ => True) trivial
  intro c next _ hs
  have hPC : c.pc < raw.length := by
    by_contra! hn
    have hn' := List.getElem?_eq_none (l := raw) (i := c.pc) hn
    simp [step,List.getD_eq_getElem?_getD,hn'] at hs
  have hMem : raw.getD c.pc .reject ∈ raw := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hPC,Option.getD_some]
    exact List.getElem_mem _
  refine ⟨hPC,?_,trivial⟩
  have hL := hLiteral _ hMem
  cases he : raw.getD c.pc .reject with
  | one i | bltz i _ =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact hL i (by simp)
  | load i j | store i j =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact ⟨hL i (by simp),hL j (by simp),validPointer _⟩
  | add i j k | sub i j k | mul i j k =>
    simp only [he,oracleWordLiteralAddresses] at hL
    exact ⟨hL i (by simp),hL j (by simp),hL k (by simp),validCalc _ _ _⟩
  | accept | reject =>
    simp only [step,he] at hs
    cases hs

/-- Run exactly the supplied number of steps. Locals zero through four
are the dispatcher inputs and local five is the remaining step count. -/
def oracleLightWordRunnerBody (pDispatch : ℕ) : Stmt :=
  .while (k 0 <' v 5)
    (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0 ;;
      .set 5 (v 5 -' k 1))

def oracleLightWordRunnerTime (w codeLength steps : ℕ) : ℕ :=
  steps*(43*(w+1)+149+4*codeLength)+4


/-- Run until the designated exit PC. The endpoint must lie beyond
every PC executed during the segment. -/
def oracleLightWordUntilBody (pDispatch : ℕ) : Stmt :=
  .while (v 0 <' v 5) (.call pDispatch [v 0,v 1,v 2,v 3,v 4] 0)

def oracleLightWordUntilTime (w codeLength steps : ℕ) : ℕ :=
  steps*(43*(w+1)+143+4*codeLength)+4

def OracleWordBeforeExit {w : ℕ} (raw : List EndStatement.Instr) (exit : ℕ) :
    ℕ → Cfg w → Prop
  | 0, _ => True
  | n+1, c => c.pc < exit ∧ ∀ next, step raw c = .inl next → OracleWordBeforeExit raw exit n next

theorem OracleWordBeforeExit.of_steps {w : ℕ} {raw : List EndStatement.Instr}
    {n : ℕ} {first last : Cfg w} (hExit : raw.length ≤ last.pc)
    (hSteps : Steps raw n first last) : OracleWordBeforeExit raw last.pc n first := by
  induction n generalizing first with
  | zero => trivial
  | succ n ih =>
    obtain ⟨next,hs,ht⟩ := hSteps
    have hp : first.pc < raw.length := by
      by_contra! hn
      have hNone := List.getElem?_eq_none (l := raw) (i := first.pc) hn
      simp [step,List.getD_eq_getElem?_getD,hNone] at hs
    refine ⟨hp.trans_le hExit,?_⟩
    intro next' hNext
    have he : next' = next := Sum.inl.inj (hNext.symm.trans hs)
    exact he ▸ ih ht

/-- Every raw read must come from the known input or a preceding write.
The tracked set is proof data and is never materialized by the runner. -/
def OracleWordInitializationTrace {w : ℕ} (raw : List EndStatement.Instr) :
    ℕ → Cfg w → Set ℤ → Set ℤ → Prop
  | 0, _, initialized, final => initialized = final
  | n+1, c, initialized, final =>
      OracleWordReadsInitialized c.mem initialized (raw.getD c.pc .reject) ∧
      ∀ next, step raw c = .inl next →
        OracleWordInitializationTrace raw n next
          (oracleWordInitializedAfter c.mem initialized (raw.getD c.pc .reject)) final













end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp.WordRam


/-- Fixed, adjacent mailbox cells immediately above the raw dispatch
register bank. -/
def oracleLightPackedSelectorCode : List EndStatement.Instr :=
  selectorTileScheduledDispatch 0 81 82

private def oracleLightPackedSelectorCheck (i : EndStatement.Instr) : Bool :=
  (oracleWordLiteralAddresses i).all (fun a => decide (|a| ≤ (82 : ℤ))) &&
    (match i with
      | .accept => false
      | .bltz _ target => decide (target ≤ 1083)
      | _ => true)




/-- The native entry writes the dispatch mailbox and invokes the
fixed virtual selector program. -/
def oracleLightPackedSelectorBootBody (pRun : ℕ) : Stmt :=
  .store (v 0 +' k 81) (v 4) ;;
  .store (v 0 +' k 82) (v 5) ;;
  .call pRun [k 0,v 0,v 1,v 2,v 3,k 1083] 0 ;;
  .skip


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

/-- Lay out the three matrices consecutively in the virtual heap.
The destination is above the caller frame and above the virtual
instruction mailboxes. -/
def oracleLightLoadMatricesBody (pCopy : ℕ) : Stmt :=
  .call pCopy [v 0,v 4,v 3] 5 ;;
  .call pCopy [v 1,v 4 +' v 3,v 3] 5 ;;
  .call pCopy [v 2,v 4 +' (k 2 *' v 3),v 3] 5 ;;
  .skip

def oracleLightLoadMatricesTime (N : ℕ) : ℕ :=
  3*copyTime N+40






/-- The three matrix copies, fixed virtual execution, and count copy.
The caller supplies the virtual arena geometry and payload position. -/
def oracleLightScratchBridgeBody (pLoad pRun pCopy : ℕ) : Stmt :=
  .call pLoad [v 0,v 1,v 2,v 3,v 4] 13 ;;
  .call pRun [k 0,v 5,v 6,v 7,v 8,v 9] 13 ;;
  .call pCopy [v 10,v 11,v 12] 13 ;;
  .set 0 (v 12)

def oracleLightScratchBridgeTime (w codeLength fuel N len : ℕ) : ℕ :=
  oracleLightLoadMatricesTime N+oracleLightWordUntilTime w codeLength fuel+copyTime len+45

/-- The data required from the fixed raw modular-count kernel. The
matrix loader produces the input segments, and the kernel certifies
the exact final counts and the unchanged caller addresses. -/
def OracleLightScratchCertificate {w : ℕ} (raw : List EndStatement.Instr)
    (x : OracleInst) (fr dst bias bound fuel : ℕ) (outBase : ℤ) (μ : ℕ → ℤ) : Prop :=
  ∀ prep : ℕ → ℤ,
    Seg prep dst x.AB →
    Seg prep (dst+x.n*x.n) x.BC →
    Seg prep (dst+2*(x.n*x.n)) x.AC →
    Kept μ prep dst →
    ∃ (before after : ℤ → BitVec w) (initialized final : Set ℤ),
      OracleWordTrackedHeap bias fr bound initialized prep before ∧
      EndStatement.exec (raw ++ [.accept]) (fuel+1) 0 before =
        EndStatement.exec (raw ++ [.accept]) 1 raw.length after ∧
      (∀ n ≤ fuel, Steps raw n (⟨0,before⟩ : Cfg w) ⟨raw.length,after⟩ →
        OracleWordInitializationTrace raw n ⟨0,before⟩ initialized final) ∧
      ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
        outBase+(i : ℤ) ∈ final ∧ (after (outBase+(i : ℤ))).toInt = (cntList x.n x.s x.p x.AB x.BC x.AC)[i]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Word-RAM kernels for streaming final certification. A trial payload updates
pointwise minima. A second pass classifies each incidence using the minima
and the winning payload saved by the greedy phase.
-/

namespace APSPResearch

open Light

/-- Update `dst[i]` with the smaller of the stored minimum and trial count. -/
def trialMinUpdateBody : Stmt :=
  .for 3 (v 2)
    (.ite (M (v 1 +' v 3) <' M (v 0 +' v 3))
      (.store (v 0 +' v 3) (M (v 1 +' v 3)))
      (.store (v 0 +' v 3) (M (v 0 +' v 3))))

def trialMinUpdateTime (len : ℕ) : ℕ := 32*len+6

theorem trialMinUpdate_meets
    {lim : Limits} {P : Program} {p d dst src len : ℕ} {μ : ℕ → ℤ}
    (initial trial : ℕ → ℕ) (hentry : P[p]? = some trialMinUpdateBody)
    (hmin : ∀ i < len, μ (dst+i) = initial i)
    (htrial : ∀ i < len, μ (src+i) = trial i)
    (hdst : dst+len ≤ lim.space) (hsrc : src+len ≤ lim.space)
    (hsep : Apart dst len src len) (hwords : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P p d [dst,src,len] μ (trialMinUpdateTime len)
      (fun _ μ' => (∀ i < len, μ' (dst+i) = min (initial i) (trial i)) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (j : ℕ) : ℤ := ((min (initial j) (trial j) : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(dst : ℤ),src,len,j], wrote μ dst f j⟩
  have hnword : (len : ℤ) ≤ lim.word := by omega
  unfold trialMinUpdateBody trialMinUpdateTime
  refine (Ends.for (Q := Inv len) Inv len 24 ?_ ?_ ?_ ?_ hnword ?_).mono le_rfl ?_
  · simp [Inv,update_frame_setLocal,wrote_zero]
  · intro j σ hj _ hs
    change σ = _ at hs
    subst σ
    have hdstRead : wrote μ dst f j (dst+j) = initial j :=
      (wrote_rest (by omega)).trans (hmin j hj)
    have hsrcRead : wrote μ dst f j (src+j) = trial j :=
      (wrote_rest (by omega)).trans (htrial j hj)
    light_if hlt hge : trial j < initial j using hdstRead, hsrcRead
    · light_store (dst+j) (trial j : ℤ) using hsrcRead
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = (trial j : ℤ) := by simp only [f, Nat.min_eq_right hlt.le]
      rw [← hf, wrote_succ]
      rfl
    · light_store (dst+j) (initial j : ℤ) using hdstRead
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = (initial j : ℤ) := by simp only [f, Nat.min_eq_left (show initial j ≤ trial j by omega)]
      rw [← hf, wrote_succ]
      rfl
  · intro σ _ h
    exact h
  · intro j σ _ _ hs
    change σ = _ at hs
    subst σ
    simp
  · simp [Expr.cost, Nat.mul_comm]
  · intro σ hs
    change σ = _ at hs
    subst σ
    change (∀ i < len, wrote μ dst f len (dst+i) = f i) ∧
      SameOutside μ (wrote μ dst f len) dst len
    exact ⟨fun i hi => wrote_done hi, sameOutside_wrote le_rfl⟩

/-- Zero marks a negative certificate, one a positive certificate, and two
an undecided incidence. -/
def trialCertificateCode : Certificate → ℤ
  | .no => 0
  | .yes => 1
  | .undecided => 2

def trialClassifyBody : Stmt :=
  .for 6 (v 3)
    (.ite (M (v 1 +' v 6) =' k 0)
      (.store (v 0 +' v 6) (k 0))
      (.ite (v 5 *' M (v 2 +' v 6) <' v 4 *' M (v 1 +' v 6))
        (.store (v 0 +' v 6) (k 1))
        (.store (v 0 +' v 6) (k 2))))

def trialClassifyTime (len : ℕ) : ℕ := 48*len+6

theorem trialClassify_meets
    {lim : Limits} {P : Program} {p d dst mins count len pool cutoff cap : ℕ} {μ : ℕ → ℤ}
    (least winning : ℕ → ℕ) (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i < len, μ (mins+i) = least i)
    (hcount : ∀ i < len, μ (count+i) = winning i)
    (hminCap : ∀ i < len, least i ≤ cap) (hcountCap : ∀ i < len, winning i ≤ cap)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((pool+cutoff+1)*(cap+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P p d [dst,mins,count,len,pool,cutoff] μ (trialClassifyTime len)
      (fun _ μ' => (∀ i < len, μ' (dst+i) = trialCertificateCode (classifyTrial pool cutoff (least i) (winning i))) ∧
        SameOutside μ μ' dst len) := by
  apply Meets.of_body hentry
  let f (j : ℕ) : ℤ := trialCertificateCode (classifyTrial pool cutoff (least j) (winning j))
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(dst : ℤ),mins,count,len,pool,cutoff,j], wrote μ dst f j⟩
  have hnword : (len : ℤ) ≤ lim.word := by omega
  have hpool : (pool : ℤ)*cap ≤ lim.word := by push_cast at hproducts; nlinarith
  have hcutoff : (cutoff : ℤ)*cap ≤ lim.word := by push_cast at hproducts; nlinarith
  unfold trialClassifyBody trialClassifyTime
  refine (Ends.for (Q := Inv len) Inv len 40 ?_ ?_ ?_ ?_ hnword ?_).mono le_rfl ?_
  · simp [Inv,update_frame_setLocal,wrote_zero]
  · intro j σ hj _ hs
    change σ = _ at hs
    subst σ
    have hminRead : wrote μ dst f j (mins+j) = least j :=
      (wrote_rest (by omega)).trans (hmin j hj)
    have hcountRead : wrote μ dst f j (count+j) = winning j :=
      (wrote_rest (by omega)).trans (hcount j hj)
    have hp : (pool : ℤ)*(least j) ≤ lim.word := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hminCap j hj) (by positivity)).trans hpool
    have hc : (cutoff : ℤ)*(winning j) ≤ lim.word := (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hcountCap j hj) (by positivity)).trans hcutoff
    have hp0 : (0 : ℤ) ≤ (pool : ℤ)*(least j) := by positivity
    have hc0 : (0 : ℤ) ≤ (cutoff : ℤ)*(winning j) := by positivity
    light_if hz hn : least j = 0 using hminRead
    · light_store (dst+j) 0
      refine ⟨rfl, ?_⟩
      simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
      have hf : f j = 0 := by simp [f,classifyTrial,hz,trialCertificateCode]
      rw [← hf,wrote_succ]
      rfl
    · light_if hy hu : cutoff * winning j < pool * least j using hminRead, hcountRead
      · light_store (dst+j) 1
        refine ⟨rfl, ?_⟩
        simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
        have hf : f j = 1 := by simp [f,classifyTrial,hn,hy,trialCertificateCode]
        rw [← hf,wrote_succ]
        rfl
      · light_store (dst+j) 2
        refine ⟨rfl, ?_⟩
        simp only [Inv,update_frame_setLocal, ← Nat.cast_succ]
        have hf : f j = 2 := by simp [f,classifyTrial,hn,hu,trialCertificateCode]
        rw [← hf,wrote_succ]
        rfl
  · intro σ _ h
    exact h
  · intro j σ _ _ hs
    change σ = _ at hs
    subst σ
    simp
  · simp [Expr.cost, Nat.mul_comm]
  · intro σ hs
    change σ = _ at hs
    subst σ
    change (∀ i < len, wrote μ dst f len (dst+i) = f i) ∧
      SameOutside μ (wrote μ dst f len) dst len
    exact ⟨fun i hi => wrote_done hi, sameOutside_wrote le_rfl⟩


/-- Soundness of each memory code when the minima array comes from the
verified streaming fold. The undecided code carries the survivor charge
at that incidence, which is used by stage contraction. -/
theorem trialClassify_scanned_meets {W : Type*}
    {lim : Limits} {P : Program} {p d dst mins count len cap cutoff : ℕ} {μ : ℕ → ℤ}
    (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i : Fin len, μ (mins+i.val) =
      ((scanTrialMinima state.remaining
        (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
        (Vector.replicate len cap)).get i : ℤ))
    (hcount : ∀ i < len, μ (count+i) = (state.payload[i]?.getD 0 : ℕ))
    (hcountCap : ∀ i < len, state.payload[i]?.getD 0 ≤ cap)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(cap+1) : ℕ) : ℤ) ≤ lim.word)
    (witnesses : Fin len → Finset W) (gap : Fin len → W → ℤ) (primeFloor gapBound : ℕ)
    (hne : state.remaining.toFinset.Nonempty) (distinct : state.remaining.Nodup)
    (stored : state.payload = read state.modulus)
    (correct : ∀ i : Fin len, ∀ m, (read m)[i.val]?.getD 0 = totalWitnessCount (witnesses i) (gap i) m)
    (hcap : ∀ i : Fin len, (witnesses i).card ≤ cap)
    (hP : 0 < primeFloor) (next : gapBound < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q)
    (bound : ∀ i : Fin len, ∀ w ∈ witnesses i, (gap i w).natAbs ≤ gapBound) :
    Meets lim P p d [dst,mins,count,len,state.remaining.length,cutoff] μ (trialClassifyTime len)
      (fun _ μ' => SameOutside μ μ' dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len cap cutoff read state).get i
        μ' (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < exactWitnessCount (witnesses i) (gap i)) ∧
        (c = .no → exactWitnessCount (witnesses i) (gap i) = 0) ∧
        (c = .undecided →
          state.remaining.length-cutoff ≤ cutoff*(falseWitnesses (witnesses i) (gap i) state.modulus).card)) := by
  let minima := scanTrialMinima state.remaining
    (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
    (Vector.replicate len cap)
  let least (i : ℕ) := if hi : i < len then minima.get ⟨i,hi⟩ else 0
  have hleast : ∀ i < len, μ (mins+i) = (least i : ℤ) := fun i hi => by
    simpa only [least, dif_pos hi] using hmin ⟨i,hi⟩
  have hminCap : ∀ i < len, least i ≤ cap := by
    intro i hi
    let j : Fin len := ⟨i,hi⟩
    have hlimit (m : ℕ) : totalWitnessCount (witnesses j) (gap j) m ≤ cap := by
      unfold totalWitnessCount
      rw [← Finset.card_filter]
      exact (Finset.card_filter_le _ _).trans (hcap j)
    have htrial (q : ℕ) (_ : q ∈ state.remaining) :
        (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0).get j =
          totalWitnessCount (witnesses j) (gap j) (state.modulus*q) := by
      change (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)[j.val] = _
      simpa using correct j (state.modulus*q)
    have hcap' : trialMinimum state.remaining.toFinset hne (witnesses j) (gap j) state.modulus ≤
        (Vector.replicate len cap).get j := by
      change trialMinimum state.remaining.toFinset hne (witnesses j) (gap j) state.modulus ≤ (Vector.replicate len cap)[j.val]
      simpa [trialMinimum] using hlimit (state.modulus *
        choosePrime state.remaining.toFinset (fun q => totalWitnessCount (witnesses j) (gap j) (state.modulus*q)) hne)
    have hm := scanTrialMinima_correct state.remaining hne _ (Vector.replicate len cap)
      j (witnesses j) (gap j) state.modulus htrial hcap'
    have hj : minima.get j ≤ cap := by
      change minima.get j = _ at hm
      rw [hm]
      dsimp [trialMinimum]
      exact hlimit _
    simpa only [least, dif_pos hi] using hj
  have he := trialClassify_meets (d := d) least (fun i => state.payload[i]?.getD 0) hentry hleast hcount hminCap
    hcountCap hdst hmins hcounts hsepM hsepC hwords htwo hproducts
  refine he.mono le_rfl ?_
  rintro _ μ' ⟨hread,hframe⟩
  refine ⟨hframe, ?_⟩
  intro i
  have hcert := certifyGreedyPayload_sound len cap cutoff read state i (witnesses i) (gap i)
    primeFloor gapBound hne distinct stored (correct i) (hcap i) hP next hcut prime large (bound i)
  refine ⟨?_, hcert⟩
  have hraw := hread i.val i.isLt
  change μ' (dst+i.val) = trialCertificateCode (certifyGreedyPayload len cap cutoff read state)[i.val]
  simpa [least, i.isLt, minima, certifyGreedyPayload] using hraw


/-- The certification scan calls the counting oracle once per remaining
prime and consumes its payload immediately. No trial matrix is retained. -/
def trialMinScanBody (pOracle pMin : ℕ) : Stmt :=
  .for 13 (v 12)
    (.call pOracle [v 0, v 1, v 2, v 3, v 4, v 5, v 6 *' M (v 11 +' v 13), v 8, v 9] 14 ;;
      .call pMin [v 7, v 8, v 10] 14)

def trialMinScanTime (trials len oracleTime : ℕ) : ℕ :=
  trials * (oracleTime + trialMinUpdateTime len + 38) + 6

private theorem scanTrialMinima_at {len : ℕ} (trials : List ℕ) (read : ℕ → Vector ℕ len)
    (initial : Vector ℕ len) (i : Fin len) :
    (scanTrialMinima trials read initial).get i =
      trials.foldl (fun m q => min m ((read q).get i)) (initial.get i) := by
  induction trials generalizing initial with
  | nil => rfl
  | cons q qs ih =>
    change (scanTrialMinima qs read (Vector.ofFn fun j => min (initial.get j) ((read q).get j))).get i =
      qs.foldl (fun m q => min m ((read q).get i)) (min (initial.get i) ((read q).get i))
    rw [ih]
    congr 1
    change (Vector.ofFn fun j => min (initial.get j) ((read q).get j))[i.val] = _
    simp

/-- The oracle callback is called with the ordinary upstream arguments.
Its only extra obligation is to preserve the cells before its output buffer,
which follows from the oracle's frame contract on a correctly laid out call. -/
theorem trialMinScan_meets
    {lim : Limits} {P : Program} {pEntry pOracle pMin d n U ab bc ac s mins cnt top base guard len time cap : ℕ}
    {μ : ℕ → ℤ} (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[pEntry]? = some (trialMinScanBody pOracle pMin))
    (hminEntry : P[pMin]? = some trialMinUpdateBody) (hdepth : d < lim.depth)
    (hlist : Seg μ base (List.map (fun p : ℕ => (p : ℤ)) state.remaining))
    (hbase : base+state.remaining.length ≤ guard) (hguard : guard ≤ mins)
    (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hinit : ∀ i < len, μ (mins+i) = (cap : ℤ))
    (horacle : ∀ j (hj : j < state.remaining.length) (ν : ℕ → ℤ), Kept μ ν guard →
      Meets lim P pOracle (d+1)
        [n,U,ab,bc,ac,s,(state.modulus*state.remaining[j] : ℕ),cnt,top] ν time
        (fun _ ν' => Kept ν ν' cnt ∧
          ∀ i < len, ν' (cnt+i) = ((read (state.modulus*state.remaining[j]))[i]?.getD 0 : ℕ))) :
    Meets lim P pEntry d [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ μ' => Kept μ μ' guard ∧ ∀ i : Fin len, μ' (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)) := by
  apply Meets.of_body hentry
  let trials := state.remaining
  let args : List ℤ := [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,trials.length]
  let low (j i : ℕ) := (trials.take j).foldl (fun m q => min m ((read (state.modulus*q))[i]?.getD 0)) cap
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ dummy ν, σ = ⟨frame (args ++ [(j : ℤ),dummy]), ν⟩ ∧ Kept μ ν guard ∧
      ∀ i < len, ν (mins+i) = (low j i : ℤ)
  have hlenword : (trials.length : ℤ) ≤ lim.word := by dsimp [trials]; omega
  unfold trialMinScanBody trialMinScanTime
  refine (Ends.for (Q := Inv trials.length) Inv trials.length
    (time + trialMinUpdateTime len + 30) ?_ ?_ ?_ ?_ hlenword ?_).mono le_rfl ?_
  · refine ⟨0, μ, ?_, .refl, ?_⟩
    · simp [args, update_frame_setLocal]
      exact (frame_append_zeros [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,trials.length,0] 1).symm
    · simpa [low] using hinit
  · rintro j σ hj _ ⟨dummy,ν,rfl,hkept,hminsRead⟩
    have hj' : j < state.remaining.length := hj
    have hlistRead : ν (base+j) = (state.remaining[j] : ℤ) := by
      rw [hkept _ (by omega)]
      have hs : j < (List.map (fun p : ℕ => (p : ℤ)) state.remaining).length := by
        rw [List.length_map]
        exact hj'
      rw [hlist j hs, List.getElem_map]
    have hprod := hmprod state.remaining[j] (List.getElem_mem hj')
    have hnneg : (0 : ℤ) ≤ (state.modulus : ℤ)*state.remaining[j] := by positivity
    have ho := horacle j hj ν hkept
    light_call ho using args, hlistRead, Nat.cast_mul with unused ν' hout
    have hminRead : ∀ i < len, ν' (mins+i) = (low j i : ℤ) := fun i hi =>
      (hout.1 _ (by omega)).trans (hminsRead i hi)
    have hsep : Apart mins len cnt len := Or.inl hmins
    have he := trialMinUpdate_meets (d := d+1) (low j)
      (fun i => (read (state.modulus*trials[j]))[i]?.getD 0) hminEntry
      hminRead hout.2 (hmins.trans (by omega)) hcnt hsep hwords
    light_call he using args with ret ν'' hfinal
    have hstep (i : ℕ) : low (j+1) i = min (low j i) ((read (state.modulus*trials[j]))[i]?.getD 0) := by
      unfold low
      rw [List.take_add_one]
      simp only [List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
        List.foldl_cons,List.foldl_nil]
    refine ⟨by simp [args],ret,ν'', ?_, ?_, ?_⟩
    · simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro i hi
      exact (hfinal.2 _ (Or.inl (by omega))).trans ((hout.1 _ (by omega)).trans (hkept i hi))
    · intro i hi
      rw [hstep]
      exact hfinal.1 i hi
  · intro σ _ h
    exact h
  · rintro j σ _ _ ⟨dummy,ν,rfl,_,_⟩
    simp [args]
  · simp [Expr.cost,trials]
    ring_nf
    exact le_rfl
  · rintro σ ⟨dummy,ν,rfl,hkept,hr⟩
    refine ⟨hkept, ?_⟩
    intro i
    rw [scanTrialMinima_at]
    have hv (q : ℕ) :
        (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0).get i =
          (read (state.modulus*q))[i.val]?.getD 0 := by
      change (Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)[i.val] = _
      simp
    have hc : (Vector.replicate len cap).get i = cap := by
      change (Vector.replicate len cap)[i.val] = _
      simp
    simp_rw [hv,hc]
    simpa only [low,List.take_length] using hr i.val i.isLt


open Light.Filter2

/-- Adapt an upstream counting-oracle call to the final scan's streaming
payload and lower-frame contract. -/
theorem trialMinScan_oracleCall {P₀ R : Program} {p : ℕ} {To : List ℕ → ℕ}
    {need : List ℕ → Need} (hsol : SolvesN oracleTask P₀ p To need)
    {lim : Limits} {d top time len : ℕ} (x : OracleInst) {μ : ℕ → ℤ}
    (a : Array ℕ)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top d)
    (htime : To (oracleTask.pars x) ≤ time) (hlen : len = x.len)
    (hread : ∀ i < len, a[i]?.getD 0 = cntOf x.n x.s x.p x.AB x.BC x.AC i) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ time
      (fun _ μ' => Kept μ μ' x.cnt ∧ ∀ i < len, μ' (x.cnt+i) = (a[i]?.getD 0 : ℕ)) := by
  have he := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at he
  refine he.mono htime ?_
  rintro _ μ' ⟨hseg,hframe⟩
  refine ⟨fun i hi => hframe i ⟨by have := hpre.belowCnt; omega, Or.inl hi⟩, ?_⟩
  intro i hi
  rw [hread i hi]
  have hj : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
    rwa [upstreamCntList_length, ← hlen]
  simpa [cntList] using hseg i hj


/-- Call the streamed minima scan, then classify its result. The trailing
arguments locate the output codes, saved winning payload, and cutoff. -/
def finalTrialCertBody (pScan pClassify : ℕ) : Stmt :=
  .call pScan [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12] 16 ;;
  .call pClassify [v 13,v 7,v 14,v 10,v 12,v 15] 17 ;;
  .set 0 (k 0)

theorem finalTrialCert_meets
    {lim : Limits} {P : Program} {pEntry pScan pClassify d n U ab bc ac s mins cnt top base guard len cap time
      dst winning cutoff classTime : ℕ} {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hentry : P[pEntry]? = some (finalTrialCertBody pScan pClassify))
    (hdepth : d < lim.depth) (hword : 0 ≤ lim.word)
    (hscan : Meets lim P pScan (d+1)
      [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ μ' => Kept μ μ' guard ∧ ∀ i : Fin len, μ' (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)))
    (hclass : ∀ ν, Kept μ ν guard →
      (∀ i : Fin len, ν (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len cap)).get i : ℤ)) →
      Meets lim P pClassify (d+1) [dst,mins,winning,len,state.remaining.length,cutoff] ν classTime
        (fun _ ν' => Post 0 ν')) :
    Meets lim P pEntry d
      [n,U,ab,bc,ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length,dst,winning,cutoff] μ
      (trialMinScanTime state.remaining.length len time + classTime + 25) Post := by
  apply Meets.of_body hentry
  unfold finalTrialCertBody
  light_call hscan with unused ν hs
  have hc := hclass ν hs.1 hs.2
  light_call hc with unused₂ ν' hc'
  light_set 0
  simpa [frame,setLocal] using hc'

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Evaluate one trial modulus and aggregate its block counts by group.
The row address is supplied by the caller's live-pool scan. -/
def primeTrialRowBody (pOracle pAggr : ℕ) : Stmt :=
  .call pOracle [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 13 ;;
  .call pAggr [v 7, v 9, v 10, v 11, v 12] 0

theorem primeTrialRow_meets {lim : Limits} {P : Program}
    {d entry pOracle pAggr n U ab bc ac s modulus cnt top act dst N m cmax oracleTime : ℕ}
    {μ : ℕ → ℤ} {A : ℕ → Bool} {c : ℕ → ℕ}
    (hentry : P[entry]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : P[pAggr]? = some aggrBody)
    (horacle : Meets lim P pOracle (d+1) [n,U,ab,bc,ac,s,modulus,cnt,top] μ oracleTime
      fun _ μ' => Arr μ' cnt (m*N) (fun i => (c i : ℤ)) ∧
        Arr μ' act (m*N) (fun i => bitB (A i)) ∧ Kept μ μ' cnt)
    (hc : ∀ i < m*N, c i ≤ cmax)
    (hsa : act+m*N ≤ lim.space) (hsc : cnt+m*N ≤ lim.space)
    (hsd : dst+N ≤ lim.space) (hda : Apart dst N act (m*N))
    (hdc : Apart dst N cnt (m*N)) (hbelow : dst ≤ cnt)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((m*cmax+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,dst,N,m] μ
      (oracleTime+tAggr N m+50) fun _ μ' =>
      Arr μ' dst N (fun g => (aggrSum N g A c m : ℤ)) ∧ Kept μ μ' dst := by
  apply Meets.of_body hentry
  unfold primeTrialRowBody
  refine Ends.callToThen horacle ?_ ?_ hdepth ?_
  · rintro ret μ' ⟨hcnt, hact, hkept⟩
    refine Ends.callTo (aggr_meets haggr hact hcnt hc hsa hsc hsd hda hdc hw hword) ?_ ?_ hdepth ?_
    · rintro _ final ⟨harr, hframe⟩
      refine ⟨harr, fun i hi => ?_⟩
      exact (hframe i (Or.inl hi)).trans (hkept i (by omega))
    · light_side
    · light_time
  · light_side
  · light_time

/-- Feed the original counting-oracle ABI into a trial row. The active
marks lie below the count buffer and survive the oracle call. -/
theorem primeTrialRow_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pOracle pAggr top act dst N m oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ} {A : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top (d+1))
    (htime : To (oracleTask.pars x) ≤ oracleTime) (hlen : x.len = m*N)
    (hact : Arr μ act (m*N) fun i => bitB (A i))
    (hsa : act+m*N ≤ x.cnt) (hsc : x.cnt+m*N ≤ lim.space)
    (hsd : dst+N ≤ lim.space) (hda : Apart dst N act (m*N))
    (hdc : Apart dst N x.cnt (m*N)) (hbelow : dst ≤ x.cnt)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim (P₀ ++ R) entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top,act,dst,N,m] μ
      (oracleTime+tAggr N m+50) fun _ μ' =>
      Arr μ' dst N (fun g => (aggrSum N g A (cntOf x.n x.s x.p x.AB x.BC x.AC) m : ℤ)) ∧
        Kept μ μ' dst := by
  have hcall := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) pOracle (d+1)
    [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at hcall
  have htop := hpre.belowCnt
  have hcnt : x.cnt ≤ lim.space := by omega
  refine primeTrialRow_meets hentry haggr (hcall.mono htime ?_) (fun i _ => cntOf_le_s _ _)
    (hsa.trans hcnt) hsc hsd hda hdc hbelow hw hword hdepth
  rintro _ μ' ⟨hseg, hframe⟩
  have hkept : Kept μ μ' x.cnt := fun i hi => hframe i ⟨by omega, Or.inl hi⟩
  refine ⟨?_, fun i hi => (hkept _ (by omega)).trans (hact i hi), hkept⟩
  intro i hi
  have hidx : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
    rwa [upstreamCntList_length, hlen]
  simpa [cntList] using hseg i hidx

/-- Fill the trial table in pool order. The table is allocated before the
oracle's output buffer so later trials preserve every completed row. -/
def primeTrialScanBody (pRow : ℕ) : Stmt :=
  Stmt.for 15 (v 14) (
    .call pRow [v 0, v 1, v 2, v 3, v 4, v 5,
      v 6 *' M (v 13 +' v 15), v 7, v 8, v 9, v 10 +' v 15 *' v 11, v 11, v 12] 16) ;;
  .set 0 (k 0)

theorem primeTrialScan_meets {lim : Limits} {P : Program}
    {d entry pRow n U ab bc ac s modulus cnt top act gt N m base Q rowTime : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeTrialScanBody pRow))
    (hpool : ∀ i < Q, μ (base+i) = (pool i : ℤ))
    (hbase : base+Q ≤ gt) (htable : gt+Q*N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hprime : ∀ i < Q, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i < Q, (modulus : ℤ)*pool i ≤ lim.word)
    (hQ : (Q : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hrow : ∀ i < Q, ∀ μ' : ℕ → ℤ, Kept μ μ' gt →
      Meets lim P pRow (d+1) [n,U,ab,bc,ac,s,((modulus*pool i : ℕ) : ℤ),cnt,top,
        act,((gt+i*N : ℕ) : ℤ),N,m] μ' rowTime fun _ μ'' =>
        Arr μ'' (gt+i*N) N (fun g => (G i g : ℤ)) ∧ Kept μ' μ'' (gt+i*N)) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,Q] μ
      (Q*(rowTime+100)+20) fun _ μ' =>
      Kept μ μ' gt ∧ ∀ i < Q, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ) := by
  apply Meets.of_body hentry
  unfold primeTrialScanBody
  refine Ends.next (Q*(rowTime+100)+10) (Ends.forScratch [16]
    (fun j μ' => Kept μ μ' gt ∧ ∀ i < j, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ))
    Q (rowTime+80) ⟨fun _ _ => rfl, by simp⟩ ?_ ?_ ?_ (by simp) (by simp) ?_ ?_) ?_
  · rintro j loc μ' hj ⟨hkept, hprior⟩
    have hp := (hkept (base+j) (by omega)).trans (hpool j hj)
    have hjN : (j+1)*N ≤ Q*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hjN
    have hword := hprime j hj
    have hproduct := hprod j hj
    have hnonneg : 0 ≤ (modulus : ℤ)*pool j := by positivity
    refine Ends.callTo (hrow j hj μ' hkept) ?_ ?_ hdepth ?_
    · rintro _ μ'' ⟨harr, hframe⟩
      refine ⟨fun i hi => (hframe i (by omega)).trans (hkept i hi), ?_⟩
      intro i hi g hg
      by_cases hij : i = j
      · subst i
        simpa [Nat.add_assoc] using harr g hg
      · have hbound : (i+1)*N ≤ j*N := Nat.mul_le_mul_right N (by omega)
        rw [Nat.add_mul, one_mul] at hbound
        exact (hframe _ (by omega)).trans (hprior i (by omega) g hg)
    · light_side [hp]
    · light_time
  · intro loc μ' hμ'
    exact Ends.setTo 0 hμ' (by light_side) (by light_time)
  · intros
    simp only [refreshLocals]
    light_side
  · omega
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left Q (show 1+(rowTime+80)+7 ≤ rowTime+100 by omega)
    omega
  · light_time

/-- Instantiate the trial scan with the original oracle task, using only
the current pool entries and the input matrices preserved by previous rows. -/
theorem primeTrialScan_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pRow pOracle pAggr top act gt N m base Q modulus oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt)
    (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i < Q, μ (base+i) = (pool i : ℤ))
    (hact : Arr μ act (m*N) (fun i => bitB (A i)))
    (hbase : base+Q ≤ gt) (hacts : act+m*N ≤ gt) (htable : gt+Q*N ≤ x.cnt)
    (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hQ : (Q : ℤ) ≤ lim.word)
    (hprime : ∀ i < Q, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i < Q, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hneed : ∀ i < Q, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+2))
    (htime : ∀ i < Q, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,Q] μ
      (Q*(oracleTime+tAggr N m+150)+20) fun _ mem =>
      Kept μ mem gt ∧ ∀ i < Q, ∀ g < N, mem (gt+(i*N+g)) =
        (aggrSum N g A (cntOf x.n x.s (modulus*pool i) x.AB x.BC x.AC) m : ℤ) := by
  have hdepth' : d < lim.depth := by omega
  have ht : oracleTime+tAggr N m+150 = (oracleTime+tAggr N m+50)+100 := by omega
  rw [ht]
  refine primeTrialScan_meets hentry hpool hbase (by omega) hw hprime
    (fun i hi => (hprod i hi).2) hQ hdepth' ?_
  · intro i hi mem hk
    let xi : OracleInst := { x with p := modulus*pool i }
    have hxi : xi.cnt = x.cnt := rfl
    have hmul : (i+1)*N ≤ Q*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hab := htri.belowAB
    have hbc := htri.belowBC
    have hac := htri.belowAC
    have hpre : xi.Pre mem top :=
      { toPre := (htri.keep hk).mono (by omega)
        s_pos := hwidth
        s_le := hwidthN
        p_pos := (hprod i hi).1
        belowCnt := by change x.cnt+x.len ≤ top; omega
        apartAB := Or.inl (by change x.ab+x.n*x.n ≤ x.cnt; omega)
        apartBC := Or.inl (by change x.bc+x.n*x.n ≤ x.cnt; omega)
        apartAC := Or.inl (by change x.ac+x.n*x.n ≤ x.cnt; omega) }
    have ha : Arr mem act (m*N) (fun i => bitB (A i)) :=
      fun k hk' => (hk _ (by omega)).trans (hact k hk')
    exact primeTrialRow_of_oracle xi hrow haggr hsol hpre (hneed i hi) (htime i hi)
      hlen ha (by omega) (by omega) (by omega) (Or.inr (by omega)) (Or.inl (by omega))
      (by omega) hw hword hdepth

/-- Select a minimum-cost live prime from prepared trial counts.
Arguments are pool base, last live index, modulus, trial table, done flags,
and the number of groups. -/
def primeChooseBody (pArgmin pSelect : ℕ) : Stmt :=
  .call pArgmin [v 3, v 4, v 5, v 1 +' k 1] 6 ;;
  .call pSelect [v 0, v 6, v 1, v 2] 0

theorem primeChoose_meets {lim : Limits} {P : Program}
    {d entry pArgmin pSelect pErase base last modulus gt done N vmax : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {D : ℕ → Bool} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : P[pArgmin]? = some argminBody)
    (hselect : P[pSelect]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hG : ∀ t ≤ last, ∀ g < N, μ (gt + (t * N + g)) = G t g)
    (hGb : ∀ t ≤ last, ∀ g < N, G t g ≤ vmax)
    (hsd : done+N ≤ lim.space) (hsg : gt+(last+1)*N ≤ lim.space)
    (hspace : base+last < lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((N*vmax+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, (modulus : ℤ) * pool i ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [base,last,modulus,gt,done,N] μ (tArgmin N (last+1)+100) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D G chosen N ≤ remSum D G t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧ SameOutside μ μ' base (last+1) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeChooseBody
  refine Ends.callToThen (argmin_meets (d := d+1) hargmin hdone
    (fun t ht => hG t (by omega)) (fun t ht => hGb t (by omega)) hsd hsg hw hword) ?_ ?_ (by omega) ?_
  · rintro ret μ' ⟨rfl, chosen, rfl, hmin⟩
    obtain ⟨hchosen, hmin⟩ := hmin (by omega)
    have hc : chosen ≤ last := by omega
    refine Ends.callTo
      (primeSelect_meets hselect herase hpool hdistinct hc hspace hw
        (hprime last le_rfl) hmod (hprime chosen hc) (hprod chosen hc) hdepth)
      (fun _ _ h => ⟨chosen, hc, fun t ht => hmin t (by omega), h⟩) ?_ (by omega) ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Run the full trial scan, then select and delete one prime.
The caller supplies the last live index, so the scan has at least one row. -/
def primeGreedyRoundBody (pScan pChoose : ℕ) : Stmt :=
  .call pScan [v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11,
    v 12, v 13, v 14 +' k 1] 16 ;;
  .call pChoose [v 13, v 14, v 6, v 10, v 15, v 11] 0

theorem primeGreedyRound_meets {lim : Limits} {P : Program}
    {d entry pScan pChoose pArgmin pSelect pErase n U ab bc ac s modulus cnt top act gt
      N m base last done vmax rowTime : ℕ}
    {μ : ℕ → ℤ} {pool : ℕ → ℕ} {D : ℕ → Bool} {G : ℕ → ℕ → ℕ}
    (hentry : P[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan :
      Meets lim P pScan (d+1) [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,
        ((last+1 : ℕ) : ℤ)] μ
        ((last+1)*(rowTime+100)+20) fun _ μ' =>
        Kept μ μ' gt ∧ ∀ i ≤ last, ∀ g < N, μ' (gt+(i*N+g)) = (G i g : ℤ))
    (hchoose : P[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : P[pArgmin]? = some argminBody)
    (hselect : P[pSelect]? = some (primeSelectBody pErase))
    (herase : P[pErase]? = some primeEraseBody)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hdone : Arr μ done N fun g => bitB (D g))
    (hGb : ∀ t ≤ last, ∀ g < N, G t g ≤ vmax)
    (hsd : done+N ≤ gt) (hbase : base+last < gt) (hsg : gt+(last+1)*N ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((N*vmax+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, (modulus : ℤ) * pool i ≤ lim.word)
    (hdepth : d+2 < lim.depth) :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(rowTime+100)+tArgmin N (last+1)+180) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D G chosen N ≤ remSum D G t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧
      (∀ a < gt, Outside base (last+1) a → μ' a = μ a) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  apply Meets.of_body hentry
  unfold primeGreedyRoundBody
  have hgt : gt ≤ lim.space := by omega
  refine Ends.callToThen hscan ?_ ?_ (by omega) ?_
  · rintro _ μ' ⟨hkept, hrows⟩
    have hp : ∀ i ≤ last, μ' (base+i) = (pool i : ℤ) :=
      fun i hi => (hkept _ (by omega)).trans (hpool i hi)
    have hd : Arr μ' done N fun g => bitB (D g) :=
      fun i hi => (hkept _ (by omega)).trans (hdone i hi)
    refine Ends.callTo (primeChoose_meets hchoose hargmin hselect herase hp hdistinct hd hrows hGb
      (hsd.trans hgt) hsg (hbase.trans_le hgt) hw hword hmod hprime hprod (by omega))
      ?_ ?_ (by omega) ?_
    · rintro ret μ'' ⟨chosen, hc, hmin, hret, hframe, hlive⟩
      exact ⟨chosen, hc, hmin, hret, fun a ha hout => (hframe a hout).trans (hkept a ha), hlive⟩
    · light_side
    · light_time
  · have hQ : ((last+1 : ℕ) : ℤ) ≤ lim.word := by
      push_cast at hword ⊢
      have : (0 : ℤ) ≤ (N : ℤ)*vmax := by positivity
      omega
    light_side
  · light_time

/-- Score rows for the actual block-major modular oracle. -/
def primeOracleRows (x : OracleInst) (N m modulus : ℕ) (pool : ℕ → ℕ)
    (A : ℕ → Bool) (t g : ℕ) : ℕ :=
  aggrSum N g A (cntOf x.n x.s (modulus*pool t) x.AB x.BC x.AC) m

/-- The oracle's per-block cap supplies the argmin score bound for every
trial simultaneously, independent of the modulus or active mask. -/
theorem primeOracleRows_le (x : OracleInst) (N m modulus : ℕ) (pool : ℕ → ℕ)
    (A : ℕ → Bool) (t g : ℕ) :
    primeOracleRows x N m modulus pool A t g ≤ m*x.s :=
  aggrSum_le N g A m (fun i _ => cntOf_le_s _ (i*N+g))

/-- Compose the live-pool scan directly with selection and deletion. -/
theorem primeGreedyRound_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base last modulus done oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A D : ℕ → Bool}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt) (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hact : Arr μ act (m*N) (fun i => bitB (A i))) (hdone : Arr μ done N (fun i => bitB (D i)))
    (hbase : base+last < gt) (hacts : act+m*N ≤ gt) (hdones : done+N ≤ gt)
    (htable : gt+(last+1)*N ≤ x.cnt) (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*x.s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+2 < lim.depth)
    (hneed : ∀ i ≤ last, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+3))
    (htime : ∀ i ≤ last, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(oracleTime+tAggr N m+150)+tArgmin N (last+1)+180) fun ret μ' =>
      ∃ chosen ≤ last, (∀ t ≤ last, remSum D (primeOracleRows x N m modulus pool A) chosen N ≤
        remSum D (primeOracleRows x N m modulus pool A) t N) ∧
      ret = (modulus : ℤ) * pool chosen ∧
      (∀ a < gt, Outside base (last+1) a → μ' a = μ a) ∧
      ∃ live : ℕ → ℕ,
        (∀ i < last, μ' (base+i) = (live i : ℤ)) ∧
        (∀ i < last, ∀ j < last, live i = live j → i = j) ∧
        ∀ p : ℕ, (∃ i < last, live i = p) ↔ (∃ i ≤ last, pool i = p) ∧ p ≠ pool chosen := by
  have hQ : ((last+1 : ℕ) : ℤ) ≤ lim.word := by
    have hnonneg : 0 ≤ (N : ℤ)*(m*x.s : ℕ) := by positivity
    push_cast at hscore hnonneg ⊢
    omega
  have ht : oracleTime+tAggr N m+150 = (oracleTime+tAggr N m+50)+100 := by omega
  rw [ht]
  refine primeGreedyRound_meets hentry ?_ hchoose hargmin hselect herase hpool hdistinct hdone
    (fun i _ g _ => primeOracleRows_le x N m modulus pool A i g) hdones hbase (by omega)
    hw hscore hmod hprime (fun i hi => (hprod i hi).2) hdepth
  rw [← ht]
  have hs := primeTrialScan_of_oracle (d := d+1) x hscan hrow haggr hsol htri hwidth hwidthN hlen
    (fun i hi => hpool i (by omega)) hact (by omega) hacts htable hcnt htop hw hQ
    (fun i hi => hprime i (by omega)) (fun i hi => hprod i (by omega)) hword hdepth
    (fun i hi => hneed i (by omega)) (fun i hi => htime i (by omega))
  exact hs.mono le_rfl (fun _ _ ⟨hk,hrows⟩ => ⟨hk, fun i hi => hrows i (by omega)⟩)

/-- Repeat greedy selection, keeping the new modulus in local 6. The live
last index in round j is the initial last index minus j. -/
def primeGreedyLoopBody (pRound : ℕ) : Stmt :=
  Stmt.for 17 (v 16) (
    .call pRound [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14 -' v 17,v 15] 6) ;;
  .set 0 (v 6)

theorem primeGreedyLoop_meets {lim : Limits} {P : Program}
    {d entry pRound n U ab bc ac s modulus cnt top act gt N m base last done rounds roundTime : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeGreedyLoopBody pRound))
    (hstart : inv 0 modulus μ)
    (hroom : rounds ≤ last+1)
    (hrounds : (rounds : ℤ) ≤ lim.word) (hlast : (last : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hfit : ∀ j M mem, inv j M mem → (M : ℤ) ≤ lim.word)
    (hround : ∀ j < rounds, ∀ M mem, inv j M mem →
      Meets lim P pRound (d+1) [n,U,ab,bc,ac,s,M,cnt,top,act,gt,N,m,base,
        ((last-j : ℕ) : ℤ),done] mem roundTime fun ret mem' =>
        ∃ M' : ℕ, ret = (M' : ℤ) ∧ inv (j+1) M' mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds] μ
      (rounds*(roundTime+100)+20) fun ret mem =>
      ∃ M : ℕ, ret = (M : ℤ) ∧ inv rounds M mem := by
  apply Meets.of_body hentry
  unfold primeGreedyLoopBody
  refine Ends.next (rounds*(roundTime+100)+10) (Ends.for
    (fun j σ => ∃ M : ℕ,
      σ.loc = frame [n,U,ab,bc,ac,s,M,cnt,top,act,gt,N,m,base,last,done,rounds,j] ∧
      inv j M σ.mem) rounds (roundTime+80) ?_ ?_ ?_ ?_ hrounds ?_) ?_
  · refine ⟨modulus, ?_, hstart⟩
    rw [update_frame_setLocal]
    rfl
  · rintro j ⟨loc,mem⟩ hj _ ⟨M,rfl,hinv⟩
    have hjlast : j ≤ last := by omega
    refine Ends.callTo (hround j hj M mem hinv) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨M', rfl, hnext⟩
      refine ⟨by simp, M', ?_, hnext⟩
      rw [update_frame_setLocal]
      simp [setLocal]
    · light_side
    · light_time
  · rintro ⟨loc,mem⟩ _ ⟨M,rfl,hinv⟩
    have := hfit rounds M mem hinv
    exact Ends.setTo (M : ℤ) ⟨M, rfl, hinv⟩ (by light_side) (by light_time)
  · rintro j ⟨loc,mem⟩ _ _ ⟨M,rfl,_⟩
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left rounds (show 1+(roundTime+80)+7 ≤ roundTime+100 by omega)
    omega
  · light_time

/-- Logical state for the live prefix, independent of its in-memory order. -/
structure PrimeGreedyState (initial : Finset ℕ) (base Q j modulus : ℕ)
    (mem : ℕ → ℤ) where
  selected : Finset ℕ
  selectedSubset : selected ⊆ initial
  selectedCard : selected.card = j
  modulusEq : modulus = ∏ p ∈ selected, p
  live : ℕ → ℕ
  liveRead : ∀ i < Q-j, mem (base+i) = (live i : ℤ)
  liveDistinct : ∀ i < Q-j, ∀ k < Q-j, live i = live k → i = k
  liveMem : ∀ p, (∃ i < Q-j, live i = p) ↔ p ∈ initial \ selected

theorem PrimeGreedyState.step {initial : Finset ℕ} {base Q j modulus chosen : ℕ}
    {mem mem' : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (hchosen : chosen < Q-j) (live' : ℕ → ℕ)
    (hread : ∀ i < Q-(j+1), mem' (base+i) = (live' i : ℤ))
    (hdistinct : ∀ i < Q-(j+1), ∀ k < Q-(j+1), live' i = live' k → i = k)
    (hmem : ∀ p, (∃ i < Q-(j+1), live' i = p) ↔
      (∃ i < Q-j, st.live i = p) ∧ p ≠ st.live chosen) :
    Nonempty (PrimeGreedyState initial base Q (j+1) (modulus*st.live chosen) mem') := by
  have hc := (st.liveMem (st.live chosen)).mp ⟨chosen, hchosen, rfl⟩
  obtain ⟨hin, hfresh⟩ := Finset.mem_sdiff.mp hc
  refine ⟨⟨insert (st.live chosen) st.selected, ?_, ?_, ?_, live', hread, hdistinct, ?_⟩⟩
  · exact Finset.insert_subset hin st.selectedSubset
  · rw [Finset.card_insert_of_notMem hfresh, st.selectedCard]
  · rw [Finset.prod_insert hfresh, ← st.modulusEq, mul_comm]
  · intro p
    rw [hmem, st.liveMem, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_insert]
    tauto

/-- Initialize the invariant from the materialized prime pool at modulus one. -/
def PrimeGreedyState.start {initial : Finset ℕ} {base Q : ℕ} {mem : ℕ → ℤ}
    (pool : ℕ → ℕ) (hread : ∀ i < Q, mem (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i < Q, ∀ k < Q, pool i = pool k → i = k)
    (hmem : ∀ p, (∃ i < Q, pool i = p) ↔ p ∈ initial) :
    PrimeGreedyState initial base Q 0 1 mem where
  selected := ∅
  selectedSubset := Finset.empty_subset _
  selectedCard := rfl
  modulusEq := by simp
  live := pool
  liveRead := hread
  liveDistinct := hdistinct
  liveMem := by simpa using hmem

/-- Initialize the logical greedy state directly from the sieve's
serialized output, with no separate enumeration premise. -/
def PrimeGreedyState.startFromPool {floor base : ℕ} {mem : ℕ → ℤ}
    (hpool : Seg mem base ((foldedPrimePoolList floor).map (fun p : ℕ => (p : ℤ)))) :
    PrimeGreedyState (foldedPrimePoolList floor).toFinset base (foldedPrimePoolList floor).length
      0 1 mem := by
  let ps := foldedPrimePoolList floor
  have hnd : ps.Nodup := (Finset.sort_nodup _ _).filter _
  have get (i : ℕ) (hi : i < ps.length) : ps.getD i 0 = ps[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  refine PrimeGreedyState.start (fun i => ps.getD i 0) ?_ ?_ ?_
  · intro i hi
    have hm := hpool i (by simpa [ps] using hi)
    simpa [ps, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hm
  · intro i hi k hk he
    rw [get i hi, get k hk] at he
    exact hnd.getElem_inj_iff.mp he
  · intro p
    change (∃ i < ps.length, ps.getD i 0 = p) ↔ p ∈ ps.toFinset
    rw [List.mem_toFinset]
    constructor
    · rintro ⟨i, hi, he⟩
      exact List.mem_iff_getElem.mpr ⟨i, hi, (get i hi).symm.trans he⟩
    · rintro hp
      obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hp
      exact ⟨i, hi, (get i hi).trans he⟩

/-- A modulus assembled from at most the allotted number of pool primes. -/
def FullFoldScheduledModulus (floor maxFactors modulus : ℕ) : Prop :=
  ∃ factors : List ℕ, factors.length ≤ maxFactors ∧ factors.prod = modulus ∧
    ∀ p ∈ factors, p ∈ foldedPrimePoolList floor

theorem PrimeGreedyState.scheduledModulus {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    {maxFactors : ℕ} (hj : j ≤ maxFactors) :
    FullFoldScheduledModulus floor maxFactors modulus := by
  refine ⟨st.selected.toList,by simpa [st.selectedCard] using hj,?_,?_⟩
  · simp [Finset.prod_toList,st.modulusEq]
  · intro p hp
    exact List.mem_toFinset.mp (st.selectedSubset (Finset.mem_toList.mp hp))

theorem PrimeGreedyState.scheduledTrial {floor base Q j modulus i : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    (hi : i < Q-j) {maxFactors : ℕ} (hj : j+1 ≤ maxFactors) :
    FullFoldScheduledModulus floor maxFactors (modulus*st.live i) := by
  refine ⟨st.selected.toList ++ [st.live i],by simpa [st.selectedCard] using hj,?_,?_⟩
  · simp [Finset.prod_toList,st.modulusEq]
  · intro p hp
    simp only [List.mem_append,Finset.mem_toList,List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact List.mem_toFinset.mp (st.selectedSubset hp)
    · exact List.mem_toFinset.mp (Finset.mem_sdiff.mp
        ((st.liveMem _).mp ⟨i,hi,rfl⟩)).1



/-- Reading by groups or by contiguous blocks visits exactly the same
incidence indices. -/
private theorem sum_blockMajor (N blocks : ℕ) (f : ℕ → ℕ) :
    (∑ g ∈ Finset.range N, ∑ b ∈ Finset.range blocks, f (b*N+g)) =
      ∑ i ∈ Finset.range (blocks*N), f i := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    simp only [Finset.sum_range_succ (n := b), Finset.sum_add_distrib]
    rw [ih, Nat.add_mul, one_mul, Finset.sum_range_add]

/-- When active incidences belong to unmarked pairs, the runtime argmin
score is the count over the same flat incidence set used for certification. -/
theorem remSum_eq_activeWitnessCount {W : Type*} [DecidableEq W]
    (N blocks t modulus : ℕ) (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ) (c : ℕ → ℕ)
    (block : ℕ → Finset W) (gap : ℕ → W → ℤ)
    (hunmarked : ∀ g < N, ∀ b < blocks, A (b*N+g) = true → D g = false)
    (hrow : ∀ g < N, G t g = aggrSum N g A c blocks)
    (hcount : ∀ i < blocks*N, c i = totalWitnessCount (block i) (gap i) modulus) :
    remSum D G t N =
      totalWitnessCount (((Finset.range (blocks*N)).filter fun i => A i = true).sigma block)
        (fun w => gap w.1 w.2) modulus := by
  unfold remSum
  calc
    _ = ∑ g ∈ Finset.range N, ∑ b ∈ Finset.range blocks,
        if A (b*N+g) then c (b*N+g) else 0 := by
      apply Finset.sum_congr rfl
      intro g hg
      have hg' := Finset.mem_range.mp hg
      rw [hrow g hg']
      unfold aggrSum
      cases hd : D g
      · simp
      · simp only [ite_true]
        symm
        apply Finset.sum_eq_zero
        intro b hb
        have ha : A (b*N+g) = false := by
          cases he : A (b*N+g)
          · rfl
          · have := hunmarked g hg' b (Finset.mem_range.mp hb) he
            simp [hd] at this
        simp [ha]
    _ = ∑ i ∈ Finset.range (blocks*N), if A i then c i else 0 :=
      sum_blockMajor N blocks (fun i => if A i then c i else 0)
    _ = _ := by
      unfold totalWitnessCount
      simp only [Finset.sum_sigma, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hcount i (Finset.mem_range.mp hi)]
      rfl

/-- Transfer the executable argmin guarantee to the contraction theorem,
regardless of the order in which the live pool is stored. -/
theorem PrimeGreedyState.contract {W : Type*}
    {initial : Finset ℕ} {base Q j modulus chosen P U cutoff : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hc : chosen < Q-j) (hmin : ∀ t < Q-j, score chosen ≤ score t)
    (hscore : ∀ t < Q-j, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (initial \ st.selected).card *
      (falseWitnesses witnesses gap (modulus*st.live chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card := by
  apply minimizingPrime_contract _ witnesses gap modulus P U cutoff hP hU
    (fun p hp => hprime p (Finset.mem_sdiff.mp hp).1)
    (fun p hp => hlarge p (Finset.mem_sdiff.mp hp).1) hbound
  intro p hp
  obtain ⟨t, ht, rfl⟩ := (st.liveMem p).mpr hp
  rw [← hscore chosen hc, ← hscore t ht]
  exact hmin t ht

/-- Count the live primes using the actual compact RAM prefix. -/
theorem PrimeGreedyState.liveCard {initial : Finset ℕ} {base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem) :
    (initial \ st.selected).card = Q-j := by
  have he : (Finset.range (Q-j)).image st.live = initial \ st.selected := by
    ext p
    simpa only [Finset.mem_image, Finset.mem_range] using st.liveMem p
  rw [← he, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi k hk heq
  exact st.liveDistinct i (Finset.mem_range.mp hi) k (Finset.mem_range.mp hk) heq


/-- Read the false-mass contraction in terms of the loop's live length. -/
theorem PrimeGreedyState.contract_liveLength {W : Type*}
    {initial : Finset ℕ} {base Q j modulus chosen P U cutoff : ℕ} {mem : ℕ → ℤ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hc : chosen < Q-j) (hmin : ∀ t < Q-j, score chosen ≤ score t)
    (hscore : ∀ t < Q-j, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (Q-j) * (falseWitnesses witnesses gap (modulus*st.live chosen)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card := by
  simpa only [st.liveCard] using st.contract witnesses gap score hc hmin hscore
    hP hU hprime hlarge hbound


/-- Propagate the scalar false-mass invariant through an actual choice.
The live length in the round contract supplies the averaging divisor. -/
theorem primeGreedy_decayStep {W : Type*} {Q j modulus p cutoff : ℕ} {rate : ℝ}
    (witnesses : Finset W) (gap : W → ℤ)
    (hlive : 0 < Q-j) (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hcontract : (Q-j) * (falseWitnesses witnesses gap (modulus*p)).card ≤
      cutoff * (falseWitnesses witnesses gap modulus).card)
    (hdecay : ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
      rate^j * (falseWitnesses witnesses gap 1).card) :
    ((falseWitnesses witnesses gap (modulus*p)).card : ℝ) ≤
      rate^(j+1) * (falseWitnesses witnesses gap 1).card := by
  let old := (falseWitnesses witnesses gap modulus).card
  let new := (falseWitnesses witnesses gap (modulus*p)).card
  have hliveR : (0 : ℝ) < (Q-j : ℕ) := by exact_mod_cast hlive
  have hc : ((Q-j : ℕ) : ℝ)*new ≤ (cutoff : ℝ)*old := by exact_mod_cast hcontract
  have hstep : (new : ℝ) ≤ rate*old := by
    apply le_of_mul_le_mul_left _ hliveR
    calc
      _ ≤ (cutoff : ℝ)*old := hc
      _ ≤ (rate*(Q-j : ℕ))*old := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  calc
    _ ≤ rate*old := hstep
    _ ≤ rate*(rate^j * (falseWitnesses witnesses gap 1).card) :=
      mul_le_mul_of_nonneg_left hdecay hrate
    _ = _ := by rw [pow_succ]; ring

/-- Advance the greedy-loop invariant from the concrete live-prefix
postcondition of a machine round. -/
theorem PrimeGreedyState.advance_round {W : Type*} {initial : Finset ℕ}
    {base Q j modulus last chosen P U cutoff protect gt : ℕ}
    {mem mem' : ℕ → ℤ} {rate : ℝ}
    (st : PrimeGreedyState initial base Q j modulus mem)
    (witnesses : Finset W) (gap : W → ℤ) (score : ℕ → ℕ)
    (hlast : last+1 = Q-j) (hc : chosen ≤ last) (hmin : ∀ t ≤ last, score chosen ≤ score t)
    (hscore : ∀ t ≤ last, score t = totalWitnessCount witnesses gap (modulus*st.live t))
    (hP : 0 < P) (hU : U < P^(cutoff+1))
    (hprime : ∀ p ∈ initial, p.Prime) (hlarge : ∀ p ∈ initial, P ≤ p)
    (hbound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U)
    (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hdecay : ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
      rate^j * (falseWitnesses witnesses gap 1).card)
    (hpa : protect ≤ base) (hpg : protect ≤ gt)
    (hframe : ∀ a < gt, Outside base (last+1) a → mem' a = mem a)
    (live : ℕ → ℕ) (hread : ∀ i < last, mem' (base+i) = (live i : ℤ))
    (hdistinct : ∀ i < last, ∀ k < last, live i = live k → i = k)
    (hlive : ∀ p, (∃ i < last, live i = p) ↔
      (∃ i ≤ last, st.live i = p) ∧ p ≠ st.live chosen) :
    Nonempty (PrimeGreedyState initial base Q (j+1) (modulus*st.live chosen) mem') ∧
      ((falseWitnesses witnesses gap (modulus*st.live chosen)).card : ℝ) ≤
        rate^(j+1) * (falseWitnesses witnesses gap 1).card ∧ Kept mem mem' protect := by
  have hnew : Q-(j+1) = last := by omega
  have hchosen : chosen < Q-j := by omega
  have hstep := st.step hchosen live (by simpa only [hnew] using hread)
    (by simpa only [hnew] using hdistinct) (by
      intro p
      rw [hnew, hlive, ← hlast]
      simp only [Nat.lt_add_one_iff])
  have hcontract := st.contract_liveLength witnesses gap score hchosen
    (fun t ht => hmin t (by omega)) (fun t ht => hscore t (by omega))
    hP hU hprime hlarge hbound
  exact ⟨hstep, primeGreedy_decayStep witnesses gap (by omega) hrate hratio hcontract hdecay,
    fun i hi => hframe i (by omega) (Or.inl (by omega))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Mark the pairs with an active positive incidence in one block.
The active and certificate addresses already point into that block. -/
def equalityMarkBlockBody : Stmt :=
  .for 4 (v 3)
    (.ite (M (v 0 +' v 4) =' k 1)
      (.ite (M (v 1 +' v 4) =' k 1) (.store (v 2 +' v 4) (k 1)) .skip) .skip) ;;
  .set 0 (k 0)

theorem equalityMarkBlock_meets {lim : Limits} {P : Program}
    {d entry act cert marks N : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some equalityMarkBlockBody)
    (hact : Arr μ act N fun i => bitB (A i))
    (hcert : Arr μ cert N fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+N ≤ lim.space) (hsc : cert+N ≤ lim.space) (hsm : marks+N ≤ lim.space)
    (hda : Apart marks N act N) (hdc : Apart marks N cert N)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [act,cert,marks,N] μ (45*N+15) fun _ μ' =>
      Arr μ' marks N (fun i => bitB (D i || (A i && decide (C i = .yes)))) ∧
      SameOutside μ μ' marks N := by
  apply Meets.of_body hentry
  unfold equalityMarkBlockBody
  let f := fun i => bitB (D i || (A i && decide (C i = .yes)))
  refine Ends.next _ (Ends.forFrame (fun j mem => mem = wrote μ marks f j) N
    wrote_zero.symm ?_ ?_ (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hmem
    subst mem
    have ha : wrote μ marks f j (act+j) = bitB (A j) :=
      (wrote_rest (by omega)).trans (hact j hj)
    have hc : wrote μ marks f j (cert+j) = trialCertificateCode (C j) :=
      (wrote_rest (by omega)).trans (hcert j hj)
    have hcode : |trialCertificateCode (C j)| ≤ lim.word := by
      cases C j <;> simp [trialCertificateCode] <;> omega
    have hbit : |bitB (A j)| ≤ lim.word := by cases A j <;> simp [bitB] <;> omega
    have hskip (he : f j = bitB (D j)) : wrote μ marks f j = wrote μ marks f (j+1) :=
      (wrote_succ_of_eq (μ := μ) (dst := marks) (f := f) (j := j)
        ((hmarks j hj).trans he.symm)).symm
    refine Ends.iteLast (fun hA => ?_) (fun hA => ?_) (by light_side [ha]) (by decide)
    · have hA' : A j = true := by simpa [ha, bitB] using hA
      refine Ends.iteLast (fun hC => ?_) (fun hC => ?_) (by light_side [hc]) (by decide)
      · have hC' : C j = .yes := by
          have hh : trialCertificateCode (C j) = 1 := by simpa [hc] using hC
          cases he : C j <;> simp [he, trialCertificateCode] at hh ⊢
        refine Ends.storeTo (marks+j) 1 ⟨by simp, ?_⟩ (by light_side) (by decide)
        rw [← wrote_succ]
        simp [f, hA', hC', bitB]
      · have hC' : C j ≠ .yes := by
          have hh : trialCertificateCode (C j) ≠ 1 := by simpa [hc] using hC
          intro he
          exact hh (by simp [he, trialCertificateCode])
        exact Ends.skip ⟨by simp, hskip (by simp [f, hC'])⟩
    · have hA' : A j = false := by simpa [ha, bitB] using hA
      exact Ends.skip ⟨by simp, hskip (by simp [f, hA'])⟩
  · intro mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := marks) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := marks) (f := f) (j := N) le_rfl⟩
      (by light_side) (by light_time)

/-- Remove decided incidences and every incidence of a marked pair. -/
def equalityPruneBlockBody : Stmt :=
  .for 4 (v 3)
    (.ite (M (v 1 +' v 4) =' k 2)
      (.ite (M (v 2 +' v 4) =' k 1) (.store (v 0 +' v 4) (k 0)) .skip)
      (.store (v 0 +' v 4) (k 0))) ;;
  .set 0 (k 0)

theorem equalityPruneBlock_meets {lim : Limits} {P : Program}
    {d entry act cert marks N : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some equalityPruneBlockBody)
    (hact : Arr μ act N fun i => bitB (A i))
    (hcert : Arr μ cert N fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+N ≤ lim.space) (hsc : cert+N ≤ lim.space) (hsm : marks+N ≤ lim.space)
    (hda : Apart act N marks N) (hdc : Apart act N cert N)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word) :
    Meets lim P entry d [act,cert,marks,N] μ (45*N+15) fun _ μ' =>
      Arr μ' act N (fun i => bitB (A i && decide (C i = .undecided) && !D i)) ∧
      SameOutside μ μ' act N := by
  apply Meets.of_body hentry
  unfold equalityPruneBlockBody
  let f := fun i => bitB (A i && decide (C i = .undecided) && !D i)
  refine Ends.next _ (Ends.forFrame (fun j mem => mem = wrote μ act f j) N
    wrote_zero.symm ?_ ?_ (by intros; light_side) (by omega) le_rfl) (by light_time)
  · intro j mem hj hmem
    subst mem
    have hd : wrote μ act f j (marks+j) = bitB (D j) :=
      (wrote_rest (by omega)).trans (hmarks j hj)
    have hc : wrote μ act f j (cert+j) = trialCertificateCode (C j) :=
      (wrote_rest (by omega)).trans (hcert j hj)
    have hcode : |trialCertificateCode (C j)| ≤ lim.word := by
      cases C j <;> simp [trialCertificateCode] <;> omega
    have hbit : |bitB (D j)| ≤ lim.word := by cases D j <;> simp [bitB] <;> omega
    have hzero (he : f j = 0) :
        Function.update (wrote μ act f j) (act+j) 0 = wrote μ act f (j+1) := by
      rw [← wrote_succ, he]
    refine Ends.iteLast (fun hC => ?_) (fun hC => ?_) (by light_side [hc]) (by decide)
    · have hC' : C j = .undecided := by
        have hh : trialCertificateCode (C j) = 2 := by simpa [hc] using hC
        cases he : C j <;> simp [he, trialCertificateCode] at hh ⊢
      refine Ends.iteLast (fun hD => ?_) (fun hD => ?_) (by light_side [hd]) (by decide)
      · have hD' : D j = true := by simpa [hd, bitB] using hD
        exact Ends.storeTo (act+j) 0 ⟨by simp, hzero (by simp [f, hD', bitB])⟩
          (by light_side) (by decide)
      · have hD' : D j = false := by simpa [hd, bitB] using hD
        exact Ends.skip ⟨by simp, (wrote_succ_of_eq (μ := μ) (dst := act) (f := f) (j := j)
          (by simpa [f, hD', hC'] using hact j hj)).symm⟩
    · have hC' : C j ≠ .undecided := by
        have hh : trialCertificateCode (C j) ≠ 2 := by simpa [hc] using hC
        intro he
        exact hh (by simp [he, trialCertificateCode])
      exact Ends.storeTo (act+j) 0 ⟨by simp, hzero (by simp [f, hC', bitB])⟩
        (by light_side) (by decide)
  · intro mem hm
    subst mem
    exact Ends.setTo 0 ⟨fun i hi => wrote_done (μ := μ) (dst := act) (f := f) hi,
      sameOutside_wrote (μ := μ) (dst := act) (f := f) (j := N) le_rfl⟩
      (by light_side) (by light_time)

/-- Pair marks after the first j blocks of a stage. -/
def equalityMarkPrefix (N : ℕ) (A D : ℕ → Bool) (C : ℕ → Certificate) : ℕ → ℕ → Bool
  | 0 => D
  | j+1 => fun g => equalityMarkPrefix N A D C j g ||
      (A (j*N+g) && decide (C (j*N+g) = .yes))

theorem equalityMarkPrefix_true (N : ℕ) (A D : ℕ → Bool) (C : ℕ → Certificate) (j g : ℕ) :
    equalityMarkPrefix N A D C j g = true ↔
      D g = true ∨ ∃ b < j, A (b*N+g) = true ∧ C (b*N+g) = .yes := by
  induction j with
  | zero => simp [equalityMarkPrefix]
  | succ j ih =>
    simp only [equalityMarkPrefix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ((hd | ⟨b,hb,ha,hc⟩) | ⟨ha,hc⟩)
      · exact Or.inl hd
      · exact Or.inr ⟨b, by omega, ha, hc⟩
      · exact Or.inr ⟨j, by omega, ha, hc⟩
    · rintro (hd | ⟨b,hb,ha,hc⟩)
      · exact Or.inl (Or.inl hd)
      · by_cases he : b = j
        · subst b
          exact Or.inr ⟨ha,hc⟩
        · exact Or.inl (Or.inr ⟨b, by omega, ha, hc⟩)

def equalityMarkAllBody (pBlock : ℕ) : Stmt :=
  .for 5 (v 4) (
    .call pBlock [v 0 +' v 5 *' v 3, v 1 +' v 5 *' v 3, v 2, v 3] 6) ;;
  .set 0 (k 0)

theorem equalityMarkAll_meets {lim : Limits} {P : Program}
    {d entry pBlock act cert marks N blocks : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityMarkAllBody pBlock))
    (hblock : P[pBlock]? = some equalityMarkBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (blocks*(45*N+80)+20) fun _ μ' =>
      Arr μ' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)) ∧
      SameOutside μ μ' marks N := by
  apply Meets.of_body hentry
  unfold equalityMarkAllBody
  refine Ends.next (blocks*(45*N+80)+10) (Ends.forScratch [6]
    (fun j mem => Arr mem marks N (fun g => bitB (equalityMarkPrefix N A D C j g)) ∧
      SameOutside μ mem marks N) blocks (45*N+60)
    ⟨hmarks, fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hblocks ?_) ?_
  · rintro j loc mem hj ⟨hm,hframe⟩
    have hmul : (j+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have ha : Arr mem (act+j*N) N fun g => bitB (A (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hact _ (by omega)
    have hc : Arr mem (cert+j*N) N fun g => trialCertificateCode (C (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hcert _ (by omega)
    refine Ends.callTo (equalityMarkBlock_meets hblock ha hc hm (by omega) (by omega)
      hsm (by unfold Apart at *; omega) (by unfold Apart at *; omega) hw hword)
      ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hm',hf'⟩
      exact ⟨hm', fun i hi => (hf' i hi).trans (hframe i hi)⟩
    · light_side
    · light_time
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left blocks (show 1+(45*N+60)+7 ≤ 45*N+80 by omega)
    omega
  · light_time

def equalityPruneAllBody (pBlock : ℕ) : Stmt :=
  .for 5 (v 4) (
    .call pBlock [v 0 +' v 5 *' v 3, v 1 +' v 5 *' v 3, v 2, v 3] 6) ;;
  .set 0 (k 0)

/-- Apply the finished global marks to every incidence block. -/
theorem equalityPruneAll_meets {lim : Limits} {P : Program}
    {d entry pBlock act cert marks N blocks : ℕ} {μ : ℕ → ℤ}
    {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityPruneAllBody pBlock))
    (hblock : P[pBlock]? = some equalityPruneBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart act (blocks*N) marks N)
    (hdc : Apart act (blocks*N) cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (blocks*(45*N+80)+20) fun _ μ' =>
      Arr μ' act (blocks*N) (fun i => bitB (A i && decide (C i = .undecided) && !D (i%N))) ∧
      SameOutside μ μ' act (blocks*N) := by
  apply Meets.of_body hentry
  unfold equalityPruneAllBody
  let f := fun i => bitB (A i && decide (C i = .undecided) && !D (i%N))
  refine Ends.next (blocks*(45*N+80)+10) (Ends.forScratch [6]
    (fun j mem => Arr mem act (blocks*N) (fun i => if i < j*N then f i else bitB (A i)) ∧
      SameOutside μ mem act (blocks*N)) blocks (45*N+60)
    ⟨by simpa using hact, fun _ _ => rfl⟩ ?_ ?_ ?_ (by simp) (by simp) hblocks ?_) ?_
  · rintro j loc mem hj ⟨ha,hframe⟩
    have hmul : (j+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
    rw [Nat.add_mul, one_mul] at hmul
    have hab : Arr mem (act+j*N) N fun g => bitB (A (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, ha _ (by omega)]
      simp
    have hc : Arr mem (cert+j*N) N fun g => trialCertificateCode (C (j*N+g)) := by
      intro g hg
      rw [Nat.add_assoc, hframe _ (by unfold Outside Apart at *; omega)]
      exact hcert _ (by omega)
    have hm : Arr mem marks N fun g => bitB (D g) := by
      intro g hg
      rw [hframe _ (by unfold Outside Apart at *; omega)]
      exact hmarks _ hg
    refine Ends.callTo (equalityPruneBlock_meets hblock hab hc hm (by omega)
      (by omega) hsm (by unfold Apart at *; omega) (by unfold Apart at *; omega) hw hword)
      ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hab',hf'⟩
      refine ⟨?_, fun i hi => (hf' i (by unfold Outside at *; omega)).trans (hframe i hi)⟩
      intro i hi
      change mem' (act+i) = if i < (j+1)*N then f i else bitB (A i)
      by_cases hinside : j*N ≤ i ∧ i < j*N+N
      · let g := i-j*N
        have hg : g < N := by dsimp [g]; omega
        have he : j*N+g = i := by dsimp [g]; omega
        have hmod : i % N = g := by
          rw [← he, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg]
        have hv := hab' g hg
        dsimp only at hv
        rw [Nat.add_assoc, he] at hv
        rw [if_pos (by rw [Nat.add_mul, one_mul]; omega)]
        simpa [f, hmod] using hv
      · rw [hf' (act+i) (by unfold Outside; omega), ha i hi]
        have he : (i < (j+1)*N) ↔ i < j*N := by rw [Nat.add_mul, one_mul]; omega
        simp [he]
    · light_side
    · light_time
  · rintro loc mem ⟨ha,hframe⟩
    exact Ends.setTo 0 ⟨fun i hi => by simpa [f, hi] using ha i hi, hframe⟩
      (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left blocks (show 1+(45*N+60)+7 ≤ 45*N+80 by omega)
    omega
  · light_time

/-- Complete the inter-stage transition after the certificate scan. -/
def equalityUpdateBody (pMark pPrune : ℕ) : Stmt :=
  .call pMark [v 0,v 1,v 2,v 3,v 4] 5 ;;
  .call pPrune [v 0,v 1,v 2,v 3,v 4] 0

theorem equalityUpdate_meets {lim : Limits} {P : Program}
    {d entry pMark pPrune pMarkBlock pPruneBlock act cert marks N blocks : ℕ}
    {μ : ℕ → ℤ} {A D : ℕ → Bool} {C : ℕ → Certificate}
    (hentry : P[entry]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hact : Arr μ act (blocks*N) fun i => bitB (A i))
    (hcert : Arr μ cert (blocks*N) fun i => trialCertificateCode (C i))
    (hmarks : Arr μ marks N fun i => bitB (D i))
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth) :
    Meets lim P entry d [act,cert,marks,N,blocks] μ (2*(blocks*(45*N+80)+20)+40) fun _ μ' =>
      Arr μ' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)) ∧
      Arr μ' act (blocks*N) (fun i =>
        bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N))) ∧
      (∀ i, Outside marks N i → Outside act (blocks*N) i → μ' i = μ i) := by
  apply Meets.of_body hentry
  unfold equalityUpdateBody
  refine Ends.callToThen (equalityMarkAll_meets hmEntry hmBlock hact hcert hmarks
    hsa hsc hsm hda hdc hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨hm,hframe⟩
    have ha : Arr mem act (blocks*N) fun i => bitB (A i) :=
      fun i hi => (hframe _ (by unfold Outside Apart at *; omega)).trans (hact i hi)
    have hc : Arr mem cert (blocks*N) fun i => trialCertificateCode (C i) :=
      fun i hi => (hframe _ (by unfold Outside Apart at *; omega)).trans (hcert i hi)
    refine Ends.callTo (equalityPruneAll_meets hpEntry hpBlock ha hc hm
      hsa hsc hsm (by unfold Apart at *; omega) hac hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨ha',hf'⟩
      exact ⟨fun i hi => (hf' _ (by unfold Outside Apart at *; omega)).trans (hm i hi), ha',
        fun i him hia => (hf' i hia).trans (hframe i him)⟩
    · light_side
    · light_time
  · light_side
  · light_time

/-- The two output arrays implement the finite-set transition used in the
stage contraction proof. -/
theorem equalityUpdate_eq_next {N blocks : ℕ} (hN : 0 < N)
    (A D : ℕ → Bool) (C : ℕ → Certificate) :
    let pair := fun i : Fin (blocks*N) => (⟨i.val % N, Nat.mod_lt _ hN⟩ : Fin N)
    let state : EqualityState (Fin (blocks*N)) (Fin N) :=
      ⟨Finset.univ.filter fun i => A i.val = true, Finset.univ.filter fun g => D g.val = true⟩
    let next := state.next pair (fun i => C i.val)
    (∀ g : Fin N, g ∈ next.marked ↔ equalityMarkPrefix N A D C blocks g.val = true) ∧
    (∀ i : Fin (blocks*N), i ∈ next.active ↔
      (A i.val && decide (C i.val = .undecided) &&
        !equalityMarkPrefix N A D C blocks (i.val % N)) = true) := by
  dsimp only
  have hm (g : Fin N) :
      g ∈ (Finset.univ.filter fun k : Fin N => D k.val = true) ∪
        ((Finset.univ.filter fun i : Fin (blocks*N) => A i.val = true).filter
          fun i => C i.val = .yes).image (fun i =>
            (⟨i.val % N, Nat.mod_lt _ hN⟩ : Fin N)) ↔
        equalityMarkPrefix N A D C blocks g.val = true := by
    rw [equalityMarkPrefix_true]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    apply or_congr_right
    constructor
    · rintro ⟨i, ⟨ha,hc⟩, hpair⟩
      have hg : i.val % N = g.val := congrArg Fin.val hpair
      have hb : i.val / N < blocks := (Nat.div_lt_iff_lt_mul hN).2 i.isLt
      have he : i.val / N * N + g.val = i.val := by
        rw [← hg, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
      exact ⟨i.val / N, hb, by simpa [he] using ha, by simpa [he] using hc⟩
    · rintro ⟨b,hb,ha,hc⟩
      have hmul : (b+1)*N ≤ blocks*N := Nat.mul_le_mul_right N (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      refine ⟨⟨b*N+g.val, by have := g.isLt; omega⟩, ⟨ha,hc⟩, Fin.ext ?_⟩
      change (b*N+g.val)%N = g.val
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt g.isLt]
  refine ⟨fun g => hm g, fun i => ?_⟩
  simp only [EqualityState.next, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  rw [hm]
  simp [and_assoc]

/-- Memory representation and termination budget for the outer equality loop. -/
structure EqualityStageMemory {cells N : ℕ} (pair : Fin cells → Fin N)
    (z : Fin cells → ℕ) (act marks stage : ℕ) (mem : ℕ → ℤ) where
  state : EqualityState (Fin cells) (Fin N)
  activeRead : ∀ i : Fin cells, mem (act+i.val) = bitB (decide (i ∈ state.active))
  marksRead : ∀ g : Fin N, mem (marks+g.val) = bitB (decide (g ∈ state.marked))
  activeUnmarked : ∀ i ∈ state.active, pair i ∉ state.marked
  correct : state.Invariant Finset.univ pair z
  budget : 2^stage * state.active.card ≤ cells

def EqualityStageMemory.start {cells N act marks : ℕ} {mem : ℕ → ℤ}
    (pair : Fin cells → Fin N) (z : Fin cells → ℕ)
    (ha : Arr mem act cells (fun _ => bitB true))
    (hm : Arr mem marks N (fun _ => bitB false)) :
    EqualityStageMemory pair z act marks 0 mem where
  state := ⟨Finset.univ, ∅⟩
  activeRead i := by simpa using ha i i.isLt
  marksRead g := by simpa using hm g g.isLt
  activeUnmarked := by simp
  correct := EqualityState.initial_invariant Finset.univ pair z
  budget := by simp

/-- The host's two output arrays can be used as the next loop state
whenever the certificate pass establishes soundness and contraction. -/
theorem EqualityStageMemory.step {N blocks act marks stage : ℕ} (hN : 0 < N)
    {mem mem' : ℕ → ℤ} {z : Fin (blocks*N) → ℕ}
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks stage mem)
    (A D : ℕ → Bool) (C : ℕ → Certificate)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hyes : ∀ i ∈ st.state.active, C i.val = .yes → 0 < z i)
    (hno : ∀ i ∈ st.state.active, C i.val = .no → z i = 0)
    (hhalf : 2*(st.state.next (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => C i.val)).active.card ≤ st.state.active.card)
    (hm : Arr mem' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)))
    (ha : Arr mem' act (blocks*N) (fun i =>
      bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N)))) :
    Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      z act marks (stage+1) mem') := by
  let pair := fun i : Fin (blocks*N) => (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N)
  have hstate : (⟨Finset.univ.filter fun i : Fin (blocks*N) => A i.val = true,
      Finset.univ.filter fun g : Fin N => D g.val = true⟩ :
      EqualityState (Fin (blocks*N)) (Fin N)) = st.state := by
    cases hs : st.state with
    | mk as ds =>
      congr 1
      · ext i
        simpa [hs] using hA i
      · ext g
        simpa [hs] using hD g
  have hp := equalityUpdate_eq_next (blocks := blocks) hN A D C
  dsimp only at hp
  rw [hstate] at hp
  have hbool {a b : Bool} (he : a = true ↔ b = true) : a = b := by
    cases a <;> cases b <;> simp_all
  refine ⟨⟨st.state.next pair (fun i => C i.val), ?_, ?_, ?_,
    EqualityState.next_invariant st.correct hyes hno, ?_⟩⟩
  · intro i
    rw [ha i i.isLt]
    apply congrArg bitB
    exact hbool (by simpa [pair] using (hp.2 i).symm)
  · intro g
    rw [hm g g.isLt]
    apply congrArg bitB
    exact hbool (by simpa [pair] using (hp.1 g).symm)
  · intro i hi
    exact (Finset.mem_filter.mp hi).2.2
  · rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hhalf).trans st.budget

theorem EqualityStageMemory.final {cells N act marks : ℕ} {mem : ℕ → ℤ}
    {pair : Fin cells → Fin N} {z : Fin cells → ℕ}
    (st : EqualityStageMemory pair z act marks (Nat.log 2 cells+1) mem)
    (g : Fin N) :
    mem (marks+g.val) = 1 ↔ ∃ i : Fin cells, pair i = g ∧ 0 < z i := by
  have hc : st.state.active.card = 0 := by
    by_contra hn
    have hpow := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) cells
    exact (not_lt_of_ge (le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)) st.budget)) hpow
  rw [st.marksRead]
  simpa [bitB] using EqualityState.answer_exact st.correct (Finset.card_eq_zero.mp hc) g

/-- A certification pass need only expose the charge for each undecided
incidence. The host derives halving from the accumulated false-mass bound,
without depending on a particular order for equally good primes. -/
theorem EqualityStageMemory.step_of_charges {N blocks act marks stage : ℕ} (hN : 0 < N)
    {mem mem' : ℕ → ℤ} {z : Fin (blocks*N) → ℕ}
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks stage mem)
    (A D : ℕ → Bool) (C : ℕ → Certificate)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hyes : ∀ i ∈ st.state.active, C i.val = .yes → 0 < z i)
    (hno : ∀ i ∈ st.state.active, C i.val = .no → z i = 0)
    (falseCount : Fin (blocks*N) → ℕ) (initialMass finalMass live cutoff rounds blockSize : ℕ)
    (rate : ℝ)
    (hcharge : ∀ i ∈ st.state.active, C i.val = .undecided →
      live-cutoff ≤ cutoff*falseCount i)
    (hfinal : ∑ i ∈ st.state.active, falseCount i = finalMass)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2) (hpool : 0 < live)
    (hratio : (cutoff : ℝ) ≤ rate*live) (hdecay : (finalMass : ℝ) ≤ rate^rounds*initialMass)
    (hinitial : initialMass ≤ blockSize * st.state.active.card)
    (henough : 4*(blockSize : ℝ)*rate^(rounds+1) ≤ 1)
    (hm : Arr mem' marks N (fun g => bitB (equalityMarkPrefix N A D C blocks g)))
    (ha : Arr mem' act (blocks*N) (fun i =>
      bitB (A i && decide (C i = .undecided) && !equalityMarkPrefix N A D C blocks (i%N)))) :
    Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      z act marks (stage+1) mem') := by
  apply EqualityStageMemory.step hN st A D C hA hD hyes hno _ hm ha
  let survivors := (st.state.next (fun i => (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N))
    (fun i => C i.val)).active
  have hsub : survivors ⊆ st.state.active := fun _ hi => (Finset.mem_filter.mp hi).1
  have hs := survivor_charge survivors falseCount live cutoff
    (fun i hi => hcharge i (hsub hi) (Finset.mem_filter.mp hi).2.1)
  have hmasses : ∑ i ∈ survivors, falseCount i ≤ finalMass := by
    rw [← hfinal]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  exact certificationDecay_halves initialMass finalMass live cutoff rounds _ _ blockSize rate
    hrate hhalf hpool hratio hdecay hinitial
    (hs.trans (Nat.mul_le_mul_left _ hmasses)) henough

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Initialize the full-fold stage's prime pool in ascending order and its
streaming certification minima at the block-size cap.
-/

namespace APSPResearch

open Light Light.Filter2

/-- Arguments are the dyadic pool start, temporary sieve output, filtered pool
output, sieve table, minima address, payload length, and count cap. -/
def foldedStageInitBody (pSieve pFilter pFill : ℕ) : Stmt :=
  .call pSieve [k 2 *' v 0 -' k 1,v 1,v 3] 7 ;;
  .call pFilter [v 1,v 7,v 0,v 2] 8 ;;
  .call pFill [v 4,v 5,v 6] 9 ;;
  .set 0 (v 8)

def foldedStageInitTime (floor len : ℕ) : ℕ :=
  sieveTime (2*floor-1) + tPoolFilter (2*floor) + fillTime len + 32

theorem foldedStageInit_meets
    {lim : Limits} {P : Program} {pEntry pSieve pFilter pFill d fr floor tmp pool table mins len cap : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d < lim.depth) (hfloor : 0 < floor)
    (hprefix : fr ≤ tmp)
    (htmp : tmp+2*floor ≤ pool)
    (hpool : pool+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hspace : mins+len ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word) :
    Meets lim P pEntry d [floor,tmp,pool,table,mins,len,cap] μ
      (foldedStageInitTime floor len)
      (fun ret μ' => ret = ((foldedPrimePoolList floor).length : ℤ) ∧
        SegN μ' pool (foldedPrimePoolList floor) ∧
        Seg μ' mins (List.replicate len (cap : ℤ)) ∧ Kept μ μ' fr) := by
  apply Meets.of_body hentry
  have hpred : 2*floor-1+1 = 2*floor := by omega
  have hsieveLim : Sieve.Pre lim (2*floor-1) tmp table :=
    ⟨hword, by omega, by omega, by omega⟩
  have hcast : ((2*floor-1 : ℕ) : ℤ) = 2*(floor : ℤ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have htwice : (2 : ℤ)*(floor : ℤ) ≤ lim.word := by omega
  have hupper : (Nat.primesLE (2*floor-1)).card ≤ 2*floor := by
    rw [← Sieve.length_primesBelow, hpred]
    exact (List.length_filter_le _ _).trans (by simp)
  let first := (Nat.primesLE (2*floor-1)).sort (· ≤ ·)
  have hlen : first.length = (Nat.primesLE (2*floor-1)).card := Finset.length_sort _
  have hfirst (p : ℕ) (hp : p ∈ first) : p < 2*floor := by
    dsimp [first] at hp
    rw [Finset.mem_sort, Nat.mem_primesLE] at hp
    omega
  unfold foldedStageInitBody
  have hs := sieve_meets (d := d+1) (μ := μ) hsieve hsieveLim
  light_call hs using hcast, foldedStageInitTime with r ν hout
  obtain ⟨hr,hseg,hframe⟩ := hout
  have hf := poolFilter_meets (d := d+1) (R := floor) (W := 2*floor) (dst := pool) hfilter hseg hlen hfirst
    (by omega) (by omega) (Or.inl (by omega)) hword (by omega)
  have hf' := hf.mono_time (T' := tPoolFilter (2*floor)) (by unfold tPoolFilter; omega)
  light_call hf' using hr, foldedStageInitTime with q ν' hfiltered
  obtain ⟨hq,hpoolSeg,hfilterFrame⟩ := hfiltered
  change q = ((foldedPrimePoolList floor).length : ℤ) at hq
  change SegN ν' pool (foldedPrimePoolList floor) at hpoolSeg
  have hcountBound : (foldedPrimePoolList floor).length ≤ floor := foldedPrimePoolList_length_le hfloor
  have hfillExec := fill_meets (d := d+1) (μ := ν') (dst := mins) (n := len) (x := (cap : ℤ))
    hfill hword hspace
  light_call hfillExec using foldedStageInitTime with unused ν'' hfilled
  obtain ⟨hcap,hfillFrame⟩ := hfilled
  have hqword : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word := by omega
  light_set ((foldedPrimePoolList floor).length : ℤ) using hq, foldedStageInitTime
  refine ⟨by simp [frame,setLocal], hpoolSeg.congr ?_, hcap, ?_⟩
  · intro i hi
    exact hfillFrame _ (Or.inl (by
      simp only [List.length_map] at hi
      omega))
  · intro a ha
    change ν'' a = μ a
    rw [hfillFrame a (Or.inl (by omega)), hfilterFrame a (Or.inl (by omega)),
      hframe a ⟨Or.inl (by omega), Or.inl (by omega)⟩]


/-- Round a natural cutoff up to the first dyadic value that meets it. -/
def dyadicCeilBody : Stmt :=
  .set 1 (k 1) ;;
  .while (v 1 <' v 0) (.set 1 (v 1 *' k 2)) ;;
  .set 0 (v 1)

def dyadicCeilTime (guard : ℕ) : ℕ := 12*Nat.clog 2 guard+8

theorem dyadicCeil_meets
    {lim : Limits} {P : Program} {p d guard : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some dyadicCeilBody)
    (hword : (2 : ℤ)^Nat.clog 2 guard ≤ lim.word) :
    Meets lim P p d [guard] μ (dyadicCeilTime guard)
      (fun ret μ' => ret = (2 : ℤ)^Nat.clog 2 guard ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let bits := Nat.clog 2 guard
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(guard : ℤ),(2 : ℤ)^j], μ⟩
  have hpow (j : ℕ) (hj : j ≤ bits) : (2 : ℤ)^j ≤ lim.word :=
    (pow_le_pow_right₀ (by decide) hj).trans hword
  have h1 : (1 : ℤ) ≤ lim.word := by simpa using hpow 0 (Nat.zero_le bits)
  unfold dyadicCeilBody
  light_set 1 using dyadicCeilTime
  have hloop : Ends lim P d (.while (v 1 <' v 0) (.set 1 (v 1 *' k 2)))
      ⟨frame [(guard : ℤ),1],μ⟩ (12*bits+4) (Inv bits) := by
    refine Ends.whileConst Inv bits (Stmt.set 1 (v 1 *' k 2)).blockCost ?_ ?_ ?_ ?_
    · simp [Inv]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hguardN := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mp hj
      have hguard : (2 : ℤ)^j < guard := by exact_mod_cast hguardN
      have hword2 : (2 : ℤ) ≤ lim.word := by simpa using hpow 1 (by omega)
      have hnext := hpow (j+1) hj
      have hnext0 : (0 : ℤ) ≤ (2 : ℤ)^(j+1) := by positivity
      refine ⟨by light_side,by light_side [hguard],?_⟩
      light_set ((2 : ℤ)^(j+1)) using pow_succ
      rfl
    · intro σ hσ
      change σ = _ at hσ
      subst σ
      have hguard : (guard : ℤ) ≤ (2 : ℤ)^bits := by
        exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) guard
      exact ⟨by light_side,by light_side [not_lt.mpr hguard],rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by simp [dyadicCeilTime,bits,Expr.cost])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set ((2 : ℤ)^bits) using dyadicCeilTime, bits
  exact ⟨rfl,rfl⟩


/-- Compute the pool start from the supplied unrounded guard before preparing
the stage buffers. The remaining arguments follow `foldedStageInitBody`. -/
def foldedStageInitFromGuardBody (pCeil pInit : ℕ) : Stmt :=
  .call pCeil [v 0] 7 ;;
  .call pInit [v 7,v 1,v 2,v 3,v 4,v 5,v 6] 8 ;;
  .set 0 (v 8)

theorem foldedStageInitFromGuard_meets
    {lim : Limits} {P : Program}
    {pEntry pCeil pInit pSieve pFilter pFill d fr guard tmp pool table mins len cap : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (foldedStageInitFromGuardBody pCeil pInit))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hinit : P[pInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d+1 < lim.depth) (hprefix : fr ≤ tmp)
    (htmp : tmp+2*2^Nat.clog 2 guard ≤ pool)
    (hpool : pool+2*2^Nat.clog 2 guard ≤ table)
    (htable : table+2*2^Nat.clog 2 guard ≤ mins)
    (hspace : mins+len ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*2^Nat.clog 2 guard+1 : ℕ) ≤ lim.word) :
    let floor : ℕ := 2^Nat.clog 2 guard
    Meets lim P pEntry d [guard,tmp,pool,table,mins,len,cap] μ
      (dyadicCeilTime guard + foldedStageInitTime floor len + 14)
      (fun ret μ' => ret = ((foldedPrimePoolList floor).length : ℤ) ∧
        SegN μ' pool (foldedPrimePoolList floor) ∧
        Seg μ' mins (List.replicate len (cap : ℤ)) ∧ Kept μ μ' fr) := by
  dsimp only
  apply Meets.of_body hentry
  let floor : ℕ := 2^Nat.clog 2 guard
  have hfloor : 0 < floor := by dsimp [floor]; positivity
  have hceilWordN : (floor : ℤ) ≤ lim.word := by
    change (4*floor+1 : ℕ) ≤ lim.word at hsize
    omega
  have hceilWord : (2 : ℤ)^Nat.clog 2 guard ≤ lim.word := by exact_mod_cast hceilWordN
  have he := dyadicCeil_meets (d := d+1) (μ := μ) hceil hceilWord
  unfold foldedStageInitFromGuardBody
  light_call he with ret ν hpost
  obtain ⟨hret,hmem⟩ := hpost
  subst ν
  have hretNat : ret = (floor : ℤ) := by simpa [floor] using hret
  have hi := foldedStageInit_meets (d := d+1) (μ := μ) (cap := cap) hinit hsieve hfilter hfill
    hdepth hfloor hprefix htmp hpool htable hspace hword hsize
  light_call hi using hretNat, floor with count ν' hf
  have hbound := foldedPrimePoolList_length_le hfloor
  have hcount : count = ((foldedPrimePoolList floor).length : ℤ) := hf.1
  have hcountWord : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word := by omega
  light_set ((foldedPrimePoolList floor).length : ℤ) using hcount, floor
  simpa [frame,setLocal,floor] using hf.2

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Native-word arithmetic for the full-fold schedule guard. Saturating the
power at the comparison threshold avoids large intermediate values.
-/

namespace APSPResearch

open Light

def cappedPowerStep : Stmt :=
  .set 3 (v 3 *' v 0) ;;
  .ite (v 2 <' v 3) (.set 3 (v 2)) .skip

/-- Return min(cap, base^exponent), with positive cap. -/
def cappedPowerBody : Stmt :=
  .set 3 (k 1) ;;
  .for 4 (v 1) cappedPowerStep ;;
  .set 0 (v 3)

def cappedPowerTime (exponent : ℕ) : ℕ := 24*exponent+10

private theorem cappedPower_step (cap base j : ℕ) :
    min cap (min cap (base^j) * base) = min cap (base^(j+1)) := by
  rw [pow_succ]
  by_cases hb : base = 0
  · simp [hb]
  by_cases h : base^j ≤ cap
  · rw [Nat.min_eq_right h]
  · have hd := (Nat.le_of_lt (Nat.lt_of_not_ge h))
    have hb' : 1 ≤ base := by omega
    have hc : cap ≤ cap*base := by simpa using Nat.mul_le_mul_left cap hb'
    have hp : cap ≤ base^j*base := hc.trans (Nat.mul_le_mul_right base hd)
    rw [Nat.min_eq_left hd, Nat.min_eq_left hc, Nat.min_eq_left hp]

theorem cappedPower_meets
    {lim : Limits} {P : Program} {p d base exponent cap : ℕ} {μ : ℕ → ℤ}
    (hentry : P[p]? = some cappedPowerBody) (hcap : 0 < cap)
    (hcapWord : (cap : ℤ) ≤ lim.word) (hexpWord : (exponent : ℤ) ≤ lim.word)
    (hprodWord : (cap : ℤ)*base ≤ lim.word) :
    Meets lim P p d [base,exponent,cap] μ (cappedPowerTime exponent)
      (fun ret μ' => ret = ((min cap (base^exponent) : ℕ) : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let value (j : ℕ) := min cap (base^j)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(base : ℤ),exponent,cap,value j,j],μ⟩
  have h1 : (1 : ℤ) ≤ lim.word := by omega
  unfold cappedPowerBody
  light_set 1 using cappedPowerTime
  have hloop : Ends lim P d (.for 4 (v 1) cappedPowerStep)
      ⟨frame [(base : ℤ),exponent,cap,1],μ⟩ (24*exponent+6) (Inv exponent) := by
    refine Ends.for Inv exponent cappedPowerStep.blockCost ?_ ?_ ?_ ?_ hexpWord ?_
    · simp only [Inv,update_frame_setLocal]
      have hv : value 0 = 1 := by simp only [value,pow_zero,Nat.min_eq_right (show 1 ≤ cap by omega)]
      simp [hv,setLocal]
    · intro j σ _ _ hσ
      change σ = _ at hσ
      subst σ
      have hv : (value j : ℤ) ≤ cap := by exact_mod_cast min_le_left cap (base^j)
      have hprod := (mul_le_mul_of_nonneg_right hv (show (0 : ℤ) ≤ base by positivity)).trans hprodWord
      have hprod0 : (0 : ℤ) ≤ (value j : ℤ)*base := by positivity
      unfold cappedPowerStep
      light_set ((value j : ℤ)*base)
      light_if hp hn : cap < value j*base
      · light_set (cap : ℤ)
        have hs : value (j+1) = cap := (cappedPower_step cap base j).symm.trans (Nat.min_eq_left hp.le)
        simp [Inv,update_frame_setLocal,setLocal,hs,Nat.cast_add]
      · light_skip
        have hle : value j * base ≤ cap := by omega
        have hs : value (j+1) = value j*base :=
          (cappedPower_step cap base j).symm.trans (Nat.min_eq_right hle)
        simp [Inv,update_frame_setLocal,setLocal,hs,Nat.cast_add,Nat.cast_mul]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      simp
    · simp [cappedPowerStep,Cond.cost,Expr.cost,Nat.mul_comm]
      omega
  refine Ends.pieceThen hloop ?_ (by simp [cappedPowerTime,Expr.cost])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set (value exponent : ℤ) using cappedPowerTime
  exact ⟨by simp [value,setLocal,frame],rfl⟩


/-- Test the next root bit against the capped power threshold. -/
def cutoffRootStep (pPow : ℕ) : Stmt :=
  .set 6 (v 5 +' M (v 2 +' (v 3 -' v 4 -' k 1))) ;;
  .call pPow [v 6,v 1,v 0] 7 ;;
  .ite (v 7 <' v 0) (.set 5 (v 6)) .skip

/-- Arguments are the positive target, positive exponent, powers table
address, and its length. Return the least integer whose power reaches target. -/
def cutoffRootBody (pPow : ℕ) : Stmt :=
  .set 5 (k 0) ;;
  .for 4 (v 3) (cutoffRootStep pPow) ;;
  .set 0 (v 5 +' k 1)

def cutoffRootTime (target exponent : ℕ) : ℕ :=
  Nat.size target * (cappedPowerTime exponent+34)+12

theorem cutoffRoot_meets
    {lim : Limits} {P : Program} {pEntry pPow d target exponent powers : ℕ} {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (cutoffRootBody pPow))
    (hpow : P[pPow]? = some cappedPowerBody) (hdepth : d < lim.depth)
    (hpos : 0 < target) (hexp : 0 < exponent)
    (hseg : Seg μ powers (powList 2 (Nat.size target)))
    (hspace : powers+Nat.size target ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word) (hexpWord : (exponent : ℤ) ≤ lim.word)
    (hprod : (target : ℤ)*(2 * 2^Nat.size target) ≤ lim.word) :
    Meets lim P pEntry d [target,exponent,powers,Nat.size target] μ (cutoffRootTime target exponent)
      (fun ret μ' => ret = ((Nat.nthRoot exponent (target-1)+1 : ℕ) : ℤ) ∧ μ' = μ) := by
  apply Meets.of_body hentry
  let bits := Nat.size target
  let root := Nat.nthRoot exponent (target-1)
  let args : List ℤ := [target,exponent,powers,bits]
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (acc : ℕ) (probe tested : ℤ), acc ≤ root ∧ root < acc+2^(bits-j) ∧
      σ = ⟨frame (args ++ [(j : ℤ),acc,probe,tested]), μ⟩
  have hroot : root^exponent < target := by
    have hs := Nat.pow_nthRoot_le (n := exponent) (a := target-1) (.inl hexp.ne')
    dsimp [root]
    omega
  have htest (a : ℕ) : a^exponent < target ↔ a ≤ root := by
    constructor
    · intro ha
      by_contra! hg
      have hp := Nat.pow_le_pow_left (show root+1 ≤ a by omega) exponent
      have hs := Nat.lt_pow_nthRoot_add_one hexp.ne' (target-1)
      change target-1 < (root+1)^exponent at hs
      omega
    · intro ha
      exact (Nat.pow_le_pow_left ha _).trans_lt hroot
  have hroot' : root < target := by
    have hr : root ≤ root^exponent := by
      by_cases hz : root = 0
      · simp [hz]
      · simpa using Nat.pow_le_pow_right (show 0 < root by omega) (show 1 ≤ exponent by omega)
    omega
  have htbits : target < 2^bits := Nat.lt_size_self target
  have htargetWord : (target : ℤ) ≤ lim.word := by
    have hz : (1 : ℤ) ≤ 2*2^bits := one_le_mul_of_one_le_of_one_le (by decide) (one_le_pow₀ (by decide))
    exact (le_mul_of_one_le_right (by positivity) hz).trans hprod
  have hfullWord : (2 : ℤ)*2^bits ≤ lim.word := by
    exact (le_mul_of_one_le_left (by positivity) (show (1 : ℤ) ≤ target by omega)).trans hprod
  have hone : (1 : ℤ) ≤ lim.word := by omega
  have hbitsWord : (bits : ℤ) ≤ lim.word := by
    change powers + bits ≤ lim.space at hspace
    omega
  unfold cutoffRootBody
  light_set 0 using cutoffRootTime
  have hloop : Ends lim P d (.for 4 (v 3) (cutoffRootStep pPow))
      ⟨frame (args ++ [0,0]),μ⟩ (bits*(cappedPowerTime exponent+34)+6) (Inv bits) := by
    refine Ends.for Inv bits (cappedPowerTime exponent+26) ?_ ?_ ?_ ?_ hbitsWord ?_
    · refine ⟨0,0,0,by omega,by simpa using hroot'.trans htbits,?_⟩
      simp only [args,update_frame_setLocal,Nat.cast_zero]
      congr 1
      exact (frame_append_zeros [target,exponent,powers,bits,0,0] 2).symm
    · rintro j σ hj _ ⟨acc,probe,tested,hacc,hrem,rfl⟩
      let idx := bits-(j+1)
      let bit := 2^idx
      let candidate := acc+bit
      have hidx : idx < bits := by dsimp [idx]; omega
      have hsub : ((bits : ℤ)-j-1).toNat = idx := by dsimp [idx]; omega
      have heq : bits-j = idx+1 := by dsimp [idx]; omega
      have hstep : root < acc+bit+bit := by rw [heq,pow_succ] at hrem; dsimp [bit]; omega
      have hread : μ (powers+idx) = (bit : ℤ) := by
        rw [hseg.get (by simpa [bits] using hidx),getElem_powList]
      have hbit : bit ≤ 2^bits := Nat.pow_le_pow_right (by decide) hidx.le
      have hcand : (candidate : ℤ) ≤ 2*2^bits := by
        have hn : candidate ≤ 2*2^bits := by dsimp [candidate]; omega
        exact_mod_cast hn
      have hcandWord := hcand.trans hfullWord
      have hcandProd : (target : ℤ)*candidate ≤ lim.word :=
        (mul_le_mul_of_nonneg_left hcand (by positivity)).trans hprod
      have hreadAddr :
          ((powers : ℤ)+((bits : ℤ)-j-1)).toNat = powers+idx := by dsimp [idx]; omega
      unfold cutoffRootStep
      light_set (candidate : ℤ) using args,hreadAddr,hread,candidate,Nat.cast_add
      have hc := cappedPower_meets (d := d+1) (μ := μ) hpow hpos htargetWord hexpWord hcandProd
      light_call hc using args with ret ν hpost
      obtain ⟨hret,hmem⟩ := hpost
      subst ν
      have test : ret < (target : ℤ) ↔ candidate ≤ root := by
        rw [hret, Nat.cast_lt]
        simpa only [min_lt_iff, lt_irrefl, false_or] using htest candidate
      light_if hy hn : candidate ≤ root using args,test
      · light_set (candidate : ℤ) using args
        refine ⟨by simp [args],candidate,candidate,ret,hy,by dsimp [candidate]; omega,?_⟩
        simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
      · light_skip
        refine ⟨by simp [args],acc,candidate,ret,hacc,Nat.lt_of_not_ge hn,?_⟩
        simp [args,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨acc,probe,tested,_,_,rfl⟩
      simp [args]
    · simp [Expr.cost]
      ring_nf
      exact le_rfl
  refine Ends.pieceThen hloop ?_ (by simp [cutoffRootTime,bits,Expr.cost])
  rintro σ ⟨acc,probe,tested,hacc,hrem,rfl⟩
  have ha : acc = root := by simp only [Nat.sub_self,pow_zero] at hrem; omega
  have hrootWord : (root : ℤ)+1 ≤ lim.word := by omega
  light_set ((root+1 : ℕ) : ℤ) using args,ha,Nat.cast_add,cutoffRootTime,bits
  exact ⟨by simp [args,root,setLocal,frame],rfl⟩


/-- The parameter chosen from the prime-density constant multiplies the
actual gap bit length. -/
def scheduleGapBits (inflation gapBound : ℕ) : ℕ :=
  inflation * Nat.size gapBound

def scheduleCutoffGuard (cutoff inflation gapBound block rounds : ℕ) : ℕ :=
  let gapBits := scheduleGapBits inflation gapBound
  let root := rationalPowerBlockSize (4*block) 1 rounds
  max cutoff (max (8*gapBits) (4*gapBits*root))

private theorem rangeRoot_two_le {block rounds : ℕ} (hb : 0 < block) (hr : 0 < rounds) :
    2 ≤ rationalPowerBlockSize (4*block) 1 rounds := by
  by_contra! hu
  have h := Nat.lt_pow_nthRoot_add_one hr.ne' (4*block-1)
  have hs : Nat.nthRoot rounds (4*block-1) + 1 ≤ 1 := by
    simpa [rationalPowerBlockSize] using (show rationalPowerBlockSize (4*block) 1 rounds ≤ 1 by omega)
  have ht := Nat.pow_le_pow_left hs rounds
  simp only [one_pow] at ht
  omega

theorem scheduleCutoffGuard_eq (cutoff inflation gapBound : ℕ) {block rounds : ℕ}
    (hb : 0 < block) (hr : 0 < rounds) :
    scheduleCutoffGuard cutoff inflation gapBound block rounds =
      max cutoff (4*scheduleGapBits inflation gapBound*rationalPowerBlockSize (4*block) 1 rounds) := by
  unfold scheduleCutoffGuard
  dsimp only
  have hh := Nat.mul_le_mul_left (4*scheduleGapBits inflation gapBound) (rangeRoot_two_le hb hr)
  rw [max_eq_right (show 8*scheduleGapBits inflation gapBound ≤ _ by omega)]

/-- Compute the unrounded cutoff from [fixed cutoff, gap bound, block size,
round count, power table address, density inflation]. -/
def scheduleCutoffGuardBody (pBits pTable pRoot : ℕ) : Stmt :=
  .set 6 (k 4 *' v 2) ;;
  .call pBits [v 6] 7 ;;
  .call pTable [v 4,v 7,k 2] 8 ;;
  .call pRoot [v 6,v 3,v 4,v 7] 9 ;;
  .call pBits [v 1] 10 ;;
  .set 10 (v 5 *' v 10) ;;
  .set 11 (k 4 *' v 10 *' v 9) ;;
  .ite (v 0 <' v 11) (.set 0 (v 11)) .skip

def scheduleCutoffGuardTime (gapBound block rounds : ℕ) : ℕ :=
  blockBitsTime (4*block) + powTableTime (Nat.size (4*block)) +
    cutoffRootTime (4*block) rounds + blockBitsTime gapBound + 48

theorem scheduleCutoffGuard_meets
    {lim : Limits} {P : Program} {pEntry pBits pTable pRoot pPower d cutoff gapBound block rounds powers inflation : ℕ}
    {μ : ℕ → ℤ}
    (hentry : P[pEntry]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hbits : P[pBits]? = some blockBitsBody)
    (htable : P[pTable]? = some powTableBody)
    (hroot : P[pRoot]? = some (cutoffRootBody pPower))
    (hpower : P[pPower]? = some cappedPowerBody)
    (hdepth : d+1 < lim.depth)
    (hb : 0 < block) (hr : 0 < rounds)
    (hspace : powers+Nat.size (4*block) ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hrWord : (rounds : ℤ) ≤ lim.word)
    (hfour : 4 ≤ lim.word)
    (hblockWord : (4*block : ℕ)*(2 * (2 : ℤ)^Nat.size (4*block)) ≤ lim.word)
    (hgapWord : (2 : ℤ)^Nat.size gapBound ≤ lim.word)
    (hgapBitsWord : (Nat.size gapBound : ℤ) ≤ lim.word)
    (hprod : (4*scheduleGapBits inflation gapBound *
      rationalPowerBlockSize (4*block) 1 rounds : ℕ) ≤ lim.word) :
    Meets lim P pEntry d [cutoff,gapBound,block,rounds,powers,inflation] μ
      (scheduleCutoffGuardTime gapBound block rounds)
      (fun ret μ' => ret = (scheduleCutoffGuard cutoff inflation gapBound block rounds : ℤ) ∧
        SameOutside μ μ' powers (Nat.size (4*block))) := by
  apply Meets.of_body hentry
  let target := 4*block
  let bits := Nat.size target
  let root := rationalPowerBlockSize target 1 rounds
  let gapBits := scheduleGapBits inflation gapBound
  have htarget : 0 < target := by dsimp [target]; omega
  have htargetPower : (2 : ℤ)^bits ≤ lim.word := by
    have ht : (1 : ℤ) ≤ (target : ℤ)*2 := by omega
    have hx := le_mul_of_one_le_left (show (0 : ℤ) ≤ 2^bits by positivity) ht
    exact hx.trans (by change (target : ℤ)*(2*2^bits) ≤ lim.word at hblockWord; simpa only [mul_assoc] using hblockWord)
  have htargetWord : (target : ℤ) ≤ lim.word := by
    have ht : (target : ℤ) < (2 : ℤ)^bits := by exact_mod_cast Nat.lt_size_self target
    omega
  have hbitsWord : (bits : ℤ) ≤ lim.word := by change powers+bits ≤ lim.space at hspace; omega
  have htwo : (2 : ℤ) ≤ lim.word := by omega
  have hrootPos : 2 ≤ root := rangeRoot_two_le hb hr
  have hscaleWord : (4 * (gapBits : ℤ)) ≤ lim.word := by
    have hs : 4*gapBits ≤ 4*gapBits*root := by
      exact (le_mul_of_one_le_right (by positivity) (show 1 ≤ root by omega))
    exact (by exact_mod_cast hs : (4 : ℤ)*gapBits ≤ (4 : ℤ)*gapBits*root).trans (by exact_mod_cast hprod)
  have hgapSmall : (gapBits : ℤ) ≤ lim.word := by omega
  have hprodZ : (4 : ℤ)*gapBits*root ≤ lim.word := by exact_mod_cast hprod
  have hprod0 : (0 : ℤ) ≤ (4 : ℤ)*gapBits*root := by positivity
  have hscale0 : (0 : ℤ) ≤ 4*(gapBits : ℤ) := by positivity
  have htEq : blockBitsTime target = blockBitsTime (block*4) := by simp only [target,Nat.mul_comm 4 block]
  have hpEq : powTableTime bits = powTableTime (Nat.size (block*4)) := by simp only [bits,target,Nat.mul_comm 4 block]
  have hrEq : cutoffRootTime target rounds = cutoffRootTime (block*4) rounds := by simp only [target,Nat.mul_comm 4 block]
  unfold scheduleCutoffGuardBody scheduleCutoffGuardTime
  light_set (target : ℤ) using target,Nat.cast_mul
  have hbexec := blockBits_meets (d := d+1) (μ := μ) hbits htargetPower hbitsWord
  light_call hbexec using target,Nat.mul_comm with ret ν hpost
  obtain ⟨hbret,hbmem⟩ := hpost
  subst ν
  subst ret
  have hpowBound (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj :
      ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans htargetPower
  have hp := powTable_meets (d := d+1) (μ := μ) htable hwords hspace hpowBound
  light_call hp using target,bits,Nat.mul_comm with unused ν' htablePost
  obtain ⟨hseg,hframe⟩ := htablePost
  have he := cutoffRoot_meets (d := d+1) hroot hpower hdepth htarget hr hseg hspace hwords hrWord hblockWord
  light_call he using target,bits,Nat.mul_comm with r ν'' hrootPost
  obtain ⟨hrootRet,hrootMem⟩ := hrootPost
  subst ν''
  have hrootZ : r = (root : ℤ) := by simpa [root,rationalPowerBlockSize] using hrootRet
  have hg := blockBits_meets (d := d+1) (μ := ν') hbits hgapWord hgapBitsWord
  light_call hg with g ν'' hgapPost
  obtain ⟨hgret,hgmem⟩ := hgapPost
  subst ν''
  have hgapZ : (gapBits : ℤ) = (inflation : ℤ)*Nat.size gapBound := by simp [gapBits,scheduleGapBits]
  light_set (gapBits : ℤ) using hgret,← hgapZ
  light_set ((4 : ℤ)*gapBits*root) using hrootZ
  light_if hc hn : (cutoff : ℤ) < (4 : ℤ)*gapBits*root
  · light_set ((4 : ℤ)*gapBits*root)
    refine ⟨?_,hframe⟩
    have hguard := scheduleCutoffGuard_eq cutoff inflation gapBound hb hr
    rw [hguard, Nat.max_eq_right (by exact_mod_cast hc.le)]
    simp [frame,setLocal,root,gapBits,target]
  · light_skip
    refine ⟨?_,hframe⟩
    have hguard := scheduleCutoffGuard_eq cutoff inflation gapBound hb hr
    rw [hguard, Nat.max_eq_left (by exact_mod_cast (le_of_not_gt hn))]
    simp [frame,setLocal]


/-- A fixed integer inflation implements the analytic gap-bit guard for
every positive gap bound, using its actual bit length. -/
theorem scheduleGapBits_sufficient (c : ℝ) (hc : 0 < c) :
    ∃ inflation : ℕ, 1 ≤ inflation ∧ ∀ {gapBound : ℕ}, 0 < gapBound →
      Real.log gapBound ≤ 4*c*(scheduleGapBits inflation gapBound : ℝ) := by
  obtain ⟨a,ha⟩ := exists_nat_ge (Real.log 2/(4*c))
  let inflation := max 1 a
  have hi : Real.log 2/(4*c) ≤ (inflation : ℝ) := ha.trans (by
    exact_mod_cast (le_max_right 1 a))
  have hconstant : Real.log 2 ≤ 4*c*(inflation : ℝ) := by
    simpa only [mul_comm] using (div_le_iff₀ (by positivity : 0 < 4*c)).mp hi
  refine ⟨inflation,le_max_left _ _,?_⟩
  intro gapBound hgap
  have hg : (0 : ℝ) < gapBound := by exact_mod_cast hgap
  have hsize : (gapBound : ℝ) ≤ (2 : ℝ)^Nat.size gapBound := by
    exact_mod_cast (Nat.lt_size_self gapBound).le
  have hlog := Real.log_le_log hg hsize
  rw [Real.log_pow] at hlog
  have hscale := mul_le_mul_of_nonneg_left hconstant
    (show (0 : ℝ) ≤ Nat.size gapBound by positivity)
  unfold scheduleGapBits
  push_cast
  nlinarith only [hlog,hscale]

theorem foldedPrimePoolStart_eq_scheduleGuard (cutoff inflation gapBound block rounds : ℕ) :
    foldedPrimePoolStart cutoff (scheduleGapBits inflation gapBound) block rounds =
      2 ^ Nat.clog 2 (scheduleCutoffGuard cutoff inflation gapBound block rounds) := rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the cutoff, then initialize the prime pool and minima. -/
def primeScheduleInitBody (pGuard pInit : ℕ) : Stmt :=
  .call pGuard [v 0,v 1,v 2,v 3,v 4,v 5] 11 ;;
  .call pInit [v 11,v 6,v 7,v 8,v 9,v 10,v 2] 0


/-- Materialize the winning payload once at the final modulus, then
certify using the unused primes. The oracle writes directly into the
winning buffer; the certification scan has a separate count buffer. -/
def primeFinishBody (pOracle pCert : ℕ) : Stmt :=
  .call pOracle [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 14,v 9] 16 ;;
  .call pCert [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15] 0

theorem primeFinish_meets {P₀ R : Program} {lim : Limits}
    {d entry pOracle pCert mins cnt top base len live dst cutoff oracleTime certTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {Post : ℤ → (ℕ → ℤ) → Prop}
    (x : OracleInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeFinishBody pOracle pCert))
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hpre : x.Pre μ top) (hneed : (need (oracleTask.pars x)).Ok lim top (d+1))
    (htime : To (oracleTask.pars x) ≤ oracleTime) (hlen : x.len = len)
    (hdepth : d < lim.depth)
    (hcert : ∀ ν,
      (∀ i < len, ν (x.cnt+i) = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ)) →
      KeptBut μ ν top x.cnt len →
      Meets lim (P₀ ++ R) pCert (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,mins,cnt,top,len,base,live,dst,x.cnt,cutoff]
        ν certTime Post) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,mins,cnt,top,len,base,live,dst,x.cnt,cutoff]
      μ (oracleTime+certTime+60) Post := by
  apply Meets.of_body hentry
  unfold primeFinishBody
  have hcall := hsol.meets R x hpre hneed
  change Meets lim (P₀ ++ R) pOracle (d+1)
    [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,top] μ _ _ at hcall
  refine Ends.callToThen (hcall.mono htime (fun _ _ h => h)) ?_ ?_ hdepth ?_
  · rintro _ ν ⟨hseg, hframe⟩
    have hread : ∀ i < len, ν (x.cnt+i) = (cntOf x.n x.s x.p x.AB x.BC x.AC i : ℤ) := by
      intro i hi
      have hj : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length := by
        rwa [upstreamCntList_length, hlen]
      simpa [cntList] using hseg i hj
    have hf : KeptBut μ ν top x.cnt len := by simpa [← hlen] using hframe
    exact Ends.callTo (hcert ν hread hf) (fun _ _ h => h) (by light_side) hdepth (by light_time)
  · light_side
  · light_time

/-- Complete a stage from its initialized prime pool and certification
buffers. Finish receives the exact number of primes left by the loop. -/
def primeStageBody (pLoop pFinish : ℕ) : Stmt :=
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16] 22 ;;
  .call pFinish [v 0,v 1,v 2,v 3,v 4,v 5,v 22,v 17,v 7,v 8,v 18,v 13,
    (v 14 +' k 1) -' v 16,v 19,v 20,v 21] 0

theorem primeStage_meets {lim : Limits} {P : Program}
    {d entry pLoop pFinish n U ab bc ac s modulus cnt top act gt N m base last done rounds
      mins len dst winning cutoff loopTime finishTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeStageBody pLoop pFinish))
    (hroom : rounds ≤ last+1) (hpoolWord : ((last+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hloop : Meets lim P pLoop (d+1)
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds] μ loopTime
      (fun ret mem => ∃ M : ℕ, ret = (M : ℤ) ∧ inv M mem))
    (hfinish : ∀ M mem, inv M mem →
      Meets lim P pFinish (d+1)
        [n,U,ab,bc,ac,s,M,mins,cnt,top,len,base,((last+1-rounds : ℕ) : ℤ),dst,winning,cutoff]
        mem finishTime Post) :
    Meets lim P entry d
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,m,base,last,done,rounds,mins,len,dst,winning,cutoff]
      μ (loopTime+finishTime+80) Post := by
  apply Meets.of_body hentry
  unfold primeStageBody
  refine Ends.callToThen hloop ?_ ?_ hdepth ?_
  · rintro ret mem ⟨M, rfl, hstate⟩
    refine Ends.callTo (hfinish M mem hstate) (fun _ _ h => h) ?_ hdepth ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Run one certified stage and immediately apply its certificate array. -/
def primeEqualityStageBody (pStage pUpdate : ℕ) : Stmt :=
  .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,
    v 16,v 17,v 18,v 19,v 20,v 21] 22 ;;
  .call pUpdate [v 9,v 19,v 15,v 11,v 12] 0


/-- Initialize the stage from its cutoff guard. The greedy modulus starts
at one and the live last index comes from the sieve, not the caller. -/
def primeInitializedStageBody (pInit pStage : ℕ) : Stmt :=
  .call pInit [v 13,v 21,v 12,v 22,v 16,v 17,v 5] 23 ;;
  .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,k 1,v 6,v 7,v 8,v 9,v 10,v 11,v 12,
    v 23 -' k 1,v 14,v 15,v 16,v 17,v 18,v 19,v 20] 0

theorem primeInitializedStage_meets {lim : Limits} {P : Program}
    {d entry pInit pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table protect initTime stageTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (primeInitializedStageBody pInit pStage))
    (hdepth : d < lim.depth) (hword : (1 : ℤ) ≤ lim.word)
    (hpoolWord : ((foldedPrimePoolList (2^Nat.clog 2 guard)).length : ℤ) ≤ lim.word)
    (hpoolPos : 0 < (foldedPrimePoolList (2^Nat.clog 2 guard)).length)
    (hinit : Meets lim P pInit (d+1) [guard,tmp,base,table,mins,len,s] μ initTime
      fun ret mem =>
        ret = ((foldedPrimePoolList (2^Nat.clog 2 guard)).length : ℤ) ∧
        SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) ∧
        Seg mem mins (List.replicate len (s : ℤ)) ∧ Kept μ mem protect)
    (hstage : ∀ mem,
      SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) →
      Seg mem mins (List.replicate len (s : ℤ)) → Kept μ mem protect →
      Meets lim P pStage (d+1)
        [n,U,ab,bc,ac,s,1,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList (2^Nat.clog 2 guard)).length-1 : ℕ) : ℤ),
          marks,rounds,mins,len,cert,winning,cutoff] mem stageTime Post) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table] μ (initTime+stageTime+80) Post := by
  apply Meets.of_body hentry
  unfold primeInitializedStageBody
  refine Ends.callToThen hinit ?_ ?_ hdepth ?_
  · rintro ret mem ⟨rfl,hpool,hmins,hkeep⟩
    refine Ends.callTo (hstage mem hpool hmins hkeep) (fun _ _ h => h) ?_ hdepth ?_
    · light_side
    · light_time
  · light_side
  · light_time

/-- Repeat initialized stages with fixed addresses. Only the memory state
flows between stages; each call rebuilds its own prime-pool scratch. -/
def primeEqualityLoopBody (pStage : ℕ) : Stmt :=
  .for 24 (v 23) (
    .call pStage [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
      v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22] 25) ;;
  .set 0 (k 0)

theorem primeEqualityLoop_meets {lim : Limits} {P : Program}
    {d entry pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stages stageTime : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeEqualityLoopBody pStage))
    (hstart : inv 0 μ) (hword : (stages : ℤ) ≤ lim.word) (hdepth : d < lim.depth)
    (hstage : ∀ j < stages, ∀ mem, inv j mem →
      Meets lim P pStage (d+1) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' => inv (j+1) mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,stages] μ (stages*(stageTime+70)+20)
      fun _ mem => inv stages mem := by
  apply Meets.of_body hentry
  unfold primeEqualityLoopBody
  refine Ends.next (stages*(stageTime+70)+10) (Ends.forScratch [25]
    inv stages (stageTime+60) hstart ?_ ?_ ?_ (by simp) (by simp) hword ?_) ?_
  · rintro j loc mem hj hjinv
    exact Ends.callTo (hstage j hj mem hjinv) (fun _ _ h => h)
      (by light_side) hdepth (by light_time)
  · intro loc mem hm
    exact Ends.setTo 0 hm (by light_side) (by light_time)
  · intros
    light_side
  · simp only [Expr.cost]
    have := Nat.mul_le_mul_left stages (show 1+(stageTime+60)+7 ≤ stageTime+70 by omega)
    omega
  · light_time


/-- Initialize all incidences as active and all pair marks as false. -/
def primeEqualityInitBody (pFill : ℕ) : Stmt :=
  .call pFill [v 0,v 1,k 1] 4 ;;
  .call pFill [v 2,v 3,k 0] 0

theorem primeEqualityInit_meets {lim : Limits} {P : Program}
    {d entry pFill act len marks N protect : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word) (hdepth : d < lim.depth) :
    Meets lim P entry d [act,len,marks,N] μ (fillTime len+fillTime N+35) fun _ mem =>
      Arr mem act len (fun _ => bitB true) ∧ Arr mem marks N (fun _ => bitB false) ∧
      Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold primeEqualityInitBody
  refine Ends.callToThen (fill_meets (μ := μ) (dst := act) (n := len) (x := 1)
    hfill hw hspaceA) ?_ ?_ hdepth ?_
  · rintro _ mem ⟨ha,hframe⟩
    refine Ends.callTo (fill_meets (μ := mem) (dst := marks) (n := N) (x := 0)
      hfill hw hspaceM) ?_ ?_ hdepth ?_
    · rintro _ mem' ⟨hm,hframe'⟩
      refine ⟨?_, ?_, fun i hi => (hframe' i (Or.inl (by omega))).trans
        (hframe i (Or.inl (by omega)))⟩
      · intro i hi
        change mem' (act+i) = bitB true
        rw [hframe' (act+i) (by unfold Outside Apart at *; omega)]
        exact (ha i (by simpa)).trans (List.getElem_replicate ..)
      · intro i hi
        exact (hm i (by simpa)).trans (List.getElem_replicate ..)
    · light_side
    · light_time
  · light_side
  · light_time

/-- Initialize the block-major incidence arrays and run the stage loop. -/
def primeEqualityHostBody (pInit pLoop : ℕ) : Stmt :=
  .call pInit [v 8,v 17,v 14,v 10] 24 ;;
  .call pLoop [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23] 0

theorem primeEqualityHost_meets {lim : Limits} {P : Program}
    {d entry pInit pFill pLoop pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stages stageTime protect : ℕ}
    {μ : ℕ → ℤ} (inv : ℕ → (ℕ → ℤ) → Prop)
    (hentry : P[entry]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hstages : (stages : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hstart : ∀ mem,
      Arr mem act len (fun _ => bitB true) → Arr mem marks N (fun _ => bitB false) →
      Kept μ mem protect → inv 0 mem)
    (hstage : ∀ j < stages, ∀ mem, inv j mem →
      Meets lim P pStage (d+2) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' => inv (j+1) mem') :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,stages] μ
      (fillTime len+fillTime N+stages*(stageTime+70)+115) fun _ mem => inv stages mem := by
  apply Meets.of_body hentry
  unfold primeEqualityHostBody
  refine Ends.callToThen (primeEqualityInit_meets hinit hfill hspaceA hspaceM hsep hact hmarks
    hw hword hdepth) ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨ha,hm,hkeep⟩
    exact Ends.callTo (primeEqualityLoop_meets inv hloop (hstart mem ha hm hkeep) hstages hdepth hstage)
      (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · light_side
  · light_time

/-- An initialized host with invariant-preserving certified stages returns
the exact marked pairs after the fixed logarithmic stage budget. -/
theorem primeEqualityHost_exact {lim : Limits} {P : Program}
    {d entry pInit pFill pLoop pStage n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table stageTime protect : ℕ}
    {μ : ℕ → ℤ} (pair : Fin len → Fin N) (z : Fin len → ℕ)
    (hentry : P[entry]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hspaceA : act+len ≤ lim.space) (hspaceM : marks+N ≤ lim.space)
    (hsep : Apart act len marks N) (hact : protect ≤ act) (hmarks : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hstages : ((Nat.log 2 len+1 : ℕ) : ℤ) ≤ lim.word) (hdepth : d+1 < lim.depth)
    (hstage : ∀ j < Nat.log 2 len+1, ∀ mem,
      Nonempty (EqualityStageMemory pair z act marks j mem) → Kept μ mem protect →
      Meets lim P pStage (d+2) [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' =>
        Nonempty (EqualityStageMemory pair z act marks (j+1) mem') ∧ Kept μ mem' protect) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table,((Nat.log 2 len+1 : ℕ) : ℤ)] μ
      (fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115) fun _ mem =>
      Kept μ mem protect ∧
        (∀ q < N, mem (marks+q) = 0 ∨ mem (marks+q) = 1) ∧
        ∀ g : Fin N, mem (marks+g.val) = 1 ↔ ∃ i : Fin len, pair i = g ∧ 0 < z i := by
  refine (primeEqualityHost_meets
    (fun j mem => Nonempty (EqualityStageMemory pair z act marks j mem) ∧ Kept μ mem protect)
    hentry hinit hfill hloop hspaceA hspaceM hsep hact hmarks hw hword hstages hdepth
    (fun _ ha hm hk => ⟨⟨EqualityStageMemory.start pair z ha hm⟩,hk⟩)
    (fun j hj mem h => hstage j hj mem h.1 h.2)).mono le_rfl ?_
  rintro _ mem ⟨⟨st⟩,hk⟩
  refine ⟨hk, ?_, st.final⟩
  intro q hq
  rw [st.marksRead ⟨q,hq⟩]
  by_cases h : (⟨q,hq⟩ : Fin N) ∈ st.state.marked <;> simp [bitB, h]

/-- Compute the halving-stage budget from the number of incidences. -/
def primeEqualityAutoBody (pBits pHost : ℕ) : Stmt :=
  .call pBits [v 17] 23 ;;
  .call pHost [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22,v 23] 0

theorem primeEqualityAuto_meets {lim : Limits} {P : Program}
    {d entry pBits pHost n U ab bc ac s cnt top act gt N blocks base guard marks rounds
      mins len cert winning cutoff tmp table hostTime : ℕ}
    {μ : ℕ → ℤ} {Post : ℤ → (ℕ → ℤ) → Prop}
    (hentry : P[entry]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : P[pBits]? = some blockBitsBody)
    (hmax : (2 : ℤ)^Nat.size len ≤ lim.word)
    (hbitsWord : (Nat.size len : ℤ) ≤ lim.word)
    (hlen : 0 < len) (hdepth : d < lim.depth)
    (hhost : Meets lim P pHost (d+1)
      [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,((Nat.log 2 len+1 : ℕ) : ℤ)] μ hostTime Post) :
    Meets lim P entry d [n,U,ab,bc,ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
      mins,len,cert,winning,cutoff,tmp,table] μ (blockBitsTime len+hostTime+45) Post := by
  apply Meets.of_body hentry
  unfold primeEqualityAutoBody
  have hlen' : Nat.size len = Nat.log 2 len+1 :=
    le_antisymm (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide) len))
      (Nat.lt_size.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hlen)))
  refine Ends.callToThen (blockBits_meets hbits hmax hbitsWord) ?_ ?_ hdepth ?_
  · rintro ret mem ⟨rfl,rfl⟩
    exact Ends.callTo hhost (fun _ _ h => h) (by light_side [hlen']) hdepth (by light_time)
  · light_side
  · light_time

/-- Exact witnesses in one block-major incidence of the all-edges input. -/
def primeIncidenceExactCount (x : Light.Sec3.AEInst) (s i : ℕ) : ℕ :=
  let q := i % (x.n*x.n)
  let b := i / (x.n*x.n)
  ((Finset.range x.n).filter fun k =>
    b*s ≤ k ∧ k < (b+1)*s ∧
      x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 + x.AC.getD (q/x.n*x.n+k) 0 = 0).card

theorem primeIncidenceExactCount_pair {x : Light.Sec3.AEInst} {s q : ℕ}
    (hs : 0 < s) (hq : q < x.n*x.n) :
    (∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i) ↔
      ∃ k < x.n, x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 +
        x.AC.getD (q/x.n*x.n+k) 0 = 0 := by
  constructor
  · rintro ⟨i, _, heq, hi⟩
    unfold primeIncidenceExactCount at hi
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hi
    obtain ⟨hk, _, _, hz⟩ := Finset.mem_filter.mp hk
    exact ⟨k, Finset.mem_range.mp hk, by simpa only [heq] using hz⟩
  · rintro ⟨k,hk,hz⟩
    obtain ⟨hi,heq,hlo,hhi⟩ := blockMajorWitnessIndex x.n s q k hs hq hk
    refine ⟨_,hi,heq,Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk,
      hlo,hhi,?_⟩⟩⟩
    simpa only [heq] using hz

/-- Interpret the host's final boolean array as the canonical all-edges
answer, using the exact coverage of the middle blocks. -/
theorem primeEqualityFlags_aePost (x : Light.Sec3.AEInst) {s fr : ℕ} {ret : ℤ}
    {μ mem : ℕ → ℤ} (hs : 0 < s)
    (hbit : ∀ q < x.n*x.n, mem (x.out+q) = 0 ∨ mem (x.out+q) = 1)
    (hmarks : ∀ q < x.n*x.n, mem (x.out+q) = 1 ↔
      ∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i)
    (hframe : KeptBut μ mem fr x.out (x.n*x.n)) :
    Light.Sec3.aeTask.Post x μ fr ret mem := by
  refine ⟨?_,hframe⟩
  intro q hq
  have hq' : q < x.n*x.n := by rwa [Light.Sec3.length_aeFlags] at hq
  have he := (hmarks q hq').trans (primeIncidenceExactCount_pair hs hq')
  simp only [Light.Sec3.aeFlags, List.getElem_map, List.getElem_range]
  rcases hbit q hq' with hz | ho
  · rw [hz, ThreeSumApsp.flag]
    have hn : ¬ ∃ k < x.n, x.AB.getD q 0 + x.BC.getD (q%x.n*x.n+k) 0 +
        x.AC.getD (q/x.n*x.n+k) 0 = 0 := fun h => by
          have hh := he.mpr h
          rw [hz] at hh
          omega
    rw [if_neg hn]
  · rw [ho, ThreeSumApsp.flag]
    rw [if_pos (he.mp ho)]

/-- Copy the host's private mark array to the canonical answer buffer. -/
def primeEqualityCopyOutBody (pAuto pCopy : ℕ) : Stmt :=
  .call pAuto [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,
    v 14,v 15,v 16,v 17,v 18,v 19,v 20,v 21,v 22] 24 ;;
  .call pCopy [v 14,v 23,v 10] 0

theorem primeEqualityCopyOut_meets {lim : Limits} {P : Program}
    {d entry pAuto pCopy s fr cnt top act gt blocks base guard marks rounds
      mins len cert winning cutoff tmp table autoTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (hentry : P[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : P[pCopy]? = some copyBody)
    (hauto : Meets lim P pAuto (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,((x.n*x.n : ℕ) : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table] μ autoTime fun _ mem =>
      Kept μ mem fr ∧
      (∀ q < x.n*x.n, mem (marks+q) = 0 ∨ mem (marks+q) = 1) ∧
      ∀ q < x.n*x.n, mem (marks+q) = 1 ↔
        ∃ i < (x.n+s-1)/s*(x.n*x.n), i%(x.n*x.n) = q ∧ 0 < primeIncidenceExactCount x s i)
    (hs : 0 < s) (hdepth : d < lim.depth)
    (hspace : marks+x.n*x.n ≤ lim.space) (hmarks : fr ≤ marks)
    (hout : x.out+x.n*x.n ≤ fr) (hw : (lim.space : ℤ) ≤ lim.word) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,((x.n*x.n : ℕ) : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,x.out] μ (autoTime+copyTime (x.n*x.n)+60)
      (Light.Sec3.aeTask.Post x μ fr) := by
  apply Meets.of_body hentry
  unfold primeEqualityCopyOutBody
  refine Ends.callToThen hauto ?_ ?_ hdepth ?_
  · rintro _ mem ⟨hk,hbit,hmarks'⟩
    refine Ends.callTo (copy_meets (src := marks) (dst := x.out) (n := x.n*x.n)
      hcopy hw hspace (by omega) (Or.inr (by omega))) ?_ ?_ hdepth ?_
    · rintro ret mem' ⟨hread,hframe⟩
      change Light.Sec3.aeTask.Post x μ fr ret mem'
      refine primeEqualityFlags_aePost x hs ?_ ?_ ?_
      · intro q hq
        rw [hread q hq]
        exact hbit q hq
      · intro q hq
        rw [hread q hq]
        exact hmarks' q hq
      · exact fun i hi => (hframe i hi.2).trans (hk i hi.1)
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- The witness set for one block-major all-edges count cell. -/
def fullFoldIncidenceWitnesses (x : Light.Sec3.AEInst) (s i : ℕ) : Finset ℕ :=
  (Finset.range x.n).filter (InBlock x.n s (i / (x.n*x.n)))

/-- The signed gap tested by all prime trials for this cell. -/
def fullFoldIncidenceGap (x : Light.Sec3.AEInst) (i k : ℕ) : ℤ :=
  triSum x.n x.AB x.BC x.AC (i % (x.n*x.n)) k

theorem fullFoldIncidence_modular (x : Light.Sec3.AEInst) (s i modulus : ℕ) :
    totalWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) modulus =
      cntOf x.n s modulus x.AB x.BC x.AC i := by
  rw [totalWitnessCount, ← Finset.card_filter, fullFoldIncidenceWitnesses, Finset.filter_filter]
  rfl

theorem fullFoldIncidence_exact (x : Light.Sec3.AEInst) (s i : ℕ) :
    exactWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) =
      primeIncidenceExactCount x s i := by
  rw [primeIncidenceExactCount, exactWitnessCount, fullFoldIncidenceWitnesses, Finset.filter_filter]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  simp only [InBlock, fullFoldIncidenceGap, triSum]
  tauto

theorem fullFoldIncidence_card_le (x : Light.Sec3.AEInst) (s i : ℕ) :
    (fullFoldIncidenceWitnesses x s i).card ≤ s := by
  calc
    (fullFoldIncidenceWitnesses x s i).card =
        totalWitnessCount (fullFoldIncidenceWitnesses x s i) (fullFoldIncidenceGap x i) 1 := by
      simp [totalWitnessCount]
    _ ≤ s := by rw [fullFoldIncidence_modular]; exact cntOf_le_s _ _

theorem fullFoldIncidence_gap_le (x : Light.Sec3.AEInst) {mem : ℕ → ℤ} {fr : ℕ}
    (h : x.Pre mem fr) (i k : ℕ) : (fullFoldIncidenceGap x i k).natAbs ≤ 3*x.U := by
  have hu : (0 : ℤ) ≤ x.U := by positivity
  have hAB := AbsLe.abs_getD_le hu h.leAB (i % (x.n*x.n))
  have hBC := AbsLe.abs_getD_le hu h.leBC (i % (x.n*x.n) % x.n*x.n+k)
  have hAC := AbsLe.abs_getD_le hu h.leAC (i % (x.n*x.n) / x.n*x.n+k)
  unfold fullFoldIncidenceGap triSum
  rw [← Int.ofNat_le, Int.natCast_natAbs, Nat.cast_mul]
  norm_num only [Nat.cast_ofNat]
  exact (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by linarith))

/-- Tag witnesses by active count cell, counting separate incidences of
the same third vertex separately. -/
def fullFoldActiveWitnesses {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) : Finset ((_:Fin len) × ℕ) :=
  active.sigma (fun i => fullFoldIncidenceWitnesses x s i.val)

theorem fullFoldActiveWitnesses_card_le {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) :
    (fullFoldActiveWitnesses x s active).card ≤ s * active.card := by
  rw [fullFoldActiveWitnesses,Finset.card_sigma]
  calc
    _ ≤ ∑ _ ∈ active, s :=
      Finset.sum_le_sum fun i _ => fullFoldIncidence_card_le x s i.val
    _ = _ := by simp [Nat.mul_comm]

theorem fullFoldFalseMass_eq_sum {len : ℕ} (x : Light.Sec3.AEInst) (s modulus : ℕ)
    (active : Finset (Fin len)) :
    (falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card =
      ∑ i ∈ active, (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
        (fullFoldIncidenceGap x i.val) modulus).card := by
  have h :
      falseWitnesses (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus =
      active.sigma (fun i => falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
        (fullFoldIncidenceGap x i.val) modulus) := by
    ext w
    simp only [fullFoldActiveWitnesses, falseWitnesses, Finset.mem_sigma, Finset.mem_filter]
    tauto
  rw [h, Finset.card_sigma]

theorem fullFoldInitialFalseMass_le {len : ℕ} (x : Light.Sec3.AEInst) (s : ℕ)
    (active : Finset (Fin len)) :
    (falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ≤ s * active.card :=
  (Finset.card_filter_le _ _).trans (fullFoldActiveWitnesses_card_le x s active)

/-- The machine score is the modular count on the host's active witness
set. The marked-pair mask agrees with the active-state invariant. -/
theorem fullFoldGreedyScore_eq_total (x : Light.Sec3.AEInst)
    {N blocks t s modulus j act marks : ℕ} {mem : ℕ → ℤ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i : Fin (blocks*N) => primeIncidenceExactCount x s i.val) act marks j mem)
    (A D : ℕ → Bool) (G : ℕ → ℕ → ℕ)
    (hA : ∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked)
    (hRow : ∀ g < N, G t g = aggrSum N g A
      (cntOf x.n s modulus x.AB x.BC x.AC) blocks) :
    remSum D G t N = totalWitnessCount (fullFoldActiveWitnesses x s st.state.active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus := by
  have hUnmarked (g : ℕ) (hg : g < N) (b : ℕ) (hb : b < blocks)
      (ha : A (b*N+g) = true) : D g = false := by
    have hi : b*N+g < blocks*N := by
      have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hb)
      rw [Nat.succ_mul] at h
      omega
    let i : Fin (blocks*N) := ⟨b*N+g,hi⟩
    have hmod : i.val % N = g := by
      dsimp [i]
      rw [Nat.mul_comm b N, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
    have hInactive := st.activeUnmarked i ((hA i).mp ha)
    have hpair : (⟨i.val%N,Nat.mod_lt _ hN⟩ : Fin N) = ⟨g,hg⟩ := Fin.ext hmod
    rw [hpair] at hInactive
    exact Bool.eq_false_iff.mpr fun hd => hInactive ((hD ⟨g,hg⟩).mp hd)
  rw [remSum_eq_activeWitnessCount N blocks t modulus A D G
    (cntOf x.n s modulus x.AB x.BC x.AC) (fullFoldIncidenceWitnesses x s)
    (fullFoldIncidenceGap x) hUnmarked hRow
    (fun i _ => (fullFoldIncidence_modular x s i modulus).symm)]
  simp only [totalWitnessCount, fullFoldActiveWitnesses, Finset.sum_sigma]
  rw [Finset.sum_filter]
  have hAct : st.state.active = Finset.univ.filter (fun i : Fin (blocks*N) => A i.val = true) := by
    ext i
    simp [hA]
  rw [hAct, Finset.sum_filter]
  let f (i : ℕ) : ℕ := if A i = true then
    ∑ w ∈ fullFoldIncidenceWitnesses x s i,
      if (modulus : ℤ) ∣ fullFoldIncidenceGap x i w then 1 else 0
    else 0
  exact (Fin.sum_univ_eq_sum_range f (blocks*N)).symm


/-- Execute one greedy round and return the contracted full-fold invariant
at the modulus selected by the machine. -/
theorem fullFoldGreedyRound_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base last modulus done oracleTime : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    {pool : ℕ → ℕ} {A D : ℕ → Bool}
    (x : OracleInst) (ae : Light.Sec3.AEInst) (heq : x.toTriInst = ae.toTriInst)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (htri : x.toTriInst.Pre μ gt) (hwidth : 1 ≤ x.s) (hwidthN : x.s ≤ x.n) (hlen : x.len = m*N)
    (hpool : ∀ i ≤ last, μ (base+i) = (pool i : ℤ))
    (hdistinct : ∀ i ≤ last, ∀ j ≤ last, pool i = pool j → i = j)
    (hact : Arr μ act (m*N) (fun i => bitB (A i))) (hdone : Arr μ done N (fun i => bitB (D i)))
    (hbase : base+last < gt) (hacts : act+m*N ≤ gt) (hdones : done+N ≤ gt)
    (htable : gt+(last+1)*N ≤ x.cnt) (hcnt : x.cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hmod : (modulus : ℤ) ≤ lim.word)
    (hprime : ∀ i ≤ last, (pool i : ℤ) ≤ lim.word)
    (hprod : ∀ i ≤ last, 0 < modulus*pool i ∧ (modulus : ℤ)*pool i ≤ lim.word)
    (hword : ((m*x.s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*x.s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+2 < lim.depth)
    (hneed : ∀ i ≤ last, (need [x.n,x.U,x.s,modulus*pool i]).Ok lim top (d+3))
    (htime : ∀ i ≤ last, To [x.n,x.U,x.s,modulus*pool i] ≤ oracleTime)
    {initial : Finset ℕ} {Q j stage primeFloor cutoff protect : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (state : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i : Fin (m*N) => primeIncidenceExactCount ae x.s i.val) act done stage μ)
    (st : PrimeGreedyState initial base Q j modulus μ)
    (hPoolEq : ∀ t ≤ last, pool t = st.live t)
    (hLast : last+1 = Q-j)
    (hA : ∀ i : Fin (m*N), A i.val = true ↔ i ∈ state.state.active)
    (hD : ∀ g : Fin N, D g.val = true ↔ g ∈ state.state.marked)
    (hae : ae.Pre μ protect) (hpa : protect ≤ base) (hpg : protect ≤ gt)
    (hP : 0 < primeFloor) (hGap : 3*ae.U < primeFloor^(cutoff+1))
    (hPrimes : ∀ p ∈ initial, p.Prime) (hLarge : ∀ p ∈ initial, primeFloor ≤ p)
    (hrate : 0 ≤ rate) (hratio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ))
    (hdecay : let W := fullFoldActiveWitnesses ae x.s state.state.active
              let gap (w : (_ : Fin (m*N)) × ℕ) := fullFoldIncidenceGap ae w.1.val w.2
              ((falseWitnesses W gap modulus).card : ℝ) ≤ rate^j * (falseWitnesses W gap 1).card) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.s,modulus,x.cnt,top,act,gt,N,m,base,last,done] μ
      ((last+1)*(oracleTime+tAggr N m+150)+tArgmin N (last+1)+180) fun ret out =>
      ∃ next : ℕ, ret = (next : ℤ) ∧
        Nonempty (PrimeGreedyState initial base Q (j+1) next out) ∧
        (let W := fullFoldActiveWitnesses ae x.s state.state.active
         let gap (w : (_ : Fin (m*N)) × ℕ) := fullFoldIncidenceGap ae w.1.val w.2
         ((falseWitnesses W gap next).card : ℝ) ≤ rate^(j+1) * (falseWitnesses W gap 1).card) ∧
        Kept μ out protect ∧ (∀ a < gt, Outside base (last+1) a → out a = μ a) := by
  refine (primeGreedyRound_of_oracle x hentry hscan hrow haggr hchoose hargmin hselect herase hsol
    htri hwidth hwidthN hlen hpool hdistinct hact hdone hbase hacts hdones htable hcnt htop hw
    hmod hprime hprod hword hscore hdepth hneed htime).mono le_rfl ?_
  rintro ret out ⟨k,hk,hargmin',hret,hframe,live,hread,hLiveDistinct,hLive⟩
  let G := primeOracleRows x N m modulus pool A
  have hRow (t : ℕ) (ht : t ≤ last) (g : ℕ) (_ : g < N) :
      G t g = aggrSum N g A (cntOf ae.n x.s (modulus*st.live t) ae.AB ae.BC ae.AC) m := by
    unfold G primeOracleRows
    rw [hPoolEq t ht]
    rw [heq]
  have hLive' (p : ℕ) : (∃ i < last, live i = p) ↔
      (∃ i ≤ last, st.live i = p) ∧ p ≠ st.live k := by
    rw [hLive p,hPoolEq k hk]
    constructor
    · rintro ⟨⟨i,hi,he⟩,hne⟩
      exact ⟨⟨i,hi,(hPoolEq i hi).symm.trans he⟩,hne⟩
    · rintro ⟨⟨i,hi,he⟩,hne⟩
      exact ⟨⟨i,hi,(hPoolEq i hi).trans he⟩,hne⟩
  have hNext := st.advance_round (fullFoldActiveWitnesses ae x.s state.state.active)
    (fun w => fullFoldIncidenceGap ae w.1.val w.2) (fun t => remSum D G t N)
    hLast hk hargmin' (fun t ht => fullFoldGreedyScore_eq_total ae hN state A D G hA hD (hRow t ht))
    hP hGap hPrimes hLarge (fun w _ => fullFoldIncidence_gap_le ae hae w.1.val w.2)
    hrate hratio hdecay hpa hpg hframe live hread hLiveDistinct hLive'
  exact ⟨modulus*st.live k,by rw [hret,hPoolEq k hk,Nat.cast_mul],hNext.1,hNext.2.1,hNext.2.2,hframe⟩

/-- The selected modulus is the product of exactly the selected primes. -/
theorem fullFoldGreedyModulus_le {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    modulus ≤ (2*floor)^j := by
  rw [st.modulusEq]
  calc
    _ ≤ ∏ _ ∈ st.selected, 2*floor := Finset.prod_le_prod' fun p hp =>
      ((mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (st.selectedSubset hp))).2.2.le
    _ = _ := by rw [Finset.prod_const,st.selectedCard]

theorem fullFoldGreedyTrialModulus_le {floor base Q j modulus slot : ℕ} {mem : ℕ → ℤ}
    (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem)
    (hslot : slot < Q-j) : modulus*st.live slot ≤ (2*floor)^(j+1) := by
  have hmem := ((st.liveMem (st.live slot)).mp ⟨slot,hslot,rfl⟩)
  have hP := (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp hmem).1)
  rw [pow_succ]
  exact Nat.mul_le_mul (fullFoldGreedyModulus_le hfloor st) hP.2.2.le

/-- State threaded through the greedy loop after the prime sieve. -/
def FullFoldGreedyMemory {W : Type*} (floor base protect : ℕ)
    (witnesses : Finset W) (gap : W → ℤ) (rate : ℝ) (μ : ℕ → ℤ)
    (j modulus : ℕ) (mem : ℕ → ℤ) : Prop :=
  Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base
    (foldedPrimePoolList floor).length j modulus mem) ∧
  ((falseWitnesses witnesses gap modulus).card : ℝ) ≤
    rate^j * (falseWitnesses witnesses gap 1).card ∧ Kept μ mem protect

/-- Run the native greedy loop starting from the sieve's actual prime list
and modulus one. Round correctness is uniform over the live prefix. -/
theorem fullFoldGreedyLoop_meets {lim : Limits} {P : Program}
    {d entry pRound s cnt top act gt N blocks base marks mins rounds roundTime floor protect : ℕ}
    {μ : ℕ → ℤ} {rate : ℝ}
    (x : Light.Sec3.AEInst) (active : Finset (Fin (blocks*N)))
    (hentry : P[entry]? = some (primeGreedyLoopBody pRound))
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hroom : rounds < (foldedPrimePoolList floor).length)
    (hrounds : (rounds : ℤ) ≤ lim.word)
    (hlast : (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hminInit : ∀ i < blocks*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+blocks*N ≤ gt)
    (hminApart : Apart base (foldedPrimePoolList floor).length mins (blocks*N))
    (hfloor : 0 < floor) (hword : (((2*floor)^rounds : ℕ) : ℤ) ≤ lim.word)
    (hround : ∀ j < rounds, ∀ M mem,
      FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ j M mem →
      Meets lim P pRound (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,s,M,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList floor).length-1-j : ℕ) : ℤ),marks] mem roundTime
        fun ret out => ∃ M' : ℕ, ret = (M' : ℤ) ∧
          FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ (j+1) M' out ∧
          ∀ a < gt, Outside base ((foldedPrimePoolList floor).length-j) a → out a = mem a) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,
        (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ),marks,rounds] μ
      (rounds*(roundTime+100)+20) fun ret out =>
      ∃ M : ℕ, ret = (M : ℤ) ∧
        FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ rounds M out ∧
        ∀ i < blocks*N, out (mins+i) = (s : ℤ) := by
  let inv (j M : ℕ) (mem : ℕ → ℤ) :=
    j ≤ rounds ∧ FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ j M mem ∧
      ∀ i < blocks*N, mem (mins+i) = (s : ℤ)
  refine (primeGreedyLoop_meets inv hentry ?_ (by omega) hrounds hlast hdepth ?_ ?_).mono le_rfl ?_
  · exact ⟨Nat.zero_le _,⟨⟨PrimeGreedyState.startFromPool hpool⟩,by simp,fun _ _ => rfl⟩,hminInit⟩
  · rintro j M mem ⟨hj,⟨⟨st⟩,_,_⟩,_⟩
    have h := (fullFoldGreedyModulus_le hfloor st).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) hj)
    exact (Int.ofNat_le.mpr h).trans hword
  · intro j hj M mem hm
    refine (hround j hj M mem hm.2.1).mono le_rfl ?_
    rintro _ out ⟨next,hret,hnext,hFrame⟩
    refine ⟨next,hret,Nat.succ_le_of_lt hj,hnext,fun i hi => ?_⟩
    have hApart : Outside base ((foldedPrimePoolList floor).length-j) (mins+i) := by
      unfold Outside
      unfold Apart at hminApart
      omega
    exact (hFrame _ (by omega) hApart).trans (hm.2.2 i hi)
  · rintro _ _ ⟨M,hret,_,hm,hmin⟩
    exact ⟨M,hret,hm,hmin⟩

/-- Specialize the native classifier to the actual signed triangle sums
and block-major counts used by the full-fold host. -/
theorem fullFoldTrialClassify_meets
    {lim : Limits} {P : Program} {p d dst mins count len s cutoff fr : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (read : ℕ → Array ℕ) (state : GreedyPayloadState)
    (hx : x.Pre μ fr)
    (hentry : P[p]? = some trialClassifyBody)
    (hmin : ∀ i : Fin len, μ (mins+i.val) =
      ((scanTrialMinima state.remaining
        (fun q => Vector.ofFn fun j : Fin len => (read (state.modulus*q))[j.val]?.getD 0)
        (Vector.replicate len s)).get i : ℤ))
    (hcount : ∀ i < len, μ (count+i) = (state.payload[i]?.getD 0 : ℕ))
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : count+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len count len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup) (stored : state.payload = read state.modulus)
    (correct : ∀ i : Fin len, ∀ m, (read m)[i.val]?.getD 0 =
      cntOf x.n s m x.AB x.BC x.AC i.val)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim P p d [dst,mins,count,len,state.remaining.length,cutoff] μ (trialClassifyTime len)
      (fun _ out => SameOutside μ out dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff read state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  have hCap (i : ℕ) (hi : i < len) : state.payload[i]?.getD 0 ≤ s := by
    rw [stored, correct ⟨i,hi⟩]
    exact cntOf_le_s _ _
  have h := trialClassify_scanned_meets (d := d) read state hentry hmin hcount hCap hdst hmins hcounts
    hsepM hsepC hwords htwo hproducts
    (fun i => fullFoldIncidenceWitnesses x s i.val) (fun i => fullFoldIncidenceGap x i.val)
    primeFloor (3*x.U) hne distinct stored
    (fun i m => (correct i m).trans (fullFoldIncidence_modular x s i.val m).symm)
    (fun i => fullFoldIncidence_card_le x s i.val) hP hGap hcut prime large
    (fun i w _ => fullFoldIncidence_gap_le x hx i.val w)
  exact h.mono le_rfl (fun _ _ ⟨hframe,hcert⟩ => ⟨hframe,fun i => by
    simpa only [fullFoldIncidence_exact] using hcert i⟩)

/-- Mathematical payload of a count call. The executable scan reads the
oracle buffer and does not build this specification array separately. -/
def fullFoldTrialPayload (x : Light.Sec3.AEInst) (s len modulus : ℕ) : Array ℕ :=
  Array.ofFn fun i : Fin len => cntOf x.n s modulus x.AB x.BC x.AC i.val

theorem fullFoldTrialPayload_get (x : Light.Sec3.AEInst) (s len modulus i : ℕ)
    (hi : i < len) :
    (fullFoldTrialPayload x s len modulus)[i]?.getD 0 = cntOf x.n s modulus x.AB x.BC x.AC i := by
  have hi' : i < (fullFoldTrialPayload x s len modulus).size := by
    simpa [fullFoldTrialPayload] using hi
  rw [Array.getElem?_eq_getElem hi', Option.getD_some]
  simp [fullFoldTrialPayload]

/-- Instantiate the remaining-prime scan with the modular-count task. -/
theorem fullFoldTrialScan_of_oracle {P₀ R : Program} {lim : Limits}
    {pEntry pOracle pMin d s mins cnt top base guard len time : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hentry : (P₀ ++ R)[pEntry]? = some (trialMinScanBody pOracle pMin))
    (hminEntry : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d < lim.depth) (hx : x.Pre μ guard)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hlist : Seg μ base (state.remaining.map fun p : ℕ => (p : ℤ)))
    (hbase : base+state.remaining.length ≤ guard) (hguard : guard ≤ mins)
    (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top) (htop : top ≤ lim.space)
    (hwords : (lim.space : ℤ) ≤ lim.word)
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hpos : ∀ q ∈ state.remaining, 1 ≤ state.modulus*q)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hneed : ∀ q ∈ state.remaining, (need [x.n,x.U,s,state.modulus*q]).Ok lim top (d+1))
    (htime : ∀ q ∈ state.remaining, To [x.n,x.U,s,state.modulus*q] ≤ time) :
    Meets lim (P₀ ++ R) pEntry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ out => Kept μ out guard ∧ ∀ i : Fin len, out (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (fullFoldTrialPayload x s len (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len s)).get i : ℤ)) := by
  refine trialMinScan_meets (fullFoldTrialPayload x s len) state hentry hminEntry hdepth hlist hbase hguard hmins
    (hcnt.trans htop) hwords hmprod hinit ?_
  intro j hj mem hkeep
  let q := state.remaining[j]
  have hq : q ∈ state.remaining := List.getElem_mem hj
  let y : OracleInst := ⟨x.toTriInst,s,state.modulus*q,cnt⟩
  have hylen : len = y.len := hlen
  have htri := hx.toPre.keep hkeep
  have hguardCnt : guard ≤ y.cnt := by change guard ≤ cnt; omega
  have hy : y.Pre mem top := by
    refine ⟨htri.mono (by omega),hs,hsN,hpos q hq,?_,?_,?_,?_⟩
    · exact hylen ▸ hcnt
    · exact Or.inl (htri.belowAB.trans hguardCnt)
    · exact Or.inl (htri.belowBC.trans hguardCnt)
    · exact Or.inl (htri.belowAC.trans hguardCnt)
  exact trialMinScan_oracleCall horacle y (fullFoldTrialPayload x s len (state.modulus*q)) hy (hneed q hq) (htime q hq)
    hylen (fullFoldTrialPayload_get x s len (state.modulus*q))

/-- Connect the actual remaining-prime scan to the native classifier. The
scan preserves the saved winning payload under its protected boundary. -/
theorem fullFoldFinalTrialCert_meets
    {lim : Limits} {P : Program} {p pScan pClassify d dst mins winning cnt top base len s cutoff fr time : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hx : x.Pre μ fr)
    (hentry : P[p]? = some (finalTrialCertBody pScan pClassify))
    (hclass : P[pClassify]? = some trialClassifyBody)
    (hdepth : d < lim.depth)
    (hscan : Meets lim P pScan (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,state.remaining.length] μ
      (trialMinScanTime state.remaining.length len time)
      (fun _ out => Kept μ out fr ∧ ∀ i : Fin len, out (mins+i.val) =
        ((scanTrialMinima state.remaining
          (fun q => Vector.ofFn fun j : Fin len => (fullFoldTrialPayload x s len (state.modulus*q))[j.val]?.getD 0)
          (Vector.replicate len s)).get i : ℤ)))
    (hcount : ∀ i < len, μ (winning+i) = (state.payload[i]?.getD 0 : ℕ))
    (hwinning : winning+len ≤ fr)
    (hdst : dst+len ≤ lim.space) (hmins : mins+len ≤ lim.space) (hcounts : winning+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup)
    (stored : state.payload = fullFoldTrialPayload x s len state.modulus)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim P p d [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,
      state.remaining.length,dst,winning,cutoff] μ
      (trialMinScanTime state.remaining.length len time + trialClassifyTime len + 25)
      (fun _ out => KeptBut μ out fr dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  refine finalTrialCert_meets (fullFoldTrialPayload x s len) state hentry hdepth (le_trans (by norm_num) htwo) hscan ?_
  intro mem hkeep hmin
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hkeep }
  have hread (i : ℕ) (hi : i < len) :
      mem (winning+i) = (state.payload[i]?.getD 0 : ℕ) :=
    (hkeep _ (by omega)).trans (hcount i hi)
  refine (fullFoldTrialClassify_meets x (fullFoldTrialPayload x s len) state hx' hclass hmin hread hdst hmins hcounts
    hsepM hsepC hwords htwo hproducts primeFloor hne distinct stored (fun i m => fullFoldTrialPayload_get x s len m i.val i.isLt) hP hGap
    hcut prime large).mono le_rfl ?_
  rintro _ out ⟨hframe,hcert⟩
  exact ⟨fun i hi => (hframe i hi.2).trans (hkeep i hi.1),hcert⟩

/-- Compute the winning counts, scan the remaining primes, and classify.
The same modular-count solver supplies every payload in the phase. -/
theorem fullFoldPrimeFinish_of_oracle {P₀ R : Program} {lim : Limits}
    {p pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) (state : GreedyPayloadState)
    (hentry : (P₀ ++ R)[p]? = some (primeFinishBody pOracle pCert))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+2 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hmod : 1 ≤ state.modulus)
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hlist : Seg μ base (state.remaining.map fun p : ℕ => (p : ℤ)))
    (hbase : base+state.remaining.length ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hmprod : ∀ q ∈ state.remaining, (state.modulus : ℤ)*q ≤ lim.word)
    (hneedWin : (need [x.n,x.U,s,state.modulus]).Ok lim top (d+1))
    (hneedTrial : ∀ q ∈ state.remaining, (need [x.n,x.U,s,state.modulus*q]).Ok lim top (d+3))
    (htimeWin : To [x.n,x.U,s,state.modulus] ≤ time)
    (htimeTrial : ∀ q ∈ state.remaining, To [x.n,x.U,s,state.modulus*q] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : (((state.remaining.length+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (primeFloor : ℕ) (hne : state.remaining.toFinset.Nonempty)
    (distinct : state.remaining.Nodup)
    (stored : state.payload = fullFoldTrialPayload x s len state.modulus)
    (hP : 0 < primeFloor) (hGap : 3*x.U < primeFloor^(cutoff+1))
    (hcut : cutoff ≤ state.remaining.length)
    (prime : ∀ q ∈ state.remaining, q.Prime) (large : ∀ q ∈ state.remaining, primeFloor ≤ q) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,s,state.modulus,mins,cnt,top,len,base,
      state.remaining.length,dst,winning,cutoff] μ
      (time + (trialMinScanTime state.remaining.length len time + trialClassifyTime len + 25) + 60)
      (fun _ out => KeptBut μ out protect dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) state).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → state.remaining.length-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) state.modulus).card)) := by
  let y : OracleInst := ⟨x.toTriInst,s,state.modulus,winning⟩
  have hylen : y.len = len := hlen.symm
  have hWinTop : winning+len ≤ top := by omega
  have hMinTop : mins+len ≤ top := by omega
  have hW : protect ≤ y.cnt := hprotect
  have hy : y.Pre μ top :=
    ⟨hx.toPre.mono (by omega),hs,hsN,hmod,hylen.symm ▸ hWinTop,
      Or.inl (hx.belowAB.trans hW),Or.inl (hx.belowBC.trans hW),Or.inl (hx.belowAC.trans hW)⟩
  refine primeFinish_meets y hentry horacle hy hneedWin htimeWin hylen (by omega) ?_
  intro mem hread hframe
  change (∀ i < len, mem (winning+i) = _) at hread
  change KeptBut μ mem top winning len at hframe
  have hKeep : Kept μ mem protect := fun i hi => hframe i ⟨by omega,Or.inl (by omega)⟩
  have hx' : x.Pre mem guard := { hx with
    toPre := (hx.toPre.keep hKeep).mono (by omega)
    belowOut := hx.belowOut.trans (by omega) }
  have hlist' : Seg mem base (state.remaining.map fun p : ℕ => (p : ℤ)) := by
    intro i hi
    have hi' : i < state.remaining.length := by simpa only [List.length_map] using hi
    exact (hframe _ ⟨by omega,Or.inl (by omega)⟩).trans (hlist i hi)
  have hinit' (i : ℕ) (hi : i < len) : mem (mins+i) = (s : ℤ) :=
    (hframe _ ⟨by omega,Or.inr (by omega)⟩).trans (hinit i hi)
  have hscanRun := fullFoldTrialScan_of_oracle x state hscan hmin horacle (by omega) hx'
    hs hsN hlen hlist' (by omega) hguard hmins hcnt htop hwords hmprod
    (fun q hq => Nat.mul_pos hmod (prime q hq).pos) hinit' hneedTrial htimeTrial
  refine (fullFoldFinalTrialCert_meets x state hx' hcert hclass (by omega) hscanRun
    (fun i hi => by rw [stored, fullFoldTrialPayload_get x s len _ _ hi]; exact hread i hi)
    hwinning hdst (hMinTop.trans htop) (hWinTop.trans htop) hsepM hsepC hwords htwo hproducts
    primeFloor hne distinct stored hP hGap hcut prime large).mono le_rfl ?_
  rintro _ out ⟨hout,hcerts⟩
  exact ⟨fun i hi => (hout i ⟨by omega,hi.2⟩).trans (hKeep i hi.1),hcerts⟩

/-- A certificate pass may choose its certificates at runtime. Its postcondition
supplies their soundness and the per-incidence charges used by the host. -/
theorem fullFoldCertifiedStage_meets {lim : Limits} {P : Program}
    {d entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock
      n U ab bc ac s modulus cnt top act gt N blocks base last marks rounds
      mins cert winning cutoff stageTime protect j : ℕ}
    {μ : ℕ → ℤ} {z : Fin (blocks*N) → ℕ} (hN : 0 < N)
    (st : EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks j μ)
    (hentry : P[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hstage : Meets lim P pStage (d+1)
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ stageTime fun _ mem =>
      ∃ (A D : ℕ → Bool) (C : ℕ → Certificate)
        (falseCount : Fin (blocks*N) → ℕ) (initialMass finalMass live : ℕ) (rate : ℝ),
        Arr mem act (blocks*N) (fun i => bitB (A i)) ∧
        Arr mem cert (blocks*N) (fun i => trialCertificateCode (C i)) ∧
        Arr mem marks N (fun i => bitB (D i)) ∧ Kept μ mem protect ∧
        (∀ i : Fin (blocks*N), A i.val = true ↔ i ∈ st.state.active) ∧
        (∀ g : Fin N, D g.val = true ↔ g ∈ st.state.marked) ∧
        (∀ i ∈ st.state.active, C i.val = .yes → 0 < z i) ∧
        (∀ i ∈ st.state.active, C i.val = .no → z i = 0) ∧
        (∀ i ∈ st.state.active, C i.val = .undecided → live-cutoff ≤ cutoff*falseCount i) ∧
        (∑ i ∈ st.state.active, falseCount i) = finalMass ∧
        0 ≤ rate ∧ rate ≤ 1/2 ∧ 0 < live ∧ (cutoff : ℝ) ≤ rate*live ∧
        (finalMass : ℝ) ≤ rate^rounds*initialMass ∧ initialMass ≤ s * st.state.active.card ∧
        4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : P[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hpa : protect ≤ act) (hpm : protect ≤ marks)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d
      [n,U,ab,bc,ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ (stageTime+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i => ⟨i.val%N,Nat.mod_lt _ hN⟩) z act marks (j+1) mem) ∧
        Kept μ mem protect := by
  apply Meets.of_body hentry
  unfold primeEqualityStageBody
  refine Ends.callToThen hstage ?_ ?_ (by omega) ?_
  · rintro _ mem ⟨A,D,C,falseCount,initialMass,finalMass,live,rate,ha,hc,hm,hkeep,hA,hD,hyes,hno,
      hcharge,hfinal,hrate,hhalf,hpool,hratio,hdecay,hinitial,henough⟩
    refine Ends.callTo (equalityUpdate_meets huEntry hmEntry hpEntry hmBlock hpBlock ha hc hm
      hsa hsc hsm hda hdc hac hw hword hblocks hdepth) ?_ ?_ (by omega) ?_
    · rintro _ mem' ⟨hm',ha',hframe⟩
      refine ⟨EqualityStageMemory.step_of_charges hN st A D C hA hD hyes hno
        falseCount initialMass finalMass live cutoff rounds s rate hcharge hfinal hrate hhalf
        hpool hratio hdecay hinitial henough hm' ha',?_⟩
      exact fun i hi => (hframe i (Or.inl (by omega)) (Or.inl (by omega))).trans (hkeep i hi)
    · light_side
    · light_time
  · light_side
  · light_time

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Interpret the live prefix in the exact order produced by greedy deletion. -/
def fullFoldFinalPayloadState {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (s len : ℕ)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    GreedyPayloadState :=
  ⟨modulus, List.ofFn (fun i : Fin (Q-j) => st.live i.val), fullFoldTrialPayload x s len modulus⟩

theorem fullFoldFinalPayloadState_live {floor base Q j modulus : ℕ} {mem : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (s len : ℕ) (hfloor : 0 < floor)
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus mem) :
    let state := fullFoldFinalPayloadState x s len st
    state.remaining.length = Q-j ∧
      Seg mem base (state.remaining.map fun p : ℕ => (p : ℤ)) ∧ state.remaining.Nodup ∧
      (∀ q ∈ state.remaining, q.Prime ∧ floor ≤ q ∧ q < 2*floor) := by
  dsimp [fullFoldFinalPayloadState]
  refine ⟨List.length_ofFn, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < Q-j := by simpa only [List.length_map,List.length_ofFn] using hi
    simpa only [List.getElem_map,List.getElem_ofFn] using st.liveRead i hi'
  · apply List.nodup_ofFn.mpr
    intro i k he
    exact Fin.ext (st.liveDistinct i.val i.isLt k.val k.isLt he)
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    have h := (st.liveMem _).mp ⟨i.val,i.isLt,rfl⟩
    exact (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)

/-- Run certification directly from the actual live prime prefix. -/
theorem fullFoldPrimeFinish_of_live {P₀ R : Program} {lim : Limits}
    {p pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q j modulus : ℕ}
    (st : PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q j modulus μ)
    (hfloor : 0 < floor) (hlive : 0 < Q-j)
    (hentry : (P₀ ++ R)[p]? = some (primeFinishBody pOracle pCert))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+2 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hbase : base+(Q-j) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hinit : ∀ i < len, μ (mins+i) = (s : ℤ))
    (hneedWin : (need [x.n,x.U,s,modulus]).Ok lim top (d+1))
    (hneedTrial : ∀ slot < Q-j, (need [x.n,x.U,s,modulus*st.live slot]).Ok lim top (d+3))
    (htimeWin : To [x.n,x.U,s,modulus] ≤ time)
    (htimeTrial : ∀ slot < Q-j, To [x.n,x.U,s,modulus*st.live slot] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-j)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-j) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(j+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) p d [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,mins,cnt,top,len,base,
      ((Q-j : ℕ) : ℤ),dst,winning,cutoff] μ
      (time + (trialMinScanTime (Q-j) len time + trialClassifyTime len + 25) + 60)
      (fun _ out => KeptBut μ out protect dst len ∧ ∀ i : Fin len,
        let c := (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len) (fullFoldFinalPayloadState x s len st)).get i
        out (dst+i.val) = trialCertificateCode c ∧
        (c = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
        (c = .no → primeIncidenceExactCount x s i.val = 0) ∧
        (c = .undecided → (Q-j)-cutoff ≤ cutoff*
          (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
            (fullFoldIncidenceGap x i.val) modulus).card)) := by
  let state := fullFoldFinalPayloadState x s len st
  obtain ⟨hLen,hList,hDistinct,hPrime⟩ := fullFoldFinalPayloadState_live x s len hfloor st
  have hPos : 1 ≤ modulus := by
    rw [st.modulusEq]
    exact Nat.succ_le_of_lt (Finset.prod_pos fun p hp =>
      ((mem_foldedPrimePoolList hfloor).mp
        (List.mem_toFinset.mp (st.selectedSubset hp))).1.pos)
  have hSlot (q : ℕ) (hq : q ∈ state.remaining) : ∃ i < Q-j, st.live i = q := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨i.val,i.isLt,rfl⟩
  have hWord (q : ℕ) (hq : q ∈ state.remaining) : (modulus : ℤ)*q ≤ lim.word := by
    obtain ⟨i,hi,rfl⟩ := hSlot q hq
    rw [← Nat.cast_mul]
    exact (Int.ofNat_le.mpr (fullFoldGreedyTrialModulus_le hfloor st hi)).trans htrialWord
  have hNE : state.remaining.toFinset.Nonempty :=
    ⟨st.live 0,List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨⟨0,hlive⟩,rfl⟩)⟩
  change state.remaining.length = Q-j at hLen
  have h := fullFoldPrimeFinish_of_oracle x state hentry hcert hscan hmin hclass horacle hx hdepth
    hs hsN hlen hPos hprotect hwinning hList (by rw [hLen]; exact hbase) hguard hmins hcnt htop hinit
    hWord hneedWin (fun q hq => by obtain ⟨i,hi,rfl⟩ := hSlot q hq; exact hneedTrial i hi)
    htimeWin (fun q hq => by obtain ⟨i,hi,rfl⟩ := hSlot q hq; exact htimeTrial i hi)
    hdst hsepM hsepC hwords htwo (by rw [hLen]; exact hproducts)
    floor hNE hDistinct rfl hfloor hGap (by rw [hLen]; exact hcut)
    (fun q hq => (hPrime q hq).1) (fun q hq => (hPrime q hq).2.1)
  simpa only [hLen,state,fullFoldFinalPayloadState,List.length_ofFn] using h

/-- Execute the greedy loop and certify using the surviving live prefix. -/
theorem fullFoldPrimeStage_of_loop {P₀ R : Program} {lim : Limits}
    {p pLoop pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base len s cutoff guard
      protect time loopTime cntActive gt N blocks marks : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (active : Finset (Fin len))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hentry : (P₀ ++ R)[p]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : Meets lim (P₀ ++ R) pLoop (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,cntActive,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds]
      μ loopTime fun ret mem =>
        ∃ M : ℕ, ret = (M : ℤ) ∧
          Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
          ((falseWitnesses (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
          ∀ i < len, mem (mins+i) = (s : ℤ))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+3 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : len = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+len ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+len ≤ cnt) (hcnt : cnt+len ≤ top)
    (htop : top ≤ lim.space)
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+2))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+4))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+len ≤ lim.space)
    (hsepM : Apart dst len mins len) (hsepC : Apart dst len winning len)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) p d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,cntActive,gt,N,blocks,base,
        ((Q-1 : ℕ) : ℤ),marks,rounds,mins,len,dst,winning,cutoff] μ
      (loopTime+(time+(trialMinScanTime (Q-rounds) len time+trialClassifyTime len+25)+60)+80)
      (fun _ out => KeptBut μ out protect dst len ∧
        ∃ (modulus : ℕ) (C : Fin len → Certificate),
          ((falseWitnesses (fullFoldActiveWitnesses x s active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧
          ∀ i : Fin len, out (dst+i.val) = trialCertificateCode (C i) ∧
            (C i = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
            (C i = .no → primeIncidenceExactCount x s i.val = 0) ∧
            (C i = .undecided → (Q-rounds)-cutoff ≤ cutoff*
              (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
                (fullFoldIncidenceGap x i.val) modulus).card)) := by
  have hLast : Q-1+1 = Q := by omega
  refine primeStage_meets (fun M mem => Nonempty (PrimeGreedyState
      (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
    ((falseWitnesses (fullFoldActiveWitnesses x s active)
      (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
      rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s active)
        (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
    ∀ i < len, mem (mins+i) = (s : ℤ))
    hentry (by omega) (by rw [hLast]; exact hQword) (by omega) hloop ?_
  rintro M mem ⟨⟨st⟩,hDecay,hKeep,hInit⟩
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hKeep }
  have hM := (fullFoldGreedyModulus_le hfloor st).trans
    (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (Nat.le_succ rounds))
  rw [hLast]
  refine (fullFoldPrimeFinish_of_live x st hfloor (by omega) hfinish hcert hscan hmin hclass
    horacle hx' (by omega) hs hsN hlen hprotect hwinning hbase hguard hmins hcnt htop hInit
    (hneedWin M hM) (fun slot hslot => hneedTrial _ (fullFoldGreedyTrialModulus_le hfloor st hslot))
    (htime M (st.scheduledModulus (Nat.le_succ rounds)))
    (fun slot hslot => htime _ (st.scheduledTrial hslot le_rfl))
    hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord).mono le_rfl ?_
  rintro _ out ⟨hFrame,hCert⟩
  exact ⟨fun i hi => (hFrame i hi).trans (hKeep i hi.1),
    M,(fun i => (certifyGreedyPayload len s cutoff (fullFoldTrialPayload x s len)
      (fullFoldFinalPayloadState x s len st)).get i),hDecay,hCert⟩

/-- Transfer the greedy stage outcome to the actual array update. -/
theorem fullFoldCertifiedStage_of_primeStage {lim : Limits} {P : Program}
    {d entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock
      s modulus cnt top act gt N blocks base last marks rounds
      mins cert winning cutoff stageTime protect frame j : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst) (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : P[entry]? = some (primeEqualityStageBody pStage pUpdate))
    {live : ℕ} {rate : ℝ}
    (hstage : Meets lim P pStage (d+1)
      [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ stageTime fun _ mem =>
      KeptBut μ mem protect cert (blocks*N) ∧
      ∃ (M : ℕ) (C : Fin (blocks*N) → Certificate),
        ((falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
          rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧
        ∀ i : Fin (blocks*N), mem (cert+i.val) = trialCertificateCode (C i) ∧
          (C i = .yes → 0 < primeIncidenceExactCount x s i.val) ∧
          (C i = .no → primeIncidenceExactCount x s i.val = 0) ∧
          (C i = .undecided → live-cutoff ≤ cutoff*
            (falseWitnesses (fullFoldIncidenceWitnesses x s i.val)
              (fullFoldIncidenceGap x i.val) M).card))
    (hprotectCert : protect ≤ cert)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2) (hLive : 0 < live)
    (hRatio : (cutoff : ℝ) ≤ rate*live) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : P[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : P[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : P[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : P[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : P[pPruneBlock]? = some equalityPruneBlockBody)
    (hsa : act+blocks*N ≤ lim.space) (hsc : cert+blocks*N ≤ lim.space)
    (hsm : marks+N ≤ lim.space) (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N cert (blocks*N)) (hac : Apart act (blocks*N) cert (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 : ℤ) ≤ lim.word)
    (hblocks : (blocks : ℤ) ≤ lim.word) (hdepth : d+2 < lim.depth) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,modulus,cnt,top,act,gt,N,blocks,base,last,marks,rounds,
        mins,blocks*N,cert,winning,cutoff] μ (stageTime+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧
        Kept μ mem frame := by
  classical
  refine fullFoldCertifiedStage_meets hN st hentry (hstage.mono le_rfl ?_)
    huEntry hmEntry hpEntry hmBlock hpBlock hsa hsc hsm hda hdc hac hpa hpm hw hword hblocks hdepth
  rintro _ mem ⟨hkeep,M,C,hdecay,hcodes⟩
  let A (i : ℕ) := if hi : i < blocks*N then decide (⟨i,hi⟩ ∈ st.state.active) else false
  let D (g : ℕ) := if hg : g < N then decide (⟨g,hg⟩ ∈ st.state.marked) else false
  let codes (i : ℕ) := if hi : i < blocks*N then C ⟨i,hi⟩ else .no
  let mass (modulus : ℕ) := (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
    (fun w => fullFoldIncidenceGap x w.1.val w.2) modulus).card
  let falseCount (i : Fin (blocks*N)) :=
    (falseWitnesses (fullFoldIncidenceWitnesses x s i.val) (fullFoldIncidenceGap x i.val) M).card
  have hKept (i : ℕ) (hi : i < protect) : mem i = μ i :=
    hkeep i ⟨hi,Or.inl (hi.trans_le hprotectCert)⟩
  refine ⟨A,D,codes,falseCount,mass 1,mass M,live,rate,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    hRate,hHalf,hLive,hRatio,hdecay,fullFoldInitialFalseMass_le x s _,hEnough⟩
  · intro i hi
    rw [hKept _ (by omega)]
    simpa only [A,dif_pos hi] using st.activeRead ⟨i,hi⟩
  · intro i hi
    simpa only [codes,dif_pos hi] using (hcodes ⟨i,hi⟩).1
  · intro g hg
    rw [hKept _ (by omega)]
    simpa only [D,dif_pos hg] using st.marksRead ⟨g,hg⟩
  · exact fun i hi => hKept i (hi.trans_le hFrame)
  · intro i
    simp [A,i.isLt]
  · intro g
    simp [D,g.isLt]
  · intro i _
    simpa only [codes,dif_pos i.isLt] using (hcodes i).2.1
  · intro i _
    simpa only [codes,dif_pos i.isLt] using (hcodes i).2.2.1
  · intro i _
    simpa only [codes,dif_pos i.isLt,falseCount] using (hcodes i).2.2.2
  · exact (fullFoldFalseMass_eq_sum x s M st.state.active).symm

/-- The native greedy and certification routines feed one halving update. -/
theorem fullFoldEqualityStage_fromLoop_meets {P₀ R : Program} {lim : Limits}
    {entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time loopTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : Meets lim (P₀ ++ R) pLoop (d+2)
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds]
      μ loopTime fun ret mem =>
        ∃ M : ℕ, ret = (M : ℤ) ∧
          Nonempty (PrimeGreedyState (foldedPrimePoolList floor).toFinset base Q rounds M mem) ∧
          ((falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
            (fun w => fullFoldIncidenceGap x w.1.val w.2) M).card : ℝ) ≤
            rate^rounds * (falseWitnesses (fullFoldActiveWitnesses x s st.state.active)
              (fun w => fullFoldIncidenceGap x w.1.val w.2) 1).card ∧ Kept μ mem protect ∧
          ∀ i < (blocks*N), mem (mins+i) = (s : ℤ))
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+4 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+3))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+5))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds,
        mins,blocks*N,dst,winning,cutoff] μ
      ((loopTime+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  have hRun := fullFoldPrimeStage_of_loop x st.state.active hfloor hlive hQword hstage hfinish
    hloop hcert hscan hmin hclass horacle hx (by omega) hs hsN hlen hprotect hwinning hbase hguard
    hmins hcnt htop hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord
  exact fullFoldCertifiedStage_of_primeStage x hN st hentry hRun hprotectCert hkeepAct hkeepMarks
    hRate hHalf (by omega) hRatio hEnough huEntry hmEntry hpEntry hmBlock hpBlock
    (hkeepAct.trans (by omega)) hdst (hkeepMarks.trans (by omega)) hda hdc hac hpa hpm hFrame
    hwords htwo hblocks (by omega)


/-- Initialize from the cutoff guard using the native sieve, then run the
certified stage with the resulting pool size and freshly filled minima. -/
theorem fullFoldInitializedStage_meets {lim : Limits} {P : Program}
    {d entry pInit pStage pCeil pSieveInit pSieve pFilter pFill s cnt top act gt N blocks
      base guard marks rounds mins cert winning cutoff tmp table protect frame j tick : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst) (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : P[entry]? = some (primeInitializedStageBody pInit pStage))
    (hinit : P[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hsieveInit : P[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : P[pSieve]? = some sieveBody) (hfilter : P[pFilter]? = some poolFilterBody)
    (hfill : P[pFill]? = some fillBody)
    (hdepth : d+2 < lim.depth) (hprefix : protect ≤ tmp)
    (htmp : tmp+2*2^Nat.clog 2 guard ≤ base)
    (hpool : base+2*2^Nat.clog 2 guard ≤ table)
    (htable : table+2*2^Nat.clog 2 guard ≤ mins)
    (hspace : mins+blocks*N ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word)
    (hsize : (4*2^Nat.clog 2 guard+1 : ℕ) ≤ lim.word)
    (hact : act+blocks*N ≤ protect) (hmarks : marks+N ≤ protect)
    (hframe : frame ≤ protect)
    (hroom : rounds < (foldedPrimePoolList (2^Nat.clog 2 guard)).length)
    (hstage : ∀ mem,
      SegN mem base (foldedPrimePoolList (2^Nat.clog 2 guard)) →
      (∀ i < blocks*N, mem (mins+i) = (s : ℤ)) →
      (∃ st' : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
          (fun i => primeIncidenceExactCount x s i.val) act marks j mem, st'.state = st.state) →
      Kept μ mem protect →
      Meets lim P pStage (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,
          (((foldedPrimePoolList (2^Nat.clog 2 guard)).length-1 : ℕ) : ℤ),marks,rounds,
          mins,blocks*N,cert,winning,cutoff] mem tick fun _ out =>
        Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
          (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) out) ∧ Kept mem out frame) :
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,guard,marks,rounds,
        mins,blocks*N,cert,winning,cutoff,tmp,table] μ
      (dyadicCeilTime guard+foldedStageInitTime (2^Nat.clog 2 guard) (blocks*N)+14+tick+80)
      (fun _ mem => Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) =>
        ⟨i.val%N,Nat.mod_lt _ hN⟩) (fun i => primeIncidenceExactCount x s i.val)
        act marks (j+1) mem) ∧ Kept μ mem frame) := by
  have hfloor : 0 < 2^Nat.clog 2 guard := by positivity
  have hLen := foldedPrimePoolList_length_le hfloor
  have hInit := foldedStageInitFromGuard_meets (d := d+1) (fr := protect) (μ := μ) (cap := s)
    hinit hceil hsieveInit hsieve hfilter hfill hdepth hprefix htmp hpool htable hspace hword hsize
  refine primeInitializedStage_meets hentry (by omega) (by omega) (by omega)
    (by omega) hInit ?_
  intro mem hp hm hk
  have hState : ∃ st' : EqualityStageMemory
      (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j mem, st'.state = st.state := by
    exact ⟨{ st with activeRead := fun i => (hk _ (by have := i.isLt; omega)).trans (st.activeRead i)
                     marksRead := fun g => (hk _ (by have := g.isLt; omega)).trans (st.marksRead g) },rfl⟩
  have hmin (i : ℕ) (hi : i < blocks*N) : mem (mins+i) = (s : ℤ) := by
    have hr := hm i (by simpa only [List.length_replicate] using hi)
    simpa only [List.getElem_replicate] using hr
  exact (hstage mem hp hmin hState hk).mono le_rfl fun _ _ ⟨hNext,hKeep⟩ =>
    ⟨hNext,fun i hi => (hKeep i hi).trans (hk i (hi.trans_le hframe))⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

theorem fullFoldGreedyLoop_of_oracle {P₀ R : Program} {lim : Limits}
    {d entry pRound pScan pRow pChoose pArgmin pSelect pErase pOracle pAggr
      top act gt N m base done oracleTime s cnt mins rounds roundTime floor protect stage cutoff : ℕ}
    {To : List ℕ → ℕ} {need : List ℕ → Need} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst) (hN : 0 < N) {rate : ℝ}
    (st : EqualityStageMemory (fun i : Fin (m*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act done stage μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeGreedyLoopBody pRound))
    (hround : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pScan pChoose))
    (hscan : (P₀ ++ R)[pScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hsol : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hfloor : 0 < floor) (hroom : rounds < (foldedPrimePoolList floor).length)
    (hwidth : 1 ≤ s) (hwidthN : s ≤ x.n) (hlen : (x.n+s-1)/s*(x.n*x.n) = m*N)
    (hact : act+m*N ≤ protect) (hdone : done+N ≤ protect) (hpa : protect ≤ base)
    (hbase : base+(foldedPrimePoolList floor).length ≤ gt)
    (hminInit : ∀ i < m*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+m*N ≤ gt)
    (hminApart : Apart base (foldedPrimePoolList floor).length mins (m*N))
    (htable : gt+(foldedPrimePoolList floor).length*N ≤ cnt)
    (hcnt : cnt+m*N ≤ top) (htop : top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hQ : ((foldedPrimePoolList floor).length : ℤ) ≤ lim.word)
    (hproducts : (((2*floor)^rounds : ℕ) : ℤ) ≤ lim.word)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hword : ((m*s+m+1 : ℕ) : ℤ) ≤ lim.word)
    (hscore : ((N*(m*s)+N+(foldedPrimePoolList floor).length+1 : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d+3 < lim.depth)
    (hneed : ∀ p ≤ (2*floor)^rounds, (need [x.n,x.U,s,p]).Ok lim top (d+4))
    (htime : ∀ p, FullFoldScheduledModulus floor (rounds+1) p → To [x.n,x.U,s,p] ≤ oracleTime)
    (hTick : ∀ q ≤ (foldedPrimePoolList floor).length,
      q*(oracleTime+tAggr N m+150)+tArgmin N q+180 ≤ roundTime)
    (hGap : 3*x.U < floor^(cutoff+1)) (hrate : 0 ≤ rate)
    (hratio : (cutoff : ℝ) ≤ rate*((foldedPrimePoolList floor).length-rounds : ℕ)) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,m,base,
        (((foldedPrimePoolList floor).length-1 : ℕ) : ℤ),done,rounds] μ
      (rounds*(roundTime+100)+20) fun ret out =>
      ∃ M : ℕ, ret = (M : ℤ) ∧
        FullFoldGreedyMemory floor base protect (fullFoldActiveWitnesses x s st.state.active)
          (fun w => fullFoldIncidenceGap x w.1.val w.2) rate μ rounds M out ∧
        ∀ i < m*N, out (mins+i) = (s : ℤ) := by
  classical
  let Q := (foldedPrimePoolList floor).length
  refine fullFoldGreedyLoop_meets x st.state.active hentry hpool hroom (by omega) (by omega)
    (by omega) hminInit hminBound hminApart hfloor hproducts ?_
  rintro j hj M mem ⟨⟨pool⟩,hdecay,hkeep⟩
  let last := Q-1-j
  have hLast : last+1 = Q-j := by dsimp [last]; omega
  have hLive (i : ℕ) (hi : i ≤ last) : i < Q-j := by omega
  have hPrime (p : ℕ) (hp : p ∈ (foldedPrimePoolList floor).toFinset) :=
    (mem_foldedPrimePoolList hfloor).mp (List.mem_toFinset.mp hp)
  have hLivePrime (i : ℕ) (hi : i ≤ last) :=
    hPrime (pool.live i) (Finset.mem_sdiff.mp ((pool.liveMem _).mp ⟨i,hLive i hi,rfl⟩)).1
  have hM : 0 < M := by
    rw [pool.modulusEq]
    exact Finset.prod_pos fun p hp => (hPrime p (pool.selectedSubset hp)).1.pos
  have hP (i : ℕ) (hi : i ≤ last) : M*pool.live i ≤ (2*floor)^rounds :=
    (fullFoldGreedyTrialModulus_le hfloor pool (hLive i hi)).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (by omega))
  have hMw : (M : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr ((fullFoldGreedyModulus_le hfloor pool).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*floor) (by omega)))).trans hproducts
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hkeep }
  let current : EqualityStageMemory (fun i : Fin (m*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act done stage mem :=
    { st with activeRead := fun i => (hkeep _ (by have := i.isLt; omega)).trans (st.activeRead i)
              marksRead := fun g => (hkeep _ (by have := g.isLt; omega)).trans (st.marksRead g) }
  let A (i : ℕ) := if hi : i < m*N then decide (⟨i,hi⟩ ∈ st.state.active) else false
  let D (g : ℕ) := if hg : g < N then decide (⟨g,hg⟩ ∈ st.state.marked) else false
  have hA (i : Fin (m*N)) : A i.val = true ↔ i ∈ current.state.active := by simp [A,i.isLt,current]
  have hD (g : Fin N) : D g.val = true ↔ g ∈ current.state.marked := by simp [D,g.isLt,current]
  let y : OracleInst := ⟨x.toTriInst,s,M,cnt⟩
  have hRatio : (cutoff : ℝ) ≤ rate*(Q-j : ℕ) :=
    hratio.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (by omega)) hrate)
  have hT : gt+(last+1)*N ≤ cnt :=
    (Nat.add_le_add_left (Nat.mul_le_mul_right N (by omega : last+1 ≤ Q)) gt).trans htable
  have hS : ((N*(m*s)+N+(last+1)+1 : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (by omega : N*(m*s)+N+(last+1)+1 ≤ N*(m*s)+N+Q+1)).trans hscore
  have hRun := fullFoldGreedyRound_of_oracle (d := d+1) y x rfl hround hscan hrow haggr hchoose
    hargmin hselect herase hsol (hx'.toPre.mono (by omega)) hwidth hwidthN hlen
    (fun i hi => pool.liveRead i (hLive i hi))
    (fun i hi k hk => pool.liveDistinct i (hLive i hi) k (hLive k hk))
    (fun i hi => by simpa only [A,dif_pos hi] using current.activeRead ⟨i,hi⟩)
    (fun g hg => by simpa only [D,dif_pos hg] using current.marksRead ⟨g,hg⟩)
    (by omega : base+last < gt) (by omega : act+m*N ≤ gt) (by omega : done+N ≤ gt)
    hT hcnt htop hw hMw
    (fun i hi => (Int.ofNat_le.mpr (hLivePrime i hi).2.2.le).trans hprimeWord)
    (fun i hi => ⟨Nat.mul_pos hM (hLivePrime i hi).1.pos,
      by rw [← Nat.cast_mul]; exact (Int.ofNat_le.mpr (hP i hi)).trans hproducts⟩)
    hword hS (by omega) (fun i hi => hneed _ (hP i hi)) (fun i hi => htime _ (pool.scheduledTrial (hLive i hi) (by omega)))
    hN current pool (fun _ _ => rfl) hLast hA hD hx' hpa (by omega)
    hfloor hGap (fun p hp => (hPrime p hp).1) (fun p hp => (hPrime p hp).2.1) hrate hRatio hdecay
  refine hRun.mono (hTick _ (by omega)) ?_
  rintro _ out ⟨next,hret,hst,hMass,hKeep,hFrame⟩
  exact ⟨next,hret,⟨hst,hMass,fun i hi => (hKeep i hi).trans (hkeep i hi)⟩,by simpa only [hLast] using hFrame⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The sieve schedule provides one rate for every physical live prefix,
including the prefix used by the final certification scan. -/
theorem fullFoldNativeSchedule_bounds (rounds : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ threshold : ℕ, 2 ≤ threshold ∧
      ∀ U gapBits s : ℕ, 0 < U → 0 < s → Real.log U ≤ 4*c*gapBits →
      let floor := foldedPrimePoolStart threshold gapBits s (rounds+1)
      let primes := foldedPrimePoolList floor
      let cutoff := Nat.log floor U
      let root := rationalPowerBlockSize (4*s) 1 (rounds+1)
      let rate : ℝ := 1/(root : ℝ)
      2 ≤ floor ∧ rounds < primes.length ∧ U < floor^(cutoff+1) ∧
        0 ≤ rate ∧ rate ≤ 1/2 ∧ 4*(s : ℝ)*rate^(rounds+1) ≤ 1 ∧
        (cutoff : ℝ) ≤ rate*(primes.length-rounds : ℕ) ∧ cutoff ≤ primes.length-rounds := by
  obtain ⟨c,hc,threshold,hT,hTrial⟩ := foldedPrimePool_trialBounds (rounds+1)
  refine ⟨c,hc,threshold,hT,?_⟩
  intro U gapBits s hU hs hBits
  dsimp only
  let floor := foldedPrimePoolStart threshold gapBits s (rounds+1)
  let primes := foldedPrimePoolList floor
  let cutoff := Nat.log floor U
  let root := rationalPowerBlockSize (4*s) 1 (rounds+1)
  let rate : ℝ := 1/(root : ℝ)
  obtain ⟨hPow,hGuard,_⟩ :=
    foldedPrimePoolStart_bounds threshold gapBits s (rounds+1) hT hs (by omega)
  have hFloor : 2 ≤ floor := hT.trans ((le_max_left threshold _).trans hGuard)
  have hRoot : 2 ≤ root := by
    by_contra! h
    have hOne := Nat.pow_le_pow_left (show root ≤ 1 by omega) (rounds+1)
    simp only [one_pow] at hOne
    change 4*s ≤ root^(rounds+1) at hPow
    omega
  have hRootR : (2 : ℝ) ≤ root := by exact_mod_cast hRoot
  have hrate : 0 ≤ rate := by dsimp [rate]; positivity
  have hhalf : rate ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hRootR
  have hcancel : rate * root ≤ 1 := by
    dsimp [rate]
    rw [div_mul_cancel₀ _ (by linarith : (root : ℝ) ≠ 0)]
  have hNodup : primes.Nodup := (Finset.sort_nodup _ _).filter _
  have hRoom : rounds < primes.length := by
    by_contra! h
    have hUsed : primes.toFinset.card ≤ rounds+1 := by
      rw [List.toFinset_card_of_nodup hNodup]
      omega
    have hLive := (hTrial U gapBits s hU hBits primes.toFinset hUsed).1
    exact (by simpa [floor,primes] using hLive : False)
  let used := (primes.take rounds).toFinset
  have hUsedSub : used ⊆ primes.toFinset := fun p hp =>
    List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hUsedCard : used.card = rounds := by
    rw [List.toFinset_card_of_nodup (hNodup.take),List.length_take,min_eq_left hRoom.le]
  obtain ⟨hLive,hQuot,_⟩ := hTrial U gapBits s hU hBits used (by omega)
  change (primes.toFinset \ used).Nonempty at hLive
  change (cutoff : ℝ) / (primes.toFinset \ used).card ≤ rate at hQuot
  have hLiveCard : (primes.toFinset \ used).card = primes.length-rounds := by
    rw [Finset.card_sdiff_of_subset hUsedSub,List.toFinset_card_of_nodup hNodup,hUsedCard]
  rw [hLiveCard] at hQuot
  have hPos : (0 : ℝ) < (primes.length-rounds : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hRoom
  have hRatio := (div_le_iff₀ hPos).mp hQuot
  have hCut : cutoff ≤ primes.length-rounds := by
    have hr : (cutoff : ℝ) ≤ (primes.length-rounds : ℕ) := hRatio.trans (by nlinarith only [hhalf,hPos])
    exact_mod_cast hr
  exact ⟨hFloor,hRoom,Nat.lt_pow_succ_log_self (show 1 < floor by omega) U,hrate,hhalf,
    stageRoot_sufficient s rounds root rate (by omega) hrate hcancel hPow,hRatio,hCut⟩

/-- Verify the greedy loop, classification and update against one modular-count solver. -/
theorem fullFoldEqualityStage_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityStageBody pStage pUpdate))
    (hfloor : 0 < floor) (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hpool : Seg μ base ((foldedPrimePoolList floor).map fun p : ℕ => (p : ℤ)))
    (hminInit : ∀ i < blocks*N, μ (mins+i) = (s : ℤ))
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+5 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+6))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+3))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+5))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,1,cnt,top,act,gt,N,blocks,base,((Q-1 : ℕ) : ℤ),marks,rounds,
        mins,blocks*N,dst,winning,cutoff] μ
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  subst Q
  have hPow : (2*floor)^rounds ≤ (2*floor)^(rounds+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ rounds)
  have hLoopRun := fullFoldGreedyLoop_of_oracle (d := d+2) x hN st hloop hroundEntry
    hTrialScan hrow haggr hchoose hargmin hselect herase horacle hx hpool hfloor hlive hs hsN hlen.symm
    hkeepAct hkeepMarks hPoolFrame hpoolGT hminInit hminBound hminApart hscoreTable hcnt htop hwords
    hQword ((Int.ofNat_le.mpr hPow).trans htrialWord) hprimeWord haggrWord hscoreWord
    (by omega) hneedRound htime hTick hGap hRate hRatio
  refine fullFoldEqualityStage_fromLoop_meets x hN st hentry hfloor hlive hQword hstage hfinish
    (hLoopRun.mono le_rfl ?_) hcert hscan hmin hclass horacle hx (by omega) hs hsN hlen hprotect hwinning hbase hguard
    hmins hcnt htop hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap htrialWord
    hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough huEntry hmEntry hpEntry hmBlock hpBlock
    hda hdc hac hpa hpm hFrame hblocks
  rintro _ _ ⟨M,hRet,⟨hState,hMass,hKeep⟩,hMin⟩
  exact ⟨M,hRet,hState,hMass,hKeep,hMin⟩

/-- Initialize the real sieve pool before the oracle-backed halving stage. -/
theorem fullFoldInitializedStage_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard tmp table pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame j : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : 0 < N)
    (st : EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
      (fun i => primeIncidenceExactCount x s i.val) act marks j μ)
    (hentry : (P₀ ++ R)[entry]? = some (primeInitializedStageBody pInit pInitialized))
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hprefix : protect ≤ tmp)
    (htmp : tmp+2*floor ≤ base) (hbaseTable : base+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hx : x.Pre μ protect)
    (hdepth : d+6 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+7))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+4))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+6))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,initGuard,marks,rounds,
        mins,blocks*N,dst,winning,cutoff,tmp,table] μ
      (dyadicCeilTime initGuard+foldedStageInitTime floor (blocks*N)+14+
        (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) (blocks*N) time+
        trialClassifyTime (blocks*N)+25)+60)+80)+2*(blocks*(45*N+80)+20)+100)+80) fun _ mem =>
      Nonempty (EqualityStageMemory (fun i : Fin (blocks*N) => ⟨i.val%N,Nat.mod_lt _ hN⟩)
        (fun i => primeIncidenceExactCount x s i.val) act marks (j+1) mem) ∧ Kept μ mem frame := by
  subst floor
  subst Q
  refine fullFoldInitializedStage_meets x hN st hentry hinit hceil hsieveInit hsieve hfilter hfill
    (by omega) hprefix htmp hbaseTable htable (hmins.trans (by omega)) hwords hsize hkeepAct hkeepMarks
    hFrame hlive ?_
  rintro mem hpool hminInit ⟨state,_⟩ hkeep
  have hx' : x.Pre mem protect := { hx with toPre := hx.toPre.keep hkeep }
  exact fullFoldEqualityStage_of_oracle x hN state hInitialized (by positivity) hlive hQword
    hstage hfinish hloop hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase rfl
    hpool hminInit hminBound hpoolGT hminApart hscoreTable hprimeWord hscoreWord haggrWord
    hPoolFrame hTick hcert hscan hmin hclass horacle hx' (by omega) hs hsN hlen hprotect hwinning
    hbase hguard hmins hcnt htop hneedRound hneedWin hneedTrial htime hdst hsepM hsepC hwords
    htwo hproducts hcut hGap htrialWord hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough
    huEntry hmEntry hpEntry hmBlock hpBlock hda hdc hac hpa hpm hFrame hblocks

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The concrete initialization and halving loop, followed by the canonical
answer copy. Each call to the stage entry must establish the certified
halving invariant for the block-major incidences. -/
theorem fullFoldAllEdgesHost_meets {lim : Limits} {P : Program}
    {d entry pAuto pCopy pBits pHost pInit pFill pLoop pStage s fr cnt top act gt blocks base guard
      marks rounds mins cert winning cutoff tmp table stageTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (hentry : P[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : P[pCopy]? = some copyBody)
    (hauto : P[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : P[pBits]? = some blockBitsBody)
    (hhost : P[pHost]? = some (primeEqualityHostBody pInit pLoop))
    (hinit : P[pInit]? = some (primeEqualityInitBody pFill))
    (hfill : P[pFill]? = some fillBody)
    (hloop : P[pLoop]? = some (primeEqualityLoopBody pStage))
    (hs : 0 < s) (hn : 0 < x.n)
    (hblocks : blocks = (x.n+s-1)/s)
    (hact : fr ≤ act) (hmarks : fr ≤ marks)
    (hout : x.out+x.n*x.n ≤ fr)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : 1 ≤ lim.word)
    (hdepth : d+3 < lim.depth)
    (hgeometry :
      let N := x.n*x.n
      let len := blocks*N
      act+len ≤ lim.space ∧ marks+N ≤ lim.space ∧ Apart act len marks N ∧
      (2 : ℤ)^Nat.size len ≤ lim.word ∧ (Nat.size len : ℤ) ≤ lim.word)
    (hstage :
      let N := x.n*x.n
      let len := blocks*N
      let pair (i : Fin len) : Fin N := ⟨i.val%N,Nat.mod_lt _ (Nat.mul_pos hn hn)⟩
      let z (i : Fin len) := primeIncidenceExactCount x s i.val
      ∀ j < Nat.log 2 len+1, ∀ mem,
        Nonempty (EqualityStageMemory pair z act marks j mem) → Kept μ mem fr →
        Meets lim P pStage (d+4)
          [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,(N : ℤ),blocks,base,guard,marks,rounds,
            mins,len,cert,winning,cutoff,tmp,table] mem stageTime fun _ mem' =>
          Nonempty (EqualityStageMemory pair z act marks (j+1) mem') ∧ Kept μ mem' fr) :
    let N := x.n*x.n
    let len := blocks*N
    Meets lim P entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,(N : ℤ),blocks,base,guard,marks,rounds,
        mins,len,cert,winning,cutoff,tmp,table,x.out] μ
      (blockBitsTime len+(fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime N+60)
      (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only at hgeometry hstage ⊢
  let N := x.n*x.n
  let len := blocks*N
  have hN : 0 < N := Nat.mul_pos hn hn
  have hB : 0 < blocks := by
    rw [hblocks]
    exact Nat.div_pos (by omega) hs
  have hLen : 0 < len := Nat.mul_pos hB hN
  obtain ⟨hfitA,hfitM,hsep,hmax,hsize⟩ := hgeometry
  have hLog : Nat.log 2 len+1 = Nat.size len :=
    le_antisymm (Nat.lt_size.2 (Nat.pow_log_le_self 2 (Nat.ne_of_gt hLen)))
      (Nat.size_le.2 (Nat.lt_pow_succ_log_self (by decide) len))
  let pair (i : Fin len) : Fin N := ⟨i.val%N,Nat.mod_lt _ hN⟩
  let z (i : Fin len) := primeIncidenceExactCount x s i.val
  refine primeEqualityCopyOut_meets x hentry hcopy ?_ hs (by omega) hfitM hmarks hout hw
  apply primeEqualityAuto_meets hauto hbits hmax hsize hLen (by omega)
  refine (primeEqualityHost_exact pair z hhost hinit hfill hloop hfitA hfitM hsep hact hmarks
    hw hword (by rw [hLog]; exact hsize) (by omega) ?_).mono le_rfl ?_
  · intro j hj mem hmem hkeep
    simpa only [Nat.add_assoc] using hstage j hj mem hmem hkeep
  · rintro _ mem ⟨hkeep,hbit,hHit⟩
    refine ⟨hkeep,hbit,?_⟩
    intro q hq
    have h := hHit ⟨q,hq⟩
    rw [← hblocks]
    exact h.trans ⟨fun ⟨i,hi,hz⟩ => ⟨i.val,i.isLt,congrArg Fin.val hi,hz⟩,
      fun ⟨i,hi,he,hz⟩ => ⟨⟨i,hi⟩,Fin.ext he,hz⟩⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Execute all-edges Exact Triangle with the native full-fold host. -/
theorem fullFoldAllEdgesHost_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard tmp table pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d dst mins winning cnt top base s cutoff guard
      protect time roundTime act gt N blocks marks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hN : N = x.n*x.n) (hn : 0 < x.n)
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*N) ≤ lim.word)
    (hSize : (Nat.size (blocks*N) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hprefix : protect ≤ tmp)
    (htmp : tmp+2*floor ≤ base) (hbaseTable : base+2*floor ≤ table)
    (htable : table+2*floor ≤ mins)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hminBound : mins+blocks*N ≤ gt)
    (hpoolGT : base+Q ≤ gt)
    (hminApart : Apart base Q mins (blocks*N))
    (hscoreTable : gt+Q*N ≤ cnt)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : ((N*(blocks*s)+N+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hPoolFrame : protect ≤ base)
    (hTick : ∀ q ≤ Q, q*(time+tAggr N blocks+150)+tArgmin N q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+10 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n) (hlen : (blocks*N) = (x.n+s-1)/s*(x.n*x.n))
    (hprotect : protect ≤ winning) (hwinning : winning+blocks*N ≤ guard)
    (hbase : base+(Q-rounds) ≤ winning)
    (hguard : guard ≤ mins) (hmins : mins+blocks*N ≤ cnt) (hcnt : cnt+blocks*N ≤ top)
    (htop : top ≤ lim.space)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim top (d+11))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+8))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim top (d+10))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hdst : dst+blocks*N ≤ lim.space)
    (hsepM : Apart dst (blocks*N) mins (blocks*N)) (hsepC : Apart dst (blocks*N) winning (blocks*N))
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hprotectCert : protect ≤ dst)
    (hkeepAct : act+blocks*N ≤ protect) (hkeepMarks : marks+N ≤ protect)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hda : Apart marks N act (blocks*N))
    (hdc : Apart marks N dst (blocks*N)) (hac : Apart act (blocks*N) dst (blocks*N))
    (hpa : frame ≤ act) (hpm : frame ≤ marks) (hFrame : frame ≤ protect)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*N
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*N+80)+20)+100)+80
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,s,cnt,top,act,gt,N,blocks,base,initGuard,marks,rounds,
        mins,len,dst,winning,cutoff,tmp,table,x.out] μ
      (blockBitsTime len+(fillTime len+fillTime N+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime N+60)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst N
  dsimp only
  refine fullFoldAllEdgesHost_meets x hentry hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop
    hs hn hBlocks hpa hpm hxFrame.belowOut hwords (by omega) (by omega)
    ⟨hkeepAct.trans (by omega),hkeepMarks.trans (by omega),(by unfold Apart at hda ⊢; omega),hMax,hSize⟩ ?_
  dsimp only
  rintro j _ mem ⟨st⟩ hKeep
  have hPre : x.Pre mem protect := { hxFrame with
    toPre := (hxFrame.toPre.keep hKeep).mono hFrame
    belowOut := hxFrame.belowOut.trans hFrame }
  refine (fullFoldInitializedStage_of_oracle x (Nat.mul_pos hn hn) st hOuterStage hInitialized
    hinit hceil hsieveInit hsieve hfilter hfill hfloorEq hprefix htmp hbaseTable htable hsize
    hlive hQword hstage hfinish hloop hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase
    hQeq hminBound hpoolGT hminApart hscoreTable hprimeWord hscoreWord haggrWord hPoolFrame hTick
    hcert hscan hmin hclass horacle hPre (by omega) hs hsN hlen hprotect hwinning hbase hguard hmins
    hcnt htop hneedRound hneedWin hneedTrial htime hdst hsepM hsepC hwords htwo hproducts hcut hGap
    htrialWord hprotectCert hkeepAct hkeepMarks hRate hHalf hRatio hEnough huEntry hmEntry hpEntry
    hmBlock hpBlock hda hdc hac hpa hpm hFrame hblocks).mono le_rfl ?_
  rintro _ out ⟨hNext,hFrame'⟩
  exact ⟨hNext,fun i hi => (hFrame' i hi).trans (hKeep i hi)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The arena has one output for each incidence array. The prime table
and sieve use capacity for the entire dyadic window. -/
def fullFoldHostArena (fr N blocks floor Q : ℕ) :=
  let len := blocks*N
  let act := fr
  let marks := act+len
  let protect := marks+N
  let cert := protect
  let tmp := cert+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+Q*N
  let top := cnt+len
  (marks,protect,tmp,base,table,winning,mins,gt,cnt,top)

theorem fullFoldHostArena_top (fr N blocks floor Q : ℕ) :
    (fullFoldHostArena fr N blocks floor Q).2.2.2.2.2.2.2.2.2 =
      fr+5*(blocks*N)+N+6*floor+Q*N := by
  unfold fullFoldHostArena
  dsimp only
  ring

/-- Recover the disjointness and fit conditions for the host call from its
single arena bound. -/
theorem fullFoldHostArena_layout {fr N blocks floor Q space : ℕ}
    (hQ : Q ≤ 2*floor)
    (hspace : fr+5*(blocks*N)+N+6*floor+Q*N ≤ space) :
    let (marks,protect,tmp,base,table,winning,mins,gt,cnt,top) :=
      fullFoldHostArena fr N blocks floor Q
    let len := blocks*N
    fr+len ≤ protect ∧ marks+N ≤ protect ∧ protect ≤ tmp ∧
      tmp+2*floor ≤ base ∧ base+2*floor ≤ table ∧ table+2*floor ≤ mins ∧
      base+Q ≤ winning ∧ winning+len ≤ mins ∧
      mins+len ≤ gt ∧ gt+Q*N ≤ cnt ∧ cnt+len ≤ top ∧ top ≤ space ∧
      Apart marks N fr len ∧ Apart marks N protect len ∧ Apart fr len protect len ∧
      Apart protect len mins len ∧ Apart protect len winning len ∧ Apart base Q mins len := by
  unfold fullFoldHostArena
  dsimp only
  refine ⟨by omega,le_rfl,by omega,le_rfl,le_rfl,by omega,by omega,le_rfl,
    le_rfl,le_rfl,le_rfl,?_,Or.inr le_rfl,Or.inl le_rfl,Or.inl (by omega),
    Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  linarith



/-- Allocate the arena from the caller's free pointer and invoke the
all-edges host. The block width and sieve parameters are scalar inputs. -/
def fullFoldHostArenaBody (pHost : ℕ) : Stmt :=
  .set 13 (v 0 *' v 0) ;;
  .set 14 (v 8 *' v 13) ;;
  .set 15 (v 6 +' v 14) ;;
  .set 16 (v 15 +' v 13) ;;
  .set 17 (v 16 +' v 14) ;;
  .set 18 (v 17 +' k 2 *' v 10) ;;
  .set 19 (v 18 +' k 2 *' v 10) ;;
  .set 20 (v 19 +' k 2 *' v 10) ;;
  .set 21 (v 20 +' v 14) ;;
  .set 22 (v 21 +' v 14) ;;
  .set 23 (v 22 +' v 11 *' v 13) ;;
  .set 24 (v 23 +' v 14) ;;
  .call pHost [v 0,v 1,v 2,v 3,v 4,v 7,v 23,v 24,v 6,v 22,v 13,v 8,v 18,v 9,
    v 15,v 12,v 21,v 14,v 16,v 20,M (v 6),v 17,v 19,v 5] 0

/-- The cutoff word is supplied by parameter setup at the first free cell.
It is read before the host initializes the active array at that address. -/
theorem fullFoldHostArena_meets {lim : Limits} {P : Program}
    {d entry pHost n U ab bc ac out fr s blocks initGuard floor Q rounds cutoff hostTime : ℕ}
    {μ : ℕ → ℤ} {post : ℤ → (ℕ → ℤ) → Prop}
    (he : P[entry]? = some (fullFoldHostArenaBody pHost))
    (hdepth : d < lim.depth)
    (hspace : fr+5*(blocks*(n*n))+n*n+6*floor+Q*(n*n) ≤ lim.space)
    (hword : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word) (hfr : fr < lim.space)
    (hArgs : ∀ i ∈ [n,U,ab,bc,ac,out,s,blocks,initGuard,rounds], (i : ℤ) ≤ lim.word)
    (hcut : μ fr = (cutoff : ℤ)) (hcw : (cutoff : ℤ) ≤ lim.word)
    (hhost :
      let N := n*n
      let len := blocks*N
      let (marks,protect,tmp,base,table,winning,mins,gt,cnt,top) :=
        fullFoldHostArena fr N blocks floor Q
      Meets lim P pHost (d+1)
        [n,U,ab,bc,ac,s,cnt,top,fr,gt,N,blocks,base,initGuard,marks,rounds,
          mins,len,protect,winning,cutoff,tmp,table,out] μ hostTime post) :
    Meets lim P entry d [n,U,ab,bc,ac,out,fr,s,blocks,initGuard,floor,Q,rounds] μ
      (hostTime+250) post := by
  let N := n*n
  let len := blocks*N
  let marks := fr+len
  let protect := marks+N
  let tmp := protect+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+Q*N
  let top := cnt+len
  have hTop : top ≤ lim.space := by
    change (fullFoldHostArena fr N blocks floor Q).2.2.2.2.2.2.2.2.2 ≤ lim.space
    rw [fullFoldHostArena_top]
    exact hspace
  have hChain : cnt ≤ top ∧ gt ≤ cnt ∧ mins ≤ gt ∧ winning ≤ mins ∧ table ≤ winning ∧
      base ≤ table ∧ tmp ≤ base ∧ protect ≤ tmp ∧ marks ≤ protect ∧ fr ≤ marks :=
    ⟨Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
      Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,Nat.le_add_right ..,
      Nat.le_add_right ..,Nat.le_add_right ..⟩
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := hChain
  have hN : N ≤ protect := Nat.le_add_left .. 
  have hLen : len ≤ marks := Nat.le_add_left ..
  have hFloor : 2*floor ≤ base := Nat.le_add_left ..
  have hScores : Q*N ≤ cnt := Nat.le_add_left ..
  have hArg0 := hArgs n (by simp)
  have hArg1 := hArgs U (by simp)
  have hArg2 := hArgs ab (by simp)
  have hArg3 := hArgs bc (by simp)
  have hArg4 := hArgs ac (by simp)
  have hArg5 := hArgs out (by simp)
  have hArg6 := hArgs s (by simp)
  have hArg7 := hArgs blocks (by simp)
  have hArg8 := hArgs initGuard (by simp)
  have hArg9 := hArgs rounds (by simp)
  apply Meets.of_body he
  unfold fullFoldHostArenaBody
  light_set (N : ℤ) using N,Nat.cast_mul
  light_set (len : ℤ) using len,Nat.cast_mul
  light_set (marks : ℤ) using marks,Nat.cast_add
  light_set (protect : ℤ) using protect,Nat.cast_add
  light_set (tmp : ℤ) using tmp,Nat.cast_add
  light_set (base : ℤ) using base,Nat.cast_add,Nat.cast_mul
  light_set (table : ℤ) using table,Nat.cast_add,Nat.cast_mul
  light_set (winning : ℤ) using winning,Nat.cast_add,Nat.cast_mul
  light_set (mins : ℤ) using mins,Nat.cast_add
  light_set (gt : ℤ) using gt,Nat.cast_add
  light_set (cnt : ℤ) using cnt,Nat.cast_add,Nat.cast_mul
  light_set (top : ℤ) using top,Nat.cast_add
  change Meets lim P pHost (d+1)
    [n,U,ab,bc,ac,s,cnt,top,fr,gt,N,blocks,base,initGuard,marks,rounds,
      mins,len,protect,winning,cutoff,tmp,table,out] μ hostTime post at hhost
  exact Ends.callTo hhost (fun _ _ h => h) (by light_side) hdepth (by light_time)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open scoped BigOperators


/-- The executable butterfly costs its materialized volume times a linear
factor in its address depth, including the power table and setup. -/
theorem walshButterflyInitTime_le_volume (bits : ℕ) :
    walshButterflyInitTime bits ≤ 191*(bits+1)*2^bits := by
  have hpow : 1 ≤ (2 : ℕ)^bits := Nat.succ_le_of_lt (by positivity)
  have hsmall := Nat.mul_le_mul_left (127*bits+53) hpow
  unfold walshButterflyInitTime walshButterflyLoopTime powTableTime
  calc
    _ = 64*bits*2^bits + (127*bits+53) := by ring
    _ ≤ 64*bits*2^bits + (127*bits+53)*2^bits := by
      simpa using Nat.add_le_add_left hsmall (64*bits*2^bits)
    _ = (191*bits+53)*2^bits := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- A polynomial materialized-volume bound already controls every butterfly
depth, so the time overhead is logarithmic without a separate depth premise. -/
theorem walshEncoderFuel_le_log_volume {ι : Type*} (calls : Finset ι) (bits : ι → ℕ)
    (n C rate : ℝ) (hn : 1 ≤ n) (hC : 1 ≤ C) (hrate : rate ≤ 3)
    (hvol : (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) ≤ C*n^rate) :
    (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤
      191 * ((Real.log C + 3*Real.log n) / Real.log 2 + 1) * (C*n^rate) := by
  have hnpos : 0 < n := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let L := (Real.log C + 3*Real.log n) / Real.log 2 + 1
  have hL : 0 ≤ L := by
    unfold L
    have := Real.log_nonneg hC
    have := Real.log_nonneg hn
    positivity
  calc
    _ ≤ ∑ call ∈ calls, (191*L) * ((2^bits call : ℕ) : ℝ) := by
      apply Finset.sum_le_sum
      intro call hc
      have hsingle : ((2^bits call : ℕ) : ℝ) ≤ C*n^rate :=
        (Finset.single_le_sum (f := fun c => ((2^bits c : ℕ) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) hc).trans hvol
      have hlog := Real.log_le_log (show (0 : ℝ) < ((2^bits call : ℕ) : ℝ) by positivity) hsingle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        Real.log_mul (by linarith : C ≠ 0) (Real.rpow_pos_of_pos hnpos rate).ne',
        Real.log_rpow hnpos] at hlog
      have hb : (bits call : ℝ)+1 ≤ L := by
        unfold L
        apply add_le_add_left
        apply (le_div_iff₀ hlog2).mpr
        nlinarith only [hlog, mul_le_mul_of_nonneg_left hrate (Real.log_nonneg hn)]
      calc
        _ ≤ (191*((bits call : ℝ)+1)) * ((2^bits call : ℕ) : ℝ) := by
          exact_mod_cast walshButterflyInitTime_le_volume (bits call)
        _ ≤ _ := by gcongr
    _ = (191*L) * (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)


/-- Any fixed positive exponent allowance absorbs the executable scheduler's
logarithmic factor, uniformly over call schedules and polynomial rates. -/
theorem walshEncoderFuel_le_power_eventually {ι : Type*} (C δ : ℝ)
    (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℝ in Filter.atTop,
      ∀ (calls : Finset ι) (bits : ι → ℕ) (rate : ℝ), rate ≤ 3 →
        (∑ call ∈ calls, ((2^bits call : ℕ) : ℝ)) ≤ C*n^rate →
        (∑ call ∈ calls, (walshButterflyInitTime (bits call) : ℝ)) ≤ K*n^(rate+δ) := by
  let K := (191 : ℝ) * ((Real.log C + 3) / Real.log 2 + 1) * C
  have hlogC := Real.log_nonneg hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) hδ).eventuallyLE
  filter_upwards [hlog, Filter.eventually_ge_atTop (Real.exp 1)] with n hnlog hn calls bits rate hr hv
  have hnpos : 0 < n := (Real.exp_pos _).trans_le hn
  have h1log := Real.log_le_log (Real.exp_pos 1) hn
  rw [Real.log_exp] at h1log
  have hn1 : 1 ≤ n := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hn
  have hnpow : 0 ≤ n^δ := Real.rpow_nonneg hnpos.le _
  have hlogn : Real.log n ≤ n^δ :=
    (le_abs_self _).trans (by simpa [Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg hnpow] using hnlog)
  have hcoeff : (Real.log C + 3*Real.log n) / Real.log 2 + 1 ≤
      ((Real.log C + 3) / Real.log 2 + 1) * Real.log n := by
    rw [add_mul, div_mul_eq_mul_div, one_mul]
    have hm := mul_le_mul_of_nonneg_left h1log hlogC
    have hh : (Real.log C + 3*Real.log n) / Real.log 2 ≤
        (Real.log C + 3)*Real.log n / Real.log 2 :=
      div_le_div_of_nonneg_right (by nlinarith only [hm]) hlog2.le
    linarith only [hh, h1log]
  calc
    _ ≤ 191*((Real.log C + 3*Real.log n)/Real.log 2+1)*(C*n^rate) :=
      walshEncoderFuel_le_log_volume calls bits n C rate hn1 hC hr hv
    _ ≤ 191*(((Real.log C + 3)/Real.log 2+1)*Real.log n)*(C*n^rate) := by
      gcongr
    _ = K * (n^rate * Real.log n) := by dsimp only [K]; ring
    _ ≤ K * (n^rate*n^δ) := by gcongr
    _ = K*n^(rate+δ) := by rw [Real.rpow_add hnpos]





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A scheduled signed contribution consumes one physical residue. The key
is reduced modulo the trial modulus by the address producer. -/
structure OracleWalshRunTerm where
  address : ℕ
  key : ℤ
  sign : ℤ

def OracleWalshRunTerm.value (μ : ℕ → ℤ) (term : OracleWalshRunTerm) : ℤ :=
  if μ term.address = term.key then term.sign else 0

def oracleWalshRunBody : Stmt :=
  .set 2 (k 0) ;;
  .for 3 (v 1)
    (.set 4 (v 0 +' k 3 *' v 3) ;;
      .set 5 (M (v 4)) ;;
      .ite (M (v 5) =' M (v 4 +' k 1))
        (.set 2 (v 2 +' M (v 4 +' k 2))) .skip) ;;
  .set 0 (v 2)

def oracleWalshRunTime (len : ℕ) : ℕ := 60*len+20


/-- Converting the requested residue minus its signed digit shift to its
canonical representative makes the physical equality test identical to the
Walsh operand's modular indicator. A negative shift serves the AC side. -/
theorem OracleWalshRunTerm.value_eq_character
    {p : ℕ} {μ : ℕ → ℤ} (term : OracleWalshRunTerm) (target shift : ℤ)
    (hresidue : μ term.address % (p : ℤ) = μ term.address)
    (hkey : term.key = (target-shift) % (p : ℤ)) :
    term.value μ =
      term.sign * (if (target : ZMod p) = (μ term.address : ZMod p)+(shift : ZMod p)
        then 1 else 0) := by
  have h : (target : ZMod p) = (μ term.address : ZMod p)+(shift : ZMod p) ↔
      μ term.address = term.key := by
    rw [← sub_eq_iff_eq_add,← Int.cast_sub,ZMod.intCast_eq_intCast_iff',hresidue,hkey,eq_comm]
  simp [OracleWalshRunTerm.value,h]

/-- The cached BC/AC tables have the required canonical representatives. -/
theorem oracleWalshRunTerm_value_cached
    {p addr : ℕ} {raw target shift sign : ℤ} {μ : ℕ → ℤ}
    (hcache : μ addr = raw % (p : ℤ)) :
    (OracleWalshRunTerm.mk addr ((target-shift) % (p : ℤ)) sign).value μ =
      sign * (if (target : ZMod p) = (raw : ZMod p)+(shift : ZMod p) then 1 else 0) := by
  rw [OracleWalshRunTerm.value_eq_character (p := p) _ target shift]
  · simp [hcache,ZMod.intCast_mod]
  · simp [hcache]
  · rfl

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- A scheduled lane refers to a flattened native matrix entry, the decoded
middle residue, the signed digit shift, and the Walsh sign. Lane enumeration
has already omitted padding and uncovered lanes. -/
structure OracleWalshLane where
  offset : ℕ
  target : ℤ
  shift : ℤ
  sign : ℤ

def OracleWalshLane.term (lane : OracleWalshLane) (operand p : ℕ) : OracleWalshRunTerm :=
  ⟨operand+lane.offset, (lane.target-lane.shift) % (p : ℤ), lane.sign⟩

def oracleWalshTermProducerStep (pMod : ℕ) : Stmt :=
  .set 7 (v 0 +' k 4 *' v 6) ;;
  .set 8 (v 1 +' k 3 *' v 6) ;;
  .call pMod [M (v 7 +' k 1) -' M (v 7 +' k 2),v 4,v 5] 9 ;;
  .store (v 8) (v 2 +' M (v 7)) ;;
  .store (v 8 +' k 1) (v 9) ;;
  .store (v 8 +' k 2) (M (v 7 +' k 3))

def oracleWalshTermProducerBody (pMod : ℕ) : Stmt :=
  .for 6 (v 3) (oracleWalshTermProducerStep pMod) ;;
  .set 0 (k 0)

def oracleWalshTermProducerTime (len V : ℕ) : ℕ :=
  len*(43*(Nat.log 2 (V+1)+1)+210)+20

def OracleWalshLanesLoaded (μ : ℕ → ℤ) (base len : ℕ) (lane : ℕ → OracleWalshLane) : Prop :=
  ∀ j < len, μ (base+4*j) = (lane j).offset ∧
    μ (base+4*j+1) = (lane j).target ∧ μ (base+4*j+2) = (lane j).shift ∧
    μ (base+4*j+3) = (lane j).sign

def OracleWalshTermsLoaded (μ : ℕ → ℤ) (base len : ℕ) (term : ℕ → OracleWalshRunTerm) : Prop :=
  ∀ j < len, μ (base+3*j) = (term j).address ∧
    μ (base+3*j+1) = (term j).key ∧ μ (base+3*j+2) = (term j).sign


def oracleWalshProduceRunBody (pProduce pRun : ℕ) : Stmt :=
  .call pProduce [v 0,v 1,v 2,v 3,v 4,v 5] 6 ;;
  .call pRun [v 1,v 3] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Produce a lane from one scheduled packed coordinate. The same construction
serves BC and negated AC, with their respective signed shifts. Padding is
represented by absence, so an emitted lane always has a native weight. -/
def oraclePackedWalshLane {x : OracleInst} {index : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (a freq : Fin layout.outerBits → Bool) : Option OracleWalshLane :=
  match layout.middleDecode h, layout.outerDecode a with
  | some t, some row =>
    some ⟨row.1.val*x.n+t.1.val, t.2.val,
      if right then -((layout.side*row.2.val : ℕ) : ℤ) else (row.2.val : ℤ),
      binaryWalsh a freq⟩
  | _, _ => none


private theorem nativeOffset_lt {n : ℕ} (row : Fin n) {v : ℕ} (hv : v < n) :
    row.val*n+v < n*n := by
  calc
    _ < row.val*n+n := Nat.add_lt_add_left hv _
    _ = (row.val+1)*n := by rw [Nat.add_mul,Nat.one_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ row.isLt


/-- Evaluate one decoded coordinate through the same residue equality that
the RAM producer and run reader execute. Invalid middle and outer addresses
contribute zero before any native address is consulted. -/
theorem oraclePackedWalshLane_value {x : OracleInst} {index base : ℕ} [NeZero x.p]
    (layout : OraclePackedLayout x index) (right : Bool) (h : FoldMiddle layout.middleBits)
    (a freq : Fin layout.outerBits → Bool) {μ cache : ℕ → ℤ}
    (hcache : ∀ k < x.n*x.n,
      cache (base+k) = (if right then -μ (x.ac+k) else μ (x.bc+k)) % (x.p : ℤ)) :
    (match oraclePackedWalshLane layout right h a freq with
      | some lane => (lane.term base x.p).value cache
      | none => 0) =
      binaryWalsh a freq * (if right then layout.right μ h a else layout.left μ h a) := by
  unfold oraclePackedWalshLane
  cases hm : layout.middleDecode h with
  | none =>
    cases right <;>
      simp [OraclePackedLayout.right,OraclePackedLayout.left,
        fullFoldWalshRightOperand,fullFoldWalshLeftOperand,hm]
  | some t =>
    cases ha : layout.outerDecode a with
    | none =>
      cases right <;>
        simp [OraclePackedLayout.right,OraclePackedLayout.left,
          fullFoldWalshRightOperand,fullFoldWalshLeftOperand,ha]
    | some row =>
      dsimp only
      let shift : ℤ := if right then -((layout.side*row.2.val : ℕ) : ℤ) else (row.2.val : ℤ)
      let k := row.1.val*x.n+t.1.val
      have hv : t.1.val < x.n := Finset.mem_range.mp (Finset.mem_filter.mp t.1.property).1
      have hk : k < x.n*x.n := nativeOffset_lt row.1 hv
      have hr := oracleWalshRunTerm_value_cached (target := (t.2.val : ℤ)) (shift := shift)
        (sign := binaryWalsh a freq) (hcache k hk)
      change (OracleWalshRunTerm.mk (base+k) ((↑t.2.val-shift) % ↑x.p)
        (binaryWalsh a freq)).value cache = _
      rw [hr]
      cases right <;>
        simp [OraclePackedLayout.right,OraclePackedLayout.left,fullFoldWalshRightOperand,
          fullFoldWalshLeftOperand,hm,ha,shift,k,oraclePackedLeft,oraclePackedRight,Nat.add_assoc,
          sub_eq_add_neg]



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Pack the sparse BC support for one middle coordinate across all native
endpoint rows. The running write count gives a compact representation even
when different rows have different numbers of live digits. -/
def oracleSparseLeftRowsBody (pRow : ℕ) : Stmt :=
  .set 7 (k 0) ;;
  .for 8 (v 1)
    (.call pRow [v 0 +' v 8 *' v 1 +' v 2,v 3,v 4,v 5 +' v 7,v 8 *' v 6,v 6] 9 ;;
      .set 7 (v 7 +' v 9)) ;;
  .set 0 (v 7)

def oracleSparseLeftRowSeed (μ : ℕ → ℤ) (operand n middle p : ℕ) (target : ℤ) (row : ℕ) : ℕ :=
  ((target-μ (operand+row*n+middle)) % (p : ℤ)).toNat




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Invert the AC digit shift using the cached inverse of the side.
The coordinates are reduced, so the signed product has magnitude below p². -/
def oracleSparseRightSeedBody (pMod : ℕ) : Stmt :=
  .call pMod [v 2 *' (M (v 0) -' v 1),v 3,v 4] 0

def oracleSparseRightSeedTime (p : ℕ) : ℕ :=
  43*(Nat.log 2 (p*p+1)+1)+60


/-- Materialize the packed outer ranks for the negated AC residue.
Arguments are address, target, inverse, modulus, remainder scratch,
destination, packed row offset, and digit side. -/
def oracleSparseRightSupportBody (pSeed pEmit : ℕ) : Stmt :=
  .call pSeed [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pEmit [v 5,v 6,v 8,v 3,v 7] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Pack the sparse AC support for one middle coordinate across all native
endpoint rows. The running write count gives a compact representation even
when different rows have different numbers of live digits. -/
def oracleSparseRightRowsBody (pRow : ℕ) : Stmt :=
  .set 9 (k 0) ;;
  .for 10 (v 1)
    (.call pRow [v 0 +' v 10 *' v 1 +' v 2,v 3,v 4,v 5,v 6,v 7 +' v 9,v 10 *' v 8,v 8] 11 ;;
      .set 9 (v 9 +' v 11)) ;;
  .set 0 (v 9)

def oracleSparseRightRowSeed (μ : ℕ → ℤ) (operand n middle p : ℕ) (target inverse : ℤ) (row : ℕ) : ℕ :=
  ((inverse*(μ (operand+row*n+middle)-target)) % (p : ℤ)).toNat





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- The compact support array already proves that the operand value is one
at each stored rank. Sum the Walsh signs by indexed reads. -/
def oracleWalshRankRunBody : Stmt :=
  .set 3 (k 0) ;;
  .for 4 (v 2)
    (.set 5 (M (v 0 +' v 4)) ;;
      .set 3 (v 3 +' M (v 1 +' v 5))) ;;
  .set 0 (v 3)

def oracleWalshRankRunTime (len : ℕ) : ℕ := 38*len+20



/-- The prefix counts of live rows are exactly the consecutive compact
array addresses, even when zero-size rows intervene. -/
theorem oracleCompactLiveRow {size : ℕ → ℕ} (hone : ∀ i, size i ≤ 1) (rows j : ℕ) :
    j < ∑ i ∈ Finset.range rows, size i ↔
      ∃ row < rows, size row = 1 ∧ j = ∑ i ∈ Finset.range row, size i := by
  induction rows with
  | zero => simp
  | succ rows ih =>
    rw [Finset.sum_range_succ]
    constructor
    · intro hj
      by_cases h : j < ∑ i ∈ Finset.range rows, size i
      · obtain ⟨r,hr,hs,he⟩ := ih.mp h
        exact ⟨r,by omega,hs,he⟩
      · have hs := hone rows
        exact ⟨rows,by omega,by omega,by omega⟩
    · rintro ⟨r,hr,hs,he⟩
      by_cases h : r < rows
      · have hk := ih.mpr ⟨r,h,hs,he⟩
        omega
      · have hr' : r=rows := by omega
        subst r
        omega

private theorem oracleCompactPrefix_injective {size : ℕ → ℕ} {i j : ℕ}
    (hi : size i = 1) (hj : size j = 1)
    (eq : (∑ r ∈ Finset.range i, size r) = ∑ r ∈ Finset.range j, size r) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : ∑ r ∈ Finset.range (i+1), size r ≤ ∑ r ∈ Finset.range j, size r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_range_succ] at hle
    omega
  · exact h
  · have hle : ∑ r ∈ Finset.range (j+1), size r ≤ ∑ r ∈ Finset.range i, size r :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_range_succ] at hle
    omega

/-- The generator's prefix address map has no holes and no repeated live row.
This reindexing applies to BC and AC because each emits at most one rank per
row when the modulus is at least the digit side. -/
noncomputable def oracleCompactLiveEquiv (size : ℕ → ℕ) (rows : ℕ) (hone : ∀ i, size i ≤ 1) :
    {row : Fin rows // size row.val = 1} ≃ Fin (∑ i ∈ Finset.range rows, size i) :=
  Equiv.ofBijective
    (fun row => ⟨∑ i ∈ Finset.range row.val.val, size i,
      (oracleCompactLiveRow hone rows _).2 ⟨row.val.val,row.val.isLt,row.property,rfl⟩⟩)
    ⟨fun a b h => Subtype.ext (Fin.ext (oracleCompactPrefix_injective
      a.property b.property (congrArg Fin.val h))),
      fun j => by
        obtain ⟨r,hr,hs,he⟩ := (oracleCompactLiveRow hone rows j.val).1 j.isLt
        exact ⟨⟨⟨r,hr⟩,hs⟩,Fin.ext he.symm⟩⟩




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Set the selected cells of an initialized indicator array. The source
rank list is disjoint from the destination, so it may be streamed. -/
def walshSupportScatterBody : Stmt :=
  .for 3 (v 1) (.store (v 2 +' M (v 0 +' v 3)) (k 1)) ;;
  .set 0 (k 0)

def walshSupportScatterTime (len : ℕ) : ℕ := 27*len+20

theorem walshSupportScatter_meets
    {lim : Limits} {P : Program} {d entry support len dst capacity : ℕ} {μ : ℕ → ℤ}
    (rank : ℕ → ℕ) (he : P[entry]? = some walshSupportScatterBody)
    (hspace : (lim.space : ℤ) ≤ lim.word) (hword : (1 : ℤ) ≤ lim.word)
    (hSrc : support+len ≤ lim.space) (hDst : dst+capacity ≤ lim.space)
    (hSep : Apart support len dst capacity)
    (hread : ∀ j < len, rank j < capacity ∧ μ (support+j) = (rank j : ℤ))
    (hzero : ∀ i < capacity, μ (dst+i) = 0) :
    Meets lim P entry d [support,len,dst] μ (walshSupportScatterTime len) (fun _ mem =>
      (∀ i < capacity, mem (dst+i) = if ∃ j < len, rank j = i then 1 else 0) ∧
      SameOutside μ mem dst capacity) := by
  classical
  apply Meets.of_body he
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ i < capacity, mem (dst+i) = if ∃ k < j, rank k = i then 1 else 0) ∧
    SameOutside μ mem dst capacity
  have hLen : (len : ℤ) ≤ lim.word := by omega
  unfold walshSupportScatterBody walshSupportScatterTime
  refine Ends.next (27*len+10) (Ends.forScratch [] Inv len 17
    ⟨by simpa using hzero,SameOn.refl⟩ ?_ ?_ (by intros; light_side)
    (by simp) (by simp) hLen ?_) ?_
  · intro j loc mem hj hInv
    obtain ⟨hWritten,hKeep⟩ := hInv
    obtain ⟨hr,hRead⟩ := hread j hj
    have hVal : mem ((support : ℤ)+(j : ℤ)).toNat = (rank j : ℤ) := by
      rw [show ((support : ℤ)+(j : ℤ)).toNat = support+j by omega]
      rw [hKeep _ (by unfold Outside Apart at *; omega),hRead]
    have hValNat : mem (support+j) = (rank j : ℤ) := by
      rw [show support+j = ((support : ℤ)+(j : ℤ)).toNat by omega,hVal]
    light_store (dst+rank j) (1 : ℤ) using Nat.cast_add,hVal,hValNat
    refine ⟨?_,?_⟩
    · intro i hi
      dsimp only
      by_cases h : rank j=i
      · rw [h,Function.update_self]
        rw [if_pos (show ∃ k < j+1, rank k=i from ⟨j,by omega,h⟩)]
      · rw [Function.update_of_ne (by omega),hWritten _ hi]
        have eq : (∃ k < j+1, rank k=i) ↔ ∃ k < j, rank k=i := by
          constructor
          · rintro ⟨k,hk,he⟩
            have hk' : k < j := by
              by_contra hn
              have heq : k=j := by omega
              exact h (heq ▸ he)
            exact ⟨k,hk',he⟩
          · rintro ⟨k,hk,he⟩
            exact ⟨k,by omega,he⟩
        simp only [eq]
    · exact hKeep.write (by unfold Outside; omega) _
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp only [Expr.cost]
    omega
  · light_time

/-- Initialize a dense Walsh vector from compact support ranks and transform
it in place. Powers are initialized by the verified transform entry. -/
def walshEncodeSupportBody (pFill pScatter pTransform : ℕ) : Stmt :=
  .call pFill [v 2,v 5,k 0] 6 ;;
  .call pScatter [v 0,v 1,v 2] 6 ;;
  .call pTransform [v 2,v 3,v 4] 0

def walshEncodeSupportTime (len bits : ℕ) : ℕ :=
  fillTime (2^bits)+walshSupportScatterTime len+walshButterflyInitTime bits+35



/-- From an authentic BC cache column, produce every frequency of one
packed Walsh source. The live support length is passed directly between
the two procedures. -/
def walshLeftEncoderBody (pRows pEncode : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6] 11 ;;
  .call pEncode [v 5,v 11,v 7,v 8,v 9,v 10] 0

def walshLeftEncoderTime (n bits : ℕ) : ℕ :=
  160*n+25+walshEncodeSupportTime n bits+30


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute the authentic AC support and transform its dense indicator in place. -/
def oracleWalshRightEncodeBody (pRows pEncode : ℕ) : Stmt :=
  .call pRows [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 13 ;;
  .call pEncode [v 7,v 13,v 9,v 10,v 11,v 12] 0

def oracleWalshRightEncodeTime (n p bits : ℕ) : ℕ :=
  n*(oracleSparseRightSeedTime p+170)+25+walshEncodeSupportTime n bits+70


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Each job record contains the native middle vertex and target residue.
The output arenas are consecutive. Support and powers scratch are reused. -/
def walshRightBatchBody (pEncode : ℕ) : Stmt :=
  .for 9 (v 8)
    (.set 10 (v 3 +' k 2 *' v 9) ;;
      .call pEncode [v 0,v 1,M (v 10),M (v 10 +' k 1),v 14,v 2,v 15,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11] 13) ;;
  .set 0 (k 0)

def walshRightBatchTime (jobs n p bits : ℕ) : ℕ :=
  jobs*(oracleWalshRightEncodeTime n p bits+70)+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open scoped BigOperators

/-- One side of the concrete native schedule visits every vertex/residue
pair once, using the block that contains the vertex. -/
abbrev OracleWalshNativeJob (x : OracleInst) := Fin x.n × ZMod x.p

def oracleWalshNativeIndex (x : OracleInst) (v : Fin x.n) : ℕ :=
  (v.val/x.s)*(x.n*x.n)

theorem oracleWalshNativeBlock {x : OracleInst} (hs : 0 < x.s) (v : Fin x.n) :
    v.val ∈ FullFoldWalshRequest.blockIndices x (oracleWalshNativeIndex x v) := by
  have h := blockMajorWitnessIndex x.n x.s 0 v.val hs (by
    exact Nat.mul_pos (Nat.zero_lt_of_lt v.isLt) (Nat.zero_lt_of_lt v.isLt)) v.isLt
  dsimp only at h
  unfold FullFoldWalshRequest.blockIndices
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_range.mpr v.isLt, by
    simpa only [oracleWalshNativeIndex, Nat.zero_add] using h.2.2⟩


/-- Summed padded transform volumes for one side of the native schedule. -/
def oracleWalshNativeVolume (x : OracleInst) [NeZero x.p] (maxModulus : ℕ)
    (hm : 0 < maxModulus) (hp : x.p ≤ maxModulus) : ℕ :=
  ∑ job : OracleWalshNativeJob x,
    2^(oraclePackedLayout x (oracleWalshNativeIndex x job.1) maxModulus hm hp).outerBits






open APSP.PriceCertificate in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The native schedule's coarse volume exponent 2.1 fits the high encoder
entry of the saved ledger at every prime phase. -/
theorem savedHighEncoder_volumeExponent {phase : ℝ}
    (h0 : 0 ≤ phase) :
    (9/4 : ℝ) ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩ := by
  let c : ℚ := 10107/1000
  let v : ℚ := 8024864471460624/10^17
  have hg := PriceTreeReplay.primeGain_sound c v (by norm_num [c]) (by norm_num [v]) (by norm_num [v])
  have hgain : PriceTreeReplay.realPrimeGain c v ≤ 1 := by
    apply hg.2.trans
    norm_cast
    decide +kernel
  have hlog : Real.log (9107/1000 : ℝ) ≤ Real.log (10107/1000 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have hlog0 : 0 ≤ Real.log (9107/1000 : ℝ) := Real.log_nonneg (by norm_num)
  have hdiff : 0 ≤ (10107/1000 : ℝ)*Real.log (10107/1000) -
      (9107/1000 : ℝ)*Real.log (9107/1000) := by
    linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 10107/1000), hlog0]
  have hdiv : 0 ≤ ((10107/1000 : ℝ)*Real.log (10107/1000) -
      (9107/1000 : ℝ)*Real.log (9107/1000))/(2*Real.log 2) :=
    div_nonneg hdiff (by positivity)
  have hband : (9107/1000 : ℝ) ≤ savedFullFoldBandRate := by
    unfold savedFullFoldBandRate
    linarith
  have hmult := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤
      savedFullFoldBandRate-PriceTreeReplay.realPrimeGain c v by linarith)
    (show 0 ≤ fullFoldWitnessBlockExponent+phase by
      unfold fullFoldWitnessBlockExponent; positivity)
  norm_num [savedFullFoldPhaseSavings, fullFoldWitnessBlockExponent, c, v] at hmult ⊢
  linarith only [hmult, h0]




/-- The actual left adapter's BC scan, zero fill and support scatter are
bounded by a constant times the padded outer row width. -/
theorem oracleWalshLeftEncoderTime_split {n bits : ℕ} (hn : n ≤ 2^bits) :
    walshLeftEncoderTime n bits ≤ walshButterflyInitTime bits+316*2^bits := by
  have h1 : 1 ≤ (2 : ℕ)^bits := Nat.succ_le_of_lt (by positivity)
  have hdata := Nat.mul_le_mul_left 187 hn
  have hfixed := Nat.mul_le_mul_left 116 h1
  unfold walshLeftEncoderTime walshEncodeSupportTime walshSupportScatterTime fillTime
  omega



open APSP.PriceCertificate in
/-- The high-encoder charge depends only on the materialized native row
width and its volume, so it applies to any admissible packed side. -/
theorem oracleWalshNativeLeftBatchFuel_of_volume (C : ℝ) (hC : 1 ≤ C) :
    ∃ K N : ℝ, 0 ≤ K ∧ ∀ (n p bits : ℕ) (phase : ℝ),
      1 ≤ n → 0 < p → N ≤ n → 0 ≤ phase → n ≤ 2^bits →
      ((n*p*2^bits : ℕ) : ℝ) ≤ C*(n : ℝ)^(21/10 : ℝ) →
      ((n*p*(walshLeftEncoderTime n bits+70)+20 : ℕ) : ℝ) ≤
        K*(n : ℝ)^(3-(savedFullFoldPhaseSavings phase).get
          ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds) := by
  obtain ⟨L, hL, hE⟩ := walshEncoderFuel_le_power_eventually (ι := ℕ) C (1/100)
    hC (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hE
  refine ⟨L+406*C, N, by linarith, ?_⟩
  intro n p bits phase hn hp hnx hphase houter hvol
  let jobs := n*p
  have hvol' : (∑ j ∈ Finset.range jobs, ((2^(fun _ : ℕ => bits) j : ℕ) : ℝ)) ≤
      C*(n : ℝ)^(21/10 : ℝ) := by
    simpa [jobs, Nat.cast_mul] using hvol
  have hcompute := hN (n : ℝ) hnx (Finset.range jobs) (fun _ => bits) (21/10)
    (by norm_num) hvol'
  have hcompute' : ((jobs*walshButterflyInitTime bits : ℕ) : ℝ) ≤ L*(n : ℝ)^(211/100 : ℝ) := by
    norm_num at hcompute ⊢
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul] using hcompute
  have hpos : 0 < jobs := Nat.mul_pos (by omega) hp
  have hconst : 20 ≤ 20*(jobs*2^bits) := by
    simpa using Nat.mul_le_mul_left 20 (Nat.succ_le_of_lt (Nat.mul_pos hpos (by positivity)))
  have hstep := oracleWalshLeftEncoderTime_split houter
  have htotal : jobs*(walshLeftEncoderTime n bits+70)+20 ≤
      jobs*walshButterflyInitTime bits+406*(jobs*2^bits) := by
    calc
      _ ≤ jobs*(walshButterflyInitTime bits+316*2^bits+70)+20 := by gcongr
      _ = jobs*walshButterflyInitTime bits+316*(jobs*2^bits)+70*jobs+20 := by ring
      _ ≤ jobs*walshButterflyInitTime bits+316*(jobs*2^bits)+70*(jobs*2^bits)+20*(jobs*2^bits) := by
        have hjob : jobs ≤ jobs*2^bits := Nat.le_mul_of_pos_right _ (by positivity)
        gcongr
      _ = _ := by ring
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hr := savedHighEncoder_volumeExponent hphase
  have hallow : (211/100 : ℝ) ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨7, by simp [savedFullFoldPhaseSavings]⟩-
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds := by
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hr ⊢
    linarith only [hr]
  have hvolR : ((jobs*2^bits : ℕ) : ℝ) ≤ C*(n : ℝ)^(211/100 : ℝ) :=
    hvol.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by norm_num)) (by linarith))
  calc
    _ ≤ ((jobs*walshButterflyInitTime bits : ℕ) : ℝ)+406*((jobs*2^bits : ℕ) : ℝ) := by
      exact_mod_cast htotal
    _ ≤ (L+406*C)*(n : ℝ)^(211/100 : ℝ) := by
      rw [show (L+406*C)*(n : ℝ)^(211/100 : ℝ) =
        L*(n : ℝ)^(211/100 : ℝ)+406*(C*(n : ℝ)^(211/100 : ℝ)) by ring]
      exact add_le_add hcompute' (mul_le_mul_of_nonneg_left hvolR (by norm_num))
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hallow) (by linarith)





/-- The right seed uses a signed product below p². The packed outer width
bounds its binary division depth whenever p fits in the packed square. -/
theorem oracleWalshRightSeedTime_le_outerBits {p bits : ℕ}
    (hp : p ≤ 2^(2*bits)) :
    oracleSparseRightSeedTime p ≤ 172*bits+146 := by
  have h1 : 1 ≤ (2 : ℕ)^(4*bits) := Nat.succ_le_of_lt (by positivity)
  have hpp : p*p ≤ (2 : ℕ)^(4*bits) := by
    calc
      _ ≤ 2^(2*bits)*2^(2*bits) := Nat.mul_le_mul hp hp
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hsum : p*p+1 ≤ (2 : ℕ)^(4*bits+1) := by rw [pow_succ]; omega
  have hlog := Nat.log_mono_right (b := 2) hsum
  rw [Nat.log_pow (by decide)] at hlog
  unfold oracleSparseRightSeedTime
  omega

/-- The full right batch charge is bounded by four times the corresponding
left charge, including the logarithmic modular seed computation. -/
theorem oracleWalshRightBatchTime_le_left {jobs n p bits : ℕ}
    (hn : n ≤ 2^bits) (hp : p ≤ 2^(2*bits)) :
    walshRightBatchTime jobs n p bits ≤
      4*(jobs*(walshLeftEncoderTime n bits+70)+20) := by
  have hb : 64*(bits*2^bits) ≤ walshButterflyInitTime bits := by
    unfold walshButterflyInitTime walshButterflyLoopTime
    have he : bits*(64*2^bits+110) = 64*(bits*2^bits)+110*bits := by ring
    rw [he]
    omega
  have hseed := oracleWalshRightSeedTime_le_outerBits hp
  have hrate : n*(oracleSparseRightSeedTime p+170) ≤
      3*walshButterflyInitTime bits + 320*n := by
    have hn' := Nat.mul_le_mul_left bits hn
    have hcalc : n*(172*bits+316) = 172*(bits*n)+316*n := by ring
    refine (Nat.mul_le_mul_left n (show oracleSparseRightSeedTime p+170 ≤ 172*bits+316 by omega)).trans ?_
    rw [hcalc]
    omega
  have hprep : walshButterflyInitTime bits ≤ walshEncodeSupportTime n bits := by
    unfold walshEncodeSupportTime
    omega
  have hcall : oracleWalshRightEncodeTime n p bits ≤ 4*walshLeftEncoderTime n bits := by
    unfold oracleWalshRightEncodeTime walshLeftEncoderTime
    omega
  unfold walshRightBatchTime
  calc
    _ ≤ jobs*(4*(walshLeftEncoderTime n bits+70))+20 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ ≤ _ := by rw [Nat.mul_left_comm jobs 4, Nat.mul_add]; omega




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Read an ordered list of requested coefficients from one transformed table.
Repeated requests are allowed, and padding frequencies need no special case. -/
def walshGatherBody : Stmt :=
  .for 4 (v 1) (.store (v 3 +' v 4) (M (v 2 +' M (v 0 +' v 4)))) ;;
  .set 0 (v 1)

def walshGatherTime (count : ℕ) : ℕ := 40*count+20



/-- The transform of a word-bounded input stays within its padded volume times
the input bound, so the indexed reader can copy signed coefficients verbatim. -/
theorem walshCoefficient_abs_le {bits : ℕ} (input : (Fin bits → Bool) → ℤ)
    (frequency : Fin bits → Bool) {B : ℕ} (hinput : ∀ a, |input a| ≤ (B : ℤ)) :
    |∑ a, binaryWalsh a frequency * input a| ≤ ((2^bits*B : ℕ) : ℤ) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin bits → Bool, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro a _
      have hsign : |(binaryWalsh a frequency : ℤ)| = 1 := by
        unfold binaryWalsh
        rw [Finset.abs_prod]
        apply Finset.prod_eq_one
        intro i _
        split <;> simp
      simpa only [abs_mul, hsign, one_mul] using hinput a
    _ = _ := by simp




/-- The requested coefficient in the row-major output of either encoder batch. -/
def walshBatchCoefficientRank {bits : ℕ} (row : ℕ) (f : Fin bits → Bool) : ℕ :=
  row*2^bits + (walshWordIndex bits f).val



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Emit the unpadded middle-coordinate schedule. Vertices are outermost,
and residues for each vertex are in increasing order. -/
def walshMiddleDescriptorsBody : Stmt :=
  .for 4 (v 2) (.for 5 (v 3)
    (.set 6 (v 0 +' k 2 *' (v 4 *' v 3 +' v 5)) ;;
      .store (v 6) (v 1 +' v 4) ;;
      .store (v 6 +' k 1) (v 5))) ;;
  .set 0 (v 2 *' v 3)

def walshMiddleDescriptorsTime (vertices p : ℕ) : ℕ :=
  vertices*(55*p+20)+20


def walshMiddleBlockStart (x : OracleInst) (index : ℕ) : ℕ :=
  index/(x.n*x.n)*x.s

def walshMiddleBlockVertices (x : OracleInst) (index : ℕ) : ℕ :=
  min x.s (x.n-walshMiddleBlockStart x index)




/-- A live block supplies its ordinal, matrix dimension, block width, and
prime. Compute the start and truncate the final block before emitting rows. -/
def walshMiddleNativeBlockBody (pDesc : ℕ) : Stmt :=
  .set 5 (v 1 *' v 3) ;;
  .set 6 (v 2 -' v 5) ;;
  .ite (v 6 <' v 3) (.call pDesc [v 0,v 5,v 6,v 4] 0)
    (.call pDesc [v 0,v 5,v 3,v 4] 0)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Block-independent dimensions and the fit proofs needed for every block. -/
structure OracleWalshUniformLayout (x : OracleInst) where
  side : ℕ
  middleBits : ℕ
  outerBits : ℕ
  sidePos : 0 < side
  squareFits : x.p ≤ side*side
  middleFits : ∀ index : ℕ,
    min x.s (x.n-(index/(x.n*x.n))*x.s)*x.p ≤ 2^middleBits*2^middleBits
  outerFits : x.n*side ≤ 2^outerBits

def OracleWalshUniformLayout.atBlock {x : OracleInst} (shape : OracleWalshUniformLayout x)
    (index : ℕ) : OraclePackedLayout x index :=
  ⟨shape.side, shape.middleBits, shape.outerBits, shape.sidePos, shape.squareFits,
    shape.middleFits index, shape.outerFits⟩


/-- Rank under the vertex-major descriptor schedule. -/
def oracleWalshNativeRow {x : OracleInst} (job : OracleWalshNativeJob x) : ℕ :=
  job.1.val*x.p+job.2.val




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2


def oracleUnitSide (p : ℕ) : ℕ := 2^Nat.clog 4 p

private theorem oracleSideRound_lt {base n : ℕ} (hb : 1 < base) (hn : 0 < n) :
    base^Nat.clog base n < base*n := by
  by_cases h : 1 < n
  · have hp : 0 < Nat.clog base n :=
      (Nat.lt_clog_iff_pow_lt hb).2 (by simpa using h)
    have hpred := Nat.pow_pred_clog_lt_self hb h
    have he : Nat.clog base n = Nat.clog base n-1+1 := by omega
    calc
      _ = base^(Nat.clog base n-1)*base :=
        (congrArg (fun k : ℕ => base^k) he).trans (pow_succ base _)
      _ < _ := by
        rw [Nat.mul_comm base n]
        exact Nat.mul_lt_mul_of_pos_right (by simpa only [Nat.pred_eq_sub_one] using hpred) (by omega)
  · have he : n=1 := by omega
    simpa [he] using hb

theorem oracleUnitSide_bounds {p : ℕ} (hp : 0 < p) :
    0 < oracleUnitSide p ∧ oracleUnitSide p ≤ p ∧
    p ≤ oracleUnitSide p*oracleUnitSide p ∧ oracleUnitSide p*oracleUnitSide p < 4*p := by
  let k := Nat.clog 4 p
  let side := 2^k
  have hsq : side*side = 4^k := by simp [side,← mul_pow]
  have hlo : p ≤ side*side := hsq ▸ Nat.le_pow_clog (by decide : 1 < 4) p
  have hhi : side*side < 4*p := hsq ▸ oracleSideRound_lt (by decide : 1 < 4) hp
  have hs : side ≤ p := by
    by_cases h : k < 2
    · have hk : k=0 ∨ k=1 := by omega
      rcases hk with hk | hk
      · simpa [side,hk] using (show 1 ≤ p by omega)
      · have hh : 1 < p := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).1
          (show 0 < Nat.clog 4 p by omega)
        simpa [side,hk] using (show 2 ≤ p by omega)
    · have hk : 4 ≤ side := by
        exact Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) (by omega : 2 ≤ k)
      by_contra hs
      have hm := Nat.mul_le_mul_right side hk
      omega
  exact ⟨by dsimp [oracleUnitSide]; positivity,hs,hlo,hhi⟩


/-- The shape is shared by all blocks of a single trial. Its side is a unit
for odd moduli and never exceeds the actual trial modulus. -/
def oracleUnitPackedLayout (x : OracleInst) (index : ℕ) (hp : 0 < x.p) :
    OraclePackedLayout x index where
  side := oracleUnitSide x.p
  middleBits := Nat.clog 4 (x.s*x.p)
  outerBits := Nat.clog 2 (x.n*oracleUnitSide x.p)
  sidePos := (oracleUnitSide_bounds hp).1
  squareFits := (oracleUnitSide_bounds hp).2.2.1
  middleFits := by
    have hh := Nat.le_pow_clog (by decide : 1 < (4 : ℕ)) (x.s*x.p)
    rw [show 4^Nat.clog 4 (x.s*x.p) =
      2^Nat.clog 4 (x.s*x.p)*2^Nat.clog 4 (x.s*x.p) from mul_pow (2 : ℕ) 2 _] at hh
    exact (Nat.mul_le_mul_right _ (min_le_left _ _)).trans hh
  outerFits := Nat.le_pow_clog (by decide) _

theorem oracleUnitPackedLayout_volume {x : OracleInst} {index : ℕ} (hn : 0 < x.n)
    (hs : 0 < x.s) (hp : 0 < x.p) :
    let layout := oracleUnitPackedLayout x index hp
    2^layout.outerBits < 2*x.n*layout.side ∧
      2^layout.middleBits*2^layout.middleBits < 4*x.s*x.p := by
  dsimp only [oracleUnitPackedLayout]
  constructor
  · simpa [Nat.mul_assoc] using oracleSideRound_lt (by decide : 1 < 2)
      (Nat.mul_pos hn (oracleUnitSide_bounds hp).1)
  · rw [← mul_pow]
    simpa [Nat.mul_assoc] using oracleSideRound_lt (by decide : 1 < 4) (Nat.mul_pos hs hp)

def oracleOddHalf (p v : ℕ) : ℕ := (v+(v%2)*p)/2


/-- Divide a reduced residue by two modulo an odd modulus, using the same
verified remainder and exact quotient blocks as the folded oracle. -/
def oracleOddHalfBody (pMod pQuot : ℕ) : Stmt :=
  .call pMod [v 0,k 2,v 2] 5 ;;
  .call pQuot [v 0 +' v 5 *' v 1,k 2,v 3,v 4] 0

def oracleOddHalfTime (p bits : ℕ) : ℕ :=
  43*(Nat.log 2 (p+1)+1)+exactQuotientTime bits+90


def oraclePowTwoInvValue (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => oracleOddHalf p (oraclePowTwoInvValue p j)


/-- Iterate modular halving to obtain the inverse of (2^j). Only the
remainder scratch may change. -/
def oraclePowTwoInverseBody (pHalf : ℕ) : Stmt :=
  .set 5 (k 1) ;;
  .for 6 (v 1) (.call pHalf [v 5,v 0,v 2,v 3,v 4] 5) ;;
  .set 0 (v 5)

def oraclePowTwoInverseTime (p exponent bits : ℕ) : ℕ :=
  exponent*(oracleOddHalfTime p bits+30)+25



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Every block of one trial shares the same power-of-two digit width. -/
def oracleWalshUnitUniformLayout (x : OracleInst) (hp : 0 < x.p) : OracleWalshUniformLayout x :=
  let base := oracleUnitPackedLayout x 0 hp
  ⟨base.side, base.middleBits, base.outerBits, base.sidePos, base.squareFits,
    fun index => (oracleUnitPackedLayout x index hp).middleFits, base.outerFits⟩

@[simp] theorem oracleWalshUnitUniformLayout_atBlock (x : OracleInst) (hp : 0 < x.p) (index : ℕ) :
    (oracleWalshUnitUniformLayout x hp).atBlock index = oracleUnitPackedLayout x index hp := rfl

/-- The abstract value implemented by one row of the native encoder batch. -/
def oracleWalshUnitNativeCoefficient {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) (hp : 0 < x.p)
    (μ : ℕ → ℤ) (right : Bool) (job : OracleWalshNativeJob x)
    (f : Fin (oracleUnitPackedLayout x 0 hp).outerBits → Bool) : ℤ :=
  let index := oracleWalshNativeIndex x job.1
  let layout := oracleUnitPackedLayout x index hp
  let t : FullFoldWalshRequest.blockIndices x index × ZMod x.p :=
    (⟨job.1.val, oracleWalshNativeBlock hs job.1⟩, job.2)
  ∑ a, binaryWalsh a f * (if right then layout.right μ (layout.middleEmbed t) a
     else layout.left μ (layout.middleEmbed t) a)

/-- The native table order is vertex, residue, then natural Walsh frequency. -/
def oracleWalshFlatIndex (x : OracleInst) [NeZero x.p] (bits : ℕ) :
    (OracleWalshNativeJob x × (Fin bits → Bool)) ≃ Fin (x.n*x.p*2^bits) :=
  ((Equiv.prodCongr (Equiv.refl (Fin x.n)) (ZMod.finEquiv x.p).toEquiv.symm).trans
    finProdFinEquiv).prodCongr (walshWordIndex bits) |>.trans finProdFinEquiv


/-- The value function for an all-block executable encoder controller. -/
def oracleWalshUnitFlatTable {x : OracleInst} [NeZero x.p] (hs : 0 < x.s) (hp : 0 < x.p)
    (source : ℕ → ℤ) (right : Bool) (k : ℕ) : ℤ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  if hk : k < x.n*x.p*2^bits then
    let row := (oracleWalshFlatIndex x bits).symm ⟨k,hk⟩
    oracleWalshUnitNativeCoefficient hs hp source right row.1 row.2
  else 0







end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- A vertex equal to `n` denotes a padded middle coordinate. The native
table stores live coefficients in vertex, residue, and frequency order. -/
def walshNativeLookupBody : Stmt :=
  .ite (v 4 <' v 1)
    (.set 0 (M (v 0 +' ((v 4 *' v 2 +' v 5) *' v 3 +' v 6))))
    (.set 0 (k 0))

def walshNativeLookupTime : ℕ := 40




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Convert a rank in a packed block to the native lookup descriptor.
The sentinel vertex n is used for padded ranks. -/
def walshNativeDescriptor (n start vertices p rank freq : ℕ) : ℕ × ℕ × ℕ :=
  if rank < vertices*p then (start+rank/p, rank%p, freq) else (n, 0, freq)



/-- Descriptor generation for a concrete band read uses the actual
middle and frequency ranks after the two locator maps. -/
def walshBandNativeDescriptor {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool)
    (Γ : Matrix (Fin layout.middleBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (Ξ : Matrix (Fin layout.outerBits) (Fin (layout.middleBits+layout.outerBits)) (ZMod 2))
    (normal : Fin (layout.middleBits+layout.outerBits) → Fin 4)
    (opposite : Fin (layout.middleBits+layout.outerBits) → Fin 3) : ℕ × ℕ × ℕ :=
  let h := (walshRawAddress Γ normal 3, walshRawAddress Γ opposite 2)
  let f := walshRawAddress Ξ opposite 1
  walshNativeDescriptor x.n (walshMiddleBlockStart x index) (walshMiddleBlockVertices x index) x.p
    (walshMiddleLayout layout.middleBits (if right then h.swap else h)).val
    (walshWordIndex layout.outerBits f).val



/-- Decode a packed middle rank and feed the existing native lookup ABI.
The padding branch returns zero before visiting either division routine. -/
def walshRankedNativeLookupBody (pMod pQuot pLookup : ℕ) : Stmt :=
  .ite (v 6 <' v 5 *' v 2)
    (.call pMod [v 6,v 2,v 8] 11 ;;
      .call pQuot [v 6 -' v 11,v 2,v 9,v 10] 12 ;;
      .call pLookup [v 0,v 1,v 2,v 3,v 4 +' v 12,v 11,v 7] 0)
    (.set 0 (k 0))




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Filter

/-- The number of locators in one full private-letter band. -/
def selectorPrivateBandWidth (sites privateCount : ℕ) : ℕ :=
  sites.choose privateCount * 4^(sites-privateCount)

noncomputable def selectorPrivateBandEntropy (sites privateCount : ℕ) : ℝ :=
  selectionEntropy sites privateCount + ((sites-privateCount : ℕ) : ℝ)*Real.log 4

theorem selectorPrivateBandWidth_log_lower {L M : ℕ} (hM : M ≤ L) :
    selectorPrivateBandEntropy L M-Real.log ((L : ℝ)+1) ≤
      Real.log (selectorPrivateBandWidth L M : ℝ) := by
  have hp : (0 : ℝ) < L.choose M := by exact_mod_cast Nat.choose_pos hM
  unfold selectorPrivateBandWidth selectorPrivateBandEntropy
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul hp.ne' (by positivity),Real.log_pow]
  have h := (log_choose_entropy_bounds L M hM).1
  change selectionEntropy L M-Real.log ((L : ℝ)+1) ≤ _ at h
  linarith

/-- The single global cap costs one weighted binomial tail. Relative to
a pair of full bands, the only finite counting loss is the explicit
polynomial factor. Local caps can only reduce this number of bases. -/
theorem selectorDescendantInventory_le {L M p : ℕ} (hM : M ≤ L) (hp : 5*p ≤ 2*L+1) :
    let S := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
    let B := (selectorPrivateBandWidth L M : ℝ)
    (S : ℝ) ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*
      Real.exp (selectorPrivateBandEntropy (2*L) p-2*selectorPrivateBandEntropy L M) := by
  intro S B
  have hS : 0 < S := by
    have hpNat : p ≤ 2*L := by omega
    have h := alignedGlobalMaskBlocks_ge_cutoff (I := Fin (2*L)) p
    simp only [Fintype.card_fin] at h
    exact (Nat.mul_pos (Nat.choose_pos hpNat) (by positivity)).trans_le h
  have hB : 0 < B := by
    unfold B selectorPrivateBandWidth
    have hchoose : 0 < L.choose M := Nat.choose_pos hM
    positivity
  have hLogS := (alignedGlobalMaskBlocks_log_bounds (I := Fin (2*L)) p
    (by simpa only [Fintype.card_fin] using hp)).2
  simp only [Fintype.card_fin] at hLogS
  change Real.log (S : ℝ) ≤ selectorPrivateBandEntropy (2*L) p + Real.log ((p : ℝ)+1) at hLogS
  have hBLower := selectorPrivateBandWidth_log_lower hM
  change selectorPrivateBandEntropy L M-Real.log ((L : ℝ)+1) ≤ Real.log B at hBLower
  apply (Real.log_le_log_iff (by positivity : 0 < (S : ℝ)) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_exp]
  norm_num only [Nat.cast_ofNat]
  linarith

private theorem selectorSelectionEntropy_to_binomial {n k : ℕ} (hk : k ≤ n) :
    selectionEntropy n k = binomialEntropy n k*Real.log 2 := by
  rw [binomialEntropy_mul_log,div_mul_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  simp [selectionEntropy,Nat.cast_sub hk]

private theorem selectorBinomialEntropy_scale (s n k : ℝ) (hs : 0 < s) :
    binomialEntropy (s*n) (s*k) = s*binomialEntropy n k := by
  have h : (s*k)/(s*n) = k/n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · field_simp
  unfold binomialEntropy
  rw [h]
  ring

private theorem selectorPrimeGain_entropy_difference (c v : ℝ) :
    binomialEntropy c (1-v)-binomialEntropy c 1+2*v = -PriceTreeReplay.realPrimeGain c v := by
  rw [binomialEntropy_mul_log,binomialEntropy_mul_log,PriceTreeReplay.realPrimeGain]
  rw [show c-(1-v) = c-1+v by ring,Real.log_one,mul_zero,sub_zero]
  field_simp [Real.log_pos (by norm_num : (1 : ℝ) < 2) |>.ne']
  ring

/-- The effective aspect and cutoff are computed from the actual integer
band dimensions. The exponent identity requires no rounding hypothesis. -/
theorem selectorDescendantGain_entropy {L M p : ℕ} (hm : 0 < M)
    (hM : M ≤ L) (hp : p ≤ 2*L) :
    let c := (L : ℝ)/M
    let v := 1-(p : ℝ)/(2*M)
    selectorPrivateBandEntropy (2*L) p-2*selectorPrivateBandEntropy L M =
      -((M : ℝ)*Real.log 4)*PriceTreeReplay.realPrimeGain c v := by
  intro c v
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  have hL : (M : ℝ)*c = L := by dsimp [c]; field_simp [hm'.ne']
  have hLL : (2*(M : ℝ))*c = ((2*L : ℕ) : ℝ) := by
    push_cast
    rw [mul_assoc,hL]
  have hp' : (2*(M : ℝ))*(1-v) = p := by
    dsimp [v]
    rw [show 1-(1-(p : ℝ)/(2*M)) = (p : ℝ)/(2*M) by ring]
    field_simp [hm'.ne']
  have hBand := selectorBinomialEntropy_scale M c 1 hm'
  rw [hL,mul_one] at hBand
  have hCap := selectorBinomialEntropy_scale (2*M) c (1-v) (by positivity)
  rw [hLL,hp'] at hCap
  have hWide : (2*(M : ℝ))*v = 2*M-p := by linarith only [hp']
  have hlog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  have hDiff := selectorPrimeGain_entropy_difference c v
  unfold selectorPrivateBandEntropy
  rw [selectorSelectionEntropy_to_binomial hp,selectorSelectionEntropy_to_binomial hM,hBand,hCap,
    Nat.cast_sub hp,Nat.cast_sub hM]
  push_cast
  calc
    _ = (2*(M : ℝ))*Real.log 2*(binomialEntropy c (1-v)-binomialEntropy c 1+2*v) := by
      rw [hlog]
      linear_combination -2*Real.log 2*hWide
    _ = _ := by rw [hDiff,hlog]; ring

/-- A finite descendant-to-band ratio at the effective, rounded aspect.
The slack needed to replace this gain by the saved rational-grid gain
is isolated from the exact count. -/
theorem selectorDescendantInventory_gain_le {L M p : ℕ} (hm : 0 < M)
    (hM : M ≤ L) (hp : 5*p ≤ 2*L+1) :
    let c := (L : ℝ)/M
    let v := 1-(p : ℝ)/(2*M)
    let S := ∑ code, alignedMaskBlockSize
      (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
    let B := (selectorPrivateBandWidth L M : ℝ)
    (S : ℝ) ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*
      ((4 : ℝ)^M)^(-PriceTreeReplay.realPrimeGain c v) := by
  intro c v S B
  have h := selectorDescendantInventory_le hM hp
  rw [selectorDescendantGain_entropy hm hM (by omega)] at h
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow]
  rw [show (M : ℝ)*Real.log 4*(-PriceTreeReplay.realPrimeGain c v) =
    -((M : ℝ)*Real.log 4)*PriceTreeReplay.realPrimeGain c v by ring]
  exact h

/-- The explicit counting prefactor from the finite descendant ratio
uses arbitrarily small positive logarithmic slack in the local volume. -/
theorem selectorDescendantPrefactor_le_rpow (aspect δ : ℝ) (hAspect : 0 ≤ aspect)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ L p : ℕ,
      (L : ℝ) ≤ aspect*M+1 → p ≤ 2*M →
      ((p : ℝ)+1)*((L : ℝ)+1)^2 ≤ C*((4 : ℝ)^M)^δ := by
  let C := 3*(aspect+2)^2/(Real.log 4)^3
  have hC : 0 ≤ C := by unfold C; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 hδ).eventuallyLE
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).eventually hlog
  refine ⟨C,hC,?_⟩
  filter_upwards [hpow,eventually_ge_atTop (1 : ℕ)] with M hlogM hM
  intro L p hL hp
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hpR : (p : ℝ) ≤ 2*M := by exact_mod_cast hp
  have hLP : (L : ℝ)+1 ≤ (aspect+2)*M := by
    linarith only [hL,hM']
  have hSmall : (Real.log ((4 : ℝ)^M))^3 ≤ ((4 : ℝ)^M)^δ := by
    apply (le_abs_self _).trans
    have he : (Real.log ((4 : ℝ)^M))^(3 : ℝ) =
      (Real.log ((4 : ℝ)^M))^(3 : ℕ) := Real.rpow_natCast _ 3
    have hz : 0 ≤ ((4 : ℝ)^M)^δ := by positivity
    simpa only [he,Real.norm_eq_abs,abs_of_nonneg hz] using hlogM
  calc
    _ ≤ (3*(M : ℝ))*(((aspect+2)*M)^2) := by gcongr; linarith only [hpR,hM']
    _ = C*(Real.log ((4 : ℝ)^M))^3 := by
      rw [Real.log_pow]
      unfold C
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 4)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hSmall hC

/-- Combine the exact finite count and its polynomial loss. This
accepts any certified lower bound for the effective gain. -/
theorem selectorDescendantInventory_eventual_le (aspect δ gain : ℝ) (hAspect : 0 ≤ aspect)
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop, ∀ L p : ℕ,
      M ≤ L → (L : ℝ) ≤ aspect*M+1 → p ≤ 2*M → 5*p ≤ 2*L+1 →
      gain ≤ PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M)) →
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-gain) := by
  obtain ⟨C,hC,hPrefactor⟩ := selectorDescendantPrefactor_le_rpow aspect δ hAspect hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hPrefactor,eventually_ge_atTop (1 : ℕ)] with M hPrefactor hM
  intro L p hLM hL hp hCap hGain S B
  let D := (4 : ℝ)^M
  let effective := PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M))
  have hD : 1 ≤ D := by unfold D; exact one_le_pow₀ (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  calc
    _ ≤ ((p : ℝ)+1)*((L : ℝ)+1)^2*B^2*D^(-effective) :=
      selectorDescendantInventory_gain_le (by omega : 0 < M) hLM hCap
    _ ≤ (C*D^δ)*B^2*D^(-gain) := by
      apply mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le hD (neg_le_neg hGain))
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (hPrefactor L p hL hp) (by positivity)
    _ = _ := by rw [Real.rpow_sub hDpos]; rw [div_eq_mul_inv,← Real.rpow_neg hDpos.le]; ring

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Light.Filter2

/-- A physical suffix chooses a good private set and two bits at every
ordinary site. Each axis uses one instance of this suffix space. -/
abbrev SelectorPhysicalSuffix {M k : ℕ} (good : Finset (WalshBandBlock M k)) :=
  (↥good) × (Fin k → Bool) × (Fin k → Bool)

def selectorPhysicalBandWidth {M k : ℕ} (good : Finset (WalshBandBlock M k)) : ℕ :=
  good.card * 4^k

theorem selectorPhysicalSuffix_card {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    Fintype.card (SelectorPhysicalSuffix good) = selectorPhysicalBandWidth good := by
  simp only [SelectorPhysicalSuffix,selectorPhysicalBandWidth,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  rw [← mul_pow]
  rfl

noncomputable def selectorPhysicalSuffixRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  (Fintype.equivFin _).trans (finCongr (selectorPhysicalSuffix_card good))

/-- Choosing both locator matrices deterministically retains a constant
fraction of the full binomial band, even at the exact integral aspect. -/
noncomputable def selectorPhysicalGoodCatalog (M k : ℕ) : Finset (WalshBandBlock M k) :=
  Finset.univ.filter (fun q =>
    binaryLocatorGood (deterministicBinaryLocatorMatrices M k Finset.univ) q = true)

theorem selectorPhysicalGoodCatalog_density (M k : ℕ) :
    (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ (selectorPhysicalGoodCatalog M k).card := by
  have h := deterministicBinaryLocatorMatrices_goodCount M k Finset.univ
  have hh : (81/1024 : ℚ)*((M+k).choose M : ℕ) ≤ (selectorPhysicalGoodCatalog M k).card := by
    simpa only [selectorPhysicalGoodCatalog,binaryLocatorGood_iff,Finset.card_univ,
      Fintype.card_finset_len,Fintype.card_fin] using h
  have hr : (((81/1024 : ℚ)*((M+k).choose M : ℕ) : ℚ) : ℝ) ≤
      (((selectorPhysicalGoodCatalog M k).card : ℚ) : ℝ) := Rat.cast_le.mpr hh
  simpa only [Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hr

theorem selectorPhysicalBandWidth_density {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (hGood : (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ good.card) :
    (81/1024 : ℝ)*selectorPrivateBandWidth (M+k) M ≤ selectorPhysicalBandWidth good := by
  unfold selectorPrivateBandWidth selectorPhysicalBandWidth
  rw [Nat.add_sub_cancel_left]
  push_cast
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_right hGood (show (0 : ℝ) ≤ 4^k by positivity)

theorem selectorPhysicalBandWidth_pos {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (hGood : (81/1024 : ℝ)*((M+k).choose M : ℕ) ≤ good.card) :
    0 < selectorPhysicalBandWidth good := by
  have hc : (0 : ℝ) < ((M+k).choose M : ℕ) := by exact_mod_cast Nat.choose_pos (by omega : M ≤ M+k)
  have hp := (mul_pos (by norm_num : (0 : ℝ) < 81/1024) hc).trans_le hGood
  exact Nat.mul_pos (by exact_mod_cast hp) (by positivity)

def selectorPhysicalBandCount (N width : ℕ) : ℕ := N ⌈/⌉ width

theorem selectorPhysicalBandCount_pad {N width : ℕ} (hw : 0 < width) :
    N ≤ selectorPhysicalBandCount N width*width ∧
    selectorPhysicalBandCount N width*width < N+width := by
  constructor
  · exact Nat.le_ceilDiv_mul hw
  · unfold selectorPhysicalBandCount
    rw [Nat.ceilDiv_eq_add_pred_div]
    have hd := Nat.div_mul_le_self (N+width-1) width
    omega

/-- The last, possibly incomplete band costs less than one full band.
Under the band-fit guard the padding generates at most a factor two. -/
theorem selectorPhysicalBandCount_le {N width : ℕ} (hw : 0 < width) (hFit : width ≤ N) :
    (selectorPhysicalBandCount N width : ℝ) ≤ 2*(N : ℝ)/width := by
  apply (le_div_iff₀ (by exact_mod_cast hw : (0 : ℝ) < width)).mpr
  exact_mod_cast (show selectorPhysicalBandCount N width*width ≤ 2*N by
    have hh := (selectorPhysicalBandCount_pad (N := N) hw).2
    omega)


/-- Assemble the original one-dimensional address from a band and its
local rank. Beyond the live axis no address is returned. -/
def selectorPhysicalBandDecode (N width band rank : ℕ) : Option (Fin N) :=
  if h : band*width+rank < N then some ⟨band*width+rank,h⟩ else none

theorem selectorPhysicalBandRoute {N width : ℕ} (hw : 0 < width) (i : Fin N) :
    i.val/width < selectorPhysicalBandCount N width ∧ i.val%width < width ∧
      selectorPhysicalBandDecode N width (i.val/width) (i.val%width) = some i := by
  have hDiv : i.val/width*width+i.val%width = i.val := by
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i.val width
  have hPad := (selectorPhysicalBandCount_pad (N := N) hw).1
  refine ⟨?_,Nat.mod_lt _ hw,?_⟩
  · by_contra h
    have hmul := Nat.mul_le_mul_right width (Nat.le_of_not_gt h)
    have hi := i.isLt
    omega
  · simp [selectorPhysicalBandDecode,hDiv,i.isLt]


/-- Convert a local band rank to the existing native pretransform
outer decoder. The partial last band decodes to none at dummy entries. -/
def OraclePackedLayout.physicalBandDecode {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (width band rank : ℕ) : Option (Fin x.n × Fin layout.side) :=
  (selectorPhysicalBandDecode (x.n*layout.side) width band rank).map finProdFinEquiv.symm

theorem OraclePackedLayout.physicalBandDecode_native {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) (width band rank : ℕ)
    (live : band*width+rank < x.n*layout.side) :
    layout.physicalBandDecode width band rank =
      layout.outerDecode ((walshWordIndex layout.outerBits).symm
        ⟨band*width+rank,live.trans_le layout.outerFits⟩) := by
  simp [OraclePackedLayout.physicalBandDecode,selectorPhysicalBandDecode,
    OraclePackedLayout.outerDecode,decodeWalshAddress,live]


/-- Local left and right operand sources reuse the packed native
pretransform formula. In the partial band both sources vanish at padding. -/
def OraclePackedLayout.physicalBandSource {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits) : ℤ :=
  let decode : SelectorPhysicalSuffix good → Option (Fin x.n × Fin layout.side) :=
    fun s => layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e s).val
  if right then
    fullFoldWalshRightOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedRight x μ)
      x.p layout.side layout.side layout.middleDecode decode h suffix
  else
    fullFoldWalshLeftOperand (FullFoldWalshRequest.blockIndices x index) (oraclePackedLeft x μ)
      x.p layout.side layout.middleDecode decode h suffix

theorem OraclePackedLayout.physicalBandSource_native {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    {M k : ℕ} (good : Finset (WalshBandBlock M k)) (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good) (h : FoldMiddle layout.middleBits)
    (live : band*selectorPhysicalBandWidth good+(e suffix).val < x.n*layout.side) :
    let a := (walshWordIndex layout.outerBits).symm
      ⟨band*selectorPhysicalBandWidth good+(e suffix).val,live.trans_le layout.outerFits⟩
    layout.physicalBandSource right μ good e band suffix h =
      if right then layout.right μ h a else layout.left μ h a := by
  dsimp only
  simp only [OraclePackedLayout.physicalBandSource, OraclePackedLayout.right, OraclePackedLayout.left,
    fullFoldWalshRightOperand,fullFoldWalshLeftOperand,OraclePackedLayout.physicalBandDecode_native _ _ _ _ live]


/-- The pretransform source now has exactly the band-local dimensions
used by the checked good-set Walsh contraction. Its middle geometry
is unchanged from the original native layout. -/
def OraclePackedLayout.physicalWalshBand {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ) :
    WalshBandTransform ℤ layout.middleBits k :=
  fun Q normal a h => if hQ : Q ∈ good then
    layout.physicalBandSource right μ good e band (⟨Q,hQ⟩,normal,a) h else 0

/-- Route a genuine requested outer index without changing its native
row or digit. The proof also bounds the selected band number. -/
theorem OraclePackedLayout.physicalWalshBand_route {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good) (addr : Fin x.n × Fin layout.side)
    (h : FoldMiddle layout.middleBits) :
    let r := (finProdFinEquiv addr).val
    let width := selectorPhysicalBandWidth good
    let band := r/width
    let localAddr := e.symm ⟨r%width,Nat.mod_lt _ hw⟩
    band < selectorPhysicalBandCount (x.n*layout.side) width ∧
      layout.physicalWalshBand right μ good e band localAddr.1.val localAddr.2.1 localAddr.2.2 h =
        if right then layout.right μ h (layout.outerEmbed addr) else layout.left μ h (layout.outerEmbed addr) := by
  intro r width band localAddr
  have hRank : (e localAddr).val = r%width := by simp [localAddr]
  have hIndex : band*width+(e localAddr).val = r := by
    rw [hRank]
    dsimp [band]
    simpa only [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div r width
  have hLive : band*width+(e localAddr).val < x.n*layout.side := hIndex ▸ (finProdFinEquiv addr).isLt
  refine ⟨(selectorPhysicalBandRoute hw (finProdFinEquiv addr)).1,?_⟩
  have hSrc := layout.physicalBandSource_native right μ good e band localAddr h hLive
  have heq : (walshWordIndex layout.outerBits).symm
      ⟨band*width+(e localAddr).val,hLive.trans_le layout.outerFits⟩ = layout.outerEmbed addr := by
    change (walshWordIndex layout.outerBits).symm _ =
      (walshWordIndex layout.outerBits).symm (Fin.castLE layout.outerFits (finProdFinEquiv addr))
    exact congrArg _ (Fin.ext hIndex)
  dsimp only at hSrc
  rw [heq] at hSrc
  simpa only [OraclePackedLayout.physicalWalshBand,dif_pos localAddr.1.property] using hSrc


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 APSP.PriceCertificate
open scoped Matrix

namespace OraclePackedLayout

variable {x : OracleInst} {index : ℕ} [NeZero x.p] (layout : OraclePackedLayout x index)

noncomputable def physicalRequest {k : ℕ}
    (mem : ℕ → ℤ) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    FullFoldWalshRequest layout.middleBits k :=
  let pos := layout.positions mem hn
  let width := selectorPhysicalBandWidth good
  let leftRank := (finProdFinEquiv pos.1).val
  let rightRank := (finProdFinEquiv pos.2).val
  let leftAddr := order.symm ⟨leftRank%width,Nat.mod_lt _ hw⟩
  let rightAddr := order.symm ⟨rightRank%width,Nat.mod_lt _ hw⟩
  let aL := leftAddr.2.2
  let aR := rightAddr.2.2
  {
    normalL := leftAddr.2.1
    normalR := rightAddr.2.1
    signsL := (walshVectorEquiv k).symm (ΞLᵀ *ᵥ walshVectorEquiv k aR)
    signsR := (walshVectorEquiv k).symm (ΞRᵀ *ᵥ walshVectorEquiv k aL)
    middle := Equiv.prodCongr (binaryWalshMatrixEquiv ΓL hΓL) (binaryWalshMatrixEquiv ΓR hΓR)
    freqL := binaryWalshMatrixEquiv ΞR hΞR
    freqR := binaryWalshMatrixEquiv ΞL hΞL
    left := fun h a => layout.physicalWalshBand false mem good order (leftRank/width)
      leftAddr.1.val leftAddr.2.1 a h
    right := fun h a => layout.physicalWalshBand true mem good order (rightRank/width)
      rightAddr.1.val rightAddr.2.1 a h
    locL := aL
    locR := aR
    signL := binaryWalsh_matrixLocator ΞL hΞL aR
    signR := binaryWalsh_matrixLocator ΞR hΞR aL
    leaf := leaf
  }

/-- The local transform encodes the same requested pair of native rows
and digits as the global layout, with its own ordinary dimension. -/
noncomputable def physicalRequest_represents_fromMatrices {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    (layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side := by
  let original := layout.request mem hn (fun _ => false) (fun _ => false)
    ΓL ΓR 1 1 hΓL hΓR isUnit_one isUnit_one (fun _ _ => none)
  let bandRequest := layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
  have hRep : original.Represents x index layout.side := layout.request_represents_fromMatrices hPre hn
    (fun _ => false) (fun _ => false) ΓL ΓR 1 1 hΓL hΓR isUnit_one isUnit_one (fun _ _ => none)
  have hL (h : FoldMiddle layout.middleBits) : bandRequest.left h bandRequest.locL = original.left h original.locL := by
    exact (layout.physicalWalshBand_route false mem good order hw (layout.positions mem hn).1 h).2
  have hR (h : FoldMiddle layout.middleBits) : bandRequest.right h bandRequest.locR = original.right h original.locR := by
    exact (layout.physicalWalshBand_route true mem good order hw (layout.positions mem hn).2 h).2
  refine ⟨hRep.embed,?_ ,?_ ,?_⟩
  · intro z
    exact (hL _).trans (hRep.hleft z)
  · intro z
    exact (hR _).trans (hRep.hright z)
  · intro h hpad
    calc
      bandRequest.left h bandRequest.locL*bandRequest.right h bandRequest.locR =
          original.left h original.locL*original.right h original.locR := by rw [hL,hR]
      _ = 0 := hRep.hpadding h hpad

noncomputable def physicalRequest_represents {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.Pre mem fr) (hn : 0 < x.n)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    (layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf).Represents
      x index layout.side :=
  layout.physicalRequest_represents_fromMatrices hPre.toPre hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf

/-- The local Walsh depth, with the native middle dimension left intact,
is the exact exponent of four required by the band-local normalizer. -/
theorem physicalRequest_count_fromMatrices {k : ℕ} {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (order : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (hw : 0 < selectorPhysicalBandWidth good)
    (ΓL ΓR : Matrix (Fin layout.middleBits) (Fin layout.middleBits) (ZMod 2))
    (ΞL ΞR : Matrix (Fin k) (Fin k) (ZMod 2))
    (hΓL : IsUnit ΓL) (hΓR : IsUnit ΓR) (hΞL : IsUnit ΞL) (hΞR : IsUnit ΞR)
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalRequest mem hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  intro q
  exact q.selected_eq_count x index threshold layout.side layout.side
    (by exact_mod_cast layout.sidePos) (by exact_mod_cast layout.squareFits)
    (layout.physicalRequest_represents_fromMatrices hPre hn good order hw ΓL ΓR ΞL ΞR hΓL hΓR hΞL hΞR leaf)


/-- A selected good suffix supplies the concrete invertible
restrictions of the deterministic physical-band matrices. -/
theorem selectorPhysicalGoodCatalog_restrictions {m k : ℕ}
    (Q : WalshBandBlock m k) (hQ : Q ∈ selectorPhysicalGoodCatalog m k) :
    let matrices := deterministicBinaryLocatorMatrices m k Finset.univ
    let e := binaryLocatorIndex m k Q
    IsUnit (binaryColumnSplit e matrices.1).1 ∧
      IsUnit (binaryColumnSplit ((Equiv.sumComm _ _).trans e) matrices.2).1 := by
  intro matrices e
  have h : binaryLocatorGood matrices Q = true := (Finset.mem_filter.mp hQ).2
  have hGood := (binaryLocatorGood_iff_index matrices Q e
    (binaryLocatorIndex_left m k Q) (binaryLocatorIndex_right m k Q)).mp h
  simpa only [Bool.and_eq_true,goodRestriction,decide_eq_true_eq] using hGood

/-- Choose the restrictions from the two routed suffixes themselves.
The layout still uses native middle coordinates. -/
noncomputable def physicalDeterministicRequest (k : ℕ)
    (mem : ℕ → ℤ) (hn : 0 < x.n)
    (order : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) ≃
      Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits k)))
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    FullFoldWalshRequest layout.middleBits k :=
  let good := selectorPhysicalGoodCatalog layout.middleBits k
  let hw := selectorPhysicalBandWidth_pos good (selectorPhysicalGoodCatalog_density _ _)
  let pos := layout.positions mem hn
  let leftAddr := order.symm ⟨(finProdFinEquiv pos.1).val%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩
  let rightAddr := order.symm ⟨(finProdFinEquiv pos.2).val%selectorPhysicalBandWidth good,Nat.mod_lt _ hw⟩
  let pair := deterministicBinaryLocatorMatrices layout.middleBits k Finset.univ
  let eL := binaryLocatorIndex layout.middleBits k leftAddr.1.val
  let eR := binaryLocatorIndex layout.middleBits k rightAddr.1.val
  let goodL := selectorPhysicalGoodCatalog_restrictions leftAddr.1.val leftAddr.1.property
  let goodR := selectorPhysicalGoodCatalog_restrictions rightAddr.1.val rightAddr.1.property
  layout.physicalRequest mem hn good order hw (binaryColumnSplit eL pair.1).1
    (binaryColumnSplit eR pair.1).1 (binaryColumnSplit ((Equiv.sumComm _ _).trans eL) pair.2).1
    (binaryColumnSplit ((Equiv.sumComm _ _).trans eR) pair.2).1 goodL.1 goodR.1 goodL.2 goodR.2 leaf

theorem physicalDeterministicRequest_count_fromMatrices (k : ℕ) {mem : ℕ → ℤ} {fr : ℕ}
    (hPre : x.toTriInst.Pre mem fr) (hn : 0 < x.n) (threshold : ℕ)
    (order : SelectorPhysicalSuffix (selectorPhysicalGoodCatalog layout.middleBits k) ≃
      Fin (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog layout.middleBits k)))
    (leaf : AlignedRawHalf layout.middleBits k × AlignedRawHalf layout.middleBits k → FoldLeaf k) :
    let q := layout.physicalDeterministicRequest k mem hn order leaf
    q.low threshold+q.high threshold =
      (4 : ℤ)^(layout.middleBits+k)*(blockMajorModularCount x.n x.s x.p x.AB x.BC x.AC index : ℤ) := by
  dsimp only [physicalDeterministicRequest]
  exact layout.physicalRequest_count_fromMatrices hPre hn threshold _ _ _ _ _ _ _ _ _ _ _ leaf


end OraclePackedLayout

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

/-- Store each good set as the binary rank of its characteristic word.
This is the same low-digit-first convention as the Walsh coefficients. -/
def selectorPhysicalGoodMask {M k : ℕ} : WalshBandBlock M k ↪ ℕ where
  toFun Q := (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).val
  inj' := by
    intro Q R h
    have hWords := (walshWordIndex (M+k)).injective (Fin.ext h)
    apply Subtype.ext
    ext i
    have hi := congrFun hWords i
    by_cases hQ : i ∈ Q.val <;> by_cases hR : i ∈ R.val <;> simp_all

noncomputable def selectorPhysicalGoodRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    (↥good) ≃ Fin good.card :=
  let masks := good.map selectorPhysicalGoodMask
  (Finset.equivMap selectorPhysicalGoodMask good).trans
    (masks.orderIsoOfFin (Finset.card_map _)).symm.toEquiv

/-- The good-set coordinate is precisely the index in the ascending
catalog of packed masks. -/
theorem selectorPhysicalGoodRank_val {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) :
    (selectorPhysicalGoodRank good Q).val =
      (good.map selectorPhysicalGoodMask).sort.idxOf (selectorPhysicalGoodMask Q.val) := by
  exact Finset.orderIsoOfFin_symm_apply (good.map selectorPhysicalGoodMask)
    (Finset.card_map _) ((Finset.equivMap selectorPhysicalGoodMask good) Q)

/-- A RAM table storing the sorted packed masks can read the selected
good set directly at the quotient returned by the band router. -/
theorem selectorPhysicalGoodRank_read {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (Q : ↥good) :
    let masks := good.map selectorPhysicalGoodMask
    let i := selectorPhysicalGoodRank good Q
    masks.sort[i.val]'(by rw [Finset.length_sort,Finset.card_map]; exact i.isLt) =
      selectorPhysicalGoodMask Q.val := by
  intro masks i
  refine (Finset.orderEmbOfFin_apply masks (Finset.card_map _) i).symm.trans ?_
  change ((masks.orderIsoOfFin (Finset.card_map _)) i).val = _
  change ((masks.orderIsoOfFin (Finset.card_map _)).toEquiv
    ((masks.orderIsoOfFin (Finset.card_map _)).symm.toEquiv
      ((Finset.equivMap selectorPhysicalGoodMask good) Q))).val = _
  simp

private theorem selectorPhysicalSuffixFold {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    good.card*(2^k*2^k) = selectorPhysicalBandWidth good := by
  rw [← mul_pow]
  rfl

/-- Store one contiguous block of ordinary labels per mask, using the
catalog's supplied order. The second label is the fast-varying index. -/
def selectorPhysicalSuffixRankOf {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  let labels := (Equiv.prodCongr (walshWordIndex k) (walshWordIndex k)).trans finProdFinEquiv
  let packed := (Equiv.prodCongr order labels).trans finProdFinEquiv
  packed.trans (finCongr (selectorPhysicalSuffixFold good))

theorem selectorPhysicalSuffixRankOf_val {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (s : SelectorPhysicalSuffix good) :
    (selectorPhysicalSuffixRankOf order s).val =
      (order s.1).val*4^k+(walshWordIndex k s.2.1).val*2^k+(walshWordIndex k s.2.2).val := by
  change ((walshWordIndex k s.2.2).val+2^k*(walshWordIndex k s.2.1).val) +
      (2^k*2^k)*(order s.1).val = _
  rw [show (4 : ℕ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
  ring

/-- Decode a suffix using the same mask order used to encode it. -/
theorem selectorPhysicalSuffixRankOf_decode {M k : ℕ} {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card) (r : Fin (selectorPhysicalBandWidth good)) :
    let s := (selectorPhysicalSuffixRankOf order).symm r
    (order s.1).val = r.val/4^k ∧
      (walshWordIndex k s.2.1).val = r.val%4^k/2^k ∧
      (walshWordIndex k s.2.2).val = r.val%4^k%2^k := by
  simp only [selectorPhysicalSuffixRankOf,Equiv.symm_trans_apply,finCongr_symm,
    finCongr_apply,finProdFinEquiv_symm_apply,Equiv.prodCongr_symm,
    Equiv.prodCongr_apply,Prod.map_fst,Prod.map_snd,Equiv.apply_symm_apply]
  rw [show (4 : ℕ)^k = 2^k*2^k by rw [← mul_pow]; rfl]
  exact ⟨rfl,rfl,rfl⟩

/-- The original sorted catalog is one instance of the suffix rank. -/
noncomputable def selectorPhysicalSortedSuffixRank {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good) :=
  selectorPhysicalSuffixRankOf (selectorPhysicalGoodRank good)

theorem selectorPhysicalSortedSuffixRank_val {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (s : SelectorPhysicalSuffix good) :
    (selectorPhysicalSortedSuffixRank good s).val =
      ((good.map selectorPhysicalGoodMask).sort.idxOf (selectorPhysicalGoodMask s.1.val))*4^k +
        (walshWordIndex k s.2.1).val*2^k + (walshWordIndex k s.2.2).val := by
  rw [selectorPhysicalSortedSuffixRank, selectorPhysicalSuffixRankOf_val,
    selectorPhysicalGoodRank_val]

/-- Divide the suffix address by its label-plane width to recover the
sorted good-mask index. The remainder is the local pair of bit labels. -/
theorem selectorPhysicalSortedSuffixRank_decode {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (r : Fin (selectorPhysicalBandWidth good)) :
    let s := (selectorPhysicalSortedSuffixRank good).symm r
    (selectorPhysicalGoodRank good s.1).val = r.val/4^k ∧
      (walshWordIndex k s.2.1).val = r.val%4^k/2^k ∧
      (walshWordIndex k s.2.2).val = r.val%4^k%2^k := by
  exact selectorPhysicalSuffixRankOf_decode (selectorPhysicalGoodRank good) r

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Compute a nonnegative Euclidean quotient and store its remainder in
one caller cell. The existing remainder routine uses scratch above fr. -/
def selectorNatDivmodBody (pMod pQuot : ℕ) : Stmt :=
  .call pMod [v 0,v 1,v 2] 6 ;;
  .call pQuot [v 0 -' v 6,v 1,v 3,v 4] 0 ;;
  .store (v 5) (v 6)

def selectorNatDivmodTime (rank divisor bits : ℕ) : ℕ :=
  emodTime rank divisor+exactQuotientTime bits+35

theorem selectorNatDivmod_meets
    {lim : Limits} {P : Program}
    {d entry pMod pQuot rank divisor fr powers bits dst V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorNatDivmodBody pMod pQuot))
    (hm : P[pMod]? = some emodBody) (hq : P[pQuot]? = some exactQuotientBody)
    (hdepth : d < lim.depth) (hmod : Emod.Pre lim divisor V fr)
    (hrank : rank ≤ V) (hbits : rank/divisor < 2^bits)
    (hmax : (divisor : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hpow : Seg μ powers (powList 2 bits)) (hregion : powers+bits ≤ fr)
    (hdst : dst < fr) :
    Meets lim P entry d [rank,divisor,fr,powers,bits,dst] μ
      (selectorNatDivmodTime rank divisor bits) (fun ret out =>
        ret = ((rank/divisor : ℕ) : ℤ) ∧ out dst = ((rank%divisor : ℕ) : ℤ) ∧
        ∀ i < fr, i ≠ dst → out i = μ i) := by
  apply Meets.of_body he
  have hp : 0 < divisor := hmod.mod_pos
  have hspace := hmod.space
  have hword := hmod.word
  have hfree := hmod.free
  have hax : |(rank : ℤ)| ≤ (V : ℤ) := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hrank
  have hremle : ((rank%divisor : ℕ) : ℤ) ≤ rank := by exact_mod_cast Nat.mod_le rank divisor
  have hsplit : (rank : ℤ) - ((rank%divisor : ℕ) : ℤ) =
      (divisor : ℤ)*((rank/divisor : ℕ) : ℤ) := by
    have heq : (divisor : ℤ)*((rank/divisor : ℕ) : ℤ)+((rank%divisor : ℕ) : ℤ) = rank := by
      exact_mod_cast Nat.div_add_mod rank divisor
    omega
  unfold selectorNatDivmodBody selectorNatDivmodTime
  have hMod := emod_meets (μ := μ) (d := d+1) hm hmod hax
  light_call hMod using Int.natAbs_natCast with rem mem hPost
  obtain ⟨hrem,hKeep⟩ := hPost
  have hrem' : rem = ((rank%divisor : ℕ) : ℤ) := by simpa only [Int.natCast_emod] using hrem
  subst rem
  have hpow' : Seg mem powers (powList 2 bits) := by
    apply hpow.congr
    intro i hi
    rw [length_powList] at hi
    exact hKeep _ (by omega)
  have hQuot := exactQuotient_meets (d := d+1) (scale := divisor) hq hp hbits hpow'
    (by omega) hspace hmax
  have hsplitZ : (rank : ℤ) - (rank : ℤ)%(divisor : ℤ) = (divisor : ℤ)*((rank : ℤ)/(divisor : ℤ)) := by
    simpa only [Int.natCast_emod, Int.natCast_ediv] using hsplit
  light_call hQuot using hsplit,hsplitZ with quot out hPost
  obtain ⟨rfl,rfl⟩ := hPost
  light_store dst ((rank%divisor : ℕ) : ℤ)
  refine ⟨rfl,Function.update_self ..,?_⟩
  intro i hi hne
  change Function.update out dst ((rank%divisor : ℕ) : ℤ) i = μ i
  rw [Function.update_of_ne hne,hKeep i hi]

/-- Decompose an original rank into the physical band and the three
mixed-radix pieces of a local suffix. The fourth output is the support
rank for the band-local Walsh transform. -/
def selectorBandRouteBody (pDivmod : ℕ) : Stmt :=
  .call pDivmod [v 0,v 1,v 3,v 4,v 5,v 6 +' k 3] 7 ;;
  .call pDivmod [M (v 6 +' k 3),v 2,v 3,v 4,v 5,v 6 +' k 3] 8 ;;
  .call pDivmod [v 8,v 2,v 3,v 4,v 5,v 6 +' k 2] 9 ;;
  .store (v 6) (v 7) ;;
  .store (v 6 +' k 1) (v 9) ;;
  .set 0 (k 0)

def selectorBandRouteTime (rank width labels bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank width bits+
    selectorNatDivmodTime (rank%width) labels bits+
    selectorNatDivmodTime (rank%width/labels) labels bits+95





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Invoke the full host in a disjoint arena computed from the sieve capacity. -/
theorem fullFoldHostArena_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostArenaBody pArenaHost))
    (hcutCell : μ frame = (cutoff : ℤ)) (hcutWord : (cutoff : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,x.U,x.ab,x.bc,x.ac,x.out,s,blocks,initGuard,rounds], (i : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hhostEntry : (P₀ ++ R)[pArenaHost]? = some (primeEqualityCopyOutBody pAuto pCopy))
    (hcopy : (P₀ ++ R)[pCopy]? = some copyBody)
    (hauto : (P₀ ++ R)[pAuto]? = some (primeEqualityAutoBody pBits pHost))
    (hbits : (P₀ ++ R)[pBits]? = some blockBitsBody)
    (hhost : (P₀ ++ R)[pHost]? = some (primeEqualityHostBody pStateInit pOuterLoop))
    (hstateInit : (P₀ ++ R)[pStateInit]? = some (primeEqualityInitBody pStateFill))
    (hstateFill : (P₀ ++ R)[pStateFill]? = some fillBody)
    (hOuterLoop : (P₀ ++ R)[pOuterLoop]? = some (primeEqualityLoopBody pOuterStage))
    (hOuterStage : (P₀ ++ R)[pOuterStage]? = some (primeInitializedStageBody pInit pInitialized))
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hInitialized : (P₀ ++ R)[pInitialized]? = some (primeEqualityStageBody pStage pUpdate))
    (hinit : (P₀ ++ R)[pInit]? = some (foldedStageInitFromGuardBody pCeil pSieveInit))
    (hceil : (P₀ ++ R)[pCeil]? = some dyadicCeilBody)
    (hsieveInit : (P₀ ++ R)[pSieveInit]? = some (foldedStageInitBody pSieve pFilter pFill))
    (hsieve : (P₀ ++ R)[pSieve]? = some sieveBody)
    (hfilter : (P₀ ++ R)[pFilter]? = some poolFilterBody)
    (hfill : (P₀ ++ R)[pFill]? = some fillBody)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hstage : (P₀ ++ R)[pStage]? = some (primeStageBody pLoop pFinish))
    (hfinish : (P₀ ++ R)[pFinish]? = some (primeFinishBody pOracle pCert))
    (hloop : (P₀ ++ R)[pLoop]? = some (primeGreedyLoopBody pRound))
    (hroundEntry : (P₀ ++ R)[pRound]? = some (primeGreedyRoundBody pTrialScan pChoose))
    (hTrialScan : (P₀ ++ R)[pTrialScan]? = some (primeTrialScanBody pRow))
    (hrow : (P₀ ++ R)[pRow]? = some (primeTrialRowBody pOracle pAggr))
    (haggr : (P₀ ++ R)[pAggr]? = some aggrBody)
    (hchoose : (P₀ ++ R)[pChoose]? = some (primeChooseBody pArgmin pSelect))
    (hargmin : (P₀ ++ R)[pArgmin]? = some argminBody)
    (hselect : (P₀ ++ R)[pSelect]? = some (primeSelectBody pErase))
    (herase : (P₀ ++ R)[pErase]? = some primeEraseBody)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (hTick : ∀ q ≤ Q, q*(time+tAggr (x.n*x.n) blocks+150)+tArgmin (x.n*x.n) q+180 ≤ roundTime)
    (hcert : (P₀ ++ R)[pCert]? = some (finalTrialCertBody pScan pClassify))
    (hscan : (P₀ ++ R)[pScan]? = some (trialMinScanBody pOracle pMin))
    (hmin : (P₀ ++ R)[pMin]? = some trialMinUpdateBody)
    (hclass : (P₀ ++ R)[pClassify]? = some trialClassifyBody)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+11 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+9))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+11))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word) 
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (huEntry : (P₀ ++ R)[pUpdate]? = some (equalityUpdateBody pMark pPrune))
    (hmEntry : (P₀ ++ R)[pMark]? = some (equalityMarkAllBody pMarkBlock))
    (hpEntry : (P₀ ++ R)[pPrune]? = some (equalityPruneAllBody pPruneBlock))
    (hmBlock : (P₀ ++ R)[pMarkBlock]? = some equalityMarkBlockBody)
    (hpBlock : (P₀ ++ R)[pPruneBlock]? = some equalityPruneBlockBody)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    let len := blocks*(x.n*x.n)
    let stageTime := dyadicCeilTime initGuard+foldedStageInitTime floor len+14+
      (((rounds*(roundTime+100)+20)+(time+(trialMinScanTime (Q-rounds) len time+
        trialClassifyTime len+25)+60)+80)+2*(blocks*(45*(x.n*x.n)+80)+20)+100)+80
    Meets lim (P₀ ++ R) entry d
      [x.n,x.U,x.ab,x.bc,x.ac,x.out,frame,s,blocks,initGuard,floor,floor,rounds] μ
      ((blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+(Nat.log 2 len+1)*(stageTime+70)+115)+45+
        copyTime (x.n*x.n)+60)+250) (Light.Sec3.aeTask.Post x μ frame) := by
  dsimp only
  have hPos : 0 < floor := by rw [hfloorEq]; positivity
  have hQcap : Q ≤ floor := hQeq ▸ foldedPrimePoolList_length_le hPos
  obtain ⟨hAct,hMarks,hPrefix,hTmp,hTable,hMin,hBase,hWin,hGt,hCnt,hTop,hSpace',
    hDA,hDC,hAC,hSepM,hSepC,hMinApart⟩ :=
    fullFoldHostArena_layout (show floor ≤ 2*floor by omega) hSpace
  have hFrameFit : frame < lim.space := by omega
  refine fullFoldHostArena_meets hentry (by omega) hSpace hwords htwo hFrameFit hArgs hcutCell hcutWord ?_
  dsimp only [fullFoldHostArena]
  let N := x.n*x.n
  let len := blocks*N
  let marks := frame+len
  let protect := marks+N
  let tmp := protect+len
  let base := tmp+2*floor
  let table := base+2*floor
  let winning := table+2*floor
  let mins := winning+len
  let gt := mins+len
  let cnt := gt+floor*N
  let top := cnt+len
  have hTopEq : top = frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) :=
    fullFoldHostArena_top frame N blocks floor floor
  have hRooms : base+Q ≤ winning := le_trans (Nat.add_le_add_left hQcap _) hBase
  have hScores : gt+Q*N ≤ cnt := by
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right N hQcap) gt).trans hCnt
  have hMinApart' : Apart base Q mins len := by
    unfold Apart at hMinApart ⊢
    change base+floor ≤ mins ∨ mins+len ≤ base at hMinApart
    omega
  have hLen : len = (x.n+s-1)/s*(x.n*x.n) := congrArg (·*N) hBlocks
  have hWinGt : winning ≤ gt := by change winning ≤ winning+len+len; omega
  have hProtectBase : protect ≤ base := by change protect ≤ protect+len+2*floor; omega
  have hProtectWin : protect ≤ winning := hProtectBase.trans (by omega)
  have hGtCnt : gt ≤ cnt := Nat.le_add_right ..
  have hCert : protect+len ≤ lim.space := by
    have hTmpLe : tmp ≤ top := by dsimp [top,cnt,gt,mins,winning,table,base]; omega
    exact hTmpLe.trans hSpace'
  exact fullFoldAllEdgesHost_of_oracle (d := d+1) (protect := protect) (guard := mins)
    (act := frame) (marks := marks) (dst := protect) (base := base) (tmp := tmp) (table := table)
    (winning := winning) (mins := mins) (gt := gt) (cnt := cnt) (top := top)
    x rfl hxFrame.n_pos hBlocks hhostEntry hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop
    hOuterStage hxFrame hMax hSize hInitialized hinit hceil hsieveInit hsieve hfilter hfill hfloorEq
    hPrefix hTmp hTable hMin hsize hlive hQword hstage hfinish hloop hroundEntry hTrialScan hrow
    haggr hchoose hargmin hselect herase hQeq hGt (hRooms.trans hWinGt)
    hMinApart' hScores hprimeWord hscoreWord haggrWord hProtectBase hTick
    hcert hscan hmin hclass horacle (by omega) hs hsN hLen
    hProtectWin hWin
    ((Nat.add_le_add_left (Nat.sub_le Q rounds) base).trans hRooms) le_rfl
    (hGt.trans hGtCnt) hTop hSpace'
    (by rw [hTopEq]; exact hneedRound) (by rw [hTopEq]; exact hneedWin)
    (by rw [hTopEq]; exact hneedTrial) htime
    hCert
    hSepM hSepC hwords htwo hproducts hcut hGap htrialWord le_rfl hAct hMarks hRate hHalf hRatio
    hEnough huEntry hmEntry hpEntry hmBlock hpBlock hDA hDC hAC le_rfl
    (Nat.le_add_right ..) ((Nat.le_add_right frame len).trans (Nat.le_add_right marks N)) hblocks

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Each job record contains the native middle vertex and target residue.
The output arenas are consecutive. Support and powers scratch are reused. -/
def walshLeftBatchBody (pEncode : ℕ) : Stmt :=
  .for 9 (v 8)
    (.set 10 (v 3 +' k 2 *' v 9) ;;
      .call pEncode [v 0,v 1,M (v 10),M (v 10 +' k 1),v 2,v 4,v 5,
        v 6 +' v 11 *' v 9,v 7,v 12,v 11] 13) ;;
  .set 0 (k 0)

def walshLeftBatchTime (jobs n bits : ℕ) : ℕ :=
  jobs*(walshLeftEncoderTime n bits+70)+20




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The native block generator returns the job count directly into the
right batch's ABI. No descriptor entries or job count are passed by the caller. -/
def walshNativeRightBatchBody (pPrepare pBatch : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 14 ;;
  .call pBatch [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 14,k 0,k 0,v 13,v 10,k 0,v 11,v 12] 0



end APSPResearch

end
