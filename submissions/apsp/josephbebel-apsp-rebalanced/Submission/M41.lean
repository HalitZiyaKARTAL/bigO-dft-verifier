/- Modified from Joseph Bebel's Big O Speedrun APSP submission #339.
   The finite phase reserve pays for the host and final reduction. -/
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Nat.Bitwise
import Submission.M29
import Submission.M31
import Submission.M32
import Submission.M34
import Submission.M38
import Submission.M39
import Submission.M4
import Submission.M40
import Submission.M52
import Submission.M6
import Submission.M8

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Compute an exact natural power using only local registers. -/
def fullFoldPowerBody : Stmt :=
  .set 2 (k 1) ;;
  .for 3 (v 1) (.set 2 (v 2 *' v 0)) ;;
  .set 0 (v 2)

theorem fullFoldPower_meets {lim : Limits} {P : Program} {p d base exponent : ℕ}
    {μ : ℕ → ℤ}
    (he : P[p]? = some fullFoldPowerBody) (hb : 1 ≤ base)
    (hw : ((base^exponent : ℕ) : ℤ) ≤ lim.word) (hexp : (exponent : ℤ) ≤ lim.word) :
    Meets lim P p d [base,exponent] μ (20*exponent+15)
      (fun ret out => ret = ((base^exponent : ℕ) : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [(base : ℤ),exponent,((base^j : ℕ) : ℤ),j],μ⟩
  have hw' (j : ℕ) (hj : j ≤ exponent) : ((base^j : ℕ) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.pow_le_pow_right hb hj)).trans hw
  have hOne := hw' 0 (Nat.zero_le _)
  simp only [pow_zero,Nat.cast_one] at hOne
  unfold fullFoldPowerBody
  light_set 1
  have hloop : Ends lim P d (.for 3 (v 1) (.set 2 (v 2 *' v 0)))
      ⟨frame [(base : ℤ),exponent,1],μ⟩ (20*exponent+8) (inv exponent) := by
    refine Ends.for inv exponent 10 ?_ ?_ ?_ ?_ hexp ?_
    · simp [inv,update_frame_setLocal,setLocal]
    · intro j σ hj _ hσ
      change σ = _ at hσ
      subst σ
      have hfit := hw' (j+1) (Nat.succ_le_of_lt hj)
      have hf : (base : ℤ)^j * base ≤ lim.word := by simpa only [Nat.cast_pow,pow_succ,Nat.cast_mul] using hfit
      have hf0 : 0 ≤ (base : ℤ)^j * base := by positivity
      light_set (((base^(j+1) : ℕ) : ℤ)) using pow_succ,Nat.cast_mul
      simp [inv,update_frame_setLocal,setLocal,Nat.cast_add]
    · intro σ _ h
      exact h
    · intro j σ _ _ h
      change σ = _ at h
      subst σ
      simp
    · simp [Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ hσ
  change σ = _ at hσ
  subst σ
  have hFinal := hw' exponent le_rfl
  light_set ((base^exponent : ℕ) : ℤ)
  exact ⟨by simp [frame,setLocal],rfl⟩


/-- Compute the exact rational-power block width with the verified
integer root routine. The only scratch writes are the binary power table. -/
def fullFoldBlockWidthBody (pPower pBits pTable pRoot : ℕ) : Stmt :=
  .call pPower [v 0,v 1] 4 ;;
  .call pBits [v 4] 5 ;;
  .call pTable [v 3,v 5,k 2] 6 ;;
  .call pRoot [v 4,v 2,v 3,v 5] 0

def fullFoldBlockWidthTime (n num den : ℕ) : ℕ :=
  (20*num+15)+blockBitsTime (n^num)+powTableTime (Nat.size (n^num))+
    cutoffRootTime (n^num) den+60

theorem fullFoldBlockWidth_meets {lim : Limits} {P : Program}
    {d entry pPower pBits pTable pRoot pCapped n num den powers : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody) (hdepth : d+1 < lim.depth)
    (hn : 1 ≤ n) (hden : 0 < den) (hNumWord : (num : ℤ) ≤ lim.word)
    (hDenWord : (den : ℤ) ≤ lim.word)
    (hNWord : (n : ℤ) ≤ lim.word)
    (hspace : powers+Nat.size (n^num) ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hRootWord : ((n^num : ℕ) : ℤ)*(2*2^Nat.size (n^num)) ≤ lim.word) :
    Meets lim P entry d [n,num,den,powers] μ (fullFoldBlockWidthTime n num den)
      (fun ret out => ret = (rationalPowerBlockSize n num den : ℤ) ∧
        SameOutside μ out powers (Nat.size (n^num))) := by
  let target := n^num
  let bits := Nat.size target
  have hPos : 0 < target := pow_pos (by omega) _
  have hPosZ : (1 : ℤ) ≤ target := Int.ofNat_le.mpr hPos
  have hTwoPow : (1 : ℤ) ≤ 2^bits := one_le_pow₀ (by norm_num)
  have hRoot : (target : ℤ)*(2*2^bits) ≤ lim.word := hRootWord
  have hTwo : (2 : ℤ) ≤ lim.word := by
    have h := mul_nonneg (sub_nonneg.mpr hPosZ) (show (0 : ℤ) ≤ 2^bits by positivity)
    nlinarith only [hRoot,h,hTwoPow]
  have hBitsPower : (2 : ℤ)^bits ≤ lim.word := by
    nlinarith only [hRoot, mul_nonneg (sub_nonneg.mpr hPosZ) (show (0 : ℤ) ≤ 2^bits by positivity),hTwoPow]
  have hTargetWord : (target : ℤ) ≤ lim.word := by
    have h := mul_nonneg (show (0 : ℤ) ≤ target by positivity)
      (show (0 : ℤ) ≤ 2*2^bits-1 by omega)
    nlinarith only [h,hRoot]
  have hBitsWord : (bits : ℤ) ≤ lim.word := by change powers+bits ≤ lim.space at hspace; omega
  have hPowerBound (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    exact (by exact_mod_cast h : ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans hBitsPower
  apply Meets.of_body he
  unfold fullFoldBlockWidthBody fullFoldBlockWidthTime
  have hpRun := fullFoldPower_meets (d := d+1) (μ := μ) hp hn hTargetWord hNumWord
  light_call hpRun with r mem hp'
  obtain ⟨hpRet,hpMem⟩ := hp'
  subst r
  subst mem
  have hbRun := blockBits_meets (d := d+1) (μ := μ) hb hBitsPower hBitsWord
  light_call hbRun using target with b mem hb'
  obtain ⟨hbRet,hbMem⟩ := hb'
  subst b
  subst mem
  have htRun := powTable_meets (d := d+1) (μ := μ) ht hw hspace hPowerBound
  light_call htRun using bits,target with unused mem ht'
  have hrRun := cutoffRoot_meets (d := d+1) hr hc (by omega) hPos hden ht'.1
    hspace hw hDenWord hRoot
  exact Ends.callTo hrRun (fun _ _ ⟨hRet,rfl⟩ => ⟨hRet,ht'.2⟩) (by light_side [target,bits,Nat.cast_pow])
    (by omega) (by light_time [target,bits])


/-- Compute the divisibility cutoff for a dyadic sieve window. The
binary logarithms stay in registers and division reuses the native routine. -/
def fullFoldGapCutoffBody (pLog pDiv : ℕ) : Stmt :=
  .call pLog [v 0] 6 ;;
  .call pLog [v 1] 7 ;;
  .call pDiv [v 6,v 7,v 2,v 3,v 4,v 5] 0

theorem fullFoldGapCutoff_meets {lim : Limits} {P : Program}
    {d entry pLog pDiv pMod pQuot gap exponent fr powers bits tmp V : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hl : P[pLog]? = some log2Body)
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hDepth : d+1 < lim.depth) (hSmall : (3 : ℤ) ≤ lim.word)
    (hPre : Emod.Pre lim exponent V fr) (hGap : Nat.log 2 gap ≤ V)
    (hGapWord : ((2*gap+2 : ℕ) : ℤ) ≤ lim.word)
    (hFloorWord : ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hBits : Nat.log (2^exponent) gap < 2^bits)
    (hWord : (exponent : ℤ)*(2 : ℤ)^bits ≤ lim.word)
    (hPowers : Seg μ powers (powList 2 bits)) (hPowerEnd : powers+bits ≤ fr)
    (hTmp : tmp < fr) :
    Meets lim P entry d [gap,((2^exponent : ℕ) : ℤ),fr,powers,bits,tmp] μ
      (log2Time gap+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 gap) exponent bits+40)
      (fun ret out => ret = (Nat.log (2^exponent) gap : ℤ) ∧
        ∀ i < fr, i ≠ tmp → out i = μ i) := by
  have hEq := Nat.log_pow_left 2 exponent gap
  have hExp : Nat.log 2 (2^exponent) = exponent := Nat.log_pow (by decide) _
  have hg := log2_meets (d := d+1) hl μ hGapWord
  have hf := log2_meets (d := d+1) hl μ hFloorWord
  have hq := selectorNatDivmod_meets (d := d+1) hDiv hMod hQuot (by omega)
    hPre hGap (by rwa [hEq] at hBits) hWord hPowers hPowerEnd hTmp
  apply Meets.of_body he
  unfold fullFoldGapCutoffBody
  light_call hg with gapLog mem hg'
  obtain ⟨hr,hm⟩ := hg'
  subst gapLog
  subst mem
  light_call hf with floorLog mem hf'
  obtain ⟨hr,hm⟩ := hf'
  subst floorLog
  subst mem
  exact Ends.callTo hq (fun _ _ ⟨hRet,_,hKeep⟩ => ⟨by rwa [hEq],hKeep⟩)
    (by light_side [hExp]) (by omega) (by light_time)


/-- Compute and serialize the width, cutoff guard, and dyadic window. -/
def fullFoldSieveParametersBody (pWidth pGuard pCeil : ℕ) : Stmt :=
  .call pWidth [v 0,v 1,v 2,v 3] 9 ;;
  .call pGuard [v 4,v 5,v 9,v 6,v 3,v 7] 10 ;;
  .call pCeil [v 10] 11 ;;
  .store (v 8) (v 9) ;;
  .store (v 8 +' k 1) (v 10) ;;
  .store (v 8 +' k 2) (v 11) ;;
  .set 0 (k 0)

theorem fullFoldSieveParameters_meets {lim : Limits} {P : Program}
    {d entry pWidth pGuard pCeil n num den powers threshold gap rounds inflation dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [n,num,den,powers,threshold,gap,rounds,inflation], (i : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hWidths : let block := rationalPowerBlockSize n num den
      let guard := scheduleCutoffGuard threshold inflation gap block rounds
      (block : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧
      (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hWidth : Meets lim P pWidth (d+1) [n,num,den,powers] μ (fullFoldBlockWidthTime n num den)
      (fun ret out => ret = (rationalPowerBlockSize n num den : ℤ) ∧
        SameOutside μ out powers (Nat.size (n^num))))
    (hGuard : ∀ mem, SameOutside μ mem powers (Nat.size (n^num)) →
      let block := rationalPowerBlockSize n num den
      Meets lim P pGuard (d+1) [threshold,gap,block,rounds,powers,inflation] mem
        (scheduleCutoffGuardTime gap block rounds) (fun ret out =>
          ret = (scheduleCutoffGuard threshold inflation gap block rounds : ℤ) ∧
          SameOutside mem out powers (Nat.size (4*block)))) :
    let block := rationalPowerBlockSize n num den
    let guard := scheduleCutoffGuard threshold inflation gap block rounds
    let floor := 2^Nat.clog 2 guard
    Meets lim P entry d [n,num,den,powers,threshold,gap,rounds,inflation,dst] μ
      (fullFoldBlockWidthTime n num den+scheduleCutoffGuardTime gap block rounds+
        dyadicCeilTime guard+100) fun ret out =>
      ret = 0 ∧ Seg out dst [block,guard,(floor : ℕ)] ∧
      ∀ i, Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i →
        Outside dst 3 i → out i = μ i := by
  dsimp only at hWidths ⊢
  let block := rationalPowerBlockSize n num den
  let guard := scheduleCutoffGuard threshold inflation gap block rounds
  let floor : ℕ := 2^Nat.clog 2 guard
  obtain ⟨hBlock,hGWord,hFloor⟩ := hWidths
  have hN := hArgs n (by simp)
  have hNum := hArgs num (by simp)
  have hDen := hArgs den (by simp)
  have hThreshold := hArgs threshold (by simp)
  have hGap := hArgs gap (by simp)
  have hRounds := hArgs rounds (by simp)
  have hInflation := hArgs inflation (by simp)
  have hPowPtr := hArgs powers (by simp)
  apply Meets.of_body he
  unfold fullFoldSieveParametersBody
  light_call hWidth using block,guard with bw mem hW
  obtain ⟨hBw,hKeep⟩ := hW
  subst bw
  have hGuardRun := hGuard mem hKeep
  light_call hGuardRun using block,guard with g mid hG
  obtain ⟨hGVal,hGKeep⟩ := hG
  subst g
  have hCeilRun := dyadicCeil_meets (d := d+1) (μ := mid) hceil hFloor
  light_call hCeilRun using block,guard with f ready hF
  obtain ⟨hFVal,hFMem⟩ := hF
  subst f
  subst ready
  light_store dst (block : ℤ) using block
  light_store (dst+1) (guard : ℤ) using block,guard
  light_store (dst+2) (floor : ℤ) using block,guard,floor,Nat.cast_pow
  refine Ends.setTo 0 ⟨rfl,?_,?_⟩ (by light_side) (by light_time [block,guard])
  · intro j hj
    have hj' : j < 3 := hj
    interval_cases j <;> simp [block,guard,floor]
  · intro i hp hd
    change Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i at hp
    have hp₁ : Outside powers (Nat.size (n^num)) i := by
      unfold Outside at *
      omega
    have hp₂ : Outside powers (Nat.size (4*block)) i := by
      unfold Outside at *
      omega
    have hEq := (hGKeep i hp₂).trans (hKeep i hp₁)
    unfold Outside at hd
    simpa only [Function.update_of_ne (by omega : i ≠ dst+2),
      Function.update_of_ne (by omega : i ≠ dst+1),Function.update_of_ne (by omega : i ≠ dst)]
      using hEq

/-- Instantiate both parameter calls with their verified native bodies. -/
theorem fullFoldSieveParameters_native_meets {lim : Limits} {P : Program}
    {d entry pWidth pGuard pCeil pPower pBits pTable pRoot pCapped n num den powers threshold gap rounds inflation dst : ℕ}
    {μ : ℕ → ℤ}
    (he : P[entry]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hceil : P[pCeil]? = some dyadicCeilBody)
    (hwidth : P[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hguard : P[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody) (hdepth : d+2 < lim.depth)
    (hn : 1 ≤ n) (hden : 0 < den) (hrPos : 0 < rounds)
    (hspace : powers+Nat.size (n^num) ≤ lim.space)
    (hRootWord : ((n^num : ℕ) : ℤ)*(2*2^Nat.size (n^num)) ≤ lim.word)
    (hFour : 4 ≤ lim.word) (hGapWord : (2 : ℤ)^Nat.size gap ≤ lim.word)
    (hGapBitsWord : (Nat.size gap : ℤ) ≤ lim.word)
    (hBounds : let block := rationalPowerBlockSize n num den
      powers+Nat.size (4*block) ≤ lim.space ∧
      ((4*block : ℕ) : ℤ)*(2*2^Nat.size (4*block)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation gap*rationalPowerBlockSize (4*block) 1 rounds : ℕ) : ℤ)
        ≤ lim.word)
    (hArgs : ∀ i ∈ [n,num,den,powers,threshold,gap,rounds,inflation], (i : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hTwo : 2 ≤ lim.word)
    (hFloor : let block := rationalPowerBlockSize n num den
      let guard := scheduleCutoffGuard threshold inflation gap block rounds
      (2 : ℤ)^Nat.clog 2 guard ≤ lim.word) :
    let block := rationalPowerBlockSize n num den
    let guard := scheduleCutoffGuard threshold inflation gap block rounds
    let floor := 2^Nat.clog 2 guard
    Meets lim P entry d [n,num,den,powers,threshold,gap,rounds,inflation,dst] μ
      (fullFoldBlockWidthTime n num den+scheduleCutoffGuardTime gap block rounds+
        dyadicCeilTime guard+100) fun ret out =>
      ret = 0 ∧ Seg out dst [block,guard,(floor : ℕ)] ∧
      ∀ i, Outside powers (max (Nat.size (n^num)) (Nat.size (4*block))) i →
        Outside dst 3 i → out i = μ i := by
  obtain ⟨hGuardSpace,hGuardWord,hProduct⟩ := hBounds
  let block := rationalPowerBlockSize n num den
  let guard := scheduleCutoffGuard threshold inflation gap block rounds
  have hGuard : (guard : ℤ) ≤ lim.word := by
    have h := Nat.le_pow_clog (b := 2) (by decide) guard
    exact (by exact_mod_cast h : (guard : ℤ) ≤ (2 : ℤ)^Nat.clog 2 guard).trans hFloor
  have hBlock : (block : ℤ) ≤ lim.word := by
    change ((4*block : ℕ) : ℤ)*(2*2^Nat.size (4*block)) ≤ lim.word at hGuardWord
    have hPow : (1 : ℤ) ≤ 2^Nat.size (4*block) := one_le_pow₀ (by norm_num)
    have h := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 2*2^Nat.size (4*block) by omega)
      (show (0 : ℤ) ≤ ((4*block : ℕ) : ℤ) by positivity)
    rw [mul_one] at h
    push_cast at h hGuardWord
    omega
  refine fullFoldSieveParameters_meets he hceil (by omega) hArgs hDst hw hTwo
    ⟨hBlock,hGuard,hFloor⟩ ?_ ?_
  · exact fullFoldBlockWidth_meets hwidth hp hb ht hr hc (by omega) hn hden
      (hArgs num (by simp)) (hArgs den (by simp)) (hArgs n (by simp)) hspace hw hRootWord
  · intro mem _
    exact scheduleCutoffGuard_meets hguard hb ht hr hc (by omega) (Nat.succ_pos _) hrPos
      hGuardSpace hw (hArgs rounds (by simp)) hFour hGuardWord hGapWord hGapBitsWord hProduct

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp.WordRam

def oracleLightWidthGuard (power n U s modulus : ℕ) : ℕ :=
  (n+U+s+modulus+128)^power

/-- The raw oracle reads this header at virtual cells 83 through 88.
The two preceding words are reserved for the selector dispatcher. -/
def oracleLightHeaderWords (x : OracleInst) : List ℤ :=
  [x.n,x.U,x.s,x.p,((x.n*x.n : ℕ) : ℤ),x.len]

/-- The addresses initialized by the entry before starting the kernel. -/
def oracleLightInputCells (x : OracleInst) : Set ℤ :=
  {z | ∃ i < (oracleLightHeaderWords x).length, z = 83+(i : ℤ)} ∪
  {z | ∃ i < x.AB.length, z = 128+(i : ℤ)} ∪
  {z | ∃ i < x.BC.length, z = 128+(x.n*x.n : ℕ)+(i : ℤ)} ∪
  {z | ∃ i < x.AC.length, z = 128+2*(x.n*x.n : ℕ)+(i : ℤ)}


def oracleLightHeaderBody : Stmt :=
  .store (v 0 +' k 83) (v 1) ;;
  .store (v 0 +' k 84) (v 2) ;;
  .store (v 0 +' k 85) (v 3) ;;
  .store (v 0 +' k 86) (v 4) ;;
  .store (v 0 +' k 87) (v 5) ;;
  .store (v 0 +' k 88) (v 6)



/-- Candidate virtual arena for a fixed raw counting program. Its
positive addresses contain a small header, the three input matrices,
and the output payload. The rest of the arena is scratch. -/
def oracleLightOracleEntryBody (pPower pCeil pDiv pHeader pBridge power exit : ℕ) : Stmt :=
  .call pPower [v 0 +' v 1 +' v 5 +' v 6 +' k 128,k power] 8 ;;
  .call pCeil [v 8] 9 ;;
  .set 10 (k 2 *' v 9) ;;
  .set 11 (v 7 +' v 9) ;;
  .set 12 (v 11 +' v 9) ;;
  .call pDiv [v 0 +' v 5 -' k 1,v 5] 13 ;;
  .set 14 (v 0 *' v 0) ;;
  .set 15 (v 13 *' v 14) ;;
  .call pHeader [v 11,v 0,v 1,v 5,v 6,v 14,v 15] 16 ;;
  .call pBridge [v 2,v 3,v 4,v 14,v 11 +' k 128,v 11,v 12,v 9,v 10,
    k exit,v 11 +' k 128 +' (k 3 *' v 14),v 7,v 15] 0 ;;
  .skip

def oracleLightOracleEntryTime (power n U s modulus bridgeTime : ℕ) : ℕ :=
  20*power+15+dyadicCeilTime (oracleLightWidthGuard power n U s modulus)+
    tDiv (n+s-1) s+bridgeTime+205


/-- Certified raw execution plus arena headroom at the layout selected by
the native oracle entry. The certificate starts after the header write
and the matrix copies. -/
def OracleLightKernelAt (raw : List EndStatement.Instr) (power fuel : ℕ)
    (x : OracleInst) (fr : ℕ) (μ : ℕ → ℤ) (lim : Limits) : Prop :=
  let guard := oracleLightWidthGuard power x.n x.U x.s x.p
  let w := Nat.clog 2 guard+1
  let half : ℕ := 2^(w-1)
  let modulus : ℕ := 2^w
  let bias := fr+half
  let bound := bias+half
  Emod.Pre lim modulus (modulus^2) bound ∧
    128+3*(x.n*x.n)+x.len ≤ half ∧
    (∀ instr ∈ raw, ∀ a ∈ oracleWordLiteralAddresses instr,
      -(half : ℤ) ≤ a ∧ a < (half : ℤ)) ∧
    ∀ ready, Seg ready (bias+83) (oracleLightHeaderWords x) → Kept μ ready fr →
      OracleLightScratchCertificate (w := w) raw x fr (bias+128) bias bound fuel
        ((128+3*(x.n*x.n) : ℕ) : ℤ) ready

/-- Matrix validity needed by the raw kernel, without any assumptions
about the input arrays' original physical addresses. -/
structure OracleLightMatrixData (x : OracleInst) : Prop where
  lenAB : x.AB.length = x.n*x.n
  lenBC : x.BC.length = x.n*x.n
  lenAC : x.AC.length = x.n*x.n
  absAB : ThreeSumApsp.AbsLe x.AB x.U
  absBC : ThreeSumApsp.AbsLe x.BC x.U
  absAC : ThreeSumApsp.AbsLe x.AC x.U

/-- The raw kernel sees only the header and three packed matrices at
entry. Its proof can quantify over arbitrary values at other addresses. -/
def OracleLightRawInput {w : ℕ} (x : OracleInst) (mem : ℤ → BitVec w) : Prop :=
  (∀ i (hi : i < (oracleLightHeaderWords x).length),
    (mem (83+(i : ℤ))).toInt = (oracleLightHeaderWords x)[i]) ∧
  (∀ i (hi : i < x.AB.length), (mem (128+(i : ℤ))).toInt = x.AB[i]) ∧
  (∀ i (hi : i < x.BC.length),
    (mem (128+(x.n*x.n : ℕ)+(i : ℤ))).toInt = x.BC[i]) ∧
  (∀ i (hi : i < x.AC.length),
    (mem (128+2*(x.n*x.n : ℕ)+(i : ℤ))).toInt = x.AC[i])

/-- The standalone execution obligation for the raw counting kernel. -/
def OracleLightRawExecution (raw : List EndStatement.Instr) (x : OracleInst)
    (w fuel : ℕ) : Prop :=
  ∀ before : ℤ → BitVec w, OracleLightRawInput x before →
      ∃ (after : ℤ → BitVec w) (final : Set ℤ),
        EndStatement.exec (raw ++ [.accept]) (fuel+1) 0 before =
          EndStatement.exec (raw ++ [.accept]) 1 raw.length after ∧
        (∀ n ≤ fuel, Steps raw n (⟨0,before⟩ : Cfg w) ⟨raw.length,after⟩ →
          OracleWordInitializationTrace raw n ⟨0,before⟩ (oracleLightInputCells x) final) ∧
        ∀ i, ∀ hi : i < (cntList x.n x.s x.p x.AB x.BC x.AC).length,
          ((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ) ∈ final ∧
          (after (((128+3*(x.n*x.n) : ℕ) : ℤ)+(i : ℤ))).toInt =
            (cntList x.n x.s x.p x.AB x.BC x.AC)[i]



def oracleLightKernelEntryTime (rawLength power fuel : ℕ) (x : OracleInst) : ℕ :=
  let w := Nat.clog 2 (oracleLightWidthGuard power x.n x.U x.s x.p)+1
  oracleLightOracleEntryTime power x.n x.U x.s x.p
    (oracleLightScratchBridgeTime w rawLength fuel (x.n*x.n) x.len)


/-- Resources for the embedding, including the remainder routine's table
after the signed virtual arena. -/
def oracleLightKernelNeed (rawLength power : ℕ) (pars : List ℕ) : Need :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  let modulus := 2^(Nat.clog 2 (oracleLightWidthGuard power n U s p)+1)
  { word := rawLength + power + n+U+2*s+p+128 + (4*modulus^2+4*modulus+16)
    cells := modulus+Nat.log 2 (modulus^2+1)+2
    depth := 6 }




theorem oracleParam_le_prod (pars : List ℕ) (i : ℕ) :
    pars[i]?.getD 0+1 ≤ (pars.map (· + 1)).prod := by
  induction pars generalizing i with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,List.prod_cons]
    cases i with
    | zero =>
      simpa using Nat.le_mul_of_pos_right (p+1)
        (List.prod_pos (by simp))
    | succ i =>
      simpa using (ih i).trans (Nat.le_mul_of_pos_left _ (by omega : 0 < p+1))



/-- Native oracle time as a function of the same four parameters
used by the host's prime schedule. -/
def oracleLightKernelTime (rawLength power : ℕ) (fuel : List ℕ → ℕ)
    (pars : List ℕ) : ℕ :=
  let n := pars[0]?.getD 0
  let U := pars[1]?.getD 0
  let s := pars[2]?.getD 0
  let p := pars[3]?.getD 0
  let w := Nat.clog 2 (oracleLightWidthGuard power n U s p)+1
  let len := (n+s-1)/s*(n*n)
  oracleLightOracleEntryTime power n U s p
    (oracleLightScratchBridgeTime w rawLength (fuel pars) (n*n) len)



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Start from the leaderboard all-edges ABI. Write the three schedule
parameters at the first free words, then pass them to the host launcher. -/
def fullFoldHostEntryBody (pParams pLaunch threshold inflation : ℕ) : Stmt :=
  .call pParams [v 0,k 4460277599590000,k 100000000000000000,v 6 +' k 3,
    k threshold,k 3 *' v 1,k 1000000000000,k inflation,v 6] 7 ;;
  .call pLaunch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 6),M (v 6 +' k 1),M (v 6 +' k 2)] 0

theorem fullFoldHostEntry_meets {lim : Limits} {P : Program}
    {d entry pParams pLaunch fr threshold inflation paramsTime launchTime : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostEntryBody pParams pLaunch threshold inflation))
    (hx : x.Pre μ fr) (hdepth : d < lim.depth)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hSpace : fr+3 ≤ lim.space)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word)
    (hValues : let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hParams :
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pParams (d+1)
        [x.n,4460277599590000,100000000000000000,((fr+3 : ℕ) : ℤ),
          threshold,((3*x.U : ℕ) : ℤ),fullFoldWitnessPrimeRounds,inflation,fr] μ
        paramsTime fun _ mem =>
          Seg mem fr [s,guard,floor] ∧ Kept μ mem fr)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] mem launchTime
        (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d (Light.Sec3.aeTask.args x ++ [(fr : ℤ)]) μ
      (paramsTime+launchTime+70) (Light.Sec3.aeTask.Post x μ fr) := by
  let s := fullFoldWitnessBlock x.n
  let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
  let floor : ℕ := 2^Nat.clog 2 guard
  obtain ⟨hs,hg,hf⟩ := hValues
  have hn := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hT := hArgs threshold (by simp)
  have hI := hArgs inflation (by simp)
  have hab := hx.belowAB
  have hbc := hx.belowBC
  have hac := hx.belowAC
  have hout := hx.belowOut
  apply Meets.of_body he
  change Ends lim P d (fullFoldHostEntryBody pParams pLaunch threshold inflation)
    ⟨frame [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr],μ⟩ _ _
  unfold fullFoldHostEntryBody
  light_call hParams using fullFoldWitnessPrimeRounds,Nat.cast_add,Nat.cast_mul with unused mem hh
  obtain ⟨hSeg,hKeep⟩ := hh
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hKeep }
  have hFloor : (floor : ℤ) ≤ lim.word := by simpa only [floor,Nat.cast_pow,Nat.cast_ofNat] using hf
  have h0 : mem fr = (s : ℤ) := by simpa using hSeg 0 (by change 0 < 3; decide)
  have hRaw0 := hSeg 0 (by change 0 < 3; decide)
  have h1 := hSeg 1 (by change 1 < 3; decide)
  have h2 := hSeg 2 (by change 2 < 3; decide)
  simp only [List.getElem_cons_zero,List.getElem_cons_succ, Nat.add_zero] at hRaw0 h1 h2
  have hAddr : ((fr : ℤ)+2).toNat = fr+2 := by omega
  exact Ends.callTo (hLaunch mem hx') (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKeep i hi.1)⟩)
    (by light_side [h0,hRaw0,h1,h2,hAddr,s,guard,floor,Nat.cast_pow]) hdepth (by light_time)

/-- Instantiate the entry point with the actual native parameter computation. -/
theorem fullFoldHostEntry_nativeParams_meets {lim : Limits} {P : Program}
    {d entry pParams pLaunch pWidth pGuard pCeil pPower pBits pTable pRoot pCapped fr threshold inflation launchTime : ℕ} {μ : ℕ → ℤ}
    (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostEntryBody pParams pLaunch threshold inflation))
    (hParams : P[pParams]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hWidth : P[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hGuard : P[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hCeil : P[pCeil]? = some dyadicCeilBody)
    (hp : P[pPower]? = some fullFoldPowerBody) (hb : P[pBits]? = some blockBitsBody)
    (ht : P[pTable]? = some powTableBody) (hr : P[pRoot]? = some (cutoffRootBody pCapped))
    (hc : P[pCapped]? = some cappedPowerBody)
    (hx : x.Pre μ fr) (hdepth : d+3 < lim.depth)
    (hWord : (lim.space : ℤ) ≤ lim.word) (hSpace : fr+3 ≤ lim.space)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word)
    (hValues : let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word)
    (hBounds : let target := x.n^4460277599590000
      let s := fullFoldWitnessBlock x.n
      fr+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      fr+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] mem launchTime
        (Light.Sec3.aeTask.Post x mem fr)) :
    let s := fullFoldWitnessBlock x.n
    let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
    let paramsTime := fullFoldBlockWidthTime x.n 4460277599590000 100000000000000000+
      scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime guard+100
    Meets lim P entry d (Light.Sec3.aeTask.args x ++ [(fr : ℤ)]) μ
      (paramsTime+launchTime+70) (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only
  obtain ⟨hTargetSpace,hTarget,hGap,hGapBits,hBlockSpace,hBlock,hProduct⟩ := hBounds
  have hArgs' : ∀ i ∈ [x.n,4460277599590000,100000000000000000,fr+3,threshold,
      3*x.U,fullFoldWitnessPrimeRounds,inflation], (i : ℤ) ≤ lim.word := by
    have hN := hArgs x.n (by simp)
    have hU := hArgs (3*x.U) (by simp)
    have hT := hArgs threshold (by simp)
    have hI := hArgs inflation (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fullFoldWitnessPrimeRounds,Nat.cast_ofNat,Nat.cast_add] at * <;> omega
  have hSetup := fullFoldSieveParameters_native_meets (d := d+1) (μ := μ)
    hParams hCeil hWidth hGuard hp hb ht hr hc (by omega) hx.n_pos
    (by decide : 0 < 100000000000000000) (by decide : 0 < fullFoldWitnessPrimeRounds)
    hTargetSpace hTarget (by omega) hGap hGapBits
    ⟨hBlockSpace,hBlock,hProduct⟩ hArgs' hSpace hWord (by omega) hValues.2.2
  refine fullFoldHostEntry_meets x he hx (by omega) hWord hSpace hConst hArgs hValues
    (hSetup.mono le_rfl ?_) hLaunch
  rintro _ mem ⟨_,hSeg,hFrame⟩
  exact ⟨hSeg,fun i hi => hFrame i (Or.inl (by omega)) (Or.inl hi)⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp

/-- Compute the block count and cutoff with a shared binary table, then
reclaim the table and remainder scratch for the host arena. -/
def fullFoldHostLaunchBody (pDiv pCutoff pArena : ℕ) : Stmt :=
  .call pDiv [v 0 +' (v 7 -' k 1),v 7,v 10,v 11,v 12,v 6] 13 ;;
  .call pCutoff [k 3 *' v 1,v 9,v 10,v 11,v 12,v 6] 14 ;;
  .store (v 6) (v 14) ;;
  .call pArena [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 13,v 8,v 9,v 9,k 999999999999] 0

theorem fullFoldHostLaunch_meets {lim : Limits} {P : Program}
    {d entry pDiv pCutoff pArena fr s guard floor free powers bits divTime cutTime arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [x.n+(s-1),3*x.U,s,guard,floor,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word)
    (hOne : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hFree : free ≤ lim.space) (hPowers : fr < powers) (hFit : powers+bits ≤ free)
    (hSeg : Seg μ powers (powList 2 bits))
    (hDiv : Meets lim P pDiv (d+1) [((x.n+(s-1) : ℕ) : ℤ),s,free,powers,bits,fr] μ divTime
      (fun ret out => ret = (((x.n+(s-1))/s : ℕ) : ℤ) ∧
        ∀ i < free, i ≠ fr → out i = μ i))
    (hCut : ∀ mem, Seg mem powers (powList 2 bits) →
      Meets lim P pCutoff (d+1) [((3*x.U : ℕ) : ℤ),floor,free,powers,bits,fr]
        mem cutTime (fun ret out => ret = (Nat.log floor (3*x.U) : ℤ) ∧
          ∀ i < free, i ≠ fr → out i = mem i))
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log floor (3*x.U) : ℤ) →
      Meets lim P pArena (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,floor,floor,
          fullFoldWitnessGreedyRounds] mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,free,powers,bits] μ
      (divTime+cutTime+arenaTime+100) (Light.Sec3.aeTask.Post x μ fr) := by
  let rank := x.n+(s-1)
  let gap := 3*x.U
  let cutoff := Nat.log floor gap
  have hCutLe : cutoff ≤ gap := Nat.log_le_self _ _
  have hBlocks : rank/s ≤ rank := Nat.div_le_self _ _
  have hN := hArgs (x.n+(s-1)) (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs floor (by simp)
  have hR := hArgs fullFoldWitnessGreedyRounds (by simp)
  have hRounds : (999999999999 : ℤ) ≤ lim.word := by simpa [fullFoldWitnessGreedyRounds,fullFoldWitnessPrimeRounds] using hR
  have hBits := hArgs bits (by simp)
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hOut := hx.belowOut
  have hSub : ((s-1 : ℕ) : ℤ) = (s : ℤ)-1 := by omega
  apply Meets.of_body he
  unfold fullFoldHostLaunchBody
  light_call hDiv using rank,Nat.cast_add,hSub with k mid hk
  obtain ⟨hkRet,hkKeep⟩ := hk
  subst k
  have hPowSeg' : Seg mid powers (powList 2 bits) := by
    apply hSeg.congr
    intro j hj
    rw [length_powList] at hj
    exact hkKeep _ (by omega) (by omega)
  have hCutRun := hCut mid hPowSeg'
  light_call hCutRun using gap,Nat.cast_mul with c ready hc
  obtain ⟨hcRet,hcKeep⟩ := hc
  subst c
  have hKeep : Kept μ ready fr := by
    intro i hi
    exact (hcKeep i (by omega) (by omega)).trans (hkKeep i (by omega) (by omega))
  let finalMem := Function.update ready fr (cutoff : ℤ)
  have hCutCell : finalMem fr = (cutoff : ℤ) := by simp [finalMem]
  have hKeep' : Kept μ finalMem fr := by
    intro i hi
    simpa only [finalMem,Function.update_of_ne (ne_of_lt hi)] using hKeep i hi
  have hx' : x.Pre finalMem fr := { hx with toPre := hx.toPre.keep hKeep' }
  light_store fr (cutoff : ℤ) using cutoff,gap
  exact Ends.callTo (hArena _ hx' hCutCell) (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKeep' i hi.1)⟩)
    (by light_side [fullFoldWitnessGreedyRounds,fullFoldWitnessPrimeRounds,rank]) (by omega) (by light_time)

/-- Supply both quotient calls with their verified native bodies. -/
theorem fullFoldHostLaunch_native_meets {lim : Limits} {P : Program}
    {d entry pDiv pCutoff pArena pLog pMod pQuot fr s guard exponent V free powers bits arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hCut : P[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv)) (hLog : P[pLog]? = some log2Body)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d+2 < lim.depth)
    (hArgs : ∀ i ∈ [x.n+(s-1),3*x.U,s,guard,2^exponent,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word)
    (hOne : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hFree : free ≤ lim.space) (hPowers : fr < powers) (hFit : powers+bits ≤ free)
    (hSeg : Seg μ powers (powList 2 bits))
    (hPreS : Emod.Pre lim s V free) (hPreE : Emod.Pre lim exponent V free)
    (hRank : x.n+(s-1) ≤ V) (hGap : Nat.log 2 (3*x.U) ≤ V)
    (hRankBits : (x.n+(s-1))/s < 2^bits)
    (hCutBits : Nat.log (2^exponent) (3*x.U) < 2^bits)
    (hSWord : (s : ℤ)*2^bits ≤ lim.word) (hEWord : (exponent : ℤ)*2^bits ≤ lim.word)
    (hGapWord : ((2*(3*x.U)+2 : ℕ) : ℤ) ≤ lim.word)
    (hFloorWord : ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log (2^exponent) (3*x.U) : ℤ) →
      Meets lim P pArena (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,((2^exponent : ℕ) : ℤ),((2^exponent : ℕ) : ℤ),
          fullFoldWitnessGreedyRounds] mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,((2^exponent : ℕ) : ℤ),free,powers,bits] μ
      (selectorNatDivmodTime (x.n+(s-1)) s bits+
        (log2Time (3*x.U)+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
        arenaTime+100) (Light.Sec3.aeTask.Post x μ fr) := by
  have hRem : fr < free := by omega
  refine fullFoldHostLaunch_meets x he hx hs (by omega) hArgs hOne hw hFree hPowers hFit hSeg ?_ ?_ hArena
  · exact (selectorNatDivmod_meets hDiv hMod hQuot (by omega) hPreS hRank hRankBits hSWord
      hSeg hFit hRem).mono le_rfl (fun _ _ ⟨hRet,_,hKeep⟩ => ⟨hRet,hKeep⟩)
  · intro mem hm
    exact fullFoldGapCutoff_meets hCut hLog hDiv hMod hQuot (by omega) hOne hPreE hGap
      hGapWord hFloorWord hCutBits hEWord hm hFit hRem


/-- Build the quotient power table after the three parameter words. The
arena can reclaim this scratch once the launcher has consumed the table. -/
def fullFoldHostLaunchPreparedBody (pBits pTable pLaunch : ℕ) : Stmt :=
  .set 10 ((v 0 +' (v 7 -' k 1)) +' k 3 *' v 1) ;;
  .call pBits [v 10] 11 ;;
  .set 12 (v 6 +' k 3) ;;
  .set 13 (v 12 +' v 11) ;;
  .call pTable [v 12,v 11,k 2] 14 ;;
  .call pLaunch [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 13,v 12,v 11] 0

theorem fullFoldHostLaunchPrepared_meets {lim : Limits} {P : Program}
    {d entry pBits pTable pLaunch fr s guard floor launchTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hb : P[pBits]? = some blockBitsBody) (ht : P[pTable]? = some powTableBody)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d < lim.depth)
    (hArgs : ∀ i ∈ [x.n,3*x.U,s,guard,floor], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      fr+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hLaunch : ∀ mem, x.Pre mem fr →
      let bits := Nat.size (x.n+(s-1)+3*x.U)
      Seg mem (fr+3) (powList 2 bits) →
      Meets lim P pLaunch (d+1)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,((fr+3+bits : ℕ) : ℤ),((fr+3 : ℕ) : ℤ),bits]
        mem launchTime (Light.Sec3.aeTask.Post x mem fr)) :
    let target := x.n+(s-1)+3*x.U
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ fr) := by
  let target := x.n+(s-1)+3*x.U
  let bits := Nat.size target
  let powers := fr+3
  let free := powers+bits
  obtain ⟨hSpace,hPow⟩ := hBounds
  change free ≤ lim.space at hSpace
  change (2 : ℤ)^bits ≤ lim.word at hPow
  have hTarget : (target : ℤ) ≤ lim.word :=
    (by exact_mod_cast (Nat.lt_size_self target).le : (target : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hAll (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hj :
      ((2^j : ℕ) : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hN := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs floor (by simp)
  have hAB := hx.belowAB
  have hBC := hx.belowBC
  have hAC := hx.belowAC
  have hOut := hx.belowOut
  have hSub : ((s-1 : ℕ) : ℤ) = (s : ℤ)-1 := by omega
  apply Meets.of_body he
  unfold fullFoldHostLaunchPreparedBody
  light_set (target : ℤ) using target,Nat.cast_add,Nat.cast_mul,hSub
  have hTimeEq : blockBitsTime target = blockBitsTime (x.n+(s-1)+x.U*3) := by
    simp only [target,Nat.mul_comm 3 x.U]
  have hbRun := blockBits_meets (d := d+1) (μ := μ) hb hPow hBits
  light_call hbRun using target,bits,hTimeEq with b mem hh
  obtain ⟨hbRet,hbMem⟩ := hh
  subst b
  subst mem
  light_set (powers : ℤ) using powers,Nat.cast_add
  light_set (free : ℤ) using free,Nat.cast_add
  have htRun := powTable_meets (d := d+1) (μ := μ) ht hw hSpace hAll
  light_call htRun using powers,bits,target with unused mem hh
  obtain ⟨hSeg,hKeep⟩ := hh
  have hKept : Kept μ mem fr := fun i hi => hKeep i (Or.inl (by omega))
  have hx' : x.Pre mem fr := { hx with toPre := hx.toPre.keep hKept }
  have hRun := hLaunch mem hx' hSeg
  change Meets lim P pLaunch (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,floor,free,powers,bits]
    mem launchTime (Light.Sec3.aeTask.Post x mem fr) at hRun
  exact Ends.callTo hRun (fun _ _ ⟨hAnswer,hFrame⟩ =>
    ⟨hAnswer,fun i hi => (hFrame i hi).trans (hKept i hi.1)⟩)
    (by light_side) hdepth (by light_time [target,bits])

/-- The standard launcher supplies its own table and both quotient calls. -/
theorem fullFoldHostLaunchPrepared_native_meets {lim : Limits} {P : Program}
    {d entry pBits pTable pLaunch pDiv pCutoff pArena pLog pMod pQuot V exponent fr s guard arenaTime : ℕ}
    {μ : ℕ → ℤ} (x : Light.Sec3.AEInst)
    (he : P[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hb : P[pBits]? = some blockBitsBody) (ht : P[pTable]? = some powTableBody)
    (hLaunch : P[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : P[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : P[pMod]? = some emodBody) (hQuot : P[pQuot]? = some exactQuotientBody)
    (hCut : P[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv)) (hLog : P[pLog]? = some log2Body)
    (hx : x.Pre μ fr) (hs : 1 ≤ s) (hdepth : d+3 < lim.depth)
    (hArgs : ∀ i ∈ [x.n,3*x.U,s,guard,2^exponent,fullFoldWitnessGreedyRounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      fr+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := fr+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*2^exponent+2 : ℕ) : ℤ) ≤ lim.word)
    (hArena : ∀ mem, x.Pre mem fr → mem fr = (Nat.log (2^exponent) (3*x.U) : ℤ) →
      Meets lim P pArena (d+2)
        [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,((x.n+(s-1))/s : ℕ),guard,
          ((2^exponent : ℕ) : ℤ),((2^exponent : ℕ) : ℤ),fullFoldWitnessGreedyRounds]
        mem arenaTime (Light.Sec3.aeTask.Post x mem fr)) :
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time (2^exponent)+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,fr,s,guard,((2^exponent : ℕ) : ℤ)] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ fr) := by
  dsimp only
  let rank := x.n+(s-1)
  let gap := 3*x.U
  let bits := Nat.size (rank+gap)
  obtain ⟨hSpace,hPow⟩ := hBounds
  obtain ⟨hPreS,hPreE,hRank,hGap,hMulS,hMulE,hGapWord,hFloorWord⟩ := hQuotBounds
  have hSum : rank+gap < 2^bits := Nat.lt_size_self _
  have hN := hArgs x.n (by simp)
  have hU := hArgs (3*x.U) (by simp)
  have hS := hArgs s (by simp)
  have hG := hArgs guard (by simp)
  have hF := hArgs (2^exponent) (by simp)
  have hR := hArgs fullFoldWitnessGreedyRounds (by simp)
  have hArgs' : ∀ i ∈ [x.n,3*x.U,s,guard,2^exponent], (i : ℤ) ≤ lim.word := by
    simpa only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] using
      (show (x.n : ℤ) ≤ lim.word ∧ ((3*x.U : ℕ) : ℤ) ≤ lim.word ∧ (s : ℤ) ≤ lim.word ∧
        (guard : ℤ) ≤ lim.word ∧ ((2^exponent : ℕ) : ℤ) ≤ lim.word from ⟨hN,hU,hS,hG,hF⟩)
  refine fullFoldHostLaunchPrepared_meets x he hb ht hx hs (by omega) hArgs' hThree hw ⟨hSpace,hPow⟩ ?_
  dsimp only
  intro mem hx' hSeg
  have hRankWord : (rank : ℤ) ≤ lim.word :=
    (by exact_mod_cast (show rank ≤ 2^bits by omega) : (rank : ℤ) ≤ (2 : ℤ)^bits).trans hPow
  have hBitsWord : (bits : ℤ) ≤ lim.word := by change fr+3+bits ≤ lim.space at hSpace; omega
  have hCall : ∀ i ∈ [rank,gap,s,guard,2^exponent,fullFoldWitnessGreedyRounds,bits],
      (i : ℤ) ≤ lim.word := by
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨hRankWord,hU,hS,hG,hF,hR,hBitsWord⟩
  refine fullFoldHostLaunch_native_meets x hLaunch hDiv hMod hQuot hCut hLog hx' hs (by omega)
    hCall hThree hw hSpace (by omega) le_rfl hSeg hPreS hPreE hRank hGap ?_ ?_
    hMulS hMulE hGapWord hFloorWord hArena
  · exact (Nat.div_le_self _ _).trans_lt (by omega : rank < 2^bits)
  · exact (Nat.log_le_self _ _).trans_lt (by omega : gap < 2^bits)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Launch the verified all-edges host with native scratch and quotient setup. -/
theorem fullFoldPreparedHost_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pLaunch pTable pDiv pCutoff pArena pLog pMod pQuot V exponent pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (htablePow : (P₀ ++ R)[pTable]? = some powTableBody)
    (hLaunch : (P₀ ++ R)[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : (P₀ ++ R)[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : (P₀ ++ R)[pMod]? = some emodBody) (hQuot : (P₀ ++ R)[pQuot]? = some exactQuotientBody)
    (hCut : (P₀ ++ R)[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hLog : (P₀ ++ R)[pLog]? = some log2Body)
    (hArena : (P₀ ++ R)[pArena]? = some (fullFoldHostArenaBody pArenaHost))
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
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
    (hdepth : d+13 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+11))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+13))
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
    let arenaTime := (blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+
      (Nat.log 2 len+1)*(stageTime+70)+115)+45+copyTime (x.n*x.n)+60)+250
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    Meets lim (P₀ ++ R) entry d [x.n,x.U,x.ab,x.bc,x.ac,x.out,frame,s,initGuard,floor] μ
      (blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst cutoff
  subst rounds
  subst floor
  dsimp only
  refine fullFoldHostLaunchPrepared_native_meets x hentry hbits htablePow hLaunch hDiv hMod hQuot
    hCut hLog hxFrame hs (by omega) hScalar hThree hwords hBounds hQuotBounds ?_
  intro mem hx hCell
  have hBlockEq : blocks = (x.n+(s-1))/s := by
    rw [hBlocks,show x.n+s-1 = x.n+(s-1) by omega]
  have hCutWord : (Nat.log (2^exponent) (3*x.U) : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr (Nat.log_le_self _ _)).trans (hScalar _ (by simp))
  have hArgs : ∀ i ∈ [x.n,x.U,x.ab,x.bc,x.ac,x.out,s,blocks,initGuard,fullFoldWitnessGreedyRounds],
      (i : ℤ) ≤ lim.word := by
    have hn := hScalar x.n (by simp)
    have hu := hScalar (3*x.U) (by simp)
    have hS := hScalar s (by simp)
    have hGuard := hScalar initGuard (by simp)
    have hRounds := hScalar fullFoldWitnessGreedyRounds (by simp)
    have hab := hx.belowAB
    have hbc := hx.belowBC
    have hac := hx.belowAC
    have hout := hx.belowOut
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    intro i hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [← hBlockEq]
  exact fullFoldHostArena_of_oracle x hBlocks hArena hCell hCutWord hArgs hSpace hhostEntry hcopy
    hauto hbits hhost hstateInit hstateFill hOuterLoop hOuterStage hx hMax hSize hInitialized hinit
    hceil hsieveInit hsieve hfilter hfill hfloorEq hsize hlive hQword hstage hfinish hloop hroundEntry
    hTrialScan hrow haggr hchoose hargmin hselect herase hQeq hprimeWord hscoreWord haggrWord hTick
    hcert hscan hmin hclass horacle (by omega) hs hsN hneedRound hneedWin hneedTrial htime hwords
    htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough huEntry hmEntry hpEntry hmBlock
    hpBlock hblocks

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Run all native host stages from the standard all-edges task ABI. -/
theorem fullFoldNativeEntry_of_oracle {P₀ R : Program} {lim : Limits}
    {entry pPrepared pParams pWidth pGuard pPower pRoot pCapped threshold inflation pLaunch pTable pDiv pCutoff pArena pLog pMod pQuot V exponent pArenaHost pAuto pCopy pBits pHost pStateInit pStateFill pOuterLoop pOuterStage pInitialized pInit pCeil pSieveInit pSieve pFilter pFill initGuard pStage pUpdate pMark pPrune pMarkBlock pPruneBlock pLoop pRound pTrialScan pRow pChoose pArgmin pSelect pErase pAggr pFinish pOracle pCert pScan pMin pClassify d s cutoff
      time roundTime blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hentry : (P₀ ++ R)[entry]? = some (fullFoldHostEntryBody pParams pPrepared threshold inflation))
    (hPrepared : (P₀ ++ R)[pPrepared]? = some (fullFoldHostLaunchPreparedBody pBits pTable pLaunch))
    (hParams : (P₀ ++ R)[pParams]? = some (fullFoldSieveParametersBody pWidth pGuard pCeil))
    (hWidth : (P₀ ++ R)[pWidth]? = some (fullFoldBlockWidthBody pPower pBits pTable pRoot))
    (hGuard : (P₀ ++ R)[pGuard]? = some (scheduleCutoffGuardBody pBits pTable pRoot))
    (hPower : (P₀ ++ R)[pPower]? = some fullFoldPowerBody)
    (hRoot : (P₀ ++ R)[pRoot]? = some (cutoffRootBody pCapped))
    (hCapped : (P₀ ++ R)[pCapped]? = some cappedPowerBody)
    (hsEq : s = fullFoldWitnessBlock x.n)
    (hGuardEq : initGuard = scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds)
    (hExpEq : exponent = Nat.clog 2 initGuard)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hParamBounds : let target := x.n^4460277599590000
      frame+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (htablePow : (P₀ ++ R)[pTable]? = some powTableBody)
    (hLaunch : (P₀ ++ R)[pLaunch]? = some (fullFoldHostLaunchBody pDiv pCutoff pArena))
    (hDiv : (P₀ ++ R)[pDiv]? = some (selectorNatDivmodBody pMod pQuot))
    (hMod : (P₀ ++ R)[pMod]? = some emodBody) (hQuot : (P₀ ++ R)[pQuot]? = some exactQuotientBody)
    (hCut : (P₀ ++ R)[pCutoff]? = some (fullFoldGapCutoffBody pLog pDiv))
    (hLog : (P₀ ++ R)[pLog]? = some log2Body)
    (hArena : (P₀ ++ R)[pArena]? = some (fullFoldHostArenaBody pArenaHost))
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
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
    (hdepth : d+14 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+15))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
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
    let arenaTime := (blockBitsTime len+(fillTime len+fillTime (x.n*x.n)+
      (Nat.log 2 len+1)*(stageTime+70)+115)+45+copyTime (x.n*x.n)+60)+250
    let target := x.n+(s-1)+3*x.U
    let bits := Nat.size target
    let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
      (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
      arenaTime+100
    let paramsTime := fullFoldBlockWidthTime x.n 4460277599590000 100000000000000000+
      scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime initGuard+100
    Meets lim (P₀ ++ R) entry d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (paramsTime+(blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)+70)
      (Light.Sec3.aeTask.Post x μ frame) := by
  subst exponent
  subst initGuard
  subst s
  subst floor
  dsimp only
  have hParamArgs : ∀ i ∈ [x.n,3*x.U,threshold,inflation], (i : ℤ) ≤ lim.word := by
    have hn := hScalar x.n (by simp)
    have hu := hScalar (3*x.U) (by simp)
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    exact ⟨hn,hu,hThreshold,hInflation⟩
  have hParamWords :
      let s := fullFoldWitnessBlock x.n
      let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
      (s : ℤ) ≤ lim.word ∧ (guard : ℤ) ≤ lim.word ∧ (2 : ℤ)^Nat.clog 2 guard ≤ lim.word := by
    dsimp only
    refine ⟨hScalar _ (by simp),hScalar _ (by simp),?_⟩
    exact_mod_cast hScalar _ (by simp : 2^Nat.clog 2 (scheduleCutoffGuard threshold inflation
      (3*x.U) (fullFoldWitnessBlock x.n) fullFoldWitnessPrimeRounds) ∈ _)
  have hParamSpace : frame+3 ≤ lim.space := (Nat.le_add_right ..).trans hParamBounds.1
  refine fullFoldHostEntry_nativeParams_meets x hentry hParams hWidth hGuard hceil hPower hbits
    htablePow hRoot hCapped hxFrame (by omega) hwords hParamSpace hConst hParamArgs
    hParamWords hParamBounds ?_
  dsimp only
  intro mem hx
  exact fullFoldPreparedHost_of_oracle x hBlocks hPrepared htablePow hLaunch hDiv hMod hQuot
    hCut hLog hArena hCutEq hRoundEq rfl hScalar hThree hBounds hQuotBounds hSpace hhostEntry
    hcopy hauto hbits hhost hstateInit hstateFill hOuterLoop hOuterStage hx hMax hSize hInitialized
    hinit hceil hsieveInit hsieve hfilter hfill rfl hsize hlive hQword hstage hfinish hloop
    hroundEntry hTrialScan hrow haggr hchoose hargmin hselect herase hQeq hprimeWord hscoreWord
    haggrWord hTick hcert hscan hmin hclass horacle (by omega) hs hsN hneedRound hneedWin
    hneedTrial htime hwords htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough
    huEntry hmEntry hpEntry hmBlock hpBlock hblocks

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2

/-- In reverse degree order, both binomial arguments increase by one and
the sign alternates from +1. The Pascal buffer is shared by all degrees. -/
def selectorLowResidualWeightsBody (pBinom : ℕ) : Stmt :=
  .set 4 (k 1) ;;
  .for 5 (v 2)
    (.call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
      .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
      .set 4 (k 0 -' v 4)) ;;
  .set 0 (k 0)

def selectorLowResidualWeightsTime (sites cutoff : ℕ) : ℕ :=
  cutoff*(30*(sites+1)^2+65)+25

private theorem lowResidualWeight_searchOrder {sites cutoff j : ℕ} (hc : cutoff ≤ sites) (hj : j < cutoff) :
    lowRunResidualWeight sites (cutoff-1-j) cutoff =
      (-1 : ℤ)^j*((sites-cutoff+j).choose j : ℕ) := by
  unfold lowRunResidualWeight
  rw [show cutoff-(cutoff-1-j)-1 = j by omega,
    show sites-(cutoff-1-j)-1 = sites-cutoff+j by omega]

theorem selectorLowResidualWeights_meets
    {lim : Limits} {P : Program} {d entry pBinom weights sites cutoff pas : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (selectorLowResidualWeightsBody pBinom))
    (hb : P[pBinom]? = some binomBody)
    (std : Std lim) (hdepth : d < lim.depth) (hc : cutoff ≤ sites)
    (hWeights : weights+cutoff ≤ lim.space)
    (hPas : pas+(sites+2) ≤ lim.space)
    (hSep : Apart weights cutoff pas (sites+2))
    (hWord : ((2^sites : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [weights,sites,cutoff,pas] μ (selectorLowResidualWeightsTime sites cutoff)
      (fun _ mem => (∀ j < cutoff, mem (weights+j) = lowRunResidualWeight sites j cutoff) ∧
        SameOutside2 μ mem weights cutoff pas (sites+2)) := by
  apply Meets.of_body he
  have hspace := std.space_le
  have hconst := std.const_le
  let b := 30*(sites+1)^2
  let sign (j : ℕ) : ℤ := (-1)^j
  let Inv (j : ℕ) (σ : State) : Prop :=
    ∃ (ret : ℤ) (mem : ℕ → ℤ),
      σ = ⟨frame [weights,sites,cutoff,pas,sign j,j,ret],mem⟩ ∧
      (∀ i < j, mem (weights+(cutoff-1-i)) = lowRunResidualWeight sites (cutoff-1-i) cutoff) ∧
      SameOutside2 μ mem weights cutoff pas (sites+2)
  have hsignAbs (j : ℕ) : |sign j| = 1 := by simp [sign,abs_pow]
  have hSitesW : (sites : ℤ) ≤ lim.word := by omega
  have hCutW : (cutoff : ℤ) ≤ lim.word := by omega
  unfold selectorLowResidualWeightsBody selectorLowResidualWeightsTime
  light_set (1 : ℤ) using b
  have hloop :
      Ends lim P d (.for 5 (v 2)
        (.call pBinom [v 1 -' v 2 +' v 5,v 5,v 3] 6 ;;
          .store (v 0 +' (v 2 -' k 1 -' v 5)) (v 4 *' v 6) ;;
          .set 4 (k 0 -' v 4)))
        ⟨frame [weights,sites,cutoff,pas,1],μ⟩ (cutoff*(b+65)+6) (Inv cutoff) := by
    refine Ends.for Inv cutoff (b+55) ?_ ?_ ?_ ?_ hCutW ?_
    · refine ⟨0,μ,?_,by simp,SameOutside2.refl⟩
      simp only [update_frame_setLocal]
      simpa [sign,setLocal] using congrArg (fun loc => State.mk loc μ)
        (frame_append_zeros [↑weights,↑sites,↑cutoff,↑pas,(1 : ℤ),0] 1).symm
    · intro j σ hj _ hInv
      obtain ⟨ret,mem,rfl,hValues,hKeep⟩ := hInv
      let L := sites-cutoff+j
      let off := cutoff-1-j
      have hL : L ≤ sites := by dsimp [L]; omega
      have hL2 : ((2^L : ℕ) : ℤ) ≤ lim.word :=
        (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hL :
          ((2^L : ℕ) : ℤ) ≤ ((2^sites : ℕ) : ℤ)).trans hWord
      have hPas' : pas+(L+2) ≤ lim.space := by omega
      have hjL : j ≤ L := Nat.le_add_left _ _
      have hCall : Meets lim P pBinom (d+1) [L,j,pas] mem (30*(L+1)^2)
          (fun result out => result = (L.choose j : ℕ) ∧ SameOutside mem out pas (L+2)) :=
        Meets.of_body hb (binom_spec (μ := mem) (L := L) (m := j)
        (pas := pas) (d := d+1) std hPas' hjL hL2)
      have hCallTime : 30*(L+1)^2 ≤ b := by
        unfold b
        exact Nat.mul_le_mul_left 30 (Nat.pow_le_pow_left (by omega) _)
      have hLCast : (L : ℤ) = (sites : ℤ)-cutoff+j := by simp [L,Nat.cast_sub hc]
      have hOffCast : (off : ℤ) = (cutoff : ℤ)-1-j := by
        have hc1 : 1 ≤ cutoff := by omega
        have hj' : j ≤ cutoff-1 := by omega
        simp only [off,Nat.cast_sub hc1,Nat.cast_sub hj',Nat.cast_one]
      have hsW := abs_le.mp (hsignAbs j).le
      have hnext : sign (j+1) = -sign j := by simp [sign,pow_succ]
      have hNextW := abs_le.mp (hsignAbs (j+1)).le
      light_call hCall using hLCast,hCallTime,b with result out hPost
      obtain ⟨hResult,hKeepOut⟩ := hPost
      have hResult' : result = ((L.choose j : ℕ) : ℤ) := hResult
      have hResultW : result ≤ lim.word := by
        rw [hResult']
        exact (by exact_mod_cast Nat.choose_le_two_pow L j :
          ((L.choose j : ℕ) : ℤ) ≤ ((2^L : ℕ) : ℤ)).trans hL2
      have hResult0 : 0 ≤ result := by rw [hResult']; positivity
      have hMul : |sign j*result| ≤ lim.word := by
        rw [abs_mul,hsignAbs,one_mul,abs_of_nonneg hResult0]
        exact hResultW
      have hMulW := abs_le.mp hMul
      have hWordEq : sign j*result = lowRunResidualWeight sites off cutoff := by
        rw [hResult',lowResidualWeight_searchOrder hc hj]
      have hOffLt : off < cutoff := by dsimp [off]; omega
      light_store (weights+off) (sign j*result) using hOffCast,Nat.cast_add,hCallTime,b
      light_set (sign (j+1)) using hnext,hCallTime,b
      refine ⟨rfl, result, Function.update out (weights+off) (sign j*result), ?_, ?_, ?_⟩
      · simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · intro i hi
        by_cases hEq : i=j
        · subst i
          rw [show cutoff-1-j = off from rfl,Function.update_self,hWordEq]
        · have hOutside : Outside pas (L+2) (weights+(cutoff-1-i)) := by
            unfold Outside Apart at *
            omega
          rw [Function.update_of_ne (by dsimp [off]; omega),hKeepOut _ hOutside,hValues _ (by omega)]
      · intro i hi
        obtain ⟨hW,hP⟩ := hi
        rw [Function.update_of_ne (by unfold Outside at hW; omega),
          hKeepOut _ (by unfold Outside at *; omega)]
        exact hKeep i ⟨hW,hP⟩
    · intro σ _ h
      exact h
    · rintro j σ _ _ ⟨ret,mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      have hMul := Nat.mul_le_mul_left cutoff (show 1+(b+55)+7 ≤ b+65 by omega)
      omega
  refine Ends.pieceThen hloop ?_ (by light_time [b])
  rintro _ ⟨ret,mem,rfl,hWeights',hKeep⟩
  light_set (0 : ℤ) using b
  refine ⟨?_,hKeep⟩
  intro i hi
  have h := hWeights' (cutoff-1-i) (by omega)
  simpa only [show cutoff-1-(cutoff-1-i) = i by omega] using h

/-- A single residual weight fits in the same word bound as the Pascal routine. -/
theorem lowRunResidualWeight_abs_le (sites degree cutoff : ℕ) :
    |lowRunResidualWeight sites degree cutoff| ≤ ((2^sites : ℕ) : ℤ) := by
  unfold lowRunResidualWeight
  rw [abs_mul, abs_pow, show |(-1 : ℤ)| = 1 by decide, one_pow, one_mul,
    abs_of_nonneg (by positivity)]
  exact_mod_cast
    (Nat.choose_le_two_pow (sites-degree-1) (cutoff-degree-1)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))

theorem selectorLowResidualWeightsTime_le {sites cutoff : ℕ} (hc : cutoff ≤ sites) :
    selectorLowResidualWeightsTime sites cutoff ≤ 120*(sites+1)^3 := by
  unfold selectorLowResidualWeightsTime
  calc
    cutoff*(30*(sites+1)^2+65)+25 ≤ (sites+1)*(30*(sites+1)^2+65)+25 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ 120*(sites+1)^3 := by nlinarith

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Sec2

/-- Compute the residual coefficients, write the signed weights, and contract
the two arrays. The result is returned in local zero. -/
def selectorLowEntryBody (pBatch pWeights pDot : ℕ) : Stmt :=
  .call pBatch [v 0,v 1,v 2,v 3,v 4] 8 ;;
  .call pWeights [v 5,v 6,v 0,v 7] 8 ;;
  .call pDot [v 5,v 4,v 0] 0

def selectorLowEntryTime (sites cutoff : ℕ) (len : ℕ → ℕ) : ℕ :=
  selectorLowCoefficientBatchTime cutoff len +
    selectorLowResidualWeightsTime sites cutoff + selectorLowDotTime cutoff + 100


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the inverse's quotient powers, compute the native inverse word,
and pass it to the native right batch in its unchanged ABI. Local eleven
holds the exponent on entry. Locals fourteen and fifteen are the inverse's
power table base and length. -/
def walshUnitRightBatchBody (pPow pInverse pNative : ℕ) : Stmt :=
  .call pPow [v 14,v 15,k 2] 16 ;;
  .call pInverse [v 4,v 11,v 12,v 14,v 15] 16 ;;
  .call pNative [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 16,v 12,v 13] 0

def walshUnitRightBatchTime (p exponent invBits nativeTime : ℕ) : ℕ :=
  powTableTime invBits+oraclePowTwoInverseTime p exponent invBits+nativeTime+65



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate
open scoped BigOperators

/-- Number of live blocks in the native schedule, counting the truncated
last block exactly once. -/
def walshNativeBlockCount (n s : ℕ) : ℕ := (n+s-1)/s

private theorem walshNativeBlockCount_bounds {n s : ℕ} (hs : 0 < s) :
    n ≤ walshNativeBlockCount n s * s ∧ walshNativeBlockCount n s ≤ n := by
  unfold walshNativeBlockCount
  have hrem := Nat.mod_lt (n+s-1) hs
  have he := Nat.mod_add_div (n+s-1) s
  rw [Nat.mul_comm s] at he
  constructor
  · omega
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hs).mpr
    rw [Nat.succ_mul]
    have hmul := Nat.le_mul_of_pos_right n hs
    omega



/-- At most p bits suffice for the binary tables; a coarse quadratic
bound is enough for the one-time inverse, including both fixed calls. -/
theorem walshNativeInverseSetupTime_le {p : ℕ} (hp : 0 < p) :
    powTableTime (Nat.size p)+oraclePowTwoInverseTime p (Nat.clog 4 p) (Nat.size p)+65 ≤
      400*p^2 := by
  have hs : Nat.size p ≤ p := Nat.size_le.mpr (Nat.lt_two_pow_self (n := p))
  have hl : Nat.log 2 (p+1) ≤ p := by
    have hh := Nat.log_mono_right (b := 2) (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := p)))
    rwa [Nat.log_pow (by decide)] at hh
  have he : Nat.clog 4 p ≤ p := (Nat.clog_le_iff_le_pow (by decide)).mpr
    ((Nat.lt_two_pow_self (n := p)).le.trans (Nat.pow_le_pow_left (by decide) p))
  have hi : oracleOddHalfTime p (Nat.size p)+30 ≤ 72*p+171 := by
    unfold oracleOddHalfTime exactQuotientTime
    omega
  have hmul := Nat.mul_le_mul he hi
  have hcalc : p*(72*p+171) = 72*p^2+171*p := by ring
  rw [hcalc] at hmul
  have hp2 : p ≤ p^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hp
  have hp' : 1 ≤ p^2 := by omega
  unfold powTableTime oraclePowTwoInverseTime
  omega




/-- Complete native encoder block schedule, including both descriptor
generations, both executable batch calls and one inverse setup per trial. -/
def walshNativeUnitTrialEncoderFuel (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  (∑ block ∈ Finset.range (walshNativeBlockCount x.n x.s),
    let vertices := walshMiddleBlockVertices x (block*(x.n*x.n))
    2*(walshMiddleDescriptorsTime vertices x.p+85) +
      walshLeftBatchTime (vertices*x.p) x.n bits +
      walshRightBatchTime (vertices*x.p) x.n x.p bits) +
    (powTableTime (Nat.size x.p) +
      oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65)





/-- The common maximum per-block proof budget. The job allowance includes
the batch's per-job bookkeeping. -/
def walshNativeBlockBudget (vertices p jobFuel : ℕ) : ℕ :=
  walshMiddleDescriptorsTime vertices p+45+(vertices*p*jobFuel+20)+40



/-- Uniform block padding can at most double the number of charged
vertices. For an oversized block, cap by the actual vertex count. -/
theorem walshNativeBlockCount_mul_cap_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    walshNativeBlockCount n s * min s n ≤ 2*n := by
  unfold walshNativeBlockCount
  by_cases h : s ≤ n
  · rw [min_eq_left h]
    have hh := Nat.div_mul_le_self (n+s-1) s
    omega
  · rw [min_eq_right (by omega)]
    have hb : (n+s-1)/s ≤ 1 := by
      apply Nat.le_of_lt_succ
      apply (Nat.div_lt_iff_lt_mul hs).mpr
      omega
    simpa using (Nat.mul_le_mul_right n hb).trans (by omega : 1*n ≤ 2*n)

/-- The outer controller's actual fixed-budget charge retains a factor two
on the batch work. Its additional descriptor and loop work is linear in
the unpadded number of vertex/residue pairs. -/
theorem walshNativeFixedBlockFuel_le {n s p : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hp : 0 < p) (jobFuel : ℕ) :
    walshNativeBlockCount n s*(walshNativeBlockBudget (min s n) p jobFuel+80)+20 ≤
      2*(n*p*jobFuel+20)+355*(n*p) := by
  let count := walshNativeBlockCount n s
  let cap := min s n
  have hcap : count*cap ≤ 2*n := walshNativeBlockCount_mul_cap_le hn hs
  have hc : count ≤ n := (walshNativeBlockCount_bounds hs).2
  have hnP : n ≤ n*p := Nat.le_mul_of_pos_right _ hp
  have hmult := Nat.mul_le_mul_right (p*jobFuel+55*p+20) hcap
  have hexpand : (2*n)*(p*jobFuel+55*p+20) =
      2*(n*p*jobFuel)+110*(n*p)+40*n := by ring
  rw [hexpand] at hmult
  calc
    _ = (count*cap)*(p*jobFuel+55*p+20)+205*count+20 := by
      unfold walshNativeBlockBudget walshMiddleDescriptorsTime count cap
      ring
    _ ≤ _ := by omega


/-- The canonical quotient is a live, covering block count for the outer
controller. -/
theorem walshNativeBlockCount_live {n s : ℕ} (hs : 0 < s) :
    (∀ block < walshNativeBlockCount n s, block*s < n) ∧
      n ≤ walshNativeBlockCount n s*s := by
  refine ⟨?_, (walshNativeBlockCount_bounds hs).1⟩
  intro block hb
  have hmul := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hb)
  rw [Nat.succ_mul] at hmul
  have hdiv := Nat.div_mul_le_self (n+s-1) s
  change (block*s+s ≤ (n+s-1)/s*s) at hmul
  omega

/-- Both fixed-budget outer controllers plus one inverse preparation.
The right term uses the certified inverse wrapper's exact budget. -/
def walshNativeFixedTrialEncoderFuel (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  let bits := (oracleUnitPackedLayout x 0 hp).outerBits
  let cap := min x.s x.n
  let count := walshNativeBlockCount x.n x.s
  let left := walshNativeBlockBudget cap x.p (walshLeftEncoderTime x.n bits+70)
  let right := walshNativeBlockBudget cap x.p (oracleWalshRightEncodeTime x.n x.p bits+70)
  count*(left+80)+20 +
    walshUnitRightBatchTime x.p (Nat.clog 4 x.p) (Nat.size x.p) (count*(right+80)+20)

theorem walshNativeFixedTrialEncoderFuel_le (x : OracleInst)
    (hn : 0 < x.n) (hs : 0 < x.s) (hp : 0 < x.p) :
    let bits := (oracleUnitPackedLayout x 0 hp).outerBits
    walshNativeFixedTrialEncoderFuel x hp ≤
      2*walshLeftBatchTime (x.n*x.p) x.n bits +
      2*walshRightBatchTime (x.n*x.p) x.n x.p bits + 710*(x.n*x.p) +
      (powTableTime (Nat.size x.p) +
        oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+65) := by
  intro bits
  have hl := walshNativeFixedBlockFuel_le hn hs hp (walshLeftEncoderTime x.n bits+70)
  have hr := walshNativeFixedBlockFuel_le hn hs hp (oracleWalshRightEncodeTime x.n x.p bits+70)
  unfold walshNativeFixedTrialEncoderFuel walshUnitRightBatchTime
  simp only [walshLeftBatchTime, walshRightBatchTime]
  change walshNativeBlockCount x.n x.s *
      (walshNativeBlockBudget (min x.s x.n) x.p (walshLeftEncoderTime x.n bits+70)+80)+20 +
    (powTableTime (Nat.size x.p)+oraclePowTwoInverseTime x.p (Nat.clog 4 x.p) (Nat.size x.p)+
      (walshNativeBlockCount x.n x.s *
        (walshNativeBlockBudget (min x.s x.n) x.p (oracleWalshRightEncodeTime x.n x.p bits+70)+80)+20)+65) ≤ _
  omega




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Grow the main radix power to the smallest one covering the target,
while keeping the power of a second radix at the same exponent. -/
def walshPackingLogBody : Stmt :=
  .set 4 (k 0) ;;
  .set 5 (k 1) ;;
  .set 6 (k 1) ;;
  .while (v 5 <' v 0) (
    .set 5 (v 5 *' v 1) ;;
    .set 6 (v 6 *' v 2) ;;
    .set 4 (v 4 +' k 1)) ;;
  .store (v 3) (v 4) ;;
  .store (v 3 +' k 1) (v 5) ;;
  .store (v 3 +' k 2) (v 6) ;;
  .set 0 (v 6)

def walshPackingLogTime (steps : ℕ) : ℕ := 40*steps+60

set_option maxHeartbeats 1200000 in
theorem walshPackingLog_meets {lim : Limits} {P : Program}
    {d entry target radix secondary dst : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some walshPackingLogBody)
    (hRadix : 1 < radix) (hSecondary : 1 ≤ secondary) (hSecondaryLe : secondary ≤ radix)
    (_hTarget : (target : ℤ) ≤ lim.word) (hRadixWord : (radix : ℤ) ≤ lim.word)
    (hFit : ((radix^Nat.clog radix target : ℕ) : ℤ) ≤ lim.word)
    (hDst : dst+3 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    let bits := Nat.clog radix target
    Meets lim P entry d [target,radix,secondary,dst] μ (walshPackingLogTime bits)
      (fun ret out => ret = ((secondary^bits : ℕ) : ℤ) ∧
        out dst = (bits : ℤ) ∧ out (dst+1) = ((radix^bits : ℕ) : ℤ) ∧
        out (dst+2) = ((secondary^bits : ℕ) : ℤ) ∧ SameOutside μ out dst 3) := by
  dsimp only
  let bits := Nat.clog radix target
  let Inv (j : ℕ) (σ : State) :=
    σ = ⟨frame [target,radix,secondary,dst,j,(radix : ℤ)^j,(secondary : ℤ)^j],μ⟩
  have hAt (j : ℕ) (hj : j ≤ bits) : ((radix^j : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < radix) hj :
      ((radix^j : ℕ) : ℤ) ≤ ((radix^bits : ℕ) : ℤ)).trans hFit
  have hAt2 (j : ℕ) (hj : j ≤ bits) : ((secondary^j : ℕ) : ℤ) ≤ lim.word := by
    exact (by exact_mod_cast Nat.pow_le_pow_left hSecondaryLe j :
      ((secondary^j : ℕ) : ℤ) ≤ ((radix^j : ℕ) : ℤ)).trans (hAt j hj)
  have hIndex (j : ℕ) (hj : j ≤ bits) : (j : ℤ) ≤ lim.word := by
    have hPow : j ≤ radix^j := Nat.le_of_lt (Nat.lt_pow_self hRadix)
    exact (by exact_mod_cast hPow : (j : ℤ) ≤ ((radix^j : ℕ) : ℤ)).trans (hAt j hj)
  have hSecW : (secondary : ℤ) ≤ lim.word := by omega
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold walshPackingLogBody walshPackingLogTime
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  light_set (1 : ℤ)
  have hLoop : Ends lim P d
      (.while (v 5 <' v 0) (
        .set 5 (v 5 *' v 1) ;; .set 6 (v 6 *' v 2) ;; .set 4 (v 4 +' k 1)))
      ⟨frame [target,radix,secondary,dst,0,1,1],μ⟩ (40*bits+10) (Inv bits) := by
    refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 30) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hGo : radix^j < target := (Nat.lt_clog_iff_pow_lt hRadix).mp hj
      have hb := hAt j hj.le
      have hb' := hAt (j+1) hj
      have hs := hAt2 j hj.le
      have hs' := hAt2 (j+1) hj
      have hn := hIndex j hj.le
      have hn' := hIndex (j+1) hj
      push_cast at hb hb' hs hs'
      have hGoZ : (radix : ℤ)^j < target := by exact_mod_cast hGo
      have hMulW : (radix : ℤ)^j*(radix : ℤ) ≤ lim.word := by simpa only [pow_succ] using hb'
      have hMul2W : (secondary : ℤ)^j*(secondary : ℤ) ≤ lim.word := by simpa only [pow_succ] using hs'
      have hMul0 : 0 ≤ (radix : ℤ)^j*(radix : ℤ) := by positivity
      have hMul20 : 0 ≤ (secondary : ℤ)^j*(secondary : ℤ) := by positivity
      have hb0 : 0 ≤ (radix : ℤ)^j := by positivity
      have hs0 : 0 ≤ (secondary : ℤ)^j := by positivity
      refine ⟨by light_side,by light_side,?_⟩
      light_set ((radix : ℤ)^(j+1)) using pow_succ
      light_set ((secondary : ℤ)^(j+1)) using pow_succ
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add]
    · intro σ h
      change σ = _ at h
      subst σ
      have hStop := Nat.le_pow_clog hRadix target
      have hb := hAt bits le_rfl
      have hStopZ : (target : ℤ) ≤ (radix : ℤ)^bits := by exact_mod_cast hStop
      have hbZ : (radix : ℤ)^bits ≤ lim.word := by exact_mod_cast hb
      have hb0 : 0 ≤ (radix : ℤ)^bits := by positivity
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time [bits])
  intro σ h
  change σ = _ at h
  subst σ
  have hb := hAt bits le_rfl
  have hs := hAt2 bits le_rfl
  have hi := hIndex bits le_rfl
  push_cast at hb hs
  have hb0 : 0 ≤ (radix : ℤ)^bits := by positivity
  have hs0 : 0 ≤ (secondary : ℤ)^bits := by positivity
  light_store dst (bits : ℤ)
  light_store (dst+1) ((radix : ℤ)^bits) using Nat.cast_add
  light_store (dst+2) ((secondary : ℤ)^bits) using Nat.cast_add
  light_set ((secondary : ℤ)^bits)
  simp only [Nat.cast_pow]
  refine ⟨rfl,?_,?_,Function.update_self _ _ _,?_⟩
  · rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_self]
  · rw [Function.update_of_ne (by omega),Function.update_self]
  · intro i hi
    unfold Outside at hi
    rw [Function.update_of_ne (by omega),Function.update_of_ne (by omega),Function.update_of_ne (by omega)]

/-- Produce the three contiguous radix records used by a trial:
side exponent/square/side, outer bits/stride, and middle bits/capacity. -/
def walshRuntimeShapeBody (pLog : ℕ) : Stmt :=
  .call pLog [v 2,k 4,k 2,v 3] 4 ;;
  .call pLog [v 0 *' v 4,k 2,k 1,v 3 +' k 3] 5 ;;
  .call pLog [v 1 *' v 2,k 4,k 1,v 3 +' k 6] 5 ;;
  .set 0 (v 4)

def walshRuntimeShapeTime (n s p : ℕ) : ℕ :=
  walshPackingLogTime (Nat.clog 4 p) +
    walshPackingLogTime (Nat.clog 2 (n*oracleUnitSide p)) +
    walshPackingLogTime (Nat.clog 4 (s*p)) + 80


/-- Count the live blocks by consuming their width from the residual
vertex count. The last subtraction may leave a negative residual. -/
def walshRuntimeBlockCountBody : Stmt :=
  .set 2 (k 0) ;;
  .while (k 0 <' v 0) (.set 0 (v 0 -' v 1) ;; .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

def walshRuntimeBlockCountTime (blocks : ℕ) : ℕ := 25*blocks+20

private theorem walshRuntimeBlockCount_le {n s : ℕ} (hPositive : 0 < s) :
    walshNativeBlockCount n s ≤ n := by
  apply Nat.le_of_lt_succ
  change (n+s-1)/s < n+1
  apply (Nat.div_lt_iff_lt_mul hPositive).2
  have hn := Nat.le_mul_of_pos_right n hPositive
  rw [Nat.add_mul,Nat.one_mul]
  omega

set_option maxHeartbeats 1200000 in
theorem walshRuntimeBlockCount_meets {lim : Limits} {P : Program}
    {d entry n s : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some walshRuntimeBlockCountBody)
    (hPositive : 0 < s) (hN : (n : ℤ) ≤ lim.word) (hS : (s : ℤ) ≤ lim.word) :
    let blocks := walshNativeBlockCount n s
    Meets lim P entry d [n,s] μ (walshRuntimeBlockCountTime blocks)
      (fun ret out => ret = (blocks : ℤ) ∧ out = μ) := by
  dsimp only
  let blocks := walshNativeBlockCount n s
  let remaining (j : ℕ) := (n : ℤ)-(j : ℤ)*(s : ℤ)
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame [remaining j,s,j],μ⟩
  have hCover : n ≤ blocks*s := by
    have hr := Nat.mod_lt (n+s-1) hPositive
    have hh := Nat.mod_add_div (n+s-1) s
    change (n+s-1)%s+s*blocks = _ at hh
    rw [Nat.mul_comm s blocks] at hh
    omega
  have hBefore (j : ℕ) (hj : j < blocks) : j*s < n := by
    have hh : (j+1)*s ≤ (n+s-1)/s*s :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.add_mul,Nat.one_mul] at hh
    have h := Nat.div_mul_le_self (n+s-1) s
    omega
  have hCount : blocks ≤ n := walshRuntimeBlockCount_le hPositive
  have hEndLo : -(s : ℤ) ≤ remaining blocks := by
    have hb : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
    have hbZ : (blocks : ℤ)*(s : ℤ) ≤ (n : ℤ)+(s : ℤ) := by
      have h := hb.trans (Nat.sub_le (n+s) 1)
      exact_mod_cast h
    unfold remaining
    omega
  have hOne : (1 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hEntry
  unfold walshRuntimeBlockCountBody walshRuntimeBlockCountTime
  light_set (0 : ℤ)
  have hLoop : Ends lim P d
      (.while (k 0 <' v 0) (.set 0 (v 0 -' v 1) ;; .set 2 (v 2 +' k 1)))
      ⟨frame [n,s,0],μ⟩ (25*blocks+10) (Inv blocks) := by
    refine (Ends.while (Q := Inv blocks) Inv blocks (fun _ => 17) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv,remaining]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hGo : (j : ℤ)*(s : ℤ) < (n : ℤ) := by exact_mod_cast hBefore j hj
      have hProd : 0 ≤ (j : ℤ)*(s : ℤ) := by positivity
      have hCurrent : 0 < remaining j := by unfold remaining; omega
      have hCurrentW : remaining j ≤ lim.word := by unfold remaining; omega
      have hNext : remaining (j+1) = remaining j-(s : ℤ) := by
        simp only [remaining,Nat.cast_add,Nat.cast_one]
        ring
      have hNextW : |remaining (j+1)| ≤ lim.word := by rw [hNext,abs_le]; omega
      refine ⟨by light_side,by light_side,?_⟩
      light_set (remaining (j+1)) using hNext
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add]
    · intro σ hσ
      change σ = _ at hσ
      subst σ
      have hStop : remaining blocks ≤ 0 := by
        have hc : (n : ℤ) ≤ (blocks : ℤ)*(s : ℤ) := by exact_mod_cast hCover
        unfold remaining
        omega
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hLoop ?_ (by light_time [blocks])
  intro σ hσ
  change σ = _ at hσ
  subst σ
  light_set (blocks : ℤ)
  exact ⟨rfl,rfl⟩

/-- Append the canonical number of live blocks to the runtime packing record. -/
def walshRuntimeTrialPackingBody (pShape pCount : ℕ) : Stmt :=
  .call pShape [v 0,v 1,v 2,v 3] 4 ;;
  .call pCount [v 0,v 1] 5 ;;
  .store (v 3 +' k 9) (v 5) ;;
  .set 0 (v 4)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter





/-- Packing setup is paid once per trial. The block-count loop dominates
its logarithmic shape computations and the complete setup is linear. -/
theorem walshRuntimeTrialPackingTime_le {n s p : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hsn : s ≤ n) (hp : 0 < p) (hpn : p ≤ n^2) :
    walshRuntimeShapeTime n s p+walshRuntimeBlockCountTime (walshNativeBlockCount n s)+50 ≤
      410*n+690 := by
  let L := Nat.log 2 n+1
  have hpow : n^3 ≤ 2^(3*L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le 3
  have hn1 : 1 ≤ n := by omega
  have hp3 : p ≤ n^3 := hpn.trans (Nat.pow_le_pow_right hn  (by decide : 2 ≤ 3))
  have hnp : n*p ≤ n^3 := by
    calc
      _ ≤ n*n^2 := Nat.mul_le_mul_left n hpn
      _ = n^3 := by ring
  have hside : oracleUnitSide p ≤ p := (oracleUnitSide_bounds hp).2.1
  have hclog {target radix : ℕ} (hr : 2 ≤ radix) (ht : target ≤ n^3) :
      Nat.clog radix target ≤ 3*L :=
    (Nat.clog_le_iff_le_pow (by omega : 1 < radix)).mpr
      ((ht.trans hpow).trans (Nat.pow_le_pow_left hr _))
  have hleft := hclog (by decide : 2 ≤ 4) hp3
  have houter := hclog (by decide : 2 ≤ 2) ((Nat.mul_le_mul_left n hside).trans hnp)
  have hmiddle := hclog (by decide : 2 ≤ 4) ((Nat.mul_le_mul_right p hsn).trans hnp)
  have hcap := walshNativeBlockCount_mul_cap_le hn hs
  have hblocks : walshNativeBlockCount n s ≤ 2*n := by
    have hmin : 1 ≤ min s n := le_min (by omega) hn1
    exact (by simpa using Nat.mul_le_mul_left (walshNativeBlockCount n s) hmin :
      walshNativeBlockCount n s ≤ walshNativeBlockCount n s*min s n).trans hcap
  have hlog := Nat.log_le_self 2 n
  unfold walshRuntimeShapeTime walshPackingLogTime walshRuntimeBlockCountTime
  dsimp [L] at hleft houter hmiddle
  omega




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp Filter2

/-- Generate one frequency's sign table and consume the compact operand ranks. -/
def oracleWalshRankWithSignsBody (pSign pRank : ℕ) : Stmt :=
  .call pSign [v 1,v 3,v 4] 5 ;;
  .call pRank [v 0,v 1,v 2] 0


/-- Rank the lowest few digits of a fixed Walsh frequency. -/
def walshFrequencyPrefix {bits : ℕ} (freq : Fin bits → Bool) (len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if hi : i < bits then if freq ⟨i,hi⟩ then 2^i else 0 else 0

theorem walshFrequencyPrefix_lt {bits : ℕ} (freq : Fin bits → Bool) (len : ℕ) :
    walshFrequencyPrefix freq len < 2^len := by
  induction len with
  | zero => simp [walshFrequencyPrefix]
  | succ len ih =>
    rw [walshFrequencyPrefix, Finset.sum_range_succ, ← walshFrequencyPrefix, pow_succ, Nat.mul_two]
    split
    · split <;> omega
    · omega

theorem walshFrequencyPrefix_full {bits : ℕ} (freq : Fin bits → Bool) :
    walshFrequencyPrefix freq bits = (walshWordIndex bits freq).val := by
  unfold walshFrequencyPrefix
  simp only [walshWordIndex, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.refl_symm,
    Equiv.refl_apply, finFunctionFinEquiv_apply, Function.comp_apply]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [dif_pos i.isLt]
  cases freq i <;> simp [finTwoEquiv]

theorem walshFrequencyPrefix_highBit {bits : ℕ} (freq : Fin bits → Bool)
    (j : Fin bits) :
    (2^j.val ≤ walshFrequencyPrefix freq (j.val+1) ↔ freq j = true) ∧
      walshFrequencyPrefix freq (j.val+1) -
        (if freq j then 2^j.val else 0) = walshFrequencyPrefix freq j.val := by
  have hlt := walshFrequencyPrefix_lt freq j.val
  have hstep : walshFrequencyPrefix freq (j.val+1) =
      walshFrequencyPrefix freq j.val + (if freq j then 2^j.val else 0) := by
    rw [walshFrequencyPrefix, Finset.sum_range_succ, ← walshFrequencyPrefix, dif_pos j.isLt]
  cases h : freq j <;> simp [h, hstep] <;> omega

/-- Test the next high bit, store the corresponding Walsh factor and
return the rank left after removing that bit. -/
def walshFrequencyFactorBody : Stmt :=
  .ite (v 1 ≤' v 0)
    (.store (v 2) (k 0 -' k 1) ;; .set 0 (v 0 -' v 1))
    (.store (v 2) (k 1))

theorem walshFrequencyFactor_meets {lim : Limits} {P : Program}
    {d entry bits dst : ℕ} {μ : ℕ → ℤ} (freq : Fin bits → Bool) (j : Fin bits)
    (hentry : P[entry]? = some walshFrequencyFactorBody)
    (hdst : dst < lim.space) (hword : (lim.space : ℤ) ≤ lim.word)
    (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [walshFrequencyPrefix freq (j.val+1),2^j.val,dst] μ 40 fun ret out =>
      ret = (walshFrequencyPrefix freq j.val : ℤ) ∧
      out = Function.update μ dst (if freq j then -1 else 1) := by
  have hbit := walshFrequencyPrefix_highBit freq j
  have hpow : 2^j.val ≤ 2^bits := Nat.pow_le_pow_right (by decide) j.isLt.le
  have hpow' : 2^(j.val+1) ≤ 2^bits := Nat.pow_le_pow_right (by decide) j.isLt
  have hprefix := (walshFrequencyPrefix_lt freq (j.val+1)).le.trans hpow'
  have hprefixStrict := (walshFrequencyPrefix_lt freq (j.val+1)).trans_le hpow'
  have hprefixWord : (walshFrequencyPrefix freq (j.val+1) : ℤ) ≤ lim.word := by omega
  have hpowWord : ((2^j.val : ℕ) : ℤ) ≤ lim.word := by omega
  have hpowInt : (2 : ℤ)^j.val ≤ lim.word := by exact_mod_cast hpowWord
  have hpowNonneg : (0 : ℤ) ≤ 2^j.val := by positivity
  have hone : 1 ≤ lim.word := by omega
  apply Meets.of_body hentry
  unfold walshFrequencyFactorBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro hc
    have hpZ : ((2^j.val : ℕ) : ℤ) ≤ (walshFrequencyPrefix freq (j.val+1) : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame] using hc
    have hp : 2^j.val ≤ walshFrequencyPrefix freq (j.val+1) := by exact_mod_cast hpZ
    have hf := hbit.1.mp hp
    have hval : (walshFrequencyPrefix freq (j.val+1) : ℤ)-(2^j.val : ℕ) =
        (walshFrequencyPrefix freq j.val : ℤ) := by
      have hn := hbit.2
      simp only [hf, if_true] at hn
      exact_mod_cast (Nat.cast_sub (R := ℤ) hp).symm.trans (congrArg (fun x : ℕ => (x : ℤ)) hn)
    have hvalInt : (walshFrequencyPrefix freq (j.val+1) : ℤ) - (2 : ℤ)^j.val =
        (walshFrequencyPrefix freq j.val : ℤ) := by exact_mod_cast hval
    light_store dst (-1 : ℤ)
    light_set (walshFrequencyPrefix freq j.val : ℤ) using hvalInt
    exact ⟨rfl,by simp [hf]⟩
  · intro hc
    have hnZ : (walshFrequencyPrefix freq (j.val+1) : ℤ) < ((2^j.val : ℕ) : ℤ) := by
      simpa [Cond.Holds,Expr.val,frame] using hc
    have hn : ¬ 2^j.val ≤ walshFrequencyPrefix freq (j.val+1) :=
      Nat.not_le.mpr (by exact_mod_cast hnZ)
    have hf : freq j = false := by
      cases he : freq j
      · rfl
      · exact (hn (hbit.1.mpr he)).elim
    have hret : walshFrequencyPrefix freq (j.val+1) = walshFrequencyPrefix freq j.val := by
      simpa [hf] using hbit.2
    refine Ends.storeTo dst 1 ?_ (by light_side) (by light_time)
    refine ⟨?_,by simp [hf]⟩
    change (walshFrequencyPrefix freq (j.val+1) : ℤ) = _
    exact_mod_cast hret

/-- Expand a packed frequency rank into low-to-high sign factors. The power
table is read in descending order and each output location is written once. -/
def walshFrequencyFactorsBody (pFactor : ℕ) : Stmt :=
  .while (k 0 <' v 3) (
    .set 3 (v 3 -' k 1) ;;
    .call pFactor [v 0,M (v 2 +' v 3),v 1 +' v 3] 0)

theorem walshFrequencyFactors_meets {lim : Limits} {P : Program}
    {d entry pFactor bits dst powers : ℕ} {μ : ℕ → ℤ}
    (freq : Fin bits → Bool)
    (hentry : P[entry]? = some (walshFrequencyFactorsBody pFactor))
    (hFactor : P[pFactor]? = some walshFrequencyFactorBody)
    (hdst : dst+bits ≤ lim.space) (hpowers : powers+bits ≤ lim.space)
    (hsep : Apart dst bits powers bits)
    (hword : (lim.space : ℤ) ≤ lim.word) (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word)
    (hdepth : d < lim.depth)
    (hpow : ∀ j < bits, μ (powers+j) = ((2^j : ℕ) : ℤ)) :
    Meets lim P entry d [(walshWordIndex bits freq).val,dst,powers,bits] μ (70*bits+10)
      fun ret out => ret = 0 ∧
        (∀ j : Fin bits, out (dst+j.val) = if freq j then -1 else 1) ∧
        SameOutside μ out dst bits := by
  apply Meets.of_body hentry
  unfold walshFrequencyFactorsBody
  let S (r : ℕ) (mem : ℕ → ℤ) : State :=
    ⟨frame [walshFrequencyPrefix freq r,dst,powers,r],mem⟩
  let Inv (done : ℕ) (σ : State) : Prop :=
    ∃ mem, σ = S (bits-done) mem ∧
      (∀ j : Fin bits, bits-done ≤ j.val → mem (dst+j.val) = if freq j then -1 else 1) ∧
      SameOutside μ mem dst bits
  have hone : 1 ≤ lim.word := by
    have hpos : 0 < (2^bits : ℕ) := by positivity
    omega
  refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 60) ?_ ?_ ?_).mono ?_ ?_
  · refine ⟨μ,?_,fun j hj => (Nat.not_le_of_lt j.isLt (by simpa using hj)).elim,fun _ _ => rfl⟩
    simp [S,walshFrequencyPrefix_full]
  · intro done σ hdone hInv
    obtain ⟨mem,rfl,harr,hframe⟩ := hInv
    let j : Fin bits := ⟨bits-done-1,by omega⟩
    have hj : j.val+1 = bits-done := by dsimp [j]; omega
    have hnext : j.val = bits-(done+1) := by dsimp [j]; omega
    have hread : mem (powers+j.val) = ((2^j.val : ℕ) : ℤ) :=
      (hframe _ (by unfold Outside; unfold Apart at hsep; have := j.isLt; omega)).trans
        (hpow _ j.isLt)
    have hreadInt : mem (((powers : ℤ)+(j.val : ℤ)).toNat) = ((2^j.val : ℕ) : ℤ) := by
      rw [show ((powers : ℤ)+(j.val : ℤ)).toNat = powers+j.val by omega,hread]
    have hreadNative : mem (((powers : ℤ)+(j.val : ℤ)).toNat) = (2 : ℤ)^j.val := by
      exact_mod_cast hreadInt
    have hjlt := j.isLt
    have hFactorRun := walshFrequencyFactor_meets (d := d+1) (dst := dst+j.val) (μ := mem) freq j
      hFactor (by omega) hword hfit
    refine ⟨by light_side [S],by light_side [S],?_⟩
    light_set (j.val : ℤ) using S,j
    light_call hFactorRun using S,hj,hreadNative,Nat.cast_add with ret out hret
    obtain ⟨rfl,rfl⟩ := hret
    refine ⟨Function.update mem (dst+j.val) (if freq j then -1 else 1),?_,?_,?_⟩
    · simp [S,setLocal,hnext]
    · intro i hi
      by_cases heq : i = j
      · subst i
        simp
      · rw [Function.update_of_ne (by
          intro haddr
          exact heq (Fin.ext (by omega)))]
        exact harr i (by have hn : i.val ≠ j.val := fun h => heq (Fin.ext h); omega)
    · intro x hx
      rw [Function.update_of_ne (by unfold Outside at hx; omega)]
      exact hframe x hx
  · intro σ h
    obtain ⟨mem,rfl,harr,hframe⟩ := h
    exact ⟨by light_side [S],by light_side [S],⟨mem,rfl,harr,hframe⟩⟩
  · simp only [Cond.cost,Expr.cost]
    simp
    omega
  · rintro _ ⟨mem,rfl,harr,hframe⟩
    exact ⟨by simp [S,frame,walshFrequencyPrefix],fun j => harr j (by omega),hframe⟩

/-- Decode the packed frequency, generate its sign table, then read the
exact sparse coefficient from the compact support array. -/
def oracleWalshRankFromFrequencyBody (pFactors pRun : ℕ) : Stmt :=
  .call pFactors [v 5,v 3,v 6,v 4] 7 ;;
  .call pRun [v 0,v 1,v 2,v 3,v 4] 0


/-- Prepare the frequency decoder's power table by successive doubling. -/
def walshFrequencyPowersBody : Stmt :=
  .set 2 (k 0) ;; .set 3 (k 1) ;;
  .while (v 2 <' v 1) (
    .store (v 0 +' v 2) (v 3) ;;
    .set 3 (v 3 +' v 3) ;;
    .set 2 (v 2 +' k 1)) ;;
  .set 0 (v 3)

theorem walshFrequencyPowers_meets {lim : Limits} {P : Program}
    {d entry dst bits : ℕ} {μ : ℕ → ℤ}
    (hentry : P[entry]? = some walshFrequencyPowersBody)
    (hdst : dst+bits ≤ lim.space) (hword : (lim.space : ℤ) ≤ lim.word)
    (hfit : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [dst,bits] μ (30*bits+20) fun ret out =>
      ret = ((2^bits : ℕ) : ℤ) ∧
      (∀ j < bits, out (dst+j) = ((2^j : ℕ) : ℤ)) ∧ SameOutside μ out dst bits := by
  let value : ℕ → ℤ := fun j => ((2^j : ℕ) : ℤ)
  let Inv (j : ℕ) (σ : State) : Prop :=
    σ = ⟨frame [dst,bits,j,value j],wrote μ dst value j⟩
  have hpos : 0 < (2^bits : ℕ) := by positivity
  have hone : (1 : ℤ) ≤ lim.word := by omega
  apply Meets.of_body hentry
  unfold walshFrequencyPowersBody
  light_set (0 : ℤ)
  light_set (1 : ℤ)
  have hloop : Ends lim P d
      (.while (v 2 <' v 1) (
        .store (v 0 +' v 2) (v 3) ;;
        .set 3 (v 3 +' v 3) ;;
        .set 2 (v 2 +' k 1)))
      ⟨frame [dst,bits,0,1],μ⟩ (30*bits+10) (Inv bits) := by
    refine (Ends.while (Q := Inv bits) Inv bits (fun _ => 24) ?_ ?_ ?_).mono ?_
      (fun _ h => h)
    · simp [Inv,value,wrote_zero]
    · intro j σ hj hσ
      change σ = _ at hσ
      subst σ
      have hpowNext : (2^(j+1) : ℕ) ≤ 2^bits :=
        Nat.pow_le_pow_right (by decide) hj
      have hvalue : value (j+1) = value j+value j := by
        simp [value,pow_succ,mul_two]
      have hnextWord : value (j+1) ≤ lim.word := by
        unfold value
        omega
      have hcurr : value j+value j ≤ lim.word := hvalue ▸ hnextWord
      have hnonneg : 0 ≤ value j := Nat.cast_nonneg _
      refine ⟨by light_side,by light_side,?_⟩
      light_store (dst+j) (value j) using Nat.cast_add,value
      light_set (value (j+1)) using hvalue
      light_set ((j+1 : ℕ) : ℤ)
      simp [Inv,setLocal,Nat.cast_add,wrote_succ]
    · intro σ h
      change σ = _ at h
      subst σ
      exact ⟨by light_side,by light_side,rfl⟩
    · simp [Cond.cost,Expr.cost]
      omega
  refine Ends.pieceThen hloop ?_ (by light_time)
  intro σ h
  change σ = _ at h
  subst σ
  have hfit' : value bits ≤ lim.word := hfit
  light_set (value bits)
  refine ⟨rfl,fun j hj => ?_,fun j hj => ?_⟩
  · change wrote μ dst value bits (dst+j) = value j
    exact wrote_done hj
  · change wrote μ dst value bits j = μ j
    exact wrote_rest hj

/-- Read all requested compact supports for one frequency using one shared
sign table. The two descriptor arrays supply the support bases and lengths. -/
def oracleWalshRankBatchBody (pRank : ℕ) : Stmt :=
  .for 5 (v 0) (
    .call pRank [M (v 1 +' v 5),v 3,M (v 2 +' v 5)] 6 ;;
    .store (v 4 +' v 5) (v 6)) ;;
  .set 0 (k 0)



/-- Decode one frequency and share the generated signs across the batch. -/
def oracleWalshFrequencyBatchBody (pFactors pSign pBatch : ℕ) : Stmt :=
  .call pFactors [v 7,v 5,v 8,v 6] 9 ;;
  .call pSign [v 3,v 5,v 6] 9 ;;
  .call pBatch [v 0,v 1,v 2,v 3,v 4] 0


/-- Allocate the power table once before entering the schedule. The schedule
receives its base and bit count alongside the caller's descriptor pointer. -/
def oracleWalshPrepareScheduleBody (pPowers pSchedule : ℕ) : Stmt :=
  .call pPowers [v 0,v 1] 3 ;;
  .call pSchedule [v 2,v 0,v 1] 0


/-- Visit a compact frequency list. The runtime context holds the number
of scheduled frequencies followed by their rank-array address. -/
def oracleWalshVisitFrequenciesBody (pVisit : ℕ) : Stmt :=
  .set 3 (M (v 0)) ;;
  .set 4 (M (v 0 +' k 1)) ;;
  .for 5 (v 3) (.call pVisit [v 0,v 1,v 2,v 5,M (v 4 +' v 5)] 6) ;;
  .set 0 (k 0)


/-- Load the current frequency's batch descriptor. Context field two is the
base of the five-word descriptor rows. -/
def oracleWalshVisitFrequencyBatchBody (pBatch : ℕ) : Stmt :=
  .set 5 (M (v 0 +' k 2) +' k 5 *' v 3) ;;
  .call pBatch [M (v 5),M (v 5 +' k 1),M (v 5 +' k 2),M (v 5 +' k 3),M (v 5 +' k 4),
    M (v 0 +' k 3),v 2,v 4,v 1] 0





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light
open scoped Matrix

/-- XOR-fold the column bits whose corresponding word symbols match. -/
def walshLocatorRowParity (word : ℕ → ℕ) (column : ℕ → Bool) (letter : ℕ) : ℕ → Bool
  | 0 => false
  | j+1 => if word j = letter ∧ column j = true then !(walshLocatorRowParity word column letter j)
           else walshLocatorRowParity word column letter j

def walshLocatorBitWord (b : Bool) : ℤ := if b then 1 else 0

/-- Read a row and the raw selector word; toggle only for a matching
symbol in a nonzero matrix column. -/
def walshLocatorParityRowBody : Stmt :=
  .for 5 (v 2)
    (.ite (M (v 1 +' v 5) =' v 3)
      (.ite (M (v 0 +' v 5) =' k 1) (.set 4 (k 1 -' v 4)) .skip) .skip) ;;
  .set 0 (v 4)

def walshLocatorParityRowTime (cols : ℕ) : ℕ := 60*cols+20

theorem walshLocatorParityRow_meets
    {lim : Limits} {P : Program} {d entry ptr row cols letter : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (column : ℕ → Bool)
    (he : P[entry]? = some walshLocatorParityRowBody)
    (hWord : ∀ j < cols, μ (ptr+j) = (word j : ℤ))
    (hRow : ∀ j < cols, μ (row+j) = walshLocatorBitWord (column j))
    (hFit : ∀ j < cols, (word j : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : row+cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (_hLetter : (letter : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) :
    Meets lim P entry d [row,ptr,cols,letter] μ (walshLocatorParityRowTime cols) (fun ret mem =>
      ret = walshLocatorBitWord (walshLocatorRowParity word column letter cols) ∧ mem = μ) := by
  apply Meets.of_body he
  unfold walshLocatorParityRowBody walshLocatorParityRowTime
  let state := fun j b => State.mk (frame [row,ptr,cols,letter,walshLocatorBitWord b,j]) μ
  refine Ends.next (60*cols+10)
    (Ends.for (fun j σ => σ = state j (walshLocatorRowParity word column letter j)) cols 48
      ?_ ?_ ?_ ?_ (by omega) ?_) ?_
  · change (⟨Function.update (frame [row,ptr,cols,letter]) 5 0, μ⟩ : State) = state 0 false
    congr 1
    funext i
    have hframe := frame_append_zeros [↑row,↑ptr,↑cols,↑letter] 2
    rw [Function.update_apply]
    by_cases hi : i = 5
    · subst i
      rfl
    · simpa [state, hi, walshLocatorBitWord] using congrFun hframe.symm i
  · rintro j σ hj _ rfl
    have hW := hWord j hj
    have hR := hRow j hj
    have hF := hFit j hj
    have hWz : μ ((ptr : ℤ)+(j : ℤ)).toNat = (word j : ℤ) := by
      change μ ((ptr+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hW
    have hRz : μ ((row : ℤ)+(j : ℤ)).toNat = walshLocatorBitWord (column j) := by
      change μ ((row+j : ℕ) : ℤ).toNat = _
      simpa only [Int.toNat_natCast] using hR
    have hcol : 0 ≤ walshLocatorBitWord (column j) ∧ walshLocatorBitWord (column j) ≤ 1 := by
      cases column j <;> simp [walshLocatorBitWord]
    let b := walshLocatorRowParity word column letter j
    have hb : 0 ≤ walshLocatorBitWord b ∧ walshLocatorBitWord b ≤ 1 := by
      cases b <;> simp [walshLocatorBitWord]
    refine Ends.iteLast ?_ ?_ (by light_side [state,hWz]) (by light_time)
    · intro hh
      have hmatch' : word j = letter := by
        simpa [state, Cond.Holds, Expr.val, frame, hWz, hW] using hh
      refine Ends.iteLast ?_ ?_ (by light_side [state,hRz]) (by light_time)
      · intro hcoef
        have hc : column j = true := by
          have he : walshLocatorBitWord (column j) = 1 := by
            simpa [state, Cond.Holds, Expr.val, frame, hRz, hR] using hcoef
          cases h : column j <;> simp [h,walshLocatorBitWord] at he ⊢
        refine Ends.setTo (walshLocatorBitWord (!b)) ?_ (by cases hB : walshLocatorRowParity word column letter j <;> light_side [state,b,hB,walshLocatorBitWord]) (by light_time)
        simp [state,setLocal,update_frame_setLocal,walshLocatorRowParity,hmatch',hc,b]
      · intro hcoef
        have hc : column j ≠ true := by
          intro ht
          apply hcoef
          simp [state, Cond.Holds, Expr.val, frame, hR, ht, walshLocatorBitWord]
        refine Ends.skip ?_
        simp [state,update_frame_setLocal,walshLocatorRowParity,hc]
    · intro hh
      have hn : word j ≠ letter := by
        simpa [state, Cond.Holds, Expr.val, frame, hWz, hW] using hh
      refine Ends.skip ?_
      simp [state,update_frame_setLocal,walshLocatorRowParity,hn]
  · rintro _ _ rfl
    exact Ends.setTo (walshLocatorBitWord (walshLocatorRowParity word column letter cols)) ⟨rfl,rfl⟩
      (by cases walshLocatorRowParity word column letter cols <;> light_side [state,walshLocatorBitWord])
      (by light_time)
  · rintro _ _ _ _ rfl
    light_side [state]
  · light_time
  · light_time


/-- Evaluate every binary locator row, accumulating the little-endian
rank with powers generated in registers. -/
def walshLocatorRankBody (pRow : ℕ) : Stmt :=
  .set 6 (k 1) ;;
  .for 7 (v 4)
    (.call pRow [v 0 +' v 7 *' v 2,v 1,v 2,v 3] 8 ;;
      .set 5 (v 5 +' v 8 *' v 6) ;;
      .set 6 (v 6 +' v 6)) ;;
  .set 0 (v 5)

def walshLocatorRankTime (rows cols : ℕ) : ℕ :=
  rows*(walshLocatorParityRowTime cols+55)+30

theorem walshLocatorRank_meets
    {lim : Limits} {P : Program} {d entry pRow matrix ptr rows cols letter : ℕ} {μ : ℕ → ℤ}
    (word : ℕ → ℕ) (column : ℕ → ℕ → Bool) (freq : Fin rows → Bool)
    (he : P[entry]? = some (walshLocatorRankBody pRow))
    (hRowCode : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d < lim.depth)
    (hWord : ∀ j < cols, μ (ptr+j) = (word j : ℤ))
    (hMatrix : ∀ i < rows, ∀ j < cols,
      μ (matrix+i*cols+j) = walshLocatorBitWord (column i j))
    (hParity : ∀ i : Fin rows, walshLocatorRowParity word (column i.val) letter cols = freq i)
    (hFit : ∀ j < cols, (word j : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : matrix+rows*cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (hLetter : (letter : ℤ) ≤ lim.word)
    (hRows : (rows : ℤ) ≤ lim.word) (hPow : ((2^rows : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [matrix,ptr,cols,letter,rows] μ (walshLocatorRankTime rows cols)
      (fun ret mem => ret = ((walshWordIndex rows freq).val : ℤ) ∧ mem = μ) := by
  apply Meets.of_body he
  have hOne : 1 ≤ lim.word := by
    have hp : (1 : ℤ) ≤ ((2^rows : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
    omega
  let state := fun (i : ℕ) (scratch : ℤ) => State.mk
    (frame [matrix,ptr,cols,letter,rows,walshFrequencyPrefix freq i,((2^i : ℕ) : ℤ),i,scratch]) μ
  let Inv := fun i σ => ∃ scratch, σ = state i scratch
  unfold walshLocatorRankBody walshLocatorRankTime
  light_set (1 : ℤ)
  refine Ends.next (rows*(walshLocatorParityRowTime cols+55)+20)
    (Ends.for Inv rows (walshLocatorParityRowTime cols+43) ?_ ?_ ?_ ?_ hRows ?_) ?_
  · refine ⟨0, ?_⟩
    simp [state,update_frame_setLocal,setLocal,walshFrequencyPrefix]
    exact (frame_append_zeros [↑matrix,↑ptr,↑cols,↑letter,↑rows,0,1,0] 1).symm
  · rintro i σ hi _ ⟨scratch,rfl⟩
    have hn : (i+1)*cols ≤ rows*cols := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hn
    let row := matrix+i*cols
    have hRowSpace : row+cols ≤ lim.space := by dsimp [row]; omega
    have hrowAddr : (row : ℤ) = (matrix : ℤ)+(i : ℤ)*(cols : ℤ) := by simp [row]
    have hMul : (i : ℤ)*(cols : ℤ) ≤ lim.word := by
      have hfit : i*cols ≤ lim.space := by omega
      exact (by exact_mod_cast hfit : (i : ℤ)*(cols : ℤ) ≤ lim.space).trans hSpaceWord
    have hcall := walshLocatorParityRow_meets (d := d+1) word (column i) hRowCode
      hWord (hMatrix i hi) hFit hPtr hRowSpace hSpaceWord hLetter hOne
    light_call hcall using state,hrowAddr with ret mem hpost
    obtain ⟨hret,rfl⟩ := hpost
    rw [hParity ⟨i,hi⟩] at hret
    subst ret
    have hPrefix : walshFrequencyPrefix freq (i+1) =
        walshFrequencyPrefix freq i + if freq ⟨i,hi⟩ then 2^i else 0 := by
      unfold walshFrequencyPrefix
      rw [Finset.sum_range_succ, dif_pos hi]
    have hp' : ((2^(i+1) : ℕ) : ℤ) ≤ lim.word :=
      (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : i+1 ≤ rows) :
        ((2^(i+1) : ℕ) : ℤ) ≤ ((2^rows : ℕ) : ℤ)).trans hPow
    have hbound : (walshFrequencyPrefix freq (i+1) : ℤ) ≤ lim.word :=
      (by exact_mod_cast (walshFrequencyPrefix_lt freq (i+1)).le : _ ≤ ((2^(i+1) : ℕ) : ℤ)).trans hp'
    have hbit : (walshFrequencyPrefix freq (i+1) : ℤ) =
        (walshFrequencyPrefix freq i : ℤ)+walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) := by
      rw [hPrefix]
      cases freq ⟨i,hi⟩ <;> simp [walshLocatorBitWord]
    have hbitBounds : 0 ≤ walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) ∧
        walshLocatorBitWord (freq ⟨i,hi⟩)*((2^i : ℕ) : ℤ) ≤ lim.word := by
      constructor
      · cases freq ⟨i,hi⟩ <;> simp [walshLocatorBitWord]
      · have := Nat.cast_nonneg (α := ℤ) (walshFrequencyPrefix freq i)
        omega
    have hPower : ((2^(i+1) : ℕ) : ℤ) = ((2^i : ℕ) : ℤ)+((2^i : ℕ) : ℤ) := by
      rw [pow_succ, Nat.mul_two, Nat.cast_add]
    have hbitLow : 0 ≤ walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i := by
      exact_mod_cast hbitBounds.1
    have hbitHigh : walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i ≤ lim.word := by
      exact_mod_cast hbitBounds.2
    have hbitZ : (walshFrequencyPrefix freq (i+1) : ℤ) =
        (walshFrequencyPrefix freq i : ℤ)+walshLocatorBitWord (freq ⟨i,hi⟩)*(2 : ℤ)^i := by
      exact_mod_cast hbit
    light_set (walshFrequencyPrefix freq (i+1) : ℤ) using state,hbit,hbitZ
    have hPowerFit : (2 : ℤ)^i+(2 : ℤ)^i ≤ lim.word := by
      have hh : (2 : ℤ)^(i+1) ≤ lim.word := by exact_mod_cast hp'
      simpa [pow_succ,mul_two] using hh
    have hPowerNonneg : 0 ≤ (2 : ℤ)^i := by positivity
    light_set ((2^(i+1) : ℕ) : ℤ) using state,hPower
    refine ⟨?_,walshLocatorBitWord (freq ⟨i,hi⟩),?_⟩
    · simp [setLocal]
    · simp [state,update_frame_setLocal,setLocal, Nat.cast_add]
  · rintro _ _ ⟨scratch,rfl⟩
    have hfit : (walshFrequencyPrefix freq rows : ℤ) ≤ lim.word :=
      (by exact_mod_cast (walshFrequencyPrefix_lt freq rows).le : _ ≤ ((2^rows : ℕ) : ℤ)).trans hPow
    refine Ends.setTo (walshFrequencyPrefix freq rows) ⟨?_,rfl⟩ (by light_side [state]) (by light_time)
    simp [setLocal,walshFrequencyPrefix_full]
  · rintro _ _ _ _ ⟨scratch,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- The XOR computation is the matching-symbol dot product over ZMod 2. -/
theorem walshLocatorRowParity_zmod (word : ℕ → ℕ) (column : ℕ → Bool) (letter j : ℕ) :
    walshBitEquiv (walshLocatorRowParity word column letter j) =
      ∑ i ∈ Finset.range j, if word i = letter then walshBitEquiv (column i) else 0 := by
  induction j with
  | zero => simp [walshLocatorRowParity, walshBitEquiv]
  | succ j ih =>
    rw [walshLocatorRowParity, Finset.sum_range_succ, ← ih]
    by_cases hw : word j = letter
    · cases hc : column j <;>
        cases hb : walshLocatorRowParity word column letter j <;>
        (simp [hw,walshBitEquiv]; try decide)
    · simp [hw]

/-- Store a ZMod 2 entry as the bit tested by the machine. -/
theorem walshLocatorBitWord_val (z : ZMod 2) :
    walshLocatorBitWord (walshBitEquiv.symm z) = (z.val : ℤ) := by
  fin_cases z <;> decide

/-- Run a rectangular binary locator matrix on a raw word stored as its
integer symbols, and return its exact natural Walsh frequency rank. -/
theorem walshLocatorRank_matvec_meets
    {lim : Limits} {P : Program} {d entry pRow matrix ptr rows cols letters : ℕ} {μ : ℕ → ℤ}
    (word : Fin cols → Fin letters) (A : Matrix (Fin rows) (Fin cols) (ZMod 2))
    (letter : Fin letters)
    (he : P[entry]? = some (walshLocatorRankBody pRow))
    (hRowCode : P[pRow]? = some walshLocatorParityRowBody)
    (hDepth : d < lim.depth)
    (hWord : ∀ j : Fin cols, μ (ptr+j.val) = ((word j).val : ℤ))
    (hMatrix : ∀ (i : Fin rows) (j : Fin cols), μ (matrix+i.val*cols+j.val) = ((A i j).val : ℤ))
    (hFit : (letters : ℤ) ≤ lim.word)
    (hPtr : ptr+cols ≤ lim.space) (hSpace : matrix+rows*cols ≤ lim.space)
    (hSpaceWord : (lim.space : ℤ) ≤ lim.word)
    (hRows : (rows : ℤ) ≤ lim.word) (hPow : ((2^rows : ℕ) : ℤ) ≤ lim.word) :
    let address := (walshVectorEquiv rows).symm (A *ᵥ fun j => walshBitEquiv (decide (word j = letter)))
    Meets lim P entry d [matrix,ptr,cols,letter.val,rows] μ (walshLocatorRankTime rows cols)
      (fun ret mem => ret = ((walshWordIndex rows address).val : ℤ) ∧ mem = μ) := by
  intro address
  let w : ℕ → ℕ := fun j => if h : j < cols then (word ⟨j,h⟩).val else 0
  let c : ℕ → ℕ → Bool := fun i j =>
    if hi : i < rows then if hj : j < cols then walshBitEquiv.symm (A ⟨i,hi⟩ ⟨j,hj⟩) else false
    else false
  have hParity (i : Fin rows) : walshLocatorRowParity w (c i.val) letter.val cols = address i := by
    apply walshBitEquiv.injective
    rw [walshLocatorRowParity_zmod, ← Fin.sum_univ_eq_sum_range]
    change _ = (walshVectorEquiv rows address) i
    dsimp only [address]
    rw [Equiv.apply_symm_apply]
    change (∑ j : Fin cols, if w j.val = letter.val then walshBitEquiv (c i.val j.val) else 0) =
      (A *ᵥ fun j => walshBitEquiv (decide (word j = letter))) i
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    have hEq : (word j).val = letter.val ↔ word j = letter := Fin.ext_iff.symm
    have h1 : walshBitEquiv true = 1 := rfl
    have h0 : walshBitEquiv false = 0 := rfl
    by_cases hj : word j = letter <;>
      simp [w,c,i.isLt,j.isLt,hEq,hj,h1,h0]
  exact walshLocatorRank_meets w c address he hRowCode hDepth
    (fun j hj => by simpa [w,hj] using hWord ⟨j,hj⟩)
    (fun i hi j hj => by simpa [c,hi,hj,walshLocatorBitWord_val] using hMatrix ⟨i,hi⟩ ⟨j,hj⟩)
    hParity
    (fun j hj => by simp only [w,dif_pos hj]; have := (word ⟨j,hj⟩).isLt; omega)
    hPtr hSpace hSpaceWord (by have := letter.isLt; omega) hRows hPow


/-- Compute both middle coordinates and the outer frequency from the raw
selector words. Right reads swap the middle coordinates at packing time.
The sink receives its context followed by the packed middle and frequency. -/
def walshBandLocatorRanksBody (pRank pSink : ℕ) : Stmt :=
  .call pRank [v 0,v 2,v 6,k 3,v 4] 10 ;;
  .call pRank [v 0,v 3,v 6,k 2,v 4] 11 ;;
  .call pRank [v 1,v 3,v 6,k 1,v 5] 12 ;;
  .ite (v 8 =' k 1)
    (.call pSink [v 9,v 10 +' v 7 *' v 11,v 12] 0)
    (.call pSink [v 9,v 11 +' v 7 *' v 10,v 12] 0)



/-- Load static lookup fields from the caller's context while forwarding
the computed middle and frequency ranks directly in registers.
The context is [base, n, p, width, start, vertices, fr, powers, bits]. -/
def walshRankedLookupContextBody (pLookup : ℕ) : Stmt :=
  .call pLookup [M (v 0),M (v 0 +' k 1),M (v 0 +' k 2),M (v 0 +' k 3),
    M (v 0 +' k 4),M (v 0 +' k 5),v 1,v 2,M (v 0 +' k 6),M (v 0 +' k 7),M (v 0 +' k 8)] 0


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter

/-- Exact fuel of the three locator maps, context load, and ranked lookup. -/
def walshBandLookupFuel (M k rank p bits : ℕ) : ℕ :=
  2*walshLocatorRankTime M (M+k)+walshLocatorRankTime k (M+k)+
    (emodTime rank p+exactQuotientTime bits+walshNativeLookupTime+90+50)+115


theorem walshUnitLocatorDim_le {x : OracleInst} {index : ℕ} (hp : 0 < x.p) (_hn : 0 < x.n)
    (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2) :
    let layout := oracleUnitPackedLayout x index hp
    layout.middleBits ≤ 3*(Nat.log 2 x.n+1) ∧ layout.outerBits ≤ 3*(Nat.log 2 x.n+1) := by
  intro layout
  let L := Nat.log 2 x.n+1
  have hpow : x.n^3 ≤ 2^(3*L) := by
    rw [Nat.mul_comm 3 L, pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x.n).le 3
  have hnp : x.n*x.p ≤ x.n^3 := by
    calc
      _ ≤ x.n*x.n^2 := Nat.mul_le_mul_left x.n hpn
      _ = _ := by ring
  have hside := (oracleUnitSide_bounds hp).2.1
  constructor
  · change Nat.clog 4 (x.s*x.p) ≤ 3*L
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 4)).mpr
    exact ((Nat.mul_le_mul_right _ hsn).trans (hnp.trans hpow)).trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
  · change Nat.clog 2 (x.n*oracleUnitSide x.p) ≤ 3*L
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.mul_le_mul_left _ hside).trans (hnp.trans hpow))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter

open APSP.PriceCertificate in
/-- The exact channel set follows the normalized binary entropy rate at
the trial threshold, with only the finite cutoff factor. -/
theorem selectorLowChannels_le_entropyRate (M cutoff : ℕ) (v : ℝ)
    (hcut : 0 < cutoff) (hhalf : cutoff-1 ≤ M) (hv : v ≤ 1/2)
    (hratio : ((cutoff-1 : ℕ) : ℝ)/(2*M : ℕ) ≤ v) :
    ((lowRunChannels M cutoff).card : ℝ) ≤
      (cutoff : ℝ)*((2 : ℝ)^(2*M : ℕ))^(binomialEntropy 1 v) := by
  let N := 2*M
  let z := ((cutoff-1 : ℕ) : ℝ)/N
  have hz : 0 ≤ z := by unfold z; positivity
  have hzv : z ≤ v := hratio
  have hv0 : 0 ≤ v := hz.trans hzv
  have hvHalf : v ≤ (2 : ℝ)⁻¹ := by simpa only [one_div] using hv
  have hm := Real.binEntropy_strictMonoOn.monotoneOn
    ⟨hz,hzv.trans hvHalf⟩ ⟨hv0,hvHalf⟩ hzv
  have hN : cutoff-1 ≤ N := by unfold N; omega
  have hentropy : selectionEntropy N (cutoff-1) ≤ (N : ℝ)*Real.binEntropy v := by
    rw [selectionEntropy_eq_binary _ _ hN]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog,
      z, neg_mul, sub_eq_add_neg] using hm
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hscale : Real.exp ((N : ℝ)*Real.binEntropy v) = ((2 : ℝ)^N)^(binomialEntropy 1 v) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    congr 1
    rw [binomialEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [div_one, one_mul]
    field_simp
    simp only [Real.negMulLog]
    ring
  calc
    _ ≤ (cutoff : ℝ)*Real.exp (selectionEntropy N (cutoff-1)) := lowRunChannels_entropy_upper M cutoff hcut hhalf
    _ ≤ (cutoff : ℝ)*Real.exp ((N : ℝ)*Real.binEntropy v) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hentropy) (by positivity)
    _ = _ := by rw [hscale]


open APSP.PriceCertificate in
/-- The low scalar contraction spends the binary channel entropy. The
saved low-read ledger also pays the nonnegative selector-shape loss. -/
theorem selectorLowChannelRate_le_saved (phase poolCharge : ℝ) (hphase : 0 ≤ phase) :
    let b := fullFoldWitnessBlockExponent
    let ψ := binomialEntropy 1 (8024845640000000/10^17)
    (3-b-poolCharge)+(b+phase)*ψ ≤
      3-(savedFullFoldPhaseSavings phase).get ⟨8, by simp [savedFullFoldPhaseSavings]⟩-poolCharge := by
  intro b ψ
  have he : 0 ≤ b+phase := by unfold b fullFoldWitnessBlockExponent; positivity
  have hsmall : 0 ≤ (b+phase)*(1/10^13) := mul_nonneg he (by norm_num)
  simp only [savedFullFoldPhaseSavings]
  norm_num [b, ψ, fullFoldWitnessBlockExponent] at hsmall ⊢
  linarith only [hsmall, hphase]

/-- The rounded witness blocking gives at most twice the unrounded
block count. -/
theorem selectorWitnessBlockCount_le {n : ℕ} (hn : 1 ≤ n) :
    (walshNativeBlockCount n (fullFoldWitnessBlock n) : ℝ) ≤
      2*(n : ℝ)^(1-fullFoldWitnessBlockExponent) := by
  let b := fullFoldWitnessBlockExponent
  let s := fullFoldWitnessBlock n
  let blocks := walshNativeBlockCount n s
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hsLower,_,hsPos,hsLe⟩ := fullFoldWitnessBlock_bounds hn
  have hcap := walshNativeBlockCount_mul_cap_le (show 0 < n by omega) (show 0 < s from hsPos)
  rw [min_eq_left hsLe] at hcap
  change (blocks : ℝ) ≤ 2*(n : ℝ)^(1-b)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hnR b)
  calc
    (blocks : ℝ)*(n : ℝ)^b ≤ (blocks : ℝ)*s := mul_le_mul_of_nonneg_left hsLower (by positivity)
    _ ≤ 2*(n : ℝ) := by exact_mod_cast hcap
    _ = (2*(n : ℝ)^(1-b))*(n : ℝ)^b := by
      rw [mul_assoc, ← Real.rpow_add hnR, sub_add_cancel, Real.rpow_one]

/-- A schedule with one request per block and matrix position has the
unmodified block-major request exponent. -/
theorem selectorWitnessBlockMajorRequests_le {n : ℕ} (hn : 1 ≤ n) :
    ((walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n : ℕ) : ℝ) ≤
      2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
  let b := fullFoldWitnessBlockExponent
  let blocks := walshNativeBlockCount n (fullFoldWitnessBlock n)
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hblockR : (blocks : ℝ) ≤ 2*(n : ℝ)^(1-b) := selectorWitnessBlockCount_le hn
  calc
    _ = (blocks : ℝ)*(n : ℝ)^2 := by push_cast; ring
    _ ≤ (2*(n : ℝ)^(1-b))*(n : ℝ)^2 := mul_le_mul_of_nonneg_right hblockR (by positivity)
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add hnR]
      congr 2
      unfold b
      ring



/-- Count the exact low-channel set, including all degree and split
positions, plus the binomial weights and final signed contraction. -/
theorem selectorLowEntryTime_le (M cutoff : ℕ) (len : ℕ → ℕ)
    (hc : cutoff ≤ Fintype.card (LowRunSite M))
    (order : ∀ i : Fin cutoff, Fin (len i.val) ≃ SelectorLowDotJob M i.val) :
    selectorLowEntryTime (Fintype.card (LowRunSite M)) cutoff len ≤
      400*((lowRunChannels M cutoff).card+1)*(Fintype.card (LowRunSite M)+1)^3 := by
  let S := Fintype.card (LowRunSite M)+1
  let C := (lowRunChannels M cutoff).card
  have hS : 1 ≤ S := by unfold S; omega
  have hcut : cutoff ≤ S := hc.trans (Nat.le_succ _)
  have hdot := selectorLowCoefficientBatchTime_le M cutoff len order
  have hweights := selectorLowResidualWeightsTime_le hc
  have hpoly : cutoff*(48*(C*cutoff)+75) ≤ S*(48*(C*S)+75) := by
    gcongr
  have hS3 : S ≤ S^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < S by omega) (by decide : 1 ≤ 3)
  have hS23 : C*S^2 ≤ C*S^3 := Nat.mul_le_mul_left C
    (Nat.pow_le_pow_right (show 0 < S by omega) (by decide : 2 ≤ 3))
  have hOne := hS.trans hS3
  have hCS : 0 ≤ C*S^3 := Nat.zero_le _
  calc
    _ ≤ S*(48*(C*S)+75)+20+120*S^3+(48*S+25)+100 := by
      unfold selectorLowEntryTime selectorLowDotTime
      exact Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (hdot.trans (Nat.add_le_add_right hpoly _)) hweights) (by omega)) _
    _ ≤ _ := by
      change S*(48*(C*S)+75)+20+120*S^3+(48*S+25)+100 ≤ 400*(C+1)*S^3
      nlinarith only [hS3,hS23,hOne,hCS]

/-- Charge the actual low scalar entry at any positive part of the
overhead reserve, given the scheduled low-channel count. -/
theorem selectorLowEntryScheduleFuel_le {Job : Type*} (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (calls : Finset Job) (M cutoff : Job → ℕ) (len : Job → ℕ → ℕ)
      (rate : ℝ),
      (∀ j ∈ calls, M j ≤ 3*(Nat.log 2 n+1)) →
      (∀ j ∈ calls, cutoff j ≤ Fintype.card (LowRunSite (M j))) →
      (∀ j ∈ calls, ∀ i : Fin (cutoff j), Fin (len j i.val) ≃ SelectorLowDotJob (M j) i.val) →
      (∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)) ≤ C*(n : ℝ)^rate →
      (∑ j ∈ calls, (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ)) ≤
        (C*(137200*(2/Real.log 2)^3))*(n : ℝ)^(rate+δ) := by
  let D : ℝ := 137200*(2/Real.log 2)^3
  have hD : 0 ≤ D := by unfold D; positivity
  have hlog := (isLittleO_log_rpow_rpow_atTop 3 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat, eventually_ge_atTop (2 : ℕ)] with n hsmall hn
  intro calls M cutoff len rate hdim hc horder hcount
  let L := Nat.log 2 n+1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpos : (0 : ℝ) < n := zero_lt_one.trans_le hnR
  have hnlog : (Real.log n)^3 ≤ (n : ℝ)^δ := by
    have hnonneg : 0 ≤ (n : ℝ)^δ := Real.rpow_nonneg hpos.le _
    have he : (Real.log (n : ℝ))^(3 : ℝ) = (Real.log (n : ℝ))^(3 : ℕ) :=
      Real.rpow_natCast _ 3
    apply (le_abs_self _).trans
    simpa only [he, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hsmall
  have hLlog : (L : ℝ) ≤ 2/Real.log 2*Real.log n := by
    have h := APSP.PriceCertificate.equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
    norm_num [L] at h ⊢
    exact h
  have hscale : (137200 : ℝ)*(L : ℝ)^3 ≤ D*(Real.log n)^3 := by
    rw [show D*(Real.log n)^3 = 137200*(2/Real.log 2*Real.log n)^3 by unfold D; ring]
    gcongr
  have hsingle (j : Job) (hj : j ∈ calls) :
      (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ) ≤
        ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)*(137200*(L : ℝ)^3) := by
    have hS : Fintype.card (LowRunSite (M j))+1 ≤ 7*L := by
      have hM : M j ≤ 3*L := hdim j hj
      have hL : 1 ≤ L := by unfold L; omega
      simp only [LowRunSite, Fintype.card_sum, Fintype.card_fin]
      omega
    let S := Fintype.card (LowRunSite (M j))+1
    let B := (lowRunChannels (M j) (cutoff j)).card+1
    have hb : selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) ≤
        400*B*(7*L)^3 :=
      (selectorLowEntryTime_le (M j) (cutoff j) (len j) (hc j hj) (horder j hj)).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
    have hbR : (selectorLowEntryTime (Fintype.card (LowRunSite (M j))) (cutoff j) (len j) : ℝ) ≤
        400*(B : ℝ)*(7*(L : ℝ))^3 := by exact_mod_cast hb
    exact hbR.trans_eq (by simp only [B, Nat.cast_add, Nat.cast_one]; ring)
  calc
    _ ≤ ∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ)*(137200*(L : ℝ)^3) :=
      Finset.sum_le_sum hsingle
    _ = (∑ j ∈ calls, ((lowRunChannels (M j) (cutoff j)).card+1 : ℝ))*(137200*(L : ℝ)^3) :=
      (Finset.sum_mul ..).symm
    _ ≤ (C*(n : ℝ)^rate)*(D*(n : ℝ)^δ) := by
      exact mul_le_mul hcount (hscale.trans (mul_le_mul_of_nonneg_left hnlog hD)) (by positivity) (by positivity)
    _ = (C*D)*(n : ℝ)^(rate+δ) := by rw [Real.rpow_add hpos]; ring


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2
open Filter

/-- Uniform charge for a round starting with at most `Q` live primes. -/
def fullFoldRoundTime (N blocks Q oracleTime : ℕ) : ℕ :=
  Q*(oracleTime+tAggr N blocks+150)+tArgmin N Q+180

theorem fullFoldRoundTime_mono {q Q : ℕ} (hq : q ≤ Q) (N blocks oracleTime : ℕ) :
    fullFoldRoundTime N blocks q oracleTime ≤ fullFoldRoundTime N blocks Q oracleTime := by
  unfold fullFoldRoundTime tArgmin
  gcongr

/-- Exact stage charge with a uniform per-oracle bound, including initialization
and marking. The greedy cost uses the initial pool size for every round. -/
def fullFoldStageTime (N blocks floor Q rounds guard oracleTime : ℕ) : ℕ :=
  let len := blocks*N
  dyadicCeilTime guard+foldedStageInitTime floor len+14+
    (((rounds*(fullFoldRoundTime N blocks Q oracleTime+100)+20)+
      (oracleTime+(trialMinScanTime (Q-rounds) len oracleTime+trialClassifyTime len+25)+60)+80)+
      2*(blocks*(45*N+80)+20)+100)+80

theorem fullFoldStageTime_affine (N blocks floor Q rounds guard oracleTime : ℕ) :
    fullFoldStageTime N blocks floor Q rounds guard oracleTime =
      fullFoldStageTime N blocks floor Q rounds guard 0+
        (rounds*Q+(Q-rounds)+1)*oracleTime := by
  simp only [fullFoldStageTime,fullFoldRoundTime,trialMinScanTime]
  ring

/-- Total host charge from prepared parameters, up to the terminal flag copy. -/
def fullFoldFlagTime (N blocks floor Q rounds guard oracleTime : ℕ) : ℕ :=
  let len := blocks*N
  blockBitsTime len+(fillTime len+fillTime N+
    (Nat.log 2 len+1)*(fullFoldStageTime N blocks floor Q rounds guard oracleTime+70)+115)+
    45+copyTime N+60

theorem fullFoldFlagTime_affine (N blocks floor Q rounds guard oracleTime : ℕ) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime =
      fullFoldFlagTime N blocks floor Q rounds guard 0+
        (Nat.log 2 (blocks*N)+1)*(rounds*Q+(Q-rounds)+1)*oracleTime := by
  unfold fullFoldFlagTime
  rw [fullFoldStageTime_affine N blocks floor Q rounds guard oracleTime]
  ring

theorem fullFoldFlagTime_le {N blocks floor Q rounds guard oracleTime : ℕ} (hQ : Q ≤ floor) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      fullFoldFlagTime N blocks floor Q rounds guard 0+
        (Nat.log 2 (blocks*N)+1)*((rounds+1)*floor+1)*oracleTime := by
  rw [fullFoldFlagTime_affine]
  have h : rounds*Q+(Q-rounds)+1 ≤ (rounds+1)*floor+1 := by
    rw [Nat.add_mul, Nat.one_mul]
    have hm := Nat.mul_le_mul_left rounds hQ
    have hs := Nat.sub_le Q rounds
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)) _


/-- Bound the host's work exclusive of counting calls. Keeping both block
dimensions visible lets the bound apply before specialization to a witness. -/
theorem fullFoldStageTime_without_oracle_le {N blocks floor Q rounds guard : ℕ} (hQ : Q ≤ floor) :
    fullFoldStageTime N blocks floor Q rounds guard 0 ≤
      1000*(rounds+1)*(floor+1)*
        (blocks*N+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1) := by
  let len := blocks*N
  let lg := Nat.log 2 (2*floor)
  let ell := Nat.clog 2 guard
  have hArg : tArgmin N Q ≤ floor*(30*N+30)+10 := by
    unfold tArgmin
    gcongr
  have hRound : fullFoldRoundTime N blocks Q 0+100 ≤
      floor*(30*len+60*N+190)+290 := by
    unfold fullFoldRoundTime tAggr
    have hStep : Q*(0+(N*(30*blocks+30)+10)+150) ≤
        floor*(30*len+30*N+160) := by
      rw [show 0+(N*(30*blocks+30)+10)+150 = 30*len+30*N+160 by dsimp [len]; ring]
      gcongr
    have hSplit : floor*(30*len+30*N+160)+floor*(30*N+30) =
        floor*(30*len+60*N+190) := by ring
    omega
  have hSieve : sieveTime (2*floor-1) ≤ 30*floor*(lg+5)+35 := by
    unfold sieveTime
    rw [show 30*floor = 15*(2*floor) by ring]
    gcongr
    all_goals first | exact Nat.sub_le _ _ | exact Nat.log_mono_right (Nat.sub_le _ _)
  have hInit : foldedStageInitTime floor len ≤ 30*floor*(lg+5)+60*floor+13*len+83 := by
    unfold foldedStageInitTime tPoolFilter fillTime
    have hEq : 30*(2*floor) = 60*floor := by ring
    omega
  have hMin : trialMinScanTime (Q-rounds) len 0 ≤ floor*(32*len+44)+6 := by
    unfold trialMinScanTime trialMinUpdateTime
    have h := Nat.mul_le_mul_right (32*len+44) ((Nat.sub_le Q rounds).trans hQ)
    simpa only [zero_add,add_assoc] using Nat.add_le_add_right h 6
  have hUpdate : 2*(blocks*(45*N+80)+20)+100 = 90*len+160*blocks+140 := by
    dsimp [len]
    ring
  have hRtimes := Nat.mul_le_mul_left rounds hRound
  have hMain : fullFoldStageTime N blocks floor Q rounds guard 0 ≤
      12*ell+8+(30*floor*(lg+5)+60*floor+13*len+83)+14+
      (rounds*(floor*(30*len+60*N+190)+290)+20)+
      (floor*(32*len+44)+6+(48*len+6)+25+60)+80+(90*len+160*blocks+140)+80 := by
    unfold fullFoldStageTime dyadicCeilTime trialClassifyTime
    change 12*ell+8+foldedStageInitTime floor len+14+
      (((rounds*(fullFoldRoundTime N blocks Q 0+100)+20)+
      (0+(trialMinScanTime (Q-rounds) len 0+(48*len+6)+25)+60)+80)+
      2*(blocks*(45*N+80)+20)+100)+80 ≤ _
    rw [show ∀ a : ℕ, a+2*(blocks*(45*N+80)+20)+100 = a+(90*len+160*blocks+140) by
      intro a
      rw [Nat.add_assoc,hUpdate]]
    omega
  refine hMain.trans ?_
  change _ ≤ 1000*(rounds+1)*(floor+1)*(len+N+blocks+lg+ell+1)
  ring_nf
  omega


set_option maxRecDepth 4000 in
theorem fullFoldFlagTime_combined_le {N blocks floor Q rounds guard oracleTime : ℕ}
    (hQ : Q ≤ floor) :
    fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      2000*(Nat.log 2 (blocks*N)+1)*(rounds+1)*(floor+1)*
        (oracleTime+blocks*N+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1) := by
  let len := blocks*N
  let k := Nat.log 2 len+1
  let L := len+N+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1
  let charge := 1000*(rounds+1)*(floor+1)*L
  have hStage : fullFoldStageTime N blocks floor Q rounds guard 0 ≤ charge :=
    fullFoldStageTime_without_oracle_le hQ
  have hMul := Nat.mul_le_mul_left k hStage
  have hBits : Nat.size len ≤ k :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) len)
  have hBase : fullFoldFlagTime N blocks floor Q rounds guard 0 ≤ k*charge+90*k+13*len+29*N+252 := by
    unfold fullFoldFlagTime
    change blockBitsTime len+(fillTime len+fillTime N+
      k*(fullFoldStageTime N blocks floor Q rounds guard 0+70)+115)+45+copyTime N+60 ≤ _
    rw [Nat.mul_add]
    simp only [blockBitsTime,fillTime,copyTime]
    omega
  have hBound : fullFoldFlagTime N blocks floor Q rounds guard oracleTime ≤
      k*charge+90*k+13*len+29*N+252+k*((rounds+1)*floor+1)*oracleTime := by
    apply (fullFoldFlagTime_le hQ).trans
    exact Nat.add_le_add_right hBase _
  have hRest : k*charge+90*k+13*len+29*N+252+
      k*((rounds+1)*floor+1)*oracleTime ≤ 2000*k*(rounds+1)*(floor+1)*(oracleTime+L) := by
    have hk : 1 ≤ k := by dsimp [k]; omega
    have hz : len+N+1 ≤ L := by dsimp [L]; omega
    have hg := Nat.mul_le_mul_left k hz
    have hp := Nat.mul_le_mul_right len hk
    have hn := Nat.mul_le_mul_right N hk
    have ho := Nat.mul_le_mul_right oracleTime hk
    dsimp only [charge]
    ring_nf at hg hp hn ho ⊢
    omega
  exact Nat.le_trans hBound (by simpa only [k,L,len,add_assoc] using hRest)


/-- Once the witness size bounds are applied, the host work has strict
headroom at the target endpoint. The constant absorbs the fixed round count
and the constants in the prime-window and logarithm bounds. -/
theorem fullFoldFlagTime_witnessOverhead_le
    {n blocks floor Q guard : ℕ} {C : ℝ} (hn : 1 ≤ n) (hC : 0 ≤ C) (hQ : Q ≤ floor)
    (hBlocks : blocks = (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n)
    (hWindow : (floor : ℝ)+1 ≤ C*(n : ℝ)^(1/100 : ℝ))
    (hLog : ((Nat.log 2 (blocks*(n*n))+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^(1/100 : ℝ))
    (hOther : ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤
      C*(n : ℝ)^(1/100 : ℝ)) :
    (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard 0 : ℝ) ≤
      (2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C))*(n : ℝ)^(2.98 : ℝ) := by
  have hLen : ((blocks*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := by
    simpa only [hBlocks,walshNativeBlockCount,Nat.mul_assoc] using selectorWitnessBlockMajorRequests_le hn
  let b := fullFoldWitnessBlockExponent
  let rate := (3 : ℝ)-b
  let e : ℝ := 1/100
  let R : ℕ := fullFoldWitnessPrimeRounds-1
  let k := Nat.log 2 (blocks*(n*n))+1
  let L := blocks*(n*n)+n*n+blocks+Nat.log 2 (2*floor)+Nat.clog 2 guard+1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hRate2 : (2 : ℝ) ≤ rate := by norm_num [rate,b,fullFoldWitnessBlockExponent]
  have hRateE : e ≤ rate := by norm_num [e,rate,b,fullFoldWitnessBlockExponent]
  have hN : (n : ℝ)^2 ≤ (n : ℝ)^rate := by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le hnR hRate2
  have hB : (blocks : ℝ) ≤ 2*(n : ℝ)^rate := by
    have hLe : blocks ≤ blocks*(n*n) := Nat.le_mul_of_pos_right _ (by positivity)
    exact (Nat.cast_le.2 hLe).trans hLen
  have hL : (L : ℝ) ≤ (5+C)*(n : ℝ)^rate := by
    have hLogLe := hOther.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR hRateE) hC)
    change ((blocks*(n*n) : ℕ) : ℝ) ≤ 2*(n : ℝ)^rate at hLen
    dsimp only [L]
    push_cast at hLogLe hLen ⊢
    linarith only [hLen,hN,hB,hLogLe]
  have hCharge : (fullFoldFlagTime (n*n) blocks floor Q R guard 0 : ℝ) ≤
      2000*(k : ℝ)*(R+1)*(floor+1)*(L : ℝ) := by
    have h := fullFoldFlagTime_combined_le (N := n*n) (blocks := blocks)
      (rounds := R) (guard := guard) (oracleTime := 0) hQ
    exact_mod_cast (show fullFoldFlagTime (n*n) blocks floor Q R guard 0 ≤
      2000*k*(R+1)*(floor+1)*L by simpa only [zero_add] using h)
  have hR : (R : ℝ)+1 = (fullFoldWitnessPrimeRounds : ℝ) := by norm_num [R,fullFoldWitnessPrimeRounds]
  rw [hR] at hCharge
  refine hCharge.trans ?_
  calc
    _ ≤ 2000*(C*(n : ℝ)^e)*(fullFoldWitnessPrimeRounds : ℝ)*
        (C*(n : ℝ)^e)*((5+C)*(n : ℝ)^rate) := by gcongr
    _ = (2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C))*(n : ℝ)^(e+e+rate) := by
      rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hnR
      norm_num [e,rate,b,fullFoldWitnessBlockExponent]

/-- A polynomial gap-bit bound at exponent (1/200) leaves ample room
for the pool interval at exponent (1/100). -/
theorem fullFoldWitnessPrimeWindow_le {n cutoff gapBits : ℕ} {C : ℝ}
    (hn : 1 ≤ n) (hc : 2 ≤ cutoff) (hC : 0 ≤ C)
    (hgap : (gapBits : ℝ) ≤ C*(n : ℝ)^(1/200 : ℝ)) :
    (foldedPrimePoolStart cutoff gapBits (fullFoldWitnessBlock n)
      fullFoldWitnessPrimeRounds : ℝ)+1 ≤
      (2*cutoff+72*C+1)*(n : ℝ)^(1/100 : ℝ) := by
  obtain ⟨_, hs, hp, _⟩ := fullFoldWitnessBlock_bounds hn
  let b := fullFoldWitnessBlockExponent
  let e : ℝ := b / fullFoldWitnessPrimeRounds
  have hb : 0 ≤ b := by norm_num [b, fullFoldWitnessBlockExponent]
  have hx := foldedPrimePoolStart_le_scale cutoff gapBits (fullFoldWitnessBlock n)
    fullFoldWitnessPrimeRounds n b hc (by omega) (by decide) hn hb hs
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : e ≤ (1/200 : ℝ) := by
    norm_num [e, b, fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds]
  have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/100)
  have hm : 72*(gapBits : ℝ)*(n : ℝ)^e ≤ 72*C*(n : ℝ)^(1/100 : ℝ) := by
    calc
      _ ≤ 72*(C*(n : ℝ)^(1/200 : ℝ))*(n : ℝ)^(1/200 : ℝ) := by
        gcongr
      _ = _ := by
        rw [← mul_assoc (72 : ℝ) C, mul_assoc, mul_assoc,
          ← Real.rpow_add (by positivity)]
        norm_num
        ring
  have hc' := mul_le_mul_of_nonneg_left hOne (by positivity : (0 : ℝ) ≤ 2*cutoff+1)
  change _ ≤ 2*cutoff+72*gapBits*(n : ℝ)^e at hx
  linarith only [hx, hm, hc']

/-- Both prime-schedule logarithms are absorbed by the interval bound. -/
theorem fullFoldWitnessPrimeWindow_logs_le {floor guard : ℕ}
    (hf : floor = 2 ^ Nat.clog 2 guard) :
    Nat.log 2 (2*floor)+Nat.clog 2 guard+1 ≤ 3*(floor+1) := by
  have hl := Nat.log_le_self 2 (2*floor)
  have hc : Nat.clog 2 guard ≤ floor := hf ▸
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  omega

/-- A uniform subpower bound for the bit lengths of polynomially bounded
integers. The same constant serves the gap bound and the host arena. -/
theorem fullFoldHostPolyBits_le (degree : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      ((Nat.log 2 u+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^δ := by
  let C := ((degree : ℝ)+1)/Real.log 2
  have hC : 0 ≤ C := div_nonneg (by positivity) (Real.log_pos (by norm_num)).le
  refine ⟨C,hC,?_⟩
  have hlog := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  filter_upwards [hlog,eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro u hu
  have hlog' : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hn)
  exact (APSP.PriceCertificate.equalityStageBudget_log_le hn2 hu).trans
    (mul_le_mul_of_nonneg_left hlog' hC)

/-- The polynomial input restriction suffices for a uniform exponent bound
on the actual prime window and its associated logarithmic charges. -/
theorem fullFoldWitnessSchedulePoly_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2 ^ Nat.clog 2 guard
      (floor : ℝ)+1 ≤ C*(n : ℝ)^(1/100 : ℝ) ∧
        ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤
          C*(n : ℝ)^(1/100 : ℝ) := by
  obtain ⟨D,hD,hD'⟩ := fullFoldHostPolyBits_le degree (δ := 1/200) (by norm_num)
  let A : ℝ := 2*cutoff+72*((inflation : ℝ)*D)+1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨3*A,by positivity,?_⟩
  filter_upwards [hD',eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro u hu guard floor
  have hs : Nat.size u ≤ Nat.log 2 u+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) u)
  have hg : (scheduleGapBits inflation u : ℝ) ≤
      ((inflation : ℝ)*D)*(n : ℝ)^(1/200 : ℝ) := by
    rw [scheduleGapBits, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hs).trans (hn u hu)) (by positivity)
  have hf := fullFoldWitnessPrimeWindow_le hn1 hc (show 0 ≤ (inflation : ℝ)*D by positivity) hg
  rw [foldedPrimePoolStart_eq_scheduleGuard] at hf
  change (floor : ℝ)+1 ≤ A*(n : ℝ)^(1/100 : ℝ) at hf
  have hl : ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) ≤ 3*((floor : ℝ)+1) := by
    exact_mod_cast fullFoldWitnessPrimeWindow_logs_le (show floor = 2^Nat.clog 2 guard from rfl)
  constructor
  · exact hf.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · linarith only [hl,hf]

theorem fullFoldWitnessArena_le {n : ℕ} (hn : 1 ≤ n) :
    ((n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n)*(n*n) ≤ n^3 := by
  have hs := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hb : (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n ≤ n := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [Nat.succ_mul]
    have hm : n ≤ n*fullFoldWitnessBlock n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using Nat.mul_le_mul_right (n*n) hb

/-- All internal host work other than oracle execution has strict exponent
headroom for the actual witness schedule and block count. -/
theorem fullFoldFlagTime_schedulePoly_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n
      ∀ Q ≤ floor,
        (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard 0 : ℝ) ≤
          K*(n : ℝ)^(2.98 : ℝ) := by
  obtain ⟨A,hA,hSchedule⟩ := fullFoldWitnessSchedulePoly_le cutoff inflation degree hc
  obtain ⟨B,hB,hArena⟩ := fullFoldHostPolyBits_le 3 (δ := 1/100) (by norm_num)
  let C := max A B
  have hC : 0 ≤ C := hA.trans (le_max_left _ _)
  refine ⟨2000*(fullFoldWitnessPrimeRounds : ℝ)*C^2*(5+C),by positivity,?_⟩
  filter_upwards [hSchedule,hArena,eventually_ge_atTop (1 : ℕ)] with n hn hnArena hn1
  intro u hu guard floor blocks Q hQ
  have hLen : blocks*(n*n) ≤ n^3 := fullFoldWitnessArena_le hn1
  have ⟨hf,hl⟩ := hn u hu
  have hAp := mul_le_mul_of_nonneg_right (le_max_left A B)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ))
  have hBp := mul_le_mul_of_nonneg_right (le_max_right A B)
    (Real.rpow_nonneg (Nat.cast_nonneg n) (1/100 : ℝ))
  exact fullFoldFlagTime_witnessOverhead_le hn1 hC hQ rfl (hf.trans hAp)
    ((hnArena _ hLen).trans hBp) (hl.trans hAp)

/-- The dyadic prime window retains its exact power charge, with an
arbitrarily small positive allowance for the input bit length. -/
theorem fullFoldWitnessSchedulePoly_sharp (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      (floor : ℝ)+1 ≤ C*(n : ℝ)^(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+δ) := by
  obtain ⟨D,hD,hD'⟩ := fullFoldHostPolyBits_le degree hδ
  let η : ℝ := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  let A : ℝ := 2*cutoff+72*((inflation : ℝ)*D)+1
  refine ⟨A,by dsimp [A]; positivity,?_⟩
  filter_upwards [hD',eventually_ge_atTop (1 : ℕ)] with n hn hn1
  intro u hu guard floor
  have hs : Nat.size u ≤ Nat.log 2 u+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) u)
  have hg : (scheduleGapBits inflation u : ℝ) ≤ ((inflation : ℝ)*D)*(n : ℝ)^δ := by
    rw [scheduleGapBits, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Nat.cast_le.2 hs).trans (hn u hu)) (by positivity)
  obtain ⟨_,hs',hp,_⟩ := fullFoldWitnessBlock_bounds hn1
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by norm_num [fullFoldWitnessBlockExponent]
  have hf := foldedPrimePoolStart_le_scale cutoff (scheduleGapBits inflation u)
    (fullFoldWitnessBlock n) fullFoldWitnessPrimeRounds n fullFoldWitnessBlockExponent
    hc (by omega) (by decide) hn1 hb hs'
  rw [foldedPrimePoolStart_eq_scheduleGuard] at hf
  change (floor : ℝ) ≤ 2*cutoff+72*(scheduleGapBits inflation u : ℝ)*(n : ℝ)^η at hf
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hOne : 1 ≤ (n : ℝ)^(η+δ) :=
    Real.one_le_rpow hnR (add_nonneg (by dsimp [η]; positivity) hδ.le)
  have hm : 72*(scheduleGapBits inflation u : ℝ)*(n : ℝ)^η ≤
      72*((inflation : ℝ)*D)*(n : ℝ)^(η+δ) := by
    calc
      _ ≤ 72*(((inflation : ℝ)*D)*(n : ℝ)^δ)*(n : ℝ)^η := by gcongr
      _ = _ := by rw [Real.rpow_add (by positivity)]; ring
  have hc' := mul_le_mul_of_nonneg_left hOne (by positivity : (0 : ℝ) ≤ 2*cutoff+1)
  change (floor : ℝ)+1 ≤ A*(n : ℝ)^(η+δ)
  dsimp only [A]
  linarith only [hf,hm,hc']

/-- Combine the host charge and the uniform bound for one oracle call,
retaining separate exponents for the schedule and the stage count. -/
theorem fullFoldFlagTime_transfer_le {n N blocks floor Q rounds guard oracleTime : ℕ}
    {A B C K α β γ target : ℝ} (hn : 1 ≤ n) (hQ : Q ≤ floor)
    (hbase : (fullFoldFlagTime N blocks floor Q rounds guard 0 : ℝ) ≤ K*(n : ℝ)^(2.98 : ℝ))
    (hwindow : (floor : ℝ)+1 ≤ A*(n : ℝ)^α)
    (hstages : ((Nat.log 2 (blocks*N)+1 : ℕ) : ℝ) ≤ B*(n : ℝ)^β)
    (horacle : (oracleTime : ℝ) ≤ C*(n : ℝ)^γ)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hsmall : (2.98 : ℝ) ≤ target) (hsum : β+α+γ ≤ target) :
    (fullFoldFlagTime N blocks floor Q rounds guard oracleTime : ℝ) ≤
      (K+B*((rounds : ℝ)+1)*A*C)*(n : ℝ)^target := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : ((rounds+1)*floor+1 : ℕ) ≤ (rounds+1)*(floor+1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have h0 : (fullFoldFlagTime N blocks floor Q rounds guard oracleTime : ℝ) ≤
      (fullFoldFlagTime N blocks floor Q rounds guard 0 : ℝ)+
        ((Nat.log 2 (blocks*N)+1 : ℕ) : ℝ)*(((rounds : ℝ)+1)*((floor : ℝ)+1))*oracleTime := by
    exact_mod_cast (fullFoldFlagTime_le (N := N) (blocks := blocks) (rounds := rounds)
      (guard := guard) (oracleTime := oracleTime) hQ).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hf)) _)
  refine h0.trans ?_
  calc
    _ ≤ K*(n : ℝ)^(2.98 : ℝ)+
        (B*(n : ℝ)^β)*(((rounds : ℝ)+1)*(A*(n : ℝ)^α))*(C*(n : ℝ)^γ) := by gcongr
    _ = K*(n : ℝ)^(2.98 : ℝ)+(B*((rounds : ℝ)+1)*A*C)*(n : ℝ)^(β+α+γ) := by
      rw [Real.rpow_add (by positivity), Real.rpow_add (by positivity)]
      ring
    _ ≤ _ := by
      rw [add_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hsmall) hK
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hsum) (by positivity)

/-- A strict saving in each of finitely many phases can pay for three
positive power losses uniformly in the input. Including a sentinel keeps
the loss small enough for the fixed host costs, even for empty lists. -/
theorem finitePhaseReserve (a : ℝ) (N : ℕ) (phases : ℕ → List ℝ)
    (strict : ∀ k ≤ N, ∀ s ∈ phases k, a < s) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ k ≤ N, ∀ s ∈ phases k, a + 3*δ ≤ s := by
  classical
  let values := (Finset.range (N+1)).biUnion fun k => (phases k).toFinset
  let pool := insert (a + 3/1000) values
  have hcap : a + 3/1000 ∈ pool := Finset.mem_insert_self _ _
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image pool id ⟨_, hcap⟩
  have hma : a < m := by
    rcases Finset.mem_insert.mp hm with h | h
    · rw [h]
      exact lt_add_of_pos_right _ (by norm_num)
    · obtain ⟨k, hk, hs⟩ := Finset.mem_biUnion.mp h
      exact strict k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) m
        (List.mem_toFinset.mp hs)
  have hmc : m ≤ a + 3/1000 := hmin _ hcap
  refine ⟨(m-a)/3, by linarith only [hma], by linarith only [hmc], ?_⟩
  intro k hk s hs
  have hms : m ≤ s := hmin s (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), List.mem_toFinset.mpr hs⟩))
  linarith only [hms]

/-- The prime factor list has length at most a fixed number of rounds.
Taking the minimum over this finite schedule is independent of n and of
the chosen moduli. No uniform estimate over a continuum of phases is needed. -/
theorem fullFoldPhaseReserve :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
      ∀ k ≤ fullFoldWitnessPrimeRounds, ∀ s ∈ APSP.PriceCertificate.savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds * (k : ℝ)),
        3-2991351881891869/10^15+1/10^12 + 3*δ ≤ s := by
  refine finitePhaseReserve (3-2991351881891869/10^15+1/10^12) fullFoldWitnessPrimeRounds
    (fun k => APSP.PriceCertificate.savedFullFoldPhaseSavings
      (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds * (k : ℝ))) ?_
  intro k hk s hs
  have hη : 0 ≤ fullFoldWitnessBlockExponent/(fullFoldWitnessPrimeRounds : ℝ) := by
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds]
  refine APSP.PriceCertificate.savedFullFoldPhaseSavings_lower _ (by positivity) ?_ s hs
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hk) hη).trans_eq ?_
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds]

/-- Of the three shares of the common reserve, the input-dependent prime
window and the equality stage count use one each. The last share remains
available for the reduction to APSP. -/
theorem fullFoldFlagTime_certified_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    (δ : ℝ) (hδ : 0 < δ) (hcap : δ ≤ 1/1000)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree,
      let guard := scheduleCutoffGuard cutoff inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+fullFoldWitnessBlock n-1)/fullFoldWitnessBlock n
      ∀ Q ≤ floor, ∀ time : ℕ,
        (time : ℝ) ≤ C*(n : ℝ)^(2991351881891869/10^15 -
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) - 3*δ : ℝ) →
        (fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard time : ℝ) ≤
          K*(n : ℝ)^(2991351881891369/10^15-δ : ℝ) := by
  obtain ⟨K,hK,hBase⟩ := fullFoldFlagTime_schedulePoly_le cutoff inflation degree hc
  obtain ⟨A,hA,hWindow⟩ := fullFoldWitnessSchedulePoly_sharp cutoff inflation degree hc hδ
  obtain ⟨B,hB,hStage⟩ := fullFoldHostPolyBits_le 3 hδ
  let R := fullFoldWitnessPrimeRounds-1
  have hR : 0 ≤ (R : ℝ)+1 := by positivity
  refine ⟨K+B*((R : ℝ)+1)*A*C,
    add_nonneg hK (mul_nonneg (mul_nonneg (mul_nonneg hB hR) hA) hC),?_⟩
  filter_upwards [hBase,hWindow,hStage,eventually_ge_atTop (1 : ℕ)] with n hb hw hs hn
  intro u hu guard floor blocks Q hQ time ht
  have hSum : δ+(fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds+δ)+
      (2991351881891869/10^15-fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds-
        1/(2*10^12)-3*δ) ≤ (2991351881891369/10^15-δ : ℝ) := by
    linarith only
  exact fullFoldFlagTime_transfer_le (rounds := R) hn hQ (hb u hu Q hQ) (hw u hu)
    (hs (blocks*(n*n)) (fullFoldWitnessArena_le hn)) ht hK hA hB hC (by linarith only [hcap]) hSum

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp
open Filter

/-- Setup and launch ticks outside the flag host. -/
def fullFoldNativeSetupTime (n u s floor guard exponent : ℕ) : ℕ :=
  let target := n+(s-1)+u
  let bits := Nat.size target
  fullFoldBlockWidthTime n 4460277599590000 100000000000000000+
    scheduleCutoffGuardTime u s fullFoldWitnessPrimeRounds+dyadicCeilTime guard+
    blockBitsTime target+powTableTime bits+
    selectorNatDivmodTime (n+(s-1)) s bits+
    log2Time u+log2Time floor+selectorNatDivmodTime (Nat.log 2 u) exponent bits+660

theorem fullFoldNativeSetupTime_le {n u s floor guard exponent L : ℕ}
    (hL : 1 ≤ L) (hn : Nat.size (n^4460277599590000) ≤ L)
    (hs : Nat.size (4*s) ≤ L) (hu : Nat.size u ≤ L)
    (ht : Nat.size (n+(s-1)+u) ≤ L)
    (hf : Nat.log 2 floor ≤ L) (hg : Nat.clog 2 guard ≤ L) :
    fullFoldNativeSetupTime n u s floor guard exponent ≤ 3000000000000000000*L := by
  have hr : Nat.size ((n+(s-1))/s) ≤ L :=
    (Nat.size_le_size ((Nat.div_le_self ..).trans (Nat.le_add_right ..))).trans ht
  have hlu : Nat.log 2 u ≤ Nat.size u := by
    by_cases h : u = 0
    · simp [h]
    · have hp := Nat.pow_log_le_self 2 h
      have hlt : u < 2^Nat.size u := Nat.size_le.mp le_rfl
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (hp.trans_lt hlt) |>.le
  have hq : Nat.size (Nat.log 2 u/exponent) ≤ L :=
    (Nat.size_le_size ((Nat.div_le_self ..).trans (Nat.log_le_self ..))).trans hu
  have hlog := hlu.trans hu
  unfold fullFoldNativeSetupTime fullFoldBlockWidthTime scheduleCutoffGuardTime dyadicCeilTime
    blockBitsTime powTableTime selectorNatDivmodTime emodTime emodRounds exactQuotientTime
    log2Time cutoffRootTime cappedPowerTime fullFoldWitnessPrimeRounds
  dsimp only
  norm_num1
  omega

private theorem fullFoldNativeSetupMagnitude {n u s degree : ℕ}
    (hn : 2 ≤ n) (hu : u ≤ n^degree) (hs : s ≤ n) :
    let M := n^(max 4460277599590000 (degree+3))
    u ≤ M ∧ 4*s ≤ M ∧ n+(s-1)+u ≤ M := by
  let D := max 4460277599590000 (degree+3)
  have hn1 : 1 ≤ n := by omega
  have hpow {k : ℕ} (hk : k ≤ D) : n^k ≤ n^D := Nat.pow_le_pow_right hn1 hk
  have hnu : u ≤ n^D := hu.trans (hpow (by dsimp [D]; omega))
  have hn4 : 4*s ≤ n^D := by
    have hm : 4 ≤ n*n := by nlinarith
    exact ((Nat.mul_le_mul_left 4 hs).trans (show 4*n ≤ n^3 by
      simpa only [pow_succ,pow_zero,one_mul] using Nat.mul_le_mul_right n hm)).trans
      (hpow (by dsimp [D]; omega))
  have ht : n+(s-1)+u ≤ n^D := by
    let k := max 1 degree
    have hk₁ : n ≤ n^k := by
      simpa only [pow_one] using Nat.pow_le_pow_right hn1 (le_max_left 1 degree)
    have hk₂ : u ≤ n^k := hu.trans (Nat.pow_le_pow_right hn1 (le_max_right 1 degree))
    have hfour : 4 ≤ n^2 := by nlinarith
    calc
      _ ≤ 4*n^k := by omega
      _ ≤ n^(k+2) := by rw [pow_add, Nat.mul_comm (n^k)]; exact Nat.mul_le_mul_right _ hfour
      _ ≤ _ := hpow (by dsimp [D,k]; omega)
  exact ⟨hnu,hn4,ht⟩

theorem fullFoldNativeSetupTime_schedulePoly_le (cutoff inflation degree : ℕ)
    (hc : 2 ≤ cutoff) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, ∀ exponent,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard cutoff inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      (fullFoldNativeSetupTime n u s floor guard exponent : ℝ) ≤ K*(n : ℝ)^(1/100 : ℝ) := by
  let D := max 4460277599590000 (degree+3)
  obtain ⟨A,hA,hbits⟩ := fullFoldHostPolyBits_le D (δ := 1/100) (by norm_num)
  obtain ⟨B,hB,hwindow⟩ := fullFoldWitnessSchedulePoly_le cutoff inflation degree hc
  refine ⟨3000000000000000000*(1+4*A+2*B),by positivity,?_⟩
  filter_upwards [hbits,hwindow,eventually_ge_atTop (2 : ℕ)] with n hnBits hnWindow hn
  intro u hu exponent s guard floor
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  obtain ⟨hnu,hn4,ht⟩ := fullFoldNativeSetupMagnitude hn hu (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hSize (w : ℕ) (hw : w ≤ n^D) : (Nat.size w : ℝ) ≤ A*(n : ℝ)^(1/100 : ℝ) :=
    (Nat.cast_le.2 (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) w))).trans (hnBits w hw)
  let a := Nat.size (n^4460277599590000)
  let b := Nat.size (4*s)
  let c := Nat.size u
  let d := Nat.size (n+(s-1)+u)
  let f := Nat.log 2 floor
  let g := Nat.clog 2 guard
  let L := 1+a+b+c+d+f+g
  have hTarget : n^4460277599590000 ≤ n^D :=
    Nat.pow_le_pow_right hn1 (show 4460277599590000 ≤ D from le_max_left ..)
  have ha := hSize (n^4460277599590000) hTarget
  have hb := hSize (4*s) hn4
  have hcu := hSize u hnu
  have hd := hSize (n+(s-1)+u) ht
  have ⟨hf,hg⟩ := hnWindow u hu
  have hf' : (f : ℝ) ≤ B*(n : ℝ)^(1/100 : ℝ) :=
    (show (f : ℝ) ≤ (floor : ℝ)+1 by
      exact_mod_cast (Nat.log_le_self 2 floor).trans (Nat.le_add_right ..)).trans hf
  have hg' : (g : ℝ) ≤ B*(n : ℝ)^(1/100 : ℝ) :=
    (show (g : ℝ) ≤ ((Nat.log 2 (2*floor)+Nat.clog 2 guard+1 : ℕ) : ℝ) by
      exact_mod_cast (show g ≤ Nat.log 2 (2*floor)+Nat.clog 2 guard+1 by dsimp [g]; omega)).trans hg
  have hOne := Real.one_le_rpow hnR (by norm_num : (0 : ℝ) ≤ 1/100)
  have hL : (L : ℝ) ≤ (1+4*A+2*B)*(n : ℝ)^(1/100 : ℝ) := by
    dsimp only [L]
    push_cast
    linarith only [hOne,ha,hb,hcu,hd,hf',hg']
  have hticks := fullFoldNativeSetupTime_le (n := n) (u := u) (s := s) (floor := floor)
    (guard := guard) (exponent := exponent)
    (L := L) (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega)
    (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega) (by dsimp [L]; omega)
  calc
    _ ≤ 3000000000000000000*(L : ℝ) := by exact_mod_cast hticks
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- The complete entry charge at the certified endpoint, given a uniform
oracle runtime bound at the rate required by the host. -/
theorem fullFoldNativeCharge_certified_le (cutoff inflation degree : ℕ) (hc : 2 ≤ cutoff)
    (δ : ℝ) (hδ : 0 < δ) (hcap : δ ≤ 1/1000)
    (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, ∀ exponent,
      let s := fullFoldWitnessBlock n
      let guard := scheduleCutoffGuard cutoff inflation u s fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      let blocks := (n+s-1)/s
      ∀ Q ≤ floor, ∀ time : ℕ,
        (time : ℝ) ≤ C*(n : ℝ)^(2991351881891869/10^15 -
          fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) - 3*δ : ℝ) →
        ((fullFoldNativeSetupTime n u s floor guard exponent+
          fullFoldFlagTime (n*n) blocks floor Q (fullFoldWitnessPrimeRounds-1) guard time : ℕ) : ℝ) ≤
          K*(n : ℝ)^(2991351881891369/10^15-δ : ℝ) := by
  obtain ⟨A,hA,hSetup⟩ := fullFoldNativeSetupTime_schedulePoly_le cutoff inflation degree hc
  obtain ⟨B,hB,hFlag⟩ := fullFoldFlagTime_certified_le cutoff inflation degree hc δ hδ hcap C hC
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  filter_upwards [hSetup,hFlag,eventually_ge_atTop (1 : ℕ)] with n hs hf hn
  intro u hu exponent s guard floor blocks Q hQ time ht
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow := Real.rpow_le_rpow_of_exponent_le hnR
    (by linarith only [hcap] : (1/100 : ℝ) ≤ 2991351881891369/10^15-δ)
  rw [Nat.cast_add, add_mul]
  exact add_le_add ((hs u hu exponent).trans (mul_le_mul_of_nonneg_left hpow hA)) (hf u hu Q hQ time ht)

/-- Fixed runtime parameters satisfying the host's live-prime and
contraction obligations throughout the certified schedule. -/
theorem fullFoldWitnessNativeSchedule_exists :
    ∃ threshold inflation : ℕ, 2 ≤ threshold ∧ 1 ≤ inflation ∧
      ∀ n u : ℕ, 1 ≤ n → 0 < u →
        let s := fullFoldWitnessBlock n
        let guard := scheduleCutoffGuard threshold inflation u s fullFoldWitnessPrimeRounds
        let floor : ℕ := 2^Nat.clog 2 guard
        let Q := (foldedPrimePoolList floor).length
        let cutoff := Nat.log floor u
        let R := fullFoldWitnessGreedyRounds
        let rate : ℝ := 1/(rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds : ℝ)
        2 ≤ floor ∧ R < Q ∧ u < floor^(cutoff+1) ∧
          0 ≤ rate ∧ rate ≤ 1/2 ∧ 4*(s : ℝ)*rate^(R+1) ≤ 1 ∧
          (cutoff : ℝ) ≤ rate*(Q-R : ℕ) ∧ cutoff ≤ Q-R := by
  obtain ⟨c,hc,threshold,hT,hSchedule⟩ := fullFoldNativeSchedule_bounds fullFoldWitnessGreedyRounds
  obtain ⟨inflation,hI,hbits⟩ := scheduleGapBits_sufficient c hc
  refine ⟨threshold,inflation,hT,hI,?_⟩
  intro n u hn hu
  have hs : 0 < fullFoldWitnessBlock n := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hRounds : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
  have h := hSchedule u (scheduleGapBits inflation u) (fullFoldWitnessBlock n) hu hs (hbits hu)
  dsimp only at h ⊢
  rw [hRounds, foldedPrimePoolStart_eq_scheduleGuard] at h
  simpa only [hRounds] using h

/-- The certified phase bounds give a uniform charge on the moduli that
the linked host can actually pass to the oracle. -/
theorem fullFoldScheduledOracleTime_le {n floor : ℕ} {C : ℝ}
    (δ : ℝ) (hmargin : ∀ k ≤ fullFoldWitnessPrimeRounds,
      ∀ s ∈ APSP.PriceCertificate.savedFullFoldPhaseSavings
        (fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds * (k : ℝ)),
        3-2991351881891869/10^15+1/10^12 + 3*δ ≤ s)
    (hn : 1 ≤ n) (hC : 0 ≤ C) (time : ℕ → ℕ)
    (hphase : ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
      (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
      let η := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
      let phase := η*(factors.length : ℝ)
      (time factors.prod : ℝ) ≤
        ∑ term : Fin (APSP.PriceCertificate.savedFullFoldPhaseSavings phase).length,
          C*(n : ℝ)^(3-(APSP.PriceCertificate.savedFullFoldPhaseSavings phase).get term-
            η+1/(2*10^12))) :
    ∀ m, FullFoldScheduledModulus floor (fullFoldWitnessGreedyRounds+1) m →
      (time m : ℝ) ≤ (11*C)*(n : ℝ)^(2991351881891869/10^15 -
        fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds - 1/(2*10^12) - 3*δ : ℝ) := by
  intro m hm
  obtain ⟨factors,hLen,rfl,hPool⟩ := hm
  have hRounds : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
  rw [hRounds] at hLen
  let η : ℝ := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds
  let phase := η*(factors.length : ℝ)
  let E : ℝ := 2991351881891869/10^15-η-1/(2*10^12)-3*δ
  let savings := APSP.PriceCertificate.savedFullFoldPhaseSavings phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (hphase factors hLen hPool).trans ?_
  change (∑ term : Fin savings.length, C*(n : ℝ)^(3-savings.get term-η+1/(2*10^12))) ≤ _
  calc
    _ ≤ ∑ _term : Fin savings.length, C*(n : ℝ)^E := by
      apply Finset.sum_le_sum
      intro term _
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR ?_) hC
      have h := hmargin factors.length hLen
        (savings.get term) (List.get_mem savings term)
      dsimp only [E]
      linarith only [h]
    _ = _ := by
      have hlen : savings.length = 11 := rfl
      simp [hlen,E,η,mul_assoc]



/-- Scheduled moduli are positive and obey the native trial cap. -/
private theorem fullFoldPrimeProduct_bounds {floor : ℕ} (hf : 0 < floor)
    (factors : List ℕ) (hPool : ∀ p ∈ factors, p ∈ foldedPrimePoolList floor) :
    0 < factors.prod ∧ factors.prod ≤ (2*floor)^factors.length := by
  induction factors with
  | nil => simp
  | cons p xs ih =>
    have hp := (mem_foldedPrimePoolList hf).mp (hPool p List.mem_cons_self)
    obtain ⟨hpos,hprod⟩ := ih (fun q hq => hPool q (List.mem_cons_of_mem _ hq))
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact ⟨Nat.mul_pos hp.1.pos hpos,Nat.mul_le_mul hp.2.2.le hprod⟩

theorem FullFoldScheduledModulus.bounds {floor rounds modulus : ℕ} (hf : 0 < floor)
    (hm : FullFoldScheduledModulus floor rounds modulus) :
    0 < modulus ∧ modulus ≤ (2*floor)^rounds := by
  obtain ⟨factors,hLen,rfl,hPool⟩ := hm
  obtain ⟨hpos,hprod⟩ := fullFoldPrimeProduct_bounds hf factors hPool
  exact ⟨hpos,hprod.trans (Nat.pow_le_pow_right (by omega) hLen)⟩

/-- With actual input bit lengths, every phase has its certified lower
power and an upper power with arbitrarily small positive slack. -/
theorem fullFoldNativeTrialPhase_le (threshold inflation degree : ℕ)
    (hT : 2 ≤ threshold) (hI : 1 ≤ inflation) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ≤ n^degree, 0 < u →
      let guard := scheduleCutoffGuard threshold inflation u (fullFoldWitnessBlock n)
        fullFoldWitnessPrimeRounds
      let floor : ℕ := 2^Nat.clog 2 guard
      ∀ factors : List ℕ, factors.length ≤ fullFoldWitnessPrimeRounds →
        (∀ p ∈ factors, p ∈ foldedPrimePoolList floor) →
        let phase := fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds*(factors.length : ℝ)
        (n : ℝ)^phase ≤ factors.prod ∧ (factors.prod : ℝ) ≤ (n : ℝ)^(phase+ε) := by
  let R := fullFoldWitnessPrimeRounds
  let δ : ℝ := ε/(2*(R : ℝ))
  let η : ℝ := fullFoldWitnessBlockExponent/R
  have hR : (0 : ℝ) < R := by norm_num [R,fullFoldWitnessPrimeRounds]
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨C,_,hSchedule⟩ := fullFoldWitnessSchedulePoly_sharp threshold inflation degree hT hδ
  have hLarge := ((tendsto_rpow_atTop hδ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop (2*C))
  filter_upwards [hSchedule,hLarge,eventually_ge_atTop (1 : ℕ)] with n hs hlarge hn
  intro u hu hu0 guard floor factors hLen hPool phase
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hf : 0 < floor := by dsimp [floor]; positivity
  have hGap : 1 ≤ scheduleGapBits inflation u := by
    have hSize : 0 < Nat.size u := Nat.size_pos.2 (by omega)
    exact Nat.mul_pos (by omega) hSize
  have hEq : foldedPrimePoolStart threshold (scheduleGapBits inflation u)
      (fullFoldWitnessBlock n) R = floor := foldedPrimePoolStart_eq_scheduleGuard ..
  have hlo := (fullFoldWitnessSchedule_rate hn hT hGap factors
    (fun p hp => hEq ▸ hPool p hp)).1
  have hPhase : fullFoldWitnessBlockExponent*(factors.length : ℝ)/R = phase := by
    dsimp only [phase]
    ring
  rw [hPhase] at hlo
  refine ⟨hlo, ?_⟩
  have hF : (2 : ℝ)*floor ≤ (n : ℝ)^(η+δ+δ) := by
    have h := mul_le_mul_of_nonneg_left (hs u hu) (by norm_num : (0 : ℝ) ≤ 2)
    calc
      _ ≤ (2*C)*(n : ℝ)^(η+δ) := by
        change 2*((floor : ℝ)+1) ≤ 2*(C*(n : ℝ)^(η+δ)) at h
        linarith only [h]
      _ ≤ (n : ℝ)^δ*(n : ℝ)^(η+δ) := mul_le_mul_of_nonneg_right hlarge (by positivity)
      _ = _ := by rw [mul_comm, ← Real.rpow_add (by positivity)]
  have hProd : (factors.prod : ℝ) ≤ ((2 : ℝ)*floor)^factors.length := by
    exact_mod_cast (fullFoldPrimeProduct_bounds hf factors hPool).2
  refine hProd.trans ((pow_le_pow_left₀ (by positivity) hF _).trans ?_)
  rw [← Real.rpow_mul_natCast (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le hnR
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.2 hLen) (show 0 ≤ δ+δ by positivity)
  have hδR : (δ+δ)*(R : ℝ) = ε := by dsimp [δ]; field_simp; ring
  rw [hδR] at h
  change (η+δ+δ)*(factors.length : ℝ) ≤ η*(factors.length : ℝ)+ε
  linarith only [h]


/-- Word bounds for counters, array lengths, and non-modulus products
after the native host launch. -/
theorem fullFoldNativeCounterWords_le {n floor guard cutoff scale : ℕ}
    (hn : 1 ≤ n) (hns : n ≤ scale) (hf : 1 ≤ floor) (hfn : floor ≤ scale) (hg : guard ≤ floor)
    (hc : cutoff ≤ (foldedPrimePoolList floor).length-fullFoldWitnessGreedyRounds) :
    let s := fullFoldWitnessBlock n
    let blocks := (n+s-1)/s
    let Q := (foldedPrimePoolList floor).length
    ∀ w ∈ [n,s,blocks,guard,floor,Q,4*floor+1,2*floor,
      (n*n)*(blocks*s)+(n*n)+Q+1,blocks*s+blocks+1,
      ((Q-fullFoldWitnessGreedyRounds)+cutoff+1)*(s+1),
      2^Nat.size (blocks*(n*n)),Nat.size (blocks*(n*n))], w ≤ 6*scale^3 := by
  intro s blocks Q w hw
  have hn1 : 1 ≤ n := by omega
  have hs : 1 ≤ s := (fullFoldWitnessBlock_bounds hn1).2.2.1
  have hsn : s ≤ n := (fullFoldWitnessBlock_bounds hn1).2.2.2
  have hQ : Q ≤ scale := (foldedPrimePoolList_length_le hf).trans hfn
  have hS : blocks*s ≤ n+s-1 := Nat.div_mul_le_self _ _
  have hb : blocks ≤ n := by
    change (n+s-1)/s ≤ n
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by omega)).2
    rw [Nat.succ_mul]
    have hm : n ≤ n*s := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hLen : blocks*(n*n) ≤ n^3 := fullFoldWitnessArena_le hn1
  have hN2 : n*n ≤ n^3 := by
    simpa [pow_succ] using Nat.pow_le_pow_right hn1 (by decide : 2 ≤ 3)
  have hN1 : n ≤ n^3 := by
    simpa using Nat.pow_le_pow_right hn1 (by decide : 1 ≤ 3)
  have hScore := Nat.mul_le_mul_left (n*n) (show blocks*s ≤ 2*n by omega)
  have hc' : cutoff ≤ Q-fullFoldWitnessGreedyRounds := hc
  have hProd : ((Q-fullFoldWitnessGreedyRounds)+cutoff+1)*(s+1) ≤ 6*(scale*scale) := by
    calc
      _ ≤ (3*scale)*(2*scale) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have hPow : 2^Nat.size (blocks*(n*n)) ≤ 2*n^3 := by
    let L := blocks*(n*n)
    have hSize : Nat.size L ≤ Nat.log 2 L+1 :=
      Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) L)
    have hp : 2^Nat.log 2 L ≤ n^3 := by
      by_cases hL : L = 0
      · rw [hL,Nat.log_zero_right,pow_zero]
        exact hn1.trans hN1
      · exact (Nat.pow_log_le_self 2 hL).trans hLen
    calc
      _ ≤ 2^(Nat.log 2 L+1) := Nat.pow_le_pow_right (by decide) hSize
      _ ≤ _ := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp
  have hBits : Nat.size (blocks*(n*n)) ≤ 2^Nat.size (blocks*(n*n)) :=
    (Nat.lt_pow_self (by decide : 1 < 2)).le
  have hReassoc : (n*n)*(2*n) = 2*n^3 := by ring
  rw [hReassoc] at hScore
  have hCube : n^3 ≤ scale^3 := Nat.pow_le_pow_left hns _
  have hScale1 : 1 ≤ scale := hn.trans hns
  have hScale3 : scale ≤ scale^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hScale1 (by decide : 1 ≤ 3)
  have hScale2 : scale*scale ≤ scale^3 := by
    simpa only [pow_two] using Nat.pow_le_pow_right hScale1 (by decide : 2 ≤ 3)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem fullFoldBitTable_le {v M : ℕ} (hv : v ≤ M) (hM : 1 ≤ M) :
    2^Nat.size v ≤ 2*M := by
  have hs : Nat.size v ≤ Nat.log 2 v+1 :=
    Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by decide) v)
  have hp : 2^Nat.log 2 v ≤ M := by
    by_cases hz : v = 0
    · simpa [hz] using hM
    · exact (Nat.pow_log_le_self 2 hz).trans hv
  exact (Nat.pow_le_pow_right (by decide) hs).trans (by
    rw [pow_succ,Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp)

/-- A single magnitude bound for the setup inputs supplies the native
root, binary table, and division resource premises. -/
theorem fullFoldNativeSetupResources {lim : Limits} {frame n u s guard M : ℕ}
    (hs : 1 ≤ s) (hg : 2 ≤ guard) (hM : 1 ≤ M)
    (hInputs : ∀ v ∈ [n^4460277599590000,4*s,u,n+(s-1)+u,2^Nat.clog 2 guard], v ≤ M)
    (hWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word)
    (hSpace : frame+3+2*M+3 ≤ lim.space) (hAddresses : (lim.space : ℤ) ≤ lim.word) :
    let target := n^4460277599590000
    let rank := n+(s-1)
    let V := rank+u
    let bits := Nat.size V
    let free := frame+3+bits
    let exponent := Nat.clog 2 guard
    let floor : ℕ := 2^exponent
    frame+3+Nat.size target ≤ lim.space ∧
      (target : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size u ≤ lim.word ∧ (Nat.size u : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      free ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word ∧
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧
      rank ≤ V ∧ Nat.log 2 u ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*u+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word := by
  intro target rank V bits free exponent floor
  have hs' : s ≤ M := by have := hInputs (4*s) (by simp); omega
  have hV : V ≤ M := hInputs _ (by simp [V,rank])
  have hu : u ≤ M := hInputs u (by simp)
  have hf : floor ≤ M := hInputs _ (by simp [floor,exponent])
  have he : exponent ≤ M := (Nat.lt_pow_self (by decide : 1 < 2)).le.trans hf
  have he0 : 1 ≤ exponent := by
    by_contra! hz
    have heq : exponent = 0 := by omega
    have h := Nat.le_pow_clog (by decide : 1 < 2) guard
    change guard ≤ 2^exponent at h
    simp [heq] at h
    omega
  have hSize (v : ℕ) (hv : v ≤ M) : Nat.size v ≤ M :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans hv
  have hNatWord {z : ℕ} (hz : z ≤ 16*(M+1)^2) : (z : ℤ) ≤ lim.word := by
    apply le_trans _ hWord
    exact_mod_cast hz
  have hPowerWord (v : ℕ) (hv : v ≤ M) : (2 : ℤ)^Nat.size v ≤ lim.word := by
    exact_mod_cast hNatWord ((fullFoldBitTable_le hv hM).trans (by nlinarith))
  have hRootWord (v : ℕ) (hv : v ≤ M) : (v : ℤ)*(2*2^Nat.size v) ≤ lim.word := by
    have h := Nat.mul_le_mul hv (Nat.mul_le_mul_left 2 (fullFoldBitTable_le hv hM))
    exact_mod_cast hNatWord (h.trans (by nlinarith))
  have hTimesWord (v : ℕ) (hv : v ≤ M) : (v : ℤ)*2^bits ≤ lim.word := by
    have h := Nat.mul_le_mul hv (fullFoldBitTable_le hV hM)
    exact_mod_cast hNatWord (h.trans (by nlinarith))
  have hFree : free+ (Nat.log 2 (V+1)+2) ≤ lim.space := by
    have hb : bits ≤ M := hSize V hV
    have hl := Nat.log_le_self 2 (V+1)
    dsimp only [free]
    omega
  have hMod (a : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) : Emod.Pre lim a V free := by
    refine ⟨ha,hAddresses,?_,hFree⟩
    exact_mod_cast hNatWord (show 4*V+4*a+16 ≤ 16*(M+1)^2 by nlinarith)
  have ht : target ≤ M := hInputs _ (by simp [target])
  have h4 : 4*s ≤ M := hInputs _ (by simp)
  exact ⟨by have := hSize target ht; omega,hRootWord target ht,hPowerWord u hu,
    hNatWord (by have := hSize u hu; nlinarith),
    by have := hSize (4*s) h4; omega,hRootWord (4*s) h4,by omega,hPowerWord V hV,
    hMod s hs hs',hMod exponent he0 he,Nat.le_add_right ..,
    (Nat.log_le_self 2 u).trans (Nat.le_add_left ..),hTimesWord s hs',
    hTimesWord exponent he,hNatWord (by nlinarith),hNatWord (by nlinarith)⟩


/-- The host procedures are placed after the modular-count solver.
Each local call targets a fixed slot relative to that prefix. -/
def fullFoldHostProcedures (offset pOracle threshold inflation : ℕ) : Program :=
  [fullFoldHostEntryBody (offset+2) (offset+1) threshold inflation,
   fullFoldHostLaunchPreparedBody (offset+19) (offset+8) (offset+9),
   fullFoldSieveParametersBody (offset+3) (offset+4) (offset+27),
   fullFoldBlockWidthBody (offset+5) (offset+19) (offset+8) (offset+6),
   scheduleCutoffGuardBody (offset+19) (offset+8) (offset+6),
   fullFoldPowerBody,
   cutoffRootBody (offset+7),
   cappedPowerBody,
   powTableBody,
   fullFoldHostLaunchBody (offset+10) (offset+13) (offset+15),
   selectorNatDivmodBody (offset+11) (offset+12),
   emodBody,
   exactQuotientBody,
   fullFoldGapCutoffBody (offset+14) (offset+10),
   log2Body,
   fullFoldHostArenaBody (offset+16),
   primeEqualityCopyOutBody (offset+18) (offset+17),
   copyBody,
   primeEqualityAutoBody (offset+19) (offset+20),
   blockBitsBody,
   primeEqualityHostBody (offset+21) (offset+23),
   primeEqualityInitBody (offset+22),
   fillBody,
   primeEqualityLoopBody (offset+24),
   primeInitializedStageBody (offset+26) (offset+25),
   primeEqualityStageBody (offset+32) (offset+47),
   foldedStageInitFromGuardBody (offset+27) (offset+28),
   dyadicCeilBody,
   foldedStageInitBody (offset+29) (offset+30) (offset+31),
   sieveBody,
   poolFilterBody,
   fillBody,
   primeStageBody (offset+34) (offset+33),
   primeFinishBody pOracle (offset+43),
   primeGreedyLoopBody (offset+35),
   primeGreedyRoundBody (offset+36) (offset+39),
   primeTrialScanBody (offset+37),
   primeTrialRowBody pOracle (offset+38),
   aggrBody,
   primeChooseBody (offset+40) (offset+41),
   argminBody,
   primeSelectBody (offset+42),
   primeEraseBody,
   finalTrialCertBody (offset+44) (offset+46),
   trialMinScanBody pOracle (offset+45),
   trialMinUpdateBody,
   trialClassifyBody,
   equalityUpdateBody (offset+48) (offset+49),
   equalityMarkAllBody (offset+50),
   equalityPruneAllBody (offset+51),
   equalityMarkBlockBody,
   equalityPruneBlockBody]

/-- Check procedure linkage and execution from the standard task ABI. -/
theorem fullFoldNativeEntry_linked {P₀ R : Program} {lim : Limits}
    {threshold inflation V exponent initGuard pOracle d s cutoff
      time blocks frame : ℕ} {μ : ℕ → ℤ} {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) {floor Q rounds : ℕ} {rate : ℝ}
    (hBlocks : blocks = (x.n+s-1)/s)
    (hsEq : s = fullFoldWitnessBlock x.n)
    (hGuardEq : initGuard = scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds)
    (hExpEq : exponent = Nat.clog 2 initGuard)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hParamBounds : let target := x.n^4460277599590000
      frame+3+Nat.size target ≤ lim.space ∧
      ((target : ℕ) : ℤ)*(2*2^Nat.size target) ≤ lim.word ∧
      (2 : ℤ)^Nat.size (3*x.U) ≤ lim.word ∧ (Nat.size (3*x.U) : ℤ) ≤ lim.word ∧
      frame+3+Nat.size (4*s) ≤ lim.space ∧
      ((4*s : ℕ) : ℤ)*(2*2^Nat.size (4*s)) ≤ lim.word ∧
      ((4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1
        fullFoldWitnessPrimeRounds : ℕ) : ℤ) ≤ lim.word)
    (hCutEq : cutoff = Nat.log floor (3*x.U))
    (hRoundEq : rounds = fullFoldWitnessGreedyRounds)
    (hFloorPow : floor = 2^exponent)
    (hScalar : ∀ i ∈ [x.n,3*x.U,s,initGuard,floor,rounds], (i : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word)
    (hBounds : let bits := Nat.size (x.n+(s-1)+3*x.U)
      frame+3+bits ≤ lim.space ∧ (2 : ℤ)^bits ≤ lim.word)
    (hQuotBounds : let rank := x.n+(s-1)
      let gap := 3*x.U
      let bits := Nat.size (rank+gap)
      let free := frame+3+bits
      Emod.Pre lim s V free ∧ Emod.Pre lim exponent V free ∧ rank ≤ V ∧ Nat.log 2 gap ≤ V ∧
      (s : ℤ)*2^bits ≤ lim.word ∧ (exponent : ℤ)*2^bits ≤ lim.word ∧
      ((2*gap+2 : ℕ) : ℤ) ≤ lim.word ∧ ((2*floor+2 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ lim.space)
    (hxFrame : x.Pre μ frame)
    (hMax : (2 : ℤ)^Nat.size (blocks*(x.n*x.n)) ≤ lim.word)
    (hSize : (Nat.size (blocks*(x.n*x.n)) : ℤ) ≤ lim.word)
    (hfloorEq : floor = 2^Nat.clog 2 initGuard)
    (hsize : (4*floor+1 : ℕ) ≤ lim.word)
    (hlive : rounds < Q)
    (hQword : (Q : ℤ) ≤ lim.word)
    (hQeq : Q = (foldedPrimePoolList floor).length)
    (hprimeWord : ((2*floor : ℕ) : ℤ) ≤ lim.word)
    (hscoreWord : (((x.n*x.n)*(blocks*s)+(x.n*x.n)+Q+1 : ℕ) : ℤ) ≤ lim.word)
    (haggrWord : ((blocks*s+blocks+1 : ℕ) : ℤ) ≤ lim.word)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hdepth : d+14 < lim.depth)
    (hs : 1 ≤ s) (hsN : s ≤ x.n)
    (hneedRound : ∀ m ≤ (2*floor)^rounds, (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+15))
    (hneedWin : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+12))
    (hneedTrial : ∀ m ≤ (2*floor)^(rounds+1), (need [x.n,x.U,s,m]).Ok lim (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) (d+14))
    (htime : ∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time)
    (hwords : (lim.space : ℤ) ≤ lim.word) (htwo : 2 ≤ lim.word)
    (hproducts : ((((Q-rounds)+cutoff+1)*(s+1) : ℕ) : ℤ) ≤ lim.word)
    (hcut : cutoff ≤ Q-rounds) (hGap : 3*x.U < floor^(cutoff+1))
    (htrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word)
    (hRate : 0 ≤ rate) (hHalf : rate ≤ 1/2)
    (hRatio : (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ)) (hEnough : 4*(s : ℝ)*rate^(rounds+1) ≤ 1)
    (hblocks : (blocks : ℤ) ≤ lim.word) :
    Meets lim (P₀ ++ (fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R)) P₀.length d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (fullFoldNativeSetupTime x.n (3*x.U) s floor initGuard exponent+
        fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time)
      (Light.Sec3.aeTask.Post x μ frame) := by
  let arenaTime := fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time+250
  let target := x.n+(s-1)+3*x.U
  let bits := Nat.size target
  let launchTime := selectorNatDivmodTime (x.n+(s-1)) s bits+
    (log2Time (3*x.U)+log2Time floor+selectorNatDivmodTime (Nat.log 2 (3*x.U)) exponent bits+40)+
    arenaTime+100
  let paramsTime := fullFoldBlockWidthTime x.n 4460277599590000 100000000000000000+
    scheduleCutoffGuardTime (3*x.U) s fullFoldWitnessPrimeRounds+dyadicCeilTime initGuard+100
  have hcharge : fullFoldNativeSetupTime x.n (3*x.U) s floor initGuard exponent+
      fullFoldFlagTime (x.n*x.n) blocks floor Q rounds initGuard time =
      paramsTime+(blockBitsTime target+powTableTime (Nat.size target)+launchTime+100)+70 := by
    unfold fullFoldNativeSetupTime
    dsimp only [arenaTime,target,bits,launchTime,paramsTime]
    ring
  rw [hcharge]
  refine fullFoldNativeEntry_of_oracle (R := fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R)
    (pPrepared := P₀.length+1)
    (pParams := P₀.length+2)
    (pWidth := P₀.length+3)
    (pGuard := P₀.length+4)
    (pPower := P₀.length+5)
    (pRoot := P₀.length+6)
    (pCapped := P₀.length+7)
    (pTable := P₀.length+8)
    (pLaunch := P₀.length+9)
    (pDiv := P₀.length+10)
    (pMod := P₀.length+11)
    (pQuot := P₀.length+12)
    (pCutoff := P₀.length+13)
    (pLog := P₀.length+14)
    (pArena := P₀.length+15)
    (pArenaHost := P₀.length+16)
    (pCopy := P₀.length+17)
    (pAuto := P₀.length+18)
    (pBits := P₀.length+19)
    (pHost := P₀.length+20)
    (pStateInit := P₀.length+21)
    (pStateFill := P₀.length+22)
    (pOuterLoop := P₀.length+23)
    (pOuterStage := P₀.length+24)
    (pInitialized := P₀.length+25)
    (pInit := P₀.length+26)
    (pCeil := P₀.length+27)
    (pSieveInit := P₀.length+28)
    (pSieve := P₀.length+29)
    (pFilter := P₀.length+30)
    (pFill := P₀.length+31)
    (pStage := P₀.length+32)
    (pFinish := P₀.length+33)
    (pLoop := P₀.length+34)
    (pRound := P₀.length+35)
    (pTrialScan := P₀.length+36)
    (pRow := P₀.length+37)
    (pAggr := P₀.length+38)
    (pChoose := P₀.length+39)
    (pArgmin := P₀.length+40)
    (pSelect := P₀.length+41)
    (pErase := P₀.length+42)
    (pCert := P₀.length+43)
    (pScan := P₀.length+44)
    (pMin := P₀.length+45)
    (pClassify := P₀.length+46)
    (pUpdate := P₀.length+47)
    (pMark := P₀.length+48)
    (pPrune := P₀.length+49)
    (pMarkBlock := P₀.length+50)
    (pPruneBlock := P₀.length+51)
    x hBlocks ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hsEq hGuardEq hExpEq hConst hThreshold hInflation hParamBounds ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hCutEq hRoundEq hFloorPow hScalar hThree hBounds hQuotBounds hSpace ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hxFrame hMax hSize ?_ ?_ ?_ ?_ ?_ ?_ ?_ hfloorEq hsize hlive hQword ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hQeq hprimeWord hscoreWord haggrWord (fun q hq => fullFoldRoundTime_mono hq _ _ _) ?_ ?_ ?_ ?_ horacle hdepth hs hsN hneedRound hneedWin hneedTrial htime hwords htwo hproducts hcut hGap htrialWord hRate hHalf hRatio hEnough ?_ ?_ ?_ ?_ ?_ hblocks
  all_goals
    rw [List.getElem?_append_right (by omega)]
    simp [fullFoldHostProcedures]

/-- Link the oracle using shared host word, space, and depth budgets. -/
theorem fullFoldNativeEntry_budgeted {P₀ R : Program} {lim : Limits}
    {threshold inflation pOracle d time frame M scale cap arenaBound : ℕ} {μ : ℕ → ℤ}
    {To : List ℕ → ℕ} {need : List ℕ → Need}
    (x : Light.Sec3.AEInst) (hn : 1 ≤ x.n) (hScale : x.n ≤ scale) (hx : x.Pre μ frame)
    (horacle : SolvesN oracleTask P₀ pOracle To need)
    (hConst : (100000000000000000 : ℤ) ≤ lim.word)
    (hThreshold : (threshold : ℤ) ≤ lim.word) (hInflation : (inflation : ℤ) ≤ lim.word)
    (hWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word)
    (hCountWord : ((6*scale^3 : ℕ) : ℤ) ≤ lim.word)
    (hSpace : frame+3+2*M+3 ≤ lim.space)
    (hAddresses : (lim.space : ℤ) ≤ lim.word) (hDepth : d+15 ≤ lim.depth) :
    let s := fullFoldWitnessBlock x.n
    let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
    let exponent := Nat.clog 2 guard
    let floor : ℕ := 2^exponent
    let blocks := (x.n+s-1)/s
    let Q := (foldedPrimePoolList floor).length
    let cutoff := Nat.log floor (3*x.U)
    let rounds := fullFoldWitnessGreedyRounds
    let rate : ℝ := 1/(rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds : ℝ)
    (2 ≤ guard ∧ 1 ≤ M ∧
      ∀ v ∈ [x.n^4460277599590000,4*s,3*x.U,x.n+(s-1)+3*x.U,floor,
        4*scheduleGapBits inflation (3*x.U)*rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds],
        v ≤ M) →
    (floor ≤ scale ∧ 5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ arenaBound) →
    (2*floor)^fullFoldWitnessPrimeRounds ≤ cap →
    (cap : ℤ) ≤ lim.word →
    (rounds < Q ∧ 3*x.U < floor^(cutoff+1) ∧ 0 ≤ rate ∧ rate ≤ 1/2 ∧
      4*(s : ℝ)*rate^(rounds+1) ≤ 1 ∧ (cutoff : ℝ) ≤ rate*(Q-rounds : ℕ) ∧ cutoff ≤ Q-rounds) →
    frame+arenaBound ≤ lim.space →
    (∀ m ≤ cap, (need [x.n,x.U,s,m]).Ok lim (frame+arenaBound) (d+15)) →
    (∀ m, FullFoldScheduledModulus floor (rounds+1) m → To [x.n,x.U,s,m] ≤ time) →
    Meets lim (P₀ ++ (fullFoldHostProcedures P₀.length pOracle threshold inflation ++ R))
      P₀.length d (Light.Sec3.aeTask.args x ++ [(frame : ℤ)]) μ
      (fullFoldNativeSetupTime x.n (3*x.U) s floor guard exponent+
        fullFoldFlagTime (x.n*x.n) blocks floor Q rounds guard time)
      (Light.Sec3.aeTask.Post x μ frame) := by
  intro s guard exponent floor blocks Q cutoff rounds rate
    ⟨hg,hM,hMagnitude⟩ ⟨hFn,hArena⟩ hCap hCapWord
    ⟨hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ hArenaSpace hNeed hTime
  obtain ⟨_,_,hs,hsN⟩ := fullFoldWitnessBlock_bounds (by omega : 1 ≤ x.n)
  have hf : 1 ≤ floor := Nat.succ_le_of_lt (by dsimp only [floor]; positivity)
  have hgf : guard ≤ floor := Nat.le_pow_clog (by decide) guard
  obtain ⟨htSpace,htWord,huPower,huSize,h4Space,h4Word,hFree,hPower,
    hModS,hModE,hRank,hLog,hSWord,hEWord,hGapWord,hFloorWord⟩ :=
    fullFoldNativeSetupResources (frame := frame) (n := x.n) (u := 3*x.U) (s := s)
      hs hg hM (fun v hv => hMagnitude v (by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
        exact hv.imp_right (Or.imp_right (Or.imp_right (Or.imp_right Or.inl)))))
      hWord hSpace hAddresses
  have hCounter := fullFoldNativeCounterWords_le hn hScale hf hFn hgf hCut
  have hCW (v : ℕ) (hv : v ≤ 6*scale^3) : (v : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hv).trans hCountWord
  have hMW (v : ℕ) (hv : v ≤ M) : (v : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hv).trans ((show (M : ℤ) ≤ 16*((M : ℤ)+1)^2 by
      have h : (0 : ℤ) ≤ M := Int.natCast_nonneg M
      nlinarith only [h,sq_nonneg (M : ℤ)]).trans hWord)
  have hRounds : rounds+1 = fullFoldWitnessPrimeRounds := by decide
  have hNeedAll (m : ℕ) (hm : m ≤ (2*floor)^(rounds+1)) (depth : ℕ) (hd : depth ≤ d+15) :
      (need [x.n,x.U,s,m]).Ok lim
        (frame+5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n)) depth := by
    rw [hRounds] at hm
    exact (hNeed m (hm.trans hCap)).mono le_rfl
      (Nat.add_le_add_right (by omega) _) (Nat.add_le_add_right hd _)
  have hRoundCap : (2*floor)^rounds ≤ (2*floor)^(rounds+1) :=
    Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
  have hScalar : ∀ i ∈ [x.n,3*x.U,s,guard,floor,rounds], (i : ℤ) ≤ lim.word := by
    intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hCW _ (hCounter _ (by simp))
    · exact hMW _ (hMagnitude _ (by simp))
    · exact hCW _ (hCounter _ (by simp [s]))
    · exact hCW _ (hCounter _ (by simp [guard]))
    · exact hCW _ (hCounter _ (by simp [floor]))
    · exact (by decide : (999999999999 : ℤ) ≤ 100000000000000000).trans hConst
  have hTrialWord : (((2*floor)^(rounds+1) : ℕ) : ℤ) ≤ lim.word := by
    rw [hRounds]
    exact (Int.ofNat_le.mpr hCap).trans hCapWord
  exact fullFoldNativeEntry_linked (V := x.n+(s-1)+3*x.U) (rounds := rounds) (rate := rate)
    x rfl rfl rfl rfl hConst hThreshold hInflation
    ⟨htSpace,htWord,huPower,huSize,h4Space,h4Word,hMW _ (hMagnitude _ (by simp))⟩
    rfl rfl rfl hScalar (by omega) ⟨hFree,hPower⟩
    ⟨hModS,hModE,hRank,hLog,hSWord,hEWord,hGapWord,hFloorWord⟩
    (by omega) hx (by exact_mod_cast hCW _ (hCounter _ (by simp [blocks,s])))
    (hCW _ (hCounter _ (by simp [blocks,s]))) rfl
    (hCW _ (hCounter _ (by simp [floor]))) hLive
    (hCW _ (hCounter _ (by simp [Q,floor]))) rfl
    (hCW _ (hCounter _ (by simp [floor])))
    (hCW _ (hCounter _ (by simp [blocks,s,Q,floor])))
    (hCW _ (hCounter _ (by simp [blocks,s]))) horacle (by omega) hs hsN
    (fun m hm => hNeedAll m (hm.trans hRoundCap) _ le_rfl)
    (fun m hm => hNeedAll m hm _ (by omega))
    (fun m hm => hNeedAll m hm _ (by omega))
    hTime hAddresses (by omega)
    (hCW _ (hCounter _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
    hCut hGap hTrialWord hRate hHalf hRatio hEnough
    (hCW _ (hCounter _ (by simp [blocks,s])))


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- A common magnitude bound valid for all input weights, including
weights outside the polynomial windows used in the runtime estimate. -/
def fullFoldHostMagnitude (threshold inflation n U : ℕ) : ℕ :=
  1+n^4460277599590000+4*n+(2*n+3*U)+
    2*(threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n)

theorem fullFoldHostMagnitude_bounds (threshold inflation n U : ℕ)
    (hn : 1 ≤ n) (hT : 2 ≤ threshold) :
    let s := fullFoldWitnessBlock n
    let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
    let floor : ℕ := 2^Nat.clog 2 guard
    let M := fullFoldHostMagnitude threshold inflation n U
    2 ≤ guard ∧ 1 ≤ M ∧
      ∀ v ∈ [n^4460277599590000,4*s,3*U,n+(s-1)+3*U,floor,
        4*scheduleGapBits inflation (3*U)*rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds],
        v ≤ M := by
  intro s guard floor M
  have hs := (fullFoldWitnessBlock_bounds hn).2.2.1
  have hsn := (fullFoldWitnessBlock_bounds hn).2.2.2
  let g := scheduleGapBits inflation (3*U)
  let r := rationalPowerBlockSize (4*s) 1 fullFoldWitnessPrimeRounds
  let B := threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n
  have hG : g ≤ inflation*(3*U) := Nat.mul_le_mul_left _
    (Nat.size_le.mpr Nat.lt_two_pow_self)
  have hr : r ≤ 4*s :=
    (rationalPowerBlockSize_bounds (4*s) 1 fullFoldWitnessPrimeRounds
      (by omega) (by decide) (by decide)).2
  have hp : 4*g*r ≤ 16*(inflation*(3*U))*n := by
    calc
      _ ≤ 4*(inflation*(3*U))*(4*n) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hG) (hr.trans (Nat.mul_le_mul_left _ hsn))
      _ = _ := by ring
  have hguard : guard ≤ B := by
    change max threshold (max (8*g) (4*g*r)) ≤ B
    have h8 := Nat.mul_le_mul_left 8 hG
    dsimp only [B]
    exact max_le (by omega) (max_le (by omega) (by omega))
  have hFloor : floor ≤ 2*B := by
    have h := (foldedPrimePoolStart_bounds threshold g s fullFoldWitnessPrimeRounds hT
      (by omega) (by decide)).2.2
    exact h.le.trans (Nat.mul_le_mul_left 2 hguard)
  have hMin : threshold ≤ guard := le_max_left ..
  refine ⟨hT.trans hMin, by dsimp [M,fullFoldHostMagnitude]; omega,?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  have h4 := Nat.mul_le_mul_left 4 hsn
  dsimp only [g,r] at hp
  change v ≤ 1+n^4460277599590000+4*n+(2*n+3*U)+2*B
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- Polynomial need for the fixed host and any oracle with a declared
polynomial envelope. The prime cap here is valid on all inputs. -/
private def fullFoldHostNeedOf (M : ℕ → ℕ → ℕ)
    (rounds threshold inflation strength power n U : ℕ) : Need :=
  let M := M n U
  let cap := (2*M)^rounds
  let oracle := polyBound strength power [n,U,n,cap]
  ⟨100000000000000000+threshold+inflation+16*(M+1)^2+6*M^3+cap+oracle,
    6+2*M+5*n^3+n*n+6*M+M*(n*n)+13*n^3+oracle,15+oracle⟩

def fullFoldHostNeed (threshold inflation strength power : ℕ) : ℕ → ℕ → Need :=
  fullFoldHostNeedOf (fullFoldHostMagnitude threshold inflation)
    fullFoldWitnessPrimeRounds threshold inflation strength power

private theorem fullFoldHostNeedOf_poly {M : ℕ → ℕ → ℕ} (hM : PolyBounded M)
    (rounds threshold inflation strength power : ℕ) :
    PolyNeed (fullFoldHostNeedOf M rounds threshold inflation strength power) := by
  have const (k : ℕ) : PolyBounded (fun _ _ => k) :=
    (Scale.SoftO.const k).mono (fun i => i.elim0)
  have mul {A B : ℕ → ℕ → ℕ} (ha : PolyBounded A) (hb : PolyBounded B) :
      PolyBounded (fun n U => A n U * B n U) :=
    (ha.mul hb).mono (fun i => i.elim0)
  have pow {A : ℕ → ℕ → ℕ} (ha : PolyBounded A) (e : ℕ) :
      PolyBounded (fun n U => A n U ^ e) :=
    (ha.pow e).mono (fun i => i.elim0)
  have add {A B : ℕ → ℕ → ℕ} (ha : PolyBounded A) (hb : PolyBounded B) :
      PolyBounded (fun n U => A n U + B n U) := ha.add_le hb
  have hn := PolyBounded.fst
  have hU := PolyBounded.snd
  have hCap := pow (mul (const 2) hM) rounds
  have hOracle : PolyBounded (fun n U => polyBound strength power
      [n,U,n,(2*M n U)^rounds]) := by
    simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact mul (const (2^strength)) (pow (mul (add hn (const 1)) (mul (add hU (const 1))
      (mul (add hn (const 1)) (add hCap (const 1))))) power)
  have hn3 := pow hn 3
  have hn2 := mul hn hn
  exact PolyBounded.polyNeed
    (add (add (add (add (add (add (const 100000000000000000) (const threshold)) (const inflation))
      (mul (const 16) (pow (add hM (const 1)) 2))) (mul (const 6) (pow hM 3))) hCap) hOracle)
    (add (add (add (add (add (add (add (const 6) (mul (const 2) hM)) (mul (const 5) hn3))
      hn2) (mul (const 6) hM)) (mul hM hn2)) (mul (const 13) hn3)) hOracle)
    (add (const 15) hOracle)

private theorem fullFoldHostMagnitude_poly (threshold inflation : ℕ) :
    PolyBounded (fullFoldHostMagnitude threshold inflation) := by
  have h (e : ℕ) : PolyBounded (fun n U =>
      1+n^e+4*n+(2*n+3*U)+2*(threshold+8*(inflation*(3*U))+16*(inflation*(3*U))*n)) := by
    growth_poly []
  exact h 4460277599590000

theorem fullFoldHostNeed_poly (threshold inflation strength power : ℕ) :
    PolyNeed (fullFoldHostNeed threshold inflation strength power) :=
  fullFoldHostNeedOf_poly (fullFoldHostMagnitude_poly threshold inflation)
    fullFoldWitnessPrimeRounds threshold inflation strength power

private noncomputable def fullFoldOracleTimeOf (To : List ℕ → ℕ)
    (n U s floor rounds : ℕ) : ℕ := by
  classical
  exact ((Finset.range ((2*floor)^rounds+1)).filter
    (FullFoldScheduledModulus floor rounds)).sup
    (fun m => To [n,U,s,m])

private theorem fullFoldOracleTimeOf_le (To : List ℕ → ℕ) {n U s floor rounds m : ℕ}
    (hf : 0 < floor) (hm : FullFoldScheduledModulus floor rounds m) :
    To [n,U,s,m] ≤ fullFoldOracleTimeOf To n U s floor rounds := by
  classical
  exact Finset.le_sup (s := (Finset.range ((2*floor)^rounds+1)).filter
    (FullFoldScheduledModulus floor rounds)) (f := fun m => To [n,U,s,m])
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.bounds hf).2),hm⟩)

noncomputable def fullFoldHostOracleTime (To : List ℕ → ℕ) (n U s floor : ℕ) : ℕ :=
  fullFoldOracleTimeOf To n U s floor fullFoldWitnessPrimeRounds

theorem fullFoldHostOracleTime_upper (To : List ℕ → ℕ) {n U s floor : ℕ} {B : ℝ}
    (hB : 0 ≤ B)
    (htime : ∀ m, FullFoldScheduledModulus floor fullFoldWitnessPrimeRounds m →
      (To [n,U,s,m] : ℝ) ≤ B) :
    (fullFoldHostOracleTime To n U s floor : ℝ) ≤ B := by
  classical
  apply (Nat.le_floor_iff hB).mp
  unfold fullFoldHostOracleTime fullFoldOracleTimeOf
  apply Finset.sup_le
  intro m hm
  exact Nat.le_floor (htime m (Finset.mem_filter.mp hm).2)

noncomputable def fullFoldHostFuel (threshold inflation : ℕ) (To : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  let s := fullFoldWitnessBlock n
  let guard := scheduleCutoffGuard threshold inflation (3*U) s fullFoldWitnessPrimeRounds
  let exponent := Nat.clog 2 guard
  let floor : ℕ := 2^exponent
  let blocks := (n+s-1)/s
  let Q := (foldedPrimePoolList floor).length
  fullFoldNativeSetupTime n (3*U) s floor guard exponent+
    fullFoldFlagTime (n*n) blocks floor Q fullFoldWitnessGreedyRounds guard
      (fullFoldHostOracleTime To n U s floor)

private theorem fullFoldOracleNeed_ok {lim : Limits} {need : List ℕ → Need}
    {strength power n U s cap m fr d : ℕ}
    (hPoly : ∀ ps : List ℕ, (need ps).word ≤ polyBound strength power ps ∧
      (need ps).cells ≤ polyBound strength power ps ∧
      (need ps).depth ≤ polyBound strength power ps)
    (hs : s ≤ n) (hm : m ≤ cap)
    (hw : (polyBound strength power [n,U,n,cap] : ℤ) ≤ lim.word)
    (hc : fr+polyBound strength power [n,U,n,cap] ≤ lim.space)
    (hAddresses : (lim.space : ℤ) ≤ lim.word)
    (hd : d+polyBound strength power [n,U,n,cap] ≤ lim.depth) :
    (need [n,U,s,m]).Ok lim fr d := by
  have hB : polyBound strength power [n,U,s,m] ≤ polyBound strength power [n,U,n,cap] := by
    simp only [polyBound,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    gcongr
  obtain ⟨ha,hb,hc'⟩ := hPoly [n,U,s,m]
  exact ⟨(Int.ofNat_le.mpr (ha.trans hB)).trans hw,
    (Nat.add_le_add_left (hb.trans hB) fr).trans hc,
    hAddresses,(Nat.add_le_add_left (hc'.trans hB) d).trans hd⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
/-- Conditional correctness of the fixed linked all-edges solver for every
valid input, including the large-weight inputs outside the fast regime. -/
theorem fullFoldHost_solves {P : Program} {pOracle : ℕ} {To : List ℕ → ℕ}
    {need : List ℕ → Need} (hOracle : SolvesN oracleTask P pOracle To need)
    (hPoly : PolyNeedN need) :
    ∃ threshold inflation : ℕ, 2 ≤ threshold ∧ 1 ≤ inflation ∧
      ∃ strength power : ℕ,
        Solves Light.Sec3.aeTask (P ++ fullFoldHostProcedures P.length pOracle threshold inflation)
          P.length (fullFoldHostFuel threshold inflation To)
          (fullFoldHostNeed threshold inflation strength power) := by
  obtain ⟨threshold,inflation,hT,hI,hSchedule⟩ := fullFoldWitnessNativeSchedule_exists
  obtain ⟨strength,power,hPoly⟩ := hPoly
  refine ⟨threshold,inflation,hT,hI,strength,power,
    fullFoldHostEntryBody (P.length+2) (P.length+1) threshold inflation,?_,?_⟩
  · rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  intro R lim d x μ frame hx hok
  let s := fullFoldWitnessBlock x.n
  let guard := scheduleCutoffGuard threshold inflation (3*x.U) s fullFoldWitnessPrimeRounds
  let exponent := Nat.clog 2 guard
  let floor : ℕ := 2^exponent
  let blocks := (x.n+s-1)/s
  let M := fullFoldHostMagnitude threshold inflation x.n x.U
  let cap := (2*M)^fullFoldWitnessPrimeRounds
  let arena := 5*x.n^3+x.n*x.n+6*M+M*(x.n*x.n)
  let B := polyBound strength power [x.n,x.U,x.n,cap]
  let W := 100000000000000000+threshold+inflation+16*(M+1)^2+6*M^3+cap+B
  let X := 6+2*M+arena+13*x.n^3+B
  have hn := hx.toPre.n_pos
  have hU := hx.toPre.U_pos
  have hsN : s ≤ x.n := (fullFoldWitnessBlock_bounds hn).2.2.2
  obtain ⟨hg,hM,hMagnitude⟩ := fullFoldHostMagnitude_bounds threshold inflation x.n x.U hn hT
  have hNM : x.n ≤ M := by dsimp [M,fullFoldHostMagnitude]; omega
  have hfM : floor ≤ M := hMagnitude _ (by
    simp only [List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hArena : 5*(blocks*(x.n*x.n))+x.n*x.n+6*floor+floor*(x.n*x.n) ≤ arena := by
    have hb : blocks*(x.n*x.n) ≤ x.n^3 := fullFoldWitnessArena_le hn
    have hm := Nat.mul_le_mul_right (x.n*x.n) hfM
    dsimp only [arena]
    omega
  have hCap : (2*floor)^fullFoldWitnessPrimeRounds ≤ cap :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hfM) _
  have hW : (W : ℤ) ≤ lim.word := hok.word
  have hX : frame+X ≤ lim.space := by
    have h := hok.cells
    change frame+(6+2*M+5*x.n^3+x.n*x.n+6*M+M*(x.n*x.n)+13*x.n^3+B) ≤ lim.space at h
    dsimp only [X,arena]
    omega
  have hD : d+(15+B) ≤ lim.depth := hok.depth
  have hw (w : ℕ) (hw : w ≤ W) : (w : ℤ) ≤ lim.word :=
    (Int.ofNat_le.mpr hw).trans hW
  have hNeed (m : ℕ) (hm : m ≤ cap) :
      (need [x.n,x.U,s,m]).Ok lim (frame+arena) (d+15) := by
    have hbW : (B : ℤ) ≤ lim.word := hw B (by dsimp only [W]; omega)
    have hbX : frame+arena+B ≤ lim.space := by dsimp only [X] at hX; omega
    have hbD : d+15+B ≤ lim.depth := by omega
    exact fullFoldOracleNeed_ok hPoly hsN hm hbW hbX hok.space hbD
  have hTime (m : ℕ) (hm : FullFoldScheduledModulus floor (fullFoldWitnessGreedyRounds+1) m) :
      To [x.n,x.U,s,m] ≤ fullFoldHostOracleTime To x.n x.U s floor := by
    have hR : fullFoldWitnessGreedyRounds+1 = fullFoldWitnessPrimeRounds := by decide
    rw [hR] at hm
    have hf : 0 < floor := by dsimp only [floor]; positivity
    exact fullFoldOracleTimeOf_le To hf hm
  have ⟨_,hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩ :=
    hSchedule x.n (3*x.U) hn (by omega)
  have hConst : (100000000000000000 : ℤ) ≤ lim.word := by
    exact_mod_cast hw 100000000000000000 (by dsimp only [W]; omega)
  have hRootWord : (16 : ℤ)*((M : ℤ)+1)^2 ≤ lim.word := by
    exact_mod_cast hw (16*(M+1)^2) (by dsimp only [W]; omega)
  have hRun := fullFoldNativeEntry_budgeted (P₀ := P) (R := R) (scale := M)
    (threshold := threshold) (inflation := inflation) (M := M) (cap := cap) (arenaBound := arena)
    (pOracle := pOracle) (d := d) (time := fullFoldHostOracleTime To x.n x.U s floor)
    x hn hNM hx hOracle hConst
    (hw _ (by dsimp only [W]; omega)) (hw _ (by dsimp only [W]; omega))
    hRootWord
    (hw _ (by dsimp only [W]; omega))
    (by dsimp only [X] at hX; omega) hok.space (by omega)
    ⟨hg,hM,hMagnitude⟩ ⟨hfM,hArena⟩ hCap (hw _ (by dsimp only [W]; omega))
    ⟨hLive,hGap,hRate,hHalf,hEnough,hRatio,hCut⟩
    (by dsimp only [X] at hX; omega) hNeed hTime
  obtain ⟨body,hBody,hEnds⟩ := hRun
  have hEntry : (P ++ (fullFoldHostProcedures P.length pOracle threshold inflation ++ R))[P.length]? =
      some (fullFoldHostEntryBody (P.length+2) (P.length+1) threshold inflation) := by
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [hEntry] at hBody
  cases Option.some.inj hBody
  rw [List.append_assoc]
  change Ends lim _ d _ _ (fullFoldHostFuel threshold inflation To x.n x.U) _
  exact hEnds

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Every integer satisfies the modulus-one divisibility test. Thus each
block's count is its live vertex extent, independently of the matrices. -/
theorem oracleCntOf_one (n s i : ℕ) (AB BC AC : List ℤ) :
    cntOf n s 1 AB BC AC i = min s (n-(i/(n*n))*s) := by
  let b := i/(n*n)
  have hSet : (Finset.range n).filter
      (fun c => InBlock n s b c ∧ (1 : ℤ) ∣ triSum n AB BC AC (i%(n*n)) c) =
      Finset.Ico (b*s) (min n ((b+1)*s)) := by
    ext c
    simp [InBlock,Finset.mem_Ico]
    omega
  simp only [cntOf,Nat.cast_one]
  rw [hSet,Nat.card_Ico]
  rw [Nat.add_mul,Nat.one_mul]
  change min n (b*s+s)-b*s = min s (n-b*s)
  omega

/-- Write one repeated count, using the existing verified linear pass. -/
def oracleOneFillBody : Stmt :=
  pass 3 (v 0) (v 1) (v 2) ;;
  .set 0 (k 0)

def oracleOneFillTime (count : ℕ) : ℕ := 13*count+15

theorem oracleOneFill_meets {lim : Limits} {P : Program}
    {d entry count dst value : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some oracleOneFillBody)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+count ≤ lim.space)
    (_hValue : (value : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,dst,value] μ (oracleOneFillTime count)
      (fun ret out => ret = 0 ∧ (∀ i < count, out (dst+i) = (value : ℤ)) ∧
        SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold oracleOneFillBody oracleOneFillTime
  refine Ends.next (13*count+6) ((Ends.pass (c := 3) (x := 0) (y := 1) (e := v 2)
    (T := 13*count+6) (fun _ => (value : ℤ)) (fun i hi => by
      simp [Expr.Safe,Expr.val])
    (Q := fun σ => σ.mem = wrote μ dst (fun _ => (value : ℤ)) count ∧
      σ.loc = Function.update (frame [count,dst,value]) 3 count)
    ⟨rfl,rfl⟩ hSpace hDst rfl rfl).mono le_rfl ?_) (by omega)
  rintro ⟨loc,mem⟩ ⟨rfl,rfl⟩
  rw [update_frame_setLocal]
  exact Ends.setTo 0 ⟨rfl,fun _ hi => wrote_done (μ := μ) (f := fun _ => (value : ℤ)) hi,
    fun _ hi => wrote_rest (μ := μ) (f := fun _ => (value : ℤ)) hi⟩ (by light_side) (by light_time)

/-- Select the live extent of one block and fill its n² entries. -/
def oracleOneBlockBody (pFill : ℕ) : Stmt :=
  .ite (v 2 <' v 3)
    (.call pFill [v 0,v 1,v 2] 0)
    (.call pFill [v 0,v 1,v 3] 0)

theorem oracleOneBlock_meets {lim : Limits} {P : Program}
    {d entry pFill count dst remaining s : ℕ} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody) (hDepth : d < lim.depth)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hDst : dst+count ≤ lim.space)
    (hRem : (remaining : ℤ) ≤ lim.word) (hS : (s : ℤ) ≤ lim.word) :
    Meets lim P entry d [count,dst,remaining,s] μ (oracleOneFillTime count+30)
      (fun ret out => ret = 0 ∧
        (∀ i < count, out (dst+i) = ((min s remaining : ℕ) : ℤ)) ∧
        SameOutside μ out dst count) := by
  apply Meets.of_body he
  unfold oracleOneBlockBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hh : remaining < s := by
      have h' : (remaining : ℤ) < (s : ℤ) := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast h'
    rw [min_eq_right hh.le]
    exact Ends.callTo (oracleOneFill_meets hFill hSpace hDst hRem) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)
  · intro h
    have hh : s ≤ remaining := by
      have h' : ¬ (remaining : ℤ) < (s : ℤ) := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast (le_of_not_gt h')
    rw [min_eq_left hh]
    exact Ends.callTo (oracleOneFill_meets hFill hSpace hDst hS) (fun _ _ h => h)
      (by light_side) hDepth (by light_time)

/-- Same ABI as the counting oracle. At modulus one it never reads input
matrix entries and writes one constant row per live middle block. -/
def oracleModulusOneBody (pCount pBlock : ℕ) : Stmt :=
  .call pCount [v 0,v 5] 9 ;;
  .set 10 (v 0 *' v 0) ;;
  .for 11 (v 9) (
    .call pBlock [v 10,v 7 +' v 11 *' v 10,v 0 -' v 11 *' v 5,v 5] 12) ;;
  .set 0 (k 0)

def oracleModulusOneTime (n s : ℕ) : ℕ :=
  let blocks := walshNativeBlockCount n s
  13*(blocks*(n*n))+110*blocks+100

theorem oracleModulusOne_meets {lim : Limits} {P : Program}
    {d entry pCount pBlock pFill fr : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hp : x.p = 1) (hPre : x.Pre μ fr)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hFree : fr ≤ lim.space)
    (hOne : 1 ≤ lim.word) (hDepth : d+1 < lim.depth) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
      (oracleModulusOneTime x.n x.s) (oracleTask.Post x μ fr) := by
  let blocks := walshNativeBlockCount x.n x.s
  let width := x.n*x.n
  let count := blocks*width
  let args : List ℤ := [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr]
  have hs := hPre.s_pos
  have hsn := hPre.s_le
  have hn : 0 < x.n := hs.trans hsn
  have hlive := (walshNativeBlockCount_live (n := x.n) hs).1
  have hCover := (walshNativeBlockCount_live (n := x.n) hs).2
  have hBlocksPos : 0 < blocks := by change x.n ≤ blocks*x.s at hCover; by_contra! h; simp [show blocks = 0 by omega] at hCover; omega
  have hLen : x.len = count := rfl
  have hCap : x.cnt+count ≤ lim.space := by rw [← hLen]; exact hPre.belowCnt.trans hFree
  have hWidth : 0 < width := Nat.mul_pos hn hn
  have hWidthL : width ≤ count := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right width hBlocksPos
  have hBlocksL : blocks ≤ count := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left blocks hWidth
  have hNL : x.n ≤ width := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left x.n hn
  have hNW : (x.n : ℤ) ≤ lim.word := by omega
  have hSW : (x.s : ℤ) ≤ lim.word := by omega
  have hBW : (blocks : ℤ) ≤ lim.word := by omega
  have hWidthW : (width : ℤ) ≤ lim.word := by omega
  let Inv (j : ℕ) (mem : ℕ → ℤ) :=
    (∀ b < j, ∀ i < width, mem (x.cnt+b*width+i) = ((min x.s (x.n-b*x.s) : ℕ) : ℤ)) ∧
    SameOutside μ mem x.cnt count
  apply Meets.of_body he
  unfold oracleModulusOneBody oracleModulusOneTime
  refine Ends.callToThen (walshRuntimeBlockCount_meets (d := d+1) (μ := μ) hCount hs hNW hSW)
    ?_ (by light_side [args]) (by omega) (by light_time [blocks,width,walshRuntimeBlockCountTime])
  rintro _ start ⟨rfl,hsame⟩
  subst start
  have hMul13 : blocks*(13*width) = 13*(blocks*width) := Nat.mul_left_comm _ _ _
  simp only [walshRuntimeBlockCountTime]
  have hWidthW' : (x.n : ℤ)*(x.n : ℤ) ≤ lim.word := by exact_mod_cast hWidthW
  light_set (width : ℤ) using width,Nat.cast_mul
  refine Ends.next (blocks*(oracleOneFillTime width+62)+10)
    (Ends.forScratch [12] Inv blocks (oracleOneFillTime width+54)
      ⟨by simp,SameOn.refl⟩ ?_ ?_ ?_ (by simp) (by simp) hBW ?_) ?_
  · intro j loc mem hj hInv
    have hL : j*x.s < x.n := hlive j hj
    let dst := x.cnt+j*width
    let rem := x.n-j*x.s
    have hEnd : dst+width ≤ x.cnt+count := by
      have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul] at h
      dsimp [dst,count]
      omega
    have hSub : (rem : ℤ) = (x.n : ℤ)-(j : ℤ)*(x.s : ℤ) := by
      dsimp [rem]
      rw [Nat.cast_sub hL.le,Nat.cast_mul]
    have hProd : (j : ℤ)*(x.s : ℤ) ≤ lim.word :=
      (by exact_mod_cast hL.le : (j : ℤ)*(x.s : ℤ) ≤ (x.n : ℤ)).trans hNW
    have hAddr : ((x.cnt : ℤ)+(j : ℤ)*(width : ℤ)) ≤ lim.word := by
      have h : dst ≤ lim.space := by omega
      exact (by exact_mod_cast h : (x.cnt : ℤ)+(j : ℤ)*(width : ℤ) ≤ (lim.space : ℤ)).trans hSpace
    have hMul : (j : ℤ)*(width : ℤ) ≤ lim.word := by omega
    have hRun := oracleOneBlock_meets (d := d+1) (μ := mem) (remaining := rem) hBlock
      hFill (by omega) hSpace (hEnd.trans hCap) (by dsimp [rem]; omega) hSW
    refine Ends.callTo hRun ?_ (by light_side [args,dst,hSub,Nat.cast_add,Nat.cast_mul]) (by omega) (by light_time)
    rintro _ out ⟨_,hRows,hFrame⟩
    have hInv' : Inv (j+1) out := by
      refine ⟨?_,?_⟩
      · intro b hb i hi
        by_cases heq : b = j
        · subst b
          simpa only [dst,rem] using hRows i hi
        · have hB : (b+1)*width ≤ j*width := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul,Nat.one_mul] at hB
          have hO : Outside dst width (x.cnt+b*width+i) := Or.inl (by dsimp [dst]; omega)
          exact (hFrame _ hO).trans (hInv.1 b (by omega) i hi)
      · intro z hz
        exact (hFrame _ (by unfold Outside at hz ⊢; dsimp [dst] at *; omega)).trans (hInv.2 _ hz)
    exact hInv'
  · intro loc mem hMem
    refine Ends.setTo 0 ?_ (by light_side)
      (by light_time [oracleOneFillTime,Nat.mul_add,hMul13,blocks,width])
    refine ⟨?_,fun i hi => hMem.2 i (hLen ▸ hi.2)⟩
    intro i hi
    have hi' : i < count := by simpa [cntList,count,blocks,width,walshNativeBlockCount] using hi
    have hb : i/width < blocks := (Nat.div_lt_iff_lt_mul hWidth).mpr hi'
    have hj : i%width < width := Nat.mod_lt _ hWidth
    have hSplit : i/width*width+i%width = i := by
      simpa [Nat.mul_comm] using Nat.div_add_mod i width
    have hData := hMem.1 (i/width) hb (i%width) hj
    rw [Nat.add_assoc,hSplit] at hData
    simpa only [cntList,List.getElem_map,List.getElem_range,hp,oracleCntOf_one,width] using hData
  · intro
    light_side
  · simp only [Expr.cost]
    have hm := Nat.mul_le_mul_left blocks (show 1+(oracleOneFillTime width+54)+7 ≤
      oracleOneFillTime width+62 by omega)
    omega
  · light_time [oracleOneFillTime,Nat.mul_add,hMul13,blocks,width]



/-- Choose the linear modulus-one initialization or the general oracle
without changing the host's original nine-argument ABI. -/
def oracleModulusDispatchBody (pOne pMany : ℕ) : Stmt :=
  .ite (v 6 =' k 1)
    (.call pOne [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)
    (.call pMany [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8] 0)

theorem oracleModulusDispatch_meets {lim : Limits} {P : Program}
    {d entry pOne pMany pCount pBlock pFill fr generalTime : ℕ} {x : OracleInst} {μ : ℕ → ℤ}
    (he : P[entry]? = some (oracleModulusDispatchBody pOne pMany))
    (hOneCode : P[pOne]? = some (oracleModulusOneBody pCount pBlock))
    (hCount : P[pCount]? = some walshRuntimeBlockCountBody)
    (hBlock : P[pBlock]? = some (oracleOneBlockBody pFill))
    (hFill : P[pFill]? = some oracleOneFillBody)
    (hGeneral : 1 < x.p →
      Meets lim P pMany (d+1) [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
        generalTime (oracleTask.Post x μ fr))
    (hPre : x.Pre μ fr) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr ≤ lim.space) (hOne : 1 ≤ lim.word) (hDepth : d+2 < lim.depth)
    (hArgs : ∀ a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ), |a| ≤ lim.word) :
    Meets lim P entry d [x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] μ
      ((if x.p = 1 then oracleModulusOneTime x.n x.s else generalTime)+35)
      (oracleTask.Post x μ fr) := by
  have hArg (a : ℤ) (ha : a ∈ ([x.n,x.U,x.ab,x.bc,x.ac,x.s,x.p,x.cnt,fr] : List ℤ)) :=
    abs_le.mp (hArgs a ha)
  have hN := hArg x.n (by simp)
  have hU := hArg x.U (by simp)
  have hAB := hArg x.ab (by simp)
  have hBC := hArg x.bc (by simp)
  have hAC := hArg x.ac (by simp)
  have hS := hArg x.s (by simp)
  have hP := hArg x.p (by simp)
  have hCnt := hArg x.cnt (by simp)
  apply Meets.of_body he
  unfold oracleModulusDispatchBody
  refine Ends.iteLast ?_ ?_ (by light_side) (by light_time)
  · intro h
    have hp : x.p = 1 := by
      have hh : (x.p : ℤ) = 1 := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast hh
    rw [if_pos hp]
    exact Ends.callTo (oracleModulusOne_meets (d := d+1) hOneCode hCount hBlock hFill hp
      hPre hSpace hFree hOne (by omega)) (fun _ _ h => h) (by light_side) (by omega) (by light_time)
  · intro h
    have hp : x.p ≠ 1 := by
      have hh : (x.p : ℤ) ≠ 1 := by simpa [Cond.Holds,Expr.val,frame] using h
      exact_mod_cast hh
    have hPos := hPre.p_pos
    rw [if_neg hp]
    exact Ends.callTo (hGeneral (by omega : 1 < x.p)) (fun _ _ h => h)
      (by light_side) (by omega) (by light_time)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open ThreeSumApsp.WordRam




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The native block generator returns the job count directly into the
left batch's ABI. No descriptor entries or job count are passed by the caller. -/
def walshNativeLeftBatchBody (pPrepare pBatch : ℕ) : Stmt :=
  .call pPrepare [v 0,v 1,v 2,v 3,v 4] 12 ;;
  .call pBatch [v 5,v 2,v 4,v 0,v 6,v 7,v 8,v 9,v 12,k 0,k 0,v 11,v 10] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Walk live block ordinals using one reusable workspace. The coefficient
table is indexed globally by vertex, residue, then frequency. -/
def walshAllRightBlocksBody (pNative : ℕ) : Stmt :=
  .for 15 (v 14)
    (.call pNative [v 0,v 15,v 2,v 3,v 4,v 5,v 6,v 7,
      v 8 +' v 15 *' v 3 *' v 4 *' v 13,v 9,v 10,v 11,v 12,v 13] 16) ;;
  .set 0 (k 0)

def walshAllRightBlocksTime (blocks budget : ℕ) : ℕ :=
  blocks*(budget+80)+20






end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Walk live block ordinals using one reusable workspace. The coefficient
table is indexed globally by vertex, residue, then frequency. -/
def walshAllLeftBlocksBody (pNative : ℕ) : Stmt :=
  .for 13 (v 12)
    (.call pNative [v 0,v 13,v 2,v 3,v 4,v 5,v 6,v 7,
      v 8 +' v 13 *' v 3 *' v 4 *' v 11,v 9,v 10,v 11] 14) ;;
  .set 0 (k 0)

def walshAllLeftBlocksTime (blocks budget : ℕ) : ℕ :=
  blocks*(budget+80)+20



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- One inverse setup for the whole trial, using a dedicated powers table. -/
def walshTrialInversePrepareBody (pPow pInverse : ℕ) : Stmt :=
  .call pPow [v 3,v 4,k 2] 5 ;;
  .call pInverse [v 0,v 1,v 2,v 3,v 4] 0

def walshTrialInversePrepareTime (p exponent invBits : ℕ) : ℕ :=
  powTableTime invBits+oraclePowTwoInverseTime p exponent invBits+20


/-- Call the all-block right encoder once with the computed inverse. Entry
arguments use its ordinary ABI with the side exponent in slot eleven,
followed by the dedicated inverse powers base and length. -/
def walshUnitAllRightBlocksBody (pPrepare pAll : ℕ) : Stmt :=
  .call pPrepare [v 4,v 11,v 12,v 15,v 16] 17 ;;
  .call pAll [v 0,k 0,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 17,v 12,v 13,v 14] 0



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Selector reads on the shared table. A padded middle coordinate has no
underlying native row and contributes zero. -/
def oracleWalshSelectorTableRead {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hp : 0 < x.p) (mem : ℕ → ℤ) (base : ℕ)
    (h : FoldMiddle (oracleUnitPackedLayout x index hp).middleBits)
    (f : Fin (oracleUnitPackedLayout x index hp).outerBits → Bool) : ℤ :=
  match (oracleUnitPackedLayout x index hp).middleDecode h with
  | none => 0
  | some t => mem (base+walshBatchCoefficientRank (t.1.val*x.p+t.2.val) f)


/-- Substitute the loaded coefficient tables into one aligned raw term.
The same term is used in both the low and the high leaf sums. -/
def oracleWalshSelectorTableContribution {x : OracleInst} [NeZero x.p] {index : ℕ}
    (hp : 0 < x.p) (mem : ℕ → ℤ) (leftBase rightBase : ℕ)
    (q : FullFoldWalshRequest (oracleUnitPackedLayout x index hp).middleBits
      (oracleUnitPackedLayout x index hp).outerBits)
    (pair : AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits ×
      AlignedRawHalf (oracleUnitPackedLayout x index hp).middleBits
        (oracleUnitPackedLayout x index hp).outerBits) : ℤ :=
  alignedRawPairTerm q.normalL q.normalR q.signsL q.signsR (fun l r =>
    let h := q.middle (alignedRareBits l, alignedRareBits r)
    oracleWalshSelectorTableRead hp mem leftBase h (q.freqL (alignedFrequencyBits r)) *
    oracleWalshSelectorTableRead hp mem rightBase h (q.freqR (alignedFrequencyBits l))) pair.1 pair.2



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Materialize both tables using shared transform scratch. The right
controller owns the inverse preparation and runs after the left controller. -/
def walshTrialTablesBody (pLeft pRight : ℕ) : Stmt :=
  .call pLeft [v 0,k 0,v 1,v 2,v 3,v 4,v 6,v 7,v 8,v 10,v 11,v 12,v 13] 18 ;;
  .call pRight [v 0,k 0,v 1,v 2,v 3,v 5,v 6,v 7,v 9,v 10,v 11,v 14,v 15,v 12,v 13,v 16,v 17] 0

def walshTrialTablesTime (leftTime rightTime : ℕ) : ℕ := leftTime+rightTime+100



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

/-- Prepare the two residue arrays at the caller's assigned bases. The
shared reduction scratch begins at the trial's free pointer. -/
def walshTrialCacheBody (pResidues : ℕ) : Stmt :=
  .set 7 (v 4 *' v 4) ;;
  .call pResidues [v 0,v 2,v 7,v 5,k 1,v 6] 8 ;;
  .call pResidues [v 1,v 3,v 7,v 5,k 0 -' k 1,v 6] 0

def walshTrialCacheTime (n U : ℕ) : ℕ :=
  2*oracleOperandResiduesTime (n*n) U+55

def WalshTrialCachesReady (μ mem : ℕ → ℤ) (bc ac left right n p fr : ℕ) : Prop :=
  (∀ k < n*n, mem (left+k) = μ (bc+k) % (p : ℤ)) ∧
  (∀ k < n*n, mem (right+k) = (-μ (ac+k)) % (p : ℤ)) ∧
  (∀ i < fr, Outside left (n*n) i → Outside right (n*n) i → mem i = μ i)



/-- The cache setup and dual table encoder share the trial scratch pointer.
The raw matrix source addresses are appended to the existing table ABI. -/
def walshCachedTrialTablesBody (pCache pTables : ℕ) : Stmt :=
  .call pCache [v 18,v 19,v 4,v 5,v 1,v 3,v 15] 20 ;;
  .call pTables [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13,v 14,v 15,v 16,v 17] 0

def walshCachedTrialTablesTime (n U tableTime : ℕ) : ℕ :=
  walshTrialCacheTime n U+tableTime+40



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Prepare the trial packing record, then load its numeric fields into the
dual encoder's existing ABI. Inverse scratch capacity is supplied separately. -/
def walshPackedTrialTablesBody (pPacking pTables : ℕ) : Stmt :=
  .call pPacking [v 1,v 2,v 3,v 13] 14 ;;
  .call pTables [v 0,v 1,v 2,v 3,v 4,v 5,v 6,M (v 13 +' k 2),v 7,v 8,
    M (v 13 +' k 3),v 9,M (v 13 +' k 4),M (v 13 +' k 9),M (v 13),v 10,v 11,v 12] 0

def walshPackedTrialTablesTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  walshRuntimeShapeTime x.n x.s x.p + walshRuntimeBlockCountTime (walshNativeBlockCount x.n x.s)
    + 50 + (walshNativeFixedTrialEncoderFuel x hp+100) + 80



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Fill the signed residue caches from the raw matrices, then compute
the packing parameters and materialize both canonical coefficient tables. -/
def walshRawPackedTrialTablesBody (pCache pPacked : ℕ) : Stmt :=
  .call pCache [v 14,v 15,v 4,v 5,v 1,v 3,v 10] 16 ;;
  .call pPacked [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10,v 11,v 12,v 13] 0

def walshRawPackedTrialTablesTime (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  walshTrialCacheTime x.n x.U+walshPackedTrialTablesTime x hp+60


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- The two native residue scans, including the call sequence that attaches
them to table construction. The word model is unchanged. -/
theorem walshTrialCacheTime_exact (n U : ℕ) :
    walshTrialCacheTime n U+40 = 86*(n*n)*Nat.log 2 (U+1)+286*(n*n)+135 := by
  unfold walshTrialCacheTime oracleOperandResiduesTime
  ring

private theorem natLogTwo_cast_le (U : ℕ) :
    (Nat.log 2 (U+1) : ℝ) ≤ Real.log ((U+1 : ℕ) : ℝ)/Real.log 2 := by
  have h := Nat.pow_log_le_self 2 (show U+1 ≠ 0 by omega)
  have hR : (2 : ℝ)^Nat.log 2 (U+1) ≤ ((U+1 : ℕ) : ℝ) := by exact_mod_cast h
  have hLog := Real.log_le_log (show 0 < (2 : ℝ)^Nat.log 2 (U+1) by positivity) hR
  rw [Real.log_pow] at hLog
  exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hLog

/-- For fixed weight-growth constants (C,A), cache setup is
(O(n^{2.1})). This includes the entry overhead. The required word/space
bounds of the actual RAM calls remain separate from fuel. -/
theorem walshTrialCacheTime_polynomial_weights
    (C A : ℝ) (hC : 1 ≤ C) (hA : 0 ≤ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n U : ℕ, 1 ≤ n →
      ((U+1 : ℕ) : ℝ) ≤ C*(n : ℝ)^A →
      ((walshTrialCacheTime n U+40 : ℕ) : ℝ) ≤ K*(n : ℝ)^(21/10 : ℝ) := by
  let L := (Real.log C+10*A)/Real.log 2
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨86*L+421,by positivity,?_⟩
  intro n U hn hU
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  let X := (n : ℝ)^(1/10 : ℝ)
  have hX : 1 ≤ X := Real.one_le_rpow hnR (by norm_num)
  have hCX : 0 < C*(n : ℝ)^A := by positivity
  have hLogU := Real.log_le_log (by positivity : 0 < ((U+1 : ℕ) : ℝ)) hU
  rw [Real.log_mul (by positivity : C ≠ 0) (by positivity : (n : ℝ)^A ≠ 0),
    Real.log_rpow hnp] at hLogU
  have hLogN : Real.log n ≤ 10*X := by
    have hh := Real.log_le_rpow_div (x := (n : ℝ)) (ε := (1/10 : ℝ)) (by positivity) (by norm_num)
    change _ ≤ X/(1/10 : ℝ) at hh
    linarith only [hh]
  have hLogBound : (Nat.log 2 (U+1) : ℝ) ≤ L*X := by
    refine (natLogTwo_cast_le U).trans ?_
    apply (div_le_iff₀ hlog2).2
    have hFirst : Real.log C ≤ Real.log C*X := le_mul_of_one_le_right hlogC hX
    have hSecond := mul_le_mul_of_nonneg_left hLogN hA
    unfold L
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hlog2.ne']
    nlinarith only [hLogU,hFirst,hSecond]
  have hn2 : (1 : ℝ) ≤ (n : ℝ)^2 := one_le_pow₀ hnR
  have hnX : (1 : ℝ) ≤ (n : ℝ)^2*X := by
    exact one_le_mul_of_one_le_of_one_le hn2 hX
  have hNXPow : (n : ℝ)^2*X = (n : ℝ)^(21/10 : ℝ) := by
    unfold X
    rw [← Real.rpow_natCast (n : ℝ) 2,← Real.rpow_add hnp]
    norm_num
  rw [walshTrialCacheTime_exact]
  push_cast
  rw [← hNXPow]
  have hTerm := mul_le_mul_of_nonneg_left hLogBound (show (0 : ℝ) ≤ 86*((n : ℝ)*(n : ℝ)) by positivity)
  have h2X : (n : ℝ)^2 ≤ (n : ℝ)^2*X := le_mul_of_one_le_right (by positivity) hX
  nlinarith only [hTerm,h2X,hnX]


/-- For a polynomially bounded trial modulus, computing packing metadata,
counting the blocks and calling the packed wrapper adds only linear fuel. -/
theorem walshRawPackedTrialTablesTime_le (x : OracleInst) (hp : 0 < x.p)
    (hn : 0 < x.n) (hs : 0 < x.s) (hsn : x.s ≤ x.n) (hpn : x.p ≤ x.n^2) :
    walshRawPackedTrialTablesTime x hp ≤
      walshCachedTrialTablesTime x.n x.U (walshNativeFixedTrialEncoderFuel x hp+100)+1200*x.n := by
  have h := walshRuntimeTrialPackingTime_le hn hs hsn hp hpn
  unfold walshRawPackedTrialTablesTime walshPackedTrialTablesTime walshCachedTrialTablesTime
  omega


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Two side rows for the left cache and the negated right cache. -/
def walshDenseSweepSideTableBody : Stmt :=
  .store (v 0) (v 1) ;;
  .store (v 0 +' k 1) (k 1) ;;
  .store (v 0 +' k 2) (v 2) ;;
  .store (v 0 +' k 3) (k 0 -' v 3) ;;
  .set 0 (k 0)


/-- Emit the native start and truncated vertex count for each live block. -/
def walshDenseSweepBlockTableBody : Stmt :=
  .for 4 (v 3) (
    .set 5 (v 0 +' k 2 *' v 4) ;;
    .set 6 (v 4 *' v 2) ;;
    .set 7 (v 1 -' v 6) ;;
    .store (v 5) (v 6) ;;
    .ite (v 7 <' v 2)
      (.store (v 5 +' k 1) (v 7))
      (.store (v 5 +' k 1) (v 2))) ;;
  .set 0 (v 3)

def walshDenseSweepBlockTableTime (blocks : ℕ) : ℕ := 80*blocks+20


/-- Build both tables and compute the exact number of live middle blocks. -/
def walshDenseSweepTablesBody (pCount pSide pBlock : ℕ) : Stmt :=
  .call pCount [v 0,v 1] 7 ;;
  .call pSide [v 5,v 3,v 4,v 2] 8 ;;
  .call pBlock [v 6,v 0,v 1,v 7] 0

def walshDenseSweepTablesTime (blocks : ℕ) : ℕ :=
  walshRuntimeBlockCountTime blocks+45+walshDenseSweepBlockTableTime blocks+100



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

/-- Count a selected raw symbol in a dense selector word. -/
def walshRawCountBody : Stmt :=
  .for 4 (v 1) (.ite (M (v 0 +' v 4) =' v 2) (.set 3 (v 3 +' k 1)) .skip) ;;
  .set 0 (v 3)

def walshRawCountTime (len : ℕ) : ℕ := 40*len+20

def walshRawCount (word : ℕ → ℕ) (symbol len : ℕ) : ℕ :=
  ((Finset.range len).filter (fun j => word j = symbol)).card





/-- Exactly the normal word's valid, catalogued private mask is eligible. -/
def walshGlobalGood {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (normal : Fin (M+k) → Fin 4) : Prop :=
  ∃ hc : (alignedNormalPrivate normal).card = M, ⟨alignedNormalPrivate normal,hc⟩ ∈ good


/-- Read a weighted global operand. The good-block callback runs only on a
matching signed run, and misses return before evaluating the coefficient. -/
def walshGlobalOperandBody (pCount pGood pRead : ℕ) : Stmt :=
  .call pCount [v 0,v 2,k 3] 7 ;;
  .call pCount [v 1,v 2,k 2] 8 ;;
  .ite (v 3 =' k 1) (.set 9 (v 7 -' v 8)) (.set 9 (v 8 -' v 7)) ;;
  .ite (v 9 =' v 4)
    (.call pGood [v 0,v 2,v 6] 10 ;;
      .ite (v 10 =' k 1)
        (.call pRead [v 0,v 1,v 3,v 6] 11 ;;
          .set 0 (M (v 5 +' v 7) *' v 11))
        (.set 0 (k 0)))
    (.set 0 (k 0))



/-- Compute the catalog key directly from the normal word, treating both
normal-private symbols (2 and 3) as one. -/
def walshPrivateMaskKeyBody : Stmt :=
  .for 3 (v 1)
    (.ite (k 1 <' M (v 0 +' v 3))
      (.set 2 (v 2 +' v 2 +' k 1))
      (.set 2 (v 2 +' v 2))) ;;
  .set 0 (v 2)



/-- The good-block callback consumes the normal word and a context with
levels, count, sorted keys, search powers, and unit payloads. -/
def walshGlobalGoodCatalogBody (pKey pFind : ℕ) : Stmt :=
  .call pKey [v 0,v 1] 3 ;;
  .call pFind [M (v 2),M (v 2 +' k 1),M (v 2 +' k 2),v 3,M (v 2 +' k 3),M (v 2 +' k 4)] 0




/-- Read the band lookup's static matrix and dimension fields at offsets
5–11 of the operand context. Offsets 0–4 remain the good catalog context. -/
def walshGlobalPhysicalReadBody (pBand : ℕ) : Stmt :=
  .call pBand [M (v 3 +' k 5),M (v 3 +' k 6),v 0,v 1,
    M (v 3 +' k 7),M (v 3 +' k 8),M (v 3 +' k 9),M (v 3 +' k 10),v 2,M (v 3 +' k 11)] 0





/-- The reference band when every accepted normal block shares the native
full coefficient table and no translated/cyclic crop is applied. -/
def walshNativePhysicalBand {x : Filter2.OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (source : ℕ → ℤ) (right : Bool) :
    WalshBandTransform ℤ layout.middleBits layout.outerBits :=
  fun _ _ f h => ∑ a, binaryWalsh a f *
    (if right then layout.right source h a else layout.left source h a)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch



/-- The little-endian rank used by the verified locator has the indicated
Boolean word as its binary digits. -/
theorem walshWordIndex_testBit {n : ℕ} (word : Fin n → Bool) (i : Fin n) :
    ((walshWordIndex n word).val).testBit i.val = word i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    let lo : Fin n → Bool := fun j => word j.castSucc
    let hi := word (Fin.last n)
    let r := (walshWordIndex n lo).val
    have hRank : (walshWordIndex (n+1) word).val = r + if hi then 2^n else 0 := by
      have he : Fin.snoc lo hi = word := by
        funext j
        refine Fin.lastCases ?_ (fun a => ?_) j <;> simp [lo,hi]
      rw [← walshWordIndex_snoc lo hi, he]
    have hr : r < 2^n := (walshWordIndex n lo).isLt
    revert i
    apply Fin.lastCases
    · change ((walshWordIndex (n+1) word).val).testBit n = hi
      rw [hRank]
      have hTest (a : ℕ) : a.testBit n = (a / 2^n).testBit 0 := by
        simpa only [Nat.zero_add] using Nat.testBit_add a 0 n
      rw [hTest]
      cases hi
      · simp [Nat.div_eq_of_lt hr]
      · rw [if_pos (rfl : true = true), show r+2^n = r+1*2^n by simp,
          Nat.add_mul_div_right _ _ (by positivity : 0 < (2 : ℕ)^n), Nat.div_eq_of_lt hr]
        decide
    · intro i
      change ((walshWordIndex (n+1) word).val).testBit i.val = lo i
      have hm : ((walshWordIndex (n+1) word).val) % 2^n = r := by
        rw [hRank]
        cases hi <;> simp [Nat.mod_eq_of_lt hr]
      have ht := Nat.testBit_mod_two_pow (walshWordIndex (n+1) word).val n i.val
      rw [hm] at ht
      have hlow : r.testBit i.val = lo i := ih lo i
      rw [hlow] at ht
      simpa [i.isLt] using ht.symm

/-- In characteristic two the inverse translation toggles exactly the
shift bits. -/
theorem walshMiddleShift_symm_xor_digit {M : ℕ} (s : Fin M → ZMod 2)
    (word : Fin M → Bool) (i : Fin M) :
    (walshMiddleShift s).symm word i = (word i ^^ walshBitEquiv.symm (s i)) := by
  let x := (walshMiddleShift s).symm word
  have h := congrFun (walshMiddleShift_address s x) i
  rw [Equiv.apply_symm_apply] at h
  change walshBitEquiv (x i) + s i = walshBitEquiv (word i) at h
  have hs : walshBitEquiv (walshBitEquiv.symm (s i)) = s i := Equiv.apply_symm_apply _ _
  rw [← hs] at h
  change x i = (word i ^^ walshBitEquiv.symm (s i))
  generalize x i = a at *
  generalize word i = b at *
  generalize walshBitEquiv.symm (s i) = c at *
  cases a <;> cases b <;> cases c <;> revert h <;> decide

/-- An inverse middle translation can be performed on the rank by XOR,
without rebuilding a transformed coefficient table. -/
theorem walshMiddleShift_symm_xor_rank {M : ℕ} (s : Fin M → ZMod 2)
    (word : Fin M → Bool) :
    (walshWordIndex M ((walshMiddleShift s).symm word)).val =
      (walshWordIndex M word).val ^^^
        (walshWordIndex M (fun i => walshBitEquiv.symm (s i))).val := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  by_cases hi : i < M
  · let j : Fin M := ⟨i,hi⟩
    have h₁ := walshWordIndex_testBit ((walshMiddleShift s).symm word) j
    have h₂ := walshWordIndex_testBit word j
    have h₃ := walshWordIndex_testBit (fun i => walshBitEquiv.symm (s i)) j
    change _ at h₁ h₂ h₃
    rw [h₁,h₂,h₃]
    exact walshMiddleShift_symm_xor_digit s word j
  · have hBound : (2 : ℕ)^M ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    have hh (w : Fin M → Bool) : (walshWordIndex M w).val.testBit i = false :=
      Nat.testBit_lt_two_pow ((walshWordIndex M w).isLt.trans_le hBound)
    simp only [hh, Bool.false_xor]





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Strip one high bit from a live remainder and toggle the Boolean
accumulator if that bit was set. The bit weight lives in slot seven. -/
def walshMiddleXorDropBody (arg : ℕ) : Stmt :=
  .ite (v arg <' v 7) .skip
    (.set arg (v arg -' v 7) ;; .set 5 (k 1 -' v 5))

theorem walshMiddleXorDrop_ends
    {lim : Limits} {P : Program} {d arg : ℕ} {loc : ℕ → ℤ} {μ : ℕ → ℤ}
    (lo power : ℕ) (bit parity : Bool)
    (ha5 : arg ≠ 5) (_ha7 : arg ≠ 7)
    (harg : loc arg = (lo : ℤ) + if bit then (power : ℤ) else 0)
    (hpow : loc 7 = (power : ℤ)) (hpar : loc 5 = walshLocatorBitWord parity)
    (hlo : lo < power) (hPower : (power : ℤ) ≤ lim.word)
    (_hVal : |loc arg| ≤ lim.word) (hOne : 1 ≤ lim.word) :
    Ends lim P d (walshMiddleXorDropBody arg) ⟨loc,μ⟩ 20
      (fun σ => σ = ⟨Function.update (Function.update loc arg (lo : ℤ)) 5
        (walshLocatorBitWord (parity ^^ bit)),μ⟩) := by
  have hloZ : (lo : ℤ) < power := by exact_mod_cast hlo
  have hparFit : |walshLocatorBitWord parity| ≤ lim.word := by
    cases parity <;> simp [walshLocatorBitWord] <;> omega
  unfold walshMiddleXorDropBody
  refine Ends.iteLast ?_ ?_ (by exact ⟨trivial,trivial⟩) (by light_time)
  · intro hh
    have ht : (lo : ℤ) + (if bit then (power : ℤ) else 0) < power := by
      simpa [Cond.Holds,Expr.val,harg,hpow] using hh
    have hb : bit = false := by cases bit <;> simp_all ; try omega
    have he : loc arg = (lo : ℤ) := by simp [harg,hb]
    refine Ends.skip ?_
    simp [hb,← he,Function.update_eq_self,hpar]

  · intro hh
    have ht : ¬((lo : ℤ) + (if bit then (power : ℤ) else 0) < power) := by
      simpa [Cond.Holds,Expr.val,harg,hpow] using hh
    have hb : bit = true := by cases bit <;> simp_all ; try omega
    have hloEq : loc arg-(power : ℤ) = lo := by simp [harg,hb]
    refine Ends.pieceThen (T₁ := 5)
      (R := fun σ => σ = ⟨Function.update loc arg (lo : ℤ),μ⟩)
      ?_ ?_ (by light_time)
    · exact Ends.setLast (by simp [Expr.val,hpow,hloEq])
        (by light_side [hpow,hloEq]) (by light_time)
    · rintro _ rfl
      have hflip : (1 : ℤ)-walshLocatorBitWord parity = walshLocatorBitWord (parity ^^ true) := by
        cases parity <;> decide
      have hflipFit : |walshLocatorBitWord (parity ^^ true)| ≤ lim.word := by
        cases parity <;> simp [walshLocatorBitWord] <;> omega
      refine Ends.setLast ?_ (by cases parity <;> light_side [Ne.symm ha5,hpar,walshLocatorBitWord]) (by light_time)
      simp [Expr.val,Ne.symm ha5,hpar,hflip,hb]


def walshMiddleXorBody : Stmt :=
  .for 6 (v 3)
    (.set 7 (M (v 2 +' (v 3 -' k 1 -' v 6))) ;;
      .set 5 (k 0) ;;
      walshMiddleXorDropBody 0 ;;
      walshMiddleXorDropBody 1 ;;
      .set 4 (v 4 +' v 5 *' v 7)) ;;
  .set 0 (v 4)

private theorem walshXorPrefix_succ {bits : ℕ} (w : Fin bits → Bool) (j : Fin bits) :
    (walshFrequencyPrefix w (j.val+1) : ℤ) =
      (walshFrequencyPrefix w j.val : ℤ) + if w j then (2 : ℤ)^j.val else 0 := by
  have hh : walshFrequencyPrefix w (j.val+1) =
      walshFrequencyPrefix w j.val + if w j then 2^j.val else 0 := by
    unfold walshFrequencyPrefix
    rw [Finset.sum_range_succ, dif_pos j.isLt]
  rw [hh]
  cases w j <;> simp

private theorem walshXorPrefix_mono {bits : ℕ} (w : Fin bits → Bool) :
    Monotone (walshFrequencyPrefix w) := by
  unfold walshFrequencyPrefix
  exact fun a b hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem walshMiddleXor_meets
    {lim : Limits} {P : Program} {d entry powers bits : ℕ} {μ : ℕ → ℤ}
    (u v' : Fin bits → Bool)
    (he : P[entry]? = some walshMiddleXorBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits u).val,(walshWordIndex bits v').val,powers,bits] μ
      (80*bits+20) (fun ret out =>
        ret = ((walshWordIndex bits (fun i => u i ^^ v' i)).val : ℤ) ∧ out = μ) := by
  apply Meets.of_body he
  let w := fun i : Fin bits => u i ^^ v' i
  let acc := fun j => (walshFrequencyPrefix w bits : ℤ)-walshFrequencyPrefix w (bits-j)
  let state := fun j (p : Bool) (weight : ℤ) => State.mk
    (frame [walshFrequencyPrefix u (bits-j),walshFrequencyPrefix v' (bits-j),powers,bits,
      acc j,walshLocatorBitWord p,j,weight]) μ
  let Inv := fun j σ => ∃ p weight, σ = state j p weight
  have hBits : (bits : ℤ) ≤ lim.word := by omega
  have hLimit (j : ℕ) (hj : j ≤ bits) : ((2^j : ℕ) : ℤ) ≤ lim.word :=
    (by exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj :
      ((2^j : ℕ) : ℤ) ≤ ((2^bits : ℕ) : ℤ)).trans hBound
  have hPre (z : Fin bits → Bool) (j : ℕ) (hj : j ≤ bits) :
      (walshFrequencyPrefix z j : ℤ) ≤ lim.word :=
    (by exact_mod_cast (walshFrequencyPrefix_lt z j).le : _ ≤ ((2^j : ℕ) : ℤ)).trans (hLimit j hj)
  have hAcc (j : ℕ) : 0 ≤ acc j ∧ acc j ≤ lim.word := by
    have hn := walshXorPrefix_mono w (show bits-j ≤ bits by omega)
    have ht := hPre w bits le_rfl
    unfold acc
    omega
  unfold walshMiddleXorBody
  refine Ends.next (80*bits+10) (Ends.for Inv bits 67 ?_ ?_ ?_ ?_ hBits ?_) ?_
  · refine ⟨false,0,?_⟩
    simp [state,acc,update_frame_setLocal,setLocal,walshFrequencyPrefix_full,walshLocatorBitWord]
    exact (frame_append_zeros [↑↑((walshWordIndex bits) u),↑↑((walshWordIndex bits) v'),
      ↑powers,↑bits,0,0,0] 1).symm
  · rintro i σ hi _ ⟨p,weight,rfl⟩
    let j : Fin bits := ⟨bits-1-i, by omega⟩
    have hlen : bits-i = j.val+1 := by dsimp [j]; omega
    have hnext : bits-(i+1) = j.val := by dsimp [j]; omega
    let pw := (2 : ℕ)^j.val
    have hCell : μ (powers+j.val) = (pw : ℤ) := hPowers _ j.isLt
    have hIndex : (powers : ℤ)+((bits : ℤ)-1-i) = ((powers+j.val : ℕ) : ℤ) := by
      have hj : j.val = bits-1-i := rfl
      omega
    have hCellZ : μ ((powers : ℤ)+((bits : ℤ)-1-i)).toNat = (pw : ℤ) := by
      rw [hIndex, Int.toNat_natCast]
      exact hCell
    have hPower : (pw : ℤ) ≤ lim.word := hLimit _ j.isLt.le
    have hPow0 : 0 ≤ (pw : ℤ) := by positivity
    light_set (pw : ℤ) using state,hCellZ,hCell
    light_set 0 using state
    have hU := walshXorPrefix_succ u j
    have hV := walshXorPrefix_succ v' j
    have hW := walshXorPrefix_succ w j
    have hUz : (walshFrequencyPrefix u (bits-i) : ℤ) =
        walshFrequencyPrefix u j.val + if u j then (pw : ℤ) else 0 := by
      rw [hlen,hU]
      norm_cast
    have hVz : (walshFrequencyPrefix v' (bits-i) : ℤ) =
        walshFrequencyPrefix v' j.val + if v' j then (pw : ℤ) else 0 := by
      rw [hlen,hV]
      norm_cast
    let loc := frame [walshFrequencyPrefix u (bits-i),walshFrequencyPrefix v' (bits-i),powers,bits,
        acc i,0,i,(pw : ℤ)]
    change Ends _ _ _ _ ⟨loc,μ⟩ _ _
    have huFit := hPre u (bits-i) (Nat.sub_le _ _)
    have hvFit := hPre v' (bits-i) (Nat.sub_le _ _)
    have hDropU := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 0)
      (loc := loc) (μ := μ) (walshFrequencyPrefix u j.val) pw (u j) false
      (by decide) (by decide) (by simpa [loc] using hUz) rfl rfl
      (walshFrequencyPrefix_lt u j.val) hPower
      (by simpa [loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using huFit) hOne
    refine Ends.pieceThen hDropU ?_ (by light_time)
    rintro _ rfl
    let loc' := Function.update (Function.update loc 0 (walshFrequencyPrefix u j.val : ℤ)) 5
      (walshLocatorBitWord (false ^^ u j))
    have hDropV := walshMiddleXorDrop_ends (P := P) (d := d) (arg := 1)
      (loc := loc') (μ := μ) (walshFrequencyPrefix v' j.val) pw (v' j) (false ^^ u j)
      (by decide) (by decide) (by simpa [loc',loc] using hVz) (by simp [loc',loc]) (by simp [loc',loc])
      (walshFrequencyPrefix_lt v' j.val) hPower
      (by simpa [loc',loc,abs_of_nonneg (Nat.cast_nonneg (α := ℤ) _)] using hvFit) hOne
    refine Ends.pieceThen hDropV ?_ (by light_time)
    rintro _ rfl
    have hAccStep : acc (i+1) = acc i + walshLocatorBitWord (w j)*(pw : ℤ) := by
      unfold acc
      rw [hlen,hnext,hW]
      cases hw : w j <;> (simp [walshLocatorBitWord,pw]; try omega)
    have hStepFit := hAcc (i+1)
    have hOldFit := hAcc i
    have hBitFit : 0 ≤ walshLocatorBitWord (w j)*(pw : ℤ) ∧
        walshLocatorBitWord (w j)*(pw : ℤ) ≤ lim.word := by
      cases hw : w j <;> (simp [walshLocatorBitWord,hPower]; try omega)
    have hBitFitZ : 0 ≤ walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val ∧
        walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val ≤ lim.word := by
      simpa only [w,pw,Nat.cast_pow,Nat.cast_ofNat] using hBitFit
    have hAccStepZ : acc (i+1) = acc i + walshLocatorBitWord (u j ^^ v' j)*(2 : ℤ)^j.val := by
      simpa only [w,pw,Nat.cast_pow,Nat.cast_ofNat] using hAccStep
    refine Ends.setLast ?_ (by light_side [hAccStep,hAccStepZ,loc',loc,w,pw]) (by light_time)
    constructor
    · simp [loc',loc,Expr.val]
    · refine ⟨w j,pw,?_⟩
      simp [state,loc',loc,Expr.val,hnext,hAccStep,w,Nat.cast_add,update_frame_setLocal]
  · rintro _ _ ⟨p,weight,rfl⟩
    have hAccFinal : acc bits = (walshWordIndex bits w).val := by
      simp [acc,walshFrequencyPrefix, ← walshFrequencyPrefix_full]
    have := hAcc bits
    exact Ends.setTo (acc bits) ⟨by simp [setLocal,hAccFinal,w],rfl⟩
      (by light_side [state]) (by light_time)
  · rintro _ _ _ _ ⟨p,weight,rfl⟩
    light_side [state]
  · light_time
  · light_time


/-- The XOR routine implements the native read's inverse translation,
using the stored binary rank of the physical shift. -/
theorem walshMiddleInverseShift_meets
    {lim : Limits} {P : Program} {d entry powers bits : ℕ} {μ : ℕ → ℤ}
    (word : Fin bits → Bool) (shift : Fin bits → ZMod 2)
    (he : P[entry]? = some walshMiddleXorBody)
    (hPowers : ∀ i < bits, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hRegion : powers+bits ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hBound : ((2^bits : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(walshWordIndex bits word).val,
      (walshWordIndex bits (fun i => walshBitEquiv.symm (shift i))).val,powers,bits] μ
      (80*bits+20) (fun ret out =>
        ret = ((walshWordIndex bits ((walshMiddleShift shift).symm word)).val : ℤ) ∧ out = μ) := by
  have hWord : (walshMiddleShift shift).symm word =
      fun i => word i ^^ walshBitEquiv.symm (shift i) := funext (walshMiddleShift_symm_xor_digit shift word)
  simpa only [hWord] using walshMiddleXor_meets word (fun i => walshBitEquiv.symm (shift i))
    he hPowers hRegion hSpace hOne hBound

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Gate on the shifted middle address; a surviving read performs the two
inverse translations and sends the original address to the ranked sink. -/
def walshShiftedLookupBody (pXor pSink : ℕ) : Stmt :=
  .ite (M (v 7 +' (v 1 +' v 3 *' v 0)) =' k 1)
    (.call pXor [v 0,v 4,v 6,v 2] 10 ;;
      .call pXor [v 1,v 5,v 6,v 2] 11 ;;
      .call pSink [v 9,v 11 +' v 3 *' v 10,v 8] 0)
    (.set 0 (k 0))




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light APSP.PriceCertificate
open scoped Matrix

/-- An ordinal is represented directly, with the list length reserved for
a miss. This is the one-word value of a shift-routing table. -/
def walshTranslationOrdinal {T Q : Type*} (shifts : List T) (accept : Q → T → Bool) (q : Q) : ℕ :=
  shifts.findIdx (accept q)



/-- Test each shift in the shared list until one accepts, returning the
first ordinal or the count on failure. The test receives the original
middle rank, the stored shift rank, and its locator-specific context. -/
def walshFindTranslationBody (pTest : ℕ) : Stmt :=
  .set 4 (v 0) ;;
  .for 5 (v 0)
    (.ite (v 4 =' v 0)
      (.call pTest [v 2,M (v 1 +' v 5),v 3] 6 ;;
        .ite (v 6 =' k 1) (.set 4 (v 5)) .skip)
      .skip) ;;
  .set 0 (v 4)

def walshFindTranslationTime (count testTime : ℕ) : ℕ := count*(testTime+55)+30



/-- Publish ordinals in original rank order. There is one entry per
single middle coordinate, independent of the number of shift pairs. -/
def walshTranslationTableBody (pRoute : ℕ) : Stmt :=
  .for 5 (v 1)
    (.call pRoute [v 2,v 3,v 5,v 4] 6 ;;
      .store (v 0 +' v 5) (v 6)) ;;
  .set 0 (k 0)



/-- Gate a pair using two scalar ordinal loads. Its addresses are ranks
in the original single-axis tables, after inverse translation. -/
def walshTranslationPairGateBody (pSink : ℕ) : Stmt :=
  .ite (M (v 3 +' v 0) =' v 5)
    (.ite (M (v 4 +' v 1) =' v 6)
      (.call pSink [v 8,v 1 +' v 2 *' v 0,v 7] 0)
      (.set 0 (k 0)))
    (.set 0 (k 0))



/-- Shift back first, then consult the two original-address tables. This
replaces the dense pair keep table in the shifted lookup. -/
def walshRoutedShiftedLookupBody (pXor pGate : ℕ) : Stmt :=
  .call pXor [v 0,v 4,v 6,v 2] 13 ;;
  .call pXor [v 1,v 5,v 6,v 2] 14 ;;
  .call pGate [v 13,v 14,v 3,v 7,v 8,v 9,v 10,v 11,v 12] 0



/-- Stored ordinal tables are indexed by the original—not translated—rank. -/
def WalshTranslationTableLoaded {M : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (shifts : List (Fin M → ZMod 2))
    (accept : (Fin M → Bool) → (Fin M → ZMod 2) → Bool) : Prop :=
  ∀ word, mem (base+(walshWordIndex M word).val) = (walshTranslationOrdinal shifts accept word : ℤ)





/-- A single-axis decode/weight table is keyed by the binary rank of the
already shifted address. It stores a count rather than a keep bit so
different regions or thresholds can reuse the decoder separately. -/
def WalshTranslationWeightTableLoaded {M : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (B : Matrix (Fin M) (Fin M) (ZMod 2)) : Prop :=
  ∀ word, mem (base+(walshWordIndex M word).val) =
    (binaryWeight (B *ᵥ walshVectorEquiv M word) : ℤ)

/-- Form the shifted address with the verified XOR bit loop, then perform
one weight read and cutoff comparison. Its context is [M, powers,
weightTable, cap]. -/
def walshBinaryTranslationTestBody (pXor : ℕ) : Stmt :=
  .call pXor [v 0,v 1,M (v 2 +' k 1),M (v 2)] 3 ;;
  .ite (M (v 2 +' k 3) <' M (M (v 2 +' k 2) +' v 3))
    (.set 0 (k 0)) (.set 0 (k 1))





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 APSP.PriceCertificate

/-- Each middle rank stores one complete band in sorted suffix order.
The final frequency index is the contiguous digit written by the encoder. -/
noncomputable def walshPhysicalBandCell {M k : ℕ} (base : ℕ) (good : Finset (WalshBandBlock M k))
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) : ℕ :=
  base+(walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
    (selectorPhysicalSortedSuffixRank good (Q,normal,freq)).val

def WalshPhysicalBandTableLoaded {M k : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    (good : Finset (WalshBandBlock M k)) (table : WalshBandTransform ℤ M k) : Prop :=
  ∀ (Q : ↥good) normal freq middle,
    mem (walshPhysicalBandCell base good Q normal freq middle) = table Q.val normal freq middle

/-- Physical coefficient address in the supplied catalog order. -/
def walshPhysicalBandCellOf {M k : ℕ} (base : ℕ) {good : Finset (WalshBandBlock M k)}
    (order : ↥good ≃ Fin good.card)
    (Q : ↥good) (normal freq : Fin k → Bool) (middle : FoldMiddle M) : ℕ :=
  base+(walshMiddleLayout M middle).val*selectorPhysicalBandWidth good+
    (selectorPhysicalSuffixRankOf order (Q,normal,freq)).val

def WalshPhysicalBandTableLoadedOf {M k : ℕ} (mem : ℕ → ℤ) (base : ℕ)
    {good : Finset (WalshBandBlock M k)} (order : ↥good ≃ Fin good.card)
    (table : WalshBandTransform ℤ M k) : Prop :=
  ∀ (Q : ↥good) normal freq middle,
    mem (walshPhysicalBandCellOf base order Q normal freq middle) = table Q.val normal freq middle

/-- The context selects the current band, good restriction and normal
word. The caller supplies only the original middle rank and frequency. -/
def walshPhysicalBandLookupBody : Stmt :=
  .set 0 (M (M (v 0) +' (v 1 *' M (v 0 +' k 1)) +' M (v 0 +' k 2) +' v 2))

def walshPhysicalBandLookupTime : ℕ := 30





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 Filter APSP.PriceCertificate

/-- One support vector for each side, live middle block, physical band,
good private restriction, normal word and padded middle address. -/
abbrev WalshPhysicalSweepVector {M k : ℕ} (good : Finset (WalshBandBlock M k))
    (blocks bands : ℕ) :=
  Bool × Fin blocks × Fin bands × ↥good × (Fin k → Bool) × FoldMiddle M




/-- A band coefficient is zero or one before the transform. Thus the
support list can use the filtered opposite ranks, with no duplicate rank. -/
theorem OraclePackedLayout.physicalWalshBand_zero_or_one {x : OracleInst} [NeZero x.p]
    {index k : ℕ} (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ)
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (Q : WalshBandBlock layout.middleBits k) (normal a : Fin k → Bool)
    (h : FoldMiddle layout.middleBits) :
    layout.physicalWalshBand right μ good e band Q normal a h = 0 ∨
      layout.physicalWalshBand right μ good e band Q normal a h = 1 := by
  unfold OraclePackedLayout.physicalWalshBand
  split
  · unfold OraclePackedLayout.physicalBandSource
    cases right <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, fullFoldWalshRightOperand, fullFoldWalshLeftOperand]
    all_goals
      split <;> simp
    all_goals tauto
  · exact Or.inl rfl






/-- Each live outer suffix and middle vertex determines the unique required
middle residue. Padding produces no sparse support entry. -/
def OraclePackedLayout.physicalBandSupportAddress {x : OracleInst} [NeZero x.p]
    {index M k : ℕ} (layout : OraclePackedLayout x index) (right : Bool)
    (μ : ℕ → ℤ) (good : Finset (WalshBandBlock M k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good))
    (band : ℕ) (suffix : SelectorPhysicalSuffix good)
    (z : FullFoldWalshRequest.blockIndices x index) : Option (FoldMiddle layout.middleBits) :=
  (layout.physicalBandDecode (selectorPhysicalBandWidth good) band (e suffix).val).map fun a =>
    layout.middleEmbed (z, if right then
      -(oraclePackedRight x μ z a.1 : ZMod x.p) - ((layout.side*a.2.val : ℕ) : ZMod x.p)
    else (oraclePackedLeft x μ a.1 z : ZMod x.p) + (a.2.val : ZMod x.p))



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Dense vectors are stored in side, block, band, middle-rank, then
mask/normal-slice order. Frequency occupies the contiguous inner axis. -/
def walshDenseSweepRank (blocks bands middleCap slices side block band middle slice : ℕ) : ℕ :=
  (((side*blocks+block)*bands+band)*middleCap+middle)*slices+slice

def walshDenseSweepBandBase (base blocks bands middleCap slices width side block band : ℕ) : ℕ :=
  base+((side*blocks+block)*bands+band)*middleCap*slices*width

def walshDenseSweepCoordinates (blocks bands middleCap slices : ℕ) :
    (Fin 2 × Fin blocks × Fin bands × Fin middleCap × Fin slices) ≃
      Fin (2*(blocks*(bands*(middleCap*slices)))) :=
  let inner : Fin middleCap × Fin slices ≃ Fin (middleCap*slices) := finProdFinEquiv
  let middle := (Equiv.prodCongr (Equiv.refl (Fin bands)) inner).trans finProdFinEquiv
  let outer := (Equiv.prodCongr (Equiv.refl (Fin blocks)) middle).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin 2)) outer).trans finProdFinEquiv



/-- Enumerate the actual native sweep volume in its physical storage
order, including every padded middle address. -/
noncomputable def walshDenseSweepNativeCoordinates {M k : ℕ}
    (good : Finset (WalshBandBlock M k)) (blocks bands : ℕ) :
    WalshPhysicalSweepVector good blocks bands ≃
      Fin (2*(blocks*(bands*((2^M*2^M)*(good.card*2^k))))) := by
  let labels : (↥good) × (Fin k → Bool) ≃ Fin (good.card*2^k) :=
    (Equiv.prodCongr (selectorPhysicalGoodRank good) (walshWordIndex k)).trans finProdFinEquiv
  let axis : WalshPhysicalSweepVector good blocks bands ≃
      Fin 2 × Fin blocks × Fin bands × Fin (2^M*2^M) × Fin (good.card*2^k) :=
    { toFun := fun ⟨side,block,band,Q,normal,middle⟩ =>
        (finTwoEquiv.symm side,block,band,walshMiddleLayout M middle,labels (Q,normal))
      invFun := fun ⟨side,block,band,middle,label⟩ =>
        (finTwoEquiv side,block,band,(labels.symm label).1,(labels.symm label).2,(walshMiddleLayout M).symm middle)
      left_inv := by rintro ⟨side,block,band,Q,normal,middle⟩; simp
      right_inv := by rintro ⟨side,block,band,middle,label⟩; simp }
  exact axis.trans (walshDenseSweepCoordinates blocks bands (2^M*2^M) (good.card*2^k))



/-- Launch every vector at its final physical table address. The callback
receives context, the flat vector number, and the contiguous output base. -/
def walshDenseSweepBody (pJob : ℕ) : Stmt :=
  .for 4 (v 0) (.call pJob [v 3,v 4,v 1 +' (v 4 *' v 2)] 5) ;;
  .set 0 (v 0)

def walshDenseSweepTime (count tick : ℕ) : ℕ := count*(tick+40)+25

theorem walshDenseSweep_meets {lim : Limits} {P : Program}
    {d entry pJob count base width ctx fr tick : ℕ} {μ : ℕ → ℤ}
    (value : ℕ → ℕ → ℤ) (keep : ℕ → Prop)
    (he : P[entry]? = some (walshDenseSweepBody pJob))
    (hDepth : d < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hFree : fr ≤ lim.space) (hTable : base+count*width ≤ fr)
    (hWidth : 0 < width) (_hCtx : ctx ≤ fr)
    (hKeepTable : ∀ z < fr, ¬ Outside base (count*width) z → keep z)
    (hJob : ∀ i < count, ∀ mem,
      (∀ z < fr, Outside base (count*width) z → keep z → mem z = μ z) →
      Meets lim P pJob (d+1) [ctx,i,((base+i*width : ℕ) : ℤ)] mem tick (fun _ out =>
        (∀ f < width, out (base+i*width+f) = value i f) ∧
        ∀ z < fr, Outside (base+i*width) width z → keep z → out z = mem z)) :
    Meets lim P entry d [count,base,width,ctx] μ (walshDenseSweepTime count tick) (fun ret out =>
      ret = (count : ℤ) ∧
      (∀ i < count, ∀ f < width, out (base+i*width+f) = value i f) ∧
      (∀ z < fr, Outside base (count*width) z → keep z → out z = μ z)) := by
  have hCountLe : count ≤ count*width := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left count (show 1 ≤ width by omega)
  have hCount : (count : ℤ) ≤ lim.word := by omega
  let Inv (i : ℕ) (σ : State) : Prop :=
    ∃ (scratch : ℤ) (mem : ℕ → ℤ), σ = ⟨frame [count,base,width,ctx,i,scratch],mem⟩ ∧
      (∀ j < i, ∀ f < width, mem (base+j*width+f) = value j f) ∧
      (∀ z < fr, Outside base (count*width) z → keep z → mem z = μ z)
  have hLoop : Ends lim P d
      (.for 4 (v 0) (.call pJob [v 3,v 4,v 1 +' (v 4 *' v 2)] 5))
      ⟨frame [count,base,width,ctx],μ⟩ (count*(tick+40)+10) (Inv count) := by
    refine Ends.for Inv count (tick+30) ?_ ?_ ?_ ?_ hCount ?_
    · refine ⟨0,μ,?_,by simp,fun _ _ _ _ => rfl⟩
      simp only [update_frame_setLocal,setLocal]
      exact congrArg (fun loc => State.mk loc μ) (frame_append_zeros [↑count,↑base,↑width,↑ctx,0] 1).symm
    · intro i σ hi _ hInv
      obtain ⟨scratch,mem,rfl,hDone,hFrame⟩ := hInv
      have hMul := Nat.mul_le_mul_right width hi.le
      have hWidthLe : width ≤ count*width := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right width (show 1 ≤ count by omega)
      have hiW : (i : ℤ) ≤ lim.word := by omega
      have hMulW : ((i*width : ℕ) : ℤ) ≤ lim.word := by omega
      have hAddrW : ((base+i*width : ℕ) : ℤ) ≤ lim.word := by omega
      have hCall := hJob i hi mem hFrame
      light_call hCall using Nat.cast_add,Nat.cast_mul with ret out hPost
      obtain ⟨hOutput,hKeep⟩ := hPost
      refine ⟨rfl,ret,out,?_,?_,?_⟩
      · simp [update_frame_setLocal,setLocal,Nat.cast_add]
      · intro j hj f hf
        by_cases hEq : j=i
        · subst j
          exact hOutput f hf
        · have hPrev := Nat.mul_le_mul_right width (show j+1 ≤ i by omega)
          have hCap := Nat.mul_le_mul_right width (show j+1 ≤ count by omega)
          rw [Nat.add_mul,Nat.one_mul] at hPrev hCap
          have hIn : ¬ Outside base (count*width) (base+j*width+f) := by unfold Outside; omega
          have hAddress : base+j*width+f < fr := by omega
          rw [hKeep _ hAddress (by unfold Outside; omega) (hKeepTable _ hAddress hIn)]
          exact hDone j (by omega) f hf
      · intro z hz ho hk
        rw [hKeep z hz (by
          unfold Outside at *
          have hSpan := Nat.mul_le_mul_right width (show i+1 ≤ count by omega)
          rw [Nat.add_mul,Nat.one_mul] at hSpan
          omega) hk]
        exact hFrame z hz ho hk
    · exact fun _ _ h => h
    · rintro i _ _ _ ⟨scratch,mem,rfl,_,_⟩
      light_side
    · simp only [Expr.cost]
      have h := Nat.mul_le_mul_left count (show 1+(tick+30)+7 ≤ tick+40 by omega)
      omega
  apply Meets.of_body he
  unfold walshDenseSweepBody walshDenseSweepTime
  refine Ends.pieceThen hLoop ?_ (by light_time)
  rintro _ ⟨scratch,mem,rfl,hResult,hFrame⟩
  exact Ends.setTo (count : ℤ) ⟨rfl,hResult,hFrame⟩ (by light_side) (by light_time)

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Multiply the supplied Walsh scale by the redistribution factorial.
The accumulator starts at the scale, so its final word bounds every step. -/
def walshFactorialScaleBody : Stmt :=
  .for 2 (v 0) (.set 1 (v 1 *' (v 2 +' k 1))) ;;
  .set 0 (v 1)

def walshFactorialScaleTime (H : ℕ) : ℕ := 15*H+15


/-- Compute the redistribution factorial times the Walsh scale and use
that exact divisor in the existing normalizer. -/
def walshPrepareRedistributedCountsBody (pFactorial pPrepare : ℕ) : Stmt :=
  .call pFactorial [v 7,v 4] 8 ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 8,v 5,v 6] 0

def walshPrepareRedistributedCountsTime (len s H : ℕ) : ℕ :=
  walshFactorialScaleTime H + prepareFoldedNormalizeTime len s + 24


/-- Scale the low accumulator in place and divide the combined low and
redistributed high numerator by the common exact denominator. -/
def walshNormalizeRedistributedBody (pFactorial pLow pPrepare : ℕ) : Stmt :=
  .call pFactorial [v 7,k 1] 8 ;;
  .call pLow [v 1,v 3,v 8] 9 ;;
  .set 8 (v 4 *' v 8) ;;
  .call pPrepare [v 0,v 1,v 2,v 3,v 8,v 5,v 6] 0

def walshNormalizeRedistributedTime (len s H : ℕ) : ℕ :=
  walshFactorialScaleTime H + walshScaleLowTime len + prepareFoldedNormalizeTime len s + 44



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Test one padded pretransform entry in a physical band. Left rows
use scale 1 for the digit shift; right rows use the negative side.
The native cache stores BC and negated AC residues respectively. -/
def walshBandIndicatorBody (pDiv pMod : ℕ) : Stmt :=
  .ite (v 0 <' v 2 *' v 1)
    (.call pDiv [v 0,v 1,v 8,v 9,v 10,v 11] 12 ;;
      .call pMod [M (v 5 +' v 2 *' v 12 +' v 3) +' v 7 *' M (v 11),v 6,v 8] 13 ;;
      .ite (v 13 =' v 4) (.set 0 (k 1)) (.set 0 (k 0)))
    (.set 0 (k 0))

def walshBandIndicatorTime (rank side bits limit : ℕ) : ℕ :=
  selectorNatDivmodTime rank side bits + (43*(Nat.log 2 (limit+1)+1)+34)+80



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Decode one packed middle coordinate. Writes [live, vertex, residue].
A padded middle produces the sentinel vertex n and does no division. -/
def walshBandMiddlePrepareBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 <' v 2 *' v 3)
    (.call pDiv [v 0,v 2,v 5,v 6,v 7,v 8 +' k 2] 9 ;;
      .store (v 8) (k 1) ;;
      .store (v 8 +' k 1) (v 1 +' v 9) ;;
      .set 0 (k 0))
    (.store (v 8) (k 0) ;;
      .store (v 8 +' k 1) (v 4) ;;
      .store (v 8 +' k 2) (k 0) ;;
      .set 0 (k 0))

def walshBandMiddlePrepareTime (rank p bits : ℕ) : ℕ :=
  selectorNatDivmodTime rank p bits+70


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2 ThreeSumApsp

/-- Replace the caller-supplied middle coordinates in the dense encoder ABI.
The final arguments carry the middle rank, live block span, and descriptor
scratch. Padding writes the whole local vector as zero without transforming. -/
def walshDenseBandRankedBody (pPrepare pDense : ℕ) : Stmt :=
  .call pPrepare [v 14,v 15,v 4,v 16,v 2,v 6,v 7,v 8,v 17] 18 ;;
  .ite (M (v 17) =' k 1)
    (.call pDense [v 0,v 1,v 2,M (v 17 +' k 1),M (v 17 +' k 2),v 3,v 4,v 5,v 6,v 7,v 8,
      v 9,v 10,v 11,v 12,v 13] 0)
    (.for 19 (v 11) (.store (v 10 +' v 19) (k 0)) ;;
      .set 0 (v 11))

def walshDenseBandRankedTime (rank p bits count denseTime : ℕ) : ℕ :=
  walshBandMiddlePrepareTime rank p bits+denseTime+25*count+120


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

def walshDenseBandIndicatorBudget (divBits V : ℕ) : ℕ :=
  2*(43*(Nat.log 2 (V+1)+1)+34)+exactQuotientTime divBits+115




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

open Filter APSP.PriceCertificate

/-- The integer band uses a ceiling for the site count and a floor for
the retained private count. These choices preserve the directional
inequalities required by the gain certificate. -/
theorem selectorDescendantRoundedBand_bounds {M : ℕ} (hm : 1 ≤ M)
    {c v : ℝ} (hc : 5 ≤ c) (hv : 0 ≤ v) (hvHalf : v ≤ 1/2) :
    let L := ⌈c*(M : ℝ)⌉₊
    let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
    M ≤ L ∧ (L : ℝ) ≤ c*M+1 ∧ p ≤ 2*M ∧ 5*p ≤ 2*L+1 ∧
      PriceTreeReplay.realPrimeGain c v ≤
        PriceTreeReplay.realPrimeGain ((L : ℝ)/M) (1-(p : ℝ)/(2*M)) := by
  intro L p
  have hmR : (1 : ℝ) ≤ M := by exact_mod_cast hm
  have hmPos : (0 : ℝ) < M := by linarith
  have hL1 : c*(M : ℝ) ≤ L := Nat.le_ceil _
  have hL2 : (L : ℝ) ≤ c*M+1 := (Nat.ceil_lt_add_one (show 0 ≤ c*(M : ℝ) by
    exact mul_nonneg (by linarith) hmPos.le)).le
  have hCap0 : 0 ≤ (1-v)*(2*(M : ℝ)) := by
    apply mul_nonneg (by linarith) (by positivity)
  have hp1 : (p : ℝ) ≤ (1-v)*(2*(M : ℝ)) := Nat.floor_le hCap0
  have hp2 : 1 ≤ p := by
    have hmCap : (M : ℝ) ≤ (1-v)*(2*(M : ℝ)) := by
      have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2*(1-v) by linarith) hmPos.le
      linarith only [h]
    exact Nat.le_floor (by simpa only [Nat.cast_one] using hmR.trans hmCap)
  have hp3 : p ≤ 2*M := by
    have h : (p : ℝ) ≤ 2*M := hp1.trans
      (by simpa only [one_mul] using
        (mul_le_mul_of_nonneg_right (show 1-v ≤ 1 by linarith) (show 0 ≤ (2 : ℝ)*M by positivity)))
    exact_mod_cast h
  have hLM : 5*M ≤ L := by
    have h : 5*(M : ℝ) ≤ L := (mul_le_mul_of_nonneg_right hc hmPos.le).trans hL1
    exact_mod_cast h
  have hcc : c ≤ (L : ℝ)/M := (le_div_iff₀ hmPos).mpr hL1
  have hvc : (p : ℝ)/(2*M) ≤ 1-v := (div_le_iff₀ (by positivity)).mpr hp1
  have hvv : v ≤ 1-(p : ℝ)/(2*M) := by linarith
  have hv' : 1-(p : ℝ)/(2*M) < 1 := by
    have hpPos : (0 : ℝ) < p := by exact_mod_cast hp2
    have h := div_pos hpPos (show 0 < 2*(M : ℝ) by positivity)
    linarith
  exact ⟨by omega,hL2,hp3,by omega,realPrimeGain_le_of_shape_and_fraction hc hcc hv hvv hv'⟩

/-- On the rounded saved band the finite descendant inventory has
the certified prime gain, up to arbitrarily small positive slack. -/
theorem selectorWitnessRoundedDescendants_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℕ in atTop,
      let c : ℝ := 10107/1000
      let v : ℝ := 8024845640000000/10^17
      let L := ⌈c*(M : ℝ)⌉₊
      let p := ⌊(1-v)*(2*(M : ℝ))⌋₊
      let S := ∑ code, alignedMaskBlockSize
        (fun _ : Unit => (Finset.univ : Finset (Fin (2*L)))) (fun _ => p) code
      let B := (selectorPrivateBandWidth L M : ℝ)
      (S : ℝ) ≤ C*B^2*((4 : ℝ)^M)^(δ-PriceTreeReplay.realPrimeGain c v) := by
  let c : ℝ := 10107/1000
  let v : ℝ := 8024845640000000/10^17
  obtain ⟨C,hC,hCount⟩ := selectorDescendantInventory_eventual_le c δ
    (PriceTreeReplay.realPrimeGain c v) (by norm_num [c]) hδ
  refine ⟨C,hC,?_⟩
  filter_upwards [hCount,eventually_ge_atTop (1 : ℕ)] with M hCount hm
  obtain ⟨hML,hL,hp,hCap,hGain⟩ := selectorDescendantRoundedBand_bounds hm
    (c := c) (v := v) (by norm_num [c]) (by norm_num [v]) (by norm_num [v])
  exact hCount _ _ hML hL hp hCap hGain

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light ThreeSumApsp













/-- The packing and paired-radix copy for both operands can be absorbed into
the tensor rank charge. The two volumes are the actual powered tensor shapes. -/
theorem selectorTensorOperands_volumeFuel_le {i k j rank : ℕ}
    (depth : ℕ) (hik : i*k ≤ rank) (hkj : k*j ≤ rank) :
    565*(i^depth*k^depth)+565*(k^depth*j^depth) ≤ 1130*rank^depth := by
  have hLeft : i^depth*k^depth ≤ rank^depth := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hik depth
  have hRight : k^depth*j^depth ≤ rank^depth := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left hkj depth
  omega



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light.Filter2 Filter

/-- Each routed row contains a fixed number of coefficient lookup slots.
The group remains part of the record so a request routed to two groups
contributes two rows, while coefficient partitioning decides its owner. -/
def selectorRoutedLookupRecords {G Q : Type*} (active : Finset G) (rows : G → Finset Q)
    (slots : ℕ) : Finset ((Σ _ : G, Q) × Fin slots) :=
  (active.sigma rows) ×ˢ Finset.univ





end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter



/-- Fuel to materialize compact incidence descriptors and route them,
including the one shared inverse preparation. -/
def selectorHighIncidenceRoutingFuel (a b depth occurrences groups levelsC levelsL levelsR : ℕ) : ℕ :=
  selectorHighIncidencePackTime occurrences+(selectorPackedGroupRanksTime occurrences levelsC+
    selectorPreparedPackedRankRouteTime a b depth occurrences groups levelsL levelsR+60)+80

theorem selectorHighIncidenceRoutingFuel_eq (a b depth occurrences groups levelsC levelsL levelsR : ℕ) :
    selectorHighIncidenceRoutingFuel a b depth occurrences groups levelsC levelsL levelsR =
      selectorSharedTensorInverseTime a b depth +
        (70*(levelsC+levelsL+levelsR)+661)*occurrences+208*groups+492 := by
  unfold selectorHighIncidenceRoutingFuel selectorHighIncidencePackTime
    selectorPreparedPackedRankRouteTime selectorPackedRankRouteTime selectorPackedGroupRanksTime countSortTime
  ring




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Filter APSP.PriceCertificate

/-- The exact fuel in the sparse-tag router specification, including
stable sorting, CSR expansion and occupied tensor ranks. -/
def selectorHighSparseTagRoutingFuel
    (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) : ℕ :=
  selectorSparseTagSortTime occurrences rows tags+
    ((60*occurrences+150*rows+10)+selectorHighIncidenceRoutingFuel
      a b depth occurrences groups levelsC levelsL levelsR+90)+100

theorem selectorHighSparseTagRoutingFuel_eq
    (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) :
    selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR =
      selectorSharedTensorInverseTime a b depth +
      (70*(levelsC+levelsL+levelsR)+915)*occurrences+
      208*rows+58*tags+208*groups+1009 := by
  unfold selectorHighSparseTagRoutingFuel selectorSparseTagSortTime selectorSparseTagGatherTime countSortTime
  rw [selectorHighIncidenceRoutingFuel_eq]
  ring

/-- Empty rows and catalog keys have their own linear charges. The
coefficient multiplying incidences is only logarithmic in the radix width. -/
theorem selectorHighSparseTagRoutingFuel_le
    {n a b depth occurrences rows tags groups levelsC levelsL levelsR degree : ℕ}
    (hlevels : levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1)) :
    selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR ≤
      selectorSharedTensorInverseTime a b depth +
      (70*degree+915)*occurrences*(Nat.log 2 n+1)+208*rows+58*tags+208*groups+1009 := by
  let L := Nat.log 2 n+1
  have hOne : 1 ≤ L := by unfold L; omega
  have hb : 915 ≤ 915*L := by simpa using Nat.mul_le_mul_left 915 hOne
  have hc : 70*(levelsC+levelsL+levelsR)+915 ≤ (70*degree+915)*L := by
    rw [Nat.add_mul, Nat.mul_assoc]
    change levelsC+levelsL+levelsR ≤ degree*L at hlevels
    omega
  rw [selectorHighSparseTagRoutingFuel_eq]
  have heq : (70*degree+915)*occurrences*L = (70*degree+915)*L*occurrences := by ac_rfl
  change _ ≤ selectorSharedTensorInverseTime a b depth +
    (70*degree+915)*occurrences*L+208*rows+58*tags+208*groups+1009
  rw [heq]
  gcongr

/-- The sorter's input domain can include empty rows. This bound absorbs
the radix-search logarithm only on the incidence term and exposes separately
the three charged domain lengths and the shared inverse setup. -/
theorem selectorHighSparseTagRoutingFuel_rate_le (degree : ℕ) (C δ : ℝ)
    (hC : 0 ≤ C) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ) (rate : ℝ),
      levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1) →
      (occurrences : ℝ) ≤ C*(n : ℝ)^rate →
      (selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR : ℝ) ≤
        (selectorSharedTensorInverseTime a b depth : ℝ)+208*rows+58*tags+208*groups+1009+
          ((70*(degree : ℝ)+915)*C*(2/Real.log 2))*(n : ℝ)^(rate+δ) := by
  have hlog := (isLittleO_log_rpow_rpow_atTop 1 hδ).eventuallyLE
  have hlogNat := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hlog
  filter_upwards [hlogNat,eventually_ge_atTop (2 : ℕ)] with n hnlog hn
  intro a b depth occurrences rows tags groups levelsC levelsL levelsR rate hlevels hcount
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : Real.log n ≤ (n : ℝ)^δ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hpos.le _)] using hnlog)
  have hlogLevel := equalityStageBudget_log_le (degree := 1) hn (show n ≤ n^1 by simp)
  have hL : (Nat.log 2 n+1 : ℝ) ≤ 2/Real.log 2*Real.log n := by norm_num at hlogLevel ⊢; exact hlogLevel
  have hl : (Nat.log 2 n+1 : ℝ) ≤ (2/Real.log 2)*(n : ℝ)^δ :=
    hL.trans (mul_le_mul_of_nonneg_left hsmall (by positivity))
  have hb := selectorHighSparseTagRoutingFuel_le hlevels
    (a := a) (b := b) (depth := depth) (occurrences := occurrences)
    (rows := rows) (tags := tags) (groups := groups)
  calc
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+
        (70*(degree : ℝ)+915)*occurrences*(Nat.log 2 n+1)+208*rows+58*tags+208*groups+1009 := by
      exact_mod_cast hb
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+
        (70*(degree : ℝ)+915)*(C*(n : ℝ)^rate)*((2/Real.log 2)*(n : ℝ)^δ)+208*rows+58*tags+208*groups+1009 := by
      gcongr
    _ = _ := by rw [Real.rpow_add hpos]; ring

noncomputable def savedHighSparseIncidenceExponent (phase localRate : ℝ) : ℝ :=
  3-fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+phase)*localRate

noncomputable def savedHighSparseReadBudget : ℝ :=
  ((PriceTreeReplay.replayBudgets (4460277599590000/10^17) (10107/1000)
    (8024845640000000/10^17) (299135195/10^8) savedBudgetDecrease)[1]?.getD 0 : ℚ)

noncomputable def savedHighSparsePerTrialReadExponent (phase : ℝ) : ℝ :=
  3-(savedFullFoldPhaseSavings phase).get ⟨5, by simp [savedFullFoldPhaseSavings]⟩-
    fullFoldWitnessBlockExponent/fullFoldWitnessPrimeRounds

/-- Spend the saved read phase's numerical allowances on the sparse routing
logarithm. The incidence exponent is the uncharged reads budget. -/
theorem savedHighSparseIncidenceExponent_le_read (phase rate δ : ℝ)
    (hphase : 0 ≤ phase) (hRate : rate ≤ savedHighSparseReadBudget)
    (hδ : δ ≤ 1/10^13) :
    savedHighSparseIncidenceExponent phase rate+δ ≤ savedHighSparsePerTrialReadExponent phase := by
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hmul := mul_le_mul_of_nonneg_left hRate (add_nonneg hb hphase)
  have hdelay : 0 ≤ (fullFoldWitnessBlockExponent+phase)*(1/10^10 : ℝ) := by positivity
  simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
    savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
  norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at hmul hdelay ⊢
  nlinarith only [hmul, hdelay, hδ]

theorem savedHighSparseReadBudget_nonneg : 0 ≤ savedHighSparseReadBudget := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]

theorem savedHighSparseRowsExponent_le_read (phase : ℝ) (hphase : 0 ≤ phase) :
    3-fullFoldWitnessBlockExponent ≤ savedHighSparsePerTrialReadExponent phase := by
  have h := savedHighSparseIncidenceExponent_le_read phase 0 0 hphase
    savedHighSparseReadBudget_nonneg (by norm_num)
  simpa [savedHighSparseIncidenceExponent] using h


/-- The exact sparse router fits the saved per-trial read charge when its
certified incidence cap is available at the uncharged replay budget. Rows
are charged against the complete block-major inventory, even if they are
empty in the compact incidence schedule. The inverse remains shared setup. -/
theorem selectorHighSparseTagRoutingFuel_saved (degree : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (a b depth occurrences rows tags groups levelsC levelsL levelsR : ℕ)
      (phase localRate : ℝ),
      0 ≤ phase → localRate ≤ savedHighSparseReadBudget →
      rows ≤ walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n →
      tags ≤ occurrences → groups ≤ occurrences →
      levelsC+levelsL+levelsR ≤ degree*(Nat.log 2 n+1) →
      (occurrences : ℝ) ≤ C*(n : ℝ)^(savedHighSparseIncidenceExponent phase localRate) →
      (selectorHighSparseTagRoutingFuel a b depth occurrences rows tags groups levelsC levelsL levelsR : ℝ) ≤
        (selectorSharedTensorInverseTime a b depth : ℝ)+
          (1425+266*C+(70*(degree : ℝ)+915)*C*(2/Real.log 2))*
            (n : ℝ)^(savedHighSparsePerTrialReadExponent phase) := by
  let δ : ℝ := 1/10^13
  let D : ℝ := (70*(degree : ℝ)+915)*C*(2/Real.log 2)
  have hD : 0 ≤ D := by unfold D; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [selectorHighSparseTagRoutingFuel_rate_le degree C δ hC hδ,
    eventually_ge_atTop (2 : ℕ)] with n hroute hn
  intro a b depth occurrences rows tags groups levelsC levelsL levelsR phase localRate
    hphase hRate hrows htags hgroups hlevels hcount
  let exponent := savedHighSparsePerTrialReadExponent phase
  let incidenceExponent := savedHighSparseIncidenceExponent phase localRate
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hread : incidenceExponent+δ ≤ exponent :=
    savedHighSparseIncidenceExponent_le_read phase localRate δ hphase hRate (by unfold δ; rfl)
  have hbase : 3-fullFoldWitnessBlockExponent ≤ exponent :=
    savedHighSparseRowsExponent_le_read phase hphase
  have hconstant : (1 : ℝ) ≤ (n : ℝ)^exponent := by
    apply Real.one_le_rpow hnR
    refine le_trans ?_ hbase
    norm_num [fullFoldWitnessBlockExponent]
  have hrowsR : (rows : ℝ) ≤ 2*(n : ℝ)^exponent := calc
    _ ≤ ((walshNativeBlockCount n (fullFoldWitnessBlock n)*n*n : ℕ) : ℝ) := by exact_mod_cast hrows
    _ ≤ 2*(n : ℝ)^(3-fullFoldWitnessBlockExponent) := selectorWitnessBlockMajorRequests_le hn1
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hbase) (by norm_num)
  have ho : (occurrences : ℝ) ≤ C*(n : ℝ)^exponent :=
    hcount.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hnR (by linarith only [hread,hδ])) hC)
  have htR : (tags : ℝ) ≤ C*(n : ℝ)^exponent := (by exact_mod_cast htags : (tags : ℝ) ≤ occurrences).trans ho
  have hgR : (groups : ℝ) ≤ C*(n : ℝ)^exponent := (by exact_mod_cast hgroups : (groups : ℝ) ≤ occurrences).trans ho
  have hiR : D*(n : ℝ)^(incidenceExponent+δ) ≤ D*(n : ℝ)^exponent :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR hread) hD
  calc
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+208*rows+58*tags+208*groups+1009+
        D*(n : ℝ)^(incidenceExponent+δ) :=
      hroute a b depth occurrences rows tags groups levelsC levelsL levelsR _ hlevels hcount
    _ ≤ (selectorSharedTensorInverseTime a b depth : ℝ)+208*(2*(n : ℝ)^exponent)+
        58*(C*(n : ℝ)^exponent)+208*(C*(n : ℝ)^exponent)+1009*(n : ℝ)^exponent+
        D*(n : ℝ)^exponent := by
      have hK := mul_le_mul_of_nonneg_left hconstant (by norm_num : (0 : ℝ) ≤ 1009)
      linarith only [mul_le_mul_of_nonneg_left hrowsR (by norm_num : (0 : ℝ) ≤ 208),
        mul_le_mul_of_nonneg_left htR (by norm_num : (0 : ℝ) ≤ 58),
        mul_le_mul_of_nonneg_left hgR (by norm_num : (0 : ℝ) ≤ 208),hK,hiR]
    _ = _ := by unfold D; ring

theorem savedHighSparseReadBudget_le_one : savedHighSparseReadBudget ≤ 1 := by
  norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open APSP.PriceCertificate Light.Filter2

theorem selectorPhysicalBandWidth_le_entropy {M k : ℕ} (good : Finset (WalshBandBlock M k)) :
    (selectorPhysicalBandWidth good : ℝ) ≤ Real.exp (selectorPrivateBandEntropy (M+k) M) := by
  have hcount : good.card ≤ (M+k).choose M := by
    simpa only [WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin] using Finset.card_le_univ good
  have hChoose : (0 : ℝ) < ((M+k).choose M : ℕ) :=
    by exact_mod_cast Nat.choose_pos (by omega : M ≤ M+k)
  have hLog := (log_choose_entropy_bounds (M+k) M (by omega)).2
  have hDensity : (((M+k).choose M : ℕ) : ℝ) ≤ Real.exp (selectionEntropy (M+k) M) := by
    rw [← Real.exp_log hChoose]
    exact Real.exp_le_exp.mpr hLog
  calc
    _ ≤ (((M+k).choose M : ℕ) : ℝ)*(4 : ℝ)^k := by
      unfold selectorPhysicalBandWidth
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (by positivity)
    _ ≤ Real.exp (selectionEntropy (M+k) M)*(4 : ℝ)^k :=
      mul_le_mul_of_nonneg_right hDensity (by positivity)
    _ = _ := by
      unfold selectorPrivateBandEntropy
      rw [Nat.add_sub_cancel_left,Real.exp_add,mul_comm ((k : ℕ) : ℝ) (Real.log 4),
        ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),Real.rpow_natCast]

theorem selectorPhysicalBand_entropy_grid {g : ℕ} (hg : 0 < g) :
    selectorPrivateBandEntropy (1000*g+9107*g) (1000*g) =
      ((1000*g : ℕ) : ℝ)*Real.log 4*savedFullFoldBandRate := by
  let M : ℝ := ((1000*g : ℕ) : ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  have hL : ((1000*g+9107*g : ℕ) : ℝ) = (10107/1000 : ℝ)*M := by
    dsimp [M]
    push_cast
    ring
  have hK : ((9107*g : ℕ) : ℝ) = (9107/1000 : ℝ)*M := by
    dsimp [M]
    push_cast
    ring
  have hLog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
  unfold selectorPrivateBandEntropy selectionEntropy savedFullFoldBandRate
  rw [Nat.add_sub_cancel_left,hL,hK,Real.log_mul (by norm_num) hM.ne',
    Real.log_mul (by norm_num) hM.ne',hLog]
  change _ = M*(2*Real.log 2)*_
  change (10107/1000 : ℝ)*M*(Real.log (10107/1000)+Real.log M) -
    M*Real.log M -
    (9107/1000 : ℝ)*M*(Real.log (9107/1000)+Real.log M) +
    (9107/1000 : ℝ)*M*(2*Real.log 2) = _
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  <;> ring


/-- Rounding the packed middle dimension to the common integral grid
preserves the live middle address capacity and loses only a fixed
factor in the padded tensor dimension. -/
def OraclePackedLayout.physicalGrid {x : OracleInst} {index : ℕ} (layout : OraclePackedLayout x index) :
    OraclePackedLayout x index where
  side := layout.side
  middleBits := 1000*selectorPhysicalBandCount layout.middleBits 1000
  outerBits := layout.outerBits
  sidePos := layout.sidePos
  squareFits := layout.squareFits
  middleFits := by
    have hp := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).1
    rw [Nat.mul_comm] at hp
    have hs := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) hp
    exact layout.middleFits.trans (Nat.mul_le_mul hs hs)
  outerFits := layout.outerFits

theorem OraclePackedLayout.physicalGrid_middleVolume {x : OracleInst} {index : ℕ}
    (layout : OraclePackedLayout x index) :
    4^layout.physicalGrid.middleBits ≤ 4^999*4^layout.middleBits := by
  have h := (selectorPhysicalBandCount_pad (N := layout.middleBits) (by decide : 0 < 1000)).2
  rw [Nat.mul_comm] at h
  have hBits : layout.physicalGrid.middleBits ≤ 999+layout.middleBits := by
    change 1000*selectorPhysicalBandCount layout.middleBits 1000 ≤ 999+layout.middleBits
    omega
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hBits







private theorem selectorPrivateBandWidth_mono {M k M' k' : ℕ} (hM : M ≤ M') (hk : k ≤ k') :
    selectorPrivateBandWidth (M+k) M ≤ selectorPrivateBandWidth (M'+k') M' := by
  unfold selectorPrivateBandWidth
  simp only [Nat.add_sub_cancel_left]
  have hChoose : (M+k).choose M ≤ (M'+k').choose M' := by
    calc
      _ ≤ (M+k').choose M := Nat.choose_le_choose M (by omega)
      _ = (M+k').choose k' := by
        simpa only [Nat.add_sub_cancel_left] using (Nat.choose_symm (by omega : M ≤ M+k')).symm
      _ ≤ (M'+k').choose k' := Nat.choose_le_choose k' (by omega)
      _ = _ := by
        simpa only [Nat.add_sub_cancel_left] using Nat.choose_symm (by omega : M' ≤ M'+k')
  exact Nat.mul_le_mul hChoose (Nat.pow_le_pow_right (by decide) hk)

/-- Compare the rounded ordinary-band width at the actual middle bits
with the upward rational grid, without changing any runtime dimension. -/
theorem selectorPhysicalBandWidth_rounded_le_saved {M : ℕ} (hM : 0 < M)
    (good : Finset (WalshBandBlock M (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M))) :
    let g := selectorPhysicalBandCount M 1000
    (selectorPhysicalBandWidth good : ℝ) ≤ ((4 : ℝ)^(1000*g))^savedFullFoldBandRate := by
  intro g
  let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
  have hM' : M ≤ 1000*g := by
    simpa only [Nat.mul_comm] using (selectorPhysicalBandCount_pad (N := M) (by decide : 0 < 1000)).1
  have hg : 0 < g := by omega
  have hK : L-M ≤ 9107*g := by
    have hL : L ≤ M+9107*g := by
      apply Nat.ceil_le.mpr
      have hr : (M : ℝ) ≤ 1000*(g : ℝ) := by exact_mod_cast hM'
      push_cast
      linarith only [mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 9107/1000)]
    omega
  let full : Finset (WalshBandBlock (1000*g) (9107*g)) := Finset.univ
  have hCard : good.card ≤ (M+(L-M)).choose M := by
    simpa only [WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin,L] using Finset.card_le_univ good
  have hFull : selectorPhysicalBandWidth full = selectorPrivateBandWidth (1000*g+9107*g) (1000*g) := by
    simp only [full,selectorPhysicalBandWidth,selectorPrivateBandWidth,Nat.add_sub_cancel_left,
      Finset.card_univ,WalshBandBlock,Fintype.card_finset_len,Fintype.card_fin]
  have hWidth : selectorPhysicalBandWidth good ≤ selectorPhysicalBandWidth full := by
    rw [hFull]
    have hr := selectorPrivateBandWidth_mono hM' hK
    rw [show selectorPrivateBandWidth (M+(L-M)) M = (M+(L-M)).choose M*4^(L-M) by
      simp [selectorPrivateBandWidth]] at hr
    exact (Nat.mul_le_mul_right (4^(L-M)) hCard).trans hr
  have hGrid := selectorPhysicalBandWidth_le_entropy full
  rw [selectorPhysicalBand_entropy_grid hg, ← Real.log_pow,
    ← Real.rpow_def_of_pos (show 0 < (4 : ℝ)^(1000*g) by positivity)] at hGrid
  exact (by exact_mod_cast hWidth : (selectorPhysicalBandWidth good : ℝ) ≤ selectorPhysicalBandWidth full).trans hGrid

/-- The exact rounded aspect fits using only the upper prime-phase
bound. Factor out the square root of the actual modulus before using
the phase exponent on the remaining positive power. -/
theorem selectorPhysicalBands_witnessFit_rounded {x : OracleInst} {index : ℕ}
    (hp : 0 < x.p) (hp' : 1 < x.p) (hn : 1 ≤ x.n) (hs : x.s = fullFoldWitnessBlock x.n)
    (phase A : ℝ) (hx : 0 ≤ phase) (hxb : phase ≤ fullFoldWitnessBlockExponent)
    (hA : 1 ≤ A) (hUpper : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hReserve : (2*(4 : ℝ)^1000*A)^savedFullFoldBandRate ≤ (x.n : ℝ)^(1/10^12 : ℝ)) :
    let layout := oracleUnitPackedLayout x index hp
    let M := layout.middleBits
    let L := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊
    ∀ good : Finset (WalshBandBlock M (L-M)), selectorPhysicalBandWidth good ≤ x.n*layout.side := by
  intro layout M L good
  let b := fullFoldWitnessBlockExponent
  let n := (x.n : ℝ)
  let T := savedFullFoldBandRate
  let C := 2*(4 : ℝ)^1000
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn0 : 0 < n := by linarith
  have hT : 1/2 ≤ T := by
    unfold T savedFullFoldBandRate
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 9107/1000)
      (by norm_num : (9107 : ℝ)/1000 ≤ 10107/1000)
    have hlog0 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 9107/1000)
    have ht : 0 ≤ (10107/1000 : ℝ)*Real.log (10107/1000) -
        (9107/1000 : ℝ)*Real.log (9107/1000) := by
      linarith only [mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 10107/1000),hlog0]
    have hDiv := div_nonneg ht (by positivity : (0 : ℝ) ≤ 2*Real.log 2)
    linarith only [hDiv]
  have hs0 : 0 < x.s := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.2.1
  have hsUpper : (x.s : ℝ) ≤ 2*n^b := by rw [hs]; exact (fullFoldWitnessBlock_bounds hn).2.1
  have hM : 0 < M := by
    change 0 < Nat.clog 4 (x.s*x.p)
    apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 4)).mpr
    simpa using hp'.trans_le (by simpa using Nat.mul_le_mul_right x.p hs0)
  have hRaw : (4 : ℝ)^M ≤ 4*(x.s : ℝ)*x.p := by
    have h := (oracleUnitPackedLayout_volume (index := index) (by omega : 0 < x.n) hs0 hp).2
    change 2^M*2^M < 4*x.s*x.p at h
    rw [← mul_pow] at h
    exact_mod_cast h.le
  have hGrid : (4 : ℝ)^layout.physicalGrid.middleBits ≤ (4 : ℝ)^999*(4 : ℝ)^M := by
    exact_mod_cast layout.physicalGrid_middleVolume
  have hDim : (4 : ℝ)^layout.physicalGrid.middleBits ≤ C*n^b*x.p := by
    calc
      _ ≤ (4 : ℝ)^999*(4*(x.s : ℝ)*x.p) :=
        hGrid.trans (mul_le_mul_of_nonneg_left hRaw (by positivity))
      _ ≤ (4 : ℝ)^999*(4*(2*n^b)*x.p) := by gcongr
      _ = _ := by
        dsimp only [C]
        rw [show (4 : ℝ)^1000 = 4^999*4 from pow_succ _ _]
        ring
  have hSquare : (x.p : ℝ) ≤ (layout.side : ℝ)^2 := by
    exact_mod_cast (show x.p ≤ layout.side^2 by simpa only [pow_two] using layout.squareFits)
  have hSide : (x.p : ℝ)^(1/2 : ℝ) ≤ layout.side := by
    have h := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ x.p) hSquare
      (by norm_num : (0 : ℝ) ≤ 1/2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ layout.side)] at h
    simpa only [Nat.cast_ofNat,show (2 : ℝ)*(1/2) = 1 by norm_num,Real.rpow_one] using h
  have hPowA : C^T*A^(T-1/2) ≤ n^(1/10^12 : ℝ) := by
    calc
      _ ≤ C^T*A^T := by gcongr <;> linarith
      _ = (C*A)^T := (Real.mul_rpow (by positivity) (by positivity)).symm
      _ ≤ _ := hReserve
  have hSlack := (saved_replay_band_encoder_phases phase hx
    (by norm_num [fullFoldWitnessBlockExponent] at hxb ⊢; exact hxb)).1
  have hExponent : (1/10^12 : ℝ)+b*T+phase*(T-1/2) ≤ 1 := by
    have hr : (1/10^12 : ℝ) < 1+phase/2-(b+phase)*T := by
      norm_num [b,T,fullFoldWitnessBlockExponent] at hSlack ⊢
      exact hSlack
    nlinarith only [hr]
  have hBand : (selectorPhysicalBandWidth good : ℝ) ≤ n*(layout.side : ℝ) := by
    calc
      _ ≤ ((4 : ℝ)^layout.physicalGrid.middleBits)^T := selectorPhysicalBandWidth_rounded_le_saved hM good
      _ ≤ (C*n^b*x.p)^T := Real.rpow_le_rpow (by positivity) hDim (by linarith)
      _ = C^T*n^(b*T)*((x.p : ℝ)^(T-1/2)*(x.p : ℝ)^(1/2 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hn0.le,← Real.rpow_add (by exact_mod_cast hp : (0 : ℝ) < x.p)]
        ring_nf
      _ ≤ C^T*n^(b*T)*((A*n^phase)^(T-1/2)*(layout.side : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (Real.rpow_le_rpow (by positivity) hUpper (by linarith))
          hSide (by positivity) (by positivity)
      _ = (C^T*A^(T-1/2))*n^(b*T+phase*(T-1/2))*(layout.side : ℝ) := by
        have hSplit : (A*n^phase)^(T-1/2) = A^(T-1/2)*(n^phase)^(T-1/2) :=
          Real.mul_rpow (by positivity) (by positivity)
        rw [hSplit,← Real.rpow_mul hn0.le,Real.rpow_add hn0]
        ring
      _ ≤ n^(1/10^12 : ℝ)*n^(b*T+phase*(T-1/2))*(layout.side : ℝ) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPowA (by positivity)) (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hn0]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        simpa only [Real.rpow_one,add_assoc] using Real.rpow_le_rpow_of_exponent_le hn1 hExponent
  dsimp [n] at hBand
  exact_mod_cast hBand




end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2



/-- Four shared Euclidean divisions write [side, block, band, middle,
slice] from a flat vector number. Runtime radices come from the caller. -/
def walshDenseSweepDecodeBody (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0,v 1,v 5,v 6,v 7,v 8 +' k 4] 9 ;;
  .call pDiv [v 9,v 2,v 5,v 6,v 7,v 8 +' k 3] 10 ;;
  .call pDiv [v 10,v 3,v 5,v 6,v 7,v 8 +' k 2] 11 ;;
  .call pDiv [v 11,v 4,v 5,v 6,v 7,v 8 +' k 1] 12 ;;
  .store (v 8) (v 12) ;;
  .set 0 (k 0)

def walshDenseSweepDecodeTime (j slices middleCap bands blocks bits : ℕ) : ℕ :=
  selectorNatDivmodTime j slices bits+
  selectorNatDivmodTime (j/slices) middleCap bits+
  selectorNatDivmodTime (j/slices/middleCap) bands bits+
  selectorNatDivmodTime (j/slices/middleCap/bands) blocks bits+130


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light Light.Filter2

/-- Uniform bound for every rank and signed indicator argument in one trial.
It is intentionally independent of the selected band, slice and middle. -/
def walshDenseUnitMagnitude (n p : ℕ) : ℕ := 16*(n+1)*p

def walshDenseUnitDivBits (n : ℕ) : ℕ := Nat.log 2 n+1

theorem walshDenseUnitDivBits_pow {n : ℕ} (hn : 0 < n) :
    n < 2^walshDenseUnitDivBits n ∧ 2^walshDenseUnitDivBits n ≤ 2*n := by
  unfold walshDenseUnitDivBits
  refine ⟨Nat.lt_pow_succ_log_self (by decide) _,?_⟩
  rw [pow_succ,Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))









end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open Light

/-- Convert the band and combined mask/normal ranks to the native first
coefficient rank and forward all other arguments to the ranked encoder. -/
def walshDenseSweepLaunchBody (pRanked : ℕ) : Stmt :=
  .set 19 (v 0 *' v 18 +' v 17 *' v 11) ;;
  .call pRanked ([19,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,20].map v) 0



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

open Light Polynomial

def selectorLowPrivateChannelDegree {M : ℕ} (labels : Fin M → Option Bool) :
    (Fin M → Bool) × ℕ :=
  (fun i => (labels i).isNone,
    (Finset.univ.filter fun i => labels i = some true).card)




/-- Scatter accumulation of transformed coefficients. Each route is a single
zero-based output offset and may occur more than once. -/
def selectorLowPrivateScatterBody : Stmt :=
  .for 4 (v 2) (
    .store (v 3 +' M (v 1 +' v 4)) (M (v 3 +' M (v 1 +' v 4)) +' M (v 0 +' v 4))) ;;
  .set 0 (k 0)

def selectorLowPrivateScatterTime (len : ℕ) : ℕ := 60*len+20


end APSPResearch

end
