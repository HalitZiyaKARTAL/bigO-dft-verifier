import Submission.M2
import Submission.M4
import Submission.M41
import Submission.M58
import Submission.M6
import Submission.M63
import Submission.M64
import Submission.M66
import Submission.M72
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The subset table of the locator phase

`frontierPC_locTable_done : type_of% @frontierPC_locTable`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The library -/

/-- The 20 procedures from the main procedure (at `b`) to the determinant's row addition. -/
def locProcs (b : ℕ) : Program :=
  [locMainBody (b+1) (b+2),
   fillBody,
   selectorInitVisitSubsetsBody (b+3) (b+4),
   selectorSubsetSuffixBody,
   selectorVisitSubsetsBody (b+5) (b+6),
   locVisitBody (b+9),
   selectorSubsetStepBody (b+7) (b+8),
   selectorSubsetPivotBody,
   selectorSubsetSuffixBody,
   selectorGoodRestrictionTestBody (b+10) (b+12),
   selectorGoodRestrictionBody (b+11),
   selectorGoodRestrictionRowBody,
   selectorGoodBinaryDeterminantBody (b+13),
   selectorGoodBinaryStageBody (b+14) (b+15) (b+18),
   selectorGoodBinaryPivotBody,
   selectorGoodBinaryMaybeSwapBody (b+16),
   selectorGoodBinarySwapBody (b+17),
   copyBody,
   selectorGoodBinaryEliminateBody (b+19),
   selectorGoodBinaryRowAddBody]

/-- The code facts of `locProcs b`. -/
structure LocProcCode (P : Program) (b : ℕ) : Prop where
  main : P[b]? = some (locMainBody (b+1) (b+2))
  fill : P[b+1]? = some fillBody
  init : P[b+2]? = some (selectorInitVisitSubsetsBody (b+3) (b+4))
  suf : P[b+3]? = some selectorSubsetSuffixBody
  loop : P[b+4]? = some (selectorVisitSubsetsBody (b+5) (b+6))
  visit : P[b+5]? = some (locVisitBody (b+9))
  step : P[b+6]? = some (selectorSubsetStepBody (b+7) (b+8))
  pivot : P[b+7]? = some selectorSubsetPivotBody
  suf2 : P[b+8]? = some selectorSubsetSuffixBody
  test : P[b+9]? = some (selectorGoodRestrictionTestBody (b+10) (b+12))
  restrict : P[b+10]? = some (selectorGoodRestrictionBody (b+11))
  row : P[b+11]? = some selectorGoodRestrictionRowBody
  det : P[b+12]? = some (selectorGoodBinaryDeterminantBody (b+13))
  stage : P[b+13]? = some (selectorGoodBinaryStageBody (b+14) (b+15) (b+18))
  find : P[b+14]? = some selectorGoodBinaryPivotBody
  maybeSwap : P[b+15]? = some (selectorGoodBinaryMaybeSwapBody (b+16))
  swap : P[b+16]? = some (selectorGoodBinarySwapBody (b+17))
  copy : P[b+17]? = some copyBody
  elim : P[b+18]? = some (selectorGoodBinaryEliminateBody (b+19))
  add : P[b+19]? = some selectorGoodBinaryRowAddBody

theorem locProcCode_of {P : Program} {b : ℕ} (h : Installed P b (locProcs b)) : LocProcCode P b := by
  have c (i : ℕ) (hi : i < 20) : P[b+i]? = (locProcs b)[i]? := h i (by simpa [locProcs] using hi)
  exact
    { main := by simpa [locProcs] using c 0 (by omega)
      fill := by simpa [locProcs] using c 1 (by omega)
      init := by simpa [locProcs] using c 2 (by omega)
      suf := by simpa [locProcs] using c 3 (by omega)
      loop := by simpa [locProcs] using c 4 (by omega)
      visit := by simpa [locProcs] using c 5 (by omega)
      step := by simpa [locProcs] using c 6 (by omega)
      pivot := by simpa [locProcs] using c 7 (by omega)
      suf2 := by simpa [locProcs] using c 8 (by omega)
      test := by simpa [locProcs] using c 9 (by omega)
      restrict := by simpa [locProcs] using c 10 (by omega)
      row := by simpa [locProcs] using c 11 (by omega)
      det := by simpa [locProcs] using c 12 (by omega)
      stage := by simpa [locProcs] using c 13 (by omega)
      find := by simpa [locProcs] using c 14 (by omega)
      maybeSwap := by simpa [locProcs] using c 15 (by omega)
      swap := by simpa [locProcs] using c 16 (by omega)
      copy := by simpa [locProcs] using c 17 (by omega)
      elim := by simpa [locProcs] using c 18 (by omega)
      add := by simpa [locProcs] using c 19 (by omega) }

def LocProcCode.links {P : Program} {b : ℕ} (C : LocProcCode P b) : LocTestLinks P (b+9) :=
  { pRestrict := b+10, pRow := b+11, pDet := b+12, pStage := b+13, pFind := b+14,
    pMaybeSwap := b+15, pSwap := b+16, pCopy := b+17, pEliminate := b+18, pAdd := b+19
    hTest := C.test, hRestrict := C.restrict, hRow := C.row, hDet := C.det, hStage := C.stage,
    hFind := C.find, hMaybeSwap := C.maybeSwap, hSwap := C.swap, hCopy := C.copy,
    hEliminate := C.elim, hAdd := C.add }

/-- The main procedure's arguments from the layout registers 13..22
(`[M,W,k,A,L,cap,matBase,catBase,tabBase,scrBase]`). Without the flag the fill starts at the
left matrix; with it, at the table. -/
def locPhaseArgs (flag : Bool) : List Expr :=
  [v 13,v 14,(if flag then v 20 else v 19),
   (if flag then (((((v 14 *' v 18) +' v 18) +' k 7) +' v 13) +' v 13) +' (v 13 *' v 13)
    else ((((((v 14 *' v 14) +' (v 14 *' v 18)) +' v 18) +' k 7) +' v 13) +' v 13) +' (v 13 *' v 13)),
   v 20,v 19,v 20 +' (v 14 *' v 18),(v 20 +' (v 14 *' v 18)) +' v 18,k flag.toNat]

def locPhaseBody (flag : Bool) (b : ℕ) : Stmt :=
  .seq (pcLayoutPre (b+1)) (.call (b+6) (locPhaseArgs flag) 0)

def locPhaseLib (flag : Bool) (b : ℕ) : Program :=
  [locPhaseBody flag b] ++ pcLayoutLib ++ locProcs (b+6)

/-- The fill length. -/
def locLen (flag : Bool) (M W cap : ℕ) : ℕ :=
  (if flag then 0 else W*W)+W*cap+cap+7+M+M+M*M

set_option linter.unusedSimpArgs false in
theorem locPhaseArgs_ok {lim : Limits} {σ : State} {M W cap mat : ℕ} (flag : Bool)
    (h13 : σ.loc 13 = M) (h14 : σ.loc 14 = W) (h18 : σ.loc 18 = cap) (h19 : σ.loc 19 = mat)
    (h20 : σ.loc 20 = ((mat+W*W : ℕ) : ℤ))
    (hRoom : mat+W*W+W*cap+cap+7+M+M*M+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word) :
    (locPhaseArgs flag).map (·.val σ) = locMainVals M W (if flag then mat+W*W else mat)
      (locLen flag M W cap) (mat+W*W) mat (mat+W*W+W*cap) (mat+W*W+W*cap+cap) flag ∧
      ∀ e ∈ locPhaseArgs flag, e.Safe lim σ ∧ oracleNativeRegisterExpr e = true := by
  have hR : ((mat+W*W+W*cap+cap+7+M+M*M+M : ℕ) : ℤ) ≤ lim.word := by
    have := Nat.cast_le (α := ℤ) |>.mpr hRoom
    omega
  push_cast at hR
  have hWW : (0 : ℤ) ≤ (W : ℤ)*W := by positivity
  have hWc : (0 : ℤ) ≤ (W : ℤ)*cap := by positivity
  have hMM : (0 : ℤ) ≤ (M : ℤ)*M := by positivity
  have hM : (0 : ℤ) ≤ M := by positivity
  have hc : (0 : ℤ) ≤ cap := by positivity
  have hm : (0 : ℤ) ≤ mat := by positivity
  refine ⟨?_,?_⟩
  · cases flag <;>
    simp only [locPhaseArgs,locMainVals,locLen,List.map_cons,List.map_nil,Expr.val,Op.eval,
      h13,h14,h18,h19,h20,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Bool.toNat_true] <;>
    push_cast <;> simp only [List.cons.injEq,and_true,true_and] <;> ring_nf <;> trivial
  · intro e he
    cases flag <;>
    simp only [locPhaseArgs,List.mem_cons,List.not_mem_nil,or_false,Bool.false_eq_true,
      ↓reduceIte] at he <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Expr.Safe,Expr.val,Op.eval,oracleNativeRegisterExpr,Bool.and_true,
        and_true,true_and,h13,h14,h18,h19,h20,abs_le,Bool.toNat_false,Bool.toNat_true] <;>
      push_cast at * <;> omega

/-! ## Time and cells -/

theorem locVisitTime_le (m W : ℕ) (h : m ≤ W) : locVisitTime m W+60*m+135 ≤ 100000*(W+1)^3 := by
  have hD := selectorGoodBinaryDeterminantTime_le m
  have hc : (m+1)^3 ≤ (W+1)^3 := Nat.pow_le_pow_left (by omega) 3
  unfold locVisitTime selectorGoodRestrictionTestTime selectorGoodRestrictionTime
    selectorGoodRestrictionRowTime
  nlinarith [Nat.zero_le (W*W),Nat.zero_le (W*W*W),Nat.mul_le_mul h h]

theorem locCapCube_le {M K n : ℕ} (hW : M+K ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    (M+K).choose M*(M+K+1)^3 ≤ 2^30*n^2 := by
  have hCap : (M+K).choose M ≤ 2^(11*M) :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hW)
  have hCube : (M+K+1)^3 ≤ 1331*(8*4^M) := by
    have h1 : (M+K+1)^3 ≤ (11*(M+1))^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 := pcCube_le M
    calc (M+K+1)^3 ≤ (11*(M+1))^3 := h1
      _ = 1331*(M+1)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  have hPow : 2^(11*M)*4^M = (2^M)^13 := by
    rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]; ring_nf
  calc (M+K).choose M*(M+K+1)^3 ≤ 2^(11*M)*(1331*(8*4^M)) := Nat.mul_le_mul hCap hCube
    _ = 10648*(2^(11*M)*4^M) := by ring
    _ = 10648*(2^M)^13 := by rw [hPow]
    _ ≤ 10648*(65536*n^2) := Nat.mul_le_mul_left _ h13
    _ ≤ 2^30*n^2 := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)

theorem locMainTime_le {M K n : ℕ} (flag : Bool) (hW : M+K ≤ 11*M) (h13 : (2^M)^13 ≤ 65536*n^2) :
    locMainTime M (M+K) (locLen flag M (M+K) ((M+K).choose M)) ≤ 2^47*n^2+400 := by
  set W := M+K with hWdef
  set cap := W.choose M with hcap
  have hcap1 : 1 ≤ cap := Nat.choose_pos (by omega)
  have hQ := locCapCube_le hW h13
  rw [← hWdef,← hcap] at hQ
  set Q := cap*(W+1)^3 with hQdef
  have hV := locVisitTime_le M W (by omega)
  have h1 : (W+1)^3 ≤ Q := Nat.le_mul_of_pos_left _ hcap1
  have h2 : W*W ≤ (W+1)^3 := by nlinarith
  have h3 : W ≤ (W+1)^3 := by nlinarith
  have h4 : cap*W ≤ Q := Nat.mul_le_mul_left _ (by nlinarith)
  have h5 : cap ≤ Q := Nat.le_mul_of_pos_right _ (by positivity)
  have h6 : M*M ≤ W*W := Nat.mul_le_mul (by omega) (by omega)
  have h7 : cap*(locVisitTime M W+60*M+135) ≤ cap*(100000*(W+1)^3) := Nat.mul_le_mul_left _ hV
  have h8 : cap*(100000*(W+1)^3) = 100000*Q := by rw [hQdef]; ring
  have hL : locLen flag M W cap ≤ 6*Q+7 := by
    unfold locLen
    have : W*cap = cap*W := Nat.mul_comm _ _
    cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
  have hT : locMainTime M W (locLen flag M W cap) =
      13*locLen flag M W cap+(16*M+cap*(locVisitTime M W+60*M+135)+65)+200 := rfl
  rw [hT]
  omega

theorem locEnd_le {n M K L1 : ℕ} (hL : L1 ≤ n+1) (hW : M+K ≤ 11*M) (h4M : 4^M ≤ 2*n)
    (h2W : 2^(M+K) ≤ (2*n)^4) :
    18*L1+(M+K)*(M+K)+(M+K)*(M+K).choose M+(M+K).choose M+7+M+M*M+M ≤ 2^20*(n+1)^5 := by
  set W := M+K
  set C := W.choose M
  have hC : C ≤ 16*n^4 := (Nat.choose_le_two_pow _ _).trans (h2W.trans_eq (by ring))
  have hA : 2^M ≤ 2*n := (Nat.pow_le_pow_left (by norm_num) M).trans h4M
  have hM : M ≤ 2*n := (Nat.lt_two_pow_self).le.trans hA
  have hWn : W ≤ 22*n := by omega
  have hWW : W*W ≤ 484*(n*n) := by nlinarith
  have hMM : M*M ≤ 4*(n*n) := by nlinarith
  have hWC : W*C ≤ 352*n^5 := by
    calc W*C ≤ (22*n)*(16*n^4) := Nat.mul_le_mul hWn hC
      _ = 352*n^5 := by ring
  set N := n+1
  have hn1 : n ≤ N^5 := by
    have : N ≤ N^5 := Nat.le_self_pow (by norm_num) N
    omega
  have hn2 : n*n ≤ N^5 := by
    have : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn4 : n^4 ≤ N^5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn5 : n^5 ≤ N^5 := Nat.pow_le_pow_left (by omega) 5
  have hN : 1 ≤ N^5 := Nat.one_le_pow _ _ (by omega)
  omega

/-! ## The phase -/

/-- The enumeration of the `M`-subsets: the visitor order. -/
def locEnum (x : OracleInst) (hp : 0 < x.p) : Fin (pcCap x hp) → Finset (Fin (pcW x hp)) :=
  fun j => (selectorGoodLocatorRank (mid x hp) (outer x hp) j).val

theorem locMW (x : OracleInst) (hp : 0 < x.p) : mid x hp ≤ pcW x hp := Nat.le_add_right _ _

/-- The phase's time constant. -/
abbrev locC : ℕ := 2^48

set_option maxHeartbeats 8000000 in
theorem locPhase_spec (flag : Bool) (base : ℕ) (P : Program)
    (hInst : Installed P base (locPhaseLib flag base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr)
    (hNeed : (pcCatalogNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hLeft : flag = true → LocLeft x hp ptr mem live) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime locC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        LocTable x hp ptr out.mem live' (locEnum x hp) ∧
        (∀ i : Fin (pcCap x hp), out.mem (locAct x hp ptr+i.val) =
          locActAt flag (pcΓ x hp).1 (locMW x hp) i.val) ∧
        oracleLightDenseSpan live' (locAct x hp ptr) (pcCap x hp) ∧
        (∀ z, z < (if flag then locTab x hp ptr else pcMatBase x ptr) → out.mem z = mem z) ∧
        live ⊆ live' := by
  -- code
  obtain ⟨hI1,hIProcs⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hILay⟩ := frontierP_installed_append hI1
  have hBody : P[base+0]? = some (locPhaseBody flag base) := by simpa using hI2 0 (by simp)
  have hLay : Installed P (base+1) pcLayoutLib := by simpa using hILay
  have C : LocProcCode P (base+6) :=
    locProcCode_of (by simpa [pcLayoutLib,Nat.add_assoc] using hIProcs)
  refine ⟨_,hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨_,hW11',_,h4M',h2W',_,h13',_⟩ := pcLayout_size x hp hn hs hIn.guard.2
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  have hW11 : M+K ≤ 11*M := hW11'
  have h4M : 4^M ≤ 2*x.n := h4M'
  have h2W : 2^(M+K) ≤ (2*x.n)^4 := h2W'
  have h13 : (2^M)^13 ≤ 65536*x.n^2 := h13'
  have hWdef : pcW x hp = M+K := rfl
  have hCapdef : pcCap x hp = (M+K).choose M := rfl
  set W := M+K with hW
  set cap := W.choose M with hcap
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells : ptr+2^20*(x.n+1)^5 ≤ lim.space := by
    have := hNeed.cells
    simpa [pcCatalogNeed,hpn] using this
  have hDepthN : d+20 ≤ lim.depth := by simpa [pcCatalogNeed] using hNeed.depth
  have hSpace := hIn.space
  have hL1 : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_le_self 2 x.n
    omega
  have hCellsLe := pcCatalogCells_le (M := M) (k := K) hL1 hW11 h4M h2W
  have hEndLe := locEnd_le (M := M) (K := K) hL1 hW11 h4M h2W
  rw [← hW,← hcap] at hCellsLe hEndLe
  set mat := pcMatBase x ptr with hmat
  have hMatEq : mat = ptr+18*(Nat.log 2 x.n+1) := rfl
  have hTabEq : pcTabBase x hp ptr = mat+W*W+1+cap := rfl
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by
    have hScrEq : pcScrBase x hp ptr = pcTabBase x hp ptr+2^M*cap := rfl
    rw [hScrEq,hTabEq,hMatEq]
    omega
  have hRoom : mat+W*W+W*cap+cap+7+M+M*M+M ≤ lim.space := by rw [hMatEq]; omega
  have hWordBig : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hTwo : (2 : ℤ) ≤ 2*x.n := by have : (1 : ℤ) ≤ x.n := by exact_mod_cast hn
                                    omega
  have hOne : (1 : ℤ) ≤ lim.word := by
    have h1 : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) hTwo 132
    have h2 : (1 : ℤ) ≤ 2^132 := by norm_num
    omega
  have hMW : M*W ≤ W*W := Nat.mul_le_mul_right _ (by omega)
  have Y : LocLay lim M W (mat+W*W) (mat+W*W+W*cap) mat (mat+W*W+W*cap+cap) :=
    { space := hSpace, one := hOne, mW := by omega
      wW := by have : ((W : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : W ≤ lim.space)
               omega
      matTab := by omega
      tabAct := Nat.le_of_eq (by rw [Nat.mul_comm (Nat.choose W M) W])
      actCtx := le_rfl
      room := by omega }
  -- the prelude
  obtain ⟨loc',t1,live1,ht1,hT1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hLay hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13r,h14r,_,_,_,h18r,h19r,h20r,_,_⟩ := hRegs
  have h20r' : loc' 20 = ((mat+W*W : ℕ) : ℤ) := h20r
  obtain ⟨hv,hArgs⟩ := locPhaseArgs_ok (σ := ⟨loc',mem⟩) (M := M) (W := W) (cap := cap)
    (mat := mat) flag h13r h14r h18r h19r h20r' hRoom hSpace
  -- the main call
  set start := if flag then mat+W*W else mat with hstart
  set len := locLen flag M W cap with hlen
  have hSE : start+len = mat+W*W+W*cap+cap+7+M+M*M+M := by
    rw [hstart,hlen]; unfold locLen; cases flag <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring
  have hStartLe : start ≤ mat+W*W := by rw [hstart]; cases flag <;> simp
  have hA : flag = true → mat+M*W ≤ start ∧ ∀ (i : Fin M) (q : Fin W),
      mem (mat+i.val*W+q.val) = (((pcΓ x hp).1 i q).val : ℤ) := by
    intro hf
    refine ⟨by rw [hstart,hf]; simp; omega,(hLeft hf).1⟩
  have hMeets := locMain_meets (d := d+1) (μ := mem) (start := start) (len := len) (m := M) (W := W) (A := (pcΓ x hp).1) (flag := flag) Y C.main
    C.fill C.init C.suf C.loop C.step C.pivot C.suf2 C.visit C.links (by omega) hStartLe
    (by omega) (by omega) hA
  obtain ⟨body',hb',σ',c,hExec,hc,hRows,hActs,hKeep⟩ := hMeets
  rw [C.main,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨final,hTm,hSpan⟩ := locMain_initialized (d := d+1) (ready := live1) (start := start) (len := len)
    (m := M) (W := W) (A := (pcΓ x hp).1) (flag := flag) Y C.fill C.init C.suf
    C.loop C.step C.pivot C.suf2 C.visit C.links (by omega) hStartLe (by omega) (by omega) hA
    (by
      cases flag
      · exact Or.inr ⟨by simp [hstart],by simp [hstart] at hSE ⊢; omega⟩
      · exact Or.inl (pcDenseSpan_mono (hLeft rfl).2 hT1.keeps))
    hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 0) (r := live1) (args := locPhaseArgs flag)
    (fun e he => (hArgs e he).1) (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _)
    C.main (by omega) (by rw [hv]; exact hTm)
  have hCost : ((locPhaseArgs flag).map Expr.cost).sum ≤ 100 := by cases flag <;> decide
  refine ⟨_,_,final,?_,.seq hT1 hCall,⟨fun i => (selectorGoodLocatorRank M K i).property,
    fun a b hab => (selectorGoodLocatorRank M K).injective (Subtype.ext hab),?_,?_⟩,?_,?_,?_,?_⟩
  · -- clock
    have hMain := locMainTime_le (K := K) flag hW11 h13
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [cheapTime,hpn] at ht1 ⊢
    have hc' : c ≤ 2^47*x.n^2+400 := hc.trans hMain
    exact pcClockClose (e := 400) (N := x.n^2) ht1 hc' hX (by norm_num [pcLayoutC, locC]; omega)
  · -- the rows
    intro i q
    have hm := selectorGoodLocatorRank_mem (Nat.le_add_right M K) i.isLt q
    change σ'.mem (mat+W*W+i.val*W+q.val) = _
    rw [hRows i.val i.isLt q.val q.isLt]
    unfold locRow
    by_cases hq : q ∈ locEnum x hp i
    · rw [if_pos hq,if_pos (hm.mp hq)]
    · rw [if_neg hq,if_neg (fun h => hq (hm.mpr h))]
  · -- the table is live
    have := pcDenseSpan_sub hSpan (base' := mat+W*W) (len' := W*cap) hStartLe (by omega)
    convert this using 1 <;> simp [hW,hcap,pcMatBase,pcRoom] <;> ring
  · intro i
    exact hActs i.val i.isLt
  · have := pcDenseSpan_sub hSpan (base' := mat+W*W+W*cap) (len' := cap) (by omega) (by omega)
    convert this using 1 <;> simp [hW,hcap,pcMatBase,pcRoom] <;> ring
  · intro z hz
    exact hKeep z hz
  · exact hT1.keeps.trans hCall.keeps

/-- (L-1) The subset table phase: the shared library with the act flag cleared. -/
def locTablePhase : LocTablePhase where
  lib := locPhaseLib false
  entry := 0
  C := locC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn _hptr hNeed _hPre => by
    obtain ⟨body,hb,out,t,live',ht,hT,hTab,-,-,hKeep,-⟩ :=
      locPhase_spec false base P hInst lim d x hp hn source mem live fr ptr hIn hNeed
        (fun h => absurd h (by decide))
    refine ⟨body,hb,out,t,live',ht,hT,⟨_,hTab⟩,fun z hz => hKeep z ?_⟩
    simp only [Bool.false_eq_true,↓reduceIte]
    rcases hz with hz | ⟨_,hz⟩
    · exact lt_of_lt_of_le hz (Nat.le_add_right _ _)
    · exact hz

theorem frontierPC_locTable_done : stub_pi% @APSPResearch.Frontier.frontierPC_locTable.stmt :=
  ⟨locTablePhase⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The survivor flags of the locator phase

`frontierPC_locAct_done : type_of% @frontierPC_locAct`.

`locSurvivor_iff` identifies
that bit with `locSurvivor` through `binaryIndependent_correct` and
`goodRestriction_iff_retainedIndices`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-- The visitor's determinant bit is the survivor predicate. -/
theorem locSurvivor_iff {M K j : ℕ} (hj : j < (M+K).choose M)
    (A : Matrix (Fin M) (Fin (M+K)) (ZMod 2)) :
    locSurvivor M K A (selectorGoodLocatorRank M K ⟨j,hj⟩).val = true ↔
      (A.submatrix id (fun t : Fin M =>
        (⟨locCo (Nat.le_add_right M K) j t,locCo_lt _ j t t.isLt⟩ : Fin (M+K)))).det ≠ 0 := by
  classical
  set s := selectorGoodLocatorRank M K ⟨j,hj⟩ with hs
  let e := selectorGoodCandidateOrder s (pcVisitorPick M K j) (pcVisitorPick_mem hj)
  have hin : ∀ t, e (.inl t) ∈ s.val := fun t => (pcVisitorPick_mem hj _).mpr ⟨t,rfl⟩
  have hout : ∀ t, e (.inr t) ∉ s.val := fun t => selectorGoodOmittedSite_omitted s t
  unfold locSurvivor
  rw [binaryIndependent_correct,← goodRestriction_iff_retainedIndices s.val e hin hout A]
  simp only [goodRestriction,decide_eq_true_eq,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
  have hsel : (fun t : Fin M => e (.inl t)) = (fun t : Fin M =>
      (⟨locCo (Nat.le_add_right M K) j t,locCo_lt _ j t t.isLt⟩ : Fin (M+K))) :=
    funext fun t => Fin.ext (pcVisitorPick_val t)
  rw [← hsel]
  rfl

/-- (L-3) The survivor flags: the shared library with the act flag set. -/
def locActPhase : LocActPhase where
  lib := locPhaseLib true
  entry := 0
  C := locC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn _hptr hNeed hPre => by
    obtain ⟨_,_,hLeft⟩ := hPre
    obtain ⟨body,hb,out,t,live',ht,hT,hTab,hAct,hActLive,hKeep,hLive⟩ :=
      locPhase_spec true base P hInst lim d x hp hn source mem live fr ptr hIn hNeed
        (fun _ => hLeft)
    simp only [↓reduceIte] at hKeep
    have hTabLe : pcMatBase x ptr ≤ locTab x hp ptr := Nat.le_add_right _ _
    refine ⟨body,hb,out,t,live',ht,hT,⟨locEnum x hp,hTab,⟨fun i q => ?_,?_⟩,⟨fun i => ?_,hActLive⟩⟩,
      fun z hz => hKeep z ?_⟩
    · have hI := Nat.mul_le_mul_right (pcW x hp) (Nat.succ_le_of_lt i.isLt)
      have hMW := Nat.mul_le_mul_right (pcW x hp) (locMW x hp)
      have := q.isLt
      rw [Nat.succ_mul] at hI
      rw [hKeep _ (by simp only [locTab]; omega)]
      exact hLeft.1 i q
    · exact pcDenseSpan_mono hLeft.2 hLive
    · rw [hAct i]
      have hs := locSurvivor_iff i.isLt (pcΓ x hp).1
      simp only [locActAt,locActVal,↓reduceIte]
      change _ = if locSurvivor (mid x hp) (outer x hp) (pcΓ x hp).1
        (selectorGoodLocatorRank (mid x hp) (outer x hp) ⟨i.val,i.isLt⟩).val then 1 else 0
      by_cases hd : ((pcΓ x hp).1.submatrix id (fun t : Fin (mid x hp) =>
          (⟨locCo (Nat.le_add_right (mid x hp) (outer x hp)) i.val t,
            locCo_lt _ i.val t t.isLt⟩ : Fin (mid x hp+outer x hp)))).det = 0
      · rw [if_pos hd,if_neg (fun h => hs.mp h hd)]
      · rw [if_neg hd,if_pos (hs.mpr hd)]
    · rcases hz with hz | ⟨_,hz⟩
      · exact lt_of_lt_of_le hz ((Nat.le_add_right _ _).trans hTabLe)
      · exact lt_of_lt_of_le hz hTabLe

theorem frontierPC_locAct_done : stub_pi% @APSPResearch.Frontier.frontierPC_locAct.stmt :=
  ⟨locActPhase⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Initialized execution of the tables phase's main procedure

Under the two initialization statements `PCPackedInversesInit` and `PCCatalogTablesInit`, every
execution of `pcTablesMainBody` is an initialized execution, given that the left locator matrix
and the catalog span (count and masks) are live. The whole scratch region from `tab` is live
afterwards.
-/

-- proof-size pilot: `omega` goals are closed by reflective certificates (LinCertTac)
set_option lincert true

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate
open scoped Matrix

theorem pcSet_init {lim : Limits} {P : Program} {d t x : ℕ} {e : Expr} {loc mem : ℕ → ℤ}
    {out : State} {r : Set ℤ} {val : ℤ}
    (h : Exec lim P d (.set x e) ⟨loc,mem⟩ out t)
    (hR : OracleNativeExpressionReads ⟨loc,mem⟩ r e) (hv : e.val ⟨loc,mem⟩ = val) :
    out = ⟨Function.update loc x val,mem⟩ ∧
      OracleNativeInitializedExec lim P d (.set x e) ⟨loc,mem⟩ out t r r := by
  cases h with | set hs =>
  exact ⟨by rw [hv],.set hs hR⟩

theorem pcStore_step {lim : Limits} {P : Program} {d t : ℕ} {a e : Expr} {loc mem : ℕ → ℤ}
    {out : State} {r : Set ℤ} {z : ℕ} {w : ℤ}
    (h : Exec lim P d (.store a e) ⟨loc,mem⟩ out t)
    (hRa : OracleNativeExpressionReads ⟨loc,mem⟩ r a)
    (hRe : OracleNativeExpressionReads ⟨loc,mem⟩ r e)
    (ha : a.val ⟨loc,mem⟩ = z) (he : e.val ⟨loc,mem⟩ = w) :
    out = ⟨loc,Function.update mem z w⟩ ∧
      OracleNativeInitializedExec lim P d (.store a e) ⟨loc,mem⟩ out t r (insert (z : ℤ) r) := by
  cases h with | store hA hE hAddr =>
  have hI := OracleNativeInitializedExec.store (P := P) (d := d) (r := r) hA hE hAddr hRa hRe
  rw [ha,he] at hI
  refine ⟨by simp [ha,he],?_⟩
  simp only [ha,he]
  simpa using hI

theorem pcCall_shape {lim : Limits} {P : Program} {d t p x : ℕ} {args : List Expr}
    {loc mem : ℕ → ℤ} {out : State}
    (h : Exec lim P d (.call p args x) ⟨loc,mem⟩ out t) :
    ∃ ret mem', out = ⟨Function.update loc x ret,mem'⟩ := by
  cases h with | call _ _ _ _ => exact ⟨_,_,rfl⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 16000000 in
theorem pcTablesMain_initialized (hInvInit : PCPackedInversesInit) (hTabInit : PCCatalogTablesInit)
    {lim : Limits} {P : Program}
    {d t pFill pPow pHalf pCtx pInv pTab mat m k cat tab S cap B : ℕ} {μ : ℕ → ℤ} {out : State}
    {ready : Set ℤ}
    (G : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock m k)
    (hFill : P[pFill]? = some fillBody) (hPow : P[pPow]? = some walshFrequencyPowersBody)
    (hHalf : P[pHalf]? = some pcHalfBody) (hCtxC : P[pCtx]? = some pcTabCtxBody)
    (hInvLib : Installed P pInv (pcInvLib pInv)) (hTabLib : Installed P pTab (pcTabLib pTab))
    (hDepth : d+16 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 18 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+m*(m+k) ≤ cat) (hCatTab : cat+1+cap ≤ tab) (hTabS : tab+2^m*cap = S)
    (hRoom : S+pcTabLen m k cap ≤ lim.space) (hB : B ≤ cap)
    (hΓ : ∀ i j, μ (mat+i.val*(m+k)+j.val) = ((G i j).val : ℤ))
    (hCount : μ cat = B)
    (hMask : ∀ b < B, μ (cat+1+b) =
      ((walshWordIndex (m+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ))
    (hGood : ∀ b < B, goodRestriction (binaryLocatorIndex m k (Q b)) G = true)
    (hMatLive : oracleLightDenseSpan ready mat (m*(m+k) : ℕ))
    (hCatLive : oracleLightDenseSpan ready cat (1+B : ℕ))
    (h : Exec lim P d (pcTablesMainBody pFill pPow pHalf pCtx pInv pTab)
      ⟨frame [mat,m,k,cat,tab,S,((m+k : ℕ) : ℤ),((2^m : ℕ) : ℤ),cap],μ⟩ out t) :
    ∃ final, OracleNativeInitializedExec lim P d (pcTablesMainBody pFill pPow pHalf pCtx pInv pTab)
      ⟨frame [mat,m,k,cat,tab,S,((m+k : ℕ) : ℤ),((2^m : ℕ) : ℤ),cap],μ⟩ out t ready final ∧
      oracleLightDenseSpan final tab (2^m*cap+pcTabLen m k cap : ℕ) := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22⟩ :=
    pcInvLib_codes hInvLib
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := pcTabLib_codes hTabLib
  unfold PCPackedInversesInit at hInvInit
  unfold PCCatalogTablesInit at hTabInit
  have hLen : pcTabLen m k cap = 2*(m+k)+(m*m+m)+3*m+2+(m+k)*cap+2*(m*m*cap)+6*cap := rfl
  -- monotone products
  have hWB : (m+k)*B ≤ (m+k)*cap := Nat.mul_le_mul_left _ hB
  have hMB : m*m*B ≤ m*m*cap := Nat.mul_le_mul_left _ hB
  have hAB : 2^m*B ≤ 2^m*cap := Nat.mul_le_mul_left _ hB
  have hmW : m*(m+k) ≤ (m+k)*(m+k) := by rw [Nat.mul_comm m (m+k)]; exact Nat.mul_le_mul_left _ (by omega)
  have hRoomZ := (Nat.cast_le (α := ℤ)).mpr hRoom
  rw [hLen] at hRoomZ
  push_cast at hRoomZ
  have p1 : (0 : ℤ) ≤ (m : ℤ)*m := by positivity
  have p2 : (0 : ℤ) ≤ ((m+k) : ℤ)*cap := by positivity
  have p3 : (0 : ℤ) ≤ (m : ℤ)*m*cap := by positivity
  have hTabSZ : (tab : ℤ)+(2 : ℤ)^m*cap = S := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hTabS
    push_cast at this
    exact this
  obtain ⟨site,hsite⟩ : ∃ x, x = S+(m+k) := ⟨_,rfl⟩
  obtain ⟨work,hwork⟩ : ∃ x, x = site+(m+k) := ⟨_,rfl⟩
  obtain ⟨scr,hscr⟩ : ∃ x, x = work+(m*m+m) := ⟨_,rfl⟩
  obtain ⟨tScr,htScr⟩ : ∃ x, x = scr+m := ⟨_,rfl⟩
  obtain ⟨maskAt,hmaskAt⟩ : ∃ x, x = tScr+m := ⟨_,rfl⟩
  obtain ⟨rowsAt,hrowsAt⟩ : ∃ x, x = maskAt+m := ⟨_,rfl⟩
  obtain ⟨ord,hord⟩ : ∃ x, x = rowsAt+2 := ⟨_,rfl⟩
  obtain ⟨src,hsrc⟩ : ∃ x, x = ord+(m+k)*cap := ⟨_,rfl⟩
  obtain ⟨dst,hdst⟩ : ∃ x, x = src+m*m*cap := ⟨_,rfl⟩
  obtain ⟨ctxA,hctxA⟩ : ∃ x, x = dst+m*m*cap := ⟨_,rfl⟩
  have hfin : ctxA+6*cap = S+pcTabLen m k cap := by rw [hLen]; omega
  unfold pcTablesMainBody at h ⊢
  -- the register prelude
  cases h with | seq h1 h =>
  obtain ⟨rfl,e1⟩ := pcSet_init (r := ready) (val := (site : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hsite])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e2⟩ := pcSet_init (r := ready) (val := (work : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hwork])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e3⟩ := pcSet_init (r := ready) (val := (scr : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hscr]; ring)
  cases h with | seq h1 h =>
  obtain ⟨rfl,e4⟩ := pcSet_init (r := ready) (val := (tScr : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,htScr])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e5⟩ := pcSet_init (r := ready) (val := (maskAt : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hmaskAt])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e6⟩ := pcSet_init (r := ready) (val := (rowsAt : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hrowsAt])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e7⟩ := pcSet_init (r := ready) (val := (ord : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hord])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e8⟩ := pcSet_init (r := ready) (val := (src : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hsrc])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e9⟩ := pcSet_init (r := ready) (val := (dst : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hdst])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e10⟩ := pcSet_init (r := ready) (val := (ctxA : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,hctxA])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e11⟩ := pcSet_init (r := ready) (val := ((S+pcTabLen m k cap : ℕ) : ℤ)) h1 (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,frame,← hfin])
  cases h with | seq h1 h =>
  obtain ⟨rfl,e12⟩ := pcSet_init (r := ready) (val := (B : ℤ)) h1
    ⟨trivial,by simpa [Expr.val,frame] using hCatLive 0 le_rfl (by omega)⟩
    (by simp [Expr.val,Op.eval,frame,hCount])
  -- fill the scratch region
  cases h with | seq hF h =>
  have hPost1 := pcCall_post (vals := [(tab : ℤ),((2^m*cap+pcTabLen m k cap : ℕ) : ℤ),0])
    (by simp [Expr.val,Op.eval,frame,Function.update_apply] ; omega)
    (fill_meets (d := d+1) (μ := μ) (dst := tab) (n := 2^m*cap+pcTabLen m k cap) (x := 0)
      hFill hSpace (by omega)) hF
  obtain ⟨r1,i1,hSpan1⟩ := pcCall_init
    (R := fun r => oracleLightDenseSpan r tab ((2^m*cap+pcTabLen m k cap : ℕ) : ℤ))
    (vals := [(tab : ℤ),((2^m*cap+pcTabLen m k cap : ℕ) : ℤ),0])
    (by simp [Expr.val,Op.eval,frame,Function.update_apply] ; omega) hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,hW⟩ := oracleLightFill_initialized (r := ready) hRun
      exact ⟨r',hT,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  obtain ⟨ret1,μ1,rfl⟩ := pcCall_shape hF
  dsimp only at hPost1
  obtain ⟨hZero1,hF1⟩ := hPost1
  -- powers
  cases h with | seq hP h =>
  have hPost2 := pcCall_post (vals := [(S : ℤ),((m+k : ℕ) : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply])
    (walshFrequencyPowers_meets (d := d+1) (μ := μ1) (dst := S) (bits := m+k) hPow
      (by omega) hSpace hWord) hP
  obtain ⟨r2,i2,-⟩ := pcCall_init (R := fun _ => True) (vals := [(S : ℤ),((m+k : ℕ) : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply]) hPow
    (by simp [OracleNativeExpressionReads]) hP (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcPowers_initialized hRun r1
      exact ⟨r',hT,trivial⟩)
  obtain ⟨ret2,μ2,rfl⟩ := pcCall_shape hP
  dsimp only at hPost2
  obtain ⟨_,hPow2,hF2⟩ := hPost2
  -- the mask record
  cases h with | seq hF h =>
  have hPost3 := pcCall_post (vals := [(maskAt : ℤ),(m : ℤ),1])
    (by simp [Expr.val,frame,Function.update_apply])
    (fill_meets (d := d+1) (μ := μ2) (dst := maskAt) (n := m) (x := 1) hFill hSpace
      (by omega)) hF
  obtain ⟨r3,i3,-⟩ := pcCall_init (R := fun _ => True) (vals := [(maskAt : ℤ),(m : ℤ),1])
    (by simp [Expr.val,frame,Function.update_apply]) hFill
    (by simp [OracleNativeExpressionReads]) hF (by
      intro out' t' hRun
      obtain ⟨r',hT,-⟩ := oracleLightFill_initialized (r := r2) hRun
      exact ⟨r',hT,trivial⟩)
  obtain ⟨ret3,μ3,rfl⟩ := pcCall_shape hF
  dsimp only at hPost3
  obtain ⟨hOne3,hF3⟩ := hPost3
  -- the half
  cases h with | seq hH h =>
  have hPost4 := pcCall_post (vals := [(m : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply])
    (pcHalf_meets (d := d+1) (μ := μ3) (n := m) hHalf (by push_cast; omega)) hH
  obtain ⟨r4,i4,-⟩ := pcCall_init (R := fun _ => True) (vals := [(m : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply]) hHalf
    (by simp [OracleNativeExpressionReads]) hH (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcHalf_initialized hRun r3
      exact ⟨r',hT,trivial⟩)
  obtain ⟨ret4,μ4,rfl⟩ := pcCall_shape hH
  simp only [Function.update_self] at hPost4
  obtain ⟨rfl,rfl⟩ := hPost4
  -- the rows record
  cases h with | seq hS h =>
  obtain ⟨rfl,i5⟩ := pcStore_step (r := r4) (z := rowsAt) (w := (maskAt : ℤ)) hS
    (oracleNativeRegisterExpr_reads rfl _ _) (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Function.update_apply]) (by simp [Expr.val,Function.update_apply])
  cases h with | seq hS h =>
  obtain ⟨rfl,i5'⟩ := pcStore_step (r := insert (rowsAt : ℤ) r4) (z := rowsAt+1)
    (w := ((m/2 : ℕ) : ℤ)) hS
    (oracleNativeRegisterExpr_reads rfl _ _) (oracleNativeRegisterExpr_reads rfl _ _)
    (by simp [Expr.val,Op.eval,Function.update_apply]) (by simp [Expr.val,Function.update_apply])
  have hm2 : m/2 ≤ m := Nat.div_le_self _ _
  -- the contexts
  cases h with | seq hC h =>
  have hPost6 := pcCall_post
    (vals := [(ctxA : ℤ),(B : ℤ),(tScr : ℤ),(S : ℤ),(m : ℤ),(dst : ℤ),(rowsAt : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply])
    (pcTabCtx_meets (d := d+1) (ctx := ctxA) (blocks := B) (tScr := tScr) (powers := S)
      (M := m) (dst := dst) (rows := rowsAt) hCtxC (by omega) (by omega) (by
      have h : ((m*m : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
        push_cast
        linarith only [hRoomZ, p1, p2, p3, (Nat.cast_nonneg S : (0:ℤ) ≤ S), (Nat.cast_nonneg m : (0:ℤ) ≤ m),
          (Nat.cast_nonneg k : (0:ℤ) ≤ k), (Nat.cast_nonneg cap : (0:ℤ) ≤ cap)]
      exact_mod_cast h)
      hSpace (by omega)) hC
  obtain ⟨r6,i6,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(ctxA : ℤ),(B : ℤ),(tScr : ℤ),(S : ℤ),(m : ℤ),(dst : ℤ),(rowsAt : ℤ)])
    (by simp [Expr.val,frame,Function.update_apply]) hCtxC
    (by simp [OracleNativeExpressionReads]) hC (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := pcTabCtx_initialized hRun (insert ((rowsAt+1 : ℕ) : ℤ)
        (insert (rowsAt : ℤ) r4))
      exact ⟨r',hT,trivial⟩)
  obtain ⟨ret6,μ6,rfl⟩ := pcCall_shape hC
  dsimp only at hPost6
  obtain ⟨hCtx6,hF6⟩ := hPost6
  -- live regions
  have hR16 : r1 ⊆ r6 := i2.keeps.trans (i3.keeps.trans (i4.keeps.trans (i5.keeps.trans
    (i5'.keeps.trans i6.keeps))))
  have hReady6 : ready ⊆ r6 := i1.keeps.trans hR16
  have hReg (rr : Set ℤ) (hrr : r1 ⊆ rr) (a l : ℕ) (ha : tab ≤ a)
      (hl : a+l ≤ S+pcTabLen m k cap) : oracleLightDenseSpan rr a l :=
    pcDenseSpan_mono (pcDenseSpan_sub hSpan1 ha (by omega)) hrr
  -- the memory before the inversion
  have hKeep6 (z : ℕ) (hz : z < tab) : μ6 z = μ z := by
    rw [hF6 z (Or.inl (by omega)),Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      hF3 z (Or.inl (by omega)),hF2 z (Or.inl (by omega)),hF1 z (Or.inl hz)]
  have hΓ6 (i : Fin m) (j : Fin (m+k)) : μ6 (mat+i.val*(m+k)+j.val) = ((G i j).val : ℤ) := by
    have hi := Nat.mul_le_mul_right (m+k) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj := j.isLt
    rw [hKeep6 _ (by omega)]
    exact hΓ i j
  have hPow6 (i : ℕ) (hi : i < (m+k)) : μ6 (S+i) = ((2^i : ℕ) : ℤ) := by
    rw [hF6 (S+i) (Or.inl (by omega)),Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      hF3 (S+i) (Or.inl (by omega))]
    exact hPow2 i hi
  have hMask6 (b : ℕ) (hb : b < B) : μ6 (cat+1+b) =
      ((walshWordIndex (m+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ) := by
    rw [hKeep6 _ (by omega)]
    exact hMask b hb
  -- the inversion
  cases h with | seq hI h =>
  have hInvM := oracleLightPhysicalRegionalPackedInversesConcrete_meets (d := d+1) (μ := μ6)
    (dst := dst) (src := src) (work := work) (scratch := scr) (M := m) (k := k) (blocks := B)
    (source := mat) (ordered := ord) (packed := cat+1) (powers := S) (siteScratch := site)
    G Q c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hSpace (by omega) (by omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by omega) (by omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by push_cast; omega) (by push_cast; omega) hΓ6 (by omega) (by omega) (by omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) hWord hPow6 hMask6
  have hPost7 := pcCall_post
    (vals := [((cat+1 : ℕ) : ℤ),(S : ℤ),(site : ℤ),(ord : ℤ),(m : ℤ),(k : ℤ),(B : ℤ),(mat : ℤ),
      (src : ℤ),(dst : ℤ),(work : ℤ),(scr : ℤ)])
    (by simp [Expr.val,Op.eval,frame,Function.update_apply]) hInvM hI
  obtain ⟨r7,i7,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [((cat+1 : ℕ) : ℤ),(S : ℤ),(site : ℤ),(ord : ℤ),(m : ℤ),(k : ℤ),(B : ℤ),(mat : ℤ),
      (src : ℤ),(dst : ℤ),(work : ℤ),(scr : ℤ)])
    (by simp [Expr.val,Op.eval,frame,Function.update_apply]) c0
    (by simp [OracleNativeExpressionReads]) hI (by
      intro out' t' hRun
      obtain ⟨r',hT⟩ := hInvInit (d := d+1) (μ := μ6)
        (dst := dst) (src := src) (work := work) (scratch := scr) (M := m) (k := k) (blocks := B)
        (source := mat) (ordered := ord) (packed := cat+1) (powers := S) (siteScratch := site)
        G Q c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hSpace (by omega)
        (by omega)
        (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
        (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
        (by omega) (by omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
        (by push_cast; omega) (by push_cast; omega) hΓ6 (by omega) (by omega) (by omega)
        (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
        (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
        (by simp only [Apart]; omega) hWord hPow6 hMask6 r6 out' t'
        (pcDenseSpan_mono (pcDenseSpan_sub hCatLive (base' := cat+1) (len' := B) (by omega)
          (by omega)) hReady6)
        (hReg r6 hR16 S (m+k) (by omega) (by omega))
        (hReg r6 hR16 site (m+k) (by omega) (by omega))
        (hReg r6 hR16 ord ((m+k)*B) (by omega) (by omega))
        (pcDenseSpan_mono hMatLive hReady6)
        (hReg r6 hR16 src (m*m*B) (by omega) (by omega))
        (hReg r6 hR16 dst (m*m*B) (by omega) (by omega))
        (hReg r6 hR16 work (m*m+m) (by omega) (by omega))
        (hReg r6 hR16 scr m (by omega) (by omega)) hRun
      exact ⟨r',hT,trivial⟩)
  obtain ⟨ret7,μ7,rfl⟩ := pcCall_shape hI
  dsimp only at hPost7
  obtain ⟨_,hInv7,hF7⟩ := hPost7
  have hKeep7 (z : ℕ) (hz : z < site ∨ (ctxA ≤ z) ∨ (scr+m ≤ z ∧ z < ord)) : μ7 z = μ6 z :=
    hF7 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let Bm : ℕ → Matrix (Fin m) (Fin m) (ZMod 2) := fun b =>
    oracleLightPhysicalRegionalInverse (walshInnerRestriction G (Q b))
  have hRight (b : ℕ) (hb : b < B) (z : Fin m → ZMod 2) :
      (walshInnerRestriction G (Q b)) *ᵥ (Bm b *ᵥ z) = z := by
    apply oracleLightPhysicalRegionalInverse_right
    change IsUnit (binaryColumnSplit (binaryLocatorIndex m k (Q b)) G).1
    simpa only [goodRestriction,decide_eq_true_eq] using hGood b hb
  have hPowData (j : ℕ) (hj : j < m) : μ7 (S+j) = ((2^j : ℕ) : ℤ) := by
    rw [hKeep7 _ (Or.inl (by omega))]
    exact hPow6 j (by omega)
  have hMatrixData (b : ℕ) (hb : b < B) (i j : Fin m) :
      μ7 (dst+m*m*b+i.val*m+j.val) = ((Bm b i j).val : ℤ) := hInv7 b hb i j
  have hCtxData (b : ℕ) (hb : b < B) :
      Seg μ7 (ctxA+6*b) [tScr,S,m,dst+m*m*b,1,rowsAt] := by
    intro c hc
    have hc' : c < 6 := by simpa using hc
    have hb6 : 6*b+6 ≤ 6*B := by omega
    rw [hKeep7 _ (Or.inr (Or.inl (by omega))),hCtx6 b hb c hc']
    interval_cases c <;> simp [pcTabCtxVal]
  have hMaskData (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < 1) (j : Fin m) :
      μ7 (maskAt+j.val) = walshLocatorBitWord
        (decide ((binaryLocatorIndex m k (Q b)) (.inl j) ∈
          (fun _ => (Finset.univ : Finset (Fin (m+k)))) r)) := by
    have hj := j.isLt
    rw [hKeep7 _ (Or.inr (Or.inr ⟨by omega,by omega⟩)),hF6 _ (Or.inl (by omega)),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    have h3 := hOne3 j.val (by simpa using hj)
    simp only [List.getElem_replicate] at h3
    simp [h3,walshLocatorBitWord]
  have hRecords (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < 1) :
      Seg μ7 (rowsAt+2*r) [maskAt,((m/2 : ℕ) : ℤ)] := by
    have hr0 : r = 0 := by omega
    subst hr0
    intro c hc
    have hc' : c < 2 := by simpa using hc
    rw [hKeep7 _ (Or.inr (Or.inr ⟨by omega,by omega⟩)),hF6 _ (Or.inl (by omega))]
    interval_cases c <;> simp
  have hA2 : ((2^m : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hWord
  have hMatRoom (b : ℕ) (hb : b < B) : dst+m*m*b+m*m ≤ lim.space := by
    have := Nat.mul_le_mul_left (m*m) (Nat.succ_le_of_lt (lt_of_lt_of_le hb hB))
    rw [Nat.mul_succ] at this
    omega
  have hMatIn (b : ℕ) (hb : b < B) : dst+m*m*b+m*m ≤ S+pcTabLen m k cap := by
    have := Nat.mul_le_mul_left (m*m) (Nat.succ_le_of_lt (lt_of_lt_of_le hb hB))
    rw [Nat.mul_succ] at this
    omega
  have hKeepT : ∀ base len, (base = S ∧ len = m) ∨ (base = ctxA ∧ len = 6*B) ∨
      (∃ b < B, (base = dst+m*m*b ∧ len = m*m) ∨ (base = rowsAt ∧ len = 2*1) ∨
        ∃ r < 1, base = maskAt ∧ len = m) →
      Apart tab (2^m*B) base len ∧ Apart tScr m base len := by
    intro base len h
    simp only [Apart]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨b,hb,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨r,hr,rfl,rfl⟩⟩
    · omega
    · omega
    · have := hMatRoom b hb
      omega
    · omega
    · omega
  have hR17 : r1 ⊆ r7 := hR16.trans i7.keeps
  -- the tables
  cases h with | seq hT h =>
  obtain ⟨r8,i8,-⟩ := pcCall_init (R := fun _ => True)
    (vals := [(tab : ℤ),((2^m : ℕ) : ℤ),(B : ℤ),(ctxA : ℤ)])
    (by simp [Expr.val,Op.eval,frame,Function.update_apply]) t0
    (by simp [OracleNativeExpressionReads]) hT (by
      intro out' t' hRun
      obtain ⟨r',hTr⟩ := hTabInit (d := d+1) (μ := μ7)
        (tables := tab) (blocks := B) (contexts := ctxA) (scratch := tScr) (powers := S)
        (count := 1)
        G Q Bm (fun _ => Finset.univ) (fun _ => m/2) (fun b => dst+m*m*b) (fun _ => rowsAt)
        (fun _ _ => maskAt) t0 t1 t2 t4 t5 t3 t6 t7 t8 t9 t10 (by omega) hGood hRight
        (by omega) (by omega) (by simp only [Apart]; omega) (by omega) (by omega) hMatRoom
        (by intros; omega) (by intros; omega) hKeepT hPowData hMatrixData hCtxData hMaskData hRecords
        (fun _ _ => le_trans (by exact_mod_cast (show m/2 ≤ lim.space by omega)) hSpace) hSpace
        hA2 (by omega) (by omega) r7 out' t'
        (hReg r7 hR17 tab (2^m*B) le_rfl (by omega))
        (hReg r7 hR17 ctxA (6*B) (by omega) (by omega))
        (hReg r7 hR17 tScr m (by omega) (by omega))
        (hReg r7 hR17 S m (by omega) (by omega))
        (fun b hb => hReg r7 hR17 (dst+m*m*b) (m*m) (by omega) (hMatIn b hb))
        (fun b hb => hReg r7 hR17 rowsAt (2*1) (by omega) (by omega))
        (fun b hb r hr => hReg r7 hR17 maskAt m (by omega) (by omega)) hRun
      exact ⟨r',hTr,trivial⟩)
  obtain ⟨ret8,μ8,rfl⟩ := pcCall_shape hT
  cases h with | set hs0 =>
  refine ⟨r8,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 (.seq e9
    (.seq e10 (.seq e11 (.seq e12 (.seq i1 (.seq i2 (.seq i3 (.seq i4 (.seq i5 (.seq i5'
    (.seq i6 (.seq i7 (.seq i8 (.set hs0 trivial))))))))))))))))))))),?_⟩
  exact pcDenseSpan_mono hSpan1 (hR17.trans i8.keeps)

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-3: the tables phase

The phase body runs the layout prelude `pcLayoutPre` and then calls `pcTablesMainBody`. That
procedure fills the scratch region from `tabBase`, computes the inverses of the restricted left
locator matrices of the catalog blocks, and writes one acceptance table per block at `tabBase`.

The phase is proved from the two initialization statements `PCPackedInversesInit` and
`PCCatalogTablesInit` (`frontierPC_tables_of_init`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The library -/

/-- The main procedure's arguments `[mat,M,k,cat,tab,S,W,A,cap]`, read from the layout
registers. -/
def pcTablesArgExprs : List Expr :=
  [v 19,v 13,v 15,v 20,v 21,v 22,v 14,v 16,v 18]

/-- The phase body. -/
def pcTablesPhaseBody (b : ℕ) : Stmt :=
  .seq (pcLayoutPre (b+1)) (.call (b+6) pcTablesArgExprs 0)

/-- The phase library, phase body at `b`. -/
def pcTablesLib (b : ℕ) : Program :=
  [pcTablesPhaseBody b] ++ pcLayoutLib ++
    [pcTablesMainBody (b+7) (b+8) (b+9) (b+10) (b+11) (b+34),fillBody,walshFrequencyPowersBody,
      pcHalfBody,pcTabCtxBody] ++ pcInvLib (b+11) ++ pcTabLib (b+34)

/-! ## Time -/

theorem pcQuint_le (M : ℕ) : (M+1)^5 ≤ 32*4^M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rcases (show M < 3 ∨ 3 ≤ M by omega) with hM | hM
    · interval_cases M <;> norm_num
    · have h : (M+1+1)^5 ≤ 4*(M+1)^5 := by
        have h3 : 4 ≤ M+1 := by omega
        set a := M+1
        nlinarith [Nat.zero_le (a*a),Nat.zero_le (a*a*a),Nat.zero_le (a*a*a*a),
          Nat.mul_le_mul_left (a*a*a*a) h3]
      have h4 : 4^(M+1) = 4*4^M := by rw [pow_succ]; ring
      rw [h4]
      omega

theorem pcSq_le_four_pow (M : ℕ) : M*M ≤ 4^M := by
  have h : M ≤ 2^M := (Nat.lt_two_pow_self).le
  calc M*M ≤ 2^M*2^M := Nat.mul_le_mul h h
    _ = 4^M := by rw [← mul_pow]; norm_num

/-- Everything but the table loop is bounded by `2^30·2^(11M)·4^M`. -/
theorem pcTablesMainTime_le {M K c B : ℕ} (hW : M+K ≤ 11*M) (hc : c ≤ 2^(11*M)) (hB : B ≤ c) :
    pcTablesMainTime M K c B ≤ 2^30*(4^M*2^(11*M))+pcTabTablesTime M B := by
  have hInv := oracleLightPhysicalRegionalInverseClock_le (M := M) (blocks := B) (L := M+1)
    (by omega) le_rfl
  dsimp only at hInv
  obtain ⟨I,hI⟩ : ∃ I, I = B*(M*(M*(copyTime (M*M)+65*M+selectorGoodBinaryDeterminantTime M+120+60)+
    80)+90)+40 := ⟨_,rfl⟩
  rw [← hI] at hInv
  have e : pcTablesMainTime M K c B = fillTime (2^M*c+pcTabLen M K c)+30*(M+K)+fillTime M+20*M+
      100*B+(B*(walshPackedMaskLocatorTime M K+65)+25+((B*(selectorGoodRestrictionTime M+65)+40)+
        I+45)+60)+pcTabTablesTime M B+1000 := by rw [hI]; rfl
  rw [e]
  unfold pcTabLen walshPackedMaskLocatorTime walshPackedSelectorBitsTime walshMaskLocatorListsTime
    selectorGoodRestrictionTime selectorGoodRestrictionRowTime
  simp only [fillTime]
  set F := 4^M
  set Cp := 2^(11*M)
  have hQ := pcQuint_le M
  have hMM := pcSq_le_four_pow M
  have hAF : 2^M ≤ F := Nat.pow_le_pow_left (by norm_num) M
  have hMF : M ≤ F := (Nat.lt_two_pow_self).le.trans hAF
  have hF1 : 1 ≤ F := Nat.one_le_pow _ _ (by norm_num)
  have hC1 : 1 ≤ Cp := Nat.one_le_pow _ _ (by norm_num)
  set Z := F*Cp with hZ
  have hBC : B ≤ Cp := hB.trans hc
  have z1 : 2^M*c ≤ Z := Nat.mul_le_mul hAF hc
  have z2 : M*c ≤ Z := Nat.mul_le_mul hMF hc
  have z3 : K*c ≤ 11*Z := by
    have : K*c ≤ (11*F)*Cp := Nat.mul_le_mul (by omega) hc
    rw [hZ]; linarith
  have z4 : M*M*c ≤ Z := Nat.mul_le_mul hMM hc
  have z5 : c ≤ Z := hc.trans (Nat.le_mul_of_pos_left _ hF1)
  have z6 : B ≤ Z := hBC.trans (Nat.le_mul_of_pos_left _ hF1)
  have z7 : M*B ≤ Z := Nat.mul_le_mul hMF hBC
  have z8 : K*B ≤ 11*Z := by
    have : K*B ≤ (11*F)*Cp := Nat.mul_le_mul (by omega) hBC
    rw [hZ]; linarith
  have z9 : M*M*B ≤ Z := Nat.mul_le_mul hMM hBC
  have z10 : I ≤ 76800*Z := by
    have h1 : (B+1)*(M+1)^5 ≤ (2*Cp)*(32*F) := Nat.mul_le_mul (by omega) hQ
    rw [hZ]; linarith
  have z11 : M ≤ Z := hMF.trans (Nat.le_mul_of_pos_right _ hC1)
  have z12 : K ≤ 11*Z := by omega
  have z13 : 1 ≤ Z := Nat.mul_le_mul hF1 hC1
  have z14 : M*M ≤ Z := hMM.trans (Nat.le_mul_of_pos_right _ hC1)
  linarith

/-- The tables phase's time constant. -/
abbrev pcTablesC : ℕ := 2^48

/-! ## Space -/

/-- Cells used by the phase above `ptr`. -/
theorem pcTablesCells_le {n M k L1 : ℕ} (hL : L1 ≤ n+1) (hW : M+k ≤ 11*M) (h4M : 4^M ≤ 2*n)
    (h2W : 2^(M+k) ≤ (2*n)^4) :
    18*L1+(M+k)*(M+k)+1+(M+k).choose M+2^M*(M+k).choose M+
      pcTabLen M k ((M+k).choose M) ≤ 2^20*(n+1)^5 := by
  unfold pcTabLen
  set W := M+k
  set C := W.choose M
  have hC : C ≤ 16*n^4 := (Nat.choose_le_two_pow _ _).trans (h2W.trans_eq (by ring))
  have hA : 2^M ≤ 2*n := (Nat.pow_le_pow_left (by norm_num) M).trans h4M
  have hM : M ≤ 2*n := (Nat.lt_two_pow_self).le.trans hA
  have hMM : M*M ≤ 2*n := (pcSq_le_four_pow M).trans h4M
  have hWn : W ≤ 22*n := by omega
  have hWW : W*W ≤ 484*(n*n) := by nlinarith
  have hAC : 2^M*C ≤ 32*n^5 := by
    calc 2^M*C ≤ (2*n)*(16*n^4) := Nat.mul_le_mul hA hC
      _ = 32*n^5 := by ring
  have hWC : W*C ≤ 352*n^5 := by
    calc W*C ≤ (22*n)*(16*n^4) := Nat.mul_le_mul hWn hC
      _ = 352*n^5 := by ring
  have hMMC : M*M*C ≤ 32*n^5 := by
    calc M*M*C ≤ (2*n)*(16*n^4) := Nat.mul_le_mul hMM hC
      _ = 32*n^5 := by ring
  set N := n+1
  have hn1 : n ≤ N^5 := by
    have : N ≤ N^5 := Nat.le_self_pow (by norm_num) N
    omega
  have hn2 : n*n ≤ N^5 := by
    have : n*n ≤ N^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
    exact this.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn4 : n^4 ≤ N^5 :=
    (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hn5 : n^5 ≤ N^5 := Nat.pow_le_pow_left (by omega) 5
  have hN : 1 ≤ N^5 := Nat.one_le_pow _ _ (by omega)
  omega


/-! ## The phase -/

set_option maxHeartbeats 4000000 in
theorem pcTables_spec (hInvI : PCPackedInversesInit) (hTabI : PCCatalogTablesInit)
    (base : ℕ) (P : Program) (hInst : Installed P base (pcTablesLib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (_hptr : freeBase x hp fr ≤ ptr)
    (hNeed : (pcCatalogNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hPre : PCLocatorsReady x hp ptr mem live ∧ PCCatalogReady x hp ptr mem live) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime pcTablesC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        PCTablesReady x hp ptr out.mem live' ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < pcTabBase x hp ptr)) → out.mem z = mem z := by
  -- code
  obtain ⟨hI1,hITab⟩ := frontierP_installed_append hInst
  obtain ⟨hI2,hIInv⟩ := frontierP_installed_append hI1
  obtain ⟨hI3,hIMain⟩ := frontierP_installed_append hI2
  obtain ⟨hI4,hILay⟩ := frontierP_installed_append hI3
  have hBody : P[base+0]? = some (pcTablesPhaseBody base) := by simpa using hI4 0 (by simp)
  have hLay : Installed P (base+1) pcLayoutLib := by simpa using hILay
  have hM (i : ℕ) (hi : i < 5) := hIMain i (by simpa using hi)
  have hMainCode : P[base+6]? = some (pcTablesMainBody (base+7) (base+8) (base+9) (base+10)
      (base+11) (base+34)) := by simpa [pcLayoutLib] using hM 0 (by omega)
  have hFill : P[base+7]? = some fillBody := by simpa [pcLayoutLib] using hM 1 (by omega)
  have hPowCode : P[base+8]? = some walshFrequencyPowersBody := by
    simpa [pcLayoutLib] using hM 2 (by omega)
  have hHalfCode : P[base+9]? = some pcHalfBody := by simpa [pcLayoutLib] using hM 3 (by omega)
  have hCtxCode : P[base+10]? = some pcTabCtxBody := by simpa [pcLayoutLib] using hM 4 (by omega)
  have hInvLib : Installed P (base+11) (pcInvLib (base+11)) := by
    simpa [pcLayoutLib,Nat.add_assoc] using hIInv
  have hTabLib : Installed P (base+34) (pcTabLib (base+34)) := by
    simpa [pcLayoutLib,pcInvLib,Nat.add_assoc] using hITab
  refine ⟨_,hBody,?_⟩
  -- sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨_,hW11',_,h4M',h2W',_,h13',_⟩ := pcLayout_size x hp hn hs hIn.guard.2
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  have hW11 : M+K ≤ 11*M := hW11'
  have h4M : 4^M ≤ 2*x.n := h4M'
  have h2W : 2^(M+K) ≤ (2*x.n)^4 := h2W'
  have h13 : (2^M)^13 ≤ 65536*x.n^2 := h13'
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells : ptr+2^20*(x.n+1)^5 ≤ lim.space := by
    have := hNeed.cells
    simpa [pcCatalogNeed,hpn] using this
  have hDepthN : d+20 ≤ lim.depth := by simpa [pcCatalogNeed] using hNeed.depth
  have hSpace := hIn.space
  have hL1 : Nat.log 2 x.n+1 ≤ x.n+1 := by
    have := Nat.log_le_self 2 x.n
    omega
  have hCellsLe := pcTablesCells_le (M := M) (k := K) hL1 hW11 h4M h2W
  have hScrEq : pcScrBase x hp ptr =
      ptr+(18*(Nat.log 2 x.n+1)+(M+K)*(M+K)+1+(M+K).choose M+2^M*(M+K).choose M) := by
    simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase,pcRoom,pcW,pcCap,pcA]; ring
  have hRoom : pcScrBase x hp ptr+pcTabLen M K ((M+K).choose M) ≤ lim.space := by
    rw [hScrEq]
    omega
  have hScrRoom : pcScrBase x hp ptr ≤ lim.space := by omega
  have hWordBig : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  have hTwo : (2 : ℤ) ≤ 2*x.n := by have : (1 : ℤ) ≤ x.n := by exact_mod_cast hn
                                    omega
  have hPowW : ((2^(M+K) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((2^(M+K) : ℕ) : ℤ) ≤ (2*x.n : ℤ)^4 := by exact_mod_cast h2W
    have h2 : (2*x.n : ℤ)^4 ≤ (2*x.n : ℤ)^132 := pow_le_pow_right₀ (by omega) (by norm_num)
    omega
  have hSmall : (18 : ℤ) ≤ lim.word := by
    have h1 : (2 : ℤ)^132 ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) hTwo 132
    have h2 : (18 : ℤ) ≤ 2^132 := by norm_num
    omega
  -- the catalog
  have hLenB : (selectorGoodCatalogPrefix (selectorGoodLocatorTag (pcΓ x hp))
      ((M+K).choose M)).length = pcB x hp := selectorGoodLocatorCatalog_card _
  have hBcap : pcB x hp ≤ (M+K).choose M := by
    rw [← hLenB,selectorGoodCatalogPrefix_length]
    exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
  obtain ⟨⟨hΓ,_,hMatLive0⟩,hCount,⟨blockAt,hAt,_⟩,hCatLive0⟩ := hPre
  -- the prelude
  obtain ⟨loc',t1,live1,ht1,hT1,hRegs⟩ := pcLayoutPre_exec (d := d) hn hLay hIn
    (loc := frame (coverArgVals x hp fr ptr)) (fun _ _ => rfl) hScrRoom (by omega)
  obtain ⟨_,h13r,h14r,h15r,h16r,_,h18r,h19r,h20r,h21r,h22r⟩ := hRegs
  -- the main call
  set mat := pcMatBase x ptr
  set cat := pcCatBase x hp ptr
  set tab := pcTabBase x hp ptr
  set S := pcScrBase x hp ptr
  set cap := (M+K).choose M
  set B := pcB x hp
  have hMatCat : mat+M*(M+K) ≤ cat := by
    have : M*(M+K) ≤ (M+K)*(M+K) := Nat.mul_le_mul_right _ (by omega)
    change mat+M*(M+K) ≤ mat+(M+K)*(M+K)
    omega
  have hCatTab : cat+1+cap ≤ tab := le_rfl
  have hTabS : tab+2^M*cap = S := rfl
  have hMatLive : oracleLightDenseSpan live mat (M*(M+K) : ℕ) := by
    have h0 : oracleLightDenseSpan live (mat : ℕ) ((M+K)*(M+K) : ℕ) := by
      push_cast
      exact hMatLive0
    exact pcDenseSpan_sub h0 le_rfl (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hCatLive : oracleLightDenseSpan live cat (1+B : ℕ) := by
    push_cast
    exact hCatLive0
  have hMask : ∀ b < B, mem (cat+1+b) =
      ((walshWordIndex (M+K) (fun j => decide (j ∈ (blockAt b).val))).val : ℤ) := by
    intro b hb
    rw [(hAt b hb).2]
    rfl
  have hGood : ∀ b < B, goodRestriction (binaryLocatorIndex M K (blockAt b)) (pcΓ x hp).1 = true :=
    fun b hb => pcGoodRestriction_of_good (pcΓ x hp) (blockAt b) (Finset.mem_filter.mp (hAt b hb).1).2
  have hv : pcTablesArgExprs.map (·.val ⟨loc',mem⟩) =
      [(mat : ℤ),(M : ℤ),(K : ℤ),(cat : ℤ),(tab : ℤ),(S : ℤ),((M+K : ℕ) : ℤ),((2^M : ℕ) : ℤ),
        (cap : ℤ)] := by
    simp only [pcTablesArgExprs,List.map_cons,List.map_nil,Expr.val,h19r,h13r,h15r,h20r,h21r,h22r,
      h14r,h16r,h18r]
    rfl
  have hArgs : ∀ e ∈ pcTablesArgExprs, e.Safe lim ⟨loc',mem⟩ ∧ oracleNativeRegisterExpr e = true := by
    intro e he
    simp only [pcTablesArgExprs,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨trivial,rfl⟩
  have hMeets := pcTablesMain_meets (d := d+1) (μ := mem) (pcΓ x hp).1 blockAt hMainCode hFill
    hPowCode hHalfCode hCtxCode hInvLib hTabLib (by omega) hSpace hSmall hPowW hMatCat hCatTab hTabS
    hRoom hBcap hΓ hCount hMask hGood
  obtain ⟨body',hb',σ',c,hExec,hc,hTab,hKeep⟩ := hMeets
  rw [hMainCode,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨final,hTm,hSpan⟩ := pcTablesMain_initialized hInvI hTabI (d := d+1) (pcΓ x hp).1 blockAt
    hFill hPowCode hHalfCode hCtxCode hInvLib hTabLib (by omega) hSpace hSmall hPowW hMatCat hCatTab
    hTabS hRoom hBcap hΓ hCount hMask hGood (pcDenseSpan_mono hMatLive hT1.keeps)
    (pcDenseSpan_mono hCatLive hT1.keeps) hExec
  have hCall := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d)
    (σ := ⟨loc',mem⟩) (x := 0) (r := live1) (args := pcTablesArgExprs)
    (fun e he => (hArgs e he).1) (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _)
    hMainCode (by omega) (by rw [hv]; exact hTm)
  have hCost : (pcTablesArgExprs.map Expr.cost).sum = 9 := rfl
  rw [hCost] at hCall
  have hTabPtr : ptr ≤ tab := by
    simp only [tab,pcTabBase,pcCatBase,pcMatBase]
    omega
  refine ⟨_,_,final,?_,.seq hT1 hCall,?_,?_⟩
  · -- clock
    have hCap11 : cap ≤ 2^(11*M) :=
      (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hW11)
    have hMainT := pcTablesMainTime_le hW11 hCap11 hBcap
    have hsp0 : 0 < x.s*x.p := Nat.mul_pos (by omega) hp
    have hPl := oracleLightPhysicalRegionalPlannerClock_le (n := x.n) (s := x.s) (p := x.p)
      (k := K) (blocks := B) (regions := 1) (rounds := 0) (R := 1) (K := 0) hsp0 hIn.guard.2.2
      hW11 (hBcap.trans (Nat.choose_le_two_pow _ _)) le_rfl (Nat.zero_le _)
    dsimp only at hPl
    rw [show Nat.clog 4 (x.s*x.p) = M from rfl] at hPl
    have hTT : pcTabTablesTime M B ≤
        65536*(1240+185*1+1000*(0+1))*x.n^2*(Nat.log 2 x.n+1)^2 := by
      refine le_trans ?_ hPl
      exact Nat.le_add_right_of_le (Nat.le_add_right_of_le (Nat.le_add_right _ _))
    have hPow : 4^M*2^(11*M) = (2^M)^13 := by
      rw [show (4 : ℕ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_mul]; ring_nf
    have hZ : 4^M*2^(11*M) ≤ 65536*x.n^2 := hPow ▸ h13
    have hX : x.n^2 ≤ x.n^2*(Nat.log 2 x.n+1)^2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [cheapTime,hpn] at ht1 ⊢
    have hY1 : 2^30*(4^M*2^(11*M)) ≤ 2^46*(x.n^2*(Nat.log 2 x.n+1)^2) :=
      calc 2^30*(4^M*2^(11*M)) ≤ 2^30*(65536*x.n^2) := Nat.mul_le_mul_left _ hZ
        _ = 2^46*x.n^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hX
    have hTT' : pcTabTablesTime M B ≤ 2^28*(x.n^2*(Nat.log 2 x.n+1)^2) :=
      hTT.trans (calc 65536*(1240+185*1+1000*(0+1))*x.n^2*(Nat.log 2 x.n+1)^2
          = (65536*(1240+185*1+1000*(0+1)))*(x.n^2*(Nat.log 2 x.n+1)^2) := by ring
        _ ≤ 2^28*(x.n^2*(Nat.log 2 x.n+1)^2) := Nat.mul_le_mul_right _ (by norm_num))
    have hc' : c ≤ 2^30*(4^M*2^(11*M)) + pcTabTablesTime M B := hc.trans hMainT
    exact pcClockClose (e := 0) (N := x.n^2*(Nat.log 2 x.n+1)^2) (B := 2^46+2^28) (k := 9+2) ht1
      (by omega) le_rfl (by norm_num [pcLayoutC, pcTablesC])
  · -- the tables
    refine ⟨fun j hj Q' hQ' w => ?_,?_⟩
    · change σ'.mem (cat+1+j) = _ at hQ'
      change σ'.mem (tab+2^M*j+(walshWordIndex M w).val) = _
      have hj' : blockAt j = Q' := by
        have h1 : σ'.mem (cat+1+j) = mem (cat+1+j) := hKeep _ (by omega)
        have h2 := (hAt j hj).2
        apply selectorPhysicalGoodMask.injective
        have h3 : ((selectorPhysicalGoodMask (blockAt j) : ℕ) : ℤ) =
            ((selectorPhysicalGoodMask Q' : ℕ) : ℤ) := by rw [← h2,← h1]; exact hQ'
        exact_mod_cast h3
      subst hj'
      rw [hTab j hj w]
      simp only [pcAccept,Finset.range_one]
    · have h := pcDenseSpan_sub (len' := 2^M*B) hSpan le_rfl
        (Nat.add_le_add_left ((Nat.mul_le_mul_left (2^M) hBcap).trans (Nat.le_add_right _ _)) _)
      push_cast at h ⊢
      exact h
  · -- frame
    intro z hz
    change σ'.mem z = mem z
    apply hKeep
    omega

/-- (P-cover-3) The tables phase, from the two initialization statements. -/
def pcTablesPhase (hInv : PCPackedInversesInit) (hTab : PCCatalogTablesInit) : TablesPhase where
  lib := pcTablesLib
  entry := 0
  C := pcTablesC
  need := pcCatalogNeed
  need_poly := pcCatalogNeed_poly
  spec := fun base P hInst lim d x _ hp hn source mem live fr ptr hIn hptr hNeed hPre =>
    pcTables_spec hInv hTab base P hInst lim d x hp hn source mem live fr ptr hIn hptr hNeed hPre

theorem frontierPC_tables_of_init (hInv : PCPackedInversesInit) (hTab : PCCatalogTablesInit) :
    Nonempty TablesPhase :=
  ⟨pcTablesPhase hInv hTab⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! Closes `frontierPC_tables` from the tables phase and both init proofs. -/

namespace APSPResearch
namespace Frontier

theorem frontierPC_tables_done : stub_pi% @frontierPC_tables.stmt :=
  frontierPC_tables_of_init pcPackedInversesInit_proof pcCatalogTablesInit_proof

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-4 (greedy): the glue `frontierPC_greedy_of_init`

The phase body runs the layout prelude, reads the catalog count `B`, lays out its scratch at
`scrBase`:

| region   | base                 | size  |
|----------|----------------------|-------|
| powers   | `scr`                | `M`   |
| contexts | `scr+M`              | `3B`  |
| records  | `scr+M+3B`           | `2BA` |
| active   | `scr+M+3B+2BA`       | `BA`  |
| scores   | `scr+M+3B+3BA`       | `A`   |

It zero-fills that region, writes the powers, contexts and request records, fills the active
bitmap with `1`, runs the loaded greedy cover with output at `ptr` and `rounds = 3(2M+k+1)`,
and returns `min A rounds`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## The program -/

/-- Register setup after the prelude: `23 = B`, `24 = BA`, `25 = ctx`, `26 = records`,
`27 = active`, `28 = scores`, `29 = rounds`, `30 = scratch length`. -/
def pgRegsBody : Stmt :=
  .set 23 (.load (v 20)) ;;
  .set 24 (v 23 *' v 16) ;;
  .set 25 (v 22 +' v 13) ;;
  .set 26 (v 25 +' k 3 *' v 23) ;;
  .set 27 (v 26 +' k 2 *' v 24) ;;
  .set 28 (v 27 +' v 24) ;;
  .set 29 (k 3 *' (k 2 *' v 13 +' v 15 +' k 1)) ;;
  .set 30 (v 28 +' v 16 -' v 22)

/-- Zero the scratch, then write powers, contexts, records and the active bitmap. -/
def pgWritesBody (b : ℕ) : Stmt :=
  .call (b+5) [v 22,v 30,k 0] 31 ;;
  .call (b+6) [v 22,v 13] 31 ;;
  .call (b+7) [v 25,v 23,v 13,v 22,v 21,v 16] 31 ;;
  .call (b+8) [v 26,v 16,v 23,v 25,k 3] 31 ;;
  .call (b+5) [v 27,v 24,k 1] 31

/-- The cover and the returned length `min A rounds`. -/
def pgFinishBody (b : ℕ) : Stmt :=
  .call (b+10) [v 28,v 16,v 27,v 24,v 26,v 12,v 29] 31 ;;
  .ite (v 16 <' v 29) (.set 0 (v 16)) (.set 0 (v 29))

def pgMainBody (b : ℕ) : Stmt :=
  pcLayoutPre b ;; pgRegsBody ;; pgWritesBody b ;; pgFinishBody b

/-- The phase library, installed at `b`; the main body is entry `20`. -/
def pgLib (b : ℕ) : Program :=
  pcLayoutLib ++
  [fillBody,                                                   -- 5
   walshFrequencyPowersBody,                                   -- 6
   oracleLightPhysicalRegionalLookupContextsBody,              -- 7
   oracleLightPhysicalRegionalCatalogRequestsBody (b+9),       -- 8
   oracleLightPhysicalRegionalRequestRecordsBody,              -- 9
   oracleLightPhysicalRegionalCoverBody (b+11),                -- 10
   oracleLightPhysicalRegionalRoundBody (b+12) (b+13),         -- 11
   oracleLightPhysicalRegionalSelectBody (b+14) (b+16),        -- 12
   oracleLightPhysicalRegionalResidualBody (b+17),             -- 13
   walshTranslationTableBody (b+15),                           -- 14
   oracleLightPhysicalRegionalScoreBody (b+17),                -- 15
   oracleLightPhysicalRegionalBestBody,                        -- 16
   oracleLightPhysicalRegionalRequestTestBody (b+18),          -- 17
   oracleLightPhysicalRegionalTableTestBody (b+19),            -- 18
   walshMiddleXorBody,                                         -- 19
   pgMainBody b]                                               -- 20

/-! ## Helpers -/

theorem pg_call {lim : Limits} {P : Program} {d p x : ℕ} {body : Stmt} {args : List Expr}
    {σ : State} {vals : List ℤ} {T : ℕ} {Q : ℤ → (ℕ → ℤ) → Prop} {live : Set ℤ}
    {R : Set ℤ → Prop}
    (hCode : P[p]? = some body) (hDepth : d < lim.depth)
    (hArgs : ∀ e ∈ args, e.Safe lim σ ∧ oracleNativeRegisterExpr e = true)
    (hVals : args.map (·.val σ) = vals)
    (hM : Meets lim P p (d+1) vals σ.mem T Q)
    (hInit : ∀ out t, Exec lim P (d+1) body ⟨frame vals,σ.mem⟩ out t →
      ∃ r', OracleNativeInitializedExec lim P (d+1) body ⟨frame vals,σ.mem⟩ out t live r' ∧ R r') :
    ∃ (res : ℤ) (mem' : ℕ → ℤ) (t : ℕ) (live' : Set ℤ), t ≤ (args.map Expr.cost).sum+2+T ∧
      OracleNativeInitializedExec lim P d (.call p args x) σ
        ⟨Function.update σ.loc x res,mem'⟩ t live live' ∧ Q res mem' ∧ R live' := by
  obtain ⟨body',hb',out,t,hEx,ht,hQ⟩ := hM
  rw [hCode,Option.some.injEq] at hb'
  subst hb'
  obtain ⟨r',hI,hR⟩ := hInit out t hEx
  have hC := OracleNativeInitializedExec.call (x := x) (r := live) (σ := σ)
    (fun e he => (hArgs e he).1)
    (fun e he => oracleNativeRegisterExpr_reads (hArgs e he).2 _ _) hCode hDepth
    (by rw [hVals]; exact hI)
  exact ⟨out.loc 0,out.mem,_,r',by omega,hC,hQ,hR⟩

theorem pg_noHeap {lim : Limits} {P : Program} {d t : ℕ} {s : Stmt} {σ σ' : State}
    {allowed : ℕ → Bool} (h : Exec lim P d s σ σ' t)
    (hProc : ∀ p body, allowed p = true → P[p]? = some body →
      oracleNativeNoHeapReads allowed body = true)
    (hCode : oracleNativeNoHeapReads allowed s = true) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d s σ σ' t r r' ∧ True := by
  obtain ⟨r',h'⟩ := oracleNativeInitializedExec_of_noHeapReads h hProc hCode r
  exact ⟨r',h',trivial⟩

theorem pg_noHeap_powers :
    oracleNativeNoHeapReads (fun _ => false) walshFrequencyPowersBody = true := by decide

theorem pg_noHeap_ctx :
    oracleNativeNoHeapReads (fun _ => false) oracleLightPhysicalRegionalLookupContextsBody = true := by
  decide


theorem pg_noHeap_requests (q : ℕ) :
    oracleNativeNoHeapReads (fun p => decide (p = q))
      (oracleLightPhysicalRegionalCatalogRequestsBody q) = true := by
  simp [oracleNativeNoHeapReads,oracleLightPhysicalRegionalCatalogRequestsBody,Stmt.for,
    oracleNativeRegisterExpr,oracleNativeRegisterCond]


/-! ## Register setup -/

set_option maxHeartbeats 4000000 in
theorem pgRegs_exec {lim : Limits} {P : Program} {d : ℕ} {loc : ℕ → ℤ} {mem : ℕ → ℤ}
    {live : Set ℤ} {M outer A scr cat B count : ℕ}
    (h13 : loc 13 = M) (h15 : loc 15 = outer) (h16 : loc 16 = A) (h20 : loc 20 = cat)
    (h22 : loc 22 = scr) (hB : mem cat = B) (hLive : (cat : ℤ) ∈ live) (hCount : B*A = count)
    (hCat : cat < lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hRoom : scr+(M+3*B+3*count+A) ≤ lim.space) (hRounds : 3*(2*M+outer+1) ≤ lim.space) :
    ∃ (loc' : ℕ → ℤ) (t : ℕ), t ≤ 100 ∧
      OracleNativeInitializedExec lim P d pgRegsBody ⟨loc,mem⟩ ⟨loc',mem⟩ t live live ∧
      (∀ i < 23, loc' i = loc i) ∧ loc' 23 = B ∧ loc' 24 = count ∧
      loc' 25 = ((scr+M : ℕ) : ℤ) ∧ loc' 26 = ((scr+M+3*B : ℕ) : ℤ) ∧
      loc' 27 = ((scr+M+3*B+2*count : ℕ) : ℤ) ∧ loc' 28 = ((scr+M+3*B+3*count : ℕ) : ℤ) ∧
      loc' 29 = ((3*(2*M+outer+1) : ℕ) : ℤ) ∧ loc' 30 = ((M+3*B+3*count+A : ℕ) : ℤ) := by
  have hCountZ : (B : ℤ)*(A : ℤ) = (count : ℤ) := by exact_mod_cast hCount
  have hThree : (3 : ℤ) ≤ lim.word := by omega
  have hAbs : |(2 : ℤ)*M+outer+1| = 2*M+outer+1 := abs_of_nonneg (by positivity)
  have e1 : OracleNativeInitializedExec lim P d (.set 23 (.load (v 20))) ⟨loc,mem⟩
      ⟨Function.update loc 23 (B : ℤ),mem⟩ 3 live live := by
    have h := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 23)
      (e := .load (v 20)) (σ := ⟨loc,mem⟩) (r := live)
      (by simp [Expr.Safe,Limits.Addr,Expr.val,h20]; omega)
      (by simpa [OracleNativeExpressionReads,Expr.val,h20] using hLive)
    simpa [Expr.val,Expr.cost,h20,hB] using h
  set l1 := Function.update loc 23 (B : ℤ) with hl1
  clear_value l1
  have e2 := pc_regset (lim := lim) (P := P) (d := d) (x := 24) (live := live) (loc := l1)
    (mem := mem) (e := v 23 *' v 16) (val := (count : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,h16,abs_le,hCountZ]; (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,h16,hCountZ])
  set l2 := Function.update l1 24 (count : ℤ) with hl2
  clear_value l2
  have e3 := pc_regset (lim := lim) (P := P) (d := d) (x := 25) (live := live) (loc := l2)
    (mem := mem) (e := v 22 +' v 13) (val := ((scr+M : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,h22,h13,abs_le]; (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,h22,h13])
  set l3 := Function.update l2 25 ((scr+M : ℕ) : ℤ) with hl3
  clear_value l3
  have e4 := pc_regset (lim := lim) (P := P) (d := d) (x := 26) (live := live) (loc := l3)
    (mem := mem) (e := v 25 +' k 3 *' v 23) (val := ((scr+M+3*B : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,abs_le]; (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3]; try ring)
  set l4 := Function.update l3 26 ((scr+M+3*B : ℕ) : ℤ) with hl4
  clear_value l4
  have e5 := pc_regset (lim := lim) (P := P) (d := d) (x := 27) (live := live) (loc := l4)
    (mem := mem) (e := v 26 +' k 2 *' v 24) (val := ((scr+M+3*B+2*count : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,abs_le]; (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4])
  set l5 := Function.update l4 27 ((scr+M+3*B+2*count : ℕ) : ℤ) with hl5
  clear_value l5
  have e6 := pc_regset (lim := lim) (P := P) (d := d) (x := 28) (live := live) (loc := l5)
    (mem := mem) (e := v 27 +' v 24) (val := ((scr+M+3*B+3*count : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,abs_le]; (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5]; try ring)
  set l6 := Function.update l5 28 ((scr+M+3*B+3*count : ℕ) : ℤ) with hl6
  clear_value l6
  have e7 := pc_regset (lim := lim) (P := P) (d := d) (x := 29) (live := live) (loc := l6)
    (mem := mem) (e := k 3 *' (k 2 *' v 13 +' v 15 +' k 1)) (val := ((3*(2*M+outer+1) : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,h13,h15,abs_le,hAbs];
        (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,h13,h15])
  set l7 := Function.update l6 29 ((3*(2*M+outer+1) : ℕ) : ℤ) with hl7
  clear_value l7
  have e8 := pc_regset (lim := lim) (P := P) (d := d) (x := 30) (live := live) (loc := l7)
    (mem := mem) (e := v 28 +' v 16 -' v 22) (val := ((M+3*B+3*count+A : ℕ) : ℤ))
    (by simp [Expr.Safe,Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,h16,h22,abs_le];
        (try constructorm* _ ∧ _) <;> omega)
    (by decide) (by simp [Expr.val,Op.eval,hl1,hl2,hl3,hl4,hl5,hl6,hl7,h16,h22]; try ring)
  set l8 := Function.update l7 30 ((M+3*B+3*count+A : ℕ) : ℤ) with hl8
  clear_value l8
  refine ⟨l8,_,?_,.seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 e8)))))),?_⟩
  · simp only [Expr.cost]; norm_num
  · refine ⟨fun i hi => ?_,?_⟩
    · simp only [hl8,hl7,hl6,hl5,hl4,hl3,hl2,hl1,Function.update_apply]
      simp only [show i ≠ 30 by omega,show i ≠ 29 by omega,show i ≠ 28 by omega,
        show i ≠ 27 by omega,show i ≠ 26 by omega,show i ≠ 25 by omega,show i ≠ 24 by omega,
        show i ≠ 23 by omega,ite_false]
    all_goals simp only [hl8,hl7,hl6,hl5,hl4,hl3,hl2,hl1,Function.update_apply]
    all_goals norm_num

/-! ## The scratch writes -/

theorem pg_denseSpan_mono {r r' : Set ℤ} {base len : ℤ} (h : oracleLightDenseSpan r base len)
    (hr : r ⊆ r') : oracleLightDenseSpan r' base len :=
  fun i hi hl => hr (h i hi hl)

theorem pg_denseSpan_sub {r : Set ℤ} {base len base' len' : ℕ}
    (h : oracleLightDenseSpan r base len) (hb : base ≤ base') (hl : base'+len' ≤ base+len) :
    oracleLightDenseSpan r base' len' := by
  intro i hi hl'
  have := h (base'-base+i) (by omega) (by omega)
  convert this using 1
  omega

theorem pg_noHeap_records' (a : ℕ → Bool) :
    oracleNativeNoHeapReads a oracleLightPhysicalRegionalRequestRecordsBody = true := by
  simp [oracleNativeNoHeapReads,oracleLightPhysicalRegionalRequestRecordsBody,Stmt.for,
    oracleNativeRegisterExpr,oracleNativeRegisterCond]

set_option maxHeartbeats 8000000 in
theorem pgWrites_exec {lim : Limits} {P : Program} {d b : ℕ} {loc : ℕ → ℤ} {mem : ℕ → ℤ}
    {live : Set ℤ} {M scr tab B count : ℕ}
    (hFill : P[b+5]? = some fillBody) (hPow : P[b+6]? = some walshFrequencyPowersBody)
    (hCtx : P[b+7]? = some oracleLightPhysicalRegionalLookupContextsBody)
    (hReq : P[b+8]? = some (oracleLightPhysicalRegionalCatalogRequestsBody (b+9)))
    (hRec : P[b+9]? = some oracleLightPhysicalRegionalRequestRecordsBody)
    (hDepth : d+2 < lim.depth) (hCount : B*2^M = count)
    (h13 : loc 13 = M) (h16 : loc 16 = ((2^M : ℕ) : ℤ)) (h21 : loc 21 = tab) (h22 : loc 22 = scr)
    (h23 : loc 23 = B) (h24 : loc 24 = count) (h25 : loc 25 = ((scr+M : ℕ) : ℤ))
    (h26 : loc 26 = ((scr+M+3*B : ℕ) : ℤ)) (h27 : loc 27 = ((scr+M+3*B+2*count : ℕ) : ℤ))
    (h30 : loc 30 = ((M+3*B+3*count+2^M : ℕ) : ℤ))
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hRoom : scr+(M+3*B+3*count+2^M) ≤ lim.space)
    (hTab : tab+2^M*B ≤ lim.space) (hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word)
    (hThree : (3 : ℤ) ≤ lim.word) :
    ∃ (res : ℤ) (mem' : ℕ → ℤ) (t : ℕ) (live' : Set ℤ),
      t ≤ 13*(M+3*B+3*count+2^M)+30*M+95*B+B*(65*2^M+90)+13*count+300 ∧
      OracleNativeInitializedExec lim P d (pgWritesBody b) ⟨loc,mem⟩
        ⟨Function.update loc 31 res,mem'⟩ t live live' ∧
      live ⊆ live' ∧ oracleLightDenseSpan live' scr (M+3*B+3*count+2^M) ∧
      (∀ z, (z < scr ∨ scr+(M+3*B+3*count+2^M) ≤ z) → mem' z = mem z) ∧
      (∀ j < M, mem' (scr+j) = ((2^j : ℕ) : ℤ)) ∧
      (∀ c < B, Seg mem' (scr+M+3*c) [(M : ℤ),(scr : ℤ),((tab+2^M*c : ℕ) : ℤ)]) ∧
      (∀ c < B, ∀ w : Fin M → Bool, Seg mem' (scr+M+3*B+2*(2^M*c+(walshWordIndex M w).val))
          [((walshWordIndex M w).val : ℤ),((scr+M+3*c : ℕ) : ℤ)]) ∧
      (∀ i < count, mem' (scr+M+3*B+2*count+i) = 1) := by
  have hPowFit : ((2^M : ℕ) : ℤ) ≤ lim.word := by push_cast at hStep ⊢; omega
  have hTwo : (2 : ℤ) ≤ lim.word := by omega
  set len := M+3*B+3*count+2^M with hlen
  have hSB : (scr : ℤ)+(len : ℤ) ≤ lim.space := by exact_mod_cast hRoom
  -- step 1: zero the scratch
  obtain ⟨r1,m1,t1,L1,ht1,e1,⟨hZ1,hF1⟩,hS1⟩ := pg_call (x := 31) (σ := ⟨loc,mem⟩) (live := live)
    (args := [v 22,v 30,k 0]) (vals := [(scr : ℤ),((len : ℕ) : ℤ),0])
    (R := fun r => oracleLightDenseSpan r scr len) hFill (by omega)
    (by intro e he; simp at he; rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,oracleNativeRegisterExpr] <;> omega)
    (by simp [Expr.val,h22,h30])
    (fill_meets (d := d+1) (μ := mem) (dst := scr) (n := len) (x := 0) hFill hSpace (by omega))
    (by
      intro out t hEx
      obtain ⟨r',hI,hW⟩ := oracleLightFill_initialized (r := live) hEx
      exact ⟨r',hI,fun i hi hl => by simpa [frame] using hW i hi (by simpa [frame] using hl)⟩)
  -- step 2: powers
  obtain ⟨r2,m2,t2,L2,ht2,e2,⟨_,hP2,hF2⟩,-⟩ := pg_call (x := 31)
    (σ := ⟨Function.update loc 31 r1,m1⟩) (live := L1) (args := [v 22,v 13])
    (vals := [(scr : ℤ),(M : ℤ)]) (R := fun _ => True) hPow (by omega)
    (by intro e he; simp at he; rcases he with rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,Function.update_apply,h22,h13])
    (walshFrequencyPowers_meets (d := d+1) (μ := m1) (dst := scr) (bits := M) hPow (by omega)
      hSpace hPowFit)
    (fun out t hEx => pg_noHeap hEx (allowed := fun _ => false) (by intro p body hp; simp at hp)
      pg_noHeap_powers L1)
  -- step 3: contexts
  obtain ⟨r3,m3,t3,L3,ht3,e3,⟨_,hC3,hF3⟩,-⟩ := pg_call (x := 31)
    (σ := ⟨Function.update (Function.update loc 31 r1) 31 r2,m2⟩) (live := L2)
    (args := [v 25,v 23,v 13,v 22,v 21,v 16])
    (vals := [((scr+M : ℕ) : ℤ),(B : ℤ),(M : ℤ),(scr : ℤ),(tab : ℤ),((2^M : ℕ) : ℤ)])
    (R := fun _ => True) hCtx (by omega)
    (by intro e he; simp at he
        rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr])
    (by simp [Expr.val,Function.update_apply,h25,h23,h13,h22,h21,h16])
    (oracleLightPhysicalRegionalLookupContexts_meets (d := d+1) (μ := m2) (dst := scr+M)
      (count := B) (M := M) (powers := scr) (tables := tab) hCtx (by omega) hTab hSpace
      (by omega) (by omega) hPowFit hThree)
    (fun out t hEx => pg_noHeap hEx (allowed := fun _ => false) (by intro p body hp; simp at hp)
      pg_noHeap_ctx L2)
  -- step 4: request records
  have hCount' : 2*2^M*B = 2*count := by rw [← hCount]; ring
  obtain ⟨r4,m4,t4,L4,ht4,e4,⟨_,hR4,hF4⟩,-⟩ := pg_call (x := 31)
    (σ := ⟨Function.update (Function.update (Function.update loc 31 r1) 31 r2) 31 r3,m3⟩)
    (live := L3) (args := [v 26,v 16,v 23,v 25,k 3])
    (vals := [((scr+M+3*B : ℕ) : ℤ),((2^M : ℕ) : ℤ),(B : ℤ),((scr+M : ℕ) : ℤ),((3 : ℕ) : ℤ)])
    (R := fun _ => True) hReq (by omega)
    (by intro e he; simp at he
        rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr] <;> omega)
    (by simp [Expr.val,Function.update_apply,h26,h16,h23,h25])
    (oracleLightPhysicalRegionalCatalogRequests_meets (d := d+1) (μ := m3) (dst := scr+M+3*B)
      (blocks := B) (M := M) (contexts := scr+M) (stride := 3) hReq hRec (by omega)
      (by rw [hCount']; omega) hSpace (by omega) hTwo hStep (by omega) (by push_cast; omega))
    (fun out t hEx => pg_noHeap hEx (allowed := fun p => decide (p = b+9))
      (by
        intro p body hp hc
        simp only [decide_eq_true_eq] at hp
        subst hp
        rw [hRec,Option.some.injEq] at hc
        subst hc
        exact pg_noHeap_records' _)
      (pg_noHeap_requests (b+9)) L3)
  -- step 5: the active bitmap
  obtain ⟨r5,m5,t5,L5,ht5,e5,⟨hS5,hF5⟩,-⟩ := pg_call (x := 31)
    (σ := ⟨Function.update (Function.update (Function.update (Function.update loc 31 r1) 31 r2)
      31 r3) 31 r4,m4⟩)
    (live := L4) (args := [v 27,v 24,k 1])
    (vals := [((scr+M+3*B+2*count : ℕ) : ℤ),((count : ℕ) : ℤ),1])
    (R := fun _ => True) hFill (by omega)
    (by intro e he; simp at he; rcases he with rfl|rfl|rfl <;>
          simp [Expr.Safe,oracleNativeRegisterExpr] <;> omega)
    (by simp [Expr.val,Function.update_apply,h27,h24])
    (fill_meets (d := d+1) (μ := m4) (dst := scr+M+3*B+2*count) (n := count) (x := 1) hFill hSpace
      (by omega))
    (by
      intro out t hEx
      obtain ⟨r',hI,-⟩ := oracleLightFill_initialized (r := L4) hEx
      exact ⟨r',hI,trivial⟩)
  have E := OracleNativeInitializedExec.seq e1 (.seq e2 (.seq e3 (.seq e4 e5)))
  simp only [Function.update_idem] at E
  have hK25 : L1 ⊆ L5 := e2.keeps.trans (e3.keeps.trans (e4.keeps.trans e5.keeps))
  refine ⟨r5,m5,_,L5,?_,E,e1.keeps.trans hK25,pg_denseSpan_mono hS1 hK25,?_,?_,?_,?_,?_⟩
  · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,fillTime] at ht1 ht5 ⊢
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost] at ht2 ht3 ht4
    omega
  · intro z hz
    rw [hF5 z (by unfold Outside; omega),hF4 z (by unfold Outside; omega),
      hF3 z (by unfold Outside; omega),hF2 z (by unfold Outside; omega),
      hF1 z (by unfold Outside; omega)]
  · intro j hj
    rw [hF5 _ (by unfold Outside; omega),hF4 _ (by unfold Outside; omega),
      hF3 _ (by unfold Outside; omega)]
    exact hP2 j hj
  · intro c hc i hi
    simp only [List.length_cons,List.length_nil] at hi
    have h3 : 3*c+3 ≤ 3*B := by omega
    rw [hF5 _ (by unfold Outside; omega),hF4 _ (by unfold Outside; omega)]
    have := hC3 c hc i (by simpa using hi)
    rw [this]
    interval_cases i <;> simp
  · intro c hc w i hi
    simp only [List.length_cons,List.length_nil] at hi
    have hw := (walshWordIndex M w).isLt
    have hcB : 2^M*(c+1) ≤ count := by
      rw [← hCount, mul_comm B]; exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hcB
    rw [hF5 _ (by unfold Outside; omega)]
    have := hR4 c hc w i (by simpa using hi)
    rw [this]
    interval_cases i <;> simp
  · intro i hi
    have := hS5 i (by simpa using hi)
    simpa using this


/-! ## The cover call and the returned length -/

theorem pgFinish_exec {lim : Limits} {P : Program} {d b : ℕ} {loc mem : ℕ → ℤ} {live : Set ℤ}
    {body : Stmt} {vals : List ℤ} {A rounds : ℕ} {out : State} {t : ℕ} {live' : Set ℤ}
    (hCode : P[b+10]? = some body) (hDepth : d < lim.depth)
    (h16 : loc 16 = A) (h29 : loc 29 = rounds)
    (hVals : [v 28,v 16,v 27,v 24,v 26,v 12,v 29].map (·.val ⟨loc,mem⟩) = vals)
    (hRun : OracleNativeInitializedExec lim P (d+1) body ⟨frame vals,mem⟩ out t live live') :
    ∃ (loc' : ℕ → ℤ) (t' : ℕ), t' ≤ t+20 ∧
      OracleNativeInitializedExec lim P d (pgFinishBody b) ⟨loc,mem⟩ ⟨loc',out.mem⟩ t' live live' ∧
      loc' 0 = ((min A rounds : ℕ) : ℤ) := by
  have hC := OracleNativeInitializedExec.call (x := 31) (r := live) (σ := ⟨loc,mem⟩)
    (args := [v 28,v 16,v 27,v 24,v 26,v 12,v 29])
    (fun e he => by simp at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
    (fun e he => by simp at he; rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial)
    hCode hDepth (by rw [hVals]; exact hRun)
  set l1 := Function.update loc 31 (out.loc 0) with hl1
  have h16' : l1 16 = A := by simp [hl1,h16]
  have h29' : l1 29 = rounds := by simp [hl1,h29]
  by_cases hlt : (A : ℤ) < rounds
  · have hS := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0) (e := v 16)
      (σ := ⟨l1,out.mem⟩) (r := live') trivial trivial
    have hI := OracleNativeInitializedExec.iteTrue (c := v 16 <' v 29) (s₂ := .set 0 (v 29))
      (by trivial) (by simpa [Cond.Holds,Expr.val,h16',h29'] using hlt) ⟨trivial,trivial⟩ hS
    refine ⟨_,_,?_,.seq hC hI,?_⟩
    · simp [Expr.cost,Cond.cost]; omega
    · simp only [Expr.val,Function.update_self,h16']
      have : A < rounds := by exact_mod_cast hlt
      rw [min_eq_left this.le]
  · have hS := OracleNativeInitializedExec.set (lim := lim) (P := P) (d := d) (x := 0) (e := v 29)
      (σ := ⟨l1,out.mem⟩) (r := live') trivial trivial
    have hI := OracleNativeInitializedExec.iteFalse (c := v 16 <' v 29) (s₁ := .set 0 (v 16))
      (by trivial) (by simpa [Cond.Holds,Expr.val,h16',h29'] using hlt) ⟨trivial,trivial⟩ hS
    refine ⟨_,_,?_,.seq hC hI,?_⟩
    · simp [Expr.cost,Cond.cost]; omega
    · simp only [Expr.val,Function.update_self,h29']
      have : rounds ≤ A := by exact_mod_cast not_lt.mp hlt
      rw [min_eq_right this]

/-! ## The cover run on the written scratch -/

set_option maxHeartbeats 4000000 in
theorem pgCover_run (hCov : PCCoverLoadedInitialized) {lim : Limits} {P : Program}
    {d base M K B count scr tab ptr rounds : ℕ} {mem3 : ℕ → ℤ} {L3 : Set ℤ}
    (Γ : Matrix (Fin M) (Fin (M+K)) (ZMod 2)) (blockAt : ℕ → WalshBandBlock M K)
    (cCover : P[base+10]? = some (oracleLightPhysicalRegionalCoverBody (base+11)))
    (cRound : P[base+11]? = some (oracleLightPhysicalRegionalRoundBody (base+12) (base+13)))
    (cSelect : P[base+12]? = some (oracleLightPhysicalRegionalSelectBody (base+14) (base+16)))
    (cResidual : P[base+13]? = some (oracleLightPhysicalRegionalResidualBody (base+17)))
    (cScores : P[base+14]? = some (walshTranslationTableBody (base+15)))
    (cScore : P[base+15]? = some (oracleLightPhysicalRegionalScoreBody (base+17)))
    (cBest : P[base+16]? = some oracleLightPhysicalRegionalBestBody)
    (cTest : P[base+17]? = some (oracleLightPhysicalRegionalRequestTestBody (base+18)))
    (cTable : P[base+18]? = some (oracleLightPhysicalRegionalTableTestBody (base+19)))
    (cXor : P[base+19]? = some walshMiddleXorBody)
    (hDepth : d+7 < lim.depth) (hM1 : 1 ≤ M) (hCnt : B*2^M = count) (hRounds : rounds = 3*(2*M+K+1))
    (hPtrTab : ptr+rounds ≤ tab) (hTabScr : tab+2^M*B ≤ scr)
    (hRoom : scr+(M+3*B+3*count+2^M) ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : (3 : ℤ) ≤ lim.word) (hBW : B ≤ 2^(M+K))
    (hPow3 : ∀ j < M, mem3 (scr+j) = ((2^j : ℕ) : ℤ))
    (hCtx3 : ∀ c < B, Seg mem3 (scr+M+3*c) [(M : ℤ),(scr : ℤ),((tab+2^M*c : ℕ) : ℤ)])
    (hReq3 : ∀ c < B, ∀ w : Fin M → Bool,
      Seg mem3 (scr+M+3*B+2*(2^M*c+(walshWordIndex M w).val))
        [((walshWordIndex M w).val : ℤ),((scr+M+3*c : ℕ) : ℤ)])
    (hAct3 : ∀ i < count, mem3 (scr+M+3*B+2*count+i) = 1)
    (hTabData : ∀ j < B, ∀ w : Fin M → Bool, mem3 (tab+2^M*j+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (blockAt j) ({0} : Finset ℕ)
        (fun _ => Finset.univ) (fun _ => M/2) (walshVectorEquiv M w) 0))
    (hGood : ∀ j < B, goodRestriction (binaryLocatorIndex M K (blockAt j)) Γ = true)
    (hSpan3 : oracleLightDenseSpan L3 scr ((M+3*B+3*count+2^M : ℕ) : ℤ))
    (hTabLive : ∀ j, tab ≤ j → j < tab+2^M*B → ((j : ℕ) : ℤ) ∈ L3) :
    ∃ (out : State) (t : ℕ) (L4 : Set ℤ),
      t ≤ rounds*((2^M*(count*(80*M+200)+105)+100+(count*(80*M+205)+25)+40)+40)+25 ∧
      OracleNativeInitializedExec lim P (d+1) (oracleLightPhysicalRegionalCoverBody (base+11))
        ⟨frame [((scr+M+3*B+3*count : ℕ) : ℤ),((2^M : ℕ) : ℤ),((scr+M+3*B+2*count : ℕ) : ℤ),
          ((count : ℕ) : ℤ),((scr+M+3*B : ℕ) : ℤ),((ptr : ℕ) : ℤ),((rounds : ℕ) : ℤ)],mem3⟩
        out t L3 L4 ∧
      oracleLightDenseSpan L4 ptr (min (2^M) rounds) ∧
      ∃ shifts : List ℕ, shifts.length = min (2^M) rounds ∧
        (∀ i : Fin shifts.length, out.mem (ptr+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < 2^M) ∧
        (∀ j < B, ∀ q : Fin M → Bool, ∃ t ∈ shifts,
          walshRegionalTranslationGood Γ (blockAt j) ({0} : Finset ℕ) (fun _ => Finset.univ)
            (fun _ => M/2) (walshVectorEquiv M q) (oracleLightPhysicalRegionalDecodeShift M t) = true) ∧
        ∀ z, (z < ptr ∨ (ptr+rounds ≤ z ∧ z < scr)) → out.mem z = mem3 z := by
  set len := M+3*B+3*count+2^M with hlen
  have hApos : 0 < 2^M := by positivity
  have hDiv : ∀ i < count, i/2^M < B := fun i hi =>
    (Nat.div_lt_iff_lt_mul hApos).mpr (hCnt ▸ hi)
  have hDivA : ∀ i < count, 2^M*(i/2^M)+2^M ≤ 2^M*B := fun i hi => by
    have := Nat.mul_le_mul_left (2^M) (hDiv i hi)
    rw [Nat.mul_succ] at this
    exact this
  have hCountAB : count = 2^M*B := by rw [← hCnt,mul_comm]
  have hInScr : ∀ j, scr ≤ j → j < scr+len → ((j : ℕ) : ℤ) ∈ L3 := fun j h1 h2 => by
    have := pg_denseSpan_sub (base' := j) (len' := 1) hSpan3 h1 (by omega) 0 le_rfl (by norm_num)
    simpa using this
  have hVolEq : 2^M ⌈/⌉ 2 = 2^(M-1) := by
    obtain ⟨m,hm⟩ : ∃ m, M = m+1 := ⟨M-1,by omega⟩
    rw [hm,Nat.add_sub_cancel,Nat.ceilDiv_eq_add_pred_div,pow_succ]
    omega
  have hRoundsEq : rounds = translationCoverRounds (2^M) (2^(M-1)) (2*M+K+1) := by
    obtain ⟨m,hm⟩ : ∃ m, M = m+1 := ⟨M-1,by omega⟩
    have h2 : 2^M/2^(M-1) = 2 := by
      rw [hm,Nat.add_sub_cancel,pow_succ]
      exact Nat.mul_div_cancel_left 2 (by positivity)
    rw [translationCoverRounds,h2,hRounds]
  have hCountLt : count < 2^(2*M+K+1) := by
    calc count = B*2^M := hCnt.symm
      _ ≤ 2^(M+K)*2^M := Nat.mul_le_mul_right _ hBW
      _ = 2^(2*M+K) := by rw [← pow_add]; congr 1; omega
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hCover := hCov (d := d+1) (entry := base+10) (pRound := base+11) (pSelect := base+12)
    (pResidual := base+13) (pScores := base+14) (pScore := base+15) (pBest := base+16)
    (pTest := base+17) (pTable := base+18) (pXor := base+19) (M := M) (k := K)
    (dst := scr+M+3*B+3*count) (active := scr+M+3*B+2*count) (count := count)
    (records := scr+M+3*B) (output := ptr) (rounds := rounds) (powers := scr)
    (volume := 2^(M-1)) (bits := 2*M+K+1) (lim := lim) (P := P) (μ := mem3)
    Γ (fun i => blockAt (i/2^M))
    (fun i => (walshWordIndex M).symm ⟨i % 2^M,Nat.mod_lt _ hApos⟩)
    ({0} : Finset ℕ) (fun _ => Finset.univ) (fun _ => M/2) (fun _ => true)
    (fun i => scr+M+3*(i/2^M)) (fun i => tab+2^M*(i/2^M))
    cCover cRound cSelect cResidual cScores cScore cBest cTest cTable cXor (by omega)
    (by omega) (by omega) (by omega) hSpace hThree (by omega)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
    (fun i hi => by rw [hAct3 i hi]; simp [walshLocatorBitWord])
    (by omega) (fun i hi => by have := hDiv i hi; omega)
    (fun i hi => by have := hDivA i hi; omega)
    (by
      intro j hj
      simp only [Finset.mem_union,Finset.mem_image,Finset.mem_range,Finset.mem_biUnion] at hj
      rcases hj with ((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨i,hi,(⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)⟩)
      · refine ⟨?_,?_,?_⟩ <;> unfold Outside <;> omega
      · refine ⟨?_,?_,?_⟩ <;> unfold Outside <;> omega
      · have := hDiv i hi
        refine ⟨?_,?_,?_⟩ <;> unfold Outside <;> omega
      · have := hDivA i hi
        refine ⟨?_,?_,?_⟩ <;> unfold Outside <;> omega)
    hPow3 (fun i hi => hCtx3 _ (hDiv i hi))
    (by
      intro i hi
      have hw : (walshWordIndex M ((walshWordIndex M).symm ⟨i % 2^M,Nat.mod_lt _ hApos⟩)).val =
          i % 2^M := by simp
      have := hReq3 (i/2^M) (hDiv i hi) ((walshWordIndex M).symm ⟨i % 2^M,Nat.mod_lt _ hApos⟩)
      rw [hw,Nat.div_add_mod] at this
      rw [hw]
      exact this)
    (fun i hi w => hTabData (i/2^M) (hDiv i hi) w)
  obtain ⟨out,t,L4,ht,hE,hSpanOut,hRet,shifts,hLen,hVals,hCovr,hZero,hFrame⟩ :=
    hCover (by positivity) (Nat.pow_le_pow_right (by norm_num) (by omega)) hCountLt hRoundsEq
    (by
      intro i hi _
      have hj := hDiv i hi
      obtain ⟨-,-,hV,-⟩ := oracleLightPhysicalRegionalPacked_half Γ (blockAt (i/2^M))
        ({0} : Finset ℕ) (fun _ => Finset.univ) (fun _ => M/2)
        (walshVectorEquiv M ((walshWordIndex M).symm ⟨i % 2^M,Nat.mod_lt _ hApos⟩)) (hGood _ hj)
        (by intro r hr s hs hrs; simp at hr hs; omega)
        (by intro r _; simp [(blockAt (i/2^M)).property])
      simp only [Finset.card_singleton,pow_one,hVolEq] at hV
      refine hV.trans (le_of_eq (congrArg Finset.card (Finset.filter_congr (fun r _ => ?_))))
      simp [r.isLt])
    L3
    (by
      intro j hj
      simp only [Finset.mem_union,Finset.mem_image,Finset.mem_range,Finset.mem_biUnion] at hj
      rcases hj with ((⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)|⟨i,hi,(⟨a,ha,rfl⟩|⟨a,ha,rfl⟩)⟩)
      · exact hInScr _ (by omega) (by omega)
      · exact hInScr _ (by omega) (by omega)
      · have := hDiv i hi
        exact hInScr _ (by omega) (by omega)
      · have := hDivA i hi
        exact hTabLive _ (by omega) (by omega))
    (pg_denseSpan_sub hSpan3 (by omega) (by omega))
  refine ⟨out,t,L4,?_,hE,hSpanOut,shifts,hLen,hVals,?_,?_⟩
  · refine ht.trans (le_of_eq ?_)
    ring
  · intro j hj q
    have hq := (walshWordIndex M q).isLt
    have hjB : 2^M*(j+1) ≤ 2^M*B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hjB
    have hi : 2^M*j+(walshWordIndex M q).val < count := by omega
    obtain ⟨rank,hr,hT⟩ := hCovr _ hi rfl
    have hdiv : (2^M*j+(walshWordIndex M q).val)/2^M = j := by
      rw [Nat.mul_add_div hApos,Nat.div_eq_of_lt hq,Nat.add_zero]
    have hmod : (2^M*j+(walshWordIndex M q).val) % 2^M = (walshWordIndex M q).val := by
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hq]
    refine ⟨rank,hr,?_⟩
    convert hT using 3
    · rw [hdiv]
    · congr 1
      apply (walshWordIndex M).injective
      simp [hmod]
    · rfl
  · intro z hz
    exact hFrame z (by unfold Outside; omega) (by unfold Outside; omega) (by unfold Outside; omega)

/-! ## The phase -/

def pgNeed (pars : List ℕ) : Need := ⟨0,2^21*(parN pars)^2+2^21,8⟩

theorem pgNeed_poly : PolyNeedN pgNeed := by
  refine ⟨22,2,fun pars => ?_⟩
  have hn : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
  have hq : 1 ≤ (pars.map (·+1)).prod := by omega
  have h2 : (parN pars)^2 ≤ ((pars.map (·+1)).prod)^2 := Nat.pow_le_pow_left (by omega) 2
  have h1 : 1 ≤ ((pars.map (·+1)).prod)^2 := Nat.one_le_pow _ _ hq
  simp only [pgNeed,polyBound]
  refine ⟨Nat.zero_le _,?_,?_⟩
  · rw [show (2:ℕ)^22 = 2^21+2^21 by norm_num,Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.le_mul_of_pos_right _ h1)
  · calc 8 ≤ 2^22*1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ h1

abbrev pgC : ℕ := 2^32

theorem pg_code {P : Program} {base : ℕ} (hInst : Installed P base (pgLib base)) (i : ℕ)
    (hi : i < 21) : P[base+i]? = (pgLib base)[i]? := hInst i (by simp [pgLib,pcLayoutLib]; omega)

set_option maxHeartbeats 16000000 in
theorem pg_spec (hCov : PCCoverLoadedInitialized) (base : ℕ) (P : Program)
    (hInst : Installed P base (pgLib base)) (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (pgNeed (foldedScratchOracleTask.pars x)).Ok lim ptr d)
    (hPre : PCCatalogReady x hp ptr mem live ∧ PCTablesReady x hp ptr mem live) :
    ∃ body, P[base+20]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ),
        t ≤ cheapTime pgC (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        PCGreedyDone x hp ptr out.mem live' (out.loc 0) ∧
        ∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < pcScrBase x hp ptr)) → out.mem z = mem z := by
  -- code
  have hC : ∀ i (hi : i < 21), P[base+i]? = (pgLib base)[i]? := pg_code hInst
  have hInstL : Installed P base pcLayoutLib := fun i hi => by
    rw [hC i (by simp [pcLayoutLib] at hi; omega)]
    simp [pgLib,List.getElem?_append_left hi]
  have cMain : P[base+20]? = some (pgMainBody base) := by simpa [pgLib,pcLayoutLib] using hC 20 (by omega)
  have cFill : P[base+5]? = some fillBody := by simpa [pgLib,pcLayoutLib] using hC 5 (by omega)
  have cPow : P[base+6]? = some walshFrequencyPowersBody := by
    simpa [pgLib,pcLayoutLib] using hC 6 (by omega)
  have cCtx : P[base+7]? = some oracleLightPhysicalRegionalLookupContextsBody := by
    simpa [pgLib,pcLayoutLib] using hC 7 (by omega)
  have cReq : P[base+8]? = some (oracleLightPhysicalRegionalCatalogRequestsBody (base+9)) := by
    simpa [pgLib,pcLayoutLib] using hC 8 (by omega)
  have cRec : P[base+9]? = some oracleLightPhysicalRegionalRequestRecordsBody := by
    simpa [pgLib,pcLayoutLib] using hC 9 (by omega)
  have cCover : P[base+10]? = some (oracleLightPhysicalRegionalCoverBody (base+11)) := by
    simpa [pgLib,pcLayoutLib] using hC 10 (by omega)
  have cRound : P[base+11]? = some (oracleLightPhysicalRegionalRoundBody (base+12) (base+13)) := by
    simpa [pgLib,pcLayoutLib] using hC 11 (by omega)
  have cSelect : P[base+12]? = some (oracleLightPhysicalRegionalSelectBody (base+14) (base+16)) := by
    simpa [pgLib,pcLayoutLib] using hC 12 (by omega)
  have cResidual : P[base+13]? = some (oracleLightPhysicalRegionalResidualBody (base+17)) := by
    simpa [pgLib,pcLayoutLib] using hC 13 (by omega)
  have cScores : P[base+14]? = some (walshTranslationTableBody (base+15)) := by
    simpa [pgLib,pcLayoutLib] using hC 14 (by omega)
  have cScore : P[base+15]? = some (oracleLightPhysicalRegionalScoreBody (base+17)) := by
    simpa [pgLib,pcLayoutLib] using hC 15 (by omega)
  have cBest : P[base+16]? = some oracleLightPhysicalRegionalBestBody := by
    simpa [pgLib,pcLayoutLib] using hC 16 (by omega)
  have cTest : P[base+17]? = some (oracleLightPhysicalRegionalRequestTestBody (base+18)) := by
    simpa [pgLib,pcLayoutLib] using hC 17 (by omega)
  have cTable : P[base+18]? = some (oracleLightPhysicalRegionalTableTestBody (base+19)) := by
    simpa [pgLib,pcLayoutLib] using hC 18 (by omega)
  have cXor : P[base+19]? = some walshMiddleXorBody := by
    simpa [pgLib,pcLayoutLib] using hC 19 (by omega)
  refine ⟨_,cMain,?_⟩
  -- parameters and sizes
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hp1 : 1 < x.p := hIn.guard.1.2
  obtain ⟨hMid,hW11,hMW,h4M,h2W,hsp,h13,h2W'⟩ := pcLayout_size x hp hn hs hFit
  have hpn : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hCells := hNeed.cells
  have hDep := hNeed.depth
  have hSpace := hNeed.space
  simp only [pgNeed,hpn] at hCells hDep
  have hM1 : 1 ≤ mid x hp := by
    rw [pcMid_eq]
    exact Nat.clog_pos (by norm_num) (lt_of_lt_of_le hp1 (Nat.le_mul_of_pos_left _ hs))
  have hBcap : pcB x hp ≤ pcCap x hp := by
    have h := Finset.card_le_univ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    rw [Fintype.card_finset_len,Fintype.card_fin] at h
    exact h
  have hcap2 : pcCap x hp ≤ 2^pcW x hp := Nat.choose_le_two_pow _ _
  have hcap1 : 1 ≤ pcCap x hp := Nat.choose_pos hMW
  set M := mid x hp with hMdef
  set K := outer x hp with hKdef
  set W := pcW x hp with hWdef
  set cap := pcCap x hp with hcapdef
  set B := pcB x hp with hBdef
  set n := x.n with hndef
  set Lg := Nat.log 2 n+1 with hLgdef
  have hWMK : W = M+K := rfl
  have hLn : Lg ≤ n := by have := Nat.log_lt_self 2 hn.ne'; omega
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by norm_num) n
  have hMn : M ≤ n := by omega
  have hWW : W*W ≤ 121*n^2 := by
    have : W ≤ 11*n := by omega
    calc W*W ≤ (11*n)*(11*n) := Nat.mul_le_mul this this
      _ = 121*n^2 := by ring
  have hAcap : 2^M*cap ≤ 65536*n^2 := by
    calc 2^M*cap ≤ 2^M*2^W := Nat.mul_le_mul_left _ hcap2
      _ = 2^(M+W) := (pow_add _ _ _).symm
      _ ≤ 2^(13*M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^M)^13 := by rw [mul_comm, pow_mul]
      _ ≤ _ := h13
  have hA1 : 2^M ≤ 2^M*cap := Nat.le_mul_of_pos_right _ hcap1
  have hBA : B*2^M ≤ 2^M*cap := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hBcap
  have hAB : 2^M*B ≤ 2^M*cap := Nat.mul_le_mul_left _ hBcap
  set count := B*2^M with hcount
  have hA2 : 2 ≤ 2^M := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^M := Nat.pow_le_pow_right (by norm_num) hM1
  set cat := pcCatBase x hp ptr with hcat
  set tab := pcTabBase x hp ptr with htab
  set scr := pcScrBase x hp ptr with hscr
  have hcatEq : cat = ptr+18*Lg+W*W := rfl
  have htabEq : tab = cat+1+cap := rfl
  have hscrEq : scr = tab+2^M*cap := rfl
  set len := M+3*B+3*count+2^M with hlen
  have hRoom : scr+len ≤ lim.space := by omega
  set rounds := 3*(2*M+K+1) with hrounds
  have hRounds : rounds ≤ 18*Lg := by omega
  have hTabB : tab+2^M*B ≤ lim.space := by
    have : 2^M*B ≤ 2^M*cap := Nat.mul_le_mul_left _ hBcap
    omega
  have hSpaceZ : (lim.space : ℤ) ≤ lim.word := hSpace
  have hThree : (3 : ℤ) ≤ lim.word := by
    have : (3 : ℤ) ≤ lim.space := by exact_mod_cast (show 3 ≤ lim.space by omega)
    omega
  have hStep : ((2*2^M : ℕ) : ℤ) ≤ lim.word := by
    have : ((2*2^M : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show 2*2^M ≤ lim.space by omega)
    omega
  -- catalog and tables
  obtain ⟨⟨hBmem,⟨blockAt,hAt,hOnto⟩,hCatLive⟩,⟨hTab,hTabLive⟩⟩ := hPre
  -- step 1: layout
  obtain ⟨loc1,t1,L1,ht1,e1,R0,R13,R14,R15,R16,R17,R18,R19,R20,R21,R22⟩ :=
    pcLayoutPre_exec (lim := lim) (P := P) (d := d) (b := base) (loc := frame (coverArgVals x hp fr ptr)) hn hInstL hIn
      (fun i _ => rfl) (by omega) (by omega)
  have R12 : loc1 12 = (ptr : ℤ) := by
    rw [R0 12 (by omega)]; simp [coverArgVals,frame,foldedScratchOracleTask]
  -- step 2: registers
  have hCatIn : (cat : ℤ) ∈ L1 := e1.keeps (by
    have h := hCatLive 0 le_rfl (by push_cast; omega); rwa [add_zero] at h)
  obtain ⟨loc2,t2,ht2,e2,Q0,Q23,Q24,Q25,Q26,Q27,Q28,Q29,Q30⟩ :=
    pgRegs_exec (P := P) (d := d) (loc := loc1) (mem := mem) (live := L1) (M := M) (outer := K)
      (A := 2^M) (scr := scr) (cat := cat) (B := B) (count := count) R13 R15 R16 R20 R22 hBmem
      hCatIn rfl (by omega) hSpaceZ (by omega) (by omega)
  -- step 3: scratch writes
  obtain ⟨res3,mem3,t3,L3,ht3,e3,hL13,hSpan3,hFr3,hPow3,hCtx3,hReq3,hAct3⟩ :=
    pgWrites_exec (d := d) (b := base) (loc := loc2) (mem := mem) (live := L1) (M := M) (scr := scr)
      (tab := tab) (B := B) (count := count) cFill cPow cCtx cReq cRec (by omega) rfl
      (by rw [Q0 13 (by omega),R13]) (by rw [Q0 16 (by omega),R16]) (by rw [Q0 21 (by omega),R21])
      (by rw [Q0 22 (by omega),R22]) Q23 Q24 Q25 Q26 Q27 Q30 hSpaceZ hRoom hTabB hStep hThree
  -- step 4: the cover
  have hTabData : ∀ j < B, ∀ w : Fin M → Bool, mem3 (tab+2^M*j+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood (pcΓ x hp).1 (blockAt j)
        ({0} : Finset ℕ) (fun _ => Finset.univ) (fun _ => M/2) (walshVectorEquiv M w) 0) := by
    intro j hj w
    have hw := (walshWordIndex M w).isLt
    have hjB : 2^M*(j+1) ≤ 2^M*B := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_succ] at hjB
    rw [hFr3 _ (Or.inl (by omega))]
    have := hTab j hj (blockAt j) (hAt j hj).2 w
    rw [pcAccept] at this
    exact this
  have hGood : ∀ j < B, goodRestriction (binaryLocatorIndex M K (blockAt j)) (pcΓ x hp).1 = true := by
    intro j hj
    have hQ := (Finset.mem_filter.mp (hAt j hj).1).2
    exact ((Bool.and_eq_true _ _).mp ((binaryLocatorGood_iff_index _ _ _
      (binaryLocatorIndex_left M K _) (binaryLocatorIndex_right M K _)).mp hQ)).1
  have hTabLive' : ∀ j, tab ≤ j → j < tab+2^M*B → ((j : ℕ) : ℤ) ∈ L3 := fun j h1 h2 => by
    have := pg_denseSpan_sub (base' := j) (len' := 1) hTabLive h1
      (by show j+1 ≤ tab+2^M*B; omega) 0 le_rfl (by norm_num)
    exact hL13 (e1.keeps (by simpa using this))
  obtain ⟨outC,tC,L4,htC,eC,hSpanOut,shifts,hLen,hVals,hCovr,hFrC⟩ :=
    pgCover_run (d := d) (base := base) (M := M) (K := K) (B := B) (count := count) (scr := scr)
      (tab := tab) (ptr := ptr) (rounds := rounds) (mem3 := mem3) (L3 := L3) hCov (pcΓ x hp).1 blockAt
      cCover cRound cSelect cResidual cScores cScore cBest cTest cTable cXor (by omega) hM1 rfl rfl
      (by omega) (by omega) hRoom hSpaceZ hThree (hBcap.trans hcap2) hPow3 hCtx3 hReq3 hAct3
      hTabData hGood hSpan3 hTabLive'
  -- step 5: the cover call and the returned length
  set loc3 := Function.update loc2 31 res3 with hloc3
  have hV : [v 28,v 16,v 27,v 24,v 26,v 12,v 29].map (·.val ⟨loc3,mem3⟩) =
      [((scr+M+3*B+3*count : ℕ) : ℤ),((2^M : ℕ) : ℤ),((scr+M+3*B+2*count : ℕ) : ℤ),
        ((count : ℕ) : ℤ),((scr+M+3*B : ℕ) : ℤ),((ptr : ℕ) : ℤ),((rounds : ℕ) : ℤ)] := by
    simp only [List.map_cons,List.map_nil,Expr.val,hloc3,Function.update_apply]
    simp [Q28,Q27,Q24,Q26,Q29,Q0 16 (by omega),Q0 12 (by omega),R16,R12]
    all_goals first | rfl | exact ⟨rfl,by push_cast [hrounds]; ring⟩ | (push_cast [hrounds]; ring)
  obtain ⟨loc4,t4,ht4,e4,hRet⟩ := pgFinish_exec (d := d) (b := base) (loc := loc3) (mem := mem3)
    (live := L3) (A := 2^M) (rounds := rounds) cCover (by omega)
    (by simp [hloc3,Q0 16 (by omega),R16]; rfl)
    (by simp [hloc3,Q29]; push_cast [hrounds]; ring) hV eC
  refine ⟨⟨loc4,outC.mem⟩,t1+(t2+(t3+t4)),L4,?_,
    (by unfold pgMainBody; exact .seq e1 (.seq e2 (.seq e3 e4))),?_,?_⟩
  · have hMc : Nat.clog 4 (x.s*x.p) = M := rfl
    have hpl := oracleLightPhysicalRegionalPlannerClock_le (n := n) (s := x.s) (p := x.p) (k := K)
      (blocks := B) (regions := 1) (rounds := rounds) (R := 1) (K := 18)
      (Nat.mul_pos (by omega) hp) hFit.2 (by rw [hMc]; omega)
      (by rw [hMc]; exact hBcap.trans hcap2) le_rfl (by omega)
    dsimp only at hpl
    rw [hMc,← hcount] at hpl
    obtain ⟨X,hX⟩ : ∃ X, X = n^2*(Nat.log 2 n+1)^2 := ⟨_,rfl⟩
    have hR : 65536*(1240+185*1+1000*(18+1))*n^2*(Nat.log 2 n+1)^2 = 1338572800*X := by
      rw [hX]; ring
    rw [hR] at hpl
    have hct : cheapTime pgC (foldedScratchOracleTask.pars x) = 2^32*(X+1) := by
      simp only [cheapTime,hpn,hX]
    have hct1 : cheapTime pcLayoutC (foldedScratchOracleTask.pars x) = 2^22*(X+1) := by
      simp only [cheapTime,hpn,hX]
    rw [hct]
    rw [hct1] at ht1
    have hXn : n^2 ≤ X := by
      rw [hX]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have hBn : B ≤ 65536*n^2 := hBcap.trans (hcap2.trans h2W')
    omega
  · refine ⟨shifts,?_,?_,?_,hVals,?_,?_⟩
    · show loc4 0 = _
      rw [hRet,hLen]
    · rw [hLen]; exact min_le_left _ _
    · rw [hLen]; exact (min_le_right _ _).trans hRounds
    · rw [hLen,Nat.cast_min]; exact_mod_cast hSpanOut
    · intro j hj Q hQ q
      have hcell := (hAt j hj).2
      have hjc : j < cap := lt_of_lt_of_le hj hBcap
      have hmem : outC.mem (cat+1+j) = mem (cat+1+j) := by
        rw [hFrC _ (Or.inr ⟨by omega,by omega⟩),hFr3 _ (Or.inl (by omega))]
      have hQe : Q = blockAt j := by
        apply selectorPhysicalGoodMask.injective
        have := hQ.symm.trans (hmem.trans hcell)
        exact_mod_cast this
      subst hQe
      exact hCovr j hj q
  · intro z hz
    have hRoomEq : pcRoom x = 18*Lg := rfl
    rw [hFrC z (by omega),hFr3 z (Or.inl (by omega))]

/-- The greedy phase, given the initialized loaded cover driver. -/
def pgPhase (hCov : PCCoverLoadedInitialized) : GreedyPhase where
  lib := pgLib
  entry := 20
  C := pgC
  need := pgNeed
  need_poly := pgNeed_poly
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn hPtr hNeed hPre :=
    pg_spec hCov base P hInst lim d x hp hn source mem live fr ptr hIn hPtr hNeed hPre

theorem frontierPC_greedy_of_init_done :
    stub_pi% @APSPResearch.Frontier.frontierPC_greedy_of_init.stmt :=
  fun hCov => ⟨pgPhase hCov⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# G-init, part A: initialized runs of the greedy cover leaves

Initialized-execution lemmas for the leaf bodies of the greedy cover:
`Best` (reads the score array), `Score` and `Residual` (read the active bitmap and call the
request test), and `RequestTest` (reads one request record and calls the table test).
The loops are tracked directly; callees are supplied by callbacks.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- The best-score scan reads only the score array `[ptr, ptr+count)`. -/
theorem pcBest_initialized {lim : Limits} {P : Program} {d t : ℕ} {a b : State} {r : Set ℤ}
    (h : Exec lim P d oracleLightPhysicalRegionalBestBody a b t)
    (hCount : 0 < a.loc 1) (hStart : a.loc 2 = 0)
    (hRange : OracleWalshInitializedRange r (a.loc 0) (a.loc 1)) :
    OracleNativeInitializedExec lim P d oracleLightPhysicalRegionalBestBody a b t r r ∧
      b.mem = a.mem ∧ 0 ≤ b.loc 0 ∧ b.loc 0 < a.loc 1 := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work)
      (hCode : code = .while (v 3 <' v 1)
        (.ite (M (v 0 +' v 2) <' M (v 0 +' v 3)) (.set 2 (v 3)) .skip ;; .set 3 (v 3 +' k 1)))
      (h0 : before.loc 0 = a.loc 0) (h1 : before.loc 1 = a.loc 1)
      (hB : 0 ≤ before.loc 2 ∧ before.loc 2 < a.loc 1) (hJ : 0 ≤ before.loc 3)
      (hMem : before.mem = a.mem) :
      OracleNativeInitializedExec lim P dep code before after work r r ∧ after.mem = a.mem ∧
        0 ≤ after.loc 2 ∧ after.loc 2 < a.loc 1 := by
    induction hRun with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨.whileFalse hSafe hStop (by trivial),hMem,hB⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 3 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,h1] using hCond
      cases hStep with | seq hBody hInc =>
      have hReads : OracleNativeConditionReads before r (M (v 0 +' v 2) <' M (v 0 +' v 3)) := by
        refine ⟨⟨⟨trivial,trivial⟩,?_⟩,⟨⟨trivial,trivial⟩,?_⟩⟩
        · simpa [Expr.val,Op.eval,h0] using hRange _ hB.1 hB.2
        · simpa [Expr.val,Op.eval,h0] using hRange _ hJ hLt
      cases hBody with
      | iteTrue hs hc hSet =>
        cases hSet with | set hSet =>
        cases hInc with | set hInc =>
        obtain ⟨hT,hM,hb⟩ := ih rfl (by simpa using h0) (by simpa using h1)
          (by simp [Expr.val]; omega) (by simp [Expr.val,Op.eval]; omega) hMem
        exact ⟨.whileTrue hSafe hCond (by trivial)
          (.seq (.iteTrue hs hc hReads (.set hSet (by trivial))) (.set hInc (by trivial))) hT,hM,hb⟩
      | iteFalse hs hc hSkip =>
        cases hSkip
        cases hInc with | set hInc =>
        obtain ⟨hT,hM,hb⟩ := ih rfl (by simpa using h0) (by simpa using h1)
          (by simpa using hB) (by simp [Expr.val,Op.eval]; omega) hMem
        exact ⟨.whileTrue hSafe hCond (by trivial)
          (.seq (.iteFalse hs hc hReads .skip) (.set hInc (by trivial))) hT,hM,hb⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalBestBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨hT,hM,hb⟩ := loop hLoop rfl (by simp) (by simp) (by simp [hStart]; omega)
    (by simp [Expr.val]) rfl
  cases hRet with | set hRet =>
  exact ⟨.seq (.seq (.set hZero (by trivial)) hT) (.set hRet (by trivial)),hM,
    by simpa [Expr.val] using hb⟩

/-- The shift word whose packed index is the rank `s`. -/
theorem pcRankShift_index {M s : ℕ} (hs : s < 2^M) :
    (walshWordIndex M (fun i => walshBitEquiv.symm
      (walshBitEquiv (((walshWordIndex M).symm ⟨s,hs⟩) i)))).val = s := by
  simp

/-- One request lookup: read the record, then the acceptance probe. -/
theorem pcRequestLookup_initialized
    {lim : Limits} {P : Program} {d t pTable pXor M req s records ctx powers table : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} (word : Fin M → Bool) (hs : s < 2^M)
    (hTable : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hx : P[pXor]? = some walshMiddleXorBody)
    (hPowers : ∀ i < M, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hPowersRegion : powers+M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hOne : 1 ≤ lim.word) (hPow : ((2^M : ℕ) : ℤ) ≤ lim.word)
    (hM : μ ctx = (M : ℤ)) (hP : μ (ctx+1) = (powers : ℤ)) (hT : μ (ctx+2) = (table : ℤ))
    (hRec : Seg μ (records+2*req) [(walshWordIndex M word).val,ctx])
    (hRecLive : (((records+2*req : ℕ) : ℤ)) ∈ r ∧ (((records+2*req+1 : ℕ) : ℤ)) ∈ r)
    (hCtxLive : OracleWalshInitializedRange r ctx 3)
    (hPowersLive : OracleWalshInitializedRange r powers M)
    (hTableLive : OracleWalshInitializedRange r table ((2^M : ℕ) : ℤ))
    (h : Exec lim P d (oracleLightPhysicalRegionalRequestTestBody pTable)
      ⟨frame [req,s,records],μ⟩ out t) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRequestTestBody pTable)
      ⟨frame [req,s,records],μ⟩ out t r r ∧ out.mem = μ := by
  have h0 : μ (records+2*req) = ((walshWordIndex M word).val : ℤ) := by simpa using hRec 0 (by simp)
  have h1 : μ (records+2*req+1) = (ctx : ℤ) := hRec 1 (by simp)
  let sh : Fin M → ZMod 2 := fun i => walshBitEquiv (((walshWordIndex M).symm ⟨s,hs⟩) i)
  have hIdx := pcRankShift_index (M := M) hs
  unfold oracleLightPhysicalRegionalRequestTestBody at h ⊢
  cases h with | call hSafe hCode hDepth hRun =>
  have hArgs : [Light.M (v 2 +' k 2 *' v 0),v 1,Light.M (v 2 +' k 2 *' v 0 +' k 1)].map
      (·.val (⟨frame [req,s,records],μ⟩ : State)) =
      [((walshWordIndex M word).val : ℤ),
        ((walshWordIndex M (fun i => walshBitEquiv.symm (sh i))).val : ℤ),(ctx : ℤ)] := by
    have hZ0 : ((records : ℤ)+2*req).toNat = records+2*req := by omega
    have hZ1 : ((records : ℤ)+2*req+1).toNat = records+2*req+1 := by omega
    simp [Expr.val,Op.eval,frame,hZ0,hZ1,h0,h1,sh]
  rw [hArgs] at hRun
  rw [hTable,Option.some.injEq] at hCode
  subst hCode
  obtain ⟨hTrace,hMem⟩ := oracleLightPhysicalRegionalTableTest_initialized word sh hx hPowers
    hPowersRegion hSpace hOne hPow hM hP hT hCtxLive hPowersLive hTableLive hRun
  rw [← hArgs] at hTrace
  have hReads : ∀ e ∈ [Light.M (v 2 +' k 2 *' v 0),v 1,Light.M (v 2 +' k 2 *' v 0 +' k 1)],
      OracleNativeExpressionReads ⟨frame [req,s,records],μ⟩ r e := by
    have hA := hRecLive.1
    have hB := hRecLive.2
    push_cast at hA hB
    simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,hA,hB]
  exact ⟨.call hSafe hReads hTable hDepth hTrace,hMem⟩

/-- The score scan reads the active bitmap and calls the test on live requests. -/
theorem pcScore_initialized {lim : Limits} {P : Program} {d t pTest : ℕ} {callee : Stmt}
    {a b : State} {r : Set ℤ}
    (hTest : P[pTest]? = some callee)
    (h : Exec lim P d (oracleLightPhysicalRegionalScoreBody pTest) a b t)
    (hActive : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hQuery : ∀ j, 0 ≤ j → j < a.loc 1 → ∀ after work,
      Exec lim P (d+1) callee ⟨frame [j,a.loc 2,a.loc 3],a.mem⟩ after work →
      OracleNativeInitializedExec lim P (d+1) callee ⟨frame [j,a.loc 2,a.loc 3],a.mem⟩ after work r r ∧
        after.mem = a.mem) :
    OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalScoreBody pTest) a b t r r ∧
      b.mem = a.mem := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 6 <' v 1)
        (.ite (Light.M (v 0 +' v 6) =' k 1)
          (.call pTest [v 6,v 2,v 3] 5 ;; .set 4 (v 4 +' v 5) ;; .set 5 (k 0)) .skip ;;
          .set 6 (v 6 +' k 1)))
      (hLoc : ∀ j < 4, before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 6) (hMem : before.mem = a.mem) :
      OracleNativeInitializedExec lim P dep code before after work r r ∧ after.mem = a.mem := by
    induction hRun with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨.whileFalse hSafe hStop (by trivial),hMem⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 6 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j < 4) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by
          have h4 : j ≠ 4 := by omega
          have h5 : j ≠ 5 := by omega
          have h6 : j ≠ 6 := by omega
          simp [h4,h5,h6])).trans (hLoc j hj)
      cases hStep with | seq hBody hInc =>
      have hIndexMid := hBody.loc_eq_of_notMem_assigns (y := 6) (by simp)
      have hReads : OracleNativeConditionReads before r (Light.M (v 0 +' v 6) =' k 1) := by
        refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
        simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hActive _ hIndex hLt
      have trace {out' : State} {fuel : ℕ} (run : Exec lim P dep
          (.ite (Light.M (v 0 +' v 6) =' k 1)
            (.call pTest [v 6,v 2,v 3] 5 ;; .set 4 (v 4 +' v 5) ;; .set 5 (k 0)) .skip)
          before out' fuel) : OracleNativeInitializedExec lim P dep
          (.ite (Light.M (v 0 +' v 6) =' k 1)
            (.call pTest [v 6,v 2,v 3] 5 ;; .set 4 (v 4 +' v 5) ;; .set 5 (k 0)) .skip)
          before out' fuel r r ∧ out'.mem = before.mem := by
        cases run with
        | iteFalse hs hf hSkip =>
          cases hSkip
          exact ⟨.iteFalse hs hf hReads .skip,rfl⟩
        | iteTrue hs ht hBranch =>
          cases hBranch with | seq hCall hSets =>
          cases hCall with | call hArgs hLink hDepth hSub =>
          rw [hTest,Option.some.injEq] at hLink
          cases hLink
          subst dep
          have hArgsEq : [v 6,v 2,v 3].map (·.val before) = [before.loc 6,a.loc 2,a.loc 3] := by
            simp [Expr.val,hLoc 2 (by decide),hLoc 3 (by decide)]
          rw [hArgsEq,hMem] at hSub
          obtain ⟨hQ,hSame⟩ := hQuery _ hIndex hLt _ _ hSub
          rw [← hMem,← hArgsEq] at hQ
          have hCallTrace := OracleNativeInitializedExec.call (x := 5) hArgs
            (by simp [OracleNativeExpressionReads]) hTest hDepth hQ
          cases hSets with | seq hS4 hS5 =>
          cases hS4 with | set hS4 =>
          cases hS5 with | set hS5 =>
          exact ⟨.iteTrue hs ht hReads (.seq hCallTrace (.seq (.set hS4 (by trivial))
            (.set hS5 (by trivial)))),by simp [hSame,hMem]⟩
      obtain ⟨hTrace,hSame⟩ := trace hBody
      cases hInc with | set hInc =>
      obtain ⟨hTail,hFinal⟩ := ih hDep rfl hFixed (by simp [Expr.val,Op.eval,hIndexMid]; omega)
        (by simpa using hSame.trans hMem)
      exact ⟨.whileTrue hSafe hCond (by trivial) (.seq hTrace (.set hInc (by trivial))) hTail,hFinal⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalScoreBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨hT,hM⟩ := loop hLoop rfl rfl
    (fun j hj => by
      have h6 : j ≠ 6 := by omega
      simp [Function.update_of_ne h6]) (by simp [Expr.val]) rfl
  cases hRet with | set hRet =>
  exact ⟨.seq (.seq (.set hZero (by trivial)) hT) (.set hRet (by trivial)),hM⟩

/-- The residual scan reads the active bitmap, calls the test on live requests,
and overwrites the bitmap cell in place. -/
theorem pcResidual_initialized {lim : Limits} {P : Program} {d t pTest : ℕ} {callee : Stmt}
    {a b : State} {r : Set ℤ} (keep : ℕ → Prop)
    (hTest : P[pTest]? = some callee)
    (h : Exec lim P d (oracleLightPhysicalRegionalResidualBody pTest) a b t)
    (hActive : OracleWalshInitializedRange r (a.loc 0) (a.loc 1))
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 1 → ∀ z, keep z → (a.loc 0+i).toNat ≠ z)
    (hQuery : ∀ j, 0 ≤ j → j < a.loc 1 → ∀ mem after work live, r ⊆ live →
      (∀ z, keep z → mem z = a.mem z) →
      Exec lim P (d+1) callee ⟨frame [j,a.loc 2,a.loc 3],mem⟩ after work →
      OracleNativeInitializedExec lim P (d+1) callee ⟨frame [j,a.loc 2,a.loc 3],mem⟩ after work
        live live ∧ after.mem = mem) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalResidualBody pTest)
      a b t r final ∧ ∀ z, keep z → b.mem z = a.mem z := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 4 <' v 1)
        (.ite (Light.M (v 0 +' v 4) =' k 1)
          (.call pTest [v 4,v 2,v 3] 5 ;; .store (v 0 +' v 4) (k 1 -' v 5)) .skip ;;
          .set 4 (v 4 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j < 4, before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 4) (hStable : ∀ z, keep z → before.mem z = a.mem z) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        ∀ z, keep z → after.mem z = a.mem z := by
    induction hRun generalizing live with
    | whileFalse hSafe hStop =>
      cases hCode
      exact ⟨live,.whileFalse hSafe hStop (by trivial),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 4 < a.loc 1 := by
        simpa only [Cond.Holds,Expr.val,hLoc 1 (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j < 4) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by
          have h4 : j ≠ 4 := by omega
          have h5 : j ≠ 5 := by omega
          simp [h4,h5])).trans (hLoc j hj)
      cases hStep with | seq hBody hInc =>
      have hIndexMid := hBody.loc_eq_of_notMem_assigns (y := 4) (by simp)
      have hReads : OracleNativeConditionReads before live (Light.M (v 0 +' v 4) =' k 1) := by
        refine ⟨⟨⟨trivial,trivial⟩,?_⟩,trivial⟩
        simpa [Expr.val,Op.eval,hLoc 0 (by decide)] using hLive (hActive _ hIndex hLt)
      have trace {out' : State} {fuel : ℕ} (run : Exec lim P dep
          (.ite (Light.M (v 0 +' v 4) =' k 1)
            (.call pTest [v 4,v 2,v 3] 5 ;; .store (v 0 +' v 4) (k 1 -' v 5)) .skip)
          before out' fuel) : ∃ ready, OracleNativeInitializedExec lim P dep
          (.ite (Light.M (v 0 +' v 4) =' k 1)
            (.call pTest [v 4,v 2,v 3] 5 ;; .store (v 0 +' v 4) (k 1 -' v 5)) .skip)
          before out' fuel live ready ∧ live ⊆ ready ∧ ∀ z, keep z → out'.mem z = a.mem z := by
        cases run with
        | iteFalse hs hf hSkip =>
          cases hSkip
          exact ⟨live,.iteFalse hs hf hReads .skip,subset_rfl,hStable⟩
        | iteTrue hs ht hBranch =>
          cases hBranch with | seq hCall hStore =>
          cases hCall with | call hArgs hLink hDepth hSub =>
          rw [hTest,Option.some.injEq] at hLink
          cases hLink
          subst dep
          have hArgsEq : [v 4,v 2,v 3].map (·.val before) = [before.loc 4,a.loc 2,a.loc 3] := by
            simp [Expr.val,hLoc 2 (by decide),hLoc 3 (by decide)]
          rw [hArgsEq] at hSub
          obtain ⟨hQ,hSame⟩ := hQuery _ hIndex hLt _ _ _ live hLive hStable hSub
          rw [← hArgsEq] at hQ
          have hCallTrace := OracleNativeInitializedExec.call (x := 5) hArgs
            (by simp [OracleNativeExpressionReads]) hTest hDepth hQ
          cases hStore with | store hs0 hs1 hs2 =>
          have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := live)
            hs0 hs1 hs2 (by trivial) (by trivial)
          refine ⟨_,.iteTrue hs ht hReads (.seq hCallTrace hStored),hStored.keeps,?_⟩
          intro z hz
          simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 4 ≠ 5),
            Function.update_of_ne (by decide : 0 ≠ 5),hLoc 0 (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hSame]
          exact hStable z hz
      obtain ⟨ready,hTrace,hGrow,hSame⟩ := trace hBody
      cases hInc with | set hInc =>
      obtain ⟨final,hTail,hFinal⟩ := ih hDep rfl ready (hLive.trans hGrow) hFixed
        (by simp [Expr.val,Op.eval,hIndexMid]; omega) hSame
      exact ⟨final,.whileTrue hSafe hCond (by trivial) (.seq hTrace (.set hInc (by trivial))) hTail,
        hFinal⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalResidualBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hT,hM⟩ := loop hLoop rfl rfl r subset_rfl
    (fun j hj => by
      have h4 : j ≠ 4 := by omega
      simp [Function.update_of_ne h4]) (by simp [Expr.val]) (fun _ _ => rfl)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hT) (.set hRet (by trivial)),hM⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# G-init, part B: initialized runs of Select, Round and the cover loop

The request test is abstracted as `PCTestInit`: on every memory in the invariant class `Fix`
and every live set containing `r₀`, a run of the test body is initialized and leaves memory
unchanged.
-/

namespace APSPResearch
namespace Frontier

open Light

/-- The initialized request test, uniformly in the memory class `Fix` and the depth. -/
def PCTestInit (lim : Limits) (P : Program) (callee : Stmt) (ctx : ℕ) (alphabet count : ℤ)
    (Fix : (ℕ → ℤ) → Prop) (r₀ : Set ℤ) : Prop :=
  ∀ i, 0 ≤ i → i < count → ∀ s, 0 ≤ s → s < alphabet → ∀ mem, Fix mem → ∀ live, r₀ ⊆ live →
    ∀ dep after work, Exec lim P dep callee ⟨frame [i,s,ctx],mem⟩ after work →
      OracleNativeInitializedExec lim P dep callee ⟨frame [i,s,ctx],mem⟩ after work live live ∧
        after.mem = mem

theorem pcSelect_initialized
    {lim : Limits} {P : Program} {d t pScores pScore pBest pTest dst alph active count ctx : ℕ}
    {callee : Stmt} {mem : ℕ → ℤ} {b : State} {r r₀ : Set ℤ} (Fix : (ℕ → ℤ) → Prop)
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some callee)
    (hTest : PCTestInit lim P callee ctx alph count Fix r₀)
    (hFixD : ∀ m m', Fix m → (∀ z, Outside dst alph z → m' z = m z) → Fix m')
    (hAlph : 0 < alph) (hDisj : ∀ i < alph, ∀ z, Outside dst alph z → dst+i ≠ z)
    (hr₀ : r₀ ⊆ r) (hActiveLive : OracleWalshInitializedRange r active count)
    (hMem : Fix mem)
    (h : Exec lim P d (oracleLightPhysicalRegionalSelectBody pScores pBest)
      ⟨frame [dst,alph,active,count,ctx],mem⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalSelectBody pScores pBest)
      ⟨frame [dst,alph,active,count,ctx],mem⟩ b t r final ∧ r ⊆ final ∧
      (∀ z, Outside dst alph z → b.mem z = mem z) ∧ 0 ≤ b.loc 0 ∧ b.loc 0 < alph := by
  unfold oracleLightPhysicalRegionalSelectBody at h ⊢
  cases h with | seq hCallS hCallB =>
  cases hCallS with | call hArgsS hLinkS hDepthS hSubS =>
  rw [hScoresCode,Option.some.injEq] at hLinkS
  subst hLinkS
  have hEqS : [v 0,v 1,v 2,v 3,v 4].map (·.val (⟨frame [dst,alph,active,count,ctx],mem⟩ : State)) =
      [(dst : ℤ),(alph : ℤ),(active : ℤ),(count : ℤ),(ctx : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEqS] at hSubS
  obtain ⟨fin1,hT1,hRange,hKeep⟩ := oracleLightWalshTranslationTable_initialized (r := r)
    (fun z => Outside dst alph z) (by
      intro i hi hb z hz
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hn : n < alph := by simpa [frame] using hb
      have := hDisj n hn z hz
      simp only [frame,List.getD_cons_zero]
      omega) hScoreCode hSubS (by
      intro i hi hb mem' after work live hLive hStable args hScan
      change Exec lim P (d+1+1) (oracleLightPhysicalRegionalScoreBody pTest)
        ⟨frame [(active : ℤ),(count : ℤ),i,(ctx : ℤ)],mem'⟩ after work at hScan
      have hFix' : Fix mem' := hFixD mem mem' hMem hStable
      have hb' : i < alph := by simpa [frame] using hb
      obtain ⟨hTr,hSame⟩ := pcScore_initialized hTestCode hScan
        (by simpa [frame] using hActiveLive.mono hLive)
        (fun j hj hjb after' work' run => hTest j hj (by simpa [frame] using hjb) i hi hb' mem'
          hFix' live (hr₀.trans hLive) _ after' work' run)
      exact ⟨live,hTr,hSame⟩)
  rw [← hEqS] at hT1
  have hCall1 := OracleNativeInitializedExec.call (x := 5) hArgsS
    (by simp [OracleNativeExpressionReads]) hScoresCode hDepthS hT1
  cases hCallB with | call hArgsB hLinkB hDepthB hSubB =>
  rw [hBestCode,Option.some.injEq] at hLinkB
  subst hLinkB
  rename_i σS _ σB _
  have hEqB : [v 0,v 1].map (·.val (⟨Function.update (frame [(dst : ℤ),(alph : ℤ),(active : ℤ),
      (count : ℤ),(ctx : ℤ)]) 5 (σS.loc 0),σS.mem⟩ : State)) = [(dst : ℤ),(alph : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEqB] at hSubB
  obtain ⟨hTB,hMemB,hLo,hHi⟩ := pcBest_initialized (r := fin1) hSubB
    (by simpa [frame] using hAlph) (by simp [frame]) (by simpa [frame] using hRange)
  rw [← hEqB] at hTB
  have hCall2 := OracleNativeInitializedExec.call (x := 0) hArgsB
    (by simp [OracleNativeExpressionReads]) hBestCode hDepthB hTB
  refine ⟨fin1,.seq hCall1 hCall2,hT1.keeps,?_,by simpa using hLo,by simpa [frame] using hHi⟩
  intro z hz
  simpa [hMemB] using hKeep z hz

theorem pcRound_initialized
    {lim : Limits} {P : Program}
    {d t pSelect pResidual pScores pScore pBest pTest dst alph active count ctx : ℕ}
    {callee : Stmt} {mem : ℕ → ℤ} {b : State} {r r₀ : Set ℤ} (Fix : (ℕ → ℤ) → Prop)
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some callee)
    (hTest : PCTestInit lim P callee ctx alph count Fix r₀)
    (hFixD : ∀ m m', Fix m → (∀ z, Outside dst alph z → m' z = m z) → Fix m')
    (hFixA : ∀ m m', Fix m → (∀ z, Outside active count z → m' z = m z) → Fix m')
    (hAlph : 0 < alph) (hDisj : ∀ i < alph, ∀ z, Outside dst alph z → dst+i ≠ z)
    (hr₀ : r₀ ⊆ r) (hActiveLive : OracleWalshInitializedRange r active count)
    (hMem : Fix mem)
    (h : Exec lim P d (oracleLightPhysicalRegionalRoundBody pSelect pResidual)
      ⟨frame [dst,alph,active,count,ctx],mem⟩ b t) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalRoundBody pSelect pResidual)
      ⟨frame [dst,alph,active,count,ctx],mem⟩ b t r final ∧ r ⊆ final ∧
      (∀ z, Outside dst alph z → Outside active count z → b.mem z = mem z) := by
  unfold oracleLightPhysicalRegionalRoundBody at h ⊢
  cases h with | seq hCallS hRest =>
  cases hRest with | seq hCallR hRet =>
  cases hCallS with | call hArgsS hLinkS hDepthS hSubS =>
  rw [hSelectCode,Option.some.injEq] at hLinkS
  subst hLinkS
  have hEqS : [v 0,v 1,v 2,v 3,v 4].map (·.val (⟨frame [dst,alph,active,count,ctx],mem⟩ : State)) =
      [(dst : ℤ),(alph : ℤ),(active : ℤ),(count : ℤ),(ctx : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEqS] at hSubS
  obtain ⟨fin1,hT1,hGrow1,hKeep1,hLo,hHi⟩ := pcSelect_initialized (r := r) Fix hScoresCode hScoreCode
    hBestCode hTestCode hTest hFixD hAlph hDisj hr₀ hActiveLive hMem hSubS
  rw [← hEqS] at hT1
  have hCall1 := OracleNativeInitializedExec.call (x := 5) hArgsS
    (by simp [OracleNativeExpressionReads]) hSelectCode hDepthS hT1
  rename_i σS _
  cases hCallR with | call hArgsR hLinkR hDepthR hSubR =>
  rw [hResidualCode,Option.some.injEq] at hLinkR
  subst hLinkR
  rename_i σR _
  have hEqR : [v 2,v 3,v 5,v 4].map (·.val (⟨Function.update (frame [(dst : ℤ),(alph : ℤ),(active : ℤ),
      (count : ℤ),(ctx : ℤ)]) 5 (σS.loc 0),σS.mem⟩ : State)) =
      [(active : ℤ),(count : ℤ),σS.loc 0,(ctx : ℤ)] := by
    simp [Expr.val,frame]
  rw [hEqR] at hSubR
  have hFixS : Fix σS.mem := hFixD mem σS.mem hMem hKeep1
  obtain ⟨fin2,hT2,hKeep2⟩ := pcResidual_initialized (r := fin1) (fun z => Outside active count z)
    hTestCode hSubR (by simpa [frame] using hActiveLive.mono hGrow1)
    (by
      intro i hi hb z hz
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hn : n < count := by simpa [frame] using hb
      simp only [frame,List.getD_cons_zero]
      unfold Outside at hz
      omega)
    (by
      intro j hj hjb mem' after work live hLive hStable run
      have hFix' : Fix mem' := hFixA σS.mem mem' hFixS hStable
      exact hTest j hj (by simpa [frame] using hjb) (σS.loc 0) (by simpa using hLo)
        (by simpa using hHi) mem' hFix' live ((hr₀.trans hGrow1).trans hLive) _ after work
        (by simpa [frame] using run))
  rw [← hEqR] at hT2
  have hCall2 := OracleNativeInitializedExec.call (x := 6) hArgsR
    (by simp [OracleNativeExpressionReads]) hResidualCode hDepthR hT2
  cases hRet with | set hRet =>
  refine ⟨fin2,.seq hCall1 (.seq hCall2 (.set hRet (by trivial))),hGrow1.trans hT2.keeps,?_⟩
  intro z hd ha
  exact (hKeep2 z ha).trans (hKeep1 z hd)

/-- The cover loop: one round call and one output store per iteration. -/
theorem pcCoverLoop_initialized
    {lim : Limits} {P : Program} {d t pRound : ℕ}
    {callee : Stmt} {a b : State} {r : Set ℤ}
    (keep : ℕ → Prop)
    (hDisjoint : ∀ i, 0 ≤ i → i < a.loc 6 → ∀ z, keep z → (a.loc 5+i).toNat ≠ z)
    (hRoundCode : P[pRound]? = some callee)
    (h : Exec lim P d (oracleLightPhysicalRegionalCoverBody pRound) a b t)
    (hRound : ∀ mem after work live, r ⊆ live → (∀ z, keep z → mem z = a.mem z) →
      Exec lim P (d+1) callee ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4],mem⟩ after work →
      ∃ final, OracleNativeInitializedExec lim P (d+1) callee
        ⟨frame [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4],mem⟩ after work live final ∧
        ∀ z, keep z → after.mem z = mem z) :
    ∃ final, OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalCoverBody pRound)
      a b t r final ∧ OracleWalshInitializedRange final (a.loc 5) (a.loc 6) ∧
      (∀ z, keep z → b.mem z = a.mem z) := by
  have loop {before after : State} {code : Stmt} {dep work : ℕ}
      (hRun : Exec lim P dep code before after work) (hDep : dep = d)
      (hCode : code = .while (v 7 <' v 6)
        ((.call pRound [v 0,v 1,v 2,v 3,v 4] 8 ;; .store (v 5 +' v 7) (v 8)) ;;
          .set 7 (v 7 +' k 1)))
      (live : Set ℤ) (hLive : r ⊆ live)
      (hLoc : ∀ j ≠ 7, j ≠ 8 → before.loc j = a.loc j)
      (hIndex : 0 ≤ before.loc 7)
      (hStable : ∀ z, keep z → before.mem z = a.mem z)
      (hPrefix : OracleWalshInitializedRange live (a.loc 5) (before.loc 7)) :
      ∃ final, OracleNativeInitializedExec lim P dep code before after work live final ∧
        OracleWalshInitializedRange final (a.loc 5) (a.loc 6) ∧
        (∀ z, keep z → after.mem z = a.mem z) := by
    induction hRun generalizing live with
    | @whileFalse dep before c step hSafe hStop =>
      cases hCode
      have hGe : ¬ before.loc 7 < a.loc 6 := by
        simpa only [Cond.Holds,Expr.val,hLoc 6 (by decide) (by decide)] using hStop
      exact ⟨live,.whileFalse hSafe hStop (by trivial),fun i hi hb => hPrefix i hi (by omega),hStable⟩
    | @whileTrue dep before mid after c code k₁ k₂ hSafe hCond hStep _ _ ih =>
      cases hCode
      have hLt : before.loc 7 < a.loc 6 := by
        simpa only [Cond.Holds,Expr.val,hLoc 6 (by decide) (by decide)] using hCond
      have hFixed (j : ℕ) (hj : j ≠ 7) (hk : j ≠ 8) : mid.loc j = a.loc j :=
        (hStep.loc_eq_of_notMem_assigns (by simp [hj,hk])).trans (hLoc j hj hk)
      cases hStep with | seq hBody hInc =>
      cases hBody with | seq hCall hStore =>
      cases hCall with | call hArgs hLink hDepth hSub =>
      rw [hRoundCode,Option.some.injEq] at hLink
      cases hLink
      subst dep
      have hArgsEq : [v 0,v 1,v 2,v 3,v 4].map (·.val before) =
          [a.loc 0,a.loc 1,a.loc 2,a.loc 3,a.loc 4] := by
        simp [Expr.val,hLoc 0 (by decide) (by decide),hLoc 1 (by decide) (by decide),
          hLoc 2 (by decide) (by decide),hLoc 3 (by decide) (by decide),
          hLoc 4 (by decide) (by decide)]
      rw [hArgsEq] at hSub
      obtain ⟨ready,hTrace,hReadOnly⟩ := hRound _ _ _ live hLive hStable hSub
      rw [← hArgsEq] at hTrace
      cases hStore with | store hs0 hs1 hs2 =>
      cases hInc with | set hSet =>
      have hStored := OracleNativeInitializedExec.store (P := P) (d := d) (r := ready)
        hs0 hs1 hs2 (by trivial) (by trivial)
      have hNew : OracleWalshInitializedRange (insert (a.loc 5+before.loc 7) ready)
          (a.loc 5) (before.loc 7+1) := by
        intro i hi hb
        by_cases he : i = before.loc 7
        · exact Or.inl (by rw [he])
        · exact Or.inr (hTrace.keeps (hPrefix i hi (by omega)))
      obtain ⟨final,hTail,hResult,hPreserved⟩ := ih rfl rfl _
        (hLive.trans (hTrace.keeps.trans hStored.keeps))
        hFixed (by simp [Expr.val,Op.eval]; omega)
        (by
          intro z hz
          simp only [Expr.val,Op.eval,Function.update_of_ne (by decide : 5 ≠ 8),
            Function.update_of_ne (by decide : 7 ≠ 8),hLoc 5 (by decide) (by decide)]
          rw [Function.update_of_ne (Ne.symm (hDisjoint _ hIndex hLt z hz)),hReadOnly z hz]
          exact hStable z hz)
        (by simpa [Expr.val,Op.eval,hLoc 5 (by decide) (by decide)] using hNew)
      exact ⟨final,.whileTrue hSafe hCond (by trivial)
        (.seq (.seq (.call hArgs (by simp [OracleNativeExpressionReads]) hRoundCode hDepth
          hTrace) hStored) (.set hSet (by trivial))) hTail,hResult,hPreserved⟩
    | skip | set | store | seq | iteTrue | iteFalse | call => cases hCode
  unfold oracleLightPhysicalRegionalCoverBody Stmt.for at h ⊢
  cases h with | seq hFor hRet =>
  cases hFor with | seq hZero hLoop =>
  cases hZero with | set hZero =>
  obtain ⟨final,hTrace,hRange,hPreserved⟩ := loop hLoop rfl rfl r subset_rfl
    (fun j hj _ => by simp [Function.update_of_ne hj]) (by simp [Expr.val]) (fun _ _ => rfl)
    (by intro i hi hb; simp [Expr.val] at hb; omega)
  cases hRet with | set hRet =>
  exact ⟨final,.seq (.seq (.set hZero (by trivial)) hTrace) (.set hRet (by trivial)),hRange,hPreserved⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# G-init: the initialized loaded greedy cover driver

`pcCoverLoaded_initialized_done : PCCoverLoadedInitialized`. The run is taken from
`oracleLightPhysicalRegionalCoverLoaded_meets`; its initialization is tracked by
`pcCoverLoop_initialized` → `pcRound_initialized` → `pcSelect_initialized` (Scores via
`oracleLightWalshTranslationTable_initialized`, `pcScore_initialized`, `pcBest_initialized`) and
`pcResidual_initialized`, with the request test discharged by `pcRequestLookup_initialized`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

theorem pcCoverLoaded_initialized_done :
    stub_pi% @APSPResearch.Frontier.pcCoverLoaded_initialized.stmt := by
  intro d entry pRound pSelect pResidual pScores pScore pBest pTest pTable pXor M k
    dst active count records output rounds powers volume bits lim P μ Γ block word regions sites cap
    initial ctx table he hRoundCode hSelectCode hResidualCode hScoresCode hScoreCode hBestCode
    hTestCode hTableCode hXor hDepth hDst hActive hOutput hSpace hThree hRecords hOutputDst
    hOutputActive hDstActive hInit hPowersRegion hCtxRegion hTableRegion hReadOnly hPowerData
    hCtxData hReqData hTableData decodeShift accept hVol hAV hCount hRounds hVolReq testTime
    roundTime live hLiveRO hActiveSpan
  have hMeets := oracleLightPhysicalRegionalCoverLoaded_meets (Region := ℕ) Γ block word regions
    sites cap initial ctx table he hRoundCode hSelectCode hResidualCode hScoresCode hScoreCode
    hBestCode hTestCode hTableCode hXor hDepth hDst hActive hOutput hSpace hThree hRecords
    hOutputDst hOutputActive hDstActive hInit hPowersRegion hCtxRegion hTableRegion hReadOnly
    hPowerData hCtxData hReqData hTableData hVol hAV hCount hRounds hVolReq
  obtain ⟨body,hp,out,t,hExec,ht,hPost⟩ := hMeets
  rw [he,Option.some.injEq] at hp
  subst hp
  let keep : ℕ → Prop := fun z => Outside dst (2^M) z ∧ Outside active count z ∧ Outside output rounds z
  let Fix : (ℕ → ℤ) → Prop := fun m => ∀ z, keep z → m z = μ z
  -- membership in the read-only cells
  have hRec (i : ℕ) (hi : i < count) (j : ℕ) (hj : j < 2) :
      records+2*i+j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
          (Finset.range (2^M)).image (table i+·)) := by
    rw [Nat.add_assoc]
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
  have hPow (j : ℕ) (hj : j < M) :
      powers+j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
          (Finset.range (2^M)).image (table i+·)) :=
    Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)))
  have hCtx (i : ℕ) (hi : i < count) (j : ℕ) (hj : j < 3) :
      ctx i+j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
          (Finset.range (2^M)).image (table i+·)) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩)
  have hTab (i : ℕ) (hi : i < count) (j : ℕ) (hj : j < 2^M) :
      table i+j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
          (Finset.range (2^M)).image (table i+·)) :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr hi,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj))⟩)
  have hKeepRO {j : ℕ} (hj : j ∈ (Finset.range (2*count)).image (records+·) ∪
        (Finset.range M).image (powers+·) ∪
        (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
          (Finset.range (2^M)).image (table i+·))) {m : ℕ → ℤ} (hm : Fix m) : m j = μ j :=
    hm j (hReadOnly j hj)
  have hPowWord : ((2^M : ℕ) : ℤ) ≤ lim.word := by omega
  -- the request test
  have hTest : PCTestInit lim P (oracleLightPhysicalRegionalRequestTestBody pTable) records
      ((2^M : ℕ) : ℤ) count Fix live := by
    intro i hi hib s hs hsb mem hFix live' hLive dep after work run
    obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
    obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le hs
    have hn : n < count := by exact_mod_cast hib
    have hm : m < 2^M := by exact_mod_cast hsb
    have hC (j : ℕ) (hj : j < 3) : mem (ctx n+j) = μ (ctx n+j) := hKeepRO (hCtx n hn j hj) hFix
    refine pcRequestLookup_initialized (word n) hm hTableCode hXor
      (fun j hj => (hKeepRO (hPow j hj) hFix).trans (hPowerData j hj)) hPowersRegion hSpace
      (by omega) hPowWord
      (by simpa using (hC 0 (by decide)).trans (hCtxData n hn 0 (by simp)))
      ((hC 1 (by decide)).trans (hCtxData n hn 1 (by simp)))
      ((hC 2 (by decide)).trans (hCtxData n hn 2 (by simp)))
      (fun j hj => by
        have hj2 : j < 2 := by simpa using hj
        rw [hKeepRO (hRec n hn j hj2) hFix]
        exact hReqData n hn j hj)
      ⟨hLive (by
        have h0 := hLiveRO _ (hRec n hn 0 (by decide))
        rwa [Nat.add_zero] at h0),
        hLive (hLiveRO _ (hRec n hn 1 (by decide)))⟩
      ?_ ?_ ?_ run
    · intro j hj hjb
      obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hq : q < 3 := by exact_mod_cast hjb
      exact hLive (by exact_mod_cast hLiveRO _ (hCtx n hn q hq))
    · intro j hj hjb
      obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hq : q < M := by exact_mod_cast hjb
      exact hLive (by exact_mod_cast hLiveRO _ (hPow q hq))
    · intro j hj hjb
      obtain ⟨q,rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hq : q < 2^M := by exact_mod_cast hjb
      exact hLive (by exact_mod_cast hLiveRO _ (hTab n hn q hq))
  -- the cover loop
  obtain ⟨final,hTrace,hRange,_⟩ := pcCoverLoop_initialized (r := live) keep
    (by
      intro i hi hb z hz
      obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le hi
      have hn : n < rounds := by simpa [frame] using hb
      have := hz.2.2
      simp only [frame,List.getD_cons_zero,List.getD_cons_succ]
      unfold Outside at this
      omega) hRoundCode hExec
    (by
      intro mem after work live' hLive hStable run
      have hFix : Fix mem := fun z hz => by simpa [frame] using hStable z hz
      change Exec lim P (d+1) (oracleLightPhysicalRegionalRoundBody pSelect pResidual)
        ⟨frame [(dst : ℤ),((2^M : ℕ) : ℤ),(active : ℤ),(count : ℤ),(records : ℤ)],mem⟩
        after work at run
      obtain ⟨fin,hT,_,hK⟩ := pcRound_initialized (r := live') (r₀ := live) Fix hSelectCode
        hResidualCode hScoresCode hScoreCode hBestCode hTestCode hTest
        (fun m m' hm hmm' z hz => (hmm' z hz.1).trans (hm z hz))
        (fun m m' hm hmm' z hz => (hmm' z hz.2.1).trans (hm z hz))
        (by positivity)
        (fun i hi z hz => by unfold Outside at hz; omega) hLive
        (fun i hi hb => hLive (hActiveSpan i hi hb)) hFix run
      exact ⟨fin,hT,fun z hz => hK z hz.1 hz.2.1⟩)
  refine ⟨out,t,final,ht,hTrace,?_,hPost⟩
  intro i hi hb
  have hb' : i < (rounds : ℤ) := hb.trans_le (by exact_mod_cast Nat.min_le_right _ _)
  simpa [frame] using hRange i hi hb'

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # The plan cover writer, closed

Every part of `frontierP_coverWriter` composed from its `_done` proof. -/

namespace APSPResearch
namespace Frontier


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index setup: the main procedure

`l2wsMain` runs on the cover-writer frame `coverArgVals fr₀ fr` (so `ptr = fr`): the layout
prelude `pcLayoutPre`, the proved locator and catalog phases, then `l2wsTail` (sort the masks,
write the record `[rec+5, srt, xi, 0, B]`). Its library `l2wsLib` also holds the entry body
`l2wsEntry` (frame `[0, lay, fr]`), which loads the cover frame from the pass context at
`stop = mem (lay+10)`, calls the main procedure and stores `lay` into word 3 of the record.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

/-! ## Code -/

/-- The cover frame from the pass context at `stop` (register 3) and `ptr = fr` (register 2). -/
def l2wsMainArgs : List Expr := ((List.range 12).map fun i => M (v 3 +' k i)) ++ [v 2]

def l2wsEntry (pMain : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 10)) ;;
  .call pMain l2wsMainArgs 4 ;;
  .store (v 4 +' k 3) (v 1) ;;
  .set 0 (v 4)

def l2wsMain (b pL pC : ℕ) : Stmt :=
  pcLayoutPre (b+2) ;; .call pL pcArgs 23 ;; .call pC pcArgs 23 ;; l2wsTail b

/-- The library: entry, main, the layout procedures, fill, the locator and catalog phases. -/
def l2wsLib (L : LocatorPhase) (Cg : CatalogPhase) (base : ℕ) : Program :=
  [l2wsEntry (base+1),l2wsMain base (base+8+L.entry)
      (base+8+(L.lib (base+8)).length+Cg.entry)] ++ pcLayoutLib ++ [fillBody] ++
    (L.lib (base+8) ++ Cg.lib (base+8+(L.lib (base+8)).length))

/-- Need: the two phases, `2²⁴·(n+1)⁴` cells of own data, depth `+3`. -/
def l2wsNeed (L : LocatorPhase) (Cg : CatalogPhase) (pars : List ℕ) : Need where
  word := max (L.need pars).word (Cg.need pars).word
  cells := (L.need pars).cells+(Cg.need pars).cells+2^24*(parN pars+1)^4
  depth := max (L.need pars).depth (Cg.need pars).depth+3

theorem l2wsNeed_poly (L : LocatorPhase) (Cg : CatalogPhase) : PolyNeedN (l2wsNeed L Cg) := by
  obtain ⟨s1,k1,h1⟩ := L.need_poly
  obtain ⟨s2,k2,h2⟩ := Cg.need_poly
  let S := max (max s1 s2) 24
  let K := max (max k1 k2) 4
  refine ⟨S+2,K,fun pars => ?_⟩
  have hb : 1 ≤ polyBound S K pars := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ polyBound S K pars := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ polyBound S K pars := polyBound_mono (by omega) (by omega) pars
  have m3 : 2^24*(parN pars+1)^4 ≤ polyBound S K pars := by
    have h0 : parN pars+1 ≤ (pars.map (·+1)).prod := oracleParam_le_prod pars 0
    have hp1 : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) h0
    unfold polyBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
      ((Nat.pow_le_pow_left h0 4).trans (Nat.pow_le_pow_right hp1 (by omega)))
  have h2s : polyBound (S+2) K pars = 4*polyBound S K pars := by
    rw [h2Q_polyBound_succ,h2Q_polyBound_succ]; ring
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  rw [h2s]
  refine ⟨?_,?_,?_⟩
  · show max _ _ ≤ _
    exact max_le (by omega) (by omega)
  · show _+_+_ ≤ _
    omega
  · show max _ _+3 ≤ _
    have := max_le (a3.trans m1) (b3.trans m2)
    omega

theorem l2wsLib_get {L : LocatorPhase} {Cg : CatalogPhase} {P : Program} {base : ℕ}
    (h : Installed P base (l2wsLib L Cg base)) :
    P[base]? = some (l2wsEntry (base+1)) ∧
    P[base+1]? = some (l2wsMain base (base+8+L.entry) (base+8+(L.lib (base+8)).length+Cg.entry)) ∧
    Installed P (base+2) pcLayoutLib ∧ P[base+4]? = some pcPow2Body ∧
    P[base+7]? = some fillBody ∧ Installed P (base+8) (L.lib (base+8)) ∧
    Installed P (base+8+(L.lib (base+8)).length) (Cg.lib (base+8+(L.lib (base+8)).length)) := by
  obtain ⟨h1,h2⟩ := frontierP_installed_append h
  obtain ⟨hL,hC⟩ := frontierP_installed_append h2
  have hlen : ([l2wsEntry (base+1),l2wsMain base (base+8+L.entry)
      (base+8+(L.lib (base+8)).length+Cg.entry)] ++ pcLayoutLib ++ [fillBody]).length = 8 := by
    simp [pcLayoutLib]
  rw [hlen] at hL hC
  refine ⟨?_,?_,?_,?_,?_,hL,hC⟩
  · simpa using h1 0 (by simp [pcLayoutLib])
  · simpa using h1 1 (by simp [pcLayoutLib])
  · intro i hi
    have := h1 (2+i) (by simp [pcLayoutLib] at hi ⊢; omega)
    rw [← Nat.add_assoc] at this
    rw [this]
    simp [pcLayoutLib] at hi ⊢
    interval_cases i <;> rfl
  · simpa [pcLayoutLib] using h1 4 (by simp [pcLayoutLib])
  · simpa [pcLayoutLib] using h1 7 (by simp [pcLayoutLib])

/-! ## Sizes -/

theorem l2ws_size {x : OracleInst} {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    pcRoom x+pcW x hp*pcW x hp+1+pcCap x hp+pcA x hp*pcCap x hp ≤ 2^24*(x.n+1)^4 ∧
    pcRoom x+pcW x hp*pcW x hp+1+pcCap x hp+2^pcW x hp+2^pcW x hp+5 ≤ 2^24*(x.n+1)^4 ∧
    pcCap x hp ≤ 2^pcW x hp ∧ 2^pcW x hp ≤ 65536*x.n^2 := by
  obtain ⟨hMid,hWM,hMW,h4M,_,_,_,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hlog : Nat.log 2 x.n < x.n := Nat.log_lt_self 2 hn.ne'
  have hcap : pcCap x hp ≤ 2^pcW x hp := Nat.choose_le_two_pow _ _
  have hA : pcA x hp ≤ 2*x.n := (Nat.pow_le_pow_left (by norm_num) _).trans h4M
  have hW : pcW x hp ≤ 4*x.n := by omega
  have hroom : pcRoom x ≤ 18*x.n := by simp only [pcRoom]; omega
  set m := x.n+1 with hm
  have hm1 : 1 ≤ m := by omega
  have hWW : pcW x hp*pcW x hp ≤ 16*m^2 := by
    calc pcW x hp*pcW x hp ≤ (4*m)*(4*m) := Nat.mul_le_mul (by omega) (by omega)
      _ = 16*m^2 := by ring
  have hN : 2^pcW x hp ≤ 65536*m^2 := h2W.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hAC : pcA x hp*pcCap x hp ≤ 2*m*(65536*m^2) :=
    Nat.mul_le_mul (by omega) (hcap.trans hN)
  have p2 : m^2 ≤ m^4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p1 : m ≤ m^4 := by simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ 4 by norm_num)
  have p3 : m^3 ≤ m^4 := Nat.pow_le_pow_right hm1 (by norm_num)
  have p0 : 1 ≤ m^4 := Nat.one_le_pow _ _ hm1
  have e3 : 2*m*(65536*m^2) = 131072*m^3 := by ring
  refine ⟨?_,?_,hcap,h2W⟩ <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index setup: the run of the main procedure

`l2ws_main_imeets`: on the cover frame `coverArgVals fr₀ fr`, the main procedure returns the record
`rec = tabBase+2^W+B`, keeps every cell below `fr`, and leaves the record `[rec+5, srt, xi, 0, B]`,
the sorted catalog at `srt = tabBase+2^W` and `Γ.2` at `xi = matBase+M·W`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false

abbrev l2wsSrt (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) : ℕ := pcTabBase x hp fr+2^pcW x hp
abbrev l2wsRec (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) : ℕ := l2wsSrt x hp fr+pcB x hp
abbrev l2wsXi (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) : ℕ := pcMatBase x fr+mid x hp*pcW x hp

/-- What the main procedure leaves. -/
def L2WSMainOut (x : OracleInst) (hp : 0 < x.p) (fr : ℕ) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (ret : ℤ)
    (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ret = (l2wsRec x hp fr : ℤ) ∧ (∀ z < fr, μ z = mem0 z) ∧
  Seg μ (l2wsRec x hp fr) [((l2wsRec x hp fr+5 : ℕ) : ℤ),(l2wsSrt x hp fr : ℤ),(l2wsXi x hp fr : ℤ),0,
    (pcB x hp : ℤ)] ∧
  L2WSortedAt x hp μ r (l2wsSrt x hp fr) (l2wsRec x hp fr) ∧
  L2WGammaAt x hp μ r (l2wsXi x hp fr) (l2wsRec x hp fr) ∧
  oracleLightDenseSpan r (l2wsRec x hp fr) 5 ∧ live0 ⊆ r

def l2wsMainTime (L : LocatorPhase) (Cg : CatalogPhase) (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  cheapTime pcLayoutC (foldedScratchOracleTask.pars x)+cheapTime L.C (foldedScratchOracleTask.pars x)+
    cheapTime Cg.C (foldedScratchOracleTask.pars x)+30+l2wsTailTime (pcW x hp) (pcB x hp)

theorem l2ws_mask_lt {x : OracleInst} {hp : 0 < x.p} (Q : WalshBandBlock (mid x hp) (outer x hp)) :
    selectorPhysicalGoodMask Q < 2^pcW x hp :=
  (walshWordIndex (mid x hp+outer x hp) fun i => decide (i ∈ Q.val)).isLt

theorem l2wSorted_eq (x : OracleInst) (hp : 0 < x.p) :
    l2wsF ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask)
      (2^pcW x hp) = l2wSorted x hp := by
  unfold l2wSorted
  refine l2ws_filter_range_eq_sort _ _ fun m hm => ?_
  obtain ⟨Q,-,rfl⟩ := Finset.mem_map.mp hm
  exact l2ws_mask_lt Q

theorem l2wSorted_length (x : OracleInst) (hp : 0 < x.p) : (l2wSorted x hp).length = pcB x hp := by
  unfold l2wSorted
  rw [Finset.length_sort,Finset.card_map]

set_option maxHeartbeats 8000000 in
theorem l2ws_main_imeets (L : LocatorPhase) (Cg : CatalogPhase) {base : ℕ} {P : Program}
    (hInst : Installed P base (l2wsLib L Cg base)) {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) {source mem : ℕ → ℤ} {live : Set ℤ} {fr₀ fr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr₀) (hPtr : freeBase x hp fr₀ ≤ fr)
    (hOk : (l2wsNeed L Cg (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    IMeets lim P (base+1) (d+1) (coverArgVals x hp fr₀ fr) mem live (l2wsMainTime L Cg x hp)
      (fun ret μ r => L2WSMainOut x hp fr mem live ret μ r) := by
  obtain ⟨-,hMn,hLay,hPow,hFill,hLi,hCi⟩ := l2wsLib_get hInst
  refine IMeets.of_body hMn ?_
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  obtain ⟨sz1,sz2,hcapN,hNn⟩ := l2ws_size (hp := hp) hn hs hIn.guard.2
  have hCells := hOk.cells
  have hDep := hOk.depth
  have hpN : parN pars = x.n := rfl
  simp only [l2wsNeed,hpN] at hCells hDep
  have okL : (L.need pars).Ok lim fr (d+2) := hOk.mono (by simp [l2wsNeed])
    (by simp only [l2wsNeed]; omega) (by simp only [l2wsNeed]; omega)
  have okC : (Cg.need pars).Ok lim fr (d+2) := hOk.mono (by simp [l2wsNeed])
    (by simp only [l2wsNeed]; omega) (by simp only [l2wsNeed]; omega)
  have hBc := pcB_le_cap x hp
  have hScr : pcScrBase x hp fr ≤ lim.space := by
    simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase] at sz1 ⊢; omega
  -- word bounds
  have hWord : ((2*x.n : ℕ) : ℤ)^132 ≤ lim.word := by push_cast; exact hIn.word
  have hWB := l2Lay_word_le (lim := lim) (x := x) hn hWord
  have std : Std lim := ⟨hIn.space,hWB 100 (by
    have : 1 ≤ (2*x.n)^2 := Nat.one_le_pow _ _ (by omega)
    calc 100 ≤ 2^100*1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ this)⟩
  have hNW : ((2^pcW x hp+2 : ℕ) : ℤ) ≤ lim.word := hWB _ (by
    have : x.n^2 ≤ (2*x.n)^2 := Nat.pow_le_pow_left (by omega) 2
    have h1 : 1 ≤ (2*x.n)^2 := Nat.one_le_pow _ _ (by omega)
    calc 2^pcW x hp+2 ≤ 65536*(2*x.n)^2+2*(2*x.n)^2 := by clear * - hNn this h1; omega
      _ ≤ 2^100*(2*x.n)^2 := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num))
  -- prelude
  obtain ⟨loc1,t0,live0,ht0,e0,regs⟩ := pcLayoutPre_exec (d := d+1) (b := base+2) (ptr := fr) hn hLay
    hIn (fun i _ => rfl) hScr (by omega)
  obtain ⟨rg0,rg13,rg14,_,_,_,_,rg19,rg20,rg21,_⟩ := regs
  have hIn0 := frontierP_inputFacts_mono hIn (fun z _ => rfl) e0.keeps
  -- the two phases
  obtain ⟨o1,t1,l1,ht1,hE1,hP1,hK1⟩ := pc_phase_call L hLi hn hIn0 hPtr okL trivial (by omega) rg0 23
  have hIn1 := frontierP_inputFacts_mono hIn0 (fun z hz => hK1 z (Or.inl (by omega))) hE1.keeps
  obtain ⟨o2,t2,l2,ht2,hE2,hP2,hK2⟩ := pc_phase_call Cg hCi hn hIn1 hPtr okC hP1 (by omega)
    (loc := Function.update loc1 23 (o1.loc 0))
    (fun i hi => by rw [Function.update_of_ne (by omega)]; exact rg0 i hi) 23
  have hLoc2 := hP1.mono (fun z h1 h2 => hK2 z (Or.inr ⟨h1,h2⟩)) hE2.keeps
  obtain ⟨hcnt,⟨blockAt,hAt,hOnto⟩,hcatL⟩ := hP2
  -- the tail
  set S := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask with hSdef
  have hu (i : ℕ) (hi : i ≠ 23) : Function.update (Function.update loc1 23 (o1.loc 0)) 23 (o2.loc 0) i =
      loc1 i := by rw [Function.update_of_ne hi,Function.update_of_ne hi]
  have hTail := l2ws_tail_iends (lim := lim) (P := P) (d := d+1) (b := base) hPow hFill std
    (by omega) (loc := Function.update (Function.update loc1 23 (o1.loc 0)) 23 (o2.loc 0))
    (μ := o2.mem) (r := l2) (Mm := mid x hp) (W := pcW x hp) (mat := pcMatBase x fr)
    (cat := pcCatBase x hp fr) (tab := pcTabBase x hp fr) (B := pcB x hp)
    (fun j => selectorPhysicalGoodMask (blockAt j)) S
    (by rw [hu 13 (by omega),rg13]) (by rw [hu 14 (by omega),rg14])
    (by rw [hu 19 (by omega),rg19]) (by rw [hu 20 (by omega),rg20]) (by rw [hu 21 (by omega),rg21])
    hcnt (fun j hj => (hAt j hj).2) (fun j _ => l2ws_mask_lt _)
    (fun u => by
      rw [hSdef,Finset.mem_map]
      constructor
      · rintro ⟨j,hj,rfl⟩; exact ⟨_,(hAt j hj).1,rfl⟩
      · rintro ⟨Q,hQ,rfl⟩
        obtain ⟨j,hj,rfl⟩ := hOnto Q hQ
        exact ⟨j,hj,rfl⟩)
    (by rw [hSdef,Finset.card_map])
    hcatL (by simp only [pcTabBase]; omega) (hBc.trans hcapN)
    (by simp only [pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega) hNW
    (by
      have : mid x hp*pcW x hp ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by simp [pcW])
      simp only [pcTabBase,pcCatBase,pcMatBase] at sz2 ⊢; omega)
  obtain ⟨σ',c,r',eT,hc,q0,qkeep,qseg,qval,qspan,qrec,qsub⟩ := hTail
  refine ⟨σ',_,r',.seq e0 (.seq hE1 (.seq hE2 eT)),?_,?_⟩
  · unfold l2wsMainTime
    omega
  -- the result
  have hlenF : (l2wsF S (2^pcW x hp)).length = pcB x hp := by
    rw [hSdef,l2wSorted_eq,l2wSorted_length]
  have hkeepF (z : ℕ) (hz : z < fr) : σ'.mem z = mem z := by
    rw [qkeep z (by simp only [pcTabBase,pcCatBase,pcMatBase]; omega),hK2 z (Or.inl hz),
      hK1 z (Or.inl hz)]
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  refine ⟨q0,hkeepF,qseg,⟨l2wSorted_length x hp,fun j hj => ?_,le_rfl,?_⟩,⟨fun i q => ?_,?_,?_⟩,
    qrec,?_⟩
  · have hj' : j < (l2wsF S (2^pcW x hp)).length := by omega
    rw [qval j hj',← List.getD_eq_getElem _ 0 hj',List.getD_eq_getElem?_getD,hSdef,l2wSorted_eq]
  · rw [← hlenF]; exact qspan
  · have hi := i.isLt; have hq := q.isLt
    have hlt : mid x hp*pcW x hp+i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
      calc mid x hp*pcW x hp+i.val*pcW x hp+q.val < mid x hp*pcW x hp+i.val*pcW x hp+pcW x hp := by
            omega
        _ = (mid x hp+i.val+1)*pcW x hp := by ring
        _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
    rw [show l2wsXi x hp fr+i.val*pcW x hp+q.val = pcMatBase x fr+mid x hp*pcW x hp+i.val*pcW x hp+q.val
      by simp only [l2wsXi]]
    rw [qkeep _ (by simp only [pcTabBase,pcCatBase]; omega)]
    exact hLoc2.2.1 i q
  · have : (mid x hp+outer x hp)*pcW x hp = pcW x hp*pcW x hp := by rw [← hW]
    simp only [l2wsRec,l2wsSrt,l2wsXi,pcTabBase,pcCatBase]
    have h2 : (mid x hp+outer x hp)*pcW x hp = mid x hp*pcW x hp + outer x hp*pcW x hp := Nat.add_mul _ _ _
    clear * - this h2; nlinarith [Nat.zero_le (pcCap x hp), Nat.zero_le (2^pcW x hp), Nat.zero_le (pcB x hp)]
  · intro i h0 h1
    apply qsub
    have hMW : (mid x hp : ℤ)*(pcW x hp)+(outer x hp)*(pcW x hp) = (pcW x hp : ℤ)*(pcW x hp) := by
      rw [hW]; push_cast; ring
    have h2 := hLoc2.2.2 ((mid x hp : ℤ)*(pcW x hp)+i) (by positivity) (by linarith)
    simp only [l2wsXi]; push_cast
    convert h2 using 1
    push_cast; ring
  · exact e0.keeps.trans (hE1.keeps.trans (hE2.keeps.trans qsub))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill words: the operand bound
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kw_walsh_abs {n : ℕ} (x p : Fin n → Bool) : |(binaryWalsh x p : ℤ)| ≤ 1 := by
  unfold binaryWalsh
  rw [Finset.abs_prod]
  apply Finset.prod_le_one (fun _ _ => abs_nonneg _)
  intro i _
  split_ifs <;> simp

/-- The transform of a band with entries in `[0,1]` has entries at most `2^k`. -/
theorem h2q3kw_transform_abs {M k : ℕ} (band : WalshBandTransform ℤ M k)
    (h : ∀ Q a f m, 0 ≤ band Q a f m ∧ band Q a f m ≤ 1) (Q a f m) :
    |walshTransformBand band Q a f m| ≤ 2^k := by
  unfold walshTransformBand
  calc |∑ b, binaryWalsh b f * band Q a b m| ≤ ∑ b : Fin k → Bool, |binaryWalsh b f * band Q a b m| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin k → Bool, (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul]
        have h1 := h2q3kw_walsh_abs b f
        have h2 := h Q a b m
        rw [abs_of_nonneg h2.1]
        nlinarith [abs_nonneg (binaryWalsh b f : ℤ)]
    _ = 2^k := by simp

theorem h2q3kw_gated_abs {M k : ℕ} {Region : Type*} (right : Bool) (band : WalshBandTransform ℤ M k)
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (i : Fin shiftsL.length) (j : Fin shiftsR.length)
    (regions : Finset Region) (sites : Region → Finset (Fin (M+k))) (cap : Region → ℕ)
    (h : ∀ Q a f m, 0 ≤ band Q a f m ∧ band Q a f m ≤ 1) (Q a f m) :
    |walshRegionalSourceGatedBand right band Γ shiftsL shiftsR i j regions sites cap Q a f m| ≤ 2^k := by
  unfold walshRegionalSourceGatedBand walshMaskBandByBlock walshTranslatedBand
  dsimp only
  split_ifs <;> first | exact h2q3kw_transform_abs band h _ _ _ _ | simp

theorem h2q3kw_operand_abs {M k : ℕ} {Region : Type*}
    (good : Finset (WalshBandBlock M k))
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2)) (Ξ : Matrix (Fin k) (Fin (M+k)) (ZMod 2))
    (left right : WalshBandTransform ℤ M k)
    (shiftsL shiftsR : List (Fin M → ZMod 2)) (regions : Finset Region)
    (sites : Region → Finset (Fin (M+k))) (capL capR : Region → ℕ)
    (i : Fin shiftsL.length) (j : Fin shiftsR.length) (run : ℤ)
    (hl : ∀ Q a f m, 0 ≤ left Q a f m ∧ left Q a f m ≤ 1)
    (hr : ∀ Q a f m, 0 ≤ right Q a f m ∧ right Q a f m ≤ 1) (u : WalshOperandWords (M+k)) :
    |(walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR
        i j run).1 u| ≤ 2^(M+k)*2^k ∧
    |(walshRegionalSourceGatedOperands good Γ Ξ left right shiftsL shiftsR regions sites capL capR
        i j run).2 u| ≤ 2^(M+k)*2^k := by
  have key : ∀ (rev : Bool) (band : WalshBandTransform ℤ M k),
      (∀ Q a f m, |band Q a f m| ≤ 2^k) → ∀ (u : WalshOperandWords (M+k)),
      |walshGlobalOperand rev good Γ Ξ band run u.1 u.2| ≤ 2^(M+k)*2^k := by
    intro rev band hb u
    unfold walshGlobalOperand
    split_ifs
    · rw [abs_mul]
      have h1 : |(2 : ℤ)^(alignedNormalRare u.1).card| ≤ 2^(M+k) := by
        rw [abs_of_nonneg (by positivity)]
        apply pow_le_pow_right₀ (by norm_num)
        calc (alignedNormalRare u.1).card ≤ Fintype.card (Fin (M+k)) := Finset.card_le_univ _
          _ = M+k := Fintype.card_fin _
      have h2 : |walshGlobalRead rev good Γ Ξ band u.1 u.2| ≤ 2^k := by
        unfold walshGlobalRead
        dsimp only
        split_ifs <;> first | exact hb _ _ _ _ | simp
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · simp
  have hk : (0:ℤ) ≤ 2^(M+k)*2^k := by positivity
  constructor
  · unfold walshRegionalSourceGatedOperands walshRegionalCrop
    dsimp only
    split_ifs
    · exact key _ _ (h2q3kw_gated_abs _ _ _ _ _ _ _ _ _ _ hl) u
    · simp
  · unfold walshRegionalSourceGatedOperands walshRegionalCrop
    dsimp only
    split_ifs
    · exact key _ _ (h2q3kw_gated_abs _ _ _ _ _ _ _ _ _ _ hr) u
    · simp

theorem h2q3kw_source_01 {x : OracleInst} [NeZero x.p] {index : ℕ}
    (layout : OraclePackedLayout x index) (right : Bool) (μ : ℕ → ℤ) {k : ℕ}
    (good : Finset (WalshBandBlock layout.middleBits k))
    (e : SelectorPhysicalSuffix good ≃ Fin (selectorPhysicalBandWidth good)) (band : ℕ)
    (Q a f m) : 0 ≤ layout.physicalWalshBand right μ good e band Q a f m ∧
      layout.physicalWalshBand right μ good e band Q a f m ≤ 1 := by
  unfold OraclePackedLayout.physicalWalshBand
  split_ifs with hQ
  · unfold OraclePackedLayout.physicalBandSource
    split_ifs
    · unfold fullFoldWalshRightOperand
      dsimp only
      split <;> first | (split_ifs <;> simp) | simp
    · unfold fullFoldWalshLeftOperand
      dsimp only
      split <;> first | (split_ifs <;> simp) | simp
  · simp

theorem h2q3kw_op_abs {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool)
    (u : WalshOperandWords (mid x hp+outer x hp)) :
    |h2Q3KOp hn source plan b hb z right u| ≤ 2^(mid x hp+outer x hp)*2^(outer x hp) := by
  unfold h2Q3KOp h2Q3KOps
  dsimp only
  cases right
  · simp only [Bool.false_eq_true, ite_false]
    refine (h2q3kw_operand_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ u).1
    · intro Q a f m; exact h2q3kw_source_01 (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp) _ source _ _ _ Q a f m
    · intro Q a f m; exact h2q3kw_source_01 (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp) _ source _ _ _ Q a f m
  · simp only [ite_true]
    refine (h2q3kw_operand_abs _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ u).2
    · intro Q a f m; exact h2q3kw_source_01 (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp) _ source _ _ _ Q a f m
    · intro Q a f m; exact h2q3kw_source_01 (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp) _ source _ _ _ Q a f m

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill words: the dictionary bound
-/

set_option linter.style.haveILetI false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kw_normW (l : Option (Bool × Bool)) (a : Fin 4) : |(highNormalWeight l a : ℤ)| ≤ 1 := by
  unfold highNormalWeight alignedNormalForm
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> fin_cases a <;> simp

theorem h2q3kw_oppW (l : Option (Bool × Bool)) (a : Fin 3) : |(highOppositeWeight l a : ℤ)| ≤ 2 := by
  unfold highOppositeWeight alignedOppositeForm
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> fin_cases a <;> simp

theorem h2q3kw_prodN {L : ℕ} (f : Fin L → Option (Bool × Bool)) (r : Fin L → Fin 4) :
    |∏ i, (highNormalWeight (f i) (r i) : ℤ)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => h2q3kw_normW _ _)

theorem h2q3kw_prodO {L : ℕ} (f : Fin L → Option (Bool × Bool)) (r : Fin L → Fin 3) :
    |∏ i, (highOppositeWeight (f i) (r i) : ℤ)| ≤ 2^L := by
  rw [Finset.abs_prod]
  calc ∏ i, |(highOppositeWeight (f i) (r i) : ℤ)| ≤ ∏ _i : Fin L, (2 : ℤ) :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => h2q3kw_oppW _ _)
    _ = 2^L := by simp

theorem h2q3kw_dict_abs {L : ℕ} (operand : WalshOperandWords L → ℤ) (B : ℤ)
    (hB : ∀ u, |operand u| ≤ B) (leaf : WalshSuffixLeaf L) :
    |highWalshLeftDictionary operand leaf| ≤ 12^L*2^L*B ∧
    |highWalshRightDictionary operand leaf| ≤ 12^L*2^L*B := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ => 0, fun _ => 0))
  have hcard : (Finset.univ : Finset (WalshOperandWords L)).card = 12^L := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun]
    simp [← mul_pow]
  have term : ∀ (c d : ℤ) (u : WalshOperandWords L), |c| ≤ 1 → |d| ≤ 2^L →
      |operand u * (c * d)| ≤ 2^L*B := by
    intro c d u hc hd
    rw [abs_mul, abs_mul]
    have := hB u
    have h2 : |c| * |d| ≤ 2^L := by
      calc |c| * |d| ≤ 1*2^L := mul_le_mul hc hd (abs_nonneg _) (by norm_num)
        _ = 2^L := one_mul _
    calc |operand u| * (|c| * |d|) ≤ B * 2^L :=
          mul_le_mul this h2 (by positivity) hB0
      _ = 2^L*B := mul_comm _ _
  constructor
  · unfold highWalshLeftDictionary
    calc _ ≤ ∑ u : WalshOperandWords L, |operand u * ((∏ i, highNormalWeight (leaf (.inl i)) (u.1 i)) *
          (∏ i, highOppositeWeight (leaf (.inr i)) (u.2 i)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : WalshOperandWords L, (2^L*B) :=
          Finset.sum_le_sum fun u _ => term _ _ u (h2q3kw_prodN _ _) (h2q3kw_prodO _ _)
      _ = 12^L*2^L*B := by rw [Finset.sum_const, hcard]; simp [mul_assoc]
  · unfold highWalshRightDictionary
    calc _ ≤ ∑ u : WalshOperandWords L, |operand u * ((∏ i, highOppositeWeight (leaf (.inl i)) (u.2 i)) *
          (∏ i, highNormalWeight (leaf (.inr i)) (u.1 i)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : WalshOperandWords L, (2^L*B) :=
          Finset.sum_le_sum fun u _ => by
            have := term (∏ i, (highNormalWeight (leaf (.inr i)) (u.1 i) : ℤ))
              (∏ i, (highOppositeWeight (leaf (.inl i)) (u.2 i) : ℤ)) u (h2q3kw_prodN _ _)
              (h2q3kw_prodO _ _)
            rwa [mul_comm (∏ i, (highNormalWeight (leaf (.inr i)) (u.1 i) : ℤ))] at this
      _ = 12^L*2^L*B := by rw [Finset.sum_const, hcard]; simp [mul_assoc]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Each native part is an `H2Q3SPart`, a relocatable library whose
callees are reached through the address record. A part with callees takes their clock
constants as arguments and may choose its own constant from them.

| part | procedures | needs | size |
|---|---|---|---|
| P1 `h2Q3S_p1_rank` | `rank(n,k)`: code of the `k`-th word of `allWords n` (most significant base-5 digit first, letters in `ltrs` order, re-coded by `h2QLetter`) | — | S |
| P2a `h2Q3S_p2a_wi` | `wiTab(u,wi)`: per code `q < 5^n`, decode `q`; `fullPath` (first catalog-`L` history inside `privSet q`); its depth-`j` truncation looked up in catalog `j` (fixed-width word compare); the shell masks | — | M |
| P2b `h2Q3S_p2b_pred` | `shaped`, `inc`, `elig`, `keyFits`, `route`: digit and mask arithmetic on codes | — | M/L |
| P3 `h2Q3S_p3_num` | `covHat`, `capHat` (with `mulUp`, `shrUp`, `powF` inline) | — | M |
| P3b `h2Q3S_p3b_consts` | `consts(u,sc)`: `eligCount`, `aboveCount`, `compatCount`, `listFactor`, then `rateK`, `tK`, `tR` | — | M |
| P4 `h2Q3S_p4_sets` | `sets(u,wi,p,s)`: candidates, cover pairs, routes, counters at `([], cands)` | P1, P2b | M/L |
| P5 `h2Q3S_p5_greedy` | `greedy(u,wi,p,s)`: delta test (`runFix_delta_iff`) on the counters, counter updates | P2b, P3 | L |
| P6 `h2Q3S_p6_complete` | `complete(u,wi,p,s)`: cover completion | P2b | M |
| P7a `h2Q3S_p7a_class` | `valid(g,τ,code)` and `ctx(g,τ,code,f,u,sc)` (menu table compiled from `C`) | P3b | M/L |
| P7b `h2Q3S_p7b_unitRun` | `unitRun(u,o)`: word table, then `sets`/`greedy`/`complete` per prefix, then the reversed copy | P2a, P4, P5, P6 | M |
| P7c `h2Q3S_p7c_driver` | the stage body: globals, loops over `(τ, code, f)`, `smpTab`, record, frames | P7a, P7b | L |

Math parts:
* `h2Q3S_clsOf_code` (S): class codes decode back to their classes.
* `h2Q3S_cost` (M/L): `h2Q3SmpWork ≤ KS·(h2Env+1)` on the regular set (as `h2Q3O_margCost`).
* `h2Q3S_caps` (M): work, cells and words are `≤ polyBound s k pars` under the size cap.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (S) Class codes decode back to their classes. -/
def h2Q3S_clsOf_code.stmt {F : ℕ} (fam : Mix.UnitFam F) (c : fam.Cls) (_ :
    h2Q3ClsOf fam (h2Q3ClsCode fam c) = c) :
    Prop := True

set_option linter.unusedVariables false in
/-- * `T ≤ |I|^{F-1}`, `NC = (nmax+1)^{F(L+1)}` and `nmax ≤ 11·mass+2` are `Dm^{o(1)}`
  (`h2Q3_T_le`, `h2Q3_ncls_le`);
* the catalogs are `≤ (n+2)^L·2^n` (`h2Q3_cat_le`);
* `625^{n_f}·2^{n_f} ≤ 2^{11 n_f}`, with `n_f ≤ |c|·h_f+2` and `h_f ≤ mass/F+1`, gives
  `Dm^{11|c|/F}·O(1) ≤ Dm^{ε/4}` by `hFε`;
* `Dm^{ε/4}·polylog ≤ n^{1/10^10} ≤ h2Env` above a threshold. -/
def h2Q3S_cost.stmt (C : MixCert) (ε : ℝ) (F : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11)
    (hFε : h2Q3MargConst C ≤ ε*F) (_ :
    ∃ KS N₀ : ℕ, ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
      (hc : D.AnchorsCapped) {T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ),
      @Fintype.card D.I D.fin ≤ h2QSites x hp → G.Sized →
      (∀ τ, UnitMatches C (G.fam τ) D.anchor) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      h2Q3SmpWork G NC ≤ KS*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **Polynomial caps for every input.** Under the size cap of a2 (`H2MGeoCap`), with units of
at most `sites` sites, the work, the cells and the word bound are at most `polyBound s k pars`.
Use `n_f ≤ sites`, `F ≤ sites`, `T·NC ≤ n+sites+1`, `L+1 ≤ |C.g.sizes|`, the catalog bound, and
`2^{sites} ≤ (4·s·p)^{11}` (`sites ≤ 2(mid+outer)`, `4^{mid} < 4·s·p`). -/
def h2Q3S_caps.stmt (C : MixCert) (_ :
    ∃ s k : ℕ, ∀ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
      {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC L : ℕ), H2MGeoCap C G →
      (∀ τ, (G.fam τ).L = L) → (∀ τ, h2Q3NC (G.fam τ) = NC) →
      (∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp) →
      h2Q3SmpWork G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3SmpCells G NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < T → h2Q3SUnitWord (h2QSites x hp) L ≤ polyBound s k (foldedScratchOracleTask.pars x))) :
    Prop := True

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (P1, S) Word ranks. -/
def h2Q3S_p1_rank.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.rank) (fun _ _ => True) (H2Q3SRankSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P2a, M) The word table. -/
def h2Q3S_p2a_wi.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.wiTab) (fun _ _ => True) (H2Q3SWiSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P2b, M/L) The five unit predicates. -/
def h2Q3S_p2b_pred.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 5 (fun A => ![A.shaped, A.inc, A.elig, A.keyFits, A.route])
      (fun _ _ => True) (H2Q3SPredSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P3, M) The fixed-point terms. -/
def h2Q3S_p3_num.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 2 (fun A => ![A.covHat, A.capHat]) (fun _ _ => True) (H2Q3SNumSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P3b, M) The unit constants `rateK`, `tK`, `tR`. -/
def h2Q3S_p3b_consts.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.consts) (fun _ _ => True) (H2Q3SConstSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P4, M/L) The prefix workspace at the start state. -/
def h2Q3S_p4_sets.stmt (c1 c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.sets)
      (fun A P => H2Q3SRankSpec c1 A P ∧ H2Q3SPredSpec c2 A P) (H2Q3SSetsSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P5, L) The fixed-point greedy pass on counters. -/
def h2Q3S_p5_greedy.stmt (c2 c3 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.greedy)
      (fun A P => H2Q3SPredSpec c2 A P ∧ H2Q3SNumSpec c3 A P) (H2Q3SGreedySpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P6, M) Cover completion. -/
def h2Q3S_p6_complete.stmt (c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.complete) (fun A P => H2Q3SPredSpec c2 A P)
      (H2Q3SCompleteSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P7a, M/L) Class validity and the unit context. -/
def h2Q3S_p7a_class.stmt (C : MixCert) (c3 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3 A P)
      (H2Q3SClassSpec C c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P7b, M) One unit: word table, prefixes, outputs. -/
def h2Q3S_p7b_unitRun.stmt (c2 c4 c5 c6 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.unitRun)
      (fun A P => H2Q3SWiSpec c2 A P ∧ H2Q3SSetsSpec c4 A P ∧ H2Q3SGreedySpec c5 A P ∧
        H2Q3SCompleteSpec c6 A P) (H2Q3SUnitRunSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (P7c, L) The stage body. -/
def h2Q3S_p7c_driver.stmt (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (c1 c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3SPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3SClassSpec C c1 A P ∧ H2Q3SUnitRunSpec c2 A P) (H2Q3SDriverSpec C Q ps c))) :
    Prop := True

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: counting lemmas for `h2Q3O_margCost`

* `MixSys.tot`: total keys of an owner system, with its value under `tagged`, `sigma`, `comap`,
  `restrict`, `pi` and `unitSys`.
* `h2Q3_out_le_keys`: `tags·Σ_{τ, valid c} h2Q3MargOut ≤ Σ_g keys` of the explicit owner.
* `h2Q3MargIn_le_baseCount`: the padded class array injects into `baseCount`.
* `h2Q3_pre_card_le`: `#prefixes ≤ (n+2)^L·2^n`.
-/

namespace APSPResearch
namespace Mix

open scoped BigOperators

namespace MixSys

universe u v

variable {Q : Type u} {B : Type v}

/-- Total number of keys of an owner system. -/
def tot (S : MixSys Q B) : ℕ := ∑ g : S.G, Fintype.card (S.K g)

theorem tot_tagged {T : ℕ} (S : MixSys Q B) (tag : Q → Fin T) :
    (S.tagged tag).tot = S.tot*T := by
  unfold tot tagged
  simp only [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  refine (Finset.sum_congr rfl fun _ _ => Fintype.card_congr' rfl).trans
    (b := ∑ _x : Fin T, Fintype.card (S.K g)) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

theorem tot_sigma {C : Type} [Fintype C] [DecidableEq C] (S : C → MixSys Q B) (cls : Q → B → C) :
    (sigma S cls).tot = ∑ c, (S c).tot := by
  unfold tot sigma
  exact Fintype.sum_sigma _

theorem tot_comap {Q' : Type u} {B' : Type v} (S : MixSys Q B) (fq : Q' → Q) (fb : B' → B) :
    (S.comap fq fb).tot = S.tot := rfl

theorem tot_restrict (S : MixSys Q B) (P : Q → Prop) : (S.restrict P).tot = S.tot := rfl

theorem tot_pi {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type u} {Bi : ι → Type v}
    (S : ∀ i, MixSys (Qi i) (Bi i)) : (pi S).tot = ∏ i, (S i).tot := by
  unfold tot pi
  simp only [Fintype.card_pi]
  exact (Fintype.prod_sum fun i g => Fintype.card ((S i).K g)).symm

end MixSys

open Classical in
theorem unitSys_tot_ge {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    ∑ g : A.Grp S, Fintype.card {κ : UnitAct.RawKey U // A.FitsG ρ S g κ} ≤ (A.unitSys ρ S).tot := by
  unfold MixSys.tot UnitAct.unitSys
  refine Finset.sum_le_sum fun g _ => ?_
  simp only [Fintype.card_option]
  exact (le_of_eq (Fintype.card_congr' rfl)).trans (Nat.le_succ _)

end Mix

namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

open Classical in
/-- A valid class: `h2Q3MargOut ≤` the total keys of the class system. -/
theorem h2Q3_out_le_classTot {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (hv : fam.ValidCls anchor c) :
    h2Q3MargOut fam pol smp c ≤ (fam.classSys anchor pol smp c).tot := by
  have e : fam.classSys anchor pol smp c = Mix.MixSys.pi (Qi := fun f => Mix.Word (fam.U f).n)
      (Bi := fun f => Mix.Word (fam.U f).n)
      (fun f => (fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f)) := by
    rw [Mix.UnitFam.classSys]; simp only [hv, ↓reduceIte]
  rw [e, Mix.MixSys.tot_pi]
  unfold h2Q3MargOut
  exact Finset.prod_le_prod' fun f _ => (le_of_eq (Finset.sum_congr rfl fun g _ =>
    Fintype.card_congr' rfl)).trans (Mix.unitSys_tot_ge _ _ _)

open Classical in
/-- The keys of the explicit owner are the total keys of its owner system. -/
theorem h2Q3Owner_keys_sum (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g = (ownerSys C G sel smp hreq).tot := by
  unfold h2Q3Owner toOwner H2MOwner.keys Mix.MixSys.tot
  exact (Equiv.sum_comp (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm
    (fun g => Fintype.card ((ownerSys C G sel smp hreq).K g)))

open Classical in
/-- (out side) `tags·Σ_{τ, valid c} out ≤ Σ_g keys`. -/
theorem h2Q3_out_le_keys (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ) :
    (∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)*D.tags ≤
      ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g := by
  rw [h2Q3Owner_keys_sum]
  unfold ownerSys
  rw [Mix.MixSys.tot_tagged, Mix.MixSys.tot_sigma]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun τ _ => ?_)
  unfold partSys
  rw [Mix.MixSys.tot_restrict, Mix.MixSys.tot_comap]
  unfold Mix.UnitFam.globalSys
  rw [Mix.MixSys.tot_sigma]
  refine (Finset.sum_le_sum fun c hc => h2Q3_out_le_classTot _ _ _ _ c
    (Finset.mem_filter.mp hc).2).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- (in side) The padded class array injects into `baseCount`. -/
theorem h2Q3MargIn_le_baseCount {F : ℕ} (fam : Mix.UnitFam F) (anchor : ℕ) (c : fam.Cls)
    (hv : fam.ValidCls anchor c) : h2Q3MargIn fam c ≤ fam.baseCount anchor := by
  unfold h2Q3MargIn Mix.UnitFam.baseCount
  refine Fintype.card_le_of_injective (fun b => ⟨b.1, ?_⟩) ?_
  · have h := Finset.sum_congr rfl fun f (_ : f ∈ Finset.univ) => b.2 f
    rw [Finset.sum_add_distrib, hv.1] at h
    unfold Mix.UnitFam.mass
    omega
  · intro b b' hb
    simp only [Subtype.mk.injEq] at hb
    exact Subtype.ext hb

/-- Prefixes of an action: `|catalog j| ≤ (n+2)^L·2^n`. -/
theorem h2Q3_pre_card_le {U : Mix.UnitSpec} (A : Mix.UnitAct U) :
    (Fintype.card A.Pre : ℝ) ≤ ((U.n : ℝ)+2)^U.L*2^U.n := by
  have hj := A.hj
  have hs : U.sizes A.j ≤ U.h := (U.hmono hj).trans U.hsize
  have h := Mix.UnitSpec.catalog_length_le_done U A.j hs
  simp only [Fintype.card_fin]
  refine h.trans ?_
  have h1 : ((U.n : ℝ)+2)^A.j ≤ ((U.n : ℝ)+2)^U.L :=
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg U.n : (0 : ℝ) ≤ U.n)]) hj
  have hc : (1 : ℝ) ≤ U.h.choose (U.sizes A.j) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hs).ne'
  have h2 : ((U.n.choose (U.sizes A.j) : ℝ)/U.h.choose (U.sizes A.j)) ≤ 2^U.n := by
    rw [div_le_iff₀ (by linarith)]
    have : (U.n.choose (U.sizes A.j) : ℝ) ≤ 2^U.n := by
      exact_mod_cast Nat.choose_le_two_pow U.n _
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) U.n]
  exact mul_le_mul h1 h2 (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by positivity)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: unit-level size bounds

For a unit with `n ≤ S` sites and `L+1 ≤ ℓ`, every size of the samples format is at most a power
of `W = 128 (ℓ+2) 2^S`.
-/

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

/-- The common size base. -/
def h2Q3SW (ℓ S : ℕ) : ℕ := 128*(ℓ+2)*2^S

theorem h2Q3SW_ge (ℓ S : ℕ) : 128 ≤ h2Q3SW ℓ S := by
  unfold h2Q3SW
  have : 1 ≤ 2^S := Nat.one_le_two_pow
  nlinarith

theorem h2Q3S_cat_len (U : UnitSpec) (t : ℕ) (ht : t ≤ U.L) :
    (U.catalog t).length ≤ (U.n+2)^t*2^U.n := by
  have hs : U.sizes t ≤ U.h := (U.hmono ht).trans U.hsize
  have h := UnitSpec.catalog_length_le_done U t hs
  have hc : (1 : ℝ) ≤ U.h.choose (U.sizes t) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.choose_pos hs).ne'
  have h2 : ((U.n.choose (U.sizes t) : ℝ)/U.h.choose (U.sizes t)) ≤ 2^U.n := by
    rw [div_le_iff₀ (by linarith)]
    have : (U.n.choose (U.sizes t) : ℝ) ≤ 2^U.n := by
      exact_mod_cast Nat.choose_le_two_pow U.n _
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) U.n]
  have h3 : ((U.catalog t).length : ℝ) ≤ ((U.n+2)^t*2^U.n : ℕ) := by
    push_cast
    refine h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  exact_mod_cast h3

theorem h2Q3S_catS_le (U : UnitSpec) :
    h2Q3SCatS U ≤ (U.L+1)*((U.n+2)^U.L*2^U.n) := by
  unfold h2Q3SCatS
  calc ∑ t ∈ Finset.range (U.L+1), (U.catalog t).length
      ≤ ∑ _t ∈ Finset.range (U.L+1), (U.n+2)^U.L*2^U.n := by
        refine Finset.sum_le_sum fun t ht => ?_
        have htL : t ≤ U.L := by simpa [Nat.lt_succ_iff] using Finset.mem_range.mp ht
        exact (h2Q3S_cat_len U t htL).trans
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) htL))
    _ = _ := by simp

theorem h2Q3SW_pow_succ (ℓ S e : ℕ) : (h2Q3SW ℓ S)^e+2 ≤ (h2Q3SW ℓ S)^(e+1) := by
  have W2 := h2Q3SW_ge ℓ S
  have h1 : 1 ≤ (h2Q3SW ℓ S)^e := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]; nlinarith

section Bounds

variable (U : UnitSpec) (ℓ S : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ)

include hn in
theorem h2Q3SW_n : U.n+2 ≤ h2Q3SW ℓ S := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  unfold h2Q3SW; nlinarith

include hL in
theorem h2Q3SW_L : U.L+8 ≤ h2Q3SW ℓ S := by
  have h1 : 1 ≤ 2^S := Nat.one_le_two_pow
  unfold h2Q3SW; nlinarith

include hn in
theorem h2Q3SW_two : 2^U.n ≤ h2Q3SW ℓ S := by
  have h1 : 2^U.n ≤ 2^S := Nat.pow_le_pow_right (by omega) hn
  have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by positivity)
  unfold h2Q3SW; omega

include hn in
theorem h2Q3SW_pw (b e : ℕ) (hb : b ≤ 2^e) : b^U.n ≤ (h2Q3SW ℓ S)^e := by
  calc b^U.n ≤ (2^e)^U.n := Nat.pow_le_pow_left hb _
    _ ≤ (2^e)^S := Nat.pow_le_pow_right (by positivity) hn
    _ = (2^S)^e := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ _ := Nat.pow_le_pow_left (by unfold h2Q3SW; nlinarith [Nat.one_le_two_pow (n := S)]) _

include hn hL in
theorem h2Q3SW_catS : h2Q3SCatS U ≤ (h2Q3SW ℓ S)^(ℓ+1) := by
  have W2 := h2Q3SW_ge ℓ S
  refine (h2Q3S_catS_le U).trans ?_
  have a1 : U.L+1 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a2 : (U.n+2)^U.L ≤ (h2Q3SW ℓ S)^U.L := Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _
  have a3 := h2Q3SW_two U ℓ S hn
  calc (U.L+1)*((U.n+2)^U.L*2^U.n) ≤ (h2Q3SW ℓ S)*((h2Q3SW ℓ S)^U.L*(h2Q3SW ℓ S)) :=
        Nat.mul_le_mul a1 (Nat.mul_le_mul a2 a3)
    _ = (h2Q3SW ℓ S)^(U.L+2) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

include hn hL in
theorem h2Q3SW_UW : h2Q3SUW U ≤ (h2Q3SW ℓ S)^(ℓ+15) := by
  have W2 := h2Q3SW_ge ℓ S
  have c := h2Q3SW_catS U ℓ S hn hL
  have a1 : h2Q3SCatS U+1 ≤ (h2Q3SW ℓ S)^(ℓ+2) := by
    have : (h2Q3SW ℓ S)^(ℓ+1)+2 ≤ (h2Q3SW ℓ S)^(ℓ+2) := h2Q3SW_pow_succ ℓ S (ℓ+1)
    omega
  have a2 : U.n+1 ≤ h2Q3SW ℓ S := by have := h2Q3SW_n U ℓ S hn; omega
  have a3 : U.L+2 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a4 : 625^U.n ≤ (h2Q3SW ℓ S)^10 := h2Q3SW_pw U ℓ S hn 625 10 (by norm_num)
  unfold h2Q3SUW
  calc (h2Q3SCatS U+1)*(U.n+1)^2*(U.L+2)*625^U.n
      ≤ (h2Q3SW ℓ S)^(ℓ+2)*(h2Q3SW ℓ S)^2*(h2Q3SW ℓ S)*(h2Q3SW ℓ S)^10 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul a1 (Nat.pow_le_pow_left a2 2)) a3) a4
    _ = _ := by ring

include hn hL in
theorem h2Q3SW_cellsU : h2Q3SCellsU U ≤ (h2Q3SW ℓ S)^(ℓ+9) := by
  have W2 := h2Q3SW_ge ℓ S
  have c := h2Q3SW_catS U ℓ S hn hL
  have a1 : h2Q3SCatS U+2 ≤ (h2Q3SW ℓ S)^(ℓ+2) := by
    have : (h2Q3SW ℓ S)^(ℓ+1)+2 ≤ (h2Q3SW ℓ S)^(ℓ+2) := h2Q3SW_pow_succ ℓ S (ℓ+1)
    omega
  have a3 : U.L+4 ≤ h2Q3SW ℓ S := by have := h2Q3SW_L U ℓ S hL; omega
  have a4 : 25^U.n ≤ (h2Q3SW ℓ S)^5 := h2Q3SW_pw U ℓ S hn 25 5 (by norm_num)
  have a5 : 64+16*25^U.n ≤ (h2Q3SW ℓ S)^6 := by
    have : 1 ≤ 25^U.n := Nat.one_le_pow _ _ (by norm_num)
    calc 64+16*25^U.n ≤ 128*25^U.n := by omega
      _ ≤ (h2Q3SW ℓ S)*(h2Q3SW ℓ S)^5 := Nat.mul_le_mul W2 a4
      _ = _ := by ring
  unfold h2Q3SCellsU
  calc (h2Q3SCatS U+2)*(U.L+4)*(64+16*25^U.n)
      ≤ (h2Q3SW ℓ S)^(ℓ+2)*(h2Q3SW ℓ S)*(h2Q3SW ℓ S)^6 :=
        Nat.mul_le_mul (Nat.mul_le_mul a1 a3) a5
    _ = _ := by ring

include hn hL in
theorem h2Q3SW_word : h2Q3SUnitWord U.n U.L ≤ (h2Q3SW ℓ S)^(ℓ+23) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 : (U.n+2)^(U.L+8) ≤ (h2Q3SW ℓ S)^(ℓ+7) :=
    (Nat.pow_le_pow_left (h2Q3SW_n U ℓ S hn) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
  have a2 : 2^(14*U.n+10) ≤ (h2Q3SW ℓ S)^16 := by
    have : 2^(14*U.n+10) = (2^14)^U.n*2^10 := by rw [pow_add, pow_mul]
    rw [this]
    have h1 : (2^14)^U.n ≤ (h2Q3SW ℓ S)^14 := h2Q3SW_pw U ℓ S hn _ 14 (by norm_num)
    calc (2^14)^U.n*2^10 ≤ (h2Q3SW ℓ S)^14*(h2Q3SW ℓ S)^2 :=
          Nat.mul_le_mul h1 (by
            calc 2^10 ≤ 128*128 := by norm_num
              _ ≤ _ := by nlinarith)
      _ = _ := by ring
  unfold h2Q3SUnitWord
  calc (U.n+2)^(U.L+8)*2^(14*U.n+10) ≤ (h2Q3SW ℓ S)^(ℓ+7)*(h2Q3SW ℓ S)^16 :=
        Nat.mul_le_mul a1 a2
    _ = _ := by ring

end Bounds

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: asymptotic lemmas for `h2Q3O_margCost`

* `h2Q3_poly_le_two_pow`: `K·(m+1)^k ≤ 2^{s·m}` eventually, for `s > 0`.
* `h2Q3_mid_large`: `mid` is eventually large on regular instances.
* `h2Q3_sites_le`: the descriptor's site count is at most `24·(mid+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Polynomials are eventually below any positive exponential. -/
theorem h2Q3_poly_le_two_pow (K : ℝ) (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m → K*((m : ℝ)+1)^k ≤ (2 : ℝ)^(s*m) := by
  have hb : 0 < s*Real.log 2 := mul_pos hs (Real.log_pos (by norm_num))
  set c0 : ℝ := 1/((|K|+1)*Real.exp (s*Real.log 2)) with hc0
  have hc0p : 0 < c0 := by positivity
  have h1 := (isLittleO_pow_exp_pos_mul_atTop k hb).bound hc0p
  have h2 : Tendsto (fun m : ℕ => (m : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  obtain ⟨M₀,hM⟩ := eventually_atTop.mp (h2.eventually h1)
  refine ⟨M₀,fun m hm => ?_⟩
  have h := hM m hm
  simp only [Real.norm_eq_abs] at h
  have hx : 0 ≤ (m : ℝ)+1 := by positivity
  rw [abs_of_nonneg (pow_nonneg hx k), abs_of_pos (Real.exp_pos _)] at h
  have e1 : Real.exp (s*Real.log 2*((m : ℝ)+1)) =
      Real.exp (s*Real.log 2)*(2 : ℝ)^(s*m) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1
    ring
  rw [e1] at h
  have hE : 0 < (2 : ℝ)^(s*m) := by positivity
  have hEb : 0 < Real.exp (s*Real.log 2) := Real.exp_pos _
  have hK1 : 0 < |K|+1 := by positivity
  calc K*((m : ℝ)+1)^k ≤ |K| * ((m : ℝ)+1)^k :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hx k)
    _ ≤ |K| * (c0*(Real.exp (s*Real.log 2)*(2 : ℝ)^(s*m))) :=
        mul_le_mul_of_nonneg_left h (abs_nonneg K)
    _ = |K| / (|K|+1)*(2 : ℝ)^(s*m) := by
        rw [hc0]
        field_simp
    _ ≤ (2 : ℝ)^(s*m) := by
        have : |K| / (|K|+1) ≤ 1 := by
          rw [div_le_one hK1]
          linarith
        nlinarith

/-- `mid` is eventually large on instances with `s = fullFoldWitnessBlock n`. -/
theorem h2Q3_mid_large (M₀ : ℕ) : ∃ N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
    N₀ ≤ x.n → x.s = fullFoldWitnessBlock x.n → M₀ ≤ mid x hp := by
  have hb : 0 < fullFoldWitnessBlockExponent := by
    unfold fullFoldWitnessBlockExponent
    norm_num
  have ht : Tendsto (fun n : ℕ => (n : ℝ)^fullFoldWitnessBlockExponent) atTop atTop :=
    (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp (ht.eventually_ge_atTop ((4 : ℝ)^M₀))
  refine ⟨max N₁ 1,fun x _ hp hn hs => ?_⟩
  have hn1 : 1 ≤ x.n := le_trans (le_max_right _ _) hn
  have h1 := hN₁ x.n (le_trans (le_max_left _ _) hn)
  have h2 := (fullFoldWitnessBlock_bounds hn1).1
  rw [← hs] at h2
  have h3 : x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
  have h4 : x.s*x.p ≤ 4^(mid x hp) := Nat.le_pow_clog (by norm_num) _
  have h5 : ((4 : ℝ)^M₀) ≤ ((4^(mid x hp) : ℕ) : ℝ) := by
    refine h1.trans (h2.trans ?_)
    exact_mod_cast h3.trans h4
  have h6 : 4^M₀ ≤ 4^(mid x hp) := by exact_mod_cast h5
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h6

/-- The descriptor's site count is at most `24·(mid+1)`. -/
theorem h2Q3_sites_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    (h2QSites x hp : ℝ) ≤ 24*((mid x hp : ℝ)+1) := by
  have hm : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
  have e : h2QSites x hp = 2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    unfold h2QSites outer
    omega
  rw [e]
  push_cast
  nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Samples math: polynomial caps for every input (`h2Q3S_caps`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2Q3SW_nL (U : UnitSpec) (ℓ S : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ) :
    U.n+U.L+2 ≤ h2Q3SW ℓ S := by
  have h1 : S < 2^S := Nat.lt_two_pow_self
  have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by positivity)
  have h3 : ℓ+2 ≤ 128*(ℓ+2)*2^S := by
    have : 1 ≤ 2^S := Nat.one_le_two_pow
    nlinarith
  have h4 : 2^S + (ℓ+2) ≤ 128*(ℓ+2)*2^S := by
    have : 1 ≤ 2^S := Nat.one_le_two_pow
    nlinarith
  unfold h2Q3SW; omega

/-- One term of the work sum. -/
theorem h2Q3SW_term (U : UnitSpec) (ℓ S F : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ) (hF : F ≤ S) :
    (F+1)*(U.L+2) + (U.n+U.L+2)^3 + h2Q3SUW U ≤ (h2Q3SW ℓ S)^(ℓ+16) := by
  have W2 := h2Q3SW_ge ℓ S
  have hS : S+1 ≤ h2Q3SW ℓ S := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by positivity)
    unfold h2Q3SW; omega
  have a1 : (F+1)*(U.L+2) ≤ (h2Q3SW ℓ S)^2 := by
    have := h2Q3SW_L U ℓ S hL
    calc (F+1)*(U.L+2) ≤ (h2Q3SW ℓ S)*(h2Q3SW ℓ S) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring
  have a2 : (U.n+U.L+2)^3 ≤ (h2Q3SW ℓ S)^3 := Nat.pow_le_pow_left (h2Q3SW_nL U ℓ S hn hL) _
  have a3 := h2Q3SW_UW U ℓ S hn hL
  have p2 : (h2Q3SW ℓ S)^2 ≤ (h2Q3SW ℓ S)^(ℓ+15) := Nat.pow_le_pow_right (by omega) (by omega)
  have p3 : (h2Q3SW ℓ S)^3 ≤ (h2Q3SW ℓ S)^(ℓ+15) := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (h2Q3SW ℓ S)^(ℓ+16) = (h2Q3SW ℓ S)^(ℓ+15)*(h2Q3SW ℓ S) := by ring
  have h1 : 1 ≤ (h2Q3SW ℓ S)^(ℓ+15) := Nat.one_le_pow _ _ (by omega)
  rw [e]; nlinarith

/-- One term of the cells sum. -/
theorem h2Q3SW_cterm (U : UnitSpec) (ℓ S : ℕ) (hn : U.n ≤ S) (hL : U.L+1 ≤ ℓ) :
    h2Q3SCellsU U + h2Q3SCtxW U.L + (U.n+U.L+8) ≤ (h2Q3SW ℓ S)^(ℓ+11) := by
  have W2 := h2Q3SW_ge ℓ S
  have a1 := h2Q3SW_cellsU U ℓ S hn hL
  have a2 : h2Q3SCtxW U.L ≤ 3*h2Q3SW ℓ S := by
    have := h2Q3SW_L U ℓ S hL
    unfold h2Q3SCtxW; omega
  have a3 : U.n+U.L+8 ≤ 2*h2Q3SW ℓ S := by
    have := h2Q3SW_nL U ℓ S hn hL; omega
  have h1 : (h2Q3SW ℓ S) ≤ (h2Q3SW ℓ S)^(ℓ+9) := by
    calc h2Q3SW ℓ S = (h2Q3SW ℓ S)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have e : (h2Q3SW ℓ S)^(ℓ+11) = (h2Q3SW ℓ S)^(ℓ+9)*(h2Q3SW ℓ S)^2 := by ring
  have h4 : 128 ≤ (h2Q3SW ℓ S)^2 := by nlinarith
  rw [e]; nlinarith


theorem h2Q3S_arith_work (T NC F n S W B : ℕ) (hTN : T*NC ≤ n+S+1) (hNC : 1 ≤ NC) (hF : F ≤ S)
    (hS : S+1 ≤ W) (hB : W^2 ≤ B) (hW : 128 ≤ W) :
    (T+1)*(S+1)*(F+1) + NC*(T*F*B) ≤ (n+2)*W^5*B := by
  have hT : T ≤ n+S+1 := le_trans (Nat.le_mul_of_pos_right _ hNC) hTN
  have h1 : n+S+2 ≤ (n+2)*W := by nlinarith
  have h2 : (S+1)*(F+1) ≤ W*W := Nat.mul_le_mul hS (by omega)
  have hB1 : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h3 : (T+1)*(S+1)*(F+1) ≤ (n+2)*W*(W*W) := by
    calc (T+1)*(S+1)*(F+1) = (T+1)*((S+1)*(F+1)) := by ring
      _ ≤ ((n+2)*W)*(W*W) := Nat.mul_le_mul (by omega) h2
  have h4 : NC*(T*F*B) = (T*NC)*F*B := by ring
  have h5 : (T*NC)*F*B ≤ ((n+2)*W)*W*B := by
    refine Nat.mul_le_mul (Nat.mul_le_mul (by nlinarith) (by omega)) le_rfl
  have hW1 : 1 ≤ W := by omega
  have h7 : (n+2)*W*(W*W) ≤ (n+2)*W^4*B := by
    have : W*W*W ≤ W^4*B := by
      have e : W^4 = W*W*W*W := by ring
      calc W*W*W ≤ W^4 := by rw [e]; exact Nat.le_mul_of_pos_right _ hW1
        _ ≤ W^4*B := Nat.le_mul_of_pos_right _ hB1
    calc (n+2)*W*(W*W) = (n+2)*(W*W*W) := by ring
      _ ≤ (n+2)*(W^4*B) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have h8 : ((n+2)*W)*W*B ≤ (n+2)*W^4*B := by
    have : W*W ≤ W^4 := by
      have e : W^4 = W*W*(W*W) := by ring
      rw [e]; exact Nat.le_mul_of_pos_right _ (by positivity)
    calc ((n+2)*W)*W*B = (n+2)*(W*W)*B := by ring
      _ ≤ (n+2)*W^4*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have h9 : (n+2)*W^4*B + (n+2)*W^4*B ≤ (n+2)*W^5*B := by
    have e : (n+2)*W^5*B = (n+2)*W^4*B*W := by ring
    rw [e]; nlinarith [Nat.zero_le ((n+2)*W^4*B)]
  rw [h4]; omega

section Family

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (NC : ℕ) (hcap : H2MGeoCap C G)
  (hNC : ∀ τ, h2Q3NC (G.fam τ) = NC) (hn : ∀ τ f, ((G.fam τ).U f).n ≤ h2QSites x hp)

include hcap hNC in
theorem h2Q3S_TN : T*NC ≤ x.n+h2QSites x hp+1 := by
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · simp [h0]
  · have := (hcap.2 ⟨0, hT⟩).2
    rw [← hNC ⟨0, hT⟩]
    exact this

include hNC in
theorem h2Q3S_NC1 (hT : 0 < T) : 1 ≤ NC := by
  rw [← hNC ⟨0, hT⟩]
  exact Nat.one_le_pow _ _ (Nat.succ_pos _)

include hcap hNC hn in
theorem h2Q3S_work_le :
    h2Q3SmpWork G NC ≤ (x.n+2)*(h2Q3SW (C.g.sizes.length) (h2QSites x hp))^5 *
      (h2Q3SW (C.g.sizes.length) (h2QSites x hp))^(C.g.sizes.length+16) := by
  set ℓ := C.g.sizes.length
  set S := h2QSites x hp
  have hS : S+1 ≤ h2Q3SW ℓ S := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by positivity)
    unfold h2Q3SW; omega
  have W2 := h2Q3SW_ge ℓ S
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · subst h0
    unfold h2Q3SmpWork
    simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, one_mul]
    have hF := hcap.1
    have : (S+1)*(F+1) ≤ h2Q3SW ℓ S * h2Q3SW ℓ S := Nat.mul_le_mul hS (by omega)
    have hB1 : 1 ≤ (h2Q3SW ℓ S)^(ℓ+16) := Nat.one_le_pow _ _ (by omega)
    calc (S+1)*(F+1) ≤ h2Q3SW ℓ S * h2Q3SW ℓ S := this
      _ ≤ (h2Q3SW ℓ S)^5 := by
        have e : (h2Q3SW ℓ S)^5 = h2Q3SW ℓ S * h2Q3SW ℓ S * (h2Q3SW ℓ S)^3 := by ring
        rw [e]; exact Nat.le_mul_of_pos_right _ (by positivity)
      _ = 1*(h2Q3SW ℓ S)^5*1 := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hB1
  · have hTN := h2Q3S_TN C G NC hcap hNC
    have hNC1 := h2Q3S_NC1 G NC hNC hT
    have hterm : ∀ τ : Fin T, ∀ f : Fin F, (F+1)*(((G.fam τ).U f).L+2) +
        (((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3 + h2Q3SUW ((G.fam τ).U f) ≤
        (h2Q3SW ℓ S)^(ℓ+16) := by
      intro τ f
      have hL : ((G.fam τ).U f).L+1 ≤ ℓ := by rw [(G.fam τ).hL f]; exact (hcap.2 τ).1
      exact h2Q3SW_term _ ℓ S F (hn τ f) hL hcap.1
    have hsum : ∑ τ : Fin T, ∑ f : Fin F, ((F+1)*(((G.fam τ).U f).L+2) +
        (((G.fam τ).U f).n+((G.fam τ).U f).L+2)^3 + h2Q3SUW ((G.fam τ).U f)) ≤
        T*F*(h2Q3SW ℓ S)^(ℓ+16) := by
      calc _ ≤ ∑ _τ : Fin T, F*(h2Q3SW ℓ S)^(ℓ+16) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            calc _ ≤ ∑ _f : Fin F, (h2Q3SW ℓ S)^(ℓ+16) :=
                  Finset.sum_le_sum fun f _ => hterm τ f
              _ = _ := by simp
        _ = _ := by simp; ring
    have := h2Q3S_arith_work T NC F x.n S (h2Q3SW ℓ S) ((h2Q3SW ℓ S)^(ℓ+16)) hTN hNC1 hcap.1 hS
      (Nat.pow_le_pow_right (by omega) (by omega)) W2
    unfold h2Q3SmpWork
    exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum) _) this

include hcap hNC hn in
theorem h2Q3S_cells_le :
    h2Q3SmpCells G NC ≤ (x.n+2)*(h2Q3SW (C.g.sizes.length) (h2QSites x hp))^6 *
      (h2Q3SW (C.g.sizes.length) (h2QSites x hp))^(C.g.sizes.length+11) := by
  set ℓ := C.g.sizes.length
  set S := h2QSites x hp
  have hS : S+1 ≤ h2Q3SW ℓ S := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by positivity)
    unfold h2Q3SW; omega
  have W2 := h2Q3SW_ge ℓ S
  have hB1 : 1 ≤ (h2Q3SW ℓ S)^(ℓ+11) := Nat.one_le_pow _ _ (by omega)
  have hW6 : (h2Q3SW ℓ S)^6 = h2Q3SW ℓ S*(h2Q3SW ℓ S)^5 := by ring
  rcases Nat.eq_zero_or_pos T with h0 | hT
  · subst h0
    unfold h2Q3SmpCells
    simp only [zero_add, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero, zero_mul]
    have hF : F ≤ S := hcap.1
    have h5 : 128 ≤ (h2Q3SW ℓ S)^5 := by
      calc 128 ≤ h2Q3SW ℓ S := W2
        _ = (h2Q3SW ℓ S)^1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    calc 32+(0+1)*(F+1)+0 ≤ 1*(h2Q3SW ℓ S)^6*1 := by
          rw [hW6]; simp only [one_mul, mul_one]; nlinarith
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hB1
  · have hTN := h2Q3S_TN C G NC hcap hNC
    have hNC1 := h2Q3S_NC1 G NC hNC hT
    have hterm : ∀ τ : Fin T, ∀ f : Fin F, h2Q3SCellsU ((G.fam τ).U f) +
        h2Q3SCtxW ((G.fam τ).U f).L + (((G.fam τ).U f).n+((G.fam τ).U f).L+8) ≤
        (h2Q3SW ℓ S)^(ℓ+11) := by
      intro τ f
      have hL : ((G.fam τ).U f).L+1 ≤ ℓ := by rw [(G.fam τ).hL f]; exact (hcap.2 τ).1
      exact h2Q3SW_cterm _ ℓ S (hn τ f) hL
    have hsum : ∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f) +
        h2Q3SCtxW ((G.fam τ).U f).L + (((G.fam τ).U f).n+((G.fam τ).U f).L+8)) ≤
        T*F*(h2Q3SW ℓ S)^(ℓ+11) := by
      calc _ ≤ ∑ _τ : Fin T, F*(h2Q3SW ℓ S)^(ℓ+11) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            calc _ ≤ ∑ _f : Fin F, (h2Q3SW ℓ S)^(ℓ+11) :=
                  Finset.sum_le_sum fun f _ => hterm τ f
              _ = _ := by simp
        _ = _ := by simp; ring
    have key := h2Q3S_arith_work T NC F x.n S (h2Q3SW ℓ S) ((h2Q3SW ℓ S)^(ℓ+11)) hTN hNC1
      hcap.1 hS (Nat.pow_le_pow_right (by omega) (by omega)) W2
    set B := (h2Q3SW ℓ S)^(ℓ+11)
    set W := h2Q3SW ℓ S
    have x1 : (T+1)*(F+1) ≤ (T+1)*(S+1)*(F+1) := by
      calc (T+1)*(F+1) = (T+1)*1*(F+1) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) le_rfl
    have x2 : T*NC*F ≤ NC*(T*F*B) := by
      calc T*NC*F = NC*(T*F*1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hB1)
    have x3 : NC*(∑ τ : Fin T, ∑ f : Fin F, (h2Q3SCellsU ((G.fam τ).U f) +
        h2Q3SCtxW ((G.fam τ).U f).L + (((G.fam τ).U f).n+((G.fam τ).U f).L+8))) ≤
        NC*(T*F*B) := Nat.mul_le_mul_left _ hsum
    have hY : 128 ≤ (x.n+2)*W^5*B := by
      have : 128 ≤ W^5 := by
        calc 128 ≤ W := W2
          _ = W^1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
      calc 128 ≤ 1*W^5*1 := by omega
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) le_rfl) hB1
    unfold h2Q3SmpCells
    have e6 : (x.n+2)*W^6*B = W*((x.n+2)*W^5*B) := by ring
    rw [e6]
    nlinarith

end Family

theorem h2Q3S_four_mid (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    4^(mid x hp) ≤ 4*((x.s+1)*(x.p+1)) := by
  have e : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  rw [e]
  rcases Nat.lt_or_ge 1 (x.s*x.p) with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
    obtain ⟨k, hk⟩ : ∃ k, Nat.clog 4 (x.s*x.p) = k+1 :=
      ⟨(Nat.clog 4 (x.s*x.p)).pred, by
        have : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) h
        exact (Nat.succ_pred_eq_of_pos this).symm⟩
    rw [hk] at h1 ⊢
    simp only [Nat.pred_succ] at h1
    rw [pow_succ]
    have : x.s*x.p ≤ (x.s+1)*(x.p+1) := by nlinarith
    omega
  · have : Nat.clog 4 (x.s*x.p) = 0 := Nat.clog_of_right_le_one h 4
    rw [this]
    have : 1 ≤ (x.s+1)*(x.p+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega

private theorem h2q3s_tsq (Q : ℕ) : 2^24*(4*Q)^12 = 2^48*Q^12 := by
  rw [mul_pow]; ring

private theorem h2q3s_wq (ℓ Q : ℕ) : 2^(ℓ+8)*(2^48*Q^12) = 2^(ℓ+56)*Q^12 := by
  ring

theorem h2Q3S_two_sites (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    2^(h2QSites x hp) ≤ 2^48*((x.s+1)*(x.p+1))^12 := by
  have h1 : h2QSites x hp ≤ 24*(mid x hp+1) := by
    have := h2Q3_sites_le x hp
    exact_mod_cast this
  have h2 : 2^(h2QSites x hp) ≤ 2^(24*(mid x hp+1)) := Nat.pow_le_pow_right (by norm_num) h1
  have h3 : 2^(24*(mid x hp+1)) = 2^24*(4^(mid x hp))^12 := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
  have h4 := h2Q3S_four_mid x hp
  have h5 : (4^(mid x hp))^12 ≤ (4*((x.s+1)*(x.p+1)))^12 := Nat.pow_le_pow_left h4 _
  calc 2^(h2QSites x hp) ≤ 2^24*(4^(mid x hp))^12 := h3 ▸ h2
    _ ≤ 2^24*(4*((x.s+1)*(x.p+1)))^12 := Nat.mul_le_mul_left _ h5
    _ = _ := h2q3s_tsq _

theorem h2Q3S_W_le (ℓ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2Q3SW ℓ (h2QSites x hp) ≤ 2^(ℓ+56)*((x.s+1)*(x.p+1))^12 := by
  have h1 := h2Q3S_two_sites x hp
  have h2 : 128*(ℓ+2) ≤ 2^(ℓ+8) := by
    have : ℓ+1 < 2^(ℓ+1) := Nat.lt_two_pow_self
    calc 128*(ℓ+2) ≤ 2^7*2^(ℓ+1) := by omega
      _ = 2^(ℓ+8) := by ring
  unfold h2Q3SW
  calc 128*(ℓ+2)*2^(h2QSites x hp) ≤ 2^(ℓ+8)*(2^48*((x.s+1)*(x.p+1))^12) :=
        Nat.mul_le_mul h2 h1
    _ = _ := h2q3s_wq _ _

theorem h2Q3S_pb (y E ℓ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hy : y ≤ (x.n+2)*(h2Q3SW ℓ (h2QSites x hp))^E) :
    y ≤ Light.polyBound ((ℓ+56)*E+1) (12*E+1) (foldedScratchOracleTask.pars x) := by
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  rw [hu]
  unfold Light.polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set PP := (x.n+1)*((u+1)*((x.s+1)*(x.p+1))) with hPP
  have hQ : (x.s+1)*(x.p+1) ≤ PP := by
    rw [hPP]
    exact le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < u+1))
      (Nat.le_mul_of_pos_left _ (by positivity : 0 < x.n+1))
  have hn1 : x.n+1 ≤ PP := by
    have : 1 ≤ (u+1)*((x.s+1)*(x.p+1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    rw [hPP]; nlinarith
  have hW := h2Q3S_W_le ℓ x hp
  have h1 : (h2Q3SW ℓ (h2QSites x hp))^E ≤ (2^(ℓ+56)*((x.s+1)*(x.p+1))^12)^E :=
    Nat.pow_le_pow_left hW _
  have h2 : (2^(ℓ+56)*((x.s+1)*(x.p+1))^12)^E = 2^((ℓ+56)*E)*((x.s+1)*(x.p+1))^(12*E) := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 12 E]
  have h3 : ((x.s+1)*(x.p+1))^(12*E) ≤ PP^(12*E) := Nat.pow_le_pow_left hQ _
  calc y ≤ (x.n+2)*(h2Q3SW ℓ (h2QSites x hp))^E := hy
    _ ≤ (2*(x.n+1))*(2^((ℓ+56)*E)*PP^(12*E)) := by
        refine Nat.mul_le_mul (by omega) ?_
        rw [h2] at h1
        exact h1.trans (Nat.mul_le_mul_left _ h3)
    _ = 2^((ℓ+56)*E+1)*((x.n+1)*PP^(12*E)) := by ring
    _ ≤ 2^((ℓ+56)*E+1)*(PP^(12*E+1)) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [pow_succ, mul_comm (PP^(12*E))]
        exact Nat.mul_le_mul_right _ hn1

theorem h2Q3S_caps_done : stub_pi% @h2Q3S_caps.stmt := by
  intro C
  set ℓ := C.g.sizes.length
  refine ⟨(ℓ+56)*(ℓ+23)+1, 12*(ℓ+23)+1, ?_⟩
  intro x _ hp D hc F T G NC L hcap hL hNC hn
  have hS := h2Q3S_work_le C G NC hcap hNC hn
  have hC := h2Q3S_cells_le C G NC hcap hNC hn
  set W := h2Q3SW ℓ (h2QSites x hp)
  have W2 : 128 ≤ W := h2Q3SW_ge _ _
  have hm : ∀ e, e ≤ ℓ+23 → (x.n+2)*W^(e) ≤ (x.n+2)*W^(ℓ+23) := fun e he =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) he)
  refine ⟨?_, ?_, ?_⟩
  · refine h2Q3S_pb _ (ℓ+23) ℓ x hp ?_
    refine hS.trans ?_
    have : (x.n+2)*W^5*W^(ℓ+16) = (x.n+2)*W^(ℓ+21) := by ring
    rw [this]; exact hm _ (by omega)
  · refine h2Q3S_pb _ (ℓ+23) ℓ x hp ?_
    refine hC.trans ?_
    have : (x.n+2)*W^6*W^(ℓ+11) = (x.n+2)*W^(ℓ+17) := by ring
    rw [this]; exact hm _ (by omega)
  · intro hT
    refine h2Q3S_pb _ (ℓ+23) ℓ x hp ?_
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hL1 : L+1 ≤ ℓ := by
      have := (hcap.2 ⟨0, hT⟩).1
      rwa [hL ⟨0, hT⟩] at this
    have := h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    refine le_trans this ?_
    exact Nat.le_mul_of_pos_left _ (by omega)

end

end Frontier
end APSPResearch



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill words: `h2Q3K_words`
-/

set_option linter.style.haveILetI false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3kw_W_eq (n : ℕ) : polyBound h2Q3ValK h2Q3ValK [n] = 2^4096*(n+1)^4096 := by
  simp [Light.polyBound, h2Q3ValK]

/-- `2^(7·sites+5) ≤ h2Q3KW`. -/
theorem h2q3kw_pow_le_W (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hs : 1 ≤ x.s)
    (hsp : (x.s*x.p)^4 ≤ x.n) : 2^(7*h2QSites x hp+5) ≤ h2Q3KW x := by
  have h2 := h2Q3S_two_sites x hp
  have hsp1 : 1 ≤ x.s*x.p := Nat.mul_pos hs hp
  have h4 : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp
  have hQ : (x.s+1)*(x.p+1) ≤ 4*(x.n+1) := by nlinarith
  have h7 : (2^(h2QSites x hp))^7 ≤ (2^48*((x.s+1)*(x.p+1))^12)^7 := Nat.pow_le_pow_left h2 _
  have h8 : ((x.s+1)*(x.p+1))^84 ≤ (4*(x.n+1))^84 := Nat.pow_le_pow_left hQ _
  have h9 : (n : ℕ) → 1 ≤ n+1 := fun n => by omega
  have e1 : 2^(7*h2QSites x hp+5) = 2^5*(2^(h2QSites x hp))^7 := by
    rw [← pow_mul, ← pow_add]; ring_nf
  have e2 : ∀ Q : ℕ, (2^48*Q^12)^7 = 2^336*Q^84 := fun Q => by ring
  have e3 : ∀ N : ℕ, (4*N)^84 = 2^168*N^84 := fun N => by ring
  have e4 : ∀ X : ℕ, 2^5*(2^336*(2^168*X)) = 2^509*X := fun X => by ring
  have h10 : (x.n+1)^84 ≤ (x.n+1)^4096 := Nat.pow_le_pow_right (by omega) (by norm_num)
  unfold h2Q3KW
  rw [h2q3kw_W_eq, e1]
  calc 2^5*(2^(h2QSites x hp))^7 ≤ 2^5*(2^336*((x.s+1)*(x.p+1))^84) := by
        rw [← e2]; exact Nat.mul_le_mul_left _ h7
    _ ≤ 2^5*(2^336*(2^168*(x.n+1)^84)) := by
        rw [← e3]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h8)
    _ = 2^509*(x.n+1)^84 := e4 _
    _ ≤ 2^4096*(x.n+1)^4096 := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num)) h10

/-- (words, math M) The value bounds of the fill. `B = 2^(mid+2·outer)`. -/
theorem h2Q3K_words {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hs : 1 ≤ x.s) (hsp : (x.s*x.p)^4 ≤ x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) :
    ∃ B : ℕ, (∀ (z : Fin (h2QReqs x hp)) (right : Bool) u,
        |h2Q3KOp hn source plan b hb z right u| ≤ B) ∧
      (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ) ≤ h2Q3KW x ∧
      ∀ (D : H2ADict x hp) (z : Fin (h2QReqs x hp)) (w : D.I → Option (Bool × Bool)) (right : Bool),
        |h2Q3KDictVal D right (h2Q3KOp hn source plan b hb z right) w| ≤ h2Q3KW x ∧
        |h2Q3KDictVal D false (h2Q3KOp hn source plan b hb z false) w *
            h2Q3KDictVal D true (h2Q3KOp hn source plan b hb z true) w| ≤ h2Q3KW x := by
  set L := mid x hp+outer x hp with hL
  have hS : h2QSites x hp = L+L := rfl
  have hout : outer x hp ≤ L := by omega
  have hW := h2q3kw_pow_le_W x hp hs hsp
  rw [hS] at hW
  refine ⟨2^L*2^(outer x hp), fun z right u => ?_, ?_, fun D z w right => ?_⟩
  · have := h2q3kw_op_abs hn source plan b hb z right u
    exact_mod_cast this
  · have h1 : 2^L*2^(outer x hp) ≤ 2^(L+L) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : (2^L*2^(outer x hp)+1)*16^(L+L+1) ≤ 2^(7*(L+L)+5) := by
      have a1 : 2^L*2^(outer x hp)+1 ≤ 2^(L+L+1) := by
        have : 1 ≤ 2^(L+L) := Nat.one_le_two_pow
        rw [pow_succ]; omega
      have a2 : 16^(L+L+1) = 2^(4*(L+L)+4) := by
        rw [show (16:ℕ) = 2^4 by norm_num, ← pow_mul]; ring_nf
      rw [a2]
      calc _ ≤ 2^(L+L+1)*2^(4*(L+L)+4) := Nat.mul_le_mul_right _ a1
        _ = 2^(5*(L+L)+5) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [hS]
    have : (((2^L*2^(outer x hp)+1)*16^(L+L+1) : ℕ) : ℤ) ≤ ((2^(7*(L+L)+5) : ℕ) : ℤ) :=
      by exact_mod_cast h2
    exact this.trans (by exact_mod_cast hW)
  · have hBd : ∀ u, |h2Q3KOp hn source plan b hb z right u| ≤ ((2^L*2^(outer x hp) : ℕ) : ℤ) := by
      intro u
      have := h2q3kw_op_abs hn source plan b hb z right u
      exact_mod_cast this
    have hBd' : ∀ (r : Bool) u, |h2Q3KOp hn source plan b hb z r u| ≤
        ((2^L*2^(outer x hp) : ℕ) : ℤ) := by
      intro r u
      have := h2q3kw_op_abs hn source plan b hb z r u
      exact_mod_cast this
    have hd : ∀ r : Bool, |h2Q3KDictVal D r (h2Q3KOp hn source plan b hb z r) w| ≤
        ((12^L*2^L*(2^L*2^(outer x hp)) : ℕ) : ℤ) := by
      intro r
      have := h2q3kw_dict_abs (L := L) (h2Q3KOp hn source plan b hb z r)
        ((2^L*2^(outer x hp) : ℕ) : ℤ) (hBd' r) (w ∘ D.position)
      unfold h2Q3KDictVal
      cases r
      · simpa using this.1
      · simpa using this.2
    have hnat : 12^L*2^L*(2^L*2^(outer x hp)) ≤ 2^(7*(L+L)+5) := by
      have b1 : 12^L ≤ 2^(4*L) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
      calc 12^L*2^L*(2^L*2^(outer x hp)) ≤ 2^(4*L)*2^L*(2^L*2^L) := by
            apply Nat.mul_le_mul (Nat.mul_le_mul b1 le_rfl)
            exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) hout)
        _ = 2^(7*L) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hnat2 : (12^L*2^L*(2^L*2^(outer x hp)))*(12^L*2^L*(2^L*2^(outer x hp))) ≤
        2^(7*(L+L)+5) := by
      calc _ ≤ 2^(7*L)*2^(7*L) := by
            have : 12^L*2^L*(2^L*2^(outer x hp)) ≤ 2^(7*L) := by
              have b1 : 12^L ≤ 2^(4*L) := by
                rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
              calc 12^L*2^L*(2^L*2^(outer x hp)) ≤ 2^(4*L)*2^L*(2^L*2^L) := by
                    apply Nat.mul_le_mul (Nat.mul_le_mul b1 le_rfl)
                    exact Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by norm_num) hout)
                _ = 2^(7*L) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
            exact Nat.mul_le_mul this this
        _ = 2^(7*(L+L)) := by rw [← pow_add]; ring_nf
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hWz : ((2^(7*(L+L)+5) : ℕ) : ℤ) ≤ (h2Q3KW x : ℤ) := by exact_mod_cast hW
    constructor
    · exact (hd right).trans (by exact_mod_cast hnat.trans (by exact_mod_cast hWz))
    · rw [abs_mul]
      calc _ ≤ ((12^L*2^L*(2^L*2^(outer x hp)) : ℕ) : ℤ) * ((12^L*2^L*(2^L*2^(outer x hp)) : ℕ) : ℤ) :=
            mul_le_mul (hd false) (hd true) (abs_nonneg _) (by positivity)
        _ = (((12^L*2^L*(2^L*2^(outer x hp)))*(12^L*2^L*(2^L*2^(outer x hp))) : ℕ) : ℤ) := by push_cast; ring
        _ ≤ _ := by exact_mod_cast hnat2.trans (by exact_mod_cast hWz)

theorem h2q3kw_ctx_facts {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) :
    1 ≤ x.s ∧ x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨fr0, stop, hF, -⟩ := h
  have hg := hF.1.guard
  exact ⟨hF.1.pre.2.1, hg.1.1.1, hg.2.2⟩

/-- The words facts from the tabs record (the context of the words record). -/
theorem h2q3kw_of_rec {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live) :
    1 ≤ x.s ∧ x.p ≤ x.n ∧ (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨ctx, red, -, -, -, -, hc, -⟩ := h.2.2.2.2.1.2.2.2.2.1
  exact h2q3kw_ctx_facts hc

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bases` (M2): the rank mathematics
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3m2_wordRank_val {A : Type*} {q : ℕ} (digit : A ≃ Fin q) :
    ∀ (n : ℕ) (w : Fin n → A),
      ((alignedWordRank digit n) w).val = ∑ j : Fin n, (digit (w j)).val * q^j.val
  | 0, w => by simp [alignedWordRank]
  | n+1, w => by
    rw [Fin.sum_univ_succ]
    have ih := h2q3m2_wordRank_val digit n (Fin.tail w)
    simp only [alignedWordRank, Equiv.trans_apply, Equiv.prodComm_apply, Equiv.prodCongr_apply,
      finProdFinEquiv_apply_val, finCongr_apply, Fin.val_cast, Prod.map_apply, Prod.swap_prod_mk]
    have h1 : ((Fin.consEquiv fun _ : Fin (n+1) => A).symm w) = (w 0, Fin.tail w) := rfl
    rw [h1]
    simp only [Prod.swap_prod_mk, Prod.map_apply, ih, Fin.tail, pow_zero, mul_one, Fin.val_zero]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [pow_succ]; ring

/-- The order isomorphism used inside `alignedMaskCode`. -/
def h2q3m2Ordered (I : Type*) [Fintype I] [LinearOrder I] : I ≃ Fin (Fintype.card I) :=
  (Equiv.subtypeUnivEquiv (p := fun i : I => i ∈ (Finset.univ : Finset I))
      (fun _ => Finset.mem_univ _)).symm.trans
      ((Finset.univ.orderIsoOfFin Finset.card_univ).symm.toEquiv)

theorem h2q3m2_maskCode_val {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) :
    (alignedMaskCode mask).val = ∑ i ∈ mask, 2^((h2q3m2Ordered I i).val) := by
  unfold alignedMaskCode
  simp only [Equiv.trans_apply]
  rw [h2q3m2_wordRank_val]
  have e2 : ∀ j : Fin (Fintype.card I), ((finTwoEquiv.symm (decide ((h2q3m2Ordered I).symm j ∈ mask)) :
      Fin 2) : ℕ)*2^j.val = if (h2q3m2Ordered I).symm j ∈ mask then 2^j.val else 0 := by
    intro j; by_cases h : (h2q3m2Ordered I).symm j ∈ mask
    · simp [h]; rfl
    · simp [h]; rfl
  trans ∑ j : Fin (Fintype.card I), if (h2q3m2Ordered I).symm j ∈ mask then 2^j.val else 0
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e2 j]; rfl
  rw [← Equiv.sum_comp (h2q3m2Ordered I)]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_ite_mem Finset.univ mask, Finset.univ_inter]


theorem h2q3m2_ordered_mono (I : Type*) [Fintype I] [LinearOrder I] :
    StrictMono (h2q3m2Ordered I) := by
  intro a b hab
  have := (Finset.univ.orderIsoOfFin (Finset.card_univ (α := I))).symm.strictMono
    (show (⟨a, Finset.mem_univ a⟩ : (Finset.univ : Finset I)) < ⟨b, Finset.mem_univ b⟩ from hab)
  exact this

theorem h2q3m2_ordered_eq {I : Type*} [Fintype I] [LinearOrder I]
    (e : I ≃ Fin (Fintype.card I)) (he : StrictMono e) (i : I) :
    (e i).val = (h2q3m2Ordered I i).val := by
  let o1 : I ≃o Fin (Fintype.card I) := { e with map_rel_iff' := he.le_iff_le }
  let o2 : I ≃o Fin (Fintype.card I) :=
    { h2q3m2Ordered I with map_rel_iff' := (h2q3m2_ordered_mono I).le_iff_le }
  have : o1 = o2 := Subsingleton.elim _ _
  exact congrArg (fun o : I ≃o Fin (Fintype.card I) => (o i).val) this

theorem h2q3m2_rank_card {α : Type*} [Fintype α] [LinearOrder α] {k : ℕ} (φ : α ≃o Fin k)
    (a : α) : (φ a).val = (Finset.univ.filter (· < a)).card := by
  have h : (Finset.univ.filter (· < a)).map φ.toEquiv.toEmbedding = Finset.Iio (φ a) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact φ.strictMono hz
    · intro hy; exact ⟨φ.symm y, by simpa using φ.symm.strictMono hy, by simp⟩
  rw [← Finset.card_map φ.toEquiv.toEmbedding, h, Fin.card_Iio]

theorem h2q3m2_ordRank_val {I : Type*} [Fintype I] [LinearOrder I] (mask : Finset I) (i : I)
    (hi : i ∉ mask) :
    (alignedOrdinarySiteRank mask ⟨i, hi⟩).val = ((Finset.univ.filter (· ∉ mask)).filter (· < i)).card := by
  unfold alignedOrdinarySiteRank
  simp only [Equiv.trans_apply]
  have := h2q3m2_rank_card ((maskᶜ).orderIsoOfFin (Finset.card_compl mask)).symm
    (⟨i, by simpa using hi⟩ : (maskᶜ : Finset I))
  refine this.trans ?_
  refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨Finset.mem_compl.mp x.2, hx⟩
  · intro x _ y _ h; exact Subtype.ext h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨⟨y, by simpa using hy.1⟩, by simpa using hy.2, rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section



theorem h2q3m2_sigmaCongrLeft'_snd {α₁ α₂ : Type*} {β : α₁ → Type*} (f : α₁ ≃ α₂)
    (x : Σ a, β a) : HEq (Equiv.sigmaCongrLeft' f x).2 x.2 := by
  unfold Equiv.sigmaCongrLeft'
  simp only [Equiv.sigmaCongrLeft, Equiv.symm_mk]
  exact eqRec_heq _ _

theorem h2q3m2_label_val {I B : Type*} [Fintype I] [LinearOrder I] (a b : Finset I) (hab : a = b)
    (g : {i : I // i ∉ a} → B) (g' : {i : I // i ∉ b} → B) (hg : HEq g g')
    (F : ∀ c : Finset I, (Fin (Fintype.card I - c.card) → B) → ℕ) :
    F b (fun j => g' ((alignedOrdinarySiteRank b).symm j)) =
      F a (fun j => g ((alignedOrdinarySiteRank a).symm j)) := by
  subst hab
  rw [← eq_of_heq hg]

theorem h2q3m2_key_snd {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (β : {base // AlignedBaseWithinCaps sites cap base}) :
    ((alignedCappedBaseOffsetKey sites cap β).1 = alignedMaskCode (alignedBasePrivateSites β.val)) ∧
    ((alignedCappedBaseOffsetKey sites cap β).2.val =
      (alignedLabelRank _ (fun j : Fin (Fintype.card I - (alignedBasePrivateSites β.val).card) =>
        (β.val ((alignedOrdinarySiteRank (alignedBasePrivateSites β.val)).symm j).val).getD
          (false, false))).val) := by
  constructor
  · rfl
  · unfold alignedCappedBaseOffsetKey
    set a := alignedBasePrivateSites β.val with ha
    let x := alignedCappedBaseKeyEquiv sites cap β
    have hx1 : x.1.val = a := rfl
    have hx2 : x.2 = fun i => (β.val i.val).getD (false, false) := rfl
    refine (h2q3m2_label_val a _ ?_ (fun i => (β.val i.val).getD (false,false)) _ ?_
      (fun c h => (alignedLabelRank _ h).val))
    · exact (alignedMaskCode.symm_apply_apply a).symm
    · exact (h2q3m2_sigmaCongrLeft'_snd _ x).symm

/-- **The rank formula**: offset of the mask's block plus the base-four label rank. -/
theorem h2q3m2_rank_val {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (offsets : Vector ℕ (2 ^ Fintype.card I + 1))
    (h : offsets = alignedBlockOffsets (alignedMaskBlockSize sites cap))
    (β : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetRank sites cap offsets h β).val =
      offsets.get (alignedMaskCode (alignedBasePrivateSites β.val)).castSucc +
      (alignedLabelRank _ (fun j : Fin (Fintype.card I - (alignedBasePrivateSites β.val).card) =>
        (β.val ((alignedOrdinarySiteRank (alignedBasePrivateSites β.val)).symm j).val).getD
          (false, false))).val := by
  obtain ⟨h1, h2⟩ := h2q3m2_key_snd sites cap β
  have : (alignedCappedBaseOffsetRank sites cap offsets h β).val =
      offsets.get (alignedCappedBaseOffsetKey sites cap β).1.castSucc +
        (alignedCappedBaseOffsetKey sites cap β).2.val := rfl
  rw [this, h2, h1]

/-- The base-four digit of a letter `1..4` (letters `1,3,2,4` are digits `0,1,2,3`). -/
def h2q3m2Dig (l : ℕ) : ℕ := (l-1)%2*2+(l-1)/2

theorem h2q3m2_digit_val (a b : Bool) :
    (((finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)
      (a, b) : Fin 4).val = h2q3m2Dig (h2QLetter (some (a, b))) := by
  cases a <;> cases b <;> simp [h2q3m2Dig, h2QLetter] <;> rfl

theorem h2q3m2_label_sum (n : ℕ) (w : Fin n → Bool × Bool) :
    (alignedLabelRank n w).val = ∑ j : Fin n, h2q3m2Dig (h2QLetter (some (w j))) * 4^j.val := by
  unfold alignedLabelRank
  rw [h2q3m2_wordRank_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [h2q3m2_digit_val]

theorem h2q3m2_pos_sum {I : Type*} [Fintype I] [LinearOrder I] (β : I → Option (Bool × Bool)) :
    (alignedLabelRank _ (fun j : Fin (Fintype.card I - (alignedBasePrivateSites β).card) =>
        (β ((alignedOrdinarySiteRank (alignedBasePrivateSites β)).symm j).val).getD
          (false, false))).val =
      ∑ i ∈ Finset.univ.filter (fun i => β i ≠ none), h2q3m2Dig (h2QLetter (β i)) *
        4^((Finset.univ.filter (fun i' => β i' ≠ none ∧ i' < i)).card) := by
  rw [h2q3m2_label_sum]
  rw [← Equiv.sum_comp (alignedOrdinarySiteRank (alignedBasePrivateSites β)).symm.symm]
  simp only [Equiv.symm_symm, Equiv.symm_apply_apply]
  have hmem : ∀ i, i ∉ alignedBasePrivateSites β ↔ β i ≠ none := by
    intro i; simp [alignedBasePrivateSites]
  rw [Finset.sum_subtype (Finset.univ.filter (fun i => β i ≠ none))
    (p := fun i => i ∉ alignedBasePrivateSites β)
    (by intro i; simp [hmem]) (fun i => h2q3m2Dig (h2QLetter (β i)) *
        4^((Finset.univ.filter (fun i' => β i' ≠ none ∧ i' < i)).card))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.2
  have hne : β i.val ≠ none := (hmem _).mp hi
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hne
  rw [h2q3m2_ordRank_val _ _ hi]
  simp only [hv, Option.getD_some]
  congr 3
  ext i'
  simp [alignedBasePrivateSites]

theorem h2q3m2_offset_sum {m : ℕ} (size : Fin m → ℕ) (c : Fin m) :
    (alignedBlockOffsets size).get c.castSucc =
      ∑ c' ∈ Finset.univ.filter (· < c), size c' := by
  rw [alignedBlockOffsets_eq_sum]
  refine Finset.sum_bij (fun j _ => Fin.castLE (Nat.le_of_lt_succ c.castSucc.isLt) j) ?_ ?_ ?_ ?_
  · intro j _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact j.isLt
  · intro a _ b _ h; simpa [Fin.ext_iff] using h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    replace hb : b.val < c.val := hb
    exact ⟨⟨b.val, hb⟩, Finset.mem_univ _, by simp⟩
  · intro j _; rfl

theorem h2q3m2_ordered_val {I : Type*} [Fintype I] [LinearOrder I] (i : I) :
    (h2q3m2Ordered I i).val = (Finset.univ.filter (· < i)).card :=
  h2q3m2_rank_card
    ({ h2q3m2Ordered I with map_rel_iff' := (h2q3m2_ordered_mono I).le_iff_le } : I ≃o _) i

theorem h2q3m2_code_val {I : Type*} [Fintype I] [LinearOrder I] (β : I → Option (Bool × Bool)) :
    (alignedMaskCode (alignedBasePrivateSites β)).val =
      ∑ i ∈ Finset.univ.filter (fun i => β i = none), 2^((Finset.univ.filter (· < i)).card) := by
  rw [h2q3m2_maskCode_val]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2q3m2_ordered_val]

/-- **The rank formula in site sums**: the rank of a capped base is the total size of the blocks of
the valid masks below its mask code plus its label position. -/
theorem h2q3m2_rank_formula {I G : Type*} [Fintype I] [LinearOrder I]
    (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (β : {base // AlignedBaseWithinCaps sites cap base}) :
    (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl β).val =
      ∑ c' ∈ Finset.univ.filter (· < alignedMaskCode (alignedBasePrivateSites β.val)),
        alignedMaskBlockSize sites cap c' +
      ∑ i ∈ Finset.univ.filter (fun i => β.val i ≠ none),
        h2q3m2Dig (h2QLetter (β.val i)) *
          4^((Finset.univ.filter (fun i' => β.val i' ≠ none ∧ i' < i)).card) := by
  rw [h2q3m2_rank_val, h2q3m2_offset_sum, h2q3m2_pos_sum]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: generic order-isomorphism transport of the capped bank
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Generic

variable {I J G : Type*} [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J]

/-- Mask codes over `I` as mask codes over `J`. -/
def h2q3klCast (φ : I ≃ J) : Fin (2^Fintype.card I) → Fin (2^Fintype.card J) :=
  Fin.cast (by rw [Fintype.card_congr φ])

theorem h2q3kl_lt_card (φ : I ≃ J) (hφ : StrictMono φ) (i : I) :
    (Finset.univ.filter (· < φ i)).card = (Finset.univ.filter (· < i)).card := by
  rw [← Finset.card_map φ.toEmbedding]
  congr 1
  ext y
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy
    refine ⟨φ.symm y, ?_, by simp⟩
    have : φ (φ.symm y) < φ i := by simpa using hy
    exact hφ.lt_iff_lt.mp this
  · rintro ⟨z, hz, rfl⟩; exact hφ.lt_iff_lt.mpr hz

theorem h2q3kl_ordered (φ : I ≃ J) (hφ : StrictMono φ) (i : I) :
    (h2q3m2Ordered J (φ i)).val = (h2q3m2Ordered I i).val := by
  rw [h2q3m2_ordered_val, h2q3m2_ordered_val, h2q3kl_lt_card φ hφ]

theorem h2q3kl_code_map (φ : I ≃ J) (hφ : StrictMono φ) (m : Finset I) :
    (alignedMaskCode (m.map φ.toEmbedding)).val = (alignedMaskCode m).val := by
  rw [h2q3m2_maskCode_val, h2q3m2_maskCode_val, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [h2q3kl_ordered φ hφ]

theorem h2q3kl_code_cast (φ : I ≃ J) (hφ : StrictMono φ) (m : Finset I) :
    alignedMaskCode (m.map φ.toEmbedding) = h2q3klCast φ (alignedMaskCode m) :=
  Fin.ext (h2q3kl_code_map φ hφ m)

theorem h2q3kl_mask_symm (φ : I ≃ J) (hφ : StrictMono φ) (c : Fin (2^Fintype.card I)) :
    alignedMaskCode.symm (h2q3klCast φ c) = (alignedMaskCode.symm c).map φ.toEmbedding := by
  apply alignedMaskCode.injective
  rw [Equiv.apply_symm_apply, h2q3kl_code_cast φ hφ, Equiv.apply_symm_apply]

theorem h2q3kl_size (φ : I ≃ J) (hφ : StrictMono φ) (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (fun mask : Finset J =>
      ∀ group, (((sites group).map φ.toEmbedding).filter (· ∈ mask)).card ≤ cap group)]
    (c : Fin (2^Fintype.card I)) :
    alignedMaskBlockSize (fun g => (sites g).map φ.toEmbedding) cap (h2q3klCast φ c) =
      alignedMaskBlockSize sites cap c := by
  unfold alignedMaskBlockSize
  simp only [h2q3kl_mask_symm φ hφ]
  have hc : ∀ group, (((sites group).map φ.toEmbedding).filter
      (· ∈ (alignedMaskCode.symm c).map φ.toEmbedding)).card =
      ((sites group).filter (· ∈ alignedMaskCode.symm c)).card := by
    intro group
    rw [← Finset.card_map φ.toEmbedding, Finset.map_filter]
    congr 1
    ext y
    simp
  by_cases h : ∀ group, ((sites group).filter (· ∈ alignedMaskCode.symm c)).card ≤ cap group
  · have h' : ∀ group, (((sites group).map φ.toEmbedding).filter
        (· ∈ (alignedMaskCode.symm c).map φ.toEmbedding)).card ≤ cap group := by
      intro g; rw [hc]; exact h g
    rw [if_pos h, if_pos h', Finset.card_map]
    congr 2
    exact (Fintype.card_congr φ).symm
  · have h' : ¬ ∀ group, (((sites group).map φ.toEmbedding).filter
        (· ∈ (alignedMaskCode.symm c).map φ.toEmbedding)).card ≤ cap group := by
      intro hh; apply h; intro g; rw [← hc]; exact hh g
    rw [if_neg h, if_neg h']

theorem h2q3kl_count (φ : I ≃ J) (hφ : StrictMono φ) (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (fun mask : Finset J =>
      ∀ group, (((sites group).map φ.toEmbedding).filter (· ∈ mask)).card ≤ cap group)] :
    ∑ c, alignedMaskBlockSize (fun g => (sites g).map φ.toEmbedding) cap c =
      ∑ c, alignedMaskBlockSize sites cap c := by
  symm
  refine Fintype.sum_equiv (finCongr (by rw [Fintype.card_congr φ])) _ _ fun c => ?_
  exact (h2q3kl_size φ hφ sites cap c).symm

theorem h2q3kl_priv (φ : I ≃ J) (β : J → Option (Bool × Bool)) :
    alignedBasePrivateSites β = (alignedBasePrivateSites (β ∘ φ)).map φ.toEmbedding := by
  ext y
  simp only [alignedBasePrivateSites, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_map, Function.comp]
  constructor
  · intro h; exact ⟨φ.symm y, by simpa using h, by simp⟩
  · rintro ⟨z, hz, rfl⟩; exact hz

theorem h2q3kl_rank (φ : I ≃ J) (hφ : StrictMono φ) (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (fun mask : Finset J =>
      ∀ group, (((sites group).map φ.toEmbedding).filter (· ∈ mask)).card ≤ cap group)]
    (β : J → Option (Bool × Bool))
    (hJ : AlignedBaseWithinCaps (fun g => (sites g).map φ.toEmbedding) cap β)
    (hI : AlignedBaseWithinCaps sites cap (β ∘ φ)) :
    (alignedCappedBaseOffsetRank (fun g => (sites g).map φ.toEmbedding) cap
        (alignedBlockOffsets _) rfl ⟨β, hJ⟩).val =
      (alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl ⟨β ∘ φ, hI⟩).val := by
  rw [h2q3m2_rank_formula, h2q3m2_rank_formula]
  have hcode : alignedMaskCode (alignedBasePrivateSites β) =
      h2q3klCast φ (alignedMaskCode (alignedBasePrivateSites (β ∘ φ))) := by
    rw [h2q3kl_priv φ β, h2q3kl_code_cast φ hφ]
  simp only [hcode]
  congr 1
  · symm
    refine Finset.sum_equiv (finCongr (by rw [Fintype.card_congr φ])) ?_ ?_
    · intro c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h2q3klCast, Fin.lt_def]
      rfl
    · intro c _
      exact (h2q3kl_size φ hφ sites cap c).symm
  · symm
    refine Finset.sum_equiv φ ?_ ?_
    · intro i
      simp
    · intro i hi
      have hc : (Finset.univ.filter (fun i' => β i' ≠ none ∧ i' < φ i)).card =
          (Finset.univ.filter (fun i' => (β ∘ φ) i' ≠ none ∧ i' < i)).card := by
        symm
        refine Finset.card_equiv φ fun i' => ?_
        simp [hφ.lt_iff_lt]
      simp only [Function.comp, hc]

theorem h2q3kl_offsets_list {m n : ℕ} (f : Fin m → ℕ) (g : Fin n → ℕ) (h : m = n)
    (hfg : ∀ c, f c = g (Fin.cast h c)) :
    (alignedBlockOffsets f).toList = (alignedBlockOffsets g).toList := by
  subst h
  have : f = g := funext hfg
  subst this
  rfl

theorem h2q3kl_caps (φ : I ≃ J) (sites : G → Finset I) (cap : G → ℕ)
    (β : J → Option (Bool × Bool)) :
    AlignedBaseWithinCaps (fun g => (sites g).map φ.toEmbedding) cap β ↔
      AlignedBaseWithinCaps sites cap (β ∘ φ) := by
  classical
  unfold AlignedBaseWithinCaps
  refine forall_congr' fun g => ?_
  have : (((sites g).map φ.toEmbedding).filter (fun i => β i = none)).card =
      ((sites g).filter (fun i => (β ∘ φ) i = none)).card := by
    symm
    refine Finset.card_equiv φ fun i => ?_
    simp
  rw [this]

theorem h2q3kl_leaf (φ : I ≃ J) (hφ : StrictMono φ) (sites : G → Finset I) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset I =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (fun mask : Finset J =>
      ∀ group, (((sites group).map φ.toEmbedding).filter (· ∈ mask)).card ≤ cap group)]
    (hc : ∑ c, alignedMaskBlockSize (fun g => (sites g).map φ.toEmbedding) cap c =
      ∑ c, alignedMaskBlockSize sites cap c)
    (j : Fin (∑ c, alignedMaskBlockSize sites cap c)) :
    ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val =
      ((alignedCappedBaseOffsetRank (fun g => (sites g).map φ.toEmbedding) cap
        (alignedBlockOffsets _) rfl).symm (Fin.cast hc.symm j)).val ∘ φ := by
  set rI := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl with hrI
  set β := (rI.symm j) with hβ
  have hback : (β.val ∘ φ.symm) ∘ φ = β.val := by funext i; simp
  have hJ : AlignedBaseWithinCaps (fun g => (sites g).map φ.toEmbedding) cap (β.val ∘ φ.symm) := by
    rw [h2q3kl_caps, hback]; exact β.2
  have hrank := h2q3kl_rank φ hφ sites cap (β.val ∘ φ.symm) hJ (by rw [hback]; exact β.2)
  have hsub : (⟨(β.val ∘ φ.symm) ∘ φ, by rw [hback]; exact β.2⟩ :
      {b // AlignedBaseWithinCaps sites cap b}) = β := Subtype.ext hback
  rw [hsub] at hrank
  have : (alignedCappedBaseOffsetRank (fun g => (sites g).map φ.toEmbedding) cap
      (alignedBlockOffsets _) rfl).symm (Fin.cast hc.symm j) = ⟨β.val ∘ φ.symm, hJ⟩ := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [hrank]
    simp [hβ, hrI]
  rw [this]
  exact hback.symm

theorem h2q3kl_sort (φ : I ≃ J) (hφ : StrictMono φ) :
    ((Finset.univ : Finset I).sort.reverse).map φ = (Finset.univ : Finset J).sort.reverse := by
  rw [List.map_reverse]
  congr 1
  refine ((hφ.strictMonoOn (Finset.univ : Finset I)).map_finsetSort (f := φ.toEmbedding)).trans ?_
  congr 1
  ext y; simp

theorem h2q3kl_addr [DecidableEq I] [DecidableEq J] (φ : I ≃ J) {SI SJ : ℕ}
    (leafI : Fin SI → I → Option (Bool × Bool)) (leafJ : Fin SJ → J → Option (Bool × Bool))
    (lookI : (I → Option (Bool × Bool)) → Fin SI) (lookJ : (J → Option (Bool × Bool)) → Fin SJ)
    (hS : SJ = SI) (hleaf : ∀ i, leafI i = leafJ (Fin.cast hS.symm i) ∘ φ)
    (hlook : ∀ b : J → Option (Bool × Bool), (lookJ b).val = (lookI (b ∘ φ)).val)
    (c : I) (srcJ srcI zc : ℕ) (hs : srcJ = srcI) (i : Fin SI) (j : Fin 5) :
    highZetaRankAddress leafJ lookJ (φ c) srcJ zc (Fin.cast hS.symm i) j =
      highZetaRankAddress leafI lookI c srcI zc i j := by
  subst hs
  have hl : leafI i c = leafJ (Fin.cast hS.symm i) (φ c) := by rw [hleaf i]; rfl
  cases j using Fin.cases with
  | zero => simp [highZetaRankAddress]
  | succ j =>
    simp only [highZetaRankAddress, Fin.cases_succ, hl]
    by_cases hn : leafJ (Fin.cast hS.symm i) (φ c) = none
    · simp only [hn, if_true]
      congr 1
      rw [hlook, hleaf i]
      congr 3
      funext y
      have := Function.update_comp_eq_of_injective (leafJ (Fin.cast hS.symm i))
        φ.injective c (some (highZetaLabel j))
      exact congrFun this y
    · simp [hn]

end Generic

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Transport

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
theorem h2Q3KT_count_done : stub_pi% @h2Q3KT_count.stmt := by
  intro x _ hp D e he
  let := D.fin
  let := D.ord
  unfold h2Q3KTCount H2ADict.count
  exact h2q3kl_count e he D.sites D.cap

open Classical in
theorem h2Q3KT_offsets_done : stub_pi% @h2Q3KT_offsets.stmt := by
  intro x _ hp D e he m
  let := D.fin
  let := D.ord
  have h := h2q3kl_offsets_list (alignedMaskBlockSize D.sites D.cap)
    (alignedMaskBlockSize (h2Q3KTSites D e) D.cap) (by rw [Fintype.card_congr e])
    (fun c => (h2q3kl_size e he D.sites D.cap c).symm)
  simp only [h]


open Classical in
theorem h2Q3KT_twelve_le_done : stub_pi% @h2Q3KT_twelve_le.stmt := by
  intro x _ hp Q ps lim hn source plan b hb mem live o h
  obtain ⟨_, _, _, _, hw, _⟩ := h
  obtain ⟨_, _, _, _, _, hN, _⟩ := hw
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hmono, _⟩ := hN
  have h1 := selectorHighDictionaryRawRows_le_cappedCount (L := mid x hp+outer x hp)
    (h2Q3KTSites o.D o.e) o.D.cap true
  have h2 : ∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code = o.D.count :=
    h2Q3KT_count_done o.D o.e hmono
  exact h2 ▸ h1

open Classical in
theorem h2Q3KT_links_done : stub_pi% @h2Q3KT_links.stmt := by
  intro x _ hp D e he mem links dst zc h
  let := D.fin
  let := D.ord
  have hc := h2Q3KT_count_done D e he
  unfold H2Q3KTLinksAt at h
  unfold H2Q3KLinksAt
  dsimp only at h ⊢
  intro k hk i j
  have hsorted := h2q3kl_sort e he
  have hlen : k < ((Finset.univ : Finset (Fin (h2QSites x hp))).sort).reverse.length := by
    rw [← hsorted, List.length_map]; exact hk
  have h1 := h k hlen (Fin.cast hc.symm i) j
  have hget : ((Finset.univ : Finset (Fin (h2QSites x hp))).sort).reverse[k]'hlen =
      e (((Finset.univ : Finset D.I).sort).reverse[k]'hk) := by
    simp only [← hsorted, List.getElem_map]
  have hcount := h2q3kl_count e he D.sites D.cap
  have hlook : ∀ b : Fin (h2QSites x hp) → Option (Bool × Bool),
      (if hb : AlignedBaseWithinCaps (h2Q3KTSites D e) D.cap b then
        (alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl) ⟨b, hb⟩
       else (alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl)
         ⟨fun _ => some (false, false), by intro group; simp⟩).val =
      (if hb : AlignedBaseWithinCaps D.sites D.cap (b ∘ e) then
        (alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl) ⟨b ∘ e, hb⟩
       else (alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl)
         ⟨fun _ => some (false, false), by intro group; simp⟩).val := by
    intro b
    by_cases hb : AlignedBaseWithinCaps (h2Q3KTSites D e) D.cap b
    · have hbI : AlignedBaseWithinCaps D.sites D.cap (b ∘ e) :=
        (h2q3kl_caps e D.sites D.cap b).mp hb
      rw [dif_pos hb, dif_pos hbI]
      exact h2q3kl_rank e he D.sites D.cap b hb hbI
    · have hbI : ¬ AlignedBaseWithinCaps D.sites D.cap (b ∘ e) :=
        fun hh => hb ((h2q3kl_caps e D.sites D.cap b).mpr hh)
      rw [dif_neg hb, dif_neg hbI]
      exact h2q3kl_rank e he D.sites D.cap (fun _ => some (false, false)) (by intro g; simp)
        (by intro g; simp)
  have hz := h2q3kl_addr e
    (fun j => ((alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl).symm j).val)
    (fun j => ((alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl).symm j).val)
    (fun base => if hb : AlignedBaseWithinCaps D.sites D.cap base then
        (alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl) ⟨base, hb⟩
       else (alignedCappedBaseOffsetRank D.sites D.cap (alignedBlockOffsets _) rfl)
         ⟨fun _ => some (false, false), by intro group; simp⟩)
    (fun base => if hb : AlignedBaseWithinCaps (h2Q3KTSites D e) D.cap base then
        (alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl) ⟨base, hb⟩
       else (alignedCappedBaseOffsetRank (h2Q3KTSites D e) D.cap (alignedBlockOffsets _) rfl)
         ⟨fun _ => some (false, false), by intro group; simp⟩)
    hc (fun i => h2q3kl_leaf e he D.sites D.cap hcount i) hlook
    (((Finset.univ : Finset D.I).sort).reverse[k]'hk) (dst + h2Q3KTCount D e * k)
    (dst + D.count * k) zc (by rw [hc]) i j
  rw [hget] at h1
  have hidx : links + 5 * D.count * k + (5 * i.val + j.val) =
      links + 5 * h2Q3KTCount D e * k + (5 * (Fin.cast hc.symm i).val + j.val) := by
    have hv : (Fin.cast hc.symm i).val = i.val := rfl
    rw [hv, hc]
  rw [hidx, h1]
  exact congrArg (fun n : ℕ => (n : ℤ)) hz

end Transport

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: the facts of the tabs record used by F1b
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
/-- The record cells and spans F1b reads, with the count, the offsets and the word bound. -/
theorem h2q3k1bl_rec_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hbb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan bb hbb mem live) :
    mem (o.r₀+1) = o.rw ∧ mem (o.rw+2) = o.dsc ∧ mem o.dsc = h2QSites x hp ∧
    mem (o.r₀+6) = ((∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code : ℕ) : ℤ) ∧
    mem (o.r₀+4) = o.offT ∧
    o.r₀+10 ≤ o.fr₀ ∧ o.rw+5 ≤ o.r₀ ∧ o.dsc+9 ≤ o.rw ∧
    ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧ ((o.rw+2 : ℕ) : ℤ) ∈ live ∧ ((o.dsc : ℕ) : ℤ) ∈ live ∧
    ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+4 : ℕ) : ℤ) ∈ live ∧
    o.offT+(2^h2QSites x hp+1) ≤ o.r₀ ∧
    oracleLightDenseSpan live o.offT ((2^h2QSites x hp+1 : ℕ) : ℤ) ∧
    (∀ code : Fin (2^Fintype.card (Fin (h2QSites x hp))+1), mem (o.offT+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap)).get code : ℤ)) ∧
    1 ≤ x.s ∧ (x.s*x.p)^4 ≤ x.n ∧
    h2Q3KTCount o.D o.e = o.D.count ∧ (letI := o.D.ord; StrictMono o.e) ∧
    (∀ i, o.e (o.D.position i) = finSumFinEquiv i) := by
  have h' := h
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := h
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegD, hSpD, hdscfr, hmono, hpos, -⟩ :=
    hDN
  obtain ⟨-, -, -, hoffle, hoffsp, hoffval, -⟩ := hStat
  have hcnt : h2Q3KTCount o.D o.e = o.D.count := h2Q3KT_count_done o.D o.e hmono
  obtain ⟨hs1, hpx, hsp4⟩ := h2q3kw_of_rec h'
  refine ⟨?_, ?_, ?_, ?_, ?_, hr09, hrw5.trans hfrw, hdscfr, ?_, ?_, ?_, ?_, ?_, hoffle, hoffsp,
    ?_, hs1, hsp4, hcnt, hmono, hpos⟩
  · simpa using hSeg 1 (by simp)
  · simpa using hSegW 2 (by simp)
  · simpa using hSegD 0 (by simp)
  · have := hSeg 6 (by simp)
    simp at this
    rw [this]
    exact_mod_cast hcnt.symm
  · simpa using hSeg 4 (by simp)
  · exact_mod_cast hSp 1 (by norm_num) (by norm_num)
  · simpa using hSpW 2 (by norm_num) (by norm_num)
  · simpa using hSpD 0 (by norm_num) (by norm_num)
  · have := hSp 6 (by norm_num) (by norm_num); simpa using this
  · have := hSp 4 (by norm_num) (by norm_num); simpa using this
  · intro code
    have hc : (code : ℕ) < 2^h2QSites x hp+1 := by simpa using code.2
    rw [hoffval code hc, h2Q3KT_offsets_done o.D o.e hmono code]
    simp [Vector.getElem?_eq_getElem code.2, Vector.get]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the facts of the tabs record that `prep` reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

open Classical in
/-- The route `r₀ → rw → r₁ → ctx → fb` and the stored plan, as read by `prep`. -/
theorem h2q3k1af_prep_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hbb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan bb hbb mem live) :
    ∃ ctx fb stop rc rp : ℕ,
      (mem (o.rw+1) = o.r₁ ∧ ((o.rw+1 : ℕ) : ℤ) ∈ live) ∧
      (mem (o.r₁+1) = ctx ∧ ((o.r₁+1 : ℕ) : ℤ) ∈ live) ∧
      (mem (ctx+12) = fb ∧ ((ctx+12 : ℕ) : ℤ) ∈ live) ∧
      (mem (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ live) ∧ (mem (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ live) ∧
      (mem (o.r₀+7) = (mid x hp : ℤ) ∧ ((o.r₀+7 : ℕ) : ℤ) ∈ live) ∧
      plan.regions = Finset.range rc ∧ rc ≤ ps.pairC ∧
      (∀ q < rc, (mem (rp+3*q) = ((siteMask (plan.sites q) : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ live) ∧
        (mem (rp+3*q+1) = ((plan.capL q : ℕ) : ℤ) ∧ ((rp+3*q+1 : ℕ) : ℤ) ∈ live) ∧
        (mem (rp+3*q+2) = ((plan.capR q : ℕ) : ℤ) ∧ ((rp+3*q+2 : ℕ) : ℤ) ∈ live)) ∧
      rp+3*rc ≤ stop ∧ stop ≤ ctx ∧ ctx+14 ≤ o.r₁ ∧ fb+6 ≤ stop ∧ o.r₁ < o.rw ∧ o.rw < o.r₀ ∧
      o.r₀+10 ≤ o.fr₀ := by
  have hrf := h2q3k1bl_rec_facts h
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := h
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  obtain ⟨ctx, red, hSegR, hSpR, hc14, hr3, hCtx, -⟩ := hRed
  obtain ⟨fr0, stop, hPI⟩ := hCtx
  obtain ⟨hSI, -, hstopctx, hSegC, hSpC, -⟩ := hPI
  obtain ⟨-, hPS, hPG, -⟩ := hSI
  obtain ⟨lp, rpp, rc, rp, hSegP, -, -, hreg, hSegReg, h6, h7, h8, h9, hSpP⟩ := hPS
  have hfb : mem (ctx+12) = ((freeBase x hp fr0 : ℕ) : ℤ) := by
    have := hSegC 12 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using this
  have hpc : plan.regions.card ≤ ps.pairC := hPG.2.2.2.2.2.1
  have hrcle : rc ≤ ps.pairC := by rw [hreg, Finset.card_range] at hpc; exact hpc
  have hs6 := hrf.2.2.2.2.2.1
  refine ⟨ctx, freeBase x hp fr0, stop, rc, rp, ?_, ?_, ?_, ?_, ?_, ?_, hreg, hrcle, ?_, by omega,
    hstopctx, hc14, by omega, by omega, by omega, hs6⟩
  · refine ⟨by simpa using hSegW 1 (by simp), ?_⟩
    simpa using hSpW 1 (by norm_num) (by norm_num)
  · refine ⟨by simpa using hSegR 1 (by simp), ?_⟩
    simpa using hSpR 1 (by norm_num) (by norm_num)
  · exact ⟨hfb, by simpa using hSpC 12 (by norm_num) (by norm_num)⟩
  · refine ⟨by simpa using hSegP 4 (by simp), ?_⟩
    have := hSpP 4 (by norm_num) (by omega)
    simpa using this
  · refine ⟨by simpa using hSegP 5 (by simp), ?_⟩
    have := hSpP 5 (by norm_num) (by omega)
    simpa using this
  · refine ⟨by simpa using hSeg 7 (by simp), ?_⟩
    simpa using hSp 7 (by norm_num) (by norm_num)
  · intro q hq
    have hq3 := hSegReg q hq
    refine ⟨⟨by simpa using hq3 0 (by simp), ?_⟩, ⟨by simpa using hq3 1 (by simp), ?_⟩,
      ⟨by simpa using hq3 2 (by simp), ?_⟩⟩
    · have := hSpP (rp+3*q-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q by omega)]; ring] at this
      exact this
    · have := hSpP (rp+3*q+1-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q+1-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q+1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q+1 by omega)]; ring] at this
      exact this
    · have := hSpP (rp+3*q+2-freeBase x hp fr0 : ℕ) (by omega) (by omega)
      rw [show (freeBase x hp fr0 : ℤ) + ((rp+3*q+2-freeBase x hp fr0 : ℕ) : ℤ) = ((rp+3*q+2 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub (show freeBase x hp fr0 ≤ rp+3*q+2 by omega)]; ring] at this
      exact this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the subset-table helper `lTab`

`h2Q3K1a2_lTab_done`. The library is the relocated legacy `locProcs`; `locMain_meets` gives the
run and `locMain_initialized` the initialized version.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-- The `lTab` helper, with the unit time constant. -/
def h2q3k1alTab : H2Q3K1a2Help (·.a1) (H2Q3K1a2LTabSpec 1) where
  lib A := locProcs A.a1
  len := 20
  hlen _ := by simp [locProcs]
  ent := ![0]
  spec A P base hown hinst _ := by
    have hA : A.a1 = base := by simpa using hown 0
    subst hA
    have C : LocProcCode P A.a1 := locProcCode_of hinst
    intro lim d m W start len tab act mat ctx flag Am μ live Y hd hS hE hL hA hMat
    have hM := locMain_meets (d := d) (μ := μ) (start := start) (len := len) (m := m) (W := W)
      (A := Am) (flag := flag) Y C.main C.fill C.init C.suf C.loop C.step C.pivot C.suf2 C.visit
      C.links hd hS hE hL hA
    obtain ⟨body, hb, σ', c, hExec, hc, hRows, hActs, hKeep⟩ := hM
    rw [C.main, Option.some.injEq] at hb
    subst hb
    obtain ⟨final, hTm, hSpan⟩ := locMain_initialized (d := d) (ready := live) (start := start)
      (len := len) (m := m) (W := W) (A := Am) (flag := flag) Y C.fill C.init C.suf C.loop C.step
      C.pivot C.suf2 C.visit C.links hd hS hE hL hA hMat hExec
    refine ⟨_, C.main, σ', c, final, hTm, by simpa using hc, hRows, hActs, hKeep, hTm.keeps, hSpan⟩

theorem h2q3k1al_lTab : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a1) (H2Q3K1a2LTabSpec c)) :=
  ⟨1, ⟨h2q3k1alTab⟩⟩

theorem h2q3k1al_lTab_done : stub_pi% @h2Q3K1a2_lTab.stmt := h2q3k1al_lTab


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the greedy pass helper `lPass`

`h2q3k1al_lPass`. The library is the relocated legacy `locPassLib`; `lpMain_spec` is exactly
`H2Q3K1a2LPassSpec` with its constant.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3k1al_lPass : ∃ c : ℕ, Nonempty (H2Q3K1a2Help (·.a2) (H2Q3K1a2LPassSpec c)) := by
  obtain ⟨K, hK⟩ := lpMain_spec
  refine ⟨K, ⟨{
    lib := fun A => locPassLib A.a2
    len := 21
    hlen := fun _ => rfl
    ent := ![0]
    spec := ?_ }⟩⟩
  intro A P base hown hinst _
  have hA : A.a2 = base := by simpa using hown 0
  subst hA
  intro lim dep d W F tab act dst scr useAct comp S Af mem live
  exact hK lim P A.a2 hinst dep d W F tab act dst scr useAct comp S Af mem live

theorem h2q3k1al_lPass_done : stub_pi% @h2Q3K1a2_lPass.stmt := h2q3k1al_lPass


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true
/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the prefix of the body)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1lgE_O (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lgE b).O p vals μ = if p = b+1 then 2^(vals.getD 0 0) else if p = b+2 then
    (vals.getD 0 0).choose (vals.getD 1 0) else vals.getD 0 0 := rfl
theorem h2q3k1lgE_Mf (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lgE b).Mf p vals μ = if p = b+3 then m3zeroMem μ (vals.getD 0 0) (vals.getD 1 0) else μ := rfl
theorem h2q3k1lgE_Rf (b p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1lgE b).Rf p vals r = if p = b+3 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r := rfl
theorem h2q3k1lgE_Tc (b p : ℕ) (vals : List ℕ) :
    (h2q3k1lgE b).Tc p vals = if p = b+1 then 12*vals.getD 0 0+20 else if p = b+2 then
    vals.getD 1 0*(20*2^(vals.getD 0 0)+80)+60 else 13*vals.getD 1 0+6 := rfl

theorem h2q3k1lg_pre_run (b M k lc scr : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    let s := smRun (h2q3k1lgE b) (h2q3k1lgPre b) (m3init [M, k, lc, scr] μ r)
    s.ρ 0 = M ∧ s.ρ 1 = k ∧ s.ρ 2 = lc ∧ s.ρ 3 = scr ∧ s.ρ 4 = M+k ∧
    s.ρ 5 = lc+(M+k)*(M+k) ∧ s.ρ 8 = (M+k).choose M ∧ s.ρ 9 = scr+1+(M+k).choose M ∧
    s.ρ 10 = scr+1+(M+k).choose M+(M+k) ∧ s.ρ 11 = scr+1+(M+k).choose M+(M+k)+18 ∧
    s.ρ 12 = scr+1+(M+k).choose M+(M+k)+18+M ∧
    s.ρ 13 = scr+1+(M+k).choose M+(M+k)+18+M+(M+k).choose M ∧
    s.ρ 14 = scr+1+(M+k).choose M+(M+k)+18+M+(M+k).choose M+1 ∧
    s.ρ 15 = pcScanLen M k ∧
    s.μ = m3zeroMem μ (lc+(M+k)*(M+k)) (2^(M+k)) ∧
    s.r = r ∪ m3cells (lc+(M+k)*(M+k)) (2^(M+k)) := by
  intro s
  simp [s, h2q3k1lgPre, smRun, Sm.step, slEv, m3init, h2q3k1lgE_O,
    h2q3k1lgE_Mf, h2q3k1lgE_Rf, pcScanLen, selectorGoodCandidateScratch]

theorem h2q3k1lg_gs (W : ℕ) : W*W+10*W+4*2^W+200 ≤ h2q3k1a2GoodScr W := by
  unfold h2q3k1a2GoodScr
  have h1 : 1 ≤ 2^W := Nat.one_le_two_pow
  have h2 : W < 2^W := Nat.lt_two_pow_self
  nlinarith [Nat.zero_le (W*W), Nat.zero_le (W*2^W), Nat.zero_le (W*W*2^W)]

theorem h2q3k1lg_pre_ok {lim : Limits} {P : Program} {d : ℕ} (b M k lc scr : ℕ) (μ : ℕ → ℤ)
    (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth)
    (hsp : lim.space = scr+h2q3k1a2GoodScr (M+k))
    (hw : ((2^(4*(M+k)+4) : ℕ) : ℤ) ≤ lim.word) (hlc : lc+(M+k)*(M+k)+2^(M+k) ≤ scr)
    (h1 : P[b+1]? = some pcPow2Body) (h2 : P[b+2]? = some pcChooseBody)
    (h3 : P[b+3]? = some h2q3m3Zero) :
    smOk (h2q3k1lgE b) lim P d lim.space (h2q3k1lgPre b) (m3init [M, k, lc, scr] μ r) := by
  have hG := h2q3k1lg_gs (M+k)
  have hC : (M+k).choose M ≤ 2^(M+k) := Nat.choose_le_two_pow _ _
  have hW : M+k < 2^(M+k) := Nat.lt_two_pow_self
  simp [h2q3k1lgPre, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1lgE_O, h2q3k1lgE_Mf, h2q3k1lgE_Rf]
  have hB : (((2^(4*(M+k)+4) : ℕ)) : ℤ) ≤ lim.word := hw
  have hp2 : 2^(M+k) ≤ 2^(4*(M+k)+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2' : 2 ≤ 2^(4*(M+k)+4) := by
    calc 2 = 2^1 := rfl
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0 hr
    refine (h2q3k1lg_pow2 h1 (M+k) _ μ r0 hB hp2 hp2').mono (by simp [h2q3k1lgE_Tc]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by push_cast at a; exact a, b, hr.trans c⟩
  · intro r0 hr
    have hn : ((2^(M+k) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hp2) hB
    refine (h2q3m3Zero_imeets (E := h2q3k1lgE b) (B := lim.space) hStd.space_le h3 _ _ μ r0
      (by omega) le_rfl hn).mono (by simp [h2q3k1lgE_Tc]) ?_
    rintro ret μ' r' ⟨a, b, c, e⟩
    exact ⟨by push_cast at a; exact a, b, hr.trans c, e⟩
  · intro r0 hr hc
    have hTB : 2^(M+k)*((M+k)+2)+(M+k)+2 ≤ 2^(4*(M+k)+4) := by
      have h1 : (M+k)+2 ≤ 2^((M+k)+1) := by
        have := Nat.lt_two_pow_self (n := (M+k)+1)
        omega
      have h2 : 2^(M+k)*2^((M+k)+1) = 2^(2*(M+k)+1) := by rw [← pow_add]; ring_nf
      have h3 : 2^(M+k)*((M+k)+2) ≤ 2^(2*(M+k)+1) := h2 ▸ Nat.mul_le_mul_left _ h1
      have h4 : 2^(2*(M+k)+1)+2^(2*(M+k)+1) ≤ 2^(4*(M+k)+4) := by
        have : 2^(4*(M+k)+4) = 2^(2*(M+k)+1)*2^(2*(M+k)+3) := by rw [← pow_add]; ring_nf
        have h5 : 2 ≤ 2^(2*(M+k)+3) := by
          calc 2 = 2^1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        nlinarith [Nat.zero_le (2^(2*(M+k)+1))]
      have h6 : (M+k)+2 ≤ 2^(2*(M+k)+1) := by
        have := Nat.lt_two_pow_self (n := 2*(M+k)+1)
        omega
      omega
    refine (h2q3k1lg_choose h2 (M+k) M _ (by omega) _ r0 hB hTB).mono (by simp [h2q3k1lgE_Tc]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by push_cast at a; exact a, b, hr.trans c, hc.trans c⟩
theorem h2q3k1lg_pre_cost (b M k lc scr : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) :
    smCost (h2q3k1lgE b) (h2q3k1lgPre b) (m3init [M, k, lc, scr] μ r) ≤
      400+13*2^(M+k)+12*(M+k)+M*(20*2^(M+k)+80) := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1lgPre, Sm.step, slEv, m3init, h2q3k1lgE_Tc, h2q3k1lgE_O, h2q3k1lgE_Mf, h2q3k1lgE_Rf]
  omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the scatter loop)

Registers `3 scr`, `5 tab`, `17 count`, `18 j`, `19 mask`. The loop sets `mem[tab+mask_j] := 1`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The memory after the first `j` scatters. -/
def h2q3k1lgMem (μ0 : ℕ → ℤ) (tab : ℕ) (mk : ℕ → ℕ) (j : ℕ) : ℕ → ℤ :=
  fun z => if ∃ i < j, z = tab+mk i then 1 else μ0 z

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1lg_iter (s0 : SlSt) (scr tab W cnt : ℕ) (mk : ℕ → ℕ)
    (h3 : s0.ρ 3 = scr) (h5 : s0.ρ 5 = tab) (hcnt : s0.μ scr = cnt)
    (hmk : ∀ i < cnt, s0.μ (scr+1+i) = mk i ∧ ((scr+1+i : ℕ) : ℤ) ∈ s0.r)
    (hmkW : ∀ i < cnt, mk i < 2^W) (htab : tab+2^W ≤ scr) :
    ∀ j ≤ cnt, (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).ρ 3 = scr ∧
      (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).ρ 5 = tab ∧
      (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).ρ 17 = cnt ∧
      (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).ρ 18 = j ∧
      (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).μ = h2q3k1lgMem s0.μ tab mk j ∧
      s0.r ⊆ (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).r ∧
      ∀ i < j, ((tab+mk i : ℕ) : ℤ) ∈ (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, h2q3k1lgPre2, Sm.step, slEv, Function.update_apply, h3, hcnt]
    refine ⟨by simp, by simp [h5], by simp, by simp, ?_, Set.Subset.refl _, by simp⟩
    funext z
    simp [h2q3k1lgMem]
  | succ j ih =>
    intro hj
    obtain ⟨i3, i5, i17, i18, im, ir, ic⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j = s at *
    have hjc : j < cnt := by omega
    have hmem : s.μ (scr+1+j) = mk j := by
      rw [im]
      simp only [h2q3k1lgMem]
      have hn : ¬ ∃ i < j, scr+1+j = tab+mk i := by
        rintro ⟨i, hi, he⟩
        have := hmkW i (by omega)
        omega
      simp only [hn, ↓reduceIte]
      exact (hmk j hjc).1
    simp only [smRun, h2q3k1lgLoop, Sm.step, slEv, Function.update_apply, i3, i5, i17, i18, hmem]
    refine ⟨by simp, by simp, by simp, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (ir hz), ?_⟩
    · funext z
      simp only [Function.update_apply, im, h2q3k1lgMem, Int.toNat_natCast, Nat.reduceEqDiff, ↓reduceIte]
      by_cases hz : z = tab+mk j
      · subst hz
        have hx : ∃ i < j+1, tab+mk j = tab+mk i := ⟨j, by omega, rfl⟩
        simp only [hx, ↓reduceIte]
        rfl
      · by_cases hx : ∃ i < j, z = tab+mk i
        · have hx' : ∃ i < j+1, z = tab+mk i := by
            obtain ⟨i, hi, hh⟩ := hx; exact ⟨i, by omega, hh⟩
          simp only [hz, hx, hx', ↓reduceIte]
        · have hx' : ¬ ∃ i < j+1, z = tab+mk i := by
            rintro ⟨i, hi, hh⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
            · exact hx ⟨i, h, hh⟩
            · subst h; exact hz hh
          simp only [hz, hx, hx', ↓reduceIte]
    · intro i hi
      by_cases hij : i = j
      · subst hij
        simp
      · exact Set.mem_insert_of_mem _ (ic i (by omega))

theorem h2q3k1lg_tail (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hB : (lim.space : ℤ) ≤ lim.word)
    (scr tab W cnt : ℕ) (mk : ℕ → ℕ)
    (h3 : s0.ρ 3 = scr) (h5 : s0.ρ 5 = tab) (hcnt : s0.μ scr = cnt)
    (hlive : ((scr : ℕ) : ℤ) ∈ s0.r)
    (hmk : ∀ i < cnt, s0.μ (scr+1+i) = mk i ∧ ((scr+1+i : ℕ) : ℤ) ∈ s0.r)
    (hmkW : ∀ i < cnt, mk i < 2^W) (htab : tab+2^W ≤ scr) (hsp : scr+1+cnt ≤ lim.space)
    (hcw : (cnt : ℤ) ≤ lim.word) (h1 : 1 ≤ lim.space) :
    IEnds lim P d (smStmt h2q3k1lgPre2 ;; (Stmt.for 18 (v 17) (smStmt h2q3k1lgLoop) ;; smStmt []))
      s0.σ r0 (40*cnt+80) (fun σ' r' => σ'.mem = h2q3k1lgMem s0.μ tab mk cnt ∧ s0.r ⊆ r' ∧
        ∀ i < cnt, ((tab+mk i : ℕ) : ℤ) ∈ r') := by
  set E : SmEnv := h2q3k1lgE 0 with hE
  have hit := h2q3k1lg_iter E s0 scr tab W cnt mk h3 h5 hcnt hmk hmkW htab
  have hmkB : ∀ i < cnt, tab+mk i < lim.space := fun i hi => by
    have := hmkW i hi; omega
  have := smProc3_iends E (lim := lim) (P := P) (d := d) (B := lim.space) hB h2q3k1lgPre2 []
    h2q3k1lgLoop 18 (v 17) cnt s0 r0 hr0 ?_ ?_ ?_ ?_ ?_ ?_
  · refine this.mono ?_ ?_
    · have hc : ∀ j, smCost E h2q3k1lgLoop (smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j) = 12 := by
        intro j
        simp [smCost, Sm.cost, Expr.cost, h2q3k1lgLoop, Sm.step]
      have hp2 : smCost E h2q3k1lgPre2 s0 = 3 := by
        simp [smCost, Sm.cost, Expr.cost, h2q3k1lgPre2]
      simp only [hc, hp2, smCost, Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
      omega
    · rintro σ' r' ⟨rfl, hr'⟩
      obtain ⟨-, -, -, -, hm, hr, hc⟩ := hit cnt le_rfl
      simp only [smRun] at hr' ⊢
      exact ⟨by simpa [SlSt.σ] using hm, hr.trans hr', fun i hi => hr' (hc i hi)⟩
  · simp only [smOk, h2q3k1lgPre2, Sm.ok, Sm.step, slRok, slEv, h3, hcnt, true_and, and_true]
    exact ⟨by omega, hlive, by omega⟩
  · simp [h2q3k1lgLoop, Sm.dest]
  · intro j hj
    obtain ⟨-, -, i17, -⟩ := hit j hj
    exact ⟨trivial, by simpa [slEv] using i17⟩
  · intro j hj
    obtain ⟨i3, i5, i17, i18, im, ir, ic⟩ := hit j hj.le
    generalize smIter E h2q3k1lgLoop 18 (smRun E h2q3k1lgPre2 s0) j = s at *
    have hmem : s.μ (scr+1+j) = mk j := by
      rw [im]
      simp only [h2q3k1lgMem]
      have hn : ¬ ∃ i < j, scr+1+j = tab+mk i := by
        rintro ⟨i, hi, he⟩
        have := hmkW i (by omega)
        omega
      simp only [hn, ↓reduceIte]
      exact (hmk j hj).1
    have hlj : ((scr+1+j : ℕ) : ℤ) ∈ s.r := by
      have := (hmk j hj).2
      exact ir this
    simp only [smOk, h2q3k1lgLoop, Sm.ok, Sm.step, slRok, slEv, i3, i5, i18, hmem, Function.update_apply,
      Nat.reduceEqDiff, ↓reduceIte, Int.toNat_natCast, true_and, and_true]
    refine ⟨⟨?_, by omega, hlj, by simp [hmem]⟩, ?_, ?_⟩
    · omega
    · have := hmkB j hj; omega
    · have := hmkB j hj; omega
  · trivial
  · exact hcw

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the final memory)

The memory after the scatter is the locator record: the matrices below `tab`, the good table at
`tab`, and the frame.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The postcondition of `lGood` below the upper frame. -/
def h2q3k1lgPost (M k lc scr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :
    ℤ → (ℕ → ℤ) → Set ℤ → Prop :=
  fun _ μ' r' => (∀ y, y < lc+(M+k)*(M+k) → μ' y = mem y) ∧
    (∀ y, lc+(M+k)*(M+k)+2^(M+k) ≤ y → y < scr → μ' y = mem y) ∧ live ⊆ r' ∧
    H2Q3K1aLocAt μ' r' M k lc

/-- The tags of the catalog. -/
abbrev h2q3k1lgTags (M k : ℕ) : List ℤ :=
  selectorGoodCatalogPrefix (selectorGoodLocatorTag
    (deterministicBinaryLocatorMatrices M k Finset.univ)) ((M+k).choose M)

theorem h2q3k1lg_tag_mem (M k : ℕ) (t : ℤ) :
    t ∈ h2q3k1lgTags M k ↔ ∃ Q ∈ selectorPhysicalGoodCatalog M k, t = (h2q3k1aMask Q.1 : ℤ)+1 := by
  rw [h2q3k1lgTags, selectorGoodCatalog_mem]
  simp only [h2q3k1lg_cat_eq, h2q3k1lg_mask_eq]

theorem h2q3k1lg_mask_lt {M k : ℕ} (Q : WalshBandBlock M k) : h2q3k1aMask Q.1 < 2^(M+k) := by
  rw [← h2q3k1lg_mask_eq]
  exact (walshWordIndex (M+k) (fun i => decide (i ∈ Q.val))).isLt

theorem h2q3k1lg_tbound (M W cap cnt Tc : ℕ) (hMW : M ≤ W) (hcap : cap ≤ 2^W) (hcnt : cnt ≤ cap)
    (hT : Tc ≤ 200000*(cap*(W+1)^3)) :
    (400+13*2^W+12*W+M*(20*2^W+80)) + ((13+2)+Tc) + (40*cnt+80) ≤ 1000000*((W+1)^6*4^W) := by
  have hX : 1 ≤ 2^W := Nat.one_le_two_pow
  have hY : 1 ≤ (W+1)^3 := Nat.one_le_pow _ _ (by omega)
  have h4 : 2^W ≤ 4^W := Nat.pow_le_pow_left (by norm_num) W
  have h6 : (W+1)^3 ≤ (W+1)^6 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hYX : (W+1)^3*2^W ≤ (W+1)^6*4^W := Nat.mul_le_mul h6 h4
  have hW3 : W+1 ≤ (W+1)^3 := by
    calc W+1 = (W+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h1 : cap*(W+1)^3 ≤ 2^W*(W+1)^3 := Nat.mul_le_mul_right _ hcap
  have h2 : M*(20*2^W+80) ≤ (W+1)*(100*2^W) := by nlinarith
  have h3 : (W+1)*(100*2^W) ≤ (W+1)^3*(100*2^W) := Nat.mul_le_mul_right _ hW3
  have h5 : 2^W ≤ (W+1)^3*2^W := Nat.le_mul_of_pos_left _ (by omega)
  have h7 : W ≤ (W+1)^3*2^W := by nlinarith
  nlinarith

theorem h2q3k1lg_tag_range (M k i : ℕ) (hi : i < (h2q3k1lgTags M k).length) :
    0 < (h2q3k1lgTags M k)[i] ∧ (h2q3k1lgTags M k)[i] ≤ 2^(M+k) := by
  have := pcCatalogPrefix_mem (deterministicBinaryLocatorMatrices M k Finset.univ)
    (List.getElem_mem hi)
  exact ⟨this.1, by exact_mod_cast this.2⟩

theorem h2q3k1lg_len_le (M k : ℕ) : (h2q3k1lgTags M k).length ≤ (M+k).choose M := by
  rw [h2q3k1lgTags, selectorGoodCatalogPrefix_length]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem h2q3k1lg_math (M k lc scr : ℕ) (mem μ' : ℕ → ℤ) (live r'' : Set ℤ)
    (hG : H2Q3K1a2GammaAt mem live M k lc) (hlc : lc+(M+k)*(M+k)+2^(M+k) ≤ scr)
    (hv : ∀ i (hi : i < (h2q3k1lgTags M k).length), μ' (scr+1+i) = (h2q3k1lgTags M k)[i]-1)
    (hfr : ∀ z < scr, μ' z = m3zeroMem mem (lc+(M+k)*(M+k)) (2^(M+k)) z)
    (hr : live ∪ m3cells (lc+(M+k)*(M+k)) (2^(M+k)) ⊆ r'') :
    h2q3k1lgPost M k lc scr mem live 0
      (h2q3k1lgMem μ' (lc+(M+k)*(M+k)) (fun i => (μ' (scr+1+i)).toNat) (h2q3k1lgTags M k).length)
      r'' := by
  set W := M+k with hW
  set tab := lc+W*W with htab
  set tags := h2q3k1lgTags M k with htags
  set mk : ℕ → ℕ := fun i => (μ' (scr+1+i)).toNat with hmk
  have hTag (i : ℕ) (hi : i < tags.length) : 0 < tags[i] ∧ tags[i] ≤ 2^W := by
    have := pcCatalogPrefix_mem (deterministicBinaryLocatorMatrices M k Finset.univ)
      (List.getElem_mem hi)
    exact ⟨this.1, by exact_mod_cast this.2⟩
  have hmkv (i : ℕ) (hi : i < tags.length) : (mk i : ℤ) = tags[i]-1 := by
    simp only [hmk]
    rw [hv i hi]
    have := (hTag i hi).1
    omega
  have hmkW (i : ℕ) (hi : i < tags.length) : mk i < 2^W := by
    have h1 := hmkv i hi
    have h2 := (hTag i hi).2
    have : ((mk i : ℕ) : ℤ) < 2^W := by omega
    exact_mod_cast this
  have h2W : 0 < 2^W := by positivity
  -- the value of the final memory
  have hA (y : ℕ) (hy : y < scr) (hn : ¬ (tab ≤ y ∧ y < tab+2^W)) :
      h2q3k1lgMem μ' tab mk tags.length y = mem y := by
    have h1 : ¬ ∃ i < tags.length, y = tab+mk i := by
      rintro ⟨i, hi, rfl⟩
      exact hn ⟨by omega, by have := hmkW i hi; omega⟩
    simp only [h2q3k1lgMem, h1, ↓reduceIte]
    rw [hfr y hy]
    simp only [m3zeroMem]
    simp only [hn, ↓reduceIte]
  have hA1 (y : ℕ) (hy : y < tab) : h2q3k1lgMem μ' tab mk tags.length y = mem y :=
    hA y (by omega) (by omega)
  refine ⟨hA1, fun y h1 h2 => hA y h2 (by have h1' : tab+2^W ≤ y := h1; omega), ?_, ?_⟩
  · intro z hz
    exact hr (Or.inl hz)
  refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, ?_⟩
  · rw [hA1 _ (by have := i.isLt; have := j.isLt; nlinarith), hG.1 i j]
  · rw [hA1 _ (by have := i.isLt; have := j.isLt; nlinarith), hG.2.1 i j]
  · have hq : h2q3k1aMask Q.1 < 2^W := h2q3k1lg_mask_lt Q
    show h2q3k1lgMem μ' tab mk tags.length (tab+h2q3k1aMask Q.1) = _
    have hQ' : ∀ i (hi : i < tags.length), tags[i] = (h2q3k1aMask Q.1 : ℤ)+1 → mk i = h2q3k1aMask Q.1 := by
      intro i hi he
      have := hmkv i hi
      omega
    by_cases hQ : Q ∈ selectorPhysicalGoodCatalog M k
    · rw [if_pos hQ]
      have hm : (h2q3k1aMask Q.1 : ℤ)+1 ∈ tags := (h2q3k1lg_tag_mem M k _).mpr ⟨Q, hQ, rfl⟩
      obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp hm
      have hmk' := hQ' i hi hit
      have hx : ∃ j < tags.length, tab+h2q3k1aMask Q.1 = tab+mk j := ⟨i, hi, by omega⟩
      simp only [h2q3k1lgMem, hx, ↓reduceIte]
    · rw [if_neg hQ]
      have hx : ¬ ∃ j < tags.length, tab+h2q3k1aMask Q.1 = tab+mk j := by
        rintro ⟨j, hj, he⟩
        have hj' : mk j = h2q3k1aMask Q.1 := by omega
        have ht : tags[j] = (h2q3k1aMask Q.1 : ℤ)+1 := by
          have := hmkv j hj
          omega
        obtain ⟨Q', hQ', he'⟩ := (h2q3k1lg_tag_mem M k _).mp (ht ▸ List.getElem_mem hj)
        have hmm : h2q3k1aMask Q.1 = h2q3k1aMask Q'.1 := by omega
        rw [← h2q3k1lg_mask_eq, ← h2q3k1lg_mask_eq] at hmm
        exact hQ (selectorPhysicalGoodMask.injective hmm ▸ hQ')
      simp only [h2q3k1lgMem, hx, ↓reduceIte]
      rw [hfr _ (by omega)]
      simp only [m3zeroMem]
      have : tab ≤ tab+h2q3k1aMask Q.1 ∧ tab+h2q3k1aMask Q.1 < tab+2^W := ⟨by omega, by omega⟩
      simp only [this, and_self, ↓reduceIte]
  · intro i hi0 hi1
    by_cases hlt : i < ((W*W : ℕ) : ℤ)
    · exact hr (Or.inl (hG.2.2 i hi0 (by exact_mod_cast hlt)))
    · refine hr (Or.inr ?_)
      simp only [m3cells, Set.mem_setOf_eq]
      have e1 : ((W*W : ℕ) : ℤ) = ((M : ℤ)+k)*((M : ℤ)+k) := by rw [hW]; push_cast; ring
      have e2 : ((2^W : ℕ) : ℤ) = (2 : ℤ)^(M+k) := by rw [hW]; push_cast; ring
      have e3 : (tab : ℤ) = lc+((W*W : ℕ) : ℤ) := by rw [htab]; push_cast; ring
      omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `loc`: the good-table helper `lGood` (the run under exact limits)

`h2q3k1lg_run`: the body meets the spec on limits whose space is exactly `scr+goodScr`; the upper
frame is added by restricting the limits (`h2Q3K_imeets_restrict`) in the final module.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1lg_idx (i q W : ℕ) (hi : i < W) (hq : q < W) : i*W+q < W*W := by
  have : (i+1)*W ≤ W*W := Nat.mul_le_mul_right _ hi
  nlinarith

/-- The code facts of the library. -/
theorem h2q3k1lg_code {P : Program} {b : ℕ} (hI : Installed P b (h2q3k1lgLib b)) :
    P[b]? = some (h2q3k1lgBody b) ∧ P[b+1]? = some pcPow2Body ∧ P[b+2]? = some pcChooseBody ∧
    P[b+3]? = some h2q3m3Zero ∧
    P[b+4]? = some (pcCatalogMainBody (b+5) (b+6) (b+7) (b+8) (b+34)) ∧
    P[b+5]? = some fillBody ∧ P[b+6]? = some walshFrequencyPowersBody ∧
    P[b+7]? = some pcCtxBody ∧ Nonempty (SelectorGoodCatalogScanLinks P (b+8)) ∧
    P[b+34]? = some pcStripBody := by
  obtain ⟨h1, h2⟩ := frontierP_installed_append hI
  obtain ⟨h3, h4⟩ := frontierP_installed_append h1
  have hl : (h2q3k1lgBody b :: [pcPow2Body, pcChooseBody, h2q3m3Zero,
    pcCatalogMainBody (b+5) (b+6) (b+7) (b+8) (b+34), fillBody, walshFrequencyPowersBody,
    pcCtxBody]).length = 8 := rfl
  refine ⟨by simpa using h3 0 (by simp), by simpa using h3 1 (by simp), by simpa using h3 2 (by simp),
    by simpa using h3 3 (by simp), by simpa using h3 4 (by simp), by simpa using h3 5 (by simp),
    by simpa using h3 6 (by simp), by simpa using h3 7 (by simp), ?_, ?_⟩
  · exact ⟨pcScanLib_links (by simpa [pcScanLib] using h4)⟩
  · simpa [pcScanLib] using h2 0 (by simp)


set_option maxHeartbeats 8000000 in
theorem h2q3k1lg_run {lim : Limits} {P : Program} {d b M k lc scr : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hI : Installed P b (h2q3k1lgLib b)) (hStd : Std lim) (hd : d+14 ≤ lim.depth)
    (hsp : lim.space = scr+h2q3k1a2GoodScr (M+k))
    (hw : ((2^(4*(M+k)+4) : ℕ) : ℤ) ≤ lim.word) (hG : H2Q3K1a2GammaAt mem live M k lc)
    (hlc : lc+(M+k)*(M+k)+2^(M+k) ≤ scr) :
    IMeets lim P b d [(M : ℤ),(k : ℤ),(lc : ℤ),(scr : ℤ)] mem live
      (1000000*((M+k+1)^6*4^(M+k))) (h2q3k1lgPost M k lc scr mem live) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, ⟨L⟩, c8⟩ := h2q3k1lg_code hI
  have hB : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hs0 : (⟨frame [(M : ℤ),(k : ℤ),(lc : ℤ),(scr : ℤ)], mem⟩ : State) =
      (m3init [M, k, lc, scr] mem live).σ := by
    simpa using (m3init_σ [M, k, lc, scr] mem live).symm
  refine IMeets.of_body c0 ?_
  rw [hs0]
  unfold h2q3k1lgBody
  have hG' := h2q3k1lg_gs (M+k)
  have hC := Nat.choose_le_two_pow (M+k) M
  have hok := h2q3k1lg_pre_ok (lim := lim) (P := P) (d := d) b M k lc scr mem live hStd
    (by omega) hsp hw hlc c1 c2 c3
  obtain ⟨r0, r1, r2, r3, r4, r5, r8, r9, r10, r11, r12, r13, r14, r15, rm, rr⟩ :=
    h2q3k1lg_pre_run b M k lc scr mem live
  set s1 := smRun (h2q3k1lgE b) (h2q3k1lgPre b) (m3init [M, k, lc, scr] mem live) with hs1
  have hc1 := h2q3k1lg_pre_cost b M k lc scr mem live
  have hTb := h2q3k1lg_tbound M (M+k) 0 0 0 (by omega) (by omega) le_rfl (by omega)
  refine IEnds.seq _ (smIEnds (h2q3k1lgE b) hB _ _ _ (Set.Subset.refl _) hok) ?_ (by
    have : (M+k+1)^6*4^(M+k) = (M+k+1)^6*4^(M+k) := rfl
    omega)
  rintro σ1 r1' ⟨rfl, hr1⟩
  have hvals : h2q3k1lgArgs.map (fun e => e.val s1.σ) =
      pcCatalogMainArgs lc M k scr (scr+1+(M+k).choose M) := by
    simp [h2q3k1lgArgs, Expr.val, SlSt.σ, r0, r1, r2, r3, r4, r5, r8, r9, r10, r11, r12, r13, r14,
      r15, pcCatalogMainArgs, pcScanLen, selectorGoodCandidateScratch]
  have hargs : ∀ e ∈ h2q3k1lgArgs, slRok s1.ρ lim.space e := by
    intro e he
    simp only [h2q3k1lgArgs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
  have hMat : oracleLightDenseSpan (smRun (h2q3k1lgE b) (h2q3k1lgPre b) (m3init [M, k, lc, scr] mem live)).r lc
      (((M+k)*(M+k) : ℕ) : ℤ) := by
    intro i h0 h1
    rw [rr]
    exact Or.inl (hG.2.2 i h0 (by exact_mod_cast h1))
  have hcat := h2q3k1lg_cat (lim := lim) (P := P) (e := d+1) (pCat := b+4) (mat := lc) (m := M)
    (k := k) (cat := scr) (S := scr+1+(M+k).choose M) (μ := s1.μ) (r := r1')
    (deterministicBinaryLocatorMatrices M k Finset.univ) c4 c5 c6 c7 L c8 (by omega) hStd.space_le
    (by have := hStd.const_le; omega)
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hw)
    (by omega) (by omega) (by simp only [pcScanLen, selectorGoodCandidateScratch]; omega)
    (fun i q => by
      rw [rm]
      simp only [m3zeroMem]
      rw [if_neg (by
        have := h2q3k1lg_idx i.val q.val (M+k) (by have := i.isLt; omega) q.isLt
        omega), hG.1 i q])
    (fun i q => by
      rw [rm]
      simp only [m3zeroMem]
      rw [if_neg (by
        have := h2q3k1lg_idx (M+i.val) q.val (M+k) (by have := i.isLt; omega) q.isLt
        have e : (M+i.val)*(M+k) = M*(M+k)+i.val*(M+k) := by ring
        omega),
        show lc+M*(M+k)+i.val*(M+k)+q.val = lc+(M+i.val)*(M+k)+q.val by ring, hG.2.1 i q])
    (fun i h0 h1 => hr1 (hMat i h0 h1))
  have hσ1 : ∀ x, s1.σ.loc x = (s1.ρ x : ℤ) := fun x => rfl
  have hTc := pcCatalogMainTime_le M k
  have hTb0 := h2q3k1lg_tbound M (M+k) ((M+k).choose M) 0 (pcCatalogMainTime M k) (by omega) hC
    (Nat.zero_le _) (by simpa using hTc)
  have hAs : (h2q3k1lgArgs.map Expr.cost).sum = 13 := rfl
  refine IEnds.seq ((h2q3k1lgArgs.map Expr.cost).sum+2+pcCatalogMainTime M k)
    (Q₁ := fun σ' r' => ∃ ret μ', h2q3k1lgCatR (deterministicBinaryLocatorMatrices M k Finset.univ)
      scr s1.μ r1' ret μ' r' ∧ σ' = ⟨Function.update s1.σ.loc 16 ret, μ'⟩)
    (IEnds.call (x := 16) (args := h2q3k1lgArgs) (vals := _) hcat
      (fun e he => (slEsr (r := r1') (lim := lim) (σ := s1.σ) hσ1 hB e (hargs e he)).1) hvals
      (fun e he => (slEsr (r := r1') (lim := lim) (σ := s1.σ) hσ1 hB e (hargs e he)).2.2)
      (by omega) le_rfl (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)) ?_ ?_
  · rintro σ' r'' ⟨ret, μ', hR, rfl⟩
    obtain ⟨hret, hcn, hv', hfr', hspan, hrr⟩ := hR
    subst hret
    have hv'' : ∀ i (hi : i < (h2q3k1lgTags M k).length),
        μ' (scr+1+i) = (h2q3k1lgTags M k)[i]-1 := hv'
    have hcn' : μ' scr = (((h2q3k1lgTags M k).length : ℕ) : ℤ) := hcn
    have hlen := h2q3k1lg_len_le M k
    have hTb1 := h2q3k1lg_tbound M (M+k) ((M+k).choose M) (h2q3k1lgTags M k).length
      (pcCatalogMainTime M k) (by omega) hC hlen (by simpa using hTc)
    let s2 : SlSt := ⟨Function.update s1.ρ 16 0, μ', r''⟩
    have hσ2 : (⟨Function.update s1.σ.loc 16 0, μ'⟩ : State) = s2.σ := by
      simp only [SlSt.σ, s2, State.mk.injEq, and_true]
      funext x
      by_cases hx : x = 16
      · subst hx; simp
      · simp [Function.update_apply, hx, SlSt.σ]
    rw [hσ2]
    have htag := h2q3k1lg_tag_range M k
    have hmkv : ∀ i (hi : i < (h2q3k1lgTags M k).length),
        μ' (scr+1+i) = (((μ' (scr+1+i)).toNat : ℕ) : ℤ) := fun i hi => by
      have := (htag i hi).1
      rw [hv'' i hi]
      exact (Int.toNat_of_nonneg (by omega)).symm
    have htail := h2q3k1lg_tail (lim := lim) (P := P) (d := d) s2 r'' (Set.Subset.refl _) hB scr
      (lc+(M+k)*(M+k)) (M+k) (h2q3k1lgTags M k).length (fun i => (μ' (scr+1+i)).toNat)
      (by simp [s2, r3]) (by simp [s2, r5]) hcn'
      (by simpa using hspan 0 le_rfl (by positivity))
      (fun i hi => ⟨hmkv i hi, by simpa [add_assoc] using hspan (1+i) (by positivity) (by push_cast; omega)⟩)
      (fun i hi => by
        have h1 := (htag i hi).1
        have h2 := (htag i hi).2
        have : (((μ' (scr+1+i)).toNat : ℕ) : ℤ) < 2^(M+k) := by rw [← hmkv i hi, hv'' i hi]; omega
        exact_mod_cast this)
      (by omega) (by omega) (by have := hStd.const_le; omega) (by omega)
    refine htail.mono (by omega) ?_
    rintro σ'' r3' ⟨hm, hs, hc⟩
    have hmath := h2q3k1lg_math M k lc scr mem μ' live r3' hG hlc hv''
      (fun z hz => by rw [hfr' z hz, rm]) (by
        rw [← rr]
        exact hr1.trans' (Set.Subset.refl _) |>.trans hrr |>.trans hs)
    rw [hm]
    exact hmath
  · omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

/-- The actual lower-bound call on the canonical mask offsets returns a
cut in the range needed for the following initialized offset read. -/
theorem oracleLightHighZetaCanonicalCut {lim : Limits} {P : Program}
    {d t lookup pStep levels blocks offsets powers : ℕ} {μ : ℕ → ℤ} {b : State}
    (size : Fin blocks → ℕ) (rank : Fin (∑ j,size j))
    (hl : P[lookup]? = some (selectorMaskLookupBody pStep))
    (hs : P[pStep]? = some selectorMaskLookupStepBody)
    (hDepth : d < lim.depth)
    (hOffsets : offsets+(blocks+1) ≤ lim.space)
    (hPowers : powers+levels ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hOne : (1 : ℤ) ≤ lim.word)
    (hBits : blocks+1 < 2^levels) (hFit : ((blocks+1+2^levels : ℕ) : ℤ) ≤ lim.word)
    (hLevels : (levels : ℤ) ≤ lim.word)
    (hSize : ((∑ j,size j : ℕ) : ℤ) ≤ lim.word)
    (hPow : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ))
    (hCells : ∀ i : Fin (blocks+1), μ (offsets+i.val) = ((alignedBlockOffsets size).get i : ℤ))
    (h : Exec lim P d (selectorMaskLookupBody pStep)
      ⟨frame [levels,blocks+1,offsets,(rank.val : ℤ)+1,powers],μ⟩ b t) :
    1 ≤ b.loc 0 ∧ b.loc 0 ≤ (blocks : ℤ)+1 := by
  let table := alignedBlockOffsets size
  let key := alignedBlockDecode table rfl rank
  let code := key.1
  let start := table.get code.castSucc
  have hInterval : start ≤ rank.val ∧ rank.val < table.get code.succ := by
    unfold start code key alignedBlockDecode
    dsimp only
    exact (alignedFindBlock ..).property
  have hMono : Monotone table.get := Fin.monotone_iff_le_succ.mpr (by
    intro i
    change (alignedBlockOffsets size).get i.castSucc ≤ (alignedBlockOffsets size).get i.succ
    rw [alignedBlockOffsets_succ]
    omega)
  have hCode := code.isLt
  have hRank := rank.isLt
  have hTarget : |(rank.val : ℤ)+1| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    omega
  have hSearch (j : ℕ) (hj : j < blocks+1) :
      |μ (offsets+j)| ≤ lim.word ∧
        (μ (offsets+j) < (rank.val : ℤ)+1 ↔ j < code.val+1) := by
    let i : Fin (blocks+1) := ⟨j,hj⟩
    have hGet := hCells i
    change μ (offsets+j) = (table.get i : ℤ) at hGet
    rw [hGet]
    constructor
    · rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact (Nat.cast_le.mpr (alignedBlockOffsets_le_total size i)).trans hSize
    · constructor
      · intro ht
        by_contra hn
        have hNext : code.succ ≤ i := by
          change code.val+1 ≤ j
          omega
        have hHi := hMono hNext
        omega
      · intro ht
        have hi : i ≤ code.castSucc := by
          change j ≤ code.val
          omega
        have hLo := hMono hi
        change table.get i ≤ start at hLo
        omega
  have hRun := selectorMaskLookup_meets (d := d) hl hs (by omega : code.val+1 ≤ blocks+1)
    hBits hLevels hFit hOffsets hPowers hPow hSearch hTarget hSpace hOne hDepth
  exact oracleLightHighZetaCut_of_meets hl (by omega)
    (hRun.mono le_rfl (fun _ _ hr => hr.1)) h

/-- The active offset read addresses use the actual canonical child
mask ranks produced from the decoded parent tape. -/
theorem oracleLightHighZetaCanonicalChildCodes {G : Type*} {n : ℕ}
    {lim : Limits} {P : Program}
    {d t entry pChild pKey pCompact pPair pPack src mask digits keys : ℕ} {μ : ℕ → ℤ} {b : State}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    (parent : {base // AlignedBaseWithinCaps sites cap base}) (coord : Fin n)
    (he : P[entry]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    (hDepth : d+3 < lim.depth) (hSrc : src+n ≤ lim.space) (hMask : mask+n ≤ lim.space)
    (hKeys : keys+8 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word) (hDigits : digits+n+1 ≤ lim.space)
    (hSep : Apart mask n digits (n+1)) (hMaskSrc : Apart mask n src n)
    (hDigitsSrc : Apart digits (n+1) src n) (hKeysSrc : Apart keys 8 src n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hRaw : ∀ i : Fin n, μ (src+i.val) = selectorHighAnchorLetterCode (parent.val i))
    (h : Exec lim P d (selectorHighZetaChildKeysBody pChild)
      ⟨frame [n,src,mask,digits,keys,coord.val],μ⟩ b t) :
    ∀ i : ℤ, 0 ≤ i → i < 4 →
      0 ≤ b.mem ((keys : ℤ)+2*i).toNat ∧
        b.mem ((keys : ℤ)+2*i).toNat < 2^Fintype.card (Fin n) := by
  let code (label : Fin 4) := (alignedCappedBaseOffsetKey sites cap
    ⟨Function.update parent.val coord (some (highZetaLabel label)),
      alignedBaseWithinCaps_update sites cap _ parent.property coord (highZetaLabel label)⟩).1
  have hSpec := selectorHighZetaChildKeys_meets sites cap parent coord he hChild hKey hCompact hPair hPack
    hDepth hSrc hMask hKeys hSpace hSmall hMaskCap hLabelCap hDigits hSep hMaskSrc hDigitsSrc
    hKeysSrc hKeysMask hKeysDigits hRaw
  exact oracleLightHighZetaChildCodes_of_meets code he
    (hSpec.mono le_rfl (fun _ _ hr j => (hr.2.1 j).1)) h

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highZetaReadyAddrNe {base len i slot : ℕ} (h : Outside base len slot)
    (hi : i < len) : base+i ≠ slot := by
  unfold Outside at h
  omega

set_option maxHeartbeats 1000000 in
open Classical in
/-- Actual dense-row execution with canonical numeric premises. The
only incoming ready cells are the offset and power/place tables. -/
theorem oracleLightHighCappedRankedLinks_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n) (row : Fin (∑ code, alignedMaskBlockSize sites cap code))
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
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+5 < lim.depth) (hSlot : slot < lim.space)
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
    (hKeys : keys+8 ≤ lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst 5 keys 8)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hTotal : (∑ code, alignedMaskBlockSize sites cap code) ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let key := alignedCappedBaseOffsetKey sites cap (ranking.symm row)
    let args : List ℤ := [n,row.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,
      maskTape,labelTape,decoded,mask,digits,keys,coord.val,src,zeroCell,dst]
    key.1.val ≤ V → key.2.val ≤ V → key.1.val < 2^bits → key.2.val < 2^bits →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) 5 := by
  intro blocks ranking key args hC hL hCB hLB hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  have hCoord := coord.isLt
  have hKeyEq : key = alignedBlockDecode (alignedBlockOffsets _) rfl row :=
    selectorHighZetaRankedParentKey sites cap row
  let edited := Function.update μ slot (key.1.val : ℤ)
  have hSourceCut : ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ) ≤ lim.word :=
    (Nat.cast_le.mpr hTotal).trans hSpace
  have hLocate := selectorHighZetaBlockLocate_meets (d := d+1)
    (alignedMaskBlockSize sites cap) row hl hLookup hs (by omega) (by omega)
    hPowers hSlot hSpace (by omega) hBinary hFit hLevels hSourceCut hPowSearch hOffsets
  have hPow' : Seg edited powers (powList 2 bits) := hPow.congr (by
    intro i hi
    rw [length_powList] at hi
    exact Function.update_of_ne (highZetaReadyAddrNe hSlotPow hi) (key.1.val : ℤ) μ)
  have hData2' (i) (hi : i < n) : edited (p2+i) = ((2^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highZetaReadyAddrNe hSlotP2 hi) (key.1.val : ℤ) μ).trans (hData2 i hi)
  have hData4' (i) (hi : i < n) : edited (p4+i) = ((4^i : ℕ) : ℤ) :=
    (Function.update_of_ne (highZetaReadyAddrNe hSlotP4 hi) (key.1.val : ℤ) μ).trans (hData4 i hi)
  have hDecodeSpec := selectorHighZetaDecodeKey_meets (d := d+1) sites cap (ranking.symm row) hd
    hDecode hDigit hDiv hm hq hMerge (by omega) hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word
    hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit
    hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask
    hDecodedMask hDecodedLabels hData2' hData4' hC hL hCB hLB
  obtain ⟨final,hTrack,hSpan⟩ := oracleLightHighZetaRankedLinks_initialized hl hLookup hs
    hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hCompact hPair hKey hPack hLinks hRankLookup h
    (by simpa [frame,args,Nat.cast_add] using hOffsetReady)
    (by simpa [frame,args] using hSearchReady)
    (by
      intro i hi hj
      change i < (levels : ℤ) at hj
      change 0 < μ ((powers : ℤ)+i).toNat
      have hEq : ((powers : ℤ)+i).toNat = powers+i.toNat := by omega
      rw [hEq,hPowSearch _ (by omega)]
      positivity)
    (by simpa [frame,args] using hPowReady)
    (by simpa [frame,args] using h2Ready)
    (by simpa [frame,args] using h4Ready)
    (by simp [frame,args,hCoord])
    (by
      intro i j hi hI hj hJ
      change ((keys : ℤ)+2*i).toNat ≠ ((dst : ℤ)+j).toNat
      intro hEq
      unfold Apart at hDstKeys
      omega)
    (by
      intro state cost hRun
      exact oracleLightHighZetaCanonicalCut (d := d+2) (alignedMaskBlockSize sites cap) row hLookup hs
        (by omega) (by omega) hPowers hSpace (by omega) hBinary hFit hLevels
        hSourceCut hPowSearch hOffsets (by simpa [frame,args,Nat.cast_add] using hRun))
    (by
      intro located locateTime hLocated decodedState decodeTime hDecodedRun observed observedTime hObserved
      obtain ⟨program,hh,reference,spent,hRef,hTime,hResult⟩ := hLocate
      rw [hl,Option.some.injEq] at hh
      subst program
      have hEq := (oracleNativeExec_unique hRef (by simpa [frame,args,blocks,Nat.cast_pow] using hLocated)).1
      subst located
      rw [← hKeyEq] at hResult
      obtain ⟨hPos,hMaskOut,hKeep⟩ := hResult
      have hMem : reference.mem = edited := by
        funext x
        by_cases he : x = slot
        · subst x
          rw [hMaskOut]; exact (Function.update_self slot _ μ).symm
        · exact (hKeep x he).trans (Function.update_of_ne he _ μ).symm
      obtain ⟨program,hh',reference',spent',hRef',hTime',hResult'⟩ := hDecodeSpec
      rw [hd,Option.some.injEq] at hh'
      subst program
      have hEq' := (oracleNativeExec_unique hRef'
        (by simpa [frame,args,hPos,hMaskOut,hMem] using hDecodedRun)).1
      subst decodedState
      intro i hi hj
      exact oracleLightHighZetaCanonicalChildCodes (d := d+2) sites cap (ranking.symm row) coord
        hChildren hChild hKey hCompact hPair hPack (by omega) (by omega) hMask hKeys hSpace hSmall
        hMaskCap hLabelCap hDigits hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        hResult'.2.1 (by simpa [frame,args] using hObserved) i hi hj)
  exact ⟨final,hTrack,by simpa [frame,args] using hSpan⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highCappedSubApart {a width offset width' b len : ℕ}
    (h : Apart a width b len) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b len := by
  unfold Apart at *
  omega

private theorem highCappedOffsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1200000 in
open Classical in
/-- Track the actual all-row worker from initialized static tables.
The row decoder and child key scratch may start uninitialized. -/
theorem oracleLightHighCappedRankedSweep_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys src zeroCell dst V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (coord : Fin n)
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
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
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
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
    (hKeys : keys+8 ≤ lim.space) (hDst : dst+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8) (hDstRaw : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart dst (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)))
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
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys coord.val src zeroCell dst
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart dst (5*count) powers bits → Apart dst (5*count) p2 n → Apart dst (5*count) p4 n →
    Apart dst (5*count) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart dst (5*count) powers levels →
    (∀ j : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm j)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaRankedSweepBody pRow) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaRankedSweepBody pRow)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (dst : ℤ) (5*count) ∧
      ∀ x, Outside dst (5*count) x → ¬ scratch x → out.mem x = μ x := by
  intro count blocks ranking args scratch hScratchOff hDstPow hDstP2 hDstP4 hDstOffsets hScratchPow
    hScratchSearch hSearchFit hDstSearch hKeyFit hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  change offsets+(blocks+1) ≤ fr at hOff
  change dst+5*count ≤ fr at hDst
  let stable (mem : ℕ → ℤ) := ∀ x, Outside dst (5*count) x → ¬ scratch x → mem x = μ x
  obtain ⟨final,hTracked,hSpan,hStable⟩ := oracleLightHighZetaRankedSweep_initialized stable hRow h
    (by intro x hx hs; rfl) (by
      intro before after fuel live hStable hLive hNonneg hBound hLoc hRun
      have hI : before.loc 21 < count := by
        simpa [args,frame,selectorHighZetaRankedSweepArgs] using hBound
      let k := (before.loc 21).toNat
      have hk : k < count := by dsimp [k]; omega
      let row : Fin count := ⟨k,hk⟩
      let links := dst+5*k
      have hMul : 5*k+5 ≤ 5*count := by omega
      have hLinkAddr : links+5 ≤ lim.space := by dsimp [links]; omega
      have hKD : Apart links 5 keys 8 := highCappedSubApart hDstKeys hMul
      have hRD : Apart links 5 decoded n := highCappedSubApart hDstRaw hMul
      have hOD : Apart links 5 offsets blocks := highCappedSubApart hDstOff hMul
      have hRead (a len i : ℕ) (hApart : Apart dst (5*count) a len)
          (hi : i < len) (hClean : ¬ scratch (a+i)) : before.mem (a+i) = μ (a+i) :=
        hStable _ (highCappedOffsetOutside hApart hi) hClean
      have hSearch (i : ℕ) (hi : i < levels) : before.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
        (hRead powers levels i hDstSearch hi (hScratchSearch _ (by omega)
          (by unfold Outside; omega))).trans (hPowSearch i hi)
      have hOffsets' (i : Fin (blocks+1)) :
          before.mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
        have hi := i.isLt
        have hClean : ¬ scratch (offsets+i.val) := by
          intro hS
          rcases hScratchOff _ hS with hOutside | hAbove
          · unfold Outside at hOutside
            omega
          · omega
        exact (hRead offsets (blocks+1) i.val hDstOffsets hi hClean).trans (hOffsets i)
      have hPow' : Seg before.mem powers (powList 2 bits) := hPow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact hRead powers bits i hDstPow hi (hScratchPow _ (by omega)
          (Or.inl (by unfold Outside; omega))))
      have hData2' (i : ℕ) (hi : i < n) : before.mem (p2+i) = ((2^i : ℕ) : ℤ) :=
        (hRead p2 n i hDstP2 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
      have hData4' (i : ℕ) (hi : i < n) : before.mem (p4+i) = ((4^i : ℕ) : ℤ) :=
        (hRead p4 n i hDstP4 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
      obtain ⟨hC,hL,hCB,hLB⟩ := hKeyFit row
      have hExec : Exec lim P (d+1) (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow)
          ⟨frame [n,row.val,levels,blocks,offsets,powers,slot,p2,p4,fr,bits,maskTape,labelTape,decoded,
            mask,digits,keys,coord.val,src,zeroCell,links],before.mem⟩ after fuel := by
        have hFrozen (i : ℕ) (h21 : i ≠ 21) (h22 : i ≠ 22) : before.loc i = (frame args) i :=
          hLoc i h21 h22
        have hkZ : (k : ℤ) = before.loc 21 := Int.toNat_of_nonneg hNonneg
        simp [frame,args,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,links,row,hFrozen,
          Nat.cast_add,Nat.cast_mul,hkZ,blocks] at hRun ⊢
        exact hRun
      obtain ⟨rowReady,hRowTrack,hSpanRow⟩ := oracleLightHighCappedRankedLinks_initialized sites cap
        coord row hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild
        hKey hCompact hPair hPack hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit
        hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
        hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
        hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
        hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw
        hKeysRaw hKeysMask hKeysDigits hKD hOff (by omega) hOffsets' hC hL hCB hLB
        (fun i hi hj => hLive (hOffsetReady i hi hj))
        (fun i hi hj => hLive (hSearchReady i hi hj)) (fun i hi hj => hLive (hPowReady i hi hj))
        (fun i hi hj => hLive (h2Ready i hi hj)) (fun i hi hj => hLive (h4Ready i hi hj)) hExec
      have hSpec := selectorHighCappedRankedLinks_meets (d := d+1) sites cap coord row hRow hl hLookup hs
        hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack
        hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit hSearch hPlaces2 hPlaces4
        hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow' hRegion hPlaces2Fit hPlaces4Fit
        hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4
        hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4' hSlotPow hSlotP2
        hSlotP4 hMask hDigits hKeys hLinkAddr hZero hSmall hMaskCap hLabelCap hSep hMaskRaw
        hDigitsRaw hKeysRaw hKeysMask hKeysDigits hKD hRD hOff hOD hMaskOff hDigitsOff hKeysOff
        hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hSrc hOffsets' hC hL hCB hLB
      obtain ⟨code,hCode,ref,spent,hRef,hTime,hPost⟩ := hSpec
      rw [hRow,Option.some.injEq] at hCode
      subst code
      obtain ⟨rfl,rfl⟩ := oracleNativeExec_unique hExec hRef
      have hFrozen (i : ℕ) (h21 : i ≠ 21) (h22 : i ≠ 22) : before.loc i = (frame args) i :=
        hLoc i h21 h22
      have hkZ : (k : ℤ) = before.loc 21 := Int.toNat_of_nonneg hNonneg
      refine ⟨rowReady,?_,?_,?_⟩
      · simpa [frame,args,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,links,row,hFrozen,
          Nat.cast_add,Nat.cast_mul,hkZ,blocks] using hRowTrack
      · simpa [frame,args,selectorHighZetaRankedSweepArgs,links,Nat.cast_add,Nat.cast_mul,hkZ] using hSpanRow
      · intro x hO hS
        have hx : x < fr := not_le.mp (fun h => hS (Or.inl h))
        have hsl : x ≠ slot := fun h => hS (Or.inr (Or.inl h))
        have hmt : Outside maskTape n x := Classical.byContradiction (fun h => hS (Or.inr (Or.inr (Or.inl h))))
        have hlt : Outside labelTape n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        have hD : Outside decoded n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
        have hM : Outside mask n x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
        have hL : Outside digits (n+1) x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
        have hK : Outside keys 8 x := Classical.byContradiction
          (fun h => hS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))))
        have hO' : Outside links 5 x := by unfold Outside at *; dsimp [links]; omega
        exact (hPost.2.2 x hx hsl hmt hlt hD hM hL hK hO').trans (hStable x hO hS))
  exact ⟨final,hTracked,by simpa [frame,args,selectorHighZetaRankedSweepArgs] using hSpan,hStable⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private theorem highCappedLayerSubApart {a width offset width' b len : ℕ}
    (h : Apart a width b len) (ha : offset+width' ≤ width) :
    Apart (a+offset) width' b len := by
  unfold Apart at *
  omega

private theorem highCappedLayerOffsetOutside {a width b len i : ℕ}
    (h : Apart a width b len) (hi : i < len) : Outside a width (b+i) := by
  unfold Apart Outside at *
  omega

set_option maxHeartbeats 1500000 in
open Classical in
/-- Whole link-region initialization from the static ready tables.
The proof follows actual coordinate and row calls, without prepared links. -/
theorem oracleLightHighCappedZetaLinkSchedule_initialized {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d t pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ} {out : State} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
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
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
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
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let args := selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
      key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    Exec lim P d (selectorHighZetaLinkScheduleBody pSweep) ⟨frame args,μ⟩ out t →
    ∃ final, OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
      ⟨frame args,μ⟩ out t ready final ∧ oracleLightDenseSpan final (links : ℤ) ((5*count : ℤ)*n) ∧
      ∀ x, Outside links (5*count*n) x → ¬ scratch x → out.mem x = μ x := by
  intro count blocks ranking args scratch hScratchOff hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow
    hScratchSearch hSearchFit hLinkSearch hKeyFit hOffsetReady hSearchReady hPowReady h2Ready h4Ready h
  have hSpace := hRadix4.space
  have hFree := hRadix4.free
  have hFr : fr ≤ lim.space := (Nat.le_add_right fr _).trans hFree
  change offsets+(blocks+1) ≤ fr at hOff
  change links+5*count*n ≤ fr at hRegionLinks
  change arena+count*n ≤ lim.space at hArena
  let stable (mem : ℕ → ℤ) := ∀ x, Outside links (5*count*n) x → ¬ scratch x → mem x = μ x
  obtain ⟨final,hTracked,hSpan,hStable⟩ := oracleLightHighZetaLinkSchedule_initialized stable hSweep h
    (by intro x hx hs; rfl) (by simp [frame,args,selectorHighZetaLinkScheduleArgs]) (by
      intro before after fuel live hStable hLive hNonneg hBound hLoc hRun
      have hI : before.loc 20 < n := by simpa [args,frame,selectorHighZetaLinkScheduleArgs] using hBound
      let k := (before.loc 20).toNat
      have hk : k < n := by dsimp [k]; omega
      let coord : Fin n := ⟨n-1-k,by omega⟩
      let layer := links+5*count*k
      let source := arena+count*k
      have hMul := Nat.mul_le_mul_left (5*count) (show k+1 ≤ n by omega)
      rw [Nat.mul_succ] at hMul
      have hSrcMul := Nat.mul_le_mul_left count (show k+1 ≤ n by omega)
      rw [Nat.mul_succ] at hSrcMul
      have hLayer : layer+5*count ≤ fr := by dsimp [layer]; omega
      have hSrc : source+count ≤ lim.space := by dsimp [source]; omega
      have hRead (a len i : ℕ) (hApart : Apart links (5*count*n) a len)
          (hi : i < len) (hClean : ¬ scratch (a+i)) : before.mem (a+i) = μ (a+i) :=
        hStable _ (highCappedLayerOffsetOutside hApart hi) hClean
      have hSearch (i : ℕ) (hi : i < levels) : before.mem (powers+i) = ((2^i : ℕ) : ℤ) :=
        (hRead powers levels i hLinkSearch hi (hScratchSearch _ (by omega)
          (by unfold Outside; omega))).trans (hPowSearch i hi)
      have hOffsets' (i : Fin (blocks+1)) :
          before.mem (offsets+i.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get i : ℤ) := by
        have hi := i.isLt
        have hClean : ¬ scratch (offsets+i.val) := by
          intro hS
          rcases hScratchOff _ hS with hOutside | hAbove
          · unfold Outside at hOutside
            omega
          · omega
        exact (hRead offsets (blocks+1) i.val hLinkOffsets hi hClean).trans (hOffsets i)
      have hPow' : Seg before.mem powers (powList 2 bits) := hPow.congr (by
        intro i hi
        rw [length_powList] at hi
        exact hRead powers bits i hLinkPow hi (hScratchPow _ (by omega)
          (Or.inl (by unfold Outside; omega))))
      have hData2' (i : ℕ) (hi : i < n) : before.mem (p2+i) = ((2^i : ℕ) : ℤ) :=
        (hRead p2 n i hLinkP2 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inl (by unfold Outside; omega))))).trans (hData2 i hi)
      have hData4' (i : ℕ) (hi : i < n) : before.mem (p4+i) = ((4^i : ℕ) : ℤ) :=
        (hRead p4 n i hLinkP4 hi (hScratchPow _ (by omega)
          (Or.inr (Or.inr (by unfold Outside; omega))))).trans (hData4 i hi)
      have hFrozen (i : ℕ) (h20 : i ≠ 20) (h21 : i ≠ 21) : before.loc i = (frame args) i :=
        hLoc i h20 h21
      have hkZ : (k : ℤ) = before.loc 20 := Int.toNat_of_nonneg hNonneg
      have hCoordZ : (coord.val : ℤ) = (n : ℤ)-1-before.loc 20 := by
        dsimp [coord]
        omega
      have hExec : Exec lim P (d+1) (selectorHighZetaRankedSweepBody pRow)
          ⟨frame (selectorHighZetaRankedSweepArgs n count levels blocks offsets powers slot p2 p4 fr bits
            maskTape labelTape decoded mask digits keys coord.val source zeroCell layer),before.mem⟩
          after fuel := by
        simpa [frame,args,selectorHighZetaLinkScheduleArgs,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,
          layer,source,hFrozen,Nat.cast_add,Nat.cast_mul,hkZ,hCoordZ] using hRun
      obtain ⟨layerReady,hLayerTrack,hSpanLayer,hKeepLayer⟩ := oracleLightHighCappedRankedSweep_initialized
        sites cap coord hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild
        hKey hCompact hPair hPack hLinks hRankLookup (by omega) hSlot hPowers hLevels hBinary hFit
        hSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow'
        hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers
        hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2' hData4'
        hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hLayer hZero hSmall hMaskCap hLabelCap hSep hMaskRaw
        hDigitsRaw hKeysRaw hKeysMask hKeysDigits
        (highCappedLayerSubApart hDstKeys hMul) (highCappedLayerSubApart hDstRaw hMul) hOff
        (highCappedLayerSubApart hDstOff hMul) hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff
        hLabelTapeOff hSlotOff hSrc hOffsets' hScratchOff
        (highCappedLayerSubApart hLinkPow hMul) (highCappedLayerSubApart hLinkP2 hMul)
        (highCappedLayerSubApart hLinkP4 hMul) (highCappedLayerSubApart hLinkOffsets hMul)
        hScratchPow hScratchSearch hSearchFit (highCappedLayerSubApart hLinkSearch hMul) hKeyFit
        (fun i hi hj => hLive (hOffsetReady i hi hj))
        (fun i hi hj => hLive (hSearchReady i hi hj)) (fun i hi hj => hLive (hPowReady i hi hj))
        (fun i hi hj => hLive (h2Ready i hi hj)) (fun i hi hj => hLive (h4Ready i hi hj)) hExec
      refine ⟨layerReady,?_,?_,?_⟩
      · simpa [frame,args,selectorHighZetaLinkScheduleArgs,selectorHighZetaRankedSweepArgs,Expr.val,Op.eval,
          layer,source,count,blocks,Nat.cast_sum,Nat.cast_pow,hFrozen,Nat.cast_add,Nat.cast_mul,hkZ,hCoordZ] using hLayerTrack
      · simpa [frame,args,selectorHighZetaLinkScheduleArgs,layer,count,Nat.cast_sum,Nat.cast_add,Nat.cast_mul,hkZ] using hSpanLayer
      · intro x hO hS
        have hO' : Outside layer (5*count) x := by unfold Outside at *; dsimp [layer]; omega
        exact (hKeepLayer x hO' hS).trans (hStable x hO hS))
  exact ⟨final,hTracked,by simpa [frame,args,selectorHighZetaLinkScheduleArgs] using hSpan,hStable⟩

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
open Light Light.Filter2

private def linkedObservedArgs (offset count : ℕ) : List Expr :=
  (List.range count).map fun i => v (offset+i)

/-- ABI is the native link schedule's 20 words followed by the
observed zeta worker's 14 words. Slot 34 is the first return scratch. -/
def oracleLightHighLinkedObservedZetaBody (pLink : ℕ) : Stmt :=
  .call pLink (linkedObservedArgs 0 20) 34 ;;
  .call 65 (linkedObservedArgs 20 14) 0







/-- Cells read by the observed-zeta stage before it produces values,
seeds or the common multiple. -/
def selectorHighObservedInputCell (powers powerLen orders ctx left right count zeroCell x : ℕ) : Prop :=
  ¬ Outside powers powerLen x ∨ ¬ Outside orders count x ∨ ¬ Outside ctx 2 x ∨
    ¬ Outside left count x ∨ ¬ Outside right count x ∨ x = zeroCell



set_option maxHeartbeats 800000 in
open Classical in
/-- Run the concrete link generator with its exact native cost,
ready span, canonical pointer values, and protected heap frame. -/
theorem oracleLightHighCappedZetaLinkSchedule_produces {G : Type} {n : ℕ} {lim : Limits} {P : Program}
    {d entry pSweep pRow pLocate pLookup pStep pDecode pDigit pDiv pMod pQuot pMerge pLinkRow pChildren pChild
      pKey pCompact pPair pPack pLinks pRank levels offsets powers slot p2 p4 fr bits
      maskTape labelTape decoded mask digits keys arena zeroCell links V : ℕ} {μ : ℕ → ℤ} {ready : Set ℤ}
    (sites : G → Finset (Fin n)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin n) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (he : P[entry]? = some (selectorHighZetaLinkScheduleBody pSweep))
    (hSweep : P[pSweep]? = some (selectorHighZetaRankedSweepBody pRow))
    (hRow : P[pRow]? = some (selectorHighZetaRankedLinksBody pLocate pDecode pLinkRow))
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
    (hLinkRow : P[pLinkRow]? = some (selectorHighZetaLinksFromDigitsBody pChildren pLinks))
    (hChildren : P[pChildren]? = some (selectorHighZetaChildKeysBody pChild))
    (hChild : P[pChild]? = some (selectorHighZetaChildKeyBody pKey))
    (hKey : P[pKey]? = some (selectorHighZetaCompactKeyBody pCompact pPair))
    (hCompact : P[pCompact]? = some selectorHighZetaDigitCompactBody)
    (hPair : P[pPair]? = some (selectorHighZetaPackKeyBody pPack))
    (hPack : P[pPack]? = some selectorHighZetaPackDigitsBody)
    {pRankLookup : ℕ}
    (hLinks : P[pLinks]? = some (selectorHighZetaLinksBody pRankLookup))
    (hRankLookup : P[pRankLookup]? = some selectorHighZetaRankLookupBody)
    (hDepth : d+7 < lim.depth) (hSlot : slot < lim.space)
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
    (hKeys : keys+8 ≤ lim.space) (hRegionLinks : links+5*(∑ code, alignedMaskBlockSize sites cap code)*n ≤ fr)
    (hZero : zeroCell < lim.space)
    (hSmall : (8 : ℤ) ≤ lim.word) (hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word)
    (hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word)
    (hSep : Apart mask n digits (n+1)) (hMaskRaw : Apart mask n decoded n)
    (hDigitsRaw : Apart digits (n+1) decoded n) (hKeysRaw : Apart keys 8 decoded n)
    (hKeysMask : Apart keys 8 mask n) (hKeysDigits : Apart keys 8 digits (n+1))
    (hDstKeys : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) keys 8) (hDstRaw : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) decoded n)
    (hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr)
    (hDstOff : Apart links (5*(∑ code, alignedMaskBlockSize sites cap code)*n) offsets (2^Fintype.card (Fin n)))
    (hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)))
    (hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)))
    (hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)))
    (hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)))
    (hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)))
    (hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)))
    (hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot)
    (hArena : arena+(∑ code, alignedMaskBlockSize sites cap code)*n ≤ lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1),
      μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let blocks : ℕ := 2^Fintype.card (Fin n)
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin n)).reverse
    let scratch := fun x =>
      fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨
      ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x
    ((5*count : ℕ) : ℤ) ≤ lim.word →
    (∀ x, scratch x → Outside links (5*count*n) x) →
    (∀ x, scratch x → Outside offsets (blocks+1) x ∨ fr ≤ x) →
    Apart links (5*count*n) powers bits → Apart links (5*count*n) p2 n → Apart links (5*count*n) p4 n →
    Apart links (5*count*n) offsets (blocks+1) →
    (∀ x, x < fr → (¬ Outside powers bits x ∨ ¬ Outside p2 n x ∨ ¬ Outside p4 n x) → ¬ scratch x) →
    (∀ x, x < fr → ¬ Outside powers levels x → ¬ scratch x) →
    powers+levels ≤ fr → Apart links (5*count*n) powers levels →
    (∀ i : Fin count, let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
       key.1.val ≤ V ∧ key.2.val ≤ V ∧ key.1.val < 2^bits ∧ key.2.val < 2^bits) →
    oracleLightDenseSpan ready (offsets : ℤ) ((blocks+1 : ℕ) : ℤ) →
    oracleLightDenseSpan ready (powers : ℤ) levels → oracleLightDenseSpan ready (powers : ℤ) bits →
    oracleLightDenseSpan ready (p2 : ℤ) n → oracleLightDenseSpan ready (p4 : ℤ) n →
    ∃ mid time final,
      time ≤ selectorHighZetaLinkScheduleTime n count levels V bits ∧
      OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody pSweep)
        ⟨frame (selectorHighZetaLinkScheduleArgs n count levels blocks offsets powers slot p2 p4 fr bits
          maskTape labelTape decoded mask digits keys arena zeroCell links),μ⟩ mid time ready final ∧
      oracleLightDenseSpan final (links : ℤ) (5*count*schedule.length : ℕ) ∧
      (∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
        mid.mem (links+5*count*k+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[k] (arena+count*k) zeroCell i j : ℤ)) ∧
      ∀ x, Outside links (5*count*schedule.length) x → ¬ scratch x → mid.mem x = μ x := by
  intro count blocks ranking bases fallback lookup schedule scratch hCountSmall hScratch hScratchOff
    hLinkPow hLinkP2 hLinkP4 hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
    hOffsetReady hSearchReady hPowReady h2Ready h4Ready
  have hLength : schedule.length = n := by simp [schedule,Fin.sort_univ]
  have hSem := selectorHighCappedZetaLinkSchedule_meets sites cap he hSweep hRow hl hLookup hs
    hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey hCompact hPair hPack hLinks
    hRankLookup hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2
    hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit
    hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4
    hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys
    hRegionLinks hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits
    hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff
    hSlotOff hArena hOffsets hCountSmall hScratch hScratchOff hLinkPow hLinkP2 hLinkP4 hLinkOffsets
    hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
  obtain ⟨body,hBody,mid,time,hExec,hTime,hPost⟩ := hSem
  rw [he,Option.some.injEq] at hBody
  subst body
  obtain ⟨final,hTrace,hSpan,hKeep⟩ := oracleLightHighCappedZetaLinkSchedule_initialized sites cap
    hSweep hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren hChild hKey
    hCompact hPair hPack hLinks hRankLookup hDepth hSlot hPowers hLevels hBinary hFit hPowSearch
    hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit
    hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2
    hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2
    hSlotP4 hMask hDigits hKeys hRegionLinks hZero hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw
    hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff
    hMaskTapeOff hLabelTapeOff hSlotOff hArena hOffsets hScratchOff hLinkPow hLinkP2 hLinkP4
    hLinkOffsets hScratchPow hScratchSearch hSearchFit hLinkSearch hKeyFit
    hOffsetReady hSearchReady hPowReady h2Ready h4Ready hExec
  refine ⟨mid,time,final,hTime,hTrace,?_,?_,?_⟩
  · simpa only [hLength,Nat.cast_mul,Nat.cast_ofNat] using hSpan
  · intro k hk i j
    exact hPost.2.1 (⟨k,hk⟩ : Fin schedule.length) i j
  · simpa only [hLength] using hKeep

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: sub-skeleton (formats and specifications)

Every index there is a parameter, so its 22 bodies
are a fixed leaf library (`h2q3k2Leaves`, with `powTableBody`). F2 adds one new body,
`h2q3k2Body`, fixed here:

1. It reads `S = sites` (`dsc[0]`, with `dsc = rw[2]` and `rw = r₀[1]`), `count = r₀[6]` and
   `offT = r₀[4]`.
2. It lays out the tables in the workspace `w`: `p2 = w`, `p4 = w+S`, `pw = w+2S` (`bits = 2S+2`
   cells), then `maskTape, labelTape, decoded, mask` (`S` each), `digits` (`S+1`), `keys` (`8`),
   `slot` (`1`) and the frontier `fr = w+9S+12`.
3. It builds `p2 = 2^i`, `p4 = 4^i` (`i < S`) and `pw = powList 2 bits` with `powTableBody`
   (`powTable_meets`). The search table is `pw` itself, with `levels = S+2 ≤ bits`.
4. It reads `blocks = pw[S] = 2^S`.
5. It calls the generator with `n = S`, `levels = S+2`, `bits = 2S+2`, `arena = dst`,
   `zeroCell = zc`, `links = lk` and `offsets = offT`. `V = 4^S` is a proof parameter only.

The legacy frame only covers cells below `fr`, so the body runs under the restricted limits
`h2Q3KLim lim (w+h2Q3KColWs D)`. `h2Q3K_imeets_restrict` gives the upper frame, and
`h2Q3KT_links` moves the table from `Fin sites` to `D.I`. Both steps are in the proved
composition.

Word facts: `2^(7·sites+5) ≤ h2Q3KW` (`h2q3kw_pow_le_W`, with the guard from
`h2q3kw_of_rec`) covers `2^S+1+2^levels`, `4^i·2^bits`, `2^n`, `4^n` and `5·count`
(`count ≤ 4^S·2^S`).

The driver meets both, because its arena and zero cell lie below its call
workspace.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The procedure addresses of the F2 library. -/
structure H2Q3K2Addr where
  top : ℕ
  pow : ℕ
  entry : ℕ
  sweep : ℕ
  row : ℕ
  locate : ℕ
  lookup : ℕ
  step : ℕ
  decode : ℕ
  digit : ℕ
  div : ℕ
  divmod : ℕ
  emod : ℕ
  quot : ℕ
  merge : ℕ
  linkRow : ℕ
  children : ℕ
  child : ℕ
  key : ℕ
  compact : ℕ
  pair : ℕ
  pack : ℕ
  links : ℕ
  rankLookup : ℕ

/-- The leaf library (`pow`, then the 22 bodies of the link generator, in the order of the
fields of `H2Q3K2Addr`). -/
def h2q3k2Leaves (A : H2Q3K2Addr) : Program :=
  [powTableBody, selectorHighZetaLinkScheduleBody A.sweep, selectorHighZetaRankedSweepBody A.row,
    selectorHighZetaRankedLinksBody A.locate A.decode A.linkRow,
    selectorHighZetaBlockLocateBody A.lookup, selectorMaskLookupBody A.step,
    selectorMaskLookupStepBody, selectorHighZetaDecodeKeyBody A.digit A.merge,
    selectorHighOwnerCatalogDecodeBody A.div, selectorHighOwnerCatalogDigitBody A.divmod,
    selectorNatDivmodBody A.emod A.quot, emodBody, exactQuotientBody,
    selectorHighZetaParentDigitsBody, selectorHighZetaLinksFromDigitsBody A.children A.links,
    selectorHighZetaChildKeysBody A.child, selectorHighZetaChildKeyBody A.key,
    selectorHighZetaCompactKeyBody A.compact A.pair, selectorHighZetaDigitCompactBody,
    selectorHighZetaPackKeyBody A.pack, selectorHighZetaPackDigitsBody,
    selectorHighZetaLinksBody A.rankLookup, selectorHighZetaRankLookupBody]

/-- The leaf code facts: the `P[i]? = some _` hypotheses of
`oracleLightHighCappedZetaLinkSchedule_produces` and of `powTable_meets`. -/
def H2Q3K2LeafOK (A : H2Q3K2Addr) (P : Program) : Prop :=
  P[A.pow]? = some powTableBody ∧
  P[A.entry]? = some (selectorHighZetaLinkScheduleBody A.sweep) ∧
  P[A.sweep]? = some (selectorHighZetaRankedSweepBody A.row) ∧
  P[A.row]? = some (selectorHighZetaRankedLinksBody A.locate A.decode A.linkRow) ∧
  P[A.locate]? = some (selectorHighZetaBlockLocateBody A.lookup) ∧
  P[A.lookup]? = some (selectorMaskLookupBody A.step) ∧
  P[A.step]? = some selectorMaskLookupStepBody ∧
  P[A.decode]? = some (selectorHighZetaDecodeKeyBody A.digit A.merge) ∧
  P[A.digit]? = some (selectorHighOwnerCatalogDecodeBody A.div) ∧
  P[A.div]? = some (selectorHighOwnerCatalogDigitBody A.divmod) ∧
  P[A.divmod]? = some (selectorNatDivmodBody A.emod A.quot) ∧
  P[A.emod]? = some emodBody ∧ P[A.quot]? = some exactQuotientBody ∧
  P[A.merge]? = some selectorHighZetaParentDigitsBody ∧
  P[A.linkRow]? = some (selectorHighZetaLinksFromDigitsBody A.children A.links) ∧
  P[A.children]? = some (selectorHighZetaChildKeysBody A.child) ∧
  P[A.child]? = some (selectorHighZetaChildKeyBody A.key) ∧
  P[A.key]? = some (selectorHighZetaCompactKeyBody A.compact A.pair) ∧
  P[A.compact]? = some selectorHighZetaDigitCompactBody ∧
  P[A.pair]? = some (selectorHighZetaPackKeyBody A.pack) ∧
  P[A.pack]? = some selectorHighZetaPackDigitsBody ∧
  P[A.links]? = some (selectorHighZetaLinksBody A.rankLookup) ∧
  P[A.rankLookup]? = some selectorHighZetaRankLookupBody

/-- The F2 body (locals `0 r₀, 1 lk, 2 dst, 3 zc, 4 w`; see the module doc). -/
def h2q3k2Body (pPow pEntry : ℕ) : Stmt :=
  .set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
  .set 6 (M (v 0 +' k 6)) ;; .set 7 (M (v 0 +' k 4)) ;;
  .set 8 (v 5 +' k 2) ;; .set 9 ((v 5 *' k 2) +' k 2) ;;
  .set 11 (v 4) ;; .set 12 (v 4 +' v 5) ;; .set 13 (v 12 +' v 5) ;; .set 14 (v 13 +' v 9) ;;
  .set 15 (v 14 +' v 5) ;; .set 16 (v 15 +' v 5) ;; .set 17 (v 16 +' v 5) ;;
  .set 18 (v 17 +' v 5) ;; .set 19 ((v 18 +' v 5) +' k 1) ;; .set 20 (v 19 +' k 8) ;;
  .set 21 (v 20 +' k 1) ;;
  .call pPow [v 11, v 5, k 2] 22 ;; .call pPow [v 12, v 5, k 4] 22 ;;
  .call pPow [v 13, v 9, k 2] 22 ;;
  .set 10 (M (v 13 +' v 5)) ;;
  .call pEntry [v 5, v 6, v 8, v 10, v 7, v 13, v 20, v 11, v 12, v 21, v 9, v 14, v 15, v 16,
    v 17, v 18, v 19, v 2, v 3, v 1] 22 ;;
  .set 0 (k 0)

/-- (K2a) The body at `A.top`, under the limits restricted to the workspace end, writes the
link table over `Fin sites` (`H2Q3KTLinksAt`) and keeps every cell below `w` outside the table.
Hypotheses: those of `H2Q3KLinksSpec`. -/
def H2Q3K2BodySpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (A : H2Q3K2Addr) (P : Program) :
    Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3KObj x hp) (lk dst zc w : ℕ),
    o.Rec Q ps lim hn source plan b hb mem live → Std lim → d+12 ≤ lim.depth →
    o.fr₀ ≤ lk → lk+5*o.D.count*h2QSites x hp ≤ w → w+h2Q3KColWs o.D ≤ lim.space →
    dst+o.D.count*(h2QSites x hp+1) ≤ w → zc < w →
    ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word →
    IMeets (h2Q3KLim lim (w+h2Q3KColWs o.D)) P A.top d
      [(o.r₀ : ℤ),(lk : ℤ),(dst : ℤ),(zc : ℤ),(w : ℤ)] mem live
      (c*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => (∀ y < w, Outside lk (5*o.D.count*h2QSites x hp) y → μ' y = mem y) ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' lk (5*o.D.count*h2QSites x hp) ∧
        H2Q3KTLinksAt o.D o.e μ' lk dst zc)

/-- The sub-addresses of the F2 library at base `b` (leaves `b..b+22`, the body at `b+23`). -/
def h2q3k2Addr (b : ℕ) : H2Q3K2Addr where
  pow := b
  entry := b+1
  sweep := b+2
  row := b+3
  locate := b+4
  lookup := b+5
  step := b+6
  decode := b+7
  digit := b+8
  div := b+9
  divmod := b+10
  emod := b+11
  quot := b+12
  merge := b+13
  linkRow := b+14
  children := b+15
  child := b+16
  key := b+17
  compact := b+18
  pair := b+19
  pack := b+20
  links := b+21
  rankLookup := b+22
  top := b+23

/-- The F2 library at base `b`. -/
def h2q3k2Lib (b : ℕ) : Program :=
  h2q3k2Leaves (h2q3k2Addr b) ++ [h2q3k2Body (h2q3k2Addr b).pow (h2q3k2Addr b).entry]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
|---|---|---|---|
The generator's IMeets is the `∃ mid time final` of `_produces` with `IMeets.of_body`. The powers tables need `IMeets` for `powTableBody`: `powTable_meets` plus a short initialized lemma (stores only, as `selectorHighZetaColumnStore_initialized`). The word facts come from `h2q3kw_pow_le_W` and `h2q3kw_of_rec`. Keys: `key.1 < 2^S ≤ V = 4^S` and `key.2 < 4^S`. |

`h2Q3K_k2_links_of_parts : type_of% @h2Q3K_k2_links` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (K2a, L) The F2 body. -/
def h2Q3K2_body.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ, ∀ (A : H2Q3K2Addr) (P : Program),
    P[A.top]? = some (h2q3k2Body A.pow A.entry) → H2Q3K2LeafOK A P →
    H2Q3K2BodySpec Q ps c A P) :
    Prop := True

/-! ## Composition -/

/-- The installed F2 library gives the leaf facts and the body. -/
theorem h2q3k2_installed {P : Program} {b : ℕ} (h : Installed P b (h2q3k2Lib b)) :
    H2Q3K2LeafOK (h2q3k2Addr b) P ∧
    P[(h2q3k2Addr b).top]? = some (h2q3k2Body (h2q3k2Addr b).pow (h2q3k2Addr b).entry) := by
  have g := fun i (hi : i < (h2q3k2Lib b).length) => h2Q3K_installed_get h i hi
  have hl : (h2q3k2Lib b).length = 24 := by simp [h2q3k2Lib, h2q3k2Leaves]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
  first
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 0 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 1 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 2 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 3 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 4 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 5 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 6 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 7 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 8 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 9 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 10 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 11 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 12 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 13 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 14 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 15 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 16 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 17 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 18 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 19 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 20 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 21 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 22 (by omega)
  | simpa [h2q3k2Lib, h2q3k2Leaves, h2q3k2Addr] using g 23 (by omega)

/-- `StrictMono e` from the tabs record. -/
theorem h2q3k2_mono {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3KObj x hp} (h : o.Rec Q ps lim hn source plan b hb mem live) :
    letI := o.D.ord; StrictMono o.e := by
  obtain ⟨-, -, -, -, hW, -, -⟩ := h
  obtain ⟨-, -, -, -, -, hNat, -⟩ := hW
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, -, -, -, hmono, -⟩ := hNat
  exact hmono



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F3 `szeta`: sub-skeleton (formats and specifications)

F3 is `oracleLightLCMCappedSeedZeta_meets` with `_initialized`, **re-proved with index
parameters**. Only three legacy bodies call fixed indices. They are copied here with parameters,
and `h2q3k3_bodies_legacy` checks that each copy is the legacy body at the legacy indices:

| legacy body (indices) | copy |
|---|---|
| `oracleLightLCMWeightSweepBody` (54) | `h2q3k3SweepBody pSetup` |
| `oracleLightLCMSeedEntryBody` (56, 58) | `h2q3k3EntryBody pSweep pSeed` |
| `oracleLightLCMSeedZetaBody` (59, 61) | `h2q3k3TopBody pEntry pSched` |

The other ten bodies already take their callees as parameters.

Library layout at base `b`: leaves `b..b+9`, then `sweep`, `entry`, `top`.

Each copy proof keeps the legacy proof and replaces its `rfl` index facts
(`P[56]? = some …`) by the hypotheses of `H2Q3K3LeafOK` and the specs below.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Addresses, bodies, leaves -/

/-- The procedure addresses of the F3 library. -/
structure H2Q3K3Addr where
  top : ℕ
  entry : ℕ
  sweep : ℕ
  sched : ℕ
  pass : ℕ
  seedSweep : ℕ
  wread : ℕ
  wsetup : ℕ
  weights : ℕ
  lcm : ℕ
  gcd : ℕ
  emod : ℕ
  quot : ℕ

/-- `oracleLightLCMWeightSweepBody` with the weight setup at `pSetup` (legacy `54`). -/
def h2q3k3SweepBody (pSetup : ℕ) : Stmt :=
  .set 7 (v 0 +' k 1) ;;
  .for 5 (v 7)
    (.call pSetup [v 5,v 0,v 3,v 1,v 2,v 4 +' v 5 *' (v 0 +' k 1)] 6) ;;
  .set 0 (k 0)

/-- `oracleLightLCMSeedEntryBody` with the sweep at `pSweep` (56) and the seed sweep at `pSeed`
(58). -/
def h2q3k3EntryBody (pSweep pSeed : ℕ) : Stmt :=
  .call pSweep [v 0,v 1,v 2,v 3,v 4] 11 ;;
  .call pSeed [v 5,v 6,v 7,v 8,v 4 +' v 9 *' (v 0 +' k 1),v 10] 0

/-- `oracleLightLCMSeedZetaBody` with the seed entry at `pEntry` (59) and the zeta schedule at
`pSched` (61). -/
def h2q3k3TopBody (pEntry pSched : ℕ) : Stmt :=
  .call pEntry [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9,v 10] 13 ;;
  .call pSched [v 5,v 11,v 12,v 10] 0


/-- The ten parametric leaf bodies (at `b+0 … b+9`: `pass, sched, wread, seedSweep, wsetup,
weights, lcm, gcd, emod, quot`). -/
def h2q3k3Leaves (A : H2Q3K3Addr) : Program :=
  [selectorHighZetaPassBody, selectorHighZetaScheduleBody A.pass,
    selectorHighRedistributionWeightReadBody, selectorHighRedistributionSeedSweepBody A.wread,
    walshRedistributionWeightSetupBody A.lcm A.weights, walshRedistributionWeightsBody A.quot,
    walshLCMBody A.gcd A.quot, walshGcdBody A.emod, emodBody, exactQuotientBody]

/-- The leaf code facts (the `rfl` facts of the legacy proofs). -/
def H2Q3K3LeafOK (A : H2Q3K3Addr) (P : Program) : Prop :=
  P[A.pass]? = some selectorHighZetaPassBody ∧
  P[A.sched]? = some (selectorHighZetaScheduleBody A.pass) ∧
  P[A.wread]? = some selectorHighRedistributionWeightReadBody ∧
  P[A.seedSweep]? = some (selectorHighRedistributionSeedSweepBody A.wread) ∧
  P[A.wsetup]? = some (walshRedistributionWeightSetupBody A.lcm A.weights) ∧
  P[A.weights]? = some (walshRedistributionWeightsBody A.quot) ∧
  P[A.lcm]? = some (walshLCMBody A.gcd A.quot) ∧
  P[A.gcd]? = some (walshGcdBody A.emod) ∧
  P[A.emod]? = some emodBody ∧ P[A.quot]? = some exactQuotientBody

/-! ## Specifications -/

/-- (K3a) The weight sweep at `A.sweep`: `oracleLightLCMWeightSweep_meets` and
`oracleLightLCMWeightSweep_initialized` for an arbitrary program. -/
def H2Q3K3SweepSpec (A : H2Q3K3Addr) (P : Program) : Prop :=
  P[A.sweep]? = some (h2q3k3SweepBody A.wsetup) ∧
  (∀ (lim : Limits) (d n H powers scratch dst : ℕ) (μ : ℕ → ℤ),
    0 < n → H ≤ 6*(Nat.log 2 n+1) → d+3 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch → dst+(H+1)^2 ≤ scratch →
    Apart dst ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    Meets lim P A.sweep d [H,powers,walshRedistributionWeightBits H,scratch,dst] μ
      (oracleLightLCMWeightSweepTime H) (fun ret out =>
        ret = 0 ∧
        (∀ a ≤ H, ∀ j < H-a+1,
          out (dst+a*(H+1)+a+j) = ((Nat.lcmUpto H / (a+j).choose a : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        KeptBut μ out scratch dst ((H+1)^2))) ∧
  (∀ (lim : Limits) (d t H powers scratch dst : ℕ) (μ : ℕ → ℤ) (out : State) (ready : Set ℤ),
    Exec lim P d (h2q3k3SweepBody A.wsetup)
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,dst],μ⟩ out t →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    ∃ final, OracleNativeInitializedExec lim P d (h2q3k3SweepBody A.wsetup)
        ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,dst],μ⟩ out t ready final ∧
      (∀ a ≤ H, oracleLightDenseSpan final (dst+a*(H+1)+a : ℕ) (H-a+1 : ℕ)) ∧
      oracleLightDenseSpan final powers (walshRedistributionWeightBits H))

/-- (K3b) The seed entry at `A.entry`: `oracleLightLCMSeedEntry_meets` and
`oracleLightLCMSeedEntry_initialized` for an arbitrary program. -/
def H2Q3K3EntrySpec (A : H2Q3K3Addr) (P : Program) : Prop :=
  P[A.entry]? = some (h2q3k3EntryBody A.sweep A.seedSweep) ∧
  (∀ (lim : Limits) (d n H powers scratch weightBase count orders values t a dst : ℕ)
    (μ : ℕ → ℤ) (order : ℕ → ℕ) (observe : ℕ → ℤ),
    0 < n → H ≤ 6*(Nat.log 2 n+1) → d+4 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch → weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ t → a ≤ H → (t : ℤ) ≤ lim.word →
    orders+count ≤ scratch → values+count ≤ scratch → dst+count ≤ lim.space →
    Apart orders count weightBase ((H+1)^2) → Apart values count weightBase ((H+1)^2) →
    Apart dst count orders count → Apart dst count values count →
    Apart dst count weightBase ((H+1)^2) →
    Apart dst count powers (walshRedistributionWeightBits H) →
    (∀ i < count, order i ≤ H ∧ μ (orders+i) = (order i : ℤ) ∧
      μ (values+i) = observe i ∧ |observe i| ≤ lim.word ∧
      (Nat.lcmUpto H : ℤ)*|observe i| ≤ lim.word) →
    Meets lim P A.entry d
      [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,t,a,dst] μ
      (oracleLightLCMSeedEntryTime H count) (fun ret out =>
        ret = 0 ∧
        (∀ i < count, out (dst+i) = (if t ≤ order i then
          ((Nat.lcmUpto H / (order i).choose a : ℕ) : ℤ)*observe i else 0)) ∧
        (∀ b ≤ H, ∀ j < H-b+1,
          out (weightBase+b*(H+1)+b+j) = ((Nat.lcmUpto H / (b+j).choose b : ℕ) : ℤ)) ∧
        Seg out powers (powList 2 (walshRedistributionWeightBits H)) ∧
        ∀ i < scratch, Outside dst count i → Outside weightBase ((H+1)^2) i → out i = μ i)) ∧
  (∀ (lim : Limits) (d time n H powers scratch weightBase count orders values cutoff a dst : ℕ)
    (μ : ℕ → ℤ) (out : State) (ready : Set ℤ),
    Exec lim P d (h2q3k3EntryBody A.sweep A.seedSweep)
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
        cutoff,a,dst],μ⟩ out time →
    0 < n → H ≤ 6*(Nat.log 2 n+1) → d+4 < lim.depth →
    scratch+(Nat.log 2 (2^(10*H)+1)+2) ≤ lim.space →
    powers+walshRedistributionWeightBits H ≤ scratch → weightBase+(H+1)^2 ≤ scratch →
    Apart weightBase ((H+1)^2) powers (walshRedistributionWeightBits H) →
    (lim.space : ℤ) ≤ lim.word → (2*n : ℤ)^132 ≤ lim.word →
    Seg μ powers (powList 2 (walshRedistributionWeightBits H)) →
    a ≤ cutoff → a ≤ H → orders+count ≤ scratch →
    Apart orders count weightBase ((H+1)^2) → Apart dst count orders count →
    oracleLightDenseSpan ready powers (walshRedistributionWeightBits H) →
    oracleLightDenseSpan ready orders count → oracleLightDenseSpan ready values count →
    (∀ i < count, μ (orders+i) ≤ H) →
    ∃ final, OracleNativeInitializedExec lim P d (h2q3k3EntryBody A.sweep A.seedSweep)
      ⟨frame [H,powers,walshRedistributionWeightBits H,scratch,weightBase,count,orders,values,
        cutoff,a,dst],μ⟩ out time ready final ∧ oracleLightDenseSpan final dst count)

/-- (K3c) -/
def H2Q3K3TopSpec (c : ℕ) (A : H2Q3K3Addr) (P : Program) : Prop :=
  P[A.top]? = some (h2q3k3TopBody A.entry A.sched) ∧
  ∀ A' : H2Q3KAddr, A'.szeta = A.top → H2Q3KSzetaSpec c A' P

/-- The sub-addresses of the F3 library at base `b`. -/
def h2q3k3Addr (b : ℕ) : H2Q3K3Addr where
  pass := b
  sched := b+1
  wread := b+2
  seedSweep := b+3
  wsetup := b+4
  weights := b+5
  lcm := b+6
  gcd := b+7
  emod := b+8
  quot := b+9
  sweep := b+10
  entry := b+11
  top := b+12

/-- The F3 library at base `b` (13 procedures, the entry `top` at `b+12`). -/
def h2q3k3Lib (b : ℕ) : Program :=
  h2q3k3Leaves (h2q3k3Addr b) ++
    [h2q3k3SweepBody (h2q3k3Addr b).wsetup,
      h2q3k3EntryBody (h2q3k3Addr b).sweep (h2q3k3Addr b).seedSweep,
      h2q3k3TopBody (h2q3k3Addr b).entry (h2q3k3Addr b).sched]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
`h2Q3K_k3_szeta_of_parts : type_of% @h2Q3K_k3_szeta` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (K3a, M) The weight sweep copy. -/
def h2Q3K3_sweep.stmt (A : H2Q3K3Addr) (P : Program)
    (hb : P[A.sweep]? = some (h2q3k3SweepBody A.wsetup)) (hL : H2Q3K3LeafOK A P) (_ :
    H2Q3K3SweepSpec A P) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K3b, M) The seed entry copy. -/
def h2Q3K3_entry.stmt (A : H2Q3K3Addr) (P : Program)
    (hb : P[A.entry]? = some (h2q3k3EntryBody A.sweep A.seedSweep)) (hL : H2Q3K3LeafOK A P)
    (hS : H2Q3K3SweepSpec A P) (_ : H2Q3K3EntrySpec A P) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K3c, M) The top body: the capped seed entry, then the capped zeta schedule; meets and
initialized together give `H2Q3KSzetaSpec`. -/
def h2Q3K3_top.stmt (_ : ∃ c : ℕ, ∀ (A : H2Q3K3Addr) (P : Program),
    P[A.top]? = some (h2q3k3TopBody A.entry A.sched) → H2Q3K3LeafOK A P →
    H2Q3K3EntrySpec A P → H2Q3K3TopSpec c A P) :
    Prop := True

/-! ## Composition -/

/-- The installed F3 library gives the leaf facts and the three body facts. -/
theorem h2q3k3_installed {P : Program} {b : ℕ} (h : Installed P b (h2q3k3Lib b)) :
    H2Q3K3LeafOK (h2q3k3Addr b) P ∧
    P[(h2q3k3Addr b).sweep]? = some (h2q3k3SweepBody (h2q3k3Addr b).wsetup) ∧
    P[(h2q3k3Addr b).entry]? =
      some (h2q3k3EntryBody (h2q3k3Addr b).sweep (h2q3k3Addr b).seedSweep) ∧
    P[(h2q3k3Addr b).top]? = some (h2q3k3TopBody (h2q3k3Addr b).entry (h2q3k3Addr b).sched) := by
  have g := fun i (hi : i < (h2q3k3Lib b).length) => h2Q3K_installed_get h i hi
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 0 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 1 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 2 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 3 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 4 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 5 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 6 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 7 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 8 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 9 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 10 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 11 (by simp [h2q3k3Lib, h2q3k3Leaves])
  · simpa [h2q3k3Lib, h2q3k3Leaves, h2q3k3Addr] using g 12 (by simp [h2q3k3Lib, h2q3k3Leaves])



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the powers tables as `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `powTable` as an initialized procedure: the table, the frame, the live set. -/
theorem h2q3k2l_pow_imeets {lim : Limits} {P : Program} {p d dst L b : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((b ^ j : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (b : ℤ)] μ r (powTableTime L)
      (fun _ μ' r' => (Seg μ' dst (powList b L) ∧ SameOutside μ μ' dst L) ∧
        (r ⊆ r' ∧ oracleLightDenseSpan r' dst L)) := by
  refine IMeets.of_meets (powTable_meets hp hw hdst hpow) ?_
  intro body out t hb hE
  rw [hp, Option.some.injEq] at hb
  subst hb
  obtain ⟨r', hI, hspan⟩ := oracleLightPowTable_initialized (r := r) hE
  refine ⟨r', hI, hI.keeps, ?_⟩
  intro i hi hil
  have := hspan i hi (by simpa [frame] using hil)
  simpa [frame] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the generator at the body's layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_emod {lim : Limits} {S w Mo : ℕ} (hSp : (lim.space : ℤ) ≤ lim.word)
    (h256 : (256 : ℤ) ≤ lim.word) (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word)
    (hTop : w+11*S+15 ≤ lim.space) (h1 : 1 ≤ Mo) (h4 : Mo ≤ 4^(S+1)) :
    Emod.Pre lim Mo (4^S) (w+9*S+12) := by
  refine ⟨h1, hSp, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · norm_num at h4 ⊢
      omega
    · have e : 4^(S+1) = 4*4^S := by ring
      have h5 : 2^(2*S+6) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 2^(2*S+6) = 64*4^S := by rw [pow_add, pow_mul]; norm_num; ring
      have h6 : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
      have : 4*4^S+4*Mo+16 ≤ 2^(7*S+5) := by omega
      exact le_trans (by exact_mod_cast this) hW
  · have hlog : Nat.log 2 (4^S+1) ≤ 2*S+1 := by
      have : 4^S+1 < 2^(2*S+2) := by
        have e : 2^(2*S+2) = 4*4^S := by rw [pow_add, pow_mul]; ring
        have h6 : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
        omega
      have := Nat.log_lt_of_lt_pow (by omega) this
      omega
    omega

open Classical in
theorem h2q3k2l_core {lim : Limits} {P : Program} {d S lk dst zc w offT : ℕ} {μ : ℕ → ℤ}
    {ready : Set ℤ} {G : Type} (sites : G → Finset (Fin S)) (cap : G → ℕ)
    [DecidablePred (fun mask : Finset (Fin S) =>
      ∀ group, ((sites group).filter (· ∈ mask)).card ≤ cap group)]
    [DecidablePred (AlignedBaseWithinCaps sites cap)]
    (A : H2Q3K2Addr) (hL : H2Q3K2LeafOK A P)
    (hDepth : d+7 < lim.depth) (hSp : (lim.space : ℤ) ≤ lim.word) (h256 : (256 : ℤ) ≤ lim.word)
    (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word) (hTop : w+11*S+15 ≤ lim.space)
    (hZc : zc < lim.space)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin S)+1),
      μ (offT+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hP2 : Seg μ w (powList 2 S)) (hP4 : Seg μ (w+S) (powList 4 S))
    (hPw : Seg μ (w+2*S) (powList 2 (2*S+2)))
    (hR0 : oracleLightDenseSpan ready offT (2^S+1)) (hR2 : oracleLightDenseSpan ready w S)
    (hR4 : oracleLightDenseSpan ready (w+S) S) (hRw : oracleLightDenseSpan ready (w+2*S) (2*S+2)) :
    let count := ∑ code, alignedMaskBlockSize sites cap code
    let ranking := alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl
    let bases := fun i : Fin count => (ranking.symm i).val
    let fallback : {base // AlignedBaseWithinCaps sites cap base} :=
      ⟨fun _ => some (false,false),by intro g; simp⟩
    let lookup := fun w => if h : AlignedBaseWithinCaps sites cap w then ranking ⟨w,h⟩ else ranking fallback
    let schedule := (Finset.univ.sort : List (Fin S)).reverse
    lk+5*count*S ≤ w → offT+(2^S+1) ≤ lk → dst+count*(S+1) ≤ w →
    ∃ mid time final,
      time ≤ selectorHighZetaLinkScheduleTime S count (S+2) (4^S) (2*S+2) ∧
      OracleNativeInitializedExec lim P d (selectorHighZetaLinkScheduleBody A.sweep)
        ⟨frame (selectorHighZetaLinkScheduleArgs S count (S+2) (2^S) offT (w+2*S) (w+9*S+11) w
          (w+S) (w+9*S+12) (2*S+2) (w+4*S+2) (w+5*S+2) (w+6*S+2) (w+7*S+2) (w+8*S+2) (w+9*S+3)
          dst zc lk),μ⟩ mid time ready final ∧
      oracleLightDenseSpan final lk (5*count*S) ∧
      (∀ k (hk : k < schedule.length) (i : Fin count) (j : Fin 5),
        mid.mem (lk+5*count*k+(5*i.val+j.val)) =
          (highZetaRankAddress bases lookup schedule[k] (dst+count*k) zc i j : ℤ)) ∧
      ∀ x, x < w → Outside lk (5*count*S) x → mid.mem x = μ x := by
  intro count ranking bases fallback lookup schedule hlk hoff hdst
  obtain ⟨hpow, he, hSweep, hRow, hl, hLookup, hs, hd, hDecode, hDigit, hDiv, hm, hq, hMerge,
    hLinkRow, hChildren, hChild, hKey, hCompact, hPair, hPack, hLinks, hRankLookup⟩ := hL
  have h4S : (4 : ℕ)^S = 2^(2*S) := by rw [pow_mul]; norm_num
  have hS2 : 2^S ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS4 : 2^(2*S) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hS6 : 2^(2*S+4) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hSS : S < 2^S := Nat.lt_two_pow_self
  have hWz : ∀ n : ℕ, n ≤ 2^(7*S+5) → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hKeyB : ∀ i : Fin count,
      let key := alignedCappedBaseOffsetKey sites cap (ranking.symm i)
      key.1.val ≤ 4^S ∧ key.2.val ≤ 4^S ∧ key.1.val < 2^(2*S+2) ∧ key.2.val < 2^(2*S+2) := by
    intro i
    obtain ⟨h1, h2, h3, h4⟩ := selectorHighDictionarySchedule_keyBounds sites cap (ranking.symm i)
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2*S+1 ≤ 2*S+2)
    exact ⟨h1, h2, h3.trans_le hp, h4.trans_le hp⟩
  have hc5 : count ≤ 5^S := by
    have h1 := Fintype.card_congr ranking
    rw [Fintype.card_fin] at h1
    have h2 : Fintype.card {base // AlignedBaseWithinCaps sites cap base} ≤
        Fintype.card (Fin S → Option (Bool × Bool)) := Fintype.card_subtype_le _
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_option, Fintype.card_prod,
      Fintype.card_bool] at h2
    norm_num at h2
    show count ≤ _
    omega
  have hc5' : 5*count ≤ 2^(7*S+5) := by
    have : 5*5^S ≤ 2^(7*S+5) := by
      calc 5*5^S ≤ 8*8^S := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by norm_num) _)
        _ = 2^(3*S+3) := by rw [pow_add, pow_mul]; norm_num; ring
        _ ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlk' : lk + 5 * (∑ code, alignedMaskBlockSize sites cap code) * S ≤ w := hlk
  have hdst' : dst + (∑ code, alignedMaskBlockSize sites cap code) * S +
      (∑ code, alignedMaskBlockSize sites cap code) ≤ w := by
    have e : count * (S+1) = count * S + count := by ring
    show dst + count * S + count ≤ w
    omega
  have key := oracleLightHighCappedZetaLinkSchedule_produces (lim := lim) (P := P) (d := d)
    (n := S) (levels := S+2) (offsets := offT) (powers := w+2*S) (slot := w+9*S+11) (p2 := w)
    (p4 := w+S) (fr := w+9*S+12) (bits := 2*S+2) (maskTape := w+4*S+2) (labelTape := w+5*S+2)
    (decoded := w+6*S+2) (mask := w+7*S+2) (digits := w+8*S+2) (keys := w+9*S+3)
    (arena := dst) (zeroCell := zc) (links := lk) (V := 4^S) (μ := μ) (ready := ready)
    sites cap he hSweep hRow hl hLookup hs hd hDecode hDigit hDiv hm hq hMerge hLinkRow hChildren
    hChild hKey hCompact hPair hPack hLinks hRankLookup (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hOffsets
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hKeyB ?_ ?_ ?_ ?_ ?_ 
  all_goals first | omega | (simp only [Apart, Outside, Fintype.card_fin]; omega) | skip
  · obtain ⟨mid, time, final, hT, hE, hSpan, hLinksV, hKeep⟩ := key
    have hlen : ((Finset.univ.sort (· ≤ ·) : List (Fin S)).reverse).length = S := by
      simp [Fin.sort_univ]
    refine ⟨mid, time, final, hT, ?_, ?_, hLinksV, ?_⟩
    · simpa only [Fintype.card_fin] using hE
    · have h := hSpan
      simp only [hlen, Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    · intro x hx hout
      refine hKeep x (by simpa [hlen] using hout) ?_
      simp only [Outside]
      omega
  · simp only [Fintype.card_fin]
    have : 2^(S+2) = 4*2^S := by ring
    have := Nat.one_le_two_pow (n := S)
    omega
  · simp only [Fintype.card_fin]
    have h3 : 2^(S+3) ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2^(S+3) = 8*2^S := by ring
    have e2 : 2^(S+2) = 4*2^S := by ring
    have := Nat.one_le_two_pow (n := S)
    exact le_trans (by exact_mod_cast (show 2^S+1+2^(S+2) ≤ 2^(7*S+5) by omega)) hW
  · intro i hi
    have := hPw i (by simp; omega)
    simpa using this
  · intro i hi
    exact h2q3k2l_emod hSp h256 hW hTop (Nat.one_le_two_pow) (by
      calc 2^i ≤ 4^S := by rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i hi
    exact h2q3k2l_emod hSp h256 hW hTop (Nat.one_le_pow _ _ (by norm_num)) (by
      calc 4^i ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h2q3k2l_emod hSp h256 hW hTop (by norm_num) (by
      calc 2 ≤ 4^1 := by norm_num
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact h2q3k2l_emod hSp h256 hW hTop (by norm_num) (by
      calc 4 ≤ 4^1 := by norm_num
        _ ≤ 4^(S+1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro i hi
    have : 2^i*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · intro i hi
    have : 4^i*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · have : 4*2^(2*S+2) ≤ 2^(7*S+5) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans (by exact_mod_cast this) hW
  · intro i hi
    have := hP2 i (by simpa using hi)
    simpa using this
  · intro i hi
    have := hP4 i (by simpa using hi)
    simpa using this
  · intro i hi hl
    simpa only [Fintype.card_fin] using hR0 i hi (by simpa using hl)
  · intro i hi hl
    simpa [add_assoc] using hRw i hi (by push_cast at hl ⊢; omega)
  · simpa using hRw
  · simpa using hR4

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the 21 register sets of the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The locals after the sets of `h2q3k2Body` (local 10 is still zero). -/
def h2q3k2Loc (r0 lk dst zc w S cnt offT : ℕ) : List ℤ :=
  [(r0 : ℤ), (lk : ℤ), (dst : ℤ), (zc : ℤ), (w : ℤ), (S : ℤ), (cnt : ℤ), (offT : ℤ),
    ((S+2 : ℕ) : ℤ), ((2*S+2 : ℕ) : ℤ), 0, (w : ℤ), ((w+S : ℕ) : ℤ), ((w+2*S : ℕ) : ℤ),
    ((w+4*S+2 : ℕ) : ℤ), ((w+5*S+2 : ℕ) : ℤ), ((w+6*S+2 : ℕ) : ℤ), ((w+7*S+2 : ℕ) : ℤ),
    ((w+8*S+2 : ℕ) : ℤ), ((w+9*S+3 : ℕ) : ℤ), ((w+9*S+11 : ℕ) : ℤ), ((w+9*S+12 : ℕ) : ℤ)]

theorem h2q3k2l_setup {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r0 lk dst zc w rw dsc S cnt offT T : ℕ} {Q : State → Set ℤ → Prop} {t : Stmt}
    (h100 : (100 : ℤ) ≤ lim.word) (hSp : (lim.space : ℤ) ≤ lim.word)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+2) = dsc) (m3 : μ dsc = S) (m4 : μ (r0+6) = cnt)
    (m5 : μ (r0+4) = offT)
    (l1 : ((r0+1 : ℕ) : ℤ) ∈ r) (l2 : ((rw+2 : ℕ) : ℤ) ∈ r) (l3 : (dsc : ℤ) ∈ r)
    (l4 : ((r0+6 : ℕ) : ℤ) ∈ r) (l5 : ((r0+4 : ℕ) : ℤ) ∈ r)
    (a1 : r0+6 < lim.space) (a2 : rw+2 < lim.space) (a3 : dsc < lim.space)
    (hF : w+9*S+12 ≤ lim.space) (hT : 400 ≤ T)
    (h : IEnds lim P d t ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT), μ⟩ r (T-400) Q) :
    IEnds lim P d
      (.set 5 (M (v 0 +' k 1)) ;; .set 5 (M (v 5 +' k 2)) ;; .set 5 (M (v 5 +' k 0)) ;;
       .set 6 (M (v 0 +' k 6)) ;; .set 7 (M (v 0 +' k 4)) ;;
       .set 8 (v 5 +' k 2) ;; .set 9 ((v 5 *' k 2) +' k 2) ;;
       .set 11 (v 4) ;; .set 12 (v 4 +' v 5) ;; .set 13 (v 12 +' v 5) ;; .set 14 (v 13 +' v 9) ;;
       .set 15 (v 14 +' v 5) ;; .set 16 (v 15 +' v 5) ;; .set 17 (v 16 +' v 5) ;;
       .set 18 (v 17 +' v 5) ;; .set 19 ((v 18 +' v 5) +' k 1) ;; .set 20 (v 19 +' k 8) ;;
       .set 21 (v 20 +' k 1) ;; t)
      ⟨frame [(r0 : ℤ), (lk : ℤ), (dst : ℤ), (zc : ℤ), (w : ℤ)], μ⟩ r T Q := by
  have hs0 : (0 : ℤ) ≤ lim.space := by positivity
  have hW : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hSp
  have hF' := hW _ hF
  push_cast at hF'
  refine IEnds.setToThen (rw : ℤ) (lp_load_gives (addr := r0+1) (by lq_side []) (by omega)
    (by simpa using m1)) (lp_load_reads (reads_reg rfl) (by lq_side []) l1)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (dsc : ℤ) (lp_load_gives (addr := rw+2) (by lq_side []) (by omega)
    (by simpa using m2)) (lp_load_reads (reads_reg rfl) (by lq_side []) l2)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (S : ℤ) (lp_load_gives (addr := dsc) (by lq_side []) (by omega)
    m3) (lp_load_reads (reads_reg rfl) (by lq_side []) l3)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (cnt : ℤ) (lp_load_gives (addr := r0+6) (by lq_side []) (by omega)
    (by simpa using m4)) (lp_load_reads (reads_reg rfl) (by lq_side []) l4)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (offT : ℤ) (lp_load_gives (addr := r0+4) (by lq_side []) (by omega)
    (by simpa using m5)) (lp_load_reads (reads_reg rfl) (by lq_side []) l5)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((2*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (w:ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+S:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+2*S:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+4*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+5*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+6*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+7*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+8*S+2:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+3:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+11:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((w+9*S+12:ℕ):ℤ) (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  exact h.mono (by simp [Expr.cost]; omega) (fun _ _ hq => hq)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F2 `links`: the three powers tables of the body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k2l_pows {lim : Limits} {P : Program} {d S lk dst zc w offT r0 cnt T pPow : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {t1 : Stmt} {Q : State → Set ℤ → Prop}
    (hp : P[pPow]? = some powTableBody) (hd : d < lim.depth) (hSp : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2^(7*S+5) : ℕ) : ℤ) ≤ lim.word) (hTop : w+4*S+2 ≤ lim.space)
    (h100 : (100 : ℤ) ≤ lim.word) (hT : 3*(17*(2*S+2)+30) ≤ T)
    (h : ∀ (μ3 : ℕ → ℤ) (r3 : Set ℤ) (ret : ℤ), Seg μ3 w (powList 2 S) →
      Seg μ3 (w+S) (powList 4 S) → Seg μ3 (w+2*S) (powList 2 (2*S+2)) →
      (∀ x, Outside w (4*S+2) x → μ3 x = μ x) → r ⊆ r3 → oracleLightDenseSpan r3 w S →
      oracleLightDenseSpan r3 (w+S) S → oracleLightDenseSpan r3 (w+2*S) (2*S+2) →
      IEnds lim P d t1 ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT ++ [ret]), μ3⟩ r3
        (T-3*(17*(2*S+2)+30)) Q) :
    IEnds lim P d
      (.call pPow [v 11, v 5, k 2] 22 ;; .call pPow [v 12, v 5, k 4] 22 ;;
        .call pPow [v 13, v 9, k 2] 22 ;; t1)
      ⟨frame (h2q3k2Loc r0 lk dst zc w S cnt offT), μ⟩ r T Q := by
  have hWz : ∀ n : ℕ, n ≤ 2^(7*S+5) → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hSz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hSp
  have hSS : S < 2^S := Nat.lt_two_pow_self
  have hp2 : ∀ j ≤ 2*S+2, ((2^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    hWz _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp2' : ∀ j ≤ S, ((2^j : ℕ) : ℤ) ≤ lim.word := fun j hj => hp2 j (by omega)
  have hp4 : ∀ j ≤ S, ((4^j : ℕ) : ℤ) ≤ lim.word := fun j hj => hWz _ (by
    calc 4^j = 2^(2*j) := by rw [pow_mul]; norm_num
      _ ≤ 2^(7*S+5) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have e22 : ∀ ret : ℤ, setLocal (h2q3k2Loc r0 lk dst zc w S cnt offT) 22 ret =
      h2q3k2Loc r0 lk dst zc w S cnt offT ++ [ret] := fun _ => rfl
  have e22' : ∀ a b : ℤ, setLocal (h2q3k2Loc r0 lk dst zc w S cnt offT ++ [a]) 22 b =
      h2q3k2Loc r0 lk dst zc w S cnt offT ++ [b] := fun _ _ => rfl
  have hc : ∀ n, n ≤ T → n ≤ T := fun _ h => h
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 2) (dst := w) (L := S) hp hSp (by omega) hp2')
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μ1 r1 ⟨⟨hS1, hO1⟩, hr1, hs1⟩
  rw [e22]
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 4) (dst := w+S) (L := S) hp hSp (by omega) hp4)
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret2 μ2 r2 ⟨⟨hS2, hO2⟩, hr2, hs2⟩
  rw [e22']
  refine IEnds.callToThen (h2q3k2l_pow_imeets (b := 2) (dst := w+2*S) (L := 2*S+2) hp hSp (by omega) hp2)
    ⟨?_, ?_⟩ ?_ hd (by simp [Expr.cost, powTableTime]; omega) ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> lq_side [h2q3k2Loc]
  · lq_side [h2q3k2Loc]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret3 μ3 r3 ⟨⟨hS3, hO3⟩, hr3, hs3⟩
  rw [e22']
  have o1 : ∀ x, Outside w (4*S+2) x → μ3 x = μ x := fun x hx => by
    rw [hO3 x (by unfold Outside at hx ⊢; omega), hO2 x (by unfold Outside at hx ⊢; omega),
      hO1 x (by unfold Outside at hx ⊢; omega)]
  refine (h μ3 r3 ret3 ?_ ?_ ?_ o1 (hr1.trans (hr2.trans hr3)) ?_ ?_ hs3).mono (by simp [Expr.cost, powTableTime]; omega)
    (fun _ _ hq => hq)
  · intro i hi
    rw [length_powList] at hi
    rw [hO3 (w+i) (by unfold Outside; omega), hO2 (w+i) (by unfold Outside; omega)]
    exact hS1 i (by rw [length_powList]; exact hi)
  · intro i hi
    rw [length_powList] at hi
    rw [hO3 (w+S+i) (by unfold Outside; omega)]
    exact hS2 i (by rw [length_powList]; exact hi)
  · exact hS3
  · exact fun i hi hl => hr3 (hr2 (hs1 i hi hl))
  · exact fun i hi hl => hr3 (hs2 i hi hl)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill, F4 `store`: the part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k4_store_spec : ∀ (A : H2Q3KAddr) (P : Program) (base : ℕ),
    (∀ i : Fin 1, (fun (A : H2Q3KAddr) (_ : Fin 1) => A.store) A i = base + (![0] : Fin 1 → ℕ) i) →
    Installed P base [selectorHighZetaColumnStoreBody] → True →
    H2Q3KStoreSpec 35 A P := by
  intro A P base hown hinst _ lim d count src dst jobs col μ ready hS hcol hj hsrc hdst hap hw hlive
  have hA : A.store = base := by simpa using hown 0
  have hP : P[A.store]? = some selectorHighZetaColumnStoreBody := by
    rw [hA]; simpa using hinst 0 (by simp)
  have hSp := hS.1
  have hOne : 1 ≤ lim.word := by have := hS.2; omega
  have hOne' : (0 : ℤ) ≤ lim.word := by omega
  by_cases h0 : count = 0
  · subst h0
    refine IMeets.of_body hP ?_
    unfold selectorHighZetaColumnStoreBody
    refine IEnds.seq 6 (IEnds.for (lim := lim) (P := P) (d := d) (i := 4) (hi := v 0)
      (body := Stmt.store (v 2 +' (v 4 *' v 3)) (M (v 1 +' v 4)))
      (σ := ⟨frame [((0 : ℕ) : ℤ),(src : ℤ),((dst+col : ℕ) : ℤ),(jobs : ℤ)], μ⟩) (r := ready)
      (Q := fun σ' r' => σ'.mem = μ ∧ r' = ready ∧ σ'.loc 0 = 0)
      (fun j σ r => σ.mem = μ ∧ r = ready ∧ σ.loc 0 = 0) 0 0 ⟨rfl, rfl, by simp [frame]⟩
      (by intro j σ r hj; omega) (fun σ r _ h => h)
      (by
        rintro j σ r hj hc ⟨h1, h2, h3⟩
        have : j = 0 := by omega
        subst this
        refine ⟨trivial, ?_, trivial⟩
        simp [Expr.val, h3]) (by simpa using hOne') (by simp [Expr.cost])) ?_ (by omega)
    rintro σ r ⟨h1, h2, -⟩
    refine IEnds.set (by simpa using hOne') trivial (by simp) ?_
    subst h2
    refine ⟨le_rfl, by simp, ?_, fun z _ => ?_⟩
    · simp
    · simp [h1]
  have hM := selectorHighZetaColumnStore_meets (d := d) (col := col) hP hSp hOne hcol hj hsrc hdst
    (by have := Nat.le_mul_of_pos_left jobs (Nat.pos_of_ne_zero h0); omega) hap hw
  have h := IMeets.of_meets (r := ready) (Rl := fun _ r' => ready ⊆ r' ∧
      ∀ i : Fin count, ((dst+i.val*jobs+col : ℕ) : ℤ) ∈ r') hM (by
    intro body out t hb he
    rw [hP, Option.some.injEq] at hb
    subst hb
    obtain ⟨final, hI, hc⟩ := selectorHighZetaColumnStore_initialized he hlive
    exact ⟨final, hI, hI.keeps, hc⟩)
  refine h.mono ?_ ?_
  · unfold selectorHighZetaColumnStoreTime; omega
  · rintro _ μ' r' ⟨⟨_, h1, h2⟩, h3, h4⟩
    exact ⟨h3, h1, fun i hi => h4 ⟨i, hi⟩, h2⟩

def h2q3k4Part : H2Q3KPart 1 (fun A _ => A.store) (fun _ _ => True) (H2Q3KStoreSpec 35) where
  lib _ := [selectorHighZetaColumnStoreBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := h2q3k4_store_spec

/-- (F4, S) -/
theorem h2Q3K_k4_store_done : stub_pi% @h2Q3K_k4_store.stmt := ⟨35, ⟨h2q3k4Part⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section


end
end APSPResearch.Frontier


end
