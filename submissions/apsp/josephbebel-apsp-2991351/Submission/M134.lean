import Submission.M112
import Submission.M117
import Submission.M122
import Submission.M126
import Submission.M132
import Submission.M133
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M82
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): the setup (`n`, `L+3`, `5^n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_L_word (n L : ℕ) : L + 3 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : L + 8 < 2^(L+8) := Nat.lt_two_pow_self
  have h2 : 2^(L+8) ≤ (n+2)^(L+8) := Nat.pow_le_pow_left (by omega) _
  have h3 : 1 ≤ 2^(14*n+10) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

theorem h2q4_n_word (n L : ℕ) : n ≤ h2Q3SUnitWord n L := by
  have h1 : n < 5^(n+1) := lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 5)) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have := h2q4_pow_word n L
  omega

theorem h2q4_ctx_n {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {mem : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U A ρ mem r u top) :
    mem u = U.n ∧ (u : ℤ) ∈ r ∧ u < top := by
  obtain ⟨catJ, catL, hs, hin, -⟩ := h
  have hw : 0 < h2Q3SCtxW U.L := by unfold h2Q3SCtxW; omega
  refine ⟨?_, ?_, by have := hin.2.1; omega⟩
  · have := hs 0 (by simp [h2Q3SCtxWords]); simpa [h2Q3SCtxWords] using this
  · have := hin.2.2 0 le_rfl (by exact_mod_cast hw); simpa using this

theorem h2q4_ctx_L {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {mem : ℕ → ℤ}
    {r : Set ℤ} {u top : ℕ} (h : H2Q3SCtxAt U A ρ mem r u top) :
    mem (u+2) = U.L ∧ ((u+2 : ℕ) : ℤ) ∈ r ∧ u+2 < top := by
  obtain ⟨catJ, catL, hs, hin, -⟩ := h
  have hw : 2 < h2Q3SCtxW U.L := by unfold h2Q3SCtxW; omega
  refine ⟨?_, ?_, by have := hin.2.1; omega⟩
  · have := hs 2 (by simp [h2Q3SCtxWords]); simpa [h2Q3SCtxWords] using this
  · have := hin.2.2 2 (by omega) (by exact_mod_cast hw); simpa using this

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4Pow_iends {σ : State} {r : Set ℤ} {n : ℕ} (hS : Std lim)
    (hw : (((5^n : ℕ)) : ℤ) ≤ lim.word) (hn : (n : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = n) (l7 : σ.loc 7 = 1) :
    IEnds lim P d (Stmt.for 8 (v 4) (.set 7 (v 7 *' k 5))) σ r (12*n+6) fun σ' r' =>
      σ'.loc 7 = ((5^n : ℕ) : ℤ) ∧ (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 8) (hi := v 4)
    (fun j σ' r' => σ'.loc 4 = n ∧ σ'.loc 7 = ((5^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 7 → y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) n 4
    ⟨by simpa using l4, by simpa using l7, fun y h7 h8 => by simp [Function.update_of_ne h8], rfl, rfl⟩
    ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a4, a7, aF, am, rfl⟩
    have h5 : (5^(j+1) : ℕ) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : (((5^(j+1) : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 7 *' k 5).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a7]
      refine ⟨trivial, by omega, ?_⟩
      have : ((5^j : ℕ) : ℤ) * ((5 : ℕ) : ℤ) = ((5^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], ?_, ?_, ?_, ?_, rfl⟩
    · simp [a4]
    · simp [Expr.val, Op.eval, a7, pow_succ]
    · intro y h7 h8; simp [Function.update_apply, h7, h8, aF y h7 h8]
    · simpa using am
  · rintro σ' r' hc ⟨a4, a7, aF, am, rfl⟩
    exact ⟨a7, aF, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a4, a7, aF, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a4, reads_reg rfl⟩

theorem h2q4Setup_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (h0 : σ.loc 0 = E.u) (h1 : σ.loc 1 = E.wi) (h2 : σ.loc 2 = E.p.val) (h3 : σ.loc 3 = E.s)
    (hctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top) (hwit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi)
    (hout : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z) :
    IEnds lim P d h2q4Setup σ r (12*E.U.n+100) fun σ' r' => H2q4SEnv E σ' r' := by
  have hS := hF.ulim.1
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hword := hF.ulim.2.2
  have hn := h2q4_n_word E.U.n E.U.L
  have hL := h2q4_L_word E.U.n E.U.L
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwi := hF.wi
  have hsp := hF.sp
  have htop := hF.top
  obtain ⟨cn, cnr, cnt⟩ := h2q4_ctx_n hctx
  obtain ⟨cL, cLr, cLt⟩ := h2q4_ctx_L hctx
  unfold h2q4Setup
  refine IEnds.setAtThen' (E.U.n : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, h0, Limits.Addr]
    refine ⟨trivial, by omega, by omega⟩
  · simp [Expr.val, h0, cn]
  · simp only [OracleNativeExpressionReads, Expr.val, h0]
    exact ⟨trivial, by simpa using cnr⟩
  refine IEnds.setAtThen' ((E.U.L + 3 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · have e : ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.u+2 := by omega
    have hm : σ.mem ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.U.L := by rw [e]; exact cL
    simp only [Expr.Safe, Expr.val, Op.eval, h0, Function.update_of_ne (show 0 ≠ 4 by omega),
      Limits.Addr]
    refine ⟨⟨⟨trivial, by omega, by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩,
      by omega, ?_⟩
    simp only [Nat.cast_ofNat] at hm ⊢
    rw [hm, abs_le]; constructor <;> omega
  · have e : ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.u+2 := by omega
    have hm : σ.mem ((E.u : ℤ) + ((2:ℕ):ℤ)).toNat = E.U.L := by rw [e]; exact cL
    simp only [Expr.val, Op.eval, h0, Function.update_of_ne (show 0 ≠ 4 by omega)]
    simp only [Nat.cast_ofNat] at hm ⊢
    rw [hm]; push_cast; ring
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, h0,
      Function.update_of_ne (show 0 ≠ 4 by omega)]
    refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, trivial⟩
    simpa using cLr
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  refine IEnds.seq (12*E.U.n+6) (h2q4Pow_iends (σ := ⟨Function.update (Function.update
    (Function.update σ.loc 4 E.U.n) 5 ((E.U.L+3 : ℕ) : ℤ)) 7 1, σ.mem⟩) (r := r) (n := E.U.n) hS
    (le_trans (by exact_mod_cast h5) (le_trans hpw hword)) (le_trans (by exact_mod_cast hn) hword)
    (by simp) (by simp)) ?_ (by simp [Expr.cost])
  rintro σ1 r1 ⟨b7, bF, bm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
  have hm' : σ1.mem = σ.mem := bm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bF 0 (by omega) (by omega), h0]
  · simp [bF 1 (by omega) (by omega), h1]
  · simp [bF 2 (by omega) (by omega), h2]
  · simp [bF 3 (by omega) (by omega), h3]
  · simp [bF 4 (by omega) (by omega)]
  · simp [bF 5 (by omega) (by omega)]
  · simp [Expr.val, b7]
  · simpa [hm'] using hctx
  · simpa [hm'] using hwit
  · intro z hz; simpa [hm'] using hout z hz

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
# H2 / Q3, owners select S4 `utest`: the spec hypotheses give the machine hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The hypotheses of the `utest` spec. -/
structure NskSpec (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ)
    (S : Ac.Sample) (p : Ac.Pre) (q ω : Word U.n) (κ : UnitAct.RawKey U) (μ : ℕ → ℤ) (r : Set ℤ)
    (u qa sl kp top ws : ℕ) : Prop where
  ulim : H2Q3SUnitLim U lim d 2
  ctx : H2Q3SCtxAt U Ac ρ μ r u top
  bnd : H2Q3SBnd U Ac ρ
  qd : H2Q3NQAt U q μ r qa top
  smpSeg : Seg μ sl ((S p).map h2Q3SC)
  smpIn : H2Q3SIn r 0 top sl (S p).length
  kSeg : Seg μ kp (h2Q3RawKeyWords U κ)
  kIn : H2Q3SIn r 0 top kp 2
  hp : Ac.prefixIdx q = some p
  hf : Ac.KeyFits ρ p ω κ
  top_ws : top ≤ ws
  ws_sp : ws + h2Q3NUtestWs U.n ≤ lim.space

/-- The parameters of `main`. -/
def nskPOf {U : UnitSpec} {Ac : UnitAct U} (S : Ac.Sample) (p : Ac.Pre) (ω : Word U.n)
    (u qa sl kp ws : ℕ) : NskP :=
  ⟨u, qa, sl, (S p).length, h2Q3WordCode ω, kp, ws, U.n, U.h, U.L+1, Ac.j⟩

theorem nsk_pow_word (n L j : ℕ) (hj : j ≤ L) : (n+1)^j ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h1 : (n+1)^j ≤ (n+2)^(L+8) :=
    (Nat.pow_le_pow_left (by omega) j).trans (Nat.pow_le_pow_right (by omega) (by omega))
  exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S4 `utest`: the machine hypotheses from the spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nskMC_of_spec (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    NskMC lim lim.word.toNat (nskPOf S p ω u qa sl kp ws) μ r := by
  obtain ⟨catJ, c0, c1, c2, c3, -, clive, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  obtain ⟨hS, hdep, hword⟩ := hs.ulim
  have hw := hS.const_le
  have hsw := hS.space_le
  have hlf := h2q3s_limFacts hword
  have hpw := h2q4_pow_word U.n U.L
  have hLw := h2q4_L_word U.n U.L
  have hn5 : U.n+1 ≤ 5^(U.n+1) := (Nat.lt_pow_self (by norm_num)).le
  have hkw := nsk_pow_word U.n U.L Ac.j Ac.hj
  have hhj := Ac.hj
  have hW : (h2Q3SUnitWord U.n U.L : ℤ) ≤ lim.word := hword
  have hqIn := hs.qd.1
  have hqL := hs.qd.2.1
  have hsmp := hs.smpSeg
  have hkseg := hs.kSeg
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have wsp := hs.ws_sp
  have tw := hs.top_ws
  unfold h2Q3NUtestWs at wsp
  have sn : ∀ i, ((u+i : ℕ) : ℤ) ∈ r → True := fun _ _ => trivial
  have rhoE : ∀ dd (hd : dd < U.L+1), μ (u+11+dd) = ρ ⟨dd, hd⟩ := fun dd hd => by
    have := (crw dd hd).1; rwa [show u+dd+11 = u+11+dd by ring] at this
  have wE : ∀ dd (hd : dd < U.L+1), μ (u+11+(U.L+1)+dd) = Ac.w ⟨dd, hd⟩ := fun dd hd => by
    have := (crw dd hd).2; rwa [show u+(U.L+12)+dd = u+11+(U.L+1)+dd by ring] at this
  have qIn : ∀ i < 2*U.n, ((qa+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hqIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have sIn : ∀ i < (S p).length, ((sl+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hs.smpIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have kIn : ∀ i < 2, ((kp+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hs.kIn.2.2 (i : ℤ) (Int.natCast_nonneg i) (by exact_mod_cast hi)
    simpa using this
  have sget : ∀ i (hi : i < (S p).length), μ (sl+i) = h2Q3SC ((S p)[i]) := fun i hi => by
    rw [hsmp.get (by simpa using hi)]; simp
  have kget0 : μ kp = h2Q3SC κ.1 := by
    have := hkseg.get (i := 0) (by simp [h2Q3RawKeyWords]); simpa [h2Q3RawKeyWords, h2Q3SC] using this
  have kget1 : μ (kp+1) = ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ) := by
    have := hkseg.get (i := 1) (by simp [h2Q3RawKeyWords]); simpa [h2Q3RawKeyWords] using this
  dsimp only [nskPOf]
  refine ⟨hS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp [c0]
  · simp [c1]
  · rw [c2]; push_cast; ring
  · rw [c2]; positivity
  · simp [c3]
  · intro i hi; exact clive i (by omega)
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [rhoE i (by omega)]; positivity
    · have := clive (11+i) (by omega)
      simpa [add_assoc] using this
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [wE i (by omega)]; positivity
    · have := clive (11+(U.L+1)+i) (by omega)
      simpa [add_assoc] using this
  · intro dd hdd
    have := rhoE dd (by omega)
    simp only [nskRho]
    rw [this, Int.toNat_natCast]
    exact (hs.bnd ⟨dd, by omega⟩).1
  · refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [hqL ⟨i, hi⟩]; positivity
    · exact qIn i (by omega)
  · intro i hi
    have := qIn (U.n+i) (by omega)
    simpa [add_assoc] using this
  · refine ⟨fun i hi => ?_, fun i hi => sIn i hi⟩
    · rw [sget i hi]; positivity
  · intro t ht
    rw [sget t ht, h2Q3SC, Int.toNat_natCast]
    exact h2q3m3_code_lt _
  · refine ⟨fun i hi => ?_, fun i hi => kIn i hi⟩
    · interval_cases i
      · simp only [add_zero]; rw [kget0]; positivity
      · rw [kget1]; positivity
  · rw [kget0, h2Q3SC, Int.toNat_natCast]
    exact h2q3m3_code_lt _
  · omega
  · omega
  · have := hs.qd.1.2.1; omega
  · have := hs.smpIn.2.1; omega
  · have := hs.kIn.2.1; omega
  · omega
  · omega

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
# H2 / Q3, owners select S4 `utest`: the arrays of `main` read as the unit data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_kcode (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (μ kp).toNat = h2Q3WordCode κ.1 := by
  have h := hs.kSeg.get (i := 0) (by simp [h2Q3RawKeyWords])
  have : μ kp = h2Q3SC κ.1 := by simpa [h2Q3RawKeyWords, h2Q3SC] using h
  rw [this, h2Q3SC, Int.toNat_natCast]

theorem nsk_k2code (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (μ (kp+1)).toNat = ∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val := by
  have h := hs.kSeg.get (i := 1) (by simp [h2Q3RawKeyWords])
  have : μ (kp+1) = ((∑ d : Fin (U.L+1), (κ.2 d).val*(U.n+1)^d.val : ℕ) : ℤ) := by
    simpa [h2Q3RawKeyWords] using h
  rw [this, Int.toNat_natCast]

theorem nsk_qA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i = h2QLetter (q i) := by
  have h2 := hs.qd.1.2.1
  have h3 := hs.top_ws
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (qa+i) (by dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [this, hs.qd.2.1 i]; simp

theorem nsk_kA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i =
      h2QLetter (κ.1 i) := by
  have := (nskPOf S p ω u qa sl kp ws).mem3_kl μ i i.2
  unfold nskAt
  rw [this, Int.toNat_natCast]
  have h2 := nskCode_digit κ.1 i
  rw [← h2, ← nsk_kcode hs]
  rfl

theorem nsk_scA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n)
    (dd : Fin (U.L+1)) :
    i ∈ U.shell q dd ↔
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i = dd.val := by
  have h2 := hs.qd.1.2.1
  have h3 := hs.top_ws
  have hm := (nskPOf S p ω u qa sl kp ws).mem3_sc μ i i.2 (by dsimp only [nskPOf]; omega)
  have hq := hs.qd.2.2 i dd
  unfold nskAt
  rw [hm, Int.toNat_natCast]
  dsimp only [nskPOf] at hm ⊢
  rw [hq]
  unfold nskClamp
  have hd := dd.2
  constructor
  · intro h; rw [h]; simp
  · intro h
    split_ifs at h with hz
    · omega
    · omega

theorem nsk_scErased (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (i : Fin U.n) :
    i ∈ Ac.erased p ↔
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i < Ac.j := by
  rw [nsk_erased_iff Ac hs.hp i]
  constructor
  · rintro ⟨dd, hdd, hi⟩
    rw [(nsk_scA hs i dd).mp hi]; exact hdd
  · intro h
    have hj := Ac.hj
    refine ⟨⟨nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i, by omega⟩,
      h, ?_⟩
    exact (nsk_scA hs i _).mpr rfl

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
# H2 / Q3, owners select S4 `utest`: the counting flags as set cardinalities
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

theorem nskLetter_pos (a : Ltr) : 0 < h2QLetter a ↔ a ≠ none := by
  rcases a with _ | ⟨x, y⟩
  · simp [h2QLetter]
  · cases x <;> cases y <;> simp [h2QLetter]

section

variable {U : UnitSpec}

open Classical in
/-- The count of a shell: sites of shell `dd` where `x` is resolved (and `y` is not, if `mode ≠ 0`). -/
theorem nsk_cnt_shell (M : ℕ → ℤ) (sc x y mode : ℕ) (q : Word U.n) (wx wy : Word U.n)
    (hsc : ∀ (i : Fin U.n) (dd : Fin (U.L+1)), i ∈ U.shell q dd ↔ nskAt M sc i = dd.val)
    (hx : ∀ i : Fin U.n, nskAt M x i = h2QLetter (wx i))
    (hy : ∀ i : Fin U.n, nskAt M y i = h2QLetter (wy i)) (dd : Fin (U.L+1)) :
    nskCnt (nskCntFlag M sc x y mode dd.val) U.n =
      ((U.shell q dd).filter fun i => wx i ≠ none ∧ (mode ≠ 0 → wy i = none)).card := by
  rw [nskCnt_eq_card (fun i : Fin U.n => i ∈ U.shell q dd ∧ wx i ≠ none ∧ (mode ≠ 0 → wy i = none))]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  · intro i
    unfold nskCntFlag
    have e1 := hsc i dd
    have e2 := hx i
    have e3 := hy i
    simp only [e1.symm, e2, e3, ne_eq, nskLetter_zero]
    by_cases h1 : i ∈ U.shell q dd <;> by_cases h2 : wx i = none <;> by_cases h3 : mode = 0 <;>
      by_cases h4 : wy i = none <;> simp_all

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
# H2 / Q3, owners select S4 `utest`: the preamble checks decide `KeyInc`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

open Classical in
theorem nsk_cz_eq (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).cz μ = (privSet q).card := by
  change nskCnt (nskCzFlag ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa) U.n = _
  rw [nskCnt_eq_card (fun i : Fin U.n => q i = none)]
  · congr 1; ext i; simp [privSet]
  · intro i
    unfold nskCzFlag
    rw [nsk_qA hs i]
    simp only [nskLetter_zero]
    by_cases h : q i = none <;> simp [h]

theorem nsk_bad_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).bad1 μ = 0 ↔
      ((∀ i ∉ Ac.erased p, ∀ l, q i = some l → κ.1 i = some l) ∧
        (∀ i ∈ Ac.erased p, κ.1 i = none)) := by
  classical
  change nskCnt (nskBadFlag ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc qa
    (nskPOf S p ω u qa sl kp ws).kl Ac.j) U.n = 0 ↔ _
  rw [nskCnt_eq_zero (fun i : Fin U.n => nskBadP Ac.j
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
      (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i))]
  · obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
    have hsub := Ac.erased_sub_priv hs.hp hfp
    have hE := nsk_scErased hs
    have hq := nsk_qA hs
    have hk := nsk_kA hs
    have key : ∀ i : Fin U.n, nskBadP Ac.j
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i) ↔
        ((i ∈ Ac.erased p ∧ κ.1 i ≠ none) ∨ (q i ≠ none ∧ κ.1 i ≠ q i)) := by
      intro i
      unfold nskBadP
      rw [hq i, hk i, ← hE i, nskLetter_pos, nskLetter_pos]
      refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor
      · intro h h'; exact h (by rw [h'])
      · intro h h'; exact h (nskLetter_inj h')
    simp only [key]
    constructor
    · intro h
      refine ⟨fun i hi l hl => ?_, fun i hi => ?_⟩
      · have := h i
        push Not at this
        exact (this.2 (by simp [hl])).trans hl
      · have := h i
        push Not at this
        exact this.1 hi
    · rintro ⟨h1, h2⟩ i
      push Not
      refine ⟨fun hi => h2 i hi, fun hq' => ?_⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hq'
      have hni : i ∉ Ac.erased p := fun he => by
        have := hsub he
        simp [privSet] at this
        rw [this] at hl; simp at hl
      rw [hl]; exact (h1 i hni l hl).symm ▸ rfl
  · intro i
    unfold nskBadFlag
    by_cases h : nskBadP Ac.j
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) qa i)
        (nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).kl i) <;> simp [h]

theorem nsk_rhoA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (dd : Fin (U.L+1)) :
    nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (u+11) dd = ρ dd := by
  obtain ⟨catJ, -, -, -, -, -, -, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  have h3 := hs.top_ws
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (u+11+dd) (by
    have := dd.2; dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [show u+11+dd = u+dd+11 by ring] at this ⊢
  rw [this, (crw dd dd.2).1]
  simp

theorem nsk_chk_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).chk1 μ = 0 ↔
      ∀ dd : Fin (U.L+1), Ac.j ≤ dd.val → resolvedIn (U.shell q dd) κ.1 = ρ dd := by
  classical
  change nskAcc (nskChkG ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc
    (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0 (u+11) Ac.j U.n) (U.L+1) = 0 ↔ _
  rw [nskAcc_eq_zero (fun dd => if Ac.j ≤ dd ∧ nskShellCnt ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      U.n dd ≠ nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (u+11) dd then 1 else 0)
    (nskChkG ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0 (u+11) Ac.j U.n)
    (fun dd acc => rfl)]
  have hc : ∀ dd : Fin (U.L+1), nskShellCnt ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      U.n dd.val = resolvedIn (U.shell q dd) κ.1 := fun dd => by
    unfold nskShellCnt
    rw [nsk_cnt_shell (U := U) ((nskPOf S p ω u qa sl kp ws).mem3 μ)
      (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).kl 0
      q κ.1 κ.1 (nsk_scA hs) (nsk_kA hs) (nsk_kA hs) dd]
    unfold resolvedIn
    congr 1; ext i; simp
  constructor
  · intro h dd hj
    have h1 := h dd.val dd.2
    rw [hc dd, nsk_rhoA hs dd] at h1
    by_contra hne
    simp [hj, hne] at h1
  · intro h dd hdd
    by_cases hj : Ac.j ≤ dd
    · have := h ⟨dd, hdd⟩ hj
      have h1 := hc ⟨dd, hdd⟩
      have h2 := nsk_rhoA hs ⟨dd, hdd⟩
      simp only [h1, h2, this] at *
      simp
    · simp [hj]

theorem nsk_ofDigits_range (b : ℕ) (f : ℕ → ℕ) : ∀ t,
    Nat.ofDigits b ((List.range t).map f) = ∑ e ∈ Finset.range t, f e * b^e
  | 0 => by simp
  | t+1 => by
    rw [List.range_succ, List.map_append, Nat.ofDigits_append, nsk_ofDigits_range b f t,
      Finset.sum_range_succ]
    simp [Nat.ofDigits, mul_comm]

theorem nsk_k2_eq (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).k2v μ = (μ (kp+1)).toNat := by
  change nskK2Val ((nskPOf S p ω u qa sl kp ws).mem3 μ) u Ac.j U.n = _
  rw [nsk_k2code hs, nskK2_val, nsk_ofDigits_range]
  have hj := Ac.hj
  have hf := hs.hf
  have hρ : ∀ e (h : e < U.L+1), nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e = ρ ⟨e, h⟩ :=
    fun e h => nsk_rhoA hs ⟨e, h⟩
  symm
  calc ∑ dd : Fin (U.L+1), (κ.2 dd).val*(U.n+1)^dd.val
      = ∑ dd : Fin (U.L+1), (fun e => if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) dd.val := by
        refine Finset.sum_congr rfl fun dd _ => ?_
        by_cases hd : dd.val < Ac.j
        · simp only [hd, if_true]
          rw [hρ dd.val dd.2, hf.2.2.2.1 dd hd]
        · simp only [hd, if_false]
          rw [hf.2.2.2.2 dd (by omega)]; simp
    _ = ∑ e ∈ Finset.range (U.L+1), (if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) :=
        Fin.sum_univ_eq_sum_range (fun e => if e < Ac.j then
          nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e else 0) (U.L+1)
    _ = ∑ e ∈ Finset.range Ac.j, nskRho ((nskPOf S p ω u qa sl kp ws).mem3 μ) u e * (U.n+1)^e := by
        rw [← Finset.sum_filter]
        congr 1
        ext e; simp; omega

theorem nsk_keyinc (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    ((nskPOf S p ω u qa sl kp ws).bad1 μ = 0 ∧ (nskPOf S p ω u qa sl kp ws).cz μ = U.h ∧
      (nskPOf S p ω u qa sl kp ws).k2v μ = (μ (kp+1)).toNat ∧
      (nskPOf S p ω u qa sl kp ws).chk1 μ = 0) ↔ Ac.KeyInc ρ p q κ := by
  obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
  rw [nsk_bad_iff hs, nsk_cz_eq hs, nsk_chk_iff hs]
  unfold UnitAct.KeyInc
  constructor
  · rintro ⟨⟨h3, h4⟩, h1, -, h6⟩
    exact ⟨h1, by rw [hfp]; rfl, h3, h4, fun dd hd => hs.hf.2.2.2.1 dd hd, h6⟩
  · rintro ⟨h1, -, h3, h4, -, h6⟩
    exact ⟨⟨h3, h4⟩, h1, nsk_k2_eq hs, h6⟩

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
# H2 / Q3, owners select S4 `utest`: the sample test is `Eligible`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_scM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ) (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (nskPOf S p ω u qa sl kp ws).sc i =
      nskAt ((nskPOf S p ω u qa sl kp ws).mem3 μ) (nskPOf S p ω u qa sl kp ws).sc i := by
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl (by have := i.2; dsimp only [nskPOf, NskP.sc, NskP.od]; omega))]

theorem nsk_klM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ) (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (nskPOf S p ω u qa sl kp ws).kl i = h2QLetter (κ.1 i) := by
  rw [← nsk_kA hs i]
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl (by have := i.2; dsimp only [nskPOf, NskP.kl, NskP.od]; omega))]

theorem nsk_odM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (w : Word U.n)
    (i : Fin U.n) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i = h2QLetter (w i) := by
  unfold nskAt
  rw [nskDecMem_in _ _ _ _ _ i.2, Int.toNat_natCast]
  exact nskCode_digit w i

theorem nsk_wM (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (c : ℕ)
    (dd : Fin (U.L+1)) :
    nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) c (nskPOf S p ω u qa sl kp ws).od U.n U.n)
      (u+11+(U.L+1)) dd = Ac.w dd := by
  obtain ⟨catJ, -, -, -, -, -, -, ctop, crw, -⟩ := h2q3sCtx_facts hs.ctx
  have h3 := hs.top_ws
  have hctxW : h2Q3SCtxW U.L = 11+3*(U.L+1) := rfl
  have hlt : u+11+(U.L+1)+dd.val < (nskPOf S p ω u qa sl kp ws).od := by
    have := dd.2; dsimp only [nskPOf, NskP.od]; omega
  have hm := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (u+11+(U.L+1)+dd) (by
    have := dd.2; dsimp only [nskPOf]; omega)
  unfold nskAt
  rw [nskDecMem_out _ _ _ _ _ (Or.inl hlt), hm]
  rw [show u+11+(U.L+1)+dd = u+(U.L+12)+dd by ring, (crw dd dd.2).2]
  simp

theorem nsk_el_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (w : Word U.n) :
    (nskPOf S p ω u qa sl kp ws).el μ (h2Q3WordCode w) ↔ Ac.Eligible p q κ.1 w := by
  classical
  obtain ⟨fp, hfp⟩ := Ac.prefix_fullPath hs.hp
  have hsub := Ac.erased_sub_priv hs.hp hfp
  unfold NskP.el UnitAct.Eligible
  have hbad : nskCnt (nskBadFlag (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).kl (nskPOf S p ω u qa sl kp ws).od Ac.j) U.n = 0 ↔
      ((∀ i ∈ Ac.erased p, w i = none) ∧ (∀ i l, κ.1 i = some l → w i = some l)) := by
    rw [nskCnt_eq_zero (fun i : Fin U.n => nskBadP Ac.j
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
      (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
        (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i))]
    · have key : ∀ i : Fin U.n, nskBadP Ac.j
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i) ↔
          ((i ∈ Ac.erased p ∧ w i ≠ none) ∨ (κ.1 i ≠ none ∧ w i ≠ κ.1 i)) := by
        intro i
        unfold nskBadP
        rw [nsk_scM hs _ i, nsk_klM hs _ i, nsk_odM hs w i, ← nsk_scErased hs i,
          nskLetter_pos, nskLetter_pos]
        refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
        constructor
        · intro h h'; exact h (by rw [h'])
        · intro h h'; exact h (nskLetter_inj h')
      simp only [key]
      constructor
      · intro h
        refine ⟨fun i hi => ?_, fun i l hl => ?_⟩
        · have := h i
          push Not at this
          by_contra hne
          exact absurd (this.1 hi) hne
        · have := h i
          push Not at this
          have := this.2 (by simp [hl])
          rw [hl] at this; exact this
      · rintro ⟨h1, h2⟩ i
        push Not
        refine ⟨fun hi => h1 i hi, fun hk => ?_⟩
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp hk
        rw [hl]; exact h2 i l hl
    · intro i
      unfold nskBadFlag
      by_cases h : nskBadP Ac.j
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).kl i)
          (nskAt (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
            (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).od i) <;> simp [h]
  have hchk : nskAcc (nskChkG (nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n) (nskPOf S p ω u qa sl kp ws).sc
      (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 (u+11+(U.L+1)) Ac.j U.n)
      (U.L+1) = 0 ↔ ∀ dd : Fin (U.L+1), Ac.j ≤ dd.val →
        ((U.shell q dd).filter fun i => κ.1 i = none ∧ w i ≠ none).card = Ac.w dd := by
    set M := nskDecMem ((nskPOf S p ω u qa sl kp ws).mem3 μ) (h2Q3WordCode w)
      (nskPOf S p ω u qa sl kp ws).od U.n U.n
    rw [nskAcc_eq_zero (fun dd => if Ac.j ≤ dd ∧ nskShellCnt M (nskPOf S p ω u qa sl kp ws).sc
        (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 U.n dd ≠
        nskAt M (u+11+(U.L+1)) dd then 1 else 0)
      (nskChkG M (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).od
        (nskPOf S p ω u qa sl kp ws).kl 1 (u+11+(U.L+1)) Ac.j U.n) (fun dd acc => rfl)]
    have hsc : ∀ (i : Fin U.n) (dd : Fin (U.L+1)), i ∈ U.shell q dd ↔
        nskAt M (nskPOf S p ω u qa sl kp ws).sc i = dd.val := fun i dd => by
      rw [nsk_scM hs _ i]; exact nsk_scA hs i dd
    have hc : ∀ dd : Fin (U.L+1), nskShellCnt M (nskPOf S p ω u qa sl kp ws).sc
        (nskPOf S p ω u qa sl kp ws).od (nskPOf S p ω u qa sl kp ws).kl 1 U.n dd.val =
        ((U.shell q dd).filter fun i => κ.1 i = none ∧ w i ≠ none).card := fun dd => by
      unfold nskShellCnt
      rw [nsk_cnt_shell (U := U) M (nskPOf S p ω u qa sl kp ws).sc (nskPOf S p ω u qa sl kp ws).od
        (nskPOf S p ω u qa sl kp ws).kl 1 q w κ.1 hsc (fun i => nsk_odM hs w i)
        (fun i => nsk_klM hs _ i) dd]
      congr 1; ext i; simp [and_comm]
    constructor
    · intro h dd hj
      have h1 := h dd.val dd.2
      rw [hc dd, nsk_wM hs (h2Q3WordCode w) dd] at h1
      by_contra hne
      simp [hj, hne] at h1
    · intro h dd hdd
      by_cases hj : Ac.j ≤ dd
      · have := h ⟨dd, hdd⟩ hj
        have h1 := hc ⟨dd, hdd⟩
        have h2 := nsk_wM hs (h2Q3WordCode w) ⟨dd, hdd⟩
        simp only [h1, h2, this, hj, true_and, ne_eq, not_true_eq_false, if_false]
        have h2' : nskAt M (u+11+(U.L+1)) dd = Ac.w ⟨dd, hdd⟩ := h2
        simp [h2']
      · simp [hj]
  refine (and_congr hbad hchk).trans ?_
  rw [and_assoc]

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
# H2 / Q3, owners select S4 `utest`: the sample loop finds the first eligible owner
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {d : ℕ} {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ}
  {S : Ac.Sample} {p : Ac.Pre} {q ω : Word U.n} {κ : UnitAct.RawKey U} {μ : ℕ → ℤ} {r : Set ℤ}
  {u qa sl kp top ws : ℕ}

theorem nsk_smpA (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) (t : ℕ)
    (ht : t < (S p).length) :
    ((nskPOf S p ω u qa sl kp ws).mem3 μ ((nskPOf S p ω u qa sl kp ws).sl + t)).toNat =
      h2Q3WordCode (S p)[t] := by
  have h2 := hs.smpIn.2.1
  have h3 := hs.top_ws
  have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (sl+t) (by dsimp only [nskPOf]; omega)
  dsimp only [nskPOf] at this ⊢
  rw [this, hs.smpSeg.get (by simpa using ht)]
  simp [h2Q3SC]

open Classical in
theorem nsk_loop (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    ∀ t ≤ (S p).length, (nskPOf S p ω u qa sl kp ws).loop μ t =
      match ((S p).take t).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
      | none => (0, 0)
      | some x => (1, if h2Q3WordCode x = h2Q3WordCode ω then 1 else 0)
  | 0, _ => by simp [NskP.loop]
  | t+1, ht => by
    have ih := nsk_loop hs t (by omega)
    have hc := nsk_smpA hs t (by omega)
    have he := nsk_el_iff hs ((S p)[t])
    rw [List.take_succ, List.getElem?_eq_getElem (by omega)]
    simp only [Option.toList_some, List.find?_append, NskP.loop, ih, hc]
    cases hf : ((S p).take t).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
    | some x => simp [hf]
    | none =>
      simp only [hf, Option.none_or]
      by_cases hel : Ac.Eligible p q κ.1 (S p)[t]
      · simp [hel, he.mpr hel, List.find?_cons]
        rfl
      · simp [hel, mt he.mp hel]

theorem nsk_res_iff (hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws) :
    (nskPOf S p ω u qa sl kp ws).res μ = 1 ↔ h2Q3NUnitSel Ac ρ S p ω q κ := by
  have hk := nsk_keyinc hs
  have hl := nsk_loop hs (S p).length le_rfl
  rw [List.take_length] at hl
  have hk3 : ((nskPOf S p ω u qa sl kp ws).mem3 μ ((nskPOf S p ω u qa sl kp ws).kp + 1)).toNat =
      (μ (kp+1)).toNat := by
    have h2 := hs.kIn.2.1
    have h3 := hs.top_ws
    have := (nskPOf S p ω u qa sl kp ws).mem3_lo μ (kp+1) (by dsimp only [nskPOf]; omega)
    dsimp only [nskPOf] at this ⊢
    rw [this]
  have key : ∀ (P : Prop) [Decidable P], ((if P then 1 else 0 : ℕ) = 1 ↔ P) := fun P _ => by
    split_ifs <;> simp_all
  unfold NskP.res
  rw [key, hk3]
  have hfo : Ac.firstOwner S p q κ.1 = some ω ↔
      ((nskPOf S p ω u qa sl kp ws).loop μ (S p).length).2 = 1 := by
    have heq : Ac.firstOwner S p q κ.1 = (S p).find? (fun x => decide (Ac.Eligible p q κ.1 x)) := by
      unfold UnitAct.firstOwner; congr; funext x; congr
    rw [hl, heq]
    cases hf : (S p).find? (fun x => decide (Ac.Eligible p q κ.1 x)) with
    | none => simp [hf]
    | some x =>
      simp only [hf, Option.some.injEq, Option.isSome_some, true_and]
      constructor
      · intro h; simp [h]
      · intro h
        have : h2Q3WordCode x = h2Q3WordCode ω := by
          by_contra hne; simp [hne] at h
        exact h2q3s2a_code_inj _ _ this
  unfold h2Q3NUnitSel
  rw [hfo, ← hk]
  constructor
  · rintro ⟨a, b, c, d, e⟩; exact ⟨⟨a, b, c, d⟩, e⟩
  · rintro ⟨⟨a, b, c, d⟩, e⟩; exact ⟨a, b, c, d, e⟩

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
# H2 / Q3, owners select S4 `utest`: the relocatable part

`h2q3nsel_s4_utest_done`. The part is the main body at the entry followed by the nine leaves.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
  ThreeSumApsp

noncomputable section

/-- The library: `main`, `pow`, `ldc`, `cp`, `dec`, `cnt`, `chk`, `bad`, `cz`, `k2`. -/
def h2q3nskLib (b : ℕ) : Program :=
  [h2q3nskMain b, h2q3m3Pow, h2q3nskLdc, h2q3nskCp (b+2), h2q3nskDec, h2q3nskCnt,
    h2q3nskChk (b+5), h2q3nskBad, h2q3nskCz, h2q3nskK2]

theorem h2q3nsk_lib_inst {P : Program} {b : ℕ} (h : Installed P b (h2q3nskLib b)) :
    P[b]? = some (h2q3nskMain b) ∧ NskLib P b := by
  have g : ∀ i (hi : i < 10), P[b+i]? = (h2q3nskLib b)[i]? := fun i hi => h i (by simpa [h2q3nskLib] using hi)
  refine ⟨by simpa [h2q3nskLib] using g 0 (by norm_num), ?_⟩
  exact ⟨by simpa [h2q3nskLib] using g 1 (by norm_num), by simpa [h2q3nskLib] using g 2 (by norm_num),
    by simpa [h2q3nskLib] using g 3 (by norm_num), by simpa [h2q3nskLib] using g 4 (by norm_num),
    by simpa [h2q3nskLib] using g 5 (by norm_num), by simpa [h2q3nskLib] using g 6 (by norm_num),
    by simpa [h2q3nskLib] using g 7 (by norm_num), by simpa [h2q3nskLib] using g 8 (by norm_num),
    by simpa [h2q3nskLib] using g 9 (by norm_num)⟩

theorem h2q3nsk_spec (A : H2Q3NSAddr) (P : Program) (hP : P[A.utest]? = some (h2q3nskMain A.utest))
    (hl : NskLib P A.utest) : H2Q3NUtestSpec 700 A P := by
  intro lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws hlim hctx hbnd hq hseg hsin hkseg hkin hpre hfit
    htop hsp
  have hs : NskSpec lim d U Ac ρ S p q ω κ μ r u qa sl kp top ws :=
    ⟨hlim, hctx, hbnd, hq, hseg, hsin, hkseg, hkin, hpre, hfit, htop, hsp⟩
  have hd : d+1 < lim.depth := by have := hlim.2.1; omega
  have hI := nskMain_imeets (a := nskPOf S p ω u qa sl kp ws) hl hP (nskMC_of_spec hs) hd
  refine hI.mono ?_ ?_
  · dsimp only [nskPOf]; apply le_of_eq; ring
  · intro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, h3⟩
    · rw [h1]; have := nsk_res_iff hs; constructor
      · intro h; exact this.mp (by exact_mod_cast h)
      · intro h; exact_mod_cast this.mpr h
    · rw [h1]
      unfold NskP.res
      split_ifs <;> simp
    · intro z hz
      apply h2
      dsimp only [nskPOf]
      unfold h2Q3NUtestWs at hz
      omega

def h2q3nskPart : H2Q3NSPart 1 (fun A _ => A.utest) (fun _ _ => True) (H2Q3NUtestSpec 700) where
  lib A := h2q3nskLib A.utest
  len := 10
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.utest = base := by simpa using hown 0
    subst hA
    obtain ⟨h1, h2⟩ := h2q3nsk_lib_inst hinst
    exact h2q3nsk_spec A P h1 h2

/-- (S4, M) -/
theorem h2q3nsel_s4_utest_done : stub_pi% @h2q3nsel_s4_utest.stmt :=
  ⟨700, ⟨h2q3nskPart⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P2b: the `shaped` predicate
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The mask load of the erased set of the prefix in register `2`, into register `12`. -/
def h2q3sMaskLd : Stmt := .set 12 (M (v 11 +' v 2 *' (v 9 +' k 2)))

/-- `shaped(u, wi, p, ω)`. -/
def h2q3sShapedBody (c0 c2 sm : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 3, v 13, v 12, v 13, v 7] 14 ;;
  .call c2 [v 3, v 13, v 13, v 13, v 7] 15 ;;
  .call sm [v 0, v 10, v 18, v 18] 16 ;;
  .set 17 (v 15 +' v 16) ;;
  h2q3sAndEq [(14, 13), (17, 8)]

section

variable {U : UnitSpec} {A : UnitAct U}

theorem h2q3sShaped_iff (ρ : Fin (U.L+1) → ℕ) (hb : H2Q3SBnd U A ρ) (p : A.Pre) (ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n +
        ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd = U.h) ↔
    A.ShapedW ρ p ω := by
  rw [h2q3sK0, h2q3sK2, Finset.sum_range (fun dd => h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd)]
  unfold UnitAct.ShapedW
  have hsum : ∑ dd : Fin (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd.val =
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0 := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3sSumT, h2q3sExt, d.2]
  rw [hsum]
  have hcard : (ordSet ω).card + (privSet ω).card = U.n := by
    unfold ordSet privSet
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => ω i ≠ none)
    simpa using this
  have hh := U.hh
  have e1 : (Finset.univ.filter fun i => ω i = none) = privSet ω := rfl
  rw [e1]
  generalize (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) = S
  have e2 : (A.erased p).filter (fun i => ω i ≠ none) = ∅ ↔ ∀ i ∈ A.erased p, ω i = none := by
    rw [Finset.filter_eq_empty_iff]; simp
  rw [← e2, ← Finset.card_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

end

theorem h2q3s_arith (nc S n L : ℕ) (h1 : nc ≤ n) (h2 : S ≤ 2*n*(L+1)) :
    nc + S ≤ 4*n*(L+1)+3 ∧ nc ≤ 4*n*(L+1)+3 ∧ S ≤ 4*n*(L+1)+3 := by
  have : n ≤ n*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have e : 2*n*(L+1) = 2*(n*(L+1)) := by ring
  have e4 : 4*n*(L+1) = 4*(n*(L+1)) := by ring
  rw [e] at h2; rw [e4]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sMaskLd_iends {σ : State} {r : Set ℤ} {catJ p L m : ℕ} (hS : Std lim)
    (l11 : σ.loc 11 = catJ) (l2 : σ.loc 2 = p) (l9 : σ.loc 9 = L)
    (hz : σ.mem (catJ + p*(L+2)) = m) (hr : ((catJ + p*(L+2) : ℕ) : ℤ) ∈ r)
    (hlt : catJ + p*(L+2) < lim.space) (hLw : (L : ℤ) + 2 ≤ lim.word) :
    IEnds lim P d h2q3sMaskLd σ r 20 fun σ' r' =>
      σ'.loc 12 = m ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hq : (p : ℤ) * ((L : ℤ) + 2) = ((p*(L+2) : ℕ) : ℤ) := by push_cast; ring
  have hpp : p ≤ p*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3sMaskLd
  refine IEnds.setLdLP2b (catJ + p*(L+2)) rfl ?_ ?_ hlt hr (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l11, l2, l9, hq]
    refine ⟨trivial, ⟨trivial, ⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩ <;> (try rw [abs_le]) <;>
      push_cast <;> omega
  · simp only [Expr.val, Op.eval, l11, l2, l9, hq]; push_cast; ring
  · intro σ' a k m'
    exact ⟨by rw [a, hz], k, m', rfl⟩

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sShaped_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c2 sm : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space) (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sShapedBody c0 c2 sm))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h2 : P[c2]? = some (h2q3sCntBody h2q3sT2))
    (hs : P[sm]? = some h2q3sSumBody) (p : A.Pre) (ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.ShapedW ρ p ω then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  obtain ⟨pm, pr, ptop⟩ := hcat p
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) := by nlinarith
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt2 : ∀ d', H2q3sCntAt lim P c2 h2q3sG2 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm2 hS) w5 w2 wn1 h2
  have hcq' : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hcw : ((h2Q3WordCode ω : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3WordCode ω ≤ 5^(U.n+1) := by
      have : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by
    push_cast at wL; omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sShapedBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame]
  have f3 : σ1.loc 3 = h2Q3WordCode ω := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  -- the mask load
  have hpz : p.val*(U.L+2) = p.val*(U.L+2) := rfl
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 2, 3, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 3, 7, 8, 10, 12, 13]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  -- call 1
  have hc1 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hcq' hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [3, 13, 12, 13, 7]) (by rw [mm3']; exact hc1)
    (by simp [f3, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ4 g14' k4 mm4
  have f14 := g14'.trans hret
  carry k4 [0, 3, 7, 8, 10, 13, 18]
  -- call 2
  have hc2 := hcnt2 (d+1) μ r (h2Q3WordCode ω) 0 0 0 hcq' hn0 hn02 hn02
  refine IEnds.callVP2b (x := 15) (regs := [3, 13, 13, 13, 7]) (by rw [mm4]; exact hc2)
    (by simp [f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ5 g15' k5 mm5
  have f15 := g15'.trans hret
  carry k5 [0, 8, 10, 13, 18, 14]
  -- call 3
  have hc3 := h2q3sSum_imeets (addr := sm) (d := d+1) (u := u) (lo := A.j) (a1 := 1) (a2 := 1)
    (n := U.n) (L := U.L) (R := h2q3sExt ρ) (W := h2q3sExt A.w) hS hs le_rfl le_rfl wbig hu
    (h2q3sSumData_mk hb hC) mL (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 10, 18, 18]) (by rw [mm5]; exact hc3)
    (by simp [f0, f10, f18]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (rw [abs_of_nonneg (Int.natCast_nonneg _)]; assumption)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ6 g16' k6 mm6
  have f16 := g16'.trans hret
  carry k6 [8, 13, 14, 15]
  have hSle := h2q3sSumSum_le A.j 1 1 U.n U.L (h2q3sExt ρ) (h2q3sExt A.w) le_rfl le_rfl
    (fun dd hdd => by
      obtain ⟨a, b, -⟩ := h2q3sSumData_mk hb hC dd hdd
      exact ⟨a, b⟩) (U.L+1) le_rfl
  have hnc : h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n ≤ U.n := by
    rw [h2q3sK2]; exact (Finset.card_filter_le _ _).trans (by simp)
  obtain ⟨hA1, hA2, hA3⟩ := h2q3s_arith _ _ U.n U.L hnc hSle
  have hsw : ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n +
      ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd : ℕ) : ℤ)
      ≤ lim.word := le_trans (by exact_mod_cast hA1) w4
  have hncw : ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hA2) w4
  have hSw : ((∑ dd ∈ Finset.range (U.L+1), h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) dd : ℕ) : ℤ)
      ≤ lim.word := le_trans (by exact_mod_cast hA3) w4
  refine IEnds.setSP2b (σ := σ6) (σ6.loc 15 + σ6.loc 16) ?_ rfl (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, f15, f16, abs_le]
    push_cast at hsw
    refine ⟨?_, hsw⟩
    have hw0 : (0 : ℤ) ≤ lim.word := by simpa using hz0
    have : (0 : ℤ) ≤ ((h2q3sS h2q3sG2 (h2Q3WordCode ω) 0 0 0 U.n : ℕ) : ℤ) +
      ∑ x ∈ Finset.range (U.L + 1), ((h2q3sSumT A.j 1 1 (h2q3sExt ρ) (h2q3sExt A.w) x : ℕ) : ℤ) := by
      positivity
    linarith
  intro σ7 f17 k7 mm7
  carry k7 [8, 13, 14]
  refine (h2q3sAndEq_iends hS [(14, 13), (17, 8)] (σ := σ7) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sShaped_iff ρ hb p ω
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f17, f14, f13, f8, f15, f16, ← hiff]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    · rintro ⟨a, b⟩; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · rw [hm, mm7, mm6]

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
# H2 / Q3, samples P2b: the predicates as counts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} {A : UnitAct U}

theorem h2q3sBad_zero_iff' (gf : ℕ → ℕ → ℕ → ℕ → ℕ) (X Y M2 n lo a1 a2 : ℕ) (R W Mk : ℕ → ℕ)
    (dd : ℕ) : h2q3sBad gf X Y M2 n lo a1 a2 R W Mk dd = 0 ↔
      (lo ≤ dd → h2q3sS gf X Y (Mk dd) M2 n = a1 * R dd + a2 * W dd) := by
  unfold h2q3sBad
  generalize h2q3sS gf X Y (Mk dd) M2 n = c
  generalize a1 * R dd + a2 * W dd = e
  by_cases hj : lo ≤ dd <;> by_cases he : c = e <;> simp [hj, he]

theorem h2q3s_filter_zero_iff {n : ℕ} (s : Finset (Fin n)) (x : Word n) :
    (s.filter fun i => x i ≠ none).card = 0 ↔ ∀ i ∈ s, x i = none := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

theorem h2q3s_desc_zero_iff {n : ℕ} (x y : Word n) :
    (Finset.univ.filter fun i => x i ≠ none ∧ y i ≠ x i).card = 0 ↔ MixDescends x y := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i l hq
    by_contra hn
    refine h (Finset.mem_univ i) ⟨by simp [hq], ?_⟩
    intro heq; apply hn; rw [heq, hq]
  · intro h i _ ⟨h1, h2⟩
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h1
    exact h2 (by rw [h i l hl, hl])

theorem h2q3sInc_iff (ρ : Fin (U.L+1) → ℕ) (q b : Word U.n) (fl : ℤ)
    (hfl : fl = if (U.fullPath q).isSome then 1 else 0) :
    ((h2q3sS h2q3sG2 (h2Q3WordCode q) 0 0 0 U.n = U.h ∧ fl = 1) ∧
      h2q3sS h2q3sG1 (h2Q3WordCode q) (h2Q3WordCode b) 0 0 U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG0 (h2Q3WordCode b) 0 0 U.n 0 1 0
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    U.Inc ρ q b := by
  rw [h2q3sK2, h2q3sK1, h2q3sBadSum_zero_iff]
  unfold UnitSpec.Inc
  have e1 : (Finset.univ.filter fun i => q i = none) = privSet q := rfl
  rw [e1, h2q3s_desc_zero_iff]
  have e2 : fl = 1 ↔ (U.fullPath q).isSome := by
    rw [hfl]; by_cases h : (U.fullPath q).isSome <;> simp [h]
  have e3 : (∀ dd, dd < U.L+1 → h2q3sBad h2q3sG0 (h2Q3WordCode b) 0 0 U.n 0 1 0
        (h2q3sExt ρ) (h2q3sExt A.w) (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
      U.profileOf q b = ρ := by
    constructor
    · intro h
      funext d
      have := (h2q3sBad_zero_iff' _ _ _ _ _ _ _ _ _ _ _ _).mp (h d.val d.2) (Nat.zero_le _)
      have hd : d.val < U.L+1 := d.2
      simp only [h2q3sExt, hd, dite_true, Fin.eta, one_mul, zero_mul, add_zero] at this
      rw [h2q3sK0] at this
      exact this
    · intro h dd hdd
      rw [h2q3sBad_zero_iff']
      intro _
      simp only [h2q3sExt, hdd, dite_true, one_mul, zero_mul, add_zero]
      rw [h2q3sK0]
      have := congrFun h ⟨dd, hdd⟩
      exact this
  rw [e2, e3]
  tauto

theorem h2q3sElig_iff (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (q b ω : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG6 (h2Q3WordCode b) (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) U.n = 0 ∧
      ∑ dd ∈ Finset.range (U.L+1), h2q3sBad h2q3sG5 (h2Q3WordCode b) (h2Q3WordCode ω)
        (h2Q3Mask (A.erased p)) U.n A.j 0 1 (h2q3sExt ρ) (h2q3sExt A.w)
        (h2q3sExt (fun d => h2Q3Mask (U.shell q d))) dd = 0) ↔
    A.Eligible p q (A.rawKey p b).1 ω := by
  rw [h2q3sK0, h2q3sK6, h2q3sBadSum_zero_iff, h2q3s_filter_zero_iff]
  unfold UnitAct.Eligible UnitAct.rawKey
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    constructor
    · intro h i l hq
      by_cases hi : i ∈ A.erased p
      · simp [hi] at hq
      · by_contra hn
        simp only [hi, if_false] at hq
        refine h (Finset.mem_univ i) ⟨hi, by simp [hq], ?_⟩
        intro heq; apply hn; rw [heq, hq]
    · intro h i _ ⟨h1, h2, h3⟩
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h2
      have := h i l (by simp [h1, hl])
      exact h3 (by rw [this, hl])
  · constructor
    · intro h d hd
      have := (h2q3sBad_zero_iff' _ _ _ _ _ _ _ _ _ _ _ _).mp (h d.val d.2) hd
      have hd' : d.val < U.L+1 := d.2
      simp only [h2q3sExt, hd', dite_true, Fin.eta, zero_mul, zero_add, one_mul] at this
      rw [h2q3sK5] at this
      rw [← this]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hc⟩; refine ⟨hs, ?_, hc.2⟩; by_cases hi : i ∈ A.erased p <;> simp_all
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all
    · intro h dd hdd
      rw [h2q3sBad_zero_iff']
      intro hj
      simp only [h2q3sExt, hdd, dite_true, zero_mul, zero_add, one_mul]
      rw [h2q3sK5]
      rw [← h ⟨dd, hdd⟩ hj]
      congr 1
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all
      · rintro ⟨hs, hc, hw⟩; refine ⟨hs, ?_, hw⟩; by_cases hi : i ∈ A.erased p <;> simp_all

theorem h2q3sKeyFits_iff (ρ : Fin (U.L+1) → ℕ) (hb : H2Q3SBnd U A ρ) (p : A.Pre) (ω k : Word U.n) :
    (h2q3sS h2q3sG0 (h2Q3WordCode k) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG0 (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 U.n = 0 ∧
      h2q3sS h2q3sG1 (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 U.n = 0 ∧
      h2q3sS h2q3sG3 (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 U.n =
        ∑ dd ∈ Finset.range (U.L+1), h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd) ↔
    A.KeyFits ρ p ω (k, A.canonKey ρ) := by
  rw [h2q3sK0, h2q3sK0, h2q3sK1, h2q3sK3, h2q3s_filter_zero_iff, h2q3s_filter_zero_iff,
    h2q3s_desc_zero_iff, Finset.sum_range (fun dd => h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd)]
  unfold UnitAct.KeyFits
  have hsum : ∑ dd : Fin (U.L+1), h2q3sSumT 0 0 1 (h2q3sExt ρ) (h2q3sExt A.w) dd.val =
      ∑ d : Fin (U.L+1), A.w d := by
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3sSumT, h2q3sExt, d.2]
  rw [hsum]
  have hcan1 : ∀ d : Fin (U.L+1), d.val < A.j → ((A.canonKey ρ d : Fin (U.n+1)) : ℕ) = ρ d := by
    intro d hd
    simp only [UnitAct.canonKey, hd, if_true]
    exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hb d).1)
  have hcan2 : ∀ d : Fin (U.L+1), A.j ≤ d.val → A.canonKey ρ d = 0 := by
    intro d hd
    simp only [UnitAct.canonKey, show ¬ d.val < A.j by omega, if_false]
  simp only [MixDescends]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i hi => ⟨h1 i hi, h2 i hi⟩, h3, ?_, fun d hd => hcan1 d hd, fun d hd => hcan2 d hd⟩
    exact h4
  · rintro ⟨h1, h3, h4, -, -⟩
    exact ⟨fun i hi => (h1 i hi).1, fun i hi => (h1 i hi).2, h3, h4⟩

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
# H2 / Q3, samples P2b: the predicates `inc`, `elig`, `keyFits`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The flag load: `mem[wi + q (L+3) + 1]` for the code `q` in register `2`, into register `12`. -/
def h2q3sFlagLd : Stmt := .set 12 (M (v 1 +' v 2 *' (v 9 +' k 3) +' k 1))

/-- `inc(u, wi, q, b)`. -/
def h2q3sIncBody (c0 c1 c2 s0 : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sFlagLd ;; .set 18 (k 1) ;;
  .call c2 [v 2, v 13, v 13, v 13, v 7] 14 ;;
  .call c1 [v 2, v 3, v 13, v 13, v 7] 15 ;;
  .call s0 [v 0, v 1, v 2, v 3, v 13, v 13, v 13, v 18, v 13] 16 ;;
  h2q3sAndEq [(14, 8), (12, 18), (15, 13), (16, 13)]

/-- `elig(u, wi, p, q, b, ω)`. -/
def h2q3sEligBody (c0 c5 c6 s5 : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 5, v 13, v 12, v 13, v 7] 14 ;;
  .call c6 [v 4, v 5, v 13, v 12, v 7] 15 ;;
  .call s5 [v 0, v 1, v 3, v 4, v 5, v 12, v 10, v 13, v 18] 16 ;;
  h2q3sAndEq [(14, 13), (15, 13), (16, 13)]

/-- `keyFits(u, wi, p, ω, k)`. -/
def h2q3sKeyBody (c0 c1 c3 sm : ℕ) : Stmt :=
  h2q3sPre ;; h2q3sMaskLd ;; .set 18 (k 1) ;;
  .call c0 [v 4, v 13, v 12, v 13, v 7] 14 ;;
  .call c0 [v 3, v 13, v 12, v 13, v 7] 15 ;;
  .call c1 [v 4, v 3, v 13, v 13, v 7] 16 ;;
  .call c3 [v 4, v 3, v 13, v 13, v 7] 17 ;;
  .call sm [v 0, v 13, v 13, v 18] 19 ;;
  h2q3sAndEq [(14, 13), (15, 13), (16, 13), (17, 19)]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sFlagLd_iends {σ : State} {r : Set ℤ} {wi q L : ℕ} {m : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = wi) (l2 : σ.loc 2 = q) (l9 : σ.loc 9 = L)
    (hz : σ.mem (wi + q*(L+3) + 1) = m) (hr : ((wi + q*(L+3) + 1 : ℕ) : ℤ) ∈ r)
    (hlt : wi + q*(L+3) + 1 < lim.space) (hLw : (L : ℤ) + 3 ≤ lim.word) :
    IEnds lim P d h2q3sFlagLd σ r 20 fun σ' r' =>
      σ'.loc 12 = m ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsp := hS.space_le
  have hq : (q : ℤ) * ((L : ℤ) + 3) = ((q*(L+3) : ℕ) : ℤ) := by push_cast; ring
  have hpp : q ≤ q*(L+3) := Nat.le_mul_of_pos_right _ (by omega)
  unfold h2q3sFlagLd
  refine IEnds.setLdLP2b (wi + q*(L+3) + 1) rfl ?_ ?_ hlt hr (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l1, l2, l9, hq]
    and_intros <;> (try trivial) <;> (try rw [abs_le]) <;> push_cast <;> omega
  · simp only [Expr.val, Op.eval, l1, l2, l9, hq]; push_cast; ring
  · intro σ' a k m'
    exact ⟨by rw [a, hz], k, m', rfl⟩


theorem h2q3sInc_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 c2 s0 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sIncBody c0 c1 c2 s0))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (h2 : P[c2]? = some (h2q3sCntBody h2q3sT2))
    (hs0 : P[s0]? = some (h2q3sShellBody c0)) (q b : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if U.Inc ρ q b then 1 else 0) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcnt2 : ∀ d', H2q3sCntAt lim P c2 h2q3sG2 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm2 hS) w5 w2 wn1 h2
  obtain ⟨hfl, hflr, -⟩ := h2q3sWi_facts hW q
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcb : h2Q3WordCode b < 5^U.n := h2Q3S_code_lt b
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have h : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    rw [Nat.add_mul, Nat.one_mul] at h
    clear * - h hwi; omega
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sIncBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), h2Q3SC q, h2Q3SC b] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = h2Q3WordCode q := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode b := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  refine IEnds.seq _ (h2q3sFlagLd_iends (σ := σ1) (r := r) (wi := wi) (q := h2Q3WordCode q)
    (L := U.L) (m := if (U.fullPath q).isSome then 1 else 0) hS f1 f2 f9 (by rw [mm1]; exact hfl)
    hflr (by omega) hLw3) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 7, 8, 9, 10, 11, 12, 13]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt2 (d+1) μ r (h2Q3WordCode q) 0 0 0 hcq hn0 hn02 hn02
  refine IEnds.callVP2b (x := 14) (regs := [2, 13, 13, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f2, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 1, 2, 3, 7, 8, 12, 13, 18]
  have hc15 := hcnt1 (d+1) μ r (h2Q3WordCode q) (h2Q3WordCode b) 0 0 hcq hcb hn02 hn02
  refine IEnds.callVP2b (x := 15) (regs := [2, 3, 13, 13, 7]) (by rw [mm14]; exact hc15)
    (by simp [f2, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 1, 2, 3, 8, 12, 13, 18, 14]
  have hc16 := h2q3sShell_imeets (addr := s0) (cnt := c0) (gf := h2q3sG0) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode b) (Y := 0)
    (M2 := 0) (lo := 0) (a1 := 1) (a2 := 0) (n := U.n) (L := U.L) (d := d+1) (R := h2q3sExt ρ)
    (W := h2q3sExt A.w) (Mk := h2q3sExt (fun dd => h2Q3Mask (U.shell q dd))) hS hs0
    (hcnt0 (d+1+1)) (by omega) hcb hn0 hn02 (by norm_num) (by norm_num) wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 1, 2, 3, 13, 13, 13, 18, 13])
    (by rw [mm15]; exact hc16) (by simp [f0, f1, f2, f3, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [8, 12, 13, 18, 14, 15]
  refine (h2q3sAndEq_iends hS [(14, 8), (12, 18), (15, 13), (16, 13)] (σ := σ16) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sInc_iff (A := A) ρ q b _ rfl
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f8, f12, f18, f15, f13, f16, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm16]

theorem h2q3sElig_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c5 c6 s5 : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (hW : H2Q3SWiAt U A μ r wi) (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sEligBody c0 c5 c6 s5))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h5 : P[c5]? = some (h2q3sCntBody h2q3sT5))
    (h6 : P[c6]? = some (h2q3sCntBody h2q3sT6))
    (hs5 : P[s5]? = some (h2q3sShellBody c5)) (p : A.Pre) (q b ω : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.Eligible p q (A.rawKey p b).1 ω then 1 else 0) ∧ μ' = μ ∧
        r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt5 : ∀ d', H2q3sCntAt lim P c5 h2q3sG5 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm5 hS) w5 w2 wn1 h5
  have hcnt6 : ∀ d', H2q3sCntAt lim P c6 h2q3sG6 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm6 hS) w5 w2 wn1 h6
  have hcq : h2Q3WordCode q < 5^U.n := h2Q3S_code_lt q
  have hcb : h2Q3WordCode b < 5^U.n := h2Q3S_code_lt b
  have hco : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  have hE : wi + h2Q3WordCode q*(U.L+3) + U.L + 3 ≤ lim.space := by
    have h : (h2Q3WordCode q + 1)*(U.L+3) ≤ 5^U.n*(U.L+3) := Nat.mul_le_mul_right _ hcq
    rw [Nat.add_mul, Nat.one_mul] at h
    clear * - h hwi; omega
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sEligBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC q, h2Q3SC b, h2Q3SC ω] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode q := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  have f4 : σ1.loc 4 = h2Q3WordCode b := by rw [kq 4 (by norm_num)]; simp [frame, h2Q3SC]
  have f5 : σ1.loc 5 = h2Q3WordCode ω := by rw [kq 5 (by norm_num)]; simp [frame, h2Q3SC]
  obtain ⟨pm, pr, ptop⟩ := hcat p
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 12]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hco hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [5, 13, 12, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f5, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 1, 3, 4, 5, 10, 12, 13, 18, 7]
  have hc15 := hcnt6 (d+1) μ r (h2Q3WordCode b) (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) hcb hco hn02 hmE
  refine IEnds.callVP2b (x := 15) (regs := [4, 5, 13, 12, 7]) (by rw [mm14]; exact hc15)
    (by simp [f4, f5, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 1, 3, 4, 5, 10, 12, 13, 18, 14]
  have hc16 := h2q3sShell_imeets (addr := s5) (cnt := c5) (gf := h2q3sG5) (u := u) (wi := wi)
    (qc := h2Q3WordCode q) (E := wi + h2Q3WordCode q*(U.L+3)) (X := h2Q3WordCode b)
    (Y := h2Q3WordCode ω) (M2 := h2Q3Mask (A.erased p)) (lo := A.j) (a1 := 0) (a2 := 1)
    (n := U.n) (L := U.L) (d := d+1) (R := h2q3sExt ρ)
    (W := h2q3sExt A.w) (Mk := h2q3sExt (fun dd => h2Q3Mask (U.shell q dd))) hS hs5
    (hcnt5 (d+1+1)) (by omega) hcb hco hmE (by norm_num) (by norm_num) wn rfl (by omega) hu
    (h2q3sShellData_mk q hb hC hW) mn mL (by simpa using rspan 0 (by omega))
    (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 16) (regs := [0, 1, 3, 4, 5, 12, 10, 13, 18])
    (by rw [mm15]; exact hc16) (by simp [f0, f1, f3, f4, f5, f12, f10, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _ | exact hmw)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [13, 14, 15]
  refine (h2q3sAndEq_iends hS [(14, 13), (15, 13), (16, 13)] (σ := σ16) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sElig_iff (A := A) ρ p q b ω
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f13, f15, f16, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm16]

theorem h2q3sKey_imeets {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {u top wi rAddr c0 c1 c3 sm : ℕ}
    (hU : H2Q3SUnitLim U lim d 2) (hC : H2Q3SCtxAt U A ρ μ r u top)
    (htop : top ≤ wi) (hwi : wi + 5^U.n*(U.L+3) ≤ lim.space)
    (hb : H2Q3SBnd U A ρ)
    (hR : P[rAddr]? = some (h2q3sKeyBody c0 c1 c3 sm))
    (h0 : P[c0]? = some (h2q3sCntBody h2q3sT0)) (h1 : P[c1]? = some (h2q3sCntBody h2q3sT1))
    (h3 : P[c3]? = some (h2q3sCntBody h2q3sT3)) (hs : P[sm]? = some h2q3sSumBody)
    (p : A.Pre) (ω k : Word U.n) :
    IMeets lim P rAddr d [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k] μ r
      (5000*((U.n+1)*(U.L+2)))
      (fun ret μ' r' => ret = (if A.KeyFits ρ p ω (k, A.canonKey ρ) then 1 else 0) ∧ μ' = μ ∧
        r ⊆ r') := by
  obtain ⟨hS, hdep, hword⟩ := hU
  obtain ⟨w5, w2, wn, wbig, wn1, wL, w4⟩ := h2q3s_limFacts hword
  have h100 := hS.const_le
  have hsp := hS.space_le
  obtain ⟨catJ, mn, mh, mL, mj, mcat, hspan, htopc, hcell, hcat⟩ := h2q3sCtx_facts hC
  have hn0 : (0 : ℕ) < 5^U.n := by positivity
  have hn02 : (0 : ℕ) < 2^U.n := by positivity
  have hCW : h2Q3SCtxW U.L = 11 + 3*(U.L+1) := rfl
  have hu : u + 12 + U.L + U.L + 1 < lim.space := by
    have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  have hZ : 2 ≤ (U.n+1)*(U.L+2) :=
    calc 2 = 1*2 := rfl
      _ ≤ _ := Nat.mul_le_mul (Nat.succ_pos U.n) (Nat.le_add_left 2 U.L)
  have hLZ : U.L + 2 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hnZ : U.n + 1 ≤ (U.n+1)*(U.L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have e3 : 1000*(U.n+1)*(U.L+2) = 1000*((U.n+1)*(U.L+2)) := by ring
  have rspan : ∀ a, a < 11 + 3*(U.L+1) → ((u+a : ℕ) : ℤ) ∈ r := hspan
  have hcode : ∀ w : Word U.n, ((h2Q3WordCode w : ℕ) : ℤ) ≤ lim.word := fun w => by
    have : h2Q3WordCode w ≤ 5^(U.n+1) := by
      have h1 : 5^U.n ≤ 5^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have := h2Q3S_code_lt w
      omega
    exact le_trans (by exact_mod_cast this) w5
  have hz0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hone : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hLw : (U.L : ℤ) + 2 ≤ lim.word := by omega
  have hLw3 : (U.L : ℤ) + 3 ≤ lim.word := by omega
  have hjw : (A.j : ℤ) ≤ lim.word := by
    have := A.hj
    push_cast at wL
    omega
  have huw : (u : ℤ) ≤ lim.word := by
    have : u ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hwiw : (wi : ℤ) ≤ lim.word := by
    have : wi ≤ lim.space := by
      have : 5^U.n*(U.L+3) ≥ 1 := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
    exact le_trans (by exact_mod_cast this) hS.space_le
  have hnw : (U.n : ℤ) ≤ lim.word := wn1
  have hcnt0 : ∀ d', H2q3sCntAt lim P c0 h2q3sG0 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm0 hS) w5 w2 wn1 h0
  have hcnt1 : ∀ d', H2q3sCntAt lim P c1 h2q3sG1 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm1 hS) w5 w2 wn1 h1
  have hcnt3 : ∀ d', H2q3sCntAt lim P c3 h2q3sG3 d' U.n := fun d' =>
    h2q3sCntAt_of hS (h2q3sTerm3 hS) w5 w2 wn1 h3
  have hco : h2Q3WordCode ω < 5^U.n := h2Q3S_code_lt ω
  have hck : h2Q3WordCode k < 5^U.n := h2Q3S_code_lt k
  have hmE : h2Q3Mask (A.erased p) < 2^U.n := h2Q3S_mask_lt _
  have hmw : ((h2Q3Mask (A.erased p) : ℕ) : ℤ) ≤ lim.word := by
    have : h2Q3Mask (A.erased p) ≤ 2^(U.n+1) := by
      have : 2^U.n ≤ 2^(U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    exact le_trans (by exact_mod_cast this) w2
  generalize (U.n+1)*(U.L+2) = Z at hZ hLZ hnZ e3 ⊢
  refine IMeets.of_body hR ?_
  unfold h2q3sKeyBody
  refine IEnds.seq _ (h2q3sPre_iends (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k], μ⟩)
    (r := r) (u := u) (n := U.n) (h := U.h) (L := U.L) (j := A.j) (catJ := catJ) hS
    (by simp [frame]) hu (by simpa using mn) (by simpa using mh) (by simpa using mL)
    (by simpa using mj) (by simpa using mcat) (by simpa using rspan 0 (by omega))
    (by simpa using rspan 1 (by omega)) (by simpa using rspan 2 (by omega))
    (by simpa using rspan 3 (by omega)) (by simpa using rspan 4 (by omega))) ?_ (by omega)
  rintro σ1 r1 ⟨f7, f8, f9, f10, f11, f13, kp, mp, hr1⟩
  subst r1
  have kq : ∀ y, y ≤ 6 → σ1.loc y = frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), h2Q3SC ω, h2Q3SC k] y := fun y hy =>
    kp y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have mm1 : σ1.mem = μ := mp
  have f0 : σ1.loc 0 = u := by rw [kq 0 (by norm_num)]; simp [frame]
  have f1 : σ1.loc 1 = wi := by rw [kq 1 (by norm_num)]; simp [frame]
  have f2 : σ1.loc 2 = p.val := by rw [kq 2 (by norm_num)]; simp [frame, h2Q3SC]
  have f3 : σ1.loc 3 = h2Q3WordCode ω := by rw [kq 3 (by norm_num)]; simp [frame, h2Q3SC]
  have f4 : σ1.loc 4 = h2Q3WordCode k := by rw [kq 4 (by norm_num)]; simp [frame, h2Q3SC]
  obtain ⟨pm, pr, ptop⟩ := hcat p
  refine IEnds.seq _ (h2q3sMaskLd_iends (σ := σ1) (r := r) (catJ := catJ) (p := p.val) (L := U.L)
    (m := h2Q3Mask (A.erased p)) hS f11 f2 f9 (by rw [mm1]; exact pm) pr (by omega) hLw) ?_ (by omega)
  rintro σ2 r2 ⟨f12, k2, mm2, hr2⟩
  subst r2
  carry k2 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13]
  have mm2' : σ2.mem = μ := by rw [mm2, mm1]
  refine IEnds.setSP2b 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  intro σ3 f18 k3 mm3
  carry k3 [0, 1, 2, 3, 4, 7, 8, 9, 10, 11, 13, 12]
  have mm3' : σ3.mem = μ := by rw [mm3, mm2']
  have hc14 := hcnt0 (d+1) μ r (h2Q3WordCode k) 0 (h2Q3Mask (A.erased p)) 0 hck hn0 hmE hn02
  refine IEnds.callVP2b (x := 14) (regs := [4, 13, 12, 13, 7]) (by rw [mm3']; exact hc14)
    (by simp [f4, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ14 g14' k14 mm14
  have f14 := g14'.trans hret
  carry k14 [0, 3, 4, 7, 12, 13, 18]
  have hc15 := hcnt0 (d+1) μ r (h2Q3WordCode ω) 0 (h2Q3Mask (A.erased p)) 0 hco hn0 hmE hn02
  refine IEnds.callVP2b (x := 15) (regs := [3, 13, 12, 13, 7]) (by rw [mm14]; exact hc15)
    (by simp [f3, f13, f12, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ15 g15' k15 mm15
  have f15 := g15'.trans hret
  carry k15 [0, 3, 4, 7, 13, 18, 14]
  have hc16 := hcnt1 (d+1) μ r (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 hck hco hn02 hn02
  refine IEnds.callVP2b (x := 16) (regs := [4, 3, 13, 13, 7]) (by rw [mm15]; exact hc16)
    (by simp [f4, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ16 g16' k16 mm16
  have f16 := g16'.trans hret
  carry k16 [0, 3, 4, 7, 13, 18, 14, 15]
  have hc17 := hcnt3 (d+1) μ r (h2Q3WordCode k) (h2Q3WordCode ω) 0 0 hck hco hn02 hn02
  refine IEnds.callVP2b (x := 17) (regs := [4, 3, 13, 13, 7]) (by rw [mm16]; exact hc17)
    (by simp [f4, f3, f13, f7]) ?_ (by omega) (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ17 g17' k17 mm17
  have f17 := g17'.trans hret
  carry k17 [0, 13, 18, 14, 15, 16]
  have hc19 := h2q3sSum_imeets (addr := sm) (d := d+1) (u := u) (lo := 0) (a1 := 0) (a2 := 1)
    (n := U.n) (L := U.L) (R := h2q3sExt ρ) (W := h2q3sExt A.w) hS hs (by norm_num) le_rfl wbig hu
    (h2q3sSumData_mk hb hC) mL (by simpa using rspan 2 (by omega))
  refine IEnds.callVP2b (x := 19) (regs := [0, 13, 13, 18])
    (by rw [mm17]; exact hc19) (by simp [f0, f13, f18]) ?_ (by omega)
    (by simp; omega) ?_
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      (rw [abs_of_nonneg (Int.natCast_nonneg _)]; first | assumption | exact hcode _ | exact hmw)
  rintro ret μ' r' ⟨hret, hμ, hrr⟩
  subst μ' r'
  intro σ19 g19' k19 mm19
  have f19 := g19'.trans hret
  carry k19 [13, 14, 15, 16, 17]
  refine (h2q3sAndEq_iends hS [(14, 13), (15, 13), (16, 13), (17, 19)] (σ := σ19) (r := r)).mono
    (by simp [Expr.cost]; omega) ?_
  rintro σ' r' ⟨h0', -, hm, hr'⟩
  subst r'
  refine ⟨?_, ?_, subset_rfl⟩
  · rw [h0']
    have hiff := h2q3sKeyFits_iff (A := A) ρ hb p ω k
    refine if_congr ?_ rfl rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rw [f14, f13, f15, f16, f17, f19, ← hiff]
    simp only [Nat.cast_inj, Nat.cast_eq_zero]
    try tauto
  · rw [hm, mm19]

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
# H2 / Q3, samples P2b: the part `h2Q3S_p2b_pred`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The library, relative to the address `a` of its first procedure. -/
def h2q3sPredLib (a : ℕ) : Program :=
  [h2q3sShapedBody (a+5) (a+7) (a+11), h2q3sIncBody (a+5) (a+6) (a+7) (a+12),
   h2q3sEligBody (a+5) (a+9) (a+10) (a+13), h2q3sKeyBody (a+5) (a+6) (a+8) (a+11),
   h2q3sRouteBody (a+5) (a+6) (a+12),
   h2q3sCntBody h2q3sT0, h2q3sCntBody h2q3sT1, h2q3sCntBody h2q3sT2, h2q3sCntBody h2q3sT3,
   h2q3sCntBody h2q3sT5, h2q3sCntBody h2q3sT6, h2q3sSumBody,
   h2q3sShellBody (a+5), h2q3sShellBody (a+9)]

def h2q3sPredPart : H2Q3SPart 5 (fun A => ![A.shaped, A.inc, A.elig, A.keyFits, A.route])
    (fun _ _ => True) (H2Q3SPredSpec 5000) where
  lib := fun A => h2q3sPredLib A.shaped
  len := 14
  hlen := fun _ => rfl
  ent := fun i => i.val
  spec := by
    intro A P base hown hinst _ lim d U Ac ρ μ r u top wi hU hC hB hW htop hwi
    have o0 : A.shaped = base := by simpa using hown 0
    have o1 : A.inc = base + 1 := by simpa using hown 1
    have o2 : A.elig = base + 2 := by simpa using hown 2
    have o3 : A.keyFits = base + 3 := by simpa using hown 3
    have o4 : A.route = base + 4 := by simpa using hown 4
    have hP : ∀ k, k < 14 → P[A.shaped + k]? = (h2q3sPredLib A.shaped)[k]? := by
      intro k hk
      have h := hinst k (by simpa [h2q3sPredLib] using hk)
      rw [← o0] at h
      exact h
    have p0 := hP 0 (by norm_num)
    have p1 := hP 1 (by norm_num)
    have p2 := hP 2 (by norm_num)
    have p3 := hP 3 (by norm_num)
    have p4 := hP 4 (by norm_num)
    have q0 := hP 5 (by norm_num)
    have q1 := hP 6 (by norm_num)
    have q2 := hP 7 (by norm_num)
    have q3 := hP 8 (by norm_num)
    have q5 := hP 9 (by norm_num)
    have q6 := hP 10 (by norm_num)
    have qs := hP 11 (by norm_num)
    have s0 := hP 12 (by norm_num)
    have s5 := hP 13 (by norm_num)
    simp only [h2q3sPredLib, List.getElem?_cons_zero, List.getElem?_cons_succ] at p0 p1 p2 p3 p4 q0 q1 q2 q3 q5 q6 qs s0 s5
    have e1 : A.inc = A.shaped + 1 := by rw [o1, o0]
    have e2 : A.elig = A.shaped + 2 := by rw [o2, o0]
    have e3 : A.keyFits = A.shaped + 3 := by rw [o3, o0]
    have e4 : A.route = A.shaped + 4 := by rw [o4, o0]
    rw [e1, e2, e3, e4]
    refine ⟨fun p ω => ?_, fun q b => ?_, fun p q b ω => ?_, fun p ω k => ?_, fun p q ω => ?_⟩
    · exact h2q3sShaped_imeets hU hC htop hwi hB (by simpa using p0) (by simpa using q0)
        (by simpa using q2) (by simpa using qs) p ω
    · exact h2q3sInc_imeets hU hC hW htop hwi hB (by simpa using p1) (by simpa using q0)
        (by simpa using q1) (by simpa using q2) (by simpa using s0) q b
    · exact h2q3sElig_imeets hU hC hW htop hwi hB (by simpa using p2) (by simpa using q0)
        (by simpa using q5) (by simpa using q6) (by simpa using s5) p q b ω
    · exact h2q3sKey_imeets hU hC htop hwi hB (by simpa using p3) (by simpa using q0)
        (by simpa using q1) (by simpa using q3) (by simpa using qs) p ω k
    · exact h2q3sRoute_imeets hU hC hW htop hwi hB (by simpa using p4) (by simpa using q0)
        (by simpa using q1) (by simpa using s0) p q ω

/-- (P2b, M/L) The five unit predicates. -/
theorem h2Q3S_p2b_pred_done : stub_pi% @h2Q3S_p2b_pred.stmt :=
  ⟨5000, ⟨h2q3sPredPart⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3 (`num`): `covHat`

Frame `[K, b, u, i, v, q]`. `v := 2^b`, then `u` times `v := ⌊(v(K-1)+K-1)/K⌋` by `div`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sCovRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 4 *' (v 0 -' k 1) +' (v 0 -' k 1), v 0, v 1 +' k 2] 5 ;; .set 4 (v 5)

def h2q3sCovPre : Stmt := .set 4 (k 1) ;; Stmt.for 3 (v 1) (.set 4 (v 4 *' k 2))

def h2q3sCovBody (pDiv : ℕ) : Stmt :=
  h2q3sCovPre ;;
  Stmt.for 3 (v 2) (h2q3sCovRound pDiv) ;;
  .set 0 (v 4)

theorem h2q3s_mulUp_cov_eq (v K : ℕ) (hK : 1 ≤ K) :
    Greedy.mulUp v (K-1) K = (v*(K-1)+(K-1))/K := by
  unfold Greedy.mulUp
  have : v*(K-1)+K-1 = v*(K-1)+(K-1) := by omega
  rw [this]

theorem h2q3s_mulUp_le (v K : ℕ) (hK : 1 ≤ K) : Greedy.mulUp v (K-1) K ≤ v := by
  rw [h2q3s_mulUp_cov_eq v K hK]
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  obtain ⟨k, rfl⟩ : ∃ k, K = k+1 := ⟨K-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sCovPow_iends {σ : State} {r : Set ℤ} {K b u : ℕ} (hS : Std lim)
    (hw : (((2^b : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) :
    IEnds lim P d h2q3sCovPre σ r (12*b+8)
      fun σ' r' => σ'.loc 4 = ((2^b : ℕ) : ℤ) ∧ σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧
        σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  unfold h2q3sCovPre
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.mono (T := 12*b+6) ?_ (by simp [Expr.cost] <;> omega) (fun _ _ h => h)
  refine IEnds.for (i := 3) (hi := v 1)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧ σ'.loc 4 = ((2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) b 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simp, rfl, rfl⟩ ?_ ?_ ?_ hb (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

/-- The `j`-th iterate of the fixed-point decay. -/
def h2q3sCovIt (K b j : ℕ) : ℕ := (fun v => Greedy.mulUp v (K-1) K)^[j] (2^b)

theorem h2q3sCovIt_le (K b : ℕ) (hK : 1 ≤ K) : ∀ j, h2q3sCovIt K b j ≤ 2^b := by
  intro j
  induction j with
  | zero => simp [h2q3sCovIt]
  | succ j ih =>
    unfold h2q3sCovIt at *
    rw [Function.iterate_succ_apply']
    exact (h2q3s_mulUp_le _ K hK).trans ih

theorem h2q3sCovLoop_iends {σ : State} {r : Set ℤ} {K b u pDiv : ℕ} (hS : Std lim) (hK : 1 ≤ K)
    (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) (l4 : σ.loc 4 = ((2^b : ℕ) : ℤ)) :
    IEnds lim P d (Stmt.for 3 (v 2) (h2q3sCovRound pDiv)) σ r (u*(40*b+148)+6) fun σ' r' =>
      σ'.loc 4 = ((h2q3sCovIt K b u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hb2 : 2^(b+2) ≥ 1 := Nat.one_le_two_pow
  have hKw : K*2^(b+2)*2 ≤ 2^(b+3)*(K+2) := by
    have : 2^(b+3) = 2^(b+2)*2 := by ring
    rw [this]; nlinarith
  have hWw : ((2*(K*2^(b+2)) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by nlinarith [hKw] : 2*(K*2^(b+2)) ≤ 2^(b+3)*(K+2)+u)) hw
  have hbw : (b : ℤ) + 2 ≤ lim.word := by
    have h1 : b+2 < 2^(b+2) := Nat.lt_two_pow_self
    have h2 : 2^(b+2) ≤ 2^(b+3)*(K+2) := by
      have : 2^(b+3) = 2^(b+2)*2 := by ring
      rw [this]; nlinarith
    have h3 : ((b+2 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : b+2 ≤ 2^(b+3)*(K+2)+u)) hw
    push_cast at h3; exact h3
  have huw : (u : ℤ) ≤ lim.word := by
    have : ((u : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    exact le_trans this hw
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 2 = u ∧
      σ'.loc 4 = ((h2q3sCovIt K b j : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r) u (40*b+140)
    ⟨by simpa using l0, by simpa using l1, by simpa using l2, by simpa [h2q3sCovIt] using l4,
      rfl, rfl⟩ ?_ ?_ ?_ huw (by simp [Expr.cost] <;> nlinarith)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have hle := h2q3sCovIt_le K b hK j
    set vc := h2q3sCovIt K b j with hvc
    have hN : vc*(K-1)+(K-1) < K*2^(b+2) := by
      obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
      simp only [Nat.add_sub_cancel]
      have h4 : 2^(b+2) = 2^b*4 := by ring
      rw [h4]
      nlinarith [Nat.one_le_two_pow (n := b)]
    have hNw : ((vc*(K-1)+(K-1) : ℕ) : ℤ) ≤ lim.word := by
      have h1 : ((vc*(K-1)+(K-1) : ℕ) : ℤ) ≤ ((K*2^(b+2) : ℕ) : ℤ) := by exact_mod_cast hN.le
      have h2 : ((K*2^(b+2) : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
        exact_mod_cast (by omega : K*2^(b+2) ≤ 2*(K*2^(b+2)))
      exact h1.trans (h2.trans hWw)
    have hKw0 : (K : ℤ) ≤ lim.word := by
      have h2 : ((K : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
        exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K ≤ 2*(K*2^(b+2)))
      exact h2.trans hWw
    have hcast : (((vc*(K-1)+(K-1) : ℕ)) : ℤ) = σ'.loc 4 * (σ'.loc 0 - 1) + (σ'.loc 0 - 1) := by
      rw [a4, a0]; push_cast [Nat.cast_sub hK]; ring
    have hdiv : IMeets lim P pDiv (d+1) [((vc*(K-1)+(K-1) : ℕ) : ℤ), (K : ℤ), ((b+2 : ℕ) : ℤ)]
        σ'.mem r' (40*(b+2+1)) (fun ret μ' r'' => ret = (((vc*(K-1)+(K-1))/K : ℕ) : ℤ) ∧
          μ' = σ'.mem ∧ r'' = r') := by
      refine ⟨_, hP, ?_⟩
      refine (h2q3sDiv_iends (P := P) (d := d+1) (σ := ⟨frame [((vc*(K-1)+(K-1) : ℕ) : ℤ), (K : ℤ),
        ((b+2 : ℕ) : ℤ)], σ'.mem⟩) (r := r') (N := vc*(K-1)+(K-1)) (D := K) (m := b+2) hS hK hN hWw
        (by push_cast; linarith) (by simp [frame]) (by simp [frame]) (by simp [frame])).mono le_rfl ?_
      rintro σ1 r1 ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩
    have hp1 : σ'.loc 4 * ((K-1 : ℕ) : ℤ) = ((vc*(K-1) : ℕ) : ℤ) := by
      rw [a4]; push_cast; ring
    have hp2 : σ'.loc 0 - 1 = ((K-1 : ℕ) : ℤ) := by rw [a0]; push_cast [Nat.cast_sub hK]; ring
    have hle1 : ((vc*(K-1) : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_right _ _
    have hle2 : ((K-1 : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_left _ _
    have hbw' : ((b+2 : ℕ) : ℤ) ≤ lim.word := by push_cast; exact hbw
    unfold h2q3sCovRound
    refine IEnds.seq (40*b+135) (Q₁ := fun σ1 r1 =>
      σ1.loc 5 = (((vc*(K-1)+(K-1))/K : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → σ1.loc y = σ'.loc y) ∧
        σ1.mem = σ'.mem ∧ r1 = r') ?_ ?_ (by omega)
    · refine IEnds.call (x := 5) hdiv ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl
        · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, hp1, hp2]
          refine ⟨⟨trivial, ⟨trivial, by omega, ?_⟩, ?_⟩, ⟨trivial, by omega, ?_⟩, ?_⟩
          all_goals first
            | (rw [abs_of_nonneg (by positivity)]; assumption)
            | (rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hNw)
        · trivial
        · simp only [Expr.Safe, Expr.val, Op.eval, a1]
          refine ⟨trivial, by omega, ?_⟩
          rw [abs_of_nonneg (by positivity)]; push_cast at hbw' ⊢; linarith
      · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, Nat.cast_one, hp1, hp2, a0, a1]
        push_cast [Nat.cast_sub hK]
        rw [a4]
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
      · intro ret μ' r'' ⟨h1, h2, h3⟩
        refine ⟨by simp [h1], fun y hy => by simp [Function.update_apply, hy], by simpa using h2, h3⟩
    · rintro σ1 r1 ⟨q1, k1, m1, rfl⟩
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      have hit : h2q3sCovIt K b (j+1) = (vc*(K-1)+(K-1))/K := by
        rw [hvc]; unfold h2q3sCovIt
        rw [Function.iterate_succ_apply', h2q3s_mulUp_cov_eq _ K hK]
      refine ⟨by simp [k1 3 (by omega), hc], by simp [k1 0 (by omega), a0],
        by simp [k1 1 (by omega), a1], by simp [k1 2 (by omega), a2], ?_, by simp [m1, am], rfl⟩
      simp [Expr.val, q1, hit]
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩


theorem h2q3sCovBody_iends {σ : State} {r : Set ℤ} {K b u pDiv : ℕ} (hS : Std lim) (hK : 1 ≤ K)
    (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = K) (l1 : σ.loc 1 = b) (l2 : σ.loc 2 = u) :
    IEnds lim P d (h2q3sCovBody pDiv) σ r (200*((u+1)*(b+1))) fun σ' r' =>
      σ'.loc 0 = ((Greedy.covHat K b u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h2b : 2^b ≤ 2^(b+3)*(K+2)+u := by
    have : 2^(b+3) = 2^b*8 := by ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b)]
  have hbl : b ≤ 2^b := (Nat.lt_two_pow_self).le
  have hw2 : (((2^b : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2b) hw
  have hb : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbl) hw2
  have e1 : 200*((u+1)*(b+1)) = 200*(u*b)+200*u+200*b+200 := by ring
  have e2 : u*(40*b+148)+6 = 40*(u*b)+148*u+6 := by ring
  unfold h2q3sCovBody
  refine IEnds.seq (12*b+8) (h2q3sCovPow_iends hS hw2 hb l0 l1 l2) ?_ (by omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.seq (u*(40*b+148)+6) (h2q3sCovLoop_iends (σ := σ1) hS hK hP hd hw b0 b1 b2 b4) ?_
    (by omega)
  rintro σ2 r2 ⟨c4, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c4, h2q3sCovIt, Greedy.covHat], by simp [cm, bm], rfl⟩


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
# H2 / Q3, samples P3 (`num`): `capHat`

Frame `[K, b, X, u, t, i, m, e, 2^(b+1), 2^b, N, m', s, D]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3sCapPre : Stmt :=
  .set 9 (k 1) ;; Stmt.for 5 (v 1) (.set 9 (v 9 *' k 2)) ;;
  .set 8 (v 9 *' k 2) ;; .set 6 (v 9) ;; .set 7 (k 0)

def h2q3sCapRound (pDiv : ℕ) : Stmt :=
  .set 10 (v 6 *' (v 0 +' k 1) +' (v 0 -' k 1)) ;;
  .call pDiv [v 10, v 0, v 1 +' k 2] 11 ;;
  .ite (v 11 <' v 8) (.set 6 (v 11))
    (.call pDiv [v 11 +' k 1, k 2, v 1 +' k 2] 6 ;; .set 7 (v 7 +' k 1))

def h2q3sCapTail (pDiv : ℕ) : Stmt :=
  .ite (v 4 -' v 2 <' v 7 +' k 1) (.set 0 (v 9))
    (.set 12 (v 4 -' v 2 -' v 7) ;;
     .ite (v 1 +' k 2 <' v 12) (.set 12 (v 1 +' k 2)) .skip ;;
     .set 13 (k 1) ;; Stmt.for 5 (v 12) (.set 13 (v 13 *' k 2)) ;;
     .call pDiv [v 6 +' v 13 -' k 1, v 13, v 1 +' k 3 -' v 12] 0)

def h2q3sCapBody (pDiv : ℕ) : Stmt :=
  h2q3sCapPre ;; Stmt.for 5 (v 3) (h2q3sCapRound pDiv) ;; h2q3sCapTail pDiv

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A call of `div` as an `IMeets`. -/
theorem h2q3sDiv_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim) (hD : 1 ≤ D)
    (hP : P[pDiv]? = some h2q3sDivBody) (hN : N < D*2^m)
    (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word) :
    IMeets lim P pDiv (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r (40*(m+1))
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine ⟨_, hP, ?_⟩
  refine (h2q3sDiv_iends (P := P) (d := d+1) (σ := ⟨frame [(N : ℤ), (D : ℤ), (m : ℤ)], μ⟩)
    (r := r) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [frame]) (by simp [frame])
    (by simp [frame])).mono le_rfl ?_
  rintro σ1 r1 ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

theorem h2q3sCapPow_iends {σ : State} {r : Set ℤ} {b : ℕ} (hS : Std lim)
    (hw : (((2^b : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word)
    (l1 : σ.loc 1 = b) (l9 : σ.loc 9 = 1) :
    IEnds lim P d (Stmt.for 5 (v 1) (.set 9 (v 9 *' k 2))) σ r (12*b+6) fun σ' r' =>
      σ'.loc 9 = ((2^b : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → y ≠ 9 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 5) (hi := v 1)
    (fun j σ' r' => σ'.loc 1 = b ∧ σ'.loc 9 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 9 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) b 4
    ⟨by simpa using l1, by simpa using l9, fun y h5 h9 => by simp [Function.update_apply, h5],
      rfl, rfl⟩ ?_ ?_ ?_ hb (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a1, a9, af, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^b := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 9 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a9]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a1], ?_, fun y h5 h9 => ?_, by simpa using am, rfl⟩
    · simp [Expr.val, Op.eval, a9, pow_succ]
    · simp [Function.update_apply, h5, h9, af y h5 h9]
  · rintro σ' r' hc ⟨a1, a9, af, am, rfl⟩
    exact ⟨a9, af, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a1, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

theorem h2q3sCapPre_iends {σ : State} {r : Set ℤ} {b : ℕ} (hS : Std lim)
    (hw : (((2^(b+1) : ℕ)) : ℤ) ≤ lim.word) (hb : (b : ℤ) ≤ lim.word) (l1 : σ.loc 1 = b) :
    IEnds lim P d h2q3sCapPre σ r (12*b+20) fun σ' r' =>
      σ'.loc 9 = ((2^b : ℕ) : ℤ) ∧ σ'.loc 8 = ((2^(b+1) : ℕ) : ℤ) ∧ σ'.loc 6 = ((2^b : ℕ) : ℤ) ∧
      σ'.loc 7 = 0 ∧ (∀ y, y < 5 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have h5 : 2^b ≤ 2^(b+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hw0 : (((2^b : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
  unfold h2q3sCapPre
  refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (12*b+6) (h2q3sCapPow_iends (σ := ⟨Function.update σ.loc 9 1, σ.mem⟩) (r := r)
    hS hw0 hb (by simp [l1]) (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨c9, cf, cm, rfl⟩
  have h2w : ((2^(b+1) : ℕ) : ℤ) = ((2^b : ℕ) : ℤ) * 2 := by push_cast; ring
  have h2w' : ((2^b : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(b+1) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setAtThen' ((2^(b+1) : ℕ) : ℤ) ?_ (by simp [Expr.val, c9, h2w]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c9]
    refine ⟨trivial, by omega, ?_⟩
    rw [h2w', abs_of_nonneg (Int.natCast_nonneg _)]; exact hw
  refine IEnds.setAtThen' ((2^b : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, c9]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.set (by simp [Expr.Safe] <;> omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [c9], by simp, by simp, by simp, fun y hy => ?_, by simp [cm], rfl⟩
  simp [Function.update_apply, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 8 by omega,
    show y ≠ 9 by omega, cf y (by omega) (by omega)]

set_option maxHeartbeats 3200000 in
theorem h2q3sCapRound_iends {σ : State} {r : Set ℤ} {K b j X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hj : j < u) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a6 : σ.loc 6 = ((Greedy.powF K b j).1 : ℕ))
    (a7 : σ.loc 7 = ((Greedy.powF K b j).2 : ℕ)) (a8 : σ.loc 8 = ((2^(b+1) : ℕ) : ℤ)) :
    IEnds lim P d (h2q3sCapRound pDiv) σ r (80*b+280) fun σ' r' =>
      σ'.loc 6 = (((Greedy.powF K b (j+1)).1 : ℕ) : ℤ) ∧
      σ'.loc 7 = (((Greedy.powF K b (j+1)).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
      r' = r := by
  have h100 := hS.const_le
  obtain ⟨hM1, hM2⟩ := h2q3s_powF_bd K b hK j
  set M := (Greedy.powF K b j).1 with hMdef
  set E := (Greedy.powF K b j).2 with hEdef
  have hb2 : 2^(b+2) ≥ 1 := Nat.one_le_two_pow
  have hKw : K*2^(b+2)*2 ≤ 2^(b+3)*(K+2) := by
    have : 2^(b+3) = 2^(b+2)*2 := by ring
    rw [this]; nlinarith
  have hWw : ((2*(K*2^(b+2)) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by nlinarith [hKw] : 2*(K*2^(b+2)) ≤ 2^(b+3)*(K+2)+u)) hw
  have hbw : ((b+2 : ℕ) : ℤ) ≤ lim.word := by
    have h1 : b+2 < 2^(b+2) := Nat.lt_two_pow_self
    have h2 : 2^(b+2) ≤ 2^(b+3)*(K+2) := by
      have : 2^(b+3) = 2^(b+2)*2 := by ring
      rw [this]; nlinarith
    exact le_trans (by exact_mod_cast (by omega : b+2 ≤ 2^(b+3)*(K+2)+u)) hw
  have h4w : ((2*(2*2^(b+2)) : ℕ) : ℤ) ≤ lim.word := by
    have h3 : 2^(b+3) = 2^(b+2)*2 := by ring
    have h : 2*(2*2^(b+2)) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have hN : M*(K+1)+(K-1) < K*2^(b+2) := by
    obtain ⟨k0, rfl⟩ : ∃ k0, K = k0+1 := ⟨K-1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h4 : 2^(b+2) = 2^(b+1)*2 := by ring
    rw [h4]
    nlinarith
  have hNw : ((M*(K+1)+(K-1) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : ((M*(K+1)+(K-1) : ℕ) : ℤ) ≤ ((K*2^(b+2) : ℕ) : ℤ) := by exact_mod_cast hN.le
    have h2 : ((K*2^(b+2) : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
      exact_mod_cast (by omega : K*2^(b+2) ≤ 2*(K*2^(b+2)))
    exact h1.trans (h2.trans hWw)
  have hKw0 : (K : ℤ) ≤ lim.word := by
    have h2 : ((K : ℕ) : ℤ) ≤ ((2*(K*2^(b+2)) : ℕ) : ℤ) := by
      exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K ≤ 2*(K*2^(b+2)))
    exact h2.trans hWw
  have hbw2 : (b : ℤ) + 2 ≤ lim.word := by push_cast at hbw; exact hbw
  have hq2 : σ.loc 0 + 1 = ((K+1 : ℕ) : ℤ) := by rw [a0]; push_cast; ring
  have hq3 : σ.loc 0 - 1 = ((K-1 : ℕ) : ℤ) := by rw [a0]; push_cast [Nat.cast_sub hK]; ring
  have hq1 : σ.loc 6 * ((K+1 : ℕ) : ℤ) = ((M*(K+1) : ℕ) : ℤ) := by rw [a6]; push_cast; ring
  have hle1 : ((M*(K+1) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_right _ _
  have hle2 : ((K-1 : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hNw; exact_mod_cast Nat.le_add_left _ _
  have hle3 : ((K+1 : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWw
    exact_mod_cast (by nlinarith [Nat.one_le_two_pow (n := b+2)] : K+1 ≤ 2*(K*2^(b+2)))
  unfold h2q3sCapRound
  refine IEnds.setAtThen' ((M*(K+1)+(K-1) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_one, hq2, hq3, hq1]
    refine ⟨⟨trivial, ⟨trivial, by omega, ?_⟩, ?_⟩, ⟨trivial, by omega, ?_⟩, ?_⟩
    all_goals first
      | (rw [abs_of_nonneg (by positivity)]; assumption)
      | (rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; exact hNw)
  · simp only [Expr.val, Op.eval, Nat.cast_one, hq2, hq3, hq1]; push_cast; ring
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 10 ((M*(K+1)+(K-1) : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  have c0 : σ1.loc 0 = K := by simp [h1, a0]
  have c1 : σ1.loc 1 = b := by simp [h1, a1]
  have c6 : σ1.loc 6 = M := by simp [h1, a6]
  have c7 : σ1.loc 7 = E := by simp [h1, a7]
  have c8 : σ1.loc 8 = ((2^(b+1) : ℕ) : ℤ) := by simp [h1, a8]
  have c10 : σ1.loc 10 = ((M*(K+1)+(K-1) : ℕ) : ℤ) := by simp [h1]
  have hdiv := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ1.mem) (r := r)
    (N := M*(K+1)+(K-1)) (D := K) (m := b+2) hS hK hP hN hWw hbw
  have hstep := h2q3s_powF_step K b j hK
  rw [← hMdef, ← hEdef] at hstep
  refine IEnds.seq (40*b+127) (Q₁ := fun σ2 r2 =>
    σ2.loc 11 = (((M*(K+1)+(K-1))/K : ℕ) : ℤ) ∧ (∀ y, y ≠ 11 → σ2.loc y = σ1.loc y) ∧
      σ2.mem = σ1.mem ∧ r2 = r) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.call (x := 11) hdiv ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · trivial
      · trivial
      · simp only [Expr.Safe, Expr.val, Op.eval, c1]
        refine ⟨trivial, by omega, ?_⟩
        have : ((b : ℤ)) + ((2 : ℕ) : ℤ) = ((b+2 : ℕ) : ℤ) := by push_cast; ring
        rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, c0, c1, c10]
      push_cast; rfl
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r'' ⟨h1', h2', h3'⟩
      refine ⟨by simp [h1'], fun y hy => by simp [Function.update_apply, hy], by simpa using h2', h3'⟩
  · rintro σ2 r2 ⟨q2, k2, m2, rfl⟩
    have hfr : ∀ y, y ≠ 10 → y ≠ 11 → σ2.loc y = σ.loc y := by
      intro y h10 h11; rw [k2 y h11]; simp [h1, Function.update_apply, h10]
    have d6 : σ2.loc 6 = M := by rw [k2 6 (by omega), c6]
    have d7 : σ2.loc 7 = E := by rw [k2 7 (by omega), c7]
    have d8 : σ2.loc 8 = ((2^(b+1) : ℕ) : ℤ) := by rw [k2 8 (by omega), c8]
    have d0 : σ2.loc 0 = K := by rw [k2 0 (by omega), c0]
    have d1 : σ2.loc 1 = b := by rw [k2 1 (by omega), c1]
    have hpos : 1 ≤ M := le_trans Nat.one_le_two_pow hM1
    have hmp := h2q3s_mp_le M K hpos hK
    have hp2 : 2^(b+2) = 2^(b+1)*2 := by ring
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hc
      have hlt : (M*(K+1)+(K-1))/K < 2^(b+1) := by
        have := hc
        simp only [Cond.Holds, Expr.val, q2, d8] at this
        exact_mod_cast this
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      rw [hstep, if_neg (by omega)]
      refine ⟨by simp [Expr.val, q2], by simp [d7], fun y h6 h7 h10 h11 => ?_, by simp [m2, h1], rfl⟩
      simp [Function.update_apply, h6, hfr y h10 h11]
    · intro hc
      have hge : 2^(b+1) ≤ (M*(K+1)+(K-1))/K := by
        by_contra hn; apply hc
        simp only [Cond.Holds, Expr.val, q2, d8]
        exact_mod_cast (by omega : (M*(K+1)+(K-1))/K < 2^(b+1))
      have hN2 : (M*(K+1)+(K-1))/K + 1 < 2*2^(b+2) := by omega
      have hdiv2 := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ2.mem) (r := r2)
        (N := (M*(K+1)+(K-1))/K + 1) (D := 2) (m := b+2) hS (by omega) hP hN2 h4w hbw
      have hm' : (M*(K+1)+(K-1))/K ≤ 2*M := hmp
      refine IEnds.seq (40*b+129) (Q₁ := fun σ3 r3 =>
        σ3.loc 6 = ((((M*(K+1)+(K-1))/K+1)/2 : ℕ) : ℤ) ∧ (∀ y, y ≠ 6 → σ3.loc y = σ2.loc y) ∧
          σ3.mem = σ2.mem ∧ r3 = r2) ?_ ?_ (by simp only [Cond.cost, Expr.cost]; omega)
      · refine IEnds.call (x := 6) hdiv2 ?_ ?_ ?_ hd (by simp [Expr.cost]; omega) ?_
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl
          · simp only [Expr.Safe, Expr.val, Op.eval, q2, Nat.cast_one]
            refine ⟨trivial, by omega, ?_⟩
            have : (((M*(K+1)+(K-1))/K : ℕ) : ℤ) + 1 = ((((M*(K+1)+(K-1))/K + 1 : ℕ)) : ℤ) := by
              push_cast; ring
            rw [this, abs_of_nonneg (Int.natCast_nonneg _)]
            refine le_trans (by exact_mod_cast (by omega : (M*(K+1)+(K-1))/K + 1 ≤ 2*(2*2^(b+2)))) h4w
          · simp only [Expr.Safe]; omega
          · simp only [Expr.Safe, Expr.val, Op.eval, d1]
            refine ⟨trivial, by omega, ?_⟩
            have : ((b : ℤ)) + ((2 : ℕ) : ℤ) = ((b+2 : ℕ) : ℤ) := by push_cast; ring
            rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
        · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, q2, d1, Nat.cast_one]
          push_cast; rfl
        · intro e he
          simp only [List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
        · intro ret μ' r'' ⟨h1', h2', h3'⟩
          refine ⟨by simp [h1'], fun y hy => by simp [Function.update_apply, hy], by simpa using h2', h3'⟩
      · rintro σ3 r3 ⟨e6, k3, m3, rfl⟩
        have f7 : σ3.loc 7 = E := by rw [k3 7 (by omega), d7]
        refine IEnds.set (by
          have hEj := h2q3s_powF_e_le K b hK j
          have huw : (u : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : u ≤ 2^(b+3)*(K+2)+u)) hw
          simp only [Expr.Safe, Expr.val, Op.eval, f7, Nat.cast_one]
          refine ⟨trivial, by omega, ?_⟩
          rw [abs_le]; constructor <;> omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
        rw [hstep, if_pos hge]
        refine ⟨by simp [e6], by simp [Expr.val, f7], fun y h6 h7 h10 h11 => ?_, by simp [m3, m2, h1], rfl⟩
        simp [Function.update_apply, h6, h7, k3 y h6, hfr y h10 h11]

theorem h2q3sCapLoop_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a3 : σ.loc 3 = u)
    (a6 : σ.loc 6 = ((2^b : ℕ) : ℤ)) (a7 : σ.loc 7 = 0) (a8 : σ.loc 8 = ((2^(b+1) : ℕ) : ℤ)) :
    IEnds lim P d (Stmt.for 5 (v 3) (h2q3sCapRound pDiv)) σ r (u*(80*b+288)+6) fun σ' r' =>
      σ'.loc 6 = (((Greedy.powF K b u).1 : ℕ) : ℤ) ∧ σ'.loc 7 = (((Greedy.powF K b u).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have huw : (u : ℤ) ≤ lim.word := by
    have : ((u : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ) := by exact_mod_cast Nat.le_add_left _ _
    exact le_trans this hw
  refine IEnds.for (i := 5) (hi := v 3)
    (fun j σ' r' => σ'.loc 0 = K ∧ σ'.loc 1 = b ∧ σ'.loc 3 = u ∧ σ'.loc 8 = ((2^(b+1) : ℕ) : ℤ) ∧
      σ'.loc 6 = (((Greedy.powF K b j).1 : ℕ) : ℤ) ∧ σ'.loc 7 = (((Greedy.powF K b j).2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 6 → y ≠ 7 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r) u (80*b+280)
    ⟨by simpa using a0, by simpa using a1, by simpa using a3, by simpa using a8,
      by simpa [Greedy.powF] using a6, by simpa [Greedy.powF] using a7,
      fun y h5 h6 h7 h10 h11 => by simp [Function.update_apply, h5], rfl, rfl⟩ ?_ ?_ ?_ huw
    (le_of_eq (by simp only [Expr.cost]; ring))
  · rintro j σ' r' hj hc ⟨c0, c1, c3, c8, c6, c7, cf, cm, rfl⟩
    have key := h2q3sCapRound_iends (P := P) (d := d) (σ := σ') (r := r') (K := K) (b := b)
      (j := j) (X := X) (u := u) (t := t) (pDiv := pDiv) hS hK hj hP hd hw c0 c1 c6 c7 c8
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨d6, d7, df, dm, rfl⟩
    refine ⟨by rw [df 5 (by omega) (by omega) (by omega) (by omega)]; simpa using hc,
      by simp [df 0 (by omega) (by omega) (by omega) (by omega), c0],
      by simp [df 1 (by omega) (by omega) (by omega) (by omega), c1],
      by simp [df 3 (by omega) (by omega) (by omega) (by omega), c3],
      by simp [df 8 (by omega) (by omega) (by omega) (by omega), c8],
      by simpa using d6, by simpa using d7, fun y h5 h6 h7 h10 h11 => ?_, by simp [dm, cm], rfl⟩
    simp [Function.update_apply, h5, df y h6 h7 h10 h11, cf y h5 h6 h7 h10 h11]
  · rintro σ' r' hc ⟨c0, c1, c3, c8, c6, c7, cf, cm, rfl⟩
    exact ⟨c6, c7, cf, cm, rfl⟩
  · rintro j σ' r' hj hc ⟨c0, c1, c3, -, -, -, -, cm, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using c3, reads_reg rfl⟩

theorem h2q3sCapD_iends {σ : State} {r : Set ℤ} {s : ℕ} (hS : Std lim)
    (hw : (((2^s : ℕ)) : ℤ) ≤ lim.word) (hs : (s : ℤ) ≤ lim.word)
    (l12 : σ.loc 12 = s) (l13 : σ.loc 13 = 1) :
    IEnds lim P d (Stmt.for 5 (v 12) (.set 13 (v 13 *' k 2))) σ r (12*s+6) fun σ' r' =>
      σ'.loc 13 = ((2^s : ℕ) : ℤ) ∧ (∀ y, y ≠ 5 → y ≠ 13 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 5) (hi := v 12)
    (fun j σ' r' => σ'.loc 12 = s ∧ σ'.loc 13 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 5 → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) s 4
    ⟨by simpa using l12, by simpa using l13, fun y h5 h9 => by simp [Function.update_apply, h5],
      rfl, rfl⟩ ?_ ?_ ?_ hs (by simp [Expr.cost] <;> omega)
  · rintro j σ' r' hj hc ⟨a1, a9, af, am, rfl⟩
    have h5 : 2^(j+1) ≤ 2^s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5w : ((2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hw
    have hsafe : (v 13 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a9]
      refine ⟨trivial, by omega, ?_⟩
      have : ((2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a1], ?_, fun y h5 h9 => ?_, by simpa using am, rfl⟩
    · simp [Expr.val, Op.eval, a9, pow_succ]
    · simp [Function.update_apply, h5, h9, af y h5 h9]
  · rintro σ' r' hc ⟨a1, a9, af, am, rfl⟩
    exact ⟨a9, af, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a1, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a1, reads_reg rfl⟩

theorem h2q3sClamp_iends {σ : State} {r : Set ℤ} {b s : ℕ} (hS : Std lim)
    (hbw : (b : ℤ) + 3 ≤ lim.word) (l1 : σ.loc 1 = b) (l12 : σ.loc 12 = s) :
    IEnds lim P d (.ite (v 1 +' k 2 <' v 12) (.set 12 (v 1 +' k 2)) .skip) σ r 10 fun σ' r' =>
      σ'.loc 12 = ((min s (b+2) : ℕ) : ℤ) ∧ (∀ y, y ≠ 12 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hsafe : (v 1 +' k 2 <' v 12).Safe lim σ := by
    simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, l1]
    refine ⟨⟨trivial, by omega, ?_⟩, trivial⟩
    rw [abs_le]; constructor <;> omega
  refine IEnds.ite hsafe ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro hc
    have : b + 2 < s := by
      have := hc; simp [Cond.Holds, Expr.val, Op.eval, l1, l12] at this; exact_mod_cast this
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, l1]
      refine ⟨trivial, by omega, ?_⟩
      rw [abs_le]; constructor <;> omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [Expr.val, Op.eval, l1, min_eq_right this.le], fun y hy => ?_, rfl, rfl⟩
    simp [Function.update_apply, hy]
  · intro hc
    have : s ≤ b + 2 := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, Op.eval, l1, l12]
      exact_mod_cast (by omega : b + 2 < s)
    exact IEnds.skip ⟨by simp [l12, min_eq_left this], fun _ _ => rfl, rfl, rfl⟩

set_option maxHeartbeats 3200000 in
theorem h2q3sCapTail_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word) (hXt : ((X+t : ℕ) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a2 : σ.loc 2 = X) (a4 : σ.loc 4 = t)
    (a6 : σ.loc 6 = (((Greedy.powF K b u).1 : ℕ) : ℤ))
    (a7 : σ.loc 7 = (((Greedy.powF K b u).2 : ℕ) : ℤ)) (a9 : σ.loc 9 = ((2^b : ℕ) : ℤ)) :
    IEnds lim P d (h2q3sCapTail pDiv) σ r (60*b+200) fun σ' r' =>
      σ'.loc 0 = ((Greedy.capHat K b X u t : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  obtain ⟨hM1, hM2⟩ := h2q3s_powF_bd K b hK u
  have hEu := h2q3s_powF_e_le K b hK u
  set M := (Greedy.powF K b u).1 with hMdef
  set E := (Greedy.powF K b u).2 with hEdef
  have hXw : (X : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_right X t) hXt
  have htw : (t : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left t X) hXt
  have hb3 : 2^(b+3) = 2^(b+2)*2 := by ring
  have hb2 : 2^(b+2) = 2^(b+1)*2 := by ring
  have hb1 : 2^(b+1) = 2^b*2 := by ring
  have hp1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have h4w : ((2*2^(b+3) : ℕ) : ℤ) ≤ lim.word := by
    have h : 2*2^(b+3) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have h3w : ((2^(b+3) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
    2^(b+3) ≤ 2*2^(b+3))) h4w
  have hbw : (b : ℤ) + 3 ≤ lim.word := by
    have h1 : b+3 < 2^(b+3) := Nat.lt_two_pow_self
    have := le_trans (by exact_mod_cast h1.le : ((b+3 : ℕ) : ℤ) ≤ ((2^(b+3) : ℕ) : ℤ)) h3w
    push_cast at this; exact this
  unfold h2q3sCapTail
  have huw : (u : ℤ) + 1 ≤ lim.word := by
    have h : u + 1 ≤ 2^(b+3)*(K+2)+u := by nlinarith
    have := le_trans (by exact_mod_cast h : ((u+1 : ℕ) : ℤ) ≤ ((2^(b+3)*(K+2)+u : ℕ) : ℤ)) hw
    push_cast at this; exact this
  have hEw : (E : ℤ) + 1 ≤ lim.word := by
    have : (E : ℤ) ≤ u := by exact_mod_cast hEu
    omega
  have hcase : ((t : ℤ) - X < E + 1) ↔ t ≤ X + E := by omega
  refine IEnds.ite ?_ ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost] <;> omega)
  · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, a4, a2, a7, Nat.cast_one]
    refine ⟨⟨trivial, trivial, ?_⟩, trivial, by omega, ?_⟩
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
  · intro hc
    have hle : t ≤ X + E := by
      apply hcase.mp
      simpa [Cond.Holds, Expr.val, Op.eval, a4, a2, a7] using hc
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have hcap : Greedy.capHat K b X u t = 2^b := by unfold Greedy.capHat; rw [if_pos hle]
    exact ⟨by simp [Expr.val, a9, hcap], by simp, rfl⟩
  · intro hc
    have hnle : ¬ t ≤ X + E := by
      intro h; apply hc
      simpa [Cond.Holds, Expr.val, Op.eval, a4, a2, a7] using hcase.mpr h
    have hss : ((t - (X+E) : ℕ) : ℤ) = ((t : ℤ) - X) - E := by omega
    have hsw : (((t - (X+E) : ℕ)) : ℤ) ≤ lim.word := by rw [hss]; omega
    refine IEnds.setAtThen' (((t - (X+E) : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, a4, a2, a7]
      refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, a4, a2, a7]; omega
    obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 12 (((t - (X+E) : ℕ)) : ℤ),
      σ.mem⟩ := ⟨_, rfl⟩
    rw [← h1]
    have c1 : σ1.loc 1 = b := by simp [h1, a1]
    have c12 : σ1.loc 12 = ((t - (X+E) : ℕ) : ℤ) := by simp [h1]
    refine IEnds.seq 10 (h2q3sClamp_iends (σ := σ1) (r := r) (b := b) (s := t - (X+E)) hS hbw c1 c12)
      ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ2 r2 ⟨e12, k2, m2, rfl⟩
    refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost] <;> omega) ?_
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 13 1, σ2.mem⟩ := ⟨_, rfl⟩
    rw [← h3]
    set s' := min (t - (X+E)) (b+2) with hs'
    have hs'le : s' ≤ b+2 := min_le_right _ _
    have hs'1 : 1 ≤ s' := by omega
    have f12 : σ3.loc 12 = s' := by simp [h3, e12]
    have f13 : σ3.loc 13 = 1 := by simp [h3]
    have g0 : σ3.loc 0 = K := by simp [h3, k2 0 (by omega), h1, a0]
    have g1 : σ3.loc 1 = b := by simp [h3, k2 1 (by omega), c1]
    have g6 : σ3.loc 6 = M := by simp [h3, k2 6 (by omega), h1, a6]
    have h2s' : 2^s' ≤ 2^(b+2) := Nat.pow_le_pow_right (by norm_num) hs'le
    have hDw : ((2^s' : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : 2^s' ≤ 2^(b+3))) h3w
    have hs'w : (s' : ℤ) ≤ lim.word := by omega
    refine IEnds.seq (12*s'+6) (h2q3sCapD_iends (σ := σ3) (r := r2) hS hDw hs'w f12 f13) ?_
      (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ4 r4 ⟨i13, k4, m4, rfl⟩
    have i12 : σ4.loc 12 = s' := by rw [k4 12 (by omega) (by omega), f12]
    have i1 : σ4.loc 1 = b := by rw [k4 1 (by omega) (by omega), g1]
    have i6 : σ4.loc 6 = M := by rw [k4 6 (by omega) (by omega), g6]
    have hp2s : 1 ≤ 2^s' := Nat.one_le_two_pow
    have hDm : 2^s' * 2^(b+3-s') = 2^(b+3) := by rw [← pow_add]; congr 1; omega
    have hN : M + 2^s' - 1 < 2^s' * 2^(b+3-s') := by omega
    have hW2 : ((2*(2^s' * 2^(b+3-s')) : ℕ) : ℤ) ≤ lim.word := by rw [hDm]; exact h4w
    have hmw : ((b+3-s' : ℕ) : ℤ) ≤ lim.word := by
      have h1 : ((b+3-s' : ℕ) : ℤ) ≤ ((b+3 : ℕ) : ℤ) := by exact_mod_cast Nat.sub_le _ _
      push_cast at h1; omega
    have hdiv := h2q3sDiv_imeets (P := P) (d := d) (pDiv := pDiv) (μ := σ4.mem) (r := r4)
      (N := M + 2^s' - 1) (D := 2^s') (m := b+3-s') hS (Nat.one_le_two_pow) hP hN hW2 hmw
    have hMD : ((M + 2^s' - 1 : ℕ) : ℤ) = σ4.loc 6 + σ4.loc 13 - 1 := by
      rw [i6, i13]; push_cast [Nat.cast_sub (by omega : 1 ≤ M + 2^s')]; ring
    have hMDw : ((M + 2^s' : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (by exact_mod_cast (by omega : M + 2^s' ≤ 2*2^(b+3))) h4w
    have hcap := h2q3s_cap_eq K b X u t hK hnle
    rw [← hMdef, ← hEdef, ← hs'] at hcap
    refine IEnds.call (x := 0) hdiv ?_ ?_ ?_ hd (by simp only [Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [Expr.Safe, Expr.val, Op.eval, i6, i13, Nat.cast_one]
        refine ⟨⟨trivial, trivial, ?_⟩, by omega, ?_⟩
        · push_cast at hMDw; rw [abs_of_nonneg (by positivity)]; exact hMDw
        · have := hMD; rw [i6, i13] at this
          rw [← this, abs_of_nonneg (Int.natCast_nonneg _)]
          exact le_trans (by exact_mod_cast Nat.sub_le _ _) hMDw
      · trivial
      · simp only [Expr.Safe, Expr.val, Op.eval, i1, i12, Nat.cast_one]
        refine ⟨⟨trivial, by omega, ?_⟩, trivial, ?_⟩
        · rw [abs_le]; constructor <;> omega
        · rw [abs_le]; constructor <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, i6, i13, i1, i12, Nat.cast_one]
      push_cast [Nat.cast_sub (by omega : 1 ≤ M + 2^s'), Nat.cast_sub (by omega : s' ≤ b+3)]
      rfl
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r'' ⟨h1', h2', h3'⟩
      refine ⟨?_, ?_, h3'⟩
      · show Function.update σ4.loc 0 ret 0 = _
        rw [Function.update_self, h1', hcap]
      · simp [h2', m4, m2, h3, h1]


theorem h2q3sCapBody_iends {σ : State} {r : Set ℤ} {K b X u t pDiv : ℕ} (hS : Std lim)
    (hK : 1 ≤ K) (hP : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : (((2^(b+3)*(K+2)+u : ℕ)) : ℤ) ≤ lim.word) (hXt : ((X+t : ℕ) : ℤ) ≤ lim.word)
    (a0 : σ.loc 0 = K) (a1 : σ.loc 1 = b) (a2 : σ.loc 2 = X) (a3 : σ.loc 3 = u)
    (a4 : σ.loc 4 = t) :
    IEnds lim P d (h2q3sCapBody pDiv) σ r (400*((u+1)*(b+1))) fun σ' r' =>
      σ'.loc 0 = ((Greedy.capHat K b X u t : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hb3 : 2^(b+3) = 2^(b+1)*4 := by ring
  have hp1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have hb1 : 2^(b+1) = 2^b*2 := by ring
  have hw1 : (((2^(b+1) : ℕ)) : ℤ) ≤ lim.word := by
    have h : 2^(b+1) ≤ 2^(b+3)*(K+2)+u := by nlinarith
    exact le_trans (by exact_mod_cast h) hw
  have hbw : (b : ℤ) ≤ lim.word := by
    have h1 : b < 2^(b+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact le_trans (by exact_mod_cast h1.le) hw1
  have e1 : 400*((u+1)*(b+1)) = 400*(u*b)+400*u+400*b+400 := by ring
  have e2 : u*(80*b+288)+6 = 80*(u*b)+288*u+6 := by ring
  unfold h2q3sCapBody
  refine IEnds.seq (12*b+20) (h2q3sCapPre_iends (σ := σ) (r := r) hS hw1 hbw a1) ?_ (by omega)
  rintro σ1 r1 ⟨b9, b8, b6, b7, bf, bm, rfl⟩
  refine IEnds.seq (u*(80*b+288)+6) (h2q3sCapLoop_iends (σ := σ1) (r := r1) (K := K) (b := b)
    (X := X) (u := u) (t := t) hS hK hP hd hw (by rw [bf 0 (by omega), a0]) (by rw [bf 1 (by omega), a1])
    (by rw [bf 3 (by omega), a3]) b6 b7 b8) ?_ (by omega)
  rintro σ2 r2 ⟨c6, c7, cf, cm, rfl⟩
  refine (h2q3sCapTail_iends (σ := σ2) (r := r2) (K := K) (b := b) (X := X) (u := u) (t := t)
    hS hK hP hd hw hXt (by rw [cf 0 (by omega) (by omega) (by omega) (by omega) (by omega), bf 0 (by omega), a0])
    (by rw [cf 1 (by omega) (by omega) (by omega) (by omega) (by omega), bf 1 (by omega), a1])
    (by rw [cf 2 (by omega) (by omega) (by omega) (by omega) (by omega), bf 2 (by omega), a2])
    (by rw [cf 4 (by omega) (by omega) (by omega) (by omega) (by omega), bf 4 (by omega), a4])
    c6 c7 (by rw [cf 9 (by omega) (by omega) (by omega) (by omega) (by omega), b9])).mono (by omega) ?_
  rintro σ3 r3 ⟨d0, dm, rfl⟩
  exact ⟨d0, by rw [dm, cm, bm], rfl⟩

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
# H2 / Q3, samples P3 (`num`): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The part: `[covHat, capHat, div]`. -/
def h2q3sNumPart : H2Q3SPart 2 (fun A => ![A.covHat, A.capHat]) (fun _ _ => True)
    (H2Q3SNumSpec 400) where
  lib := fun A => [h2q3sCovBody (A.covHat+2), h2q3sCapBody (A.covHat+2), h2q3sDivBody]
  len := 3
  hlen := fun _ => rfl
  ent := fun i => i.val
  spec := by
    intro A P base hown hinst _ lim d K b u μ r hS hd hK hw
    have hcov : A.covHat = base := by simpa using hown 0
    have hcap : A.capHat = base + 1 := by simpa using hown 1
    have hP0 : P[base]? = some (h2q3sCovBody (base+2)) := by
      have := hinst 0 (by simp); rw [hcov] at this; simpa using this
    have hP1 : P[base+1]? = some (h2q3sCapBody (base+2)) := by
      have := hinst 1 (by simp); rw [hcov] at this; simpa using this
    have hP2 : P[base+2]? = some h2q3sDivBody := by
      have := hinst 2 (by simp); simpa using this
    have hd' : d < lim.depth := by omega
    simp only [hcov, hcap]
    refine ⟨?_, ?_⟩
    · refine ⟨_, hP0, ?_⟩
      refine (h2q3sCovBody_iends (P := P) (d := d) (σ := ⟨frame [(K : ℤ), (b : ℤ), (u : ℤ)], μ⟩)
        (r := r) (K := K) (b := b) (u := u) (pDiv := base+2) hS hK hP2 hd' hw (by simp [frame])
        (by simp [frame]) (by simp [frame])).mono (by nlinarith) ?_
      rintro σ' r' ⟨h0, hm, rfl⟩
      exact ⟨h0, hm, subset_rfl⟩
    · intro X t hXt
      refine ⟨_, hP1, ?_⟩
      refine (h2q3sCapBody_iends (P := P) (d := d) (σ := ⟨frame [(K : ℤ), (b : ℤ), (X : ℤ),
        (u : ℤ), (t : ℤ)], μ⟩) (r := r) (K := K) (b := b) (X := X) (u := u) (t := t)
        (pDiv := base+2) hS hK hP2 hd' hw hXt (by simp [frame]) (by simp [frame])
        (by simp [frame]) (by simp [frame]) (by simp [frame])).mono le_rfl ?_
      rintro σ' r' ⟨h0, hm, rfl⟩
      exact ⟨h0, hm, subset_rfl⟩

/-- (P3, M) The fixed-point terms. -/
theorem h2Q3S_p3_num_done : stub_pi% @h2Q3S_p3_num.stmt :=
  ⟨400, ⟨h2q3sNumPart⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the pure arithmetic

The counts of `UnitAct` as folds over `range (L+1)` of natural-number functions, and the size
bounds that keep every intermediate value in a word.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-! ## Shell data as functions on `ℕ` -/

/-- The size of shell `i` from the sizes. -/
def h2q3bSh (h L : ℕ) (Sz : ℕ → ℕ) (i : ℕ) : ℕ := if i < L then Sz (i+1) - Sz i else h - Sz L

/-- The profile as a function on `ℕ`. -/
def h2q3bRf {U : UnitSpec} (ρ : Fin (U.L+1) → ℕ) (i : ℕ) : ℕ :=
  if h : i < U.L+1 then ρ ⟨i, h⟩ else 0

/-- The owner additions as a function on `ℕ`. -/
def h2q3bWf {U : UnitSpec} (A : UnitAct U) (i : ℕ) : ℕ :=
  if h : i < U.L+1 then A.w ⟨i, h⟩ else 0

/-- Visible terms. -/
def h2q3bTP (j : ℕ) (Sh Rf : ℕ → ℕ) (i : ℕ) : ℕ := if j ≤ i then Sh i - Rf i else 0
def h2q3bTE (j : ℕ) (Sh Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ :=
  if j ≤ i then (Sh i - Rf i).choose (Wf i) else 1
def h2q3bTC (j : ℕ) (Sh Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ :=
  if j ≤ i then (Sh i).choose (Rf i + Wf i) else 1
def h2q3bTS (j : ℕ) (Rf Wf : ℕ → ℕ) (i : ℕ) : ℕ := if j ≤ i then Rf i + Wf i else 0

theorem h2q3bSh_shellSize (U : UnitSpec) (d : Fin (U.L+1)) :
    U.shellSize d = h2q3bSh U.h U.L U.sizes d.val := rfl

/-- The shells add up to `h`. -/
theorem h2q3bSh_sum (h L : ℕ) (Sz : ℕ → ℕ) (h0 : Sz 0 = 0) (hm : Monotone Sz) (hL : Sz L ≤ h) :
    ∑ i ∈ Finset.range (L+1), h2q3bSh h L Sz i = h := by
  have key : ∀ m, m ≤ L → ∑ i ∈ Finset.range m, h2q3bSh h L Sz i = Sz m := by
    intro m
    induction m with
    | zero => intro _; simp [h0]
    | succ m ih =>
      intro hm'
      rw [Finset.sum_range_succ, ih (by omega)]
      have : h2q3bSh h L Sz m = Sz (m+1) - Sz m := by unfold h2q3bSh; rw [if_pos (by omega)]
      rw [this]
      have := hm (show m ≤ m+1 by omega)
      omega
  rw [Finset.sum_range_succ, key L le_rfl]
  have : h2q3bSh h L Sz L = h - Sz L := by unfold h2q3bSh; rw [if_neg (lt_irrefl _)]
  rw [this]; omega

theorem h2q3bSh_le (h L : ℕ) (Sz : ℕ → ℕ) (h0 : Sz 0 = 0) (hm : Monotone Sz) (hL : Sz L ≤ h)
    (i : ℕ) (hi : i < L+1) : h2q3bSh h L Sz i ≤ h := by
  have hs := h2q3bSh_sum h L Sz h0 hm hL
  exact (Finset.single_le_sum (f := h2q3bSh h L Sz) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)).trans_eq hs

/-! ## The counts as folds -/

section Fold

variable {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ)

theorem h2q3b_wsum : A.wsum = ∑ i ∈ Finset.range (U.L+1), h2q3bWf A i := by
  unfold UnitAct.wsum
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bWf A i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [h2q3bWf, d.isLt]

theorem h2q3b_pout : A.pout ρ = ∑ i ∈ Finset.range (U.L+1),
    h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i := by
  unfold UnitAct.pout
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i)]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [h2q3bTP, h2q3bRf, d.isLt, h2q3bSh_shellSize]

theorem h2q3b_elig : A.eligCount ρ =
    (∏ i ∈ Finset.range (U.L+1), h2q3bTE A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ)
      (h2q3bWf A) i) * 4^(∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) := by
  unfold UnitAct.eligCount
  rw [h2q3b_wsum]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun i => h2q3bTE A.j (h2q3bSh U.h U.L U.sizes)
    (h2q3bRf ρ) (h2q3bWf A) i)]
  refine Finset.prod_congr rfl fun d _ => ?_
  simp [h2q3bTE, h2q3bRf, h2q3bWf, d.isLt, h2q3bSh_shellSize]

theorem h2q3b_above : A.aboveCount ρ =
    (∑ i ∈ Finset.range (U.L+1), h2q3bTP A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ) i).choose
      (∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) *
    4^(∑ i ∈ Finset.range (U.L+1), h2q3bWf A i) := by
  unfold UnitAct.aboveCount
  rw [h2q3b_wsum, h2q3b_pout]

theorem h2q3b_compat : A.compatCount ρ =
    (∏ i ∈ Finset.range (U.L+1), h2q3bTC A.j (h2q3bSh U.h U.L U.sizes) (h2q3bRf ρ)
      (h2q3bWf A) i) *
    4^(∑ i ∈ Finset.range (U.L+1), h2q3bTS A.j (h2q3bRf ρ) (h2q3bWf A) i) := by
  unfold UnitAct.compatCount
  congr 1
  · rw [← Fin.prod_univ_eq_prod_range (fun i => h2q3bTC A.j (h2q3bSh U.h U.L U.sizes)
      (h2q3bRf ρ) (h2q3bWf A) i)]
    refine Finset.prod_congr rfl fun d _ => ?_
    simp [h2q3bTC, h2q3bRf, h2q3bWf, d.isLt, h2q3bSh_shellSize]
  · congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3bTS A.j (h2q3bRf ρ) (h2q3bWf A) i)]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [h2q3bTS, h2q3bRf, h2q3bWf, d.isLt]


end Fold

/-! ## Bounds on the folds -/

section Bounds

variable (j L h : ℕ) (Sh Rf Wf : ℕ → ℕ)

theorem h2q3bTP_le (i : ℕ) : h2q3bTP j Sh Rf i ≤ Sh i := by
  unfold h2q3bTP; split_ifs <;> omega

theorem h2q3bTE_le (i : ℕ) : h2q3bTE j Sh Rf Wf i ≤ 2^(Sh i) := by
  unfold h2q3bTE
  split_ifs
  · exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · exact Nat.one_le_two_pow

theorem h2q3bTC_le (i : ℕ) : h2q3bTC j Sh Rf Wf i ≤ 2^(Sh i) := by
  unfold h2q3bTC
  split_ifs
  · exact Nat.choose_le_two_pow _ _
  · exact Nat.one_le_two_pow

theorem h2q3bSum_prefix (T : ℕ → ℕ) (m k : ℕ) (hk : k ≤ m) :
    ∑ i ∈ Finset.range k, T i ≤ ∑ i ∈ Finset.range m, T i :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hk)

/-- A prefix product of binomial terms is at most `2^h`. -/
theorem h2q3bProd_le (T : ℕ → ℕ) (hT : ∀ i, T i ≤ 2^(Sh i))
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h) (k : ℕ) (hk : k ≤ L+1) :
    ∏ i ∈ Finset.range k, T i ≤ 2^h := by
  calc ∏ i ∈ Finset.range k, T i ≤ ∏ i ∈ Finset.range k, 2^(Sh i) :=
        Finset.prod_le_prod' (fun i _ => hT i)
    _ = 2^(∑ i ∈ Finset.range k, Sh i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2^h := Nat.pow_le_pow_right (by norm_num) (hsum ▸ h2q3bSum_prefix Sh (L+1) k hk)

/-- A prefix sum of visible terms is at most `h`. -/
theorem h2q3bSumP_le (T : ℕ → ℕ) (hT : ∀ i, T i ≤ Sh i)
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h) (k : ℕ) (hk : k ≤ L+1) :
    ∑ i ∈ Finset.range k, T i ≤ h := by
  calc ∑ i ∈ Finset.range k, T i ≤ ∑ i ∈ Finset.range k, Sh i := Finset.sum_le_sum fun i _ => hT i
    _ ≤ h := hsum ▸ h2q3bSum_prefix Sh (L+1) k hk

/-- A nonzero product of binomials has every factor nonzero, so `w ≤ s - ρ` on visible shells. -/
theorem h2q3bTE_pos {i : ℕ} (hi : j ≤ i) (hne : h2q3bTE j Sh Rf Wf i ≠ 0) :
    Wf i ≤ Sh i - Rf i := by
  unfold h2q3bTE at hne
  rw [if_pos hi] at hne
  by_contra hlt
  exact hne (Nat.choose_eq_zero_of_lt (by omega))

theorem h2q3bTC_pos {i : ℕ} (hi : j ≤ i) (hne : h2q3bTC j Sh Rf Wf i ≠ 0) :
    Rf i + Wf i ≤ Sh i := by
  unfold h2q3bTC at hne
  rw [if_pos hi] at hne
  by_contra hlt
  exact hne (Nat.choose_eq_zero_of_lt (by omega))

/-- If the product of the `E` terms is nonzero, `Σ w ≤ h`. -/
theorem h2q3bWsum_le_of_E (hW0 : ∀ i, i < j → Wf i = 0)
    (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h)
    (hne : ∏ i ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf i ≠ 0) :
    ∑ i ∈ Finset.range (L+1), Wf i ≤ h := by
  have hall : ∀ i ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf i ≠ 0 := fun i hi h0 =>
    hne (Finset.prod_eq_zero hi h0)
  calc ∑ i ∈ Finset.range (L+1), Wf i ≤ ∑ i ∈ Finset.range (L+1), Sh i := by
        refine Finset.sum_le_sum fun i hi => ?_
        by_cases hij : j ≤ i
        · have := h2q3bTE_pos j Sh Rf Wf hij (hall i hi); omega
        · rw [hW0 i (by omega)]; exact Nat.zero_le _
    _ = h := hsum

theorem h2q3bSrw_le_of_C (hsum : ∑ i ∈ Finset.range (L+1), Sh i = h)
    (hne : ∏ i ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf i ≠ 0) :
    ∑ i ∈ Finset.range (L+1), h2q3bTS j Rf Wf i ≤ h := by
  have hall : ∀ i ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf i ≠ 0 := fun i hi h0 =>
    hne (Finset.prod_eq_zero hi h0)
  calc ∑ i ∈ Finset.range (L+1), h2q3bTS j Rf Wf i ≤ ∑ i ∈ Finset.range (L+1), Sh i := by
        refine Finset.sum_le_sum fun i hi => ?_
        unfold h2q3bTS
        split_ifs with hij
        · exact h2q3bTC_pos j Sh Rf Wf hij (hall i hi)
        · exact Nat.zero_le _
    _ = h := hsum

end Bounds

/-! ## Word bounds -/

/-- `n+1 ≤ 2^n`. -/
theorem h2q3b_succ_le_pow (n : ℕ) : n+1 ≤ 2^n := Nat.succ_le_of_lt Nat.lt_two_pow_self


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the shell aggregates

`agg(u)`: one loop over the shells `i ≤ L` of the context, with the per-shell loads and a mode
specific update of the accumulator (register 5).
Frame `[u, -, n, L, j, acc, i, ρ, w, s, a, t, h, sz]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The cells of the context that the aggregates read. -/
structure H2q3bData (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (u n h L j : ℕ)
    (Rf Wf Sz : ℕ → ℕ) : Prop where
  mn : μ u = n
  mh : μ (u+1) = h
  mL : μ (u+2) = L
  mj : μ (u+3) = j
  rn : ((u : ℕ) : ℤ) ∈ r
  rh : ((u+1 : ℕ) : ℤ) ∈ r
  rL : ((u+2 : ℕ) : ℤ) ∈ r
  rj : ((u+3 : ℕ) : ℤ) ∈ r
  cR : ∀ i ≤ L, μ (u+11+i) = Rf i ∧ ((u+11+i : ℕ) : ℤ) ∈ r
  cW : ∀ i ≤ L, μ (u+(L+12)+i) = Wf i ∧ ((u+(L+12)+i : ℕ) : ℤ) ∈ r
  cS : ∀ i ≤ L, μ (u+(L+(L+13))+i) = Sz i ∧ ((u+(L+(L+13))+i : ℕ) : ℤ) ∈ r
  sp : u+3*L+14 < lim.space
  bR : ∀ i ≤ L, Rf i ≤ n
  bW : ∀ i ≤ L, Wf i ≤ n
  s0 : Sz 0 = 0
  sm : Monotone Sz
  sL : Sz L ≤ h
  hn : h ≤ n
  nw : (n : ℤ) ≤ lim.word

theorem H2q3bData.mono {lim : Limits} {μ : ℕ → ℤ} {r r' : Set ℤ} {u n h L j : ℕ}
    {Rf Wf Sz : ℕ → ℕ} (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hr : r ⊆ r') :
    H2q3bData lim μ r' u n h L j Rf Wf Sz :=
  { hD with
    rn := hr hD.rn, rh := hr hD.rh, rL := hr hD.rL, rj := hr hD.rj,
    cR := fun i hi => ⟨(hD.cR i hi).1, hr (hD.cR i hi).2⟩,
    cW := fun i hi => ⟨(hD.cW i hi).1, hr (hD.cW i hi).2⟩,
    cS := fun i hi => ⟨(hD.cS i hi).1, hr (hD.cS i hi).2⟩ }

def h2q3bAggLoad : Stmt :=
  .set 7 (M ((v 0 +' k 11) +' v 6)) ;;
  .set 8 (M ((v 0 +' (v 3 +' k 12)) +' v 6)) ;;
  .set 13 (M ((v 0 +' (v 3 +' (v 3 +' k 13))) +' v 6)) ;;
  .ite (v 6 <' v 3) (.set 9 (M ((v 0 +' (v 3 +' (v 3 +' k 14))) +' v 6))) (.set 9 (v 12)) ;;
  .set 9 (v 9 -' v 13)

def h2q3bAggBody (init : ℕ) (Upd : Stmt) : Stmt :=
  .set 2 (M (v 0)) ;; .set 12 (M (v 0 +' k 1)) ;; .set 3 (M (v 0 +' k 2)) ;;
  .set 4 (M (v 0 +' k 3)) ;; .set 5 (k init) ;;
  Stmt.for 6 (v 3 +' k 1) (h2q3bAggLoad ;; Upd) ;;
  .set 0 (v 5)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := mem[a] ; s`. -/
theorem h2q3b_ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Gives lim ⟨frame l, μ⟩ A) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l x (μ A)), μ⟩ r (T-(a.cost+2)) Q) :
    IEnds lim P d (.set x (M a) ;; s) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.setToThen (μ A) (lp_load_gives ha hA rfl) (lp_load_reads (reads_reg hreg) ha.2 hr)
    (by simp [Expr.cost]; omega) ?_
  have e : T - ((M a).cost + 1) = T - (a.cost + 2) := by simp [Expr.cost]
  rw [e]; exact h

theorem h2q3b_ldTo {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x : ℕ} {a : Expr}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hreg : oracleNativeRegisterExpr a = true)
    (ha : a.Gives lim ⟨frame l, μ⟩ A) (hA : A < lim.space) (hr : (A : ℤ) ∈ r)
    (hT : a.cost + 2 ≤ T)
    (h : Q ⟨frame (setLocal l x (μ A)), μ⟩ r) :
    IEnds lim P d (.set x (M a)) ⟨frame l, μ⟩ r T Q :=
  IEnds.setTo (μ A) (lp_load_gives ha hA rfl) (lp_load_reads (reads_reg hreg) ha.2 hr)
    (by simp [Expr.cost] <;> omega) h

theorem h2q3bAggLoad_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j i : ℕ}
    {Rf Wf Sz : ℕ → ℕ} (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hi : i ≤ L)
    (l0 : frame l 0 = u) (l3 : frame l 3 = L) (l6 : frame l 6 = i) (l12 : frame l 12 = h) :
    IEnds lim P d h2q3bAggLoad ⟨frame l, μ⟩ r 200 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 7 = Rf i ∧ frame l' 8 = Wf i ∧
        frame l' 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) ∧
        (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x) ∧ r' = r := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  obtain ⟨mR, rR⟩ := hD.cR i hi
  obtain ⟨mW, rW⟩ := hD.cW i hi
  obtain ⟨mS, rS⟩ := hD.cS i hi
  unfold h2q3bAggLoad
  refine h2q3b_ldThen (l := l) (u+11+i) (by rfl) ⟨by lq_side [l0, l6], by lq_side [l0, l6]⟩
    (by omega) rR (by simp [Expr.cost]) ?_
  refine h2q3b_ldThen (u+(L+12)+i) (by rfl) ⟨by lq_side [l0, l3, l6], by lq_side [l0, l3, l6]⟩
    (by omega) rW (by simp [Expr.cost]) ?_
  refine h2q3b_ldThen (u+(L+(L+13))+i) (by rfl) ⟨by lq_side [l0, l3, l6], by lq_side [l0, l3, l6]⟩
    (by omega) rS (by simp [Expr.cost]) ?_
  rw [mR, mW, mS]
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = setLocal (setLocal (setLocal l 7 ((Rf i : ℕ) : ℤ)) 8 ((Wf i : ℕ) : ℤ))
    13 ((Sz i : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hl1]
  have f0 : frame l1 0 = u := by simpa [hl1, frame_setLocal_get, frame] using l0
  have f3 : frame l1 3 = L := by simpa [hl1, frame_setLocal_get, frame] using l3
  have f6 : frame l1 6 = i := by simpa [hl1, frame_setLocal_get, frame] using l6
  have f12 : frame l1 12 = h := by simpa [hl1, frame_setLocal_get, frame] using l12
  have f7 : frame l1 7 = Rf i := by simp [hl1, frame_setLocal_get, frame]
  have f8 : frame l1 8 = Wf i := by simp [hl1, frame_setLocal_get, frame]
  have f13 : frame l1 13 = Sz i := by simp [hl1, frame_setLocal_get, frame]
  have fo : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l1 x = frame l x := by
    intro x h7 h8 h9 h13; simp [hl1, frame_setLocal_get, frame, h7, h8, h13]
  have hSh : ((h2q3bSh h L Sz i : ℕ) : ℤ) = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) - Sz i := by
    unfold h2q3bSh
    have := hD.sm (show i ≤ i+1 by omega)
    have hl := hD.sL
    have hm2 : Sz i ≤ Sz L := hD.sm hi
    split_ifs with hlt
    · rw [Nat.cast_sub this]
    · have : i = L := by omega
      subst this; rw [Nat.cast_sub hl]
  have g3 : l1.getD 3 0 = L := f3
  have g6 : l1.getD 6 0 = i := f6
  refine IEnds.seq 70 (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      frame l' 9 = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) ∧ frame l' 13 = Sz i ∧
      frame l' 7 = Rf i ∧ frame l' 8 = Wf i ∧ frame l' 0 = u ∧
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x)) ?_ ?_ ?_
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, f6, f3]) ⟨reads_reg rfl, reads_reg rfl⟩
      (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost])
    · have hlt : i < L := by
        have : (i : ℤ) < L := by simpa only [Cond.Holds, Expr.val, frame, g6, g3] using hc
        exact_mod_cast this
      obtain ⟨mS1, rS1⟩ := hD.cS (i+1) (by omega)
      have ea : u+(L+(L+14))+i = u+(L+(L+13))+(i+1) := by omega
      refine h2q3b_ldTo (l := l1) (u+(L+(L+14))+i) (by rfl) ⟨by lq_side [f0, f3, f6], by lq_side [f0, f3, f6]⟩
        (by omega) (by rw [ea]; exact rS1) (by simp [Expr.cost]) ?_
      refine ⟨setLocal l1 9 (μ (u+(L+(L+14))+i)), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ea, mS1]; simp [frame_setLocal_get, frame, hlt]
      · simp [frame_setLocal_get, frame]; simpa [frame] using f13
      · simp [frame_setLocal_get, frame]; simpa [frame] using f7
      · simp [frame_setLocal_get, frame]; simpa [frame] using f8
      · simp [frame_setLocal_get, frame]; simpa [frame] using f0
      · intro x h7 h8 h9 h13; simp [frame_setLocal_get, frame, h9]; simpa [frame] using fo x h7 h8 h9 h13
    · have hge : ¬ i < L := by
        intro hlt; apply hc
        have : (i : ℤ) < L := by exact_mod_cast hlt
        simpa only [Cond.Holds, Expr.val, frame, g6, g3] using this
      refine IEnds.setTo (l := l1) (x := 9) (h : ℤ) ⟨by simp [Expr.Safe], by simpa [Expr.val, frame] using f12⟩ trivial (by simp [Expr.cost]) ?_
      refine ⟨setLocal l1 9 (h : ℤ), rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [frame_setLocal_get, frame, hge]
      · simp [frame_setLocal_get, frame]; simpa [frame] using f13
      · simp [frame_setLocal_get, frame]; simpa [frame] using f7
      · simp [frame_setLocal_get, frame]; simpa [frame] using f8
      · simp [frame_setLocal_get, frame]; simpa [frame] using f0
      · intro x h7 h8 h9 h13; simp [frame_setLocal_get, frame, h9]; simpa [frame] using fo x h7 h8 h9 h13
  · rintro σ' r' ⟨l', rfl, rfl, g9, g13, g7, g8, g0, go⟩
    have hnx : (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) ≤ n := by
      split_ifs with hlt
      · have := hD.sm (show i+1 ≤ L by omega)
        have : ((Sz (i+1) : ℕ) : ℤ) ≤ n := by exact_mod_cast (by have := hD.sL; have := hD.hn; omega)
        exact this
      · exact_mod_cast hD.hn
    have hsz : ((Sz i : ℕ) : ℤ) ≤ n := by
      have := hD.sm hi
      exact_mod_cast (by have := hD.sL; have := hD.hn; omega)
    have h9' : l'.getD 9 0 = (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) := g9
    have h13' : l'.getD 13 0 = (Sz i : ℤ) := g13
    have hnn : (0:ℤ) ≤ (if i < L then (Sz (i+1) : ℤ) else (h : ℤ)) := by split_ifs <;> positivity
    refine IEnds.setTo (l := l') (x := 9) ((h2q3bSh h L Sz i : ℕ) : ℤ)
      ⟨by simp only [Expr.Safe, Expr.val, Op.eval, frame, h9', h13']
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_le]; have := hD.nw; constructor <;> omega,
       by simp only [Expr.val, Op.eval, frame, h9', h13', hSh]⟩ ⟨trivial, trivial⟩
      (by simp [Expr.cost]) ?_
    refine ⟨setLocal l' 9 ((h2q3bSh h L Sz i : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
    · simpa [frame_setLocal_get, frame] using g7
    · simpa [frame_setLocal_get, frame] using g8
    · simp [frame_setLocal_get, frame]
    · intro x h7 h8 h9 h13
      simp [frame_setLocal_get, frame, h9]
      simpa [frame] using go x h7 h8 h9 h13
  · simp [Expr.cost] <;> omega

/-- The per-shell update of the accumulator (register 5). -/
def H2q3bUpdSpec (lim : Limits) (P : Program) (d : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (u n h L j : ℕ)
    (Rf Wf Sz : ℕ → ℕ) (Upd : Stmt) (TU : ℕ) (accs : ℕ → ℕ) : Prop :=
  ∀ i ≤ L, ∀ (l : List ℤ) (r' : Set ℤ), r ⊆ r' → frame l 0 = u → frame l 2 = n →
    frame l 3 = L → frame l 4 = j → frame l 5 = accs i → frame l 6 = i → frame l 7 = Rf i →
    frame l 8 = Wf i → frame l 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) → frame l 12 = h →
    IEnds lim P d Upd ⟨frame l, μ⟩ r' TU fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 5 = accs (i+1) ∧ (∀ x, x ≠ 5 → x ≠ 10 → x ≠ 11 → frame l' x = frame l x) ∧
      r' ⊆ r''

theorem h2q3bAgg_imeets {addr init TU u n h L j : ℕ} {Upd : Stmt} {accs : ℕ → ℕ}
    {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bAggBody init Upd))
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) (hacc0 : accs 0 = init) (hinit : init ≤ 1)
    (hUpd : H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz Upd TU accs) :
    IMeets lim P addr d [(u : ℤ)] μ r ((L+1)*(TU+250)+300)
      (fun ret μ' r' => ret = ((accs (L+1) : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  refine IMeets.of_body hP ?_
  unfold h2q3bAggBody
  have e0 : ([(u : ℤ)] : List ℤ).getD 0 0 = u := rfl
  refine h2q3b_ldThen (l := [(u : ℤ)]) (x := 2) u (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rn (by simp [Expr.cost]) ?_
  rw [hD.mn]
  refine h2q3b_ldThen (x := 12) (u+1) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rh (by simp [Expr.cost]) ?_
  rw [hD.mh]
  refine h2q3b_ldThen (x := 3) (u+2) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rL (by simp [Expr.cost]) ?_
  rw [hD.mL]
  refine h2q3b_ldThen (x := 4) (u+3) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rj (by simp [Expr.cost]) ?_
  rw [hD.mj]
  obtain ⟨l1, hl1⟩ : ∃ l1, l1 = setLocal (setLocal (setLocal (setLocal [(u : ℤ)] 2 (n : ℤ)) 12 (h : ℤ))
    3 (L : ℤ)) 4 (j : ℤ) := ⟨_, rfl⟩
  rw [← hl1]
  have f0 : frame l1 0 = u := by simp [hl1, frame_setLocal_get, frame]
  have f2 : frame l1 2 = n := by simp [hl1, frame_setLocal_get, frame]
  have f3 : frame l1 3 = L := by simp [hl1, frame_setLocal_get, frame]
  have f4 : frame l1 4 = j := by simp [hl1, frame_setLocal_get, frame]
  have f12 : frame l1 12 = h := by simp [hl1, frame_setLocal_get, frame]
  refine IEnds.setToThen (l := l1) (x := 5) (init : ℤ) ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  have hLw : ((L : ℤ) + 1) ≤ lim.word := by omega
  refine IEnds.seq ((L+1)*(TU+250)+100) (Q₁ := fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
    frame l' 5 = accs (L+1) ∧ r ⊆ r') ?_ ?_ ?_
  · refine IEnds.forFrame (l0 := setLocal l1 5 (init : ℤ)) (μ0 := μ) (r0 := r) (i := 6)
      (hi := v 3 +' k 1) (body := h2q3bAggLoad ;; Upd)
      (fun i l μ' r' => frame l 0 = u ∧ frame l 2 = n ∧ frame l 3 = L ∧ frame l 4 = j ∧
        frame l 12 = h ∧ frame l 5 = accs i ∧ μ' = μ ∧ r ⊆ r') (L+1) (TU+220)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, subset_rfl⟩ ?_ ?_ ?_ ?_ ?_
    · simp [frame_setLocal_get, frame]; simpa [frame] using f0
    · simp [frame_setLocal_get, frame]; simpa [frame] using f2
    · simp [frame_setLocal_get, frame]; simpa [frame] using f3
    · simp [frame_setLocal_get, frame]; simpa [frame] using f4
    · simp [frame_setLocal_get, frame]; simpa [frame] using f12
    · simp [frame_setLocal_get, frame, hacc0]
    · rintro i l μ' r' hi hc ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      rw [hμ]
      have hiL : i ≤ L := by omega
      refine IEnds.seq 200 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 7 = Rf i ∧
        frame l' 8 = Wf i ∧ frame l' 9 = ((h2q3bSh h L Sz i : ℕ) : ℤ) ∧
        (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 13 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ ?_
      · exact (h2q3bAggLoad_iends (P := P) (d := d) hS (hD.mono hr) hiL a0 a3 hc a12) |>.mono le_rfl (fun _ _ h => h)
      · rintro σ' r'' ⟨l', rfl, g7, g8, g9, go, rfl⟩
        have key := hUpd i hiL l' r'' hr (by rw [go 0 (by omega) (by omega) (by omega) (by omega)]; exact a0)
          (by rw [go 2 (by omega) (by omega) (by omega) (by omega)]; exact a2)
          (by rw [go 3 (by omega) (by omega) (by omega) (by omega)]; exact a3)
          (by rw [go 4 (by omega) (by omega) (by omega) (by omega)]; exact a4)
          (by rw [go 5 (by omega) (by omega) (by omega) (by omega)]; exact a5)
          (by rw [go 6 (by omega) (by omega) (by omega) (by omega)]; exact hc)
          g7 g8 g9
          (by rw [go 12 (by omega) (by omega) (by omega) (by omega)]; exact a12)
        refine key.mono (by omega) ?_
        rintro σ' r3 ⟨l'', rfl, b5, bo, hr'⟩
        have hch : ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 13 →
            frame l'' x = frame l x := fun x h5 h7 h8 h9 h10 h11 h13 =>
          (bo x h5 h10 h11).trans (go x h7 h8 h9 h13)
        have c6 : frame l'' 6 = i := by rw [hch 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hc
        refine ⟨l'', μ, rfl, c6, ?_, ?_, ?_, ?_, ?_, ?_, rfl, hr.trans hr'⟩
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a0
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a2
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a3
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a4
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using (hch 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a12
        · simp [frame_setLocal_get, frame] <;> simpa [frame] using b5
      · simp [Cond.cost, Expr.cost] <;> omega
    · rintro l μ' r' ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      exact ⟨l, by rw [hμ], a5, hr⟩
    · rintro j' l μ' r' hj ⟨a0, a2, a3, a4, a12, a5, hμ, hr⟩
      have e3 : l.getD 3 0 = L := a3
      refine ⟨?_, ?_, reads_reg rfl⟩
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_le]; push_cast; constructor <;> omega
      · simp only [Expr.val, Op.eval, frame, e3]; push_cast; ring
    · exact_mod_cast hLw
    · simp only [Expr.cost]; nlinarith
  · rintro σ' r' ⟨l', rfl, a5, hr⟩
    have e5 : l'.getD 5 0 = accs (L+1) := a5
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl, hr⟩
    simpa [Expr.val, frame] using a5
  · simp [Expr.cost] <;> omega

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
# H2 / Q3, samples P3b (`consts`): the accumulator updates of the aggregates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `a := (s - ρ)` truncated at `0`. -/
def h2q3bAComp : Stmt :=
  .set 10 (k 0) ;; .ite (v 7 <' v 9) (.set 10 (v 9 -' v 7)) .skip

def h2q3bUpd0 : Stmt := .set 5 (v 5 +' v 8)
def h2q3bUpd1 : Stmt :=
  .ite (v 6 <' v 4) .skip (h2q3bAComp ;; .set 5 (v 5 +' v 10))
def h2q3bUpd2 (pb : ℕ) : Stmt :=
  .ite (v 6 <' v 4) .skip (h2q3bAComp ;; .call pb [v 10, v 8] 11 ;; .set 5 (v 5 *' v 11))
def h2q3bUpd3 (pb : ℕ) : Stmt :=
  .ite (v 6 <' v 4) .skip (.call pb [v 9, v 7 +' v 8] 11 ;; .set 5 (v 5 *' v 11))
def h2q3bUpd4 : Stmt :=
  .ite (v 6 <' v 4) .skip (.set 5 (v 5 +' (v 7 +' v 8)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The guard `i < j`: skip, or run the body. -/
theorem h2q3bGuard_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {i j T : ℕ} {Body : Stmt}
    {Q : State → Set ℤ → Prop} (l4 : frame l 4 = j) (l6 : frame l 6 = i)
    (h1 : i < j → Q ⟨frame l, μ⟩ r)
    (h2 : j ≤ i → IEnds lim P d Body ⟨frame l, μ⟩ r (T-4) Q) (hT : 4 ≤ T) :
    IEnds lim P d (.ite (v 6 <' v 4) .skip Body) ⟨frame l, μ⟩ r T Q := by
  have e4 : l.getD 4 0 = j := l4
  have e6 : l.getD 6 0 = i := l6
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, e4, e6]) ⟨reads_reg rfl, reads_reg rfl⟩
    (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost]; omega)
  · have : i < j := by
      have : (i : ℤ) < j := by simpa only [Cond.Holds, Expr.val, frame, e4, e6] using hc
      exact_mod_cast this
    exact IEnds.skip (h1 this)
  · have : j ≤ i := by
      by_contra hn; apply hc
      have : (i : ℤ) < j := by exact_mod_cast (by omega : i < j)
      simpa only [Cond.Holds, Expr.val, frame, e4, e6] using this
    refine (h2 this).mono ?_ (fun _ _ h => h)
    simp [Cond.cost]

/-- `h2q3bAComp` computes `s - ρ` (truncated) into register 10. -/
theorem h2q3bAComp_iends {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {s ρ : ℕ} (hS : Std lim) (hs : (s : ℤ) ≤ lim.word)
    (l7 : frame l 7 = ρ) (l9 : frame l 9 = s) :
    IEnds lim P d h2q3bAComp ⟨frame l, μ⟩ r 40 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 10 = ((s - ρ : ℕ) : ℤ) ∧
        (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r' = r := by
  have h100 := hS.const_le
  have e7 : l[7]?.getD 0 = (ρ : ℤ) := by simpa [frame] using l7
  have e9 : l[9]?.getD 0 = (s : ℤ) := by simpa [frame] using l9
  have g7 : l.getD 7 0 = (ρ : ℤ) := l7
  have g9 : l.getD 9 0 = (s : ℤ) := l9
  unfold h2q3bAComp
  refine IEnds.setToThen (l := l) (x := 10) 0 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial
    (by simp [Expr.cost]) ?_
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame, frame_setLocal_get, e7, e9])
    ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost])
  · have hlt : ρ < s := by
      have : (ρ : ℤ) < s := by simpa [Cond.Holds, Expr.val, frame, frame_setLocal_get, e7, e9] using hc
      exact_mod_cast this
    refine IEnds.setTo (l := setLocal l 10 0) (x := 10) ((s - ρ : ℕ) : ℤ)
      ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, frame, frame_setLocal_get, e7, e9, abs_le]
      constructor <;> omega
    · simp [Expr.val, frame, frame_setLocal_get, e7, e9]; omega
    · refine ⟨setLocal (setLocal l 10 0) 10 ((s - ρ : ℕ) : ℤ), rfl, ?_, ?_, rfl⟩
      · simp [frame_setLocal_get, frame]
      · intro x hx; simp [frame_setLocal_get, frame, hx]
  · have hge : s ≤ ρ := by
      by_contra hn; apply hc
      have : (ρ : ℤ) < s := by exact_mod_cast (by omega : ρ < s)
      simpa [Cond.Holds, Expr.val, frame, frame_setLocal_get, e7, e9] using this
    refine IEnds.skip ⟨setLocal l 10 0, rfl, ?_, ?_, rfl⟩
    · simp [frame_setLocal_get, frame]; omega
    · intro x hx; simp [frame_setLocal_get, frame, hx]

theorem h2q3bSum_le_mul (f : ℕ → ℕ) (n : ℕ) : ∀ m, (∀ k < m, f k ≤ n) →
    ∑ k ∈ Finset.range m, f k ≤ m*n := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    rw [Finset.sum_range_succ, Nat.succ_mul]
    have := ih (fun k hk => h k (by omega))
    have := h m (by omega)
    omega

theorem h2q3bUpd0_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd0 30
      (fun i => ∑ k ∈ Finset.range i, Wf k) := by
  have h100 := hS.const_le
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hb : ∑ k ∈ Finset.range (i+1), Wf k ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul Wf n (i+1) (fun k hk => hD.bW k (by omega))
    nlinarith [Nat.zero_le n]
  have hbw : ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ∑ k ∈ Finset.range (i+1), Wf k ≤ 2*n*(L+1)+3)) hLn
  have e5 : l.getD 5 0 = ((∑ k ∈ Finset.range i, Wf k : ℕ) : ℤ) := a5
  have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
  have hv : ((∑ k ∈ Finset.range i, Wf k : ℕ) : ℤ) + (Wf i : ℤ) =
      ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]; push_cast; ring
  unfold h2q3bUpd0
  refine IEnds.setTo (l := l) (x := 5) ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
    ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e8, hv]
    refine ⟨trivial, trivial, ?_⟩
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
  · simp only [Expr.val, Op.eval, frame, e5, e8, hv]
  · refine ⟨setLocal l 5 ((∑ k ∈ Finset.range (i+1), Wf k : ℕ) : ℤ), rfl, ?_, ?_, subset_rfl⟩
    · simp [frame_setLocal_get, frame]
    · intro x hx _ _; simp [frame_setLocal_get, frame, hx]

theorem h2q3bUpd4_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd4 40
      (fun i => ∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k) := by
  have h100 := hS.const_le
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hterm : ∀ k < L+1, h2q3bTS j Rf Wf k ≤ 2*n := fun k hk => by
    unfold h2q3bTS; split_ifs
    · have := hD.bR k (by omega); have := hD.bW k (by omega); omega
    · omega
  have hb : ∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul (fun k => h2q3bTS j Rf Wf k) (2*n) (i+1) (fun k hk => hterm k (by omega))
    nlinarith [Nat.zero_le n]
  have hbw : ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : ∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k ≤ 2*n*(L+1)+3)) hLn
  have e5 : l.getD 5 0 = ((∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k : ℕ) : ℤ) := a5
  have e7 : l.getD 7 0 = (Rf i : ℤ) := a7
  have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
  unfold h2q3bUpd4
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTS j Rf Wf i = 0 := by unfold h2q3bTS; rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, this, Nat.add_zero]; exact a5
  · have hT : h2q3bTS j Rf Wf i = Rf i + Wf i := by unfold h2q3bTS; rw [if_pos hge]
    have hv : ((∑ k ∈ Finset.range i, h2q3bTS j Rf Wf k : ℕ) : ℤ) + ((Rf i : ℤ) + (Wf i : ℤ)) =
        ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ, hT]; push_cast; ring
    have hv2 : (Rf i : ℤ) + (Wf i : ℤ) ≤ lim.word := by
      have : Rf i + Wf i ≤ 2*n*(L+1)+3 := by
        have := hD.bR i hi; have := hD.bW i hi
        nlinarith [Nat.zero_le n, Nat.zero_le L]
      have h5 : ((Rf i + Wf i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hLn
      push_cast at h5; exact h5
    refine IEnds.setTo (l := l) (x := 5) ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ)
      ⟨?_, ?_⟩ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e7, e8, hv]
      refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [← hv] at hbw ⊢
        rw [abs_of_nonneg (by positivity)]; exact hbw
    · simp only [Expr.val, Op.eval, frame, e5, e7, e8, hv]
    · refine ⟨setLocal l 5 ((∑ k ∈ Finset.range (i+1), h2q3bTS j Rf Wf k : ℕ) : ℤ), rfl, ?_, ?_, subset_rfl⟩
      · simp [frame_setLocal_get, frame]
      · intro x hx _ _; simp [frame_setLocal_get, frame, hx]

theorem h2q3bUpd1_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz h2q3bUpd1 150
      (fun i => ∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hb : ∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k ≤ h :=
    h2q3bSumP_le L h (h2q3bSh h L Sz) _ (h2q3bTP_le j _ _) hsum (i+1) (by omega)
  have hbw : ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by have := hD.hn; omega : _ ≤ n)) hD.nw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have hsw : ((h2q3bSh h L Sz i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hshn) hD.nw
  unfold h2q3bUpd1
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTP j (h2q3bSh h L Sz) Rf i = 0 := by unfold h2q3bTP; rw [if_neg (by omega)]
    simp only [Finset.sum_range_succ, this, Nat.add_zero]; exact a5
  · have hT : h2q3bTP j (h2q3bSh h L Sz) Rf i = h2q3bSh h L Sz i - Rf i := by
      unfold h2q3bTP; rw [if_pos hge]
    refine IEnds.seq 40 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 10 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) ∧
      (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ (by omega)
    · exact h2q3bAComp_iends (P := P) (d := d) hS hsw a7 a9
    · rintro σ' r'' ⟨l', rfl, g10, go, rfl⟩
      have e5 : l'.getD 5 0 = ((∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) := by
        exact (go 5 (by omega)).trans a5
      have e10 : l'.getD 10 0 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) := g10
      have hv : ((∑ k ∈ Finset.range i, h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) +
          ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) =
          ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) := by
        rw [Finset.sum_range_succ, hT]; push_cast; ring
      refine IEnds.setTo (l := l') (x := 5)
        ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ⟨?_, ?_⟩
        ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e5, e10, hv]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hbw
      · simp only [Expr.val, Op.eval, frame, e5, e10, hv]
      · refine ⟨setLocal l' 5 ((∑ k ∈ Finset.range (i+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ),
          rfl, ?_, ?_, subset_rfl⟩
        · simp [frame_setLocal_get, frame]
        · intro x hx h10 h11
          simp [frame_setLocal_get, frame, hx]
          have := go x h10; simpa [frame] using this

theorem h2q3bUpd2_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j pb pDiv : ℕ} {Rf Wf Sz : ℕ → ℕ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) (hd1 : d+1 < lim.depth)
    (hPb : P[pb]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz (h2q3bUpd2 pb) (200*(n+1)^2+200)
      (fun i => ∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hprod : ∀ m ≤ L+1, ((∏ k ∈ Finset.range m, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ≤ lim.word := by
    intro m hm
    have h1 := h2q3bProd_le L h (h2q3bSh h L Sz) (h2q3bTE j (h2q3bSh h L Sz) Rf Wf)
      (h2q3bTE_le j (h2q3bSh h L Sz) Rf Wf) hsum m hm
    have h2 : 2^h ≤ 2*((n+1)*4^n) := by
      have : 2^h ≤ 4^n := by
        calc 2^h ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by have := hD.hn; omega)
          _ = 4^n := by rw [pow_mul]; norm_num
      have : 4^n ≤ (n+1)*4^n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact le_trans (by exact_mod_cast h1.trans h2) hw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have hsw : ((h2q3bSh h L Sz i : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hshn) hD.nw
  unfold h2q3bUpd2
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTE j (h2q3bSh h L Sz) Rf Wf i = 1 := by unfold h2q3bTE; rw [if_neg (by omega)]
    simp only [Finset.prod_range_succ, this, Nat.mul_one]; exact a5
  · have hT : h2q3bTE j (h2q3bSh h L Sz) Rf Wf i = (h2q3bSh h L Sz i - Rf i).choose (Wf i) := by
      unfold h2q3bTE; rw [if_pos hge]
    refine IEnds.seq 40 (Q₁ := fun σ' r'' => ∃ l', σ' = ⟨frame l', μ⟩ ∧
      frame l' 10 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) ∧
      (∀ x, x ≠ 10 → frame l' x = frame l x) ∧ r'' = r') ?_ ?_ (by omega)
    · exact h2q3bAComp_iends (P := P) (d := d) hS hsw a7 a9
    · rintro σ' r'' ⟨l', rfl, g10, go, rfl⟩
      have e5 : l'.getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) :=
        (go 5 (by omega)).trans a5
      have e8 : l'.getD 8 0 = (Wf i : ℤ) := (go 8 (by omega)).trans a8
      have e10 : l'.getD 10 0 = ((h2q3bSh h L Sz i - Rf i : ℕ) : ℤ) := g10
      have hab : h2q3bSh h L Sz i - Rf i ≤ n := by omega
      have hbin := h2q3bBinom_imeets (lim := lim) (P := P) (d := d+1) (μ := μ) (r := r'')
        (addr := pb) (pDiv := pDiv) (a := h2q3bSh h L Sz i - Rf i) (b := Wf i) (n := n) hS hPb hPd hd1
        hab hw
      refine IEnds.callToThen (l := l') (x := 11) hbin ⟨?_, ?_⟩ ?_ hd ?_ ?_
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> simp [Expr.Safe]
      · simp only [List.map_cons, List.map_nil, Expr.val, frame, e8, e10]
      · intro e he
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl <;> exact reads_reg rfl
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
        generalize 200*(n+1)^2 = B
        omega
      · rintro ret μ' r3 ⟨h1, h2, h3⟩
        subst h2 h3
        have f5 : frame (setLocal l' 11 ret) 5 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
          simpa [frame_setLocal_get, frame] using e5
        have f11 : frame (setLocal l' 11 ret) 11 = ret := by simp [frame_setLocal_get, frame]
        have g5 : (setLocal l' 11 ret).getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := f5
        have g11 : (setLocal l' 11 ret).getD 11 0 = ret := f11
        have hv : ((∏ k ∈ Finset.range i, h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) * ret =
            ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
          rw [h1, Finset.prod_range_succ, hT]; push_cast; ring
        refine IEnds.setTo (l := setLocal l' 11 ret) (x := 5)
          ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
          ⟨trivial, trivial⟩ (by simp [Expr.cost]; generalize 200*(n+1)^2 = B; omega) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, g5, g11, hv]
          refine ⟨trivial, trivial, ?_⟩
          rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hprod (i+1) (by omega)
        · simp only [Expr.val, Op.eval, frame, g5, g11, hv]
        · refine ⟨setLocal (setLocal l' 11 ret) 5 ((∏ k ∈ Finset.range (i+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ),
            rfl, ?_, ?_, subset_rfl⟩
          · simp [frame_setLocal_get, frame]
          · intro x hx h10 h11
            simp [frame_setLocal_get, frame, hx, h11]
            have := go x h10; simpa [frame] using this

theorem h2q3bUpd3_spec {μ : ℕ → ℤ} {r : Set ℤ} {u n h L j pb pDiv : ℕ} {Rf Wf Sz : ℕ → ℕ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d < lim.depth) (hd1 : d+1 < lim.depth)
    (hPb : P[pb]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody) :
    H2q3bUpdSpec lim P d μ r u n h L j Rf Wf Sz (h2q3bUpd3 pb) (200*(n+1)^2+200)
      (fun i => ∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k) := by
  have h100 := hS.const_le
  have hsum := h2q3bSh_sum h L Sz hD.s0 hD.sm hD.sL
  intro i hi l r' hr a0 a2 a3 a4 a5 a6 a7 a8 a9 a12
  have hprod : ∀ m ≤ L+1, ((∏ k ∈ Finset.range m, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ≤ lim.word := by
    intro m hm
    have h1 := h2q3bProd_le L h (h2q3bSh h L Sz) (h2q3bTC j (h2q3bSh h L Sz) Rf Wf)
      (h2q3bTC_le j (h2q3bSh h L Sz) Rf Wf) hsum m hm
    have h2 : 2^h ≤ 2*((n+1)*4^n) := by
      have : 2^h ≤ 4^n := by
        calc 2^h ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by have := hD.hn; omega)
          _ = 4^n := by rw [pow_mul]; norm_num
      have : 4^n ≤ (n+1)*4^n := Nat.le_mul_of_pos_left _ (by omega)
      omega
    exact le_trans (by exact_mod_cast h1.trans h2) hw
  have hshn : h2q3bSh h L Sz i ≤ n := by
    have := h2q3bSh_le h L Sz hD.s0 hD.sm hD.sL i (by omega); have := hD.hn; omega
  have h2n : ((2*n : ℕ) : ℤ) ≤ lim.word := by
    have : 2*n ≤ 2*((n+1)*4^n) := by
      have : n ≤ (n+1)*4^n := by nlinarith [Nat.one_le_pow n 4 (by norm_num)]
      omega
    exact le_trans (by exact_mod_cast this) hw
  unfold h2q3bUpd3
  refine h2q3bGuard_iends a4 a6 (fun hlt => ?_) (fun hge => ?_) (by omega)
  · refine ⟨l, rfl, ?_, fun _ _ _ _ => rfl, subset_rfl⟩
    have : h2q3bTC j (h2q3bSh h L Sz) Rf Wf i = 1 := by unfold h2q3bTC; rw [if_neg (by omega)]
    simp only [Finset.prod_range_succ, this, Nat.mul_one]; exact a5
  · have hT : h2q3bTC j (h2q3bSh h L Sz) Rf Wf i = (h2q3bSh h L Sz i).choose (Rf i + Wf i) := by
      unfold h2q3bTC; rw [if_pos hge]
    have e5 : l.getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := a5
    have e7 : l.getD 7 0 = (Rf i : ℤ) := a7
    have e8 : l.getD 8 0 = (Wf i : ℤ) := a8
    have e9 : l.getD 9 0 = ((h2q3bSh h L Sz i : ℕ) : ℤ) := a9
    have hbin := h2q3bBinom_imeets (lim := lim) (P := P) (d := d+1) (μ := μ) (r := r')
      (addr := pb) (pDiv := pDiv) (a := h2q3bSh h L Sz i) (b := Rf i + Wf i) (n := n) hS hPb hPd hd1
      hshn hw
    have hRW := hD.bR i hi
    have hWW := hD.bW i hi
    refine IEnds.callToThen (l := l) (x := 11) hbin ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl
      · simp [Expr.Safe]
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e7, e8]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_le]; push_cast at h2n; constructor <;> omega
    · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame, e7, e8, e9]
      push_cast; rfl
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl <;> exact reads_reg rfl
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
      generalize 200*(n+1)^2 = B
      omega
    · rintro ret μ' r3 ⟨h1, h2, h3⟩
      subst h2 h3
      have f5 : frame (setLocal l 11 ret) 5 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
        simpa [frame_setLocal_get, frame] using e5
      have f11 : frame (setLocal l 11 ret) 11 = ret := by simp [frame_setLocal_get, frame]
      have g5 : (setLocal l 11 ret).getD 5 0 = ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := f5
      have g11 : (setLocal l 11 ret).getD 11 0 = ret := f11
      have hv : ((∏ k ∈ Finset.range i, h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) * ret =
          ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) := by
        rw [h1, Finset.prod_range_succ, hT]; push_cast; ring
      refine IEnds.setTo (l := setLocal l 11 ret) (x := 5)
        ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ⟨?_, ?_⟩
        ⟨trivial, trivial⟩ (by simp [Expr.cost]; generalize 200*(n+1)^2 = B; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, g5, g11, hv]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hprod (i+1) (by omega)
      · simp only [Expr.val, Op.eval, frame, g5, g11, hv]
      · refine ⟨setLocal (setLocal l 11 ret) 5 ((∏ k ∈ Finset.range (i+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ),
          rfl, ?_, ?_, subset_rfl⟩
        · simp [frame_setLocal_get, frame]
        · intro x hx h10 h11
          simp [frame_setLocal_get, frame, hx, h11]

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
# H2 / Q3, samples P3b (`consts`): the size bounds of the final terms
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bNum_mul4 {a b h : ℕ} (ha : a ≤ 2^h) (hb : b ≤ h) : a*4^b ≤ 8^h := by
  have h1 : 4^b ≤ 4^h := Nat.pow_le_pow_right (by norm_num) hb
  have h2 : 8^h = 2^h*4^h := by rw [← mul_pow]; norm_num
  rw [h2]; exact Nat.mul_le_mul ha h1

theorem h2q3bNum_eight_le (h n : ℕ) (hn : h ≤ n) : 8^h ≤ 8^n := Nat.pow_le_pow_right (by norm_num) hn

/-- `8^n ≤ Λ · 2^(14n+10)`, the word bound. -/
theorem h2q3bNum_word8 (n L : ℕ) : 8^n ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [this]
  calc 2^(3*n) ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-- `Λ ≤ 2^((n+1)(L+8))`. -/
theorem h2q3bNum_lam_le (n L : ℕ) : (n+2)^(L+8) ≤ 2^((n+1)*(L+8)) := by
  have h1 : n+2 ≤ 2^(n+1) := by
    have := Nat.lt_two_pow_self (n := n+1); omega
  calc (n+2)^(L+8) ≤ (2^(n+1))^(L+8) := Nat.pow_le_pow_left h1 _
    _ = 2^((n+1)*(L+8)) := by rw [← pow_mul]

/-- The numerator of `tK`/`tR` is below `2^M`. -/
theorem h2q3bNum_num_lt (n L X : ℕ) (hX : X ≤ 2*8^n) :
    (n+2)^(L+8)*X < 2^((n+1)*(L+8)+3*n+2) := by
  have h1 := h2q3bNum_lam_le n L
  have h8 : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  have h2 : (n+2)^(L+8)*X ≤ 2^((n+1)*(L+8)) * (2*2^(3*n)) := by
    rw [h8] at hX; exact Nat.mul_le_mul h1 hX
  have h3 : 2^((n+1)*(L+8)) * (2*2^(3*n)) = 2^((n+1)*(L+8)+3*n+1) := by
    rw [pow_add, pow_add, pow_succ]; ring
  have h4 : 2^((n+1)*(L+8)+3*n+1) < 2^((n+1)*(L+8)+3*n+2) :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- `4·numerator ≤ word`. -/
theorem h2q3bNum_num4 (n L X : ℕ) (hX : X ≤ 2*8^n) :
    4*((n+2)^(L+8)*X) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h8 : 8^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [h8] at hX
  have : 4*X ≤ 2^(14*n+10) := by
    calc 4*X ≤ 4*(2*2^(3*n)) := by omega
      _ = 2^(3*n+3) := by rw [pow_add]; ring
      _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 4*((n+2)^(L+8)*X) = (n+2)^(L+8)*(4*X) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

/-- Word bound for dividing by `4n+2` with `m = 3n`. -/
theorem h2q3bNum_div3 (n L : ℕ) : 2*((4*n+2)*2^(3*n)) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : 4*n+2 ≤ 2^(2*n+3) := by
    have := Nat.lt_two_pow_self (n := n); have : 2^(2*n+3) = 8*2^(2*n) := by ring
    have h2 : n ≤ 2^(2*n) := le_trans (Nat.lt_two_pow_self (n := n)).le (Nat.pow_le_pow_right (by norm_num) (by omega))
    have := Nat.one_le_two_pow (n := 2*n)
    omega
  calc 2*((4*n+2)*2^(3*n)) ≤ 2*(2^(2*n+3)*2^(3*n)) := by
        have := Nat.mul_le_mul_right (2^(3*n)) h1; omega
    _ = 2^(5*n+4) := by rw [← pow_add, show 2*n+3+3*n = 5*n+3 by ring]; rw [pow_succ]; ring
    _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

/-- `3n < ` word, `2n(L+1)+3 ≤` word, `(n+1)4^n·2 ≤` word. -/
theorem h2q3bNum_binom (n L : ℕ) : 2*((n+1)*4^n) ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : n+1 ≤ 2^n := h2q3b_succ_le_pow n
  have h2 : 4^n = 2^(2*n) := by rw [pow_mul]; norm_num
  calc 2*((n+1)*4^n) ≤ 2*(2^n*2^(2*n)) := by
        have := Nat.mul_le_mul_right (4^n) h1; rw [h2] at this ⊢; omega
    _ = 2^(3*n+1) := by rw [← pow_add, pow_succ]; ring_nf
    _ ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 1*2^(14*n+10) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))

theorem h2q3bNum_lln (n L : ℕ) : 2*n*(L+1)+3 ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : L+1 ≤ (n+2)^(L+8) := by
    have a : L+1 < 2^(L+1) := Nat.lt_two_pow_self
    have b : 2^(L+1) ≤ (n+2)^(L+1) := Nat.pow_le_pow_left (by omega) _
    have c : (n+2)^(L+1) ≤ (n+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2 : 2*n+3 ≤ 2^(14*n+10) := by
    have := Nat.lt_two_pow_self (n := 14*n+10); omega
  calc 2*n*(L+1)+3 ≤ (2*n+3)*(L+1) := by nlinarith
    _ ≤ 2^(14*n+10)*(n+2)^(L+8) := Nat.mul_le_mul h2 h1
    _ = _ := mul_comm _ _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): size facts of the aggregates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bFacts {n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} (hs0 : Sz 0 = 0) (hsm : Monotone Sz)
    (hsL : Sz L ≤ h) (hhn : h ≤ n) (hbR : ∀ i ≤ L, Rf i ≤ n) (hbW : ∀ i ≤ L, Wf i ≤ n)
    (hW0 : ∀ i < j, Wf i = 0) :
    let Sh := h2q3bSh h L Sz
    let ws := ∑ k ∈ Finset.range (L+1), Wf k
    let po := ∑ k ∈ Finset.range (L+1), h2q3bTP j Sh Rf k
    let pe := ∏ k ∈ Finset.range (L+1), h2q3bTE j Sh Rf Wf k
    let pc := ∏ k ∈ Finset.range (L+1), h2q3bTC j Sh Rf Wf k
    let sr := ∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k
    ws ≤ 2*n*(L+1) ∧ sr ≤ 2*n*(L+1) ∧ po ≤ n ∧
    (pe = 0 ∨ ws ≤ n) ∧ (pc = 0 ∨ sr ≤ n) ∧
    pe*4^ws ≤ 8^n ∧ pc*4^sr ≤ 8^n ∧ (po.choose ws)*4^ws ≤ 8^n ∧
    (pe = 0 ∨ pe*4^ws ≤ 8^n) ∧ (pc = 0 ∨ pc*4^sr ≤ 8^n) ∧
    (po.choose ws = 0 ∨ (po.choose ws)*4^ws ≤ 8^n) := by
  intro Sh ws po pe pc sr
  have hsum := h2q3bSh_sum h L Sz hs0 hsm hsL
  have hws : ws ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul Wf n (L+1) (fun k hk => hbW k (by omega))
    exact le_trans this (by nlinarith [Nat.zero_le n])
  have hterm : ∀ k < L+1, h2q3bTS j Rf Wf k ≤ 2*n := fun k hk => by
    unfold h2q3bTS; split_ifs
    · have := hbR k (by omega); have := hbW k (by omega); omega
    · omega
  have hsr : sr ≤ 2*n*(L+1) := by
    have := h2q3bSum_le_mul (fun k => h2q3bTS j Rf Wf k) (2*n) (L+1) (fun k hk => hterm k (by omega))
    exact le_trans this (by nlinarith [Nat.zero_le n])
  have hpo : po ≤ h := h2q3bSumP_le L h Sh _ (h2q3bTP_le j Sh Rf) hsum (L+1) le_rfl
  have hpe2 : pe ≤ 2^h := h2q3bProd_le L h Sh _ (h2q3bTE_le j Sh Rf Wf) hsum (L+1) le_rfl
  have hpc2 : pc ≤ 2^h := h2q3bProd_le L h Sh _ (h2q3bTC_le j Sh Rf Wf) hsum (L+1) le_rfl
  have hpeW : pe = 0 ∨ ws ≤ h := by
    by_cases h0 : pe = 0
    · exact Or.inl h0
    · exact Or.inr (h2q3bWsum_le_of_E j L h Sh Rf Wf hW0 hsum h0)
  have hpcS : pc = 0 ∨ sr ≤ h := by
    by_cases h0 : pc = 0
    · exact Or.inl h0
    · exact Or.inr (h2q3bSrw_le_of_C j L h Sh Rf Wf hsum h0)
  have h8 : 8^h ≤ 8^n := h2q3bNum_eight_le h n hhn
  have hE : pe*4^ws ≤ 8^n := by
    rcases hpeW with h0 | h0
    · simp [h0]
    · exact (h2q3bNum_mul4 hpe2 h0).trans h8
  have hC : pc*4^sr ≤ 8^n := by
    rcases hpcS with h0 | h0
    · simp [h0]
    · exact (h2q3bNum_mul4 hpc2 h0).trans h8
  have hA : (po.choose ws)*4^ws ≤ 8^n := by
    by_cases hlt : po < ws
    · rw [Nat.choose_eq_zero_of_lt hlt]; simp
    · have h1 : po.choose ws ≤ 2^h := (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hpo)
      exact (h2q3bNum_mul4 h1 (by omega)).trans h8
  refine ⟨hws, hsr, hpo.trans hhn, ?_, ?_, hE, hC, hA, ?_, ?_, ?_⟩
  · rcases hpeW with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h0.trans hhn)
  · rcases hpcS with h0 | h0
    · exact Or.inl h0
    · exact Or.inr (h0.trans hhn)
  · exact Or.inr hE
  · exact Or.inr hC
  · exact Or.inr hA

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the tail of the main body

Stores `K`, `tK`, `tR` once `elig`, `above`, `compat`, `Λ` and `⌊elig/(4n+2)⌋` are in registers.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bTail (b : ℕ) : Stmt :=
  .ite (v 11 <' k 1) (.set 11 (k 1)) .skip ;;
  .store (v 0 +' k 8) (v 11) ;;
  .set 12 (k 1) ;;
  .ite (v 6 <' k 1) .skip (.call (b+2) [v 10 *' (v 9 +' v 6), v 6] 12 ;; .set 12 (v 12 +' k 1)) ;;
  .store (v 0 +' k 9) (v 12) ;;
  .set 13 (k 1) ;;
  .ite (v 6 <' k 1) .skip (.call (b+2) [v 10 *' (v 7 +' v 6), v 6] 13 ;; .set 13 (v 13 +' k 1)) ;;
  .store (v 0 +' k 10) (v 13)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3b_readsList {σ : State} {r : Set ℤ} {args : List Expr}
    (h : ∀ e ∈ args, oracleNativeRegisterExpr e = true) :
    ∀ e ∈ args, OracleNativeExpressionReads σ r e := fun e he => reads_reg (h e he)

theorem h2q3b_iteLt1 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T i : ℕ} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} (hs : |frame l i| ≤ lim.word) (hw : 1 ≤ lim.word)
    (h₁ : frame l i < 1 → IEnds lim P d s₁ ⟨frame l, μ⟩ r (T-4) Q)
    (h₂ : ¬ frame l i < 1 → IEnds lim P d s₂ ⟨frame l, μ⟩ r (T-4) Q) (hT : 4 ≤ T) :
    IEnds lim P d (.ite (v i <' k 1) s₁ s₂) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.ite ?_ ?_ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · simp [Cond.Safe, Expr.Safe, frame, abs_le] at hs ⊢
    exact hw
  · exact (condReads_reg (a := v i) (b := k 1) rfl rfl).1
  · simp [Cond.Holds, Expr.val, frame] at hc
    have := h₁ (by simpa [frame] using hc)
    simpa [Cond.cost, Expr.cost] using this
  · simp [Cond.Holds, Expr.val, frame] at hc
    have := h₂ (by simpa [frame] using hc)
    simpa [Cond.cost, Expr.cost] using this

theorem h2q3bTail_iends {b u n L el cp ab lam T : ℕ} {x1 x3 x4 x5 x8 : ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hd : d + 1 < lim.depth)
    (hP2 : P[b+2]? = some (h2q3bBdivBody (b+9))) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hsp : u + 10 < lim.space)
    (hWn : (n : ℤ) ≤ lim.word) 
    (hWel : (el : ℤ) ≤ lim.word) (hWcp : (cp : ℤ) ≤ lim.word) (hWab : (ab : ℤ) ≤ lim.word)
    (hWlam : (lam : ℤ) ≤ lim.word)
    (hWK : ((max 1 (el/(4*n+2)) : ℕ) : ℤ) ≤ lim.word)
    (hWq : ((el/(4*n+2) : ℕ) : ℤ) ≤ lim.word)
    (hN4 : ((4*(lam*(ab+el)) : ℕ) : ℤ) ≤ lim.word) (hN4' : ((4*(lam*(cp+el)) : ℕ) : ℤ) ≤ lim.word)
    (hWab' : ((ab+el : ℕ) : ℤ) ≤ lim.word) (hWcp' : ((cp+el : ℕ) : ℤ) ≤ lim.word)
    (hD2 : ((2*el : ℕ) : ℤ) ≤ lim.word) (M : ℕ)
    (hNM : lam*(ab+el) < 2^M) (hNM' : lam*(cp+el) < 2^M)
    (hT : 2*(100*(M+1)+100) + 400 ≤ T) :
    IEnds lim P d (h2q3bTail b)
      ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ),
        ((el/(4*n+2) : ℕ) : ℤ)], μ⟩ r T
      (fun σ' r' => σ'.mem = Function.update (Function.update (Function.update μ (u+8)
        ((max 1 (el/(4*n+2)) : ℕ) : ℤ)) (u+9) ((lam*(ab+el)/el + 1 : ℕ) : ℤ))
        (u+10) ((lam*(cp+el)/el + 1 : ℕ) : ℤ) ∧ r ⊆ r') := by
  have h100 := hS.const_le
  have hspW := hS.space_le
  unfold h2q3bTail
  generalize el/(4*n+2) = q at *
  refine IEnds.seq (T₁ := 8) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ),
    (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), ((max 1 q : ℕ) : ℤ)], μ⟩ ∧ r' = r) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le]; omega) (by omega) (fun hlt => ?_) (fun hlt => ?_)
      (by omega)
    · have hq0 : q = 0 := by simp [frame] at hlt; omega
      refine IEnds.setTo 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine ⟨?_, rfl⟩
      simp [setLocal, hq0]
    · have hq0 : 1 ≤ q := by simp [frame] at hlt; omega
      have hm : max 1 q = q := by omega
      refine IEnds.skip ⟨?_, rfl⟩
      simp [hm]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  generalize hK : max 1 q = K at *
  have e1 := hWab'; have e2 := hWcp'; push_cast at e1 e2
  have hspW' : (u:ℤ) + 10 < lim.word := by omega
  have hNab4 : 4*((lam:ℤ)*((ab:ℤ)+el)) ≤ lim.word := by have := hN4; push_cast at this; exact this
  have hNcp4 : 4*((lam:ℤ)*((cp:ℤ)+el)) ≤ lim.word := by have := hN4'; push_cast at this; exact this
  have hNab : (lam:ℤ)*((ab:ℤ)+el) ≤ lim.word := by
    have := hN4; push_cast at this
    have : 0 ≤ (lam:ℤ)*((ab:ℤ)+el) := by positivity
    omega
  have hNcp : (lam:ℤ)*((cp:ℤ)+el) ≤ lim.word := by
    have := hN4'; push_cast at this
    have : 0 ≤ (lam:ℤ)*((cp:ℤ)+el) := by positivity
    omega
  have hc12 : (K : ℤ) ≤ lim.word := by exact_mod_cast hWK
  -- store K
  refine IEnds.storeToThen (u+8) (K : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ),
    (lam : ℤ), (K : ℤ)]) 1 ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  simp only [setLocal, Expr.cost]
  refine IEnds.seq (T₁ := (100*(M+1)+100)+30) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), (K : ℤ), (((lam*(ab+el))/el+1 : ℕ):ℤ)], (Function.update μ (u+8) (K:ℤ))⟩ ∧ r' = (insert ((u+8:ℕ):ℤ) r)) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le] <;> omega) (by omega) (fun hlt => ?_) (fun hlt => ?_) (by omega)
    · have hel : el = 0 := by simp [frame] at hlt; omega
      subst hel
      refine IEnds.skip ⟨?_, rfl⟩
      simp
    · have hel : 1 ≤ el := by simp [frame] at hlt; omega
      refine IEnds.callToThen (x := 12) (h2q3bBdiv_imeets (d := d+1) (μ := _) (r := _) (addr := b+2)
        (pDiv := b+9) (N := (lam*(ab+el))) (D := el) (M := M) hS hP2 hP9 hd hel hNM hN4 hD2 |>.mono
        (T' := 100*(M+1)+100) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩ (h2q3b_readsList (by decide))
        (by omega) ?_ ?_
      · simp [Expr.Safe, frame, abs_le]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact hNab
      · simp [Expr.val, frame]
      · simp [Expr.cost] <;> omega
      rintro ret μ' r'' ⟨h1, h2, h3⟩
      subst h1 h2 h3
      simp only [setLocal]
      have hdv : (lam:ℤ)*((ab:ℤ)+el)/el ≤ (lam:ℤ)*((ab:ℤ)+el) := Int.ediv_le_self _ (by positivity)
      have hdv0 : 0 ≤ (lam:ℤ)*((ab:ℤ)+el)/el := Int.ediv_nonneg (by positivity) (by positivity)
      refine IEnds.setTo ((((lam*(ab+el))/el+1 : ℕ)) : ℤ) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
        by simp [Expr.val, frame]⟩ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨?_, rfl⟩
      simp only [setLocal]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  have hTKW : ((lam*(ab+el)/el+1 : ℕ) : ℤ) ≤ lim.word := by
    have h1 := Nat.div_le_self (lam*(ab+el)) el
    have h4 := hN4
    generalize lam*(ab+el) = N at h1 h4 ⊢
    have h6 : N/el+1 ≤ N+1 := by omega
    have h7 : ((N+1:ℕ):ℤ) ≤ lim.word := by push_cast at h4 ⊢; omega
    exact le_trans (by exact_mod_cast h6) h7
  generalize hTK : lam*(ab+el)/el+1 = TK at *
  refine IEnds.storeToThen (u+9) (TK : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setToThen (l := [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ),
    (lam : ℤ), (K : ℤ), (TK : ℤ)]) 1 ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩ (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  simp only [setLocal, Expr.cost]
  refine IEnds.seq (T₁ := (100*(M+1)+100)+30) (Q₁ := fun σ' r' => σ' = ⟨frame [(u : ℤ), x1, (n : ℤ), x3, x4, x5, (el : ℤ), (cp : ℤ), x8, (ab : ℤ), (lam : ℤ), (K : ℤ), (TK : ℤ), (((lam*(cp+el))/el+1 : ℕ):ℤ)], (Function.update (Function.update μ (u+8) (K:ℤ)) (u+9) (TK:ℤ))⟩ ∧ r' = (insert ((u+9:ℕ):ℤ) (insert ((u+8:ℕ):ℤ) r))) ?_ ?_ (by omega)
  · refine h2q3b_iteLt1 (by simp [frame, abs_le] <;> omega) (by omega) (fun hlt => ?_) (fun hlt => ?_) (by omega)
    · have hel : el = 0 := by simp [frame] at hlt; omega
      subst hel
      refine IEnds.skip ⟨?_, rfl⟩
      simp
    · have hel : 1 ≤ el := by simp [frame] at hlt; omega
      refine IEnds.callToThen (x := 13) (h2q3bBdiv_imeets (d := d+1) (μ := _) (r := _) (addr := b+2)
        (pDiv := b+9) (N := (lam*(cp+el))) (D := el) (M := M) hS hP2 hP9 hd hel hNM' hN4' hD2 |>.mono
        (T' := 100*(M+1)+100) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩ (h2q3b_readsList (by decide))
        (by omega) ?_ ?_
      · simp [Expr.Safe, frame, abs_le]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact hNcp
      · simp [Expr.val, frame]
      · simp [Expr.cost] <;> omega
      rintro ret μ' r'' ⟨h1, h2, h3⟩
      subst h1 h2 h3
      simp only [setLocal]
      have hdv : (lam:ℤ)*((cp:ℤ)+el)/el ≤ (lam:ℤ)*((cp:ℤ)+el) := Int.ediv_le_self _ (by positivity)
      have hdv0 : 0 ≤ (lam:ℤ)*((cp:ℤ)+el)/el := Int.ediv_nonneg (by positivity) (by positivity)
      refine IEnds.setTo ((((lam*(cp+el))/el+1 : ℕ)) : ℤ) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
        by simp [Expr.val, frame]⟩ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨?_, rfl⟩
      simp only [setLocal]
  rintro σ' r' ⟨rfl, h2⟩
  rw [h2]
  have hTRW : ((lam*(cp+el)/el+1 : ℕ) : ℤ) ≤ lim.word := by
    have h1 := Nat.div_le_self (lam*(cp+el)) el
    have h4 := hN4'
    generalize lam*(cp+el) = N at h1 h4 ⊢
    have h6 : N/el+1 ≤ N+1 := by omega
    have h7 : ((N+1:ℕ):ℤ) ≤ lim.word := by push_cast at h4 ⊢; omega
    exact le_trans (by exact_mod_cast h6) h7
  generalize hTR : lam*(cp+el)/el+1 = TR at *
  refine IEnds.storeTo (u+10) (TR : ℤ) ⟨⟨by simp [Expr.Safe, frame, abs_le] <;> omega,
    by simp [Expr.val, frame]⟩, ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩,
    by omega⟩ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨rfl, ?_⟩
  intro z hz
  simp [hz]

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
# H2 / Q3, samples P3b (`consts`): the main body

Frame `[u, sc, n, L, Σw, pout, ∏E, ∏C, Σ(ρ+w), C(pout,Σw), Λ, K, tK, tR]`.
Library layout from `b`: `main, binom, bdiv, pwm, aggW, aggP, aggE, aggC, aggS, div`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bMainBody (b : ℕ) : Stmt :=
  .set 2 (M (v 0)) ;; .set 3 (M (v 0 +' k 2)) ;;
  .call (b+4) [v 0] 4 ;; .call (b+5) [v 0] 5 ;; .call (b+6) [v 0] 6 ;;
  .call (b+7) [v 0] 7 ;; .call (b+8) [v 0] 8 ;;
  .call (b+3) [v 6, k 4, v 4] 6 ;; .call (b+3) [v 7, k 4, v 8] 7 ;;
  .call (b+1) [v 5, v 4] 9 ;; .call (b+3) [v 9, k 4, v 4] 9 ;;
  .call (b+3) [k 1, v 2 +' k 2, v 3 +' k 8] 10 ;;
  .call (b+9) [v 6, v 2 *' k 4 +' k 2, v 2 *' k 3] 11 ;;
  h2q3bTail b

/-- The five aggregates. -/
def h2q3bAggW : Stmt := h2q3bAggBody 0 h2q3bUpd0
def h2q3bAggP : Stmt := h2q3bAggBody 0 h2q3bUpd1
def h2q3bAggE (b : ℕ) : Stmt := h2q3bAggBody 1 (h2q3bUpd2 (b+1))
def h2q3bAggC (b : ℕ) : Stmt := h2q3bAggBody 1 (h2q3bUpd3 (b+1))
def h2q3bAggS : Stmt := h2q3bAggBody 0 h2q3bUpd4

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The five aggregates as `IMeets`, for every larger live set. -/
theorem h2q3bAggs {b u n h L j : ℕ} {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word)
    (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) (hd : d+1 < lim.depth) (hd1 : d+2 < lim.depth)
    (hP1 : P[b+1]? = some (h2q3bBinomBody (b+9))) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hP4 : P[b+4]? = some h2q3bAggW) (hP5 : P[b+5]? = some h2q3bAggP)
    (hP6 : P[b+6]? = some (h2q3bAggE b)) (hP7 : P[b+7]? = some (h2q3bAggC b))
    (hP8 : P[b+8]? = some h2q3bAggS) (r' : Set ℤ) (hr : r ⊆ r') :
    IMeets lim P (b+4) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), Wf k : ℕ) : ℤ) ∧ μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+5) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+6) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+7) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') ∧
    IMeets lim P (b+8) (d+1) [(u : ℤ)] μ r' ((L+1)*(200*(n+1)^2+450)+300)
      (fun ret μ' r'' => ret = ((∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k : ℕ) : ℤ) ∧
        μ' = μ ∧ r' ⊆ r'') := by
  have hD' := hD.mono hr
  have hc : (1:ℕ) ≤ 1 := le_rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (h2q3bAgg_imeets (d := d+1) hS hP4 hD' (by simp) (by omega)
      (h2q3bUpd0_spec hS hD' hLn)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP5 hD' (by simp) (by omega)
      (h2q3bUpd1_spec hS hD')).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP6 hD' (by simp) (by omega)
      (h2q3bUpd2_spec (pb := b+1) (pDiv := b+9) hS hD' hw hd hd1 hP1 hP9)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP7 hD' (by simp) (by omega)
      (h2q3bUpd3_spec (pb := b+1) (pDiv := b+9) hS hD' hw hd hd1 hP1 hP9)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]
  · refine (h2q3bAgg_imeets (d := d+1) hS hP8 hD' (by simp) (by omega)
      (h2q3bUpd4_spec hS hD' hLn)).mono ?_ (fun _ _ _ h => h)
    nlinarith [Nat.zero_le L, Nat.zero_le n]

/-- The eligible count as machine arithmetic. -/
def h2q3bEl (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k) * 4^(∑ k ∈ Finset.range (L+1), Wf k)

def h2q3bAb (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k).choose
    (∑ k ∈ Finset.range (L+1), Wf k) * 4^(∑ k ∈ Finset.range (L+1), Wf k)

def h2q3bCp (j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k) *
    4^(∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k)

/-- The three results. -/
def h2q3bKv (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  max 1 (h2q3bEl j L h Sz Rf Wf / (4*n+2))
def h2q3bTK (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (n+2)^(L+8) * (h2q3bAb j L h Sz Rf Wf + h2q3bEl j L h Sz Rf Wf) / h2q3bEl j L h Sz Rf Wf + 1
def h2q3bTR (n j L h : ℕ) (Sz Rf Wf : ℕ → ℕ) : ℕ :=
  (n+2)^(L+8) * (h2q3bCp j L h Sz Rf Wf + h2q3bEl j L h Sz Rf Wf) / h2q3bEl j L h Sz Rf Wf + 1

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3b_hx {x y N : ℕ} {W : ℤ} (h : x = 0 ∨ y ≤ N) (hN : (N : ℤ) ≤ W) :
    x = 0 ∨ (y : ℤ) ≤ W := h.imp id fun h => le_trans (by exact_mod_cast h) hN

theorem h2q3b_divN {el n : ℕ} (h : el ≤ 8^n) : el < (4*n+2)*2^(3*n) := by
  have h8 : (8:ℕ)^n = 2^(3*n) := by rw [pow_mul]; norm_num
  have := Nat.one_le_two_pow (n := 3*n)
  rw [h8] at h
  have h2 : 2^(3*n) < (4*n+2)*2^(3*n) := by
    have : 1*2^(3*n) < (4*n+2)*2^(3*n) := Nat.mul_lt_mul_of_pos_right (by omega) this
    simpa using this
  omega

theorem h2q3b_n3_le (n : ℕ) : 3*n ≤ 2*((4*n+2)*2^(3*n)) := by
  have h1 : 3*n ≤ 2^(3*n) := (Nat.lt_two_pow_self (n := 3*n)).le
  have h2 : 2^(3*n) ≤ (4*n+2)*2^(3*n) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem h2q3b_Tarith {n L T Tg Tp Tb Td Tq : ℕ}
    (hTq : Tq = 100*((n+1)*(L+8)+3*n+2+1)+100)
    (hT : 5*Tg + 4*Tp + Tb + Td + 2*Tq + 1000 ≤ T) :
    2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) + 400 ≤ T - (5*Tg + 4*Tp + Tb + Td + 400) := by
  apply Nat.le_sub_of_add_le
  have : 2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) = 2*Tq := by rw [hTq]
  rw [this]; clear this hTq
  linarith

theorem h2q3b_two8 (n : ℕ) : 2*8^n ≤ 2*((4*n+2)*2^(3*n)) := by
  have h8 : (8:ℕ)^n = 2^(3*n) := by rw [pow_mul]; norm_num
  rw [h8]
  have := Nat.le_mul_of_pos_left (2^(3*n)) (show 0 < 4*n+2 by omega)
  omega

theorem h2q3b_n4_le (n : ℕ) : 4*n+2 ≤ 2*((4*n+2)*2^(3*n)) := by
  have h2 : 1 ≤ 2^(3*n) := Nat.one_le_two_pow
  nlinarith

theorem h2q3bMain_iends {b u sc n h L j T : ℕ} {Rf Wf Sz : ℕ → ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hD : H2q3bData lim μ r u n h L j Rf Wf Sz)
    (hW0 : ∀ i < j, Wf i = 0)
    (hword : (((n+2)^(L+8)*2^(14*n+10) : ℕ) : ℤ) ≤ lim.word) (hdep : d+3 ≤ lim.depth)
    (hP1 : P[b+1]? = some (h2q3bBinomBody (b+9))) (hP2 : P[b+2]? = some (h2q3bBdivBody (b+9)))
    (hP3 : P[b+3]? = some h2q3bPwmBody) (hP9 : P[b+9]? = some h2q3sDivBody)
    (hP4 : P[b+4]? = some h2q3bAggW) (hP5 : P[b+5]? = some h2q3bAggP)
    (hP6 : P[b+6]? = some (h2q3bAggE b)) (hP7 : P[b+7]? = some (h2q3bAggC b))
    (hP8 : P[b+8]? = some h2q3bAggS)
    (hT : 5*((L+1)*(200*(n+1)^2+450)+300) + 4*(14*(2*n*(L+1)+L+11)+14) + (200*(n+1)^2+40) +
      40*(3*n+1) + 2*(100*((n+1)*(L+8)+3*n+2+1)+100) + 1000 ≤ T) :
    IEnds lim P d (h2q3bMainBody b) ⟨frame [(u : ℤ), (sc : ℤ)], μ⟩ r T fun σ' r' =>
      σ'.mem = Function.update (Function.update (Function.update μ (u+8)
        ((h2q3bKv n j L h Sz Rf Wf : ℕ) : ℤ)) (u+9) ((h2q3bTK n j L h Sz Rf Wf : ℕ) : ℤ))
        (u+10) ((h2q3bTR n j L h Sz Rf Wf : ℕ) : ℤ) ∧ r ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hsp := hD.sp
  have hLn' := h2q3bNum_lln n L
  have hbin' := h2q3bNum_binom n L
  have hLn : ((2*n*(L+1)+3 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hLn') hword
  have hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbin') hword
  have hag := fun r' (hr' : r ⊆ r') => h2q3bAggs (d := d) (b := b) hS hD hLn hw (by omega) (by omega)
    hP1 hP9 hP4 hP5 hP6 hP7 hP8 r' hr'
  have hf := h2q3bFacts (n := n) (h := h) (L := L) (j := j) (Rf := Rf) (Wf := Wf) (Sz := Sz)
    hD.s0 hD.sm hD.sL hD.hn (fun i hi => hD.bR i hi) (fun i hi => hD.bW i hi) hW0
  simp only at hf
  obtain ⟨hws, hsr, hpo, hpeW, hpcS, hE, hC, hA, hE', hC', hA'⟩ := hf
  simp only [h2q3bKv, h2q3bTK, h2q3bTR, h2q3bEl, h2q3bAb, h2q3bCp]
  generalize hwsd : ∑ k ∈ Finset.range (L+1), Wf k = ws at *
  generalize hpod : ∑ k ∈ Finset.range (L+1), h2q3bTP j (h2q3bSh h L Sz) Rf k = po at *
  generalize hped : ∏ k ∈ Finset.range (L+1), h2q3bTE j (h2q3bSh h L Sz) Rf Wf k = pe at *
  generalize hpcd : ∏ k ∈ Finset.range (L+1), h2q3bTC j (h2q3bSh h L Sz) Rf Wf k = pc at *
  generalize hsrd : ∑ k ∈ Finset.range (L+1), h2q3bTS j Rf Wf k = sr at *
  obtain ⟨Tg, hTg⟩ : ∃ Tg, Tg = (L+1)*(200*(n+1)^2+450)+300 := ⟨_, rfl⟩
  obtain ⟨Tp, hTp⟩ : ∃ Tp, Tp = 14*(2*n*(L+1)+L+11)+14 := ⟨_, rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb, Tb = 200*(n+1)^2+40 := ⟨_, rfl⟩
  obtain ⟨Td, hTd⟩ : ∃ Td, Td = 40*(3*n+1) := ⟨_, rfl⟩
  obtain ⟨Tq, hTq⟩ : ∃ Tq, Tq = 100*((n+1)*(L+8)+3*n+2+1)+100 := ⟨_, rfl⟩
  rw [← hTg, ← hTp, ← hTb, ← hTd, ← hTq] at hT
  have hnW : (n : ℤ) ≤ lim.word := hD.nw
  have hd0 : d < lim.depth := by omega
  unfold h2q3bMainBody
  refine h2q3b_ldThen (l := [(u : ℤ), (sc : ℤ)]) (x := 2) u (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rn (by simp [Expr.cost] <;> omega) ?_
  rw [hD.mn]
  refine h2q3b_ldThen (x := 3) (u+2) (by rfl) ⟨by lq_side [], by lq_side []⟩
    (by omega) hD.rL (by simp [Expr.cost] <;> omega) ?_
  rw [hD.mL]
  -- the five aggregates
  refine IEnds.callToThen (x := 4) ((hag r le_rfl).1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · intro e he; simp at he; subst he; exact reads_reg rfl
  · simp [Expr.cost]; omega
  rintro ret μ' r1 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr1 := h3
  refine IEnds.callToThen (x := 5) ((hag r1 hr1).2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r2 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr2 : r ⊆ r2 := hr1.trans h3
  refine IEnds.callToThen (x := 6) ((hag r2 hr2).2.2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r3 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr3 : r ⊆ r3 := hr2.trans h3
  refine IEnds.callToThen (x := 7) ((hag r3 hr3).2.2.2.1.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r4 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr4 : r ⊆ r4 := hr3.trans h3
  refine IEnds.callToThen (x := 8) ((hag r4 hr4).2.2.2.2.mono (T' := Tg) hTg.ge (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r5 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr5 : r ⊆ r5 := hr4.trans h3
  have h8W : ((8^n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2q3bNum_word8 n L) hword
  have hwsW : (ws : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : ws ≤ 2*n*(L+1)+3)) hLn
  have hsrW : (sr : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : sr ≤ 2*n*(L+1)+3)) hLn
  -- elig
  refine IEnds.callToThen (x := 6) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r5) (addr := b+3)
    (x := pe) (b := 4) (e := ws) hS hP3 (by norm_num)
    (h2q3b_hx hE' h8W) hwsW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r6 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr6 : r ⊆ r6 := by rw [h3]; exact hr5
  generalize hel : pe*4^ws = el at *
  -- compat
  refine IEnds.callToThen (x := 7) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r6) (addr := b+3)
    (x := pc) (b := 4) (e := sr) hS hP3 (by norm_num)
    (h2q3b_hx hC' h8W) hsrW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r7 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr7 : r ⊆ r7 := by rw [h3]; exact hr6
  generalize hcp : pc*4^sr = cp at *
  -- binom
  have hpoW : po ≤ n := hpo
  refine IEnds.callToThen (x := 9) (h2q3bBinom_imeets (d := d+1) (μ := _) (r := r7) (addr := b+1)
    (pDiv := b+9) (a := po) (b := ws) (n := n) hS hP1 hP9 (by omega) hpoW hw |>.mono (T' := Tb)
    (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe]
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r8 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr8 : r ⊆ r8 := by rw [h3]; exact hr7
  -- above
  refine IEnds.callToThen (x := 9) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r8) (addr := b+3)
    (x := po.choose ws) (b := 4) (e := ws) hS hP3 (by norm_num)
    (h2q3b_hx hA' h8W) hwsW |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]; omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r9 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr9 : r ⊆ r9 := by rw [h3]; exact hr8
  generalize hab : po.choose ws * 4^ws = ab at *
  -- lambda
  have hlamW : ((1*(n+2)^(L+8) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_right _ (by positivity)
      omega)) hword
  have hn2W : ((n+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have h1 : n+2 ≤ (n+2)^(L+8) := Nat.le_self_pow (by omega) _
      have : (n+2)^(L+8) ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.le_mul_of_pos_right _ (by positivity)
      omega)) hword
  have hL8W : ((L+8 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L+8 ≤ lim.space)) hsw
  refine IEnds.callToThen (x := 10) (h2q3bPwm_imeets (d := d+1) (μ := _) (r := r9) (addr := b+3)
    (x := 1) (b := n+2) (e := L+8) hS hP3 (by omega)
    (Or.inr hlamW) hL8W |>.mono (T' := Tp) (by omega) (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]
    have a1 := hn2W; have a2 := hL8W; push_cast at a1 a2
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    omega
  · simp [Expr.val, frame]
  · simp [Expr.cost]; omega
  rintro ret μ' r10 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr10 : r ⊆ r10 := by rw [h3]; exact hr9
  have hdivN : el < (4*n+2)*2^(3*n) := h2q3b_divN hE
  have hdivW : ((2*((4*n+2)*2^(3*n)) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast h2q3bNum_div3 n L) hword
  have h3nW : ((3*n : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (h2q3b_n3_le n |>.trans (h2q3bNum_div3 n L))) hword
  have h4nW : ((4*n+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (h2q3b_n4_le n |>.trans (h2q3bNum_div3 n L))) hword
  refine IEnds.callToThen (x := 11) (h2q3bDiv_imeets (d := d) (μ := _) (r := r10) (pDiv := b+9)
    (N := el) (D := 4*n+2) (m := 3*n) hS (by omega) hP9 hdivN hdivW h3nW |>.mono (T' := Td) (by omega)
    (fun _ _ _ h => h)) ⟨?_, ?_⟩
    (h2q3b_readsList (by decide)) hd0 ?_ ?_
  · simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    simp [Expr.Safe, frame]
    have a1 := h3nW; have a2 := h4nW; push_cast at a1 a2
    rw [abs_of_nonneg (by positivity)]
    refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩ <;> omega
  · simp [Expr.val, frame]; constructor <;> ring
  · simp [Expr.cost]; omega
  rintro ret μ' r11 ⟨h1, h2, h3⟩
  subst h1 h2
  simp only [setLocal]
  have hr11 : r ⊆ r11 := by rw [h3]; exact hr10
  have hn3 := h2q3b_n3_le n
  have hn4 := h2q3b_n4_le n
  have h2e8 : 2*8^n ≤ 2*((4*n+2)*2^(3*n)) := h2q3b_two8 n
  have h8le : (8^n : ℕ) ≥ 1 := Nat.one_le_pow _ _ (by norm_num)
  have hW2 : ∀ x : ℕ, x ≤ 2*8^n → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx.trans (h2e8.trans (h2q3bNum_div3 n L))) hword
  have hlamN : ∀ X : ℕ, X ≤ 2*8^n → ((4*((1*(n+2)^(L+8))*X) : ℕ) : ℤ) ≤ lim.word := fun X hX =>
    le_trans (by exact_mod_cast (by simpa using h2q3bNum_num4 n L X hX)) hword
  have hel8 := hE
  have hab8 := hA
  have hcp8 := hC
  have hdq := Nat.div_le_self el (4*n+2)
  have hTt : 2*(100*(((n+1)*(L+8)+3*n+2)+1)+100) + 400 ≤ T - (5*Tg + 4*Tp + Tb + Td + 400) :=
    h2q3b_Tarith hTq hT
  have hNM1 : (1*(n+2)^(L+8))*(ab+el) < 2^((n+1)*(L+8)+3*n+2) := by
    rw [one_mul]; exact h2q3bNum_num_lt n L (ab+el) (by omega)
  have hNM2 : (1*(n+2)^(L+8))*(cp+el) < 2^((n+1)*(L+8)+3*n+2) := by
    rw [one_mul]; exact h2q3bNum_num_lt n L (cp+el) (by omega)
  refine IEnds.mono (h2q3bTail_iends (d := d) (b := b) (u := u) (n := n) (L := L) (el := el) (cp := cp)
    (ab := ab) (lam := 1*(n+2)^(L+8)) (T := T - (5*Tg + 4*Tp + Tb + Td + 400)) (x1 := (sc : ℤ))
    (x3 := (L : ℤ)) (x4 := (ws : ℤ)) (x5 := (po : ℤ)) (x8 := (sr : ℤ)) (μ := _) (r := r11) hS
    (by omega) hP2 hP9 (by omega)
    hnW (hW2 el (by omega)) (hW2 cp (by omega)) (hW2 ab (by omega)) hlamW
    (hW2 (max 1 (el/(4*n+2))) (by omega)) (hW2 (el/(4*n+2)) (by omega))
    (hlamN (ab+el) (by omega)) (hlamN (cp+el) (by omega))
    (hW2 (ab+el) (by omega)) (hW2 (cp+el) (by omega)) (by
      have := hW2 el (by omega)
      have h2 := hW2 (2*el) (by omega)
      exact_mod_cast h2)
    ((n+1)*(L+8)+3*n+2) hNM1 hNM2 hTt) ?hTle ?_
  case hTle => simp [Expr.cost]; clear * - hT; omega
  rintro σ' r' ⟨h1, h2⟩
  refine ⟨?_, hr11.trans h2⟩
  simpa only [one_mul] using h1

end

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
# H2 / Q3, samples P3b (`consts`): reading and rewriting the context words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3bCtx_len (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR : ℕ) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR).length = 11+3*(U.L+1) := by
  simp [h2Q3SCtxWords]; ring

theorem h2q3bCtx_ofFn1 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+i]? = some ((ρ ⟨i, hi⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]

theorem h2q3bCtx_ofFn2 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+(U.L+1)+i]? = some ((A.w ⟨i, hi⟩ : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]
  refine ⟨by omega, ?_⟩
  congr 2
  omega

theorem h2q3bCtx_ofFn3 (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR i : ℕ)
    (hi : i < U.L+1) :
    (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[11+(U.L+1)+(U.L+1)+i]? = some ((U.sizes i : ℕ) : ℤ) := by
  unfold h2Q3SCtxWords
  rw [List.getElem?_append_right (by simp; omega)]
  simp [-List.ofFn_succ, List.getElem?_ofFn, hi]
  refine ⟨by omega, ?_⟩
  congr 1
  omega

theorem h2q3bCtx_get {U : UnitSpec} {A : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {c1 c2 K tK tR : ℕ}
    {μ : ℕ → ℤ} {u : ℕ} (h : Seg μ u (h2Q3SCtxWords U A ρ c1 c2 K tK tR)) :
    μ u = U.n ∧ μ (u+1) = U.h ∧ μ (u+2) = U.L ∧ μ (u+3) = A.j ∧
    (∀ i ≤ U.L, μ (u+11+i) = h2q3bRf ρ i) ∧ (∀ i ≤ U.L, μ (u+(U.L+12)+i) = h2q3bWf A i) ∧
    (∀ i ≤ U.L, μ (u+(U.L+(U.L+13))+i) = U.sizes i) := by
  have gs : ∀ i z, (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[i]? = some z → μ (u+i) = z := by
    intro i z hz
    obtain ⟨hlt, e⟩ := List.getElem?_eq_some_iff.mp hz
    rw [h i hlt, e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact gs 0 _ (by simp [h2Q3SCtxWords])
  · exact gs 1 _ (by simp [h2Q3SCtxWords])
  · exact gs 2 _ (by simp [h2Q3SCtxWords])
  · exact gs 3 _ (by simp [h2Q3SCtxWords])
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn1 U A ρ c1 c2 K tK tR i (by omega))
    simp only [h2q3bRf, show i < U.L+1 by omega, dif_pos]
    rw [← this]; ring_nf
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn2 U A ρ c1 c2 K tK tR i (by omega))
    simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]
    rw [← this]; ring_nf
  · intro i hi
    have := gs _ _ (h2q3bCtx_ofFn3 U A ρ c1 c2 K tK tR i (by omega))
    rw [← this]; ring_nf

theorem h2q3bCtx_cat_length {n : ℕ} (L : ℕ) (l : List (Hist n)) :
    (l.flatMap (h2Q3HistWords L)).length = (L+2)*l.length := by
  induction l with
  | nil => simp
  | cons h t ih =>
    rw [List.flatMap_cons, List.length_append, ih]
    simp [h2Q3HistWords, Nat.mul_succ]; ring

theorem h2q3bCtx_words_ne (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (c1 c2 K tK tR K' tK' tR' i : ℕ)
    (hi : i < 8 ∨ 11 ≤ i) :
    (h2Q3SCtxWords U A ρ c1 c2 K' tK' tR')[i]? = (h2Q3SCtxWords U A ρ c1 c2 K tK tR)[i]? := by
  rcases hi with hi | hi
  · unfold h2Q3SCtxWords
    simp only [List.append_assoc]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega)]
    interval_cases i <;> simp
  · have e : ∀ K tK tR, h2Q3SCtxWords U A ρ c1 c2 K tK tR =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(c1 : ℤ),((U.catalog A.j).length : ℤ),(c2 : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))) := by
      intro K tK tR; unfold h2Q3SCtxWords; simp only [List.append_assoc]
    rw [e K', e K]
    generalize (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++
      List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
      List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ))) = T
    rw [List.getElem?_append_right (by simp; omega), List.getElem?_append_right (by simp; omega)]
    rfl

theorem h2q3b_seg_transport {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l)
    (hm : ∀ z, a ≤ z → z < a+l.length → mem' z = mem z) : Seg mem' a l := by
  intro i hi
  rw [hm (a+i) (by omega) (by omega)]
  exact h i hi

theorem h2q3b_post {U : UnitSpec} {Ac : UnitAct U} {ρ : Fin (U.L+1) → ℕ} {μ μ' : ℕ → ℤ}
    {r r' : Set ℤ} {u top sc K tK tR K' tK' tR' : ℕ}
    (hctx : H2Q3SCtxRaw U Ac ρ K tK tR μ r u top) (hr : r ⊆ r')
    (hμ : μ' = Function.update (Function.update (Function.update μ (u+8) (K' : ℤ)) (u+9) (tK' : ℤ))
      (u+10) (tR' : ℤ)) :
    SameOn (fun z => (z < u+8 ∨ u+11 ≤ z) ∧ (z < sc ∨ sc+(U.n+U.L+8) ≤ z)) μ μ' ∧
    H2Q3SCtxRaw U Ac ρ K' tK' tR' μ' r' u top := by
  obtain ⟨cJ, cL, hseg, hin, hsegJ, hinJ, hJ, hsegL, hinL, hL⟩ := hctx
  have hsame : ∀ z, (z < u+8 ∨ u+11 ≤ z) → μ' z = μ z := by
    intro z hz
    rw [hμ]
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega
  have hdense : ∀ {a l : ℕ}, oracleLightDenseSpan r a l → oracleLightDenseSpan r' a l :=
    fun h i h1 h2 => hr (h i h1 h2)
  refine ⟨fun z hz => hsame z hz.1, cJ, cL, ?_, ⟨hin.1, hin.2.1, hdense hin.2.2⟩, ?_,
    ⟨hinJ.1, hinJ.2.1, hdense hinJ.2.2⟩, hJ, ?_, ⟨hinL.1, hinL.2.1, hdense hinL.2.2⟩, hL⟩
  · intro i hi
    by_cases h8 : i < 8 ∨ 11 ≤ i
    · rw [hsame (u+i) (by omega)]
      have := hseg i (by rw [h2q3bCtx_len] at hi ⊢; simpa using hi)
      rw [this]
      have e := h2q3bCtx_words_ne U Ac ρ cJ cL K tK tR K' tK' tR' i h8
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by rwa [h2q3bCtx_len] at hi ⊢)] at e
      simpa using e.symm
    · have h8' : 8 ≤ i ∧ i < 11 := by omega
      obtain ⟨h1, h2⟩ := h8'
      rw [hμ]
      simp only [Function.update_apply]
      interval_cases i <;> simp [h2Q3SCtxWords]
  · exact h2q3b_seg_transport hsegJ (fun z hz1 hz2 => by
      apply hsame; rw [h2q3bCtx_cat_length] at hz2; omega)
  · exact h2q3b_seg_transport hsegL (fun z hz1 hz2 => by
      apply hsame; rw [h2q3bCtx_cat_length] at hz2; omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P3b (`consts`): the part

Library `[main, binom, bdiv, pwm, aggW, aggP, aggE, aggC, aggS, div]`, entry `main` at offset `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bConstsLib (b : ℕ) : Program :=
  [h2q3bMainBody b, h2q3bBinomBody (b+9), h2q3bBdivBody (b+9), h2q3bPwmBody, h2q3bAggW, h2q3bAggP,
    h2q3bAggE b, h2q3bAggC b, h2q3bAggS, h2q3sDivBody]

theorem h2q3b_Tbound (n L : ℕ) : 5*((L+1)*(200*(n+1)^2+450)+300) + 4*(14*(2*n*(L+1)+L+11)+14) +
    (200*(n+1)^2+40) + 40*(3*n+1) + 2*(100*((n+1)*(L+8)+3*n+2+1)+100) + 1000 ≤
      10000*(n+L+2)^3 := by
  nlinarith [Nat.zero_le (n*L), Nat.zero_le (n*n), Nat.zero_le (L*L), Nat.zero_le (n*n*n),
    Nat.zero_le (n*n*L), Nat.zero_le (n*L*L), Nat.zero_le (L*L*L)]

theorem h2q3b_nword (n L : ℕ) : n ≤ (n+2)^(L+8)*2^(14*n+10) := by
  have h1 : n < 2^n := Nat.lt_two_pow_self
  have h2 : 2^n ≤ 2^(14*n+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2^(14*n+10) ≤ (n+2)^(L+8)*2^(14*n+10) :=
    Nat.le_mul_of_pos_left _ (by positivity)
  omega

/-- The count bridges. -/
theorem h2q3b_bridge {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) :
    A.rateK ρ = h2q3bKv U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) ∧
    A.tK ρ = h2q3bTK U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) ∧
    A.tR ρ = h2q3bTR U.n A.j U.L U.h U.sizes (h2q3bRf ρ) (h2q3bWf A) := by
  have e := h2q3b_elig A ρ
  have a := h2q3b_above A ρ
  have c := h2q3b_compat A ρ
  have w := h2q3b_wsum A
  refine ⟨?_, ?_, ?_⟩
  · simp only [UnitAct.rateK, h2q3bKv, h2q3bEl, e]
  · simp only [UnitAct.tK, h2q3bTK, h2q3bEl, h2q3bAb, e, a, UnitAct.listFactor]
  · simp only [UnitAct.tR, h2q3bTR, h2q3bEl, h2q3bCp, e, c, UnitAct.listFactor]

def h2q3bPart : H2Q3SPart 1 (fun A _ => A.consts) (fun _ _ => True) (H2Q3SConstSpec 10000) where
  lib := fun A => h2q3bConstsLib A.consts
  len := 10
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst _ lim d U Ac ρ μ r u top sc K tK tR hlimU hctx hB htop hsc
    have hb : A.consts = base := by simpa using hown 0
    rw [hb]
    have hinst' : Installed P base (h2q3bConstsLib base) := by simpa [hb] using hinst
    obtain ⟨hS, hdep, hword⟩ := hlimU
    have hP : ∀ i (hi : i < 10), P[base+i]? = (h2q3bConstsLib base)[i]? := fun i hi => hinst' i hi
    have hP0 : P[base]? = some (h2q3bMainBody base) := by simpa [h2q3bConstsLib] using hP 0 (by norm_num)
    have hP1 : P[base+1]? = some (h2q3bBinomBody (base+9)) := by
      simpa [h2q3bConstsLib] using hP 1 (by norm_num)
    have hP2 : P[base+2]? = some (h2q3bBdivBody (base+9)) := by
      simpa [h2q3bConstsLib] using hP 2 (by norm_num)
    have hP3 : P[base+3]? = some h2q3bPwmBody := by simpa [h2q3bConstsLib] using hP 3 (by norm_num)
    have hP4 : P[base+4]? = some h2q3bAggW := by simpa [h2q3bConstsLib] using hP 4 (by norm_num)
    have hP5 : P[base+5]? = some h2q3bAggP := by simpa [h2q3bConstsLib] using hP 5 (by norm_num)
    have hP6 : P[base+6]? = some (h2q3bAggE base) := by simpa [h2q3bConstsLib] using hP 6 (by norm_num)
    have hP7 : P[base+7]? = some (h2q3bAggC base) := by simpa [h2q3bConstsLib] using hP 7 (by norm_num)
    have hP8 : P[base+8]? = some h2q3bAggS := by simpa [h2q3bConstsLib] using hP 8 (by norm_num)
    have hP9 : P[base+9]? = some h2q3sDivBody := by simpa [h2q3bConstsLib] using hP 9 (by norm_num)
    obtain ⟨cJ, cL, hseg, hin, hrest⟩ := hctx
    obtain ⟨gn, gh, gL, gj, gR, gW, gS⟩ := h2q3bCtx_get hseg
    have hmem : ∀ m, m < 11+3*(U.L+1) → ((u+m : ℕ) : ℤ) ∈ r := fun m hm => by
      have := hin.2.2 (m : ℤ) (by positivity) (by exact_mod_cast hm)
      simpa using this
    have hD : H2q3bData lim μ r u U.n U.h U.L Ac.j (h2q3bRf ρ) (h2q3bWf Ac) U.sizes :=
      { mn := gn, mh := gh, mL := gL, mj := gj
        rn := by simpa using hmem 0 (by omega)
        rh := hmem 1 (by omega)
        rL := hmem 2 (by omega)
        rj := hmem 3 (by omega)
        cR := fun i hi => ⟨gR i hi, by
          have := hmem (11+i) (by omega); rwa [← add_assoc] at this⟩
        cW := fun i hi => ⟨gW i hi, by
          have := hmem (11+(U.L+1)+i) (by omega)
          rwa [show u+(U.L+12)+i = u+(11+(U.L+1)+i) by omega]⟩
        cS := fun i hi => ⟨gS i hi, by
          have := hmem (11+(U.L+1)+(U.L+1)+i) (by omega)
          rwa [show u+(U.L+(U.L+13))+i = u+(11+(U.L+1)+(U.L+1)+i) by omega]⟩
        sp := by
          have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
        bR := fun i hi => by
          simp only [h2q3bRf, show i < U.L+1 by omega, dif_pos]; exact (hB ⟨i, by omega⟩).1
        bW := fun i hi => by
          simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]; exact (hB ⟨i, by omega⟩).2
        s0 := U.hzero, sm := U.hmono, sL := U.hsize, hn := U.hh
        nw := le_trans (by exact_mod_cast h2q3b_nword U.n U.L) hword }
    have hW0 : ∀ i < Ac.j, h2q3bWf Ac i = 0 := fun i hi => by
      have hjL := Ac.hj
      simp only [h2q3bWf, show i < U.L+1 by omega, dif_pos]
      exact Ac.hw ⟨i, by omega⟩ hi
    refine IMeets.of_body hP0 ?_
    refine (h2q3bMain_iends (d := d) (b := base) (sc := sc) (T := 10000*(U.n+U.L+2)^3) hS hD hW0
      hword hdep hP1 hP2 hP3 hP9 hP4 hP5 hP6 hP7 hP8 (h2q3b_Tbound U.n U.L)).mono le_rfl ?_
    rintro σ' r' ⟨hm, hr⟩
    obtain ⟨hr1, hr2, hr3⟩ := h2q3b_bridge Ac ρ
    rw [← hr1, ← hr2, ← hr3] at hm
    have := h2q3b_post (sc := sc) ⟨cJ, cL, hseg, hin, hrest⟩ hr hm
    exact ⟨this.1, hr, this.2⟩

/-- (P3b, M) The unit constants `rateK`, `tK`, `tR`. -/
theorem h2Q3S_p3b_consts_done : stub_pi% @h2Q3S_p3b_consts.stmt :=
  ⟨10000, ⟨h2q3bPart⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P4 (`sets`): phase 1 (the candidates)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The block appended by round `j` of the candidate loop. -/
def h2q4F1 (E : H2q4SP) (j : ℕ) : List ℤ :=
  if E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j) then [h2Q3SC (h2q3s4Wd E.U.n j)] else []

theorem h2q4AppF_F1 (E : H2q4SP) :
    h2q4AppF (h2q4F1 E) (5^E.U.n) = (E.Ac.cands E.ρ E.p).map h2Q3SC := by
  unfold h2q4AppF h2q4F1 UnitAct.cands
  rw [h2q3s4_allWords_eq, h2q4_filter_map_ite]

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body1_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (j ad : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F1 E j).length ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Body1 A) σ r ((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + (h2q4F1 E j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad (h2q4F1 E j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  unfold h2q4Body1
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  refine IEnds.seq _ (h2q4_call_shaped hQ hF hS1 9 10 (h2q3s4Wd E.U.n j) hc1) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2⟩
  have hS2 := hS1.upd hF 10 _ (by omega) hl2 hm2 hr2
  have h10 : σ2.loc 10 = if E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j) then 1 else 0 := by
    rw [hl2]; simp
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  by_cases hsh : E.Ac.ShapedW E.ρ E.p (h2q3s4Wd E.U.n j)
  · have hf : h2q4F1 E j = [h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F1, hsh]
    rw [hf] at hcap ⊢
    simp at hcap
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost]; omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro hh; exfalso; simp [Cond.Holds, Expr.val, h10, hsh] at hh
    · intro _
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      · refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, h11, abs_le]; omega) (reads_reg rfl)
          (by simp [Expr.cost]; omega) ?_
        have hv : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
        have hv9 : (v 9 : Expr).val σ2 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, h9]
        have hn : ((ad : ℤ)).toNat = ad := by simp
        simp only [hv, hv9, hn]
        have hw1 : h2q4Wrote σ2 ⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC (h2q3s4Wd E.U.n j))⟩
            r2 (insert (ad : ℤ) r2) ad [h2Q3SC (h2q3s4Wd E.U.n j)] :=
          h2q4Wrote.single rfl rfl
        have hw2 := (hw1.of_mem hmm.symm).mono_r (hr1.trans hr2)
        refine ⟨by simp [h8], ?_, by simp [Expr.val, Op.eval, h11], hw2, ?_⟩
        swap
        · intro y h9' h10' h11'
          simp [Function.update_apply, h11', hl2, hl1, h9', h10']
        refine hS2.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
        · simp [Expr.val, Function.update_of_ne (show y ≠ 11 by omega)]
        · simp only [Function.update_apply]
          rw [if_neg]; omega
  · have hf : h2q4F1 E j = [] := by simp [h2q4F1, hsh]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost]; omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], hWr σ2 r2 hmm (hr1.trans hr2), fun y h9' h10' _ => by
        rw [hl2, hl1]; simp [Function.update_apply, h9', h10']⟩
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, hsh]

/-- The state after phase 1. -/
def H2q4P1 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧ σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC)

theorem h2q4_cells_C {E : H2q4SP} : 14 + (E.Ac.cands E.ρ E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase1_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r) :
    IEnds lim P d (h2q4Phase1 A) σ r
      (5^E.U.n*(((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)+8)+6+40) (H2q4P1 E) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcC := h2q4_cells_C (E := E)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  unfold h2q4Phase1
  refine IEnds.setAtThen' ((E.s + 14 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, hS.l3, abs_le]; omega
  · simp [Expr.val, Op.eval, hS.l3]
  · exact reads_reg rfl
  refine IEnds.setAtThen' ((E.s + 14 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp [Expr.Safe]
  · simp [Expr.val]
  · exact reads_reg rfl
  have hS2 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 11 ((E.s + 14 : ℕ) : ℤ)) 12
      ((E.s + 14 : ℕ) : ℤ), σ.mem⟩ r :=
    (hS.upd hF 11 ((E.s + 14 : ℕ) : ℤ) (by omega) (σ' := ⟨Function.update σ.loc 11
      ((E.s + 14 : ℕ) : ℤ), σ.mem⟩) rfl rfl subset_rfl).upd hF 12 ((E.s + 14 : ℕ) : ℤ) (by omega)
      rfl rfl subset_rfl
  have hB : E.s + 14 + (h2q4AppF (h2q4F1 E) (5^E.U.n)).length ≤ E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4AppF_F1]; simp; omega
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body1 A) hS2 (5^E.U.n) (h2q4F1 E) (E.s+14) (E.s + h2Q3SWsCells E.U.n) hB
    (fun _ σ' _ => σ'.loc 12 = ((E.s+14 : ℕ) : ℤ))
    (((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 12)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => by simpa [Function.update_apply] using h) (by simp)
    (by simp [Function.update_of_ne, hS.l6]) (by simp) ?_
  · refine IEnds.seq _ hloop ?_ (by simp [Expr.cost])
    rintro σ3 r3 ⟨e1, e2, e3, e4, e5⟩
    rw [h2q4AppF_F1] at e4 e5
    simp only [List.length_map] at e4
    have hnc : (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ≤ lim.word := by
      have := h2q4_cands_len E.Ac E.ρ E.p
      exact le_trans (by exact_mod_cast this) hK
    have hv : (v 11 -' v 12 : Expr).val σ3 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e4, e2]
    refine IEnds.setAtThen' (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ?_ hv (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, e4, e2, abs_le]; omega
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp only [Expr.val]
    have hS3 : H2q4SEnv E ⟨Function.update σ3.loc 13 (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ),
        σ3.mem⟩ r3 := e1.upd hF 13 _ (by omega) rfl rfl subset_rfl
    refine ⟨hS3.upd hF 14 (σ3.loc 11) (by omega) rfl rfl subset_rfl, ?_, ?_, ?_, ?_, e5.filled⟩
    · simp [e4]
    · simp [e2]
    · simp
    · simp [e4]
  · intro j σ' r' hj hS' hP hc h6 h11 hcap
    have hmono := h2q4AppF_len_le (h2q4F1 E) (show j+1 ≤ 5^E.U.n from hj)
    refine (h2q4Body1_iends hR hQ hF hS' j (E.s + 14 + (h2q4AppF (h2q4F1 E) j).length) hj hc
      h11 (by omega) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5⟩
    exact ⟨c1', c2', by simpa using (c5 12 (by omega) (by omega) (by omega)).trans hP,
      c2'.l6, c3, c4⟩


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
# H2 / Q3, samples P4 (`sets`): phase 2 (the routes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The prefix word of a table entry. -/
def h2q4Pfx {E : H2q4SP} (q : Word E.U.n) : ℤ := (h2Q3SWiWords E.U E.Ac q).headD 0

theorem h2q4Pfx_eq {E : H2q4SP} (q : Word E.U.n) (p : E.Ac.Pre) :
    h2q4Pfx q = (p.val : ℤ) ↔ E.Ac.prefixIdx q = some p := by
  unfold h2q4Pfx h2Q3SWiWords
  rcases h : E.Ac.prefixIdx q with _ | p'
  · simp
  · simp [Fin.ext_iff]

theorem h2q4_wi_head {E : H2q4SP} {σ : State} {r : Set ℤ} (hS : H2q4SEnv E σ r) (q : Word E.U.n) :
    σ.mem (E.wi + h2Q3WordCode q * (E.U.L+3)) = h2q4Pfx q ∧
      ((E.wi + h2Q3WordCode q * (E.U.L+3) : ℕ) : ℤ) ∈ r := by
  obtain ⟨h1, h2⟩ := hS.wit q
  refine ⟨?_, ?_⟩
  · have := h1 0 (by simp [h2Q3SWiWords])
    simpa [h2q4Pfx, h2Q3SWiWords] using this
  · have := h2 0 le_rfl (by push_cast; omega)
    simpa using this

/-- The block appended by round `j` of the route loop. -/
def h2q4F2 (E : H2q4SP) (j : ℕ) : List ℤ :=
  if E.Ac.prefixIdx (h2q3s4Wd E.U.n j) = some E.p then [h2Q3SC (h2q3s4Wd E.U.n j)] else []

theorem h2q4AppF_F2 (E : H2q4SP) :
    h2q4AppF (h2q4F2 E) (5^E.U.n) = (h2Q3SRoutes E.Ac E.p).map h2Q3SC := by
  unfold h2q4AppF h2q4F2 h2Q3SRoutes
  rw [h2q3s4_allWords_eq, h2q4_filter_map_ite]

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body2_iends {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (j ad : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F2 E j).length ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Body2 A) σ r ((4 + c1*(E.U.n+1)) + 30)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + (h2q4F2 E j).length : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad (h2q4F2 E j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hwi := hF.wi
  unfold h2q4Body2
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  obtain ⟨hmem, hlive⟩ := h2q4_wi_head hS1 (h2q3s4Wd E.U.n j)
  have hcode := h2q3s4_code_lt (h2q3s4Wd E.U.n j)
  have hcL : h2Q3WordCode (h2q3s4Wd E.U.n j) * (E.U.L+3) + E.wi < E.s := by
    have : (h2Q3WordCode (h2q3s4Wd E.U.n j) + 1) * (E.U.L+3) ≤ 5^E.U.n * (E.U.L+3) :=
      Nat.mul_le_mul_right _ hcode
    nlinarith
  obtain ⟨t, ht⟩ : ∃ t, t = h2Q3WordCode (h2q3s4Wd E.U.n j) * (E.U.L+3) := ⟨_, rfl⟩
  rw [← ht] at hcL hmem hlive
  have hprod : h2Q3SC (h2q3s4Wd E.U.n j) * ((E.U.L : ℤ) + 3) = (t : ℤ) := by
    rw [ht]; push_cast; ring
  refine IEnds.setAtThen' (h2q4Pfx (h2q3s4Wd E.U.n j) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, Limits.Addr, hprod]
    refine ⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, ?_, ?_⟩ <;> first | omega | (rw [abs_le]; constructor <;> omega)
  · simp only [Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, hprod]
    have e : ((E.wi : ℤ) + (t : ℤ)).toNat = E.wi + t := by omega
    rw [e]; exact hmem
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, hS1.l1, hS1.l5, hc1, hprod]
    refine ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ?_⟩
    simpa using hlive
  set pfx := h2q4Pfx (h2q3s4Wd E.U.n j) with hpfx
  generalize hσ2 : (⟨Function.update σ1.loc 10 pfx, σ1.mem⟩ : State) = σ2
  have hl2 : σ2.loc = Function.update σ1.loc 10 pfx := by rw [← hσ2]
  have hm2 : σ2.mem = σ1.mem := by rw [← hσ2]
  have hS2 := hS1.upd hF 10 pfx (by omega) hl2 hm2 subset_rfl
  have h10 : σ2.loc 10 = pfx := by rw [hl2]; simp
  have h2' : σ2.loc 2 = (E.p.val : ℤ) := by rw [hl2]; simp [Function.update_of_ne, hS1.l2]
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ1.mem = σ.mem := hm1
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  by_cases hpf : E.Ac.prefixIdx (h2q3s4Wd E.U.n j) = some E.p
  · have hf : h2q4F2 E j = [h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F2, hpf]
    rw [hf] at hcap ⊢
    simp at hcap
    have hpe : pfx = (E.p.val : ℤ) := (h2q4Pfx_eq _ _).2 hpf
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost])
    · simp [Cond.Safe, Expr.Safe]
    · exact (condReads_reg rfl rfl).2
    · intro _
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      · refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, h11, abs_le]; omega) (reads_reg rfl)
          (by simp [Expr.cost]) ?_
        have hv : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
        have hv9 : (v 9 : Expr).val σ2 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, h9]
        have hn : ((ad : ℤ)).toNat = ad := by simp
        simp only [hv, hv9, hn]
        have hw1 : h2q4Wrote σ2 ⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC (h2q3s4Wd E.U.n j))⟩
            r1 (insert (ad : ℤ) r1) ad [h2Q3SC (h2q3s4Wd E.U.n j)] :=
          h2q4Wrote.single rfl rfl
        have hw2 := (hw1.of_mem (hm2.trans hmm).symm).mono_r hr1
        refine ⟨by simp [h8], ?_, by simp [Expr.val, Op.eval, h11], hw2, ?_⟩
        · refine hS2.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
          · simp [Expr.val, Function.update_of_ne (show y ≠ 11 by omega)]
          · simp only [Function.update_apply]
            rw [if_neg]; omega
        · intro y h9' h10' h11'
          simp [Function.update_apply, h11', hl2, hl1, h9', h10']
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, h2', hpe]
  · have hf : h2q4F2 E j = [] := by simp [h2q4F2, hpf]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost])
    · simp [Cond.Safe, Expr.Safe]
    · exact (condReads_reg rfl rfl).2
    · intro hh
      exfalso; apply hpf
      have : pfx = (E.p.val : ℤ) := by simpa [Cond.Holds, Expr.val, h10, h2'] using hh
      exact (h2q4Pfx_eq _ _).1 this
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], hWr _ r1 (hm2.trans hmm) hr1, fun y h9' h10' _ => by
        rw [hl2, hl1]; simp [Function.update_apply, h9', h10']⟩

/-- The state after phase 2. -/
def H2q4P2 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧
    σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 15 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    σ.loc 16 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
    h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) ∧
    h2q4Filled σ r (E.s+14+(E.Ac.cands E.ρ E.p).length) ((h2Q3SRoutes E.Ac E.p).map h2Q3SC)

theorem h2q4_cells_CR {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase2_iends {c1 : ℕ} (hR : H2Q3SRankSpec c1 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hP1 : H2q4P1 E σ r) :
    IEnds lim P d (h2q4Phase2 A) σ r
      (5^E.U.n*(((4 + c1*(E.U.n+1)) + 30)+8)+6+40) (H2q4P2 E) := by
  obtain ⟨hS, e11, e12, e13, e14, eF⟩ := hP1
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcC := h2q4_cells_CR (E := E)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  have hB : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2q4AppF (h2q4F2 E) (5^E.U.n)).length ≤
      E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4AppF_F2]; simp; omega
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body2 A) hS (5^E.U.n) (h2q4F2 E) (E.s+14+(E.Ac.cands E.ρ E.p).length)
    (E.s + h2Q3SWsCells E.U.n) hB
    (fun _ σ' r' => σ'.loc 12 = ((E.s+14 : ℕ) : ℤ) ∧
      σ'.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
      σ'.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
      h2q4Filled σ' r' (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC))
    (((4 + c1*(E.U.n+1)) + 30)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by simpa [Function.update_apply] using h.1,
      by simpa [Function.update_apply] using h.2.1, by simpa [Function.update_apply] using h.2.2.1,
      h.2.2.2⟩) ⟨e12, e13, e14, eF⟩
    hS.l6 e11 ?_
  · unfold h2q4Phase2
    refine IEnds.seq _ hloop ?_ (by simp [Expr.cost])
    rintro σ3 r3 ⟨f1, ⟨f2, f3, f4, f5⟩, f6, f7, f8⟩
    rw [h2q4AppF_F2] at f7 f8
    simp only [List.length_map] at f7
    have hnr : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word := by
      have := h2q4_routes_len E.Ac E.p
      exact le_trans (by exact_mod_cast this) hK
    have hv : (v 11 -' v 14 : Expr).val σ3 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, f7, f4]
    refine IEnds.setAtThen' (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ?_ hv (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, f7, f4, abs_le]; omega
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp only [Expr.val]
    have hS3 : H2q4SEnv E ⟨Function.update σ3.loc 16 (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ),
        σ3.mem⟩ r3 := f1.upd hF 16 _ (by omega) rfl rfl subset_rfl
    refine ⟨hS3.upd hF 15 (σ3.loc 11) (by omega) rfl rfl subset_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [f7]
    · simp [f2]
    · simp [f3]
    · simp [f4]
    · simp [f7]
    · simp
    · exact f5
    · exact f8.filled
  · intro j σ' r' hj hS' hP hc h6 h11 hcap
    have hmono := h2q4AppF_len_le (h2q4F2 E) (show j+1 ≤ 5^E.U.n from hj)
    refine (h2q4Body2_iends hR hF hS' j (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
      (h2q4AppF (h2q4F2 E) j).length) hj hc h11 (by omega) (by omega)).mono (by omega) ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5⟩
    obtain ⟨p12, p13, p14, pF⟩ := hP
    refine ⟨c1', c2', ⟨?_, ?_, ?_, ?_⟩, c2'.l6, c3, c4⟩
    · rw [c5 12 (by omega) (by omega) (by omega)]; exact p12
    · rw [c5 13 (by omega) (by omega) (by omega)]; exact p13
    · rw [c5 14 (by omega) (by omega) (by omega)]; exact p14
    · exact pF.frame (fun z _ hz => c4.2.1 z (Or.inl (by simp at hz; omega))) c4.2.2.1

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
# H2 / Q3, samples P4 (`sets`): phase 3 (the cover pairs), inner round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The block appended by round `j` of the inner pair loop of the route `q`. -/
def h2q4F3 (E : H2q4SP) (q : Word E.U.n) (j : ℕ) : List ℤ :=
  if E.U.Inc E.ρ q (h2q3s4Wd E.U.n j) then [h2Q3SC q, h2Q3SC (h2q3s4Wd E.U.n j)] else []

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Body3i_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (q : Word E.U.n) (j ad cnt : ℕ) (hj : j < 5^E.U.n) (hc : σ.loc 8 = j) (had : σ.loc 11 = ad)
    (hq : σ.loc 17 = h2Q3SC q) (hcnt : σ.loc 19 = cnt)
    (hsad : E.s ≤ ad) (hcap : ad + (h2q4F3 E q j).length ≤ E.s + h2Q3SWsCells E.U.n)
    (hcnw : ((cnt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q4Body3i A) σ r
      ((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30)
      fun σ' r' => σ'.loc 8 = j ∧ H2q4SEnv E σ' r' ∧
        σ'.loc 11 = ((ad + (h2q4F3 E q j).length : ℕ) : ℤ) ∧
        2 * σ'.loc 19 = 2 * (cnt : ℤ) + (h2q4F3 E q j).length ∧ σ'.loc 17 = h2Q3SC q ∧
        h2q4Wrote σ σ' r r' ad (h2q4F3 E q j) ∧
        (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 19 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  unfold h2q4Body3i
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 8 9 j hc hj) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hS1 := hS.upd hF 9 _ (by omega) hl1 hm1 hr1
  have hc1 : σ1.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl1]; simp [h2q3s4_rank_eq]
  have hq1 : σ1.loc 17 = h2Q3SC q := by rw [hl1]; simp [hq]
  refine IEnds.seq _ (h2q4_call_inc hQ hF hS1 17 9 10 q (h2q3s4Wd E.U.n j) hq1 hc1) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2⟩
  have hS2 := hS1.upd hF 10 _ (by omega) hl2 hm2 hr2
  have h10 : σ2.loc 10 = if E.U.Inc E.ρ q (h2q3s4Wd E.U.n j) then 1 else 0 := by
    rw [hl2]; simp
  have h9 : σ2.loc 9 = h2Q3SC (h2q3s4Wd E.U.n j) := by rw [hl2]; simp [hc1]
  have h17 : σ2.loc 17 = h2Q3SC q := by rw [hl2]; simp [hq1]
  have h11 : σ2.loc 11 = ad := by rw [hl2]; simp [hl1, had]
  have h19 : σ2.loc 19 = cnt := by rw [hl2]; simp [hl1, hcnt]
  have h8 : σ2.loc 8 = j := by rw [hl2]; simp [hl1, hc]
  have hmm : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hWr : ∀ σ' r', σ'.mem = σ.mem → r ⊆ r' → h2q4Wrote σ σ' r r' ad [] :=
    fun σ' r' hm hr => ⟨fun i hi => by simp at hi, fun z _ => hm ▸ rfl, hr,
      fun i h1 h2 => by simp at h2; omega⟩
  have hfr : ∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 19 → σ2.loc y = σ.loc y := fun y h9' h10' _ _ => by
    rw [hl2, hl1]; simp [Function.update_apply, h9', h10']
  by_cases hin : E.U.Inc E.ρ q (h2q3s4Wd E.U.n j)
  · have hf : h2q4F3 E q j = [h2Q3SC q, h2Q3SC (h2q3s4Wd E.U.n j)] := by simp [h2q4F3, hin]
    rw [hf] at hcap ⊢
    simp at hcap
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost] <;> omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro hh; exfalso; simp [Cond.Holds, Expr.val, h10, hin] at hh
    · intro _
      have hn : ((ad : ℤ)).toNat = ad := by simp
      refine IEnds.storeThenP4 trivial trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ?_
      · simp [Limits.Addr, Expr.val, h11]; omega
      have e11 : (v 11 : Expr).val σ2 = ad := by simp [Expr.val, h11]
      have e17 : (v 17 : Expr).val σ2 = h2Q3SC q := by simp [Expr.val, h17]
      simp only [e11, e17, hn]
      generalize hσ3 : (⟨σ2.loc, Function.update σ2.mem ad (h2Q3SC q)⟩ : State) = σ3
      have hl3 : σ3.loc = σ2.loc := by rw [← hσ3]
      have hl3' : ∀ y, σ3.loc y = σ2.loc y := fun y => by rw [hl3]
      have hm3 : σ3.mem = Function.update σ2.mem ad (h2Q3SC q) := by rw [← hσ3]
      have hw1 : h2q4Wrote σ2 σ3 r2 (insert (ad : ℤ) r2) ad [h2Q3SC q] := h2q4Wrote.single hm3 rfl
      have hS3 : H2q4SEnv E σ3 (insert (ad : ℤ) r2) := by
        refine hS2.step hF.htop hF.wi (fun y hy => by rw [hl3]) (fun z hz => ?_) (Set.subset_insert _ _)
        rw [hm3, Function.update_of_ne (by omega)]
      have e11' : (v 11 +' k 1 : Expr).val σ3 = ((ad+1 : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, hl3', h11]
      have e9 : (v 9 : Expr).val σ3 = h2Q3SC (h2q3s4Wd E.U.n j) := by simp [Expr.val, hl3', h9]
      refine IEnds.storeThenP4 ?_ trivial ?_ (reads_reg rfl) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl3', h11, abs_le]; omega
      · simp [Limits.Addr, Expr.val, Op.eval, hl3', h11]; omega
      have hn' : (((ad+1 : ℕ) : ℤ)).toNat = ad+1 := by simp
      simp only [e11', e9, hn']
      generalize hσ4 : (⟨σ3.loc, Function.update σ3.mem (ad+1) (h2Q3SC (h2q3s4Wd E.U.n j))⟩ : State) = σ4
      have hl4 : σ4.loc = σ3.loc := by rw [← hσ4]
      have hl4' : ∀ y, σ4.loc y = σ3.loc y := fun y => by rw [hl4]
      have hm4 : σ4.mem = Function.update σ3.mem (ad+1) (h2Q3SC (h2q3s4Wd E.U.n j)) := by rw [← hσ4]
      have hw2 : h2q4Wrote σ3 σ4 (insert (ad : ℤ) r2) (insert ((ad+1 : ℕ) : ℤ) (insert (ad : ℤ) r2))
          (ad + ([h2Q3SC q]).length) [h2Q3SC (h2q3s4Wd E.U.n j)] :=
        h2q4Wrote.single (a := ad+1) hm4 rfl
      have hS4 : H2q4SEnv E σ4 (insert ((ad+1 : ℕ) : ℤ) (insert (ad : ℤ) r2)) := by
        refine hS3.step hF.htop hF.wi (fun y hy => by rw [hl4]) (fun z hz => ?_)
          (Set.subset_insert _ _)
        rw [hm4, Function.update_of_ne (by omega)]
      have hww := (hw1.snoc hw2).mono_r (hr1.trans hr2) |>.of_mem hmm.symm
      refine IEnds.setAtThen' ((ad + 2 : ℕ) : ℤ) ?_ ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl4', hl3', h11, abs_le]; omega
      · simp [Expr.val, Op.eval, hl4', hl3', h11]
      · exact reads_reg rfl
      refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, hl4', hl3', h19, abs_le]; omega
      · have hS5 := hS4.upd hF 11 ((ad + 2 : ℕ) : ℤ) (by omega) (σ' := ⟨Function.update σ4.loc 11
          ((ad + 2 : ℕ) : ℤ), σ4.mem⟩) rfl rfl subset_rfl
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [Function.update_apply, hl4', hl3', h8]
        · exact hS5.upd hF 19 (σ2.loc 19 + 1) (by omega)
            (by simp [Expr.val, Op.eval, hl4', hl3', h19, Function.update_apply]) rfl subset_rfl
        · simp
        · simp [Expr.val, Op.eval, hl4', hl3', h19, Function.update_apply]; omega
        · simp [Function.update_apply, hl4', hl3', h17]
        · exact h2q4Wrote.congr (σ2 := ⟨_, σ4.mem⟩) hww rfl rfl
        · intro y h9' h10' h11' h19'
          simp [Function.update_apply, h11', h19', hl4', hl3', hfr y h9' h10' h11' h19']
  · have hf : h2q4F3 E q j = [] := by simp [h2q4F3, hin]
    rw [hf]
    refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost] <;> omega)
    · simp [Cond.Safe, Expr.Safe]; omega
    · exact (condReads_reg rfl rfl).2
    · intro _
      exact IEnds.skip ⟨h8, hS2, by simp [h11], by simp [h19], h17,
        hWr σ2 r2 hmm (hr1.trans hr2), hfr⟩
    · intro hn
      exfalso; apply hn
      simp [Cond.Holds, Expr.val, h10, hin]

/-- Context of the pair loops: the registers `12..16`, the candidates, the routes, and the pair
words `covF` written so far. -/
def H2q4C3 (E : H2q4SP) (σ : State) (r : Set ℤ) (covF : List ℤ) : Prop :=
  σ.loc 12 = ((E.s + 14 : ℕ) : ℤ) ∧ σ.loc 13 = (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
  σ.loc 14 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) ∧
  σ.loc 15 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
  σ.loc 16 = (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ∧
  h2q4Filled σ r (E.s+14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) ∧
  h2q4Filled σ r (E.s+14+(E.Ac.cands E.ρ E.p).length) ((h2Q3SRoutes E.Ac E.p).map h2Q3SC) ∧
  h2q4Filled σ r (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length) covF

theorem H2q4C3.frame {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF l : List ℤ} {w : ℕ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hw : h2q4Wrote σ σ' r r' w l)
    (hb : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + covF.length ≤ w) :
    H2q4C3 E σ' r' covF := by
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := h
  refine ⟨by rw [hl 12 le_rfl (by omega)]; exact a12, by rw [hl 13 (by omega) (by omega)]; exact a13,
    by rw [hl 14 (by omega) (by omega)]; exact a14, by rw [hl 15 (by omega) (by omega)]; exact a15,
    by rw [hl 16 (by omega) le_rfl]; exact a16, ?_, ?_, ?_⟩
  · exact aC.frame (fun z _ hz => hw.2.1 z (Or.inl (by simp at hz; omega))) hw.2.2.1
  · exact aR.frame (fun z _ hz => hw.2.1 z (Or.inl (by simp at hz; omega))) hw.2.2.1
  · exact aV.frame (fun z _ hz => hw.2.1 z (Or.inl (by omega))) hw.2.2.1

theorem H2q4C3.extend {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF l : List ℤ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hw : h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
      (h2Q3SRoutes E.Ac E.p).length + covF.length) l) : H2q4C3 E σ' r' (covF ++ l) := by
  have hf := h.frame hl hw le_rfl
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hf
  exact ⟨a12, a13, a14, a15, a16, aC, aR, by
    have := (h.2.2.2.2.2.2.2).step (σ' := σ') (r' := r') hw
    exact this⟩

theorem H2q4C3.loc_eq {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {F F' : List ℤ}
    (h : H2q4C3 E σ r F) (h' : H2q4C3 E σ' r' F') : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y := by
  obtain ⟨a12, a13, a14, a15, a16, -⟩ := h
  obtain ⟨b12, b13, b14, b15, b16, -⟩ := h'
  intro y h1 h2
  have : y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 16 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [*]

/-- The pair words of a route. -/
def h2q4Full3 (E : H2q4SP) (q : Word E.U.n) : List ℤ := h2q4AppF (h2q4F3 E q) (5^E.U.n)

theorem h2q4Inner3_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (q : Word E.U.n) (i : ℕ) (covF : List ℤ) (nPt : ℕ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      covF.length : ℕ) : ℤ))
    (h17 : σ.loc 17 = h2Q3SC q) (h19 : ∃ c : ℕ, σ.loc 19 = c ∧ 2*c = covF.length)
    (hbnd : covF.length + (h2q4Full3 E q).length ≤ 2*nPt)
    (hnP : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt ≤
      E.s + h2Q3SWsCells E.U.n)
    (hnw : ((nPt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 8 (v 6) (h2q4Body3i A)) σ r
      (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6)
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧ σ'.loc 17 = h2Q3SC q ∧
        σ'.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          covF.length + (h2q4Full3 E q).length : ℕ) : ℤ) ∧
        (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4Full3 E q).length) ∧
        h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
          (h2Q3SRoutes E.Ac E.p).length + covF.length) (h2q4Full3 E q) ∧
        H2q4C3 E σ' r' (covF ++ h2q4Full3 E q) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hK : ((5^E.U.n : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h5) (le_trans hpw hword)
  obtain ⟨c0, hc0, hc0'⟩ := h19
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 8) (hr := 6) (ar := 11)
    (body := h2q4Body3i A) hS (5^E.U.n) (h2q4F3 E q)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + covF.length)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt)
    (by unfold h2q4Full3 at hbnd; omega)
    (fun j σ' r' => σ'.loc 7 = i ∧ σ'.loc 17 = h2Q3SC q ∧
      (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4AppF (h2q4F3 E q) j).length) ∧
      H2q4C3 E σ' r' covF)
    (((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30)) hK (by omega) (by omega)
    (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by simpa [Function.update_apply] using h.1,
      by simpa [Function.update_apply] using h.2.1,
      by obtain ⟨c, hc1, hc2⟩ := h.2.2.1; exact ⟨c, by simpa [Function.update_apply] using hc1, hc2⟩,
      h.2.2.2⟩)
    ⟨h7, h17, ⟨c0, hc0, by simpa [h2q4AppF_zero] using hc0'⟩, hC⟩ hS.l6 h11 ?_
  · refine (hloop.mono le_rfl ?_)
    rintro σ' r' ⟨f1, ⟨f2, f3, ⟨c, f4, f5⟩, f6⟩, -, f7, f8⟩
    refine ⟨f1, f2, f3, by simpa [h2q4Full3] using f7, ⟨c, f4, by simpa [h2q4Full3] using f5⟩,
      by simpa [h2q4Full3] using f8, ?_⟩
    exact hC.extend (hC.loc_eq f6) (by simpa [h2q4Full3] using f8)
  · intro j σ' r' hj hS' hP hc h6 h11' hcap
    obtain ⟨p7, p17, ⟨c, p19, p19'⟩, pC⟩ := hP
    have hmono := h2q4AppF_len_le (h2q4F3 E q) (show j ≤ 5^E.U.n from hj.le)
    have hcn : c + 1 ≤ nPt + 1 := by
      have := h2q4AppF_len_le (h2q4F3 E q) (show j ≤ 5^E.U.n from hj.le)
      unfold h2q4Full3 at hbnd; omega
    have hcnw : ((c + 1 : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hcn) hnw
    refine (h2q4Body3i_iends hR hQ hF hS' q j _ c hj hc h11' (by rw [p17]) p19
      (by omega) (by omega) hcnw).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, c4, c5, c6, c7⟩
    refine ⟨c1', c2', ⟨?_, c5, ⟨(σ''.loc 19).toNat, ?_, ?_⟩, ?_⟩, c2'.l6, c3, c6⟩
    · rw [c7 7 (by omega) (by omega) (by omega) (by omega)]; exact p7
    · have : 0 ≤ σ''.loc 19 := by omega
      exact (Int.toNat_of_nonneg this).symm
    · have : 0 ≤ σ''.loc 19 := by omega
      rw [h2q4AppF_succ]; simp; omega
    · refine pC.frame (fun y h1 h2 => ?_) c6 (by omega)
      exact c7 y (by omega) (by omega) (by omega) (by omega)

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
# H2 / Q3, samples P4 (`sets`): phase 3, the pair words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_range_getD {α : Type} (l : List α) (d : α) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem h2q4_fm_flat {α β : Type} (l : List ℕ) (w : ℕ → α) (P : α → Prop) [DecidablePred P]
    (q : α) (g : α × α → List β) :
    (((l.map w).filterMap fun b => if P b then some (q, b) else none).flatMap g) =
      l.flatMap (fun k => if P (w k) then g (q, w k) else []) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases h : P (w a)
    · rw [List.map_cons, List.filterMap_cons, if_pos h, List.flatMap_cons, List.flatMap_cons, ih,
        if_pos h]
    · rw [List.map_cons, List.filterMap_cons, if_neg h, List.flatMap_cons, ih, if_neg h,
        List.nil_append]

/-- The pair words of the route `q` as the flattened pair list. -/
theorem h2q4Full3_eq (E : H2q4SP) (q : Word E.U.n) :
    h2q4Full3 E q = (h2q4PairF E.ρ q).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2] := by
  unfold h2q4Full3 h2q4AppF h2q4F3 h2q4PairF
  rw [h2q3s4_allWords_eq, h2q4_fm_flat (P := fun b => E.U.Inc E.ρ q b)]

/-- The block of the outer round `i`. -/
def h2q4F3o (E : H2q4SP) (i : ℕ) : List ℤ :=
  h2q4Full3 E ((h2Q3SRoutes E.Ac E.p).getD i (fun _ => none))

theorem h2q4AppF_F3o (E : H2q4SP) :
    h2q4AppF (h2q4F3o E) (h2Q3SRoutes E.Ac E.p).length =
      (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2] := by
  rw [h2q4_covPairs_eq, List.flatMap_assoc]
  unfold h2q4AppF h2q4F3o
  conv_rhs => rw [← h2q4_range_getD (h2Q3SRoutes E.Ac E.p) (fun _ => none)]
  rw [List.flatMap_map]
  simp [h2q4Full3_eq]

theorem h2q4_len_pairWords {U : UnitSpec} (l : List (Word U.n × Word U.n)) :
    (l.flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; ring

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem H2q4C3.same {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} {covF : List ℤ}
    (h : H2q4C3 E σ r covF) (hl : ∀ y, 12 ≤ y → y ≤ 16 → σ'.loc y = σ.loc y)
    (hm : σ'.mem = σ.mem) (hr : r ⊆ r') : H2q4C3 E σ' r' covF := by
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := h
  refine ⟨by rw [hl 12 le_rfl (by omega)]; exact a12, by rw [hl 13 (by omega) (by omega)]; exact a13,
    by rw [hl 14 (by omega) (by omega)]; exact a14, by rw [hl 15 (by omega) (by omega)]; exact a15,
    by rw [hl 16 (by omega) le_rfl]; exact a16, ?_, ?_, ?_⟩
  · exact aC.frame (fun z _ _ => by rw [hm]) hr
  · exact aR.frame (fun z _ _ => by rw [hm]) hr
  · exact aV.frame (fun z _ _ => by rw [hm]) hr

theorem h2q4Body3o_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hS : H2q4SEnv E σ r)
    (i : ℕ) (hi : i < (h2Q3SRoutes E.Ac E.p).length) (covF : List ℤ) (nPt : ℕ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      covF.length : ℕ) : ℤ))
    (h19 : ∃ c : ℕ, σ.loc 19 = c ∧ 2*c = covF.length)
    (hbnd : covF.length + (h2q4F3o E i).length ≤ 2*nPt)
    (hnP : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + 2*nPt ≤
      E.s + h2Q3SWsCells E.U.n)
    (hnw : ((nPt + 1 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q4Body3o A) σ r
      (10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          covF.length + (h2q4F3o E i).length : ℕ) : ℤ) ∧
        (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = covF.length + (h2q4F3o E i).length) ∧
        h2q4Wrote σ σ' r r' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
          (h2Q3SRoutes E.Ac E.p).length + covF.length) (h2q4F3o E i) ∧
        H2q4C3 E σ' r' (covF ++ h2q4F3o E i) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set q := (h2Q3SRoutes E.Ac E.p).getD i (fun _ => none) with hq
  have hqi : q = (h2Q3SRoutes E.Ac E.p)[i] := by
    rw [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hcode : σ.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + i) = h2Q3SC q := by
    have := aR.1 i (by simpa using hi)
    rw [this]; simp [hqi]
  have hlive : ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + i : ℕ) : ℤ) ∈ r := by
    have := aR.2 i (by omega) (by simpa using hi)
    simpa using this
  have hnr := h2q4_routes_len E.Ac E.p
  have hcC := h2q4_cands_len E.Ac E.ρ E.p
  have hpl := h2q4_pairs_len E.Ac E.ρ E.p
  have hcells := h2q4_cells E.U.n _ _ _ hcC hnr hpl
  unfold h2q4Body3o
  have hn : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (i : ℤ)).toNat =
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + i := by omega
  refine IEnds.setAtThen' (h2Q3SC q) ?_ ?_ ?_ (by simp [Expr.cost] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
    omega
  · simp only [Expr.val, Op.eval, a14, h7, hn]; exact hcode
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simpa using hlive
  have hfo : h2q4F3o E i = h2q4Full3 E q := rfl
  rw [hfo] at hbnd ⊢
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  have hl1 : ∀ y, 12 ≤ y → y ≤ 16 → (Function.update σ.loc 17 (h2Q3SC q)) y = σ.loc y :=
    fun y h1 h2 => by simp [Function.update_of_ne (show y ≠ 17 by omega)]
  have hC1 : H2q4C3 E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r covF :=
    hC.same hl1 rfl subset_rfl
  have hin := h2q4Inner3_iends (lim := lim) (P := P) (d := d) hR hQ hF hS1 q i covF nPt hC1
    (by simp [Function.update_of_ne, h7]) (by simp [Function.update_of_ne, h11]) (by simp)
    (by obtain ⟨c, hc, hc'⟩ := h19; exact ⟨c, by simp [Function.update_of_ne, hc], hc'⟩)
    hbnd hnP hnw
  refine hin.mono (by simp [Expr.cost] <;> omega) ?_
  rintro σ' r' ⟨f1, f2, f3, f4, f5, f6, f7⟩
  exact ⟨f1, f2, f4, f5, h2q4Wrote.congr (σ2 := σ') f6 rfl rfl, f7⟩


/-- The state after phase 3. -/
def H2q4P3 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4SEnv E σ r ∧
    σ.loc 11 = ((E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    H2q4C3 E σ r ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])

theorem h2q4_cells_CRP {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ h2Q3SWsCells E.U.n := by
  have := h2q4_cells E.U.n _ _ _ (h2q4_cands_len E.Ac E.ρ E.p) (h2q4_routes_len E.Ac E.p)
    (h2q4_pairs_len E.Ac E.ρ E.p)
  generalize 5^E.U.n = N at this
  omega

theorem h2q4Phase3_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hP2 : H2q4P2 E σ r) :
    IEnds lim P d (h2q4Phase3 A) σ r
      (5^E.U.n*((10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))+8)+6+40)
      (H2q4P3 E) := by
  obtain ⟨hS, e11, e12, e13, e14, e15, e16, eC, eR⟩ := hP2
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hword := hF.ulim.2.2
  have hpw := h2q4_pow_word E.U.n E.U.L
  have h5 : 5^E.U.n ≤ 5^(E.U.n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcRP := h2q4_cells_CRP (E := E)
  have hnr := h2q4_routes_len E.Ac E.p
  have hK : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (le_trans hnr h5)) (le_trans hpw hword)
  have hnw' : (h2Q3SCovPairs E.Ac E.ρ E.p).length + 1 ≤ lim.space := by omega
  have hnw : ((((h2Q3SCovPairs E.Ac E.ρ E.p).length) + 1 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hnw') hsw
  unfold h2q4Phase3
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 19 0, σ.mem⟩ r :=
    hS.upd hF 19 _ (by omega) rfl rfl subset_rfl
  have hB : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      (h2q4AppF (h2q4F3o E) (h2Q3SRoutes E.Ac E.p).length).length ≤
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := by
    rw [h2q4AppF_F3o, h2q4_len_pairWords]
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := 16) (ar := 11)
    (body := h2q4Body3o A) hS1 (h2Q3SRoutes E.Ac E.p).length (h2q4F3o E)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length)
    (E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) hB
    (fun j σ' r' => (∃ c : ℕ, σ'.loc 19 = c ∧ 2*c = (h2q4AppF (h2q4F3o E) j).length) ∧
      H2q4C3 E σ' r' (h2q4AppF (h2q4F3o E) j))
    (10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) + (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6)) hK
    (by omega) (by omega) (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨by obtain ⟨c, hc1, hc2⟩ := h.1; exact ⟨c, by simpa [Function.update_apply] using hc1, hc2⟩,
      h.2.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl⟩)
    ⟨⟨0, by simp, by simp [h2q4AppF_zero]⟩,
      ⟨by simpa using e12, by simpa using e13, by simpa using e14, by simpa using e15,
        by simpa using e16, eC, eR, by simpa [h2q4AppF_zero] using h2q4Filled.nil _ r _⟩⟩
    (by simpa using e16) (by simpa using e11) ?_
  · have hT := Nat.mul_le_mul_right ((10 + (5^E.U.n*((((4 + c1*(E.U.n+1)) +
      (6 + c2*((E.U.n+1)*(E.U.L+2))) + 30))+8)+6))+8) hnr
    refine hloop.mono (by simp [Expr.cost] <;> omega) ?_
    rintro σ' r' ⟨f1, ⟨⟨c, f2, f2'⟩, fC⟩, f4, f5, f6⟩
    rw [h2q4AppF_F3o] at f2' fC f5
    rw [h2q4_len_pairWords] at f2' f5
    refine ⟨f1, by simpa using f5, ?_, fC⟩
    have : c = (h2Q3SCovPairs E.Ac E.ρ E.p).length := by omega
    rw [f2, this]
  · intro j σ' r' hj hS' hP hc h6 h11' hcap
    obtain ⟨⟨c, hc19, hc2⟩, hC⟩ := hP
    have hmono := h2q4AppF_len_le (h2q4F3o E) (show j+1 ≤ (h2Q3SRoutes E.Ac E.p).length from hj)
    have hbnd : (h2q4AppF (h2q4F3o E) j).length + (h2q4F3o E j).length ≤
        2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := by omega
    refine (h2q4Body3o_iends hR hQ hF hS' j hj _ _ hC hc h11' ⟨c, hc19, hc2⟩ hbnd (by omega)
      hnw).mono le_rfl ?_
    rintro σ'' r'' ⟨c1', c2', c3, ⟨c', c4, c5⟩, c6, c7⟩
    refine ⟨c2', c1', ⟨⟨c', c4, ?_⟩, ?_⟩, c7.2.2.2.2.1, c3, c6⟩
    · rw [h2q4AppF_succ]; simp; omega
    · rw [h2q4AppF_succ]; exact c7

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
# H2 / Q3, samples P4 (`sets`): phase 4 (the zero counters)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4AppF_zeros (K : ℕ) : h2q4AppF (fun _ => [0]) K = List.replicate K 0 := by
  induction K with
  | zero => simp [h2q4AppF_zero]
  | succ K ih => rw [h2q4AppF_succ, ih]; simp [List.replicate_succ']

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4ZeroBody_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (ad : ℕ) (had : σ.loc 11 = ad) (hsad : E.s ≤ ad)
    (hcap : ad + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.store (v 11) (k 0) ;; .set 11 (v 11 +' k 1)) σ r 12
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + 1 : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad [0] ∧ (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hn : ((ad : ℤ)).toNat = ad := by simp
  refine IEnds.storeThenP4 trivial (by simp [Expr.Safe]; omega) ?_ (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Limits.Addr, Expr.val, had]; omega
  have e11 : (v 11 : Expr).val σ = ad := by simp [Expr.val, had]
  simp only [e11, hn]
  refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, had, abs_le]; omega) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem ad ((k 0 : Expr).val σ)⟩ r
      (insert (ad : ℤ) r) ad [0] := by
    have := h2q4Wrote.single (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem ad ((k 0 : Expr).val σ)⟩)
      (r := r) (a := ad) (x := (k 0 : Expr).val σ) rfl rfl
    simpa [Expr.val] using this
  refine ⟨?_, by simp [Expr.val, Op.eval, had], hw1.congr rfl rfl, fun y hy => by simp [Function.update_of_ne hy]⟩
  refine hS.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
  · simp [Function.update_of_ne (show y ≠ 11 by omega)]
  · simp only [Function.update_apply]
    rw [if_neg]; omega

/-- The base address of the pair words. -/
def h2q4Base (E : H2q4SP) : ℕ :=
  E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length

/-- The appended-words state: the environment, the append pointer, the written block. -/
def H2q4D (E : H2q4SP) (σ : State) (r : Set ℤ) (covF : List ℤ) : Prop :=
  H2q4SEnv E σ r ∧ σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) ∧ H2q4C3 E σ r covF

theorem h2q4Zero_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hr : ℕ) (h7 : hr ≠ 7) (h11 : hr ≠ 11) (K : ℕ) (covF : List ℤ)
    (hD : H2q4D E σ r covF) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF.length + K ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Zero hr) σ r (K*(12+8)+6) fun σ' r' =>
      H2q4D E σ' r' (covF ++ List.replicate K 0) ∧
      (∀ y, y ≠ 7 → y ≠ 11 → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hKw : (K : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by unfold h2q4Base at hcap; omega : K ≤ lim.space)) hsw
  unfold h2q4Zero
  have hlenZ : ∀ j, (h2q4AppF (fun _ => [(0:ℤ)]) j).length = j := by
    intro j; rw [h2q4AppF_zeros]; simp
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := hr) (ar := 11)
    (body := .store (v 11) (k 0) ;; .set 11 (v 11 +' k 1)) hS K (fun _ => [(0:ℤ)])
    (h2q4Base E + covF.length) (h2q4Base E + covF.length + K) (by rw [hlenZ])
    (fun j σ' r' => H2q4C3 E σ' r' (covF ++ List.replicate j 0) ∧
      ∀ y, y ≠ 7 → y ≠ 11 → σ'.loc y = σ.loc y)
    12 hKw (by omega) h7 (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨h.1.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl,
      fun y h7' h11' => by simp [Function.update_apply, h7', h.2 y h7' h11']⟩)
    ⟨by simpa using hC, fun y _ _ => rfl⟩ hK (by simpa using e11) ?_
  · refine hloop.mono (by omega) ?_
    rintro σ' r' ⟨f1, ⟨f2, f3⟩, f4, f5, f6⟩
    refine ⟨⟨f1, ?_, f2⟩, f3⟩
    rw [f5, hlenZ]; simp; omega
  · intro j σ' r' hj hS' hP hc h6 h11' hcap'
    obtain ⟨pC, pF⟩ := hP
    rw [hlenZ] at h11' hcap'
    refine (h2q4ZeroBody_iends (lim := lim) (P := P) (d := d) hF hS' (h2q4Base E + covF.length + j)
      h11' (by unfold h2q4Base; omega) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4⟩
    have hlc : ∀ y, 12 ≤ y → y ≤ 16 → σ''.loc y = σ'.loc y := fun y h1 h2 => q4 y (by omega)
    have e : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
        (covF ++ List.replicate j 0).length = h2q4Base E + covF.length + j := by
      simp [h2q4Base]; omega
    refine ⟨by rw [q4 7 (by omega)]; simpa using hc, q1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := pC.extend (σ' := σ'') (r' := r'') (l := [0]) hlc (by rw [e]; exact q3)
      simpa [List.replicate_succ', List.append_assoc] using h1
    · intro y h7' h11'
      rw [q4 y h11', pF y h7' h11']
    · rw [q4 hr (by omega)]; exact h6
    · rw [q2, hlenZ]; simp [hlenZ]
    · simpa [hlenZ] using q3

/-- The pair words, then a second copy of the routes. -/
def h2q4PW (E : H2q4SP) : List ℤ :=
  (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
    (h2Q3SRoutes E.Ac E.p).map h2Q3SC

/-- Its length. -/
def h2q4PL (E : H2q4SP) : ℕ := 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length

theorem h2q4PW_len (E : H2q4SP) : (h2q4PW E).length = h2q4PL E := by
  unfold h2q4PW h2q4PL; rw [List.length_append, h2q4_len_pairWords]; simp

theorem h2q4_cells_u {E : H2q4SP} :
    14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length + h2q4PL E +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n + (h2Q3SRoutes E.Ac E.p).length +
      (h2Q3SRoutes E.Ac E.p).length + ((E.Ac.cands E.ρ E.p).length +
      (h2Q3SCovPairs E.Ac E.ρ E.p).length) ≤ h2Q3SWsCells E.U.n := by
  have hC := h2q4_cands_len E.Ac E.ρ E.p
  have hR := h2q4_routes_len E.Ac E.p
  have hP := h2q4_pairs_len E.Ac E.ρ E.p
  unfold h2q4PL h2Q3SWsCells
  have h25 : (25:ℕ)^E.U.n = 5^E.U.n*5^E.U.n := by rw [← mul_pow]; norm_num
  have h1 : 1 ≤ 5^E.U.n := Nat.one_le_pow _ _ (by norm_num)
  rw [h25]
  generalize 5^E.U.n = N at *
  nlinarith

theorem h2q4Phase4_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4PW E)) (e19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d h2q4Phase4 σ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).length*(12+8)+6+30)
      fun σ' r' => H2q4D E σ' r' (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 21 = ((h2q4Base E + h2q4PL E : ℕ) : ℤ) ∧
        σ'.loc 22 = ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
        σ'.loc 20 = σ.loc 20 := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hp5 : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Phase4
  refine IEnds.setAtThen' ((h2q4Base E + h2q4PL E : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, e11, h2q4PW_len]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 21 ((h2q4Base E + h2q4PL E : ℕ) : ℤ), σ.mem⟩ r :=
    hS.upd hF 21 _ (by omega) rfl rfl subset_rfl
  have hD1 : H2q4D E ⟨Function.update σ.loc 21 ((h2q4Base E + h2q4PL E : ℕ) : ℤ), σ.mem⟩ r (h2q4PW E) :=
    ⟨hS1, by simp [h2q4PW_len, h2q4Base] at e11 ⊢; simpa using e11,
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 21 by omega]) rfl subset_rfl⟩
  have hcap : h2q4Base E + (h2q4PW E).length + (h2Q3SCovPairs E.Ac E.ρ E.p).length ≤
      E.s + h2Q3SWsCells E.U.n := by
    rw [h2q4PW_len]; unfold h2q4Base; omega
  refine IEnds.seq _ (h2q4Zero_iends (lim := lim) (P := P) (d := d) hF 19 (by omega) (by omega)
    (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2q4PW E) hD1 (by simpa using e19) hcap) ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS2 : H2q4SEnv E ⟨Function.update σ1.loc 22 (σ1.loc 11), σ1.mem⟩ r1 :=
    g1.upd hF 22 _ (by omega) rfl rfl subset_rfl
  refine ⟨⟨hS2, ?_, g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 22 by omega]) rfl subset_rfl⟩, ?_, ?_, ?_, ?_⟩
  · simpa using g2
  · simp [g4 19 (by omega) (by omega), e19]
  · simp [g4 21 (by omega) (by omega)]
  · simp [g2, h2q4PW_len]
  · simp [g4 20 (by omega) (by omega)]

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
# H2 / Q3, samples P4 (`sets`): phase 5 helpers (the rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4_rd {σ : State} {r : Set ℤ} {a : ℕ} {F : List ℤ} (h : h2q4Filled σ r a F) (j : ℕ)
    (hj : j < F.length) : σ.mem (a + j) = F[j] ∧ ((a + j : ℕ) : ℤ) ∈ r :=
  ⟨by simpa using h.1 j (by simpa using hj), by simpa using h.2 j (by omega) (by simpa using hj)⟩

theorem h2q4_pw_get {α : Type} (f g : α → ℤ) (l : List α) (i : ℕ) (hi : i < l.length) :
    (∃ h : 2*i < (l.flatMap fun x => [f x, g x]).length,
      (l.flatMap fun x => [f x, g x])[2*i] = f l[i]) ∧
    (∃ h : 2*i+1 < (l.flatMap fun x => [f x, g x]).length,
      (l.flatMap fun x => [f x, g x])[2*i+1] = g l[i]) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < t.length := by simpa using hi
      obtain ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩ := ih i hi'
      refine ⟨⟨by simp; omega, ?_⟩, ⟨by simp; omega, ?_⟩⟩
      · have : 2*(i+1) = 2*i + 2 := by ring
        simp only [this, List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        simpa using e1
      · have : 2*(i+1)+1 = (2*i+1) + 2 := by ring
        simp only [this, List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ]
        simpa using e2

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem h2q4Push_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (vr : ℕ) (hvr : 11 < vr) (ad : ℕ) (had : σ.loc 11 = ad) (hsad : E.s ≤ ad)
    (hcap : ad + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.store (v 11) (v vr) ;; .set 11 (v 11 +' k 1)) σ r 12
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 11 = ((ad + 1 : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' ad [σ.loc vr] ∧ (∀ y, y ≠ 11 → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hn : ((ad : ℤ)).toNat = ad := by simp
  refine IEnds.storeThenP4 trivial (by simp [Expr.Safe]) ?_ (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Limits.Addr, Expr.val, had]; omega
  have e11 : (v 11 : Expr).val σ = ad := by simp [Expr.val, had]
  simp only [e11, hn]
  refine IEnds.set (by simp [Expr.Safe, Expr.val, Op.eval, had, abs_le]; omega) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem ad ((v vr : Expr).val σ)⟩ r
      (insert (ad : ℤ) r) ad [σ.loc vr] := by
    have := h2q4Wrote.single (σ := σ) (σ' := ⟨σ.loc, Function.update σ.mem ad ((v vr : Expr).val σ)⟩)
      (r := r) (a := ad) (x := (v vr : Expr).val σ) rfl rfl
    simpa [Expr.val] using this
  refine ⟨?_, by simp [Expr.val, Op.eval, had], hw1.congr rfl rfl, fun y hy => by simp [Function.update_of_ne hy]⟩
  refine hS.step hF.htop hF.wi (fun y hy => ?_) (fun z hz => ?_) (Set.subset_insert _ _)
  · simp [Function.update_of_ne (show y ≠ 11 by omega)]
  · simp only [Function.update_apply]
    rw [if_neg]; omega

/-- The row cost of phase 5. -/
def h2q4RowT (c2 n L N : ℕ) : ℕ := N*((8 + c2*((n+1)*(L+2)))+28)+6+60

theorem h2q4Row5a_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < (h2Q3SCovPairs E.Ac E.ρ E.p).length) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (hpre : ∃ T, covF = h2q4PW E ++ T) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5a A) σ r (h2q4RowT c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p
            ((h2Q3SCovPairs E.Ac E.ρ E.p)[i])) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  obtain ⟨T, hT⟩ := hpre
  set pr := (h2Q3SCovPairs E.Ac E.ρ E.p)[i] with hpr
  have hlenpw := h2q4PW_len E
  have hrd := fun j (hj : j < 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) =>
    h2q4_rd aV j (by rw [hT]; simp [hlenpw, h2q4PL]; omega)
  have hq : σ.mem (h2q4Base E + 2*i) = h2Q3SC pr.1 ∧ ((h2q4Base E + 2*i : ℕ) : ℤ) ∈ r := by
    have h1 := hrd (2*i) (by omega)
    obtain ⟨⟨hh, e⟩, -⟩ := h2q4_pw_get (fun qb : Word E.U.n × Word E.U.n => h2Q3SC qb.1)
      (fun qb => h2Q3SC qb.2) (h2Q3SCovPairs E.Ac E.ρ E.p) i hi
    refine ⟨?_, h1.2⟩
    have h1' : σ.mem (h2q4Base E + 2*i) = _ := h1.1
    rw [h1']
    simp only [hT]
    have hh2 : 2*i < ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
        (h2Q3SRoutes E.Ac E.p).map h2Q3SC).length := by
      have := hlenpw; simp only [h2q4PW, h2q4PL] at this ⊢; omega
    have hA : 2*i < (h2q4PW E).length := by rw [hlenpw]; unfold h2q4PL; omega
    rw [List.getElem_append_left hA]
    simp only [h2q4PW]
    rw [List.getElem_append_left hh]
    exact e
  have hb : σ.mem (h2q4Base E + 2*i + 1) = h2Q3SC pr.2 ∧ ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) ∈ r := by
    have h1 := hrd (2*i+1) (by omega)
    obtain ⟨-, ⟨hh, e⟩⟩ := h2q4_pw_get (fun qb : Word E.U.n × Word E.U.n => h2Q3SC qb.1)
      (fun qb => h2Q3SC qb.2) (h2Q3SCovPairs E.Ac E.ρ E.p) i hi
    have hlive : ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) ∈ r := by
      have h := h1.2
      have e : (h2q4Base E + 2*i + 1 : ℕ) = h2q4Base E + (2*i+1) := by omega
      rw [e]; exact h
    refine ⟨?_, hlive⟩
    have h1' : σ.mem (h2q4Base E + (2*i+1)) = _ := h1.1
    rw [← add_assoc] at h1'
    rw [h1']
    simp only [hT]
    have hh2 : 2*i+1 < ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
        (h2Q3SRoutes E.Ac E.p).map h2Q3SC).length := by
      have := hlenpw; simp only [h2q4PW, h2q4PL] at this ⊢; omega
    have hA : 2*i+1 < (h2q4PW E).length := by rw [hlenpw]; unfold h2q4PL; omega
    rw [List.getElem_append_left hA]
    simp only [h2q4PW]
    rw [List.getElem_append_left hh]
    exact e
  have hn1 : ((h2q4Base E : ℤ) + i + i).toNat = h2q4Base E + 2*i := by omega
  have hn2 : ((h2q4Base E : ℤ) + i + i + 1).toNat = h2q4Base E + 2*i + 1 := by omega
  have e15 : σ.loc 15 = (h2q4Base E : ℤ) := by rw [a15]; rfl
  have hbs : h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ lim.space := by
    unfold h2q4Base; omega
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5a
  refine IEnds.setAtThen' (h2Q3SC pr.1) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e15, h7, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, e15, h7, hn1]; exact hq.1
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, e15, h7, hn1]
    refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
    have e : ((h2q4Base E : ℤ) + i + i) = ((h2q4Base E + 2*i : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact hq.2
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC pr.1), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  have hC1 : H2q4C3 E ⟨Function.update σ.loc 17 (h2Q3SC pr.1), σ.mem⟩ r covF :=
    hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 17 by omega]) rfl subset_rfl
  have e15a : (Function.update σ.loc 17 (h2Q3SC pr.1)) 15 = (h2q4Base E : ℤ) := by
    simp [Function.update_apply, e15]
  have e7a : (Function.update σ.loc 17 (h2Q3SC pr.1)) 7 = (i : ℤ) := by
    simp [Function.update_apply, h7]
  refine IEnds.setAtThen' (h2Q3SC pr.2) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e15a, e7a, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, e15a, e7a, Nat.cast_one, hn2]
    exact hb.1
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, e15a, e7a, Nat.cast_one]
    refine ⟨by simp, ?_⟩
    have e : ((h2q4Base E : ℤ) + i + i + 1) = ((h2q4Base E + 2*i + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e]; exact hb.2
  have hS2 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28 (h2Q3SC pr.2), σ.mem⟩ r :=
    hS1.upd hF 28 _ (by omega) rfl rfl subset_rfl
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update (Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28
      (h2Q3SC pr.2)) 29 0, σ.mem⟩ r := hS2.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hl3 : ∀ y, y ≠ 17 → y ≠ 28 → y ≠ 29 → (Function.update (Function.update (Function.update σ.loc 17
      (h2Q3SC pr.1)) 28 (h2Q3SC pr.2)) 29 0) y = σ.loc y := fun y h1 h2 h3 => by
    simp [Function.update_apply, h1, h2, h3]
  have hws : h2q4Filled (⟨Function.update (Function.update (Function.update σ.loc 17 (h2Q3SC pr.1)) 28
      (h2Q3SC pr.2)) 29 0, σ.mem⟩ : State) r (E.s + 14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) := aC
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SCovSet E.Ac E.p pr)
    (fun l => l 17 = h2Q3SC pr.1 ∧ l 28 = h2Q3SC pr.2) (8 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by simpa [hl3 12 (by omega) (by omega) (by omega)] using a12)
    (by simpa [hl3 13 (by omega) (by omega) (by omega)] using a13) (by simp)
    ⟨by simp [Function.update_apply], by simp [Function.update_apply]⟩
    (fun l hl y hy z => ⟨by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl.1,
      by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl.2⟩)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_elig hQ hF hS' 17 28 9 10 pr.1 pr.2 ω hX.1 hX.2 h9).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SCovSet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) := Nat.mul_le_mul_right _ hnC
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h17 h28 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4])).mono_r g5
    rw [g2] at this
    simpa using this

theorem H2q4SEnv.sameMem {E : H2q4SP} {σ σ' : State} {r r' : Set ℤ} (h : H2q4SEnv E σ r)
    (hF : H2q4SFix E lim d) (hl : ∀ y < 7, σ'.loc y = σ.loc y) (hm : σ'.mem = σ.mem) (hr : r ⊆ r') :
    H2q4SEnv E σ' r' :=
  h.step hF.htop hF.wi hl (fun z _ => by rw [hm]) hr

/-- The row cost of phase 5 with the rank call. -/
def h2q4RowTb (c1 c2 n L N : ℕ) : ℕ := h2q4RowT c2 n L N + (4 + c1*(n+1))

theorem h2q4Row5b_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < 5^E.U.n) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5b A) σ r (h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p
            ((allWords E.U.n).getD i fun _ => none)) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set kw : Word E.U.n := (allWords E.U.n).getD i (fun _ => none) with hkw
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5b
  refine IEnds.seq _ (h2q4_call_rank hR hF hS 7 28 i h7 hi) ?_ (by simp [Expr.cost, h2q4RowTb, h2q4RowT] <;> omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1⟩
  have hl1' : ∀ y, y ≠ 28 → σ1.loc y = σ.loc y := fun y hy => by rw [hl1]; simp [Function.update_of_ne hy]
  have hk28 : σ1.loc 28 = h2Q3SC kw := by rw [hl1]; simp [h2Q3SC, h2Q3RankCode, hkw]
  have hS1 : H2q4SEnv E σ1 r1 := hS.sameMem hF (fun y hy => hl1' y (by omega)) hm1 hr1
  have hC1 : H2q4C3 E σ1 r1 covF := hC.same (fun y h1 h2 => hl1' y (by omega)) hm1 hr1
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowTb, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update σ1.loc 29 0, σ1.mem⟩ r1 :=
    hS1.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hws : h2q4Filled (⟨Function.update σ1.loc 29 0, σ1.mem⟩ : State) r1 (E.s + 14)
      ((E.Ac.cands E.ρ E.p).map h2Q3SC) := by
    have := aC.frame (σ' := σ1) (r' := r1) (fun z _ _ => by rw [hm1]) hr1
    exact this
  have hl3 : ∀ y, y ≠ 28 → y ≠ 29 → (Function.update σ1.loc 29 0) y = σ.loc y := fun y h1 h2 => by
    simp [Function.update_apply, h2, hl1' y h1]
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SKeySet E.Ac E.ρ E.p kw)
    (fun l => l 28 = h2Q3SC kw) (7 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by show (Function.update σ1.loc 29 0) 12 = _; rw [hl3 12 (by omega) (by omega)]; simpa using a12)
    (by show (Function.update σ1.loc 29 0) 13 = _; rw [hl3 13 (by omega) (by omega)]; simpa using a13) (by simp)
    (by simp [Function.update_apply, hk28])
    (fun l hl y hy z => by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_keyFits hQ hF hS' 9 28 10 ω kw h9 hX).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SKeySet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((7 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ hnC)
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowTb, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowTb, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h28 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4, ← hm1])).mono_r (hr1.trans g5)
    rw [g2] at this
    simpa using this

theorem h2q4Row5c_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hS : H2q4SEnv E σ r) (i : ℕ) (hi : i < (h2Q3SRoutes E.Ac E.p).length) (covF : List ℤ)
    (hC : H2q4C3 E σ r covF) (h7 : σ.loc 7 = i)
    (h11 : σ.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ))
    (hcap : h2q4Base E + covF.length + 1 ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (h2q4Row5c A) σ r (h2q4RowT c2 E.U.n E.U.L (5^E.U.n))
      fun σ' r' => H2q4SEnv E σ' r' ∧ σ'.loc 7 = i ∧
        σ'.loc 11 = ((h2q4Base E + (covF.length + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ σ' r r' (h2q4Base E + covF.length)
          [(((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p
            ((h2Q3SRoutes E.Ac E.p)[i])) : ℕ) : ℤ)] ∧
        (∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
          σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hnR := h2q4_routes_len E.Ac E.p
  have hC' := hC
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC'
  set q := (h2Q3SRoutes E.Ac E.p)[i] with hqd
  have hrd := h2q4_rd aR i (by simpa using hi)
  have hq : σ.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + i) = h2Q3SC q := by
    rw [hrd.1]; simp [hqd]
  have hn1 : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (i : ℤ)).toNat =
      E.s + 14 + (E.Ac.cands E.ρ E.p).length + i := by omega
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  unfold h2q4Row5c
  refine IEnds.setAtThen' (h2Q3SC q) ?_ ?_ ?_ (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
    have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · simp only [Expr.val, Op.eval, a14, h7, hn1]; exact hq
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn1]
    refine ⟨⟨trivial, trivial⟩, ?_⟩
    simpa using hrd.2
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 17 (h2Q3SC q), σ.mem⟩ r :=
    hS.upd hF 17 _ (by omega) rfl rfl subset_rfl
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost, h2q4RowT] <;> omega) ?_
  have hS3 : H2q4SEnv E ⟨Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0, σ.mem⟩ r :=
    hS1.upd hF 29 _ (by omega) rfl rfl subset_rfl
  have hl3 : ∀ y, y ≠ 17 → y ≠ 29 → (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) y
      = σ.loc y := fun y h1 h2 => by simp [Function.update_apply, h1, h2]
  have hws : h2q4Filled (⟨Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0, σ.mem⟩ : State) r
      (E.s + 14) ((E.Ac.cands E.ρ E.p).map h2Q3SC) := aC
  have hloop := h2q4CntLoop_iends (lim := lim) (P := P) (d := d) hS3 hF (E.Ac.cands E.ρ E.p) (E.s + 14)
    (h2Q3SRteSet E.Ac E.ρ E.p q)
    (fun l => l 17 = h2Q3SC q) (7 + c2*((E.U.n+1)*(E.U.L+2))) 0 hws
    (by omega) (by show (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) 12 = _
                   rw [hl3 12 (by omega) (by omega)]; simpa using a12)
    (by show (Function.update (Function.update σ.loc 17 (h2Q3SC q)) 29 0) 13 = _
        rw [hl3 13 (by omega) (by omega)]; simpa using a13) (by simp)
    (by simp [Function.update_apply])
    (fun l hl y hy z => by rcases hy with rfl | rfl | rfl | rfl <;> simpa [Function.update_apply] using hl)
    (by have h1 : (E.Ac.cands E.ρ E.p).length ≤ lim.space := by omega
        have h2 : ((E.Ac.cands E.ρ E.p).length : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h1) hsw
        simpa using h2)
    (fun ω hω σ' r' hS' hX h9 => by
      refine (h2q4_call_route hQ hF hS' 17 9 10 q ω hX h9).mono le_rfl ?_
      rintro σ'' r'' ⟨c1, c2', c3⟩
      refine ⟨by rw [c1]; simp [h2Q3SRteSet], c2', c3⟩)
  have hmul : (E.Ac.cands E.ρ E.p).length*((7 + c2*((E.U.n+1)*(E.U.L+2)))+28) ≤
      5^E.U.n*((8 + c2*((E.U.n+1)*(E.U.L+2)))+28) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_right _ hnC)
  refine IEnds.seq _ hloop ?_ (by simp [Expr.cost, h2q4RowT]; omega)
  rintro σ' r' ⟨g1, g2, g3, g4, g5⟩
  have g11 : σ'.loc 11 = ((h2q4Base E + covF.length : ℕ) : ℤ) := by
    rw [g3 11 (by omega) (by omega) (by omega) (by omega)]
    exact (hl3 11 (by omega) (by omega)).trans h11
  refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF g1 29 (by omega) (h2q4Base E + covF.length)
    g11 (by unfold h2q4Base; omega) hcap).mono (by simp [Expr.cost, h2q4RowT]; omega) ?_
  rintro σ'' r'' ⟨q1, q2, q3, q4⟩
  have hfr : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 17 → y ≠ 28 → y ≠ 29 →
      σ''.loc y = σ.loc y := fun y h8 h9 h10 h11' h17 h28 h29 => by
    rw [q4 y h11', g3 y h8 h9 h10 h29]
    exact hl3 y h17 h29
  refine ⟨q1, ?_, q2, ?_, hfr⟩
  · rw [hfr 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  · have := (q3.of_mem (σ0 := σ) (by rw [g4])).mono_r g5
    rw [g2] at this
    simpa using this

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
# H2 / Q3, samples P4 (`sets`): a generic row loop of phase 5
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4AppF_sing (G : ℕ → ℤ) (j : ℕ) :
    h2q4AppF (fun j => [G j]) j = (List.range j).map G := by
  induction j with
  | zero => simp [h2q4AppF_zero]
  | succ j ih => rw [h2q4AppF_succ, ih, List.range_succ]; simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers a row may change. -/
def h2q4Scratch (y : ℕ) : Prop := y = 7 ∨ y = 8 ∨ y = 9 ∨ y = 10 ∨ y = 11 ∨ y = 17 ∨ y = 28 ∨ y = 29

theorem h2q4RowLoop {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (body : Stmt) (hr : ℕ) (hr7 : ¬ h2q4Scratch hr) (K : ℕ) (G : ℕ → ℤ) (covF0 : List ℤ)
    (Trow : ℕ) (hD : H2q4D E σ r covF0) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF0.length + K ≤ E.s + h2Q3SWsCells E.U.n)
    (hKw : (K : ℤ) ≤ lim.word)
    (hrow : ∀ j (σ' : State) (r' : Set ℤ), j < K → H2q4SEnv E σ' r' →
      H2q4C3 E σ' r' (covF0 ++ (List.range j).map G) → σ'.loc 7 = j →
      σ'.loc 11 = ((h2q4Base E + (covF0.length + j) : ℕ) : ℤ) →
      h2q4Base E + (covF0.length + j) + 1 ≤ E.s + h2Q3SWsCells E.U.n →
      IEnds lim P d body σ' r' Trow fun σ'' r'' => H2q4SEnv E σ'' r'' ∧ σ''.loc 7 = j ∧
        σ''.loc 11 = ((h2q4Base E + (covF0.length + j + 1) : ℕ) : ℤ) ∧
        h2q4Wrote σ' σ'' r' r'' (h2q4Base E + (covF0.length + j)) [G j] ∧
        (∀ y, ¬ h2q4Scratch y → σ''.loc y = σ'.loc y)) :
    IEnds lim P d (Stmt.for 7 (v hr) body) σ r (K*(Trow+8)+6) fun σ' r' =>
      H2q4D E σ' r' (covF0 ++ (List.range K).map G) ∧
      (∀ y, ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have hlen : ∀ j, (h2q4AppF (fun j => [G j]) j).length = j := by
    intro j; rw [h2q4AppF_sing]; simp
  have hloop := h2q4AppendLoop (lim := lim) (P := P) (d := d) (E := E) (i := 7) (hr := hr) (ar := 11)
    (body := body) hS K (fun j => [G j]) (h2q4Base E + covF0.length) (h2q4Base E + covF0.length + K)
    (by rw [hlen])
    (fun j σ' r' => H2q4C3 E σ' r' (covF0 ++ h2q4AppF (fun j => [G j]) j) ∧
      ∀ y, ¬ h2q4Scratch y → σ'.loc y = σ.loc y)
    Trow hKw (by omega) (by intro h; apply hr7; simp [h2q4Scratch, h]) (by omega) hF.htop hF.wi
    (fun j σ' r' v h => ⟨h.1.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 7 by omega]) rfl subset_rfl,
      fun y hy => by
        show (Function.update σ'.loc 7 v) y = σ.loc y
        rw [show (Function.update σ'.loc 7 v) y = σ'.loc y by
          simp [Function.update_apply, show y ≠ 7 by intro h; apply hy; simp [h2q4Scratch, h]]]
        exact h.2 y hy⟩)
    ⟨by simpa [h2q4AppF_zero] using hC, fun y _ => rfl⟩ hK (by simpa using e11) ?_
  · refine hloop.mono (by omega) ?_
    rintro σ' r' ⟨f1, ⟨f2, f3⟩, f4, f5, f6⟩
    refine ⟨⟨f1, ?_, by rw [h2q4AppF_sing] at f2; exact f2⟩, f3⟩
    rw [hlen] at f5; rw [f5]; simp; ring
  · intro j σ' r' hj hS' hP hc h6 h11' hcap'
    obtain ⟨pC, pF⟩ := hP
    rw [hlen] at h11' hcap'
    have hc' : covF0 ++ h2q4AppF (fun j => [G j]) j = covF0 ++ (List.range j).map G := by
      rw [h2q4AppF_sing]
    rw [hc'] at pC
    have hbase : h2q4Base E + covF0.length + j = h2q4Base E + (covF0.length + j) := by omega
    refine (hrow j σ' r' hj hS' pC hc (by rw [h11', hbase]) (by omega)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    have hlc : ∀ y, 12 ≤ y → y ≤ 16 → σ''.loc y = σ'.loc y := fun y h1 h2 => q5 y (by
      intro h; simp [h2q4Scratch] at h; omega)
    have hw : h2q4Wrote σ' σ'' r' r'' (E.s + 14 + (E.Ac.cands E.ρ E.p).length +
        (h2Q3SRoutes E.Ac E.p).length + (covF0 ++ (List.range j).map G).length) [G j] := by
      have : E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length +
          (covF0 ++ (List.range j).map G).length = h2q4Base E + (covF0.length + j) := by
        simp [h2q4Base]
      rw [this]; exact q4
    refine ⟨q2, q1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have h1 := pC.extend hlc hw
      rw [h2q4AppF_succ, h2q4AppF_sing]
      simpa using h1
    · intro y hy
      rw [q5 y hy]; exact pF y hy
    · rw [q5 hr hr7]; exact h6
    · rw [q3, hlen]; simp; ring
    · simpa [hlen, hbase] using q4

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
# H2 / Q3, samples P4 (`sets`): the zero tails and the three count loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

/-- Record the pointer, append `K` zeros, record the next pointer. -/
theorem h2q4Tail_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (pa pb hr : ℕ) (hpa : 17 ≤ pa) (hpb : 17 ≤ pb) (hpa7 : ¬ h2q4Scratch pa) (hpb7 : ¬ h2q4Scratch pb)
    (hr7 : ¬ h2q4Scratch hr) (hapb : pa ≠ pb) (hra : hr ≠ pa) (hrb : hr ≠ pb)
    (K : ℕ) (covF : List ℤ)
    (hD : H2q4D E σ r covF) (hK : σ.loc hr = K)
    (hcap : h2q4Base E + covF.length + K ≤ E.s + h2Q3SWsCells E.U.n) :
    IEnds lim P d (.set pa (v 11) ;; h2q4Zero hr ;; .set pb (v 11)) σ r (K*(12+8)+6+30)
      fun σ' r' => H2q4D E σ' r' (covF ++ List.replicate K 0) ∧
        σ'.loc pa = ((h2q4Base E + covF.length : ℕ) : ℤ) ∧
        σ'.loc pb = ((h2q4Base E + (covF.length + K) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ pa → y ≠ pb → σ'.loc y = σ.loc y) := by
  obtain ⟨hS, e11, hC⟩ := hD
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  refine IEnds.setAtThen' ((h2q4Base E + covF.length : ℕ) : ℤ) (by simp [Expr.Safe])
    (by simp [Expr.val, e11]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc pa ((h2q4Base E + covF.length : ℕ) : ℤ), σ.mem⟩ r :=
    hS.upd hF pa _ (by omega) rfl rfl subset_rfl
  have hD1 : H2q4D E ⟨Function.update σ.loc pa ((h2q4Base E + covF.length : ℕ) : ℤ), σ.mem⟩ r covF :=
    ⟨hS1, by simp [Function.update_apply, e11, show (11:ℕ) ≠ pa by intro h; apply hpa7; simp [h2q4Scratch, ← h]],
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ pa by omega]) rfl subset_rfl⟩
  refine IEnds.seq _ (h2q4Zero_iends (lim := lim) (P := P) (d := d) hF hr (by intro h; apply hr7; simp [h2q4Scratch, h])
    (by intro h; apply hr7; simp [h2q4Scratch, h]) K covF hD1
    (by show (Function.update σ.loc pa _) hr = _; rw [Function.update_of_ne hra]; exact hK) hcap) ?_
    (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  have hS2 : H2q4SEnv E ⟨Function.update σ1.loc pb (σ1.loc 11), σ1.mem⟩ r1 :=
    g1.upd hF pb _ (by omega) rfl rfl subset_rfl
  refine ⟨⟨hS2, by simpa [Function.update_apply, show (11:ℕ) ≠ pb by intro h; apply hpb7; simp [h2q4Scratch, ← h]] using g2,
    g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ pb by omega]) rfl subset_rfl⟩, ?_, ?_, ?_⟩
  · simp [Function.update_apply, g4 pa (by intro h; apply hpa7; simp [h2q4Scratch, h]) (by intro h; apply hpa7; simp [h2q4Scratch, h]), hapb]
  · simp [g2]
  · intro y h7 h11 hya hyb
    simp [Function.update_apply, hyb, g4 y h7 h11, hya]

/-- The count of the `j`-th cover set. -/
def h2q4G5a (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p
    ((h2Q3SCovPairs E.Ac E.ρ E.p).getD j (fun _ => none, fun _ => none))) : ℕ) : ℤ)

/-- The count of the `j`-th key cap. -/
def h2q4G5b (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p
    ((allWords E.U.n).getD j fun _ => none)) : ℕ) : ℤ)

/-- The count of the `j`-th route cap. -/
def h2q4G5c (E : H2q4SP) (j : ℕ) : ℤ :=
  (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p
    ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) : ℕ) : ℤ)

theorem h2q4Phase5a_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P) {E : H2q4SP} {σ : State} {r : Set ℤ}
    (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0))
    (h19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d (h2q4Phase5a A) σ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).length*(h2q4RowT c2 E.U.n E.U.L (5^E.U.n)+8)+6 +
        (5^E.U.n*(12+8)+6+30))
      fun σ' r' => H2q4D E σ' r' (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
          (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) ++ List.replicate (5^E.U.n) 0) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 23 = ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
        σ'.loc 24 = ((h2q4Base E + ((h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n) : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 23 → y ≠ 24 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hlpw := h2q4PW_len E
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  unfold h2q4Phase5a
  have hnP : (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SCovPairs E.Ac E.ρ E.p).length ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5a A) 19
    (by simp [h2q4Scratch]) (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2q4G5a E)
    (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0)
    (h2q4RowT c2 E.U.n E.U.L (5^E.U.n)) hD h19
    (by simp [hlpw]; unfold h2q4Base; omega) hnP ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5a_iends hQ hF hS' j hj _ hC' ⟨List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
      (List.range j).map (h2q4G5a E), by simp⟩ h7 (by simpa [add_assoc] using h11) (by simpa [add_assoc] using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · have hjj := List.getD_eq_getElem (h2Q3SCovPairs E.Ac E.ρ E.p) (fun _ => none, fun _ => none) hj
      simpa [h2q4G5a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    have hlen4 : (h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
        (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E)).length =
        (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) := by simp [hlpw]; omega
    refine (h2q4Tail_iends (lim := lim) (P := P) (d := d) hF 23 24 6 (by omega) (by omega)
      (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by omega) (by omega)
      (by omega) (5^E.U.n) _ ⟨g1, g2, g3⟩ (by rw [g1.l6]) (by rw [hlen4]; unfold h2q4Base; omega)).mono
      (by omega) ?_
    rintro σ2 r2 ⟨q1, q2, q3, q4⟩
    refine ⟨q1, ?_, ?_, ?_, ?_⟩
    · rw [q4 19 (by omega) (by omega) (by omega) (by omega)]
      exact (g4 19 (by simp [h2q4Scratch])).trans h19
    · rw [q2, hlen4]
    · rw [q3, hlen4]
    · intro y h7 h11 h23 h24 hy
      rw [q4 y h7 h11 h23 h24]
      exact g4 y hy

/-- The list after phase 5a. -/
def h2q4Y1 (E : H2q4SP) : List ℤ :=
  h2q4PW E ++ List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0 ++
    (List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) ++ List.replicate (5^E.U.n) 0

theorem h2q4Y1_len (E : H2q4SP) :
    (h2q4Y1 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n := by
  unfold h2q4Y1; simp [h2q4PW_len]; omega

/-- The list after phase 5b. -/
def h2q4Y2 (E : H2q4SP) : List ℤ :=
  h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E) ++ List.replicate (h2Q3SRoutes E.Ac E.p).length 0

theorem h2q4Y2_len (E : H2q4SP) :
    (h2q4Y2 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length := by
  unfold h2q4Y2; simp [h2q4Y1_len]; omega

theorem h2q4Phase5b_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4Y1 E)) :
    IEnds lim P d (h2q4Phase5b A) σ r
      (5^E.U.n*(h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n)+8)+6 +
        ((h2Q3SRoutes E.Ac E.p).length*(12+8)+6+30) + 10)
      fun σ' r' => H2q4D E σ' r' (h2q4Y2 E) ∧
        σ'.loc 25 = ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ) ∧
        σ'.loc 26 = ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 25 → y ≠ 26 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  have hy1 := h2q4Y1_len E
  have hnR := h2q4_routes_len E.Ac E.p
  unfold h2q4Phase5b
  have hNw : (((5^E.U.n : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 5^E.U.n ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5b A) 6
    (by simp [h2q4Scratch]) (5^E.U.n) (h2q4G5b E)
    (h2q4Y1 E) (h2q4RowTb c1 c2 E.U.n E.U.L (5^E.U.n)) hD hS.l6
    (by rw [hy1]; unfold h2q4Base; omega) hNw ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5b_iends hR hQ hF hS' j hj _ hC' h7 (by simpa using h11) (by simpa using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simpa [h2q4G5b, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    have hlen4 : (h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E)).length =
        (h2q4Y1 E).length + 5^E.U.n := by simp
    refine (h2q4Tail_iends (lim := lim) (P := P) (d := d) hF 25 26 16 (by omega) (by omega)
      (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by simp [h2q4Scratch]) (by omega) (by omega)
      (by omega) (h2Q3SRoutes E.Ac E.p).length _ ⟨g1, g2, g3⟩ ?_ ?_).mono (by omega) ?_
    · rw [g4 16 (by simp [h2q4Scratch])]
      have := hC.2.2.2.2.1
      simpa using this
    · rw [hlen4, hy1]; unfold h2q4Base; omega
    · rintro σ2 r2 ⟨q1, q2, q3, q4⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · have : h2q4Y2 E = h2q4Y1 E ++ (List.range (5^E.U.n)).map (h2q4G5b E) ++
            List.replicate (h2Q3SRoutes E.Ac E.p).length 0 := rfl
        rw [this]; exact q1
      · rw [q2, hlen4]; ring_nf
      · rw [q3, hlen4]; simp [h2q4Y2_len, hy1]
      · intro y h7 h11 h25 h26 hy
        rw [q4 y h7 h11 h25 h26]
        exact g4 y hy

/-- The final list of the stored words after the pair words. -/
def h2q4Y3 (E : H2q4SP) : List ℤ :=
  h2q4Y2 E ++ (List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E)

theorem h2q4Y3_len (E : H2q4SP) :
    (h2q4Y3 E).length = (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length + (h2Q3SRoutes E.Ac E.p).length := by
  unfold h2q4Y3; simp [h2q4Y2_len]

theorem h2q4Phase5c_iends {c2 : ℕ} (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hD : H2q4D E σ r (h2q4Y2 E)) :
    IEnds lim P d (h2q4Phase5c A) σ r
      ((h2Q3SRoutes E.Ac E.p).length*(h2q4RowT c2 E.U.n E.U.L (5^E.U.n)+8)+6 + 10)
      fun σ' r' => H2q4D E σ' r' (h2q4Y3 E) ∧
        σ'.loc 27 = ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ) ∧
        (∀ y, y ≠ 7 → y ≠ 11 → y ≠ 27 → ¬ h2q4Scratch y → σ'.loc y = σ.loc y) := by
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hD0 := hD
  obtain ⟨hS, e11, hC⟩ := hD0
  have hy2 := h2q4Y2_len E
  have hnR := h2q4_routes_len E.Ac E.p
  unfold h2q4Phase5c
  have hRw : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SRoutes E.Ac E.p).length ≤ lim.space)) hsw
  refine IEnds.seq _ (h2q4RowLoop (lim := lim) (P := P) (d := d) hF (h2q4Row5c A) 16
    (by simp [h2q4Scratch]) (h2Q3SRoutes E.Ac E.p).length (h2q4G5c E)
    (h2q4Y2 E) (h2q4RowT c2 E.U.n E.U.L (5^E.U.n)) hD hC.2.2.2.2.1
    (by rw [hy2]; unfold h2q4Base; omega) hRw ?_) ?_ (by omega)
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    refine (h2q4Row5c_iends hQ hF hS' j hj _ hC' h7 (by simpa using h11) (by simpa using hcap)).mono le_rfl ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, by simpa [add_assoc] using q3, ?_, fun y hy => q5 y ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
    · simpa [h2q4G5c, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, add_assoc] using q4
    all_goals (intro h; apply hy; simp [h2q4Scratch, h])
  · rintro σ1 r1 ⟨⟨g1, g2, g3⟩, g4⟩
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    have hS2 : H2q4SEnv E ⟨Function.update σ1.loc 27 (σ1.loc 11), σ1.mem⟩ r1 :=
      g1.upd hF 27 ((v 11 : Expr).val σ1) (by omega) (by simp [Expr.val]) rfl subset_rfl
    refine ⟨⟨hS2, by simpa [Function.update_apply, Expr.val, h2q4Y3, add_assoc] using g2,
      g3.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 27 by omega]) rfl subset_rfl⟩, ?_, ?_⟩
    · simp [g2, h2q4Y3]
    · intro y h7 h11 h27 hy
      simp [Function.update_apply, h27, g4 y hy]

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
# H2 / Q3, samples P4 (`sets`): the header
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q4Hdr_iends {E : H2q4SP} (hF : H2q4SFix E lim d) :
    ∀ (ys : List ℕ) (j : ℕ) (σ : State) (r : Set ℤ), H2q4SEnv E σ r → j + ys.length ≤ 14 →
      IEnds lim P d (h2q4Hdr ys j) σ r (ys.length*14+4) fun σ' r' =>
        H2q4SEnv E σ' r' ∧ σ'.loc = σ.loc ∧
          h2q4Wrote σ σ' r r' (E.s + j) (ys.map σ.loc) := by
  intro ys
  induction ys with
  | nil =>
    intro j σ r hS _
    exact IEnds.skip ⟨hS, rfl, by simpa using h2q4Wrote.refl σ r (E.s + j)⟩
  | cons y ys ih =>
    intro j σ r hS hj
    have h100 := hF.ulim.1.const_le
    have hsw := hF.ulim.1.space_le
    have hsp := hF.sp
    have hcells : 16 ≤ h2Q3SWsCells E.U.n := by unfold h2Q3SWsCells; omega
    have ha : ((v 3 +' k j : Expr).val σ) = ((E.s + j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, hS.l3]
    have hn : ((E.s + j : ℕ) : ℤ).toNat = E.s + j := by simp
    unfold h2q4Hdr
    simp only [List.length_cons] at hj ⊢
    refine IEnds.storeThenP4 (by simp [Expr.Safe, Expr.val, hS.l3, Limits.Addr, abs_le]; omega)
      trivial ?_ ?_ (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    · rw [ha]; simp [Limits.Addr]; omega
    · simp [OracleNativeExpressionReads]
    have hS1 : H2q4SEnv E ⟨σ.loc, Function.update σ.mem (E.s + j) (σ.loc y)⟩ (insert ((E.s + j : ℕ) : ℤ) r) := by
      refine hS.step hF.htop hF.wi (fun _ _ => rfl) (fun z hz => ?_) (Set.subset_insert _ _)
      simp only [Function.update_apply]
      rw [if_neg]; omega
    have hw1 : h2q4Wrote σ ⟨σ.loc, Function.update σ.mem (E.s + j) (σ.loc y)⟩ r
        (insert ((E.s + j : ℕ) : ℤ) r) (E.s + j) [σ.loc y] :=
      h2q4Wrote.single (σ := σ) rfl rfl
    simp only [ha, hn]
    refine (ih (j+1) _ _ hS1 (by omega)).mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r' ⟨q1, q2, q3⟩
    refine ⟨q1, q2, ?_⟩
    have := hw1.append (σ'' := σ') (m := ys.map σ.loc) (by simpa [q2, add_assoc] using q3)
    simpa using this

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
# H2 / Q3, samples P4 (`sets`): phases 4 and 5 together
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

theorem IEnds.withSub {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d s σ r T Q) : IEnds lim P d s σ r T fun σ' r' => Q σ' r' ∧ r ⊆ r' := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  exact ⟨σ', c, r', he, hc, hq, he.keeps⟩

set_option maxHeartbeats 2000000 in
/-- Phase 3c. -/
theorem h2q4Phase3c_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hP3 : H2q4P3 E σ r) :
    IEnds lim P d h2q4Phase3c σ r
      ((h2Q3SRoutes E.Ac E.p).length*(30+8)+6+10)
      fun σ' r' => H2q4D E σ' r' (h2q4PW E) ∧
        σ'.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
        σ'.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) := by
  obtain ⟨hS, e11, e19, hC⟩ := hP3
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hp5 : (0:ℤ) ≤ ((5:ℕ):ℤ)^E.U.n := by positivity
  have hp5' : (0:ℤ) ≤ (5:ℤ)^E.U.n := by positivity
  have hnR := h2q4_routes_len E.Ac E.p
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hlpw : (h2q4PW E) = (h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2]) ++
      (List.range (h2Q3SRoutes E.Ac E.p).length).map
        (fun j => h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) := by
    unfold h2q4PW
    congr 1
    conv_lhs => rw [← h2q4_range_getD (h2Q3SRoutes E.Ac E.p) (fun _ => none)]
    rw [List.map_map]
    rfl
  have hD : H2q4D E σ r ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) :=
    ⟨hS, by rw [e11, h2q4_len_pairWords]; rfl, hC⟩
  have hlen0 : ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])).length =
      2*(h2Q3SCovPairs E.Ac E.ρ E.p).length := h2q4_len_pairWords _
  have hRw : (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : (h2Q3SRoutes E.Ac E.p).length ≤ lim.space)) hsw
  unfold h2q4Phase3c
  have hpl : ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) = σ.loc 11 := by
    rw [e11]; rfl
  refine IEnds.setAtThen' (σ.loc 11) (by simp [Expr.Safe]) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  have hS0 : H2q4SEnv E ⟨Function.update σ.loc 20 (σ.loc 11), σ.mem⟩ r :=
    hS.upd hF 20 _ (by omega) rfl rfl subset_rfl
  have hD : H2q4D E ⟨Function.update σ.loc 20 (σ.loc 11), σ.mem⟩ r
      ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) :=
    ⟨hS0, by simpa [Function.update_apply] using hD.2.1,
      hC.same (fun y h1 h2 => by simp [Function.update_apply, show y ≠ 20 by omega]) rfl subset_rfl⟩
  refine (h2q4RowLoop (lim := lim) (P := P) (d := d) hF
    (.set 17 (M (v 14 +' v 7)) ;; .store (v 11) (v 17) ;; .set 11 (v 11 +' k 1)) 16
    (by simp [h2q4Scratch]) (h2Q3SRoutes E.Ac E.p).length
    (fun j => h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none))
    ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) 30 hD
    (by simpa using hC.2.2.2.2.1) (by rw [hlen0]; unfold h2q4Base; omega) hRw ?_).mono (by simp [Expr.cost] <;> omega) ?_
  · intro j σ' r' hj hS' hC' h7 h11 hcap
    have hC'' := hC'
    obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC''
    have hrd := h2q4_rd aR j (by simpa using hj)
    have hq : σ'.mem (E.s + 14 + (E.Ac.cands E.ρ E.p).length + j) =
        h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none) := by
      rw [hrd.1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have hn1 : (((E.s + 14 + (E.Ac.cands E.ρ E.p).length : ℕ) : ℤ) + (j : ℤ)).toNat =
        E.s + 14 + (E.Ac.cands E.ρ E.p).length + j := by omega
    refine IEnds.setAtThen' (h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)) ?_ ?_ ?_
      (by simp [Expr.cost] <;> omega) ?_
    · simp [Expr.Safe, Expr.val, Op.eval, a14, h7, Limits.Addr, abs_le]
      have hw : ((lim.space : ℕ) : ℤ) ≤ lim.word := hsw
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
    · simp only [Expr.val, Op.eval, a14, h7, hn1]; exact hq
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, a14, h7, hn1]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      simpa using hrd.2
    have hS1 : H2q4SEnv E ⟨Function.update σ'.loc 17 (h2Q3SC ((h2Q3SRoutes E.Ac E.p).getD j fun _ => none)), σ'.mem⟩ r' :=
      hS'.upd hF 17 _ (by omega) rfl rfl subset_rfl
    refine (h2q4Push_iends (lim := lim) (P := P) (d := d) hF hS1 17 (by omega)
      (h2q4Base E + (((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])).length + j))
      (by simpa [Function.update_apply] using h11) (by unfold h2q4Base; omega) hcap).mono
      (by simp [Expr.cost] <;> omega) ?_
    rintro σ'' r'' ⟨q1, q2, q3, q4⟩
    refine ⟨q1, ?_, q2, ?_, ?_⟩
    · rw [q4 7 (by omega)]; simpa [Function.update_apply] using h7
    · have := q3.of_mem (σ0 := σ') rfl
      simpa [Function.update_apply] using this
    · intro y hy
      rw [q4 y (by intro h; apply hy; simp [h2q4Scratch, h])]
      simp [Function.update_apply, show y ≠ 17 by intro h; apply hy; simp [h2q4Scratch, h]]
  · rintro σ' r' ⟨f1, f2⟩
    rw [← hlpw] at f1
    refine ⟨f1, ?_, ?_⟩
    · rw [f2 19 (by simp [h2q4Scratch])]; simpa [Function.update_apply] using e19
    · rw [f2 20 (by simp [h2q4Scratch])]; simpa [Function.update_apply] using hpl.symm

/-- The registers after phases 4 and 5. -/
def H2q4P5 (E : H2q4SP) (σ : State) (r : Set ℤ) : Prop :=
  H2q4D E σ r (h2q4Y3 E) ∧
    σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ) ∧
    σ.loc 21 = ((h2q4Base E + h2q4PL E : ℕ) : ℤ) ∧
    σ.loc 22 = ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
    σ.loc 23 = ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ) ∧
    σ.loc 24 = ((h2q4Base E + ((h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) + 5^E.U.n) : ℕ) : ℤ) ∧
    σ.loc 25 = ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ) ∧
    σ.loc 26 = ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ) ∧
    σ.loc 27 = ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ)

/-- The time of phases 4 and 5. -/
def h2q4T45 (c1 c2 n L nP nR : ℕ) : ℕ :=
  (nP*(12+8)+6+30) +
  (nP*(h2q4RowT c2 n L (5^n)+8)+6 + (5^n*(12+8)+6+30)) +
  (5^n*(h2q4RowTb c1 c2 n L (5^n)+8)+6 + (nR*(12+8)+6+30) + 10) +
  (nR*(h2q4RowT c2 n L (5^n)+8)+6 + 10)

theorem h2q4Phase45_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d) (hD : H2q4D E σ r (h2q4PW E))
    (h19 : σ.loc 19 = (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ))
    (h20 : σ.loc 20 = ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ)) :
    IEnds lim P d (h2q4Phase4 ;; h2q4Phase5 A) σ r
      (h2q4T45 c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length)
      (H2q4P5 E) := by
  unfold h2q4Phase5 h2q4T45
  refine IEnds.seq _ (h2q4Phase4_iends hF hD h19) ?_ (by omega)
  rintro σ1 r1 ⟨g1, g2, g3, g4, g5⟩
  refine IEnds.seq _ (h2q4Phase5a_iends hQ hF g1 g2) ?_ (by omega)
  rintro σ2 r2 ⟨h1, h2, h3, h4, h5⟩
  have hl : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 23 → y ≠ 24 → ¬ h2q4Scratch y → σ2.loc y = σ1.loc y := h5
  refine IEnds.seq _ (h2q4Phase5b_iends hR hQ hF h1) ?_ (by omega)
  rintro σ3 r3 ⟨k1, k2, k3, k4⟩
  refine (h2q4Phase5c_iends hQ hF k1).mono (by omega) ?_
  rintro σ4 r4 ⟨m1, m2, m3⟩
  have nS : ∀ y, y = 19 ∨ y = 20 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24 ∨ y = 25 ∨ y = 26 → ¬ h2q4Scratch y := by
    intro y hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [h2q4Scratch]
  have f3 : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 25 → y ≠ 26 → ¬ h2q4Scratch y → σ3.loc y = σ2.loc y := k4
  have f4 : ∀ y, y ≠ 7 → y ≠ 11 → y ≠ 27 → ¬ h2q4Scratch y → σ4.loc y = σ3.loc y := m3
  have e : ∀ y, (y = 19 ∨ y = 21 ∨ y = 22 ∨ y = 23 ∨ y = 24) → σ4.loc y = σ1.loc y ∨ True := fun _ _ => Or.inr trivial
  refine ⟨m1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m2⟩
  · rw [f4 19 (by omega) (by omega) (by omega) (nS 19 (by simp)), f3 19 (by omega) (by omega) (by omega) (by omega) (nS 19 (by simp)), h2]
  · rw [f4 20 (by omega) (by omega) (by omega) (nS 20 (by simp)), f3 20 (by omega) (by omega) (by omega) (by omega) (nS 20 (by simp)),
      hl 20 (by omega) (by omega) (by omega) (by omega) (nS 20 (by simp)), g5, h20]
  · rw [f4 21 (by omega) (by omega) (by omega) (nS 21 (by simp)), f3 21 (by omega) (by omega) (by omega) (by omega) (nS 21 (by simp)),
      hl 21 (by omega) (by omega) (by omega) (by omega) (nS 21 (by simp))]; exact g3
  · rw [f4 22 (by omega) (by omega) (by omega) (nS 22 (by simp)), f3 22 (by omega) (by omega) (by omega) (by omega) (nS 22 (by simp)),
      hl 22 (by omega) (by omega) (by omega) (by omega) (nS 22 (by simp))]; exact g4
  · rw [f4 23 (by omega) (by omega) (by omega) (nS 23 (by simp)), f3 23 (by omega) (by omega) (by omega) (by omega) (nS 23 (by simp))]; exact h3
  · rw [f4 24 (by omega) (by omega) (by omega) (nS 24 (by simp)), f3 24 (by omega) (by omega) (by omega) (by omega) (nS 24 (by simp))]; exact h4
  · rw [f4 25 (by omega) (by omega) (by omega) (nS 25 (by simp))]; exact k2
  · rw [f4 26 (by omega) (by omega) (by omega) (nS 26 (by simp))]; exact k3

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
# H2 / Q3, samples P4 (`sets`): the regions of the workspace
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q4Filled.split {σ : State} {r : Set ℤ} {a : ℕ} {F G : List ℤ}
    (h : h2q4Filled σ r a (F ++ G)) : h2q4Filled σ r a F ∧ h2q4Filled σ r (a + F.length) G := by
  obtain ⟨s1, p1⟩ := h
  refine ⟨⟨fun i hi => ?_, fun i h1 h2 => p1 i h1 (by simp at *; omega)⟩,
    ⟨fun i hi => ?_, fun i h1 h2 => ?_⟩⟩
  · have := s1 i (by simp at *; omega)
    rw [this, List.getElem_append_left]
  · have := s1 (F.length + i) (by simp at *; omega)
    rw [← add_assoc] at this
    rw [this]; simp
  · have := p1 (F.length + i) (by omega) (by simp at *; omega)
    rw [← add_assoc] at this
    exact_mod_cast this

theorem h2q4Filled.addr {σ : State} {r : Set ℤ} {a a' : ℕ} {F : List ℤ} (e : a = a')
    (h : h2q4Filled σ r a F) : h2q4Filled σ r a' F := e ▸ h

/-- The regions of the final list, with their addresses. -/
theorem h2q4_regions {E : H2q4SP} {σ : State} {r : Set ℤ} (h : h2q4Filled σ r (h2q4Base E) (h2q4Y3 E)) :
    h2q4Filled σ r (h2q4Base E) ((h2Q3SCovPairs E.Ac E.ρ E.p).flatMap
      (fun qb => [h2Q3SC qb.1, h2Q3SC qb.2])) ∧
    h2q4Filled σ r (h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length)
      ((h2Q3SRoutes E.Ac E.p).map h2Q3SC) ∧
    h2q4Filled σ r (h2q4Base E + h2q4PL E)
      (List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length))
      ((List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E)) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length))
      (List.replicate (5^E.U.n) 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n))
      ((List.range (5^E.U.n)).map (h2q4G5b E)) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n))
      (List.replicate (h2Q3SRoutes E.Ac E.p).length 0) ∧
    h2q4Filled σ r (h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n + 5^E.U.n +
      (h2Q3SRoutes E.Ac E.p).length)) ((List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E)) := by
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  unfold h2q4Y3 h2q4Y2 h2q4Y1 at h
  obtain ⟨h1, h2⟩ := h.split
  obtain ⟨h3, h4⟩ := h1.split
  obtain ⟨h5, h6⟩ := h3.split
  obtain ⟨h7, h8⟩ := h5.split
  obtain ⟨h9, h10⟩ := h7.split
  obtain ⟨h11, h12⟩ := h9.split
  unfold h2q4PW at h11
  obtain ⟨h13, h14⟩ := h11.split
  simp only [List.length_append, List.length_replicate, List.length_map, List.length_range,
    h2q4_len_pairWords, h2q4PW_len] at *
  exact ⟨h13, h14, h12, h2q4Filled.addr (by omega) h10, h2q4Filled.addr (by omega) h8,
    h2q4Filled.addr (by omega) h6, h2q4Filled.addr (by omega) h4, h2q4Filled.addr (by omega) h2⟩

theorem h2q4_map_range {α β : Type} (l : List α) (d : α) (F : α → β) :
    (List.range l.length).map (fun j => F (l.getD j d)) = l.map F := by
  conv_rhs => rw [← h2q4_range_getD l d]
  rw [List.map_map]; rfl

theorem h2q4_lists (E : H2q4SP) :
    ((List.range (h2Q3SCovPairs E.Ac E.ρ E.p).length).map (h2q4G5a E) =
      (h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p qb) : ℕ) : ℤ)) ∧
    ((List.range (5^E.U.n)).map (h2q4G5b E) =
      (allWords E.U.n).map fun k =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ)) ∧
    ((List.range (h2Q3SRoutes E.Ac E.p).length).map (h2q4G5c E) =
      (h2Q3SRoutes E.Ac E.p).map fun q =>
        (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact h2q4_map_range (h2Q3SCovPairs E.Ac E.ρ E.p) (fun _ => none, fun _ => none)
      (fun qb => (((E.Ac.cands E.ρ E.p).countP (h2Q3SCovSet E.Ac E.p qb) : ℕ) : ℤ))
  · have := h2q4_map_range (allWords E.U.n) (fun _ => none)
      (fun k => (((E.Ac.cands E.ρ E.p).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ))
    rw [length_allWords] at this
    exact this
  · exact h2q4_map_range (h2Q3SRoutes E.Ac E.p) (fun _ => none)
      (fun q => (((E.Ac.cands E.ρ E.p).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option hygiene false in
local macro "p4Omega" : tactic =>
  `(tactic| first
    | (clear * - hbase hPL hy1 hy2 hy3 hy1' hy2' hy3' hnn hcu hsp hbd hsw h100; omega)
    | omega)

set_option maxHeartbeats 0 in
theorem h2q4Final_iends {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (hP5 : H2q4P5 E σ r) :
    IEnds lim P d h2q4Header σ r 300 fun σ' r' =>
      SameOutside E.μ0 σ'.mem E.s (h2Q3SWsCells E.U.n) ∧
        H2Q3SWsAt E.Ac E.ρ E.p [] (E.Ac.cands E.ρ E.p) [] σ'.mem r' E.s := by
  obtain ⟨hD, e19, e20, e21, e22, e23, e24, e25, e26, e27⟩ := hP5
  obtain ⟨hS, e11, hC⟩ := hD
  obtain ⟨a12, a13, a14, a15, a16, aC, aR, aV⟩ := hC
  have h100 := hF.ulim.1.const_le
  have hsw := hF.ulim.1.space_le
  have hsp := hF.sp
  have hcu := h2q4_cells_u (E := E)
  have hPL : h2q4PL E = 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  have hy1 := h2q4Y1_len E
  have hy2 := h2q4Y2_len E
  have hy3 := h2q4Y3_len E
  have hbase : h2q4Base E = E.s + 14 + (E.Ac.cands E.ρ E.p).length + (h2Q3SRoutes E.Ac E.p).length := rfl
  unfold h2q4Header
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; p4Omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  have hS1 : H2q4SEnv E ⟨Function.update σ.loc 18 0, σ.mem⟩ r :=
    hS.upd hF 18 _ (by p4Omega) rfl rfl subset_rfl
  refine (h2q4Hdr_iends (lim := lim) (P := P) (d := d) hF
    [12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] 0 _ r hS1 (by simp)).mono
    (by simp) ?_
  rintro σ' r' ⟨q1, q2, q3⟩
  have hrr : r ⊆ r' := q3.2.2.1
  have hmem : ∀ z, E.s + 14 ≤ z → σ'.mem z = σ.mem z := fun z hz =>
    q3.2.1 z (Or.inr (by simp; p4Omega))
  have hfr : ∀ (a : ℕ) (F : List ℤ), E.s + 14 ≤ a → h2q4Filled σ r a F → h2q4Filled σ' r' a F :=
    fun a F ha h => h.frame (fun z h1 _ => hmem z (by p4Omega)) hrr
  have hbd : E.s + 14 ≤ h2q4Base E := by rw [hbase]; p4Omega
  obtain ⟨R1, R2, R3, R4, R5, R6, R7, R8⟩ := h2q4_regions (hfr _ _ hbd aV)
  have aC' := hfr _ _ le_rfl aC
  obtain ⟨hL1, hL2, hL3⟩ := h2q4_lists E
  have hl : ([12, 13, 15, 19, 20, 16, 21, 22, 23, 24, 25, 26, 27, 18] : List ℕ).map
      (⟨Function.update σ.loc 18 0, σ.mem⟩ : State).loc =
      [((E.s + 14 : ℕ) : ℤ), (((E.Ac.cands E.ρ E.p).length : ℕ) : ℤ),
        ((h2q4Base E : ℕ) : ℤ),
        (((h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ),
        ((h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length : ℕ) : ℤ),
        (((h2Q3SRoutes E.Ac E.p).length : ℕ) : ℤ),
        ((h2q4Base E + h2q4PL E : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n) : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y1 E).length + 5^E.U.n : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y2 E).length : ℕ) : ℤ),
        ((h2q4Base E + (h2q4Y3 E).length : ℕ) : ℤ), 0] := by
    simp [Function.update_apply, a12, a13, a15, a16, e19, e20, e21, e22, e23, e24, e25, e26, e27]
    unfold h2q4Base; p4Omega
  have hseg := q3.1
  rw [hl] at hseg
  have hdn : oracleLightDenseSpan r' E.s 14 := by simpa using q3.2.2.2
  have hcnt : ∀ (F : List ℤ) (a : ℕ), h2q4Filled σ' r' a F → oracleLightDenseSpan r' a F.length := fun F a h => h.2
  have hy3' := h2q4Y3_len E
  have hy1' := h2q4Y1_len E
  have hy2' := h2q4Y2_len E
  refine ⟨fun b hb => ?_, ?_⟩
  · rw [q3.2.1 b (by simp only [List.length_map, List.length_cons, List.length_nil, Nat.add_zero]; unfold Outside at hb; omega)]
    exact hS.out b hb
  refine ⟨E.s + 14, h2q4Base E, h2q4Base E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length,
    h2q4Base E + h2q4PL E, h2q4Base E + (h2q4PL E + (h2Q3SCovPairs E.Ac E.ρ E.p).length),
    h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length),
    h2q4Base E + (h2q4PL E + 2*(h2Q3SCovPairs E.Ac E.ρ E.p).length + 5^E.U.n),
    h2q4Base E + (h2q4Y1 E).length + 5^E.U.n, h2q4Base E + (h2q4Y2 E).length,
    h2q4Base E + (h2q4Y3 E).length, ?_⟩
  have hsum : (List.replicate (h2Q3SCovPairs E.Ac E.ρ E.p).length (0:ℤ)) =
      (h2Q3SCovPairs E.Ac E.ρ E.p).map fun qb =>
        if ([] : List (Word E.U.n)).any (h2Q3SCovSet E.Ac E.p qb) then (1:ℤ) else 0 := by simp
  have hnn : List.length (allWords E.U.n) = 5^E.U.n := length_allWords E.U.n
  have hkx : List.replicate (5^E.U.n) (0:ℤ) = (allWords E.U.n).map fun k =>
      ((([] : List (Word E.U.n)).countP (h2Q3SKeySet E.Ac E.ρ E.p k) : ℕ) : ℤ) := by
    rw [← hnn]; simp
  have hrx : List.replicate (h2Q3SRoutes E.Ac E.p).length (0:ℤ) = (h2Q3SRoutes E.Ac E.p).map fun q =>
      ((([] : List (Word E.U.n)).countP (h2Q3SRteSet E.Ac E.ρ E.p q) : ℕ) : ℤ) := by simp
  rw [hsum] at R3
  rw [hkx] at R5
  rw [hrx] at R7
  rw [hL1] at R4
  rw [hL2] at R6
  rw [hL3] at R8
  replace R7 := R7.addr (a' := h2q4Base E + (h2q4Y1 E).length + 5^E.U.n) (by p4Omega)
  replace R8 := R8.addr (a' := h2q4Base E + (h2q4Y2 E).length) (by p4Omega)
  have hregI : ∀ (a : ℕ) (F : List ℤ) (n : ℕ), h2q4Filled σ' r' a F → F.length = n → E.s + 14 ≤ a →
      a + n ≤ E.s + h2Q3SWsCells E.U.n →
      H2Q3SIn r' (E.s+14) (E.s + h2Q3SWsCells E.U.n) a n :=
    fun a F n h hn h1 h2 => ⟨h1, h2, hn ▸ h.2⟩
  have hnC := h2q4_cands_len E.Ac E.ρ E.p
  have hacc : Seg σ'.mem (h2q4Base E + (h2q4Y3 E).length) (([] : List (Word E.U.n)).map h2Q3SC) := by
    intro i hi; simp at hi
  refine ⟨by simpa using hseg, ⟨le_rfl, by p4Omega, hdn⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 10
  · refine ⟨aC'.1, hregI _ _ _ aC' (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R1.1, hregI _ _ _ R1 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) hbd (by p4Omega),
      R2.1, hregI _ _ _ R2 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R3.1, hregI _ _ _ R3 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R4.1, hregI _ _ _ R4 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R5.1, hregI _ _ _ R5 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R6.1, hregI _ _ _ R6 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R7.1, hregI _ _ _ R7 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      R8.1, hregI _ _ _ R8 (by simp [hnn, h2q4_len_pairWords] <;> p4Omega) (by p4Omega) (by p4Omega),
      hacc, ⟨le_trans hbd (Nat.le_add_right _ _), by simp; p4Omega, by simp [oracleLightDenseSpan]; intro i h1 h2; p4Omega⟩, by p4Omega⟩
  all_goals p4Omega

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
# H2 / Q3, samples P4 (`sets`): the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ} {A : H2Q3SAddr}

/-- The time of the whole body. -/
def h2q4Ttot (c1 c2 n L nP nR : ℕ) : ℕ :=
  (12*n+100) +
  ((5^n*(((4 + c1*(n+1)) + (6 + c2*((n+1)*(L+2))) + 12)+8)+6+40) +
  ((5^n*(((4 + c1*(n+1)) + 30)+8)+6+40) +
  ((5^n*((10 + (5^n*((((4 + c1*(n+1)) + (6 + c2*((n+1)*(L+2))) + 30))+8)+6))+8)+6+40) +
  ((nR*(30+8)+6+10) + (h2q4T45 c1 c2 n L nP nR + 300)))))

set_option maxHeartbeats 4000000 in
theorem h2q4Body_iends {c1 c2 : ℕ} (hR : H2Q3SRankSpec c1 A P) (hQ : H2Q3SPredSpec c2 A P)
    {E : H2q4SP} {σ : State} {r : Set ℤ} (hF : H2q4SFix E lim d)
    (h0 : σ.loc 0 = E.u) (h1 : σ.loc 1 = E.wi) (h2 : σ.loc 2 = E.p.val) (h3 : σ.loc 3 = E.s)
    (hctx : H2Q3SCtxAt E.U E.Ac E.ρ σ.mem r E.u E.top) (hwit : H2Q3SWiAt E.U E.Ac σ.mem r E.wi)
    (hout : ∀ z, (z < E.s ∨ E.s + h2Q3SWsCells E.U.n ≤ z) → σ.mem z = E.μ0 z) :
    IEnds lim P d (h2q4Body A) σ r
      (h2q4Ttot c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length)
      fun σ' r' => (SameOutside E.μ0 σ'.mem E.s (h2Q3SWsCells E.U.n) ∧
        H2Q3SWsAt E.Ac E.ρ E.p [] (E.Ac.cands E.ρ E.p) [] σ'.mem r' E.s) ∧ r ⊆ r' := by
  refine IEnds.withSub ?_
  unfold h2q4Body h2q4Ttot
  refine IEnds.seq _ (h2q4Setup_iends hF h0 h1 h2 h3 hctx hwit hout) ?_ (by omega)
  intro σ1 r1 hS1
  refine IEnds.seq _ (h2q4Phase1_iends hR hQ hF hS1) ?_ (by omega)
  intro σ2 r2 hP1
  refine IEnds.seq _ (h2q4Phase2_iends hR hF hP1) ?_ (by omega)
  intro σ3 r3 hP2
  refine IEnds.seq _ (h2q4Phase3_iends hR hQ hF hP2) ?_ (by omega)
  intro σ4 r4 hP3
  refine IEnds.seq _ (h2q4Phase3c_iends hF hP3) ?_ (by omega)
  rintro σ5 r5 ⟨hD, e19, e20⟩
  refine IEnds.seq _ (h2q4Phase45_iends hR hQ hF hD e19 e20) ?_ (by omega)
  intro σ6 r6 hP5
  exact (h2q4Final_iends hF hP5).mono (by omega) (fun _ _ h => h)


theorem h2q4Ttot_le (c1 c2 n L nP nR : ℕ) (hP : nP ≤ 16+16*25^n) (hR : nR ≤ 16+16*25^n) :
    h2q4Ttot c1 c2 n L nP nR ≤ 1000000*(c1+c2+1)*((n+1)*(L+2)*125^n) := by
  have h5 : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have h25 : 25^n = (5^n)^2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h125 : 125^n = (5^n)^3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  obtain ⟨a, ha⟩ : ∃ a, 5^n = a+1 := ⟨5^n - 1, by omega⟩
  rw [h25, ha] at hP hR
  rw [h125, ha]
  have hP' : nP ≤ 32*(a+1)^2 := by nlinarith [Nat.one_le_pow 2 (a+1) (by omega)]
  have hR' : nR ≤ 32*(a+1)^2 := by nlinarith [Nat.one_le_pow 2 (a+1) (by omega)]
  have hmono : h2q4Ttot c1 c2 n L nP nR ≤ h2q4Ttot c1 c2 n L (32*(a+1)^2) (32*(a+1)^2) := by
    unfold h2q4Ttot h2q4T45
    gcongr
  refine hmono.trans ?_
  simp only [h2q4Ttot, h2q4T45, h2q4RowT, h2q4RowTb]
  rw [ha]
  zify
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem h2q4Ttot_le' (c1 c2 : ℕ) (E : H2q4SP) :
    h2q4Ttot c1 c2 E.U.n E.U.L (h2Q3SCovPairs E.Ac E.ρ E.p).length (h2Q3SRoutes E.Ac E.p).length ≤
      1000000*(c1+c2+1)*((E.U.n+1)*(E.U.L+2)*125^E.U.n) := by
  have hcu := h2q4_cells_u (E := E)
  have hc : h2Q3SWsCells E.U.n = 16+16*25^E.U.n := rfl
  have h5 : 0 < 5^E.U.n := by positivity
  exact h2q4Ttot_le c1 c2 E.U.n E.U.L _ _ (by omega) (by omega)

/-- (P4) The `sets` procedure. -/
def h2q4SetsPart (c1 c2 : ℕ) :
    H2Q3SPart 1 (fun A _ => A.sets) (fun A P => H2Q3SRankSpec c1 A P ∧ H2Q3SPredSpec c2 A P)
      (H2Q3SSetsSpec (1000000*(c1+c2+1))) where
  lib := fun A => [h2q4Body A]
  len := 1
  hlen := fun _ => rfl
  ent := fun _ => 0
  spec := by
    intro A P base hown hinst ⟨hR, hQ⟩ lim d U Ac ρ μ r u top wi s p hlim hctx hbnd hwit htop hwi hsp
    have hA : A.sets = base := by simpa using hown 0
    have hP : P[A.sets]? = some (h2q4Body A) := by
      rw [hA]
      have := hinst 0 (by simp)
      simpa using this
    refine ⟨_, hP, ?_⟩
    let E : H2q4SP := ⟨U, Ac, ρ, μ, u, top, wi, s, p⟩
    have hF : H2q4SFix E lim d := ⟨hlim, hbnd, htop, hwi, hsp⟩
    refine (h2q4Body_iends (P := P) (d := d) (σ := ⟨frame [(u : ℤ), (wi : ℤ), (p.val : ℤ), (s : ℤ)], μ⟩)
      (r := r) hR hQ (E := E) hF (by simp [frame, E]) (by simp [frame, E]) (by simp [frame, E])
      (by simp [frame, E]) hctx hwit (fun _ _ => rfl)).mono (h2q4Ttot_le' c1 c2 E) ?_
    rintro σ' r' ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h3, h2⟩

theorem h2Q3S_p4_sets_done : stub_pi% @h2Q3S_p4_sets.stmt :=
  fun c1 c2 => ⟨1000000*(c1+c2+1), ⟨h2q4SetsPart c1 c2⟩⟩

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
# H2 / Q3, samples P6 (`complete`): the pure layer

The accumulator form of `Greedy.complete` over the cover pairs: the accepted array `T` is the
reversed set, so a new owner is appended.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open APSPResearch.Mix

noncomputable section

theorem h2q3s6_letter_le (l : Ltr) : h2QLetter l ≤ 4 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3s6_code_lt : ∀ {n : ℕ} (w : Word n), h2Q3WordCode w < 5^n
  | 0, w => by simp [h2Q3WordCode]
  | n+1, w => by
    have hw : w = Fin.cons (w 0) (Fin.tail w) := (Fin.cons_self_tail w).symm
    rw [hw, h2Q3S_code_cons]
    have h1 := h2q3s6_letter_le (w 0)
    have h2 := h2q3s6_code_lt (Fin.tail w)
    rw [pow_succ]
    omega

/-- One completion step on the accumulator (new owners are appended). -/
def h2q3s6Step {α : Type} (xs : List α) (cv : α → Bool) (T : List α) : List α :=
  if T.any cv then T else
    match xs.find? cv with
    | some x => T ++ [x]
    | none => T

/-- The same step on the set (new owners are prepended). -/
def h2q3s6StepS {α : Type} (xs : List α) (S : List α) (c : α → Bool) : List α :=
  if S.any c then S else
    match xs.find? c with
    | some x => x :: S
    | none => S

theorem h2q3s6_step_rev {α : Type} (xs : List α) (cv : α → Bool) (S : List α) :
    h2q3s6Step xs cv S.reverse = (h2q3s6StepS xs S cv).reverse := by
  unfold h2q3s6Step h2q3s6StepS
  have : S.reverse.any cv = S.any cv := by
    simp [List.any_eq_true]
  rw [this]
  split_ifs
  · rfl
  · cases xs.find? cv <;> simp

theorem h2q3s6_foldl_rev {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S.reverse =
      (ps.foldl (fun S qb => h2q3s6StepS xs S (cv qb)) S).reverse := by
  induction ps generalizing S with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h2q3s6_step_rev, ← ih]

/-- `Greedy.complete` over the cover pairs, in accumulator form. -/
theorem h2q3s6_complete_eq {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    (Greedy.complete (ps.map cv) xs S).reverse =
      ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S.reverse := by
  rw [h2q3s6_foldl_rev, Greedy.complete, List.foldl_map]
  rfl

theorem h2q3s6_step_len {α : Type} (xs : List α) (cv : α → Bool) (T : List α) :
    (h2q3s6Step xs cv T).length ≤ T.length+1 := by
  unfold h2q3s6Step
  split_ifs
  · omega
  · cases xs.find? cv <;> simp

theorem h2q3s6_fold_len_pairs {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (T : List α) :
    (ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) T).length ≤ T.length+ps.length := by
  induction ps generalizing T with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    have := ih (h2q3s6Step xs (cv a) T)
    have := h2q3s6_step_len xs (cv a) T
    omega

/-- The accumulator is the start plus distinct candidates. -/
theorem h2q3s6_fold_nodup {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    ∃ A : List α, ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S = S ++ A ∧ A.Nodup ∧
      ∀ a ∈ A, a ∈ xs := by
  have key : ∀ (ps : List β) (A : List α), A.Nodup → (∀ a ∈ A, a ∈ xs) →
      ∃ A' : List α, ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) (S ++ A) = S ++ A' ∧
        A'.Nodup ∧ ∀ a ∈ A', a ∈ xs := by
    intro ps
    induction ps with
    | nil => intro A h1 h2; exact ⟨A, rfl, h1, h2⟩
    | cons b l ih =>
      intro A h1 h2
      simp only [List.foldl_cons]
      by_cases hany : (S ++ A).any (cv b) = true
      · have : h2q3s6Step xs (cv b) (S ++ A) = S ++ A := by unfold h2q3s6Step; simp [hany]
        rw [this]; exact ih A h1 h2
      · have hany' : (S ++ A).any (cv b) = false := by simpa using hany
        unfold h2q3s6Step
        rw [if_neg (by simp [hany'])]
        cases hf : xs.find? (cv b) with
        | none => simp only []; exact ih A h1 h2
        | some x =>
          simp only []
          have hxm : x ∈ xs := List.mem_of_find?_eq_some hf
          have hxc : cv b x = true := List.find?_some hf
          have hxn : x ∉ S ++ A := by
            intro hx
            have : (S ++ A).any (cv b) = true := by
              simp only [List.any_eq_true]; exact ⟨x, hx, hxc⟩
            simp [this] at hany'
          have := ih (A ++ [x]) (by
            rw [List.nodup_append]
            refine ⟨h1, by simp, ?_⟩
            intro a ha y hy
            simp at hy; subst hy
            intro h; exact hxn (List.mem_append_right _ (h ▸ ha)))
            (by intro a ha; simp at ha; rcases ha with ha | ha
                · exact h2 a ha
                · exact ha ▸ hxm)
          have e : (S ++ A) ++ [x] = S ++ (A ++ [x]) := List.append_assoc _ _ _
          rw [e]
          exact this
  simpa using key ps [] (by simp) (by simp)

theorem h2q3s6_fold_len_xs {α β : Type} (xs : List α) (cv : β → α → Bool) (ps : List β)
    (S : List α) :
    (ps.foldl (fun T qb => h2q3s6Step xs (cv qb) T) S).length ≤ S.length+xs.length := by
  obtain ⟨A, hA, hn, hs⟩ := h2q3s6_fold_nodup xs cv ps S
  rw [hA, List.length_append]
  have := (hn.subperm hs).length_le
  omega

theorem h2q3s6_covPairs_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (h2Q3SCovPairs A ρ p).length ≤ 25^U.n := by
  unfold h2Q3SCovPairs
  rw [List.length_flatMap]
  have h1 : ∀ q : Word U.n, (((allWords U.n).filterMap fun b =>
      if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none)).length ≤ 5^U.n :=
    fun q => (List.length_filterMap_le _ _).trans (length_allWords _).le
  calc ((allWords U.n).map fun q => ((allWords U.n).filterMap fun b =>
      if U.Inc ρ q b ∧ A.prefixIdx q = some p then some (q, b) else none).length).sum
      ≤ ((allWords U.n).map fun _ => 5^U.n).sum := by
        apply List.sum_le_sum; intro q _; exact h1 q
    _ = 25^U.n := by
        simp only [List.map_const', List.sum_replicate, length_allWords, smul_eq_mul]
        rw [← mul_pow]; norm_num

theorem h2q3s6_cands_len {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) :
    (A.cands ρ p).length ≤ 5^U.n :=
  (List.length_filter_le _ _).trans (length_allWords _).le

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the program

Frame `[u, wi, p, s, candP, ncand, covP, npairs, accP, alen, i, q, b, hit, t, w, e, found]`.
For every cover pair `(q,b)`: `hit` := some accepted word is eligible; if not, the first eligible
candidate is appended.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3s6Call (el : ℕ) (wexp : Expr) : Stmt :=
  .call el [v 0, v 1, v 2, v 11, v 12, wexp] 16

/-- The hit scan round. -/
def h2q3s6Scan (el : ℕ) : Stmt :=
  h2q3s6Call el (M (v 8 +' v 14)) ;; .ite (v 16 =' k 1) (.set 13 (k 1)) .skip

/-- The search round. -/
def h2q3s6Find (el : ℕ) : Stmt :=
  .ite (v 17 =' k 0)
    (.set 15 (M (v 4 +' v 14)) ;; h2q3s6Call el (v 15) ;;
      .ite (v 16 =' k 1)
        (.set 17 (k 1) ;; .store (v 8 +' v 9) (v 15) ;; .set 9 (v 9 +' k 1)) .skip)
    .skip

/-- One cover pair. -/
def h2q3s6Pair (el : ℕ) : Stmt :=
  .set 11 (M (v 6 +' (k 2 *' v 10))) ;; .set 12 (M ((v 6 +' (k 2 *' v 10)) +' k 1)) ;;
  .set 13 (k 0) ;;
  Stmt.for 14 (v 9) (h2q3s6Scan el) ;;
  .ite (v 13 =' k 0) (.set 17 (k 0) ;; Stmt.for 14 (v 5) (h2q3s6Find el)) .skip

def h2q3s6Body (el : ℕ) : Stmt :=
  .set 4 (M (v 3)) ;; .set 5 (M (v 3 +' k 1)) ;; .set 6 (M (v 3 +' k 2)) ;;
  .set 7 (M (v 3 +' k 3)) ;; .set 8 (M (v 3 +' k 12)) ;; .set 9 (M (v 3 +' k 13)) ;;
  Stmt.for 10 (v 7) (h2q3s6Pair el) ;;
  .store (v 3 +' k 13) (v 9)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, samples P6 (`complete`): the hit scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem s6ScanRound {el Tc u wi p qa ba ωa : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {accP t : ℕ} (hS : Std lim) (hd : d < lim.depth)
    (l0 : frame l 0 = u) (l1 : frame l 1 = wi) (l2 : frame l 2 = p) (l8 : frame l 8 = accP)
    (l11 : frame l 11 = qa) (l12 : frame l 12 = ba) (l14 : frame l 14 = t)
    (hsp : accP + t < lim.space) (hmem : μ (accP+t) = ωa) (hlive : ((accP+t : ℕ) : ℤ) ∈ r)
    {ev : Bool}
    (hcall : IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),(qa : ℤ),(ba : ℤ),(ωa : ℤ)] μ r Tc
      (fun ret μ' r' => ret = (if ev then 1 else 0) ∧ μ' = μ ∧ r ⊆ r')) :
    IEnds lim P d (h2q3s6Scan el) ⟨frame l, μ⟩ r (Tc+30) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ (∀ x, x ≠ 13 → x ≠ 16 → frame l' x = frame l x) ∧
        frame l' 13 = (if ev then 1 else frame l 13) ∧ r ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  unfold h2q3s6Scan h2q3s6Call
  have ha : (v 8 +' v 14).Gives lim ⟨frame l, μ⟩ ((accP+t : ℕ) : ℤ) := by
    refine ⟨?_, ?_⟩
    · have e8 : l.getD 8 0 = accP := l8
      have e14 : l.getD 14 0 = t := l14
      simp only [Expr.Safe, Expr.val, Op.eval, frame, e8, e14]
      refine ⟨trivial, trivial, ?_⟩
      rw [← Nat.cast_add, abs_of_nonneg (by positivity)]; omega
    · have e8 : l.getD 8 0 = accP := l8
      have e14 : l.getD 14 0 = t := l14
      simp only [Expr.val, Op.eval, frame, e8, e14]; push_cast; ring
  have hg : (M (v 8 +' v 14)).Gives lim ⟨frame l, μ⟩ (ωa : ℤ) :=
    lp_load_gives ha hsp (by simpa using hmem)
  have e0 : l.getD 0 0 = u := l0
  have e1 : l.getD 1 0 = wi := l1
  have e2 : l.getD 2 0 = p := l2
  have e11 : l.getD 11 0 = qa := l11
  have e12 : l.getD 12 0 = ba := l12
  refine IEnds.callToThen (l := l) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    · trivial
    · trivial
    · trivial
    · trivial
    · exact hg.1
  · have hgv := hg.2
    simp only [List.map_cons, List.map_nil, show Expr.val ⟨frame l, μ⟩ (v 0) = (u : ℤ) from l0,
      show Expr.val ⟨frame l, μ⟩ (v 1) = (wi : ℤ) from l1,
      show Expr.val ⟨frame l, μ⟩ (v 2) = (p : ℤ) from l2,
      show Expr.val ⟨frame l, μ⟩ (v 11) = (qa : ℤ) from l11,
      show Expr.val ⟨frame l, μ⟩ (v 12) = (ba : ℤ) from l12, hgv]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact reads_reg rfl
    · exact lp_load_reads (reads_reg rfl) ha.2 hlive
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]; omega
  · rintro ret μ' r' ⟨hret, rfl, hr⟩
    have hr16 : frame (setLocal l 16 ret) 16 = ret := by simp [frame_setLocal_get, frame]
    refine IEnds.ite (c := v 16 =' k 1) ⟨trivial, by simp [Expr.Safe]; omega⟩
      ⟨reads_reg rfl, reads_reg rfl⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Cond.cost, Expr.cost]; omega)
    · have : ev = true := by
        simp only [Cond.Holds, Expr.val, hr16, frame] at hc
        cases ev <;> simp_all
      subst this
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      refine ⟨setLocal (setLocal l 16 ret) 13 1, ?_, ?_, ?_, hr⟩
      · simp only [Expr.val, update_frame_setLocal]; norm_num
      · intro x hx hx'
        simp [frame_setLocal_get, frame, hx, hx']
      · simp [frame_setLocal_get, frame]
    · have : ev = false := by
        simp only [Cond.Holds, Expr.val, hr16, frame] at hc
        cases ev <;> simp_all
      subst this
      refine IEnds.skip ⟨setLocal l 16 ret, rfl, ?_, ?_, hr⟩
      · intro x hx hx'
        simp [frame_setLocal_get, frame, hx, hx']
      · simp [frame_setLocal_get, frame]

theorem s6_frame_set (l : List ℤ) (x y : ℕ) (z : ℤ) :
    frame (setLocal l x z) y = if y = x then z else frame l y := by
  have := frame_setLocal_get l x y z
  simpa [frame, List.getD_eq_getElem?_getD] using this

theorem s6_any_take_succ {α : Type} (T : List α) (f : α → Bool) (j : ℕ) (hj : j < T.length) :
    (T.take (j+1)).any f = ((T.take j).any f || f T[j]) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]
  simp only [Option.toList_some, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

theorem s6ScanLoop {n el Tc u wi p accP : ℕ} {l0 : List ℤ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hd : d < lim.depth) (T : List (Word n)) (qw bw : Word n)
    (cv : Word n → Word n → Word n → Bool)
    (l0_0 : frame l0 0 = u) (l0_1 : frame l0 1 = wi) (l0_2 : frame l0 2 = p)
    (l0_8 : frame l0 8 = accP) (l0_9 : frame l0 9 = T.length)
    (l0_11 : frame l0 11 = h2Q3SC qw) (l0_12 : frame l0 12 = h2Q3SC bw) (l0_13 : frame l0 13 = 0)
    (hsp : accP + T.length ≤ lim.space)
    (hmem : ∀ t (ht : t < T.length), μ (accP+t) = h2Q3SC T[t])
    (hlive : ∀ t < T.length, ((accP+t : ℕ) : ℤ) ∈ r0)
    (hcall : ∀ r', r0 ⊆ r' → ∀ ω : Word n,
      IMeets lim P el (d+1) [(u : ℤ),(wi : ℤ),(p : ℤ),h2Q3SC qw,h2Q3SC bw,h2Q3SC ω] μ r' Tc
        (fun ret μ' r'' => ret = (if cv qw bw ω then 1 else 0) ∧ μ' = μ ∧ r' ⊆ r'')) :
    IEnds lim P d (Stmt.for 14 (v 9) (h2q3s6Scan el)) ⟨frame l0, μ⟩ r0
      (T.length*(Tc+40)+10) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → frame l' x = frame l0 x) ∧
        frame l' 13 = (if T.any (cv qw bw) then 1 else 0) ∧ r0 ⊆ r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hTw : ((T.length : ℕ) : ℤ) ≤ lim.word := by
    have : T.length ≤ lim.space := by omega
    exact le_trans (by exact_mod_cast this) hsw
  refine IEnds.forFrame (fun j l μ' r' => (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 16 → frame l x = frame l0 x) ∧
      μ' = μ ∧ r0 ⊆ r' ∧ frame l 13 = (if (T.take j).any (cv qw bw) then 1 else 0))
    T.length (Tc+30) ⟨?_, rfl, subset_rfl, ?_⟩ ?_ ?_ ?_ hTw (by simp [Expr.cost]; nlinarith)
  · intro x hx hx' hx''
    simp [frame_setLocal_get, frame, hx, hx', hx'']
  · simpa [frame_setLocal_get, frame] using l0_13
  · rintro j l μ' r' hj hlj ⟨gf, rfl, gr, g13⟩
    have f0 := gf 0 (by omega) (by omega) (by omega)
    have f1 := gf 1 (by omega) (by omega) (by omega)
    have f2 := gf 2 (by omega) (by omega) (by omega)
    have f8 := gf 8 (by omega) (by omega) (by omega)
    have f11 := gf 11 (by omega) (by omega) (by omega)
    have f12 := gf 12 (by omega) (by omega) (by omega)
    have key := s6ScanRound (lim := lim) (P := P) (d := d) (el := el) (Tc := Tc) (u := u) (wi := wi)
      (p := p) (qa := h2Q3WordCode qw) (ba := h2Q3WordCode bw) (ωa := h2Q3WordCode T[j])
      (l := l) (μ := μ') (r := r') (accP := accP) (t := j) hS hd (by rw [f0, l0_0])
      (by rw [f1, l0_1]) (by rw [f2, l0_2]) (by rw [f8, l0_8]) (by rw [f11, l0_11])
      (by rw [f12, l0_12]) hlj (by omega) (hmem j hj) (gr (hlive j hj))
      (ev := cv qw bw T[j]) (hcall r' gr T[j])
    refine key.mono (by omega) ?_
    rintro σ' r'' ⟨l', rfl, hf, h13, hr⟩
    have hl14 : frame l' 14 = j := by rw [hf 14 (by omega) (by omega)]; exact hlj
    refine ⟨l', μ', rfl, hl14, ?_, rfl, gr.trans hr, ?_⟩
    · intro x hx hx' hx''
      rw [s6_frame_set]
      simp only [hx', if_false]
      rw [hf x hx hx'', gf x hx hx' hx'']
    · rw [s6_frame_set]
      simp only [show (13 : ℕ) ≠ 14 by omega, if_false]
      rw [h13, s6_any_take_succ T _ j hj, g13]
      cases (List.take j T).any (cv qw bw) <;> cases cv qw bw T[j] <;> simp
  · rintro l μ' r' ⟨gf, rfl, gr, g13⟩
    refine ⟨l, rfl, gf, ?_, gr⟩
    rw [g13, List.take_length]
  · rintro j l μ' r' hj ⟨gf, rfl, gr, g13⟩
    refine ⟨trivial, ?_, reads_reg rfl⟩
    simp only [Expr.val]
    have := gf 9 (by omega) (by omega) (by omega)
    show frame l 9 = _
    rw [this, l0_9]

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
# L2 writer, vec cells, math: the key words of the directory
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The directory record fixes `m`, `dk`; its keys have witnesses and are pairwise distinct. -/
theorem l2bkv_dir {M k : ℕ} {D : List (L2WJob M k)} {mem : ℕ → ℤ} {live : Set ℤ}
    {e₀ d₁ f₁ m dk rk : ℕ} (hDir : L2WBDirAt D mem live d₁ e₀ f₁)
    (hSeg : Seg mem d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)]) :
    (∀ i < m, ∃ (jw : Fin D.length) (vw : ℕ), vw < D[jw].cols.length ∧
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)])) ∧
    (∀ i < m, ∀ i' < m, ∀ (jw jw' : Fin D.length) (vw vw' : ℕ),
      Seg mem (dk+15*i) (l2wbColKey D[jw] vw ++ [(jw.val : ℤ),(vw : ℤ)]) →
      Seg mem (dk+15*i') (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) →
      l2wbColKey D[jw] vw = l2wbColKey D[jw'] vw' → i = i') := by
  obtain ⟨m',dk',rk',hs,-,-,-,-,-,-,-,-,-,h1,h2,-⟩ := hDir
  have e1 : (m' : ℤ) = (m : ℤ) := by
    have a := hs 1 (by simp)
    have b := hSeg 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a b
    exact a.symm.trans b
  have e2 : (dk' : ℤ) = (dk : ℤ) := by
    have a := hs 2 (by simp)
    have b := hSeg 2 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at a b
    exact a.symm.trans b
  have e1' : m' = m := by exact_mod_cast e1
  have e2' : dk' = dk := by exact_mod_cast e2
  subst e1' e2'
  exact ⟨h1,h2⟩

/-- The words of a key in the directory. -/
theorem l2bkv_words {M k : ℕ} {mem : ℕ → ℤ} {a : ℕ} {J : L2WJob M k} {v : ℕ} {ex : List ℤ}
    (hS : Seg mem a (l2wbColKey J v ++ ex)) :
    mem a = (J.grp.bandL : ℤ) ∧ mem (a+1) = (J.grp.bandR : ℤ) ∧
      mem (a+2) = (siteMask J.grp.blockL : ℤ) ∧ mem (a+3) = (siteMask J.grp.blockR : ℤ) ∧
      mem (a+4) = (J.grp.run : ℤ) ∧ mem (a+5) = (if J.grp.side then 1 else 0) ∧
      mem (a+7) = (J.grp.rem : ℤ) ∧ mem (a+10) = ((J.cols.getD v (0,0,0)).1 : ℤ) ∧
      mem (a+11) = ((J.cols.getD v (0,0,0)).2.1 : ℤ) := by
  have h : ∀ t (ht : t < 12), mem (a+t) = (l2wbColKey J v ++ ex)[t]'(by
      simp only [l2wbColKey, l2wGroupWords, List.length_append, List.length_cons, List.length_nil]
      omega) := fun t ht => hS t _
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [l2wbColKey, l2wGroupWords] using h 0 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 1 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 2 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 3 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 4 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 5 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 7 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 10 (by omega)
  · simpa [l2wbColKey, l2wGroupWords] using h 11 (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light
noncomputable section

theorem wbA1_bounds (M k W cut cp sh e rank0 S : ℕ) (hM : 1 ≤ M) (hMk : M+1 ≤ k) (hWk : W ≤ k)
    (hcut : 1 ≤ cut) (hcp : rank0 < cp) (hsh : 0 < sh) (hshcp : sh ≤ cp)
    (hS : 7+(M/2+1)+128+cp*(k*16^k*cut*2^W)+wbArA M k W ≤ S) (h17 : 2^17*(k+1) ≤ S) :
    let aA := e+7+(M/2+1)+128+cp*(k*16^k*cut*2^W)
    aA+wbArA M k W ≤ e+S ∧ 10107*M+10107 ≤ e+S ∧ 1000*(k+M)+1000 ≤ e+S ∧ rank0+sh+1 ≤ e+S ∧
    2^W ≤ e+S ∧ 16^k ≤ e+S ∧ 2^(2*M) ≤ e+S ∧ k*16^k ≤ e+S ∧ k*16^k*cut ≤ e+S ∧
    k*16^k*cut*2^W ≤ e+S ∧ 2 ≤ e+S ∧ M/2*W+k+1 ≤ e+S ∧ 36*M+24+26 ≤ e+S := by
  intro aA
  have haA : aA = e+7+(M/2+1)+128+cp*(k*16^k*cut*2^W) := rfl
  clear_value aA
  have hP1 : 1 ≤ 16^k := Nat.one_le_pow _ _ (by norm_num)
  have hP16 : 16 ≤ 16^k := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hPk : k+1 ≤ 16^k := by
    have := Nat.lt_pow_self (by norm_num : 1 < 16) (n := k)
    omega
  have hX1 : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
  have hA : 2^(2*M) ≤ 16^k := by
    calc 2^(2*M) ≤ 2^(4*k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16^k := by rw [pow_mul]; norm_num
  have hb1 : 16^k ≤ k*16^k := Nat.le_mul_of_pos_left _ (by omega)
  have hb2 : k*16^k ≤ k*16^k*cut := Nat.le_mul_of_pos_right _ hcut
  have hb3 : k*16^k*cut ≤ k*16^k*cut*2^W := Nat.le_mul_of_pos_right _ hX1
  have hX : 2^W ≤ k*16^k*cut*2^W := Nat.le_mul_of_pos_left _ (by
    have : 1 ≤ k*16^k*cut := le_trans hP1 (hb1.trans hb2)
    omega)
  have hb4 : k*16^k*cut*2^W ≤ cp*(k*16^k*cut*2^W) := Nat.le_mul_of_pos_left _ (by omega)
  generalize k*16^k*cut*2^W = blk at *
  generalize hbb : cp*blk = cb at *
  have hcb16 : 2*cp ≤ cb := by
    rw [← hbb]
    have : 16 ≤ blk := by
      have := hb1.trans (hb2.trans hb3); omega
    nlinarith
  have hpk : (k+1)*(2*k+1) ≤ (2*k+1)*16^k := by nlinarith
  have hq : M/2*W ≤ k*k := Nat.mul_le_mul (by omega) hWk
  have hkk2 : k*k+k+1 ≤ (2*k+1)*16^k := by nlinarith
  unfold wbArA wbArC wbArD at hS ⊢
  have h17' : 131072*(k+1) ≤ S := by simpa using h17
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end
end Frontier
end APSPResearch

end
