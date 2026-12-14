/- Modified from Joseph Bebel's Big O Speedrun APSP submission #339.
   The finite phase reserve pays for the host and final reduction. -/
import Submission.M111
import Submission.M112
import Submission.M113
import Submission.M114
import Submission.M115
import Submission.M119
import Submission.M120
import Submission.M121
import Submission.M123
import Submission.M124
import Submission.M125
import Submission.M126
import Submission.M127
import Submission.M128
import Submission.M130
import Submission.M131
import Submission.M132
import Submission.M133
import Submission.M134
import Submission.M135
import Submission.M136
import Submission.M137
import Submission.M138
import Submission.M139
import Submission.M140
import Submission.M141
import Submission.M142
import Submission.M144
import Submission.M146
import Submission.M147
import Submission.M148
import Submission.M149
import Submission.M150
import Submission.M151
import Submission.M152
import Submission.M153
import Submission.M154
import Submission.M156
import Submission.M4
import Submission.M6
import Submission.M64
import Submission.M70
import Submission.M71
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M79
import Submission.M81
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
# shells X4: `scat` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Time of `scat`. -/
def os4ScT (c3 n L : ℕ) : ℕ := 13*(L+2)+6 + L*(os4ScRnd c3 n L+8) + 100

section

variable {lim : Limits} {P : Program} {A : H2Q3OSAddr} {c3 prA pcA pl pf d : ℕ}
  {U : UnitSpec} {μ : ℕ → ℤ} {r : Set ℤ} {u ws idx out : ℕ} {p : ℕ}

theorem os4_sc_imeets (C : OS4ScCtx lim P A c3 prA pcA pl pf d U μ r u ws idx out)
    (hp : P[p]? = some (os4ScatBody pl pf)) :
    IMeets lim P p d [(U.n : ℤ),(U.L : ℤ),(u : ℤ),(ws : ℤ),(idx : ℤ),(out : ℤ)] μ r
      (os4ScT c3 U.n U.L)
      (fun ret μ' r' => ret = ((out+h2Q3OSCatCellsU U : ℕ) : ℤ) ∧
        (∀ s ≤ U.L, Seg μ' (idx+2*s) [((out+os4Cells U s : ℕ) : ℤ), (((U.catalog s).length : ℕ) : ℤ)] ∧
          Seg μ' (out+os4Cells U s) ((U.catalog s).flatMap (h2Q3HistWords U.L))) ∧
        (∀ z, (z < ws ∨ ws+h2Q3OSWs U.n ≤ z) →
          (z < idx ∨ idx+2*(U.L+1) ≤ z) →
          (z < out ∨ out+os4Cells U (U.L+1)+(U.n+2)*2^U.n ≤ z) → μ' z = μ z) ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' idx ((2*(U.L+1) : ℕ) : ℤ) ∧
        (∀ s ≤ U.L, oracleLightDenseSpan r' (out+os4Cells U s) (((U.L+2)*(U.catalog s).length : ℕ) : ℤ))) := by
  obtain ⟨hs1, hs2⟩ := C.hS
  have hdd := C.hd
  have hcap := C.hcap
  have hws := C.hws
  have hidx := C.hidx
  have hu := C.hu
  have hcf := os4Cells_full U
  have hc0 : os4Cells U 0 = 0 := by simp [os4Cells]
  have hc1 : os4Cells U 1 = U.L+2 := by
    rw [os4Cells_succ, hc0, os4_cat_zero]; simp
  refine IMeets.of_body hp ?_
  unfold os4ScatBody
  have hu0 : μ u = U.h := by have := C.hSegU 0 (by simp); simpa using this
  have hul : (u : ℤ) ∈ r := by simpa using C.hspanU 0 le_rfl (by push_cast; omega)
  have hlw : ((out : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : out ≤ lim.space)) hs1
  have hLw : ((U.L+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L+2 ≤ lim.space)) hs1
  have hnw : ((U.n : ℕ) : ℤ) ≤ lim.word := by
    have : U.n ≤ 16^U.n := by
      have := Nat.lt_two_pow_self (n := U.n)
      have h2 : 2^U.n ≤ 16^U.n := Nat.pow_le_pow_left (by norm_num) _
      omega
    exact le_trans (by exact_mod_cast this) C.hw
  have hc1' : os4Cells U 1 ≤ h2Q3OSCatCellsU U := hcf ▸ os4Cells_mono U (by omega)
  have hfill := fill_imeets (d := d+1) (p := pf) (dst := out) (n := U.L+2) (x := 0) (μ := μ) (r := r)
    C.hfill hs1 (by omega)
  have hidxw : (idx : ℤ) + 1 ≤ lim.word := le_trans (by exact_mod_cast (by omega : idx+1 ≤ lim.space)) hs1
  have hLz : (0 : ℤ) ≤ U.L := by positivity
  refine os4_setThen (z := (U.h : ℤ))
    (lp_load_gives (e := v 2) (addr := u) ⟨by simp [Expr.Safe, frame, abs_le] <;> omega, by simp [Expr.val, frame]⟩
      (by omega) (by simp [frame, hu0])) (lp_load_reads (addr := u) (reads_reg rfl) (by simp [Expr.val, frame]) (by simpa using hul))
    (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_callThen (x := 13) hfill ?_ ?_ ?_ (by omega) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega
  · simp [Expr.val, Function.update_apply, frame]
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl <;> exact reads_reg rfl
  intro ret μf rf ⟨hfv, hso, hrf, hspf⟩
  have hoz : (out : ℤ) ≤ lim.word := hlw
  refine os4_storeThen (b := idx) (z := (out : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Function.update_apply, frame]⟩
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Function.update_apply, frame]⟩
    (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_storeThen (b := idx+1) (z := ((1 : ℕ) : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Op.eval, Function.update_apply, frame]⟩
    ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (by omega) (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := ((out+(U.L+2) : ℕ) : ℤ))
    ⟨by simp [Expr.Safe, Function.update_apply, frame, abs_le] <;> omega, by simp [Expr.val, Op.eval, Function.update_apply, frame]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := (out : ℤ)) ⟨by simp [Expr.Safe, Function.update_apply, frame] <;> omega,
    by simp [Expr.val, Function.update_apply, frame]⟩ (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  refine os4_setThen (z := ((1 : ℕ) : ℤ)) ⟨by simp [Expr.Safe] <;> omega, by simp [Expr.val]⟩
    (reads_reg rfl) (by simp [Expr.cost, os4ScT] <;> omega) ?_
  have hc1'' : os4Cells U (0+1) = U.L+2 := hc1
  have hLzw : ((U.L : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : U.L ≤ lim.space)) hs1
  refine IEnds.seq (U.L*(os4ScRnd c3 U.n U.L+8)+8)
    (Q₁ := fun σ rr => os4ScInv U μ r u ws idx out U.L σ rr)
    (IEnds.for (os4ScInv U μ r u ws idx out) U.L (os4ScRnd c3 U.n U.L) ?_ ?_ ?_ ?_ hLzw ?_) ?_ ?_
  · refine ⟨by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], by simp [Function.update_apply, frame],
      by simp [Function.update_apply, frame], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, frame, hc1]
    · simp [Function.update_apply, frame, hc0]
    · simp [Function.update_apply, frame, os4_cat_zero]
    · intro s hs
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      refine ⟨?_, ?_⟩
      · show Seg (Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ)) (idx+2*0) _
        rw [os4_cat_zero, hc0, Nat.mul_zero, Nat.add_zero, os4_seg_cons, os4_seg_cons]
        refine ⟨by simp [Function.update_apply], by simp [Function.update_apply], os4_seg_nil⟩
      · show Seg (Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ)) (out+os4Cells U 0) _
        rw [os4_cat_zero, hc0, Nat.add_zero, os4_words_zero]
        intro i hi
        simp only [List.length_replicate] at hi
        simp [Function.update_apply, hfv i hi, show out+i ≠ idx by omega, show out+i ≠ idx+1 by omega]
    · intro z h1 h2 h3
      show Function.update (Function.update μf idx (out : ℤ)) (idx+1) ((1 : ℕ) : ℤ) z = μ z
      rw [hc1''] at h3
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact hso z (by omega)
    · intro x hx
      exact Or.inr (Or.inr (hrf hx))
    · intro i hi0 hi1
      have hi2 : i < 2 := by exact_mod_cast hi1
      obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl (by simp))
      · exact Or.inl (by simp)
    · intro s hs
      obtain rfl : s = 0 := Nat.le_zero.mp hs
      intro i hi0 hi1
      exact Or.inr (Or.inr (by simpa [hc0] using hspf i hi0 (by simpa [os4_cat_zero] using hi1)))
  · intro j σ rr hj hloc hI
    exact os4_sc_round C j hj σ rr hloc hI
  · intro σ rr _ hI; exact hI
  · intro j σ rr hj hloc hI
    refine ⟨by simp [Expr.Safe, abs_le] <;> omega, ?_, by simp [OracleNativeExpressionReads]⟩
    simp [Expr.val, hI.2.1]
  · simp [Expr.cost]; nlinarith
  · intro σ rr hI
    obtain ⟨l0, l1, l2, l3, l4, l5, l10, l7, l8, l9, hA, hB, hR, hSp, hSl⟩ := hI
    refine IEnds.set (e := v 7) (by simp [Expr.Safe, l7, abs_le] <;> omega) (reads_reg rfl)
      (by simp [Expr.cost, os4ScT]; omega) ?_
    exact ⟨by simp [Function.update_apply, Expr.val, l7, hcf], hA, hB, hR, hSp, hSl⟩
  · simp [Expr.cost, os4ScT]; omega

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
# shells X4: the time of `scat` against `h2Q3OSCatW`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem os4_sc_poly (c L R Y : ℕ) (hY : 1 ≤ Y) (hR : R ≤ Y*(16*c+16*L+856)) :
    13*(L+2)+6+L*(R+8)+100 ≤ (16*c+1000)*((L+2)^2*Y) := by
  have h1 : L*(R+8) ≤ L*(Y*(16*c+16*L+864)) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have h2 : 13*(L+2)+106 ≤ (13*L+132)*Y := by nlinarith
  have h3 : (13*L+132)*Y + L*(Y*(16*c+16*L+864)) ≤ (16*c+1000)*((L+2)^2*Y) := by
    have : 13*L+132 + L*(16*c+16*L+864) ≤ (16*c+1000)*(L+2)^2 := by nlinarith [Nat.zero_le (c*L), Nat.zero_le (L*L)]
    calc (13*L+132)*Y + L*(Y*(16*c+16*L+864)) = (13*L+132+L*(16*c+16*L+864))*Y := by ring
      _ ≤ (16*c+1000)*(L+2)^2*Y := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  omega

theorem os4_sc_time (c3 n L : ℕ) : os4ScT c3 n L ≤ (16*c3+1000)*h2Q3OSCatW n L := by
  have hB1 : (n+2)*2^n ≤ (n+2)^2*8^n := by
    have : 2^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) _
    have h2 : 2^n ≤ (n+2)*8^n := this.trans (Nat.le_mul_of_pos_left _ (by omega))
    calc (n+2)*2^n ≤ (n+2)*((n+2)*8^n) := Nat.mul_le_mul_left _ h2
      _ = _ := by ring
  have hX : 1 ≤ (n+2)^L*2^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hB : 1 ≤ (n+2)^2*8^n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hY : (n+2)^L*2^n*((n+2)^2*8^n) = (n+2)^(L+2)*16^n := by
    rw [show (16:ℕ)^n = 2^n*8^n by rw [← mul_pow]; norm_num, pow_add]; ring
  have hCW : h2Q3OSCatW n L = (L+2)^2*((n+2)^L*2^n*((n+2)^2*8^n)) := by
    rw [hY]; unfold h2Q3OSCatW; ring
  set X := (n+2)^L*2^n
  set B := (n+2)^2*8^n
  have hRn : os4Rnd c3 n L + 20 ≤ B*(16*c3+16*L+556) := by
    unfold os4Rnd h2Q3OSChildW
    have e1 : (n+2)*2^n*(16*L+120) ≤ B*(16*L+120) := Nat.mul_le_mul_right _ hB1
    have e2 : 16*((n+2)*2^n) ≤ 16*B := by omega
    have e3 : 420 ≤ 420*B := by nlinarith
    have e4 : c3*(16*(n+2)^2*8^n) = B*(16*c3) := by simp only [B]; ring
    nlinarith
  have hS : os4ScRnd c3 n L ≤ (X*B)*(16*c3+16*L+856) := by
    have hd : os4ScRnd c3 n L = X*(os4Rnd c3 n L+20)+300 := rfl
    rw [hd]
    have : X*(os4Rnd c3 n L+20) ≤ X*(B*(16*c3+16*L+556)) := Nat.mul_le_mul_left _ hRn
    have hXB : 1 ≤ X*B := by nlinarith
    have e : X*(B*(16*c3+16*L+556)) = X*B*(16*c3+16*L+556) := by ring
    have e2 : 300 ≤ X*B*300 := by nlinarith
    have e3 : X*B*(16*c3+16*L+856) = X*B*(16*c3+16*L+556) + X*B*300 := by ring
    omega
  rw [hCW]
  exact os4_sc_poly c3 L _ (X*B) (by nlinarith) hS

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X4: `h2q3os_x4_scat_done`

Library `[scat, level, rows, copy, fill]` at `A.scat = base`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The library of `scat`. -/
def h2q3osx4Lib (A : H2Q3OSAddr) : Program :=
  [os4ScatBody (A.scat+1) (A.scat+4), os4LevelBody A.schild (A.scat+2) (A.scat+3),
    os4RowsBody (A.scat+3), copyBody, fillBody]

theorem h2q3os_x4_scat_done : stub_pi% @h2q3os_x4_scat.stmt := by
  intro c3
  refine ⟨16*c3+1000, ⟨⟨h2q3osx4Lib, 5, fun A => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hinst hneed
  have hA : A.scat = base := by simpa using hown 0
  have h0 := hinst 0 (by simp [h2q3osx4Lib])
  have h1 := hinst 1 (by simp [h2q3osx4Lib])
  have h2 := hinst 2 (by simp [h2q3osx4Lib])
  have h3 := hinst 3 (by simp [h2q3osx4Lib])
  have h4 := hinst 4 (by simp [h2q3osx4Lib])
  simp only [h2q3osx4Lib, List.getElem?_cons_zero, List.getElem?_cons_succ, add_zero, hA] at h0 h1 h2 h3 h4
  intro lim d U μ r u ws idx out hSeg hspan hu hws hidx hcap hS hd hw
  have C : OS4ScCtx lim P A c3 (base+2) (base+3) (base+1) (base+4) d U μ r u ws idx out :=
    ⟨hneed, h1, h2, h3, h4, hS, hd, hw, hSeg, by simpa using hspan, hu, hws, hidx, hcap⟩
  rw [hA]
  refine (os4_sc_imeets C h0).mono (os4_sc_time c3 U.n U.L) ?_
  rintro ret μ' r' ⟨hret, hAA, hBB, hRR, hSp, hSl⟩
  have hcf := os4Cells_full U
  refine ⟨out+h2Q3OSCatCellsU U, hret, by omega, le_rfl, ?_, hRR, by simpa using hSp, ?_⟩
  · intro y ⟨h1, h2, h3⟩
    rw [hcf] at hBB
    exact hBB y h1 h2 h3
  · intro t
    have ht : t.val ≤ U.L := by omega
    have hc : os4Cells U (t.val+1) ≤ h2Q3OSCatCellsU U := hcf ▸ os4Cells_mono U (by omega)
    have hc2 := os4Cells_succ U t.val
    refine ⟨out+os4Cells U t.val, (hAA t.val ht).1, (hAA t.val ht).2, by omega, by omega, ?_⟩
    simpa using hSl t.val ht

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part B: the records below a key, the scan hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The descriptor pointer of record `t` (any `t`). -/
def m11m_dp (o : H2Q3MObj C x hp) (t : ℕ) : ℕ := if h : t < o.ng then o.descPtr ⟨t, h⟩ else 0

/-- The records of key exactly `j`. -/
def m11m_Run (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) : Finset (Fin o.ng) :=
  Finset.univ.filter fun s : Fin o.ng => h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)

theorem m11m_Lo_succ (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ) :
    h2q3m11S o mem j ≤ h2q3m11S o mem (j+1) ∧ h2q3m11S o mem (j+1) ≤ o.ng ∧
    h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j ∪ m11m_Run o mem j ∧
    h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j +
      ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols ∧
    h2q3m11Tot o mem (j+1) ≤ ∑ s, o.O.keys (o.gs s)*o.D.cols := by
  have hsub : h2q3m11Lo o mem j ⊆ h2q3m11Lo o mem (j+1) := by
    intro s hs
    simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    omega
  have h1 : h2q3m11S o mem j ≤ h2q3m11S o mem (j+1) := Finset.card_le_card hsub
  have h2 : h2q3m11S o mem (j+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (j+1)); simpa [h2q3m11S] using this
  have hU : h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j ∪ m11m_Run o mem j := by
    ext s
    simp only [Finset.mem_union, m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and, hk]
    omega
  have hD : Disjoint (h2q3m11Lo o mem j) (m11m_Run o mem j) := by
    rw [Finset.disjoint_left]
    intro s h3 h4
    simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and, hk] at h3 h4
    omega
  have hT : h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j +
      ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols := by
    unfold h2q3m11Tot; rw [hU, Finset.sum_union hD]
  refine ⟨h1, h2, hU, hT, ?_⟩
  unfold h2q3m11Tot
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- No record of key `j`: the cursor and the total do not move. -/
theorem m11m_Lo_stay (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ)
    (h : ¬ h2q3m11S o mem j < h2q3m11S o mem (j+1)) :
    h2q3m11S o mem (j+1) = h2q3m11S o mem j ∧ h2q3m11Tot o mem (j+1) = h2q3m11Tot o mem j := by
  obtain ⟨h1, -, -, hT, -⟩ := m11m_Lo_succ o mem hk j
  have e : h2q3m11S o mem (j+1) = h2q3m11S o mem j := by omega
  refine ⟨e, ?_⟩
  rw [hT]
  have : m11m_Run o mem j = ∅ := by
    ext s; simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and]
    simp; omega
  rw [this]; simp

theorem m11m_run_card (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) :
    ∑ s ∈ Finset.univ.filter (fun s : Fin o.ng => h2q3m11S o mem j ≤ s.val ∧
      s.val < h2q3m11S o mem (j+1)), o.O.keys (o.gs s)*o.D.cols =
    ∑ s ∈ m11m_Run o mem j, o.O.keys (o.gs s)*o.D.cols := rfl

theorem m11m_dp_lt (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (t : ℕ) (ht : t < o.ng) :
    m11m_dp o t+1 < o.r₀ := by
  obtain ⟨hn, source, plan, b, hb', hRec⟩ := hE
  obtain ⟨-, -, hr11, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, hg5, hgd, -, -, -, -, hrec, -⟩ := hR
  obtain ⟨-, hd1, -⟩ := hrec ⟨t, ht⟩
  have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
  rw [hdp]; omega

/-- The scan hypotheses (group records and descriptors are read-only below `fr₀`). -/
theorem m11m_scanhyp (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (hfr : o.fr₀ ≤ lim.space) (σ : State)
    (r : Set ℤ) (hl : live ⊆ r) (hb : ∀ y < o.fr₀, σ.mem y = mem y) :
    o.grp+5*o.ng ≤ lim.space ∧ ∀ t < o.ng, σ.mem (o.grp+5*t+3) = ((m11m_dp o t : ℕ) : ℤ) ∧
      ((o.grp+5*t+3 : ℕ) : ℤ) ∈ r ∧ m11m_dp o t+1 < lim.space ∧
      ((m11m_dp o t : ℕ) : ℤ) ∈ r ∧ ((m11m_dp o t+1 : ℕ) : ℤ) ∈ r := by
  obtain ⟨hn, source, plan, b, hb', hRec⟩ := hE
  obtain ⟨-, -, hr11, -, -, -, -, -, hR, -⟩ := hRec
  obtain ⟨-, hg5, hgd, -, -, -, -, hrec, -⟩ := hR
  refine ⟨by omega, fun t ht => ?_⟩
  obtain ⟨hseg, hd1, hd2, -⟩ := hrec ⟨t, ht⟩
  have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
  rw [hdp]
  have h3 : o.grp+5*t+3 < o.fr₀ := by omega
  refine ⟨?_, hl ?_, by omega, hl ?_, hl ?_⟩
  · rw [hb _ h3]
    simpa using hseg 3 (by simp)
  · have := hgd (t*5+3 : ℕ) (by positivity) (by push_cast; omega)
    convert this using 1; push_cast; ring
  · have := hd2 0 le_rfl (by omega)
    simpa using this
  · have := hd2 1 (by norm_num) (by omega)
    push_cast; convert this using 1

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part C: the `ctx` loop over the units.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The body of the `ctx` loop. -/
def m11mCtxBody (ctx : ℕ) : Stmt :=
  .set 42 (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14))) ;;
    .call ctx [v 2, v 36, v 37, v 41, v 42, v 19, v 21] 45

/-- The round invariant of the `ctx` loop. -/
def M11mCI (o : H2Q3MObj C x hp) (τ : Fin o.T) (code : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ.loc y = σ0.loc y) ∧ r0 ⊆ r ∧
  (∀ z, (z < h2q3m11Us o ∨ (h2q3m11Us o+j*h2Q3SCtxW (o.G.fam τ).L ≤ z ∧ z < h2q3m11W o)) →
    σ.mem z = σ0.mem z) ∧
  ∀ f : Fin o.F, f.val < j →
    H2Q3SCtxAt ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ))
      (h2Q3ClsOf (o.G.fam τ) code) f) ((o.G.fam τ).clsρ (h2Q3ClsOf (o.G.fam τ) code) f) σ.mem r
      (h2q3m11Us o+f.val*h2Q3SCtxW (o.G.fam τ).L)
      (h2q3m11Us o+f.val*h2Q3SCtxW (o.G.fam τ).L+h2Q3SCtxW (o.G.fam τ).L) ∧
    H2Q3SBnd ((o.G.fam τ).U f) ((o.G.fam τ).uact (selPolicy C (o.sel τ))
      (h2Q3ClsOf (o.G.fam τ) code) f) ((o.G.fam τ).clsρ (h2Q3ClsOf (o.G.fam τ) code) f)

/-- Addresses below `W` fit the word. -/
theorem m11m_addr (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) :
    h2q3m11W o+3 ≤ lim.space ∧ ((lim.space : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, -⟩ := hH
  obtain ⟨hl, -⟩ := m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT
  exact ⟨by omega, hS.space_le⟩

theorem m11m_ws_ge {F : ℕ} (fam : Mix.UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (cl : fam.Cls) (count : ℕ) (f : Fin F) :
    (fam.U f).n+(fam.U f).L+8 ≤ h2Q3MWs fam pol smp cl count := by
  unfold h2Q3MWs
  have := Finset.single_le_sum (s := Finset.univ) (f := fun f : Fin F =>
    h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
    ((fam.U f).catalog (fam.uact pol cl f).j).length*(5^(fam.U f).n+h2Q3MDin fam cl f)+
    h2Q3MScr (fam.U f).n fam.L) (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)
  omega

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part D: the `ctx` loop over the units.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The digit buffer is the digits of the class of `code`. -/
theorem m11m_dig (o : H2Q3MObj C x hp) (τ : Fin o.T) (code : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hL : (o.G.fam τ).L = o.L) (hnm : (o.G.fam τ).nmax = o.nmax)
    (hdig : ∀ e < h2q3m11K o, μ (h2q3m11DG o+e) = ((code/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
      ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r) :
    (∀ (f : Fin o.F) (d : Fin ((o.G.fam τ).L+1)),
      μ (h2q3m11DG o+f.val*((o.G.fam τ).L+1)+d.val) = ((h2Q3ClsOf (o.G.fam τ) code f d : ℕ) : ℤ)) ∧
    H2Q3SIn r 0 (h2q3m11Gp o) (h2q3m11DG o) (o.F*((o.G.fam τ).L+1)) := by
  refine ⟨fun f d => ?_, Nat.zero_le _, ?_, ?_⟩
  · have hd := d.isLt
    have he : f.val*((o.G.fam τ).L+1)+d.val < h2q3m11K o := by
      unfold h2q3m11K; rw [← hL]
      have := f.isLt
      nlinarith
    have := (hdig _ he).1
    rw [← add_assoc] at this
    rw [this]
    simp only [h2Q3ClsOf, Fin.val_mk, hL, hnm]
  · unfold h2q3m11Gp h2q3m11K; rw [hL]
  · intro i h0 hi
    lift i to ℕ using h0
    have hi' : i < h2q3m11K o := by
      unfold h2q3m11K; rw [← hL]; exact_mod_cast hi
    have := (hdig i hi').2
    push_cast at this ⊢
    exact this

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part E: the `ctx` loop (`for 41 < F`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

set_option maxHeartbeats 4000000 in
theorem m11m_ctxloop (A : H2Q3MAddr) (P : Program) (c7a : ℕ) (d : ℕ)
    (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (τ : Fin o.T) (code : ℕ) (σ : State)
    (r : Set ℤ) (hcls : H2Q3SClassSpec C c7a A.toS P)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hd : d+6 ≤ lim.depth)
    (hcode : code < o.NC) (hv : (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code))
    (g36 : σ.loc 36 = (τ.val : ℤ)) (g37 : σ.loc 37 = (code : ℤ))
    (hSt : H2q3m11St o mem live (τ.val*o.NC+code) code σ r) :
    IEnds lim P d (Stmt.for 41 (v 7) (m11mCtxBody A.ctx)) σ r
      ((∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40))+10)
      fun σ' r' => (∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ'.loc y = σ.loc y) ∧ r ⊆ r' ∧
        (∀ z, (z < h2q3m11Us o ∨ (h2q3m11A0 o ≤ z ∧ z < h2q3m11W o)) → σ'.mem z = σ.mem z) ∧
        H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) (h2Q3ClsOf (o.G.fam τ) code) σ'.mem r'
          (h2q3m11Us o) (h2q3m11A0 o) := by
  have hS := hH.2.1
  have hE := hH.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨hW3, hspw⟩ := m11m_addr o mem live hH hT
  obtain ⟨hL, hnm, hw1, hw2, hn, hw3⟩ := m11m_static o mem live hH τ
  have hlay2 := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT).2 τ (h2Q3ClsOf (o.G.fam τ) code)
  have hcells := hH.2.2.1
  have hcw : h2Q3SCtxW (o.G.fam τ).L = o.L*3+14 := by rw [hL, nsr_ctxW_eq]; ring
  have hA0 : h2q3m11A0 o = h2q3m11Us o+o.F*(o.L*3+14) := by
    unfold h2q3m11A0; rw [nsr_ctxW_eq]; ring_nf
  have hUsA : h2q3m11Us o+o.F*(o.L*3+14) ≤ h2q3m11W o := by
    unfold h2q3m11W; omega
  have hGU : h2q3m11Gp o ≤ h2q3m11Us o := by unfold h2q3m11Us; omega
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hw := hS.const_le
  obtain ⟨⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩, h19, h38, h39,
    hbel, hlive, hglob, hdig, -⟩ := hSt
  obtain ⟨hdg, hdin⟩ := m11m_dig o τ code σ.mem r hL hnm hdig
  have hFlt : o.F ≤ lim.space := by
    have : o.F*(o.L*3+14) ≥ o.F := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set b : ℕ → ℕ := fun j => if h : j < o.F then c7a*h2q3m11CtxC o τ ⟨j, h⟩+30 else 0 with hb
  have hsumB : (∑ j ∈ Finset.range o.F, (1+b j+7))+1+5 ≤ (∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40))+10 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => 1+b j+7)]
    have : ∑ f : Fin o.F, (1+b f.val+7) ≤ ∑ f : Fin o.F, (c7a*h2q3m11CtxC o τ f+40) :=
      Finset.sum_le_sum fun f _ => by simp only [hb, f.isLt, dite_true, Fin.eta]; omega
    omega
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => M11mCI o τ code σ r j σ' r') o.F b ?_ ?_ ?_ ?_ (cS _ hFlt) ?_
  · exact ⟨fun y h1 _ _ => by simp [Function.update_apply, h1], subset_rfl, fun z _ => rfl,
      fun f hf => absurd hf (by omega)⟩
  · intro j σ' r' hj hl41 ⟨i1, i2, i3, i4⟩
    have l2 : σ'.loc 2 = (o.fr₀ : ℤ) := by rw [i1 2 (by decide) (by decide) (by decide)]; exact g2
    have l9 : σ'.loc 9 = (o.L : ℤ) := by rw [i1 9 (by decide) (by decide) (by decide)]; exact g9
    have l17 : σ'.loc 17 = (h2q3m11Us o : ℤ) := by
      rw [i1 17 (by decide) (by decide) (by decide)]; exact g17
    have l19 : σ'.loc 19 = (h2q3m11W o : ℤ) := by
      rw [i1 19 (by decide) (by decide) (by decide)]; exact h19
    have l21 : σ'.loc 21 = (h2q3m11DG o : ℤ) := by
      rw [i1 21 (by decide) (by decide) (by decide)]; exact g21
    have l36 : σ'.loc 36 = (τ.val : ℤ) := by
      rw [i1 36 (by decide) (by decide) (by decide)]; exact g36
    have l37 : σ'.loc 37 = (code : ℤ) := by
      rw [i1 37 (by decide) (by decide) (by decide)]; exact g37
    have hjc : j*(o.L*3+14)+(o.L*3+14) ≤ o.F*(o.L*3+14) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hcwp : 3 ≤ o.L*3+14 := by omega
    have hL3 : o.L*3 ≤ lim.space := by omega
    have hjs : j*(o.L*3+14) ≤ lim.space := by omega
    have hcws : o.L*3+14 ≤ lim.space := by omega
    have hus : h2q3m11Us o+j*(o.L*3+14) ≤ lim.space := by omega
    have hip : H2q3s5.IPR lim σ' r' (v 17 +' (v 41 *' ((v 9 *' k 3) +' k 14)))
        ((h2q3m11Us o+j*(o.L*3+14) : ℕ) : ℤ) :=
      H2q3s5.IPR.addN (H2q3s5.IPR.var l17) (H2q3s5.IPR.mulN (H2q3s5.IPR.var hl41)
        (H2q3s5.IPR.addN (H2q3s5.IPR.mulN (H2q3s5.IPR.var l9) (H2q3s5.IPR.const (n := 3)
          (by omega)) (cS _ hL3)) (H2q3s5.IPR.const (n := 14) (by omega)) (cS _ hcws))
        (cS _ hjs)) (cS _ hus)
    have hbj : b j = c7a*h2q3m11CtxC o τ ⟨j, hj⟩+30 := by simp [hb, hj]
    unfold m11mCtxBody
    refine H2q3s5.IEnds.setI hip (by rw [hbj]; simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
    have hDG : h2q3m11DG o ≤ h2q3m11Gp o := by unfold h2q3m11Gp; omega
    have hg : H2Q3SGlobAt C o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11Gp o) :=
      h2q3s7c_globAt_frame C hglob (fun z hz => i3 z (Or.inl (by omega))) i2 hDG
    have hdgs : ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
        h2q3m11DG o+f.val*((o.G.fam τ).L+1)+e.val < h2q3m11Gp o := by
      intro f e
      have h1 := f.isLt; have h2 := e.isLt; have h3 := hdin.2.1
      have h4 : (f.val+1)*((o.G.fam τ).L+1) ≤ o.F*((o.G.fam τ).L+1) := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h4
      omega
    have hdg' : ∀ (f : Fin o.F) (e : Fin ((o.G.fam τ).L+1)),
        σ'.mem (h2q3m11DG o+f.val*((o.G.fam τ).L+1)+e.val) =
          ((h2Q3ClsOf (o.G.fam τ) code f e : ℕ) : ℤ) := fun f e => by
      rw [i3 _ (Or.inl (by have := hdgs f e; omega))]; exact hdg f e
    have hspec := hcls lim (d+1) o.D o.hc o.G o.sel o.NC σ'.mem r' o.fr₀ (h2q3m11Gp o) τ code
      (h2q3m11DG o) hg (by omega) hcode hdg' (h2q3s7c_in_mono hdin i2 le_rfl) hS (by omega) hw1 hw2
      hn hw3
    have hws := m11m_ws_ge (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ)
      (h2Q3ClsOf (o.G.fam τ) code) o.D.count ⟨j, hj⟩
    have hI := hspec.2 hv ⟨j, hj⟩ (h2q3m11Us o+j*(o.L*3+14)) (h2q3m11W o) (by omega)
      (by rw [hcw]; omega) (by omega)
    have k2 : σ1.loc 2 = (o.fr₀ : ℤ) := by rw [o1 2 (by decide)]; exact l2
    have k36 : σ1.loc 36 = (τ.val : ℤ) := by rw [o1 36 (by decide)]; exact l36
    have k37 : σ1.loc 37 = (code : ℤ) := by rw [o1 37 (by decide)]; exact l37
    have k41 : σ1.loc 41 = (j : ℤ) := by rw [o1 41 (by decide)]; exact hl41
    have k19 : σ1.loc 19 = (h2q3m11W o : ℤ) := by rw [o1 19 (by decide)]; exact l19
    have k21 : σ1.loc 21 = (h2q3m11DG o : ℤ) := by rw [o1 21 (by decide)]; exact l21
    have hargs := H2q3s5.IPR.args (lim := lim) (σ := σ1) (r := r') (es := [v 2, v 36, v 37, v 41,
        v 42, v 19, v 21]) (zs := [(o.fr₀ : ℤ), (τ.val : ℤ), (code : ℤ), (j : ℤ),
        ((h2q3m11Us o+j*(o.L*3+14) : ℕ) : ℤ), (h2q3m11W o : ℤ), (h2q3m11DG o : ℤ)])
      (.cons (H2q3s5.IPR.var k2) (.cons (H2q3s5.IPR.var k36) (.cons (H2q3s5.IPR.var k37)
        (.cons (H2q3s5.IPR.var k41) (.cons (H2q3s5.IPR.var a1) (.cons (H2q3s5.IPR.var k19)
        (.cons (H2q3s5.IPR.var k21) .nil)))))))
    have hI' := hI
    rw [← m1] at hI'
    refine IEnds.call hI' hargs.1 hargs.2.1 hargs.2.2 (by omega)
      (by rw [hbj]; unfold h2q3m11CtxC; simp [Expr.cost]; omega) ?_
    rintro ret μ' r'' ⟨s1, s2, s3, s4⟩
    have s3' := s1
    refine ⟨by simp [Function.update_apply, k41], ?_⟩
    unfold M11mCI
    refine ⟨fun y h41 h42 h45 => ?_, i2.trans s2, fun z hz => ?_, fun f hf => ?_⟩
    · simp only [Function.update_apply, h41, h42, h45, ite_false]
      rw [o1 y h42]; exact i1 y h41 h42 h45
    · rw [hcw, Nat.add_mul, one_mul] at hz
      have hz' : (z < h2q3m11Us o+j*(o.L*3+14) ∨
          h2q3m11Us o+j*(o.L*3+14)+h2Q3SCtxW (o.G.fam τ).L ≤ z) ∧
          (z < h2q3m11W o ∨ h2q3m11W o+(((o.G.fam τ).U ⟨j, hj⟩).n+((o.G.fam τ).U ⟨j, hj⟩).L+8) ≤ z) := by
        rw [hcw]; omega
      show μ' z = σ.mem z
      rw [s3' z hz', m1]
      exact i3 z (by rw [hcw]; omega)
    · by_cases hfj : f.val < j
      · obtain ⟨c1, c2⟩ := i4 f hfj
        refine ⟨nsr_ctxAt_frame c1 (fun z hz => ?_) s2 le_rfl, c2⟩
        have hfc : (f.val+1)*(o.L*3+14) ≤ j*(o.L*3+14) := Nat.mul_le_mul_right _ hfj
        rw [Nat.add_mul, one_mul] at hfc
        rw [hcw] at hz
        show μ' z = σ'.mem z
        have q1 : z < h2q3m11Us o+j*(o.L*3+14) := by omega
        have q2 : z < h2q3m11W o := by omega
        rw [s3' z ⟨Or.inl q1, Or.inl q2⟩, m1]
      · have hfe : f = ⟨j, hj⟩ := Fin.ext (by show f.val = j; omega)
        subst hfe
        rw [hcw] at s3 ⊢
        exact ⟨s3, s4⟩
  · intro σ' r' h41 ⟨i1, i2, i3, i4⟩
    refine ⟨i1, i2, fun z hz => i3 z (by rw [hcw, ← hA0]; exact hz), fun f => ?_⟩
    have hf := f.isLt
    have h1 : (f.val+1)*(o.L*3+14) ≤ o.F*(o.L*3+14) := Nat.mul_le_mul_right _ hf
    rw [Nat.add_mul, one_mul] at h1
    obtain ⟨c1, c2⟩ := i4 f hf
    refine ⟨nsr_ctxAt_frame c1 (fun _ _ => rfl) subset_rfl ?_, c2⟩
    rw [hA0]; simp only [hcw]; omega
  · intro j σ' r' hj h41 ⟨i1, i2, i3, i4⟩
    exact H2q3s5.IPR.var (lim := lim) (r := r') (σ := σ')
      (by rw [i1 7 (by decide) (by decide) (by decide)]; exact g7)
  · simp only [Expr.cost]; omega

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part G: frames of the loop state `H2q3m11Mem` (old records and globals persist).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- A finished record persists when its cells (and its values) are kept and the live set grows. -/
theorem m11m_done_frame (o : H2Q3MObj C x hp) (mem μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hi hi' : ℕ)
    (vp : Fin o.ng → ℕ) (s : Fin o.ng) (hd : H2q3m11Done o mem μ r hi vp s)
    (hrec : ∀ y, h2q3m11Gp o+4*s.val ≤ y → y < h2q3m11Gp o+4*s.val+4 → μ' y = μ y)
    (hval : ∀ y, h2q3m11A0 o ≤ y → y < hi → μ' y = μ y) (hr : r ⊆ r') (hh : hi ≤ hi') :
    H2q3m11Done o mem μ' r' hi' vp s := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  refine ⟨d1.congr fun i hi => hrec _ (by omega) (by simp at hi; omega), h2q3_dense_mono hr d2,
    h2q3s7c_in_mono d3 hr hh, fun k cc => ?_⟩
  have hlt : (o.slot (o.gs s) k).val*o.D.cols+cc.val < o.O.keys (o.gs s)*o.D.cols :=
    h2q3_idx_lt (o.slot (o.gs s) k).isLt cc.isLt
  have h3 := d3.1
  have h4 := d3.2.1
  rw [add_assoc, hval _ (by omega) (by omega), ← add_assoc]
  exact d4 k cc

open Classical in
/-- The loop memory persists when the old records, values and globals are kept (digits given). -/
theorem m11m_mem_gen (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (j dc dc' : ℕ)
    (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hm : H2q3m11Mem o mem live j dc μ r) (hr : r ⊆ r')
    (hg : ∀ y < h2q3m11DG o, μ' y = μ y)
    (hdig : ∀ e < h2q3m11K o, μ' (h2q3m11DG o+e) = ((dc'/(o.nmax+1)^e % (o.nmax+1) : ℕ) : ℤ) ∧
      ((h2q3m11DG o+e : ℕ) : ℤ) ∈ r')
    (hrec : ∀ s ∈ h2q3m11Lo o mem j, ∀ y, h2q3m11Gp o+4*s.val ≤ y → y < h2q3m11Gp o+4*s.val+4 →
      μ' y = μ y)
    (hval : ∀ y, h2q3m11A0 o ≤ y → y < h2q3m11A0 o+h2q3m11Tot o mem j → μ' y = μ y) :
    H2q3m11Mem o mem live j dc' μ' r' := by
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hm
  have hDGf : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  refine ⟨fun y hy => by rw [hg y (by omega)]; exact m1 y hy, m2.trans hr,
    h2q3s7c_globAt_frame C m3 (fun z hz => hg z hz) hr le_rfl, hdig, vp, fun s hs => ?_⟩
  exact m11m_done_frame o mem μ μ' r r' _ _ vp s (m5 s hs) (hrec s hs) hval hr le_rfl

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part H: the loop memory after the `run` call (key `j` done).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The facts of the class run that the loop memory needs (the `R` of `H2Q3MRunSpec`). -/
def M11mRunOut (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j Ws : ℕ) (μ μ' : ℕ → ℤ) (r' : Set ℤ)
    (vpn : Fin o.ng → ℕ) : Prop :=
  SameOn (fun y => (y < h2q3m11A0 o+h2q3m11Tot o mem j ∨ h2q3m11W o+Ws ≤ y) ∧
    ∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
      (y < h2q3m11Gp o+4*s.val ∨ h2q3m11Gp o+4*s.val+4 ≤ y)) μ μ' ∧
  ∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
    Seg μ' (h2q3m11Gp o+4*s.val) [(o.O.tag (o.gs s) : ℤ),(o.O.entry (o.gs s) : ℤ),
      (o.O.keys (o.gs s) : ℤ),(vpn s : ℤ)] ∧ oracleLightDenseSpan r' (h2q3m11Gp o+4*s.val) 4 ∧
    h2q3m11A0 o+h2q3m11Tot o mem j ≤ vpn s ∧
    H2Q3SIn r' 0 (h2q3m11A0 o+h2q3m11Tot o mem j+∑ s' ∈ Finset.univ.filter
      (fun s' : Fin o.ng => h2q3m11S o mem j ≤ s'.val ∧ s'.val < h2q3m11S o mem (j+1)),
      o.O.keys (o.gs s')*o.D.cols) (vpn s) (o.O.keys (o.gs s)*o.D.cols) ∧
    (∀ s' : Fin o.ng, s < s' → s'.val < h2q3m11S o mem (j+1) →
      vpn s+o.O.keys (o.gs s)*o.D.cols ≤ vpn s') ∧
    ∀ (k : o.O.K (o.gs s)) (cc : Fin o.D.cols),
      μ' (vpn s+(o.slot (o.gs s) k).val*o.D.cols+cc.val) =
        alignedCompressedOwnerValue o.O.copied o.O.key
          (fun β => μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) (o.gs s) k

open Classical in
theorem m11m_mem_run (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ) (j dc Ws : ℕ)
    (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (hm : H2q3m11Mem o mem live j dc μ r) (hr : r ⊆ r')
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j)
    (vpn : Fin o.ng → ℕ) (hout : M11mRunOut o mem j Ws μ μ' r' vpn)
    (hcell : ∀ (s : Fin o.ng) (β : o.D.Base) (cc : Fin o.D.cols),
      μ' (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val) =
        mem (o.D.cell (o.O.tag (o.gs s)) (o.D.rank β).val cc.val)) :
    H2q3m11Mem o mem live (j+1) dc μ' r' := by
  obtain ⟨hso, hout⟩ := hout
  obtain ⟨hS1, -, hLU, hT, hTle⟩ := m11m_Lo_succ o mem hk j
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hm
  have hDGf : o.fr₀ ≤ h2q3m11DG o := by unfold h2q3m11DG; omega
  have hDGG : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hSame : ∀ y, y < h2q3m11A0 o+h2q3m11Tot o mem j →
      (∀ s : Fin o.ng, h2q3m11S o mem j ≤ s.val → s.val < h2q3m11S o mem (j+1) →
        (y < h2q3m11Gp o+4*s.val ∨ h2q3m11Gp o+4*s.val+4 ≤ y)) → μ' y = μ y :=
    fun y h1 h2 => hso y ⟨Or.inl h1, h2⟩
  have hlow : ∀ y, y < h2q3m11Gp o → μ' y = μ y := fun y hy => hSame y (by omega) (fun s _ _ =>
    Or.inl (by omega))
  obtain ⟨vp', hv1, hv2⟩ : ∃ vp' : Fin o.ng → ℕ,
      (∀ s : Fin o.ng, (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) → vp' s = vpn s) ∧
      (∀ s : Fin o.ng, ¬ (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) → vp' s = vp s) :=
    ⟨fun s => if h : (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) then vpn s else vp s,
      fun s h => by simp [h], fun s h => by simp [h]⟩
  refine ⟨fun y hy => by rw [hlow y (by unfold h2q3m11Gp h2q3m11DG; omega)]; exact m1 y hy,
    m2.trans hr, h2q3s7c_globAt_frame C m3 (fun z hz => hlow z (by omega)) hr le_rfl,
    fun e he => ?_, vp', fun s hs => ?_⟩
  · obtain ⟨d1, d2⟩ := m4 e he
    refine ⟨by rw [hlow _ (by omega)]; exact d1, hr d2⟩
  · rw [hLU] at hs
    rcases Finset.mem_union.1 hs with hs | hs
    · have hsl : s.val < h2q3m11S o mem j := (hk j s).1 hs
      have hno : ¬ (h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1)) := by omega
      have := m11m_done_frame o mem μ μ' r r' _ (h2q3m11A0 o+h2q3m11Tot o mem (j+1)) vp s (m5 s hs)
        (fun y h1 h2 => hSame y (by have := s.isLt; omega) (fun s' a b => Or.inl (by omega)))
        (fun y h1 h2 => hSame y h2 (fun s' a b => Or.inr (by
          have := s'.isLt; omega))) hr (by omega)
      unfold H2q3m11Done at this ⊢
      rw [hv2 s hno]
      exact this
    · have hsr : h2q3m11S o mem j ≤ s.val ∧ s.val < h2q3m11S o mem (j+1) := by
        simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and] at hs; exact hs
      unfold H2q3m11Done
      rw [hv1 s hsr]
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hout s hsr.1 hsr.2
      refine ⟨o1, o2, ⟨by omega, ?_, ?_⟩, fun k cc => ?_⟩
      · have := o4.2.1
        have e := m11m_run_card o mem j
        rw [hT]; omega
      · exact o4.2.2
      · rw [o6 k cc]
        congr 1
        funext β
        exact hcell s β cc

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part I: the key facts used by the composition.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- Records `t ≥ S j` have key `j` iff `t < S (j+1)`. -/
theorem m11m_key_iff (o : H2Q3MObj C x hp) (mem : ℕ → ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j : ℕ)
    (t : Fin o.ng) (ht : h2q3m11S o mem j ≤ t.val) :
    h2q3m11Key o mem t = j ↔ t.val < h2q3m11S o mem (j+1) := by
  have h1 := hk j t
  have h2 := hk (j+1) t
  simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
  omega

/-- The class of the key `j = τ·NC+code`, when it has records. -/
theorem m11m_keyfacts (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC)
    (hlt : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)) :
    h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng ∧
    (o.G.fam τ).ValidCls o.D.anchor (h2Q3ClsOf (o.G.fam τ) code) ∧
    h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = code ∧
    (∀ t : Fin o.ng, h2q3m11S o mem (τ.val*o.NC+code) ≤ t.val →
      t.val < h2q3m11S o mem (τ.val*o.NC+code+1) →
      mem (o.descPtr t) = (τ.val : ℤ) ∧ mem (o.descPtr t+1) = (code : ℤ)) ∧
    (∀ t : ℕ, ∀ ht : t < o.ng, h2q3m11S o mem (τ.val*o.NC+code) < t →
      ((mem (m11m_dp o t) = (τ.val : ℤ) ∧ mem (m11m_dp o t+1) = (code : ℤ)) ↔
        t < h2q3m11S o mem (τ.val*o.NC+code+1))) := by
  obtain ⟨-, hk, hd, hv⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hle : h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (τ.val*o.NC+code+1)); simpa [h2q3m11S] using this
  have hs0 : h2q3m11S o mem (τ.val*o.NC+code) < o.ng := by omega
  have hkey0 := (m11m_key_iff o mem hk (τ.val*o.NC+code) ⟨_, hs0⟩ le_rfl).2 hlt
  obtain ⟨hv1, hv2⟩ := hv τ code ⟨_, hs0⟩ hc hkey0
  refine ⟨hle, hv1, hv2, fun t h1 h2 => ?_, fun t ht h1 => ?_⟩
  · exact (hd τ code t hc).1 ((m11m_key_iff o mem hk _ t h1).2 h2)
  · have hdp : m11m_dp o t = o.descPtr ⟨t, ht⟩ := by simp [m11m_dp, ht]
    rw [hdp, ← hd τ code ⟨t, ht⟩ hc]
    exact m11m_key_iff o mem hk _ ⟨t, ht⟩ (Nat.le_of_lt h1)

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
# H2 / Q3, marg M11 `driver`: leaves `m11d_match`, `m11d_step` (prefix `m11m_`)

Part J: registers and totals.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The registers that the blocks leave alone. -/
def M11mKeep (σ σ' : State) : Prop :=
  ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
    σ'.loc y = σ.loc y

theorem m11m_regs_of (o : H2Q3MObj C x hp) {σ σ' : State} (h : H2q3m11Regs o σ)
    (hs : M11mKeep σ σ') : H2q3m11Regs o σ' := by
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := h
  have k : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 38 → y ≠ 39 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 →
      y ≠ 44 → y ≠ 45 → σ'.loc y = σ.loc y := hs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g1
  · rw [k 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g2
  · rw [k 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g7
  · rw [k 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g8
  · rw [k 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g9
  · rw [k 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g10
  · rw [k 11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g11
  · rw [k 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g12
  · rw [k 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g13
  · rw [k 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g15
  · rw [k 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g16
  · rw [k 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g17
  · rw [k 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g18
  · rw [k 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g21
  · rw [k 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]; exact g35

theorem m11m_keep_loc {σ σ' : State} (hs : M11mKeep σ σ') (y : ℕ) (h : y = 19 ∨ y = 36 ∨ y = 37) :
    σ'.loc y = σ.loc y := by
  rcases h with rfl | rfl | rfl <;>
  exact hs _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)

theorem m11m_Tot_le (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (j : ℕ) :
    h2q3m11Tot o mem j ≤ ∑ s, o.O.keys (o.gs s)*o.D.cols :=
  Finset.sum_le_sum_of_subset (Finset.subset_univ _)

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
# H2 / Q3, marg M11 `driver`: leaf `m11d_match` (prefix `m11m_`)

The composition: `ctx` loop, scan, `run`, cursor.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_match_done : stub_pi% @m11d_match.stmt := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live τ code σ r hCl hR hH hd hcode g36 g37
    hSt hlt
  have hE := hH.1
  have hS := hH.2.1
  have hcells := hH.2.2.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨hWs3, hspw⟩ := m11m_addr o mem live hH hT
  obtain ⟨hL, hnm, hw1, hw2, hn', hw3⟩ := m11m_static o mem live hH τ
  obtain ⟨hle, hv, hcc, hdesc, hrun⟩ := m11m_keyfacts o mem live hE τ code hcode hlt
  obtain ⟨-, hk, -, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hE
  have hr11 : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  have hSt0 := hSt
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := hSt0
  have hReg0 := hReg
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := hReg0
  have hlay2 := (m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hT).2 τ (h2Q3ClsOf (o.G.fam τ) code)
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hAW : h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code) ≤ h2q3m11W o := by
    have := m11m_Tot_le o mem (τ.val*o.NC+code); unfold h2q3m11W; omega
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hDGf : o.fr₀ ≤ h2q3m11Gp o := by unfold h2q3m11Gp h2q3m11DG; omega
  have hDGK : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hDGU : h2q3m11DG o ≤ h2q3m11Us o := by omega
  unfold h2q3m11Match
  have hTcl := m11m_ctxloop A P c7a d o mem live τ code σ r hCl hH hd hcode hv g36 g37 hSt
  refine IEnds.seq _ hTcl ?_ (by unfold h2q3m11MatchT; omega)
  rintro σ1 r1 ⟨l1, hr1, hm1, hU⟩
  have hbel1 : ∀ y < o.fr₀, σ1.mem y = mem y := fun y hy => by
    rw [hm1 y (Or.inl (by omega))]; exact hMem.1 y hy
  have hMem1 : H2q3m11Mem o mem live (τ.val*o.NC+code) code σ1.mem r1 := by
    refine m11m_mem_gen o mem live _ code code σ.mem σ1.mem r r1 hMem hr1
      (fun y hy => hm1 y (Or.inl (by omega))) (fun e he => ?_)
      (fun s _ y h1 h2 => hm1 y (Or.inl (by have := s.isLt; omega)))
      (fun y h1 h2 => hm1 y (Or.inr ⟨h1, by omega⟩))
    obtain ⟨d1, d2⟩ := hMem.2.2.2.1 e he
    exact ⟨by rw [hm1 _ (Or.inl (by omega))]; exact d1, hr1 d2⟩
  have k1 : ∀ y, y ≠ 41 → y ≠ 42 → y ≠ 45 → σ1.loc y = σ.loc y := l1
  have g11' : σ1.loc 11 = (o.ng : ℤ) := by rw [k1 11 (by decide) (by decide) (by decide)]; exact g11
  have g12' : σ1.loc 12 = (o.grp : ℤ) := by rw [k1 12 (by decide) (by decide) (by decide)]; exact g12
  have g36' : σ1.loc 36 = (τ.val : ℤ) := by rw [k1 36 (by decide) (by decide) (by decide)]; exact g36
  have g37' : σ1.loc 37 = (code : ℤ) := by rw [k1 37 (by decide) (by decide) (by decide)]; exact g37
  have g38' : σ1.loc 38 = (h2q3m11S o mem (τ.val*o.NC+code) : ℤ) := by
    rw [k1 38 (by decide) (by decide) (by decide)]; exact h38
  obtain ⟨hsp, hrec⟩ := m11m_scanhyp o mem live hE (by omega) σ1 r1 (hMem.2.1.trans hr1) hbel1
  have hscan := m11d_scan_done lim P d σ1 r1 o.ng o.grp (h2q3m11S o mem (τ.val*o.NC+code))
    (h2q3m11S o mem (τ.val*o.NC+code+1)) (τ.val : ℤ) (code : ℤ) (m11m_dp o) hS g11' g12' g36' g37'
    g38' hsp hrec hlt hle (fun t h1 h2 => by
      have e1 := hbel1 (m11m_dp o t) (by have := m11m_dp_lt o mem live hE t h2; omega)
      have e2 := hbel1 (m11m_dp o t+1) (by have := m11m_dp_lt o mem live hE t h2; omega)
      rw [e1, e2]; exact hrun t h2 h1)
  refine IEnds.seq _ hscan ?_ (by unfold h2q3m11MatchT; omega)
  rintro σ2 r2 ⟨hm2, hr2, h40, hl2⟩
  subst hr2
  have hbel2 : ∀ y < o.fr₀, σ2.mem y = mem y := fun y hy => by rw [hm2]; exact hbel1 y hy
  have hlive2 : live ⊆ r2 := hMem.2.1.trans hr1
  have hfr := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem σ2.mem live r2
    hRec hbel2 hlive2
  have hE2 : H2Q3MEnv C Q Nb Mn ε ps lim o σ2.mem r2 := ⟨hn, source, plan, b, hb, hfr.1⟩
  have hBW2 := hfr.2.1 hH.2.2.2.2.1
  have hdescs : ∀ s : Fin o.ng, h2q3m11S o mem (τ.val*o.NC+code) ≤ s.val →
      s.val < h2q3m11S o mem (τ.val*o.NC+code+1) →
      σ2.mem (o.descPtr s) = (τ.val : ℤ) ∧
        σ2.mem (o.descPtr s+1) = (h2Q3ClsCode (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) : ℤ) := by
    intro s h1 h2
    have hdl := m11m_dp_lt o mem live hE s.val s.isLt
    have hdp : m11m_dp o s.val = o.descPtr s := by simp [m11m_dp, s.isLt]
    rw [hdp] at hdl
    obtain ⟨e1, e2⟩ := hdesc s h1 h2
    rw [hbel2 _ (by omega), hbel2 _ (by omega), hcc, e1, e2]; exact ⟨rfl, rfl⟩
  have hU2 : H2Q3MUnits (o.G.fam τ) (selPolicy C (o.sel τ)) (h2Q3ClsOf (o.G.fam τ) code) σ2.mem
      r2 (h2q3m11Us o) (h2q3m11A0 o) := by rw [hm2]; exact hU
  obtain ⟨hS1, hle2, hLU, hTt, hTle⟩ := m11m_Lo_succ o mem hk (τ.val*o.NC+code)
  have e := m11m_run_card o mem (τ.val*o.NC+code)
  have hRunC := hR lim (d+1) o σ2.mem r2 τ (h2Q3ClsOf (o.G.fam τ) code)
    (h2q3m11S o mem (τ.val*o.NC+code)) (h2q3m11S o mem (τ.val*o.NC+code+1)) (h2q3m11Us o)
    (h2q3m11A0 o) (h2q3m11Gp o) (h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code)) (h2q3m11W o)
    hE2 hS (by omega) hv (le_of_lt hlt) hle hdescs hU2
    hDGf (by omega) (by omega) (by unfold h2q3m11W at hAW ⊢; omega)
    (by omega) hH.2.2.2.1 (by rw [← hL]; exact hw1) hBW2
  have hl2' : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → σ2.loc y = σ1.loc y := hl2
  have f2 : ∀ y, y ≠ 40 → y ≠ 43 → y ≠ 44 → y ≠ 41 → y ≠ 42 → y ≠ 45 → σ2.loc y = σ.loc y :=
    fun y a b c d e f => by rw [hl2' y a b c, k1 y d e f]
  have a1 : σ2.loc 1 = (o.r₀ : ℤ) := by
    rw [f2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g1
  have a38 : σ2.loc 38 = (h2q3m11S o mem (τ.val*o.NC+code) : ℤ) := by
    rw [f2 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h38
  have a17 : σ2.loc 17 = (h2q3m11Us o : ℤ) := by
    rw [f2 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g17
  have a16 : σ2.loc 16 = (h2q3m11Gp o : ℤ) := by
    rw [f2 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact g16
  have a39 : σ2.loc 39 = ((h2q3m11A0 o+h2q3m11Tot o mem (τ.val*o.NC+code) : ℕ) : ℤ) := by
    rw [f2 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h39
  have a19 : σ2.loc 19 = (h2q3m11W o : ℤ) := by
    rw [f2 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h19
  refine H2q3s5.IEnds.callI hRunC (.cons (H2q3s5.IPR.var a1) (.cons (H2q3s5.IPR.var a38)
    (.cons (H2q3s5.IPR.var h40) (.cons (H2q3s5.IPR.var a17) (.cons (H2q3s5.IPR.var a16)
    (.cons (H2q3s5.IPR.var a39) (.cons (H2q3s5.IPR.var a19) .nil))))))) (by omega) ?_ ?_
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    unfold h2q3m11MatchT h2q3m11RunB
    omega
  rintro ret μ' r' ⟨vpn, hret, hso, hlive', hall⟩ σ3 l39 lk hm3
  have hK3 : ∀ y, y ≠ 39 → σ3.loc y = σ2.loc y := lk
  refine H2q3s5.IEnds.setL (H2q3s5.IPR.var (σ := σ3) (r := r') (x := 40) (z := (h2q3m11S o mem
    (τ.val*o.NC+code+1) : ℤ)) (by rw [hK3 40 (by decide)]; exact h40)) ?_ ?_
  · simp only [Expr.cost]
    unfold h2q3m11MatchT h2q3m11RunB
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  intro σ4 l38 lk4 hm4
  have hK : M11mKeep σ σ4 := fun y a b c d' e' f' g' h' i' j' => by
    rw [lk4 y c, hK3 y d', hl2' y e' h' i', k1 y f' g' j']
  refine ⟨by rw [m11m_keep_loc hK 36 (by simp)]; exact g36,
    by rw [m11m_keep_loc hK 37 (by simp)]; exact g37,
    m11m_regs_of o hReg hK, by rw [m11m_keep_loc hK 19 (by simp)]; exact h19, l38, ?_, ?_⟩
  · rw [lk4 39 (by decide), l39, hret, hTt, ← e]
    push_cast; ring
  · rw [hm4, hm3]
    have hs0 : ∀ y, y < o.fr₀ → μ' y = mem y := fun y hy => by
      rw [hso y ⟨Or.inl (by omega), fun s _ _ => Or.inl (by omega)⟩]; exact hbel2 y hy
    have hfr' := m11d_frame_done C Q Nb Mn ε ps lim x hp hn source plan b hb o mem μ' live r' hRec
      hs0 (hlive2.trans hlive')
    exact m11m_mem_run o mem live _ code (h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ)
      (h2Q3ClsOf (o.G.fam τ) code) o.D.count) σ1.mem μ' r2 r' hMem1 hlive' hk vpn
      ⟨by rw [← hm2]; exact hso, hall⟩ (fun s β cc => hfr'.2.2 s β cc)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part A: the loop state under register changes and when the key has no records.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The loop state only reads the registers `0 … 39` outside the temporaries. -/
theorem m11m_st_of_loc (o : H2Q3MObj C x hp) {mem : ℕ → ℤ} {live : Set ℤ} {j dc : ℕ} {σ σ' : State}
    {r : Set ℤ} (h : H2q3m11St o mem live j dc σ r)
    (hl : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
      σ'.loc y = σ.loc y) (hm : σ'.mem = σ.mem) : H2q3m11St o mem live j dc σ' r := by
  obtain ⟨hR, h19, h38, h39, hM⟩ := h
  refine ⟨m11m_regs_of o hR (fun y a b c d e f g h i j' => hl y a b e f g h i j'), ?_, ?_, ?_, ?_⟩
  · rw [hl 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h19
  · rw [hl 38 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h38
  · rw [hl 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]; exact h39
  · rw [hm]; exact hM

/-- The record at `S j` is of key `j` iff the descriptor test passes. -/
theorem m11m_hit_iff (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live) (τ : Fin o.T) (code : ℕ) (hc : code < o.NC) :
    h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1) ↔
      (h2q3m11S o mem (τ.val*o.NC+code) < o.ng ∧
        mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) = (τ.val : ℤ) ∧
        mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))+1) = (code : ℤ)) := by
  obtain ⟨-, hk, hd, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  have hle : h2q3m11S o mem (τ.val*o.NC+code+1) ≤ o.ng := by
    have := Finset.card_le_univ (h2q3m11Lo o mem (τ.val*o.NC+code+1)); simpa [h2q3m11S] using this
  constructor
  · intro hlt
    have hs0 : h2q3m11S o mem (τ.val*o.NC+code) < o.ng := by omega
    refine ⟨hs0, ?_⟩
    have hdp : m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code)) =
        o.descPtr ⟨h2q3m11S o mem (τ.val*o.NC+code), hs0⟩ := by simp [m11m_dp, hs0]
    rw [hdp]
    exact (hd τ code ⟨_, hs0⟩ hc).1 ((m11m_key_iff o mem hk _ ⟨_, hs0⟩ le_rfl).2 hlt)
  · rintro ⟨hs0, e1, e2⟩
    have hdp : m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code)) =
        o.descPtr ⟨h2q3m11S o mem (τ.val*o.NC+code), hs0⟩ := by simp [m11m_dp, hs0]
    rw [hdp] at e1 e2
    exact (m11m_key_iff o mem hk _ ⟨_, hs0⟩ le_rfl).1 ((hd τ code ⟨_, hs0⟩ hc).2 ⟨e1, e2⟩)

/-- No record of key `j`: the state at `j+1` is the state at `j`. -/
theorem m11m_st_stay (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hk : ∀ (j : ℕ) (s : Fin o.ng), s ∈ h2q3m11Lo o mem j ↔ s.val < h2q3m11S o mem j) (j dc : ℕ)
    (σ : State) (r : Set ℤ) (h : H2q3m11St o mem live j dc σ r)
    (hn : ¬ h2q3m11S o mem j < h2q3m11S o mem (j+1)) : H2q3m11St o mem live (j+1) dc σ r := by
  obtain ⟨e1, e2⟩ := m11m_Lo_stay o mem hk j hn
  obtain ⟨-, -, hLU, -, -⟩ := m11m_Lo_succ o mem hk j
  have hR : m11m_Run o mem j = ∅ := by
    ext s; simp only [m11m_Run, Finset.mem_filter, Finset.mem_univ, true_and]
    simp; omega
  have hL : h2q3m11Lo o mem (j+1) = h2q3m11Lo o mem j := by rw [hLU, hR]; simp
  obtain ⟨hR0, h19, h38, h39, hM⟩ := h
  refine ⟨hR0, h19, by rw [e1]; exact h38, by rw [e2]; exact h39, ?_⟩
  unfold H2q3m11Mem at hM ⊢
  rw [hL, e2]; exact hM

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
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part B: the match test of `h2q3m11Step` on registers (abstract in the record `s` and the
descriptor pointer `d`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The match test of the step. -/
def m11mTest (m : Stmt) : Stmt :=
  .ite (v 38 <' v 11)
    (.set 43 (M ((v 12 +' (k 5 *' v 38)) +' k 3)) ;;
      .ite (M (v 43) =' v 36) (.ite (M (v 43 +' k 1) =' v 37) m .skip) .skip)
    .skip

/-- The facts the test reads. -/
structure M11mTestIn (lim : Limits) (σ : State) (r : Set ℤ) (s ng grp dp : ℕ) (τc code : ℤ) :
    Prop where
  g11 : σ.loc 11 = (ng : ℤ)
  g12 : σ.loc 12 = (grp : ℤ)
  g36 : σ.loc 36 = τc
  g37 : σ.loc 37 = code
  g38 : σ.loc 38 = (s : ℤ)
  hsp : grp+5*ng+3 ≤ lim.space
  hrec : s < ng → σ.mem (grp+5*s+3) = (dp : ℤ) ∧ ((grp+5*s+3 : ℕ) : ℤ) ∈ r ∧ dp+1 < lim.space ∧
    ((dp : ℕ) : ℤ) ∈ r ∧ ((dp+1 : ℕ) : ℤ) ∈ r

theorem m11m_test_miss {m : Stmt} {σ : State} {r : Set ℤ} {s ng grp dp : ℕ} {τc code : ℤ}
    (hS : Std lim) (hi : M11mTestIn lim σ r s ng grp dp τc code)
    (hmiss : ¬ (s < ng ∧ σ.mem dp = τc ∧ σ.mem (dp+1) = code)) :
    IEnds lim P d (m11mTest m) σ r 50 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have hsp := hi.hsp
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have hsk : ∀ T, IEnds lim P d (.skip : Stmt) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y :=
    fun T => IEnds.skip ⟨rfl, rfl, fun _ _ => rfl⟩
  have c1 := H2q3s5.ICR.lt (lim := lim) (r := r) (H2q3s5.IPR.var hi.g38) (H2q3s5.IPR.var hi.g11)
  unfold m11mTest
  refine H2q3s5.IEnds.iteL c1 (fun h => ?_) (fun h => (hsk _)) (by simp [Cond.cost, Expr.cost])
  have hs : s < ng := by exact_mod_cast h
  obtain ⟨hm, hl, hd1, hdl, hd1l⟩ := hi.hrec hs
  refine H2q3s5.IEnds.setI (z := (dp : ℤ)) (H2q3s5.IPR.load (H2q3s5.IPR.addN
    (H2q3s5.IPR.addN (H2q3s5.IPR.var hi.g12) (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega))
      (H2q3s5.IPR.var hi.g38) (cS _ (by omega))) (cS _ (by omega)))
    (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega))) (by omega) hm hl)
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have k36 : σ1.loc 36 = τc := by rw [o1 36 (by decide)]; exact hi.g36
  have k37 : σ1.loc 37 = code := by rw [o1 37 (by decide)]; exact hi.g37
  have hq : ∀ T, IEnds lim P d (.skip : Stmt) σ1 r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ ∀ y, y ≠ 43 → σ'.loc y = σ.loc y :=
    fun T => IEnds.skip ⟨by rw [m1], rfl, fun y hy => by rw [o1 y hy]⟩
  have l1 : H2q3s5.IPR lim σ1 r (M (v 43)) (σ.mem dp) :=
    H2q3s5.IPR.load (H2q3s5.IPR.var a1) (by omega) (by rw [m1]) hdl
  have c2 := H2q3s5.ICR.eq l1 (H2q3s5.IPR.var k36)
  refine H2q3s5.IEnds.iteL c2 (fun h2 => ?_) (fun _ => hq _) (by simp [Cond.cost, Expr.cost])
  have l3 : H2q3s5.IPR lim σ1 r (M (v 43 +' k 1)) (σ.mem (dp+1)) :=
    H2q3s5.IPR.load (H2q3s5.IPR.addN (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
      (cS _ (by omega))) (by omega) (by rw [m1]) hd1l
  have c3 := H2q3s5.ICR.eq l3 (H2q3s5.IPR.var k37)
  exact H2q3s5.IEnds.iteL c3 (fun h3 => absurd ⟨hs, h2, h3⟩ hmiss) (fun _ => hq _)
    (by simp [Cond.cost, Expr.cost])

theorem m11m_test_hit {m : Stmt} {σ : State} {r : Set ℤ} {s ng grp dp : ℕ} {τc code : ℤ}
    {T : ℕ} {Qm : State → Set ℤ → Prop}
    (hS : Std lim) (hi : M11mTestIn lim σ r s ng grp dp τc code)
    (hs : s < ng) (h2 : σ.mem dp = τc) (h3 : σ.mem (dp+1) = code)
    (hm : ∀ σ1 : State, σ1.loc 43 = (dp : ℤ) → (∀ y, y ≠ 43 → σ1.loc y = σ.loc y) →
      σ1.mem = σ.mem → IEnds lim P d m σ1 r T Qm) :
    IEnds lim P d (m11mTest m) σ r (T+50) Qm := by
  have hw := hS.const_le
  have hspw := hS.space_le
  have hsp := hi.hsp
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hspw
  have c1 := H2q3s5.ICR.lt (lim := lim) (r := r) (H2q3s5.IPR.var hi.g38) (H2q3s5.IPR.var hi.g11)
  unfold m11mTest
  refine H2q3s5.IEnds.iteL c1 (fun h => ?_) (fun h => absurd (by exact_mod_cast hs) h)
    (by simp [Cond.cost, Expr.cost])
  obtain ⟨hm0, hl, hd1, hdl, hd1l⟩ := hi.hrec hs
  refine H2q3s5.IEnds.setI (z := (dp : ℤ)) (H2q3s5.IPR.load (H2q3s5.IPR.addN
    (H2q3s5.IPR.addN (H2q3s5.IPR.var hi.g12) (H2q3s5.IPR.mulN (H2q3s5.IPR.const (n := 5) (by omega))
      (H2q3s5.IPR.var hi.g38) (cS _ (by omega))) (cS _ (by omega)))
    (H2q3s5.IPR.const (n := 3) (by omega)) (cS _ (by omega))) (by omega) hm0 hl)
    (by simp [Expr.cost]) fun σ1 a1 o1 m1 => ?_
  have k36 : σ1.loc 36 = τc := by rw [o1 36 (by decide)]; exact hi.g36
  have k37 : σ1.loc 37 = code := by rw [o1 37 (by decide)]; exact hi.g37
  have l1 : H2q3s5.IPR lim σ1 r (M (v 43)) (σ.mem dp) :=
    H2q3s5.IPR.load (H2q3s5.IPR.var a1) (by omega) (by rw [m1]) hdl
  have c2 := H2q3s5.ICR.eq l1 (H2q3s5.IPR.var k36)
  refine H2q3s5.IEnds.iteL c2 (fun _ => ?_) (fun h => absurd h2 h) (by simp [Cond.cost, Expr.cost])
  have l3 : H2q3s5.IPR lim σ1 r (M (v 43 +' k 1)) (σ.mem (dp+1)) :=
    H2q3s5.IPR.load (H2q3s5.IPR.addN (H2q3s5.IPR.var a1) (H2q3s5.IPR.const (n := 1) (by omega))
      (cS _ (by omega))) (by omega) (by rw [m1]) hd1l
  have c3 := H2q3s5.ICR.eq l3 (H2q3s5.IPR.var k37)
  refine H2q3s5.IEnds.iteL c3 (fun _ => ?_) (fun h => absurd h3 h) (by simp [Cond.cost, Expr.cost])
  exact (hm σ1 a1 o1 m1).mono (by simp [Cond.cost, Expr.cost]) fun _ _ h => h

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
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

Part C: the odometer tail.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {P : Program} {d : ℕ}

theorem m11m_nmax_w (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) {j dc : ℕ} {σ : State}
    {r : Set ℤ} (hSt : H2q3m11St o mem live j dc σ r) : (o.nmax : ℤ) ≤ lim.word := by
  obtain ⟨hE, hS, hcells, -⟩ := hH
  have hspw := hS.space_le
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hF0 : 0 < o.F := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, hbase, -⟩ := hRec
    obtain ⟨-, hDict, -⟩ := hbase
    exact hDict.1
  have hFC : 10+o.T*o.F ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hNCs : o.NC ≤ lim.space := by
    obtain ⟨-, -, -, -, -, -, hG, -⟩ := hSt
    obtain ⟨L, nmax, unitTab, nTab, cat, polTab, -, hgIn, -, -, -, -, -, -, -, -, hpolIn⟩ := hG
    have h1 : o.NC ≤ o.T*o.NC*o.F*2 := by
      have : 1 ≤ o.T*o.F*2 := by have := Nat.mul_pos hT hF0; omega
      calc o.NC = o.NC*1 := (mul_one _).symm
        _ ≤ o.NC*(o.T*o.F*2) := Nat.mul_le_mul_left _ this
        _ = o.T*o.NC*o.F*2 := by ring
    have h2 := hpolIn.2.1
    have h3 : h2q3m11DG o ≤ lim.space := by unfold h2q3m11DG; omega
    omega
  have hle : o.nmax+1 ≤ o.NC := by
    rw [hNC]; exact Nat.le_self_pow (Nat.pos_iff_ne_zero.mp (Nat.mul_pos hF0 (Nat.succ_pos o.L))) _
  exact le_trans (by exact_mod_cast (show o.nmax ≤ lim.space by omega)) hspw

/-- The odometer tail after the match test. -/
theorem m11m_tail (o : H2Q3MObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live) (hT : 0 < o.T) (j code : ℕ)
    (σ : State) (r : Set ℤ) (hSt : H2q3m11St o mem live j code σ r) :
    IEnds lim P d (.set 30 (k 1) ;; Stmt.for 28 (v 35) h2q3s7cOdoStep) σ r
      (40*h2q3m11K o+10) fun σ' r' => (∀ y, y ≠ 28 → y ≠ 30 → σ'.loc y = σ.loc y) ∧
        H2q3m11St o mem live j (code+1) σ' r' := by
  have hS := hH.2.1
  have hcells := hH.2.2.1
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hH.1
  have hnw := m11m_nmax_w o mem live hH hT hSt
  obtain ⟨hW3, -⟩ := m11d_lay_done C Q Nb Mn ε ps lim o mem live hH.1 hT
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := id hSt
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := id hReg
  have hDGK : h2q3m11DG o+h2q3m11K o = h2q3m11Gp o := rfl
  have hGU : h2q3m11Gp o+4*o.ng = h2q3m11Us o := rfl
  have hUA : h2q3m11Us o ≤ h2q3m11A0 o := by unfold h2q3m11A0; omega
  have hAW : h2q3m11A0 o ≤ h2q3m11W o := by unfold h2q3m11W; omega
  have hmem := hMem
  obtain ⟨m1, m2, m3, m4, vp, m5⟩ := hmem
  refine (H2q3s5.h2q3s7c_odo (lim := lim) (P := P) (d := d) hS g15 g21 g35 (by omega) hnw m4).mono
    le_rfl ?_
  rintro σ' r' ⟨hl, hr, hdig, hz⟩
  refine ⟨fun y a b => hl y a b, ?_⟩
  have hK : M11mKeep σ σ' := fun y a b c e f g h i j' k' => hl y a b
  refine ⟨m11m_regs_of o hReg hK, ?_, ?_, ?_, ?_⟩
  · rw [hl 19 (by decide) (by decide)]; exact h19
  · rw [hl 38 (by decide) (by decide)]; exact h38
  · rw [hl 39 (by decide) (by decide)]; exact h39
  · exact m11m_mem_gen o mem live j code (code+1) σ.mem σ'.mem r r' hMem hr
      (fun z hz' => hz z (Or.inl hz')) hdig
      (fun s _ y h1 h2 => hz y (Or.inr (by have := s.isLt; omega)))
      (fun y h1 h2 => hz y (Or.inr (by omega)))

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
# H2 / Q3, marg M11 `driver`: leaf `m11d_step` (prefix `m11m_`)

The composition: match test, `match`, odometer.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 4000000 in
theorem m11d_step_done : stub_pi% @m11d_step.stmt := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live τ code σ r hCl hR hH hd hcode g36 g37
    hSt
  have hE := hH.1
  have hS := hH.2.1
  have hcells := hH.2.2.1
  have hT : 0 < o.T := by have := τ.isLt; omega
  obtain ⟨-, hk, -, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  obtain ⟨hn, source, plan, b, hb, hRec⟩ := id hE
  have hr11 : o.r₀+11 ≤ o.fr₀ := hRec.2.2.1
  have hgr : o.grp+5*o.ng+3 ≤ lim.space := by
    obtain ⟨-, -, -, -, -, -, -, -, hR9, -⟩ := hRec
    have := hR9.2.1
    omega
  obtain ⟨hReg, h19, h38, h39, hMem⟩ := id hSt
  obtain ⟨g1, g2, g7, g8, g9, g10, g11, g12, g13, g15, g16, g17, g18, g21, g35⟩ := id hReg
  obtain ⟨hsp, hrec⟩ := m11m_scanhyp o mem live hE (by omega) σ r hMem.2.1 hMem.1
  have hin : M11mTestIn lim σ r (h2q3m11S o mem (τ.val*o.NC+code)) o.ng o.grp
      (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) (τ.val : ℤ) (code : ℤ) :=
    ⟨g11, g12, g36, g37, h38, hgr, fun h => hrec _ h⟩
  have hiff := m11m_hit_iff o mem live hE τ code hcode
  have hStepT : h2q3m11StepT o mem c7a c10 τ code =
      40*h2q3m11K o+60+(if h2q3m11S o mem (τ.val*o.NC+code) <
        h2q3m11S o mem (τ.val*o.NC+code+1) then h2q3m11MatchT o mem c7a c10 τ code else 0) := rfl
  unfold h2q3m11Step
  by_cases hlt : h2q3m11S o mem (τ.val*o.NC+code) < h2q3m11S o mem (τ.val*o.NC+code+1)
  · obtain ⟨hs, e1, e2⟩ := hiff.1 hlt
    have hd1 := m11m_dp_lt o mem live hE _ hs
    rw [← hMem.1 _ (by omega)] at e1
    rw [← hMem.1 _ (by omega)] at e2
    rw [hStepT, if_pos hlt]
    refine IEnds.seq (h2q3m11MatchT o mem c7a c10 τ code+50)
      (m11m_test_hit (Qm := fun σ' r' => σ'.loc 36 = (τ.val : ℤ) ∧ σ'.loc 37 = (code : ℤ) ∧
        H2q3m11St o mem live (τ.val*o.NC+code+1) code σ' r') hS hin hs e1 e2
      (fun σ1 l43 lk m1 => ?_)) ?_ (by omega)
    · have hl : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
          σ1.loc y = σ.loc y := fun y _ _ _ _ _ h _ _ => lk y h
      exact m11d_match_done C Q Nb Mn ε ps A P c7a c10 lim d o mem live τ code σ1 r hCl hR hH
        hd hcode (by rw [lk 36 (by decide)]; exact g36) (by rw [lk 37 (by decide)]; exact g37)
        (m11m_st_of_loc o hSt hl m1) hlt
    · rintro σ' r' ⟨l36, l37, hSt'⟩
      refine (m11m_tail (P := P) (d := d) o mem live hH hT _ _ σ' r' hSt').mono (by omega) ?_
      rintro σ'' r'' ⟨hl, hSt''⟩
      exact ⟨by rw [hl 36 (by decide) (by decide)]; exact l36,
        by rw [hl 37 (by decide) (by decide)]; exact l37, hSt''⟩
  · have hmiss : ¬ (h2q3m11S o mem (τ.val*o.NC+code) < o.ng ∧
        σ.mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))) = (τ.val : ℤ) ∧
        σ.mem (m11m_dp o (h2q3m11S o mem (τ.val*o.NC+code))+1) = (code : ℤ)) := by
      intro ⟨a, b', c'⟩
      have hd1 := m11m_dp_lt o mem live hE _ a
      rw [hMem.1 _ (by omega)] at b'
      rw [hMem.1 _ (by omega)] at c'
      exact hlt (hiff.2 ⟨a, b', c'⟩)
    rw [hStepT, if_neg hlt]
    refine IEnds.seq 50 (m11m_test_miss (P := P) (d := d) (m := h2q3m11Match A.ctx A.run) hS hin hmiss)
      ?_ (by omega)
    rintro σ' r' ⟨m1, rfl, hl⟩
    have hl' : ∀ y, y ≠ 28 → y ≠ 30 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
        σ'.loc y = σ.loc y := fun y _ _ _ _ _ h _ _ => hl y h
    have hSt1 := m11m_st_stay o mem live hk _ _ σ' r' (m11m_st_of_loc o hSt hl' m1) hlt
    refine (m11m_tail (P := P) (d := d) o mem live hH hT _ _ σ' r' hSt1).mono (by omega) ?_
    rintro σ'' r'' ⟨hl2, hSt''⟩
    exact ⟨by rw [hl2 36 (by decide) (by decide), hl 36 (by decide)]; exact g36,
      by rw [hl2 37 (by decide) (by decide), hl 37 (by decide)]; exact g37, hSt''⟩

end

end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
noncomputable section
/-- (K1a-c, proved from the parts) -/
theorem h2Q3K1a_fill_of_parts : stub_pi% @h2Q3K1a_fill.stmt := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_fScan_done
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_fAddr_done
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_fCrop_done
  obtain ⟨c4, ⟨s4⟩⟩ := h2Q3K1a2_fPrep_done Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_fTop_done Q ps c1 c2 c3 c4
  exact ⟨c, ⟨h2q3k1a2Sub (·.fill) (h2q3k1a2Comp s1 s2 s3 s4 sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩
/-- (K1a-b, proved from the parts) -/
theorem h2Q3K1a_band_of_parts : stub_pi% @h2Q3K1a_band.stmt := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_bCat_done
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_bSrc_done Q ps
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_bFwht_done
  obtain ⟨c4, ⟨s4⟩⟩ := h2Q3K1a2_bGate_done Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_bTop_of_parts Q ps c1 c2 c3 c4
  exact ⟨c, ⟨h2q3k1a2Sub (·.band) (h2q3k1a2Comp s1 s2 s3 s4 sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩
/-- (K1a-a, proved from the parts) -/
theorem h2Q3K1a_loc_of_parts : stub_pi% @h2Q3K1a_loc.stmt := by
  intro Q ps
  obtain ⟨c1, ⟨s1⟩⟩ := h2Q3K1a2_lTab_done
  obtain ⟨c2, ⟨s2⟩⟩ := h2Q3K1a2_lPass_done
  obtain ⟨c3, ⟨s3⟩⟩ := h2Q3K1a2_lGood_done
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a2_lTop_done Q ps c1 c2 c3
  exact ⟨c, ⟨h2q3k1a2Sub (·.loc) (h2q3k1a2Comp s1 s2 s3 (h2q3k1a2Nil (·.a4)) sT)
    fun A _ ⟨_, hB, g⟩ => g A hB.symm⟩⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
theorem h2Q3K1a_top_done : stub_pi% @h2Q3K1a_top.stmt := by
  intro Q ps hpc cl cb cf cr
  obtain ⟨ct, ⟨sT⟩⟩ := h2q3k1atp_tabs_done Q ps
  obtain ⟨ck, ⟨sK⟩⟩ := h2q3k1atp_key_done Q ps
  exact ⟨_, ⟨h2q3k1atpPart Q ps hpc cl cb cf cr ct ck sT sK⟩⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- (F1a, proved from the parts) -/
theorem h2Q3K_k1a_octx_of_parts : stub_pi% @h2Q3K_k1a_octx.stmt := by
  intro Q ps hpc
  obtain ⟨cr, hR⟩ := h2Q3K1a_reader_done
  obtain ⟨cl, ⟨sL⟩⟩ := h2Q3K1a_loc_of_parts Q ps
  obtain ⟨cb, ⟨sB⟩⟩ := h2Q3K1a_band_of_parts Q ps
  obtain ⟨cf, ⟨sF⟩⟩ := h2Q3K1a_fill_of_parts Q ps
  obtain ⟨c, ⟨sT⟩⟩ := h2Q3K1a_top_done Q ps hpc cl cb cf cr
  exact ⟨c, ⟨h2q3k1aPart Q ps cl cb cf cr c sL sB sF sT hR⟩⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
noncomputable section
open Classical in
theorem h2q3k1bl_top_spec (Q : H2MDictReq) (ps : PlanStage) (cs cw : ℕ) (A : H2Q3KAddr)
    (A1 : H2Q3K1bAddr) (P : Program) (hop : A1.oper = A.oper)
    (hb : P[A.dict]? = some (h2q3k1bBody A1.seed A1.sweep))
    (hS : H2Q3K1bSeedSpec Q ps cs A1 P) (hW : H2Q3K1bSweepSpec Q ps cw A1 P) :
    H2Q3KDictSpec Q ps (cs+cw+300) A P := by
  intro lim d x _ hp hn source plan bb hbb mem live o right operand B oc ctx fuel dst w run hRec hStd
    hd hSeg hSpan hfr hOp hrun hctx hB hBW hocdst hdstw hws hWd
  have hOp' := hOp
  rw [← hop] at hOp'
  have hseed := hS lim (d+1) hn source plan bb hbb mem live o right operand B oc ctx fuel w run hRec
    hStd (by omega) hSeg hSpan hfr hOp' hrun hctx hB hBW (by omega) hws hWd
  refine IMeets.of_body hb ?_
  rw [h2q3k1bBody_eq]
  obtain ⟨f1, f2, f3, f4, f5, g1, g2, g3, l1, l2, l3, l4, l5, hoffle, hoffsp, hoffval, hs1, hsp4,
    hcnt, hmono, hpos⟩ := h2q3k1bl_rec_facts hRec
  have hcnt' : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hcnt
  have hspw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hfit := h2q3k1bl_fit (h2QSites x hp) o.D.count
  set σ0 : State := ⟨frame [(o.r₀ : ℤ), (oc : ℤ), (if right then 1 else 0), (dst : ℤ), (w : ℤ)], mem⟩
    with hσ0
  have hc1 := h2q3k1bl_call (d := d) (x := 5) (σ := σ0) (args := [v 0, v 1, v 2, v 4])
    (vals := [(o.r₀ : ℤ), (oc : ℤ), (if right then 1 else 0), (w : ℤ)]) hseed
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    (by simp [σ0, Expr.val, frame]) (by omega)
  set X := (o.D.count+1)*((h2QSites x hp+1)^4+fuel) with hX
  set Y := (o.D.count+1)*(h2QSites x hp+1)^4 with hY
  have hYX : Y ≤ X := Nat.mul_le_mul_left _ (by omega)
  have hXc : o.D.count+1 ≤ X := by
    have h1 : 1 ≤ (h2QSites x hp+1)^4 := Nat.one_le_pow _ _ (by omega)
    calc o.D.count+1 = (o.D.count+1)*1 := by ring
      _ ≤ X := Nat.mul_le_mul_left _ (by omega)
  have hcw : cw*Y ≤ cw*X := Nat.mul_le_mul_left _ hYX
  have hTT : (cs+cw+300)*X = cs*X + cw*X + 300*X := by ring
  have hc1' := hc1.mono (T' := 6+cs*X) (by simp [Expr.cost]) fun _ _ h => h
  refine IEnds.seq (6+cs*X) hc1' ?_ (by omega)
  rintro σ1 r1 ⟨hl1, ret1, hF1, hL1, hS1, hV1⟩
  have hmem1 : ∀ y < w, σ1.mem y = mem y := fun y hy => hF1 y (Or.inl hy)
  have hsw := hW lim (d+1) hn source plan bb hbb mem σ1.mem live r1 o right operand B w hRec hStd
    (by omega) hB hBW (by omega) hws hWd hmem1 hL1 hS1 hV1
  have hc2 := h2q3k1bl_call (d := d) (x := 5) (σ := σ1) (args := [v 0, v 2, v 4])
    (vals := [(o.r₀ : ℤ), (if right then 1 else 0), (w : ℤ)]) hsw
    (by intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl <;> exact ⟨_, rfl⟩)
    (by simp [Expr.val, hl1 0 (by decide), hl1 2 (by decide), hl1 4 (by decide), hσ0, frame])
    (by omega)
  have hc2' := hc2.mono (T' := 5+cw*X) (by simp [Expr.cost]; omega) fun _ _ h => h
  refine IEnds.seq (5+cw*X) hc2' ?_ (by omega)
  rintro σ2 r2 ⟨hl2, ret2, hF2, hL2, hS2, hV2⟩
  have hmem2 : ∀ y < w, σ2.mem y = mem y := fun y hy => (hF2 y (Or.inl hy)).trans (hmem1 y hy)
  have hloc : ∀ y, y ≠ 5 → σ2.loc y = σ0.loc y := fun y hy => (hl2 y hy).trans (hl1 y hy)
  have m1 : σ2.mem (o.r₀+1) = o.rw := by rw [hmem2 _ (by omega)]; exact f1
  have m2 : σ2.mem (o.rw+2) = o.dsc := by rw [hmem2 _ (by omega)]; exact f2
  have m3 : σ2.mem o.dsc = h2QSites x hp := by rw [hmem2 _ (by omega)]; exact f3
  have m6 : σ2.mem (o.r₀+6) = o.D.count := by
    rw [hmem2 _ (by omega), f4]; exact_mod_cast hcnt'
  have hlr : live ⊆ r2 := hL1.trans hL2
  have hcol : 16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+o.D.count+1 ≤ h2Q3KColWs o.D := by
    unfold h2Q3KColWs; simp only [pow_two] at hfit ⊢
    have e : o.D.count*(h2QSites x hp+1) = o.D.count*h2QSites x hp+o.D.count := by ring
    rw [e] at hfit; clear * - hfit; omega
  have htail := h2q3k1bl_tail (d := d) (P := P) (σ := σ2) (r := r2) (r0 := o.r₀) (rw := o.rw) (dsc := o.dsc)
    (S := h2QSites x hp) (cnt := o.D.count) (dst := dst) (w := w) hspw hStd.const_le
    (by rw [hloc 0 (by decide)]; simp [hσ0, frame]) (by rw [hloc 3 (by decide)]; simp [hσ0, frame])
    (by rw [hloc 4 (by decide)]; simp [hσ0, frame]) m1 m2 m3 m6 (hlr l1) (hlr l2) (hlr l3) (hlr l4)
    (by omega) (by omega) (by omega) (by omega)
    (by omega) hdstw
    (fun j hj => by
      have h1 := hS2 (j : ℤ) (by positivity) (by rw [hcnt]; exact_mod_cast hj)
      have h3 : ((w+16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+j : ℕ) : ℤ) =
          ((h2q3k1bArena w (h2QSites x hp) : ℕ) : ℤ) + (h2Q3KTCount o.D o.e : ℕ) * (h2QSites x hp : ℕ) + (j : ℤ) := by
        rw [hcnt]; simp only [h2q3k1bArena, pow_two]; push_cast; ring
      rw [h3]; exact h1)
  refine htail.mono (by omega) ?_
  rintro σ' r' ⟨hF, hV, hr, hm⟩
  refine ⟨fun y ⟨h1, h2⟩ => ?_, hlr.trans hr, fun i h0 h1 => ?_, fun j => ?_⟩
  · rw [hF y h1, hF2 y h2, hF1 y h2]
  · lift i to ℕ using h0
    have := hm i (by exact_mod_cast h1)
    push_cast at this; exact this
  · have hj : (j : ℕ) < o.D.count := j.2
    have hj' : (Fin.cast hcnt.symm j : Fin (h2Q3KTCount o.D o.e)) = ⟨j, by rw [hcnt]; exact hj⟩ := rfl
    have e1 : σ2.mem (h2q3k1bArena w (h2QSites x hp) + h2Q3KTCount o.D o.e * h2QSites x hp + j) =
        selectorHighDictionaryCanonicalValue (selectorHighDictionaryHalfNormal (mid x hp + outer x hp) !right)
          (h2q3k1bRaw right operand) Finset.univ ↑((h2q3k1bRank o.D o.e).symm (Fin.cast hcnt.symm j)) :=
      hV2 (Fin.cast hcnt.symm j)
    have e2 : σ2.mem (w+16*((h2QSites x hp+8)*(h2QSites x hp+8))+o.D.count*h2QSites x hp+j) =
        σ2.mem (h2q3k1bArena w (h2QSites x hp) + h2Q3KTCount o.D o.e * h2QSites x hp + j) := by
      rw [hcnt]; simp only [h2q3k1bArena, pow_two]
    have e3 := selectorHighDictionaryPhysicalCanonicalValue right operand
      ((h2q3k1bRank o.D o.e).symm (Fin.cast hcnt.symm j)).val
    have e4 := h2q3k1b_dictVal o.D o.e hpos right operand
      (h2Q3KTLeaf o.D o.e (Fin.cast hcnt.symm j))
    rw [hV j hj, e2, e1]
    refine e3.trans ?_
    rw [h2Q3KT_leaf_done o.D o.e hmono j, e4]
    rfl
/-- (K1b-c) The top body meets the dictionary specification. -/
theorem h2Q3K1b_top_done : stub_pi% @h2Q3K1b_top.stmt := by
  intro Q ps cs cw
  exact ⟨cs+cw+300, fun A A1 P hop hb hS hW => h2q3k1bl_top_spec Q ps cs cw A A1 P hop hb hS hW⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- (F1b, proved from the parts) -/
theorem h2Q3K_k1b_dict_of_parts : stub_pi% @h2Q3K_k1b_dict.stmt := by
  intro Q ps
  obtain ⟨cs, ⟨sS⟩⟩ := h2Q3K1b_seed_done Q ps
  obtain ⟨cw, ⟨sW⟩⟩ := h2Q3K1b_sweep_done Q ps
  obtain ⟨c, hTop⟩ := h2Q3K1b_top_done Q ps cs cw
  exact ⟨c, ⟨h2q3k1bPart Q ps cs cw c sS sW hTop⟩⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- `tabs` from the four stages. -/
theorem frontierH2Q3K_tabs_of_parts : stub_pi% @frontierH2Q3K_tabs.stmt := fun Q ps hη hηM => by
  obtain ⟨S₁⟩ := frontierH2Q3KT_pow_done Q ps hη hηM
  obtain ⟨S₂⟩ := frontierH2Q3KT_rep_done Q ps hη hηM
  obtain ⟨S₃⟩ := frontierH2Q3KT_off_done Q ps hη hηM
  obtain ⟨S₄⟩ := frontierH2Q3KT_ord_done Q ps hη hηM
  exact ⟨S₁.seq (S₂.seq (S₃.seq S₄))⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
theorem h2Q3K_kit (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) : Nonempty (H2Q3KKit Q ps) := by
  obtain ⟨ca, ⟨Xa⟩⟩ := h2Q3K_k1a_octx_of_parts Q ps hpc
  obtain ⟨cb, ⟨Xb⟩⟩ := h2Q3K_k1b_dict_of_parts Q ps
  obtain ⟨cc, ⟨Xc⟩⟩ := h2Q3K_k1c_obs_done Q ps ca cb
  obtain ⟨c2, ⟨X2⟩⟩ := h2Q3K_k2_links_done Q ps
  obtain ⟨c3, ⟨X3⟩⟩ := h2Q3K_k3_szeta_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2Q3K_k4_store_done
  obtain ⟨c5, ⟨X5⟩⟩ := h2Q3K_k5_driver_done Q ps cc c2 c3 c4
  exact ⟨⟨ca,cb,cc,c2,c3,c4,c5,Xa,Xb,Xc,X2,X3,X4,X5⟩⟩
namespace H2Q3KKit
variable {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3KKit Q ps)
end H2Q3KKit
/-- (fill, proved from the parts) The A2 header and the whole bank. -/
theorem frontierH2Q3K_fill (Q : H2MDictReq) (ps : PlanStage) (hη : 0 < Q.η)
    (hηM : Q.η ≤ h2MEtaMax) (hpc : ps.pairC ≤ planPairC) :
    Nonempty (H2QStage (H2Q3KTabs Q ps) (H2Q3KFilled Q ps)) := by
  obtain ⟨K₁, N₀, hcost⟩ := h2Q3K_fillCost_done Q hη hηM
  obtain ⟨s, k, hcap⟩ := h2Q3K_caps_done Q ps
  obtain ⟨K⟩ := h2Q3K_kit Q ps hpc
  refine ⟨h2Q3KStage Q ps K K₁ (max N₀ Q.N) s k ?_ hcap⟩
  intro lim x _ hp hn source plan b hb mem live o hRec hRg
  obtain ⟨-,-,-,-,hWords,-,-⟩ := hRec
  obtain ⟨-,-,-,-,-,-,-,-,-,hPack⟩ := hWords
  have hcard : @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
    letI := o.D.fin
    simpa using Fintype.card_congr o.e
  have := hcost x hp o.D hRg (hPack (h2Regular_mono (le_max_right _ _) hRg)) hcard
  omega
theorem frontierH2Q3D_bank_of_parts : stub_pi% @frontierH2Q3D_bank.stmt := fun Q ps hη hηM hpc => by
  obtain ⟨S₁⟩ := frontierH2Q3K_tabs_of_parts Q ps hη hηM
  obtain ⟨S₂⟩ := frontierH2Q3K_fill Q ps hη hηM hpc
  obtain ⟨S₃⟩ := frontierH2Q3K_pack_done Q ps
  exact ⟨S₁.seq (S₂.seq S₃)⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- (composition) a2' from the four stages. -/
theorem frontierH2Q3_dict_of_parts : stub_pi% @frontierH2Q3_dict.stmt := fun C ps hpc => by
  obtain ⟨Cp,Cs,hCp,hCs,hW⟩ := frontierH2Q3D_words_final ps
  refine ⟨Cp,Cs,hCp,hCs,fun U η F Nh hη hηM hU0 hU1 hF hUq => ?_⟩
  obtain ⟨N₁,hW'⟩ := hW ⟨U,Cp,Cs,η,F,Nh,0⟩ rfl rfl hη hU0 hU1 hUq
  obtain ⟨N₂,hG⟩ := frontierH2Q3D_geom_of_parts C ps ⟨U,Cp,Cs,η,F,Nh,0⟩ hF hUq
  refine ⟨max N₁ N₂,?_⟩
  obtain ⟨S₁⟩ := frontierH2Q3D_reduce_done ps
  obtain ⟨S₂⟩ := hW' (max N₁ N₂) (le_max_left _ _)
  obtain ⟨S₃⟩ := frontierH2Q3D_bank_of_parts ⟨U,Cp,Cs,η,F,Nh,max N₁ N₂⟩ ps hη hηM hpc
  obtain ⟨S₄⟩ := hG (max N₁ N₂) (le_max_right _ _)
  exact ⟨S₁.seq (S₂.seq (S₃.seq S₄))⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
section
variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
end
set_option maxHeartbeats 2000000 in
theorem m11d_loops_done : stub_pi% @m11d_loops.stmt := by
  intro C Q Nb Mn ε ps A P c7a c10 lim d x _ hp o mem live σ r hCl hR hH hd hT hSt
  obtain ⟨hE, hS, hcells, h5, hBW, hOW⟩ := id hH
  have hspw := hS.space_le
  have hNC : o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    exact hRec.2.2.2.2.2.2.2.2.2
  have hF0 : 0 < o.F := by
    obtain ⟨hn, source, plan, b, hb, hRec⟩ := hE
    obtain ⟨-, -, -, hbase, -⟩ := hRec
    obtain ⟨-, hDict, -⟩ := hbase
    exact hDict.1
  have hFC : 10+o.T*o.F ≤ h2Q3MFillCells o.G C o.sel o.smp o.O o.ng := by
    unfold h2Q3MFillCells; omega
  have hTw : (o.T : ℤ) ≤ lim.word := by
    have : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
    exact le_trans (by exact_mod_cast (show o.T ≤ lim.space by omega)) hspw
  -- `NC ≤ space`: the policy table of the globals has `T·NC·F·2` cells below `dg`
  have hNCw : (o.NC : ℤ) ≤ lim.word := by
    obtain ⟨-, -, -, -, -, -, hG, -⟩ := hSt
    obtain ⟨L, nmax, unitTab, nTab, cat, polTab, -, hgIn, -, -, -, -, -, -, -, -, hpolIn⟩ := hG
    have h1 : o.NC ≤ o.T*o.NC*o.F*2 := by
      have : 1 ≤ o.T*o.F*2 := by have := Nat.mul_pos hT hF0; omega
      calc o.NC = o.NC*1 := (mul_one _).symm
        _ ≤ o.NC*(o.T*o.F*2) := Nat.mul_le_mul_left _ this
        _ = o.T*o.NC*o.F*2 := by ring
    have h2 := hpolIn.2.1
    have h3 : h2q3m11DG o ≤ lim.space := by unfold h2q3m11DG; omega
    exact le_trans (by exact_mod_cast (show o.NC ≤ lim.space by omega)) hspw
  have hstep := m11d_step_done C Q Nb Mn ε ps A P c7a c10 lim d o mem live
  let inner : ℕ → ℕ := fun j => if h : j < o.T then
    (∑ code ∈ Finset.range o.NC, (h2q3m11StepT o mem c7a c10 ⟨j, h⟩ code+10))+8 else 0
  have hLT : h2q3m11LoopT o mem c7a c10 = (∑ j ∈ Finset.range o.T, (inner j+12))+20 := by
    unfold h2q3m11LoopT
    rw [← Fin.sum_univ_eq_sum_range (fun j => inner j+12)]
    refine congrArg (· + 20) (Finset.sum_congr rfl fun τ _ => ?_)
    simp only [inner, τ.isLt, dite_true, Fin.eta]
  refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
    (fun j σ' r' => H2q3m11St o mem live (j*o.NC) 0 σ' r') o.T inner
    (m11_st_eq (m11_st_upd hSt 36 (Or.inl rfl) 0) (by simp)) ?_ (fun σ' r' _ h => h) ?_ hTw ?_
  · intro j σ' r' hj hl hI
    have ej : inner j = (∑ code ∈ Finset.range o.NC,
        (h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+10))+8 := by simp only [inner, hj, dite_true]
    rw [ej]
    refine H2QS.IEnds.forSum (lim := lim) (P := P) (d := d)
      (fun code σ'' r'' => σ''.loc 36 = (j : ℤ) ∧
        H2q3m11St o mem live (j*o.NC+code) code σ'' r'') o.NC
      (fun code => h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code)
      ⟨by simp [Function.update_apply, hl],
        m11_st_upd (m11_st_eq hI (by simp)) 37 (Or.inr rfl) 0⟩ ?_ ?_ ?_ hNCw ?_
    · rintro code σ3 r3 hc hl37 ⟨h36, hI3⟩
      refine (hstep ⟨j, hj⟩ code σ3 r3 hCl hR hH hd hc h36 hl37 hI3).mono le_rfl ?_
      rintro σ4 r4 ⟨a36, a37, aSt⟩
      exact ⟨a37, by simp [Function.update_apply, a36],
        m11_st_upd (m11_st_eq aSt (by ring)) 37 (Or.inr rfl) _⟩
    · rintro σ4 r4 h37 ⟨h36, hI4⟩
      exact ⟨h36, m11_st_upd (m11_st_NC hNC (m11_st_eq hI4 (by ring))) 36 (Or.inl rfl) _⟩
    · rintro code σ4 r4 - - ⟨-, hI4⟩
      exact ⟨trivial, hI4.1.2.2.2.2.2.1, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · simp only [Expr.cost]
      have := Finset.sum_le_sum (s := Finset.range o.NC)
        (f := fun code => 1+h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+7)
        (g := fun code => h2q3m11StepT o mem c7a c10 ⟨j, hj⟩ code+10) (fun _ _ => by omega)
      omega
  · rintro j σ4 r4 - - hI4
    exact ⟨trivial, hI4.1.2.2.2.1, H2QS.reads_reg (by simp [oracleNativeRegisterExpr])⟩
  · rw [hLT]
    simp only [Expr.cost]
    have := Finset.sum_le_sum (s := Finset.range o.T) (f := fun j => 1+inner j+7)
      (g := fun j => inner j+12) (fun _ _ => by omega)
    omega
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
section Defs
variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
end Defs
section Leaves
variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (Mn : H2MMenu) (ε : ℝ) (ps : PlanStage)
end Leaves
set_option maxHeartbeats 1000000 in
/-- (M11) **The composition.** -/
theorem h2Q3M_m11_driver_of_parts : stub_pi% @h2Q3M_m11_driver.stmt := by
  intro C Q Nb Mn ε ps c1 c7a c10
  obtain ⟨cT, hT⟩ := m11d_time_done C Q Nb Mn ε ps c1 c7a c10
  refine ⟨cT+100, ⟨⟨fun A => [h2q3m11Body A.glob A.ctx A.run], 1, fun _ => rfl, ![0], ?_⟩⟩⟩
  intro A P base hown hinst hNeed
  have hA : A.driver = base := by simpa using hown 0
  have hP : P[A.driver]? = some (h2q3m11Body A.glob A.ctx A.run) := by
    rw [hA]; simpa using hinst 0 (by simp)
  obtain ⟨hG, hCl, hR⟩ := hNeed
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hcells h5 hBW hOW hvol
  have hE : H2Q3MEnv C Q Nb Mn ε ps lim o mem live := ⟨hn, source, plan, b, hb, hRec⟩
  have hH : H2q3m11Hyp C Q Nb Mn ε ps lim o mem live := ⟨hE, hS, hcells, h5, hBW, hOW⟩
  obtain ⟨kLt, -, -, -⟩ := m11d_keys_done C Q Nb Mn ε ps lim o mem live hE
  set FW := h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC
  set FC := h2Q3MFillCells o.G C o.sel o.smp o.O o.ng
  have hFC3 : 3 ≤ FC := by simp only [FC, h2Q3MFillCells]; omega
  have hsp := hS.space_le
  have hc := hS.const_le
  suffices key : IEnds lim P d (h2q3m11Body A.glob A.ctx A.run)
      ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live ((cT+100)*(FW+1)) fun σ' r' =>
        ∃ rr : ℕ, σ'.loc 0 = (rr : ℤ) ∧ o.fr₀ ≤ rr ∧ rr+3 ≤ o.fr₀+FC ∧
          σ'.mem rr = ((rr+3 : ℕ) : ℤ) ∧ ((rr : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = mem z) ∧
          H2Q3MVals C Q Nb Mn ε ps lim x hp hn source plan b hb σ'.mem r' rr (rr+3) by
    obtain ⟨σ', t, r', hex, ht, rr, h0, h1, h2, h3, h4, h5', h6⟩ := key
    exact ⟨_, hP, σ', t, r', rr, ht, hex, h0, h1, h2, h3, h4, h5', h6⟩
  have hB : 100 ≤ (cT+100)*(FW+1) := by nlinarith
  unfold h2q3m11Body
  refine m11d_head_done C Q Nb Mn ε ps lim P d o mem live b _ _ _ hH (le_trans (by norm_num) hB) ?_
  intro σ1 g0 g1 g2 g8 gm
  refine H2q3s5.IEnds.iteL (H2q3s5.ICR.eq (H2q3s5.IPR.var g8) (H2q3s5.IPR.const (n := 0) (by omega)))
    (fun hT0 => ?_) (fun hT0 => ?_) (by simp [Cond.cost, Expr.cost]; omega)
  · -- `T = 0`: no records, the record at `fr₀`
    have hT0' : o.T = 0 := by exact_mod_cast hT0
    have hng : o.ng = 0 := by
      rcases Nat.eq_zero_or_pos o.ng with h | h
      · exact h
      · exfalso; have := kLt ⟨0, h⟩; rw [hT0', zero_mul] at this; omega
    refine H2q3s5.IEnds.setI (H2q3s5.IPR.var g2) (by simp [Expr.cost] <;> omega)
      fun σ2 a2 o2 m2 => ?_
    refine H2q3s5.IEnds.setI (z := (o.fr₀ : ℤ)) (H2q3s5.IPR.var (by rw [o2 2 (by decide)]; exact g2))
      (by simp [Expr.cost] <;> omega) fun σ3 a3 o3 m3 => ?_
    refine (m11d_rec_done C Q Nb Mn ε ps lim P d x hp hn source plan b hb o mem live σ3 live o.fr₀ o.fr₀
      hRec hS (by rw [o3 0 (by decide)]; exact a2)
      (by rw [o3 1 (by decide), o2 1 (by decide)]; exact g1) a3
      (fun y _ => by rw [m3, m2, gm]) subset_rfl le_rfl (by rw [hng]; omega)
      (by simp only [FC, h2Q3MFillCells] at hcells; omega) hvol
      ⟨fun _ => 0, fun s => absurd s.isLt (by omega)⟩).mono (by simp only [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, h1, h2, h3, h4⟩
    exact ⟨o.fr₀, h0, le_rfl, by omega, h1, h2, h3, h4⟩
  · -- `T > 0`
    have hTp : 0 < o.T := by
      rcases Nat.eq_zero_or_pos o.T with h | h
      · exfalso; apply hT0; simp [h]
      · exact h
    obtain ⟨hlay, -⟩ := m11d_lay_done C Q Nb Mn ε ps lim o mem live hE hTp
    have hTm := hT lim o mem live hE hTp
    set LT := h2q3m11LoadT o c1
    set ST := h2q3m11SumT o
    set PT := h2q3m11LoopT o mem c7a c10
    have hBud : LT+ST+PT+100 ≤ (cT+100)*(FW+1) := by nlinarith
    unfold h2q3m11Main
    refine m11d_load_done C Q Nb Mn ε ps A P c1 lim d o mem live σ1 _ _ _ hG hH hd hTp g1 g2 gm
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    intro σ2 r2 hReg2 hl2 hm2 hglob2
    refine IEnds.seq ST (m11d_sum_done C Q Nb Mn ε ps lim P d o mem live σ2 r2 hH hTp hReg2 hl2
      (fun y hy => hm2 y (Or.inl hy)) hglob2) ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    intro σ3 r3 hSt3
    refine IEnds.seq PT (m11d_loops_done C Q Nb Mn ε ps A P c7a c10 lim d o mem live σ3 r3 hCl hR hH hd
      hTp hSt3) ?_ (by simp only [Cond.cost, Expr.cost]; omega)
    rintro σ4 r4 ⟨hReg4, h19, -, -, hb4, hl4, -, -, vp, hvp⟩
    refine H2q3s5.IEnds.setI (H2q3s5.IPR.var h19) (by simp [Expr.cost] <;> omega)
      fun σ5 a5 o5 m5 => ?_
    have hLo : ∀ s, s ∈ h2q3m11Lo o mem (o.T*o.NC) := fun s => by
      simp only [h2q3m11Lo, Finset.mem_filter, Finset.mem_univ, true_and]; exact kLt s
    have hTot : h2q3m11A0 o+h2q3m11Tot o mem (o.T*o.NC) = h2q3m11W o := by
      have e : h2q3m11Lo o mem (o.T*o.NC) = Finset.univ := Finset.eq_univ_of_forall hLo
      unfold h2q3m11Tot h2q3m11W
      rw [e]
    have hWU : h2q3m11Us o ≤ h2q3m11W o := by
      unfold h2q3m11W h2q3m11A0; omega
    refine (m11d_rec_done C Q Nb Mn ε ps lim P d x hp hn source plan b hb o mem live σ5 r4
      (h2q3m11W o) (h2q3m11Gp o) hRec hS a5 (by rw [o5 1 (by decide)]; exact hReg4.1)
      (by rw [o5 16 (by decide)]; exact hReg4.2.2.2.2.2.2.2.2.2.2.1)
      (fun y hy => by rw [m5]; exact hb4 y hy) hl4
      (by unfold h2q3m11Gp h2q3m11DG; omega) (by unfold h2q3m11Us at hWU; omega)
      (by omega) hvol ⟨vp, fun s => ?_⟩).mono
      (by simp only [Cond.cost, Expr.cost]; omega) ?_
    · obtain ⟨d1, d2, ⟨d3, d4, d5⟩, d6⟩ := hvp s (hLo s)
      rw [hTot] at d4
      exact ⟨by rw [m5]; exact d1, d2, ⟨Nat.zero_le _, d4, d5⟩, fun k cc => by rw [m5]; exact d6 k cc⟩
    · rintro σ' r' ⟨h0, h1, h2, h3, h4⟩
      exact ⟨h2q3m11W o, h0, by unfold h2q3m11W h2q3m11A0 h2q3m11Us h2q3m11Gp h2q3m11DG; omega,
        by omega, h1, h2, h3, h4⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ} {σ : State} {r : Set ℤ}
set_option maxHeartbeats 4000000 in
theorem mrc_blocks_stage (A : H2Q3MAddr) {c6 c8 : ℕ} (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body)
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (S : MrcS2 o τ cl mem live s₀ s₁ us grp' a w σ r) (h01 : s₀ < s₁) (hIN : 0 < mrcIN o τ cl) :
    IEnds lim P d (h2q3mrBlocks A) σ r ((mrcAll I S h01 hIN).T c6 c8)
      fun σ' r' => MRQInv (mrcAll I S h01 hIN) σ r s₁ σ' r' :=
  mrq_blocks A hAgg hKron hC I.hS I.hd (mrcAll I S h01 hIN) (mrc_regs0 I S h01 hIN) (mrc_g1 S)
    (by rw [mrc_g5 S]; show _ = ((mrcVp o s₀ a s₀ : ℕ) : ℤ); unfold mrcVp; rw [mrc_tot_self]; rfl)
    (fun y _ _ => rfl) (fun z hz => hz)
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
set_option maxHeartbeats 8000000 in
/-- `ite (0 < IN) (setup ;; blocks ;; set 38 0) (set 38 1)`, after DIMS. -/
theorem mrc_tail (A : H2Q3MAddr) {c2 c3 c4 c5 c6 c8 : ℕ}
    (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P) (hBi : H2Q3MBidxSpec c3 A P)
    (hKT : H2Q3MKeyTabSpec c4 A P) (hUM : H2Q3MUmapSpec c5 A P) (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hC : P[A.run+1]? = some h2q3m9Body)
    (hZ : P[A.run+4]? = some h2q3m3Zero)
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w)
    (h01 : s₀ < s₁) (hcols : 0 < o.D.cols) {σ : State} {r : Set ℤ}
    (S : MrcS1 o τ cl mem live s₀ s₁ us grp' a w σ r) {T : ℕ}
    (hT : 10 ≤ T ∧ (0 < mrcIN o τ cl → mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8+10 ≤ T)) :
    IEnds lim P d (.ite (.lt (k 0) (v 31)) (h2q3mrSetup A ;; h2q3mrBlocks A ;; .set 38 (k 0)) (.set 38 (k 1)))
      σ r T (fun σ' r' => H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w σ' r') := by
  have hS := I.hS
  have hc1 := hS.const_le
  refine mrc_ite_kv hS (by omega) (fun hpos => ?_) (fun hneg => ?_)
  · have hIN : 0 < mrcIN o τ cl := by
      have := S.g31
      unfold mrcIN
      have h' : (0 : ℤ) < ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ) := by rw [← S.g31]; exact hpos
      exact_mod_cast h'
    have hT := hT.2 hIN
    refine IEnds.seq (mrcSetupT o τ cl c2 c3 c4 c5) (mrc_setup_stage A hB hBi hKT hUM hZ I S) ?_ (by omega)
    intro σ2 r2 S2
    refine IEnds.seq ((mrcAll I S2 h01 hIN).T c6 c8)
      (mrc_blocks_stage A hAgg hKron hC I S2 h01 hIN) ?_ (by have := mrc_blkT_eq I S2 h01 hIN c6 c8; omega)
    intro σ3 r3 inv
    refine IEnds.mono (mrc_set38 hS (T := 3) le_rfl (c := 0) (by omega) ?_) (by have := mrc_blkT_eq I S2 h01 hIN c6 c8; omega) (fun _ _ h => h)
    exact mrc_post0 I S2 h01 hIN inv
  · have h0 : ∏ f, h2Q3MDin (o.G.fam τ) cl f = 0 := by
      have h' := S.g31
      have : ((∏ f, h2Q3MDin (o.G.fam τ) cl f : ℕ) : ℤ) ≤ 0 := by rw [← h']; omega
      exact_mod_cast le_antisymm this (Int.natCast_nonneg _)
    refine IEnds.mono (mrc_set38 hS (T := 3) le_rfl (c := 1) le_rfl ?_) (by omega) (fun _ _ h => h)
    exact mrc_post1 I S h01 hcols h0
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ} {C : MixCert} {Q : H2MDictReq} {Nb : ℕ}
  {Mn : H2MMenu} {ε : ℝ} {ps : PlanStage}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {o : H2Q3MObj C x hp} {mem : ℕ → ℤ} {live : Set ℤ} {τ : Fin o.T}
  {cl : (o.G.fam τ).Cls} {s₀ s₁ us top grp' a w : ℕ}
set_option maxHeartbeats 8000000 in
theorem mrc_pre_stage (A : H2Q3MAddr) {c2 c3 c4 c5 c6 c8 : ℕ}
    (hB : H2Q3MBasesSpec C Q Nb Mn ε ps c2 A P) (hBi : H2Q3MBidxSpec c3 A P)
    (hKT : H2Q3MKeyTabSpec c4 A P) (hUM : H2Q3MUmapSpec c5 A P) (hAgg : H2Q3MAggSpec c6 A P)
    (hKron : MRQKronSpec c8 A P) (hL : Installed P A.run (h2q3mrLib A))
    (I : MrcIn Q Nb Mn ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w) {T : ℕ}
    (hT0 : 220 ≤ T)
    (hT1 : s₀ < s₁ → 0 < o.D.cols →
      200+8+400+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+10 ≤ T)
    (hT2 : s₀ < s₁ → 0 < o.D.cols → 0 < mrcIN o τ cl →
      200+8+400+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)+
        (mrcSetupT o τ cl c2 c3 c4 c5+mrcBlkT o τ cl s₀ s₁ c6 c8+10) ≤ T) :
    IEnds lim P d (h2q3mrPre A) ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ live T
      (H2Q3MRPrePost o τ cl mem live s₀ s₁ us grp' a w) := by
  have hS := I.hS
  have hr := I.hr0
  have hC1 : P[A.run+1]? = some h2q3m9Body := by
    have := hL 1 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hRho : P[A.run+2]? = some h2q3m3Rho := by
    have := hL 2 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hNt : P[A.run+3]? = some (h2q3m3Ntab (A.run+4)) := by
    have := hL 3 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hZ : P[A.run+4]? = some h2q3m3Zero := by
    have := hL 4 (by simp [h2q3mrLib]); simpa [h2q3mrLib] using this
  have hfr : o.fr₀ ≤ lim.space := by omega
  have hσ0 : ∀ i, (⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩ : State).loc i =
      (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0 := fun i => rfl
  refine IEnds.seq 200 (mrp_hdr_env C Q Nb Mn ε ps o mem live I.hE hS hfr (σ := ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩)
    rfl rfl) ?_ (by omega)
  rintro σ1 r1 ⟨hm1, hr1, hk1, h7, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  subst r1
  have h0 : ∀ i < 7, σ1.loc i = (h2q3mrFrame o s₀ s₁ us grp' a w).getD i 0 := fun i hi => by
    rw [hk1 i (Or.inl hi), hσ0]
  have g1 : σ1.loc 1 = s₀ := by rw [h0 1 (by norm_num)]; rfl
  have g2 : σ1.loc 2 = s₁ := by rw [h0 2 (by norm_num)]; rfl
  have g3 : σ1.loc 3 = us := by rw [h0 3 (by norm_num)]; rfl
  have g6 : σ1.loc 6 = w := by rw [h0 6 (by norm_num)]; rfl
  refine mrc_ite_vv (by omega) (fun hlt => ?_) (fun hnlt => ?_)
  · have hlt' : s₀ < s₁ := by rw [g1, g2] at hlt; exact_mod_cast hlt
    refine mrc_ite_kv hS (by omega) (fun hcp => ?_) (fun hcn => ?_)
    · have hcols : 0 < o.D.cols := by rw [h12] at hcp; exact_mod_cast hcp
      have hT1' := hT1 hlt' hcols
      refine IEnds.seqA 400 (mrp_cls_env C Q Nb Mn ε ps o mem live τ cl s₀ s₁ us top w I.hE hS hfr I.hC I.hU hlt'
        (by have := I.hta; have := I.haw; omega) (by have := I.hws; omega) hm1 g1 g3 g6 h11 h15 h16 h17 h19 h20) ?_ (by omega)
      rintro σ2 r2 ⟨hm2, hr2, hk2, -, e22, -, e24, e25, e26, e27, e28, e29, e30⟩
      subst r2
      have R := mrc_regs_of I (σ0 := ⟨frame (h2q3mrFrame o s₀ s₁ us grp' a w), mem⟩) (fun i _ => rfl) hk1 h11 h12 h13 h14 h16 h17 hk2 e22 e24 e25 e26 e27 e28 e29 e30
      refine IEnds.seq (60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)
        (mrc_dims_stage A I hRho hNt hZ hm2 R) ?_ (by omega)
      intro σ3 r3 S1
      refine mrc_tail A hB hBi hKT hUM hAgg hKron hC1 hZ I hlt' hcols S1 ⟨by omega, fun hIN => ?_⟩
      have := hT2 hlt' hcols hIN
      omega
    · have hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols) := fun h => hcn (by rw [h12]; exact_mod_cast h.2)
      have hp := mrc_post_empty I hm1 h0 h12 h17 hc
      refine mrc_set38 (c := 0) hS (by omega) (by omega) ?_
      rw [Nat.cast_zero]; exact hp
  · have hc : ¬ (s₀ < s₁ ∧ 0 < o.D.cols) := fun h => hnlt (by rw [g1, g2]; exact_mod_cast h.1)
    have hp := mrc_post_empty I hm1 h0 h12 h17 hc
    refine mrc_set38 (c := 0) hS (by omega) (by omega) ?_
    rw [Nat.cast_zero]; exact hp
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
set_option maxHeartbeats 8000000 in
theorem h2Q3MR_pre_done : stub_pi% @h2Q3MR_pre.stmt := by
  intro C Q Nb M ε ps c2 c3 c4 c5 c6 c8
  obtain ⟨K, hK⟩ := mrc_time c2 c3 c4 c5 c6 c8
  refine ⟨K+2500, ?_⟩
  intro A P hL hB hBi hKT hUM hAgg hKron lim d x _ hp o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hC hU
    hgf hgt hta haw hws h5w hBW hUW hfix
  have I : MrcIn Q Nb M ε ps lim d o mem live τ cl s₀ s₁ us top grp' a w :=
    ⟨hE, hS, hd, hC, hU, hgf, hgt, hta, haw, hws, h5w, hBW, hUW, hfix⟩
  have hB1 : 1 ≤ h2q3mrBudget o τ cl s₀ s₁ := by unfold h2q3mrBudget; omega
  have hB2 : ∑ f, h2Q3SUW ((o.G.fam τ).U f) ≤ h2q3mrBudget o τ cl s₀ s₁ := by
    unfold h2q3mrBudget; omega
  by_cases hA : s₀ < s₁ ∧ 0 < o.D.cols ∧ 0 < mrcIN o τ cl
  · obtain ⟨h01, hcols, hIN⟩ := hA
    refine IEnds.mono (mrc_pre_stage A hB hBi hKT hUM hAgg hKron hL I (T := mrcTotT o τ cl s₀ s₁ c2 c3 c4 c5 c6 c8)
      ?_ ?_ ?_) ?_ (fun _ _ h => h)
    · unfold mrcTotT; omega
    · intro _ _; unfold mrcTotT; omega
    · intro _ _ _; unfold mrcTotT; omega
    · have := hK I h01 hcols hIN
      nlinarith
  · have hscr := mrc_scr_le (o.G.fam τ)
    refine IEnds.mono (mrc_pre_stage A hB hBi hKT hUM hAgg hKron hL I
      (T := 700+(60*(∑ f, h2Q3MScr ((o.G.fam τ).U f).n (o.G.fam τ).L)+100)) ?_ ?_ ?_) ?_ (fun _ _ h => h)
    · omega
    · intro _ _; omega
    · intro h1 h2 h3; exact absurd ⟨h1, h2, h3⟩ hA
    · nlinarith
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
section Stubs
variable (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
end Stubs
section Comp
variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3MObj C x hp)
end Comp
set_option maxHeartbeats 1000000 in
/-- (M10) **The composition.** -/
theorem h2Q3M_m10_run_of_parts : stub_pi% @h2Q3M_m10_run.stmt := by
  intro C Q Nb M ε ps c2 c3 c4 c5 c6 c8 c9
  obtain ⟨cP, hP⟩ := h2Q3MR_pre_done C Q Nb M ε ps c2 c3 c4 c5 c6 c8
  obtain ⟨cR, hR⟩ := h2Q3MR_recs_done C Q Nb M ε ps
  refine ⟨cP+cR+10, ⟨⟨h2q3mrLib, 5, (fun _ => rfl), ![0], ?_⟩⟩⟩
  intro A P base hown hinst hNeed
  have hA : A.run = base := by simpa using hown 0
  subst hA
  obtain ⟨h2, h3, h4, h5, h6, h8, -⟩ := hNeed
  intro lim d x _ hp o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hv h01 h1n hdesc hU hgf hgt hta
    haw hws h5w hUW hBW
  have hMain : P[A.run]? = some (h2q3mrMain A) := by
    simpa [h2q3mrLib] using hinst 0 (by simp [h2q3mrLib])
  have hCls : H2Q3MRCls o τ cl mem s₀ s₁ := ⟨hv, h01, h1n, hdesc⟩
  have hfix := h2Q3MR_gap_owner C Q Nb M ε ps lim o mem live hE
  set B := h2q3mrBudget o τ cl s₀ s₁ with hBdef
  set Ws := h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) cl o.D.count
  have hRle : ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1 ≤ B := by
    have := h2q3mr_recs_le o s₀ s₁
    simp only [hBdef, h2q3mrBudget]; omega
  set R := ∑ s ∈ h2q3mrIn o s₀ s₁, (o.O.keys (o.gs s)*o.D.cols+1)+1 with hRdef
  have hB1 : 1 ≤ B := by simp only [hBdef, h2q3mrBudget]; omega
  have t2 : cR*R ≤ cR*B := Nat.mul_le_mul_left cR hRle
  have e1 : (cP+cR+10)*B = cP*B+cR*B+10*B := by ring
  change IMeets lim P A.run d _ mem live ((cP+cR+10)*B) _
  refine IMeets.of_body hMain ?_
  unfold h2q3mrMain
  refine IEnds.seq (cP*B)
    (hP A P hinst h2 h3 h4 h5 h6 h8 lim d o mem live τ cl s₀ s₁ us top grp' a w hE hS hd hCls hU
      hgf hgt hta haw hws h5w hBW hUW hfix) ?_ (by omega)
  rintro σ1 r1 ⟨hfr, hfl, hcols, hgrp, hsame1, hlive1, hval0, hval1⟩
  have hfl' : ∃ fl : ℕ, σ1.loc 38 = (fl : ℤ) ∧ (fl = 0 ∨ fl = 1) := by
    rcases hfl with h | h
    · exact ⟨0, by simpa using h, Or.inl rfl⟩
    · exact ⟨1, by simpa using h, Or.inr rfl⟩
  obtain ⟨fl, hfl38, hfl01⟩ := hfl'
  have haw' : a+h2q3mrTot o s₀ s₁ ≤ w := haw
  have hWs0 : a+h2q3mrTot o s₀ s₁ ≤ w+Ws := by omega
  have hbelow : ∀ y < o.fr₀, σ1.mem y = mem y := fun y hy => hsame1 y (Or.inl (by omega))
  have hE1 := h2Q3MR_env_frame_done C Q Nb M ε ps lim o mem σ1.mem live r1 hE hbelow hlive1
  refine IEnds.seq (cR*R)
    (hR lim P d o σ1.mem r1 σ1 s₀ s₁ us grp' a w fl hE1 hS h01 h1n hgf (by omega) (by omega)
      hfl01 rfl hfr hfl38 hcols hgrp) ?_ (by omega)
  rintro σ2 r2 ⟨h72, hsame2, hlive2, hrecs⟩
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; omega) ?_
  refine ⟨h2q3mrVP o s₀ a, ?_, ?_, hlive1.trans hlive2, ?_⟩
  · simp only [Function.update_self, Expr.val]; rw [h72]; rfl
  · intro y ⟨hy1, hy2⟩
    simp only
    have e1 : σ1.mem y = mem y := hsame1 y (by rcases hy1 with h | h <;> [exact Or.inl h; exact Or.inr h])
    rw [hsame2 y ⟨?_, fun s hs => ?_⟩, e1]
    · rcases hy1 with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by omega))
    · simp only [h2q3mrIn, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact hy2 s hs.1 hs.2
  · intro s hs0 hs1
    have hs : s ∈ h2q3mrIn o s₀ s₁ := by simp [h2q3mrIn, hs0, hs1]
    obtain ⟨hseg, hdense, hz⟩ := hrecs s hs
    have hend := h2q3mr_vp_end o s₀ s₁ a s hs
    -- the value cells are live and hold the owner values
    have hcell : ∀ tt < o.O.keys (o.gs s), ∀ cc < o.D.cols,
        ((h2q3mrVP o s₀ a s+tt*o.D.cols+cc : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) = if fl = 0 then σ1.mem
          (h2q3mrVP o s₀ a s+tt*o.D.cols+cc) else 0 := by
      intro tt htt cc hcc
      have hlt : tt*o.D.cols+cc < o.O.keys (o.gs s)*o.D.cols := by
        have : (tt+1)*o.D.cols ≤ o.O.keys (o.gs s)*o.D.cols := Nat.mul_le_mul_right _ htt
        nlinarith
      rcases hfl01 with rfl | rfl
      · have hv0 := hval0 (by simpa using hfl38) s hs tt htt cc hcc
        refine ⟨hlive2 hv0.2, ?_⟩
        simp only [ite_true]
        refine hsame2 _ ⟨Or.inl rfl, fun s' hs' => ?_⟩
        have : grp'+4*s'.val+4 ≤ a := by
          have : s'.val < o.ng := s'.isLt
          omega
        unfold h2q3mrVP at *; right; omega
      · have := hz rfl (tt*o.D.cols+cc) hlt
        rw [← add_assoc] at this
        exact ⟨this.2, by simpa using this.1⟩
    refine ⟨hseg, hdense, by unfold h2q3mrVP; omega, ⟨Nat.zero_le _, hend, ?_⟩, ?_, ?_⟩
    · intro i hi0 hi
      have hi' : i.toNat < o.O.keys (o.gs s)*o.D.cols := by omega
      have hpos : 0 < o.D.cols := by
        rcases Nat.eq_zero_or_pos o.D.cols with h | h
        · rw [h, Nat.mul_zero] at hi'; omega
        · exact h
      have hdm := Nat.div_add_mod i.toNat o.D.cols
      have hq : i.toNat / o.D.cols < o.O.keys (o.gs s) := by
        rw [Nat.div_lt_iff_lt_mul hpos]; exact hi'
      have := (hcell (i.toNat / o.D.cols) hq (i.toNat % o.D.cols) (Nat.mod_lt _ hpos)).1
      have e' : i.toNat / o.D.cols*o.D.cols+i.toNat % o.D.cols = i.toNat := by
        rw [Nat.mul_comm]; exact hdm
      have e : ((h2q3mrVP o s₀ a s+i.toNat / o.D.cols*o.D.cols+i.toNat % o.D.cols : ℕ) : ℤ) =
          (h2q3mrVP o s₀ a s : ℤ)+i := by
        rw [add_assoc, e', Nat.cast_add, Int.toNat_of_nonneg hi0]
      rwa [e] at this
    · intro s' hss' hs'1
      exact h2q3mr_vp_lt o s₀ a s s' hs0 hss'
    · intro k cc
      have hk := (o.slot (o.gs s) k).isLt
      have hc := hcell _ hk cc.val cc.isLt
      have hb2 : ∀ y < o.fr₀, σ2.mem y = mem y := fun y hy => by
        rw [hsame2 y ⟨?_, fun s' _ => Or.inl (by omega)⟩, hbelow y hy]
        rcases hfl01 with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (by omega))
      rw [hc.2]
      rcases hfl01 with rfl | rfl
      · simp only [ite_true]
        rw [(hval0 (by simpa using hfl38) s hs _ hk cc.val cc.isLt).1]
        exact h2Q3MR_value_done C Q Nb M ε ps lim o mem σ2.mem live τ cl s₀ s₁ hE hCls hfix hb2 s hs k cc
      · simp only [one_ne_zero, ite_false]
        have h0 := (hval1 (by simpa using hfl38)).2.2
        exact (h2Q3MR_value_zero_done C Q Nb M ε ps lim o mem live τ cl s₀ s₁ hE hCls h0 s hs k _).symm
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2Q3M_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    Nonempty (H2Q3MKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨c1, ⟨X1⟩⟩ := h2Q3M_m1_glob_done C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2Q3M_m2_bases_done C Q Nb M ε ps
  obtain ⟨c3, ⟨X3⟩⟩ := h2Q3M_m3_bidx_done
  obtain ⟨c4, ⟨X4⟩⟩ := h2Q3M_m4_keyTab_done
  obtain ⟨c5, ⟨X5⟩⟩ := h2Q3M_m5_umap_done
  obtain ⟨c6, ⟨X6⟩⟩ := h2Q3M_m6_agg_done
  obtain ⟨c7, ⟨X7⟩⟩ := h2Q3M_m7_kpass_done
  obtain ⟨c8, ⟨X8⟩⟩ := h2Q3M_m8_kron_done c7
  obtain ⟨c9, ⟨X9⟩⟩ := h2Q3M_m9_copy_done
  obtain ⟨c10, ⟨X10⟩⟩ := h2Q3M_m10_run_of_parts C Q Nb M ε ps c2 c3 c4 c5 c6 c8 c9
  obtain ⟨c11, ⟨X11⟩⟩ := h2Q3M_m11_driver_of_parts C Q Nb M ε ps c1 c7a c10
  exact ⟨⟨c3b,c7a,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,X3b.toM,X7a.toM,X1,X2,X3,X4,X5,X6,X7,X8,X9,
    X10,X11⟩⟩
namespace H2Q3MKit
variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3MKit C Q Nb M ε ps)
end H2Q3MKit
/-- (fill, proved from the parts) The group records and the compressed operands. -/
theorem frontierH2Q3M_fill (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) :
    ∃ K₀ : ℕ, ∀ KM N₀ : ℕ, H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀ →
      Q.U = M.U → Q.η = ε/4 →
      ∃ S : H2QStage (H2Q3ORoutes C Q Nb M ε ps) (H2Q3MVals C Q Nb M ε ps), S.K ≤ K₀*(KM+1) := by
  obtain ⟨K₁, N₁, hcost⟩ := h2Q3M_cost_done C Q Nb M ε ps hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2Q3M_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2Q3M_kit C Q Nb M ε ps
  refine ⟨K.c11*(K₁+1), fun KM N₀ hMC hU hη => ⟨h2Q3MStage C Q Nb M ε ps K (K₁*(KM+1))
    (max N₁ (max Q.N (max Nb (max M.N N₀)))) s k
    (fun lim x _ hp hn source plan b hb mem live o hR hRg =>
      hcost KM N₀ hMC hU hη lim x hp hn source plan b hb mem live o hR hRg) hcap, ?_⟩⟩
  show K.c11*(K₁*(KM+1)+1) ≤ K.c11*(K₁+1)*(KM+1)
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  nlinarith
theorem frontierH2Q3O_marg_of_parts : stub_pi% @frontierH2Q3O_marg.stmt :=
  fun C Q Nb M ε ps hε hε1 hFε => by
  obtain ⟨K₀, hF⟩ := frontierH2Q3M_fill C Q Nb M ε ps hε hε1 hFε
  obtain ⟨Sp⟩ := frontierH2Q3M_pack_done C Q Nb M ε ps
  refine ⟨K₀+Sp.K+20, fun KM N₀ hMC hU hη => ?_⟩
  obtain ⟨S, hS⟩ := hF KM N₀ hMC hU hη
  refine ⟨S.seq Sp, ?_⟩
  show S.K+Sp.K+20 ≤ (K₀+Sp.K+20)*(KM+1)
  nlinarith
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
theorem h2Q3O_owned_proof {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage}
    (hCost : H2MOwnerCost C Q.Cp Q.Cs M Q.F Q.Nh ε) (hU : Q.U = M.U) (hη : Q.η = ε/4)
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3OMarg C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr) :
    H2MOwned' (M.withN (max Q.N (max Nb M.N))) ps lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨rd, frd, ng, grp, rOff, aOff, D, hc, F, T, G, sel, entC, smp, hreq, hseg, hspan, hfrd,
    hr6, hDict, hPol, hSmp, hTabs⟩ := h
  obtain ⟨gs, slot, valPtr, rl, sk, rPtr, aPtr, hT⟩ := hTabs
  refine ⟨rd, frd, ng, grp, rOff, aOff, D, hc, F, T, G, h2Q3Owner C G sel smp hreq entC, gs, slot,
    valPtr, rl, sk, rPtr, aPtr, hseg, hspan, hfrd, hr6, hDict.2.1, ?_, ?_, hT⟩
  · obtain ⟨hcorr, htag⟩ := ownerSys_correct C G sel smp hSmp.1 hreq
    exact toOwner_facts hc _ _ _ hcorr htag
  · intro hreg
    have mono : ∀ N, N ≤ max Q.N (max Nb M.N) → h2Regular N (foldedScratchOracleTask.pars x) :=
      fun N hN => ⟨le_trans hN hreg.1, hreg.2⟩
    have hQ := mono Q.N (le_max_left _ _)
    have hNb := mono Nb (le_trans (le_max_left _ _) (le_max_right _ _))
    have hM := mono M.N (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨hF0, -, -, -, hReg⟩ := hDict
    obtain ⟨hFQ, hSz, hNh, hUM, hPack⟩ := hReg hQ
    subst hFQ
    rw [hU, hη] at hPack
    obtain ⟨hpol, hdom⟩ : (∀ τ c, (G.fam τ).ValidCls D.anchor c →
          PolicyGood C (G.fam τ) (sel τ c) c ε) ∧
        (∀ τ c, (G.fam τ).ValidCls D.anchor c → ∃ h : entC τ c < M.entries.length,
          Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c)) :=
      ⟨fun τ c hv => (hPol hNb τ c hv).1, fun τ c hv => (hPol hNb τ c hv).2⟩
    exact hCost D hc G hSz hNh hUM hPack sel hpol smp (hSmp.2.2 hNb) entC hdom hreq hM
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2q3os_kit (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) :
    Nonempty (H2Q3OSKit C Q ps) := by
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3os_x1_ssub_done
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3os_x2_sgreedy_done
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3os_x3_schild_done c1 c2
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3os_x4_scat_done c3
  obtain ⟨c5, ⟨X5⟩⟩ := h2q3os_x5_sreq_done C Q ps
  obtain ⟨c6, ⟨X6⟩⟩ := h2q3os_x6_driver_done C Q ps c4 c5
  exact ⟨⟨c1,c2,c3,c4,c5,c6,X1,X2,X3,X4,X5,X6⟩⟩
namespace H2Q3OSKit
variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} (K : H2Q3OSKit C Q ps)
end H2Q3OSKit
/-- (shells, proved from the parts) -/
theorem frontierH2Q3O_shells_of_parts : stub_pi% @frontierH2Q3O_shells.stmt :=
  fun C Q ps ε hε hε1 hFε => by
  obtain ⟨K₁, N, hcost⟩ := h2q3os_cost_done C Q ps ε hε hε1 hFε
  obtain ⟨s, k, hcap⟩ := h2q3os_caps_done C Q ps
  obtain ⟨K⟩ := h2q3os_kit C Q ps
  exact ⟨h2q3osStage C Q ps K K₁ N s k hcost hcap⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2q3ninc_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NIKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨cg, ⟨Xg⟩⟩ := h2q3nlib_oglob_done C Q Nb M ε ps
  obtain ⟨cd, ⟨Xc⟩⟩ := h2q3nlib_cdig_done C
  obtain ⟨cq, ⟨Xq⟩⟩ := h2q3nlib_qunit_done C Q Nb M ε ps
  obtain ⟨cp, ⟨Xp⟩⟩ := h2q3nlib_prod_done
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3ninc_i1_iroute_done
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3ninc_i2_ireq_done C Q Nb M ε ps c7a cd cq cp c1
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3ninc_i3_driver_done C Q Nb M ε ps cg c2
  exact ⟨⟨c3b,c7a,cg,cd,cq,cp,c1,c2,c3,X3b.toNI,X7a.toNI,Xg.toNI (fun A => A.oglob),
    Xc.toNI (fun A => A.cdig),Xq.toNI (fun A => A.qunit),Xp.toNI (fun A => A.prod),X1,X2,X3⟩⟩
namespace H2Q3NIKit
variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NIKit C Q Nb M ε ps)
end H2Q3NIKit
/-- (incid, proved from the parts) -/
theorem frontierH2Q3N_incid_done : stub_pi% @frontierH2Q3N_incid.stmt :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3ninc_cost_done C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3ninc_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3ninc_kit C Q Nb M ε ps
  exact ⟨h2q3nincStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2q3nkey_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NKKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨cg, ⟨Xg⟩⟩ := h2q3nlib_oglob_done C Q Nb M ε ps
  obtain ⟨cd, ⟨Xc⟩⟩ := h2q3nlib_cdig_done C
  obtain ⟨cp, ⟨Xp⟩⟩ := h2q3nlib_prod_done
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3nkey_k1_kunit_done
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3nkey_k2_krec_done C Q Nb M ε ps c7a cd cp c1
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3nkey_k3_driver_done C Q Nb M ε ps cg c2
  exact ⟨⟨c3b,c7a,cg,cd,cp,c1,c2,c3,X3b.toNK,X7a.toNK,Xg.toNK (fun A => A.oglob),
    Xc.toNK (fun A => A.cdig),Xp.toNK (fun A => A.prod),X1,X2,X3⟩⟩
namespace H2Q3NKKit
variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NKKit C Q Nb M ε ps)
end H2Q3NKKit
/-- (keys, proved from the parts) -/
theorem frontierH2Q3N_keys_done : stub_pi% @frontierH2Q3N_keys.stmt :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3nkey_cost_done C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3nkey_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3nkey_kit C Q Nb M ε ps
  exact ⟨h2q3nkeyStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
section Dsc
variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
  (hreq : ∀ z, D.request z < D.tags)
end Dsc
theorem h2Q3N_routesAt_done : stub_pi% @h2Q3N_routesAt.stmt := by
  intro C Q Nb M ε ps lim x _ hp hn source plan b hb mem live r o ho ng gdT rOff grp aOff gd rl rPtr
    hlen hmono hrOff hrl hall hcnt hrec hsel
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live o ho
  refine ⟨hreq, ?_⟩
  have hR : ∀ z e, (∃ s ∈ rl z, gd s = e) ↔ h2Q3NRte o z e := fun z e => (hrl z).2.2.2.2 e
  choose τs cs hvs ps' ωs hωs ts keyss dPs kPs kls hgd hseg hdseg hdin hlen' hnd hflat hkin hkl hrt using
    h2q3nmr_sdata o hreq gd rl hR hall hrec
  set S := ownerSys C o.G o.sel o.smp hreq with hS
  let m : Fin ng → S.G := fun s => h2q3nmrMk C o.G o.sel o.smp hreq (τs s) (cs s) (hvs s)
    (h2q3nmrU C o.G o.sel o.smp (τs s) (cs s) (ps' s) (ωs s) (hωs s)) (ts s)
  have hmd : ∀ s, h2q3nmrDesc C o.G o.sel o.smp hreq (m s) = gd s := by
    intro s
    rw [hgd s]
    exact h2q3nmr_desc_mk C o.G o.sel o.smp hreq _ _ _ _ _
  have hminj : Function.Injective m := fun s s' h => by
    have : gd s = gd s' := by rw [← hmd s, ← hmd s', h]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact absurd this (ne_of_lt (hmono s s' hl))
    · exact absurd this.symm (ne_of_lt (hmono s' s hl))
  have hfwd : ∀ z s, s ∈ rl z → m s ∈ S.route z := by
    intro z s hz
    obtain ⟨h1, h2, h3⟩ := hrt s z hz
    refine (h2q3nmr_route_mk C o.G o.sel o.smp hreq z _ _ _ _ _).2 ⟨h1, h2.symm, fun f => ?_⟩
    exact ⟨ps' s f, ωs s f, hωs s f, rfl, (h3 f).1, (h3 f).2⟩
  have hbwd : ∀ z g, g ∈ S.route z → ∃ s ∈ rl z, m s = g := by
    intro z g hg
    obtain ⟨τ, c, hv, u, t, rfl⟩ := h2q3nmr_route_dec C o.G o.sel o.smp hreq z g hg
    obtain ⟨hP, ht, hu⟩ := (h2q3nmr_route_mk C o.G o.sel o.smp hreq z τ c hv u t).1 hg
    choose p ω hω hup hpre hrte using hu
    have hu' : u = h2q3nmrU C o.G o.sel o.smp τ c p ω hω := funext hup
    subst hu'
    have hrz : h2Q3NRte o z (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
        (fun f => (h2Q3WordCode (ω f) : ℤ))) := by
      subst hP
      refine ⟨c, hv, p, ω, ?_, fun f => ⟨hpre f, List.mem_toFinset.1 (hω f), hrte f⟩⟩
      rw [ht]
    obtain ⟨s, hs, hgs⟩ := (hR z _).2 hrz
    refine ⟨s, hs, ?_⟩
    refine h2q3nmr_mk_inj C o.G o.sel o.smp hreq _ _ _ _ _ _ _ _ _ _ (fun f => by simp [h2q3nmrU])
      (fun f => by simp [h2q3nmrU]) ?_
    exact (hgd s).symm.trans hgs
  set O := h2Q3Owner C o.G o.sel o.smp hreq o.entC with hO
  have hgsinj : Function.Injective (fun s => Fintype.equivFin S.G (m s)) := fun s s' h =>
    hminj ((Fintype.equivFin S.G).injective h)
  have hdseg' : ∀ s, Seg mem (dPs s) ([((τs s).val : ℤ), (h2Q3ClsCode _ (cs s) : ℤ)] ++
      (List.finRange o.F).flatMap fun f => [(((ps' s) f).val : ℤ), (h2Q3WordCode ((ωs s) f) : ℤ)]) := by
    intro s
    have := hdseg s
    rw [hgd s] at this
    exact this
  have hok := fun s => h2q3nmr_descOK C o.G o.sel o.smp hreq o.entC (τs s) (cs s) (hvs s) (ps' s)
    (ωs s) (hωs s) (ts s) mem (dPs s) (kPs s) (kls s) (hdseg' s) (hnd s) (hflat s) (hkl s)
  choose eS hkeysS hdokS hidxS using hok
  obtain ⟨slot, hslot⟩ := h2q3nmr_ext (fun s => Fintype.equivFin S.G (m s)) hgsinj
    (fun g => O.K g ≃ Fin (O.keys g)) (fun g => ⟨@Fintype.equivFin _ (O.finK g)⟩) eS
  obtain ⟨hsA, hsB⟩ := hsel
  choose aPtr haP using hsB
  choose kp sl hkp using fun z t => (haP z).2.2 t
  have hnodup : ∀ z, (rl z).Nodup := fun z => (hrl z).2.2.2.1.imp (fun h => ne_of_lt h)
  let sk : Fin (h2QReqs x hp) → Fin ng → List ℕ := fun z s =>
    if h : ∃ t, (rl z).get t = s then sl z h.choose else []
  have hsk : ∀ z t, sk z ((rl z).get t) = sl z t := by
    intro z t
    have h : ∃ t', (rl z).get t' = (rl z).get t := ⟨t, rfl⟩
    simp only [sk, dif_pos h]
    have : h.choose = t := (List.Nodup.get_inj_iff (hnodup z)).1 h.choose_spec
    rw [this]
  have hcorr := (ownerSys_correct C o.G o.sel o.smp hsmp hreq).1
  refine ⟨fun s => Fintype.equivFin S.G (m s), slot, dPs, kPs, rl, sk, rPtr, aPtr, ?_⟩
  unfold H2Q3ORoutesAt'
  obtain ⟨-, hg2, hg3⟩ := hrec.1
  obtain ⟨-, hr2, hr3⟩ := hrOff
  obtain ⟨-, ha2, ha3⟩ := hsA
  refine ⟨hgsinj, hg2, hg3, hr2, hr3, ha2, ha3, ?_, ?_, ?_, ?_, ?_, hcnt, ?_⟩
  · intro s
    have hk : O.keys (Fintype.equivFin S.G (m s)) = keyss s := (hkeysS s).trans (hlen' s)
    have htag : O.tag (Fintype.equivFin S.G (m s)) = (ts s).val :=
      h2q3nmr_to_tag S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val) (m s)
    have hent : O.entry (Fintype.equivFin S.G (m s)) = o.entC (τs s) (cs s) := by
      refine (h2q3nmr_to_entry S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val)
        (m s)).trans ?_
      exact if_pos (hvs s)
    refine ⟨?_, (hdin s).2.1, (hdin s).2.2, ?_, ?_, ?_⟩
    · rw [htag, hent, hk]; exact hseg s
    · rw [hk]; exact (hkin s).2.1
    · rw [hk]; exact (hkin s).2.2
    · have := hdokS s
      rw [← hslot s] at this
      exact this
  · intro z
    obtain ⟨h1, h2, h3, -, -⟩ := hrl z
    refine ⟨h1, h2, h3.2.1, h3.2.2, hnodup z, fun g => ?_⟩
    refine (h2q3nmr_to_route S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val) z g).trans ?_
    constructor
    · rintro ⟨m', hm', rfl⟩
      obtain ⟨s, hs, rfl⟩ := hbwd z m' hm'
      exact ⟨s, hs, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨m s, hfwd z s hs, rfl⟩
  · intro z
    obtain ⟨h1, h2, h3⟩ := haP z
    refine ⟨h1, h2.2.1, h2.2.2, (hrl z).2.2.2.1, ?_, fun t => ?_⟩
    · intro hcols s k
      by_cases hs : s ∈ rl z
      · obtain ⟨t, rfl⟩ := List.mem_iff_get.1 hs
        rw [hsk, (hkp z t).2.2.2.2 hcols k]
        have hs : (rl z).get t ∈ rl z := List.get_mem _ _
        beta_reduce
        generalize hst : (rl z).get t = s' at hs ⊢
        obtain ⟨hτz, hreqz, hpre⟩ := hrt s' z hs
        have hlen2 : ∀ w ∈ kls s', w.length = 2*o.F := by
          intro w hw
          obtain ⟨k, -, rfl⟩ := (hkl s' w).1 hw
          exact h2q3nmr_kw_len _ (fun f => h2q3nmr_keyw_len _ _)
        have hcommon : ∀ β, β ∈ o.D.anchors o.hc z → S.owner z β = m s' →
            ∃ w, w ∈ kls s' ∧
              ((List.finRange o.F).flatMap fun f =>
                let τ := o.tau z
                let c := (o.G.fam τ).clsOf (o.G.qword τ (o.D.query z)) (o.G.bw τ β)
                match (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) with
                | none => [-1, 0]
                | some p => h2Q3RawKeyWords _ ((o.act τ c f).rawKey p (o.G.bw τ β f))) = w ∧
              (slot (Fintype.equivFin S.G (m s')) (O.key (Fintype.equivFin S.G (m s')) β)).val =
                (kls s').idxOf w := by
          intro β hanch hown
          obtain ⟨hτ', hc'⟩ := h2q3nmr_cls_of_owner o hreq z β (τs s') (cs s') (hvs s')
            (h2q3nmrU C o.G o.sel o.smp (τs s') (cs s') (ps' s') (ωs s') (hωs s')) (ts s') hown
          have hsw := h2q3nmr_selw o z β (τs s') (cs s') hτ' hc' (ps' s') (fun f => (hpre f).1)
          have hcp := hcorr.1 z β hanch
          rw [hown] at hcp
          have hf := (h2q3nmr_copied_iff C o.G o.sel o.smp hreq (τs s') (cs s') (hvs s') (ps' s')
            (ωs s') (hωs s') (ts s') β).1 hcp
          refine ⟨_, ?_, hsw, ?_⟩
          · refine (hkl s' _).2 ⟨fun f => some (((o.G.fam (τs s')).uact (selPolicy C (o.sel (τs s'))) (cs s') f).rawKey
              (ps' s' f) (o.G.bw (τs s') β f)), fun f κ hk => ?_, rfl⟩
            injection hk with hk; subst hk; exact hf f
          · have := hidxS s' β hf
            rw [← this, ← hslot s']
        have hk2 := hseg s'
        have hkeyp : mem (grp+5*s'.val+4) = (kPs s' : ℤ) := hk2 4 (by simp)
        have hkeyn : mem (grp+5*s'.val+2) = (keyss s' : ℤ) := hk2 2 (by simp)
        constructor
        · rintro ⟨β, keyPtr, hβ, hgdβ, hkpp, hk, hsegβ⟩
          rw [hst] at hgdβ hkpp hk
          have hd : h2Q3NOwnD o z β = h2Q3NDescW o.F (ts s').val (τs s').val
              (h2Q3ClsCode _ (cs s')) (fun f => ((ps' s' f).val : ℤ))
              (fun f => (h2Q3WordCode (ωs s' f) : ℤ)) := hgdβ.symm.trans (hgd s')
          have hown := h2q3nmr_owner_of_ownD o hreq z β (τs s') (cs s') (hvs s') (ps' s') (ωs s')
            (hωs s') (ts s') hτz hreqz hd
          obtain ⟨w, hw, hwe, hidx⟩ := hcommon β hβ hown
          rw [hkeyp] at hkpp
          have hkp2 : keyPtr = kPs s' := by exact_mod_cast hkpp.symm
          subst hkp2
          rw [hkeyn] at hk
          have hkn : k < (kls s').length := by rw [hlen']; exact_mod_cast hk
          have hsl := h2q3nmr_slice (2*o.F) (kls s') hlen2 (hflat s') k hkn
          have hweq := h2q3nmr_seg_eq hsl (hwe ▸ hsegβ) (by
            rw [hlen2 _ (List.getElem_mem hkn), hlen2 w hw])
          refine ⟨β, hβ, ?_, ?_⟩
          · exact (congrArg (Fintype.equivFin S.G) hown.symm).trans
              (h2q3nmr_to_owner S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val) z β).symm
          · rw [hidx, ← hweq]; exact (hnd s').idxOf_getElem k hkn
        · rintro ⟨β, hβ, hown', hk⟩
          have hown : S.owner z β = m s' := (Fintype.equivFin S.G).injective
            ((h2q3nmr_to_owner S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val)
              z β).symm.trans hown'.symm)
          obtain ⟨w, hw, hwe, hidx⟩ := hcommon β hβ hown
          rw [hidx] at hk
          have hkn : k < (kls s').length := hk ▸ List.idxOf_lt_length_iff.2 hw
          have hget : (kls s')[k] = w := by
            subst hk; exact List.getElem_idxOf _
          refine ⟨β, kPs s', hβ, ?_, ?_, ?_, ?_⟩
          · rw [hst]
            exact (hgd s').trans (h2q3nmr_ownD_of_owner o hreq z β (τs s') (cs s') (hvs s')
              (ps' s') (ωs s') (hωs s') (ts s') hown).2.2.symm
          · rw [hst]; exact hkeyp
          · rw [hst, hkeyn, ← hlen' s']; exact_mod_cast hkn
          · have := h2q3nmr_slice (2*o.F) (kls s') hlen2 (hflat s') k hkn
            rw [hget] at this
            convert this using 1
            exact hwe
      · have hn : ¬∃ t, (rl z).get t = s := fun ⟨t, ht⟩ => hs (ht ▸ List.get_mem _ _)
        simp only [sk, dif_neg hn, List.not_mem_nil, false_iff]
        rintro ⟨β, hanch, hgsβ, -⟩
        apply hs
        have hsel1 := (hcorr.2.1 z (S.owner z β) β (hcorr.1 z β hanch)).2 ⟨hanch, rfl⟩
        have hrt1 := hcorr.2.2 z _ _ hsel1
        obtain ⟨s', hs', hs'm⟩ := hbwd z _ hrt1
        have : s' = s := hgsinj (by
          show Fintype.equivFin S.G (m s') = Fintype.equivFin S.G (m s)
          rw [hs'm]
          exact hgsβ.symm)
        exact this ▸ hs'
    · refine ⟨kp z t, ?_, ?_, ?_, ?_, ?_⟩
      · exact (hkp z t).1 0 (by simp)
      · rw [hsk]
        exact (hkp z t).1 1 (by simp)
      · rw [hsk]; exact (hkp z t).2.1
      · rw [hsk]; exact (hkp z t).2.2.1.2.1
      · rw [hsk]; exact (hkp z t).2.2.1.2.2
  · exact hall
  · intro s s' hss
    have hhead : ∀ s, mem (dPs s) = ((τs s).val : ℤ) ∧ mem (dPs s + 1) = (h2Q3ClsCode _ (cs s) : ℤ) := by
      intro s
      have h := hdseg' s
      exact ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp)⟩
    have htag : ∀ s, O.tag (Fintype.equivFin S.G (m s)) = (ts s).val := fun s =>
      h2q3nmr_to_tag S (h2Q3EntryFn C o.G o.sel o.smp hreq o.entC) (fun g => g.2.val) (m s)
    rcases hss.eq_or_lt with rfl | hlt
    · right; exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · have h1 := hgd s
      have h2 := hgd s'
      have := h2q3nmr_lex2 _ _ _ _ _ _ _ _ (Or.inr (by
        have := hmono s s' hlt
        rw [h1, h2] at this
        exact this))
      rw [(hhead s).1, (hhead s').1, (hhead s).2, (hhead s').2, htag s, htag s']
      rcases this with h | ⟨h, h'⟩
      · exact Or.inl h
      · refine Or.inr ⟨h, ?_⟩
        rcases h' with h' | ⟨h', h''⟩
        · exact Or.inl h'
        · exact Or.inr ⟨h', by exact_mod_cast h''⟩
  · intro z s
    by_cases h : ∃ t, (rl z).get t = s
    · obtain ⟨t, rfl⟩ := h
      rw [hsk]
      exact (hkp z t).2.2.2.1
    · simp only [sk, dif_neg h]
      exact List.nodup_nil
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
noncomputable section
theorem h2q3npk_post (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem mem' : ℕ → ℤ) (live live' : Set ℤ) (r fr : ℕ) (o : H2Q3NObj C x hp)
    (ho : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) (ng gdT rOff grp aOff : ℕ)
    (gd : Fin ng → List ℤ) (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (rPtr : Fin (h2QReqs x hp) → ℕ) (hf0 : o.fr₀ ≤ r) (hrfr : r+7 ≤ fr)
    (hlen : ∀ s, (gd s).length = 3+2*o.F)
    (hmono : ∀ s s' : Fin ng, s < s' → gd s < gd s') (hrOff : H2Q3SIn live 0 r rOff (2*h2QReqs x hp))
    (hrl : ∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
      Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧ H2Q3SIn live 0 r (rPtr z) (rl z).length ∧
      (rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ rl z, gd s = e) ↔ h2Q3NRte o z e)
    (hall : ∀ s, ∃ z, s ∈ rl z)
    (hcnt : (∑ z, (rl z).length) ≤ polyBound 64 32 [x.n])
    (hrec : H2Q3NRecAt o gd mem live grp r) (hsel : H2Q3NSelAt o gd rl mem live grp aOff r)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live')
    (hSeg' : Seg mem' fr [((fr+11 : ℕ) : ℤ),(o.rd : ℤ),(o.cat : ℤ),(o.sh : ℤ),(o.pre : ℤ),
      (o.pol : ℤ),(o.smpT : ℤ),(ng : ℤ),(grp : ℤ),(rOff : ℤ),(aOff : ℤ)])
    (hSpan' : oracleLightDenseSpan live' fr 11) :
    H2Q3ORoutes C Q Nb M ε ps lim x hp hn source plan b hb mem' live' fr (fr+11) := by
  have hR := h2Q3N_routesAt_done C Q Nb M ε ps lim hn source plan b hb mem live r o ho ng gdT
    rOff grp aOff gd rl rPtr hlen hmono hrOff hrl hall hcnt hrec hsel
  obtain ⟨hreq, gs, slot, dP, kP, rl', sk, rP', aP', hA⟩ := hR
  obtain ⟨-, -, hr0fr, hBase, hPolAt, hPolGood, hSmpAt, hSmpGood, hNC⟩ := ho
  have hNC' : ∀ τ, h2Q3NC (o.G.fam τ) ≤ o.NC := by
    obtain ⟨polTab, entTab, -, -, -, p4, -⟩ := hPolAt
    exact p4
  have hrfo : o.r₀ ≤ fr := by omega
  refine ⟨o.rd, o.frd, o.cat, o.sh, o.pre, o.pol, o.smpT, ng, grp, rOff, aOff, o.L, o.nmax, o.NC,
    o.D, o.hc, o.F, o.T, o.G, o.sel, o.entC, o.smp, hreq, hSeg', hSpan', le_rfl,
    h2q3s7c_base_frame hBase (fun z hz => hSame z (by omega)) hLive hrfo,
    h2q3s7c_polAt_frame C hPolAt (fun z hz => hSame z (by omega)) hLive hrfo, hPolGood,
    h2q3npk_smpAt_mono C hNC' hSmpAt (fun z hz => hSame z (by omega)) hLive hrfo, hSmpGood,
    ⟨gs, slot, dP, kP, rl', sk, rP', aP', h2q3npk_routes_mono
      (h2q3mr_routes_frame hA (fun z hz => hSame z (by omega)) hLive) (by omega)⟩, hNC⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix APSP.PriceCertificate
noncomputable section
set_option maxHeartbeats 1000000 in
/-- The pack stage: one constant-size record. -/
def h2q3npkStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) :
    H2QStage (H2Q3NSel C Q Nb M ε ps) (H2Q3ORoutes C Q Nb M ε ps) where
  lib _ := [h2q3npkBody]
  entry := 0
  K := 300
  N := 0
  g := fun _ => 0
  need _ := ⟨100, 11, 1⟩
  need_poly := ⟨7, 0, fun pars => ⟨by simp [polyBound], by simp [polyBound], by simp [polyBound]⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨o, ng, gdT, rOff, grp, aOff, gd, rl, rPtr, hRec, hf0, hSeg, hSpan, hrfr, hgdIn, hgdSeg,
      hlen, hmono, hrOff, hrl, hall, hcnt, hrec, hsel⟩ := hPre
    have hRec0 := hRec
    obtain ⟨hSeg0, hDense0, hr0fr, -⟩ := hRec0
    have hw : (100 : ℤ) ≤ lim.word := by have := hNeed.word; simpa using this
    have hcells : fr+11 ≤ lim.space := hNeed.cells
    have hS : Std lim := ⟨hNeed.space, hw⟩
    have hbody : P[base+0]? = some h2q3npkBody := by
      rw [hInst 0 (by simp)]; simp
    have key := h2q3npk_run (P := P) (d := d) (b := b) (r := r) (fr := fr) (r0 := o.r₀)
      (ng := ng) (grp := grp) (rOff := rOff) (aOff := aOff) (rd := o.rd) (cat := o.cat)
      (sh := o.sh) (pre := o.pre) (pol := o.pol) (smpT := o.smpT) (mem := mem) (live := live)
      hS hcells hrfr (by omega)
      (by simpa using h2q3m1_seg_get hSeg 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 2 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 5 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 4 (by simp))
      (by simpa using h2q3m1_seg_get hSeg 6 (by simp))
      (h2q3m6_span_mem hSpan 1 (by norm_num)) (h2q3m6_span_mem hSpan 2 (by norm_num))
      (h2q3m6_span_mem hSpan 5 (by norm_num)) (h2q3m6_span_mem hSpan 4 (by norm_num))
      (h2q3m6_span_mem hSpan 6 (by norm_num))
      (by simpa using h2q3m1_seg_get hSeg0 1 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 2 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 3 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 4 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 5 (by simp))
      (by simpa using h2q3m1_seg_get hSeg0 6 (by simp))
      (h2q3m6_span_mem hDense0 1 (by norm_num)) (h2q3m6_span_mem hDense0 2 (by norm_num))
      (h2q3m6_span_mem hDense0 3 (by norm_num)) (h2q3m6_span_mem hDense0 4 (by norm_num))
      (h2q3m6_span_mem hDense0 5 (by norm_num)) (h2q3m6_span_mem hDense0 6 (by norm_num))
    obtain ⟨σ', t, live', hex, ht, hl0, hLive, hSeg', hSp', hout⟩ := key
    have hSame : ∀ z < fr, σ'.mem z = mem z := fun z hz => hout z (Or.inl hz)
    have hSpan' : oracleLightDenseSpan live' fr 11 := h2q3m6_span_of fun i hi => hSp' i hi
    refine ⟨h2q3npkBody, by simpa using hbody, σ', t, live', fr, fr+11, ?_, hex, hl0, le_rfl,
      by omega, le_rfl, ?_, ?_, hSame,
      h2q3npk_post C Q Nb M ε ps lim hn source plan b hb mem σ'.mem live live' r fr o hRec ng gdT
        rOff grp aOff gd rl rPtr hf0 hrfr hlen hmono hrOff hrl hall hcnt hrec hsel hSame hLive
        hSeg' hSpan'⟩
    · unfold h2Clock
      have := Nat.le_mul_of_pos_right 300 (Nat.succ_pos (h2Env (foldedScratchOracleTask.pars x)))
      have h2 : t ≤ 300 := ht
      show t ≤ 300*(h2Env (foldedScratchOracleTask.pars x)+1)+_
      omega
    · simpa using h2q3m1_seg_get hSeg' 0 (by simp)
    · simpa using hSp' 0 (by norm_num)
/-- (pack, native S) -/
theorem frontierH2Q3N_pack_done : stub_pi% @frontierH2Q3N_pack.stmt :=
  fun C Q Nb M ε ps _ => ⟨h2q3npkStage C Q Nb M ε ps⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
theorem h2q3nsel_kit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : Nonempty (H2Q3NSKit C Q Nb M ε ps) := by
  obtain ⟨c3b, ⟨X3b⟩⟩ := h2Q3S_p3b_consts_done
  obtain ⟨c7a, ⟨X7a⟩⟩ := h2Q3S_p7a_class_done C c3b
  obtain ⟨c0, ⟨X0⟩⟩ := h2q3nlib_sort_done
  obtain ⟨c1, ⟨X1⟩⟩ := h2q3nsel_s1_sglob_done C Q Nb M ε ps
  obtain ⟨c2, ⟨X2⟩⟩ := h2q3nsel_s2_cdig_done C
  obtain ⟨c3, ⟨X3⟩⟩ := h2q3nsel_s3_qunit_done C Q Nb M ε ps
  obtain ⟨c4, ⟨X4⟩⟩ := h2q3nsel_s4_utest_done
  obtain ⟨c5, ⟨X5⟩⟩ := h2q3nsel_s5_row_done C Q Nb M ε ps c7a c2 c3 c4
  obtain ⟨c6, ⟨X6⟩⟩ := h2q3nsel_s6_driver_done C Q Nb M ε ps c0 c1 c5
  exact ⟨⟨c3b,c7a,c0,c1,c2,c3,c4,c5,c6,X3b.toNS,X7a.toNS,X0.toNS (fun A => A.sort),X1,X2,X3,X4,
    X5,X6⟩⟩
namespace H2Q3NSKit
variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NSKit C Q Nb M ε ps)
end H2Q3NSKit
/-- (select, proved from the parts) The selected key slots `H2Q3NSelAt`. -/
theorem frontierH2Q3N_select_done : stub_pi% @frontierH2Q3N_select.stmt :=
  fun C Q Nb M ε ps hH => by
  obtain ⟨K₁, N, hcost⟩ := h2q3nsel_cost_done C Q Nb M ε ps hH
  obtain ⟨s, k, hcap⟩ := h2q3nsel_caps_done C Q Nb M ε ps
  obtain ⟨K⟩ := h2q3nsel_kit C Q Nb M ε ps
  exact ⟨h2q3nselStage C Q Nb M ε ps K K₁ N s k hcost hcap⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section
namespace H2Q3NObj
variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
end H2Q3NObj
theorem frontierH2Q3O_owners_of_parts : stub_pi% @frontierH2Q3O_owners.stmt :=
  fun C Q Nb M ε ps hCost hU hη hε hε1 hFε => by
  have hH : H2Q3NHyp C Q M ε := ⟨hCost,hU,hη,hε,hε1,hFε⟩
  obtain ⟨S₁⟩ := frontierH2Q3N_incid_done C Q Nb M ε ps hH
  obtain ⟨S₂⟩ := frontierH2Q3N_groups_final C Q Nb M ε ps hH
  obtain ⟨S₃⟩ := frontierH2Q3N_keys_done C Q Nb M ε ps hH
  obtain ⟨S₄⟩ := frontierH2Q3N_select_done C Q Nb M ε ps hH
  obtain ⟨S₅⟩ := frontierH2Q3N_pack_done C Q Nb M ε ps hH
  exact ⟨S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- The corrected `h2Mix_owner`, with the per-class entry map. It returns the menu, the unit
count, the unit size and the margin, with these exports:
* the rational column exponent;
* `ε ≤ 1e-12` (so `η = ε/4 ≤ h2MEtaMax`);
* `cF ≤ ε·F` and `cF ≤ σ_e·F`;
* robust menu domination and existence of a policy good at `ε/2`, for the policy stage (its
  native rule reads both off a finite grid, `H2MMenuDomR`);
* the cost conclusion. -/
theorem h2Mix_owner_dec (C : MixCert) (Cp Cs : ℝ) (hCp : 0 < Cp) (hCs : 0 < Cs) (cF : ℝ) :
    ∃ (M : H2MMenu) (F Nh : ℕ) (ε : ℝ), 0 < F ∧ 0 < ε ∧ 0 ≤ M.U ∧ (∃ q : ℚ, M.U = q) ∧
      ε ≤ 1/10^12 ∧ cF ≤ ε*F ∧ (∀ e ∈ M.entries, cF ≤ e.σ*F) ∧ H2MMenuDomR C M ε Nh ∧
      H2MPolExists C F Nh (ε/2) ∧ H2MOwnerCost C Cp Cs M F Nh ε := by
  obtain ⟨ε,hε,hε12,M,Nm,hlen,hrate,hCsE,hU0,hUq,⟨σ0,hσ0,hσle⟩,⟨κ,hκ,hdom⟩⟩ :=
    h2Mix_menu_decR_done C Cp Cs hCp hCs
  obtain ⟨F,hmF,hF,N0,hpol⟩ := h2Mix_policy_big_done C (ε/2) (half_pos hε) (⌈cF/ε⌉₊+⌈cF/σ0⌉₊)
  obtain ⟨N1,hcnt⟩ := h2Mix_classCounts_done C ε hε F hF
  obtain ⟨N2,hpack⟩ := h2Mix_pack_dec_done C Cp Cs ε hε M F hF hlen hrate hCsE
  have hF1 : (⌈cF/ε⌉₊ : ℝ) ≤ F := by exact_mod_cast le_trans (Nat.le_add_right _ _) hmF
  have hF2 : (⌈cF/σ0⌉₊ : ℝ) ≤ F := by exact_mod_cast le_trans (Nat.le_add_left _ _) hmF
  have hcε : cF ≤ ε*F := by
    have := (Nat.le_ceil (cF/ε)).trans hF1
    rw [div_le_iff₀ hε] at this
    linarith
  have hcσ : cF ≤ σ0*F := by
    have := (Nat.le_ceil (cF/σ0)).trans hF2
    rw [div_le_iff₀ hσ0] at this
    linarith
  refine ⟨M,F,max (max N0 Nm) (max N1 N2),ε,hF,hε,hU0,hUq,hε12,hcε,
    fun e he => hcσ.trans (mul_le_mul_of_nonneg_right (hσle e he) (Nat.cast_nonneg _)),?_,?_,?_⟩
  · refine ⟨κ,hκ,fun fam anchor sel c hh hU hv hg => hdom fam anchor sel c
      (fun f => le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (hh f))) hU hv hg⟩
  · intro fam anchor hh hU
    exact hpol fam anchor (fun f => le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (hh f))) hU
  · intro x _ hp D hc T G hG hh hU hP sel hsel smp hsmp entC hent hreq
    exact hpack D hc G hreq hG (fun τ f => le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (hh τ f))) hU hP sel smp hsmp hsel
      (fun τ c hc' => hcnt (G.fam τ) D.anchor (fun f => le_trans (le_max_left _ _)
        (le_trans (le_max_right _ _) (hh τ f))) (hU τ) (sel τ) (smp τ) (hsmp τ) c hc') entC hent
/-- (composition) b2' from the five stages and the two math parts. -/
theorem frontierH2Q3_owner_of_parts : stub_pi% @frontierH2Q3_owner.stmt := fun C ps Cp Cs hCp hCs => by
  obtain ⟨M,F,Nh,ε,hF,hε,hU0,hUq,hε12,hFε,hFσ,hDomR,hPolE,hCost⟩ :=
    h2Mix_owner_dec C Cp Cs hCp hCs (h2Q3MargConst C)
  have hε1 : ε ≤ 1/10^11 := hε12.trans (by norm_num)
  obtain ⟨KM,N₀,hMC⟩ := h2Q3O_margCost_done C Cp Cs M F Nh ε hCost hε hε1 hFε hFσ
  refine ⟨M.U,ε/4,F,Nh,div_pos hε (by norm_num),
    (by unfold h2MEtaMax; linarith),hU0,M.hUcap,hF,hUq,fun N => ?_⟩
  obtain ⟨N₂,hP⟩ := frontierH2Q3O_policy_done C ps M ε F Nh Cp Cs hCost hDomR hPolE hε
  obtain ⟨N₃,hS⟩ := frontierH2Q3O_samples_final C ps M ε F hε hε1 hFε
  let Q : H2MDictReq := ⟨M.U,Cp,Cs,ε/4,F,Nh,N⟩
  let Nb := max (max N₂ N₃) N
  obtain ⟨S₁⟩ := frontierH2Q3O_shells_of_parts C Q ps ε hε hε1 hFε
  obtain ⟨S₂⟩ := hP Q Nb rfl rfl (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨S₃⟩ := hS Q Nb rfl (le_trans (le_max_right _ _) (le_max_left _ _))
  obtain ⟨S₄⟩ := frontierH2Q3O_owners_of_parts C Q Nb M ε ps hCost rfl rfl hε hε1 hFε
  obtain ⟨K₀,hM⟩ := frontierH2Q3O_marg_of_parts C Q Nb M ε ps hε hε1 hFε
  obtain ⟨S₅,-⟩ := hM KM N₀ hMC rfl rfl
  exact ⟨M.withN (max N (max Nb M.N)),⟨(S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2Q3O_owned_proof (Q := Q) hCost rfl rfl h⟩⟩
end
end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- The Q3 plan stage (route-cert variant), from the swapped parts; no bridge hypothesis. -/
theorem frontierH2C5P_planR_of_mix (C : MixCert) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) : Nonempty (H2PlanStageR ps) := by
  obtain ⟨Cp,Cs,hCp,hCs,hD⟩ := frontierH2Q3_dict_of_parts C ps hpc
  obtain ⟨U,η,F,Nh,hη,hηM,hU0,hU1,hF,hUq,hO⟩ := frontierH2Q3_owner_of_parts C ps Cp Cs hCp hCs
  obtain ⟨N,⟨A⟩⟩ := hD U η F Nh hη hηM hU0 hU1 hF hUq
  obtain ⟨M,⟨Bo⟩⟩ := hO N
  obtain ⟨B,-,⟨Cc⟩⟩ := frontierH2Q3_csr_done ps M
  obtain ⟨L2⟩ := H2QS.frontierH2Q2_stage_done B.menu
  obtain ⟨L⟩ := frontierH2C5Q_tiles_done B.menu
  exact ⟨((A.seq (Bo.seq Cc)).mapPost (Post' := H2QCOutR B (H2QStager.tailIn B (H2QDenseIn2 B.menu)) 10)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => H2QDensed2.toCOutR h)).toPlanR B 10 (L2.toStager.toTail B L)⟩
/-- The preparation stage of the Q3 route. -/
theorem frontierH2C5B_prepareR_of_mix (C : MixCert) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) :
    Nonempty (H2PrepareStageR ps) :=
  let ⟨S⟩ := frontierH2C5P_planR_of_mix C ps hpc
  ⟨S.toPrepare⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
theorem frontierL2WBK_dir_done : stub_pi% @frontierL2WBK_dir.stmt := by
  intro ps
  obtain ⟨s1,k1,hcells⟩ := frontierL2WB_cells_done ps.pairC
  obtain ⟨s2,k2,hKp⟩ := l2bk_kmax_poly ps.pairC
  refine ⟨{
      lib := l2bkDirLib, entry := 0, C := 120000, depth := 2,
      scratch := fun pars => polyBound (s1+s2+6) (k1+k2) pars,
      scratch_poly := ⟨s1+s2+6,k1+k2,fun _ => le_rfl⟩,
      word := fun _ => 100, word_poly := ⟨7,0,fun pars => by unfold polyBound; simp⟩, spec := ?_ }⟩
  intro base P hlib lim d x _ hp hn source plan mem live lay B r fr e D hG hOut hAt hfe hd hsp hW hw
  try simp only at hd hsp hw ⊢
  set pars := foldedScratchOracleTask.pars x with hpars
  set PB := polyBound (s1+s2) (k1+k2) pars with hPB
  have hsc : polyBound (s1+s2+6) (k1+k2) pars = 64*PB := l2bk_polyBound_six _ _ _
  rw [hsc] at hsp ⊢
  have hP1 : polyBound s1 k1 pars ≤ PB := polyBound_mono (by omega) (by omega) _
  have hP2 : polyBound s2 k2 pars ≤ PB := polyBound_mono (by omega) (by omega) _
  have hPB1 : 1 ≤ PB := one_le_polyBound _ _ _
  have hc := hcells x hp hn source plan D hG hOut
  rw [← hpars] at hc
  have hcs := l2bk_cols_le_size x hp hn source plan D hOut
  have hsum := l2bk_sum_cols D
  obtain ⟨tab,hseg,hspan,hrt,htf,htspan,hjobs⟩ := hAt
  set K := if D = [] then 0 else l2bkKmax x hp plan with hKdef
  have hKP : K ≤ PB := by
    rw [hKdef]; split_ifs
    · exact Nat.zero_le _
    · exact (hKp x hp plan hG).trans hP2
  set c := l2bkCfgOf D mem r e tab K with hcdef
  have ce : c.e = e := rfl
  have cT : c.T = (D.map fun J => J.cols.length).sum := hsum
  have cnj : c.nj = D.length := rfl
  have ctop : c.top = e+33*c.T+c.nj+K+6 := by
    unfold L2bkCfg.top L2bkCfg.cnt L2bkCfg.perm L2bkCfg.kt L2bkCfg.rnk; rw [hcdef]; unfold l2bkCfgOf; simp only; ring
  have hroom : c.top ≤ lim.space := by rw [ctop,cT,cnj]; omega
  have hsegr : ∀ i (h : i < 5), mem (r+i) = [(fr : ℤ),(tab : ℤ),(D.length : ℤ),(lay : ℤ),(B : ℤ)][i] :=
    fun i h => hseg i (by simpa using h)
  have hlen0 : D ≠ [] → 0 < D.length := fun h => List.length_pos_iff.mpr h
  -- the key words
  have hword : ∀ j < c.nj, ∀ v < c.cols j, ∀ t < 13, 0 ≤ c.kw mem j v t ∧ c.kw mem j v t ≤ c.K := by
    intro j hj v hv t ht
    change j < D.length at hj
    have hD : D ≠ [] := fun h => by subst h; simp at hj
    have hv' : v < D[j].cols.length := by
      have : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      omega
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    rw [l2bk_kw_of hj hs8 hcols hgrp hv' ht]
    rcases hOut with ⟨-,h⟩|⟨_,hW',hG'⟩
    · exact absurd h hD
    obtain ⟨h0,h1⟩ := l2bk_key_lt hW' D hG' ⟨j,hj⟩ v hv' _ (List.getElem_mem _)
    refine ⟨h0,?_⟩
    have : c.K = l2bkKmax x hp plan := by show K = _; rw [hKdef,if_neg hD]
    rw [this]; exact h1.le
  have ok : c.Ok lim mem live := by
    refine ⟨hW,hroom,by simpa using hw,?_,?_,?_,?_,?_,fun j hj => ?_,fun j hj t ht => ?_,
      fun j hj v hv u hu => ?_,hword⟩
    · show mem (r+1) = (tab : ℤ); have := hsegr 1 (by omega); simpa using this
    · show mem (r+2) = ((D.length : ℕ) : ℤ); have := hsegr 2 (by omega); simpa using this
    · show ((r+1 : ℕ) : ℤ) ∈ live; exact l2bk_span_at (n := 5) hspan (by norm_num)
    · show ((r+2 : ℕ) : ℤ) ∈ live; exact l2bk_span_at (n := 5) hspan (by norm_num)
    · show r+3 ≤ e; omega
    · change j < D.length at hj
      change mem (tab+8*j+2) = ((mem (tab+8*j+2)).toNat : ℤ) ∧ mem (tab+8*j+3) = (l2bkCols D j : ℤ) ∧
        mem (tab+8*j+5) = ((mem (tab+8*j+5)).toNat : ℤ) ∧ ((tab+8*j+2 : ℕ) : ℤ) ∈ live ∧
        ((tab+8*j+3 : ℕ) : ℤ) ∈ live ∧ ((tab+8*j+5 : ℕ) : ℤ) ∈ live ∧ tab+8*j+8 ≤ e
      obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have hj : j < D.length := hj
      have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      have e2 := hs8 2 (by simp)
      have e3 := hs8 3 (by simp)
      have e5 := hs8 5 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2 e3 e5
      have hj8 : 8*j+8 ≤ 8*D.length := by omega
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
      · rw [e2]; simp
      · rw [show l2bkCols D j = D[j].cols.length from hc]; exact e3
      · rw [e5]; simp
      · have := l2bk_span_at htspan (show 8*j+2 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · have := l2bk_span_at htspan (show 8*j+3 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · have := l2bk_span_at htspan (show 8*j+5 < 8*D.length by omega); rwa [← Nat.add_assoc] at this
      · show tab+8*j+8 ≤ e; omega
    · change j < D.length at hj
      obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have e5 := hs8 5 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e5
      have h5 : c.gp j = gp := by show (mem (tab+8*j+5)).toNat = gp; rw [e5]; simp
      rw [h5]
      exact ⟨l2bk_span_at hgps ht,by rw [ce]; omega⟩
    · obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-,hcpf,hgpf,-,hcps,hgps⟩ := hjobs ⟨j,hj⟩
      have hj : j < D.length := hj
      have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
      have e2 := hs8 2 (by simp)
      simp only [List.getElem_cons_succ,List.getElem_cons_zero] at e2
      have h2 : c.cp j = cp := by show (mem (tab+8*j+2)).toNat = cp; rw [e2]; simp
      rw [h2]
      have := l2bk_span_at hcps (show 3*v+u < 3*D[j].cols.length by rw [← hc]; omega)
      refine ⟨by rwa [← Nat.add_assoc] at this,?_⟩
      have : 3*v+u < 3*D[j].cols.length := by rw [← hc]; omega
      have hcpf' : cp+3*D[j].cols.length ≤ fr := hcpf
      rw [ce]; omega
  have hI := l2bkDir_imeets (P := P) (d := d) c ok hlib (by omega)
  -- the work
  have hTn : c.T+c.nj ≤ 2*(D.map l2wPanelWork).sum := by rw [cT,cnj]; have := l2bk_sum_le D; omega
  have hKw : K ≤ 40*l2wBankWork x hp plan := by
    rw [hKdef]; split_ifs with hD
    · exact Nat.zero_le _
    · rcases hOut with ⟨-,h⟩|⟨_,hW',hG'⟩
      · exact absurd h hD
      have hl := hlen0 hD
      have hr0 := (hG'.2.2.1 ⟨0,hl⟩).2.1
      have hc0 := (hG'.2.2.1 ⟨0,hl⟩).2.2.2.1
      obtain ⟨ρ,-⟩ := hG'.2.1 ⟨⟨0,hl⟩,(⟨0,hr0⟩,⟨0,hc0⟩)⟩
      exact l2bk_kmax_le_work ρ
  have hscr : c.T+9*c.nj ≤ PB := by
    rw [cT,cnj]; omega
  rw [Nat.add_zero]
  refine hI.mono (by unfold l2bkTime; have : c.K = K := rfl; rw [this]; omega) ?_
  rintro ret μ' r' ⟨hret,nb,m,hnb,hmT,hS,hl4,hr0,hfr,hrk,hdkl,hent,hded,hrank⟩
  have hcK : c.K = K := rfl
  have hce : c.e = e := rfl
  have hkt : c.e+4+c.nj+c.T = c.kt := rfl
  have hcnt : c.cnt = c.kt+15*c.T+2*c.T := by unfold L2bkCfg.cnt L2bkCfg.perm; ring
  refine ⟨e,c.cnt+nb+1+15*m,hret,?_,hr0,hfr,⟨m,c.cnt+nb+1,e+4,hS,l2bk_span_of hl4,le_rfl,by omega,by omega,
    le_rfl,l2bk_span_of hdkl,by omega,by omega,l2bk_span_of fun t ht => (hrk t ht).2,?_,?_,?_⟩,?_⟩
  · rw [ctop] at hroom; omega
  · intro i hi
    obtain ⟨j,hj,v,hv,hw⟩ := hent i hi
    have hj : j < D.length := hj
    have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    refine ⟨⟨j,hj⟩,v,(by rw [hc] at hv; exact hv),fun t ht => ?_⟩
    simp only [List.length_append,l2bk_key_len,List.length_cons,List.length_nil] at ht
    rw [hw t ht,l2bk_rw_of hj hs8 hcols hgrp (by rw [← hc]; exact hv) ht]
    rfl
  · intro i hi i' hi' jw jw' vw vw' h1 h2 hk
    apply hded i hi i' hi'
    intro t ht
    have a1 := h1 t (by simp [l2bk_key_len]; omega)
    have a2 := h2 t (by simp [l2bk_key_len]; omega)
    rw [a1,a2,List.getElem_append_left (by rw [l2bk_key_len]; exact ht),
      List.getElem_append_left (by rw [l2bk_key_len]; exact ht)]
    simp only [hk]
  · rintro ⟨j,hj⟩
    simp only [Fin.getElem_fin]
    have hj' : j < c.nj := hj
    have hc : c.cols j = D[j].cols.length := by show l2bkCols D j = _; exact dif_pos hj
    obtain ⟨rp,cp,gp,hs8,-,hcols,hgrp,-⟩ := hjobs ⟨j,hj⟩
    have hS1 : c.S (j+1) ≤ c.T := c.S_mono (by omega)
    have hS2 := c.S_succ j
    have hrkt : c.rnk+c.T = c.kt := rfl
    have hrn : c.rnk = c.e+4+c.nj := rfl
    refine ⟨c.rnk+c.S j,(hrk j hj').1,by omega,by omega,
      l2bk_span_of fun v hv => ?_,fun v hv => ?_⟩
    · obtain ⟨i,hi,-,hl,-⟩ := hrank j hj' v (by rw [hc]; exact hv); exact hl
    · obtain ⟨i,hi,hv',-,hw⟩ := hrank j hj' v (by rw [hc]; exact hv)
      refine ⟨i,hi,hv',fun jw vw hseg' => ?_⟩
      apply List.ext_getElem (by rw [l2bk_key_len,l2bk_key_len])
      intro t h1 h2
      rw [l2bk_key_len] at h1
      have := hseg' t (by simp [l2bk_key_len]; omega)
      rw [List.getElem_append_left (by rw [l2bk_key_len]; exact h1)] at this
      rw [← this,hw t h1,l2bk_kw_of hj hs8 hcols hgrp hv h1]
  · rw [cT,cnj] at hscr; omega
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
section Vals
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
end Vals
set_option maxHeartbeats 16000000 in
/-- (glue) The outer part from the table, the key body and the math parts. -/
theorem frontierL2WBV_outer_of (ps : PlanStage) (hT : ∀ sR kR : ℕ, Nonempty (L2WBVOTables ps sR kR)) :
    Nonempty (L2WBVOuter ps) := by
  obtain ⟨sR,kR,hRB⟩ := frontierL2WBVO_rootBound_done ps
  obtain ⟨T⟩ := hT sR kR
  refine ⟨{
    lib := l2wbvoLib T
    entry := 0
    C := T.C+300
    depth := T.depth+1
    scratch := T.scratch
    scratch_poly := T.scratch_poly
    word := T.word
    word_poly := T.word_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so eb m dk rk ns ord
    sb s vt rb e π bd D hCtx hs hebvt hvtrb hrbe hRoots hDep hSp hsw hWd
  obtain ⟨hb0,hb1,hIT⟩ := l2wbvoLib_installed T hInst
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩ := l2wbvCtx_bounds hCtx
  obtain ⟨hLaid,hLay,hOut,hPlan,hfe,hDir,hSeg,-,-,-,-,hB⟩ := hCtx
  obtain ⟨dsp,-,-,-,hdkf,dksp⟩ := l2wbDirAt_seg hDir hSeg
  have hWit := l2wbvo_dirWit hDir hSeg
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18⟩ := hB
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  have hlohi := b16 s hs
  have hhim := hbm (s+1) (by omega)
  have hlom : bd s < m := by omega
  have hi₀m : π (bd s) < m := (b11 (bd s) hlom).2
  obtain ⟨jw₀,vw₀,hvw₀,hs₀⟩ := hWit (π (bd s)) hi₀m
  rcases hOut with ⟨-,hD0⟩|⟨inst,hW,hG⟩
  · subst hD0; exact absurd jw₀.isLt (by simp)
  obtain ⟨bL,bR,hsh₀,hbl₀,hrank₀,-,-,-,-,-,-,-,-,-⟩ := frontierL2WBVO_link_done hW hG jw₀ vw₀ hvw₀ hs₀
  obtain ⟨w5₀,-,-,-,w11₀,-,-,-⟩ := l2wbvo_keyWords hvw₀ hs₀
  -- names
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  set side₀ := D[jw₀].grp.side with hside₀d
  set rank₀ := (D[jw₀].cols[vw₀]).2.1 with hrank₀d
  set w₀ : ℤ := if side₀ then 1 else 0 with hw₀
  set cw₀ := l2wbvCellAt sh mem dk (π (bd s)) with hcw₀
  set raw₀ := l2wbvCellRaw x hp source plan cw₀ bL bR hsh₀ with hraw₀
  have hcw7 : cw₀.getD 7 0 = w₀ := by simp [hcw₀,l2wbvCellAt]; exact w5₀
  have hside : decide (w₀ = 1) = side₀ := l2wbvo_decide_side side₀
  have hRootsT : L2WBVRootsAt x hp (decide (w₀ = 1)) raw₀ mem live rb e := by
    have := hRoots bL bR hsh₀ hbl₀
    rw [hcw7] at this
    exact this
  have hbound : ∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
      |(lowRunChannelRoot (decide (w₀ = 1)) raw₀ ch o).coeff deg| ≤
        (polyBound sR kR (foldedScratchOracleTask.pars x) : ℤ) := by
    intro ch o deg
    rw [← hcw7]
    exact hRB lim x hp source plan gh mem live hLaid _ _ _ _ _ _ _ bL bR ch o deg
  -- clocks and sums
  set lo := bd s with hlo
  set hi := bd (s+1) with hhi
  set nb := hi-lo with hnb
  set X := ∑ t ∈ Finset.Ico lo hi, l2wbvInnerAt x hp mem dk (π t) with hX
  set Z := ∑ t ∈ Finset.Ico lo hi, (l2wbvInnerAt x hp mem dk (π t)+1) with hZ
  have hXr : X = ∑ u ∈ Finset.range nb, l2wbvInnerAt x hp mem dk (π (lo+u)) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  have hZr : Z = ∑ u ∈ Finset.range nb, (l2wbvInnerAt x hp mem dk (π (lo+u))+1) :=
    Finset.sum_Ico_eq_sum_range _ _ _
  have hZX : Z = X+nb := by rw [hZr,hXr,Finset.sum_add_distrib]; simp
  have hnb1 : 1 ≤ nb := by omega
  set Y := l2wbvYatesLine x hp with hY
  have hSp' : e+X+T.scratch (foldedScratchOracleTask.pars x) ≤ lim.space := hSp
  have hDep' : d+(T.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hnbw : (nb : ℤ) ≤ lim.word := by
    have : nb < lim.space := by omega
    have : (nb : ℤ) < (lim.space : ℤ) := by exact_mod_cast this
    omega
  -- the table
  have hTs := T.spec (base+2) P hIT lim (d+1) x hp source plan gh mem live rb e rank₀ w₀ raw₀ hLaid
    (by omega) hRootsT hbound hrank₀ (NeZero.pos _) (by omega) (by omega) hsw hWd
  -- the reads
  have v_dk : mem (d₁+2) = (dk : ℤ) := by simpa using hSeg 2 (by simp)
  have l_dk : (d₁ : ℤ)+2 ∈ live := by have := dsp 2 (by norm_num) (by norm_num); exact this
  have v_sb : mem (so+3) = (sb : ℤ) := by simpa using b1 3 (by simp)
  have l_sb : (so : ℤ)+3 ∈ live := by have := b2 3 (by norm_num) (by norm_num); exact this
  have v_ord : mem (so+2) = (ord : ℤ) := by simpa using b1 2 (by simp)
  have l_ord : (so : ℤ)+2 ∈ live := by have := b2 2 (by norm_num) (by norm_num); exact this
  have v_lo : mem (sb+s) = (lo : ℤ) := b13 s hs.le
  have l_lo : (sb : ℤ)+s ∈ live := by have := b10 s (by omega) (by omega); exact this
  have v_hi : mem (sb+s+1) = (hi : ℤ) := b13 (s+1) (by omega)
  have l_hi : (sb : ℤ)+s+1 ∈ live := by
    have := b10 ((s : ℤ)+1) (by omega) (by omega); rw [← add_assoc] at this; exact this
  have v_i₀ : mem (ord+lo) = (π lo : ℤ) := (b11 lo hlom).1
  have l_i₀ : (ord : ℤ)+(lo : ℕ) ∈ live := by
    have := b7 lo (by omega) (by omega); exact this
  have l_w : (dk : ℤ)+15*(π lo : ℤ)+5 ∈ live := by
    have := dksp (15*π lo+5) (by omega) (by omega); rw [← add_assoc] at this; exact this
  have l_r : (dk : ℤ)+15*(π lo : ℤ)+11 ∈ live := by
    have := dksp (15*π lo+11) (by omega) (by omega); rw [← add_assoc] at this; exact this
  have hTX : (T.C+300)*(Y+Z) = T.C*Y+T.C*Z+300*Y+300*Z := by ring
  have hTY : T.C*(Y+1) = T.C*Y+T.C := by ring
  have hTZ : T.C ≤ T.C*Z := Nat.le_mul_of_pos_right _ (by omega)
  have hZ1 : 1 ≤ Z := by omega
  have hTY' : T.C*(l2wbvYatesLine x hp+1) = T.C*(Y+1) := rfl
  refine IMeets.mono (T := 120+T.C*(Y+1)+142*Z) ?_ (by omega) (fun _ _ _ h => h)
  refine IMeets.of_body hb0 ?_
  unfold l2wbvoBody
  refine IEnds.setToThen (dk : ℤ) ⟨by lp_side [v_dk],by simp [Expr.val,Op.eval,frame]; rw [show ((d₁:ℤ)+2).toNat = d₁+2 by omega]; exact v_dk⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,l_dk]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (sb : ℤ) ⟨by lp_side [setLocal,v_sb],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+3).toNat = so+3 by omega]; exact v_sb⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_sb]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (ord : ℤ) ⟨by lp_side [setLocal,v_ord],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((so:ℤ)+2).toNat = so+2 by omega]; exact v_ord⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_ord]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (lo : ℤ) ⟨by lp_side [setLocal,v_lo],by simp [Expr.val,Op.eval,frame,setLocal,v_lo]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_lo]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (hi : ℤ) ⟨by lp_side [setLocal,v_hi],by simp [Expr.val,Op.eval,frame,setLocal]; rw [show ((sb:ℤ)+s+1).toNat = sb+s+1 by omega]; exact v_hi⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_hi]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (π lo : ℤ) ⟨by lp_side [setLocal,v_i₀],by simp [Expr.val,Op.eval,frame,setLocal,v_i₀]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_i₀]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((dk+15*π lo : ℕ) : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,Op.eval,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  -- the table
  refine IEnds.callToThen hTs ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · have a5 : ((dk : ℤ)+15*(π lo : ℤ)+5).toNat = dk+15*π lo+5 := by omega
    have a11 : ((dk : ℤ)+15*(π lo : ℤ)+11).toNat = dk+15*π lo+11 := by omega
    simp [Expr.val,Op.eval,frame,setLocal,a5,a11,w5₀,w11₀]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,l_w,l_r]
  rintro ret₁ μ₁ live₁ ⟨tb,f,rfl,hetb,htbf,hf,hL1,hF1,hTab⟩
  obtain ⟨tbl,itab,hTseg,hTsp,ht1,ht2,hTisp,hTinn,hTsz,hTval⟩ := hTab
  have v_tb : μ₁ tb = (f : ℤ) := by simpa using hTseg 0 (by simp)
  have l_tb : ((tb : ℕ) : ℤ) ∈ live₁ := by simpa using hTsp 0 (by norm_num) (by norm_num)
  refine IEnds.setToThen (f : ℤ) ⟨by lp_side [setLocal,v_tb],by simp [Expr.val,frame,setLocal,v_tb]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,l_tb]) (by simp [Expr.cost]; omega) ?_
  simp only [setLocal]
  -- the loop over the keys of the bucket
  have hμ₁low : ∀ z < e, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  have hfsz : tbl+l2Copies x hp plan*outer x hp*4^(2*outer x hp)*selectorLowFullFoldCutoff (mid x hp)*
      2^l2Win x hp ≤ f := hTsz
  let L : ℕ → ℕ → List ℤ := fun g j => [(r : ℤ),(gh.lay : ℤ),
    ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),(so : ℤ),(s : ℤ),(vt : ℤ),
    (rb : ℤ),(e : ℤ),(pg : ℤ),(dk : ℤ),(sb : ℤ),(ord : ℤ),(lo : ℤ),(hi : ℤ),(π lo : ℤ),
    ((dk+15*π lo : ℕ) : ℤ),(tb : ℤ),(g : ℤ),(j : ℤ)]
  let gj : ℕ → ℕ := fun j => f+∑ u ∈ Finset.range j, l2wbvInnerAt x hp mem dk (π (lo+u))
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' => ∃ μ : ℕ → ℤ,
    σ = ⟨frame (L (gj j) j),μ⟩ ∧ live₁ ⊆ r' ∧
    (∀ z, (z < f ∨ gj j ≤ z) → (∀ u < j, z ≠ vt+2*π (lo+u) ∧ z ≠ vt+2*π (lo+u)+1) → μ z = μ₁ z) ∧
    ∀ u < j, ((vt+2*π (lo+u) : ℕ) : ℤ) ∈ r' ∧ ((vt+2*π (lo+u)+1 : ℕ) : ℤ) ∈ r' ∧
      L2WBVKeyDone x hp hn source plan D μ r' dk vt (π (lo+u)) e (gj j)
  let b : ℕ → ℕ := fun j => 12+40*(l2wbvInnerAt x hp mem dk (π (lo+j))+3)
  have hgj_succ : ∀ j, gj (j+1) = gj j+l2wbvInnerAt x hp mem dk (π (lo+j)) := by
    intro j; simp only [gj]; rw [Finset.sum_range_succ]; ring
  have hgj_le : ∀ j ≤ nb, gj j ≤ f+X := by
    intro j hj; simp only [gj]; rw [hXr]
    have := Finset.sum_le_sum_of_subset (f := fun u => l2wbvInnerAt x hp mem dk (π (lo+u)))
      (Finset.range_subset_range.mpr hj)
    omega
  have hfg : ∀ j, f ≤ gj j := fun j => Nat.le_add_right _ _
  have hLoopSum : ∑ j ∈ Finset.range nb, ((v 14 -' v 13).cost+b j+7) = 102*nb+40*Z := by
    rw [hZr]
    have gen : ∀ n, ∑ j ∈ Finset.range n, ((v 14 -' v 13).cost+b j+7) =
        102*n+40*∑ u ∈ Finset.range n, (l2wbvInnerAt x hp mem dk (π (lo+u))+1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; simp only [b,Expr.cost]; ring
    exact gen nb
  have hnbZ : nb ≤ Z := by omega
  refine IEnds.seq _ (IEnds.forVar (Q := fun σ r' => I nb σ r') I nb b ?_ ?_ (fun σ r' _ h => h) ?_ hnbw le_rfl)
    ?_ (by rw [hLoopSum]; simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  · -- start
    refine ⟨μ₁,?_,subset_rfl,fun z _ _ => rfl,fun u hu => absurd hu (Nat.not_lt_zero _)⟩
    simp only [L,gj,Finset.range_zero,Finset.sum_empty,add_zero]
    rw [update_frame_setLocal]; simp [setLocal]
  · -- a round
    rintro j σ r' hj hσj ⟨μ,rfl,hI3,hI4,hI5⟩
    have hlj : lo+j < hi := by omega
    have hjm : lo+j < m := by omega
    have him : π (lo+j) < m := (b11 (lo+j) hjm).2
    have hμlow : ∀ z < vt, μ z = mem z := fun z hz => by
      rw [hI4 z (Or.inl (by omega)) (fun u hu => ⟨by omega,by omega⟩)]; exact hμ₁low z (by omega)
    have hμe : ∀ z, e ≤ z → z < f → μ z = μ₁ z := fun z h1 h2 =>
      hI4 z (Or.inl h2) (fun u hu => by have := (b11 (lo+u) (by omega)).2; constructor <;> omega)
    obtain ⟨jw,vw,hvw,hsk⟩ := hWit (π (lo+j)) him
    obtain ⟨bL',bR',hsh',hbl',hrank,hst,hdeg,hrem,hcode,hinn,hopp,hremE,hanc,hval⟩ :=
      frontierL2WBVO_link_done hW hG jw vw hvw hsk
    obtain ⟨w5,w7,w8,w9,w11,w12,w13,w14⟩ := l2wbvo_keyWords hvw hsk
    have hcell : l2wbvCellAt sh mem dk (π (lo+j)) = cw₀ := b17 s hs (lo+j) (by omega) hlj
    have hsideEq : D[jw].grp.side = side₀ := by
      have h7 : (l2wbvCellAt sh mem dk (π (lo+j))).getD 7 0 = w₀ := by rw [hcell]; exact hcw7
      simp [l2wbvCellAt] at h7
      rw [w5,hw₀] at h7
      exact l2wbvo_side_eq h7
    have hrk : (D[jw].cols[vw]).2.1%sh = rank₀%sh := by
      have h6 := congrArg (fun l : List ℤ => l.getD 6 0) hcell
      simp [hcw₀,l2wbvCellAt] at h6
      rw [w11,w11₀] at h6
      exact_mod_cast h6
    have hinnAt : l2wbvInnerAt x hp mem dk (π (lo+j)) = l2wbvInner x hp D[jw].grp.rem := by
      simp only [l2wbvInnerAt]; rw [w7]; simp
    have hinnE : l2wInner x hp hW D[jw].grp = l2wbvInner x hp D[jw].grp.rem := l2wInner_eq_bv hW _
    have hopp' : D[jw].grp.opp = l2wbvoOpp x hp plan (decide (w₀ = 1)) (D[jw].cols[vw]).2.1 := by
      rw [hside,← hsideEq]; exact hopp
    have hrem' : D[jw].grp.rem = l2wbvoRem x hp plan (decide (w₀ = 1)) (D[jw].cols[vw]).2.1 := by
      rw [hside,← hsideEq]; exact hremE
    have hidx := l2wbvo_idx_le (R := l2Copies x hp plan) hrank hst hcode hdeg
      (show l2wbvInner x hp D[jw].grp.rem ≤ 2^l2Win x hp by rw [← hinnE]; exact hinn)
    have hgs := hgj_succ j
    have hgle := hgj_le (j+1) (by omega)
    have hfgj := hfg j
    have htbμ : Seg μ tb [(f : ℤ),(tbl : ℤ),(itab : ℤ),(outer x hp : ℤ),((4^(2*outer x hp) : ℕ) : ℤ),
        (selectorLowFullFoldCutoff (mid x hp) : ℤ),((2^l2Win x hp : ℕ) : ℤ)] := fun t ht => by
      have : t < 7 := by simpa using ht
      rw [hμe _ (by omega) (by omega)]; exact hTseg t ht
    have hkL : oracleLightDenseSpan r' ((dk+15*π (lo+j) : ℕ) : ℤ) 15 := fun t h1 h2 => by
      have := dksp (15*(π (lo+j) : ℤ)+t) (by omega) (by omega)
      push_cast; rw [add_assoc]; exact hI3 (hL1 this)
    have hK := l2wbvo_key_imeets_done (lim := lim) (P := P) (p := base+1) (d := d+1) hb1 (μ := μ) (r := r')
      (tb := tb) (dk := dk) (i := π (lo+j)) (vt := vt) (g := gj j) (f := f) (tbl := tbl) (itab := itab)
      (kk := outer x hp) (K4 := 4^(2*outer x hp)) (cut := selectorLowFullFoldCutoff (mid x hp))
      (S := 2^l2Win x hp) (rem := D[jw].grp.rem) (start := D[jw].grp.start)
      (code := l2wKeyCode D[jw].grp.key) (rank := (D[jw].cols[vw]).2.1) (deg := (D[jw].cols[vw]).2.2)
      (inner := l2wbvInner x hp D[jw].grp.rem)
      htbμ (fun t a b' => hI3 (hTsp t a b')) (by rw [hμlow _ (by omega)]; exact w7)
      (by rw [hμlow _ (by omega)]; exact w8) (by rw [hμlow _ (by omega)]; exact w9)
      (by rw [hμlow _ (by omega)]; exact w11) (by rw [hμlow _ (by omega)]; exact w12) hkL
      (by rw [hμe _ (by omega) (by omega)]; exact hTinn _ hrem)
      (by have := hTisp (D[jw].grp.rem : ℤ) (by omega) (by omega); push_cast; exact hI3 this)
      (fun c hc => hI3 (hTval inst hW _ hrank hrk _ hst hopp' hrem' hanc _ hdeg c (by rw [hinnE]; exact hc)).1)
      ⟨by omega,by omega,by omega,by omega,by omega⟩
      ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne _),Nat.one_le_pow _ _ (by norm_num),
        by unfold selectorLowFullFoldCutoff; omega,Nat.one_le_two_pow⟩
      (by omega) hsw
    refine IEnds.callTo (l := L (gj j) j) hK ⟨?_,?_⟩ ?_ hd ?_ ?_
    · intro y hy
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      rcases hy with rfl|rfl|rfl|rfl|rfl <;> lp_side [L]
    · have hat : ((ord : ℤ)+(lo : ℤ)+(j : ℤ)).toNat = ord+(lo+j) := by omega
      have hrd : μ (ord+(lo+j)) = (π (lo+j) : ℤ) := by rw [hμlow _ (by omega)]; exact (b11 (lo+j) hjm).1
      simp [Expr.val,Op.eval,frame,L,hat,hrd]
    · intro y hy
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
      have hl : (ord : ℤ)+(lo : ℤ)+(j : ℤ) ∈ r' := by
        have := b7 ((lo : ℤ)+j) (by omega) (by omega); rw [← add_assoc] at this; exact hI3 (hL1 this)
      rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,L,hl]
    · simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b]; rw [hinnAt]; omega
    rintro ret μ' r'' ⟨rfl,hr'',hfr,hcopy,hq,hqi,hlq,hlqi⟩
    refine ⟨by simp [frame,setLocal,L],μ',?_,hI3.trans hr'',?_,?_⟩
    · rw [hgs,hinnAt]; simp only [L]; rw [update_frame_setLocal]; simp [setLocal]
    · intro z hz hnz
      have := hnz j (by omega)
      rcases hz with hz|hz
      · rw [hfr z (Or.inl (by omega)) this.1 this.2]; exact hI4 z (Or.inl hz) (fun u hu => hnz u (by omega))
      · rw [hfr z (Or.inr (by omega)) this.1 this.2]
        exact hI4 z (Or.inr (by omega)) (fun u hu => hnz u (by omega))
    intro u hu
    rcases Nat.lt_or_ge u j with hu'|hu'
    · obtain ⟨k1,k2,k3⟩ := hI5 u hu'
      have hum := (b11 (lo+u) (by omega)).2
      have hne : π (lo+u) ≠ π (lo+j) := fun h => by have := b12 (lo+u) (by omega) (lo+j) (by omega) h; omega
      refine ⟨hr'' k1,hr'' k2,l2wbvKeyDone_mono k3 le_rfl (by omega) hr'' fun z hz => ?_⟩
      rcases hz with ⟨a1,a2⟩|rfl|rfl|⟨a1,a2⟩
      · exact hfr _ (Or.inl a2) (by omega) (by omega)
      · exact hfr _ (Or.inl (by omega)) (by omega) (by omega)
      · exact hfr _ (Or.inl (by omega)) (by omega) (by omega)
      · exact hfr _ (Or.inl (by omega)) (by omega) (by omega)
    obtain rfl : u = j := by omega
    refine ⟨hlq,hlqi,?_⟩
    intro inst' hW' hG' jw' vw' hs'
    have hs'm : Seg mem (dk+15*π (lo+u)) (l2wbColKey D[jw'] vw' ++ [(jw'.val : ℤ),(vw' : ℤ)]) :=
      fun t ht => by
        have hl : t < 15 := by simpa [l2wbColKey,l2wGroupWords] using ht
        rw [← hμlow _ (by omega),← hfr _ (Or.inl (by omega)) (by omega) (by omega)]; exact hs' t ht
    have a13 := hs'm 13 (by simp [l2wbColKey,l2wGroupWords])
    have a14 := hs'm 14 (by simp [l2wbColKey,l2wGroupWords])
    simp [l2wbColKey,l2wGroupWords] at a13 a14
    have ejw : jw' = jw := Fin.ext (by exact_mod_cast a13.symm.trans w13)
    have evw : vw' = vw := by exact_mod_cast a14.symm.trans w14
    subst ejw evw
    obtain ⟨bL'',bR'',hsh'',hbl'',-,-,-,-,-,-,hopp'',hremE'',hanc'',hval''⟩ :=
      frontierL2WBVO_link_done hW' hG' jw' vw' hvw hs'm
    have hinnE' : l2wInner x hp hW' D[jw'].grp = l2wbvInner x hp D[jw'].grp.rem := l2wInner_eq_bv hW' _
    have hbl₀' : L2WBVBlocks x hp cw₀ bL bR := hbl₀
    rw [hcell] at hbl''
    obtain ⟨eL,eR⟩ := l2wbvo_blocks_unique hbl₀' hbl''
    have hraw : l2wbvCellRaw x hp source plan (l2wbvCellAt sh mem dk (π (lo+u))) bL'' bR'' hsh'' = raw₀ :=
      l2wbvo_cellRaw_congr hcell eL.symm eR.symm
    refine ⟨gj u,hq,by rw [hinnE']; exact hqi,by omega,by rw [hinnE']; omega,?_,?_⟩
    · intro t h1 h2
      obtain ⟨c,rfl⟩ : ∃ c : ℕ, t = c := ⟨t.toNat,by omega⟩
      have := (hcopy c (by rw [hinnE'] at h2; omega)).2
      push_cast at this; exact this
    · intro c hc
      have hopp3 : D[jw'].grp.opp = l2wbvoOpp x hp plan (decide (w₀ = 1)) (D[jw'].cols[vw']).2.1 := by
        rw [hside,← hsideEq]; exact hopp''
      have hrem3 : D[jw'].grp.rem = l2wbvoRem x hp plan (decide (w₀ = 1)) (D[jw'].cols[vw']).2.1 := by
        rw [hside,← hsideEq]; exact hremE''
      have hc' : c < l2wbvInner x hp D[jw'].grp.rem := by rw [← hinnE']; exact hc
      rw [(hcopy c hc').1,hμe _ (by omega) (by omega),
        (hTval inst' hW' _ hrank hrk _ hst hopp3 hrem3 hanc'' _ hdeg c hc).2,hval'' c,hraw,hsideEq,hside]
  · -- the bound
    rintro j σ r' hj hσj ⟨μ,rfl,-⟩
    refine ⟨by lp_side [L],?_,by simp [OracleNativeExpressionReads]⟩
    simp [Expr.val,Op.eval,frame,L]; omega
  -- the end
  rintro σ r' ⟨μ,rfl,hI3,hI4,hI5⟩
  rw [hLoopSum]
  have hgX : gj nb = f+X := by simp only [gj]; rw [hXr]
  refine IEnds.setTo (gj nb : ℤ) ⟨by lp_side [L],by simp [Expr.val,frame,L]⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  refine ⟨gj nb,by simp [frame,setLocal,L],by omega,by omega,hL1.trans hI3,fun z hz hn' => ?_,
    fun t a b' => ?_⟩
  · show μ z = mem z
    rw [hI4 z (by rcases hz with h|h <;> [left; right] <;> omega)
      (fun u hu => hn' (lo+u) (by omega) (by omega))]
    exact hF1 z (by rcases hz with h|h <;> [left; right] <;> omega)
  · have := hI5 (t-lo) (by omega)
    rwa [show lo+(t-lo) = t by omega] at this
/-- `frontierL2WBV_outer` from its parts. -/
theorem frontierL2WBV_outer_done : stub_pi% @frontierL2WBV_outer.stmt :=
  fun ps => frontierL2WBV_outer_of ps (frontierL2WBVO_tables_done ps)
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}
set_option maxHeartbeats 8000000 in
theorem l2wbrABody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b a : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (ha : a < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l10 : σ.loc 10 = a)
    (l12 : σ.loc 12 = if decide (2^t ≤ b) then 1 else 0)
    (l23 : σ.loc 23 = ((inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D : ℕ) : ℤ))
    (l24 : σ.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrABody σ r (80*D+70) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D+a*D) D σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepA y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  have hPpos : 0 < 2^t := Nat.two_pow_pos t
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  rw [← hSd] at l6 l23 l29 l30 l31 hlive
  have hW := E.hW
  have hbd := E.hbd
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at hW hbd hin
  have hPS : 2^t ≤ S := by rw [hSd]; nlinarith
  have hS2 : 2*S ≤ 12*H*S := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hSw : ((12*H*S : ℕ) : ℤ) ≤ lim.word := by
    have : 12*H*S ≤ lim.space := by omega
    have : ((12*H*S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    have := E.hsw; omega
  have hw64 := E.hw64
  have hPw : ((2^t : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2^t ≤ 12*H*S)) hSw
  obtain ⟨αb, hαb⟩ : ∃ αb, decide (2^t ≤ a) = αb := ⟨_, rfl⟩
  obtain ⟨βb, hβb⟩ : ∃ βb, decide (2^t ≤ b) = βb := ⟨_, rfl⟩
  rw [hβb] at l12
  unfold l2wbrABody
  refine IEnds.seq 20 (l2wbrFlag_iends (vi := 10) (fl := 14) (lo := 15) (a := a) (Pn := 2^t) l3 l10 ha hPw
    (by omega) (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨f14, f15, hm1, rfl, hl1⟩
  have hf14 : σ1.loc 14 = if αb then 1 else 0 := by rw [f14, ← hαb]; simp
  have hk : ∀ y, y ≠ 14 → y ≠ 15 → σ1.loc y = σ.loc y := hl1
  have e5 : σ1.loc 5 = if right then 1 else 0 := by rw [hk 5 (by omega) (by omega), l5]
  have e12 : σ1.loc 12 = if βb then 1 else 0 := by rw [hk 12 (by omega) (by omega), l12]
  have e3 : σ1.loc 3 = ((2^t : ℕ) : ℤ) := by rw [hk 3 (by omega) (by omega), l3]
  have e4 : σ1.loc 4 = D := by rw [hk 4 (by omega) (by omega), l4]
  have e6 : σ1.loc 6 = (S : ℤ) := by rw [hk 6 (by omega) (by omega), l6]
  have e10 : σ1.loc 10 = a := by rw [hk 10 (by omega) (by omega), l10]
  have e23 : σ1.loc 23 = ((inB+12*h*S+(b%2^t)*2^t*D : ℕ) : ℤ) := by
    rw [hk 23 (by omega) (by omega), l23]
  have e24 : σ1.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ) := by
    rw [hk 24 (by omega) (by omega), l24]
  have e15 : σ1.loc 15 = (((a%2^t) : ℕ) : ℤ) := f15
  refine IEnds.setAtThen' (if (if right then βb else αb) then 1 else 0) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, e5, e12, hf14]; exact l2wbr_nb right αb βb
  refine IEnds.setAtThen' (if (if right then αb else βb) then 1 else 0) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply, e5, e12, hf14]
    cases right <;> cases αb <;> cases βb <;> simp
  refine IEnds.setAtThen' (if (if right then αb else βb) then 1 else 2) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp
  obtain ⟨ib, hib⟩ : ∃ ib, ib = inB+12*h*S+(b%2^t)*2^t*D+(a%2^t)*D := ⟨_, rfl⟩
  have hbl : b % 2^t < 2^t := Nat.mod_lt _ hPpos
  have hal : a % 2^t < 2^t := Nat.mod_lt _ hPpos
  have haddr := fun g δ (hg : g < D) (hδ : δ < 12) =>
    l2wbr_addr_lt (P := 2^t) (D := D) (H := H) (h := h) (bl := b%2^t) (al := a%2^t) (g := g)
      (δ := δ) hh hbl hal hg hδ
  rw [← hSd] at haddr
  have hib0 := haddr 0 0 hD (by norm_num)
  simp only [Nat.zero_mul, Nat.add_zero] at hib0
  generalize hblE : b%2^t = bl at *
  generalize halE : a%2^t = al at *
  have hibz : (ib : ℤ) = ((inB+12*h*S+bl*2^t*D : ℕ) : ℤ) + ((al*D : ℕ) : ℤ) := by
    rw [hib]; push_cast; ring
  have hinz : (inB : ℤ) + 12*(H:ℤ)*(S:ℤ) ≤ outB := by exact_mod_cast hin
  have hib0z : (12:ℤ)*(h:ℤ)*(S:ℤ) + (bl:ℤ)*2^t*(D:ℤ) + (al:ℤ)*(D:ℤ) < 12*(H:ℤ)*(S:ℤ) := by
    exact_mod_cast hib0
  have hSwz : (12:ℤ)*(H:ℤ)*(S:ℤ) ≤ lim.word := by exact_mod_cast hSw
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw' := E.hsw
  have p1 : (0:ℤ) ≤ (al:ℤ)*(D:ℤ) := by positivity
  have p2 : (0:ℤ) ≤ (bl:ℤ)*2^t*(D:ℤ) := by positivity
  have p3 : (0:ℤ) ≤ 12*(h:ℤ)*(S:ℤ) := by positivity
  refine IEnds.setAtThen' (ib : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e23, e15, e4, abs_le]
    refine ⟨by linarith, by linarith, by linarith⟩
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e23, e15, e4]
    rw [hib]; push_cast; ring
  have houtle := l2wbr_out_le (m := 2*2^t) (D := D) (H := H) (h := h) (b := b) (a := a) hh hb ha
  obtain ⟨Ob, hOb⟩ : ∃ Ob, Ob = (h*(2*2^t)+b)*(2*2^t)*D := ⟨_, rfl⟩
  obtain ⟨OH, hOH⟩ : ∃ OH, OH = H*(2*2^t)*(2*2^t)*D := ⟨_, rfl⟩
  obtain ⟨aD, haD⟩ : ∃ aD, aD = a*D := ⟨_, rfl⟩
  rw [← hOb, ← haD, ← hOH] at houtle
  rw [← hOH] at hout
  rw [← hOb] at e24 l24
  have haDz : (a : ℤ) * (D : ℤ) = (aD : ℤ) := by rw [haD]; push_cast; ring
  refine IEnds.setAtThen' ((outB+(Ob+aD) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e24, e10, e4, haDz, abs_le]
    omega
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e24, e10, e4, haDz]
    ring
  refine IEnds.setAtThen' ((((if (if right then αb else βb) then 2 else 0)*S : ℕ)) : ℤ) ?_ ?_
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp [e6] <;> omega
  · simp only [Expr.val, Op.eval, Function.update_apply]
    cases right <;> cases αb <;> cases βb <;> simp [e6]
  have hyi : l2wbrYi right αb βb < 12 := by
    unfold l2wbrYi
    have : (if (if right then αb else βb) = true then 2 else 0) ≤ 2 := by
      cases right <;> cases αb <;> cases βb <;> simp
    omega
  have hSpace : outB+(Ob+aD)+D ≤ lim.space := by omega
  refine (l2wbrGLoop_iends (P := P) (d := d) (outB := outB) (ob := Ob+aD) (ib := ib) (S := S)
    (lo := inB) (hi := inB+12*H*S) (D := D) (oo := if (if right then αb else βb) then 2 else 0)
    (μ0 := μ0) (right := right) (α := αb) (β := βb) (F := l2wbrStep right D t W) rfl
    (by simp [Function.update_apply, e4]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply]) (by simp [Function.update_apply])
    (by simp [Function.update_apply, hk 29 (by omega) (by omega), l29])
    (by simp [Function.update_apply, hk 30 (by omega) (by omega), l30])
    (by simp [Function.update_apply, hk 31 (by omega) (by omega), l31])
    (fun z hz => by show σ1.mem z = _; rw [hm1]; exact hμ z hz)
    (fun j hj => ?_) (fun z h1 h2 => ?_) (fun j hj δ hδ => ?_) (fun j hj hj1 => ?_) hin
    hlive hSpace E.hsw E.hw64).mono ?_ ?_
  · have := l2wbr_step_cell right D t H inB W μ0 hD (by rw [hSd] at hW; exact hW) h b a j hh hb ha hj
    rw [hαb, hβb, ← hSd, hblE, halE, ← hib] at this
    rw [show Ob+aD+j = ((h*(2*2^t)+b)*(2*2^t)+a)*D+j by rw [hOb, haD]; ring]
    exact this
  · have e := hW (z-inB) (by omega)
    rw [show inB+(z-inB) = z by omega] at e
    rw [e]; exact hbd _ (by omega)
  · have := haddr j δ hj hδ
    rw [hib]; omega
  · have := haddr (j-1) (l2wbrYi right αb βb) (by omega) hyi
    rw [hib]; omega
  · simp [Expr.cost]
  · rintro σ' r' ⟨gl, gW⟩
    refine ⟨?_, fun y hy => ?_⟩
    · have gW' := gW
      simp only [] at gW'
      rw [hm1] at gW'
      rw [← haD, ← hOb] at *
      exact gW'
    · have hy' : y ≠ 14 ∧ y ≠ 15 ∧ y ≠ 16 ∧ y ≠ 17 ∧ y ≠ 19 ∧ y ≠ 25 ∧ y ≠ 26 ∧ y ≠ 27 ∧
          y ≠ 11 ∧ (y < 32 ∨ 38 ≤ y) := by unfold l2wbrKeepA at hy; omega
      rw [gl y hy'.2.2.2.2.2.2.2.2.2 hy'.2.2.2.2.2.2.2.2.1]
      simp [Function.update_apply, hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hy'.2.2.2.2.1,
        hy'.2.2.2.2.2.1, hy'.2.2.2.2.2.2.1, hy'.2.2.2.2.2.2.2.1, hk y hy'.1 hy'.2.1]
set_option maxHeartbeats 4000000 in
theorem l2wbrALoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l12 : σ.loc 12 = if decide (2^t ≤ b) then 1 else 0)
    (l23 : σ.loc 23 = ((inB+12*h*(2^t*2^t*D)+(b%2^t)*2^t*D : ℕ) : ℤ))
    (l24 : σ.loc 24 = ((outB+(h*(2*2^t)+b)*(2*2^t)*D : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrALoop σ r ((2*2^t)*(80*D+78)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D) ((2*2^t)*D) σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepB y → σ'.loc y = σ.loc y := by
  have hw64 := E.hw64
  have hPw : ((2*2^t : ℕ) : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 := l2wbr_two_le t H D hD hH
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : ((2*2^t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : 2*2^t ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 10) (k := 7) (outB := outB)
    (ob := (h*(2*2^t)+b)*(2*2^t)*D) (n := 2*2^t) (len := D) (Tb := 80*D+70) (T := (2*2^t)*(80*D+78)+6)
    (F := l2wbrStep right D t W) l2wbrKeepA (by omega) (Or.inl (by omega)) l7 hPw ?_ (le_of_eq (by ring))).mono
    le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kA : ∀ y, y ≠ 10 → (y < 11 ∨ y = 12 ∨ y = 13 ∨ (20 ≤ y ∧ y ≤ 24) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h10 hy => gl y hy h10
    have key := l2wbrABody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := h) (b := b) (a := j) (W := W) (μ0 := μ0)
      E hh hb hj (by rw [kA 3 (by omega) (by omega), l3]) (by rw [kA 4 (by omega) (by omega), l4])
      (by rw [kA 5 (by omega) (by omega), l5]) (by rw [kA 6 (by omega) (by omega), l6]) hc
      (by rw [kA 12 (by omega) (by omega), l12]) (by rw [kA 23 (by omega) (by omega), l23])
      (by rw [kA 24 (by omega) (by omega), l24]) (by rw [kA 29 (by omega) (by omega), l29])
      (by rw [kA 30 (by omega) (by omega), l30]) (by rw [kA 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    exact ⟨hw, hl 10 (by unfold l2wbrKeepA; omega), fun y hy _ => hl y hy⟩
  · rintro σ' r' ⟨gl, gW⟩
    refine ⟨?_, fun y hy => gl y ?_ ?_⟩
    · simpa using gW
    · unfold l2wbrKeepB at hy; unfold l2wbrKeepA; omega
    · unfold l2wbrKeepB at hy; omega
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}
set_option maxHeartbeats 8000000 in
theorem l2wbrBBody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h b : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H) (hb : b < 2*2^t)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h) (l9 : σ.loc 9 = b)
    (l20 : σ.loc 20 = ((inB+12*h*(2^t*2^t*D) : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrBBody σ r ((2*2^t)*(80*D+78)+60) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) ((h*(2*2^t)+b)*(2*2^t)*D) ((2*2^t)*D) σ.mem σ'.mem r r' ∧
      ∀ y, l2wbrKeepC y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  have hPpos : 0 < 2^t := Nat.two_pow_pos t
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  rw [← hSd] at l6 l20 l29 l30 l31 hlive
  have hW := E.hW
  have hbd := E.hbd
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at hW hbd hin
  obtain ⟨m, hm⟩ : ∃ m, m = 2*2^t := ⟨_, rfl⟩
  rw [← hm] at l7 hb
  have hmpos : 0 < m := by omega
  have hPS : 2^t ≤ S := by rw [hSd]; nlinarith
  have hS2 : 2*S ≤ 12*H*S := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hSw : ((12*H*S : ℕ) : ℤ) ≤ lim.word := by
    have : 12*H*S ≤ lim.space := by omega
    have : ((12*H*S : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
    have := E.hsw; omega
  have hw64 := E.hw64
  have hPw : ((2^t : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : 2^t ≤ 12*H*S)) hSw
  obtain ⟨βb, hβb⟩ : ∃ βb, decide (2^t ≤ b) = βb := ⟨_, rfl⟩
  unfold l2wbrBBody
  refine IEnds.seq 20 (l2wbrFlag_iends (vi := 9) (fl := 12) (lo := 13) (a := b) (Pn := 2^t) l3 l9
    (by omega) hPw (by omega) (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨f12, f13, hm1, rfl, hl1⟩
  have hk : ∀ y, y ≠ 12 → y ≠ 13 → σ1.loc y = σ.loc y := hl1
  have e3 : σ1.loc 3 = ((2^t : ℕ) : ℤ) := by rw [hk 3 (by omega) (by omega), l3]
  have e4 : σ1.loc 4 = D := by rw [hk 4 (by omega) (by omega), l4]
  have e1 : σ1.loc 1 = outB := by rw [hk 1 (by omega) (by omega), l1]
  have e7 : σ1.loc 7 = (m : ℤ) := by rw [hk 7 (by omega) (by omega), l7]
  have e8 : σ1.loc 8 = h := by rw [hk 8 (by omega) (by omega), l8]
  have e9 : σ1.loc 9 = b := by rw [hk 9 (by omega) (by omega), l9]
  have e20 : σ1.loc 20 = ((inB+12*h*S : ℕ) : ℤ) := by rw [hk 20 (by omega) (by omega), l20]
  have hbl : b % 2^t < 2^t := Nat.mod_lt _ hPpos
  have hib0 := l2wbr_addr_lt (P := 2^t) (D := D) (H := H) (h := h) (bl := b%2^t) (al := 0) (g := 0)
    (δ := 0) hh hbl hPpos hD (by norm_num)
  rw [← hSd] at hib0
  simp only [Nat.zero_mul, Nat.add_zero] at hib0
  have houtle := l2wbr_out_le (m := m) (D := D) (H := H) (h := h) (b := b) (a := 0) hh hb hmpos
  generalize hblE : b%2^t = bl at *
  have hSwz : (12:ℤ)*(H:ℤ)*(S:ℤ) ≤ lim.word := by exact_mod_cast hSw
  have hib0z : (12:ℤ)*(h:ℤ)*(S:ℤ) + (bl:ℤ)*2^t*(D:ℤ) < 12*(H:ℤ)*(S:ℤ) := by exact_mod_cast hib0
  have p1 : (0:ℤ) ≤ (bl:ℤ)*2^t := by positivity
  have p2 : (0:ℤ) ≤ (bl:ℤ)*2^t*(D:ℤ) := by positivity
  have p3 : (0:ℤ) ≤ 12*(h:ℤ)*(S:ℤ) := by positivity
  have p4 : (bl:ℤ)*2^t ≤ (bl:ℤ)*2^t*(D:ℤ) := by
    have : (1:ℤ) ≤ D := by exact_mod_cast hD
    exact le_mul_of_one_le_right p1 this
  have hinz : (inB : ℤ) + 12*(H:ℤ)*(S:ℤ) ≤ outB := by exact_mod_cast hin
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw' := E.hsw
  have hin0 : (0:ℤ) ≤ inB := by positivity
  refine IEnds.setAtThen' ((inB+12*h*S+bl*2^t*D : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, e20, f13, e3, e4, abs_le, -abs_mul]
    and_intros <;> linarith
  · simp [Expr.val, Op.eval, e20, f13, e3, e4]
  rw [← hm] at hout
  simp only [Nat.zero_mul, Nat.add_zero] at houtle
  have hY3 : ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ)*(D:ℤ) + (D:ℤ) ≤ (H:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) := by
    exact_mod_cast houtle
  have hoz2 : (outB:ℤ) + (H:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) ≤ lim.space := by exact_mod_cast hout
  have hm1z : (1:ℤ) ≤ m := by exact_mod_cast hmpos
  have hD1z : (1:ℤ) ≤ D := by exact_mod_cast hD
  have q0 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ) := by positivity
  have q1 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ)+(b:ℤ) := by positivity
  have q2 : (h:ℤ)*(m:ℤ)+(b:ℤ) ≤ ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ) := le_mul_of_one_le_right q1 hm1z
  have q3 : ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ) ≤ ((h:ℤ)*(m:ℤ)+(b:ℤ))*(m:ℤ)*(D:ℤ) := by
    exact le_mul_of_one_le_right (by positivity) hD1z
  have q4 : (0:ℤ) ≤ (h:ℤ)*(m:ℤ)*(m:ℤ)*(D:ℤ) := by positivity
  have q5 : (h:ℤ)*(m:ℤ) ≤ (h:ℤ)*(m:ℤ)+(b:ℤ) := by omega
  refine IEnds.setAtThen' ((outB+(h*m+b)*m*D : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, Function.update_apply, e1, e8, e7, e9, e4, abs_le, -abs_mul]
    and_intros <;> linarith
  · simp [Expr.val, Op.eval, Function.update_apply, e1, e8, e7, e9, e4]
  refine (l2wbrALoop_iends (P := P) (d := d) (right := right) (t := t) (H := H) (D := D)
    (inB := inB) (outB := outB) (h := h) (b := b) (W := W) (μ0 := μ0) E hh (by omega)
    (by simp [Function.update_apply, e3]) (by simp [Function.update_apply, e4])
    (by simp [Function.update_apply, hk 5 (by omega) (by omega), l5])
    (by simp [Function.update_apply, hk 6 (by omega) (by omega), l6, hSd])
    (by simp [Function.update_apply, e7, hm])
    (by simp [Function.update_apply, f12])
    (by simp [Function.update_apply, hblE, hSd])
    (by simp [Function.update_apply, ← hm])
    (by simp [Function.update_apply, hk 29 (by omega) (by omega), l29, hSd])
    (by simp [Function.update_apply, hk 30 (by omega) (by omega), l30, hSd])
    (by simp [Function.update_apply, hk 31 (by omega) (by omega), l31, hSd])
    (fun z hz => by show σ1.mem z = _; rw [hm1]; exact hμ z hz)
    (by rw [hSd] at hlive; exact hlive)).mono ?_ ?_
  · simp [Expr.cost]
  · rintro σ' r' ⟨gW, gl⟩
    refine ⟨by simpa [hm1] using gW, fun y hy => ?_⟩
    have hy' : y ≠ 12 ∧ y ≠ 13 ∧ y ≠ 23 ∧ y ≠ 24 ∧ l2wbrKeepB y := by
      unfold l2wbrKeepC at hy; unfold l2wbrKeepB; omega
    rw [gl y hy'.2.2.2.2]
    simp [Function.update_apply, hy'.1, hy'.2.1, hy'.2.2.1, hy'.2.2.2.1, hk y hy'.1 hy'.2.1]
set_option maxHeartbeats 4000000 in
theorem l2wbrBLoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H)
    (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h)
    (l20 : σ.loc 20 = ((inB+12*h*(2^t*2^t*D) : ℕ) : ℤ))
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrBLoop σ r ((2*2^t)*((2*2^t)*(80*D+78)+68)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) (h*(2*2^t)*(2*2^t)*D) ((2*2^t)*((2*2^t)*D)) σ.mem σ'.mem
        r r' ∧ ∀ y, l2wbrKeepD y → σ'.loc y = σ.loc y := by
  have hw64 := E.hw64
  have hPw : ((2*2^t : ℕ) : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 := l2wbr_two_le t H D hD hH
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : ((2*2^t : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : 2*2^t ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 9) (k := 7) (outB := outB)
    (ob := h*(2*2^t)*(2*2^t)*D) (n := 2*2^t) (len := (2*2^t)*D)
    (Tb := (2*2^t)*(80*D+78)+60) (T := (2*2^t)*((2*2^t)*(80*D+78)+68)+6)
    (F := l2wbrStep right D t W) l2wbrKeepC (by omega) (Or.inl (by omega)) l7 hPw ?_
    (le_of_eq (by ring))).mono le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kC : ∀ y, y ≠ 9 → (y < 10 ∨ (20 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h9 hy => gl y hy h9
    have key := l2wbrBBody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := h) (b := j) (W := W) (μ0 := μ0)
      E hh hj (by rw [kC 3 (by omega) (by omega), l3]) (by rw [kC 4 (by omega) (by omega), l4])
      (by rw [kC 5 (by omega) (by omega), l5]) (by rw [kC 6 (by omega) (by omega), l6])
      (by rw [kC 7 (by omega) (by omega), l7]) (by rw [kC 1 (by omega) (by omega), l1])
      (by rw [kC 8 (by omega) (by omega), l8]) hc
      (by rw [kC 20 (by omega) (by omega), l20]) (by rw [kC 29 (by omega) (by omega), l29])
      (by rw [kC 30 (by omega) (by omega), l30]) (by rw [kC 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    refine ⟨?_, hl 9 (by unfold l2wbrKeepC; omega), fun y hy _ => hl y hy⟩
    rw [show h*(2*2^t)*(2*2^t)*D + j*((2*2^t)*D) = (h*(2*2^t)+j)*(2*2^t)*D by ring]
    exact hw
  · rintro σ' r' ⟨gl, gW⟩
    exact ⟨gW, fun y hy => gl y (by unfold l2wbrKeepD at hy; unfold l2wbrKeepC; omega)
      (by unfold l2wbrKeepD at hy; omega)⟩
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}
set_option maxHeartbeats 8000000 in
theorem l2wbrHBody_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB h : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0) (hh : h < H)
    (l0 : σ.loc 0 = inB) (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB) (l8 : σ.loc 8 = h)
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrHBody σ r (l2wbrTB D t + 8) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) (h*(2*2^t)*(2*2^t)*D) ((2*2^t)*((2*2^t)*D)) σ.mem σ'.mem
        r r' ∧ ∀ y, l2wbrKeepE y → σ'.loc y = σ.loc y := by
  have hD := E.hD
  have hH := E.hH
  obtain ⟨S, hSd⟩ : ∃ S, S = 2^t*2^t*D := ⟨_, rfl⟩
  have hSpos : 1 ≤ S := by
    have : 1 ≤ 2^t := Nat.one_le_two_pow
    rw [hSd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hin := E.hin
  have hout := E.hout
  rw [← hSd] at l6 l29 l30 l31 hlive hin
  have hhS : h*S + S ≤ H*S := by
    have := Nat.mul_le_mul_right S hh
    rw [Nat.succ_mul] at this; exact this
  have e12 : 12*h*S = 12*(h*S) := by ring
  have e12' : 12*H*S = 12*(H*S) := by ring
  have h1 : 12*h ≤ 12*(h*S) := by nlinarith
  have houtS : outB ≤ lim.space := by
    have : 0 ≤ H*(2*2^t)*(2*2^t)*D := Nat.zero_le _
    omega
  have hinz : (inB : ℤ) + ((12*(H*S) : ℕ) : ℤ) ≤ outB := by
    rw [← e12']; exact_mod_cast hin
  have hoz : (outB : ℤ) ≤ lim.space := by exact_mod_cast houtS
  have hsw := E.hsw
  have hw64 := E.hw64
  have hz : ((12*(h*S) : ℕ) : ℤ) + ((12*S : ℕ) : ℤ) ≤ ((12*(H*S) : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 12*(h*S) + 12*S ≤ 12*(H*S))
  have hz1 : ((12*h : ℕ) : ℤ) ≤ ((12*(h*S) : ℕ) : ℤ) := by exact_mod_cast h1
  unfold l2wbrHBody
  refine IEnds.setAtThen' ((inB+12*h*S : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l0, l8, l6, abs_le, true_and, -abs_mul]
    push_cast at hz hz1 hinz ⊢
    have p1 : (0:ℤ) ≤ (h:ℤ)*(S:ℤ) := by positivity
    have p2 : (0:ℤ) ≤ (inB:ℤ) := by positivity
    have p3 : (0:ℤ) ≤ (S:ℤ) := by positivity
    and_intros <;> linarith
  · simp only [Expr.val, Op.eval, l0, l8, l6]; push_cast; ring
  refine (l2wbrBLoop_iends (P := P) (d := d) (σ := ⟨Function.update σ.loc 20 ((inB+12*h*S : ℕ) : ℤ), σ.mem⟩)
    (right := right) (t := t) (H := H) (D := D)
    (inB := inB) (outB := outB) (h := h) (W := W) (μ0 := μ0) E hh
    (by simp [Function.update_apply, l3]) (by simp [Function.update_apply, l4])
    (by simp [Function.update_apply, l5]) (by simp [Function.update_apply, l6, hSd])
    (by simp [Function.update_apply, l7]) (by simp [Function.update_apply, l1])
    (by simp [Function.update_apply, l8])
    (by simp [Function.update_apply, hSd])
    (by simp [Function.update_apply, l29, hSd]) (by simp [Function.update_apply, l30, hSd])
    (by simp [Function.update_apply, l31, hSd])
    hμ (by rw [hSd] at hlive; exact hlive)).mono ?_ ?_
  · simp [Expr.cost, l2wbrTB]
  · rintro σ' r' ⟨gW, gl⟩
    refine ⟨gW, fun y hy => ?_⟩
    have hy' : y ≠ 20 ∧ l2wbrKeepD y := by unfold l2wbrKeepE at hy; unfold l2wbrKeepD; omega
    rw [gl y hy'.2]
    simp [Function.update_apply, hy'.1]
set_option maxHeartbeats 4000000 in
theorem l2wbrHLoop_iends {σ : State} {r : Set ℤ} {right : Bool} {t H D inB outB : ℕ}
    {W μ0 : ℕ → ℤ} (E : L2StEnv lim t H D inB outB W μ0)
    (l0 : σ.loc 0 = inB) (l2 : σ.loc 2 = H) (l3 : σ.loc 3 = ((2^t : ℕ) : ℤ)) (l4 : σ.loc 4 = D)
    (l5 : σ.loc 5 = if right then 1 else 0)
    (l6 : σ.loc 6 = ((2^t*2^t*D : ℕ) : ℤ)) (l7 : σ.loc 7 = ((2*2^t : ℕ) : ℤ))
    (l1 : σ.loc 1 = outB)
    (l29 : σ.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ)) (l30 : σ.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ))
    (l31 : σ.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ))
    (hμ : ∀ z < outB, σ.mem z = μ0 z)
    (hlive : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z : ℤ) ∈ r) :
    IEnds lim P d l2wbrHLoop σ r (H*(l2wbrTB D t+16)+6) fun σ' r' =>
      WrR outB (l2wbrStep right D t W) 0 (H*((2*2^t)*((2*2^t)*D))) σ.mem σ'.mem r r' ∧
        ∀ y, l2wbrKeepF y → σ'.loc y = σ.loc y := by
  have hHw : (H : ℤ) ≤ lim.word := by
    have hD := E.hD
    have hH := E.hH
    have h1 : H ≤ 12*H*(2^t*2^t*D) := by
      have : 1 ≤ 2^t*2^t*D := by
        have : 1 ≤ 2^t := Nat.one_le_two_pow
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      nlinarith
    have h2 : 12*H*(2^t*2^t*D) ≤ lim.space := by
      have := E.hin; have := E.hout; omega
    have : (H : ℤ) ≤ lim.space := by exact_mod_cast (by omega : H ≤ lim.space)
    have := E.hsw; omega
  refine (l2wbrLoopWr (σ := σ) (r := r) (i := 8) (k := 2) (outB := outB)
    (ob := 0) (n := H) (len := (2*2^t)*((2*2^t)*D)) (Tb := l2wbrTB D t + 8)
    (T := H*(l2wbrTB D t+16)+6) (F := l2wbrStep right D t W) l2wbrKeepE (by omega)
    (Or.inl (by omega)) l2 hHw ?_ (le_of_eq (by ring))).mono le_rfl ?_
  · intro j hj σ' r' hc gl gm hr
    have kE : ∀ y, y ≠ 8 → (y < 9 ∨ (21 ≤ y ∧ y ≤ 22) ∨ (28 ≤ y ∧ y ≤ 31)) →
        σ'.loc y = σ.loc y := fun y h8 hy => gl y hy h8
    have key := l2wbrHBody_iends (P := P) (d := d) (σ := σ') (r := r') (right := right) (t := t)
      (H := H) (D := D) (inB := inB) (outB := outB) (h := j) (W := W) (μ0 := μ0)
      E hj (by rw [kE 0 (by omega) (by omega), l0]) (by rw [kE 3 (by omega) (by omega), l3])
      (by rw [kE 4 (by omega) (by omega), l4]) (by rw [kE 5 (by omega) (by omega), l5])
      (by rw [kE 6 (by omega) (by omega), l6]) (by rw [kE 7 (by omega) (by omega), l7])
      (by rw [kE 1 (by omega) (by omega), l1]) hc
      (by rw [kE 29 (by omega) (by omega), l29])
      (by rw [kE 30 (by omega) (by omega), l30]) (by rw [kE 31 (by omega) (by omega), l31])
      (fun z hz => by rw [gm z (Or.inl (by omega)), hμ z hz])
      (fun z h1 h2 => hr (hlive z h1 h2))
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hl⟩
    refine ⟨?_, hl 8 (by unfold l2wbrKeepE; omega), fun y hy _ => hl y hy⟩
    rw [show 0 + j*((2*2^t)*((2*2^t)*D)) = j*(2*2^t)*(2*2^t)*D by ring]
    exact hw
  · rintro σ' r' ⟨gl, gW⟩
    exact ⟨gW, fun y hy => gl y (by unfold l2wbrKeepF at hy; unfold l2wbrKeepE; omega)
      (by unfold l2wbrKeepF at hy; omega)⟩
end
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
theorem frontierL2WBR_stage_done : stub_pi% @frontierL2WBR_stage.stmt := by
  refine ⟨{ lib := l2wbrStageLib, entry := 0, C := 250, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live right t H D inB outB W hW hlive hbd hin hout hD hdep hsw hw64
  have hb0 : P[base+0]? = some l2wbrStageBody := by
    rw [hInst 0 (by simp [l2wbrStageLib])]; simp [l2wbrStageLib]
  refine IMeets.of_body hb0 ?_
  unfold l2wbrStageBody
  have h4t : (4:ℕ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
  have h4s : (4:ℕ)^(t+1) = (2*2^t)*(2*2^t) := by rw [pow_succ, h4t]; ring
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro _
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
      refine ⟨subset_rfl, fun z _ => rfl, fun i h0 hi => ?_, fun j hj => ?_⟩
      · simp at hi; omega
      · simp at hj
    · intro hc
      exfalso; apply hc
      simp [Cond.Holds, Expr.val, frame]
  · have hlen : 12*H*4^t*D = 12*H*(2^t*2^t*D) := by rw [h4t]; ring
    have hlen2 : H*4^(t+1)*D = H*((2*2^t)*((2*2^t)*D)) := by rw [h4s]; ring
    have hlen3 : H*(2*2^t)*(2*2^t)*D = H*4^(t+1)*D := by rw [h4s]; ring
    rw [hlen] at hW hbd hin
    have hlive' : ∀ z, inB ≤ z → z < inB+12*H*(2^t*2^t*D) → (z:ℤ) ∈ live := by
      intro z h1 h2
      have h4z : (4:ℤ)^t = 2^t*2^t := by rw [← mul_pow]; norm_num
      have h2' : (z:ℤ) < (inB:ℤ) + 12*(H:ℤ)*((2:ℤ)^t*2^t*(D:ℤ)) := by exact_mod_cast h2
      have := hlive ((z:ℤ)-inB) (by omega) (by rw [h4z]; linarith)
      simpa using this
    have E : L2StEnv lim t H D inB outB W mem :=
      ⟨hD, hH, hW, hbd, hin, by omega, hsw, hw64⟩
    have hclk := l2wbr_clock t H D hD hH
    rw [← h4s] at hclk
    have hP1 : 1 ≤ 2^t := Nat.one_le_two_pow
    have hS1 : 1 ≤ 2^t*2^t*D := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hPS : 2^t ≤ 2^t*2^t*D := by
      have h2 : 2^t ≤ 2^t*2^t := Nat.le_mul_of_pos_right _ hP1
      have h3 : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
      omega
    have hPP : 2^t*2^t ≤ 2^t*2^t*D := Nat.le_mul_of_pos_right _ hD
    have hS12 : 9*(2^t*2^t*D) ≤ 12*H*(2^t*2^t*D) := by
      have := Nat.mul_le_mul_right (2^t*2^t*D) (show 9 ≤ 12*H by omega)
      exact this
    have hS2 := l2wbr_two_le t H D hD hH
    have houtS : outB ≤ lim.space := by omega
    have hSw : ((12*H*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.word := by
      have : 12*H*(2^t*2^t*D) ≤ lim.space := by omega
      have : ((12*H*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast this
      omega
    have w1 : ((2^t*2^t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^t*2^t ≤ 12*H*(2^t*2^t*D))) hSw
    have w2 : ((2^t*2^t*D : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2^t*2^t*D ≤ 12*H*(2^t*2^t*D))) hSw
    have w3 : ((2*2^t : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS2) hSw
    have w4 : ((9*(2^t*2^t*D) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS12) hSw
    have hrest : ∀ σ6 : State, σ6.mem = mem → σ6.loc 0 = inB → σ6.loc 1 = outB → σ6.loc 2 = H →
        σ6.loc 3 = ((2^t : ℕ) : ℤ) → σ6.loc 4 = D → σ6.loc 5 = (if right then 1 else 0) →
        σ6.loc 6 = ((2^t*2^t*D : ℕ) : ℤ) → σ6.loc 7 = ((2*2^t : ℕ) : ℤ) →
        σ6.loc 29 = ((3*(2^t*2^t*D) : ℕ) : ℤ) → σ6.loc 30 = ((6*(2^t*2^t*D) : ℕ) : ℤ) →
        σ6.loc 31 = ((9*(2^t*2^t*D) : ℕ) : ℤ) →
        IEnds lim P d (l2wbrHLoop ;; .set 0 (k 0)) σ6 live (H*(l2wbrTB D t+16)+6+2)
          fun σ' r' => live ⊆ r' ∧
            (∀ z, (z < outB ∨ outB+H*4^(t+1)*D ≤ z) → σ'.mem z = mem z) ∧
            oracleLightDenseSpan r' outB (H*4^(t+1)*D) ∧
            ∀ j < H*4^(t+1)*D, σ'.mem (outB+j) = l2wbrStep right D t W j := by
      intro σ6 hm l0 l1 l2 l3 l4 l5 l6 l7 l29 l30 l31
      refine IEnds.seq (H*(l2wbrTB D t+16)+6) (l2wbrHLoop_iends (P := P) (d := d) (σ := σ6)
        (r := live) (right := right) (t := t) (H := H) (D := D) (inB := inB) (outB := outB)
        (W := W) (μ0 := mem) E l0 l2 l3 l4 l5 l6 l7 l1 l29 l30 l31
        (fun z hz => by rw [hm]) hlive') ?_ (by omega)
      rintro σ' r' ⟨gW, gl⟩
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
      refine ⟨gW.2.2.1, fun z hz => ?_, fun i h0 hi => ?_, fun j hj => ?_⟩
      · show σ'.mem z = mem z
        rw [hlen2] at hz
        rw [gW.1 z (by omega), hm]
      · obtain ⟨q, rfl⟩ : ∃ q : ℕ, i = (q:ℤ) := ⟨i.toNat, by omega⟩
        have hq : q < H*4^(t+1)*D := by exact_mod_cast hi
        rw [hlen2] at hq
        have := gW.2.2.2 q hq
        simpa using this
      · rw [hlen2] at hj
        have := gW.2.1 j hj
        simpa using this
    have w1' : (2:ℤ)^t*2^t ≤ lim.word := by exact_mod_cast w1
    have w2' : (2:ℤ)^t*2^t*(D:ℤ) ≤ lim.word := by exact_mod_cast w2
    have w3' : 2*(2:ℤ)^t ≤ lim.word := by exact_mod_cast w3
    have w4' : 9*((2:ℤ)^t*2^t*(D:ℤ)) ≤ lim.word := by exact_mod_cast w4
    have p1 : (0:ℤ) ≤ (2:ℤ)^t*2^t := by positivity
    have p2 : (0:ℤ) ≤ (2:ℤ)^t*2^t*(D:ℤ) := by positivity
    have p3 : (0:ℤ) ≤ (2:ℤ)^t := by positivity
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost]; omega)
    · intro hc
      exfalso
      simp [Cond.Holds, Expr.val, frame] at hc
      omega
    · intro _
      refine IEnds.setAtThen' (((2^t*2^t*D : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame]
      refine IEnds.setAtThen' ((2*2^t : ℕ) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]; ring
      refine IEnds.setAtThen' ((3*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine IEnds.setAtThen' ((6*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine IEnds.setAtThen' ((9*(2^t*2^t*D) : ℕ) : ℤ) ?_ ?_ (reads_reg rfl)
        (by simp [Expr.cost]; omega) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, frame, Function.update_apply, abs_le, -abs_mul]
        and_intros <;> linarith
      · simp [Expr.val, Op.eval, frame, Function.update_apply]
      refine (hrest _ rfl (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
        (by simp [frame, Function.update_apply])).mono ?_ (fun _ _ h => h)
      simp [Expr.cost]
      omega
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
theorem frontierL2WBV_roots_done : stub_pi% @frontierL2WBV_roots.stmt :=
  fun ps => frontierL2WBV_roots_of_done ps frontierL2WBR_copy_done frontierL2WBR_stage_done
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- `frontierL2WBV_cell` from the three parts. -/
theorem frontierL2WBV_cell_done : stub_pi% @frontierL2WBV_cell.stmt :=
  fun ps => frontierL2WBV_cell_of ps (frontierL2WBV_raw_final ps) (frontierL2WBV_roots_done ps) (frontierL2WBV_outer_done ps)
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
set_option maxHeartbeats 16000000 in
/-- (glue) The cell procedure from one bucket and the math parts. -/
theorem frontierL2WBV_cells_of (ps : PlanStage) (hC : Nonempty (L2WBVCell ps)) :
    Nonempty (L2WBVCells ps) := by
  obtain ⟨Cl⟩ := hC
  obtain ⟨sp,kp,hsp⟩ := frontierL2WBV_space_done ps.pairC
  obtain ⟨s1,k1,h1⟩ := Cl.scratch_poly
  refine ⟨{
    lib := l2wbvCellsLib Cl
    entry := 0
    C := 2*Cl.C+200
    depth := Cl.depth+1
    scratch := fun pars => 3*polyBound sp kp pars*(Cl.scratch pars+1)+8
    scratch_poly := ?_
    word := Cl.word
    word_poly := Cl.word_poly
    spec := ?_ }⟩
  · refine ⟨sp+s1+4,kp+k1,fun pars => ?_⟩
    show 3*polyBound sp kp pars*(Cl.scratch pars+1)+8 ≤ _
    have e1 := l2wbv_polyBound_mul sp kp s1 k1 pars
    have e2 := h2Q_polyBound_succ (sp+s1) (kp+k1) pars
    have e3 := h2Q_polyBound_succ (sp+s1+1) (kp+k1) pars
    have e4 := h2Q_polyBound_succ (sp+s1+2) (kp+k1) pars
    have e5 := h2Q_polyBound_succ (sp+s1+3) (kp+k1) pars
    have p1 := l2wbv_polyBound_pos sp kp pars
    have p2 := l2wbv_polyBound_pos s1 k1 pars
    have hS := h1 pars
    have : polyBound sp kp pars*(Cl.scratch pars+1) ≤ polyBound sp kp pars*(2*polyBound s1 k1 pars) :=
      Nat.mul_le_mul_left _ (by omega)
    have : 1 ≤ polyBound sp kp pars*polyBound s1 k1 pars := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : polyBound sp kp pars*(2*polyBound s1 k1 pars) = 2*(polyBound sp kp pars*polyBound s1 k1 pars) := by ring
    nlinarith
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e₀ d₁ f₁ pg fp rt e₁ so e D hLaid hLay hOut
    hPlan hfe hDir hPre hf1pg hfprt hRes hSortAll hDep hSp hsw hWd
  obtain ⟨hb0,hIC⟩ := l2wbvCellsLib_installed Cl hInst
  have hDir' := hDir
  obtain ⟨m,dk,rk,hSeg,hSpd,hed1,hd1f1,hedk,hdkf,-,-,-,-,-,-,-⟩ := hDir'
  obtain ⟨ns,ord,sb,π,bd,hB⟩ := hSortAll m dk rk hSeg
  have hB' := hB
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,-,-⟩ := hB'
  have hRes' := hRes
  obtain ⟨r1,r2,-,-,-⟩ := hRes'
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hm1 : mem (d₁+1) = (m : ℤ) := by simpa using hSeg 1 (by simp)
  have hl1 : ((d₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpd 1 (by norm_num) (by norm_num); push_cast; exact this
  have hl1' : (d₁ : ℤ)+1 ∈ live := by exact_mod_cast hl1
  have hmso : mem so = (e : ℤ) := by simpa using b1 0 (by simp)
  have hmso1 : mem (so+1) = (ns : ℤ) := by simpa using b1 1 (by simp)
  have hlso : ((so : ℕ) : ℤ) ∈ live := by simpa using b2 0 (by norm_num) (by norm_num)
  have hlso1 : ((so+1 : ℕ) : ℤ) ∈ live := by
    have := b2 1 (by norm_num) (by norm_num); push_cast; exact this
  have hnsm : ns ≤ m := by have := l2wbv_bd_ge b16 (le_refl ns); omega
  have hbm : ∀ j ≤ ns, bd j ≤ m := fun j hj => by rw [← b15]; exact l2wbv_bd_mono b16 hj le_rfl
  -- names
  have hPoly := hsp x hp hn source plan mem live e₀ d₁ f₁ m dk rk D hLaid.1.2.2.1 hOut hDir hSeg
  have hPerm := l2wbv_sum_perm_le (l2wbvInnerAt x hp mem dk) (fun t ht => (b11 t ht).2) b12
  have hSp' : e+(3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8) ≤ lim.space := hSp
  have hPoly' : m+∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) i ≤ polyBound sp kp (foldedScratchOracleTask.pars x) := hPoly
  have hroom : 2*m+(∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t))+ns*(Cl.scratch (foldedScratchOracleTask.pars x))+2 ≤ 3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8 := by
    have : ns*(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ polyBound sp kp (foldedScratchOracleTask.pars x)*(Cl.scratch (foldedScratchOracleTask.pars x)) := Nat.mul_le_mul_right _ (by omega)
    have : polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1) = polyBound sp kp (foldedScratchOracleTask.pars x)*(Cl.scratch (foldedScratchOracleTask.pars x))+polyBound sp kp (foldedScratchOracleTask.pars x) := by ring
    have : 3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1) = 3*(polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)) := by ring
    omega
  have hWC : (Cl.word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := hWd
  have hDep' : d+(Cl.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hinnerμ : ∀ μ : ℕ → ℤ, (∀ z < e, μ z = mem z) → ∀ i < m, l2wbvInnerAt x hp μ dk i = (l2wbvInnerAt x hp mem dk) i :=
    fun μ hμ i hi => by
      simp only [l2wbvInnerAt]; rw [hμ _ (by omega)]
  -- the loop
  let L : ℕ → ℕ → List ℤ := fun g j => [(r : ℤ),(gh.lay : ℤ),
    ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ),(rt : ℤ),(so : ℤ),(pg : ℤ),
    (e : ℤ),(g : ℤ),(j : ℤ)]
  let I : ℕ → State → Set ℤ → Prop := fun j σ r' => ∃ (g : ℕ) (μ : ℕ → ℤ),
    σ = ⟨frame (L g j),μ⟩ ∧ L2WBVLoopInv x hp hn source plan D mem live dk m e (Cl.scratch (foldedScratchOracleTask.pars x)) π bd j g μ r'
  let b : ℕ → ℕ := fun j => 12+Cl.C*(l2wbvCellWork x hp+
    ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), ((l2wbvInnerAt x hp mem dk) (π t)+1))
  have hcost : (M (v 5 +' k 1)).cost = 4 := by simp [Expr.cost]
  have hFor : IEnds lim P d (Stmt.for 9 (M (v 5 +' k 1))
      (.call (base+1+Cl.entry) [v 0, v 1, v 2, v 3, v 4, v 5, v 9, v 7, v 8, v 6] 8))
      ⟨frame [(r : ℤ),(gh.lay : ℤ),((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),
        (d₁ : ℤ),(rt : ℤ),(so : ℤ),(pg : ℤ),(e : ℤ),((e+2*m : ℕ) : ℤ)],mem⟩ live
      ((∑ j ∈ Finset.range ns, ((M (v 5 +' k 1)).cost+b j+7))+(M (v 5 +' k 1)).cost+5) (I ns) := by
    refine IEnds.forVar I ns b ?_ ?_ (fun σ r' _ h => h) ?_ (by push_cast; omega) le_rfl
    · -- start
      refine ⟨e+2*m,mem,?_,le_rfl,by simp,le_rfl,fun z _ => rfl,fun t ht => by simp [b14] at ht⟩
      simp only [L]
      rw [update_frame_setLocal]; simp [setLocal]
    · -- a round
      rintro j σ r' hj hσj ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
      have hμe : ∀ z < e, μ z = mem z := fun z hz => hI4 z (Or.inl hz)
      have hbj := b16 j hj
      have hbj1 := hbm (j+1) (by omega)
      have hsumle : ∑ t ∈ Finset.range (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) ≤ ∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hbj1)
      have hsplit : ∑ t ∈ Finset.range (bd j), (l2wbvInnerAt x hp mem dk) (π t)+∑ t ∈ Finset.Ico (bd j) (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) =
          ∑ t ∈ Finset.range (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) := Finset.sum_range_add_sum_Ico _ hbj.le
      have hIcoμ : ∀ F : ℕ → ℕ, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), F (l2wbvInnerAt x hp μ dk (π t)) =
          ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), F ((l2wbvInnerAt x hp mem dk) (π t)) := fun F =>
        Finset.sum_congr rfl fun t ht => by
          obtain ⟨a1,a2⟩ := Finset.mem_Ico.mp ht
          rw [hinnerμ μ hμe _ (b11 t (by omega)).2]
      have hIcoE : ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), l2wbvInnerAt x hp μ dk (π t) =
          ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), (l2wbvInnerAt x hp mem dk) (π t) := hIcoμ id
      have hjS : j*(Cl.scratch (foldedScratchOracleTask.pars x))+(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ ns*(Cl.scratch (foldedScratchOracleTask.pars x)) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hLaidμ := frontierL2Bd_laidTransport hLaid (fun z hz => hμe z (by omega)) hI3
      have hPlanμ := l2wPlanAt_transport hPlan (fun z hz => hμe z (by omega)) hI3
      have hDirμ := l2wbDirAt_transport hDir (fun z hz => hμe z (by omega)) hI3
      have hSegμ : Seg μ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] := fun t ht => by
        have : t < 4 := by simpa using ht
        rw [hμe _ (by omega)]; exact hSeg t ht
      have hResμ := l2wbvResAt_transport hRes (fun z hz => hμe z (by omega)) hI3
      have hBμ := l2wbvBuckets_transport hB (by omega) hμe hI3
      have hPreμ := l2wbvPreAt_transport hPre (fun z hz => hμe z (by omega)) hI3
      have hCell := Cl.spec (base+1) P hIC lim (d+1) x hp hn source plan gh μ r' r fr e₀ d₁ f₁ pg fp rt e₁ so e
        m dk rk ns ord sb j e g π bd D hLaidμ hLay hOut hPlanμ hfe hDirμ hSegμ hPreμ hf1pg hfprt hResμ hBμ hj
        le_rfl hI1
        (by omega) (by rw [hIcoE]; omega) hsw hWC
      refine IEnds.callTo (l := L g j) hCell ⟨?_,?_⟩ ?_ hd ?_ ?_
      · intro y hy
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [L]
      · simp [Expr.val,frame,L]
      · intro y hy
        simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
      · simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,b]
        rw [hIcoμ (fun a => a+1)]; omega
      rintro ret μ' r'' ⟨g',rfl,hgg',hg'le,hL',hF',hDone⟩
      rw [hIcoE] at hg'le
      refine ⟨by simp [frame,L,setLocal],g',μ',?_,?_⟩
      · simp only [L]
        rw [update_frame_setLocal]; simp [setLocal]
      have hslot : ∀ z, z < e+2*m → (∀ t, bd j ≤ t → t < bd (j+1) → z ≠ e+2*π t ∧ z ≠ e+2*π t+1) →
          μ' z = μ z := fun z hz hn' => hF' z (Or.inl (by omega)) hn'
      have hj1S : (j+1)*(Cl.scratch (foldedScratchOracleTask.pars x)) = j*(Cl.scratch (foldedScratchOracleTask.pars x))+(Cl.scratch (foldedScratchOracleTask.pars x)) := by ring
      refine ⟨by omega,by omega,hI3.trans hL',fun z hz => ?_,fun t ht => ?_⟩
      · rcases hz with hz|hz
        · rw [hF' z (Or.inl (by omega)) (fun t a b' => ⟨by omega,by omega⟩)]; exact hI4 z (Or.inl hz)
        · rw [hF' z (Or.inr hz) (fun t a b' => ⟨by have := (b11 t (by omega)).2; omega,
            by have := (b11 t (by omega)).2; omega⟩)]
          exact hI4 z (Or.inr (by omega))
      rcases Nat.lt_or_ge t (bd j) with htj|htj
      · -- an old key
        obtain ⟨c1,c2,c3⟩ := hI5 t htj
        have hπt := (b11 t (by omega)).2
        have hne : ∀ t', bd j ≤ t' → t' < bd (j+1) → π t' ≠ π t := fun t' a b' h =>
          absurd (b12 t' (by omega) t (by omega) h) (by omega)
        refine ⟨hL' c1,hL' c2,l2wbvKeyDone_mono c3 le_rfl (by omega) hL' fun z hz => ?_⟩
        rcases hz with ⟨a1,a2⟩|rfl|rfl|⟨a1,a2⟩
        · exact hF' z (Or.inl a2) fun t' a b' => ⟨by have := (b11 t' (by omega)).2; omega,
            by have := (b11 t' (by omega)).2; omega⟩
        · exact hF' _ (Or.inl (by omega)) fun t' a b' => ⟨by have := hne t' a b'; omega,by omega⟩
        · exact hF' _ (Or.inl (by omega)) fun t' a b' => ⟨by omega,by have := hne t' a b'; omega⟩
        · have : dk+15*π t+15 ≤ dk+15*m := by omega
          exact hF' z (Or.inl (by omega)) fun t' a b' => ⟨by omega,by omega⟩
      · -- a new key
        obtain ⟨c1,c2,c3⟩ := hDone t htj ht
        exact ⟨c1,c2,l2wbvKeyDone_mono c3 hI1 le_rfl le_rfl fun z _ => rfl⟩
    · -- the bound
      rintro j σ r' hj hσj ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
      have hμ : μ (so+1) = (ns : ℤ) := by rw [hI4 _ (Or.inl (by omega))]; exact hmso1
      refine ⟨?_,?_,?_⟩
      · lp_side [L,hμ]
      · simp [Expr.val,Op.eval,frame,L,hμ]
      · simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,L]
        exact hI3 hlso1
  -- the clock of the loop
  have hBuckets := l2wbv_sum_buckets (fun t => (l2wbvInnerAt x hp mem dk) (π t)+1) b14 b16 (le_refl ns)
  rw [b15] at hBuckets
  have hMass := frontierL2WBV_mass_done hOut hDir hSeg
  have hCount := frontierL2WBV_count_done ps hLaid hOut hDir hSeg hB
  have hMassP := l2wbv_sum_perm_le (fun i => (l2wbvInnerAt x hp mem dk) i+1) (fun t ht => (b11 t ht).2) b12
  have hmW : m ≤ ∑ i ∈ Finset.range m, (l2wbvInnerAt x hp mem dk i+1) := by
    rw [Finset.sum_add_distrib]; simp
  have hBw := l2wBankWork_cells x hp plan
  have hcw : ns*l2wbvCellWork x hp ≤ l2wBankWork x hp plan := by
    rw [hBw]; exact Nat.mul_le_mul_right _ hCount
  have hLoopT : (∑ j ∈ Finset.range ns, ((M (v 5 +' k 1)).cost+b j+7))+(M (v 5 +' k 1)).cost+5+60 ≤
      (2*Cl.C+200)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1) := by
    rw [hcost]
    have e1 : ∑ j ∈ Finset.range ns, (4+b j+7) = ns*23+Cl.C*(ns*l2wbvCellWork x hp+
        ∑ j ∈ Finset.range ns, ∑ t ∈ Finset.Ico (bd j) (bd (j+1)), ((l2wbvInnerAt x hp mem dk) (π t)+1)) := by
      have gen : ∀ (X : ℕ → ℕ) (n : ℕ), ∑ j ∈ Finset.range n, (4+(12+Cl.C*(l2wbvCellWork x hp+X j))+7) =
          n*23+Cl.C*(n*l2wbvCellWork x hp+∑ j ∈ Finset.range n, X j) := by
        intro X n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih]; ring
      exact gen _ ns
    rw [e1,hBuckets]
    set W := (D.map l2wPanelWork).sum
    set Bw := l2wBankWork x hp plan
    have hX : ∑ t ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) (π t)+1) ≤ 2*W := by
      have : ∑ i ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) i+1) ≤ 2*W := hMass
      exact hMassP.trans this
    have hY : Cl.C*(ns*l2wbvCellWork x hp+∑ t ∈ Finset.range m, ((l2wbvInnerAt x hp mem dk) (π t)+1)) ≤ Cl.C*(Bw+2*W) :=
      Nat.mul_le_mul_left _ (by omega)
    have hZ : (2*Cl.C+200)*(Bw+W+1) = Cl.C*(Bw+2*W)+(Cl.C*Bw+2*Cl.C+200*Bw+200*W+200) := by ring
    have : ns ≤ 2*W := by have : m ≤ 2*W := hmW.trans hMass; omega
    omega
  -- the body
  refine IMeets.of_body hb0 ?_
  unfold l2wbvCellsBody
  refine IEnds.setToThen (e : ℤ) ⟨by lp_side [hmso],by simp [Expr.val,frame,hmso]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,frame,hlso]) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen ((e+2*m : ℕ) : ℤ) ⟨by lp_side [setLocal,hm1],
      by simp [Expr.val,Op.eval,frame,setLocal,hm1]⟩
    (by simp [OracleNativeExpressionReads,Expr.val,Op.eval,frame,setLocal,hl1'])
    (by simp [Expr.cost]; omega) ?_
  simp only [setLocal]
  refine IEnds.seq _ hFor ?_ (by simp only [Expr.cost] at hLoopT ⊢; omega)
  rintro σ r' ⟨g,μ,rfl,hI1,hI2,hI3,hI4,hI5⟩
  have hsumle : ∑ t ∈ Finset.range (bd ns), (l2wbvInnerAt x hp mem dk) (π t) ≤ ∑ t ∈ Finset.range m, (l2wbvInnerAt x hp mem dk) (π t) := by
    rw [b15]
  have hgle : g+2 ≤ e+(3*polyBound sp kp (foldedScratchOracleTask.pars x)*((Cl.scratch (foldedScratchOracleTask.pars x))+1)+8) := by
    have : ns*(Cl.scratch (foldedScratchOracleTask.pars x)) ≤ ns*(Cl.scratch (foldedScratchOracleTask.pars x)) := le_rfl
    omega
  have hgsp : g+2 ≤ lim.space := by omega
  refine IEnds.storeToThen g ((g+2 : ℕ) : ℤ) ⟨⟨by lp_side [L],by simp [Expr.val,frame,L]⟩,
      ⟨by lp_side [L],by simp [Expr.val,Op.eval,frame,L]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  refine IEnds.storeToThen (g+1) (e : ℤ) ⟨⟨by lp_side [L],by simp [Expr.val,Op.eval,frame,L]⟩,
      ⟨by lp_side [L],by simp [Expr.val,frame,L]⟩,by omega⟩
    (by simp [OracleNativeExpressionReads]) (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  refine IEnds.setTo (g : ℤ) ⟨by lp_side [L],by simp [Expr.val,frame,L]⟩
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost] at hLoopT ⊢; omega) ?_
  set μf := Function.update (Function.update μ g ((g+2 : ℕ) : ℤ)) (g+1) (e : ℤ) with hμfd
  have hμf : ∀ z, z ≠ g → z ≠ g+1 → μf z = μ z := fun z a1 a2 => by
    rw [hμfd,Function.update_of_ne a2,Function.update_of_ne a1]
  have hlf : ∀ z ∈ r', z ∈ insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r') := fun z hz =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)
  refine ⟨g,g+2,by simp [frame,setLocal,L],by omega,by omega,
    fun z hz => hlf z (hI3 hz),fun z hz => ?_,fun m' dk' rk' hs => ?_⟩
  · show μf z = mem z
    rw [hμf z (by omega) (by omega)]; exact hI4 z (by omega)
  -- the vectors
  have em : (m' : ℤ) = m := by
    have a := hs 1 (by simp); have b' := hSeg 1 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b'; rw [← a,← b']
  have edk : (dk' : ℤ) = dk := by
    have a := hs 2 (by simp); have b' := hSeg 2 (by simp)
    simp only [List.getElem_cons_succ,List.getElem_cons_zero] at a b'; rw [← a,← b']
  have em' : m = m' := by exact_mod_cast em.symm
  have edk' : dk = dk' := by exact_mod_cast edk.symm
  subst em' edk'
  have hg2 : μf g = ((g+2 : ℕ) : ℤ) := by
    rw [hμfd,Function.update_of_ne (by omega)]; simp
  have hg1 : μf (g+1) = (e : ℤ) := by rw [hμfd]; simp
  refine ⟨e,?_,?_,by omega,by omega,le_rfl,by omega,?_,?_⟩
  · intro t ht
    simp only [List.length_cons,List.length_nil] at ht
    match t,ht with
    | 0,_ => simpa using hg2
    | 1,_ => simpa using hg1
  · intro t h1 h2
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl|rfl
    · simp
    · simp
  · intro t h1 h2
    obtain ⟨a,ha⟩ : ∃ a : ℕ, t = a := ⟨t.toNat,by omega⟩
    subst ha
    have ha : a < 2*m := by omega
    obtain ⟨u,hu,hπu⟩ := l2wbv_perm_surj (fun t ht => (b11 t ht).2) b12 (a/2) (by omega)
    obtain ⟨c1,c2,-⟩ := hI5 u (by rw [b15]; exact hu)
    rcases Nat.even_or_odd a with ⟨w,hw⟩|⟨w,hw⟩
    · have : e+2*π u = e+a := by omega
      rw [this] at c1; push_cast at c1; exact hlf _ c1
    · have : e+2*π u+1 = e+a := by omega
      rw [this] at c2; push_cast at c2; exact hlf _ c2
  · intro inst hW hG i hi jw vw hsk
    obtain ⟨u,hu,hπu⟩ := l2wbv_perm_surj (fun t ht => (b11 t ht).2) b12 i hi
    obtain ⟨-,-,c3⟩ := hI5 u (by rw [b15]; exact hu)
    rw [hπu] at c3
    have c4 := l2wbvKeyDone_mono (μ' := μf) (live' := insert ((g+1 : ℕ) : ℤ) (insert (g : ℤ) r'))
      (lo' := e) (hi' := g+2) c3 (by omega) (by omega) (fun z hz => hlf z hz) (fun z hz => by
        apply hμf z <;> rcases hz with ⟨a1,a2⟩|rfl|rfl|⟨a1,a2⟩ <;> omega)
    obtain ⟨q,a1,a2,a3,a4,a5,a6⟩ := c4 inst hW hG jw vw hsk
    exact ⟨q,a1,a2,a3,a4,a5,a6⟩
theorem frontierL2WBV_cells_done : stub_pi% @frontierL2WBV_cells.stmt :=
  fun ps => frontierL2WBV_cells_of ps (frontierL2WBV_cell_done ps)
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
set_option maxHeartbeats 16000000 in
theorem frontierL2WBK_vec_of (ps : PlanStage) (hQ : Nonempty (L2WBVPre ps)) (hR : Nonempty (L2WBVRes ps))
    (hS : Nonempty (L2WBVSort ps)) (hC : Nonempty (L2WBVCells ps)) : Nonempty (L2WBVec ps) := by
  obtain ⟨Q⟩ := hQ
  obtain ⟨R⟩ := hR
  obtain ⟨S⟩ := hS
  obtain ⟨Cl⟩ := hC
  obtain ⟨Cp,hCp⟩ := frontierL2WBV_preFits_done ps
  obtain ⟨s0,k0,h0⟩ := Q.scratch_poly
  obtain ⟨s1,k1,h1⟩ := R.scratch_poly
  obtain ⟨s2,k2,h2⟩ := S.scratch_poly
  obtain ⟨s3,k3,h3⟩ := Cl.scratch_poly
  obtain ⟨w0,l0,g0⟩ := Q.word_poly
  obtain ⟨w1,l1,g1⟩ := R.word_poly
  obtain ⟨w2,l2,g2⟩ := S.word_poly
  obtain ⟨w3,l3,g3⟩ := Cl.word_poly
  refine ⟨{
    lib := l2wbvLib Q R S Cl
    entry := 0
    C := Q.C*(Cp+1)+R.C+S.C+Cl.C+60
    depth := fun pars => Q.depth pars+R.depth+S.depth+Cl.depth+1
    depth_poly := ?_
    scratch := fun pars => Q.scratch pars+R.scratch pars+S.scratch pars+Cl.scratch pars
    scratch_poly := ?_
    word := fun pars => Q.word pars+R.word pars+S.word pars+Cl.word pars
    word_poly := ?_
    spec := ?_ }⟩
  · obtain ⟨sd,kd,hdp⟩ := Q.depth_poly
    refine ⟨sd+R.depth+S.depth+Cl.depth+1+1,kd,fun pars => ?_⟩
    show Q.depth pars+R.depth+S.depth+Cl.depth+1 ≤ _
    have a0 := polyBound_mono (show sd ≤ sd+R.depth+S.depth+Cl.depth by omega) (le_refl kd) pars
    have a1 := h2Q_polyBound_ge (sd+R.depth+S.depth+Cl.depth) kd pars
    have e1 := h2Q_polyBound_succ (sd+R.depth+S.depth+Cl.depth) kd pars
    have e2 := h2Q_polyBound_succ (sd+R.depth+S.depth+Cl.depth+1) kd pars
    have := hdp pars
    omega
  · refine ⟨s0+s1+s2+s3+1+1,k0+k1+k2+k3,fun pars => ?_⟩
    show Q.scratch pars+R.scratch pars+S.scratch pars+Cl.scratch pars ≤ _
    have a0 := polyBound_mono (show s0 ≤ s0+s1+s2+s3 by omega) (show k0 ≤ k0+k1+k2+k3 by omega) pars
    have a1 := polyBound_mono (show s1 ≤ s0+s1+s2+s3 by omega) (show k1 ≤ k0+k1+k2+k3 by omega) pars
    have a2 := polyBound_mono (show s2 ≤ s0+s1+s2+s3 by omega) (show k2 ≤ k0+k1+k2+k3 by omega) pars
    have a3 := polyBound_mono (show s3 ≤ s0+s1+s2+s3 by omega) (show k3 ≤ k0+k1+k2+k3 by omega) pars
    have e1 := h2Q_polyBound_succ (s0+s1+s2+s3) (k0+k1+k2+k3) pars
    have e2 := h2Q_polyBound_succ (s0+s1+s2+s3+1) (k0+k1+k2+k3) pars
    have := h0 pars; have := h1 pars; have := h2 pars; have := h3 pars
    omega
  · refine ⟨w0+w1+w2+w3+1+1,l0+l1+l2+l3,fun pars => ?_⟩
    show Q.word pars+R.word pars+S.word pars+Cl.word pars ≤ _
    have a0 := polyBound_mono (show w0 ≤ w0+w1+w2+w3 by omega) (show l0 ≤ l0+l1+l2+l3 by omega) pars
    have a1 := polyBound_mono (show w1 ≤ w0+w1+w2+w3 by omega) (show l1 ≤ l0+l1+l2+l3 by omega) pars
    have a2 := polyBound_mono (show w2 ≤ w0+w1+w2+w3 by omega) (show l2 ≤ l0+l1+l2+l3 by omega) pars
    have a3 := polyBound_mono (show w3 ≤ w0+w1+w2+w3 by omega) (show l3 ≤ l0+l1+l2+l3 by omega) pars
    have e1 := h2Q_polyBound_succ (w0+w1+w2+w3) (l0+l1+l2+l3) pars
    have e2 := h2Q_polyBound_succ (w0+w1+w2+w3+1) (l0+l1+l2+l3) pars
    have := g0 pars; have := g1 pars; have := g2 pars; have := g3 pars
    omega
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr e d₁ f₁ D hLaid hLay hOut hPlan hfe
    hDirAt hDep hSp hsw hWd
  obtain ⟨hb0,hIQ,hIR,hIS,hIC⟩ := l2wbvLib_installed Q R S Cl hInst
  obtain ⟨hWQ,hWR,hWS,hWC⟩ := l2wbv_word_split _ _ _ _ _ hWd
  have hSp' : f₁+(Q.scratch (foldedScratchOracleTask.pars x)+R.scratch (foldedScratchOracleTask.pars x)+
      S.scratch (foldedScratchOracleTask.pars x)+Cl.scratch (foldedScratchOracleTask.pars x)) ≤ lim.space := hSp
  have hDep' : d+(Q.depth (foldedScratchOracleTask.pars x)+R.depth+S.depth+Cl.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hFits := hCp x hp hn plan hLaid.1.2.2.1
  have hTX : (Q.C*(Cp+1)+R.C+S.C+Cl.C+60)*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+
      l2wEnvB (foldedScratchOracleTask.pars x)+1) =
      Q.C*(Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
      R.C*(l2wEnvB (foldedScratchOracleTask.pars x)+1)+S.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      Cl.C*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+1)+
      (Q.C*(Cp+1)*(D.map l2wPanelWork).sum+R.C*l2wBankWork x hp plan+R.C*(D.map l2wPanelWork).sum+
        S.C*l2wEnvB (foldedScratchOracleTask.pars x)+Cl.C*l2wEnvB (foldedScratchOracleTask.pars x)+
        60*(l2wBankWork x hp plan+(D.map l2wPanelWork).sum+l2wEnvB (foldedScratchOracleTask.pars x)+1)) := by
    ring
  have hEU : h2EnvU (foldedScratchOracleTask.pars x) ≤ l2wEnvB (foldedScratchOracleTask.pars x) := by
    unfold l2wEnvB; omega
  have hEC : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2wEnvB (foldedScratchOracleTask.pars x) := by
    unfold l2wEnvB; exact Nat.le_add_left _ _
  have hRT : R.C*(h2EnvU (foldedScratchOracleTask.pars x)+1) ≤
      R.C*(l2wEnvB (foldedScratchOracleTask.pars x)+1) := Nat.mul_le_mul_left _ (by omega)
  have hQT : Q.C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1) ≤
      Q.C*(Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) := by
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    have : (Cp+1)*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) =
        Cp*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1)+
        (l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) := by ring
    have : Cp*(l2wBankWork x hp plan+h2EnvU (foldedScratchOracleTask.pars x)+1) ≤
        Cp*(l2wBankWork x hp plan+l2wEnvB (foldedScratchOracleTask.pars x)+1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hDirAt' := hDirAt
  obtain ⟨m,dk,rk,hSeg1,hSp1,hed1,hd1f1,-⟩ := hDirAt'
  have hm0 : mem d₁ = (f₁ : ℤ) := by simpa using hSeg1 0 (by simp)
  have hl0 : ((d₁ : ℕ) : ℤ) ∈ live := by simpa using hSp1 0 (by norm_num) (by norm_num)
  obtain ⟨tab0,-,-,hrt0,htf0,-⟩ := id hPlan
  have hlayr : gh.lay+11 ≤ f₁ := by omega
  -- prelude
  have hPre := Q.spec (base+1) P hIQ lim (d+1) x hp source plan gh mem live f₁
    hLaid hlayr (by omega) (by omega) hsw hWQ
  refine IMeets.of_body hb0 ?_
  unfold l2wbvBody
  refine IEnds.callToThen (l := [(r : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ),(d₁ : ℤ)]) hPre ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [hm0]
  · simp [Expr.val,frame,hm0]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,hl0]
  rintro ret₀ μ₀ live₀ ⟨pg,fp,rfl,hf1pg,hf1fp,hfp,hL0,hF0,hPreAt⟩
  have hk0 : ∀ z < f₁, μ₀ z = mem z := fun z hz => hF0 z hz
  have hDir0 := l2wbDirAt_transport hDirAt hk0 hL0
  have hPlan0 := l2wPlanAt_transport hPlan (fun z hz => hk0 z (by omega)) hL0
  have hLaid0 := frontierL2Bd_laidTransport hLaid (fun z hz => hk0 z (by omega)) hL0
  have hPreAt' := hPreAt
  obtain ⟨pg1,pg2,pg3,hpgs,hpgsp,hpgf,-⟩ := hPreAt'
  have hmpg : μ₀ pg = (fp : ℤ) := by simpa using hpgs 0 (by simp)
  have hlpg : ((pg : ℕ) : ℤ) ∈ live₀ := by simpa using hpgsp 0 (by norm_num) (by norm_num)
  -- res
  have hRes := R.spec (base+1+(Q.lib (base+1)).length) P hIR lim (d+1) x hp source plan gh μ₀ live₀ fp
    hLaid0 (by omega) (by omega) (by omega) hsw hWR
  refine IEnds.callToThen hRes ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> lp_side [setLocal,hmpg]
  · simp [Expr.val,frame,setLocal,hmpg]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlpg]
  rintro ret₁ μ₁ live₁ ⟨rt,e₁,rfl,hfpe1,he1,hL1,hF1,hResAt⟩
  have hk1 : ∀ z < fp, μ₁ z = μ₀ z := fun z hz => hF1 z (Or.inl hz)
  have hk10 : ∀ z < f₁, μ₁ z = mem z := fun z hz => by rw [hk1 z (by omega)]; exact hk0 z hz
  have hDir1 := l2wbDirAt_transport hDirAt hk10 (hL0.trans hL1)
  have hPlan1 := l2wPlanAt_transport hPlan (fun z hz => hk10 z (by omega)) (hL0.trans hL1)
  have hLaid1 := frontierL2Bd_laidTransport hLaid (fun z hz => hk10 z (by omega)) (hL0.trans hL1)
  have hPre1 := l2wbvPreAt_transport hPreAt hk1 hL1
  have hResAt' := hResAt
  obtain ⟨hrt1,hrte1,hmrt,hSprt,-⟩ := hResAt'
  have hlrt : ((rt : ℕ) : ℤ) ∈ live₁ := by simpa using hSprt 0 (by norm_num) (by positivity)
  -- sort
  have hSort := S.spec (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length)
    P hIS lim (d+1) x hp hn source plan gh μ₁ live₁
    r fr e d₁ f₁ e₁ D hLaid1 hLay hOut hPlan1 hfe hDir1 (by omega) (by omega) (by omega) hsw hWS
  refine IEnds.callToThen hSort ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> lp_side [setLocal,hmrt]
  · simp [Expr.val,frame,setLocal,hmrt]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads,Expr.val,frame,setLocal,hlrt]
  rintro ret₂ μ₂ live₂ ⟨so,e₂,rfl,he1e2,he2,hL2,hF2,hSortAt⟩
  have hk2 : ∀ z < e₁, μ₂ z = μ₁ z := fun z hz => hF2 z (Or.inl hz)
  have hk21 : ∀ z < f₁, μ₂ z = mem z := fun z hz => by rw [hk2 z (by omega)]; exact hk10 z hz
  have hL02 := hL0.trans (hL1.trans hL2)
  have hDir2 := l2wbDirAt_transport hDirAt hk21 hL02
  have hPlan2 := l2wPlanAt_transport hPlan (fun z hz => hk21 z (by omega)) hL02
  have hLaid2 := frontierL2Bd_laidTransport hLaid (fun z hz => hk21 z (by omega)) hL02
  have hRes2 := l2wbvResAt_mono (l2wbvResAt_transport hResAt hk2 hL2) hf1fp
  have hPre2 := l2wbvPreAt_transport hPre1 (fun z hz => hk2 z (by omega)) hL2
  have hSeg {μ μ' : ℕ → ℤ} (hk : ∀ z < f₁, μ' z = μ z) (m' dk' rk' : ℕ) :
      Seg μ' d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] → Seg μ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] :=
    fun hs t ht => by
      have : t < 4 := by simpa using ht
      rw [← hk _ (by omega)]; exact hs t ht
  have hSort2 : ∀ m' dk' rk' : ℕ, Seg μ₂ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] →
      L2WBVSortAt (plan.shiftsL.length*plan.shiftsR.length) μ₂ live₂ dk' m' so e₁ e₂ :=
    fun m' dk' rk' hs => hSortAt m' dk' rk' (hSeg (fun z hz => hk2 z (by omega)) m' dk' rk' hs)
  have hCells := Cl.spec (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length+
      (S.lib (base+1+(Q.lib (base+1)).length+(R.lib (base+1+(Q.lib (base+1)).length)).length)).length)
    P hIC lim (d+1) x hp hn source plan gh μ₂ live₂ r fr e d₁ f₁ pg fp rt e₁ so e₂ D hLaid2 hLay hOut hPlan2 hfe
    hDir2 hPre2 hf1pg hrt1 hRes2 hSort2 (by omega) (by omega) hsw hWC
  refine IEnds.callToThen hCells ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> lp_side [setLocal]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₃ μ₃ live₃ ⟨d₂,f₂,rfl,he2f2,hf2,hL3,hF3,hVecAt⟩
  have hs20 : Seg μ₂ d₁ [(f₁ : ℤ),(m : ℤ),(dk : ℤ),(rk : ℤ)] :=
    fun t ht => by
      have : t < 4 := by simpa using ht
      rw [hk21 _ (by omega)]; exact hSeg1 t ht
  obtain ⟨vt0,-,-,-,hd2f2,-⟩ := hVecAt m dk rk hs20
  refine IEnds.setTo (d₂ : ℤ) ⟨by lp_side [setLocal],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads])
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  refine ⟨d₂,f₂,by simp [frame,setLocal],by omega,hL02.trans hL3,fun z hz => ?_,
    fun m' dk' rk' hs => ?_⟩
  · dsimp only
    rw [hF3 z (Or.inl (by omega)),hF2 z (Or.inl (by omega)),hF1 z (Or.inl (by omega)),hF0 z hz]
  · have hs2 : Seg μ₂ d₁ [(f₁ : ℤ),(m' : ℤ),(dk' : ℤ),(rk' : ℤ)] :=
      fun t ht => by
        have : t < 4 := by simpa using ht
        rw [hk21 _ (by omega)]; exact hs t ht
    exact l2wbVecAt_mono (hVecAt m' dk' rk' hs2) (by omega)
/-- `frontierL2WBK_vec` from the four parts. -/
theorem frontierL2WBK_vec_done : stub_pi% @frontierL2WBK_vec.stmt :=
  fun ps => frontierL2WBK_vec_of ps (frontierL2WBV_prelude_done ps) (frontierL2WBV_res_done ps) (frontierL2WBV_sort_done ps)
    (frontierL2WBV_cells_done ps)
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch.Frontier
theorem frontierL2WB_fill_final : stub_pi% @frontierL2WB_fill.stmt := fun ps =>
  frontierL2WB_fill_of ps (frontierL2WBF_bank_of ps (frontierL2WBK_dir_done ps) (frontierL2WBK_vec_done ps)
    frontierL2WBK_src_done) frontierL2WBF_scatter_done
end APSPResearch.Frontier

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- The bank stage, `type_of% @frontierL2W_bank`. -/
theorem frontierL2W_bank_done : stub_pi% @APSPResearch.Frontier.frontierL2W_bank.stmt :=
  fun ps hFit hPanel => frontierL2W_bank_of ps frontierL2WB_alloc_done (frontierL2WB_fill_final ps)
    (frontierL2WB_cells_done ps.pairC) hFit hPanel
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial
noncomputable section
/-- (glue) The emitted format with the math parts gives the dense postcondition. -/
theorem l2wEmitted_densed {ps : PlanStage} {KB NB : ℕ} {gB : List ℕ → ℕ} {W s k : ℕ}
    {R : List ℕ → ℕ} {hR : ∀ pars, R pars ≤ polyBound s k pars}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), 1 < x.p → PlanGood x hp plan ps.pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QTileTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      T.width ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x) ∧
      h2QDenseTime T ≤ h2Clock KB NB gB (foldedScratchOracleTask.pars x))
    (hCells : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
      (plan : Plan x hp) (T : H2QTiles), PlanGood x hp plan ps.pairC →
      L2WOut x hp hn source plan T → L2WLay W T x hp plan →
      h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
      9+20*T.total+l2wRegion T ≤ R (foldedScratchOracleTask.pars x))
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : L2WEmitted ps W lim x hp hn source plan gh mem live r fr) :
    L2DDensed ps (l2wBudget KB NB gB W s k R hR) lim x hp hn source plan gh mem live r fr := by
  obtain ⟨hLaid,hLay,T,hIn,hOut,hL⟩ := h
  have hGood : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hP : 1 < x.p := hLaid.1.1.guard.1.2
  obtain ⟨h12,hWMax,hWLow,hWidth,hStage,hStageW,hJob,hPrep,hTrack,hLayout,hRegion,-⟩ := id hL
  obtain ⟨hC1,hC2,hC3,hC4⟩ := hCost x hp hn source plan T hP hGood hOut hL
  obtain ⟨hR1,hR2⟩ := hCells x hp hn source plan T hGood hOut hL
  obtain ⟨src,spc,aPtr,bPtr,reqPtr,offPtr,-,-,-,hSpec,hLo,hPure,-⟩ := id hIn
  have hLoHi : T.lo ≤ T.hi := hPure.2.1
  refine ⟨hLaid,hLay,T,hIn,⟨h12,hWMax,hWidth,hStage,hStageW,hJob,hPrep,hTrack,hLayout,
    frontierL2W_cover_done hP hGood hOut,fun c hc => frontierL2W_signed_done hGood hLaid.1.1.guard.2.2 hWLow c (hWidth ▸ hc),
    hC1,hC2,hC3,hR1⟩,hC4,?_⟩
  show T.org+T.hi ≤ fr+R (foldedScratchOracleTask.pars x)
  omega
/-- (composition) `frontierL2D_write` from the parts. -/
theorem frontierL2D_write_of_parts : stub_pi% @APSPResearch.Frontier.frontierL2D_write.stmt := fun ps => by
  obtain ⟨W,⟨E⟩⟩ := frontierL2W_emit_of_parts ps (frontierL2W_panelFits_of_parts ps.pairC)
  obtain ⟨KB,NB,gB,hCost⟩ := frontierL2W_cost_of_parts ps.pairC W
  obtain ⟨s,k,R,hR,hCells⟩ := frontierL2W_cells_done ps.pairC W
  obtain ⟨I⟩ := frontierL2W_index_final ps
  obtain ⟨Bk⟩ := frontierL2W_bank_done ps (frontierL2W_bankFits_done ps.pairC) (frontierL2W_panelFits_of_parts ps.pairC)
  exact ⟨l2wBudget KB NB gB W s k R hR,⟨(I.seq (Bk.seq E)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => l2wEmitted_densed hCost hCells h⟩⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial
noncomputable section
section Pieces
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)
variable {x hp plan}
variable (x hp plan)
variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
end Pieces
/-- (glue, proved) The bridge to `L2Facts`. -/
theorem L2DFacts.toFacts {B : H2QBudget} {T : H2QTiles} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp}
    (h : L2DFacts B T x hp hn source plan) : L2Facts B T x hp hn source plan := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15⟩ := h
  exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,fun c _ => frontierL2D_cover_done h10 c,h11,h12,h13,h14,h15⟩
/-- (dense) from the parts. -/
theorem frontierL2Bd_dense_of_parts : stub_pi% @frontierL2Bd_dense.stmt := fun ps => by
  obtain ⟨B,⟨S⟩⟩ := frontierL2D_write_of_parts ps
  refine ⟨B,⟨S.mapPost fun lim x _ hp hn source plan gh mem live r fr h => ?_⟩⟩
  obtain ⟨hLaid,hLay,T,hIn,hFacts,hTime,hHi⟩ := h
  exact ⟨hLaid,hLay,T,hIn,hFacts.toFacts,hTime,hHi⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
section Seq
variable {Pre Mid Post : L2Pred}
end Seq
section Build
variable {ps : PlanStage} {B : H2QBudget}
end Build
/-- (composition) The builder from the parts. -/
theorem frontierL2P_build_of_parts : stub_pi% @frontierL2P_build.stmt := fun ps => by
  obtain ⟨Lay⟩ := frontierL2Bd_lay_done ps
  obtain ⟨B,⟨D⟩⟩ := frontierL2Bd_dense_of_parts ps
  obtain ⟨Ls⟩ := H2QS.frontierH2Q2_stage_done B.menu
  obtain ⟨Lt⟩ := frontierH2C5Q_tiles_done B.menu
  exact ⟨l2Builder Lay (D.seq ((Ls.toL2 ps B).seq (Lt.toL2 ps B)))⟩
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section
/-- (glue) A core and the charge give the preparation. -/
def L2BCore.toPrep {ps : PlanStage} (c : L2BCore ps) : L2BPrep ps where
  lib := c.lib
  entry := c.entry
  time := h2Clock c.K c.N c.g
  wMax := h2WMax c.W
  steps := h2Clock c.K c.N c.g
  widthMax := l2WidthMax ps.pairC
  need := c.need
  need_poly := c.need_poly
  charge := frontierL2P_charge_done ps.pairC c.K c.W c.N c.g
  spec := c.spec
section Bank
variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
  (plan : Plan x hp)
end Bank
/-- (proved, from B1) The builder's postcondition gives `L2BReady`. -/
theorem L2BBuilt.ready {pairC : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ}
    {stop rec wMax steps : ℕ} (hGood : PlanGood x hp plan pairC)
    (h : L2BBuilt x hp hn source plan lim mem live stop rec wMax steps) :
    L2BReady x hp hn source plan lim mem live stop rec wMax steps
      (l2WidthMax pairC (foldedScratchOracleTask.pars x)) := by
  obtain ⟨hdr,ragged,lengths,hStopHdr,hStopRag,hRagRec,hSeg,hRecLive,hZero,hLay,hTiles⟩ := h
  have hRagLive : oracleLightDenseSpan live ragged (l2Packed x hp plan) := hLay.2.2.2.2.2.2.2.1
  exact ⟨hdr,ragged,lengths,l2Packed x hp plan,l2RaggedValue x hp hn source plan,hStopHdr,hStopRag,
    hRagRec,frontierL2P_packed_done pairC x hp plan hGood,hSeg,hRecLive,hZero,hRagLive,
    frontierL2P_transfer_done hLay,hTiles.tileReady⟩
/-- (glue) -/
def L2BBuilder.toCore {ps : PlanStage} (B : L2BBuilder ps) : L2BCore ps where
  lib := B.lib
  entry := B.entry
  K := B.K
  W := B.W
  N := B.N
  g := B.g
  need := B.need
  need_poly := B.need_poly
  spec base P hInst lim d x _ hp hn source mem live fr plan stop hIn hOk := by
    obtain ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt⟩ :=
      B.spec base P hInst lim d x hp hn source mem live fr plan stop hIn hOk
    exact ⟨body,hBody,out,t,live',rec,ht,hExec,hRet,hKeep,hBuilt.ready hIn.2.2.1⟩
theorem frontierL2B_prep_done : stub_pi% @frontierL2B_prep.stmt := fun ps =>
  let ⟨B⟩ := frontierL2P_build_of_parts ps
  ⟨B.toCore.toPrep⟩
end
end Frontier
end APSPResearch

end

section

open Lean Elab Command
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate
noncomputable section
theorem asm_bankProgram_of_prep : type_of% @APSPResearch.Frontier.frontierL2_bankProgram_of_prep := APSPResearch.Frontier.frontierL2_bankProgram_of_prep
theorem asm_lowBank (ps : PlanStage) : Nonempty (LowBank ps) :=
  frontier_lowBank_of_bankProgram
    (fun ps => let ⟨prep⟩ := frontierL2B_prep_done ps; asm_bankProgram_of_prep prep) ps
end
end Frontier
end APSPResearch

end

section

/-! Top-level wiring of the Q3 route: `apsp_phase_reserve`. -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The plan stage of `asm_planStage`, with its `pairC` bound (`frontierPStage` sets `planPairC`). -/
theorem asmQ_planStage : ∃ ps : PlanStage, ps.pairC ≤ planPairC := by
  obtain ⟨cw⟩ := frontierPC_assemble_done (frontierPC_locators_done) frontierPC_catalog_done
    frontierPC_tables_done frontierPC_greedy_done
  obtain ⟨pw⟩ := frontierP_paramWriter_done
  exact ⟨frontierPStage cw pw, le_refl _⟩

theorem asmQ_pairPass_raw (ps : PlanStage) (hpc : ps.pairC ≤ planPairC) : Nonempty (PairPass ps) :=
  let ⟨S⟩ := frontierH2C5B_prepareR_of_mix asmMixCert ps hpc
  let ⟨Cw,Nw,hW⟩ := frontierH2C5B_widthEnv_done
  frontierH2_pass (asmToPrep (S.toBuilder Cw Nw hW).toCore)

theorem asmQ_fullFold_raw : EndStatement.APSP.SolvedInTime fullFoldAPSPExponent := by
  obtain ⟨ps, hpc⟩ := asmQ_planStage
  obtain ⟨bank⟩ := asm_lowBank ps
  obtain ⟨lo⟩ := frontier_lowStage_of_bank_fixed
    (lowReadoutWordsFixed_of_stub frontier_lowReadoutWords_fixed) ps bank
  obtain ⟨pass⟩ := asmQ_pairPass_raw ps hpc
  obtain ⟨hi⟩ := frontier_highStage_of_pairPass_done ps pass
  obtain ⟨ds⟩ := frontier_descStage_done
  exact frontier_endpoint_withInput_done (core := core ps lo hi ds) (e := entries)
    (Region := ℕ) (Job := lo.Job) le_rfl
    (by simp [core,entries,stageLib,fixedCore])
    (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl)
    (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl) (core_get ps lo hi ds rfl)
    (core_get ps lo hi ds rfl)
    (frontier_slabStage_done ps lo hi ds) (frontier_slabNeed_poly_done ps lo hi ds)
    (asm_work ps lo hi ds)

theorem asmQ_fullFold : type_of% @asmQ_fullFold_raw := asmQ_fullFold_raw

theorem apsp_phase_reserve : EndStatement.APSP.SolvedInTime (2991351881891369/1000000000000000 : ℚ) :=
  asmQ_fullFold

end

end Frontier
end APSPResearch


end
