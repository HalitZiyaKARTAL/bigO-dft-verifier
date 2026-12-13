import Submission.M128
import Submission.M149
import Submission.M4
import Submission.M6
import Submission.M73
import Submission.M76
import Submission.M78
import Submission.M79
import Submission.M82
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the word procedure `word` (the spec `H2q3kftWordSpec`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_time (c1 c2 c3 nR M k : ℕ) :
    (5+2+c1*(M+k+1)) + (220+2*(c2*((M+1)*(M+k+1)))+c2*((k+1)*(M+k+1))+
      c3*((nR+1)*(M+k+1))) ≤ h2q3kftWordTime c1 c2 c3 nR (M+k) := by
  unfold h2q3kftWordTime
  have hN : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a*b ≤ (nR+1)*(M+k+1)^2 → True := fun _ _ _ _ _ => trivial
  have h1 : M+k+1 ≤ (nR+1)*(M+k+1)^2 := by
    have : 1 ≤ nR+1 := by omega
    calc M+k+1 = 1*(M+k+1)^1 := by ring
      _ ≤ (nR+1)*(M+k+1)^2 := Nat.mul_le_mul this (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : (M+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (M+1)*(M+k+1) ≤ (M+k+1)*(M+k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1*(M+k+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) le_rfl
  have h3 : (k+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (k+1)*(M+k+1) ≤ (M+k+1)*(M+k+1) := Nat.mul_le_mul_right _ (by omega)
      _ = 1*(M+k+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) le_rfl
  have h4 : (nR+1)*(M+k+1) ≤ (nR+1)*(M+k+1)^2 := by
    calc (nR+1)*(M+k+1) = (nR+1)*(M+k+1)^1 := by ring
      _ ≤ _ := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_right (by omega) (by omega))
  have h5 : 1 ≤ (nR+1)*(M+k+1)^2 := le_trans (by omega) h1
  generalize (nR+1)*(M+k+1)^2 = N at *
  have e1 := Nat.mul_le_mul_left c1 h1
  have e2 := Nat.mul_le_mul_left c2 h2
  have e3 := Nat.mul_le_mul_left c2 h3
  have e4 := Nat.mul_le_mul_left c3 h4
  nlinarith

theorem h2q3kft_word_done (ps : PlanStage) (c1 c2 c3 : ℕ) (A : H2Q3K1a2Addr) (p : ℕ)
    (P : Program) : H2q3kftWordSpec ps c1 c2 c3 A p P := by
  intro hP hScan hAddr hCrop lim d x _ hp hn source plan b hb z right mem live oc lc tb st out pw rg
    nR u hS hd hW hnR hnR2 hpw hdpw hreg hrows hloc hband hrun hlive hsp hword s1 s2 s3 s4 s5 s6
    o1 o2 o3 o4 o5 o6
  refine IMeets.of_body hP ?_
  have hl : ([((mid x hp : ℕ) : ℤ), ((outer x hp : ℕ) : ℤ), (st : ℤ), (out : ℤ), (pw : ℤ), (lc : ℤ),
      (tb : ℤ), (rg : ℤ), (nR : ℤ), (if right then 1 else 0 : ℤ), (oc : ℤ)] : List ℤ) =
      (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc).map
        (fun n : ℕ => (n : ℤ)) := by
    cases right <;> simp [h2q3kftRegs]
  rw [hl]
  have hscan := hScan lim (d+1) (mid x hp) (outer x hp) st pw out u mem live hS (by omega)
    (by
      refine le_trans ?_ hW
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega))
    hword hpw hdpw s5 s3 s6 (Or.inr o5) (Or.inr o3)
  refine IEnds.callToThen (l := (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
    (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) (x := 12) hscan ?_ ?_ (by omega) ?_ ?_
  · refine ⟨fun e he => ?_, ?_⟩
    · simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
    · simp [Expr.val, frame, h2q3kftRegs]
  · intro e he
    simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · have := h2q3kft_time c1 c2 c3 nR (mid x hp) (outer x hp)
    simp [Expr.cost]
    omega
  · rintro ret μ' r' ⟨hout, hsub, hseg, hdo⟩
    have hag : ∀ y, y < out → μ' y = mem y := fun y hy => hout y (Or.inl hy)
    have hpost := h2q3kft_post_of hn source plan b hb z right hag hsub hpw hdpw hreg hrows hloc
      hband hrun hlive hsp hword hseg hdo s1 s2 s3 s4 s5 s6 o1 o2 o3 o4 o5 o6
    have hT := h2q3kft_time c1 c2 c3 nR (mid x hp) (outer x hp)
    refine (h2q3kft_tail hAddr hCrop hn source plan b hb z right μ' r' ret hS (by omega) hW hpost
      (T := h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp) -
        ((([v 0, v 1, v 2, v 4, v 3] : List Expr).map Expr.cost).sum+2+c1*(mid x hp+outer x hp+1)))
      (by simp [Expr.cost] at hT ⊢; omega)).mono le_rfl ?_
    rintro σ' r'' ⟨h1, h2, h3⟩
    exact ⟨h1, by rw [h2]; exact hout, hsub.trans h3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the words are the decoded indices
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- Every operand word is the decoded word of an index below `12^L`. -/
theorem h2q3kft_word_surj (L : ℕ) (u : WalshOperandWords L) :
    ∃ n < 12^L, h2q3k1alWord L n = u := by
  have hinj : Function.Injective (fun n : Fin (12^L) => h2q3k1alWord L n.val) := by
    intro a b h
    have := congrArg (@h2q3k1aIdx L) h
    simp only [h2q3k1al_idx_word L a.val a.isLt, h2q3k1al_idx_word L b.val b.isLt] at this
    exact Fin.ext this
  have hcard : Fintype.card (Fin (12^L)) = Fintype.card (WalshOperandWords L) := by
    simp [WalshOperandWords, Fintype.card_prod, Fintype.card_fun, ← pow_mul, ← mul_pow]
  obtain ⟨n, hn⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, hcard⟩).2 u
  exact ⟨n.val, n.isLt, hn⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the prefix (the registers, safety and cost)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The oracle of the register call (`ceil`). -/
def h2q3kftE (b : ℕ) : SmEnv where
  O _ vals _ := h2q3k1ltCeil (vals.getD 0 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 10*h2q3k1ltCeil (vals.getD 0 0)+20

/-- The layout numbers: `lc`, `tb`, `tab`, `wk = pr`. -/
def h2q3kftTbN (oc L cnt : ℕ) : ℕ := h2q3k1ltLc oc L+(L+L)*(L+L)+cnt
def h2q3kftTabN (oc L cnt : ℕ) : ℕ := h2q3kftTbN oc L cnt+cnt

theorem h2q3kftWk_eq (oc L cnt : ℕ) : h2q3k1ltW oc L cnt = h2q3kftTabN oc L cnt+cnt := by
  simp only [h2q3k1ltW, h2q3kftTabN, h2q3kftTbN]

/-- The registers after the prefix. -/
theorem h2q3kft_pre_run (b r₀ z side oc M cnt : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hM : μ (r₀+7) = M)
    (hc : μ (r₀+6) = cnt) :
    let L := h2q3k1ltCeil M
    let s := smRun (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r)
    s.ρ 0 = r₀ ∧ s.ρ 1 = z ∧ s.ρ 2 = side ∧ s.ρ 3 = oc ∧ s.ρ 4 = M ∧ s.ρ 5 = L ∧ s.ρ 6 = L-M ∧
    s.ρ 7 = L+L ∧ s.ρ 10 = h2q3k1ltLc oc L ∧ s.ρ 11 = cnt ∧ s.ρ 12 = h2q3kftTbN oc L cnt ∧
    s.ρ 13 = h2q3kftTabN oc L cnt ∧ s.ρ 14 = h2q3k1ltW oc L cnt ∧
    s.ρ 15 = h2q3k1ltW oc L cnt+5 ∧ s.ρ 16 = h2q3k1ltW oc L cnt+5+L+1 ∧
    s.ρ 17 = h2q3k1ltW oc L cnt+(654+325*L) ∧ s.ρ 18 = h2q3k1ltW oc L cnt+(654+325*L)+(L+L) ∧
    s.ρ 20 = 1 ∧ s.μ = μ ∧ s.r = r := by
  intro L s
  simp [s, L, h2q3kftPre, smRun, Sm.step, slEv, m3init, h2q3kftE, hM, hc, h2q3k1ltW,
    h2q3k1ltLc, h2q3kftTabN, h2q3kftTbN, Function.update_apply]
  omega

theorem h2q3kft_pre_ok {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt L : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth) (hL : L = h2q3k1ltCeil M)
    (hw : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt)
    (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ r) (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ r) (hs7 : r₀+7 < lim.space)
    (hs6 : r₀+6 < lim.space)
    (hRoom : h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤ lim.space)
    (h1 : P[b+1]? = some pcCeilBody) :
    smOk (h2q3kftE b) lim P d lim.space (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) := by
  have hML : M ≤ L := by rw [hL]; unfold h2q3k1ltCeil; omega
  have hW : L < 2^L := Nat.lt_two_pow_self
  obtain ⟨hwb1, hwb2⟩ := h2q3k1lt_wb L
  unfold h2q3k1ltW h2q3k1ltLc at hRoom
  simp [h2q3kftPre, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3kftE, hM, hc, ← hL]
  have hLs : L ≤ L*L := Nat.le_mul_self L
  have hB : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word := hw
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0 hr
    refine (h2q3k1lt_ceil h1 M μ r0 (le_trans (by exact_mod_cast hwb2.trans_eq' (by rw [← hL])) hB)).mono
      (by simp [h2q3kftE, ← hL]) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨by rw [← hL] at a; exact a, b, hr.trans c⟩

theorem h2q3kft_pre_cost (b r₀ z side oc M cnt L : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hL : L = h2q3k1ltCeil M) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt) :
    smCost (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) ≤ 400+10*L := by
  simp [smCost, Sm.cost, Expr.cost, h2q3kftPre, Sm.step, slEv, m3init, h2q3kftE, hM, hc, ← hL,
    Function.update_apply]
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
# H2 / Q3, bank F1a, `fill` driver: the entry context of `word`, and its transfer along the loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The entry context of `word`, without the word and the scan cells. -/
structure H2q3kftEnt (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (oc lc tb pw rg nR : ℕ) : Prop where
  pw_seg : Seg μ pw (powList 2 (mid x hp+outer x hp+1))
  pw_den : oracleLightDenseSpan r pw (mid x hp+outer x hp+1)
  rows : H2Q3K1a2RowsAt μ r (mid x hp+outer x hp) nR rg plan.sites
    (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)
  loc : H2Q3K1aLocAt μ r (mid x hp) (outer x hp) lc
  band : H2Q3K1aBandAt μ r (h2q3k1aBand hn source plan b hb z right) tb
  run : μ (oc+1) = h2q3k1aRun z
  run_l : ((oc+1 : ℕ) : ℤ) ∈ r

theorem h2q3kft_ent_xfer {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {z : Fin (h2QReqs x hp)} {right : Bool}
    {μ1 μ : ℕ → ℤ} {r1 r : Set ℤ} {oc lc tb pw rg nR tab wk st : ℕ}
    (h : H2q3kftEnt lim hn source plan b hb z right μ1 r1 oc lc tb pw rg nR)
    (hag : ∀ y, y < st → (y < tab ∨ wk ≤ y) → μ y = μ1 y) (hsub : r1 ⊆ r)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ tab)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ tab) (o_tw : tab ≤ wk) (o_oc : oc+2 ≤ tab) (o_pw : wk ≤ pw)
    (o_pw2 : pw+(mid x hp+outer x hp+1) ≤ st)
    (o_rg : wk ≤ rg) (o_rg2 : rg+nR*(mid x hp+outer x hp+2) ≤ st) :
    H2q3kftEnt lim hn source plan b hb z right μ r oc lc tb pw rg nR := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan r1 a n → oracleLightDenseSpan r a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨?_, mono h.pw_den, ?_, ?_, ?_, ?_, hsub h.run_l⟩
  · intro i hi
    have hi' : i < mid x hp+outer x hp+1 := by simpa [powList] using hi
    refine (hag _ (by omega) (Or.inr (by omega))).trans (h.pw_seg i hi)
  · refine ⟨fun rr hrr => ?_, mono h.rows.2⟩
    obtain ⟨h1, h2, h3⟩ := h.rows.1 rr hrr
    have hb1 : rr*(mid x hp+outer x hp+2) + (mid x hp+outer x hp+2) ≤
        nR*(mid x hp+outer x hp+2) := by
      have := Nat.mul_le_mul_right (mid x hp+outer x hp+2) (show rr+1 ≤ nR from hrr)
      linarith
    refine ⟨fun t => ?_, ?_, ?_⟩
    · refine (hag _ (by have := t.2; omega) (Or.inr (by omega))).trans (h1 t)
    · exact (hag _ (by omega) (Or.inr (by omega))).trans h2
    · exact (hag _ (by omega) (Or.inr (by omega))).trans h3
  · obtain ⟨hG, hX, hQ, hd⟩ := h.loc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      refine (hag _ ?_ (Or.inl ?_)).trans (hG i j)
      · have : lc+i.val*(mid x hp+outer x hp)+j.val < tab := by
          calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
            _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
            _ ≤ tab := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
        omega
      · calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
          _ ≤ tab := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      have key : lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val < tab := by
        calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
              lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
              Nat.add_lt_add_left h1' _
          _ ≤ tab := by
              rw [Nat.add_assoc, ← e2]
              exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
      exact (hag _ (by omega) (Or.inl key)).trans (hX i j)
    · have := h2q3k1ab_mask_lt Q.1
      have key : lc+(mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1 < tab := by
        have := Nat.add_lt_add_left this ((mid x hp+outer x hp)*(mid x hp+outer x hp))
        have h3 : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1) <
            lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
          Nat.add_lt_add_left this lc
        rw [Nat.add_assoc]
        exact lt_of_lt_of_le h3 o_lc
      exact (hag _ (by omega) (Or.inl key)).trans (hQ Q)
  · refine ⟨fun Q n f hh => ?_, mono h.band.2⟩
    have := h2q3kft_cell_lt Q n f hh
    exact (hag _ (by omega) (Or.inl (by omega))).trans (h.band.1 Q n f hh)
  · exact (hag _ (by omega) (Or.inl (by omega))).trans h.run

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the loop invariant and the environment of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The values of the registers during the main loop. -/
def h2q3kftRV (side M k lc tb tab st out pw rg n12 nR oc : ℕ) : ℕ → ℕ
  | 2 => side | 3 => oc | 4 => M | 5 => M+k | 6 => k | 10 => lc | 12 => tb | 13 => tab
  | 15 => pw | 16 => rg | 17 => st | 18 => out | 20 => n12 | 22 => nR | _ => 0

/-- The registers read in the loop. -/
def h2q3kftRegIdx : List ℕ := [2, 3, 4, 5, 6, 10, 12, 13, 15, 16, 17, 18, 20, 22]

/-- The environment of the main loop: the specs of `word` and `inc`, the context and the layout. -/
structure H2q3kftMainEnv (lim : Limits) (P : Program) (d : ℕ) (ps : PlanStage) (c1 c2 c3 : ℕ)
    (A : H2Q3K1a2Addr) (b : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (bb : ℕ)
    (hb : bb < plan.shiftsL.length*plan.shiftsR.length) (z : Fin (h2QReqs x hp)) (right : Bool)
    (μ1 : ℕ → ℤ) (r1 : Set ℤ) (oc lc tb tab wk st out pw rg nR cnt : ℕ) : Prop where
  std : Std lim
  depth : d+7 ≤ lim.depth
  word : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word
  wspec : H2q3kftWordSpec ps c1 c2 c3 A (b+3) P
  w3 : P[b+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3)
  ispec : H2q3kftIncSpec (b+2) P
  i2 : P[b+2]? = some h2q3kftIncBody
  scan : H2Q3K1a2ScanSpec c1 A P
  addr : H2Q3K1a2AddrSpec c2 A P
  crop : H2Q3K1a2CropSpec c3 A P
  nR_le : nR ≤ ps.pairC
  pc_le : ps.pairC ≤ planPairC
  ent : H2q3kftEnt lim hn source plan bb hb z right μ1 r1 oc lc tb pw rg nR
  reg : plan.regions = Finset.range nR
  o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ tab
  o_tb : tb+8^(mid x hp+outer x hp) ≤ tab
  o_oc : oc+2 ≤ tab
  o_tw : tab+cnt = wk
  o_wp : wk ≤ pw
  o_pw : pw+(mid x hp+outer x hp+1) ≤ rg
  o_rg : rg+nR*(mid x hp+outer x hp+2) ≤ st
  o_st : st+2*(mid x hp+outer x hp) ≤ out
  s_out : out+5 ≤ lim.space
  hsp : oc+1 < lim.space
  c12 : 12^(mid x hp+outer x hp) ≤ cnt

/-- The invariant of the main loop at round `j`. -/
def H2q3kftInv {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} (side : ℕ)
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ y ∈ h2q3kftRegIdx, σ.loc y = ((h2q3kftRV side (mid x hp) (outer x hp) lc tb tab st out pw rg
      (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ)) ∧
  (∀ y, ¬ ((tab ≤ y ∧ y < tab+cnt) ∨ st ≤ y) → σ.mem y = μ1 y) ∧
  (∀ c < j, σ.mem (tab+c) = h2Q3KOp hn source plan bb hb z right
    (h2q3k1alWord (mid x hp+outer x hp) c)) ∧
  (∀ c < j, ((tab+c : ℕ) : ℤ) ∈ r) ∧
  H2Q3K1a2WordAt σ.mem r (mid x hp+outer x hp) st (h2q3k1alWord (mid x hp+outer x hp) j) ∧
  r1 ⊆ r

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the `word` call of a round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_reg {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ}
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E j σ r) :
    σ.loc 2 = (side : ℤ) ∧ σ.loc 3 = (oc : ℤ) ∧ σ.loc 4 = ((mid x hp : ℕ) : ℤ) ∧
    σ.loc 5 = ((mid x hp+outer x hp : ℕ) : ℤ) ∧ σ.loc 6 = ((outer x hp : ℕ) : ℤ) ∧
    σ.loc 10 = (lc : ℤ) ∧ σ.loc 12 = (tb : ℤ) ∧ σ.loc 13 = (tab : ℤ) ∧ σ.loc 15 = (pw : ℤ) ∧
    σ.loc 16 = (rg : ℤ) ∧ σ.loc 17 = (st : ℤ) ∧ σ.loc 18 = (out : ℤ) ∧
    σ.loc 20 = ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ∧ σ.loc 22 = (nR : ℤ) := by
  have h := hI.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | simpa [h2q3kftRV] using h 2 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 3 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 4 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 5 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 6 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 10 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 12 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 13 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 15 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 16 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 17 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 18 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 20 (by simp [h2q3kftRegIdx])
  | simpa [h2q3kftRV] using h 22 (by simp [h2q3kftRegIdx])

set_option maxHeartbeats 4000000 in
theorem h2q3kft_round_word {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E j σ r) :
    IEnds lim P d (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25) σ r
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+20)
      (fun σ' r' => σ'.loc 25 = h2Q3KOp hn source plan bb hb z right (h2q3k1alWord (mid x hp+outer x hp) j) ∧
        (∀ y, y ≠ 25 → σ'.loc y = σ.loc y) ∧ (∀ y, Outside out 5 y → σ'.mem y = σ.mem y) ∧
        r ⊆ r') := by
  obtain ⟨r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r20, r22⟩ := h2q3kft_reg hI
  obtain ⟨-, hag, -, -, hw, hsub⟩ := hI
  have hag' : ∀ y, y < st → (y < tab ∨ wk ≤ y) → σ.mem y = μ1 y := fun y h1 h2 =>
    hag y (by have := E.o_tw; omega)
  have hent := h2q3kft_ent_xfer E.ent hag' hsub E.o_lc E.o_tb (by have := E.o_tw; omega) E.o_oc
    E.o_wp (by have := E.o_rg; have := E.o_pw; omega) (by have := E.o_pw; have := E.o_wp; omega)
    (by have := E.o_rg; omega)
  have f1 := E.o_lc
  have f2 := E.o_tb
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have f9 := E.o_oc
  have f10 := E.depth
  have hwi := E.wspec E.w3 E.scan E.addr E.crop lim (d+1) hn source plan bb hb z right σ.mem r oc lc
    tb st out pw rg nR (h2q3k1alWord (mid x hp+outer x hp) j) E.std (by have := E.depth; omega)
    E.word E.nR_le E.pc_le hent.pw_seg hent.pw_den E.reg hent.rows hent.loc hent.band hent.run
    hent.run_l E.hsp hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine IEnds.call (Q := fun σ' r' => σ'.loc 25 = h2Q3KOp hn source plan bb hb z right
        (h2q3k1alWord (mid x hp+outer x hp) j) ∧ (∀ y, y ≠ 25 → σ'.loc y = σ.loc y) ∧
        (∀ y, Outside out 5 y → σ'.mem y = σ.mem y) ∧ r ⊆ r') hwi ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.val, r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r22, hside]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by simp [h1], fun y hy => by simp [Function.update_apply, hy], h2, h3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: one round of the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_round {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {j : ℕ} (hj : j < 12^(mid x hp+outer x hp)) {σ : State} {r : Set ℤ} (hσj : σ.loc 24 = j)
    (hI : H2q3kftInv side E j σ r) :
    IEnds lim P d
      (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
        (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26)) σ r
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+100*(mid x hp+outer x hp+1)+60)
      (fun σ' r' => σ'.loc 24 = j ∧
        H2q3kftInv side E (j+1) {σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1)} r') := by
  have f1 := E.o_lc
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have f10 := E.depth
  have hjc := E.c12
  obtain ⟨r2, r3, r4, r5, r6, r10, r12, r13, r15, r16, r17, r18, r20, r22⟩ := h2q3kft_reg hI
  obtain ⟨hreg, hag, htab, hlive, hw, hsub⟩ := hI
  have hword := hw
  refine IEnds.seq (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp)+20)
    (h2q3kft_round_word (E := E) hside ⟨hreg, hag, htab, hlive, hw, hsub⟩) ?_ (Nat.add_le_add (Nat.le_add_right _ _) (by omega))
  rintro σ1 r1' ⟨h25, hloc, hout, hsub'⟩
  have l13 : σ1.loc 13 = (tab : ℤ) := by rw [hloc 13 (by norm_num), r13]
  have l24 : σ1.loc 24 = (j : ℤ) := by rw [hloc 24 (by norm_num), hσj]
  have l17 : σ1.loc 17 = (st : ℤ) := by rw [hloc 17 (by norm_num), r17]
  have l5 : σ1.loc 5 = ((mid x hp+outer x hp : ℕ) : ℤ) := by rw [hloc 5 (by norm_num), r5]
  have hsB := E.std.space_le
  have hle : (((tab+j : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hsB
    exact_mod_cast (by omega : tab+j ≤ lim.space)
  have hadd := ESR.addN (lim := lim) (σ := σ1) (r := r1') (ESR.var (z := ((tab : ℕ) : ℤ)) l13)
    (ESR.var (z := ((j : ℕ) : ℤ)) l24) hle
  obtain ⟨Opv, hOp⟩ : ∃ Opv, Opv = h2Q3KOp hn source plan bb hb z right
      (h2q3k1alWord (mid x hp+outer x hp) j) := ⟨_, rfl⟩
  rw [← hOp] at h25
  have hv25 : ESR lim σ1 r1' (v 25) Opv := ESR.var h25
  refine IEnds.seq 10 (Q₁ := fun σ' r' => σ' = {σ1 with mem := Function.update σ1.mem (tab+j) Opv} ∧
      r' = insert ((tab+j : ℕ) : ℤ) r1')
    (IEnds.store (a := v 13 +' v 24) (e := v 25) hadd.1 hv25.1
      ⟨by rw [hadd.2.1]; exact Int.natCast_nonneg _, by rw [hadd.2.1]; exact_mod_cast (by omega : tab+j < lim.space)⟩
      hadd.2.2 hv25.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
  · rw [hadd.2.1, hv25.2.1]
    refine ⟨?_, rfl⟩
    simp
  rintro σ2 r2' ⟨rfl, rfl⟩
  have f9 : tab+j < st := by omega
  have hm2 : ∀ y, st ≤ y → y < st+2*(mid x hp+outer x hp) →
      (Function.update σ1.mem (tab+j) Opv) y = σ.mem y := by
    intro y h1 h2
    rw [Function.update_of_ne (by omega)]
    exact hout y (Or.inl (by omega))
  have hword2 : H2Q3K1a2WordAt (Function.update σ1.mem (tab+j) Opv)
      (insert ((tab+j : ℕ) : ℤ) r1') (mid x hp+outer x hp) st
      (h2q3k1alWord (mid x hp+outer x hp) j) := by
    refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
    · rw [hm2 _ (by omega) (by have := i.2; omega)]; exact (hword.1 i).1
    · rw [hm2 _ (by omega) (by have := i.2; omega)]; exact (hword.1 i).2
    · exact h2q3kft_dense_mono hword.2 (hsub'.trans (Set.subset_insert _ _))
  have hinc := E.ispec E.i2 lim (d+1) (mid x hp+outer x hp) st j _ _ E.std (by omega) (by omega)
    hword2
  refine IEnds.call (Q := fun σ' r' => σ'.loc 24 = j ∧
      H2q3kftInv side E (j+1) {σ' with loc := Function.update σ'.loc 24 ((j : ℤ)+1)} r') hinc
    ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.val, l17, l5]
  · intro e he; simp at he; rcases he with rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    have hs2 : ∀ y, y < st → μ' y = (Function.update σ1.mem (tab+j) Opv) y := fun y hy =>
      h1 y (Or.inl hy)
    have hsub2 : r1' ⊆ r' := (Set.subset_insert _ _).trans h2
    refine ⟨by simp [Function.update_apply, hloc 24 (by norm_num), hσj], ?_⟩
    refine ⟨fun y hy => ?_, fun y hy => ?_, fun c hc => ?_, fun c hc => ?_, ?_, ?_⟩
    · have hy' : y ≠ 24 ∧ y ≠ 26 ∧ y ≠ 25 := by
        simp [h2q3kftRegIdx] at hy; omega
      simp only [Function.update_apply, hy'.1, hy'.2.1, if_false]
      rw [hloc y hy'.2.2]
      exact hreg y hy
    · have hy1 : y < st := by omega
      show μ' y = μ1 y
      rw [hs2 y hy1, Function.update_of_ne (by omega), hout y (Or.inl (by omega))]
      exact hag y hy
    · show μ' (tab+c) = _
      rw [hs2 _ (by omega)]
      by_cases hcj : c = j
      · subst hcj; simp [hOp]
      · rw [Function.update_of_ne (by omega), hout _ (Or.inl (by omega))]
        exact htab c (by omega)
    · by_cases hcj : c = j
      · subst hcj; exact h2 (Set.mem_insert _ _)
      · exact h2 (Set.subset_insert _ _ (hsub' (hlive c (by omega))))
    · exact h3
    · exact hsub.trans (hsub'.trans hsub2)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time of one round. -/
def h2q3kftRound (c1 c2 c3 nR L : ℕ) : ℕ := h2q3kftWordTime c1 c2 c3 nR L+100*(L+1)+60

theorem h2q3kft_main {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    {E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt}
    {σ : State} {r : Set ℤ}
    (hstart : H2q3kftInv side E 0 {σ with loc := Function.update σ.loc 24 0} r) {T : ℕ}
    (hT : 12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6 ≤ T) :
    IEnds lim P d (Stmt.for 24 (v 20)
      (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
        (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26))) σ r T
      (fun σ' r' => H2q3kftInv side E (12^(mid x hp+outer x hp)) σ' r') := by
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  have f7 := E.o_st
  have f8 := E.s_out
  have hc12 := E.c12
  refine IEnds.for (fun j σ' r' => H2q3kftInv side E j σ' r') (12^(mid x hp+outer x hp))
    (h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)) hstart ?_ (fun σ' r' _ hI => hI) ?_ ?_ ?_
  · intro j σ' r' hj hσ hI
    exact (h2q3kft_round hside hj hσ hI).mono (by unfold h2q3kftRound; omega) (fun _ _ h => h)
  · intro j σ' r' hj hσ hI
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h20, -⟩ := h2q3kft_reg hI
    refine ⟨trivial, ?_, trivial⟩
    simpa [Expr.val] using h20
  · refine le_trans (by exact_mod_cast (by omega : 12^(mid x hp+outer x hp) ≤ lim.space))
      E.std.space_le
  · refine le_trans ?_ hT
    simp [Expr.cost]
    nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the prefix and the `12^L` loop (stage A)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The body of the power loop. -/
def h2q3kftPowBody : List Sm := [.set 20 (v 20 *' k 12)]

/-- The registers fixed by the prefix and the power loop. -/
def h2q3kftRegsA : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 20]

/-- Their values (`L = ceil M`). -/
def h2q3kftRA (r₀ z side oc M cnt L : ℕ) : ℕ → ℕ
  | 0 => r₀ | 1 => z | 2 => side | 3 => oc | 4 => M | 5 => L | 6 => L-M | 7 => L+L
  | 10 => h2q3k1ltLc oc L | 11 => cnt | 12 => h2q3kftTbN oc L cnt | 13 => h2q3kftTabN oc L cnt
  | 14 => h2q3k1ltW oc L cnt | 15 => h2q3k1ltW oc L cnt+5 | 16 => h2q3k1ltW oc L cnt+5+L+1
  | 17 => h2q3k1ltW oc L cnt+(654+325*L) | 18 => h2q3k1ltW oc L cnt+(654+325*L)+(L+L)
  | 20 => 12^L | _ => 0

theorem h2q3kft_pow_run (b : ℕ) (s : SlSt) :
    smRun (h2q3kftE b) h2q3kftPowBody s = ⟨Function.update s.ρ 20 (s.ρ 20 * 12), s.μ, s.r⟩ := by
  simp [h2q3kftPowBody, smRun, Sm.step, slEv]

theorem h2q3kft_pow_iter (b : ℕ) (s0 : SlSt) (j : ℕ) :
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20 = s0.ρ 20 * 12^j ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 21 = j ∧
    (∀ y, y ≠ 20 → y ≠ 21 → (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ y = s0.ρ y) ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).μ = s0.μ ∧
    (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).r = s0.r := by
  induction j with
  | zero => simp [smIter, Function.update_apply]; intro y h1 h2 h3; exact absurd h3 h2
  | succ j ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    have e : smIter (h2q3kftE b) h2q3kftPowBody 21 s0 (j+1) =
        ⟨Function.update (Function.update (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20
          ((smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).ρ 20 * 12)) 21 (j+1),
          (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).μ,
          (smIter (h2q3kftE b) h2q3kftPowBody 21 s0 j).r⟩ := by
      simp only [smIter, h2q3kft_pow_run]
    rw [e]
    refine ⟨?_, ?_, fun y h1 h2 => ?_, i4, i5⟩
    · simp [Function.update_apply, i1, pow_succ, mul_assoc]
    · simp
    · simp [Function.update_apply, h1, h2, i3 y h1 h2]

theorem h2q3kft_stageA {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt L : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hStd : Std lim) (hd : d < lim.depth) (hL : L = h2q3k1ltCeil M)
    (hw : ((2^(20*L+16) : ℕ) : ℤ) ≤ lim.word) (hM : μ (r₀+7) = M) (hc : μ (r₀+6) = cnt)
    (hr7 : ((r₀+7 : ℕ) : ℤ) ∈ r) (hr6 : ((r₀+6 : ℕ) : ℤ) ∈ r) (hs7 : r₀+7 < lim.space)
    (hs6 : r₀+6 < lim.space)
    (hRoom : h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤ lim.space)
    (h1 : P[b+1]? = some pcCeilBody) (h12 : 12^L ≤ lim.space) {REST : Stmt} {T2 : ℕ}
    {Qf : State → Set ℤ → Prop}
    (hrest : ∀ σ' r', σ'.mem = μ → r ⊆ r' →
      (∀ y ∈ h2q3kftRegsA, σ'.loc y = ((h2q3kftRA r₀ z side oc M cnt L y : ℕ) : ℤ)) →
      IEnds lim P d REST σ' r' T2 Qf) :
    IEnds lim P d (smStmt (h2q3kftPre b) ;; (Stmt.for 21 (v 5) (smStmt h2q3kftPowBody) ;; REST))
      (m3init [r₀, z, side, oc] μ r).σ r (500+30*L+T2) Qf := by
  have hB := hStd.space_le
  have hok := h2q3kft_pre_ok (lim := lim) (P := P) (d := d) b r₀ z side oc M cnt L μ r hStd hd hL hw
    hM hc hr7 hr6 hs7 hs6 hRoom h1
  have hc1 := h2q3kft_pre_cost b r₀ z side oc M cnt L μ r hL hM hc
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p10, p11, p12, p13, p14, p15, p16, p17, p18, p20, pm, pr⟩ :=
    h2q3kft_pre_run b r₀ z side oc M cnt μ r hM hc
  rw [← hL] at p5 p6 p7 p10 p12 p13 p14 p15 p16 p17 p18
  set s1 := smRun (h2q3kftE b) (h2q3kftPre b) (m3init [r₀, z, side, oc] μ r) with hs1
  have hLM : M ≤ L := by rw [hL]; unfold h2q3k1ltCeil; omega
  have hL12 : L ≤ 12^L := le_trans (Nat.lt_two_pow_self (n := L)).le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hlt : ∀ j, j < L → 12 ≤ lim.space := fun j hj =>
    le_trans (by simpa using Nat.pow_le_pow_right (show 0 < 12 by norm_num) (show 1 ≤ L by omega)) h12
  have h12' : ∀ j, j < L → 12 ≤ 12^L := fun j hj => by
    simpa using Nat.pow_le_pow_right (show 0 < 12 by norm_num) (show 1 ≤ L by omega)
  refine IEnds.seq _ (smIEnds (h2q3kftE b) hB _ _ _ (Set.Subset.refl _) hok) ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  have fi := h2q3kft_pow_iter b s1
  have hF := smFor_iends (lim := lim) (P := P) (d := d) (B := lim.space) (h2q3kftE b) hB 21 (v 5) L
    h2q3kftPowBody s1 r1 hr1 (by simp [h2q3kftPowBody, Sm.dest]) ?_ ?_ ?_
  rotate_left
  · intro j hj
    refine ⟨trivial, ?_⟩
    rw [slEv, (fi j).2.2.1 5 (by norm_num) (by norm_num), p5]
  · intro j hj
    have e20 : (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 j).ρ 20 = 12^j := by
      rw [(fi j).1, p20, one_mul]
    simp only [smOk, h2q3kftPowBody, Sm.ok, slRok, slEv, and_true] at e20 ⊢
    rw [e20]
    refine ⟨trivial, le_trans (h12' j hj) h12, ?_⟩
    calc 12^j * 12 = 12^(j+1) := by ring
      _ ≤ 12^L := Nat.pow_le_pow_right (by norm_num) hj
      _ ≤ lim.space := h12
  · exact le_trans (by exact_mod_cast hL12.trans h12) hB
  refine IEnds.seq (100+20*L) (Q₁ := fun σ' r' =>
    σ' = (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).σ ∧
      (smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).r ⊆ r') (hF.mono ?_ (fun _ _ h => h)) ?_ (by omega)
  · simp [smCost, Sm.cost, Expr.cost, h2q3kftPowBody, Finset.sum_const]
    omega
  rintro σ' r' ⟨rfl, hr'⟩
  refine (hrest _ r' ?_ ?_ ?_).mono (by omega) (fun _ _ h => h)
  · simp [SlSt.σ, (fi L).2.2.2.1, pm]
  · rw [← pr]
    exact ((fi L).2.2.2.2).symm ▸ hr'
  · intro y hy
    simp only [h2q3kftRegsA, List.mem_cons, List.not_mem_nil, or_false] at hy
    show (((smIter (h2q3kftE b) h2q3kftPowBody 21 s1 L).ρ y : ℕ) : ℤ) = _
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | (rw [(fi L).1, p20]; simp [h2q3kftRA])
      | (rw [(fi L).2.2.1 _ (by norm_num) (by norm_num)]
         simp [h2q3kftRA, p0, p1, p2, p3, p4, p5, p6, p7, p10, p11, p12, p13, p14, p15, p16, p17, p18])

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the zero loop (stage D)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The zero loop writes `0` to `st … st+n-1`, and changes nothing else but the counter. -/
theorem h2q3kft_zero {lim : Limits} {P : Program} {d : ℕ} {st n : ℕ} {σ : State} {r : Set ℤ}
    (hStd : Std lim) (hroom : st+n ≤ lim.space) (l17 : σ.loc 17 = (st : ℤ))
    (l7 : σ.loc 7 = (n : ℤ)) :
    IEnds lim P d (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)])) σ r (20*n+10)
      (fun σ' r' => (∀ y, y ≠ 23 → σ'.loc y = σ.loc y) ∧
        (∀ y, st ≤ y → y < st+n → σ'.mem y = 0) ∧
        (∀ y, ¬ (st ≤ y ∧ y < st+n) → σ'.mem y = σ.mem y) ∧
        (∀ i < n, ((st+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  have hB := hStd.space_le
  have hc100 := hStd.const_le
  refine IEnds.for (fun j σ' r' => (∀ y, y ≠ 23 → σ'.loc y = σ.loc y) ∧
      (∀ y, st ≤ y → y < st+j → σ'.mem y = 0) ∧
      (∀ y, ¬ (st ≤ y ∧ y < st+j) → σ'.mem y = σ.mem y) ∧
      (∀ i < j, ((st+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') n 10 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun y h1 h2 => by omega,
      fun y _ => rfl, fun i hi => by omega, Set.Subset.refl _⟩
  · rintro j σ' r' hj hσj ⟨h1, h2, h3, h4, h5⟩
    have l17' : σ'.loc 17 = (st : ℤ) := by rw [h1 17 (by norm_num), l17]
    have hle : (((st+j : ℕ)) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (by omega : st+j ≤ lim.space)) hB
    have hadd := ESR.addN (lim := lim) (σ := σ') (r := r') (ESR.var (z := ((st : ℕ) : ℤ)) l17')
      (ESR.var (z := ((j : ℕ) : ℤ)) hσj) hle
    have hk : ESR lim σ' r' (k 0) ((0 : ℕ) : ℤ) := ESR.const (by simp; omega)
    refine IEnds.seq 10 (Q₁ := fun σ1 r1 => σ1 = {σ' with mem := Function.update σ'.mem (st+j) 0} ∧
        r1 = insert ((st+j : ℕ) : ℤ) r')
      (IEnds.store (a := v 17 +' v 23) (e := k 0) hadd.1 hk.1
        ⟨by rw [hadd.2.1]; exact Int.natCast_nonneg _, by rw [hadd.2.1]; exact_mod_cast (by omega : st+j < lim.space)⟩
        hadd.2.2 hk.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
    · rw [hadd.2.1, hk.2.1]
      refine ⟨?_, rfl⟩
      simp
    rintro σ1 r1 ⟨rfl, rfl⟩
    refine IEnds.skip ⟨hσj, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy; dsimp only; rw [Function.update_of_ne hy]; exact h1 y hy
    · intro y hy1 hy2
      dsimp only
      by_cases hyj : y = st+j
      · subst hyj; simp
      · rw [Function.update_of_ne hyj]; exact h2 y hy1 (by omega)
    · intro y hy
      dsimp only
      rw [Function.update_of_ne (by omega)]; exact h3 y (by omega)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (h4 i (by omega))
    · exact h5.trans (Set.subset_insert _ _)
  · rintro σ' r' hc ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, h4, h5⟩
  · rintro j σ' r' hj hc ⟨h1, -⟩
    have : σ'.loc 7 = (n : ℤ) := by rw [h1 7 (by norm_num), l7]
    exact ⟨trivial, by simpa [Expr.val] using this, trivial⟩
  · exact le_trans (by exact_mod_cast (by omega : n ≤ lim.space)) hB
  · simp [Expr.cost]; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the suffix (zero loop, then the main loop)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The main loop of the driver, as in `H2q3kftTopBody`. -/
def h2q3kftMainStmt (b : ℕ) : Stmt :=
  Stmt.for 24 (v 20)
    (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
      (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26))

set_option maxHeartbeats 4000000 in
theorem h2q3kft_suffix {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ} (hside : side = if right then 1 else 0)
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    {σ : State} {r : Set ℤ}
    (hreg : ∀ y ∈ h2q3kftRegIdx, σ.loc y = ((h2q3kftRV side (mid x hp) (outer x hp) lc tb tab st
      out pw rg (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ))
    (l7 : σ.loc 7 = (((mid x hp+outer x hp)+(mid x hp+outer x hp) : ℕ) : ℤ)) (hmem : σ.mem = μ1)
    (hr : r1 ⊆ r) {T : ℕ}
    (hT : 20*((mid x hp+outer x hp)+(mid x hp+outer x hp))+10 +
      (12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6) ≤ T) :
    IEnds lim P d
      (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;; (h2q3kftMainStmt b ;; .skip)) σ r T
      (fun σ' r' => H2q3kftInv side E (12^(mid x hp+outer x hp)) σ' r') := by
  have f7 := E.o_st
  have f8 := E.s_out
  have l17 : σ.loc 17 = (st : ℤ) := by
    have := hreg 17 (by simp [h2q3kftRegIdx]); simpa [h2q3kftRV] using this
  refine IEnds.seq _ (h2q3kft_zero (lim := lim) (P := P) (d := d) (st := st)
    (n := (mid x hp+outer x hp)+(mid x hp+outer x hp)) E.std (by omega) l17 l7) ?_ (by omega)
  rintro σ1 r1' ⟨h1, h2, h3, h4, h5⟩
  refine IEnds.seq _ (h2q3kft_main (E := E) hside (σ := σ1) (r := r1') ?_ (le_refl _)) ?_ (by omega)
  · refine ⟨fun y hy => ?_, fun y hy => ?_, fun c hc => absurd hc (by omega),
      fun c hc => absurd hc (by omega), ?_, hr.trans h5⟩
    · have hy' : y ≠ 23 ∧ y ≠ 24 := by simp [h2q3kftRegIdx] at hy; omega
      simp only [Function.update_apply, hy'.2, ite_false]
      rw [h1 y hy'.1]; exact hreg y hy
    · have : y < st := by omega
      show σ1.mem y = μ1 y
      rw [h3 y (by omega), hmem]
    · rw [h2q3kft_wordAt_iff]
      refine ⟨fun i hi => ?_, fun i hi0 hi1 => ?_⟩
      · show σ1.mem (st+i) = _
        rw [h2 (st+i) (by omega) (by omega)]
        simp [h2q3kftDig]
      · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
        have := h4 i (by have h := hi1; push_cast at h; omega)
        simpa using this
  · intro σ2 r2 hQ
    exact IEnds.skip hQ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the entry context after `prep`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_ent_mk {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {z : Fin (h2QReqs x hp)} {right : Bool}
    {μ0 μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {oc lc tb pw rg nR pr : ℕ}
    (hLoc : H2Q3K1aLocAt μ0 r0 (mid x hp) (outer x hp) lc)
    (hBand : H2Q3K1aBandAt μ0 r0 (h2q3k1aBand hn source plan b hb z right) tb)
    (hrun : μ0 (oc+1) = h2q3k1aRun z) (hrl : ((oc+1 : ℕ) : ℤ) ∈ r0)
    (hag : ∀ y, y < pr → μ1 y = μ0 y) (hsub : r0 ⊆ r1)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ pr)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ pr) (o_oc : oc+2 ≤ pr)
    (hpw : Seg μ1 pw (powList 2 (mid x hp+outer x hp+1)))
    (hpd : oracleLightDenseSpan r1 pw (mid x hp+outer x hp+1))
    (hrows : H2Q3K1a2RowsAt μ1 r1 (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)) :
    H2q3kftEnt lim hn source plan b hb z right μ1 r1 oc lc tb pw rg nR := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan r0 a n → oracleLightDenseSpan r1 a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨hpw, hpd, hrows, ?_, ?_, ?_, hsub hrl⟩
  · obtain ⟨hG, hX, hQ, hd⟩ := hLoc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      have : lc+i.val*(mid x hp+outer x hp)+j.val < pr := by
        calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
          _ ≤ pr := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
      exact (hag _ this).trans (hG i j)
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      have key : lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val < pr := by
        calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
              lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
          _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
              Nat.add_lt_add_left h1' _
          _ ≤ pr := by
              rw [Nat.add_assoc, ← e2]
              exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
      exact (hag _ key).trans (hX i j)
    · have := h2q3k1ab_mask_lt Q.1
      have key : lc+(mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1 < pr := by
        have := Nat.add_lt_add_left this ((mid x hp+outer x hp)*(mid x hp+outer x hp))
        have h3 : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+h2q3k1aMask Q.1) <
            lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
          Nat.add_lt_add_left this lc
        rw [Nat.add_assoc]
        exact lt_of_lt_of_le h3 o_lc
      exact (hag _ key).trans (hQ Q)
  · refine ⟨fun Q n f hh => ?_, mono hBand.2⟩
    have := h2q3kft_cell_lt Q n f hh
    exact (hag _ (by omega)).trans (hBand.1 Q n f hh)
  · exact (hag _ (by omega)).trans hrun

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the `prep` call and the load of `nR` (stages B, C)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_prepcall {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c4 : ℕ} {A : H2Q3K1a2Addr} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ r : Set ℤ} {o : H2Q3KObj x hp} {oc pr : ℕ} {right : Bool}
    (σ : State) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hPre : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ r o oc)
    (hd : d+9 ≤ lim.depth) (hWk : h2q3k1aWk oc (h2QSites x hp) o.D.count ≤ pr)
    (hRm : pr+h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC ≤ oc+h2Q3KColWs o.D)
    (hσm : σ.mem = mem) (l0 : σ.loc 0 = (o.r₀ : ℤ)) (l2 : σ.loc 2 = (if right then 1 else 0 : ℤ))
    (l14 : σ.loc 14 = (pr : ℤ)) :
    IEnds lim P d (.call A.a4 [v 0, v 2, v 14] 19) σ r (c4*(h2QSites x hp+1)^2+10)
      (fun σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
        (∀ y, Outside pr (h2q3k1a2FLen (mid x hp+outer x hp) ps.pairC) y → σ'.mem y = mem y) ∧
        r ⊆ r' ∧ H2Q3K1a2FCtxAt plan right σ'.mem r' pr) := by
  subst hσm
  have hsp := hPrep lim (d+1) hn source plan bb hb mem₀ σ.mem live₀ r o oc pr right hPre (by omega)
    hWk hRm
  refine IEnds.call (x := 19) (vals := [(o.r₀ : ℤ), (if right then 1 else 0 : ℤ), (pr : ℤ)])
    hsp ?_ ?_ ?_ (by omega) ?_ ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
  · simp [Expr.val, l0, l2, l14]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> trivial
  · simp [Expr.cost]; omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨fun y hy => ?_, ?_, h2, h3⟩
    · simp [Function.update_apply, hy]
    · exact h1

theorem h2q3kft_ldnR {lim : Limits} {P : Program} {d : ℕ} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {plan : Plan x hp} {right : Bool} {pr nR : ℕ} {σ : State} {r : Set ℤ}
    (hStd : Std lim) (hsp : pr+5 ≤ lim.space)
    (hseg : Seg σ.mem pr [(mid x hp : ℤ),(outer x hp : ℤ),(nR : ℤ),
      ((pr+5+(mid x hp+outer x hp+1) : ℕ) : ℤ),((pr+5 : ℕ) : ℤ)])
    (hdn : oracleLightDenseSpan r pr 5) (l14 : σ.loc 14 = (pr : ℤ)) :
    IEnds lim P d (smStmt [.ld 22 (v 14 +' k 2)]) σ r 10
      (fun σ' r' => σ'.loc 22 = (nR : ℤ) ∧ (∀ y, y ≠ 22 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
        r' = r) := by
  have hB := hStd.space_le
  have hle : ((pr+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : pr+2 ≤ lim.space)) hB
  have hadd := ESR.addN (lim := lim) (σ := σ) (r := r) (ESR.var (z := ((pr : ℕ) : ℤ)) l14)
    (ESR.const (n := 2) (by have := hStd.const_le; omega) : ESR lim σ r (k 2) ((2 : ℕ) : ℤ)) hle
  have hm : σ.mem (pr+2) = (nR : ℤ) := by simpa using hseg 2 (by simp)
  have hl : ((pr+2 : ℕ) : ℤ) ∈ r := by simpa using hdn 2 (by norm_num) (by norm_num)
  have hld := ESR.load hadd (by omega) hm hl
  refine IEnds.seq 8 (Q₁ := fun σ' r' => σ' = {σ with loc := Function.update σ.loc 22 (nR : ℤ)} ∧ r' = r)
    (IEnds.set (x := 22) (e := M (v 14 +' k 2)) hld.1 hld.2.2 (by simp [Expr.cost]) ?_) ?_ (by omega)
  · rw [hld.2.1]; exact ⟨rfl, rfl⟩
  · rintro σ1 r1 ⟨rfl, rfl⟩
    exact IEnds.skip ⟨by simp, fun y hy => by simp [Function.update_apply, hy], rfl, rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: layout arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The driver's work extent fits the work area. -/
theorem h2q3kft_room (oc L cnt : ℕ) :
    h2q3k1ltW oc L cnt+(654+325*L)+(L+L)+5 ≤
      oc+(64*(cnt+1)*(L+L+8)^2+4096*(L+L+8)^2) := by
  unfold h2q3k1ltW h2q3k1ltLc
  have e1 : (L+L+8)*(L+L+8) = (L+L+8)^2 := by ring
  have e2 : (L+L)*(L+L) ≤ (L+L+8)^2 := by nlinarith
  have e3 : 64+32*L ≤ (L+L+8)^2 := by nlinarith
  have e4 : 64*(cnt+1)*(L+L+8)^2 = 64*(cnt*(L+L+8)^2)+64*(L+L+8)^2 := by ring
  have e5 : cnt*64 ≤ cnt*(L+L+8)^2 := Nat.mul_le_mul_left _ (by nlinarith)
  rw [e1, e4]
  generalize (L+L+8)^2 = B at *
  generalize cnt*B = G at *
  generalize (L+L)*(L+L) = H at *
  omega

theorem h2q3kft_lay_lc (oc L cnt : ℕ) (hc : 2^L ≤ cnt) :
    h2q3k1ltLc oc L+(L*L+2^L) ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN h2q3kftTbN
  have : L*L ≤ (L+L)*(L+L) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem h2q3kft_lay_tb (oc L cnt : ℕ) (hc : 8^L ≤ cnt) :
    h2q3kftTbN oc L cnt+8^L ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN; omega

theorem h2q3kft_lay_oc (oc L cnt : ℕ) : oc+2 ≤ h2q3kftTabN oc L cnt := by
  unfold h2q3kftTabN h2q3kftTbN h2q3k1ltLc
  have : 64 ≤ 16*((L+L+8)*(L+L+8)) := by nlinarith
  omega

theorem h2q3kft_lay_rg (W L nR : ℕ) (h : nR ≤ 324) :
    W+5+L+1+nR*(L+2) ≤ W+(654+325*L) := by
  have := Nat.mul_le_mul_right (L+2) h
  omega

theorem h2q3kft_lay_flen (W L pc : ℕ) (h : pc ≤ 324) :
    W+h2q3k1a2FLen L pc ≤ W+(654+325*L) := by
  unfold h2q3k1a2FLen
  have := Nat.mul_le_mul_right (L+2) h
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
# H2 / Q3, bank F1a, `fill` driver: the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time of one run of the driver. -/
def h2q3kftTotal (c1 c2 c3 c4 L nR : ℕ) : ℕ :=
  500+30*L + ((c4*(L+L+1)^2+10) + (10 + (20*(L+L)+10 +
    (12^L*(h2q3kftRound c1 c2 c3 nR L+8)+6))))

theorem h2q3kft_time_le (c1 c2 c3 c4 L nR cnt : ℕ) (hnR : nR ≤ 324) (hc : 12^L ≤ cnt) :
    h2q3kftTotal c1 c2 c3 c4 L nR ≤ 2000000*(c1+c2+c3+c4+1)*((cnt+1)*(L+L+1)^4) := by
  have h1 : (L+1)^2 ≤ (L+L+1)^4 := by
    calc (L+1)^2 ≤ (L+L+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (L+L+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h2 : (L+L+1)^2 ≤ (L+L+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : L+1 ≤ (L+L+1)^4 := le_trans (by nlinarith) h1
  generalize (L+L+1)^4 = a at *
  have hr : h2q3kftRound c1 c2 c3 nR L + 8 ≤ (1000000*(c1+c2+c3+c4+1))*a := by
    unfold h2q3kftRound h2q3kftWordTime
    have h5 : (nR+1)*(L+1)^2 ≤ 325*a := Nat.mul_le_mul (by omega) h1
    have h6 := Nat.mul_le_mul_left (2000+c1+3*c2+c3) h5
    have h7 : (325*(2000+c1+3*c2+c3)+168) ≤ 1000000*(c1+c2+c3+c4+1) := by omega
    have h8 := Nat.mul_le_mul_right a h7
    have h9 : (325*(2000+c1+3*c2+c3)+168)*a = (2000+c1+3*c2+c3)*(325*a)+168*a := by ring
    omega
  have h10 := Nat.mul_le_mul hc hr
  have h11 : c4*(L+L+1)^2 ≤ c4*a := Nat.mul_le_mul_left _ h2
  have h12 : c4*a ≤ (c1+c2+c3+c4+1)*a := Nat.mul_le_mul_right _ (by omega)
  unfold h2q3kftTotal
  have e1 : 2000000*(c1+c2+c3+c4+1)*((cnt+1)*a) =
      2000000*((c1+c2+c3+c4+1)*(cnt*a))+2000000*((c1+c2+c3+c4+1)*a) := by ring
  have e2 : cnt*((1000000*(c1+c2+c3+c4+1))*a) = 1000000*((c1+c2+c3+c4+1)*(cnt*a)) := by ring
  have e3 : (1000000*(c1+c2+c3+c4+1))*a = 1000000*((c1+c2+c3+c4+1)*a) := by ring
  have h14 : a ≤ (c1+c2+c3+c4+1)*a := by
    have := Nat.mul_le_mul_right a (show 1 ≤ c1+c2+c3+c4+1 by omega)
    simpa using this
  rw [e1]
  rw [e2] at h10
  generalize (c1+c2+c3+c4+1)*(cnt*a) = G at *
  generalize (c1+c2+c3+c4+1)*a = Z at *
  generalize c4*a = Y at *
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
# H2 / Q3, bank F1a, `fill` driver: restriction and the conclusion from the invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- `IEnds` under restricted limits gives `IEnds` under `lim` with the upper frame. -/
theorem h2q3kft_iends_restrict {lim : Limits} {top : ℕ} (htop : top ≤ lim.space) {P : Program}
    {d : ℕ} {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop}
    (h : IEnds (h2Q3KLim lim top) P d s σ r T Q) :
    IEnds lim P d s σ r T (fun σ' r' => Q σ' r' ∧ ∀ z, top ≤ z → σ'.mem z = σ.mem z) := by
  obtain ⟨σ', c, r', he, hc, hq⟩ := h
  obtain ⟨he', hup⟩ := h2Q3K_iexec_restrict htop he
  exact ⟨σ', c, r', he', hc, hq, hup⟩

/-- The conclusion of `fill` from the invariant at the end. -/
theorem h2q3kft_fin {lim : Limits} {P : Program} {d : ℕ} {ps : PlanStage} {c1 c2 c3 : ℕ}
    {A : H2Q3K1a2Addr} {b : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {z : Fin (h2QReqs x hp)} {right : Bool} {μ1 : ℕ → ℤ} {r1 : Set ℤ}
    {oc lc tb tab wk st out pw rg nR cnt : ℕ} {side : ℕ}
    (E : H2q3kftMainEnv lim P d ps c1 c2 c3 A b hn source plan bb hb z right μ1 r1 oc lc tb tab wk
      st out pw rg nR cnt)
    {σ : State} {r : Set ℤ} (hI : H2q3kftInv side E (12^(mid x hp+outer x hp)) σ r)
    {mem : ℕ → ℤ} {live : Set ℤ} {top pr : ℕ} (hag : ∀ y, y < pr → μ1 y = mem y)
    (hpr : wk ≤ pr) (hlv : live ⊆ r1) (hup : ∀ z, top ≤ z → σ.mem z = mem z) :
    (∀ y, Outside tab cnt y → (y < wk ∨ top ≤ y) → σ.mem y = mem y) ∧ live ⊆ r ∧
      oracleLightDenseSpan r tab ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ∧
      ∀ u, σ.mem (tab+h2q3k1aIdx u) = h2Q3KOp hn source plan bb hb z right u := by
  obtain ⟨hreg, hag', htab, hlive, hw, hsub⟩ := hI
  have f3 := E.o_tw
  have f4 := E.o_wp
  have f5 := E.o_pw
  have f6 := E.o_rg
  refine ⟨fun y hy hy2 => ?_, hlv.trans hsub, fun i h0 h1 => ?_, fun u => ?_⟩
  · rcases hy2 with hy2 | hy2
    · have hy' : y < tab := by rcases hy with hy | hy <;> omega
      rw [hag' y (by omega), hag y (by omega)]
    · exact hup y hy2
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := hlive i (by exact_mod_cast h1)
    simpa using this
  · obtain ⟨n, hn12, rfl⟩ := h2q3kft_word_surj (mid x hp+outer x hp) u
    rw [h2q3k1al_idx_word _ _ hn12]
    exact htab n hn12

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the rest of the body after the prefix (stages B to E)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The time after the prefix. -/
def h2q3kftRestT (c1 c2 c3 c4 L nR : ℕ) : ℕ :=
  (c4*(L+L+1)^2+10) + (10 + (20*(L+L)+10 + (12^L*(h2q3kftRound c1 c2 c3 nR L+8)+6)))

theorem h2q3kft_total_eq (c1 c2 c3 c4 L nR : ℕ) :
    h2q3kftTotal c1 c2 c3 c4 L nR = 500+30*L+h2q3kftRestT c1 c2 c3 c4 L nR := rfl

theorem h2q3kft_rest_mono (c1 c2 c3 c4 L nR : ℕ) (h : nR ≤ 324) :
    h2q3kftRestT c1 c2 c3 c4 L nR ≤ h2q3kftRestT c1 c2 c3 c4 L 324 := by
  unfold h2q3kftRestT h2q3kftRound h2q3kftWordTime
  have h1 : (nR+1)*(L+1)^2 ≤ (324+1)*(L+1)^2 := Nat.mul_le_mul_right _ (by omega)
  have h2 : (2000+c1+3*c2+c3)*((nR+1)*(L+1)^2) ≤ (2000+c1+3*c2+c3)*((324+1)*(L+1)^2) :=
    Nat.mul_le_mul_left _ h1
  have h3 : 12^L*((2000+c1+3*c2+c3)*((nR+1)*(L+1)^2)+100*(L+1)+60+8) ≤
      12^L*((2000+c1+3*c2+c3)*((324+1)*(L+1)^2)+100*(L+1)+60+8) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The output relation of `fill`. -/
def H2q3kftOut {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (mem : ℕ → ℤ)
    (live : Set ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  H2Q3K1aFrame mem μ' oc (h2QSites x hp) o.D.count (oc+h2Q3KColWs o.D)
      (h2q3k1aTab oc (h2QSites x hp) o.D.count) o.D.count ∧
    live ⊆ r' ∧
    oracleLightDenseSpan r' (h2q3k1aTab oc (h2QSites x hp) o.D.count)
      (12^(mid x hp+outer x hp)) ∧
    ∀ u, μ' (h2q3k1aTab oc (h2QSites x hp) o.D.count+h2q3k1aIdx u) =
      h2Q3KOp hn source plan b hb z right u

theorem h2q3kft_eTab {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aTab oc (h2QSites x hp) cnt = h2q3kftTabN oc (mid x hp+outer x hp) cnt := by
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  simp only [h2q3k1aTab, h2q3k1aTb, h2q3k1aLc, h2q3kftTabN, h2q3kftTbN, h2q3k1ltLc, hS]
  ring

theorem h2q3kft_eWk {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aWk oc (h2QSites x hp) cnt = h2q3k1ltW oc (mid x hp+outer x hp) cnt := by
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  simp only [h2q3k1aWk, h2q3k1aTab, h2q3k1aTb, h2q3k1aLc, h2q3k1ltW, h2q3k1ltLc, hS]
  ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: facts from the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_eLc {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc : ℕ) :
    h2q3k1aLc oc (h2QSites x hp) = h2q3k1ltLc oc (mid x hp+outer x hp) := by
  simp only [h2q3k1aLc, h2q3k1ltLc, h2QSites]; ring

theorem h2q3kft_eTb {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (oc cnt : ℕ) :
    h2q3k1aTb oc (h2QSites x hp) cnt = h2q3kftTbN oc (mid x hp+outer x hp) cnt := by
  simp only [h2q3k1aTb, h2q3kftTbN, h2q3kft_eLc, h2QSites]

/-- The numeric facts of the record used by the driver. -/
theorem h2q3kft_facts {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem₀ : ℕ → ℤ} {live₀ : Set ℤ}
    {o : H2Q3KObj x hp} (hRec : o.Rec Q ps lim hn source plan bb hb mem₀ live₀)
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) :
    mid x hp+outer x hp = h2q3k1ltCeil (mid x hp) ∧
    ((2^(20*(mid x hp+outer x hp)+16) : ℕ) : ℤ) ≤ lim.word ∧
    12^(mid x hp+outer x hp) ≤ o.D.count ∧
    mem₀ (o.r₀+7) = (mid x hp : ℤ) ∧ mem₀ (o.r₀+6) = (o.D.count : ℤ) ∧
    ((o.r₀+7 : ℕ) : ℤ) ∈ live₀ ∧ ((o.r₀+6 : ℕ) : ℤ) ∈ live₀ := by
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  obtain ⟨-, hpn, hsx⟩ := h2q3kw_of_rec hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hseg := hRec.1
  have hden := hRec.2.1
  refine ⟨h2q3k1lt_uniq (pcCeil_facts (mid x hp) _ (pcW_eq x hp)).1, ?_, hcnt12,
    by simpa using hseg 7 (by simp), by simpa using hseg 6 (by simp), ?_, ?_⟩
  · have h1 := h2q3km_pow_le_W x hp hpn hsx 10 16 (by norm_num) (by norm_num)
    have e : 10*h2QSites x hp+16 = 20*(mid x hp+outer x hp)+16 := by omega
    rw [e] at h1
    exact le_trans (by exact_mod_cast h1) hW
  · simpa using hden 7 (by norm_num) (by norm_num)
  · simpa using hden 6 (by norm_num) (by norm_num)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the rest of the body (the prep call to the end)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_rest {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c1 c2 c3 c4 : ℕ} {A : H2Q3K1a2Addr}
    (c2' : P[A.top+2]? = some h2q3kftIncBody)
    (c3' : P[A.top+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3))
    (hScan : H2Q3K1a2ScanSpec c1 A P) (hAddr : H2Q3K1a2AddrSpec c2 A P)
    (hCrop : H2Q3K1a2CropSpec c3 A P) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hpc : ps.pairC ≤ planPairC) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ} {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)}
    {right : Bool} {oc : ℕ}
    (hPre : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ live o oc)
    (hd20 : d+20 ≤ lim.depth)
    (hLoc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))
    (hBand : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan bb hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count))
    (hRun : mem (oc+1) = h2q3k1aRun z) (hRunL : ((oc+1 : ℕ) : ℤ) ∈ live)
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (hregs : ∀ y ∈ h2q3kftRegsA, σ.loc y = ((h2q3kftRA o.r₀ z.val (if right then 1 else 0) oc
      (mid x hp) o.D.count (mid x hp+outer x hp) y : ℕ) : ℤ)) :
    IEnds lim P d (.call A.a4 [v 0, v 2, v 14] 19 ;; (smStmt [.ld 22 (v 14 +' k 2)] ;;
      (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;; (h2q3kftMainStmt A.top ;; .skip))))
      σ r (h2q3kftRestT c1 c2 c3 c4 (mid x hp+outer x hp) 324)
      (fun σ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live σ'.mem r') := by
  obtain ⟨hL, hwd, hcnt12, hM, hc, hr7, hr6⟩ := h2q3kft_facts hPre.1 hPre.2.2.2.2.1
  have hpf := h2q3k1af_prep_facts hPre.1
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ := hPre
  obtain ⟨-, hpn, hsx⟩ := h2q3kw_of_rec hRec
  have hS' : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := by
    simp only [h2QSites]
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have hroom := h2q3kft_room oc (mid x hp+outer x hp) o.D.count
  rw [← hCW] at hroom
  have hc2 : 2^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
  have hc8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
  have hpc324 : ps.pairC ≤ 324 := hpc
  have hr0 : o.r₀+10 ≤ o.fr₀ := hRec.2.2.2.1
  have hM' : mem (o.r₀+7) = (mid x hp : ℤ) := by rw [hbelow _ (by omega)]; exact hM
  have hDW := h2q3kft_lay_flen (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count) (mid x hp+outer x hp) ps.pairC hpc324
  have hlc := h2q3kft_lay_lc oc (mid x hp+outer x hp) o.D.count hc2
  have htb := h2q3kft_lay_tb oc (mid x hp+outer x hp) o.D.count hc8
  have hoc := h2q3kft_lay_oc oc (mid x hp+outer x hp) o.D.count
  have hwk := h2q3kftWk_eq oc (mid x hp+outer x hp) o.D.count
  have l0 : σ.loc 0 = (o.r₀ : ℤ) := by simpa [h2q3kftRA] using hregs 0 (by simp [h2q3kftRegsA])
  have l2 : σ.loc 2 = (if right then 1 else 0 : ℤ) := by
    have := hregs 2 (by simp [h2q3kftRegsA]); simp [h2q3kftRA] at this; rw [this]
  have l14 : σ.loc 14 = (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count : ℤ) := by
    simpa [h2q3kftRA] using hregs 14 (by simp [h2q3kftRegsA])
  have hPre2 : H2Q3K1a2Pre Q ps lim hn source plan bb hb mem₀ mem live₀ r o oc :=
    ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0.trans hr⟩
  have hB := h2q3kft_prepcall (d := d) (σ := σ) hPrep hPre2 (by omega)
    (by rw [h2q3kft_eWk]) (by omega) hσm l0 l2 l14
  rw [hS'] at hB
  refine IEnds.seq (c4*((mid x hp+outer x hp)+(mid x hp+outer x hp)+1)^2+10) hB ?_
    (by unfold h2q3kftRestT; omega)
  rintro σ1 r1 ⟨hl1, hfr1, hsub1, hctx⟩
  obtain ⟨nR, hseg, hdn, hpws, hpwd, hreg, hrows⟩ := hctx
  have l14' : σ1.loc 14 = (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count : ℤ) := by
    rw [hl1 14 (by norm_num), l14]
  refine IEnds.seq 10 (h2q3kft_ldnR (plan := plan) (right := right) (σ := σ1) (r := r1) hStd (by omega) hseg hdn l14') ?_
    (by unfold h2q3kftRestT; omega)
  rintro σ2 r2 ⟨l22, hl2, hm2, hr2⟩
  subst hr2
  obtain ⟨ctx, fb, stop, rc, rp, -, -, -, -, -, -, hreg', hrc, -⟩ := hpf
  have hnR : nR = rc := by
    have := congrArg Finset.card (hreg.symm.trans hreg'); simpa using this
  have hnR324 : nR ≤ 324 := by omega
  have hmono := h2q3kft_rest_mono c1 c2 c3 c4 (mid x hp+outer x hp) nR hnR324
  have hlive1 : live ⊆ r2 := hr.trans hsub1
  have hag : ∀ y, y < h2q3k1ltW oc (mid x hp+outer x hp) o.D.count → σ1.mem y = mem y :=
    fun y hy => hfr1 y (Or.inl hy)
  have hEnt := h2q3kft_ent_mk (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (μ0 := mem)
    (μ1 := σ1.mem) (r0 := live) (r1 := r2) (oc := oc) (nR := nR)
    (pr := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count)
    (by rw [h2q3kft_eLc] at hLoc; exact hLoc) (by rw [h2q3kft_eTb] at hBand; exact hBand)
    hRun hRunL hag hlive1 (by omega) (by omega) (by omega) hpws hpwd hrows
  have hlimStd : Std (h2Q3KLim lim (oc+h2Q3KColWs o.D)) :=
    ⟨le_trans (by exact_mod_cast hsp) hStd.space_le, hStd.const_le⟩
  have hB64 : 64 ≤ (mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := by nlinarith
  have hCW2 : 4096 ≤ h2Q3KColWs o.D := by
    rw [hCW]
    exact le_trans (Nat.le_mul_of_pos_right 4096 (by omega :
      0 < (mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2)) (Nat.le_add_left _ _)
  have hE := H2q3kftMainEnv.mk (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (P := P) (d := d)
    (ps := ps) (c1 := c1) (c2 := c2) (c3 := c3) (A := A) (b := A.top) (hn := hn) (source := source)
    (plan := plan) (bb := bb) (hb := hb) (z := z) (right := right) (μ1 := σ1.mem) (r1 := r2)
    (oc := oc) (lc := h2q3k1ltLc oc (mid x hp+outer x hp))
    (tb := h2q3kftTbN oc (mid x hp+outer x hp) o.D.count)
    (tab := h2q3kftTabN oc (mid x hp+outer x hp) o.D.count)
    (wk := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count)
    (st := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp)))
    (out := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp))+
      ((mid x hp+outer x hp)+(mid x hp+outer x hp)))
    (pw := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5)
    (rg := h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5+(mid x hp+outer x hp)+1)
    (nR := nR) (cnt := o.D.count) hlimStd (by show d+7 ≤ lim.depth; omega)
    (le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hwd)
    (h2q3kft_word_done ps c1 c2 c3 A (A.top+3) P) c3' (h2q3kft_inc_done (A.top+2) P) c2'
    hScan hAddr hCrop (by omega) hpc hEnt hreg hlc htb hoc hwk.symm (by omega) (by omega)
    (h2q3kft_lay_rg _ _ _ hnR324) (by omega) (by show _ ≤ oc+h2Q3KColWs o.D; omega)
    (by show oc+1 < oc+h2Q3KColWs o.D; omega) hcnt12
  have hRV : ∀ y ∈ h2q3kftRegIdx, σ2.loc y = ((h2q3kftRV (if right then 1 else 0) (mid x hp)
      (outer x hp) (h2q3k1ltLc oc (mid x hp+outer x hp))
      (h2q3kftTbN oc (mid x hp+outer x hp) o.D.count)
      (h2q3kftTabN oc (mid x hp+outer x hp) o.D.count)
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp)))
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+(654+325*(mid x hp+outer x hp))+
        ((mid x hp+outer x hp)+(mid x hp+outer x hp)))
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5)
      (h2q3k1ltW oc (mid x hp+outer x hp) o.D.count+5+(mid x hp+outer x hp)+1)
      (12^(mid x hp+outer x hp)) nR oc y : ℕ) : ℤ) := by
    intro y hy
    by_cases h22 : y = 22
    · subst h22; simpa [h2q3kftRV] using l22
    · have hy' : y ≠ 22 ∧ y ≠ 19 := by simp [h2q3kftRegIdx] at hy; omega
      have hyA : y ∈ h2q3kftRegsA := by
        simp only [h2q3kftRegIdx, h2q3kftRegsA, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢
        omega
      rw [hl2 y hy'.1, hl1 y hy'.2, hregs y hyA]
      simp only [h2q3kftRegIdx, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | exact absurd rfl h22 | simp [h2q3kftRA, h2q3kftRV]
  have l7 : σ2.loc 7 = (((mid x hp+outer x hp)+(mid x hp+outer x hp) : ℕ) : ℤ) := by
    rw [hl2 7 (by norm_num), hl1 7 (by norm_num)]
    simpa [h2q3kftRA] using hregs 7 (by simp [h2q3kftRegsA])
  have hsuf := h2q3kft_suffix (lim := h2Q3KLim lim (oc+h2Q3KColWs o.D)) (P := P) (d := d)
    (side := if right then 1 else 0) rfl hE hRV l7 hm2 (Set.Subset.refl _)
    (T := 20*((mid x hp+outer x hp)+(mid x hp+outer x hp))+10 +
      (12^(mid x hp+outer x hp)*(h2q3kftRound c1 c2 c3 nR (mid x hp+outer x hp)+8)+6)) (le_refl _)
  have hres := h2q3kft_iends_restrict hsp hsuf
  refine hres.mono (by unfold h2q3kftRestT at hmono ⊢; omega) ?_
  rintro σ' r' ⟨hI, hup⟩
  have hup' : ∀ z, oc+h2Q3KColWs o.D ≤ z → σ'.mem z = mem z := fun z hz => by
    rw [hup z hz, hm2]
    exact hfr1 z (Or.inr (by omega))
  obtain ⟨f1, f2, f3, f4⟩ := h2q3kft_fin hE hI hag (le_refl _) hlive1 hup'
  refine ⟨?_, f2, ?_, ?_⟩
  · intro y hy1 hy2
    rw [h2q3kft_eTab] at hy1
    rw [h2q3kft_eWk] at hy2
    exact f1 y hy1 hy2
  · rw [h2q3kft_eTab]; exact f3
  · intro u; rw [h2q3kft_eTab]; exact f4 u

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the whole run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3kft_run {lim : Limits} {P : Program} {d : ℕ} {Q : H2MDictReq} {ps : PlanStage}
    {c1 c2 c3 c4 : ℕ} {A : H2Q3K1a2Addr}
    (hIns : Installed P A.top (h2q3kftLib A.top A.a1 A.a2 A.a3 A.a4))
    (hScan : H2Q3K1a2ScanSpec c1 A P) (hAddr : H2Q3K1a2AddrSpec c2 A P)
    (hCrop : H2Q3K1a2CropSpec c3 A P) (hPrep : H2Q3K1a2FPrepSpec Q ps c4 A P)
    (hpc : ps.pairC ≤ planPairC) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ} {hb : bb < plan.shiftsL.length*plan.shiftsR.length}
    {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ} {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)}
    {right : Bool} {oc : ℕ}
    (hPre : H2Q3K1aPre Q ps lim d hn source plan bb hb mem₀ mem live₀ live o oc)
    (hLoc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)))
    (hBand : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan bb hb z right)
      (h2q3k1aTb oc (h2QSites x hp) o.D.count))
    (hRun : mem (oc+1) = h2q3k1aRun z) (hRunL : ((oc+1 : ℕ) : ℤ) ∈ live) :
    IMeets lim P A.top d [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)] mem live
      (2000000*(c1+c2+c3+c4+1)*((o.D.count+1)*(h2QSites x hp+1)^4))
      (fun _ μ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live μ' r') := by
  obtain ⟨hPre2, hd20⟩ := h2q3k1a2_pre hPre
  obtain ⟨hL, hwd, hcnt12, hM, hc, hr7, hr6⟩ := h2q3kft_facts hPre2.1 hPre2.2.2.2.2.1
  have hS' : h2QSites x hp = (mid x hp+outer x hp)+(mid x hp+outer x hp) := by
    simp only [h2QSites]
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have hroom := h2q3kft_room oc (mid x hp+outer x hp) o.D.count
  rw [← hCW] at hroom
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ := hPre2
  have hr0 : o.r₀+10 ≤ o.fr₀ := hRec.2.2.2.1
  have hM' : mem (o.r₀+7) = (mid x hp : ℤ) := by rw [hbelow _ (by omega)]; exact hM
  have hc' : mem (o.r₀+6) = (o.D.count : ℤ) := by rw [hbelow _ (by omega)]; exact hc
  have hbody : P[A.top]? = some (h2q3kftTopBody A.top A.a4) := by
    simpa [h2q3kftLib] using hIns 0 (by simp [h2q3kftLib])
  have c1' : P[A.top+1]? = some pcCeilBody := by
    simpa [h2q3kftLib] using hIns 1 (by simp [h2q3kftLib])
  have c2' : P[A.top+2]? = some h2q3kftIncBody := by
    simpa [h2q3kftLib] using hIns 2 (by simp [h2q3kftLib])
  have c3' : P[A.top+3]? = some (h2q3kftWordBody A.a1 A.a2 A.a3) := by
    simpa [h2q3kftLib] using hIns 3 (by simp [h2q3kftLib])
  have hwk := h2q3kftWk_eq oc (mid x hp+outer x hp) o.D.count
  have h12 : 12^(mid x hp+outer x hp) ≤ lim.space := by unfold h2q3k1ltW at hroom; omega
  refine IMeets.of_body hbody ?_
  unfold h2q3kftTopBody
  have hs0 : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0 : ℕ), oc] mem live).σ := by
    rw [m3init_σ]; congr 2; cases right <;> simp
  rw [hs0]
  refine (h2q3kft_stageA (lim := lim) (P := P) (d := d) A.top o.r₀ z.val (if right then 1 else 0)
    oc (mid x hp) o.D.count (mid x hp+outer x hp) mem live hStd (by omega) hL hwd hM' hc'
    (by simpa using hlive0 hr7) (by simpa using hlive0 hr6) (by omega) (by omega) (by omega) c1' h12
    (REST := _) (T2 := h2q3kftRestT c1 c2 c3 c4 (mid x hp+outer x hp) 324)
    (Qf := fun σ' r' => H2q3kftOut hn source plan bb hb o z right oc mem live σ'.mem r')
    (fun σ' r' hm hr hregs => h2q3kft_rest c2' c3' hScan hAddr hCrop hPrep hpc
      ⟨hRec, hStd, hfr, hsp, hW, hbelow, hlive0⟩ hd20 hLoc hBand hRun hRunL hm hr hregs)).mono
    ?_ (fun _ _ h => h)
  rw [hS', ← h2q3kft_total_eq]
  exact h2q3kft_time_le c1 c2 c3 c4 _ 324 o.D.count le_rfl hcnt12

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the sub-part `fTop` (assembly)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The `fTop` driver. -/
def h2q3kftTop (Q : H2MDictReq) (ps : PlanStage) (c1 c2 c3 c4 : ℕ) :
    H2Q3KSub H2Q3K1a2Addr 1 (fun A _ => A.top)
      (fun A P => H2Q3K1a2ScanSpec c1 A P ∧ H2Q3K1a2AddrSpec c2 A P ∧ H2Q3K1a2CropSpec c3 A P ∧
        H2Q3K1a2FPrepSpec Q ps c4 A P)
      (H2Q3K1a2FillGive Q ps (2000000*(c1+c2+c3+c4+1))) where
  lib A := h2q3kftLib A.top A.a1 A.a2 A.a3 A.a4
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec A P base hown hinst hNeed A' hA' := by
    have hA : A.top = base := by simpa using hown 0
    subst hA
    obtain ⟨hScan, hAddr, hCrop, hPrep⟩ := hNeed
    intro hpc lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc hBand
      hRun hRunL
    rw [hA']
    exact h2q3kft_run hinst hScan hAddr hCrop hPrep hpc hPre hLoc hBand hRun hRunL

theorem h2Q3K1a2_fTop_done : stub_pi% @h2Q3K1a2_fTop.stmt := fun Q ps c1 c2 c3 c4 =>
  ⟨2000000*(c1+c2+c3+c4+1), ⟨h2q3kftTop Q ps c1 c2 c3 c4⟩⟩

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section Rules
variable {lim : Limits} {P : Program} {d : ℕ}
end Rules
section Loop
variable {lim : Limits} {P : Program} {d : ℕ}
end Loop
set_option maxHeartbeats 64000000 in
/-- (glue) The roots procedure from copy and stage. -/
theorem frontierL2WBV_roots_of_done : stub_pi% @frontierL2WBV_roots_of.stmt := by
  intro ps hC hS
  obtain ⟨Cc⟩ := hC
  obtain ⟨Cs⟩ := hS
  refine ⟨{
    lib := l2wbrLib Cc Cs
    entry := 0
    C := 3000+2*Cc.C+2*Cs.C
    depth := Cc.depth+Cs.depth+1
    scratch := l2wbrScratch
    scratch_poly := l2wbrScratch_poly
    word := l2wbrWord
    word_poly := l2wbrWord_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live tb e w hLaid hlay htbe hspan hrawB hDep hSp
    hsw hWd
  obtain ⟨hb0,hb1,hb2,hIC,hIS⟩ := l2wbrLib_installed Cc Cs hInst
  have hDep' : d+(Cc.depth+Cs.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hSp' : e+(2*(12^(mid x hp+outer x hp)*(2*mid x hp+1))+mid x hp+4) ≤ lim.space := hSp
  have hWd' : ((8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000 : ℕ) : ℤ) ≤ lim.word := hWd
  have hWw : (l2wbrWord (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word := hWd
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have h21 : ((21000 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_left 21000 _) hWd'
  have hWc : ∀ z ≤ 21000, (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) h21
  have hpcW : pcW x hp = mid x hp+outer x hp := rfl
  have hRL : l2wbvRootLine x hp = 12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1) := rfl
  have hN : 12^(outer x hp)*12^(mid x hp) = 12^(mid x hp+outer x hp) := by rw [pow_add,mul_comm]
  have hk10 : outer x hp ≤ 10*mid x hp := l2wbrOut_le (foldedScratchOracleTask.pars x)
  -- the context
  obtain ⟨hIn,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-⟩ := hLaid
  have cx : ∀ i (hi : i < 14), mem (gh.stop+i) = (passContext x hp gh.fr₀ gh.stop)[i]'(by
      simpa [passContext,slabArgVals,foldedScratchOracleTask] using hi) := fun i hi => hCtx i _
  have c5 : mem (gh.stop+5) = (x.s : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 5 (by norm_num)
  have c6 : mem (gh.stop+6) = (x.p : ℤ) := by
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using cx 6 (by norm_num)
  have lc : ∀ i < 14, ((gh.stop+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have l10 : ((gh.lay+10 : ℕ) : ℤ) ∈ live := by
    have := hLayL 10 (by norm_num) (by norm_num); push_cast; exact this
  -- sizes
  have hND : 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) ≤ l2wbvRootLine x hp := by
    rw [hN,hRL]; exact Nat.mul_le_mul_left _ (by omega)
  have hM12 : mid x hp ≤ 12^(mid x hp+outer x hp) :=
    le_trans (Nat.lt_pow_self (by norm_num : 1 < 12)).le (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hMM : mid x hp*mid x hp ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact Nat.mul_le_mul hM12 (by omega)
  have hR1 : 1 ≤ l2wbvRootLine x hp := l2wbvRootLine_pos x hp
  have hMR : mid x hp ≤ l2wbvRootLine x hp := by
    rw [hRL]; exact le_trans hM12 (Nat.le_mul_of_pos_right _ (by omega))
  have hsz0 : l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) 0 =
      12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) := by simp [l2wbrSize]
  have hsizes := l2wbr_sizes_done (12^(outer x hp)) (mid x hp) (2*mid x hp+1)
  rw [hsz0] at hsizes
  have hNpos : 1 ≤ 12^(outer x hp)*12^(mid x hp) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hNle : 12^(outer x hp)*12^(mid x hp) ≤ 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hDle : 2*mid x hp+1 ≤ 12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) :=
    Nat.le_mul_of_pos_left _ hNpos
  have hKle : 12^(outer x hp) ≤ 12^(outer x hp)*12^(mid x hp) :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num))
  have hPle : 12^(mid x hp) ≤ 12^(outer x hp)*12^(mid x hp) :=
    Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by norm_num))
  have hstop : gh.stop+14 ≤ gh.lay := hStopLay
  have h4M : 4^(mid x hp) ≤ l2wbrWord (foldedScratchOracleTask.pars x) := by
    show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000
    omega
  -- the time
  have hTot : 300+12*mid x hp+10*pcW x hp+12*outer x hp+12*mid x hp+
      Cc.C*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)+1)+
      l2wbrLoopT Cs.C (12^(outer x hp)) (mid x hp) (2*mid x hp+1) ≤
      (3000+2*Cc.C+2*Cs.C)*l2wbvRootLine x hp := by
    unfold l2wbrLoopT
    have e1 : (3000+2*Cc.C+2*Cs.C)*l2wbvRootLine x hp = 3000*l2wbvRootLine x hp+
        Cc.C*(2*l2wbvRootLine x hp)+Cs.C*(2*l2wbvRootLine x hp) := by ring
    have e2 : mid x hp*(20*mid x hp+210+Cs.C)+Cs.C*(∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) =
        20*(mid x hp*mid x hp)+210*mid x hp+Cs.C*(mid x hp+∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) := by ring
    have f1 : Cc.C*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)+1) ≤ Cc.C*(2*l2wbvRootLine x hp) :=
      Nat.mul_le_mul_left _ (by omega)
    have f2 : Cs.C*(mid x hp+∑ s ∈ Finset.range (mid x hp),
        l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (s+1)) ≤ Cs.C*(2*l2wbvRootLine x hp) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [e1,e2]
    omega
  have hWn : 1000*(mid x hp+outer x hp)+10107*mid x hp+21000 ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+
      outer x hp))+4^(mid x hp)+10107*mid x hp+1000*(mid x hp+outer x hp)+21000 := by
    linarith [Nat.zero_le (8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))), Nat.zero_le (4^(mid x hp))]
  have hWb : ∀ z ≤ 1000*(mid x hp+outer x hp)+10107*mid x hp+21000, (z : ℤ) ≤ lim.word :=
    fun z hz => le_trans (by exact_mod_cast hz.trans hWn) hWd'
  have hclogM : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
  have hsc : 2*(12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1)) ≤
      2*(12^(mid x hp+outer x hp)*(2*mid x hp+1)) := by rw [hN]
  have he1 : e+1+12^(outer x hp)*12^(mid x hp)*(2*mid x hp+1) ≤ lim.space := by omega
  have hlaye : gh.lay+11 ≤ e := by
    have : 1 ≤ 12^(mid x hp+outer x hp) := Nat.one_le_pow _ _ (by norm_num)
    omega
  refine IMeets.of_body hb0 ?_
  unfold l2wbrDriver
  have f0 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 0 = ((gh.lay : ℕ) : ℤ) := by
    simp [frame]
  have f1 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 1 = ((tb : ℕ) : ℤ) := by
    simp [frame]
  have f2 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 2 = w := by simp [frame]
  have f3 : (⟨frame [(gh.lay : ℤ),(tb : ℤ),w,(e : ℤ)],mem⟩ : State).loc 3 = ((e : ℕ) : ℤ) := by
    simp [frame]
  -- `4 := stop`
  refine IEnds.setG (x := 4) (ESR.load (ESR.addN (ESR.var f0) (ESR.const (n := 10) (hWc 10 (by norm_num)))
    (hW _ (by omega))) (by omega) (by exact h10) l10)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ1 a1 o1 n1 => ?_
  -- `5 := M`
  have hclog := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (μ := σ1.mem) (r := live) (s := x.s)
    (q := x.p) (B := l2wbrWord (foldedScratchOracleTask.pars x)) hb1 hWw h4M
    (by show 4 ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
  refine IEnds.callG (x := 5) hclog
    (.cons (ESR.load (ESR.addN (ESR.var a1) (ESR.const (n := 5) (hWc 5 (by norm_num))) (hW _ (by omega)))
      (by omega) (by rw [n1]; exact c5) (lc 5 (by norm_num)))
    (.cons (ESR.load (ESR.addN (ESR.var a1) (ESR.const (n := 6) (hWc 6 (by norm_num))) (hW _ (by omega)))
      (by omega) (by rw [n1]; exact c6) (lc 6 (by norm_num))) .nil)) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret μ' r1 ⟨c1,c2,c3⟩ σ2 a2 o2 n2 => ?_
  have a2' : σ2.loc 5 = ((mid x hp : ℕ) : ℤ) := a2.trans c1
  -- `6 := T`
  obtain ⟨hTiff,hT11,hMT⟩ := pcCeil_facts (mid x hp) _ (pcW_eq x hp)
  have hceil := l2wbk_ceil_imeets (lim := lim) (P := P) (d := d+1) (μ := σ2.mem) (r := r1) (M := mid x hp)
    (T := pcW x hp) (B := l2wbrWord (foldedScratchOracleTask.pars x)) hb2 hWw hTiff
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
    (by show _ ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp))+4^(mid x hp)+10107*mid x hp+
      1000*(mid x hp+outer x hp)+21000; omega)
  refine IEnds.callG (x := 6) hceil (.cons (ESR.var a2') .nil) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret' μ'' r2 ⟨g1,g2,g3⟩ σ3 a3 o3 n3 => ?_
  have a3' : σ3.loc 6 = ((pcW x hp : ℕ) : ℤ) := a3.trans g1
  have hm3 : σ3.mem = mem := by rw [n3,g2,n2,c2,n1]
  -- `6 := k`
  refine IEnds.setG (x := 6) ((ESR.subN (ESR.var a3') (ESR.var ((o3 5 (by omega)).trans a2')) hMT
      (hWb _ (by omega))).l2wbrTo (z' := ((outer x hp : ℕ) : ℤ)) (by rw [hpcW,Nat.add_sub_cancel_left]))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ4 a4 o4 n4 => ?_
  have a45 : σ4.loc 5 = ((mid x hp : ℕ) : ℤ) := (o4 5 (by omega)).trans ((o3 5 (by omega)).trans a2')
  -- `7 := D`
  refine IEnds.setG (x := 7) ((ESR.addN (ESR.addN (ESR.var a45) (ESR.var a45) (hWb _ (by omega)))
      (ESR.const (n := 1) (hWc 1 (by norm_num))) (hWb _ (by omega))).l2wbrTo
      (z' := ((2*mid x hp+1 : ℕ) : ℤ)) (by congr 1; ring))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ5 a5 o5 n5 => ?_
  -- `8 := 12^k`
  refine IEnds.setG (x := 8) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ6 a6 o6 n6 => ?_
  have a66 : σ6.loc 6 = ((outer x hp : ℕ) : ℤ) := (o6 6 (by omega)).trans ((o5 6 (by omega)).trans a4)
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r2) (i := 9) (a := 8) (c := 12)
    (t := outer x hp) (hi := v 6) (by norm_num) (by norm_num) (by rw [a6]; simp)
    (fun τ hm ho => (ESR.var (lim := lim) (r := r2) ((ho 6 (by omega) (by omega)).trans a66)))
    (hW _ (by omega)) (hWb _ (by omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ7 r7 ⟨b8,b9,bo7,bm7,hr7⟩
  subst r7
  -- `10 := 12^M`
  refine IEnds.setG (x := 10) (ESR.const (n := 1) (hWc 1 (by norm_num)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ8 a8 o8 n8 => ?_
  have a85 : σ8.loc 5 = ((mid x hp : ℕ) : ℤ) :=
    (o8 5 (by omega)).trans ((bo7 5 (by omega) (by omega)).trans ((o6 5 (by omega)).trans
      ((o5 5 (by omega)).trans a45)))
  refine IEnds.seq _ (l2wbr_pow_iends (lim := lim) (P := P) (d := d) (r := r2) (i := 9) (a := 10) (c := 12)
    (t := mid x hp) (hi := v 5) (by norm_num) (by norm_num) (by rw [a8]; simp)
    (fun τ hm ho => (ESR.var (lim := lim) (r := r2) ((ho 5 (by omega) (by omega)).trans a85)))
    (hW _ (by omega)) (hWb _ (by omega))) ?_
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ9 r9 ⟨b10,b9',bo9,bm9,hr9⟩
  subst r9
  -- `11 := (w = 1)`
  have a92 : σ9.loc 2 = w := by
    rw [bo9 2 (by omega) (by omega),o8 2 (by omega),bo7 2 (by omega) (by omega),o6 2 (by omega),
      o5 2 (by omega),o4 2 (by omega),o3 2 (by omega),o2 2 (by omega),o1 2 (by omega)]
    exact f2
  refine IEnds.seq 6 (l2wbr_side_iends (lim := lim) (P := P) (d := d) (r := r2) a92 (hWc 1 (by norm_num)))
    ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ10 r10 ⟨s11,so10,sm10,hr10⟩
  subst r10
  -- `12 := N`
  have a108 : σ10.loc 8 = ((12^(outer x hp) : ℕ) : ℤ) := by
    rw [so10 8 (by omega),bo9 8 (by omega) (by omega),o8 8 (by omega)]; exact b8
  have a1010 : σ10.loc 10 = ((12^(mid x hp) : ℕ) : ℤ) := by rw [so10 10 (by omega)]; exact b10
  refine IEnds.setG (x := 12) (ESR.mulN (ESR.var a108) (ESR.var a1010) (hW _ (by omega)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ11 a11 o11 n11 => ?_
  -- registers at `σ11`
  have hm11 : σ11.mem = mem := by rw [n11,sm10,bm9,n8,bm7,n6,n5,n4,hm3]
  have r1' : σ11.loc 1 = ((tb : ℕ) : ℤ) := by
    rw [o11 1 (by omega),so10 1 (by omega),bo9 1 (by omega) (by omega),o8 1 (by omega),
      bo7 1 (by omega) (by omega),o6 1 (by omega),o5 1 (by omega),o4 1 (by omega),o3 1 (by omega),
      o2 1 (by omega),o1 1 (by omega)]; exact f1
  have r3' : σ11.loc 3 = ((e : ℕ) : ℤ) := by
    rw [o11 3 (by omega),so10 3 (by omega),bo9 3 (by omega) (by omega),o8 3 (by omega),
      bo7 3 (by omega) (by omega),o6 3 (by omega),o5 3 (by omega),o4 3 (by omega),o3 3 (by omega),
      o2 3 (by omega),o1 3 (by omega)]; exact f3
  have r5' : σ11.loc 5 = (((mid x hp) : ℕ) : ℤ) :=
    (o11 5 (by omega)).trans ((so10 5 (by omega)).trans ((bo9 5 (by omega) (by omega)).trans a85))
  have r7' : σ11.loc 7 = (((2*mid x hp+1) : ℕ) : ℤ) := by
    rw [o11 7 (by omega),so10 7 (by omega),bo9 7 (by omega) (by omega),o8 7 (by omega),
      bo7 7 (by omega) (by omega),o6 7 (by omega)]; exact a5
  have r8' : σ11.loc 8 = (((12^(outer x hp)) : ℕ) : ℤ) := (o11 8 (by omega)).trans a108
  have r11' : σ11.loc 11 = if decide (w = 1) = true then 1 else 0 := (o11 11 (by omega)).trans s11
  -- the copy
  have hNz : (12 : ℤ)^(outer x hp)*12^(mid x hp) = 12^(mid x hp+outer x hp) := by rw [pow_add,mul_comm]
  have hsrc : oracleLightDenseSpan r2 ((tb+1 : ℕ) : ℤ) ((12^(outer x hp)*12^(mid x hp) : ℕ) : ℤ) := by
    intro i h0 hi
    have := hspan (i+1) (by omega) (by push_cast at hi ⊢; linarith [hNz])
    rw [show ((tb+1 : ℕ) : ℤ)+i = (tb : ℤ)+(i+1) by push_cast; ring]
    exact g3 (c3 this)
  have hcopy := Cc.spec (base+3) P hIC lim (d+1) σ11.mem r2 (tb+1) (e+1) (12^(outer x hp)*12^(mid x hp))
    (2*mid x hp+1) hsrc (by omega) (by omega) (by omega) (by omega) hsw (hWc 1 (by norm_num))
  refine IEnds.callG (x := 13) hcopy
    (.cons (ESR.addN (ESR.var r1') (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega)))
    (.cons (ESR.addN (ESR.var r3') (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega)))
    (.cons (ESR.var a11) (.cons (ESR.var r7') .nil)))) hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun ret3 μc rc ⟨hrc,hfc,hsc',hvc⟩ σ12 a12 o12 n12 => ?_
  -- `14 := e+1 ; 15 := N ; 16 := 1`
  refine IEnds.setG (x := 14) (ESR.addN (ESR.var ((o12 3 (by omega)).trans r3'))
    (ESR.const (n := 1) (hWc 1 (by norm_num))) (hW _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 a13 o13 n13 => ?_
  refine IEnds.setG (x := 15) (ESR.var ((o13 12 (by omega)).trans ((o12 12 (by omega)).trans a11)))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ14 a14 o14 n14 => ?_
  refine IEnds.setG (x := 16) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 a15 o15 n15 => ?_
  have hreg : ∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → σ15.loc y = σ11.loc y :=
    fun y h13 h14 h15 h16 => (o15 y h16).trans ((o14 y h15).trans ((o13 y h14).trans (o12 y h13)))
  have hm15 : σ15.mem = μc := by rw [n15,n14,n13,n12]
  -- the loop
  have hrawB' : ∀ c < (12^(outer x hp))*12^(mid x hp), |(fun c => mem (tb+1+c)) c| ≤ ((l2wbvRawBound x hp : ℕ) : ℤ) :=
    fun c hc => hrawB c (by omega)
  have hWp : 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp)) ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+
      outer x hp))+4^(mid x hp)+10107*mid x hp+1000*(mid x hp+outer x hp)+21000 := by
    linarith [Nat.zero_le (4^(mid x hp))]
  have hV : ∀ t < mid x hp, ∀ i < l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) t,
      8*|l2wbrV (decide (w = 1)) (fun c => mem (tb+1+c)) (2*mid x hp+1) t i| ≤ lim.word := by
    intro t ht i hi
    have hb := l2wbrV_bound_done (decide (w = 1)) (fun c => mem (tb+1+c)) (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (l2wbvRawBound x hp)
      hrawB' t ht.le i hi
    have h8 : 8*(8^t*l2wbvRawBound x hp) ≤ 8^(mid x hp)*((x.p+1)^2*16^(mid x hp+outer x hp)) := by
      rw [← mul_assoc,← pow_succ']; exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ht) le_rfl
    calc 8*|l2wbrV (decide (w = 1)) (fun c => mem (tb+1+c)) (2*mid x hp+1) t i|
        ≤ 8*((8^t*l2wbvRawBound x hp : ℕ) : ℤ) := by linarith
      _ = ((8*(8^t*l2wbvRawBound x hp) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ lim.word := le_trans (by exact_mod_cast h8.trans hWp) hWd'
  have hsz0z : ((l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) 0 : ℕ) : ℤ) =
      ((12^(outer x hp)*12^(mid x hp) : ℕ) : ℤ)*(((2*mid x hp+1) : ℕ) : ℤ) := by rw [hsz0]; push_cast; ring
  refine IEnds.seq _ (l2wbr_loop_iends (lim := lim) (P := P) (d := d) Cs hIS (σ := σ15) (r := rc)
    (decide (w = 1)) (fun c => mem (tb+1+c)) e (12^(outer x hp)) (mid x hp) (2*mid x hp+1)
    (by omega) (Nat.one_le_pow _ _ (by norm_num)) (by omega) (by rw [hsz0]; omega) hsw (hWc 64 (by norm_num)) hV
    ((hreg 5 (by omega) (by omega) (by omega) (by omega)).trans r5')
    ((hreg 7 (by omega) (by omega) (by omega) (by omega)).trans r7')
    ((hreg 8 (by omega) (by omega) (by omega) (by omega)).trans r8')
    ((hreg 11 (by omega) (by omega) (by omega) (by omega)).trans r11')
    ((o15 14 (by omega)).trans ((o14 14 (by omega)).trans a13))
    ((o15 15 (by omega)).trans a14)
    (a15.trans (by simp))
    (fun j hj => by
      rw [hm15,hvc j (by rw [hsz0] at hj; exact hj),hm11]; simp [l2wbrV])
    (by rw [hsz0z]; exact hsc')) ?_ (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σL rL ⟨iR,i14,i15,i16,irs,ifr,idat,ispan⟩
  have hcb := l2wbrCur_bot e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)
  have hct := l2wbrCur_top e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) le_rfl
  have hc1 : e+1 ≤ l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by have := l2wbrCur_eq e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp); omega
  have hsM : l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := by simp [l2wbrSize]
  have hsz : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp)*2^(mid x hp)*(2*mid x hp+1) = l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by
    unfold l2wbrSize; rw [show (4:ℕ)^(mid x hp) = 2^(mid x hp)*2^(mid x hp) by rw [← mul_pow]; norm_num]; ring
  have hp2 : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp)*2^(mid x hp) ≤ l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := hsz ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hp1 : (12^(outer x hp))*12^((mid x hp)-(mid x hp))*2^(mid x hp) ≤ l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) :=
    le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_two_pow)) hp2
  have hSMs : l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) ≤ lim.space := by rw [hsz0] at hct; omega
  have l7L : σL.loc 7 = (((2*mid x hp+1) : ℕ) : ℤ) :=
    (iR 7 (by norm_num)).trans ((hreg 7 (by omega) (by omega) (by omega) (by omega)).trans r7')
  have hval : ESR lim σL rL (v 14 +' v 15 *' v 16 *' v 16 *' v 7) (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)) : ℕ) : ℤ) :=
    (ESR.addN (ESR.var i14) (ESR.mulN (ESR.mulN (ESR.mulN (ESR.var i15) (ESR.var i16)
      (hW _ (by omega))) (ESR.var i16) (hW _ (by omega))) (ESR.var l7L) (hW _ (by omega)))
      (hW _ (by omega))).l2wbrTo (by rw [hsz])
  have hadr : ESR lim σL rL (v 14 -' k 1) (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1) : ℕ) : ℤ) :=
    ESR.subN (ESR.var i14) (ESR.const (n := 1) (hWc 1 (by norm_num))) (by omega) (hW _ (by omega))
  refine IEnds.storeG hadr hval (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σS hlS hmS hoS => ?_
  refine IEnds.l2wbrSetJ (x := 0) (ESR.subN (ESR.var (by rw [hlS]; exact i14))
    (ESR.const (n := 1) (hWc 1 (by norm_num))) (by omega) (hW _ (by omega))) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σF aF oF nF => ?_
  refine ⟨l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1,l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp),aF,by omega,by omega,?_,?_,?_,?_⟩
  · show _ ≤ e+(2*(12^(mid x hp+outer x hp)*(2*mid x hp+1))+mid x hp+4)
    rw [hsz0] at hct; omega
  · exact fun z hz => Set.mem_insert_of_mem _ (irs (hrc (g3 (c3 hz))))
  · intro z hz
    rw [nF,hoS z (by omega),ifr z (by omega),hm15,hfc z (by rw [hsz0] at hcb; omega),hm11]
  · intro raw hraw
    have hRS : l2wbvRootsSize x hp = l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := hsM.symm
    refine ⟨by rw [hRS]; omega,by rw [nF,hmS],?_,?_⟩
    · intro i h0 hi
      rw [hRS] at hi
      rcases eq_or_lt_of_le h0 with h|h
      · subst h; simp
      · apply Set.mem_insert_of_mem
        have := ispan (i-1) (by omega) (by omega)
        rwa [show (((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) : ℕ) : ℤ))+(i-1) = ((((l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1) : ℕ) : ℤ))+i by
          push_cast [Nat.cast_sub (show 1 ≤ l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) by omega)]; ring] at this
    · intro ch o deg hdeg
      have h1 : l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch+1 ≤ 12^(outer x hp)*4^(mid x hp) := by
        have ha := Nat.mul_le_mul (Nat.succ_le_of_lt (l2wbr_outerIdx_lt o)) (le_refl (4^(mid x hp)))
        have hb := l2wbr_chMask_lt ch
        rw [Nat.succ_mul] at ha; omega
      have h2 := Nat.mul_le_mul h1 (le_refl (2*mid x hp+1))
      rw [Nat.add_mul,one_mul] at h2
      have hidx : (l2wbvOuterIdx o*4^(mid x hp)+l2wbvChMask ch)*(2*mid x hp+1)+deg < l2wbrSize (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp) := by rw [hsM]; omega
      rw [show ∀ q, l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)-1+1+q = l2wbrCur e (12^(outer x hp)) (mid x hp) (2*mid x hp+1) (mid x hp)+q from fun q => by omega,nF,hoS _ (by omega),idat _ hidx]
      exact l2wbr_final (decide (w = 1)) raw (fun c => mem (tb+1+c)) (fun a => hraw a) ch o deg hdeg
end
end Frontier
end APSPResearch

end
