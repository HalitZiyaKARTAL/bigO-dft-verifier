import Submission.M112
import Submission.M113
import Submission.M114
import Submission.M117
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M73
import Submission.M75
import Submission.M78
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the job prefix loop (`H2cjsPrefJ`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjs_pre_succ (f : ℕ → ℕ) (j : ℕ) : h2q3cjsPre f (j+1) = h2q3cjsPre f j+f j := by
  simp [h2q3cjsPre, List.range_succ]

theorem h2q3cjs_pre_mono (f : ℕ → ℕ) {j j' : ℕ} (h : j ≤ j') : h2q3cjsPre f j ≤ h2q3cjsPre f j' := by
  induction j', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [h2q3cjs_pre_succ]; omega

theorem h2q3cjs_lay_facts (y : H2cjsLay) :
    y.cn+(y.L+1) ≤ y.ct ∧ y.ct+3*(y.L+1) = y.qb ∧ y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧
    y.zt+y.N = y.rcd ∧ y.rcd+4 = y.top := by
  simp only [H2cjsLay.cn, H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S,
    H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd, H2cjsLay.top]
  exact ⟨by omega, trivial, trivial, trivial, trivial, trivial⟩

/-- The invariant of the job prefix loop before round `j`. -/
def H2cjsPJInv (y : H2cjsLay) (f : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ x, x ≠ 25 → x ≠ 26 → x ≠ 27 → σ.loc x = σ0.loc x) ∧ σ.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) ∧
  (∀ a, (a < y.ct ∨ y.ct+3*j ≤ a) → σ.mem a = σ0.mem a) ∧
  (∀ t < j, σ.mem (y.ct+3*t) = (f t : ℤ) ∧
    σ.mem (y.ct+3*t+1) = ((y.qb+h2q3cjsPre f t : ℕ) : ℤ) ∧
    σ.mem (y.ct+3*t+2) = ((y.rb2+2*h2q3cjsPre f t : ℕ) : ℤ)) ∧
  (∀ i < 3*j, ((y.ct+i : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem h2q3cjsPrefJ_proof : H2cjsPrefJ := by
  intro lim P d y f σ r hsw hR htop hf hsum
  obtain ⟨R2, R4, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h2q3cjs_lay_facts y
  have hW : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht) hsw
  have hpm : ∀ j, j ≤ y.L+1 → h2q3cjsPre f j ≤ y.N := fun j hj =>
    le_trans (h2q3cjs_pre_mono f hj) hsum
  have h0w : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) (hW y.top htop)
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc 25 0 } ∧ r' = r)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σa ra ⟨rfl, rfl⟩
  refine IEnds.mono (T := 200*(y.L+1)+50-2) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := 26) (hi := v 4 +' k 1)
    (I := H2cjsPJInv y f σ ra) (y.L+1) (fun _ => 50) ?_ ?_ ?_ ?_ (hW _ (by omega)) ?_
  · refine ⟨fun x hx1 hx2 hx3 => ?_, ?_, fun a _ => rfl, fun t ht => by omega, fun i hi => by omega,
      subset_rfl⟩
    · simp [Function.update_apply, hx1, hx2]
    · simp [h2q3cjsPre]
  · intro j σ1 r1 hj hji ⟨h1, h2, h3, h4, h5, h6⟩
    have e14 : σ1.loc 14 = (y.cn : ℤ) := by
      rw [h1 14 (by norm_num) (by norm_num) (by norm_num)]; exact R14
    have e20 : σ1.loc 20 = (y.ct : ℤ) := by
      rw [h1 20 (by norm_num) (by norm_num) (by norm_num)]; exact R20
    have e21 : σ1.loc 21 = (y.qb : ℤ) := by
      rw [h1 21 (by norm_num) (by norm_num) (by norm_num)]; exact R21
    have e22 : σ1.loc 22 = (y.rb2 : ℤ) := by
      rw [h1 22 (by norm_num) (by norm_num) (by norm_num)]; exact R22
    have hjL : j < y.L+1 := hj
    have hPj := hpm j (by omega)
    have hPj1 := hpm (j+1) (by omega)
    rw [h2q3cjs_pre_succ] at hPj1
    have hfj : σ1.mem (y.cn+j) = (f j : ℤ) := by
      rw [h3 _ (Or.inl (by omega))]; exact (hf j hjL).1
    have hfl : ((y.cn+j : ℕ) : ℤ) ∈ r1 := h6 (hf j hjL).2
    have a14 : (v 14 +' v 26).val σ1 = ((y.cn+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e14, hji]
    refine IEnds.mono (T := 50) ?_ le_rfl (fun _ _ h => h)
    refine IEnds.h2crLd (z := y.cn+j) (w := (f j : ℤ)) (a := v 14 +' v 26) a14
      ?_ (by omega) hfj (by decide) hfl (by simp [Expr.cost]) ?_
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Op.eval, Expr.val, e14, hji]
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hW _ (by omega)
    obtain ⟨σL, hσL⟩ : ∃ σL : State, σL = { σ1 with loc := Function.update σ1.loc 27 (f j : ℤ) } :=
      ⟨_, rfl⟩
    rw [← hσL]
    have lL : ∀ x, x ≠ 27 → σL.loc x = σ1.loc x := fun x hx => by
      simp [hσL, Function.update_apply, hx]
    have l27 : σL.loc 27 = (f j : ℤ) := by simp [hσL]
    have mL : σL.mem = σ1.mem := by rw [hσL]
    have g20 : σL.loc 20 = (y.ct : ℤ) := by rw [lL 20 (by norm_num)]; exact e20
    have g21 : σL.loc 21 = (y.qb : ℤ) := by rw [lL 21 (by norm_num)]; exact e21
    have g22 : σL.loc 22 = (y.rb2 : ℤ) := by rw [lL 22 (by norm_num)]; exact e22
    have g25 : σL.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) := by rw [lL 25 (by norm_num)]; exact h2
    have g26 : σL.loc 26 = (j : ℤ) := by rw [lL 26 (by norm_num)]; exact hji
    have h3w : (3 : ℕ) ≤ lim.space := by omega
    have base0 : ∀ (σ' : State) (rr : Set ℤ), σ'.loc 20 = (y.ct : ℤ) → σ'.loc 26 = (j : ℤ) →
        ESR lim σ' rr (v 20 +' k 3 *' v 26) ((y.ct+3*j : ℕ) : ℤ) := fun σ' rr h20 h26 =>
      ESR.addN (ESR.var h20) (ESR.mulN (ESR.const (hW 3 h3w)) (ESR.var h26)
        (hW _ (by omega))) (hW _ (by omega))
    have hK : ∀ c : ℕ, c ≤ 2 → ∀ (σ' : State) (rr : Set ℤ), σ'.loc 20 = (y.ct : ℤ) →
        σ'.loc 26 = (j : ℤ) → ESR lim σ' rr (v 20 +' k 3 *' v 26 +' k c) ((y.ct+3*j+c : ℕ) : ℤ) :=
      fun c hc σ' rr h20 h26 =>
        ESR.addN (base0 σ' rr h20 h26) (ESR.const (hW c (by omega))) (hW _ (by omega))
    refine IEnds.h2crStore (b := y.ct+3*j) (z := (f j : ℤ)) (base0 _ _ g20 g26) (ESR.var l27)
      (by omega) (by simp only [Expr.cost]; omega) ?_
    refine IEnds.h2crStore (b := y.ct+3*j+1) (z := ((y.qb+h2q3cjsPre f j : ℕ) : ℤ))
      (hK 1 (by omega) _ _ g20 g26) (ESR.addN (ESR.var g21) (ESR.var g25) (hW _ (by omega)))
      (by omega) (by simp only [Expr.cost]; omega) ?_
    refine IEnds.h2crStore (b := y.ct+3*j+2) (z := ((y.rb2+2*h2q3cjsPre f j : ℕ) : ℤ))
      (hK 2 (by omega) _ _ g20 g26) (ESR.addN (ESR.var g22)
        (ESR.mulN (ESR.const (hW 2 (by omega))) (ESR.var g25) (hW _ (by omega)))
        (hW _ (by omega)))
      (by omega) (by simp only [Expr.cost]; omega) ?_
    refine IEnds.h2crSetLast (z := ((h2q3cjsPre f j + f j : ℕ) : ℤ))
      (ESR.addN (ESR.var g25) (ESR.var l27) (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
    have eB : ∀ a, a ≠ y.ct+3*j → a ≠ y.ct+3*j+1 → a ≠ y.ct+3*j+2 →
        (Function.update (Function.update (Function.update σL.mem (y.ct+3*j) (f j : ℤ))
          (y.ct+3*j+1) ((y.qb+h2q3cjsPre f j : ℕ) : ℤ)) (y.ct+3*j+2)
          ((y.rb2+2*h2q3cjsPre f j : ℕ) : ℤ)) a = σ1.mem a := fun a h0 h1' h2' => by
      simp [Function.update_apply, h0, h1', h2', mL]
    refine ⟨by simp [hσL, Function.update_apply, hji], ?_⟩
    refine ⟨fun x hx1 hx2 hx3 => ?_, ?_, fun a ha => ?_, fun t ht => ?_, fun i hi => ?_, ?_⟩
    · simp [Function.update_apply, hx1, hx2, hx3, lL x hx3, h1 x hx1 hx2 hx3]
    · simp [h2q3cjs_pre_succ]
    · have e := eB a (by omega) (by omega) (by omega)
      rw [h3 a (by omega)] at e
      exact e
    · by_cases htj : t < j
      · obtain ⟨u0, u1, u2⟩ := h4 t htj
        refine ⟨?_, ?_, ?_⟩
        · show (Function.update _ _ _ _) = _
          rw [eB _ (by omega) (by omega) (by omega)]; exact u0
        · show (Function.update _ _ _ _) = _
          rw [eB _ (by omega) (by omega) (by omega)]; exact u1
        · show (Function.update _ _ _ _) = _
          rw [eB _ (by omega) (by omega) (by omega)]; exact u2
      · have : t = j := by omega
        subst this
        refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update_apply]
    · simp only [Set.mem_insert_iff]
      by_cases hij : i < 3*j
      · exact Or.inr (Or.inr (Or.inr (h5 i hij)))
      · have : i = 3*j ∨ i = 3*j+1 ∨ i = 3*j+2 := by omega
        rcases this with rfl | rfl | rfl
        · right; right; left; push_cast; ring
        · right; left; push_cast; ring
        · left; push_cast; ring
    · intro z hz
      simp only [Set.mem_insert_iff]
      exact Or.inr (Or.inr (Or.inr (h6 hz)))
  · intro σ1 r1 h31 ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨fun x hx => h1 x (by omega) (by omega) (by omega), h3, fun j hj => h4 j (by omega),
      h5, h6⟩
  · intro j σ1 r1 hj hji ⟨h1, h2, h3, h4, h5, h6⟩
    have e4 : σ1.loc 4 = (y.L : ℤ) := by rw [h1 4 (by norm_num) (by norm_num) (by norm_num)]; exact R4
    refine ⟨?_, ?_, reads_reg (by simp [oracleNativeRegisterExpr])⟩
    · refine ⟨trivial, ?_, ?_⟩
      · change ((1 : ℕ) : ℤ) ≤ lim.word
        exact hW 1 (by omega)
      · simp only [Op.eval, Expr.val, e4]
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast hW (y.L+1) (by omega)
    · simp [Expr.val, Op.eval, e4]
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
# H2 / Q3, c1' `jobs`, JB: the request prefix loop (`H2cjsPrefZ`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The inner loop of the prefix over requests: `zt+s+t := z` for `t < c`
(registers `zt = 23`, `s = 25`, `z = 26`, `c = 27`, counter `28`). -/
def h2q3cjsPZinner : Stmt := Stmt.for 28 (v 27) (.store (v 23 +' v 25 +' v 28) (v 26))

theorem h2q3cjsPZinner_iends {σ : State} {r : Set ℤ} {a c zz : ℕ} {zt s : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (h23 : σ.loc 23 = zt) (h25 : σ.loc 25 = s) (h26 : σ.loc 26 = zz) (h27 : σ.loc 27 = c)
    (ha : a = zt+s) (hroom : a+c ≤ lim.space) :
    IEnds lim P d h2q3cjsPZinner σ r (20*c+10) fun σ' r' =>
      (∀ x, x ≠ 28 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if a ≤ w ∧ w < a+c then (zz : ℤ) else σ.mem w) ∧
      (∀ i < c, ((a+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.forVar (fun j σ1 r1 => (∀ x, x ≠ 28 → σ1.loc x = σ.loc x) ∧
      (∀ w, σ1.mem w = if a ≤ w ∧ w < a+j then (zz : ℤ) else σ.mem w) ∧
      (∀ i < j, ((a+i : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) c (fun _ => 12) ?_ ?_ ?_ ?_ (hW c (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun w => ?_, fun i hi => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx]
    · simp
  · intro j σ1 r1 hj hj28 ⟨h1, h2, h3, h4⟩
    have e23 : σ1.loc 23 = zt := by rw [h1 23 (by norm_num)]; exact h23
    have e25 : σ1.loc 25 = s := by rw [h1 25 (by norm_num)]; exact h25
    have e26 : σ1.loc 26 = zz := by rw [h1 26 (by norm_num)]; exact h26
    have hav : (v 23 +' v 25 +' v 28).val σ1 = ((a+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e23, e25, hj28, ha]
    have hajW : ((a+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    have hzsW : (zt+s : ℤ) ≤ lim.word := by
      have := hW (zt+s) (by omega); push_cast at this; exact this
    refine IEnds.mono (T := 12) (IEnds.store (a := v 23 +' v 25 +' v 28) (e := v 26)
      (Q := fun σ' r' => σ' = { σ1 with mem := Function.update σ1.mem (a+j) (zz : ℤ) } ∧
        r' = insert ((a+j : ℕ) : ℤ) r1) ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide))
      (by simp [Expr.cost]) ?_) le_rfl ?_
    · refine ⟨⟨trivial, trivial, ?_⟩, trivial, ?_⟩
      · simp only [Op.eval, Expr.val, e23, e25]
        rw [abs_of_nonneg (by positivity)]; exact hzsW
      · simp only [Op.eval, Expr.val, e23, e25, hj28]
        rw [abs_of_nonneg (by positivity)]
        have : ((zt : ℤ)+s+j) = ((a+j : ℕ) : ℤ) := by push_cast [ha]; ring
        rw [this]; exact hajW
    · exact trivial
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : a+j < lim.space)⟩
    · rw [hav, Int.toNat_natCast]
      simp [Expr.val, e26]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨by simp [hj28], fun x hx => ?_, fun w => ?_, fun i hi => ?_, ?_⟩
      · simp [Function.update_apply, hx, h1 x hx]
      · by_cases hz : w = a+j
        · subst hz
          simp [Function.update_apply]
        · simp only [Function.update_apply]
          rw [if_neg hz, h2 w]
          by_cases hz2 : a ≤ w ∧ w < a+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]
      · by_cases hi' : i < j
        · exact Set.mem_insert_of_mem _ (h3 i hi')
        · have : i = j := by omega
          subst this; exact Set.mem_insert _ _
      · exact h4.trans (Set.subset_insert _ _)
  · intro σ1 r1 h28 ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · intro j σ1 r1 hj h28 ⟨h1, h2, h3, h4⟩
    have e27 : σ1.loc 27 = c := by rw [h1 27 (by norm_num)]; exact h27
    exact ⟨trivial, by simpa [Expr.val] using e27, reads_reg (by decide)⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith

theorem h2q3cjs_sum_pre (f : ℕ → ℕ) (n : ℕ) : ∑ j ∈ Finset.range n, f j = h2q3cjsPre f n := by
  induction n with
  | zero => simp [h2q3cjsPre]
  | succ n ih => rw [Finset.sum_range_succ, ih, h2q3cjs_pre_succ]

/-- The invariant of the request prefix loop before round `j`. -/
def h2q3cjsPZI (y : H2cjsLay) (f : ℕ → ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ1 : State)
    (r1 : Set ℤ) : Prop :=
  (∀ x, x < 25 → σ1.loc x = σ0.loc x) ∧ σ1.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) ∧
  (∀ z < y.q, σ1.mem (y.cz+z) =
    if z < j then ((h2q3cjsPre f z : ℕ) : ℤ) else (f z : ℤ)) ∧
  (∀ w, (w < y.cz ∨ y.cz+y.q ≤ w) → (w < y.zt ∨ y.zt+y.N ≤ w) → σ1.mem w = σ0.mem w) ∧
  (∀ z < j, ∀ t < f z, σ1.mem (y.zt+h2q3cjsPre f z+t) = (z : ℤ)) ∧
  (∀ c < h2q3cjsPre f j, ((y.zt+c : ℕ) : ℤ) ∈ r1) ∧ r0 ⊆ r1

theorem h2q3cjsPrefZ_proof : H2cjsPrefZ := by
  intro lim P d y f σ r hsw hR htop hf hsum
  obtain ⟨R2, R4, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h2q3cjs_lay_facts y
  have hcz : y.cz+y.q ≤ y.zt := by
    simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S,
      H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt]
    omega
  have hW : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht) hsw
  have hpm : ∀ j, j ≤ y.q → h2q3cjsPre f j ≤ y.N := fun j hj =>
    le_trans (h2q3cjs_pre_mono f hj) (le_of_eq hsum)
  have h0w : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) (hW y.top htop)
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc 25 0 } ∧ r' = r)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σa ra ⟨rfl, rfl⟩
  refine IEnds.mono (T := 200*(y.q+y.N)+50-2) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := 26) (hi := v 12)
    (I := h2q3cjsPZI y f σ ra) y.q (fun j => 20*f j+100) ?_ ?_ ?_ ?_ (hW _ (by omega)) ?_
  · refine ⟨fun x hx => ?_, ?_, fun z hz => ?_, fun w _ _ => rfl, fun z hz => by omega,
      fun c hc => by simp [h2q3cjsPre] at hc, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 26 by omega, show x ≠ 25 by omega]
    · simp [h2q3cjsPre]
    · simp only [Nat.not_lt_zero, if_false]
      exact (hf z hz).1
  · intro j σ1 r1 hj hji ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have e15 : σ1.loc 15 = (y.cz : ℤ) := by rw [h1 15 (by norm_num)]; exact R15
    have e23 : σ1.loc 23 = (y.zt : ℤ) := by rw [h1 23 (by norm_num)]; exact R23
    have hPj := hpm j (by omega)
    have hPj1 := hpm (j+1) (by omega)
    rw [h2q3cjs_pre_succ] at hPj1
    have hfj : σ1.mem (y.cz+j) = (f j : ℤ) := by
      rw [h3 j hj]; simp
    have hfl : ((y.cz+j : ℕ) : ℤ) ∈ r1 := h7 (hf j hj).2
    have a15 : (v 15 +' v 26).val σ1 = ((y.cz+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e15, hji]
    refine IEnds.mono (T := 20*f j+100) ?_ le_rfl (fun _ _ h => h)
    refine IEnds.h2crLd (z := y.cz+j) (w := (f j : ℤ)) (a := v 15 +' v 26) a15
      ?_ (by omega) hfj (by decide) hfl (by simp [Expr.cost]) ?_
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Op.eval, Expr.val, e15, hji]
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hW _ (by omega)
    obtain ⟨σL, hσL⟩ : ∃ σL : State, σL = { σ1 with loc := Function.update σ1.loc 27 (f j : ℤ) } :=
      ⟨_, rfl⟩
    rw [← hσL]
    have lL : ∀ x, x ≠ 27 → σL.loc x = σ1.loc x := fun x hx => by
      simp [hσL, Function.update_apply, hx]
    have l27 : σL.loc 27 = (f j : ℤ) := by simp [hσL]
    have mL : σL.mem = σ1.mem := by rw [hσL]
    have g15 : σL.loc 15 = (y.cz : ℤ) := by rw [lL 15 (by norm_num)]; exact e15
    have g23 : σL.loc 23 = (y.zt : ℤ) := by rw [lL 23 (by norm_num)]; exact e23
    have g25 : σL.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) := by rw [lL 25 (by norm_num)]; exact h2
    have g26 : σL.loc 26 = (j : ℤ) := by rw [lL 26 (by norm_num)]; exact hji
    refine IEnds.h2crStore (b := y.cz+j) (z := ((h2q3cjsPre f j : ℕ) : ℤ))
      (ESR.addN (ESR.var g15) (ESR.var g26) (hW _ (by omega))) (ESR.var g25)
      (by omega) (by simp only [Expr.cost]; omega) ?_
    obtain ⟨σS, hσS⟩ : ∃ σS : State, σS = { σL with mem := Function.update σL.mem (y.cz+j) ((h2q3cjsPre f j : ℕ) : ℤ) } :=
      ⟨_, rfl⟩
    rw [← hσS]
    have lS : ∀ x, σS.loc x = σL.loc x := fun x => by rw [hσS]
    have s23 : σS.loc 23 = (y.zt : ℤ) := by rw [lS]; exact g23
    have s25 : σS.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) := by rw [lS]; exact g25
    have s26 : σS.loc 26 = (j : ℤ) := by rw [lS]; exact g26
    have s27 : σS.loc 27 = (f j : ℤ) := by rw [lS]; exact l27
    refine IEnds.seq (20*f j+10) (IEnds.mono (T := 20*f j+10)
      (h2q3cjsPZinner_iends (a := y.zt+h2q3cjsPre f j) (c := f j) (σ := σS)
        (r := insert ((y.cz+j : ℕ) : ℤ) r1) hsw s23 s25 s26 s27 rfl (by omega)) le_rfl
        (fun _ _ h => h)) ?_ (by simp only [Expr.cost]; omega)
    rintro σ' r' ⟨q1, q2, q3, q4⟩
    have p25 : σ'.loc 25 = ((h2q3cjsPre f j : ℕ) : ℤ) := by rw [q1 25 (by norm_num)]; exact s25
    have p27 : σ'.loc 27 = (f j : ℤ) := by rw [q1 27 (by norm_num)]; exact s27
    have p26 : σ'.loc 26 = (j : ℤ) := by rw [q1 26 (by norm_num)]; exact s26
    refine IEnds.h2crSetLast (z := ((h2q3cjsPre f j+f j : ℕ) : ℤ))
      (ESR.addN (ESR.var p25) (ESR.var p27) (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
    have mS : ∀ w, σS.mem w = if w = y.cz+j then ((h2q3cjsPre f j : ℕ) : ℤ) else σ1.mem w := by
      intro w; rw [hσS]; simp [Function.update_apply, mL]
    refine ⟨by simp [Function.update_apply, p26], ?_⟩
    simp only [h2q3cjsPZI]
    refine ⟨fun x hx => ?_, ?_, fun z hz => ?_, fun w hw1 hw2 => ?_, fun z hz t ht => ?_,
      fun c hc => ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 26 by omega, show x ≠ 25 by omega]
      rw [q1 x (by omega), lS, lL x (by omega), h1 x hx]
    · simp [h2q3cjs_pre_succ]
    · change σ'.mem (y.cz+z) = _
      rw [q2, if_neg (by omega), mS]
      by_cases hzj : z = j
      · subst hzj; simp
      · rw [if_neg (by omega), h3 z hz]
        by_cases hlt : z < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
    · change σ'.mem w = _
      rw [q2, if_neg (by omega), mS, if_neg (by omega), h4 w hw1 hw2]
    · change σ'.mem (y.zt+h2q3cjsPre f z+t) = _
      by_cases hzj : z < j
      · have := h5 z hzj t ht
        have hb := h2q3cjs_pre_mono f (show z+1 ≤ j by omega)
        rw [h2q3cjs_pre_succ] at hb
        rw [q2, if_neg (by omega), mS, if_neg (by omega), this]
      · have : z = j := by omega
        subst this
        rw [q2, if_pos ⟨by omega, by omega⟩]
    · rw [h2q3cjs_pre_succ] at hc
      by_cases hc' : c < h2q3cjsPre f j
      · exact q4 (Set.mem_insert_of_mem _ (h6 c hc'))
      · have := q3 (c-h2q3cjsPre f j) (by omega)
        have e : y.zt+h2q3cjsPre f j+(c-h2q3cjsPre f j) = y.zt+c := by omega
        rw [e] at this; exact this
    · exact h7.trans ((Set.subset_insert _ _).trans q4)
  · intro σ1 r1 h26 ⟨h1, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h1, h4, fun i hi => ⟨?_, h7 (hf i hi).2⟩, h5, fun c hc => h6 c (by rw [hsum]; exact hc), h7⟩
    rw [h3 i hi, if_pos hi]
  · intro j σ1 r1 hj hji ⟨h1, h2, h3, h4, h5, h6, h7⟩
    have e12 : σ1.loc 12 = (y.q : ℤ) := by rw [h1 12 (by norm_num)]; exact R12
    exact ⟨trivial, by simpa [Expr.val] using e12, reads_reg (by decide)⟩
  · have hs : ∑ j ∈ Finset.range y.q, (Expr.cost (v 12)+(20*f j+100)+7) =
        y.q*(Expr.cost (v 12)+107)+20*y.N := by
      have : ∀ j, Expr.cost (v 12)+(20*f j+100)+7 = (Expr.cost (v 12)+107)+20*f j := fun j => by ring
      simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← Finset.mul_sum, h2q3cjs_sum_pre, hsum]
      ring
    rw [hs]
    simp only [Expr.cost]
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
# H2 / Q3, c1' `jobs`, JB: pass 2, the counting math (slots and cells of the stream table)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

section

variable (g : H2cjsEnt → ℕ) (Sq : List H2cjsEnt)

/-- Entries of key `j`. -/
def h2q3cjsKc (j : ℕ) : ℕ := Sq.countP fun e => decide (g e = j)

/-- Earlier entries (before `k`) with key `j`. -/
def h2q3cjsKb (j k : ℕ) : ℕ := (Sq.take k).countP fun e => decide (g e = j)

/-- The generic slot: `off (key k) + #earlier entries of the same key`. -/
def h2q3cjsSl (k : ℕ) : ℕ :=
  h2q3cjsPre (h2q3cjsKc g Sq) (g (Sq.getD k (0,0,0,0))) + h2q3cjsKb g Sq (g (Sq.getD k (0,0,0,0))) k

theorem h2q3cjsCntJ_eq (j : ℕ) : h2q3cjsCntJ Sq j = h2q3cjsKc (·.2.1) Sq j := by
  simp [h2q3cjsKc, h2q3cjsCntJ, List.countP_eq_length_filter]

theorem h2q3cjsCntZ_eq (j : ℕ) : h2q3cjsCntZ Sq j = h2q3cjsKc (·.1) Sq j := by
  simp [h2q3cjsKc, h2q3cjsCntZ, List.countP_eq_length_filter]

theorem h2q3cjsSlot_eq (k : ℕ) : h2q3cjsSlot Sq k = h2q3cjsSl (·.2.1) Sq k := by
  have : h2q3cjsCntJ Sq = h2q3cjsKc (·.2.1) Sq := funext (h2q3cjsCntJ_eq Sq)
  simp [h2q3cjsSlot, h2q3cjsSl, h2q3cjsKb, this, List.countP_eq_length_filter]

theorem h2q3cjsCell_eq (k : ℕ) : h2q3cjsCellK Sq k = h2q3cjsSl (·.1) Sq k := by
  have : h2q3cjsCntZ Sq = h2q3cjsKc (·.1) Sq := funext (h2q3cjsCntZ_eq Sq)
  simp [h2q3cjsCellK, h2q3cjsSl, h2q3cjsKb, this, List.countP_eq_length_filter]

theorem h2q3cjsKb_succ {k : ℕ} {e : H2cjsEnt} (he : Sq[k]? = some e) (j : ℕ) :
    h2q3cjsKb g Sq j (k+1) = h2q3cjsKb g Sq j k + if g e = j then 1 else 0 := by
  unfold h2q3cjsKb
  rw [List.take_succ, he]
  simp [List.countP_append]

theorem h2q3cjsKb_mono (j : ℕ) {k k' : ℕ} (h : k ≤ k') (hk' : k' ≤ Sq.length) :
    h2q3cjsKb g Sq j k ≤ h2q3cjsKb g Sq j k' := by
  induction k', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨e, he⟩ : ∃ e, Sq[n]? = some e := ⟨Sq[n]'(by omega), by simp [List.getElem?_eq_getElem (by omega : n < Sq.length)]⟩
    rw [h2q3cjsKb_succ g Sq he]
    have := ih (by omega)
    omega

theorem h2q3cjsKb_full (j : ℕ) : h2q3cjsKb g Sq j Sq.length = h2q3cjsKc g Sq j := by
  simp [h2q3cjsKb, h2q3cjsKc]

theorem h2q3cjsKc_split (n : ℕ) (l : List H2cjsEnt) :
    (l.countP fun e => decide (g e < n+1)) =
      (l.countP fun e => decide (g e < n)) + l.countP fun e => decide (g e = n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy (g a) n with h | h | h
    · simp [h, show g a < n+1 by omega, show g a ≠ n by omega]; omega
    · simp [h]; omega
    · simp [show ¬ g a < n+1 by omega, show ¬ g a < n by omega, show g a ≠ n by omega]

/-- `Σ_{j<n} #key j = #{key < n}`. -/
theorem h2q3cjsKc_sum (n : ℕ) :
    h2q3cjsPre (h2q3cjsKc g Sq) n = Sq.countP fun e => decide (g e < n) := by
  induction n with
  | zero => simp [h2q3cjsPre]
  | succ n ih => rw [h2q3cjs_pre_succ, ih, h2q3cjsKc_split]; rfl

theorem h2q3cjsKc_total {n : ℕ} (h : ∀ e ∈ Sq, g e < n) :
    h2q3cjsPre (h2q3cjsKc g Sq) n = Sq.length := by
  rw [h2q3cjsKc_sum, List.countP_eq_length]
  simpa using h

/-- Entry `k` is counted in its key, after the earlier ones. -/
theorem h2q3cjsKb_lt_Kc {k : ℕ} {e : H2cjsEnt} (he : Sq[k]? = some e) :
    h2q3cjsKb g Sq (g e) k < h2q3cjsKc g Sq (g e) := by
  have hk : k < Sq.length := by
    by_contra h; rw [List.getElem?_eq_none (by omega)] at he; simp at he
  have h1 := h2q3cjsKb_succ g Sq he (g e)
  have h2 := h2q3cjsKb_mono g Sq (g e) (show k+1 ≤ Sq.length by omega) le_rfl
  have h3 := h2q3cjsKb_full g Sq (g e)
  simp at h1
  omega

theorem h2q3cjsSl_lt {n k : ℕ} (hg : ∀ e ∈ Sq, g e < n) {e : H2cjsEnt} (he : Sq[k]? = some e) :
    h2q3cjsSl g Sq k < Sq.length := by
  have hk : Sq.getD k (0,0,0,0) = e := by simp [List.getD_eq_getElem?_getD, he]
  unfold h2q3cjsSl
  rw [hk]
  have h1 := h2q3cjsKb_lt_Kc g Sq he
  have hmem : e ∈ Sq := List.mem_of_getElem? he
  have h2 : h2q3cjsPre (h2q3cjsKc g Sq) (g e+1) ≤ h2q3cjsPre (h2q3cjsKc g Sq) n :=
    h2q3cjs_pre_mono _ (by have := hg e hmem; omega)
  rw [h2q3cjs_pre_succ] at h2
  rw [h2q3cjsKc_total g Sq hg] at h2
  omega

theorem h2q3cjsSl_inj {k k' : ℕ} {e e' : H2cjsEnt} (he : Sq[k]? = some e) (he' : Sq[k']? = some e')
    (h : h2q3cjsSl g Sq k = h2q3cjsSl g Sq k') : k = k' := by
  have hk : Sq.getD k (0,0,0,0) = e := by simp [List.getD_eq_getElem?_getD, he]
  have hk' : Sq.getD k' (0,0,0,0) = e' := by simp [List.getD_eq_getElem?_getD, he']
  unfold h2q3cjsSl at h
  rw [hk, hk'] at h
  have lt1 := h2q3cjsKb_lt_Kc g Sq he
  have lt2 := h2q3cjsKb_lt_Kc g Sq he'
  -- order by key
  have key : ∀ {k k' : ℕ} {e e' : H2cjsEnt}, Sq[k]? = some e → Sq[k']? = some e' → g e < g e' →
      h2q3cjsPre (h2q3cjsKc g Sq) (g e)+h2q3cjsKb g Sq (g e) k <
        h2q3cjsPre (h2q3cjsKc g Sq) (g e')+h2q3cjsKb g Sq (g e') k' := by
    intro k k' e e' he he' hlt
    have l1 := h2q3cjsKb_lt_Kc g Sq he
    have l2 := h2q3cjs_pre_mono (h2q3cjsKc g Sq) (show g e+1 ≤ g e' by omega)
    rw [h2q3cjs_pre_succ] at l2
    omega
  rcases lt_trichotomy (g e) (g e') with hl | hl | hl
  · have := key he he' hl; omega
  · have := key he' he; 
    rw [hl] at h
    have hb : h2q3cjsKb g Sq (g e') k = h2q3cjsKb g Sq (g e') k' := by omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hkk | hkk
    · have := h2q3cjsKb_succ g Sq he (g e')
      have hm := h2q3cjsKb_mono g Sq (g e') (show k+1 ≤ k' by omega)
        (by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at he'; simp at he')
      rw [hl] at this
      simp at this
      omega
    · have := h2q3cjsKb_succ g Sq he' (g e')
      have hm := h2q3cjsKb_mono g Sq (g e') (show k'+1 ≤ k by omega)
        (by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at he; simp at he)
      simp at this
      omega
  · have := key he' he hl; omega

theorem h2q3cjsSl_surj {n : ℕ} (hg : ∀ e ∈ Sq, g e < n) {i : ℕ} (hi : i < Sq.length) :
    ∃ k, ∃ e, Sq[k]? = some e ∧ h2q3cjsSl g Sq k = i := by
  have hget : ∀ k : Fin Sq.length, Sq[k.val]? = some Sq[k.val] := fun k => by simp
  let F : Fin Sq.length → Fin Sq.length := fun k =>
    ⟨h2q3cjsSl g Sq k.val, h2q3cjsSl_lt g Sq hg (hget k)⟩
  have hinj : Function.Injective F := fun k k' h => by
    apply Fin.ext
    exact h2q3cjsSl_inj g Sq (hget k) (hget k') (by simpa [F] using congrArg Fin.val h)
  obtain ⟨k, hk⟩ := Finite.injective_iff_surjective.mp hinj ⟨i, hi⟩
  exact ⟨k.val, _, hget k, by simpa [F] using congrArg Fin.val hk⟩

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
# H2 / Q3, c1' `jobs`, JB: pass 2, one round
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The body of pass 2. -/
def h2q3cjsPass2Body : Stmt :=
    .set 26 (M (v 19 +' k 4 *' v 25)) ;; .set 27 (M (v 19 +' k 4 *' v 25 +' k 1)) ;;
    .set 28 (M (v 19 +' k 4 *' v 25 +' k 2)) ;; .set 29 (M (v 19 +' k 4 *' v 25 +' k 3)) ;;
    .set 30 (M (v 15 +' v 26)) ;; .store (v 15 +' v 26) (v 30 +' k 1) ;;
    .set 31 (M (v 16 +' v 27)) ;; .store (v 16 +' v 27) (v 31 +' k 1) ;;
    .set 32 (M (v 20 +' k 3 *' v 27 +' k 1)) ;; .set 33 (M (v 20 +' k 3 *' v 27 +' k 2)) ;;
    .store (v 32 +' v 31) (v 30) ;; .store (v 33 +' k 2 *' v 31) (v 28) ;;
    .store (v 33 +' k 2 *' v 31 +' k 1) (v 29)

theorem h2q3cjsPass2_eq : h2q3cjsPass2 = Stmt.for 25 (v 13) h2q3cjsPass2Body := rfl

/-- The layout facts pass 2 needs. -/
theorem h2q3cjs_lay2 (y : H2cjsLay) :
    y.cz+y.q = y.cj ∧ y.cj+y.L+1 ≤ y.S ∧ y.S+4*y.N ≤ y.ct ∧ y.ct+3*(y.L+1) = y.qb ∧
    y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧ y.zt+y.N = y.rcd ∧ y.rcd+4 = y.top := by
  simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S,
    H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd, H2cjsLay.top]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- The invariant of pass 2 before round `k`. -/
def h2q3cjsP2I (y : H2cjsLay) (Sq : List H2cjsEnt) (σ0 : State) (r0 : Set ℤ) (k : ℕ) (σ1 : State)
    (r1 : Set ℤ) : Prop :=
  (∀ x, x < 25 → σ1.loc x = σ0.loc x) ∧
  (∀ z < y.q, σ1.mem (y.cz+z) =
    ((h2q3cjsPre (h2q3cjsCntZ Sq) z+h2q3cjsKb (·.1) Sq z k : ℕ) : ℤ)) ∧
  (∀ j ≤ y.L, σ1.mem (y.cj+j) = ((h2q3cjsKb (·.2.1) Sq j k : ℕ) : ℤ)) ∧
  (∀ a, (a < y.cz ∨ y.cz+y.q ≤ a) → (a < y.cj ∨ y.cj+y.L+1 ≤ a) →
    (a < y.qb ∨ y.qb+y.N ≤ a) → (a < y.rb2 ∨ y.rb2+2*y.N ≤ a) → σ1.mem a = σ0.mem a) ∧
  (∀ k' < k, ∀ e, Sq[k']? = some e →
    σ1.mem (y.qb+h2q3cjsSlot Sq k') = (h2q3cjsCellK Sq k' : ℤ) ∧
    σ1.mem (y.rb2+2*h2q3cjsSlot Sq k') = (e.2.2.1 : ℤ) ∧
    σ1.mem (y.rb2+2*h2q3cjsSlot Sq k'+1) = (e.2.2.2 : ℤ) ∧
    ((y.qb+h2q3cjsSlot Sq k' : ℕ) : ℤ) ∈ r1 ∧ ((y.rb2+2*h2q3cjsSlot Sq k' : ℕ) : ℤ) ∈ r1 ∧
    ((y.rb2+2*h2q3cjsSlot Sq k'+1 : ℕ) : ℤ) ∈ r1) ∧
  r0 ⊆ r1

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.cjsStoreLast {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨by positivity, by exact_mod_cast hb⟩
  · rw [ha.2.1, he.2.1, Int.toNat_natCast]; exact h

set_option maxHeartbeats 8000000 in
theorem h2q3cjsP2_round (y : H2cjsLay) (Sq : List H2cjsEnt)
    (σ0 : State) (r0 : Set ℤ) (kk : ℕ) (σ1 : State) (r1 : Set ℤ)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ0) (htop : y.top ≤ lim.space)
    (hlen : Sq.length = y.N) (hrng : ∀ e ∈ Sq, e.1 < y.q ∧ e.2.1 ≤ y.L)
    (hS : ∀ kk < y.N, ∀ e, Sq[kk]? = some e →
      σ0.mem (y.S+4*kk) = (e.1 : ℤ) ∧ σ0.mem (y.S+4*kk+1) = (e.2.1 : ℤ) ∧
      σ0.mem (y.S+4*kk+2) = (e.2.2.1 : ℤ) ∧ σ0.mem (y.S+4*kk+3) = (e.2.2.2 : ℤ) ∧
      ∀ i < 4, ((y.S+4*kk+i : ℕ) : ℤ) ∈ r0)
    (hct : ∀ j ≤ y.L, σ0.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
      σ0.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      σ0.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r0)
    (hczL : ∀ z < y.q, ((y.cz+z : ℕ) : ℤ) ∈ r0) (hcjL : ∀ j ≤ y.L, ((y.cj+j : ℕ) : ℤ) ∈ r0)
    (hk : kk < y.N) (hk25 : σ1.loc 25 = (kk : ℤ)) (hI : h2q3cjsP2I y Sq σ0 r0 kk σ1 r1) :
    IEnds lim P d h2q3cjsPass2Body σ1 r1 300 fun σ' r' =>
      σ'.loc 25 = (kk : ℤ) ∧
      h2q3cjsP2I y Sq σ0 r0 (kk+1) { σ' with loc := Function.update σ'.loc 25 ((kk : ℤ)+1) } r' := by
  obtain ⟨R2, R4, R11, R12, R13, R14, R15, R16, R17, R18, R19, R20, R21, R22, R23, R24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := h2q3cjs_lay2 y
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
  have hW : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht) hsw
  have hkS : kk < Sq.length := by omega
  obtain ⟨e, he⟩ : ∃ e, Sq[kk]? = some e := ⟨Sq[kk], by simp⟩
  obtain ⟨hz, hjb⟩ := hrng e (List.mem_of_getElem? he)
  obtain ⟨s0, s1, s2, s3, sl⟩ := hS kk hk e he
  obtain ⟨z, jb, rm, cm⟩ := e
  simp only at hz hjb s0 s1 s2 s3 sl
  have hgetD : Sq.getD kk (0,0,0,0) = (z,jb,rm,cm) := by
    simp [List.getD_eq_getElem?_getD, he]
  have hslot : h2q3cjsSlot Sq kk = h2q3cjsPre (h2q3cjsCntJ Sq) jb + h2q3cjsKb (·.2.1) Sq jb kk := by
    unfold h2q3cjsSlot; rw [hgetD]; simp [h2q3cjsKb, List.countP_eq_length_filter]
  have hcell : h2q3cjsCellK Sq kk = h2q3cjsPre (h2q3cjsCntZ Sq) z + h2q3cjsKb (·.1) Sq z kk := by
    unfold h2q3cjsCellK; rw [hgetD]; simp [h2q3cjsKb, List.countP_eq_length_filter]
  have hslt : h2q3cjsSlot Sq kk < y.N := by
    rw [h2q3cjsSlot_eq, ← hlen]
    exact h2q3cjsSl_lt (·.2.1) Sq (n := y.L+1) (fun e he => by have := (hrng e he).2; simp; omega) he
  have hclt : h2q3cjsCellK Sq kk < y.N := by
    rw [h2q3cjsCell_eq, ← hlen]
    exact h2q3cjsSl_lt (·.1) Sq (n := y.q) (fun e he => (hrng e he).1) he
  obtain ⟨c1, c2, c3, c4⟩ := hct jb hjb
  have hjl : jb < y.L+1 := by omega
  have e15 : σ1.loc 15 = (y.cz : ℤ) := by rw [I1 15 (by norm_num)]; exact R15
  have e16 : σ1.loc 16 = (y.cj : ℤ) := by rw [I1 16 (by norm_num)]; exact R16
  have e19 : σ1.loc 19 = (y.S : ℤ) := by rw [I1 19 (by norm_num)]; exact R19
  have e20 : σ1.loc 20 = (y.ct : ℤ) := by rw [I1 20 (by norm_num)]; exact R20
  have hF : ∀ a, (y.S ≤ a ∧ a < y.ct) ∨ (y.ct ≤ a ∧ a < y.qb) → σ1.mem a = σ0.mem a := fun a ha =>
    I4 a (by omega) (by omega) (by omega) (by omega)
  have hl4 : (4 : ℕ) ≤ lim.space := by omega
  have base0 : ∀ (σ' : State) (rr : Set ℤ), σ'.loc 19 = (y.S : ℤ) → σ'.loc 25 = (kk : ℤ) →
      ESR lim σ' rr (v 19 +' k 4 *' v 25) ((y.S+4*kk : ℕ) : ℤ) := fun σ' rr h19 h25 =>
    ESR.addN (ESR.var h19) (ESR.mulN (ESR.const (hW 4 hl4)) (ESR.var h25)
      (hW _ (by omega))) (hW _ (by omega))
  have base1 : ∀ c : ℕ, c ≤ 3 → ∀ (σ' : State) (rr : Set ℤ), σ'.loc 19 = (y.S : ℤ) →
      σ'.loc 25 = (kk : ℤ) → ESR lim σ' rr (v 19 +' k 4 *' v 25 +' k c) ((y.S+4*kk+c : ℕ) : ℤ) :=
    fun c hc σ' rr h19 h25 =>
      ESR.addN (base0 σ' rr h19 h25) (ESR.const (hW c (by omega))) (hW _ (by omega))
  have hs0 : σ1.mem (y.S+4*kk) = (z : ℤ) := by rw [hF _ (Or.inl ⟨by omega, by omega⟩)]; exact s0
  have hs1 : σ1.mem (y.S+4*kk+1) = (jb : ℤ) := by rw [hF _ (Or.inl ⟨by omega, by omega⟩)]; exact s1
  have hs2 : σ1.mem (y.S+4*kk+2) = (rm : ℤ) := by rw [hF _ (Or.inl ⟨by omega, by omega⟩)]; exact s2
  have hs3 : σ1.mem (y.S+4*kk+3) = (cm : ℤ) := by rw [hF _ (Or.inl ⟨by omega, by omega⟩)]; exact s3
  refine IEnds.h2crLdE (z := y.S+4*kk) (w := (z : ℤ)) (base0 σ1 r1 e19 hk25) (by omega) hs0
    (by decide) (I6 (sl 0 (by norm_num))) (by simp [Expr.cost]) ?_
  refine IEnds.h2crLdE (z := y.S+4*kk+1) (w := (jb : ℤ)) (base1 1 (by norm_num) _ _
    (by simp [Function.update_apply, e19]) (by simp [Function.update_apply, hk25])) (by omega) hs1
    (by decide) (I6 (sl 1 (by norm_num))) (by simp [Expr.cost]) ?_
  refine IEnds.h2crLdE (z := y.S+4*kk+2) (w := (rm : ℤ)) (base1 2 (by norm_num) _ _
    (by simp [Function.update_apply, e19]) (by simp [Function.update_apply, hk25])) (by omega) hs2
    (by decide) (I6 (sl 2 (by norm_num))) (by simp [Expr.cost]) ?_
  refine IEnds.h2crLdE (z := y.S+4*kk+3) (w := (cm : ℤ)) (base1 3 (by norm_num) _ _
    (by simp [Function.update_apply, e19]) (by simp [Function.update_apply, hk25])) (by omega) hs3
    (by decide) (I6 (sl 3 (by norm_num))) (by simp [Expr.cost]) ?_
  have hN4 : y.N ≤ lim.space := by omega
  have dz1 : y.cz+z ≠ y.cj+jb := by omega
  have dz2 : y.cz+z ≠ y.ct+3*jb+1 := by omega
  have dz3 : y.cz+z ≠ y.ct+3*jb+2 := by omega
  have dj2 : y.cj+jb ≠ y.ct+3*jb+1 := by omega
  have dj3 : y.cj+jb ≠ y.ct+3*jb+2 := by omega
  -- the load of the cursor and the store of the next one
  refine IEnds.h2crLdE (z := y.cz+z) (w := ((h2q3cjsPre (h2q3cjsCntZ Sq) z+h2q3cjsKb (·.1) Sq z kk : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp [Function.update_apply, e15]))
      (ESR.var (by simp [Function.update_apply])) (hW _ (by omega))) (by omega) (I2 z hz)
    (by decide) (I6 (hczL z hz)) (by simp [Expr.cost]) ?_
  refine IEnds.h2crStore (b := y.cz+z)
    (z := ((h2q3cjsPre (h2q3cjsCntZ Sq) z+h2q3cjsKb (·.1) Sq z kk+1 : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp [Function.update_apply, e15]))
      (ESR.var (by simp [Function.update_apply])) (hW _ (by omega)))
    (ESR.addN (ESR.var (by simp [Function.update_apply])) (ESR.const (hW 1 (by omega)))
      (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (z := y.cj+jb) (w := ((h2q3cjsKb (·.2.1) Sq jb kk : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp [Function.update_apply, e16]))
      (ESR.var (by simp [Function.update_apply])) (hW _ (by omega))) (by omega)
    (by simp [Function.update_apply, dz1.symm]; exact I3 jb (by omega)) (by decide)
    (Set.mem_insert_of_mem _ (I6 (hcjL jb (by omega)))) (by simp [Expr.cost]) ?_
  refine IEnds.h2crStore (b := y.cj+jb) (z := ((h2q3cjsKb (·.2.1) Sq jb kk+1 : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp [Function.update_apply, e16]))
      (ESR.var (by simp [Function.update_apply])) (hW _ (by omega)))
    (ESR.addN (ESR.var (by simp [Function.update_apply])) (ESR.const (hW 1 (by omega)))
      (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  have ct1 : σ1.mem (y.ct+3*jb+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) jb : ℕ) : ℤ) := by
    rw [hF _ (Or.inr ⟨by omega, by omega⟩)]; exact c2
  have ct2 : σ1.mem (y.ct+3*jb+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) jb : ℕ) : ℤ) := by
    rw [hF _ (Or.inr ⟨by omega, by omega⟩)]; exact c3
  have h3w : (3 : ℕ) ≤ lim.space := by omega
  have ba : ∀ (σ' : State) (rr : Set ℤ), σ'.loc 20 = (y.ct : ℤ) → σ'.loc 27 = (jb : ℤ) →
      ESR lim σ' rr (v 20 +' k 3 *' v 27) ((y.ct+3*jb : ℕ) : ℤ) := fun σ' rr h20 h27 =>
    ESR.addN (ESR.var h20) (ESR.mulN (ESR.const (hW 3 h3w)) (ESR.var h27)
      (hW _ (by omega))) (hW _ (by omega))
  have bb : ∀ c : ℕ, c ≤ 2 → ∀ (σ' : State) (rr : Set ℤ), σ'.loc 20 = (y.ct : ℤ) →
      σ'.loc 27 = (jb : ℤ) → ESR lim σ' rr (v 20 +' k 3 *' v 27 +' k c) ((y.ct+3*jb+c : ℕ) : ℤ) :=
    fun c hc σ' rr h20 h27 =>
      ESR.addN (ba σ' rr h20 h27) (ESR.const (hW c (by omega))) (hW _ (by omega))
  refine IEnds.h2crLdE (z := y.ct+3*jb+1) (w := ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) jb : ℕ) : ℤ))
    (bb 1 (by norm_num) _ _ (by simp [Function.update_apply, e20])
      (by simp [Function.update_apply])) (by omega)
    (by simp [Function.update_apply, dz2.symm, dj2.symm]; exact ct1) (by decide)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (I6 (c4 1 (by norm_num))))) (by simp [Expr.cost]) ?_
  refine IEnds.h2crLdE (z := y.ct+3*jb+2) (w := ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) jb : ℕ) : ℤ))
    (bb 2 (by norm_num) _ _ (by simp [Function.update_apply, e20])
      (by simp [Function.update_apply])) (by omega)
    (by simp [Function.update_apply, dz3.symm, dj3.symm]; exact ct2) (by decide)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (I6 (c4 2 (by norm_num))))) (by simp [Expr.cost]) ?_
  have hs3' : y.qb+h2q3cjsSlot Sq kk < lim.space := by omega
  have hs4' : y.rb2+2*h2q3cjsSlot Sq kk+1 < lim.space := by omega
  have b2a : ∀ (σ' : State) (rr : Set ℤ), σ'.loc 33 = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) jb : ℕ) : ℤ) →
      σ'.loc 31 = ((h2q3cjsKb (·.2.1) Sq jb kk : ℕ) : ℤ) →
      ESR lim σ' rr (v 33 +' k 2 *' v 31) ((y.rb2+2*h2q3cjsSlot Sq kk : ℕ) : ℤ) := fun σ' rr h33 h31 =>
    ESR.h2crTo (ESR.addN (ESR.var h33) (ESR.mulN (ESR.const (hW 2 (by omega))) (ESR.var h31)
      (hW _ (by omega))) (hW _ (by omega))) (by rw [hslot]; push_cast; ring)
  refine IEnds.h2crStore (b := y.qb+h2q3cjsSlot Sq kk)
    (z := ((h2q3cjsPre (h2q3cjsCntZ Sq) z+h2q3cjsKb (·.1) Sq z kk : ℕ) : ℤ))
    (ESR.h2crTo (ESR.addN (za := y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) jb)
      (zb := h2q3cjsKb (·.2.1) Sq jb kk) (ESR.var (by simp [Function.update_apply]))
      (ESR.var (by simp [Function.update_apply])) (hW _ (by omega)))
      (by rw [hslot]; push_cast; ring))
    (ESR.var (by simp [Function.update_apply])) hs3'
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := y.rb2+2*h2q3cjsSlot Sq kk) (z := (rm : ℤ))
    (b2a _ _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))
    (ESR.var (by simp [Function.update_apply])) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.cjsStoreLast (b := y.rb2+2*h2q3cjsSlot Sq kk+1) (z := (cm : ℤ))
    (ESR.addN (b2a _ _ (by simp [Function.update_apply]) (by simp [Function.update_apply]))
      (ESR.const (hW 1 (by omega))) (hW _ (by omega)))
    (ESR.var (by simp [Function.update_apply])) hs4'
    (by simp only [Expr.cost]; omega) ?_
  have hKz := h2q3cjsKb_succ (·.1) Sq he
  have hKj := h2q3cjsKb_succ (·.2.1) Sq he
  simp only [] at hKz hKj
  refine ⟨by simp [Function.update_apply, hk25], ?_⟩
  unfold h2q3cjsP2I
  refine ⟨fun x hx => ?_, fun z' hz' => ?_, fun j hj => ?_, fun a h1 h2 h3 h4 => ?_,
    fun k' hk' e' he' => ?_, ?_⟩
  · simp [Function.update_apply, show x ≠ 25 by omega, show x ≠ 26 by omega, show x ≠ 27 by omega,
      show x ≠ 28 by omega, show x ≠ 29 by omega, show x ≠ 30 by omega, show x ≠ 31 by omega,
      show x ≠ 32 by omega, show x ≠ 33 by omega, I1 x hx]
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases hzz : z' = z
    · subst hzz
      rw [if_pos rfl]
      rw [hKz]; simp; push_cast; ring
    · rw [if_neg (by omega), I2 z' hz']
      rw [hKz]; simp [Ne.symm hzz]
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    by_cases hjj : j = jb
    · subst hjj
      rw [if_pos rfl]
      rw [hKj]; simp <;> (push_cast; ring)
    · repeat rw [if_neg (by omega)]
      rw [I3 j hj]
      rw [hKj]; simp [Ne.symm hjj]
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega)]
    exact I4 a h1 h2 h3 h4
  · have hslk : ∀ k' < kk, ∀ e', Sq[k']? = some e' → h2q3cjsSlot Sq k' ≠ h2q3cjsSlot Sq kk := by
      intro k' hk' e' he' hh
      have := (h2q3cjsSlot_eq Sq k').symm.trans (hh.trans (h2q3cjsSlot_eq Sq kk))
      have := h2q3cjsSl_inj (·.2.1) Sq he' he this
      omega
    have hsl' : ∀ k' < kk, ∀ e', Sq[k']? = some e' → h2q3cjsSlot Sq k' < y.N := by
      intro k' hk' e' he'
      rw [h2q3cjsSlot_eq, ← hlen]
      exact h2q3cjsSl_lt (·.2.1) Sq (n := y.L+1) (fun e he => by have := (hrng e he).2; simp; omega) he'
    by_cases hlt : k' < kk
    · obtain ⟨a, b, c, d1, d2, d3⟩ := I5 k' hlt e' he'
      have h1 := hslk k' hlt e' he'
      have h2 := hsl' k' hlt e' he'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
        exact a
      · simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
        exact b
      · simp only [Function.update_apply]
        repeat rw [if_neg (by omega)]
        exact c
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ d1))))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ d2))))
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ d3))))
    · have hkk : k' = kk := by omega
      subst hkk
      have he2 : e' = (z, jb, rm, cm) := by rw [he] at he'; exact (Option.some.inj he').symm
      subst he2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega)]
        simp [hcell]
      · simp only [Function.update_apply]
        rw [if_neg (by omega)]
        simp
      · simp only [Function.update_apply]
        simp
      · simp [Set.mem_insert_iff]
      · simp [Set.mem_insert_iff]
      · simp [Set.mem_insert_iff]
  · intro w hw
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; exact I6 hw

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
# H2 / Q3, c1' `jobs`, JB: pass 2 (the loop)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjsPass2_proof : H2cjsPass2 := by
  intro lim P d y Sq σ r hsw hR htop hlen hrng hS hct hcz hcj
  have R13 := hR.2.2.2.2.1
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := h2q3cjs_lay2 y
  have hg1 : ∀ e ∈ Sq, (·.2.1 : H2cjsEnt → ℕ) e < y.L+1 := fun e he => by
    have := (hrng e he).2; simp only; omega
  rw [h2q3cjsPass2_eq]
  refine IEnds.mono (T := 400*y.N+50) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := 25) (hi := v 13) (I := h2q3cjsP2I y Sq σ r) y.N (fun _ => 300)
    ?_ ?_ ?_ ?_ (hW _ (by omega)) ?_
  · refine ⟨fun x hx => ?_, fun z hz => ?_, fun j hj => ?_, fun a _ _ _ _ => rfl,
      fun k' hk' => by omega, subset_rfl⟩
    · simp [Function.update_apply, show x ≠ 25 by omega]
    · have := (hcz z hz).1
      simp only [h2q3cjsKb, List.take_zero, List.countP_nil, add_zero]; exact this
    · have := (hcj j (by omega)).1
      simp only [h2q3cjsKb, List.take_zero, List.countP_nil]; simpa using this
  · intro j σ1 r1 hj hji hI
    exact h2q3cjsP2_round y Sq σ r j σ1 r1 hsw hR htop hlen hrng hS hct
      (fun z hz => (hcz z hz).2) (fun j hj => (hcj j (by omega)).2) hj hji hI
  · intro σ1 r1 h25 ⟨I1, I2, I3, I4, I5, I6⟩
    refine ⟨I1, I4, fun k hk e he => ?_, fun i hi => ?_, fun i hi => ?_, I6⟩
    · obtain ⟨a, b, c, -, -, -⟩ := I5 k hk e he
      exact ⟨a, b, c⟩
    · obtain ⟨k, e, he, hs⟩ := h2q3cjsSl_surj (·.2.1) Sq hg1 (i := i) (by omega)
      have hk : k < y.N := by
        obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.mp he; omega
      obtain ⟨-, -, -, d, -, -⟩ := I5 k hk e he
      rw [h2q3cjsSlot_eq, hs] at d; exact d
    · obtain ⟨k, e, he, hs⟩ := h2q3cjsSl_surj (·.2.1) Sq hg1 (i := i/2) (by omega)
      have hk : k < y.N := by
        obtain ⟨hh, -⟩ := List.getElem?_eq_some_iff.mp he; omega
      obtain ⟨-, -, -, -, d2, d3⟩ := I5 k hk e he
      rw [h2q3cjsSlot_eq, hs] at d2 d3
      rcases Nat.even_or_odd' i with ⟨m, hm | hm⟩
      · have : i/2 = m := by omega
        rw [this] at d2; rw [hm]; exact d2
      · have : i/2 = m := by omega
        rw [this] at d3; rw [hm]; exact d3
  · intro j σ1 r1 hj h25 hI
    have I1 := hI.1
    refine ⟨trivial, ?_, reads_reg (by decide)⟩
    simp only [Expr.val]; rw [I1 13 (by norm_num)]; exact R13
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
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
# H2 / Q3, c1' `jobs`, JB: one record of pass 1 (`H2cjsRec`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjs_regs_of {y : H2cjsLay} {σ σ' : State} (h : H2cjsRegs y σ)
    (hl : ∀ x', x' < 25 → σ'.loc x' = σ.loc x') : H2cjsRegs y σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl 2 (by norm_num)]; exact a1
  · rw [hl 4 (by norm_num)]; exact a2
  · rw [hl 11 (by norm_num)]; exact a3
  · rw [hl 12 (by norm_num)]; exact a4
  · rw [hl 13 (by norm_num)]; exact a5
  · rw [hl 14 (by norm_num)]; exact a6
  · rw [hl 15 (by norm_num)]; exact a7
  · rw [hl 16 (by norm_num)]; exact a8
  · rw [hl 17 (by norm_num)]; exact a9
  · rw [hl 18 (by norm_num)]; exact a10
  · rw [hl 19 (by norm_num)]; exact a11
  · rw [hl 20 (by norm_num)]; exact a12
  · rw [hl 21 (by norm_num)]; exact a13
  · rw [hl 22 (by norm_num)]; exact a14
  · rw [hl 23 (by norm_num)]; exact a15
  · rw [hl 24 (by norm_num)]; exact a16

/-- The pass-1 tables survive a change of memory that keeps `[cn, cj)` and `[S, ct)`. -/
theorem h2q3cjs_P1_trans {y : H2cjsLay} {Sq : List H2cjsEnt} {k : ℕ} {mem mem' : ℕ → ℤ}
    {r r' : Set ℤ} (hk : k ≤ y.N) (h : H2cjsP1 y Sq k mem r)
    (hs : ∀ a, (a < y.cj ∨ (y.S ≤ a ∧ a < y.ct)) → mem' a = mem a) (hr : r ⊆ r') :
    H2cjsP1 y Sq k mem' r' := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : y.cn = y.fr := rfl
  have e2 : y.cz = y.fr+y.L+1 := rfl
  have e3 : y.cj = y.cz+y.q := rfl
  have e4 : y.ct = y.S+4*y.N := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro k' hk' e he
    obtain ⟨a0, a1, a2, a3, a4⟩ := h1 k' hk' e he
    have s0 := hs (y.S+4*k') (Or.inr ⟨by omega, by omega⟩)
    have s1 := hs (y.S+4*k'+1) (Or.inr ⟨by omega, by omega⟩)
    have s2 := hs (y.S+4*k'+2) (Or.inr ⟨by omega, by omega⟩)
    have s3 := hs (y.S+4*k'+3) (Or.inr ⟨by omega, by omega⟩)
    exact ⟨by rw [s0]; exact a0, by rw [s1]; exact a1, by rw [s2]; exact a2, by rw [s3]; exact a3,
      fun i hi => hr (a4 i hi)⟩
  · intro j hj
    obtain ⟨a0, a1⟩ := h2 j hj
    exact ⟨by rw [hs (y.cn+j) (Or.inl (by first | omega_lite | omega))]; exact a0, hr a1⟩
  · intro j hj
    obtain ⟨a0, a1⟩ := h3 j hj
    exact ⟨by rw [hs (y.cz+j) (Or.inl (by first | omega_lite | omega))]; exact a0, hr a1⟩

section Main

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem h2q3cjsRec_proof (hBlk : H2cjsBlk) (hInc : H2cjsInc) : H2cjsRec (x := x) (hp := hp) := by
  intro I M lim P d y rowT jobTab jp gt σ r s hsw hreg hroom h5 h6 h8 h10 hSt h25 h36 h47 hP1
  have hreg0 := hreg
  obtain ⟨r2, r4, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24⟩ := hreg
  obtain ⟨wp, ip, hw, hn, hip, hcnt, hiplt, hiplive, hipval⟩ := hSt.rowT_val s
  have hcz : y.cz = y.fr+y.L+1 := rfl
  have hcj : y.cj = y.cz+y.q := rfl
  have hrowB : y.rowB = y.cj+y.L+1 := rfl
  have hcolB : y.colB = y.rowB+y.q := rfl
  have hS : y.S = y.colB+y.c := rfl
  have hct : y.ct = y.S+4*y.N := rfl
  have htop : y.top = y.ct+3*(y.L+1)+y.N+2*y.N+y.N+4 := by
    simp only [H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2, H2cjsLay.qb]
  have hng : 0 < I.ng := s.pos
  have hcols : y.c = I.D.cols := hSt.hc hng
  have hsL : s.val < I.ng := s.2
  have hrT := hSt.rowT_lt
  have hr3 : rowT+4*s.val+3 < lim.space := by omega
  have h3 : 3 ≤ lim.space := by omega
  have hLen : y.L = (h2q3cjJobs I M).length := hSt.hL
  have hJbL := h2q3cjs_Jb_add_le I M s
  have hSqLen : (h2q3cjsSq I M).length = y.N := by rw [h2q3cjs_Sq_len, hSt.hN]
  have hPosN := h2q3cjs_pos_add_le I M s
  have hrwq := hSt.rwq s
  have hmem1 : σ.mem (rowT+4*s.val+1) = ((I.rw s).length : ℤ) ∧ ((rowT+4*s.val+1 : ℕ) : ℤ) ∈ r :=
    ⟨hn, by simpa [Nat.add_assoc] using hSt.rowT_live (4*s.val+1) (by first | omega_lite | omega)⟩
  have hmem2 : σ.mem (rowT+4*s.val+2) = (ip : ℤ) ∧ ((rowT+4*s.val+2 : ℕ) : ℤ) ∈ r :=
    ⟨hip, by simpa [Nat.add_assoc] using hSt.rowT_live (4*s.val+2) (by first | omega_lite | omega)⟩
  have hmem3 : σ.mem (rowT+4*s.val+3) = ((I.il s).length : ℤ) ∧ ((rowT+4*s.val+3 : ℕ) : ℤ) ∈ r :=
    ⟨hcnt, by simpa [Nat.add_assoc] using hSt.rowT_live (4*s.val+3) (by first | omega_lite | omega)⟩
  have hjp : h2q3cjsJb I M s < y.L → jp+3*h2q3cjsJb I M s < lim.space ∧
      ((jp+3*h2q3cjsJb I M s : ℕ) : ℤ) ∈ r := fun hj =>
    ⟨by have := hSt.jp_lt; omega, hSt.jp_live (3*h2q3cjsJb I M s) (by first | omega_lite | omega)⟩
  -- the data of the incidences
  obtain ⟨zF, rowF, jobF, hdat⟩ : ∃ zF rowF jobF : ℕ → ℕ, ∀ t < (I.il s).length,
      ∃ p, (I.il s)[t]? = some p ∧ zF t = p.1.val ∧ rowF t = p.2 ∧ jobF t = I.D.job p.1 :=
    ⟨fun t => (((I.il s)[t]?).map fun p => p.1.val).getD 0,
     fun t => (((I.il s)[t]?).map fun p => p.2).getD 0,
     fun t => (((I.il s)[t]?).map fun p => I.D.job p.1).getD 0,
     fun t ht => ⟨(I.il s)[t], List.getElem?_eq_getElem ht, by simp [List.getElem?_eq_getElem ht], by simp [List.getElem?_eq_getElem ht], by simp [List.getElem?_eq_getElem ht]⟩⟩
  unfold h2q3cjsPass1Body
  refine (h2q3cjs_head (P := P) (d := d) hsw h3 h8 h25 h36 r4 h5 hr3 hmem1 hmem2 hmem3 hjp
    (T2 := 400*(1+(I.il s).length+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
        (I.rw s).length+I.D.cols else 0))+150) ?_).mono (by first | omega_lite | omega) (fun _ _ h => h)
  intro σ' l26 l27 l28 l29 lfr lmem
  have hr' : ∀ x', x' < 25 → σ'.loc x' = σ.loc x' := fun x' h =>
    lfr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
  have hreg' := h2q3cjs_regs_of hreg0 hr'
  have l10 : σ'.loc 10 = (jobTab : ℤ) := by rw [lfr 10 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h10
  have l36 : σ'.loc 36 = (h2q3cjsJb I M s : ℤ) := by rw [lfr 36 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h36
  have l47 : σ'.loc 47 = (h2q3cjPos I s 0 : ℤ) := by rw [lfr 47 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h47
  have l6 : σ'.loc 6 = (gt : ℤ) := by rw [lfr 6 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact h6
  have hP1' : H2cjsP1 y (h2q3cjsSq I M) (h2q3cjPos I s 0) σ'.mem r := by rw [lmem]; exact hP1
  have hflag : (h2q3cjsJb I M s < y.L ∧ σ.mem (jp+3*h2q3cjsJb I M s) = (s.val : ℤ)) ↔
      0 < h2q3cjNR I M s*h2q3cjNC I M s := by
    rw [← h2q3cjs_has_flag]
    constructor
    · rintro ⟨hj, hm⟩
      have hj' : h2q3cjsJb I M s < (h2q3cjJobs I M).length := by omega
      refine ⟨(h2q3cjJobs I M)[h2q3cjsJb I M s], List.getElem?_eq_getElem hj', ?_⟩
      have := hSt.jp_val _ _ (List.getElem?_eq_getElem hj')
      rw [this] at hm
      exact Fin.ext (by exact_mod_cast hm)
    · rintro ⟨q, hq, hqs⟩
      have hj' : h2q3cjsJb I M s < (h2q3cjJobs I M).length := (List.getElem?_eq_some_iff.mp hq).1
      refine ⟨by omega, ?_⟩
      rw [hSt.jp_val _ _ hq, hqs]
  have hSq := hSqLen
  have hqq := hSt.hq
  have hk : h2q3cjPos I s 0+(I.il s).length ≤ y.N := by omega
  have hzlt : ∀ p : Fin (h2QReqs x hp) × ℕ, p.1.val < y.q := fun p => by rw [hSt.hq]; exact p.1.2
  have c1 : ((1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : 1 ≤ lim.space)
    omega
  have hcond := h2q3cjs_ltC (lim := lim) (σ := σ') (r := r) (a := v 29) (b := k 1)
    (ESR.var l29) (ESR.const c1)
  by_cases hasP : 0 < h2q3cjNR I M s*h2q3cjNC I M s
  · obtain ⟨hR0, hC0, hn0, hc0⟩ := h2q3cjs_has_pos I M s hasP
    have hf : h2q3cjsJb I M s < y.L ∧ σ.mem (jp+3*h2q3cjsJb I M s) = (s.val : ℤ) := hflag.mpr hasP
    obtain ⟨q, hq, hqs⟩ := (h2q3cjs_has_flag I M s).mpr hasP
    have hjb' : h2q3cjsJb I M s < (h2q3cjJobs I M).length := by omega
    have hgt := hSt.gt_val _ _ hq
    rw [hqs] at hgt
    have gl := hSt.gt_lt
    have mR : σ'.mem (gt+4*h2q3cjsJb I M s+2) = (h2q3cjR I M s : ℤ) ∧
        ((gt+4*h2q3cjsJb I M s+2 : ℕ) : ℤ) ∈ r ∧ gt+4*h2q3cjsJb I M s+2 < lim.space :=
      ⟨by rw [lmem]; exact hgt.1, by simpa [Nat.add_assoc] using hSt.gt_live (4*h2q3cjsJb I M s+2) (by first | omega_lite | omega),
        by omega⟩
    have mC : σ'.mem (gt+4*h2q3cjsJb I M s+3) = (h2q3cjC I M s : ℤ) ∧
        ((gt+4*h2q3cjsJb I M s+3 : ℕ) : ℤ) ∈ r ∧ gt+4*h2q3cjsJb I M s+3 < lim.space :=
      ⟨by rw [lmem]; exact hgt.2, by simpa [Nat.add_assoc] using hSt.gt_live (4*h2q3cjsJb I M s+3) (by first | omega_lite | omega),
        by omega⟩
    obtain ⟨_, _, _, _, _, _, _, _, b17, b18, _, _, _, _, _, _⟩ := hreg'
    have b11 : σ'.loc 11 = (y.c : ℤ) := by rw [hr' 11 (by norm_num)]; exact r11
    have hblk := h2q3cjs_block_iends (P := P) (d := d) hBlk hsw l6 l36 b17 b18 l26 b11 mR mC hR0 hC0
      (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)
    have hT : 40*(I.rw s).length+40*y.c+320+(400*(I.il s).length+100) ≤
        400*(1+(I.il s).length+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
          (I.rw s).length+I.D.cols else 0))+150 := by
      rw [if_pos hasP]; omega
    refine h2q3cjs_seq (T1 := 40*(I.rw s).length+40*y.c+320) (T2 := 400*(I.il s).length+100)
      (IEnds.ite hcond.1 hcond.2.2 (fun hh => ?_)
        (fun hh => hblk.mono (by simp only [Cond.cost, Expr.cost]; first | omega_lite | omega) (fun _ _ h => h))
        (by simp only [Cond.cost, Expr.cost]; first | omega_lite | omega)) ?_ hT
    · exfalso
      have := hcond.2.1.mp hh
      simp [hf.1, hf.2] at this
    rintro σ2 r2 ⟨f31, f32, f33, f34, ffr, fmem, fl1, fl2, fsub⟩
    have hnoc : ∀ x', x' ≠ 31 → x' ≠ 32 → x' ≠ 33 → x' ≠ 34 → x' ≠ 38 → x' ≠ 39 → x' ≠ 40 →
        σ2.loc x' = σ'.loc x' := ffr
    have hr2 : ∀ x', x' < 25 → σ2.loc x' = σ.loc x' := fun x' h => by
      rw [ffr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]
      exact hr' x' h
    have hreg2 := h2q3cjs_regs_of hreg0 hr2
    have g10 : σ2.loc 10 = (jobTab : ℤ) := by rw [hr2 10 (by norm_num)]; exact h10
    have g27 : σ2.loc 27 = (ip : ℤ) := by
      rw [ffr 27 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l27
    have g28 : σ2.loc 28 = ((I.il s).length : ℤ) := by
      rw [ffr 28 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l28
    have g29 : σ2.loc 29 = (if true then 1 else 0) := by
      rw [ffr 29 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega), l29]
      simp [hf.1, hf.2]
    have g36 : σ2.loc 36 = (h2q3cjsJb I M s : ℤ) := by
      rw [ffr 36 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l36
    have g47 : σ2.loc 47 = (h2q3cjPos I s 0 : ℤ) := by
      rw [ffr 47 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l47
    have hNRe : h2q3cjNR I M s = ((I.rw s).length-1)/h2q3cjR I M s+1 := by
      unfold h2q3cjNR; exact h2q3cjs_NR_eq hn0 hR0
    have hNCe : h2q3cjNC I M s = (y.c-1)/h2q3cjC I M s+1 := by
      unfold h2q3cjNC; rw [hcols]; exact h2q3cjs_NR_eq hc0 hC0
    have hm2 : ∀ a, a < y.rowB → σ2.mem a = σ.mem a := fun a ha => by
      rw [fmem a, if_neg (by first | omega_lite | omega), if_neg (by first | omega_lite | omega), lmem]
    have hm2' : ∀ a, y.colB+y.c ≤ a → σ2.mem a = σ.mem a := fun a ha => by
      rw [fmem a, if_neg (by first | omega_lite | omega), if_neg (by first | omega_lite | omega), lmem]
    have hr2' : r ⊆ r2 := fsub
    have hfrm : ∀ t < (I.il s).length, ∀ p, (I.il s)[t]? = some p → p.2 < (I.rw s).length ∧
        I.D.job p.1 < y.c := fun t ht p hpt =>
      ⟨hSt.rowA s p (List.mem_of_getElem? hpt), by rw [hcols]; exact hSt.jobA p.1⟩
    have hget : ∀ t < (I.il s).length, (h2q3cjsSq I M)[h2q3cjPos I s 0+t]? =
        some (h2q3cjsEntOf true y.L (h2q3cjsJb I M s) (h2q3cjNC I M s) (h2q3cjR I M s)
          (h2q3cjC I M s) (zF t) (rowF t) (jobF t) (rowF t / h2q3cjR I M s)
          (jobF t / h2q3cjC I M s)) := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      have hg := h2q3cjsSq_get I M s ht
      rw [h2q3cjs_pos_succ] at hg
      have hp' : (I.il s)[t] = p := by
        have := List.getElem?_eq_getElem ht
        rw [hpt] at this
        exact (Option.some.inj this).symm
      rw [hg, hp', h2q3cjs_ent_has I M s p hasP, hz, hrw, hjo, hLen]
    have hrg : ∀ t < (I.il s).length, zF t < y.q ∧
        (h2q3cjsEntOf true y.L (h2q3cjsJb I M s) (h2q3cjNC I M s) (h2q3cjR I M s)
          (h2q3cjC I M s) (zF t) (rowF t) (jobF t) (rowF t / h2q3cjR I M s)
          (jobF t / h2q3cjC I M s)).2.1 ≤ y.L := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      obtain ⟨hrow, hjob⟩ := hfrm t ht p hpt
      obtain ⟨_, _, hjobs⟩ := h2q3cjsEnt_valid I M hasP hrow (by rw [← hcols]; exact hjob)
      have hlt' := (List.getElem?_eq_some_iff.mp hjobs).1
      have hJO : h2q3cjsJobOf I M s p = h2q3cjsJb I M s+(p.2/h2q3cjR I M s*h2q3cjNC I M s+
          I.D.job p.1/h2q3cjC I M s) := by unfold h2q3cjsJobOf; rw [if_pos hasP]
      refine ⟨by rw [hz]; exact hzlt p, ?_⟩
      simp only [h2q3cjsEntOf, if_true, hrw, hjo]
      omega
    have hmemT : ∀ t < (I.il s).length, σ2.mem (ip+2*t) = (zF t : ℤ) ∧ ((ip+2*t : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (ip+2*t+1) = (rowF t : ℤ) ∧ ((ip+2*t+1 : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (jobTab+zF t) = (jobF t : ℤ) ∧ ((jobTab+zF t : ℕ) : ℤ) ∈ r2 := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      obtain ⟨m0, m1⟩ := hipval t p hpt
      have hzp := hzlt p
      have hjv := hSt.job_val p.1
      have hjl := hSt.job_live p.1.val p.1.2
      have hjlt := hSt.job_lt
      refine ⟨?_, hr2' (hiplive (2*t) (by first | omega_lite | omega)), ?_, ?_, ?_, ?_⟩
      · rw [hm2 _ (by first | omega_lite | omega), m0, hz]
      · rw [hm2 _ (by first | omega_lite | omega), m1, hrw]
      · exact hr2' (by simpa [Nat.add_assoc] using hiplive (2*t+1) (by first | omega_lite | omega))
      · rw [hz, hm2 _ (by first | omega_lite | omega), hjv, hjo]
      · rw [hz]; exact hr2' hjl
    have hblT : ∀ t < (I.il s).length, true = true →
        σ2.mem (y.rowB+rowF t) = ((rowF t / h2q3cjR I M s : ℕ) : ℤ) ∧
          ((y.rowB+rowF t : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (y.colB+jobF t) = ((jobF t / h2q3cjC I M s : ℕ) : ℤ) ∧
          ((y.colB+jobF t : ℕ) : ℤ) ∈ r2 ∧
        rowF t / h2q3cjR I M s*h2q3cjR I M s ≤ rowF t ∧
        jobF t / h2q3cjC I M s*h2q3cjC I M s ≤ jobF t := by
      intro t ht _
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      obtain ⟨hrow, hjob⟩ := hfrm t ht p hpt
      have hrow' : rowF t < (I.rw s).length := by rw [hrw]; exact hrow
      have hjob' : jobF t < y.c := by rw [hjo]; exact hjob
      refine ⟨?_, ?_, ?_, ?_, Nat.div_mul_le_self _ _, Nat.div_mul_le_self _ _⟩
      · rw [fmem, if_pos ⟨by omega, by omega⟩]
        congr 2; omega
      · have := fl1 (rowF t) hrow'
        exact this
      · rw [fmem, if_neg (by first | omega_lite | omega), if_pos ⟨by omega, by omega⟩]
        congr 2; omega
      · exact fl2 (jobF t) hjob'
    have hltT : ∀ t < (I.il s).length, ip+2*t+1 < y.fr ∧ jobTab+zF t < y.fr := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      have hzp := hzlt p
      have hjlt := hSt.job_lt
      constructor <;> omega
    have hbrT : ∀ t < (I.il s).length, true = true → rowF t < y.q ∧ jobF t < y.c := by
      intro t ht _
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      obtain ⟨hrow, hjob⟩ := hfrm t ht p hpt
      rw [hrw, hjo]; exact ⟨by omega, hjob⟩
    have hP2 : H2cjsP1 y (h2q3cjsSq I M) (h2q3cjPos I s 0) σ2.mem r2 :=
      h2q3cjs_P1_trans (by first | omega_lite | omega) hP1' (fun a ha => by
        rcases ha with h | ⟨h, _⟩
        · rw [hm2 a (by first | omega_lite | omega), lmem]
        · rw [hm2' a (by first | omega_lite | omega), lmem]) hr2'
    have key := h2q3cjs_tail (P := P) (d := d) hInc (y := y) (Sq := h2q3cjsSq I M) (σ := σ2)
      (r := r2) (has := true) (ip := ip) (cnt := (I.il s).length) (k0 := h2q3cjPos I s 0)
      (jobTab := jobTab) (jb := h2q3cjsJb I M s) (NC := h2q3cjNC I M s) (R := h2q3cjR I M s)
      (C := h2q3cjC I M s) (NRv := h2q3cjNR I M s) (zF := zF) (rowF := rowF) (jobF := jobF)
      (rbF := fun t => rowF t / h2q3cjR I M s) (cbF := fun t => jobF t / h2q3cjC I M s)
      hsw hreg2 hroom g10 g27 g28 g29 f31 f32 (by rw [f34, hNCe]) g36 g47 hSq hk hget hrg hmemT
      hblT hltT hbrT hP2 (by intro _; rw [f33, hNRe]) (by intro _; first | omega_lite | omega)
    refine key.mono le_rfl ?_
    rintro σf rf ⟨kf1, kf36, kf47, kfP, kfF, kfr⟩
    refine ⟨fun x' hx => ?_, ?_, kf47, kfP, ?_, fun a ha => kfr (fsub ha)⟩
    · rw [kf1 x' (by first | omega_lite | omega) (by first | omega_lite | omega),
        ffr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega),
        lfr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]
    · rw [kf36, if_pos hasP]; simp [if_pos hasP]
    · intro a h1 h2
      rw [kfF a h1 h2]
      rcases h2 with h | h
      · rw [hm2 a h]
      · rw [hm2' a (by first | omega_lite | omega)]
  · have hf : ¬ (h2q3cjsJb I M s < y.L ∧ σ.mem (jp+3*h2q3cjsJb I M s) = (s.val : ℤ)) :=
      fun h => hasP (hflag.mp h)
    have c0 : ((0 : ℕ) : ℤ) ≤ lim.word := by
      have : ((0 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast Nat.zero_le _
      omega
    have hT : 100+(400*(I.il s).length+100) ≤
        400*(1+(I.il s).length+(if 0 < h2q3cjNR I M s*h2q3cjNC I M s then
          (I.rw s).length+I.D.cols else 0))+150 := by
      rw [if_neg hasP]; omega
    have hzero : IEnds lim P d (.set 31 (k 0) ;; .set 32 (k 0) ;; .set 34 (k 0)) σ' r 60
        (fun σ2 r2 => σ2.loc 31 = 0 ∧ σ2.loc 32 = 0 ∧ σ2.loc 34 = 0 ∧
          (∀ x', x' ≠ 31 → x' ≠ 32 → x' ≠ 34 → σ2.loc x' = σ'.loc x') ∧ σ2.mem = σ'.mem ∧
          r2 = r) := by
      refine h2q3cjs_setE (T2 := 40) (ESR.const c0) (by simp only [Expr.cost]; first | omega_lite | omega) ?_
      refine h2q3cjs_setE (T2 := 20) (ESR.const c0) (by simp only [Expr.cost]; first | omega_lite | omega) ?_
      refine IEnds.set (e := k 0) (by simpa using c0) trivial (by simp [Expr.cost]) ?_
      refine ⟨by simp [Function.update_apply], by simp [Function.update_apply],
        by simp [Function.update_apply], fun x' h1 h2 h3 => ?_, rfl, rfl⟩
      simp [Function.update_apply, h1, h2, h3]
    refine h2q3cjs_seq (T1 := 100) (T2 := 400*(I.il s).length+100)
      (IEnds.ite hcond.1 hcond.2.2 (fun hh => hzero.mono (by simp only [Cond.cost, Expr.cost]; first | omega_lite | omega) (fun _ _ h => h))
        (fun hh => ?_) (by simp only [Cond.cost, Expr.cost]; first | omega_lite | omega)) ?_ hT
    · exfalso; apply hh
      refine hcond.2.1.mpr ?_
      simp [hf]
    rintro σ2 r2 ⟨f31, f32, f34, ffr, fmem, hrr⟩
    subst hrr
    have hr2 : ∀ x', x' < 25 → σ2.loc x' = σ.loc x' := fun x' h => by
      rw [ffr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]
      exact hr' x' h
    have hreg2 := h2q3cjs_regs_of hreg0 hr2
    have g10 : σ2.loc 10 = (jobTab : ℤ) := by rw [hr2 10 (by norm_num)]; exact h10
    have g27 : σ2.loc 27 = (ip : ℤ) := by rw [ffr 27 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l27
    have g28 : σ2.loc 28 = ((I.il s).length : ℤ) := by
      rw [ffr 28 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l28
    have g29 : σ2.loc 29 = (if false then 1 else 0) := by
      rw [ffr 29 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega), l29]
      simp [hf]
    have g36 : σ2.loc 36 = (h2q3cjsJb I M s : ℤ) := by
      rw [ffr 36 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l36
    have g47 : σ2.loc 47 = (h2q3cjPos I s 0 : ℤ) := by
      rw [ffr 47 (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]; exact l47
    have hm2 : ∀ a, σ2.mem a = σ.mem a := fun a => by rw [fmem, lmem]
    have hfrm : ∀ t < (I.il s).length, ∀ p, (I.il s)[t]? = some p → p.2 < (I.rw s).length ∧
        I.D.job p.1 < y.c := fun t ht p hpt =>
      ⟨hSt.rowA s p (List.mem_of_getElem? hpt), by rw [hcols]; exact hSt.jobA p.1⟩
    have hget : ∀ t < (I.il s).length, (h2q3cjsSq I M)[h2q3cjPos I s 0+t]? =
        some (h2q3cjsEntOf false y.L (h2q3cjsJb I M s) 0 0 0 (zF t) (rowF t) (jobF t) 0 0) := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      have hg := h2q3cjsSq_get I M s ht
      rw [h2q3cjs_pos_succ] at hg
      have hp' : (I.il s)[t] = p := by
        have := List.getElem?_eq_getElem ht
        rw [hpt] at this
        exact (Option.some.inj this).symm
      rw [hg, hp', h2q3cjs_ent_no I M s p hasP 0 0 0 0 0 (h2q3cjsJb I M s) 0 0 0, hz, hrw, hjo, hLen]
    have hrg : ∀ t < (I.il s).length, zF t < y.q ∧
        (h2q3cjsEntOf false y.L (h2q3cjsJb I M s) 0 0 0 (zF t) (rowF t) (jobF t) 0 0).2.1 ≤ y.L := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      exact ⟨by rw [hz]; exact hzlt p, by simp [h2q3cjsEntOf]⟩
    have hmemT : ∀ t < (I.il s).length, σ2.mem (ip+2*t) = (zF t : ℤ) ∧ ((ip+2*t : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (ip+2*t+1) = (rowF t : ℤ) ∧ ((ip+2*t+1 : ℕ) : ℤ) ∈ r2 ∧
        σ2.mem (jobTab+zF t) = (jobF t : ℤ) ∧ ((jobTab+zF t : ℕ) : ℤ) ∈ r2 := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      obtain ⟨m0, m1⟩ := hipval t p hpt
      have hzp := hzlt p
      have hjv := hSt.job_val p.1
      have hjl := hSt.job_live p.1.val p.1.2
      have hjlt := hSt.job_lt
      refine ⟨?_, hiplive (2*t) (by first | omega_lite | omega), ?_, ?_, ?_, ?_⟩
      · rw [hm2, m0, hz]
      · rw [hm2, m1, hrw]
      · simpa [Nat.add_assoc] using hiplive (2*t+1) (by first | omega_lite | omega)
      · rw [hz, hm2, hjv, hjo]
      · rw [hz]; exact hjl
    have hltT : ∀ t < (I.il s).length, ip+2*t+1 < y.fr ∧ jobTab+zF t < y.fr := by
      intro t ht
      obtain ⟨p, hpt, hz, hrw, hjo⟩ := hdat t ht
      have hzp := hzlt p
      have hjlt := hSt.job_lt
      constructor <;> omega
    have hP2 : H2cjsP1 y (h2q3cjsSq I M) (h2q3cjPos I s 0) σ2.mem r2 :=
      h2q3cjs_P1_trans (by first | omega_lite | omega) hP1 (fun a ha => hm2 a) (fun a ha => ha)
    have key := h2q3cjs_tail (P := P) (d := d) hInc (y := y) (Sq := h2q3cjsSq I M) (σ := σ2)
      (r := r2) (has := false) (ip := ip) (cnt := (I.il s).length) (k0 := h2q3cjPos I s 0)
      (jobTab := jobTab) (jb := h2q3cjsJb I M s) (NC := 0) (R := 0)
      (C := 0) (NRv := 0) (zF := zF) (rowF := rowF) (jobF := jobF)
      (rbF := fun _ => 0) (cbF := fun _ => 0)
      hsw hreg2 hroom g10 g27 g28 g29 f31 f32 f34 g36 g47 hSq hk hget hrg hmemT
      (fun _ _ h => by cases h) hltT (fun _ _ h => by cases h) hP2
      (fun h => by cases h) (fun h => by cases h)
    refine key.mono le_rfl ?_
    rintro σf rf ⟨kf1, kf36, kf47, kfP, kfF, kfr⟩
    refine ⟨fun x' hx => ?_, ?_, kf47, kfP, ?_, kfr⟩
    · rw [kf1 x' (by first | omega_lite | omega) (by first | omega_lite | omega),
        ffr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega),
        lfr x' (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)]
    · rw [kf36, if_neg hasP]; simp
    · intro a h1 h2
      rw [kfF a h1 h2, hm2]

end Main

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the block table loop (`H2cjsBlk`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjs_blk_step {R j : ℕ} (hR : 0 < R) :
    (j%R+1 = R → (j+1)/R = j/R+1 ∧ (j+1)%R = 0) ∧
    (j%R+1 ≠ R → (j+1)/R = j/R ∧ (j+1)%R = j%R+1) := by
  have h1 := Nat.div_add_mod j R
  have h2 := Nat.mod_lt j hR
  constructor
  · intro h
    have := (Nat.div_mod_unique (b := R) (a := j+1) (d := j/R+1) (c := 0) hR).mpr
      ⟨by nlinarith, hR⟩
    exact this
  · intro h
    exact (Nat.div_mod_unique (b := R) (a := j+1) (d := j/R) (c := j%R+1) hR).mpr
      ⟨by nlinarith, by omega⟩

/-- The invariant of the block loop before round `j`. -/
def H2cjsBlkInv (arr n R q m i a Rv : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ x, x ≠ q → x ≠ m → x ≠ i → σ.loc x = σ0.loc x) ∧
  σ.loc q = ((j/Rv : ℕ) : ℤ) ∧ σ.loc m = ((j%Rv : ℕ) : ℤ) ∧
  (∀ z, σ.mem z = if a ≤ z ∧ z < a+j then (((z-a)/Rv : ℕ) : ℤ) else σ0.mem z) ∧
  (∀ t < j, ((a+t : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem h2q3cjsBlk_proof : H2cjsBlk := by
  intro lim P d arr n R q m i a nv Rv σ r hsw harr hn hR hR0 hroom hqm hqi hmi hqa hqn hqR hma hmn
    hmR hia hin hiR
  have hW : ∀ t : ℕ, t ≤ lim.space → (t : ℤ) ≤ lim.word := fun t ht =>
    le_trans (by exact_mod_cast ht) hsw
  have hnw : (nv : ℤ) ≤ lim.word := hW nv (by omega)
  have h0w : (0 : ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hnw
  -- the two initial sets
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc q 0 } ∧ r' = r)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σa ra ⟨rfl, rfl⟩
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using h0w) trivial (by simp)
    (Q := fun σ' r' => σ' = { σ with loc := Function.update (Function.update σ.loc q 0) m 0 } ∧
      r' = ra) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σb rb ⟨rfl, rfl⟩
  refine IEnds.mono (T := 40*nv+30-2-2) ?_ le_rfl (fun _ _ h => h)
  refine IEnds.forVar (i := i) (hi := v n)
    (I := H2cjsBlkInv arr n R q m i a Rv σ rb) nv (fun _ => 20) ?_ ?_ ?_ ?_ hnw ?_
  · -- start
    refine ⟨fun x hx1 hx2 hx3 => ?_, ?_, ?_, fun z => ?_, fun t ht => by omega, subset_rfl⟩
    · simp [Function.update_apply, hx1, hx2, hx3]
    · simp [Function.update_apply, hqi]
    · simp [Function.update_apply, hmi]
    · simp
  · -- round
    intro j σ1 r1 hj hj_i ⟨h1, hq1, hm1, hmem, hlive, hsub⟩
    have e_arr : σ1.loc arr = (a : ℤ) := by rw [h1 arr (Ne.symm hqa) (Ne.symm hma) (Ne.symm hia)]; exact harr
    have e_R : σ1.loc R = (Rv : ℤ) := by rw [h1 R (Ne.symm hqR) (Ne.symm hmR) (Ne.symm hiR)]; exact hR
    have hajW : ((a+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    have hav : (v arr +' v i).val σ1 = ((a+j : ℕ) : ℤ) := by
      simp [Expr.val, Op.eval, e_arr, hj_i]
    have hjR := Nat.mod_lt j hR0
    have e_R' : σ1.loc R = (Rv : ℤ) := e_R
    have hjq : j/Rv ≤ j := Nat.div_le_self _ _
    obtain ⟨st1, st2⟩ := h2q3cjs_blk_step (R := Rv) (j := j) hR0
    refine IEnds.mono (T := 19) ?_ (by norm_num) (fun _ _ h => h)
    refine (IEnds.seq 5 (IEnds.store (a := v arr +' v i) (e := v q)
      (Q := fun σ' r' => σ' = { σ1 with mem := Function.update σ1.mem (a+j) ((j/Rv : ℕ) : ℤ) } ∧
        r' = insert ((a+j : ℕ) : ℤ) r1) ?_ ?_ ?_ (reads_reg (by simp [oracleNativeRegisterExpr])) (reads_reg (by simp [oracleNativeRegisterExpr]))
      (by simp [Expr.cost]) ?_) ?_ (by omega))
    · refine ⟨trivial, trivial, ?_⟩
      simp only [Op.eval, Expr.val, e_arr, hj_i]
      rw [abs_of_nonneg (by positivity)]; push_cast at hajW ⊢; exact hajW
    · refine trivial
    · rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : a+j < lim.space)⟩
    · rw [hav, Int.toNat_natCast]
      simp [Expr.val, hq1]
    · rintro σ2 r2 ⟨h2, rfl⟩
      have hl2 : σ2.loc = σ1.loc := by rw [h2]
      have hm2 : σ2.mem = Function.update σ1.mem (a+j) ((j/Rv : ℕ) : ℤ) := by rw [h2]
      have hjn : j < nv := hj
      have e2m : σ2.loc m = ((j%Rv : ℕ) : ℤ) := by rw [hl2]; exact hm1
      refine IEnds.seq 4 (IEnds.set (e := v m +' k 1)
        (Q := fun σ' r' => σ' = { σ2 with loc := Function.update σ2.loc m (((j%Rv : ℕ) : ℤ) + 1) } ∧
          r' = insert ((a+j : ℕ) : ℤ) r1)
        ?_ (reads_reg (by simp [oracleNativeRegisterExpr])) (by simp [Expr.cost]) ?_) ?_ (by omega)
      · refine ⟨trivial, ?_, ?_⟩
        · change ((1 : ℕ) : ℤ) ≤ lim.word
          exact hW 1 (by omega)
        · simp only [Op.eval, Expr.val, e2m]
          rw [abs_of_nonneg (by positivity)]
          have hmj := Nat.mod_le j Rv
          have : j%Rv+1 ≤ nv := by omega
          exact_mod_cast hW _ (by omega)
      · refine ⟨?_, rfl⟩
        simp [Expr.val, Op.eval, e2m]
      rintro σ3 r3 ⟨h3, rfl⟩
      have l3 : ∀ x, x ≠ m → σ3.loc x = σ1.loc x := fun x hx => by
        simp [h3, Function.update_apply, hx, hl2]
      have l3m : σ3.loc m = ((j%Rv : ℕ) : ℤ) + 1 := by simp [h3]
      have m3 : σ3.mem = Function.update σ1.mem (a+j) ((j/Rv : ℕ) : ℤ) := by rw [h3]; exact hm2
      have fin : ∀ σ' : State, (∀ x, x ≠ q → x ≠ m → x ≠ i → σ'.loc x = σ1.loc x) →
          σ'.loc i = j → σ'.loc q = (((j+1)/Rv : ℕ) : ℤ) → σ'.loc m = (((j+1)%Rv : ℕ) : ℤ) →
          σ'.mem = Function.update σ1.mem (a+j) ((j/Rv : ℕ) : ℤ) →
          σ'.loc i = j ∧ H2cjsBlkInv arr n R q m i a Rv σ rb (j+1)
            { σ' with loc := Function.update σ'.loc i ((j : ℤ)+1) } (insert ((a+j : ℕ) : ℤ) r1) := by
        intro σ' f1 f2 f3 f4 f5
        refine ⟨f2, fun x hx1 hx2 hx3 => ?_, ?_, ?_, fun z => ?_, fun t ht => ?_, ?_⟩
        · simp [Function.update_apply, hx3, f1 x hx1 hx2 hx3, h1 x hx1 hx2 hx3]
        · simp [Function.update_apply, hqi, f3]
        · simp [Function.update_apply, hmi, f4]
        · simp only [f5, Function.update_apply, hmem z]
          by_cases hz : z = a+j
          · subst hz; simp
          · rw [if_neg hz]
            by_cases hz2 : a ≤ z ∧ z < a+j
            · rw [if_pos hz2, if_pos (by omega)]
            · rw [if_neg hz2, if_neg (by omega)]
        · by_cases ht' : t < j
          · exact Set.mem_insert_of_mem _ (hlive t ht')
          · have : t = j := by omega
            subst this; exact Set.mem_insert _ _
        · exact hsub.trans (Set.subset_insert _ _)
      refine IEnds.ite (c := v m =' v R) ?_ (condReads_reg (by simp [oracleNativeRegisterExpr])
        (by simp [oracleNativeRegisterExpr])).2 ?_ ?_ (by simp [Cond.cost])
      · simp [Cond.Safe, Expr.Safe, Expr.val]
      · intro hH
        have hH2 : σ3.loc m = σ3.loc R := hH
        rw [l3m, l3 R (Ne.symm hmR), e_R'] at hH2
        have hH' : j%Rv+1 = Rv := by exact_mod_cast hH2
        obtain ⟨st1', st2'⟩ := st1 hH'
        have hq3 : σ3.loc q = (((j/Rv : ℕ)) : ℤ) := by rw [l3 q hqm]; exact hq1
        have hqW : (((j/Rv : ℕ)+1 : ℕ) : ℤ) ≤ lim.word := hW _ (by
          have := Nat.div_le_self j Rv
          omega)
        refine IEnds.seq 2 (IEnds.set (e := k 0)
          (Q := fun σ' r' => σ' = { σ3 with loc := Function.update σ3.loc m 0 } ∧
            r' = insert ((a+j : ℕ) : ℤ) r1) (by simpa using h0w) trivial (by simp) ⟨rfl, by simp [Expr.val]⟩)
          ?_ (by simp [Cond.cost, Expr.cost])
        rintro σ4 r4 ⟨h4, rfl⟩
        have l4 : ∀ x, x ≠ m → σ4.loc x = σ3.loc x := fun x hx => by
          simp [h4, Function.update_apply, hx]
        have l4m : σ4.loc m = 0 := by simp [h4]
        have m4 : σ4.mem = σ3.mem := by rw [h4]
        refine IEnds.mono (T := 4) (IEnds.set (e := v q +' k 1)
          (Q := fun σ' r' => σ' = { σ4 with loc := Function.update σ4.loc q (σ4.loc q + 1) } ∧
            r' = insert ((a+j : ℕ) : ℤ) r1) ?_ (reads_reg (by simp [oracleNativeRegisterExpr]))
          (by simp [Expr.cost]) ⟨rfl, rfl⟩) (by simp [Cond.cost, Expr.cost]) ?_
        · refine ⟨trivial, ?_, ?_⟩
          · change ((1 : ℕ) : ℤ) ≤ lim.word
            exact hW 1 (by omega)
          · simp only [Op.eval, Expr.val, l4 q hqm, hq3]
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast hqW
        · rintro σ5 r5 ⟨h5, rfl⟩
          refine fin σ5 (fun x hx1 hx2 hx3 => ?_) ?_ ?_ ?_ ?_
          · rw [h5]; simp [Function.update_apply, hx1, l4 x hx2, l3 x hx2, h1 x hx1 hx2 hx3]
          · rw [h5]; simp [Function.update_apply, hqi.symm, hmi.symm, l4 i hmi.symm, l3 i hmi.symm, hj_i]
          · rw [h5]; simp [l4 q hqm, hq3, st1']
          · rw [h5]; simp [Function.update_apply, hqm.symm, l4m, st2']
          · rw [h5]; simp only [m4, m3]
      · intro hH
        have hH2 : ¬ σ3.loc m = σ3.loc R := hH
        rw [l3m, l3 R (Ne.symm hmR), e_R'] at hH2
        have hH' : j%Rv+1 ≠ Rv := by
          intro h; apply hH2; exact_mod_cast h
        obtain ⟨st1', st2'⟩ := st2 hH'
        refine IEnds.skip ?_
        refine fin σ3 (fun x hx1 hx2 hx3 => ?_) ?_ ?_ ?_ ?_
        · rw [l3 x hx2, h1 x hx1 hx2 hx3]
        · rw [l3 i hmi.symm, hj_i]
        · rw [l3 q hqm, hq1, st1']
        · rw [l3m, st2']; push_cast; ring
        · exact m3
  · intro σ1 r1 h31 ⟨h1, hq1, hm1, hmem, hlive, hsub⟩
    exact ⟨h1, hmem, hlive, hsub⟩
  · intro j σ1 r1 hj hji ⟨h1, hq1, hm1, hmem, hlive, hsub⟩
    have e_n : σ1.loc n = (nv : ℤ) := by
      rw [h1 n (Ne.symm hqn) (Ne.symm hmn) (Ne.symm hin)]; exact hn
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, e_n],
      reads_reg (by simp [oracleNativeRegisterExpr])⟩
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
# H2 / Q3, c1' `jobs`, JB: the tail of the incidence body (four `S` stores, two counts, `k+1`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The part of the incidence body after the selection of the entry. -/
def h2q3cjsIncTail : Stmt :=
  .store (v 19 +' k 4 *' v 47) (v 41) ;; .store (v 19 +' k 4 *' v 47 +' k 1) (v 44) ;;
  .store (v 19 +' k 4 *' v 47 +' k 2) (v 45) ;; .store (v 19 +' k 4 *' v 47 +' k 3) (v 46) ;;
  .store (v 14 +' v 44) (M (v 14 +' v 44) +' k 1) ;;
  .store (v 15 +' v 41) (M (v 15 +' v 41) +' k 1) ;;
  .set 47 (v 47 +' k 1)

theorem h2q3cjs_lay (y : H2cjsLay) :
    y.cz = y.cn+y.L+1 ∧ y.cj = y.cz+y.q ∧ y.rowB = y.cj+y.L+1 ∧ y.colB = y.rowB+y.q ∧
    y.S = y.colB+y.c ∧ y.ct = y.S+4*y.N ∧ y.qb = y.ct+3*(y.L+1) ∧ y.rb2 = y.qb+y.N ∧
    y.zt = y.rb2+2*y.N ∧ y.rcd = y.zt+y.N ∧ y.top = y.rcd+4 ∧ y.cn = y.fr :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem h2q3cjs_cntJ_succ (Sq : List H2cjsEnt) (k : ℕ) (e : H2cjsEnt) (h : Sq[k]? = some e) (j : ℕ) :
    h2q3cjsCntJ (Sq.take (k+1)) j = h2q3cjsCntJ (Sq.take k) j + (if e.2.1 = j then 1 else 0) := by
  unfold h2q3cjsCntJ
  rw [List.take_add_one, h]
  by_cases hj : e.2.1 = j <;> simp [List.filter_append, hj]

theorem h2q3cjs_cntZ_succ (Sq : List H2cjsEnt) (k : ℕ) (e : H2cjsEnt) (h : Sq[k]? = some e) (z : ℕ) :
    h2q3cjsCntZ (Sq.take (k+1)) z = h2q3cjsCntZ (Sq.take k) z + (if e.1 = z then 1 else 0) := by
  unfold h2q3cjsCntZ
  rw [List.take_add_one, h]
  by_cases hj : e.1 = z <;> simp [List.filter_append, hj]

theorem h2q3cjs_cntJ_le (Sq : List H2cjsEnt) (k j : ℕ) : h2q3cjsCntJ (Sq.take k) j ≤ k := by
  unfold h2q3cjsCntJ
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3cjs_cntZ_le (Sq : List H2cjsEnt) (k z : ℕ) : h2q3cjsCntZ (Sq.take k) z ≤ k := by
  unfold h2q3cjsCntZ
  exact (List.length_filter_le _ _).trans (by simp)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjs_idx0Inc {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (hb : ((A+c*I : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i) ((A+c*I : ℕ) : ℤ) := by
  have h1 : ((c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : c*I ≤ A+c*I)) hb
  exact ESR.addN (ESR.var ha) (ESR.mulN (ESR.const hc) (ESR.var hi) h1) hb

theorem h2q3cjs_idxInc {σ : State} {r : Set ℤ} {a i : ℕ} {A I : ℕ} (c o : ℕ) (ha : σ.loc a = A)
    (hi : σ.loc i = I) (hc : (c : ℤ) ≤ lim.word) (ho : (o : ℤ) ≤ lim.word)
    (hb : ((A+c*I+o : ℕ) : ℤ) ≤ lim.word) :
    ESR lim σ r (v a +' k c *' v i +' k o) ((A+c*I+o : ℕ) : ℤ) := by
  have h2 : ((A+c*I : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : A+c*I ≤ A+c*I+o)) hb
  exact ESR.addN (a := v a +' k c *' v i) (b := k o) (za := A+c*I) (zb := o)
    (h2q3cjs_idx0Inc c ha hi hc h2) (ESR.const ho) hb

set_option maxHeartbeats 2000000 in
theorem h2q3cjs_tailInc {y : H2cjsLay} {Sq : List H2cjsEnt} {σ : State} {r : Set ℤ} {kk z jb rm cm : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ) (htop : y.top ≤ lim.space)
    (h41 : σ.loc 41 = z) (h44 : σ.loc 44 = jb) (h45 : σ.loc 45 = rm) (h46 : σ.loc 46 = cm)
    (h47 : σ.loc 47 = kk) (hk : Sq[kk]? = some (z,jb,rm,cm)) (hkN : kk < y.N) (hz : z < y.q)
    (hj : jb ≤ y.L) (hP : H2cjsP1 y Sq kk σ.mem r) :
    IEnds lim P d h2q3cjsIncTail σ r 200 fun σ' r' =>
      (∀ x, x ≠ 47 → σ'.loc x = σ.loc x) ∧ σ'.loc 47 = ((kk+1 : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (kk+1) σ'.mem r' ∧
      (∀ a, (a < y.cn ∨ y.cj ≤ a) → (a < y.S ∨ y.ct ≤ a) → σ'.mem a = σ.mem a) ∧ r ⊆ r' := by
  obtain ⟨-, -, -, -, -, h14, h15, -, -, -, h19, -⟩ := hR
  obtain ⟨hS, hcn, hcz⟩ := hP
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := h2q3cjs_lay y
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hjL : jb < y.L+1 := by omega
  obtain ⟨cJm, cJl⟩ := hcn jb hjL
  obtain ⟨cZm, cZl⟩ := hcz z hz
  set cJ := h2q3cjsCntJ (Sq.take kk) jb with hcJ
  set cZ := h2q3cjsCntZ (Sq.take kk) z with hcZ
  have hcJle : cJ ≤ kk := h2q3cjs_cntJ_le Sq kk jb
  have hcZle : cZ ≤ kk := h2q3cjs_cntZ_le Sq kk z
  have a0 : y.S+4*kk+3 < lim.space := by omega
  have aJ : y.cn+jb < y.S := by omega
  have aZ : y.cz+z < y.S := by omega
  have eS : y.S+4*kk = y.S+4*kk := rfl
  refine IEnds.h2crStore (b := y.S+4*kk) (z := (z : ℤ))
    (h2q3cjs_idx0Inc 4 h19 h47 (by norm_num; omega) (hW _ (by omega))) (ESR.var h41) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := y.S+4*kk+1) (z := (jb : ℤ))
    (h2q3cjs_idxInc 4 1 h19 h47 (hW _ (by omega)) (hW _ (by omega)) (hW _ (by omega)))
    (ESR.var h44) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := y.S+4*kk+2) (z := (rm : ℤ))
    (h2q3cjs_idxInc 4 2 h19 h47 (hW _ (by omega)) (hW _ (by omega)) (hW _ (by omega)))
    (ESR.var h45) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := y.S+4*kk+3) (z := (cm : ℤ))
    (h2q3cjs_idxInc 4 3 h19 h47 (hW _ (by omega)) (hW _ (by omega)) (hW _ (by omega)))
    (ESR.var h46) (by omega) (by simp only [Expr.cost]; omega) ?_
  have bW : ∀ q : ℕ, q < lim.space → (q : ℤ) ≤ lim.word := fun q hq => hW q hq.le
  refine IEnds.h2crStore (b := y.cn+jb) (z := ((cJ+1 : ℕ) : ℤ))
    (ESR.addN (ESR.var h14) (ESR.var h44) (bW _ (by omega)))
    (ESR.addN (a := M (v 14 +' v 44)) (b := k 1) (za := cJ) (zb := 1)
      (ESR.load (a := v 14 +' v 44) (z := y.cn+jb) (ESR.addN (ESR.var h14) (ESR.var h44) (bW _ (by omega)))
        (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact cJm)
        (by exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ cJl)))))
      (ESR.const (by omega)) (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := y.cz+z) (z := ((cZ+1 : ℕ) : ℤ))
    (ESR.addN (ESR.var h15) (ESR.var (x := 41) h41) (bW _ (by omega)))
    (ESR.addN (a := M (v 15 +' v 41)) (b := k 1) (za := cZ) (zb := 1)
      (ESR.load (a := v 15 +' v 41) (z := y.cz+z) (ESR.addN (ESR.var h15) (ESR.var h41) (bW _ (by omega)))
        (by omega) (by simp only [Function.update_apply]; split_ifs <;> first | omega | exact cZm)
        (by exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ cZl))))))
      (ESR.const (by omega)) (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((kk+1 : ℕ) : ℤ)) (ESR.addN (a := v 47) (b := k 1) (za := kk)
    (zb := 1) (ESR.var h47) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  dsimp only
  have lm : ∀ a ∈ ({y.S+4*kk, y.S+4*kk+1, y.S+4*kk+2, y.S+4*kk+3, y.cn+jb, y.cz+z} : Finset ℕ),
      ((a : ℕ) : ℤ) ∈ (insert ((y.cz+z : ℕ) : ℤ) (insert ((y.cn+jb : ℕ) : ℤ)
        (insert ((y.S+4*kk+3 : ℕ) : ℤ) (insert ((y.S+4*kk+2 : ℕ) : ℤ)
          (insert ((y.S+4*kk+1 : ℕ) : ℤ) (insert ((y.S+4*kk : ℕ) : ℤ) r)))))) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have lr : ∀ a : ℤ, a ∈ r → a ∈ (insert ((y.cz+z : ℕ) : ℤ) (insert ((y.cn+jb : ℕ) : ℤ)
        (insert ((y.S+4*kk+3 : ℕ) : ℤ) (insert ((y.S+4*kk+2 : ℕ) : ℤ)
          (insert ((y.S+4*kk+1 : ℕ) : ℤ) (insert ((y.S+4*kk : ℕ) : ℤ) r)))))) := by
    intro a ha; simp [ha]
  refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, ⟨?_, ?_, ?_⟩, ?_, fun a ha => lr a ha⟩
  · intro k' hk' e he
    by_cases hkk : k' = kk
    · subst hkk
      rw [hk] at he
      cases he
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
      · intro i hi
        have := lm (y.S+4*k'+i) (by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
        exact this
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hS k' (by omega) e he
      have nz : ∀ i < 4, ∀ j < 4, y.S+4*k'+i ≠ y.S+4*kk+j := by intros; omega
      refine ⟨?_, ?_, ?_, ?_, fun i hi => lr _ (a5 i hi)⟩
      · simpa (disch := omega) only [Function.update_of_ne] using a1
      · simpa (disch := omega) only [Function.update_of_ne] using a2
      · simpa (disch := omega) only [Function.update_of_ne] using a3
      · simpa (disch := omega) only [Function.update_of_ne] using a4
  · intro i hi
    rw [h2q3cjs_cntJ_succ _ _ _ hk]
    by_cases hij : jb = i
    · rw [← hij]
      refine ⟨?_, lm (y.cn+jb) (by simp)⟩
      simp (disch := omega) only [Function.update_of_ne, Function.update_self, if_true]
      push_cast; rfl
    · obtain ⟨c1, c2⟩ := hcn i hi
      refine ⟨?_, lr _ c2⟩
      simp (disch := omega) only [Function.update_of_ne]
      simpa [hij] using c1
  · intro i hi
    rw [h2q3cjs_cntZ_succ _ _ _ hk]
    by_cases hij : z = i
    · rw [← hij]
      refine ⟨?_, lm (y.cz+z) (by simp)⟩
      simp (disch := omega) only [Function.update_self, if_true]
      push_cast; rfl
    · obtain ⟨c1, c2⟩ := hcz i hi
      refine ⟨?_, lr _ c2⟩
      simp (disch := omega) only [Function.update_of_ne]
      simpa [hij] using c1
  · intro a h1 h2
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl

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
# H2 / Q3, c1' `jobs`, JB: one round of the incidence loop
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The selection of the entry (registers `44..46`). -/
def h2q3cjsIncSel : Stmt :=
  .ite (v 29 <' k 1)
    (.set 44 (v 4) ;; .set 45 (k 0) ;; .set 46 (k 0))
    (.set 48 (M (v 17 +' v 42)) ;; .set 49 (M (v 18 +' v 43)) ;;
      .set 44 (v 36 +' v 48 *' v 34 +' v 49) ;;
      .set 45 (v 42 -' v 48 *' v 31) ;; .set 46 (v 43 -' v 49 *' v 32))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjs_ltCInc {σ : State} {r : Set ℤ} {a b : Expr} {za zb : ℤ} (ha : ESR lim σ r a za)
    (hb : ESR lim σ r b zb) :
    Cond.Safe lim σ (a <' b) ∧ (Cond.Holds σ (a <' b) ↔ za < zb) ∧
      OracleNativeConditionReads σ r (a <' b) :=
  ⟨⟨ha.1,hb.1⟩,by simp only [Cond.Holds,ha.2.1,hb.2.1],⟨ha.2.2,hb.2.2⟩⟩

theorem h2q3cjs_sel {σ : State} {r : Set ℤ} {has : Bool} {L jb NC R C row job rb cb rowB colB : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h1w : (1 : ℤ) ≤ lim.word) (h29 : σ.loc 29 = (if has then 1 else 0))
    (h4 : σ.loc 4 = L) (h36 : σ.loc 36 = jb) (h34 : σ.loc 34 = NC) (h31 : σ.loc 31 = R)
    (h32 : σ.loc 32 = C) (h42 : σ.loc 42 = row) (h43 : σ.loc 43 = job) (h17 : σ.loc 17 = rowB)
    (h18 : σ.loc 18 = colB) (hL : L ≤ lim.space)
    (hrow : has = true → rowB+row < lim.space ∧ σ.mem (rowB+row) = rb ∧ ((rowB+row : ℕ) : ℤ) ∈ r ∧
      colB+job < lim.space ∧ σ.mem (colB+job) = cb ∧ ((colB+job : ℕ) : ℤ) ∈ r ∧
      rb*R ≤ row ∧ cb*C ≤ job ∧ jb+rb*NC+cb ≤ lim.space ∧ row ≤ lim.space ∧ job ≤ lim.space) :
    IEnds lim P d h2q3cjsIncSel σ r 130 fun σ' r' =>
      (∀ x, x ≠ 44 → x ≠ 45 → x ≠ 46 → x ≠ 48 → x ≠ 49 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧
      r' = r ∧
      σ'.loc 44 = ((h2q3cjsEntOf has L jb NC R C 0 row job rb cb).2.1 : ℕ) ∧
      σ'.loc 45 = ((h2q3cjsEntOf has L jb NC R C 0 row job rb cb).2.2.1 : ℕ) ∧
      σ'.loc 46 = ((h2q3cjsEntOf has L jb NC R C 0 row job rb cb).2.2.2 : ℕ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3cjsIncSel
  have hc : ∀ σ1 : State, ∀ r1 : Set ℤ, σ1.loc 29 = (if has then 1 else 0) →
      Cond.Safe lim σ1 (v 29 <' k 1) ∧ (Cond.Holds σ1 (v 29 <' k 1) ↔ has = false) ∧
        OracleNativeConditionReads σ1 r1 (v 29 <' k 1) := by
    intro σ1 r1 h
    have := h2q3cjs_ltCInc (lim := lim) (r := r1) (ESR.var h : ESR lim σ1 r1 (v 29) _)
      (ESR.const (n := 1) h1w : ESR lim σ1 r1 (k 1) _)
    refine ⟨this.1, ?_, this.2.2⟩
    rw [this.2.1]; cases has <;> simp
  obtain ⟨c1, c2, c3⟩ := hc σ r h29
  refine IEnds.ite c1 c3 (fun hh => ?_) (fun hh => ?_) (by simp [Cond.cost, Expr.cost])
  · have hf : has = false := c2.1 hh
    subst hf
    refine IEnds.h2crSetE (z := (L : ℤ)) (ESR.var h4) (by simp [Expr.cost]) ?_
    refine IEnds.h2crSetE (z := 0) (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
    refine IEnds.h2crSetLast (z := 0) (ESR.const (n := 0) (by omega)) (by simp [Expr.cost]) ?_
    refine ⟨fun x h44 h45 h46 _ _ => by simp [Function.update_apply, h44, h45, h46], rfl, rfl, ?_, ?_, ?_⟩ <;>
      simp [Function.update_apply, h2q3cjsEntOf]
  · have hf : has = true := by
      cases has
      · exact absurd (c2.2 rfl) hh
      · rfl
    subst hf
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hrow rfl
    refine IEnds.h2crSetE (z := (rb : ℤ))
      (ESR.load (a := v 17 +' v 42) (z := rowB+row) (ESR.addN (ESR.var h17) (ESR.var h42) (hW _ (by omega)))
        a1 a2 a3) (by simp [Expr.cost]) ?_
    refine IEnds.h2crSetE (z := (cb : ℤ))
      (ESR.load (a := v 18 +' v 43) (z := colB+job)
        (ESR.addN (ESR.var (by simp [Function.update_apply, h18])) (ESR.var (by simp [Function.update_apply, h43]))
          (hW _ (by omega))) a4 a5 a6) (by simp [Expr.cost]) ?_
    have e48 : (Function.update σ.loc 48 (rb : ℤ)) 48 = (rb : ℤ) := by simp
    refine IEnds.h2crSetE (z := ((jb+rb*NC+cb : ℕ) : ℤ))
      (ESR.addN (a := v 36 +' v 48 *' v 34) (b := v 49) (za := jb+rb*NC) (zb := cb)
        (ESR.addN (ESR.var (by simp [Function.update_apply, h36]))
          (ESR.mulN (ESR.var (by simp [Function.update_apply])) (ESR.var (by simp [Function.update_apply, h34]))
            (hW _ (by nlinarith [a9]))) (hW _ (by omega)))
        (ESR.var (by simp [Function.update_apply])) (hW _ (by omega))) (by simp [Expr.cost]) ?_
    refine IEnds.h2crSetE (z := ((row-rb*R : ℕ) : ℤ))
      (ESR.subN (a := v 42) (b := v 48 *' v 31) (za := row) (zb := rb*R)
        (ESR.var (by simp [Function.update_apply, h42]))
        (ESR.mulN (ESR.var (by simp [Function.update_apply])) (ESR.var (by simp [Function.update_apply, h31]))
          (hW _ (by omega))) a7 (hW _ (by omega))) (by simp [Expr.cost]) ?_
    refine IEnds.h2crSetLast (z := ((job-cb*C : ℕ) : ℤ))
      (ESR.subN (a := v 43) (b := v 49 *' v 32) (za := job) (zb := cb*C)
        (ESR.var (by simp [Function.update_apply, h43]))
        (ESR.mulN (ESR.var (by simp [Function.update_apply])) (ESR.var (by simp [Function.update_apply, h32]))
          (hW _ (by omega))) a8 (hW _ (by omega))) (by simp [Expr.cost]) ?_
    refine ⟨fun x h44 h45 h46 h48 h49 => by simp [Function.update_apply, h44, h45, h46, h48, h49],
      rfl, rfl, ?_, ?_, ?_⟩ <;> simp [Function.update_apply, h2q3cjsEntOf]

set_option maxHeartbeats 4000000 in
theorem h2q3cjs_core {y : H2cjsLay} {Sq : List H2cjsEnt} {σ σ3 : State} {r : Set ℤ} {has : Bool}
    {jb NC R C z row job rb cb kk : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ) (htop : y.top ≤ lim.space)
    (h29 : σ.loc 29 = (if has then 1 else 0))
    (h31 : σ.loc 31 = R) (h32 : σ.loc 32 = C) (h34 : σ.loc 34 = NC) (h36 : σ.loc 36 = jb)
    (h47 : σ.loc 47 = kk) (hkN : kk < y.N)
    (hk : Sq[kk]? = some (h2q3cjsEntOf has y.L jb NC R C z row job rb cb))
    (hz : z < y.q) (hjL : (h2q3cjsEntOf has y.L jb NC R C z row job rb cb).2.1 ≤ y.L)
    (hrow : has = true → σ.mem (y.rowB+row) = (rb : ℤ) ∧ ((y.rowB+row : ℕ) : ℤ) ∈ r ∧
      σ.mem (y.colB+job) = (cb : ℤ) ∧ ((y.colB+job : ℕ) : ℤ) ∈ r ∧
      rb*R ≤ row ∧ cb*C ≤ job ∧ row < y.q ∧ job < y.c)
    (hP : H2cjsP1 y Sq kk σ.mem r)
    (g : ∀ x, x ≠ 41 → x ≠ 42 → x ≠ 43 → σ3.loc x = σ.loc x) (e41 : σ3.loc 41 = z)
    (e42 : σ3.loc 42 = row) (e43 : σ3.loc 43 = job) (gm : σ3.mem = σ.mem) :
    IEnds lim P d (h2q3cjsIncSel ;; h2q3cjsIncTail) σ3 r 330 fun σ' r' =>
      (∀ x, (x < 41 ∨ 49 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 47 = ((kk+1 : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (kk+1) σ'.mem r' ∧
      (∀ a, (a < y.cn ∨ y.cj ≤ a) → (a < y.S ∨ y.ct ≤ a) → σ'.mem a = σ.mem a) ∧ r ⊆ r' := by
  obtain ⟨r2, r4, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := h2q3cjs_lay y
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hspace : 4 ≤ lim.space := by omega
  have hsel := h2q3cjs_sel (lim := lim) (P := P) (d := d) (σ := σ3) (r := r) (has := has)
    (L := y.L) (jb := jb) (NC := NC) (R := R) (C := C) (row := row) (job := job) (rb := rb)
    (cb := cb) (rowB := y.rowB) (colB := y.colB) hsw (by omega)
    (by rw [g 29 (by omega) (by omega) (by omega)]; exact h29)
    (by rw [g 4 (by omega) (by omega) (by omega)]; exact r4)
    (by rw [g 36 (by omega) (by omega) (by omega)]; exact h36)
    (by rw [g 34 (by omega) (by omega) (by omega)]; exact h34)
    (by rw [g 31 (by omega) (by omega) (by omega)]; exact h31)
    (by rw [g 32 (by omega) (by omega) (by omega)]; exact h32) e42 e43
    (by rw [g 17 (by omega) (by omega) (by omega)]; exact r17)
    (by rw [g 18 (by omega) (by omega) (by omega)]; exact r18) (by omega)
    (fun hh => by
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hrow hh
      have hh' : has = true := hh
      subst hh'
      have hent := hjL
      simp only [h2q3cjsEntOf, if_true] at hent
      refine ⟨by omega, by rw [gm]; exact b1, b2, by omega, by rw [gm]; exact b3, b4, b5, b6,
        by omega, by omega, by omega⟩)
  refine IEnds.seq 130 hsel ?_ (by omega)
  rintro σ' r' ⟨s1, s2, s3, s4, s5, s6⟩
  subst s3
  have hg : ∀ x, x < 41 ∨ 49 < x → σ'.loc x = σ.loc x := fun x hx => by
    rw [s1 x (by omega) (by omega) (by omega) (by omega) (by omega),
      g x (by omega) (by omega) (by omega)]
  have hRσ' : H2cjsRegs y σ' := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      first | (rw [hg _ (by omega)]; assumption)
  have hmem : σ'.mem = σ.mem := by rw [s2, gm]
  have hjL0 : (h2q3cjsEntOf has y.L jb NC R C 0 row job rb cb).2.1 ≤ y.L := by
    cases has <;> simpa [h2q3cjsEntOf] using hjL
  have hk' : Sq[kk]? = some (z, (h2q3cjsEntOf has y.L jb NC R C 0 row job rb cb).2.1,
      (h2q3cjsEntOf has y.L jb NC R C 0 row job rb cb).2.2.1,
      (h2q3cjsEntOf has y.L jb NC R C 0 row job rb cb).2.2.2) := by
    cases has <;> simpa [h2q3cjsEntOf] using hk
  refine (h2q3cjs_tailInc (lim := lim) (P := P) (d := d) hsw hRσ' htop
    (by rw [s1 41 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact e41)
    s4 s5 s6 (by rw [s1 47 (by omega) (by omega) (by omega) (by omega) (by omega), g 47 (by omega) (by omega) (by omega)]; exact h47) hk' hkN hz hjL0 (by rw [hmem]; exact hP)).mono
    (by omega) ?_
  rintro σ'' r'' ⟨t1, t2, t3, t4, t5⟩
  refine ⟨fun x hx => ?_, t2, ?_, ?_, t5⟩
  · rw [t1 x (by omega), hg x hx]
  · exact t3
  · intro a h1 h2; rw [t4 a h1 h2, hmem]

set_option maxHeartbeats 4000000 in
theorem h2q3cjs_round {y : H2cjsLay} {Sq : List H2cjsEnt} {σ : State} {r : Set ℤ} {has : Bool}
    {ip t kk jobTab jb NC R C z row job rb cb : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ) (htop : y.top ≤ lim.space)
    (h10 : σ.loc 10 = jobTab) (h27 : σ.loc 27 = ip) (h29 : σ.loc 29 = (if has then 1 else 0))
    (h31 : σ.loc 31 = R) (h32 : σ.loc 32 = C) (h34 : σ.loc 34 = NC) (h36 : σ.loc 36 = jb)
    (h40 : σ.loc 40 = t) (h47 : σ.loc 47 = kk) (hkN : kk < y.N)
    (hk : Sq[kk]? = some (h2q3cjsEntOf has y.L jb NC R C z row job rb cb))
    (hz : z < y.q) (hjL : (h2q3cjsEntOf has y.L jb NC R C z row job rb cb).2.1 ≤ y.L)
    (hm : σ.mem (ip+2*t) = (z : ℤ) ∧ ((ip+2*t : ℕ) : ℤ) ∈ r ∧
      σ.mem (ip+2*t+1) = (row : ℤ) ∧ ((ip+2*t+1 : ℕ) : ℤ) ∈ r ∧
      σ.mem (jobTab+z) = (job : ℤ) ∧ ((jobTab+z : ℕ) : ℤ) ∈ r)
    (hlt : ip+2*t+1 < lim.space ∧ jobTab+z < lim.space)
    (hrow : has = true → σ.mem (y.rowB+row) = (rb : ℤ) ∧ ((y.rowB+row : ℕ) : ℤ) ∈ r ∧
      σ.mem (y.colB+job) = (cb : ℤ) ∧ ((y.colB+job : ℕ) : ℤ) ∈ r ∧
      rb*R ≤ row ∧ cb*C ≤ job ∧ row < y.q ∧ job < y.c)
    (hP : H2cjsP1 y Sq kk σ.mem r) :
    IEnds lim P d h2q3cjsIncBody σ r 380 fun σ' r' =>
      (∀ x, (x < 41 ∨ 49 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 47 = ((kk+1 : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (kk+1) σ'.mem r' ∧
      (∀ a, (a < y.cn ∨ y.cj ≤ a) → (a < y.S ∨ y.ct ≤ a) → σ'.mem a = σ.mem a) ∧ r ⊆ r' := by
  obtain ⟨hm1, hl1, hm2, hl2, hm3, hl3⟩ := hm
  obtain ⟨hlt1, hlt2⟩ := hlt
  have hR0 := hR
  obtain ⟨r2, r4, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := h2q3cjs_lay y
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hspace : 4 ≤ lim.space := by omega
  unfold h2q3cjsIncBody
  refine IEnds.h2crSetE (z := (z : ℤ))
    (ESR.load (a := v 27 +' k 2 *' v 40) (z := ip+2*t)
      (h2q3cjs_idx0Inc 2 h27 h40 (by omega) (hW _ (by omega))) (by omega) hm1 hl1)
    (by simp [Expr.cost]) ?_
  refine IEnds.h2crSetE (z := (row : ℤ))
    (ESR.load (a := v 27 +' k 2 *' v 40 +' k 1) (z := ip+2*t+1)
      (h2q3cjs_idxInc 2 1 (by simpa [Function.update_apply] using h27)
        (by simpa [Function.update_apply] using h40) (by omega) (by omega) (hW _ (by omega)))
      hlt1 hm2 hl2) (by simp [Expr.cost]) ?_
  refine IEnds.h2crSetE (z := (job : ℤ))
    (ESR.load (a := v 10 +' v 41) (z := jobTab+z)
      (ESR.addN (ESR.var (by simpa [Function.update_apply] using h10))
        (ESR.var (x := 41) (z := (z : ℤ)) (by simp [Function.update_apply])) (hW _ (by omega))) hlt2 hm3 hl3)
    (by simp [Expr.cost]) ?_
  refine (h2q3cjs_core (σ := σ) (has := has) (jb := jb) (NC := NC) (R := R) (C := C) (z := z)
    (row := row) (job := job) (rb := rb) (cb := cb) (kk := kk) hsw hR0 htop h29 h31 h32 h34 h36 h47
    hkN hk hz hjL hrow hP ?_ ?_ ?_ ?_ ?_).mono ?_ (fun _ _ h => h)
  · intro x h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · rfl
  · simp [Expr.cost]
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
# H2 / Q3, c1' `jobs`, JB: the incidence loop (`H2cjsInc`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option maxHeartbeats 4000000 in
theorem h2q3cjsInc_proof : H2cjsInc := by
  intro lim P d y Sq σ r has ip cnt k0 jobTab jb NC R C zF rowF jobF rbF cbF hsw hR htop h10 h27 h28
    h29 h31 h32 h34 h36 h47 hSq hkN hkS hent hmem hrowB hfr hrq hP
  have hR0 := hR
  obtain ⟨r2, r4, r11, r12, r13, r14, r15, r16, r17, r18, r19, r20, r21, r22, r23, r24⟩ := hR
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := h2q3cjs_lay y
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  let Inv : ℕ → State → Set ℤ → Prop := fun j σ1 r1 =>
    (∀ x, (x < 40 ∨ 49 < x) → σ1.loc x = σ.loc x) ∧ σ1.loc 47 = ((k0+j : ℕ) : ℤ) ∧
    H2cjsP1 y Sq (k0+j) σ1.mem r1 ∧
    (∀ a, (a < y.cn ∨ y.cj ≤ a) → (a < y.S ∨ y.ct ≤ a) → σ1.mem a = σ.mem a) ∧ r ⊆ r1
  refine IEnds.forVar (P := P) (d := d) (hi := v 28) (Q := fun σ' r' =>
    (∀ x, (x < 40 ∨ 49 < x) → σ'.loc x = σ.loc x) ∧ σ'.loc 47 = ((k0+cnt : ℕ) : ℤ) ∧
      H2cjsP1 y Sq (k0+cnt) σ'.mem r' ∧ H2cjsP1Frame y σ.mem σ'.mem ∧ r ⊆ r')
    Inv cnt (fun _ => 380) ?_ ?_ ?_ ?_ (hW _ (by omega)) ?_
  · refine ⟨fun x hx => ?_, ?_, ?_, fun a _ _ => rfl, subset_rfl⟩
    · simp [Function.update_apply]; intro h; omega
    · simpa [Function.update_apply] using h47
    · exact hP
  · intro j σ1 r1 hj hj40 ⟨i1, i2, i3, i4, i5⟩
    have hR1 : H2cjsRegs y σ1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | (rw [i1 _ (by omega)]; assumption)
    obtain ⟨m1, m2, m3, m4, m5, m6⟩ := hmem j hj
    obtain ⟨hf1, hf2⟩ := hfr j hj
    have hst : ∀ a, a < y.fr → σ1.mem a = σ.mem a := fun a ha =>
      i4 a (Or.inl (by omega)) (Or.inl (by omega))
    have hrow' : has = true → σ1.mem (y.rowB+rowF j) = (rbF j : ℤ) ∧
        ((y.rowB+rowF j : ℕ) : ℤ) ∈ r1 ∧ σ1.mem (y.colB+jobF j) = (cbF j : ℤ) ∧
        ((y.colB+jobF j : ℕ) : ℤ) ∈ r1 ∧ rbF j*R ≤ rowF j ∧ cbF j*C ≤ jobF j ∧
        rowF j < y.q ∧ jobF j < y.c := fun hh => by
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hrowB j hj hh
      obtain ⟨c1, c2⟩ := hrq j hj hh
      refine ⟨?_, i5 b2, ?_, i5 b4, b5, b6, c1, c2⟩
      · rw [i4 _ (Or.inr (by omega)) (Or.inl (by omega))]; exact b1
      · rw [i4 _ (Or.inr (by omega)) (Or.inl (by omega))]; exact b3
    have hr := h2q3cjs_round (lim := lim) (P := P) (d := d) (y := y) (Sq := Sq) (σ := σ1) (r := r1)
      (has := has) (ip := ip) (t := j) (kk := k0+j) (jobTab := jobTab) (jb := jb) (NC := NC)
      (R := R) (C := C) (z := zF j) (row := rowF j) (job := jobF j) (rb := rbF j) (cb := cbF j)
      hsw hR1 htop (by rw [i1 _ (by omega)]; exact h10) (by rw [i1 _ (by omega)]; exact h27)
      (by rw [i1 _ (by omega)]; exact h29) (by rw [i1 _ (by omega)]; exact h31)
      (by rw [i1 _ (by omega)]; exact h32) (by rw [i1 _ (by omega)]; exact h34)
      (by rw [i1 _ (by omega)]; exact h36) hj40 i2 (by omega) (hkS j hj) (hent j hj).1 (hent j hj).2
      ⟨by rw [hst _ (by omega)]; exact m1, i5 m2, by rw [hst _ (by omega)]; exact m3, i5 m4,
        by rw [hst _ (by omega)]; exact m5, i5 m6⟩
      ⟨by omega, by omega⟩ hrow' i3
    refine hr.mono (by omega) ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    have l40 : σ'.loc 40 = (j : ℤ) := by rw [o1 40 (by omega)]; exact hj40
    refine ⟨l40, ?_, ?_, ?_, ?_, i5.trans o5⟩
    · intro x hx
      simp only [Function.update_apply]
      rw [if_neg (by omega), o1 x (by omega), i1 x hx]
    · simp only [Function.update_apply]
      rw [if_neg (by omega)]; exact o2
    · exact o3
    · intro a h1 h2; exact (o4 a h1 h2).trans (i4 a h1 h2)
  · intro σ1 r1 h40 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, fun a h1 h2 => i4 a h1 (by omega), i5⟩
  · intro j σ1 r1 hj h40 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, reads_reg (by decide)⟩
    simp only [Expr.val]
    rw [i1 28 (by omega)]; exact h28
  · simp only [Expr.cost]
    simp [Finset.sum_const]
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
# H2 / Q3, c1' `jobs`, JB: the size caps of the stage (any input)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjsK (x : OracleInst) [NeZero x.p] : ℕ :=
  polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x)

theorem h2q3cjs_pb_mono {s s' k k' : ℕ} (pars : List ℕ) (hs : s ≤ s') (hk : k ≤ k') :
    polyBound s k pars ≤ polyBound s' k' pars := by
  unfold polyBound
  have hQ0 : 0 < (pars.map (· + 1)).prod := List.prod_pos (by simp)
  have hQ : 1 ≤ (pars.map (· + 1)).prod := hQ0
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hs) (Nat.pow_le_pow_right hQ hk)

theorem h2q3cjs_pb_mul (pars : List ℕ) (a b : ℕ) :
    polyBound h2Q3VolK h2Q3VolK pars * polyBound h2Q3VolK h2Q3VolK pars =
      polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars := by
  unfold polyBound; rw [pow_add, pow_add]
  ring

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The caps of the sizes of the stage. -/
theorem h2q3cjs_caps {ps : PlanStage} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}
    (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    I.ng ≤ (h2q3cjF I).length ∧ (h2q3cjF I).length ≤ h2q3cjsK x ∧ h2QReqs x hp ≤ h2q3cjsK x ∧
    (0 < I.ng → I.D.cols ≤ h2q3cjsK x) ∧ (h2q3cjJobs I M).length ≤ h2q3cjsK x*h2q3cjsK x ∧
    h2q3cjsBlkCost I M ≤ h2q3cjsK x+h2q3cjsK x*h2q3cjsK x := by
  set K := h2q3cjsK x with hKdef
  have hKe : K = polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) := rfl
  have hK1 : 1 ≤ K := h2Q_polyBound_pos _ _ _
  have hnums := h2q3cjp_nums I h
  obtain ⟨-, hpos, hvol, hrwpos, hsumrw, -⟩ := hnums
  have hR := h2q3ctk_rows_of I h
  obtain ⟨-, -, -, -, hOwn, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hO⟩ := hOwn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, h14, h15, -, -⟩ := hO
  have hFlen := h2q3ctk_F_length I
  have hN : (h2q3cjF I).length ≤ K := by
    refine (h2q3ctk_width_le I hR).trans (h12.trans ?_)
    exact (h2Q3_polyBound_n_le 64 32 x).trans (h2q3cjs_pb_mono _ (by unfold h2Q3VolK h2Q3ValK; norm_num)
      (by unfold h2Q3VolK h2Q3ValK; norm_num))
  have hil : ∀ s, 1 ≤ (I.il s).length := fun s =>
    (hrwpos s).trans_le (h2q3ctk_rw_le I s (hR.rep s))
  have hng : I.ng ≤ (h2q3cjF I).length := by
    rw [hFlen]
    calc I.ng = ∑ s : Fin I.ng, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun s _ => hil s
  have hq : h2QReqs x hp ≤ K := by
    have := (h2q3cr_poly (foldedScratchOracleTask.pars x)).1
    exact this.trans (h2q3cjs_pb_mono _ (by unfold h2Q3VolK h2Q3ValK; norm_num)
      (by unfold h2Q3VolK h2Q3ValK; norm_num))
  have hc : 0 < I.ng → I.D.cols ≤ K := h2q3ctk_cols_le I hvol hpos
  have hL := h2q3ctk_jobs_le I M hR hc
  have hblk : h2q3cjsBlkCost I M ≤ K+K*K := by
    unfold h2q3cjsBlkCost
    calc _ ≤ ∑ s : Fin I.ng, ((I.rw s).length+I.D.cols) :=
          Finset.sum_le_sum fun s _ => by split_ifs <;> omega
      _ = ∑ s : Fin I.ng, (I.rw s).length + I.ng*I.D.cols := by
          rw [Finset.sum_add_distrib]; simp
      _ ≤ K+K*K := by
          refine add_le_add ?_ ?_
          · exact hsumrw
          · rcases Nat.eq_zero_or_pos I.ng with h0 | h0
            · simp [h0]
            · exact Nat.mul_le_mul (hng.trans hN) (hc h0)
  exact ⟨hng, hN, hq, hc, hL.trans (Nat.mul_le_mul_right _ hN), hblk⟩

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
# H2 / Q3, c1' `rows`, stage A: the facts the order program reads

From `H2MOwnedAt'`: the pointer chain `r → rd → (ra, dsc) → ctx`, the request count
`M(ctx+10)-M(ctx+9) = h2QReqs`, the site count `M(dsc)`, the letter table `qw = M(dsc+7)` with its
digits `< 5`, and the equivalence "equal digits iff equal query words".
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The digit of request `i` at coordinate `t`. -/
def h2q3crDig (mem : ℕ → ℤ) (qw np i t : ℕ) : ℕ := (mem (qw+i*np+t)).toNat

set_option maxHeartbeats 4000000 in
theorem h2q3crA_facts {M : H2MMenu} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} {slot : ∀ g, O.K g ≃ Fin (O.keys g)}
    {valPtr : Fin ng → ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ} {rPtr aPtr : Fin (h2QReqs x hp) → ℕ}
    {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {rd frd grp rOff aOff r fr : ℕ}
    (h : H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr) :
    ∃ ra dsc ctx qw : ℕ,
      mem (r+1) = rd ∧ ((r+1 : ℕ) : ℤ) ∈ live ∧
      mem (rd+1) = ra ∧ ((rd+1 : ℕ) : ℤ) ∈ live ∧
      mem (rd+2) = dsc ∧ ((rd+2 : ℕ) : ℤ) ∈ live ∧
      mem (ra+1) = ctx ∧ ((ra+1 : ℕ) : ℤ) ∈ live ∧
      mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ) ∧ ((ctx+9 : ℕ) : ℤ) ∈ live ∧
      ((ctx+10 : ℕ) : ℤ) ∈ live ∧
      mem dsc = (h2QSites x hp : ℤ) ∧ (dsc : ℤ) ∈ live ∧ mem (dsc+7) = qw ∧
      ((dsc+7 : ℕ) : ℤ) ∈ live ∧
      qw+h2QReqs x hp*h2QSites x hp ≤ rd ∧ rd+4 ≤ r ∧ ra+6 ≤ rd ∧ ctx+14 ≤ ra ∧ dsc+9 ≤ rd ∧
      (∀ i < h2QReqs x hp, ∀ t < h2QSites x hp, ((qw+i*h2QSites x hp+t : ℕ) : ℤ) ∈ live ∧
        mem (qw+i*h2QSites x hp+t) = (h2q3crDig mem qw (h2QSites x hp) i t : ℤ) ∧
        h2q3crDig mem qw (h2QSites x hp) i t < 5) ∧
      (∀ i i' : Fin (h2QReqs x hp), (∀ t < h2QSites x hp,
          h2q3crDig mem qw (h2QSites x hp) i t = h2q3crDig mem qw (h2QSites x hp) i' t) ↔
        D.query i = D.query i') := by
  obtain ⟨hS, hd, hfr, hrf, hNat, -⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hrb, hbf, -⟩ := n5
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, d0, d1, d2, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, -⟩ := n6
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  have cx : ∀ i (hi : i < 14), mem (ctx+i) = (passContext x hp F0 stop)[i]'(by
      simpa [passContext, slabArgVals, foldedScratchOracleTask] using hi) := fun i hi => hCSeg i _
  have cl : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCSpan i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have c9 : mem (ctx+9) = (loBase x F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 9 (by norm_num)
  have c10 : mem (ctx+10) = (hiBase x hp F0 : ℤ) := by
    simpa [passContext, slabArgVals, foldedScratchOracleTask] using cx 10 (by norm_num)
  have hw : mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ) := by
    rw [c9, c10]; simp only [hiBase, slabWidth, h2QReqs]; push_cast; ring
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have lt1 : ∀ k : ℕ, ∀ l : List ℤ, ∀ a : ℕ, ∀ (m : ℕ → ℤ), Seg m a l → ∀ i (hi : i < l.length),
      m (a+i) = l[i] := fun k l a m h i hi => h i hi
  have lr : ((r+1 : ℕ) : ℤ) ∈ live := sl r 6 hd 1 (by norm_num)
  have lrd1 : ((rd+1 : ℕ) : ℤ) ∈ live := sl rd 4 n2 1 (by norm_num)
  have lrd2 : ((rd+2 : ℕ) : ℤ) ∈ live := sl rd 4 n2 2 (by norm_num)
  have lra : ((ra+1 : ℕ) : ℤ) ∈ live := sl ra 6 cSpan 1 (by norm_num)
  have ldsc : (dsc : ℤ) ∈ live := by simpa using sl dsc 9 d1 0 (by norm_num)
  have ldsc7 : ((dsc+7 : ℕ) : ℤ) ∈ live := sl dsc 9 d1 7 (by norm_num)
  have lletter : ∀ a b : Option (Bool × Bool), h2QLetter a = h2QLetter b → a = b := by decide
  have lbound : ∀ a : Option (Bool × Bool), h2QLetter a < 5 := by decide
  have hcell : ∀ i < h2QReqs x hp, ∀ t < h2QSites x hp, ∃ j : D.I, ∃ hi : i < h2QReqs x hp,
      (e j).val = t ∧ mem (qwTab+i*h2QSites x hp+t) = (h2QLetter (D.query ⟨i, hi⟩ j) : ℤ) := by
    intro i hi t ht
    obtain ⟨j, hj⟩ := e.surjective ⟨t, ht⟩
    refine ⟨j, hi, by rw [hj], ?_⟩
    have := hqw ⟨i, hi⟩ j
    rw [hj] at this
    simpa using this
  refine ⟨ra, dsc, ctx, qwTab, ?_, lr, ?_, lrd1, ?_, lrd2, ?_, lra, hw, cl 9 (by norm_num),
    cl 10 (by norm_num), ?_, ldsc, ?_, ldsc7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hS 1 (by simp)
  · simpa using n1 1 (by simp)
  · simpa using n1 2 (by simp)
  · simpa using cSeg 1 (by simp)
  · simpa using d0 0 (by simp)
  · simpa using d0 7 (by simp)
  · omega
  · omega
  · omega
  · omega
  · omega
  · intro i hi t ht
    obtain ⟨j, hi', hj, hm⟩ := hcell i hi t ht
    have hnn : 0 ≤ mem (qwTab+i*h2QSites x hp+t) := by rw [hm]; positivity
    have hd' : (h2q3crDig mem qwTab (h2QSites x hp) i t : ℤ) = mem (qwTab+i*h2QSites x hp+t) := by
      unfold h2q3crDig; exact Int.toNat_of_nonneg hnn
    refine ⟨?_, hd'.symm, ?_⟩
    · have : (i*h2QSites x hp+t) < h2QReqs x hp*h2QSites x hp := by nlinarith
      have := sl qwTab _ e6 (i*h2QSites x hp+t) this
      rwa [← Nat.add_assoc] at this
    · have : (h2q3crDig mem qwTab (h2QSites x hp) i t : ℤ) = (h2QLetter (D.query ⟨i, hi'⟩ j) : ℤ) := by
        rw [hd', hm]
      have := lbound (D.query ⟨i, hi'⟩ j)
      omega
  · intro i i'
    constructor
    swap
    · intro hq t ht
      obtain ⟨j1, hi1, hj1, hm1⟩ := hcell i.val i.2 t ht
      obtain ⟨j2, hi2, hj2, hm2⟩ := hcell i'.val i'.2 t ht
      have e12 : j1 = j2 := e.injective (Fin.ext (hj1.trans hj2.symm))
      unfold h2q3crDig
      rw [hm1, hm2, ← e12]
      simp only [Fin.eta, hq]
    intro hdig
    funext j
    have hjlt : (e j).val < h2QSites x hp := (e j).2
    obtain ⟨j1, hi1, hj1, hm1⟩ := hcell i.val i.2 (e j).val hjlt
    obtain ⟨j2, hi2, hj2, hm2⟩ := hcell i'.val i'.2 (e j).val hjlt
    have e1 : j1 = j := e.injective (Fin.ext hj1)
    have e2 : j2 = j := e.injective (Fin.ext hj2)
    rw [e1] at hm1; rw [e2] at hm2
    have h3 := hdig (e j).val hjlt
    have hn1' : 0 ≤ mem (qwTab+i.val*h2QSites x hp+(e j).val) := by rw [hm1]; positivity
    have hn2' : 0 ≤ mem (qwTab+i'.val*h2QSites x hp+(e j).val) := by rw [hm2]; positivity
    unfold h2q3crDig at h3
    have h4 : mem (qwTab+i.val*h2QSites x hp+(e j).val) =
        mem (qwTab+i'.val*h2QSites x hp+(e j).val) := by
      have := congrArg (fun n : ℕ => (n : ℤ)) h3
      simp only [Int.toNat_of_nonneg hn1', Int.toNat_of_nonneg hn2'] at this
      exact this
    rw [hm1, hm2] at h4
    exact lletter _ _ (by exact_mod_cast h4)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: the loop hypotheses from the owner tables
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The route-list pointer as a function of the request code. -/
def h2q3crPtr {R : ℕ} (rPtr : Fin R → ℕ) (z : ℕ) : ℕ :=
  if h : z < R then rPtr ⟨z, h⟩ else 0

theorem h2q3cr_flat_data {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {grp rOff aOff ro : ℕ}
    (hT : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff ro)
    (L : List (Fin (h2QReqs x hp))) (hN : L.Nodup) (hcL : ∀ z, z ∈ L) (ordT fr : ℕ)
    (hseg : Seg mem ordT (L.map fun z => (z.val : ℤ))) (hord : ordT+L.length ≤ fr)
    (hspan : oracleLightDenseSpan live ordT L.length) (hrf : ro < fr) :
    L.length = h2QReqs x hp ∧ rOff+2*h2QReqs x hp ≤ ro ∧
    (∀ i < h2QReqs x hp, mem (ordT+i) = ((L.map fun z => z.val)[i]?.getD 0 : ℕ) ∧ ordT+i < fr ∧
      ((ordT+i : ℕ) : ℤ) ∈ live) ∧
    (∀ z ∈ L.map (fun z => z.val), mem (rOff+2*z) = h2q3crPtr rPtr z ∧ rOff+2*z+1 < fr ∧
      ((rOff+2*z : ℕ) : ℤ) ∈ live ∧ ((rOff+2*z+1 : ℕ) : ℤ) ∈ live ∧
      mem (rOff+2*z+1) = ((h2q3crS rl z).length : ℕ)) ∧
    (∀ z ∈ L.map (fun z => z.val), ∀ kk < (h2q3crS rl z).length,
      mem (h2q3crPtr rPtr z+kk) = (h2q3crS rl z)[kk]?.getD 0 ∧ h2q3crPtr rPtr z+kk < fr ∧
      ((h2q3crPtr rPtr z+kk : ℕ) : ℤ) ∈ live) := by
  obtain ⟨-, -, -, hr1, hr2, -, -, -, hrt, -, -⟩ := hT
  have hLlen : L.length = h2QReqs x hp := by
    have h1 : L.toFinset = Finset.univ := by ext z; simp [hcL z]
    rw [← List.toFinset_card_of_nodup hN, h1]; simp
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨hLlen, hr1, ?_, ?_, ?_⟩
  · intro i hi
    have hi' : i < L.length := by omega
    refine ⟨?_, by omega, sl _ _ hspan i hi'⟩
    have := hseg i (by simpa using hi')
    rw [this]; simp [List.getElem?_map, hi']
  · intro z hz
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrt w
    have hw2 : w.val < h2QReqs x hp := w.2
    have hS : h2q3crS rl w.val = (rl w).map fun s => s.val := by simp [h2q3crS, w.2]
    have hP : h2q3crPtr rPtr w.val = rPtr w := by simp [h2q3crPtr, w.2]
    have e0 := h1 0 (by simp)
    have e1 := h1 1 (by simp)
    simp at e0 e1
    refine ⟨by rw [hP]; exact_mod_cast e0, by omega, ?_, ?_, ?_⟩
    · have := sl _ _ hr2 (2*w.val) (by have := w.isLt; first | omega | (push_cast; omega) | linarith); simpa using this
    · have := sl _ _ hr2 (2*w.val+1) (by have := w.isLt; first | omega | (push_cast; omega) | linarith); simpa [add_assoc] using this
    · rw [hS]; simp [add_assoc] at e1 ⊢; exact_mod_cast e1
  · intro z hz kk hkk
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hrt w
    have hS : h2q3crS rl w.val = (rl w).map fun s => s.val := by simp [h2q3crS, w.2]
    have hP : h2q3crPtr rPtr w.val = rPtr w := by simp [h2q3crPtr, w.2]
    rw [hS] at hkk ⊢
    rw [hP]
    simp only [List.length_map] at hkk
    refine ⟨?_, by omega, sl _ _ h4 kk hkk⟩
    have := h2 kk (by simpa using hkk)
    simp at this
    simp [List.getElem?_map, hkk]
    exact_mod_cast this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, stage A: `frontierH2Q3CR_order`

`H2MOwned' M ps → H2Q3CRA M ps`, the stage built from `h2q3crOrderBody` (a radix sort of the
requests by their letter vectors, with a variable digit count).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3crOrderNeed (pars : List ℕ) : Need :=
  { word := h2SitesMax pars, cells := 9+2*h2WidthMax pars, depth := 2 }

theorem h2q3crOrderNeed_poly : PolyNeedN h2q3crOrderNeed := by
  refine ⟨10, 5, fun pars => ?_⟩
  obtain ⟨h1, h2⟩ := h2q3cr_poly pars
  have e1 : polyBound 9 5 pars = 2*polyBound 8 5 pars := h2Q_polyBound_succ 8 5 pars
  have e2 : polyBound 10 5 pars = 2*polyBound 9 5 pars := h2Q_polyBound_succ 9 5 pars
  have hp := h2Q_polyBound_pos 8 5 pars
  have hg := h2Q_polyBound_ge 8 5 pars
  refine ⟨?_, ?_, ?_⟩
  · show h2SitesMax pars ≤ polyBound 10 5 pars
    omega
  · show 9+2*h2WidthMax pars ≤ polyBound 10 5 pars
    omega
  · show 2 ≤ polyBound 10 5 pars
    omega

/-- The off-regular clock. -/
def h2q3crOrderG (pars : List ℕ) : ℕ := 600*(h2WidthMax pars+1)*(h2SitesMax pars+1)

theorem h2q3crOrderTime_le (n np : ℕ) : h2q3crOrderTime n np ≤ 600*(n+1)*(np+1) := by
  unfold h2q3crOrderTime h2q3crRadixTime
  nlinarith

/-- The list of requests read off a sorted index list. -/
def h2q3crList (n : ℕ) (π : List ℕ) (h : ∀ k ∈ π, k < n) : List (Fin n) :=
  π.attach.map fun a => ⟨a.1, h a.1 a.2⟩

theorem h2q3crList_map (n : ℕ) (π : List ℕ) (h : ∀ k ∈ π, k < n) :
    (h2q3crList n π h).map (fun z => z.val) = π := by
  unfold h2q3crList
  simp [List.map_map, Function.comp_def]

set_option maxHeartbeats 16000000 in
/-- (stage A, native M) -/
def h2q3crOrderStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2MOwned' M ps) (H2Q3CRA M ps) where
  lib := h2q3crOrderLib
  entry := 0
  K := 600*(Classical.choose h2q3CR_orderEnv)
  N := Classical.choose (Classical.choose_spec h2q3CR_orderEnv)
  g := h2q3crOrderG
  need := h2q3crOrderNeed
  need_poly := h2q3crOrderNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨rd, frd, ng, grp, rOff, aOff, D, hc, F, Tp, G, O, gs, slot, valPtr, rl, bl, rPtr, aPtr,
      hOwn⟩ := hPre
    obtain ⟨ra, dsc, ctx, qw, m1, l1, m2, l2, m3, l3, m4, l4, m5, l5, l6, m7, l7, m8, l8, lqb,
      hrd4, hra6, hctx14, hdsc9, hdig, hiff⟩ := h2q3crA_facts hOwn
    have hrf : r+6 ≤ fr := hOwn.2.2.2.1
    have hfrd : frd ≤ r := hOwn.2.2.1
    have hb0 : P[base+0]? = some (h2q3crOrderBody (base+1)) := by
      rw [hInst 0 (by simp [h2q3crOrderLib])]; simp [h2q3crOrderLib]
    have hb1 : P[base+1]? = some (h2q3crRadixBody (base+2) (base+3)) := by
      rw [hInst 1 (by simp [h2q3crOrderLib])]; simp [h2q3crOrderLib]
    have hb2 : P[base+2]? = some countSortBody := by
      rw [hInst 2 (by simp [h2q3crOrderLib])]; simp [h2q3crOrderLib]
    have hb3 : P[base+3]? = some copyBody := by
      rw [hInst 3 (by simp [h2q3crOrderLib])]; simp [h2q3crOrderLib]
    have hnp : h2SitesMax (foldedScratchOracleTask.pars x) = h2QSites x hp := h2SitesMax_eq x hp
    have hW : h2WidthMax (foldedScratchOracleTask.pars x) = h2QReqs x hp := rfl
    have hNW : (h2QSites x hp : ℤ) ≤ lim.word := by
      have := hNeed.word
      simpa [h2q3crOrderNeed, hnp] using this
    have hNC : fr+(9+2*h2QReqs x hp) ≤ lim.space := by
      have := hNeed.cells
      simpa [h2q3crOrderNeed, hW] using this
    have hNd : d+2 ≤ lim.depth := hNeed.depth
    have key := h2q3crOrder_iends (P := P) (d := d) (b := b) (hR := hb1) hb2 hb3 hNd hNeed.space
      (mem := mem) (live := live) (r := r) (fr := fr) (rd := rd) (ra := ra) (dsc := dsc)
      (ctx := ctx) (qw := qw) (n := h2QReqs x hp) (np := h2QSites x hp)
      (dig := h2q3crDig mem qw (h2QSites x hp)) hNW (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) m1 l1 m2 l2 m3 l3 m4 l4 m5 l5 l6 m7 l7 m8 l8 (by
        intro i hi t ht; exact (hdig i hi t ht))
    obtain ⟨σ', t, live', hex, ht, q0, qL, qM, qF0, qF1, qF2, qL0, qL1, qL2, ⟨π, hπ, hseg, hsort⟩,
      hrange⟩ := key
    have hπlt : ∀ k ∈ π, k < h2QReqs x hp := fun k hk => List.mem_range.mp (hπ.mem_iff.mp hk)
    set L := h2q3crList (h2QReqs x hp) π hπlt with hL
    have hLmap : L.map (fun z => z.val) = π := h2q3crList_map _ π hπlt
    have hlen : π.length = h2QReqs x hp := by rw [hπ.length_eq, List.length_range]
    have hLlen : L.length = h2QReqs x hp := by
      have := congrArg List.length hLmap
      simpa [hlen] using this
    -- the clock
    have hT : t ≤ h2Clock (600*(Classical.choose h2q3CR_orderEnv))
        (Classical.choose (Classical.choose_spec h2q3CR_orderEnv)) h2q3crOrderG
        (foldedScratchOracleTask.pars x) := by
      have h1 := h2q3crOrderTime_le (h2QReqs x hp) (h2QSites x hp)
      have h2 : t ≤ 600*(h2WidthMax (foldedScratchOracleTask.pars x)+1)*
          (h2SitesMax (foldedScratchOracleTask.pars x)+1) := by
        rw [hW, hnp]; omega
      unfold h2Clock
      by_cases hr : h2Regular (Classical.choose (Classical.choose_spec h2q3CR_orderEnv))
          (foldedScratchOracleTask.pars x)
      · simp only [hr, ↓reduceIte]
        have := Classical.choose_spec (Classical.choose_spec h2q3CR_orderEnv)
          (foldedScratchOracleTask.pars x) hr
        have h3 : 600*(h2WidthMax (foldedScratchOracleTask.pars x)+1)*
            (h2SitesMax (foldedScratchOracleTask.pars x)+1) ≤
            600*(Classical.choose h2q3CR_orderEnv)*(h2Env (foldedScratchOracleTask.pars x)+1) := by
          rw [mul_assoc]
          nlinarith
        omega
      · simp only [hr, ↓reduceIte]
        exact h2.trans (Nat.le_add_left _ _)
    refine ⟨_, hb0, σ', t, live', fr, fr+3+2*h2QReqs x hp+6, hT, hex, q0, le_rfl, by omega, ?_, qF0,
      qL0, qM, ?_⟩
    · show _ ≤ fr+(9+2*h2WidthMax (foldedScratchOracleTask.pars x))
      omega
    refine ⟨r, fr, rd, frd, ng, grp, rOff, aOff, fr+3, D, hc, F, Tp, G, O, gs, slot, valPtr, rl, bl,
      rPtr, aPtr, L, ?_, ?_, le_rfl, by omega, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using qF0
      · simpa using qF1
      · simpa using qF2
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 3 := by exact_mod_cast hi
      interval_cases t'
      · simpa using qL0
      · simpa using qL1
      · simpa using qL2
    · exact H2MOwnedAt'.frame hOwn qM qL
    · intro i hi
      have := hseg i (by simpa [hLlen, hlen] using hi)
      simpa [← hLmap, List.map_map, Function.comp_def] using this
    · intro i h0 hi
      have := hrange i h0 (by rw [hLlen] at hi; exact hi)
      simpa using this
    · exact List.Nodup.of_map _ (by rw [hLmap]; exact hπ.nodup_iff.mpr List.nodup_range)
    · intro z
      have hz : z.val ∈ π := hπ.mem_iff.mpr (List.mem_range.mpr z.2)
      rw [← hLmap] at hz
      obtain ⟨z', hz', hzz⟩ := List.mem_map.mp hz
      have : z' = z := Fin.ext hzz
      rwa [this] at hz'
    · intro i j k a c d' hij hjk ha hc' hd'
      have hπi : π[i]? = some a.val := by
        rw [← hLmap]; simp [List.getElem?_map, ha]
      have hπj : π[j]? = some c.val := by
        rw [← hLmap]; simp [List.getElem?_map, hc']
      have hπk : π[k]? = some d'.val := by
        rw [← hLmap]; simp [List.getElem?_map, hd']
      intro hq
      have hdd := (hiff a d').mpr hq
      have := h2q3cr_contig (n := h2QReqs x hp) (np := h2QSites x hp) (nb := 5)
        (dig := h2q3crDig mem qw (h2QSites x hp)) (fun i hi t ht => (hdig i hi t ht).2.2) hπ hsort
        i j k a.val c.val d'.val hij hjk hπi hπj hπk hdd
      exact ((hiff c a).mp this)

/-- (stage A, native M) Order the requests so equal query words are adjacent. -/
theorem frontierH2Q3CR_order_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2MOwned' M ps) (H2Q3CRA M ps)) := ⟨h2q3crOrderStage M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B1: the stage `frontierH2Q3CR_flat`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3crFlatC1 : ℕ := Classical.choose h2Q3CR_sortEnv
def h2q3crFlatN1 : ℕ := Classical.choose (Classical.choose_spec h2Q3CR_sortEnv)
theorem h2q3crFlatC1_spec : ∀ pars, h2Regular h2q3crFlatN1 pars →
    h2WidthMax pars*(Nat.log 2 (parN pars)+1)^2 ≤ h2q3crFlatC1*(h2Env pars+1) :=
  Classical.choose_spec (Classical.choose_spec h2Q3CR_sortEnv)

def h2q3crFlatC2 (M : H2MMenu) : ℕ := Classical.choose (h2Q3CR_incEnv M)

def h2q3crFlatK (M : H2MMenu) : ℕ := 54*h2q3crFlatC1+48*h2q3crFlatC2 M+300
def h2q3crFlatNN (M : H2MMenu) : ℕ := max M.N h2q3crFlatN1
def h2q3crFlatG (pars : List ℕ) : ℕ := 54*h2WidthMax pars+48*polyBound 64 32 pars+300

def h2q3crFlatNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 4+3*polyBound 64 32 pars, depth := 0 }

theorem h2q3crFlatNeed_poly : PolyNeedN h2q3crFlatNeed := by
  refine ⟨67, 32, fun pars => ?_⟩
  have e65 : polyBound 65 32 pars = 2*polyBound 64 32 pars := h2Q_polyBound_succ 64 32 pars
  have e66 : polyBound 66 32 pars = 2*polyBound 65 32 pars := h2Q_polyBound_succ 65 32 pars
  have e67 : polyBound 67 32 pars = 2*polyBound 66 32 pars := h2Q_polyBound_succ 66 32 pars
  have hp := h2Q_polyBound_pos 64 32 pars
  have hg := h2Q_polyBound_ge 64 32 pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 4+3*polyBound 64 32 pars ≤ polyBound 67 32 pars
    omega
  · show 0 ≤ _; omega

/-- The clock of the stage. -/
theorem h2q3crFlat_clock (M : H2MMenu) {pars : List ℕ} {R Nn : ℕ} (hR : R = h2WidthMax pars)
    (hcap : Nn ≤ polyBound 64 32 pars)
    (hreg : h2Regular (h2q3crFlatNN M) pars → Nn ≤ h2q3crFlatC2 M*(h2Env pars+1)) :
    h2q3crFlatTime R Nn ≤ h2Clock (h2q3crFlatK M) (h2q3crFlatNN M) h2q3crFlatG pars := by
  unfold h2Clock h2q3crFlatTime
  by_cases hr : h2Regular (h2q3crFlatNN M) pars
  · simp only [hr, ↓reduceIte]
    have h1 := h2q3crFlatC1_spec pars (h2Regular_mono (le_max_right _ _) hr)
    have h2 := hreg hr
    have h3 : R ≤ h2q3crFlatC1*(h2Env pars+1) := by
      subst hR
      have : h2WidthMax pars ≤ h2WidthMax pars*(Nat.log 2 (parN pars)+1)^2 :=
        Nat.le_mul_of_pos_right _ (by positivity)
      omega
    unfold h2q3crFlatK
    nlinarith
  · simp only [hr, ↓reduceIte]
    unfold h2q3crFlatG
    subst hR
    omega

theorem h2q3cr_route_card {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} (hinj : Function.Injective gs)
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} (hnd : ∀ z, (rl z).Nodup)
    (hr : ∀ z g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g) :
    ∑ z, (O.route z).card = ∑ z, (rl z).length := by
  refine Finset.sum_congr rfl fun z _ => ?_
  have : O.route z = (rl z).toFinset.image gs := by
    ext g; simp [hr z g]
  rw [this, Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup (hnd z)]

set_option maxHeartbeats 16000000 in
def h2q3crFlatStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2Q3CRA M ps) (H2Q3CRB M ps) where
  lib := fun _ => [h2q3crFlatProg]
  entry := 0
  K := h2q3crFlatK M
  N := h2q3crFlatNN M
  g := h2q3crFlatG
  need := h2q3crFlatNeed
  need_poly := h2q3crFlatNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, ordT, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, L, hSegA, hSpanA, hfro, hrf, hOwn, hSegO, hOrd, hOSpan, hNd, hCo, hCt⟩ := hPre
    obtain ⟨ra, dsc, ctx, qw, m1, l1, m2, l2, m3, l3, m4, l4, m5, l5, l6, m7, l7, m8, l8, lqb,
      hrd4, hra6, hctx14, hdsc9, hdig, hiff⟩ := h2q3crA_facts hOwn
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    have hb0 : P[base+0]? = some h2q3crFlatProg := by
      rw [hInst 0 (by simp)]; simp
    have hdata := h2q3cr_flat_data hTabs L hNd hCo ordT fr hSegO hOrd hOSpan (by omega)
    obtain ⟨hLlen, hroff, hZ, hRt, hSv⟩ := hdata
    have hW : h2WidthMax (foldedScratchOracleTask.pars x) = h2QReqs x hp := rfl
    have hcap := hTabs.2.2.2.2.2.2.2.2.2.2.2.1
    have hAF : h2q3crAF (h2q3crS rl) (L.map fun z => z.val) =
        (h2q3crFlat rl L).map fun p => (p.1.val, p.2.val) := h2q3crAF_map rl L
    have hflen : (h2q3crFlat rl L).length = ∑ z, (rl z).length := h2q3cr_flat_length rl L hNd hCo
    have hAFlen : (h2q3crAF (h2q3crS rl) (L.map fun z => z.val)).length =
        (h2q3crFlat rl L).length := by rw [hAF]; simp
    have hNc : (h2q3crFlat rl L).length ≤ polyBound 64 32 (foldedScratchOracleTask.pars x) := by
      rw [hflen]; exact hcap.trans (h2Q3_polyBound_n_le 64 32 x)
    have hcells : fr+(4+3*polyBound 64 32 (foldedScratchOracleTask.pars x)) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hSegR := hSegA
    have e1 : mem (r+1) = ro := by have := hSegA 1 (by simp); simpa using this
    have e2 : mem (r+2) = ordT := by have := hSegA 2 (by simp); simpa using this
    have e7 : mem (ro+4) = rOff := by have := hSo 4 (by simp); simpa using this
    have lr1 : ((r+1 : ℕ) : ℤ) ∈ live := by
      have := hSpanA 1 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr2 : ((r+2 : ℕ) : ℤ) ∈ live := by
      have := hSpanA 2 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr4 : ((ro+4 : ℕ) : ℤ) ∈ live := by
      have := hdo 4 (by norm_num) (by norm_num); push_cast; simpa using this
    have key := h2q3crFlat_iends (P := P) (d := d) (b := b) (r := r) (fr := fr) (ro := ro)
      (rd := rd) (ra := ra) (ctx := ctx) (ordT := ordT) (rOff := rOff) (n := h2QReqs x hp)
      (Z := L.map fun z => z.val) (S := h2q3crS rl) (ptr := h2q3crPtr rPtr) (mem := mem)
      (live := live) hsw (by simp [hLlen]) hZ hRt hSv
      (by rw [hAFlen]; omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      e1 lr1 e2 lr2 m1 l1 m2 l2 m4 l4 m5 l5 l6 e7 lr4
    obtain ⟨σ', t, live', hex, ht, q0, qL, qM, q1, q2, q3, q4, l0, l1', l2', l3', qSeg, qR⟩ := key
    set Nn := (h2q3crFlat rl L).length with hNn
    have hT : t ≤ h2Clock (h2q3crFlatK M) (h2q3crFlatNN M) h2q3crFlatG
        (foldedScratchOracleTask.pars x) := by
      refine ht.trans ?_
      rw [hAFlen]
      refine h2q3crFlat_clock M (by rw [hW]) hNc (fun hreg => ?_)
      obtain ⟨hinj, -, -, -, -, -, -, -, hrt, -, -, -⟩ := id hTabs
      have hnd : ∀ z, (rl z).Nodup := fun z => (hrt z).2.2.2.2.1
      have hrr : ∀ z g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g := fun z g => (hrt z).2.2.2.2.2 g
      have hcard := h2q3cr_route_card hinj hnd hrr
      have := Classical.choose_spec (h2Q3CR_incEnv M) x hp D O
        (h2Regular_mono (le_max_left _ _) hreg) hInv
      rw [hflen, ← hcard]
      exact this
    refine ⟨_, hb0, σ', t, live', fr, fr+4+3*Nn, hT, hex, q0, le_rfl, by omega, ?_, ?_, l0, qM, ?_⟩
    · show _ ≤ fr+(4+3*polyBound 64 32 (foldedScratchOracleTask.pars x))
      omega
    · rw [q1, hAFlen]
    obtain ⟨hinj, -, -, -, -, -, -, -, hrt, -, hrouted, -⟩ := id hTabs
    refine ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, Nn, fr+4, D, hc, F, Tp, G, O, gs, slot, valPtr,
      rl, bl, rPtr, aPtr, L, ?_, ?_, ?_, ?_, ?_, hNd, hCo, hCt, hrouted, ?_, hNn, ?_, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa [hAFlen] using q1
      · simpa using q2
      · simpa [hAFlen] using q3
      · simpa using q4
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 4 := by exact_mod_cast hi
      interval_cases t'
      · simpa using l0
      · simpa using l1'
      · simpa using l2'
      · simpa using l3'
    · omega
    · omega
    · exact H2MOwnedAt'.frame hOwn (fun z hz => qM z (by omega)) qL
    · exact fun z => (hrt z).2.2.2.2.1
    · have := qSeg
      rw [hAF, h2q3crTabN_map] at this
      exact this
    · omega
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 3*Nn := by omega
      have := qR t' (by rw [hAFlen]; exact this)
      simpa using this
/-- (B1, native M) -/
theorem frontierH2Q3CR_flat_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRA M ps) (H2Q3CRB M ps)) := ⟨h2q3crFlatStage M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the cells and the clock of the stage
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjsNeedPoly_proof : H2cjsNeedPoly := by
  refine ⟨(h2Q3VolK+h2Q3VolK)+6, h2Q3VolK+h2Q3VolK, fun pars => ?_⟩
  have e : polyBound ((h2Q3VolK+h2Q3VolK)+6) (h2Q3VolK+h2Q3VolK) pars =
      64*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars := by
    unfold polyBound
    rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 20*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars+20 ≤
      polyBound ((h2Q3VolK+h2Q3VolK)+6) (h2Q3VolK+h2Q3VolK) pars
    omega
  · show 0 ≤ _; omega

theorem h2q3cjs_ceil_mul (n R : ℕ) (hR : 0 < R) : n ≤ (n+R-1)/R*R := by
  have h1 := Nat.div_add_mod (n+R-1) R
  have h2 := Nat.mod_lt (n+R-1) hR
  generalize (n+R-1)/R = q at *
  generalize (n+R-1)%R = m at *
  rw [Nat.mul_comm] at h1
  omega

theorem h2q3cjsBounds_proof (M : H2MMenu) (ps : PlanStage) : H2cjsBounds M ps := by
  obtain ⟨K1, hK1⟩ := h2q3cj_jobCount_done M
  obtain ⟨K2, hK2⟩ := h2q3cj_blkEnv_done M
  obtain ⟨C3, hC3⟩ := h2Q3CR_incEnv M
  obtain ⟨C4, N4, hC4⟩ := h2Width_main
  refine ⟨2000*(2*C3+K1+C4+K2+1), max M.N N4,
    fun pars => 14000*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) pars, fun lim x _ hp hn source plan b hb mem live I rr frr h => ?_⟩
  have hcaps := h2q3cjs_caps I M h
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hcaps
  set K0 := h2q3cjsK x with hK0
  have hK01 : 1 ≤ K0 := h2Q_polyBound_pos _ _ _
  have hKK : K0*K0 = polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) (foldedScratchOracleTask.pars x) := h2q3cjs_pb_mul _ 0 0
  have hKle : K0 ≤ K0*K0 := Nat.le_mul_of_pos_right _ hK01
  have hc' : (if I.ng = 0 then 0 else I.D.cols) ≤ K0 := by
    split_ifs with h0
    · omega
    · exact c4 (by omega)
  constructor
  · show _ ≤ 20*polyBound (h2Q3VolK+h2Q3VolK) (h2Q3VolK+h2Q3VolK) (foldedScratchOracleTask.pars x)+20
    rw [← hKK]; nlinarith
  · unfold h2Clock
    by_cases hr : h2Regular (max M.N N4) (foldedScratchOracleTask.pars x)
    · simp only [hr, ↓reduceIte, Nat.add_zero]
      have hreg1 : h2Regular M.N (foldedScratchOracleTask.pars x) :=
        h2Regular_mono (le_max_left _ _) hr
      have hreg2 : h2Regular N4 (foldedScratchOracleTask.pars x) :=
        h2Regular_mono (le_max_right _ _) hr
      obtain ⟨hinj, -, -, -, -, hrwle⟩ := h2q3cjp_nums I h
      have hR := h2q3ctk_rows_of I h
      obtain ⟨-, -, -, -, hOwn, -⟩ := h
      obtain ⟨-, -, -, -, -, -, hInv, hT⟩ := hOwn
      obtain ⟨-, -, -, -, -, -, -, -, hrt, -, -, -, -, -, -, -, -⟩ := hT
      have hnd : ∀ z, (I.rl z).Nodup := fun z => (hrt z).2.2.2.2.1
      have hrr : ∀ z g, g ∈ I.O.route z ↔ ∃ s ∈ I.rl z, I.gs s = g := fun z g => (hrt z).2.2.2.2.2 g
      have hcard := h2q3cr_route_card hinj hnd hrr
      have hinc := hC3 x hp I.D I.O hreg1 hInv
      have hN : (h2q3cjF I).length ≤ C3*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        refine (h2q3ctk_width_le I hR).trans ?_
        rw [← hcard]; exact hinc
      have hJ := hK1 x hp I hreg1 hInv hinj hrwle
      have hB := hK2 x hp I hreg1 hInv hinj hrwle
      have hQ : h2QReqs x hp ≤ C4*(h2Env (foldedScratchOracleTask.pars x)+1) :=
        hC4 _ hreg2
      have hblk : h2q3cjsBlkCost I M ≤ K2*(h2Env (foldedScratchOracleTask.pars x)+1) := by
        refine le_trans ?_ hB
        unfold h2q3cjsBlkCost
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum fun s _ => ?_
        have h1 := h2q3cjs_ceil_mul (I.rw s).length (h2q3cjR I M s) (h2q3ctb_R_pos I M s)
        have h2 := h2q3cjs_ceil_mul I.D.cols (h2q3cjC I M s) (h2q3ctb_C_pos I M s)
        unfold h2q3cjNR h2q3cjNC
        omega
      have he : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
      have hD := Nat.zero_le (∑ s, h2q3cjDepth I M s)
      generalize h2Env (foldedScratchOracleTask.pars x)+1 = e at *
      have hsum : I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+h2q3cjsBlkCost I M+1 ≤
          (2*C3+K1+C4+K2+1)*e := by
        nlinarith [c1, hJ, hN, hQ, hblk, hD, he]
      calc _ ≤ 2000*((2*C3+K1+C4+K2+1)*e) := Nat.mul_le_mul_left _ hsum
        _ = _ := by ring
    · simp only [hr, ↓reduceIte]
      refine le_trans ?_ (Nat.le_add_left _ _)
      rw [← hKK]; nlinarith

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the static facts from JA's state
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjs_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) {i : ℕ}
    (hi : i < l.length) {w : ℤ} (hw : l[i] = w) : mem (a+i) = w := by
  rw [← hw]; exact h i hi

theorem h2q3cjs_span_get {live : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan live a n) {i : ℕ}
    (hi : i < n) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) (by exact_mod_cast hi); push_cast; exact this

theorem h2q3cjs_seg_some {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) {i : ℕ} {w : ℤ}
    (hw : l[i]? = some w) : mem (a+i) = w := by
  have hi : i < l.length := by
    by_contra hh; rw [List.getElem?_eq_none (by omega)] at hw; simp at hw
  rw [List.getElem?_eq_getElem hi] at hw
  rw [← Option.some.inj hw]; exact h i hi

theorem h2q3cjs_flat_get {α : Type} (f g : α → ℤ) (l : List α) {t : ℕ} {p : α} (h : l[t]? = some p) :
    (l.flatMap fun p => [f p, g p])[2*t]? = some (f p) ∧
    (l.flatMap fun p => [f p, g p])[2*t+1]? = some (g p) := by
  induction l generalizing t with
  | nil => simp at h
  | cons q l ih =>
    cases t with
    | zero => simp at h; subst h; simp
    | succ t =>
      have := ih (t := t) (by simpa using h)
      simp only [List.flatMap_cons, List.cons_append, List.nil_append]
      rw [show 2*(t+1) = 2*t+2 by ring]
      simpa using this

theorem h2q3cjsFacts_proof : H2cjsFacts := by
  intro M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp gt hJA
  obtain ⟨hSegR, hSpanR, hfrr, hr5, hAt, hjp, hjpS, hgt, hgtS, hjobs⟩ := hJA
  obtain ⟨hSegRR, hSpanRR, hfro, hrr3, hOwn, hRows⟩ := hAt
  have hOwn' := hOwn
  obtain ⟨hSo, hdo, hfrd, hro6, hNat, -, -, -⟩ := hOwn'
  obtain ⟨ra, dsc, ctx, qw, m1, l1, m2, l2, m3, l3, m4, l4, m5, l5, l6, -, -, -, -, hrd4, hra6,
    hctx14, hdsc9, -, -⟩ := h2q3crA_facts hOwn
  obtain ⟨ra', fra, dsc', geo, e, hSegD, hSpanD, hfra, hrd4', hDict, hDN, -⟩ := hNat
  obtain ⟨ctx', hSegA, hSpanA, hctx14', hCtx, hbank, hbankS, hbankL, hjobA, -, -, -⟩ := hDict
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hSegDsc, hSpanDsc, hdsc9', -, -, -,
    -, hreqv, -, -, -, -, -, -, -, -, hjobS, hjobL, -, -, -, -, -⟩ := hDN
  have hra : ra' = ra := by
    have h1 := h2q3cjs_seg_get hSegD (i := 1) (by simp) (w := (ra' : ℤ)) rfl
    have : (ra' : ℤ) = ra := h1.symm.trans m2
    exact_mod_cast this
  have hdsc : dsc' = dsc := by
    have h1 := h2q3cjs_seg_get hSegD (i := 2) (by simp) (w := (dsc' : ℤ)) rfl
    have : (dsc' : ℤ) = dsc := h1.symm.trans m3
    exact_mod_cast this
  subst hra hdsc
  have hctx : ctx' = ctx := by
    have h1 := h2q3cjs_seg_get hSegA (i := 1) (by simp) (w := (ctx' : ℤ)) rfl
    have : (ctx' : ℤ) = ctx := h1.symm.trans m4
    exact_mod_cast this
  subst hctx
  have hcols : mem (ra'+4) = (I.D.cols : ℤ) := h2q3cjs_seg_get hSegA (i := 4) (by simp) rfl
  have hjob6 : mem (dsc'+6) = (jobTab : ℤ) := h2q3cjs_seg_get hSegDsc (i := 6) (by simp) rfl
  have hr1 : mem (r+1) = (rr : ℤ) := h2q3cjs_seg_get hSegR (i := 1) (by simp) rfl
  have hr2 : mem (r+2) = ((h2q3cjJobs I M).length : ℤ) := h2q3cjs_seg_get hSegR (i := 2) (by simp) rfl
  have hr3 : mem (r+3) = (jp : ℤ) := h2q3cjs_seg_get hSegR (i := 3) (by simp) rfl
  have hr4 : mem (r+4) = (gt : ℤ) := h2q3cjs_seg_get hSegR (i := 4) (by simp) rfl
  have hrr1 : mem (rr+1) = (I.ro : ℤ) := h2q3cjs_seg_get hSegRR (i := 1) (by simp) rfl
  have hrr2 : mem (rr+2) = (I.rowT : ℤ) := h2q3cjs_seg_get hSegRR (i := 2) (by simp) rfl
  have hro2 : mem (I.ro+2) = (I.ng : ℤ) := h2q3cjs_seg_get hSo (i := 2) (by simp) rfl
  obtain ⟨hRt1, hRt2, hRs⟩ := hRows
  refine ⟨I.ro, I.rowT, I.rd, ra', ctx', dsc', jobTab, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hr1, h2q3cjs_span_get hSpanR (i := 1) (by norm_num)⟩
  · exact ⟨hr2, h2q3cjs_span_get hSpanR (i := 2) (by norm_num)⟩
  · exact ⟨hr3, h2q3cjs_span_get hSpanR (i := 3) (by norm_num)⟩
  · exact ⟨hr4, h2q3cjs_span_get hSpanR (i := 4) (by norm_num)⟩
  · exact ⟨hrr1, h2q3cjs_span_get hSpanRR (i := 1) (by norm_num)⟩
  · exact ⟨hrr2, h2q3cjs_span_get hSpanRR (i := 2) (by norm_num)⟩
  · exact ⟨hro2, h2q3cjs_span_get hdo (i := 2) (by norm_num)⟩
  · exact ⟨m1, l1⟩
  · exact ⟨m2, l2⟩
  · exact ⟨m3, l3⟩
  · exact ⟨hcols, h2q3cjs_span_get hSpanA (i := 4) (by norm_num)⟩
  · exact ⟨m4, l4⟩
  · exact ⟨m5, l5, l6⟩
  · exact ⟨hjob6, h2q3cjs_span_get hSpanDsc (i := 6) (by norm_num)⟩
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    omega
  · have hrwq : ∀ s, (I.rw s).length ≤ h2QReqs x hp := fun s => by
      have hnd := ((hRs s).2.2.2.2.2.2.2.1).of_map _
      have := hnd.length_le_card
      simpa using this
    have hrowA : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length := fun s p hp' => by
      obtain ⟨h, -⟩ := (hRs s).2.2.2.2.2.2.2.2.2.2.2 p hp'
      exact h
    refine ⟨rfl, rfl, fun h => by simp [h2q3cjsLayOf, Nat.pos_iff_ne_zero.mp h],
      fun h => by simp [h2q3cjsLayOf, h], rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hrowA, fun z => (hjobA z).2, hrwq⟩
    · show I.rowT+4*I.ng ≤ fr
      omega
    · intro i hi; exact h2q3cjs_span_get hRt2 hi
    · intro s
      obtain ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, -⟩ := hRs s
      refine ⟨I.wPtr s, I.iPtr s, h2q3cjs_seg_get hs1 (i := 0) (by simp) rfl,
        h2q3cjs_seg_get hs1 (i := 1) (by simp) rfl, h2q3cjs_seg_get hs1 (i := 2) (by simp) rfl,
        h2q3cjs_seg_get hs1 (i := 3) (by simp) rfl, by show _ ≤ fr; omega,
        fun i hi => h2q3cjs_span_get hs7 hi, fun t p hp' => ?_⟩
      have := h2q3cjs_flat_get (fun p => (p.1.val : ℤ)) (fun p => (p.2 : ℤ)) (I.il s) hp'
      exact ⟨h2q3cjs_seg_some hs5 this.1, h2q3cjs_seg_some hs5 this.2⟩
    · show jobTab+h2QReqs x hp ≤ fr
      omega
    · intro z hz; exact h2q3cjs_span_get hjobL hz
    · intro z; exact ((hreqv z).2.2)
    · show jp+3*(h2q3cjJobs I M).length ≤ fr
      omega
    · intro i hi; exact h2q3cjs_span_get hjpS hi
    · intro j q hq
      have hj : j < (h2q3cjJobs I M).length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hq; simp at hq
      have hq' : (h2q3cjJobs I M)[j] = q := by
        rw [List.getElem?_eq_getElem hj] at hq; exact Option.some.inj hq
      have := (hjobs j hj).1
      simp only [hq'] at this
      exact h2q3cjs_seg_get this (i := 0) (by simp) rfl
    · show gt+4*(h2q3cjJobs I M).length ≤ fr
      omega
    · intro i hi; exact h2q3cjs_span_get hgtS hi
    · intro j q hq
      have hj : j < (h2q3cjJobs I M).length := by
        by_contra hh; rw [List.getElem?_eq_none (by omega)] at hq; simp at hq
      have hq' : (h2q3cjJobs I M)[j] = q := by
        rw [List.getElem?_eq_getElem hj] at hq; exact Option.some.inj hq
      have := (hjobs j hj).2
      simp only [hq'] at this
      exact ⟨h2q3cjs_seg_get this (i := 2) (by simp) rfl, h2q3cjs_seg_get this (i := 3) (by simp) rfl⟩
  · intro s p hp'
    obtain ⟨h, -⟩ := (hRs s).2.2.2.2.2.2.2.2.2.2.2 p hp'
    exact h
  · intro z; exact (hjobA z).2
  · intro s
    have hnd := ((hRs s).2.2.2.2.2.2.2.1).of_map _
    have := hnd.length_le_card
    simpa using this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: frame lemma of `I.At`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjs_rows_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {ng : ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {rw : Fin ng → List (Fin (h2QReqs x hp))}
    {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)} {wPtr iPtr : Fin ng → ℕ}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {rowT fr : ℕ}
    (h : H2Q3CRowsAt' D rl rw il wPtr iPtr mem live rowT fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3CRowsAt' D rl rw il wPtr iPtr mem' live' rowT fr := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2q3_dense_mono hLive h2, fun s => ?_⟩
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, rest⟩ := h3 s
  refine ⟨s1.congr fun i hi => hSame _ (by simp at hi; omega),
    s2.congr fun i hi => hSame _ (by simp at hi; omega), s3, h2q3_dense_mono hLive s4,
    s5.congr fun i hi => hSame _ (by simp at hi; omega), s6, h2q3_dense_mono hLive s7, rest⟩

theorem h2q3cjsAtFrame_proof : H2cjsAtFrame := by
  intro M ps lim x _ hp hn source plan b hb mem mem' live live' I rr frr h hSame hLive
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive a2, a3, a4,
    ?_, ?_⟩
  · exact H2MOwnedAt'.frame a5 (fun z hz => hSame z (by omega)) hLive
  · exact h2q3cjs_rows_frame a6 (fun z hz => hSame z (by omega)) hLive

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the call oracle and the readable cells
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The arena quantities of `[rows, inner, cols, rank, dep, sel]` (placed at `0`). -/
def h2q3cjlArenaF (vals : List ℕ) : ℕ :=
  let a : SelectorTileArena := ⟨0, vals.getD 0 0, vals.getD 1 0, vals.getD 2 0, vals.getD 3 0, vals.getD 4 0⟩
  if vals.getD 5 0 = 0 then a.endAddress+1 else a.outputWork+selectorTraceOffset (a.rows*a.cols) a.rank a.depth

/-- The oracle of the stage's calls: the arena procedure `pA`, the output index `pO`. -/
def h2q3cjlO (pA pO : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = pA then h2q3cjlArenaF vals
  else if p = pO then h2q3cjOIdx (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 4 0)
  else 0

/-- Their times. -/
def h2q3cjlTc (CA CO pA pO : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = pA then CA*(vals.getD 4 0+1)
  else CO*(vals.getD 2 0+1)*(Nat.log 2 (vals.getD 3 0+1)+Nat.log 2 (vals.getD 4 0+1)+2)

/-- A readable cell: in range, live, with a value. -/
def Rd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (a : ℕ) (v : ℕ) : Prop :=
  a < lim.space ∧ ((a : ℕ) : ℤ) ∈ r ∧ μ a = (v : ℤ)

theorem Rd.mono {lim : Limits} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {a v : ℕ} (h : Rd lim μ r a v)
    (hμ : μ' a = μ a) (hr : r ⊆ r') : Rd lim μ' r' a v :=
  ⟨h.1, hr h.2.1, by rw [hμ]; exact h.2.2⟩

/-- The arena procedure's contract as used by the stage: for any memory and live set. -/
def H2cjlArena (lim : Limits) (P : Program) (d pA CA depthA : ℕ) : Prop :=
  ∀ (μ : ℕ → ℤ) (r : Set ℤ) (rows inner cols rank dep sel : ℕ), d+depthA+1 ≤ lim.depth → (100:ℤ) ≤ lim.word →
    ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
      rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] μ r (CA*(dep+1))
      fun ret μ' r' =>
        ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
          else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
            selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ r' = r

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): block A1 (the job's shape numbers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

structure H2cjlA1Env (lim : Limits) (B : ℕ) (s : SlSt) (L t j gt ct fr e dd c qp rp rows inner cols rank
    scale : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  h2 : s.ρ 2 = fr
  h4 : s.ρ 4 = ct
  h7 : s.ρ 7 = L
  h9 : s.ρ 9 = gt
  h30 : s.ρ 30 = t
  hj : j+t+1 = L
  rg1 : Rd lim s.μ s.r (gt+4*j) e
  rg2 : Rd lim s.μ s.r (gt+4*j+1) dd
  rc1 : Rd lim s.μ s.r (ct+3*j) c
  rc2 : Rd lim s.μ s.r (ct+3*j+1) qp
  rc3 : Rd lim s.μ s.r (ct+3*j+2) rp
  rm1 : Rd lim s.μ s.r (fr+5*e) rows
  rm2 : Rd lim s.μ s.r (fr+5*e+1) inner
  rm3 : Rd lim s.μ s.r (fr+5*e+2) cols
  rm4 : Rd lim s.μ s.r (fr+5*e+3) rank
  rm5 : Rd lim s.μ s.r (fr+5*e+4) scale
  hbd : gt+4*j+1 ≤ B ∧ ct+3*j+2 ≤ B ∧ fr+5*e+4 ≤ B ∧ 5*e ≤ B ∧ L ≤ B ∧ 6 ≤ B

theorem h2q3cjlA1_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) {s : SlSt}
    {L t j gt ct fr e dd c qp rp rows inner cols rank scale : ℕ}
    (E : H2cjlA1Env lim B s L t j gt ct fr e dd c qp rp rows inner cols rank scale) :
    slOk O Tc lim P d B h2q3cjlA1 s := by
  obtain ⟨hB, h2, h4, h7, h9, h30, hj, rg1, rg2, rc1, rc2, rc3, rm1, rm2, rm3, rm4, rm5, hbd⟩ := E
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hbd
  have hj1 : L-1-t = j := by omega
  have hj2 : L-(1+t) = j := by omega
  have l1 := rg1.2.1; have l2 := rg2.2.1; have l3 := rc1.2.1; have l4 := rc2.2.1
  have l5 := rc3.2.1; have l6 := rm1.2.1; have l7 := rm2.2.1; have l8 := rm3.2.1
  have l9 := rm4.2.1; have l10 := rm5.2.1
  push_cast at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10
  simp [h2q3cjlA1, slOk, hj1, hj2, Sl.ok, Sl.step, slRok, slEv, h2, h4, h7, h9, h30, Function.update_apply,
    rg1.1, rg1.2.1, rg1.2.2, rg2.1, rg2.2.1, rg2.2.2, rc1.1, rc1.2.1, rc1.2.2, rc2.1, rc2.2.1,
    rc2.2.2, rc3.1, rc3.2.1, rc3.2.2, rm1.1, rm1.2.1, rm1.2.2, rm2.1, rm2.2.1, rm2.2.2, rm3.1,
    rm3.2.1, rm3.2.2, rm4.1, rm4.2.1, rm4.2.2, rm5.1, rm5.2.1, rm5.2.2]
  repeat' constructor
  all_goals omega

theorem h2q3cjlA1_post {lim : Limits} (O : ℕ → List ℕ → ℕ) {s : SlSt}
    {B L t j gt ct fr e dd c qp rp rows inner cols rank scale : ℕ}
    (E : H2cjlA1Env lim B s L t j gt ct fr e dd c qp rp rows inner cols rank scale) :
    let s1 := slRun O h2q3cjlA1 s
    s1.μ = s.μ ∧ s1.r = s.r ∧ (∀ x, (x < 31 ∨ 43 < x) → s1.ρ x = s.ρ x) ∧ s1.ρ 31 = j ∧
      s1.ρ 32 = e ∧ s1.ρ 33 = dd ∧ s1.ρ 34 = c ∧ s1.ρ 35 = qp ∧ s1.ρ 36 = rp ∧
      s1.ρ 37 = fr+5*e ∧ s1.ρ 38 = rows ∧ s1.ρ 39 = inner ∧ s1.ρ 40 = cols ∧ s1.ρ 41 = rank ∧
      s1.ρ 42 = scale ∧ s1.ρ 43 = 1 := by
  obtain ⟨hB, h2, h4, h7, h9, h30, hj, rg1, rg2, rc1, rc2, rc3, rm1, rm2, rm3, rm4, rm5, hbd⟩ := E
  have hj1 : L-1-t = j := by omega
  have hj2 : L-(1+t) = j := by omega
  simp [h2q3cjlA1, slRun, Sl.step, slEv, hj1, hj2, h2, h4, h7, h9, h30, Function.update_apply,
    rg1.2.2, rg2.2.2, rc1.2.2, rc2.2.2, rc3.2.2, rm1.2.2, rm2.2.2, rm3.2.2, rm4.2.2, rm5.2.2]
  intro x h1
  have : x ≠ 43 ∧ x ≠ 42 ∧ x ≠ 41 ∧ x ≠ 40 ∧ x ≠ 39 ∧ x ≠ 38 ∧ x ≠ 37 ∧ x ≠ 36 ∧ x ≠ 35 ∧ x ≠ 34 ∧ x ≠ 33 ∧ x ≠ 32 ∧ x ≠ 31 := by omega
  simp [this]

theorem h2q3cjlA1_cost (O Tc : ℕ → List ℕ → ℕ) (s : SlSt) : slCost O Tc h2q3cjlA1 s ≤ 200 := by
  simp [h2q3cjlA1, slCost, Sl.cost, Expr.cost]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the front of a round (A1, Pow, Log, Bits)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlFront_iends {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) {s : SlSt}
    {L t j gt ct fr e dd c qp rp rows inner cols rank scale w : ℕ}
    (E : H2cjlA1Env lim B s L t j gt ct fr e dd c qp rp rows inner cols rank scale)
    (h17 : s.ρ 17 = w) (hsc : 1 ≤ scale) (hdd : dd ≤ B) (hpow : ∀ i ≤ dd, scale^i ≤ B)
    (hlw : ((2*scale^dd+2 : ℕ) : ℤ) ≤ lim.word) (hw1 : w+1 ≤ B)
    (hl3 : Nat.log 2 (scale^dd)+3 ≤ B) (R : Stmt) (T2 : ℕ) (Q : State → Set ℤ → Prop)
    (hR : ∀ s4 : SlSt, s4.μ = s.μ → s4.r = s.r ∧
        (∀ x, (x < 31 ∨ 47 < x) → s4.ρ x = s.ρ x) ∧ s4.ρ 31 = j ∧ s4.ρ 32 = e ∧ s4.ρ 33 = dd ∧
        s4.ρ 34 = c ∧ s4.ρ 35 = qp ∧ s4.ρ 36 = rp ∧ s4.ρ 38 = rows ∧ s4.ρ 39 = inner ∧
        s4.ρ 40 = cols ∧ s4.ρ 41 = rank ∧ s4.ρ 42 = scale ∧ s4.ρ 43 = scale^dd ∧
        s4.ρ 47 = w-2-Nat.log 2 (scale^dd) → IEnds lim P d R s4.σ s4.r T2 Q) :
    IEnds lim P d (slStmt h2q3cjlA1 ;; h2q3cjlPow ;; h2q3cjlLog 45 46 43 ;; h2q3cjlBits ;; R) s.σ s.r
      (20*dd+20*Nat.log 2 (scale^dd)+400+T2) Q := by
  have hB := E.hB
  have hpost := h2q3cjlA1_post O E
  obtain ⟨m1, r1, f1, p31, p32, p33, p34, p35, p36, p37, p38, p39, p40, p41, p42, p43⟩ := hpost
  set s1 := slRun O h2q3cjlA1 s with hs1
  have hok := h2q3cjlA1_ok (P := P) (d := d) O Tc E
  have i1 := slIEnds (P := P) (d := d) O Tc hB h2q3cjlA1 s hok
  have c1 := h2q3cjlA1_cost O Tc s
  refine IEnds.seq 200 (i1.mono c1 (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  have i2 := h2q3cjlPow_iends (lim := lim) (P := P) (d := d) s1 hB p33 p42 p43 hdd hpow
  refine IEnds.seq (20*dd+10) i2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s2 : SlSt := { s1 with ρ := Function.update (Function.update s1.ρ 43 (scale^dd)) 44 dd } with hs2
  have i3 := h2q3cjlLog_iends (lim := lim) (P := P) (d := d) s2 (pw := 45) (lg := 46) (t := 43)
    (N := scale^dd) (by norm_num) (by norm_num) (by norm_num) (by simp [hs2]) (Nat.one_le_pow _ _ hsc) hlw
  refine IEnds.seq (20*Nat.log 2 (scale^dd)+60) (i3.mono le_rfl (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s3 := h2q3cjlLogSt s2 45 46 (scale^dd) with hs3
  have h17' : s3.ρ 17 = w := by simp [hs3, h2q3cjlLogSt, hs2, Function.update_apply, f1 17 (by omega), h17]
  have h46 : s3.ρ 46 = Nat.log 2 (scale^dd) := by simp [hs3, h2q3cjlLogSt, Function.update_apply]
  have i4 := h2q3cjlBits_iends (lim := lim) (P := P) (d := d) s3 hB h17' h46 hw1 hl3
  refine IEnds.seq 40 (i4.mono le_rfl (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s4 : SlSt := { s3 with ρ := Function.update s3.ρ 47 (w-2-Nat.log 2 (scale^dd)) } with hs4
  refine (hR s4 m1 ?_).mono (by omega) (fun _ _ h => h)
  have e43 : s3.ρ 43 = scale^dd := by simp [hs3, h2q3cjlLogSt, hs2, Function.update_apply]
  refine ⟨r1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have : x ≠ 47 ∧ x ≠ 46 ∧ x ≠ 45 ∧ x ≠ 44 ∧ x ≠ 43 := by omega
    simp [hs4, hs3, h2q3cjlLogSt, hs2, Function.update_apply, this]
    exact f1 x (by omega)
  all_goals simp [hs4, hs3, h2q3cjlLogSt, hs2, Function.update_apply, p31, p32, p33, p34, p35, p36, p38,
    p39, p40, p41, p42]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): arena arithmetic and the sums of the layout
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjl_arena_shift (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).outputWork = st + (⟨0,r,i,c,k,d⟩ : SelectorTileArena).outputWork := by
  simp only [SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit, SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
  omega

theorem h2q3cjl_arena_meta (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).metadata.start = st+2+k*(r*i+i*c+r*c) := by
  simp only [SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
  ring

theorem h2q3cjl_arena_meta_le (st r i c k d : ℕ) :
    (⟨st,r,i,c,k,d⟩ : SelectorTileArena).metadata.start ≤ (⟨st,r,i,c,k,d⟩ : SelectorTileArena).endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileMetadataLayout.limit, SelectorTileArena.metadata, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the block `A2` (arena calls, spec words, list record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section A2

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The 20 spec words of a job (as naturals), from the register values. -/
def h2q3cjlWords (bj mt Pc bank Rq c div bits st dd rows inner cols rank e stage : ℕ) : List ℕ :=
  [bj, mt, Pc, bank, 0, Rq-2*c, Rq-2*c+c, c, div, bits, Pc+c+6, Pc+c, st, dd, rows, inner, cols,
    rank, e, stage]

structure H2cjlA2Env (lim : Limits) (P : Program) (d B pA : ℕ) (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    (j c qp e dd rows inner cols rank div bits span ob stage base bank Pc Rq lt spc al : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  h21 : s.ρ 21 = stage
  h22 : s.ρ 22 = base
  h23 : s.ρ 23 = bank
  h24 : s.ρ 24 = Pc
  h25 : s.ρ 25 = Rq
  h26 : s.ρ 26 = lt
  h27 : s.ρ 27 = spc
  h28 : s.ρ 28 = al
  h31 : s.ρ 31 = j
  h32 : s.ρ 32 = e
  h33 : s.ρ 33 = dd
  h34 : s.ρ 34 = c
  h35 : s.ρ 35 = qp
  h38 : s.ρ 38 = rows
  h39 : s.ρ 39 = inner
  h40 : s.ρ 40 = cols
  h41 : s.ρ 41 = rank
  h43 : s.ρ 43 = div
  h47 : s.ρ 47 = bits
  hdep : d < lim.depth
  hcall0 : IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dd : ℤ),((0:ℕ) : ℤ)] s.μ s.r
      (Tc pA [rows,inner,cols,rank,dd,0])
      fun ret μ' r' => ret = ((O pA [rows,inner,cols,rank,dd,0] : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r
  hcall1 : IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dd : ℤ),((1:ℕ) : ℤ)] s.μ s.r
      (Tc pA [rows,inner,cols,rank,dd,1])
      fun ret μ' r' => ret = ((O pA [rows,inner,cols,rank,dd,1] : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r
  hO0 : O pA [rows,inner,cols,rank,dd,0] = span
  hO1 : O pA [rows,inner,cols,rank,dd,1] = ob
  hspan : rank*(rows*inner+inner*cols+rows*cols)+2 ≤ span
  hrank : 1 ≤ rank
  h2c : 2*c ≤ Rq
  hrooms : spc+20*j+20 ≤ lim.space
  hroomt : lt+2*j+2 ≤ lim.space
  hdisj : lt+2*j+2 ≤ spc
  hbd : (Pc+c+6+bits)+span ≤ B ∧ stage+base+bank+Rq+al ≤ B ∧ div ≤ B ∧ ob ≤ B ∧
    (Pc+c+6+bits)+ob ≤ B ∧ j+e+dd+rows+inner+cols+rank+qp ≤ B ∧ base+11*j ≤ B ∧ spc+20*j+20 ≤ B ∧
    lt+2*j+2 ≤ B ∧ bits ≤ B

theorem h2q3cjlA2_ok {B pA : ℕ} {O Tc : ℕ → List ℕ → ℕ} {s : SlSt}
    {j c qp e dd rows inner cols rank div bits span ob stage base bank Pc Rq lt spc al : ℕ}
    (E : H2cjlA2Env lim P d B pA O Tc s j c qp e dd rows inner cols rank div bits span ob stage base bank
      Pc Rq lt spc al) : slOk O Tc lim P d B (h2q3cjlA2 pA) s := by
  obtain ⟨hB, h21, h22, h23, h24, h25, h26, h27, h28, h31, h32, h33, h34, h35, h38, h39, h40, h41, h43,
    h47, hdep, hc0, hc1, hO0, hO1, hspan, hrank, h2c, hrooms, hroomt, hdisj, hbd⟩ := E
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := hbd
  have hm1 : rows*inner ≤ rank*(rows*inner+inner*cols+rows*cols) :=
    le_trans (Nat.le_mul_of_pos_left _ hrank) (Nat.mul_le_mul_left _ (by omega))
  have hm2 : inner*cols ≤ rank*(rows*inner+inner*cols+rows*cols) :=
    le_trans (Nat.le_mul_of_pos_left _ hrank) (Nat.mul_le_mul_left _ (by omega))
  have hm3 : rows*cols ≤ rank*(rows*inner+inner*cols+rows*cols) :=
    le_trans (Nat.le_mul_of_pos_left _ hrank) (Nat.mul_le_mul_left _ (by omega))
  have hm4 : rows*inner+inner*cols+rows*cols ≤ rank*(rows*inner+inner*cols+rows*cols) :=
    Nat.le_mul_of_pos_left _ hrank
  simp only [hO0, hO1, Nat.cast_zero, Nat.cast_one] at hc0 hc1
  simp only [h2q3cjlA2, slOk, Sl.ok, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, slRok, forall_eq, zero_le, and_self, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, CharP.cast_eq_zero, hO0, true_and, Sl.step, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, Nat.cast_one, hO1, h34, h47, Function.update_self, h24, h25, tsub_le_iff_right, h31, h22, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Order.add_one_le_iff, h23, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, and_true]
  refine ⟨⟨hdep, hc0⟩, ⟨by omega, hdep, hc1⟩, ?_⟩
  repeat' constructor
  all_goals omega

set_option maxHeartbeats 8000000 in
theorem h2q3cjlA2_post {B pA : ℕ} {O Tc : ℕ → List ℕ → ℕ} {s : SlSt}
    {j c qp e dd rows inner cols rank div bits span ob stage base bank Pc Rq lt spc al : ℕ}
    (E : H2cjlA2Env lim P d B pA O Tc s j c qp e dd rows inner cols rank div bits span ob stage base bank
      Pc Rq lt spc al) :
    let s' := slRun O (h2q3cjlA2 pA) s
    s'.ρ 55 = Pc+c+6+bits+ob ∧ s'.ρ 50 = c+6+bits+span ∧ s'.ρ 25 = Rq-2*c ∧
    s'.ρ 52 = Pc+c+6+bits ∧
    (∀ x, x ≠ 25 → (x < 48 ∨ 55 < x) → s'.ρ x = s.ρ x) ∧
    (∀ i < 20, s'.μ (spc+20*j+i) = (((h2q3cjlWords (base+11*j)
      (Pc+c+6+bits+2+rank*(rows*inner+inner*cols+rows*cols)) Pc bank Rq c div bits (Pc+c+6+bits) dd rows inner
      cols rank e stage).getD i 0 : ℕ) : ℤ)) ∧
    s'.μ (lt+2*j) = (qp : ℤ) ∧ s'.μ (lt+2*j+1) = (al : ℤ) ∧
    (∀ z, (z < spc+20*j ∨ spc+20*j+20 ≤ z) → z ≠ lt+2*j → z ≠ lt+2*j+1 → s'.μ z = s.μ z) ∧
    s.r ⊆ s'.r ∧ (∀ i < 20, ((spc+20*j+i : ℕ) : ℤ) ∈ s'.r) ∧ ((lt+2*j : ℕ) : ℤ) ∈ s'.r ∧
    ((lt+2*j+1 : ℕ) : ℤ) ∈ s'.r := by
  obtain ⟨hB, h21, h22, h23, h24, h25, h26, h27, h28, h31, h32, h33, h34, h35, h38, h39, h40, h41, h43,
    h47, hdep, hc0, hc1, hO0, hO1, hspan, hrank, h2c, hrooms, hroomt, hdisj, hbd⟩ := E
  have a1 : ∀ i, spc+20*j+i ≠ lt+2*j := by intro i; omega
  have a2 : ∀ i, spc+20*j+i ≠ lt+2*j+1 := by intro i; omega
  have a3 : spc+20*j ≠ lt+2*j := by omega
  have a4 : spc+20*j ≠ lt+2*j+1 := by omega
  intro s'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Nat.add_left_cancel_iff, s']
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Nat.add_left_cancel_iff, s']
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, s']
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Nat.add_left_cancel_iff, s']
  · intro x h1 h2
    have h3 : x ≠ 48 := by omega
    have h4 : x ≠ 49 := by omega
    have h5 : x ≠ 50 := by omega
    have h6 : x ≠ 51 := by omega
    have h7 : x ≠ 52 := by omega
    have h8 : x ≠ 53 := by omega
    have h9 : x ≠ 54 := by omega
    have h10 : x ≠ 55 := by omega
    simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, List.map_nil, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, Function.update_self, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, CharP.cast_eq_zero, Nat.succ_ne_self, h10, h9, h8, h1, h7, h6, h5, h4, h3, s']
  · intro i hi
    interval_cases i <;>
      simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, add_zero, a4, a3, Nat.left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero, h2q3cjlWords, List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.ofNat_pos, getElem?_pos, List.getElem_cons_zero, Option.getD_some, s', Nat.add_right_cancel_iff, a1, Nat.add_left_cancel_iff, OfNat.one_ne_ofNat, Nat.one_lt_ofNat, List.getElem_cons_succ, a2, Nat.reduceLT, Nat.lt_add_one]
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Nat.left_eq_add, one_ne_zero, s']
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, s']
  · intro z h1 h2 h3
    have hz : ∀ i, i < 20 → z ≠ spc+20*j+i := by intro i hi; omega
    have hz0 : z ≠ spc+20*j := by omega
    simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, h3, h2, Nat.lt_add_one, hz, Nat.reduceLT, Nat.one_lt_ofNat, hz0, s']
  · intro x hx
    simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Set.mem_insert_iff, hx, or_true, s']
  · intro i hi
    interval_cases i <;> simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, add_zero, Set.mem_insert_iff, left_eq_add, OfNat.ofNat_ne_zero, one_ne_zero, true_or, or_true, s', add_left_inj, add_right_inj, OfNat.one_ne_ofNat, add_eq_left, false_or, OfNat.ofNat_eq_ofNat, OfNat.ofNat_ne_one]
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Set.mem_insert_iff, left_eq_add, one_ne_zero, true_or, or_true, s']
  · simp only [h2q3cjlA2, slRun, Sl.step, List.map_cons, slEv, h38, h39, h40, h41, h33, List.map_nil, hO0, ne_eq, Nat.reduceEqDiff, not_false_eq_true, Function.update_of_ne, hO1, h34, h47, Function.update_self, h24, h25, h22, h31, h27, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, h23, CharP.cast_eq_zero, h43, h32, h21, Nat.succ_ne_self, h26, h35, h28, Set.mem_insert_iff, add_eq_left, one_ne_zero, add_left_inj, false_or, true_or, s']

end A2

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the offset-word loop of one job
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Off

variable {lim : Limits} {P : Program} {d : ℕ}

def h2q3cjlOffBody (pO : ℕ) : List Sl :=
  [.ld 57 (v 36 +' k 2 *' v 56), .ld 58 (v 36 +' k 2 *' v 56 +' k 1),
    .call pO [v 38, v 40, v 33, v 57, v 58] 59, .st (v 28 +' v 56) (v 55 +' v 59)]

/-- The data of one job's offset loop: the pair lists `(A i, Bf i)` at `rp`, the output index
values `oi i`, written to `op+i` as `ofc+oi i`. -/
structure H2cjlOffEnv (lim : Limits) (P : Program) (d pO B : ℕ) (O : ℕ → List ℕ → ℕ)
    (Tc : ℕ → List ℕ → ℕ) (s : SlSt) (c rp rows cols dd op ofc : ℕ) (A Bf oi : ℕ → ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  h34 : s.ρ 34 = c
  h36 : s.ρ 36 = rp
  h38 : s.ρ 38 = rows
  h40 : s.ρ 40 = cols
  h33 : s.ρ 33 = dd
  h28 : s.ρ 28 = op
  h55 : s.ρ 55 = ofc
  hrd : ∀ i < c, Rd lim s.μ s.r (rp+2*i) (A i) ∧ Rd lim s.μ s.r (rp+2*i+1) (Bf i)
  hdisj : rp+2*c ≤ op
  hroom : op+c ≤ lim.space
  hbd : c ≤ B ∧ rp+2*c ≤ B ∧ rows ≤ B ∧ cols ≤ B ∧ dd ≤ B ∧ op+c ≤ B ∧ ∀ i < c, ofc+oi i ≤ B
  hcall : ∀ (μ : ℕ → ℤ) (r : Set ℤ), ∀ i < c,
    IMeets lim P pO (d+1) [(rows : ℤ),(cols : ℤ),(dd : ℤ),(A i : ℤ),(Bf i : ℤ)] μ r
      (Tc pO [rows,cols,dd,A i,Bf i])
      fun ret μ' r' => ret = ((O pO [rows,cols,dd,A i,Bf i] : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r
  hO : ∀ i < c, O pO [rows,cols,dd,A i,Bf i] = oi i
  hdep : d < lim.depth

/-- The invariant of the loop after `j` rounds. -/
def H2cjlOffInv (pO : ℕ) (s : SlSt) (op ofc : ℕ) (oi : ℕ → ℕ) (j : ℕ) (st : SlSt) : Prop :=
  (∀ x, x ≠ 56 → x ≠ 57 → x ≠ 58 → x ≠ 59 → st.ρ x = s.ρ x) ∧ st.ρ 56 = j ∧
  (∀ z, st.μ z = if op ≤ z ∧ z < op+j then ((ofc+oi (z-op) : ℕ) : ℤ) else s.μ z) ∧
  (∀ z, z ∈ st.r ↔ z ∈ s.r ∨ ∃ i < j, z = ((op+i : ℕ) : ℤ))

theorem h2q3cjlOff_succ {O Tc : ℕ → List ℕ → ℕ} {pO B : ℕ} {s : SlSt}
    {c rp rows cols dd op ofc : ℕ} {A Bf oi : ℕ → ℕ}
    (E : H2cjlOffEnv lim P d pO B O Tc s c rp rows cols dd op ofc A Bf oi) (j : ℕ) (hj' : j < c)
    (st : SlSt) (hI : H2cjlOffInv pO s op ofc oi j st) :
    H2cjlOffInv pO s op ofc oi (j+1)
      { slRun O (h2q3cjlOffBody pO) st with
        ρ := Function.update (slRun O (h2q3cjlOffBody pO) st).ρ 56 (j+1) } := by
  obtain ⟨i1, i2, i3, i4⟩ := hI
  have e36 : st.ρ 36 = rp := by rw [i1 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h36
  have e38 : st.ρ 38 = rows := by rw [i1 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h38
  have e40 : st.ρ 40 = cols := by rw [i1 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h40
  have e33 : st.ρ 33 = dd := by rw [i1 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h33
  have e28 : st.ρ 28 = op := by rw [i1 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h28
  have e55 : st.ρ 55 = ofc := by rw [i1 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h55
  obtain ⟨ra, rb⟩ := E.hrd j hj'
  have m1 : st.μ (rp+2*j) = (A j : ℤ) := by
    rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact ra.2.2
  have m2 : st.μ (rp+2*j+1) = (Bf j : ℤ) := by
    rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact rb.2.2
  have hO := E.hO j hj'
  have hρ57 : ∀ x, (Function.update st.ρ 57 (A j)) x = if x = 57 then A j else st.ρ x := fun x => by
    simp [Function.update_apply]
  simp [h2q3cjlOffBody, slRun, Sl.step, slEv, e36, e38, e40, e33, e28, e55, i2, m1, m2,
    Function.update_apply, hO]
  refine ⟨fun x h1 h2 h3 h4 => ?_, ?_, fun z => ?_, fun z => ?_⟩
  · simp [h1, h2, h3, h4, i1 x h1 h2 h3 h4]
  · simp
  · show Function.update st.μ (op+j) ((ofc : ℤ)+(oi j : ℤ)) z = _
    rw [Function.update_apply, i3 z]
    by_cases hz : z = op+j
    · subst hz; simp
    · have : ¬ (op ≤ z ∧ z < op+(j+1)) ↔ ¬ (op ≤ z ∧ z < op+j) := by omega
      simp only [hz, if_false]
      by_cases hh : op ≤ z ∧ z < op+j
      · rw [if_pos hh, if_pos (by omega)]
      · rw [if_neg hh, if_neg (by omega)]
  · show z ∈ insert ((op:ℤ)+(j:ℤ)) st.r ↔ _
    rw [Set.mem_insert_iff, i4 z]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact Or.inr ⟨j, by omega, by rw [h]; push_cast; rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨i, by omega, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inr (Or.inl h)
      · by_cases hij : i = j
        · subst hij; exact Or.inl (by rw [h]; push_cast; rfl)
        · exact Or.inr (Or.inr ⟨i, by omega, h⟩)

theorem h2q3cjlOff_inv {O Tc : ℕ → List ℕ → ℕ} {pO B : ℕ} {s : SlSt}
    {c rp rows cols dd op ofc : ℕ} {A Bf oi : ℕ → ℕ}
    (E : H2cjlOffEnv lim P d pO B O Tc s c rp rows cols dd op ofc A Bf oi) :
    ∀ j ≤ c, H2cjlOffInv pO s op ofc oi j (slIter O (h2q3cjlOffBody pO) 56 s j)
  | 0, _ => by
      refine ⟨?_, ?_, fun z => ?_, fun z => ?_⟩
      · intro x h1 h2 h3 h4; simp [slIter, Function.update_apply, h1, h2, h3, h4]
      · simp [slIter]
      · simp [slIter]
      · simp [slIter]
  | j+1, hj => by
      have := h2q3cjlOff_succ E j (by omega) _ (h2q3cjlOff_inv E j (by omega))
      exact this

theorem h2q3cjlOff_cost {O Tc : ℕ → List ℕ → ℕ} {pO B : ℕ} {s : SlSt}
    {c rp rows cols dd op ofc : ℕ} {A Bf oi : ℕ → ℕ}
    (E : H2cjlOffEnv lim P d pO B O Tc s c rp rows cols dd op ofc A Bf oi) (j : ℕ) (hj : j < c) :
    slCost O Tc (h2q3cjlOffBody pO) (slIter O (h2q3cjlOffBody pO) 56 s j) ≤
      Tc pO [rows,cols,dd,A j,Bf j]+30 := by
  obtain ⟨i1, i2, i3, i4⟩ := h2q3cjlOff_inv E j (by omega)
  set st := slIter O (h2q3cjlOffBody pO) 56 s j with hst
  have e36 : st.ρ 36 = rp := by rw [i1 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h36
  have e38 : st.ρ 38 = rows := by rw [i1 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h38
  have e40 : st.ρ 40 = cols := by rw [i1 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h40
  have e33 : st.ρ 33 = dd := by rw [i1 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h33
  obtain ⟨ra, rb⟩ := E.hrd j hj
  have m1 : st.μ (rp+2*j) = (A j : ℤ) := by
    rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact ra.2.2
  have m2 : st.μ (rp+2*j+1) = (Bf j : ℤ) := by
    rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact rb.2.2
  simp [h2q3cjlOffBody, slCost, Sl.cost, Sl.step, slEv, e36, e38, e40, e33, i2, m1, m2,
    Function.update_apply, Expr.cost]
  omega

theorem h2q3cjlOff_iends {O Tc : ℕ → List ℕ → ℕ} {pO B : ℕ} {s : SlSt}
    {c rp rows cols dd op ofc : ℕ} {A Bf oi : ℕ → ℕ}
    (E : H2cjlOffEnv lim P d pO B O Tc s c rp rows cols dd op ofc A Bf oi) :
    IEnds lim P d (h2q3cjlOff pO) s.σ s.r
      ((∑ j ∈ Finset.range c, (Tc pO [rows,cols,dd,A j,Bf j]+40))+10)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ r' = s'.r ∧ H2cjlOffInv pO s op ofc oi c s' := by
  have hit := h2q3cjlOff_inv E
  refine (slFor_iends O Tc (P := P) (d := d) (B := B) E.hB 56 (v 34) c (h2q3cjlOffBody pO) s
    (by simp [h2q3cjlOffBody, Sl.dest]) ?_ ?_ (le_trans (by exact_mod_cast E.hbd.1) E.hB)).mono ?_ ?_
  · intro j hj
    obtain ⟨i1, -⟩ := hit j hj
    simp [slRok, slEv, i1 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num), E.h34]
  · intro j hj
    obtain ⟨i1, i2, i3, i4⟩ := hit j (by omega)
    set st := slIter O (h2q3cjlOffBody pO) 56 s j with hst
    have e36 : st.ρ 36 = rp := by rw [i1 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h36
    have e38 : st.ρ 38 = rows := by rw [i1 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h38
    have e40 : st.ρ 40 = cols := by rw [i1 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h40
    have e33 : st.ρ 33 = dd := by rw [i1 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h33
    have e28 : st.ρ 28 = op := by rw [i1 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h28
    have e55 : st.ρ 55 = ofc := by rw [i1 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact E.h55
    obtain ⟨ra, rb⟩ := E.hrd j hj
    have m1 : st.μ (rp+2*j) = (A j : ℤ) := by
      rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact ra.2.2
    have m2 : st.μ (rp+2*j+1) = (Bf j : ℤ) := by
      rw [i3]; rw [if_neg (by have := E.hdisj; omega)]; exact rb.2.2
    have l1 : ((rp+2*j : ℕ) : ℤ) ∈ st.r := (i4 _).2 (Or.inl ra.2.1)
    have l2 : ((rp+2*j+1 : ℕ) : ℤ) ∈ st.r := (i4 _).2 (Or.inl rb.2.1)
    have hO := E.hO j hj
    have hcl := E.hcall st.μ st.r j hj
    obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := E.hbd
    have hb2 := b7 j hj
    rw [hO] at hcl
    have hdisj := E.hdisj
    have hroom := E.hroom
    push_cast at l1 l2
    simp [h2q3cjlOffBody, slOk, Sl.ok, Sl.step, slRok, slEv, e36, e38, e40, e33, e28, e55, i2, m1, m2,
      Function.update_apply, hO, l1, l2, ra.1, rb.1]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩,
      ⟨E.hdep, hcl⟩, by omega, by omega, by omega⟩
  · simp only [Expr.cost]
    have : ∑ j ∈ Finset.range c, (1 + slCost O Tc (h2q3cjlOffBody pO) (slIter O (h2q3cjlOffBody pO) 56 s j) + 7) ≤
        ∑ j ∈ Finset.range c, (Tc pO [rows,cols,dd,A j,Bf j]+40) :=
      Finset.sum_le_sum fun j hj => by
        have := h2q3cjlOff_cost E j (Finset.mem_range.1 hj); omega
    omega
  · rintro σ' r' ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, hit c le_rfl⟩

end Off

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): one round (A1, Pow, Log, Bits, A2, Off, A3)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlA3_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    {al c Pc blk : ℕ} (hB : (B : ℤ) ≤ lim.word) (h28 : s.ρ 28 = al) (h34 : s.ρ 34 = c)
    (h24 : s.ρ 24 = Pc) (h50 : s.ρ 50 = blk) (h1 : al+c ≤ B) (h2 : Pc+blk ≤ B) :
    slOk O Tc lim P d B h2q3cjlA3 s := by
  simp [h2q3cjlA3, slOk, Sl.ok, Sl.step, slRok, slEv, h28, h34, h24, h50, Function.update_apply]
  omega

theorem h2q3cjlA3_post (O : ℕ → List ℕ → ℕ) (s : SlSt) :
    let s' := slRun O h2q3cjlA3 s
    s'.μ = s.μ ∧ s'.r = s.r ∧ s'.ρ 28 = s.ρ 28+s.ρ 34 ∧ s'.ρ 24 = s.ρ 24+s.ρ 50 ∧
      ∀ x, x ≠ 28 → x ≠ 24 → s'.ρ x = s.ρ x := by
  simp [h2q3cjlA3, slRun, Sl.step, slEv, Function.update_apply]
  intro x h1 h2; simp [h1, h2]

theorem h2q3cjlA3_iends {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    (hB : (B : ℤ) ≤ lim.word) (hok : slOk O Tc lim P d B h2q3cjlA3 s) :
    IEnds lim P d (slStmt h2q3cjlA3) s.σ s.r 100
      fun σ' r' => σ' = (slRun O h2q3cjlA3 s).σ ∧ r' = (slRun O h2q3cjlA3 s).r :=
  (slIEnds O Tc hB _ s hok).mono (by simp [h2q3cjlA3, slCost, Sl.cost, Expr.cost]) (fun _ _ h => h)

theorem h2q3cjlA2_cost (pA : ℕ) (O Tc : ℕ → List ℕ → ℕ) (s : SlSt) {rows inner cols rank dd : ℕ}
    (h38 : s.ρ 38 = rows) (h39 : s.ρ 39 = inner) (h40 : s.ρ 40 = cols) (h41 : s.ρ 41 = rank)
    (h33 : s.ρ 33 = dd) :
    slCost O Tc (h2q3cjlA2 pA) s ≤ 600+Tc pA [rows,inner,cols,rank,dd,0]+Tc pA [rows,inner,cols,rank,dd,1] := by
  simp [h2q3cjlA2, slCost, Sl.cost, Expr.cost, Sl.step, slEv, h38, h39, h40, h41, h33,
    Function.update_apply]
  omega

/-- The numbers of one round beyond `A1`. -/
structure H2cjlRE (lim : Limits) (P : Program) (d B pA pO : ℕ) (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    (j c qp dd rows inner cols rank scale e w stage base bank Pc Rq lt spc al rp span ob : ℕ)
    (A Bf oi : ℕ → ℕ) : Prop where
  h17 : s.ρ 17 = w
  h21 : s.ρ 21 = stage
  h22 : s.ρ 22 = base
  h23 : s.ρ 23 = bank
  h24 : s.ρ 24 = Pc
  h25 : s.ρ 25 = Rq
  h26 : s.ρ 26 = lt
  h27 : s.ρ 27 = spc
  h28 : s.ρ 28 = al
  hsc : 1 ≤ scale
  hdd : dd ≤ B
  hpow : ∀ i ≤ dd, scale^i ≤ B
  hlw : ((2*scale^dd+2 : ℕ) : ℤ) ≤ lim.word
  hw1 : w+1 ≤ B
  hl3 : Nat.log 2 (scale^dd)+3 ≤ B
  hdep : d < lim.depth
  hcall0 : IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dd : ℤ),((0:ℕ) : ℤ)] s.μ s.r
      (Tc pA [rows,inner,cols,rank,dd,0])
      fun ret μ' r' => ret = ((O pA [rows,inner,cols,rank,dd,0] : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r
  hcall1 : IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dd : ℤ),((1:ℕ) : ℤ)] s.μ s.r
      (Tc pA [rows,inner,cols,rank,dd,1])
      fun ret μ' r' => ret = ((O pA [rows,inner,cols,rank,dd,1] : ℕ) : ℤ) ∧ μ' = s.μ ∧ r' = s.r
  hO0 : O pA [rows,inner,cols,rank,dd,0] = span
  hO1 : O pA [rows,inner,cols,rank,dd,1] = ob
  hspan : rank*(rows*inner+inner*cols+rows*cols)+2 ≤ span
  hrank : 1 ≤ rank
  h2c : 2*c ≤ Rq
  hrooms : spc+20*j+20 ≤ lim.space
  hroomt : lt+2*j+2 ≤ lim.space
  hdisj : lt+2*j+2 ≤ spc
  hbd : (Pc+c+6+(w-2-Nat.log 2 (scale^dd)))+span ≤ B ∧ stage+base+bank+Rq+al ≤ B ∧
    scale^dd ≤ B ∧ ob ≤ B ∧ (Pc+c+6+(w-2-Nat.log 2 (scale^dd)))+ob ≤ B ∧
    j+e+dd+rows+inner+cols+rank+qp ≤ B ∧ base+11*j ≤ B ∧ spc+20*j+20 ≤ B ∧
    lt+2*j+2 ≤ B ∧ (w-2-Nat.log 2 (scale^dd)) ≤ B
  hrd : ∀ i < c, Rd lim s.μ s.r (rp+2*i) (A i) ∧ Rd lim s.μ s.r (rp+2*i+1) (Bf i)
  hrp : rp+2*c ≤ lt
  hal : spc+20*j+20 ≤ al ∧ lt+2*j+2 ≤ al
  hroomo : al+c ≤ lim.space
  hbdo : c ≤ B ∧ rp+2*c ≤ B ∧ rows ≤ B ∧ cols ≤ B ∧ dd ≤ B ∧ al+c ≤ B ∧
    ∀ i < c, (Pc+c+6+(w-2-Nat.log 2 (scale^dd))+ob)+oi i ≤ B
  hcallO : ∀ (μ : ℕ → ℤ) (r : Set ℤ), ∀ i < c,
    IMeets lim P pO (d+1) [(rows : ℤ),(cols : ℤ),(dd : ℤ),(A i : ℤ),(Bf i : ℤ)] μ r
      (Tc pO [rows,cols,dd,A i,Bf i])
      fun ret μ' r' => ret = ((O pO [rows,cols,dd,A i,Bf i] : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r
  hOo : ∀ i < c, O pO [rows,cols,dd,A i,Bf i] = oi i
  hb3 : al+c ≤ B ∧ Pc+(c+6+(w-2-Nat.log 2 (scale^dd))+span) ≤ B

/-- The state after a round (memory and registers as far as the next round needs). -/
def H2cjlRP (s : SlSt) (j c qp rows inner cols rank dd scale e w stage base bank Pc Rq lt spc al
    span ob : ℕ) (oi : ℕ → ℕ) (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ s7 : SlSt, σ' = s7.σ ∧ r' = s7.r ∧ s.r ⊆ s7.r ∧
    (∀ x, x ≠ 24 → x ≠ 25 → x ≠ 28 → (x < 31 ∨ 59 < x) → s7.ρ x = s.ρ x) ∧
    s7.ρ 24 = Pc+(c+6+(w-2-Nat.log 2 (scale^dd))+span) ∧ s7.ρ 25 = Rq-2*c ∧ s7.ρ 28 = al+c ∧
    (∀ i < 20, s7.μ (spc+20*j+i) = (((h2q3cjlWords (base+11*j)
      (Pc+c+6+(w-2-Nat.log 2 (scale^dd))+2+rank*(rows*inner+inner*cols+rows*cols)) Pc bank Rq c (scale^dd)
      (w-2-Nat.log 2 (scale^dd)) (Pc+c+6+(w-2-Nat.log 2 (scale^dd))) dd rows inner cols rank e stage).getD i 0 : ℕ) : ℤ)) ∧
    s7.μ (lt+2*j) = (qp : ℤ) ∧ s7.μ (lt+2*j+1) = (al : ℤ) ∧
    (∀ i < c, s7.μ (al+i) = ((Pc+c+6+(w-2-Nat.log 2 (scale^dd))+ob+oi i : ℕ) : ℤ)) ∧
    (∀ z, (z < spc+20*j ∨ spc+20*j+20 ≤ z) → z ≠ lt+2*j → z ≠ lt+2*j+1 → (z < al ∨ al+c ≤ z) →
      s7.μ z = s.μ z) ∧
    (∀ i < 20, ((spc+20*j+i : ℕ) : ℤ) ∈ s7.r) ∧ ((lt+2*j : ℕ) : ℤ) ∈ s7.r ∧
    ((lt+2*j+1 : ℕ) : ℤ) ∈ s7.r ∧ (∀ i < c, ((al+i : ℕ) : ℤ) ∈ s7.r)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the composition of one round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlRound_iends {lim : Limits} {P : Program} {d B pA pO : ℕ} (O Tc : ℕ → List ℕ → ℕ)
    {s : SlSt} {L t j gt ct fr e dd c qp rp rows inner cols rank scale w stage base bank Pc Rq lt spc al
      span ob : ℕ} {A Bf oi : ℕ → ℕ}
    (E : H2cjlA1Env lim B s L t j gt ct fr e dd c qp rp rows inner cols rank scale)
    (R : H2cjlRE lim P d B pA pO O Tc s j c qp dd rows inner cols rank scale e w stage base bank Pc Rq lt spc
      al rp span ob A Bf oi) :
    IEnds lim P d (h2q3cjlRound pA pO) s.σ s.r
      (20*dd+20*Nat.log 2 (scale^dd)+400+((600+Tc pA [rows,inner,cols,rank,dd,0]+Tc pA [rows,inner,cols,rank,dd,1])+
        (((∑ i ∈ Finset.range c, (Tc pO [rows,cols,dd,A i,Bf i]+40))+10)+100)))
      (H2cjlRP s j c qp rows inner cols rank dd scale e w stage base bank Pc Rq lt spc al span ob oi) := by
  have hB := E.hB
  refine h2q3cjlFront_iends O Tc E R.h17 R.hsc R.hdd R.hpow R.hlw R.hw1 R.hl3 _ _ _ ?_
  intro s4 hm ⟨hr, f4, p31, p32, p33, p34, p35, p36, p38, p39, p40, p41, p42, p43, p47⟩
  have g : ∀ x, (x < 31 ∨ 47 < x) → ∀ y, s4.ρ x = y → s.ρ x = y := fun x hx y h => by
    rw [← f4 x hx]; exact h
  have E2 : H2cjlA2Env lim P d B pA O Tc s4 j c qp e dd rows inner cols rank (scale^dd)
      (w-2-Nat.log 2 (scale^dd)) span ob stage base bank Pc Rq lt spc al :=
    { hB := hB
      h21 := by rw [f4 21 (by omega)]; exact R.h21
      h22 := by rw [f4 22 (by omega)]; exact R.h22
      h23 := by rw [f4 23 (by omega)]; exact R.h23
      h24 := by rw [f4 24 (by omega)]; exact R.h24
      h25 := by rw [f4 25 (by omega)]; exact R.h25
      h26 := by rw [f4 26 (by omega)]; exact R.h26
      h27 := by rw [f4 27 (by omega)]; exact R.h27
      h28 := by rw [f4 28 (by omega)]; exact R.h28
      h31 := p31, h32 := p32, h33 := p33, h34 := p34, h35 := p35, h38 := p38, h39 := p39,
      h40 := p40, h41 := p41, h43 := p43, h47 := p47
      hdep := R.hdep
      hcall0 := by rw [hm, hr]; exact R.hcall0
      hcall1 := by rw [hm, hr]; exact R.hcall1
      hO0 := R.hO0, hO1 := R.hO1, hspan := R.hspan, hrank := R.hrank, h2c := R.h2c,
      hrooms := R.hrooms, hroomt := R.hroomt, hdisj := R.hdisj, hbd := R.hbd }
  have hA2 := h2q3cjlA2_ok (P := P) (d := d) E2
  obtain ⟨q55, q50, q25, q52, f5, wd, l1, l2, fm, rs, rcell, rl1, rl2⟩ := h2q3cjlA2_post (P := P) (d := d) E2
  set s5 := slRun O (h2q3cjlA2 pA) s4 with hs5
  have i2 := (slIEnds O Tc hB _ s4 hA2).mono (h2q3cjlA2_cost pA O Tc s4 p38 p39 p40 p41 p33)
    (fun _ _ h => h)
  refine IEnds.seq (600+Tc pA [rows,inner,cols,rank,dd,0]+Tc pA [rows,inner,cols,rank,dd,1]) i2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  have k5 : ∀ x, x ≠ 25 → (x < 48 ∨ 55 < x) → s5.ρ x = s4.ρ x := f5
  have hrp5 := R.hrp
  have hdis := R.hdisj
  have hal5 := R.hal
  have mu5 : ∀ z, z < lt → s5.μ z = s.μ z := by
    intro z hz
    rw [fm z (by omega) (by omega) (by omega), hm]
  have OffE : H2cjlOffEnv lim P d pO B O Tc s5 c rp rows cols dd al
      (Pc+c+6+(w-2-Nat.log 2 (scale^dd))+ob) A Bf oi :=
    { hB := hB
      h34 := by rw [k5 34 (by omega) (by omega)]; exact p34
      h36 := by rw [k5 36 (by omega) (by omega)]; exact p36
      h38 := by rw [k5 38 (by omega) (by omega)]; exact p38
      h40 := by rw [k5 40 (by omega) (by omega)]; exact p40
      h33 := by rw [k5 33 (by omega) (by omega)]; exact p33
      h28 := by rw [k5 28 (by omega) (by omega), f4 28 (by omega)]; exact R.h28
      h55 := q55
      hrd := fun i hi => by
        obtain ⟨a1, a2⟩ := R.hrd i hi
        exact ⟨⟨a1.1, rs (by rw [hr]; exact a1.2.1), by rw [mu5 _ (by omega)]; exact a1.2.2⟩,
          ⟨a2.1, rs (by rw [hr]; exact a2.2.1), by rw [mu5 _ (by omega)]; exact a2.2.2⟩⟩
      hdisj := by omega
      hroom := R.hroomo
      hbd := R.hbdo
      hcall := R.hcallO
      hO := R.hOo
      hdep := R.hdep }
  have iO := h2q3cjlOff_iends OffE
  refine IEnds.seq _ iO ?_ (by omega)
  rintro σ' r' ⟨s6, rfl, rfl, j1, j2, j3, j4⟩
  have o28 : s6.ρ 28 = al := by
    rw [j1 28 (by omega) (by omega) (by omega) (by omega), OffE.h28]
  have o34 : s6.ρ 34 = c := by
    rw [j1 34 (by omega) (by omega) (by omega) (by omega), OffE.h34]
  have o24 : s6.ρ 24 = Pc := by
    rw [j1 24 (by omega) (by omega) (by omega) (by omega), k5 24 (by omega) (by omega)]; exact E2.h24
  have o50 : s6.ρ 50 = c+6+(w-2-Nat.log 2 (scale^dd))+span := by
    rw [j1 50 (by omega) (by omega) (by omega) (by omega)]; exact q50
  have A3ok := h2q3cjlA3_ok (P := P) (d := d) O Tc s6 hB o28 o34 o24 o50 R.hb3.1 R.hb3.2
  refine ((h2q3cjlA3_iends O Tc s6 hB A3ok).mono (by omega) ?_)
  rintro σ' r' ⟨rfl, rfl⟩
  obtain ⟨a3m, a3r, a3_28, a3_24, a3_o⟩ := h2q3cjlA3_post O s6
  have jr : ∀ z, z ∈ s5.r → z ∈ s6.r := fun z hz => (j4 z).2 (Or.inl hz)
  have hsr : s.r ⊆ s5.r := by rw [← hr]; exact rs
  refine ⟨slRun O h2q3cjlA3 s6, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a3r]; exact fun z hz => jr z (hsr hz)
  · intro x h1 h2 h3 h4
    rw [a3_o x h3 h1, j1 x (by omega) (by omega) (by omega) (by omega),
      k5 x h2 (by omega), f4 x (by omega)]
  · rw [a3_24, o24, o50]
  · rw [a3_o 25 (by omega) (by omega), j1 25 (by omega) (by omega) (by omega) (by omega), q25]
  · rw [a3_28, o28, o34]
  · intro i hi
    rw [a3m, j3, if_neg (by omega)]; exact wd i hi
  · rw [a3m, j3, if_neg (by omega)]; exact l1
  · rw [a3m, j3, if_neg (by omega)]; exact l2
  · intro i hi
    rw [a3m, j3, if_pos (by omega)]; simp
  · intro z h1 h2 h3 h4
    rw [a3m, j3, if_neg (by omega), fm z h1 h2 h3, hm]
  · intro i hi; rw [a3r]; exact jr _ (rcell i hi)
  · rw [a3r]; exact jr _ rl1
  · rw [a3r]; exact jr _ rl2
  · intro i hi; rw [a3r]; exact (j4 _).2 (Or.inr ⟨i, hi, rfl⟩)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the menu literals (five words per entry at `fr+5i`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem slRun_append (O : ℕ → List ℕ → ℕ) : ∀ (l1 l2 : List Sl) (s : SlSt),
    slRun O (l1 ++ l2) s = slRun O l2 (slRun O l1 s)
  | [], l2, s => rfl
  | a :: l1, l2, s => by simp [slRun, slRun_append O l1 l2]

theorem slOk_append {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) :
    ∀ (l1 l2 : List Sl) (s : SlSt), slOk O Tc lim P d B (l1 ++ l2) s ↔
      slOk O Tc lim P d B l1 s ∧ slOk O Tc lim P d B l2 (slRun O l1 s)
  | [], l2, s => by simp [slOk, slRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, slOk, slRun]
      rw [slOk_append O Tc l1 l2]; tauto

theorem slCost_append (O Tc : ℕ → List ℕ → ℕ) : ∀ (l1 l2 : List Sl) (s : SlSt),
    slCost O Tc (l1 ++ l2) s = slCost O Tc l1 s + slCost O Tc l2 (slRun O l1 s)
  | [], l2, s => by simp [slCost, slRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, slCost, slRun]
      rw [slCost_append O Tc l1 l2]; ring

/-- The `m`-th literal word of the menu. -/
def h2q3cjlMenuWord (ts : List SelectorArenaMenuAction) (m : ℕ) : ℕ :=
  match ts[m/5]? with
  | none => 0
  | some t => [t.rows, t.inner, t.cols, t.rank, t.formula.scale.toNat].getD (m%5) 0

def h2q3cjlMenu1 (t : SelectorArenaMenuAction) (i : ℕ) : List Sl :=
  [.st (v 2 +' k (5*i)) (k t.rows), .st (v 2 +' k (5*i+1)) (k t.inner),
     .st (v 2 +' k (5*i+2)) (k t.cols), .st (v 2 +' k (5*i+3)) (k t.rank),
     .st (v 2 +' k (5*i+4)) (k t.formula.scale.toNat)]

theorem h2q3cjlMenu_cons (t : SelectorArenaMenuAction) (ts : List SelectorArenaMenuAction) (i : ℕ) :
    h2q3cjlMenu (t :: ts) i = h2q3cjlMenu1 t i ++ h2q3cjlMenu ts (i+1) := rfl

theorem h2q3cjlMenu1_run (O : ℕ → List ℕ → ℕ) (t : SelectorArenaMenuAction) (i : ℕ) (s : SlSt) :
    let s1 := slRun O (h2q3cjlMenu1 t i) s
    s1.ρ = s.ρ ∧ (∀ z, s1.μ z = if s.ρ 2+5*i ≤ z ∧ z < s.ρ 2+5*i+5 then
      (([t.rows, t.inner, t.cols, t.rank, t.formula.scale.toNat].getD (z-(s.ρ 2+5*i)) 0 : ℕ) : ℤ) else s.μ z) ∧
    (∀ z, z ∈ s1.r ↔ z ∈ s.r ∨ ∃ m < 5, z = ((s.ρ 2+5*i+m : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [h2q3cjlMenu1, slRun, Sl.step]
  · intro z
    simp only [h2q3cjlMenu1, slRun, Sl.step, slEv, Function.update_apply]
    by_cases h1 : z = s.ρ 2+5*i
    · subst h1; simp
    by_cases h2 : z = s.ρ 2+(5*i+1)
    · subst h2; have e : s.ρ 2+(5*i+1)-(s.ρ 2+5*i) = 1 := by omega
      simp [e]; try omega
    by_cases h3 : z = s.ρ 2+(5*i+2)
    · subst h3; have e : s.ρ 2+(5*i+2)-(s.ρ 2+5*i) = 2 := by omega
      simp [e]; try omega
    by_cases h4 : z = s.ρ 2+(5*i+3)
    · subst h4; have e : s.ρ 2+(5*i+3)-(s.ρ 2+5*i) = 3 := by omega
      simp [e]; try omega
    by_cases h5 : z = s.ρ 2+(5*i+4)
    · subst h5; have e : s.ρ 2+(5*i+4)-(s.ρ 2+5*i) = 4 := by omega
      simp [e]; try omega
    simp [h1, h2, h3, h4, h5]
    intro a b; omega
  · intro z
    simp [h2q3cjlMenu1, slRun, Sl.step, slEv]
    constructor
    · rintro (h | h | h | h | h | h)
      · exact Or.inr ⟨4, by norm_num, by rw [h]; ring⟩
      · exact Or.inr ⟨3, by norm_num, by rw [h]; ring⟩
      · exact Or.inr ⟨2, by norm_num, by rw [h]; ring⟩
      · exact Or.inr ⟨1, by norm_num, by rw [h]; ring⟩
      · exact Or.inr ⟨0, by norm_num, by rw [h]; ring⟩
      · exact Or.inl h
    · rintro (h | ⟨m, hm, h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
      · subst h; interval_cases m <;> simp <;> omega

theorem h2q3cjlMenuWord_cons (t : SelectorArenaMenuAction) (ts : List SelectorArenaMenuAction) (m : ℕ) :
    h2q3cjlMenuWord (t :: ts) m = if m < 5 then
      [t.rows, t.inner, t.cols, t.rank, t.formula.scale.toNat].getD m 0 else h2q3cjlMenuWord ts (m-5) := by
  unfold h2q3cjlMenuWord
  by_cases h : m < 5
  · have : m/5 = 0 := by omega
    simp [h, this, Nat.mod_eq_of_lt h]
  · have e1 : m/5 = (m-5)/5+1 := by omega
    have e2 : m%5 = (m-5)%5 := by omega
    simp [h, e1, e2]

theorem h2q3cjlMenu1_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ)
    (t : SelectorArenaMenuAction) (i : ℕ) (s : SlSt) (hroom : s.ρ 2+5*i+5 ≤ lim.space)
    (hbd : s.ρ 2+5*i+5 ≤ B)
    (hl : t.rows ≤ B ∧ t.inner ≤ B ∧ t.cols ≤ B ∧ t.rank ≤ B ∧ t.formula.scale.toNat ≤ B) :
    slOk O Tc lim P d B (h2q3cjlMenu1 t i) s := by
  obtain ⟨l1, l2, l3, l4, l5⟩ := hl
  simp [h2q3cjlMenu1, slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩⟩
  all_goals first | omega | assumption

theorem h2q3cjlMenu_run {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) :
    ∀ (ts : List SelectorArenaMenuAction) (i : ℕ) (s : SlSt),
    s.ρ 2+5*(i+ts.length) ≤ lim.space → s.ρ 2+5*(i+ts.length) ≤ B →
    (∀ t ∈ ts, t.rows ≤ B ∧ t.inner ≤ B ∧ t.cols ≤ B ∧ t.rank ≤ B ∧ t.formula.scale.toNat ≤ B) →
    slOk O Tc lim P d B (h2q3cjlMenu ts i) s ∧
    (slRun O (h2q3cjlMenu ts i) s).ρ = s.ρ ∧
    (∀ z, (slRun O (h2q3cjlMenu ts i) s).μ z = if s.ρ 2+5*i ≤ z ∧ z < s.ρ 2+5*(i+ts.length) then
      ((h2q3cjlMenuWord ts (z-(s.ρ 2+5*i)) : ℕ) : ℤ) else s.μ z) ∧
    (∀ z, z ∈ (slRun O (h2q3cjlMenu ts i) s).r ↔ z ∈ s.r ∨ ∃ m < 5*ts.length, z = ((s.ρ 2+5*i+m : ℕ) : ℤ))
  | [], i, s, _, _, _ => by
      simp [h2q3cjlMenu, slOk, slRun]
  | t :: ts, i, s, h1, h2, h3 => by
      rw [h2q3cjlMenu_cons]
      simp only [List.length_cons] at h1 h2 ⊢
      obtain ⟨u1, u2, u3⟩ := h2q3cjlMenu1_run O t i s
      have hok1 := h2q3cjlMenu1_ok (lim := lim) (P := P) (d := d) (B := B) O Tc t i s (by omega) (by omega)
        (h3 t (by simp))
      set s1 := slRun O (h2q3cjlMenu1 t i) s with hs1
      obtain ⟨k1, k2, k3, k4⟩ := h2q3cjlMenu_run (lim := lim) (P := P) (d := d) (B := B) O Tc ts (i+1) s1 (by rw [u1]; omega) (by rw [u1]; omega)
        (fun t' ht' => h3 t' (by simp [ht']))
      rw [slOk_append, slRun_append]
      refine ⟨⟨hok1, k1⟩, by rw [k2, u1], ?_, ?_⟩
      · intro z
        rw [k3 z, u1, u2 z, h2q3cjlMenuWord_cons]
        by_cases cA : s.ρ 2+5*i ≤ z ∧ z < s.ρ 2+5*i+5
        · rw [if_neg (by omega), if_pos cA, if_pos (by omega), if_pos (by omega)]
        · by_cases cB : s.ρ 2+5*(i+1) ≤ z ∧ z < s.ρ 2+5*(i+1+ts.length)
          · rw [if_pos cB, if_pos (by omega), if_neg (by omega)]
            have : z-(s.ρ 2+5*(i+1)) = z-(s.ρ 2+5*i)-5 := by omega
            rw [this]
          · rw [if_neg cB, if_neg cA, if_neg (by omega)]
      · intro z
        rw [k4 z, u3 z, u1]
        constructor
        · rintro ((h | ⟨m, hm, h⟩) | ⟨m, hm, h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨m, by omega, h⟩
          · exact Or.inr ⟨m+5, by omega, by rw [h]; push_cast; ring⟩
        · rintro (h | ⟨m, hm, h⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hm5 : m < 5
            · exact Or.inl (Or.inr ⟨m, hm5, h⟩)
            · exact Or.inr ⟨m-5, by omega, by rw [h]; push_cast; rw [Nat.cast_sub (by omega)]; push_cast; ring⟩

theorem h2q3cjlMenu_cost (O Tc : ℕ → List ℕ → ℕ) :
    ∀ (ts : List SelectorArenaMenuAction) (i : ℕ) (s : SlSt), slCost O Tc (h2q3cjlMenu ts i) s ≤ 100*ts.length
  | [], i, s => by simp [h2q3cjlMenu, slCost]
  | t :: ts, i, s => by
      rw [h2q3cjlMenu_cons, slCost_append]
      have h1 : slCost O Tc (h2q3cjlMenu1 t i) s ≤ 100 := by
        simp [h2q3cjlMenu1, slCost, Sl.cost, Expr.cost]
      have h2 := h2q3cjlMenu_cost O Tc ts (i+1) (slRun O (h2q3cjlMenu1 t i) s)
      simp only [List.length_cons]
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the prologue loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

structure H2cjlPro1Env (lim : Limits) (B : ℕ) (s : SlSt) (r ra ct zt rr L jp gt ro rd da ctx n : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  h1 : s.ρ 1 = r
  a1 : Rd lim s.μ s.r (r+1) ra
  a2 : Rd lim s.μ s.r (r+2) ct
  a3 : Rd lim s.μ s.r (r+3) zt
  b1 : Rd lim s.μ s.r (ra+1) rr
  b2 : Rd lim s.μ s.r (ra+2) L
  b3 : Rd lim s.μ s.r (ra+3) jp
  b4 : Rd lim s.μ s.r (ra+4) gt
  c1 : Rd lim s.μ s.r (rr+1) ro
  c2 : Rd lim s.μ s.r (ro+1) rd
  c3 : Rd lim s.μ s.r (rd+1) da
  c4 : Rd lim s.μ s.r (da+1) ctx
  c5 : Rd lim s.μ s.r ctx n
  hbd : r+3 ≤ B ∧ ra+4 ≤ B ∧ rr+1 ≤ B ∧ ro+1 ≤ B ∧ rd+1 ≤ B ∧ da+1 ≤ B ∧ ctx ≤ B ∧ 4 ≤ B

theorem h2q3cjlPro1_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) {s : SlSt}
    {r ra ct zt rr L jp gt ro rd da ctx n : ℕ} (E : H2cjlPro1Env lim B s r ra ct zt rr L jp gt ro rd da ctx n) :
    slOk O Tc lim P d B h2q3cjlPro1 s := by
  obtain ⟨hB, h1, a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4, c5, hbd⟩ := E
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩ := hbd
  have l1 := a1.2.1; have l2 := a2.2.1; have l3 := a3.2.1; have l4 := b1.2.1; have l5 := b2.2.1
  have l6 := b3.2.1; have l7 := b4.2.1; have l8 := c1.2.1; have l9 := c2.2.1; have l10 := c3.2.1
  have l11 := c4.2.1; have l12 := c5.2.1
  push_cast at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12
  simp [h2q3cjlPro1, slOk, Sl.ok, Sl.step, slRok, slEv, h1, Function.update_apply, a1.2.2, a2.2.2, a3.2.2,
    b1.2.2, b2.2.2, b3.2.2, b4.2.2, c1.2.2, c2.2.2, c3.2.2, c4.2.2, c5.2.2, l1, l2, l3, l4, l5, l6, l7, l8,
    l9, l10, l11, l12, a1.1, a2.1, a3.1, b1.1, b2.1, b3.1, b4.1, c1.1, c2.1, c3.1, c4.1, c5.1]
  repeat' constructor
  all_goals omega

theorem h2q3cjlPro1_post (O : ℕ → List ℕ → ℕ) {lim : Limits} {B : ℕ} {s : SlSt}
    {r ra ct zt rr L jp gt ro rd da ctx n : ℕ} (E : H2cjlPro1Env lim B s r ra ct zt rr L jp gt ro rd da ctx n) :
    let s1 := slRun O h2q3cjlPro1 s
    s1.μ = s.μ ∧ s1.r = s.r ∧ (∀ x, (x < 3 ∨ 14 < x) → s1.ρ x = s.ρ x) ∧ s1.ρ 3 = ra ∧ s1.ρ 4 = ct ∧
      s1.ρ 5 = zt ∧ s1.ρ 6 = rr ∧ s1.ρ 7 = L ∧ s1.ρ 8 = jp ∧ s1.ρ 9 = gt ∧ s1.ρ 10 = ro ∧ s1.ρ 11 = rd ∧
      s1.ρ 12 = da ∧ s1.ρ 13 = ctx ∧ s1.ρ 14 = n := by
  obtain ⟨hB, h1, a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4, c5, hbd⟩ := E
  simp [h2q3cjlPro1, slRun, Sl.step, slEv, h1, Function.update_apply, a1.2.2, a2.2.2, a3.2.2,
    b1.2.2, b2.2.2, b3.2.2, b4.2.2, c1.2.2, c2.2.2, c3.2.2, c4.2.2, c5.2.2]
  intro x hx
  have : x ≠ 14 ∧ x ≠ 13 ∧ x ≠ 12 ∧ x ≠ 11 ∧ x ≠ 10 ∧ x ≠ 9 ∧ x ≠ 8 ∧ x ≠ 7 ∧ x ≠ 6 ∧ x ≠ 5 ∧ x ≠ 4 ∧ x ≠ 3 := by omega
  simp [this]

theorem h2q3cjlPro1_cost (O Tc : ℕ → List ℕ → ℕ) (s : SlSt) : slCost O Tc h2q3cjlPro1 s ≤ 200 := by
  simp [h2q3cjlPro1, slCost, Sl.cost, Expr.cost]

theorem h2q3cjlPro2_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    {W lg : ℕ} (hB : (B : ℤ) ≤ lim.word) (h16 : s.ρ 16 = lg) (h1 : lg+2 ≤ B) (h2 : W ≤ B)
    (h3 : W*(lg+2) ≤ B) : slOk O Tc lim P d B (h2q3cjlPro2 W) s := by
  simp [h2q3cjlPro2, slOk, Sl.ok, Sl.step, slRok, slEv, h16]
  omega

theorem h2q3cjlPro2_post (O : ℕ → List ℕ → ℕ) (s : SlSt) {W lg : ℕ} (h16 : s.ρ 16 = lg) :
    let s1 := slRun O (h2q3cjlPro2 W) s
    s1.μ = s.μ ∧ s1.r = s.r ∧ s1.ρ 17 = W*(lg+2) ∧ ∀ x, x ≠ 17 → s1.ρ x = s.ρ x := by
  simp [h2q3cjlPro2, slRun, Sl.step, slEv, h16, Function.update_apply]
  intro x hx; simp [hx]

theorem h2q3cjlPro3_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    {len L wd fr : ℕ} (hB : (B : ℤ) ≤ lim.word) (h2 : s.ρ 2 = fr) (h7 : s.ρ 7 = L) (h18 : s.ρ 18 = wd)
    (h1 : 128+4*wd+11*L ≤ B) (h2' : fr+5*len+22*L+wd ≤ B) :
    slOk O Tc lim P d B (h2q3cjlPro3 len) s := by
  simp [h2q3cjlPro3, slOk, Sl.ok, Sl.step, slRok, slEv, h2, h7, h18, Function.update_apply]
  repeat' constructor
  all_goals omega

theorem h2q3cjlPro3_post (O : ℕ → List ℕ → ℕ) (s : SlSt) {len L wd fr : ℕ}
    (h2 : s.ρ 2 = fr) (h7 : s.ρ 7 = L) (h18 : s.ρ 18 = wd) :
    let s1 := slRun O (h2q3cjlPro3 len) s
    s1.μ = s.μ ∧ s1.r = s.r ∧ s1.ρ 21 = 128+2*wd ∧ s1.ρ 22 = 128+3*wd ∧ s1.ρ 23 = 128+3*wd+11*L ∧
      s1.ρ 24 = 128+4*wd+11*L ∧ s1.ρ 25 = 128+2*wd ∧ s1.ρ 26 = fr+5*len ∧
      s1.ρ 27 = fr+5*len+2*L ∧ s1.ρ 28 = fr+5*len+22*L ∧ s1.ρ 29 = fr+5*len+22*L+wd ∧
      ∀ x, (x < 21 ∨ 29 < x) → s1.ρ x = s.ρ x := by
  simp [h2q3cjlPro3, slRun, Sl.step, slEv, h2, h7, h18, Function.update_apply]
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro x hx
  have : x ≠ 29 ∧ x ≠ 28 ∧ x ≠ 27 ∧ x ≠ 26 ∧ x ≠ 25 ∧ x ≠ 24 ∧ x ≠ 23 ∧ x ≠ 22 ∧ x ≠ 21 := by omega
  simp [this]

theorem h2q3cjlPro3_cost (O Tc : ℕ → List ℕ → ℕ) (s : SlSt) (len : ℕ) : slCost O Tc (h2q3cjlPro3 len) s ≤ 200 := by
  simp [h2q3cjlPro3, slCost, Sl.cost, Expr.cost]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the width loop `18 := Σ cnt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjlWidBody : List Sl := [.ld 20 (v 4 +' k 3 *' v 19), .set 18 (v 18 +' v 20)]

section Wid

variable {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) {s : SlSt} {L ct : ℕ}
  {c : ℕ → ℕ}

theorem h2q3cjlWid_iter' (h4 : s.ρ 4 = ct) (h18 : s.ρ 18 = 0)
    (hrd : ∀ i < L, Rd lim s.μ s.r (ct+3*i) (c i)) :
    ∀ j, j ≤ L → (slIter O h2q3cjlWidBody 19 s j).μ = s.μ ∧ (slIter O h2q3cjlWidBody 19 s j).r = s.r ∧
      (slIter O h2q3cjlWidBody 19 s j).ρ 19 = j ∧
      (slIter O h2q3cjlWidBody 19 s j).ρ 18 = ∑ i ∈ Finset.range j, c i ∧
      (slIter O h2q3cjlWidBody 19 s j).ρ 4 = ct ∧
      ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → (slIter O h2q3cjlWidBody 19 s j).ρ x = s.ρ x
  | 0, _ => by
      simp [slIter, h18, Function.update_apply, h4]
      intro x h1 h2 h3; simp [h1, h2]
  | j+1, hj => by
      obtain ⟨m, r, p19, p18, p4, f⟩ := h2q3cjlWid_iter' h4 h18 hrd j (by omega)
      rw [slIter]
      generalize slIter O h2q3cjlWidBody 19 s j = st at *
      have hv : st.μ (ct+3*j) = (c j : ℤ) := by rw [m]; exact (hrd j (by omega)).2.2
      simp [h2q3cjlWidBody, slRun, Sl.step, slEv, m, r, p19, p18, p4, hv, Function.update_apply,
        Finset.sum_range_succ]
      intro x h1 h2 h3
      simp [h1, h2, h3, f x h1 h2 h3]

include O Tc in
theorem h2q3cjlWid_iends (hB : (B : ℤ) ≤ lim.word) (h4 : s.ρ 4 = ct) (h7 : s.ρ 7 = L) (h18 : s.ρ 18 = 0)
    (hrd : ∀ i < L, Rd lim s.μ s.r (ct+3*i) (c i)) (hbd : ct+3*L ≤ B ∧ ∑ i ∈ Finset.range L, c i ≤ B ∧ 4 ≤ B ∧ L ≤ B)
    (hsum : ∀ j ≤ L, ∑ i ∈ Finset.range j, c i ≤ B ∧ ∀ i < L, c i ≤ B) :
    IEnds lim P d h2q3cjlWid s.σ s.r (60*L+30)
      fun σ' r' => ∃ s' : SlSt, σ' = s'.σ ∧ r' = s'.r ∧ s'.μ = s.μ ∧ s'.r = s.r ∧
        s'.ρ 18 = ∑ i ∈ Finset.range L, c i ∧ (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s'.ρ x = s.ρ x) := by
  have hit := h2q3cjlWid_iter' O (lim := lim) h4 h18 hrd
  refine (slFor_iends O Tc (P := P) (d := d) (B := B) hB 19 (v 7) L h2q3cjlWidBody s
    (by simp [h2q3cjlWidBody, Sl.dest]) ?_ ?_ (le_trans (by exact_mod_cast hbd.2.2.2) hB)).mono ?_ ?_
  · intro j hj
    obtain ⟨-, -, -, -, -, f⟩ := hit j hj
    simp [slRok, slEv, f 7 (by norm_num) (by norm_num) (by norm_num), h7]
  · intro j hj
    obtain ⟨m, r, p19, p18, p4, f⟩ := hit j hj.le
    have hv := hrd j hj
    have h7' : (slIter O h2q3cjlWidBody 19 s j).ρ 7 = L := by rw [f 7 (by norm_num) (by norm_num) (by norm_num)]; exact h7
    have hs := hsum j hj.le
    have hc := hs.2 j hj
    have hs1 := (hsum (j+1) hj).1
    generalize slIter O h2q3cjlWidBody 19 s j = st at *
    have hv' : st.μ (ct+3*j) = (c j : ℤ) := by rw [m]; exact hv.2.2
    have hl : ((ct+3*j : ℕ) : ℤ) ∈ st.r := by rw [r]; exact hv.2.1
    push_cast at hl
    simp [h2q3cjlWidBody, slOk, Sl.ok, Sl.step, slRok, slEv, p19, p18, p4, h7', hv', hl,
      Function.update_apply, Finset.sum_range_succ] at hs1 ⊢
    repeat' constructor
    all_goals first | omega | (have := hv.1; omega)
  · have h40 : ∀ j ∈ Finset.range L, ((v 7).cost + slCost O Tc h2q3cjlWidBody (slIter O h2q3cjlWidBody 19 s j) + 7) ≤ 40 := by
      intro j _
      simp [slCost, Sl.cost, Expr.cost, h2q3cjlWidBody]
    have := Finset.sum_le_card_nsmul _ _ _ h40
    simp [Expr.cost] at this ⊢
    nlinarith
  · rintro σ' r' ⟨rfl, rfl⟩
    obtain ⟨m, r, p19, p18, p4, f⟩ := hit L le_rfl
    exact ⟨_, rfl, rfl, m, r, p18, f⟩

end Wid

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the main loop's static data and invariant

Everything is indexed by the job `jj` (round `u` handles job `L-1-u`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The per-job numbers read from memory. -/
structure H2cjlJobs where
  e : ℕ → ℕ
  d : ℕ → ℕ
  c : ℕ → ℕ
  qp : ℕ → ℕ
  rp : ℕ → ℕ
  rows : ℕ → ℕ
  inner : ℕ → ℕ
  cols : ℕ → ℕ
  rank : ℕ → ℕ
  scale : ℕ → ℕ
  A : ℕ → ℕ → ℕ
  Bf : ℕ → ℕ → ℕ

section Defs

variable (J : H2cjlJobs) (O : ℕ → List ℕ → ℕ) (pA pO w : ℕ)

def H2cjlJobs.span (jj : ℕ) : ℕ := O pA [J.rows jj, J.inner jj, J.cols jj, J.rank jj, J.d jj, 0]
def H2cjlJobs.ob (jj : ℕ) : ℕ := O pA [J.rows jj, J.inner jj, J.cols jj, J.rank jj, J.d jj, 1]
def H2cjlJobs.oi (jj i : ℕ) : ℕ := O pO [J.rows jj, J.cols jj, J.d jj, J.A jj i, J.Bf jj i]
def H2cjlJobs.bits (jj : ℕ) : ℕ := w-2-Nat.log 2 (J.scale jj ^ J.d jj)
def H2cjlJobs.blk (jj : ℕ) : ℕ := J.c jj+6+J.bits w jj+J.span O pA jj

end Defs

/-- The numbers of the static data (nothing about the prologue's state). -/
structure H2cjlNum (lim : Limits) (P : Program) (d B pA pO : ℕ) (O Tc : ℕ → List ℕ → ℕ)
    (J : H2cjlJobs) (L lt spc al0 w stage base bank width : ℕ) : Prop where
  hB : (B : ℤ) ≤ lim.word
  hspc : spc = lt+2*L
  hal0 : al0 = spc+20*L
  hwidth : width = ∑ i ∈ Finset.range L, J.c i
  hstage : stage = 128+2*width
  hbase : base = stage+width
  hbank : bank = base+11*L
  hroom : al0+width+12 ≤ lim.space
  hHi : bank+width+∑ i ∈ Finset.range L, J.blk O pA w i ≤ B
  hbig : stage+base+bank+stage+al0+width+w+L+4 ≤ B
  hdep : d < lim.depth
  -- per-job numbers
  hsc : ∀ jj < L, 1 ≤ J.scale jj
  hrank : ∀ jj < L, 1 ≤ J.rank jj
  hspan : ∀ jj < L, J.rank jj*(J.rows jj*J.inner jj+J.inner jj*J.cols jj+J.rows jj*J.cols jj)+2 ≤ J.span O pA jj
  hob : ∀ jj < L, J.ob O pA jj ≤ J.span O pA jj
  hoi : ∀ jj < L, ∀ i < J.c jj, J.ob O pA jj+J.oi O pO jj i ≤ J.span O pA jj
  hdd : ∀ jj < L, J.d jj ≤ B
  hpow : ∀ jj < L, ∀ i ≤ J.d jj, J.scale jj^i ≤ B
  hlw : ∀ jj < L, ((2*J.scale jj^J.d jj+2 : ℕ) : ℤ) ≤ lim.word
  hl3 : ∀ jj < L, Nat.log 2 (J.scale jj^J.d jj)+3 ≤ B
  hbj : ∀ jj < L, jj+J.e jj+J.d jj+J.rows jj+J.inner jj+J.cols jj+J.rank jj+J.qp jj ≤ B
  hrpl : ∀ jj < L, J.rp jj+2*J.c jj ≤ lt
  hbp : ∀ jj < L, J.rp jj+2*J.c jj ≤ B
  hArena : ∀ jj < L, ∀ (μ : ℕ → ℤ) (r : Set ℤ), ∀ sel : ℕ, sel < 2 →
    IMeets lim P pA (d+1) [(J.rows jj : ℤ),(J.inner jj : ℤ),(J.cols jj : ℤ),(J.rank jj : ℤ),(J.d jj : ℤ),(sel : ℤ)] μ r
      (Tc pA [J.rows jj,J.inner jj,J.cols jj,J.rank jj,J.d jj,sel])
      fun ret μ' r' => ret = ((O pA [J.rows jj,J.inner jj,J.cols jj,J.rank jj,J.d jj,sel] : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r
  hOidx : ∀ jj < L, ∀ (μ : ℕ → ℤ) (r : Set ℤ), ∀ i < J.c jj,
    IMeets lim P pO (d+1) [(J.rows jj : ℤ),(J.cols jj : ℤ),(J.d jj : ℤ),(J.A jj i : ℤ),(J.Bf jj i : ℤ)] μ r
      (Tc pO [J.rows jj,J.cols jj,J.d jj,J.A jj i,J.Bf jj i])
      fun ret μ' r' => ret = ((O pO [J.rows jj,J.cols jj,J.d jj,J.A jj i,J.Bf jj i] : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r

/-- The static data of the loop: the state `s0` after the prologue, the job table. -/
structure H2cjlStat (lim : Limits) (P : Program) (d B pA pO : ℕ) (O Tc : ℕ → List ℕ → ℕ)
    (J : H2cjlJobs) (s0 : SlSt) (L ct gt fr lt spc al0 w stage base bank width : ℕ)
    extends H2cjlNum lim P d B pA pO O Tc J L lt spc al0 w stage base bank width : Prop where
  r2 : s0.ρ 2 = fr
  r4 : s0.ρ 4 = ct
  r7 : s0.ρ 7 = L
  r9 : s0.ρ 9 = gt
  r17 : s0.ρ 17 = w
  r21 : s0.ρ 21 = stage
  r22 : s0.ρ 22 = base
  r23 : s0.ρ 23 = bank
  r24 : s0.ρ 24 = bank+width
  r25 : s0.ρ 25 = stage
  r26 : s0.ρ 26 = lt
  r27 : s0.ρ 27 = spc
  r28 : s0.ρ 28 = al0
  -- reads (cells below `lt`, in the live set of `s0`)
  rg1 : ∀ jj < L, Rd lim s0.μ s0.r (gt+4*jj) (J.e jj) ∧ gt+4*jj < lt
  rg2 : ∀ jj < L, Rd lim s0.μ s0.r (gt+4*jj+1) (J.d jj) ∧ gt+4*jj+1 < lt
  rc1 : ∀ jj < L, Rd lim s0.μ s0.r (ct+3*jj) (J.c jj) ∧ ct+3*jj < lt
  rc2 : ∀ jj < L, Rd lim s0.μ s0.r (ct+3*jj+1) (J.qp jj) ∧ ct+3*jj+1 < lt
  rc3 : ∀ jj < L, Rd lim s0.μ s0.r (ct+3*jj+2) (J.rp jj) ∧ ct+3*jj+2 < lt
  rm1 : ∀ jj < L, Rd lim s0.μ s0.r (fr+5*J.e jj) (J.rows jj) ∧ fr+5*J.e jj < lt
  rm2 : ∀ jj < L, Rd lim s0.μ s0.r (fr+5*J.e jj+1) (J.inner jj) ∧ fr+5*J.e jj+1 < lt
  rm3 : ∀ jj < L, Rd lim s0.μ s0.r (fr+5*J.e jj+2) (J.cols jj) ∧ fr+5*J.e jj+2 < lt
  rm4 : ∀ jj < L, Rd lim s0.μ s0.r (fr+5*J.e jj+3) (J.rank jj) ∧ fr+5*J.e jj+3 < lt
  rm5 : ∀ jj < L, Rd lim s0.μ s0.r (fr+5*J.e jj+4) (J.scale jj) ∧ fr+5*J.e jj+4 < lt
  rpA : ∀ jj < L, ∀ i < J.c jj, Rd lim s0.μ s0.r (J.rp jj+2*i) (J.A jj i) ∧ J.rp jj+2*i < lt
  rpB : ∀ jj < L, ∀ i < J.c jj, Rd lim s0.μ s0.r (J.rp jj+2*i+1) (J.Bf jj i) ∧ J.rp jj+2*i+1 < lt

section Inv

variable (J : H2cjlJobs) (O : ℕ → List ℕ → ℕ) (pA pO : ℕ) (L w stage bank width al0 : ℕ)

/-- Sums over the first `u` rounds (jobs `L-1-v`). -/
def H2cjlJobs.cU (u : ℕ) : ℕ := ∑ v ∈ Finset.range u, J.c (L-1-v)
def H2cjlJobs.bU (u : ℕ) : ℕ := ∑ v ∈ Finset.range u, J.blk O pA w (L-1-v)

/-- The spec words of round `v` (job `jj = L-1-v`). -/
def H2cjlJobs.words (base : ℕ) (v : ℕ) : List ℕ :=
  let jj := L-1-v
  let Pc := bank+width+J.bU O pA L w v
  h2q3cjlWords (base+11*jj) (Pc+J.c jj+6+J.bits w jj+2+J.rank jj*(J.rows jj*J.inner jj+J.inner jj*J.cols jj+J.rows jj*J.cols jj))
    Pc bank (stage-2*J.cU L v) (J.c jj) (J.scale jj^J.d jj) (J.bits w jj) (Pc+J.c jj+6+J.bits w jj) (J.d jj)
    (J.rows jj) (J.inner jj) (J.cols jj) (J.rank jj) (J.e jj) stage

/-- The loop invariant after `u` rounds. -/
structure H2cjlInv (lim : Limits) (s0 : SlSt) (fr lt spc base : ℕ) (u : ℕ) (s : SlSt) : Prop where
  c30 : s.ρ 30 = u
  frame : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 28 → x ≠ 30 → (x < 31 ∨ 59 < x) → s.ρ x = s0.ρ x
  r24 : s.ρ 24 = bank+width+J.bU O pA L w u
  r25 : s.ρ 25 = stage-2*J.cU L u
  r28 : s.ρ 28 = al0+J.cU L u
  rsub : s0.r ⊆ s.r
  mlow : ∀ z < lt, s.μ z = s0.μ z
  words : ∀ v < u, ∀ i < 20, s.μ (spc+20*(L-1-v)+i) = ((J.words O pA L w stage bank width base v).getD i 0 : ℕ)
  lq : ∀ v < u, s.μ (lt+2*(L-1-v)) = (J.qp (L-1-v) : ℤ)
  lo : ∀ v < u, s.μ (lt+2*(L-1-v)+1) = ((al0+J.cU L v : ℕ) : ℤ)
  ops : ∀ v < u, ∀ i < J.c (L-1-v), s.μ (al0+J.cU L v+i) =
    ((bank+width+J.bU O pA L w v+J.c (L-1-v)+6+J.bits w (L-1-v)+J.ob O pA (L-1-v)+J.oi O pO (L-1-v) i : ℕ) : ℤ)
  live : ∀ v < u, (∀ i < 20, ((spc+20*(L-1-v)+i : ℕ) : ℤ) ∈ s.r) ∧ ((lt+2*(L-1-v) : ℕ) : ℤ) ∈ s.r ∧
    ((lt+2*(L-1-v)+1 : ℕ) : ℤ) ∈ s.r ∧ (∀ i < J.c (L-1-v), ((al0+J.cU L v+i : ℕ) : ℤ) ∈ s.r)

end Inv

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): reversed sums
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlSumU_add (f : ℕ → ℕ) (L : ℕ) : ∀ u, u ≤ L →
    ∑ v ∈ Finset.range u, f (L-1-v) + ∑ i ∈ Finset.range (L-u), f i = ∑ i ∈ Finset.range L, f i
  | 0, _ => by simp
  | u+1, h => by
      have ih := h2q3cjlSumU_add f L u (by omega)
      have e : L-u = (L-(u+1))+1 := by omega
      rw [e, Finset.sum_range_succ] at ih
      rw [Finset.sum_range_succ]
      have e2 : L-(u+1) = L-1-u := by omega
      rw [e2] at ih ⊢
      omega

theorem h2q3cjlSumU_le (f : ℕ → ℕ) (L u : ℕ) (h : u ≤ L) :
    ∑ v ∈ Finset.range u, f (L-1-v) ≤ ∑ i ∈ Finset.range L, f i := by
  have := h2q3cjlSumU_add f L u h
  omega

theorem h2q3cjlSumU_succ_le (f : ℕ → ℕ) (L u : ℕ) (h : u < L) :
    ∑ v ∈ Finset.range u, f (L-1-v) + f (L-1-u) ≤ ∑ i ∈ Finset.range L, f i := by
  have := h2q3cjlSumU_le f L (u+1) h
  rw [Finset.sum_range_succ] at this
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the loop step, hypotheses of the round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Step

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {O Tc : ℕ → List ℕ → ℕ} {J : H2cjlJobs}
  {s0 : SlSt} {L ct gt fr lt spc al0 w stage base bank width : ℕ}

theorem h2q3cjlStep_rd (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width)
    {u : ℕ} {s : SlSt} (I : H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base u s)
    {a v : ℕ} (h : Rd lim s0.μ s0.r a v ∧ a < lt) : Rd lim s.μ s.r a v :=
  Rd.mono h.1 (I.mlow a h.2) I.rsub

theorem h2q3cjlStep_A1 (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width)
    {u : ℕ} (hu : u < L) {s : SlSt}
    (I : H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base u s) :
    H2cjlA1Env lim B s L u (L-1-u) gt ct fr (J.e (L-1-u)) (J.d (L-1-u)) (J.c (L-1-u)) (J.qp (L-1-u))
      (J.rp (L-1-u)) (J.rows (L-1-u)) (J.inner (L-1-u)) (J.cols (L-1-u)) (J.rank (L-1-u))
      (J.scale (L-1-u)) := by
  have hj : L-1-u < L := by omega
  have hstage := S.hstage
  have hbig := S.hbig
  have hspc := S.hspc
  have hal0 := S.hal0
  have a1 := S.rg1 _ hj; have a2 := S.rg2 _ hj; have a3 := S.rc1 _ hj; have a4 := S.rc2 _ hj
  have a5 := S.rc3 _ hj; have a6 := S.rm1 _ hj; have a7 := S.rm2 _ hj; have a8 := S.rm3 _ hj
  have a9 := S.rm4 _ hj; have a10 := S.rm5 _ hj
  exact
    { hB := S.hB
      h2 := by rw [I.frame 2 (by omega) (by omega) (by omega) (by omega) (by omega), S.r2]
      h4 := by rw [I.frame 4 (by omega) (by omega) (by omega) (by omega) (by omega), S.r4]
      h7 := by rw [I.frame 7 (by omega) (by omega) (by omega) (by omega) (by omega), S.r7]
      h9 := by rw [I.frame 9 (by omega) (by omega) (by omega) (by omega) (by omega), S.r9]
      h30 := I.c30
      hj := by omega
      rg1 := h2q3cjlStep_rd S I a1, rg2 := h2q3cjlStep_rd S I a2, rc1 := h2q3cjlStep_rd S I a3,
      rc2 := h2q3cjlStep_rd S I a4, rc3 := h2q3cjlStep_rd S I a5, rm1 := h2q3cjlStep_rd S I a6,
      rm2 := h2q3cjlStep_rd S I a7, rm3 := h2q3cjlStep_rd S I a8, rm4 := h2q3cjlStep_rd S I a9,
      rm5 := h2q3cjlStep_rd S I a10
      hbd := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega }

theorem h2q3cjlStep_RE (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width)
    {u : ℕ} (hu : u < L) {s : SlSt}
    (I : H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base u s) :
    H2cjlRE lim P d B pA pO O Tc s (L-1-u) (J.c (L-1-u)) (J.qp (L-1-u)) (J.d (L-1-u)) (J.rows (L-1-u))
      (J.inner (L-1-u)) (J.cols (L-1-u)) (J.rank (L-1-u)) (J.scale (L-1-u)) (J.e (L-1-u)) w stage base bank
      (bank+width+J.bU O pA L w u) (stage-2*J.cU L u) lt spc (al0+J.cU L u) (J.rp (L-1-u))
      (J.span O pA (L-1-u)) (J.ob O pA (L-1-u)) (J.A (L-1-u)) (J.Bf (L-1-u)) (J.oi O pO (L-1-u)) := by
  have hj : L-1-u < L := by omega
  have hstage := S.hstage
  have hbig := S.hbig
  have hHi := S.hHi
  have hroom := S.hroom
  have hspc := S.hspc
  have hal0 := S.hal0
  have hbU : J.bU O pA L w u + J.blk O pA w (L-1-u) ≤ ∑ i ∈ Finset.range L, J.blk O pA w i :=
    h2q3cjlSumU_succ_le (fun i => J.blk O pA w i) L u hu
  have hcU : J.cU L u + J.c (L-1-u) ≤ width := by
    have := h2q3cjlSumU_succ_le (fun i => J.c i) L u hu
    rw [S.hwidth]; exact this
  have hblk : J.blk O pA w (L-1-u) = J.c (L-1-u)+6+J.bits w (L-1-u)+J.span O pA (L-1-u) := rfl
  have hbe : J.bits w (L-1-u) = w-2-Nat.log 2 (J.scale (L-1-u)^J.d (L-1-u)) := rfl
  have hbits : J.bits w (L-1-u) ≤ w := by omega
  have hob := S.hob _ hj
  have hsp := S.hspan _ hj
  have hbj := S.hbj _ hj
  have hrpl := S.hrpl _ hj
  have hbp := S.hbp _ hj
  have hpow := S.hpow _ hj
  have hd := S.hdd _ hj
  have hbd := S.hbj _ hj
  have fr' : ∀ x, x ≠ 24 → x ≠ 25 → x ≠ 28 → x ≠ 30 → (x < 31 ∨ 59 < x) → s.ρ x = s0.ρ x := I.frame
  exact
    { h17 := by rw [fr' 17 (by omega) (by omega) (by omega) (by omega) (by omega), S.r17]
      h21 := by rw [fr' 21 (by omega) (by omega) (by omega) (by omega) (by omega), S.r21]
      h22 := by rw [fr' 22 (by omega) (by omega) (by omega) (by omega) (by omega), S.r22]
      h23 := by rw [fr' 23 (by omega) (by omega) (by omega) (by omega) (by omega), S.r23]
      h24 := I.r24
      h25 := I.r25
      h26 := by rw [fr' 26 (by omega) (by omega) (by omega) (by omega) (by omega), S.r26]
      h27 := by rw [fr' 27 (by omega) (by omega) (by omega) (by omega) (by omega), S.r27]
      h28 := I.r28
      hsc := S.hsc _ hj
      hdd := hd
      hpow := hpow
      hlw := S.hlw _ hj
      hw1 := by omega
      hl3 := S.hl3 _ hj
      hdep := S.hdep
      hcall0 := S.hArena _ hj _ _ 0 (by omega)
      hcall1 := S.hArena _ hj _ _ 1 (by omega)
      hO0 := rfl
      hO1 := rfl
      hspan := hsp
      hrank := S.hrank _ hj
      h2c := by omega
      hrooms := by omega
      hroomt := by omega
      hdisj := by omega
      hbd := by
        have := hpow (J.d (L-1-u)) le_rfl
        refine ⟨?_, ?_, this, ?_, ?_, hbj, ?_, ?_, ?_, ?_⟩
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
        · omega
      hrd := fun i hi => ⟨h2q3cjlStep_rd S I (S.rpA _ hj i hi), h2q3cjlStep_rd S I (S.rpB _ hj i hi)⟩
      hrp := hrpl
      hal := by omega
      hroomo := by omega
      hbdo := by
        refine ⟨?_, hbp, ?_, ?_, hd, ?_, ?_⟩
        · omega
        · omega
        · omega
        · omega
        · intro i hi
          have := S.hoi _ hj i hi
          omega
      hcallO := fun μ r i hi => S.hOidx _ hj μ r i hi
      hOo := fun i hi => rfl
      hb3 := by omega }

end Step

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the loop step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Step2

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {O Tc : ℕ → List ℕ → ℕ} {J : H2cjlJobs}
  {s0 : SlSt} {L ct gt fr lt spc al0 w stage base bank width : ℕ}

/-- The time bound of the round of job `jj`. -/
def H2cjlJobs.rcost (J : H2cjlJobs) (O Tc : ℕ → List ℕ → ℕ) (pA pO : ℕ) (jj : ℕ) : ℕ :=
  20*J.d jj+20*Nat.log 2 (J.scale jj^J.d jj)+400+((600+Tc pA [J.rows jj,J.inner jj,J.cols jj,J.rank jj,J.d jj,0]+
    Tc pA [J.rows jj,J.inner jj,J.cols jj,J.rank jj,J.d jj,1])+
    (((∑ i ∈ Finset.range (J.c jj), (Tc pO [J.rows jj,J.cols jj,J.d jj,J.A jj i,J.Bf jj i]+40))+10)+100))

theorem h2q3cjlCU_succ (L u : ℕ) : J.cU L (u+1) = J.cU L u + J.c (L-1-u) := by
  unfold H2cjlJobs.cU; rw [Finset.sum_range_succ]

theorem h2q3cjlBU_succ (L u : ℕ) : J.bU O pA L w (u+1) = J.bU O pA L w u + J.blk O pA w (L-1-u) := by
  unfold H2cjlJobs.bU; rw [Finset.sum_range_succ]

theorem h2q3cjlCU_mono (L : ℕ) {v u : ℕ} (h : v ≤ u) : J.cU L v ≤ J.cU L u := by
  unfold H2cjlJobs.cU
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem h2q3cjlStep_iends (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width)
    {u : ℕ} (hu : u < L) {s : SlSt}
    (I : H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base u s) :
    IEnds lim P d (h2q3cjlRound pA pO) s.σ s.r (J.rcost O Tc pA pO (L-1-u))
      fun σ' r' => ∃ s7 : SlSt, σ' = s7.σ ∧ r' = s7.r ∧ s7.ρ 30 = u ∧
        H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base (u+1)
          { s7 with ρ := Function.update s7.ρ 30 (u+1) } := by
  have hj : L-1-u < L := by omega
  have E := h2q3cjlStep_A1 S hu I
  have R := h2q3cjlStep_RE S hu I
  have h := h2q3cjlRound_iends (pA := pA) (pO := pO) O Tc E R
  refine h.mono (le_of_eq rfl) ?_
  rintro σ' r' ⟨s7, rfl, rfl, rsub, regs, r24, r25, r28, wd, lq, lo, op, fm, c1, c2, c3, c4⟩
  have hspc := S.hspc
  have hal0 := S.hal0
  have hcs := h2q3cjlCU_succ (J := J) L u
  have hbs := h2q3cjlBU_succ (J := J) (O := O) (pA := pA) (w := w) L u
  have hblk : J.blk O pA w (L-1-u) = J.c (L-1-u)+6+(w-2-Nat.log 2 (J.scale (L-1-u)^J.d (L-1-u)))+
    J.span O pA (L-1-u) := rfl
  refine ⟨s7, rfl, rfl, ?_, ?_⟩
  · rw [regs 30 (by omega) (by omega) (by omega) (by omega)]; exact I.c30
  refine
    { c30 := by simp
      frame := fun x h1 h2 h3 h4 h5 => by
        simp only [Function.update_apply, if_neg h4]
        rw [regs x h1 h2 h3 h5]; exact I.frame x h1 h2 h3 h4 h5
      r24 := by simp; rw [r24, hbs, hblk]; omega
      r25 := by simp; rw [r25, hcs]; omega
      r28 := by simp; rw [r28, hcs]; omega
      rsub := fun z hz => rsub (I.rsub hz)
      mlow := fun z hz => by
        simp
        rw [fm z (by omega) (by omega) (by omega) (by omega), I.mlow z hz]
      words := ?_, lq := ?_, lo := ?_, ops := ?_, live := ?_ }
  · intro v hv i hi
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [fm _ (by omega) (by omega) (by omega) (by omega)]; exact I.words v hv i hi
    · exact wd i hi
  · intro v hv
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [fm _ (by omega) (by omega) (by omega) (by omega)]; exact I.lq v hv
    · exact lq
  · intro v hv
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · rw [fm _ (by omega) (by omega) (by omega) (by omega)]; exact I.lo v hv
    · exact lo
  · intro v hv i hi
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · have m1 := h2q3cjlCU_mono (J := J) L (show v+1 ≤ u by omega)
      have m2 := h2q3cjlCU_succ (J := J) L v
      rw [fm _ (by omega) (by omega) (by omega) (by omega)]; exact I.ops v hv i hi
    · exact op i hi
  · intro v hv
    simp only
    rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := I.live v hv
      exact ⟨fun i hi => rsub (a1 i hi), rsub a2, rsub a3, fun i hi => rsub (a4 i hi)⟩
    · exact ⟨c1, c2, c3, c4⟩

end Step2

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the main loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Loop

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {O Tc : ℕ → List ℕ → ℕ} {J : H2cjlJobs}
  {s0 : SlSt} {L ct gt fr lt spc al0 w stage base bank width : ℕ}

theorem h2q3cjlLoop_start (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width) :
    H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base 0
      { s0 with ρ := Function.update s0.ρ 30 0 } :=
  { c30 := by simp
    frame := fun x h1 h2 h3 h4 h5 => by simp [Function.update_apply, h4]
    r24 := by simp [H2cjlJobs.bU, S.r24]
    r25 := by simp [H2cjlJobs.cU, S.r25]
    r28 := by simp [H2cjlJobs.cU, S.r28]
    rsub := fun z hz => hz
    mlow := fun z hz => rfl
    words := fun v hv => absurd hv (by omega)
    lq := fun v hv => absurd hv (by omega)
    lo := fun v hv => absurd hv (by omega)
    ops := fun v hv => absurd hv (by omega)
    live := fun v hv => absurd hv (by omega) }

theorem h2q3cjlLoop_iends (S : H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width) :
    IEnds lim P d (Stmt.for 30 (v 7) (h2q3cjlRound pA pO)) s0.σ s0.r
      ((∑ u ∈ Finset.range L, ((v 7 : Expr).cost+J.rcost O Tc pA pO (L-1-u)+7))+(v 7 : Expr).cost+5)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ r' = s.r ∧
        H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base L s := by
  have hbig := S.hbig
  refine IEnds.forVar (lim := lim) (P := P) (d := d) (i := 30) (hi := v 7)
    (fun j σ r => ∃ s : SlSt, σ = s.σ ∧ r = s.r ∧ H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base j s)
    L (fun u => J.rcost O Tc pA pO (L-1-u)) ?_ ?_ ?_ ?_ ?_ le_rfl
  · refine ⟨{ s0 with ρ := Function.update s0.ρ 30 0 }, ?_, rfl, h2q3cjlLoop_start S⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 30 0).symm ▸ rfl
  · rintro u σ r hu hc ⟨s, rfl, rfl, I⟩
    have := h2q3cjlStep_iends S hu I
    refine this.mono le_rfl ?_
    rintro σ' r' ⟨s7, rfl, rfl, c7, I'⟩
    refine ⟨c7 ▸ by simp [SlSt.σ], { s7 with ρ := Function.update s7.ρ 30 (u+1) }, ?_, rfl, I'⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    funext y
    by_cases hy : y = 30 <;> simp [Function.update_apply, hy]
  · rintro σ r hc ⟨s, rfl, rfl, I⟩
    exact ⟨s, rfl, rfl, I⟩
  · rintro j σ r hj hc ⟨s, rfl, rfl, I⟩
    have h7 : s.ρ 7 = L := by
      rw [I.frame 7 (by omega) (by omega) (by omega) (by omega) (by omega), S.r7]
    have := slEsr (r := s.r) (lim := lim) (σ := s.σ) (ρ := s.ρ) (B := B) (fun x => rfl) S.hB (v 7) trivial
    simp only [slEv, h7] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  · exact le_trans (by exact_mod_cast (by omega : L ≤ B)) S.hB

end Loop

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the prologue
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The state after the prologue. -/
def H2cjlProPost (s : SlSt) (W r ra ct zt rr L jp gt n fr wd : ℕ) (tiles : List SelectorArenaMenuAction)
    (s0 : SlSt) : Prop :=
  s0.ρ 1 = r ∧ s0.ρ 2 = fr ∧ s0.ρ 3 = ra ∧ s0.ρ 4 = ct ∧ s0.ρ 5 = zt ∧ s0.ρ 6 = rr ∧ s0.ρ 7 = L ∧
  s0.ρ 8 = jp ∧ s0.ρ 9 = gt ∧ s0.ρ 14 = n ∧ s0.ρ 17 = W*(Nat.log 2 n+2) ∧ s0.ρ 18 = wd ∧
  s0.ρ 21 = 128+2*wd ∧ s0.ρ 22 = 128+3*wd ∧ s0.ρ 23 = 128+3*wd+11*L ∧ s0.ρ 24 = 128+4*wd+11*L ∧
  s0.ρ 25 = 128+2*wd ∧ s0.ρ 26 = fr+5*tiles.length ∧ s0.ρ 27 = fr+5*tiles.length+2*L ∧
  s0.ρ 28 = fr+5*tiles.length+22*L ∧ s0.ρ 29 = fr+5*tiles.length+22*L+wd ∧
  (∀ z, s0.μ z = if fr ≤ z ∧ z < fr+5*tiles.length then ((h2q3cjlMenuWord tiles (z-fr) : ℕ) : ℤ) else s.μ z) ∧
  (∀ z, z ∈ s0.r ↔ z ∈ s.r ∨ ∃ m < 5*tiles.length, z = ((fr+m : ℕ) : ℤ))

theorem h2q3cjlPro_iends {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) {s : SlSt}
    {W r ra ct zt rr L jp gt ro rd da ctx n fr wd : ℕ} {tiles : List SelectorArenaMenuAction} {c : ℕ → ℕ}
    (E1 : H2cjlPro1Env lim B s r ra ct zt rr L jp gt ro rd da ctx n)
    (h2 : s.ρ 2 = fr) (hn1 : 1 ≤ n) (hlw : ((2*n+2 : ℕ) : ℤ) ≤ lim.word)
    (hW : Nat.log 2 n+2 ≤ B ∧ W ≤ B ∧ W*(Nat.log 2 n+2) ≤ B)
    (hm1 : fr+5*tiles.length ≤ lim.space) (hm2 : fr+5*tiles.length ≤ B)
    (hlits : ∀ t ∈ tiles, t.rows ≤ B ∧ t.inner ≤ B ∧ t.cols ≤ B ∧ t.rank ≤ B ∧ t.formula.scale.toNat ≤ B)
    (hct : ∀ i < L, Rd lim s.μ s.r (ct+3*i) (c i)) (hctf : ct+3*L ≤ fr)
    (hwd : wd = ∑ i ∈ Finset.range L, c i) (hwB : wd ≤ B) (hLB : L ≤ B) (h4B : 4 ≤ B)
    (hp3 : 128+4*wd+11*L ≤ B ∧ fr+5*tiles.length+22*L+wd ≤ B)
    (R : Stmt) (T2 : ℕ) (Q : State → Set ℤ → Prop)
    (hR : ∀ s0 : SlSt, H2cjlProPost s W r ra ct zt rr L jp gt n fr wd tiles s0 → IEnds lim P d R s0.σ s0.r T2 Q) :
    IEnds lim P d (slStmt h2q3cjlPro1 ;; h2q3cjlLog 15 16 14 ;; slStmt (h2q3cjlPro2 W) ;;
        slStmt (h2q3cjlMenu tiles 0) ;; .set 18 (k 0) ;; h2q3cjlWid ;; slStmt (h2q3cjlPro3 tiles.length) ;; R)
      s.σ s.r (700+20*Nat.log 2 n+100*tiles.length+60*L+T2) Q := by
  have hB := E1.hB
  obtain ⟨m1, r1, f1, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩ := h2q3cjlPro1_post O E1
  set s1 := slRun O h2q3cjlPro1 s with hs1
  have i1 := (slIEnds (P := P) (d := d) O Tc hB h2q3cjlPro1 s (h2q3cjlPro1_ok O Tc E1)).mono
    (h2q3cjlPro1_cost O Tc s) (fun _ _ h => h)
  refine IEnds.seq 200 i1 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  -- the log loop
  have i2 := h2q3cjlLog_iends (lim := lim) (P := P) (d := d) s1 (pw := 15) (lg := 16) (t := 14) (N := n)
    (by norm_num) (by norm_num) (by norm_num) p14 hn1 hlw
  refine IEnds.seq (20*Nat.log 2 n+60) i2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s2 := h2q3cjlLogSt s1 15 16 n with hs2
  have q16 : s2.ρ 16 = Nat.log 2 n := by simp [hs2, h2q3cjlLogSt]
  have q2 : s2.ρ 2 = fr := by
    simp [hs2, h2q3cjlLogSt, Function.update_apply, f1 2 (by omega), h2]
  -- Pro2
  obtain ⟨u1, u2, u3, u4⟩ := h2q3cjlPro2_post O s2 (W := W) q16
  have c3 : slCost O Tc (h2q3cjlPro2 W) s2 ≤ 20 := by simp [h2q3cjlPro2, slCost, Sl.cost, Expr.cost]
  have i3 := (slIEnds (P := P) (d := d) O Tc hB (h2q3cjlPro2 W) s2
    (h2q3cjlPro2_ok O Tc s2 hB q16 hW.1 hW.2.1 hW.2.2)).mono c3 (fun _ _ h => h)
  refine IEnds.seq 20 i3 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s3 := slRun O (h2q3cjlPro2 W) s2 with hs3
  have q32 : s3.ρ 2 = fr := by rw [u4 2 (by omega), q2]
  -- the menu
  obtain ⟨k1, k2, k3, k4⟩ := h2q3cjlMenu_run (lim := lim) (P := P) (d := d) (B := B) O Tc tiles 0 s3
    (by rw [q32]; omega) (by rw [q32]; omega) hlits
  have i4 := (slIEnds (P := P) (d := d) O Tc hB _ s3 k1).mono
    (h2q3cjlMenu_cost O Tc tiles 0 s3) (fun _ _ h => h)
  refine IEnds.seq (100*tiles.length) i4 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s4 := slRun O (h2q3cjlMenu tiles 0) s3 with hs4
  have s3m : s3.μ = s.μ := by rw [u1]; exact m1
  have s3r : s3.r = s.r := by rw [u2]; exact r1
  have s3ρ : ∀ x, x ≠ 15 → x ≠ 16 → x ≠ 17 → s3.ρ x = s1.ρ x := by
    intro x h1 h2 h3
    rw [u4 x h3]; simp [hs2, h2q3cjlLogSt, Function.update_apply, h1, h2]
  -- set 18 := 0
  have ok5 : (Sl.set 18 (k 0)).ok O Tc lim P d B s4 := by
    simp [Sl.ok, slRok]
  have i5 := Sl.iends (P := P) (d := d) O Tc hB (Sl.set 18 (k 0)) s4 ok5
  have i5' : IEnds lim P d (.set 18 (k 0)) s4.σ s4.r 5 _ :=
    i5.mono (by simp [Sl.cost, Expr.cost]) (fun _ _ h => h)
  refine IEnds.seq 5 i5' ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  set s5 := Sl.step O (Sl.set 18 (k 0)) s4 with hs5
  have s5m : s5.μ = s4.μ := rfl
  have s5r : s5.r = s4.r := rfl
  have s5ρ : ∀ x, x ≠ 18 → s5.ρ x = s4.ρ x := by
    intro x hx; simp [hs5, Sl.step, Function.update_apply, hx]
  have s4ρ : s4.ρ = s3.ρ := k2
  have s4m : ∀ z, z < fr → s4.μ z = s.μ z := by
    intro z hz
    rw [k3 z, if_neg (by rw [q32]; omega), s3m]
  have s4rs : ∀ z, z ∈ s.r → z ∈ s4.r := by
    intro z hz; rw [k4 z, s3r]; exact Or.inl hz
  have h5_4 : s5.ρ 4 = ct := by rw [s5ρ 4 (by omega), s4ρ, s3ρ 4 (by omega) (by omega) (by omega)]; exact p4
  have h5_7 : s5.ρ 7 = L := by rw [s5ρ 7 (by omega), s4ρ, s3ρ 7 (by omega) (by omega) (by omega)]; exact p7
  have h5_18 : s5.ρ 18 = 0 := by simp [hs5, Sl.step, slEv]
  have hcf : ∀ i < L, ct+3*i < fr := fun i hi => by omega
  have hrd5 : ∀ i < L, Rd lim s5.μ s5.r (ct+3*i) (c i) := fun i hi => by
    have := hct i hi
    exact ⟨this.1, by rw [s5r]; exact s4rs _ this.2.1, by rw [s5m, s4m _ (hcf i hi)]; exact this.2.2⟩
  have hsum : ∀ j ≤ L, ∑ i ∈ Finset.range j, c i ≤ B ∧ ∀ i < L, c i ≤ B := fun j hj => by
    refine ⟨le_trans (by rw [hwd]; exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)) hwB, fun i hi => ?_⟩
    refine le_trans ?_ hwB
    rw [hwd]
    exact Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  have i6 := h2q3cjlWid_iends (lim := lim) (P := P) (d := d) (B := B) O Tc (s := s5) (L := L) (ct := ct)
    (c := c) hB h5_4 h5_7 h5_18 hrd5 ⟨by omega, by rw [← hwd]; exact hwB, h4B, hLB⟩ hsum
  refine IEnds.seq (60*L+30) i6 ?_ (by omega)
  rintro σ' r' ⟨s6, rfl, rfl, w1, w2, w3, w4⟩
  have hw6 : s6.ρ 18 = wd := by rw [w3, hwd]
  have g6 : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → s6.ρ x = s5.ρ x := w4
  have r6_2 : s6.ρ 2 = fr := by rw [g6 2 (by omega) (by omega) (by omega), s5ρ 2 (by omega), s4ρ]; exact q32
  have h6_7 : s6.ρ 7 = L := by rw [g6 7 (by omega) (by omega) (by omega), h5_7]
  have ok7 := h2q3cjlPro3_ok (P := P) (d := d) (B := B) O Tc s6 hB r6_2 h6_7 hw6 hp3.1 hp3.2
  have i7 := (slIEnds (P := P) (d := d) O Tc hB _ s6 ok7).mono (h2q3cjlPro3_cost O Tc s6 tiles.length)
    (fun _ _ h => h)
  refine IEnds.seq 200 i7 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12⟩ := h2q3cjlPro3_post O s6 (len := tiles.length) r6_2 h6_7 hw6
  set s7 := slRun O (h2q3cjlPro3 tiles.length) s6 with hs7
  have hch : ∀ x, x < 15 → s7.ρ x = s1.ρ x := fun x hx => by
    rw [t12 x (by omega), g6 x (by omega) (by omega) (by omega), s5ρ x (by omega), s4ρ,
      s3ρ x (by omega) (by omega) (by omega)]
  refine (hR s7 ?_).mono (by omega) (fun _ _ h => h)
  have e17 : s7.ρ 17 = W*(Nat.log 2 n+2) := by
    rw [t12 17 (by omega), g6 17 (by omega) (by omega) (by omega), s5ρ 17 (by omega), s4ρ, u3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e17, ?_, t3, t4, t5, t6, t7, t8, t9, t10, t11, ?_, ?_⟩
  · rw [hch 1 (by omega), f1 1 (by omega), E1.h1]
  · rw [t12 2 (by omega), r6_2]
  · rw [hch 3 (by omega), p3]
  · rw [hch 4 (by omega), p4]
  · rw [hch 5 (by omega), p5]
  · rw [hch 6 (by omega), p6]
  · rw [hch 7 (by omega), p7]
  · rw [hch 8 (by omega), p8]
  · rw [hch 9 (by omega), p9]
  · rw [hch 14 (by omega), p14]
  · rw [t12 18 (by omega), hw6]
  · intro z
    rw [t1, w1, s5m, k3 z, q32, s3m]
    simp
  · intro z
    rw [t2, w2, s5r, k4 z, s3r, q32]
    simp


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the epilogue (the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The twelve words of the record. -/
def h2q3cjlRecWords (rec rr jp lt zt spc w L base hi stage wd : ℕ) : List ℕ :=
  [rec+12, rr, jp, lt, zt, spc, w, L, base, hi, stage, wd]

theorem h2q3cjlEpi_ok {lim : Limits} {P : Program} {d B : ℕ} (O Tc : ℕ → List ℕ → ℕ) (s : SlSt)
    {rec : ℕ} (hB : (B : ℤ) ≤ lim.word) (h29 : s.ρ 29 = rec) (hs : rec+12 ≤ lim.space)
    (hb : rec+12 ≤ B) : slOk O Tc lim P d B h2q3cjlEpi s := by
  simp [h2q3cjlEpi, slOk, Sl.ok, Sl.step, slRok, slEv, h29, Function.update_apply]
  repeat' constructor
  all_goals omega

theorem h2q3cjlEpi_post (O : ℕ → List ℕ → ℕ) (s : SlSt) {rec rr jp lt zt spc w L base hi stage wd : ℕ}
    (h29 : s.ρ 29 = rec) (h6 : s.ρ 6 = rr) (h8 : s.ρ 8 = jp) (h26 : s.ρ 26 = lt) (h5 : s.ρ 5 = zt)
    (h27 : s.ρ 27 = spc) (h17 : s.ρ 17 = w) (h7 : s.ρ 7 = L) (h22 : s.ρ 22 = base) (h24 : s.ρ 24 = hi)
    (h21 : s.ρ 21 = stage) (h18 : s.ρ 18 = wd) :
    let s' := slRun O h2q3cjlEpi s
    s'.ρ 0 = rec ∧
    (∀ i < 12, s'.μ (rec+i) = ((h2q3cjlRecWords rec rr jp lt zt spc w L base hi stage wd).getD i 0 : ℕ)) ∧
    (∀ z, (z < rec ∨ rec+12 ≤ z) → s'.μ z = s.μ z) ∧
    (∀ z, z ∈ s'.r ↔ z ∈ s.r ∨ ∃ i < 12, z = ((rec+i : ℕ) : ℤ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h2q3cjlEpi, slRun, Sl.step, slEv, h29, Function.update_apply]
  · intro i hi
    interval_cases i <;>
      simp [h2q3cjlEpi, h2q3cjlRecWords, slRun, Sl.step, slEv, h29, h6, h8, h26, h5, h27, h17, h7, h22,
        h24, h21, h18, Function.update_apply]
  · intro z hz
    have : ∀ i, i < 12 → z ≠ rec+i := fun i hi => by omega
    simp [h2q3cjlEpi, slRun, Sl.step, slEv, h29, h6, h8, h26, h5, h27, h17, h7, h22,
        h24, h21, h18, Function.update_apply]
    have h : z ≠ rec ∧ z ≠ rec+1 ∧ z ≠ rec+2 ∧ z ≠ rec+3 ∧ z ≠ rec+4 ∧ z ≠ rec+5 ∧ z ≠ rec+6 ∧ z ≠ rec+7 ∧ z ≠ rec+8 ∧ z ≠ rec+9 ∧ z ≠ rec+10 ∧ z ≠ rec+11 := by omega
    simp [h]
  · intro z
    simp [h2q3cjlEpi, slRun, Sl.step, slEv, h29]
    constructor
    · rintro (h | h | h | h | h | h | h | h | h | h | h | h | h)
      · exact Or.inr ⟨11, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨10, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨9, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨8, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨7, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨6, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨5, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨4, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨3, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨2, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨1, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inr ⟨0, by norm_num, by rw [h]; push_cast; ring⟩
      · exact Or.inl h
    · rintro (h | ⟨m, hm, h⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))))))
      · subst h; interval_cases m <;> simp <;> omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the static data from the prologue's state
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory facts of the plan (cells below `fr`, the menu's shape numbers). -/
structure H2cjlPreMem (lim : Limits) (mem : ℕ → ℤ) (live : Set ℤ) (J : H2cjlJobs) (L ct gt fr : ℕ)
    (tiles : List SelectorArenaMenuAction) : Prop where
  rg1 : ∀ jj < L, Rd lim mem live (gt+4*jj) (J.e jj) ∧ gt+4*jj < fr
  rg2 : ∀ jj < L, Rd lim mem live (gt+4*jj+1) (J.d jj) ∧ gt+4*jj+1 < fr
  rc1 : ∀ jj < L, Rd lim mem live (ct+3*jj) (J.c jj) ∧ ct+3*jj < fr
  rc2 : ∀ jj < L, Rd lim mem live (ct+3*jj+1) (J.qp jj) ∧ ct+3*jj+1 < fr
  rc3 : ∀ jj < L, Rd lim mem live (ct+3*jj+2) (J.rp jj) ∧ ct+3*jj+2 < fr
  rpA : ∀ jj < L, ∀ i < J.c jj, Rd lim mem live (J.rp jj+2*i) (J.A jj i) ∧ J.rp jj+2*i < fr
  rpB : ∀ jj < L, ∀ i < J.c jj, Rd lim mem live (J.rp jj+2*i+1) (J.Bf jj i) ∧ J.rp jj+2*i+1 < fr
  hE : ∀ jj < L, J.e jj < tiles.length
  m1 : ∀ jj < L, J.rows jj = h2q3cjlMenuWord tiles (5*J.e jj)
  m2 : ∀ jj < L, J.inner jj = h2q3cjlMenuWord tiles (5*J.e jj+1)
  m3 : ∀ jj < L, J.cols jj = h2q3cjlMenuWord tiles (5*J.e jj+2)
  m4 : ∀ jj < L, J.rank jj = h2q3cjlMenuWord tiles (5*J.e jj+3)
  m5 : ∀ jj < L, J.scale jj = h2q3cjlMenuWord tiles (5*J.e jj+4)

section Stat

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {O Tc : ℕ → List ℕ → ℕ} {J : H2cjlJobs}
  {s s0 : SlSt} {W r ra ct zt rr L jp gt n fr wd lt spc al0 w stage base bank width : ℕ}
  {tiles : List SelectorArenaMenuAction} {mem : ℕ → ℤ} {live : Set ℤ}

theorem h2q3cjlStat_of (N : H2cjlNum lim P d B pA pO O Tc J L lt spc al0 w stage base bank width)
    (hp : H2cjlProPost s W r ra ct zt rr L jp gt n fr wd tiles s0) (hw : w = W*(Nat.log 2 n+2))
    (hlt : lt = fr+5*tiles.length) (hwd : width = wd) (hsm : s.μ = mem) (hsr : s.r = live)
    (PM : H2cjlPreMem lim mem live J L ct gt fr tiles) (hm1 : fr+5*tiles.length ≤ lim.space) :
    H2cjlStat lim P d B pA pO O Tc J s0 L ct gt fr lt spc al0 w stage base bank width := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p14, p17, p18, p21, p22, p23, p24, p25, p26, p27, p28, p29, pμ, pr⟩ := hp
  have tr : ∀ {a v : ℕ}, Rd lim mem live a v ∧ a < fr → Rd lim s0.μ s0.r a v ∧ a < lt := by
    intro a v ⟨h, ha⟩
    refine ⟨⟨h.1, ?_, ?_⟩, by omega⟩
    · rw [pr]; exact Or.inl (by rw [hsr]; exact h.2.1)
    · rw [pμ, if_neg (by omega), hsm]; exact h.2.2
  have tm : ∀ jj < L, ∀ q < 5, ∀ v, h2q3cjlMenuWord tiles (5*J.e jj+q) = v →
      Rd lim s0.μ s0.r (fr+5*J.e jj+q) v ∧ fr+5*J.e jj+q < lt := by
    intro jj hjj q hq v hv
    have he := PM.hE jj hjj
    refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
    · rw [pr]; exact Or.inr ⟨5*J.e jj+q, by omega, by push_cast; ring⟩
    · rw [pμ, if_pos (by omega)]
      have : fr+5*J.e jj+q-fr = 5*J.e jj+q := by omega
      rw [this, hv]
  exact
    { toH2cjlNum := N
      r2 := p2, r4 := p4, r7 := p7, r9 := p9
      r17 := by rw [p17, hw]
      r21 := by rw [p21, N.hstage, hwd]
      r22 := by rw [p22, N.hbase, N.hstage, hwd]; omega
      r23 := by rw [p23, N.hbank, N.hbase, N.hstage, hwd]; omega
      r24 := by rw [p24, N.hbank, N.hbase, N.hstage, hwd]; omega
      r25 := by rw [p25, N.hstage, hwd]
      r26 := by rw [p26, hlt]
      r27 := by rw [p27, N.hspc, hlt]
      r28 := by rw [p28, N.hal0, N.hspc, hlt]; omega
      rg1 := fun jj hj => tr (PM.rg1 jj hj)
      rg2 := fun jj hj => tr (PM.rg2 jj hj)
      rc1 := fun jj hj => tr (PM.rc1 jj hj)
      rc2 := fun jj hj => tr (PM.rc2 jj hj)
      rc3 := fun jj hj => tr (PM.rc3 jj hj)
      rm1 := fun jj hj => by simpa using tm jj hj 0 (by norm_num) _ (PM.m1 jj hj).symm
      rm2 := fun jj hj => tm jj hj 1 (by norm_num) _ (PM.m2 jj hj).symm
      rm3 := fun jj hj => tm jj hj 2 (by norm_num) _ (PM.m3 jj hj).symm
      rm4 := fun jj hj => tm jj hj 3 (by norm_num) _ (PM.m4 jj hj).symm
      rm5 := fun jj hj => tm jj hj 4 (by norm_num) _ (PM.m5 jj hj).symm
      rpA := fun jj hj i hi => tr (PM.rpA jj hj i hi)
      rpB := fun jj hj i hi => tr (PM.rpB jj hj i hi) }

end Stat

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the whole program
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlEpi_cost (O Tc : ℕ → List ℕ → ℕ) (s : SlSt) : slCost O Tc h2q3cjlEpi s ≤ 300 := by
  simp [h2q3cjlEpi, slCost, Sl.cost, Expr.cost]

/-- The initial configuration as a straight-line state. -/
def h2q3cjlInit (b r fr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : SlSt :=
  ⟨fun x => [b,r,fr].getD x 0, mem, live⟩

theorem h2q3cjlInit_σ (b r fr : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) :
    (h2q3cjlInit b r fr mem live).σ = ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ := by
  simp only [h2q3cjlInit, SlSt.σ, State.mk.injEq, and_true]
  funext x
  match x with
  | 0 => simp [frame]
  | 1 => simp [frame]
  | 2 => simp [frame]
  | x+3 => simp [frame]

section Body

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {O Tc : ℕ → List ℕ → ℕ} {J : H2cjlJobs}

theorem h2q3cjlBody_iends {W b r fr ra ct zt rr L jp gt ro rd da ctx n wd lt spc al0 w stage base bank width : ℕ}
    {Mn : H2MMenu} {mem : ℕ → ℤ} {live : Set ℤ}
    (N : H2cjlNum lim P d B pA pO O Tc J L lt spc al0 w stage base bank width)
    (PM : H2cjlPreMem lim mem live J L ct gt fr Mn.tiles)
    (E1 : H2cjlPro1Env lim B (h2q3cjlInit b r fr mem live) r ra ct zt rr L jp gt ro rd da ctx n)
    (hn1 : 1 ≤ n) (hlw : ((2*n+2 : ℕ) : ℤ) ≤ lim.word)
    (hW : Nat.log 2 n+2 ≤ B ∧ W ≤ B ∧ W*(Nat.log 2 n+2) ≤ B)
    (hm1 : fr+5*Mn.tiles.length ≤ lim.space) (hm2 : fr+5*Mn.tiles.length ≤ B)
    (hlits : ∀ t ∈ Mn.tiles, t.rows ≤ B ∧ t.inner ≤ B ∧ t.cols ≤ B ∧ t.rank ≤ B ∧ t.formula.scale.toNat ≤ B)
    (hctf : ct+3*L ≤ fr) (hwd : wd = ∑ i ∈ Finset.range L, J.c i) (hwB : wd ≤ B) (hLB : L ≤ B)
    (h4B : 4 ≤ B) (hp3 : 128+4*wd+11*L ≤ B ∧ fr+5*Mn.tiles.length+22*L+wd ≤ B)
    (hw : w = W*(Nat.log 2 n+2)) (hlt : lt = fr+5*Mn.tiles.length) (hwdw : width = wd)
    (hrec1 : fr+5*Mn.tiles.length+22*L+wd+12 ≤ lim.space) (hrec2 : fr+5*Mn.tiles.length+22*L+wd+12 ≤ B)
    (h2 : fr = (h2q3cjlInit b r fr mem live).ρ 2) :
    IEnds lim P d (h2q3cjlBody W Mn pA pO) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (700+20*Nat.log 2 n+100*Mn.tiles.length+60*L+
        (((∑ u ∈ Finset.range L, ((v 7 : Expr).cost+J.rcost O Tc pA pO (L-1-u)+7))+(v 7 : Expr).cost+5)+300))
      fun σ' r' => ∃ s0 sL : SlSt,
        H2cjlProPost (h2q3cjlInit b r fr mem live) W r ra ct zt rr L jp gt n fr wd Mn.tiles s0 ∧
        H2cjlInv J O pA pO L w stage bank width al0 lim s0 fr lt spc base L sL ∧
        σ' = (slRun O h2q3cjlEpi sL).σ ∧ r' = (slRun O h2q3cjlEpi sL).r := by
  rw [← h2q3cjlInit_σ b r fr mem live]
  have hB := N.hB
  unfold h2q3cjlBody
  refine h2q3cjlPro_iends (lim := lim) (P := P) (d := d) (B := B) O Tc (c := J.c) E1 h2.symm hn1 hlw hW hm1 hm2
    hlits (fun i hi => (PM.rc1 i hi).1) hctf hwd hwB hLB h4B hp3 _ _ _ ?_
  intro s0 hp
  have S := h2q3cjlStat_of N hp hw hlt hwdw rfl rfl PM hm1
  have iL := h2q3cjlLoop_iends S
  refine IEnds.seq _ iL ?_ (by omega)
  rintro σ' r' ⟨sL, rfl, rfl, I⟩
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p14, p17, p18, p21, p22, p23, p24, p25, p26, p27, p28, p29, pμ, pr⟩ := hp
  have fr' := I.frame
  have o29 : sL.ρ 29 = fr+5*Mn.tiles.length+22*L+wd := by
    rw [fr' 29 (by omega) (by omega) (by omega) (by omega) (by omega), p29]
  have ok := h2q3cjlEpi_ok (P := P) (d := d) (B := B) O Tc sL hB o29 hrec1 hrec2
  have i3 := (slIEnds (P := P) (d := d) O Tc hB _ sL ok).mono (h2q3cjlEpi_cost O Tc sL) (fun _ _ h => h)
  refine (i3.mono (by omega) ?_)
  rintro σ' r' ⟨rfl, rfl⟩
  exact ⟨s0, sL, ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p14, p17, p18, p21, p22, p23, p24, p25, p26, p27, p28, p29, pμ, pr⟩, I, rfl, rfl⟩

end Body

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the bridge, the job numbers of a plan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The job numbers of the shape list `S` (the pointers are read from `mem`). -/
def h2q3cjlJOf (M : H2MMenu) (S : List H2Q3CJShape) (mem : ℕ → ℤ) (ct : ℕ) : H2cjlJobs where
  e jj := (S.getD jj ⟨0,0,0⟩).e
  d jj := (S.getD jj ⟨0,0,0⟩).d
  c jj := (S.getD jj ⟨0,0,0⟩).c
  qp jj := (mem (ct+3*jj+1)).toNat
  rp jj := (mem (ct+3*jj+2)).toNat
  rows jj := h2q3cjRows M (S.getD jj ⟨0,0,0⟩).e
  inner jj := h2q3cjInner M (S.getD jj ⟨0,0,0⟩).e
  cols jj := h2q3cjCols M (S.getD jj ⟨0,0,0⟩).e
  rank jj := h2q3cjRank M (S.getD jj ⟨0,0,0⟩).e
  scale jj := h2q3cjScale M (S.getD jj ⟨0,0,0⟩).e
  A jj i := (mem ((mem (ct+3*jj+2)).toNat+2*i)).toNat
  Bf jj i := (mem ((mem (ct+3*jj+2)).toNat+2*i+1)).toNat

section Br

variable (M : H2MMenu) (S : List H2Q3CJShape) (mem : ℕ → ℤ) (ct pA pO w : ℕ)

theorem h2q3cjlO_pA (hne : pA ≠ pO) (vals : List ℕ) : h2q3cjlO pA pO pA vals = h2q3cjlArenaF vals := by
  simp [h2q3cjlO]

theorem h2q3cjlO_pO (hne : pA ≠ pO) (vals : List ℕ) :
    h2q3cjlO pA pO pO vals = h2q3cjOIdx (vals.getD 0 0) (vals.getD 1 0) (vals.getD 2 0) (vals.getD 3 0) (vals.getD 4 0) := by
  simp [h2q3cjlO, hne.symm]

theorem h2q3cjlJOf_span (hne : pA ≠ pO) (jj : ℕ) :
    (h2q3cjlJOf M S mem ct).span (h2q3cjlO pA pO) pA jj =
      h2q3cjSpan M (S.getD jj ⟨0,0,0⟩).e (S.getD jj ⟨0,0,0⟩).d := by
  simp [H2cjlJobs.span, h2q3cjlJOf, h2q3cjlO_pA pA pO hne, h2q3cjlArenaF, h2q3cjSpan, h2q3cjArena]

theorem h2q3cjlJOf_ob (hne : pA ≠ pO) (jj : ℕ) :
    (h2q3cjlJOf M S mem ct).ob (h2q3cjlO pA pO) pA jj =
      (h2q3cjArena M 0 (S.getD jj ⟨0,0,0⟩).e (S.getD jj ⟨0,0,0⟩).d).outputWork +
        selectorTraceOffset (h2q3cjRows M (S.getD jj ⟨0,0,0⟩).e*h2q3cjCols M (S.getD jj ⟨0,0,0⟩).e)
          (h2q3cjRank M (S.getD jj ⟨0,0,0⟩).e) (S.getD jj ⟨0,0,0⟩).d := by
  simp [H2cjlJobs.ob, h2q3cjlJOf, h2q3cjlO_pA pA pO hne, h2q3cjlArenaF, h2q3cjArena]

theorem h2q3cjlJOf_oi (hne : pA ≠ pO) (jj i : ℕ) :
    (h2q3cjlJOf M S mem ct).oi (h2q3cjlO pA pO) pO jj i =
      h2q3cjOIdx (h2q3cjRows M (S.getD jj ⟨0,0,0⟩).e) (h2q3cjCols M (S.getD jj ⟨0,0,0⟩).e)
        (S.getD jj ⟨0,0,0⟩).d ((mem ((mem (ct+3*jj+2)).toNat+2*i)).toNat)
        ((mem ((mem (ct+3*jj+2)).toNat+2*i+1)).toNat) := by
  simp [H2cjlJobs.oi, h2q3cjlJOf, h2q3cjlO_pO pA pO hne]

theorem h2q3cjlJOf_bits (jj : ℕ) :
    (h2q3cjlJOf M S mem ct).bits w jj = h2q3cjBits M w (S.getD jj ⟨0,0,0⟩).e (S.getD jj ⟨0,0,0⟩).d := rfl

theorem h2q3cjlJOf_blk (hne : pA ≠ pO) (jj : ℕ) :
    (h2q3cjlJOf M S mem ct).blk (h2q3cjlO pA pO) pA w jj = h2q3cjBlk M w (S.getD jj ⟨0,0,0⟩) := by
  unfold H2cjlJobs.blk h2q3cjBlk
  rw [h2q3cjlJOf_span M S mem ct pA pO hne, h2q3cjlJOf_bits]
  rfl

end Br

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the bridge, prefix sums of the layout
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjl_take_sum (f : H2Q3CJShape → ℕ) : ∀ (l : List H2Q3CJShape) (k : ℕ), k ≤ l.length →
    ((l.take k).map f).sum = ∑ i ∈ Finset.range k, f (l.getD i ⟨0,0,0⟩)
  | [], k, h => by simp at h; subst h; simp
  | a :: l, 0, h => by simp
  | a :: l, k+1, h => by
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, Finset.sum_range_succ']
      rw [h2q3cjl_take_sum f l k (by simpa using h)]
      simp [List.getD_cons_succ, List.getD_cons_zero]
      omega

theorem h2q3cjl_width_eq (S : List H2Q3CJShape) :
    h2q3cjWidth S = ∑ i ∈ Finset.range S.length, (S.getD i ⟨0,0,0⟩).c := by
  have := h2q3cjl_take_sum (fun J => J.c) S S.length le_rfl
  rw [List.take_length] at this
  unfold h2q3cjWidth; exact this

theorem h2q3cjl_P (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape) {j : ℕ} (hj : j < S.length) :
    h2q3cjP M w S j = h2q3cjBank S+h2q3cjWidth S+
      ∑ v ∈ Finset.range (S.length-1-j), h2q3cjBlk M w (S.getD (S.length-1-v) ⟨0,0,0⟩) := by
  unfold h2q3cjP
  congr 1
  have h1 := List.sum_take_add_sum_drop (S.map (h2q3cjBlk M w)) (j+1)
  have h2 : ((S.map (h2q3cjBlk M w)).take (j+1)).sum = ∑ i ∈ Finset.range (j+1), h2q3cjBlk M w (S.getD i ⟨0,0,0⟩) := by
    rw [← List.map_take]; exact h2q3cjl_take_sum _ S _ (by omega)
  have h3 : (S.map (h2q3cjBlk M w)).sum = ∑ i ∈ Finset.range S.length, h2q3cjBlk M w (S.getD i ⟨0,0,0⟩) := by
    have := h2q3cjl_take_sum (h2q3cjBlk M w) S S.length le_rfl
    rwa [List.take_length] at this
  have h4 := h2q3cjlSumU_add (fun i => h2q3cjBlk M w (S.getD i ⟨0,0,0⟩)) S.length (S.length-1-j) (by omega)
  have e : S.length-(S.length-1-j) = j+1 := by omega
  rw [e] at h4
  have : ((S.drop (j+1)).map (h2q3cjBlk M w)).sum = ((S.map (h2q3cjBlk M w)).drop (j+1)).sum := by
    simp [List.map_drop]
  omega

theorem h2q3cjl_Req (S : List H2Q3CJShape) {j : ℕ} (hj : j < S.length) :
    h2q3cjReq S (j+1) = h2q3cjStage S - 2*∑ v ∈ Finset.range (S.length-1-j), (S.getD (S.length-1-v) ⟨0,0,0⟩).c := by
  unfold h2q3cjReq h2q3cjStage
  have h2 : ((S.take (j+1)).map (·.c)).sum = ∑ i ∈ Finset.range (j+1), (S.getD i ⟨0,0,0⟩).c :=
    h2q3cjl_take_sum (fun J => J.c) S _ (by omega)
  have h4 := h2q3cjlSumU_add (fun i => (S.getD i ⟨0,0,0⟩).c) S.length (S.length-1-j) (by omega)
  have e : S.length-(S.length-1-j) = j+1 := by omega
  rw [e] at h4
  have := h2q3cjl_width_eq S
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the bridge, the spec words
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjl_Req_succ (S : List H2Q3CJShape) {j : ℕ} (hj : j < S.length) :
    h2q3cjReq S (j+1) = h2q3cjReq S j + 2*(S.getD j ⟨0,0,0⟩).c := by
  unfold h2q3cjReq
  have h1 : ((S.take (j+1)).map (·.c)).sum = ∑ i ∈ Finset.range (j+1), (S.getD i ⟨0,0,0⟩).c :=
    h2q3cjl_take_sum (fun J => J.c) S _ (by omega)
  have h2 : ((S.take j).map (·.c)).sum = ∑ i ∈ Finset.range j, (S.getD i ⟨0,0,0⟩).c :=
    h2q3cjl_take_sum (fun J => J.c) S _ (by omega)
  rw [Finset.sum_range_succ] at h1
  omega

theorem h2q3cjl_words (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape) (mem : ℕ → ℤ) (ct pA pO : ℕ)
    (hne : pA ≠ pO) {j : ℕ} (hj : j < S.length) {stage bank width base : ℕ}
    (hbank : bank = h2q3cjBank S) (hwidth : width = h2q3cjWidth S) (hstage : stage = h2q3cjStage S)
    (hbase : base = h2q3cjBase S) (i : ℕ) (hi : i < 20) :
    (h2q3cjSpecWords M w S j (S.getD j ⟨0,0,0⟩)).getD i 0 =
      (((h2q3cjlJOf M S mem ct).words (h2q3cjlO pA pO) pA S.length w stage bank width base
        (S.length-1-j)).getD i 0 : ℕ) := by
  have hP := h2q3cjl_P M w S hj
  have hR := h2q3cjl_Req S hj
  have hR' := h2q3cjl_Req_succ S hj
  have hj' : S.length-1-(S.length-1-j) = j := by omega
  have hU : (h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w (S.length-1-j) =
      ∑ v ∈ Finset.range (S.length-1-j), h2q3cjBlk M w (S.getD (S.length-1-v) ⟨0,0,0⟩) := by
    unfold H2cjlJobs.bU
    exact Finset.sum_congr rfl fun v _ => h2q3cjlJOf_blk M S mem ct pA pO w hne _
  have hCU : (h2q3cjlJOf M S mem ct).cU S.length (S.length-1-j) =
      ∑ v ∈ Finset.range (S.length-1-j), (S.getD (S.length-1-v) ⟨0,0,0⟩).c := rfl
  have hPeq : bank+width+(h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w (S.length-1-j) =
      h2q3cjP M w S j := by rw [hU, hP, hbank, hwidth]
  have hQ : stage-2*(h2q3cjlJOf M S mem ct).cU S.length (S.length-1-j) = h2q3cjReq S (j+1) := by
    rw [hCU, hR, hstage]
  simp only [H2cjlJobs.words, hj', hPeq, hQ, h2q3cjlWords]
  have hb : (h2q3cjlJOf M S mem ct).bits w j = h2q3cjBits M w (S.getD j ⟨0,0,0⟩).e (S.getD j ⟨0,0,0⟩).d := rfl
  interval_cases i <;>
    simp [h2q3cjSpecWords, h2q3cjSt, h2q3cjlJOf, h2q3cjArena, h2q3cjl_arena_meta, h2q3cjDiv,
      h2q3cjBits, H2cjlJobs.bits, hbase, hbank, hstage, hR', h2q3cjBase]

theorem h2q3cjl_off (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape) (mem : ℕ → ℤ) (ct pA pO : ℕ)
    (hne : pA ≠ pO) {j : ℕ} (hj : j < S.length) {stage bank width : ℕ}
    (hbank : bank = h2q3cjBank S) (hwidth : width = h2q3cjWidth S) (i : ℕ) :
    bank+width+(h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w (S.length-1-j)+
      (S.getD j ⟨0,0,0⟩).c+6+h2q3cjBits M w (S.getD j ⟨0,0,0⟩).e (S.getD j ⟨0,0,0⟩).d+
      (h2q3cjlJOf M S mem ct).ob (h2q3cjlO pA pO) pA j+
      (h2q3cjlJOf M S mem ct).oi (h2q3cjlO pA pO) pO j i =
    h2q3cjOffW M w S j (S.getD j ⟨0,0,0⟩) ((mem ((mem (ct+3*j+2)).toNat+2*i)).toNat)
      ((mem ((mem (ct+3*j+2)).toNat+2*i+1)).toNat) := by
  have hP := h2q3cjl_P M w S hj
  have hU : (h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w (S.length-1-j) =
      ∑ v ∈ Finset.range (S.length-1-j), h2q3cjBlk M w (S.getD (S.length-1-v) ⟨0,0,0⟩) := by
    unfold H2cjlJobs.bU
    exact Finset.sum_congr rfl fun v _ => h2q3cjlJOf_blk M S mem ct pA pO w hne _
  rw [h2q3cjlJOf_ob M S mem ct pA pO hne, h2q3cjlJOf_oi M S mem ct pA pO hne, hU]
  unfold h2q3cjOffW
  have aux : ∀ st e d, (h2q3cjArena M st e d).outputWork = st+(h2q3cjArena M 0 e d).outputWork :=
    fun st e d => h2q3cjl_arena_shift st _ _ _ _ _
  rw [aux (h2q3cjSt M w S j (S.getD j ⟨0,0,0⟩))]
  unfold h2q3cjSt
  rw [hP, hbank, hwidth]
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the bridge, the written cells
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Br4

variable {lim : Limits} {P : Program} {d B pA pO : ℕ} {M : H2MMenu} {S : List H2Q3CJShape}
  {mem mem' : ℕ → ℤ} {ct w stage bank width base spc : ℕ}

theorem h2q3cjl_specSeg (hne : pA ≠ pO) {j : ℕ} (hj : j < S.length)
    (hbank : bank = h2q3cjBank S) (hwidth : width = h2q3cjWidth S) (hstage : stage = h2q3cjStage S)
    (hbase : base = h2q3cjBase S)
    (hw : ∀ i < 20, mem' (spc+20*j+i) = (((h2q3cjlJOf M S mem ct).words (h2q3cjlO pA pO) pA S.length w stage
      bank width base (S.length-1-j)).getD i 0 : ℕ)) :
    Seg mem' (spc+20*j) (h2q3cjSpecWords M w S j (S.getD j ⟨0,0,0⟩)) := by
  intro i hi
  have hl : (h2q3cjSpecWords M w S j (S.getD j ⟨0,0,0⟩)).length = 20 := by
    simp [h2q3cjSpecWords]
  rw [hl] at hi
  rw [hw i hi, ← h2q3cjl_words M w S mem ct pA pO hne hj hbank hwidth hstage hbase i hi]
  rw [List.getD_eq_getElem _ _ (by rw [hl]; exact hi)]

end Br4

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the facts about the plan that the stage takes as hypotheses
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The sum of the menu's literals. -/
def h2q3cjlMenuSum (M : H2MMenu) : ℕ :=
  (M.tiles.map fun t => t.rows+t.inner+t.cols+t.rank+t.formula.scale.toNat).sum

/-- A bound `WQ` on every number the layout program forms (the word need is `4·WQ+…`, see the stage). -/
def h2q3cjlWQ {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (M : H2MMenu) (W : ℕ)
    (I : H2Q3CIn x hp) : ℕ :=
  4*(h2q3cjHi M (h2q3cjW W x) (h2q3cjShapes I M)+h2q3cjW W x+x.n+
    2*h2q3cjWidth (h2q3cjShapes I M)+24*(h2q3cjJobs I M).length+1024+h2q3cjlMenuSum M+
    ((h2q3cjShapes I M).map fun J =>
      (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+h2q3cjDiv M J.e J.d+h2q3cjSpan M J.e J.d).sum)

/-- The time measure of the layout: `log n + 1 + #jobs + #menu + Σ_j (c_j+1)(d_j+1)²`. -/
def h2q3cjlTm {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (M : H2MMenu) (I : H2Q3CIn x hp) : ℕ :=
  Nat.log 2 x.n+1+(h2q3cjJobs I M).length+M.tiles.length+
    ((h2q3cjShapes I M).map fun J => (J.c+1)*(J.d+1)^2).sum

/-- The cells, the numbers and the clock of the layout, from `I.At`: for every constant `C` there
are a clock and a polynomial bound `polyBound s k pars` with
`cells ≤ polyBound`, `WQ ≤ polyBound`, `C·Tm ≤ h2Clock`. -/
abbrev H2cjlBounds (M : H2MMenu) (W : ℕ) (ps : PlanStage) : Prop :=
  ∀ C : ℕ, ∃ (K Nn : ℕ) (g : List ℕ → ℕ) (s k : ℕ), ∀ (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr →
    5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12 ≤
      polyBound s k (foldedScratchOracleTask.pars x) ∧
    h2q3cjlWQ M W I ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
    C*h2q3cjlTm M I ≤ h2Clock K Nn g (foldedScratchOracleTask.pars x)

/-- The owner chain read by the prologue: `mem (ro+1) = rd`, `mem (rd+1) = da`, `mem (da+1) = ctx`,
`mem ctx = n`, all live and below `frr`. -/
abbrev H2cjlChain (M : H2MMenu) (ps : PlanStage) : Prop :=
  ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr →
    ∃ da ctx : ℕ,
      mem (I.ro+1) = (I.rd : ℤ) ∧ ((I.ro+1 : ℕ) : ℤ) ∈ live ∧ I.ro+1 < frr ∧
      mem (I.rd+1) = (da : ℤ) ∧ ((I.rd+1 : ℕ) : ℤ) ∈ live ∧ I.rd+1 < frr ∧
      mem (da+1) = (ctx : ℤ) ∧ ((da+1 : ℕ) : ℤ) ∈ live ∧ da+1 < frr ∧
      mem ctx = (x.n : ℤ) ∧ ((ctx : ℕ) : ℤ) ∈ live ∧ ctx < frr

/-- Every tile of the menu is nonempty (shape numbers and scale at least `1`). -/
abbrev H2cjlMenuPos (M : H2MMenu) : Prop :=
  ∀ t ∈ M.tiles, 1 ≤ t.rows ∧ 1 ≤ t.inner ∧ 1 ≤ t.cols ∧ 1 ≤ t.rank ∧ 1 ≤ t.formula.scale.toNat

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the per-job arena obligations of `H2cjlNum`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlz_trace_le (r i c k d : ℕ) :
    (⟨0,r,i,c,k,d⟩ : SelectorTileArena).outputWork+selectorTraceSpace (r*c) k d ≤
      (⟨0,r,i,c,k,d⟩ : SelectorTileArena).endAddress := by
  simp only [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileArena.metadata, SelectorTileMetadataLayout.limit, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.outWidth,
    SelectorTileArena.leftWidth, SelectorTileArena.rightWidth]
  omega

theorem h2q3cjlz_span_ge (M : H2MMenu) (e d : ℕ) :
    h2q3cjRank M e*(h2q3cjRows M e*h2q3cjInner M e+h2q3cjInner M e*h2q3cjCols M e+
      h2q3cjRows M e*h2q3cjCols M e)+2 ≤ h2q3cjSpan M e d := by
  have h1 := h2q3cjl_arena_meta 0 (h2q3cjRows M e) (h2q3cjInner M e) (h2q3cjCols M e) (h2q3cjRank M e) d
  have h2 := h2q3cjl_arena_meta_le 0 (h2q3cjRows M e) (h2q3cjInner M e) (h2q3cjCols M e) (h2q3cjRank M e) d
  unfold h2q3cjSpan h2q3cjArena
  omega

theorem h2q3cjlz_rows_pos {M : H2MMenu} (hM : H2cjlMenuPos M) (e : ℕ) :
    1 ≤ h2q3cjRows M e ∧ 1 ≤ h2q3cjCols M e := by
  unfold h2q3cjRows h2q3cjCols
  rcases h : M.tiles[e]? with _ | t
  · simp
  · have := hM t (List.mem_of_getElem? h)
    simp [this.1, this.2.2.1]

theorem h2q3cjlz_oi_le {M : H2MMenu} (hM : H2cjlMenuPos M) (e d a b : ℕ) :
    (h2q3cjArena M 0 e d).outputWork+
      selectorTraceOffset (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d+
      h2q3cjOIdx (h2q3cjRows M e) (h2q3cjCols M e) d a b < h2q3cjSpan M e d := by
  obtain ⟨hr, hc⟩ := h2q3cjlz_rows_pos hM e
  have hl := h2q3cjo_lt hr hc d a b
  have hm := selectorTraceAddress_mem (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d
    (h2q3cjArena M 0 e d).outputWork ⟨h2q3cjOIdx (h2q3cjRows M e) (h2q3cjCols M e) d a b, hl⟩
  have ht := h2q3cjlz_trace_le (h2q3cjRows M e) (h2q3cjInner M e) (h2q3cjCols M e) (h2q3cjRank M e) d
  unfold h2q3cjSpan
  simp only [selectorTraceAddress] at hm
  unfold h2q3cjArena at hm ⊢
  omega

theorem h2q3cjlz_ob_le {M : H2MMenu} (hM : H2cjlMenuPos M) (e d : ℕ) :
    (h2q3cjArena M 0 e d).outputWork+
      selectorTraceOffset (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d ≤ h2q3cjSpan M e d := by
  have := h2q3cjlz_oi_le hM e d 0 0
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
# H2 / Q3, c1' `jobs`, JC (`layout`): the record from the loop's invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Post

variable {M : H2MMenu} {W : ℕ} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

/-- The per-job cells of the final memory `Mf`, from the invariant at the end of the loop. -/
theorem h2q3cjlz_jobs (I : H2Q3CIn x hp) {mem Mf : ℕ → ℤ} {live Lf : Set ℤ} {ct zt r lt spc al0 w stage bank width base pA pO fr rec : ℕ}
    (hne : pA ≠ pO) {s0 sL : SlSt}
    (hBAt : H2Q3CJBAt I M mem live ct zt r) (hr_fr : r+4 ≤ fr)
    (hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length)
    (hbank : bank = h2q3cjBank (h2q3cjShapes I M)) (hwidth : width = h2q3cjWidth (h2q3cjShapes I M))
    (hstage : stage = h2q3cjStage (h2q3cjShapes I M)) (hbase : base = h2q3cjBase (h2q3cjShapes I M))
    (hspc : spc = lt+2*(h2q3cjJobs I M).length) (hal0 : al0 = spc+20*(h2q3cjJobs I M).length)
    (hrec : rec = al0+width) (hltfr : fr ≤ lt)
    (Inv : H2cjlInv (h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (h2q3cjlO pA pO) pA pO (h2q3cjJobs I M).length w stage bank width al0 lim s0 fr lt spc base (h2q3cjJobs I M).length sL)
    (hμ : ∀ z < rec, Mf z = sL.μ z) (hrs : sL.r ⊆ Lf) (hlive : live ⊆ Lf) (hMf : ∀ z < fr, Mf z = mem z) :
    ∀ j (hj : j < (h2q3cjJobs I M).length),
      Seg Mf (spc+20*j) (h2q3cjSpecWords M w (h2q3cjShapes I M) j ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj))) ∧
      ∃ qp op : ℕ, Seg Mf (lt+2*j) [(qp : ℤ),(op : ℤ)] ∧
        qp+((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)).c ≤ rec ∧
        oracleLightDenseSpan Lf qp ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)).c ∧
        op+((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)).c ≤ rec ∧
        oracleLightDenseSpan Lf op ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)).c ∧
        ∀ i < ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj)).c,
          Mf (qp+i) = (h2q3cjCellOf I M (h2q3cjJobs I M)[j] i : ℤ) ∧
          ∃ p, h2q3cjInc I M (h2q3cjJobs I M)[j] i = some p ∧
            Mf (op+i) = (h2q3cjOffW M w (h2q3cjShapes I M) j ((h2q3cjShapes I M)[j]'(by simpa [h2q3cjShapes] using hj))
              (p.2%h2q3cjR I M (h2q3cjJobs I M)[j].1) (I.D.job p.1%h2q3cjC I M (h2q3cjJobs I M)[j].1) : ℕ) := by
  intro j hj
  have hjS : j < (h2q3cjShapes I M).length := by omega
  have hGet : ∀ h : j < (h2q3cjShapes I M).length, (h2q3cjShapes I M)[j]'h = (h2q3cjShapes I M).getD j ⟨0,0,0⟩ :=
    fun h => (List.getD_eq_getElem _ _ h).symm
  simp only [hGet]
  have hv : (h2q3cjJobs I M).length-1-((h2q3cjJobs I M).length-1-j) = j := by omega
  have hwdle := h2q3cjlSumU_succ_le (fun i => (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c i)
    (h2q3cjJobs I M).length ((h2q3cjJobs I M).length-1-j) (by omega)
  rw [hv] at hwdle
  have hwd2 : width = ∑ i ∈ Finset.range (h2q3cjJobs I M).length, (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c i := by
    rw [hwidth, h2q3cjl_width_eq, hL]; rfl
  have hcU : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cU (h2q3cjJobs I M).length ((h2q3cjJobs I M).length-1-j) +
      (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c j ≤ width := by
    rw [hwd2]; exact hwdle
  have hcj : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c j = ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).c := rfl
  obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hBAt.2.2.2.2 j hj
  have hcnt : ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).c = h2q3cjCnt I M (h2q3cjJobs I M)[j] := by
    rw [← hGet hjS]; simp [h2q3cjShapes, h2q3cjCnt]
  have hqp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).qp j = qp := by
    have := hseg 1 (by simp)
    simp at this
    simp [h2q3cjlJOf, this]
  have hrp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rp j = rp := by
    have := hseg 2 (by simp)
    simp at this
    simp [h2q3cjlJOf, this]
  have hspcr : spc+20*j+20 ≤ rec := by omega
  refine ⟨?_, qp, al0+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cU (h2q3cjJobs I M).length ((h2q3cjJobs I M).length-1-j), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h2q3cjl_specSeg (mem := mem) (ct := ct) hne hjS hbank hwidth hstage hbase ?_
    intro i hi
    rw [hμ _ (by omega)]
    have := Inv.words ((h2q3cjJobs I M).length-1-j) (by omega) i hi
    rw [hv] at this
    rw [hL]
    exact this
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [hμ _ (by omega)]
      have := Inv.lq ((h2q3cjJobs I M).length-1-j) (by omega)
      rw [hv] at this
      rw [this, hqp]
    · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
      rw [hμ _ (by omega)]
      have := Inv.lo ((h2q3cjJobs I M).length-1-j) (by omega)
      rw [hv] at this
      rw [this]
  · omega
  · exact fun i h0 hi => hlive (hq2 i h0 (by omega))
  · omega
  · intro i h0 hi
    have := (Inv.live ((h2q3cjJobs I M).length-1-j) (by omega)).2.2.2
    rw [hv] at this
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
    have ht : t < ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).c := by exact_mod_cast hi
    have h3 := hrs (this t ht)
    push_cast at h3 ⊢
    exact h3
  · intro i hi
    have hi' : i < h2q3cjCnt I M (h2q3cjJobs I M)[j] := by rw [← hcnt]; exact hi
    obtain ⟨h1, p, hp', h2, h3⟩ := hall i hi'
    refine ⟨?_, p, hp', ?_⟩
    · rw [hMf _ (by omega)]; exact h1
    · rw [hμ _ (by omega)]
      have := Inv.ops ((h2q3cjJobs I M).length-1-j) (by omega) i (by rw [hv]; exact hi)
      rw [hv] at this
      rw [this]
      have hoff := h2q3cjl_off (stage := stage) M w (h2q3cjShapes I M) mem ct pA pO hne hjS hbank hwidth i
      have hm2 : (mem (ct+3*j+2)).toNat = rp := by
        have := hseg 2 (by simp)
        simp at this
        rw [this]; simp
      have e1 : (mem ((mem (ct+3*j+2)).toNat+2*i)).toNat = p.2 % h2q3cjR I M (h2q3cjJobs I M)[j].1 := by
        rw [hm2, h2, Int.toNat_natCast]
      have e2 : (mem ((mem (ct+3*j+2)).toNat+2*i+1)).toNat = I.D.job p.1 % h2q3cjC I M (h2q3cjJobs I M)[j].1 := by
        rw [hm2, h3, Int.toNat_natCast]
      rw [e1, e2, hL] at hoff
      rw [← hoff]
      rfl

end Post

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the whole postcondition `H2Q3CJCAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlz_hi (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape) (mem : ℕ → ℤ) (ct pA pO bank width : ℕ)
    (hne : pA ≠ pO) (hbank : bank = h2q3cjBank S) (hwidth : width = h2q3cjWidth S) :
    bank+width+(h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w S.length = h2q3cjHi M w S := by
  have h4 := h2q3cjlSumU_add (fun i => h2q3cjBlk M w (S.getD i ⟨0,0,0⟩)) S.length S.length le_rfl
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at h4
  have h3 : (S.map (h2q3cjBlk M w)).sum = ∑ i ∈ Finset.range S.length, h2q3cjBlk M w (S.getD i ⟨0,0,0⟩) := by
    have := h2q3cjl_take_sum (h2q3cjBlk M w) S S.length le_rfl
    rwa [List.take_length] at this
  have hU : (h2q3cjlJOf M S mem ct).bU (h2q3cjlO pA pO) pA S.length w S.length =
      ∑ v ∈ Finset.range S.length, h2q3cjBlk M w (S.getD (S.length-1-v) ⟨0,0,0⟩) := by
    unfold H2cjlJobs.bU
    exact Finset.sum_congr rfl fun v _ => h2q3cjlJOf_blk M S mem ct pA pO w hne _
  unfold h2q3cjHi
  rw [hU, h4, h3, hbank, hwidth]

section Final

variable {M : H2MMenu} {W : ℕ} {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

theorem h2q3cjlz_final (I : H2Q3CIn x hp) {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr ra fra gt ct zt jp rr frr lt spc al0 w stage bank width base pA pO n wd : ℕ}
    (hne : pA ≠ pO) {s0 sL : SlSt}
    (hAt : I.At M ps lim hn source plan b hb mem live rr frr)
    (hfrr : frr ≤ fr) (hjpL : jp+3*(h2q3cjJobs I M).length ≤ fr)
    (hjpS : oracleLightDenseSpan live jp (3*(h2q3cjJobs I M).length))
    (hjpSeg : ∀ j (hj : j < (h2q3cjJobs I M).length),
      Seg mem (jp+3*j) [((h2q3cjJobs I M)[j].1.val : ℤ),((h2q3cjJobs I M)[j].2.1 : ℤ),((h2q3cjJobs I M)[j].2.2 : ℤ)])
    (hBAt : H2Q3CJBAt I M mem live ct zt r) (hr_fr : r+4 ≤ fr)
    (hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length)
    (hbank : bank = h2q3cjBank (h2q3cjShapes I M)) (hwidth : width = h2q3cjWidth (h2q3cjShapes I M))
    (hstage : stage = h2q3cjStage (h2q3cjShapes I M)) (hbase : base = h2q3cjBase (h2q3cjShapes I M))
    (hlt : lt = fr+5*M.tiles.length)
    (hspc : spc = lt+2*(h2q3cjJobs I M).length) (hal0 : al0 = spc+20*(h2q3cjJobs I M).length)
    (hwdw : wd = width) (hw : w = h2q3cjW W x)
    (hP : H2cjlProPost (h2q3cjlInit b r fr mem live) W r ra ct zt rr (h2q3cjJobs I M).length jp gt n fr wd M.tiles s0)
    (Inv : H2cjlInv (h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (h2q3cjlO pA pO) pA pO (h2q3cjJobs I M).length w stage bank width al0 lim s0 fr lt spc base (h2q3cjJobs I M).length sL)
    (hwx : W*(Nat.log 2 n+2) = w) :
    let s' := slRun (h2q3cjlO pA pO) h2q3cjlEpi sL
    H2Q3CJCAt W M ps lim x hp hn source plan b hb s'.μ s'.r (al0+width) (al0+width+12) I rr frr jp lt zt spc ∧
      s'.ρ 0 = al0+width ∧ ∀ z < fr, s'.μ z = mem z := by
  intro s'
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p14, p17, p18, p21, p22, p23, p24, p25, p26, p27, p28, p29, pμ, pr⟩ := hP
  have fr' := Inv.frame
  have g : ∀ y, y ≠ 24 → y ≠ 25 → y ≠ 28 → y ≠ 30 → (y < 31 ∨ 59 < y) → sL.ρ y = s0.ρ y := Inv.frame
  have hrecL : al0+width = fr+5*M.tiles.length+22*(h2q3cjJobs I M).length+wd := by omega
  have hHi := h2q3cjlz_hi M w (h2q3cjShapes I M) mem ct pA pO bank width hne hbank hwidth
  rw [hL] at hHi
  have e24 : sL.ρ 24 = h2q3cjHi M w (h2q3cjShapes I M) := by rw [Inv.r24, ← hHi]
  have ep := h2q3cjlEpi_post (h2q3cjlO pA pO) sL (rec := al0+width) (rr := rr) (jp := jp) (lt := lt) (zt := zt)
    (spc := spc) (w := w) (L := (h2q3cjJobs I M).length) (base := base) (hi := h2q3cjHi M w (h2q3cjShapes I M))
    (stage := stage) (wd := wd)
    (by rw [g 29 (by omega) (by omega) (by omega) (by omega) (by omega), p29, hrecL])
    (by rw [g 6 (by omega) (by omega) (by omega) (by omega) (by omega), p6])
    (by rw [g 8 (by omega) (by omega) (by omega) (by omega) (by omega), p8])
    (by rw [g 26 (by omega) (by omega) (by omega) (by omega) (by omega), p26, hlt])
    (by rw [g 5 (by omega) (by omega) (by omega) (by omega) (by omega), p5])
    (by rw [g 27 (by omega) (by omega) (by omega) (by omega) (by omega), p27, hspc, hlt])
    (by rw [g 17 (by omega) (by omega) (by omega) (by omega) (by omega), p17, hwx])
    (by rw [g 7 (by omega) (by omega) (by omega) (by omega) (by omega), p7])
    (by rw [g 22 (by omega) (by omega) (by omega) (by omega) (by omega), p22, hbase]; unfold h2q3cjBase h2q3cjStage; omega)
    e24
    (by rw [g 21 (by omega) (by omega) (by omega) (by omega) (by omega), p21, hstage]; unfold h2q3cjStage; omega)
    (by rw [g 18 (by omega) (by omega) (by omega) (by omega) (by omega), p18])
  obtain ⟨e0, eW, eM, eR⟩ := ep
  have hμ : ∀ z < al0+width, s'.μ z = sL.μ z := fun z hz => eM z (Or.inl hz)
  have hMf : ∀ z < fr, s'.μ z = mem z := by
    intro z hz
    rw [hμ z (by omega), Inv.mlow z (by omega), pμ z, if_neg (by omega)]
    rfl
  have hrs : sL.r ⊆ s'.r := fun z hz => (eR z).2 (Or.inl hz)
  have hlive : live ⊆ s'.r := by
    intro z hz
    apply hrs; apply Inv.rsub; rw [pr]; exact Or.inl hz
  have hjobs := h2q3cjlz_jobs I (pA := pA) (pO := pO) (Mf := s'.μ) (Lf := s'.r) (rec := al0+width) (fr := fr) (hne) hBAt hr_fr hL hbank hwidth hstage hbase hspc hal0 rfl (by omega) Inv hμ hrs hlive hMf
  have hAtN := h2q3cjsAtFrame_proof M ps lim x hp hn source plan b hb mem s'.μ live s'.r I rr frr hAt
    (fun z hz => hMf z (by omega)) hlive
  have hLpos : ∀ t, t < 2*(h2q3cjJobs I M).length → ((lt+t : ℕ) : ℤ) ∈ s'.r := by
    intro t ht
    have hv : (h2q3cjJobs I M).length-1-((h2q3cjJobs I M).length-1-t/2) = t/2 := by omega
    have := (Inv.live ((h2q3cjJobs I M).length-1-t/2) (by omega)).2
    rw [hv] at this
    apply hrs
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have e : lt+t = lt+2*(t/2) := by omega
      rw [e]; exact this.1
    · have e : lt+t = lt+2*(t/2)+1 := by omega
      rw [e]; exact this.2.1
  have hSpos : ∀ t, t < 20*(h2q3cjJobs I M).length → ((spc+t : ℕ) : ℤ) ∈ s'.r := by
    intro t ht
    have hv : (h2q3cjJobs I M).length-1-((h2q3cjJobs I M).length-1-t/20) = t/20 := by omega
    have := (Inv.live ((h2q3cjJobs I M).length-1-t/20) (by omega)).1
    rw [hv] at this
    apply hrs
    have e : spc+t = spc+20*(t/20)+t%20 := by omega
    rw [e]; exact this (t%20) (by omega)
  refine ⟨?_, e0, hMf⟩
  unfold H2Q3CJCAt
  dsimp only
  rw [← hw]
  refine ⟨?_, ?_, by omega, le_rfl, hAtN, by omega, h2q3_dense_mono hlive hjpS, (fun j hj i hi => by simp only [List.length_cons, List.length_nil] at hi; rw [hMf _ (by omega)]; exact hjpSeg j hj i (by simpa using hi)), by
    have := hBAt.2.2.1; omega, ?_, by omega, ?_, by omega, ?_, hjobs⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    have h := eW i (by omega)
    interval_cases i <;> simp [h2q3cjlRecWords] at h <;> simp <;> (try simp only [hbase, hstage, hwdw, hwidth] at h ⊢) <;> exact h
  · intro i h0 hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
    have ht : t < 12 := by exact_mod_cast hi
    apply (eR _).2
    exact Or.inr ⟨t, ht, by push_cast; ring⟩
  · obtain ⟨hz1, hz3⟩ := hBAt.2.2.2.1
    refine ⟨h2q3_dense_mono hlive hz1, fun c hc => ?_⟩
    rw [hMf (zt+c) (by have := hBAt.2.2.1; omega)]
    exact hz3 c hc
  · intro i h0 hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
    have ht : t < 2*(h2q3cjJobs I M).length := by exact_mod_cast hi
    have := hLpos t ht
    push_cast at this ⊢; exact this
  · intro i h0 hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
    have ht : t < 20*(h2q3cjJobs I M).length := by exact_mod_cast hi
    have := hSpos t ht
    push_cast at this ⊢; exact this

end Final

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: the size caps of the layout stage's plan (any input)

The tiles' caps restated from the rows object `I.At` alone (the
stage's input), with `K = polyBound h2Q3VolK h2Q3VolK [n]`: width `≤ K`, jobs `≤ K²`, depth, blocks, `hi`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The menu has a tile. -/
theorem h2q3cjlb_tiles_pos (M : H2MMenu) : 0 < M.tiles.length := by
  rw [← M.hTiles.length_eq]
  exact List.length_pos_of_ne_nil M.hNonempty

section Main

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
  {I : H2Q3CIn x hp} {rr frr : ℕ}

local notation "𝕊" => h2q3cjShapes I M
local notation "𝕨" => h2q3cjW W x
local notation "𝕃" => h2q3cjJobs I M
local notation "𝕂" => h2q3ctkK x.n

theorem h2q3cjlb_tabs (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3ctkRows I ∧ (∑ z, (I.rl z).length) ≤ 𝕂 ∧ (∑ s, I.O.keys (I.gs s)*I.D.cols) ≤ 𝕂 ∧
      ∀ s, 0 < I.O.keys (I.gs s) := by
  have hO := h.2.2.2.2.1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, h14, h15, -, -⟩ := hO.2.2.2.2.2.2.2
  exact ⟨h2q3ctk_rows_of I h, h12.trans (h2q3ctk_inc_le _), h14, h15⟩

theorem h2q3cjlb_widthF (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3cjWidth 𝕊 = (h2q3cjF I).length :=
  h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I h) (h2q3ctb_job_lt I h)

theorem h2q3cjlb_width (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3cjWidth 𝕊 ≤ 𝕂 := by
  obtain ⟨hR, h1, -, -⟩ := h2q3cjlb_tabs h
  rw [h2q3cjlb_widthF h]
  exact (h2q3ctk_width_le I hR).trans h1

theorem h2q3cjlb_total (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    (𝕃).length ≤ 𝕂*𝕂 := by
  obtain ⟨hR, h1, h2, h3⟩ := h2q3cjlb_tabs h
  have := h2q3ctk_jobs_le I M hR (h2q3ctk_cols_le I h2 h3)
  have hw := h2q3cjlb_width h
  rw [h2q3cjlb_widthF h] at hw
  exact this.trans (Nat.mul_le_mul_right _ hw)

theorem h2q3cjlb_depth (h : I.At M ps lim hn source plan b hb mem live rr frr)
    {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ 𝕃) : h2q3cjDepth I M q.1 ≤ Nat.log 2 𝕂+1 :=
  h2q3ctk_depth_le I M (h2q3cjlb_tabs h).2.2.1 hq

theorem h2q3cjlb_blk (h : I.At M ps lim hn source plan b hb mem live rr frr)
    {sh : H2Q3CJShape} (hs : sh ∈ 𝕊) :
    h2q3cjBlk M 𝕨 sh ≤ 𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n := by
  have hc : sh.c ≤ h2q3cjWidth 𝕊 := List.le_sum_of_mem (List.mem_map_of_mem hs)
  have hw := h2q3cjlb_width h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  have hd := h2q3cjlb_depth h hq
  have hsp := h2q3ctk_span_K M (h2q3cjEntry I M q.1) _ _ hd
  unfold h2q3cjBlk h2q3cjBits
  unfold h2q3ctkS
  rw [h2q3ctk_w_eq] at *
  simp only at hc ⊢
  omega

theorem h2q3cjlb_hi (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3cjHi M 𝕨 𝕊-128 ≤ h2q3ctkHB M W x.n := by
  obtain ⟨g1, g2, g3, g4⟩ := h2q3ctu_glob (M := M) (w := 𝕨) 𝕊
  have hs : ((𝕊).map (h2q3cjBlk M 𝕨)).sum ≤ (𝕊).length*(𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n) := by
    have := List.sum_le_card_nsmul ((𝕊).map (h2q3cjBlk M 𝕨)) (𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n)
      (fun y hy => by
        obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 hy
        exact h2q3cjlb_blk h hsh)
    simpa using this
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  have hT := h2q3cjlb_total h
  have hw := h2q3cjlb_width h
  set B := 𝕂+6+h2q3ctkW W x.n+h2q3ctkS M x.n
  have h1 : (𝕊).length*(11+B) ≤ 𝕂*𝕂*(𝕂+17+h2q3ctkW W x.n+h2q3ctkS M x.n) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (𝕊).length*(11+B) = 11*(𝕊).length+(𝕊).length*B := by ring
  unfold h2q3ctkHB
  omega

end Main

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

theorem h2q3cjlb_menupos_proof (M : H2MMenu) : H2cjlMenuPos M := by
  intro a ha
  obtain ⟨h1, h2, h3⟩ := h2q3ctb_tile_pos M a ha
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have h := hg i (by omega) hi
  obtain ⟨hrows, hin, -, h4, -, -⟩ := h
  have hL := (M.entries.get ⟨i, by omega⟩).base.hLeft
  have hk := (M.entries.get ⟨i, by omega⟩).base.hk
  have hsc := (M.tiles[i]).formula.scale_pos
  have hrows' : (M.tiles[i]).rows = (M.entries.get ⟨i, by omega⟩).base.i := hrows
  have hin' : (M.tiles[i]).inner = (M.entries.get ⟨i, by omega⟩).base.k := hin
  have h4' : (M.tiles[i]).rank = (M.entries.get ⟨i, by omega⟩).base.rank := h4
  have hm : 1 ≤ (M.entries.get ⟨i, by omega⟩).base.i * (M.entries.get ⟨i, by omega⟩).base.k :=
    Nat.mul_pos (by omega) (by omega)
  refine ⟨h1, by omega, h2, by omega, by omega⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the numbers of a job against the bound `WQ`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlz_space_ge (a b n : ℕ) (hb : 1 ≤ b) (ha : 1 ≤ a) : n+1 ≤ selectorTraceSpace a b n := by
  induction n with
  | zero => simp [selectorTraceSpace]
  | succ n ih =>
    have h1 : 1 ≤ a^(n+1) := Nat.one_le_pow _ _ ha
    simp only [selectorTraceSpace]
    nlinarith

theorem h2q3cjlz_d_lt_span {M : H2MMenu} (hM : H2cjlMenuPos M) (e d : ℕ) (he : e < M.tiles.length) :
    d < h2q3cjSpan M e d := by
  obtain ⟨hr, hc⟩ := h2q3cjlz_rows_pos hM e
  have hrk : 1 ≤ h2q3cjRank M e := by
    unfold h2q3cjRank
    rw [List.getElem?_eq_getElem he]
    simpa using (hM _ (List.getElem_mem he)).2.2.2.1
  have h1 := h2q3cjlz_space_ge (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d hrk (Nat.mul_pos hr hc)
  have ht := h2q3cjlz_trace_le (h2q3cjRows M e) (h2q3cjInner M e) (h2q3cjCols M e) (h2q3cjRank M e) d
  unfold h2q3cjSpan h2q3cjArena
  omega

theorem h2q3cjlz_entry_lt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (s : Fin I.ng) : h2q3cjEntry I M s < M.tiles.length := by
  unfold h2q3cjEntry h2Q3CEntry
  have := h2q3cjlb_tiles_pos M
  split_ifs with h <;> omega

theorem h2q3cjlz_menu_le {M : H2MMenu} {e : ℕ} (he : e < M.tiles.length) :
    h2q3cjRows M e+h2q3cjInner M e+h2q3cjCols M e+h2q3cjRank M e+h2q3cjScale M e ≤ h2q3cjlMenuSum M := by
  unfold h2q3cjRows h2q3cjInner h2q3cjCols h2q3cjRank h2q3cjScale h2q3cjlMenuSum
  rw [List.getElem?_eq_getElem he]
  simp only [Option.map_some, Option.getD_some]
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _
    (List.mem_map.2 ⟨M.tiles[e], List.getElem_mem he, rfl⟩)

theorem h2q3cjlz_menu_five {M : H2MMenu} (hM : H2cjlMenuPos M) : 5*M.tiles.length ≤ h2q3cjlMenuSum M := by
  unfold h2q3cjlMenuSum
  have : ∀ (l : List SelectorArenaMenuAction), (∀ t ∈ l, 1 ≤ t.rows ∧ 1 ≤ t.inner ∧ 1 ≤ t.cols ∧ 1 ≤ t.rank ∧ 1 ≤ t.formula.scale.toNat) →
      5*l.length ≤ (l.map fun t => t.rows+t.inner+t.cols+t.rank+t.formula.scale.toNat).sum := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      intro h
      have := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      have h1 := h t (List.mem_cons_self ..)
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact this M.tiles hM

theorem h2q3cjlz_pos_all {M : H2MMenu} (hM : H2cjlMenuPos M) (e : ℕ) :
    1 ≤ h2q3cjRows M e ∧ 1 ≤ h2q3cjInner M e ∧ 1 ≤ h2q3cjCols M e ∧ 1 ≤ h2q3cjRank M e ∧ 1 ≤ h2q3cjScale M e := by
  unfold h2q3cjRows h2q3cjInner h2q3cjCols h2q3cjRank h2q3cjScale
  rcases h : M.tiles[e]? with _ | t
  · simp
  · have := hM t (List.mem_of_getElem? h)
    simpa using this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the memory facts of the stage (`H2cjlPreMem`, `H2cjlPro1Env`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlz_shape_get {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    {j : ℕ} (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjShapes I M).getD j ⟨0,0,0⟩ =
      ⟨h2q3cjEntry I M (h2q3cjJobs I M)[j].1, h2q3cjDepth I M (h2q3cjJobs I M)[j].1,
        h2q3cjCnt I M (h2q3cjJobs I M)[j]⟩ := by
  have : j < (h2q3cjShapes I M).length := by simpa [h2q3cjShapes] using hj
  rw [List.getD_eq_getElem _ _ this]
  simp [h2q3cjShapes]

theorem h2q3cjlz_JOf_e {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (mem : ℕ → ℤ) (ct : ℕ) {j : ℕ} (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e j = h2q3cjEntry I M (h2q3cjJobs I M)[j].1 := by
  show ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e = _
  rw [h2q3cjlz_shape_get I M hj]

theorem h2q3cjlz_JOf_d {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (mem : ℕ → ℤ) (ct : ℕ) {j : ℕ} (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d j = h2q3cjDepth I M (h2q3cjJobs I M)[j].1 := by
  show ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).d = _
  rw [h2q3cjlz_shape_get I M hj]

theorem h2q3cjlz_JOf_c {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (mem : ℕ → ℤ) (ct : ℕ) {j : ℕ} (hj : j < (h2q3cjJobs I M).length) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c j = h2q3cjCnt I M (h2q3cjJobs I M)[j] := by
  show ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).c = _
  rw [h2q3cjlz_shape_get I M hj]

theorem h2q3cjlz_dense_at {live : Set ℤ} {a n i : ℕ} (h : oracleLightDenseSpan live (a : ℤ) (n : ℤ)) (hi : i < n) :
    ((a+i : ℕ) : ℤ) ∈ live := by
  have := h i (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

theorem h2q3cjlz_menuWord {M : H2MMenu} {e q : ℕ} (he : e < M.tiles.length) (hq : q < 5) :
    h2q3cjlMenuWord M.tiles (5*e+q) = [h2q3cjRows M e, h2q3cjInner M e, h2q3cjCols M e, h2q3cjRank M e,
      h2q3cjScale M e].getD q 0 := by
  have h1 : (5*e+q)/5 = e := by omega
  have h2 : (5*e+q)%5 = q := by omega
  unfold h2q3cjlMenuWord h2q3cjRows h2q3cjInner h2q3cjCols h2q3cjRank h2q3cjScale
  rw [h1, h2, List.getElem?_eq_getElem he]
  simp

theorem h2q3cjlz_rd {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {a fr v : ℕ} (hfr : fr ≤ lim.space) (h1 : a < fr)
    (h2 : ((a : ℕ) : ℤ) ∈ live) (h3 : mem a = (v : ℤ)) : Rd lim mem live a v ∧ a < fr :=
  ⟨⟨by omega, h2, h3⟩, h1⟩

theorem h2q3cjlz_pre {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {M : H2MMenu}
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {ct zt r gt fr : ℕ}
    (hfr : fr ≤ lim.space)
    (hBAt : H2Q3CJBAt I M mem live ct zt r) (hr_fr : r+4 ≤ fr)
    (hgt : gt+4*(h2q3cjJobs I M).length ≤ r) (hgtS : oracleLightDenseSpan live gt (4*(h2q3cjJobs I M).length))
    (hgtSeg : ∀ j (hj : j < (h2q3cjJobs I M).length), Seg mem (gt+4*j) [(h2q3cjEntry I M (h2q3cjJobs I M)[j].1 : ℤ),
      (h2q3cjDepth I M (h2q3cjJobs I M)[j].1 : ℤ),(h2q3cjR I M (h2q3cjJobs I M)[j].1 : ℤ),(h2q3cjC I M (h2q3cjJobs I M)[j].1 : ℤ)]) :
    H2cjlPreMem lim mem live (h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (h2q3cjJobs I M).length ct gt fr M.tiles := by
  obtain ⟨hct, hctS, -, -, hjob⟩ := hBAt
  have hL := fun {j} (hj : j < (h2q3cjJobs I M).length) => h2q3cjlz_shape_get I M hj
  have hE : ∀ j (hj : j < (h2q3cjJobs I M).length), ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e < M.tiles.length := by
    intro j hj
    rw [hL hj]; exact h2q3cjlz_entry_lt I M _
  have hmen : ∀ j (hj : j < (h2q3cjJobs I M).length), ∀ q < 5, ∀ v,
      [h2q3cjRows M ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e, h2q3cjInner M ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e,
        h2q3cjCols M ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e, h2q3cjRank M ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e,
        h2q3cjScale M ((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e].getD q 0 = v →
      h2q3cjlMenuWord M.tiles (5*((h2q3cjShapes I M).getD j ⟨0,0,0⟩).e+q) = v := by
    intro j hj q hq v hv
    rw [h2q3cjlz_menuWord (hE j hj) hq]; exact hv
  refine
    { rg1 := fun jj hj => ?_, rg2 := fun jj hj => ?_, rc1 := fun jj hj => ?_, rc2 := fun jj hj => ?_,
      rc3 := fun jj hj => ?_, rpA := fun jj hj i hi => ?_, rpB := fun jj hj i hi => ?_, hE := hE,
      m1 := fun jj hj => (hmen jj hj 0 (by norm_num) _ rfl).symm,
      m2 := fun jj hj => (hmen jj hj 1 (by norm_num) _ rfl).symm,
      m3 := fun jj hj => (hmen jj hj 2 (by norm_num) _ rfl).symm,
      m4 := fun jj hj => (hmen jj hj 3 (by norm_num) _ rfl).symm,
      m5 := fun jj hj => (hmen jj hj 4 (by norm_num) _ rfl).symm }
  · have h0 := hgtSeg jj hj 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    refine h2q3cjlz_rd hfr (by omega) ?_ ?_
    · simpa using h2q3cjlz_dense_at (n := 4*(h2q3cjJobs I M).length) (by push_cast; exact hgtS) (i := 4*jj) (by omega)
    · rw [h0, h2q3cjlz_JOf_e I M mem ct hj]
  · have h0 := hgtSeg jj hj 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    refine h2q3cjlz_rd hfr (by omega) ?_ ?_
    · have := h2q3cjlz_dense_at (n := 4*(h2q3cjJobs I M).length) (by push_cast; exact hgtS) (i := 4*jj+1) (by omega)
      rwa [← Nat.add_assoc] at this
    · rw [h0, h2q3cjlz_JOf_d I M mem ct hj]
  · obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
    have h0 := hseg 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    refine h2q3cjlz_rd hfr (by omega) ?_ ?_
    · simpa using h2q3cjlz_dense_at (n := 3*(h2q3cjJobs I M).length) (by push_cast; exact hctS) (i := 3*jj) (by omega)
    · rw [h0, h2q3cjlz_JOf_c I M mem ct hj]
  · obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
    have h0 := hseg 1 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    refine h2q3cjlz_rd hfr (by omega) ?_ ?_
    · have := h2q3cjlz_dense_at (n := 3*(h2q3cjJobs I M).length) (by push_cast; exact hctS) (i := 3*jj+1) (by omega)
      rwa [← Nat.add_assoc] at this
    · simp [h2q3cjlJOf, h0]
  · obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
    have h0 := hseg 2 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h0
    refine h2q3cjlz_rd hfr (by omega) ?_ ?_
    · have := h2q3cjlz_dense_at (n := 3*(h2q3cjJobs I M).length) (by push_cast; exact hctS) (i := 3*jj+2) (by omega)
      rwa [← Nat.add_assoc] at this
    · simp [h2q3cjlJOf, h0]
  · obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
    have hm2 : (mem (ct+3*jj+2)).toNat = rp := by
      have := hseg 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this, Int.toNat_natCast]
    have hrp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rp jj = rp := hm2
    have hcc := h2q3cjlz_JOf_c I M mem ct hj
    have hi' : i < h2q3cjCnt I M (h2q3cjJobs I M)[jj] := by
      have : i < (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj := hi
      rwa [hcc] at this
    obtain ⟨h1, p, hp', h2, h3⟩ := hall i hi'
    have hA : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).A jj i = p.2 % h2q3cjR I M (h2q3cjJobs I M)[jj].1 := by
      show (mem ((mem (ct+3*jj+2)).toNat+2*i)).toNat = _
      rw [hm2, h2, Int.toNat_natCast]
    rw [hrp, hA]
    refine h2q3cjlz_rd hfr (by omega) ?_ h2
    have := h2q3cjlz_dense_at (n := 2*h2q3cjCnt I M (h2q3cjJobs I M)[jj]) (by push_cast; exact hr2) (i := 2*i) (by omega)
    simpa using this
  · obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
    have hm2 : (mem (ct+3*jj+2)).toNat = rp := by
      have := hseg 2 (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
      rw [this, Int.toNat_natCast]
    have hrp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rp jj = rp := hm2
    have hcc := h2q3cjlz_JOf_c I M mem ct hj
    have hi' : i < h2q3cjCnt I M (h2q3cjJobs I M)[jj] := by
      have : i < (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj := hi
      rwa [hcc] at this
    obtain ⟨h1, p, hp', h2, h3⟩ := hall i hi'
    have hB : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).Bf jj i = I.D.job p.1 % h2q3cjC I M (h2q3cjJobs I M)[jj].1 := by
      show (mem ((mem (ct+3*jj+2)).toNat+2*i+1)).toNat = _
      rw [hm2, h3, Int.toNat_natCast]
    rw [hrp, hB]
    refine h2q3cjlz_rd hfr (by omega) ?_ h3
    have := h2q3cjlz_dense_at (n := 2*h2q3cjCnt I M (h2q3cjJobs I M)[jj]) (by push_cast; exact hr2) (i := 2*i+1) (by omega)
    rwa [← Nat.add_assoc] at this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the numbers of a job (facts for `H2cjlNum`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The shape sum inside `h2q3cjlWQ`. -/
def h2q3cjlzTsum {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu) : ℕ :=
  ((h2q3cjShapes I M).map fun J =>
      (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+h2q3cjDiv M J.e J.d+h2q3cjSpan M J.e J.d).sum

theorem h2q3cjlz_WQ_eq {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (M : H2MMenu) (W : ℕ) (I : H2Q3CIn x hp) :
    h2q3cjlWQ M W I = 4*(h2q3cjHi M (h2q3cjW W x) (h2q3cjShapes I M)+h2q3cjW W x+x.n+
      2*h2q3cjWidth (h2q3cjShapes I M)+24*(h2q3cjJobs I M).length+1024+h2q3cjlMenuSum M+h2q3cjlzTsum I M) := rfl

theorem h2q3cjlz_Hi_ge (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape) :
    h2q3cjBank S+h2q3cjWidth S ≤ h2q3cjHi M w S := by
  unfold h2q3cjHi; omega

section Job

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu) (mem : ℕ → ℤ) (ct : ℕ)

/-- The numbers of job `jj`, against the menu sum and the shape sum. -/
theorem h2q3cjlz_jobfacts (hM : H2cjlMenuPos M) {jj : ℕ} (hj : jj < (h2q3cjJobs I M).length) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj < M.tiles.length ∧
    (1 ≤ h2q3cjRows M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ∧
      1 ≤ h2q3cjInner M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ∧
      1 ≤ h2q3cjCols M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ∧
      1 ≤ h2q3cjRank M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ∧
      1 ≤ h2q3cjScale M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)) ∧
    h2q3cjRows M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)+
      h2q3cjInner M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)+
      h2q3cjCols M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)+
      h2q3cjRank M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)+
      h2q3cjScale M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ≤ h2q3cjlMenuSum M ∧
    (h2q3cjRows M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)*
        h2q3cjCols M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj))^((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj)+
      h2q3cjDiv M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj)+
      h2q3cjSpan M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj) ≤
        h2q3cjlzTsum I M ∧
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj < h2q3cjSpan M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj)
      ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj) ∧
    1 ≤ (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj := by
  have he : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj < M.tiles.length := by
    rw [h2q3cjlz_JOf_e I M mem ct hj]; exact h2q3cjlz_entry_lt I M _
  refine ⟨he, h2q3cjlz_pos_all hM _, h2q3cjlz_menu_le he, ?_, h2q3cjlz_d_lt_span hM _ _ he, ?_⟩
  · have hjS : jj < (h2q3cjShapes I M).length := by simpa [h2q3cjShapes] using hj
    have hmem := List.single_le_sum (l := (h2q3cjShapes I M).map fun J =>
      (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+h2q3cjDiv M J.e J.d+h2q3cjSpan M J.e J.d)
      (fun _ _ => Nat.zero_le _) ((fun J : H2Q3CJShape =>
      (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+h2q3cjDiv M J.e J.d+h2q3cjSpan M J.e J.d) ((h2q3cjShapes I M).getD jj ⟨0,0,0⟩))
      (List.mem_map.2 ⟨_, by rw [List.getD_eq_getElem _ _ hjS]; exact List.getElem_mem hjS, rfl⟩)
    exact hmem
  · rw [h2q3cjlz_JOf_d I M mem ct hj]
    simp [h2q3cjDepth]

end Job

theorem h2q3cjlz_qprp {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    {mem : ℕ → ℤ} {live : Set ℤ} {ct zt r : ℕ} (hBAt : H2Q3CJBAt I M mem live ct zt r)
    {jj : ℕ} (hj : jj < (h2q3cjJobs I M).length) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).qp jj+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj ≤ r ∧
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rp jj+2*(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj ≤ r := by
  obtain ⟨-, -, -, -, hjob⟩ := hBAt
  obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
  have h1 := hseg 1 (by simp)
  have h2 := hseg 2 (by simp)
  simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2
  have hqp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).qp jj = qp := by
    show (mem (ct+3*jj+1)).toNat = qp
    rw [h1, Int.toNat_natCast]
  have hrp : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rp jj = rp := by
    show (mem (ct+3*jj+2)).toNat = rp
    rw [h2, Int.toNat_natCast]
  rw [hqp, hrp, h2q3cjlz_JOf_c I M mem ct hj]
  exact ⟨hq1, hr1⟩

theorem h2q3cjlz_jobfacts2 {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    (mem : ℕ → ℤ) (ct pA pO : ℕ) (hne : pA ≠ pO) (hM : H2cjlMenuPos M) {jj : ℕ} (hj : jj < (h2q3cjJobs I M).length) :
    let J := h2q3cjlJOf M (h2q3cjShapes I M) mem ct
    J.e jj < M.tiles.length ∧ (1 ≤ J.rows jj ∧ 1 ≤ J.inner jj ∧ 1 ≤ J.cols jj ∧ 1 ≤ J.rank jj ∧ 1 ≤ J.scale jj) ∧
    J.rows jj+J.inner jj+J.cols jj+J.rank jj+J.scale jj ≤ h2q3cjlMenuSum M ∧
    (J.rows jj*J.cols jj)^J.d jj+J.scale jj^J.d jj+J.span (h2q3cjlO pA pO) pA jj ≤ h2q3cjlzTsum I M ∧
    J.d jj < J.span (h2q3cjlO pA pO) pA jj ∧ 1 ≤ J.d jj := by
  intro J
  obtain ⟨he, hp5, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts I M mem ct hM hj
  have hsp : J.span (h2q3cjlO pA pO) pA jj = h2q3cjSpan M (J.e jj) (J.d jj) :=
    h2q3cjlJOf_span M (h2q3cjShapes I M) mem ct pA pO hne jj
  refine ⟨he, hp5, hMS, ?_, ?_, hd1⟩
  · rw [hsp]; exact hT
  · rw [hsp]; exact hds


theorem h2q3cjlz_AB {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    {mem : ℕ → ℤ} {live : Set ℤ} {ct zt r : ℕ} (hBAt : H2Q3CJBAt I M mem live ct zt r) (hM : H2cjlMenuPos M)
    {jj : ℕ} (hj : jj < (h2q3cjJobs I M).length) {i : ℕ}
    (hi : i < (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj) :
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).A jj i < (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj^
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj ∧
    (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).Bf jj i < (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj^
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj := by
  obtain ⟨-, -, -, -, hjob⟩ := hBAt
  obtain ⟨qp, rp, hseg, hq1, hq2, hr1, hr2, hall⟩ := hjob jj hj
  have hm2 : (mem (ct+3*jj+2)).toNat = rp := by
    have := hseg 2 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, Int.toNat_natCast]
  have hcc := h2q3cjlz_JOf_c I M mem ct hj
  have hi' : i < h2q3cjCnt I M (h2q3cjJobs I M)[jj] := by rwa [hcc] at hi
  obtain ⟨h1, p, hp', h2, h3⟩ := hall i hi'
  have hA : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).A jj i = p.2 % h2q3cjR I M (h2q3cjJobs I M)[jj].1 := by
    show (mem ((mem (ct+3*jj+2)).toNat+2*i)).toNat = _
    rw [hm2, h2, Int.toNat_natCast]
  have hB : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).Bf jj i = I.D.job p.1 % h2q3cjC I M (h2q3cjJobs I M)[jj].1 := by
    show (mem ((mem (ct+3*jj+2)).toNat+2*i+1)).toNat = _
    rw [hm2, h3, Int.toNat_natCast]
  have hr : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj = h2q3cjRows M (h2q3cjEntry I M (h2q3cjJobs I M)[jj].1) := by
    show h2q3cjRows M ((h2q3cjShapes I M).getD jj ⟨0,0,0⟩).e = _
    rw [h2q3cjlz_shape_get I M hj]
  have hc : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj = h2q3cjCols M (h2q3cjEntry I M (h2q3cjJobs I M)[jj].1) := by
    show h2q3cjCols M ((h2q3cjShapes I M).getD jj ⟨0,0,0⟩).e = _
    rw [h2q3cjlz_shape_get I M hj]
  rw [hA, hB, hr, hc, h2q3cjlz_JOf_d I M mem ct hj]
  obtain ⟨hr1', hc1'⟩ := h2q3cjlz_rows_pos hM (h2q3cjEntry I M (h2q3cjJobs I M)[jj].1)
  exact ⟨Nat.mod_lt _ (Nat.pow_pos hr1'), Nat.mod_lt _ (Nat.pow_pos hc1')⟩

section Num

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {M : H2MMenu} (W : ℕ)
  {lim : Limits} {P : Program} {d pA pO fr lt spc al0 w stage bank width base Pn : ℕ} {mem : ℕ → ℤ}
  {live : Set ℤ} {ct zt r : ℕ}

theorem h2q3cjlz_num (hM : H2cjlMenuPos M) (hne : pA ≠ pO)
    (hcells : 5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12 ≤ Pn)
    (hWQ : h2q3cjlWQ M W I ≤ Pn) (hspace : fr+Pn ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hword : ((4*Pn+1024 : ℕ) : ℤ) ≤ lim.word) (hdepth : d+4 ≤ lim.depth)
    (hBAt : H2Q3CJBAt I M mem live ct zt r) (hr_fr : r+4 ≤ fr)
    (hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length)
    (hbank : bank = h2q3cjBank (h2q3cjShapes I M)) (hwidth : width = h2q3cjWidth (h2q3cjShapes I M))
    (hstage : stage = h2q3cjStage (h2q3cjShapes I M)) (hbase : base = h2q3cjBase (h2q3cjShapes I M))
    (hlt : lt = fr+5*M.tiles.length)
    (hspc : spc = lt+2*(h2q3cjJobs I M).length) (hal0 : al0 = spc+20*(h2q3cjJobs I M).length)
    (hw : w = h2q3cjW W x)
    (hAr : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (rows inner cols rank dep sel : ℕ), 1 ≤ rows → 1 ≤ inner → 1 ≤ cols → 1 ≤ rank →
      (d+1)+1 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
        rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P pA (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] μ r' (1200*(dep+1))
        fun ret μ' live' =>
          ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
            else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
              selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ live' = r')
    (hOi : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (R Cc dep a b : ℕ), 1 ≤ R → 1 ≤ Cc → a < R^dep → b < Cc^dep →
      (d+1)+2 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*(a+b+R+Cc+(R*Cc)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P pO (d+1) [(R : ℤ),(Cc : ℤ),(dep : ℤ),(a : ℤ),(b : ℤ)] μ r'
        (500*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
        fun ret μ' live' => ret = (h2q3cjOIdx R Cc dep a b : ℕ) ∧ μ' = μ ∧ live' = r') :
    H2cjlNum lim P d (fr+Pn) pA pO (h2q3cjlO pA pO) (h2q3cjlTc 1200 500 pA pO)
      (h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (h2q3cjJobs I M).length lt spc al0 w stage base bank width := by
  have hWe := h2q3cjlz_WQ_eq M W I
  have hHiG := h2q3cjlz_Hi_ge M (h2q3cjW W x) (h2q3cjShapes I M)
  have e1 : h2q3cjStage (h2q3cjShapes I M) = 128+2*h2q3cjWidth (h2q3cjShapes I M) := rfl
  have e2 : h2q3cjBase (h2q3cjShapes I M) = h2q3cjStage (h2q3cjShapes I M)+h2q3cjWidth (h2q3cjShapes I M) := rfl
  have e3 : h2q3cjBank (h2q3cjShapes I M) = h2q3cjBase (h2q3cjShapes I M)+11*(h2q3cjShapes I M).length := rfl
  have hwdJ : width = ∑ i ∈ Finset.range (h2q3cjJobs I M).length, (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c i := by
    rw [hwidth, h2q3cjl_width_eq, hL]; rfl
  have hHi := h2q3cjlz_hi M (h2q3cjW W x) (h2q3cjShapes I M) mem ct pA pO bank width hne hbank hwidth
  rw [hL] at hHi
  have hsum : ∑ i ∈ Finset.range (h2q3cjJobs I M).length, (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).blk (h2q3cjlO pA pO) pA (h2q3cjW W x) i =
      (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).bU (h2q3cjlO pA pO) pA (h2q3cjJobs I M).length (h2q3cjW W x) (h2q3cjJobs I M).length := by
    have := h2q3cjlSumU_add (fun i => (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).blk (h2q3cjlO pA pO) pA (h2q3cjW W x) i)
      (h2q3cjJobs I M).length (h2q3cjJobs I M).length le_rfl
    simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero] at this
    exact this.symm
  have h5 := h2q3cjlz_menu_five hM
  subst hw
  refine
    { hB := ?_, hspc := hspc, hal0 := hal0, hwidth := hwdJ, hstage := ?_, hbase := ?_, hbank := ?_, hroom := ?_,
      hHi := ?_, hbig := ?_, hdep := by omega, hsc := ?_, hrank := ?_, hspan := ?_, hob := ?_, hoi := ?_,
      hdd := ?_, hpow := ?_, hlw := ?_, hl3 := ?_, hbj := ?_, hrpl := ?_, hbp := ?_, hArena := ?_, hOidx := ?_ }
  · have : fr+Pn ≤ lim.space := hspace
    exact le_trans (by exact_mod_cast this) hsw
  · omega
  · omega
  · omega
  · omega
  · rw [hsum]; omega
  · omega
  · intro jj hj
    exact (h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj).2.1.2.2.2.2
  · intro jj hj
    exact (h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj).2.1.2.2.2.1
  · intro jj hj
    have := h2q3cjlz_span_ge M ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).e jj) ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj)
    rw [h2q3cjlJOf_span M (h2q3cjShapes I M) mem ct pA pO hne jj]
    exact this
  · intro jj hj
    rw [h2q3cjlJOf_ob M (h2q3cjShapes I M) mem ct pA pO hne jj, h2q3cjlJOf_span M (h2q3cjShapes I M) mem ct pA pO hne jj]
    exact h2q3cjlz_ob_le hM _ _
  · intro jj hj i hi
    rw [h2q3cjlJOf_ob M (h2q3cjShapes I M) mem ct pA pO hne jj, h2q3cjlJOf_span M (h2q3cjShapes I M) mem ct pA pO hne jj,
      h2q3cjlJOf_oi M (h2q3cjShapes I M) mem ct pA pO hne jj i]
    exact le_of_lt (h2q3cjlz_oi_le hM _ _ _ _)
  · intro jj hj
    obtain ⟨he, hp5, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    omega
  · intro jj hj i hi
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    have := Nat.pow_le_pow_right p5 hi
    omega
  · intro jj hj
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    have : 2*(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).scale jj^(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+2 ≤ 4*Pn+1024 := by
      omega
    exact le_trans (by exact_mod_cast this) hword
  · intro jj hj
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    have := Nat.log_le_self 2 ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).scale jj^(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj)
    omega
  · intro jj hj
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    have hq := (h2q3cjlz_qprp I M hBAt hj).1
    have hjl := hj
    omega
  · intro jj hj
    have := (h2q3cjlz_qprp I M hBAt hj).2
    omega
  · intro jj hj
    have := (h2q3cjlz_qprp I M hBAt hj).2
    omega
  · intro jj hj μ r' sel hsel
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    have hspE : (⟨0,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).inner jj,
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rank jj,
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj⟩ : SelectorTileArena).endAddress+1 =
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).span (h2q3cjlO pA pO) pA jj := by
      simp [H2cjlJobs.span, h2q3cjlO, h2q3cjlArenaF]
    have hbig : 4*((⟨0,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).inner jj,
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj,(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rank jj,
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj⟩ : SelectorTileArena).endAddress+
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).inner jj+
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rank jj+
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+100) ≤ 4*Pn+1024 := by omega
    have h := hAr μ r' _ _ _ _ _ sel p1 p2 p3 p4 (by omega) (by push_cast at hword; omega)
      (le_trans (by exact_mod_cast hbig) hword)
    refine h.mono ?_ ?_
    · simp [h2q3cjlTc]
    · rintro ret μ' r'' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      rw [h1]
      rcases (by omega : sel = 0 ∨ sel = 1) with rfl | rfl <;>
        simp [h2q3cjlO, h2q3cjlArenaF]
  · intro jj hj μ r' i hi
    obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS, hT, hds, hd1⟩ := h2q3cjlz_jobfacts2 I M mem ct pA pO hne hM hj
    obtain ⟨hA, hB⟩ := h2q3cjlz_AB I M hBAt hM hj hi
    have g1 : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj^(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj ≤
        ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj*(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj)^
          (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ p3) _
    have g2 : (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj^(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj ≤
        ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj*(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj)^
          (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ p1) _
    have hbig : 4*((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).A jj i+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).Bf jj i+
        (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj+
        ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).rows jj*(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).cols jj)^
          (h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+(h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+100) ≤ 4*Pn+1024 := by
      omega
    have h := hOi μ r' _ _ _ _ _ p1 p3 hA hB (by omega) (by push_cast at hword; omega)
      (le_trans (by exact_mod_cast hbig) hword)
    refine h.mono ?_ ?_
    · exact le_of_eq (by simp [h2q3cjlTc, hne.symm])
    · rintro ret μ' r'' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      rw [h1]
      simp [h2q3cjlO, hne.symm]

end Num

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: `mem[ctx] = x.n` through the pointer chain of `I.At`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The chain `rr → ro → rd → ra2 → ctx` of the rows object, and the context's first word. -/
theorem h2q3cjlb_ctx {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {I : H2Q3CIn x hp} {rr frr : ℕ} (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    ∃ ra2 ctx : ℕ, mem (rr+1) = (I.ro : ℤ) ∧ ((rr+1 : ℕ) : ℤ) ∈ live ∧
      mem (I.ro+1) = (I.rd : ℤ) ∧ ((I.ro+1 : ℕ) : ℤ) ∈ live ∧
      mem (I.rd+1) = (ra2 : ℤ) ∧ ((I.rd+1 : ℕ) : ℤ) ∈ live ∧
      mem (ra2+1) = (ctx : ℤ) ∧ ((ra2+1 : ℕ) : ℤ) ∈ live ∧
      mem ctx = (x.n : ℤ) ∧ (ctx : ℤ) ∈ live ∧
      I.ro+1 < frr ∧ I.rd+1 < frr ∧ ra2+1 < frr ∧ ctx < frr := by
  obtain ⟨hS, hd, hfr, hrf, hOwn, -⟩ := h
  obtain ⟨hS2, hd2, hfd, hrf2, hNat, -⟩ := hOwn
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, -⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hrb, hbf, -⟩ := n5
  have hb0 := Nat.zero_le 0
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨ra, ctx, hS 1 (by simp), sl rr 3 hd 1 (by norm_num), hS2 1 (by simp),
    sl I.ro 6 hd2 1 (by norm_num), n1 1 (by simp), sl I.rd 4 n2 1 (by norm_num),
    cSeg 1 (by simp), sl ra 6 cSpan 1 (by norm_num), ?_, ?_⟩
  · simpa [passContext, slabArgVals, foldedScratchOracleTask] using hCSeg 0 (by simp [passContext, slabArgVals, foldedScratchOracleTask])
  · have hb0 := Nat.zero_le (I.D.tags*(I.D.cols*I.D.count))
    exact ⟨by simpa using sl ctx 14 hCSpan 0 (by norm_num), by omega, by omega, by omega, by omega⟩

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

theorem h2q3cjlb_chain_proof (M : H2MMenu) (ps : PlanStage) : H2cjlChain M ps := by
  intro lim x _ hp hn source plan b hb mem live I rr frr h
  obtain ⟨ra, ctx, -, -, h1, h2, h3, h4, h5, h6, h7, h8, l1, l2, l3, l4⟩ := h2q3cjlb_ctx h
  exact ⟨ra, ctx, h1, h2, l1, h3, h4, l2, h5, h6, l3, h7, h8, l4⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the prologue's reads (`H2cjlPro1Env`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlz_rdseg {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {a n k v : ℕ} {l : List ℤ}
    (hseg : Seg mem a l) (hd : oracleLightDenseSpan live (a : ℤ) (n : ℤ)) (hk : k < l.length) (hkn : k < n)
    (hl : l[k] = (v : ℤ)) (hfr : a+k < lim.space) :
    Rd lim mem live (a+k) v :=
  ⟨hfr, h2q3cjlz_dense_at hd hkn, by rw [hseg k hk, hl]⟩

theorem h2q3cjlz_pro1 {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length} {M : H2MMenu} {ps : PlanStage}
    {lim : Limits} {B : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {r fr fra ra ct zt rr frr jp gt : ℕ} (I : H2Q3CIn x hp)
    (hB : (B : ℤ) ≤ lim.word) (hfrs : fr ≤ lim.space) (hBfr : fr ≤ B) (h4 : 4 ≤ B)
    (hSegR : Seg mem r [(fr : ℤ),(ra : ℤ),(ct : ℤ),(zt : ℤ)]) (hSpanR : oracleLightDenseSpan live (r : ℤ) 4)
    (hfra : fra ≤ r) (hr4 : r+4 ≤ fr)
    (hSegA : Seg mem ra [(fra : ℤ),(rr : ℤ),(((h2q3cjJobs I M).length : ℕ) : ℤ),(jp : ℤ),(gt : ℤ)])
    (hSpanA : oracleLightDenseSpan live (ra : ℤ) 5) (hfrr : frr ≤ ra) (hra5 : ra+5 ≤ fra)
    (hAt : I.At M ps lim hn source plan b hb mem live rr frr)
    (hch : ∃ da ctx : ℕ, mem (I.ro+1) = (I.rd : ℤ) ∧ ((I.ro+1 : ℕ) : ℤ) ∈ live ∧ I.ro+1 < frr ∧
      mem (I.rd+1) = (da : ℤ) ∧ ((I.rd+1 : ℕ) : ℤ) ∈ live ∧ I.rd+1 < frr ∧
      mem (da+1) = (ctx : ℤ) ∧ ((da+1 : ℕ) : ℤ) ∈ live ∧ da+1 < frr ∧
      mem ctx = (x.n : ℤ) ∧ ((ctx : ℕ) : ℤ) ∈ live ∧ ctx < frr) :
    ∃ da ctx : ℕ, H2cjlPro1Env lim B (h2q3cjlInit b r fr mem live) r ra ct zt rr (h2q3cjJobs I M).length jp gt
      I.ro I.rd da ctx x.n := by
  obtain ⟨da, ctx, c1, l1, b1, c2, l2, b2, c3, l3, b3, c4, l4, b4⟩ := hch
  obtain ⟨hs3, hd3, hfro, hrr3, -, -⟩ := hAt
  refine ⟨da, ctx, ?_⟩
  have rA : ∀ k, k < 4 → ∀ v, ([(fr : ℤ),(ra : ℤ),(ct : ℤ),(zt : ℤ)] : List ℤ)[k]? = some (v : ℤ) → True := fun _ _ _ _ => trivial
  refine
    { hB := hB, h1 := rfl,
      a1 := h2q3cjlz_rdseg (k := 1) hSegR hSpanR (by simp) (by norm_num) (by simp) (by omega),
      a2 := h2q3cjlz_rdseg (k := 2) hSegR hSpanR (by simp) (by norm_num) (by simp) (by omega),
      a3 := h2q3cjlz_rdseg (k := 3) hSegR hSpanR (by simp) (by norm_num) (by simp) (by omega),
      b1 := h2q3cjlz_rdseg (k := 1) hSegA hSpanA (by simp) (by norm_num) (by simp) (by omega),
      b2 := h2q3cjlz_rdseg (k := 2) hSegA hSpanA (by simp) (by norm_num) (by simp) (by omega),
      b3 := h2q3cjlz_rdseg (k := 3) hSegA hSpanA (by simp) (by norm_num) (by simp) (by omega),
      b4 := h2q3cjlz_rdseg (k := 4) hSegA hSpanA (by simp) (by norm_num) (by simp) (by omega),
      c1 := h2q3cjlz_rdseg (k := 1) hs3 hd3 (by simp) (by norm_num) (by simp) (by omega),
      c2 := ⟨by omega, l1, c1⟩, c3 := ⟨by omega, l2, c2⟩, c4 := ⟨by omega, l3, c3⟩, c5 := ⟨by omega, l4, c4⟩,
      hbd := ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, h4⟩ }

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the time of one round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjl_log_pow_le {x d m : ℕ} (hx : x < 2^m) (hd : 0 < d) : Nat.log 2 (x^d) < d*m + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx0
  · simp [zero_pow hd.ne']
  · have h1 : x^d < 2^(m*d) := by
      rw [pow_mul]; exact Nat.pow_lt_pow_left hx hd.ne'
    have := (Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).2 h1
    rw [mul_comm]; omega

theorem h2q3cjl_log_le {x d m : ℕ} (hx : x < 2^m) (hd : 0 < d) : Nat.log 2 (x^d) ≤ d*m := by
  have := h2q3cjl_log_pow_le hx hd; omega

/-- The time of the round of job `jj` is `O((c+1)(d+1)²)` with a constant from the menu
(arena clock `1200·(dep+1)`, output-index clock `500·(dep+1)·(log(a+1)+log(b+1)+2)`). -/
theorem h2q3cjl_rcost_le {J : H2cjlJobs} {O Tc : ℕ → List ℕ → ℕ} {pA pO Lm jj : ℕ}
    (hTa : ∀ vals, Tc pA vals = 1200*(vals.getD 4 0+1))
    (hTo : ∀ vals, Tc pO vals = 500*(vals.getD 2 0+1)*(Nat.log 2 (vals.getD 3 0+1)+Nat.log 2 (vals.getD 4 0+1)+2))
    (hsc : J.scale jj < 2^Lm) (hrows : J.rows jj < 2^Lm) (hcols : J.cols jj < 2^Lm)
    (hA : ∀ i < J.c jj, J.A jj i < J.rows jj^J.d jj) (hB : ∀ i < J.c jj, J.Bf jj i < J.cols jj^J.d jj)
    (hd : 0 < J.d jj) :
    J.rcost O Tc pA pO jj ≤ (4600+1100*Lm)*((J.c jj+1)*(J.d jj+1)^2) := by
  unfold H2cjlJobs.rcost
  simp only [hTa, hTo, List.getD_cons_succ, List.getD_cons_zero]
  set d := J.d jj with hdd
  set c := J.c jj
  have hX : 1 ≤ (d+1)^2 := Nat.one_le_pow _ _ (by omega)
  have hsl : Nat.log 2 (J.scale jj^d) ≤ d*Lm := h2q3cjl_log_le hsc hd
  have hterm : ∀ i ∈ Finset.range c, 500*(d+1)*(Nat.log 2 (J.A jj i+1)+Nat.log 2 (J.Bf jj i+1)+2)+40 ≤
      1040*(Lm+1)*(d+1)^2 := by
    intro i hi
    have hi := Finset.mem_range.1 hi
    have h1 : Nat.log 2 (J.A jj i+1) ≤ d*Lm :=
      le_trans (Nat.log_mono_right (hA i hi)) (h2q3cjl_log_le hrows hd)
    have h2 : Nat.log 2 (J.Bf jj i+1) ≤ d*Lm :=
      le_trans (Nat.log_mono_right (hB i hi)) (h2q3cjl_log_le hcols hd)
    have h3 : 500*(d+1)*(Nat.log 2 (J.A jj i+1)+Nat.log 2 (J.Bf jj i+1)+2) ≤ 500*(d+1)*(2*d*Lm+2) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    have h4 : 500*(d+1)*(2*d*Lm+2) ≤ 1000*(Lm+1)*(d+1)^2 := by nlinarith [Nat.zero_le (d*Lm), Nat.zero_le Lm, Nat.zero_le d]
    nlinarith
  have hS : ∑ i ∈ Finset.range c, (500*(d+1)*(Nat.log 2 (J.A jj i+1)+Nat.log 2 (J.Bf jj i+1)+2)+40) ≤
      c*(1040*(Lm+1)*(d+1)^2) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    simp
  have h5 : 20*d+20*Nat.log 2 (J.scale jj^d) ≤ 20*(Lm+1)*(d+1)^2 := by nlinarith [Nat.zero_le (d*Lm)]
  have h6 : 400+(600+1200*(d+1)+1200*(d+1)) ≤ 3400*(d+1)^2 := by nlinarith
  nlinarith [Nat.zero_le (c*(Lm*(d+1)^2)), Nat.zero_le (Lm*(d+1)^2)]

/-- The total clock of `h2q3cjlBody_iends`, in the time measure `log n + 1 + L + #menu + Σ_j (c_j+1)(d_j+1)²`
(here `L = #jobs`, the sum over the jobs `jj < L`). -/
theorem h2q3cjl_body_cost_le {J : H2cjlJobs} {O Tc : ℕ → List ℕ → ℕ} {pA pO Lm L n len : ℕ}
    (hTa : ∀ vals, Tc pA vals = 1200*(vals.getD 4 0+1))
    (hTo : ∀ vals, Tc pO vals = 500*(vals.getD 2 0+1)*(Nat.log 2 (vals.getD 3 0+1)+Nat.log 2 (vals.getD 4 0+1)+2))
    (hsc : ∀ jj < L, J.scale jj < 2^Lm) (hrows : ∀ jj < L, J.rows jj < 2^Lm)
    (hcols : ∀ jj < L, J.cols jj < 2^Lm)
    (hA : ∀ jj < L, ∀ i < J.c jj, J.A jj i < J.rows jj^J.d jj)
    (hB : ∀ jj < L, ∀ i < J.c jj, J.Bf jj i < J.cols jj^J.d jj)
    (hd : ∀ jj < L, 0 < J.d jj) :
    700+20*Nat.log 2 n+100*len+60*L+
        (((∑ u ∈ Finset.range L, ((v 7 : Expr).cost+J.rcost O Tc pA pO (L-1-u)+7))+(v 7 : Expr).cost+5)+300) ≤
      (5700+1100*Lm)*(Nat.log 2 n+1+L+len+∑ jj ∈ Finset.range L, (J.c jj+1)*(J.d jj+1)^2) := by
  have hv : (v 7 : Expr).cost = 1 := by simp [Expr.cost]
  have hr : ∀ u ∈ Finset.range L, (v 7 : Expr).cost+J.rcost O Tc pA pO (L-1-u)+7 ≤
      8+(4600+1100*Lm)*((J.c (L-1-u)+1)*(J.d (L-1-u)+1)^2) := by
    intro u hu
    have hu := Finset.mem_range.1 hu
    have hj : L-1-u < L := by omega
    have := h2q3cjl_rcost_le (J := J) (O := O) (Tc := Tc) (pA := pA) (pO := pO) (Lm := Lm) (jj := L-1-u)
      hTa hTo (hsc _ hj) (hrows _ hj) (hcols _ hj) (hA _ hj) (hB _ hj) (hd _ hj)
    omega
  have h1 := Finset.sum_le_sum hr
  rw [Finset.sum_add_distrib (f := fun _ => 8), Finset.sum_const, Finset.card_range, ← Finset.mul_sum] at h1
  have h2 : ∑ u ∈ Finset.range L, (J.c (L-1-u)+1)*(J.d (L-1-u)+1)^2 =
      ∑ jj ∈ Finset.range L, (J.c jj+1)*(J.d jj+1)^2 :=
    Finset.sum_range_reflect (fun jj => (J.c jj+1)*(J.d jj+1)^2) L
  rw [h2] at h1
  set S := ∑ jj ∈ Finset.range L, (J.c jj+1)*(J.d jj+1)^2
  rw [hv] at h1 ⊢
  simp only [smul_eq_mul] at h1
  nlinarith [Nat.zero_le (Lm*S), Nat.zero_le (Lm*(Nat.log 2 n)), Nat.zero_le (Lm*L), Nat.zero_le (Lm*len), Nat.zero_le Lm]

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

set_option maxHeartbeats 1000000 in
/-- The incidence count, with the envelope's slack `n^δ` to spare. -/
theorem h2q3cjlb_incSlack (M : H2MMenu) : ∃ C : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      ((∑ z, (O.route z).card : ℕ) : ℝ)*((parN (foldedScratchOracleTask.pars x) : ℝ)^h2EnvSlack) ≤
        (C : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  refine ⟨⌈M.rowC⌉₊,fun x _ hp D O hReg hInv => ?_⟩
  have hI := (hInv hReg).2.2
  set pars := foldedScratchOracleTask.pars x with hpars
  obtain ⟨hN,hs,hp2,hpb⟩ := hReg
  have hnx : parN pars = x.n := rfl
  set n := parN pars with hn
  set p := parP pars with hpdef
  have hb0 : fullFoldWitnessBlockExponent+1/10^14 ≤ 1 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hbpos : 0 < fullFoldWitnessBlockExponent+1/10^14 := by
    unfold fullFoldWitnessBlockExponent; norm_num
  have hn1 : 1 ≤ n := by
    by_contra h
    have h0 : n = 0 := by omega
    have : (p : ℝ) ≤ 0 := by
      have := hpb
      rw [h0, Nat.cast_zero, Real.zero_rpow hbpos.ne'] at this
      exact_mod_cast this
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hpn : p ≤ n := by
    have h1 : (p : ℝ) ≤ n := hpb.trans (by
      calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hnR hb0
        _ = n := Real.rpow_one _)
    exact_mod_cast h1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hφ : 0 ≤ h2Phase pars := by
    unfold h2Phase
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ p by omega))
  set φ := h2Phase pars with hφdef
  have hb : 0 ≤ fullFoldWitnessBlockExponent := by unfold fullFoldWitnessBlockExponent; positivity
  have hrate : M.rate ≤ savedHighSparseReadBudget+1/10^10 := M.hRate
  have hE1 : savedHighSparseIncidenceExponent φ M.rate ≤
      savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) := by
    unfold savedHighSparseIncidenceExponent
    nlinarith [mul_le_mul_of_nonneg_left hrate (add_nonneg hb hφ)]
  have hE2 : savedHighSparseIncidenceExponent φ (savedHighSparseReadBudget+1/10^10) ≤
      savedHighSparsePerTrialReadExponent φ := by
    have h1 := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget 0 hφ le_rfl
      (by norm_num)
    simp only [savedHighSparseIncidenceExponent, savedHighSparsePerTrialReadExponent,
      savedHighSparseReadBudget, savedFullFoldPhaseSavings] at *
    norm_num [fullFoldWitnessBlockExponent, fullFoldWitnessPrimeRounds] at *
    nlinarith
  have hEnv : (n : ℝ)^(savedHighSparsePerTrialReadExponent φ+h2EnvSlack) ≤ (h2Env pars : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    have h0 : (0 : ℝ) ≤ (parN pars : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    linarith
  have hP : (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate+h2EnvSlack) ≤ (h2Env pars : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hnR (by linarith)).trans hEnv
  have hC : M.rowC ≤ (⌈M.rowC⌉₊ : ℝ) := Nat.le_ceil _
  have hRC := M.hRowC
  have hn0 : (0 : ℝ) < n := by linarith
  have hsl : (0 : ℝ) < (n : ℝ)^h2EnvSlack := by positivity
  have hpos : (0 : ℝ) ≤ (n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate+h2EnvSlack) := by positivity
  calc ((∑ z, (O.route z).card : ℕ) : ℝ)*((n : ℝ)^h2EnvSlack)
      ≤ (M.rowC*(n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate))*((n : ℝ)^h2EnvSlack) :=
        mul_le_mul_of_nonneg_right hI hsl.le
    _ = M.rowC*(n : ℝ)^(savedHighSparseIncidenceExponent φ M.rate+h2EnvSlack) := by
        rw [mul_assoc, ← Real.rpow_add hn0]
    _ ≤ (⌈M.rowC⌉₊ : ℝ)*(h2Env pars : ℝ) := mul_le_mul hC hP hpos (by positivity)
    _ ≤ _ := by
        have : (0 : ℝ) ≤ (⌈M.rowC⌉₊ : ℝ) := by positivity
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
# H2 / Q3, c1' `jobs`, JC: the total width with the envelope's slack to spare
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjlb_widthSlack (M : H2MMenu) : ∃ C : ℕ,
    ∀ (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (I : H2Q3CIn x hp) (rr frr : ℕ),
      I.At M ps lim hn source plan b hb mem live rr frr →
      h2Regular M.N (foldedScratchOracleTask.pars x) →
      (h2q3cjWidth (h2q3cjShapes I M) : ℝ)*((x.n : ℝ)^h2EnvSlack) ≤
        (C : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
  obtain ⟨C, hC⟩ := h2q3cjlb_incSlack M
  refine ⟨C, fun ps lim x _ hp hn source plan b hb mem live I rr frr h hReg => ?_⟩
  have hR := h2q3ctk_rows_of I h
  have h' := h
  obtain ⟨-, -, -, -, hOwn, -⟩ := h
  obtain ⟨-, -, -, -, -, -, hInv, hT⟩ := hOwn
  obtain ⟨hinj, -, -, -, -, -, -, -, hrt, -, -, -, -, -, -, -, -⟩ := hT
  have hnd : ∀ z, (I.rl z).Nodup := fun z => (hrt z).2.2.2.2.1
  have hrr : ∀ z g, g ∈ I.O.route z ↔ ∃ s ∈ I.rl z, I.gs s = g := fun z g => (hrt z).2.2.2.2.2 g
  have hcard := h2q3cr_route_card hinj hnd hrr
  have hinc := hC x hp I.D I.O hReg hInv
  have hw : h2q3cjWidth (h2q3cjShapes I M) ≤ ∑ z, (I.O.route z).card := by
    rw [hcard, h2q3cjlb_widthF h']
    exact h2q3ctk_width_le I hR
  have hsl : (0 : ℝ) ≤ (x.n : ℝ)^h2EnvSlack := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw' := (Nat.cast_le (α := ℝ)).2 hw
  exact (mul_le_mul_of_nonneg_right hw' hsl).trans hinc

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: elementary analysis for the layout clock

* `(log₂ m+2)² ≤ 16·m` (`m ≥ 1`);
* for every `ε > 0` a constant `A` with `(log₂ n+1)² ≤ A·n^ε` (`n ≥ 1`).
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3cjlb_sq_two_pow (t : ℕ) : (t+2)^2 ≤ 16*2^t := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · norm_num
    · rw [pow_succ 2 t]
      nlinarith

theorem h2q3cjlb_sq_log (m : ℕ) (hm : 1 ≤ m) : (Nat.log 2 m+2)^2 ≤ 16*m := by
  have h := h2q3cjlb_sq_two_pow (Nat.log 2 m)
  have h2 : 2^(Nat.log 2 m) ≤ m := Nat.pow_log_le_self 2 (by omega)
  omega

theorem h2q3cjlb_log_rpow (ε : ℝ) (hε : 0 < ε) : ∃ A : ℕ, ∀ n : ℕ, 1 ≤ n →
    (((Nat.log 2 n : ℕ) : ℝ)+1)^2 ≤ (A : ℝ)*(n : ℝ)^ε := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := ε*Real.log 2/2 with hc
  have hcpos : 0 < c := by positivity
  refine ⟨⌈(1/c+1)^2⌉₊, fun n hn => ?_⟩
  set t : ℝ := ((Nat.log 2 n : ℕ) : ℝ) with ht
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  -- n^ε ≥ exp (t * ε * log 2) 
  have h2n : (2 : ℝ)^(Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnε : Real.exp (2*c*t) ≤ (n : ℝ)^ε := by
    have h1 : (2 : ℝ)^(t*ε) ≤ (n : ℝ)^ε := by
      calc (2 : ℝ)^(t*ε) = ((2 : ℝ)^t)^ε := by rw [Real.rpow_mul (by norm_num)]
        _ ≤ (n : ℝ)^ε := by
          apply Real.rpow_le_rpow (by positivity) _ hε.le
          rw [ht, Real.rpow_natCast]; exact h2n
    have h2 : (2 : ℝ)^(t*ε) = Real.exp (2*c*t) := by
      rw [Real.rpow_def_of_pos (by norm_num)]
      congr 1; rw [hc]; ring
    rw [← h2]; exact h1
  have he : Real.exp (2*c*t) = (Real.exp (c*t))^2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hz : c*t ≤ Real.exp (c*t) := by
    have := Real.add_one_le_exp (c*t); linarith
  have h1 : 1 ≤ Real.exp (c*t) := Real.one_le_exp (by positivity)
  have hb : t+1 ≤ (1/c+1)*Real.exp (c*t) := by
    have : t ≤ (1/c)*Real.exp (c*t) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hcpos]; nlinarith
    nlinarith
  calc (t+1)^2 ≤ ((1/c+1)*Real.exp (c*t))^2 := pow_le_pow_left₀ (by positivity) hb 2
    _ = (1/c+1)^2*Real.exp (2*c*t) := by rw [mul_pow, he]
    _ ≤ (⌈(1/c+1)^2⌉₊ : ℝ)*Real.exp (2*c*t) := by
        apply mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left hnε (by positivity)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: the regular clock of the layout's per-job charge

`Σ_jobs (depth+1)² ≤ K·(env+1)` on the regular set: per record `s` of group `g`,
`NR·NC ≤ grid_g` (`h2q3cc_rec`) and `(depth+1)² ≤ 16·keys ≤ 16·keys^W` (`W ≥ 1`), so
`h2q3c_denseBase` with `fuel g = 16·keys g` applies.
-/

set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- A sum over the jobs of a function of the record is the grid-weighted sum over the records. -/
theorem h2q3cjlb_jobs_sum (f : Fin I.ng → ℕ) :
    ((h2q3cjJobs I M).map fun q => f q.1).sum = ∑ s, h2q3cjNR I M s*h2q3cjNC I M s*f s := by
  unfold h2q3cjJobs
  rw [List.map_flatMap, h2q3ctb_sum_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro s _
  rw [List.map_flatMap, h2q3ctb_sum_flatMap]
  have h1 : ∀ rb : ℕ, (((List.range (h2q3cjNC I M s)).map fun cb => (s,rb,cb)).map fun q => f q.1).sum
      = h2q3cjNC I M s*f s := by
    intro rb
    simp [List.map_map, Function.comp_def]
  simp only [h1]
  simp [Nat.mul_assoc]

end

theorem h2q3cjlb_dEnv (M : H2MMenu) : ∃ K : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (I : H2Q3CIn x hp),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M I.O →
      Function.Injective I.gs → (∀ s, (I.rw s).length ≤ I.O.rows (I.gs s)) →
      ((h2q3cjShapes I M).map fun J => (J.d+1)^2).sum ≤
        K*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  obtain ⟨K1,hK1,hD⟩ := h2q3c_denseBase M (fun _ => 16) (fun _ => by norm_num)
  refine ⟨⌈K1⌉₊, fun x _ hp I hReg hInv hinj hrw => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  let πg : Fin I.O.groups → Fin M.entries.length := fun g => ⟨I.O.entry g, hvalid g⟩
  have hrec := fun s => h2q3cc_rec I M hReg hInv hrw s (πg (I.gs s)) rfl
  have hsh : (h2q3cjShapes I M).map (fun J => (J.d+1)^2) =
      (h2q3cjJobs I M).map fun q => (h2q3cjDepth I M q.1+1)^2 := by
    simp [h2q3cjShapes, List.map_map, Function.comp_def]
  rw [hsh, h2q3cjlb_jobs_sum I M (fun s => (h2q3cjDepth I M s+1)^2)]
  have hS : ∑ s, h2q3cjNR I M s*h2q3cjNC I M s*(h2q3cjDepth I M s+1)^2 ≤
      ∑ g, h2q3ccGrid M I.O g (πg g)*(16*I.O.keys g) := by
    refine le_trans (Finset.sum_le_sum fun s _ => ?_) (h2q3cc_sum_inj hinj
      (fun g => h2q3ccGrid M I.O g (πg g)*(16*I.O.keys g)))
    obtain ⟨hk,hG,-,-,-⟩ := hrec s
    refine Nat.mul_le_mul hG ?_
    -- (depth+1)^2 ≤ 16 keys
    unfold h2q3cjDepth
    have h1 := h2q3ctk_log_le (h2q3cjInner M (h2q3cjEntry I M s)) (h2q3cjKeys I s)
    have h2 := h2q3cjlb_sq_log (I.O.keys (I.gs s)) hk
    have h3 : Nat.log (h2q3cjInner M (h2q3cjEntry I M s)) (h2q3cjKeys I s)+1+1 ≤
        Nat.log 2 (I.O.keys (I.gs s))+2 := by
      unfold h2q3cjKeys at h1 ⊢; omega
    calc _ ≤ (Nat.log 2 (I.O.keys (I.gs s))+2)^2 := Nat.pow_le_pow_left h3 2
      _ ≤ _ := h2
  have h1 := hD x hp I.D I.O (fun g => h2q3ccGrid M I.O g (πg g)) (fun g => 16*I.O.keys g) hReg hInv
    (fun g π hπ => by
      have e : πg g = π := Fin.ext hπ
      refine ⟨by rw [e]; exact le_rfl, ?_⟩
      have hk := ((hEnt π).1 g hπ).1
      have hW1 : (1 : ℝ) ≤ (M.entries.get π).base.W := by
        have := (M.entries.get π).base.hs
        have := (M.entries.get π).base.hb
        linarith
      have hk1 : (1 : ℝ) ≤ I.O.keys g := by exact_mod_cast hk
      have hkW : (I.O.keys g : ℝ) ≤ (I.O.keys g : ℝ)^(M.entries.get π).base.W :=
        Real.self_le_rpow_of_one_le hk1 hW1
      have hD1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^(M.entries.get π).base.δ :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (M.entries.get π).base.hδ.le
      push_cast
      have : (0 : ℝ) ≤ (I.O.keys g : ℝ) := by positivity
      nlinarith [mul_le_mul hD1 hkW this (by positivity)])
  have hB := h2q3cc_base_le_env hReg
  have hB0 := h2q3cc_base_nonneg (foldedScratchOracleTask.pars x)
  have hc : K1 ≤ (⌈K1⌉₊ : ℝ) := Nat.le_ceil _
  have hS' := (Nat.cast_le (α := ℝ)).2 hS
  have : ((∑ s, h2q3cjNR I M s*h2q3cjNC I M s*(h2q3cjDepth I M s+1)^2 : ℕ) : ℝ) ≤
      (⌈K1⌉₊ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
    calc _ ≤ K1*h2q3ccBase (foldedScratchOracleTask.pars x) := hS'.trans h1
      _ ≤ (⌈K1⌉₊ : ℝ)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) :=
          mul_le_mul hc hB hB0 (by positivity)
      _ ≤ _ := by nlinarith [(by positivity : (0 : ℝ) ≤ (⌈K1⌉₊ : ℝ))]
  exact_mod_cast this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: the polynomial bound of the layout's cells, numbers and time measure

With `K = polyBound 64 32 [n]` (`h2q3ctkK`): `5·#menu+22L+width+12`, `WQ` and `Tm` are all at most
the explicit polynomial `h2q3cjlBig M W n`, on every `I.At` input.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The scale of an entry is at most the menu sum plus one. -/
theorem h2q3cjlb_scale_le (M : H2MMenu) (e : ℕ) : h2q3cjScale M e ≤ h2q3cjlMenuSum M+1 := by
  unfold h2q3cjScale h2q3cjlMenuSum
  cases h : M.tiles[e]? with
  | none => simp
  | some a =>
    simp only [Option.map_some, Option.getD_some]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun t : SelectorArenaMenuAction =>
      t.rows+t.inner+t.cols+t.rank+t.formula.scale.toNat) (List.mem_of_getElem? h))
    omega

/-- The bound on a division constant `scale^d`, `d ≤ log₂ K+1`. -/
def h2q3cjlDB (M : H2MMenu) (K : ℕ) : ℕ :=
  (h2q3cjlMenuSum M+2)*(K+1)^(Nat.log 2 (h2q3cjlMenuSum M+2)+1)

theorem h2q3cjlb_div_le (M : H2MMenu) (e d K : ℕ) (hd : d ≤ Nat.log 2 K+1) :
    h2q3cjDiv M e d ≤ h2q3cjlDB M K := by
  set A := h2q3cjlMenuSum M+2 with hA
  have hs := h2q3cjlb_scale_le M e
  have hA1 : 1 ≤ A := by omega
  unfold h2q3cjDiv h2q3cjlDB
  calc h2q3cjScale M e^d ≤ A^d := Nat.pow_le_pow_left (by omega) d
    _ ≤ A^(Nat.log 2 K+1) := Nat.pow_le_pow_right hA1 hd
    _ = A*A^(Nat.log 2 K) := by rw [pow_succ]; ring
    _ ≤ A*(K+1)^(Nat.log 2 A+1) := Nat.mul_le_mul_left _ (h2q3ctk_pow_log A K hA1)

theorem h2q3cjlb_rc_le (M : H2MMenu) (e d K : ℕ) (hd : d ≤ Nat.log 2 K+1) :
    (h2q3cjRows M e*h2q3cjCols M e)^d ≤ h2q3ctkSB M K := by
  have hQ := h2q3ctk_Q M e
  have hQ1 : 1 ≤ 4*h2q3ctkQ M := by unfold h2q3ctkQ; omega
  refine le_trans ?_ (h2q3ctk_E_le M d K hd)
  have h1 : h2q3cjRows M e*h2q3cjCols M e ≤ 4*h2q3ctkQ M := by omega
  calc (h2q3cjRows M e*h2q3cjCols M e)^d ≤ (4*h2q3ctkQ M)^d := Nat.pow_le_pow_left h1 d
    _ ≤ _ := Nat.pow_le_pow_right hQ1 (by omega)

section Fns

variable (M : H2MMenu) (W : ℕ)

def h2q3cjlK2 (n : ℕ) : ℕ := h2q3ctkK n*h2q3ctkK n

def h2q3cjlCells (n : ℕ) : ℕ := 5*M.tiles.length+22*h2q3cjlK2 n+h2q3ctkK n+12

def h2q3cjlWQb (n : ℕ) : ℕ :=
  4*(128+h2q3ctkHB M W n+h2q3ctkW W n+n+2*h2q3ctkK n+24*h2q3cjlK2 n+1024+h2q3cjlMenuSum M+
    h2q3cjlK2 n*(2*h2q3ctkS M n+h2q3cjlDB M (h2q3ctkK n)))

def h2q3cjlTmb (n : ℕ) : ℕ :=
  n+1+h2q3cjlK2 n+M.tiles.length+(h2q3ctkK n+2)^2*(h2q3ctkK n+h2q3cjlK2 n)

def h2q3cjlBig (n : ℕ) : ℕ := h2q3cjlCells M n+h2q3cjlWQb M W n+h2q3cjlTmb M n

theorem h2q3cjlb_pbBig : h2q3ctkPB (h2q3cjlBig M W) := by
  have hK := h2q3ctk_pbK
  have hK2 : h2q3ctkPB (h2q3cjlK2) := h2q3ctk_pb_mul hK hK
  have hc := @h2q3ctk_pb_const
  have hDB : h2q3ctkPB fun n => h2q3cjlDB M (h2q3ctkK n) :=
    h2q3ctk_pb_mul (hc _) (h2q3ctk_pb_pow (h2q3ctk_pb_add hK (hc 1)) _)
  have hCells : h2q3ctkPB (h2q3cjlCells M) :=
    h2q3ctk_pb_add (h2q3ctk_pb_add (h2q3ctk_pb_add (hc _) (h2q3ctk_pb_mul (hc 22) hK2)) hK) (hc 12)
  have hWQ : h2q3ctkPB (h2q3cjlWQb M W) := by
    refine h2q3ctk_pb_mul (hc 4) ?_
    refine h2q3ctk_pb_add ?_ (h2q3ctk_pb_mul hK2
      (h2q3ctk_pb_add (h2q3ctk_pb_mul (hc 2) (h2q3ctk_pbS M)) hDB))
    refine h2q3ctk_pb_add ?_ (hc _)
    refine h2q3ctk_pb_add ?_ (hc _)
    refine h2q3ctk_pb_add ?_ (h2q3ctk_pb_mul (hc 24) hK2)
    refine h2q3ctk_pb_add ?_ (h2q3ctk_pb_mul (hc 2) hK)
    refine h2q3ctk_pb_add ?_ h2q3ctk_pb_id
    refine h2q3ctk_pb_add ?_ (h2q3ctk_pb_w W)
    exact h2q3ctk_pb_add (hc 128) (h2q3ctk_pbHB M W)
  have hTm : h2q3ctkPB (h2q3cjlTmb M) := by
    refine h2q3ctk_pb_add ?_ (h2q3ctk_pb_mul (h2q3ctk_pb_pow (h2q3ctk_pb_add hK (hc 2)) 2)
      (h2q3ctk_pb_add hK hK2))
    refine h2q3ctk_pb_add ?_ (hc _)
    refine h2q3ctk_pb_add ?_ hK2
    exact h2q3ctk_pb_add h2q3ctk_pb_id (hc 1)
  exact h2q3ctk_pb_add (h2q3ctk_pb_add hCells hWQ) hTm

end Fns

section Main

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
  {I : H2Q3CIn x hp} {rr frr : ℕ}

local notation "𝕊" => h2q3cjShapes I M
local notation "𝕨" => h2q3cjW W x
local notation "𝕃" => h2q3cjJobs I M
local notation "𝕂" => h2q3ctkK x.n

theorem h2q3cjlb_shape_d (h : I.At M ps lim hn source plan b hb mem live rr frr)
    {sh : H2Q3CJShape} (hs : sh ∈ 𝕊) : sh.d ≤ Nat.log 2 𝕂+1 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hs
  exact h2q3cjlb_depth h hq

theorem h2q3cjlb_cells (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    5*M.tiles.length+22*(𝕃).length+h2q3cjWidth 𝕊+12 ≤ h2q3cjlCells M x.n := by
  have := h2q3cjlb_total h
  have := h2q3cjlb_width h
  unfold h2q3cjlCells h2q3cjlK2
  omega

theorem h2q3cjlb_WQ (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3cjlWQ M W I ≤ h2q3cjlWQb M W x.n := by
  have hHi := h2q3cjlb_hi (W := W) h
  have hHi0 : 128 ≤ h2q3cjHi M 𝕨 𝕊 := by
    unfold h2q3cjHi h2q3cjBank h2q3cjBase h2q3cjStage; omega
  have hT := h2q3cjlb_total h
  have hw := h2q3cjlb_width h
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  have hs : ((𝕊).map fun J => (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+h2q3cjDiv M J.e J.d+
      h2q3cjSpan M J.e J.d).sum ≤ (𝕊).length*(2*h2q3ctkS M x.n+h2q3cjlDB M 𝕂) := by
    have := List.sum_le_card_nsmul ((𝕊).map fun J => (h2q3cjRows M J.e*h2q3cjCols M J.e)^J.d+
      h2q3cjDiv M J.e J.d+h2q3cjSpan M J.e J.d) (2*h2q3ctkS M x.n+h2q3cjlDB M 𝕂)
      (fun y hy => by
        obtain ⟨sh, hsh, rfl⟩ := List.mem_map.1 hy
        have hd := h2q3cjlb_shape_d h hsh
        have a1 := h2q3cjlb_rc_le M sh.e sh.d _ hd
        have a2 := h2q3cjlb_div_le M sh.e sh.d _ hd
        have a3 := h2q3ctk_span_K M sh.e sh.d _ hd
        unfold h2q3ctkS
        omega)
    simpa using this
  have h1 : (𝕊).length*(2*h2q3ctkS M x.n+h2q3cjlDB M 𝕂) ≤
      h2q3cjlK2 x.n*(2*h2q3ctkS M x.n+h2q3cjlDB M 𝕂) := by
    rw [hL]; exact Nat.mul_le_mul_right _ hT
  have e := h2q3ctk_w_eq (W := W) (x := x)
  have hT' : (𝕃).length ≤ h2q3cjlK2 x.n := hT
  unfold h2q3cjlWQ h2q3cjlWQb
  omega

theorem h2q3cjlb_Tm (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    h2q3cjlTm M I ≤ h2q3cjlTmb M x.n := by
  have hT := h2q3cjlb_total h
  have hw := h2q3cjlb_width h
  have hL : (𝕊).length = (𝕃).length := h2q3ctu_shapes_length
  have hlog : Nat.log 2 x.n ≤ x.n := Nat.log_le_self 2 x.n
  have hlogK : Nat.log 2 𝕂 ≤ 𝕂 := Nat.log_le_self 2 _
  have hM : ((𝕊).map fun J => (J.c+1)*(J.d+1)^2).sum ≤
      ((𝕊).map fun J => (J.c+1)*(𝕂+2)^2).sum := by
    apply List.sum_le_sum
    intro J hJ
    have hd := h2q3cjlb_shape_d h hJ
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hE : ((𝕊).map fun J => (J.c+1)*(𝕂+2)^2).sum = (h2q3cjWidth 𝕊+(𝕊).length)*(𝕂+2)^2 := by
    rw [List.sum_map_mul_right]
    congr 1
    unfold h2q3cjWidth
    rw [List.sum_map_add]
    simp
  have hT' : (𝕃).length ≤ h2q3cjlK2 x.n := hT
  have h2 : (h2q3cjWidth 𝕊+(𝕊).length)*(𝕂+2)^2 ≤ (𝕂+2)^2*(𝕂+h2q3cjlK2 x.n) := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  unfold h2q3cjlTm h2q3cjlTmb
  omega

end Main

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC: the layout's time measure on the regular set
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjlb_logK (n : ℕ) :
    Nat.log 2 (h2q3ctkK n) ≤ 2*h2Q3VolK+h2Q3VolK*Nat.log 2 n := by
  have h1 : n+1 ≤ 2^(Nat.log 2 n+1) := (Nat.lt_pow_succ_log_self (by norm_num) n)
  have h2 : (n+1)^h2Q3VolK ≤ (2^(Nat.log 2 n+1))^h2Q3VolK := Nat.pow_le_pow_left h1 _
  have h3 : h2q3ctkK n ≤ 2^(2*h2Q3VolK+h2Q3VolK*Nat.log 2 n) := by
    unfold h2q3ctkK polyBound
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    calc 2^h2Q3VolK*(n+1)^h2Q3VolK ≤ 2^h2Q3VolK*(2^(Nat.log 2 n+1))^h2Q3VolK :=
          Nat.mul_le_mul_left _ h2
      _ = 2^(2*h2Q3VolK+h2Q3VolK*Nat.log 2 n) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  calc Nat.log 2 (h2q3ctkK n) ≤ Nat.log 2 (2^(2*h2Q3VolK+h2Q3VolK*Nat.log 2 n)) :=
        Nat.log_mono_right h3
    _ = _ := Nat.log_pow (by norm_num) _

theorem h2q3cjlb_le_env {N : ℕ} {pars : List ℕ} (hR : h2Regular N pars) : parN pars ≤ h2Env pars := by
  unfold h2Env h2EnvU
  have : parN pars ≤ parN pars^2*(Nat.log 2 (parU pars+1)+1) := by
    calc parN pars ≤ parN pars^2 := by nlinarith [Nat.zero_le (parN pars)]
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem h2q3cjlb_regTm (M : H2MMenu) : ∃ Kc : ℕ,
    ∀ (ps : PlanStage) (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (I : H2Q3CIn x hp) (rr frr : ℕ),
      I.At M ps lim hn source plan b hb mem live rr frr →
      h2Regular M.N (foldedScratchOracleTask.pars x) →
      h2q3cjlTm M I ≤ Kc*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  obtain ⟨Cw, hCw⟩ := h2q3cjlb_widthSlack M
  obtain ⟨K1, hK1⟩ := h2q3cj_jobCount_done M
  obtain ⟨Kd, hKd⟩ := h2q3cjlb_dEnv M
  obtain ⟨A, hA⟩ := h2q3cjlb_log_rpow h2EnvSlack (by unfold h2EnvSlack; norm_num)
  refine ⟨1+K1+M.tiles.length+Kd+(2*h2Q3VolK+2)^2*A*Cw, fun ps lim x _ hp hn source plan b hb mem live I rr frr h hReg => ?_⟩
  have hnums := h2q3cjp_nums I h
  obtain ⟨hinj, -, -, -, -, hrwle⟩ := hnums
  have hInv : H2MInventory M I.O := h.2.2.2.2.1.2.2.2.2.2.2.1
  have hJ := hK1 x hp I hReg hInv hinj hrwle
  have hD := hKd x hp I hReg hInv hinj hrwle
  have hW := hCw ps lim x hp hn source plan b hb mem live I rr frr h hReg
  set pars := foldedScratchOracleTask.pars x with hpars
  have hnx : parN pars = x.n := rfl
  have hle := h2q3cjlb_le_env hReg
  rw [hnx] at hle
  have hlog : Nat.log 2 x.n ≤ x.n := Nat.log_le_self 2 x.n
  set e := h2Env pars+1 with he
  set c16 := (2*h2Q3VolK+2)^2 with hc16
  have hV1 : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  set ℓ := Nat.log 2 x.n with hℓ
  set wd := h2q3cjWidth (h2q3cjShapes I M) with hwd
  have hn1 : 1 ≤ x.n := hn
  -- the width times (ℓ+1)^2
  have hA' : (wd*(ℓ+1)^2 : ℝ) ≤ (A : ℝ)*(Cw : ℝ)*(e : ℝ) := by
    have h1 := hA x.n hn1
    have h0 : (0 : ℝ) ≤ wd := Nat.cast_nonneg _
    calc (wd*(ℓ+1)^2 : ℝ) ≤ wd*((A : ℝ)*(x.n : ℝ)^h2EnvSlack) := mul_le_mul_of_nonneg_left h1 h0
      _ = (A : ℝ)*((wd : ℝ)*(x.n : ℝ)^h2EnvSlack) := by ring
      _ ≤ (A : ℝ)*((Cw : ℝ)*((h2Env pars : ℝ)+1)) :=
          mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _)
      _ = _ := by rw [he]; push_cast; ring
  have hA'' : wd*(ℓ+1)^2 ≤ A*Cw*e := by exact_mod_cast hA'
  -- per shape
  have hS1 : ((h2q3cjShapes I M).map fun J => (J.c+1)*(J.d+1)^2).sum ≤
      (2*h2Q3VolK+2+h2Q3VolK*ℓ)^2*wd+((h2q3cjShapes I M).map fun J => (J.d+1)^2).sum := by
    have hle1 : ((h2q3cjShapes I M).map fun J => (J.c+1)*(J.d+1)^2).sum ≤
        ((h2q3cjShapes I M).map fun J => J.c*(2*h2Q3VolK+2+h2Q3VolK*ℓ)^2+(J.d+1)^2).sum := by
      apply List.sum_le_sum
      intro J hJ'
      have hd := h2q3cjlb_shape_d h hJ'
      have hK : Nat.log 2 (h2q3ctkK x.n) ≤ 2*h2Q3VolK+h2Q3VolK*ℓ := h2q3cjlb_logK x.n
      have : J.d+1 ≤ 2*h2Q3VolK+2+h2Q3VolK*ℓ := by omega
      have h2 := Nat.pow_le_pow_left this 2
      have : (J.c+1)*(J.d+1)^2 = J.c*(J.d+1)^2+(J.d+1)^2 := by ring
      rw [this]
      have := Nat.mul_le_mul_left J.c h2
      omega
    refine hle1.trans (le_of_eq ?_)
    rw [List.sum_map_add, List.sum_map_mul_right]
    have : ((h2q3cjShapes I M).map H2Q3CJShape.c).sum = wd := rfl
    rw [this]
    ring
  have hS2 : (2*h2Q3VolK+2+h2Q3VolK*ℓ)^2*wd ≤ c16*(wd*(ℓ+1)^2) := by
    have e0 : (2*h2Q3VolK+2)*(ℓ+1) = 2*h2Q3VolK+2+(2*(h2Q3VolK*ℓ)+2*ℓ) := by ring
    have h0 : 2*h2Q3VolK+2+h2Q3VolK*ℓ ≤ (2*h2Q3VolK+2)*(ℓ+1) := by omega
    have : (2*h2Q3VolK+2+h2Q3VolK*ℓ)^2 ≤ c16*(ℓ+1)^2 := by
      rw [hc16, ← mul_pow]; exact Nat.pow_le_pow_left h0 2
    calc (2*h2Q3VolK+2+h2Q3VolK*ℓ)^2*wd ≤ c16*(ℓ+1)^2*wd := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  have hL : (h2q3cjJobs I M).length ≤ K1*e := by omega
  have hM : M.tiles.length ≤ M.tiles.length*e := Nat.le_mul_of_pos_right _ (by omega)
  have hshape : ((h2q3cjShapes I M).map fun J => (J.d+1)^2).sum ≤ Kd*e := hD
  unfold h2q3cjlTm
  have := Nat.mul_le_mul_left c16 hA''
  have e1 : c16*(A*Cw*e) = c16*A*Cw*e := by ring
  have e2 : (1+K1+M.tiles.length+Kd+c16*A*Cw)*e = e+K1*e+M.tiles.length*e+Kd*e+c16*A*Cw*e := by ring
  rw [e2]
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
# H2 / Q3, c1' `jobs`, JC: `H2cjlBounds` (cells, numbers and clock of the layout)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cjlb_bounds_proof (M : H2MMenu) (W : ℕ) (ps : PlanStage) : H2cjlBounds M W ps := by
  intro C
  obtain ⟨Kc, hKc⟩ := h2q3cjlb_regTm M
  obtain ⟨s, k, hsk⟩ := h2q3ctk_pb_poly_of (h2q3cjlb_pbBig M W)
  refine ⟨C*Kc, M.N, fun pars => C*polyBound s k pars, s, k, fun lim x _ hp hn source plan b hb mem live I rr frr h => ?_⟩
  have hB := hsk x
  have e1 := h2q3cjlb_cells h
  have e2 := h2q3cjlb_WQ (W := W) h
  have e3 := h2q3cjlb_Tm h
  unfold h2q3cjlBig at hB
  refine ⟨by omega, by omega, ?_⟩
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte, Nat.add_zero]
    have := hKc ps lim x hp hn source plan b hb mem live I rr frr h hr
    calc C*h2q3cjlTm M I ≤ C*(Kc*(h2Env (foldedScratchOracleTask.pars x)+1)) :=
          Nat.mul_le_mul_left _ this
      _ = _ := by ring
  · simp only [hr, ↓reduceIte]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Nat.mul_le_mul_left _ (by omega)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the need of the stage

The constants `K, N, g, s, k` are chosen from `H2cjlBounds` for the clock multiplier `C`.
The need is `word = 4·P+1024`, `cells = P`, `depth = 4`, where `P = polyBound s k pars` bounds the
cells `5·#menu+22·#jobs+width+12` and `WQ` (which already has the factor 4).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable (M : H2MMenu) (W : ℕ) (ps : PlanStage) (C : ℕ)

/-- The clock constants of `H2cjlBounds` for the multiplier `C`. -/
def h2q3cjlcKK : ℕ := Classical.choose (h2q3cjlb_bounds_proof M W ps C)
def h2q3cjlcNN : ℕ := Classical.choose (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C))
def h2q3cjlcGG : List ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))
def h2q3cjlcS : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (h2q3cjlb_bounds_proof M W ps C))))
def h2q3cjlcK : ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))))

/-- The facts of `H2cjlBounds`, with the chosen constants. -/
theorem h2q3cjlc_spec :
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (I : H2Q3CIn x hp) (rr frr : ℕ),
    I.At M ps lim hn source plan b hb mem live rr frr →
    5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12 ≤
      polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) (foldedScratchOracleTask.pars x) ∧
    h2q3cjlWQ M W I ≤ polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) (foldedScratchOracleTask.pars x) ∧
    C*h2q3cjlTm M I ≤ h2Clock (h2q3cjlcKK M W ps C) (h2q3cjlcNN M W ps C) (h2q3cjlcGG M W ps C)
      (foldedScratchOracleTask.pars x) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (Classical.choose_spec (h2q3cjlb_bounds_proof M W ps C)))))

/-- The need of the layout stage. -/
def h2q3cjlNeed (pars : List ℕ) : Need :=
  { word := 4*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars+1024,
    cells := polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars,
    depth := 4 }

theorem h2q3cjlNeed_poly : PolyNeedN (h2q3cjlNeed M W ps C) := by
  refine ⟨h2q3cjlcS M W ps C+12, h2q3cjlcK M W ps C, fun pars => ?_⟩
  have e : polyBound (h2q3cjlcS M W ps C+12) (h2q3cjlcK M W ps C) pars =
      4096*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars := by
    unfold polyBound; rw [pow_add]; ring
  have hp := h2Q_polyBound_pos (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars
  refine ⟨?_, ?_, ?_⟩ <;> simp only [h2q3cjlNeed] <;> omega

end

/-- What `Need.Ok` gives (natural-number form). -/
theorem h2q3cjlNeed_ok {M : H2MMenu} {W : ℕ} {ps : PlanStage} {C : ℕ} {pars : List ℕ}
    {lim : Limits} {fr d : ℕ} (h : (h2q3cjlNeed M W ps C pars).Ok lim fr d) :
    ((4*polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars+1024 : ℕ) : ℤ) ≤ lim.word ∧
    fr+polyBound (h2q3cjlcS M W ps C) (h2q3cjlcK M W ps C) pars ≤ lim.space ∧
    (lim.space : ℤ) ≤ lim.word ∧ d+4 ≤ lim.depth :=
  ⟨h.word, h.cells, h.space, h.depth⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the run of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The clock multiplier of the stage. -/
def h2q3cjlzC (M : H2MMenu) : ℕ := 5700+1100*(Nat.log 2 (h2q3cjlMenuSum M)+1)

/-- The library of the stage: the body, the arena procedure, the output index. -/
def h2q3cjlzLib (W : ℕ) (M : H2MMenu) (base : ℕ) : Program :=
  [h2q3cjlBody W M (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)] ++ h2q3cjaArena.lib (base+1) ++
    h2q3cjoOidx.lib (base+1+(h2q3cjaArena.lib (base+1)).length)

theorem h2q3cjlz_w_eq (W : ℕ) (x : OracleInst) [NeZero x.p] : h2q3cjW W x = W*(Nat.log 2 x.n+2) := by
  unfold h2q3cjW h2WMax
  rfl

theorem h2q3cjlz_tile_le {M : H2MMenu} {t : SelectorArenaMenuAction} (ht : t ∈ M.tiles) :
    t.rows+t.inner+t.cols+t.rank+t.formula.scale.toNat ≤ h2q3cjlMenuSum M := by
  unfold h2q3cjlMenuSum
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨t, ht, rfl⟩)

theorem h2q3cjlz_installed {P : Program} {base : ℕ} {W : ℕ} {M : H2MMenu}
    (h : Installed P base (h2q3cjlzLib W M base)) :
    P[base+0]? = some (h2q3cjlBody W M (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)) ∧
    Installed P (base+1) (h2q3cjaArena.lib (base+1)) ∧
    Installed P (base+1+(h2q3cjaArena.lib (base+1)).length)
      (h2q3cjoOidx.lib (base+1+(h2q3cjaArena.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [h2q3cjlzLib])
    rw [this]; simp [h2q3cjlzLib]
  · intro i hi
    have := h (1+i) (by simp [h2q3cjlzLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,h2q3cjlzLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(h2q3cjaArena.lib (base+1)).length+i) (by simp [h2q3cjlzLib]; omega)
    rw [show base+(1+(h2q3cjaArena.lib (base+1)).length+i) = base+1+(h2q3cjaArena.lib (base+1)).length+i by omega] at this
    rw [this,h2q3cjlzLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

theorem h2q3cjlz_spec (W : ℕ) (M : H2MMenu) (ps : PlanStage) (base : ℕ) (P : Program)
    (hInst : Installed P base (h2q3cjlzLib W M base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (r fr : ℕ) (hPre : H2Q3CJB M ps lim x hp hn source plan b hb mem live r fr)
    (hNeed : (h2q3cjlNeed M W ps (h2q3cjlzC M) (foldedScratchOracleTask.pars x)).Ok lim fr d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' fr' : ℕ),
        t ≤ h2Clock (h2q3cjlcKK M W ps (h2q3cjlzC M)) (h2q3cjlcNN M W ps (h2q3cjlzC M))
          (h2q3cjlcGG M W ps (h2q3cjlzC M)) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem⟩ out t live live' ∧
        out.loc 0 = (r' : ℤ) ∧ fr ≤ r' ∧ r' < fr' ∧
        fr' ≤ fr+(h2q3cjlNeed M W ps (h2q3cjlzC M) (foldedScratchOracleTask.pars x)).cells ∧
        out.mem r' = (fr' : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
        H2Q3CJC W M ps lim x hp hn source plan b hb out.mem live' r' fr' := by
  obtain ⟨hb0, hInstA, hInstO⟩ := h2q3cjlz_installed hInst
  obtain ⟨I, ra, fra, rr, frr, jp, gt, ct, zt, hSegR, hSpanR, hfra, hr4, hSegA, hSpanA, hfrr, hra5, hAt, hjp,
    hjpS, hjpSeg, hgt, hgtS, hgtSeg, hBAt⟩ := hPre
  obtain ⟨hwordN, hcellsN, hsw, hdepN⟩ := h2q3cjlNeed_ok hNeed
  obtain ⟨hc1, hWQ, hclock⟩ := h2q3cjlc_spec M W ps (h2q3cjlzC M) lim x hp hn source plan b hb mem live I rr frr hAt
  have hM := h2q3cjlb_menupos_proof M
  have hne : base+1 ≠ base+1+(h2q3cjaArena.lib (base+1)).length := by
    have : 0 < (h2q3cjaArena.lib (base+1)).length := by simp [h2q3cjaArena]
    omega
  have hL : (h2q3cjShapes I M).length = (h2q3cjJobs I M).length := by simp [h2q3cjShapes]
  generalize hPn : polyBound (h2q3cjlcS M W ps (h2q3cjlzC M)) (h2q3cjlcK M W ps (h2q3cjlzC M))
    (foldedScratchOracleTask.pars x) = Pn at hcellsN hwordN hc1 hWQ
  have hfrs : fr ≤ lim.space := by omega
  have hAr : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (rows inner cols rank dep sel : ℕ), 1 ≤ rows → 1 ≤ inner → 1 ≤ cols → 1 ≤ rank →
      (d+1)+1 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
        rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (base+1) (d+1) [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] μ r' (1200*(dep+1))
        fun ret μ' live' =>
          ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
            else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
              selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ live' = r' :=
    fun μ r' rows inner cols rank dep sel h1 h2 h3 h4 hd hw hbig =>
      h2q3cjaArena.spec (base+1) P hInstA lim (d+1) μ r' rows inner cols rank dep sel h1 h2 h3 h4 hd hw hbig
  have hOi : ∀ (μ : ℕ → ℤ) (r' : Set ℤ) (R Cc dep a b : ℕ), 1 ≤ R → 1 ≤ Cc → a < R^dep → b < Cc^dep →
      (d+1)+2 ≤ lim.depth → (100:ℤ) ≤ lim.word →
      ((4*(a+b+R+Cc+(R*Cc)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (base+1+(h2q3cjaArena.lib (base+1)).length) (d+1) [(R : ℤ),(Cc : ℤ),(dep : ℤ),(a : ℤ),(b : ℤ)] μ r'
        (500*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
        fun ret μ' live' => ret = (h2q3cjOIdx R Cc dep a b : ℕ) ∧ μ' = μ ∧ live' = r' :=
    fun μ r' R Cc dep a b h1 h2 h3 h4 hd hw hbig =>
      h2q3cjoOidx.spec (base+1+(h2q3cjaArena.lib (base+1)).length) P hInstO lim (d+1) μ r' R Cc dep a b h1 h2 h3 h4 hd hw hbig
  have N := h2q3cjlz_num I W (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (d := d) (P := P)
    (fr := fr) (lt := fr+5*M.tiles.length) (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (bank := h2q3cjBank (h2q3cjShapes I M))
    (width := h2q3cjWidth (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M)) (Pn := Pn)
    hM hne hc1 hWQ hcellsN hsw hwordN hdepN hBAt hr4 hL rfl rfl rfl rfl rfl rfl rfl rfl hAr hOi
  have PM := h2q3cjlz_pre I hfrs hBAt hr4 (by omega) hgtS hgtSeg
  have hWe := h2q3cjlz_WQ_eq M W I
  have hHiG := h2q3cjlz_Hi_ge M (h2q3cjW W x) (h2q3cjShapes I M)
  have hch := h2q3cjlb_chain_proof M ps lim x hp hn source plan b hb mem live I rr frr hAt
  obtain ⟨da, ctx, E1⟩ := h2q3cjlz_pro1 I (B := fr+Pn) N.hB hfrs (by omega) (by omega) hSegR hSpanR hfra hr4 hSegA
    hSpanA hfrr hra5 hAt (hch)
  have hw := h2q3cjlz_w_eq W x
  have hW1 : W ≤ W*(Nat.log 2 x.n+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hlog := Nat.log_le_self 2 x.n
  have hctf := hBAt.1
  have hMS5 := h2q3cjlz_menu_five hM
  have hlits : ∀ t ∈ M.tiles, t.rows ≤ fr+Pn ∧ t.inner ≤ fr+Pn ∧ t.cols ≤ fr+Pn ∧ t.rank ≤ fr+Pn ∧
      t.formula.scale.toNat ≤ fr+Pn := by
    intro t ht
    have := h2q3cjlz_tile_le ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have key := h2q3cjlBody_iends (lim := lim) (P := P) (d := d) (B := fr+Pn) (pA := base+1)
    (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (O := h2q3cjlO (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (Tc := h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (J := h2q3cjlJOf M (h2q3cjShapes I M) mem ct) (W := W) (b := b) (r := r) (fr := fr) (ra := ra) (ct := ct)
    (zt := zt) (rr := rr) (L := (h2q3cjJobs I M).length) (jp := jp) (gt := gt) (ro := I.ro) (rd := I.rd) (da := da)
    (ctx := ctx) (n := x.n) (wd := h2q3cjWidth (h2q3cjShapes I M)) (lt := fr+5*M.tiles.length)
    (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M))
    (bank := h2q3cjBank (h2q3cjShapes I M)) (width := h2q3cjWidth (h2q3cjShapes I M)) (Mn := M)
    N PM E1 hn
    (by have : 2*x.n+2 ≤ 4*Pn+1024 := by omega
        exact le_trans (by exact_mod_cast this) hwordN)
    ⟨by omega, by omega, by omega⟩ (by omega) (by omega) hlits (by omega) N.hwidth (by omega) (by omega) (by omega)
    ⟨by omega, by omega⟩ hw rfl rfl (by omega) (by omega) rfl
  obtain ⟨σ', c, r', hex, hc, s0, sL, hProP, Inv, hσ, hr'⟩ := key
  have fin := h2q3cjlz_final I (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length) (hne := hne)
    (s0 := s0) (sL := sL) (n := x.n) (wd := h2q3cjWidth (h2q3cjShapes I M)) (r := r) (fr := fr) (ra := ra)
    (fra := fra) (gt := gt) (ct := ct) (zt := zt) (jp := jp) (rr := rr) (frr := frr)
    (lt := fr+5*M.tiles.length) (spc := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length)
    (al0 := fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length)
    (w := h2q3cjW W x) (stage := h2q3cjStage (h2q3cjShapes I M)) (bank := h2q3cjBank (h2q3cjShapes I M))
    (width := h2q3cjWidth (h2q3cjShapes I M)) (base := h2q3cjBase (h2q3cjShapes I M))
    hAt (by omega) (by have := hjp; omega) hjpS hjpSeg hBAt hr4 hL rfl rfl rfl rfl rfl rfl rfl rfl rfl hProP Inv hw.symm
  obtain ⟨hpost, e0, hMf⟩ := fin
  subst hσ hr'
  have hCnt : ∀ jj < (h2q3cjJobs I M).length, True := fun _ _ => trivial
  have hMS := h2q3cjlz_menu_five hM
  have hlt2 : h2q3cjlMenuSum M < 2^(Nat.log 2 (h2q3cjlMenuSum M)+1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hTa : ∀ vals : List ℕ, h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length) (base+1) vals =
      1200*(vals.getD 4 0+1) := fun vals => by simp [h2q3cjlTc]
  have hTo : ∀ vals : List ℕ, h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length)
      (base+1+(h2q3cjaArena.lib (base+1)).length) vals =
      500*(vals.getD 2 0+1)*(Nat.log 2 (vals.getD 3 0+1)+Nat.log 2 (vals.getD 4 0+1)+2) := fun vals => by
    unfold h2q3cjlTc; rw [if_neg hne.symm]
  have hjf : ∀ jj < (h2q3cjJobs I M).length, _ := fun jj hj =>
    h2q3cjlz_jobfacts2 I M mem ct (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length) hne hM hj
  have hcost := h2q3cjl_body_cost_le (J := h2q3cjlJOf M (h2q3cjShapes I M) mem ct)
    (O := h2q3cjlO (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (Tc := h2q3cjlTc 1200 500 (base+1) (base+1+(h2q3cjaArena.lib (base+1)).length))
    (pA := base+1) (pO := base+1+(h2q3cjaArena.lib (base+1)).length)
    (Lm := Nat.log 2 (h2q3cjlMenuSum M)+1) (L := (h2q3cjJobs I M).length) (n := x.n) (len := M.tiles.length)
    hTa hTo
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj => by
      obtain ⟨he, ⟨p1, p2, p3, p4, p5⟩, hMS', hT, hds, hd1⟩ := hjf jj hj
      omega)
    (fun jj hj i hi => (h2q3cjlz_AB I M hBAt hM hj hi).1)
    (fun jj hj i hi => (h2q3cjlz_AB I M hBAt hM hj hi).2)
    (fun jj hj => (hjf jj hj).2.2.2.2.2)
  have hsumTm : ∑ jj ∈ Finset.range (h2q3cjJobs I M).length, ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj+1)*
      ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+1)^2 =
      ((h2q3cjShapes I M).map fun J => (J.c+1)*(J.d+1)^2).sum := by
    have := h2q3cjl_take_sum (fun J => (J.c+1)*(J.d+1)^2) (h2q3cjShapes I M) (h2q3cjShapes I M).length le_rfl
    rw [List.take_length] at this
    rw [hL] at this
    exact this.symm
  have hTm : h2q3cjlTm M I = Nat.log 2 x.n+1+(h2q3cjJobs I M).length+M.tiles.length+
      ∑ jj ∈ Finset.range (h2q3cjJobs I M).length, ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).c jj+1)*
        ((h2q3cjlJOf M (h2q3cjShapes I M) mem ct).d jj+1)^2 := by
    rw [hsumTm]; rfl
  have hclk : c ≤ h2Clock (h2q3cjlcKK M W ps (h2q3cjlzC M)) (h2q3cjlcNN M W ps (h2q3cjlzC M))
      (h2q3cjlcGG M W ps (h2q3cjlzC M)) (foldedScratchOracleTask.pars x) := by
    refine hc.trans (hcost.trans ?_)
    refine le_trans (le_of_eq ?_) hclock
    rw [hTm]
    unfold h2q3cjlzC
    ring
  have hrecE : fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M) =
      fr+5*M.tiles.length+22*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M) := by omega
  refine ⟨_, hb0, _, c, _, fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M),
    fr+5*M.tiles.length+2*(h2q3cjJobs I M).length+20*(h2q3cjJobs I M).length+h2q3cjWidth (h2q3cjShapes I M)+12,
    hclk, hex, ?_, by omega, by omega, ?_, ?_, ?_, hMf, ⟨I, rr, frr, jp, _, zt, _, hpost⟩⟩
  · show (((slRun _ h2q3cjlEpi sL).ρ 0 : ℕ) : ℤ) = _
    rw [e0]
  · simp only [h2q3cjlNeed]
    rw [hPn]
    omega
  · have := hpost.1 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at this
    exact this
  · have := h2q3cjlz_dense_at hpost.2.1 (i := 0) (by norm_num)
    simpa using this




end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the stage and the filling of `frontierH2Q3CJ_layout`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjlzStage (W : ℕ) (M : H2MMenu) (ps : PlanStage) : H2QStage (H2Q3CJB M ps) (H2Q3CJC W M ps) where
  lib := h2q3cjlzLib W M
  entry := 0
  K := h2q3cjlcKK M W ps (h2q3cjlzC M)
  N := h2q3cjlcNN M W ps (h2q3cjlzC M)
  g := h2q3cjlcGG M W ps (h2q3cjlzC M)
  need := h2q3cjlNeed M W ps (h2q3cjlzC M)
  need_poly := h2q3cjlNeed_poly M W ps (h2q3cjlzC M)
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed :=
    h2q3cjlz_spec W M ps base P hInst lim d x hp hn source plan b hb mem live r fr hPre hNeed

/-- (JC, native L) -/
theorem frontierH2Q3CJ_layout_done : stub_pi% @frontierH2Q3CJ_layout.stmt :=
  fun W M ps => ⟨h2q3cjlzStage W M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # L2 builder, part `dense`: the piece-tile identity `frontierL2D_pieceTile` -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix Polynomial


end Frontier
end APSPResearch


end
