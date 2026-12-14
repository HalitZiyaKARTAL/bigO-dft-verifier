import Submission.M112
import Submission.M113
import Submission.M117
import Submission.M120
import Submission.M123
import Submission.M124
import Submission.M127
import Submission.M129
import Submission.M130
import Submission.M4
import Submission.M6
import Submission.M66
import Submission.M72
import Submission.M73
import Submission.M76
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
# H2 / Q3, owners `groups`, G2 `gnum`: the optional copy of a new prefix
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- If the flag `M[9]` is set, copy the `w` cells at `M[6]` to `M[20]` and count. -/
def h2q3ngkGnB : Stmt :=
  Stmt.ite (v 9 =' k 0) .skip (.set 16 (v 6) ;; h2q3ngkGcT ;; .set 5 (v 5 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnB_run {σ : State} {r : Set ℤ} {gdT cnt w S : ℕ} (nw : Bool) (L : List ℤ)
    (μ : ℕ → ℤ) (hS : Std lim)
    (h5 : σ.loc 5 = cnt) (h6 : σ.loc 6 = S) (h9 : σ.loc 9 = if nw then 1 else 0)
    (h12 : σ.loc 12 = w) (h20 : σ.loc 20 = ((gdT+cnt*w : ℕ) : ℤ))
    (hm : h2q3ngkOut L μ gdT (cnt*w) σ.mem) (hl : ∀ q < cnt*w, ((gdT+q : ℕ) : ℤ) ∈ r)
    (hsrc : nw = true → ∀ t < w, L.getD (cnt*w+t) 0 = μ (S+t) ∧ S+t < gdT ∧ ((S+t : ℕ) : ℤ) ∈ r)
    (hroom : nw = true → gdT+cnt*w+w ≤ lim.space) (hcnt : nw = true → (cnt : ℤ)+1 ≤ lim.word) (hww : (w : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkGnB σ r (60*w+90) fun σ' r' =>
      (∀ x, x ≠ 5 → x ≠ 16 → x ≠ 19 → x ≠ 20 → σ'.loc x = σ.loc x) ∧
      σ'.loc 5 = ((cnt + if nw then 1 else 0 : ℕ) : ℤ) ∧
      σ'.loc 20 = ((gdT+(cnt + if nw then 1 else 0)*w : ℕ) : ℤ) ∧
      h2q3ngkOut L μ gdT ((cnt + if nw then 1 else 0)*w) σ'.mem ∧
      (∀ q < (cnt + if nw then 1 else 0)*w, ((gdT+q : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcn := hcnt
  unfold h2q3ngkGnB
  cases nw with
  | false =>
    refine IEnds.ite (by ngk_side [h9]) (by ngk_side [h9]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.skip ⟨fun x _ _ _ _ => rfl, by simpa using h5, by simpa using h20, by simpa using hm,
        by simpa using hl, subset_rfl⟩
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h9]
  | true =>
    refine IEnds.ite (by ngk_side [h9]) (by ngk_side [h9]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · exfalso; simp [Cond.Holds, Expr.val, h9] at hc
    · obtain hs := hsrc rfl
      have hr := hroom rfl
      refine IEnds.ngkSet (by ngk_side [h6]) (by ngk_side [h6]) (by ngk_side []) ?_
      have hT := h2q3ngkGcT_run (σ := ⟨Function.update σ.loc 16 ((S : ℕ) : ℤ), σ.mem⟩) (r := r)
        (d := d) (P := P) (a := gdT) (Pr := cnt*w) (S := S) (w := w) L μ hS
        (by simpa [Function.update_apply] using h12) (by simp [Function.update_apply])
        (by simpa [Function.update_apply] using h20) hm hl hs (by omega) hww
      have hcn' := hcnt rfl
      have e6 : (v 6 : Expr).val σ = (S : ℤ) := by simp [Expr.val, h6]
      rw [e6]
      refine IEnds.seq (60*w+30) hT ?_ (by simp only [Expr.cost, Cond.cost]; omega)
      rintro σ2 r2 ⟨f1, f16, f20, fm, fl, fr⟩
      have f5 : σ2.loc 5 = cnt := by
        rw [f1 5 (by norm_num) (by norm_num) (by norm_num)]; simpa [Function.update_apply] using h5
      have e : (cnt+1)*w = cnt*w+w := by ring
      refine IEnds.ngkSetLV ((cnt+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, f5]) (by ngk_side [f5])
        (by ngk_side [f5]) (by ngk_side []) ?_
      simp only [if_true, e]
      refine ⟨fun x h1 h2 h3 h4 => ?_, by simp, by simpa using f20, by simpa using fm, ?_, ?_⟩
      · simp [Function.update_apply, h1, h2, h3, h4, f1 x h3 h2 h4]
      · simpa using fl
      · exact fr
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
# H2 / Q3, owners `groups`, G2 `gnum`: the new-prefix flag
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `M[9] := 1` iff row `M[11]` is the first or its prefix differs from the previous one. -/
def h2q3ngkGnA : Stmt :=
  Stmt.ite (v 11 =' k 0) (.set 9 (k 1)) (.set 9 (k 0) ;; h2q3ngkGnD)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnA_run {σ : State} {r : Set ℤ} {w p q i : ℕ} (f g : ℕ → ℤ) (nw : Bool)
    (hS : Std lim) (h11 : σ.loc 11 = i) (h12 : σ.loc 12 = w) (h6 : σ.loc 6 = p)
    (h14 : i ≠ 0 → σ.loc 14 = q)
    (hp : ∀ t < w, σ.mem (p+t) = f t ∧ p+t < lim.space ∧ ((p+t : ℕ) : ℤ) ∈ r)
    (hq : i ≠ 0 → ∀ t < w, σ.mem (q+t) = g t ∧ q+t < lim.space ∧ ((q+t : ℕ) : ℤ) ∈ r)
    (hww : (w : ℤ) ≤ lim.word)
    (hnw : nw = true ↔ (i = 0 ∨ ¬ ∀ t < w, f t = g t)) :
    IEnds lim P d h2q3ngkGnA σ r (50*w+60) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 13 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 9 = if nw then 1 else 0 := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkGnA
  by_cases hi : i = 0
  · subst hi
    have hnw' : nw = true := hnw.mpr (Or.inl rfl)
    refine IEnds.ite (by ngk_side [h11]) (by ngk_side [h11]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.ngkSetLV (1 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      refine ⟨fun x h1 h2 => ?_, rfl, rfl, by simp [hnw']⟩
      simp [Function.update_apply, h1]
    · exfalso; apply hc; simp [Cond.Holds, Expr.val, h11]
  · refine IEnds.ite (by ngk_side [h11]) (by ngk_side [h11]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · exfalso; simp [Cond.Holds, Expr.val, h11] at hc; omega
    · refine IEnds.ngkSet (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
      have hD := h2q3ngkGnD_run (σ := ⟨Function.update σ.loc 9 ((k 0 : Expr).val σ), σ.mem⟩) (r := r)
        (d := d) (P := P) (w := w) (p := p) (q := q) f g hS
        (by simpa [Function.update_apply] using h12) (by simpa [Function.update_apply] using h6)
        (by simpa [Function.update_apply] using h14 hi) (by simp [Function.update_apply, Expr.val])
        hp (hq hi) hww
      refine hD.mono (by simp [Expr.cost, Cond.cost] <;> omega) ?_
      rintro σ2 r2 ⟨f1, fm, fr, f9⟩
      refine ⟨fun x h1 h2 => ?_, fm, fr, ?_⟩
      · rw [f1 x h2 h1]; simp [Function.update_apply, h1]
      · rw [f9]
        by_cases hall : ∀ t < w, f t = g t
        · have : nw = false := by
            by_contra h; have := hnw.mp (by simpa using h); tauto
          rw [if_pos hall, this]; simp
        · have : nw = true := hnw.mpr (Or.inr hall)
          rw [if_neg hall, this]; simp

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
# H2 / Q3, owners `groups`, G2 `gnum`: one row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- One row. -/
def h2q3ngkGnI : Stmt := h2q3ngkGnA ;; h2q3ngkGnB ;; h2q3ngkGnC

/-- The memory of the pairs written so far. -/
def h2q3ngkMp (pr : ℕ) (PR : List ℤ) (μ : ℕ → ℤ) (i : ℕ) : ℕ → ℤ :=
  fun q => if pr ≤ q ∧ q < pr+2*i then PR.getD (q-pr) 0 else μ q

/-- The static facts of the pass. -/
structure H2q3ngkGnEnv (lim : Limits) (R : List (List ℤ)) (w a gdT pr : ℕ) (μ : ℕ → ℤ)
    (Lf PR : List ℤ) (r0 : Set ℤ) : Prop where
  hl : ∀ row ∈ R, row.length = w+1
  hag : a+R.length*(w+1) ≤ gdT
  hgp : gdT+R.length*w ≤ pr
  hsp : pr+2*R.length ≤ lim.space
  hsrc : ∀ j < R.length, ∀ t ≤ w, μ (a+j*(w+1)+t) = (R.getD j []).getD t 0
  hr0 : ∀ q < R.length*(w+1), ((a+q : ℕ) : ℤ) ∈ r0
  hLf : ∀ i < R.length, h2q3ngkNew R w i = true → ∀ t < w,
    Lf.getD ((h2q3ngkDD R w i).length*w+t) 0 = (R.getD i []).getD t 0
  hPR0 : ∀ i < R.length, PR.getD (2*i) 0 = (R.getD i []).getD w 0
  hPR1 : ∀ i < R.length, PR.getD (2*i+1) 0 = (((h2q3ngkDD R w (i+1)).length - 1 : ℕ) : ℤ)
  hww : (R.length+w+1 : ℤ) ≤ lim.word

/-- The loop invariant after `j` rows. -/
def H2q3ngkGnInv (lim : Limits) (R : List (List ℤ)) (w a gdT pr : ℕ) (μ : ℕ → ℤ)
    (Lf PR : List ℤ) (r0 : Set ℤ) (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 1 = (R.length : ℤ) ∧ σ.loc 12 = w ∧
  σ.loc 5 = (((h2q3ngkDD R w j).length : ℕ) : ℤ) ∧ σ.loc 6 = ((a+j*(w+1) : ℕ) : ℤ) ∧
  σ.loc 7 = ((pr+2*j : ℕ) : ℤ) ∧ (j ≠ 0 → σ.loc 14 = ((a+(j-1)*(w+1) : ℕ) : ℤ)) ∧
  σ.loc 20 = ((gdT+(h2q3ngkDD R w j).length*w : ℕ) : ℤ) ∧
  h2q3ngkOut Lf (h2q3ngkMp pr PR μ j) gdT ((h2q3ngkDD R w j).length*w) σ.mem ∧
  (∀ q < (h2q3ngkDD R w j).length*w, ((gdT+q : ℕ) : ℤ) ∈ r) ∧
  (∀ q < 2*j, ((pr+q : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ngkGnI_run {R : List (List ℤ)} {w a gdT pr : ℕ} {μ : ℕ → ℤ} {Lf PR : List ℤ}
    {r0 : Set ℤ} (hE : H2q3ngkGnEnv lim R w a gdT pr μ Lf PR r0) (hS : Std lim)
    {j : ℕ} (hj : j < R.length) {σ : State} {r : Set ℤ}
    (h11 : σ.loc 11 = j) (hI : H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j σ r) :
    IEnds lim P d h2q3ngkGnI σ r (120*w+300) fun σ' r' =>
      (∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
        σ'.loc x = σ.loc x) ∧ H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 (j+1) σ' r' := by
  obtain ⟨e1, e12, e5, e6, e7, e14, e20, hm, hdl, hdp, hsub⟩ := hI
  obtain ⟨hl, hag, hgp, hsp, hsrc, hr0, hLf, hPR0, hPR1, hww⟩ := hE
  have hw := hS.space_le
  have hc := hS.const_le
  set m := R.length with hmdef
  set cnt := (h2q3ngkDD R w j).length with hcnt
  have hcle : cnt ≤ j := h2q3ngkDD_length R w j
  have hmu : ∀ j' < m, ∀ t ≤ w, h2q3ngkMp pr PR μ j (a+j'*(w+1)+t) = (R.getD j' []).getD t 0 := by
    intro j' hj' t ht
    have : a+j'*(w+1)+t < a+m*(w+1) := by nlinarith
    unfold h2q3ngkMp
    rw [if_neg (by omega)]; exact hsrc j' hj' t ht
  have hread : ∀ j' < m, ∀ t ≤ w, σ.mem (a+j'*(w+1)+t) = (R.getD j' []).getD t 0 ∧
      a+j'*(w+1)+t < gdT ∧ ((a+j'*(w+1)+t : ℕ) : ℤ) ∈ r := by
    intro j' hj' t ht
    have hlt : a+j'*(w+1)+t < a+m*(w+1) := by nlinarith
    refine ⟨?_, by omega, hsub ?_⟩
    · rw [hm, if_neg (by omega)]; exact hmu j' hj' t ht
    · have := hr0 (j'*(w+1)+t) (by nlinarith)
      rwa [← Nat.add_assoc] at this
  have hnwD : h2q3ngkNew R w j = true ↔ (j = 0 ∨ ¬ ∀ t < w, (R.getD j []).getD t 0 = (R.getD (j-1) []).getD t 0) := by
    by_cases h0 : j = 0
    · subst h0; simp [h2q3ngkNew]
    · rw [h2q3ngkNew_iff hl hj h0]; simp [h0]
  have hA := h2q3ngkGnA_run (σ := σ) (r := r) (d := d) (P := P) (w := w) (p := a+j*(w+1))
    (q := a+(j-1)*(w+1)) (i := j) (fun t => (R.getD j []).getD t 0)
    (fun t => (R.getD (j-1) []).getD t 0) (h2q3ngkNew R w j) hS h11 e12 e6 e14
    (fun t ht => by have h := hread j hj t ht.le; exact ⟨h.1, by omega, h.2.2⟩)
    (fun h0 t ht => by have h := hread (j-1) (by omega) t ht.le; exact ⟨h.1, by omega, h.2.2⟩) (by omega) hnwD
  refine IEnds.seq (50*w+60) hA ?_ (by omega)
  rintro σA rA ⟨a1, aM, aR, a9⟩
  subst aR
  have hdd : (h2q3ngkDD R w (j+1)).length = cnt + if h2q3ngkNew R w j then 1 else 0 := by
    rw [h2q3ngkDD_succ, List.length_append]; split_ifs <;> simp [hcnt]
  have hB := h2q3ngkGnB_run (σ := σA) (r := rA) (d := d) (P := P) (gdT := gdT) (cnt := cnt) (w := w)
    (S := a+j*(w+1)) (h2q3ngkNew R w j) Lf (h2q3ngkMp pr PR μ j) hS
    (by rw [a1 5 (by norm_num) (by norm_num)]; exact e5)
    (by rw [a1 6 (by norm_num) (by norm_num)]; exact e6) a9
    (by rw [a1 12 (by norm_num) (by norm_num)]; exact e12)
    (by rw [a1 20 (by norm_num) (by norm_num)]; exact e20)
    (by rw [aM]; exact hm) hdl
    (fun hn t ht => by
      have h := hread j hj t ht.le
      exact ⟨by rw [hLf j hj hn t ht]; exact (hmu j hj t ht.le).symm, h.2.1, h.2.2⟩)
    (fun hn => by have := h2q3ngkDD_length R w j; nlinarith)
    (fun hn => by omega) (by omega)
  refine IEnds.seq (60*w+90) hB ?_ (by omega)
  rintro σB rB ⟨b1, b5, b20, bm, bd, bsub⟩
  have hdle := h2q3ngkDD_length R w (j+1)
  have hc1 : 1 ≤ (h2q3ngkDD R w (j+1)).length := by
    obtain ⟨l, hl'⟩ := h2q3ngkDD_last R w j
    rw [hl']; simp
  have hrB : ∀ x, x ≠ 5 → x ≠ 9 → x ≠ 13 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
      σB.loc x = σ.loc x := fun x h5 h9 h13 h16 h19 h20 => by
    rw [b1 x h5 h16 h19 h20, a1 x h9 h13]
  have b6 : σB.loc 6 = ((a+j*(w+1) : ℕ) : ℤ) := by rw [b1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 6 (by norm_num) (by norm_num)]; exact e6
  have b7 : σB.loc 7 = ((pr+2*j : ℕ) : ℤ) := by rw [b1 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 7 (by norm_num) (by norm_num)]; exact e7
  have b12 : σB.loc 12 = w := by rw [b1 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num), a1 12 (by norm_num) (by norm_num)]; exact e12
  have hpr : ((a+j*(w+1)+w : ℕ) : ℤ) ∈ rB := bsub (by have := hread j hj w le_rfl; exact this.2.2)
  have hC := h2q3ngkGnC_run (σ := σB) (r := rB) (d := d) (P := P) (c := (h2q3ngkDD R w (j+1)).length)
    (p := a+j*(w+1)) (pq := pr+2*j) (w := w) hS (by rw [b5, hdd]) b6 b7 b12 hc1 (by omega)
    (by push_cast; nlinarith) (by omega) (by have := hread j hj w le_rfl; omega)
    (by rw [Nat.add_assoc] at hpr ⊢; exact hpr)
  refine hC.mono (by omega) ?_
  rintro σC rC ⟨c1, c6, c7, c14, cm, cr⟩
  have c5 : σC.loc 5 = (((h2q3ngkDD R w (j+1)).length : ℕ) : ℤ) := by
    rw [c1 5 (by norm_num) (by norm_num) (by norm_num), b5, hdd]
  rw [← hdd] at bm bd b20
  have hlw : (h2q3ngkDD R w (j+1)).length*w ≤ m*w := Nat.mul_le_mul_right _ (by omega)
  have hpw0 : σB.mem (a+j*(w+1)+w) = (R.getD j []).getD w 0 := by
    rw [bm, if_neg (by have := hread j hj w le_rfl; omega)]; exact hmu j hj w le_rfl
  have hP0 := hPR0 j hj
  have hP1 := hPR1 j hj
  refine ⟨fun x h5 h6 h7 h9 h13 h14 h16 h19 h20 => ?_, ?_⟩
  · rw [c1 x h6 h7 h14, hrB x h5 h9 h13 h16 h19 h20]
  have hrC : ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → x ≠ 13 → x ≠ 14 → x ≠ 16 → x ≠ 19 → x ≠ 20 →
      σC.loc x = σ.loc x := fun x h5 h6 h7 h9 h13 h14 h16 h19 h20 => by
    rw [c1 x h6 h7 h14, hrB x h5 h9 h13 h16 h19 h20]
  refine ⟨?_, ?_, c5, by rw [c6]; exact_mod_cast (by ring : a+j*(w+1)+w+1 = a+(j+1)*(w+1)),
    by rw [c7]; exact_mod_cast (by ring : pr+2*j+2 = pr+2*(j+1)),
    fun _ => by rw [c14]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrC 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact e1
  · rw [hrC 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact e12
  · rw [c1 20 (by norm_num) (by norm_num) (by norm_num), b20]
  · intro q
    rw [cm]
    have hpm : ∀ q', h2q3ngkMp pr PR μ (j+1) q' = if q' = pr+2*j+1 then PR.getD (2*j+1) 0 else
        if q' = pr+2*j then PR.getD (2*j) 0 else h2q3ngkMp pr PR μ j q' := by
      intro q'; unfold h2q3ngkMp
      by_cases h1 : q' = pr+2*j+1
      · subst h1; rw [if_pos rfl, if_pos (by omega)]; congr 2; omega
      · by_cases h2 : q' = pr+2*j
        · subst h2; rw [if_neg h1, if_pos rfl, if_pos (by omega)]; congr 2; omega
        · rw [if_neg h1, if_neg h2]
          by_cases h3 : pr ≤ q' ∧ q' < pr+2*j
          · rw [if_pos h3, if_pos (by omega)]
          · rw [if_neg h3, if_neg (by omega)]
    simp only [Function.update_apply]
    by_cases h1 : q = pr+2*j+1
    · subst h1
      rw [if_pos rfl, hpm, if_pos rfl, if_neg (by omega)]
      rw [hP1]; push_cast; rw [Nat.cast_sub hc1]; simp
    · by_cases h2 : q = pr+2*j
      · subst h2
        rw [if_neg h1, if_pos rfl, hpm, if_neg h1, if_pos rfl, if_neg (by omega), hpw0, hP0]
      · rw [if_neg (by omega), if_neg (by omega), hpm, if_neg h1, if_neg h2, bm]
  · intro q hq; exact cr.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (bd q hq))
  · intro q hq
    rw [cr]
    by_cases h1 : q = 2*j+1
    · subst h1; left; push_cast; ring_nf
    · by_cases h2 : q = 2*j
      · subst h2; right; left; push_cast; ring_nf
      · right; right; exact bsub (hdp q (by omega))
  · exact hsub.trans (bsub.trans (by rw [cr]; intro x hx; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)))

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
# H2 / Q3, owners `groups`, G2 `gnum`: the static facts of a pass
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_flat_length {c : ℕ} (Bs : List (List ℤ)) (h : ∀ b ∈ Bs, b.length = c) :
    Bs.flatten.length = Bs.length*c := by
  rw [List.length_flatten, List.map_congr_left h]
  simp [Function.comp_def, List.sum_replicate]

theorem h2q3ngkGnEnv_mk {lim : Limits} {rows : List (List ℤ)} {w m a gdT pr : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hlen : rows.length = m) (hrows : ∀ row ∈ rows, row.length = w+1)
    (hseg : Seg μ a (h2Q3NSorted rows).flatten) (hdense : oracleLightDenseSpan r a (m*(w+1)))
    (hag : a+m*(w+1) ≤ gdT) (hgp : gdT+m*w ≤ pr) (hpr : pr+2*m ≤ lim.space)
    (hww : (((m+w+1 : ℕ)) : ℤ) ≤ lim.word) :
    H2q3ngkGnEnv lim (h2Q3NSorted rows) w a gdT pr μ
      (h2q3ngkDD (h2Q3NSorted rows) w m).flatten
      ((h2Q3NSorted rows).map (h2Q3NPair w rows)).flatten r := by
  have hperm : (h2Q3NSorted rows).Perm rows := List.perm_insertionSort _ _
  have hRlen : (h2Q3NSorted rows).length = m := hperm.length_eq.trans hlen
  have hl : ∀ row ∈ h2Q3NSorted rows, row.length = w+1 := fun row h => hrows row (hperm.mem_iff.mp h)
  have hdist := h2q3ngk_dist_eq w rows
  rw [hlen] at hdist
  have hsorted : (h2Q3NSorted rows).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  refine ⟨hl, by rw [hRlen]; exact hag, by rw [hRlen]; exact hgp, by rw [hRlen]; exact hpr, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj t ht
    rw [hRlen] at hj
    have h1 := h2q3ngk_flat_unif (c := w+1) (h2Q3NSorted rows) hl j (by omega) t (by omega)
    have hfl := h2q3ngk_flat_length (c := w+1) (h2Q3NSorted rows) hl
    have hq : j*(w+1)+t < (h2Q3NSorted rows).flatten.length := by
      rw [hfl, hRlen]; nlinarith
    have h2 := hseg (j*(w+1)+t) hq
    rw [← Nat.add_assoc] at h2
    have hg : (h2Q3NSorted rows).getD j [] = (h2Q3NSorted rows)[j] := List.getD_eq_getElem _ _ (by omega)
    rw [h2, ← List.getD_eq_getElem _ 0 hq, h1, hg, List.getD_eq_getElem _ _ (by rw [hl _ (List.getElem_mem _)]; omega)]
  · intro q hq
    rw [hRlen] at hq
    have := hdense (q : ℤ) (by positivity) (by exact_mod_cast hq)
    push_cast at this ⊢; exact this
  · intro i hi hn t ht
    rw [hRlen] at hi
    have := h2q3ngkDD_flat_new hl (by omega) hn ht
    rwa [hRlen] at this
  · intro i hi
    rw [hRlen] at hi
    have hpl : ∀ b ∈ (h2Q3NSorted rows).map (h2Q3NPair w rows), b.length = 2 := by
      intro b hb; simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair]
    have := h2q3ngk_flat_unif (c := 2) _ hpl i (by simp; omega) 0 (by norm_num)
    rw [Nat.mul_comm, Nat.add_zero] at this
    rw [Nat.mul_comm] at this ⊢
    rw [this]
    simp [h2Q3NPair]
    rw [List.getElem?_eq_getElem (show i < (h2Q3NSorted rows).length by omega)]; rfl
  · intro i hi
    rw [hRlen] at hi
    have hpl : ∀ b ∈ (h2Q3NSorted rows).map (h2Q3NPair w rows), b.length = 2 := by
      intro b hb; simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair]
    have := h2q3ngk_flat_unif (c := 2) _ hpl i (by simp; omega) 1 (by norm_num)
    rw [show i*2+1 = 2*i+1 by ring] at this
    rw [this]
    have hidx := h2q3ngkDD_idx (w := w) hsorted (j := i) (by omega)
    rw [hRlen] at hidx
    simp only [List.getElem_map, h2Q3NPair, List.getD_cons_succ, List.getD_cons_zero]
    rw [hdist]
    have hg : (h2Q3NSorted rows)[i]'(by omega) = (h2Q3NSorted rows).getD i [] := (List.getD_eq_getElem _ _ _).symm
    rw [hg]
    simp only [h2q3ngkPref] at hidx
    rw [hidx]
  · rw [hRlen]; exact_mod_cast hww

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G2 `gnum`: the part
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The procedure `gnum(a, m, w, gdT, pr)`. -/
def h2q3ngkGnBody : Stmt :=
  .set 5 (k 0) ;; .set 6 (v 0) ;; .set 7 (v 4) ;; .set 12 (v 2) ;; .set 20 (v 3) ;;
  Stmt.for 11 (v 1) h2q3ngkGnI ;; .set 0 (v 5)

theorem h2q3ngkGnInv_upd {lim : Limits} {R : List (List ℤ)} {w a gdT pr : ℕ} {μ : ℕ → ℤ}
    {Lf PR : List ℤ} {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (z : ℤ) :
    H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j { σ with loc := Function.update σ.loc 11 z } r ↔
      H2q3ngkGnInv lim R w a gdT pr μ Lf PR r0 j σ r := by
  unfold H2q3ngkGnInv
  simp [Function.update_apply]

set_option maxRecDepth 20000 in
theorem h2q3ngkGnum_spec (A : H2Q3NGAddr) (P : Program)
    (hP : P[A.gnum]? = some h2q3ngkGnBody) : H2Q3NGnumSpec 500 A P := by
  intro lim d m w a gdT pr rows μ r hS hd hlen hrows hseg hdense hag hgp hpr hww
  have hE := h2q3ngkGnEnv_mk (lim := lim) hlen hrows hseg hdense hag hgp hpr hww
  have hw := hS.space_le
  have hc := hS.const_le
  have hperm : (h2Q3NSorted rows).Perm rows := List.perm_insertionSort _ _
  have hRlen : (h2Q3NSorted rows).length = m := hperm.length_eq.trans hlen
  have hdist := h2q3ngk_dist_eq w rows
  rw [hlen] at hdist
  set R := h2Q3NSorted rows with hRd
  set Lf := (h2q3ngkDD R w m).flatten with hLf
  set PR := (R.map (h2Q3NPair w rows)).flatten with hPR
  have hbig : m*(120*w+310)+10+100 ≤ 500*((m+1)*(w+1)) := by nlinarith [Nat.zero_le (m*w)]
  refine IMeets.of_body hP ?_
  unfold h2q3ngkGnBody
  refine IEnds.ngkSetV (0 : ℤ) (by simp [Expr.val]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (a : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pr : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (w : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (gdT : ℤ) (by simp [Expr.val, frame, Function.update_apply])
    (by ngk_side [frame]) (by ngk_side [frame]) (by ngk_side []) ?_
  refine IEnds.seq (m*(120*w+310)+10) (Q₁ := fun σ1 r1 => H2q3ngkGnInv lim R w a gdT pr μ Lf PR r m σ1 r1) (IEnds.forVar (i := 11) (hi := v 1)
    (fun j σ1 r1 => H2q3ngkGnInv lim R w a gdT pr μ Lf PR r j σ1 r1) m
    (fun _ => 120*w+300) ?_ ?_ ?_ ?_ (by omega) ?_) ?_ (by simp only [Expr.cost]; omega)
  · simp [H2q3ngkGnInv, h2q3ngkDD_zero, h2q3ngkOut, h2q3ngkMp, Function.update_apply, frame, hRlen]
    intro q; split_ifs <;> first | rfl | omega
  · intro j σ1 r1 hj h11 hI
    have hI' := hI
    have hrun := h2q3ngkGnI_run (P := P) (d := d) hE hS (by omega : j < R.length) h11 hI
    refine hrun.mono le_rfl ?_
    rintro σ' r' ⟨hx, hI2⟩
    exact ⟨by rw [hx 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; exact h11, (h2q3ngkGnInv_upd _).mpr hI2⟩
  · intro σ1 r1 h11 hI; exact hI
  · intro j σ1 r1 hj h11 hI
    have h1 := hI.1
    exact ⟨trivial, by show σ1.loc 1 = (m : ℤ); rw [h1, hRlen], trivial⟩
  · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    nlinarith
  · rintro σ2 r2 ⟨i1, i12, i5, i6, i7, i14, i20, im, idl, idp, isub⟩
    have hdle := h2q3ngkDD_length R w m
    have hflen := h2q3ngkDD_flat_len R w m hE.hl (by omega)
    have hcl : ((h2q3ngkDD R w m).length : ℤ) ≤ lim.word := by omega
    refine IEnds.ngkSetLV (((h2q3ngkDD R w m).length : ℕ) : ℤ) (by simp [Expr.val, i5])
      (by ngk_side [i5]) (by ngk_side [i5]) (by ngk_side []) ?_
    have hdl : (h2Q3NDist w rows).length = (h2q3ngkDD R w m).length := by rw [hdist]
    have hcw : (h2q3ngkDD R w m).length*w ≤ m*w := Nat.mul_le_mul_right _ hdle
    refine ⟨by simp [hdl], ?_, isub, ?_, ?_, ?_, ?_⟩
    · intro y hy
      simp only [Function.update_apply]
      show σ2.mem y = μ y
      rw [im y, if_neg (by omega)]
      unfold h2q3ngkMp; rw [if_neg (by omega)]
    · rw [hdl]
      have := h2q3ngk_span_of (r := r2) (a := gdT) (l := (h2q3ngkDD R w m).length*w) idl
      push_cast at this; exact this
    · rw [hdist]
      intro i hi
      have hi' : i < (h2q3ngkDD R w m).length*w := by rw [← hflen]; exact hi
      rw [im (gdT+i), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi]
    · have := h2q3ngk_span2_of (r := r2) (a := pr) (m := m) (fun q hq => by
        have := idp q (by omega); exact this)
      push_cast at this ⊢; exact this
    · intro i hi
      have hfl : PR.length = 2*m := by
        rw [hPR, h2q3ngk_flat_length (c := 2) _ (fun b hb => by
          simp only [List.mem_map] at hb; obtain ⟨x, -, rfl⟩ := hb; simp [h2Q3NPair])]
        simp [hRlen]; ring
      have hi' : i < 2*m := by rw [← hfl]; exact hi
      rw [im (pr+i), if_neg (by omega)]
      unfold h2q3ngkMp
      rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi]

def h2q3ngkGnumPart : H2Q3NGPart 1 (fun A _ => A.gnum) (fun _ _ => True) (H2Q3NGnumSpec 500) where
  lib _ := [h2q3ngkGnBody]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.gnum = base := by simpa using hown 0
    have hP : P[A.gnum]? = some h2q3ngkGnBody := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ngkGnum_spec A P hP

/-- (G2, M) -/
theorem h2q3ngrp_g2_gnum_done : stub_pi% @h2q3ngrp_g2_gnum.stmt :=
  ⟨500, ⟨h2q3ngkGnumPart⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the groups record from the memory facts
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_lift {ng : ℕ} : ∀ R : List ℤ, (∀ v ∈ R, ∃ s : Fin ng, (s.val : ℤ) = v) →
    ∃ l : List (Fin ng), l.map (fun s => (s.val : ℤ)) = R
  | [], _ => ⟨[], rfl⟩
  | v :: t, h => by
    obtain ⟨s, hs⟩ := h v (by simp)
    obtain ⟨l, hl⟩ := h2q3ngk_lift t (fun u hu => h u (by simp [hu]))
    exact ⟨s :: l, by simp [hs, hl]⟩

theorem h2q3ngk_dense_sub {r : Set ℤ} {a l c cnt : ℕ} (h : oracleLightDenseSpan r (a : ℤ) (l : ℤ))
    (hc : c+cnt ≤ l) : oracleLightDenseSpan r ((a+c : ℕ) : ℤ) (cnt : ℤ) := by
  intro i h0 hi
  have := h (c+i) (by omega) (by omega)
  push_cast at this ⊢
  rw [show (a : ℤ)+(c+i) = a+c+i by ring] at this
  exact this

theorem h2q3ngk_pair_first {a b a' b' : ℤ} (h : ([a, b] : List ℤ) ≤ [a', b']) : a ≤ a' := by
  by_contra hc
  have hlt : a' < a := not_le.mp hc
  have : ([a', b'] : List ℤ) < [a, b] := by
    rw [List.cons_lt_cons_iff]; left; exact hlt
  exact absurd h (not_le.mpr this)

theorem h2q3ngkSp_first_mono {n w : ℕ} (ie : Fin n → List (List ℤ)) :
    (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a.getD 0 0 ≤ b.getD 0 0) := by
  have hsort : (h2q3ngkSp (w := w) ie).Pairwise (fun a b => a ≤ b) := List.pairwise_insertionSort _ _
  refine hsort.imp_of_mem ?_
  intro a b ha hb hab
  have l1 := h2q3ngkSp_len2 ie a ha
  have l2 := h2q3ngkSp_len2 ie b hb
  obtain ⟨a0, a1, rfl⟩ : ∃ a0 a1, a = [a0, a1] := by
    match a, l1 with | [a0, a1], _ => exact ⟨a0, a1, rfl⟩
  obtain ⟨b0, b1, rfl⟩ : ∃ b0 b1, b = [b0, b1] := by
    match b, l2 with | [b0, b1], _ => exact ⟨b0, b1, rfl⟩
  simpa using h2q3ngk_pair_first hab

/-- The groups record from the memory facts. -/
theorem h2q3ngk_grp_sem {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (hnd : ∀ z, (ie z).Nodup)
    (Rte : Fin n → List ℤ → Prop) (hie : ∀ z e, e ∈ ie z ↔ Rte z e) (B : ℕ)
    (hB : ∑ z, (ie z).length ≤ B) (mem : ℕ → ℤ) (live : Set ℤ) (r gdT rOff lp : ℕ)
    (A1 : Seg mem gdT (h2Q3NDist w (h2q3ngkItems ie)).flatten)
    (A3 : ∀ z : Fin n, Seg mem (rOff+2*z.val)
      [((lp+(((h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))).filter
          fun p => decide (p.getD 0 0 < (z.val : ℤ))).length : ℕ) : ℤ),
        ((h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length : ℤ)])
    (A5 : Seg mem lp ((h2q3ngkSp (w := w) ie).map fun p => p.getD 1 0))
    (D5 : oracleLightDenseSpan live (lp : ℤ) (((h2q3ngkItems ie).length : ℕ) : ℤ))
    (hlp : lp+(h2q3ngkItems ie).length ≤ r) :
    ∃ (gd : Fin (h2Q3NDist w (h2q3ngkItems ie)).length → List ℤ)
      (rl : Fin n → List (Fin (h2Q3NDist w (h2q3ngkItems ie)).length)) (rPtr : Fin n → ℕ),
      (∀ s, Seg mem (gdT+s.val*w) (gd s)) ∧ (∀ s, (gd s).length = w) ∧
      (∀ s s', s < s' → gd s < gd s') ∧
      (∀ z, Seg mem (rOff+2*z.val) [(rPtr z : ℤ),((rl z).length : ℤ)] ∧
        Seg mem (rPtr z) ((rl z).map fun s => (s.val : ℤ)) ∧ H2Q3SIn live 0 r (rPtr z) (rl z).length ∧
        (rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ rl z, gd s = e) ↔ Rte z e) ∧
      (∀ s, ∃ z, s ∈ rl z) ∧ (∑ z, (rl z).length) ≤ B := by
  set IT := h2q3ngkItems ie with hIT
  set D := h2Q3NDist w IT with hD
  have hsorted := h2q3ngk_dist_sorted ie hl
  have hDl := h2q3ngk_dist_len ie hl
  have hRl := h2q3ngk_Rl_facts ie hl hnd
  -- gd
  refine ⟨fun s => D[s.val]'s.2, ?_⟩
  have hliftz : ∀ z : Fin n, ∃ l : List (Fin D.length),
      l.map (fun s => (s.val : ℤ)) = h2Q3NRl (h2q3ngkSp (w := w) ie) z.val := by
    intro z
    apply h2q3ngk_lift
    intro v hv
    obtain ⟨e, he, rfl⟩ := (hRl z).2.2.1 v hv
    exact ⟨⟨D.idxOf e, h2q3ngk_idx_lt ie hl z e he⟩, rfl⟩
  choose rl hrl using hliftz
  refine ⟨rl, fun z => lp + (((h2Q3NSorted IT).map (h2Q3NPair w IT)).filter
    fun p => decide (p.getD 0 0 < (z.val : ℤ))).length, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s i hi
    have hfl := h2q3ngk_flat_length (c := w) D (fun b hb => hDl b hb)
    have hlen : (D[s.val]'s.2).length = w := hDl _ (List.getElem_mem _)
    have hi' : i < w := by simpa [hlen] using hi
    have hq : s.val*w+i < D.flatten.length := by
      rw [hfl]; have := s.2; nlinarith
    have := A1 (s.val*w+i) hq
    rw [← Nat.add_assoc] at this
    rw [this, ← List.getD_eq_getElem _ 0 hq, h2q3ngk_flat_unif (c := w) D (fun b hb => hDl b hb) s.val s.2 i hi']
    exact List.getD_eq_getElem _ _ (by omega)
  · exact fun s => hDl _ (List.getElem_mem _)
  · intro s s' hss
    exact List.pairwise_iff_getElem.mp hsorted s.val s'.val s.2 s'.2 hss
  · intro z
    have hz := hrl z
    have hlenz : (rl z).length = (h2Q3NRl (h2q3ngkSp (w := w) ie) z.val).length := by
      rw [← hz]; simp
    obtain ⟨hN, hP, hmem, hmem2, hlen⟩ := hRl z
    set Sp := h2q3ngkSp (w := w) ie with hSp
    have hperm : Sp.Perm ((h2Q3NSorted IT).map (h2Q3NPair w IT)) := List.perm_insertionSort _ _
    have hc : (((h2Q3NSorted IT).map (h2Q3NPair w IT)).filter
        fun p => decide (p.getD 0 0 < (z.val : ℤ))).length =
        (Sp.filter fun p => decide (p.getD 0 0 < (z.val : ℤ))).length :=
      ((hperm.filter _).length_eq).symm
    have hsl := h2q3ngk_slice (fun p : List ℤ => p.getD 0 0) (fun p : List ℤ => p.getD 1 0)
      (z.val : ℤ) Sp (h2q3ngkSp_first_mono ie)
    have hRz : h2Q3NRl Sp z.val = (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).map
        fun p => p.getD 1 0 := rfl
    have hSplen : Sp.length = IT.length := by
      rw [hperm.length_eq]; simp [h2Q3NSorted, (List.perm_insertionSort _ _).length_eq]
    set c' := (Sp.filter fun p => decide (p.getD 0 0 < (z.val : ℤ))).length with hc'
    have hbound : c' + (rl z).length ≤ IT.length := by
      have e1 : (h2Q3NRl Sp z.val).length = min (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).length
          (Sp.length - c') := by rw [hRz, hsl]; simp
      have e2 : (h2Q3NRl Sp z.val).length = (Sp.filter fun p => decide (p.getD 0 0 = (z.val : ℤ))).length := by
        rw [hRz]; simp
      rw [e2] at e1
      have e3 := min_eq_left_iff.mp e1.symm
      have e4 : c' ≤ Sp.length := List.length_filter_le _ _
      rw [hlenz, e2]
      omega
    refine ⟨?_, ?_, ⟨Nat.zero_le _, by beta_reduce; rw [hc]; omega, ?_⟩, ?_, ?_⟩
    · have := A3 z
      beta_reduce
      rw [hlenz]; exact this
    · beta_reduce
      rw [hc, show (rl z).map (fun s => (s.val : ℤ)) = h2Q3NRl Sp z.val from hz, hRz, hsl]
      exact h2q3ngk_seg_slice A5 c' _
    · beta_reduce; rw [hc]
      exact h2q3ngk_dense_sub D5 (by omega)
    · have := hP
      rw [← hz, List.pairwise_map] at this
      exact this.imp fun h => by exact_mod_cast h
    · intro e
      rw [← hie z e]
      constructor
      · rintro ⟨s, hs, rfl⟩
        have : (s.val : ℤ) ∈ h2Q3NRl Sp z.val := by rw [← hz]; exact List.mem_map_of_mem hs
        obtain ⟨e', he', hv⟩ := hmem _ this
        have hv' : s.val = D.idxOf e' := by exact_mod_cast hv
        have : D[s.val]'s.2 = e' := by
          simp only [hv']; exact List.getElem_idxOf _
        beta_reduce; rw [this]; exact he'
      · intro he
        have hin := hmem2 e he
        rw [← hz] at hin
        obtain ⟨s, hs, hsv⟩ := List.mem_map.mp hin
        refine ⟨s, hs, ?_⟩
        have hsv' : s.val = D.idxOf e := by exact_mod_cast hsv
        beta_reduce; simp only [hsv']; exact List.getElem_idxOf _
  · intro s
    have hs : D[s.val]'s.2 ∈ D := List.getElem_mem _
    obtain ⟨z, hz⟩ := (h2q3ngk_dist_mem ie hl _).mp hs
    refine ⟨z, ?_⟩
    have hnd' : D.Nodup := hsorted.imp (fun h => ne_of_lt h)
    have hin := (hRl z).2.2.2.1 _ hz
    have hidx : D.idxOf (D[s.val]'s.2) = s.val := hnd'.idxOf_getElem s.val s.2
    rw [hidx, ← hrl z] at hin
    obtain ⟨s', hs', hsv⟩ := List.mem_map.mp hin
    have : s' = s := Fin.ext (by exact_mod_cast hsv)
    exact this ▸ hs'
  · calc ∑ z, (rl z).length = ∑ z, (ie z).length := by
          apply Finset.sum_congr rfl
          intro z _
          have h1 := congrArg List.length (hrl z)
          simp only [List.length_map] at h1
          rw [h1]; exact (hRl z).2.2.2.2
      _ ≤ B := hB

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners `groups`, G4 `driver`: the procedure and its register segments
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Reads: `r₀`, the request count `reqs` (`M[10]`) and `w = 2F+3` (`M[13]`). -/
def h2q3ngkDrvRd : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 5 (M (v 3 +' k 1)) ;; .set 6 (M (v 5 +' k 1)) ;;
  .set 7 (M (v 6 +' k 1)) ;; .set 8 (M (v 7 +' k 9)) ;; .set 9 (M (v 7 +' k 10)) ;;
  .set 10 (v 9 -' v 8) ;; .set 11 (M (v 5 +' k 3)) ;; .set 12 (M (v 11)) ;;
  .set 13 (v 12 +' v 12 +' k 3)

/-- The layout from the item count `M[14]`. -/
def h2q3ngkDrvLay : Stmt :=
  .set 15 (v 13 +' k 1) ;; .set 16 (v 2 +' v 14 *' v 15) ;; .set 17 (v 16 +' v 14 *' v 15) ;;
  .set 18 (v 17 +' v 14 *' v 13) ;; .set 19 (v 18 +' v 14 +' v 14) ;;
  .set 20 (v 19 +' v 14 +' v 14) ;; .set 21 (v 20 +' v 10 +' v 10) ;; .set 22 (v 21 +' v 14)

/-- The five record words. -/
def h2q3ngkDrvRec : Stmt :=
  .store (v 22) (v 22 +' k 5) ;; .store (v 22 +' k 1) (v 3) ;; .store (v 22 +' k 2) (v 23) ;;
  .store (v 22 +' k 3) (v 17) ;; .store (v 22 +' k 4) (v 20) ;; .set 0 (v 22)

/-- The procedure `driver`. -/
def h2q3ngkDrvBody (A : H2Q3NGAddr) : Stmt :=
  h2q3ngkDrvRd ;; .call A.gcopy [v 1, v 2] 14 ;; h2q3ngkDrvLay ;;
  .call A.sort [v 14, v 15, v 2, v 16] 24 ;; .call A.gnum [v 2, v 14, v 13, v 17, v 18] 23 ;;
  .call A.sort [v 14, k 2, v 18, v 19] 24 ;; .call A.rlist [v 18, v 14, v 10, v 20, v 21] 24 ;;
  h2q3ngkDrvRec

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3ngkDrvRd_run {σ : State} {r : Set ℤ} {r₂ fr₂ r₀ rd ra ctx geo F reqs : ℕ}
    (hS : Std lim) (h1 : σ.loc 1 = r₂)
    (t1 : σ.mem (r₂+1) = r₀) (l1 : ((r₂+1 : ℕ) : ℤ) ∈ r)
    (hrd : σ.mem (r₀+1) = rd) (lrd : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (hra : σ.mem (rd+1) = ra) (lra : ((rd+1 : ℕ) : ℤ) ∈ r)
    (hgeo : σ.mem (rd+3) = geo) (lgeo : ((rd+3 : ℕ) : ℤ) ∈ r)
    (hctx : σ.mem (ra+1) = ctx) (lctx : ((ra+1 : ℕ) : ℤ) ∈ r)
    (hreq : σ.mem (ctx+10)-σ.mem (ctx+9) = (reqs : ℤ))
    (l9 : ((ctx+9 : ℕ) : ℤ) ∈ r) (l10 : ((ctx+10 : ℕ) : ℤ) ∈ r)
    (hF : σ.mem geo = F) (lF : (geo : ℤ) ∈ r)
    (hsp : r₂+1 < lim.space) (hsp2 : rd+4 < lim.space) (hsp3 : ra+2 < lim.space)
    (hsp4 : ctx+11 < lim.space) (hsp5 : r₀+2 < lim.space) (hsp6 : geo < lim.space)
    (hFw : 2*F+3 ≤ lim.space) (hrw : (reqs : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ngkDrvRd σ r 200 fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 →
        σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = r₀ ∧
      σ'.loc 10 = reqs ∧ σ'.loc 13 = ((2*F+3 : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkDrvRd
  refine IEnds.ngkSetV (r₀ : ℤ) (by rw [ngk_ldval (A := r₂) h1]; exact t1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply])]; exact hrd)
    (by ngk_side []) (by ngk_side [lrd]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact hra)
    (by ngk_side []) (by ngk_side [lra]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact hctx)
    (by ngk_side []) (by ngk_side [lctx]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (σ.mem (ctx+9)) (by rw [ngk_ldval (A := ctx) (by simp [Function.update_apply])])
    (by ngk_side []) (by ngk_side [l9]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (σ.mem (ctx+10)) (by rw [ngk_ldval (A := ctx) (by simp [Function.update_apply])])
    (by ngk_side []) (by ngk_side [l10]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (reqs : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]; omega)
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact hgeo)
    (by ngk_side []) (by ngk_side [lgeo]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact hF)
    (by ngk_side []) (by ngk_side [lF]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((2*F+3 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply]; omega)
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x h3 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h3, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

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
# H2 / Q3, owners `groups`, G4 `driver`: run lemmas for the layout and the record
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

macro "ngk_val" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, Function.update_apply, $ts,*] <;> (push_cast; ring)))

/-- Side conditions of one step, with a linear fallback for the products. -/
macro "ngk_lin" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, $ts,*] <;>
    first | omega | assumption_mod_cast | (push_cast at *; and_intros <;> nlinarith)))

theorem h2q3ngkDrvLay_run {σ : State} {r : Set ℤ} {fr₂ m w reqs : ℕ}
    (hS : Std lim) (h2 : σ.loc 2 = fr₂) (h10 : σ.loc 10 = reqs)
    (h13 : σ.loc 13 = (w : ℤ)) (h14 : σ.loc 14 = m)
    (hsp : fr₂+(m+1)*(3*w+7)+2*reqs+5 ≤ lim.space) :
    IEnds lim P d h2q3ngkDrvLay σ r 100 fun σ' r' =>
      (∀ x, (x < 15 ∨ 22 < x) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 15 = ((w+1 : ℕ) : ℤ) ∧ σ'.loc 16 = ((fr₂+m*(w+1) : ℕ) : ℤ) ∧
      σ'.loc 17 = ((fr₂+m*(w+1)+m*(w+1) : ℕ) : ℤ) ∧
      σ'.loc 18 = ((fr₂+m*(w+1)+m*(w+1)+m*(w) : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m : ℕ) : ℤ) ∧
      σ'.loc 20 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m : ℕ) : ℤ) ∧
      σ'.loc 21 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs : ℕ) : ℤ) ∧
      σ'.loc 22 = ((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs+m : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hFw : w+1 ≤ lim.space := by nlinarith
  have hmF : (0:ℤ) ≤ (m:ℤ)*w := by positivity
  unfold h2q3ngkDrvLay
  refine IEnds.ngkSetV (((w+1) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (((fr₂+m*(w+1)+m*(w+1)+m*(w)+m+m+m+m+reqs+reqs+m) : ℕ) : ℤ) (by ngk_val [h13, h2, h10, h14]) (by ngk_lin [h13, h2, h10, h14]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨fun x hx => by simp [Function.update_apply]; omega, rfl, rfl, ?_⟩
  simp [Function.update_apply]

theorem h2q3ngkDrvRec_run {σ : State} {r : Set ℤ} {rc r₀ ng gdT rOff : ℕ}
    (hS : Std lim) (h22 : σ.loc 22 = rc) (h3 : σ.loc 3 = r₀) (h23 : σ.loc 23 = ng)
    (h17 : σ.loc 17 = gdT) (h20 : σ.loc 20 = rOff) (hsp : rc+5 ≤ lim.space)
    (hv : max (max (max r₀ ng) (max gdT rOff)) 0 ≤ lim.space) :
    IEnds lim P d h2q3ngkDrvRec σ r 100 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+5 ≤ y) → σ'.mem y = σ.mem y) ∧
      σ'.mem rc = ((rc+5 : ℕ) : ℤ) ∧ σ'.mem (rc+1) = r₀ ∧ σ'.mem (rc+2) = ng ∧
      σ'.mem (rc+3) = gdT ∧ σ'.mem (rc+4) = rOff ∧ r ⊆ r' ∧
      (∀ i, i < 5 → ((rc+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3ngkDrvRec
  have hsum : rc+4 < lim.space := by omega
  refine IEnds.ngkStoreV rc ((rc+5 : ℕ) : ℤ) (by ngk_val [h22]) (by ngk_val [h22]) (by ngk_lin [h22]) (by ngk_lin [h22]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h22]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+1) (r₀ : ℤ) (by ngk_val [h22]) (by ngk_val [h3]) (by ngk_lin [h22]) (by ngk_lin [h3]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h3]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+2) (ng : ℤ) (by ngk_val [h22]) (by ngk_val [h23]) (by ngk_lin [h22]) (by ngk_lin [h23]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h23]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+3) (gdT : ℤ) (by ngk_val [h22]) (by ngk_val [h17]) (by ngk_lin [h22]) (by ngk_lin [h17]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h17]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+4) (rOff : ℤ) (by ngk_val [h22]) (by ngk_val [h20]) (by ngk_lin [h22]) (by ngk_lin [h20]) (by omega) (by ngk_lin [h22]) (by ngk_lin [h20]) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by ngk_val [h22]) (by ngk_lin [h22]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨by simp [Function.update_apply], fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy
    simp only [Set.mem_insert_iff]
    right; right; right; right; right; exact hy
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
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
# H2 / Q3, owners `groups`, G4 `driver`: sequencing helpers and the cost arithmetic
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Sequencing with explicit budgets. -/
theorem IEnds.ngkSeq {σ : State} {r : Set ℤ} {s₁ s₂ : Stmt} {Q Q₁ : State → Set ℤ → Prop}
    (T₁ Tr : ℕ) (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' Tr Q) :
    IEnds lim P d (s₁ ;; s₂) σ r (T₁+Tr) Q :=
  IEnds.seq T₁ h₁ (fun σ' r' h => (h₂ σ' r' h).mono (by omega) (fun _ _ h => h)) (by omega)

/-- A call followed by the rest. -/
theorem IEnds.ngkCall {σ : State} {r : Set ℤ} {p x : ℕ} {args : List Expr} {vals : List ℤ}
    {T' : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop}
    (Tc Tr : ℕ) (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (ha : ∀ e ∈ args, e.Safe lim σ)
    (hv : args.map (·.val σ) = vals) (hra : ∀ e ∈ args, OracleNativeExpressionReads σ r e)
    (hd : d < lim.depth) (hT : (args.map Expr.cost).sum+2+T' ≤ Tc)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc x ret, μ'⟩ r' Tr Q) :
    IEnds lim P d (.call p args x ;; s) σ r (Tc+Tr) Q :=
  IEnds.ngkSeq Tc Tr (Q₁ := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update σ.loc x ret, μ'⟩)
    (IEnds.call hp ha hv hra hd hT (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩))
    (by rintro σ' r' ⟨ret, μ', hR, rfl⟩; exact h ret μ' r' hR)

end

/-- The cost arithmetic: all stages fit `c·(work+1)`. -/
theorem h2q3ngk_drv_cost (c0 c1 c2 c3 m F reqs : ℕ) :
    200 + (c1*((m+1)*(2*F+5)+reqs) + 20) + (100 + ((c0*((m+1)*(Nat.log 2 m+1)*(2*F+5)) + 20) +
      ((c2*((m+1)*(2*F+4)) + 20) + ((c0*((m+1)*(Nat.log 2 m+1)*3) + 20) +
      ((c3*(m+reqs+1) + 20) + 100))))) ≤
    (2*c0+c1+c2+c3+700)*(((m+1)*(Nat.log 2 m+1)*(2*F+5)+reqs+1)+1) := by
  set L := Nat.log 2 m + 1 with hL
  have hL1 : 1 ≤ L := by omega
  set X := (m+1)*L*(2*F+5) with hX
  have h1 : (m+1)*(2*F+5) ≤ X := by
    rw [hX]; nlinarith [Nat.zero_le (m*F), Nat.zero_le (m*L)]
  have h2 : (m+1)*(2*F+4) ≤ X := by
    have : (m+1)*(2*F+4) ≤ (m+1)*(2*F+5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h3 : (m+1)*L*3 ≤ X := by
    rw [hX]; exact Nat.mul_le_mul_left _ (by omega)
  have h4 : m+1 ≤ X := by
    have : (m+1)*1 ≤ (m+1)*(2*F+5) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e1 : c1*((m+1)*(2*F+5)+reqs) ≤ c1*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e2 : c0*X ≤ c0*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e3 : c2*((m+1)*(2*F+4)) ≤ c2*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e4 : c0*((m+1)*L*3) ≤ c0*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e5 : c3*(m+reqs+1) ≤ c3*(X+reqs+1+1) := Nat.mul_le_mul_left _ (by omega)
  have e6 : 700 ≤ 700*(X+reqs+1+1) := by nlinarith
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
Registers: 0 = b/ret, 1 = r0, 2 = fr0, 3 = ra, 4 = dsc, 5 = qwTab, 6 = S, 7 = R, 8 = m, 9 = F,
10 = T, 11 = L, 12 = nmax, 13 = partTab, 14 = pickTab, 15 = unitTab, 16 = r', 17 = w0,
18 = loop var z, 19 = call scratch, 20 = pick value.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `ra`, `dsc`, `qwTab`. -/
def h2q3g9Rd1 : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 4 +' k 7))

/-- The plan record: `S,R,m,F,T,L,nmax` (cells `fr0+7+{0,1,2,4,5,6,7}`). -/
def h2q3g9Rd2 : Stmt :=
  .set 6 (M (v 2 +' k 7)) ;; .set 7 (M (v 2 +' k 8)) ;; .set 8 (M (v 2 +' k 9)) ;;
  .set 9 (M (v 2 +' k 11)) ;; .set 10 (M (v 2 +' k 12)) ;; .set 11 (M (v 2 +' k 13)) ;;
  .set 12 (M (v 2 +' k 14))

/-- The layout. -/
def h2q3g9Lay : Stmt :=
  .set 13 (v 2 +' k 15) ;; .set 14 (v 13 +' v 10 *' v 6) ;; .set 15 (v 14 +' v 7) ;;
  .set 16 (v 15 +' v 10 *' v 9 *' (v 11 +' k 2)) ;; .set 17 (v 16 +' k 4)

/-- The header `[F,T,L,nmax,partTab,pickTab,unitTab]` at `fr0`. -/
def h2q3g9Hdr : Stmt :=
  .store (v 2) (v 9) ;; .store (v 2 +' k 1) (v 10) ;; .store (v 2 +' k 2) (v 11) ;;
  .store (v 2 +' k 3) (v 12) ;; .store (v 2 +' k 4) (v 13) ;; .store (v 2 +' k 5) (v 14) ;;
  .store (v 2 +' k 6) (v 15)

/-- One request: `pickTab+z := pick(S,F,T,partTab, qwTab+z*S, w0)`. -/
def h2q3g9Loop (pick : ℕ) : Stmt :=
  Stmt.for 18 (v 7)
    (.call pick [v 6, v 9, v 10, v 13, v 5 +' v 18 *' v 6, v 17] 20 ;;
      .store (v 14 +' v 18) (v 20))

/-- The record `[fr', ra, dsc, geo]` at `r'`, result `r'`. -/
def h2q3g9Rec : Stmt :=
  .store (v 16) (v 17) ;; .store (v 16 +' k 1) (v 3) ;; .store (v 16 +' k 2) (v 4) ;;
  .store (v 16 +' k 3) (v 2) ;; .set 0 (v 16)

/-- Everything after the plan call. -/
def h2q3g9Tail (A : H2Q3GAddr) : Stmt :=
  h2q3g9Rd2 ;; h2q3g9Lay ;; h2q3g9Hdr ;; .call A.rows [v 6, v 9, v 10, v 13, v 17] 19 ;;
  h2q3g9Loop A.pick ;; .call A.units [v 8, v 9, v 11, v 10, v 15] 19 ;; h2q3g9Rec

/-- The driver body. -/
def h2q3g9Body (A : H2Q3GAddr) : Stmt :=
  h2q3g9Rd1 ;; .call A.plan [v 1, v 2 +' k 7, v 2 +' k 15] 19 ;; h2q3g9Tail A

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: run lemmas of the straight-line blocks
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9Rd1_run {σ : State} {r : Set ℤ} {r₀ ra dsc qw : ℕ} (hS : Std lim)
    (h1 : σ.loc 1 = r₀) (m1 : σ.mem (r₀+1) = ra) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (m2 : σ.mem (r₀+2) = dsc) (l2 : ((r₀+2 : ℕ) : ℤ) ∈ r)
    (m7 : σ.mem (dsc+7) = qw) (l7 : ((dsc+7 : ℕ) : ℤ) ∈ r)
    (hsp : max (r₀+2) (dsc+7) < lim.space) :
    IEnds lim P d h2q3g9Rd1 σ r 100 fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 3 = ra ∧ σ'.loc 4 = dsc ∧ σ'.loc 5 = qw := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3g9Rd1
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := r₀) h1]; exact m1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := r₀) (by simp [Function.update_apply, h1])]; exact m2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (qw : ℤ) (by rw [ngk_ldval (A := dsc) (by simp [Function.update_apply])]; exact m7)
    (by ngk_side []) (by ngk_side [l7]) (by ngk_side []) ?_
  refine ⟨fun x h3 h4 h5 => ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Function.update_apply, h3, h4, h5]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

theorem h2q3g9Rd2_run {σ : State} {r : Set ℤ} {fr₀ S R m n F T L nm : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀)
    (hseg : Seg σ.mem (fr₀+7) [(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])
    (hden : oracleLightDenseSpan r (fr₀+7 : ℕ) 8) (hsp : fr₀+15 < lim.space) :
    IEnds lim P d h2q3g9Rd2 σ r 200 fun σ' r' =>
      (∀ x, x < 6 ∨ 12 < x → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 6 = S ∧ σ'.loc 7 = R ∧ σ'.loc 8 = m ∧ σ'.loc 9 = F ∧ σ'.loc 10 = T ∧
        σ'.loc 11 = L ∧ σ'.loc 12 = nm := by
  have hw := hS.space_le
  have hc := hS.const_le
  have lv : ∀ i : ℕ, i < 8 → ((fr₀+7+i : ℕ) : ℤ) ∈ r := fun i hi => by
    have := hden i (by positivity) (by exact_mod_cast hi); simpa using this
  have g : ∀ i w, i < 8 → ([(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])[i]? = some w →
      σ.mem (fr₀+7+i) = w := fun i w _ hi => by
    obtain ⟨hl, e⟩ := List.getElem?_eq_some_iff.mp hi
    rw [hseg i hl, e]
  have a0 := g 0 _ (by omega) rfl
  have a1 := g 1 _ (by omega) rfl
  have a2 := g 2 _ (by omega) rfl
  have a4 := g 4 _ (by omega) rfl
  have a5 := g 5 _ (by omega) rfl
  have a6 := g 6 _ (by omega) rfl
  have a7 := g 7 _ (by omega) rfl
  have l0 := lv 0 (by omega)
  have l1 := lv 1 (by omega)
  have l2 := lv 2 (by omega)
  have l4 := lv 4 (by omega)
  have l5 := lv 5 (by omega)
  have l6 := lv 6 (by omega)
  have l7 := lv 7 (by omega)
  unfold h2q3g9Rd2
  refine IEnds.ngkSetV (S : ℤ) (by rw [ngk_ldval (A := fr₀) h2]; exact a0)
    (by ngk_side [h2]) (by ngk_side [h2, l0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (R : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a1)
    (by ngk_side [h2]) (by ngk_side [h2, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (m : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a2)
    (by ngk_side [h2]) (by ngk_side [h2, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a4)
    (by ngk_side [h2]) (by ngk_side [h2, l4]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (T : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a5)
    (by ngk_side [h2]) (by ngk_side [h2, l5]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a6)
    (by ngk_side [h2]) (by ngk_side [h2, l6]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (nm : ℤ) (by rw [ngk_ldval (A := fr₀) (by simp [Function.update_apply, h2])]; exact a7)
    (by ngk_side [h2]) (by ngk_side [h2, l7]) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
    omega
  all_goals simp [Function.update_apply]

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
# H2 / Q3 geometry, p9 `driver`: layout, header and record run lemmas
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9Lay_run {σ : State} {r : Set ℤ} {fr₀ S R F T L : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h6 : σ.loc 6 = S) (h7 : σ.loc 7 = R) (h9 : σ.loc 9 = F)
    (h10 : σ.loc 10 = T) (h11 : σ.loc 11 = L)
    (hsp : fr₀+15+T*S+R+T*F*(L+2)+4 ≤ lim.space) (hL : (L : ℤ)+2 ≤ lim.word) :
    IEnds lim P d h2q3g9Lay σ r 100 fun σ' r' =>
      (∀ x, x < 13 ∨ 17 < x → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
        σ'.loc 13 = ((fr₀+15 : ℕ) : ℤ) ∧ σ'.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) ∧
        σ'.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) ∧
        σ'.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) ∧
        σ'.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hTF : 0 ≤ (T : ℤ)*F := by positivity
  have hTS : 0 ≤ (T : ℤ)*S := by positivity
  have hq : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have hq2 : (T*F : ℕ) ≤ lim.space := by omega
  have hq3 : T*S ≤ lim.space := by omega
  unfold h2q3g9Lay
  refine IEnds.ngkSetV (((fr₀+15) : ℕ) : ℤ) (by ngk_val [h2]) (by ngk_lin [h2]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S) : ℕ) : ℤ) (by ngk_val [h6, h10]) (by ngk_lin [h6, h10]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S+R) : ℕ) : ℤ) (by ngk_val [h7]) (by ngk_lin [h7]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetV (((fr₀+15+T*S+R+T*F*(L+2)) : ℕ) : ℤ) (by ngk_val [h9, h10, h11]) (by ngk_lin [h9, h10, h11]) (by ngk_lin []) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (((fr₀+15+T*S+R+T*F*(L+2)+4) : ℕ) : ℤ) (by ngk_val []) (by ngk_lin []) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨fun x hx => by simp [Function.update_apply]; omega, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply]

theorem h2q3g9Hdr_run {σ : State} {r : Set ℤ} {fr₀ F T L nm pt pk ut : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h9 : σ.loc 9 = F) (h10 : σ.loc 10 = T) (h11 : σ.loc 11 = L)
    (h12 : σ.loc 12 = nm) (h13 : σ.loc 13 = pt) (h14 : σ.loc 14 = pk) (h15 : σ.loc 15 = ut)
    (hsp : fr₀+7 ≤ lim.space) (hLw : (L : ℤ) ≤ lim.word)
    (hv : (F : ℤ) ≤ lim.word ∧ (T : ℤ) ≤ lim.word ∧ (nm : ℤ) ≤ lim.word ∧ (pt : ℤ) ≤ lim.word ∧
      (pk : ℤ) ≤ lim.word ∧ (ut : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3g9Hdr σ r 200 fun σ' r' =>
      σ'.loc = σ.loc ∧ (∀ y, (y < fr₀ ∨ fr₀+7 ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      Seg σ'.mem fr₀ [(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ),(pt : ℤ),(pk : ℤ),(ut : ℤ)] ∧
      (∀ i, i < 7 → ((fr₀+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨v1, v2, v4, v5, v6, v7⟩ := hv
  unfold h2q3g9Hdr
  refine IEnds.ngkStoreV fr₀ (F : ℤ) (by ngk_val [h2]) (by ngk_val [h9]) (by ngk_lin [h2]) (by ngk_lin [h9]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h9]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+1) (T : ℤ) (by ngk_val [h2]) (by ngk_val [h10]) (by ngk_lin [h2]) (by ngk_lin [h10]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h10]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+2) (L : ℤ) (by ngk_val [h2]) (by ngk_val [h11]) (by ngk_lin [h2]) (by ngk_lin [h11]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h11]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+3) (nm : ℤ) (by ngk_val [h2]) (by ngk_val [h12]) (by ngk_lin [h2]) (by ngk_lin [h12]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h12]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+4) (pt : ℤ) (by ngk_val [h2]) (by ngk_val [h13]) (by ngk_lin [h2]) (by ngk_lin [h13]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h13]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (fr₀+5) (pk : ℤ) (by ngk_val [h2]) (by ngk_val [h14]) (by ngk_lin [h2]) (by ngk_lin [h14]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h14]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreLV (fr₀+6) (ut : ℤ) (by ngk_val [h2]) (by ngk_val [h15]) (by ngk_lin [h2]) (by ngk_lin [h15]) (by omega) (by ngk_lin [h2]) (by ngk_lin [h15]) (by ngk_lin []) ?_
  refine ⟨rfl, fun y hy => ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro y hy
    simp only [Set.mem_insert_iff]
    tauto
  · intro i hi
    simp at hi
    interval_cases i <;> simp [Function.update_apply]
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

theorem h2q3g9Rec_run {σ : State} {r : Set ℤ} {fr₀ ra dsc rc w0 : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h3 : σ.loc 3 = ra) (h4 : σ.loc 4 = dsc) (h16 : σ.loc 16 = rc)
    (h17 : σ.loc 17 = w0) (hsp : rc+4 ≤ lim.space)
    (hv : (w0 : ℤ) ≤ lim.word ∧ (ra : ℤ) ≤ lim.word ∧ (dsc : ℤ) ≤ lim.word ∧ (fr₀ : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3g9Rec σ r 100 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+4 ≤ y) → σ'.mem y = σ.mem y) ∧
      σ'.mem rc = (w0 : ℤ) ∧ σ'.mem (rc+1) = ra ∧ σ'.mem (rc+2) = dsc ∧ σ'.mem (rc+3) = fr₀ ∧
      r ⊆ r' ∧ (∀ i, i < 4 → ((rc+i : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨v1, v2, v3, v4⟩ := hv
  unfold h2q3g9Rec
  refine IEnds.ngkStoreV rc (w0 : ℤ) (by ngk_val [h16]) (by ngk_val [h17]) (by ngk_lin [h16]) (by ngk_lin [h17]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h17]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+1) (ra : ℤ) (by ngk_val [h16]) (by ngk_val [h3]) (by ngk_lin [h16]) (by ngk_lin [h3]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h3]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+2) (dsc : ℤ) (by ngk_val [h16]) (by ngk_val [h4]) (by ngk_lin [h16]) (by ngk_lin [h4]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h4]) (by ngk_lin []) ?_
  refine IEnds.ngkStoreV (rc+3) (fr₀ : ℤ) (by ngk_val [h16]) (by ngk_val [h2]) (by ngk_lin [h16]) (by ngk_lin [h2]) (by omega) (by ngk_lin [h16]) (by ngk_lin [h2]) (by ngk_lin []) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by ngk_val [h16]) (by ngk_lin [h16]) (by ngk_lin []) (by ngk_lin []) ?_
  refine ⟨by simp [Function.update_apply], fun y hy => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro y hy; simp only [Set.mem_insert_iff]; tauto
  · intro i hi; simp only [Set.mem_insert_iff]; interval_cases i <;> simp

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
# H2 / Q3 geometry, p9 `driver`: the word arithmetic
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- `h2q3gW` is at least `2^13 · 2^E · 2^|sizes| · (n+1)^2`. -/
theorem h2q3g9_W_ge (C : MixCert) (x : OracleInst) :
    2^13*(2^(8*(h2q3gDen C+2)^2)*2^C.g.sizes.length)*(x.n+1)^2 ≤ h2q3gW C x := by
  unfold h2q3gW polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h2 : 2^13*(2^(8*(h2q3gDen C+2)^2)*2^C.g.sizes.length) ≤
      2^(h2Q3ValK+8*(h2q3gDen C+2)^2+C.g.sizes.length) := by
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by unfold h2Q3ValK; omega)
  have h3 : (x.n+1)^2 ≤ (x.n+1)^h2Q3ValK := Nat.pow_le_pow_right (by omega) (by unfold h2Q3ValK; omega)
  exact Nat.mul_le_mul h2 h3

theorem h2q3g9_W_sum (C : MixCert) (x : OracleInst) (m F T L : ℕ) (hm : m ≤ 2*x.n)
    (hF : F ≤ 22*x.n) (hT : T ≤ 23*x.n+1) (hL : L+2 ≤ C.g.sizes.length+1) :
    h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) ≤ h2q3gW C x := by
  refine le_trans ?_ (h2q3g9_W_ge C x)
  set N := x.n+1 with hN
  set X := 2^(8*(h2q3gDen C+2)^2) with hX
  set Y := 2^C.g.sizes.length with hY
  have hN1 : 1 ≤ N := by omega
  have hX1 : 1 ≤ X := Nat.one_le_two_pow
  have hY1 : 1 ≤ Y := Nat.one_le_two_pow
  have hE : 8*(h2q3gDen C+2)^2 ≤ X := le_of_lt Nat.lt_two_pow_self
  have hl : C.g.sizes.length+1 ≤ Y := Nat.lt_two_pow_self
  have hXY : 1 ≤ X*Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hN2 : N ≤ N^2 := by nlinarith
  have t1 : h2q3gUW C m ≤ X*(2*N) := by
    unfold h2q3gUW
    exact Nat.mul_le_mul hE (by omega)
  have t2 : 8*(m+1)*(F+1) ≤ 8*(2*N)*(23*N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
  have t3 : 8*(T+1)*(F+1)*(L+2) ≤ 8*(24*N)*(23*N)*Y :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)) (by omega)
  have u1 : X*(2*N) ≤ X*Y*N^2*2 := by nlinarith [Nat.zero_le (X*Y*N^2), Nat.mul_le_mul hX1 hY1]
  have u2 : 8*(2*N)*(23*N) ≤ X*Y*N^2*368 := by nlinarith [Nat.mul_le_mul_right (N^2) hXY]
  have u3 : 8*(24*N)*(23*N)*Y ≤ X*Y*N^2*4416 := by
    have : 8*(24*N)*(23*N)*Y = N^2*Y*4416 := by ring
    rw [this]; nlinarith [Nat.zero_le (N^2*Y)]
  have : 2^13 = 8192 := by norm_num
  rw [this]
  nlinarith [Nat.zero_le (X*Y*N^2)]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the numeric facts of the plan on a record
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_N3 (n q : ℕ) (h : q ≤ 200000*(n+1)^3) : q ≤ 2^30*(n+1)^8 := by
  have h1 : (n+1)^3 ≤ (n+1)^8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

theorem h2q3g9_plan_FQ (C : MixCert) (F₀ n S : ℕ) : (h2q3gPlan C F₀ n S).F ≤ F₀+1 := by
  unfold h2q3gPlan
  dsimp only
  split_ifs
  · simp only [max_le_iff]; omega
  · simp

/-- Numeric facts of the plan on a banked record. -/
theorem h2q3g9_nums (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {o : H2Q3GObj x hp}
    (hrec : o.Rec Q ps lim hn source plan b hb mem live) :
    let pl := h2q3gPlan C Q.F x.n (h2QSites x hp)
    0 < h2QSites x hp ∧ 1 ≤ pl.F ∧ pl.F ≤ h2QSites x hp ∧ pl.F ≤ Q.F+1 ∧
    pl.T = (h2q3gFam pl.F (h2QSites x hp)).length ∧ pl.L+1 ≤ C.g.sizes.length ∧
    8*(pl.T+1)*(h2QSites x hp+1)*(pl.F+1) ≤ h2q3gW C x ∧
    h2q3gUW C (2*mid x hp)+8*(2*mid x hp+1)*(pl.F+1)+8*(pl.T+1)*(pl.F+1)*(pl.L+2) ≤ h2q3gW C x := by
  dsimp only
  obtain ⟨dsc, ctx, lo, F⟩ := h2q3gk4_facts hrec
  obtain ⟨hg, hs1, hp1⟩ := F.guard
  obtain ⟨hsp0, hmid1, hmidn, hS22, hS2⟩ := h2q3gk4_nb x hp hg hs1 hp1
  obtain ⟨hF1, hFS, hT, hL, -, -⟩ := h2q3gm_plan_facts C Q.F x.n (h2QSites x hp) (by omega)
  obtain ⟨-, hT2, -⟩ := h2q3gkc_plan C Q.F x.n (h2QSites x hp)
  set pl := h2q3gPlan C Q.F x.n (h2QSites x hp) with hpl
  refine ⟨by omega, hF1, hFS, h2q3g9_plan_FQ C _ _ _, hT, hL, ?_, ?_⟩
  · apply h2q3gk4_W_ge C x _ (h2q3g9_N3 x.n _ ?_)
    set N := x.n+1 with hN
    have a1 : pl.T+1 ≤ 24*N := by omega
    have a2 : h2QSites x hp+1 ≤ 23*N := by omega
    have a3 : pl.F+1 ≤ 23*N := by omega
    calc 8*(pl.T+1)*(h2QSites x hp+1)*(pl.F+1) ≤ 8*(24*N)*(23*N)*(23*N) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 8 a1) a2) a3
      _ ≤ 200000*N^3 := by nlinarith [Nat.zero_le (N^3)]
  · apply h2q3g9_W_sum C x _ _ _ _ (by omega) (by omega) (by omega) (by omega)

end
end Frontier
end APSPResearch
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the call stages (plan, rows, units)

Each stage is one `IEnds` of a single call statement with the post the driver needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The rows stage. -/
theorem h2q3g9_rows_stage (cw : ℕ) (A : H2Q3GAddr) (hR : H2Q3GRowsSpec cw A P)
    {σ : State} {r : Set ℤ} {S F T pt w0 : ℕ} (hS : Std lim)
    (h6 : σ.loc 6 = S) (h9 : σ.loc 9 = F) (h10 : σ.loc 10 = T) (h13 : σ.loc 13 = pt)
    (h17 : σ.loc 17 = w0) (hd : d+11+F ≤ lim.depth) (hF : 1 ≤ F)
    (hT : T = (h2q3gFam F S).length) (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hpt : pt+T*S ≤ w0) (hws : w0+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (.call A.rows [v 6, v 9, v 10, v 13, v 17] 19) σ r (cw*h2q3gRowsTime S F T+20)
      fun σ' r' => (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => (y < pt ∨ pt+T*S ≤ y) ∧ (y < w0 ∨ w0+h2q3gRowWs S F ≤ y)) σ.mem σ'.mem ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' pt (T*S) ∧
        ∀ τ < T, ∀ i < S, σ'.mem (pt+τ*S+i) = (h2q3gRow F S τ i : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcall := hR lim (d+1) S F T pt w0 σ.mem r hS (by omega) hF hT hW (by omega) hws
  refine IEnds.call (σ := σ) (T' := cw*h2q3gRowsTime S F T) (vals := [(S : ℤ),(F : ℤ),(T : ℤ),(pt : ℤ),(w0 : ℤ)])
    hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simp [Expr.val, h6, h9, h10, h13, h17]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    refine ⟨fun x hx => by simp [Function.update_apply, hx], s1, s2, ?_, s4⟩
    simpa using s3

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
# H2 / Q3 geometry, p9 `driver`: the plan and units call stages
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The units stage. -/
theorem h2q3g9_units_stage (C : MixCert) (cu : ℕ) (A : H2Q3GAddr) (hU : H2Q3GUnitsSpec C cu A P)
    {σ : State} {r : Set ℤ} {m F L T ut : ℕ} (hS : Std lim)
    (h8 : σ.loc 8 = m) (h9 : σ.loc 9 = F) (h11 : σ.loc 11 = L) (h10 : σ.loc 10 = T)
    (h15 : σ.loc 15 = ut) (hd : d+9+F ≤ lim.depth) (hF : 1 ≤ F) (hL : L+1 ≤ C.g.sizes.length)
    (hW : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hsp : ut+T*F*(L+2) ≤ lim.space) :
    IEnds lim P d (.call A.units [v 8, v 9, v 11, v 10, v 15] 19) σ r (cu*h2q3gUnitsTime m F L T+20)
      fun σ' r' => (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => y < ut ∨ ut+T*F*(L+2) ≤ y) σ.mem σ'.mem ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' ut (T*F*(L+2)) ∧
        ∀ τ < T, ∀ f < F, ∀ k < L+2, σ'.mem (ut+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hcall := hU lim (d+1) m F L T ut σ.mem r hS (by omega) hF hL hW hsp
  refine IEnds.call (σ := σ) (T' := cu*h2q3gUnitsTime m F L T)
    (vals := [(m : ℤ),(F : ℤ),(L : ℤ),(T : ℤ),(ut : ℤ)])
    hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simp [Expr.val, h8, h9, h11, h10, h15]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    refine ⟨fun x hx => by simp [Function.update_apply, hx], s1, s2, ?_, s4⟩
    simpa using s3

/-- The plan stage. -/
theorem h2q3g9_plan_stage (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (cp : ℕ) (A : H2Q3GAddr)
    (hPl : H2Q3GPlanSpec C Q ps cp A P) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {o : H2Q3GObj x hp} (hrec : o.Rec Q ps lim hn source plan b hb mem live)
    {σ : State} (hS : Std lim) (hσ : σ.mem = mem) (h1 : σ.loc 1 = o.r₀) (h2 : σ.loc 2 = o.fr₀)
    (hd : d+h2q3gDepth Q.F ≤ lim.depth) (hsp : o.fr₀+79 ≤ lim.space)
    (hword : ((h2q3gW C x : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.call A.plan [v 1, v 2 +' k 7, v 2 +' k 15] 19) σ live
      (cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n+20)
      fun σ' r' => (∀ y, y ≠ 19 → σ'.loc y = σ.loc y) ∧
        SameOn (fun y => (y < o.fr₀+7 ∨ o.fr₀+7+8 ≤ y) ∧ (y < o.fr₀+15 ∨ o.fr₀+15+h2q3gPlanWs ≤ y))
          mem σ'.mem ∧ live ⊆ r' ∧ oracleLightDenseSpan r' ((o.fr₀+7 : ℕ) : ℤ) 8 ∧
        Seg σ'.mem (o.fr₀+7) [(h2QSites x hp : ℤ),(h2QReqs x hp : ℤ),((2*mid x hp : ℕ) : ℤ),(x.n : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).F : ℤ),((h2q3gPlan C Q.F x.n (h2QSites x hp)).T : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).L : ℤ),
          ((h2q3gPlan C Q.F x.n (h2QSites x hp)).nmax : ℤ)] := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hr3 : o.r₀+3 ≤ o.fr₀ := hrec.2.2.2.1
  have hd33 : d+33 ≤ lim.depth := by unfold h2q3gDepth at hd; omega
  have hcall := hPl lim (d+1) hn source plan b hb mem live o (o.fr₀+7) (o.fr₀+15) hrec hS (by omega)
    (by omega) (by omega) (by unfold h2q3gPlanWs; omega) hword
  refine IEnds.call (σ := σ) (T' := cp*h2q3gPlanTime Q.F (h2QSites x hp) x.n)
    (vals := [(o.r₀ : ℤ),((o.fr₀+7 : ℕ) : ℤ),((o.fr₀+15 : ℕ) : ℤ)])
    (by rw [hσ]; exact hcall) ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
  · intro e he; simp at he; rcases he with rfl | rfl | rfl
    · simp [Expr.Safe]
    all_goals (simp [Expr.Safe, Expr.val, h2, abs_le]; omega)
  · simp [Expr.val, h1, h2]
  · intro e he; simp at he; rcases he with rfl | rfl | rfl
    · exact reads_reg rfl
    all_goals (exact reads_reg (by simp [oracleNativeRegisterExpr]))
  · intro ret μ' r' ⟨s1, s2, s3, s4⟩
    exact ⟨fun y hy => by simp [Function.update_apply, hy], s1, s2, s3, s4⟩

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
# H2 / Q3 geometry, p9 `driver`: small lemmas on `h2q3gRow` and `h2q3gPick`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_row_lt (F S τ i : ℕ) (hF : 1 ≤ F) : h2q3gRow F S τ i < F := by
  unfold h2q3gRow
  rcases hg : (h2q3gFam F S)[τ]? with _ | g
  · simp; omega
  · simp only
    split_ifs with h
    · exact (g ⟨i, h⟩).isLt
    · exact hF

theorem h2q3g9_find_congr {α : Type} (p q : α → Bool) (l : List α) (h : ∀ a ∈ l, p a = q a) :
    l.find? p = l.find? q := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.find?_cons, h a (by simp), ih (fun b hb => h b (by simp [hb]))]

theorem h2q3g9_bal_congr (S F : ℕ) (r1 r2 w1 w2 : ℕ → ℕ) (hr : ∀ i < S, r1 i = r2 i)
    (hw : ∀ i < S, w1 i = w2 i) : h2q3gBal S F r1 w1 = h2q3gBal S F r2 w2 := by
  have hp : (List.range S).filter (fun i => w1 i == 0) = (List.range S).filter (fun i => w2 i == 0) :=
    List.filter_congr fun i hi => by rw [hw i (List.mem_range.mp hi)]
  unfold h2q3gBal
  simp only [hp]
  refine congrArg (fun p => (List.range F).all p) (funext fun f => ?_)
  have : (List.range S).filter (fun i => w1 i == 0 && r1 i == f) =
      (List.range S).filter (fun i => w2 i == 0 && r2 i == f) :=
    List.filter_congr fun i hi => by
      rw [hw i (List.mem_range.mp hi), hr i (List.mem_range.mp hi)]
  rw [this]

theorem h2q3g9_pick_congr (S F T : ℕ) (r1 r2 : ℕ → ℕ → ℕ) (w1 w2 : ℕ → ℕ)
    (hr : ∀ τ < T, ∀ i < S, r1 τ i = r2 τ i) (hw : ∀ i < S, w1 i = w2 i) :
    h2q3gPick S F T r1 w1 = h2q3gPick S F T r2 w2 := by
  unfold h2q3gPick
  rw [h2q3g9_find_congr _ (fun τ => h2q3gBal S F (r2 τ) w2) (List.range T)
    (fun τ hτ => h2q3g9_bal_congr S F _ _ _ _ (hr τ (List.mem_range.mp hτ)) hw)]

theorem h2q3g9_dense_sub {r : Set ℤ} {a len : ℕ} (h : oracleLightDenseSpan r a (len : ℤ)) {o l : ℕ}
    (hl : o+l ≤ len) : oracleLightDenseSpan r ((a+o : ℕ) : ℤ) (l : ℤ) := by
  intro i hi0 hi
  have := h (o+i) (by omega) (by omega)
  have e : (a : ℤ)+((o : ℤ)+i) = ((a+o : ℕ) : ℤ)+i := by push_cast; ring
  rwa [e] at this

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the pick loop over the requests
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3g9_dense_snoc {r r' : Set ℤ} {a j : ℕ} (h : oracleLightDenseSpan r a (j : ℤ))
    (hr : r ⊆ r') (hn : ((a+j : ℕ) : ℤ) ∈ r') : oracleLightDenseSpan r' a ((j+1 : ℕ) : ℤ) := by
  intro i hi0 hi
  by_cases hij : i < (j : ℤ)
  · exact hr (h i hi0 hij)
  · have : i = j := by push_cast at hi; omega
    subst this
    simpa using hn

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3g9_pick_loop (ck : ℕ) (A : H2Q3GAddr) (hK : H2Q3GPickSpec ck A P)
    {σ : State} {r : Set ℤ} {S R F T qw pt pk w0 : ℕ} (wd : ℕ → ℕ → ℕ) (hS : Std lim)
    (h5 : σ.loc 5 = qw) (h6 : σ.loc 6 = S) (h7 : σ.loc 7 = R) (h9 : σ.loc 9 = F)
    (h10 : σ.loc 10 = T) (h13 : σ.loc 13 = pt) (h14 : σ.loc 14 = pk) (h17 : σ.loc 17 = w0)
    (hd : d+10+F ≤ lim.depth) (hF : 1 ≤ F)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hrows : ∀ τ < T, ∀ i < S, σ.mem (pt+τ*S+i) = (h2q3gRow F S τ i : ℤ))
    (hdr : oracleLightDenseSpan r pt ((T*S : ℕ) : ℤ)) (hdq : oracleLightDenseSpan r qw ((R*S : ℕ) : ℤ))
    (hqw : ∀ z < R, ∀ j < S, σ.mem (qw+z*S+j) = (wd z j : ℤ))
    (hl1 : qw+R*S ≤ pt) (hl2 : pt+T*S ≤ pk) (hl3 : pk+R ≤ w0)
    (hws : w0+h2q3gPickWs F ≤ lim.space) :
    IEnds lim P d (h2q3g9Loop A.pick) σ r (R*(ck*h2q3gPickTime S F T+80)+20)
      fun σ' r' => (∀ x, x ≠ 18 → x ≠ 20 → σ'.loc x = σ.loc x) ∧
        SameOn (fun y => (y < pk ∨ pk+R ≤ y) ∧ (y < w0 ∨ w0+h2q3gPickWs F ≤ y)) σ.mem σ'.mem ∧
        r ⊆ r' ∧ oracleLightDenseSpan r' pk (R : ℤ) ∧
        ∀ z < R, σ'.mem (pk+z) = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hRw : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : R ≤ lim.space)) hw
  unfold h2q3g9Loop
  refine IEnds.for (i := 18) (hi := v 7)
    (fun j σ1 r1 => (∀ x, x ≠ 18 → x ≠ 20 → σ1.loc x = σ.loc x) ∧
      SameOn (fun y => (y < pk ∨ pk+R ≤ y) ∧ (y < w0 ∨ w0+h2q3gPickWs F ≤ y)) σ.mem σ1.mem ∧
      r ⊆ r1 ∧ oracleLightDenseSpan r1 pk (j : ℤ) ∧
      ∀ z < j, σ1.mem (pk+z) = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ))
    R (ck*h2q3gPickTime S F T+60) ?_ ?_ ?_ ?_ hRw ?_
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h1], fun y _ => rfl, subset_rfl, ?_,
      fun z hz => by omega⟩
    intro i hi0 hi; simp at hi; omega
  · rintro j σ1 r1 hj hc18 ⟨hreg, hsame, hlive, hden, hvals⟩
    have a5 : σ1.loc 5 = qw := by rw [hreg 5 (by omega) (by omega)]; exact h5
    have a6 : σ1.loc 6 = S := by rw [hreg 6 (by omega) (by omega)]; exact h6
    have a9 : σ1.loc 9 = F := by rw [hreg 9 (by omega) (by omega)]; exact h9
    have a10 : σ1.loc 10 = T := by rw [hreg 10 (by omega) (by omega)]; exact h10
    have a13 : σ1.loc 13 = pt := by rw [hreg 13 (by omega) (by omega)]; exact h13
    have a14 : σ1.loc 14 = pk := by rw [hreg 14 (by omega) (by omega)]; exact h14
    have a17 : σ1.loc 17 = w0 := by rw [hreg 17 (by omega) (by omega)]; exact h17
    have hjS : j*S ≤ R*S := Nat.mul_le_mul_right _ hj.le
    have hjS1 : (j+1)*S ≤ R*S := Nat.mul_le_mul_right _ hj
    have hjS2 : (j+1)*S = j*S+S := Nat.succ_mul _ _
    have hm : ∀ y, y < pk → σ1.mem y = σ.mem y := fun y hy => hsame y ⟨Or.inl hy, Or.inl (by omega)⟩
    have hrows1 : ∀ τ < T, ∀ i < S, 0 ≤ σ1.mem (pt+τ*S+i) ∧ σ1.mem (pt+τ*S+i) < F := by
      intro τ hτ i hi
      have := h2q3_idx_lt hτ hi
      rw [hm _ (by omega), hrows τ hτ i hi]
      exact ⟨Int.natCast_nonneg _, by exact_mod_cast h2q3g9_row_lt F S τ i hF⟩
    have hdp : oracleLightDenseSpan r1 pt ((T*S : ℕ) : ℤ) := h2q3_dense_mono hlive hdr
    have hdw : oracleLightDenseSpan r1 ((qw+j*S : ℕ) : ℤ) (S : ℤ) :=
      h2q3_dense_mono hlive (h2q3g9_dense_sub hdq (o := j*S) (l := S) (by omega))
    have hcall := hK lim (d+1) S F T pt (qw+j*S) w0 σ1.mem r1 hS (by omega) hF hW hrows1
      (by simpa using hdp) hdw (Or.inl (by omega)) (Or.inl (by omega)) (by omega) (by omega) hws
    have hjw : ((j*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*S ≤ lim.space)) hw
    have hqj : ((qw+j*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : qw+j*S ≤ lim.space)) hw
    have hvS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ lim.space)) hw
    refine IEnds.ngkCall (ck*h2q3gPickTime S F T+20) 40
      (vals := [(S : ℤ),(F : ℤ),(T : ℤ),(pt : ℤ),((qw+j*S : ℕ) : ℤ),(w0 : ℤ)])
      hcall ?_ ?_ ?_ (by omega) (by simp [Expr.cost]; omega) ?_
    · have h1 : (qw : ℤ)+(j : ℤ)*S ≤ lim.word := by exact_mod_cast hqj
      have h2 : (j : ℤ)*S ≤ lim.word := by exact_mod_cast hjw
      have h3 : (0 : ℤ) ≤ (j : ℤ)*S := by positivity
      have h4 : (0 : ℤ) ≤ qw := by positivity
      intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | (simp [Expr.Safe]; done)
        | (simp only [Expr.Safe, Expr.val, Op.eval, a5, a6, hc18, abs_mul, abs_le]
           rw [abs_of_nonneg (Int.natCast_nonneg j), abs_of_nonneg (Int.natCast_nonneg S)]
           refine ⟨trivial, ⟨trivial, trivial, h2⟩, by linarith, h1⟩)
    · simp [Expr.val, Op.eval, a5, a6, a9, a10, a13, a17, hc18]
    · intro e he; simp at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first
        | exact reads_reg rfl
        | exact reads_reg (by simp [oracleNativeRegisterExpr])
    · rintro ret μ' r' ⟨s1, s2, s3⟩
      have e18 : (⟨Function.update σ1.loc 20 ret, μ'⟩ : State).loc 18 = j := by simp [Function.update_apply, hc18]
      have e14 : (⟨Function.update σ1.loc 20 ret, μ'⟩ : State).loc 14 = pk := by simp [Function.update_apply, a14]
      have hret : ret = (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd j) : ℤ) := by
        rw [s3]
        congr 1
        refine h2q3g9_pick_congr S F T _ _ _ _ (fun τ hτ i hi => ?_) (fun i hi => ?_)
        · have := h2q3_idx_lt hτ hi
          rw [hm _ (by omega), hrows τ hτ i hi, Int.toNat_natCast]
        · have : qw+j*S+i < qw+R*S := by omega
          rw [hm _ (by omega), hqw j hj i hi, Int.toNat_natCast]
      have hpj : pk+j < pk+R := by omega
      refine IEnds.ngkStoreLV (pk+j) ret (by simp [Expr.val, Op.eval, Function.update_apply, hc18, a14]) (by simp [Expr.val]) ?_ ?_ (by omega) ?_ ?_ (by simp [Expr.cost]) ?_
      · simp [Expr.Safe, Expr.val, Op.eval, e14, e18, abs_le]
        constructor <;> (try push_cast) <;> omega
      · simp [Expr.Safe]
      · simp [OracleNativeExpressionReads, oracleNativeRegisterExpr]
      · exact reads_reg (by simp [oracleNativeRegisterExpr])
      · refine ⟨by simp [Function.update_apply, hc18], fun x h1 h2 => ?_, fun y hy => ?_, ?_, ?_, fun z hz => ?_⟩
        · simp [Function.update_apply, h1, h2]; exact hreg x h1 h2
        · show Function.update μ' (pk+j) ret y = σ.mem y
          rw [Function.update_of_ne (by rcases hy.1 with h | h <;> omega), s1 y hy.2]
          exact hsame y hy
        · exact hlive.trans (s2.trans (Set.subset_insert _ _))
        · exact h2q3g9_dense_snoc hden (s2.trans (Set.subset_insert _ _)) (Set.mem_insert _ _)
        · show Function.update μ' (pk+j) ret (pk+z) = _
          by_cases hzj : z = j
          · subst hzj; rw [Function.update_self]; exact hret
          · rw [Function.update_of_ne (by omega), s1 _ (Or.inl (by omega))]
            exact hvals z (by omega)
  · intro σ1 r1 hc ⟨hreg, hsame, hlive, hden, hvals⟩
    exact ⟨hreg, hsame, hlive, hden, hvals⟩
  · rintro j σ1 r1 hj hc18 ⟨hreg, hsame, hlive, hden, hvals⟩
    refine ⟨by simp [Expr.Safe], ?_, reads_reg rfl⟩
    simp [Expr.val, hreg 7 (by omega) (by omega), h7]
  · simp only [Expr.cost]
    have : R*(1+(ck*h2q3gPickTime S F T+60)+7) ≤ R*(ck*h2q3gPickTime S F T+80) :=
      Nat.mul_le_mul_left _ (by omega)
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
# H2 / Q3 geometry, p9 `driver`: the tail of the body (layout, header, rows, picks, units, record)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The postcondition of the tail (the tables are at `pt = fr₀+15`, `pk`, `ut`; record at `rc`). -/
def h2q3g9TailPost (C : MixCert) (S R m F T L nm ra dsc fr₀ : ℕ) (wd : ℕ → ℕ → ℕ)
    (σ σ' : State) (r r' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) ∧
  (∀ y, y < fr₀ → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
  Seg σ'.mem fr₀ [(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ),((fr₀+15 : ℕ) : ℤ),((fr₀+15+T*S : ℕ) : ℤ),
    ((fr₀+15+T*S+R : ℕ) : ℤ)] ∧ oracleLightDenseSpan r' fr₀ 7 ∧
  (∀ τ < T, ∀ i < S, σ'.mem (fr₀+15+τ*S+i) = (h2q3gRow F S τ i : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15 : ℕ) : ℤ) ((T*S : ℕ) : ℤ) ∧
  (∀ z < R, σ'.mem (fr₀+15+T*S+z) =
    (h2q3gPick S F T (fun τ i => h2q3gRow F S τ i) (wd z) : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15+T*S : ℕ) : ℤ) (R : ℤ) ∧
  (∀ τ < T, ∀ f < F, ∀ k < L+2,
    σ'.mem (fr₀+15+T*S+R+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C m F f k : ℤ)) ∧
  oracleLightDenseSpan r' ((fr₀+15+T*S+R : ℕ) : ℤ) ((T*F*(L+2) : ℕ) : ℤ) ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)) = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+1) = ra ∧ σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+2) = dsc ∧
  σ'.mem (fr₀+15+T*S+R+T*F*(L+2)+3) = fr₀ ∧
  (∀ i, i < 4 → ((fr₀+15+T*S+R+T*F*(L+2)+i : ℕ) : ℤ) ∈ r')

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 geometry, p9 `driver`: the tail chain
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3g9_dense_of_mem {r : Set ℤ} {a n : ℕ} (h : ∀ i : ℕ, i < n → ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i hi0 hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
  have := h k (by exact_mod_cast hi)
  simpa using this

private theorem d9k_le8 (a b c : ℕ) : a ≤ 8*(a+1)*(b+1)*(c+1) := by
  nlinarith [Nat.zero_le (a*b), Nat.zero_le (a*c), Nat.zero_le (b*c), Nat.zero_le (a*b*c)]

private theorem d9k_pos8 (a b : ℕ) : 1 ≤ 8*(a+1)*(b+1) := by
  nlinarith [Nat.zero_le (a*b), Nat.zero_le a, Nat.zero_le b]

set_option maxHeartbeats 16000000 in
theorem h2q3g9_tail (C : MixCert) (cw ck cu : ℕ) (A : H2Q3GAddr) (hRows : H2Q3GRowsSpec cw A P)
    (hK : H2Q3GPickSpec ck A P) (hU : H2Q3GUnitsSpec C cu A P) (wd : ℕ → ℕ → ℕ)
    {σ : State} {r : Set ℤ} {fr₀ ra dsc qw S R m n F T L nm : ℕ} (hS : Std lim)
    (h2 : σ.loc 2 = fr₀) (h3 : σ.loc 3 = ra) (h4 : σ.loc 4 = dsc) (h5 : σ.loc 5 = qw)
    (hseg : Seg σ.mem (fr₀+7) [(S : ℤ),(R : ℤ),(m : ℤ),(n : ℤ),(F : ℤ),(T : ℤ),(L : ℤ),(nm : ℤ)])
    (hden : oracleLightDenseSpan r ((fr₀+7 : ℕ) : ℤ) 8)
    (hF : 1 ≤ F) (hT : T = (h2q3gFam F S).length) (hLs : L+1 ≤ C.g.sizes.length)
    (hnm : nm ≤ S)
    (hW1 : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hW2 : ((h2q3gUW C m+8*(m+1)*(F+1)+8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ) ≤ lim.word)
    (hroom : fr₀+15+T*S+R+T*F*(L+2)+4+
      (h2q3gRowWs S F+h2q3gPickWs F+h2q3gPlanWs+64) ≤ lim.space)
    (hra : (ra : ℤ) ≤ lim.word) (hdsc : (dsc : ℤ) ≤ lim.word) (hd : d+11+F ≤ lim.depth)
    (hdq : oracleLightDenseSpan r qw ((R*S : ℕ) : ℤ)) (hql : qw+R*S ≤ fr₀)
    (hqw : ∀ z < R, ∀ j < S, σ.mem (qw+z*S+j) = (wd z j : ℤ)) :
    IEnds lim P d (h2q3g9Tail A) σ r
      (200+(100+(200+((cw*h2q3gRowsTime S F T+20)+((R*(ck*h2q3gPickTime S F T+80)+20)+
        ((cu*h2q3gUnitsTime m F L T+20)+100))))))
      (fun σ' r' => h2q3g9TailPost C S R m F T L nm ra dsc fr₀ wd σ σ' r r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hRW : h2q3gRowWs S F = 4*(S+1)*(F+1)+64 := rfl
  have hPW : h2q3gPickWs F = 4*(F+1)+64 := rfl
  have hPlW : h2q3gPlanWs = 64 := rfl
  have hTS0 : 0 ≤ T*S := Nat.zero_le _
  have hTFL : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega_lite)
  have hLw : (L : ℤ)+2 ≤ lim.word := by
    have : L+2 ≤ 8*(T+1)*(F+1)*(L+2) := by
      have h1 : 1 ≤ 8*(T+1)*(F+1) := d9k_pos8 T F
      calc L+2 = 1*(L+2) := (one_mul _).symm
        _ ≤ (8*(T+1)*(F+1))*(L+2) := Nat.mul_le_mul_right _ h1
    have := le_trans (by exact_mod_cast this : ((L+2 : ℕ) : ℤ) ≤ ((8*(T+1)*(F+1)*(L+2) : ℕ) : ℤ))
      (le_trans (by omega_lite) hW2)
    push_cast at this ⊢; linarith
  unfold h2q3g9Tail
  -- Rd2
  refine IEnds.ngkSeq 200 _ (h2q3g9Rd2_run hS h2 hseg hden (by omega_lite)) ?_
  rintro σ1 r1 ⟨f1, fm1, rfl, g6, g7, g8, g9, g10, g11, g12⟩
  have e2 : σ1.loc 2 = fr₀ := by rw [f1 2 (by omega_lite)]; exact h2
  have e3 : σ1.loc 3 = ra := by rw [f1 3 (by omega_lite)]; exact h3
  have e4 : σ1.loc 4 = dsc := by rw [f1 4 (by omega_lite)]; exact h4
  have e5 : σ1.loc 5 = qw := by rw [f1 5 (by omega_lite)]; exact h5
  -- Lay
  refine IEnds.ngkSeq 100 _ (h2q3g9Lay_run hS e2 g6 g7 g9 g10 g11 (by omega_lite) hLw) ?_
  rintro σ2 r2 ⟨f2, fm2, rfl, l13, l14, l15, l16, l17⟩
  have k2 : σ2.loc 2 = fr₀ := by rw [f2 2 (by omega_lite)]; exact e2
  have k3 : σ2.loc 3 = ra := by rw [f2 3 (by omega_lite)]; exact e3
  have k4 : σ2.loc 4 = dsc := by rw [f2 4 (by omega_lite)]; exact e4
  have k5 : σ2.loc 5 = qw := by rw [f2 5 (by omega_lite)]; exact e5
  have k6 : σ2.loc 6 = S := by rw [f2 6 (by omega_lite)]; exact g6
  have k7 : σ2.loc 7 = R := by rw [f2 7 (by omega_lite)]; exact g7
  have k8 : σ2.loc 8 = m := by rw [f2 8 (by omega_lite)]; exact g8
  have k9 : σ2.loc 9 = F := by rw [f2 9 (by omega_lite)]; exact g9
  have k10 : σ2.loc 10 = T := by rw [f2 10 (by omega_lite)]; exact g10
  have k11 : σ2.loc 11 = L := by rw [f2 11 (by omega_lite)]; exact g11
  have k12 : σ2.loc 12 = nm := by rw [f2 12 (by omega_lite)]; exact g12
  rw [fm1] at fm2
  -- Hdr
  have hLw' : (L : ℤ) ≤ lim.word := by linarith
  have hP : ∀ q, q ≤ 8*(T+1)*(S+1)*(F+1) → (q : ℤ) ≤ lim.word :=
    fun q hq => le_trans (by exact_mod_cast hq) hW1
  have hTq : T ≤ 8*(T+1)*(S+1)*(F+1) := d9k_le8 T S F
  have hFq : F ≤ 8*(T+1)*(S+1)*(F+1) := (d9k_le8 F T S).trans (le_of_eq (by ring))
  have hSq : S ≤ 8*(T+1)*(S+1)*(F+1) := (d9k_le8 S T F).trans (le_of_eq (by ring))
  have hsw : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq => le_trans (by exact_mod_cast hq) hw
  refine IEnds.ngkSeq 200 _ (h2q3g9Hdr_run (σ := σ2) hS k2 k9 k10 k11 k12 l13 l14 l15 (by omega_lite) hLw'
    ⟨hP _ hFq, hP _ hTq, hP _ (by omega_lite), hsw _ (by first | omega_lite | omega), hsw _ (by first | omega_lite | omega), hsw _ (by first | omega_lite | omega)⟩) ?_
  rintro σ3 r3 ⟨fl3, fm3, hr3, hsg3, hmem3⟩
  have n6 : σ3.loc 6 = S := by rw [fl3]; exact k6
  have n9 : σ3.loc 9 = F := by rw [fl3]; exact k9
  have n10 : σ3.loc 10 = T := by rw [fl3]; exact k10
  have n13 : σ3.loc 13 = ((fr₀+15 : ℕ) : ℤ) := by rw [fl3]; exact l13
  have n17 : σ3.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by rw [fl3]; exact l17
  have mem3 : ∀ y, y < fr₀ → σ3.mem y = σ.mem y := fun y hy => by rw [fm3 y (Or.inl hy), fm2]
  -- rows
  have hd' : d+11+F ≤ lim.depth := hd
  refine IEnds.ngkSeq (cw*h2q3gRowsTime S F T+20) _
    (h2q3g9_rows_stage cw A hRows hS n6 n9 n10 n13 n17 hd' hF hT hW1 (by omega_lite) (by first | omega_lite | omega)) ?_
  rintro σ4 r4 ⟨fl4, sm4, hr4, hd4, hrow4⟩
  have k14 : σ3.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) := by rw [fl3]; exact l14
  have k15 : σ3.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) := by rw [fl3]; exact l15
  have n5 : σ3.loc 5 = qw := by rw [fl3]; exact k5
  have n7 : σ3.loc 7 = R := by rw [fl3]; exact k7
  have n8 : σ3.loc 8 = m := by rw [fl3]; exact k8
  have n11 : σ3.loc 11 = L := by rw [fl3]; exact k11
  have n16 : σ3.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) := by rw [fl3]; exact l16
  have n2 : σ3.loc 2 = fr₀ := by rw [fl3]; exact k2
  have n3 : σ3.loc 3 = ra := by rw [fl3]; exact k3
  have n4 : σ3.loc 4 = dsc := by rw [fl3]; exact k4
  have p6 : σ4.loc 6 = S := by rw [fl4 6 (by omega_lite)]; exact n6
  have p5 : σ4.loc 5 = qw := by rw [fl4 5 (by omega_lite)]; exact n5
  have p7 : σ4.loc 7 = R := by rw [fl4 7 (by omega_lite)]; exact n7
  have p9 : σ4.loc 9 = F := by rw [fl4 9 (by omega_lite)]; exact n9
  have p10 : σ4.loc 10 = T := by rw [fl4 10 (by omega_lite)]; exact n10
  have p13 : σ4.loc 13 = ((fr₀+15 : ℕ) : ℤ) := by rw [fl4 13 (by omega_lite)]; exact n13
  have p14 : σ4.loc 14 = ((fr₀+15+T*S : ℕ) : ℤ) := by rw [fl4 14 (by omega_lite)]; exact k14
  have p17 : σ4.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by rw [fl4 17 (by omega_lite)]; exact n17
  have c43 : ∀ y, y < fr₀+15 → σ4.mem y = σ3.mem y := fun y hy => sm4 y ⟨Or.inl hy, Or.inl (by omega_lite)⟩
  have hr34 : r3 ⊆ r4 := by
    intro z hz; exact hr4 hz
  refine IEnds.ngkSeq (R*(ck*h2q3gPickTime S F T+80)+20) _
    (h2q3g9_pick_loop ck A hK wd hS p5 p6 p7 p9 p10 p13 p14 p17 (by omega_lite) hF hW1
      (fun τ hτ i hi => hrow4 τ hτ i hi) (by simpa using hd4)
      (h2q3_dense_mono (hr3.trans hr34) hdq)
      (fun z hz j hj => by
        have : qw+z*S+j < qw+R*S := by
          rw [Nat.add_assoc]
          exact Nat.add_lt_add_left (h2q3_idx_lt hz hj) _
        rw [c43 _ (by omega_lite), mem3 _ (by first | omega_lite | omega)]; exact hqw z hz j hj)
      (by omega_lite) (by first | omega_lite | omega) (by first | omega_lite | omega) (by first | omega_lite | omega)) ?_
  rintro σ5 r5 ⟨fl5, sm5, hr5, hd5, hv5⟩
  have q8 : σ5.loc 8 = m := by rw [fl5 8 (by omega_lite) (by first | omega_lite | omega), fl4 8 (by first | omega_lite | omega)]; exact n8
  have q9 : σ5.loc 9 = F := by rw [fl5 9 (by omega_lite) (by first | omega_lite | omega), fl4 9 (by first | omega_lite | omega)]; exact n9
  have q10 : σ5.loc 10 = T := by rw [fl5 10 (by omega_lite) (by first | omega_lite | omega), fl4 10 (by first | omega_lite | omega)]; exact n10
  have q11 : σ5.loc 11 = L := by rw [fl5 11 (by omega_lite) (by first | omega_lite | omega), fl4 11 (by first | omega_lite | omega)]; exact n11
  have q15 : σ5.loc 15 = ((fr₀+15+T*S+R : ℕ) : ℤ) := by
    rw [fl5 15 (by omega_lite) (by first | omega_lite | omega), fl4 15 (by first | omega_lite | omega)]; exact k15
  refine IEnds.ngkSeq (cu*h2q3gUnitsTime m F L T+20) _
    (h2q3g9_units_stage C cu A hU hS q8 q9 q11 q10 q15 (by omega_lite) hF hLs hW2 (by first | omega_lite | omega)) ?_
  rintro σ6 r6 ⟨fl6, sm6, hr6, hd6, hu6⟩
  have s2' : σ6.loc 2 = fr₀ := by rw [fl6 2 (by omega_lite), fl5 2 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 2 (by first | omega_lite | omega)]; exact n2
  have s3' : σ6.loc 3 = ra := by rw [fl6 3 (by omega_lite), fl5 3 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 3 (by first | omega_lite | omega)]; exact n3
  have s4' : σ6.loc 4 = dsc := by rw [fl6 4 (by omega_lite), fl5 4 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 4 (by first | omega_lite | omega)]; exact n4
  have s16 : σ6.loc 16 = ((fr₀+15+T*S+R+T*F*(L+2) : ℕ) : ℤ) := by
    rw [fl6 16 (by omega_lite), fl5 16 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 16 (by first | omega_lite | omega)]; exact n16
  have s17 : σ6.loc 17 = ((fr₀+15+T*S+R+T*F*(L+2)+4 : ℕ) : ℤ) := by
    rw [fl6 17 (by omega_lite), fl5 17 (by first | omega_lite | omega) (by first | omega_lite | omega), fl4 17 (by first | omega_lite | omega)]; exact n17
  refine IEnds.mono (h2q3g9Rec_run (σ := σ6) hS s2' s3' s4' s16 s17 (by omega_lite)
    ⟨hsw _ (by omega_lite), hra, hdsc, hsw _ (by first | omega_lite | omega)⟩) le_rfl ?_
  rintro σ7 r7 ⟨l0, hb7, m0, m1, m2, m3, hs7, hmem7⟩
  have c76 : ∀ y, y < fr₀+15+T*S+R+T*F*(L+2) → σ7.mem y = σ6.mem y := fun y hy => hb7 y (Or.inl hy)
  have c65 : ∀ y, y < fr₀+15+T*S+R → σ6.mem y = σ5.mem y := fun y hy => sm6 y (Or.inl hy)
  have c54 : ∀ y, y < fr₀+15+T*S → σ5.mem y = σ4.mem y := fun y hy => sm5 y ⟨Or.inl hy, Or.inl (by omega_lite)⟩
  have hsub := hr3.trans (hr34.trans (hr5.trans (hr6.trans hs7)))
  have hs34 : r3 ⊆ r7 := hr34.trans (hr5.trans (hr6.trans hs7))
  have hs47 : r4 ⊆ r7 := hr5.trans (hr6.trans hs7)
  have hs57 : r5 ⊆ r7 := hr6.trans hs7
  have hs67 : r6 ⊆ r7 := hs7
  have lowc : ∀ y, y < fr₀+15 → σ7.mem y = σ3.mem y := fun y hy => by
    rw [c76 y (by omega_lite), c65 y (by first | omega_lite | omega), c54 y (by first | omega_lite | omega), c43 y hy]
  refine ⟨l0, fun y hy => ?_, hsub, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, m0, m1, m2, m3, hmem7⟩
  · rw [lowc y (by omega_lite), mem3 y hy]
  · intro i hi
    have hl : i < 7 := by simpa using hi
    rw [lowc (fr₀+i) (by omega_lite)]
    exact hsg3 i hi
  · exact h2q3g9_dense_of_mem (fun i hi => hs34 (hmem3 i hi))
  · intro τ hτ i hi
    have := h2q3_idx_lt hτ hi
    rw [c76 _ (by omega_lite), c65 _ (by first | omega_lite | omega), c54 _ (by first | omega_lite | omega)]
    exact hrow4 τ hτ i hi
  · have := h2q3_dense_mono hs47 (by simpa using hd4 : oracleLightDenseSpan r4 ((fr₀+15 : ℕ) : ℤ) ((T*S : ℕ) : ℤ))
    exact this
  · intro z hz
    rw [c76 _ (by omega_lite), c65 _ (by first | omega_lite | omega)]
    exact hv5 z hz
  · exact h2q3_dense_mono hs57 hd5
  · intro τ hτ f hf k hk
    have h1 := h2q3_idx_lt hτ hf
    have h2 := h2q3_idx_lt h1 hk
    rw [c76 _ (by omega_lite)]
    exact hu6 τ hτ f hf k hk
  · exact h2q3_dense_mono hs67 (by simpa using hd6)

end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Select the literal pair `ps[t]` (`t` in register 11, consumed): `12 := num`, `13 := den`. -/
def h2q3gkuSel : List (ℕ × ℕ) → Stmt
  | [] => .skip
  | (a, b) :: rest => .ite (v 11 =' k 0) (.set 12 (k a) ;; .set 13 (k b))
      (.set 11 (v 11 -' k 1) ;; h2q3gkuSel rest)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkuSel_iends (hS : Std lim) :
    ∀ (ps : List (ℕ × ℕ)) (σ : State) (r : Set ℤ) (t : ℕ), σ.loc 11 = t → t < ps.length → (t : ℤ) ≤ lim.word →
      (∀ q ∈ ps, (q.1 : ℤ) ≤ lim.word ∧ (q.2 : ℤ) ≤ lim.word) →
      IEnds lim P d (h2q3gkuSel ps) σ r (8*ps.length) fun σ' r' =>
        σ'.loc 12 = ((ps.getD t (0,0)).1 : ℤ) ∧ σ'.loc 13 = ((ps.getD t (0,0)).2 : ℤ) ∧
        (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  intro ps
  induction ps with
  | nil => intro σ r t _ ht _; simp at ht
  | cons q rest ih =>
    obtain ⟨a, b⟩ := q
    intro σ r t h11 ht htw hw
    have hab := hw (a, b) (by simp)
    have hcc : (v 11 =' k 0).cost = 3 := by simp [Cond.cost, Expr.cost]
    unfold h2q3gkuSel
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by rw [hcc]; simp; omega)
    · intro hh
      have ht0 : t = 0 := by
        have : σ.loc 11 = 0 := by simpa [Cond.Holds, Expr.val] using hh
        omega
      subst ht0
      refine IEnds.seq 2 (IEnds.set (e := k a) (by simpa [Expr.Safe] using hab.1) (reads_reg rfl)
        (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 12 = a ∧ (∀ x, x ≠ 12 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r)
        ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_
        (by rw [hcc]; simp; omega)
      rintro σ1 r1 ⟨b12, b1, bm, hr1⟩
      rw [hr1]
      refine IEnds.set (by simpa [Expr.Safe] using hab.2) (reads_reg rfl) (by simp only [Expr.cost]; omega) ?_
      refine ⟨by simp [Function.update_apply, b12], by simp [Expr.val], ?_, by simp [bm], rfl⟩
      intro x h11' h12 h13
      simp [Function.update_apply, h13, b1 x h12]
    · intro hh
      have ht1 : 0 < t := by
        by_contra h0; apply hh
        have : t = 0 := by omega
        simp [Cond.Holds, Expr.val, h11, this]
      refine IEnds.seq 4 (IEnds.set (e := v 11 -' k 1) ?_ (reads_reg rfl) (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 11 = ((t-1 : ℕ) : ℤ) ∧ (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧
          σ1.mem = σ.mem ∧ r1 = r)
        ⟨by simp [Expr.val, Op.eval, h11]; omega, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by rw [hcc]; simp; omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, h11]
        refine ⟨trivial, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        rw [abs_le]; constructor <;> push_cast <;> omega
      rintro σ1 r1 ⟨b11, b1, bm, hr1⟩
      rw [hr1]
      have hrest := ih σ1 r (t-1) b11 (by simp at ht; omega) (by omega) (fun q hq => hw q (by simp [hq]))
      refine hrest.mono (by rw [hcc]; simp; omega) ?_
      rintro σ' r' ⟨c12, c13, c1, cm, hr'⟩
      refine ⟨?_, ?_, ?_, by rw [cm, bm], by rw [hr']⟩
      · rw [c12]; obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩; simp
      · rw [c13]; obtain ⟨t', rfl⟩ : ∃ t', t = t'+1 := ⟨t-1, by omega⟩; simp
      · intro x h11' h12 h13
        rw [c1 x h11' h12 h13, b1 x h11']

end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The target value of cell `idx` of one `τ`-block. -/
def h2q3gkuV (C : MixCert) (m F L idx : ℕ) : ℤ :=
  (h2q3gUnitCell C m F (idx/(L+2)) (idx%(L+2)) : ℤ)

/-- The first `c` cells of the block at `out` hold `V`, nothing else changed. -/
def h2q3gkuInv (V : ℕ → ℤ) (μ : ℕ → ℤ) (live : Set ℤ) (out c : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ idx < c, σ.mem (out+idx) = V idx) ∧ (∀ y, (y < out ∨ out+c ≤ y) → σ.mem y = μ y) ∧
  live ⊆ r ∧ ∀ idx < c, ((out+idx : ℕ) : ℤ) ∈ r

theorem h2q3gkuInv_store {V : ℕ → ℤ} {μ : ℕ → ℤ} {live : Set ℤ} {out c : ℕ} {σ σ' : State}
    {r r' : Set ℤ} (h : h2q3gkuInv V μ live out c σ r)
    (hm : σ'.mem = Function.update σ.mem (out+c) (V c))
    (hr : r' = insert ((out+c : ℕ) : ℤ) r) : h2q3gkuInv V μ live out (c+1) σ' r' := by
  obtain ⟨a1, a2, a3, a4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro idx hidx
    rw [hm]
    by_cases hc : idx = c
    · subst hc; simp
    · have : out+idx ≠ out+c := by omega
      rw [Function.update_of_ne this]
      exact a1 idx (by omega)
  · intro y hy
    rw [hm]
    have : y ≠ out+c := by omega
    rw [Function.update_of_ne this]
    exact a2 y (by omega)
  · rw [hr]; exact a3.trans (Set.subset_insert _ _)
  · intro idx hidx
    rw [hr]
    by_cases hc : idx = c
    · subst hc; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (a4 idx (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gku_nat_abs {n : ℕ} (hS : Std lim) (h : n ≤ lim.space) : |(n : ℤ)| ≤ lim.word :=
  Limits.abs_le_of_le hS.space_le h



theorem h2q3gku_uw_a (D m : ℕ) : m+2 ≤ 8*((D+2)^2)*(m+2) := by
  have : 1 ≤ 8*((D+2)^2) := by nlinarith [Nat.zero_le D]
  calc m+2 = 1*(m+2) := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ this

theorem h2q3gku_uw_b (D m : ℕ) : 2*(D*(2*(m+1))) ≤ 8*((D+2)^2)*(m+2) := by
  have e1 : D ≤ (D+2)^2 := by nlinarith [Nat.zero_le D]
  have e2 : D*(m+1) ≤ (D+2)^2*(m+2) := Nat.mul_le_mul e1 (by omega)
  have e3 : 2*(D*(2*(m+1))) = 4*(D*(m+1)) := by ring
  have e4 : 8*((D+2)^2)*(m+2) = 8*((D+2)^2*(m+2)) := by ring
  rw [e3, e4]; omega

theorem h2q3gku_uw_c (D : ℕ) : D ≤ 8*((D+2)^2) := by nlinarith [Nat.zero_le D]

/-- One size cell of the unit block `f`. -/
def h2q3gkuCell (dv : ℕ) (ps : List (ℕ × ℕ)) : Stmt :=
  .set 11 (v 10) ;; h2q3gkuSel ps ;;
  .call dv [v 12 *' v 9, v 13, v 7] 14 ;;
  .store (v 4 +' v 8 *' v 15 +' v 10 +' k 1) (v 14)

theorem h2q3gku_pair_le (C : MixCert) (t : ℕ) :
    (h2q3gkuPair C t).1 ≤ (h2q3gkuPair C t).2 ∧ (h2q3gkuPair C t).2 ≤ h2q3gDen C ∧
      1 ≤ (h2q3gkuPair C t).2 :=
  ⟨h2q3gku_num_le C t, h2q3gku_den_le C t, (h2q3gkuQ C t).den_pos⟩

theorem h2q3gkuCell_iends (hS : Std lim) (C : MixCert) {dv : ℕ} (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (σ : State) (r : Set ℤ) (μ : ℕ → ℤ) (live : Set ℤ)
    (m F L out f k' lg : ℕ) (hlg : lg = Nat.log 2 (m+1))
    (h0 : σ.loc 0 = m) (h1 : σ.loc 1 = F) (h4 : σ.loc 4 = out) (h7 : σ.loc 7 = ((lg+1 : ℕ) : ℤ))
    (h8 : σ.loc 8 = f) (h9 : σ.loc 9 = (propShare m F f : ℤ)) (h10 : σ.loc 10 = k')
    (h15 : σ.loc 15 = ((L+2 : ℕ) : ℤ)) (hk : k' ≤ L) (hf : f < F)
    (hLs : L+1 ≤ C.g.sizes.length) (hUW : (h2q3gUW C m : ℤ) ≤ lim.word)
    (hsp : out+F*(L+2) ≤ lim.space)
    (hinv : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k') σ r) :
    IEnds lim P d (h2q3gkuCell dv (h2q3gkuPs C)) σ r
      (8*(h2q3gkuPs C).length+40*(lg+2)+20) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k'+1) σ' r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hps := h2q3gku_ps_length C
  have hDenW : ∀ t, ((h2q3gkuPair C t).1 : ℤ) ≤ lim.word ∧ ((h2q3gkuPair C t).2 : ℤ) ≤ lim.word := by
    intro t
    obtain ⟨a, b, c⟩ := h2q3gku_pair_le C t
    have hD : h2q3gDen C ≤ h2q3gUW C m :=
      (h2q3gku_uw_c (h2q3gDen C)).trans (Nat.le_mul_of_pos_right _ (by omega))
    have : (h2q3gDen C : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hD) hUW
    exact ⟨le_trans (by exact_mod_cast a.trans b) this, le_trans (by exact_mod_cast b) this⟩
  unfold h2q3gkuCell
  have hkL : k' < (h2q3gkuPs C).length := by omega
  -- set 11
  refine IEnds.seq 2 (IEnds.set (e := v 10) (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ1 r1 => σ1.loc 11 = k' ∧ (∀ x, x ≠ 11 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧ r1 = r)
    ⟨by simp [Expr.val, h10], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ1 r1 ⟨b11, b1, bm, hr1⟩
  rw [hr1]
  -- the literal pair
  have hFL : L+2 ≤ F*(L+2) := Nat.le_mul_of_pos_left _ (by omega)
  have hksw : (k' : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : k' ≤ lim.space)) hsw
  have hsel := h2q3gkuSel_iends (P := P) (d := d) hS (h2q3gkuPs C) σ1 r k' b11 hkL hksw (by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact hDenW t)
  refine IEnds.seq (8*(h2q3gkuPs C).length) hsel ?_ (by omega)
  rintro σ2 r2 ⟨c12, c13, c1, cm, hr2⟩
  rw [hr2]
  have hget := h2q3gku_ps_get C (t := k') (by omega)
  rw [hget] at c12 c13
  set pr := h2q3gkuPair C k' with hpr
  obtain ⟨hnd, hdW, hd1⟩ := h2q3gku_pair_le C k'
  set hh := propShare m F f with hhh
  have hhm : hh ≤ m := propShare_le_self F m f
  have hlgp : m+1 < 2^(lg+1) := by rw [hlg]; exact Nat.lt_pow_succ_log_self (by norm_num) _
  have hlgq : 2^lg ≤ m+1 := by rw [hlg]; exact Nat.pow_log_le_self 2 (by omega)
  have hNlt : pr.1*hh < pr.2*2^(lg+1) := by
    calc pr.1*hh ≤ pr.2*hh := Nat.mul_le_mul_right _ hnd
      _ < pr.2*2^(lg+1) := Nat.mul_lt_mul_of_pos_left (by omega) hd1
  have hUWn : h2q3gUW C m = 8*((h2q3gDen C+2)^2)*(m+2) := rfl
  have hwN : ((2*(pr.2*2^(lg+1)) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have h1 : pr.2*2^(lg+1) ≤ pr.2*(2*(m+1)) := Nat.mul_le_mul_left _ (by
        have e : 2^(lg+1) = 2*2^lg := by ring
        omega)
      have h2 : pr.2*(2*(m+1)) ≤ h2q3gDen C*(2*(m+1)) := Nat.mul_le_mul_right _ hdW
      have h3 := h2q3gku_uw_b (h2q3gDen C) m
      have h4 : 2*(pr.2*2^(lg+1)) ≤ 2*(h2q3gDen C*(2*(m+1))) := by omega
      exact h4.trans h3 : 2*(pr.2*2^(lg+1)) ≤ h2q3gUW C m)) hUW
  have hmmw : ((lg+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      have := Nat.log_le_self 2 (m+1)
      have h4 := h2q3gku_uw_a (h2q3gDen C) m
      show lg+1 ≤ 8*((h2q3gDen C+2)^2)*(m+2)
      omega : lg+1 ≤ h2q3gUW C m)) hUW
  have hNw : ((pr.1*hh : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast hNlt.le.trans (by omega : pr.2*2^(lg+1) ≤ 2*(pr.2*2^(lg+1)))) hwN
  have g0 : σ2.loc 0 = m := by rw [c1 0 (by omega) (by omega) (by omega), b1 0 (by omega), h0]
  have g9 : σ2.loc 9 = (hh : ℤ) := by rw [c1 9 (by omega) (by omega) (by omega), b1 9 (by omega), h9]
  have g7 : σ2.loc 7 = ((lg+1 : ℕ) : ℤ) := by
    rw [c1 7 (by omega) (by omega) (by omega), b1 7 (by omega), h7]
  have hcall := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := pr.1*hh) (D := pr.2)
    (m := lg+1) (μ := σ2.mem) (r := r) hS hd1 hdv hNlt hwN hmmw
  have hDiv : IEnds lim P d (.call dv [v 12 *' v 9, v 13, v 7] 14) σ2 r (5+2+40*(lg+2))
      fun σ3 r3 => σ3.loc 14 = ((pr.1*hh/pr.2 : ℕ) : ℤ) ∧ (∀ x, x ≠ 14 → σ3.loc x = σ2.loc x) ∧
        σ3.mem = σ2.mem ∧ r3 = r := by
    refine IEnds.call (σ := σ2) (T' := 40*(lg+1+1)) (vals := [((pr.1*hh : ℕ) : ℤ), (pr.2 : ℤ), ((lg+1 : ℕ) : ℤ)])
      hcall ?_ ?_ ?_ hd (by simp [Expr.cost]) ?_
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl
      · simp only [Expr.Safe, Expr.val, Op.eval, c12, g9]
        refine ⟨trivial, trivial, ?_⟩
        rw [← Nat.cast_mul, abs_of_nonneg (by positivity)]
        exact hNw
      · simp [Expr.Safe]
      · simp [Expr.Safe]
    · simp [Expr.val, Op.eval, c12, c13, g9, g7]
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · intro ret μ' r' ⟨s1, s2, s3⟩
      refine ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
  refine IEnds.seq (5+2+40*(lg+2)) hDiv ?_ (by omega)
  rintro σ3 r3 ⟨d14, d1, dm, hr3⟩
  rw [hr3]
  -- the store
  have e4 : σ3.loc 4 = out := by rw [d1 4 (by omega), c1 4 (by omega) (by omega) (by omega), b1 4 (by omega), h4]
  have e8 : σ3.loc 8 = f := by rw [d1 8 (by omega), c1 8 (by omega) (by omega) (by omega), b1 8 (by omega), h8]
  have e10 : σ3.loc 10 = k' := by rw [d1 10 (by omega), c1 10 (by omega) (by omega) (by omega), b1 10 (by omega), h10]
  have e15 : σ3.loc 15 = ((L+2 : ℕ) : ℤ) := by
    rw [d1 15 (by omega), c1 15 (by omega) (by omega) (by omega), b1 15 (by omega), h15]
  have hcidx : f*(L+2)+1+k' < F*(L+2) := by
    have : (f+1)*(L+2) ≤ F*(L+2) := Nat.mul_le_mul_right _ hf
    rw [Nat.succ_mul] at this; omega
  have hav : (v 4 +' v 8 *' v 15 +' v 10 +' k 1).val σ3 = ((out+(f*(L+2)+1+k') : ℕ) : ℤ) := by
    simp only [Expr.val, Op.eval, e4, e8, e10, e15]; push_cast; ring
  have hasafe : (v 4 +' v 8 *' v 15 +' v 10 +' k 1).Safe lim σ3 := by
    simp only [Expr.Safe, Expr.val, Op.eval, e4, e8, e10, e15]
    have b1' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) = ((out+f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b2' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ) + k'| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' = ((out+f*(L+2)+k' : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b3' : |(out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' + 1| ≤ lim.word := by
      rw [show (out : ℤ) + f*((L+2 : ℕ) : ℤ) + k' + 1 = ((out+f*(L+2)+k'+1 : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    have b4' : |f*((L+2 : ℕ) : ℤ)| ≤ lim.word := by
      rw [show (f : ℤ)*((L+2 : ℕ) : ℤ) = ((f*(L+2) : ℕ) : ℤ) by push_cast; ring]
      exact h2q3gku_nat_abs hS (by omega)
    refine ⟨⟨⟨trivial, ⟨trivial, trivial, b4'⟩, b1'⟩, trivial, b2'⟩, ?_, b3'⟩
    simpa using (by omega : (1:ℤ) ≤ lim.word)
  have hinv3 : h2q3gkuInv (h2q3gkuV C m F L) μ live out (f*(L+2)+1+k') σ3 r := by
    obtain ⟨i1, i2, i3, i4⟩ := hinv
    refine ⟨fun idx hidx => by rw [dm, cm, bm]; exact i1 idx hidx,
      fun y hy => by rw [dm, cm, bm]; exact i2 y hy, i3, i4⟩
  have hVc : h2q3gkuV C m F L (f*(L+2)+1+k') = ((pr.1*hh/pr.2 : ℕ) : ℤ) := by
    unfold h2q3gkuV
    have e1 : (f*(L+2)+1+k')/(L+2) = f := by
      rw [show f*(L+2)+1+k' = (k'+1)+f*(L+2) by ring, Nat.add_mul_div_right _ _ (by omega),
        Nat.div_eq_of_lt (by omega), zero_add]
    have e2 : (f*(L+2)+1+k')%(L+2) = k'+1 := by
      rw [show f*(L+2)+1+k' = (k'+1)+f*(L+2) by ring, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2]
    unfold h2q3gUnitCell
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [h2q3gku_size]
  refine IEnds.store hasafe (by simp [Expr.Safe]) (by
      rw [hav]; exact ⟨by positivity, by exact_mod_cast (by omega : out+(f*(L+2)+1+k') < lim.space)⟩)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  rw [hav]
  simp only [Int.toNat_natCast]
  have hev : (v 14).val σ3 = h2q3gkuV C m F L (f*(L+2)+1+k') := by
    rw [hVc]; exact d14
  refine ⟨fun x h11 h12 h13 h14 => by
      show σ3.loc x = σ.loc x
      rw [d1 x h14, c1 x h11 h12 h13, b1 x h11], ?_⟩
  exact h2q3gkuInv_store hinv3 (by simp only; rw [hev]) rfl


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
# H2 / Q3, geometry existence: unit words of a partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The sites of unit `f` in increasing order. -/
def h2q3gmUsl {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) : List (Fin S) :=
  (List.finRange S).filter fun i => decide (g i = f)

theorem h2q3gm_usl_nodup {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) : (h2q3gmUsl g f).Nodup :=
  (List.nodup_finRange S).filter _

theorem h2q3gm_mem_usl {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) (i : Fin S) :
    i ∈ h2q3gmUsl g f ↔ g i = f := by
  simp [h2q3gmUsl]

/-- Restriction of a word on the sites to unit `f`. -/
def h2q3gmQw {S F : ℕ} (g : Fin S → Fin F) (w : Fin S → Option (Bool × Bool)) (f : Fin F) :
    Word (h2q3gmUsl g f).length := fun j => w ((h2q3gmUsl g f).get j)

theorem h2q3gm_usl_len {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) :
    (h2q3gmUsl g f).length = (Finset.univ.filter fun i => g i = f).card := by
  rw [← List.toFinset_card_of_nodup (h2q3gm_usl_nodup g f)]
  congr 1; ext i; simp [h2q3gm_mem_usl]

theorem h2q3gm_card_unit {S F : ℕ} (g : Fin S → Fin F) (f : Fin F) (P : Fin S → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun j : Fin (h2q3gmUsl g f).length => P ((h2q3gmUsl g f).get j)).card =
      (Finset.univ.filter fun i => g i = f ∧ P i).card := by
  apply Finset.card_nbij (fun j => (h2q3gmUsl g f).get j)
  · intro j hj
    have hj' : P ((h2q3gmUsl g f).get j) := (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h2q3gm_mem_usl g f _).mp (List.get_mem _ _), hj'⟩
  · intro a _ b _ h
    exact (List.nodup_iff_injective_get.mp (h2q3gm_usl_nodup g f)) h
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((h2q3gm_mem_usl g f i).mpr hi.1)
    refine ⟨j, ?_, hj⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    rw [hj]; exact hi.2

theorem h2q3gm_priv_card {S F : ℕ} (g : Fin S → Fin F) (w : Fin S → Option (Bool × Bool))
    (f : Fin F) :
    (privSet (h2q3gmQw g w f)).card = (Finset.univ.filter fun i => g i = f ∧ w i = none).card :=
  h2q3gm_card_unit g f (fun i => w i = none)

theorem h2q3gm_descends {S F : ℕ} (g : Fin S → Fin F) (w b : Fin S → Option (Bool × Bool)) :
    (∀ f, MixDescends (h2q3gmQw g w f) (h2q3gmQw g b f)) ↔ ∀ i l, w i = some l → b i = some l := by
  constructor
  · intro h i l hl
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp ((h2q3gm_mem_usl g (g i) i).mpr rfl)
    have e : (h2q3gmUsl g (g i)).get j = i := hj
    have := h (g i) j l (by show w ((h2q3gmUsl g (g i)).get j) = some l; rw [e]; exact hl)
    have h2 : b ((h2q3gmUsl g (g i)).get j) = some l := this
    rw [e] at h2; exact h2
  · intro h f j l hl
    exact h _ l hl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the unit specs, `Fits`, and the profile sum
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The unit `f` of the partition `g`: `n` sites, `h = propShare m F f`, sizes `⌊(Σ take t)·h⌋`. -/
def h2q3gmU (C : MixCert) {S F : ℕ} (g : Fin S → Fin F) (m L : ℕ) (f : Fin F)
    (hh : propShare m F f.val ≤ (h2q3gmUsl g f).length) : UnitSpec where
  n := (h2q3gmUsl g f).length
  h := propShare m F f.val
  L := L
  sizes := h2q3gSizeAt C (propShare m F f.val)
  hzero := h2q3gm_sizeAt_zero C _
  hmono := h2q3gm_sizeAt_mono C _
  hsize := h2q3gm_sizeAt_le C _ _
  hh := hh

theorem h2q3gm_fits {S F : ℕ} (C : MixCert) (g : Fin S → Fin F) (m L : ℕ) (f : Fin F)
    (hh : propShare m F f.val ≤ (h2q3gmUsl g f).length)
    (w b : Fin S → Option (Bool × Bool))
    (hc : (Finset.univ.filter fun i => g i = f ∧ w i = none).card = propShare m F f.val)
    (hd : MixDescends (h2q3gmQw g w f) (h2q3gmQw g b f)) :
    (h2q3gmU C g m L f hh).Fits (h2q3gmQw g w f) (h2q3gmQw g b f) := by
  refine ⟨(h2q3gm_priv_card g w f).trans hc, ?_, hd⟩
  have hc' : (privSet (h2q3gmQw g w f)).card = (h2q3gmU C g m L f hh).h :=
    (h2q3gm_priv_card g w f).trans hc
  unfold UnitSpec.fullPath
  obtain ⟨p, hp, -⟩ := findMaskHistory_spec (List.finRange (h2q3gmU C g m L f hh).n)
    (List.nodup_finRange _) (h2q3gmU C g m L f hh).h
    (by rw [List.toFinset_card_of_nodup (List.nodup_finRange _)]; simp [h2q3gmU]; exact hh)
    (h2q3gmU C g m L f hh).sizes (h2q3gmU C g m L f hh).hzero (h2q3gmU C g m L f hh).hmono
    (h2q3gmU C g m L f hh).L (h2q3gmU C g m L f hh).hsize (privSet (h2q3gmQw g w f))
    (by intro i _; simp) hc'
  exact Option.isSome_iff_exists.mpr ⟨p, hp⟩

/-- Profile sum of a fitting unit: the private sites resolved by `b`. -/
theorem h2q3gm_profile_sum (U : UnitSpec) (q b : Word U.n) (h : U.Fits q b) :
    (∑ d, U.profileOf q b d) = (Finset.univ.filter fun j => q j = none ∧ b j ≠ none).card := by
  obtain ⟨hpriv, hsome, -⟩ := h
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have h0 : histLevel U.L fp 0 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [U.histLevel_card U.L le_rfl fp hmem 0 (Nat.zero_le _)]
    exact U.hzero
  have := U.card_eq_sum_shell hfp (fun j => q j = none ∧ b j ≠ none) 0 (Nat.zero_le _) (by
    intro i hi
    refine ⟨by simp [privSet, hi.1], ?_⟩
    rw [h0]; simp)
  rw [this]
  apply Finset.sum_congr rfl
  intro d _
  unfold UnitSpec.profileOf resolvedIn
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs' : i ∈ U.shell q d → q i = none := by
    intro hs
    have := U.shell_sub_priv hfp d hs
    simpa [privSet] using this
  constructor
  · intro h; exact ⟨h.1, hs' h.1, h.2⟩
  · intro h; exact ⟨h.1, h.2.2⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: `pick` finds a balanced partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_finRange_val (S : ℕ) : (List.finRange S).map Fin.val = List.range S := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

theorem h2q3gm_range_len (S : ℕ) (P : ℕ → Bool) :
    ((List.range S).filter P).length = (Finset.univ.filter fun i : Fin S => P i.val = true).card := by
  rw [card_filter_univ_eq_countP, List.countP_eq_length_filter, ← h2q3gm_finRange_val,
    List.filter_map, List.length_map]
  simp only [Function.comp_def]
  congr 1
  apply List.filter_congr
  intro x _; simp

/-- The word as letter codes on the flat coordinates. -/
def h2q3gmCode {S : ℕ} (w : Fin S → Option (Bool × Bool)) : ℕ → ℕ :=
  fun j => if h : j < S then h2QLetter (w ⟨j,h⟩) else 0

theorem h2q3gm_letter_zero (o : Option (Bool × Bool)) : h2QLetter o = 0 ↔ o = none := by
  cases o with
  | none => simp [h2QLetter]
  | some p => simp [h2QLetter]

theorem h2q3gm_row_eq (F S τ i : ℕ) (g : Fin S → Fin F) (hg : (h2q3gFam F S)[τ]? = some g)
    (hi : i < S) : h2q3gRow F S τ i = (g ⟨i,hi⟩ : ℕ) := by
  simp [h2q3gRow, hg, hi]

theorem h2q3gm_bal_iff (F S τ : ℕ) (g : Fin S → Fin F) (hg : (h2q3gFam F S)[τ]? = some g)
    (w : Fin S → Option (Bool × Bool)) :
    h2q3gBal S F (fun i => h2q3gRow F S τ i) (h2q3gmCode w) = true ↔
      ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val := by
  have hpriv : ((List.range S).filter fun i => h2q3gmCode w i == 0).length =
      (Finset.univ.filter fun i => w i = none).card := by
    rw [h2q3gm_range_len]
    congr 1; ext i
    simp [h2q3gmCode, i.isLt, h2q3gm_letter_zero]
  have hcnt : ∀ f : ℕ, ((List.range S).filter fun i => h2q3gmCode w i == 0 &&
      h2q3gRow F S τ i == f).length =
      (Finset.univ.filter fun i => (g i : ℕ) = f ∧ w i = none).card := by
    intro f
    rw [h2q3gm_range_len]
    congr 1; ext i
    simp [h2q3gmCode, i.isLt, h2q3gm_letter_zero, h2q3gm_row_eq F S τ i g hg i.isLt, and_comm]
  unfold h2q3gBal
  simp only [hpriv, List.all_eq_true, List.mem_range, beq_iff_eq, hcnt]
  constructor
  · intro h f
    have := h f.val f.isLt
    simpa [Fin.ext_iff] using this
  · intro h f hf
    have := h ⟨f, hf⟩
    simpa [Fin.ext_iff] using this

/-- `pick` returns a partition of the family in which the word is exactly balanced. -/
theorem h2q3gm_pick_spec (F S : ℕ) (hF : 0 < F) (w : Fin S → Option (Bool × Bool)) :
    ∃ g : Fin S → Fin F, (h2q3gFam F S)[h2q3gPick S F (h2q3gFam F S).length
        (fun τ i => h2q3gRow F S τ i) (h2q3gmCode w)]? = some g ∧
      h2q3gPick S F (h2q3gFam F S).length (fun τ i => h2q3gRow F S τ i) (h2q3gmCode w) <
        (h2q3gFam F S).length ∧
      ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val := by
  obtain ⟨-, -, hbal⟩ := balFam_finRange_spec S F hF
  obtain ⟨g0, hg0, hb0⟩ := hbal (Finset.univ.filter fun i => w i = none)
  have hg0' : g0 ∈ h2q3gFam F S := hg0
  obtain ⟨τ0, hτ0⟩ := List.mem_iff_getElem?.mp hg0'
  have hτ0l : τ0 < (h2q3gFam F S).length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hτ0; simp at hτ0
  have hbal0 : h2q3gBal S F (fun i => h2q3gRow F S τ0 i) (h2q3gmCode w) = true := by
    rw [h2q3gm_bal_iff F S τ0 g0 hτ0 w]
    intro f
    have e : (Finset.univ.filter fun i => g0 i = f ∧ w i = none) =
        (Finset.univ.filter fun i => w i = none).filter (fun i => g0 i = f) := by
      ext i; simp [and_comm]
    rw [e]; exact hb0 f
  unfold h2q3gPick
  have hsome : ((List.range (h2q3gFam F S).length).find? fun τ =>
      h2q3gBal S F (fun i => h2q3gRow F S τ i) (h2q3gmCode w)).isSome = true := by
    rw [List.find?_isSome]
    exact ⟨τ0, List.mem_range.mpr hτ0l, hbal0⟩
  obtain ⟨τ1, hτ1⟩ := Option.isSome_iff_exists.mp hsome
  have h1 := List.mem_of_find?_eq_some hτ1
  have h2 := List.find?_some hτ1
  rw [hτ1]
  simp only [Option.getD_some]
  have hlt := List.mem_range.mp h1
  obtain ⟨g, hg⟩ : ∃ g, (h2q3gFam F S)[τ1]? = some g :=
    ⟨_, List.getElem?_eq_getElem hlt⟩
  exact ⟨g, hg, hlt, (h2q3gm_bal_iff F S τ1 g hg w).mp h2⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: counting lemmas for the anchors
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_card_equiv {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (P : A → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun b : B => P (e.symm b)).card = (Finset.univ.filter P).card := by
  apply Finset.card_bij (fun b _ => e.symm b)
  · intro b hb; simpa using hb
  · intro a _ b _ h; exact e.symm.injective h
  · intro a ha; exact ⟨e a, by simpa using ha, by simp⟩

theorem h2q3gm_fiber_sum {S F : ℕ} (g : Fin S → Fin F) (P : Fin S → Prop) [DecidablePred P] :
    (∑ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ P i).card) =
      (Finset.univ.filter P).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro f _
  congr 1; ext i; simp [and_comm]

theorem h2q3gm_ordinary_diff {I : Type} [Fintype I] [DecidableEq I] (q b : I → Option (Bool × Bool))
    (hd : AlignedDescends q b) :
    (ordinaryLeafSites b).card - (ordinaryLeafSites q).card =
      (Finset.univ.filter fun i => q i = none ∧ b i ≠ none).card := by
  have hsub : ordinaryLeafSites q ⊆ ordinaryLeafSites b := by
    intro i hi
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp hi
    rw [hd i l hl]; rfl
  have e : ordinaryLeafSites b = ordinaryLeafSites q ∪
      (Finset.univ.filter fun i => q i = none ∧ b i ≠ none) := by
    ext i
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro h
      by_cases hq : (q i).isSome = true
      · exact Or.inl hq
      · right
        refine ⟨by simpa using hq, by intro h'; simp [h'] at h⟩
    · rintro (h | ⟨-, h⟩)
      · obtain ⟨l, hl⟩ := Option.isSome_iff_exists.mp h
        rw [hd i l hl]; rfl
      · simpa [Option.isSome_iff_ne_none] using h
  have hdis : Disjoint (ordinaryLeafSites q) (Finset.univ.filter fun i => q i = none ∧ b i ≠ none) := by
    rw [Finset.disjoint_left]
    intro i hi hi2
    simp only [ordinaryLeafSites, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi2
    simp [hi2.1] at hi
  rw [e, Finset.card_union_of_disjoint hdis]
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
# H2 / Q3, geometry existence: the partitions of the family and the global incidence
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The `τ`-th partition of the family (total, with a default off range). -/
def h2q3gmPart {F : ℕ} (S : ℕ) (hF : 0 < F) (τ : ℕ) : Fin S → Fin F :=
  ((h2q3gFam F S)[τ]?).getD (fun _ => ⟨0, hF⟩)

theorem h2q3gm_part_get {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) :
    (h2q3gFam F S)[τ]? = some (h2q3gmPart S hF τ) := by
  simp [h2q3gmPart, List.getElem?_eq_getElem h]

theorem h2q3gm_part_mem {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) :
    h2q3gmPart S hF τ ∈ h2q3gFam F S := by
  rw [List.mem_iff_getElem?]; exact ⟨τ, h2q3gm_part_get hF h⟩

theorem h2q3gm_usl_len_eq {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) (f : Fin F) :
    (h2q3gmUsl (h2q3gmPart S hF τ) f).length = propShare S F f.val := by
  rw [h2q3gm_usl_len]
  exact (balFam_finRange_spec S F hF).2.1 _ (h2q3gm_part_mem hF h) f

theorem h2q3gm_hh {F S τ : ℕ} (hF : 0 < F) (h : τ < (h2q3gFam F S).length) {m : ℕ} (hm : m ≤ S)
    (f : Fin F) : propShare m F f.val ≤ (h2q3gmUsl (h2q3gmPart S hF τ) f).length := by
  rw [h2q3gm_usl_len_eq hF h]; exact h2q3gm_propShare_mono F m S f.val hm

/-- The anchor equivalence on the flat sites, for a balanced partition. -/
theorem h2q3gm_global (C : MixCert) {S F : ℕ} (g : Fin S → Fin F) (m L : ℕ)
    (hh : ∀ f : Fin F, propShare m F f.val ≤ (h2q3gmUsl g f).length)
    (w b : Fin S → Option (Bool × Bool)) (hcnt : (Finset.univ.filter fun i => w i = none).card = m)
    (hbal : ∀ f : Fin F, (Finset.univ.filter fun i => g i = f ∧ w i = none).card =
        propShare (Finset.univ.filter fun i => w i = none).card F f.val) (a : ℕ) :
    ((∀ f, (h2q3gmU C g m L f (hh f)).Fits (h2q3gmQw g w f) (h2q3gmQw g b f)) ∧
      (∑ f : Fin F, ∑ d, (h2q3gmU C g m L f (hh f)).profileOf (h2q3gmQw g w f) (h2q3gmQw g b f) d)
        = a) ↔
    ((∀ i l, w i = some l → b i = some l) ∧
      (Finset.univ.filter fun i => w i = none ∧ b i ≠ none).card = a) := by
  classical
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨(h2q3gm_descends g w b).mp fun f => (hf f).2.2, ?_⟩
    rw [← hs]
    rw [← h2q3gm_fiber_sum g (fun i => w i = none ∧ b i ≠ none)]
    apply Finset.sum_congr rfl
    intro f _
    rw [h2q3gm_profile_sum _ _ _ (hf f)]
    first | exact h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none) | exact (h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none)).symm
  · rintro ⟨hd, hs⟩
    have hdf := (h2q3gm_descends g w b).mpr hd
    have hfits : ∀ f, (h2q3gmU C g m L f (hh f)).Fits (h2q3gmQw g w f) (h2q3gmQw g b f) :=
      fun f => h2q3gm_fits C g m L f (hh f) w b (by rw [hbal f, hcnt]) (hdf f)
    refine ⟨hfits, ?_⟩
    rw [← hs, ← h2q3gm_fiber_sum g (fun i => w i = none ∧ b i ≠ none)]
    apply Finset.sum_congr rfl
    intro f _
    rw [h2q3gm_profile_sum _ _ _ (hfits f)]
    first | exact h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none) | exact (h2q3gm_card_unit g f (fun i => w i = none ∧ b i ≠ none)).symm

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: the geometry object
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
  (e : D.I ≃ Fin (h2QSites x hp)) (F L nmax : ℕ) (hF : 0 < F)
  (hm : 2*mid x hp ≤ h2QSites x hp) (hnm : ∀ f < F, propShare (h2QSites x hp) F f ≤ nmax)

/-- The unit spec `f` of the partition `τ` of the family. -/
def h2q3gmUnitOf (τ : Fin (h2q3gFam F (h2QSites x hp)).length) (f : Fin F) : UnitSpec :=
  h2q3gmU C (h2q3gmPart (h2QSites x hp) hF τ.val) (2*mid x hp) L f
    (h2q3gm_hh hF τ.isLt hm f)

/-- The unit family of partition `τ`. -/
def h2q3gmFam (τ : Fin (h2q3gFam F (h2QSites x hp)).length) : Mix.UnitFam F where
  L := L
  U := h2q3gmUnitOf C F L hF hm τ
  hL := fun f => rfl
  nmax := nmax
  hn := fun f => by
    show (h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).length ≤ nmax
    rw [h2q3gm_usl_len_eq hF τ.isLt]; exact hnm f f.isLt

theorem h2q3gm_card_query (z : Fin (x.len*runs x hp)) :
    (Finset.univ.filter fun i : Fin (h2QSites x hp) => D.query z (e.symm i) = none).card =
      2*mid x hp := by
  letI := D.fin
  rw [h2q3gm_card_equiv e (fun a => D.query z a = none)]
  have := (h2Q3K_queryCounts D z).1
  rw [Fintype.card_coe] at this
  convert this using 2
  ext a; simp [alignedBasePrivateSites]

/-- **The geometry** of the explicit family. -/
def h2q3gmGeom (hc : D.AnchorsCapped) : H2MGeom D hc F (h2q3gFam F (h2QSites x hp)).length where
  fam := h2q3gmFam C F L nmax hF hm hnm
  qword τ w := fun f => h2q3gmQw (h2q3gmPart (h2QSites x hp) hF τ.val) (fun i => w (e.symm i)) f
  bw τ β := fun f => h2q3gmQw (h2q3gmPart (h2QSites x hp) hF τ.val) (fun i => β.val (e.symm i)) f
  pick w := ⟨h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
      (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gmCode (fun i => w (e.symm i))),
    (h2q3gm_pick_spec F (h2QSites x hp) hF (fun i => w (e.symm i))).choose_spec.2.1⟩
  anch := by
    intro z β
    letI := D.fin
    letI := D.ord
    obtain ⟨g0, hg0, hlt0, hbal⟩ := h2q3gm_pick_spec F (h2QSites x hp) hF
      (fun i => D.query z (e.symm i))
    set τ := h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
      (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gmCode (fun i => D.query z (e.symm i))) with hτ
    have hgτ : h2q3gmPart (h2QSites x hp) hF τ = g0 := by
      simp [h2q3gmPart, hg0]
    have hcnt := h2q3gm_card_query D e z
    have hbal' : ∀ f : Fin F, (Finset.univ.filter fun i => h2q3gmPart (h2QSites x hp) hF τ i = f ∧
        D.query z (e.symm i) = none).card = propShare (Finset.univ.filter fun i =>
          D.query z (e.symm i) = none).card F f.val := by
      rw [hgτ]; exact hbal
    have hmem := alignedAnchorCappedBase_mem_range D.sites D.cap (D.query z) D.anchor (hc z) β
    have hglob := h2q3gm_global C (h2q3gmPart (h2QSites x hp) hF τ) (2*mid x hp) L
      (fun f => h2q3gm_hh hF hlt0 hm f) (fun i => D.query z (e.symm i)) (fun i => β.val (e.symm i))
      hcnt hbal' D.anchor
    refine Iff.trans hmem (Iff.trans ?_ hglob.symm)
    have hdesc : AlignedDescends (D.query z) β.val ↔
        ∀ i l, D.query z (e.symm i) = some l → β.val (e.symm i) = some l := by
      constructor
      · intro h i l hl; exact h _ l hl
      · intro h a l hl
        have := h (e a) l (by simpa using hl)
        simpa using this
    rw [hdesc]
    constructor
    · rintro ⟨hd, hs⟩
      refine ⟨hd, ?_⟩
      rw [← hs, h2q3gm_ordinary_diff _ _ (hdesc.mpr hd)]
      exact h2q3gm_card_equiv e (fun a => D.query z a = none ∧ β.val a ≠ none)
    · rintro ⟨hd, hs⟩
      refine ⟨hd, ?_⟩
      rw [h2q3gm_ordinary_diff _ _ (hdesc.mpr hd)]
      rw [← h2q3gm_card_equiv e (fun a => D.query z a = none ∧ β.val a ≠ none)]
      exact hs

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
# H2 / Q3, geometry existence: the geometry is pinned to the tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_unitSites {S F : ℕ} (g : Fin S → Fin F) (rowf : ℕ → ℤ)
    (hr : ∀ i : Fin S, rowf i.val = ((g i : ℕ) : ℤ)) (f : Fin F) :
    h2MUnitSites S rowf f.val = (h2q3gmUsl g f).map Fin.val := by
  unfold h2MUnitSites h2q3gmUsl
  rw [← h2q3gm_finRange_val, List.filter_map]
  congr 1
  apply List.filter_congr
  intro i _
  simp [hr i, Fin.ext_iff]

theorem h2q3gm_geomAt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp)) (F L nmax : ℕ)
    (hF : 0 < F) (hm : 2*mid x hp ≤ h2QSites x hp)
    (hnm : ∀ f < F, propShare (h2QSites x hp) F f ≤ nmax) (mem : ℕ → ℤ) (live : Set ℤ)
    (geo r : ℕ)
    (htab : ∃ partTab pickTab unitTab : ℕ,
      Seg mem geo [(F : ℤ),((h2q3gFam F (h2QSites x hp)).length : ℤ),(L : ℤ),(nmax : ℤ),
        (partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)] ∧
      oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ r ∧
      (∀ τ < (h2q3gFam F (h2QSites x hp)).length, ∀ i < h2QSites x hp,
        mem (partTab+τ*h2QSites x hp+i) = (h2q3gRow F (h2QSites x hp) τ i : ℤ)) ∧
      (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) =
        (h2q3gPick (h2QSites x hp) F (h2q3gFam F (h2QSites x hp)).length
          (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gWord D e z) : ℤ)) ∧
      (∀ τ < (h2q3gFam F (h2QSites x hp)).length, ∀ f < F, ∀ k < L+2,
        mem (unitTab+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C (2*mid x hp) F f k : ℤ)) ∧
      partTab+(h2q3gFam F (h2QSites x hp)).length*h2QSites x hp ≤ r ∧
      oracleLightDenseSpan live partTab ((h2q3gFam F (h2QSites x hp)).length*h2QSites x hp) ∧
      pickTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
      unitTab+(h2q3gFam F (h2QSites x hp)).length*F*(L+2) ≤ r ∧
      oracleLightDenseSpan live unitTab ((h2q3gFam F (h2QSites x hp)).length*F*(L+2))) :
    H2MGeomAt (h2q3gmGeom C D e F L nmax hF hm hnm hc) e mem live geo r := by
  obtain ⟨partTab, pickTab, unitTab, hseg, hspan, hgeo, hA, hB, hCu, h1, h2, h3, h4, h5, h6⟩ := htab
  refine ⟨L, nmax, partTab, pickTab, unitTab, hseg, hspan, hgeo, fun τ => ⟨rfl, rfl⟩, ?_, ?_, ?_, ?_,
    h1, h2, h3, h4, h5, h6⟩
  · intro τ i
    refine ⟨h2q3gmPart (h2QSites x hp) hF τ.val i, ?_⟩
    rw [hA τ.val τ.isLt i i.isLt,
      h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF τ.isLt) i.isLt]
  · intro τ f
    have hu := h2q3gm_unitSites (h2q3gmPart (h2QSites x hp) hF τ.val)
      (fun i => mem (partTab+τ.val*h2QSites x hp+i)) (fun i => by
        rw [hA τ.val τ.isLt i i.isLt,
          h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF τ.isLt) i.isLt]) f
    refine ⟨?_, ?_⟩
    · rw [hu, List.length_map]; rfl
    · intro j
      refine ⟨(h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).get j, ?_, ?_, ?_⟩
      · have hj : j.val < (h2q3gmUsl (h2q3gmPart (h2QSites x hp) hF τ.val) f).length := j.isLt
        rw [hu, List.getElem?_map, List.getElem?_eq_getElem hj]; rfl
      · intro w; rfl
      · intro β; rfl
  · intro τ f k hk
    have hk' : k < L+2 := by simp at hk; omega
    have := hCu τ.val τ.isLt f.val f.isLt k hk'
    rw [show ((τ.val*F+f.val)*(L+2)) = (τ.val*F+f.val)*(L+2) from rfl]
    rw [this]
    rcases k with _ | t
    · simp [h2q3gUnitCell]; rfl
    · simp [h2q3gUnitCell]; rfl
  · intro z
    rw [hB z]
    congr 2

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry existence: `h2Q3G_geom_ex_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2Q3G_geom_ex_done : stub_pi% @h2Q3G_geom_ex.stmt := by
  intro C Q ps lim x _ hp hn source plan b hb mem live o hc geo r hAt hT hS
  have hm : 2*mid x hp ≤ h2QSites x hp := by simp only [h2QSites]; omega
  have hfacts := h2q3gm_plan_facts C Q.F x.n (h2QSites x hp) hS
  unfold H2Q3GTabsAt at hT
  dsimp only at hT hfacts ⊢
  generalize h2q3gPlan C Q.F x.n (h2QSites x hp) = pl at hT hfacts ⊢
  obtain ⟨F, T, L, nm⟩ := pl
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hfacts
  dsimp only at h1 h2 h3 h4 h5 h6 hT ⊢
  subst h3
  refine ⟨F, _, h2q3gmGeom C o.D o.e F L nm h1 hm h5 hc, h1, rfl,
    h2q3gm_geomAt C o.D hc o.e F L nm h1 hm h5 mem live geo r hT, h2, fun τ => ⟨h4, h6⟩⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: `Σ propShare = m`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_sum_range : ∀ (F m : ℕ), 1 ≤ F →
    ∑ f ∈ Finset.range F, propShare m F f = m := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro m hF
  rcases Nat.lt_or_ge F 2 with h1 | h2
  · obtain rfl : F = 1 := by omega
    simp [h2q3gm_ps_le1]
  · have e : F = F/2 + (F-F/2) := by omega
    have hs : ∑ f ∈ Finset.range F, propShare m F f =
        ∑ f ∈ Finset.range (F/2), propShare m F f +
          ∑ f ∈ Finset.range (F-F/2), propShare m F (F/2+f) := by
      conv_lhs => rw [e]
      rw [Finset.sum_range_add]
      conv_lhs => rw [← e]
    rw [hs]
    have a1 : ∑ f ∈ Finset.range (F/2), propShare m F f =
        ∑ f ∈ Finset.range (F/2), propShare (m*(F/2)/F) (F/2) f := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [propShare_ge_two h2, if_pos (Finset.mem_range.mp hf)]
    have a2 : ∑ f ∈ Finset.range (F-F/2), propShare m F (F/2+f) =
        ∑ f ∈ Finset.range (F-F/2), propShare (m-m*(F/2)/F) (F-F/2) f := by
      apply Finset.sum_congr rfl
      intro f hf
      rw [propShare_ge_two h2, if_neg (by omega)]
      congr 1; omega
    rw [a1, a2, ih (F/2) (by omega) _ (by omega), ih (F-F/2) (by omega) _ (by omega)]
    have : m*(F/2)/F ≤ m := by
      apply Nat.div_le_of_le_mul
      calc m*(F/2) ≤ m*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
        _ = F*m := Nat.mul_comm _ _
    omega

theorem h2q3gm_sum_fin (F m : ℕ) (hF : 1 ≤ F) : ∑ f : Fin F, propShare m F f.val = m := by
  rw [Fin.sum_univ_eq_sum_range (fun f => propShare m F f) F]
  exact h2q3gm_sum_range F m hF

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: the unit data of an arbitrary pinned geometry
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The tables' conclusion, in the shape of `h2q3gm_geomAt`. -/
def H2q3gmTab (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (e : D.I ≃ Fin (h2QSites x hp)) (F T L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ) :
    Prop :=
  ∃ partTab pickTab unitTab : ℕ,
      Seg mem geo [(F : ℤ),(T : ℤ),(L : ℤ),(nmax : ℤ),
        (partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)] ∧
      oracleLightDenseSpan live geo 7 ∧ geo+7 ≤ r ∧
      (∀ τ < T, ∀ i < h2QSites x hp,
        mem (partTab+τ*h2QSites x hp+i) = (h2q3gRow F (h2QSites x hp) τ i : ℤ)) ∧
      (∀ z : Fin (h2QReqs x hp), mem (pickTab+z.val) =
        (h2q3gPick (h2QSites x hp) F T
          (fun τ i => h2q3gRow F (h2QSites x hp) τ i) (h2q3gWord D e z) : ℤ)) ∧
      (∀ τ < T, ∀ f < F, ∀ k < L+2,
        mem (unitTab+(τ*F+f)*(L+2)+k) = (h2q3gUnitCell C (2*mid x hp) F f k : ℤ)) ∧
      partTab+T*h2QSites x hp ≤ r ∧
      oracleLightDenseSpan live partTab (T*h2QSites x hp) ∧
      pickTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live pickTab (h2QReqs x hp) ∧
      unitTab+T*F*(L+2) ≤ r ∧ oracleLightDenseSpan live unitTab (T*F*(L+2))

theorem h2q3gm_seg7 {mem : ℕ → ℤ} {a : ℕ} {a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : ℤ}
    (h : Seg mem a [a0,a1,a2,a3,a4,a5,a6]) (h' : Seg mem a [b0,b1,b2,b3,b4,b5,b6]) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 := by
  have e : ∀ i (hi : i < 7), ([a0,a1,a2,a3,a4,a5,a6] : List ℤ)[i]'(by simpa using hi) =
      ([b0,b1,b2,b3,b4,b5,b6] : List ℤ)[i]'(by simpa using hi) := by
    intro i hi
    rw [← h i (by simpa using hi), ← h' i (by simpa using hi)]
  exact ⟨e 0 (by norm_num), e 1 (by norm_num), e 2 (by norm_num), e 3 (by norm_num),
    e 4 (by norm_num), e 5 (by norm_num), e 6 (by norm_num)⟩

theorem h2q3gm_unit_data (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp))
    {F T : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ)
    (hF : 0 < F) (hT : T = (h2q3gFam F (h2QSites x hp)).length)
    (htab : H2q3gmTab C D e F T L nmax mem live geo r)
    (hG : H2MGeomAt G e mem live geo r) :
    ∀ τ : Fin T, (G.fam τ).L = L ∧ (G.fam τ).nmax = nmax ∧ ∀ f : Fin F,
      ((G.fam τ).U f).n = propShare (h2QSites x hp) F f.val ∧
      ((G.fam τ).U f).h = propShare (2*mid x hp) F f.val ∧
      ∀ t ≤ L, ((G.fam τ).U f).sizes t = h2q3gSizeAt C (propShare (2*mid x hp) F f.val) t := by
  obtain ⟨pt, kt, ut, hseg, -, -, hA, -, hCu, -⟩ := htab
  obtain ⟨L', nm', pt', kt', ut', hseg', -, -, hLn, -, hrow, hUblk, -⟩ := hG
  obtain ⟨-, -, e3, e4, e5, e6, e7⟩ := h2q3gm_seg7 hseg' hseg
  have hL : L' = L := by exact_mod_cast e3
  have hnm : nm' = nmax := by exact_mod_cast e4
  have hpt : pt' = pt := by exact_mod_cast e5
  have hut : ut' = ut := by exact_mod_cast e7
  subst hL hnm hpt hut
  intro τ
  have hlt : τ.val < (h2q3gFam F (h2QSites x hp)).length := hT ▸ τ.isLt
  refine ⟨(hLn τ).1, (hLn τ).2, fun f => ?_⟩
  have hr : ∀ i : Fin (h2QSites x hp), mem (pt'+τ.val*h2QSites x hp+i.val) =
      ((h2q3gmPart (h2QSites x hp) hF τ.val i : ℕ) : ℤ) := by
    intro i
    rw [hA τ.val τ.isLt i i.isLt,
      h2q3gm_row_eq F _ τ.val i _ (h2q3gm_part_get hF hlt) i.isLt]
  have hu := h2q3gm_unitSites (h2q3gmPart (h2QSites x hp) hF τ.val)
    (fun i => mem (pt'+τ.val*h2QSites x hp+i)) hr f
  refine ⟨?_, ?_, ?_⟩
  · have := (hrow τ f).1
    rw [hu, List.length_map, h2q3gm_usl_len_eq hF hlt] at this
    exact this.symm
  · have h0 := hUblk τ f 0 (by simp)
    have h1 := hCu τ.val τ.isLt f.val f.isLt 0 (by omega)
    simp only [Nat.add_zero] at h0 h1
    simp at h0
    rw [h0] at h1
    simp [h2q3gUnitCell] at h1
    exact_mod_cast h1
  · intro t ht
    have h0 := hUblk τ f (t+1) (by simp; omega)
    have h1 := hCu τ.val τ.isLt f.val f.isLt (t+1) (by omega)
    simp at h0
    rw [h0] at h1
    simp [h2q3gUnitCell] at h1
    exact_mod_cast h1

theorem h2q3gm_T_eq (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (D : H2ADict x hp) (hc : D.AnchorsCapped) (e : D.I ≃ Fin (h2QSites x hp))
    {F T T0 : ℕ} (G : H2MGeom D hc F T) (L nmax : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (geo r : ℕ)
    (htab : H2q3gmTab C D e F T0 L nmax mem live geo r)
    (hG : H2MGeomAt G e mem live geo r) : T = T0 := by
  obtain ⟨pt, kt, ut, hseg, -⟩ := htab
  obtain ⟨L', nm', pt', kt', ut', hseg', -⟩ := hG
  obtain ⟨-, e2, -⟩ := h2q3gm_seg7 hseg' hseg
  exact_mod_cast e2

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: unit words inject into the global bases
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_card_sigma_priv {F : ℕ} (n : Fin F → ℕ) (b : ∀ f, Word (n f)) :
    (Finset.univ.filter fun σ : (Σ f : Fin F, Fin (n f)) => b σ.1 σ.2 = none).card =
      ∑ f, (privSet (b f)).card := by
  classical
  rw [Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  rw [privSet, Finset.card_filter]

/-- The unit words with `k` private sites inject into the global words with `k` private sites. -/
theorem h2q3gm_inj {I : Type} [Fintype I] [DecidableEq I] {F : ℕ} (g : I → Fin F)
    (n : Fin F → ℕ) (hn : ∀ f, (Finset.univ.filter fun a => g a = f).card = n f) (k : ℕ) :
    ∃ φ : {b : (∀ f, Word (n f)) // (∑ f, (privSet (b f)).card) = k} →
        {β : I → Option (Bool × Bool) // (Finset.univ.filter fun a => β a = none).card = k},
      Function.Injective φ := by
  classical
  have κ : ∀ f, {a // g a = f} ≃ Fin (n f) := fun f =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hn f)
  let E : (Σ f : Fin F, Fin (n f)) ≃ I :=
    (Equiv.sigmaCongrRight fun f => (κ f).symm).trans (Equiv.sigmaFiberEquiv g)
  refine ⟨fun b => ⟨fun a => b.1 (E.symm a).1 (E.symm a).2, ?_⟩, ?_⟩
  · have h1 := h2q3gm_card_equiv E (fun σ => b.1 σ.1 σ.2 = none)
    rw [h1, h2q3gm_card_sigma_priv n b.1]
    exact b.2
  · intro b b' h
    apply Subtype.ext
    funext f j
    have := congrFun (congrArg Subtype.val h) (E ⟨f, j⟩)
    have e : E.symm (E ⟨f, j⟩) = ⟨f, j⟩ := E.symm_apply_apply _
    change b.1 (E.symm (E ⟨f, j⟩)).1 (E.symm (E ⟨f, j⟩)).2 =
      b'.1 (E.symm (E ⟨f, j⟩)).1 (E.symm (E ⟨f, j⟩)).2 at this
    rw [e] at this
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
# H2 / Q3, regular set: `baseCount ≤ count` from the loose caps
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Every base with `2·mid-anchor` private sites is within the caps. -/
def H2q3gmLoose {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) : Prop :=
  letI := D.fin
  letI := D.ord
  ∀ b : D.I → Option (Bool × Bool),
    (Finset.univ.filter fun i => b i = none).card = 2*mid x hp - D.anchor →
    AlignedBaseWithinCaps D.sites D.cap b

theorem h2q3gm_baseCount_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hloose : H2q3gmLoose D) {F : ℕ} (fam : Mix.UnitFam F) (g : D.I → Fin F)
    (hfib : ∀ f, (@Finset.filter D.I (fun a => g a = f) _ (@Finset.univ D.I D.fin)).card =
      (fam.U f).n)
    (hmass : fam.mass = 2*mid x hp) : fam.baseCount D.anchor ≤ D.count := by
  letI := D.fin
  letI := D.ord
  classical
  obtain ⟨φ, hφ⟩ := h2q3gm_inj g (fun f => (fam.U f).n) hfib (fam.mass - D.anchor)
  let ψ : {β : D.I → Option (Bool × Bool) //
      (Finset.univ.filter fun a => β a = none).card = fam.mass - D.anchor} → D.Base :=
    fun β => ⟨β.1, hloose β.1 (by rw [β.2, hmass])⟩
  have hψ : Function.Injective ψ := by
    intro a b h
    have h' : (ψ a).1 = (ψ b).1 := congrArg Subtype.val h
    exact Subtype.ext h'
  have hrank : Function.Injective D.rank := by
    unfold H2ADict.rank
    exact Equiv.injective _
  have := Fintype.card_le_of_injective (fun b => D.rank (ψ (φ b))) (hrank.comp (hψ.comp hφ))
  refine le_trans (le_of_eq ?_) (le_trans this (le_of_eq (Fintype.card_fin _)))
  rfl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: asymptotics (the plan is the candidate with `F = Q.F`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_guard (x : OracleInst) (N : ℕ) (h612 : 6^12 ≤ N)
    (hreg : h2Regular N (foldedScratchOracleTask.pars x)) : (x.s*x.p)^4 ≤ x.n := by
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  have ePN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have ePP : parP (foldedScratchOracleTask.pars x) = x.p := rfl
  have ePS : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  rw [ePN] at hN hS hP
  rw [ePS] at hS
  rw [ePP] at hp2 hP
  have h612' : 6^12 ≤ x.n := le_trans h612 hN
  have hn2 : 2 ≤ x.n := le_trans (by norm_num) h612'
  by_contra hcon
  push_neg at hcon
  have hQ12 := h2q3km_Q12 x hn2 hS hP
  have h1 : (x.n : ℝ) < (((x.s+1)*(x.p+1) : ℕ) : ℝ)^4 := by
    have : x.n < ((x.s+1)*(x.p+1))^4 :=
      lt_of_lt_of_le hcon (Nat.pow_le_pow_left (Nat.mul_le_mul (by omega) (by omega)) 4)
    have := (Nat.cast_lt (α := ℝ)).mpr this
    push_cast at this ⊢
    exact this
  have h2 : (x.n : ℝ)^3 < ((((x.s+1)*(x.p+1) : ℕ) : ℝ)^4)^3 :=
    pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  have h3 : ((((x.s+1)*(x.p+1) : ℕ) : ℝ)^4)^3 ≤ (x.n : ℝ)^3 := by
    rw [← pow_mul]
    refine hQ12.trans ?_
    have : (6:ℝ)^12 ≤ x.n := by exact_mod_cast h612'
    nlinarith [sq_nonneg (x.n : ℝ)]
  linarith

theorem h2q3gm_foldl_le (l : List ℕ) (g : ℕ → ℕ) (a c : ℕ) (ha : a ≤ c) (hg : ∀ f ∈ l, g f ≤ c) :
    l.foldl (fun a f => max a (g f)) a ≤ c := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hg x (by simp))) (fun f hf => hg f (by simp [hf]))

theorem h2q3gm_ps_le (F : ℕ) : ∀ S f, propShare S F f ≤ S := by
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro S f
    by_cases hF : F ≤ 1
    · rw [h2q3gm_ps_le1 hF]
    · rw [propShare_ge_two (by omega)]
      have h1 : S*(F/2)/F ≤ S := by
        apply Nat.div_le_of_le_mul
        calc S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
          _ = F*S := Nat.mul_comm _ _
      split_ifs
      · exact le_trans (ih (F/2) (by omega) _ _) h1
      · exact le_trans (ih (F-F/2) (by omega) _ _) (Nat.sub_le _ _)

theorem h2q3gm_nmax_le (S F : ℕ) : h2q3gNmax S F ≤ S :=
  h2q3gm_foldl_le _ _ _ _ (Nat.zero_le _) (fun f _ => h2q3gm_ps_le F S f)

theorem h2q3gm_asym (C : MixCert) (F Nh : ℕ) (hF : 0 < F) : ∃ N₁ : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N₁ (foldedScratchOracleTask.pars x) →
      (x.s*x.p)^4 ≤ x.n ∧ F ≤ h2q3gFcap x.n ∧ F*(Nh+1) ≤ mid x hp ∧
      F ≤ h2QSites x hp ∧
      (h2q3gFam F (h2QSites x hp)).length * (h2q3gNmax (h2QSites x hp) F+1)^
        (F*(C.g.sizes.length-1+1)) ≤ x.n+h2QSites x hp+1 := by
  set K := F*(C.g.sizes.length+2) with hK
  obtain ⟨M1, hM1⟩ := h2Q3_poly_le_two_pow ((22 : ℝ)^K) K (s := 1) one_pos
  obtain ⟨N2, hN2⟩ := h2Q3_mid_large (F*(Nh+1))
  refine ⟨max (6^12) (max N2 (max (2^(2^F)) (2^M1))), ?_⟩
  intro x _ hp hreg
  have hN := hreg.1
  have hN' : max (6^12) (max N2 (max (2^(2^F)) (2^M1))) ≤ x.n := hN
  have h612 : 6^12 ≤ x.n := le_trans (le_max_left _ _) hN'
  have hN2' : N2 ≤ x.n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN'
  have hF2 : 2^(2^F) ≤ x.n :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN'
  have hM2 : 2^M1 ≤ x.n :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN'
  have hg := h2q3gm_guard x _ (le_max_left _ _) hreg
  have hS0 : 1 ≤ x.s := by
    have := (fullFoldWitnessBlock_bounds (show 1 ≤ x.n by omega)).2.2.1
    have hs : x.s = fullFoldWitnessBlock x.n := hreg.2.1
    omega
  have hp1 : 1 < x.p := by have := hreg.2.2.1; exact this
  have hmid : F*(Nh+1) ≤ mid x hp := hN2 x hp hN2' hreg.2.1
  obtain ⟨hsb1, hsb2⟩ := h2q3gk4_sites_bounds x hp
  obtain ⟨-, hmidl⟩ := h2q3gk4_mid_le_log x hp hg hS0 hp1
  have hlogF : F ≤ h2q3gFcap x.n := by
    unfold h2q3gFcap
    apply Nat.le_log_of_pow_le (by norm_num)
    exact Nat.le_log_of_pow_le (by norm_num) hF2
  have hM : M1 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) hM2
  refine ⟨hg, hlogF, hmid, by nlinarith, ?_⟩
  set m := Nat.log 2 x.n with hm
  set S := h2QSites x hp with hSd
  have hSle : S+1 ≤ 22*(m+1) := by omega
  have hT := balFam_length_le F hF (List.finRange S)
  rw [List.length_finRange] at hT
  have hT' : (h2q3gFam F S).length ≤ (22*(m+1))^(F-1) := by
    refine hT.trans (Nat.pow_le_pow_left ?_ _)
    omega
  have hnm : h2q3gNmax S F+1 ≤ 22*(m+1) := by have := h2q3gm_nmax_le S F; omega
  have hpow : (22*(m+1))^K ≤ x.n := by
    have h1 := hM1 m hM
    have h2 : (2:ℝ)^((1:ℝ)*(m:ℝ)) ≤ x.n := by
      rw [one_mul, Real.rpow_natCast]
      exact_mod_cast Nat.pow_log_le_self 2 (show x.n ≠ 0 by omega)
    have h3 : ((22*(m+1))^K : ℝ) ≤ x.n := by
      calc ((22*(m+1))^K : ℝ) = 22^K*((m:ℝ)+1)^K := by rw [mul_pow]
        _ ≤ _ := h1
        _ ≤ _ := h2
    exact_mod_cast h3
  calc (h2q3gFam F S).length * (h2q3gNmax S F+1)^(F*(C.g.sizes.length-1+1))
      ≤ (22*(m+1))^(F-1) * (22*(m+1))^(F*(C.g.sizes.length-1+1)) :=
        Nat.mul_le_mul hT' (Nat.pow_le_pow_left hnm _)
    _ = (22*(m+1))^(F-1+F*(C.g.sizes.length-1+1)) := (pow_add _ _ _).symm
    _ ≤ (22*(m+1))^K := by
        apply Nat.pow_le_pow_right (by omega)
        have h1 : F*(C.g.sizes.length-1+1) ≤ F*(C.g.sizes.length+1) :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 : F*(C.g.sizes.length+2) = F*(C.g.sizes.length+1)+F := by ring
        omega
    _ ≤ x.n := hpow
    _ ≤ _ := by omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, regular set: scalar clauses of `UnitMatches`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gm_floor_cast (q : ℚ) : ⌊((q : ℚ) : ℝ)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem h2q3gm_sizeAt_real (C : MixCert) (h t : ℕ) :
    h2q3gSizeAt C h t = ⌊(((C.g.sizes.take t).sum : ℚ) : ℝ)*(h : ℝ)⌋₊ := by
  unfold h2q3gSizeAt
  rw [← h2q3gm_floor_cast]
  congr 1
  push_cast; ring

theorem h2q3gm_anchor_clause (M anchor : ℕ) (v : ℚ) (hv : v = 8024864471460624/10^17)
    (h1 : anchor ≤ selectorLowFullFoldCutoff M) (h2 : selectorLowFullFoldCutoff M ≤ anchor+1) :
    |(anchor : ℝ)-(v : ℝ)*((2*M : ℕ) : ℝ)| ≤ 2 := by
  unfold selectorLowFullFoldCutoff at h1 h2
  set q := 2*M*8024864471460624/10^17 with hq
  have hlo : q*10^17 ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hhi : 2*M*8024864471460624 < (q+1)*10^17 := by
    have := Nat.lt_div_mul_add (a := 2*M*8024864471460624) (b := 10^17) (by norm_num)
    omega
  have hlo' : (q : ℝ)*10^17 ≤ 2*M*8024864471460624 := by exact_mod_cast hlo
  have hhi' : (2*M*8024864471460624 : ℝ) < ((q:ℝ)+1)*10^17 := by exact_mod_cast hhi
  have hvr : (v : ℝ) = 8024864471460624/10^17 := by rw [hv]; push_cast; ring
  have ha1 : (anchor : ℝ) ≤ q+1 := by exact_mod_cast (by omega : anchor ≤ q+1)
  have ha2 : (q : ℝ) ≤ anchor := by exact_mod_cast (by omega : q ≤ anchor)
  rw [hvr]
  push_cast
  have e : (8024864471460624/10^17 : ℝ)*(2*M) = 2*M*8024864471460624/10^17 := by ring
  have hX1 : (q:ℝ) ≤ 2*M*8024864471460624/10^17 := by
    rw [le_div_iff₀ (by norm_num)]; exact hlo'
  have hX2 : 2*M*8024864471460624/10^17 < (q:ℝ)+1 := by
    rw [div_lt_iff₀ (by norm_num)]; exact hhi'
  rw [e, abs_le]
  constructor <;> linarith

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- `propShare` is large and balanced. -/
theorem h2q3gm_share_lower (F m f Nh : ℕ) (hF : 1 ≤ F) (hm : 2*F*(Nh+1) ≤ m) :
    Nh ≤ propShare m F f := by
  have h := umfix_propShare_dev F m f hF
  have h1 := (abs_le.mp h).1
  by_contra hlt
  push_neg at hlt
  have h2 : ((propShare m F f : ℕ) : ℤ)+1 ≤ (Nh : ℤ) := by exact_mod_cast hlt
  have hF0 : (0 : ℤ) ≤ F := by positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hF0
  have hm' : ((2*F*(Nh+1) : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
  push_cast at hm'
  nlinarith

theorem h2q3gm_share_spread (F m f f' : ℕ) (hF : 1 ≤ F) :
    propShare m F f ≤ propShare m F f' + 1 := by
  have h := umfix_propShare_dev F m f hF
  have h' := umfix_propShare_dev F m f' hF
  have h1 := (abs_le.mp h).2
  have h2 := (abs_le.mp h').1
  by_contra hlt
  push_neg at hlt
  have h3 : ((propShare m F f' : ℕ) : ℤ)+2 ≤ (propShare m F f : ℕ) := by exact_mod_cast hlt
  have hF0 : (0 : ℤ) ≤ F := by positivity
  have h4 := mul_le_mul_of_nonneg_left h3 hF0
  have hF1 : (1 : ℤ) ≤ F := by exact_mod_cast hF
  nlinarith

theorem h2q3gm_regular_of (C : MixCert) (Q : H2MDictReq) (hF : 0 < Q.F) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ∀ (ps : PlanStage) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3GObj x hp) (hc : o.D.AnchorsCapped) (geo r : ℕ)
    {F T : ℕ} (G : H2MGeom o.D hc F T),
    H2ADictAt ps o.D lim hn source plan b hb mem live o.ra o.fra →
    H2q3gmLoose o.D →
    H2Q3GTabsAt C Q.F o.D o.e mem live geo r → H2MGeomAt G o.e mem live geo r →
    F = (h2q3gPlan C Q.F x.n (h2QSites x hp)).F →
    h2Regular N (foldedScratchOracleTask.pars x) →
    H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D → selectorLowFullFoldCutoff (mid x hp) ≤ o.D.anchor+1 →
    F = Q.F ∧ G.Sized ∧ (∀ τ f, Q.Nh ≤ ((G.fam τ).U f).h) ∧
      (∀ τ, UnitMatches C (G.fam τ) o.D.anchor) ∧ H2MDictPack Q.U Q.Cp Q.Cs Q.η o.D := by
  obtain ⟨N₁, hN₁⟩ := h2q3gm_asym C Q.F Q.Nh hF
  refine ⟨N₁, fun N hN ps lim x _ hp hn source plan b hb mem live o hc geo r F T G
    hAt hLoose hTab hG hFe hreg hPack hLo => ?_⟩
  have hreg1 : h2Regular N₁ (foldedScratchOracleTask.pars x) :=
    ⟨hN.trans hreg.1, hreg.2.1, hreg.2.2.1, hreg.2.2.2⟩
  obtain ⟨hg, hFc, hmid, hFS, hcap⟩ := hN₁ x hp hreg1
  set S := h2QSites x hp with hSd
  have hS0 : 0 < S := by omega
  have hsz := h2q3gm_sizes_pos C
  have hpl : h2q3gPlan C Q.F x.n S =
      ⟨Q.F, (h2q3gFam Q.F S).length, C.g.sizes.length-1, h2q3gNmax S Q.F⟩ := by
    simp only [h2q3gPlan]
    have e1 : max 1 (min (min Q.F (h2q3gFcap x.n)) S) = Q.F := by omega
    rw [e1, if_pos hcap]
  rw [hpl] at hFe
  obtain rfl : F = Q.F := hFe
  have hTab' : H2q3gmTab C o.D o.e Q.F (h2q3gFam Q.F S).length (C.g.sizes.length-1)
      (h2q3gNmax S Q.F) mem live geo r := by
    have := hTab
    unfold H2Q3GTabsAt at this
    rw [hpl] at this
    exact this
  obtain rfl := h2q3gm_T_eq C o.D hc o.e G _ _ mem live geo r hTab' hG
  have hdata := h2q3gm_unit_data C o.D hc o.e G _ _ mem live geo r hF rfl hTab' hG
  have hm2 : 2*Q.F*(Q.Nh+1) ≤ 2*mid x hp := by nlinarith
  have hmass : ∀ τ, (G.fam τ).mass = 2*mid x hp := by
    intro τ
    unfold Mix.UnitFam.mass
    rw [Finset.sum_congr rfl (fun f _ => (hdata τ).2.2 f |>.2.1)]
    exact h2q3gm_sum_fin Q.F _ hF
  obtain ⟨ctx, -, -, -, -, -, -, -, -, hanc, -, -⟩ := hAt
  refine ⟨rfl, ⟨?_, hmass, ?_, ?_⟩, ?_, ?_, hPack⟩
  · letI := o.D.fin
    have hc' : Fintype.card o.D.I = S := (Fintype.card_congr o.e).trans (Fintype.card_fin _)
    rw [hc']
    have := (balFam_finRange_spec S Q.F hF).1
    simpa [h2q3gFam] using this
  · intro τ
    letI := o.D.fin
    have hlt : τ.val < (h2q3gFam Q.F S).length := τ.isLt
    refine h2q3gm_baseCount_le o.D hLoose (G.fam τ) (fun a => h2q3gmPart S hF τ.val (o.e a)) ?_
      (hmass τ)
    intro f
    have h1 := h2q3gm_card_equiv o.e (fun a => h2q3gmPart S hF τ.val (o.e a) = f)
    simp only [Equiv.apply_symm_apply] at h1
    rw [← h1, (hdata τ).2.2 f |>.1, ← h2q3gm_usl_len_eq hF hlt f, h2q3gm_usl_len]
  · intro τ
    rw [(hdata τ).2.1]
    have := h2q3gm_nmax_le S Q.F
    have := (h2q3gk4_sites_bounds x hp).2
    rw [hmass τ]
    omega
  · intro τ f
    rw [(hdata τ).2.2 f |>.2.1]
    exact h2q3gm_share_lower Q.F _ f.val Q.Nh hF hm2
  · intro τ
    have hd := hdata τ
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hd.1]; omega
    · intro f t ht
      rw [hd.1] at ht
      rw [(hd.2.2 f).2.2 t ht, (hd.2.2 f).2.1, h2q3gm_sizeAt_real]
    · rw [hmass τ]
      exact h2q3gm_anchor_clause (mid x hp) o.D.anchor C.g.v C.hvq hanc hLo
    · intro f
      rw [(hd.2.2 f).1, hmass τ, umfix_c_cast C.g.c C.hcq]
      have := umfix_sites_clause (10107/1000 : ℝ) (by norm_num) (mid x hp) Q.F f.val hF
      rw [← umfix_sites_eq x hp] at this
      exact this
    · intro f f'
      rw [(hd.2.2 f).2.1, (hd.2.2 f').2.1]
      exact h2q3gm_share_spread Q.F _ _ _ hF

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3: `h2Q3G_regular_done`
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2Q3G_regular_done : stub_pi% @h2Q3G_regular.stmt := by
  intro C Q hF
  obtain ⟨N₀, h⟩ := h2q3gm_regular_of C Q hF
  exact ⟨N₀, h⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: `frontierH2Q3D_words_final`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem frontierH2Q3D_words_final : stub_pi% @frontierH2Q3D_words.stmt := fun ps => by
  obtain ⟨Cp,hCp,hT⟩ := frontierH2Q3W_tags_done ps
  obtain ⟨Cs,hCs,hC⟩ := h2q3w_count_done
  refine ⟨Cp,Cs,hCp,hCs,fun Q hQp hQs hη hU0 hU1 hUq => ?_⟩
  obtain ⟨N₀,hN⟩ := hT Q hQp hU0 hU1 hUq
  obtain ⟨N₂,hCN⟩ := hC Q.U Q.η Cp hη hU0 hU1
  refine ⟨max N₀ N₂,fun N hN₀ => ?_⟩
  obtain ⟨S₁⟩ := frontierH2Q3W_pos_done ps
  obtain ⟨S₂⟩ := frontierH2Q3W_cat_done ps
  obtain ⟨S₃⟩ := frontierH2Q3W_words_done ps
  obtain ⟨S₄⟩ := hN N (le_trans (le_max_left _ _) hN₀)
  obtain ⟨aNum,aDen,N₁,hA⟩ := h2q3w_anchors_done
  obtain ⟨S₅⟩ := frontierH2Q3W_desc_done aNum aDen N₁ ps { Q with N := N } hA
    (fun x _ hp hn source tags cols req job hR hF => by
      have := hCN x hp hn source tags cols req job
        (h2Regular_mono (le_trans (le_max_right _ _) hN₀) hR)
        (by simpa [hQp] using hF)
      simpa [hQs] using this)
  exact ⟨S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the loop over the samples of one prefix
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem M4St.upd {mem0 : ℕ → ℤ} {live0 : Set ℤ} {s : SlSt} (h : M4St c mem0 live0 s) (y v : ℕ)
    (hy : 19 ≤ y) : M4St c mem0 live0 ⟨Function.update s.ρ y v, s.μ, s.r⟩ :=
  M4St.frame c h c.ltr le_rfl (fun z _ _ => rfl) subset_rfl (fun y' hy' => by
    simp only [Function.update_apply]; rw [if_neg (by omega)])

theorem m4mk_step (n W : ℕ) (E : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p j q cc : ℕ) (hj : j < (L p).length) :
    m4mk n W E L p (j+1) 0 q cc ↔ m4mk n W E L p j 0 q cc ∨
      (q = p ∧ ∃ m' < 2^n, m4hit n (E p) W ((L p).getD j 0) m' cc) := by
  have hx : (L p)[j]? = some (L p)[j] := List.getElem?_eq_getElem hj
  have ht : (L p).take (j+1) = (L p).take j ++ [(L p)[j]] := by
    rw [List.take_succ, hx]; rfl
  have hg : (L p).getD j 0 = (L p)[j] := by simp [List.getD_eq_getElem?_getD, hx]
  rw [hg]
  unfold m4mk
  constructor
  · rintro (h | ⟨hq, (⟨y, hy, m', hm', hh⟩ | ⟨x, hx', m', hm', hh⟩)⟩)
    · exact Or.inl (Or.inl h)
    · rw [ht] at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Or.inl (Or.inr ⟨hq, Or.inl ⟨y, hy, m', hm', hh⟩⟩)
      · simp at hy; subst hy; exact Or.inr ⟨hq, m', hm', hh⟩
    · omega
  · rintro ((h | ⟨hq, (⟨y, hy, m', hm', hh⟩ | ⟨x, hx', m', hm', hh⟩)⟩) | ⟨hq, m', hm', hh⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hq, Or.inl ⟨y, by rw [ht]; exact List.mem_append_left _ hy, m', hm', hh⟩⟩
    · omega
    · exact Or.inr ⟨hq, Or.inl ⟨_, by rw [ht]; exact List.mem_append_right _ (List.mem_singleton_self _), m', hm', hh⟩⟩

/-- The invariant of the sample loop. -/
def M4SInv (R : ℕ → ℕ) (r0 : Set ℤ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p W : ℕ) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧
  (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → s.ρ y = R y) ∧
  M4Bb c s (Em p) ∧ M4Tab c s (m4mk c.n W Em L p j 0) ∧ r0 ⊆ s.r

set_option maxHeartbeats 4000000 in
theorem m4_sloop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p ptr W : ℕ)
    (hp : p < c.cat) (hWB : W ≤ B) (h20 : R 20 = p) (h23 : R 23 = ptr) (h10 : R 10 = W)
    (h31 : R 31 = 2^c.n) (h24 : R 24 = (L p).length)
    (hsm : ∀ j < (L p).length, mem0 (ptr+j) = (((L p).getD j 0 : ℕ) : ℤ) ∧
      ((ptr+j : ℕ) : ℤ) ∈ live0)
    (hptr : ptr+(L p).length ≤ c.kt) (hxl : ∀ x ∈ L p, x < 5^c.n) :
    HT lim P d (Stmt.for 21 (v 24) (m4SBody a))
      (fun s => M4SInv c mem0 live0 R r0 Em L p W 0 s)
      (fun _ => (L p).length*(500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)+10)+20)
      (fun _ s' => M4SInv c mem0 live0 R r0 Em L p W (L p).length s') := by
  have hws := c.hws; have hum := c.hum
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); have := c.hnB; omega
  have hlenB : (L p).length ≤ B := by
    have := hptr; have := c.hBs; omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 21 (v 24) (L p).length (m4SBody a)
    (fun j s => M4SInv c mem0 live0 R r0 Em L p W j s)
    (fun _ => 500*c.n+400+((2^c.n)*(400*c.n+360+10)+40))
    (fun j hj s hinv => by
      have := hinv.2.1 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      exact ⟨by simp [slRok], by simp [slEv, this, h24]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hlenB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4, h5⟩ := hs
      refine ⟨M4St.upd c h1 21 0 (by norm_num), fun y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 => ?_, h3, h4, h5⟩
      simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8
    · have hc : (v 24 : Expr).cost ≤ 3 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize (L p).length = N
      nlinarith
  · have hjx : (L p).getD j 0 ∈ L p := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
    refine HT.mono (m4_sbody c mem0 live0 hB hI hd ((L p).getD j 0) j p ptr W (Em p)
      (m4mk c.n W Em L p j 0) (hxl _ hjx) hp hWB) (fun s hs => ?_) (fun s _ => le_rfl)
      (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hBb, hT, hr0⟩, h21⟩ := hs
      have hkt : ptr+j < c.kt := by omega
      obtain ⟨hmj, hlj⟩ := hsm j hj
      have hag := hst.2.2.1 (ptr+j) (Or.inl hkt) (Or.inl (by omega))
      refine ⟨hst, by rw [hR 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20],
        h21, by rw [hR 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h23],
        by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
        by rw [hR 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31],
        by rw [hag, hmj], hst.2.2.2 hlj, by omega, hxl _ hjx, hp, hWB, hBb, hT⟩
    · obtain ⟨⟨hst, hR, hBb, hT, hr0⟩, h21⟩ := hs
      obtain ⟨hst', hρ, hBb', hT', hr'⟩ := h
      have hρ21 : s'.ρ 21 = j := by
        rw [hρ 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h21
      refine ⟨hρ21, M4St.upd c hst' 21 (j+1) (by norm_num), fun y h1 h2 h3 h4 h5 h6 h7 h8 => ?_, hBb',
        ?_, hr0.trans hr'⟩
      · simp only [Function.update_apply]; rw [if_neg h1, hρ y h2 h3 h4 h5 h6 h7 h8, hR y h1 h2 h3 h4 h5 h6 h7 h8]
      · exact hT'.congr c (fun q cc => by
          unfold m4tbS
          rw [m4mk_step c.n W Em L p j q cc hj])

/-- The sample loop from any state satisfying the pre-conditions. -/
theorem m4_sloop' (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (p ptr W : ℕ)
    (hp : p < c.cat) (hWB : W ≤ B)
    (hsm : ∀ j < (L p).length, mem0 (ptr+j) = (((L p).getD j 0 : ℕ) : ℤ) ∧
      ((ptr+j : ℕ) : ℤ) ∈ live0)
    (hptr : ptr+(L p).length ≤ c.kt) (hxl : ∀ x ∈ L p, x < 5^c.n) :
    HT lim P d (Stmt.for 21 (v 24) (m4SBody a))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 23 = ptr ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        s.ρ 24 = (L p).length ∧ M4Bb c s (Em p) ∧ M4Tab c s (m4mk c.n W Em L p 0 0 ))
      (fun _ => (L p).length*(500*c.n+400+((2^c.n)*(400*c.n+360+10)+40)+10)+20)
      (fun s s' => M4St c mem0 live0 s' ∧
        (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 →
          s'.ρ y = s.ρ y) ∧ M4Bb c s' (Em p) ∧ M4Tab c s' (m4mk c.n W Em L p (L p).length 0) ∧
        s.r ⊆ s'.r) := by
  intro s r0 hr hs
  obtain ⟨h1, h20, h23, h10, h31, h24, hB', hT⟩ := hs
  exact m4_sloop c mem0 live0 hB hI hd s.ρ s.r Em L p ptr W hp hWB h20 h23 h10 h31 h24 hsm hptr hxl
    s r0 hr ⟨h1, fun y _ _ _ _ _ _ _ _ => rfl, hB', hT, subset_rfl⟩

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
# H2 / Q3, marg `keyTab` (M4): the zero fill of the table
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4FInv (R : ℕ → ℕ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ (∀ y, y ≠ 19 → s.ρ y = R y) ∧
  (∀ z < j, s.μ (c.kt+z) = 0 ∧ ((c.kt+z : ℕ) : ℤ) ∈ s.r) ∧ r0 ⊆ s.r

theorem M4Tab.zero {s : SlSt} (h : ∀ z < c.cat*5^c.n, s.μ (c.kt+z) = 0 ∧ ((c.kt+z : ℕ) : ℤ) ∈ s.r) :
    M4Tab c s (m4mk c.n 0 (fun _ _ => 0) (fun _ => []) 0 0 0) := by
  intro q hq cc hcc
  have hz : q*5^c.n+cc < c.cat*5^c.n := by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    nlinarith
  obtain ⟨h1, h2⟩ := h _ hz
  rw [show c.kt+q*5^c.n+cc = c.kt+(q*5^c.n+cc) by ring]
  exact ⟨by rw [h1]; simp [m4mk_zero], h2⟩

set_option maxHeartbeats 4000000 in
theorem m4_fill (hB : (B : ℤ) ≤ lim.word) (R : ℕ → ℕ) (r0 : Set ℤ) (hR9 : R 9 = c.cat)
    (hR18 : R 18 = 5^c.n) (hR2 : R 2 = c.kt) :
    HT lim P d (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill))
      (fun s => M4FInv c mem0 live0 R r0 0 s)
      (fun _ => c.cat*5^c.n*40+30)
      (fun _ s' => M4FInv c mem0 live0 R r0 (c.cat*5^c.n) s') := by
  have hum := c.hum; have hBs := c.hBs; have hws := c.hws
  have hN : c.cat*5^c.n ≤ B := by omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 9 *' v 18) (c.cat*5^c.n)
    (smStmt m4Fill) (fun j s => M4FInv c mem0 live0 R r0 j s) (fun _ => 20)
    (fun j hj s hinv => by
      have h9 := hinv.2.1 9 (by norm_num); have h18 := hinv.2.1 18 (by norm_num)
      refine ⟨⟨trivial, trivial, by simp [slEv, h9, h18, hR9, hR18]; omega⟩, by simp [slEv, h9, h18, hR9, hR18]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hN) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨M4St.upd c h1 19 0 (by norm_num), fun y hy => ?_, fun z hz => by omega, h4⟩
      simp only [Function.update_apply]; rw [if_neg hy]; exact h2 y hy
    · have hc : (v 9 *' v 18 : Expr).cost ≤ 10 := by simp [Expr.cost]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
      generalize c.cat*5^c.n = N at *
      nlinarith [Nat.mul_le_mul_left N hc]
  · refine HT.smQT (m5E 0) hB _ _ 20 _ ?_
    rintro s ⟨⟨hst, hR, hcell, hr0⟩, h19⟩
    have hst0 := hst
    obtain ⟨⟨r0', r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
    unfold m4Fill
    refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, r2, h19]
      and_intros <;> first | trivial | omega
    · simp [Sm.cost, Expr.cost]
    · have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+j) 0, insert ((c.kt+j : ℕ) : ℤ) s.r⟩ := by
        rw [e1]; simp [Sm.step, slEv, r2, h19]
      have hjk : j < c.cat*5^c.n := hj
      have hst1 : M4St c mem0 live0 s1 := by
        refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [es]; exact Set.subset_insert _ _)
          (fun y hy => by rw [es])
        rw [es]; simp only [Function.update_apply]; rw [if_neg]; omega
      refine ⟨by rw [es]; exact h19, M4St.upd c hst1 19 (j+1) (by norm_num), fun y hy => ?_, fun z hz => ?_, ?_⟩
      · simp only [Function.update_apply]; rw [if_neg hy, es]; exact hR y hy
      · show s1.μ (c.kt+z) = 0 ∧ _
        rw [es]; simp only [Function.update_apply]
        by_cases hzj : z = j
        · subst hzj; simp
        · rw [if_neg (by omega)]
          obtain ⟨a1, a2⟩ := hcell z (by omega)
          exact ⟨a1, Set.mem_insert_of_mem _ a2⟩
      · show r0 ⊆ s1.r
        rw [es]; exact hr0.trans (Set.subset_insert _ _)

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
# H2 / Q3, marg `keyTab` (M4): the sum of the owner additions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4SumInv (R : ℕ → ℕ) (wv : ℕ → ℕ) (t : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 10 = ∑ d ∈ Finset.range t, wv d ∧
  (∀ y, y ≠ 10 → y ≠ 24 → y ≠ 27 → s.ρ y = R y)

set_option maxHeartbeats 4000000 in
theorem m4_sumloop (hB : (B : ℤ) ≤ lim.word) (R : ℕ → ℕ) (wv : ℕ → ℕ) (hR0 : R 0 = c.u) (hR6 : R 6 = c.L)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody))
      (fun s => M4SumInv c mem0 live0 R wv 0 s)
      (fun _ => (c.L+1)*50+10)
      (fun _ s' => M4SumInv c mem0 live0 R wv (c.L+1) s') := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hLB : c.L + 1 ≤ B := by omega
  have hpart : ∀ t, t ≤ c.L+1 → ∑ d ∈ Finset.range t, wv d ≤ ∑ d ∈ Finset.range (c.L+1), wv d :=
    fun t ht => Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 6 +' k 1) (c.L+1)
    (smStmt m4SumBody) (fun t s => M4SumInv c mem0 live0 R wv t s) (fun _ => 40)
    (fun t ht s hinv => by
      have := hinv.2.2 6 (by norm_num) (by norm_num) (by norm_num)
      exact ⟨by simp [slRok, slEv, this, hR6]; omega, by simp [slEv, this, hR6]⟩)
    (fun t ht => ?_)
    (le_trans (by exact_mod_cast hLB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3⟩ := hs
      refine ⟨M4St.upd c h1 24 0 (by norm_num), by simpa [Function.update_apply] using h2,
        fun y hy1 hy2 hy3 => ?_⟩
      simp only [Function.update_apply]; rw [if_neg hy2]; exact h3 y hy1 hy2 hy3
    · have h1 : (v 6 +' k 1 : Expr).cost = 3 := by simp [Expr.cost]
      simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
      omega
  · refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
    obtain ⟨⟨hst, h10, hR⟩, h24⟩ := hs
    have hst0 := hst
    obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
      tabs, ag, hl⟩ := hst
    obtain ⟨hmem0, hlive⟩ := hw t (by omega)
    have hmem : s.μ (c.u+12+c.L+t) = (wv t : ℤ) := by
      rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hmem0
    have hrr : ((c.u+12+c.L+t : ℕ) : ℤ) ∈ s.r := hl hlive
    have hp1 := hpart (t+1) (by omega)
    have hp1' : ∑ d ∈ Finset.range t, wv d + wv t ≤ B := by
      rw [← Finset.sum_range_succ]; omega
    unfold m4SumBody
    refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, r0, r6, h24]
      and_intros <;> first | trivial | omega | exact hrr | (rw [hmem]; positivity)
    · simp [Sm.cost, Expr.cost]
    have ρ1 : s1.ρ = Function.update s.ρ 27 (wv t) := by
      rw [e1]; simp [Sm.step, slEv, r0, r6, h24, hmem]
    refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
    · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, h10]
      and_intros <;> simp <;> omega
    · simp [Sm.cost, Expr.cost]
    · have ρ2 : s2.ρ = Function.update s1.ρ 10 (∑ d ∈ Finset.range t, wv d + wv t) := by
        rw [e2]; simp [Sm.step, slEv, ρ1, Function.update_apply, h10]
      have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
      have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
      have hρ24 : s2.ρ 24 = t := by rw [ρ2]; simp [Function.update_apply, ρ1, h24]
      have hρ2 : ∀ y, y ≠ 10 → y ≠ 27 → s2.ρ y = s.ρ y := fun y h1 h2 => by
        rw [ρ2, ρ1]; simp [Function.update_apply, h1, h2]
      refine ⟨hρ24, ?_, ?_, ?_⟩
      · refine M4St.frame c hst0 c.ltr le_rfl (fun z _ _ => by rw [μ2]) (by rw [rr2])
          (fun y hy => ?_)
        show Function.update s2.ρ 24 (t+1) y = s.ρ y
        simp only [Function.update_apply]; rw [if_neg (by omega), hρ2 y (by omega) (by omega)]
      · show Function.update s2.ρ 24 (t+1) 10 = _
        rw [Function.update_of_ne (by norm_num), ρ2]; simp [Function.update_apply, Finset.sum_range_succ]
      · intro y h1 h2 h3
        show Function.update s2.ρ 24 (t+1) y = R y
        simp only [Function.update_apply]; rw [if_neg h2, hρ2 y h1 h3, hR y h1 h2 h3]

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
# H2 / Q3, marg `keyTab` (M4): the start of a prefix (sample header, erased mask digits)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The static facts of the input memory: sample headers, samples, erased masks. -/
structure M4Sem (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ) : Prop where
  hdr : ∀ q < c.cat, mem0 (c.sb+2*q) = (ptrf q : ℤ) ∧ ((c.sb+2*q : ℕ) : ℤ) ∈ live0 ∧
    mem0 (c.sb+2*q+1) = (((L q).length : ℕ) : ℤ) ∧ ((c.sb+2*q+1 : ℕ) : ℤ) ∈ live0
  smp : ∀ q < c.cat, ∀ j < (L q).length, mem0 (ptrf q+j) = (((L q).getD j 0 : ℕ) : ℤ) ∧
    ((ptrf q+j : ℕ) : ℤ) ∈ live0
  ptrle : ∀ q < c.cat, ptrf q + (L q).length ≤ c.kt
  xl : ∀ q < c.cat, ∀ x ∈ L q, x < 5^c.n
  cat : ∀ q < c.cat, mem0 (c.catJ+(c.L+2)*q) = (Mf q : ℤ) ∧ ((c.catJ+(c.L+2)*q : ℕ) : ℤ) ∈ live0
  mlt : ∀ q < c.cat, Mf q < 2^c.n
  em : ∀ q k, Em q k = h2q3m5Dg (Mf q) 2 k
  hW : W ≤ B

def M4PMid (p ptr len : ℕ) (Em : ℕ → ℕ → ℕ) (tb : ℕ → ℕ → Prop) (s s1 : SlSt) : Prop :=
  M4St c mem0 live0 s1 ∧ s1.ρ 23 = ptr ∧ s1.ρ 24 = len ∧
  (∀ y, y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → y ≠ 27 → s1.ρ y = s.ρ y) ∧
  M4Bb c s1 (Em p) ∧ M4Tab c s1 tb ∧ s.r ⊆ s1.r

set_option maxHeartbeats 4000000 in
theorem m4_preP (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ) (sem : M4Sem c mem0 live0 W Em L ptrf Mf)
    (p : ℕ) (hp : p < c.cat) (tb : ℕ → ℕ → Prop) (s : SlSt)
    (hs : M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ M4Tab c s tb) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4PreP a) s (300*c.n+200)
      (fun s1 => M4PMid c mem0 live0 p (ptrf p) (L p).length Em tb s s1) := by
  obtain ⟨hst, h20, hTab⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp; have hum := c.hum; have hsb := c.hsb; have htop := c.htop
  have hcat := c.hcat
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have hword : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n.trans h5B) c.hBw
  obtain ⟨hh1, hh2, hh3, hh4⟩ := sem.hdr p hp
  obtain ⟨hc1, hc2⟩ := sem.cat p hp
  have hmlt := sem.mlt p hp
  have ag1 : s.μ (c.sb+2*p) = (ptrf p : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hh1
  have ag2 : s.μ (c.sb+2*p+1) = (((L p).length : ℕ) : ℤ) := by
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hh3
  have ag3 : s.μ (c.catJ+(c.L+2)*p) = (Mf p : ℤ) := by
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hc1
  have hlt1 : c.sb+2*p < c.kt := by omega
  have hlt2 : c.sb+2*p+1 < c.kt := by omega
  have hlt3 : c.catJ+(c.L+2)*p < c.kt := by
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    omega
  unfold m4PreP
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20) ?_ ?_ (fun s0 e0 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, r1, h20]
    and_intros <;> first | trivial | omega | exact hl0 hh2 | (rw [ag1]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ0 : s0.ρ = Function.update s.ρ 23 (ptrf p) := by
    rw [e0]; simp [Sm.step, slEv, r1, h20, ag1]
  have μ0 : s0.μ = s.μ := by rw [e0]; rfl
  have rr0 : s0.r = s.r := by rw [e0]; rfl
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ0, Function.update_apply, r1, h20]
    and_intros <;> first | trivial | omega | (rw [rr0]; exact hl0 hh4) | (rw [μ0, ag2]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s0.ρ 24 (L p).length := by
    rw [e1]; simp [Sm.step, slEv, ρ0, Function.update_apply, r1, h20, μ0, ag2]
  have μ1 : s1.μ = s.μ := by rw [e1]; exact μ0
  have rr1 : s1.r = s.r := by rw [e1]; exact rr0
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20-20) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ1, ρ0, Function.update_apply, r8, r6, h20]
    have : (c.L+2)*p+(c.L+2) ≤ (c.L+2)*c.cat := (Nat.mul_succ (c.L+2) p).symm.le.trans (Nat.mul_le_mul_left _ hp)
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s1.ρ 28 (c.catJ+(c.L+2)*p) := by
    rw [e2]; simp [Sm.step, slEv, ρ1, ρ0, Function.update_apply, r8, r6, h20]
  have μ2 : s2.μ = s.μ := by rw [e2]; exact μ1
  have rr2 : s2.r = s.r := by rw [e2]; exact rr1
  refine smOkQT_cons _ (T1 := 20) (T2 := 300*c.n+200-20-20-20-20) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp [Sm.ok, slRok, slEv, ρ2, Function.update_apply]
    and_intros <;> first | trivial | omega | (rw [rr2]; exact hl0 hc2) | (rw [μ2, ag3]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 29 (Mf p) := by
    rw [e3]; simp [Sm.step, slEv, ρ2, Function.update_apply, μ2, ag3]
  have μ3 : s3.μ = s.μ := by rw [e3]; exact μ2
  have rr3 : s3.r = s.r := by rw [e3]; exact rr2
  have hes : ([v 29, k 2, v 4, v 11, v 17, v 14] : List Expr).map (slEv s3.ρ) =
      [Mf p, 2, c.n, c.pw2, c.bb, c.i2] := by
    simp [slEv, ρ3, ρ2, ρ1, ρ0, Function.update_apply, r4, r11, r17, r14]
  refine smOkQT_cons _ (T1 := c.n*270+100) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 29, k 2, v 4, v 11, v 17, v 14] 27 s3 (Mf p) 2 c.n c.pw2 c.bb c.i2
      hes (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [slRok, ρ3, ρ2, ρ1, ρ0, Function.update_apply, r4, r11, r17, r14] <;> omega)
      hd c.hS (by norm_num) hmlt hword (by omega)
      (fun k hk => by rw [μ3, rr3]; exact tw2 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨t, by rw [μ3]; exact (ti2 t ht).1, ht, by rw [rr3]; exact (ti2 t ht).2⟩)
      (Or.inl (by omega)) (by omega)
  · rw [m4_cost_dec _ _ _ (Mf p) 2 c.n c.pw2 c.bb c.i2 hes]
    simp [Expr.cost]; omega
  have es4 := m4_step_dec (a := a) [v 29, k 2, v 4, v 11, v 17, v 14] 27 s3 (Mf p) 2 c.n c.pw2 c.bb c.i2 hes
  rw [← e4] at es4
  have ρ4 : s4.ρ = Function.update s3.ρ 27 (h2q3m5Acc (fun t => (s3.μ (c.i2+t)).toNat) (Mf p) 2 c.n c.n) := by rw [es4]
  have μ4 : s4.μ = m5DecMem s3.μ (Mf p) 2 c.n c.bb := by rw [es4]
  have rr4 : s4.r = s3.r ∪ m3cells c.bb (3*c.n) := by rw [es4]
  have hμ4o : ∀ z, (z < c.bb ∨ c.bb+3*c.n ≤ z) → s4.μ z = s.μ z := fun z hz => by
    rw [μ4, m5DecMem_out hz, μ3]
  have hr4 : s.r ⊆ s4.r := by rw [rr4, rr3]; exact Set.subset_union_left
  have hδ4 : ∀ y, y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → y ≠ 27 → s4.ρ y = s.ρ y := fun y h1 h2 h3 h4 h5 => by
    rw [ρ4, ρ3, ρ2, ρ1, ρ0]; simp [Function.update_apply, h1, h2, h3, h4, h5]
  refine ⟨?_, ?_, ?_, hδ4, ?_, ?_, hr4⟩
  · refine M4St.frame c hst0 c.bb (by simp [M4C.ltr, M4C.bb]; omega)
      (fun z _ hz => hμ4o z (by rcases hz with h | h; exacts [Or.inl h, Or.inr (by omega)])) hr4
      (fun y hy => hδ4 y (by omega) (by omega) (by omega) (by omega) (by omega))
  · rw [ρ4]; simp [Function.update_apply, ρ3, ρ2, ρ1, ρ0]
  · rw [ρ4]; simp [Function.update_apply, ρ3, ρ2, ρ1]
  · intro k hk
    have hdg : s4.μ (c.bb+k) = ((h2q3m5Dg (Mf p) 2 k : ℕ) : ℤ) := by rw [μ4, m5DecMem_dg hk]
    refine ⟨by rw [hdg, sem.em], ?_, by rw [sem.em]; exact m4_dg2_le _ _⟩
    rw [rr4]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  · intro q hq cc hcc
    obtain ⟨b1, b2⟩ := hTab q hq cc hcc
    have : c.kt+q*5^c.n+cc < c.bb := by
      have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
      rw [Nat.succ_mul] at this
      omega
    exact ⟨by rw [hμ4o _ (Or.inl this)]; exact b1, hr4 b2⟩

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
# H2 / Q3, marg `keyTab` (M4): one prefix, and the loop over the prefixes
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The cost of a sample. -/
def m4Cs (n : ℕ) : ℕ := 500*n+400+((2^n)*(400*n+360+10)+40)+10

set_option maxHeartbeats 4000000 in
theorem m4_pbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) (p : ℕ) (hp : p < c.cat) :
    HT lim P d (m4PBody a)
      (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        M4Tab c s (m4mk c.n W Em L p 0 0))
      (fun _ => 300*c.n+200+((L p).length*m4Cs c.n+20))
      (fun s s' => M4St c mem0 live0 s' ∧
        (∀ y, y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 → y ≠ 23 →
          y ≠ 24 → y ≠ 28 → y ≠ 29 → s'.ρ y = s.ρ y) ∧
        M4Tab c s' (m4mk c.n W Em L (p+1) 0 0) ∧ s.r ⊆ s'.r) := by
  refine HT.seq (HT.smQT (m5E a) hB (m4PreP a)
    (fun s => M4St c mem0 live0 s ∧ s.ρ 20 = p ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧
        M4Tab c s (m4mk c.n W Em L p 0 0)) (300*c.n+200)
    (fun s s1 => M4PMid c mem0 live0 p (ptrf p) (L p).length Em (m4mk c.n W Em L p 0 0) s s1)
    (fun s hs => m4_preP c mem0 live0 hB hI hd W Em L ptrf Mf sem p hp _ s ⟨hs.1, hs.2.1, hs.2.2.2.2⟩))
    (m4_sloop' c mem0 live0 hB hI hd Em L p (ptrf p) W hp sem.hW (sem.smp p hp) (sem.ptrle p hp)
      (sem.xl p hp)) (fun s hs => hs) (fun s s1 hs hq => ?_) (fun s _ => Nat.le_add_right _ _)
    (fun s s1 _ _ => by
      show (L p).length * m4Cs c.n + 20 ≤ 300*c.n+200+((L p).length*m4Cs c.n+20) - (300*c.n+200)
      omega) (fun s s1 s2 hs hq h2 => ?_)
  · obtain ⟨-, h20, h10, h31, -⟩ := hs
    obtain ⟨hst1, h23, h24, hδ, hBb, hT1, hr1⟩ := hq
    exact ⟨hst1, by rw [hδ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20],
      h23, by rw [hδ 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
      by rw [hδ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31], h24, hBb, hT1⟩
  · obtain ⟨hst2, hρ2, hBb2, hT2, hr2⟩ := h2
    obtain ⟨-, -, -, hδ, -, -, hr1⟩ := hq
    refine ⟨hst2, fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_, ?_, hr1.trans hr2⟩
    · rw [hρ2 y h1 h2 h3 h4 h5 h6 h7 h8, hδ y h9 h10 h11 h12 h3]
    · exact hT2.congr c (fun q cc => by rw [m4mk_p_succ])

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
# H2 / Q3, marg `keyTab` (M4): the marking phase (loop over the prefixes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

def M4PInv (R : ℕ → ℕ) (r0 : Set ℤ) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (j : ℕ)
    (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧
  (∀ y, y ≠ 20 → y ≠ 21 → y ≠ 22 → y ≠ 27 → y ≠ 32 → y ≠ 33 → y ≠ 25 → y ≠ 26 → y ≠ 37 →
    y ≠ 23 → y ≠ 24 → y ≠ 28 → y ≠ 29 → s.ρ y = R y) ∧
  M4Tab c s (m4mk c.n W Em L j 0 0) ∧ r0 ⊆ s.r

set_option maxHeartbeats 4000000 in
theorem m4_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (R : ℕ → ℕ) (r0 : Set ℤ) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) (h10 : R 10 = W) (h31 : R 31 = 2^c.n) :
    HT lim P d (Stmt.for 20 (v 9) (m4PBody a))
      (fun s => M4PInv c mem0 live0 R r0 W Em L 0 s)
      (fun _ => (∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10)
      (fun _ s' => M4PInv c mem0 live0 R r0 W Em L c.cat s') := by
  have hcatB : c.cat ≤ B := by have := c.hum; have := c.hBs; have := c.hws
                               have : c.cat ≤ c.cat*5^c.n := Nat.le_mul_of_pos_right _ (by positivity)
                               omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 20 (v 9) c.cat (m4PBody a)
    (fun j s => M4PInv c mem0 live0 R r0 W Em L j s)
    (fun j => 300*c.n+200+((L j).length*m4Cs c.n+20))
    (fun j hj s hinv => by
      have := hinv.1.1.2.2.2.2.2.2.2.2.2.1
      exact ⟨by simp [slRok], by simp [slEv, this]⟩)
    (fun j hj => ?_)
    (le_trans (by exact_mod_cast hcatB) c.hBw)
  · refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
    · obtain ⟨h1, h2, h3, h4⟩ := hs
      refine ⟨M4St.upd c h1 20 0 (by norm_num), fun y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9 hy10 hy11 hy12 hy13 => ?_, h3, h4⟩
      simp only [Function.update_apply]; rw [if_neg hy1]; exact h2 y hy1 hy2 hy3 hy4 hy5 hy6 hy7 hy8 hy9 hy10 hy11 hy12 hy13
    · have hc : (v 9 : Expr).cost ≤ 3 := by simp [Expr.cost]
      have : ∑ j ∈ Finset.range c.cat, ((v 9 : Expr).cost+(300*c.n+200+((L j).length*m4Cs c.n+20))+7) ≤
          ∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10) :=
        Finset.sum_le_sum fun j _ => by omega
      omega
  · refine HT.mono (m4_pbody c mem0 live0 hB hI hd W Em L ptrf Mf sem j hj) (fun s hs => ?_)
      (fun s _ => le_rfl) (fun s s' hs h => ?_)
    · obtain ⟨⟨hst, hR, hT, hr0⟩, h20⟩ := hs
      exact ⟨hst, h20, by rw [hR 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h10],
        by rw [hR 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h31], hT⟩
    · obtain ⟨⟨hst, hR, hT, hr0⟩, h20⟩ := hs
      obtain ⟨hst', hρ, hT', hr'⟩ := h
      have hρ20 : s'.ρ 20 = j := by
        rw [hρ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h20
      refine ⟨hρ20, M4St.upd c hst' 20 (j+1) (by norm_num),
        fun y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 => ?_, hT', hr0.trans hr'⟩
      simp only [Function.update_apply]
      rw [if_neg h1, hρ y h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13, hR y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13]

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
# H2 / Q3, marg `keyTab` (M4): the read of one rank (decode, cell address, cell value)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4_acc_lt (π : ℕ → ℕ) (hπ : ∀ t < 5, π t < 5) (x n : ℕ) :
    h2q3m5Acc π x 5 n n < 5^n := by
  unfold h2q3m5Acc
  have := h2q3m5_sum_lt 5 n (by norm_num) (fun k => π (h2q3m5Dg x 5 (n-1-k)))
    (fun k _ => hπ _ (Nat.mod_lt _ (by norm_num)))
  exact this

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The code of rank `r`. -/
def m4Cd (n r : ℕ) : ℕ := h2q3m5Acc h2q3m5Pi r 5 n n

theorem m4Cd_lt (n r : ℕ) : m4Cd n r < 5^n :=
  m4_acc_lt _ (fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega) r n

set_option maxHeartbeats 4000000 in
theorem m4_rd (hI : M5Inst P a) (hd : d < lim.depth) (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n)
    (s : SlSt) (hst : M4St c mem0 live0 s) (h19 : s.ρ 19 = r) (h20 : s.ρ 20 = q)
    (hlive : ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) ∈ s.r) (hnn : 0 ≤ s.μ (c.kt+q*5^c.n+m4Cd c.n r)) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m4RPre a) s (360*c.n+200) (fun s3 =>
      M4St c mem0 live0 s3 ∧ s3.ρ 21 = m4Cd c.n r ∧ s3.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r ∧
      s3.ρ 36 = (s.μ (c.kt+q*5^c.n+m4Cd c.n r)).toNat ∧
      (∀ y, y ≠ 21 → y ≠ 27 → y ≠ 35 → y ≠ 36 → s3.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s3.μ z = s.μ z) ∧ s.r ⊆ s3.r) := by
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl0⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hB := c.hBs
  have hsp0 := c.en_sp
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hword : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have hPi : ∀ t < 5, h2q3m5Pi t < 5 := fun t ht => by unfold h2q3m5Pi; split_ifs <;> omega
  have hcl := m4Cd_lt c.n r
  have hum := c.hum
  have hcell : q*5^c.n+m4Cd c.n r < c.cat*5^c.n := by
    have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
    linarith only [this, hcl]
  unfold m4RPre
  refine smOkQT_cons _ (T1 := c.n*360+100) (T2 := 100) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_dec (a := a) hI.dec [v 19, k 5, v 4, v 3, v 15, v 12] 21 s r 5 c.n c.ws c.ltr c.pm5
      (by simp [slEv, h19, r4, r3, r15, r12])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok] <;> omega)
      hd c.hS (by norm_num) hr hword (by omega) (fun k hk => tw5 k hk) (Or.inl (by omega)) (by omega)
      (fun t ht => ⟨h2q3m5Pi t, (tpm t ht).1, hPi t ht, (tpm t ht).2⟩) (Or.inl (by omega)) (by omega)
  · simp [Sm.cost, Expr.cost, m5E_Tdec, slEv, h19, r4] <;> omega
  have ρ1 : s1.ρ = Function.update s.ρ 21 (m4Cd c.n r) := by
    rw [e1]; simp only [Sm.step, m5E_Odec]
    simp [slEv, h19, r4, r3, r15, r12, m4Cd]
    congr 1
    refine m5_acc_congr _ _ r 5 c.n c.n (by norm_num) (fun t ht => ?_)
    rw [tpm t ht |>.1]; simp
  have μ1 : s1.μ = m5DecMem s.μ r 5 c.n c.ltr := by
    rw [e1]; simp [Sm.step, m5E_Mdec, slEv, h19, r4, r3, r15, r12]
  have rr1 : s1.r = s.r ∪ m3cells c.ltr (3*c.n) := by
    rw [e1]; simp [Sm.step, m5E_Rdec, slEv, h19, r4, r3, r15, r12]
  have hμo : ∀ z, (z < c.ltr ∨ c.ltr+3*c.n ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5DecMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have hc21 : s1.ρ 21 = m4Cd c.n r := by rw [ρ1]; simp
  have hc20 : s1.ρ 20 = q := by rw [ρ1, Function.update_of_ne (by norm_num)]; exact h20
  have hcA : slEv s1.ρ ((v 2 +' (v 20 *' v 18)) +' v 21) = c.kt+q*5^c.n+m4Cd c.n r := by
    simp [slEv, ρ1, Function.update_apply, r2, r18, h20]
  have hcl2 : c.kt+q*5^c.n+m4Cd c.n r < c.kt+c.cat*5^c.n := by omega
  have hcμ : s1.μ (c.kt+q*5^c.n+m4Cd c.n r) = s.μ (c.kt+q*5^c.n+m4Cd c.n r) :=
    hμo _ (Or.inl (by omega))
  refine smOkQT_cons _ (T1 := 50) (T2 := 50) ?_ ?_ (fun s2 e2 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, r2, r18, h20]
    and_intros <;> simp <;> omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s1.ρ 35 (c.kt+q*5^c.n+m4Cd c.n r) := by
    rw [e2]; simp only [Sm.step]; rw [hcA]
  have μ2 : s2.μ = s1.μ := by rw [e2]; rfl
  have rr2 : s2.r = s1.r := by rw [e2]; rfl
  have hc35 : s2.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r := by rw [ρ2]; simp
  refine smOkQT_cons _ (T1 := 50) (T2 := 0) ?_ ?_ (fun s3 e3 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, hc35]
    refine ⟨?_, ?_, ?_, ?_⟩
    · trivial
    · omega
    · rw [rr2, rr1]; exact Or.inl hlive
    · rw [μ2, hcμ]; exact hnn
  · simp [Sm.cost, Expr.cost]
  · have ρ3 : s3.ρ = Function.update s2.ρ 36 (s.μ (c.kt+q*5^c.n+m4Cd c.n r)).toNat := by
      rw [e3]; simp [Sm.step, slEv, hc35, μ2, hcμ]
    have μ3 : s3.μ = s1.μ := by rw [e3]; simp [Sm.step, μ2]
    have rr3 : s3.r = s1.r := by rw [e3]; simp [Sm.step, rr2]
    have hρ3 : ∀ y, y ≠ 21 → y ≠ 27 → y ≠ 35 → y ≠ 36 → s3.ρ y = s.ρ y := fun y h1 _ h3 h4 => by
      rw [ρ3, ρ2, ρ1]; simp [Function.update_apply, h1, h3, h4]
    refine ⟨M4St.frame c hst0 c.ltr le_rfl (fun z hz hz2 => ?_) (by rw [rr3]; exact hr1)
      (fun y hy => hρ3 y (by omega) (by omega) (by omega) (by omega)), ?_, ?_, ?_, hρ3,
      fun z hz => by rw [μ3]; exact hμo z hz, by rw [rr3]; exact hr1⟩
    · rw [μ3]; exact hμo z (by omega)
    · rw [ρ3]; simp [Function.update_apply, ρ2, ρ1]
    · rw [ρ3]; simp [Function.update_apply, ρ2]
    · rw [ρ3]; simp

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
# H2 / Q3, marg `keyTab` (M4): the invariant of the rank walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem m4_addr_inj (N q q' x x' : ℕ) (hx : x < N) (hx' : x' < N) (h : q*N+x = q'*N+x') :
    q = q' ∧ x = x' := by
  have h0 : 0 < N := by omega
  have e1 : (q*N+x)/N = q := by rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hx, add_zero]
  have e2 : (q'*N+x')/N = q' := by rw [Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt hx', add_zero]
  have hq : q = q' := by rw [← e1, ← e2, h]
  subst hq; exact ⟨rfl, by omega⟩

section

variable {lim : Limits} {B : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- The facts on the marks, the row counts and the offsets. -/
structure M4RkH (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) : Prop where
  inj : ∀ r r', r < 5^c.n → r' < 5^c.n → m4Cd c.n r = m4Cd c.n r' → r = r'
  rsucc : ∀ q r, r < 5^c.n → row q (r+1) = row q r + (by classical exact if tb q (m4Cd c.n r) then 1 else 0)
  rle : ∀ q r, row q r ≤ r
  osucc : ∀ q, off (q+1) = off q + row q (5^c.n)
  o0 : off 0 = 0
  rz : ∀ q, row q 0 = 0

theorem M4RkH.off_le {tb row off} (h : M4RkH c tb row off) (q : ℕ) : off q ≤ q*5^c.n := by
  induction q with
  | zero => simp [h.o0]
  | succ q ih => rw [h.osucc, Nat.succ_mul]; have := h.rle q (5^c.n); omega

open Classical in
/-- The final value of the cell of rank `r` in row `q`. -/
def m4fv (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (q r : ℕ) : ℤ :=
  if tb q (m4Cd c.n r) then ((off q + row q r : ℕ) : ℤ) else -1

open Classical in
/-- The cells before rank `r` of row `q`. -/
def M4RkCells (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (q r : ℕ) (s : SlSt) : Prop :=
  ∀ q' < c.cat, ∀ r' < 5^c.n,
    s.μ (c.kt+q'*5^c.n+m4Cd c.n r') = (if q' < q ∨ (q' = q ∧ r' < r) then m4fv c tb row off q' r'
      else if tb q' (m4Cd c.n r') then 1 else 0) ∧ ((c.kt+q'*5^c.n+m4Cd c.n r' : ℕ) : ℤ) ∈ s.r

def M4RkInv (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ) (q r : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 20 = q ∧ s.ρ 34 = off q + row q r ∧ r0 ⊆ s.r ∧
  M4RkCells c tb row off q r s

theorem M4RkCells.step {tb row off} (h : M4RkH c tb row off) {q r : ℕ} (hq : q < c.cat) (hr : r < 5^c.n)
    {s s' : SlSt} (hs : M4RkCells c tb row off q r s)
    (hμ : s'.μ = Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) (m4fv c tb row off q r))
    (hrr : s'.r = insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r) :
    M4RkCells c tb row off q (r+1) s' := by
  classical
  intro q' hq' r' hr'
  obtain ⟨a1, a2⟩ := hs q' hq' r' hr'
  rw [hμ, hrr]
  simp only [Function.update_apply]
  by_cases hs' : q' = q ∧ r' = r
  · obtain ⟨rfl, rfl⟩ := hs'
    rw [if_pos rfl]
    refine ⟨?_, Set.mem_insert _ _⟩
    rw [if_pos (Or.inr ⟨rfl, by omega⟩)]
  · have hne : c.kt+q'*5^c.n+m4Cd c.n r' ≠ c.kt+q*5^c.n+m4Cd c.n r := by
      intro e
      obtain ⟨e1, e2⟩ := m4_addr_inj (5^c.n) q' q (m4Cd c.n r') (m4Cd c.n r) (m4Cd_lt _ _) (m4Cd_lt _ _) (by omega)
      exact hs' ⟨e1, h.inj _ _ hr' hr e2⟩
    rw [if_neg hne]
    refine ⟨?_, Set.mem_insert_of_mem _ a2⟩
    rw [a1]
    have : (q' < q ∨ (q' = q ∧ r' < r+1)) ↔ (q' < q ∨ (q' = q ∧ r' < r)) := by
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by
            rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | h3
            · exact h3
            · exact absurd ⟨h1, h3⟩ hs'⟩
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨h1, by omega⟩
    simp only [this]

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
# H2 / Q3, marg `keyTab` (M4): one rank of the walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
  (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ)

open Classical in
/-- After the read: the cell address and value are in registers. -/
def M4RMid (q r : ℕ) (s1 : SlSt) : Prop :=
  M4RkInv c mem0 live0 tb row off r0 q r s1 ∧ s1.ρ 19 = r ∧
  s1.ρ 35 = c.kt+q*5^c.n+m4Cd c.n r ∧ s1.ρ 36 = (if tb q (m4Cd c.n r) then 1 else 0)

theorem m4_cell_lt (q x : ℕ) (hq : q < c.cat) (hx : x < 5^c.n) : q*5^c.n+x < c.cat*5^c.n := by
  have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
  nlinarith

theorem m4_hb (tb : ℕ → ℕ → Prop) (q r : ℕ) (s : SlSt)
    (h36 : s.ρ 36 = (by classical exact if tb q (m4Cd c.n r) then 1 else 0)) :
    (Cn.eq (v 36) (k 1)).b s.ρ = true ↔ tb q (m4Cd c.n r) := by
  classical
  simp only [Cn.b, Cn.eq, slEv, h36]
  by_cases ht : tb q (m4Cd c.n r) <;> simp [ht]

theorem m4_cnt_le (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    off q + row q r < c.cat*5^c.n := by
  have h1 := h.off_le c q; have h2 := h.rle q r
  have : (q+1)*5^c.n ≤ c.cat*5^c.n := Nat.mul_le_mul_right _ hq
  nlinarith

set_option maxHeartbeats 4000000 in
theorem m4_rdq (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    HT lim P d (smStmt (m4RPre a)) (fun s => M4RkInv c mem0 live0 tb row off r0 q r s ∧ s.ρ 19 = r)
      (fun _ => 360*c.n+200) (fun _ s1 => M4RMid c mem0 live0 tb row off r0 q r s1) := by
  classical
  refine HT.smQT (m5E a) hB _ _ _ _ (fun s hs => ?_)
  obtain ⟨⟨hst, h20, h34, hr0, hcells⟩, h19⟩ := hs
  obtain ⟨hc1, hc2⟩ := hcells q hq r hr
  have hnn : 0 ≤ s.μ (c.kt+q*5^c.n+m4Cd c.n r) := by
    rw [hc1, if_neg (by simp)]; split_ifs <;> simp
  refine smOkQT_mono (m4_rd c mem0 live0 hI hd q r hq hr s hst h19 h20 hc2 hnn) ?_
  rintro s1 ⟨hst1, h21, h35, h36, hρ, hμ, hrr⟩
  have hws := c.hws; have hum := c.hum
  have hcl := m4Cd_lt c.n r
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine ⟨⟨hst1, by rw [hρ 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h20,
    by rw [hρ 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h34, hr0.trans hrr, ?_⟩,
    by rw [hρ 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h19, h35, ?_⟩
  · intro q' hq' r' hr'
    obtain ⟨b1, b2⟩ := hcells q' hq' r' hr'
    have := m4_cell_lt c q' (m4Cd c.n r') hq' (m4Cd_lt _ _)
    rw [hμ _ (Or.inl (by omega))]
    exact ⟨b1, hrr b2⟩
  · rw [h36, hc1, if_neg (by simp)]; split_ifs <;> simp

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rtrue (hB : (B : ℤ) ≤ lim.word) (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat)
    (hr : r < 5^c.n) :
    HT lim P d (smStmt [.st (v 35) (v 34), .set 34 (v 34 +' k 1)])
      (fun s => M4RMid c mem0 live0 tb row off r0 q r s ∧ (Cn.eq (v 36) (k 1)).b s.ρ = true)
      (fun _ => 60) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine HT.smQT (m5E 0) hB _ _ 60 _ ?_
  rintro s ⟨⟨⟨hst, h20, h34, hr0, hcells⟩, h19, h35, h36⟩, hbt⟩
  have htb := (m4_hb c tb q r s h36).mp hbt
  have hst0 := hst
  have hcnt := m4_cnt_le c tb row off h q r hq hr
  have hcl := m4_cell_lt c q _ hq (m4Cd_lt c.n r)
  have hrs := h.rsucc q r hr
  rw [if_pos htb] at hrs
  refine smOkQT_cons _ (T1 := 30) (T2 := 30) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h35, h34]
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) ((off q + row q r : ℕ) : ℤ),
      insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r⟩ := by
    rw [e1]; simp [Sm.step, slEv, h35, h34]
  refine smOkQT_cons _ (T1 := 30) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · rw [es]; simp only [Sm.ok, slRok, slEv, h34]; and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have ρ2 : s2.ρ = Function.update s.ρ 34 (off q + row q r + 1) := by
    rw [e2, es]; simp [Sm.step, slEv, h34]
  have μ2 : s2.μ = Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) ((off q + row q r : ℕ) : ℤ) := by
    rw [e2, es]; rfl
  have rr2 : s2.r = insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r := by rw [e2, es]; rfl
  have hfv : m4fv c tb row off q r = ((off q + row q r : ℕ) : ℤ) := by unfold m4fv; rw [if_pos htb]
  refine ⟨by rw [ρ2]; simp [h19], ?_, ?_, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [rr2]; exact Set.subset_insert _ _)
      (fun y hy => by rw [ρ2]; simp [Function.update_apply]; omega)
    rw [μ2]; simp only [Function.update_apply]; rw [if_neg]; omega
  · rw [ρ2]; simp [h20]
  · rw [ρ2, hrs]; simp; omega
  · rw [rr2]; exact hr0.trans (Set.subset_insert _ _)
  · refine M4RkCells.step c h hq hr hcells (by rw [μ2, hfv]) rr2

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rfalse (hB : (B : ℤ) ≤ lim.word) (h : M4RkH c tb row off) (q r : ℕ) (hq : q < c.cat)
    (hr : r < 5^c.n) :
    HT lim P d (smStmt [.stm1 (v 35) (k 0)])
      (fun s => M4RMid c mem0 live0 tb row off r0 q r s ∧ (Cn.eq (v 36) (k 1)).b s.ρ = false)
      (fun _ => 60) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hws := c.hws; have hum := c.hum; have hBs := c.hBs
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  refine HT.smQT (m5E 0) hB _ _ 60 _ ?_
  rintro s ⟨⟨⟨hst, h20, h34, hr0, hcells⟩, h19, h35, h36⟩, hbt⟩
  have htb : ¬ tb q (m4Cd c.n r) := fun ht => by
    have := (m4_hb c tb q r s h36).mpr ht; rw [hbt] at this; exact absurd this (by simp)
  have hst0 := hst
  have hcl := m4_cell_lt c q _ hq (m4Cd_lt c.n r)
  have hrs := h.rsucc q r hr
  rw [if_neg htb] at hrs
  refine smOkQT_cons _ (T1 := 50) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h35]
    and_intros <;> first | trivial | omega
  · simp [Sm.cost, Expr.cost]
  have es : s1 = ⟨s.ρ, Function.update s.μ (c.kt+q*5^c.n+m4Cd c.n r) (-1),
      insert ((c.kt+q*5^c.n+m4Cd c.n r : ℕ) : ℤ) s.r⟩ := by
    rw [e1]; simp [Sm.step, slEv, h35]
  have hfv : m4fv c tb row off q r = -1 := by unfold m4fv; rw [if_neg htb]
  refine ⟨by rw [es]; exact h19, ?_, ?_, ?_, ?_, ?_⟩
  · refine M4St.frame c hst0 c.ltr le_rfl (fun z hz _ => ?_) (by rw [es]; exact Set.subset_insert _ _)
      (fun y hy => by rw [es])
    rw [es]; simp only [Function.update_apply]; rw [if_neg]; omega
  · rw [es]; exact h20
  · rw [es, h34, hrs]; simp
  · rw [es]; exact hr0.trans (Set.subset_insert _ _)
  · exact M4RkCells.step c h hq hr hcells (by rw [es, hfv]) (by rw [es])

open Classical in
set_option maxHeartbeats 4000000 in
theorem m4_rbody (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off)
    (q r : ℕ) (hq : q < c.cat) (hr : r < 5^c.n) :
    HT lim P d (m4RBody a) (fun s => M4RkInv c mem0 live0 tb row off r0 q r s ∧ s.ρ 19 = r)
      (fun _ => 360*c.n+400) (fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s') := by
  have hT1 := m4_rtrue (P := P) (d := d) c mem0 live0 tb row off r0 hB h q r hq hr
  have hT2 := m4_rfalse (P := P) (d := d) c mem0 live0 tb row off r0 hB h q r hq hr
  refine HT.seq (m4_rdq c mem0 live0 tb row off r0 hB hI hd q r hq hr)
    (HT.ite (B := B) hB (Cn.eq (v 36) (k 1)) (pre := fun s => M4RMid c mem0 live0 tb row off r0 q r s)
      (T := fun _ => 60) (post := fun _ s' => s'.ρ 19 = r ∧ M4RkInv c mem0 live0 tb row off r0 q (r+1) s')
      (fun s hs => ?_) hT1 hT2) (fun s hs => hs) (fun s s1 _ h1 => h1) (fun s _ => by omega)
    (fun s s1 _ _ => ?_) (fun s s1 s2 _ _ h2 => h2)
  · have h36 := hs.2.2.2
    have : s.ρ 36 ≤ 1 := by rw [h36]; split_ifs <;> simp
    have hB1 : 2 ≤ B := by have := c.hnB; omega
    simp only [Cn.ok, slRok, slEv]
    and_intros <;> first | trivial | omega
  · have : (Cn.eq (v 36) (k 1)).cost ≤ 10 := by simp [Cn.cost, Expr.cost]
    show _ + 1 + 60 ≤ _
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
# H2 / Q3, marg `keyTab` (M4): the rank loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
  (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (r0 : Set ℤ)

theorem M4RkInv.upd {q r : ℕ} {s : SlSt} (h : M4RkInv c mem0 live0 tb row off r0 q r s) (y v : ℕ)
    (hy : 19 ≤ y) (hy20 : y ≠ 20) (hy34 : y ≠ 34) :
    M4RkInv c mem0 live0 tb row off r0 q r ⟨Function.update s.ρ y v, s.μ, s.r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨M4St.upd c h1 y v hy, ?_, ?_, h4, h5⟩
  · show Function.update s.ρ y v 20 = q
    rw [Function.update_of_ne (Ne.symm hy20)]; exact h2
  · show Function.update s.ρ y v 34 = _
    rw [Function.update_of_ne (Ne.symm hy34)]; exact h3

theorem M4RkInv.next (h : M4RkH c tb row off) {q : ℕ} {s : SlSt}
    (hs : M4RkInv c mem0 live0 tb row off r0 q (5^c.n) s) :
    M4RkInv c mem0 live0 tb row off r0 (q+1) 0 ⟨Function.update s.ρ 20 (q+1), s.μ, s.r⟩ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨M4St.upd c h1 20 (q+1) (by norm_num), by simp, ?_, h4, ?_⟩
  · show Function.update s.ρ 20 (q+1) 34 = _
    rw [Function.update_of_ne (by norm_num), h3, h.osucc, h.rz]; simp
  · intro q' hq' r' hr'
    have := h5 q' hq' r' hr'
    have e : (q' < q ∨ (q' = q ∧ r' < 5^c.n)) ↔ (q' < q+1 ∨ (q' = q+1 ∧ r' < 0)) := by omega
    simp only [e] at this
    exact this

set_option maxHeartbeats 4000000 in
theorem m4_rinner (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off)
    (q : ℕ) (hq : q < c.cat) :
    HT lim P d (Stmt.for 19 (v 18) (m4RBody a)) (fun s => M4RkInv c mem0 live0 tb row off r0 q 0 s)
      (fun _ => 5^c.n*(360*c.n+420)+20)
      (fun _ s' => M4RkInv c mem0 live0 tb row off r0 q (5^c.n) s') := by
  have hB5 := c.h5B; have hBs := c.hBs
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 19 (v 18) (5^c.n) (m4RBody a)
    (fun j s => M4RkInv c mem0 live0 tb row off r0 q j s) (fun _ => 360*c.n+400)
    (fun j hj s hinv => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, this⟩ := hinv.1.1
      exact ⟨by simp [slRok, this], by simp [slEv, this]⟩)
    (fun j hj => m4_rbody c mem0 live0 tb row off r0 hB hI hd h q j hq hj)
    (le_trans (by exact_mod_cast hB5) c.hBw)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
  · exact hs.upd c mem0 live0 tb row off r0 19 0 le_rfl (by norm_num) (by norm_num)
  · have hc : (v 18 : Expr).cost ≤ 3 := by simp [Expr.cost]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize 5^c.n = N at *
    nlinarith [Nat.mul_le_mul_left N hc]

set_option maxHeartbeats 4000000 in
theorem m4_router (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth) (h : M4RkH c tb row off) :
    HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)))
      (fun s => M4St c mem0 live0 s ∧ s.ρ 34 = off 0 + row 0 0 ∧ r0 ⊆ s.r ∧ M4RkCells c tb row off 0 0 s)
      (fun _ => c.cat*(5^c.n*(360*c.n+420)+40)+20)
      (fun _ s' => M4RkInv c mem0 live0 tb row off r0 c.cat 0 s') := by
  have hBs := c.hBs; have hws := c.hws; have hum := c.hum
  have hcB : c.cat ≤ B := by
    have : c.cat ≤ c.cat*5^c.n := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 20 (v 9) c.cat (Stmt.for 19 (v 18) (m4RBody a))
    (fun j s => M4RkInv c mem0 live0 tb row off r0 j 0 s) (fun _ => 5^c.n*(360*c.n+420)+30)
    (fun j hj s hinv => by
      obtain ⟨-, -, -, -, -, -, -, -, -, this, -, -, -, -, -, -, -, -⟩ := hinv.1.1
      exact ⟨by simp [slRok, this], by simp [slEv, this]⟩)
    (fun j hj => by
      refine HT.mono (m4_rinner c mem0 live0 tb row off r0 hB hI hd h j hj) (fun s hs => hs.1)
        (fun s _ => by omega) (fun s s' hs hq => ⟨hq.2.1, hq.next c mem0 live0 tb row off r0 h⟩))
    (le_trans (by exact_mod_cast hcB) c.hBw)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => h.2)
  · obtain ⟨a1, a3, a4, a5⟩ := hs
    refine ⟨M4St.upd c a1 20 0 (by norm_num), by simp, ?_, a4, a5⟩
    show Function.update s.ρ 20 0 34 = _
    rw [Function.update_of_ne (by norm_num)]; exact a3
  · have hc : (v 9 : Expr).cost ≤ 3 := by simp [Expr.cost]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
    generalize c.cat = N at *
    nlinarith [Nat.mul_le_mul_left N hc]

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
# H2 / Q3, marg `keyTab` (M4): the setup block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

end


section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupR (E : SmEnv) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.sb) (h2 : s.ρ 2 = c.kt) (h3 : s.ρ 3 = c.ws)
    (hv : ∀ k < 6, s.μ (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ s.r) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5SR s 300 (fun s' =>
      s'.ρ 0 = c.u ∧ s'.ρ 1 = c.sb ∧ s'.ρ 2 = c.kt ∧ s'.ρ 3 = c.ws ∧ s'.ρ 4 = c.n ∧ s'.ρ 5 = c.h ∧
      s'.ρ 6 = c.L ∧ s'.ρ 7 = c.j ∧ s'.ρ 8 = c.catJ ∧ s'.ρ 9 = c.cat ∧ s'.ρ 11 = c.pw2 ∧
      s'.ρ 12 = c.pm5 ∧ s'.ρ 13 = c.i5 ∧ s'.ρ 14 = c.i2 ∧ s'.ρ 15 = c.ltr ∧ s'.ρ 16 = c.ba ∧
      s'.ρ 17 = c.bb ∧ (∀ y, (y < 4 ∨ 18 ≤ y) → s'.ρ y = s.ρ y) ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws
  have hBs := c.hBs; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have el : c.ltr = c.ws+2*c.n+14 := rfl
  have eb : c.ba = c.ws+5*c.n+14 := rfl
  have ebb : c.bb = c.ws+8*c.n+14 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5SR
  have hvk : ∀ k < 6, (s.μ (c.u+k)).toNat = [c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 := fun k hk => by
    rw [(hv k hk).1]; simp
  have hv0 := hv 0 (by norm_num); have hv1 := hv 1 (by norm_num); have hv2 := hv 2 (by norm_num)
  have hv3 := hv 3 (by norm_num); have hv4 := hv 4 (by norm_num); have hv5 := hv 5 (by norm_num)
  simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, Nat.add_zero] at hv0 hv1 hv2 hv3 hv4 hv5
  have hm0 := hv0.2; have hm1 := hv1.2; have hm2 := hv2.2; have hm3 := hv3.2; have hm4 := hv4.2
  have hm5 := hv5.2
  push_cast at hm0 hm1 hm2 hm3 hm4 hm5
  have e0 : s.μ c.u = (c.n : ℤ) := hv0.1
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, h0, h3]
    simp (config := {decide := true}) [e0, hv0, hv1, hv2, hv3, hv4, hv5]
    and_intros <;> try omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, e0]
    simp (config := {decide := true}) [hv1, hv2, hv3, hv4, hv5, ep, epm, ei5, ei2, el, eb, ebb]
    refine ⟨by omega, by omega, fun y hy => ?_⟩
    rcases hy with hy | hy <;> simp only [show y ≠ 17 by omega, show y ≠ 16 by omega, show y ≠ 15 by omega, show y ≠ 14 by omega, show y ≠ 13 by omega, show y ≠ 12 by omega, show y ≠ 11 by omega, show y ≠ 9 by omega, show y ≠ 8 by omega, show y ≠ 7 by omega, show y ≠ 6 by omega, show y ≠ 5 by omega, show y ≠ 4 by omega, if_false]

end

/-! The second part of the setup: the small tables. -/

section

variable {lim : Limits} {P : Program} {d B : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupT (E : SmEnv) (s : SlSt)
    (h12 : s.ρ 12 = c.pm5) (h13 : s.ρ 13 = c.i5) (h14 : s.ρ 14 = c.i2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) E m5ST s 200 (fun s' =>
      s'.ρ = s.ρ ∧ (∀ t < 5, s'.μ (c.pm5+t) = ((h2q3m5Pi t : ℕ) : ℤ) ∧ ((c.pm5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 5, s'.μ (c.i5+t) = ((t : ℕ) : ℤ) ∧ ((c.i5+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ t < 2, s'.μ (c.i2+t) = ((t : ℕ) : ℤ) ∧ ((c.i2+t : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ z, (z < c.pm5 ∨ c.i2+2 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hBs := c.hBs; have hsp0 := c.en_sp
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  unfold m5ST
  refine ⟨?_, ?_, ?_⟩
  · simp only [smOk, Sm.ok, Sm.step, slEv, slRok, h12, h13, h14, Function.update_apply]
    simp (config := {decide := true}) []
    and_intros <;> omega
  · simp [smCost, Sm.cost, Expr.cost]
  · simp only [smRun, Sm.step, slEv, h12, h13, h14]
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht; interval_cases t <;> simp [Function.update_apply, h2q3m5Pi] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro t ht; interval_cases t <;> simp [Function.update_apply] <;> omega
    · intro z hz
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega
    · intro x hx; simp [hx]

end

/-! The third part of the setup: the power tables, `5^n`, the sum. -/

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B)

set_option maxHeartbeats 4000000 in
theorem m4_setupP (hI : M5Inst P a) (hd : d < lim.depth) (s : SlSt)
    (h3 : s.ρ 3 = c.ws) (h4 : s.ρ 4 = c.n) (h11 : s.ρ 11 = c.pw2) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SP a) s (160*c.n+400) (fun s' =>
      (∀ k ≤ c.n, s'.μ (c.ws+k) = ((5^k : ℕ) : ℤ) ∧ ((c.ws+k : ℕ) : ℤ) ∈ s'.r) ∧
      (∀ k ≤ c.n, s'.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) ∧ ((c.pw2+k : ℕ) : ℤ) ∈ s'.r) ∧
      s'.ρ 18 = 5^c.n ∧ s'.ρ 10 = 0 ∧ (∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s'.ρ y = s.ρ y) ∧
      (∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s'.μ z = s.μ z) ∧ s.r ⊆ s'.r) := by
  have hws := c.hws; have hnB := c.hnB; have h5B := c.h5B; have hBs := c.hBs
  have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hnle : c.n ≤ B := by
    have := Nat.le_mul_of_pos_right c.n (show 0 < c.L+3 by omega); omega
  have h5W : ((5^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5B) c.hBw
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  have h2W : ((2^c.n : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2n) h5W
  unfold m5SP
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)) ?_ ?_
    (fun s1 e1 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 5, v 4, v 3] 27 s 5 c.n c.ws
      (by simp [slEv, h4, h3]) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h3, h4] <;> omega) hd c.hS (by norm_num) (by omega) h5W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4]; omega
  obtain ⟨v1, ρ1⟩ : ∃ v, s1.ρ = Function.update s.ρ 27 v := ⟨_, by rw [e1]; rfl⟩
  have μ1 : s1.μ = m5PwMem s.μ 5 c.n c.ws := by
    rw [e1]; simp [Sm.step, m5E_Mpw, slEv, h4, h3]
  have rr1 : s1.r = s.r ∪ m3cells c.ws (c.n+1) := by
    rw [e1]; simp [Sm.step, m5E_Rpw, slEv, h4, h3]
  have hμ1v : ∀ k ≤ c.n, s1.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ1]; exact m5PwMem_val hk
  have hμ1o : ∀ z, (z < c.ws ∨ c.ws+c.n+1 ≤ z) → s1.μ z = s.μ z := fun z hz => by
    rw [μ1]; exact m5PwMem_out hz
  have hr1 : s.r ⊆ s1.r := by rw [rr1]; exact Set.subset_union_left
  have h11' : s1.ρ 11 = c.pw2 := by rw [ρ1]; simp [Function.update_apply, h11]
  have h4' : s1.ρ 4 = c.n := by rw [ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 40*c.n+100) (T2 := 160*c.n+400-(40*c.n+100)-(40*c.n+100)) ?_ ?_
    (fun s2 e2 => ?_) (by omega)
  · refine m5_ok_pw (a := a) hI.pw [k 2, v 4, v 11] 27 s1 2 c.n c.pw2
      (by simp [slEv, h4', h11']) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;>
        simp [slRok, h11', h4'] <;> omega) hd c.hS (by norm_num) (by omega) h2W
  · simp [Sm.cost, Expr.cost, m5E, slEv, h4']; omega
  obtain ⟨v2, ρ2⟩ : ∃ v, s2.ρ = Function.update s1.ρ 27 v := ⟨_, by rw [e2]; rfl⟩
  have μ2 : s2.μ = m5PwMem s1.μ 2 c.n c.pw2 := by
    rw [e2]; simp [Sm.step, m5E_Mpw, slEv, h4', h11']
  have rr2 : s2.r = s1.r ∪ m3cells c.pw2 (c.n+1) := by
    rw [e2]; simp [Sm.step, m5E_Rpw, slEv, h4', h11']
  have hμ2o1 : ∀ k ≤ c.n, s2.μ (c.ws+k) = ((5^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2, m5PwMem_out (Or.inl (by omega))]; exact hμ1v k hk
  have hμ2v : ∀ k ≤ c.n, s2.μ (c.pw2+k) = ((2^k : ℕ) : ℤ) := fun k hk => by
    rw [μ2]; exact m5PwMem_val hk
  have hμ2o : ∀ z, (z < c.ws ∨ c.pw2+c.n+1 ≤ z) → s2.μ z = s.μ z := fun z hz => by
    rw [μ2, m5PwMem_out (by omega : z < c.pw2 ∨ c.pw2+c.n+1 ≤ z)]; exact hμ1o z (by omega)
  have hr2 : s.r ⊆ s2.r := by rw [rr2]; exact hr1.trans Set.subset_union_left
  have hc1 : ∀ k ≤ c.n, ((c.ws+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2, rr1]; exact Or.inl (Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩))
  have hc2 : ∀ k ≤ c.n, ((c.pw2+k : ℕ) : ℤ) ∈ s2.r := fun k hk => by
    rw [rr2]; exact Or.inr (m3cells_mem.mpr ⟨by omega, by omega⟩)
  have h3' : s2.ρ 3 = c.ws := by
    rw [ρ2, ρ1]; simp [Function.update_apply, h3]
  have h4'' : s2.ρ 4 = c.n := by rw [ρ2, ρ1]; simp [Function.update_apply, h4]
  refine smOkQT_cons _ (T1 := 10) (T2 := 10) ?_ ?_ (fun s3 e3 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, h3', h4'']
    and_intros
    all_goals try omega
    all_goals first | trivial | (have := hc1 c.n le_rfl; simpa using this) | (rw [hμ2o1 c.n le_rfl]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ3 : s3.ρ = Function.update s2.ρ 18 (5^c.n) := by
    rw [e3]; simp only [Sm.step, slEv, h3', h4'']
    rw [hμ2o1 c.n le_rfl, Int.toNat_natCast]
  have μ3 : s3.μ = s2.μ := by rw [e3]; rfl
  have rr3 : s3.r = s2.r := by rw [e3]; rfl
  refine smOkQT_cons _ (T1 := 10) (T2 := 0) ?_ ?_ (fun s4 e4 => smOkQT_nil _ ?_) (by omega)
  · simp [Sm.ok, slRok, slEv]
  · simp [Sm.cost, Expr.cost]
  have ρ4 : s4.ρ = Function.update s3.ρ 10 0 := by rw [e4]; simp [Sm.step, slEv]
  have μ4 : s4.μ = s2.μ := by rw [e4]; exact μ3
  have rr4 : s4.r = s2.r := by rw [e4]; exact rr3
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, ?_, fun y h18 h10 h27 => ?_, fun z hz => ?_, ?_⟩
  · rw [μ4, rr4]; exact ⟨hμ2o1 k hk, hc1 k hk⟩
  · rw [μ4, rr4]; exact ⟨hμ2v k hk, hc2 k hk⟩
  · rw [ρ4, ρ3]; simp [Function.update_apply]
  · rw [ρ4]; simp
  · rw [ρ4, ρ3, ρ2, ρ1]; simp [Function.update_apply, h18, h10, h27]
  · rw [μ4]; exact hμ2o z hz
  · rw [rr4]; exact hr2

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B)


set_option maxHeartbeats 4000000 in
theorem m4_setup (hI : M5Inst P a) (hd : d < lim.depth) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (s : SlSt)
    (h0 : s.ρ 0 = c.u) (h1 : s.ρ 1 = c.sb) (h2 : s.ρ 2 = c.kt) (h3 : s.ρ 3 = c.ws)
    (hμ : s.μ = mem0) (hr : s.r = live0)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    smOkQT (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5Setup a) s (160*c.n+900) (fun s' =>
      M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) := by
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  rw [m5Setup_eq]
  have := smOkQT_append (lim := lim) (P := P) (d := d) (B := B) (m5E a) (m5SR ++ m5ST) (m5SP a) s
    500 (160*c.n+400) (fun s' => M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) ?_
  · simpa [show 500 + (160*c.n+400) = 160*c.n+900 by omega] using this
  subst hμ hr
  have hR := m4_setupR (P := P) (d := d) c (m5E a) s.μ s.r s h0 h1 h2 h3 hv
  refine smOkQT_append _ _ _ s 300 200 _ (smOkQT_mono hR (fun s1 hq => ?_))
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q11, q12, q13, q14, q15, q16, q17, qρ, qμ, qr⟩ := hq
  refine smOkQT_mono (m4_setupT (P := P) (d := d) c (m5E a) s1 q12 q13 q14) (fun s2 qt => ?_)
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := qt
  have h3' : s2.ρ 3 = c.ws := by rw [t1]; exact q3
  have h4' : s2.ρ 4 = c.n := by rw [t1]; exact q4
  have h11' : s2.ρ 11 = c.pw2 := by rw [t1]; exact q11
  refine smOkQT_mono (m4_setupP (P := P) (d := d) c hI hd s2 h3' h4' h11') (fun s3 qp => ?_)
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := qp
  have hws := c.hws; have hsp0 := c.en_sp
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have epm : c.pm5 = c.ws+2*c.n+2 := rfl
  have ei5 : c.i5 = c.ws+2*c.n+7 := rfl
  have ei2 : c.i2 = c.ws+2*c.n+12 := rfl
  have een : c.en = c.ws+11*c.n+14 := rfl
  have hρ : ∀ y, y ≠ 18 → y ≠ 10 → y ≠ 27 → s3.ρ y = s1.ρ y := fun y a b c' => by
    rw [p5 y a b c', t1]
  have hr3 : s.r ⊆ s3.r := (qr.symm ▸ subset_rfl : s.r ⊆ s1.r).trans (t6.trans p7)
  have hr1 : s1.r = s.r := qr
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨p1, p2, ?_, ?_, ?_⟩, ?_, hr3⟩, p4, by rw [hρ 20 (by omega) (by omega) (by omega), qρ 20 (Or.inr (by omega))]⟩
  · rw [hρ 0 (by omega) (by omega) (by omega)]; exact q0
  · rw [hρ 1 (by omega) (by omega) (by omega)]; exact q1
  · rw [hρ 2 (by omega) (by omega) (by omega)]; exact q2
  · rw [hρ 3 (by omega) (by omega) (by omega)]; exact q3
  · rw [hρ 4 (by omega) (by omega) (by omega)]; exact q4
  · rw [hρ 5 (by omega) (by omega) (by omega)]; exact q5
  · rw [hρ 6 (by omega) (by omega) (by omega)]; exact q6
  · rw [hρ 7 (by omega) (by omega) (by omega)]; exact q7
  · rw [hρ 8 (by omega) (by omega) (by omega)]; exact q8
  · rw [hρ 9 (by omega) (by omega) (by omega)]; exact q9
  · rw [hρ 11 (by omega) (by omega) (by omega)]; exact q11
  · rw [hρ 12 (by omega) (by omega) (by omega)]; exact q12
  · rw [hρ 13 (by omega) (by omega) (by omega)]; exact q13
  · rw [hρ 14 (by omega) (by omega) (by omega)]; exact q14
  · rw [hρ 15 (by omega) (by omega) (by omega)]; exact q15
  · rw [hρ 16 (by omega) (by omega) (by omega)]; exact q16
  · rw [hρ 17 (by omega) (by omega) (by omega)]; exact q17
  · exact p3
  · intro t ht
    obtain ⟨e1, e2⟩ := (t2 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t3 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro t ht
    obtain ⟨e1, e2⟩ := (t4 t ht)
    exact ⟨by rw [p6 _ (Or.inr (by omega)), e1], p7 e2⟩
  · intro z _ hz
    rw [p6 z (by omega), t5 z (by omega), qμ]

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
# H2 / Q3, marg `keyTab` (M4): the stages of the main program, as one-state Hoare triples
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

/-- After the setup and the two initial registers. -/
def M4IB (W : ℕ) (s : SlSt) : Prop :=
  M4St c mem0 live0 s ∧ s.ρ 10 = W ∧ s.ρ 31 = 2^c.n ∧ s.ρ 34 = 0

theorem m4_main_set (hB : (B : ℤ) ≤ lim.word) :
    HT lim P d (smStmt [.ld 31 (v 11 +' v 4), .set 34 (k 0)])
      (fun s => M4St c mem0 live0 s ∧ s.ρ 10 = 0) (fun _ => 40) (fun _ s' => M4IB c mem0 live0 0 s') := by
  refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
  obtain ⟨hst, h10⟩ := hs
  have hst0 := hst
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩,
    ⟨tw5, tw2, tpm, ti5, ti2⟩, ag, hl⟩ := hst
  have hws := c.hws; have hnB := c.hnB; have hBs := c.hBs
  have ep : c.pw2 = c.ws+c.n+1 := rfl
  have h2n : 2^c.n ≤ 5^c.n := Nat.pow_le_pow_left (by norm_num) _
  obtain ⟨t1, t2⟩ := tw2 c.n le_rfl
  have hsp := c.en_sp
  have een : c.en = c.ws+11*c.n+14 := rfl
  refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv, r11, r4]
    and_intros <;> first | trivial | omega | exact t2 | exact Nat.zero_le _ | (rw [t1]; positivity)
  · simp [Sm.cost, Expr.cost]
  have ρ1 : s1.ρ = Function.update s.ρ 31 (2^c.n) := by
    rw [e1]; simp [Sm.step, slEv, r11, r4, t1]; congr 1
  refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv] <;> first | trivial | exact Nat.zero_le _
  · simp [Sm.cost, Expr.cost]
  · have ρ2 : s2.ρ = Function.update s1.ρ 34 0 := by
      rw [e2]; simp [Sm.step, slEv]
    have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
    have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine M4St.frame c hst0 c.ltr le_rfl (fun z _ _ => by rw [μ2]) (by rw [rr2])
        (fun y hy => ?_)
      rw [ρ2, ρ1]; simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
    · rw [ρ2, ρ1]; simp [Function.update_apply, h10]
    · rw [ρ2, ρ1]; simp [Function.update_apply]
    · rw [ρ2]; simp


theorem HT.pt {S : Stmt} {pre : SlSt → Prop} {T : SlSt → ℕ} {post : SlSt → SlSt → Prop}
    (h : ∀ s0, pre s0 → HT lim P d S (fun s => s = s0) T post) : HT lim P d S pre T post :=
  fun s r0 hr hs => h s hs s r0 hr rfl

theorem m4_main_sum (hB : (B : ℤ) ≤ lim.word) (wv : ℕ → ℕ)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m4SumBody))
      (fun s => M4IB c mem0 live0 0 s) (fun _ => (c.L+1)*50+10)
      (fun _ s' => M4IB c mem0 live0 (∑ t ∈ Finset.range (c.L+1), wv t) s') :=
  HT.pt fun s0 hs0 => HT.mono (m4_sumloop c mem0 live0 hB s0.ρ wv hs0.1.1.1 hs0.1.1.2.2.2.2.2.2.1 hw hW)
    (fun s hs => by subst hs; exact ⟨hs0.1, by simp [hs0.2.1], fun y _ _ _ => rfl⟩)
    (fun s _ => le_rfl) (fun s s' hs h => by
      subst hs
      exact ⟨h.1, h.2.1, by rw [h.2.2 31 (by norm_num) (by norm_num) (by norm_num)]; exact hs0.2.2.1,
        by rw [h.2.2 34 (by norm_num) (by norm_num) (by norm_num)]; exact hs0.2.2.2⟩)

theorem m4_main_fill (hB : (B : ℤ) ≤ lim.word) (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) :
    HT lim P d (Stmt.for 19 (v 9 *' v 18) (smStmt m4Fill))
      (fun s => M4IB c mem0 live0 W s) (fun _ => c.cat*5^c.n*40+30)
      (fun _ s' => M4IB c mem0 live0 W s' ∧
        M4Tab c s' (m4mk c.n W Em L 0 0 0)) := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r11, r12, r13, r14, r15, r16, r17, r18⟩, _⟩, h10, h31, h34⟩ := id hs0
  refine HT.mono (m4_fill c mem0 live0 hB s0.ρ s0.r r9 r18 r2)
    (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs h => ?_)
  · subst hs; exact ⟨hs0.1, fun y _ => rfl, fun z hz => by omega, subset_rfl⟩
  · subst hs
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨⟨h1, by rw [h2 10 (by norm_num)]; exact h10, by rw [h2 31 (by norm_num)]; exact h31,
      by rw [h2 34 (by norm_num)]; exact h34⟩, ?_⟩
    exact (M4Tab.zero c h3).congr c (fun q cc => ⟨fun h => absurd h (m4mk_zero _ _ _ _ _ _), fun h => absurd h (m4mk_zero _ _ _ _ _ _)⟩)

/-- After the marks: the table holds `tb`. -/
def M4IE (tb : ℕ → ℕ → Prop) (s : SlSt) : Prop := M4St c mem0 live0 s ∧ s.ρ 34 = 0 ∧ M4Tab c s tb

theorem m4_main_ploop (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf) :
    HT lim P d (Stmt.for 20 (v 9) (m4PBody a))
      (fun s => M4IB c mem0 live0 W s ∧ M4Tab c s (m4mk c.n W Em L 0 0 0))
      (fun _ => (∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10)
      (fun _ s' => M4IE c mem0 live0 (m4mk c.n W Em L c.cat 0 0) s') := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨⟨hst, h10, h31, h34⟩, hT⟩ := hs0
  refine HT.mono (m4_ploop c mem0 live0 hB hI hd s0.ρ s0.r W Em L ptrf Mf sem h10 h31)
    (fun s hs => ?_) (fun s _ => ?_) (fun s s' hs h => ?_)
  · subst hs; exact ⟨hst, fun y _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, hT, subset_rfl⟩
  · exact le_rfl
  · subst hs
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, by rw [h2 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h34, h3⟩


theorem m4_main_router (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (h : M4RkH c tb row off) :
    HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)))
      (fun s => M4IE c mem0 live0 tb s)
      (fun _ => c.cat*(5^c.n*(360*c.n+420)+40)+20)
      (fun _ s' => M4St c mem0 live0 s' ∧ s'.ρ 34 = off c.cat ∧ M4RkCells c tb row off c.cat 0 s') := by
  refine HT.pt fun s0 hs0 => ?_
  obtain ⟨hst, h34, hT⟩ := hs0
  refine HT.mono (m4_router c mem0 live0 tb row off s0.r hB hI hd h)
    (fun s hs => ?_) (fun s _ => le_rfl) (fun s s' hs hq => ?_)
  · subst hs
    refine ⟨hst, by rw [h34, h.o0, h.rz], subset_rfl, ?_⟩
    intro q' hq' r' hr'
    have := hT q' hq' (m4Cd c.n r') (m4Cd_lt _ _)
    simpa using this
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hq
    exact ⟨h1, by rw [h3, h.rz]; rfl, h5⟩

theorem m4_main_fin (hB : (B : ℤ) ≤ lim.word) :
    HT lim P d (smStmt [.set 0 (v 34)]) (fun _ => True) (fun _ => 20)
      (fun s s' => s'.ρ 0 = s.ρ 34 ∧ s'.μ = s.μ ∧ s'.r = s.r) := by
  refine HT.smQT (m5E 0) hB _ _ 20 _ (fun s _ => ?_)
  refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s1 e1 => smOkQT_nil _ ?_) (by omega)
  · simp only [Sm.ok, slRok, slEv] <;> first | trivial | exact Nat.zero_le _
  · simp [Sm.cost, Expr.cost]
  · rw [e1]; simp [Sm.step, slEv]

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
# H2 / Q3, marg `keyTab` (M4): the real data of the marks, and the hypotheses of the rank walk
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)

/-- The erased masks of the prefixes. -/
def m4Mf (q : ℕ) : ℕ := if h : q < (U.catalog Ac.j).length then h2Q3Mask (Ac.erased ⟨q, h⟩) else 0

/-- Their digits. -/
def m4Em (q k : ℕ) : ℕ := h2q3m5Dg (m4Mf U Ac q) 2 k

/-- The sampled word codes. -/
def m4Ls (q : ℕ) : List ℕ :=
  if h : q < (U.catalog Ac.j).length then (S ⟨q, h⟩).map h2Q3WordCode else []

theorem m4hit_congr (n : ℕ) (E E' : ℕ → ℕ) (hE : ∀ k < n, E k = E' k) (W x m cc : ℕ) :
    m4hit n E W x m cc ↔ m4hit n E' W x m cc := by
  unfold m4hit
  have : ∑ k ∈ Finset.range n, E k * m4nzf (h2q3m5Dg x 5 k) =
      ∑ k ∈ Finset.range n, E' k * m4nzf (h2q3m5Dg x 5 k) :=
    Finset.sum_congr rfl fun k hk => by rw [hE k (Finset.mem_range.mp hk)]
  rw [this]

theorem m4_mem_pp (p : Ac.Pre) (γ : Word U.n) :
    (p.val, h2Q3WordCode γ) ∈ h2Q3MSlots U Ac ρ S ↔ m4pp U Ac ρ S p.val γ = true := by
  rw [m5_slots_mem]
  simp [m4pp, p.2]

theorem m4_tb_iff (p : Ac.Pre) (hb : H2Q3SBnd U Ac ρ) (γ : Word U.n) :
    m4mk U.n (∑ d, Ac.w d) (m4Em U Ac) (m4Ls U Ac S) (U.catalog Ac.j).length 0 0 p.val
        (h2Q3WordCode γ) ↔ m4pp U Ac ρ S p.val γ = true := by
  rw [m4mk_final]
  have hp : p.val < (U.catalog Ac.j).length := p.2
  have hLs : m4Ls U Ac S p.val = (S p).map h2Q3WordCode := by
    simp [m4Ls, hp]
  have hEm : ∀ k < U.n, m4Em U Ac p.val k = m5in (Ac.erased p) k := fun k hk => by
    unfold m4Em m4Mf
    rw [dif_pos hp]; exact m5mask_dg _ k hk
  rw [← m4_mem_pp U Ac ρ S p γ, m4_slots_mem U Ac ρ S hb]
  rw [hLs]
  constructor
  · rintro ⟨-, x, hx, m, hm, hh⟩
    obtain ⟨ω, hω, rfl⟩ := List.mem_map.mp hx
    rw [m4hit_congr _ _ _ hEm, m4_hit_iff] at hh
    exact ⟨ω, hω, m, hm, hh.1, hh.2⟩
  · rintro ⟨ω, hω, m, hm, hc, hcode⟩
    refine ⟨p.2, _, List.mem_map.mpr ⟨ω, hω, rfl⟩, m, hm, ?_⟩
    rw [m4hit_congr _ _ _ hEm, m4_hit_iff]
    exact ⟨hc, hcode⟩

variable {lim : Limits} {B : ℕ} (c : M4C lim B)

/-- The marks, as the program finishes with them. -/
def m4TB (W : ℕ) : ℕ → ℕ → Prop := m4mk c.n W (m4Em U Ac) (m4Ls U Ac S) c.cat 0 0

theorem m4_tb_rank (hb : H2Q3SBnd U Ac ρ) (hn : c.n = U.n) (hcat : c.cat = (U.catalog Ac.j).length)
    (q r : ℕ) (hr : r < 5^c.n) (hl : r < (allWords U.n).length) :
    m4TB U Ac S c (∑ d, Ac.w d) q (m4Cd c.n r) ↔
      m4pp U Ac ρ S q ((allWords U.n)[r]'hl) = true := by
  have hcd : m4Cd c.n r = h2Q3WordCode ((allWords U.n)[r]'hl) := by
    rw [h2q3m5_rank_code U.n r (by rw [← hn]; exact hr) hl]
    unfold m4Cd h2q3m5Acc h2q3m5Dg
    rw [hn]
  by_cases hq : q < (U.catalog Ac.j).length
  · have := m4_tb_iff U Ac ρ S ⟨q, hq⟩ hb ((allWords U.n)[r]'hl)
    unfold m4TB; rw [hcd, hn, hcat]; exact this
  · have h1 : ¬ m4TB U Ac S c (∑ d, Ac.w d) q (m4Cd c.n r) := by
      unfold m4TB; rw [m4mk_final]; rw [hcat]; exact fun h => hq h.1
    have h2 : m4pp U Ac ρ S q ((allWords U.n)[r]'hl) = false := by simp [m4pp, hq]
    simp [h1, h2]

theorem m4_rkH (hb : H2Q3SBnd U Ac ρ) (hn : c.n = U.n) (hcat : c.cat = (U.catalog Ac.j).length) :
    M4RkH c (m4TB U Ac S c (∑ d, Ac.w d)) (fun q r => m5row (allWords U.n) (m4pp U Ac ρ S q) r)
      (m4off U Ac ρ S) where
  inj := fun r r' hr hr' h => by
    have hl : r < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr
    have hl' : r' < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr'
    have e : ∀ r (hl : r < (allWords U.n).length), m4Cd c.n r = h2Q3WordCode ((allWords U.n)[r]'hl) := by
      intro r hl
      rw [h2q3m5_rank_code U.n r (by rw [h2q3m5_len_allWords] at hl; exact hl) hl]
      unfold m4Cd h2q3m5Acc h2q3m5Dg
      rw [hn]
    rw [e r hl, e r' hl'] at h
    exact (List.Nodup.getElem_inj_iff (nodup_allWords U.n)).mp (h2q3m5_code_inj h)
  rsucc := fun q r hr => by
    have hl : r < (allWords U.n).length := by rw [h2q3m5_len_allWords, ← hn]; exact hr
    rw [m5row_succ _ _ r hl]
    have := m4_tb_rank U Ac ρ S c hb hn hcat q r hr hl
    simp only [this]
  rle := fun q r => m5row_le _ _ _
  osucc := fun q => by
    rw [m4_off_succ]
    congr 1
    unfold m4row
    rw [List.length_map, ← m5row_full, h2q3m5_len_allWords, hn]
  o0 := by simp [m4off]
  rz := fun q => by simp [m5row]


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
# H2 / Q3, marg `keyTab` (M4): the main program
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M4C lim B) (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m4_tsub (x y : ℕ) : y ≤ x + y - x := by rw [Nat.add_sub_cancel_left]

/-- The final state of the program. -/
def M4QF (tb : ℕ → ℕ → Prop) (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (s' : SlSt) : Prop :=
  s'.ρ 0 = off c.cat ∧
    (∀ z, (z < c.kt ∨ c.kt+c.cat*5^c.n ≤ z) →
      (z < c.ws ∨ c.ws+((c.n+2)^2+4*(c.n+c.L+4)+16) ≤ z) → s'.μ z = mem0 z) ∧
    live0 ⊆ s'.r ∧ M4RkCells c tb row off c.cat 0 s'

set_option maxHeartbeats 4000000 in
theorem m4_main (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (W : ℕ) (Em : ℕ → ℕ → ℕ) (L : ℕ → List ℕ) (ptrf Mf wv : ℕ → ℕ)
    (sem : M4Sem c mem0 live0 W Em L ptrf Mf)
    (hw : ∀ t ≤ c.L, mem0 (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live0)
    (hW : ∑ t ∈ Finset.range (c.L+1), wv t + c.n ≤ B) (hWd : ∑ t ∈ Finset.range (c.L+1), wv t = W)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0)
    (row : ℕ → ℕ → ℕ) (off : ℕ → ℕ) (h : M4RkH c (m4mk c.n W Em L c.cat 0 0) row off) :
    HT lim P d (m4Main a)
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧ s.r = live0)
      (fun _ => (160*c.n+900) + (40 + (((c.L+1)*50+10) + ((c.cat*5^c.n*40+30) +
        (((∑ j ∈ Finset.range c.cat, (300*c.n+200+((L j).length*m4Cs c.n+20)+10))+10) +
        ((c.cat*(5^c.n*(360*c.n+420)+40)+20) + 20))))))
      (fun _ s' => M4QF c (m4mk c.n W Em L c.cat 0 0) row off mem0 live0 s') := by
  subst hWd
  unfold m4Main
  have H0 : HT lim P d (smStmt (m5Setup a))
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.sb ∧ s.ρ 2 = c.kt ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧ s.r = live0)
      (fun _ => 160*c.n+900) (fun s s' => M4St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) :=
    HT.smQT (m5E a) hB _ _ _ _ (fun s hs =>
      m4_setup c hI hd mem0 live0 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hv)
  have H56 : HT lim P d (Stmt.for 20 (v 9) (Stmt.for 19 (v 18) (m4RBody a)) ;; smStmt [.set 0 (v 34)])
      (fun s => M4IE c mem0 live0 (m4mk c.n _ Em L c.cat 0 0) s)
      (fun _ => (c.cat*(5^c.n*(360*c.n+420)+40)+20) + 20)
      (fun _ s' => M4QF c (m4mk c.n _ Em L c.cat 0 0) row off mem0 live0 s') :=
    HT.seq (m4_main_router c mem0 live0 hB hI hd _ row off h)
      (m4_main_fin (lim := lim) (P := P) (d := d) (B := B) hB)
      (fun s hs => hs) (fun s s1 hs hq => trivial) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
      (fun s s1 s2 _ hq1 hq2 => by
        obtain ⟨h1, h2, h3⟩ := hq1
        obtain ⟨-, -, hag, hl⟩ := h1
        refine ⟨by rw [hq2.1, h2], fun z hz1 hz2 => by rw [hq2.2.1]; exact hag z hz1 hz2,
          by rw [hq2.2.2]; exact hl, ?_⟩
        intro q' hq' r' hr'
        have := h3 q' hq' r' hr'
        rw [hq2.2.1, hq2.2.2]; exact this)
  refine HT.seq H0 (HT.seq (m4_main_set c mem0 live0 hB)
    (HT.seq (m4_main_sum c mem0 live0 hB wv hw hW)
      (HT.seq (m4_main_fill c mem0 live0 hB _ Em L)
        (HT.seq (m4_main_ploop c mem0 live0 hB hI hd _ Em L ptrf Mf sem) H56
          (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
          (fun s s1 s2 _ _ hq => hq))
        (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
        (fun s s1 s2 _ _ hq => hq))
      (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
      (fun s s1 s2 _ _ hq => hq))
    (fun s hs => hs) (fun s s1 hs hq => hq) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
    (fun s s1 s2 _ _ hq => hq))
    (fun s hs => hs) (fun s s1 hs hq => ⟨hq.1, hq.2.1⟩) (fun s _ => Nat.le_add_right _ _) (fun s s1 _ _ => m4_tsub _ _)
    (fun s s1 s2 _ _ hq => hq)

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
# H2 / Q3, marg `umap` (M5): the sum loop and the procedure body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m5_sum_fin (n : ℕ) (f : Fin n → ℕ) (g : ℕ → ℕ) (hg : ∀ i : Fin n, g i = f i) :
    ∑ i, f i = ∑ i ∈ Finset.range n, g i := by
  rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun i _ => (hg i).symm

set_option maxHeartbeats 4000000 in
theorem m5_sumloop (hB : (B : ℤ) ≤ lim.word) (sem : M5Sem c U Ac ρ S mem0 live0)
    (hsB : ∑ d, ρ d + c.n ≤ B) :
    HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = 0 ∧ s.ρ 20 = 0)
      (fun _ => (c.L+1)*50+10)
      (fun s s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = ∑ d, ρ d ∧ s'.ρ 20 = 0) := by
  have hctx := c.hctx; have htop := c.htop; have hum := c.hum; have hws := c.hws; have hBs := c.hBs
  have hLB : c.L + 1 ≤ B := by omega
  have hL : c.L = U.L := sem.hL
  have htot : ∑ d ∈ Finset.range (c.L+1), m5rho ρ d = ∑ d, ρ d := by
    rw [hL]; exact (m5_sum_fin _ ρ (m5rho ρ) (fun i => by simp [m5rho, i.2])).symm
  have hpart : ∀ t, t ≤ c.L+1 → ∑ d ∈ Finset.range t, m5rho ρ d ≤ ∑ d, ρ d := fun t ht => by
    rw [← htot]
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr ht)
  have key := HT.for (lim := lim) (P := P) (d := d) (B := B) hB 24 (v 6 +' k 1) (c.L+1)
    (smStmt m5SumBody) (fun t s => M5St c mem0 live0 s ∧ s.ρ 10 = ∑ d ∈ Finset.range t, m5rho ρ d ∧ s.ρ 20 = 0)
    (fun _ => 40)
    (fun t ht s hinv => by
      obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩ := hinv.1.1
      exact ⟨by simp [slRok, slEv, r6]; omega, by simp [slEv, r6]⟩)
    (fun t ht => by
      refine HT.smQT (m5E 0) hB _ _ 40 _ (fun s hs => ?_)
      obtain ⟨⟨hst, h10, h20⟩, h24⟩ := hs
      have hρt := sem.rho ⟨t, by omega⟩
      have hst0 := hst
      obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, -⟩, tabs, ag, hl⟩ := hst
      have hmem : s.μ (c.u+11+t) = (ρ ⟨t, by omega⟩ : ℤ) := by
        rw [ag _ (Or.inl (by omega)) (Or.inl (by omega))]; exact hρt.1
      have hrr : ((c.u+11+t : ℕ) : ℤ) ∈ s.r := hl hρt.2
      have hp1 := hpart (t+1) (by omega)
      have hrt : m5rho ρ t = ρ ⟨t, by omega⟩ := by simp [m5rho, show t < U.L+1 by omega]
      unfold m5SumBody
      have hp1' : ∑ d ∈ Finset.range t, m5rho ρ d + ρ ⟨t, by omega⟩ ≤ B := by
        rw [← hrt, ← Finset.sum_range_succ]; omega
      refine smOkQT_cons _ (T1 := 20) (T2 := 20) ?_ ?_ (fun s1 e1 => ?_) (by omega)
      · simp only [Sm.ok, slRok, slEv, r0, h24]
        and_intros
        all_goals first | trivial | omega | exact hrr | (rw [hmem]; positivity)
      · simp [Sm.cost, Expr.cost]
      have ρ1 : s1.ρ = Function.update s.ρ 27 (ρ ⟨t, by omega⟩) := by
        rw [e1]; simp [Sm.step, slEv, r0, h24, hmem]
      refine smOkQT_cons _ (T1 := 20) (T2 := 0) ?_ ?_ (fun s2 e2 => smOkQT_nil _ ?_) (by omega)
      · simp only [Sm.ok, slRok, slEv, ρ1, Function.update_apply, h10]
        and_intros <;> simp <;> omega
      · simp [Sm.cost, Expr.cost]
      · have ρ2 : s2.ρ = Function.update s1.ρ 10 (∑ d ∈ Finset.range t, m5rho ρ d + ρ ⟨t, by omega⟩) := by
          rw [e2]; simp [Sm.step, slEv, ρ1, Function.update_apply, h10]
        have μ2 : s2.μ = s.μ := by rw [e2, e1]; rfl
        have rr2 : s2.r = s.r := by rw [e2, e1]; rfl
        have hρ24 : s2.ρ 24 = t := by rw [ρ2]; simp [Function.update_apply, ρ1, h24]
        refine ⟨hρ24, ?_, ?_, ?_⟩
        · refine M5St.frame c hst0 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega)
            (fun z _ _ => by show s2.μ z = s.μ z; rw [μ2]) (by show s.r ⊆ s2.r; rw [rr2])
            (fun y hy => ?_)
          show Function.update s2.ρ 24 (t+1) y = s.ρ y
          rw [ρ2, ρ1]
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        · show Function.update s2.ρ 24 (t+1) 10 = _
          rw [ρ2]
          simp [Function.update_apply, Finset.sum_range_succ, hrt]
        · show Function.update s2.ρ 24 (t+1) 20 = _
          rw [ρ2, ρ1]
          simp only [Function.update_apply]
          simpa using h20)

    (le_trans (by exact_mod_cast (show c.L+1 ≤ B by omega)) hB)
  refine HT.mono key (fun s hs => ?_) (fun s hs => ?_) (fun s s' hs h => ?_)
  · refine ⟨M5St.frame c hs.1 c.ba (by simp [M5C.ba, M5C.ltr] <;> omega) (fun z _ _ => rfl)
      subset_rfl (fun y hy => ?_), ?_, ?_⟩
    · simp only [Function.update_apply]; rw [if_neg (by omega)]
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.1]; simp
    · simp only [Function.update_apply]; rw [if_neg (by omega), hs.2.2]
  · have h1 : (v 6 +' k 1).cost = 3 := by simp [Expr.cost]
    simp only [h1, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · exact ⟨h.2.1, by rw [h.2.2.1, htot], h.2.2.2⟩

end

section

variable {lim : Limits} {P : Program} {d B a : ℕ} (c : M5C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

set_option maxHeartbeats 4000000 in
theorem m5_main (hB : (B : ℤ) ≤ lim.word) (hI : M5Inst P a) (hd : d < lim.depth)
    (sem : M5Sem c U Ac ρ S mem0 live0) (hh : c.h = U.h) (hdin : c.din = (h2Q3MProf U ρ).length)
    (hsB : ∑ d, ρ d + c.n ≤ B) (hhB : c.h + c.n ≤ B)
    (hv : ∀ k < 6, mem0 (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live0) :
    HT lim P d (m5Main a)
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧
        s.r = live0 ∧ s.ρ 20 = 0)
      (fun _ => (160*c.n+900) + ((c.L+1)*50+10) + (5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10))
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') := by
  unfold m5Main
  have hsetup : HT lim P d (smStmt (m5Setup a))
      (fun s => s.ρ 0 = c.u ∧ s.ρ 1 = c.kt ∧ s.ρ 2 = c.um ∧ s.ρ 3 = c.ws ∧ s.μ = mem0 ∧
        s.r = live0) (fun _ => 160*c.n+900) (fun s s' => M5St c mem0 live0 s' ∧ s'.ρ 10 = 0 ∧ s'.ρ 20 = s.ρ 20) :=
    HT.smQT (m5E a) hB _ _ _ _ (fun s hs =>
      m5_setup c hI hd mem0 live0 s hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.1 hs.2.2.2.2.2 hv)
  have hSR : HT lim P d (Stmt.for 24 (v 6 +' k 1) (smStmt m5SumBody) ;; Stmt.for 19 (v 18) (m5RBody a))
      (fun s => M5St c mem0 live0 s ∧ s.ρ 10 = 0 ∧ s.ρ 20 = 0)
      (fun _ => ((c.L+1)*50+10) + (5^c.n*(800*c.n+440) +
        c.din*(c.cat*(c.j*(700*c.n+520)+400*c.n+410)+40) + 10))
      (fun _ s' => M5RInv c ρ mem0 live0 S (5^c.n) s') :=
    HT.seq (m5_sumloop c ρ mem0 live0 hB sem hsB)
      (m5_rloop c ρ mem0 live0 hB hI hd sem hh hdin hsB hhB) (fun s hs => hs)
      (fun s s1 hs hq => ⟨hq.1, hq.2.1, hq.2.2⟩) (fun s _ => by omega) (fun s s1 _ _ => by omega)
      (fun s s1 s2 _ _ hq => hq)
  refine HT.seq hsetup hSR (fun s hs => ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩)
    (fun s s1 hs hq => ⟨hq.1, hq.2.1, ?_⟩)
    (fun s _ => by omega) (fun s s1 _ _ => by omega) (fun s s1 s2 _ _ hq => hq)
  rw [hq.2.2, hs.2.2.2.2.2.2]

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
# H2 / Q3, marg `umap` (M5): the static facts of the context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {U : UnitSpec} (Ac : UnitAct U)

/-- The level words of a prefix row in the catalog table. -/
theorem m5_lvl (mem : ℕ → ℤ) (live : Set ℤ) (catJ top : ℕ)
    (hseg : Seg mem catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hin : H2Q3SIn live 0 top catJ ((U.L+2)*(U.catalog Ac.j).length))
    (p : Ac.Pre) (t : ℕ) (ht : t ≤ Ac.j) :
    mem (catJ+(U.L+2)*p.val+(Ac.j-t)) = (h2Q3Mask (histLevel Ac.j (Ac.pre p) t) : ℤ) ∧
      ((catJ+(U.L+2)*p.val+(Ac.j-t) : ℕ) : ℤ) ∈ live := by
  have hj := Ac.hj
  have hlen : ∀ h : Hist U.n, (h2Q3HistWords U.L h).length = U.L+2 := fun h => by
    simp [h2Q3HistWords]
  have hidx : Ac.j - t < U.L+2 := by omega
  have hflen : ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)).length =
      (U.catalog Ac.j).length*(U.L+2) := by
    simp [List.length_flatMap, hlen]
  have hpl : p.val < (U.catalog Ac.j).length := p.2
  have hlt : p.val*(U.L+2)+(Ac.j-t) < ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)).length := by
    rw [hflen]
    have := Nat.mul_le_mul_right (U.L+2) (Nat.succ_le_of_lt hpl)
    rw [Nat.succ_mul] at this; omega
  have hget := h2q3m5_flatMap_get (h2Q3HistWords U.L) (U.L+2) hlen (U.catalog Ac.j) p.val (Ac.j-t)
    hpl hidx hlt
  have e1 : (U.L+2)*p.val = p.val*(U.L+2) := Nat.mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [e1, add_assoc]
    have hs := hseg (p.val*(U.L+2)+(Ac.j-t)) hlt
    rw [hs, hget]
    have hpre : (U.catalog Ac.j)[p.val]'hpl = Ac.pre p := by simp [UnitAct.pre]
    rw [hpre]
    by_cases hte : t = Ac.j
    · subst hte; simp [h2Q3HistWords, histLevel]
    · have h1 : Ac.j - t = (Ac.j - t - 1) + 1 := by omega
      have hl : histLevel Ac.j (Ac.pre p) t = (Ac.pre p).2.getD (Ac.j-1-t) ∅ := by
        simp [histLevel, hte]
      rw [hl]
      simp only [h2Q3HistWords]
      rw [List.getElem_cons, dif_neg (by omega)]
      simp only [List.getElem_map, List.getElem_range]
      congr 3; omega
  · have hb : p.val*(U.L+2)+(Ac.j-t) < (U.L+2)*(U.catalog Ac.j).length := by
      have := Nat.mul_le_mul_right (U.L+2) (Nat.succ_le_of_lt hpl)
      rw [Nat.succ_mul] at this
      rw [Nat.mul_comm (U.L+2) (U.catalog Ac.j).length]; omega
    have := hin.2.2 ((p.val*(U.L+2)+(Ac.j-t) : ℕ) : ℤ) (by positivity) (by exact_mod_cast hb)
    have e2 : catJ+(U.L+2)*p.val+(Ac.j-t) = catJ+(p.val*(U.L+2)+(Ac.j-t)) := by
      rw [e1]; ring
    rw [e2]; push_cast at this ⊢; exact this

variable (A : UnitAct U)

theorem m5_ctx_hdr (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ) (u catJ catL K tK tR : ℕ)
    (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    mem u = U.n ∧ mem (u+1) = U.h ∧ mem (u+2) = U.L ∧ mem (u+3) = A.j ∧ mem (u+4) = catJ ∧
      mem (u+5) = (U.catalog A.j).length := by
  have e : ∀ i (h : i < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length), True := fun _ _ => trivial
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h2Q3SCtxWords] using hseg 0 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 1 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 2 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 3 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 4 (by simp [h2Q3SCtxWords])
  · simpa [h2Q3SCtxWords] using hseg 5 (by simp [h2Q3SCtxWords])

theorem m5_ctx_rho (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ) (u catJ catL K tK tR : ℕ)
    (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) (d : Fin (U.L+1)) :
    mem (u+11+d.val) = (ρ d : ℤ) := by
  have hl : 11+d.val < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have h1 := hseg (11+d.val) hl
  have hq : (h2Q3SCtxWords U A ρ catJ catL K tK tR)[11+d.val]? = some (ρ d : ℤ) := by
    have hh : (h2Q3SCtxWords U A ρ catJ catL K tK tR) =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ (List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ)))) := by
      simp [h2Q3SCtxWords, List.append_assoc]
    rw [hh, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil, show 11 + d.val - (0+1+1+1+1+1+1+1+1+1+1+1) = d.val by omega]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact d.2), List.getElem?_ofFn]
    simp [d.2]
  rw [List.getElem?_eq_getElem hl] at hq
  rw [show u+11+d.val = u+(11+d.val) by ring, h1]
  exact Option.some.inj hq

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
# H2 / Q3, marg `umap` (M5): arithmetic of the word size and the cost
-/

namespace APSPResearch
namespace Frontier

theorem m5_bern (n : ℕ) : ∀ m, 1 + m*(n+1) ≤ (n+2)^m
  | 0 => by simp
  | m+1 => by
    have ih := m5_bern n m
    rw [pow_succ]
    have := Nat.mul_le_mul_right (n+2) ih
    nlinarith [Nat.zero_le (m*n*n), Nat.zero_le (m*n), Nat.zero_le m, Nat.zero_le n]

theorem m5_unitWord_ge (n L : ℕ) : 5^n ≤ h2Q3SUnitWord n L ∧ n*(L+3)+200 ≤ h2Q3SUnitWord n L := by
  unfold h2Q3SUnitWord
  have h2 : 2^(14*n+10) ≥ 2^(14*n) * 1024 := by
    rw [pow_add]; norm_num
  have hp : 5^n ≤ 2^(14*n) := by
    calc 5^n ≤ 8^n := Nat.pow_le_pow_left (by norm_num) n
      _ = 2^(3*n) := by rw [pow_mul]; norm_num
      _ ≤ 2^(14*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := m5_bern n (L+8)
  have hq : 2^(14*n) ≥ 1 := Nat.one_le_two_pow
  have h1024 : 2^(14*n+10) ≥ 1024 := by nlinarith
  constructor
  · calc 5^n ≤ 2^(14*n) := hp
      _ ≤ (n+2)^(L+8)*2^(14*n+10) := by
        have : 1 ≤ (n+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
        nlinarith
  · calc n*(L+3)+200 ≤ (1 + (L+8)*(n+1))*1024 := by nlinarith
      _ ≤ (n+2)^(L+8)*2^(14*n+10) := Nat.mul_le_mul hb h1024

theorem m5_cost_aux (n L j din cat X : ℕ) (hj : j ≤ L) (hX1 : n+L+2 ≤ X)
    (hX3 : L*(700*n+520)+400*n+410 ≤ 1100*X) :
    (160*n+900) + ((L+1)*50+10) + (5^n*(800*n+440) +
        din*(cat*(j*(700*n+520)+400*n+410)+40) + 10) ≤ 3300*(X*(5^n+(din+1)*(cat+1))) := by
  have h1 : (160*n+900) + ((L+1)*50+10) + 10 ≤ 1100*X := by omega
  have h2 : 5^n*(800*n+440) ≤ 1100*X*5^n := by
    have : 800*n+440 ≤ 1100*X := by omega
    calc 5^n*(800*n+440) ≤ 5^n*(1100*X) := Nat.mul_le_mul_left _ this
      _ = 1100*X*5^n := by ring
  have h3 : j*(700*n+520)+400*n+410 ≤ 1100*X := by
    have hjl : j*(700*n+520) ≤ L*(700*n+520) := Nat.mul_le_mul_right _ hj
    exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right hjl (400*n)) 410) hX3
  have hX2 : 1 ≤ X := by omega
  have h4 : din*(cat*(j*(700*n+520)+400*n+410)+40) ≤ 1100*X*((din+1)*(cat+1)) := by
    have e1 : cat*(j*(700*n+520)+400*n+410) ≤ cat*(1100*X) := Nat.mul_le_mul_left _ h3
    have e2 : cat*(1100*X)+40 ≤ (cat+1)*(1100*X) := by rw [Nat.add_mul, Nat.one_mul]; omega
    calc din*(cat*(j*(700*n+520)+400*n+410)+40) ≤ din*((cat+1)*(1100*X)) :=
          Nat.mul_le_mul_left _ (le_trans (Nat.add_le_add_right e1 40) e2)
      _ ≤ (din+1)*((cat+1)*(1100*X)) := Nat.mul_le_mul_right _ (by omega)
      _ = 1100*X*((din+1)*(cat+1)) := by ring
  have h5 : 1100*X ≤ 1100*X*((din+1)*(cat+1)) := by
    have : 1 ≤ (din+1)*(cat+1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_mul_of_pos_right _ this
  have e1 : 1100*X*5^n = 1100*(X*5^n) := by ring
  have e2' : 1100*X*((din+1)*(cat+1)) = 1100*(X*((din+1)*(cat+1))) := by ring
  have e3 : 3300*(X*(5^n+(din+1)*(cat+1))) = 3300*(X*5^n) + 3300*(X*((din+1)*(cat+1))) := by ring
  rw [e3]
  rw [e1] at h2
  rw [e2'] at h4 h5
  generalize X*5^n = a at *
  generalize X*((din+1)*(cat+1)) = b at *
  omega

theorem m5_cost_le (n L j din cat : ℕ) (hj : j ≤ L) :
    (160*n+900) + ((L+1)*50+10) + (5^n*(800*n+440) +
        din*(cat*(j*(700*n+520)+400*n+410)+40) + 10) ≤
      3300*((n+1)*(L+2)*(5^n+(din+1)*(cat+1))) := by
  refine m5_cost_aux n L j din cat ((n+1)*(L+2)) hj ?_ ?_
  · nlinarith [Nat.zero_le (n*L)]
  · nlinarith [Nat.zero_le (n*L)]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `umap` (M5): the spec for the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3m5_meets {P : Program} {a : ℕ} (hI : M5Inst P a) (hP : P[a]? = some (m5Main a))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top kt um ws : ℕ) (hlim : H2Q3SUnitLim U lim d 2)
    (hctx : H2Q3SCtxAt U Ac ρ mem live u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hkt : H2Q3MKeyTab U Ac ρ S mem kt)
    (hIn : H2Q3SIn live 0 top kt ((U.catalog Ac.j).length*5^U.n)) (htop : top ≤ um)
    (hum : um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ ws)
    (hws : ws+h2Q3MScr U.n U.L ≤ lim.space) :
    IMeets lim P a d [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)] mem live
      (3300*((U.n+1)*(U.L+2)*(5^U.n+((h2Q3MProf U ρ).length+1)*((U.catalog Ac.j).length+1))))
      (fun _ μ' r' => SameOn (fun y => (y < um ∨ um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (um+(h2Q3MProf U ρ).length*(U.catalog Ac.j).length) um
          ((h2Q3MProf U ρ).length*(U.catalog Ac.j).length) ∧
        ∀ (i : Fin (h2Q3MProf U ρ).length) (p : Ac.Pre),
          μ' (um+i.val*(U.catalog Ac.j).length+p.val) = h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get i) p) := by
  obtain ⟨hS, hdep, hword⟩ := hlim
  obtain ⟨catJ, catL, hseg, hin, hsegJ, hinJ, -, -, -, -⟩ := hctx
  have hwpos : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) hS.const_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg hwpos]
  have hunit := m5_unitWord_ge U.n U.L
  have hu1 : h2Q3SUnitWord U.n U.L ≤ lim.word.toNat := by
    have := Int.toNat_le_toNat hword; simpa using this
  have hBs : lim.space ≤ lim.word.toNat := by
    have := hS.space_le
    have h2 : ((lim.space : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hwpos]; exact this
    exact_mod_cast h2
  let c : M5C lim lim.word.toNat :=
    { u := u, kt := kt, um := um, ws := ws, n := U.n, h := U.h, L := U.L, j := Ac.j, catJ := catJ
      cat := (U.catalog Ac.j).length, top := top, din := (h2Q3MProf U ρ).length
      hS := hS, hBw := hBw, hBs := hBs, h5B := hunit.1.trans hu1, hnB := hunit.2.trans hu1
      hj := Ac.hj, hkt := hIn.2.1, hctx := by have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
      hcat := hinJ.2.1, htop := htop, hum := hum
      hws := by simpa [h2Q3MScr] using hws }
  have hn5 : c.n = U.n := rfl
  have hhdr := m5_ctx_hdr Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg
  have hdense : ∀ k < h2Q3SCtxW U.L, ((u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hin.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
    simpa using this
  have sem : M5Sem c U Ac ρ S mem live :=
    { hn := rfl, hL := rfl, hj := rfl, hcat := rfl, hbnd := hbnd
      lvl := fun p t ht => m5_lvl Ac mem live catJ top hsegJ hinJ p t ht
      rho := fun dd => ⟨m5_ctx_rho Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg dd,
        by have := hdense (11+dd.val) (by simp [h2Q3SCtxW]; have := dd.2; omega)
           rwa [← add_assoc] at this⟩
      ktv := hkt
      ktl := fun z hz => by
        have := hIn.2.2 (z : ℤ) (by positivity) (by exact_mod_cast hz)
        simpa using this }
  have hv : ∀ k < 6, mem (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    refine ⟨?_, hdense k (by simp [h2Q3SCtxW]; omega)⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hhdr
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
  have hnB' : U.n*(U.L+3)+200 ≤ lim.word.toNat := hunit.2.trans hu1
  have hsB : ∑ dd, ρ dd + c.n ≤ lim.word.toNat := by
    have h1 : ∑ dd, ρ dd ≤ ∑ dd : Fin (U.L+1), U.n := Finset.sum_le_sum fun dd _ => (hbnd dd).1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (U.L+1)*U.n ≤ U.n*(U.L+3) := by nlinarith [Nat.zero_le U.n]
    show _ + U.n ≤ _
    nlinarith [hnB', h1, h2]
  have hhB : c.h + c.n ≤ lim.word.toNat := by
    have := U.hh
    have h2 : U.n ≤ U.n*(U.L+3) := Nat.le_mul_of_pos_right _ (by omega)
    show U.h + U.n ≤ _
    nlinarith [hnB', this, h2]
  have hd : d < lim.depth := by omega
  have key := m5_main c ρ mem live hBw hI hd sem rfl rfl hsB hhB hv
  refine IMeets.of_body hP ?_
  let ρ0 : ℕ → ℕ := fun x => if x = 0 then u else if x = 1 then kt else if x = 2 then um
    else if x = 3 then ws else 0
  have hσ : (⟨ρ0, mem, live⟩ : SlSt).σ = ⟨frame [(u : ℤ),(kt : ℤ),(um : ℤ),(ws : ℤ)], mem⟩ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | _ | x <;> simp [ρ0, frame]
  have hk := key ⟨ρ0, mem, live⟩ live subset_rfl
    ⟨by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, rfl, rfl, by simp [ρ0]⟩
  rw [hσ] at hk
  have hrow : m5row (allWords U.n) (m5pred ρ) (5^c.n) = (h2Q3MProf U ρ).length := by
    have := m5row_full (allWords U.n) (m5pred ρ)
    rw [h2q3m5_len_allWords] at this
    rw [this, m5_prof]
  refine hk.mono (m5_cost_le U.n U.L Ac.j _ _ Ac.hj) ?_
  rintro σ' r' ⟨s', ⟨hst, h10, h20, hcl⟩, rfl, hr'⟩
  obtain ⟨hreg, htab, hag, hl⟩ := hst
  have hcl' : ∀ i p (hi : i < (h2Q3MProf U ρ).length) (hp : p < (U.catalog Ac.j).length),
      s'.μ (um+i*(U.catalog Ac.j).length+p) =
        h2Q3MMap U Ac ρ S ((h2Q3MProf U ρ).get ⟨i, hi⟩) ⟨p, hp⟩ ∧
      ((um+i*(U.catalog Ac.j).length+p : ℕ) : ℤ) ∈ s'.r := fun i p hi hp =>
    hcl i p hi hp (by rw [hrow]; exact hi)
  refine ⟨fun y hy => ?_, fun z hz => hr' (hl hz), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hy
    exact hag y h1 (by simpa [h2Q3MScr] using h2)
  · intro i hi0 hi
    have hcatpos : 0 < (U.catalog Ac.j).length := by
      by_contra hc
      have : (U.catalog Ac.j).length = 0 := by omega
      rw [this, Nat.mul_zero] at hi
      omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hk : k < (h2Q3MProf U ρ).length * (U.catalog Ac.j).length := by exact_mod_cast hi
    have hrk : k / (U.catalog Ac.j).length < (h2Q3MProf U ρ).length :=
      (Nat.div_lt_iff_lt_mul hcatpos).mpr hk
    have hpk : k % (U.catalog Ac.j).length < (U.catalog Ac.j).length := Nat.mod_lt _ hcatpos
    have := (hcl' _ _ hrk hpk).2
    have e : um + k / (U.catalog Ac.j).length * (U.catalog Ac.j).length +
        k % (U.catalog Ac.j).length = um + k := by
      have := Nat.div_add_mod k (U.catalog Ac.j).length
      rw [Nat.mul_comm] at this; omega
    rw [e] at this
    exact hr' (by simpa using this)
  · intro i p
    exact (hcl' i.val p.val i.2 p.2).1


/-- The procedure with its three leaves; the constant is `3300`. -/
def h2q3m5Part : H2Q3MPart 1 (fun A _ => A.umap) (fun _ _ => True) (H2Q3MUmapSpec 3300) where
  lib A := [m5Main A.umap, h2q3m5PwBody, h2q3m5DecBody, h2q3m5DotBody]
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.umap = base := by simpa using hown 0
    have hI : M5Inst P A.umap :=
      { pw := by rw [hA]; simpa using hinst 1 (by simp)
        dec := by rw [hA]; simpa using hinst 2 (by simp)
        dot := by rw [hA]; simpa using hinst 3 (by simp) }
    have hP : P[A.umap]? = some (m5Main A.umap) := by
      rw [hA]; simpa [hA] using hinst 0 (by simp)
    intro lim d U Ac ρ S mem live u top kt um ws hlim hctx hbnd hkt hIn htop hum hws
    exact h2q3m5_meets hI hP lim d U Ac ρ S mem live u top kt um ws hlim hctx hbnd hkt hIn htop
      hum hws

/-- (M5, M) -/
theorem h2Q3M_m5_umap_done : stub_pi% @h2Q3M_m5_umap.stmt := ⟨3300, ⟨h2q3m5Part⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the static facts of the input memory
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {B : ℕ} (c : M4C lim B) {U : UnitSpec} {Ac : UnitAct U}
  (ρ : Fin (U.L+1) → ℕ) {S : Ac.Sample} (mem0 : ℕ → ℤ) (live0 : Set ℤ)

theorem m4_dense {live : Set ℤ} {top a l : ℕ} (h : H2Q3SIn live 0 top a l) {k : ℕ} (hk : k < l) :
    ((a+k : ℕ) : ℤ) ∈ live := by
  have := h.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
  simpa using this

theorem m4_sem (hn : c.n = U.n) (hL : c.L = U.L) (hj : c.j = Ac.j)
    (hcat : c.cat = (U.catalog Ac.j).length) (catJ : ℕ) (hcJ : c.catJ = catJ)
    (hsegJ : Seg mem0 catJ ((U.catalog Ac.j).flatMap (h2Q3HistWords U.L)))
    (hinJ : H2Q3SIn live0 0 c.top catJ ((U.L+2)*(U.catalog Ac.j).length))
    (hsmp : H2Q3MSmpAt U Ac S mem0 live0 c.sb c.top) (hsum : ∑ d, Ac.w d ≤ B) :
    M4Sem c mem0 live0 (∑ d, Ac.w d) (m4Em U Ac) (m4Ls U Ac S)
      (fun q => if h : q < (U.catalog Ac.j).length then Classical.choose (hsmp.2 ⟨q, h⟩) else 0)
      (m4Mf U Ac) := by
  obtain ⟨hsb1, hsb2⟩ := hsmp
  have hq' : ∀ q, q < c.cat → q < (U.catalog Ac.j).length := fun q hq => by omega
  have spec := fun q (hq : q < c.cat) => Classical.choose_spec (hsb2 ⟨q, hq' q hq⟩)
  have hLs : ∀ q (hq : q < c.cat), m4Ls U Ac S q = (S ⟨q, hq' q hq⟩).map h2Q3WordCode := fun q hq => by
    simp [m4Ls, hq' q hq]
  have hpt : ∀ q (hq : q < c.cat), (if h : q < (U.catalog Ac.j).length then Classical.choose (hsb2 ⟨q, h⟩) else 0)
      = Classical.choose (hsb2 ⟨q, hq' q hq⟩) := fun q hq => by simp [hq' q hq]
  refine ⟨fun q hq => ?_, fun q hq j hj' => ?_, fun q hq => ?_, fun q hq x hx => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q k => rfl, ?_⟩
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq]
    have d1 := s1 0 (by simp)
    have d2 := s1 1 (by simp)
    simp only [Nat.add_zero] at d1
    refine ⟨by simpa using d1, ?_, by rw [hLs q hq, List.length_map]; simpa using d2, ?_⟩
    · exact m4_dense hsb1 (k := 2*q) (by omega)
    · have := m4_dense hsb1 (k := 2*q+1) (by omega)
      simpa [add_assoc] using this
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq]
    have hl : j < (S ⟨q, hq' q hq⟩).length := by rw [hLs q hq, List.length_map] at hj'; exact hj'
    refine ⟨?_, m4_dense s3 hl⟩
    have := s2 j (by simpa using hl)
    rw [this, hLs q hq]
    simp [List.getElem?_eq_getElem hl]
  · obtain ⟨s1, s2, s3⟩ := spec q hq
    rw [hpt q hq, hLs q hq, List.length_map]
    have := s3.2.1
    have := c.htop
    omega
  · rw [hLs q hq] at hx
    obtain ⟨ω, -, rfl⟩ := List.mem_map.mp hx
    rw [hn]; exact h2q3m5_code_lt ω
  · have := m5_lvl Ac mem0 live0 catJ c.top hsegJ hinJ ⟨q, hq' q hq⟩ Ac.j le_rfl
    rw [Nat.sub_self, Nat.add_zero] at this
    rw [hcJ, hL]
    refine ⟨?_, by simpa using this.2⟩
    simp only [m4Mf, dif_pos (hq' q hq)]
    simpa [histLevel, UnitAct.erased, hcJ, hL] using this.1
  · have := m5mask_lt (Ac.erased ⟨q, hq' q hq⟩)
    simp only [m4Mf, dif_pos (hq' q hq)]
    rw [hn]; exact this
  · exact hsum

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
# H2 / Q3, marg `keyTab` (M4): cost arithmetic, surjectivity of the codes, the context sums
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem m4_cost_le (n L cat : ℕ) (ls : ℕ → ℕ) :
    (160*n+900) + (40 + (((L+1)*50+10) + ((cat*5^n*40+30) +
      (((∑ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10))+10) +
      ((cat*(5^n*(360*n+420)+40)+20) + 20))))) ≤
    5000*((n+1)*(L+2)*((cat+1)*5^n + (∑ j ∈ Finset.range cat, ls j)*2^n)) := by
  have hs : ∑ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10) =
      cat*(300*n+230) + (∑ j ∈ Finset.range cat, ls j)*m4Cs n := by
    rw [Finset.sum_mul]
    have : ∀ j ∈ Finset.range cat, (300*n+200+(ls j*m4Cs n+20)+10) = (300*n+230) + ls j*m4Cs n :=
      fun j _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
    simp [mul_comm]
  have hX : 1 ≤ 5^n := Nat.one_le_pow _ _ (by norm_num)
  have hY : 1 ≤ 2^n := Nat.one_le_pow _ _ (by norm_num)
  have hCs : m4Cs n ≤ 2^n * (1000*(n+1)) := by
    unfold m4Cs
    nlinarith [Nat.mul_le_mul_right (500*n+450) hY, Nat.zero_le n]
  rw [hs]
  set X := 5^n
  set Y := 2^n
  set SS := ∑ j ∈ Finset.range cat, ls j
  have hM : 2 ≤ L+2 := by omega
  have ha : SS * m4Cs n ≤ 1000*((n+1)*(L+2)*SS*Y) := by
    calc SS * m4Cs n ≤ SS * (Y * (1000*(n+1))) := Nat.mul_le_mul_left _ hCs
      _ = 1000*((n+1)*1*SS*Y) := by ring
      _ ≤ 1000*((n+1)*(L+2)*SS*Y) := by
        have : (n+1)*1*SS*Y ≤ (n+1)*(L+2)*SS*Y := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
        omega
  have hb : (160*n+900) + (40 + (((L+1)*50+10) + 30 + 10 + 20 + 20)) ≤ 1500*((n+1)*(L+2)*X) := by
    have h3 : (n+1)*(L+2) ≤ (n+1)*(L+2)*X := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith [Nat.zero_le n, Nat.zero_le L, Nat.mul_le_mul_left (n+1) hM]
  have hc : cat*X*40 + cat*(300*n+230) + cat*(X*(360*n+420)+40) ≤ 1500*((n+1)*(L+2)*(cat*X)) := by
    have h3 : cat*(300*n+230) ≤ cat*X*(300*n+230) := by
      calc cat*(300*n+230) ≤ cat*(X*(300*n+230)) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
        _ = cat*X*(300*n+230) := by ring
    have h4 : cat*40 ≤ cat*X*40 := by nlinarith [Nat.zero_le cat]
    have h5 : cat*X*(300*n+230) + cat*X*(360*n+420) + cat*X*40 + cat*X*40 ≤ 1500*((n+1)*1*(cat*X)) := by
      nlinarith [Nat.zero_le (cat*X), Nat.zero_le n, Nat.zero_le (cat*X*n)]
    have h6 : 1500*((n+1)*1*(cat*X)) ≤ 1500*((n+1)*(L+2)*(cat*X)) := by
      have : (n+1)*1*(cat*X) ≤ (n+1)*(L+2)*(cat*X) := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
      omega
    nlinarith
  nlinarith [Nat.zero_le (cat*X)]

theorem m4_surj (n : ℕ) (hinj : ∀ r r', r < 5^n → r' < 5^n → m4Cd n r = m4Cd n r' → r = r') :
    ∀ cc < 5^n, ∃ r < 5^n, m4Cd n r = cc := by
  intro cc hcc
  have := Finset.surj_on_of_inj_on_of_card_le (s := Finset.range (5^n)) (t := Finset.range (5^n))
    (fun r _ => m4Cd n r) (fun r hr => Finset.mem_range.mpr (m4Cd_lt _ _))
    (fun a b ha hb h => hinj a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h) le_rfl cc
    (Finset.mem_range.mpr hcc)
  obtain ⟨r, hr, e⟩ := this
  exact ⟨r, Finset.mem_range.mp hr, e.symm⟩

theorem m4_ls_sum (U : UnitSpec) (Ac : UnitAct U) (S : Ac.Sample) :
    ∑ j ∈ Finset.range (U.catalog Ac.j).length, (m4Ls U Ac S j).length = ∑ p : Ac.Pre, (S p).length := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => (m4Ls U Ac S j).length)]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [m4Ls, p.2]

theorem m4_ctx_w {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (mem : ℕ → ℤ)
    (u catJ catL K tK tR : ℕ) (hseg : Seg mem u (h2Q3SCtxWords U A ρ catJ catL K tK tR))
    (d : Fin (U.L+1)) : mem (u+12+U.L+d.val) = (A.w d : ℤ) := by
  have hl : 12+U.L+d.val < (h2Q3SCtxWords U A ρ catJ catL K tK tR).length := by
    simp [h2Q3SCtxWords]; omega
  have h1 := hseg (12+U.L+d.val) hl
  have hq : (h2Q3SCtxWords U A ρ catJ catL K tK tR)[12+U.L+d.val]? = some (A.w d : ℤ) := by
    have hh : (h2Q3SCtxWords U A ρ catJ catL K tK tR) =
        [(U.n : ℤ),(U.h : ℤ),(U.L : ℤ),(A.j : ℤ),(catJ : ℤ),((U.catalog A.j).length : ℤ),(catL : ℤ),
          ((U.catalog U.L).length : ℤ),(K : ℤ),(tK : ℤ),(tR : ℤ)] ++
        (List.ofFn (fun d : Fin (U.L+1) => (ρ d : ℤ)) ++ (List.ofFn (fun d : Fin (U.L+1) => (A.w d : ℤ)) ++
          List.ofFn (fun d : Fin (U.L+1) => (U.sizes d.val : ℤ)))) := by
      simp [h2Q3SCtxWords, List.append_assoc]
    rw [hh, List.getElem?_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
    simp only [List.length_cons, List.length_nil,
      show 12 + U.L + d.val - (0+1+1+1+1+1+1+1+1+1+1+1) = U.L+1+d.val by omega]
    rw [List.getElem?_append_right (by rw [List.length_ofFn]; omega), List.length_ofFn,
      show U.L+1+d.val-(U.L+1) = d.val by omega]
    rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact d.2), List.getElem?_ofFn]
    simp [d.2]
  rw [List.getElem?_eq_getElem hl] at hq
  rw [show u+12+U.L+d.val = u+(12+U.L+d.val) by ring, h1]
  exact Option.some.inj hq

theorem m4_cd_code (n r : ℕ) (hl : r < (allWords n).length) :
    m4Cd n r = h2Q3WordCode ((allWords n)[r]'hl) := by
  rw [h2q3m5_rank_code n r (by rw [h2q3m5_len_allWords] at hl; exact hl) hl]
  unfold m4Cd h2q3m5Acc h2q3m5Dg
  rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the procedure meets its specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3m4_meets {P : Program} {a : ℕ} (hI : M5Inst P a) (hP : P[a]? = some (m4Main a))
    (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (mem : ℕ → ℤ) (live : Set ℤ) (u top sb kt ws : ℕ) (hlim : H2Q3SUnitLim U lim d 2)
    (hctx : H2Q3SCtxAt U Ac ρ mem live u top) (hbnd : H2Q3SBnd U Ac ρ)
    (hsmp : H2Q3MSmpAt U Ac S mem live sb top) (htop : top ≤ kt)
    (hkt : kt+(U.catalog Ac.j).length*5^U.n ≤ ws) (hws : ws+h2Q3MScr U.n U.L ≤ lim.space) :
    IMeets lim P a d [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)] mem live
      (5000*((U.n+1)*(U.L+2)*(((U.catalog Ac.j).length+1)*5^U.n+(∑ p : Ac.Pre, (S p).length)*2^U.n)))
      (fun ret μ' r' => ret = ((h2Q3MSlots U Ac ρ S).length : ℤ) ∧
        SameOn (fun y => (y < kt ∨ kt+(U.catalog Ac.j).length*5^U.n ≤ y) ∧
          (y < ws ∨ ws+h2Q3MScr U.n U.L ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3SIn r' 0 (kt+(U.catalog Ac.j).length*5^U.n) kt ((U.catalog Ac.j).length*5^U.n) ∧
        H2Q3MKeyTab U Ac ρ S μ' kt) := by
  obtain ⟨hS, hdep, hword⟩ := hlim
  obtain ⟨catJ, catL, hseg, hin, hsegJ, hinJ, -, -, -, -⟩ := hctx
  have hwpos : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) hS.const_le
  have hBw : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by rw [Int.toNat_of_nonneg hwpos]
  have hunit := m5_unitWord_ge U.n U.L
  have hu1 : h2Q3SUnitWord U.n U.L ≤ lim.word.toNat := by
    have := Int.toNat_le_toNat hword; simpa using this
  have hBs : lim.space ≤ lim.word.toNat := by
    have := hS.space_le
    have h2 : ((lim.space : ℕ) : ℤ) ≤ ((lim.word.toNat : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg hwpos]; exact this
    exact_mod_cast h2
  let c : M4C lim lim.word.toNat :=
    { u := u, sb := sb, kt := kt, ws := ws, n := U.n, h := U.h, L := U.L, j := Ac.j, catJ := catJ
      cat := (U.catalog Ac.j).length, top := top
      hS := hS, hBw := hBw, hBs := hBs, h5B := hunit.1.trans hu1, hnB := hunit.2.trans hu1
      hj := Ac.hj, hsb := hsmp.1.2.1, hctx := by have := hin.2.1; simp only [h2Q3SCtxW] at this; omega
      hcat := hinJ.2.1, htop := htop, hum := hkt
      hws := by simpa [h2Q3MScr] using hws }
  have hhdr := m5_ctx_hdr Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg
  have hdense : ∀ k < h2Q3SCtxW U.L, ((u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hin.2.2 (k : ℤ) (by positivity) (by exact_mod_cast hk)
    simpa using this
  have hv : ∀ k < 6, mem (c.u+k) = (([c.n, c.h, c.L, c.j, c.catJ, c.cat].getD k 0 : ℕ) : ℤ) ∧
      ((c.u+k : ℕ) : ℤ) ∈ live := fun k hk => by
    refine ⟨?_, hdense k (by simp [h2Q3SCtxW]; omega)⟩
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hhdr
    interval_cases k <;> simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil] <;>
      first | exact e0 | exact e1 | exact e2 | exact e3 | exact e4 | exact e5
  have hnB' : U.n*(U.L+3)+200 ≤ lim.word.toNat := hunit.2.trans hu1
  have hsB : ∑ dd, Ac.w dd + U.n ≤ lim.word.toNat := by
    have h1 : ∑ dd, Ac.w dd ≤ ∑ dd : Fin (U.L+1), U.n := Finset.sum_le_sum fun dd _ => (hbnd dd).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have h2 : (U.L+1)*U.n ≤ U.n*(U.L+3) := by nlinarith [Nat.zero_le U.n]
    nlinarith [hnB', h1, h2]
  let wv : ℕ → ℕ := fun t => if h : t < U.L+1 then Ac.w ⟨t, h⟩ else 0
  have hw : ∀ t ≤ c.L, mem (c.u+12+c.L+t) = (wv t : ℤ) ∧ ((c.u+12+c.L+t : ℕ) : ℤ) ∈ live := fun t ht => by
    have ht' : t < U.L+1 := by show t < U.L+1; have : t ≤ U.L := ht; omega
    refine ⟨?_, ?_⟩
    · have := m4_ctx_w Ac ρ mem u catJ catL (Ac.rateK ρ) (Ac.tK ρ) (Ac.tR ρ) hseg ⟨t, ht'⟩
      simp only [wv, dif_pos ht']; exact this
    · have := hdense (12+U.L+t) (by simp [h2Q3SCtxW]; omega)
      rw [← add_assoc, ← add_assoc] at this; exact this
  have hWd : ∑ t ∈ Finset.range (c.L+1), wv t = ∑ dd, Ac.w dd := by
    show ∑ t ∈ Finset.range (U.L+1), wv t = _
    rw [← Fin.sum_univ_eq_sum_range wv (U.L+1)]
    exact Finset.sum_congr rfl fun dd _ => by simp only [wv, dif_pos dd.2]
  have sem := m4_sem c mem live rfl rfl rfl rfl catJ rfl hsegJ hinJ hsmp (le_trans (Nat.le_add_right _ _) hsB)
  have hrk := m4_rkH U Ac ρ S c hbnd rfl rfl
  have hd' : d < lim.depth := by omega
  have key := m4_main c mem live hBw hI hd' (∑ dd, Ac.w dd) (m4Em U Ac) (m4Ls U Ac S) _ (m4Mf U Ac) wv sem hw
    (by simpa [hWd] using hsB) hWd hv _ _ hrk
  refine IMeets.of_body hP ?_
  let ρ0 : ℕ → ℕ := fun x => if x = 0 then u else if x = 1 then sb else if x = 2 then kt
    else if x = 3 then ws else 0
  have hσ : (⟨ρ0, mem, live⟩ : SlSt).σ = ⟨frame [(u : ℤ),(sb : ℤ),(kt : ℤ),(ws : ℤ)], mem⟩ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | _ | x <;> simp [ρ0, frame]
  have hk := key ⟨ρ0, mem, live⟩ live subset_rfl
    ⟨by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, by simp [ρ0]; rfl, rfl, rfl⟩
  rw [hσ] at hk
  refine hk.mono ?_ ?_
  · refine le_trans ?_ (m4_cost_le U.n U.L (U.catalog Ac.j).length (fun j => (m4Ls U Ac S j).length) |>.trans ?_)
    · exact le_rfl
    · rw [m4_ls_sum]
  rintro σ' r' ⟨s', ⟨hρ0, hag, hlive, hcells⟩, rfl, hr'⟩
  refine ⟨?_, fun y hy => ?_, fun z hz => hr' (hlive hz), ⟨Nat.zero_le _, le_rfl, ?_⟩, ?_⟩
  · show (s'.ρ 0 : ℤ) = _
    rw [hρ0, m4_slots_len]
  · obtain ⟨h1, h2⟩ := hy
    exact hag y h1 (by simpa [h2Q3MScr] using h2)
  · intro i hi0 hi
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi0
    have hk : k < (U.catalog Ac.j).length*5^U.n := by exact_mod_cast hi
    have h5 : 0 < 5^U.n := by positivity
    have hq : k / 5^U.n < (U.catalog Ac.j).length := (Nat.div_lt_iff_lt_mul h5).mpr hk
    obtain ⟨r, hr, he⟩ := m4_surj U.n hrk.inj (k % 5^U.n) (Nat.mod_lt _ h5)
    have h2 := (hcells (k/5^U.n) hq r hr).2
    have e : c.kt + k/5^U.n*5^U.n + m4Cd U.n r = kt + k := by
      have := Nat.div_add_mod k (5^U.n); rw [he]; show kt + _ + _ = _; nlinarith
    have h3 : ((kt + k : ℕ) : ℤ) ∈ s'.r := by rw [← e]; exact h2
    have h4 := hr' h3
    simpa using h4
  · intro p γ
    obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp (mem_allWords γ)
    have hr5 : r < 5^U.n := by rw [h2q3m5_len_allWords] at hr; exact hr
    have hcd := m4_cd_code U.n r hr
    have hc := (hcells p.val p.2 r hr5).1
    rw [if_pos (Or.inl p.2)] at hc
    subst e
    show s'.μ _ = _
    rw [← hcd]
    have hcc : c.kt+p.val*5^U.n+m4Cd U.n r = kt+p.val*5^U.n+m4Cd U.n r := rfl
    rw [hcc] at hc
    rw [hc]
    unfold m4fv
    by_cases ht : m4mk c.n (∑ dd, Ac.w dd) (m4Em U Ac) (m4Ls U Ac S) c.cat 0 0 p.val (m4Cd c.n r)
    · have hpp := (m4_tb_rank U Ac ρ S c hbnd rfl rfl p.val r hr5 hr).mp ht
      rw [if_pos ht, if_pos (by rw [hcd]; exact (m4_mem_pp U Ac ρ S p _).mpr hpp), hcd,
        m4_slots_idx U Ac ρ S p.val r p.2 hr hpp]
    · have hpp : ¬ m4pp U Ac ρ S p.val (allWords U.n)[r] = true := fun h =>
        ht ((m4_tb_rank U Ac ρ S c hbnd rfl rfl p.val r hr5 hr).mpr h)
      rw [if_neg ht, if_neg (fun h => hpp ((m4_mem_pp U Ac ρ S p _).mp (by rw [← hcd]; exact h)))]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `keyTab` (M4): the procedure and its `_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The procedure with its three leaves; the constant is `5000`. -/
def h2q3m4Part : H2Q3MPart 1 (fun A _ => A.keyTab) (fun _ _ => True) (H2Q3MKeyTabSpec 5000) where
  lib A := [m4Main A.keyTab, h2q3m5PwBody, h2q3m5DecBody, h2q3m5DotBody]
  len := 4
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.keyTab = base := by simpa using hown 0
    have hI : M5Inst P A.keyTab :=
      { pw := by rw [hA]; simpa using hinst 1 (by simp)
        dec := by rw [hA]; simpa using hinst 2 (by simp)
        dot := by rw [hA]; simpa using hinst 3 (by simp) }
    have hP : P[A.keyTab]? = some (m4Main A.keyTab) := by
      rw [hA]; simpa [hA] using hinst 0 (by simp)
    intro lim d U Ac ρ S mem live u top sb kt ws hlim hctx hbnd hsmp htop hkt hws
    exact h2q3m4_meets hI hP lim d U Ac ρ S mem live u top sb kt ws hlim hctx hbnd hsmp htop
      hkt hws

/-- (M4, L) -/
theorem h2Q3M_m4_keyTab_done : stub_pi% @h2Q3M_m4_keyTab.stmt := ⟨5000, ⟨h2q3m4Part⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: every-input upper bounds on the key totals
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_card_word (n : ℕ) : Fintype.card (Word n) = 5^n := by
  simp [Word, Ltr]

theorem h2q3mm_card_rawKey (U : UnitSpec) : Fintype.card (UnitAct.RawKey U) ≤ 2^((U.L+4)*U.n) := by
  unfold UnitAct.RawKey
  rw [Fintype.card_prod, h2q3mm_card_word, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have h1 : 5^U.n ≤ 2^(3*U.n) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h2 : (U.n+1)^(U.L+1) ≤ 2^(U.n*(U.L+1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
  calc 5^U.n*(U.n+1)^(U.L+1) ≤ 2^(3*U.n)*2^(U.n*(U.L+1)) := Nat.mul_le_mul h1 h2
    _ = 2^(3*U.n+U.n*(U.L+1)) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem h2q3mm_pre_le (U : UnitSpec) (A : UnitAct U) :
    Fintype.card A.Pre ≤ 2^((U.L+1)*(U.n+1)) := by
  have h := h2Q3_pre_card_le A
  have h1 : ((U.n : ℝ)+2)^U.L*2^U.n ≤ ((2^((U.L+1)*(U.n+1)) : ℕ) : ℝ) := by
    have e : ((2^((U.L+1)*(U.n+1)) : ℕ) : ℝ) = ((2 : ℝ)^(U.n+1))^U.L*2^U.n*2^(U.L+U.n+1) /
        2^(U.L+U.n) * 1 := by
      push_cast; rw [← pow_mul]; field_simp; ring
    have hn : (U.n : ℝ)+2 ≤ 2^(U.n+1) := by
      have : U.n+2 ≤ 2^(U.n+1) := by
        have := Nat.lt_two_pow_self (n := U.n+1); omega
      exact_mod_cast this
    have h2 : ((U.n : ℝ)+2)^U.L ≤ ((2 : ℝ)^(U.n+1))^U.L :=
      pow_le_pow_left₀ (by positivity) hn _
    have h3 : (2 : ℝ)^((U.L+1)*(U.n+1)) = ((2 : ℝ)^(U.n+1))^U.L*2^(U.n+1) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    push_cast
    rw [h3]
    have : ((2 : ℝ)^(U.n+1))^U.L*2^U.n ≤ ((2 : ℝ)^(U.n+1))^U.L*2^(U.n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
    exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans this
  exact_mod_cast h.trans h1

open Classical in
theorem h2q3mm_unit_tot (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hS : ∀ p, (S p).length ≤ 2*25^U.n) :
    (A.unitSys ρ S).tot ≤ 2^((2*U.L+12)*(U.n+1)) := by
  have hK : ∀ g : A.Grp S, @Fintype.card ((A.unitSys ρ S).K g) ((A.unitSys ρ S).fK g) ≤ 2^((U.L+4)*U.n)+1 := by
    intro g
    show Fintype.card (Option {κ : UnitAct.RawKey U // A.FitsG ρ S g κ}) ≤ _
    rw [Fintype.card_option]
    have := (Fintype.card_subtype_le (α := UnitAct.RawKey U) (fun κ => A.FitsG ρ S g κ)).trans
      (h2q3mm_card_rawKey U)
    omega
  have hG : Fintype.card (A.Grp S) ≤ 2^((U.L+1)*(U.n+1))*(2*25^U.n)+1 := by
    unfold UnitAct.Grp
    rw [Fintype.card_option, Fintype.card_sigma]
    have : ∑ p : A.Pre, Fintype.card (A.Smp S p) ≤ ∑ _p : A.Pre, 2*25^U.n :=
      Finset.sum_le_sum fun p _ => by
        unfold UnitAct.Smp
        rw [Fintype.card_coe]
        exact (List.toFinset_card_le _).trans (hS p)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    have h2 := Nat.mul_le_mul_right (2*25^U.n) (h2q3mm_pre_le U A)
    omega
  unfold MixSys.tot
  calc ∑ g : A.Grp S, @Fintype.card ((A.unitSys ρ S).K g) ((A.unitSys ρ S).fK g)
      ≤ ∑ _g : A.Grp S, (2^((U.L+4)*U.n)+1) := Finset.sum_le_sum fun g _ => hK g
    _ = Fintype.card (A.Grp S)*(2^((U.L+4)*U.n)+1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (2^((U.L+1)*(U.n+1))*(2*25^U.n)+1)*(2^((U.L+4)*U.n)+1) := Nat.mul_le_mul hG le_rfl
    _ ≤ 2^((2*U.L+12)*(U.n+1)) := by
        have a1 : 25^U.n ≤ 2^(5*U.n) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
        have a2 : 2^((U.L+1)*(U.n+1))*(2*25^U.n) ≤ 2^((U.L+1)*(U.n+1)+1+5*U.n) := by
          rw [pow_add, pow_add, pow_one]
          calc _ = 2^((U.L+1)*(U.n+1))*2*25^U.n := by ring
            _ ≤ 2^((U.L+1)*(U.n+1))*2*2^(5*U.n) := Nat.mul_le_mul le_rfl a1
        have b1 : 1 ≤ 2^((U.L+1)*(U.n+1)+1+5*U.n) := Nat.one_le_two_pow
        have b2 : 1 ≤ 2^((U.L+4)*U.n) := Nat.one_le_two_pow
        have c1 : 2^((U.L+1)*(U.n+1))*(2*25^U.n)+1 ≤ 2^((U.L+1)*(U.n+1)+2+5*U.n) := by
          have : 2^((U.L+1)*(U.n+1)+2+5*U.n) = 2*2^((U.L+1)*(U.n+1)+1+5*U.n) := by ring
          omega
        have c2 : 2^((U.L+4)*U.n)+1 ≤ 2^((U.L+4)*U.n+1) := by
          have : 2^((U.L+4)*U.n+1) = 2*2^((U.L+4)*U.n) := by ring
          omega
        refine (Nat.mul_le_mul c1 c2).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

open Classical in
theorem h2q3mm_class_tot {F : ℕ} (fam : UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (ℓ S : ℕ) (hS : ∀ f p, (smp c f p).length ≤ 2*25^(fam.U f).n)
    (hsum : ∑ f, (fam.U f).n = S) (hL : fam.L ≤ ℓ) :
    (fam.classSys anchor pol smp c).tot ≤ 2^((2*ℓ+12)*(S+F)) := by
  unfold UnitFam.classSys
  split_ifs with hv
  · rw [MixSys.tot_pi]
    calc ∏ f, ((fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f)).tot
        ≤ ∏ f : Fin F, 2^((2*ℓ+12)*((fam.U f).n+1)) :=
          Finset.prod_le_prod' fun f _ => by
            refine (h2q3mm_unit_tot _ _ _ _ (hS f)).trans (Nat.pow_le_pow_right (by norm_num) ?_)
            have := fam.hL f
            exact Nat.mul_le_mul_right _ (by omega)
      _ = 2^∑ f : Fin F, (2*ℓ+12)*((fam.U f).n+1) := (Finset.prod_pow_eq_pow_sum _ _ _)
      _ ≤ _ := by
        refine Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_)
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsum]; simp
  · have h1 : (MixSys.empty fam.UW fam.UW).tot = 1 := rfl
    rw [h1]
    exact Nat.one_le_two_pow

open Classical in
theorem h2q3mm_keys_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (ℓ S : ℕ) (hS : ∀ τ c f p, (smp τ c f p).length ≤ 2*25^((G.fam τ).U f).n)
    (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = S) (hL : ∀ τ, (G.fam τ).L ≤ ℓ) :
    ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g ≤
      (∑ τ, Fintype.card (G.fam τ).Cls*2^((2*ℓ+12)*(S+F)))*D.tags := by
  rw [h2Q3Owner_keys_sum]
  unfold ownerSys
  rw [MixSys.tot_tagged, MixSys.tot_sigma]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum fun τ _ => ?_)
  unfold partSys
  rw [MixSys.tot_restrict, MixSys.tot_comap]
  unfold UnitFam.globalSys
  rw [MixSys.tot_sigma]
  calc ∑ c, ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).tot
      ≤ ∑ _c : (G.fam τ).Cls, 2^((2*ℓ+12)*(S+F)) :=
        Finset.sum_le_sum fun c _ => h2q3mm_class_tot _ _ _ _ c ℓ S (hS τ c) (hsum τ) (hL τ)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: per-class volume bounds, every input
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The per-class factor of the marg work is at most `M^3` times two. -/
theorem h2q3mm_term_le (cat inn out cnt W M : ℕ) (hc : cat+1 ≤ M) (hi : inn ≤ M) (ho : out ≤ M)
    (hn : cnt ≤ M) (hW : W ≤ M) :
    ((cat+1)*max inn out+cnt)*W ≤ 2*M^3 := by
  have hm : max inn out ≤ M := max_le hi ho
  have h1 : (cat+1)*max inn out ≤ M*M := Nat.mul_le_mul hc hm
  have hM : 1 ≤ M := by omega
  have h2 : M ≤ M*M := Nat.le_mul_of_pos_left _ hM
  calc ((cat+1)*max inn out+cnt)*W ≤ (M*M+M)*M := Nat.mul_le_mul (by omega) hW
    _ ≤ (M*M+M*M)*M := Nat.mul_le_mul (by omega) le_rfl
    _ = 2*M^3 := by ring

open Classical in
theorem h2q3mm_cat_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (c : fam.Cls) (ℓ S : ℕ)
    (hn : ∀ f, (fam.U f).n ≤ S) (hF : F ≤ S) (hL : fam.L+1 ≤ ℓ) :
    h2Q3MargCat fam pol c+1 ≤ 2^((ℓ+2)*(S+1)) := by
  unfold h2Q3MargCat
  have h1 : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*(S+1)) := fun f => by
    refine (h2q3mm_pre_le _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have := fam.hL f
    exact Nat.mul_le_mul (by omega) (by have := hn f; omega)
  have h2 : ∑ f, Fintype.card (fam.uact pol c f).Pre ≤ ∑ _f : Fin F, 2^(ℓ*(S+1)) :=
    Finset.sum_le_sum fun f _ => h1 f
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  have h4 : F*2^(ℓ*(S+1)) ≤ 2^(S+ℓ*(S+1)) := by rw [pow_add]; exact Nat.mul_le_mul h3 le_rfl
  have h5 : 1 ≤ 2^(S+ℓ*(S+1)) := Nat.one_le_two_pow
  have h6 : 2^(S+ℓ*(S+1)+1) = 2*2^(S+ℓ*(S+1)) := by ring
  calc _ ≤ 2^(S+ℓ*(S+1)+1) := by omega
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

open Classical in
theorem h2q3mm_in_le {F : ℕ} (fam : UnitFam F) (c : fam.Cls) (S : ℕ)
    (hsum : ∑ f, (fam.U f).n = S) : h2Q3MargIn fam c ≤ 5^S := by
  unfold h2Q3MargIn
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  unfold UnitFam.UW
  rw [Fintype.card_pi]
  simp_rw [h2q3mm_card_word]
  rw [Finset.prod_pow_eq_pow_sum, hsum]

theorem h2q3mm_W_le {F : ℕ} (fam : UnitFam F) (S : ℕ) (hn : ∀ f, (fam.U f).n ≤ S) (hF : F ≤ S) :
    h2Q3MargW fam S ≤ 2^(5*S+2) := by
  unfold h2Q3MargW
  have h1 : ∑ f, 5^(fam.U f).n ≤ ∑ _f : Fin F, 5^S :=
    Finset.sum_le_sum fun f _ => Nat.pow_le_pow_right (by norm_num) (hn f)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 : 5^S ≤ 2^(3*S) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have h3 : S+2 ≤ 2^(S+1) := by
    have := Nat.lt_two_pow_self (n := S+1); omega
  have h4 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  calc (S+2)*∑ f, 5^(fam.U f).n ≤ 2^(S+1)*(2^S*2^(3*S)) :=
        Nat.mul_le_mul h3 (h1.trans (Nat.mul_le_mul h4 h2))
    _ = 2^(S+1+(S+3*S)) := by rw [← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the marg work, every input
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

open Classical in
theorem h2q3mm_margWork_le (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (ℓ Ncl : ℕ) (hS : ∀ τ c f p, (smp τ c f p).length ≤ 2*25^((G.fam τ).U f).n)
    (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = h2QSites x hp) (hF : F ≤ h2QSites x hp)
    (hL : ∀ τ, (G.fam τ).L+1 ≤ ℓ) (hcount : D.count ≤ 5^(h2QSites x hp))
    (hNcl : ∑ τ, Fintype.card (G.fam τ).Cls ≤ Ncl) :
    h2Q3MargWork C G sel smp (h2Q3Owner C G sel smp hreq entC) ≤
      Ncl*(3*(2^((4*ℓ+24)*(h2QSites x hp+1)))^3)*(D.tags*D.cols) := by
  set S := h2QSites x hp with hSdef
  set M : ℕ := 2^((4*ℓ+24)*(S+1)) with hM
  have hn : ∀ τ f, ((G.fam τ).U f).n ≤ S := fun τ f => by
    rw [← hsum τ]
    exact Finset.single_le_sum (f := fun f => ((G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hMp : ∀ e, e ≤ (4*ℓ+24)*(S+1) → 2^e ≤ M := fun e he => Nat.pow_le_pow_right (by norm_num) he
  have h5 : 5^S ≤ M := by
    refine le_trans ?_ (hMp (3*S) (by nlinarith))
    rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  have hterm : ∀ τ, ∀ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+
        D.count)*h2Q3MargW (G.fam τ) S ≤ 2*M^3 := by
    intro τ c hcv
    have hv := (Finset.mem_filter.mp hcv).2
    refine h2q3mm_term_le _ _ _ _ _ M ?_ ?_ ?_ (hcount.trans h5) ?_
    · exact (h2q3mm_cat_le _ _ c ℓ S (hn τ) hF (hL τ)).trans (hMp _ (by nlinarith))
    · exact (h2q3mm_in_le _ c S (hsum τ)).trans h5
    · refine (h2Q3_out_le_classTot _ _ _ _ c hv).trans ((h2q3mm_class_tot _ _ _ _ c ℓ S (hS τ c)
        (hsum τ) (by have := hL τ; omega)).trans (hMp _ ?_))
      nlinarith
    · exact (h2q3mm_W_le _ S (hn τ) hF).trans (hMp _ (by nlinarith))
  have hA : ∑ τ, ∑ c ∈ Finset.univ.filter (fun c => (G.fam τ).ValidCls D.anchor c),
      ((h2Q3MargCat (G.fam τ) (selPolicy C (sel τ)) c+1)*
        max (h2Q3MargIn (G.fam τ) c) (h2Q3MargOut (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)+
        D.count)*h2Q3MargW (G.fam τ) S ≤ Ncl*(2*M^3) := by
    calc _ ≤ ∑ τ, ∑ _c : (G.fam τ).Cls, 2*M^3 := Finset.sum_le_sum fun τ _ =>
          (Finset.sum_le_sum fun c hcv => hterm τ c hcv).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _)
      _ = (∑ τ, Fintype.card (G.fam τ).Cls)*(2*M^3) := by
          simp [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hNcl
  have hK := h2q3mm_keys_le C G sel smp hreq entC ℓ S hS hsum (fun τ => by have := hL τ; omega)
  have hB : 2^((2*ℓ+12)*(S+F)) ≤ M := hMp _ (by nlinarith)
  have hK' : ∑ g, (h2Q3Owner C G sel smp hreq entC).keys g ≤ Ncl*M*D.tags := by
    refine hK.trans (Nat.mul_le_mul_right _ ?_)
    calc ∑ τ, Fintype.card (G.fam τ).Cls*2^((2*ℓ+12)*(S+F))
        = (∑ τ, Fintype.card (G.fam τ).Cls)*2^((2*ℓ+12)*(S+F)) := by rw [Finset.sum_mul]
      _ ≤ Ncl*M := Nat.mul_le_mul hNcl hB
  unfold h2Q3MargWork
  have hF1 : F+1 ≤ M := by
    refine le_trans ?_ (hMp (S+1) (by nlinarith))
    have := Nat.lt_two_pow_self (n := S+1); omega
  have e1 := Nat.mul_le_mul_right (D.tags*D.cols) hA
  have e2 : (F+1)*(∑ g, (h2Q3Owner C G sel smp hreq entC).keys g)*D.cols ≤
      M*(Ncl*M*D.tags)*D.cols :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul hF1 hK')
  have e3 : M*(Ncl*M*D.tags)*D.cols ≤ Ncl*(M^3)*(D.tags*D.cols) := by
    have : M ≤ M^3 := by nlinarith [Nat.mul_pos hM1 hM1]
    calc M*(Ncl*M*D.tags)*D.cols = Ncl*(M*M)*(D.tags*D.cols) := by ring
      _ ≤ Ncl*(M^3)*(D.tags*D.cols) := by
          refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
          nlinarith [Nat.mul_pos hM1 hM1]
  calc _ ≤ Ncl*(2*M^3)*(D.tags*D.cols)+Ncl*(M^3)*(D.tags*D.cols) := Nat.add_le_add e1 (e2.trans e3)
    _ = Ncl*(3*M^3)*(D.tags*D.cols) := by ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the class workspace
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_x16 (v : ℕ) : v+16 ≤ 2^(v+4) := by
  have := Nat.lt_two_pow_self (n := v)
  rw [pow_add]; norm_num; omega

theorem h2q3mm_len_prof (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) :
    (h2Q3MProf U ρ).length ≤ 5^U.n := by
  unfold h2Q3MProf
  exact (List.length_filter_le _ _).trans (le_of_eq (length_allWords _))

open Classical in
theorem h2q3mm_len_slots (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) :
    (h2Q3MSlots U A ρ S).length ≤ Fintype.card A.Pre * 5^U.n := by
  unfold h2Q3MSlots
  rw [List.length_flatMap]
  have h : ∀ p ∈ List.finRange (U.catalog A.j).length,
      (((allWords U.n).filter fun γ => ∃ ω ∈ S p, A.KeyFits ρ p ω (γ, A.canonKey ρ)).map
        fun γ => (p.val, h2Q3WordCode γ)).length ≤ 5^U.n := fun p _ => by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (le_of_eq (length_allWords _))
  refine (List.sum_le_card_nsmul _ (5^U.n) ?_).trans ?_
  · intro y hy
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact h p hp
  · simp [Fintype.card_fin]

/-- The class workspace (with the unit contexts and the odometer digits) is at most `2^((4ℓ+40)(S+1))`. -/
theorem h2q3mm_Ws_le {F : ℕ} (fam : UnitFam F) (pol : fam.Policy) (smp : fam.Smp pol)
    (c : fam.Cls) (count ℓ S : ℕ) (hn : ∀ f, (fam.U f).n ≤ S) (hsum : ∑ f, (fam.U f).n = S)
    (hF : F ≤ S) (hL : fam.L+1 ≤ ℓ) (hcount : count ≤ 5^S) :
    h2Q3MWs fam pol smp c count+F*h2Q3SCtxW fam.L+F*(fam.L+1) ≤ 2^((4*ℓ+40)*(S+1)) := by
  classical
  obtain ⟨X, hX⟩ : ∃ X, X = 2^(ℓ*(S+1)+3*S+6) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = 2^((4*ℓ+35)*(S+1)) := ⟨_, rfl⟩
  have hp2 : ∀ e e', e ≤ e' → 2^e ≤ 2^e' := fun e e' h => Nat.pow_le_pow_right (by norm_num) h
  have h5 : 5^S ≤ 2^(3*S) := by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _
  have hF2 : F ≤ 2^S := hF.trans Nat.lt_two_pow_self.le
  have hS2 : S ≤ 2^S := Nat.lt_two_pow_self.le
  have hl2 : ℓ ≤ 2^ℓ := Nat.lt_two_pow_self.le
  have hX1 : 1 ≤ X := by rw [hX]; exact Nat.one_le_two_pow
  -- per unit pieces
  have hpre : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*((fam.U f).n+1)) := fun f =>
    (h2q3mm_pre_le _ _).trans (hp2 _ _ (Nat.mul_le_mul (by have := fam.hL f; omega) le_rfl))
  have hpreS : ∀ f, Fintype.card (fam.uact pol c f).Pre ≤ 2^(ℓ*(S+1)) := fun f =>
    (hpre f).trans (hp2 _ _ (Nat.mul_le_mul le_rfl (by have := hn f; omega)))
  have h5f : ∀ f, 5^(fam.U f).n ≤ 2^(3*S) := fun f =>
    (Nat.pow_le_pow_right (by norm_num) (hn f)).trans h5
  have ht : ∀ f, h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L ≤ 2^9*X := by
    intro f
    have hn' := hn f
    have hL' : (fam.U f).L = fam.L := by have := fam.hL f; omega
    have hcat : ((fam.U f).catalog (fam.uact pol c f).j).length ≤ 2^(ℓ*(S+1)) := by
      have := hpreS f
      simpa using this
    have hdin : h2Q3MDin fam c f ≤ 5^(fam.U f).n := h2q3mm_len_prof _ _
    have hbig : ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)
        ≤ 2*X := by
      calc _ ≤ 2^(ℓ*(S+1))*(2^(3*S)+2^(3*S)) :=
            Nat.mul_le_mul hcat (Nat.add_le_add (h5f f) (hdin.trans (h5f f)))
        _ = 2*2^(ℓ*(S+1)+3*S) := by rw [pow_add]; ring
        _ ≤ 2*X := Nat.mul_le_mul_left _ (by rw [hX]; exact hp2 _ _ (by omega))
    have hX' : ∀ e, e ≤ ℓ*(S+1)+3*S+6 → 2^e ≤ X := fun e he => by rw [hX]; exact hp2 _ _ he
    have hl16 := h2q3mm_x16 ℓ
    have hs16 := h2q3mm_x16 (S+ℓ)
    have hlx : 2^(ℓ+4) ≤ X := hX' _ (by linarith [Nat.zero_le (ℓ*S)])
    have hsx : 2^(S+ℓ+4) ≤ X := hX' _ (by linarith [Nat.zero_le (ℓ*S)])
    have hq : (2:ℕ)^(2*S+2) ≤ 4*X := (hX' _ (by linarith [Nat.zero_le (ℓ*S)])).trans (by omega)
    have hsc : h2Q3MScr (fam.U f).n fam.L ≤ 4*X+4*(2^(S+ℓ+4)) := by
      unfold h2Q3MScr
      have h1 : ((fam.U f).n+2)^2 ≤ 2^(2*S+2) := by
        have : (fam.U f).n+2 ≤ 2^(S+1) := by
          have := Nat.lt_two_pow_self (n := S+1); omega
        calc _ ≤ (2^(S+1))^2 := Nat.pow_le_pow_left this 2
          _ = 2^(2*S+2) := by rw [← pow_mul]; congr 1; ring
      have : (fam.U f).n+fam.L+16 ≤ 2^(S+ℓ+4) := by
        have := h2q3mm_x16 (S+ℓ); omega
      omega
    have hc1 : h2Q3SCtxW fam.L ≤ 4*2^(ℓ+4) := by
      unfold h2Q3SCtxW; omega
    have hc2 : (fam.U f).n+(fam.U f).L+8+8 ≤ 2^(S+ℓ+4) := by
      have := h2q3mm_x16 (S+ℓ); omega
    have e : 2^9*X = 512*X := by norm_num
    rw [e]
    have : h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L ≤ 4*2^(ℓ+4)+2^(S+ℓ+4)+2*X+(4*X+4*(2^(S+ℓ+4))) := by omega
    omega
  have hD : ∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L) ≤ 2^S*(2^9*X) := by
    refine (Finset.sum_le_sum fun f _ => ht f).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact Nat.mul_le_mul hF2 le_rfl
  have hPin : ∏ f, h2Q3MDin fam c f ≤ 2^(3*S) := by
    calc _ ≤ ∏ f, 5^(fam.U f).n := Finset.prod_le_prod' fun f _ => h2q3mm_len_prof _ _
      _ = 5^S := by rw [Finset.prod_pow_eq_pow_sum, hsum]
      _ ≤ _ := h5
  have hPout : ∏ f, h2Q3MDout fam pol smp c f ≤ 2^(2*(ℓ*(S+1))+3*S) := by
    calc _ ≤ ∏ f, 2^(ℓ*((fam.U f).n+1)+3*(fam.U f).n) := Finset.prod_le_prod' fun f _ => by
          refine (h2q3mm_len_slots _ _ _ _).trans ?_
          rw [pow_add]
          exact Nat.mul_le_mul (hpre f) (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) _)
      _ = 2^(∑ f, (ℓ*((fam.U f).n+1)+3*(fam.U f).n)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := hp2 _ _ (by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
            hsum]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
          nlinarith)
  have hmax : max (∏ f, h2Q3MDin fam c f) (∏ f, h2Q3MDout fam pol smp c f) ≤ N := by
    refine max_le ?_ ?_
    · refine hPin.trans ?_; rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
    · refine hPout.trans ?_; rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hA : count*(F+1) ≤ N := by
    calc count*(F+1) ≤ 2^(3*S)*2^(S+1) := Nat.mul_le_mul (hcount.trans h5)
          (by have := Nat.lt_two_pow_self (n := S+1); have := hF2; omega)
      _ ≤ N := by rw [← pow_add, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hC : F*(fam.L+1) ≤ N := by
    calc F*(fam.L+1) ≤ 2^S*2^ℓ := Nat.mul_le_mul hF2 (hL.trans hl2)
      _ ≤ N := by rw [← pow_add, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hNpos : 1 ≤ N := by rw [hN]; exact Nat.one_le_two_pow
  have hS' : S ≤ N := hS2.trans (by rw [hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)]))
  have hD' : 2^S*(2^9*X) ≤ N := by
    have : 2^S*(2^9*X) = 2^(S+9+(ℓ*(S+1)+3*S+6)) := by rw [hX]; ring
    rw [this, hN]; exact hp2 _ _ (by linarith [Nat.zero_le (ℓ*S)])
  have hfin : 2^((4*ℓ+40)*(S+1)) = 2^((4*ℓ+35)*(S+1))*2^(5*(S+1)) := by
    rw [← pow_add]; congr 1; ring
  have h32 : 32 ≤ 2^(5*(S+1)) := by
    calc 32 = 2^5 := by norm_num
      _ ≤ _ := hp2 _ _ (by omega)
  have hCtx : F*h2Q3SCtxW fam.L ≤ 2^S*(2^9*X) := by
    refine le_trans ?_ hD
    have : ∑ f : Fin F, h2Q3SCtxW fam.L ≤ ∑ f, (h2Q3SCtxW fam.L+((fam.U f).n+(fam.U f).L+8)+8+
      ((fam.U f).catalog (fam.uact pol c f).j).length*(5^(fam.U f).n+h2Q3MDin fam c f)+
      h2Q3MScr (fam.U f).n fam.L) := Finset.sum_le_sum fun f _ => by omega
    simpa using this
  unfold h2Q3MWs
  rw [hfin, ← hN]
  have : ∑ f, (fam.U f).n = S := hsum
  nlinarith [Nat.mul_le_mul_left N h32]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: atoms of the marg record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_base_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    0 < o.F ∧ H2MGeoCap C o.G ∧ 0 < o.T ∧
    (∀ τ, ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp) ∧
    (∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax) ∧
    H2ADictCellCap o.D mem o.rd ∧ @Fintype.card o.D.I o.D.fin = h2QSites x hp := by
  obtain ⟨-, -, -, hB, -⟩ := h
  obtain ⟨-, hD, hLn, -⟩ := hB
  obtain ⟨hF, hNat, hCap, hCell, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hgeo⟩ := hNat
  refine ⟨hF, hCap, ?_, ?_, hLn, hCell, ?_⟩
  · by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  · intro τ
    obtain ⟨φ, -⟩ := h2q3nsm_geoEquiv o.G e mem live geo _ hgeo τ
    have := Fintype.card_congr φ
    simpa using this
  · letI := o.D.fin
    rw [Fintype.card_congr e, Fintype.card_fin]

theorem h2q3mm_routes_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    o.ng ≤ ∑ z, (o.rl z).length ∧ (∑ z, (o.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    o.NC = (o.nmax+1)^(o.F*(o.L+1)) := by
  obtain ⟨-, -, -, -, -, -, -, -, hR, hNC⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsurj, -, hP, -⟩ := hR
  exact ⟨h2q3nsm_ng_le o.rl hsurj, hP, hNC⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_caps`: the work and cells, arithmetic
-/

namespace APSPResearch
namespace Frontier

set_option exponentiation.threshold 30000

noncomputable section


/-- the common scalar facts -/
structure H2Q3MCapScal (Q ℓ S n L F T NC : ℕ) : Prop where
  hQ : 1 ≤ Q
  hn : n+1 ≤ Q
  hS : S+1 ≤ 2^7*Q
  h5 : 5^S ≤ 2^144*Q^36
  hL : L+1 ≤ ℓ
  hF : F ≤ S
  hT : T*NC ≤ n+S+1
  hNC : 1 ≤ NC

theorem h2q3mm_pb_2S {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC) :
    h2q3nsmPB Q 145 36 (2^(S+1)) := by
  unfold h2q3nsmPB
  have : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have h5 := h.h5
  calc 2^(S+1) = 2*2^S := by ring
    _ ≤ 2*(2^144*Q^36) := by omega
    _ = _ := by ring

theorem h2q3mm_pb_lin {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC) :
    h2q3nsmPB Q 8 1 (n+S+1) := by
  unfold h2q3nsmPB
  have := h.hS; have := h.hn; have := h.hQ
  calc n+S+1 ≤ 2^7*Q+Q := by omega
    _ ≤ 2^8*Q^1 := by norm_num; omega

/-- the fill work -/
theorem h2q3mm_work_pb {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC)
    (ng P tags cols mw : ℕ) (hng : ng ≤ P) (hP : P ≤ 2^64*Q^32)
    (htc : tags*cols ≤ 2^4096*Q^4096)
    (hmw : mw ≤ (n+S+1)*(3*(2^((4*ℓ+24)*(S+1)))^3)*(tags*cols)) :
    h2q3nsmPB Q (1800*ℓ+20000) (432*ℓ+7000) ((L+2)^3*mw+ng+T*NC*(F*(L+1)+1)+T*(S+F+1)+1) := by
  unfold h2q3nsmPB
  have hQ := h.hQ
  have pB := h2q3mm_pb_2S h
  have pl := h2q3mm_pb_lin h
  have pM : h2q3nsmPB Q (145*(3*(4*ℓ+24))) (36*(3*(4*ℓ+24))) ((2^((4*ℓ+24)*(S+1)))^3) := by
    have := h2q3nsmPB_pow (3*(4*ℓ+24)) pB
    have e : (2^((4*ℓ+24)*(S+1)))^3 = (2^(S+1))^(3*(4*ℓ+24)) := by
      rw [← pow_mul, ← pow_mul]; congr 1; ring
    rw [e]; exact this
  have p3 : h2q3nsmPB Q 2 0 3 := h2q3nsmPB_const (by norm_num) hQ
  have pt : h2q3nsmPB Q 4096 4096 (tags*cols) := htc
  have pw := h2q3nsmPB_mul (h2q3nsmPB_mul pl (h2q3nsmPB_mul p3 pM)) pt
  have pLc : h2q3nsmPB Q (3*ℓ) 0 ((L+2)^3) := by
    refine h2q3nsmPB_const ?_ hQ
    have h1 : L+2 ≤ 2^ℓ := by
      have := Nat.lt_two_pow_self (n := ℓ); have := h.hL; omega
    calc (L+2)^3 ≤ (2^ℓ)^3 := Nat.pow_le_pow_left h1 3
      _ = 2^(3*ℓ) := by rw [← pow_mul]; congr 1; ring
  have pmw := h2q3nsmPB_mul pLc (h2q3nsmPB_le hmw pw)
  have png : h2q3nsmPB Q 64 32 ng := hng.trans hP
  -- T*NC*(F(L+1)+1)
  have hFL : F*(L+1)+1 ≤ 2^(7+ℓ)*Q := by
    have h1 : F*(L+1) ≤ S*ℓ := Nat.mul_le_mul h.hF (by have := h.hL; omega)
    have h2 : ℓ ≤ 2^ℓ := Nat.lt_two_pow_self.le
    have h3 := h.hS
    have h4 := Nat.mul_le_mul_left S h2
    have h6 : 1 ≤ 2^ℓ := Nat.one_le_two_pow
    have : S*ℓ+1 ≤ (S+1)*2^ℓ := by nlinarith
    calc F*(L+1)+1 ≤ (S+1)*2^ℓ := by omega
      _ ≤ (2^7*Q)*2^ℓ := Nat.mul_le_mul h3 le_rfl
      _ = _ := by ring
  have pTN : h2q3nsmPB Q (8+(7+ℓ)) (1+1) (T*NC*(F*(L+1)+1)) :=
    h2q3nsmPB_mul (h2q3nsmPB_le h.hT pl) (a' := 7+ℓ) (b' := 1) (y' := _)
      (by unfold h2q3nsmPB; simpa using hFL)
  have hTle : T ≤ n+S+1 := le_trans (Nat.le_mul_of_pos_right _ h.hNC) h.hT
  have hSF : S+F+1 ≤ 2^8*Q := by have := h.hF; have := h.hS; omega
  have pT2 : h2q3nsmPB Q (8+8) (1+1) (T*(S+F+1)) :=
    h2q3nsmPB_mul (h2q3nsmPB_le hTle pl) (by unfold h2q3nsmPB; simpa using hSF)
  have p1 : h2q3nsmPB Q 0 0 1 := h2q3nsmPB_const (by norm_num) hQ
  -- combine
  have l1 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pmw
  have l2 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) png
  have l3 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pTN
  have l4 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pT2
  have l5 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) p1
  unfold h2q3nsmPB at l1 l2 l3 l4 l5
  have e : 2^(1800*ℓ+20000) = 2^(1800*ℓ+19990)*2^10 := by rw [← pow_add]
  rw [e]
  have : 0 ≤ 2^(1800*ℓ+19990)*Q^(432*ℓ+7000) := Nat.zero_le _
  nlinarith

/-- the fill cells -/
theorem h2q3mm_cells_pb {Q ℓ S n L F T NC : ℕ} (h : H2Q3MCapScal Q ℓ S n L F T NC)
    (ng P tags cols K sp : ℕ) (hng : ng ≤ P) (hP : P ≤ 2^64*Q^32)
    (htc : tags*cols ≤ 2^4096*Q^4096)
    (hK : K ≤ (n+S+1)*(2^((4*ℓ+24)*(S+1)))*tags)
    (hsp : sp ≤ 2^((4*ℓ+40)*(S+1))) :
    h2q3nsmPB Q (1800*ℓ+20000) (432*ℓ+7000) (3+4*ng+K*cols+(10+T*F)+sp) := by
  have hQ := h.hQ
  have pB := h2q3mm_pb_2S h
  have pl := h2q3mm_pb_lin h
  have pM : h2q3nsmPB Q (145*(4*ℓ+24)) (36*(4*ℓ+24)) (2^((4*ℓ+24)*(S+1))) := by
    have := h2q3nsmPB_pow (4*ℓ+24) pB
    have e : 2^((4*ℓ+24)*(S+1)) = (2^(S+1))^(4*ℓ+24) := by
      rw [← pow_mul]; congr 1; ring
    rw [e]; exact this
  have pt : h2q3nsmPB Q 4096 4096 (tags*cols) := htc
  have pk := h2q3nsmPB_mul (h2q3nsmPB_mul pl pM) pt
  have pk' : h2q3nsmPB Q _ _ (K*cols) := h2q3nsmPB_le (by
    calc K*cols ≤ (n+S+1)*(2^((4*ℓ+24)*(S+1)))*tags*cols := Nat.mul_le_mul_right _ hK
      _ = (n+S+1)*(2^((4*ℓ+24)*(S+1)))*(tags*cols) := by ring) pk
  have psp : h2q3nsmPB Q (145*(4*ℓ+40)) (36*(4*ℓ+40)) sp := by
    have := h2q3nsmPB_pow (4*ℓ+40) pB
    have e : 2^((4*ℓ+40)*(S+1)) = (2^(S+1))^(4*ℓ+40) := by
      rw [← pow_mul]; congr 1; ring
    exact hsp.trans (by rw [e]; exact this)
  have hTle : T ≤ n+S+1 := le_trans (Nat.le_mul_of_pos_right _ h.hNC) h.hT
  have pTF : h2q3nsmPB Q (8+8) (1+1) (T*F) :=
    h2q3nsmPB_mul (h2q3nsmPB_le hTle pl) (by
      unfold h2q3nsmPB; have := h.hF; have := h.hS
      calc F ≤ 2^8*Q^1 := by rw [pow_one]; omega)
  have png : h2q3nsmPB Q 64 32 ng := hng.trans hP
  have p1 : h2q3nsmPB Q 4 0 (3+10) := h2q3nsmPB_const (by norm_num) hQ
  have l1 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pk'
  have l2 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) png
  have l3 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) pTF
  have l4 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) psp
  have l5 := h2q3nsmPB_mono hQ (a' := 1800*ℓ+19990) (b' := 432*ℓ+7000) (by omega) (by omega) p1
  unfold h2q3nsmPB at l1 l2 l3 l4 l5
  unfold h2q3nsmPB
  have e : 2^(1800*ℓ+20000) = 2^(1800*ℓ+19990)*2^10 := by rw [← pow_add]
  rw [e]
  have : 0 ≤ 2^(1800*ℓ+19990)*Q^(432*ℓ+7000) := Nat.zero_le _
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
# `h2Q3M_caps`, conjuncts 1-5 (conjunct 6, the keys·cols volume, is not derivable from `o.Rec`)
-/

set_option exponentiation.threshold 30000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3mm_card_cls {F : ℕ} (fam : UnitFam F) :
    Fintype.card fam.Cls = (fam.nmax+1)^(F*(fam.L+1)) := by
  simp only [UnitFam.Cls, Fintype.card_fun, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

theorem h2q3mm_caps5 (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3MFillCells o.G C o.sel o.smp o.O o.ng ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∀ t < o.D.tags, ∀ r < o.D.count, ∀ k' < o.D.cols,
        (o.D.count+1)*((mem (o.D.cell t r k')).natAbs+1) ≤
          polyBound s k (foldedScratchOracleTask.pars x)) := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  obtain ⟨sS, kS, hSC⟩ := h2Q3S_caps_done C
  refine ⟨OW+(ℓ+56)*(ℓ+40)+1800*ℓ+20000+sS+1, 500*ℓ+7000+kS, ?_⟩
  intro lim x _ hp hn source plan b hb mem live o hRec
  classical
  have hRec' := hRec
  obtain ⟨hF0, hGC, hT0, hsum, hLn, hCell, hI⟩ := h2q3mm_base_facts o hRec
  obtain ⟨hngle, hP, hNC⟩ := h2q3mm_routes_facts o hRec
  have hSmp : H2Q3OSmpGood C Nb o.G o.sel o.smp := hRec.2.2.2.2.2.2.2.1
  obtain ⟨hFS, hLT⟩ := hGC
  have hQg := h2q3nsm_Q_ge x
  obtain ⟨hs8, h5⟩ := h2q3kc_sizes x hp _ hQg.2
  have hcnt : o.D.count ≤ 5^(h2QSites x hp) := hI ▸ h2q3kc_count_le o.D
  have hcnt1 := h2q3kc_count_pos o.D
  have hτ0 : Fin o.T := ⟨0, hT0⟩
  have hLℓ : o.L+1 ≤ ℓ := by have := (hLT hτ0).1; rwa [(hLn hτ0).1, ← hℓ] at this
  have hTNC : o.T*o.NC ≤ x.n+h2QSites x hp+1 := by
    rw [hNC]
    have := (hLT hτ0).2
    rwa [(hLn hτ0).2, (hLn hτ0).1] at this
  have hNC1 : 1 ≤ o.NC := by rw [hNC]; exact Nat.one_le_pow _ _ (by omega)
  have hsc : H2Q3MCapScal ((foldedScratchOracleTask.pars x).map (·+1)).prod ℓ (h2QSites x hp)
      x.n o.L o.F o.T o.NC :=
    ⟨h2q3nsm_Q_pos _, hQg.1, by omega, h5, hLℓ, hFS, hTNC, hNC1⟩
  have hn' : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp := fun τ f => by
    rw [← hsum τ]
    exact Finset.single_le_sum (f := fun f => ((o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  have hLall : ∀ τ, (o.G.fam τ).L+1 ≤ ℓ := fun τ => by
    have := (hLT τ).1; rwa [← hℓ] at this
  have hNcl : ∑ τ, Fintype.card (o.G.fam τ).Cls ≤ x.n+h2QSites x hp+1 := by
    refine le_trans (le_of_eq ?_) hTNC
    simp_rw [h2q3mm_card_cls, (hLn _).1, (hLn _).2, ← hNC]
    simp
  have hSl : ∀ τ c f p, (o.smp τ c f p).length ≤ 2*25^((o.G.fam τ).U f).n := fun τ c f p => by
    have := hSmp.2.1 τ c f p
    have h1 : 5^((o.G.fam τ).U f).n ≤ 25^((o.G.fam τ).U f).n := Nat.pow_le_pow_left (by norm_num) _
    have h2 : 5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n = 25^((o.G.fam τ).U f).n := by
      rw [← mul_pow]; norm_num
    omega
  have hmw := h2q3mm_margWork_le C o.G o.sel o.smp o.hreq o.entC ℓ (x.n+h2QSites x hp+1) hSl hsum
    hFS hLall (hcnt.trans (le_refl _)) hNcl
  have htc : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 4096 4096 (o.D.tags*o.D.cols) := by
    unfold h2q3nsmPB
    have h1 := hCell.2.2
    have h2 : o.D.tags*o.D.cols ≤ o.D.tags*(o.D.cols*o.D.count) := by
      calc o.D.tags*o.D.cols = o.D.tags*(o.D.cols*1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcnt1)
    exact (h2.trans h1).trans (h2Q3_polyBound_n_le _ _ x)
  have hPb : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 64 32 (∑ z, (o.rl z).length) :=
    hP.trans (h2Q3_polyBound_n_le _ _ x)
  have hngP := hngle
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h2q3mm_work_pb hsc o.ng _ o.D.tags o.D.cols _ hngle hPb htc hmw
    have hNCu : ∀ τ, h2Q3NC (o.G.fam τ) = o.NC := fun τ => by
      unfold h2Q3NC; rw [(hLn τ).1, (hLn τ).2, hNC]
    have hSW : h2Q3SmpWork o.G o.NC ≤ polyBound sS kS (foldedScratchOracleTask.pars x) :=
      hSC o.G o.NC o.L ⟨hFS, hLT⟩ (fun τ => (hLn τ).1) hNCu hn' |>.1
    have h2 := h2q3nsmPB_add (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (show 1800*ℓ+20000 ≤ 1800*ℓ+20000+sS by omega)
      (show 432*ℓ+7000 ≤ 432*ℓ+7000+kS by omega) this)
      (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (show sS ≤ 1800*ℓ+20000+sS by omega)
      (show kS ≤ 432*ℓ+7000+kS by omega) (show h2q3nsmPB _ sS kS _ from hSW))
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h2)
  · have hK := h2q3mm_keys_le C o.G o.sel o.smp o.hreq o.entC ℓ (h2QSites x hp) hSl hsum
      (fun τ => by have := hLall τ; omega)
    have hM : ∀ τ : Fin o.T, 2^((2*ℓ+12)*(h2QSites x hp+o.F)) ≤ 2^((4*ℓ+24)*(h2QSites x hp+1)) :=
      fun τ => Nat.pow_le_pow_right (by norm_num) (by
        have := Nat.mul_le_mul_left (2*ℓ+12) (show h2QSites x hp+o.F ≤ 2*(h2QSites x hp+1) by omega)
        calc _ ≤ (2*ℓ+12)*(2*(h2QSites x hp+1)) := this
          _ = _ := by ring)
    have hK' : ∑ g, o.O.keys g ≤
        (x.n+h2QSites x hp+1)*(2^((4*ℓ+24)*(h2QSites x hp+1)))*o.D.tags := by
      refine hK.trans (Nat.mul_le_mul_right _ ?_)
      calc ∑ τ, Fintype.card (o.G.fam τ).Cls*2^((2*ℓ+12)*(h2QSites x hp+o.F))
          ≤ ∑ τ, Fintype.card (o.G.fam τ).Cls*2^((4*ℓ+24)*(h2QSites x hp+1)) :=
            Finset.sum_le_sum fun τ _ => Nat.mul_le_mul_left _ (hM τ)
        _ = (∑ τ, Fintype.card (o.G.fam τ).Cls)*2^((4*ℓ+24)*(h2QSites x hp+1)) := by
            rw [Finset.sum_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ hNcl
    have hsp : (Finset.univ.sup fun τ : Fin o.T => Finset.univ.sup fun c : (o.G.fam τ).Cls =>
        (h2Q3MWs (o.G.fam τ) (selPolicy C (o.sel τ)) (o.smp τ) c o.D.count+o.F*h2Q3SCtxW (o.G.fam τ).L+
          o.F*((o.G.fam τ).L+1))) ≤
        2^((4*ℓ+40)*(h2QSites x hp+1)) := by
      refine Finset.sup_le fun τ _ => Finset.sup_le fun c _ => ?_
      exact h2q3mm_Ws_le _ _ _ c o.D.count ℓ _ (hn' τ) (hsum τ) hFS (hLall τ) hcnt
    have := h2q3mm_cells_pb hsc o.ng _ o.D.tags o.D.cols _ _ hngle hPb htc hK' hsp
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) this)
  · have h5' : 5^(h2QSites x hp+1) ≤ 2^147*((foldedScratchOracleTask.pars x).map (·+1)).prod^36 := by
      calc 5^(h2QSites x hp+1) = 5*5^(h2QSites x hp) := by ring
        _ ≤ 5*(2^144*((foldedScratchOracleTask.pars x).map (·+1)).prod^36) :=
            Nat.mul_le_mul_left _ h5
        _ ≤ 8*(2^144*((foldedScratchOracleTask.pars x).map (·+1)).prod^36) :=
            Nat.mul_le_mul_right _ (by norm_num)
        _ = _ := by ring
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h5')
  · intro hT
    obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
    have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
      rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hLℓ
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · have := Nat.mul_le_mul_left (ℓ+56) (show ℓ+23 ≤ ℓ+40 by omega)
      omega
    · omega
  · intro t ht r hr k' hk'
    have h1 := hCell.cell ht hr hk'
    have h2 : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 4096 4096 _ :=
      h1.trans (h2Q3_polyBound_n_le _ _ x)
    exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono (h2q3nsm_Q_pos _) (by omega) (by omega) h2)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routeCount`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Cnt

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

theorem h2q3nmr_rc_count (z : Fin (h2QReqs x hp)) (ie : List (List ℤ)) (hnd : ie.Nodup)
    (hie : ∀ e, e ∈ ie ↔ h2Q3NRte o z e)
    (B : Fin o.F → ℕ)
    (hB : ∀ c f p, (o.smp (o.tau z) c f p).length ≤ B f) :
    ie.length ≤ Fintype.card ((o.G.fam (o.tau z)).Cls) * ∏ f, B f := by
  classical
  let A : (o.G.fam (o.tau z)).Cls → ∀ f : Fin o.F, Finset (Word ((o.G.fam (o.tau z)).U f).n) := fun c f =>
    match (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
    | none => ∅
    | some p => (o.smp (o.tau z) c f p).toFinset
  let Dsc : (Σ c : (o.G.fam (o.tau z)).Cls, ∀ f : Fin o.F, Word ((o.G.fam (o.tau z)).U f).n) → List ℤ :=
    fun cw => h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ cw.1)
      (fun f => match (o.act (o.tau z) cw.1 f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with
        | none => -1
        | some p => ((p.val : ℕ) : ℤ))
      (fun f => (h2Q3WordCode (cw.2 f) : ℤ))
  let S : Finset (Σ c : (o.G.fam (o.tau z)).Cls, ∀ f : Fin o.F, Word ((o.G.fam (o.tau z)).U f).n) :=
    (Finset.univ : Finset ((o.G.fam (o.tau z)).Cls)).sigma fun c => Fintype.piFinset (A c)
  have hsub : ie.toFinset ⊆ S.image Dsc := by
    intro e he
    rw [List.mem_toFinset, hie] at he
    obtain ⟨c, hv, p, ω, rfl, hf⟩ := he
    rw [Finset.mem_image]
    refine ⟨⟨c, ω⟩, ?_, ?_⟩
    · simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      intro f
      simp only [A, (hf f).1]
      exact List.mem_toFinset.2 (hf f).2.1
    · simp only [Dsc]
      congr 1
      funext f
      simp only [(hf f).1]
  have h1 : ie.length = ie.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : S.card ≤ Fintype.card ((o.G.fam (o.tau z)).Cls) * ∏ f, B f := by
    simp only [S, Finset.card_sigma, Fintype.card_piFinset]
    calc ∑ c : (o.G.fam (o.tau z)).Cls, ∏ f, (A c f).card ≤ ∑ c : (o.G.fam (o.tau z)).Cls, ∏ f, B f := by
          refine Finset.sum_le_sum fun c _ => Finset.prod_le_prod' fun f _ => ?_
          simp only [A]
          split
          · simp
          · exact (List.toFinset_card_le _).trans (hB _ _ _)
      _ = _ := by simp
  calc ie.length = ie.toFinset.card := h1
    _ ≤ (S.image Dsc).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le
    _ ≤ _ := h2

end Cnt

theorem h2q3nmr_rc_sites (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp ≤ 21*mid x hp+2 := by
  have hm : mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((mid x hp : ℕ) : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) := by
      nlinarith [(Nat.cast_nonneg (mid x hp) : (0 : ℝ) ≤ mid x hp)]
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hc := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
  have e : h2QSites x hp = 2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    unfold h2QSites outer
    omega
  rw [e]
  have h0 : (0 : ℝ) ≤ mid x hp := by positivity
  have : ((2*⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤ ((21*mid x hp+2 : ℕ) : ℝ) := by
    push_cast
    linarith
  exact_mod_cast this

theorem h2q3nmr_rc_mid (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hsp : (x.s*x.p)^4 ≤ x.n) :
    (1 ≤ mid x hp → 2^(8*(mid x hp-1)) ≤ x.n) ∧ (mid x hp = 1 → 16 ≤ x.n) := by
  have e : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
  constructor
  · intro h1
    rw [e] at h1 ⊢
    have h2 : 1 < x.s*x.p := by
      by_contra hc
      have : Nat.clog 4 (x.s*x.p) = 0 := Nat.clog_of_right_le_one (by omega) _
      omega
    have h3 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h2
    have h4 : (4^(Nat.clog 4 (x.s*x.p)-1))^4 ≤ (x.s*x.p)^4 := Nat.pow_le_pow_left h3.le _
    calc 2^(8*(Nat.clog 4 (x.s*x.p)-1)) = (4^(Nat.clog 4 (x.s*x.p)-1))^4 := by
          rw [← pow_mul, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
      _ ≤ _ := h4.trans hsp
  · intro h1
    rw [e] at h1
    have h2 : 1 < x.s*x.p := by
      by_contra hc
      have : Nat.clog 4 (x.s*x.p) = 0 := Nat.clog_of_right_le_one (by omega) _
      omega
    have : 2^4 ≤ (x.s*x.p)^4 := Nat.pow_le_pow_left h2 _
    omega

theorem h2Q3N_routeCount_done : stub_pi% @h2Q3N_routeCount.stmt := by
  intro C Q Nb M ε ps lim x _ hp hn source plan b hb mem live o ho ie hie
  classical
  obtain ⟨hF0, hcap, hT0, hsum, hL⟩ := h2q3nsm_base_facts o ho
  obtain ⟨-, -, -, hB, -, -, -, hSG, -⟩ := ho
  obtain ⟨-, hD, -, -⟩ := hB
  obtain ⟨-, hNat, -, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, hAt, -, -⟩ := hNat
  obtain ⟨ctx, -, -, -, hctx, -⟩ := hAt
  obtain ⟨-, hsp⟩ := h2Q3K_guard_done hctx
  obtain ⟨hmid1, hmid2⟩ := h2q3nmr_rc_mid x hp hsp
  have hS := h2q3nmr_rc_sites x hp
  have hR : h2QReqs x hp ≤ 89*x.n^4 := h2q3ctk_slab_le hp hn hsp
  have hper : ∀ z, (ie z).length ≤ (x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp)) := by
    intro z
    have hnd := (hie z).1
    have hcnt := h2q3nmr_rc_count o z (ie z) hnd (hie z).2
      (fun f => 5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
        5^((o.G.fam (o.tau z)).U f).n) (fun c f p => hSG.2.1 _ c f p)
    refine hcnt.trans (Nat.mul_le_mul ?_ ?_)
    · have hc1 : Fintype.card ((o.G.fam (o.tau z)).Cls) =
          ((o.G.fam (o.tau z)).nmax+1)^(o.F*((o.G.fam (o.tau z)).L+1)) := by
        simp [Fintype.card_pi, ← pow_mul, mul_comm]
      rw [hc1]
      have hT : 0 < o.T := Nat.pos_of_ne_zero fun h => by
        have := (o.tau z).2; omega
      have h1 := (hcap.2 (o.tau z)).2
      exact le_trans (Nat.le_mul_of_pos_left _ hT) h1
    · calc ∏ f, (5^((o.G.fam (o.tau z)).U f).n+5^((o.G.fam (o.tau z)).U f).n*
            5^((o.G.fam (o.tau z)).U f).n) ≤ ∏ f : Fin o.F, (2*25^((o.G.fam (o.tau z)).U f).n) := by
            refine Finset.prod_le_prod' fun f _ => ?_
            have : 5^((o.G.fam (o.tau z)).U f).n ≤ 25^((o.G.fam (o.tau z)).U f).n :=
              Nat.pow_le_pow_left (by norm_num) _
            have e2 : 5^((o.G.fam (o.tau z)).U f).n*5^((o.G.fam (o.tau z)).U f).n =
                25^((o.G.fam (o.tau z)).U f).n := by rw [← mul_pow]; norm_num
            omega
        _ = 2^o.F*25^(h2QSites x hp) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_pow_eq_pow_sum]
            have := hsum (o.tau z)
            rw [this]
  have htot : (∑ z, (ie z).length) ≤
      h2QReqs x hp*((x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp))) := by
    calc (∑ z, (ie z).length) ≤ ∑ z : Fin (h2QReqs x hp),
          ((x.n+h2QSites x hp+1)*(2^o.F*25^(h2QSites x hp))) :=
          Finset.sum_le_sum fun z _ => hper z
      _ = _ := by simp
  refine htot.trans ?_
  have hpb : polyBound 64 32 [x.n] = 2^64*(x.n+1)^32 := by
    unfold polyBound; simp
  rw [hpb]
  exact h2q3nmr_rc_num x.n (mid x hp) (h2QSites x hp) o.F _ hn hS hcap.1 hR hmid1 hmid2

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
open APSPResearch.Mix

noncomputable section

/-- The fitting raw keys of a unit group inject into the subsets of its sites. -/
theorem h2q3mv_keyfits_card (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) :
    Nat.card {κ : UnitAct.RawKey U // A.KeyFits ρ p ω κ} ≤ 2^U.n := by
  classical
  let Ψ : {κ : UnitAct.RawKey U // A.KeyFits ρ p ω κ} → Finset (Fin U.n) :=
    fun κ => Finset.univ.filter fun i => κ.1.1 i ≠ none
  have hinj : Function.Injective Ψ := by
    rintro ⟨κ, f1⟩ ⟨κ', f2⟩ h
    apply Subtype.ext
    apply Prod.ext
    · funext i
      have hi := Finset.ext_iff.mp h i
      simp only [Ψ, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rcases e : κ.1 i with _ | l
      · rcases e' : κ'.1 i with _ | l'
        · rfl
        · exact absurd (hi.mpr (by rw [e']; simp)) (by rw [e]; simp)
      · rcases e' : κ'.1 i with _ | l'
        · exact absurd (hi.mp (by rw [e]; simp)) (by rw [e']; simp)
        · have a1 := f1.2.1 i l e
          have a2 := f2.2.1 i l' e'
          rw [a1] at a2
          exact congrArg some (Option.some.inj a2)
    · funext d
      by_cases hd : d.val < A.j
      · exact Fin.ext ((f1.2.2.2.1 d hd).trans (f2.2.2.2.1 d hd).symm)
      · rw [f1.2.2.2.2 d (by omega), f2.2.2.2.2 d (by omega)]
  have := Nat.card_le_card_of_injective Ψ hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_finset] using this

/-- A unit system's key type has at most `2^n+1` keys. -/
theorem h2q3mv_unit_keys (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (g : A.Grp S) : Nat.card ((A.unitSys ρ S).K g) ≤ 2^U.n+1 := by
  classical
  show Nat.card (Option {κ : UnitAct.RawKey U // A.FitsG ρ S g κ}) ≤ _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  rcases g with _ | ⟨p, ω⟩
  · have : IsEmpty {κ : UnitAct.RawKey U // A.FitsG ρ S none κ} := ⟨fun ⟨_, h⟩ => h⟩
    rw [Nat.card_of_isEmpty]
    simp
  · have := h2q3mv_keyfits_card U A ρ p ω.1
    exact Nat.add_le_add_right this 1

/-- Per class group: at most `∏ (2^{n_f}+1)` keys. -/
theorem h2q3mv_class_keys {F : ℕ} (fam : UnitFam F) (anchor : ℕ) (pol : fam.Policy)
    (smp : fam.Smp pol) (c : fam.Cls) (u : (fam.classSys anchor pol smp c).G) :
    Nat.card ((fam.classSys anchor pol smp c).K u) ≤ ∏ f, (2^(fam.U f).n+1) := by
  have key : ∀ (P : Prop) {_ : Decidable P} (S₁ S₂ : MixSys fam.UW fam.UW) (B : ℕ),
      (∀ g, Nat.card (S₁.K g) ≤ B) → (∀ g, Nat.card (S₂.K g) ≤ B) →
      ∀ g, Nat.card ((if P then S₁ else S₂).K g) ≤ B := by
    intro P _ S₁ S₂ B h₁ h₂
    by_cases h : P
    · rw [if_pos h]; exact h₁
    · rw [if_neg h]; exact h₂
  revert u
  unfold UnitFam.classSys
  refine key _ _ _ _ (fun u => ?_) (fun u => ?_)
  · show Nat.card (∀ f, ((fam.uact pol c f).unitSys (fam.clsρ c f) (smp c f)).K (u f)) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod' fun f _ => h2q3mv_unit_keys _ _ _ _ (u f)
  · have h1 : Nat.card ((MixSys.empty fam.UW fam.UW).K u) ≤ 1 := by
      show Nat.card Unit ≤ 1
      simp
    exact h1.trans (Finset.one_le_prod' fun f _ => by have := Nat.one_le_two_pow (n := (fam.U f).n); omega)

/-- Every group of the explicit owner has at most `2^(S+F)` keys. -/
theorem h2q3mv_owner_keys (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (S : ℕ) (hsum : ∀ τ, ∑ f, ((G.fam τ).U f).n = S)
    (g : Fin (h2Q3Owner C G sel smp hreq entC).groups) :
    (h2Q3Owner C G sel smp hreq entC).keys g ≤ 2^(S+F) := by
  unfold H2MOwner.keys
  rw [← @Nat.card_eq_fintype_card _ ((h2Q3Owner C G sel smp hreq entC).finK g)]
  show Nat.card ((ownerSys C G sel smp hreq).K ((Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g)) ≤ _
  generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g'
  rcases g' with ⟨⟨τ, c, u⟩, t⟩
  have h1 := h2q3mv_class_keys (G.fam τ) D.anchor (selPolicy C (sel τ)) (smp τ) c u
  refine le_trans ?_ (h1.trans ?_)
  · exact le_rfl
  · calc ∏ f, (2^((G.fam τ).U f).n+1) ≤ ∏ f : Fin F, 2^(((G.fam τ).U f).n+1) :=
          Finset.prod_le_prod' fun f _ => by
            rw [pow_succ]; have := Nat.one_le_two_pow (n := ((G.fam τ).U f).n); omega
      _ = 2^(S+F) := by
          rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, hsum τ]; simp


theorem h2q3mv_num' (a K ng cols : ℕ) (ha : 1 ≤ a) (hK : K ≤ 2^46*a^6) (hng : ng ≤ 2^64*a^32)
    (hcols : cols ≤ 2^4096*a^4096) : ng*K*cols ≤ 2^h2Q3VolK*a^h2Q3VolK := by
  have e1 : (2^64*a^32)*(2^46*a^6)*(2^4096*a^4096) = (2^64*2^46*2^4096)*(a^32*a^6*a^4096) := by
    simp only [mul_assoc, mul_left_comm]
  have e2 : (2:ℕ)^64*2^46*2^4096 = 2^4206 := by rw [← pow_add, ← pow_add]
  have e3 : a^32*a^6*a^4096 = a^4134 := by rw [← pow_add, ← pow_add]
  calc ng*K*cols ≤ (2^64*a^32)*(2^46*a^6)*(2^4096*a^4096) :=
        Nat.mul_le_mul (Nat.mul_le_mul hng hK) hcols
    _ = 2^4206*a^4134 := by rw [e1, e2, e3]
    _ ≤ 2^h2Q3VolK*a^h2Q3VolK := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by simp [h2Q3VolK, h2Q3ValK]))
        (Nat.pow_le_pow_right ha (by simp [h2Q3VolK, h2Q3ValK]))

theorem h2q3mv_K (n m S F : ℕ) (hS : S ≤ 21*m+2) (hF : F ≤ S)
    (hmid : 1 ≤ m → 2^(8*(m-1)) ≤ n) : 2^(S+F) ≤ 2^46*(n+1)^6 := by
  have h1 : 2^(S+F) ≤ 2^(42*m+4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine h1.trans ?_
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0
    have : 1 ≤ (n+1)^6 := Nat.one_le_pow _ _ (by omega)
    have h4 : (2:ℕ)^(42*0+4) ≤ 2^46 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
    calc (2:ℕ)^(42*0+4) ≤ 2^46*1 := by rw [Nat.mul_one]; exact h4
      _ ≤ 2^46*(n+1)^6 := Nat.mul_le_mul le_rfl this
  · have h2 := hmid hm
    have e : 42*m+4 = 46+42*(m-1) := by omega
    rw [e, pow_add]
    refine Nat.mul_le_mul le_rfl ?_
    calc 2^(42*(m-1)) ≤ 2^(8*(m-1)*6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2^(8*(m-1)))^6 := by rw [pow_mul]
      _ ≤ (n+1)^6 := Nat.pow_le_pow_left (by omega) 6

/-- **The operand volume on every input**, from the marg record and the guard. -/
theorem h2q3mv_vol {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3MObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n] := by
  obtain ⟨-, hGC, -, hsum, -, hCell, -⟩ := h2q3mm_base_facts o h
  obtain ⟨hngle, hP, -⟩ := h2q3mm_routes_facts o h
  have hRec := h
  obtain ⟨-, -, -, hB, -⟩ := hRec
  obtain ⟨-, hD, -⟩ := hB
  obtain ⟨-, hNat, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, hAt, -, -⟩ := hNat
  obtain ⟨ctx, -, -, -, hctx, -⟩ := hAt
  obtain ⟨-, hsp⟩ := h2Q3K_guard_done hctx
  obtain ⟨hmid1, -⟩ := h2q3nmr_rc_mid x hp hsp
  have hS := h2q3nmr_rc_sites x hp
  have hpb : polyBound h2Q3VolK h2Q3VolK [x.n] = 2^h2Q3VolK*(x.n+1)^h2Q3VolK := by unfold polyBound; simp
  have hpb64 : polyBound 64 32 [x.n] = 2^64*(x.n+1)^32 := by unfold polyBound; simp
  have hpbV : polyBound h2Q3ValK h2Q3ValK [x.n] = 2^4096*(x.n+1)^4096 := by
    unfold polyBound h2Q3ValK; simp
  rw [hpb]
  rcases Nat.eq_zero_or_pos o.ng with h0 | hng0
  · have : (Finset.univ : Finset (Fin o.ng)) = ∅ := by
      rw [Finset.univ_eq_empty_iff]; rw [h0]; exact Fin.isEmpty'
    rw [this, Finset.sum_empty]; exact Nat.zero_le _
  -- a routed record has a request, so `tags > 0`
  have htags : 0 < o.D.tags := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hsurj, -⟩ := h.2.2.2.2.2.2.2.2.1
    obtain ⟨z, -⟩ := hsurj ⟨0, hng0⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (o.hreq z)
  have hcols : o.D.cols ≤ 2^4096*(x.n+1)^4096 := by
    have h3 := hCell.2.2
    rw [hpbV] at h3
    have hc1 := h2q3kc_count_pos o.D
    calc o.D.cols ≤ o.D.tags*(o.D.cols*o.D.count) := by
          calc o.D.cols ≤ o.D.cols*o.D.count := Nat.le_mul_of_pos_right _ hc1
            _ ≤ _ := Nat.le_mul_of_pos_left _ htags
      _ ≤ _ := h3
  have hk : ∀ s, o.O.keys (o.gs s) ≤ 2^(h2QSites x hp+o.F) := fun s =>
    h2q3mv_owner_keys C o.G o.sel o.smp o.hreq o.entC _ hsum (o.gs s)
  calc (∑ s, o.O.keys (o.gs s)*o.D.cols) ≤ ∑ _s : Fin o.ng, 2^(h2QSites x hp+o.F)*o.D.cols :=
        Finset.sum_le_sum fun s _ => Nat.mul_le_mul_right _ (hk s)
    _ = o.ng*2^(h2QSites x hp+o.F)*o.D.cols := by simp [Finset.sum_const, mul_assoc]
    _ ≤ _ := h2q3mv_num' (x.n+1) _ o.ng o.D.cols (by omega)
        (h2q3mv_K x.n (mid x hp) (h2QSites x hp) o.F hS hGC.1 hmid1)
        (hngle.trans (hP.trans hpb64.le)) hcols

end

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix
noncomputable section

/-- (M) `h2Q3M_caps`, conjuncts 1-5 from `h2q3mm_caps5` and the operand volume from `h2q3mv_vol`. -/
theorem h2Q3M_caps_done : stub_pi% @h2Q3M_caps.stmt := by
  intro C Q Nb M ε ps
  obtain ⟨s, k, h⟩ := h2q3mm_caps5 C Q Nb M ε ps
  refine ⟨s, k, fun lim x _ hp hn source plan b hb mem live o hRec => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := h lim x hp hn source plan b hb mem live o hRec
  exact ⟨h1, h2, h3, h4, h5, h2q3mv_vol o hRec⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Q3M_value`: unit level, the erased shells and the profile
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- The prefix history of a catalog prefix is in the depth-`j` catalog. -/
theorem h2q3mm_pre_mem {U : UnitSpec} (A : UnitAct U) (p : A.Pre) :
    A.pre p ∈ U.catalog A.j := List.get_mem _ _

/-- Resolved sites of the erased mask: the sum over the erased shells. -/
theorem h2q3mm_erased_res {U : UnitSpec} (A : UnitAct U) (p : A.Pre) (w : Word U.n) :
    resolvedIn (A.erased p) w =
      ∑ d : Fin (U.L+1), if d.val < A.j then resolvedIn (A.pshell p d) w else 0 := by
  have hsz : U.sizes A.j ≤ U.h := (U.hmono A.hj).trans U.hsize
  have hmem := h2q3mm_pre_mem A p
  have key : ∀ t, t ≤ A.j → resolvedIn (histLevel A.j (A.pre p) t) w =
      ∑ d : Fin (U.L+1), if d.val < t then resolvedIn (A.pshell p d) w else 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      have h0 : histLevel A.j (A.pre p) 0 = ∅ := by
        have := U.histLevel_card' A.j A.hj _ hmem 0 (Nat.zero_le _)
        rw [U.hzero] at this
        exact Finset.card_eq_zero.mp this
      simp [h0, resolvedIn]
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      have hsub : histLevel A.j (A.pre p) t ⊆ histLevel A.j (A.pre p) (t+1) :=
        U.histLevel_mono hsz hmem (Nat.le_succ _) ht
      have hu := Finset.union_sdiff_of_subset hsub
      have hres : resolvedIn (histLevel A.j (A.pre p) (t+1)) w =
          resolvedIn (histLevel A.j (A.pre p) t) w +
            resolvedIn (histLevel A.j (A.pre p) (t+1) \ histLevel A.j (A.pre p) t) w := by
        unfold resolvedIn
        conv_lhs => rw [← hu]
        rw [Finset.filter_union, Finset.card_union_of_disjoint]
        exact Finset.disjoint_filter_filter Finset.disjoint_sdiff
      have htL : t < U.L+1 := by have := A.hj; omega
      rw [hres, ih]
      have hp : A.pshell p ⟨t, htL⟩ = histLevel A.j (A.pre p) (t+1) \ histLevel A.j (A.pre p) t := rfl
      have : ∀ d : Fin (U.L+1), (if d.val < t+1 then resolvedIn (A.pshell p d) w else 0) =
          (if d.val < t then resolvedIn (A.pshell p d) w else 0) +
            (if d = ⟨t, htL⟩ then resolvedIn (A.pshell p ⟨t, htL⟩) w else 0) := by
        intro d
        by_cases h1 : d = ⟨t, htL⟩
        · subst h1; simp
        · have : d.val ≠ t := fun h => h1 (Fin.ext h)
          simp only [h1, ite_false]
          by_cases h2 : d.val < t
          · simp [h2, show d.val < t+1 by omega]
          · simp [h2, show ¬ d.val < t+1 by omega]
      rw [Finset.sum_congr rfl fun d _ => this d, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp [hp]
  have := key A.j le_rfl
  rw [← this]
  unfold UnitAct.erased UnitAct.pre
  simp [histLevel]

open Classical in
/-- Profile membership: a word whose raw key fits a shaped sampled word has the profile. -/
theorem h2q3mm_prof_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (hsh : A.Shaped ρ S) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ S p) (κ : UnitAct.RawKey U)
    (hk : A.KeyFits ρ p ω κ) (w : Word U.n) (hw : A.rawKey p w = κ) :
    w ∈ h2Q3MProf U ρ := by
  unfold h2Q3MProf
  rw [List.mem_filter]
  refine ⟨mem_allWords w, ?_⟩
  simp only [decide_eq_true_eq]
  obtain ⟨-, hord⟩ := hsh p ω hω
  obtain ⟨-, k2, k3, k4, -⟩ := hk
  have hκ1 : ∀ i, κ.1 i = if i ∈ A.erased p then none else w i := by
    intro i; rw [← hw]; rfl
  have hE : resolvedIn (A.erased p) w = ∑ d : Fin (U.L+1), if d.val < A.j then ρ d else 0 := by
    rw [h2q3mm_erased_res]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val < A.j
    · simp only [hd, ite_true]
      have h1 := k4 d hd
      have h2 : (κ.2 d : ℕ) = resolvedIn (A.pshell p d) w := by
        rw [← hw]; simp [UnitAct.rawKey, hd]
      omega
    · simp [hd]
  -- ord of w
  have c1 : (ordSet w).card = (ordSet κ.1).card + resolvedIn (A.erased p) w := by
    have := Finset.card_filter_add_card_filter_not (s := ordSet w) (fun i => i ∈ A.erased p)
    have e1 : (ordSet w).filter (fun i => i ∈ A.erased p) = (A.erased p).filter (fun i => w i ≠ none) := by
      ext i; simp [ordSet]; tauto
    have e2 : (ordSet w).filter (fun i => ¬ i ∈ A.erased p) = ordSet κ.1 := by
      ext i; simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and, hκ1 i]
      by_cases hi : i ∈ A.erased p <;> simp [hi]
    rw [e1, e2] at this
    unfold resolvedIn; omega
  have c2 : (ordSet ω).card = (ordSet κ.1).card + ∑ d, A.w d := by
    have := Finset.card_filter_add_card_filter_not (s := ordSet ω) (fun i => κ.1 i ≠ none)
    have e1 : (ordSet ω).filter (fun i => κ.1 i ≠ none) = ordSet κ.1 := by
      ext i
      simp only [ordSet, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp h
        exact ⟨by rw [k2 i l hl]; simp, h⟩
    have e2 : (ordSet ω).filter (fun i => ¬ κ.1 i ≠ none) =
        Finset.univ.filter fun i => κ.1 i = none ∧ ω i ≠ none := by
      ext i; simp [ordSet]; tauto
    rw [e1, e2, k3] at this
    omega
  have c3 : (privSet w).card + (ordSet w).card = U.n := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin U.n)))
      (fun i => w i = none)
    simpa [privSet, ordSet] using this
  have hsplit : ∑ d : Fin (U.L+1), ρ d = (∑ d : Fin (U.L+1), if d.val < A.j then ρ d else 0) +
      ∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : d.val < A.j
    · simp [hd, not_le.mpr hd]
    · simp [hd, not_lt.mp hd]
  have hsum2 : (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d + A.w d else 0) =
      (∑ d : Fin (U.L+1), if A.j ≤ d.val then ρ d else 0) + ∑ d, A.w d := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hd : A.j ≤ d.val
    · simp [hd]
    · simp [hd, A.hw d (not_le.mp hd)]
  have hh := U.hh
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
# H2 / Q3, owners `groups`, G4 `driver`: small pure facts for the call chain
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3ngk_dist_le (w : ℕ) (rows : List (List ℤ)) :
    (h2Q3NDist w rows).length ≤ rows.length := by
  unfold h2Q3NDist h2Q3NSorted
  rw [(List.perm_insertionSort _ _).length_eq]
  calc _ ≤ (rows.map fun row => row.take w).length := List.Sublist.length_le (List.dedup_sublist _)
    _ = rows.length := by simp

theorem h2q3ngk_seg_tr {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l)
    (hs : ∀ y, a ≤ y → y < a+l.length → μ' y = μ y) : Seg μ' a l :=
  h.congr fun i hi => hs _ (by omega) (by omega)

theorem h2q3ngk_dense_mono {r r' : Set ℤ} {a l : ℤ} (h : oracleLightDenseSpan r a l) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a l := fun i h0 hi => hr (h i h0 hi)

theorem h2q3ngk_sorted_length (R : List (List ℤ)) : (h2Q3NSorted R).length = R.length :=
  (List.perm_insertionSort _ _).length_eq

/-- The first words of the pairs are request numbers. -/
theorem h2q3ngk_pairs_first {n w : ℕ} (ie : Fin n → List (List ℤ))
    (hl : ∀ z, ∀ e ∈ ie z, e.length = w) (p : List ℤ)
    (hp : p ∈ (h2Q3NSorted (h2q3ngkItems ie)).map (h2Q3NPair w (h2q3ngkItems ie))) :
    p.length = 2 ∧ 0 ≤ p.getD 0 0 ∧ p.getD 0 0 < (n : ℤ) := by
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hp
  have hrow' : row ∈ h2q3ngkItems ie := by
    unfold h2Q3NSorted at hrow
    exact (List.perm_insertionSort _ _).mem_iff.mp hrow
  obtain ⟨z, e, he, rfl⟩ := (h2q3ngkItems_mem ie row).mp hrow'
  rw [h2q3ngk_pair_item ie hl z e he]
  refine ⟨rfl, ?_, ?_⟩ <;> simp

end
end Frontier
end APSPResearch
end
