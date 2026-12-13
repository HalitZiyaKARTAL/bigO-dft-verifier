import Submission.M112
import Submission.M123
import Submission.M4
import Submission.M6
import Submission.M66
import Submission.M72
import Submission.M76
import Submission.M79
import Submission.M83
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the code and the pure iteration

Frame `[F, desc, kp, keys, ktp, ya, dp, vp, cols, cl]`; registers `10 t, 11 f, 12 bad, 13 idx,
14 stride, 15 code, 16 pref, 17 kt, 18 pw, 19 slot, 20 base, 21 q/target, 22 z`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `z := 1` iff some output dimension is `0`. -/
def h2q3m9Z : Stmt :=
  .set 22 (k 0) ;; Stmt.for 11 (v 0) (.ite (M (v 6 +' v 11) =' k 0) (.set 22 (k 1)) .skip)

/-- One unit `f = v 11` of the key at `base = v 20`. -/
def h2q3m9B : Stmt :=
  .set 15 (M (v 20 +' (v 11 +' v 11))) ;;
  .ite (v 15 <' k 0) (.set 12 (k 1)) (
    .set 16 (M (v 1 +' k 2 +' (v 11 +' v 11))) ;;
    .set 17 (M (v 4 +' (v 11 +' v 11))) ;;
    .set 18 (M (v 4 +' (v 11 +' v 11) +' k 1)) ;;
    .set 21 (v 17 +' v 16 *' v 18 +' v 15) ;;
    .set 19 (M (v 21)) ;;
    .ite (v 19 <' k 0) (.set 12 (k 1)) (
      .set 13 (v 13 +' v 19 *' v 14) ;;
      .set 14 (v 14 *' M (v 6 +' v 11))))

def h2q3m9Inner : Stmt := Stmt.for 11 (v 0) (.ite (v 12 =' k 0) h2q3m9B .skip)

/-- One key `t = v 10`. -/
def h2q3m9T : Stmt :=
  .set 20 (v 2 +' v 10 *' (v 0 +' v 0)) ;; .set 12 (v 22) ;; .set 13 (k 0) ;; .set 14 (k 1) ;;
  h2q3m9Inner ;;
  .set 21 (v 7 +' v 10 *' v 8 +' v 9) ;;
  .ite (v 12 =' k 0) (.store (v 21) (M (v 5 +' v 13))) (.store (v 21) (k 0))

def h2q3m9Body : Stmt := h2q3m9Z ;; Stmt.for 10 (v 3) h2q3m9T

/-! ## The pure iteration over the units -/

section Pure

variable (mem : ℕ → ℤ) (desc kp ktp dp F t : ℕ)

def m9Code (j : ℕ) : ℤ := mem (kp+t*(2*F)+2*j)
def m9Q (j : ℕ) : ℕ := (mem (ktp+2*j)).toNat+(mem (desc+2+2*j)).toNat*(mem (ktp+2*j+1)).toNat+
  (m9Code mem kp F t j).toNat
def m9Do (j : ℕ) : ℕ := (mem (dp+j)).toNat

/-- The state `(bad, idx, stride)` after the unit `j`. -/
def m9Step (s : ℕ × ℕ × ℕ) (j : ℕ) : ℕ × ℕ × ℕ :=
  if s.1 ≠ 0 then s else
  if m9Code mem kp F t j < 0 then (1, s.2) else
  if mem (m9Q mem desc kp ktp F t j) < 0 then (1, s.2) else
  (0, s.2.1+(mem (m9Q mem desc kp ktp F t j)).toNat*s.2.2, s.2.2*m9Do mem dp j)

def m9Iter (b0 : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (b0, 0, 1)
  | j+1 => m9Step mem desc kp ktp dp F t (m9Iter b0 j) j

/-- Bounds: `idx < stride ≤ ∏_{f<j} dout f` (all `dout ≥ 1`, slots below `dout`). -/
theorem m9Iter_bd (b0 : ℕ)
    (hd : ∀ j < F, 1 ≤ m9Do mem dp j)
    (hs : ∀ j < F, 0 ≤ m9Code mem kp F t j → 0 ≤ mem (m9Q mem desc kp ktp F t j) →
      (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) :
    ∀ j ≤ F, (m9Iter mem desc kp ktp dp F t b0 j).2.1 < (m9Iter mem desc kp ktp dp F t b0 j).2.2 ∧
      (m9Iter mem desc kp ktp dp F t b0 j).2.2 ≤ ∏ f ∈ Finset.range j, m9Do mem dp f := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hdj := hd j (by omega)
    have hsj := hs j (by omega)
    simp only [m9Iter, m9Step, Finset.prod_range_succ]
    generalize m9Iter mem desc kp ktp dp F t b0 j = s at *
    obtain ⟨b, i, st⟩ := s
    simp only at h1 h2 ⊢
    have hm : st ≤ st * m9Do mem dp j := Nat.le_mul_of_pos_right _ hdj
    have hm2 : st * m9Do mem dp j ≤ (∏ f ∈ Finset.range j, m9Do mem dp f) * m9Do mem dp j :=
      Nat.mul_le_mul_right _ h2
    split_ifs with c1 c2 c3 <;> simp only at * <;> try omega
    · refine ⟨?_, hm2⟩
      have := hsj (by omega) (by omega)
      calc i + (mem (m9Q mem desc kp ktp F t j)).toNat * st
          < st + (mem (m9Q mem desc kp ktp F t j)).toNat * st := by omega
        _ = ((mem (m9Q mem desc kp ktp F t j)).toNat + 1) * st := by ring
        _ ≤ m9Do mem dp j * st := Nat.mul_le_mul_right _ this
        _ = st * m9Do mem dp j := by ring
    all_goals exact ⟨by omega, by omega⟩

/-- Exactness with `b0 = 0`. -/
theorem m9Iter_ex :
    ∀ j ≤ F, ((m9Iter mem desc kp ktp dp F t 0 j).1 = 0 ↔
        ∀ f < j, 0 ≤ m9Code mem kp F t f ∧ 0 ≤ mem (m9Q mem desc kp ktp F t f)) ∧
      ((m9Iter mem desc kp ktp dp F t 0 j).1 = 0 →
        (m9Iter mem desc kp ktp dp F t 0 j).2.1 = ∑ f ∈ Finset.range j,
          (mem (m9Q mem desc kp ktp F t f)).toNat * ∏ g ∈ Finset.range f, m9Do mem dp g ∧
        (m9Iter mem desc kp ktp dp F t 0 j).2.2 = ∏ f ∈ Finset.range j, m9Do mem dp f) := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2⟩ := ih (by omega)
    simp only [m9Iter, m9Step, Finset.prod_range_succ, Finset.sum_range_succ]
    generalize m9Iter mem desc kp ktp dp F t 0 j = s at *
    obtain ⟨b, i, st⟩ := s
    simp only at h1 h2 ⊢
    by_cases hb : b = 0
    · subst hb
      obtain ⟨e1, e2⟩ := h2 rfl
      by_cases c2 : m9Code mem kp F t j < 0
      · simp only [c2, ite_true, ite_false, ne_eq, not_true_eq_false]
        refine ⟨⟨fun h => by omega, fun h => ?_⟩, fun h => by omega⟩
        have := h j (by omega); omega
      · by_cases c3 : mem (m9Q mem desc kp ktp F t j) < 0
        · simp only [c2, c3, ite_true, ite_false, ne_eq, not_true_eq_false]
          refine ⟨⟨fun h => by omega, fun h => ?_⟩, fun h => by omega⟩
          have := h j (by omega); omega
        · simp only [c2, c3, ite_true, ite_false, ne_eq, not_true_eq_false]
          refine ⟨⟨fun _ f hf => ?_, fun _ => trivial⟩, fun _ => ⟨?_, ?_⟩⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
            · exact h1.mp rfl f hf
            · exact ⟨by omega, by omega⟩
          · rw [e1, e2]
          · rw [e2]
    · simp only [hb, ite_true, ne_eq, not_false_eq_true]
      refine ⟨⟨fun h => h.elim, fun h => ?_⟩, fun h => h.elim⟩
      exact absurd (h1.mpr fun f hf => h f (by omega)) hb

end Pure

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the zero-dimension scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_zloop {σ : State} {r : Set ℤ} {F dp : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l6 : σ.loc 6 = dp) (l22 : σ.loc 22 = 0) (hsp : dp+F ≤ lim.space)
    (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 11 (v 0) (.ite (M (v 6 +' v 11) =' k 0) (.set 22 (k 1)) .skip))
      σ r (40*F+40) fun σ' r' => (∀ x, x ≠ 11 → x ≠ 22 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ (σ'.loc 22 = if ∃ f < F, σ.mem (dp+f) = 0 then 1 else 0) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 11 → x ≠ 22 → σ1.loc x = σ.loc x) ∧ σ1.mem = σ.mem ∧
      r1 = r ∧ (σ1.loc 22 = if ∃ f < j, σ.mem (dp+f) = 0 then 1 else 0)) F 30 ?_ ?_ ?_ ?_
    (cS _ (by omega)) ?_
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h1], rfl, rfl, ?_⟩
    simp [Function.update_apply, l22]
  · rintro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h22⟩
    subst hr
    have e6 : σ1.loc 6 = dp := by rw [hloc 6 (by omega) (by omega)]; exact l6
    have hdj : (dp : ℤ) + j < lim.space := by omega
    have hlj : (dp : ℤ) + j ∈ r1 := by exact_mod_cast hl j hj
    have ta : ((dp : ℤ) + (j : ℤ)).toNat = dp + j := by omega
    refine IEnds.ite (by m5s [e6, hl11]) (by m5s [e6, hl11, hlj]) (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost])
    · refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
      have hz : σ.mem (dp+j) = 0 := by
        simp only [Cond.Holds, Expr.val, e6, hl11, ta, hm] at hc
        simpa using hc
      refine ⟨by simp [Function.update_apply, hl11], fun x h1 h2 => ?_, hm, rfl, ?_⟩
      · simp [Function.update_apply, h1, h2, hloc x h1 h2]
      · have hex : ∃ f < j+1, σ.mem (dp+f) = 0 := ⟨j, by omega, hz⟩
        simp [Function.update_apply, Expr.val]; exact ⟨j, le_rfl, hz⟩
    · have hz : σ.mem (dp+j) ≠ 0 := by
        intro h
        apply hc
        simp only [Cond.Holds, Expr.val, e6, hl11, ta, hm]
        simpa using h
      refine IEnds.skip ⟨by simp [Function.update_apply, hl11],
        fun x h1 h2 => by simp [Function.update_apply, h1, hloc x h1 h2], hm, rfl, ?_⟩
      simp only [Function.update_apply, show (22:ℕ) ≠ 11 by omega, if_false]
      rw [h22]
      have : (∃ f < j+1, σ.mem (dp+f) = 0) ↔ ∃ f < j, σ.mem (dp+f) = 0 := by
        constructor
        · rintro ⟨f, hf, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
          · exact ⟨f, hf, h⟩
          · exact absurd h hz
        · rintro ⟨f, hf, h⟩; exact ⟨f, by omega, h⟩
      simp only [this]
  · intro σ1 r1 hl11 h; exact h
  · intro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h22⟩
    have e0 : σ1.loc 0 = F := by rw [hloc 0 (by omega) (by omega)]; exact l0
    exact ⟨by m5s [e0], by m5s [e0], by m5s [e0]⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, marg `copy` (M9): one unit of a key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_round {σ : State} {r : Set ℤ} {F desc kp ktp dp t j b i st : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e4 : σ.loc 4 = ktp) (e6 : σ.loc 6 = dp)
    (e20 : σ.loc 20 = ((kp+t*(2*F) : ℕ) : ℤ)) (e11 : σ.loc 11 = j)
    (e12 : σ.loc 12 = b) (e13 : σ.loc 13 = i) (e14 : σ.loc 14 = st) (hj : j < F)
    (hc : ((kp+t*(2*F)+2*j : ℕ) : ℤ) ∈ r ∧ kp+t*(2*F)+2*j < lim.space)
    (hd : ((desc+2+2*j : ℕ) : ℤ) ∈ r ∧ desc+2+2*j < lim.space)
    (hk0 : ((ktp+2*j : ℕ) : ℤ) ∈ r ∧ ktp+2*j+1 < lim.space)
    (hk1 : ((ktp+2*j+1 : ℕ) : ℤ) ∈ r)
    (hp : ((dp+j : ℕ) : ℤ) ∈ r ∧ dp+j < lim.space)
    (nn : 0 ≤ σ.mem (desc+2+2*j) ∧ 0 ≤ σ.mem (ktp+2*j) ∧ 0 ≤ σ.mem (ktp+2*j+1) ∧
      0 ≤ σ.mem (dp+j))
    (hQ : 0 ≤ σ.mem (kp+t*(2*F)+2*j) →
      ((m9Q σ.mem desc kp ktp F t j : ℕ) : ℤ) ∈ r ∧ m9Q σ.mem desc kp ktp F t j < lim.space ∧
      (0 ≤ σ.mem (m9Q σ.mem desc kp ktp F t j) →
        (σ.mem (m9Q σ.mem desc kp ktp F t j)).toNat < m9Do σ.mem dp j))
    (hbd : b = 0 → i < st ∧ st * m9Do σ.mem dp j ≤ lim.space) :
    IEnds lim P d (.ite (v 12 =' k 0) h2q3m9B .skip) σ r 200 fun σ' r' =>
      (∀ x, (x ≤ 11 ∨ x = 20 ∨ x = 22) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 12 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).1 : ℕ) ∧
      σ'.loc 13 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).2.1 : ℕ) ∧
      σ'.loc 14 = ((m9Step σ.mem desc kp ktp dp F t (b, i, st) j).2.2 : ℕ) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨base, hbase⟩ : ∃ base, base = kp+t*(2*F) := ⟨_, rfl⟩
  obtain ⟨c, hcd⟩ : ∃ c, σ.mem (kp+t*(2*F)+2*j) = c := ⟨_, rfl⟩
  obtain ⟨kt, hkt⟩ : ∃ n : ℕ, σ.mem (ktp+2*j) = n := ⟨(σ.mem (ktp+2*j)).toNat, by omega⟩
  obtain ⟨pw, hpw⟩ : ∃ n : ℕ, σ.mem (ktp+2*j+1) = n := ⟨(σ.mem (ktp+2*j+1)).toNat, by omega⟩
  obtain ⟨pr, hpr⟩ : ∃ n : ℕ, σ.mem (desc+2+2*j) = n := ⟨(σ.mem (desc+2+2*j)).toNat, by omega⟩
  obtain ⟨dj, hdj⟩ : ∃ n : ℕ, σ.mem (dp+j) = n := ⟨(σ.mem (dp+j)).toNat, by omega⟩
  simp only [m9Step, m9Q, m9Code, m9Do, hcd, hkt, hpw, hpr, hdj, Int.toNat_natCast] at hQ hbd ⊢
  rw [← hbase] at e20 hc
  rw [← hbase] at hcd
  refine IEnds.ite (by m5s [e12]) (by m5s [e12]) (fun h => ?_) (fun h => ?_) (by simp [Cond.cost, Expr.cost])
  · have hb0 : b = 0 := by simp only [Cond.Holds, Expr.val, e12] at h; exact_mod_cast h
    subst hb0
    obtain ⟨hi, hst⟩ := hbd rfl
    have hjj : (j : ℤ) + j ≤ lim.word := by have := cS (2*j) (by omega); push_cast at this; linarith
    have b1 : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))) ≤ lim.word := by
      have := cS (base+2*j) (by omega); push_cast at this; linarith
    have ta : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))).toNat = base+2*j := by omega
    have hcr : (((base:ℤ)) + ((j:ℤ)+(j:ℤ))) ∈ r := by
      have := hc.1; push_cast at this; convert this using 1; ring
    have hcs : (base:ℤ) + ((j:ℤ)+(j:ℤ)) < lim.space := by have := hc.2; omega
    have bw : (base : ℤ) ≤ lim.word := cS base (by omega)
    unfold h2q3m9B
    refine h2q3m5_seqSet (by m5s [e20, e11, ta, hcr, hcs, hjj, b1, bw]) (by m5s [e20, e11, ta, hcr])
      (by simp [Expr.cost]) ?_
    refine IEnds.ite (by m5s []) (by m5s []) (fun h1 => ?_) (fun h1 => ?_) (by simp [Cond.cost, Expr.cost])
    · have hcn : c < 0 := by simpa [Cond.Holds, Expr.val, Function.update_apply, e20, e11, ta, hcd] using h1
      refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
      refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
      · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 15 by omega]
      all_goals simp [Function.update_apply, Expr.val, hcn, e13, e14]
    · have hc0 : 0 ≤ c := by
        by_contra hneg
        apply h1
        simp [Cond.Holds, Expr.val, Function.update_apply, e20, e11, ta, hcd]; omega
      obtain ⟨hqr, hqs, hqd⟩ := hQ hc0
      obtain ⟨c', rfl⟩ : ∃ n : ℕ, c = n := ⟨c.toNat, by omega⟩
      simp only [Int.toNat_natCast] at hqr hqs hqd
      have tb : (((desc:ℤ)) + 2 + ((j:ℤ)+(j:ℤ))).toNat = desc+2+2*j := by omega
      have tc : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ))).toNat = ktp+2*j := by omega
      have td : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ)) + 1).toNat = ktp+2*j+1 := by omega
      have rb : (((desc:ℤ)) + 2 + ((j:ℤ)+(j:ℤ))) ∈ r := by
        have := hd.1; push_cast at this; convert this using 1; ring
      have rc : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ))) ∈ r := by
        have := hk0.1; push_cast at this; convert this using 1; ring
      have rd : (((ktp:ℤ)) + ((j:ℤ)+(j:ℤ)) + 1) ∈ r := by
        have := hk1; push_cast at this; convert this using 1; ring
      have sb : (desc:ℤ) + 2 + ((j:ℤ)+(j:ℤ)) < lim.space := by have := hd.2; omega
      have sc : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) + 1 < lim.space := by have := hk0.2; omega
      have wb : (desc:ℤ) + 2 + ((j:ℤ)+(j:ℤ)) ≤ lim.word := by
        have := cS (desc+2+2*j) (by omega); push_cast at this; linarith
      have wb' : (desc:ℤ) + 2 ≤ lim.word := by
        have := cS (desc+2) (by omega); push_cast at this; linarith
      have wc : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) + 1 ≤ lim.word := by
        have := cS (ktp+2*j+1) (by omega); push_cast at this; linarith
      have wc' : (ktp:ℤ) + ((j:ℤ)+(j:ℤ)) ≤ lim.word := by linarith
      have wq : ((kt + pr*pw + c' : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      have wq1 : ((pr*pw : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      have wq2 : ((kt + pr*pw : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
      push_cast at wq wq1 wq2
      have wq3 : 0 ≤ (pr:ℤ)*pw := by positivity
      refine h2q3m5_seqSet (by m5s [e1, e11, tb, rb, sb, wb, wb', hpr]) (by m5s [e1, e11, tb, rb]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [e4, e11, tc, rc, sc, wc', hkt]) (by m5s [e4, e11, tc, rc]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [e4, e11, td, rd, sc, wc, wc', hpw]) (by m5s [e4, e11, td, rd]) (by simp [Expr.cost]) ?_
      refine h2q3m5_seqSet (by m5s [hpr, hpw, hkt, wq, wq1, wq2, wq3, tb, tc, td, e1, e4, e11, hcd, e20, ta]) (by m5s []) (by simp [Expr.cost]) ?_
      have tq : ((kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ)).toNat = kt+pr*pw+c' := by
        have := Int.toNat_natCast (kt+pr*pw+c'); push_cast at this; exact this
      have rq : (kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ) ∈ r := by push_cast at hqr; exact hqr
      have sq : (kt:ℤ) + (pr:ℤ)*(pw:ℤ) + (c':ℤ) < lim.space := by
        have : ((kt+pr*pw+c' : ℕ):ℤ) < lim.space := by exact_mod_cast hqs
        push_cast at this; exact this
      refine h2q3m5_seqSet (by m5s [tq, rq, sq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td, wq, wq1, wq2, wq3])
        (by m5s [tq, rq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]) (by simp [Expr.cost]) ?_
      refine IEnds.ite (by m5s []) (by m5s []) (fun h2 => ?_) (fun h2 => ?_) (by simp [Cond.cost, Expr.cost])
      · have hsn : σ.mem (kt+pr*pw+c') < 0 := by
          simpa [Cond.Holds, Expr.val, Function.update_apply, tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td] using h2
        refine IEnds.set (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
        have h0 : ¬ (c' : ℤ) < 0 := by omega
        refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 15 by omega,
            show x ≠ 16 by omega, show x ≠ 17 by omega, show x ≠ 18 by omega, show x ≠ 19 by omega,
            show x ≠ 21 by omega]
        all_goals simp [Function.update_apply, Expr.val, h0, hsn, e13, e14]
      · have hsn : 0 ≤ σ.mem (kt+pr*pw+c') := by
          by_contra hneg; apply h2
          simp [Cond.Holds, Expr.val, Function.update_apply, tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]; omega
        obtain ⟨sn, hsn'⟩ : ∃ n : ℕ, σ.mem (kt+pr*pw+c') = n := ⟨_, (Int.toNat_of_nonneg hsn).symm⟩
        simp only [hsn', Int.toNat_natCast] at hqd
        have hqd := hqd (by positivity)
        have hmul : i + sn*st < lim.space := by
          have h1 := Nat.mul_le_mul_right st hqd; rw [Nat.succ_mul, Nat.mul_comm dj st] at h1; omega
        have wm : (sn:ℤ)*st ≤ lim.word := by
          have := cS (sn*st) (by omega); push_cast at this; exact this
        have wm2 : (i:ℤ) + sn*st ≤ lim.word := by
          have := cS (i+sn*st) (by omega); push_cast at this; exact this
        have wm3 : 0 ≤ (sn:ℤ)*st := by positivity
        have wm4 : (st:ℤ)*dj ≤ lim.word := by
          have := cS (st*dj) hst; push_cast at this; exact this
        have rp : (dp:ℤ) + j ∈ r := by have := hp.1; push_cast at this; exact this
        have sp : (dp:ℤ) + j < lim.space := by have := hp.2; omega
        have tp : ((dp:ℤ) + j).toNat = dp + j := by omega
        have lc : ∀ z, z ≠ 0 → True := fun _ _ => trivial
        refine h2q3m5_seqSet (by m5s [hsn', tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td, e13, e14, wm, wm2, wm3])
          (by m5s [hsn', tq, hpr, hpw, hkt, e1, e4, e11, hcd, e20, ta, tb, tc, td]) (by simp [Expr.cost]) ?_
        refine h2q3m5_lastSet (by m5s [e6, e11, e14, tp, rp, sp, hdj, wm4]) (by m5s [e6, e11, rp, tp]) (by simp [Expr.cost]) ?_
        have h0 : ¬ (c' : ℤ) < 0 := by omega
        have h0' : ¬ ((σ.mem (kt+pr*pw+c')) < 0) := by omega
        have h0'' : ¬ ((sn : ℤ) < 0) := by omega
        refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
        · simp [Function.update_apply, show x ≠ 12 by omega, show x ≠ 13 by omega, show x ≠ 14 by omega,
            show x ≠ 15 by omega, show x ≠ 16 by omega, show x ≠ 17 by omega, show x ≠ 18 by omega,
            show x ≠ 19 by omega, show x ≠ 21 by omega]
        all_goals simp [Function.update_apply, Expr.val, h0, h0', h0'', hsn', e12, e13, e14, tp, e6, e11, hdj, tq, hpr, hpw, hkt, e1, e4, hcd, e20, ta, tb, tc, td]
  · have hb0 : b ≠ 0 := by
      intro hb; apply h; simp only [Cond.Holds, Expr.val, e12, hb]
    refine IEnds.skip ⟨fun x hx => rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
      simp [hb0, e12, e13, e14]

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
# H2 / Q3, marg `copy` (M9): the loop over the units of a key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9Iter_bad (mem : ℕ → ℤ) (desc kp ktp dp F t b0 : ℕ) (h : b0 ≠ 0) :
    ∀ j, (m9Iter mem desc kp ktp dp F t b0 j).1 ≠ 0
  | 0 => by simpa [m9Iter] using h
  | j+1 => by
      have := m9Iter_bad mem desc kp ktp dp F t b0 h j
      simp only [m9Iter, m9Step]
      rw [if_pos this]; exact this

/-- The side conditions of the unit loop of key `t`. -/
def M9In (lim : Limits) (r : Set ℤ) (mem : ℕ → ℤ) (F desc kp ktp dp t b0 : ℕ) : Prop :=
  (∀ j < F, ((kp+t*(2*F)+2*j : ℕ) : ℤ) ∈ r ∧ kp+t*(2*F)+2*j < lim.space) ∧
  (∀ j < F, ((desc+2+2*j : ℕ) : ℤ) ∈ r ∧ desc+2+2*j < lim.space) ∧
  (∀ j < F, ((ktp+2*j : ℕ) : ℤ) ∈ r ∧ ktp+2*j+1 < lim.space ∧ ((ktp+2*j+1 : ℕ) : ℤ) ∈ r) ∧
  (∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r ∧ dp+j < lim.space) ∧
  (∀ j < F, 0 ≤ mem (desc+2+2*j) ∧ 0 ≤ mem (ktp+2*j) ∧ 0 ≤ mem (ktp+2*j+1) ∧ 0 ≤ mem (dp+j)) ∧
  (∀ j < F, 0 ≤ mem (kp+t*(2*F)+2*j) →
    ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r ∧ m9Q mem desc kp ktp F t j < lim.space ∧
    (0 ≤ mem (m9Q mem desc kp ktp F t j) → (mem (m9Q mem desc kp ktp F t j)).toNat <
      m9Do mem dp j)) ∧
  (b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j) ∧
  ∏ f ∈ Finset.range F, m9Do mem dp f ≤ lim.space

theorem m9_inner {σ : State} {r : Set ℤ} {F desc kp ktp dp t b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e4 : σ.loc 4 = ktp) (e6 : σ.loc 6 = dp)
    (e20 : σ.loc 20 = ((kp+t*(2*F) : ℕ) : ℤ)) (e12 : σ.loc 12 = b0) (e13 : σ.loc 13 = 0)
    (e14 : σ.loc 14 = 1) (hF : (F : ℤ) ≤ lim.word)
    (H : M9In lim r σ.mem F desc kp ktp dp t b0) :
    IEnds lim P d h2q3m9Inner σ r (230*F+30) fun σ' r' =>
      (∀ x, (x < 11 ∨ x = 20 ∨ x = 22) → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 12 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).1 : ℕ) ∧
      σ'.loc 13 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) ∧
      σ'.loc 14 = ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.2 : ℕ) := by
  obtain ⟨hc, hd, hk, hp, nn, hQ, hd1, hPd⟩ := H
  have hw := hS.const_le
  refine IEnds.for (fun j σ1 r1 => (∀ x, (x < 11 ∨ x = 20 ∨ x = 22) → σ1.loc x = σ.loc x) ∧
      σ1.mem = σ.mem ∧ r1 = r ∧
      σ1.loc 12 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).1 : ℕ) ∧
      σ1.loc 13 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).2.1 : ℕ) ∧
      σ1.loc 14 = ((m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 : ℕ)) F 210 ?_ ?_ ?_ ?_ hF ?_
  · refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 11 by omega]
    all_goals simp [m9Iter, Function.update_apply, e12, e13, e14]
  · rintro j σ1 r1 hj hl11 ⟨hloc, hm, hr, h12, h13, h14⟩
    subst hr
    have bd := m9Iter_bd σ.mem desc kp ktp dp F t b0
    have hb : (m9Iter σ.mem desc kp ktp dp F t b0 j).1 = 0 →
        (m9Iter σ.mem desc kp ktp dp F t b0 j).2.1 < (m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 ∧
        (m9Iter σ.mem desc kp ktp dp F t b0 j).2.2 * m9Do σ.mem dp j ≤ lim.space := by
      intro h0
      by_cases hb0 : b0 = 0
      · have h1 := hd1 hb0
        have := bd h1 (fun j hj a b => by
          have := hQ j hj a
          exact this.2.2 b) j (by omega)
        refine ⟨this.1, le_trans ?_ hPd⟩
        calc _ ≤ (∏ f ∈ Finset.range j, m9Do σ.mem dp f) * m9Do σ.mem dp j :=
              Nat.mul_le_mul_right _ this.2
          _ = ∏ f ∈ Finset.range (j+1), m9Do σ.mem dp f := (Finset.prod_range_succ _ _).symm
          _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono (by omega))
              (fun f hf _ => h1 f (by simpa using hf))
      · exact absurd h0 (m9Iter_bad σ.mem desc kp ktp dp F t b0 hb0 j)
    have key := m9_round (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp) (ktp := ktp)
      (dp := dp) (t := t) (j := j) (hS := hS)
      (by rw [hloc 0 (by omega)]; exact e0) (by rw [hloc 1 (by omega)]; exact e1)
      (by rw [hloc 4 (by omega)]; exact e4) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 20 (by omega)]; exact e20) hl11 h12 h13 h14 hj
      (hc j hj) (hd j hj) ⟨(hk j hj).1, (hk j hj).2.1⟩ (hk j hj).2.2 (hp j hj)
      (by rw [hm]; exact nn j hj) (by rw [hm]; exact hQ j hj) (by rw [hm]; exact hb)
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl, hm', hr', e12', e13', e14'⟩
    refine ⟨by rw [hl 11 (by omega)]; exact hl11, ⟨fun x hx => ?_, by rw [hm', hm], hr', ?_, ?_, ?_⟩⟩
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · rw [hl x (by omega), hloc x hx]
    · simpa [Function.update_apply, m9Iter, hm] using e12'
    · simpa [Function.update_apply, m9Iter, hm] using e13'
    · simpa [Function.update_apply, m9Iter, hm] using e14'
  · intro σ1 r1 hl11 h; exact h
  · intro j σ1 r1 hj hl11 h
    have e0' : σ1.loc 0 = F := by rw [h.1 0 (by omega)]; exact e0
    exact ⟨trivial, by simpa [Expr.val] using e0', trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, marg `copy` (M9): one key
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The value written for key `t`. -/
def m9Val (mem : ℕ → ℤ) (desc kp ktp dp ya F t b0 : ℕ) : ℤ :=
  if (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 then
    mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) else 0

theorem m9_key {σ : State} {r : Set ℤ} {F desc kp ktp ya dp vp cols cl t b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e2 : σ.loc 2 = kp) (e4 : σ.loc 4 = ktp)
    (e5 : σ.loc 5 = ya) (e6 : σ.loc 6 = dp) (e7 : σ.loc 7 = vp) (e8 : σ.loc 8 = cols)
    (e9 : σ.loc 9 = cl) (e10 : σ.loc 10 = t) (e22 : σ.loc 22 = b0) (hb0 : b0 ≤ 1)
    (hF : (F : ℤ) ≤ lim.word) (hbs : kp+t*(2*F) ≤ lim.space) (hFs : 2*F ≤ lim.space)
    (htg : vp+t*cols+cl < lim.space)
    (H : M9In lim r σ.mem F desc kp ktp dp t b0)
    (hY : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r ∧
      ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |σ.mem (ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word) :
    IEnds lim P d h2q3m9T σ r (250*F+300) fun σ' r' =>
      (∀ x, (x ≤ 10 ∨ x = 22) → σ'.loc x = σ.loc x) ∧
      σ'.mem = Function.update σ.mem (vp+t*cols+cl) (m9Val σ.mem desc kp ktp dp ya F t b0) ∧
      r' = insert ((vp+t*cols+cl : ℕ) : ℤ) r := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hb1 : (b0 : ℤ) ≤ lim.word := by have : (b0 : ℤ) ≤ 1 := by exact_mod_cast hb0
                                       omega
  unfold h2q3m9T
  have tw : ((t*(2*F) : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have bw : ((kp+t*(2*F) : ℕ) : ℤ) ≤ lim.word := cS _ hbs
  have ff : (F:ℤ) + F ≤ lim.word := by have := cS (2*F) hFs; push_cast at this; linarith
  push_cast at tw bw
  have tw' : (t:ℤ)*((F:ℤ)+F) ≤ lim.word := by
    have : (t:ℤ)*((F:ℤ)+F) = t*(2*F) := by ring
    linarith
  have tnn : 0 ≤ (t:ℤ)*((F:ℤ)+F) := by positivity
  refine h2q3m5_seqSet (by m5s [e0, e2, e10, tw, bw, ff, tw', tnn]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s [e22, hb1]) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine h2q3m5_seqSet (by m5s []) (by m5s []) (by simp [Expr.cost]) ?_
  refine IEnds.seq (230*F+30) (m9_inner (F := F) (desc := desc) (kp := kp) (ktp := ktp) (dp := dp)
    (t := t) (b0 := b0) hS (by simp [e0]) (by simp [e1]) (by simp [e4]) (by simp [e6])
    (by simp [e2, e10, e0, Function.update_apply]; first | done | (left; ring) | ring)
    (by simp [e22]) (by simp) (by simp) hF H) ?_ (by simp [Expr.cost]; omega)
  rintro σ1 r1 ⟨hl, hm, hr, h12, h13, h14⟩
  subst hr
  have l7 : σ1.loc 7 = vp := by rw [hl 7 (by omega)]; simp [e7, Function.update_apply]
  have l8 : σ1.loc 8 = cols := by rw [hl 8 (by omega)]; simp [e8, Function.update_apply]
  have l9 : σ1.loc 9 = cl := by rw [hl 9 (by omega)]; simp [e9, Function.update_apply]
  have l10 : σ1.loc 10 = t := by rw [hl 10 (by omega)]; simp [e10, Function.update_apply]
  have l5 : σ1.loc 5 = ya := by rw [hl 5 (by omega)]; simp [e5, Function.update_apply]
  have tc : ((t*cols : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have tc2 : ((vp+t*cols : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have tc3 : ((vp+t*cols+cl : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  have vw : ((vp : ℕ) : ℤ) ≤ lim.word := cS _ (by omega)
  push_cast at tc tc2 tc3
  have tnn2 : 0 ≤ (t:ℤ)*cols := by positivity
  refine h2q3m5_seqSet (by m5s [l7, l8, l9, l10, tc, tc2, tc3, vw, tnn2]) (by m5s []) (by simp [Expr.cost]; omega) ?_
  have ht : ((vp+t*cols+cl : ℕ) : ℤ) = (vp : ℤ) + (t:ℤ)*cols + cl := by push_cast; ring
  have hts : (vp : ℤ) + (t:ℤ)*cols + cl < lim.space := by rw [← ht]; exact_mod_cast htg
  have ht0 : 0 ≤ (vp : ℤ) + (t:ℤ)*cols + cl := by positivity
  refine IEnds.ite (by m5s [h12]) (by m5s [h12]) (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have hbad : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 = 0 := by
      simpa [Cond.Holds, Expr.val, h12, Function.update_apply] using hc
    obtain ⟨hyr, hys, hyw⟩ := hY hbad
    have ya1 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)) < lim.space := by
      have : ((ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hys
      push_cast at this; exact this
    have ya2 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)) ∈ r1 := by
      have := hyr; push_cast at this; exact this
    have ya3 : ((ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ)).toNat =
        ya+(m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 := by omega
    have ya4 : (0:ℤ) ≤ (ya : ℤ) + ((m9Iter σ.mem desc kp ktp dp F t b0 F).2.1 : ℕ) := by positivity
    have tg : ((vp : ℤ) + (t:ℤ)*cols + cl).toNat = vp+t*cols+cl := by omega
    refine h2q3m5_lastStore (by m5s []) (by m5s [l5, h13, ya1, ya2, ya3, ya4]) (by m5s [hts, ht0, l7, l8, l9, l10]) (by m5s []) (by m5s [l5, h13, ya2, ya3]) (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 21 by omega, show x ≠ 20 by omega, show x ≠ 12 by omega,
        show x ≠ 13 by omega, show x ≠ 14 by omega, hl x (by omega)]
    · simp only [Expr.val, m9Val, hbad, if_true, hm, Function.update_apply, l5, h13, ya3, tg]
      simp [Op.eval, l7, l8, l9, l10, tg, ya3, l5, h13]
    · simp [Expr.val, Function.update_apply, Op.eval, l7, l8, l9, l10]
  · have hbad : (m9Iter σ.mem desc kp ktp dp F t b0 F).1 ≠ 0 := by
      intro h0; apply hc
      simp [Cond.Holds, Expr.val, h12, Function.update_apply, h0]
    have tg : ((vp : ℤ) + (t:ℤ)*cols + cl).toNat = vp+t*cols+cl := by omega
    refine h2q3m5_lastStore (by m5s []) (by m5s []) (by m5s [hts, ht0, l7, l8, l9, l10]) (by m5s []) (by m5s []) (by simp [Expr.cost]; omega) ?_
    refine ⟨fun x hx => ?_, ?_, ?_⟩
    · simp [Function.update_apply, show x ≠ 21 by omega, show x ≠ 20 by omega, show x ≠ 12 by omega,
        show x ≠ 13 by omega, show x ≠ 14 by omega, hl x (by omega)]
    · simp [Expr.val, m9Val, hbad, hm, Function.update_apply, Op.eval, l7, l8, l9, l10, tg]
    · simp [Expr.val, Function.update_apply, Op.eval, l7, l8, l9, l10]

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
# H2 / Q3, marg `copy` (M9): congruence of the pure iteration under writes outside the read cells
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Outside the value range `[vp, vp+keys*cols)`. -/
def m9Out (vp n : ℕ) (y : ℕ) : Prop := y < vp ∨ vp+n ≤ y

section

variable (mem0 mem1 : ℕ → ℤ) (desc kp ktp dp F t vp n : ℕ)

theorem m9Q_cong (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1)) (j : ℕ) (hj : j < F) :
    m9Code mem1 kp F t j = m9Code mem0 kp F t j ∧ m9Q mem1 desc kp ktp F t j = m9Q mem0 desc kp ktp F t j := by
  obtain ⟨a, b, c, e⟩ := hc j hj
  have h1 : m9Code mem1 kp F t j = m9Code mem0 kp F t j := by
    simp only [m9Code]; exact hag _ a
  refine ⟨h1, ?_⟩
  simp only [m9Q]
  rw [h1, hag _ b, hag _ c, hag _ e]

theorem m9Iter_cong (b0 : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j)) :
    ∀ j ≤ F, m9Iter mem1 desc kp ktp dp F t b0 j = m9Iter mem0 desc kp ktp dp F t b0 j := by
  intro j
  induction j with
  | zero => intro _; simp [m9Iter]
  | succ j ih =>
    intro hj
    have hj' : j < F := by omega
    have ih := ih (by omega)
    obtain ⟨q1, q2⟩ := m9Q_cong mem0 mem1 desc kp ktp F t vp n hag
      (fun j hj => let h := hc j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) j hj'
    have hdo : m9Do mem1 dp j = m9Do mem0 dp j := by
      simp only [m9Do]; rw [hag _ (hc j hj').2.2.2.2]
    simp only [m9Iter, m9Step]
    rw [ih, q1, q2, hdo]
    by_cases h1 : m9Code mem0 kp F t j < 0
    · simp [h1]
    · have := hQ j hj' (by omega)
      rw [hag _ this]

theorem m9Val_cong (ya b0 : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j))
    (hY : (m9Iter mem0 desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp n (ya+(m9Iter mem0 desc kp ktp dp F t b0 F).2.1)) :
    m9Val mem1 desc kp ktp dp ya F t b0 = m9Val mem0 desc kp ktp dp ya F t b0 := by
  have := m9Iter_cong mem0 mem1 desc kp ktp dp F t vp n b0 hag hc hQ F le_rfl
  simp only [m9Val]
  rw [this]
  by_cases h : (m9Iter mem0 desc kp ktp dp F t b0 F).1 = 0
  · simp only [h, ite_true]; exact hag _ (hY h)
  · simp [h]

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
# H2 / Q3, marg `copy` (M9): the outer loop over the keys
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9Do_cong (mem0 mem1 : ℕ → ℤ) (dp vp n j : ℕ) (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y)
    (h : m9Out vp n (dp+j)) : m9Do mem1 dp j = m9Do mem0 dp j := by
  simp only [m9Do]; rw [hag _ h]

theorem M9In_cong {r r1 : Set ℤ} {mem0 mem1 : ℕ → ℤ} {F desc kp ktp dp t b0 vp n : ℕ}
    (hag : ∀ y, m9Out vp n y → mem1 y = mem0 y) (hr : r ⊆ r1)
    (hc : ∀ j < F, m9Out vp n (kp+t*(2*F)+2*j) ∧ m9Out vp n (desc+2+2*j) ∧
      m9Out vp n (ktp+2*j) ∧ m9Out vp n (ktp+2*j+1) ∧ m9Out vp n (dp+j))
    (hQ : ∀ j < F, 0 ≤ m9Code mem0 kp F t j → m9Out vp n (m9Q mem0 desc kp ktp F t j))
    (H : M9In lim r mem0 F desc kp ktp dp t b0) : M9In lim r1 mem1 F desc kp ktp dp t b0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := H
  have hQc := m9Q_cong mem0 mem1 desc kp ktp F t vp n hag
    (fun j hj => let h := hc j hj; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
  have hD : ∀ j < F, m9Do mem1 dp j = m9Do mem0 dp j := fun j hj =>
    m9Do_cong mem0 mem1 dp vp n j hag (hc j hj).2.2.2.2
  refine ⟨fun j hj => ⟨hr (h1 j hj).1, (h1 j hj).2⟩, fun j hj => ⟨hr (h2 j hj).1, (h2 j hj).2⟩,
    fun j hj => ⟨hr (h3 j hj).1, (h3 j hj).2.1, hr (h3 j hj).2.2⟩,
    fun j hj => ⟨hr (h4 j hj).1, (h4 j hj).2⟩, fun j hj => ?_, fun j hj hc0 => ?_, fun hb j hj => ?_, ?_⟩
  · obtain ⟨a, b, c, e⟩ := h5 j hj
    obtain ⟨o1, o2, o3, o4, o5⟩ := hc j hj
    rw [hag _ o2, hag _ o3, hag _ o4, hag _ o5]; exact ⟨a, b, c, e⟩
  · have e1 := hQc j hj
    have hc0' : 0 ≤ m9Code mem0 kp F t j := by rw [← e1.1]; simpa [m9Code] using hc0
    obtain ⟨a, b, c⟩ := h6 j hj (by simpa [m9Code] using hc0')
    rw [e1.2]
    refine ⟨hr a, b, fun hn => ?_⟩
    rw [hag _ (hQ j hj hc0')] at hn ⊢
    rw [hD j hj]; exact c hn
  · rw [hD j hj]; exact h7 hb j hj
  · rw [Finset.prod_congr rfl (fun f hf => hD f (Finset.mem_range.mp hf))]; exact h8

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
# H2 / Q3, marg `copy` (M9): the outer loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- All side conditions of the outer loop, on the original memory. -/
structure M9Outer (lim : Limits) (r : Set ℤ) (mem : ℕ → ℤ)
    (F desc kp keys ktp ya dp vp cols cl b0 : ℕ) : Prop where
  hb0 : b0 ≤ 1
  hF : (F : ℤ) ≤ lim.word
  hk : (keys : ℤ) ≤ lim.word
  hcl : cl < cols
  hbs : kp+keys*(2*F) ≤ lim.space
  hFs : 2*F ≤ lim.space
  hvs : vp+keys*cols ≤ lim.space
  H : ∀ t < keys, M9In lim r mem F desc kp ktp dp t b0
  hY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
    ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r ∧
    ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
    |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word
  hc : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
    m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
    m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j)
  hQ : ∀ t < keys, ∀ j < F, 0 ≤ m9Code mem kp F t j →
    m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j)
  hYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
    m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)

theorem m9_outer {σ : State} {r : Set ℤ} {F desc kp keys ktp ya dp vp cols cl b0 : ℕ} (hS : Std lim)
    (e0 : σ.loc 0 = F) (e1 : σ.loc 1 = desc) (e2 : σ.loc 2 = kp) (e3 : σ.loc 3 = keys)
    (e4 : σ.loc 4 = ktp) (e5 : σ.loc 5 = ya) (e6 : σ.loc 6 = dp) (e7 : σ.loc 7 = vp)
    (e8 : σ.loc 8 = cols) (e9 : σ.loc 9 = cl) (e22 : σ.loc 22 = b0)
    (H : M9Outer lim r σ.mem F desc kp keys ktp ya dp vp cols cl b0) :
    IEnds lim P d (Stmt.for 10 (v 3) h2q3m9T) σ r (keys*(250*F+310)+6) fun σ' r' =>
      (∀ y, (∀ t < keys, y ≠ vp+t*cols+cl) → σ'.mem y = σ.mem y) ∧
      (∀ t < keys, σ'.mem (vp+t*cols+cl) = m9Val σ.mem desc kp ktp dp ya F t b0) ∧
      (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧ r ⊆ r' := by
  have tgt_out : ∀ t < keys, ∀ y, m9Out vp (keys*cols) y → y ≠ vp+t*cols+cl := by
    intro t ht y hy h
    subst h
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have := H.hcl
    have h3 : (t+1)*cols = t*cols+cols := by ring
    unfold m9Out at hy; omega
  have tgt_lt : ∀ t < keys, vp+t*cols+cl < lim.space := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have := H.hcl; have := H.hvs
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  have tgt_inj : ∀ t t', vp+t*cols+cl = vp+t'*cols+cl → t = t' := by
    intro t t' h
    have : t*cols = t'*cols := by omega
    exact Nat.eq_of_mul_eq_mul_right (by have := H.hcl; omega) this
  refine IEnds.for (fun j σ1 r1 =>
    (∀ x, (x ≤ 9 ∨ x = 22) → σ1.loc x = σ.loc x) ∧
    (∀ y, (∀ t < j, y ≠ vp+t*cols+cl) → σ1.mem y = σ.mem y) ∧
    (∀ t < j, σ1.mem (vp+t*cols+cl) = m9Val σ.mem desc kp ktp dp ya F t b0) ∧
    (∀ t < j, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r1) ∧ r ⊆ r1) keys (250*F+300) ?_ ?_ ?_ ?_ H.hk ?_
  · refine ⟨fun x hx => ?_, fun y _ => rfl, fun t ht => by omega, fun t ht => by omega, subset_rfl⟩
    simp [Function.update_apply, show x ≠ 10 by omega]
  · rintro j σ1 r1 hj hl10 ⟨hloc, hm, hv, hrr, hsub⟩
    have hag : ∀ y, m9Out vp (keys*cols) y → σ1.mem y = σ.mem y := fun y hy =>
      hm y (fun t ht => tgt_out t (by omega) y hy)
    have hI1 := M9In_cong hag hsub (H.hc j hj) (H.hQ j hj) (H.H j hj)
    have cg := m9Iter_cong σ.mem σ1.mem desc kp ktp dp F j vp (keys*cols) b0 hag (H.hc j hj) (H.hQ j hj)
    have hvc := m9Val_cong σ.mem σ1.mem desc kp ktp dp F j vp (keys*cols) ya b0 hag (H.hc j hj)
      (H.hQ j hj) (H.hYo j hj)
    have key := m9_key (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
      (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (t := j) (b0 := b0) hS
      (by rw [hloc 0 (by omega)]; exact e0) (by rw [hloc 1 (by omega)]; exact e1)
      (by rw [hloc 2 (by omega)]; exact e2) (by rw [hloc 4 (by omega)]; exact e4)
      (by rw [hloc 5 (by omega)]; exact e5) (by rw [hloc 6 (by omega)]; exact e6)
      (by rw [hloc 7 (by omega)]; exact e7) (by rw [hloc 8 (by omega)]; exact e8)
      (by rw [hloc 9 (by omega)]; exact e9) hl10 (by rw [hloc 22 (by omega)]; exact e22)
      H.hb0 H.hF (by have := H.hbs; have : j*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ hj.le
                     nlinarith) H.hFs (tgt_lt j hj) hI1
      (by rw [cg F le_rfl]; intro h0
          obtain ⟨a, b, c⟩ := H.hY j hj h0
          refine ⟨hsub a, b, ?_⟩
          rw [hag _ (H.hYo j hj h0)]; exact c)
    refine key.mono (by omega) ?_
    rintro σ' r' ⟨hl, hm', hr'⟩
    subst hr'
    have hjt : σ'.mem (vp+j*cols+cl) = m9Val σ.mem desc kp ktp dp ya F j b0 := by
      rw [hm']; simp [hvc]
    refine ⟨by rw [hl 10 (by omega)]; exact hl10, ⟨fun x hx => ?_, fun y hy => ?_, fun t ht => ?_,
      fun t ht => ?_, fun z hz => ?_⟩⟩
    · simp only [Function.update_apply]
      split_ifs
      · omega
      · rw [hl x (by omega), hloc x hx]
    · rw [hm']
      have hne : y ≠ vp+j*cols+cl := hy j (by omega)
      simp only [Function.update_apply, if_neg hne]
      exact hm y (fun t ht => hy t (by omega))
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · rw [hm']
        have hne : vp+t*cols+cl ≠ vp+j*cols+cl := fun h => by have := tgt_inj _ _ h; omega
        simp only [Function.update_apply, if_neg hne]
        exact hv t ht
      · exact hjt
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
      · exact Set.mem_insert_of_mem _ (hrr t ht)
      · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hsub hz)
  · rintro σ1 r1 hl10 ⟨hloc, hm, hv, hrr, hsub⟩
    exact ⟨hm, hv, hrr, hsub⟩
  · rintro j σ1 r1 hj hl10 ⟨hloc, -⟩
    have e3' : σ1.loc 3 = keys := by rw [hloc 3 (by omega)]; exact e3
    exact ⟨trivial, by simpa [Expr.val] using e3', trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, marg `copy` (M9): `m9Val` is `h2Q3MCopyVal`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

theorem h2q3m9_rad {F : ℕ} (dout q : Fin F → ℕ) :
    h2Q3MRad dout q = ∑ f ∈ Finset.range F, (if h : f < F then q ⟨f, h⟩ else 0) *
      ∏ g ∈ Finset.range f, (if h : g < F then dout ⟨g, h⟩ else 1) := by
  unfold h2Q3MRad
  rw [← Fin.sum_univ_eq_sum_range (fun f => (if h : f < F then q ⟨f, h⟩ else 0) *
      ∏ g ∈ Finset.range f, (if h : g < F then dout ⟨g, h⟩ else 1)) F]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hf := f.2
  simp only [hf, dif_pos]
  congr 1
  refine Finset.prod_bij (fun a _ => a.val)
    (fun a ha => by have := (Finset.mem_filter.mp ha).2; rw [Finset.mem_range]; exact this)
    (by intro a _ b _ h; exact Fin.ext h)
    (fun b hb => by
      have hb' := Finset.mem_range.mp hb
      exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Fin.lt_def]; exact hb'⟩, rfl⟩)
    (fun a _ => by simp [a.2])

variable (mem : ℕ → ℤ) (desc kp ktp dp F t ya : ℕ) (kt pw dout : Fin F → ℕ)

theorem h2q3m9_link
    (hk : ∀ f : Fin F, mem (ktp+2*f.val) = kt f ∧ mem (ktp+2*f.val+1) = pw f)
    (hd : ∀ f : Fin F, mem (dp+f.val) = dout f)
    (hs : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
      (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
        dout f) :
    m9Val mem desc kp ktp dp ya F t (if ∃ f < F, mem (dp+f) = 0 then 1 else 0) =
      h2Q3MCopyVal mem desc kp kt pw dout ya t := by
  have hQ : ∀ f : Fin F, m9Q mem desc kp ktp F t f.val = kt f+(mem (desc+2+2*f.val)).toNat*pw f+
      (mem (kp+t*(2*F)+2*f.val)).toNat := by
    intro f
    simp only [m9Q, m9Code, (hk f).1, (hk f).2]; simp
  have hDo : ∀ f : Fin F, m9Do mem dp f.val = dout f := fun f => by simp [m9Do, hd f]
  by_cases hz : ∃ f < F, mem (dp+f) = 0
  · rw [if_pos hz]
    have h0 : (m9Iter mem desc kp ktp dp F t 1 F).1 ≠ 0 := m9Iter_bad mem desc kp ktp dp F t 1 (by omega) F
    simp only [m9Val, h0, if_false]
    obtain ⟨f0, hf0, hz0⟩ := hz
    unfold h2Q3MCopyVal
    split_ifs with h1 h2
    · exfalso
      have := hs ⟨f0, hf0⟩ (h1 _) (h2 _)
      have hd0 := hd ⟨f0, hf0⟩
      simp only at hd0; rw [hz0] at hd0; omega
    · rfl
    · rfl
  · rw [if_neg hz]
    have hz' : ∀ j < F, 1 ≤ m9Do mem dp j := by
      intro j hj
      have h1 : 0 ≤ mem (dp+j) := by have := hd ⟨j, hj⟩; simp at this; omega
      have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
      simp only [m9Do]; omega
    have ex := m9Iter_ex mem desc kp ktp dp F t F le_rfl
    simp only [m9Val]
    by_cases hb : (m9Iter mem desc kp ktp dp F t 0 F).1 = 0
    · rw [if_pos hb]
      obtain ⟨hall, hid⟩ := ex
      have hall' := hall.mp hb
      obtain ⟨hidx, -⟩ := hid hb
      have c1 : ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) := fun f => (hall' f f.2).1
      have c2 : ∀ f : Fin F, 0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+
          (mem (kp+t*(2*F)+2*f.val)).toNat) := fun f => by
        have := (hall' f f.2).2; rwa [hQ f] at this
      unfold h2Q3MCopyVal
      rw [if_pos c1, if_pos c2, hidx, h2q3m9_rad]
      congr 2
      refine Finset.sum_congr rfl fun f hf => ?_
      have hf := Finset.mem_range.mp hf
      simp only [hf, dif_pos]
      congr 1
      · rw [show m9Q mem desc kp ktp F t f = _ from hQ ⟨f, hf⟩]
      · refine Finset.prod_congr rfl fun g hg => ?_
        have hg := Finset.mem_range.mp hg
        simp only [show g < F by omega, dif_pos]
        exact hDo ⟨g, by omega⟩
    · rw [if_neg hb]
      unfold h2Q3MCopyVal
      split_ifs with h1 h2
      · exfalso; apply hb
        refine (ex.1.mpr fun f hf => ⟨h1 ⟨f, hf⟩, ?_⟩)
        rw [hQ ⟨f, hf⟩]; exact h2 ⟨f, hf⟩
      · rfl
      · rfl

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
# H2 / Q3, marg `copy` (M9): the whole procedure and the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_Z {σ : State} {r : Set ℤ} {F dp : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = F) (l6 : σ.loc 6 = dp) (hsp : dp+F ≤ lim.space)
    (hl : ∀ j < F, ((dp+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3m9Z σ r (40*F+50) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 22 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ (σ'.loc 22 = if ∃ f < F, σ.mem (dp+f) = 0 then 1 else 0) := by
  have hw := hS.const_le
  unfold h2q3m9Z
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa using (by omega : (0:ℤ) ≤ lim.word)) trivial (by simp) (Q := fun σ' r' =>
    σ' = { σ with loc := Function.update σ.loc 22 0 } ∧ r' = r) ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ0 r0 ⟨rfl, rfl⟩
  refine (m9_zloop (σ := { σ with loc := Function.update σ.loc 22 0 }) (r := r0) (F := F) (dp := dp)
    (P := P) (d := d) hS (by simp [Function.update_apply, l0]) (by simp [Function.update_apply, l6])
    (by simp) hsp hl).mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4⟩
  exact ⟨fun x hx1 hx2 => by rw [h1 x hx1 hx2]; simp [Function.update_apply, hx2], h2, h3, h4⟩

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
# H2 / Q3, marg `agg` (M6): the code and the zeroing loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `mem[xa+i] := 0`. -/
def h2q3m6Zero : Stmt := .store (v 4 +' v 6) (k 0)

/-- Row `r = v 6`: `idx := bi[r]`; if `0 ≤ idx` then `x[idx] += cb[st·r]`. -/
def h2q3m6Add : Stmt :=
  .set 7 (M (v 0 +' v 6)) ;;
  .ite (v 7 <' k 0) .skip
    (.set 8 (M (v 2 +' (v 3 *' v 6))) ;;
     .store (v 4 +' v 7) (M (v 4 +' v 7) +' v 8))

/-- Frame `[bi, count, cb, st, xa, nin, i, idx, val]`. -/
def h2q3m6Body : Stmt :=
  Stmt.for 6 (v 5) h2q3m6Zero ;; Stmt.for 6 (v 1) h2q3m6Add

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m6_zero {σ : State} {r : Set ℤ} {xa nin : ℕ} (hS : Std lim)
    (l4 : σ.loc 4 = xa) (l5 : σ.loc 5 = nin) (hsp : xa+nin ≤ lim.space) :
    IEnds lim P d (Stmt.for 6 (v 5) h2q3m6Zero) σ r (20*nin+20) fun σ' r' =>
      (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < nin, σ'.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ k < j, σ1.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < xa ∨ xa+j ≤ z) → σ1.mem z = σ.mem z) nin 10 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], subset_rfl, fun k hk => by omega,
      fun z _ => rfl⟩
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hz, hout⟩
    have a4 : σ1.loc 4 = xa := by rw [hloc 4 (by omega)]; exact l4
    have ha : IPR lim σ1 r1 (v 4 +' v 6) ((xa+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a4) (IPR.var hl6) (cS _ (by omega))
    have he : IPR lim σ1 r1 (k 0) 0 := (IPR.const (n := 0) (by omega)).eq (by simp)
    refine IEnds.storeL (b := xa+j) (z := 0) ha he (by omega) (by simp [Expr.cost]) ?_
    intro σ' hl hm hm'
    refine ⟨by simp [hl, hl6], fun x hx => ?_, hr.trans (fun z hz => Set.mem_insert_of_mem _ hz), ?_, ?_⟩
    · simp [Function.update_apply, hx, hl, hloc x hx]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact ⟨by rw [hm' _ (by omega)]; exact (hz k hk).1,
          Set.mem_insert_of_mem _ (hz k hk).2⟩
      · exact ⟨hm, Set.mem_insert _ _⟩
    · intro z hz'
      rw [hm' z (by omega)]; exact hout z (by omega)
  · intro σ1 r1 hl6 ⟨hloc, hr, hz, hout⟩
    exact ⟨hloc, hr, hz, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hz, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 5 (by omega)).trans l5, trivial⟩
  · exact cS _ (by omega)
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, marg `agg` (M6): the accumulation loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The accumulated cell `k` after `j` rows. -/
def h2q3m6S (μ : ℕ → ℤ) (bi cb st : ℕ) (j k : ℕ) : ℤ :=
  ∑ q ∈ Finset.range j, if μ (bi+q) = (k : ℤ) then μ (cb+st*q) else 0

theorem h2q3m6S_succ (μ : ℕ → ℤ) (bi cb st j k : ℕ) :
    h2q3m6S μ bi cb st (j+1) k =
      h2q3m6S μ bi cb st j k + if μ (bi+j) = (k : ℤ) then μ (cb+st*j) else 0 := by
  unfold h2q3m6S; rw [Finset.sum_range_succ]

theorem h2q3m6S_abs (μ : ℕ → ℤ) (bi cb st j count k : ℕ) (h : j ≤ count) :
    |h2q3m6S μ bi cb st j k| ≤ ∑ q ∈ Finset.range count, |μ (cb+st*q)| := by
  unfold h2q3m6S
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ => abs_nonneg _)
  split_ifs <;> simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3m6_add {σ : State} {r : Set ℤ} {bi count cb st xa nin top : ℕ} (hS : Std lim)
    (l0 : σ.loc 0 = bi) (l1 : σ.loc 1 = count) (l2 : σ.loc 2 = cb) (l3 : σ.loc 3 = st)
    (l4 : σ.loc 4 = xa) (hbi : ∀ q < count, bi+q < top ∧ ((bi+q : ℕ) : ℤ) ∈ r)
    (hcb : ∀ q < count, cb+st*q < top ∧ ((cb+st*q : ℕ) : ℤ) ∈ r)
    (hidx : ∀ q < count, σ.mem (bi+q) = -1 ∨ (0 ≤ σ.mem (bi+q) ∧ σ.mem (bi+q) < nin))
    (hsum : ∑ q ∈ Finset.range count, |σ.mem (cb+st*q)| ≤ lim.word)
    (htop : top ≤ xa) (hsp : xa+nin ≤ lim.space) (hcnt : count ≤ lim.space)
    (hx : ∀ k < nin, σ.mem (xa+k) = 0 ∧ ((xa+k : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 6 (v 1) h2q3m6Add) σ r (80*count+20) fun σ' r' =>
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ'.loc x = σ.loc x) ∧ r ⊆ r' ∧
      (∀ k < nin, σ'.mem (xa+k) = h2q3m6S σ.mem bi cb st count k ∧ ((xa+k : ℕ) : ℤ) ∈ r') ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ'.mem z = σ.mem z := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hnin : ∀ q, q < count → ∀ m : ℤ, σ.mem (bi+q) = m → m < 0 ∨ (0 ≤ m ∧ m < nin) := by
    intro q hq m hm
    rcases hidx q hq with h | h <;> [left; right] <;> rw [hm] at h <;> omega
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ1.loc x = σ.loc x) ∧ r ⊆ r1 ∧
      (∀ k < nin, σ1.mem (xa+k) = h2q3m6S σ.mem bi cb st j k ∧ ((xa+k : ℕ) : ℤ) ∈ r1) ∧
      ∀ z, (z < xa ∨ xa+nin ≤ z) → σ1.mem z = σ.mem z) count 70 ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x h6 _ _ => by simp [Function.update_apply, h6], subset_rfl, fun k hk => ?_,
      fun z _ => rfl⟩
    simpa [h2q3m6S] using hx k hk
  · rintro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    have a0 : σ1.loc 0 = bi := by rw [hloc 0 (by omega) (by omega) (by omega)]; exact l0
    have a2 : σ1.loc 2 = cb := by rw [hloc 2 (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = st := by rw [hloc 3 (by omega) (by omega) (by omega)]; exact l3
    have a4 : σ1.loc 4 = xa := by rw [hloc 4 (by omega) (by omega) (by omega)]; exact l4
    obtain ⟨hb1, hb2⟩ := hbi j hj
    obtain ⟨hc1, hc2⟩ := hcb j hj
    have mb : σ1.mem (bi+j) = σ.mem (bi+j) := hout _ (Or.inl (by omega))
    have ha : IPR lim σ1 r1 (v 0 +' v 6) ((bi+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a0) (IPR.var hl6) (cS _ (by omega))
    have hld : IPR lim σ1 r1 (M (v 0 +' v 6)) (σ.mem (bi+j)) :=
      IPR.load ha (by omega) mb (hr hb2)
    unfold h2q3m6Add
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s7 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have c0 : (0:ℤ) ≤ lim.word := by omega
    have hcond : ICR lim σ2 r1 (v 7 <' k 0) (σ.mem (bi+j) < 0) :=
      ICR.lt (IPR.var s7) ((IPR.const (n := 0) c0).eq (by simp))
    have hloc2 : ∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → σ2.loc x = σ.loc x := fun x h6 h7 h8 => by
      rw [sl x h7, hloc x h6 h7 h8]
    have s6 : σ2.loc 6 = j := by rw [sl 6 (by omega)]; exact hl6
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · refine IEnds.skip ⟨s6, fun x h6 h7 h8 => ?_, hr, fun k hk' => ?_, fun z hz => ?_⟩
      · simpa [Function.update_apply, h6] using hloc2 x h6 h7 h8
      · rw [h2q3m6S_succ, if_neg (by omega), add_zero, hm2]; exact hk k hk'
      · rw [hm2]; exact hout z hz
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, σ.mem (bi+j) = (n : ℤ) ∧ n < nin := by
        rcases hidx j hj with h | h
        · exact absurd (by omega) ht
        · exact ⟨(σ.mem (bi+j)).toNat, by omega, by omega⟩
      obtain ⟨hn, hnn⟩ := hn
      have t7 : σ2.loc 7 = (n : ℤ) := by rw [s7, hn]
      have hcm : σ2.mem (cb+st*j) = σ.mem (cb+st*j) := by rw [hm2]; exact hout _ (Or.inl (by omega))
      have hs : IPR lim σ2 r1 (v 2 +' (v 3 *' v 6)) ((cb+st*j : ℕ) : ℤ) :=
        IPR.addN (IPR.var (by rw [sl 2 (by omega)]; exact a2))
          (IPR.mulN (IPR.var (by rw [sl 3 (by omega)]; exact a3)) (IPR.var s6) (cS _ (by omega)))
          (cS _ (by omega))
      have hv : IPR lim σ2 r1 (M (v 2 +' (v 3 *' v 6))) (σ.mem (cb+st*j)) :=
        IPR.load hs (by omega) hcm (hr hc2)
      refine IEnds.setI hv (by simp [Expr.cost]) fun σ3 s8 sl3 sm3 => ?_
      have hm3 : σ3.mem = σ1.mem := sm3.trans hm2
      have u4 : σ3.loc 4 = xa := by rw [sl3 4 (by omega), sl 4 (by omega)]; exact a4
      have u7 : σ3.loc 7 = (n : ℤ) := by rw [sl3 7 (by omega)]; exact t7
      have hxa : IPR lim σ3 r1 (v 4 +' v 7) ((xa+n : ℕ) : ℤ) :=
        IPR.addN (IPR.var u4) (IPR.var u7) (cS _ (by omega))
      have hmx : σ3.mem (xa+n) = h2q3m6S σ.mem bi cb st j n := by rw [hm3]; exact (hk n hnn).1
      have hld2 : IPR lim σ3 r1 (M (v 4 +' v 7)) (h2q3m6S σ.mem bi cb st j n) :=
        IPR.load hxa (by omega) hmx ((hk n hnn).2)
      have hnew : IPR lim σ3 r1 (M (v 4 +' v 7) +' v 8)
          (h2q3m6S σ.mem bi cb st (j+1) n) := by
        have h1 := h2q3m6S_abs σ.mem bi cb st (j+1) count n (by omega)
        have e1 := h2q3m6S_succ σ.mem bi cb st j n
        rw [if_pos hn] at e1
        exact (IPR.add hld2 (IPR.var s8) (by rw [← e1]; linarith)).eq e1.symm
      refine IEnds.storeL (b := xa+n) hxa hnew (by omega) (by simp [Expr.cost]) ?_
      intro σ4 hl4 hm4 hm4'
      refine ⟨by rw [hl4, sl3 6 (by omega)]; exact s6, fun x h6 h7 h8 => ?_,
        hr.trans (fun z hz => Set.mem_insert_of_mem _ hz), fun k hk' => ?_, fun z hz => ?_⟩
      · simp [Function.update_apply, h6, hl4, sl3 x h8, sl x h7, hloc x h6 h7 h8]
      · by_cases hkn : k = n
        · rw [hkn]; exact ⟨hm4, Set.mem_insert _ _⟩
        · rw [hm4' _ (by omega), hm3, h2q3m6S_succ, if_neg (by rw [hn]; exact_mod_cast Ne.symm hkn),
            add_zero]
          exact ⟨(hk k hk').1, Set.mem_insert_of_mem _ (hk k hk').2⟩
      · rw [hm4' z (by omega), hm3]; exact hout z hz
  · intro σ1 r1 hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨hloc, hr, hk, hout⟩
  · intro j σ1 r1 hj hl6 ⟨hloc, hr, hk, hout⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega) (by omega)).trans l1, trivial⟩
  · exact cS _ hcnt
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, marg `agg` (M6): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem h2q3m6_span_mem {r : Set ℤ} {a l : ℕ} (h : oracleLightDenseSpan r a l) (i : ℕ)
    (hi : i < l) : ((a+i : ℕ) : ℤ) ∈ r := by
  have := h (i : ℤ) (by positivity) (by exact_mod_cast hi)
  push_cast; exact this

theorem h2q3m6_span_of {r : Set ℤ} {a l : ℕ} (h : ∀ i < l, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a l := by
  intro i h0 hi
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by exact_mod_cast hi)
  push_cast at this; exact this

theorem h2q3m6_meets {lim : Limits} {P : Program} {d addr : ℕ} (hP : P[addr]? = some h2q3m6Body)
    (mem : ℕ → ℤ) (live : Set ℤ) (bi count cb st xa nin top : ℕ) (hS : Std lim)
    (hIn : H2Q3SIn live 0 top bi count)
    (hcb : ∀ r < count, cb+st*r < top ∧ ((cb+st*r : ℕ) : ℤ) ∈ live)
    (hidx : ∀ r < count, mem (bi+r) = -1 ∨ (0 ≤ mem (bi+r) ∧ mem (bi+r) < nin))
    (hsum : ∑ r ∈ Finset.range count, |mem (cb+st*r)| ≤ lim.word)
    (htop : top ≤ xa) (hsp : xa+nin ≤ lim.space) :
    IMeets lim P addr d [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)] mem live
      (100*(count+nin+1))
      (fun _ μ' r' => SameOutside mem μ' xa nin ∧ live ⊆ r' ∧ H2Q3SIn r' 0 (xa+nin) xa nin ∧
        ∀ k < nin, μ' (xa+k) =
          ∑ r ∈ Finset.range count, if mem (bi+r) = (k : ℤ) then mem (cb+st*r) else 0) := by
  obtain ⟨-, hbc, hspan⟩ := hIn
  refine IMeets.of_body hP ?_
  unfold h2q3m6Body
  refine IEnds.thenI (20*nin+20)
    (h2q3m6_zero (σ := ⟨frame [(bi : ℤ),(count : ℤ),(cb : ℤ),(st : ℤ),(xa : ℤ),(nin : ℤ)], mem⟩)
      (r := live) (xa := xa) (nin := nin) hS (by simp [frame]) (by simp [frame]) hsp) (by omega) ?_
  rintro σ1 r1 ⟨hloc, hr, hz, hout⟩
  have hm : ∀ z, z < xa → σ1.mem z = mem z := fun z hz => hout z (Or.inl hz)
  have hcnt : count ≤ lim.space := by omega
  have key := h2q3m6_add (P := P) (d := d) (σ := σ1) (r := r1) (bi := bi) (count := count)
    (cb := cb) (st := st) (xa := xa) (nin := nin) (top := top) hS
    (by rw [hloc 0 (by omega)]; simp [frame]) (by rw [hloc 1 (by omega)]; simp [frame])
    (by rw [hloc 2 (by omega)]; simp [frame]) (by rw [hloc 3 (by omega)]; simp [frame])
    (by rw [hloc 4 (by omega)]; simp [frame])
    (fun q hq => ⟨by omega, hr (h2q3m6_span_mem hspan q hq)⟩)
    (fun q hq => ⟨(hcb q hq).1, hr (hcb q hq).2⟩)
    (fun q hq => by rw [hm _ (by omega)]; exact hidx q hq)
    (by rw [Finset.sum_congr rfl (fun q hq => by
        rw [hm (cb+st*q) (by have := (hcb q (Finset.mem_range.mp hq)).1; omega)])]; exact hsum)
    htop hsp hcnt hz
  refine key.mono (by omega) ?_
  rintro σ2 r2 ⟨-, hr2, hk, ho⟩
  have hS2 : ∀ k < nin, σ2.mem (xa+k) =
      ∑ q ∈ Finset.range count, if mem (bi+q) = (k : ℤ) then mem (cb+st*q) else 0 := by
    intro k hk'
    rw [(hk k hk').1]
    unfold h2q3m6S
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    rw [hm (bi+q) (by omega), hm (cb+st*q) (by have := (hcb q hq').1; omega)]
  exact ⟨fun z hz => (ho z hz).trans (hout z hz), fun z h => hr2 (hr h),
    ⟨Nat.zero_le _, le_rfl, h2q3m6_span_of fun i hi => (hk i hi).2⟩, hS2⟩

/-- The constant is `100`. -/
def h2q3m6Part : H2Q3MPart 1 (fun A _ => A.agg) (fun _ _ => True) (H2Q3MAggSpec 100) where
  lib _ := [h2q3m6Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.agg = base := by simpa using hown 0
    have hP : P[A.agg]? = some h2q3m6Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d mem live bi count cb st xa nin top hS _ hIn hcb hidx hsum htop hsp
    exact h2q3m6_meets hP mem live bi count cb st xa nin top hS hIn hcb hidx hsum htop hsp

/-- (M6, S) -/
theorem h2Q3M_m6_agg_done : stub_pi% @h2Q3M_m6_agg.stmt := ⟨100, ⟨h2q3m6Part⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `copy` (M9): the meets-lemma from the spec's hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem m9_cost (keys F : ℕ) :
    keys*(250*F+310)+6+(40*F+50) ≤ 400*((keys+1)*(F+1)) := by nlinarith [Nat.zero_le (keys*F)]

theorem m9_spmem {r : Set ℤ} {a : ℕ} {L : ℤ} (h : oracleLightDenseSpan r a L) (i : ℕ)
    (hi : (i:ℤ) < L) : ((a+i:ℕ):ℤ) ∈ r := by
  have := h i (by positivity) hi; push_cast; exact this

theorem m9_meets {addr : ℕ} (hP : P[addr]? = some h2q3m9Body) (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (kt pw dout : Fin F → ℕ) (desc kp keys ktp ya dp vp cols cl top : ℕ) (hS : Std lim)
    (hseg : ∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)])
    (hdseg : Seg mem dp (List.ofFn fun f => (dout f : ℤ))) (h1 : ktp+2*F ≤ top) (h2 : dp+F ≤ top)
    (hcl : cl < cols) (htv : top ≤ vp) (hvs : vp+keys*cols ≤ lim.space)
    (sk : oracleLightDenseSpan live ktp (2*F)) (sd : oracleLightDenseSpan live dp F)
    (sde : oracleLightDenseSpan live desc (2+2*F)) (hde : desc+(2+2*F) ≤ lim.space)
    (hnn : ∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val))
    (skp : oracleLightDenseSpan live kp (keys*(2*F))) (hkp : kp+keys*(2*F) ≤ lim.space)
    (sya : oracleLightDenseSpan live ya (∏ f, dout f)) (hya : ya+∏ f, dout f ≤ lim.space)
    (hyw : ∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)
    (hsl : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f))
    (d1 : kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) (d2 : desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc)
    (d3 : ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya)
    (d4 : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) :
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hcp : 1 ≤ cols := by omega
  have hkc : keys ≤ keys*cols := Nat.le_mul_of_pos_right _ hcp
  have hvle : vp ≤ lim.space := by omega
  have hkt : ∀ j (hj : j < F), mem (ktp+2*j) = kt ⟨j,hj⟩ ∧ mem (ktp+2*j+1) = pw ⟨j,hj⟩ := fun j hj =>
    ⟨by simpa using hseg ⟨j,hj⟩ 0 (by simp), by simpa using hseg ⟨j,hj⟩ 1 (by simp)⟩
  have hdp : ∀ j (hj : j < F), mem (dp+j) = dout ⟨j,hj⟩ := fun j hj =>
    by rw [hdseg j (by simp [hj])]; simp [List.getElem_ofFn]
  have hQeq : ∀ t j (hj : j < F), m9Q mem desc kp ktp F t j =
      kt ⟨j,hj⟩+(mem (desc+2+2*j)).toNat*pw ⟨j,hj⟩+(mem (kp+t*(2*F)+2*j)).toNat := by
    intro t j hj
    simp only [m9Q, m9Code, (hkt j hj).1, (hkt j hj).2]; simp
  have hDo : ∀ j (hj : j < F), m9Do mem dp j = dout ⟨j,hj⟩ := fun j hj => by simp [m9Do, hdp j hj]
  have hprod : ∏ f ∈ Finset.range F, m9Do mem dp f = ∏ f, dout f := by
    rw [← Fin.prod_univ_eq_prod_range (fun f => m9Do mem dp f) F]
    exact Finset.prod_congr rfl fun f _ => hDo f.1 f.2
  refine IMeets.of_body hP ?_
  unfold h2q3m9Body
  set σ0 : State := ⟨frame [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
    (vp : ℤ),(cols : ℤ),(cl : ℤ)], mem⟩ with hσ0
  refine IEnds.thenI (40*F+50) (m9_Z (σ := σ0) (r := live) (F := F) (dp := dp) hS (by simp [σ0, frame])
    (by simp [σ0, frame]) (by omega)
    (fun j hj => m9_spmem sd j (by omega))) (by have := m9_cost keys F; omega) ?_
  rintro σ1 r1 ⟨hloc, hm, hr1, h22⟩
  subst hr1
  have hm' : σ1.mem = mem := hm
  have hl : ∀ x, x < 10 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  set b0 : ℕ := if ∃ f < F, mem (dp+f) = 0 then 1 else 0 with hb0d
  have e22 : σ1.loc 22 = ((b0 : ℕ) : ℤ) := by rw [h22]; simp only [hb0d, σ0]; split_ifs <;> simp
  clear h22 hloc
  have hb01 : b0 ≤ 1 := by simp only [hb0d]; split_ifs <;> omega
  have hnz : b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j := by
    intro hb j hj
    have hz : ¬ ∃ f < F, mem (dp+f) = 0 := by
      intro h; simp only [hb0d, if_pos h] at hb; omega
    have h1 : 0 ≤ mem (dp+j) := by rw [hdp j hj]; positivity
    have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
    simp only [m9Do]; omega
  have hvlt : ∀ t < keys, vp < lim.space := fun t ht => by
    have : 1 ≤ keys*cols := le_trans (by omega) hkc
    omega
  have tF : ∀ t < keys, t*(2*F)+2*F ≤ keys*(2*F) := fun t ht => by
    have : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  -- the slot facts, in `m9Q` form
  have hslot : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r1 ∧ m9Q mem desc kp ktp F t j < lim.space ∧
      (0 ≤ mem (m9Q mem desc kp ktp F t j) →
        (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) := by
    intro t ht j hj hc
    rw [hQeq t j hj, hDo j hj]
    exact hsl t ht ⟨j, hj⟩ hc
  have hslotOut : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j) := by
    intro t ht j hj hc
    rw [hQeq t j hj]
    exact d4 t ht ⟨j, hj⟩ hc
  -- the output index of a key lies in the output buffer
  have hidx : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      (m9Iter mem desc kp ktp dp F t b0 F).2.1 < ∏ f, dout f := by
    intro t ht h0
    have hb : b0 = 0 := by
      by_contra hne; exact m9Iter_bad mem desc kp ktp dp F t b0 hne F h0
    have := m9Iter_bd mem desc kp ktp dp F t b0 (hnz hb)
      (fun j hj a b => (hslot t ht j hj a).2.2 b) F le_rfl
    rw [hprod] at this
    exact lt_of_lt_of_le this.1 this.2
  have HIn : ∀ t < keys, M9In lim r1 mem F desc kp ktp dp t b0 := by
    intro t ht
    have tF' := tF t ht
    refine ⟨fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega, ?_⟩,
      fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩, fun j hj hc => hslot t ht j hj hc,
      hnz, ?_⟩
    · have := m9_spmem skp (t*(2*F)+2*j) (by exact_mod_cast (show t*(2*F)+2*j < keys*(2*F) by omega))
      rwa [← add_assoc] at this
    · have := m9_spmem sde (2+2*j) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sk (2*j) (by push_cast; omega)
    · have := m9_spmem sk (2*j+1) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sd j (by omega)
    · exact hnn ⟨j, hj⟩
    · rw [(hkt j hj).1]; positivity
    · rw [(hkt j hj).2]; positivity
    · rw [hdp j hj]; positivity
    · rw [hprod]; omega
  have HY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r1 ∧
      ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word := by
    intro t ht h0
    have := hidx t ht h0
    exact ⟨m9_spmem sya _ (by exact_mod_cast this), by omega, hyw _ this⟩
  have HYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) := by
    intro t ht h0
    have := hidx t ht h0
    unfold m9Out; omega
  have HC : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
      m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
      m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j) := by
    intro t ht j hj
    have tF' := tF t ht
    unfold m9Out
    omega
  have hO : M9Outer lim r1 mem F desc kp keys ktp ya dp vp cols cl b0 :=
    { hb0 := hb01, hF := cS F (by omega), hk := cS keys (by omega), hcl := hcl, hbs := hkp
      hFs := by omega, hvs := hvs, H := HIn, hY := HY, hc := HC
      hQ := fun t ht j hj hc => hslotOut t ht j hj hc, hYo := HYo }
  have key := m9_outer (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
    (keys := keys) (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (b0 := b0) hS
    (by rw [hl 0 (by omega)]; simp [σ0, frame]) (by rw [hl 1 (by omega)]; simp [σ0, frame])
    (by rw [hl 2 (by omega)]; simp [σ0, frame]) (by rw [hl 3 (by omega)]; simp [σ0, frame])
    (by rw [hl 4 (by omega)]; simp [σ0, frame]) (by rw [hl 5 (by omega)]; simp [σ0, frame])
    (by rw [hl 6 (by omega)]; simp [σ0, frame]) (by rw [hl 7 (by omega)]; simp [σ0, frame])
    (by rw [hl 8 (by omega)]; simp [σ0, frame]) (by rw [hl 9 (by omega)]; simp [σ0, frame])
    e22 (by rw [hm']; exact hO)
  refine key.mono (Nat.le_sub_of_add_le (m9_cost keys F)) ?_
  rintro σ' r' ⟨hA, hB, hC, hD⟩
  rw [hm'] at hA hB
  have tgt_in : ∀ t < keys, vp ≤ vp+t*cols+cl ∧ vp+t*cols+cl < vp+keys*cols := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  refine ⟨fun y hy => hA y ?_, hD, hC, fun t ht => ?_⟩
  · intro t ht
    have := tgt_in t ht
    rcases hy with hy | hy | hy
    · omega
    · omega
    · exact hy t ht
  · rw [hB t ht]
    exact h2q3m9_link mem desc kp ktp dp F t ya kt pw dout (fun f => hkt f.1 f.2)
      (fun f => hdp f.1 f.2) (fun f h1 h2 => (hsl t ht f h1).2.2 h2)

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
# H2 / Q3, marg `copy` (M9): the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The part; the constant is `400`. -/
def h2q3m9Part : H2Q3MPart 1 (fun A _ => A.copy) (fun _ _ => True) (H2Q3MCopySpec 400) where
  lib _ := [h2q3m9Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.copy = base := by simpa using hown 0
    have hP : P[A.copy]? = some h2q3m9Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    intro lim d F mem live kt pw dout desc kp keys ktp ya dp vp cols cl top hS _ h1 h2 h3 h4 h5 h6 h7 h8
      h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22
    exact m9_meets hP F mem live kt pw dout desc kp keys ktp ya dp vp cols cl top hS h1 h2 h3 h4 h5 h6 h7
      h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22

/-- (M9, M) -/
theorem h2Q3M_m9_copy_done : stub_pi% @h2Q3M_m9_copy.stmt := ⟨400, ⟨h2q3m9Part⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg run: `copy` with disjointness hypotheses (`h2Q3MR_copyD`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3mr_copyD_meets {addr : ℕ} (hP : P[addr]? = some h2q3m9Body) (F : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (kt pw dout : Fin F → ℕ) (desc kp keys ktp ya dp vp cols cl : ℕ) (hS : Std lim)
    (hseg : ∀ f : Fin F, Seg mem (ktp+2*f.val) [(kt f : ℤ),(pw f : ℤ)])
    (hdseg : Seg mem dp (List.ofFn fun f => (dout f : ℤ))) (h1 : ktp+2*F ≤ vp ∨ vp+keys*cols ≤ ktp) (h2 : dp+F ≤ vp ∨ vp+keys*cols ≤ dp)
    (h1s : ktp+2*F ≤ lim.space) (h2s : dp+F ≤ lim.space)
    (hcl : cl < cols) (hvs : vp+keys*cols ≤ lim.space)
    (sk : oracleLightDenseSpan live ktp (2*F)) (sd : oracleLightDenseSpan live dp F)
    (sde : oracleLightDenseSpan live desc (2+2*F)) (hde : desc+(2+2*F) ≤ lim.space)
    (hnn : ∀ f : Fin F, 0 ≤ mem (desc+2+2*f.val))
    (skp : oracleLightDenseSpan live kp (keys*(2*F))) (hkp : kp+keys*(2*F) ≤ lim.space)
    (sya : oracleLightDenseSpan live ya (∏ f, dout f)) (hya : ya+∏ f, dout f ≤ lim.space)
    (hyw : ∀ i < ∏ f, dout f, |mem (ya+i)| ≤ lim.word)
    (hsl : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      ((kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat : ℕ) : ℤ) ∈ live ∧
      kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < lim.space ∧
      (0 ≤ mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat) →
        (mem (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)).toNat <
          dout f))
    (d1 : kp+keys*(2*F) ≤ vp ∨ vp+keys*cols ≤ kp) (d2 : desc+(2+2*F) ≤ vp ∨ vp+keys*cols ≤ desc)
    (d3 : ya+∏ f, dout f ≤ vp ∨ vp+keys*cols ≤ ya)
    (d4 : ∀ t < keys, ∀ f : Fin F, 0 ≤ mem (kp+t*(2*F)+2*f.val) →
      (kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat < vp ∨
        vp+keys*cols ≤ kt f+(mem (desc+2+2*f.val)).toNat*pw f+(mem (kp+t*(2*F)+2*f.val)).toNat)) :
    IMeets lim P addr d [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
        (vp : ℤ),(cols : ℤ),(cl : ℤ)] mem live (400*((keys+1)*(F+1)))
      (fun _ μ' r' => SameOn (fun y => y < vp ∨ vp+keys*cols ≤ y ∨
          ∀ t < keys, y ≠ vp+t*cols+cl) mem μ' ∧ live ⊆ r' ∧
        (∀ t < keys, ((vp+t*cols+cl : ℕ) : ℤ) ∈ r') ∧
        ∀ t < keys, μ' (vp+t*cols+cl) = h2Q3MCopyVal mem desc kp kt pw dout ya t) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hcp : 1 ≤ cols := by omega
  have hkc : keys ≤ keys*cols := Nat.le_mul_of_pos_right _ hcp
  have hvle : vp ≤ lim.space := by omega
  have hkt : ∀ j (hj : j < F), mem (ktp+2*j) = kt ⟨j,hj⟩ ∧ mem (ktp+2*j+1) = pw ⟨j,hj⟩ := fun j hj =>
    ⟨by simpa using hseg ⟨j,hj⟩ 0 (by simp), by simpa using hseg ⟨j,hj⟩ 1 (by simp)⟩
  have hdp : ∀ j (hj : j < F), mem (dp+j) = dout ⟨j,hj⟩ := fun j hj =>
    by rw [hdseg j (by simp [hj])]; simp [List.getElem_ofFn]
  have hQeq : ∀ t j (hj : j < F), m9Q mem desc kp ktp F t j =
      kt ⟨j,hj⟩+(mem (desc+2+2*j)).toNat*pw ⟨j,hj⟩+(mem (kp+t*(2*F)+2*j)).toNat := by
    intro t j hj
    simp only [m9Q, m9Code, (hkt j hj).1, (hkt j hj).2]; simp
  have hDo : ∀ j (hj : j < F), m9Do mem dp j = dout ⟨j,hj⟩ := fun j hj => by simp [m9Do, hdp j hj]
  have hprod : ∏ f ∈ Finset.range F, m9Do mem dp f = ∏ f, dout f := by
    rw [← Fin.prod_univ_eq_prod_range (fun f => m9Do mem dp f) F]
    exact Finset.prod_congr rfl fun f _ => hDo f.1 f.2
  refine IMeets.of_body hP ?_
  unfold h2q3m9Body
  set σ0 : State := ⟨frame [(F : ℤ),(desc : ℤ),(kp : ℤ),(keys : ℤ),(ktp : ℤ),(ya : ℤ),(dp : ℤ),
    (vp : ℤ),(cols : ℤ),(cl : ℤ)], mem⟩ with hσ0
  refine IEnds.thenI (40*F+50) (m9_Z (σ := σ0) (r := live) (F := F) (dp := dp) hS (by simp [σ0, frame])
    (by simp [σ0, frame]) (by omega)
    (fun j hj => m9_spmem sd j (by omega))) (by have := m9_cost keys F; omega) ?_
  rintro σ1 r1 ⟨hloc, hm, hr1, h22⟩
  subst hr1
  have hm' : σ1.mem = mem := hm
  have hl : ∀ x, x < 10 → σ1.loc x = σ0.loc x := fun x hx => hloc x (by omega) (by omega)
  set b0 : ℕ := if ∃ f < F, mem (dp+f) = 0 then 1 else 0 with hb0d
  have e22 : σ1.loc 22 = ((b0 : ℕ) : ℤ) := by rw [h22]; simp only [hb0d, σ0]; split_ifs <;> simp
  clear h22 hloc
  have hb01 : b0 ≤ 1 := by simp only [hb0d]; split_ifs <;> omega
  have hnz : b0 = 0 → ∀ j < F, 1 ≤ m9Do mem dp j := by
    intro hb j hj
    have hz : ¬ ∃ f < F, mem (dp+f) = 0 := by
      intro h; simp only [hb0d, if_pos h] at hb; omega
    have h1 : 0 ≤ mem (dp+j) := by rw [hdp j hj]; positivity
    have h2 : mem (dp+j) ≠ 0 := fun h => hz ⟨j, hj, h⟩
    simp only [m9Do]; omega
  have hvlt : ∀ t < keys, vp < lim.space := fun t ht => by
    have : 1 ≤ keys*cols := le_trans (by omega) hkc
    omega
  have tF : ∀ t < keys, t*(2*F)+2*F ≤ keys*(2*F) := fun t ht => by
    have : (t+1)*(2*F) ≤ keys*(2*F) := Nat.mul_le_mul_right _ ht
    nlinarith
  -- the slot facts, in `m9Q` form
  have hslot : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      ((m9Q mem desc kp ktp F t j : ℕ) : ℤ) ∈ r1 ∧ m9Q mem desc kp ktp F t j < lim.space ∧
      (0 ≤ mem (m9Q mem desc kp ktp F t j) →
        (mem (m9Q mem desc kp ktp F t j)).toNat < m9Do mem dp j) := by
    intro t ht j hj hc
    rw [hQeq t j hj, hDo j hj]
    exact hsl t ht ⟨j, hj⟩ hc
  have hslotOut : ∀ t < keys, ∀ j (hj : j < F), 0 ≤ m9Code mem kp F t j →
      m9Out vp (keys*cols) (m9Q mem desc kp ktp F t j) := by
    intro t ht j hj hc
    rw [hQeq t j hj]
    exact d4 t ht ⟨j, hj⟩ hc
  -- the output index of a key lies in the output buffer
  have hidx : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      (m9Iter mem desc kp ktp dp F t b0 F).2.1 < ∏ f, dout f := by
    intro t ht h0
    have hb : b0 = 0 := by
      by_contra hne; exact m9Iter_bad mem desc kp ktp dp F t b0 hne F h0
    have := m9Iter_bd mem desc kp ktp dp F t b0 (hnz hb)
      (fun j hj a b => (hslot t ht j hj a).2.2 b) F le_rfl
    rw [hprod] at this
    exact lt_of_lt_of_le this.1 this.2
  have HIn : ∀ t < keys, M9In lim r1 mem F desc kp ktp dp t b0 := by
    intro t ht
    have tF' := tF t ht
    refine ⟨fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, by omega, ?_⟩,
      fun j hj => ⟨?_, by omega⟩, fun j hj => ⟨?_, ?_, ?_, ?_⟩, fun j hj hc => hslot t ht j hj hc,
      hnz, ?_⟩
    · have := m9_spmem skp (t*(2*F)+2*j) (by exact_mod_cast (show t*(2*F)+2*j < keys*(2*F) by omega))
      rwa [← add_assoc] at this
    · have := m9_spmem sde (2+2*j) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sk (2*j) (by push_cast; omega)
    · have := m9_spmem sk (2*j+1) (by push_cast; omega); rwa [← add_assoc] at this
    · exact m9_spmem sd j (by omega)
    · exact hnn ⟨j, hj⟩
    · rw [(hkt j hj).1]; positivity
    · rw [(hkt j hj).2]; positivity
    · rw [hdp j hj]; positivity
    · rw [hprod]; omega
  have HY : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      ((ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 : ℕ) : ℤ) ∈ r1 ∧
      ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1 < lim.space ∧
      |mem (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1)| ≤ lim.word := by
    intro t ht h0
    have := hidx t ht h0
    exact ⟨m9_spmem sya _ (by exact_mod_cast this), by omega, hyw _ this⟩
  have HYo : ∀ t < keys, (m9Iter mem desc kp ktp dp F t b0 F).1 = 0 →
      m9Out vp (keys*cols) (ya+(m9Iter mem desc kp ktp dp F t b0 F).2.1) := by
    intro t ht h0
    have := hidx t ht h0
    unfold m9Out; omega
  have HC : ∀ t < keys, ∀ j < F, m9Out vp (keys*cols) (kp+t*(2*F)+2*j) ∧
      m9Out vp (keys*cols) (desc+2+2*j) ∧ m9Out vp (keys*cols) (ktp+2*j) ∧
      m9Out vp (keys*cols) (ktp+2*j+1) ∧ m9Out vp (keys*cols) (dp+j) := by
    intro t ht j hj
    have tF' := tF t ht
    unfold m9Out
    omega
  have hO : M9Outer lim r1 mem F desc kp keys ktp ya dp vp cols cl b0 :=
    { hb0 := hb01, hF := cS F (by omega), hk := cS keys (by omega), hcl := hcl, hbs := hkp
      hFs := by omega, hvs := hvs, H := HIn, hY := HY, hc := HC
      hQ := fun t ht j hj hc => hslotOut t ht j hj hc, hYo := HYo }
  have key := m9_outer (P := P) (d := d) (σ := σ1) (r := r1) (F := F) (desc := desc) (kp := kp)
    (keys := keys) (ktp := ktp) (ya := ya) (dp := dp) (vp := vp) (cols := cols) (cl := cl) (b0 := b0) hS
    (by rw [hl 0 (by omega)]; simp [σ0, frame]) (by rw [hl 1 (by omega)]; simp [σ0, frame])
    (by rw [hl 2 (by omega)]; simp [σ0, frame]) (by rw [hl 3 (by omega)]; simp [σ0, frame])
    (by rw [hl 4 (by omega)]; simp [σ0, frame]) (by rw [hl 5 (by omega)]; simp [σ0, frame])
    (by rw [hl 6 (by omega)]; simp [σ0, frame]) (by rw [hl 7 (by omega)]; simp [σ0, frame])
    (by rw [hl 8 (by omega)]; simp [σ0, frame]) (by rw [hl 9 (by omega)]; simp [σ0, frame])
    e22 (by rw [hm']; exact hO)
  refine key.mono (Nat.le_sub_of_add_le (m9_cost keys F)) ?_
  rintro σ' r' ⟨hA, hB, hC, hD⟩
  rw [hm'] at hA hB
  have tgt_in : ∀ t < keys, vp ≤ vp+t*cols+cl ∧ vp+t*cols+cl < vp+keys*cols := by
    intro t ht
    have : (t+1)*cols ≤ keys*cols := Nat.mul_le_mul_right _ ht
    have h3 : (t+1)*cols = t*cols+cols := by ring
    omega
  refine ⟨fun y hy => hA y ?_, hD, hC, fun t ht => ?_⟩
  · intro t ht
    have := tgt_in t ht
    rcases hy with hy | hy | hy
    · omega
    · omega
    · exact hy t ht
  · rw [hB t ht]
    exact h2q3m9_link mem desc kp ktp dp F t ya kt pw dout (fun f => hkt f.1 f.2)
      (fun f => hdp f.1 f.2) (fun f h1 h2 => (hsl t ht f h1).2.2 h2)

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
# H2 / Q3, the record sort: word copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- `mem[D+j] := mem[S+j]`, `j < n` (`sr`, `dr`, `nr` hold `S`, `D`, `n`; counter `jr`). -/
def h2q3sCopy (sr dr nr jr : ℕ) : Stmt :=
  Stmt.for jr (v nr) (.store (v dr +' v jr) (M (v sr +' v jr)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3s_copy {σ : State} {r : Set ℤ} {sr dr nr jr S D n : ℕ} (hS : Std lim)
    (hs : σ.loc sr = S) (hd : σ.loc dr = D) (hn : σ.loc nr = n)
    (h1 : jr ≠ sr) (h2 : jr ≠ dr) (h3 : jr ≠ nr)
    (hsrc : ∀ j < n, S+j < lim.space ∧ ((S+j : ℕ) : ℤ) ∈ r)
    (hdis : S+n ≤ D ∨ D+n ≤ S) (hsp : D+n ≤ lim.space) :
    IEnds lim P d (h2q3sCopy sr dr nr jr) σ r (40*n+20) fun σ' r' =>
      (∀ x, x ≠ jr → σ'.loc x = σ.loc x) ∧
      (∀ j < n, σ'.mem (D+j) = σ.mem (S+j)) ∧
      (∀ z, (z < D ∨ D+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < n, ((D+j : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hnw : (n : ℤ) ≤ lim.word := cS n (by omega)
  unfold h2q3sCopy
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ jr → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (D+i) = σ.mem (S+i)) ∧
      (∀ z, (z < D ∨ D+j ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ i < j, ((D+i : ℕ) : ℤ) ∈ r1) n 30 ?_ ?_ ?_ ?_ hnw ?_
  · exact ⟨fun x hx => by simp [Function.update_apply, hx], fun i hi => by omega, fun z _ => rfl,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl ⟨hloc, hm, hout, hr, hl1⟩
    have a_s : σ1.loc sr = S := by rw [hloc sr (Ne.symm h1)]; exact hs
    have a_d : σ1.loc dr = D := by rw [hloc dr (Ne.symm h2)]; exact hd
    obtain ⟨hs1, hs2⟩ := hsrc j hj
    have msh : σ1.mem (S+j) = σ.mem (S+j) := hout _ (by omega)
    have haddr : IPR lim σ1 r1 (v dr +' v jr) ((D+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a_d) (IPR.var hl) (cS _ (by omega))
    have hval : IPR lim σ1 r1 (M (v sr +' v jr)) (σ.mem (S+j)) :=
      IPR.load (IPR.addN (IPR.var a_s) (IPR.var hl) (cS _ (by omega))) hs1 msh (hr hs2)
    refine IEnds.storeL (b := D+j) haddr hval (by omega) (by simp [Expr.cost])
      fun σ2 sl sm sm' => ?_
    refine ⟨by rw [sl]; exact hl, fun x hx => ?_, fun i hi => ?_, fun z hz => ?_,
      hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩
    · simp only [Function.update_apply, if_neg hx]; rw [sl]; exact hloc x hx
    · show σ2.mem (D+i) = _
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · show σ2.mem z = _
      rw [sm' z (by omega)]; exact hout z (by omega)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl1 i (by omega))
  · intro σ1 r1 hl ⟨hloc, hm, hout, hr, hl1⟩
    exact ⟨hloc, hm, fun z hz => hout z hz, hr, hl1⟩
  · intro j σ1 r1 hj hl ⟨hloc, hm, hout, hr, hl1⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc nr (Ne.symm h3)).trans hn, trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, the record sort: the word-by-word comparison of two records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3s_lex_lt : ∀ (j : ℕ) (x y : List ℤ) (hx : j < x.length) (hy : j < y.length),
    x.take j = y.take j → x[j] < y[j] → x < y
  | 0, a :: xs, b :: ys, hx, hy, _, h => by
    exact List.cons_lt_cons_iff.mpr (Or.inl (by simpa using h))
  | j+1, a :: xs, b :: ys, hx, hy, he, h => by
    simp only [List.take_succ_cons, List.cons.injEq] at he
    have := h2q3s_lex_lt j xs ys (by simpa using hx) (by simpa using hy) he.2 (by simpa using h)
    exact List.cons_lt_cons_iff.mpr (Or.inr ⟨he.1, this⟩)

/-- Compare the records at `lp = v 10`, `rp = v 11` (width `v 1`): `v 12 := 1` if left `≤` right,
else `0`. -/
def h2q3sCmp : Stmt :=
  .set 12 (k 2) ;;
  Stmt.for 16 (v 1) (.ite (v 12 =' k 2)
    (.set 17 (M (v 10 +' v 16)) ;; .set 18 (M (v 11 +' v 16)) ;;
      .ite (v 17 <' v 18) (.set 12 (k 1)) (.ite (v 18 <' v 17) (.set 12 (k 0)) .skip)) .skip) ;;
  .ite (v 12 =' k 2) (.set 12 (k 1)) .skip

/-- The loop invariant of the comparison after `j` words. -/
def h2q3sCmpI (x y : List ℤ) (σ0 : State) (r : Set ℤ) (j : ℕ) (σ2 : State) (r2 : Set ℤ) : Prop :=
  (∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ2.loc q = σ0.loc q) ∧
    σ2.mem = σ0.mem ∧ r ⊆ r2 ∧
    ((σ2.loc 12 = 2 ∧ x.take j = y.take j) ∨ (σ2.loc 12 = 1 ∧ x < y) ∨ (σ2.loc 12 = 0 ∧ y < x))

theorem h2q3sCmpI_next {x y : List ℤ} {σ0 σ5 : State} {r r2 : Set ℤ} {j : ℕ}
    (h16 : σ5.loc 16 = j)
    (hq : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ5.loc q = σ0.loc q) (hm : σ5.mem = σ0.mem)
    (hr : r ⊆ r2)
    (hc : (σ5.loc 12 = 2 ∧ x.take (j+1) = y.take (j+1)) ∨ (σ5.loc 12 = 1 ∧ x < y) ∨
      (σ5.loc 12 = 0 ∧ y < x)) :
    σ5.loc 16 = j ∧ h2q3sCmpI x y σ0 r (j+1) { σ5 with loc := Function.update σ5.loc 16 ((j : ℤ)+1) } r2 := by
  refine ⟨h16, fun q h12 h16' h17 h18 => ?_, hm, hr, ?_⟩
  · simp only [Function.update_apply, if_neg h16']; exact hq q h12 h16' h17 h18
  · simpa [Function.update_apply] using hc

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem h2q3s_cmp {σ : State} {r : Set ℤ} {w P1 P2 : ℕ} {x y : List ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = w) (l10 : σ.loc 10 = P1) (l11 : σ.loc 11 = P2) (hww : (w : ℤ) ≤ lim.word)
    (hx : x.length = w) (hy : y.length = w) (sx : Seg σ.mem P1 x) (sy : Seg σ.mem P2 y)
    (lx : ∀ j < w, P1+j < lim.space ∧ ((P1+j : ℕ) : ℤ) ∈ r)
    (ly : ∀ j < w, P2+j < lim.space ∧ ((P2+j : ℕ) : ℤ) ∈ r) :
    IEnds lim P d h2q3sCmp σ r (60*w+40) fun σ' r' =>
      (∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ'.loc q = σ.loc q) ∧
      σ'.loc 12 = (if x ≤ y then 1 else 0) ∧ σ'.mem = σ.mem ∧ r ⊆ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  unfold h2q3sCmp
  refine IEnds.setI (IPR.const (n := 2) (by omega)) (by simp [Expr.cost]) fun σ1 s1 sl1 sm1 => ?_
  have f1 : σ1.loc 1 = w := by rw [sl1 1 (by omega)]; exact l1
  have f10 : σ1.loc 10 = P1 := by rw [sl1 10 (by omega)]; exact l10
  have f11 : σ1.loc 11 = P2 := by rw [sl1 11 (by omega)]; exact l11
  have m1 : σ1.mem = σ.mem := sm1
  refine IEnds.thenI (Q₁ := h2q3sCmpI x y σ1 r w) (48*w+6) ?_ (by simp [Expr.cost]; omega) ?_
  · refine IEnds.for (h2q3sCmpI x y σ1 r) w 40 ?_ ?_ ?_ ?_ hww (by simp [Expr.cost]; omega)
    · exact ⟨fun q _ h16 _ _ => by simp [Function.update_apply, h16], rfl, subset_rfl,
        Or.inl ⟨s1, by simp⟩⟩
    · rintro j σ2 r2 hj hl ⟨hloc, hmem, hr, hcase⟩
      have g1 : σ2.loc 1 = w := by rw [hloc 1 (by omega) (by omega) (by omega) (by omega)]; exact f1
      have g10 : σ2.loc 10 = P1 := by rw [hloc 10 (by omega) (by omega) (by omega) (by omega)]; exact f10
      have g11 : σ2.loc 11 = P2 := by rw [hloc 11 (by omega) (by omega) (by omega) (by omega)]; exact f11
      have m2 : σ2.mem = σ.mem := hmem.trans m1
      have hc : ICR lim σ2 r2 (v 12 =' k 2) (σ2.loc 12 = ((2 : ℕ) : ℤ)) :=
        ICR.eq (IPR.var rfl) (IPR.const (n := 2) (by omega))
      refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
      · have ht' : σ2.loc 12 = 2 := by simpa using ht
        have hxe : x.take j = y.take j := by
          rcases hcase with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
          · exact h
          · omega
          · omega
        have hjx : j < x.length := by omega
        have hjy : j < y.length := by omega
        obtain ⟨hx1, hx2⟩ := lx j hj
        obtain ⟨hy1, hy2⟩ := ly j hj
        have e1 : IPR lim σ2 r2 (M (v 10 +' v 16)) x[j] :=
          IPR.load (IPR.addN (IPR.var g10) (IPR.var hl) (cS _ (by omega))) hx1
            (by rw [m2]; exact sx j hjx) (hr hx2)
        refine IEnds.setI e1 (by simp [Expr.cost]) fun σ3 s3 sl3 sm3 => ?_
        have h3_11 : σ3.loc 11 = P2 := by rw [sl3 11 (by omega)]; exact g11
        have h3_16 : σ3.loc 16 = j := by rw [sl3 16 (by omega)]; exact hl
        have e2 : IPR lim σ3 r2 (M (v 11 +' v 16)) y[j] :=
          IPR.load (IPR.addN (IPR.var h3_11) (IPR.var h3_16) (cS _ (by omega))) hy1
            (by rw [sm3, m2]; exact sy j hjy) (hr hy2)
        refine IEnds.setI e2 (by simp [Expr.cost]) fun σ4 s4 sl4 sm4 => ?_
        have h4_17 : σ4.loc 17 = x[j] := by rw [sl4 17 (by omega)]; exact s3
        have hlt : ICR lim σ4 r2 (v 17 <' v 18) (x[j] < y[j]) :=
          ICR.lt (IPR.var h4_17) (IPR.var s4)
        have hlt2 : ICR lim σ4 r2 (v 18 <' v 17) (y[j] < x[j]) :=
          ICR.lt (IPR.var s4) (IPR.var h4_17)
        have hm4 : σ4.mem = σ1.mem := by rw [sm4, sm3, hmem]
        have h4_16 : σ4.loc 16 = j := by rw [sl4 16 (by omega)]; exact h3_16
        have h4q : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ4.loc q = σ1.loc q := fun q a b c e => by
          rw [sl4 q e, sl3 q c, hloc q a b c e]
        refine IEnds.iteL hlt (fun hl1 => ?_) (fun hl1 => ?_) (by simp [Cond.cost, Expr.cost])
        · refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
          refine h2q3sCmpI_next (by rw [sl5 16 (by omega)]; exact h4_16) (fun q a b c e => ?_)
            (by rw [sm5, hm4]) hr (Or.inr (Or.inl ⟨by simpa using s5, ?_⟩))
          · rw [sl5 q a, h4q q a b c e]
          · exact h2q3s_lex_lt j x y hjx hjy hxe hl1
        · refine IEnds.iteL hlt2 (fun hl2 => ?_) (fun hl2 => ?_) (by simp [Cond.cost, Expr.cost])
          · refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]) fun σ5 s5 sl5 sm5 => ?_
            refine h2q3sCmpI_next (by rw [sl5 16 (by omega)]; exact h4_16) (fun q a b c e => ?_)
              (by rw [sm5, hm4]) hr (Or.inr (Or.inr ⟨by simpa using s5, ?_⟩))
            · rw [sl5 q a, h4q q a b c e]
            · exact h2q3s_lex_lt j y x hjy hjx hxe.symm hl2
          · have h412 : σ4.loc 12 = 2 := by rw [sl4 12 (by omega), sl3 12 (by omega)]; exact ht'
            have hxy : x[j] = y[j] := by
              rcases lt_trichotomy x[j] y[j] with h | h | h
              · exact absurd h hl1
              · exact h
              · exact absurd h hl2
            refine IEnds.skip (h2q3sCmpI_next h4_16 h4q hm4 hr (Or.inl ⟨h412, ?_⟩))
            rw [List.take_succ, List.take_succ, hxe, List.getElem?_eq_getElem hjx,
              List.getElem?_eq_getElem hjy, hxy]
      · have hc' : (σ2.loc 12 = 2 ∧ x.take (j+1) = y.take (j+1)) ∨ (σ2.loc 12 = 1 ∧ x < y) ∨
            (σ2.loc 12 = 0 ∧ y < x) := by
          rcases hcase with ⟨h, -⟩ | h | h
          · exact absurd (by simpa using h) ht
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
        exact IEnds.skip (h2q3sCmpI_next hl hloc hmem hr hc')
    · intro σ2 r2 hl h
      exact h
    · rintro j σ2 r2 hj hl ⟨hloc, hmem, hr, hcase⟩
      exact ⟨trivial, by simpa [Expr.val] using (hloc 1 (by omega) (by omega) (by omega) (by omega)).trans f1,
        trivial⟩
  · rintro σ5 r5 ⟨hloc, hmem, hr, hcase⟩
    have hc : ICR lim σ5 r5 (v 12 =' k 2) (σ5.loc 12 = ((2 : ℕ) : ℤ)) :=
      ICR.eq (IPR.var rfl) (IPR.const (n := 2) (by omega))
    have hloc' : ∀ q, q ≠ 12 → q ≠ 16 → q ≠ 17 → q ≠ 18 → σ5.loc q = σ.loc q := fun q a b c e => by
      rw [hloc q a b c e, sl1 q a]
    refine IEnds.iteL hc (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost] <;> omega)
    · have ht' : σ5.loc 12 = 2 := by simpa using ht
      have hxe : x = y := by
        rcases hcase with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · rwa [List.take_of_length_le hx.le, List.take_of_length_le hy.le] at h
        · omega
        · omega
      refine IEnds.setL (IPR.const (n := 1) (by omega)) (by simp [Expr.cost] <;> omega) fun σ6 s6 sl6 sm6 => ?_
      refine ⟨fun q a b c e => ?_, ?_, ?_, hr⟩
      · rw [sl6 q a, hloc' q a b c e]
      · rw [if_pos hxe.le]; simpa using s6
      · rw [sm6, hmem, m1]
    · refine IEnds.skip ⟨hloc', ?_, by rw [hmem, m1], hr⟩
      rcases hcase with ⟨h, -⟩ | ⟨h, hxy⟩ | ⟨h, hxy⟩
      · exact absurd (by simpa using h) ht
      · rw [if_pos hxy.le]; exact h
      · rw [if_neg (not_le.mpr hxy)]; exact h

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
# H2 / Q3, owners `incid`, I1 `iroute`: `pow5(n)` and `zero(a, len)`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `pow5(n) = 5^n`; registers `0 n, 1 t, 2 acc`. -/
def h2q3nikPow5Body : List Sm := [.set 2 (v 2 *' k 5)]
def h2q3nikPow5 : Stmt :=
  smStmt [.set 2 (k 1)] ;; (Stmt.for 1 (v 0) (smStmt h2q3nikPow5Body) ;; smStmt [.set 0 (v 2)])

/-- `zero(a, len)` is the marg zeroing loop `h2q3m3Zero` (`h2q3m3Zero_imeets`, `m3zeroMem`). -/
abbrev h2q3nikZero : Stmt := h2q3m3Zero

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nikPow5_iter (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 0 = n ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 1 = j ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).ρ 2 = 5^j ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).μ = μ ∧
      (smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    simp [smRun, h2q3nikPow5Body, Sm.step, slEv, Function.update_apply, h0, h1, h2, hm, hr, pow_succ]

include E in
theorem nikPow5_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikPow5)
    (n : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(n : ℤ)] μ r0 (30*n+30)
      fun ret μ' r' => ret = ((5^n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikPow5_iter E n μ r0
  have hp1 : 1 ≤ 5^(n+1) := Nat.one_le_pow _ _ (by omega)
  have p5 : ∀ j ≤ n, 5^(j+1) ≤ B := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hw
  refine (m3proc3_imeets (d := d) E hB [.set 2 (k 1)] [.set 0 (v 2)] h2q3nikPow5Body 1 (v 0) n
    [n] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, Sm.step, slRok, slEv, and_true]; omega
  · simp [h2q3nikPow5Body, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := hit j hj
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    simp [slRok, slEv, h0]
  · intro j hj
    obtain ⟨h0, h1, h2, hm, hr⟩ := hit j hj.le
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) j = s at *
    have := p5 j hj.le
    simp [smOk, h2q3nikPow5Body, Sm.ok, slRok, slEv, h2]
    omega
  · simp [smOk, Sm.ok, slRok]
  · unfold m3cost
    simp [smCost, Sm.cost, Expr.cost, h2q3nikPow5Body, Finset.sum_const]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', hm, hr⟩ := hit n le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E h2q3nikPow5Body 1 (smRun E [.set 2 (k 1)] (m3init [n] μ r0)) n = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h2']
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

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
# H2 / Q3, owners `incid` natives: counting loops with a hand-proved body

Like `smFor_iends`, but the body is any statement whose effect is a state function `stp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def nikIter (stp : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := stp (nikIter stp i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem nikIter_counter (stp : SlSt → SlSt) (i : ℕ) (s0 : SlSt) :
    ∀ j, (nikIter stp i s0 j).ρ i = j
  | 0 => by simp [nikIter]
  | j+1 => by simp [nikIter]

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (bs : Stmt)
    (stp : SlSt → SlSt) (cst : SlSt → ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hdest : ∀ s, (stp s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (nikIter stp i s0 j).ρ B hi ∧ slEv (nikIter stp i s0 j).ρ hi = n)
    (hbody : ∀ j < n, ∀ r, (nikIter stp i s0 j).r ⊆ r →
      IEnds lim P d bs (nikIter stp i s0 j).σ r (cst (nikIter stp i s0 j))
        fun σ' r' => σ' = (stp (nikIter stp i s0 j)).σ ∧ (stp (nikIter stp i s0 j)).r ⊆ r')
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi bs) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+cst (nikIter stp i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (nikIter stp i s0 n).σ ∧ (nikIter stp i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (nikIter stp i s0 j).σ ∧ (nikIter stp i s0 j).r ⊆ r) n
    (fun j => cst (nikIter stp i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [nikIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hbody j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (stp (nikIter stp i s0 j)).ρ i = j := by
      rw [hdest]; exact nikIter_counter stp i s0 j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [nikIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (stp (nikIter stp i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (nikIter stp i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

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
# H2 / Q3, owners `incid`, I1 `iroute`: the shell mask `smask(qa, n, d)`

`Σ_{i<n, mem[qa+n+i] = d} 2^i`. The shell cells may be negative (a site in no shell), so the
comparison reads the cell directly (no `ld` into a natural register).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- Registers `0 qa, 1 n, 2 d, 3 t, 4 acc, 5 pw, 9 qa+n`. -/
def h2q3nikMkPre : List Sm := [.set 4 (k 0), .set 5 (k 1), .set 9 (v 0 +' v 1)]
def h2q3nikMkBs : Stmt :=
  (.ite (.eq (M (v 9 +' v 3)) (v 2)) (.set 4 (v 4 +' v 5)) .skip) ;; .set 5 (v 5 *' k 2)
def h2q3nikMkPost : List Sm := [.set 0 (v 4)]
def h2q3nikMask : Stmt :=
  smStmt h2q3nikMkPre ;; (Stmt.for 3 (v 1) h2q3nikMkBs ;; smStmt h2q3nikMkPost)

def nikMkStp (s : SlSt) : SlSt :=
  { s with ρ := Function.update (Function.update s.ρ 4
      (if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5 else s.ρ 4)) 5 (s.ρ 5 * 2) }

/-- The mask of the first `j` sites. -/
def nikMkSum (f : ℕ → ℤ) (d j : ℕ) : ℕ := ∑ i ∈ Finset.range j, if f i = (d : ℤ) then 2^i else 0

/-- An environment without calls. -/
def nikE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem nikMk_body (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (r : Set ℤ) (hr : s.r ⊆ r)
    (hsp : s.ρ 9 + s.ρ 3 < lim.space) (hlive : ((s.ρ 9 + s.ρ 3 : ℕ) : ℤ) ∈ s.r)
    (hs9 : s.ρ 9 + s.ρ 3 ≤ B) (hs4 : s.ρ 4 + s.ρ 5 ≤ B) (hs5 : s.ρ 5 * 2 ≤ B) (hB2 : 2 ≤ B) :
    IEnds lim P d h2q3nikMkBs s.σ r 30
      fun σ' r' => σ' = (nikMkStp s).σ ∧ (nikMkStp s).r ⊆ r' := by
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  unfold h2q3nikMkBs
  have ha : slRok s.ρ B (v 9 +' v 3) := ⟨trivial, trivial, by simp only [slEv]; omega⟩
  have hae := slEsr (r := r) hσ hB _ ha
  have hMs : (M (v 9 +' v 3)).Safe lim s.σ := ⟨hae.1, by
    rw [hae.2.1]; exact ⟨by positivity, by exact_mod_cast hsp⟩⟩
  have hMr : OracleNativeExpressionReads s.σ r (M (v 9 +' v 3)) :=
    ⟨hae.2.2, by rw [hae.2.1]; exact hr hlive⟩
  have hv2 := slEsr (r := r) hσ hB (v 2) trivial
  have hMv : (M (v 9 +' v 3)).val s.σ = s.μ (s.ρ 9 + s.ρ 3) := by
    simp only [Expr.val, hae.2.1, slEv]; simp [Int.toNat_natCast]; rfl
  have hHold : Cond.Holds s.σ (M (v 9 +' v 3) =' v 2) ↔ s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) := by
    simp only [Cond.Holds]; rw [hMv]; rfl
  have hv5 := slEsr (r := r) hσ hB (v 5 *' k 2) ⟨trivial, hB2, by simpa [slEv] using hs5⟩
  refine IEnds.seq 24 (T := 30) (Q₁ := fun σ' r' => σ' =
      { s.σ with loc := Function.update s.σ.loc 4 ((if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5
        else s.ρ 4 : ℕ) : ℤ) } ∧ s.r ⊆ r') ?_ ?_ (by omega)
  · refine IEnds.ite (T := 24) ⟨hMs, hv2.1⟩ ⟨hMr, hv2.2.2⟩ (fun ht => ?_) (fun ht => ?_) ?_
    · have hh := hHold.mp ht
      have hs := slEsr (r := r) hσ hB (v 4 +' v 5) ⟨trivial, trivial, hs4⟩
      refine IEnds.set hs.1 hs.2.2 (by simp [Expr.cost, Cond.cost]) ?_
      rw [hs.2.1]
      simp only [hh, ite_true]
      exact ⟨by simp [slEv], hr⟩
    · have hh : ¬ s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) := fun h => ht (hHold.mpr h)
      refine IEnds.skip ?_
      simp only [hh, ite_false]
      have hup : Function.update s.σ.loc 4 (s.ρ 4 : ℤ) = s.σ.loc := by
        funext x; by_cases hx : x = 4
        · subst hx; simp [Function.update_apply, hσ]
        · simp [Function.update_apply, hx]
      refine ⟨?_, hr⟩
      simp only [hup]
    · simp [Cond.cost, Expr.cost]
  · rintro σ1 r1 ⟨rfl, hr1⟩
    set acc' : ℕ := if s.μ (s.ρ 9 + s.ρ 3) = (s.ρ 2 : ℤ) then s.ρ 4 + s.ρ 5 else s.ρ 4 with hacc
    let s1 : SlSt := { s with ρ := Function.update s.ρ 4 acc' }
    have e1 : ({ s.σ with loc := Function.update s.σ.loc 4 (acc' : ℤ) } : State) = s1.σ := by
      simp only [SlSt.σ, s1, State.mk.injEq, and_true]; exact update_σ_loc s 4 acc'
    rw [e1]
    have hok : (Sm.set 5 (v 5 *' k 2)).ok nikE0 lim P d B s1 := by
      simp only [Sm.ok, slRok, slEv, s1, Function.update_apply]
      simpa using ⟨hB2, hs5⟩
    have := Sm.iends nikE0 (P := P) (d := d) hB (.set 5 (v 5 *' k 2)) s1 r1 hr1 hok
    have hstep : (Sm.set 5 (v 5 *' k 2)).step nikE0 s1 = nikMkStp s := by
      simp only [Sm.step, nikMkStp, slEv, s1, Function.update_apply, hacc]
      simp
    rw [hstep] at this
    refine this.mono (by simp [Sm.cost, Expr.cost]) fun σ' r' h => h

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
# H2 / Q3, owners `incid` natives: `pre ; for ; post` with a hand-proved loop body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nikProc3_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (pre post : List Sm) (bs : Stmt)
    (stp : SlSt → SlSt) (cst : SlSt → ℕ) (i : ℕ) (hi : Expr) (n : ℕ) (vals : List ℕ)
    (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hp : P[p]? = some (smStmt pre ;; (Stmt.for i hi bs ;; smStmt post)))
    (hpre : smOk E lim P d B pre (m3init vals μ r0))
    (hdest : ∀ s, (stp s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (nikIter stp i (smRun E pre (m3init vals μ r0)) j).ρ B hi ∧
      slEv (nikIter stp i (smRun E pre (m3init vals μ r0)) j).ρ hi = n)
    (hbody : ∀ j < n, ∀ r, (nikIter stp i (smRun E pre (m3init vals μ r0)) j).r ⊆ r →
      IEnds lim P d bs (nikIter stp i (smRun E pre (m3init vals μ r0)) j).σ r
        (cst (nikIter stp i (smRun E pre (m3init vals μ r0)) j))
        fun σ' r' => σ' = (stp (nikIter stp i (smRun E pre (m3init vals μ r0)) j)).σ ∧
          (stp (nikIter stp i (smRun E pre (m3init vals μ r0)) j)).r ⊆ r')
    (hpost : smOk E lim P d B post (nikIter stp i (smRun E pre (m3init vals μ r0)) n))
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0
      (smCost E pre (m3init vals μ r0) +
        (((∑ j ∈ Finset.range n, (hi.cost+cst (nikIter stp i (smRun E pre (m3init vals μ r0)) j)+7))+
          hi.cost+5) + smCost E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)))
      fun ret μ' r' =>
        ret = (((smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).ρ 0 : ℕ) : ℤ) ∧
        μ' = (smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).μ ∧
        (smRun E post (nikIter stp i (smRun E pre (m3init vals μ r0)) n)).r ⊆ r' := by
  refine IMeets.of_body hp ?_
  rw [← m3init_σ]
  have h0 := smIEnds E hB pre (m3init vals μ r0) r0 (Set.Subset.refl _) hpre
  refine IEnds.seq _ h0 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  refine IEnds.seq _ (nikFor_iends hB i hi n bs stp cst (smRun E pre (m3init vals μ r0)) r1 hr1
    hdest hhi hbody hn) ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  refine ((smIEnds E hB post _ r2 hr2 hpost).mono (by omega) ?_)
  rintro σ' r' ⟨rfl, hr⟩
  exact ⟨rfl, rfl, hr⟩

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
# H2 / Q3, owners `incid`, I1 `iroute`: `smask` loop invariant and `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem nikMkSum_lt (f : ℕ → ℤ) (d : ℕ) : ∀ j, nikMkSum f d j < 2^j
  | 0 => by simp [nikMkSum]
  | j+1 => by
    have := nikMkSum_lt f d j
    simp only [nikMkSum, Finset.sum_range_succ] at this ⊢
    rw [pow_succ]; split_ifs <;> omega

/-- The initial state of the loop. -/
def nikMkS0 (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) : SlSt :=
  smRun nikE0 h2q3nikMkPre (m3init [qa, n, d] μ r0)

theorem nikMk_iter (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ n, (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 0 = qa ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 1 = n ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 2 = d ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 3 = j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 4 = nikMkSum (fun i => μ (qa+n+i)) d j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 5 = 2^j ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).ρ 9 = qa+n ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).μ = μ ∧
      (nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [nikIter, nikMkS0, h2q3nikMkPre, smRun, m3init, Sm.step, slEv, nikMkSum, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr⟩ := ih (by omega)
    simp only [nikIter]
    generalize nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) j = s at *
    simp [nikMkStp, Function.update_apply, h0, h1, h2, h3, h4, h5, h9, hm, hr, nikMkSum,
      Finset.sum_range_succ, pow_succ]
    split_ifs <;> rfl

section

variable {lim : Limits} {P : Program} {d' B : ℕ}

theorem nikMask_imeets {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3nikMask)
    (qa n d : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hw : 2^(n+1) ≤ B) (hq : qa+n+n+1 ≤ B)
    (hsp : qa+n+n ≤ lim.space) (hlive : ∀ i < n, ((qa+n+i : ℕ) : ℤ) ∈ r0)
    (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d' [(qa : ℤ),(n : ℤ),(d : ℤ)] μ r0 (60*n+60)
      fun ret μ' r' => ret = ((nikMkSum (fun i => μ (qa+n+i)) d n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nikMk_iter qa n d μ r0
  have hp2 : 1 ≤ 2^(n+1) := Nat.one_le_two_pow
  have hB2 : 2 ≤ B := by
    have : 2 ≤ 2^(n+1) := by
      calc 2 = 2^1 := by norm_num
        _ ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have e0 : nikMkS0 qa n d μ r0 = smRun nikE0 h2q3nikMkPre (m3init [qa, n, d] μ r0) := rfl
  refine (nikProc3_imeets (d := d') nikE0 hB h2q3nikMkPre h2q3nikMkPost h2q3nikMkBs nikMkStp
    (fun _ => 30) 3 (v 1) n [qa, n, d] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, h2q3nikMkPre, Sm.ok, Sm.step, slRok, slEv, m3init, and_true]
    simp [Function.update_apply, List.getD]
    omega
  · intro s; simp [nikMkStp, Function.update_apply]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr⟩ := hit j hj
    rw [← e0]
    simp [slRok, slEv, h1]
  · intro j hj r hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h9, hm, hr0⟩ := hit j hj.le
    rw [← e0] at hr ⊢
    have hl := nikMkSum_lt (fun i => μ (qa+n+i)) d j
    have p1 : 2^j ≤ 2^n := Nat.pow_le_pow_right (by omega) hj.le
    have p2 : 2^(j+1) ≤ 2^(n+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have p3 : 2^(j+1) = 2^j*2 := by ring
    refine nikMk_body hB _ r (by rw [hr0] at hr ⊢; exact hr0.symm ▸ hr) ?_ ?_ ?_ ?_ ?_ hB2
    · rw [h9, h3]; omega
    · rw [h9, h3, hr0]; exact hlive j hj
    · rw [h9, h3]; omega
    · rw [h4, h5]; omega
    · rw [h5]; omega
  · simp [smOk, h2q3nikMkPost, Sm.ok, slRok]
  · simp [smCost, Sm.cost, Expr.cost, h2q3nikMkPre, h2q3nikMkPost, Finset.sum_const, nikMkS0, nikIter]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4, h5, h9, hm, hr⟩ := hit n le_rfl
    simp only [← e0] at h1 h2 h3
    generalize nikIter nikMkStp 3 (nikMkS0 qa n d μ r0) n = s at *
    simp only [smRun, h2q3nikMkPost, Sm.step, slEv, Function.update_apply] at h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [h4]
    · rw [h2]; exact hm
    · rw [← hr]; exact h3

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
# H2 / Q3, b2' `owners` / `keys`: formats and procedure specifications

The keys stage (`H2Q3NGrp → H2Q3NKeys`) writes, per group record `s` (descriptor
`gd s = [τ, code, tag, (p_f, ω_f)_f]`), the record `[tag, entry, keys, descPtr, keyPtr]`, the
descriptor without its tag, and the key list `H2Q3NRecAt`: every combination over the units of
`none` (`[-1, 0]`) or a raw key fitting `(p_f, ω_f)`.

| part | procedure | calls | size |
|---|---|---|---|
| leaf | `oglob` (`H2Q3NOglobL`), `cdig` (`H2Q3NCdigL`), `prod` (`H2Q3NProdL`) | – | (lib) |
| samples | `consts`, `valid`/`ctx` (`H2Q3SClassSpec`) | – | (samples P3b, P7a) |
| K1 | `kunit(u, ωc, out)`: the options of one unit (`none`, then the fitting raw keys) | – | M |
| K2 | `krec(r₃, g, s, …)`: one record | `cdig, ctx, kunit, prod` | L |
| K3 | `driver` | `oglob, krec` | M |

**Fitting keys** (`KeyFits ρ p ω κ`) for a routed `ω` (`ω` is `none` on the erased mask): `κ.1` is
`ω` with exactly `Σ_d w_d` of its resolved sites unresolved, `κ.2 d = ρ_d` for `d < j` and `0`
above. So `kunit` enumerates the `Σw`-subsets of the resolved sites of `ω` (an odometer over
combinations, no division) and writes `[code κ.1, Σ_{d<j} ρ_d·(n+1)^d]` (`h2Q3RawKeyWords`).

**K2 `krec`**: from `gd s`: `cdig` of `code` (`dg`), then per unit `ctx` and `kunit` (option lists
in the workspace), `prod` with the empty header into the key area, the descriptor copy, and the
record `[tag, entTab[τ·NC+code], keys, descPtr, keyPtr]` at `grp+5s`.

**K3 driver** (group record `[fr, r₀, ng, gdT, rOff]` at `r₃`, frontier `fr₃`). From `fr₃`: the
globals `g`, the record table `grp` (`5·ng`), the workspace, then per record the descriptor copy and
its keys, finally the record `[fr', r₀, ng, gdT, rOff, grp]` (6 cells, above every table).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The objects of `H2Q3NGrp` with the record position `r₃` and its frontier `fr₃`. -/
structure H2Q3NGObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  o : H2Q3NObj C x hp
  ng : ℕ
  gdT : ℕ
  rOff : ℕ
  gd : Fin ng → List ℤ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  rPtr : Fin (h2QReqs x hp) → ℕ
  r₃ : ℕ
  fr₃ : ℕ

namespace H2Q3NGObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)

/-- The `H2Q3NGrp` record of the objects at `r₃`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  k.o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ k.o.fr₀ ≤ k.r₃ ∧
    Seg mem k.r₃ [(k.fr₃ : ℤ),(k.o.r₀ : ℤ),(k.ng : ℤ),(k.gdT : ℤ),(k.rOff : ℤ)] ∧
    oracleLightDenseSpan live k.r₃ 5 ∧ k.r₃+5 ≤ k.fr₃ ∧
    H2Q3SIn live 0 k.r₃ k.gdT (k.ng*(3+2*k.o.F)) ∧
    (∀ s, Seg mem (k.gdT+s.val*(3+2*k.o.F)) (k.gd s)) ∧
    (∀ s, (k.gd s).length = 3+2*k.o.F) ∧ (∀ s s' : Fin k.ng, s < s' → k.gd s < k.gd s') ∧
    H2Q3SIn live 0 k.r₃ k.rOff (2*h2QReqs x hp) ∧
    (∀ z, Seg mem (k.rOff+2*z.val) [(k.rPtr z : ℤ),((k.rl z).length : ℤ)] ∧
      Seg mem (k.rPtr z) ((k.rl z).map fun s => (s.val : ℤ)) ∧
      H2Q3SIn live 0 k.r₃ (k.rPtr z) (k.rl z).length ∧
      (k.rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e) ∧
    (∀ s, ∃ z, s ∈ k.rl z) ∧
    (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n]

end H2Q3NGObj

/-- `H2Q3NGrp` is `Rec` for some objects. -/
theorem h2q3nkey_grp_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3NGrp C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ k : H2Q3NGObj C x hp, k.r₃ = r ∧ k.fr₃ = fr ∧
        k.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨o,ng,gdT,rOff,gd,rl,rPtr,h⟩
    exact ⟨⟨o,ng,gdT,rOff,gd,rl,rPtr,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨k,rfl,rfl,h⟩
    exact ⟨k.o,k.ng,k.gdT,k.rOff,k.gd,k.rl,k.rPtr,h⟩

/-- The read-only inputs of the keys procedures: the group record of `k` (below `k.fr₃`). -/
def H2Q3NGEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-! ## Pure layer -/

/-- The option words of one unit: `[-1, 0]` for `none`, the raw key words of a fitting key. -/
def H2Q3NOptW {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre) (ω : Word U.n)
    (kw : List ℤ) : Prop :=
  ∃ ko : Option (UnitAct.RawKey U), (∀ κ, ko = some κ → A.KeyFits ρ p ω κ) ∧ kw = h2Q3NKeyW U ko

/-- The key words of a descriptor `e` (the key list of `H2Q3NRecAt`, as a set). -/
def h2Q3NKSet {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (e : List ℤ) : Set (List ℤ) :=
  {kw | ∃ (t : ℕ) (τ : Fin o.T) (c : (o.G.fam τ).Cls) (p : ∀ f, (o.act τ c f).Pre)
    (ω : ∀ f, Word ((o.G.fam τ).U f).n) (k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f))),
    h2Q3NIsDesc o e t τ c p ω ∧
    (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
    kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f)}

/-- The key count of a descriptor. -/
def h2Q3NKCnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
    (e : List ℤ) : ℕ :=
  (h2Q3NKSet o e).ncard

/-! ## Sizes and work -/

/-- The `kunit` scans of one record: per unit `(2^n+1)(n+1)(L+2)` (the clock of `kunit`), the
largest over the partitions. (Added: `kunit` scans all `2^n` masks even when few are valid.) -/
def h2Q3NKUnitW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  Finset.univ.sup fun τ : Fin o.T => ∑ f, (2^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)

/-- The per-record overhead: the digits, `ctx` per unit, the `kunit` scans. -/
def h2Q3NKRecW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3) + h2Q3NKUnitW o

/-- The per-record workspace: digits, unit context and its scratch, the option lists
(`≤ 1+2^{n_f}` items of width 2 per unit), the item table. -/
def h2Q3NKWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) : ℕ :=
  o.F*(o.L+1)+h2Q3SCtxW o.L+(h2QSites x hp+o.L+8)+o.F*(2*2^(h2QSites x hp)+4)+16

/-- The keys work. -/
def h2Q3NKeyWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) : ℕ :=
  ∑ s, (h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)) +
    k.o.T*(h2QSites x hp+k.o.F+1)+1

/-- The keys cells. -/
def h2Q3NKeyCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NGObj C x hp) : ℕ :=
  (10+k.o.T*k.o.F)+5*k.ng+h2Q3NKWs k.o+∑ s, ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F))+16

/-! ## Linking -/

/-- Entry addresses of the keys procedures. -/
structure H2Q3NKAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  oglob : ℕ
  cdig : ℕ
  prod : ℕ
  kunit : ℕ
  krec : ℕ
  driver : ℕ

/-- The samples addresses of the keys library (only `consts`, `valid`, `ctx` are linked). -/
def H2Q3NKAddr.toS (A : H2Q3NKAddr) : H2Q3SAddr where
  rank := 0
  wiTab := 0
  shaped := 0
  inc := 0
  elig := 0
  keyFits := 0
  route := 0
  covHat := 0
  capHat := 0
  consts := A.consts
  sets := 0
  greedy := 0
  complete := 0
  valid := A.valid
  ctx := A.ctx
  unitRun := 0
  driver := 0

/-- A relocatable part of the keys library. -/
structure H2Q3NKPart (m : ℕ) (own : H2Q3NKAddr → Fin m → ℕ)
    (Need Give : H2Q3NKAddr → Program → Prop) where
  lib : H2Q3NKAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NKAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- A samples part as a keys part. -/
def H2Q3SPart.toNK {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3NKPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-- A shared leaf as a keys part. -/
def H2Q3NLeaf.toNK {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NKAddr → ℕ) :
    H2Q3NKPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications -/

/-- (K1) `kunit(u, ωc, out)`: with the unit context of `(A, ρ)` at `u` and the owner word code
`ωc = code ω` (`ω` is `none` on the erased mask of the ghost prefix `p`), writes a duplicate-free
list of option words (`H2Q3NOptW`, width 2) at `out` and returns its length. -/
def H2Q3NKunitSpec (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : Ac.Pre)
    (ω : Word U.n) (μ : ℕ → ℤ) (r : Set ℤ) (u top out sites : ℕ),
    H2Q3SCtxAt U Ac ρ μ r u top → H2Q3SBnd U Ac ρ → (∀ i ∈ Ac.erased p, ω i = none) →
    top ≤ out → U.n ≤ sites → out+2*(1+2^sites) ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((h2Q3SUnitWord sites U.L : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.kunit d [(u : ℤ),(h2Q3WordCode ω : ℤ),(out : ℤ)] μ r
      (c*((2^U.n+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => ∃ l : List (List ℤ), ret = (l.length : ℤ) ∧ l.length ≤ 1+2^U.n ∧
        l.Nodup ∧ (∀ kw, kw ∈ l ↔ H2Q3NOptW Ac ρ p ω kw) ∧ (∀ kw ∈ l, kw.length = 2) ∧
        SameOutside μ μ' out (2*l.length) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' out (2*l.length) ∧
        Seg μ' out l.flatten)

/-- (K2) `krec(r₃, g, grp, s, ws, kp)`: record `s` with the globals at `g`, the workspace at `ws`
(`h2Q3NKWs`), its descriptor copy and keys from `kp`; returns the end `kp'` of its outputs. -/
def H2Q3NKrecSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NGObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g grp ws kp : ℕ) (s : Fin k.ng),
    H2Q3NGEnv C Q Nb M ε ps lim k mem live →
    H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g (g+(10+k.o.T*k.o.F)) →
    k.fr₃ ≤ g → g+(10+k.o.T*k.o.F) ≤ grp → grp+5*k.ng ≤ ws → ws+h2Q3NKWs k.o ≤ kp →
    oracleLightDenseSpan live grp (5*k.ng) →
    kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ lim.space → Std lim → d+6 ≤ lim.depth →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.krec d [(k.r₃ : ℤ),(g : ℤ),(grp : ℤ),(s.val : ℤ),(ws : ℤ),(kp : ℤ)] mem live
      (c*(h2Q3NKRecW k.o+(h2Q3NKCnt k.o (k.gd s)+1)*(2*k.o.F+1)*(h2QSites x hp+1)*(k.o.L+2)))
      (fun ret μ' r' => ret = ((kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) : ℕ) : ℤ) ∧
        SameOn (fun y => (y < grp+5*s.val ∨ grp+5*s.val+5 ≤ y) ∧ (y < ws ∨ ws+h2Q3NKWs k.o ≤ y) ∧
          (y < kp ∨ kp+(2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' kp ((2+2*k.o.F)+h2Q3NKCnt k.o (k.gd s)*(2*k.o.F)) ∧
        ∃ (t : ℕ) (τ : Fin k.o.T) (cc : (k.o.G.fam τ).Cls) (p : ∀ f, (k.o.act τ cc f).Pre)
          (ω : ∀ f, Word ((k.o.G.fam τ).U f).n) (kl : List (List ℤ)),
          h2Q3NIsDesc k.o (k.gd s) t τ cc p ω ∧
          Seg μ' (grp+5*s.val) [(t : ℤ),(k.o.entC τ cc : ℤ),(kl.length : ℤ),(kp : ℤ),
            ((kp+(2+2*k.o.F) : ℕ) : ℤ)] ∧
          Seg μ' kp ((k.gd s).eraseIdx 2) ∧ kl.Nodup ∧ Seg μ' (kp+(2+2*k.o.F)) kl.flatten ∧
          kl.length = h2Q3NKCnt k.o (k.gd s) ∧
          ∀ kw, kw ∈ kl ↔ ∃ kk : ∀ f, Option (UnitAct.RawKey ((k.o.G.fam τ).U f)),
            (∀ f κ, kk f = some κ →
              (k.o.act τ cc f).KeyFits ((k.o.G.fam τ).clsρ cc f) (p f) (ω f) κ) ∧
            kw = (List.finRange k.o.F).flatMap fun f => h2Q3NKeyW _ (kk f))

/-- (K3) **The stage body** at `driver`. Cells below `fr₃` are unchanged. -/
def H2Q3NKDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NKAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NGObj C x hp),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+8 ≤ lim.depth →
    k.fr₃+h2Q3NKeyCells k ≤ lim.space →
    (0 < k.o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word) →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NKeyWork k+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(k.r₃ : ℤ),(k.fr₃ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ k.fr₃ ≤ r' ∧ r'+6 ≤ k.fr₃+h2Q3NKeyCells k ∧
        out.mem r' = ((r'+6 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < k.fr₃, out.mem z = mem z) ∧
        H2Q3NKeys C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+6)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
| part | size | notes |
|---|---|---|
| `h2q3nkey_k1_kunit` | M | decode `ω` against `5^i`; the resolved sites; `[-1,0]` then the `Σw`-combinations (odometer); key word `code κ.1` by Horner in base 5, erased word `Σ_{d<j} ρ_d (n+1)^d` |
| `h2q3nkey_k2_krec` | L | module doc of the Fmt; `KeyFits` membership of products (`h2Q3NProd`), `Nodup` of products of duplicate-free fixed-width lists; `ω` none on the erased mask and `ρ_d ≤ n` from `h2Q3NRte` (every record is routed: `∀ s, ∃ z`); `kl.length = h2Q3NKCnt` by injectivity of the descriptor (`h2Q3ClsCode`, `h2Q3WordCode`) |
| `h2q3nkey_k3_driver` | M | loop over the records; frames; `H2Q3NRecAt` from the `krec` outputs |
| `h2q3nkey_cost` | M | math: `Σ_s h2Q3NKCnt (gd s) = Σ_g keys g` of the explicit owner, inventory and `h2Q3_rowKeyArea` (`rows ≥ 1`) |
| `h2q3nkey_caps` | M | math: every-input caps (`h2Q3NKCnt ≤ Π_f (1+2^{n_f}) ≤ 2^F·2^{sites}`) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option linter.unusedVariables false in
/-- (K1, M) -/
def h2q3nkey_k1_kunit.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.kunit) (fun _ _ => True) (H2Q3NKunitSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K2, L) -/
def h2q3nkey_k2_krec.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a cd cp c1 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.krec)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
        H2Q3NProdL cp A.prod P ∧ H2Q3NKunitSpec c1 A P)
      (H2Q3NKrecSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K3, M) -/
def h2q3nkey_k3_driver.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (cg c2 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NKPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
      (H2Q3NKDriverSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cost, math M) **The keys work fits the clock on the regular set.** Route: as
`h2q3nsel_cost`, the records are the routed groups `g` of the explicit owner and
`h2Q3NKCnt (gd s) = keys g` (`H2Q3NRecAt`/the owner's key type); `rows g ≥ 1` (every record is
routed, `∀ s, ∃ z`) and `keys g ≥ 1` (`h2Q3Owner_keys_pos`), so
`Σ_s (KCnt+1)·poly(sites) ≤ 2·(Σ_g rows g·keys g)·poly(sites)` and `h2Q3_rowKeyArea` applies.
**`cols = 0` does not occur on the regular set:** `H2ADictedAt'` gives `H2MDictPack Q.U …` there
(threshold `Q.N`), whose first conjunct `Dm^U/2 ≤ cols` with `0 < Dm^U/2` forces `1 ≤ cols`; so
the hypothesis `0 < D.cols` of `h2Q3_rowKeyArea` holds (take `N ≥ max Q.N M.N`). The `T·(…)` term
is `≤ (n+sites+1)·poly(sites) ≤ C·(h2Env+1)`. -/
def h2q3nkey_cost.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) (_ : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (k : H2Q3NGObj C x hp), k.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NKeyWork k ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (caps, math M) **Every-input caps.** `ng ≤ Σ|rl| ≤ polyBound 64 32 [n]`,
`h2Q3NKCnt ≤ Π_f (1+2^{n_f}) ≤ 2^F·2^{sites}`, `sites = O(log n)` (`h2Q3K_guard`), `F ≤ sites`,
`T·NC ≤ n+sites+1`, `L+1 ≤ |sizes|` (`H2MGeoCap`), `nmax ≤ n+sites`. -/
def h2q3nkey_caps.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NKeyWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NKeyCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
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
# H2 / Q3, b2' `owners` / `keys`: the kit, the stage and the composition

* `H2Q3NKKit.driver_spec`: the linked library meets the driver specification;
* `h2q3nkeyStage`: the stage `H2Q3NGrp → H2Q3NKeys`;
* `frontierH2Q3N_keys_done : type_of% @frontierH2Q3N_keys`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- All keys parts with their constants. -/
structure H2Q3NKKit (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) where
  c3b : ℕ
  c7a : ℕ
  cg : ℕ
  cd : ℕ
  cp : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  X3b : H2Q3NKPart 1 (fun A _ => A.consts) (fun _ _ => True) (fun A P => H2Q3SConstSpec c3b A.toS P)
  X7a : H2Q3NKPart 2 (fun A => ![A.valid, A.ctx]) (fun A P => H2Q3SConstSpec c3b A.toS P)
    (fun A P => H2Q3SClassSpec C c7a A.toS P)
  Xg : H2Q3NKPart 1 (fun A _ => A.oglob) (fun _ _ => True)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P)
  Xc : H2Q3NKPart 1 (fun A _ => A.cdig) (fun _ _ => True) (fun A P => H2Q3NCdigL C cd A.cdig P)
  Xp : H2Q3NKPart 1 (fun A _ => A.prod) (fun _ _ => True) (fun A P => H2Q3NProdL cp A.prod P)
  X1 : H2Q3NKPart 1 (fun A _ => A.kunit) (fun _ _ => True) (H2Q3NKunitSpec c1)
  X2 : H2Q3NKPart 1 (fun A _ => A.krec)
    (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigL C cd A.cdig P ∧
      H2Q3NProdL cp A.prod P ∧ H2Q3NKunitSpec c1 A P)
    (H2Q3NKrecSpec C Q Nb M ε ps c2)
  X3 : H2Q3NKPart 1 (fun A _ => A.driver)
    (fun A P => H2Q3NOglobL C Q Nb M ε ps cg A.oglob P ∧ H2Q3NKrecSpec C Q Nb M ε ps c2 A P)
    (H2Q3NKDriverSpec C Q Nb M ε ps c3)


namespace H2Q3NKKit

variable {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ} {ps : PlanStage}
  (K : H2Q3NKKit C Q Nb M ε ps)

/-- Slot offsets of the eight libraries. -/
def o2 : ℕ := K.X3b.len
def o3 : ℕ := K.o2+K.X7a.len
def o4 : ℕ := K.o3+K.Xg.len
def o5 : ℕ := K.o4+K.Xc.len
def o6 : ℕ := K.o5+K.Xp.len
def o7 : ℕ := K.o6+K.X1.len
def o8 : ℕ := K.o7+K.X2.len

/-- The address record of the library at `base`. -/
def addr (base : ℕ) : H2Q3NKAddr where
  consts := base+K.X3b.ent 0
  valid := base+K.o2+K.X7a.ent 0
  ctx := base+K.o2+K.X7a.ent 1
  oglob := base+K.o3+K.Xg.ent 0
  cdig := base+K.o4+K.Xc.ent 0
  prod := base+K.o5+K.Xp.ent 0
  kunit := base+K.o6+K.X1.ent 0
  krec := base+K.o7+K.X2.ent 0
  driver := base+K.o8+K.X3.ent 0

/-- The linked library at `base`. -/
def lib (base : ℕ) : Program :=
  K.X3b.lib (K.addr base) ++ (K.X7a.lib (K.addr base) ++ (K.Xg.lib (K.addr base) ++
    (K.Xc.lib (K.addr base) ++ (K.Xp.lib (K.addr base) ++ (K.X1.lib (K.addr base) ++
    (K.X2.lib (K.addr base) ++ K.X3.lib (K.addr base)))))))

/-- The linked library meets the driver specification. -/
theorem driver_spec {P : Program} {base : ℕ} (h : Installed P base (K.lib base)) :
    H2Q3NKDriverSpec C Q Nb M ε ps K.c3 (K.addr base) P := by
  set A := K.addr base with hA
  unfold lib at h
  obtain ⟨h3b, h⟩ := h2Q3S_installed_append h
  obtain ⟨h7a, h⟩ := h2Q3S_installed_append h
  obtain ⟨hg, h⟩ := h2Q3S_installed_append h
  obtain ⟨hc, h⟩ := h2Q3S_installed_append h
  obtain ⟨hp, h⟩ := h2Q3S_installed_append h
  obtain ⟨h1, h⟩ := h2Q3S_installed_append h
  obtain ⟨h2, h3⟩ := h2Q3S_installed_append h
  simp only [K.X3b.hlen, K.X7a.hlen, K.Xg.hlen, K.Xc.hlen, K.Xp.hlen, K.X1.hlen, K.X2.hlen]
    at h7a hg hc hp h1 h2 h3
  have g3b : H2Q3SConstSpec K.c3b A.toS P := K.X3b.spec A P base (fun i => by fin_cases i; rfl)
    h3b trivial
  have g7a : H2Q3SClassSpec C K.c7a A.toS P := K.X7a.spec A P (base+K.o2)
    (fun i => by fin_cases i <;> rfl) (h2Q3S_installed_eq (by simp only [o2]) h7a) g3b
  have gg : H2Q3NOglobL C Q Nb M ε ps K.cg A.oglob P := K.Xg.spec A P (base+K.o3)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3]; omega) hg) trivial
  have gc : H2Q3NCdigL C K.cd A.cdig P := K.Xc.spec A P (base+K.o4)
    (fun i => by fin_cases i; rfl) (h2Q3S_installed_eq (by simp only [o2, o3, o4]; omega) hc) trivial
  have gp : H2Q3NProdL K.cp A.prod P := K.Xp.spec A P (base+K.o5)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5]; omega) hp) trivial
  have g1 : H2Q3NKunitSpec K.c1 A P := K.X1.spec A P (base+K.o6)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6]; omega) h1) trivial
  have g2 : H2Q3NKrecSpec C Q Nb M ε ps K.c2 A P := K.X2.spec A P (base+K.o7)
    (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7]; omega) h2) ⟨g7a, gc, gp, g1⟩
  exact K.X3.spec A P (base+K.o8) (fun i => by fin_cases i; rfl)
    (h2Q3S_installed_eq (by simp only [o2, o3, o4, o5, o6, o7, o8]; omega) h3) ⟨gg, g2⟩

end H2Q3NKKit

/-! ## The keys stage -/

set_option maxHeartbeats 4000000 in
def h2q3nkeyStage (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (K : H2Q3NKKit C Q Nb M ε ps) (K₁ N s k : ℕ)
    (hcost : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NKeyWork kk ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1))
    (hcap : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NGObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NKeyWork kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NKeyCells kk ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      (0 < kk.o.T → h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤
        polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (x.n+h2QSites x hp+2)^2 ≤ polyBound s k (foldedScratchOracleTask.pars x)) :
    H2QStage (H2Q3NGrp C Q Nb M ε ps) (H2Q3NKeys C Q Nb M ε ps) where
  lib := K.lib
  entry := K.o8+K.X3.ent 0
  K := K.c3*(K₁+1)
  N := N
  g pars := K.c3*(polyBound s k pars+1)
  need pars := ⟨polyBound (s+7) k pars, polyBound (s+7) k pars, 8⟩
  need_poly := ⟨s+7, k, fun pars => ⟨le_rfl, le_rfl, by
    show 8 ≤ polyBound (s+7) k pars
    have := h2Q3S_polyBound_ge (s+7) k pars
    have h7 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega⟩⟩
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨kk, rfl, rfl, hRec⟩ := h2q3nkey_grp_iff.mp hPre
    obtain ⟨hWk, hCl, hOW, hNS⟩ := hcap lim x hp hn source plan b hb mem live kk hRec
    have hW := hNeed.word
    have hC := hNeed.cells
    have hSp := hNeed.space
    have hD := hNeed.depth
    simp only at hW hC hD
    set pars := foldedScratchOracleTask.pars x with hpars
    have hle := h2Q3S_polyBound_le s k pars
    have h2s := h2Q3S_polyBound_ge (s+7) k pars
    have h27 : 2^7 ≤ 2^(s+7) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hstd : Std lim := ⟨hSp, by
      have : ((100 : ℕ) : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast (by omega)
      push_cast at this
      linarith⟩
    have hwd : ∀ n : ℕ, n ≤ polyBound s k pars → (n : ℤ) ≤ lim.word := by
      intro n hn'
      have : (n : ℤ) ≤ ((polyBound (s+7) k pars : ℕ) : ℤ) := by exact_mod_cast hn'.trans hle
      linarith
    obtain ⟨body,hbody,out,t,live',r',ht,hexec,hret,hfr,hcells,hrec,hlive,hkeep,hVals⟩ :=
      K.driver_spec hInst lim d x hp hn source plan b hb mem live kk hRec hstd (by omega)
        (by have := hCl.trans hle; omega) (fun hT => hwd _ (hOW hT)) (hwd _ hNS)
    have hc2 := hCl.trans hle
    refine ⟨body, ?_, out, t, live', r', r'+6, ?_, hexec, hret, hfr, by omega,
      (show r'+6 ≤ kk.fr₃+polyBound (s+7) k pars by omega), hrec, hlive, hkeep, hVals⟩
    · simpa [H2Q3NKKit.addr, Nat.add_assoc] using hbody
    · unfold h2Clock
      split_ifs with hRg
      · have hWk' : h2Q3NKeyWork kk ≤ K₁*(h2Env pars+1) :=
          hcost lim x hp hn source plan b hb mem live kk hRec hRg
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk' 1)
        rw [Nat.add_zero]
        have h4 : K.c3*(K₁*(h2Env pars+1)+1) ≤ K.c3*(K₁+1)*(h2Env pars+1) := by
          rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left; nlinarith
        omega
      · beta_reduce
        have h2 := Nat.mul_le_mul_left K.c3 (Nat.add_le_add_right hWk 1)
        have h3 := Nat.le_add_left (K.c3*(polyBound s k pars+1)) (K.c3*(K₁+1)*(h2Env pars+1))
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
# Owners keys kit: the key count of a record is the key count of its routed group
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_toKT {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)))
    (hk : ∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) :
    ∃ k' : h2q3nmrKT C o.G o.sel τ c p ω,
      h2q3nmrKW C o.G o.sel τ c p ω k' = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f) := by
  have : ∀ f, ∃ o' : Option {κ : UnitAct.RawKey ((o.G.fam τ).U f) //
      (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ}, o'.map Subtype.val = k f := by
    intro f
    rcases hkf : k f with _ | κ
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨κ, hk f κ hkf⟩, rfl⟩
  choose k' hk' using this
  refine ⟨k', ?_⟩
  unfold h2q3nmrKW
  simp only [hk']

/-- The key words of a fixed routed group, as a set. -/
theorem h2q3nkk_kset_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n) (t : ℕ) :
    h2Q3NKSet o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) =
    Set.range (h2q3nmrKW C o.G o.sel τ c p ω) := by
  ext kw
  constructor
  · rintro ⟨t', τ', c', p', ω', k, ⟨hv', he⟩, hk, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5⟩ := h2q3nmr_desc_inj he
    have hτ : τ = τ' := Fin.ext e2
    subst hτ
    have hcc : c = c' := h2q3nmr_cls_inj _ _ _ e3
    subst hcc
    have hp1 : p = p' := funext fun f => Fin.ext (by simpa using congrFun e4 f)
    have hω1 : ω = ω' := funext fun f => h2q3m5_code_inj (by simpa using congrFun e5 f)
    subst hp1 hω1
    exact h2q3nkk_toKT o τ c p ω k hk
  · rintro ⟨k, rfl⟩
    refine ⟨t, τ, c, p, ω, fun f => (k f).map Subtype.val, ⟨hv, rfl⟩, fun f κ h => ?_, rfl⟩
    rcases hkf : k f with _ | ⟨κ', hκ'⟩
    · simp [hkf] at h
    · simp only [hkf, Option.map_some, Option.some.injEq] at h
      subst h; exact hκ'

/-- The key count of a routed group is the key count of its group of the owner system. -/
theorem h2q3nkk_kcnt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hreq : ∀ z, o.D.request z < o.D.tags) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags) :
    h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) =
    Fintype.card ((ownerSys C o.G o.sel o.smp hreq).K
      (h2q3nmrMk C o.G o.sel o.smp hreq τ c hv (h2q3nmrU C o.G o.sel o.smp τ c p ω hω) t)) := by
  unfold h2Q3NKCnt
  rw [h2q3nkk_kset_eq o τ c hv p ω t.val]
  have hinj := h2q3nmr_KW_inj C o.G o.sel τ c p ω
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  exact (Nat.card_congr (h2q3nmrKE C o.G o.sel o.smp hreq τ c hv p ω hω t).symm).trans
    (Nat.card_eq_fintype_card)

open Classical in
/-- The key count of a routed group is at most the product of the unit option counts. -/
theorem h2q3nkk_kcnt_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (hreq : ∀ z, o.D.request z < o.D.tags) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags) :
    h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) ≤ ∏ f, (2^((o.G.fam τ).U f).n+1) := by
  have hfin : (h2Q3NKSet o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
      (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)))).Finite := by
    rw [h2q3nkk_kset_eq o τ c hv p ω t.val]
    have : Finite (h2q3nmrKT C o.G o.sel τ c p ω) :=
      Finite.of_equiv _ (h2q3nmrKE C o.G o.sel o.smp hreq τ c hv p ω hω t)
    exact Set.finite_range _
  set kl := hfin.toFinset.toList with hkl
  have hnd : kl.Nodup := Finset.nodup_toList _
  have hmem : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)),
      (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f) := by
    intro kw
    rw [hkl, Finset.mem_toList, Set.Finite.mem_toFinset, h2q3nkk_kset_eq o τ c hv p ω t.val]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨fun f => (k f).map Subtype.val, fun f κ h => ?_, rfl⟩
      rcases hkf : k f with _ | ⟨κ', hκ'⟩
      · simp [hkf] at h
      · simp only [hkf, Option.map_some, Option.some.injEq] at h
        subst h; exact hκ'
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨k', hk'⟩ := h2q3nkk_toKT o τ c p ω k hk
      exact ⟨k', hk'⟩
  have h1 := h2q3nsm_keys_le (o.G.fam τ) (fun f => o.act τ c f)
    (fun f => (o.G.fam τ).clsρ c f) p ω kl hnd hmem
  have h2 : kl.length = h2Q3NKCnt o (h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
      (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ))) := by
    unfold h2Q3NKCnt
    rw [Set.ncard_eq_toFinset_card _ hfin, ← List.toFinset_card_of_nodup hnd, hkl,
      Finset.toList_toFinset]
  rw [← h2]; exact h1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit: the records are routed groups; atoms
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

/-- The data of a record of `H2Q3NGObj`: a routed group with its key count. -/
theorem h2q3nkk_sdata {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags, ∀ s : Fin k.ng,
      ∃ (τ : Fin k.o.T) (c : (k.o.G.fam τ).Cls) (hv : (k.o.G.fam τ).ValidCls k.o.D.anchor c)
        (p : ∀ f, (k.o.act τ c f).Pre) (ω : ∀ f, Word ((k.o.G.fam τ).U f).n)
        (hω : ∀ f, ω f ∈ (k.o.smp τ c f (p f)).toFinset) (t : Fin k.o.D.tags),
        k.gd s = h2Q3NDescW k.o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
          (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
        ∀ z, s ∈ k.rl z → k.o.tau z = τ ∧ k.o.D.request z = t.val ∧
          ∀ f, (k.o.act τ c f).prefixIdx (k.o.G.qword τ (k.o.D.query z) f) = some (p f) ∧
            (k.o.act τ c f).RouteOK ((k.o.G.fam τ).clsρ c f) (p f)
              (k.o.G.qword τ (k.o.D.query z) f) (ω f) := by
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt⟩ := hRec
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live k.o ho
  refine ⟨hreq, fun s => ?_⟩
  have hR : ∀ z e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e := fun z e => (hrl z).2.2.2.2 e
  obtain ⟨z0, hz0⟩ := hall s
  obtain ⟨c0, hv0, p0, ω0, he0, hf0⟩ := (hR z0 (k.gd s)).1 ⟨s, hz0, rfl⟩
  have hr0 := (hR z0 _).1 ⟨s, hz0, rfl⟩
  rw [he0] at hr0
  have hgd : k.gd s = h2Q3NDescW k.o.F (k.o.D.request z0) (k.o.tau z0).val
      (h2Q3ClsCode _ c0) (fun f => ((p0 f).val : ℤ)) (fun f => (h2Q3WordCode (ω0 f) : ℤ)) := he0
  have htt : k.o.D.request z0 < k.o.D.tags := hreq z0
  refine ⟨k.o.tau z0, c0, hv0, p0, ω0, fun f => List.mem_toFinset.2 (hf0 f).2.1,
    ⟨k.o.D.request z0, htt⟩, hgd, fun z hz => ?_⟩
  have hr : h2Q3NRte k.o z _ := (hR z _).1 ⟨s, hz, hgd⟩
  obtain ⟨h1, h2, -, hc⟩ := h2q3nmr_rte_inv k.o z (k.o.tau z0) c0 p0 ω0 (k.o.D.request z0) hr
  exact ⟨h1, h2, fun f => ⟨(hc f).1, (hc f).2.2⟩⟩

/-- The records are routed groups of the explicit owner, with the same key counts. -/
theorem h2q3nkk_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      ∃ gs : Fin k.ng → Fin (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).groups,
        Function.Injective gs ∧
        (∀ s, h2Q3NKCnt k.o (k.gd s) =
          (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys (gs s)) ∧
        (∀ s, 1 ≤ (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows (gs s)) := by
  classical
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨-, -, -, -, -, -, -, -, hmono, -, -, hall, -⟩ := hRec
  refine ⟨hreq, ?_⟩
  choose τs cs hvs ps' ωs hωs ts hgd hrt using hd
  set S := ownerSys C k.o.G k.o.sel k.o.smp hreq with hS
  let m : Fin k.ng → S.G := fun s => h2q3nmrMk C k.o.G k.o.sel k.o.smp hreq (τs s) (cs s) (hvs s)
    (h2q3nmrU C k.o.G k.o.sel k.o.smp (τs s) (cs s) (ps' s) (ωs s) (hωs s)) (ts s)
  have hmd : ∀ s, h2q3nmrDesc C k.o.G k.o.sel k.o.smp hreq (m s) = k.gd s := by
    intro s
    rw [hgd s]
    exact h2q3nmr_desc_mk C k.o.G k.o.sel k.o.smp hreq _ _ _ _ _
  have hminj : Function.Injective m := fun s s' h => by
    have : k.gd s = k.gd s' := by rw [← hmd s, ← hmd s', h]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact absurd this (ne_of_lt (hmono s s' hl))
    · exact absurd this.symm (ne_of_lt (hmono s' s hl))
  have hfwd : ∀ z s, s ∈ k.rl z → m s ∈ S.route z := by
    intro z s hz
    obtain ⟨h1, h2, h3⟩ := hrt s z hz
    refine (h2q3nmr_route_mk C k.o.G k.o.sel k.o.smp hreq z _ _ _ _ _).2 ⟨h1, h2.symm, fun f => ?_⟩
    exact ⟨ps' s f, ωs s f, hωs s f, rfl, (h3 f).1, (h3 f).2⟩
  set O := h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC with hO
  refine ⟨fun s => Fintype.equivFin S.G (m s), fun s s' h =>
    hminj ((Fintype.equivFin S.G).injective h), fun s => ?_, fun s => ?_⟩
  · have hk : O.keys (Fintype.equivFin S.G (m s)) = Fintype.card (S.K (m s)) :=
      h2q3nmr_to_keys S (h2Q3EntryFn C k.o.G k.o.sel k.o.smp hreq k.o.entC) (fun g => g.2.val) (m s)
    rw [hk, hgd s]
    exact h2q3nkk_kcnt k.o hreq (τs s) (cs s) (hvs s) (ps' s) (ωs s) (hωs s) (ts s)
  · obtain ⟨z, hz⟩ := hall s
    unfold H2MOwner.rows
    refine Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (a := z) ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (h2q3nmr_to_route S (h2Q3EntryFn C k.o.G k.o.sel k.o.smp hreq k.o.entC)
      (fun g => g.2.val) z _).2 ⟨m s, hfwd z s hz, rfl⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Owners keys kit: the atomic bounds of a record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkk_kcnt_le2 {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*h2QSites x hp) := by
  obtain ⟨hreq, hd⟩ := h2q3nkk_sdata k hRec
  obtain ⟨τ, c, hv, p, ω, hω, t, hgd, -⟩ := hd s
  obtain ⟨hF, hcap, -, hsum, -⟩ := h2q3nsm_base_facts k.o hRec.1
  rw [hgd]
  refine (h2q3nkk_kcnt_le k.o hreq τ c hv p ω hω t).trans ?_
  have h2 : ∏ f : Fin k.o.F, (2^((k.o.G.fam τ).U f).n+1) ≤
      ∏ f : Fin k.o.F, 2^(((k.o.G.fam τ).U f).n+1) :=
    Finset.prod_le_prod' fun f _ => by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := ((k.o.G.fam τ).U f).n); omega
  refine h2.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Finset.sum_add_distrib, hsum τ]
  simp
  have := hcap.1
  omega

theorem h2q3nkk_atoms {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NGObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    let S := h2QSites x hp
    let ℓ := C.g.sizes.length
    let W := h2Q3SW ℓ S
    0 < k.o.F ∧ k.o.F ≤ S ∧ 0 < k.o.T ∧ k.o.L+1 ≤ ℓ ∧ k.o.T ≤ x.n+S+1 ∧
    k.o.nmax+2 ≤ (x.n+2)*W ∧ (∀ τ f, ((k.o.G.fam τ).U f).n ≤ S) ∧
    k.ng ≤ ∑ z, (k.rl z).length ∧ (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∀ s, h2Q3NKCnt k.o (k.gd s) ≤ 2^(2*S)) := by
  intro S ℓ W
  have hh := h
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, hsurj, hP⟩ := h
  obtain ⟨hF, hcap, hT, hsum, hLn⟩ := h2q3nsm_base_facts k.o ho
  have hτ0 : Fin k.o.T := ⟨0, hT⟩
  have hLℓ : k.o.L+1 ≤ ℓ := by
    have := (hcap.2 hτ0).1
    rwa [(hLn hτ0).1] at this
  have hcap2 := (hcap.2 hτ0).2
  rw [(hLn hτ0).2, (hLn hτ0).1] at hcap2
  have hexp : 1 ≤ k.o.F*(k.o.L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hpow : k.o.nmax+1 ≤ (k.o.nmax+1)^(k.o.F*(k.o.L+1)) := by
    calc k.o.nmax+1 = (k.o.nmax+1)^1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hexp
  have hT1 : k.o.T ≤ x.n+S+1 := by
    calc k.o.T = k.o.T*1 := (mul_one _).symm
      _ ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) := Nat.mul_le_mul_left _
          (Nat.one_le_pow _ _ (by omega))
      _ ≤ _ := hcap2
  have hnm : k.o.nmax+1 ≤ x.n+S+1 := by
    calc k.o.nmax+1 ≤ (k.o.nmax+1)^(k.o.F*(k.o.L+1)) := hpow
      _ ≤ k.o.T*(k.o.nmax+1)^(k.o.F*(k.o.L+1)) := Nat.le_mul_of_pos_left _ hT
      _ ≤ _ := hcap2
  have hW1 : S+1 ≤ W := by
    have h1 : S < 2^S := Nat.lt_two_pow_self
    have h2 : 2^S ≤ 128*(ℓ+2)*2^S := Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    show S+1 ≤ 128*(ℓ+2)*2^S
    omega
  refine ⟨hF, hcap.1, hT, hLℓ, hT1, ?_, ?_, h2q3nsm_ng_le k.rl hsurj, hP, ?_⟩
  · calc k.o.nmax+2 ≤ x.n+S+2 := by omega
      _ ≤ (x.n+2)*(S+1) := by nlinarith
      _ ≤ (x.n+2)*W := Nat.mul_le_mul_left _ hW1
  · intro τ f
    have hs := hsum τ
    show _ ≤ h2QSites x hp
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((k.o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  · exact fun s => h2q3nkk_kcnt_le2 k hh s

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the pure model

The option list of one unit: `[-1,0]`, then for every mask `M < 2^n` with the bits of `M` on
resolved sites of `ω` only and `Σ bits = Σ w`, `[kept, E]` where `kept` is the code of `ω` with
the sites of `M` erased and `E = Σ_{d<j} ρ_d (n+1)^d`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3nkuBit (M i : ℕ) : ℕ := M / 2^i % 2
def h2q3nkuDig (c i : ℕ) : ℕ := c / 5^i % 5

def h2q3nkuKept (n c M : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (if h2q3nkuBit M i = 1 then 0 else h2q3nkuDig c i) * 5^i

def h2q3nkuValid (n c m M : ℕ) : Prop :=
  (∀ i < n, h2q3nkuBit M i = 1 → h2q3nkuDig c i ≠ 0) ∧
    ∑ i ∈ Finset.range n, h2q3nkuBit M i = m

instance (n c m M : ℕ) : Decidable (h2q3nkuValid n c m M) := by
  unfold h2q3nkuValid; infer_instance

/-- The option list. -/
def h2q3nkuList (n c m E : ℕ) : List (List ℤ) :=
  [-1,0] :: ((List.range (2^n)).filter (fun M => decide (h2q3nkuValid n c m M))).map
    fun M => [(h2q3nkuKept n c M : ℤ), (E : ℤ)]

/-- The word `ω` with the sites of `M` erased. -/
def h2q3nkuWord {n : ℕ} (ω : Word n) (M : ℕ) : Word n :=
  fun i => if h2q3nkuBit M i.val = 1 then none else ω i

theorem h2q3nku_dig {n : ℕ} (ω : Word n) (i : ℕ) (hi : i < n) :
    h2q3nkuDig (h2Q3WordCode ω) i = h2q3m5Ltr ω i := h2q3m5_code_digit ω i hi

theorem h2q3nku_kept {n : ℕ} (ω : Word n) (M : ℕ) :
    h2q3nkuKept n (h2Q3WordCode ω) M = h2Q3WordCode (h2q3nkuWord ω M) := by
  rw [h2q3m5_code_eq (h2q3nkuWord ω M), h2q3nkuKept]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [h2q3nku_dig ω i hi']
  congr 1
  simp only [h2q3m5Ltr, hi', dif_pos, h2q3nkuWord]
  split_ifs <;> simp [h2QLetter]

theorem h2q3nku_bit_lt (M i : ℕ) : h2q3nkuBit M i < 2 := Nat.mod_lt _ (by norm_num)

/-- masks are determined by their bits below `n`. -/
theorem h2q3nku_mask_ext {n M M' : ℕ} (h : M < 2^n) (h' : M' < 2^n)
    (e : ∀ i < n, h2q3nkuBit M i = h2q3nkuBit M' i) : M = M' := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have := e i hi
    unfold h2q3nkuBit at this
    rw [this]
  · have h1 : M < 2^i := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : M' < 2^i := lt_of_lt_of_le h' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- every set of sites is the bit set of a mask. -/
theorem h2q3nku_mask_of (n : ℕ) (T : Finset ℕ) (hT : ∀ i ∈ T, i < n) :
    ∃ M < 2^n, ∀ i < n, h2q3nkuBit M i = if i ∈ T then 1 else 0 := by
  refine ⟨∑ k ∈ Finset.range n, (if k ∈ T then 1 else 0) * 2^k,
    h2q3m5_sum_lt 2 n (by norm_num) _ (fun k _ => by split_ifs <;> norm_num), fun i hi => ?_⟩
  exact h2q3m5_sum_digit 2 n (by norm_num) (fun k => if k ∈ T then 1 else 0)
    (fun k _ => by split_ifs <;> norm_num) i hi

theorem h2q3nku_dig_lt (c i : ℕ) : h2q3nkuDig c i < 5 := Nat.mod_lt _ (by norm_num)

theorem h2q3nku_kept_dig (n c M i : ℕ) (hi : i < n) :
    h2q3nkuKept n c M / 5^i % 5 = if h2q3nkuBit M i = 1 then 0 else h2q3nkuDig c i :=
  h2q3m5_sum_digit 5 n (by norm_num) (fun k => if h2q3nkuBit M k = 1 then 0 else h2q3nkuDig c k)
    (fun k _ => by split_ifs <;> first | omega | exact h2q3nku_dig_lt _ _) i hi

theorem h2q3nku_kept_inj (n c m M M' : ℕ) (hM : M < 2^n) (hM' : M' < 2^n)
    (h : h2q3nkuValid n c m M) (h' : h2q3nkuValid n c m M')
    (e : h2q3nkuKept n c M = h2q3nkuKept n c M') : M = M' := by
  refine h2q3nku_mask_ext hM hM' fun i hi => ?_
  have d1 := h2q3nku_kept_dig n c M i hi
  have d2 := h2q3nku_kept_dig n c M' i hi
  rw [e] at d1
  have b1 := h2q3nku_bit_lt M i
  have b2 := h2q3nku_bit_lt M' i
  have n1 := h.1 i hi
  have n2 := h'.1 i hi
  split_ifs at d1 d2 with c1 c2 c2 <;> first | omega | (exfalso; exact absurd (by omega) (by tauto))

theorem h2q3nku_nodup (n c m E : ℕ) : (h2q3nkuList n c m E).Nodup := by
  unfold h2q3nkuList
  refine List.nodup_cons.2 ⟨?_, ?_⟩
  · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, not_exists, not_and]
    intro M _ h
    simp only [List.cons.injEq] at h
    omega
  · refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
    intro M hM M' hM' e
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hM hM'
    simp only [List.cons.injEq, and_true] at e
    exact h2q3nku_kept_inj n c m M M' hM.1 hM'.1 hM.2 hM'.2 (by exact_mod_cast e)

theorem h2q3nku_length (n c m E : ℕ) : (h2q3nkuList n c m E).length ≤ 1+2^n := by
  unfold h2q3nkuList
  simp only [List.length_cons, List.length_map]
  have := List.length_filter_le (fun M => decide (h2q3nkuValid n c m M)) (List.range (2^n))
  simp at this ⊢; omega

theorem h2q3nku_card_bits (n M : ℕ) (S : Finset (Fin n))
    (hS : ∀ i : Fin n, i ∈ S ↔ h2q3nkuBit M i.val = 1) :
    S.card = ∑ i ∈ Finset.range n, h2q3nkuBit M i := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => h2q3nkuBit M i) n]
  have : S = Finset.univ.filter fun i : Fin n => h2q3nkuBit M i.val = 1 := by
    ext i; simp [hS]
  rw [this, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h2q3nku_bit_lt M i.val
  split_ifs <;> omega

theorem h2q3nku_mem {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (p : A.Pre)
    (ω : Word U.n) (hω : ∀ i ∈ A.erased p, ω i = none) (hb : H2Q3SBnd U A ρ) (m E : ℕ)
    (hm : m = ∑ d, A.w d)
    (hE : E = ∑ d : Fin (U.L+1), (if d.val < A.j then ρ d else 0)*(U.n+1)^d.val) (kw : List ℤ) :
    kw ∈ h2q3nkuList U.n (h2Q3WordCode ω) m E ↔ H2Q3NOptW A ρ p ω kw := by
  unfold h2q3nkuList H2Q3NOptW
  rw [List.mem_cons]
  constructor
  · rintro (rfl | h)
    · exact ⟨none, by simp, rfl⟩
    · simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
      obtain ⟨M, ⟨hM, hv1, hv2⟩, rfl⟩ := h
      have hρ : ∀ d : Fin (U.L+1), (if d.val < A.j then ρ d else 0) < U.n+1 := fun d => by
        have := (hb d).1; split_ifs <;> omega
      refine ⟨some (h2q3nkuWord ω M, fun d => ⟨if d.val < A.j then ρ d else 0, hρ d⟩),
        fun κ hκ => ?_, ?_⟩
      · obtain rfl := Option.some.inj hκ
        refine ⟨fun i hi => ⟨?_, hω i hi⟩, fun i l hl => ?_, ?_, fun d hd => ?_, fun d hd => ?_⟩
        · simp [h2q3nkuWord, hω i hi]
        · simp only [h2q3nkuWord] at hl
          split_ifs at hl; exact hl
        · rw [← hm, ← hv2]
          refine h2q3nku_card_bits U.n M _ fun i => ?_
          rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, h2q3nkuWord]
          constructor
          · rintro ⟨h1, h2⟩
            by_contra hne
            rw [if_neg hne] at h1
            exact h2 h1
          · intro h1
            refine ⟨by simp [h1], ?_⟩
            have := hv1 i.val i.2 h1
            rw [h2q3nku_dig ω i.val i.2] at this
            intro h0
            exact this (by simp [h2q3m5Ltr, i.2, h0, h2QLetter])
        · simp [hd]
        · simp [Nat.not_lt.2 hd]
      · simp only [h2Q3NKeyW, h2Q3RawKeyWords, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · rw [← h2q3nku_kept]
        · rw [hE]
  · rintro ⟨ko, hko, rfl⟩
    rcases ko with _ | κ
    · simp [h2Q3NKeyW]
    · have hk := hko κ rfl
      obtain ⟨k1, k2, k3, k4, k5⟩ := hk
      obtain ⟨M, hM, hbit⟩ := h2q3nku_mask_of U.n
        ((Finset.univ.filter fun i : Fin U.n => κ.1 i = none ∧ ω i ≠ none).image Fin.val)
        (fun i hi => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hi; exact j.2)
      have hbit' : ∀ i : Fin U.n, h2q3nkuBit M i.val = 1 ↔ (κ.1 i = none ∧ ω i ≠ none) := by
        intro i
        rw [hbit i.val i.2]
        constructor
        · intro h; split_ifs at h with hh
          · obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 hh
            rw [Finset.mem_filter] at hj
            have := Fin.ext hji
            subst this; exact hj.2
        · intro h; rw [if_pos (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)]
      have hw : κ.1 = h2q3nkuWord ω M := by
        funext i
        simp only [h2q3nkuWord]
        by_cases h1 : h2q3nkuBit M i.val = 1
        · rw [if_pos h1]; exact ((hbit' i).1 h1).1
        · rw [if_neg h1]
          have : ¬ (κ.1 i = none ∧ ω i ≠ none) := fun h => h1 ((hbit' i).2 h)
          rcases hc : κ.1 i with _ | l
          · by_contra hne; exact this ⟨hc, fun h => hne h.symm⟩
          · exact (k2 i l hc).symm
      refine Or.inr (List.mem_map.2 ⟨M, List.mem_filter.2 ⟨List.mem_range.2 hM,
        decide_eq_true ⟨fun i hi h1 => ?_, ?_⟩⟩, ?_⟩)
      · have := ((hbit' ⟨i, hi⟩).1 h1).2
        rw [h2q3nku_dig ω i hi]
        intro h0
        apply this
        have := (h2q3m5_letter_zero (ω ⟨i, hi⟩)).1 (by simpa [h2q3m5Ltr, hi] using h0)
        exact this
      · rw [hm, ← k3]
        exact (h2q3nku_card_bits U.n M
          (Finset.univ.filter fun i : Fin U.n => κ.1 i = none ∧ ω i ≠ none) (fun i => by
            rw [Finset.mem_filter]; simpa using (hbit' i).symm)).symm
      · simp only [h2Q3NKeyW, h2Q3RawKeyWords, List.cons.injEq, and_true]
        refine ⟨?_, ?_⟩
        · rw [h2q3nku_kept, hw]
        · rw [hE]
          congr 1
          refine Finset.sum_congr rfl fun d _ => ?_
          by_cases hd : d.val < A.j
          · rw [if_pos hd, k4 d hd]
          · rw [if_neg hd, k5 d (by omega)]; simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the flat option list and its memory image
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The flat words of the first `j` masks. -/
def h2q3nkuFl (n c m E j : ℕ) : List ℤ :=
  [-1, 0] ++ ((List.range j).filter (fun M => decide (h2q3nkuValid n c m M))).flatMap
    (fun M => [(h2q3nkuKept n c M : ℤ), (E : ℤ)])

theorem h2q3nkuFl_succ (n c m E j : ℕ) :
    h2q3nkuFl n c m E (j+1) = h2q3nkuFl n c m E j ++
      (if h2q3nkuValid n c m j then [(h2q3nkuKept n c j : ℤ), (E : ℤ)] else []) := by
  unfold h2q3nkuFl
  rw [List.range_succ, List.filter_append, List.flatMap_append, List.append_assoc]
  by_cases h : h2q3nkuValid n c m j <;> simp [h]

theorem h2q3nkuFl_flatten (n c m E : ℕ) :
    (h2q3nkuList n c m E).flatten = h2q3nkuFl n c m E (2^n) := by
  simp [h2q3nkuList, h2q3nkuFl, List.flatMap]

theorem h2q3nkuFl_zero (n c m E : ℕ) : h2q3nkuFl n c m E 0 = [-1, 0] := by simp [h2q3nkuFl]

theorem h2q3nkuFl_len (n c m E j : ℕ) : (h2q3nkuFl n c m E j).length ≤ 2 + 2*j := by
  induction j with
  | zero => simp [h2q3nkuFl_zero]
  | succ j ih =>
    rw [h2q3nkuFl_succ]
    split_ifs <;> simp <;> omega


/-- The memory with the words `l` written at `out`. -/
def h2q3nkuMem (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) (z : ℕ) : ℤ :=
  if out ≤ z ∧ z < out + l.length then l.getD (z-out) 0 else μ0 z

theorem h2q3nkuMem_snoc (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) (a b : ℤ) :
    h2q3nkuMem μ0 out (l ++ [a, b]) =
      Function.update (Function.update (h2q3nkuMem μ0 out l) (out+l.length) a) (out+l.length+1) b := by
  funext z
  simp only [h2q3nkuMem, Function.update_apply, List.length_append, List.length_cons,
    List.length_nil]
  by_cases h1 : z = out+l.length+1
  · subst h1; simp
    rw [List.getElem?_append_right (by omega)]
    rw [if_pos ⟨by omega, by omega⟩]
    have : out + l.length + 1 - out - l.length = 1 := by omega
    rw [this]; rfl
  · by_cases h2 : z = out+l.length
    · subst h2; simp
    · simp only [h1, h2, if_false]
      by_cases h3 : out ≤ z ∧ z < out + l.length
      · rw [if_pos h3, if_pos ⟨h3.1, by omega⟩, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega)]
      · rw [if_neg h3, if_neg (by omega)]

theorem h2q3nkuMem_seg (μ0 : ℕ → ℤ) (out : ℕ) (l : List ℤ) : Seg (h2q3nkuMem μ0 out l) out l := by
  intro i hi
  simp [h2q3nkuMem, hi, List.getD_eq_getElem?_getD]

def h2q3nkuScanVal (n c m M : ℕ) : ℕ := if h2q3nkuValid n c m M then h2q3nkuKept n c M else 5^n

theorem h2q3nku_kept_lt (n c M : ℕ) : h2q3nkuKept n c M < 5^n :=
  h2q3m5_sum_lt 5 n (by norm_num) _ (fun k _ => by
    split_ifs
    · norm_num
    · exact h2q3nku_dig_lt _ _)

theorem h2q3nku_scanVal_lt (n c m M : ℕ) :
    h2q3nkuScanVal n c m M < 5^n ↔ h2q3nkuValid n c m M := by
  unfold h2q3nkuScanVal
  split_ifs with h
  · simp [h, h2q3nku_kept_lt]
  · simp [h]

theorem h2q3nku_flatten_len2 (l : List (List ℤ)) (h : ∀ x ∈ l, x.length = 2) :
    l.flatten.length = 2*l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]; ring

theorem h2q3nku_list_len2 (n c m E : ℕ) : ∀ x ∈ h2q3nkuList n c m E, x.length = 2 := by
  intro x hx
  unfold h2q3nkuList at hx
  simp only [List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨M, -, rfl⟩ <;> simp

theorem h2q3nkuFl_len2 (n c m E : ℕ) :
    (h2q3nkuFl n c m E (2^n)).length = 2*(h2q3nkuList n c m E).length := by
  rw [← h2q3nkuFl_flatten]; exact h2q3nku_flatten_len2 _ (h2q3nku_list_len2 n c m E)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): a counting loop over an arbitrary `Stmt` body

`smFor_iends` with the body a `Stmt` (not an `Sm` list): the body is given by its one-round state
function `bst`, which must keep the counter register.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem Sm.step_st_nku (E : SmEnv) (a e : Expr) (s : SlSt) :
    (Sm.st a e).step E s = ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩ := rfl
theorem Sm.step_call_nku (E : SmEnv) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt) :
    (Sm.call p args x).step E s = ⟨Function.update s.ρ x (E.O p (args.map (slEv s.ρ)) s.μ),
      E.Mf p (args.map (slEv s.ρ)) s.μ, E.Rf p (args.map (slEv s.ρ)) s.r⟩ := rfl

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- Iterates of a general round function. -/
def h2q3nkuIter (bst : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 =>
    let s1 := bst (h2q3nkuIter bst i s0 j)
    { s1 with ρ := Function.update s1.ρ i (j+1) }

theorem h2q3nkuIter_counter (bst : SlSt → SlSt) (i : ℕ) (s0 : SlSt) (hb : ∀ s, (bst s).ρ i = s.ρ i) :
    ∀ j, (h2q3nkuIter bst i s0 j).ρ i = j
  | 0 => by simp [h2q3nkuIter]
  | j+1 => by simp [h2q3nkuIter]

theorem h2q3nkuFor_iends (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (bst : SlSt → SlSt) (bc : SlSt → ℕ) (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0)
    (hbi : ∀ s, (bst s).ρ i = s.ρ i)
    (hhi : ∀ j ≤ n, slRok (h2q3nkuIter bst i s0 j).ρ B hi ∧ slEv (h2q3nkuIter bst i s0 j).ρ hi = n)
    (hok : ∀ j < n, ∀ r1, (h2q3nkuIter bst i s0 j).r ⊆ r1 →
      IEnds lim P d body (h2q3nkuIter bst i s0 j).σ r1 (bc (h2q3nkuIter bst i s0 j))
        fun σ' r' => σ' = (bst (h2q3nkuIter bst i s0 j)).σ ∧ (bst (h2q3nkuIter bst i s0 j)).r ⊆ r')
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi body) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+bc (h2q3nkuIter bst i s0 j)+7))+hi.cost+5)
      fun σ' r' => σ' = (h2q3nkuIter bst i s0 n).σ ∧ (h2q3nkuIter bst i s0 n).r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => σ = (h2q3nkuIter bst i s0 j).σ ∧ (h2q3nkuIter bst i s0 j).r ⊆ r) n
    (fun j => bc (h2q3nkuIter bst i s0 j)) ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨?_, hr0⟩
    simp only [h2q3nkuIter, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hok j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' : (bst (h2q3nkuIter bst i s0 j)).ρ i = j := by
      rw [hbi]; exact h2q3nkuIter_counter bst i s0 hbi j
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [h2q3nkuIter, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (bst (h2q3nkuIter bst i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (h2q3nkuIter bst i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer mask loop, one round

Registers: `1 c`, `2 out`, `3 n`, `6 W5`, `7 W2`, `8 m`, `9 E`, `11 cnt` (`= |Fl|/2`), `12 M` (loop
variable), `13 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuEnv (ps : ℕ) : SmEnv where
  O := fun p args _ => if p = ps then
    h2q3nkuScanVal (args.getD 4 0) (args.getD 0 0) (args.getD 5 0) (args.getD 1 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => 320*(args.getD 4 0)+100

def h2q3nkuCallA (ps : ℕ) : List Sm := [.call ps [v 1, v 12, v 6, v 7, v 3, v 8] 13]

def h2q3nkuStores : List Sm :=
  [.st (v 2 +' (v 11 *' k 2)) (v 13), .st ((v 2 +' (v 11 *' k 2)) +' k 1) (v 9),
    .set 11 (v 11 +' k 1)]

def h2q3nkuCn : Cn := .lt (v 13) (v 6)

def h2q3nkuOutBody (ps : ℕ) : Stmt :=
  smStmt (h2q3nkuCallA ps) ;; Stmt.ite h2q3nkuCn.cond (smStmt h2q3nkuStores) Stmt.skip

def h2q3nkuBst (ps : ℕ) (s : SlSt) : SlSt :=
  if h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ then
    smRun (h2q3nkuEnv ps) h2q3nkuStores (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s)
  else smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s

def h2q3nkuOutInv (n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 1 = c ∧ s.ρ 2 = out ∧ s.ρ 3 = n ∧ s.ρ 6 = 5^n ∧ s.ρ 7 = 2^n ∧ s.ρ 8 = m ∧ s.ρ 9 = E ∧
  s.ρ 11 * 2 = (h2q3nkuFl n c m E j).length ∧ s.ρ 12 = j ∧
  s.μ = h2q3nkuMem μ0 out (h2q3nkuFl n c m E j) ∧ r0 ⊆ s.r ∧
  ∀ z < (h2q3nkuFl n c m E j).length, ((out+z : ℕ) : ℤ) ∈ s.r

theorem h2q3nku_call_run (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) :
    (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ =
        Function.update s.ρ 13 (h2q3nkuScanVal n c m j) ∧
      (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).μ = s.μ ∧
      (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).r = s.r := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  simp [h2q3nkuCallA, smRun, Sm.step_call_nku, h2q3nkuEnv, slEv, h1, h3, h6, h7, h8, h12]

theorem h2q3nku_out_step (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) :
    h2q3nkuOutInv n c m E out μ0 r0 (j+1)
      { h2q3nkuBst ps s with ρ := Function.update (h2q3nkuBst ps s).ρ 12 (j+1) } := by
  obtain ⟨ρ13, hμ1, hr1⟩ := h2q3nku_call_run ps n c m E out μ0 r0 j s hs
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have hlt := h2q3nku_scanVal_lt n c m j
  unfold h2q3nkuBst
  by_cases hv : h2q3nkuValid n c m j
  · have hb : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = true := by
      simp [h2q3nkuCn, Cn.b, slEv, ρ13, h6, hlt.2 hv]
    rw [if_pos hb]
    have hk : h2q3nkuScanVal n c m j = h2q3nkuKept n c j := by simp [h2q3nkuScanVal, hv]
    simp only [h2q3nkuStores, smRun, Sm.step_st_nku, Sm.step_set', slEv, ρ13, hμ1, hr1,
      Function.update_apply, h2, h9, h11, hk, Nat.reduceEqDiff, reduceIte, ite_true]
    unfold h2q3nkuOutInv
    rw [h2q3nkuFl_succ, if_pos hv]
    have hl : (h2q3nkuFl n c m E j ++ [(h2q3nkuKept n c j : ℤ), (E : ℤ)]).length =
        (h2q3nkuFl n c m E j).length + 2 := by simp
    refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h6,
      by simpa using h7, by simpa using h8, by simpa using h9, ?_, by simp, ?_, ?_, ?_⟩
    · rw [hl]; simp [Function.update_apply]; omega
    · simp only [hm, h2q3nkuMem_snoc]
    · intro z hz; simp only [Set.mem_insert_iff]; exact Or.inr (Or.inr (hr hz))
    · intro z hz
      rw [hl] at hz
      simp only [Set.mem_insert_iff]
      by_cases hz1 : z < (h2q3nkuFl n c m E j).length
      · exact Or.inr (Or.inr (hc z hz1))
      · have : z = (h2q3nkuFl n c m E j).length ∨ z = (h2q3nkuFl n c m E j).length + 1 := by omega
        rcases this with rfl | rfl
        · right; left; rfl
        · left; rfl
  · have hb : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = false := by
      simp [h2q3nkuCn, Cn.b, slEv, ρ13, h6]
      by_contra hh
      exact hv (hlt.1 (by omega))
    rw [if_neg (by simp [hb])]
    unfold h2q3nkuOutInv
    rw [h2q3nkuFl_succ, if_neg hv, List.append_nil]
    simp only [ρ13, hμ1, hr1, Function.update_apply, Nat.reduceEqDiff, reduceIte]
    exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h6,
      by simpa using h7, by simpa using h8, by simpa using h9, by simpa using h11, by simp, hm, hr, hc⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the per-mask scan body (top digit first, no division)

Registers: `0 Z`, `1 M`, `2 W5=5^n`, `3 W2=2^n`, `4 n`, `5 m`, `6 Y`, `7 a`, `8 b`, `9 bad`, `10 cnt`,
`11 C`, `12 j`. Invariant at round `j`: `Z = 5^{j+1}·(c % 5^{n-j})`, `Y = 2^{j+1}(M % 2^{n-j})`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuC5 : List Sm :=
  [.cset (.lt (v 2) (v 0 +' k 1)) 7 (v 7 +' k 1), .cset (.lt (v 2) (v 0 +' k 1)) 0 (v 0 -' v 2)]

def h2q3nkuScanBody : List Sm :=
  [.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++
  [.set 0 (v 0 *' k 5), .set 8 (k 0),
    .cset (.lt (v 3) (v 6 +' k 1)) 8 (v 8 +' k 1), .cset (.lt (v 3) (v 6 +' k 1)) 6 (v 6 -' v 3),
    .set 6 (v 6 *' k 2), .cset (.lt (v 7) (k 1)) 9 (v 9 +' v 8), .set 10 (v 10 +' v 8),
    .set 11 ((v 11 *' k 5) +' (v 7 *' (k 1 -' v 8)))]

def h2q3nkuScanPre : List Sm :=
  [.set 6 (v 1 *' k 2), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0)]

def h2q3nkuScanPost : List Sm :=
  [.set 0 (v 11), .cset (.lt (k 0) (v 9)) 0 (v 2), .cset (.lt (v 10) (v 5)) 0 (v 2),
    .cset (.lt (v 5) (v 10)) 0 (v 2)]

section

variable (E : SmEnv) (μ : ℕ → ℤ) (r : Set ℤ)

/-- One digit round of base `b`: pure model. -/
theorem h2q3nku_digs (Z W : ℕ) (hW : 0 < W) (hZ : Z < 5*W) :
    ∃ q, q = Z / W ∧ q < 5 ∧ Z = W*q + Z % W := by
  refine ⟨Z / W, rfl, ?_, (Nat.div_add_mod Z W).symm⟩
  rw [Nat.div_lt_iff_lt_mul hW]; linarith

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan round, first half (the digit of `Z`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- One subtraction round. -/
def h2q3nkuF (W : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := if W ≤ p.1 then (p.1 - W, p.2+1) else p

theorem h2q3nku_four (W Z : ℕ) (hW : 0 < W) (hZ : Z < 5*W) :
    h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0)))) = (Z % W, Z / W) := by
  obtain ⟨q, hq, hq5, hZe⟩ := h2q3nku_digs Z W hW hZ
  rw [← hq]
  have hr := Nat.mod_lt Z hW
  generalize Z % W = r at *
  subst hZe
  interval_cases q <;> simp only [h2q3nkuF] <;> split_ifs <;> simp <;> omega

section

variable (E : SmEnv)

theorem h2q3nku_c5_step (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 0 = (h2q3nkuF (s.ρ 2) (s.ρ 0, s.ρ 7)).1 ∧
    (smRun E h2q3nkuC5 s).ρ 7 = (h2q3nkuF (s.ρ 2) (s.ρ 0, s.ρ 7)).2 ∧
    (∀ x, x ≠ 0 → x ≠ 7 → (smRun E h2q3nkuC5 s).ρ x = s.ρ x) ∧
    (smRun E h2q3nkuC5 s).μ = s.μ ∧ (smRun E h2q3nkuC5 s).r = s.r := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only [h2q3nkuC5, smRun, Sm.step_cset', Cn.b, slEv, h2q3nkuF]
  by_cases h : ρ 2 < ρ 0 + 1
  · have h' : ρ 2 ≤ ρ 0 := by omega
    simp [h, h', Function.update_apply]
    intro x hx0 hx7; simp [hx0, hx7]
  · have h' : ¬ ρ 2 ≤ ρ 0 := by omega
    simp [h, h']

theorem h2q3nku_c5_two (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 2 = s.ρ 2 := by
  have := (h2q3nku_c5_step E s).2.2.1 2 (by omega) (by omega); exact this

/-- The four rounds. -/
theorem h2q3nku_blockA (s : SlSt) (W Z : ℕ) (h0 : s.ρ 0 = Z) (h2 : s.ρ 2 = W) (hW : 0 < W)
    (hZ : Z < 5*W) :
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).ρ 0 = Z % W ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).ρ 7 = Z / W ∧
    (∀ x, x ≠ 0 → x ≠ 7 → (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++
      h2q3nkuC5) s).ρ x = s.ρ x) ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).μ = s.μ ∧
    (smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s).r = s.r := by
  simp only [smRun_append]
  set s0 := smRun E [.set 7 (k 0)] s with hs0
  have e0 : s0.ρ 0 = Z := by simp [hs0, smRun, Sm.step_set', Function.update_apply, h0]
  have e7 : s0.ρ 7 = 0 := by simp [hs0, smRun, Sm.step_set', slEv]
  have e2 : s0.ρ 2 = W := by simp [hs0, smRun, Sm.step_set', Function.update_apply, h2]
  obtain ⟨a0, a7, ao, am, ar⟩ := h2q3nku_c5_step E s0
  have b2 := h2q3nku_c5_two E s0
  set s1 := smRun E h2q3nkuC5 s0
  obtain ⟨c0, c7, co, cm, cr⟩ := h2q3nku_c5_step E s1
  have d2 := h2q3nku_c5_two E s1
  set s2 := smRun E h2q3nkuC5 s1
  obtain ⟨f0, f7, fo, fm, fr⟩ := h2q3nku_c5_step E s2
  have g2 := h2q3nku_c5_two E s2
  set s3 := smRun E h2q3nkuC5 s2
  obtain ⟨i0, i7, io, im, ir⟩ := h2q3nku_c5_step E s3
  have j2 := h2q3nku_c5_two E s3
  set s4 := smRun E h2q3nkuC5 s3
  have key := h2q3nku_four W Z hW hZ
  have hz : s4.ρ 0 = (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0))))).1 ∧
      s4.ρ 7 = (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (h2q3nkuF W (Z, 0))))).2 := by
    rw [i0, i7, f0, f7, c0, c7, a0, a7]
    simp only [g2, d2, b2, e0, e7, e2, and_self]
  rw [key] at hz
  refine ⟨hz.1, hz.2, fun x h0' h7' => ?_, ?_, ?_⟩
  · rw [io x h0' h7', fo x h0' h7', co x h0' h7', ao x h0' h7']
    simp [hs0, smRun, Sm.step_set', Function.update_apply, h7']
  · rw [im, fm, cm, am]; rfl
  · rw [ir, fr, cr, ar]; rfl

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan round, second half (the tail) and `smOk` facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuTail : List Sm :=
  [.set 0 (v 0 *' k 5), .set 8 (k 0),
    .cset (.lt (v 3) (v 6 +' k 1)) 8 (v 8 +' k 1), .cset (.lt (v 3) (v 6 +' k 1)) 6 (v 6 -' v 3),
    .set 6 (v 6 *' k 2), .cset (.lt (v 7) (k 1)) 9 (v 9 +' v 8), .set 10 (v 10 +' v 8),
    .set 11 ((v 11 *' k 5) +' (v 7 *' (k 1 -' v 8)))]

theorem h2q3nku_body_eq : h2q3nkuScanBody =
    ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) ++ h2q3nkuTail := rfl

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_smOk_append (l1 l2 : List Sm) (s : SlSt) :
    smOk E lim P d B (l1 ++ l2) s ↔ smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smOk, smRun]
  | cons a l ih => simp only [List.cons_append, smOk, smRun, ih, and_assoc]

theorem h2q3nku_tail_run (s : SlSt) (zr q Y W2 : ℕ) (h0 : s.ρ 0 = zr) (h7 : s.ρ 7 = q)
    (h6 : s.ρ 6 = Y) (h3 : s.ρ 3 = W2) :
    let b := if W2 ≤ Y then 1 else 0
    (smRun E h2q3nkuTail s).ρ 0 = 5*zr ∧ (smRun E h2q3nkuTail s).ρ 6 = 2*(Y - b*W2) ∧
    (smRun E h2q3nkuTail s).ρ 8 = b ∧
    (smRun E h2q3nkuTail s).ρ 9 = s.ρ 9 + (if q = 0 then b else 0) ∧
    (smRun E h2q3nkuTail s).ρ 10 = s.ρ 10 + b ∧
    (smRun E h2q3nkuTail s).ρ 11 = 5*s.ρ 11 + q*(1-b) ∧
    (∀ x, x ≠ 0 → x ≠ 6 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → (smRun E h2q3nkuTail s).ρ x = s.ρ x) ∧
    (smRun E h2q3nkuTail s).μ = s.μ ∧ (smRun E h2q3nkuTail s).r = s.r := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7 h6 h3
  by_cases hy : W2 ≤ Y <;> by_cases hq : q = 0 <;>
  · simp [h2q3nkuTail, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
      h0, h7, h6, h3, hy, hq]
    try (and_intros <;> first | omega | (intro x h0' h6' h8' h9' h10' h11'; simp [h0', h6', h8', h9', h10', h11']))

theorem h2q3nku_step_run (μ : ℕ → ℤ) (r : Set ℤ) (ρ : ℕ → ℕ) (Z Y W5 W2 : ℕ)
    (h0 : ρ 0 = Z) (h2 : ρ 2 = W5) (h3 : ρ 3 = W2) (h6 : ρ 6 = Y)
    (hW5 : 0 < W5) (hW2 : 0 < W2) (hZ : Z < 5*W5) (hY : Y < 2*W2) :
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 0 = 5*(Z % W5) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 6 = 2*(Y % W2) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 9 = ρ 9 + (if Z / W5 = 0 then Y / W2 else 0) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 10 = ρ 10 + Y / W2 ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ 11 = 5*ρ 11 + Z / W5 * (1 - Y / W2) ∧
    (∀ x, x ≠ 0 → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 →
      (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).ρ x = ρ x) ∧
    (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).μ = μ ∧ (smRun E h2q3nkuScanBody ⟨ρ, μ, r⟩).r = r := by
  rw [h2q3nku_body_eq, smRun_append]
  obtain ⟨A0, A7, Ao, Am, Ar⟩ := h2q3nku_blockA E ⟨ρ, μ, r⟩ W5 Z h0 h2 hW5 hZ
  set sA := smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) ⟨ρ, μ, r⟩
  have e6 : sA.ρ 6 = Y := by rw [Ao 6 (by omega) (by omega)]; exact h6
  have e3 : sA.ρ 3 = W2 := by rw [Ao 3 (by omega) (by omega)]; exact h3
  obtain ⟨T0, T6, T8, T9, T10, T11, To, Tm, Tr⟩ := h2q3nku_tail_run E sA (Z % W5) (Z / W5) Y W2 A0 A7 e6 e3
  have hb : (if W2 ≤ Y then 1 else 0) = Y / W2 := by
    split_ifs with hy
    · exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · exact (Nat.div_eq_of_lt (by omega)).symm
  have hm : Y - (if W2 ≤ Y then 1 else 0) * W2 = Y % W2 := by
    by_cases hy : W2 ≤ Y
    · have hd : Y / W2 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have := Nat.div_add_mod Y W2
      rw [hd] at this; simp only [hy, if_true]; omega
    · rw [if_neg hy, Nat.mod_eq_of_lt (by omega)]; simp
  refine ⟨T0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T6, hm]
  · rw [T9, hb, Ao 9 (by omega) (by omega)]
  · rw [T10, hb, Ao 10 (by omega) (by omega)]
  · rw [T11, hb, Ao 11 (by omega) (by omega)]
  · intro x h0' h6' h7' h8' h9' h10' h11'
    rw [To x h0' h6' h8' h9' h10' h11', Ao x h0' h7']
  · rw [Tm, Am]
  · rw [Tr, Ar]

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan loop invariant, digit arithmetic
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_zdiv (b j t c : ℕ) (hb : 0 < b) :
    (b^(j+1) * (c % b^(t+1))) / b^(j+1+t) = c / b^t % b := by
  have hp : 0 < b^(j+1) := by positivity
  rw [pow_add b (j+1) t, Nat.mul_div_mul_left _ _ hp]
  rw [pow_succ, Nat.mod_mul_right_div_self]

theorem h2q3nku_zmod (b j t c : ℕ) (hb : 0 < b) :
    (b^(j+1) * (c % b^(t+1))) % b^(j+1+t) = b^(j+1) * (c % b^t) := by
  have hp : 0 < b^(j+1) := by positivity
  rw [pow_add b (j+1) t, Nat.mul_mod_mul_left]
  congr 1
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega))

theorem h2q3nku_zlt (b j t c : ℕ) (hb : 0 < b) :
    b^(j+1) * (c % b^(t+1)) < b * b^(j+1+t) := by
  have hp : 0 < b^(j+1) := by positivity
  have := Nat.mod_lt c (show 0 < b^(t+1) by positivity)
  calc b^(j+1) * (c % b^(t+1)) < b^(j+1) * b^(t+1) := Nat.mul_lt_mul_of_pos_left this hp
    _ = b * b^(j+1+t) := by ring

/-- top-`j` bit sum, bad count (resolved-digit-zero erased bits). -/
def h2q3nkuTB (n M j : ℕ) : ℕ := ∑ i ∈ Finset.Ico (n-j) n, h2q3nkuBit M i
def h2q3nkuTBad (n c M j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico (n-j) n, (if h2q3nkuDig c i = 0 then h2q3nkuBit M i else 0)

theorem h2q3nku_TB_succ (n M j t : ℕ) (h : n = j+1+t) :
    h2q3nkuTB n M (j+1) = h2q3nkuBit M t + h2q3nkuTB n M j := by
  subst h
  unfold h2q3nkuTB
  have e1 : j+1+t-(j+1) = t := by omega
  have e2 : j+1+t-j = t+1 := by omega
  rw [e1, e2, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem h2q3nku_TBad_succ (n c M j t : ℕ) (h : n = j+1+t) :
    h2q3nkuTBad n c M (j+1) =
      (if h2q3nkuDig c t = 0 then h2q3nkuBit M t else 0) + h2q3nkuTBad n c M j := by
  subst h
  unfold h2q3nkuTBad
  have e1 : j+1+t-(j+1) = t := by omega
  have e2 : j+1+t-j = t+1 := by omega
  rw [e1, e2, Finset.sum_eq_sum_Ico_succ_bot (by omega)]

theorem h2q3nku_kept_succ (n c M t : ℕ) (ht : t < n) :
    h2q3nkuKept n c M / 5^t =
      5*(h2q3nkuKept n c M / 5^(t+1)) + (if h2q3nkuBit M t = 1 then 0 else h2q3nkuDig c t) := by
  rw [← h2q3nku_kept_dig n c M t ht, pow_succ, ← Nat.div_div_eq_div_mul]
  have := Nat.div_add_mod (h2q3nkuKept n c M / 5^t) 5
  omega

/-- The scan invariant. -/
def h2q3nkuScanInv (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = 5^(j+1)*(c % 5^(n-j)) ∧ s.ρ 1 = M ∧ s.ρ 2 = 5^n ∧ s.ρ 3 = 2^n ∧ s.ρ 4 = n ∧ s.ρ 5 = m ∧
  s.ρ 6 = 2^(j+1)*(M % 2^(n-j)) ∧ s.ρ 9 = h2q3nkuTBad n c M j ∧ s.ρ 10 = h2q3nkuTB n M j ∧
  s.ρ 11 = h2q3nkuKept n c M / 5^(n-j) ∧ s.ρ 12 = j ∧ s.μ = μ ∧ s.r = r0

theorem h2q3nku_scan_step (E : SmEnv) (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < n)
    (s : SlSt) (hs : h2q3nkuScanInv n c m M μ r0 j s) :
    h2q3nkuScanInv n c m M μ r0 (j+1)
      { smRun E h2q3nkuScanBody s with
        ρ := Function.update (smRun E h2q3nkuScanBody s).ρ 12 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hs
  obtain ⟨t, rfl⟩ : ∃ t, n = j+1+t := ⟨n-j-1, by omega⟩
  have e1 : j+1+t-j = t+1 := by omega
  have e2 : j+1+t-(j+1) = t := by omega
  rw [e1] at h0 h6 h11
  have hW5 : 0 < 5^(j+1+t) := by positivity
  have hW2 : 0 < 2^(j+1+t) := by positivity
  have hZ : s.ρ 0 < 5*5^(j+1+t) := by rw [h0]; exact h2q3nku_zlt 5 j t c (by norm_num)
  have hY : s.ρ 6 < 2*2^(j+1+t) := by rw [h6]; exact h2q3nku_zlt 2 j t M (by norm_num)
  obtain ⟨a0, a6, a9, a10, a11, ao, am, ar⟩ := h2q3nku_step_run E s.μ s.r s.ρ (s.ρ 0) (s.ρ 6)
    (5^(j+1+t)) (2^(j+1+t)) rfl h2 h3 rfl hW5 hW2 hZ hY
  have dz : _ = h2q3nkuDig c t := h2q3nku_zdiv 5 j t c (by norm_num)
  have dy : _ = h2q3nkuBit M t := h2q3nku_zdiv 2 j t M (by norm_num)
  have mz := h2q3nku_zmod 5 j t c (by norm_num)
  have my := h2q3nku_zmod 2 j t M (by norm_num)
  have hbit := h2q3nku_bit_lt M t
  have hk := h2q3nku_kept_succ (j+1+t) c M t (by omega)
  rw [h0, mz] at a0
  rw [h6, my] at a6
  rw [h0, h6, dz, dy] at a9
  rw [h6, dy] at a10
  rw [h0, h6, dz, dy] at a11
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a0]; simp only [pow_succ]; ring
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h1
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h2
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h3
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h4
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa using h5
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a6]; simp only [pow_succ]; ring
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [a9, h2q3nku_TBad_succ _ c M j t rfl, h9]; split_ifs <;> omega
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [a10, h2q3nku_TB_succ _ M j t rfl, h10]; omega
  · simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte]; rw [e2, a11, h11, hk]
    have hb := h2q3nku_bit_lt M t
    rcases (by omega : h2q3nkuBit M t = 0 ∨ h2q3nkuBit M t = 1) with hb0 | hb1
    · simp [hb0]
    · simp [hb1]
  · simp
  · rw [am]; exact hm
  · rw [ar]; exact hr

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the `smOk` side conditions of the scan round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_c5_ok (s : SlSt) (hB : 1 ≤ B) (h0 : s.ρ 0 + 1 ≤ B) (h7 : s.ρ 7 + 1 ≤ B) :
    smOk E lim P d B h2q3nkuC5 s := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7
  by_cases h : ρ 2 < ρ 0 + 1
  · simp [h2q3nkuC5, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_cset', Cn.b, h, hB, h0, h7,
      Function.update_apply]
    omega
  · simp [h2q3nkuC5, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_cset', Cn.b, h, hB, h0, h7]

theorem h2q3nku_F_le (W : ℕ) (p : ℕ × ℕ) :
    (h2q3nkuF W p).1 ≤ p.1 ∧ (h2q3nkuF W p).2 ≤ p.2 + 1 := by
  unfold h2q3nkuF; split_ifs <;> simp <;> omega

theorem h2q3nku_c5_le (s : SlSt) :
    (smRun E h2q3nkuC5 s).ρ 0 ≤ s.ρ 0 ∧ (smRun E h2q3nkuC5 s).ρ 7 ≤ s.ρ 7 + 1 := by
  obtain ⟨a0, a7, -⟩ := h2q3nku_c5_step E s
  have := h2q3nku_F_le (s.ρ 2) (s.ρ 0, s.ρ 7)
  rw [a0, a7]; exact this

theorem h2q3nku_blockA_ok (s : SlSt) (hB : 5 ≤ B) (h0 : s.ρ 0 + 1 ≤ B) :
    smOk E lim P d B ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s := by
  simp only [h2q3nku_smOk_append, smRun_append]
  set s0 := smRun E [.set 7 (k 0)] s with hs0
  have e0 : s0.ρ 0 = s.ρ 0 := by simp [hs0, smRun, Sm.step_set', Function.update_apply]
  have e7 : s0.ρ 7 = 0 := by simp [hs0, smRun, Sm.step_set', slEv]
  obtain ⟨l1, l2⟩ := h2q3nku_c5_le E s0
  set s1 := smRun E h2q3nkuC5 s0
  obtain ⟨m1, m2⟩ := h2q3nku_c5_le E s1
  set s2 := smRun E h2q3nkuC5 s1
  obtain ⟨n1, n2⟩ := h2q3nku_c5_le E s2
  set s3 := smRun E h2q3nkuC5 s2
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [smOk, Sm.ok, slRok, hB]
  · exact h2q3nku_c5_ok E s0 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s1 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s2 (by omega) (by omega) (by omega)
  · exact h2q3nku_c5_ok E s3 (by omega) (by omega) (by omega)

theorem h2q3nku_tail_ok (s : SlSt) (hB : 5 ≤ B) (h0 : 5*s.ρ 0 ≤ B) (h7 : s.ρ 7 ≤ 4)
    (h6 : s.ρ 6 < 2*s.ρ 3) (h3 : 2*s.ρ 3 ≤ B) (h9 : s.ρ 9 + 1 ≤ B) (h10 : s.ρ 10 + 1 ≤ B)
    (h11 : 5*s.ρ 11 + 5 ≤ B) : smOk E lim P d B h2q3nkuTail s := by
  obtain ⟨ρ, μ, r⟩ := s
  simp only at h0 h7 h6 h3 h9 h10 h11
  by_cases hy : ρ 3 ≤ ρ 6 <;> by_cases hq : ρ 7 = 0 <;>
  · simp [h2q3nkuTail, smOk, Sm.ok, Cn.ok, slRok, slEv, Sm.step_set', Sm.step_cset', Cn.b,
      Function.update_apply, hy, hq, hB, h0, h3, h9, h10]
    try (and_intros <;> omega)

theorem h2q3nku_step_ok (s : SlSt) (W5 W2 : ℕ)
    (h2 : s.ρ 2 = W5) (h3 : s.ρ 3 = W2) (hW5 : 0 < W5) (hW2 : 0 < W2)
    (hZ : s.ρ 0 < 5*W5) (hY : s.ρ 6 < 2*W2)
    (hB5 : 5*W5 ≤ B) (hB2 : 2*W2 ≤ B) (h9 : s.ρ 9 + 1 ≤ B) (h10 : s.ρ 10 + 1 ≤ B)
    (h11 : 5*s.ρ 11 + 5 ≤ B) : smOk E lim P d B h2q3nkuScanBody s := by
  rw [h2q3nku_body_eq, h2q3nku_smOk_append]
  refine ⟨h2q3nku_blockA_ok E s (by omega) (by omega), ?_⟩
  obtain ⟨A0, A7, Ao, Am, Ar⟩ := h2q3nku_blockA E s W5 (s.ρ 0) rfl h2 hW5 hZ
  set sA := smRun E ([.set 7 (k 0)] ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5 ++ h2q3nkuC5) s
  have hr : s.ρ 0 % W5 < W5 := Nat.mod_lt _ hW5
  have hq : s.ρ 0 / W5 < 5 := by rw [Nat.div_lt_iff_lt_mul hW5]; linarith
  have e3 : sA.ρ 3 = W2 := by rw [Ao 3 (by omega) (by omega)]; exact h3
  have e6 : sA.ρ 6 = s.ρ 6 := Ao 6 (by omega) (by omega)
  refine h2q3nku_tail_ok E sA (by omega) (by rw [A0]; omega) (by rw [A7]; omega)
    (by rw [e6, e3]; exact hY) (by rw [e3]; exact hB2) ?_ ?_ ?_
  · rw [Ao 9 (by omega) (by omega)]; exact h9
  · rw [Ao 10 (by omega) (by omega)]; exact h10
  · rw [Ao 11 (by omega) (by omega)]; exact h11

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan procedure as an `IMeets`

Frame `[c, M, W5, W2, n, m]`; returns `kept` if the mask `M` is valid, else `5^n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuScanPre2 : List Sm :=
  [.set 0 (v 0 *' k 5), .set 6 (v 1 *' k 2), .set 9 (k 0), .set 10 (k 0), .set 11 (k 0)]

def h2q3nkuScanStmt : Stmt :=
  smStmt h2q3nkuScanPre2 ;; (Stmt.for 12 (v 4) (smStmt h2q3nkuScanBody) ;; smStmt h2q3nkuScanPost)

theorem h2q3nku_TB_le (n M j : ℕ) : h2q3nkuTB n M j ≤ j := by
  unfold h2q3nkuTB
  calc _ ≤ ∑ i ∈ Finset.Ico (n-j) n, 1 := Finset.sum_le_sum fun i _ => by
        have := h2q3nku_bit_lt M i; omega
    _ ≤ j := by simp; omega

theorem h2q3nku_TBad_le (n c M j : ℕ) : h2q3nkuTBad n c M j ≤ j := by
  unfold h2q3nkuTBad
  calc _ ≤ ∑ i ∈ Finset.Ico (n-j) n, 1 := Finset.sum_le_sum fun i _ => by
        have := h2q3nku_bit_lt M i; split_ifs <;> omega
    _ ≤ j := by simp; omega

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_scan_init (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : c < 5^n) (hM : M < 2^n) :
    h2q3nkuScanInv n c m M μ r0 0
      (smIter E h2q3nkuScanBody 12 (smRun E h2q3nkuScanPre2
        (m3init [c, M, 5^n, 2^n, n, m] μ r0)) 0) := by
  simp [h2q3nkuScanInv, smIter, smRun, h2q3nkuScanPre2, m3init, Sm.step_set', slEv,
    Function.update_apply, h2q3nkuTBad, h2q3nkuTB, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hM,
    Nat.div_eq_of_lt (h2q3nku_kept_lt n c M)]
  omega

theorem h2q3nku_scan_iter (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : c < 5^n) (hM : M < 2^n) :
    ∀ j ≤ n, h2q3nkuScanInv n c m M μ r0 j
      (smIter E h2q3nkuScanBody 12 (smRun E h2q3nkuScanPre2
        (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j) := by
  intro j
  induction j with
  | zero => intro _; exact h2q3nku_scan_init E n c m M μ r0 hc hM
  | succ j ih => intro hj; exact h2q3nku_scan_step E n c m M μ r0 j (by omega) _ (ih (by omega))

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan's post block and validity
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_valid_iff (n c m M : ℕ) :
    h2q3nkuValid n c m M ↔ h2q3nkuTBad n c M n = 0 ∧ h2q3nkuTB n M n = m := by
  unfold h2q3nkuValid h2q3nkuTBad h2q3nkuTB
  rw [Nat.sub_self, ← Finset.range_eq_Ico]
  refine and_congr ?_ Iff.rfl
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i hi
    have hi' := Finset.mem_range.mp hi
    have := h2q3nku_bit_lt M i
    split_ifs with h0
    · by_contra hne
      exact h i hi' (by omega) h0
    · rfl
  · intro h i hi hb h0
    have := h i (Finset.mem_range.mpr hi)
    rw [if_pos h0] at this
    omega

section

variable (E : SmEnv) {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_post_run (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (s : SlSt)
    (hs : h2q3nkuScanInv n c m M μ r0 n s) :
    (smRun E h2q3nkuScanPost s).ρ 0 = h2q3nkuScanVal n c m M ∧
    (smRun E h2q3nkuScanPost s).μ = μ ∧ (smRun E h2q3nkuScanPost s).r = r0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hs
  have hv := h2q3nku_valid_iff n c m M
  simp only [Nat.sub_self, pow_zero, Nat.div_one] at h11
  obtain ⟨ρ, μ', r'⟩ := s
  simp only at h2 h5 h9 h10 h11 hm hr
  unfold h2q3nkuScanVal
  by_cases hval : h2q3nkuValid n c m M
  · obtain ⟨hb, hc⟩ := hv.1 hval
    simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
      hval, h9, h10, h11, h5, hb, hc, hm, hr]
  · have : ¬ (h2q3nkuTBad n c M n = 0 ∧ h2q3nkuTB n M n = m) := fun h => hval (hv.2 h)
    have e : ¬ (ρ 9 = 0 ∧ ρ 10 = m) := by rw [h9, h10]; exact this
    by_cases hb : 0 < ρ 9
    · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv, Function.update_apply,
        hval, h2, hb, hm, hr]
    · have hb0 : ρ 9 = 0 := by omega
      have hne : ρ 10 ≠ m := fun h => e ⟨hb0, h⟩
      rcases Nat.lt_or_gt_of_ne hne with hl | hl
      · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv,
          Function.update_apply, hval, h2, h5, hb0, hl, hm, hr]
      · simp [h2q3nkuScanPost, smRun, Sm.step_set', Sm.step_cset', Cn.b, slEv,
          Function.update_apply, hval, h2, h5, hb0, hl, hm, hr, not_lt.2 hl.le]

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the scan procedure's `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

theorem h2q3nku_cost_body (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanBody s ≤ 300 := by
  simp [h2q3nkuScanBody, h2q3nkuC5, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_cost_pre (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanPre2 s ≤ 20 := by
  simp [h2q3nkuScanPre2, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_cost_post (s : SlSt) : smCost h2q3nkuE0 h2q3nkuScanPost s ≤ 40 := by
  simp [h2q3nkuScanPost, smCost, Sm.cost, Cn.cost, Expr.cost]

theorem h2q3nku_zlt' (b j n c : ℕ) (hb : 0 < b) (hj : j < n) :
    b^(j+1) * (c % b^(n-j)) < b * b^n := by
  obtain ⟨t, rfl⟩ : ∃ t, n = j+1+t := ⟨n-j-1, by omega⟩
  have e : j+1+t-j = t+1 := by omega
  rw [e]; exact h2q3nku_zlt b j t c hb

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_scan_imeets (hB : (B : ℤ) ≤ lim.word) {p : ℕ}
    (hp : P[p]? = some h2q3nkuScanStmt) (n c m M : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hc : c < 5^n) (hM : M < 2^n) (hBn : 5^(n+1)+5 ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d ([c, M, 5^n, 2^n, n, m].map (fun z : ℕ => (z : ℤ))) μ r0 (320*n+100)
      (fun ret μ' r' => ret = ((h2q3nkuScanVal n c m M : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r') := by
  have hW5 : 0 < 5^n := by positivity
  have hW2 : 0 < 2^n := by positivity
  have h25 : 2^n ≤ 5^n := Nat.pow_le_pow_left (by norm_num) n
  have h5s : 5^(n+1) = 5*5^n := by ring
  have hit := h2q3nku_scan_iter h2q3nkuE0 n c m M μ r0 hc hM
  have hnn : n < 5^n := Nat.lt_pow_self (by norm_num)
  refine (m3proc3_imeets (d := d) h2q3nkuE0 hB h2q3nkuScanPre2 h2q3nkuScanPost h2q3nkuScanBody 12
    (v 4) n [c, M, 5^n, 2^n, n, m] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp [smOk, Sm.ok, h2q3nkuScanPre2, slRok, slEv, m3init, Sm.step_set', Function.update_apply]
    and_intros <;> omega
  · simp [h2q3nkuScanBody, h2q3nkuC5, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, h4, -⟩ := hit j hj
    simp [slRok, slEv, h4]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hit j hj.le
    have hjn : j < n := hj
    have k1 : h2q3nkuKept n c M / 5^(n-j) < 5^j := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc _ < 5^n := h2q3nku_kept_lt n c M
        _ = 5^j * 5^(n-j) := by rw [← pow_add]; congr 1; omega
    have k5 : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hjn
    have k5' : 5^(j+1) = 5*5^j := by ring
    have t1 := h2q3nku_TBad_le n c M j
    have t2 := h2q3nku_TB_le n M j
    refine h2q3nku_step_ok h2q3nkuE0 _ (5^n) (2^n) h2 h3 hW5 hW2 ?_ ?_ (by omega) (by omega)
      (by omega) (by omega) (by omega)
    · rw [h0]; exact h2q3nku_zlt' 5 j n c (by norm_num) hjn
    · rw [h6]; exact h2q3nku_zlt' 2 j n M (by norm_num) hjn
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h9, h10, h11, h12, hm, hr⟩ := hit n le_rfl
    simp [smOk, Sm.ok, h2q3nkuScanPost, slRok, slEv, Cn.ok]
  · unfold m3cost
    have hb : ∀ j ∈ Finset.range n, ((v 4).cost + smCost h2q3nkuE0 h2q3nkuScanBody
        (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0 h2q3nkuScanPre2
          (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j) + 7) ≤ 310 := by
      intro j _
      have := h2q3nku_cost_body (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0
        h2q3nkuScanPre2 (m3init [c, M, 5^n, 2^n, n, m] μ r0)) j)
      simp [Expr.cost]; omega
    have h1 := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at h1
    have := h2q3nku_cost_pre (m3init [c, M, 5^n, 2^n, n, m] μ r0)
    have := h2q3nku_cost_post (smIter h2q3nkuE0 h2q3nkuScanBody 12 (smRun h2q3nkuE0
        h2q3nkuScanPre2 (m3init [c, M, 5^n, 2^n, n, m] μ r0)) n)
    simp only [smRun_append, Expr.cost] at *
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨p0, pm, pr⟩ := h2q3nku_post_run h2q3nkuE0 n c m M μ r0 _ (hit n le_rfl)
    simp only [m3fin] at h1 h2 h3
    exact ⟨by rw [h1, p0], by rw [h2, pm], by rw [← pr]; exact h3⟩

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer loop body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

/-- The scan procedure's contract at depth `d+1`. -/
def h2q3nkuScanAt (lim : Limits) (P : Program) (d ps n c m : ℕ) : Prop :=
  ∀ M < 2^n, ∀ (μ : ℕ → ℤ) (r : Set ℤ),
    IMeets lim P ps (d+1) ([c, M, 5^n, 2^n, n, m].map (fun z : ℕ => (z : ℤ))) μ r (320*n+100)
      (fun ret μ' r' => ret = ((h2q3nkuScanVal n c m M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r')

theorem h2q3nku_call_ok (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n)
    (s : SlSt) (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) (hd : d < lim.depth)
    (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B) :
    smOk (h2q3nkuEnv ps) lim P d B (h2q3nkuCallA ps) s := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  simp only [h2q3nkuCallA, smOk, Sm.ok, and_true]
  refine ⟨?_, hd, ?_, fun r2 hr2 => ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [h2q3nkuEnv]
  · simp only [List.map, slEv, h1, h3, h6, h7, h8, h12, h2q3nkuEnv]
    refine (hscan j hj s.μ r2).mono (by simp) ?_
    rintro ret μ' r' ⟨a, b, c'⟩
    simp only [h2q3nkuEnv, List.getD_cons_succ, List.getD_cons_zero, List.getD, ite_true]
    exact ⟨a, b, hr2.trans c'⟩

theorem h2q3nku_stores_ok (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n)
    (s : SlSt) (hs : h2q3nkuOutInv n c m E out μ0 r0 j s)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) (s1 : SlSt)
    (e2 : s1.ρ 2 = out) (e11 : s1.ρ 11 = s.ρ 11) (e9 : s1.ρ 9 = E) (hB5 : 5 ≤ B) :
    smOk (h2q3nkuEnv ps) lim P d B h2q3nkuStores s1 := by
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have hl := h2q3nkuFl_len n c m E j
  have : 2 + 2*j ≤ 2*2^n := by omega
  simp only [h2q3nkuStores, smOk, Sm.ok, Sm.step_st_nku, Sm.step_set', slRok, slEv, e2, e11, e9,
    and_true, Function.update_apply, Nat.reduceEqDiff, reduceIte]
  and_intros <;> first | trivial | omega

theorem h2q3nku_out_body (hB : (B : ℤ) ≤ lim.word) (ps n c m E out : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) (j : ℕ) (hj : j < 2^n) (s : SlSt) (r1 : Set ℤ) (hr1 : s.r ⊆ r1)
    (hs : h2q3nkuOutInv n c m E out μ0 r0 j s) (hd : d < lim.depth)
    (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) :
    IEnds lim P d (h2q3nkuOutBody ps) s.σ r1 (320*n+200)
      (fun σ' r' => σ' = (h2q3nkuBst ps s).σ ∧ (h2q3nkuBst ps s).r ⊆ r') := by
  have hB5 : 5 ≤ B := by
    have : 5 ≤ 5^(n+1) := by calc 5 = 5^1 := by norm_num
      _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨ρ13, hμ1, hr1'⟩ := h2q3nku_call_run ps n c m E out μ0 r0 j s hs
  have hcall : smCost (h2q3nkuEnv ps) (h2q3nkuCallA ps) s = 320*n+108 := by
    have h3 := hs.2.2.1
    simp [smCost, Sm.cost, h2q3nkuEnv, h2q3nkuCallA, Expr.cost, slEv, h3]
    omega
  have hok1 := h2q3nku_call_ok ps n c m E out μ0 r0 j hj s hs hd hscan hBn (B := B)
  have hI1 := smIEnds (h2q3nkuEnv ps) hB (h2q3nkuCallA ps) s r1 hr1 hok1
  unfold h2q3nkuOutBody
  refine IEnds.seq _ hI1 ?_ (by rw [hcall]; omega)
  rintro σ' r' ⟨rfl, hr'⟩
  set s1 := smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s with hs1
  have hσ : ∀ x, s1.σ.loc x = (s1.ρ x : ℤ) := fun x => rfl
  obtain ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩ := hs
  have e2 : s1.ρ 2 = out := by rw [ρ13]; simp [Function.update_apply, h2]
  have e11 : s1.ρ 11 = s.ρ 11 := by rw [ρ13]; simp [Function.update_apply]
  have e9 : s1.ρ 9 = E := by rw [ρ13]; simp [Function.update_apply, h9]
  have e6 : s1.ρ 6 = 5^n := by rw [ρ13]; simp [Function.update_apply, h6]
  have e13 : s1.ρ 13 = h2q3nkuScanVal n c m j := by rw [ρ13]; simp [Function.update_apply]
  obtain ⟨hs0, hrd, hh⟩ := Cn.iends_ite (r := r') h2q3nkuCn hB hσ
    (by simp [h2q3nkuCn, Cn.ok, slRok])
  have hs' : h2q3nkuOutInv n c m E out μ0 r0 j s :=
    ⟨h1, h2, h3, h6, h7, h8, h9, h11, h12, hm, hr, hc⟩
  have hok2 := h2q3nku_stores_ok (B := B) (d := d) (lim := lim) (P := P) ps n c m E out μ0 r0 j hj s hs'
    hsp hspB s1 e2 e11 e9 hB5
  refine IEnds.ite hs0 hrd (fun ht => ?_) (fun ht => ?_) (by simp only [Cn.cond_cost]; simp [h2q3nkuCn, Cn.cost, Expr.cost]; omega)
  · have hb := hh.mp ht
    refine ((smIEnds (h2q3nkuEnv ps) hB h2q3nkuStores s1 r' hr' hok2).mono ?_ ?_)
    · simp only [Cn.cond_cost]; simp [smCost, Sm.cost, h2q3nkuCn, Cn.cost, Expr.cost, h2q3nkuStores]; omega
    · rintro σ'' r'' ⟨rfl, hr''⟩
      unfold h2q3nkuBst
      rw [if_pos hb]
      exact ⟨rfl, hr''⟩
  · have hb : h2q3nkuCn.b s1.ρ = false := by
      cases hb : h2q3nkuCn.b s1.ρ
      · rfl
      · exact absurd (hh.mpr hb) ht
    have hb' : h2q3nkuCn.b (smRun (h2q3nkuEnv ps) (h2q3nkuCallA ps) s).ρ = false := hb
    refine IEnds.skip ⟨?_, ?_⟩
    · unfold h2q3nkuBst; rw [if_neg (by simp [hb'])]
    · unfold h2q3nkuBst; rw [if_neg (by simp [hb'])]; exact hr'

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the outer mask loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_bst_12 (ps : ℕ) (s : SlSt) : (h2q3nkuBst ps s).ρ 12 = s.ρ 12 := by
  unfold h2q3nkuBst
  split_ifs <;> simp [h2q3nkuCallA, h2q3nkuStores, smRun, Sm.step_call_nku, Sm.step_st_nku,
    Sm.step_set', Function.update_apply]

theorem h2q3nku_out_iter (ps n c m E out : ℕ) (μ0 : ℕ → ℤ) (r0 : Set ℤ) (s0 : SlSt)
    (h0 : h2q3nkuOutInv n c m E out μ0 r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s0 0)) :
    ∀ j ≤ 2^n, h2q3nkuOutInv n c m E out μ0 r0 j (h2q3nkuIter (h2q3nkuBst ps) 12 s0 j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih =>
    intro hj
    exact h2q3nku_out_step ps n c m E out μ0 r0 j _ (ih (by omega))

theorem h2q3nku_out_loop (hB : (B : ℤ) ≤ lim.word) (ps n c m E out : ℕ) (μ0 : ℕ → ℤ)
    (r0 : Set ℤ) (s0 : SlSt) (r1 : Set ℤ) (hr1 : s0.r ⊆ r1)
    (h0 : h2q3nkuOutInv n c m E out μ0 r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s0 0))
    (hd : d < lim.depth) (hscan : h2q3nkuScanAt lim P d ps n c m) (hBn : 5^(n+1)+5 ≤ B)
    (hsp : out + 2*(1+2^n) ≤ lim.space) (hspB : lim.space ≤ B) (hW2 : 2^n ≤ B)
    (hn2 : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 12 (v 7) (h2q3nkuOutBody ps)) s0.σ r1
      ((∑ j ∈ Finset.range (2^n), ((v 7).cost + (320*n+200) + 7)) + (v 7).cost + 5)
      (fun σ' r' => σ' = (h2q3nkuIter (h2q3nkuBst ps) 12 s0 (2^n)).σ ∧
        (h2q3nkuIter (h2q3nkuBst ps) 12 s0 (2^n)).r ⊆ r') := by
  have hit := h2q3nku_out_iter ps n c m E out μ0 r0 s0 h0
  refine h2q3nkuFor_iends hB 12 (v 7) (2^n) _ (h2q3nkuBst ps) (fun _ => 320*n+200) s0 r1 hr1
    (h2q3nku_bst_12 ps) ?_ ?_ hn2
  · intro j hj
    obtain ⟨-, -, -, -, h7, -⟩ := hit j hj
    simp [slRok, slEv, h7]
  · intro j hj r2 hr2
    have hs := hit j hj.le
    refine h2q3nku_out_body hB ps n c m E out μ0 r0 j hj _ r2 hr2 hs hd hscan hBn hsp hspB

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the main procedure

Frame `[u, c, out]`. Registers: `0 u/ret`, `1 c`, `2 out`, `3 n`, `4 L`, `5 j`, `6 W5`, `7 W2`, `8 m`,
`9 E`, `10 pw`, `11 cnt`, `12 M`, `13 res`, `14, 15` scratch, `16 d`, `17 i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkuP1 : List Sm :=
  [.ld 3 (v 0), .ld 4 (v 0 +' k 2), .ld 5 (v 0 +' k 3), .set 6 (k 1), .set 7 (k 1), .set 8 (k 0),
    .set 9 (k 0), .set 10 (k 1)]

def h2q3nkuP2 : List Sm := [.set 6 (v 6 *' k 5), .set 7 (v 7 *' k 2)]

def h2q3nkuP3 : List Sm :=
  [.ld 14 (((v 0 +' k 12) +' v 4) +' v 16), .set 8 (v 8 +' v 14), .ld 15 ((v 0 +' k 11) +' v 16),
    .cset (.lt (v 16) (v 5)) 9 (v 9 +' (v 15 *' v 10)), .set 10 (v 10 *' (v 3 +' k 1))]

def h2q3nkuP4 : List Sm := [.stm1 (v 2) (k 0), .st (v 2 +' k 1) (k 0), .set 11 (k 1)]

def h2q3nkuP6 : List Sm := [.set 0 (v 11)]

def h2q3nkuMain (ps : ℕ) : Stmt :=
  smStmt h2q3nkuP1 ;;
  (Stmt.for 17 (v 3) (smStmt h2q3nkuP2) ;;
  (Stmt.for 16 (v 4 +' k 1) (smStmt h2q3nkuP3) ;;
  (smStmt h2q3nkuP4 ;;
  (Stmt.for 12 (v 7) (h2q3nkuOutBody ps) ;; smStmt h2q3nkuP6))))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): a generic invariant-driven `Sm` counting loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nku_for_inv (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : List Sm)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (hbody : ∀ a ∈ body, a.dest ≠ some i)
    (Inv : ℕ → SlSt → Prop) (C : ℕ)
    (hbase : Inv 0 (smIter E body i s0 0))
    (hstep : ∀ j < n, ∀ s, Inv j s → Inv (j+1)
      { smRun E body s with ρ := Function.update (smRun E body s).ρ i (j+1) })
    (hok : ∀ j < n, ∀ s, Inv j s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ C)
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi (smStmt body)) s0.σ r0 (n*(hi.cost+C+7)+hi.cost+5)
      (fun σ' r' => ∃ s', Inv n s' ∧ σ' = s'.σ ∧ s'.r ⊆ r') := by
  have hit : ∀ j ≤ n, Inv j (smIter E body i s0 j) := by
    intro j
    induction j with
    | zero => intro _; exact hbase
    | succ j ih => intro hj; exact hstep j (by omega) _ (ih (by omega))
  have := smFor_iends E hB i hi n body s0 r0 hr0 hbody (fun j hj => hhi j hj _ (hit j hj))
    (fun j hj => hok j hj _ (hit j hj.le)) hn
  refine this.mono ?_ ?_
  · have hb : ∀ j ∈ Finset.range n, hi.cost + smCost E body (smIter E body i s0 j) + 7 ≤
        hi.cost + C + 7 := fun j _ => by have := hcost (smIter E body i s0 j); omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    omega
  · rintro σ' r' ⟨rfl, hr'⟩
    exact ⟨_, hit n le_rfl, rfl, hr'⟩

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 1 (context loads, the powers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The unit context words as the prelude reads them. -/
structure KCtx (μ : ℕ → ℤ) (r : Set ℤ) (u n L j space : ℕ) (ρf wf : ℕ → ℕ) : Prop where
  n_ : μ u = n
  L_ : μ (u+2) = L
  j_ : μ (u+3) = j
  rho : ∀ d ≤ L, μ (u+11+d) = ρf d
  w : ∀ d ≤ L, μ (u+12+L+d) = wf d
  live : ∀ z < 11+3*(L+1), ((u+z : ℕ) : ℤ) ∈ r
  sp : u+11+3*(L+1) ≤ space

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nku_p1_ok (s : SlSt) (u n L j space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j space ρf wf) (h0 : s.ρ 0 = u) (hsp : space ≤ lim.space)
    (hspB : lim.space ≤ B) (hB : 5 ≤ B) : smOk E lim P d B h2q3nkuP1 s := by
  obtain ⟨cn, cL, cj, -, -, cl, csp⟩ := hc
  have l0 := cl 0 (by omega); have l2 := cl 2 (by omega); have l3 := cl 3 (by omega)
  simp only [h2q3nkuP1, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h0,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero] at l0 l2 l3 ⊢
  refine ⟨⟨trivial, by omega, l0, by omega⟩, ⟨⟨trivial, by omega, by omega⟩, by omega, l2, by omega⟩,
    ⟨⟨trivial, by omega, by omega⟩, by omega, l3, by omega⟩, ?_⟩
  and_intros <;> first | trivial | omega

theorem h2q3nku_p1_run (s : SlSt) (u c out n L j space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j space ρf wf) (h0 : s.ρ 0 = u) :
    let t := smRun E h2q3nkuP1 s
    t.ρ 0 = u ∧ t.ρ 3 = n ∧ t.ρ 4 = L ∧ t.ρ 5 = j ∧ t.ρ 6 = 1 ∧ t.ρ 7 = 1 ∧ t.ρ 8 = 0 ∧
      t.ρ 9 = 0 ∧ t.ρ 10 = 1 ∧ (∀ x, 3 ≠ x → 4 ≠ x → 5 ≠ x → x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 →
        x ≠ 10 → t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  obtain ⟨cn, cL, cj, -, -, cl, csp⟩ := hc
  simp only [h2q3nkuP1, smRun, Sm.step_ld', Sm.step_set', slEv, h0, cn, cL, cj,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h3 h4 h5 h6 h7 h8 h9 h10
  simp [Ne.symm h3, Ne.symm h4, Ne.symm h5, h6, h7, h8, h9, h10]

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 2 (`5^n`, `2^n`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

def h2q3nkuInv2 (s : SlSt) (j : ℕ) (t : SlSt) : Prop :=
  t.ρ 6 = 5^j ∧ t.ρ 7 = 2^j ∧ (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 17 → t.ρ x = s.ρ x) ∧ t.ρ 17 = j ∧
    t.μ = s.μ ∧ t.r = s.r

theorem h2q3nku_p2_loop (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (n : ℕ) (h3 : s.ρ 3 = n)
    (h6 : s.ρ 6 = 1) (h7 : s.ρ 7 = 1) (hBn : 5^(n+1)+5 ≤ B) (hn : (n : ℤ) ≤ lim.word)
    (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (Stmt.for 17 (v 3) (smStmt h2q3nkuP2)) s.σ r0 (n*((v 3).cost+30+7)+(v 3).cost+5)
      (fun σ' r' => ∃ t, h2q3nkuInv2 s n t ∧ σ' = t.σ ∧ t.r ⊆ r') := by
  have hdest : ∀ a ∈ h2q3nkuP2, a.dest ≠ some 17 := by simp [h2q3nkuP2, Sm.dest]
  refine h2q3nku_for_inv h2q3nkuE0 hB 17 (v 3) n h2q3nkuP2 s r0 hr0 hdest (h2q3nkuInv2 s) 30 ?_ ?_ ?_ ?_ ?_ hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smIter, Function.update_apply, h6, h7]
    intro x _ _ h; simp [h]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    simp only [h2q3nkuInv2, h2q3nkuP2, smRun, Sm.step_set', slEv, Function.update_apply,
      Nat.reduceEqDiff, reduceIte, a, b]
    refine ⟨by simp [pow_succ], by simp [pow_succ], fun x h6 h7 h17 => ?_, by simp, f, g⟩
    simp [h6, h7, h17, c x h6 h7 h17]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    have : 5^(j+1) ≤ 5^n := Nat.pow_le_pow_right (by norm_num) hj
    have h5 : 5^(j+1) = 5*5^j := by ring
    have h55 : 5^n ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5B : 5 ≤ B := by
      have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 1 ≤ n+1 by omega); simp at this; omega
    have : 2^j ≤ 5^j := Nat.pow_le_pow_left (by norm_num) j
    simp only [h2q3nkuP2, smOk, Sm.ok, Sm.step_set', slRok, slEv, a, b, Function.update_apply,
      Nat.reduceEqDiff, reduceIte, and_true]
    refine ⟨⟨trivial, by omega, by omega⟩, trivial, by omega, by omega⟩
  · intro t; simp [h2q3nkuP2, smCost, Sm.cost, Expr.cost]
  · intro j hj t ⟨a, b, c, e, f, g⟩
    simp [slRok, slEv, c 3 (by omega) (by omega) (by omega), h3]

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 3 (`Σ w` and the erased-word code)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

def h2q3nkuInv3 (s : SlSt) (n j0 : ℕ) (ρf wf : ℕ → ℕ) (jj : ℕ) (t : SlSt) : Prop :=
  t.ρ 8 = ∑ e ∈ Finset.range jj, wf e ∧
  t.ρ 9 = ∑ e ∈ Finset.range jj, (if e < j0 then ρf e else 0) * (n+1)^e ∧
  t.ρ 10 = (n+1)^jj ∧ t.ρ 9 + 1 ≤ (n+1)^jj ∧ t.ρ 16 = jj ∧
  (∀ x, x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 14 → x ≠ 15 → x ≠ 16 → t.ρ x = s.ρ x) ∧
  t.μ = s.μ ∧ t.r = s.r

theorem h2q3nku_wsum_le (n L : ℕ) (wf : ℕ → ℕ) (hw : ∀ e ≤ L, wf e ≤ n) (jj : ℕ) (hj : jj ≤ L+1) :
    ∑ e ∈ Finset.range jj, wf e ≤ n*(L+1) := by
  calc _ ≤ ∑ e ∈ Finset.range jj, n := Finset.sum_le_sum fun e he => hw e (by
          have := Finset.mem_range.mp he; omega)
    _ = jj*n := by simp
    _ ≤ n*(L+1) := by nlinarith

theorem h2q3nku_p3_step (s t : SlSt) (u n L j0 space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (jj : ℕ) (hjj : jj ≤ L) (ht : h2q3nkuInv3 s n j0 ρf wf jj t) :
    h2q3nkuInv3 s n j0 ρf wf (jj+1)
      { smRun h2q3nkuE0 h2q3nkuP3 t with ρ := Function.update (smRun h2q3nkuE0 h2q3nkuP3 t).ρ 16 (jj+1) } := by
  obtain ⟨a8, a9, a10, a9', a16, ao, am, ar⟩ := ht
  have t0 : t.ρ 0 = u := by rw [ao 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  have t3 : t.ρ 3 = n := by rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
  have t5 : t.ρ 5 = j0 := by rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5]
  have e1 : u+12+L+jj = u+12+L+jj := rfl
  have mw := hc.w jj hjj
  have mr := hc.rho jj hjj
  have mr' := hc.rho jj hjj
  have e12 : u+11+jj = u+11+jj := rfl
  simp only [h2q3nkuP3, smRun, Sm.step_ld', Sm.step_set', Sm.step_cset', Cn.b, slEv, t0, t3, t4, t5,
    a16, a10, a8, am, ← ar, Function.update_apply, Nat.reduceEqDiff, reduceIte, mw, mr, Int.toNat_natCast,
    show u+12+L+jj = ((u+12)+L)+jj from rfl, show u+11+jj = ((u+11)+jj) from rfl]
  have hr' := hρ jj hjj
  unfold h2q3nkuInv3
  simp only [Function.update_apply, Nat.reduceEqDiff, reduceIte, Finset.sum_range_succ, a8, a9, a10,
    ← ar, ← am, true_and]
  have hp : (n+1)^(jj+1) = (n+1)^jj * (n+1) := pow_succ _ _
  refine ⟨?_, hp.symm, ?_, ?_⟩
  · by_cases hlt : jj < j0 <;> simp [hlt]
  · by_cases hlt : jj < j0
    · simp only [hlt, decide_true, ite_true]; rw [a9] at a9'; nlinarith
    · simp only [hlt, decide_false]; rw [← a9, hp]
      exact a9'.trans (Nat.le_mul_of_pos_right _ (by omega))
  · constructor
    · intro x h8 h9 h10 h14 h15 h16
      simp [h8, h9, h10, h14, h15, h16, ao x h8 h9 h10 h14 h15 h16]
    · first | rfl | exact ar | trivial

theorem h2q3nku_p3_ok (s t : SlSt) (u n L j0 space : ℕ) (ρf wf : ℕ → ℕ)
    (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (jj : ℕ) (hjj : jj ≤ L) (ht : h2q3nkuInv3 s n j0 ρf wf jj t)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hmB : n*(L+1) ≤ B)
    (hEB : (n+1)^(L+1) ≤ B) :
    smOk h2q3nkuE0 lim P d B h2q3nkuP3 t := by
  obtain ⟨a8, a9, a10, a9', a16, ao, am, ar⟩ := ht
  have t0 : t.ρ 0 = u := by rw [ao 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h0]
  have t3 : t.ρ 3 = n := by rw [ao 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h3]
  have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
  have t5 : t.ρ 5 = j0 := by rw [ao 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h5]
  have mw := hc.w jj hjj
  have mr := hc.rho jj hjj
  have lw := hc.live (12+L+jj) (by omega)
  have lr := hc.live (11+jj) (by omega)
  have cs := hc.sp
  have hwj := hw jj hjj
  have hrj := hρ jj hjj
  have hsum := h2q3nku_wsum_le n L wf hw (jj+1) (by omega)
  have hpw : (n+1)^jj ≤ (n+1)^L := Nat.pow_le_pow_right (by omega) hjj
  have hpw1 : (n+1)^(jj+1) ≤ (n+1)^(L+1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpp : (n+1)^(jj+1) = (n+1)^jj * (n+1) := pow_succ _ _

  simp only [h2q3nkuP3, smOk, Sm.ok, Sm.step_ld', Sm.step_set', Sm.step_cset', Cn.ok, Cn.b, slRok, slEv,
    t0, t3, t4, t5, a16, a10, a8, am, ar, Function.update_apply, Nat.reduceEqDiff, reduceIte,
    mw, mr, Int.toNat_natCast, add_assoc, and_true]
  have mw' : s.μ (u+(12+(L+jj))) = (wf jj : ℤ) := by rw [← mw]; congr 1; omega
  have mr' : s.μ (u+(11+jj)) = (ρf jj : ℤ) := by rw [← mr]; congr 1; omega
  have lw' : (((u+(12+(L+jj)) : ℕ)) : ℤ) ∈ s.r := by simpa [add_assoc] using lw
  have lr' : (((u+(11+jj)) : ℕ) : ℤ) ∈ s.r := by simpa [add_assoc] using lr
  simp only [mw', mr', Int.toNat_natCast]
  have hnp : (n+1)^jj * (n+1) = (n+1)^(jj+1) := hpp.symm
  rw [Finset.sum_range_succ] at hsum
  have hn1 : n+1 ≤ B := le_trans (Nat.le_self_pow (by omega) _) hEB
  have hmul : ρf jj * (n+1)^jj ≤ n * (n+1)^jj := Nat.mul_le_mul_right _ hrj
  have hnp2 : n * (n+1)^jj + (n+1)^jj = (n+1)^(jj+1) := by rw [hpp]; ring
  and_intros <;> first | trivial | omega | exact lw' | exact lr' | (intro _; and_intros <;> first | trivial | omega)

theorem h2q3nku_p3_loop (hB : (B : ℤ) ≤ lim.word) (s : SlSt) (u n L j0 space : ℕ)
    (ρf wf : ℕ → ℕ) (hc : KCtx s.μ s.r u n L j0 space ρf wf) (hρ : ∀ e ≤ L, ρf e ≤ n)
    (hw : ∀ e ≤ L, wf e ≤ n) (h0 : s.ρ 0 = u) (h3 : s.ρ 3 = n) (h4 : s.ρ 4 = L) (h5 : s.ρ 5 = j0)
    (h8 : s.ρ 8 = 0) (h9 : s.ρ 9 = 0) (h10 : s.ρ 10 = 1)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hmB : n*(L+1) ≤ B)
    (hEB : (n+1)^(L+1) ≤ B) (hn : ((L+1 : ℕ) : ℤ) ≤ lim.word) (r0 : Set ℤ) (hr0 : s.r ⊆ r0) :
    IEnds lim P d (Stmt.for 16 (v 4 +' k 1) (smStmt h2q3nkuP3)) s.σ r0
      ((L+1)*((v 4 +' k 1).cost+80+7)+(v 4 +' k 1).cost+5)
      (fun σ' r' => ∃ t, h2q3nkuInv3 s n j0 ρf wf (L+1) t ∧ σ' = t.σ ∧ t.r ⊆ r') := by
  have hdest : ∀ a ∈ h2q3nkuP3, a.dest ≠ some 16 := by simp [h2q3nkuP3, Sm.dest]
  have cs := hc.sp
  refine h2q3nku_for_inv h2q3nkuE0 hB 16 (v 4 +' k 1) (L+1) h2q3nkuP3 s r0 hr0 hdest
    (h2q3nkuInv3 s n j0 ρf wf) 80 ?_ ?_ ?_ ?_ ?_ hn
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [smIter, Function.update_apply, h8, h9, h10]
    intro x _ _ _ _ _ h; simp [h]
  · intro j hj t ht
    exact h2q3nku_p3_step s t u n L j0 space ρf wf hc hρ hw h0 h3 h4 h5 j (by omega) ht
  · intro j hj t ht
    exact h2q3nku_p3_ok (lim := lim) (P := P) (d := d) (B := B) s t u n L j0 space ρf wf hc hρ hw
      h0 h3 h4 h5 j (by omega) ht hsp hspB hmB hEB
  · intro t; simp [h2q3nkuP3, smCost, Sm.cost, Cn.cost, Expr.cost]
  · intro j hj t ht
    obtain ⟨-, -, -, -, -, ao, -⟩ := ht
    have t4 : t.ρ 4 = L := by rw [ao 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h4]
    simp [slRok, slEv, t4]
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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the prelude, part 4 (the first option) and sequencing
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_seq {σ : State} {r : Set ℤ} {T1 T2 : ℕ} {s1 s2 : Stmt}
    {Q1 Q : State → Set ℤ → Prop} (h1 : IEnds lim P d s1 σ r T1 Q1)
    (h2 : ∀ σ' r', Q1 σ' r' → IEnds lim P d s2 σ' r' T2 Q) :
    IEnds lim P d (s1 ;; s2) σ r (T1+T2) Q :=
  IEnds.seq T1 h1 (fun σ' r' q => by simpa using h2 σ' r' q) (Nat.le_add_right _ _)

theorem h2q3nku_p4_run (s : SlSt) (out : ℕ) (h2 : s.ρ 2 = out) :
    (smRun h2q3nkuE0 h2q3nkuP4 s).ρ 11 = 1 ∧ (∀ x, x ≠ 11 → (smRun h2q3nkuE0 h2q3nkuP4 s).ρ x = s.ρ x) ∧
    (smRun h2q3nkuE0 h2q3nkuP4 s).μ =
      Function.update (Function.update s.μ out (-1)) (out+1) 0 ∧
    (smRun h2q3nkuE0 h2q3nkuP4 s).r = insert ((out+1 : ℕ) : ℤ) (insert (out : ℤ) s.r) := by
  simp [h2q3nkuP4, smRun, Sm.step_set', Sm.step_st_nku, Sm.step, slEv, h2,
    Function.update_apply]
  intro x h1 h2; exact absurd h2 h1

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the main chain as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_tb (X n L : ℕ) (hX : 1 ≤ X) :
    100 + (n*(1+30+7)+1+5 + ((L+1)*(1+1+1+80+7)+(1+1+1)+5 + (40 + (X*(1+(320*n+200)+7)+1+5+20)))) ≤
      1000*((X+1)*(n+1)*(L+2)+400) := by
  have h1 : X*n ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n]
  have h2 : X ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  have h3 : n ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  have h4 : L ≤ (X+1)*(n+1)*(L+2) := by nlinarith [Nat.zero_le (L), Nat.zero_le (X*n*L), Nat.zero_le X, Nat.zero_le n, Nat.zero_le (X*n), Nat.zero_le (n*L), Nat.zero_le (X*L)]
  nlinarith

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3nku_main_ends (hB : (B : ℤ) ≤ lim.word) (ps u c out n L j0 space m E : ℕ)
    (ρf wf : ℕ → ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hc : KCtx μ r0 u n L j0 space ρf wf)
    (hρ : ∀ e ≤ L, ρf e ≤ n) (hw : ∀ e ≤ L, wf e ≤ n)
    (hm : m = ∑ e ∈ Finset.range (L+1), wf e)
    (hE : E = ∑ e ∈ Finset.range (L+1), (if e < j0 then ρf e else 0) * (n+1)^e)
    (hcode : c < 5^n) (hd : d < lim.depth) (hscan : h2q3nkuScanAt lim P d ps n c m)
    (hBn : 5^(n+1)+5 ≤ B) (hmB : n*(L+1) ≤ B) (hEB : (n+1)^(L+1) ≤ B)
    (hsp : space ≤ lim.space) (hspB : lim.space ≤ B) (hsp2 : out + 2*(1+2^n) ≤ lim.space)
    (hW2 : 2^n ≤ B) (hn : (n : ℤ) ≤ lim.word) (hL : ((L+1 : ℕ) : ℤ) ≤ lim.word)
    (hn2 : ((2^n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3nkuMain ps) ⟨frame ([u, c, out].map (fun z : ℕ => (z : ℤ))), μ⟩ r0
      (1000*((2^n+1)*(n+1)*(L+2)+400))
      (fun σ' r' => σ'.loc 0 = (((h2q3nkuList n c m E).length : ℕ) : ℤ) ∧
        σ'.mem = h2q3nkuMem μ out (h2q3nkuFl n c m E (2^n)) ∧ r0 ⊆ r' ∧
        ∀ z < (h2q3nkuFl n c m E (2^n)).length, ((out+z : ℕ) : ℤ) ∈ r') := by
  have cs := hc.sp
  have hB5 : 5 ≤ B := by
    have := Nat.pow_le_pow_right (show 0 < 5 by norm_num) (show 1 ≤ n+1 by omega); simp at this; omega
  set s0 : SlSt := m3init [u, c, out] μ r0 with hs0
  have hσ0 : s0.σ = ⟨frame ([u, c, out].map (fun z : ℕ => (z : ℤ))), μ⟩ := m3init_σ _ _ _
  have s0ρ : ∀ x, s0.ρ x = [u, c, out].getD x 0 := fun x => rfl
  have hc0 : KCtx s0.μ s0.r u n L j0 space ρf wf := hc
  rw [← hσ0]
  unfold h2q3nkuMain
  suffices h : IEnds lim P d _ s0.σ r0
      (100 + ((n*((v 3).cost+30+7)+(v 3).cost+5) + (((L+1)*((v 4 +' k 1).cost+80+7)+(v 4 +' k 1).cost+5) +
        (40 + (((∑ j ∈ Finset.range (2^n), ((v 7).cost + (320*n+200) + 7)) + (v 7).cost + 5) + 20)))))
      (fun σ' r' => σ'.loc 0 = (((h2q3nkuList n c m E).length : ℕ) : ℤ) ∧
        σ'.mem = h2q3nkuMem μ out (h2q3nkuFl n c m E (2^n)) ∧ r0 ⊆ r' ∧
        ∀ z < (h2q3nkuFl n c m E (2^n)).length, ((out+z : ℕ) : ℤ) ∈ r') from
    h.mono (by
      simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      exact h2q3nku_tb (2^n) n L Nat.one_le_two_pow) (fun _ _ h => h)
  -- stage 1
  refine h2q3nku_seq (T1 := 100) ((smIEnds h2q3nkuE0 hB h2q3nkuP1 s0 r0 (Set.Subset.refl _)
    (h2q3nku_p1_ok h2q3nkuE0 s0 u n L j0 space ρf wf hc0 (by simp [s0ρ]) hsp hspB hB5)).mono
    (by simp [smCost, h2q3nkuP1, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨q0, q3, q4, q5, q6, q7, q8, q9, q10, qo, qm, qr⟩ :=
    h2q3nku_p1_run h2q3nkuE0 s0 u c out n L j0 space ρf wf hc0 (by simp [s0ρ])
  set s1 := smRun h2q3nkuE0 h2q3nkuP1 s0 with hs1
  -- stage 2
  refine h2q3nku_seq (h2q3nku_p2_loop hB s1 n q3 q6 q7 hBn hn r1 hr1) ?_
  rintro σ2 r2 ⟨t2, ⟨i6, i7, io, i17, im, ir⟩, rfl, hr2⟩
  have hc2 : KCtx t2.μ t2.r u n L j0 space ρf wf := by rw [im, ir, qm, qr]; exact hc0
  have u0 : t2.ρ 0 = u := by rw [io 0 (by omega) (by omega) (by omega), q0]
  have u3 : t2.ρ 3 = n := by rw [io 3 (by omega) (by omega) (by omega), q3]
  have u4 : t2.ρ 4 = L := by rw [io 4 (by omega) (by omega) (by omega), q4]
  have u5 : t2.ρ 5 = j0 := by rw [io 5 (by omega) (by omega) (by omega), q5]
  have u8 : t2.ρ 8 = 0 := by rw [io 8 (by omega) (by omega) (by omega), q8]
  have u9 : t2.ρ 9 = 0 := by rw [io 9 (by omega) (by omega) (by omega), q9]
  have u10 : t2.ρ 10 = 1 := by rw [io 10 (by omega) (by omega) (by omega), q10]
  have u1 : t2.ρ 1 = c := by
    rw [io 1 (by omega) (by omega) (by omega), qo 1 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]; simp [s0ρ]
  have u2 : t2.ρ 2 = out := by
    rw [io 2 (by omega) (by omega) (by omega), qo 2 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]; simp [s0ρ]
  -- stage 3
  refine h2q3nku_seq (h2q3nku_p3_loop hB t2 u n L j0 space ρf wf hc2 hρ hw u0 u3 u4 u5 u8 u9 u10
    hsp hspB hmB hEB hL r2 hr2) ?_
  rintro σ3 r3 ⟨t3, ⟨j8, j9, j10, j9', j16, jo, jm, jr⟩, rfl, hr3⟩
  have v1 : t3.ρ 1 = c := by rw [jo 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u1]
  have v2 : t3.ρ 2 = out := by rw [jo 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u2]
  have v3 : t3.ρ 3 = n := by rw [jo 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), u3]
  have v6 : t3.ρ 6 = 5^n := by rw [jo 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i6]
  have v7 : t3.ρ 7 = 2^n := by rw [jo 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i7]
  -- stage 4
  have hsp1 : out + 1 < lim.space := by have : 1 ≤ 2^n := Nat.one_le_two_pow; omega
  have hok4 : smOk h2q3nkuE0 lim P d B h2q3nkuP4 t3 := by
    simp only [h2q3nkuP4, smOk, Sm.ok, Sm.step, slRok, slEv, v2]
    and_intros <;> first | trivial | omega
  refine h2q3nku_seq (T1 := 40) ((smIEnds h2q3nkuE0 hB h2q3nkuP4 t3 r3 hr3 hok4).mono
    (by simp [smCost, h2q3nkuP4, Sm.cost, Expr.cost]) (fun σ r h => h)) ?_
  rintro σ4 r4 ⟨rfl, hr4⟩
  obtain ⟨p11, po, pm, pr⟩ := h2q3nku_p4_run t3 out v2
  set s4 := smRun h2q3nkuE0 h2q3nkuP4 t3 with hs4
  have t3μ : t3.μ = μ := by rw [jm, im, qm]; rfl
  have t3r : t3.r = r0 := by rw [jr, ir, qr]; rfl
  have hinit : h2q3nkuOutInv n c m E out μ r0 0 (h2q3nkuIter (h2q3nkuBst ps) 12 s4 0) := by
    simp only [h2q3nkuOutInv, h2q3nkuIter, h2q3nkuFl_zero, Function.update_apply, Nat.reduceEqDiff,
      reduceIte]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [po 1 (by omega), v1]
    · rw [po 2 (by omega), v2]
    · rw [po 3 (by omega), v3]
    · rw [po 6 (by omega), v6]
    · rw [po 7 (by omega), v7]
    · rw [po 8 (by omega), j8, hm]
    · rw [po 9 (by omega), j9, hE]
    · rw [p11]; rfl
    · trivial
    · rw [pm, t3μ]
      funext z
      simp only [h2q3nkuMem, Function.update_apply, List.length_cons, List.length_nil]
      by_cases h1 : z = out + 1
      · subst h1; simp
      · by_cases h2 : z = out
        · subst h2; simp
        · rw [if_neg h1, if_neg h2, if_neg (by omega)]
    · rw [pr, t3r]
      refine ⟨fun a ha => by simp [ha], fun z hz => ?_⟩
      simp only [List.length_cons, List.length_nil] at hz
      rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  -- stage 5
  have hfin := h2q3nku_out_iter ps n c m E out μ r0 s4 hinit (2^n) le_rfl
  refine h2q3nku_seq (h2q3nku_out_loop hB ps n c m E out μ r0 s4 r4 hr4 hinit hd hscan hBn hsp2 hspB
    hW2 hn2) ?_
  rintro σ5 r5 ⟨rfl, hr5⟩
  set sf := h2q3nkuIter (h2q3nkuBst ps) 12 s4 (2^n) with hsf
  obtain ⟨f1, f2, f3, f6, f7, f8, f9, f11, f12, fm, fr, fl⟩ := hfin
  -- stage 6
  refine (smIEnds h2q3nkuE0 hB h2q3nkuP6 sf r5 hr5 (by simp [h2q3nkuP6, smOk, Sm.ok, slRok])).mono
    (by simp [smCost, h2q3nkuP6, Sm.cost, Expr.cost]) ?_
  rintro σ' r' ⟨rfl, hr'⟩
  have hl2 := h2q3nkuFl_len2 n c m E
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h2q3nkuP6, smRun, Sm.step_set', slEv, SlSt.σ]
    omega
  · simpa [h2q3nkuP6, smRun, Sm.step_set', SlSt.σ] using fm
  · exact fr.trans hr'
  · intro z hz; exact hr' (by simpa [h2q3nkuP6, smRun, Sm.step_set'] using fl z hz)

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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the unit context as `KCtx`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3nku_ctx_get (U : UnitSpec) (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (catJ catL K tK tR : ℕ)
    (μ : ℕ → ℤ) (u : ℕ) (h : Seg μ u (h2Q3SCtxWords U A ρ catJ catL K tK tR)) :
    μ u = U.n ∧ μ (u+2) = U.L ∧ μ (u+3) = A.j ∧ (∀ d : Fin (U.L+1), μ (u+11+d.val) = ρ d) ∧
      (∀ d : Fin (U.L+1), μ (u+12+U.L+d.val) = A.w d) := by
  have hlen : (h2Q3SCtxWords U A ρ catJ catL K tK tR).length = 11 + 3*(U.L+1) := by
    simp [h2Q3SCtxWords]; ring
  refine ⟨?_, ?_, ?_, fun d => ?_, fun d => ?_⟩
  · have := h 0 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h 2 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h 3 (by omega)
    simpa [h2Q3SCtxWords] using this
  · have := h (11+d.val) (by have := d.2; omega)
    rw [← add_assoc] at this
    rw [this]
    have hd := d.2
    simp only [h2Q3SCtxWords, List.getElem_append, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn, List.getElem_ofFn]
    rw [dif_pos (by omega), dif_pos (by omega), dif_neg (by omega)]
    simp
  · have := h (12+U.L+d.val) (by have := d.2; omega)
    rw [show u+12+U.L+d.val = u+(12+U.L+d.val) by ring, this]
    have hd := d.2
    simp only [h2Q3SCtxWords, List.getElem_append, List.length_append, List.length_cons,
      List.length_nil, List.length_ofFn, List.getElem_ofFn]
    rw [dif_pos (by omega), dif_neg (by omega)]
    simp
    congr 1
    ext
    simp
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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the word bounds from `h2Q3SUnitWord`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nku_bern (n L : ℕ) : n*(L+1) + 1 ≤ (n+1)^(L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ]
    nlinarith [Nat.zero_le n, Nat.zero_le (n*L)]

theorem h2q3nku_uw (n L s : ℕ) (hs : n ≤ s) :
    (5^(n+1)+5 ≤ h2Q3SUnitWord s L) ∧ n*(L+1) ≤ h2Q3SUnitWord s L ∧
    (n+1)^(L+1) ≤ h2Q3SUnitWord s L ∧ 2^n ≤ h2Q3SUnitWord s L ∧ L+1 ≤ h2Q3SUnitWord s L ∧
    n ≤ h2Q3SUnitWord s L := by
  unfold h2Q3SUnitWord
  have ht : 1 ≤ 2^(14*s+10) := Nat.one_le_two_pow
  have hA : (n+1)^(L+1) ≤ (s+2)^(L+8) := by
    calc (n+1)^(L+1) ≤ (s+2)^(L+1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (s+2)^(L+8) := Nat.pow_le_pow_right (by omega) (by omega)
  have hA1 : 1 ≤ (s+2)^(L+8) := Nat.one_le_pow _ _ (by omega)
  have h5 : 5^(n+1) ≤ 2^(3*(n+1)) := by
    calc 5^(n+1) ≤ 8^(n+1) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2^(3*(n+1)) := by rw [pow_mul]; norm_num
  have h2 : 2^(3*(n+1)+1) ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5' : 5 ≤ 5^(n+1) := by
    calc 5 = 5^1 := by norm_num
      _ ≤ 5^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hb := h2q3nku_bern n L
  have hn2 : 2^n ≤ 2^(14*s+10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul : ∀ x, x ≤ 2^(14*s+10) → x ≤ (s+2)^(L+8) * 2^(14*s+10) := fun x hx => by
    calc x ≤ 2^(14*s+10) := hx
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  have hmul' : ∀ x, x ≤ (s+2)^(L+8) → x ≤ (s+2)^(L+8) * 2^(14*s+10) := fun x hx => by
    calc x ≤ (s+2)^(L+8) := hx
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hL : L+1 ≤ (s+2)^(L+8) := by
    have := Nat.lt_pow_self (show 1 < s+2 by omega) (n := L+8)
    omega
  refine ⟨hmul _ ?_, hmul' _ ?_, hmul' _ hA, hmul _ hn2, hmul' _ hL, hmul _ ?_⟩
  · have : 2^(3*(n+1)+1) = 2*2^(3*(n+1)) := by ring
    omega
  · calc n*(L+1) ≤ (n+1)^(L+1) := by omega
      _ ≤ _ := hA
  · have : n ≤ 2^n := Nat.lt_two_pow_self.le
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
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3nkuLib (A : H2Q3NKAddr) : Program := [h2q3nkuMain (A.kunit+1), h2q3nkuScanStmt]

theorem h2q3nku_spec (A : H2Q3NKAddr) (P : Program) (base : ℕ) (h : A.kunit = base)
    (hI : Installed P base (h2q3nkuLib A)) : H2Q3NKunitSpec 101000 A P := by
  intro lim d U Ac ρ p ω μ r u top out sites hctx hbnd hω htop hsites hsp hstd hd hword
  have hp0 : P[A.kunit]? = some (h2q3nkuMain (A.kunit+1)) := by
    have := hI 0 (by simp [h2q3nkuLib]); simpa [h2q3nkuLib, h] using this
  have hp1 : P[A.kunit+1]? = some h2q3nkuScanStmt := by
    have := hI 1 (by simp [h2q3nkuLib]); simpa [h2q3nkuLib, h] using this
  unfold H2Q3SCtxAt H2Q3SCtxRaw at hctx
  obtain ⟨catJ, catL, hSeg, hIn, -⟩ := hctx
  obtain ⟨cn, cL, cj, crho, cw⟩ := h2q3nku_ctx_get U Ac ρ catJ catL _ _ _ μ u hSeg
  have hspace : u + 11 + 3*(U.L+1) ≤ lim.space := by
    have := hIn.2.1; unfold h2Q3SCtxW at this; omega
  let ρf : ℕ → ℕ := fun e => if h : e < U.L+1 then ρ ⟨e, h⟩ else 0
  let wf : ℕ → ℕ := fun e => if h : e < U.L+1 then Ac.w ⟨e, h⟩ else 0
  have hKC : KCtx μ r u U.n U.L Ac.j lim.space ρf wf :=
    { n_ := cn, L_ := cL, j_ := cj
      rho := fun e he => by
        simp only [ρf, dif_pos (show e < U.L+1 by omega)]; exact crho ⟨e, by omega⟩
      w := fun e he => by
        simp only [wf, dif_pos (show e < U.L+1 by omega)]; exact cw ⟨e, by omega⟩
      live := fun z hz => by
        have := hIn.2.2 (z : ℤ) (by positivity) (by unfold h2Q3SCtxW; exact_mod_cast hz)
        simpa using this
      sp := hspace }
  have hρ : ∀ e ≤ U.L, ρf e ≤ U.n := fun e he => by
    simp only [ρf, dif_pos (show e < U.L+1 by omega)]; exact (hbnd ⟨e, by omega⟩).1
  have hw : ∀ e ≤ U.L, wf e ≤ U.n := fun e he => by
    simp only [wf, dif_pos (show e < U.L+1 by omega)]; exact (hbnd ⟨e, by omega⟩).2
  have hm : (∑ d : Fin (U.L+1), Ac.w d) = ∑ e ∈ Finset.range (U.L+1), wf e := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ => by simp only [wf, dif_pos d.2]
  have hE : (∑ d : Fin (U.L+1), (if d.val < Ac.j then ρ d else 0) * (U.n+1)^d.val) =
      ∑ e ∈ Finset.range (U.L+1), (if e < Ac.j then ρf e else 0) * (U.n+1)^e := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun d _ => by simp only [ρf, dif_pos d.2]
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := h2q3nku_uw U.n U.L sites hsites
  have hw100 : 100 ≤ lim.word := hstd.const_le
  have hW : h2Q3SUnitWord sites U.L ≤ lim.word.toNat := by omega
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := by omega
  have hspB : lim.space ≤ lim.word.toNat := by have := hstd.space_le; omega
  set m := ∑ d : Fin (U.L+1), Ac.w d with hmdef
  set E := ∑ d : Fin (U.L+1), (if d.val < Ac.j then ρ d else 0) * (U.n+1)^d.val with hEdef
  have hc := h2q3m5_code_lt ω
  set c := h2Q3WordCode ω with hcdef
  have hscan : h2q3nkuScanAt lim P d (A.kunit+1) U.n c m := by
    intro M hM μ' r'
    exact h2q3nku_scan_imeets (d := d+1) (B := lim.word.toNat) hB hp1 U.n c m M μ' r' hc hM
      (by omega) (by omega)
  have hsp' : out + 2*(1+2^U.n) ≤ lim.space := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hsites; omega
  have hmain := h2q3nku_main_ends (d := d) (B := lim.word.toNat) hB (A.kunit+1) u c out U.n U.L
    Ac.j lim.space m E ρf wf μ r hKC hρ hw hm hE.symm.symm hc (by omega) hscan
    (by omega) (by omega) (by omega) (by omega) hspB hsp' (by omega) (by omega) (by omega)
    (by omega)
  have hA : 4 ≤ (2^U.n+1)*(U.n+1)*(U.L+2) := by
    have h1 : 2 ≤ 2^U.n+1 := by have : 1 ≤ 2^U.n := Nat.one_le_two_pow; omega
    calc 4 = 2*1*2 := by norm_num
      _ ≤ (2^U.n+1)*(U.n+1)*(U.L+2) := Nat.mul_le_mul (Nat.mul_le_mul h1 (by omega)) (by omega)
  refine IMeets.of_body hp0 (hmain.mono (by nlinarith) ?_)
  rintro σ' r' ⟨h0, hμ, hr, hlive⟩
  have hl2 := h2q3nkuFl_len2 U.n c m E
  have hmem := h2q3nku_mem Ac ρ p ω hω hbnd m E hmdef hEdef
  refine ⟨h2q3nkuList U.n c m E, h0, h2q3nku_length U.n c m E, h2q3nku_nodup U.n c m E, hmem,
    h2q3nku_list_len2 U.n c m E, ?_, hr, ?_, ?_⟩
  · intro z hz
    rw [hμ]
    simp only [h2q3nkuMem]
    rw [if_neg]
    rw [hl2] at *
    simp only [Outside] at hz
    omega
  · intro i hi0 hi1
    have := hlive i.toNat (by rw [hl2]; omega)
    have e : ((out + i.toNat : ℕ) : ℤ) = (out : ℤ) + i := by omega
    rw [e] at this; exact this
  · rw [h2q3nkuFl_flatten, hμ]
    exact h2q3nkuMem_seg _ _ _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K1 `kunit` (h2q3nku_): the part
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

theorem h2q3nkey_k1_kunit_done : stub_pi% @h2q3nkey_k1_kunit.stmt :=
  ⟨101000, ⟨⟨h2q3nkuLib, 2, fun _ => rfl, fun _ => 0,
    fun A P base h hI _ => h2q3nku_spec A P base (by simpa using h 0) hI⟩⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the pure product facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nkr_prod_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2Q3NProd [] (l :: ls) = l.flatMap fun it => (h2Q3NProd [] ls).map fun rest => it ++ rest := by
  simp [h2Q3NProd]

theorem h2q3nkr_prod_length : ∀ ls : List (List (List ℤ)),
    (h2Q3NProd [] ls).length = (ls.map List.length).prod
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
    rw [h2q3nkr_prod_cons, List.length_flatMap]
    simp only [List.length_map, h2q3nkr_prod_length ls, List.map_const', List.sum_replicate,
      smul_eq_mul, List.map_cons, List.prod_cons]

theorem h2q3nkr_prod_mem : ∀ (ls : List (List (List ℤ))) (kw : List ℤ),
    kw ∈ h2Q3NProd [] ls ↔ ∃ ws : List (List ℤ), List.Forall₂ (fun w l => w ∈ l) ws ls ∧
      kw = ws.flatten
  | [], kw => by
    simp [h2Q3NProd]
  | l :: ls, kw => by
    rw [h2q3nkr_prod_cons]
    simp only [List.mem_flatMap, List.mem_map, h2q3nkr_prod_mem ls]
    constructor
    · rintro ⟨it, hit, rest, ⟨ws, hws, rfl⟩, rfl⟩
      exact ⟨it :: ws, List.Forall₂.cons hit hws, by simp⟩
    · rintro ⟨ws, hws, rfl⟩
      cases hws with
      | cons h1 h2 => exact ⟨_, h1, _, ⟨_, h2, rfl⟩, by simp⟩

theorem h2q3nkr_prod_nodup : ∀ ls : List (List (List ℤ)), (∀ l ∈ ls, l.Nodup) →
    (∀ l ∈ ls, ∀ it ∈ l, it.length = 2) → (h2Q3NProd [] ls).Nodup
  | [], _, _ => by simp [h2Q3NProd]
  | l :: ls, hn, hw => by
    rw [h2q3nkr_prod_cons, List.nodup_flatMap]
    have ih := h2q3nkr_prod_nodup ls (fun l' h => hn l' (by simp [h])) (fun l' h => hw l' (by simp [h]))
    refine ⟨fun it hit => ?_, ?_⟩
    · exact ih.map (fun a b h => List.append_cancel_left h)
    · have hl := hn l (by simp)
      refine hl.imp_of_mem (fun {a b} ha hb hab => ?_)
      show List.Disjoint _ _
      rw [List.disjoint_left]
      intro z hz hz'
      simp only [List.mem_map] at hz hz'
      obtain ⟨r1, -, rfl⟩ := hz
      obtain ⟨r2, -, h2⟩ := hz'
      have la := hw l (by simp) a ha
      have lb := hw l (by simp) b hb
      have := List.append_inj h2 (by omega)
      exact hab this.1.symm

/-- Items of `Fin`-indexed lists. -/
theorem h2q3nkr_prod_mem_fin {F : ℕ} (items : Fin F → List (List ℤ)) (kw : List ℤ) :
    kw ∈ h2Q3NProd [] (List.ofFn items) ↔
      ∃ kws : Fin F → List ℤ, (∀ f, kws f ∈ items f) ∧ kw = (List.finRange F).flatMap kws := by
  rw [h2q3nkr_prod_mem]
  constructor
  · rintro ⟨ws, hws, rfl⟩
    have hlen : ws.length = F := by simpa using hws.length_eq
    refine ⟨fun f => ws[f.val]'(by omega), fun f => ?_, ?_⟩
    · have := List.forall₂_iff_get.1 hws
      obtain ⟨-, h⟩ := this
      have := h f.val (by omega) (by simp)
      simpa using this
    · have : (List.finRange F).map (fun f : Fin F => ws[f.val]'(by omega)) = ws := by
        apply List.ext_getElem <;> simp [hlen]
      rw [List.flatMap_def, this]
  · rintro ⟨kws, hk, rfl⟩
    refine ⟨List.ofFn kws, ?_, ?_⟩
    · rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i h1 h2 => ?_⟩
      simpa using hk ⟨i, by simpa using h1⟩
    · rw [List.ofFn_eq_map, List.flatMap_def]

/-- A duplicate-free list of the key words of a group has the key count as length. -/
theorem h2q3nkr_kcnt_eq {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n) (t : ℕ)
    (kl : List (List ℤ)) (hnd : kl.Nodup)
    (hmem : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)),
      (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    kl.length = h2Q3NKCnt o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) := by
  unfold h2Q3NKCnt
  have : h2Q3NKSet o (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) = {kw | kw ∈ kl} := by
    rw [h2q3nkk_kset_eq o τ c hv p ω t]
    ext kw
    rw [Set.mem_setOf_eq, hmem]
    constructor
    · rintro ⟨k, rfl⟩
      refine ⟨fun f => (k f).map Subtype.val, fun f κ h => ?_, rfl⟩
      rcases hkf : k f with _ | ⟨κ', hκ'⟩
      · simp [hkf] at h
      · simp only [hkf, Option.map_some, Option.some.injEq] at h
        subst h; exact hκ'
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨k', hk'⟩ := h2q3nkk_toKT o τ c p ω k hk
      exact ⟨k', hk'⟩
  rw [this]
  have h2 : {kw | kw ∈ kl} = ((kl.toFinset : Finset (List ℤ)) : Set (List ℤ)) := by
    ext; simp
  rw [h2, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 keys K2 `krec` (h2q3nkr_): the procedure and its prelude

Frame `[r₃, g, grp, s, ws, kp]` = registers `0..5`. Registers: `6 r₀`, `7 gdT`, `8 F`, `9 L`,
`10 NC`, `12 w = 2F+3`, `13 a` (descriptor address), `14 τ`, `15 code`, `16 pol`, `17 entTab`,
`18 ent`, `19 L+1`, `20 u` (unit context), `21 tab` (item table), `22 out` (running end of the
option lists), `23` call junk, `24 f`, `25 ωc`, `26 len`, `27 j`, `28` copy, `29 kp'`, `30 rows`,
`31 tag`, `32 record address`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3nkrPA : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 7 (v 0 +' k 3), .ld 8 (v 1 +' k 1), .ld 9 (v 1 +' k 2),
   .ld 10 (v 1 +' k 4), .set 12 ((v 8 +' v 8) +' k 3), .set 13 (v 7 +' (v 3 *' v 12)),
   .ld 14 (v 13), .ld 15 (v 13 +' k 1)]

def h2q3nkrPB : List Sm :=
  [.ld 16 (v 6 +' k 5), .ld 17 (v 16 +' k 2), .ld 18 ((v 17 +' (v 14 *' v 10)) +' v 15),
   .set 19 (v 9 +' k 1), .set 20 (v 4 +' (v 8 *' v 19)),
   .set 21 ((v 20 +' k 11) +' (k 3 *' v 19)), .set 22 (v 21 +' (v 8 +' v 8))]

/-- Reads of the prelude as plain facts. -/
def KRLd (μ : ℕ → ℤ) (r : Set ℤ) (space a v : ℕ) : Prop :=
  μ a = (v : ℤ) ∧ ((a : ℕ) : ℤ) ∈ r ∧ a < space

structure KRRd (μ : ℕ → ℤ) (r : Set ℤ) (space r3 g s r0 gdT F L NC τ code pol entTab ent : ℕ) :
    Prop where
  h1 : KRLd μ r space (r3+1) r0
  h2 : KRLd μ r space (r3+3) gdT
  h3 : KRLd μ r space (g+1) F
  h4 : KRLd μ r space (g+2) L
  h5 : KRLd μ r space (g+4) NC
  h6 : KRLd μ r space (gdT+s*(F+F+3)) τ
  h7 : KRLd μ r space (gdT+s*(F+F+3)+1) code
  h8 : KRLd μ r space (r0+5) pol
  h9 : KRLd μ r space (pol+2) entTab
  h10 : KRLd μ r space (entTab+τ*NC+code) ent

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem h2q3nkr_pa_ok (s : SlSt) (r3 g sn r0 gdT F L NC τ code pol entTab ent : ℕ)
    (hr : s.ρ 0 = r3) (hg : s.ρ 1 = g) (hs : s.ρ 3 = sn)
    (hd : KRRd s.μ s.r lim.space r3 g sn r0 gdT F L NC τ code pol entTab ent)
    (hB : lim.space ≤ B) (hB5 : 5 ≤ B) (hmul : sn*(F+F+3) + gdT ≤ lim.space) (hFB : F+F+3 ≤ B) :
    smOk E lim P d B h2q3nkrPA s := by
  obtain ⟨⟨m1, l1, p1⟩, ⟨m2, l2, p2⟩, ⟨m3, l3, p3⟩, ⟨m4, l4, p4⟩, ⟨m5, l5, p5⟩, ⟨m6, l6, p6⟩,
    ⟨m7, l7, p7⟩, -⟩ := hd
  simp only [h2q3nkrPA, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, hr, hg, hs,
    Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, m1, m2, m3, m4, m5,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkr_pa_run (s : SlSt) (r3 g sn r0 gdT F L NC τ code : ℕ)
    (hr : s.ρ 0 = r3) (hg : s.ρ 1 = g) (hs : s.ρ 3 = sn)
    (m1 : s.μ (r3+1) = r0) (m2 : s.μ (r3+3) = gdT) (m3 : s.μ (g+1) = F) (m4 : s.μ (g+2) = L)
    (m5 : s.μ (g+4) = NC) (m6 : s.μ (gdT+sn*(F+F+3)) = τ) (m7 : s.μ (gdT+sn*(F+F+3)+1) = code) :
    let t := smRun E h2q3nkrPA s
    t.ρ 6 = r0 ∧ t.ρ 7 = gdT ∧ t.ρ 8 = F ∧ t.ρ 9 = L ∧ t.ρ 10 = NC ∧ t.ρ 12 = F+F+3 ∧
      t.ρ 13 = gdT+sn*(F+F+3) ∧ t.ρ 14 = τ ∧ t.ρ 15 = code ∧
      (∀ x, x ≠ 6 → x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 →
        t.ρ x = s.ρ x) ∧ t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkrPA, smRun, Sm.step_ld', Sm.step_set', slEv, hr, hg, hs, m1, m2, m3, m4, m5, m6,
    m7, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h6 h7 h8 h9 h10 h12 h13 h14 h15
  simp [h6, h7, h8, h9, h10, h12, h13, h14, h15]

theorem h2q3nkr_pb_ok (s : SlSt) (r3 g sn r0 gdT F L NC τ code pol entTab ent ws : ℕ)
    (hd : KRRd s.μ s.r lim.space r3 g sn r0 gdT F L NC τ code pol entTab ent)
    (h4 : s.ρ 4 = ws) (h6 : s.ρ 6 = r0) (h8 : s.ρ 8 = F) (h9 : s.ρ 9 = L) (h10 : s.ρ 10 = NC)
    (h14 : s.ρ 14 = τ) (h15 : s.ρ 15 = code) (hB : lim.space ≤ B) (hB5 : 5 ≤ B)
    (hend : ws + F*(L+1) + 11 + 3*(L+1) + (F+F) ≤ B) :
    smOk E lim P d B h2q3nkrPB s := by
  obtain ⟨-, -, -, -, -, -, -, ⟨m8, l8, p8⟩, ⟨m9, l9, p9⟩, ⟨m10, l10, p10⟩⟩ := hd
  simp only [h2q3nkrPB, smOk, Sm.ok, Sm.step_ld', Sm.step_set', slRok, slEv, h4, h6, h8, h9, h10,
    h14, h15, Function.update_apply, Nat.reduceEqDiff, reduceIte, and_true, add_zero, m8, m9, m10,
    Int.toNat_natCast] at *
  and_intros <;> first | trivial | omega | assumption

theorem h2q3nkr_pb_run (s : SlSt) (r0 F L NC τ code pol entTab ent ws : ℕ)
    (h4 : s.ρ 4 = ws) (h6 : s.ρ 6 = r0) (h8 : s.ρ 8 = F) (h9 : s.ρ 9 = L) (h10 : s.ρ 10 = NC)
    (h14 : s.ρ 14 = τ) (h15 : s.ρ 15 = code)
    (m8 : s.μ (r0+5) = pol) (m9 : s.μ (pol+2) = entTab) (m10 : s.μ (entTab+τ*NC+code) = ent) :
    let t := smRun E h2q3nkrPB s
    t.ρ 16 = pol ∧ t.ρ 17 = entTab ∧ t.ρ 18 = ent ∧ t.ρ 19 = L+1 ∧ t.ρ 20 = ws+F*(L+1) ∧
      t.ρ 21 = ws+F*(L+1)+11+3*(L+1) ∧ t.ρ 22 = ws+F*(L+1)+11+3*(L+1)+(F+F) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → t.ρ x = s.ρ x) ∧
      t.μ = s.μ ∧ t.r = s.r := by
  simp only [h2q3nkrPB, smRun, Sm.step_ld', Sm.step_set', slEv, h4, h6, h8, h9, h10, h14, h15, m8, m9,
    m10, Function.update_apply, Nat.reduceEqDiff, reduceIte, Int.toNat_natCast]
  and_intros <;> try simp
  intro x h16 h17 h18 h19 h20 h21 h22
  simp [h16, h17, h18, h19, h20, h21, h22]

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
# H2 / Q3 keys K2 `krec` (h2q3nkr_): calls with a relational contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}


/-- A call whose result is a natural number: the result register keeps it. -/
theorem h2q3nkr_call_nat (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R)
    (hnn : ∀ ret μ' r', R ret μ' r' → 0 ≤ ret) :
    IEnds lim P d (.call p args x) s.σ r0 ((args.map Expr.cost).sum+2+T') fun σ' r' =>
      ∃ ret μ', R ret μ' r' ∧
        σ' = (⟨Function.update s.ρ x ret.toNat, μ', r'⟩ : SlSt).σ := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
    hp (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).1) ?_
    (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).2.2) hd le_rfl ?_
  · rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := r0) hσ hB e (hargs e he)).2.1
  · intro ret μ' r' hR
    refine ⟨ret, μ', hR, ?_⟩
    have h0 := hnn ret μ' r' hR
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    simp only [Int.toNat_natCast]
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact update_σ_loc s x n

/-- A call whose result is discarded: the result register is cleared. -/
theorem h2q3nkr_call_zero (hB : (B : ℤ) ≤ lim.word) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt)
    (r0 : Set ℤ) (hargs : ∀ e ∈ args, slRok s.ρ B e) (hd : d < lim.depth) {T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) ((args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r0 T' R) :
    IEnds lim P d (.call p args x ;; .set x (k 0)) s.σ r0
      ((args.map Expr.cost).sum+2+T'+2) fun σ' r' =>
      ∃ ret μ', R ret μ' r' ∧ σ' = (⟨Function.update s.ρ x 0, μ', r'⟩ : SlSt).σ := by
  have hσ : ∀ y, s.σ.loc y = (s.ρ y : ℤ) := fun y => rfl
  have hw : (0 : ℤ) ≤ lim.word := le_trans (by positivity) hB
  refine IEnds.seq ((args.map Expr.cost).sum+2+T') (Q₁ := fun σ' r' => ∃ ret μ', R ret μ' r' ∧
      σ' = ⟨Function.update s.σ.loc x ret, μ'⟩) ?_ ?_ (by omega)
  · refine IEnds.call (args := args) (vals := (args.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ)))
      hp (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).1) ?_
      (fun e he => (slEsr (r := r0) hσ hB e (hargs e he)).2.2) hd le_rfl
      (fun ret μ' r' hR => ⟨ret, μ', hR, rfl⟩)
    rw [List.map_map]
    refine List.map_congr_left fun e he => ?_
    simp only [Function.comp]
    exact (slEsr (r := r0) hσ hB e (hargs e he)).2.1
  · rintro σ' r' ⟨ret, μ', hR, rfl⟩
    have h0 : ESR lim (⟨Function.update s.σ.loc x ret, μ'⟩ : State) r' (k 0) 0 := by
      simpa using ESR.const (lim := lim) (σ := (⟨Function.update s.σ.loc x ret, μ'⟩ : State))
        (r := r') (n := 0) (by simpa using hw)
    refine IEnds.set h0.1 h0.2.2 (by simp [Expr.cost]) ?_
    rw [h0.2.1]
    refine ⟨ret, μ', hR, ?_⟩
    simp only [Function.update_idem, SlSt.σ, State.mk.injEq, and_true]
    have := update_σ_loc s x 0
    simp only [Nat.cast_zero] at this
    exact this

/-- A counting loop with an invariant on register states; the body keeps the counter. -/
theorem h2q3nkr_for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (s0 : SlSt) (r0 : Set ℤ) (hr0 : s0.r ⊆ r0) (Inv Inv' : ℕ → SlSt → Prop) (b : ℕ → ℕ)
    (hstart : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hcnt : ∀ j t, Inv j t → t.ρ i = j)
    (hround : ∀ j < n, ∀ t, Inv j t → ∀ r1, t.r ⊆ r1 →
      IEnds lim P d body t.σ r1 (b j) fun σ' r' =>
        ∃ t', Inv' j t' ∧ t'.ρ i = j ∧ σ' = t'.σ ∧ t'.r ⊆ r')
    (hstep : ∀ j t, Inv' j t → t.ρ i = j → Inv (j+1) { t with ρ := Function.update t.ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ t, Inv j t → slRok t.ρ B hi ∧ slEv t.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for i hi body) s0.σ r0
      ((∑ j ∈ Finset.range n, (hi.cost+b j+7))+hi.cost+5) fun σ' r' =>
        ∃ t, Inv n t ∧ σ' = t.σ ∧ t.r ⊆ r' := by
  refine IEnds.forVar (fun j σ r => ∃ t, Inv j t ∧ σ = t.σ ∧ t.r ⊆ r) n b ?_ ?_ ?_ ?_ hn le_rfl
  · refine ⟨_, hstart, ?_, hr0⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨t, hI, rfl, hr⟩
    refine (hround j hj t hI r hr).mono le_rfl ?_
    rintro σ' r' ⟨t', hI', hc', rfl, hr'⟩
    refine ⟨by simp [SlSt.σ, hc'], _, hstep j t' hI' hc', ?_, hr'⟩
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc t' i (j+1))
  · rintro σ r _ ⟨t, hI, rfl, hr⟩
    exact ⟨t, hI, rfl, hr⟩
  · rintro j σ r hj hc ⟨t, hI, rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := t.σ) (fun x => rfl) hB hi (hhi j hj t hI).1
    rw [(hhi j hj t hI).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩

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
# `h2Q3N_selChar`, unit level: a key of a prefix is realized by a unit word
-/

namespace APSPResearch.Mix

open APSP.PriceCertificate
open scoped BigOperators
open Classical

noncomputable section

namespace UnitSpec

theorem h2q3nsm_shell_disj (U : UnitSpec) {q : Word U.n} {fp : Hist U.n}
    (h : U.fullPath q = some fp) {a b : Fin (U.L+1)} (hne : a ≠ b) :
    Disjoint (U.shell q a) (U.shell q b) := by
  have key : ∀ a b : Fin (U.L+1), a.val < b.val → Disjoint (U.shell q a) (U.shell q b) := by
    intro a b hab
    exact Finset.disjoint_of_subset_left (U.shell_sub_level h a (t := a.val+1) (by omega)
      (by omega)) (U.shell_disj_level h b (t := a.val+1) (by omega)).symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact key _ _ hlt
  · exact (key _ _ hlt).symm

end UnitSpec

/-- The resolved private sites of an incidence are the sum of its profile. -/
theorem h2q3nsm_resolved_priv (U : UnitSpec) (ρ : Fin (U.L+1) → ℕ) {q b : Word U.n}
    (h : U.Inc ρ q b) : resolvedIn (privSet q) b = ∑ d, ρ d := by
  obtain ⟨-, hfull, -, hprof⟩ := h
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hfull
  obtain ⟨hmem, -⟩ := U.fullPath_spec hfp
  have h0 : histLevel U.L fp 0 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [U.histLevel_card' U.L le_rfl fp hmem 0 (Nat.zero_le _), U.hzero]
  have key := U.card_eq_sum_shell hfp (fun i => q i = none ∧ b i ≠ none) 0 (Nat.zero_le _)
    (by
      intro i hi
      refine ⟨by simpa [privSet] using hi.1, ?_⟩
      rw [h0]; simp)
  have e1 : resolvedIn (privSet q) b = (Finset.univ.filter (fun i => q i = none ∧ b i ≠ none)).card := by
    unfold resolvedIn privSet
    rw [Finset.filter_filter]
  rw [e1, key]
  apply Finset.sum_congr rfl
  intro d _
  have e2 : (U.shell q d).filter (fun i => q i = none ∧ b i ≠ none) =
      (U.shell q d).filter (fun i => b i ≠ none) := by
    apply Finset.filter_congr
    intro i hi
    have := U.shell_sub_priv hfp d hi
    simp only [privSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    simp [this]
  rw [e2, ← hprof]
  rfl

namespace UnitAct

variable {U : UnitSpec} (A : UnitAct U)

/-- A key of a prefix (incidence key with the fitting shape) is the raw key of an incidence. -/
theorem h2q3nsm_realize (ρ : Fin (U.L+1) → ℕ) (hρ : ∀ d, ρ d ≤ U.shellSize d)
    {q : Word U.n} {p : A.Pre} (hp : A.prefixIdx q = some p) {ω : Word U.n} {κ : RawKey U}
    (hf : A.KeyFits ρ p ω κ) (hi : A.KeyInc ρ p q κ) :
    ∃ b : Word U.n, U.Inc ρ q b ∧ A.rawKey p b = κ := by
  obtain ⟨fp, hfp⟩ := A.prefix_fullPath hp
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  have hq := hi.1
  have hS : ∀ d : Fin (U.L+1), ∃ S : Finset (Fin U.n),
      d.val < A.j → S ⊆ U.shell q d ∧ S.card = ρ d := by
    intro d
    by_cases hd : d.val < A.j
    · obtain ⟨S, hS1, hS2⟩ := Finset.exists_subset_card_eq
        (show ρ d ≤ (U.shell q d).card by rw [U.shell_card' hq hfp]; exact hρ d)
      exact ⟨S, fun _ => ⟨hS1, hS2⟩⟩
    · exact ⟨∅, fun h => (hd h).elim⟩
  choose S hS using hS
  let b : Word U.n := fun i =>
    if i ∈ A.erased p then
      (if ∃ d : Fin (U.L+1), d.val < A.j ∧ i ∈ S d then some (false, false) else none)
    else κ.1 i
  have hshellsub : ∀ d : Fin (U.L+1), d.val < A.j → U.shell q d ⊆ A.erased p := by
    intro d hd
    rw [A.erased_eq hp hfp]
    exact U.shell_sub_level hfp d hd A.hj
  have hres : ∀ d : Fin (U.L+1), d.val < A.j → resolvedIn (U.shell q d) b = ρ d := by
    intro d hd
    unfold resolvedIn
    have : (U.shell q d).filter (fun i => b i ≠ none) = S d := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi1, hi2⟩
        have he := hshellsub d hd hi1
        simp only [b, he, ↓reduceIte] at hi2
        by_cases hex : ∃ d' : Fin (U.L+1), d'.val < A.j ∧ i ∈ S d'
        · obtain ⟨d', hd'j, hd'⟩ := hex
          by_cases hdd : d' = d
          · subst hdd; exact hd'
          · exact absurd hi1 (Finset.disjoint_left.mp
              (U.h2q3nsm_shell_disj hfp hdd) ((hS d' hd'j).1 hd'))
        · simp [hex] at hi2
      · intro hi1
        have := (hS d hd).1 hi1
        refine ⟨this, ?_⟩
        have he := hshellsub d hd this
        simp only [b, he, ↓reduceIte]
        rw [if_pos ⟨d, hd, hi1⟩]
        simp
    rw [this]; exact (hS d hd).2
  have hraw : A.rawKey p b = κ := by
    apply Prod.ext
    · funext i
      rw [A.rawKey_fst]
      by_cases he : i ∈ A.erased p
      · rw [if_pos he]; exact (hi.2.2.2.1 i he).symm
      · rw [if_neg he]; simp only [b, he, ↓reduceIte]
    · funext d
      apply Fin.ext
      by_cases hd : d.val < A.j
      · simp only [rawKey, hd, ↓reduceIte]
        rw [A.pshell_eq hp hfp d hd, hres d hd]
        exact (hi.2.2.2.2.1 d hd).symm
      · simp only [rawKey, hd, ↓reduceIte]
        have := hf.2.2.2.2 d (by omega)
        rw [this]
  exact ⟨b, (A.keyInc_iff ρ hp b).mp (hraw ▸ hi), hraw⟩

end UnitAct
end
end APSPResearch.Mix

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners library `prod` (h2q3nlk_): the list math of the product rows

`h2Q3NProd hdr ls` is `hdr`-prefixed rows; row `k` of `ls` (all rows) is
`h2q3nlkRow ls k`, whose cell `f·iw+w` is word `w` of item `(k / Rs(ls.drop (f+1))) % len` of unit `f`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The number of rows. -/
def h2q3nlkRs (ls : List (List (List ℤ))) : ℕ := (ls.map List.length).prod

/-- Row `k` without the header. -/
def h2q3nlkRow : List (List (List ℤ)) → ℕ → List ℤ
  | [], _ => []
  | l :: ls, k => l.getD (k / h2q3nlkRs ls) [] ++ h2q3nlkRow ls (k % h2q3nlkRs ls)

theorem h2q3nlk_rs_cons (l : List (List ℤ)) (ls : List (List (List ℤ))) :
    h2q3nlkRs (l :: ls) = l.length * h2q3nlkRs ls := by simp [h2q3nlkRs]

theorem h2q3nlk_prod_hdr (hdr : List ℤ) : ∀ ls : List (List (List ℤ)),
    h2Q3NProd hdr ls = (h2Q3NProd [] ls).map (hdr ++ ·)
  | [] => by simp [h2Q3NProd]
  | l :: ls => by
      simp only [h2Q3NProd, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def,
        List.nil_append]
      refine List.flatMap_congr fun it _ => ?_
      refine List.map_congr_left fun rest _ => ?_
      simp

theorem h2q3nlk_flatMap_len {α β : Type} (l : List α) (g : α → List β) (n : ℕ)
    (h : ∀ a, (g a).length = n) : (l.flatMap g).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, h, ih, Nat.succ_mul]; omega

theorem h2q3nlk_flatMap_get {α β : Type} (g : α → List β) (n : ℕ) (hn : 0 < n)
    (h : ∀ a, (g a).length = n) : ∀ (l : List α) (k : ℕ) (hk : k / n < l.length),
    (l.flatMap g)[k]? = (g l[k / n])[k % n]? := by
  intro l
  induction l with
  | nil => intro k hk; simp at hk
  | cons a l ih =>
    intro k hk
    by_cases hkn : k < n
    · have : k / n = 0 := Nat.div_eq_of_lt hkn
      simp only [List.flatMap_cons, this, List.getElem_cons_zero, Nat.mod_eq_of_lt hkn]
      rw [List.getElem?_append_left (by rw [h]; exact hkn)]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + n := ⟨k - n, by omega⟩
      have h1 : (m + n) / n = m / n + 1 := Nat.add_div_right _ hn
      have h2 : (m + n) % n = m % n := Nat.add_mod_right _ _
      simp only [List.flatMap_cons]
      rw [List.getElem?_append_right (by rw [h]; omega), h, Nat.add_sub_cancel]
      have hk' : m / n < l.length := by simp only [h1, List.length_cons] at hk; omega
      rw [ih m hk']
      simp [h1, h2]

theorem h2q3nlk_prod_len : ∀ ls : List (List (List ℤ)), (h2Q3NProd [] ls).length = h2q3nlkRs ls
  | [] => by simp [h2Q3NProd, h2q3nlkRs]
  | l :: ls => by
      simp only [h2Q3NProd, List.nil_append]
      rw [h2q3nlk_flatMap_len _ _ (h2q3nlkRs ls) (fun a => by
        simp [h2q3nlk_prod_len ls]), h2q3nlk_rs_cons]

theorem h2q3nlk_prod_get : ∀ (ls : List (List (List ℤ))) (k : ℕ), k < h2q3nlkRs ls →
    (h2Q3NProd [] ls)[k]? = some (h2q3nlkRow ls k)
  | [], k, hk => by
      simp [h2q3nlkRs] at hk
      subst hk; simp [h2Q3NProd, h2q3nlkRow]
  | l :: ls, k, hk => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      simp only [h2Q3NProd, List.nil_append]
      rw [h2q3nlk_flatMap_get _ (h2q3nlkRs ls) hn (fun a => by simp [h2q3nlk_prod_len ls]) l k hd]
      simp only [List.getElem?_map]
      rw [h2q3nlk_prod_get ls (k % h2q3nlkRs ls) (Nat.mod_lt _ hn)]
      simp [h2q3nlkRow, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]

theorem h2q3nlk_rs_split (ls : List (List (List ℤ))) (j : ℕ) (hj : j < ls.length) :
    ∃ q, h2q3nlkRs ls = h2q3nlkRs (ls.drop (j+1)) * q ∧ ls[j].length ∣ q := by
  refine ⟨h2q3nlkRs (ls.take j) * ls[j].length, ?_, Dvd.intro_left _ rfl⟩
  have h1 : ls = ls.take j ++ ls[j] :: ls.drop (j+1) := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  conv_lhs => rw [h1]
  simp only [h2q3nlkRs, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
  ring

theorem h2q3nlk_row_len (iw : ℕ) : ∀ (ls : List (List (List ℤ))) (k : ℕ),
    (∀ l ∈ ls, ∀ it ∈ l, it.length = iw) → (∀ l ∈ ls, 0 < l.length) → k < h2q3nlkRs ls →
    (h2q3nlkRow ls k).length = ls.length * iw
  | [], k, _, _, _ => by simp [h2q3nlkRow]
  | l :: ls, k, hw, hp, hk => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      have hl : (l.getD (k / h2q3nlkRs ls) []).length = iw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
        exact hw l (by simp) _ (List.getElem_mem hd)
      simp only [h2q3nlkRow, List.length_append, hl, List.length_cons]
      rw [h2q3nlk_row_len iw ls _ (fun l' h => hw l' (by simp [h])) (fun l' h => hp l' (by simp [h]))
        (Nat.mod_lt _ hn)]
      ring

theorem h2q3nlk_row_cell (iw : ℕ) : ∀ (ls : List (List (List ℤ))) (k f w : ℕ),
    (∀ l ∈ ls, ∀ it ∈ l, it.length = iw) → (∀ l ∈ ls, 0 < l.length) → k < h2q3nlkRs ls →
    ∀ hf : f < ls.length, w < iw →
    (h2q3nlkRow ls k)[f*iw+w]? =
      (ls[f].getD ((k / h2q3nlkRs (ls.drop (f+1))) % ls[f].length) [])[w]?
  | [], k, f, w, _, _, _, hf, _ => by simp at hf
  | l :: ls, k, f, w, hw, hp, hk, hf, hwi => by
      rw [h2q3nlk_rs_cons] at hk
      have hn : 0 < h2q3nlkRs ls := by
        rcases Nat.eq_zero_or_pos (h2q3nlkRs ls) with h | h
        · rw [h] at hk; simp at hk
        · exact h
      have hd : k / h2q3nlkRs ls < l.length := (Nat.div_lt_iff_lt_mul hn).2 (by linarith)
      have hl : (l.getD (k / h2q3nlkRs ls) []).length = iw := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hd]
        exact hw l (by simp) _ (List.getElem_mem hd)
      cases f with
      | zero =>
        simp only [h2q3nlkRow, Nat.zero_mul, Nat.zero_add]
        rw [List.getElem?_append_left (by omega)]
        simp [Nat.mod_eq_of_lt hd]
      | succ j =>
        have hj : j < ls.length := by simpa using hf
        simp only [h2q3nlkRow]
        rw [show (j+1)*iw+w = (l.getD (k / h2q3nlkRs ls) []).length + (j*iw+w) by rw [hl]; ring,
          List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        rw [h2q3nlk_row_cell iw ls (k % h2q3nlkRs ls) j w (fun l' h => hw l' (by simp [h]))
          (fun l' h => hp l' (by simp [h])) (Nat.mod_lt _ hn) hj hwi]
        obtain ⟨q, hq, hdv⟩ := h2q3nlk_rs_split ls j hj
        have hm : 0 < h2q3nlkRs (ls.drop (j+1)) := by
          rcases Nat.eq_zero_or_pos (h2q3nlkRs (ls.drop (j+1))) with h | h
          · rw [h] at hq; omega
          · exact h
        simp only [List.getElem_cons_succ, List.drop_succ_cons]
        rw [hq, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hdv]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S2 `cdig`: the digit loop (subtract `pw` while it fits)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- One subtraction step: `rem := rem - pw ; dig := dig + 1` when `pw ≤ rem`
(registers `10 rem`, `12 pw`, `13 dig`). -/
def h2q3ns2Step : Stmt :=
  .ite (v 10 <' v 12) .skip (.set 10 (v 10 -' v 12) ;; .set 13 (v 13 +' k 1))

/-- The digit loop: `B` rounds (counter `14`, bound `v 6`). -/
def h2q3ns2Inner : Stmt := Stmt.for 14 (v 6) h2q3ns2Step

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_inner {σ : State} {r : Set ℤ} {B rem0 pw : ℕ}
    (hw : 100 ≤ lim.word) (hB : (B : ℤ) ≤ lim.word) (hrem : (rem0 : ℤ) ≤ lim.word)
    (l6 : σ.loc 6 = B) (l10 : σ.loc 10 = rem0) (l12 : σ.loc 12 = pw) (l13 : σ.loc 13 = 0)
    (hpw : 0 < pw) (hlt : rem0 < B*pw) :
    IEnds lim P d h2q3ns2Inner σ r (40*B+20) fun σ' r' =>
      (∀ x, x ≠ 10 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      σ'.loc 10 = ((rem0 % pw : ℕ) : ℤ) ∧ σ'.loc 13 = ((rem0 / pw : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hq : rem0 / pw < B := by
    rw [Nat.div_lt_iff_lt_mul hpw]; exact hlt
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 10 → x ≠ 13 → x ≠ 14 → σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((rem0 - min j (rem0/pw) * pw : ℕ) : ℤ) ∧
      σ1.loc 13 = ((min j (rem0/pw) : ℕ) : ℤ) ∧ σ1.mem = σ.mem ∧ r1 = r) B 30 ?_ ?_ ?_ ?_ hB ?_
  · refine ⟨fun x h10 h13 h14 => by simp [Function.update_apply, h14], ?_, ?_, rfl, rfl⟩
    · simp [Function.update_apply, l10]
    · simp [Function.update_apply, l13]
  · rintro j σ1 r1 hj hl14 ⟨hloc, h10, h13, hm, hr⟩
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega) (by omega)]; exact l6
    have a12 : σ1.loc 12 = pw := by rw [hloc 12 (by omega) (by omega) (by omega)]; exact l12
    have hcond : ICR lim σ1 r1 (v 10 <' v 12)
        (((rem0 - min j (rem0/pw) * pw : ℕ) : ℤ) < (pw : ℤ)) :=
      ICR.lt (IPR.var h10) (IPR.var a12)
    have hqpw : rem0 / pw * pw ≤ rem0 := Nat.div_mul_le_self rem0 pw
    have hmod : rem0 % pw < pw := Nat.mod_lt _ hpw
    have hdm : rem0 = pw * (rem0 / pw) + rem0 % pw := (Nat.div_add_mod rem0 pw).symm
    have hjs : (j+1) * pw = j*pw + pw := by ring
    have hqs : rem0 / pw * pw = rem0 - rem0 % pw := by
      rw [Nat.mul_comm]; omega
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · have ht' : rem0 - min j (rem0/pw) * pw < pw := by exact_mod_cast ht
      have hjq : rem0 / pw ≤ j := by
        by_contra hc
        have h1 : min j (rem0/pw) = j := min_eq_left (by omega)
        rw [h1] at ht'
        have : (j+1)*pw ≤ rem0/pw*pw := Nat.mul_le_mul_right _ (by omega)
        omega
      have e : min (j+1) (rem0/pw) = min j (rem0/pw) := by omega
      refine IEnds.skip ⟨by simpa using hl14, fun x h10' h13' h14 => ?_, ?_, ?_, hm, hr⟩
      · simp [Function.update_apply, h14]; exact hloc x h10' h13' h14
      · simp only [e]; simpa using h10
      · simp only [e]; simpa using h13
    · have ht' : ¬ (rem0 - min j (rem0/pw) * pw < pw) := by exact_mod_cast ht
      have hjq : j < rem0 / pw := by
        by_contra hc
        have h1 : min j (rem0/pw) = rem0/pw := min_eq_right (by omega)
        rw [h1] at ht'
        omega
      have h1 : min j (rem0/pw) = j := min_eq_left (by omega)
      have e : min (j+1) (rem0/pw) = j+1 := min_eq_left (by omega)
      rw [h1] at h10 h13 ht'
      have hs1 : IPR lim σ1 r1 (v 10 -' v 12) ((rem0 - j*pw - pw : ℕ) : ℤ) := by
        have := IPR.subN (r := r1) (IPR.var h10) (IPR.var a12) (by omega) (le_trans (by exact_mod_cast (by omega : rem0 - j*pw ≤ rem0)) hrem)
        exact this
      refine IEnds.setI hs1 (by simp [Expr.cost]) fun σ2 s10 sl sm => ?_
      have b13 : σ2.loc 13 = (j : ℤ) := by rw [sl 13 (by omega)]; simpa using h13
      have hj1 : IPR lim σ2 r1 (v 13 +' k 1) ((j+1 : ℕ) : ℤ) :=
        IPR.addN (IPR.var b13) (IPR.const (n := 1) (by omega)) (le_trans (by exact_mod_cast (by omega : j+1 ≤ B)) hB)
      refine IEnds.setL hj1 (by simp [Expr.cost]) fun σ3 s13 sl3 sm3 => ?_
      refine ⟨by simpa using hl14 ▸ (sl3 14 (by omega)).trans (sl 14 (by omega)), fun x h10' h13' h14 => ?_, ?_, ?_, ?_, hr⟩
      · simp [Function.update_apply, h14]
        rw [sl3 x h13', sl x h10']; exact hloc x h10' h13' h14
      · simp only [e]
        simp [Function.update_apply, sl3 10 (by omega), s10]
        omega
      · simp only [e]; simp [Function.update_apply, s13]
      · simp [sm3, sm, hm]
  · intro σ1 r1 hl14 ⟨hloc, h10, h13, hm, hr⟩
    have e : min B (rem0/pw) = rem0/pw := min_eq_right (by omega)
    have hdm : rem0 = pw * (rem0 / pw) + rem0 % pw := (Nat.div_add_mod rem0 pw).symm
    have hqs : rem0 / pw * pw = rem0 - rem0 % pw := by
      rw [Nat.mul_comm]; omega
    rw [e] at h10 h13
    refine ⟨hloc, ?_, h13, hm, hr⟩
    rw [h10]; congr 1; omega
  · intro j σ1 r1 hj hl14 ⟨hloc, h10, h13, hm, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 6 (by omega) (by omega) (by omega)).trans l6, trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, owners select S2 `cdig`: the powers loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `mem[dg+i] := pw ; pw := pw·B` (`3 dg`, `6 B`, `8 pw`, counter `9`). -/
def h2q3ns2Pow : Stmt := .store (v 3 +' v 9) (v 8) ;; .set 8 (v 8 *' v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_pow {σ : State} {r : Set ℤ} {B N dg : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = dg) (l6 : σ.loc 6 = B) (l7 : σ.loc 7 = N) (l8 : σ.loc 8 = 1)
    (hB1 : 1 ≤ B) (hsp : dg+N ≤ lim.space) (hBN : ((B^N : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 9 (v 7) h2q3ns2Pow) σ r (40*N+20) fun σ' r' =>
      (∀ x, x ≠ 8 → x ≠ 9 → σ'.loc x = σ.loc x) ∧ σ'.loc 8 = ((B^N : ℕ) : ℤ) ∧
      (∀ i < N, σ'.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hBle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hBN
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 8 → x ≠ 9 → σ1.loc x = σ.loc x) ∧
      σ1.loc 8 = ((B^j : ℕ) : ℤ) ∧ (∀ i < j, σ1.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+j ≤ z) → σ1.mem z = σ.mem z) ∧ r ⊆ r1 ∧
      ∀ i < j, ((dg+i : ℕ) : ℤ) ∈ r1) N 30 ?_ ?_ ?_ ?_ (cS N (by omega)) ?_
  · refine ⟨fun x h8 h9 => by simp [Function.update_apply, h9], by simpa using l8, fun i hi => by omega,
      fun z _ => rfl, subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    have a3 : σ1.loc 3 = dg := by rw [hloc 3 (by omega) (by omega)]; exact l3
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega)]; exact l6
    have ha : IPR lim σ1 r1 (v 3 +' v 9) ((dg+j : ℕ) : ℤ) :=
      IPR.addN (IPR.var a3) (IPR.var hl9) (cS _ (by omega))
    have hv : IPR lim σ1 r1 (v 8) ((B^j : ℕ) : ℤ) := IPR.var h8
    unfold h2q3ns2Pow
    refine IEnds.storeI (b := dg+j) ha hv (by omega) (by simp [Expr.cost]) fun σ2 sl sm sm' => ?_
    have b8 : σ2.loc 8 = ((B^j : ℕ) : ℤ) := by rw [sl]; exact h8
    have b6 : σ2.loc 6 = B := by rw [sl]; exact a6
    have hmul : IPR lim σ2 (insert ((dg+j : ℕ) : ℤ) r1) (v 8 *' v 6) ((B^(j+1) : ℕ) : ℤ) := by
      have := IPR.mulN (r := insert ((dg+j : ℕ) : ℤ) r1) (IPR.var b8) (IPR.var b6)
        (by rw [← pow_succ]; exact hBle (j+1) (by omega))
      rwa [← pow_succ] at this
    refine IEnds.setL hmul (by simp [Expr.cost]) fun σ3 s8 sl3 sm3 => ?_
    refine ⟨by rw [sl3 9 (by omega), sl]; exact hl9, fun x h8' h9 => ?_, by simpa using s8, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, h9]
      rw [sl3 x h8', sl]; exact hloc x h8' h9
    · intro i hi
      simp only [sm3]
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · intro z hz
      simp only [sm3]
      rw [sm' z (by omega)]; exact hout z (by omega)
    · exact hr.trans (Set.subset_insert _ _)
    · intro i hi
      by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl i (by omega))
  · intro σ1 r1 hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    exact ⟨hloc, h8, hm, hout, hr, hl⟩
  · intro j σ1 r1 hj hl9 ⟨hloc, h8, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 7 (by omega) (by omega)).trans l7, trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, owners select S2 `cdig`: the digit pass (highest digit first)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- Round `j` of the digit pass: `i := N-1-j`, `pw := mem[dg+i]`, the digit by subtraction,
`mem[dg+i] := digit` (`3 dg`, `6 B`, `7 N`, `10 rem`, `11 i`, `12 pw`, `13 dig`). -/
def h2q3ns2Round : Stmt :=
  .set 11 (v 7 -' v 9 -' k 1) ;; .set 12 (M (v 3 +' v 11)) ;; .set 13 (k 0) ;;
  h2q3ns2Inner ;; .store (v 3 +' v 11) (v 13)

theorem h2q3ns2_digit_split (code B i : ℕ) (hB : 0 < B) :
    code % B^(i+1) % B^i = code % B^i ∧ code % B^(i+1) / B^i = code / B^i % B := by
  have hp : 0 < B^i := pow_pos hB _
  have h : code % B^(i+1) = code % B^i + B^i * (code / B^i % B) := Nat.mod_pow_succ
  have hr : code % B^i < B^i := Nat.mod_lt _ hp
  rw [h]
  constructor
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hr
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hr, zero_add]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_out {σ : State} {r : Set ℤ} {B N dg code : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = dg) (l6 : σ.loc 6 = B) (l7 : σ.loc 7 = N) (l10 : σ.loc 10 = code)
    (hB1 : 1 ≤ B) (hsp : dg+N ≤ lim.space) (hBN : ((B^N : ℕ) : ℤ) ≤ lim.word)
    (hcode : code < B^N) (hBw : (B : ℤ) ≤ lim.word)
    (hpow : ∀ i < N, σ.mem (dg+i) = ((B^i : ℕ) : ℤ)) (hl : ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (Stmt.for 9 (v 7) h2q3ns2Round) σ r (40*B*N+80*N+20) fun σ' r' =>
      (∀ i < N, σ'.mem (dg+i) = ((code / B^i % B : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r' ∧
      ∀ i < N, ((dg+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hBle : ∀ j, j ≤ N → ((B^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right hB1 hj) hBN
  have hcw : (code : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcode.le) hBN
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((code % B^(N-j) : ℕ) : ℤ) ∧ (∀ i < N-j, σ1.mem (dg+i) = ((B^i : ℕ) : ℤ)) ∧
      (∀ i, N-j ≤ i → i < N → σ1.mem (dg+i) = ((code / B^i % B : ℕ) : ℤ)) ∧
      (∀ z, (z < dg ∨ dg+N ≤ z) → σ1.mem z = σ.mem z) ∧ r ⊆ r1) N (40*B+60) ?_ ?_ ?_ ?_
      (cS N (by omega)) ?_
  · refine ⟨fun x h9 _ _ _ _ h14 => by simp [Function.update_apply, h9], ?_, ?_, fun i hi => by omega,
      fun z _ => rfl, subset_rfl⟩
    · simp [Function.update_apply, l10, Nat.mod_eq_of_lt hcode]
    · simpa using hpow
  · rintro j σ1 r1 hj hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    have a3 : σ1.loc 3 = dg := by rw [hloc 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l3
    have a6 : σ1.loc 6 = B := by rw [hloc 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l6
    have a7 : σ1.loc 7 = N := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact l7
    obtain ⟨i, hi⟩ : ∃ i, i = N - j - 1 := ⟨_, rfl⟩
    have hNj : N - j = i + 1 := by omega
    have hiN : i < N := by omega
    have hp : 0 < B^i := pow_pos hB1 _
    obtain ⟨hs1, hs2⟩ := h2q3ns2_digit_split code B i hB1
    have hs : IPR lim σ1 r1 (v 7 -' v 9 -' k 1) ((i : ℕ) : ℤ) := by
      have h1 : IPR lim σ1 r1 (v 7 -' v 9) ((N - j : ℕ) : ℤ) :=
        IPR.subN (IPR.var a7) (IPR.var hl9) (by omega) (cS _ (by omega))
      have h2 := IPR.subN h1 (IPR.const (n := 1) (by omega)) (by omega) (cS _ (by omega))
      rwa [show N - j - 1 = i by omega] at h2
    unfold h2q3ns2Round
    refine IEnds.setI hs (by simp [Expr.cost]) fun σ2 s11 sl sm => ?_
    have b3 : σ2.loc 3 = dg := by rw [sl 3 (by omega)]; exact a3
    have b6 : σ2.loc 6 = B := by rw [sl 6 (by omega)]; exact a6
    have hmi : σ2.mem (dg+i) = ((B^i : ℕ) : ℤ) := by rw [sm]; exact hm i (by omega)
    have hld : IPR lim σ2 r1 (M (v 3 +' v 11)) ((B^i : ℕ) : ℤ) :=
      IPR.load (IPR.addN (IPR.var b3) (IPR.var s11) (cS _ (by omega))) (by omega) hmi (hr (hl i hiN))
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ3 s12 sl3 sm3 => ?_
    refine IEnds.setI (z := ((0 : ℕ) : ℤ)) (IPR.const (n := 0) (by omega)) (by simp [Expr.cost])
      fun σ4 s13 sl4 sm4 => ?_
    have c6 : σ4.loc 6 = B := by rw [sl4 6 (by omega), sl3 6 (by omega)]; exact b6
    have c10 : σ4.loc 10 = ((code % B^(i+1) : ℕ) : ℤ) := by
      rw [sl4 10 (by omega), sl3 10 (by omega), sl 10 (by omega), h10, hNj]
    have c12 : σ4.loc 12 = ((B^i : ℕ) : ℤ) := by rw [sl4 12 (by omega)]; exact s12
    have c13 : σ4.loc 13 = 0 := by simpa using s13
    have hrem : ((code % B^(i+1) : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast (Nat.mod_le _ _ |>.trans hcode.le)) hBN
    have hlt : code % B^(i+1) < B * B^i := by
      rw [show B * B^i = B^(i+1) by ring]
      exact Nat.mod_lt code (pow_pos hB1 (i+1))
    refine IEnds.thenI (40*B+20) (h2q3ns2_inner (σ := σ4) (r := r1) hw hBw hrem c6 c10 c12 c13 hp hlt)
      (by simp [Expr.cost] <;> omega) ?_
    rintro σ5 r5 ⟨hloc5, h10', h13', hm5, rfl⟩
    have d3 : σ5.loc 3 = dg := by
      rw [hloc5 3 (by omega) (by omega) (by omega), sl4 3 (by omega), sl3 3 (by omega)]; exact b3
    have d11 : σ5.loc 11 = i := by
      rw [hloc5 11 (by omega) (by omega) (by omega), sl4 11 (by omega), sl3 11 (by omega)]; exact s11
    have ha : IPR lim σ5 r5 (v 3 +' v 11) ((dg+i : ℕ) : ℤ) :=
      IPR.addN (IPR.var d3) (IPR.var d11) (cS _ (by omega))
    have he : IPR lim σ5 r5 (v 13) ((code / B^i % B : ℕ) : ℤ) := IPR.var (by rw [h13', hs2])
    refine IEnds.storeL (b := dg+i) ha he (by omega) (by simp [Expr.cost]) fun σ6 hl6 hm6 hm6' => ?_
    have hmm : ∀ y, y ≠ dg+i → σ6.mem y = σ1.mem y := fun y hy => by
      rw [hm6' y hy, hm5, sm4, sm3, sm]
    refine ⟨by rw [hl6, hloc5 9 (by omega) (by omega) (by omega), sl4 9 (by omega),
      sl3 9 (by omega), sl 9 (by omega)]; exact hl9, ?_⟩
    refine ⟨fun x h9 h10x h11 h12 h13x h14 => ?_, ?_, fun i' hi' => ?_, fun i' hi1 hi2 => ?_,
      fun z hz => ?_, hr.trans (Set.subset_insert _ _)⟩
    · simp only [Function.update_apply, if_neg h9]
      rw [hl6, hloc5 x h10x h13x h14, sl4 x h13x, sl3 x h12, sl x h11]; exact hloc x h9 h10x h11 h12 h13x h14
    · simp only [Function.update_apply, if_neg (show (10:ℕ) ≠ 9 by omega)]
      rw [hl6, h10', hs1, show N - (j+1) = i by omega]
    · rw [hmm _ (by omega)]; exact hm i' (by omega)
    · by_cases hii : i' = i
      · subst hii; simpa using hm6
      · rw [hmm _ (by omega)]; exact hd i' (by omega) hi2
    · rw [hmm _ (by omega)]; exact hout z hz
  · intro σ1 r1 hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    refine ⟨fun i hi => hd i (by omega) hi, hout, hr, fun i hi => hr (hl i hi)⟩
  · intro j σ1 r1 hj hl9 ⟨hloc, h10, hm, hd, hout, hr⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans l7, trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, owners select S2 `cdig`: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The body. Registers: `4 F`, `5 L`, `6 B = nmax+1`, `7 N = F(L+1)`, `8` power, `9` counter,
`10` remainder. The powers `B^i` are first stored in the digit cells themselves. -/
def h2q3ns2Body : Stmt :=
  .set 4 (M (v 0 +' k 1)) ;; .set 5 (M (v 0 +' k 2)) ;; .set 6 (M (v 0 +' k 3) +' k 1) ;;
  .set 7 ((v 4 *' v 5) +' v 4) ;; .set 8 (k 1) ;;
  Stmt.for 9 (v 7) h2q3ns2Pow ;; .set 10 (v 2) ;; Stmt.for 9 (v 7) h2q3ns2Round

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns2_run {addr g τ code dg F L nmax : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[addr]? = some h2q3ns2Body) (hS : Std lim)
    (m1 : μ (g+1) = F) (m2 : μ (g+2) = L) (m3 : μ (g+3) = nmax)
    (l1 : ((g+1 : ℕ) : ℤ) ∈ r) (l2 : ((g+2 : ℕ) : ℤ) ∈ r) (l3 : ((g+3 : ℕ) : ℤ) ∈ r)
    (hg : g+3 < lim.space) (hsp : dg+F*(L+1) ≤ lim.space)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(g : ℤ),(τ : ℤ),(code : ℤ),(dg : ℤ)] μ r
      (200*((F*(L+1)+1)*(nmax+2)))
      (fun _ μ' r' => (∀ z, (z < dg ∨ dg+F*(L+1) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        (∀ i < F*(L+1), ((dg+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (dg+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨N, hNdef⟩ : ∃ N, N = F*(L+1) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = nmax+1 := ⟨_, rfl⟩
  rw [← hNdef] at hcode hBN hsp ⊢
  rw [← hBdef] at hcode hBN ⊢
  have hnm2 : nmax+2 = B+1 := by omega
  rw [hnm2]
  obtain ⟨X, hX⟩ : ∃ X, X = (N+1)*(B+1) := ⟨_, rfl⟩
  rw [← hX]
  have hXge : 40*(B*N)+120*N+100 ≤ 200*X := by rw [hX]; nlinarith
  have hB1 : 1 ≤ B := by omega
  have hBN' : ((B^N : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)) hBN
  have hBw : (B : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.le_mul_of_pos_left B (pow_pos (by omega) N)) hBN
  have hNw : N ≤ lim.space := by omega
  refine IMeets.of_body hP ?_
  unfold h2q3ns2Body
  have a0 : (⟨frame [(g : ℤ),(τ : ℤ),(code : ℤ),(dg : ℤ)], μ⟩ : State).loc 0 = g := by simp [frame]
  refine IEnds.setI (IPR.load (w := ((F : ℕ) : ℤ)) (IPR.addN (IPR.var a0) (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
    (by omega) (by simpa using m1) l1) (by simp [Expr.cost]; omega) fun σ1 s4 sl sm => ?_
  have b0 : σ1.loc 0 = g := by rw [sl 0 (by omega)]; exact a0
  refine IEnds.setI (IPR.load (w := ((L : ℕ) : ℤ)) (IPR.addN (IPR.var b0) (IPR.const (n := 2) (by omega)) (cS _ (by omega)))
    (by omega) (by rw [sm]; simpa using m2) l2) (by simp [Expr.cost]; omega) fun σ2 s5 sl2 sm2 => ?_
  have c0 : σ2.loc 0 = g := by rw [sl2 0 (by omega)]; exact b0
  have hn3 : IPR lim σ2 r (M (v 0 +' k 3) +' k 1) ((B : ℕ) : ℤ) := by
    have := IPR.addN (IPR.load (IPR.addN (IPR.var c0) (IPR.const (n := 3) (by omega)) (cS _ (by omega)))
      (by omega) (by rw [sm2, sm]; simpa using m3) l3 : IPR lim σ2 r (M (v 0 +' k 3)) ((nmax : ℕ) : ℤ))
      (IPR.const (n := 1) (by omega)) (by rw [hBdef] at hBw; exact_mod_cast hBw)
    rwa [← hBdef] at this
  refine IEnds.setI hn3 (by simp [Expr.cost]; omega) fun σ3 s6 sl3 sm3 => ?_
  have d4 : σ3.loc 4 = F := by rw [sl3 4 (by omega), sl2 4 (by omega)]; exact s4
  have d5 : σ3.loc 5 = L := by rw [sl3 5 (by omega)]; exact s5
  have hn7 : IPR lim σ3 r ((v 4 *' v 5) +' v 4) ((N : ℕ) : ℤ) := by
    have hFL : F*L ≤ N := by rw [hNdef]; nlinarith
    have hFN : F ≤ N := by rw [hNdef]; nlinarith
    have hNe : F*L+F = N := by rw [hNdef]; ring
    have := IPR.addN (IPR.mulN (r := r) (IPR.var d4) (IPR.var d5) (cS _ (by omega))) (IPR.var d4)
      (cS _ (by omega))
    rwa [show F*L+F = N by rw [hNdef]; ring] at this
  refine IEnds.setI hn7 (by simp [Expr.cost]; omega) fun σ4 s7 sl4 sm4 => ?_
  refine IEnds.setI (IPR.const (n := 1) (by omega)) (by simp [Expr.cost]; omega) fun σ5 s8 sl5 sm5 => ?_
  have hmem5 : σ5.mem = μ := by rw [sm5, sm4, sm3, sm2, sm]
  have e3 : σ5.loc 3 = dg := by rw [sl5 3 (by omega), sl4 3 (by omega), sl3 3 (by omega), sl2 3 (by omega), sl 3 (by omega)]; simp [frame]
  have e6 : σ5.loc 6 = B := by rw [sl5 6 (by omega), sl4 6 (by omega)]; exact s6
  have e7 : σ5.loc 7 = N := by rw [sl5 7 (by omega)]; exact s7
  have e8 : σ5.loc 8 = 1 := by simpa using s8
  refine IEnds.thenI (40*N+20) (h2q3ns2_pow (σ := σ5) (r := r) hS e3 e6 e7 e8 hB1 hsp hBN')
    (by simp [Expr.cost]; omega) ?_
  rintro σ6 r6 ⟨hloc6, h8, hm6, hout6, hr6, hl6⟩
  have f2 : σ6.loc 2 = code := by
    rw [hloc6 2 (by omega) (by omega), sl5 2 (by omega), sl4 2 (by omega), sl3 2 (by omega),
      sl2 2 (by omega), sl 2 (by omega)]; simp [frame]
  refine IEnds.setI (IPR.var f2) (by simp [Expr.cost]; omega) fun σ7 s10 sl7 sm7 => ?_
  have g3 : σ7.loc 3 = dg := by rw [sl7 3 (by omega), hloc6 3 (by omega) (by omega)]; exact e3
  have g6 : σ7.loc 6 = B := by rw [sl7 6 (by omega), hloc6 6 (by omega) (by omega)]; exact e6
  have g7 : σ7.loc 7 = N := by rw [sl7 7 (by omega), hloc6 7 (by omega) (by omega)]; exact e7
  have hm7 : ∀ i < N, σ7.mem (dg+i) = ((B^i : ℕ) : ℤ) := fun i hi => by rw [sm7]; exact hm6 i hi
  have hkey : 40*B*N = 40*(B*N) := by ring
  refine ((h2q3ns2_out (σ := σ7) (r := r6) hS g3 g6 g7 s10 hB1 hsp hBN' hcode hBw hm7 hl6).mono
    (by simp [Expr.cost]; omega) ?_)
  rintro σ8 r8 ⟨hd, hout8, hr8, hl8⟩
  refine ⟨fun z hz => ?_, hr6.trans hr8, hl8, hd⟩
  rw [hout8 z hz, sm7, hout6 z hz, hmem5]

theorem h2q3ns2_seg_get {mem : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg mem a l) (i : ℕ)
    (hi : i < l.length) : mem (a+i) = l[i] := h i hi

theorem h2q3ns2_spec (C : MixCert) (pr : ℕ) (P : Program)
    (hP : P[pr]? = some h2q3ns2Body) : H2Q3NCdigL C 200 pr P := by
  intro lim d x _ hp D hc F T G sel NC μ r g top τ code dg hGl hcode htop hsp hS hd hBN
  obtain ⟨L, nmax, unitTab, nTab, cat, polTab, hSeg, hIn, hLn, hNC, -⟩ := hGl
  obtain ⟨hL, hnm⟩ := hLn τ
  obtain ⟨-, hgt, hdense⟩ := hIn
  subst hL hnm
  rw [hNC] at hcode hBN
  have hmem : ∀ i, i < 3 → ((g+(i+1) : ℕ) : ℤ) ∈ r := fun i hi => by
    have := h2q3m6_span_mem hdense (i+1) (by omega)
    exact this
  obtain ⟨body, hbody, hE⟩ := h2q3ns2_run (addr := pr) (d := d) (τ := τ.val) (code := code)
    (dg := dg) (F := F) (L := (G.fam τ).L) (nmax := (G.fam τ).nmax) (μ := μ) (r := r) hP hS
    (by simpa using h2q3ns2_seg_get hSeg 1 (by simp)) (by simpa using h2q3ns2_seg_get hSeg 2 (by simp))
    (by simpa using h2q3ns2_seg_get hSeg 3 (by simp)) (hmem 0 (by omega)) (hmem 1 (by omega))
    (hmem 2 (by omega)) (by omega) hsp hcode hBN
  refine ⟨body, hbody, hE.mono le_rfl ?_⟩
  rintro σ' r' ⟨hout, hr, hl, hv⟩
  refine ⟨hout, hr, ⟨Nat.zero_le _, le_rfl, h2q3m6_span_of hl⟩, fun f e => ?_⟩
  have hi := h2q3_idx_lt f.isLt e.isLt
  have := hv (f.val*((G.fam τ).L+1)+e.val) hi
  rw [← Nat.add_assoc] at this
  rw [this]
  simp only [h2Q3ClsOf]

def h2q3ns2Part (C : MixCert) :
    H2Q3NSPart 1 (fun A _ => A.cdig) (fun _ _ => True) (H2Q3NCdigSpec C 200) where
  lib _ := [h2q3ns2Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _
    have hA : A.cdig = base := by simpa using hown 0
    have hP : P[A.cdig]? = some h2q3ns2Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact h2q3ns2_spec C A.cdig P hP

/-- (S2, S) -/
theorem h2q3nsel_s2_cdig_done : stub_pi% @h2q3nsel_s2_cdig.stmt :=
  fun C => ⟨200, ⟨h2q3ns2Part C⟩⟩

def h2q3ns2Leaf (C : MixCert) : H2Q3NLeaf (H2Q3NCdigL C 200) where
  lib := [h2q3ns2Body]
  ent := 0
  spec P base hI := by
    have hP : P[base+0]? = some h2q3ns2Body := by simpa using hI 0 (by simp)
    exact h2q3ns2_spec C (base+0) P hP

/-- (leaf, S) The class digits. -/
theorem h2q3nlib_cdig_done : stub_pi% @h2q3nlib_cdig.stmt :=
  fun C => ⟨200, ⟨h2q3ns2Leaf C⟩⟩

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
# H2 / Q3, owners select S3 `qunit`: the scan of the partition row and the shell copy
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- One site `i = v 19`: `u := row[i]`; if `u = f` then `mem[qa+cnt] := qw[i]`, `cnt++`
(`2 f`, `3 qa`, `16` row base, `17` letters base, `18 cnt`, `21 u`). -/
def h2q3ns3Scan : Stmt :=
  .set 21 (M (v 16 +' v 19)) ;;
  .ite (v 21 =' v 2) (.store (v 3 +' v 18) (M (v 17 +' v 19)) ;; .set 18 (v 18 +' k 1)) .skip

/-- Shell copy `mem[qa+cnt+j] := mem[shb+j]` (`3 qa`, `18 cnt`, `20 shb`, counter `19`). -/
def h2q3ns3Copy : Stmt := .store ((v 3 +' v 18) +' v 19) (M (v 20 +' v 19))

/-- The unit sites among the first `t` sites. -/
def h2q3ns3Sites (μ : ℕ → ℤ) (rowb f t : ℕ) : List ℕ :=
  (List.range t).filter (fun i => decide (μ (rowb+i) = (f : ℤ)))

theorem h2q3ns3_sites_len (μ : ℕ → ℤ) (rowb f t : ℕ) :
    (h2q3ns3Sites μ rowb f t).length ≤ t := by
  unfold h2q3ns3Sites
  exact (List.length_filter_le _ _).trans (by simp)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3ns3_scan {σ : State} {r : Set ℤ} {sites f qa rowb qwb : ℕ} (hS : Std lim)
    (l2 : σ.loc 2 = f) (l3 : σ.loc 3 = qa) (l9 : σ.loc 9 = sites) (l16 : σ.loc 16 = rowb)
    (l17 : σ.loc 17 = qwb) (l18 : σ.loc 18 = 0)
    (hrow : ∀ i < sites, rowb+i < lim.space ∧ ((rowb+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwb+i < lim.space ∧ ((qwb+i : ℕ) : ℤ) ∈ r)
    (hdis1 : rowb+sites ≤ qa) (hdis2 : qwb+sites ≤ qa) (hsp : qa+sites ≤ lim.space) :
    IEnds lim P d (Stmt.for 19 (v 9) h2q3ns3Scan) σ r (60*sites+20) fun σ' r' =>
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → σ'.loc x = σ.loc x) ∧
      σ'.loc 18 = ((h2q3ns3Sites σ.mem rowb f sites).length : ℤ) ∧
      (∀ c < (h2q3ns3Sites σ.mem rowb f sites).length,
        σ'.mem (qa+c) = σ.mem (qwb+(h2q3ns3Sites σ.mem rowb f sites).getD c 0)) ∧
      (∀ z, (z < qa ∨ qa+(h2q3ns3Sites σ.mem rowb f sites).length ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ c < (h2q3ns3Sites σ.mem rowb f sites).length, ((qa+c : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen : ∀ t, (h2q3ns3Sites σ.mem rowb f t).length ≤ t := fun t => by
    unfold h2q3ns3Sites
    exact (List.length_filter_le _ _).trans (by simp)
  have hsucc : ∀ t, h2q3ns3Sites σ.mem rowb f (t+1) = h2q3ns3Sites σ.mem rowb f t ++
      (if σ.mem (rowb+t) = (f : ℤ) then [t] else []) := fun t => by
    unfold h2q3ns3Sites
    rw [List.range_succ, List.filter_append]
    congr 1
    by_cases h : σ.mem (rowb+t) = (f : ℤ) <;> simp [h]
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 21 → σ1.loc x = σ.loc x) ∧
      σ1.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) ∧
      (∀ c < (h2q3ns3Sites σ.mem rowb f j).length,
        σ1.mem (qa+c) = σ.mem (qwb+(h2q3ns3Sites σ.mem rowb f j).getD c 0)) ∧
      (∀ z, (z < qa ∨ qa+(h2q3ns3Sites σ.mem rowb f j).length ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ c < (h2q3ns3Sites σ.mem rowb f j).length, ((qa+c : ℕ) : ℤ) ∈ r1) sites 40 ?_ ?_ ?_ ?_
      (cS sites (by omega)) ?_
  · refine ⟨fun x h18 h19 h21 => by simp [Function.update_apply, h19], ?_, fun c hc => ?_,
      fun z _ => rfl, subset_rfl, fun c hc => ?_⟩
    · simp [Function.update_apply, h2q3ns3Sites, l18]
    · simp [h2q3ns3Sites] at hc
    · simp [h2q3ns3Sites] at hc
  · rintro j σ1 r1 hj hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    have a2 : σ1.loc 2 = f := by rw [hloc 2 (by omega) (by omega) (by omega)]; exact l2
    have a3 : σ1.loc 3 = qa := by rw [hloc 3 (by omega) (by omega) (by omega)]; exact l3
    have a16 : σ1.loc 16 = rowb := by rw [hloc 16 (by omega) (by omega) (by omega)]; exact l16
    have a17 : σ1.loc 17 = qwb := by rw [hloc 17 (by omega) (by omega) (by omega)]; exact l17
    obtain ⟨hr1, hr2⟩ := hrow j hj
    obtain ⟨hq1, hq2⟩ := hqw j hj
    have hnl := hlen j
    have mrow : σ1.mem (rowb+j) = σ.mem (rowb+j) := hout _ (Or.inl (by omega))
    have hld : IPR lim σ1 r1 (M (v 16 +' v 19)) (σ.mem (rowb+j)) :=
      IPR.load (IPR.addN (IPR.var a16) (IPR.var hl19) (cS _ (by omega))) hr1 mrow (hr hr2)
    unfold h2q3ns3Scan
    refine IEnds.setI hld (by simp [Expr.cost]) fun σ2 s21 sl sm => ?_
    have hm2 : σ2.mem = σ1.mem := sm
    have hcond : ICR lim σ2 r1 (v 21 =' v 2) (σ.mem (rowb+j) = (f : ℤ)) :=
      ICR.eq (IPR.var s21) (IPR.var (by rw [sl 2 (by omega)]; exact a2))
    refine IEnds.iteL hcond (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
    · have b3 : σ2.loc 3 = qa := by rw [sl 3 (by omega)]; exact a3
      have b18 : σ2.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) := by
        rw [sl 18 (by omega)]; exact h18
      have b17 : σ2.loc 17 = qwb := by rw [sl 17 (by omega)]; exact a17
      have b19 : σ2.loc 19 = j := by rw [sl 19 (by omega)]; exact hl19
      have hqm : σ2.mem (qwb+j) = σ.mem (qwb+j) := by rw [hm2]; exact hout _ (Or.inl (by omega))
      have haddr : IPR lim σ2 r1 (v 3 +' v 18) ((qa+(h2q3ns3Sites σ.mem rowb f j).length : ℕ) : ℤ) :=
        IPR.addN (IPR.var b3) (IPR.var b18) (cS _ (by omega))
      have hval : IPR lim σ2 r1 (M (v 17 +' v 19)) (σ.mem (qwb+j)) :=
        IPR.load (IPR.addN (IPR.var b17) (IPR.var b19) (cS _ (by omega))) hq1 hqm (hr hq2)
      refine IEnds.storeI (b := qa+(h2q3ns3Sites σ.mem rowb f j).length) haddr hval (by omega)
        (by simp [Expr.cost]) fun σ3 sl3 sm3 sm3' => ?_
      have c18 : σ3.loc 18 = ((h2q3ns3Sites σ.mem rowb f j).length : ℤ) := by rw [sl3]; exact b18
      refine IEnds.setL (IPR.addN (IPR.var c18) (IPR.const (n := 1) (by omega)) (cS _ (by omega)))
        (by simp [Expr.cost]) fun σ4 s18 sl4 sm4 => ?_
      have e1 := hsucc j
      rw [if_pos ht] at e1
      refine ⟨by rw [sl4 19 (by omega), sl3, sl 19 (by omega)]; exact hl19, fun x h18x h19 h21 => ?_,
        ?_, fun c hc => ?_, fun z hz => ?_, hr.trans (Set.subset_insert _ _ |> fun h => h), fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg h19]
        rw [sl4 x h18x, sl3, sl x h21]; exact hloc x h18x h19 h21
      · rw [e1]; simp only [List.length_append, List.length_singleton]
        simpa using s18
      · rw [e1] at hc ⊢
        show σ4.mem (qa+c) = _
        have h4 : σ4.mem = σ3.mem := sm4
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hc
        rw [h4]
        by_cases hcl : c < (h2q3ns3Sites σ.mem rowb f j).length
        · rw [sm3' _ (by omega), hm2, List.getD_append _ _ _ _ hcl]; exact hm c hcl
        · have hc' : c = (h2q3ns3Sites σ.mem rowb f j).length := by omega
          subst hc'
          rw [sm3]; simp
      · rw [e1] at hz
        show σ4.mem z = _
        have h4 : σ4.mem = σ3.mem := sm4
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hz
        rw [h4, sm3' _ (by omega), hm2]; exact hout z (by omega)
      · rw [e1] at hc
        have hl1 : (h2q3ns3Sites σ.mem rowb f j ++ [j]).length =
            (h2q3ns3Sites σ.mem rowb f j).length + 1 := by simp
        rw [hl1] at hc
        by_cases hcl : c < (h2q3ns3Sites σ.mem rowb f j).length
        · exact Set.mem_insert_of_mem _ (hl c hcl)
        · have hc' : c = (h2q3ns3Sites σ.mem rowb f j).length := by omega
          subst hc'; exact Set.mem_insert _ _
    · have e1 := hsucc j
      rw [if_neg ht] at e1
      simp only [List.append_nil] at e1
      refine IEnds.skip ⟨(sl 19 (by omega)).trans hl19, fun x h18x h19 h21 => ?_,
        ?_, fun c hc => ?_, fun z hz => ?_, hr, fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg h19]
        rw [sl x h21]; exact hloc x h18x h19 h21
      · rw [e1]; simp only [Function.update_apply]; rw [if_neg (by omega), sl 18 (by omega)]; exact h18
      · rw [e1] at hc ⊢; show σ2.mem (qa+c) = _; rw [hm2]; exact hm c hc
      · rw [e1] at hz; show σ2.mem z = _; rw [hm2]; exact hout z hz
      · rw [e1] at hc; exact hl c hc
  · intro σ1 r1 hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    exact ⟨hloc, h18, hm, hout, hr, hl⟩
  · intro j σ1 r1 hj hl19 ⟨hloc, h18, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 9 (by omega) (by omega) (by omega)).trans l9, trivial⟩
  · simp [Expr.cost]; nlinarith

theorem h2q3ns3_copy {σ : State} {r : Set ℤ} {n qa shb : ℕ} (hS : Std lim)
    (l3 : σ.loc 3 = qa) (l18 : σ.loc 18 = n) (l20 : σ.loc 20 = shb)
    (hsh : ∀ j < n, shb+j < lim.space ∧ ((shb+j : ℕ) : ℤ) ∈ r)
    (hdis : shb+n ≤ qa) (hsp : qa+n+n ≤ lim.space) :
    IEnds lim P d (Stmt.for 19 (v 18) h2q3ns3Copy) σ r (40*n+20) fun σ' r' =>
      (∀ x, x ≠ 19 → σ'.loc x = σ.loc x) ∧
      (∀ j < n, σ'.mem (qa+n+j) = σ.mem (shb+j)) ∧
      (∀ z, (z < qa+n ∨ qa+n+n ≤ z) → σ'.mem z = σ.mem z) ∧
      r ⊆ r' ∧ ∀ j < n, ((qa+n+j : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  refine IEnds.for (fun j σ1 r1 => (∀ x, x ≠ 19 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (qa+n+i) = σ.mem (shb+i)) ∧
      (∀ z, (z < qa+n ∨ qa+n+j ≤ z) → σ1.mem z = σ.mem z) ∧
      r ⊆ r1 ∧ ∀ i < j, ((qa+n+i : ℕ) : ℤ) ∈ r1) n 30 ?_ ?_ ?_ ?_
      (by rw [← l18]; exact cS n (by omega) |> fun h => by simpa [l18] using h) ?_
  · exact ⟨fun x h19 => by simp [Function.update_apply, h19], fun i hi => by omega, fun z _ => rfl,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ1 r1 hj hl19 ⟨hloc, hm, hout, hr, hl⟩
    have a3 : σ1.loc 3 = qa := by rw [hloc 3 (by omega)]; exact l3
    have a18 : σ1.loc 18 = n := by rw [hloc 18 (by omega)]; exact l18
    have a20 : σ1.loc 20 = shb := by rw [hloc 20 (by omega)]; exact l20
    obtain ⟨hs1, hs2⟩ := hsh j hj
    have msh : σ1.mem (shb+j) = σ.mem (shb+j) := hout _ (Or.inl (by omega))
    have haddr : IPR lim σ1 r1 ((v 3 +' v 18) +' v 19) ((qa+n+j : ℕ) : ℤ) :=
      IPR.addN (IPR.addN (IPR.var a3) (IPR.var a18) (cS _ (by omega))) (IPR.var hl19) (cS _ (by omega))
    have hval : IPR lim σ1 r1 (M (v 20 +' v 19)) (σ.mem (shb+j)) :=
      IPR.load (IPR.addN (IPR.var a20) (IPR.var hl19) (cS _ (by omega))) hs1 msh (hr hs2)
    unfold h2q3ns3Copy
    refine IEnds.storeL (b := qa+n+j) haddr hval (by omega) (by simp [Expr.cost])
      fun σ2 sl sm sm' => ?_
    refine ⟨by rw [sl]; exact hl19, fun x h19 => ?_, fun i hi => ?_, fun z hz => ?_,
      hr.trans (Set.subset_insert _ _), fun i hi => ?_⟩
    · simp only [Function.update_apply, if_neg h19]; rw [sl]; exact hloc x h19
    · show σ2.mem (qa+n+i) = _
      by_cases hij : i = j
      · subst hij; exact sm
      · rw [sm' _ (by omega)]; exact hm i (by omega)
    · show σ2.mem z = _
      rw [sm' z (by omega)]; exact hout z (by omega)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (hl i (by omega))
  · intro σ1 r1 hl19 ⟨hloc, hm, hout, hr, hl⟩
    exact ⟨hloc, hm, fun z hz => hout z hz, hr, hl⟩
  · intro j σ1 r1 hj hl19 ⟨hloc, hm, hout, hr, hl⟩
    exact ⟨trivial, by simpa [Expr.val] using (hloc 18 (by omega)).trans l18, trivial⟩
  · simp [Expr.cost]; nlinarith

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
# H2 / Q3, owners select S3 `qunit`: the scan and the copy after the loads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The tail of the body. -/
def h2q3ns3Tail : Stmt :=
  Stmt.for 19 (v 9) h2q3ns3Scan ;;
  .set 20 (v 6 +' (((v 1 *' v 13) *' v 14) +' (v 2 *' v 13))) ;;
  Stmt.for 19 (v 18) h2q3ns3Copy

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3ns3_tail {σ : State} {r : Set ℤ} {z f qa sh sites qwTab partTab nmax F τ : ℕ}
    (hS : Std lim)
    (f1 : σ.loc 1 = z) (f2 : σ.loc 2 = f) (f3 : σ.loc 3 = qa) (f6 : σ.loc 6 = sh)
    (f9 : σ.loc 9 = sites) (f13 : σ.loc 13 = nmax) (f14 : σ.loc 14 = F)
    (f16 : σ.loc 16 = ((partTab+τ*sites : ℕ) : ℤ)) (f17 : σ.loc 17 = ((qwTab+z*sites : ℕ) : ℤ))
    (f18 : σ.loc 18 = ((0 : ℕ) : ℤ))
    (hsp : qa+2*sites ≤ lim.space)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwTab+z*sites+i < lim.space ∧ ((qwTab+z*sites+i : ℕ) : ℤ) ∈ r)
    (hdis1 : partTab+τ*sites+sites ≤ qa) (hdis2 : qwTab+z*sites+sites ≤ qa)
    (hsh : ∀ j < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
      sh+(z*F+f)*nmax+j < lim.space ∧ ((sh+(z*F+f)*nmax+j : ℕ) : ℤ) ∈ r)
    (hdis3 : sh+(z*F+f)*nmax+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length ≤ qa)
    (hbig : z*nmax ≤ lim.space ∧ z*nmax*F ≤ lim.space ∧ f*nmax ≤ lim.space ∧
      sh+(z*nmax*F+f*nmax) ≤ lim.space) :
    IEnds lim P d h2q3ns3Tail σ r (100*sites+100) fun σ' r' =>
      (∀ y, (y < qa ∨ qa+2*sites ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        (∀ c < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
          σ'.mem (qa+c) = σ.mem (qwTab+z*sites+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).getD c 0)) ∧
        (∀ j < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length,
          σ'.mem (qa+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length+j) =
            σ.mem (sh+(z*F+f)*nmax+j)) ∧
        ∀ c < 2*(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length, ((qa+c : ℕ) : ℤ) ∈ r' := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  have hlen := h2q3ns3_sites_len σ.mem (partTab+τ*sites) f sites
  unfold h2q3ns3Tail
  have e18 : σ.loc 18 = 0 := by simpa using f18
  refine IEnds.thenI (60*sites+20) (h2q3ns3_scan (σ := σ) (r := r) hS f2 f3 f9 f16
    f17 e18 hrow hqw hdis1 hdis2 (by omega)) (by omega) ?_
  rintro σ16 r16 ⟨hl16, hlen16, hmem16, hout16, hr16, hrm16⟩
  have g6 : σ16.loc 6 = sh := by rw [hl16 6 (by omega) (by omega) (by omega)]; exact f6
  have g1 : σ16.loc 1 = z := by rw [hl16 1 (by omega) (by omega) (by omega)]; exact f1
  have g2 : σ16.loc 2 = f := by rw [hl16 2 (by omega) (by omega) (by omega)]; exact f2
  have g3 : σ16.loc 3 = qa := by rw [hl16 3 (by omega) (by omega) (by omega)]; exact f3
  have g13 : σ16.loc 13 = nmax := by rw [hl16 13 (by omega) (by omega) (by omega)]; exact f13
  have g14 : σ16.loc 14 = F := by rw [hl16 14 (by omega) (by omega) (by omega)]; exact f14
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hbig
  have hshb : IPR lim σ16 r16 (v 6 +' (((v 1 *' v 13) *' v 14) +' (v 2 *' v 13)))
      ((sh+(z*F+f)*nmax : ℕ) : ℤ) := by
    have := IPR.addN (r := r16) (IPR.var g6) (IPR.addN (IPR.mulN (IPR.mulN (IPR.var g1) (IPR.var g13)
      (cS _ hb1)) (IPR.var g14) (cS _ hb2)) (IPR.mulN (IPR.var g2) (IPR.var g13) (cS _ hb3))
      (cS _ (by omega))) (cS _ hb4)
    refine this.eq ?_
    push_cast; ring
  refine IEnds.setI hshb (by simp [Expr.cost]; omega) fun σ17 s17 sl17 sm17 => ?_
  have h18 : σ17.loc 18 = ((h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length : ℕ) := by
    rw [sl17 18 (by omega)]; exact hlen16
  have h3 : σ17.loc 3 = qa := by rw [sl17 3 (by omega)]; exact g3
  have hcp := h2q3ns3_copy (P := P) (d := d) (σ := σ17) (r := r16)
    (n := (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length)
    (qa := qa) (shb := sh+(z*F+f)*nmax) hS h3 h18 s17
    (fun j hj => by
      obtain ⟨h1, h2⟩ := hsh j hj
      exact ⟨h1, hr16 h2⟩) (by omega) (by omega)
  refine hcp.mono (by simp [Expr.cost]; omega) ?_
  rintro σ18 r18 ⟨-, hcm, hco, hcr, hcl⟩
  have hm17 : σ17.mem = σ16.mem := sm17
  rw [hm17] at hcm hco
  refine ⟨fun y hy => ?_, hr16.trans hcr, fun c hc => ?_, fun j hj => ?_, fun c hc => ?_⟩
  · rw [hco y (by omega)]; exact hout16 y (by omega)
  · rw [hco _ (by omega)]; exact hmem16 c hc
  · rw [hcm j hj]; exact hout16 _ (by omega)
  · by_cases hcn : c < (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length
    · exact hcr (hrm16 c hcn)
    · have := hcl (c - (h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length) (by omega)
      rwa [show qa+(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length+(c-(h2q3ns3Sites σ.mem (partTab+τ*sites) f sites).length) = qa+c by omega] at this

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
# H2 / Q3, owners select S3 `qunit`: the run on abstract loaded data
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5
  APSP.PriceCertificate

noncomputable section

/-- The body (registers: `4 r₀`, `5 rd`, `6 sh`, `7 dsc`, `8 geo`, `9 sites`, `10 qwTab`,
`11 partTab`, `12 pickTab`, `13 nmax`, `14 F`, `15 τ`, `16` row base, `17` letter row base,
`18 cnt`, `20` shell row base). -/
def h2q3ns3Leaf : Stmt :=
  .set 4 (v 0) ;; .set 5 (M (v 4 +' k 1)) ;; .set 6 (M (v 4 +' k 3)) ;;
  .set 7 (M (v 5 +' k 2)) ;; .set 8 (M (v 5 +' k 3)) ;; .set 9 (M (v 7)) ;;
  .set 10 (M (v 7 +' k 7)) ;; .set 11 (M (v 8 +' k 4)) ;; .set 12 (M (v 8 +' k 5)) ;;
  .set 13 (M (v 8 +' k 3)) ;; .set 14 (M (v 8)) ;; .set 15 (M (v 12 +' v 1)) ;;
  .set 16 (v 11 +' (v 15 *' v 9)) ;; .set 17 (v 10 +' (v 1 *' v 9)) ;; .set 18 (k 0) ;;
  h2q3ns3Tail

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option hygiene false in
local macro "ns3Omega" : tactic =>
  `(tactic| first
    | (clear * - hq2 hq3 hq4 hq5 hq6 hlen hX hsp hdis1 hdis2 hdis3 hbig hXge hw hsw; omega)
    | omega)

set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem h2q3ns3_runE {z f qa r0 rd sh dsc geo sites qwTab partTab pickTab nmax F τ : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (m_r0a : μ (r0+1) = rd) (m_r0b : μ (r0+3) = sh)
    (m_rda : μ (rd+2) = dsc) (m_rdb : μ (rd+3) = geo) (m_dsc : μ dsc = sites)
    (m_qw : μ (dsc+7) = qwTab) (m_pt : μ (geo+4) = partTab) (m_pk : μ (geo+5) = pickTab)
    (m_nm : μ (geo+3) = nmax) (m_F : μ geo = F) (m_tau : μ (pickTab+z) = τ)
    (l_r0a : ((r0+1 : ℕ) : ℤ) ∈ r) (l_r0b : ((r0+3 : ℕ) : ℤ) ∈ r)
    (l_rda : ((rd+2 : ℕ) : ℤ) ∈ r) (l_rdb : ((rd+3 : ℕ) : ℤ) ∈ r) (l_dsc : (dsc : ℤ) ∈ r)
    (l_qw : ((dsc+7 : ℕ) : ℤ) ∈ r) (l_pt : ((geo+4 : ℕ) : ℤ) ∈ r) (l_pk : ((geo+5 : ℕ) : ℤ) ∈ r)
    (l_nm : ((geo+3 : ℕ) : ℤ) ∈ r) (l_F : (geo : ℤ) ∈ r) (l_tau : ((pickTab+z : ℕ) : ℤ) ∈ r)
    (hlow : r0+3 < qa ∧ rd+3 < qa ∧ dsc+7 < qa ∧ geo+5 < qa ∧ pickTab+z < qa)
    (hsp : qa+2*sites ≤ lim.space)
    (hrow : ∀ i < sites, partTab+τ*sites+i < lim.space ∧ ((partTab+τ*sites+i : ℕ) : ℤ) ∈ r)
    (hqw : ∀ i < sites, qwTab+z*sites+i < lim.space ∧ ((qwTab+z*sites+i : ℕ) : ℤ) ∈ r)
    (hdis1 : partTab+τ*sites+sites ≤ qa) (hdis2 : qwTab+z*sites+sites ≤ qa)
    (hsh : ∀ j < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
      sh+(z*F+f)*nmax+j < lim.space ∧ ((sh+(z*F+f)*nmax+j : ℕ) : ℤ) ∈ r)
    (hdis3 : sh+(z*F+f)*nmax+(h2q3ns3Sites μ (partTab+τ*sites) f sites).length ≤ qa)
    (hbig : z*nmax ≤ lim.space ∧ z*nmax*F ≤ lim.space ∧ f*nmax ≤ lim.space ∧
      sh+(z*nmax*F+f*nmax) ≤ lim.space) :
    IEnds lim P d h2q3ns3Leaf ⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ r
      (250*((sites+1)*(nmax+2)))
      (fun σ' r' => (∀ y, (y < qa ∨ qa+2*sites ≤ y) → σ'.mem y = μ y) ∧ r ⊆ r' ∧
        (∀ c < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
          σ'.mem (qa+c) = μ (qwTab+z*sites+(h2q3ns3Sites μ (partTab+τ*sites) f sites).getD c 0)) ∧
        (∀ j < (h2q3ns3Sites μ (partTab+τ*sites) f sites).length,
          σ'.mem (qa+(h2q3ns3Sites μ (partTab+τ*sites) f sites).length+j) =
            μ (sh+(z*F+f)*nmax+j)) ∧
        ∀ c < 2*(h2q3ns3Sites μ (partTab+τ*sites) f sites).length, ((qa+c : ℕ) : ℤ) ∈ r') := by
  have hw := hS.const_le
  have hsw := hS.space_le
  have cS : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    le_trans (by exact_mod_cast hx) hsw
  obtain ⟨hq2, hq3, hq4, hq5, hq6⟩ := hlow
  have hlen := h2q3ns3_sites_len μ (partTab+τ*sites) f sites
  obtain ⟨X, hX⟩ : ∃ X, X = (sites+1)*(nmax+2) := ⟨_, rfl⟩
  rw [← hX]
  have hXge : 100*sites+300 ≤ 250*X := by rw [hX]; nlinarith
  unfold h2q3ns3Leaf
  have f0_0 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 0 = r0 := by simp [frame]
  have f0_1 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 1 = z := by simp [frame]
  have f0_2 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 2 = f := by simp [frame]
  have f0_3 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).loc 3 = qa := by simp [frame]
  have m0 : (⟨frame [(r0 : ℤ),(z : ℤ),(f : ℤ),(qa : ℤ)], μ⟩ : State).mem = μ := rfl
  refine IEnds.setI (IPR.var f0_0) (by simp [Expr.cost]; ns3Omega) fun σ1 s1 sl1 sm1 => ?_
  have m1 : σ1.mem = μ := sm1.trans m0
  have f1_0 : σ1.loc 0 = r0 := by rw [sl1 0 (by ns3Omega)]; exact f0_0
  have f1_1 : σ1.loc 1 = z := by rw [sl1 1 (by ns3Omega)]; exact f0_1
  have f1_2 : σ1.loc 2 = f := by rw [sl1 2 (by ns3Omega)]; exact f0_2
  have f1_3 : σ1.loc 3 = qa := by rw [sl1 3 (by ns3Omega)]; exact f0_3
  have f1_4 : σ1.loc 4 = r0 := s1
  clear s1 sl1 sm1 m0
  try clear f0_0 f0_1 f0_2 f0_3 f0_4 f0_5 f0_6 f0_7 f0_8 f0_9 f0_10 f0_11 f0_12 f0_13 f0_14 f0_15 f0_16 f0_17 f0_18
  refine IEnds.setI (IPR.load (w := ((rd : ℕ) : ℤ)) (IPR.addN (IPR.var f1_4) (IPR.const (n := 1) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m1]; exact m_r0a) l_r0a) (by simp [Expr.cost]; ns3Omega) fun σ2 s2 sl2 sm2 => ?_
  have m2 : σ2.mem = μ := sm2.trans m1
  have f2_0 : σ2.loc 0 = r0 := by rw [sl2 0 (by ns3Omega)]; exact f1_0
  have f2_1 : σ2.loc 1 = z := by rw [sl2 1 (by ns3Omega)]; exact f1_1
  have f2_2 : σ2.loc 2 = f := by rw [sl2 2 (by ns3Omega)]; exact f1_2
  have f2_3 : σ2.loc 3 = qa := by rw [sl2 3 (by ns3Omega)]; exact f1_3
  have f2_4 : σ2.loc 4 = r0 := by rw [sl2 4 (by ns3Omega)]; exact f1_4
  have f2_5 : σ2.loc 5 = rd := s2
  clear s2 sl2 sm2 m1
  try clear f1_0 f1_1 f1_2 f1_3 f1_4 f1_5 f1_6 f1_7 f1_8 f1_9 f1_10 f1_11 f1_12 f1_13 f1_14 f1_15 f1_16 f1_17 f1_18
  refine IEnds.setI (IPR.load (w := ((sh : ℕ) : ℤ)) (IPR.addN (IPR.var f2_4) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m2]; exact m_r0b) l_r0b) (by simp [Expr.cost]; ns3Omega) fun σ3 s3 sl3 sm3 => ?_
  have m3 : σ3.mem = μ := sm3.trans m2
  have f3_0 : σ3.loc 0 = r0 := by rw [sl3 0 (by ns3Omega)]; exact f2_0
  have f3_1 : σ3.loc 1 = z := by rw [sl3 1 (by ns3Omega)]; exact f2_1
  have f3_2 : σ3.loc 2 = f := by rw [sl3 2 (by ns3Omega)]; exact f2_2
  have f3_3 : σ3.loc 3 = qa := by rw [sl3 3 (by ns3Omega)]; exact f2_3
  have f3_4 : σ3.loc 4 = r0 := by rw [sl3 4 (by ns3Omega)]; exact f2_4
  have f3_5 : σ3.loc 5 = rd := by rw [sl3 5 (by ns3Omega)]; exact f2_5
  have f3_6 : σ3.loc 6 = sh := s3
  clear s3 sl3 sm3 m2
  try clear f2_0 f2_1 f2_2 f2_3 f2_4 f2_5 f2_6 f2_7 f2_8 f2_9 f2_10 f2_11 f2_12 f2_13 f2_14 f2_15 f2_16 f2_17 f2_18
  refine IEnds.setI (IPR.load (w := ((dsc : ℕ) : ℤ)) (IPR.addN (IPR.var f3_5) (IPR.const (n := 2) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m3]; exact m_rda) l_rda) (by simp [Expr.cost]; ns3Omega) fun σ4 s4 sl4 sm4 => ?_
  have m4 : σ4.mem = μ := sm4.trans m3
  have f4_0 : σ4.loc 0 = r0 := by rw [sl4 0 (by ns3Omega)]; exact f3_0
  have f4_1 : σ4.loc 1 = z := by rw [sl4 1 (by ns3Omega)]; exact f3_1
  have f4_2 : σ4.loc 2 = f := by rw [sl4 2 (by ns3Omega)]; exact f3_2
  have f4_3 : σ4.loc 3 = qa := by rw [sl4 3 (by ns3Omega)]; exact f3_3
  have f4_4 : σ4.loc 4 = r0 := by rw [sl4 4 (by ns3Omega)]; exact f3_4
  have f4_5 : σ4.loc 5 = rd := by rw [sl4 5 (by ns3Omega)]; exact f3_5
  have f4_6 : σ4.loc 6 = sh := by rw [sl4 6 (by ns3Omega)]; exact f3_6
  have f4_7 : σ4.loc 7 = dsc := s4
  clear s4 sl4 sm4 m3
  try clear f3_0 f3_1 f3_2 f3_3 f3_4 f3_5 f3_6 f3_7 f3_8 f3_9 f3_10 f3_11 f3_12 f3_13 f3_14 f3_15 f3_16 f3_17 f3_18
  refine IEnds.setI (IPR.load (w := ((geo : ℕ) : ℤ)) (IPR.addN (IPR.var f4_5) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m4]; exact m_rdb) l_rdb) (by simp [Expr.cost]; ns3Omega) fun σ5 s5 sl5 sm5 => ?_
  have m5 : σ5.mem = μ := sm5.trans m4
  have f5_0 : σ5.loc 0 = r0 := by rw [sl5 0 (by ns3Omega)]; exact f4_0
  have f5_1 : σ5.loc 1 = z := by rw [sl5 1 (by ns3Omega)]; exact f4_1
  have f5_2 : σ5.loc 2 = f := by rw [sl5 2 (by ns3Omega)]; exact f4_2
  have f5_3 : σ5.loc 3 = qa := by rw [sl5 3 (by ns3Omega)]; exact f4_3
  have f5_4 : σ5.loc 4 = r0 := by rw [sl5 4 (by ns3Omega)]; exact f4_4
  have f5_5 : σ5.loc 5 = rd := by rw [sl5 5 (by ns3Omega)]; exact f4_5
  have f5_6 : σ5.loc 6 = sh := by rw [sl5 6 (by ns3Omega)]; exact f4_6
  have f5_7 : σ5.loc 7 = dsc := by rw [sl5 7 (by ns3Omega)]; exact f4_7
  have f5_8 : σ5.loc 8 = geo := s5
  clear s5 sl5 sm5 m4
  try clear f4_0 f4_1 f4_2 f4_3 f4_4 f4_5 f4_6 f4_7 f4_8 f4_9 f4_10 f4_11 f4_12 f4_13 f4_14 f4_15 f4_16 f4_17 f4_18
  refine IEnds.setI (IPR.load (w := ((sites : ℕ) : ℤ)) (IPR.var f5_7) (by ns3Omega) (by rw [m5]; exact m_dsc) l_dsc) (by simp [Expr.cost]; ns3Omega) fun σ6 s6 sl6 sm6 => ?_
  have m6 : σ6.mem = μ := sm6.trans m5
  have f6_0 : σ6.loc 0 = r0 := by rw [sl6 0 (by ns3Omega)]; exact f5_0
  have f6_1 : σ6.loc 1 = z := by rw [sl6 1 (by ns3Omega)]; exact f5_1
  have f6_2 : σ6.loc 2 = f := by rw [sl6 2 (by ns3Omega)]; exact f5_2
  have f6_3 : σ6.loc 3 = qa := by rw [sl6 3 (by ns3Omega)]; exact f5_3
  have f6_4 : σ6.loc 4 = r0 := by rw [sl6 4 (by ns3Omega)]; exact f5_4
  have f6_5 : σ6.loc 5 = rd := by rw [sl6 5 (by ns3Omega)]; exact f5_5
  have f6_6 : σ6.loc 6 = sh := by rw [sl6 6 (by ns3Omega)]; exact f5_6
  have f6_7 : σ6.loc 7 = dsc := by rw [sl6 7 (by ns3Omega)]; exact f5_7
  have f6_8 : σ6.loc 8 = geo := by rw [sl6 8 (by ns3Omega)]; exact f5_8
  have f6_9 : σ6.loc 9 = sites := s6
  clear s6 sl6 sm6 m5
  try clear f5_0 f5_1 f5_2 f5_3 f5_4 f5_5 f5_6 f5_7 f5_8 f5_9 f5_10 f5_11 f5_12 f5_13 f5_14 f5_15 f5_16 f5_17 f5_18
  refine IEnds.setI (IPR.load (w := ((qwTab : ℕ) : ℤ)) (IPR.addN (IPR.var f6_7) (IPR.const (n := 7) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m6]; exact m_qw) l_qw) (by simp [Expr.cost]; ns3Omega) fun σ7 s7 sl7 sm7 => ?_
  have m7 : σ7.mem = μ := sm7.trans m6
  have f7_0 : σ7.loc 0 = r0 := by rw [sl7 0 (by ns3Omega)]; exact f6_0
  have f7_1 : σ7.loc 1 = z := by rw [sl7 1 (by ns3Omega)]; exact f6_1
  have f7_2 : σ7.loc 2 = f := by rw [sl7 2 (by ns3Omega)]; exact f6_2
  have f7_3 : σ7.loc 3 = qa := by rw [sl7 3 (by ns3Omega)]; exact f6_3
  have f7_4 : σ7.loc 4 = r0 := by rw [sl7 4 (by ns3Omega)]; exact f6_4
  have f7_5 : σ7.loc 5 = rd := by rw [sl7 5 (by ns3Omega)]; exact f6_5
  have f7_6 : σ7.loc 6 = sh := by rw [sl7 6 (by ns3Omega)]; exact f6_6
  have f7_7 : σ7.loc 7 = dsc := by rw [sl7 7 (by ns3Omega)]; exact f6_7
  have f7_8 : σ7.loc 8 = geo := by rw [sl7 8 (by ns3Omega)]; exact f6_8
  have f7_9 : σ7.loc 9 = sites := by rw [sl7 9 (by ns3Omega)]; exact f6_9
  have f7_10 : σ7.loc 10 = qwTab := s7
  clear s7 sl7 sm7 m6
  try clear f6_0 f6_1 f6_2 f6_3 f6_4 f6_5 f6_6 f6_7 f6_8 f6_9 f6_10 f6_11 f6_12 f6_13 f6_14 f6_15 f6_16 f6_17 f6_18
  refine IEnds.setI (IPR.load (w := ((partTab : ℕ) : ℤ)) (IPR.addN (IPR.var f7_8) (IPR.const (n := 4) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m7]; exact m_pt) l_pt) (by simp [Expr.cost]; ns3Omega) fun σ8 s8 sl8 sm8 => ?_
  have m8 : σ8.mem = μ := sm8.trans m7
  have f8_0 : σ8.loc 0 = r0 := by rw [sl8 0 (by ns3Omega)]; exact f7_0
  have f8_1 : σ8.loc 1 = z := by rw [sl8 1 (by ns3Omega)]; exact f7_1
  have f8_2 : σ8.loc 2 = f := by rw [sl8 2 (by ns3Omega)]; exact f7_2
  have f8_3 : σ8.loc 3 = qa := by rw [sl8 3 (by ns3Omega)]; exact f7_3
  have f8_4 : σ8.loc 4 = r0 := by rw [sl8 4 (by ns3Omega)]; exact f7_4
  have f8_5 : σ8.loc 5 = rd := by rw [sl8 5 (by ns3Omega)]; exact f7_5
  have f8_6 : σ8.loc 6 = sh := by rw [sl8 6 (by ns3Omega)]; exact f7_6
  have f8_7 : σ8.loc 7 = dsc := by rw [sl8 7 (by ns3Omega)]; exact f7_7
  have f8_8 : σ8.loc 8 = geo := by rw [sl8 8 (by ns3Omega)]; exact f7_8
  have f8_9 : σ8.loc 9 = sites := by rw [sl8 9 (by ns3Omega)]; exact f7_9
  have f8_10 : σ8.loc 10 = qwTab := by rw [sl8 10 (by ns3Omega)]; exact f7_10
  have f8_11 : σ8.loc 11 = partTab := s8
  clear s8 sl8 sm8 m7
  try clear f7_0 f7_1 f7_2 f7_3 f7_4 f7_5 f7_6 f7_7 f7_8 f7_9 f7_10 f7_11 f7_12 f7_13 f7_14 f7_15 f7_16 f7_17 f7_18
  refine IEnds.setI (IPR.load (w := ((pickTab : ℕ) : ℤ)) (IPR.addN (IPR.var f8_8) (IPR.const (n := 5) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m8]; exact m_pk) l_pk) (by simp [Expr.cost]; ns3Omega) fun σ9 s9 sl9 sm9 => ?_
  have m9 : σ9.mem = μ := sm9.trans m8
  have f9_0 : σ9.loc 0 = r0 := by rw [sl9 0 (by ns3Omega)]; exact f8_0
  have f9_1 : σ9.loc 1 = z := by rw [sl9 1 (by ns3Omega)]; exact f8_1
  have f9_2 : σ9.loc 2 = f := by rw [sl9 2 (by ns3Omega)]; exact f8_2
  have f9_3 : σ9.loc 3 = qa := by rw [sl9 3 (by ns3Omega)]; exact f8_3
  have f9_4 : σ9.loc 4 = r0 := by rw [sl9 4 (by ns3Omega)]; exact f8_4
  have f9_5 : σ9.loc 5 = rd := by rw [sl9 5 (by ns3Omega)]; exact f8_5
  have f9_6 : σ9.loc 6 = sh := by rw [sl9 6 (by ns3Omega)]; exact f8_6
  have f9_7 : σ9.loc 7 = dsc := by rw [sl9 7 (by ns3Omega)]; exact f8_7
  have f9_8 : σ9.loc 8 = geo := by rw [sl9 8 (by ns3Omega)]; exact f8_8
  have f9_9 : σ9.loc 9 = sites := by rw [sl9 9 (by ns3Omega)]; exact f8_9
  have f9_10 : σ9.loc 10 = qwTab := by rw [sl9 10 (by ns3Omega)]; exact f8_10
  have f9_11 : σ9.loc 11 = partTab := by rw [sl9 11 (by ns3Omega)]; exact f8_11
  have f9_12 : σ9.loc 12 = pickTab := s9
  clear s9 sl9 sm9 m8
  try clear f8_0 f8_1 f8_2 f8_3 f8_4 f8_5 f8_6 f8_7 f8_8 f8_9 f8_10 f8_11 f8_12 f8_13 f8_14 f8_15 f8_16 f8_17 f8_18
  refine IEnds.setI (IPR.load (w := ((nmax : ℕ) : ℤ)) (IPR.addN (IPR.var f9_8) (IPR.const (n := 3) (by ns3Omega)) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m9]; exact m_nm) l_nm) (by simp [Expr.cost]; ns3Omega) fun σ10 s10 sl10 sm10 => ?_
  have m10 : σ10.mem = μ := sm10.trans m9
  have f10_0 : σ10.loc 0 = r0 := by rw [sl10 0 (by ns3Omega)]; exact f9_0
  have f10_1 : σ10.loc 1 = z := by rw [sl10 1 (by ns3Omega)]; exact f9_1
  have f10_2 : σ10.loc 2 = f := by rw [sl10 2 (by ns3Omega)]; exact f9_2
  have f10_3 : σ10.loc 3 = qa := by rw [sl10 3 (by ns3Omega)]; exact f9_3
  have f10_4 : σ10.loc 4 = r0 := by rw [sl10 4 (by ns3Omega)]; exact f9_4
  have f10_5 : σ10.loc 5 = rd := by rw [sl10 5 (by ns3Omega)]; exact f9_5
  have f10_6 : σ10.loc 6 = sh := by rw [sl10 6 (by ns3Omega)]; exact f9_6
  have f10_7 : σ10.loc 7 = dsc := by rw [sl10 7 (by ns3Omega)]; exact f9_7
  have f10_8 : σ10.loc 8 = geo := by rw [sl10 8 (by ns3Omega)]; exact f9_8
  have f10_9 : σ10.loc 9 = sites := by rw [sl10 9 (by ns3Omega)]; exact f9_9
  have f10_10 : σ10.loc 10 = qwTab := by rw [sl10 10 (by ns3Omega)]; exact f9_10
  have f10_11 : σ10.loc 11 = partTab := by rw [sl10 11 (by ns3Omega)]; exact f9_11
  have f10_12 : σ10.loc 12 = pickTab := by rw [sl10 12 (by ns3Omega)]; exact f9_12
  have f10_13 : σ10.loc 13 = nmax := s10
  clear s10 sl10 sm10 m9
  try clear f9_0 f9_1 f9_2 f9_3 f9_4 f9_5 f9_6 f9_7 f9_8 f9_9 f9_10 f9_11 f9_12 f9_13 f9_14 f9_15 f9_16 f9_17 f9_18
  refine IEnds.setI (IPR.load (w := ((F : ℕ) : ℤ)) (IPR.var f10_8) (by ns3Omega) (by rw [m10]; exact m_F) l_F) (by simp [Expr.cost]; ns3Omega) fun σ11 s11 sl11 sm11 => ?_
  have m11 : σ11.mem = μ := sm11.trans m10
  have f11_0 : σ11.loc 0 = r0 := by rw [sl11 0 (by ns3Omega)]; exact f10_0
  have f11_1 : σ11.loc 1 = z := by rw [sl11 1 (by ns3Omega)]; exact f10_1
  have f11_2 : σ11.loc 2 = f := by rw [sl11 2 (by ns3Omega)]; exact f10_2
  have f11_3 : σ11.loc 3 = qa := by rw [sl11 3 (by ns3Omega)]; exact f10_3
  have f11_4 : σ11.loc 4 = r0 := by rw [sl11 4 (by ns3Omega)]; exact f10_4
  have f11_5 : σ11.loc 5 = rd := by rw [sl11 5 (by ns3Omega)]; exact f10_5
  have f11_6 : σ11.loc 6 = sh := by rw [sl11 6 (by ns3Omega)]; exact f10_6
  have f11_7 : σ11.loc 7 = dsc := by rw [sl11 7 (by ns3Omega)]; exact f10_7
  have f11_8 : σ11.loc 8 = geo := by rw [sl11 8 (by ns3Omega)]; exact f10_8
  have f11_9 : σ11.loc 9 = sites := by rw [sl11 9 (by ns3Omega)]; exact f10_9
  have f11_10 : σ11.loc 10 = qwTab := by rw [sl11 10 (by ns3Omega)]; exact f10_10
  have f11_11 : σ11.loc 11 = partTab := by rw [sl11 11 (by ns3Omega)]; exact f10_11
  have f11_12 : σ11.loc 12 = pickTab := by rw [sl11 12 (by ns3Omega)]; exact f10_12
  have f11_13 : σ11.loc 13 = nmax := by rw [sl11 13 (by ns3Omega)]; exact f10_13
  have f11_14 : σ11.loc 14 = F := s11
  clear s11 sl11 sm11 m10
  try clear f10_0 f10_1 f10_2 f10_3 f10_4 f10_5 f10_6 f10_7 f10_8 f10_9 f10_10 f10_11 f10_12 f10_13 f10_14 f10_15 f10_16 f10_17 f10_18
  refine IEnds.setI (IPR.load (w := ((τ : ℕ) : ℤ)) (IPR.addN (IPR.var f11_12) (IPR.var f11_1) (cS _ (by ns3Omega))) (by ns3Omega) (by rw [m11]; exact m_tau) l_tau) (by simp [Expr.cost]; ns3Omega) fun σ12 s12 sl12 sm12 => ?_
  have m12 : σ12.mem = μ := sm12.trans m11
  have f12_0 : σ12.loc 0 = r0 := by rw [sl12 0 (by ns3Omega)]; exact f11_0
  have f12_1 : σ12.loc 1 = z := by rw [sl12 1 (by ns3Omega)]; exact f11_1
  have f12_2 : σ12.loc 2 = f := by rw [sl12 2 (by ns3Omega)]; exact f11_2
  have f12_3 : σ12.loc 3 = qa := by rw [sl12 3 (by ns3Omega)]; exact f11_3
  have f12_4 : σ12.loc 4 = r0 := by rw [sl12 4 (by ns3Omega)]; exact f11_4
  have f12_5 : σ12.loc 5 = rd := by rw [sl12 5 (by ns3Omega)]; exact f11_5
  have f12_6 : σ12.loc 6 = sh := by rw [sl12 6 (by ns3Omega)]; exact f11_6
  have f12_7 : σ12.loc 7 = dsc := by rw [sl12 7 (by ns3Omega)]; exact f11_7
  have f12_8 : σ12.loc 8 = geo := by rw [sl12 8 (by ns3Omega)]; exact f11_8
  have f12_9 : σ12.loc 9 = sites := by rw [sl12 9 (by ns3Omega)]; exact f11_9
  have f12_10 : σ12.loc 10 = qwTab := by rw [sl12 10 (by ns3Omega)]; exact f11_10
  have f12_11 : σ12.loc 11 = partTab := by rw [sl12 11 (by ns3Omega)]; exact f11_11
  have f12_12 : σ12.loc 12 = pickTab := by rw [sl12 12 (by ns3Omega)]; exact f11_12
  have f12_13 : σ12.loc 13 = nmax := by rw [sl12 13 (by ns3Omega)]; exact f11_13
  have f12_14 : σ12.loc 14 = F := by rw [sl12 14 (by ns3Omega)]; exact f11_14
  have f12_15 : σ12.loc 15 = τ := s12
  clear s12 sl12 sm12 m11
  try clear f11_0 f11_1 f11_2 f11_3 f11_4 f11_5 f11_6 f11_7 f11_8 f11_9 f11_10 f11_11 f11_12 f11_13 f11_14 f11_15 f11_16 f11_17 f11_18
  refine IEnds.setI (IPR.addN (IPR.var f12_11) (IPR.mulN (IPR.var f12_15) (IPR.var f12_9) (cS _ (by ns3Omega))) (cS _ (by ns3Omega))) (by simp [Expr.cost]; ns3Omega) fun σ13 s13 sl13 sm13 => ?_
  have m13 : σ13.mem = μ := sm13.trans m12
  have f13_0 : σ13.loc 0 = r0 := by rw [sl13 0 (by ns3Omega)]; exact f12_0
  have f13_1 : σ13.loc 1 = z := by rw [sl13 1 (by ns3Omega)]; exact f12_1
  have f13_2 : σ13.loc 2 = f := by rw [sl13 2 (by ns3Omega)]; exact f12_2
  have f13_3 : σ13.loc 3 = qa := by rw [sl13 3 (by ns3Omega)]; exact f12_3
  have f13_4 : σ13.loc 4 = r0 := by rw [sl13 4 (by ns3Omega)]; exact f12_4
  have f13_5 : σ13.loc 5 = rd := by rw [sl13 5 (by ns3Omega)]; exact f12_5
  have f13_6 : σ13.loc 6 = sh := by rw [sl13 6 (by ns3Omega)]; exact f12_6
  have f13_7 : σ13.loc 7 = dsc := by rw [sl13 7 (by ns3Omega)]; exact f12_7
  have f13_8 : σ13.loc 8 = geo := by rw [sl13 8 (by ns3Omega)]; exact f12_8
  have f13_9 : σ13.loc 9 = sites := by rw [sl13 9 (by ns3Omega)]; exact f12_9
  have f13_10 : σ13.loc 10 = qwTab := by rw [sl13 10 (by ns3Omega)]; exact f12_10
  have f13_11 : σ13.loc 11 = partTab := by rw [sl13 11 (by ns3Omega)]; exact f12_11
  have f13_12 : σ13.loc 12 = pickTab := by rw [sl13 12 (by ns3Omega)]; exact f12_12
  have f13_13 : σ13.loc 13 = nmax := by rw [sl13 13 (by ns3Omega)]; exact f12_13
  have f13_14 : σ13.loc 14 = F := by rw [sl13 14 (by ns3Omega)]; exact f12_14
  have f13_15 : σ13.loc 15 = τ := by rw [sl13 15 (by ns3Omega)]; exact f12_15
  have f13_16 : σ13.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := s13
  clear s13 sl13 sm13 m12
  try clear f12_0 f12_1 f12_2 f12_3 f12_4 f12_5 f12_6 f12_7 f12_8 f12_9 f12_10 f12_11 f12_12 f12_13 f12_14 f12_15 f12_16 f12_17 f12_18
  refine IEnds.setI (IPR.addN (IPR.var f13_10) (IPR.mulN (IPR.var f13_1) (IPR.var f13_9) (cS _ (by ns3Omega))) (cS _ (by ns3Omega))) (by simp [Expr.cost]; ns3Omega) fun σ14 s14 sl14 sm14 => ?_
  have m14 : σ14.mem = μ := sm14.trans m13
  have f14_0 : σ14.loc 0 = r0 := by rw [sl14 0 (by ns3Omega)]; exact f13_0
  have f14_1 : σ14.loc 1 = z := by rw [sl14 1 (by ns3Omega)]; exact f13_1
  have f14_2 : σ14.loc 2 = f := by rw [sl14 2 (by ns3Omega)]; exact f13_2
  have f14_3 : σ14.loc 3 = qa := by rw [sl14 3 (by ns3Omega)]; exact f13_3
  have f14_4 : σ14.loc 4 = r0 := by rw [sl14 4 (by ns3Omega)]; exact f13_4
  have f14_5 : σ14.loc 5 = rd := by rw [sl14 5 (by ns3Omega)]; exact f13_5
  have f14_6 : σ14.loc 6 = sh := by rw [sl14 6 (by ns3Omega)]; exact f13_6
  have f14_7 : σ14.loc 7 = dsc := by rw [sl14 7 (by ns3Omega)]; exact f13_7
  have f14_8 : σ14.loc 8 = geo := by rw [sl14 8 (by ns3Omega)]; exact f13_8
  have f14_9 : σ14.loc 9 = sites := by rw [sl14 9 (by ns3Omega)]; exact f13_9
  have f14_10 : σ14.loc 10 = qwTab := by rw [sl14 10 (by ns3Omega)]; exact f13_10
  have f14_11 : σ14.loc 11 = partTab := by rw [sl14 11 (by ns3Omega)]; exact f13_11
  have f14_12 : σ14.loc 12 = pickTab := by rw [sl14 12 (by ns3Omega)]; exact f13_12
  have f14_13 : σ14.loc 13 = nmax := by rw [sl14 13 (by ns3Omega)]; exact f13_13
  have f14_14 : σ14.loc 14 = F := by rw [sl14 14 (by ns3Omega)]; exact f13_14
  have f14_15 : σ14.loc 15 = τ := by rw [sl14 15 (by ns3Omega)]; exact f13_15
  have f14_16 : σ14.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := by rw [sl14 16 (by ns3Omega)]; exact f13_16
  have f14_17 : σ14.loc 17 = ((qwTab+z*sites : ℕ) : ℤ) := s14
  clear s14 sl14 sm14 m13
  try clear f13_0 f13_1 f13_2 f13_3 f13_4 f13_5 f13_6 f13_7 f13_8 f13_9 f13_10 f13_11 f13_12 f13_13 f13_14 f13_15 f13_16 f13_17 f13_18
  refine IEnds.setI (IPR.const (n := 0) (by ns3Omega)) (by simp [Expr.cost]; ns3Omega) fun σ15 s15 sl15 sm15 => ?_
  have m15 : σ15.mem = μ := sm15.trans m14
  have f15_0 : σ15.loc 0 = r0 := by rw [sl15 0 (by ns3Omega)]; exact f14_0
  have f15_1 : σ15.loc 1 = z := by rw [sl15 1 (by ns3Omega)]; exact f14_1
  have f15_2 : σ15.loc 2 = f := by rw [sl15 2 (by ns3Omega)]; exact f14_2
  have f15_3 : σ15.loc 3 = qa := by rw [sl15 3 (by ns3Omega)]; exact f14_3
  have f15_4 : σ15.loc 4 = r0 := by rw [sl15 4 (by ns3Omega)]; exact f14_4
  have f15_5 : σ15.loc 5 = rd := by rw [sl15 5 (by ns3Omega)]; exact f14_5
  have f15_6 : σ15.loc 6 = sh := by rw [sl15 6 (by ns3Omega)]; exact f14_6
  have f15_7 : σ15.loc 7 = dsc := by rw [sl15 7 (by ns3Omega)]; exact f14_7
  have f15_8 : σ15.loc 8 = geo := by rw [sl15 8 (by ns3Omega)]; exact f14_8
  have f15_9 : σ15.loc 9 = sites := by rw [sl15 9 (by ns3Omega)]; exact f14_9
  have f15_10 : σ15.loc 10 = qwTab := by rw [sl15 10 (by ns3Omega)]; exact f14_10
  have f15_11 : σ15.loc 11 = partTab := by rw [sl15 11 (by ns3Omega)]; exact f14_11
  have f15_12 : σ15.loc 12 = pickTab := by rw [sl15 12 (by ns3Omega)]; exact f14_12
  have f15_13 : σ15.loc 13 = nmax := by rw [sl15 13 (by ns3Omega)]; exact f14_13
  have f15_14 : σ15.loc 14 = F := by rw [sl15 14 (by ns3Omega)]; exact f14_14
  have f15_15 : σ15.loc 15 = τ := by rw [sl15 15 (by ns3Omega)]; exact f14_15
  have f15_16 : σ15.loc 16 = ((partTab+τ*sites : ℕ) : ℤ) := by rw [sl15 16 (by ns3Omega)]; exact f14_16
  have f15_17 : σ15.loc 17 = ((qwTab+z*sites : ℕ) : ℤ) := by rw [sl15 17 (by ns3Omega)]; exact f14_17
  have f15_18 : σ15.loc 18 = ((0 : ℕ) : ℤ) := s15
  clear s15 sl15 sm15 m14
  try clear f14_0 f14_1 f14_2 f14_3 f14_4 f14_5 f14_6 f14_7 f14_8 f14_9 f14_10 f14_11 f14_12 f14_13 f14_14 f14_15 f14_16 f14_17 f14_18
  have htl := h2q3ns3_tail (P := P) (d := d) (σ := σ15) (r := r) hS f15_1 f15_2 f15_3 f15_6 f15_9
    f15_13 f15_14 f15_16 f15_17 f15_18 (by ns3Omega) hrow hqw hdis1 hdis2
    (by rw [m15]; exact hsh) (by rw [m15]; exact hdis3) hbig
  refine htl.mono (by simp [Expr.cost]; ns3Omega) ?_
  rintro σ' r' ⟨h1, h2, h3, h4, h5⟩
  rw [m15] at h1 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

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
# H2 / Q3, owners select S4 `utest`: counting loops

A generic counting procedure `acc := 0; for i < n { body }; return acc` over `Sm` blocks:
registers `12` (counter) and `13` (accumulator); the body adds the flag `ff i` to `13`.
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

/-- The number of `i < n` with a set flag. -/
def nskCnt (ff : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => nskCnt ff i + ff i

theorem nskCnt_le (ff : ℕ → ℕ) (h : ∀ i, ff i ≤ 1) : ∀ n, nskCnt ff n ≤ n
  | 0 => le_rfl
  | i+1 => by have := nskCnt_le ff h i; have := h i; simp only [nskCnt]; omega

def nskCntProc (nreg : ℕ) (body : List Sm) : Stmt :=
  smStmt [.set 13 (k 0)] ;; (Stmt.for 12 (v nreg) (smStmt body) ;; smStmt [.set 0 (v 13)])

def NskCntInv (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (ff : ℕ → ℕ) (i : ℕ) (s : SlSt) : Prop :=
  (∀ x < vals.length, s.ρ x = vals.getD x 0) ∧ s.ρ 12 = i ∧ s.ρ 13 = nskCnt ff i ∧ s.μ = μ ∧
    s.r = r0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskCnt_iter {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} {ff : ℕ → ℕ} {body : List Sm}
    (hlen : vals.length ≤ 12)
    (hrun : ∀ i s, NskCntInv vals μ r0 ff i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = s.ρ 13 + ff i ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r) (n : ℕ) :
    ∀ j ≤ n, NskCntInv vals μ r0 ff j
      (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, NskCntInv, Sm.step_set', m3init, nskCnt, slEv]
    refine ⟨fun x hx => ?_, by simp, by simp, by first | rfl | trivial, by first | rfl | trivial⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨r12, r13, rfix, rm, rr⟩ := hrun j _ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [smIter, NskCntInv, Function.update_apply]
    refine ⟨fun x hx => ?_, by simp, ?_, by rw [rm]; exact h4, by rw [rr]; exact h5⟩
    · rw [if_neg (by omega), rfix x hx]; exact h1 x hx
    · rw [if_neg (by omega), r13, h3]; simp [nskCnt]

theorem nskCnt_imeets {p : ℕ} {nreg : ℕ} {body : List Sm} {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {ff : ℕ → ℕ} {n cb : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (nskCntProc nreg body))
    (hlen : vals.length ≤ 12) (hnreg : nreg < vals.length) (hn : vals.getD nreg 0 = n)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) (hdest : ∀ a ∈ body, a.dest ≠ some 12)
    (hrun : ∀ i s, NskCntInv vals μ r0 ff i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = s.ρ 13 + ff i ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r)
    (hok : ∀ i < n, ∀ s, NskCntInv vals μ r0 ff i s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ cb) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0 ((cb+14)*n+30)
      fun ret μ' r' => ret = ((nskCnt ff n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nskCnt_iter E hlen hrun n
  have hit0 : ∀ j ≤ n, ∀ x < vals.length, (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j).ρ x =
      vals.getD x 0 := fun j hj x hx => (hit j hj).1 x hx
  refine (m3proc3_imeets (d := d) E hB [.set 13 (k 0)] [.set 0 (v 13)] body 12 (v nreg) n vals μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hnw).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · exact hdest
  · intro j hj
    have := hit0 j hj nreg hnreg
    simp only [slRok, slEv, this, hn]; simp
  · intro j hj
    exact hok j hj _ (hit j hj.le)
  · simp [smOk, Sm.ok, slRok]
  · unfold m3cost
    simp only [smCost, Sm.cost, Expr.cost]
    have hb : ∀ j ∈ Finset.range n, (1 + smCost E body (smIter E body 12 (smRun E [.set 13 (k 0)]
        (m3init vals μ r0)) j) + 7) ≤ cb+8 := by
      intro j hj
      have := hcost (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j)
      omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, h12, h13, hm, hr⟩ := hit n le_rfl
    have e0 : ∀ s : SlSt, (smRun E [.set 0 (v 13)] s).ρ 0 = s.ρ 13 ∧
        (smRun E [.set 0 (v 13)] s).μ = s.μ ∧ (smRun E [.set 0 (v 13)] s).r = s.r := by
      intro s; simp [smRun, Sm.step_set', slEv]
    obtain ⟨q1, q2, q3⟩ := e0 (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) n)
    unfold m3fin at h1 h2 h3
    rw [q1, h13] at h1
    rw [q2, hm] at h2
    rw [q3, hr] at h3
    exact ⟨h1, h2, h3⟩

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
# H2 / Q3, owners select S4 `utest`: counting loops

A generic counting procedure `acc := 0; for i < n { body }; return acc` over `Sm` blocks:
registers `12` (counter) and `13` (accumulator); the body adds the flag `g i (s.ρ 13)` to `13`.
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

/-- The accumulator after `i` rounds of `acc := g i acc`, from `0`. -/
def nskAcc (g : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => g i (nskAcc g i)

def nskAccProc (nreg : ℕ) (body : List Sm) : Stmt :=
  smStmt [.set 13 (k 0)] ;; (Stmt.for 12 (v nreg) (smStmt body) ;; smStmt [.set 0 (v 13)])

def NskAccInv (vals : List ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (g : ℕ → ℕ → ℕ) (i : ℕ) (s : SlSt) : Prop :=
  (∀ x < vals.length, s.ρ x = vals.getD x 0) ∧ s.ρ 12 = i ∧ s.ρ 13 = nskAcc g i ∧ s.μ = μ ∧
    s.r = r0

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem nskAcc_iter {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} {g : ℕ → ℕ → ℕ} {body : List Sm}
    (n : ℕ) (hlen : vals.length ≤ 12)
    (hrun : ∀ i, i < n → ∀ s, NskAccInv vals μ r0 g i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = g i (s.ρ 13) ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r) :
    ∀ j ≤ n, NskAccInv vals μ r0 g j
      (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, NskAccInv, Sm.step_set', m3init, nskAcc, slEv]
    refine ⟨fun x hx => ?_, by simp, by simp, by first | rfl | trivial, by first | rfl | trivial⟩
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega)]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨r12, r13, rfix, rm, rr⟩ := hrun j (by omega) _ h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    simp only [smIter, NskAccInv, Function.update_apply]
    refine ⟨fun x hx => ?_, by simp, ?_, by rw [rm]; exact h4, by rw [rr]; exact h5⟩
    · rw [if_neg (by omega), rfix x hx]; exact h1 x hx
    · rw [if_neg (by omega), r13, h3]; simp [nskAcc]

theorem nskAcc_imeets {p : ℕ} {nreg : ℕ} {body : List Sm} {vals : List ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    {g : ℕ → ℕ → ℕ} {n cb : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (nskAccProc nreg body))
    (hlen : vals.length ≤ 12) (hnreg : nreg < vals.length) (hn : vals.getD nreg 0 = n)
    (hnB : n+1 ≤ B) (hnw : (n : ℤ) ≤ lim.word) (hdest : ∀ a ∈ body, a.dest ≠ some 12)
    (hrun : ∀ i, i < n → ∀ s, NskAccInv vals μ r0 g i s →
      (smRun E body s).ρ 12 = s.ρ 12 ∧ (smRun E body s).ρ 13 = g i (s.ρ 13) ∧
      (∀ x < vals.length, (smRun E body s).ρ x = s.ρ x) ∧ (smRun E body s).μ = s.μ ∧
      (smRun E body s).r = s.r)
    (hok : ∀ i < n, ∀ s, NskAccInv vals μ r0 g i s → smOk E lim P d B body s)
    (hcost : ∀ s, smCost E body s ≤ cb) :
    IMeets lim P p d (vals.map (fun z : ℕ => (z : ℤ))) μ r0 ((cb+14)*n+30)
      fun ret μ' r' => ret = ((nskAcc g n : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := nskAcc_iter E n hlen hrun
  have hit0 : ∀ j ≤ n, ∀ x < vals.length, (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j).ρ x =
      vals.getD x 0 := fun j hj x hx => (hit j hj).1 x hx
  refine (m3proc3_imeets (d := d) E hB [.set 13 (k 0)] [.set 0 (v 13)] body 12 (v nreg) n vals μ r0 hp
    ?_ ?_ ?_ ?_ ?_ hnw).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · exact hdest
  · intro j hj
    have := hit0 j hj nreg hnreg
    simp only [slRok, slEv, this, hn]; simp
  · intro j hj
    exact hok j hj _ (hit j hj.le)
  · simp [smOk, Sm.ok, slRok]
  · unfold m3cost
    simp only [smCost, Sm.cost, Expr.cost]
    have hb : ∀ j ∈ Finset.range n, (1 + smCost E body (smIter E body 12 (smRun E [.set 13 (k 0)]
        (m3init vals μ r0)) j) + 7) ≤ cb+8 := by
      intro j hj
      have := hcost (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) j)
      omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, h12, h13, hm, hr⟩ := hit n le_rfl
    have e0 : ∀ s : SlSt, (smRun E [.set 0 (v 13)] s).ρ 0 = s.ρ 13 ∧
        (smRun E [.set 0 (v 13)] s).μ = s.μ ∧ (smRun E [.set 0 (v 13)] s).r = s.r := by
      intro s; simp [smRun, Sm.step_set', slEv]
    obtain ⟨q1, q2, q3⟩ := e0 (smIter E body 12 (smRun E [.set 13 (k 0)] (m3init vals μ r0)) n)
    unfold m3fin at h1 h2 h3
    rw [q1, h13] at h1
    rw [q2, hm] at h2
    rw [q3, hr] at h3
    exact ⟨h1, h2, h3⟩

end

end

end Frontier
end APSPResearch

end
