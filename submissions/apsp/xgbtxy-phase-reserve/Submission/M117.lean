import Submission.M112
import Submission.M114
import Submission.M4
import Submission.M6
import Submission.M73
import Submission.M75
import Submission.M77
import Submission.M78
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
# H2 / Q3, samples P3 (`num`): the shift-subtract division

`div(N, D, m)` returns `⌊N/D⌋` for `N < D·2^m`, in `O(m)` steps and without forming more than
`2·D·2^m`. Frame `[N, D, m, i, W, rem, q]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3sDivRound : Stmt :=
  .set 5 (v 5 *' k 2) ;; .set 6 (v 6 *' k 2) ;;
  .ite (v 5 <' v 4) .skip (.set 5 (v 5 -' v 4) ;; .set 6 (v 6 +' k 1))

def h2q3sDivBody : Stmt :=
  .set 4 (v 1) ;; Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2)) ;;
  .set 5 (v 0) ;; .set 6 (k 0) ;;
  Stmt.for 3 (v 2) h2q3sDivRound ;;
  .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3sDivRound_iends {σ : State} {r : Set ℤ} {W rem q : ℕ} (hS : Std lim)
    (hrem : rem < W) (hq : q < W) (hw : ((2*W : ℕ) : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = W) (l5 : σ.loc 5 = rem) (l6 : σ.loc 6 = q) :
    IEnds lim P d h2q3sDivRound σ r 20 fun σ' r' =>
      σ'.loc 4 = σ.loc 4 ∧ σ'.loc 5 = ((2*rem % W : ℕ) : ℤ) ∧
      σ'.loc 6 = ((2*q + 2*rem / W : ℕ) : ℤ) ∧ (∀ y, (y < 5 ∨ 6 < y) → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hq2 : ((2*q : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*q ≤ 2*W)) hw
  have hr2 : ((2*rem : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*rem ≤ 2*W)) hw
  unfold h2q3sDivRound
  refine IEnds.setAtThen' ((2*rem : ℕ) : ℤ) (by simp [Expr.Safe, l5]; push_cast at hr2 ⊢; omega)
    (by simp [Expr.val, l5]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 5 ((2*rem : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  refine IEnds.setAtThen' ((2*q : ℕ) : ℤ) (by simp [Expr.Safe, h1, l6]; push_cast at hq2 ⊢; omega)
    (by simp [Expr.val, h1, l6]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ2, h2⟩ : ∃ σ2 : State, σ2 = ⟨Function.update σ1.loc 6 ((2*q : ℕ) : ℤ), σ1.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h2]
  have m4 : σ2.loc 4 = W := by simp [h2, h1, l4]
  have m5 : σ2.loc 5 = ((2*rem : ℕ) : ℤ) := by simp [h2, h1]
  have m6 : σ2.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h2]
  have fr : ∀ y, (y < 5 ∨ 6 < y) → σ2.loc y = σ.loc y := by
    intro y hy
    simp [h2, h1, Function.update_apply, show y ≠ 5 by omega, show y ≠ 6 by omega]
  have hmem : σ2.mem = σ.mem := by simp [h2, h1]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, m4, m5]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : 2*rem < W := by
      have := hc; simp [Cond.Holds, Expr.val, m4, m5] at this; exact_mod_cast this
    refine IEnds.skip ⟨by simp [m4, l4, h1, h2], ?_, ?_, fr, hmem, rfl⟩
    · rw [m5, Nat.mod_eq_of_lt this]
    · rw [m6, Nat.div_eq_of_lt this]; simp
  · intro hc
    have hge : W ≤ 2*rem := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, m4, m5]; exact_mod_cast (by omega : 2*rem < W)
    have hlt : 2*rem < 2*W := by omega
    have e1 : 2*rem % W = 2*rem - W := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have e2 : 2*rem / W = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hW0 : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W ≤ 2*W)) hw
    refine IEnds.setAtThen' (((2*rem - W : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m5]
      refine ⟨trivial, trivial, ?_⟩
      push_cast [Nat.cast_sub hge]; push_cast at hw; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, m4, m5]; push_cast [Nat.cast_sub hge]; ring
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 5 ((2*rem - W : ℕ) : ℤ), σ2.mem⟩ :=
      ⟨_, rfl⟩
    rw [← h3]
    have n6 : σ3.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h3, m6]
    refine IEnds.set (by simp [Expr.Safe, n6, abs_le]; push_cast at hq2 ⊢; constructor <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [h3, m4, l4, h1, h2], ?_, ?_, fun y hy => ?_, by simp [h3, hmem], rfl⟩
    · simp [h3, e1]
    · simp [Expr.val, n6, e2]
    · have hy5 : y ≠ 5 := by omega
      have hy6 : y ≠ 6 := by omega
      simp [h3, Function.update_apply, hy5, hy6, fr y hy]

theorem h2q3sDivPow_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim)
    (hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = D) :
    IEnds lim P d (Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2))) σ r (12*m+6) fun σ' r' =>
      σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧ σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) m 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simpa using l4, rfl, rfl⟩ ?_ ?_ ?_ hm (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : D*2^(j+1) ≤ D*2^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h5w : ((D*2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hWw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((D*2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((D*2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]; ring
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3sDivLoop_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = ((D*2^m : ℕ) : ℤ)) (l5 : σ.loc 5 = N) (l6 : σ.loc 6 = 0) :
    IEnds lim P d (Stmt.for 3 (v 2) h2q3sDivRound) σ r (28*m+6) fun σ' r' =>
      σ'.loc 6 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hW0 : 0 < D*2^m := by positivity
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧
      (∃ rem q : ℕ, σ'.loc 5 = rem ∧ σ'.loc 6 = q ∧ N*2^j = q*(D*2^m)+rem ∧ rem < D*2^m ∧
        q < 2^j) ∧ σ'.mem = σ.mem ∧ r' = r) m 20 ⟨by simpa using l2, by simpa using l4,
      ⟨N, 0, by simpa using l5, by simpa using l6, by simp, hN, by simp⟩, rfl, rfl⟩ ?_ ?_ ?_ hm
    (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    have h2j : 2^j ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hj.le
    have hqW : q < D*2^m := by nlinarith
    have key := h2q3sDivRound_iends (P := P) (d := d) (σ := σ') (r := r') (W := D*2^m)
      (rem := rem) (q := q) hS hrem hqW hw a4 a5 a6
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨b4, b5, b6, bf, bm, rfl⟩
    refine ⟨by rw [bf 3 (by omega)]; exact hc, by simp [bf 2 (by omega), a2],
      by simp [b4, a4], ⟨2*rem % (D*2^m), 2*q + 2*rem/(D*2^m), by simp [b5], by simp [b6], ?_, ?_, ?_⟩,
      by simp [bm, am], rfl⟩
    · have e := Nat.div_add_mod (2*rem) (D*2^m)
      rw [pow_succ]
      nlinarith
    · exact Nat.mod_lt _ hW0
    · have : 2*rem/(D*2^m) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hW0]; omega
      rw [pow_succ]; omega
  · rintro σ' r' hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    refine ⟨?_, am, rfl⟩
    rw [a6]
    congr 1
    symm
    apply Nat.div_eq_of_lt_le
    · have : q*D*2^m ≤ N*2^m := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    · have : N*2^m < (q+1)*D*2^m := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
  · rintro j σ' r' hj hc ⟨a2, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3sDiv_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : Std lim) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) :
    IEnds lim P d h2q3sDivBody σ r (40*(m+1)) fun σ' r' =>
      σ'.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS.const_le
  have hW : (D*2^m : ℕ) ≤ 2*(D*2^m) := by omega
  have hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW) hw
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by nlinarith [Nat.one_le_two_pow (n := m)] : D ≤ D*2^m)) hWw
  have hND : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN.le) hWw
  unfold h2q3sDivBody
  refine IEnds.setAtThen' (D : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, l1]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (12*m+6) (h2q3sDivPow_iends (σ := ⟨Function.update σ.loc 4 D, σ.mem⟩) (r := r)
    (N := N) (D := D) (m := m) hS hWw hm (by simp [l0]) (by simp [l1]) (by simp [l2]) (by simp))
    ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.setAtThen' (N : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, b0]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (28*m+6) (h2q3sDivLoop_iends (σ := ⟨Function.update (Function.update σ1.loc 5 N) 6 0, σ1.mem⟩)
    (r := r1) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [b2]) (by simp [b4]) (by simp)
    (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨c6, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c6], by simp [cm, bm], rfl⟩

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
# H2 / Q3, samples P3b (`consts`): `pwm(x, b, e) = x·b^e`

Frame `[x, b, e, i]`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bPwmBody : Stmt := Stmt.for 3 (v 2) (.set 0 (v 0 *' v 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3bPwmRound {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {x b e j : ℕ} (hS : Std lim)
    (hx : x = 0 ∨ ((x*b^e : ℕ) : ℤ) ≤ lim.word) (hb : 1 ≤ b) (hj : j < e)
    (l0 : frame l 0 = ((x*b^j : ℕ) : ℤ)) (l1 : frame l 1 = b) :
    IEnds lim P d (.set 0 (v 0 *' v 1)) ⟨frame l, μ⟩ r 6 fun σ' r' =>
      σ' = ⟨frame (setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r := by
  have h100 := hS.const_le
  have hle : x*b^(j+1) ≤ x*b^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hj)
  have hw : ((x*b^(j+1) : ℕ) : ℤ) ≤ lim.word := by
    rcases hx with rfl | hx
    · simp; omega
    · exact le_trans (by exact_mod_cast hle) hx
  have hv : ((x*b^j : ℕ) : ℤ) * b = ((x*b^(j+1) : ℕ) : ℤ) := by push_cast; ring
  refine IEnds.setTo (Q := fun σ' r' => σ' = ⟨frame (setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r)
    ((x*b^(j+1) : ℕ) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨rfl, rfl⟩
  · have e0 : l.getD 0 0 = ((x*b^j : ℕ) : ℤ) := l0
    have e1 : l.getD 1 0 = b := l1
    simp only [Expr.Safe, Expr.val, Op.eval, frame, e0, e1]
    refine ⟨trivial, trivial, ?_⟩
    rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hw
  · have e0 : l.getD 0 0 = ((x*b^j : ℕ) : ℤ) := l0
    have e1 : l.getD 1 0 = b := l1
    simp only [Expr.val, Op.eval, frame, e0, e1]; exact hv

theorem h2q3bPwm_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {x b e : ℕ} (hS : Std lim)
    (hP : P[addr]? = some h2q3bPwmBody) (hb : 1 ≤ b) (hx : x = 0 ∨ ((x*b^e : ℕ) : ℤ) ≤ lim.word)
    (he : (e : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(x : ℤ), (b : ℤ), (e : ℤ)] μ r (14*e+14)
      (fun ret μ' r' => ret = ((x*b^e : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  refine IMeets.of_body hP ?_
  unfold h2q3bPwmBody
  refine IEnds.mono (T := 14*e+14) (IEnds.forFrame (l0 := [(x : ℤ), (b : ℤ), (e : ℤ)]) (μ0 := μ)
    (r0 := r) (i := 3) (hi := v 2) (body := .set 0 (v 0 *' v 1))
    (Q := fun σ' r' => σ'.loc 0 = ((x*b^e : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = ((x*b^j : ℕ) : ℤ) ∧ frame l 1 = b ∧ frame l 2 = e ∧
      μ' = μ ∧ r' = r) e 6 ⟨?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ he (by simp [Expr.cost]; omega))
    le_rfl (fun _ _ h => h)
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, hμ, hr⟩
    rw [hμ, hr]
    refine (h2q3bPwmRound (P := P) (d := d) (l := l) (μ := μ) (r := r) (x := x) (b := b) (e := e)
      (j := j) hS hx hb hj a0 a1).mono le_rfl ?_
    rintro σ' r' ⟨rfl, rfl⟩
    refine ⟨setLocal l 0 ((x*b^(j+1) : ℕ) : ℤ), μ, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · simpa [frame_setLocal_get, frame] using hc
    · simp [frame_setLocal_get, frame]
    · simpa [frame_setLocal_get, frame] using a1
    · simpa [frame_setLocal_get, frame] using a2
  · rintro l μ' r' ⟨a0, a1, a2, hμ, hr⟩
    exact ⟨by simpa [frame] using a0, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (e : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]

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
# H2 / Q3, samples P3b (`consts`): `binom(a, b) = C(a, b)`

Frame `[a, b, c, i]`; `c := ⌊c (a-i) / (i+1)⌋` by `div` with `m = 2a`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bBinomRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 2 *' (v 0 -' v 3), v 3 +' k 1, v 0 +' v 0] 2

def h2q3bBinomBody (pDiv : ℕ) : Stmt :=
  .ite (v 0 <' v 1) (.set 0 (k 0))
    (.set 2 (k 1) ;; Stmt.for 3 (v 1) (h2q3bBinomRound pDiv) ;; .set 0 (v 2))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A call of `div` as an `IMeets`. -/
theorem h2q3bDiv_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim) (hD : 1 ≤ D)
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

theorem h2q3b_choose_step {a j : ℕ} (hj : j < a) :
    (a.choose j * (a-j)) / (j+1) = a.choose (j+1) := by
  have h := Nat.choose_succ_right_eq a j
  exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos _) h.symm

theorem h2q3b_choose_lt {a j : ℕ} (hj : j < a) :
    a.choose j * (a-j) < (j+1)*2^(a+a) := by
  have h1 : a.choose j ≤ 2^a := Nat.choose_le_two_pow _ _
  have h2 : a < 2^a := Nat.lt_two_pow_self
  have h3 : a.choose j * (a-j) ≤ 2^a * a := Nat.mul_le_mul h1 (by omega)
  have h4 : 2^a * a < 2^a * 2^a := Nat.mul_lt_mul_of_pos_left h2 (by positivity)
  have h5 : 2^(a+a) = 2^a*2^a := pow_add _ _ _
  rw [h5]
  nlinarith [Nat.one_le_two_pow (n := a)]

theorem h2q3bBinomRound_iends {pDiv a b j n : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth) (hj : j < b)
    (hba : b ≤ a) (han : a ≤ n) (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word)
    (l0 : frame l 0 = a) (l2 : frame l 2 = ((a.choose j : ℕ) : ℤ)) (l3 : frame l 3 = j) :
    IEnds lim P d (h2q3bBinomRound pDiv) ⟨frame l, μ⟩ r (100*(n+1)) fun σ' r' =>
      σ' = ⟨frame (setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r := by
  have h100 := hS.const_le
  have hja : j < a := by omega
  have hN := h2q3b_choose_lt hja
  have hw4 : 2*((j+1)*2^(a+a)) ≤ 2*((n+1)*4^n) := by
    have : 2^(a+a) ≤ 4^n := by
      calc 2^(a+a) = 4^a := by rw [← two_mul, pow_mul]; norm_num
        _ ≤ 4^n := Nat.pow_le_pow_right (by norm_num) han
    have : (j+1)*2^(a+a) ≤ (n+1)*4^n := Nat.mul_le_mul (by omega) this
    omega
  have hw' : ((2*((j+1)*2^(a+a)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hw4) hw
  have hNw : ((a.choose j * (a-j) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans (by exact_mod_cast (by omega : a.choose j * (a-j) ≤ 2*((j+1)*2^(a+a)))) hw'
  have hmw : (((a+a : ℕ)) : ℤ) ≤ lim.word := by
    have : a + a ≤ 2*((j+1)*2^(a+a)) := by
      have := Nat.lt_two_pow_self (n := a+a); nlinarith
    exact le_trans (by exact_mod_cast this) hw'
  have hcall := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r) hS
    (by omega : 1 ≤ j+1) hPd hN hw' hmw
  have e0 : l.getD 0 0 = (a : ℤ) := l0
  have e2 : l.getD 2 0 = ((a.choose j : ℕ) : ℤ) := l2
  have e3 : l.getD 3 0 = (j : ℤ) := l3
  have haw : (a : ℤ) + a ≤ lim.word := by exact_mod_cast hmw
  have hjw : (j : ℤ) + 1 ≤ lim.word := by
    have : (j:ℤ) + 1 ≤ a + a := by omega
    omega
  have hsub : ((a - j : ℕ) : ℤ) = (a : ℤ) - j := by push_cast [Nat.cast_sub hja.le]; ring
  have hv : (a.choose j : ℤ) * ((a : ℤ) - j) = ((a.choose j * (a-j) : ℕ) : ℤ) := by
    rw [Nat.cast_mul, hsub]
  unfold h2q3bBinomRound
  refine IEnds.callTo (l := l) (Q := fun σ' r' =>
      σ' = ⟨frame (setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ)), μ⟩ ∧ r' = r) hcall ⟨?_, ?_⟩ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e0, e2, e3]
      refine ⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_le]; constructor <;> omega
      · rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hNw
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3]
      refine ⟨trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> push_cast <;> omega
    · simp only [Expr.Safe, Expr.val, Op.eval, frame, e0]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_le]; constructor <;> omega
  · simp only [List.map_cons, List.map_nil, Expr.val, Op.eval, frame, e0, e2, e3]
    rw [hv]; push_cast; rfl
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    subst h2 h3
    refine ⟨?_, rfl⟩
    rw [h1, h2q3b_choose_step hja]

theorem h2q3bBinom_imeets {addr pDiv a b n : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bBinomBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (han : a ≤ n) (hw : ((2*((n+1)*4^n) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(a : ℤ), (b : ℤ)] μ r (200*(n+1)^2+40)
      (fun ret μ' r' => ret = ((a.choose b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  refine IMeets.of_body hP ?_
  unfold h2q3bBinomBody
  have hnw : (n : ℤ) ≤ lim.word := by
    have : n ≤ 2*((n+1)*4^n) := by nlinarith [Nat.one_le_pow n 4 (by norm_num)]
    exact le_trans (by exact_mod_cast this) hw
  have e0 : [(a : ℤ), (b : ℤ)].getD 0 0 = a := rfl
  have e1 : [(a : ℤ), (b : ℤ)].getD 1 0 = b := rfl
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have hab : a < b := by
      have : (a : ℤ) < b := by simpa [Cond.Holds, Expr.val, frame] using hc
      exact_mod_cast this
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl, rfl⟩
    simp [Expr.val, Nat.choose_eq_zero_of_lt hab]
  · have hba : b ≤ a := by
      by_contra hn; apply hc
      have : (a : ℤ) < b := by exact_mod_cast (by omega : a < b)
      simpa [Cond.Holds, Expr.val, frame] using this
    refine IEnds.setToThen (l := [(a : ℤ), (b : ℤ)]) 1 ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩
      trivial (by simp [Expr.cost]) ?_
    have hbn : b ≤ n := by omega
    have hbw : (b : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hbn) hnw
    refine IEnds.seq (100*(n+1)*n+100*n+130) (Q₁ := fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ frame l' 2 = ((a.choose b : ℕ) : ℤ) ∧ frame l' 0 = a ∧ r' = r) ?_ ?_ ?_
    · refine IEnds.forFrame (l0 := setLocal [(a : ℤ), (b : ℤ)] 2 1) (μ0 := μ) (r0 := r) (i := 3)
        (hi := v 1) (body := h2q3bBinomRound pDiv)
        (fun j l μ' r' => frame l 0 = a ∧ frame l 1 = b ∧ frame l 2 = ((a.choose j : ℕ) : ℤ) ∧
          μ' = μ ∧ r' = r) b (100*(n+1)) ⟨?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hbw ?_
      · simp [frame_setLocal_get, frame]
      · simp [frame_setLocal_get, frame]
      · simp [frame_setLocal_get, frame]
      · rintro j l μ' r' hj hc ⟨a0, a1, a2, hμ, hr⟩
        rw [hμ, hr]
        refine (h2q3bBinomRound_iends (P := P) (d := d) (pDiv := pDiv) (a := a) (b := b) (j := j)
          (n := n) (l := l) (μ := μ) (r := r) hS hPd hd hj hba han hw a0 a2 hc).mono le_rfl ?_
        rintro σ' r' ⟨rfl, rfl⟩
        refine ⟨setLocal l 2 ((a.choose (j+1) : ℕ) : ℤ), μ, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
        · simpa [frame_setLocal_get, frame] using hc
        · simpa [frame_setLocal_get, frame] using a0
        · simpa [frame_setLocal_get, frame] using a1
        · simp [frame_setLocal_get, frame]
      · rintro l μ' r' ⟨a0, a1, a2, hμ, hr⟩
        exact ⟨l, by rw [hμ], a2, a0, hr⟩
      · rintro j l μ' r' hj ⟨a0, a1, a2, hμ, hr⟩
        have e1 : l[1]?.getD 0 = (b : ℤ) := by simpa [frame] using a1
        refine ⟨?_, ?_, trivial⟩
        · simp [Expr.Safe, frame, e1]
        · simp [Expr.val, frame, e1]
      · simp only [Expr.cost]
        have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
        have hb2 : b*(100*(n+1)) ≤ n*(100*(n+1)) := Nat.mul_le_mul_right _ hbn
        nlinarith
    · rintro σ' r' ⟨l', rfl, a2, a0, rfl⟩
      have e2 : l'[2]?.getD 0 = ((a.choose b : ℕ) : ℤ) := by simpa [frame] using a2
      have hcb : ((a.choose b : ℕ) : ℤ) ≤ lim.word := by
        have : a.choose b ≤ 2*((n+1)*4^n) := by
          have h1 := Nat.choose_le_two_pow a b
          have h2 : 2^a ≤ 4^n := by
            calc 2^a ≤ 2^(2*n) := Nat.pow_le_pow_right (by norm_num) (by omega)
              _ = 4^n := by rw [pow_mul]; norm_num
          nlinarith
        exact le_trans (by exact_mod_cast this) hw
      have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
      refine IEnds.set (by simp [Expr.Safe, frame, e2] <;> exact hcb) trivial
        (by simp only [Cond.cost, Expr.cost]
            generalize 100*(n+1)*n+100*n = A at key ⊢
            generalize 200*(n+1)^2 = B at key ⊢
            omega) ?_
      refine ⟨?_, rfl, rfl⟩
      simp [Expr.val, frame, e2]
    · have key : 100*(n+1)*n+100*n+140 ≤ 200*(n+1)^2 := by nlinarith
      simp only [Cond.cost, Expr.cost]
      generalize 100*(n+1)*n+100*n = A at key ⊢
      generalize 200*(n+1)^2 = B at key ⊢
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
# H2 / Q3, samples P3b (`consts`): `bdiv(N, D) = ⌊N/D⌋`

Frame `[N, D, m, t, q]`. `t := D·2^m` is doubled while `t ≤ N`; then `div(N, D, m)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3bBdivBody (pDiv : ℕ) : Stmt :=
  .set 3 (v 1) ;; .set 2 (k 0) ;;
  .while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)) ;;
  .call pDiv [v 0, v 1, v 2] 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3bBdiv_exists (N D : ℕ) (hD : 1 ≤ D) : ∃ m, N < D*2^m :=
  ⟨N, by
    have := Nat.lt_two_pow_self (n := N)
    nlinarith [Nat.one_le_two_pow (n := N)]⟩

theorem h2q3bBdivLoop_iends {l0 : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {N D m : ℕ} (hS : Std lim)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hm1 : N < D*2^m) (hmin : ∀ i < m, D*2^i ≤ N)
    (a0 : frame l0 0 = N) (a1 : frame l0 1 = D) (a2 : frame l0 2 = 0) (a3 : frame l0 3 = D) :
    IEnds lim P d (.while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)))
      ⟨frame l0, μ⟩ r (30*m+10) fun σ' r' =>
      ∃ l, σ' = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = m ∧
        frame l 3 = ((D*2^m : ℕ) : ℤ) ∧ r' = r := by
  have h100 := hS.const_le
  have hN4' : (4 : ℤ) * N ≤ lim.word := by exact_mod_cast hN4
  refine IEnds.mono (T := m*(Cond.cost (v 3 <' v 0 +' k 1)+1+20)+(Cond.cost (v 3 <' v 0 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 3 <' v 0 +' k 1)
    (s := .set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1))
    (fun i σ r' => ∃ l, σ = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = i ∧
      frame l 3 = ((D*2^i : ℕ) : ℤ) ∧ r' = r) m 20 ⟨l0, rfl, a0, a1, by simpa using a2,
      by simpa using a3, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ r' hi ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have hle := hmin i hi
    have e0 : l.getD 0 0 = N := b0
    have e2 : l.getD 2 0 = i := b2
    have e3 : l.getD 3 0 = ((D*2^i : ℕ) : ℤ) := b3
    have hD2 : D*2^(i+1) ≤ 2*N := by rw [pow_succ]; nlinarith
    have hDi : ((D*2^i : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]; omega
    · have hv : ((D*2^i : ℕ) : ℤ) * ((2:ℕ):ℤ) = ((D*2^(i+1) : ℕ) : ℤ) := by push_cast; ring
      have hw2 : ((D*2^(i+1) : ℕ) : ℤ) ≤ lim.word := by
        have : D*2^(i+1) ≤ 4*N := by omega
        exact le_trans (by exact_mod_cast this) hN4
      refine IEnds.setToThen (l := l) (((D*2^(i+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3, hv]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hw2
      · simp only [Expr.val, Op.eval, frame, e3, hv]
      · have f2 : frame (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 = i := by
          simpa [frame_setLocal_get, frame] using b2
        have e2' : (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)).getD 2 0 = i := f2
        refine IEnds.setTo (l := setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) (x := 2) (((i+1 : ℕ)) : ℤ)
          ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, e2']
          refine ⟨trivial, by simp; omega, ?_⟩
          rw [abs_le]; push_cast
          have : (i : ℤ) + 1 ≤ lim.word := by
            have him : i + 1 ≤ m := hi
            have h1 : m ≤ D*2^m := by
              have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
            have h4 : D*2^m ≤ 4*N := by
              have := hmin (m-1) (by omega)
              have : D*2^m = 2*(D*2^(m-1)) := by
                rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
              omega
            have h6 : i + 1 ≤ 4*N := by omega
            have h7 : ((i+1 : ℕ) : ℤ) ≤ ((4*N : ℕ) : ℤ) := by exact_mod_cast h6
            push_cast at h7 hN4 ⊢
            omega
          constructor <;> omega
        · simp only [Expr.val, Op.eval, frame, e2']; push_cast; ring
        · refine ⟨setLocal (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 ((i+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
          · simpa [frame_setLocal_get, frame] using b0
          · simpa [frame_setLocal_get, frame] using b1
          · simp [frame_setLocal_get, frame]
          · simp [frame_setLocal_get, frame]
  · rintro σ r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0 : l.getD 0 0 = N := b0
    have e3 : l.getD 3 0 = ((D*2^m : ℕ) : ℤ) := b3
    have hDm : D*2^m ≤ 4*N ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · left
        have := hmin (m-1) (by omega)
        have : D*2^m = 2*(D*2^(m-1)) := by
          rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
        omega
    have hDw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := by
      rcases hDm with h | h
      · exact le_trans (by exact_mod_cast h) hN4
      · subst h; simp; exact le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, l, rfl, b0, b1, b2, b3, rfl⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; push_cast at hN4 ⊢; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]
      have : ¬ D*2^m < N+1 := by omega
      exact_mod_cast this

theorem h2q3bBdiv_imeets {addr pDiv N D M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : Std lim)
    (hP : P[addr]? = some (h2q3bBdivBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hD : 1 ≤ D) (hNM : N < 2^M)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(N : ℤ), (D : ℤ)] μ r (100*(M+1)+100)
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS.const_le
  classical
  have hex := h2q3bBdiv_exists N D hD
  have hm1 : N < D*2^(Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, D*2^i ≤ N := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmM : Nat.find hex ≤ M := by
    refine Nat.find_min' hex ?_
    have : 2^M ≤ D*2^M := Nat.le_mul_of_pos_left _ hD
    omega
  set m := Nat.find hex with hmdef
  have h4 : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hD2
    · have := hmin (m-1) (by omega)
      have h5 : 2*(D*2^m) = 4*(D*2^(m-1)) := by
        rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
      refine le_trans (by exact_mod_cast (by omega : 2*(D*2^m) ≤ 4*N)) hN4
  have hmw : (m : ℤ) ≤ lim.word := by
    have h1 : m ≤ D*2^m := by
      have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
    exact le_trans (by exact_mod_cast (by omega : m ≤ 2*(D*2^m))) h4
  refine IMeets.of_body hP ?_
  unfold h2q3bBdivBody
  have e0 : [(N : ℤ), (D : ℤ)].getD 0 0 = N := rfl
  have e1 : [(N : ℤ), (D : ℤ)].getD 1 0 = D := rfl
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
  refine IEnds.setToThen (l := [(N : ℤ), (D : ℤ)]) (D : ℤ) ⟨by simp [Expr.Safe, frame, e1] <;> exact hDw,
    by simp [Expr.val, frame, e1]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(N : ℤ), (D : ℤ)] 3 (D : ℤ)) (x := 2) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*m+10) (h2q3bBdivLoop_iends (P := P) (d := d) (r := r) (N := N) (D := D) (m := m)
    hS hN4 hD2 hD hm1 hmin ?_ ?_ ?_ ?_) ?_ ?_
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · rintro σ' r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0' : l.getD 0 0 = N := b0
    have e1' : l.getD 1 0 = D := b1
    have e2' : l.getD 2 0 = m := b2
    refine IEnds.callTo (l := l) (Q := fun σ'' r'' => σ''.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ''.mem = μ ∧ r'' = r')
      (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r') hS hD hPd hm1 h4 hmw)
      ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0', e1', e2']
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · simp [Expr.cost]; omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      simp [frame_setLocal_get, frame, h1]
  · simp [Expr.cost]; omega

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
# H2 / Q3, c1' `jobs`: divmod, weakened copies of `bdiv`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cjd_divRound_iends {σ : State} {r : Set ℤ} {W rem q : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrem : rem < W) (hq : q < W) (hw : ((2*W : ℕ) : ℤ) ≤ lim.word)
    (l4 : σ.loc 4 = W) (l5 : σ.loc 5 = rem) (l6 : σ.loc 6 = q) :
    IEnds lim P d h2q3sDivRound σ r 20 fun σ' r' =>
      σ'.loc 4 = σ.loc 4 ∧ σ'.loc 5 = ((2*rem % W : ℕ) : ℤ) ∧
      σ'.loc 6 = ((2*q + 2*rem / W : ℕ) : ℤ) ∧ (∀ y, (y < 5 ∨ 6 < y) → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  have hq2 : ((2*q : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*q ≤ 2*W)) hw
  have hr2 : ((2*rem : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : 2*rem ≤ 2*W)) hw
  unfold h2q3sDivRound
  refine IEnds.setAtThen' ((2*rem : ℕ) : ℤ) (by simp [Expr.Safe, l5]; push_cast at hr2 ⊢; omega)
    (by simp [Expr.val, l5]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 5 ((2*rem : ℕ) : ℤ), σ.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h1]
  refine IEnds.setAtThen' ((2*q : ℕ) : ℤ) (by simp [Expr.Safe, h1, l6]; push_cast at hq2 ⊢; omega)
    (by simp [Expr.val, h1, l6]; ring) (reads_reg rfl) (by simp [Expr.cost]) ?_
  obtain ⟨σ2, h2⟩ : ∃ σ2 : State, σ2 = ⟨Function.update σ1.loc 6 ((2*q : ℕ) : ℤ), σ1.mem⟩ :=
    ⟨_, rfl⟩
  rw [← h2]
  have m4 : σ2.loc 4 = W := by simp [h2, h1, l4]
  have m5 : σ2.loc 5 = ((2*rem : ℕ) : ℤ) := by simp [h2, h1]
  have m6 : σ2.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h2]
  have fr : ∀ y, (y < 5 ∨ 6 < y) → σ2.loc y = σ.loc y := by
    intro y hy
    simp [h2, h1, Function.update_apply, show y ≠ 5 by omega, show y ≠ 6 by omega]
  have hmem : σ2.mem = σ.mem := by simp [h2, h1]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, m4, m5]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have : 2*rem < W := by
      have := hc; simp [Cond.Holds, Expr.val, m4, m5] at this; exact_mod_cast this
    refine IEnds.skip ⟨by simp [m4, l4, h1, h2], ?_, ?_, fr, hmem, rfl⟩
    · rw [m5, Nat.mod_eq_of_lt this]
    · rw [m6, Nat.div_eq_of_lt this]; simp
  · intro hc
    have hge : W ≤ 2*rem := by
      by_contra hn; apply hc
      simp only [Cond.Holds, Expr.val, m4, m5]; exact_mod_cast (by omega : 2*rem < W)
    have hlt : 2*rem < 2*W := by omega
    have e1 : 2*rem % W = 2*rem - W := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    have e2 : 2*rem / W = 1 := by
      apply Nat.div_eq_of_lt_le <;> omega
    have hW0 : (W : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W ≤ 2*W)) hw
    refine IEnds.setAtThen' (((2*rem - W : ℕ)) : ℤ) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m4, m5]
      refine ⟨trivial, trivial, ?_⟩
      push_cast [Nat.cast_sub hge]; push_cast at hw; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, m4, m5]; push_cast [Nat.cast_sub hge]; ring
    obtain ⟨σ3, h3⟩ : ∃ σ3 : State, σ3 = ⟨Function.update σ2.loc 5 ((2*rem - W : ℕ) : ℤ), σ2.mem⟩ :=
      ⟨_, rfl⟩
    rw [← h3]
    have n6 : σ3.loc 6 = ((2*q : ℕ) : ℤ) := by simp [h3, m6]
    refine IEnds.set (by simp [Expr.Safe, n6, abs_le]; push_cast at hq2 ⊢; constructor <;> omega) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [h3, m4, l4, h1, h2], ?_, ?_, fun y hy => ?_, by simp [h3, hmem], rfl⟩
    · simp [h3, e1]
    · simp [Expr.val, n6, e2]
    · have hy5 : y ≠ 5 := by omega
      have hy6 : y ≠ 6 := by omega
      simp [h3, Function.update_apply, hy5, hy6, fr y hy]

theorem h2q3cjd_divPow_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = D) :
    IEnds lim P d (Stmt.for 3 (v 2) (.set 4 (v 4 *' k 2))) σ r (12*m+6) fun σ' r' =>
      σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧ σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = N ∧ σ'.loc 1 = D ∧ σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^j : ℕ) : ℤ) ∧
      σ'.mem = σ.mem ∧ r' = r) m 4 ⟨by simpa using l0, by simpa using l1, by simpa using l2,
      by simpa using l4, rfl, rfl⟩ ?_ ?_ ?_ hm (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a0, a1, a2, a4, am, rfl⟩
    have h5 : D*2^(j+1) ≤ D*2^m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h5w : ((D*2^(j+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h5) hWw
    have hsafe : (v 4 *' k 2).Safe lim σ' := by
      simp only [Expr.Safe, Expr.val, Op.eval, a4]
      refine ⟨trivial, by omega, ?_⟩
      have : ((D*2^j : ℕ) : ℤ) * ((2 : ℕ) : ℤ) = ((D*2^(j+1) : ℕ) : ℤ) := by push_cast; ring
      rw [this, abs_of_nonneg (Int.natCast_nonneg _)]; exact h5w
    refine IEnds.set hsafe (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], ?_, by simpa using am, rfl⟩
    simp [Expr.val, Op.eval, a4, pow_succ]; ring
  · rintro σ' r' hc ⟨a0, a1, a2, a4, am, rfl⟩
    exact ⟨a4, a0, a1, a2, am, rfl⟩
  · rintro j σ' r' hj hc ⟨a0, a1, a2, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3cjd_divLoop_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l2 : σ.loc 2 = m) (l4 : σ.loc 4 = ((D*2^m : ℕ) : ℤ)) (l5 : σ.loc 5 = N) (l6 : σ.loc 6 = 0) :
    IEnds lim P d (Stmt.for 3 (v 2) h2q3sDivRound) σ r (28*m+6) fun σ' r' =>
      σ'.loc 6 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hW0 : 0 < D*2^m := by positivity
  refine IEnds.for (i := 3) (hi := v 2)
    (fun j σ' r' => σ'.loc 2 = m ∧ σ'.loc 4 = ((D*2^m : ℕ) : ℤ) ∧
      (∃ rem q : ℕ, σ'.loc 5 = rem ∧ σ'.loc 6 = q ∧ N*2^j = q*(D*2^m)+rem ∧ rem < D*2^m ∧
        q < 2^j) ∧ σ'.mem = σ.mem ∧ r' = r) m 20 ⟨by simpa using l2, by simpa using l4,
      ⟨N, 0, by simpa using l5, by simpa using l6, by simp, hN, by simp⟩, rfl, rfl⟩ ?_ ?_ ?_ hm
    (by simp [Expr.cost]; omega)
  · rintro j σ' r' hj hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    have h2j : 2^j ≤ 2^m := Nat.pow_le_pow_right (by norm_num) hj.le
    have hqW : q < D*2^m := by nlinarith
    have key := h2q3cjd_divRound_iends (P := P) (d := d) (σ := σ') (r := r') (W := D*2^m)
      (rem := rem) (q := q) hS hrem hqW hw a4 a5 a6
    refine key.mono le_rfl ?_
    rintro σ'' r'' ⟨b4, b5, b6, bf, bm, rfl⟩
    refine ⟨by rw [bf 3 (by omega)]; exact hc, by simp [bf 2 (by omega), a2],
      by simp [b4, a4], ⟨2*rem % (D*2^m), 2*q + 2*rem/(D*2^m), by simp [b5], by simp [b6], ?_, ?_, ?_⟩,
      by simp [bm, am], rfl⟩
    · have e := Nat.div_add_mod (2*rem) (D*2^m)
      rw [pow_succ]
      nlinarith
    · exact Nat.mod_lt _ hW0
    · have : 2*rem/(D*2^m) < 2 := by
        rw [Nat.div_lt_iff_lt_mul hW0]; omega
      rw [pow_succ]; omega
  · rintro σ' r' hc ⟨a2, a4, ⟨rem, q, a5, a6, hE, hrem, hq⟩, am, rfl⟩
    refine ⟨?_, am, rfl⟩
    rw [a6]
    congr 1
    symm
    apply Nat.div_eq_of_lt_le
    · have : q*D*2^m ≤ N*2^m := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by positivity)
    · have : N*2^m < (q+1)*D*2^m := by nlinarith
      exact Nat.lt_of_mul_lt_mul_right this
  · rintro j σ' r' hj hc ⟨a2, -, -, am, rfl⟩
    exact ⟨trivial, by simpa [Expr.val] using a2, reads_reg rfl⟩

theorem h2q3cjd_div_iends {σ : State} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = N) (l1 : σ.loc 1 = D) (l2 : σ.loc 2 = m) :
    IEnds lim P d h2q3sDivBody σ r (40*(m+1)) fun σ' r' =>
      σ'.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have h100 := hS
  have hW : (D*2^m : ℕ) ≤ 2*(D*2^m) := by omega
  have hWw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW) hw
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by nlinarith [Nat.one_le_two_pow (n := m)] : D ≤ D*2^m)) hWw
  have hND : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN.le) hWw
  unfold h2q3sDivBody
  refine IEnds.setAtThen' (D : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, l1]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (12*m+6) (h2q3cjd_divPow_iends (σ := ⟨Function.update σ.loc 4 D, σ.mem⟩) (r := r)
    (N := N) (D := D) (m := m) hS hWw hm (by simp [l0]) (by simp [l1]) (by simp [l2]) (by simp))
    ?_ (by simp only [Expr.cost]; omega)
  rintro σ1 r1 ⟨b4, b0, b1, b2, bm, rfl⟩
  refine IEnds.setAtThen' (N : ℤ) (by simp [Expr.Safe]) (by simp [Expr.val, b0]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.seq (28*m+6) (h2q3cjd_divLoop_iends (σ := ⟨Function.update (Function.update σ1.loc 5 N) 6 0, σ1.mem⟩)
    (r := r1) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [b2]) (by simp [b4]) (by simp)
    (by simp)) ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨c6, cm, rfl⟩
  refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨by simp [Expr.val, c6], by simp [cm, bm], rfl⟩

/-- A call of `div` as an `IMeets`. -/
theorem h2q3cjd_bdivCall_imeets {pDiv N D m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : (100 : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hP : P[pDiv]? = some h2q3sDivBody) (hN : N < D*2^m)
    (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word) :
    IMeets lim P pDiv (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r (40*(m+1))
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  refine ⟨_, hP, ?_⟩
  refine (h2q3cjd_div_iends (P := P) (d := d+1) (σ := ⟨frame [(N : ℤ), (D : ℤ), (m : ℤ)], μ⟩)
    (r := r) (N := N) (D := D) (m := m) hS hD hN hw hm (by simp [frame]) (by simp [frame])
    (by simp [frame])).mono le_rfl ?_
  rintro σ1 r1 ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩


theorem h2q3cjd_bdiv_exists (N D : ℕ) (hD : 1 ≤ D) : ∃ m, N < D*2^m :=
  ⟨N, by
    have := Nat.lt_two_pow_self (n := N)
    nlinarith [Nat.one_le_two_pow (n := N)]⟩

theorem h2q3cjd_bdivLoop_iends {l0 : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {N D m : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) (hD : 1 ≤ D)
    (hm1 : N < D*2^m) (hmin : ∀ i < m, D*2^i ≤ N)
    (a0 : frame l0 0 = N) (a1 : frame l0 1 = D) (a2 : frame l0 2 = 0) (a3 : frame l0 3 = D) :
    IEnds lim P d (.while (v 3 <' v 0 +' k 1) (.set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1)))
      ⟨frame l0, μ⟩ r (30*m+10) fun σ' r' =>
      ∃ l, σ' = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = m ∧
        frame l 3 = ((D*2^m : ℕ) : ℤ) ∧ r' = r := by
  have h100 := hS
  have hN4' : (4 : ℤ) * N ≤ lim.word := by exact_mod_cast hN4
  refine IEnds.mono (T := m*(Cond.cost (v 3 <' v 0 +' k 1)+1+20)+(Cond.cost (v 3 <' v 0 +' k 1)+1))
    (IEnds.while (lim := lim) (P := P) (d := d) (c := v 3 <' v 0 +' k 1)
    (s := .set 3 (v 3 *' k 2) ;; .set 2 (v 2 +' k 1))
    (fun i σ r' => ∃ l, σ = ⟨frame l, μ⟩ ∧ frame l 0 = N ∧ frame l 1 = D ∧ frame l 2 = i ∧
      frame l 3 = ((D*2^i : ℕ) : ℤ) ∧ r' = r) m 20 ⟨l0, rfl, a0, a1, by simpa using a2,
      by simpa using a3, rfl⟩ ?_ ?_) (by simp [Cond.cost, Expr.cost]; omega) (fun _ _ h => h)
  · rintro i σ r' hi ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have hle := hmin i hi
    have e0 : l.getD 0 0 = N := b0
    have e2 : l.getD 2 0 = i := b2
    have e3 : l.getD 3 0 = ((D*2^i : ℕ) : ℤ) := b3
    have hD2 : D*2^(i+1) ≤ 2*N := by rw [pow_succ]; nlinarith
    have hDi : ((D*2^i : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]; omega
    · have hv : ((D*2^i : ℕ) : ℤ) * ((2:ℕ):ℤ) = ((D*2^(i+1) : ℕ) : ℤ) := by push_cast; ring
      have hw2 : ((D*2^(i+1) : ℕ) : ℤ) ≤ lim.word := by
        have : D*2^(i+1) ≤ 4*N := by omega
        exact le_trans (by exact_mod_cast this) hN4
      refine IEnds.setToThen (l := l) (((D*2^(i+1) : ℕ)) : ℤ) ⟨?_, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, frame, e3, hv]
        refine ⟨trivial, by simp; omega, ?_⟩
        rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hw2
      · simp only [Expr.val, Op.eval, frame, e3, hv]
      · have f2 : frame (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 = i := by
          simpa [frame_setLocal_get, frame] using b2
        have e2' : (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)).getD 2 0 = i := f2
        refine IEnds.setTo (l := setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) (x := 2) (((i+1 : ℕ)) : ℤ)
          ⟨?_, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
        · simp only [Expr.Safe, Expr.val, Op.eval, frame, e2']
          refine ⟨trivial, by simp; omega, ?_⟩
          rw [abs_le]; push_cast
          have : (i : ℤ) + 1 ≤ lim.word := by
            have him : i + 1 ≤ m := hi
            have h1 : m ≤ D*2^m := by
              have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
            have h4 : D*2^m ≤ 4*N := by
              have := hmin (m-1) (by omega)
              have : D*2^m = 2*(D*2^(m-1)) := by
                rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
              omega
            have h6 : i + 1 ≤ 4*N := by omega
            have h7 : ((i+1 : ℕ) : ℤ) ≤ ((4*N : ℕ) : ℤ) := by exact_mod_cast h6
            push_cast at h7 hN4 ⊢
            omega
          constructor <;> omega
        · simp only [Expr.val, Op.eval, frame, e2']; push_cast; ring
        · refine ⟨setLocal (setLocal l 3 ((D*2^(i+1) : ℕ) : ℤ)) 2 ((i+1 : ℕ) : ℤ), rfl, ?_, ?_, ?_, ?_, rfl⟩
          · simpa [frame_setLocal_get, frame] using b0
          · simpa [frame_setLocal_get, frame] using b1
          · simp [frame_setLocal_get, frame]
          · simp [frame_setLocal_get, frame]
  · rintro σ r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0 : l.getD 0 0 = N := b0
    have e3 : l.getD 3 0 = ((D*2^m : ℕ) : ℤ) := b3
    have hDm : D*2^m ≤ 4*N ∨ m = 0 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact Or.inr h0
      · left
        have := hmin (m-1) (by omega)
        have : D*2^m = 2*(D*2^(m-1)) := by
          rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
        omega
    have hDw : ((D*2^m : ℕ) : ℤ) ≤ lim.word := by
      rcases hDm with h | h
      · exact le_trans (by exact_mod_cast h) hN4
      · subst h; simp; exact le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
    refine ⟨?_, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, l, rfl, b0, b1, b2, b3, rfl⟩
    · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, e0, e3]
      refine ⟨trivial, trivial, by simp; omega, ?_⟩
      rw [abs_le]; push_cast at hN4 ⊢; constructor <;> omega
    · simp only [Cond.Holds, Expr.val, Op.eval, frame, e0, e3]
      have : ¬ D*2^m < N+1 := by omega
      exact_mod_cast this

theorem h2q3cjd_bdiv_imeets {addr pDiv N D M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hS : (100 : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3bBdivBody pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hD : 1 ≤ D) (hNM : N < 2^M)
    (hN4 : ((4*N : ℕ) : ℤ) ≤ lim.word) (hD2 : ((2*D : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P addr d [(N : ℤ), (D : ℤ)] μ r (100*(M+1)+100)
      (fun ret μ' r' => ret = ((N / D : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have h100 := hS
  classical
  have hex := h2q3cjd_bdiv_exists N D hD
  have hm1 : N < D*2^(Nat.find hex) := Nat.find_spec hex
  have hmin : ∀ i < Nat.find hex, D*2^i ≤ N := fun i hi => by
    have := Nat.find_min hex hi; omega
  have hmM : Nat.find hex ≤ M := by
    refine Nat.find_min' hex ?_
    have : 2^M ≤ D*2^M := Nat.le_mul_of_pos_left _ hD
    omega
  set m := Nat.find hex with hmdef
  have h4 : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0]; simpa using hD2
    · have := hmin (m-1) (by omega)
      have h5 : 2*(D*2^m) = 4*(D*2^(m-1)) := by
        rw [show m = (m-1)+1 by omega, pow_succ]; simp; ring
      refine le_trans (by exact_mod_cast (by omega : 2*(D*2^m) ≤ 4*N)) hN4
  have hmw : (m : ℤ) ≤ lim.word := by
    have h1 : m ≤ D*2^m := by
      have := Nat.lt_two_pow_self (n := m); nlinarith [Nat.one_le_two_pow (n := m)]
    exact le_trans (by exact_mod_cast (by omega : m ≤ 2*(D*2^m))) h4
  refine IMeets.of_body hP ?_
  unfold h2q3bBdivBody
  have e0 : [(N : ℤ), (D : ℤ)].getD 0 0 = N := rfl
  have e1 : [(N : ℤ), (D : ℤ)].getD 1 0 = D := rfl
  have hDw : (D : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : D ≤ 2*D)) hD2
  refine IEnds.setToThen (l := [(N : ℤ), (D : ℤ)]) (D : ℤ) ⟨by simp [Expr.Safe, frame, e1] <;> exact hDw,
    by simp [Expr.val, frame, e1]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(N : ℤ), (D : ℤ)] 3 (D : ℤ)) (x := 2) 0
    ⟨by simp [Expr.Safe]; omega, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (30*m+10) (h2q3cjd_bdivLoop_iends (P := P) (d := d) (r := r) (N := N) (D := D) (m := m)
    hS hN4 hD2 hD hm1 hmin ?_ ?_ ?_ ?_) ?_ ?_
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · simp [frame_setLocal_get, frame]
  · rintro σ' r' ⟨l, rfl, b0, b1, b2, b3, rfl⟩
    have e0' : l.getD 0 0 = N := b0
    have e1' : l.getD 1 0 = D := b1
    have e2' : l.getD 2 0 = m := b2
    refine IEnds.callTo (l := l) (Q := fun σ'' r'' => σ''.loc 0 = ((N / D : ℕ) : ℤ) ∧ σ''.mem = μ ∧ r'' = r')
      (h2q3cjd_bdivCall_imeets (lim := lim) (P := P) (d := d) (μ := μ) (r := r') hS hD hPd hm1 h4 hmw)
      ⟨?_, ?_⟩ ?_ hd ?_ ?_
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> simp [Expr.Safe]
    · simp only [List.map_cons, List.map_nil, Expr.val, frame, e0', e1', e2']
    · intro e he
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
      rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
    · simp [Expr.cost]; omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨?_, h2, h3⟩
      simp [frame_setLocal_get, frame, h1]
  · simp [Expr.cost]; omega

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
# H2 / Q3, c1' `jobs`: the division procedure `frontierH2Q3CJ_divmod`
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3cjdDivmod : H2Q3CJDivmod where
  lib := fun base => [h2q3bBdivBody (base+1), h2q3sDivBody]
  entry := 0
  C := 300
  depth := 1
  spec base P hInst lim d mem live a b hb hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3bBdivBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have h1 : P[base+1]? = some h2q3sDivBody := by
      rw [hInst 1 (by simp)]; simp
    have hNM : a < 2^(Nat.log 2 a+1) := Nat.lt_pow_succ_log_self (by norm_num) a
    have hlog : Nat.log 2 a ≤ Nat.log 2 (a+1) := Nat.log_mono_right (by omega)
    refine (h2q3cjd_bdiv_imeets (lim := lim) (P := P) (d := d) (addr := base+0) (pDiv := base+1)
      (N := a) (D := b) (M := Nat.log 2 a+1) (μ := mem) (r := live) h100 h0 h1 (by omega) hb hNM
      ?_ ?_).mono ?_ (fun _ _ _ h => h)
    · exact le_trans (by exact_mod_cast (by omega : 4*a ≤ 4*a+4*b)) hw
    · exact le_trans (by exact_mod_cast (by omega : 2*b ≤ 4*a+4*b)) hw
    · omega

theorem frontierH2Q3CJ_divmod_done : Nonempty H2Q3CJDivmod := ⟨h2q3cjdDivmod⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): interfaces of the two pure procedures

Both are memory-free `H2QS.IMeets` procedures (like `H2Q3CJDivmod`): they neither read nor write
memory (`μ' = mem`, `live' = live`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The arena quantities of a tile shape, placed at `0`. `[rows, inner, cols, rank, d, sel]`: result
`sel = 0`: `endAddress+1` (`= h2q3cjSpan`); otherwise `outputWork+selectorTraceOffset (rows*cols)
rank d` (the constant part of `h2q3cjOffW`). -/
structure H2Q3CJArena where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (rows inner cols rank dep sel : ℕ),
    1 ≤ rows → 1 ≤ inner → 1 ≤ cols → 1 ≤ rank →
    d+depth ≤ lim.depth → (100:ℤ) ≤ lim.word →
    ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
      rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word →
    H2QS.IMeets lim P (base+entry) d
      [(rows : ℤ),(inner : ℤ),(cols : ℤ),(rank : ℤ),(dep : ℤ),(sel : ℤ)] mem live (C*(dep+1))
      fun ret μ' live' =>
        ret = (if sel = 0 then (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
          else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
            selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = mem ∧ live' = live

/-- The output index `h2q3cjOIdx R C d a b`: `[R, C, d, a, b]` (here `R, C` are the entry's
`rows, cols`, `d` the depth), for `1 ≤ R`, `1 ≤ C`, `a < R^d`, `b < C^d`. Uses the division
procedure `Dv` (its library is part of `lib`; take `Dv := h2q3cjdDivmod`). -/
structure H2Q3CJOidx where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (R Cc dep a b : ℕ),
    1 ≤ R → 1 ≤ Cc → a < R^dep → b < Cc^dep → d+depth ≤ lim.depth → (100:ℤ) ≤ lim.word →
    ((4*(a+b+R+Cc+(R*Cc)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word →
    H2QS.IMeets lim P (base+entry) d [(R : ℤ),(Cc : ℤ),(dep : ℤ),(a : ℤ),(b : ℤ)] mem live
      (C*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
      fun ret μ' live' => ret = (h2q3cjOIdx R Cc dep a b : ℕ) ∧ μ' = mem ∧ live' = live

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the program

Frame `[b, r, fr]`; `pA`, `pO` the arena and output-index procedures. Registers:
```
3 ra, 4 ct, 5 zt, 6 rr, 7 L, 8 jp, 9 gt, 10 ro, 11 rd, 12 da, 13 ctx, 14 n   (prologue loads)
15 pw, 16 lg (log₂ n), 17 w = W·(lg+2)
menu at fr: [rows, inner, cols, rank, scale] per entry (literals)
18 width, 19 counter, 20 tmp ; 21 stage, 22 base, 23 bank, 24 P, 25 req, 26 lt, 27 spc, 28 al, 29 rec
main loop (counter 30, jobs in reverse: 31 j = L-1-t):
 32 e, 33 d, 34 c, 35 qp, 36 rp, 37 m, 38 rows, 39 inner, 40 cols, 41 rank, 42 scale, 43 div,
 44 counter, 45 pw, 46 lg, 47 bits, 48 span, 49 ob, 50 blk, 51 Pj, 52 st, 53 meta, 54 bj,
 55 ofc, 56 counter, 57 a, 58 b, 59 oidx
epilogue: the record at `rec = 29`.
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The prologue loads (`ra, ct, zt, rr, L, jp, gt, ro, rd, da, ctx, n`). -/
def h2q3cjlPro1 : List Sl :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 1 +' k 2), .ld 5 (v 1 +' k 3), .ld 6 (v 3 +' k 1),
   .ld 7 (v 3 +' k 2), .ld 8 (v 3 +' k 3), .ld 9 (v 3 +' k 4), .ld 10 (v 6 +' k 1),
   .ld 11 (v 10 +' k 1), .ld 12 (v 11 +' k 1), .ld 13 (v 12 +' k 1), .ld 14 (v 13)]

/-- `lg := ⌊log₂ t⌋` (`t ≥ 1`) by doubling `pw`. -/
def h2q3cjlLog (pw lg t : ℕ) : Stmt :=
  slStmt [.set pw (k 1), .set lg (k 0)] ;;
  .while (v pw *' k 2 <' v t +' k 1) (slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])

/-- The menu literals: `[rows, inner, cols, rank, scale]` at `fr+5i`. -/
def h2q3cjlMenu : List SelectorArenaMenuAction → ℕ → List Sl
  | [], _ => []
  | t :: ts, i =>
    [.st (v 2 +' k (5*i)) (k t.rows), .st (v 2 +' k (5*i+1)) (k t.inner),
     .st (v 2 +' k (5*i+2)) (k t.cols), .st (v 2 +' k (5*i+3)) (k t.rank),
     .st (v 2 +' k (5*i+4)) (k t.formula.scale.toNat)] ++ h2q3cjlMenu ts (i+1)

/-- `width := Σ cnt` (counter 19). -/
def h2q3cjlWid : Stmt :=
  Stmt.for 19 (v 7) (slStmt [.ld 20 (v 4 +' k 3 *' v 19), .set 18 (v 18 +' v 20)])

/-- `w`, the scalars of the layout. -/
def h2q3cjlPro2 (W : ℕ) : List Sl := [.set 17 (k W *' (v 16 +' k 2))]

def h2q3cjlPro3 (len : ℕ) : List Sl :=
  [.set 21 (k 128 +' k 2 *' v 18), .set 22 (v 21 +' v 18), .set 23 (v 22 +' k 11 *' v 7),
   .set 24 (v 23 +' v 18), .set 25 (v 21), .set 26 (v 2 +' k (5*len)),
   .set 27 (v 26 +' k 2 *' v 7), .set 28 (v 27 +' k 20 *' v 7), .set 29 (v 28 +' v 18)]

/-- The job's shape numbers. -/
def h2q3cjlA1 : List Sl :=
  [.set 31 (v 7 -' k 1 -' v 30), .ld 32 (v 9 +' k 4 *' v 31), .ld 33 (v 9 +' k 4 *' v 31 +' k 1),
   .ld 34 (v 4 +' k 3 *' v 31), .ld 35 (v 4 +' k 3 *' v 31 +' k 1),
   .ld 36 (v 4 +' k 3 *' v 31 +' k 2), .set 37 (v 2 +' k 5 *' v 32),
   .ld 38 (v 37), .ld 39 (v 37 +' k 1), .ld 40 (v 37 +' k 2), .ld 41 (v 37 +' k 3),
   .ld 42 (v 37 +' k 4), .set 43 (k 1)]

/-- `div := scale^d`. -/
def h2q3cjlPow : Stmt := Stmt.for 44 (v 33) (slStmt [.set 43 (v 43 *' v 42)])

/-- `bits := w-2-lg`, truncated. -/
def h2q3cjlBits : Stmt :=
  .ite (v 46 +' k 2 <' v 17 +' k 1) (.set 47 (v 17 -' k 2 -' v 46)) (.set 47 (k 0))

/-- The arena calls, the block, and the 20 spec words and the list record of the job. -/
def h2q3cjlA2 (pA : ℕ) : List Sl :=
  [.call pA [v 38, v 39, v 40, v 41, v 33, k 0] 48, .call pA [v 38, v 39, v 40, v 41, v 33, k 1] 49,
   .set 50 (v 34 +' k 6 +' v 47 +' v 48), .set 51 (v 24),
   .set 52 (v 51 +' v 34 +' k 6 +' v 47), .set 25 (v 25 -' k 2 *' v 34),
   .set 53 (v 52 +' k 2 +' v 41 *' (v 38 *' v 39 +' v 39 *' v 40 +' v 38 *' v 40)),
   .set 54 (v 22 +' k 11 *' v 31),
   .st (v 27 +' k 20 *' v 31) (v 54), .st (v 27 +' k 20 *' v 31 +' k 1) (v 53),
   .st (v 27 +' k 20 *' v 31 +' k 2) (v 51), .st (v 27 +' k 20 *' v 31 +' k 3) (v 23),
   .st (v 27 +' k 20 *' v 31 +' k 4) (k 0), .st (v 27 +' k 20 *' v 31 +' k 5) (v 25),
   .st (v 27 +' k 20 *' v 31 +' k 6) (v 25 +' v 34), .st (v 27 +' k 20 *' v 31 +' k 7) (v 34),
   .st (v 27 +' k 20 *' v 31 +' k 8) (v 43), .st (v 27 +' k 20 *' v 31 +' k 9) (v 47),
   .st (v 27 +' k 20 *' v 31 +' k 10) (v 51 +' v 34 +' k 6),
   .st (v 27 +' k 20 *' v 31 +' k 11) (v 51 +' v 34),
   .st (v 27 +' k 20 *' v 31 +' k 12) (v 52), .st (v 27 +' k 20 *' v 31 +' k 13) (v 33),
   .st (v 27 +' k 20 *' v 31 +' k 14) (v 38), .st (v 27 +' k 20 *' v 31 +' k 15) (v 39),
   .st (v 27 +' k 20 *' v 31 +' k 16) (v 40), .st (v 27 +' k 20 *' v 31 +' k 17) (v 41),
   .st (v 27 +' k 20 *' v 31 +' k 18) (v 32), .st (v 27 +' k 20 *' v 31 +' k 19) (v 21),
   .st (v 26 +' k 2 *' v 31) (v 35), .st (v 26 +' k 2 *' v 31 +' k 1) (v 28),
   .set 55 (v 52 +' v 49)]

/-- The offset words of one job: `op[i] = ofc+OIdx(rows, cols, d, a, b)`. -/
def h2q3cjlOff (pO : ℕ) : Stmt :=
  Stmt.for 56 (v 34) (slStmt [.ld 57 (v 36 +' k 2 *' v 56), .ld 58 (v 36 +' k 2 *' v 56 +' k 1),
    .call pO [v 38, v 40, v 33, v 57, v 58] 59, .st (v 28 +' v 56) (v 55 +' v 59)])

def h2q3cjlA3 : List Sl := [.set 28 (v 28 +' v 34), .set 24 (v 24 +' v 50)]

/-- One round of the main loop. -/
def h2q3cjlRound (pA pO : ℕ) : Stmt :=
  slStmt h2q3cjlA1 ;; h2q3cjlPow ;; h2q3cjlLog 45 46 43 ;; h2q3cjlBits ;;
  slStmt (h2q3cjlA2 pA) ;; h2q3cjlOff pO ;; slStmt h2q3cjlA3

/-- The record `[fr', rr, jp, lt, zt, spc, w, L, base, hi, stage, width]` at `rec` and the exit. -/
def h2q3cjlEpi : List Sl :=
  [.st (v 29) (v 29 +' k 12), .st (v 29 +' k 1) (v 6), .st (v 29 +' k 2) (v 8),
   .st (v 29 +' k 3) (v 26), .st (v 29 +' k 4) (v 5), .st (v 29 +' k 5) (v 27),
   .st (v 29 +' k 6) (v 17), .st (v 29 +' k 7) (v 7), .st (v 29 +' k 8) (v 22),
   .st (v 29 +' k 9) (v 24), .st (v 29 +' k 10) (v 21), .st (v 29 +' k 11) (v 18),
   .set 0 (v 29)]

/-- The program of the stage. -/
def h2q3cjlBody (W : ℕ) (Mn : H2MMenu) (pA pO : ℕ) : Stmt :=
  slStmt h2q3cjlPro1 ;; h2q3cjlLog 15 16 14 ;; slStmt (h2q3cjlPro2 W) ;;
  slStmt (h2q3cjlMenu Mn.tiles 0) ;; .set 18 (k 0) ;; h2q3cjlWid ;;
  slStmt (h2q3cjlPro3 Mn.tiles.length) ;;
  Stmt.for 30 (v 7) (h2q3cjlRound pA pO) ;;
  slStmt h2q3cjlEpi

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the power loop `div := scale^d`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Pow

variable {lim : Limits} {P : Program} {d : ℕ}

def h2q3cjlPowBody : List Sl := [.set 43 (v 43 *' v 42)]

theorem h2q3cjlPow_iter (s : SlSt) (D sc : ℕ) (hd : s.ρ 33 = D) (hs : s.ρ 42 = sc)
    (h1 : s.ρ 43 = 1) : ∀ j, slIter (fun _ _ => 0) h2q3cjlPowBody 44 s j =
      { s with ρ := Function.update (Function.update s.ρ 43 (sc^j)) 44 j }
  | 0 => by
      simp only [slIter, pow_zero, SlSt.mk.injEq, and_true, true_and]
      funext x
      by_cases h : x = 44 <;> by_cases h' : x = 43 <;> simp_all [Function.update_apply]
  | j+1 => by
      rw [slIter, h2q3cjlPow_iter s D sc hd hs h1 j]
      simp only [h2q3cjlPowBody, slRun, Sl.step, slEv, SlSt.mk.injEq, and_true, true_and]
      funext x
      by_cases h : x = 44
      · subst h; simp [Function.update_apply]
      · by_cases h' : x = 43
        · subst h'; simp [Function.update_apply, hs, pow_succ]
        · simp [Function.update_apply, h, h']

theorem h2q3cjlPow_iends (s : SlSt) {D sc B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : s.ρ 33 = D)
    (hs : s.ρ 42 = sc) (h1 : s.ρ 43 = 1) (hDB : D ≤ B) (hsc : ∀ i ≤ D, sc^i ≤ B) :
    IEnds lim P d h2q3cjlPow s.σ s.r (20*D+10)
      fun σ' r' => σ' = ({ s with ρ := Function.update (Function.update s.ρ 43 (sc^D)) 44 D } : SlSt).σ ∧
        r' = s.r := by
  have hit := h2q3cjlPow_iter s D sc hd hs h1
  refine (slFor_iends (fun _ _ => 0) (fun _ _ => 0) (P := P) (d := d) (B := B) hB 44 (v 33) D
    h2q3cjlPowBody s (by simp [h2q3cjlPowBody, Sl.dest]) ?_ ?_ (le_trans (by exact_mod_cast hDB) hB)).mono
    ?_ ?_
  · intro j hj
    rw [hit j]
    simp [slRok, slEv, Function.update_apply, hd]
  · intro j hj
    rw [hit j]
    simp only [h2q3cjlPowBody, slOk, Sl.ok, and_true]
    simp [slRok, slEv, Function.update_apply, hs]
    have := hsc (j+1) (by omega)
    rw [pow_succ] at this
    exact this
  · simp [slCost, Sl.cost, Expr.cost, h2q3cjlPowBody, Expr.cost]
    omega
  · rintro σ' r' ⟨rfl, rfl⟩
    rw [hit D]; exact ⟨rfl, rfl⟩

end Pow

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the logarithm loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section Log

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The state after the log loop. -/
def h2q3cjlLogSt (s : SlSt) (pw lg N : ℕ) : SlSt :=
  { s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) }

theorem h2q3cjlLog_iends (s : SlSt) {pw lg t N : ℕ} (hpl : pw ≠ lg) (hpt : pw ≠ t) (hlt : lg ≠ t)
    (ht : s.ρ t = N) (hN : 1 ≤ N) (hw : ((2*N+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3cjlLog pw lg t) s.σ s.r (20*Nat.log 2 N+60)
      fun σ' r' => σ' = (h2q3cjlLogSt s pw lg N).σ ∧ r' = s.r := by
  have hB : (((2*N+2 : ℕ)) : ℤ) ≤ lim.word := hw
  set s1 : SlSt := { s with ρ := Function.update (Function.update s.ρ pw 1) lg 0 } with hs1
  have h1 : IEnds lim P d (slStmt [.set pw (k 1), .set lg (k 0)]) s.σ s.r
      (slCost (fun _ _ => 0) (fun _ _ => 0) [.set pw (k 1), .set lg (k 0)] s)
      fun σ' r' => σ' = s1.σ ∧ r' = s.r := by
    refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ s ?_).mono le_rfl ?_
    · simp [slOk, Sl.ok, Sl.step, slRok, slEv]
    · rintro σ' r' ⟨rfl, rfl⟩; simp [slRun, Sl.step, hs1, slEv]
  refine IEnds.seq _ h1 ?_ (by simp [slCost, Sl.cost, Expr.cost])
  rintro σ' r' ⟨rfl, rfl⟩
  have hR : ∀ i, (Function.update (Function.update s.ρ pw (2^i)) lg i) t = N := by
    intro i; simp [Function.update_apply, hpt.symm, hlt.symm, ht]
  refine (IEnds.while (c := v pw *' k 2 <' v t +' k 1)
    (s := slStmt [.set pw (v pw *' k 2), .set lg (v lg +' k 1)])
    (Q := fun σ' r' => σ' = (h2q3cjlLogSt s pw lg N).σ ∧ r' = s.r)
    (fun i σ r => σ = ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ ∧
      r = s.r) (Nat.log 2 N) 12 ⟨?_, rfl⟩ ?_ ?_).mono ?_ (fun _ _ h => h)
  · simp [hs1, SlSt.σ]
  · intro i σ r hi ⟨hσ, hr⟩
    subst hσ; subst hr
    have hi1 : i+1 ≤ Nat.log 2 N := hi
    have hpow : 2^(i+1) ≤ N := Nat.pow_le_of_le_log (by omega) hi1
    have hiN : i < N := by
      have : i+1 < 2^(i+1) := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; rw [pow_succ] at hpow; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^i)) lg i } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^i)) lg i) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ?_⟩
    · show Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1)
      rw [ea.2.1, eb.2.1]
      rw [pow_succ] at hpow
      exact_mod_cast (by omega : 2^i*2 < N+1)
    · refine (slIEnds (fun _ _ => 0) (fun _ _ => 0) (B := 2*N+2) hB _ _ ?_).mono
        (by simp [slCost, Sl.cost, Expr.cost]) ?_
      · simp [slOk, Sl.ok, Sl.step, slRok, slEv, Function.update_apply, hpl, hpl.symm]
        rw [pow_succ] at hpow
        omega
      · rintro σ' r' ⟨rfl, rfl⟩
        refine ⟨?_, rfl⟩
        simp only [slRun, Sl.step, slEv, SlSt.σ, State.mk.injEq, and_true]
        funext x
        by_cases h1 : x = lg
        · subst h1; simp [Function.update_apply, hpl, hpl.symm]
        · by_cases h2 : x = pw
          · subst h2; simp [Function.update_apply, hpl, hpl.symm, h1, pow_succ]
          · simp [Function.update_apply, h1, h2]
  · intro σ r ⟨hσ, hr⟩
    subst hσ; subst hr
    have hlt' : N < 2^(Nat.log 2 N+1) := Nat.lt_pow_succ_log_self (by norm_num) N
    have hpow : 2^Nat.log 2 N ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hlogN : Nat.log 2 N < N := by
      have : Nat.log 2 N < 2^Nat.log 2 N := Nat.lt_pow_self (by norm_num)
      omega
    have ea := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v pw *' k 2)
      (by simp [slRok, slEv, Function.update_apply, hpl, hpl.symm]; omega)
    have eb := slEsr (lim := lim) (r := s.r) (B := 2*N+2)
      (σ := ({ s with ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N) } : SlSt).σ)
      (ρ := Function.update (Function.update s.ρ pw (2^Nat.log 2 N)) lg (Nat.log 2 N)) (fun x => rfl) hB (v t +' k 1)
      (by simp [slRok, slEv, Function.update_apply, hpt.symm, hlt.symm, ht]; omega)
    simp only [slEv, Function.update_apply, hpl, hpl.symm, hpt.symm, hlt.symm, ht, ↓reduceIte] at ea eb
    refine ⟨⟨ea.1, eb.1⟩, ?_, ⟨ea.2.2, eb.2.2⟩, ⟨rfl, rfl⟩⟩
    show ¬ (Expr.val _ (v pw *' k 2) < Expr.val _ (v t +' k 1))
    rw [ea.2.1, eb.2.1]
    rw [pow_succ] at hlt'
    exact_mod_cast (by omega : ¬ (2^Nat.log 2 N*2 < N+1))
  · simp [Cond.cost, Expr.cost, slCost, Sl.cost]
    omega

end Log

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JC (`layout`): the truncated subtraction `bits := w-2-lg`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3cjlBits_iends {lim : Limits} {P : Program} {d : ℕ} (s : SlSt) {w lg B : ℕ}
    (hB : (B : ℤ) ≤ lim.word) (h17 : s.ρ 17 = w) (h46 : s.ρ 46 = lg) (hw : w+1 ≤ B) (hl : lg+3 ≤ B) :
    IEnds lim P d h2q3cjlBits s.σ s.r 40
      fun σ' r' => σ' = ({ s with ρ := Function.update s.ρ 47 (w-2-lg) } : SlSt).σ ∧ r' = s.r := by
  have ea := slEsr (lim := lim) (r := s.r) (B := B) (σ := s.σ) (ρ := s.ρ) (fun x => rfl) hB
    (v 46 +' k 2) (by simp [slRok, slEv, h46]; omega)
  have eb := slEsr (lim := lim) (r := s.r) (B := B) (σ := s.σ) (ρ := s.ρ) (fun x => rfl) hB
    (v 17 +' k 1) (by simp [slRok, slEv, h17]; omega)
  simp only [slEv, h46, h17] at ea eb
  refine IEnds.ite ⟨ea.1, eb.1⟩ ⟨ea.2.2, eb.2.2⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro h
    have h' : lg+2 < w+1 := by
      have : Expr.val s.σ (v 46 +' k 2) < Expr.val s.σ (v 17 +' k 1) := h
      rw [ea.2.1, eb.2.1] at this; exact_mod_cast this
    refine (Sl.iends (fun _ _ => 0) (fun _ _ => 0) (B := B) hB (.set 47 (v 17 -' k 2 -' v 46)) s ?_).mono ?_ ?_
    · simp [Sl.ok, slRok, slEv, h17, h46]; omega
    · simp [Sl.cost, Expr.cost, Cond.cost]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      simp [Sl.step, slEv, h17, h46]
  · intro h
    have h' : ¬ lg+2 < w+1 := by
      intro h2; apply h
      show Expr.val s.σ (v 46 +' k 2) < Expr.val s.σ (v 17 +' k 1)
      rw [ea.2.1, eb.2.1]; exact_mod_cast h2
    refine (Sl.iends (fun _ _ => 0) (fun _ _ => 0) (B := B) hB (.set 47 (k 0)) s ?_).mono ?_ ?_
    · simp [Sl.ok, slRok, slEv]
    · simp [Sl.cost, Expr.cost, Cond.cost]
    · rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨?_, rfl⟩
      have : w-2-lg = 0 := by omega
      simp [Sl.step, slEv, this]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index as a running sum

`h2q3cjOIdx R C j a b` (a sum over `range j`) satisfies the digit-by-digit recurrence, and is
`< (R*C)^j`.
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3cjo_succ (R C j a b : ℕ) :
    h2q3cjOIdx R C (j+1) a b = h2q3cjOIdx R C j a b +
      ((a/R^j%R)*C+b/C^j%C)*(R*C)^j := by
  simp [h2q3cjOIdx, Finset.sum_range_succ]


theorem h2q3cjo_dig_lt {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (x y : ℕ) :
    (x%R)*C+y%C < R*C := by
  have h1 : x%R < R := Nat.mod_lt _ hR
  have h2 : y%C < C := Nat.mod_lt _ hC
  nlinarith

theorem h2q3cjo_lt {R C : ℕ} (hR : 1 ≤ R) (hC : 1 ≤ C) (j a b : ℕ) :
    h2q3cjOIdx R C j a b < (R*C)^j := by
  induction j with
  | zero => simp [h2q3cjOIdx]
  | succ j ih =>
    rw [h2q3cjo_succ, pow_succ]
    have hd := h2q3cjo_dig_lt hR hC (a/R^j) (b/C^j)
    have hp : 0 < (R*C)^j := pow_pos (Nat.mul_pos hR hC) j
    nlinarith

theorem h2q3cjo_next (R j a : ℕ) : a/R^j/R = a/R^(j+1) := by
  rw [Nat.div_div_eq_div_mul, pow_succ]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the recurrence procedure `rec`

`[a, b, n, u, t] ↦ X_n` with `X_0 = 1`, `X_{j+1} = b*(X_j+u)+a^(j+1)+t`. With `(b,u,t) = (0,0,0)` this
is `a^n`; with `(b,0,0)` it is `selectorTraceSpace a b n`; with `(b,1,3)`, `visitFuel a b n`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

def h2q3cjaX (a b u t : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => b*(h2q3cjaX a b u t n+u)+a^(n+1)+t

theorem h2q3cjaX_step {a b u t : ℕ} (ha : 1 ≤ a) (j : ℕ) :
    h2q3cjaX a b u t j ≤ h2q3cjaX a b u t (j+1) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · cases j with
    | zero => simp [h2q3cjaX]; omega
    | succ j =>
      simp only [h2q3cjaX, zero_mul, zero_add]
      have := Nat.pow_le_pow_right ha (by omega : j+1 ≤ j+1+1)
      omega
  · simp only [h2q3cjaX]
    have := Nat.mul_le_mul_right (h2q3cjaX a b u t j+u) hb
    omega

theorem h2q3cjaX_mono {a b u t : ℕ} (ha : 1 ≤ a) {i j : ℕ} (h : i ≤ j) :
    h2q3cjaX a b u t i ≤ h2q3cjaX a b u t j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans ih (h2q3cjaX_step ha j)

theorem h2q3cjaX_pow_le {a b u t : ℕ} (j : ℕ) :
    a^j ≤ h2q3cjaX a b u t j := by
  cases j with
  | zero => simp [h2q3cjaX]
  | succ j => simp only [h2q3cjaX]; omega

def h2q3cjaRecBody : Stmt :=
  .set 6 (k 1) ;; .set 7 (k 1) ;;
  Stmt.for 5 (v 2) (.set 7 (v 7 *' v 0) ;; .set 6 (v 1 *' (v 6 +' v 3) +' v 7 +' v 4)) ;;
  .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cja_recRound {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {a b n u t j : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (ha : 1 ≤ a)
    (hw : ((h2q3cjaX a b u t n+u+t+a+b+n : ℕ) : ℤ) ≤ lim.word) (hj : j < n)
    (a0 : frame l 0 = a) (a1 : frame l 1 = b) (a3 : frame l 3 = u) (a4 : frame l 4 = t)
    (a6 : frame l 6 = ((h2q3cjaX a b u t j : ℕ) : ℤ)) (a7 : frame l 7 = ((a^j : ℕ) : ℤ)) :
    IEnds lim P d (.set 7 (v 7 *' v 0) ;; .set 6 (v 1 *' (v 6 +' v 3) +' v 7 +' v 4))
      ⟨frame l, μ⟩ r 20 fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        (∀ y, y ≠ 6 → y ≠ 7 → frame l' y = frame l y) ∧
        frame l' 6 = ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ) ∧ frame l' 7 = ((a^(j+1) : ℕ) : ℤ) := by
  have hXn := h2q3cjaX_mono (a := a) (b := b) (u := u) (t := t) ha (show j+1 ≤ n by omega)
  have hpw := h2q3cjaX_pow_le (a := a) (b := b) (u := u) (t := t) (j+1)
  have hXj := h2q3cjaX_mono (a := a) (b := b) (u := u) (t := t) ha (show j ≤ n by omega)
  have hX1 : h2q3cjaX a b u t (j+1) = b*(h2q3cjaX a b u t j+u)+a^(j+1)+t := rfl
  have hbm : b*(h2q3cjaX a b u t j+u) ≤ h2q3cjaX a b u t (j+1) := by omega
  have hbnd : ∀ m : ℕ, m ≤ h2q3cjaX a b u t n+u+t+a+b+n → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast hm) hw
  have e0 : l.getD 0 0 = a := a0
  have e1 : l.getD 1 0 = b := a1
  have e3 : l.getD 3 0 = u := a3
  have e4 : l.getD 4 0 = t := a4
  have e6 : l.getD 6 0 = ((h2q3cjaX a b u t j : ℕ) : ℤ) := a6
  have e7 : l.getD 7 0 = ((a^j : ℕ) : ℤ) := a7
  refine IEnds.setToThen (l := l) (x := 7) ((a^(j+1) : ℕ) : ℤ) ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, frame, e0, e7, Expr.val, Op.eval]
    refine ⟨trivial, trivial, ?_⟩
    rw [← Nat.cast_mul, ← pow_succ, abs_of_nonneg (Int.natCast_nonneg _)]
    exact hbnd _ (by omega)
  · simp only [frame, e0, e7, Expr.val, Op.eval]; push_cast; ring
  have f0 : l[0]?.getD 0 = (a : ℤ) := a0
  have f1 : l[1]?.getD 0 = (b : ℤ) := a1
  have f3 : l[3]?.getD 0 = (u : ℤ) := a3
  have f4 : l[4]?.getD 0 = (t : ℤ) := a4
  have f6 : l[6]?.getD 0 = ((h2q3cjaX a b u t j : ℕ) : ℤ) := a6
  refine IEnds.setTo (l := setLocal l 7 ((a^(j+1) : ℕ) : ℤ)) (x := 6) ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ)
    ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
  · simp [Expr.Safe, frame_setLocal_get, frame, f1, f3, f4, f6, Expr.val, Op.eval]
    simp only [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_pow, Nat.abs_cast]
    refine ⟨⟨⟨hbnd _ (by omega), ?_⟩, hbnd _ (by omega)⟩, hbnd _ (by omega)⟩
    exact hbnd _ (by omega)
  · simp [Expr.val, Op.eval, frame_setLocal_get, frame, f1, f3, f4, f6, hX1]
  · refine ⟨setLocal (setLocal l 7 ((a^(j+1) : ℕ) : ℤ)) 6 ((h2q3cjaX a b u t (j+1) : ℕ) : ℤ),
      rfl, rfl, ?_, ?_, ?_⟩
    · intro y h6 h7; simp [frame_setLocal_get, frame, h6, h7]
    · simp [frame_setLocal_get, frame]
    · simp [frame_setLocal_get, frame]

theorem h2q3cja_rec_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {a b n u t : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (ha : 1 ≤ a)
    (hw : ((h2q3cjaX a b u t n+u+t+a+b+n : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some h2q3cjaRecBody) :
    IMeets lim P addr d [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] μ r (40*n+40)
      (fun ret μ' r' => ret = ((h2q3cjaX a b u t n : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  have hXn := h2q3cjaX_pow_le (a := a) (b := b) (u := u) (t := t) n
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ _)) hw
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  refine IMeets.of_body hP ?_
  unfold h2q3cjaRecBody
  refine IEnds.setToThen (l := [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)]) (1 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.setToThen (l := setLocal [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] 6 1) (x := 7) (1 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]) ?_
  refine IEnds.seq (40*n+30) (IEnds.forFrame (i := 5) (hi := v 2)
    (l0 := setLocal (setLocal [(a : ℤ), (b : ℤ), (n : ℤ), (u : ℤ), (t : ℤ)] 6 1) 7 1) (μ0 := μ) (r0 := r)
    (Q := fun σ' r' => σ'.loc 6 = ((h2q3cjaX a b u t n : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = a ∧ frame l 1 = b ∧ frame l 2 = n ∧ frame l 3 = u ∧ frame l 4 = t ∧
      frame l 6 = ((h2q3cjaX a b u t j : ℕ) : ℤ) ∧ frame l 7 = ((a^j : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)
    n 20 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)) ?_ (by simp [Expr.cost])
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal, h2q3cjaX]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    rw [hμ, hr]
    refine (h2q3cja_recRound (P := P) (d := d) (l := l) (μ := μ) (r := r) hS ha hw hj a0 a1 a3 a4 a6 a7).mono
      le_rfl ?_
    rintro σ' r' ⟨l', rfl, rfl, hf, h6, h7⟩
    refine ⟨l', μ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hf 5 (by omega) (by omega)]; exact hc
    all_goals
      (simp only [frame] at hf h6 h7 a0 a1 a2 a3 a4 a6 a7; simp [frame, frame_setLocal_get])
    · exact (hf 0 (by omega) (by omega)).trans a0
    · exact (hf 1 (by omega) (by omega)).trans a1
    · exact (hf 2 (by omega) (by omega)).trans a2
    · exact (hf 3 (by omega) (by omega)).trans a3
    · exact (hf 4 (by omega) (by omega)).trans a4
    · exact h6
    · exact h7
  · rintro l μ' r' ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    exact ⟨by simpa [frame] using a6, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (n : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]
  · rintro σ' r' ⟨h6, hμ, hr⟩
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]) ?_
    simp [Expr.val, h6, hμ, hr]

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
# H2 / Q3, c1' `jobs` layout: the arena quantities through the recurrence `h2q3cjaX`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

theorem h2q3cja_X_pow (a n : ℕ) : h2q3cjaX a 0 0 0 n = a^n := by
  cases n <;> simp [h2q3cjaX]

theorem h2q3cja_X_space (a b n : ℕ) : h2q3cjaX a b 0 0 n = selectorTraceSpace a b n := by
  induction n with
  | zero => simp [h2q3cjaX, selectorTraceSpace]
  | succ n ih => simp [h2q3cjaX, selectorTraceSpace, ih]

theorem h2q3cja_X_fuel (a b n : ℕ) : h2q3cjaX a b 1 3 n = SelectorBuildTask.visitFuel a b n := by
  induction n with
  | zero => simp [h2q3cjaX, SelectorBuildTask.visitFuel]
  | succ n ih => simp [h2q3cjaX, SelectorBuildTask.visitFuel, ih]

theorem h2q3cja_offset (a b n : ℕ) :
    selectorTraceOffset a b n + a^n = selectorTraceSpace a b n := by
  cases n <;> simp [selectorTraceSpace, selectorTraceOffset]

/-- The `outputWork` of the arena at `0`, as a sum of the recurrences. -/
theorem h2q3cja_outputWork (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork =
      2+rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+51+(rows*inner)^dep+(inner*cols)^dep+
      selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep := by
  simp [SelectorTileArena.outputWork, SelectorTileArena.products, SelectorTileArena.rightWork,
    SelectorTileArena.leftWork, SelectorTileArena.rightInput, SelectorTileArena.leftInput,
    SelectorTileArena.metadata, SelectorTileMetadataLayout.limit, SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef, SelectorTileArena.leftCoef, SelectorTileArena.leftWidth,
    SelectorTileArena.rightWidth, SelectorTileArena.outWidth]

theorem h2q3cja_endAddress (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
      selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+6*(2*dep+1)+
      (6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep+
       6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep+
       6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep)+
      (rows*inner+inner*cols+rows*cols+rank) := by
  simp [SelectorTileArena.endAddress, SelectorTileArena.records, SelectorTileArena.stack,
    SelectorTileArena.offset, SelectorTileArena.space, SelectorTileArena.power,
    SelectorTileArena.reserve, SelectorTileArena.leftWidth, SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure's blocks and invariants
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

/-- `outputWork`, in the order the procedure sums it. -/
def h2q3cjaOw (rows inner cols rank dep : ℕ) : ℕ :=
  rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+
    selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep

def h2q3cjaRes (a b dep : ℕ) : ℕ := 6*(1+2*b)*SelectorBuildTask.visitFuel a b dep

theorem h2q3cja_outputWork' (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork =
      h2q3cjaOw rows inner cols rank dep := by
  rw [h2q3cja_outputWork]; simp only [h2q3cjaOw]; omega

theorem h2q3cja_end' (rows inner cols rank dep : ℕ) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+
      6*(2*dep+1)+(h2q3cjaRes rank (rows*inner) dep+h2q3cjaRes rank (inner*cols) dep+
        h2q3cjaRes (rows*cols) rank dep)+(rows*inner+inner*cols+rows*cols+rank) := by
  rw [h2q3cja_endAddress, h2q3cja_outputWork']; simp only [h2q3cjaRes]

theorem h2q3cja_fuel_pos (a b n : ℕ) (ha : 1 ≤ a) : 1 ≤ SelectorBuildTask.visitFuel a b n := by
  rw [← h2q3cja_X_fuel]
  exact le_trans (Nat.one_le_pow _ _ ha) (h2q3cjaX_pow_le n)


theorem h2q3cja_off_le (a b n : ℕ) : a^n ≤ selectorTraceSpace a b n := by
  have := h2q3cja_offset a b n; omega

def h2q3cjaP0 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  frame l 0 = rows ∧ frame l 1 = inner ∧ frame l 2 = cols ∧ frame l 3 = rank ∧ frame l 4 = dep ∧
  frame l 5 = sel

def h2q3cjaP1 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP0 l rows inner cols rank dep sel ∧ frame l 6 = ((rows*inner : ℕ) : ℤ) ∧
  frame l 7 = ((inner*cols : ℕ) : ℤ) ∧ frame l 8 = ((rows*cols : ℕ) : ℤ)

def h2q3cjaP2 (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP1 l rows inner cols rank dep sel ∧ frame l 9 = (((rows*inner)^dep : ℕ) : ℤ) ∧
  frame l 10 = (((inner*cols)^dep : ℕ) : ℤ) ∧ frame l 11 = ((rank^dep : ℕ) : ℤ) ∧
  frame l 12 = ((selectorTraceSpace rank (rows*inner) dep : ℕ) : ℤ) ∧
  frame l 13 = ((selectorTraceSpace rank (inner*cols) dep : ℕ) : ℤ) ∧
  frame l 14 = ((selectorTraceSpace (rows*cols) rank dep : ℕ) : ℤ) ∧
  frame l 15 = ((SelectorBuildTask.visitFuel rank (rows*inner) dep : ℕ) : ℤ) ∧
  frame l 16 = ((SelectorBuildTask.visitFuel rank (inner*cols) dep : ℕ) : ℤ) ∧
  frame l 17 = ((SelectorBuildTask.visitFuel (rows*cols) rank dep : ℕ) : ℤ) ∧
  frame l 18 = (((rows*cols)^dep : ℕ) : ℤ)

/-- The invariant after the first three blocks (frame values of the locals). -/
def h2q3cjaPre (l : List ℤ) (rows inner cols rank dep sel : ℕ) : Prop :=
  h2q3cjaP2 l rows inner cols rank dep sel ∧
  frame l 19 = ((h2q3cjaOw rows inner cols rank dep : ℕ) : ℤ)

def h2q3cjaB1 : Stmt :=
  .set 6 (v 0 *' v 1) ;; .set 7 (v 1 *' v 2) ;; .set 8 (v 0 *' v 2)

def h2q3cjaB2 (p : ℕ) : Stmt :=
  .call p [v 6, k 0, v 4, k 0, k 0] 9 ;; .call p [v 7, k 0, v 4, k 0, k 0] 10 ;;
  .call p [v 3, k 0, v 4, k 0, k 0] 11 ;; .call p [v 3, v 6, v 4, k 0, k 0] 12 ;;
  .call p [v 3, v 7, v 4, k 0, k 0] 13 ;; .call p [v 8, v 3, v 4, k 0, k 0] 14 ;;
  .call p [v 3, v 6, v 4, k 1, k 3] 15 ;; .call p [v 3, v 7, v 4, k 1, k 3] 16 ;;
  .call p [v 8, v 3, v 4, k 1, k 3] 17 ;; .call p [v 8, k 0, v 4, k 0, k 0] 18

def h2q3cjaB3 : Stmt :=
  .set 19 (v 3 *' v 6) ;; .set 20 (v 3 *' v 7) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 8 *' v 3) ;; .set 19 (v 19 +' v 20) ;; .set 19 (v 19 +' k 53) ;;
  .set 19 (v 19 +' v 9) ;; .set 19 (v 19 +' v 10) ;; .set 19 (v 19 +' v 12) ;;
  .set 19 (v 19 +' v 13) ;; .set 19 (v 19 +' v 11)

def h2q3cjaBt : Stmt :=
  .set 19 (v 19 +' v 14) ;; .set 19 (v 19 +' v 4) ;; .set 19 (v 19 +' v 4) ;; .set 19 (v 19 +' v 4) ;;
  .set 20 (v 4 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 6 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 15) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 7 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 16) ;; .set 19 (v 19 +' v 20) ;;
  .set 20 (v 3 *' k 2) ;; .set 20 (v 20 +' k 1) ;; .set 20 (v 20 *' k 6) ;;
  .set 20 (v 20 *' v 17) ;; .set 19 (v 19 +' v 20) ;;
  .set 19 (v 19 +' v 6) ;; .set 19 (v 19 +' v 7) ;; .set 19 (v 19 +' v 8) ;; .set 19 (v 19 +' v 3) ;;
  .set 19 (v 19 +' k 1) ;; .set 0 (v 19)

def h2q3cjaBe : Stmt :=
  .set 19 (v 19 +' v 14) ;; .set 19 (v 19 -' v 18) ;; .set 0 (v 19)

def h2q3cjaBody (p : ℕ) : Stmt :=
  h2q3cjaB1 ;; h2q3cjaB2 p ;; h2q3cjaB3 ;; .ite (v 5 =' k 0) h2q3cjaBt h2q3cjaBe

theorem h2q3cja_gives_op {lim : Limits} (o : Op) (a b : Expr) (σ : State) (z : ℕ)
    (ha : a.Safe lim σ) (hb : b.Safe lim σ)
    (hv : (Expr.op o a b).val σ = (z : ℤ)) (hz : (z : ℤ) ≤ lim.word) :
    (Expr.op o a b).Gives lim σ z := by
  refine ⟨⟨ha, hb, ?_⟩, hv⟩
  show |(Expr.op o a b).val σ| ≤ lim.word
  rw [hv, abs_of_nonneg (Int.natCast_nonneg _)]; exact hz

set_option hygiene false in
macro "cja_val" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, frame, frame_setLocal_get, E]; try (push_cast; ring)))

set_option hygiene false in
macro "cja_set " z:term : tactic =>
  `(tactic| refine IEnds.setToThen (l := _) ((($z : ℕ)) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]; try linarith) (by simp [Expr.Safe]; try linarith)
      (by cja_val) (hb $z (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the arena procedure's first blocks (widths, recurrences, `outputWork`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section


/-- The arithmetic facts about the arena used by all blocks. -/
theorem h2q3cja_facts (rows inner cols rank dep : ℕ) (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner)
    (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols) :
    (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress =
      (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+
        selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep+rank^dep)+
      selectorTraceSpace (rows*cols) rank dep+dep+dep+dep+6*(2*dep+1)+
      (6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep+
       6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep+
       6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep)+
      (rows*inner+inner*cols+rows*cols+rank) ∧
    SelectorBuildTask.visitFuel rank (rows*inner) dep ≤
      6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep ∧
    SelectorBuildTask.visitFuel rank (inner*cols) dep ≤
      6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep ∧
    SelectorBuildTask.visitFuel (rows*cols) rank dep ≤
      6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep ∧
    6*(1+2*(rows*inner)) ≤ 6*(1+2*(rows*inner))*SelectorBuildTask.visitFuel rank (rows*inner) dep ∧
    6*(1+2*(inner*cols)) ≤ 6*(1+2*(inner*cols))*SelectorBuildTask.visitFuel rank (inner*cols) dep ∧
    6*(1+2*rank) ≤ 6*(1+2*rank)*SelectorBuildTask.visitFuel (rows*cols) rank dep ∧
    (rows*cols)^dep ≤ selectorTraceSpace (rows*cols) rank dep := by
  have e := h2q3cja_end' rows inner cols rank dep
  simp only [h2q3cjaOw, h2q3cjaRes] at e
  have f1 := h2q3cja_fuel_pos rank (rows*inner) dep hrk
  have f2 := h2q3cja_fuel_pos rank (inner*cols) dep hrk
  have f3 := h2q3cja_fuel_pos (rows*cols) rank dep hO
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, h2q3cja_off_le _ _ _⟩
  all_goals first
    | exact Nat.le_mul_of_pos_left _ (by omega)
    | exact Nat.le_mul_of_pos_right _ f1
    | exact Nat.le_mul_of_pos_right _ f2
    | exact Nat.le_mul_of_pos_right _ f3

set_option hygiene false in
macro "cja_rec " x:num a:term:max b:term:max u:term:max t:term:max wl:term:max pos:term:max : tactic =>
  `(tactic| refine IEnds.callToThen (l := _) (x := $x)
    (h2q3cja_rec_imeets (a := $a) (b := $b) (n := dep) (u := $u) (t := $t) hS $pos
      (by rw [$wl:term]; exact hb4 _ (by omega)) hRec)
    ⟨?_, ?_⟩ ?_ (by omega) (by simp [Expr.cost] <;> omega) ?_)

set_option hygiene false in
macro "cja_recl " x:num a:term:max b:term:max u:term:max t:term:max wl:term:max pos:term:max : tactic =>
  `(tactic| refine IEnds.callTo (l := _) (x := $x)
    (h2q3cja_rec_imeets (a := $a) (b := $b) (n := dep) (u := $u) (t := $t) hS $pos
      (by rw [$wl:term]; exact hb4 _ (by omega)) hRec)
    ⟨?_, ?_⟩ ?_ (by omega) (by simp [Expr.cost] <;> omega) ?_)

set_option hygiene false in
macro "cja_cargs" : tactic =>
  `(tactic| (intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
             rcases he with rfl | rfl | rfl | rfl | rfl <;> (simp [Expr.Safe]; try linarith)))

set_option hygiene false in
macro "cja_creads" : tactic =>
  `(tactic| (intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
             rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3cja_b1 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {rows inner cols rank dep sel : ℕ}
    (hS : (100 : ℤ) ≤ lim.word)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word)
    (hLs : rows*inner ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hRs : inner*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hOs : rows*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep)
    (hI : h2q3cjaP0 l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaB1 ⟨frame l, μ⟩ r 40 fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
      h2q3cjaP1 l' rows inner cols rank dep sel := by
  have E := hI
  simp only [h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB1
  cja_set (rows*inner)
  cja_set (inner*cols)
  refine IEnds.setTo (l := _) ((rows*cols : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by cja_val)
      (hb _ (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨_, rfl, rfl, ?_⟩
  simp [h2q3cjaP1, h2q3cjaP0, frame, frame_setLocal_get] at E ⊢
  simp [E]

set_option maxHeartbeats 4000000 in
theorem h2q3cja_b2 {addr : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hd : d+1 ≤ lim.depth) (hRec : P[addr]? = some h2q3cjaRecBody)
    (hb4 : ∀ m : ℕ, m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+100) → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaP1 l rows inner cols rank dep sel) :
    IEnds lim P d (h2q3cjaB2 addr) ⟨frame l, μ⟩ r (500*(dep+1)) fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ h2q3cjaP2 l' rows inner cols rank dep sel := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have E := hI
  simp only [h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB2
  cja_rec 9 (rows*inner) 0 0 0 h2q3cja_X_pow hL
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 10 (inner*cols) 0 0 0 h2q3cja_X_pow hR
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 11 rank 0 0 0 h2q3cja_X_pow hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  cja_rec 12 rank (rows*inner) 0 0 h2q3cja_X_space hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 13 rank (inner*cols) 0 0 h2q3cja_X_space hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 14 (rows*cols) rank 0 0 h2q3cja_X_space hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_space] at h1
  subst h1
  cja_rec 15 rank (rows*inner) 1 3 h2q3cja_X_fuel hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_rec 16 rank (inner*cols) 1 3 h2q3cja_X_fuel hrk
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_rec 17 (rows*cols) rank 1 3 h2q3cja_X_fuel hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_fuel] at h1
  subst h1
  cja_recl 18 (rows*cols) 0 0 0 h2q3cja_X_pow hO
  · cja_cargs
  · simp [Expr.val, frame, frame_setLocal_get, E]
  · cja_creads
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  rw [h2q3cja_X_pow] at h1
  subst h1
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at hI ⊢
  simp [frame_setLocal_get, hI]

set_option maxHeartbeats 4000000 in
theorem h2q3cja_b3 {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaP2 l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaB3 ⟨frame l, μ⟩ r 100 fun σ' r' =>
      ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧ h2q3cjaPre l' rows inner cols rank dep sel := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have E := hI
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaB3
  cja_set (rank*(rows*inner))
  cja_set (rank*(inner*cols))
  cja_set (rank*(rows*inner)+rank*(inner*cols))
  cja_set (rows*cols*rank)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep)
  cja_set (rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+(rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+selectorTraceSpace rank (inner*cols) dep)
  refine IEnds.setTo (l := _) ((h2q3cjaOw rows inner cols rank dep : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe]) (by simp only [h2q3cjaOw]; cja_val)
      (hb _ (by simp only [h2q3cjaOw]; omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine ⟨_, rfl, rfl, ?_⟩
  simp only [h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD]
  simp [frame_setLocal_get, hI]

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
# H2 / Q3, c1' `jobs` layout: the arena procedure's two branches
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3cja_bt {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaPre l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaBt ⟨frame l, μ⟩ r 400 fun σ' r' =>
      σ'.loc 0 = (((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1 : ℕ) : ℤ) ∧
      σ'.mem = μ ∧ r' = r := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have hOw : h2q3cjaOw rows inner cols rank dep = rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+
      (rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+
      selectorTraceSpace rank (inner*cols) dep+rank^dep := rfl
  have E := hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  unfold h2q3cjaBt
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep)
  cja_set (dep*2)
  cja_set (dep*2+1)
  cja_set (6*(2*dep+1))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1))
  cja_set ((rows*inner)*2)
  cja_set ((rows*inner)*2+1)
  cja_set (6*(1+2*(rows*inner)))
  cja_set (6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep))
  cja_set ((inner*cols)*2)
  cja_set ((inner*cols)*2+1)
  cja_set (6*(1+2*(inner*cols)))
  cja_set (6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep))
  cja_set (rank*2)
  cja_set (rank*2+1)
  cja_set (6*(1+2*rank))
  cja_set (6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols))
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank)
  cja_set ((h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank+1)
  refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost] <;> omega) ?_
  simp [Expr.val, frame, frame_setLocal_get, E]
  have hz : (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1 = (h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)+dep+dep+dep+6*(2*dep+1)+6*(1+2*(rows*inner))*(SelectorBuildTask.visitFuel rank (rows*inner) dep)+6*(1+2*(inner*cols))*(SelectorBuildTask.visitFuel rank (inner*cols) dep)+6*(1+2*rank)*(SelectorBuildTask.visitFuel (rows*cols) rank dep)+(rows*inner)+(inner*cols)+(rows*cols)+rank+1 := by omega
  have hz' := congrArg (Nat.cast : ℕ → ℤ) hz
  push_cast at hz'
  push_cast
  linarith

set_option maxHeartbeats 4000000 in
theorem h2q3cja_be {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    {rows inner cols rank dep sel : ℕ} (hS : (100 : ℤ) ≤ lim.word)
    (hrk : 1 ≤ rank) (hL : 1 ≤ rows*inner) (hR : 1 ≤ inner*cols) (hO : 1 ≤ rows*cols)
    (hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word)
    (hI : h2q3cjaPre l rows inner cols rank dep sel) :
    IEnds lim P d h2q3cjaBe ⟨frame l, μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = (((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
        selectorTraceOffset (rows*cols) rank dep : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r := by
  obtain ⟨hend, f1, f2, f3, g1, g2, g3, fo⟩ := h2q3cja_facts rows inner cols rank dep hrk hL hR hO
  have hOw : h2q3cjaOw rows inner cols rank dep = rank*(rows*inner)+rank*(inner*cols)+rows*cols*rank+53+
      (rows*inner)^dep+(inner*cols)^dep+selectorTraceSpace rank (rows*inner) dep+
      selectorTraceSpace rank (inner*cols) dep+rank^dep := rfl
  have hoff := h2q3cja_offset (rows*cols) rank dep
  have hout := h2q3cja_outputWork' rows inner cols rank dep
  have E := hI
  simp only [h2q3cjaPre, h2q3cjaP2, h2q3cjaP1, h2q3cjaP0, frame, List.getD_eq_getElem?_getD] at E
  have hle : (rows*cols)^dep ≤ h2q3cjaOw rows inner cols rank dep +
      selectorTraceSpace (rows*cols) rank dep := by omega
  unfold h2q3cjaBe
  cja_set (h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep)
  refine IEnds.setToThen (l := _) ((h2q3cjaOw rows inner cols rank dep+
      selectorTraceSpace (rows*cols) rank dep-(rows*cols)^dep : ℕ) : ℤ)
    (h2q3cja_gives_op _ _ _ _ _ (by simp [Expr.Safe]) (by simp [Expr.Safe])
      (by rw [Nat.cast_sub hle]; simp [Expr.val, Op.eval, frame, frame_setLocal_get, E])
      (hb _ (by omega)))
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost] <;> omega) ?_
  refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost] <;> omega) ?_
  have hz : h2q3cjaOw rows inner cols rank dep+selectorTraceSpace (rows*cols) rank dep-(rows*cols)^dep =
      (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
        selectorTraceOffset (rows*cols) rank dep := by rw [hout]; omega
  refine ⟨?_, rfl, rfl⟩
  simp only [Expr.val, frame, List.getD_eq_getElem?_getD, frame_setLocal_get]
  simp only [if_true, ↓reduceIte, Function.update_self, Nat.reduceEqDiff]
  rw [hz]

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
# H2 / Q3, c1' `jobs` layout: the arena procedure `H2Q3CJArena`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3cja_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {rows inner cols rank dep sel : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hrows : 1 ≤ rows) (hinner : 1 ≤ inner) (hcols : 1 ≤ cols)
    (hrank : 1 ≤ rank) (hd : d+1 ≤ lim.depth)
    (hw : ((4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+
      rows+inner+cols+rank+dep+100) : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3cjaBody (addr+1)))
    (hRec : P[addr+1]? = some h2q3cjaRecBody) :
    IMeets lim P addr d [(rows : ℤ), (inner : ℤ), (cols : ℤ), (rank : ℤ), (dep : ℤ), (sel : ℤ)] μ r
      (1200*(dep+1))
      (fun ret μ' r' => ret = (if sel = 0 then
          (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+1
        else (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).outputWork+
          selectorTraceOffset (rows*cols) rank dep : ℕ) ∧ μ' = μ ∧ r' = r) := by
  have hL : 1 ≤ rows*inner := Nat.mul_pos hrows hinner
  have hR : 1 ≤ inner*cols := Nat.mul_pos hinner hcols
  have hO : 1 ≤ rows*cols := Nat.mul_pos hrows hcols
  have hb : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+1 → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (by omega : m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ :
      SelectorTileArena).endAddress+rows+inner+cols+rank+dep+100))) hw
  have hb0 : ∀ m : ℕ, m ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep → (m : ℤ) ≤ lim.word := fun m hm => hb m (by omega)
  have hb4 : ∀ m : ℕ, m ≤ 4*((⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep+100) → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  obtain ⟨hend, -⟩ := h2q3cja_facts rows inner cols rank dep hrank hL hR hO
  have hLs : rows*inner ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  have hRs : inner*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  have hOs : rows*cols ≤ (⟨0,rows,inner,cols,rank,dep⟩ : SelectorTileArena).endAddress+rows+inner+
      cols+rank+dep := by omega
  refine IMeets.of_body hP ?_
  unfold h2q3cjaBody
  have hI0 : h2q3cjaP0 [(rows : ℤ), (inner : ℤ), (cols : ℤ), (rank : ℤ), (dep : ℤ), (sel : ℤ)]
      rows inner cols rank dep sel := by simp [h2q3cjaP0, frame]
  refine IEnds.seq 40 (h2q3cja_b1 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r) hS hb0
    hLs hRs hOs hI0) ?_ (by omega)
  rintro σ r1 ⟨l1, rfl, rfl, hI1⟩
  refine IEnds.seq (500*(dep+1)) (h2q3cja_b2 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r1)
    (addr := addr+1) hS hrank hL hR hO hd hRec hb4 hI1) ?_ (by omega)
  rintro σ r2 ⟨l2, rfl, rfl, hI2⟩
  refine IEnds.seq 100 (h2q3cja_b3 (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r2) hS hrank hL hR
    hO hb0 hI2) ?_ (by omega)
  rintro σ r3 ⟨l3, rfl, rfl, hI3⟩
  have h5 : frame l3 5 = (sel : ℤ) := hI3.1.1.1.2.2.2.2.2
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe] <;> linarith) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    ?_ ?_ (by simp [Cond.cost, Expr.cost] <;> omega)
  · intro hc
    have hs : sel = 0 := by
      have : (frame l3 5) = 0 := by simpa [Cond.Holds, Expr.val] using hc
      rw [h5] at this; exact_mod_cast this
    refine (h2q3cja_bt (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r3) hS hrank hL hR hO hb hI3).mono
      (by simp [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, hm, hr⟩
    exact ⟨by rw [h0, if_pos hs], hm, hr⟩
  · intro hc
    have hs : sel ≠ 0 := by
      intro hs0; apply hc
      simp [Cond.Holds, Expr.val]
      have : frame l3 5 = (sel : ℤ) := h5
      simp only [frame, List.getD_eq_getElem?_getD] at this
      rw [this, hs0]; simp
    refine (h2q3cja_be (rows := rows) (inner := inner) (cols := cols) (rank := rank) (dep := dep) (sel := sel) (lim := lim) (P := P) (d := d) (μ := μ) (r := r3) hS hrank hL hR hO hb hI3).mono
      (by simp [Cond.cost, Expr.cost]; omega) ?_
    rintro σ' r' ⟨h0, hm, hr⟩
    exact ⟨by rw [h0, if_neg hs], hm, hr⟩

end

def h2q3cjaArena : H2Q3CJArena where
  lib := fun base => [h2q3cjaBody (base+1), h2q3cjaRecBody]
  entry := 0
  C := 1200
  depth := 1
  spec base P hInst lim d mem live rows inner cols rank dep sel hrows hinner hcols hrank hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3cjaBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have h1 : P[base+1]? = some h2q3cjaRecBody := by
      rw [hInst 1 (by simp)]; simp
    exact h2q3cja_imeets h100 hrows hinner hcols hrank (by omega) hw h0 h1


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` layout: the output index procedure, one digit round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 3, v 0] 8 ;; .call pDiv [v 4, v 1] 9 ;;
  .set 10 (v 8 *' v 0) ;; .set 10 (v 3 -' v 10) ;; .set 10 (v 10 *' v 1) ;;
  .set 11 (v 9 *' v 1) ;; .set 11 (v 4 -' v 11) ;; .set 10 (v 10 +' v 11) ;;
  .set 10 (v 10 *' v 7) ;; .set 6 (v 6 +' v 10) ;;
  .set 11 (v 0 *' v 1) ;; .set 7 (v 7 *' v 11) ;; .set 3 (v 8) ;; .set 4 (v 9)

macro "cjo_set " z:term : tactic =>
  `(tactic| refine IEnds.setToThen (l := _) ((($z : ℕ)) : ℤ) ⟨?_, ?_⟩
    (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_)

set_option hygiene false in
macro "cjo_ok" : tactic =>
  `(tactic| (simp [Expr.Safe, Expr.val, Op.eval, frame, frame_setLocal_get,
      e0, e1, e3, e4, e6, e7, hra, hrb]; try (simp only [← Int.natCast_div, ← Int.natCast_mod, ← Nat.cast_mul, ← Nat.cast_add, Nat.abs_cast]; exact hbnd _ (by first | omega | nl_lite))))

set_option hygiene false in
macro "cjo_val" : tactic =>
  `(tactic| (simp [Expr.val, Op.eval, frame, frame_setLocal_get,
      e0, e1, e3, e4, e6, e7, hra, hrb]; try (push_cast; ring)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem h2q3cjo_round {pDiv : ℕ} {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {R C a b A B acc pw N : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hR : 1 ≤ R) (hC : 1 ≤ C) (hpw : 1 ≤ pw)
    (hd : d+2 ≤ lim.depth) (hA : A ≤ a) (hB : B ≤ b)
    (hw : ((4*(a+b+R+C+N+100) : ℕ) : ℤ) ≤ lim.word)
    (hN1 : pw*(R*C) ≤ N) (hN2 : acc+((A%R)*C+B%C)*pw ≤ N) (hN3 : R*C ≤ N)
    (hDiv : ∀ (x y : ℕ), 1 ≤ y → x ≤ a ∨ x ≤ b → ((4*x+4*y : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P pDiv (d+1) [(x : ℤ), (y : ℤ)] μ r (300*(Nat.log 2 (x+1)+1))
        fun ret μ' r' => ret = ((x/y : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r)
    (a0 : frame l 0 = R) (a1 : frame l 1 = C) (a3 : frame l 3 = (A : ℤ)) (a4 : frame l 4 = (B : ℤ))
    (a6 : frame l 6 = (acc : ℤ)) (a7 : frame l 7 = (pw : ℤ)) :
    IEnds lim P d (h2q3cjoRound pDiv) ⟨frame l, μ⟩ r
      (300*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2)+100) fun σ' r' => ∃ l', σ' = ⟨frame l', μ⟩ ∧ r' = r ∧
        (∀ y, y ≠ 3 → y ≠ 4 → y ≠ 6 → y ≠ 7 → y ≠ 8 → y ≠ 9 → y ≠ 10 → y ≠ 11 →
          frame l' y = frame l y) ∧
        frame l' 3 = ((A/R : ℕ) : ℤ) ∧ frame l' 4 = ((B/C : ℕ) : ℤ) ∧
        frame l' 6 = ((acc+((A%R)*C+B%C)*pw : ℕ) : ℤ) ∧ frame l' 7 = ((pw*(R*C) : ℕ) : ℤ) := by
  have e0 : l[0]?.getD 0 = (R : ℤ) := a0
  have e1 : l[1]?.getD 0 = (C : ℤ) := a1
  have e3 : l[3]?.getD 0 = (A : ℤ) := a3
  have e4 : l[4]?.getD 0 = (B : ℤ) := a4
  have e6 : l[6]?.getD 0 = (acc : ℤ) := a6
  have e7 : l[7]?.getD 0 = (pw : ℤ) := a7
  have hbnd : ∀ m : ℕ, m ≤ a+b+R+C+N → (m : ℤ) ≤ lim.word := fun m hm =>
    le_trans (by exact_mod_cast (by omega : m ≤ 4*(a+b+R+C+N+100))) hw
  have la : Nat.log 2 (A+1) ≤ Nat.log 2 (a+1) := Nat.log_mono_right (by omega)
  have lb : Nat.log 2 (B+1) ≤ Nat.log 2 (b+1) := Nat.log_mono_right (by omega)
  unfold h2q3cjoRound
  refine IEnds.callToThen (l := l) (x := 8) (hDiv A R hR (Or.inl hA)
    (le_trans (by exact_mod_cast (by omega : 4*A+4*R ≤ 4*(a+b+R+C+N+100))) hw))
    ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, frame, e3]
    · simp [Expr.Safe, frame, e0]
  · simp [Expr.val, frame, e3, e0]
  · intro e he; simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost]; omega
  rintro ret μ' r' ⟨h1, h2, h3⟩
  rw [h2, h3]
  subst h1
  have hqa : A/R ≤ a := le_trans (Nat.div_le_self _ _) hA
  have hqa2 : A/R*R ≤ A := Nat.div_mul_le_self _ _
  have hqb2 : B/C*C ≤ B := Nat.div_mul_le_self _ _
  have hra : (A : ℤ) - (A : ℤ)/R*R = (A : ℤ)%R := by rw [Int.emod_def]; ring
  have hrb : (B : ℤ) - (B : ℤ)/C*C = (B : ℤ)%C := by rw [Int.emod_def]; ring
  have hdg : (A%R)*C+B%C ≤ N := le_trans (Nat.le_mul_of_pos_right _ hpw) (by omega)
  have hdg2 : (A%R)*C ≤ (A%R)*C+B%C := Nat.le_add_right _ _
  have hdg3 : B%C ≤ (A%R)*C+B%C := Nat.le_add_left _ _
  have hdp : ((A%R)*C+B%C)*pw ≤ N := by omega
  refine IEnds.callToThen (l := setLocal l 8 ((A/R : ℕ) : ℤ)) (x := 9)
    (hDiv B C hC (Or.inr hB)
      (le_trans (by exact_mod_cast (by omega : 4*B+4*C ≤ 4*(a+b+R+C+N+100))) hw))
    ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · simp [Expr.Safe, frame, frame_setLocal_get, e4]
    · simp [Expr.Safe, frame, frame_setLocal_get, e1]
  · simp [Expr.val, frame, frame_setLocal_get, e4, e1]
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost]; omega
  rintro ret2 μ2 r2 ⟨k1, k2, k3⟩
  rw [k2, k3]
  subst k1
  cjo_set (A/R*R)
  · cjo_ok
  · cjo_val
  cjo_set (A%R)
  · cjo_ok
  · cjo_val
  cjo_set ((A%R)*C)
  · cjo_ok
  · cjo_val
  cjo_set (B/C*C)
  · cjo_ok
  · cjo_val
  cjo_set (B%C)
  · cjo_ok
  · cjo_val
  cjo_set ((A%R)*C+B%C)
  · cjo_ok
  · cjo_val
  cjo_set (((A%R)*C+B%C)*pw)
  · cjo_ok
  · cjo_val
  cjo_set (acc+((A%R)*C+B%C)*pw)
  · cjo_ok
  · cjo_val
  cjo_set (R*C)
  · cjo_ok
  · cjo_val
  cjo_set (pw*(R*C))
  · cjo_ok
  · cjo_val
  cjo_set (A/R)
  · cjo_ok
  · cjo_val
  refine IEnds.setTo (l := _) ((B/C : ℕ) : ℤ) ⟨?_, ?_⟩ (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]; omega) ?_
  · cjo_ok
  · cjo_val
  refine ⟨_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y h3 h4 h6 h7 h8 h9 h10 h11
    simp [frame, frame_setLocal_get, h3, h4, h6, h7, h8, h9, h10, h11]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]
  · simp [frame, frame_setLocal_get]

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
# H2 / Q3, c1' `jobs` layout: the output index procedure `[R, C, d, a, b] ↦ h2q3cjOIdx R C d a b`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoBody (pDiv : ℕ) : Stmt :=
  .set 6 (k 0) ;; .set 7 (k 1) ;; Stmt.for 5 (v 2) (h2q3cjoRound pDiv) ;; .set 0 (v 6)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem h2q3cjo_imeets {addr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {R C dep a b : ℕ}
    (hS : (100 : ℤ) ≤ lim.word) (hR : 1 ≤ R) (hC : 1 ≤ C) (hd : d+2 ≤ lim.depth)
    (hw : ((4*(a+b+R+C+(R*C)^dep+dep+100) : ℕ) : ℤ) ≤ lim.word)
    (hP : P[addr]? = some (h2q3cjoBody (addr+1)))
    (hDiv : ∀ (x y : ℕ), 1 ≤ y → x ≤ a ∨ x ≤ b → ((4*x+4*y : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P (addr+1) (d+1) [(x : ℤ), (y : ℤ)] μ r (300*(Nat.log 2 (x+1)+1))
        fun ret μ' r' => ret = ((x/y : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) :
    IMeets lim P addr d [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] μ r
      (500*(dep+1)*(Nat.log 2 (a+1)+Nat.log 2 (b+1)+2))
      (fun ret μ' r' => ret = ((h2q3cjOIdx R C dep a b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r) := by
  generalize hX : Nat.log 2 (a+1)+Nat.log 2 (b+1)+2 = X
  have hX2 : 2 ≤ X := by omega
  have hT0 : 1000 ≤ 500*(dep+1)*X := by nlinarith
  have hT1 : dep*(300*X+108)+10+20 ≤ 500*(dep+1)*X := by nlinarith
  generalize 500*(dep+1)*X = Tt at hT0 hT1 ⊢
  have hdepw : (dep : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : dep ≤ 4*(a+b+R+C+(R*C)^dep+dep+100))) hw
  have hRC : 1 ≤ R*C := Nat.mul_pos hR hC
  refine IMeets.of_body hP ?_
  unfold h2q3cjoBody
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := by push_cast; linarith
  refine IEnds.setToThen (l := [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)]) (0 : ℤ)
    ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen (l := setLocal [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] 6 0) (x := 7)
    (1 : ℤ) ⟨by simp [Expr.Safe]; linarith, by simp [Expr.val]⟩ trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (dep*(300*X+108)+10) (IEnds.forFrame (i := 5) (hi := v 2)
    (l0 := setLocal (setLocal [(R : ℤ), (C : ℤ), (dep : ℤ), (a : ℤ), (b : ℤ)] 6 0) 7 1)
    (μ0 := μ) (r0 := r)
    (Q := fun σ' r' => σ'.loc 6 = ((h2q3cjOIdx R C dep a b : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = r)
    (fun j l μ' r' => frame l 0 = R ∧ frame l 1 = C ∧ frame l 2 = dep ∧
      frame l 3 = ((a/R^j : ℕ) : ℤ) ∧ frame l 4 = ((b/C^j : ℕ) : ℤ) ∧
      frame l 6 = ((h2q3cjOIdx R C j a b : ℕ) : ℤ) ∧ frame l 7 = (((R*C)^j : ℕ) : ℤ) ∧
      μ' = μ ∧ r' = r)
    dep (300*X+100) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩ ?_ ?_ ?_ hdepw
    (by simp [Expr.cost]; nlinarith)) ?_ (by simp [Expr.cost]; omega)
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal]
  · simp [frame, setLocal, h2q3cjOIdx]
  · simp [frame, setLocal]
  · rintro j l μ' r' hj hc ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    rw [hμ, hr]
    have hpj : (R*C)^(j+1) ≤ (R*C)^dep := Nat.pow_le_pow_right hRC hj
    have hlt := h2q3cjo_lt hR hC (j+1) a b
    have hsucc := h2q3cjo_succ R C j a b
    have h1 : R*C ≤ (R*C)^dep := by
      have := Nat.pow_le_pow_right hRC (show 1 ≤ dep by omega); simpa using this
    refine (h2q3cjo_round (P := P) (d := d) (l := l) (μ := μ) (r := r) (R := R) (C := C) (a := a)
      (b := b) (A := a/R^j) (B := b/C^j) (acc := h2q3cjOIdx R C j a b) (pw := (R*C)^j)
      (N := (R*C)^dep) (pDiv := addr+1) hS hR hC (Nat.one_le_pow _ _ hRC) hd (Nat.div_le_self _ _)
      (Nat.div_le_self _ _) (le_trans (by exact_mod_cast (by omega : 4*(a+b+R+C+(R*C)^dep+100) ≤ 4*(a+b+R+C+(R*C)^dep+dep+100))) hw)
      (by rw [← pow_succ]; exact hpj) (by rw [← hsucc]; omega) h1 hDiv a0 a1 a3 a4 a6 a7).mono ?_ ?_
    · omega
    rintro σ' r' ⟨l', rfl, rfl, hf, f3, f4, f6, f7⟩
    refine ⟨l', μ, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
    · rw [hf 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hc
    all_goals
      (simp only [frame, List.getD_eq_getElem?_getD] at hf f3 f4 f6 f7 a0 a1 a2 ⊢; rw [frame_setLocal_get, if_neg (by omega)])
    · exact (hf 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a0
    · exact (hf 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a1
    · exact (hf 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans a2
    · rw [f3, h2q3cjo_next]
    · rw [f4, h2q3cjo_next]
    · rw [f6, hsucc]
    · rw [f7, pow_succ]
  · rintro l μ' r' ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    exact ⟨by simpa [frame] using a6, hμ, hr⟩
  · rintro j l μ' r' hj ⟨a0, a1, a2, a3, a4, a6, a7, hμ, hr⟩
    have e2 : l[2]?.getD 0 = (dep : ℤ) := by simpa [frame] using a2
    refine ⟨?_, ?_, trivial⟩
    · simp [Expr.Safe, frame, e2]
    · simp [Expr.val, frame, e2]
  · rintro σ' r' ⟨h6, hμ, hr⟩
    refine IEnds.set (by simp [Expr.Safe]) trivial (by simp [Expr.cost]; omega) ?_
    simp [Expr.val, h6, hμ, hr]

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
# H2 / Q3, c1' `jobs` layout: the output index procedure `H2Q3CJOidx`
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def h2q3cjoOidx : H2Q3CJOidx where
  lib := fun base => h2q3cjoBody (base+1) :: h2q3cjdDivmod.lib (base+1)
  entry := 0
  C := 500
  depth := 2
  spec base P hInst lim d mem live R Cc dep a b hR hC ha hb hd h100 hw := by
    have h0 : P[base+0]? = some (h2q3cjoBody (base+1)) := by
      rw [hInst 0 (by simp)]; simp
    have hInstD : Installed P (base+1) (h2q3cjdDivmod.lib (base+1)) := by
      intro i hi
      have := hInst (i+1) (by simp; omega)
      rw [show base+(i+1) = base+1+i by omega] at this
      rw [this]; simp
    refine (h2q3cjo_imeets (lim := lim) (P := P) (d := d) (addr := base+0) (μ := mem) (r := live)
      (R := R) (C := Cc) (dep := dep) (a := a) (b := b) h100 hR hC (by omega) hw
      h0 ?_).mono le_rfl (fun _ _ _ h => h)
    intro x y hy hxab hword
    have := h2q3cjdDivmod.spec (base+1) P hInstD lim (d+1) mem live x y hy
      (by simp [h2q3cjdDivmod]; omega) h100 hword
    exact this.mono (by simp [h2q3cjdDivmod]) (fun _ _ _ h => h)


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: formats of the sub-skeleton of `frontierH2Q3C_emit`

`jobs` leaves the whole raw layout (`H2Q3CJobsP`): the tiles `T`, the compact scatter
(`H2Q3CCompact`), the request and offset lists, the fold table and the spec words
(`H2Q3CListsAt`). `emit` writes the Light side of format E2 and moves the fold table:

* EA: the `A` panels, `(rows·inner)^d` per job, zero-filled, then one bit per anchor of every row
  representative owned by the job's record (`H2Q3CCompact` pins `A`);
* EB: the `B` panels, `(inner·cols)^d` per job, copied from `valPtr` (zero off the block);
* EC: the `src` table `[aPtr, bPtr, qPtr, oPtr]`, the E2 record `[fr, src, w, total, base, hi,
  stage, width, spc, org]` with `fr` padded to `≥ 119`, `org = fr+9+20·total-128`, and the fold
  table copied to `r+10`.

`H2Q3CJW` bundles the objects of `H2Q3CJobsP`; `H2Q3CJW.At` is its body
(`H2Q3CJobsP.toW`, proved).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The objects of `H2Q3CJobsP`. -/
structure H2Q3CJW (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  I : H2Q3CIn x hp
  rr : ℕ
  frr : ℕ
  jp : ℕ
  T : H2QTiles
  sOf : Fin T.total → Fin I.ng
  rb : ℕ → ℕ
  cb : ℕ → ℕ
  lt : ℕ
  zt : ℕ
  spc : ℕ
  bank : ℕ
  cell : ℕ → ℕ → ℕ
  zl : ℕ → ℕ
  qPtr : ℕ → ℕ
  oPtr : ℕ → ℕ

/-- The body of `H2Q3CJobsP` (record `[fr, rr, jp, lt, zt, spc]` at `r`). -/
def H2Q3CJW.At {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (J : H2Q3CJW x hp) (W : ℕ)
    (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (lim : Limits) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) : Prop :=
  Seg mem r [(fr : ℤ),(J.rr : ℤ),(J.jp : ℤ),(J.lt : ℤ),(J.zt : ℤ),(J.spc : ℤ),(J.T.w : ℤ),
    (J.T.total : ℤ),(J.T.base : ℤ),(J.T.hi : ℤ),(J.T.stage : ℤ),(J.T.width : ℤ)] ∧
    oracleLightDenseSpan live r 12 ∧ J.frr ≤ r ∧ r+12 ≤ fr ∧
    J.I.At M ps lim hn source plan b hb mem live J.rr J.frr ∧
    H2Q3CPlanAt M J.I.O J.I.gs J.I.il J.T J.sOf J.rb J.cb mem live J.jp r ∧
    H2Q3CCompact J.I.D J.I.hc J.I.O J.I.gs J.I.slot J.I.valPtr J.I.rw J.I.il J.T J.sOf J.rb J.cb
      J.cell J.zl J.bank mem ∧
    H2Q3CListsAt J.T J.zl J.qPtr J.oPtr mem live J.lt J.zt J.spc r ∧
    H2QTilePure M.tiles J.T lim ∧ H2Q3CLay W J.T x hp ∧
    h2QTileCells J.T ≤ R (foldedScratchOracleTask.pars x) ∧
    9+20*J.T.total+(J.T.hi-J.T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
    (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
      7+(∑ j ∈ Finset.range J.T.total,
        selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel)+
        h2QTileTime J.T+h2QDenseTime J.T+J.T.width ≤ gC (foldedScratchOracleTask.pars x))

/-- `H2Q3CJobsP` is `H2Q3CJW.At` for some objects. -/
theorem H2Q3CJobsP.toW {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CJobsP W R gC M ps lim x hp hn source plan b hb mem live r fr) :
    ∃ J : H2Q3CJW x hp, J.At W R gC M ps lim hn source plan b hb mem live r fr := by
  obtain ⟨rr,frr,ro,fro,rd,frd,ng,grp,rOff,aOff,rowT,jp,D,hc,F,Tp,G,O,gs,slot,valPtr,rl,sk,rPtr,
    aPtr,rw,il,wPtr,iPtr,T,sOf,rb,cb,lt,zt,spc,bank,cell,zl,qPtr,oPtr,h1,h2,h3,h4,h5,h6,h7,h8,h9,
    h10,h11,h12,h13,h14,h15,h16,h17,h18⟩ := h
  exact ⟨⟨⟨ro,fro,rd,frd,ng,grp,rOff,aOff,rowT,D,hc,F,Tp,G,O,gs,slot,valPtr,rl,sk,rPtr,aPtr,rw,il,
    wPtr,iPtr⟩,rr,frr,jp,T,sOf,rb,cb,lt,zt,spc,bank,cell,zl,qPtr,oPtr⟩,
    h1,h2,h3,h4,⟨h5,h6,h7,h8,h9,h10⟩,h11,h12,h13,h14,h15,h16,h17,h18⟩

/-- The `A` panels at `ap` (`aP j` at `ap+j`), below `top`. -/
def H2Q3CAPanels (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (ap top : ℕ) (aP : ℕ → ℕ) : Prop :=
  ap+T.total ≤ top ∧ oracleLightDenseSpan live ap T.total ∧
  ∀ j < T.total, let J := T.jobs j
    mem (ap+j) = (aP j : ℤ) ∧ aP j+(J.p.rows*J.p.inner)^J.p.depth ≤ top ∧
    oracleLightDenseSpan live (aP j) ((J.p.rows*J.p.inner)^J.p.depth) ∧
    ∀ (u : Fin J.p.depth → Fin J.p.rows) (c : Fin J.p.depth → Fin J.p.inner),
      mem (aP j+h2QDenseIndex u c) = J.A u c

/-- The `B` panels at `bp` (`bP j` at `bp+j`), below `top`. -/
def H2Q3CBPanels (T : H2QTiles) (mem : ℕ → ℤ) (live : Set ℤ) (bp top : ℕ) (bP : ℕ → ℕ) : Prop :=
  bp+T.total ≤ top ∧ oracleLightDenseSpan live bp T.total ∧
  ∀ j < T.total, let J := T.jobs j
    mem (bp+j) = (bP j : ℤ) ∧ bP j+(J.p.inner*J.p.cols)^J.p.depth ≤ top ∧
    oracleLightDenseSpan live (bP j) ((J.p.inner*J.p.cols)^J.p.depth) ∧
    ∀ (c : Fin J.p.depth → Fin J.p.inner) (v : Fin J.p.depth → Fin J.p.cols),
      mem (bP j+h2QDenseIndex c v) = J.B c v

/-- After EA: record `[fr, rj, ap]` with `jobs`' record at `rj`. -/
def H2Q3CEA (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj ap : ℕ) (aP : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(rj : ℤ),(ap : ℤ)] ∧ oracleLightDenseSpan live r 3 ∧ frj ≤ r ∧ r+3 ≤ fr ∧
    J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2Q3CAPanels J.T mem live ap r aP

/-- After EB: record `[fr, rj, ap, bp]`. -/
def H2Q3CEB (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj ap bp : ℕ) (aP bP : ℕ → ℕ),
    Seg mem r [(fr : ℤ),(rj : ℤ),(ap : ℤ),(bp : ℤ)] ∧ oracleLightDenseSpan live r 4 ∧ frj ≤ r ∧
    r+4 ≤ fr ∧ J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2Q3CAPanels J.T mem live ap r aP ∧ H2Q3CBPanels J.T mem live bp r bP

/-- The tiles of the E2 header: origin and spec placed after the record of `c2` at `fr`. -/
def h2q3ceTiles (T : H2QTiles) (fr : ℕ) : H2QTiles :=
  { T with spec := fr+9, org := fr+9+20*T.total-T.lo }

/-- After EC (format E2, before the certificate): `jobs`' objects at `rj`, format E2 for the
placed tiles at `r`, the fold table at `r+10`. -/
def H2Q3CEC (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) : H2QPred :=
  fun lim x _ hp hn source plan b hb mem live r fr =>
  ∃ (J : H2Q3CJW x hp) (rj frj : ℕ),
    frj ≤ r ∧ J.At W R gC M ps lim hn source plan b hb mem live rj frj ∧
    H2QDenseIn2 M.tiles (h2q3ceTiles J.T fr) lim mem live r fr ∧
    r+10+J.T.width ≤ fr ∧ H2QFoldAt mem live (r+10) J.T.width J.zl

/-- Owner consistency (pending in the input format, see the header of the parts file): two
requests with the same query word, both routed to `g`, give their anchors the same owner `g`. -/
def H2Q3COwnerCons (M : H2MMenu) (ps : PlanStage) : Prop :=
  ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ)
    (live : Set ℤ) (rr frr : ℕ) (I : H2Q3CIn x hp),
    I.At M ps lim hn source plan b hb mem live rr frr →
    ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin I.O.groups) (β : I.D.Base),
      I.D.query z = I.D.query z' → g ∈ I.O.route z → g ∈ I.O.route z' →
      (I.O.owner z β = g ↔ I.O.owner z' β = g)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the parts of `frontierH2Q3C_emit`

| part | stage | content | size |
|---|---|---|---|
| `frontierH2Q3CE_apanels` | `H2Q3CJobsP → H2Q3CEA` | per job `j` (record `s = sOf j`, `R = rows^d`): allocate and zero the panel `(rows·inner)^d`; for each panel row `u` with `rb·R+u < |rw s|`, read the representative `z = (rw s)[rb·R+u]` (`wPtr s`), find `s` in the sorted route list `rl z` (binary search, `rPtr z`), read `[kp, len]` at `aPtr z+2t` and write `1` at `u·inner^d+k` for each selected slot `k` at `kp` (`k < keys ≤ inner^d−1`); the panel table at `ap` | M–L |
| `frontierH2Q3CE_bpanels` | `H2Q3CEA → H2Q3CEB` | per job: allocate the panel `(inner·cols)^d`; entry `(c, v)` is `M(valPtr s+c·cols+cb·C+v)` when `c < keys` and `cb·C+v < cols`, else `0`; the panel table at `bp` | M |
| `frontierH2Q3CE_header` | `H2Q3CEB → H2Q3CEC` | the `src` table `[aP j, bP j, qPtr j, oPtr j]`, the record `[fr, src, w, total, base, hi, stage, width, spc, org]` (`spc` is `jobs`' spec table, `fr` padded to `≥ 119`, `org = fr+9+20·total−128`), the fold table copied from `zt` to `r+10` (`width` words) | M |

| math part | content | size |
|---|---|---|
| `h2q3ce_cbound` | the compact targets are signed words: cell `c` is requested by exactly one row `(j, i)` (`cell` injective, `T.width = Σ counts`), and `|value| < 2^(w-1)` is the batch's `scaledWord` (`divisor ≥ 1`) | S |
| `h2q3ce_cert` | under owner consistency, the virtual classic jobs `vjobs` (each `T.jobs j` with request `zl (cell j i)` at scatter base `stage` and a virtual offsets bank) carry `H2AnchorCert` (select := anchor-based: `∃ β ∈ anchors z, owner z β = g ∧ key g β = k`, consistent with `O.select` on copied keys by `H2MOwnerFacts`; `scheduled` sends row `(j,i)` to the incidence `(z, gs (sOf j))`, a bijection by `H2Q3CPlanAt`'s `∃!`) and the fold link (`zl ∘ cell = z`, `zl` nondecreasing, below the slab) | L |

No anchor-count part: EA's clock is the panel area plus a binary search per panel row (`|sk z s| ≤ keys`
from the select clause and `Nodup`), both inside the dense time. The three native stages take
`hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars` so that their `need.cells` are polynomial.

`h2q3ce_cert` takes owner consistency as a hypothesis; the composition discharges it from
`H2MOwnerQuery` (`h2q3ce_ownerCons`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (EA, native M–L) The `A` panels. Input `H2Q3CJobsP` at `r` (record `[fr, rr, jp, lt, zt,
spc]`; objects bundled by `H2Q3CJobsP.toW`). Per job `j` (`[s, rb, cb]` at `jp+3j`, shape from the
spec words at `spc+20j`): allocate `(rows·inner)^d` cells, zero them, then for each panel row
`u < R` with `rb·R+u < |rw s|` read the representative `z = (rw s)[rb·R+u]` (at `wPtr s`),
find the position `t` of `s` in the sorted route list `rl z` (binary search over `rPtr z`,
`|rl z|` words at `rOff+2z`; `H2MTabsAt'` gives `Pairwise (· < ·)`), read `[kp, len]` at
`aPtr z+2t`, and store `1` at `u·inner^d+k` for each of the `len` slots `k` at `kp`
(`len = |sk z s| ≤ keys(gs s)` since the slots are distinct and `< keys`). Output `H2Q3CEA`
(record `[fr, rj, ap]`, the panel table `aP j` at `ap`). Clock
`O(Σ_j ((rows·inner)^d+R·(log ng+1)))`, inside the dense time (no anchor term). -/
def frontierH2Q3CE_apanels.stmt (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) (_ :
    Nonempty (H2QStage (H2Q3CJobsP W R gC M ps) (H2Q3CEA W R gC M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (EB, native M) The `B` panels. Per job: allocate `(inner·cols)^d` cells; entry `c·C+v`
(`C = cols^d`) is `mem (valPtr s+c·cols+cb·C+v)` if `c < keys` and `cb·C+v < cols`, else `0`.
Output `H2Q3CEB` (adds the table `bP j` at `bp`). Clock `O(Σ_j (inner·cols)^d)`. -/
def frontierH2Q3CE_bpanels.stmt (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) (_ :
    Nonempty (H2QStage (H2Q3CEA W R gC M ps) (H2Q3CEB W R gC M ps))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (EC, native M) The header. Writes the `src` table `[aP j, bP j, qPtr j, oPtr j]` per job, the
E2 record at `r` (`[fr, src, w, total, base, hi, stage, width, spc, org]`, `H2QDenseIn2`, with
`fr` padded to `≥ 119` so that `org = fr+9+20·total−128 ≥ 0`), and copies the fold table from
`zt` to `r+10` (`width` words, `H2QFoldAt`). Clock `O(total+width)`. -/
def frontierH2Q3CE_header.stmt (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage)
    (hR : ∃ s k, ∀ pars, R pars ≤ polyBound s k pars) (_ :
    Nonempty (H2QStage (H2Q3CEB W R gC M ps) (H2Q3CEC W R gC M ps))) :
    Prop := True

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (cbound, math S) The compact staging targets are signed words. -/
def h2q3ce_cbound.stmt {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (_ :
    ∀ c < J.T.width, -(2 : ℤ)^(J.T.w-1) ≤ h2CTarget J.T.jobs J.T.total J.T.stage c ∧
      h2CTarget J.T.jobs J.T.total J.T.stage c < (2 : ℤ)^(J.T.w-1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cert, math L) The virtual classic jobs: the anchor certificate and the fold link.
Suggested split (each M): (1) the virtual job constructor: `vjobs j` is `T.jobs j` with request
`zl (cell j i)` and a virtual offsets bank (a second instance of the `h2q3ct_job` pattern);
(2) the fold link: `h2CTarget vjobs z = Σ_{zl c = z} h2CTarget T.jobs c` from `cell` injective and
`zl ∘ cell = z` (`H2Q3CCompact`); (3) the certificate's aligned objects from `H2ADictNat`
(`I.D`, its position/sites/caps and the bank) and the owner objects from `I.O`; (4) `select'`
(anchor-based) agrees with `O.select` on copied keys (`H2MOwnerFacts`) under owner consistency;
(5) `scheduled`: row `(j, i)` ↦ incidence `(z, gs (sOf j))`, a bijection by `H2Q3CPlanAt`'s `∃!`;
(6) per job `SelectorHighJobRouteReady` from the panels. -/
def h2q3ce_cert.stmt {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g)) (_ :
    ∃ vjobs : ℕ → SelectorTileScheduledJob J.T.w,
      H2AnchorCert x hp hn source plan b hb vjobs J.T.total J.T.stage ∧
      H2FoldLink J.T.jobs vjobs J.T.total J.T.stage J.T.width (slabWidth x hp) J.zl) :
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
# H2 / Q3, c1' `emit`, math part `h2q3ce_cert`: the formats of its split

`h2q3ce_cert` builds the virtual classic jobs `vjobs` of the compact jobs `J.T.jobs` and proves
`H2AnchorCert` for them and the fold link `H2FoldLink`.

| part | content | size |
|---|---|---|
| `h2q3cec_vjobs` | (1) the virtual jobs: `H2Q3CECVJob` for each job (relocated copy of `T.jobs j`, request = the row's slab row) | L |
| `h2q3cec_fold` | (2) the fold link `H2FoldLink` from `H2Q3CECVJob` and `H2Q3CCompact` | M |
| `h2q3cec_bank` | (3) the aligned objects: the bank identity and the anchor cutoff, from `H2ADictAt` | S |
| `h2q3cec_select` | (4) `h2q3cecSel` (anchor-based select) is select-exact and routed (`H2MOwnerFacts`), and depends on the request only through its query (owner consistency) | S–M |
| `h2q3cec_sched` | (5) `scheduled`: row `(j, i)` ↦ incidence `(z, gs (sOf j))`, a bijection | M |
| `h2q3cec_operands`, `h2q3cec_ready` | (6) per row the operand embedding (`A`/`B` clauses of `H2AnchorCert`), and a virtual route memory (`SelectorHighJobRouteReady`, ids) | M |

The row of job `j` at position `i` is the `i`-th entry `p = (z, row)` of `h2q3cecL J j`
(`h2Q3CJobList`); its group is `gs (sOf j)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The incidences of job `j` (row `i` is the `i`-th). -/
abbrev h2q3cecL (J : H2Q3CJW x hp) (j : Fin J.T.total) : List (Fin (h2QReqs x hp) × ℕ) :=
  h2Q3CJobList J.I.D J.I.il J.T J.sOf J.rb J.cb j

/-- The anchor-based select: request `z` selects key `k` of group `g` iff an anchor of `z`
owned by `g` has key `k`. -/
def h2q3cecSel (J : H2Q3CJW x hp) (z : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups)
    (k : J.I.O.K g) : Prop :=
  ∃ β ∈ J.I.D.anchors J.I.hc z, J.I.O.owner z β = g ∧ J.I.O.key g β = k

open Classical in
/-- **The virtual job `V` of job `j`.** It scatters at `stage`; it has the rows of `T.jobs j`
(same count, shape, tile words and products); row `i` requests the slab row `z` of its
incidence `p = (z, row)`; its offsets reads lie below its ids; and its operands are those of `H2Q3CCompact` (stated with `V`'s own
shape, which equals that of `T.jobs j`). -/
def H2Q3CECVJob (J : H2Q3CJW x hp) (mem : ℕ → ℤ) (j : Fin J.T.total)
    (V : SelectorTileScheduledJob J.T.w) : Prop :=
  let I := J.I
  let s := J.sOf j
  let L := h2q3cecL J j
  V.scatter.base = (J.T.stage : ℤ) ∧ V.b.count = L.length ∧
  (∀ i < V.b.count, V.offsets+V.request i < V.ids) ∧
  V.p.rows = (J.T.jobs j).p.rows ∧ V.p.inner = (J.T.jobs j).p.inner ∧
  V.p.cols = (J.T.jobs j).p.cols ∧ V.p.depth = (J.T.jobs j).p.depth ∧
  (∀ i < V.b.count, (V.A*V.B) (V.rows i) (V.cols i) =
    ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows i) ((J.T.jobs j).cols i)) ∧
  (∀ i (hi : i < L.length),
    (finFunctionFinEquiv (V.rows i)).val = (L.get ⟨i,hi⟩).2%V.p.rows^V.p.depth ∧
    (finFunctionFinEquiv (V.cols i)).val = I.D.job (L.get ⟨i,hi⟩).1%V.p.cols^V.p.depth ∧
    V.request i = (((L.get ⟨i,hi⟩).1.val : ℕ) : ℤ)) ∧
  (∀ u c, V.A u c =
    if h : J.rb j*V.p.rows^V.p.depth+(finFunctionFinEquiv u).val < (I.rw s).length then
      if (finFunctionFinEquiv c).val < I.O.keys (I.gs s) ∧
        ∃ β ∈ I.D.anchors I.hc ((I.rw s).get ⟨_,h⟩),
          I.O.owner ((I.rw s).get ⟨_,h⟩) β = I.gs s ∧
          ((I.slot (I.gs s)) (I.O.key (I.gs s) β)).val = (finFunctionFinEquiv c).val
      then 1 else 0
    else 0) ∧
  (∀ c v, V.B c v =
    if (finFunctionFinEquiv c).val < I.O.keys (I.gs s) ∧
      J.cb j*V.p.cols^V.p.depth+(finFunctionFinEquiv v).val < I.D.cols then
      mem (I.valPtr s+(finFunctionFinEquiv c).val*I.D.cols+
        (J.cb j*V.p.cols^V.p.depth+(finFunctionFinEquiv v).val))
    else 0)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the parts of the math part `h2q3ce_cert`

Every part takes `J.At` for the objects `J`
of `H2Q3CJobsP` (the hypothesis of `h2q3ce_cert`); the parts after (1) take the virtual jobs
through `H2Q3CECVJob`. The composition is `h2q3ce_cert_of_parts`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Parts

variable {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}

set_option linter.unusedVariables false in
/-- (1, vjobs, math L) **The virtual jobs.** For a job with `b.count = 0` take `T.jobs j` itself.
Otherwise relocate `T.jobs j` by `Δ := T.hi+slab−1` (`h2q3cecMove`): arena start, divisor table (`10` when
`bits = 0`), batch request/result ranges and gather sources, ids, scatter descriptor and tile all
move up by `Δ`; `b.state = 65`, the values, the shape, the formula, `A`, `B`, `rows`, `cols`,
`offset` stay; `scatter.base := stage`, `request i := zl (cell j i)` (the slab row of the
incidence, `< slab`), `offsets := 81`, `inputL/R` shifted by `Δ`. Every moved address of the
original job is `< T.hi` (`H2QTilePure`'s `h2JobCells` bound, `RuntimeCallerCell`, `reqEnd`), so
the moved job fits below `2^(w-1)` by the headroom `2·hi+slab ≤ 2^(w-1)` (`H2Q3CLay`); the
targets `stage+z ≤ (hi−1)+(slab−1) < Δ` lie below every moved cell, so they are caller cells,
protected and apart; `offsets+z < 81+slab < ids`. `H2Q3CECVJob`'s operand clauses are
`H2Q3CCompact`'s (definitionally the same `A`, `B`). -/
def h2q3cec_vjobs.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (_ :
    ∃ vjobs : ℕ → SelectorTileScheduledJob J.T.w,
      ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (2, fold, math M) **The fold link.** `zl` is below the slab and nondecreasing
(`H2Q3CCompact`). For the sums: row `i` of job `j` contributes the same product to compact cell
`cell j i < width` (`T.jobs`) and to slab row `zl (cell j i)` (`vjobs`, `H2Q3CECVJob`), so
`Σ_{c<width, zl c = z} h2CTarget jobs c = Σ_j Σ_{i, zl(cell j i) = z} value = h2CTarget vjobs z`
(swap the sums; `cell` injectivity is not needed). -/
def h2q3cec_fold.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) (_ :
    H2FoldLink J.T.jobs vjobs J.T.total J.T.stage J.T.width (slabWidth x hp) J.zl) :
    Prop := True

open Classical in
set_option linter.unusedVariables false in
/-- (3, bank, math S) **The aligned objects.** The anchor cutoff and the zeta identity of every
request column, from `H2ADictAt` (reached through `H2ADictedNat` in `H2MOwnedAt'`). -/
def h2q3cec_bank.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (_ :
    letI := J.I.D.fin
    letI := J.I.D.ord
    J.I.D.anchor ≤ selectorLowFullFoldCutoff (mid x hp) ∧
    ∀ (q : Fin x.len) (r : Fin (runs x hp)), let z := finProdFinEquiv (q,r)
      J.I.D.QL z = (oracleUnitPackedLayout x q.val hp).h2ALeft (outer x hp) source hn ∧
      J.I.D.QR z = (oracleUnitPackedLayout x q.val hp).h2ARight (outer x hp) source hn ∧
      ∀ β : Fin J.I.D.count, mem (J.I.D.cell (J.I.D.request z) β.val (J.I.D.job z)) =
        (alignedCappedZetaTable J.I.D.sites J.I.D.cap
          ((oracleUnitPackedLayout x q.val hp).h2ASeed source hn plan J.I.D.position
            (finProdFinEquiv.symm ⟨b,hb⟩).1 (finProdFinEquiv.symm ⟨b,hb⟩).2
            ((r.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ)) J.I.D.anchor)).get β) :
    Prop := True

set_option linter.unusedVariables false in
/-- (4, select, math S–M) **The anchor-based select is exact and routed.** Copy: owner facts.
Exactness: `(→)` an anchor `β'` of `u` owned by `g` with `key g β' = key g β` is copied, so
`O.select u g (key g β)` holds, and the select clause of `H2MOwnerFacts` at the copied `β` gives
`β ∈ anchors u ∧ owner u β = g`; `(←)` take `β' = β`. Routed: `O.select` then the route clause. -/
def h2q3cec_select.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (_ :
    (∀ u β, β ∈ J.I.D.anchors J.I.hc u → J.I.O.copied (J.I.O.owner u β) β) ∧
    (∀ u g β, J.I.O.copied g β →
      (h2q3cecSel J u g (J.I.O.key g β) ↔ β ∈ J.I.D.anchors J.I.hc u ∧ J.I.O.owner u β = g)) ∧
    (∀ u g k, h2q3cecSel J u g k → g ∈ J.I.O.route u)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (4', select, math S) **The select depends on the request only through its query**, for a
group both requests are routed to (anchors depend only on the query word; owners agree by owner
consistency `hOwn`). -/
def h2q3cec_selRep.stmt (J : H2Q3CJW x hp)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g))
    {z z' : Fin (h2QReqs x hp)} {g : Fin J.I.O.groups} (hq : J.I.D.query z = J.I.D.query z')
    (hg : g ∈ J.I.O.route z) (hg' : g ∈ J.I.O.route z') (k : J.I.O.K g) (_ :
    h2q3cecSel J z g k ↔ h2q3cecSel J z' g k) :
    Prop := True

set_option linter.unusedVariables false in
/-- (5, sched, math M) **The scheduled rows are the route incidences.** Row `(j, i)` (with
`i < b.count = |h2q3cecL J j|`) ↦ `⟨z, gs (sOf j)⟩` for `p = (z, row) = (h2q3cecL J j)[i]`
(`gs (sOf j) ∈ route z` since `sOf j ∈ rl z`, `H2Q3CRowsAt'` + `H2MTabsAt'`). Injective: equal
`z` and group give equal records (`gs` injective), then equal incidences `p` (the row of `z` in
`il s` is forced: `query (rw s)[p.2] = query z` and `rw`'s queries are `Nodup`), then equal jobs
(`H2Q3CPlanAt`'s `∃!`) and equal positions (`il s` is `Nodup`). Surjective: `g ∈ route z` gives
`s ∈ rl z` with `gs s = g`, an incidence `(z, i) ∈ il s`, its job and its position. Compose with
`(ownerRouteIncidencePairEquiv route).symm`. -/
def h2q3cec_sched.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) (_ :
    ∃ scheduled : SelectorScheduledRow (total := J.T.total) vjobs ≃
        Fin (ownerRouteIncidences J.I.O.route).length,
      ∀ (row : SelectorScheduledRow (total := J.T.total) vjobs)
        (hi : row.2.val < (h2q3cecL J row.1).length),
        ((ownerRouteIncidencePairEquiv J.I.O.route) (scheduled row)).1 =
          ((h2q3cecL J row.1).get ⟨row.2.val,hi⟩).1 ∧
        ((ownerRouteIncidencePairEquiv J.I.O.route) (scheduled row)).2.val = J.I.gs (J.sOf row.1)) :
    Prop := True

open Classical in
set_option linter.unusedVariables false in
/-- (6, operands, math M) **The operand embedding of a row.** `inner k :=
finFunctionFinEquiv.symm (slot g k)` (`keys g < inner^depth`: `inner = e.base.k > 1` by
`M.hTiles` and `H2Q3CJobs`, `depth = log_inner keys+1`). `A`: the row word is `p.2 mod R` and
`p.2/R = rb j`, so the panel row is `p.2 < |rw s|` with representative `rep = (rw s)[p.2]`; the
panel bit is `h2q3cecSel J rep g k` (slot injective), which is `h2q3cecSel J z g k` by
`h2q3cec_selRep` (`query rep = query z`, `s ∈ rl rep`, `s ∈ rl z`). Off `range inner` the slot
index is `≥ keys`, so `0`. `B`: the column word is `job z mod C`, `cb j = job z / C`, so the column
is `job z < cols`; the `valPtr` cell is the compressed operand over bank column
`(tag g, job z)` (`H2MTabsAt'`) and `tag g = request z` (owner facts). -/
def h2q3cec_operands.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hOwn : ∀ (z z' : Fin (h2QReqs x hp)) (g : Fin J.I.O.groups) (β : J.I.D.Base),
      J.I.D.query z = J.I.D.query z' → g ∈ J.I.O.route z → g ∈ J.I.O.route z' →
      (J.I.O.owner z β = g ↔ J.I.O.owner z' β = g))
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val))
    (j : Fin J.T.total) (i : ℕ) (hi : i < (h2q3cecL J j).length) (_ :
    letI := J.I.D.fin
    letI := J.I.D.ord
    let p := (h2q3cecL J j).get ⟨i,hi⟩
    let g := J.I.gs (J.sOf j)
    let V := vjobs j.val
    ∃ inner : J.I.O.K g ↪ (Fin V.p.depth → Fin V.p.inner),
      (∀ k, V.A (V.rows i) (inner k) = if h2q3cecSel J p.1 g k then 1 else 0) ∧
      (∀ k ∉ Set.range inner, V.A (V.rows i) k = 0) ∧
      (∀ k, V.B (inner k) (V.cols i) =
        alignedCompressedOwnerValue J.I.O.copied J.I.O.key
          (fun β => mem (J.I.D.cell (J.I.D.request p.1) (J.I.D.rank β).val (J.I.D.job p.1))) g k)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (6', ready, math M) **The virtual route memory.** `lim' := ⟨word, 2^w, depth⟩`; `vm t a` is
`request (a−ids)` on `[ids, ids+count)` and the offset of the row requesting `a−offsets` below
`ids`. Well defined: the requests of one job are distinct (distinct incidences of one record have
distinct requests: the row of `z` is forced and `il s` is `Nodup`), and every
`offsets+request < ids` (`H2Q3CECVJob`). Addresses are `≥ 81` and `< 2^(w-1)` (`idsLower`,
`idsEnd`, `offsetsAddr`). -/
def h2q3cec_ready.stmt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {vjobs : ℕ → SelectorTileScheduledJob J.T.w}
    (hV : ∀ j : Fin J.T.total, H2Q3CECVJob J mem j (vjobs j.val)) (_ :
    ∃ (lim' : Limits) (vm : Fin J.T.total → ℕ → ℤ), ∀ t : Fin J.T.total,
      SelectorHighJobRouteReady (vjobs t.val) lim' (vm t) ∧
      ∀ i (hi : i < (h2q3cecL J t).length),
        vm t ((vjobs t.val).ids+i).toNat = ((((h2q3cecL J t).get ⟨i,hi⟩).1.val : ℕ) : ℤ)) :
    Prop := True

end Parts

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the composition of `h2q3ce_cert`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The incidence vector and the incidence pair equivalence agree. -/
theorem h2q3cec_vector_get {rows groups : ℕ} (route : Fin rows → Finset (Fin groups))
    (i : Fin (ownerRouteIncidences route).length) :
    ((ownerRouteIncidenceVector route).get i).1 = ((ownerRouteIncidencePairEquiv route) i).1 := by
  simp [ownerRouteIncidenceVector, Vector.get]
  rfl

/-- (composition, proved) The certificate from any proofs of its parts. -/
theorem h2q3ce_cert_of (P1 : stub_pi% @h2q3cec_vjobs.stmt) (P2 : stub_pi% @h2q3cec_fold.stmt)
    (P3 : stub_pi% @h2q3cec_bank.stmt) (P4 : stub_pi% @h2q3cec_select.stmt)
    (P5 : stub_pi% @h2q3cec_sched.stmt) (P6 : stub_pi% @h2q3cec_operands.stmt)
    (P7 : stub_pi% @h2q3cec_ready.stmt) : stub_pi% @h2q3ce_cert.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h hOwn
  classical
  obtain ⟨vjobs, hV⟩ := P1 J h
  refine ⟨vjobs, ?_, P2 J h hV⟩
  obtain ⟨hcut, hReq⟩ := P3 J h
  obtain ⟨hCopy, hSel, hRoute⟩ := P4 J h
  obtain ⟨sch, hSch⟩ := P5 J h hV
  obtain ⟨lim', vm, hReady⟩ := P7 J h hV
  have hRow : ∀ row : SelectorScheduledRow (total := J.T.total) vjobs,
      row.2.val < (h2q3cecL J row.1).length := fun row => (hV row.1).2.1 ▸ row.2.isLt
  refine ⟨J.I.D.I, J.I.D.fin, J.I.D.ord, J.I.D.position, J.I.D.SG, J.I.D.sites, J.I.D.cap,
    J.I.D.anchor, J.I.D.QL, J.I.D.QR, J.I.hc, J.I.O.groups, ℕ, ℕ, J.I.O.K, J.I.O.finK, J.I.O.route,
    sch, J.I.O.copied, J.I.O.key, J.I.D.request, h2q3cecSel J, J.I.O.owner, J.I.D.job, mem,
    fun t => J.I.D.bank+t*(J.I.D.cols*J.I.D.count), J.I.D.cols, id, lim', vm, ?_⟩
  refine ⟨hcut, fun t => (hV t).1, fun t => (hReady t).1, ?_, hCopy, hSel, hRoute, hReq, ?_⟩
  · intro row
    rw [h2q3cec_vector_get, (hSch row (hRow row)).1]
    exact (hReady row.1).2 row.2.val (hRow row)
  · intro row
    obtain ⟨e1, e2⟩ := hSch row (hRow row)
    obtain ⟨inner, hA, hPad, hB⟩ := P6 J h hOwn hV row.1 row.2.val (hRow row)
    change ((sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row).1 = _ at e1
    change ((sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row).2.val = _ at e2
    generalize (sch.trans (ownerRouteIncidencePairEquiv J.I.O.route)) row = P at e1 e2 ⊢
    obtain ⟨z, g, hg⟩ := P
    dsimp only at e1 e2
    subst e1 e2
    exact ⟨inner, hA, hPad, hB⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (1), the relocation: `h2q3cecMove`

A scheduled job moved up by `Δ`: the arena, the divisor table (`10` when `bits = 0`), the batch
request/result ranges and gather sources, the ids, the scatter descriptor and the tile move by
`Δ`; the batch state (`65`), the shape, formula, values, operands, row/column words and offsets
stay. The scatter base becomes `stage` and the requests become `req`, with targets
`stage+req k < Δ` below every moved cell, and the offsets bank at `81` (`81+req k < Δ`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The arena moved by `Δ`. -/
def h2q3cecArena (p : SelectorTileArena) (Δ : ℕ) : SelectorTileArena :=
  ⟨p.start+Δ, p.rows, p.inner, p.cols, p.rank, p.depth⟩

theorem h2q3cecArena_shift (p : SelectorTileArena) (Δ : ℕ) :
    (h2q3cecArena p Δ).endAddress = p.endAddress+Δ ∧
    (h2q3cecArena p Δ).leftInput = p.leftInput+Δ ∧
    (h2q3cecArena p Δ).rightInput = p.rightInput+Δ ∧
    (h2q3cecArena p Δ).outputWork = p.outputWork+Δ := by
  simp only [h2q3cecArena, SelectorTileArena.endAddress, SelectorTileArena.records,
    SelectorTileArena.stack, SelectorTileArena.offset, SelectorTileArena.space,
    SelectorTileArena.power, SelectorTileArena.outputWork, SelectorTileArena.products,
    SelectorTileArena.rightWork, SelectorTileArena.leftWork, SelectorTileArena.rightInput,
    SelectorTileArena.leftInput, SelectorTileArena.metadata, SelectorTileMetadataLayout.limit,
    SelectorTileArena.outCoef, SelectorTileArena.rightCoef, SelectorTileArena.leftCoef,
    SelectorTileArena.reserve, SelectorTileArena.leftWidth, SelectorTileArena.rightWidth,
    SelectorTileArena.outWidth]
  omega

/-- The divisor table moved by `Δ` (`10` when it is empty). -/
def h2q3cecDiv {w : ℕ} (d : SelectorTileBatchReadDivisor w) (Δ : ℕ) (hw : (10 : ℤ) < 2^(w-1))
    (hT : d.bits ≠ 0 → d.table+d.bits+Δ < 2^(w-1)) : SelectorTileBatchReadDivisor w where
  table := if d.bits = 0 then 10 else d.table+Δ
  divisor := d.divisor
  bits := d.bits
  word := d.word
  divisorPos := d.divisorPos
  tableLower := by
    have := d.tableLower
    split_ifs <;> omega
  tableUpper := by
    split_ifs with h0
    · rw [h0]; simpa using hw
    · have := hT h0; omega
  bitsFit := d.bitsFit
  tableFit := d.tableFit

section Div

variable {w : ℕ} (d : SelectorTileBatchReadDivisor w) (Δ : ℕ) (hw : (10 : ℤ) < 2^(w-1))
  (hT : d.bits ≠ 0 → d.table+d.bits+Δ < 2^(w-1))

theorem h2q3cecDiv_prot_shift {z : ℤ} (h : d.Protected z) :
    (h2q3cecDiv d Δ hw hT).Protected (z+Δ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  show z+Δ < (if d.bits = 0 then 10 else d.table+Δ) ∨
    (if d.bits = 0 then 10 else d.table+Δ)+(d.bits : ℤ) ≤ z+Δ
  split_ifs with h0
  · right; rw [h0]; push_cast; omega
  · omega

theorem h2q3cecDiv_prot_low {z : ℤ} (h1 : 10 ≤ z) (h2 : z < Δ+10) :
    (h2q3cecDiv d Δ hw hT).Protected z := by
  refine ⟨h1, ?_⟩
  show z < (if d.bits = 0 then 10 else d.table+Δ) ∨
    (if d.bits = 0 then 10 else d.table+Δ)+(d.bits : ℤ) ≤ z
  have := d.tableLower
  split_ifs with h0
  · right; rw [h0]; push_cast; omega
  · left; omega

end Div

/-- The hypotheses of the move. -/
structure H2Q3CECMoveOk {w : ℕ} (J : SelectorTileScheduledJob w) (Δ stage : ℕ) (req : ℕ → ℤ) :
    Prop where
  hw : (10 : ℤ) < 2^(w-1)
  hΔ : 128 ≤ Δ
  hEnd : (J.p.endAddress : ℤ)+Δ < 2^(w-1)
  hTab : J.d.bits ≠ 0 → J.d.table+J.d.bits+Δ < 2^(w-1)
  hRes : J.b.results+J.b.count+Δ < 2^(w-1)
  hSrc : ∀ k < J.b.count, J.b.source k+Δ < 2^(w-1)
  hIds : J.ids+J.b.count+Δ < 2^(w-1)
  hStage : 128 ≤ stage
  hReq : ∀ k < J.b.count, 0 ≤ req k ∧ (stage : ℤ)+req k < Δ ∧ 81+req k < Δ

/-- The batch moved by `Δ`. -/
def h2q3cecBatch {w : ℕ} {J : SelectorTileScheduledJob w} {Δ stage : ℕ} {req : ℕ → ℤ}
    (H : H2Q3CECMoveOk J Δ stage req) : SelectorTileBatch (h2q3cecDiv J.d Δ H.hw H.hTab) where
  state := J.b.state
  requests := J.b.requests+Δ
  results := J.b.results+Δ
  count := J.b.count
  source := fun k => J.b.source k+Δ
  value := J.b.value
  stateLower := J.b.stateLower
  stateFrame := by
    intro z h1 h2
    have := J.state
    have := H.hΔ
    exact h2q3cecDiv_prot_low J.d Δ H.hw H.hTab (by omega) (by omega)
  requestLower := by have := J.b.requestLower; omega
  resultLower := by have := J.b.resultLower; omega
  addressUpper := by have := H.hRes; omega
  requestFrame := by
    intro j hj
    have := h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.requestFrame j hj)
    simpa [add_right_comm] using this
  resultFrame := by
    intro j hj
    have := h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.resultFrame j hj)
    simpa [add_right_comm] using this
  sourceFrame := fun j hj => h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab (J.b.sourceFrame j hj)
  sourceOutsideState := by
    intro j hj
    have := (J.b.sourceFrame j hj).1
    have := J.state
    have := H.hΔ
    right; omega
  sourceOutsideResults := by
    intro j hj
    have := J.b.sourceOutsideResults j hj
    omega
  sourceWord := H.hSrc
  valueBits := J.b.valueBits
  scaledWord := J.b.scaledWord

section Cell

variable {w : ℕ} {J : SelectorTileScheduledJob w} {Δ stage : ℕ} {req : ℕ → ℤ}
  (H : H2Q3CECMoveOk J Δ stage req)

theorem h2q3cec_caller_shift {z : ℤ} (h : J.b.RuntimeCallerCell J.p.start z) :
    (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (z+Δ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have := H.hΔ
  refine ⟨by omega, by push_cast; omega, h2q3cecDiv_prot_shift J.d Δ H.hw H.hTab h3, by omega, ?_, ?_⟩
  · show z+Δ < J.b.requests+Δ ∨ J.b.requests+Δ+(J.b.count : ℤ) ≤ z+Δ
    omega
  · show z+Δ < J.b.results+Δ ∨ J.b.results+Δ+(J.b.count : ℤ) ≤ z+Δ
    omega

theorem h2q3cec_caller_low {z : ℤ} (h1 : 55 ≤ z) (h2 : z < 65 ∨ 77 ≤ z) (h3 : z < Δ+10) :
    (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) z := by
  have := J.b.requestLower
  have := J.b.resultLower
  have := J.b.stateLower
  have := J.h.low
  refine ⟨h1, by push_cast; omega, h2q3cecDiv_prot_low J.d Δ H.hw H.hTab (by omega) h3, h2, ?_, ?_⟩
  · left; show z < J.b.requests+Δ; omega
  · left; show z < J.b.results+Δ; omega

end Cell

/-- **The moved job.** -/
def h2q3cecMove {w : ℕ} (J : SelectorTileScheduledJob w) (Δ stage : ℕ) (req : ℕ → ℤ)
    (H : H2Q3CECMoveOk J Δ stage req) : SelectorTileScheduledJob w where
  p := h2q3cecArena J.p Δ
  h := ⟨J.h.width, by have := J.h.low; show 46 ≤ J.p.start+Δ; omega, J.h.rows, J.h.inner,
    J.h.cols, J.h.rank, by rw [(h2q3cecArena_shift J.p Δ).1]; push_cast; exact H.hEnd⟩
  F := J.F
  d := h2q3cecDiv J.d Δ H.hw H.hTab
  b := h2q3cecBatch H
  inputL := fun a => J.inputL (a-Δ)
  inputR := fun a => J.inputR (a-Δ)
  A := J.A
  B := J.B
  rows := J.rows
  cols := J.cols
  ids := J.ids+Δ
  offsets := 81
  tile := J.tile+Δ
  request := req
  offset := J.offset
  state := J.state
  reqEnd := by
    have := J.reqEnd
    show J.b.requests+Δ+(J.b.count : ℤ) ≤ ((J.p.start+Δ : ℕ) : ℤ)
    push_cast; omega
  arenaLower := by have := J.arenaLower; show 81 ≤ J.p.start+Δ; omega
  idsLower := by have := J.idsLower; omega
  idsEnd := by have := H.hIds; show J.ids+Δ+(J.b.count : ℤ) < _; omega
  idsApart := by
    have := J.idsApart
    show J.ids+Δ+(J.b.count : ℤ) ≤ J.b.requests+Δ ∨ J.b.requests+Δ+(J.b.count : ℤ) ≤ J.ids+Δ
    omega
  offsetsAddr := by
    intro j hj
    obtain ⟨r0, r1, r2⟩ := H.hReq j hj
    have := J.b.requestLower
    have := J.b.stateLower
    have := H.hEnd
    have := J.p.start_le_endAddress
    refine ⟨by omega, by omega, Or.inl ?_⟩
    show 81+req j < J.b.requests+Δ
    omega
  gatherSource := by
    intro j hj
    show J.b.source j+Δ = J.tile+Δ+J.offset j
    rw [J.gatherSource j hj]; ring
  scale := J.scale
  source := by
    intro a ha
    show J.b.source a+Δ = _
    rw [J.source a ha, (h2q3cecArena_shift J.p Δ).2.2.2]
    simp only [selectorTraceAddress, h2q3cecArena]
    push_cast
    omega
  value := J.value
  packL := by
    intro x
    show J.inputL ((h2q3cecArena J.p Δ).leftInput+_-Δ) = _
    rw [(h2q3cecArena_shift J.p Δ).2.1, show J.p.leftInput+Δ+(finFunctionFinEquiv x).val-Δ =
      J.p.leftInput+(finFunctionFinEquiv x).val by omega]
    exact J.packL x
  packR := by
    intro x
    show J.inputR ((h2q3cecArena J.p Δ).rightInput+_-Δ) = _
    rw [(h2q3cecArena_shift J.p Δ).2.2.1, show J.p.rightInput+Δ+(finFunctionFinEquiv x).val-Δ =
      J.p.rightInput+(finFunctionFinEquiv x).val by omega]
    exact J.packR x
  scatter :=
    { desc := J.scatter.desc+Δ
      base := stage
      mailbox := by
        have := H.hΔ
        exact h2q3cec_caller_low H (by norm_num) (by norm_num) (by omega)
      descriptor := fun k hk => by
        have := h2q3cec_caller_shift H (J.scatter.descriptor k hk)
        show (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (J.scatter.desc+Δ+k)
        rw [add_right_comm]; exact this
      idsProtected := fun k hk => by
        have := h2q3cec_caller_shift H (J.scatter.idsProtected k hk)
        show (h2q3cecBatch H).RuntimeCallerCell (J.p.start+Δ) (J.ids+Δ+k)
        rw [add_right_comm]; exact this
      targetProtected := fun k hk => by
        obtain ⟨r0, r1, r2⟩ := H.hReq k hk
        have := H.hStage
        exact h2q3cec_caller_low H (by omega) (Or.inr (by omega)) (by omega)
      apartIds := fun k hk => by
        obtain ⟨r0, r1, r2⟩ := H.hReq k hk
        have := J.idsLower
        left; show (stage : ℤ)+req k < J.ids+Δ; omega }
  scatterLower := by have := J.scatterLower; show 81 ≤ J.scatter.desc+Δ; omega
  controls := fun z h1 h2 => by
    have := H.hΔ
    exact h2q3cec_caller_low H (by omega) (Or.inr h1) (by omega)
  targetsApart := fun j hj => by
    obtain ⟨r0, r1, r2⟩ := H.hReq j hj
    have := H.hStage
    right; show 80 < (stage : ℤ)+req j; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (1): `h2q3cec_vjobs`

Job `j` with `b.count = 0` is its own virtual job. Otherwise its virtual job is
`h2q3cecMove (T.jobs j) Δ stage (zl ∘ cell j)` with `Δ = hi+slab−1`: every address of the job is
below `hi` (`H2QTilePure`'s `h2JobCells` bound, the caller cells below the arena start), so the
moved job fits by the headroom `2·hi+slab ≤ 2^(w-1)` (`H2Q3CLay`); the targets
`stage+z ≤ (hi−1)+(slab−1) < Δ` (`stage` is below the arena start of a job with a row).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (1, vjobs) -/
theorem h2q3cec_vjobs_done : stub_pi% @h2q3cec_vjobs.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  classical
  have hPure := h.2.2.2.2.2.2.2.2.1
  have hLay := h.2.2.2.2.2.2.2.2.2.1
  have hComp := h.2.2.2.2.2.2.1
  have hPlan := h.2.2.2.2.2.1
  obtain ⟨hlo128, hlohi, -, -, -, -, -, -, hcells, -⟩ := hPure
  obtain ⟨hw12, -, -, hst128, -, ⟨-, hroom⟩, -⟩ := hLay
  obtain ⟨hJob, -, -, hzl, -⟩ := hComp
  have hcnt : ∀ j : Fin J.T.total, (J.T.jobs j).b.count = (h2q3cecL J j).length :=
    fun j => hPlan.2.2.2.2.1 j
  set slab := slabWidth x hp with hslab
  set Δ := J.T.hi+slab-1 with hΔ
  have hroomZ : 2*(J.T.hi : ℤ)+slab ≤ (2 : ℤ)^(J.T.w-1) := by exact_mod_cast hroom
  have hΔz : (Δ : ℤ) = J.T.hi+slab-1 := by omega
  have hw : (10 : ℤ) < 2^(J.T.w-1) := by
    have : (2 : ℤ)^11 ≤ 2^(J.T.w-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  let req : ℕ → ℕ → ℤ := fun j k => ((J.zl (J.cell j k) : ℕ) : ℤ)
  have HOk : ∀ j (hj : j < J.T.total), (J.T.jobs j).b.count ≠ 0 →
      H2Q3CECMoveOk (J.T.jobs j) Δ J.T.stage (req j) := by
    intro j hj hc0
    set K := J.T.jobs j with hK
    have hpos : 0 < K.b.count := Nat.pos_of_ne_zero hc0
    have hLpos : 0 < (h2q3cecL J ⟨j,hj⟩).length := hcnt ⟨j,hj⟩ ▸ hpos
    have hslab0 : 0 < slab := (((h2q3cecL J ⟨j,hj⟩).get ⟨0,hLpos⟩).1).pos
    obtain ⟨hbase, -, -, hrowsC, -, -⟩ := hJob ⟨j,hj⟩
    -- every address of the job is below `hi`
    have hcell : ∀ z : ℤ, (((K.p.start : ℤ) ≤ z ∧ z ≤ K.p.endAddress) ∨
        (K.b.state ≤ z ∧ 128 ≤ z ∧ z < K.b.results+K.b.count) ∨
        (K.d.table ≤ z ∧ z < K.d.table+K.d.bits) ∨ (∃ i < K.b.count, z = K.b.source i)) →
        z < J.T.hi := fun z hz => (hcells z (Or.inr ⟨j, hj, Or.inr hz⟩)).2
    have hend : (K.p.endAddress : ℤ) < J.T.hi :=
      hcell _ (Or.inl ⟨by exact_mod_cast K.p.start_le_endAddress, le_rfl⟩)
    have hstage : (J.T.stage : ℤ) < K.p.start := by
      have := (K.scatter.targetProtected 0 hpos).2.1
      obtain ⟨-, -, hreq0, -, -⟩ := hrowsC 0 (hcnt ⟨j,hj⟩ ▸ hpos)
      rw [hbase, hreq0] at this
      omega
    have hst : (K.p.start : ℤ) ≤ K.p.endAddress := by exact_mod_cast K.p.start_le_endAddress
    refine ⟨hw, by omega, by omega, fun hb0 => ?_, ?_, fun k hk => ?_, ?_, hst128, fun k hk => ?_⟩
    · have := hcell (K.d.table+K.d.bits-1) (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
      omega
    · have h1 := K.b.resultLower
      have h2 := K.b.requestLower
      have h3 := K.state
      by_cases h128 : 128 ≤ K.b.results+K.b.count-1
      · have := hcell (K.b.results+K.b.count-1) (Or.inr (Or.inl ⟨by omega, h128, by omega⟩))
        omega
      · omega
    · have := hcell (K.b.source k) (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩)))
      omega
    · have := (K.scatter.idsProtected (K.b.count-1) (by omega)).2.1
      have e : ((K.b.count-1 : ℕ) : ℤ) = K.b.count-1 := by omega
      rw [e] at this
      omega
    · have hk' : k < (h2q3cecL J ⟨j,hj⟩).length := hcnt ⟨j,hj⟩ ▸ hk
      obtain ⟨-, -, -, -, hz⟩ := hrowsC k hk'
      have hlt := (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk'⟩).1).isLt
      have e : J.zl (J.cell j k) < slab := hz ▸ hlt
      have e' : (req j k) < slab := by show ((J.zl (J.cell j k) : ℕ) : ℤ) < slab; exact_mod_cast e
      refine ⟨by positivity, by omega, by omega⟩
  refine ⟨fun j => if hj : j < J.T.total then
      (if hc : (J.T.jobs j).b.count = 0 then J.T.jobs j
        else h2q3cecMove (J.T.jobs j) Δ J.T.stage (req j) (HOk j hj hc))
    else J.T.jobs j, fun j => ?_⟩
  obtain ⟨hbase, -, -, hrowsC, hA, hB⟩ := hJob j
  have hc := hcnt j
  simp only [j.isLt, ↓reduceDIte]
  by_cases hc0 : (J.T.jobs j).b.count = 0
  · simp only [hc0, ↓reduceDIte]
    refine ⟨hbase, hc, fun i hi => by omega, rfl, rfl, rfl, rfl, fun i _ => rfl,
      fun i hi => by omega, hA, hB⟩
  · simp only [hc0, ↓reduceDIte]
    refine ⟨rfl, hc, fun i hi => ?_, rfl, rfl, rfl, rfl, fun i _ => rfl, fun i hi => ?_, hA, hB⟩
    · have H := HOk j.val j.isLt hc0
      obtain ⟨-, -, r2⟩ := H.hReq i hi
      have := (J.T.jobs j).idsLower
      show 81+req j i < (J.T.jobs j).ids+Δ
      omega
    · obtain ⟨e1, e2, -, -, e5⟩ := hrowsC i hi
      exact ⟨e1, e2, by show ((J.zl (J.cell j i) : ℕ) : ℤ) = _; rw [e5]⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (2): `h2q3cec_fold`

Row `i` of job `j` contributes the same product to the compact cell `cell j i < width`
(`T.jobs`) and to the slab row `zl (cell j i)` (the virtual job), so the per-job contribution to
slab row `z` is the sum of the compact contributions over the cells `c < width` with `zl c = z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (2, fold) -/
theorem h2q3cec_fold_done : stub_pi% @h2q3cec_fold.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  have hComp := h.2.2.2.2.2.2.1
  have hPlan := h.2.2.2.2.2.1
  obtain ⟨hJob, -, -, hzl, hmono⟩ := hComp
  refine ⟨hzl, hmono, fun z _ => ?_⟩
  have hjob : ∀ j (hj : j < J.T.total), (vjobs j).contribution ((J.T.stage : ℤ)+z) =
      ∑ c ∈ (Finset.range J.T.width).filter (fun c => J.zl c = z),
        (J.T.jobs j).contribution ((J.T.stage : ℤ)+c) := by
    intro j hj
    obtain ⟨hb1, hc1, -, -, -, -, -, hprod, hrow, -, -⟩ := hV ⟨j, hj⟩
    obtain ⟨hb2, -, -, hrow2, -, -⟩ := hJob ⟨j, hj⟩
    have hcnt : (J.T.jobs j).b.count = (h2q3cecL J ⟨j,hj⟩).length := hPlan.2.2.2.2.1 ⟨j,hj⟩
    unfold SelectorTileScheduledJob.contribution
    rw [Finset.sum_comm, hc1, hcnt]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    obtain ⟨-, -, hreq, hcl, hzc⟩ := hrow2 k hk
    obtain ⟨-, -, hvreq⟩ := hrow k hk
    rw [hb1, hvreq, hb2, hreq, hprod k (hc1 ▸ hk)]
    have e : ∀ c ∈ (Finset.range J.T.width).filter (fun c => J.zl c = z),
        (if (J.T.stage : ℤ)+(c : ℤ) = (J.T.stage : ℤ)+((J.cell j k : ℕ) : ℤ) then
          ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows k) ((J.T.jobs j).cols k) else 0) =
        if c = J.cell j k then
          ((J.T.jobs j).A*(J.T.jobs j).B) ((J.T.jobs j).rows k) ((J.T.jobs j).cols k) else 0 := by
      intro c _
      simp only [add_right_inj, Nat.cast_inj]
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
    simp only [Finset.mem_filter, Finset.mem_range, add_right_inj, hzc]
    by_cases hz : ((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val = z
    · have e1 : (z : ℤ) = (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val : ℤ) := by exact_mod_cast hz.symm
      simp only [e1, hcl, hz, and_self, ↓reduceIte]
    · have e1 : (z : ℤ) ≠ (((h2q3cecL J ⟨j,hj⟩).get ⟨k,hk⟩).1.val : ℤ) := by
        intro e; exact hz (by exact_mod_cast e.symm)
      simp only [e1, hz, and_false, ↓reduceIte]
  unfold h2CTarget
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj => hjob j (Finset.mem_range.1 hj)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (3): `h2q3cec_bank`

The anchor cutoff and the zeta identity, read off `H2ADictAt` (inside `H2ADictedNat` of
`H2MOwnedAt'` of `J.I.At`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `H2ADictAt` of the dictionary of `J`. -/
theorem h2q3cec_dictAt {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ ra fra, H2ADictAt ps J.I.D lim hn source plan b hb mem live ra fra := by
  have hI := h.2.2.2.2.1
  have hOwn := hI.2.2.2.2.1
  obtain ⟨_,_,_,_,hNat,-⟩ := hOwn
  obtain ⟨ra,fra,_,_,_,_,_,_,_,hDA,-⟩ := hNat
  exact ⟨ra, fra, hDA⟩

/-- (3, bank) -/
theorem h2q3cec_bank_done : stub_pi% @h2q3cec_bank.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨ra, fra, hDA⟩ := h2q3cec_dictAt J h
  obtain ⟨ctx,_,_,_,_,_,_,_,_,hcut,_,hz⟩ := hDA
  exact ⟨hcut, hz⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (4): `h2q3cec_select`, `h2q3cec_selRep`

The anchor-based select `h2q3cecSel` is select-exact and routed (`H2MOwnerFacts`), and it depends
on the request only through its query word (for a group both requests are routed to).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The owner facts of `J`. -/
theorem h2q3cec_ownerFacts {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage}
    {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    H2MOwnerFacts J.I.hc J.I.O :=
  h.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.1

/-- The anchors of a request depend only on its query word. -/
theorem h2q3cec_anchors_query {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {z z' : Fin (h2QReqs x hp)} (hq : D.query z = D.query z') :
    D.anchors hc z = D.anchors hc z' := by
  unfold H2ADict.anchors
  generalize hc z = c
  generalize hc z' = c'
  revert c c'
  rw [hq]
  intro c c'
  rfl

/-- (4, select) -/
theorem h2q3cec_select_done : stub_pi% @h2q3cec_select.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨hCopy, hSel, hRoute, -⟩ := h2q3cec_ownerFacts J h
  refine ⟨hCopy, fun u g β hcop => ⟨?_, fun hb' => ⟨β, hb'.1, hb'.2, rfl⟩⟩, ?_⟩
  · rintro ⟨β', hβ', hown, hkey⟩
    have hc' : J.I.O.copied g β' := hown ▸ hCopy u β' hβ'
    have hs : J.I.O.select u g (J.I.O.key g β') := (hSel u g β' hc').2 ⟨hβ', hown⟩
    rw [hkey] at hs
    exact (hSel u g β hcop).1 hs
  · rintro u g k ⟨β, hβ, hown, hkey⟩
    have hc' : J.I.O.copied g β := hown ▸ hCopy u β hβ
    have hs : J.I.O.select u g (J.I.O.key g β) := (hSel u g β hc').2 ⟨hβ, hown⟩
    rw [hkey] at hs
    exact hRoute u g k hs

/-- (4', selRep) -/
theorem h2q3cec_selRep_done : stub_pi% @h2q3cec_selRep.stmt := by
  intro x _ hp J hOwn z z' g hq hg hg' k
  unfold h2q3cecSel
  rw [h2q3cec_anchors_query J.I.D J.I.hc hq]
  constructor
  · rintro ⟨β, hβ, hown, hkey⟩
    exact ⟨β, hβ, (hOwn z z' g β hq hg hg').1 hown, hkey⟩
  · rintro ⟨β, hβ, hown, hkey⟩
    exact ⟨β, hβ, (hOwn z z' g β hq hg hg').2 hown, hkey⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (5): `h2q3cec_sched`

Row `(j, i)` ↦ the route incidence `⟨z, gs (sOf j)⟩` of its incidence `p = (z, row)`, a
bijection onto `Σ z, route z`, composed with `(ownerRouteIncidencePairEquiv route).symm`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}

/-- The rows' table of `J`. -/
theorem h2q3cec_rowsAt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ rowT' fr', H2Q3CRowsAt' J.I.D J.I.rl J.I.rw J.I.il J.I.wPtr J.I.iPtr mem live rowT' fr' :=
  ⟨_, _, h.2.2.2.2.1.2.2.2.2.2⟩

/-- The owner tables of `J`. -/
theorem h2q3cec_tabsAt (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    ∃ grp rOff aOff fr', H2MTabsAt' J.I.hc J.I.O J.I.gs J.I.slot J.I.valPtr J.I.rl J.I.sk J.I.rPtr
      J.I.aPtr mem live grp rOff aOff fr' :=
  ⟨_, _, _, _, h.2.2.2.2.1.2.2.2.2.1.2.2.2.2.2.2.2⟩

/-- Membership in the incidences of a job. -/
theorem h2q3cec_memL (J : H2Q3CJW x hp) (j : Fin J.T.total) (p : Fin (h2QReqs x hp) × ℕ) :
    p ∈ h2q3cecL J j ↔ p ∈ J.I.il (J.sOf j) ∧
      (p.2/(J.T.jobs j).p.rows^(J.T.jobs j).p.depth = J.rb j ∧
        J.I.D.job p.1/(J.T.jobs j).p.cols^(J.T.jobs j).p.depth = J.cb j) := by
  simp [h2q3cecL, h2Q3CJobList, List.mem_filter]

/-- Two incidences of one record with the same request are equal (the row of a request
is forced: the representatives' queries are distinct). -/
theorem h2q3cec_il_req (J : H2Q3CJW x hp)
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) (s : Fin J.I.ng)
    {p p' : Fin (h2QReqs x hp) × ℕ} (hp1 : p ∈ J.I.il s) (hp2 : p' ∈ J.I.il s) (he : p.1 = p'.1) :
    p = p' := by
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨-, -, -, -, -, -, -, hnd, -, -, -, hrep⟩ := hRows.2.2 s
  obtain ⟨h1, q1, -⟩ := hrep p hp1
  obtain ⟨h2, q2, -⟩ := hrep p' hp2
  have hq : ((J.I.rw s).map J.I.D.query).get ⟨p.2, by simpa using h1⟩ =
      ((J.I.rw s).map J.I.D.query).get ⟨p'.2, by simpa using h2⟩ := by
    simp only [List.get_eq_getElem, List.getElem_map]
    simp only [List.get_eq_getElem] at q1 q2
    rw [q1, q2, he]
  have := congrArg Fin.val (hnd.get_inj_iff.mp hq)
  exact Prod.ext he this

end

/-- (5, sched) -/
theorem h2q3cec_sched_done : stub_pi% @h2q3cec_sched.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨grp, rOff, aOff, fr'', hTabs⟩ := h2q3cec_tabsAt J h
  have hPlan := h.2.2.2.2.2.1
  have hgsInj : Function.Injective J.I.gs := hTabs.1
  have hRoute : ∀ z g, g ∈ J.I.O.route z ↔ ∃ s ∈ J.I.rl z, J.I.gs s = g :=
    fun z => (hTabs.2.2.2.2.2.2.2.2.1 z).2.2.2.2.2
  have hUniq := hPlan.2.2.2.2.2
  have hRowLen : ∀ j : Fin J.T.total, (vjobs j.val).b.count = (h2q3cecL J j).length :=
    fun j => (hV j).2.1
  have hin : ∀ j p, p ∈ h2q3cecL J j → J.I.gs (J.sOf j) ∈ J.I.O.route p.1 := by
    intro j p hp'
    have hil := ((h2q3cec_memL J j p).1 hp').1
    obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, -⟩ := hRows.2.2 (J.sOf j)
    exact (hRoute p.1 _).2 ⟨J.sOf j, (hrl p.1).2 ⟨p.2, hil⟩, rfl⟩
  let f : SelectorScheduledRow (total := J.T.total) vjobs →
      Σ q : Fin (h2QReqs x hp), ↥(J.I.O.route q) := fun row =>
    ⟨((h2q3cecL J row.1).get ⟨row.2.val, hRowLen row.1 ▸ row.2.isLt⟩).1,
      ⟨J.I.gs (J.sOf row.1), hin row.1 _ (List.get_mem _ _)⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨j, i⟩ ⟨j', i'⟩ he
      have e1 := congrArg (fun y => (y.1, y.2.val)) he
      simp only [f, Prod.mk.injEq] at e1
      obtain ⟨ez, eg⟩ := e1
      have es : J.sOf j = J.sOf j' := hgsInj eg
      have hp1 := (h2q3cec_memL J j _).1 (List.get_mem (h2q3cecL J j) ⟨i.val, hRowLen j ▸ i.isLt⟩)
      have hp2 := (h2q3cec_memL J j' _).1 (List.get_mem (h2q3cecL J j') ⟨i'.val, hRowLen j' ▸ i'.isLt⟩)
      have hpp := h2q3cec_il_req J h (J.sOf j) hp1.1 (es ▸ hp2.1) ez
      have hjj : j = j' := (hUniq _ _ hp1.1).unique ⟨rfl, hp1.2⟩ ⟨es.symm, hpp ▸ hp2.2⟩
      subst hjj
      have hnd : (h2q3cecL J j).Nodup := by
        obtain ⟨-, -, -, -, -, -, -, -, hil, -, -, -⟩ := hRows.2.2 (J.sOf j)
        exact hil.filter _
      have hii := congrArg Fin.val (hnd.get_inj_iff.mp hpp)
      exact Sigma.ext rfl (heq_of_eq (Fin.ext hii))
    · rintro ⟨z, g, hg⟩
      obtain ⟨s, hs, rfl⟩ := (hRoute z g).1 hg
      obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, -⟩ := hRows.2.2 s
      obtain ⟨i, hzi⟩ := (hrl z).1 hs
      obtain ⟨j, ⟨hjs, hc⟩, -⟩ := hUniq s (z, i) hzi
      have hmem : (z, i) ∈ h2q3cecL J j := (h2q3cec_memL J j _).2 ⟨hjs ▸ hzi, hc⟩
      obtain ⟨t, ht⟩ := List.mem_iff_get.1 hmem
      refine ⟨⟨j, ⟨t.val, (hRowLen j).symm ▸ t.isLt⟩⟩, ?_⟩
      subst hjs
      have ht' : (h2q3cecL J j).get ⟨t.val, _⟩ = (z, i) := ht
      exact Sigma.subtype_ext (by simp only [f]; rw [ht']) rfl
  refine ⟨(Equiv.ofBijective f hf).trans (ownerRouteIncidencePairEquiv J.I.O.route).symm,
    fun row hi => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (6): `h2q3cec_operands`

The operand embedding of a row: `inner k = finFunctionFinEquiv.symm (slot g k)`. The `A` panel row
of the row's incidence `p = (z, row)` is the representative `(rw s)[row]`, whose select equals
`z`'s (`h2q3cec_selRep`); the `B` panel column is `job z`, whose `valPtr` cell is the compressed
operand over bank column `(tag g, job z)` with `tag g = request z`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Menu tiles have an inner dimension `> 1`. -/
theorem h2q3cec_inner_gt (M : H2MMenu) {e : ℕ} {a : SelectorArenaMenuAction}
    (ha : M.tiles[e]? = some a) : 1 < a.inner := by
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨hl, hR⟩ := List.forall₂_iff_get.1 M.hTiles
  have := hR e (by omega) he
  simp only [List.get_eq_getElem] at this
  rw [this.2.1]
  exact (M.entries[e]'(by omega)).base.hk

/-- (6, operands) -/
theorem h2q3cec_operands_done : stub_pi% @h2q3cec_operands.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h hOwn vjobs hV j i hi
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  obtain ⟨grp, rOff, aOff, fr'', hTabs⟩ := h2q3cec_tabsAt J h
  obtain ⟨ra, fra, hDA⟩ := h2q3cec_dictAt J h
  obtain ⟨-, -, -, hTag⟩ := h2q3cec_ownerFacts J h
  have hPlan := h.2.2.2.2.2.1
  have hRoute : ∀ z g, g ∈ J.I.O.route z ↔ ∃ s ∈ J.I.rl z, J.I.gs s = g :=
    fun z => (hTabs.2.2.2.2.2.2.2.2.1 z).2.2.2.2.2
  obtain ⟨-, -, -, hrows, hinner, hcols, hdepth, -, hrow, hA, hB⟩ := hV j
  -- the incidence and its record
  set L := h2q3cecL J j with hL
  set p := L.get ⟨i,hi⟩ with hp_def
  set s := J.sOf j with hs
  set g := J.I.gs s with hg
  have hpL := (h2q3cec_memL J j p).1 (List.get_mem L ⟨i,hi⟩)
  obtain ⟨hpil, hrb, hcb⟩ := hpL
  obtain ⟨-, -, -, -, -, -, -, -, -, hrl, -, hrep⟩ := hRows.2.2 s
  have hgz : g ∈ J.I.O.route p.1 := (hRoute p.1 g).2 ⟨s, (hrl p.1).2 ⟨p.2, hpil⟩, rfl⟩
  obtain ⟨hp2, hq, hsrep⟩ := hrep p hpil
  have hgrep : g ∈ J.I.O.route ((J.I.rw s).get ⟨p.2, hp2⟩) := (hRoute _ g).2 ⟨s, hsrep, rfl⟩
  -- the key bound
  have hkeys : J.I.O.keys g < (vjobs j.val).p.inner^(vjobs j.val).p.depth := by
    obtain ⟨a, ha, -, -, hin, -, -, hdep⟩ := hPlan.2.2.2.1.1 j
    rw [hinner, hdepth, hin, hdep]
    exact Nat.lt_pow_succ_log_self (h2q3cec_inner_gt M ha) _
  let inner : J.I.O.K g ↪ (Fin (vjobs j.val).p.depth → Fin (vjobs j.val).p.inner) :=
    ⟨fun k => finFunctionFinEquiv.symm ⟨(J.I.slot g k).val, (J.I.slot g k).isLt.trans hkeys⟩,
      fun k k' e => by
        have := congrArg Fin.val (finFunctionFinEquiv.symm.injective e)
        exact (J.I.slot g).injective (Fin.ext this)⟩
  have hinv : ∀ k, (finFunctionFinEquiv (inner k)).val = (J.I.slot g k).val := by
    intro k
    show (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val = _
    rw [Equiv.apply_symm_apply]
  -- the row word
  obtain ⟨hrw, hcw, -⟩ := hrow i hi
  have hidx : J.rb j*(vjobs j.val).p.rows^(vjobs j.val).p.depth+
      (finFunctionFinEquiv ((vjobs j.val).rows i)).val = p.2 := by
    rw [hrw, hrows, hdepth, ← hrb]
    exact Nat.div_add_mod' _ _
  have hcidx : J.cb j*(vjobs j.val).p.cols^(vjobs j.val).p.depth+
      (finFunctionFinEquiv ((vjobs j.val).cols i)).val = J.I.D.job p.1 := by
    rw [hcw, hcols, hdepth, ← hcb]
    exact Nat.div_add_mod' _ _
  -- the A panel at the row
  have hArow : ∀ c, (vjobs j.val).A ((vjobs j.val).rows i) c =
      if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
          J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
          ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
      then 1 else 0 := by
    intro c
    rw [hA]
    have hlt : J.rb j*(vjobs j.val).p.rows^(vjobs j.val).p.depth+
        (finFunctionFinEquiv ((vjobs j.val).rows i)).val < (J.I.rw s).length := hidx ▸ hp2
    simp only [hlt, ↓reduceDIte]
    have key : ∀ n (hn : n < (J.I.rw s).length), n = p.2 →
        (if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
          ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨n, hn⟩),
            J.I.O.owner ((J.I.rw s).get ⟨n, hn⟩) β = g ∧
            ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
        then (1 : ℤ) else 0) =
        if (finFunctionFinEquiv c).val < J.I.O.keys g ∧
          ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
            J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
            ((J.I.slot g) (J.I.O.key g β)).val = (finFunctionFinEquiv c).val
        then 1 else 0 := by
      intro n hn e
      subst e
      rfl
    exact key _ _ hidx
  refine ⟨inner, fun k => ?_, fun k hk => ?_, fun k => ?_⟩
  · rw [hArow, hinv]
    have hiff : ((J.I.slot g k).val < J.I.O.keys g ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw s).get ⟨p.2, hp2⟩),
          J.I.O.owner ((J.I.rw s).get ⟨p.2, hp2⟩) β = g ∧
          ((J.I.slot g) (J.I.O.key g β)).val = (J.I.slot g k).val) ↔ h2q3cecSel J p.1 g k := by
      rw [← h2q3cec_selRep_done J hOwn hq hgrep hgz k]
      constructor
      · rintro ⟨-, β, hβ, hown, hkey⟩
        exact ⟨β, hβ, hown, (J.I.slot g).injective (Fin.ext hkey)⟩
      · rintro ⟨β, hβ, hown, hkey⟩
        exact ⟨(J.I.slot g k).isLt, β, hβ, hown, by rw [hkey]⟩
    simp only [hiff]
  · rw [hArow]
    have hge : ¬ (finFunctionFinEquiv k).val < J.I.O.keys g := by
      intro hlt
      apply hk
      refine ⟨(J.I.slot g).symm ⟨_, hlt⟩, ?_⟩
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      rw [hinv]
      simp
    simp only [hge, false_and, ↓reduceIte]
  · rw [hB, hinv, hcidx]
    have hjob : J.I.D.job p.1 < J.I.D.cols := by
      obtain ⟨_,_,_,_,_,_,_,_,hz,_⟩ := hDA
      exact (hz p.1).2
    simp only [(J.I.slot g k).isLt, hjob, and_self, ↓reduceIte]
    have hv := ((hTabs.2.2.2.2.2.2.2.1 s).2.2.2) k ⟨J.I.D.job p.1, hjob⟩
    rw [hv, hTag p.1 g hgz]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, cert part (6'): `h2q3cec_ready`

The virtual route memory of each virtual job: the requests at `[ids, ids+count)`, and below `ids`
the offset of the row requesting `a−offsets` (well defined: the requests of one job are distinct).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (6', ready) -/
theorem h2q3cec_ready_done : stub_pi% @h2q3cec_ready.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h vjobs hV
  classical
  obtain ⟨rowT', fr', hRows⟩ := h2q3cec_rowsAt J h
  -- distinct requests in a job
  have hdist : ∀ (t : Fin J.T.total) k l, k < (vjobs t.val).b.count → l < (vjobs t.val).b.count →
      (vjobs t.val).request k = (vjobs t.val).request l → k = l := by
    intro t k l hk hl he
    obtain ⟨-, hcnt, -, -, -, -, -, -, hrow, -, -⟩ := hV t
    rw [hcnt] at hk hl
    rw [(hrow k hk).2.2, (hrow l hl).2.2] at he
    have he' : ((h2q3cecL J t).get ⟨k,hk⟩).1 = ((h2q3cecL J t).get ⟨l,hl⟩).1 :=
      Fin.ext (by exact_mod_cast he)
    have hp1 := (h2q3cec_memL J t _).1 (List.get_mem (h2q3cecL J t) ⟨k,hk⟩)
    have hp2 := (h2q3cec_memL J t _).1 (List.get_mem (h2q3cecL J t) ⟨l,hl⟩)
    have hpp := h2q3cec_il_req J h (J.sOf t) hp1.1 hp2.1 he'
    have hnd : (h2q3cecL J t).Nodup := by
      obtain ⟨-, -, -, -, -, -, -, -, hil, -, -, -⟩ := hRows.2.2 (J.sOf t)
      exact hil.filter _
    exact congrArg Fin.val (hnd.get_inj_iff.mp hpp)
  let vm : Fin J.T.total → ℕ → ℤ := fun t a =>
    let V := vjobs t.val
    if V.ids ≤ (a : ℤ) then V.request ((a : ℤ)-V.ids).toNat
    else if hk : ∃ k, k < V.b.count ∧ V.offsets+V.request k = (a : ℤ) then V.offset hk.choose else 0
  refine ⟨⟨0, 2^J.T.w, 0⟩, vm, fun t => ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i hi => ?_⟩⟩
  · have h1 := (vjobs t.val).idsLower
    have h2 := (vjobs t.val).idsEnd
    have h3 : (2 : ℤ)^(J.T.w-1) ≤ ((2^J.T.w : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    refine ⟨⟨by omega, by show _ < ((2^J.T.w : ℕ) : ℤ); omega⟩, ?_⟩
    have e : (((vjobs t.val).ids+i).toNat : ℤ) = (vjobs t.val).ids+i := Int.toNat_of_nonneg (by omega)
    simp only [vm, e, show (vjobs t.val).ids ≤ (vjobs t.val).ids+i by omega, ↓reduceIte,
      add_sub_cancel_left, Int.toNat_natCast]
  · obtain ⟨h1, h2, -⟩ := (vjobs t.val).offsetsAddr i hi
    obtain ⟨-, -, hoff, -⟩ := hV t
    have h4 := hoff i hi
    have h3 : (2 : ℤ)^(J.T.w-1) ≤ ((2^J.T.w : ℕ) : ℤ) := by
      push_cast; exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    refine ⟨⟨by omega, by show _ < ((2^J.T.w : ℕ) : ℤ); omega⟩, ?_⟩
    have e : (((vjobs t.val).offsets+(vjobs t.val).request i).toNat : ℤ) =
        (vjobs t.val).offsets+(vjobs t.val).request i := Int.toNat_of_nonneg (by omega)
    have key : ∀ hk : (∃ k, k < (vjobs t.val).b.count ∧
        (vjobs t.val).offsets+(vjobs t.val).request k = (vjobs t.val).offsets+(vjobs t.val).request i),
        (vjobs t.val).offset hk.choose = (vjobs t.val).offset i := by
      intro hk
      obtain ⟨hk1, hk2⟩ := hk.choose_spec
      rw [hdist t _ i hk1 hi (by omega)]
    have hex : ∃ k, k < (vjobs t.val).b.count ∧
        (vjobs t.val).offsets+(vjobs t.val).request k =
          (vjobs t.val).offsets+(vjobs t.val).request i := ⟨i, hi, rfl⟩
    simp only [vm, e, show ¬ (vjobs t.val).ids ≤ (vjobs t.val).offsets+(vjobs t.val).request i by omega,
      ↓reduceIte, hex, dite_true]
    exact key _
  · obtain ⟨-, hcnt, -, -, -, -, -, -, hrow, -, -⟩ := hV t
    have hi' : i < (vjobs t.val).b.count := hcnt ▸ hi
    have h1 := (vjobs t.val).idsLower
    have e : (((vjobs t.val).ids+i).toNat : ℤ) = (vjobs t.val).ids+i := Int.toNat_of_nonneg (by omega)
    simp only [vm, e, show (vjobs t.val).ids ≤ (vjobs t.val).ids+i by omega, ↓reduceIte,
      add_sub_cancel_left, Int.toNat_natCast]
    exact (hrow i hi).2.2

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: `h2q3ce_cert`, closed

`h2q3ce_cert_of` applied to the proved parts (`h2q3cec_*_done`).
-/

namespace APSPResearch
namespace Frontier

/-- (cert, closed) -/
theorem h2q3ce_cert_done : stub_pi% @h2q3ce_cert.stmt :=
  h2q3ce_cert_of h2q3cec_vjobs_done h2q3cec_fold_done h2q3cec_bank_done h2q3cec_select_done
    h2q3cec_sched_done h2q3cec_operands_done h2q3cec_ready_done

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the composition

`frontierH2Q3C_emit_of_parts`: the three native stages in sequence (`EA ; (EB ; EC)`), then the
glue `h2q3ce_emitted` (proved from `h2q3ce_cbound` and `h2q3ce_cert`) as a postcondition map. Owner
consistency (`h2q3ce_ownerCons`) is proved from `H2MOwnerQuery` and the owner facts, so
`frontierH2Q3C_emit_done` closes.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section



/-- Owner consistency from `H2MOwnerQuery`: two requests routed to the same group have
that group's tag as their request tag, so with equal queries their owners agree. -/
theorem h2q3ce_ownerCons (M : H2MMenu) (ps : PlanStage) : H2Q3COwnerCons M ps := by
  intro lim x _ hp hn source plan b hb mem live rr frr I hI z z' g β hq hg hg'
  obtain ⟨-,-,-,-,hOwned,-⟩ := hI
  obtain ⟨-,-,-,-,-,hFacts,-,hTabs⟩ := hOwned
  obtain ⟨-,-,-,hTag⟩ := hFacts
  have hQ : H2MOwnerQuery I.O := hTabs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hQ z z' β hq ((hTag z g hg).trans (hTag z' g hg').symm)]


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): code and step rules

Registers (frame `[b, r, fr]`): `3 rj`, `4 ap`, `5 total`, `6 jp`, `7 spc`, `8 grp`, `9 Dc = D.cols`,
`10 pp` (free pointer of the panels), `11 cb·C` (clamped), `12` job counter, `13 s`, `14 cb`,
`15 keys`, `16 valPtr`, `17 depth`, `18 inner`, `19 cols`, `20` row `c`, `21` column `v`,
`22` power counter, `23 C = cols^d`, `24` value, `25 Ii = inner^d`, `26` row base, `28` scratch,
`29` scratch.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `x := m^dr` with the counter `i`. -/
def h2q3cebPow (x i m dr : ℕ) : Stmt :=
  .set x (k 1) ;; Stmt.for i (v dr) (.set x (v x *' v m))

def h2q3cebPre : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3 +' k 7)) ;;
  .set 6 (M (v 3 +' k 2)) ;; .set 7 (M (v 3 +' k 5)) ;; .set 11 (M (v 3 +' k 1)) ;;
  .set 11 (M (v 11 +' k 1)) ;; .set 8 (M (v 11 +' k 3)) ;; .set 11 (M (v 11 +' k 1)) ;;
  .set 11 (M (v 11 +' k 1)) ;; .set 9 (M (v 11 +' k 4)) ;; .set 10 (v 2 +' v 5)

/-- One entry of the panel. -/
def h2q3cebBodyV : Stmt :=
  .set 28 (v 11 +' v 21) ;;
  .ite (v 28 <' v 9)
    (.ite (v 20 <' v 15) (.set 24 (M (v 16 +' v 20 *' v 9 +' v 28))) (.set 24 (k 0)))
    (.set 24 (k 0)) ;;
  .store (v 26 +' v 21) (v 24)

/-- One row of the panel. -/
def h2q3cebBodyC : Stmt :=
  .set 26 (v 10 +' v 20 *' v 23) ;; Stmt.for 21 (v 23) h2q3cebBodyV

/-- Reads of job `j`. -/
def h2q3cebRead : Stmt :=
  .set 13 (v 6 +' k 3 *' v 12) ;; .set 14 (M (v 13 +' k 2)) ;; .set 13 (M (v 13 +' k 0)) ;;
  .set 29 (v 7 +' k 20 *' v 12) ;; .set 17 (M (v 29 +' k 13)) ;; .set 18 (M (v 29 +' k 15)) ;;
  .set 19 (M (v 29 +' k 16)) ;; .set 29 (v 8 +' k 4 *' v 13) ;; .set 15 (M (v 29 +' k 2)) ;;
  .set 16 (M (v 29 +' k 3)) ;; .store (v 2 +' v 12) (v 10)

def h2q3cebClamp : Stmt :=
  .ite (v 14 <' v 9) (.set 11 (v 14 *' v 23)) (.set 11 (v 9))

def h2q3cebJob : Stmt :=
  h2q3cebRead ;; h2q3cebPow 25 22 18 17 ;; h2q3cebPow 23 22 19 17 ;; h2q3cebClamp ;;
  Stmt.for 20 (v 25) h2q3cebBodyC ;; .set 10 (v 10 +' v 25 *' v 23)

def h2q3cebRec : Stmt :=
  .store (v 10 +' k 0) (v 10 +' k 4) ;; .store (v 10 +' k 1) (v 3) ;;
  .store (v 10 +' k 2) (v 4) ;; .store (v 10 +' k 3) (v 2) ;; .set 0 (v 10)

def h2q3cebProg : Stmt :=
  h2q3cebPre ;; Stmt.for 12 (v 5) h2q3cebJob ;; h2q3cebRec

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `if a < b then s₁ else s₂` with values from `ESR`. -/
theorem IEnds.hiteLt {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za < zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za < zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a <' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1, hb.1⟩ ⟨ha.2.2, hb.2.2⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp only [Cond.cost]; omega)
  · have : za < zb := by
      have := hc; simp only [Cond.Holds] at this; rw [ha.2.1, hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za < zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1, hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem h2q3ceb_pow_pre {m n N i : ℕ} (hi : i ≤ n) (hN : 1 ≤ N) (hmN : m^n ≤ N) : m^i ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hN
    · rw [zero_pow (by omega)]; omega
  · exact le_trans (Nat.pow_le_pow_right hm hi) hmN

/-- The power loop. -/
theorem h2q3ceb_pow_iends {σ : State} {L : Set ℤ} {x i m dr a n N : ℕ}
    (hxi : x ≠ i) (hxm : x ≠ m) (hxd : x ≠ dr) (him : i ≠ m) (hid : i ≠ dr)
    (hnw : (n : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) (hN : 1 ≤ N) (hmN : a^n ≤ N)
    (hm : σ.loc m = a) (hd : σ.loc dr = n) :
    IEnds lim P d (h2q3cebPow x i m dr) σ L (15*n+30) fun σ' L' =>
      σ'.loc x = ((a^n : ℕ) : ℤ) ∧ (∀ y, y ≠ x → y ≠ i → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hNw
  unfold h2q3cebPow
  refine IEnds.seq 2 (IEnds.hset_last (e := k 1) (z := ((1 : ℕ) : ℤ)) (ESR.const h1w)
    (by simp [Expr.cost]) (Q := fun σ' L' => σ' = { σ with loc := Function.update σ.loc x ((1 : ℕ) : ℤ) } ∧ L' = L)
    ⟨rfl, rfl⟩) ?_ (by omega)
  rintro σ1 L1 ⟨rfl, hL1⟩
  refine IEnds.mono (T := ∑ j ∈ Finset.range n, ((v dr).cost+4+7)+(v dr).cost+5)
    (IEnds.forVar (i := i) (hi := v dr) (body := .set x (v x *' v m))
    (I := fun j σ1 r1 => σ1.loc x = ((a^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ x → y ≠ i → σ1.loc y = σ.loc y) ∧ σ1.mem = σ.mem ∧ r1 = L1) n (fun _ => 4) ?_ ?_ ?_ ?_
    hnw le_rfl) (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨by simp [Function.update_apply, hxi], fun y hy1 hy2 => by simp [Function.update_apply, hy1, hy2], rfl, rfl⟩
  · rintro j σ1 r1 hj hji ⟨i1, i2, i3, i4⟩
    have hpj : a^(j+1) ≤ N := h2q3ceb_pow_pre (by omega) hN hmN
    have hpw : ((a^j * a : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by rw [← pow_succ]; exact hpj)) hNw
    have e1 : σ1.loc m = a := by rw [i2 m (Ne.symm hxm) him.symm]; exact hm
    refine IEnds.hset_last (z := ((a^j * a : ℕ) : ℤ)) (ESR.mulN (ESR.var (by simpa using i1)) (ESR.var e1) hpw)
      (by simp [Expr.cost]) ?_
    refine ⟨by simp [Function.update_apply, hxi.symm, hji], ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, hxi, hxi.symm, pow_succ]
    · intro y hy1 hy2
      simp [Function.update_apply, hy1, hy2, i2 y hy1 hy2]
    · simpa using i3
    · exact i4
  · rintro σ1 r1 hi ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4.trans hL1⟩
  · rintro j σ1 r1 hj hi ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, by subst i4; trivial⟩
    simp [Expr.val, i2 dr (Ne.symm hxd) (Ne.symm hid), hd]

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
# H2 / Q3, c1' `emit`, EB (`B` panels): the prelude and the record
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

/-- The prelude: the scalars and the chain `rj → rr → ro → (grp, rd → ra → Dc)`. -/
theorem h2q3ceb_pre_iends {σ : State} {L : Set ℤ} {r fr rj ap tot jp spc rr ro grp rd ra Dc : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (rj+7) = tot)
    (m4 : σ.mem (rj+2) = jp) (m5 : σ.mem (rj+5) = spc) (m6 : σ.mem (rj+1) = rr)
    (m7 : σ.mem (rr+1) = ro) (m8 : σ.mem (ro+3) = grp) (m9 : σ.mem (ro+1) = rd)
    (m10 : σ.mem (rd+1) = ra) (m11 : σ.mem (ra+4) = Dc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((rj+7 : ℕ) : ℤ) ∈ L)
    (l4 : ((rj+2 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L) (l6 : ((rj+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+1 : ℕ) : ℤ) ∈ L) (l8 : ((ro+3 : ℕ) : ℤ) ∈ L) (l9 : ((ro+1 : ℕ) : ℤ) ∈ L)
    (l10 : ((rd+1 : ℕ) : ℤ) ∈ L) (l11 : ((ra+4 : ℕ) : ℤ) ∈ L)
    (a1 : r+2 < lim.space) (a2 : rj+7 < lim.space) (a3 : rr+1 < lim.space)
    (a4 : ro+3 < lim.space) (a5 : rd+1 < lim.space) (a6 : ra+4 < lim.space)
    (hfr : fr+tot ≤ lim.space) :
    IEnds lim P d h2q3cebPre σ L 200 fun σ' L' =>
      σ'.mem = σ.mem ∧ L' = L ∧ σ'.loc 1 = r ∧ σ'.loc 2 = fr ∧ σ'.loc 3 = rj ∧ σ'.loc 4 = ap ∧
      σ'.loc 5 = tot ∧ σ'.loc 6 = jp ∧ σ'.loc 7 = spc ∧ σ'.loc 8 = grp ∧ σ'.loc 9 = Dc ∧
      σ'.loc 10 = ((fr+tot : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebPre
  refine IEnds.hset (ESR.h2cLdK h1 (hK 1 (by omega)) (by omega) hsw m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 2 (by omega)) (by omega) hsw m2 l2)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 7 (by omega)) (by omega) hsw m3 l3)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 2 (by omega)) (by omega) hsw m4 l4)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 5 (by omega)) (by omega) hsw m5 l5)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m6 l6)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m7 l7)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 3 (by omega)) (by omega) hsw m8 l8)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m9 l9)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 1 (by omega)) (by omega) hsw m10 l10)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 4 (by omega)) (by omega) hsw m11 l11)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (e := v 2 +' v 5) (z := ((fr+tot : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h2)) (ESR.var (by simp)) (hW _ hfr)) (by simp [Expr.cost]) ?_
  simp [h1, h2]

/-- The record `[pp+4, rj, ap, fr]` at `pp`. -/
theorem h2q3ceb_rec_iends {σ : State} {L : Set ℤ} {pp rj ap fr : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = rj) (h4 : σ.loc 4 = ap) (h10 : σ.loc 10 = pp)
    (hpp : pp+4 ≤ lim.space) :
    IEnds lim P d h2q3cebRec σ L 100 fun σ' L' =>
      σ'.loc 0 = pp ∧ σ'.mem pp = ((pp+4 : ℕ) : ℤ) ∧ σ'.mem (pp+1) = rj ∧ σ'.mem (pp+2) = ap ∧
      σ'.mem (pp+3) = fr ∧ (∀ w, (w < pp ∨ pp+4 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4, ((pp+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebRec
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 0) (A := pp) h10 (hK 0 (by omega)) (hW _ (by omega)))
    (ESR.h2cAddK (x := 10) (c := 4) (A := pp) h10 (hK 4 (by omega)) (hW _ (by omega))) (by omega)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 1) (A := pp) (by simp [h10]) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (z := (rj : ℤ)) (by simp [h3])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 2) (A := pp) (by simp [h10]) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := (ap : ℤ)) (by simp [h4])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 3) (A := pp) (by simp [h10]) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := (fr : ℤ)) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := (pp : ℤ)) (ESR.var (by simp [h10])) (by simp [Expr.cost]) ?_
  refine ⟨by simp, ?_, ?_, ?_, ?_, fun w hw => ?_, fun c hc => ?_, fun z hz => ?_⟩
  all_goals first
    | (simp [Function.update_apply]; done)
    | skip
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · interval_cases c <;> simp
  · (repeat' apply Set.mem_insert_of_mem); exact hz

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
# H2 / Q3, c1' `emit`, EB (`B` panels): one entry of a panel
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

/-- The value of entry `(c, v)` of the panel: the source cell or `0`. -/
def h2cebVal (mem : ℕ → ℤ) (Dc cbC keys vp c v : ℕ) : ℤ :=
  if c < keys ∧ cbC+v < Dc then mem (vp+c*Dc+(cbC+v)) else 0

/-- One entry: `mem[rowb+v] := h2cebVal`. -/
theorem h2q3ceb_bodyV_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c v rowb : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys) (h16 : σ.loc 16 = vp)
    (h20 : σ.loc 20 = c) (h21 : σ.loc 21 = v) (h26 : σ.loc 26 = rowb)
    (hw : ((cbC+v : ℕ) : ℤ) ≤ lim.word)
    (hrd : c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L)
    (hst : rowb+v < lim.space) :
    IEnds lim P d h2q3cebBodyV σ L 80 fun σ' L' =>
      (∀ x, x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      σ'.mem (rowb+v) = h2cebVal σ.mem Dc cbC keys vp c v ∧
      (∀ w, w ≠ rowb+v → σ'.mem w = σ.mem w) ∧ ((rowb+v : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebBodyV
  refine IEnds.hset (σ := σ) (x := 28) (z := ((cbC+v : ℕ) : ℤ))
    (ESR.addN (ESR.var h11) (ESR.var h21) hw) (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 28 ((cbC+v : ℕ) : ℤ) } with hσ1
  have l28 : σ1.loc 28 = ((cbC+v : ℕ) : ℤ) := by simp [hσ1]
  have l9 : σ1.loc 9 = Dc := by simp [hσ1, h9]
  have l15 : σ1.loc 15 = keys := by simp [hσ1, h15]
  have l16 : σ1.loc 16 = vp := by simp [hσ1, h16]
  have l20 : σ1.loc 20 = c := by simp [hσ1, h20]
  have l21 : σ1.loc 21 = v := by simp [hσ1, h21]
  have l26 : σ1.loc 26 = rowb := by simp [hσ1, h26]
  have hz : ((0 : ℕ) : ℤ) ≤ lim.word := hK 0 (by omega)
  set val : ℤ := h2cebVal σ.mem Dc cbC keys vp c v with hval
  refine IEnds.seq 40 (Q₁ := fun σ' L' => σ' = { σ1 with loc := Function.update σ1.loc 24 val } ∧ L' = L) ?_ ?_ (by omega)
  · refine IEnds.hiteLt (ESR.var l28) (ESR.var l9) (fun h1 => ?_) (fun h1 => ?_) (by simp [Expr.cost])
    · have h1' : cbC+v < Dc := by exact_mod_cast h1
      refine IEnds.hiteLt (ESR.var l20) (ESR.var l15) (fun h2 => ?_) (fun h2 => ?_) (by simp [Expr.cost])
      · have h2' : c < keys := by exact_mod_cast h2
        obtain ⟨hA, hL⟩ := hrd h2' h1'
        have hcD : c*Dc ≤ lim.space := by
          have : c*Dc ≤ vp+c*Dc+(cbC+v) := by omega
          omega
        have hv1 : val = σ.mem (vp+c*Dc+(cbC+v)) := by simp [hval, h2cebVal, h2', h1']
        refine IEnds.hset_last (z := σ.mem (vp+c*Dc+(cbC+v))) ?_ (by simp [Expr.cost]) ?_
        · refine ESR.load (ESR.addN (ESR.addN (ESR.var l16) (ESR.mulN (ESR.var l20) (ESR.var l9)
            (hW _ hcD)) (hW _ (by omega))) (ESR.var l28) (hW _ (by omega))) hA rfl hL
        · exact ⟨by rw [hv1], rfl⟩
      · have hv1 : val = 0 := by
          have : ¬ (c < keys) := by exact_mod_cast h2
          simp [hval, h2cebVal, this]
        refine IEnds.hset_last (z := ((0 : ℕ) : ℤ)) (ESR.const hz) (by simp [Expr.cost]) ?_
        exact ⟨by rw [hv1]; rfl, rfl⟩
    · have hv1 : val = 0 := by
        have : ¬ (cbC+v < Dc) := by exact_mod_cast h1
        simp [hval, h2cebVal, this]
      refine IEnds.hset_last (z := ((0 : ℕ) : ℤ)) (ESR.const hz) (by simp [Expr.cost]) ?_
      exact ⟨by rw [hv1]; rfl, rfl⟩
  · rintro σ2 L2 ⟨rfl, rfl⟩
    refine IEnds.hstore_last (A := rowb+v) (z := val) ?_ (ESR.var (by simp)) hst (by simp [Expr.cost]) ?_
    · exact ESR.addN (ESR.var (by simp [hσ1, h26])) (ESR.var (by simp [hσ1, h21])) (hW _ (by omega))
    · refine ⟨fun x h28 h24 => by simp [hσ1, Function.update_apply, h28, h24], by simp, fun w hw => ?_,
        Set.mem_insert _ _, Set.subset_insert _ _⟩
      simp [hσ1, Function.update_apply, hw]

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
# H2 / Q3, c1' `emit`, EB (`B` panels): the row loops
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

/-- The column loop of row `c`. -/
theorem h2q3ceb_loopV_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c rowb C : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys) (h16 : σ.loc 16 = vp)
    (h20 : σ.loc 20 = c) (h23 : σ.loc 23 = C) (h26 : σ.loc 26 = rowb)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < rowb)
    (hst : rowb+C ≤ lim.space) :
    IEnds lim P d (Stmt.for 21 (v 23) h2q3cebBodyV) σ L (90*C+10) fun σ' L' =>
      (∀ x, x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ v < C, σ'.mem (rowb+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < rowb ∨ rowb+C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ v < C, ((rowb+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range C, ((v 23).cost+80+7)+(v 23).cost+5)
    (IEnds.forVar (i := 21) (hi := v 23) (body := h2q3cebBodyV)
    (I := fun j σ1 r1 => (∀ x, x ≠ 21 → x ≠ 28 → x ≠ 24 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (rowb+i) = h2cebVal σ.mem Dc cbC keys vp c i) ∧
      (∀ w, (w < rowb ∨ rowb+j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ i < j, ((rowb+i : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) C (fun _ => 80) ?_ ?_ ?_ ?_
    (hW C (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h21 h28 h24 => by simp [Function.update_apply, h21], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj21 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < rowb → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    have e1 : σ1.mem = σ.mem ∨ True := Or.inr trivial
    have hv : h2cebVal σ1.mem Dc cbC keys vp c j = h2cebVal σ.mem Dc cbC keys vp c j := by
      unfold h2cebVal
      by_cases hh : c < keys ∧ cbC+j < Dc
      · rw [if_pos hh, if_pos hh]
        exact hs _ (hrd j hj hh.1 hh.2).2.2
      · rw [if_neg hh, if_neg hh]
    refine IEnds.mono (h2q3ceb_bodyV_iends (σ := σ1) (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp)
      (c := c) (v := j) (rowb := rowb) hsw hsp
      (by rw [i1 9 (by omega) (by omega) (by omega)]; exact h9)
      (by rw [i1 11 (by omega) (by omega) (by omega)]; exact h11)
      (by rw [i1 15 (by omega) (by omega) (by omega)]; exact h15)
      (by rw [i1 16 (by omega) (by omega) (by omega)]; exact h16)
      (by rw [i1 20 (by omega) (by omega) (by omega)]; exact h20) hj21
      (by rw [i1 26 (by omega) (by omega) (by omega)]; exact h26)
      (le_trans (by exact_mod_cast (by omega : cbC+j ≤ cbC+C)) hw)
      (fun h1 h2 => ⟨(hrd j hj h1 h2).1, i5 (hrd j hj h1 h2).2.1⟩)
      (by have := hst; omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 21 (by omega) (by omega)).trans hj21, ?_⟩
    refine ⟨fun x h21 h28 h24 => ?_, fun i hi => ?_, fun w hw => ?_, fun i hi => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h21, o1 x h28 h24, i1 x h21 h28 h24]
    · by_cases hij : i < j
      · show σ'.mem _ = _; rw [o3 _ (by omega)]; exact i2 i hij
      · obtain rfl : i = j := by omega
        show σ'.mem _ = _
        rw [o2, hv]
    · show σ'.mem w = _
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hij : i < j
      · exact o5 (i4 i hij)
      · obtain rfl : i = j := by omega
        exact o4
  · rintro σ1 r1 h21 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h21 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 23 (by omega) (by omega) (by omega), h23]

/-- One row: `rowb := pj+c·C`, then the column loop. -/
theorem h2q3ceb_bodyC_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp c pj C : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pj) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys)
    (h16 : σ.loc 16 = vp) (h20 : σ.loc 20 = c) (h23 : σ.loc 23 = C)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < pj+c*C)
    (hst : pj+c*C+C ≤ lim.space) :
    IEnds lim P d h2q3cebBodyC σ L (90*C+40) fun σ' L' =>
      (∀ x, x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ v < C, σ'.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj+c*C ∨ pj+c*C+C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3cebBodyC
  refine IEnds.hset (σ := σ) (x := 26) (z := ((pj+c*C : ℕ) : ℤ))
    (ESR.addN (ESR.var h10) (ESR.mulN (ESR.var h20) (ESR.var h23) (hW _ (by omega)))
      (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.mono (h2q3ceb_loopV_iends (σ := { σ with loc := Function.update σ.loc 26 ((pj+c*C : ℕ) : ℤ) })
    (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp) (c := c) (rowb := pj+c*C) (C := C) hsw hsp
    (by simpa using h9) (by simpa using h11) (by simpa using h15) (by simpa using h16)
    (by simpa using h20) (by simpa using h23) (by simp) hw hrd hst) (by omega) ?_
  rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
  refine ⟨fun x h26 h21 h28 h24 => ?_, o2, o3, o4, o5⟩
  rw [o1 x h21 h28 h24]
  simp [Function.update_apply, h26]

/-- The row loop. -/
theorem h2q3ceb_loopC_iends {σ : State} {L : Set ℤ} {Dc cbC keys vp pj C Ii : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space) (hC : 1 ≤ C)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pj) (h11 : σ.loc 11 = cbC) (h15 : σ.loc 15 = keys)
    (h16 : σ.loc 16 = vp) (h23 : σ.loc 23 = C) (h25 : σ.loc 25 = Ii)
    (hw : ((cbC+C : ℕ) : ℤ) ≤ lim.word)
    (hrd : ∀ c < Ii, ∀ v < C, c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < lim.space ∧
      ((vp+c*Dc+(cbC+v) : ℕ) : ℤ) ∈ L ∧ vp+c*Dc+(cbC+v) < pj)
    (hst : pj+Ii*C ≤ lim.space) :
    IEnds lim P d (Stmt.for 20 (v 25) h2q3cebBodyC) σ L (140*(Ii*C)+10) fun σ' L' =>
      (∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ'.loc x = σ.loc x) ∧
      (∀ c < Ii, ∀ v < C, σ'.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj ∨ pj+Ii*C ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < Ii, ∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hIC : Ii ≤ Ii*C := Nat.le_mul_of_pos_right _ hC
  refine IEnds.mono (T := ∑ j ∈ Finset.range Ii, ((v 25).cost+(90*C+40)+7)+(v 25).cost+5)
    (IEnds.forVar (i := 20) (hi := v 25) (body := h2q3cebBodyC)
    (I := fun j σ1 r1 => (∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → σ1.loc x = σ.loc x) ∧
      (∀ c < j, ∀ v < C, σ1.mem (pj+c*C+v) = h2cebVal σ.mem Dc cbC keys vp c v) ∧
      (∀ w, (w < pj ∨ pj+j*C ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < j, ∀ v < C, ((pj+c*C+v : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) Ii (fun _ => 90*C+40) ?_ ?_ ?_ ?_
    (hW Ii (by nlinarith)) le_rfl)
    (by simp [Expr.cost]; nlinarith) (fun _ _ h => h)
  · refine ⟨fun x h20 h26 h21 h28 h24 => by simp [Function.update_apply, h20], fun c hc => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj20 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < pj → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    have hjC : j*C+C ≤ Ii*C := by nlinarith
    have hv : ∀ v < C, h2cebVal σ1.mem Dc cbC keys vp j v = h2cebVal σ.mem Dc cbC keys vp j v := by
      intro v hv
      unfold h2cebVal
      by_cases hh : j < keys ∧ cbC+v < Dc
      · rw [if_pos hh, if_pos hh]
        have := (hrd j hj v hv hh.1 hh.2).2.2
        exact hs _ this
      · rw [if_neg hh, if_neg hh]
    refine IEnds.mono (h2q3ceb_bodyC_iends (σ := σ1) (Dc := Dc) (cbC := cbC) (keys := keys) (vp := vp)
      (c := j) (pj := pj) (C := C) hsw hsp
      (by rw [i1 9 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h9)
      (by rw [i1 10 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10)
      (by rw [i1 11 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h11)
      (by rw [i1 15 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h15)
      (by rw [i1 16 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h16) hj20
      (by rw [i1 23 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h23) hw
      (fun v hv h1 h2 => by
        obtain ⟨a1, a2, a3⟩ := hrd j hj v hv h1 h2
        exact ⟨a1, i5 a2, by omega⟩)
      (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 20 (by omega) (by omega) (by omega) (by omega)).trans hj20, ?_⟩
    refine ⟨fun x h20 h26 h21 h28 h24 => ?_, fun c hc v hv' => ?_, fun w hw => ?_,
      fun c hc v hv' => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h20, o1 x h26 h21 h28 h24, i1 x h20 h26 h21 h28 h24]
    · by_cases hij : c < j
      · show σ'.mem _ = _
        have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hij)
        rw [Nat.succ_mul] at this
        rw [o3 _ (Or.inl (by omega))]; exact i2 c hij v hv'
      · obtain rfl : c = j := by omega
        show σ'.mem _ = _
        rw [o2 v hv', hv v hv']
    · show σ'.mem w = _
      have e : (j+1)*C = j*C+C := by ring
      rw [e] at hw
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hij : c < j
      · exact o5 (i4 c hij v hv')
      · obtain rfl : c = j := by omega
        exact o4 v hv'
  · rintro σ1 r1 h20 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h20 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 25 (by omega) (by omega) (by omega) (by omega) (by omega), h25]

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
# H2 / Q3, c1' `emit`, EB (`B` panels): the reads of a job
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

/-- The reads of job `j` and the table entry `mem[fr+j] := pp`. -/
theorem h2q3ceb_read_iends {σ : State} {L : Set ℤ} {fr jp spc grp pp j s cb dep inn col keys vp : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc) (h8 : σ.loc 8 = grp)
    (h10 : σ.loc 10 = pp) (h12 : σ.loc 12 = j)
    (m1 : σ.mem (jp+3*j) = s) (m2 : σ.mem (jp+3*j+2) = cb) (m3 : σ.mem (spc+20*j+13) = dep)
    (m4 : σ.mem (spc+20*j+15) = inn) (m5 : σ.mem (spc+20*j+16) = col)
    (m6 : σ.mem (grp+4*s+2) = keys) (m7 : σ.mem (grp+4*s+3) = vp)
    (l1 : ((jp+3*j : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*j+2 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*j+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*j+15 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*j+16 : ℕ) : ℤ) ∈ L) (l6 : ((grp+4*s+2 : ℕ) : ℤ) ∈ L)
    (l7 : ((grp+4*s+3 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*j+2 < lim.space) (r2 : spc+20*j+16 < lim.space) (r3 : grp+4*s+3 < lim.space)
    (r4 : fr+j < lim.space) :
    IEnds lim P d h2q3cebRead σ L 200 fun σ' L' =>
      σ'.loc 13 = s ∧ σ'.loc 14 = cb ∧ σ'.loc 15 = keys ∧ σ'.loc 16 = vp ∧ σ'.loc 17 = dep ∧
      σ'.loc 18 = inn ∧ σ'.loc 19 = col ∧
      (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 29 →
        σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+j) = pp ∧ (∀ w, w ≠ fr+j → σ'.mem w = σ.mem w) ∧ ((fr+j : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cebRead
  refine IEnds.hset (z := ((jp+3*j : ℕ) : ℤ))
    (ESR.addN (ESR.var h6) (ESR.mulN (ESR.const (hK 3 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 13) (c := 2) (A := jp+3*j) (by simp) (hK 2 (by omega)) r1 hsw
    m2 (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 13) (c := 0) (A := jp+3*j) (by simp) (hK 0 (by omega)) (by omega) hsw
    m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((spc+20*j : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h7)) (ESR.mulN (ESR.const (hK 20 (by omega)))
      (ESR.var (by simpa using h12)) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost])
    (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 13) (A := spc+20*j) (by simp) (hK 13 (by omega)) (by omega) hsw
    m3 l3) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 15) (A := spc+20*j) (by simp) (hK 15 (by omega)) (by omega) hsw
    m4 l4) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 16) (A := spc+20*j) (by simp) (hK 16 (by omega)) (by omega) hsw
    m5 l5) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((grp+4*s : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h8)) (ESR.mulN (ESR.const (hK 4 (by omega)))
      (ESR.var (by simp)) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 2) (A := grp+4*s) (by simp) (hK 2 (by omega)) (by omega) hsw
    m6 l6) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 29) (c := 3) (A := grp+4*s) (by simp) (hK 3 (by omega)) (by omega) hsw
    m7 l7) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := fr+j) (z := (pp : ℤ)) (ESR.addN (ESR.var (by simpa using h2))
    (ESR.var (by simpa using h12)) (hW _ (by omega))) (ESR.var (by simpa using h10)) r4
    (by simp [Expr.cost]) ?_
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, fun x h13 h14 h15 h16 h17 h18 h19 h29 => ?_,
    by simp, fun w hw => ?_, Set.mem_insert _ _, Set.subset_insert _ _⟩
  · simp [Function.update_apply, h13, h14, h15, h16, h17, h18, h19, h29]
  · simp [Function.update_apply, hw]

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
# H2 / Q3, c1' `emit`, EB (`B` panels): one job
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

/-- The clamped offset `cb·C` (or `Dc` when `cb ≥ Dc`). -/
def h2cebClamp (cb C Dc : ℕ) : ℕ := if cb < Dc then cb*C else Dc

/-- The clamp. -/
theorem h2q3ceb_clamp_iends {σ : State} {L : Set ℤ} {cb C Dc : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h14 : σ.loc 14 = cb) (h9 : σ.loc 9 = Dc) (h23 : σ.loc 23 = C)
    (hw : ((Dc*C : ℕ) : ℤ) ≤ lim.word) (hC : 1 ≤ C) :
    IEnds lim P d h2q3cebClamp σ L 40 fun σ' L' =>
      σ'.loc 11 = ((h2cebClamp cb C Dc : ℕ) : ℤ) ∧ (∀ x, x ≠ 11 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  unfold h2q3cebClamp
  refine IEnds.hiteLt (ESR.var h14) (ESR.var h9) (fun h1 => ?_) (fun h1 => ?_) (by simp [Expr.cost])
  · have h1' : cb < Dc := by exact_mod_cast h1
    have : cb*C ≤ Dc*C := Nat.mul_le_mul_right C h1'.le
    refine IEnds.hset_last (z := ((cb*C : ℕ) : ℤ)) (ESR.mulN (ESR.var h14) (ESR.var h23)
      (le_trans (by exact_mod_cast this) hw)) (by simp [Expr.cost]) ?_
    refine ⟨by simp [h2cebClamp, h1'], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  · have h1' : ¬ cb < Dc := by exact_mod_cast h1
    refine IEnds.hset_last (z := ((Dc : ℕ) : ℤ)) (ESR.var h9) (by simp [Expr.cost]) ?_
    refine ⟨by simp [h2cebClamp, h1'], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩

theorem h2ceb_val_congr {mem mem' : ℕ → ℤ} {fr Dc cbC keys vp c v : ℕ}
    (hSame : ∀ w < fr, mem' w = mem w)
    (hrd : c < keys → cbC+v < Dc → vp+c*Dc+(cbC+v) < fr) :
    h2cebVal mem' Dc cbC keys vp c v = h2cebVal mem Dc cbC keys vp c v := by
  unfold h2cebVal
  by_cases hh : c < keys ∧ cbC+v < Dc
  · rw [if_pos hh, if_pos hh]; exact hSame _ (hrd hh.1 hh.2)
  · rw [if_neg hh, if_neg hh]

/-- One job: reads, the two powers, the clamp, the fill, the new free pointer. -/
theorem h2q3ceb_job_iends {σ : State} {L : Set ℤ} {fr jp spc grp Dc pp j s cb dep inn col keys vp N : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc) (h8 : σ.loc 8 = grp)
    (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = pp) (h12 : σ.loc 12 = j)
    (m1 : σ.mem (jp+3*j) = s) (m2 : σ.mem (jp+3*j+2) = cb) (m3 : σ.mem (spc+20*j+13) = dep)
    (m4 : σ.mem (spc+20*j+15) = inn) (m5 : σ.mem (spc+20*j+16) = col)
    (m6 : σ.mem (grp+4*s+2) = keys) (m7 : σ.mem (grp+4*s+3) = vp)
    (l1 : ((jp+3*j : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*j+2 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*j+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*j+15 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*j+16 : ℕ) : ℤ) ∈ L) (l6 : ((grp+4*s+2 : ℕ) : ℤ) ∈ L)
    (l7 : ((grp+4*s+3 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*j+2 < lim.space) (r2 : spc+20*j+16 < lim.space) (r3 : grp+4*s+3 < lim.space)
    (hfj : fr+j < pp) (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word) (hI : inn^dep ≤ N) (hC' : col^dep ≤ N)
    (hdw : (dep : ℤ) ≤ lim.word) (hC : 1 ≤ col^dep)
    (hDC : ((Dc*col^dep+col^dep : ℕ) : ℤ) ≤ lim.word)
    (hval : ∀ c < keys, ∀ x < Dc, vp+c*Dc+x < fr ∧ ((vp+c*Dc+x : ℕ) : ℤ) ∈ L)
    (hst : pp+inn^dep*col^dep ≤ lim.space) :
    IEnds lim P d h2q3cebJob σ L (30*dep+140*(inn^dep*col^dep)+400) fun σ' L' =>
      σ'.loc 10 = ((pp+inn^dep*col^dep : ℕ) : ℤ) ∧ (∀ x, (x < 10 ∨ x = 12) → σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+j) = pp ∧
      (∀ c < inn^dep, ∀ v < col^dep, σ'.mem (pp+c*col^dep+v) =
        h2cebVal σ.mem Dc (h2cebClamp cb (col^dep) Dc) keys vp c v) ∧
      (∀ w, w ≠ fr+j → (w < pp ∨ pp+inn^dep*col^dep ≤ w) → σ'.mem w = σ.mem w) ∧
      ((fr+j : ℕ) : ℤ) ∈ L' ∧ (∀ c < inn^dep, ∀ v < col^dep, ((pp+c*col^dep+v : ℕ) : ℤ) ∈ L') ∧
      L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hppsp : pp ≤ lim.space := by omega
  unfold h2q3cebJob
  refine IEnds.seq 200 (h2q3ceb_read_iends hsw hsp h2 h6 h7 h8 h10 h12 m1 m2 m3 m4 m5 m6 m7
    l1 l2 l3 l4 l5 l6 l7 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨a13, a14, a15, a16, a17, a18, a19, aoth, amem, amem2, alive, aL⟩
  refine IEnds.seq (15*dep+30) (h2q3ceb_pow_iends (σ := σ1) (L := L1) (x := 25) (i := 22) (m := 18)
    (dr := 17) (a := inn) (n := dep) (N := N) (by decide) (by decide) (by decide) (by decide)
    (by decide) hdw hNw hN hI a18 a17) ?_ (by omega)
  rintro σ2 L2 ⟨p25, p1, p2, p3⟩
  subst p3
  refine IEnds.seq (15*dep+30) (h2q3ceb_pow_iends (σ := σ2) (L := L2) (x := 23) (i := 22) (m := 19)
    (dr := 17) (a := col) (n := dep) (N := N) (by decide) (by decide) (by decide) (by decide)
    (by decide) hdw hNw hN hC'
    (by rw [p1 19 (by decide) (by decide)]; exact a19)
    (by rw [p1 17 (by decide) (by decide)]; exact a17)) ?_ (by omega)
  rintro σ3 L3 ⟨q23, q1, q2, q3⟩
  subst q3
  have hDCw : ((Dc*col^dep : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast Nat.le_add_right _ _) hDC
  refine IEnds.seq 40 (h2q3ceb_clamp_iends (σ := σ3) (L := L3) (cb := cb) (C := col^dep) (Dc := Dc) hsw
    (by rw [q1 14 (by decide) (by decide), p1 14 (by decide) (by decide)]; exact a14)
    (by rw [q1 9 (by decide) (by decide), p1 9 (by decide) (by decide), aoth 9 (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact h9)
    q23 hDCw hC) ?_ (by omega)
  rintro σ4 L4 ⟨c11, c1, c2, c3⟩
  subst c3
  have e4 : σ4.mem = Function.update σ.mem (fr+j) (pp : ℤ) := by
    rw [c2, q2, p2]
    funext w; by_cases hw : w = fr+j
    · subst hw; simp [amem]
    · simp [Function.update_apply, hw, amem2 w hw]
  have hrdL : ∀ c < inn^dep, ∀ v < col^dep, c < keys → h2cebClamp cb (col^dep) Dc+v < Dc →
      vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) < lim.space ∧
      ((vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) : ℕ) : ℤ) ∈ L4 ∧
      vp+c*Dc+(h2cebClamp cb (col^dep) Dc+v) < pp := fun c hc v hv hk hd => by
    obtain ⟨b1, b2⟩ := hval c hk _ hd
    exact ⟨by omega, aL b2, by omega⟩
  refine IEnds.seq (140*(inn^dep*col^dep)+10) (h2q3ceb_loopC_iends (σ := σ4) (L := L4) (Dc := Dc)
    (cbC := h2cebClamp cb (col^dep) Dc) (keys := keys) (vp := vp) (pj := pp) (C := col^dep)
    (Ii := inn^dep) hsw hsp hC
    (by rw [c1 9 (by decide), q1 9 (by decide) (by decide), p1 9 (by decide) (by decide),
      aoth 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h9)
    (by rw [c1 10 (by decide), q1 10 (by decide) (by decide), p1 10 (by decide) (by decide),
      aoth 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)]; exact h10)
    (by rw [c11]) 
    (by rw [c1 15 (by decide), q1 15 (by decide) (by decide), p1 15 (by decide) (by decide)]; exact a15)
    (by rw [c1 16 (by decide), q1 16 (by decide) (by decide), p1 16 (by decide) (by decide)]; exact a16)
    (by rw [c1 23 (by decide)]; simpa using q23)
    (by rw [c1 25 (by decide), q1 25 (by decide) (by decide)]; simpa using p25)
    (le_trans (by exact_mod_cast (by
      have : h2cebClamp cb (col^dep) Dc ≤ Dc*col^dep := by
        unfold h2cebClamp; split_ifs with h
        · exact Nat.mul_le_mul_right _ (by omega)
        · exact Nat.le_mul_of_pos_right _ hC
      omega : h2cebClamp cb (col^dep) Dc+col^dep ≤ Dc*col^dep+col^dep)) hDC)
    hrdL hst) ?_ (by omega)
  rintro σ5 L5 ⟨d1, d2, d3, d4, d5⟩
  have loc5 : ∀ x, x ≠ 20 → x ≠ 26 → x ≠ 21 → x ≠ 28 → x ≠ 24 → x ≠ 11 → x ≠ 23 → x ≠ 22 → x ≠ 25 →
      x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 29 →
      σ5.loc x = σ.loc x := fun x h20 h26 h21 h28 h24 h11 h23 h22 h25 h13 h14 h15 h16 h17 h18 h19 h29 => by
    rw [d1 x h20 h26 h21 h28 h24, c1 x h11, q1 x h23 h22, p1 x h25 h22, aoth x h13 h14 h15 h16 h17 h18 h19 h29]
  have s10 : σ5.loc 10 = pp := by rw [loc5 10 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]; exact h10
  have s25 : σ5.loc 25 = ((inn^dep : ℕ) : ℤ) := by
    rw [d1 25 (by decide) (by decide) (by decide) (by decide) (by decide), c1 25 (by decide),
      q1 25 (by decide) (by decide)]; exact p25
  have s23 : σ5.loc 23 = ((col^dep : ℕ) : ℤ) := by
    rw [d1 23 (by decide) (by decide) (by decide) (by decide) (by decide), c1 23 (by decide)]; exact q23
  have hSame4 : ∀ w < fr, σ4.mem w = σ.mem w := fun w hw => by
    rw [e4]; simp [Function.update_apply]; intro h; omega
  have hCI : inn^dep ≤ inn^dep*col^dep := Nat.le_mul_of_pos_right _ hC
  refine IEnds.hset_last (z := ((pp+inn^dep*col^dep : ℕ) : ℤ)) (ESR.addN (ESR.var s10)
    (ESR.mulN (ESR.var s25) (ESR.var s23) (hW _ (by omega))) (hW _ hst)) (by simp [Expr.cost]; omega) ?_
  refine ⟨by simp, fun x hx => ?_, ?_, fun c hc v hv => ?_, fun w hw1 hw2 => ?_, ?_, ?_, ?_⟩
  · have h10 : x ≠ 10 := by omega
    simp only [Function.update_apply]
    rw [if_neg h10]
    exact loc5 x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
  · show σ5.mem (fr+j) = _
    rw [d3 _ (Or.inl hfj), e4]; simp
  · show σ5.mem _ = _
    rw [d2 c hc v hv]
    exact h2ceb_val_congr hSame4 (fun hk hd => (hval c hk _ hd).1)
  · show σ5.mem w = _
    rw [d3 w hw2, e4]; simp [Function.update_apply, hw1]
  · exact d5 alive
  · exact d4
  · exact aL.trans d5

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
# H2 / Q3, c1' `emit`, EB (`B` panels): the job loop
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

/-- The raw facts about job `j` that the program reads. -/
def H2cebJ (lim : Limits) (mem : ℕ → ℤ) (L : Set ℤ) (fr jp spc grp Dc N : ℕ)
    (j s cb dep inn col keys vp : ℕ) : Prop :=
  mem (jp+3*j) = s ∧ mem (jp+3*j+2) = cb ∧ mem (spc+20*j+13) = dep ∧ mem (spc+20*j+15) = inn ∧
  mem (spc+20*j+16) = col ∧ mem (grp+4*s+2) = keys ∧ mem (grp+4*s+3) = vp ∧
  ((jp+3*j : ℕ) : ℤ) ∈ L ∧ ((jp+3*j+2 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+13 : ℕ) : ℤ) ∈ L ∧
  ((spc+20*j+15 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+16 : ℕ) : ℤ) ∈ L ∧ ((grp+4*s+2 : ℕ) : ℤ) ∈ L ∧
  ((grp+4*s+3 : ℕ) : ℤ) ∈ L ∧ jp+3*j+2 < fr ∧ spc+20*j+16 < fr ∧ grp+4*s+3 < fr ∧
  inn^dep ≤ N ∧ col^dep ≤ N ∧ (dep : ℤ) ≤ lim.word ∧ 1 ≤ col^dep ∧
  ((Dc*col^dep+col^dep : ℕ) : ℤ) ≤ lim.word ∧
  (∀ c < keys, ∀ x < Dc, vp+c*Dc+x < fr ∧ ((vp+c*Dc+x : ℕ) : ℤ) ∈ L)

/-- The sizes. -/
def h2cebSz (inn col dep : ℕ → ℕ) (j : ℕ) : ℕ := inn j^dep j*col j^dep j

def h2cebS (inn col dep : ℕ → ℕ) (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, h2cebSz inn col dep i

theorem h2cebS_succ (inn col dep : ℕ → ℕ) (j : ℕ) :
    h2cebS inn col dep (j+1) = h2cebS inn col dep j+h2cebSz inn col dep j := by
  simp [h2cebS, Finset.sum_range_succ]

theorem h2cebS_mono (inn col dep : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    h2cebS inn col dep a ≤ h2cebS inn col dep b := by
  unfold h2cebS
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

theorem h2ceb_cv_lt {c v Ii C : ℕ} (hc : c < Ii) (hv : v < C) : c*C+v < Ii*C := by
  have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at this
  omega

/-- The job loop. -/
theorem h2q3ceb_loop_iends {σ : State} {L : Set ℤ} {fr tot jp spc grp Dc N : ℕ}
    {s cb dep inn col keys vp : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h5 : σ.loc 5 = tot) (h6 : σ.loc 6 = jp) (h7 : σ.loc 7 = spc)
    (h8 : σ.loc 8 = grp) (h9 : σ.loc 9 = Dc) (h10 : σ.loc 10 = ((fr+tot : ℕ) : ℤ))
    (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word)
    (hF : ∀ j < tot, H2cebJ lim σ.mem L fr jp spc grp Dc N j (s j) (cb j) (dep j) (inn j) (col j)
      (keys j) (vp j))
    (hst : fr+tot+h2cebS inn col dep tot ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 5) h2q3cebJob) σ L
      (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+10) fun σ' L' =>
      (∀ x, x < 10 → σ'.loc x = σ.loc x) ∧ σ'.loc 10 = ((fr+tot+h2cebS inn col dep tot : ℕ) : ℤ) ∧
      (∀ j < tot, σ'.mem (fr+j) = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ)) ∧
      (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
        σ'.mem (fr+tot+h2cebS inn col dep j+c*col j^dep j+v) =
          h2cebVal σ.mem Dc (h2cebClamp (cb j) (col j^dep j) Dc) (keys j) (vp j) c v) ∧
      (∀ w, (w < fr ∨ fr+tot+h2cebS inn col dep tot ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
      (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
        ((fr+tot+h2cebS inn col dep j+c*col j^dep j+v : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hSmono : ∀ j, j ≤ tot → h2cebS inn col dep j ≤ h2cebS inn col dep tot := fun j hj => by
    unfold h2cebS
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
  have hsum : ∑ j ∈ Finset.range tot, ((v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7) =
      30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+408*tot := by
    have e : ∀ j, (v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7 =
        30*dep j+140*h2cebSz inn col dep j+408 := fun j => by simp [Expr.cost]; omega
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    simp only [h2cebS]; ring
  refine IEnds.mono (T := ∑ j ∈ Finset.range tot, ((v 5).cost+(30*dep j+140*h2cebSz inn col dep j+400)+7)+(v 5).cost+5)
    (IEnds.forVar (i := 12) (hi := v 5) (body := h2q3cebJob)
    (I := fun j σ1 r1 => (∀ x, x < 10 → σ1.loc x = σ.loc x) ∧
      σ1.loc 10 = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ) ∧
      (∀ i < j, σ1.mem (fr+i) = ((fr+tot+h2cebS inn col dep i : ℕ) : ℤ)) ∧
      (∀ i < j, ∀ c < inn i^dep i, ∀ v < col i^dep i,
        σ1.mem (fr+tot+h2cebS inn col dep i+c*col i^dep i+v) =
          h2cebVal σ.mem Dc (h2cebClamp (cb i) (col i^dep i) Dc) (keys i) (vp i) c v) ∧
      (∀ w, (w < fr ∨ (fr+j ≤ w ∧ w < fr+tot) ∨ fr+tot+h2cebS inn col dep j ≤ w) →
        σ1.mem w = σ.mem w) ∧
      (∀ i < j, ((fr+i : ℕ) : ℤ) ∈ r1) ∧
      (∀ i < j, ∀ c < inn i^dep i, ∀ v < col i^dep i,
        ((fr+tot+h2cebS inn col dep i+c*col i^dep i+v : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) tot
    (fun j => 30*dep j+140*h2cebSz inn col dep j+400) ?_ ?_ ?_ ?_ (hW tot (by omega)) le_rfl)
    (by rw [hsum]; simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, show x ≠ 12 by omega], by simp [h2cebS, h10],
      fun i hi => by omega, fun i hi => by omega, fun w _ => rfl, fun i hi => by omega,
      fun i hi => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, q1, q2, q3, hI, hC', hdw, hC, hDC,
      hval⟩ := hF j hj
    have hSj : h2cebS inn col dep (j+1) ≤ h2cebS inn col dep tot := hSmono _ hj
    rw [h2cebS_succ] at hSj
    have hfr : ∀ w < fr, σ1.mem w = σ.mem w := fun w hw => i5 w (Or.inl hw)
    refine IEnds.mono (h2q3ceb_job_iends (σ := σ1) (L := r1) (fr := fr) (jp := jp) (spc := spc)
      (grp := grp) (Dc := Dc) (pp := fr+tot+h2cebS inn col dep j) (j := j) (s := s j) (cb := cb j)
      (dep := dep j) (inn := inn j) (col := col j) (keys := keys j) (vp := vp j) (N := N) hsw hsp
      (by rw [i1 2 (by omega)]; exact h2) (by rw [i1 6 (by omega)]; exact h6)
      (by rw [i1 7 (by omega)]; exact h7) (by rw [i1 8 (by omega)]; exact h8)
      (by rw [i1 9 (by omega)]; exact h9) (by rw [i2]) hj12
      (by rw [hfr _ (by omega)]; exact m1) (by rw [hfr _ (by omega)]; exact m2)
      (by rw [hfr _ (by omega)]; exact m3) (by rw [hfr _ (by omega)]; exact m4)
      (by rw [hfr _ (by omega)]; exact m5) (by rw [hfr _ (by omega)]; exact m6)
      (by rw [hfr _ (by omega)]; exact m7) (i8 l1) (i8 l2) (i8 l3) (i8 l4) (i8 l5) (i8 l6) (i8 l7)
      (by omega) (by omega) (by omega) (by omega) hN hNw hI hC' hdw hC hDC
      (fun c hc x hx => ⟨(hval c hc x hx).1, i8 (hval c hc x hx).2⟩)
      (le_trans (by show fr+tot+h2cebS inn col dep j+h2cebSz inn col dep j ≤ fr+tot+h2cebS inn col dep tot; omega) hst)) le_rfl ?_
    rintro σ' r' ⟨o0, o1, o2, o3, o4, o5, o6, o7⟩
    refine ⟨by simpa using (o1 12 (Or.inr rfl)).trans hj12, ?_⟩
    have hmono : ∀ i, i < j → h2cebS inn col dep (i+1) ≤ h2cebS inn col dep j := fun i hi =>
      h2cebS_mono inn col dep hi
    refine ⟨fun x hx => ?_, ?_, fun i hi => ?_, fun i hi c hc v hv => ?_, fun w hw => ?_,
      fun i hi => ?_, fun i hi c hc v hv => ?_, i8.trans o7⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o1 x (Or.inl hx), i1 x hx]
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o0, h2cebS_succ]; simp [h2cebSz]; ring
    · by_cases hij : i < j
      · show σ'.mem _ = _
        rw [o4 _ (by omega) (Or.inl (by omega))]; exact i3 i hij
      · obtain rfl : i = j := by omega
        exact o2
    · by_cases hij : i < j
      · show σ'.mem _ = _
        have h3 : c*col i^dep i+v < h2cebSz inn col dep i := h2ceb_cv_lt hc hv
        have h4 := hmono i hij
        rw [h2cebS_succ] at h4
        rw [o4 _ (by omega) (Or.inl (by omega))]; exact i4 i hij c hc v hv
      · obtain rfl : i = j := by omega
        show σ'.mem _ = _
        rw [o3 c hc v hv]
        exact h2ceb_val_congr hfr (fun hk hd => (hval c hk _ hd).1)
    · show σ'.mem w = _
      rw [h2cebS_succ] at hw
      have e : h2cebSz inn col dep j = inn j^dep j*col j^dep j := rfl
      rw [o4 w (by omega) (by rw [← e]; omega)]
      exact i5 w (by omega)
    · by_cases hij : i < j
      · exact o7 (i6 i hij)
      · obtain rfl : i = j := by omega
        exact o5
    · by_cases hij : i < j
      · exact o7 (i7 i hij c hc v hv)
      · obtain rfl : i = j := by omega
        exact o6 c hc v hv
  · rintro σ1 r1 h12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    exact ⟨i1, i2, i3, i4, fun w hw => i5 w (by omega), i6, i7, i8⟩
  · rintro j σ1 r1 hj h12 ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 5 (by norm_num), h5]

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
# H2 / Q3, c1' `emit`, EB (`B` panels): the whole run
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

/-- The postcondition of the `B` panels program on raw words. -/
def H2cebOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot rj ap Dc : ℕ) (cb dep inn col keys vp : ℕ → ℕ)
    (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr+tot+h2cebS inn col dep tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+j) = ((fr+tot+h2cebS inn col dep j : ℕ) : ℤ)) ∧
  (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
    σ'.mem (fr+tot+h2cebS inn col dep j+c*col j^dep j+v) =
      h2cebVal mem Dc (h2cebClamp (cb j) (col j^dep j) Dc) (keys j) (vp j) c v) ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot) = ((fr+tot+h2cebS inn col dep tot+4 : ℕ) : ℤ) ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+1) = rj ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+2) = ap ∧
  σ'.mem (fr+tot+h2cebS inn col dep tot+3) = fr ∧
  (∀ w, w < fr → σ'.mem w = mem w) ∧
  (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
  (∀ j < tot, ∀ c < inn j^dep j, ∀ v < col j^dep j,
    ((fr+tot+h2cebS inn col dep j+c*col j^dep j+v : ℕ) : ℤ) ∈ L') ∧
  (∀ c < 4, ((fr+tot+h2cebS inn col dep tot+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L'

theorem h2q3ceb_run_iends {σ : State} {L : Set ℤ} {r fr rj ap tot jp spc rr ro grp rd ra Dc N : ℕ}
    {s cb dep inn col keys vp : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (rj+7) = tot)
    (m4 : σ.mem (rj+2) = jp) (m5 : σ.mem (rj+5) = spc) (m6 : σ.mem (rj+1) = rr)
    (m7 : σ.mem (rr+1) = ro) (m8 : σ.mem (ro+3) = grp) (m9 : σ.mem (ro+1) = rd)
    (m10 : σ.mem (rd+1) = ra) (m11 : σ.mem (ra+4) = Dc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((rj+7 : ℕ) : ℤ) ∈ L)
    (l4 : ((rj+2 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L) (l6 : ((rj+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+1 : ℕ) : ℤ) ∈ L) (l8 : ((ro+3 : ℕ) : ℤ) ∈ L) (l9 : ((ro+1 : ℕ) : ℤ) ∈ L)
    (l10 : ((rd+1 : ℕ) : ℤ) ∈ L) (l11 : ((ra+4 : ℕ) : ℤ) ∈ L)
    (a1 : r+2 < lim.space) (a2 : rj+7 < lim.space) (a3 : rr+1 < lim.space)
    (a4 : ro+3 < lim.space) (a5 : rd+1 < lim.space) (a6 : ra+4 < lim.space)
    (hN : 1 ≤ N) (hNw : (N : ℤ) ≤ lim.word)
    (hF : ∀ j < tot, H2cebJ lim σ.mem L fr jp spc grp Dc N j (s j) (cb j) (dep j) (inn j) (col j)
      (keys j) (vp j))
    (hst : fr+tot+h2cebS inn col dep tot+4 ≤ lim.space) :
    IEnds lim P d h2q3cebProg σ L
      (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+320)
      (H2cebOut σ.mem L fr tot rj ap Dc cb dep inn col keys vp) := by
  unfold h2q3cebProg
  refine IEnds.seq 200 (h2q3ceb_pre_iends hsw hsp h1 h2 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11
    l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 a1 a2 a3 a4 a5 a6 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨e1, e2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
  subst e2
  refine IEnds.seq (30*(∑ j ∈ Finset.range tot, dep j)+140*h2cebS inn col dep tot+410*tot+10)
    (h2q3ceb_loop_iends (σ := σ1) (L := L1) (fr := fr) (tot := tot) (jp := jp) (spc := spc) (grp := grp)
      (Dc := Dc) (N := N) (s := s) (cb := cb) (dep := dep) (inn := inn) (col := col) (keys := keys)
      (vp := vp) hsw hsp g2 g5 g6 g7 g8 g9 g10 hN hNw (fun j hj => by rw [e1]; exact hF j hj)
      (by omega)) ?_ (by omega)
  rintro σ2 L2 ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩
  have k2 : σ2.loc 2 = fr := by rw [p1 2 (by norm_num)]; exact g2
  have k3 : σ2.loc 3 = rj := by rw [p1 3 (by norm_num)]; exact g3
  have k4 : σ2.loc 4 = ap := by rw [p1 4 (by norm_num)]; exact g4
  refine IEnds.mono (h2q3ceb_rec_iends (σ := σ2) (L := L2) (pp := fr+tot+h2cebS inn col dep tot)
    (rj := rj) (ap := ap) (fr := fr) hsw hsp k2 k3 k4 (by rw [p2]) (by omega)) (by omega) ?_
  rintro σ3 L3 ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩
  have hs : ∀ w, w < fr → σ3.mem w = σ.mem w := fun w hw => by
    rw [t5 w (Or.inl (by omega)), p5 w (Or.inl hw), e1]
  have hsub : ∀ w, (w < fr+tot+h2cebS inn col dep tot ∨ True) → True := fun _ _ => trivial
  refine ⟨t0, fun j hj => ?_, fun j hj c hc v hv => ?_, t1, t2, t3, t4, hs, fun j hj => ?_,
    fun j hj c hc v hv => ?_, t6, fun y hy => t7 (p8 hy)⟩
  · have := h2cebS_mono inn col dep (show j+1 ≤ tot from hj)
    rw [h2cebS_succ] at this
    rw [t5 _ (Or.inl (by omega)), p3 j hj]
  · have h3 : c*col j^dep j+v < h2cebSz inn col dep j := h2ceb_cv_lt hc hv
    have := h2cebS_mono inn col dep (show j+1 ≤ tot from hj)
    rw [h2cebS_succ] at this
    rw [t5 _ (Or.inl (by omega)), p4 j hj c hc v hv, e1]
  · exact t7 (p6 j hj)
  · exact t7 (p7 j hj c hc v hv)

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
# H2 / Q3, c1' `emit`, EC (header): the prelude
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

/-- The prelude loads the scalars and sets `rec = fr+4·total`. -/
theorem h2q3ceh_pre_iends {σ : State} {L : Set ℤ} {r fr rj ap bp tot lt zt wd : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (r+3) = bp)
    (m6 : σ.mem (rj+7) = tot) (m7 : σ.mem (rj+3) = lt) (m8 : σ.mem (rj+4) = zt)
    (m9 : σ.mem (rj+11) = wd)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+3 : ℕ) : ℤ) ∈ L)
    (l6 : ((rj+7 : ℕ) : ℤ) ∈ L) (l7 : ((rj+3 : ℕ) : ℤ) ∈ L) (l8 : ((rj+4 : ℕ) : ℤ) ∈ L)
    (l9 : ((rj+11 : ℕ) : ℤ) ∈ L) (hr : r+3 < lim.space) (hrj : rj+11 < lim.space)
    (hfr : fr+4*tot ≤ lim.space) (hsp : 130 ≤ lim.space) :
    IEnds lim P d h2q3cehPre σ L 100 fun σ' L' => σ'.mem = σ.mem ∧ L' = L ∧
      σ'.loc 1 = r ∧ σ'.loc 2 = fr ∧ σ'.loc 3 = rj ∧ σ'.loc 4 = ap ∧ σ'.loc 5 = bp ∧
      σ'.loc 6 = tot ∧ σ'.loc 7 = lt ∧ σ'.loc 8 = zt ∧ σ'.loc 9 = wd ∧
      σ'.loc 10 = ((fr+4*tot : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  refine IEnds.hset (ESR.h2cLdK h1 (hK 1 (by omega)) (by omega) hsw m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 2 (by omega)) (by omega) hsw m2 l2)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simpa using h1) (hK 3 (by omega)) (by omega) hsw m3 l3)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 7 (by omega)) (by omega) hsw m6 l6)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 3 (by omega)) (by omega) hsw m7 l7)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 4 (by omega)) (by omega) hsw m8 l8)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (by simp) (hK 11 (by omega)) (by omega) hsw m9 l9)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (e := v 2 +' k 4 *' v 6) (z := ((fr+4*tot : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simpa using h2)) (ESR.mulN (ESR.const (hK 4 (by omega)))
      (ESR.var (by simp)) (le_trans (by exact_mod_cast (by omega : 4*tot ≤ lim.space)) hsw))
      (le_trans (by exact_mod_cast hfr) hsw)) (by simp [Expr.cost]) ?_
  simp [h1, h2]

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
# H2 / Q3, c1' `emit`, EC (header): the `src` table loop (one round)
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

/-- Round `j` of the `src` loop: row `j` is `[mem[ap+j], mem[bp+j], mem[lt+2j], mem[lt+2j+1]]`. -/
theorem h2q3ceh_body1_iends {σ : State} {L : Set ℤ} {fr ap bp lt j : ℕ} {a b q o : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = ap) (h5 : σ.loc 5 = bp) (h7 : σ.loc 7 = lt)
    (h12 : σ.loc 12 = j)
    (ma : σ.mem (ap+j) = a) (mb : σ.mem (bp+j) = b) (mq : σ.mem (lt+2*j) = q)
    (mo : σ.mem (lt+2*j+1) = o)
    (la : ((ap+j : ℕ) : ℤ) ∈ L) (lb : ((bp+j : ℕ) : ℤ) ∈ L) (lq : ((lt+2*j : ℕ) : ℤ) ∈ L)
    (lo : ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (ra : ap+j < fr) (rb : bp+j < fr) (rq : lt+2*j+1 < fr) (hdst : fr+4*j+3 < lim.space) :
    IEnds lim P d h2q3cehBody1 σ L 150 fun σ' L' =>
      (∀ x, x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      σ'.mem (fr+4*j) = a ∧ σ'.mem (fr+4*j+1) = b ∧ σ'.mem (fr+4*j+2) = q ∧
      σ'.mem (fr+4*j+3) = o ∧
      (∀ w, (w < fr+4*j ∨ fr+4*j+4 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4, ((fr+4*j+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have e13 : ESR lim σ L (v 2 +' k 4 *' v 12) ((fr+4*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var h2) (ESR.mulN (ESR.const (hK 4 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))
  unfold h2q3cehBody1
  have e15 : ESR lim σ L (v 7 +' k 2 *' v 12) ((lt+2*j : ℕ) : ℤ) :=
    ESR.addN (ESR.var h7) (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var h12) (hW _ (by omega)))
      (hW _ (by omega))
  refine IEnds.hset e13 (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (σ := { σ with loc := Function.update σ.loc 13 ((fr+4*j : ℕ) : ℤ) })
    (ESR.mono (ESR.addN (ESR.var (by simpa using h7)) (ESR.mulN (ESR.const (hK 2 (by omega)))
      (ESR.var (by simpa using h12)) (hW _ (by omega))) (hW _ (by omega))) subset_rfl)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdR (by simpa using h4) (by simpa using h12) (by omega) hsw ma la)
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 0) (A := fr+4*j) (by simp) (hK 0 (by omega)) (hW _ (by omega)))
    (ESR.var (z := a) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdR (by simpa using h5) (by simpa using h12) (by omega) hsw
    (by mlk)
    (Set.mem_insert_of_mem _ lb))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 1) (A := fr+4*j) (by simp) (hK 1 (by omega)) (hW _ (by omega)))
    (ESR.var (z := b) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 15) (c := 0) (A := lt+2*j) (by simp) (hK 0 (by omega))
    (by omega) hsw (by mlk)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ lq)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 13) (c := 2) (A := fr+4*j) (by simp) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := q) (by simp)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 15) (c := 1) (A := lt+2*j) (by simp) (hK 1 (by omega))
    (by omega) hsw (by mlk)
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ lo))))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (ESR.h2cAddK (x := 13) (c := 3) (A := fr+4*j) (by simp) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := o) (by simp)) (by omega) (by simp [Expr.cost]) ?_
  refine ⟨fun x h13 h14 h15 => by simp [Function.update_apply, h13, h14, h15], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · intro w hw
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro c hc
    interval_cases c <;> simp
  · intro z hz
    simp [hz]

/-- The `src` loop. -/
theorem h2q3ceh_loop1_iends {σ : State} {L : Set ℤ} {fr ap bp lt tot : ℕ} {A B Q O : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = ap) (h5 : σ.loc 5 = bp) (h6 : σ.loc 6 = tot)
    (h7 : σ.loc 7 = lt)
    (hm : ∀ j < tot, σ.mem (ap+j) = A j ∧ σ.mem (bp+j) = B j ∧ σ.mem (lt+2*j) = Q j ∧
      σ.mem (lt+2*j+1) = O j)
    (hl : ∀ j < tot, ((ap+j : ℕ) : ℤ) ∈ L ∧ ((bp+j : ℕ) : ℤ) ∈ L ∧ ((lt+2*j : ℕ) : ℤ) ∈ L ∧
      ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (hr : ∀ j < tot, ap+j < fr ∧ bp+j < fr ∧ lt+2*j+1 < fr) (hdst : fr+4*tot ≤ lim.space) :
    IEnds lim P d (Stmt.for 12 (v 6) h2q3cehBody1) σ L (170*tot+50) fun σ' L' =>
      (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ'.loc x = σ.loc x) ∧
      (∀ j < tot, σ'.mem (fr+4*j) = A j ∧ σ'.mem (fr+4*j+1) = B j ∧ σ'.mem (fr+4*j+2) = Q j ∧
        σ'.mem (fr+4*j+3) = O j) ∧
      (∀ w, (w < fr ∨ fr+4*tot ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 4*tot, ((fr+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range tot, ((v 6).cost+150+7)+(v 6).cost+5)
    (IEnds.forVar (i := 12) (hi := v 6) (body := h2q3cehBody1)
    (I := fun j σ1 r1 => (∀ x, x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (fr+4*i) = A i ∧ σ1.mem (fr+4*i+1) = B i ∧ σ1.mem (fr+4*i+2) = Q i ∧
        σ1.mem (fr+4*i+3) = O i) ∧
      (∀ w, (w < fr ∨ fr+4*j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < 4*j, ((fr+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) tot (fun _ => 150) ?_ ?_ ?_ ?_ (hW tot (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h12 h13 h14 h15 => by simp [Function.update_apply, h12], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj12 ⟨i1, i2, i3, i4, i5⟩
    have hrj := hr j hj
    obtain ⟨ma, mb, mq, mo⟩ := hm j hj
    obtain ⟨la, lb, lq, lo⟩ := hl j hj
    have hs : ∀ y, y < fr → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    refine IEnds.mono (h2q3ceh_body1_iends (a := A j) (b := B j) (q := Q j) (o := O j) hsw hsp
      (by rw [i1 2 (by omega) (by omega) (by omega) (by omega)]; exact h2)
      (by rw [i1 4 (by omega) (by omega) (by omega) (by omega)]; exact h4)
      (by rw [i1 5 (by omega) (by omega) (by omega) (by omega)]; exact h5)
      (by rw [i1 7 (by omega) (by omega) (by omega) (by omega)]; exact h7) hj12
      (by rw [hs _ hrj.1]; exact ma) (by rw [hs _ hrj.2.1]; exact mb)
      (by rw [hs _ (by omega)]; exact mq) (by rw [hs _ hrj.2.2]; exact mo)
      (i5 la) (i5 lb) (i5 lq) (i5 lo) hrj.1 hrj.2.1 hrj.2.2 (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩
    refine ⟨by simpa using (o1 12 (by omega) (by omega) (by omega)).trans hj12, ?_⟩
    refine ⟨fun x h12 h13 h14 h15 => ?_, fun i hi => ?_, fun w hw => ?_, fun c hc => ?_, ?_⟩
    · simp only [Function.update_apply]
      rw [if_neg h12, o1 x h13 h14 h15, i1 x h12 h13 h14 h15]
    · by_cases hij : i < j
      · obtain ⟨c1, c2, c3, c4⟩ := i2 i hij
        refine ⟨?_, ?_, ?_, ?_⟩
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c1
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c2
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c3
        · show σ'.mem _ = _; rw [o6 _ (by omega)]; exact c4
      · obtain rfl : i = j := by omega
        exact ⟨o2, o3, o4, o5⟩
    · show σ'.mem w = _
      rw [o6 w (by omega)]; exact i3 w (by omega)
    · by_cases hc' : c < 4*j
      · exact o8 (i4 c hc')
      · have := o7 (c-4*j) (by omega)
        have e : fr+4*j+(c-4*j) = fr+c := by omega
        rw [e] at this; exact this
    · exact i5.trans o8
  · rintro σ1 r1 h12 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, fun w hw => i3 w hw, i4, i5⟩
  · rintro j σ1 r1 hj h12 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 6 (by omega) (by omega) (by omega) (by omega), h6]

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
# H2 / Q3, c1' `emit`, EC (header): the fold-table copy loop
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

/-- Round `c` of the fold copy: `mem[rec+10+c] := mem[zt+c]`. -/
theorem h2q3ceh_body2_iends {σ : State} {L : Set ℤ} {zt rec c : ℕ} {z : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h8 : σ.loc 8 = zt) (h10 : σ.loc 10 = rec) (h16 : σ.loc 16 = c)
    (mz : σ.mem (zt+c) = z) (lz : ((zt+c : ℕ) : ℤ) ∈ L) (rz : zt+c < rec)
    (hdst : rec+10+c < lim.space) :
    IEnds lim P d h2q3cehBody2 σ L 60 fun σ' L' =>
      (∀ x, x ≠ 17 → σ'.loc x = σ.loc x) ∧
      σ'.mem (rec+10+c) = z ∧ (∀ w, w ≠ rec+10+c → σ'.mem w = σ.mem w) ∧
      ((rec+10+c : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cehBody2
  refine IEnds.hset (ESR.h2cLdR h8 h16 (by omega) hsw mz lz) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := rec+10+c) (z := z) ?_ (ESR.var (by simp)) (by omega)
    (by simp [Expr.cost]) ?_
  · exact ESR.addN (ESR.h2cAddK (x := 10) (c := 10) (A := rec) (by simpa using h10) (hK 10 (by omega))
      (hW _ (by omega))) (ESR.var (by simpa using h16)) (hW _ (by omega))
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, fun w hw => ?_, ?_, ?_⟩
    · simp [Function.update_apply, hw]
    · simp
    · intro y hy; simp [hy]

/-- The fold copy loop. -/
theorem h2q3ceh_loop2_iends {σ : State} {L : Set ℤ} {zt rec wd : ℕ} {Z : ℕ → ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h8 : σ.loc 8 = zt) (h9 : σ.loc 9 = wd) (h10 : σ.loc 10 = rec)
    (hm : ∀ c < wd, σ.mem (zt+c) = Z c) (hl : ∀ c < wd, ((zt+c : ℕ) : ℤ) ∈ L)
    (hr : zt+wd ≤ rec) (hdst : rec+10+wd ≤ lim.space) :
    IEnds lim P d (Stmt.for 16 (v 9) h2q3cehBody2) σ L (80*wd+50) fun σ' L' =>
      (∀ x, x ≠ 16 → x ≠ 17 → σ'.loc x = σ.loc x) ∧
      (∀ c < wd, σ'.mem (rec+10+c) = Z c) ∧
      (∀ w, (w < rec+10 ∨ rec+10+wd ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < wd, ((rec+10+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range wd, ((v 9).cost+60+7)+(v 9).cost+5)
    (IEnds.forVar (i := 16) (hi := v 9) (body := h2q3cehBody2)
    (I := fun j σ1 r1 => (∀ x, x ≠ 16 → x ≠ 17 → σ1.loc x = σ.loc x) ∧
      (∀ i < j, σ1.mem (rec+10+i) = Z i) ∧
      (∀ w, (w < rec+10 ∨ rec+10+j ≤ w) → σ1.mem w = σ.mem w) ∧
      (∀ c < j, ((rec+10+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) wd (fun _ => 60) ?_ ?_ ?_ ?_
    (hW wd (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h16 h17 => by simp [Function.update_apply, h16], fun i hi => by omega,
      fun w hw => rfl, fun c hc => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj16 ⟨i1, i2, i3, i4, i5⟩
    have hs : ∀ y, y < rec+10 → σ1.mem y = σ.mem y := fun y hy => i3 y (Or.inl hy)
    refine IEnds.mono (h2q3ceh_body2_iends (z := Z j) hsw hsp
      (by rw [i1 8 (by omega) (by omega)]; exact h8)
      (by rw [i1 10 (by omega) (by omega)]; exact h10) hj16
      (by rw [hs _ (by omega)]; exact hm j hj) (i5 (hl j hj)) (by omega) (by omega)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 16 (by omega)).trans hj16, ?_⟩
    refine ⟨fun x h16 h17 => ?_, fun i hi => ?_, fun w hw => ?_, fun c hc => ?_, i5.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg h16, o1 x h17, i1 x h16 h17]
    · by_cases hij : i < j
      · show σ'.mem _ = _; rw [o3 _ (by omega)]; exact i2 i hij
      · obtain rfl : i = j := by omega
        exact o2
    · show σ'.mem w = _
      rw [o3 w (by omega)]; exact i3 w (by omega)
    · by_cases hc' : c < j
      · exact o5 (i4 c hc')
      · obtain rfl : c = j := by omega
        exact o4
  · rintro σ1 r1 h16 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i2, i3, i4, i5⟩
  · rintro j σ1 r1 hj h16 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 9 (by omega) (by omega), h9]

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
# H2 / Q3, c1' `emit`, EC (header): the record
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

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1600000 in
/-- The record `[fr', fr, w, total, base, hi, stage, width, spc, org]` at `rec`, `fr' =
rec+width+129`. -/
theorem h2q3ceh_rec_iends {σ : State} {L : Set ℤ} {fr rj tot wd rec : ℕ} {wv bs hi stg spc : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h3 : σ.loc 3 = rj) (h6 : σ.loc 6 = tot) (h9 : σ.loc 9 = wd)
    (h10 : σ.loc 10 = rec)
    (m6 : σ.mem (rj+6) = wv) (m8 : σ.mem (rj+8) = bs) (m9 : σ.mem (rj+9) = hi)
    (m10 : σ.mem (rj+10) = stg) (m5 : σ.mem (rj+5) = spc)
    (l6 : ((rj+6 : ℕ) : ℤ) ∈ L) (l8 : ((rj+8 : ℕ) : ℤ) ∈ L) (l9 : ((rj+9 : ℕ) : ℤ) ∈ L)
    (l10 : ((rj+10 : ℕ) : ℤ) ∈ L) (l5 : ((rj+5 : ℕ) : ℤ) ∈ L)
    (hrj : rj+10 < rec) (hbig : 20*tot+(rec+wd+129)+9 ≤ lim.space) (hd : rec+10 ≤ lim.space) :
    IEnds lim P d h2q3cehRec σ L 300 fun σ' L' =>
      σ'.loc 0 = rec ∧
      σ'.mem rec = ((rec+wd+129 : ℕ) : ℤ) ∧ σ'.mem (rec+1) = fr ∧ σ'.mem (rec+2) = wv ∧
      σ'.mem (rec+3) = tot ∧ σ'.mem (rec+4) = bs ∧ σ'.mem (rec+5) = hi ∧
      σ'.mem (rec+6) = stg ∧ σ'.mem (rec+7) = wd ∧ σ'.mem (rec+8) = spc ∧
      σ'.mem (rec+9) = ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ) ∧
      (∀ w, (w < rec ∨ rec+10 ≤ w) → σ'.mem w = σ.mem w) ∧
      (∀ c < 10, ((rec+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3cehRec
  have e18 : ESR lim σ L (v 10 +' v 9) ((rec+wd : ℕ) : ℤ) :=
    ESR.addN (ESR.var h10) (ESR.var h9) (hW _ (by omega))
  refine IEnds.hset e18 (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((rec+wd+129 : ℕ) : ℤ))
    (ESR.addN (ESR.var (by simp)) (ESR.const (hK 129 (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_

  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 0) (A := rec) (by simp [h10]) (hK 0 (by omega))
    (hW _ (by omega))) (ESR.var (z := ((rec+wd+129 : ℕ) : ℤ)) (by simp [h10])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 1) (A := rec) (by simp [h10]) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (z := (fr : ℤ)) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 6) (A := rj) (by simp [h3]) (hK 6 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 2) (A := rec) (by simp [h10]) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (z := wv) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 3) (A := rec) (by simp [h10]) (hK 3 (by omega))
    (hW _ (by omega))) (ESR.var (z := (tot : ℤ)) (by simp [h6])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 8) (A := rj) (by simp [h3]) (hK 8 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l8)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 4) (A := rec) (by simp [h10]) (hK 4 (by omega))
    (hW _ (by omega))) (ESR.var (z := bs) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 9) (A := rj) (by simp [h3]) (hK 9 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l9)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 5) (A := rec) (by simp [h10]) (hK 5 (by omega))
    (hW _ (by omega))) (ESR.var (z := hi) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 10) (A := rj) (by simp [h3]) (hK 10 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l10)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 6) (A := rec) (by simp [h10]) (hK 6 (by omega))
    (hW _ (by omega))) (ESR.var (z := stg) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 7) (A := rec) (by simp [h10]) (hK 7 (by omega))
    (hW _ (by omega))) (ESR.var (z := (wd : ℤ)) (by simp [h9])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (ESR.h2cLdK (x := 3) (c := 5) (A := rj) (by simp [h3]) (hK 5 (by omega)) (by omega) hsw
    (by mlk) (by (repeat' apply Set.mem_insert_of_mem); exact l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 8) (A := rec) (by simp [h10]) (hK 8 (by omega))
    (hW _ (by omega))) (ESR.var (z := spc) (by simp [h2])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot : ℕ) : ℤ)) (ESR.mulN (ESR.const (hK 20 (by omega))) (ESR.var (by simp [h6]))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp)) (ESR.var (by simp))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129)+9 : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp))
    (ESR.const (hK 9 (by omega))) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ)) (ESR.subN (ESR.var (by simp))
    (ESR.const (hK 128 (by omega))) (by omega) (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (ESR.h2cAddK (x := 10) (c := 9) (A := rec) (by simp [h10]) (hK 9 (by omega))
    (hW _ (by omega))) (ESR.var (z := ((20*tot+(rec+wd+129)+9-128 : ℕ) : ℤ)) (by simp [h10])) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := (rec : ℤ)) (ESR.h2cAddK (x := 10) (c := 0) (A := rec) (by simp [h10])
    (hK 0 (by omega)) (hW _ (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun w hw => ?_, fun c hc => ?_, fun z hz => ?_⟩
  all_goals first
    | (simp [Function.update_apply]; done)
    | skip
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · interval_cases c <;> simp
  · (repeat' apply Set.mem_insert_of_mem); exact hz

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
# H2 / Q3, c1' `emit`, EC (header): the whole run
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

/-- The postcondition of the header program on raw words. -/
def H2cehOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot wd : ℕ) (A B Q O Z : ℕ → ℤ)
    (wv bs hi stg spc : ℤ) (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((fr+4*tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+4*j) = A j ∧ σ'.mem (fr+4*j+1) = B j ∧ σ'.mem (fr+4*j+2) = Q j ∧
    σ'.mem (fr+4*j+3) = O j) ∧
  σ'.mem (fr+4*tot) = ((fr+4*tot+wd+129 : ℕ) : ℤ) ∧ σ'.mem (fr+4*tot+1) = fr ∧
  σ'.mem (fr+4*tot+2) = wv ∧ σ'.mem (fr+4*tot+3) = tot ∧ σ'.mem (fr+4*tot+4) = bs ∧
  σ'.mem (fr+4*tot+5) = hi ∧ σ'.mem (fr+4*tot+6) = stg ∧ σ'.mem (fr+4*tot+7) = wd ∧
  σ'.mem (fr+4*tot+8) = spc ∧
  σ'.mem (fr+4*tot+9) = ((20*tot+(fr+4*tot+wd+129)+9-128 : ℕ) : ℤ) ∧
  (∀ c < wd, σ'.mem (fr+4*tot+10+c) = Z c) ∧ (∀ w, w < fr → σ'.mem w = mem w) ∧
  (∀ c < 4*tot, ((fr+c : ℕ) : ℤ) ∈ L') ∧ (∀ c < 10+wd, ((fr+4*tot+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L'

theorem h2q3ceh_run_iends {σ : State} {L : Set ℤ} {r fr rj ap bp lt zt tot wd : ℕ}
    {A B Q O Z : ℕ → ℤ} {wv bs hi stg spc : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rj) (m2 : σ.mem (r+2) = ap) (m3 : σ.mem (r+3) = bp)
    (m6 : σ.mem (rj+7) = tot) (m7 : σ.mem (rj+3) = lt) (m8 : σ.mem (rj+4) = zt)
    (m9 : σ.mem (rj+11) = wd) (mw : σ.mem (rj+6) = wv) (mb : σ.mem (rj+8) = bs)
    (mh : σ.mem (rj+9) = hi) (ms : σ.mem (rj+10) = stg) (mp : σ.mem (rj+5) = spc)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+3 : ℕ) : ℤ) ∈ L)
    (l6 : ((rj+7 : ℕ) : ℤ) ∈ L) (l7 : ((rj+3 : ℕ) : ℤ) ∈ L) (l8 : ((rj+4 : ℕ) : ℤ) ∈ L)
    (l9 : ((rj+11 : ℕ) : ℤ) ∈ L) (lw : ((rj+6 : ℕ) : ℤ) ∈ L) (lb : ((rj+8 : ℕ) : ℤ) ∈ L)
    (lh : ((rj+9 : ℕ) : ℤ) ∈ L) (ls : ((rj+10 : ℕ) : ℤ) ∈ L) (lp : ((rj+5 : ℕ) : ℤ) ∈ L)
    (hm : ∀ j < tot, σ.mem (ap+j) = A j ∧ σ.mem (bp+j) = B j ∧ σ.mem (lt+2*j) = Q j ∧
      σ.mem (lt+2*j+1) = O j)
    (hl : ∀ j < tot, ((ap+j : ℕ) : ℤ) ∈ L ∧ ((bp+j : ℕ) : ℤ) ∈ L ∧ ((lt+2*j : ℕ) : ℤ) ∈ L ∧
      ((lt+2*j+1 : ℕ) : ℤ) ∈ L)
    (hr : ∀ j < tot, ap+j < fr ∧ bp+j < fr ∧ lt+2*j+1 < fr)
    (hzm : ∀ c < wd, σ.mem (zt+c) = Z c) (hzl : ∀ c < wd, ((zt+c : ℕ) : ℤ) ∈ L)
    (hzr : zt+wd ≤ fr) (hrj : rj+11 < fr) (hrf : r+3 < fr)
    (hbig : 20*tot+(fr+4*tot+wd+129)+9 ≤ lim.space) :
    IEnds lim P d h2q3cehProg σ L (170*tot+80*wd+600)
      (H2cehOut σ.mem L fr tot wd A B Q O Z wv bs hi stg spc) := by
  unfold h2q3cehProg
  refine IEnds.seq 100 (h2q3ceh_pre_iends hsw h1 h2 m1 m2 m3 m6 m7 m8 m9 l1 l2 l3 l6 l7 l8 l9
    (by omega) (by omega) (by omega) hsp) ?_ (by omega)
  rintro σ1 L1 ⟨e1, e2, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
  subst L1
  refine IEnds.seq (170*tot+50) (h2q3ceh_loop1_iends (A := A) (B := B) (Q := Q) (O := O) hsw hsp g2 g4 g5
    g6 g7 (fun j hj => by rw [e1]; exact hm j hj) hl hr (by omega)) ?_ (by omega)
  rintro σ2 L2 ⟨p1, p2, p3, p4, p5⟩
  refine IEnds.seq (80*wd+50) (h2q3ceh_loop2_iends (Z := Z) hsw hsp (by rw [p1 8 (by omega) (by omega) (by omega) (by omega)]; exact g8)
    (by rw [p1 9 (by omega) (by omega) (by omega) (by omega)]; exact g9)
    (by rw [p1 10 (by omega) (by omega) (by omega) (by omega)]; rw [g10])
    (fun c hc => by rw [p3 _ (Or.inl (by omega)), e1]; exact hzm c hc)
    (fun c hc => p5 (hzl c hc)) (by omega) (by omega)) ?_ (by omega)
  rintro σ3 L3 ⟨q1, q2, q3, q4, q5⟩
  have k2 : σ3.loc 2 = fr := by
    rw [q1 2 (by omega) (by omega), p1 2 (by omega) (by omega) (by omega) (by omega)]; exact g2
  have k3 : σ3.loc 3 = rj := by
    rw [q1 3 (by omega) (by omega), p1 3 (by omega) (by omega) (by omega) (by omega)]; exact g3
  have k6 : σ3.loc 6 = tot := by
    rw [q1 6 (by omega) (by omega), p1 6 (by omega) (by omega) (by omega) (by omega)]; exact g6
  have k9 : σ3.loc 9 = wd := by
    rw [q1 9 (by omega) (by omega), p1 9 (by omega) (by omega) (by omega) (by omega)]; exact g9
  have k10 : σ3.loc 10 = ((fr+4*tot : ℕ) : ℤ) := by
    rw [q1 10 (by omega) (by omega), p1 10 (by omega) (by omega) (by omega) (by omega)]; exact g10
  have kmem : ∀ w, w < fr → σ3.mem w = σ.mem w := fun w hw => by
    rw [q3 w (Or.inl (by omega)), p3 w (Or.inl hw), e1]
  have klive : ∀ y, y ∈ L → y ∈ L3 := fun y hy => q5 (p5 hy)
  refine IEnds.mono (h2q3ceh_rec_iends (rec := fr+4*tot) (wv := wv) (bs := bs) (hi := hi) (stg := stg)
    (spc := spc) hsw hsp k2 k3 k6 k9 k10 (by rw [kmem _ (by omega)]; exact mw)
    (by rw [kmem _ (by omega)]; exact mb) (by rw [kmem _ (by omega)]; exact mh)
    (by rw [kmem _ (by omega)]; exact ms) (by rw [kmem _ (by omega)]; exact mp)
    (klive _ lw) (klive _ lb) (klive _ lh) (klive _ ls) (klive _ lp) (by omega) (by omega)
    (by omega)) (by omega) ?_
  rintro σ4 L4 ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t9', t10, t11, t12⟩
  have hs4 : ∀ w, w < fr+4*tot → σ4.mem w = σ.mem w ∨ True := fun _ _ => Or.inr trivial
  refine ⟨t0, fun j hj => ?_, t1, t2, t3, t4, t5, t6, t7, t8, t9, t9', fun c hc => ?_, fun w hw => ?_,
    fun c hc => ?_, fun c hc => ?_, fun y hy => t12 (klive y hy)⟩
  · obtain ⟨a1, a2, a3, a4⟩ := p2 j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a1
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a2
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a3
    · rw [t10 _ (Or.inl (by omega)), q3 _ (Or.inl (by omega))]; exact a4
  · have := q2 c hc
    rw [t10 _ (Or.inr (by omega))]
    have e : fr+4*tot+10+c = fr+4*tot+10+c := rfl
    exact this
  · rw [t10 w (Or.inl (by omega)), kmem w hw]
  · exact t12 (q5 (p4 c hc))
  · by_cases hc' : c < 10
    · exact t11 c hc'
    · have := q4 (c-10) (by omega)
      have e : fr+4*tot+10+(c-10) = fr+4*tot+c := by omega
      rw [e] at this
      exact t12 this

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
# H2 / Q3, c1' `emit`, EC (header): sizes and the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_dense_ge (T : H2QTiles) : 20*T.total ≤ h2QDenseTime T := by
  unfold h2QDenseTime
  have h := Finset.sum_le_sum (s := Finset.range T.total) (f := fun _ => (20 : ℕ))
    (g := fun j => ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20)
    (fun j _ => by omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at h
  dsimp only
  omega

/-- The sizes of the tiles are below `R`. -/
theorem h2q3ceh_sizes {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp}
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) :
    J.T.total ≤ R (foldedScratchOracleTask.pars x) ∧ J.T.width ≤ R (foldedScratchOracleTask.pars x) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hLay, hCells, hRegion, -⟩ := h
  obtain ⟨-, -, -, -, hSW, -⟩ := hLay
  unfold h2QTileCells at hCells
  refine ⟨by omega, ?_⟩
  have h1 : (2 : ℕ)^(J.T.w-1) ≤ 2^J.T.w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h2 : ((J.T.width : ℕ) : ℤ) < ((2^(J.T.w-1) : ℕ) : ℤ) := by push_cast; linarith
  have h3 : J.T.width < 2^(J.T.w-1) := by exact_mod_cast h2
  omega

set_option maxRecDepth 20000 in
/-- The clock of the header. -/
theorem h2q3ceh_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp} {KB : ℕ}
    (hCost : ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) {t : ℕ}
    (ht : t ≤ 170*J.T.total+80*J.T.width+600) :
    t ≤ h2Clock (250*KB+600) M.N (fun pars => 250*gC pars+600) (foldedScratchOracleTask.pars x) := by
  have hdg := h2q3ceh_dense_ge J.T
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, -, c3, c4⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have e1 : 20*J.T.total ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) := le_trans hdg c3
    have hE : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    generalize h2Env (foldedScratchOracleTask.pars x)+1 = E at e1 c4 hE ⊢
    have hx : (250*KB+600)*E = 250*(KB*E)+600*E := by ring
    rw [hx]
    clear hCost hOff hdg hInv hJobs hLay
    omega
  · simp only [hr, ↓reduceIte]
    have := hOff hr
    have : 170*J.T.total+80*J.T.width ≤ 250*gC (foldedScratchOracleTask.pars x) := by omega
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
# H2 / Q3, c1' cost: per-job bounds for `h2Q3C_cost`

For one job of shape `(i, k, j, rank)` at depth `d = log_k keys+1`:
* `h2q3cc_job`: descriptor, panels `(ik)^d+(kj)^d`, runtime core fuel, arena span and descriptor
  time are at most `c·coeff(d)·k^W·keys^W` (`productCoreFuel_logRate`, `l2wa_span_le`);
* `h2q3cc_bits_le`: the division table's `bits ≤ w` (its top entry `divisor·2^(bits-1)` is a word).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cc_divTable_mem (d k : ℕ) : d*2^k ∈ wordDivisionTable d (k+1) := by
  induction k generalizing d with
  | zero => simp [wordDivisionTable]
  | succ k ih =>
    rw [wordDivisionTable]
    refine List.mem_append_left _ ?_
    have := ih (2*d)
    rwa [show 2*d*2^k = d*2^(k+1) by ring] at this

/-- The division table's width is at most the word size. -/
theorem h2q3cc_bits_le {w : ℕ} (d : SelectorTileBatchReadDivisor w) : d.bits ≤ w := by
  rcases Nat.eq_zero_or_pos d.bits with h | h
  · omega
  have hmem := h2q3cc_divTable_mem d.divisor (d.bits-1)
  rw [show d.bits-1+1 = d.bits by omega] at hmem
  have h1 := d.tableFit _ hmem
  have h2 : 2^(d.bits-1) ≤ d.divisor*2^(d.bits-1) := Nat.le_mul_of_pos_left _ d.divisorPos
  have h3 : d.divisor*2^(d.bits-1) < 2^(w-1) := by exact_mod_cast h1
  have h4 : 2^(d.bits-1) < 2^(w-1) := lt_of_le_of_lt h2 h3
  have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h4
  omega

theorem h2q3cc_coeff_ge (i k j rank extra d : ℕ) :
    d+1 ≤ selectorArenaPreparedMachineCoeff i k j rank extra d := by
  unfold selectorArenaPreparedMachineCoeff
  have : d ≤ d*(94*i*k+60*i+105) := Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem h2q3cc_coefLen {w : ℕ} (J : SelectorTileScheduledJob w) :
    (J.p.coefficientWords J.F).length =
      J.p.rank*(J.p.rows*J.p.inner)+J.p.rank*(J.p.inner*J.p.cols)+J.p.rows*J.p.cols*J.p.rank := by
  simp only [SelectorTileArena.coefficientWords,List.length_append,selectorArenaCoeffWords_length,
    SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,SelectorTileArena.outWidth]

/-- The per-entry constant of the descriptor time. -/
def h2q3ccDescC (i k j rank : ℕ) : ℕ :=
  1300+selectorArenaMetadataTime+selectorJobDispatchRowTime+9*(rank*(i*k)+rank*(k*j)+i*j*rank)

/-- The per-job work besides the counts: descriptor, panels, core fuel, arena and descriptor
time. -/
def h2q3ccJobX {w : ℕ} (J : SelectorTileScheduledJob w) : ℕ :=
  J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
    J.p.runtimeCoreFuel J.h J.F+101+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J

/-- **Per job.** `X ≤ (46+1000(rank+1)²+c)·coeff(d)·k^W·keys^W`. -/
theorem h2q3cc_job {w : ℕ} (J : SelectorTileScheduledJob w) {i k j r keys : ℕ}
    (hi : J.p.rows = i) (hk : J.p.inner = k) (hj : J.p.cols = j) (hr : J.p.rank = r)
    (hkeys : 0 < keys) (hk1 : 1 < k) (hd : J.p.depth = (Nat.log k keys).succ)
    (hL : i*k ≤ r) (hR : k*j ≤ r) (hO : i*j ≤ r) {W : ℝ} (hW : 0 ≤ W)
    (hRank : (r : ℝ) ≤ (k : ℝ)^W) :
    ((h2q3ccJobX J : ℕ) : ℝ) ≤
      ((46+1000*(r+1)^2+h2q3ccDescC i k j r : ℕ) : ℝ)*
        (selectorArenaPreparedMachineCoeff i k j r (selectorHighProductExtra i k j r 0)
          (Nat.log k keys).succ : ℝ)*(k : ℝ)^W*(keys : ℝ)^W := by
  set d := (Nat.log k keys).succ with hdd
  set cf := selectorArenaPreparedMachineCoeff i k j r (selectorHighProductExtra i k j r 0) d
  have hP : (k : ℝ)^W*(keys : ℝ)^W ≥ 1 := by
    have h1 : (1 : ℝ) ≤ (k : ℝ)^W := Real.one_le_rpow (by exact_mod_cast hk1.le) hW
    have h2 : (1 : ℝ) ≤ (keys : ℝ)^W := Real.one_le_rpow (by exact_mod_cast hkeys) hW
    nlinarith
  -- core part
  have hcore := J.productCoreFuel_logRate ((J.p.rows*J.p.inner)^J.p.depth)
    ((J.p.inner*J.p.cols)^J.p.depth) W (by rw [hd, hk]) hkeys
    (by rw [hi,hk,hr]; exact hL) (by rw [hk,hj,hr]; exact hR) (by rw [hi,hj,hr]; exact hO) hW
    (by rw [hr,hk]; exact hRank)
    (by rw [mul_pow]; omega)
    (by rw [mul_pow]; omega)
  rw [hi,hk,hj,hr,hd] at hcore
  -- arena span
  have hi0 : 0 < i := hi ▸ J.h.rows
  have hr1 : 1 ≤ r := le_trans (Nat.mul_pos hi0 (by omega)) hL
  have hSpan := l2wa_span_le J.p
    (by simp only [SelectorTileArena.leftWidth]; rw [hi,hk,hr]; exact hL)
    (by simp only [SelectorTileArena.rightWidth]; rw [hk,hj,hr]; exact hR)
    (by simp only [SelectorTileArena.outWidth]; rw [hi,hj,hr]; exact hO)
    (by rw [hr]; exact hr1)
  rw [hr,hd] at hSpan
  have hrd : ((r^d : ℕ) : ℝ) ≤ (k : ℝ)^W*(keys : ℝ)^W := h2q3cc_pow_le hk1 hkeys hW hRank
  have hcf : ((d+1 : ℕ) : ℝ) ≤ (cf : ℝ) := by exact_mod_cast h2q3cc_coeff_ge _ _ _ _ _ d
  have hspanR : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤
      ((1000*(r+1)^2 : ℕ) : ℝ)*((cf : ℝ)*((k : ℝ)^W*(keys : ℝ)^W)) := by
    have h1 : (((J.p.endAddress+1-J.p.start : ℕ)) : ℝ) ≤ ((1000*(r+1)^2 : ℕ) : ℝ)*(((d+1 : ℕ) : ℝ)*((r^d : ℕ) : ℝ)) := by
      exact_mod_cast hSpan
    refine h1.trans (mul_le_mul_of_nonneg_left (mul_le_mul hcf hrd (by positivity) (by positivity))
      (by positivity))
  -- descriptor time
  have hdesc : h2QJobDescTime J ≤ h2q3ccDescC i k j r*(d+1) := by
    unfold h2QJobDescTime selectorArenaShapeTime h2q3ccDescC
    rw [h2q3cc_coefLen, hi, hk, hj, hr, hd]
    set Q := 9*(r*(i*k)+r*(k*j)+i*j*r)
    set C := 1300+selectorArenaMetadataTime+selectorJobDispatchRowTime+Q
    have h2 : 1300*d ≤ C*d := Nat.mul_le_mul_right d (by omega)
    have h3 : C*(d+1) = C*d+C := by ring
    omega
  have hdescR : ((h2QJobDescTime J : ℕ) : ℝ) ≤
      ((h2q3ccDescC i k j r : ℕ) : ℝ)*((cf : ℝ)*((k : ℝ)^W*(keys : ℝ)^W)) := by
    have h1 : ((h2QJobDescTime J : ℕ) : ℝ) ≤ ((h2q3ccDescC i k j r : ℕ) : ℝ)*((d+1 : ℕ) : ℝ) := by
      exact_mod_cast hdesc
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : (0 : ℝ) ≤ cf := by positivity
    nlinarith
  unfold h2q3ccJobX
  have e1 : J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J =
      (J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101)+(J.p.endAddress+1-J.p.start)+h2QJobDescTime J := rfl
  rw [e1, Nat.cast_add, Nat.cast_add]
  have hcore' : ((J.descriptorFuel+(J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+
      J.p.runtimeCoreFuel J.h J.F+101 : ℕ) : ℝ) ≤ 46*(cf : ℝ)*(k : ℝ)^W*(keys : ℝ)^W := by
    simpa only [hi,hk,hj,hr,hd] using hcore
  push_cast at hspanR hdescR hcore' ⊢
  nlinarith

/-! ## Per-job pieces of the four clocks -/

theorem h2q3cc_X_ge {w : ℕ} (J : SelectorTileScheduledJob w) :
    J.p.runtimeCoreFuel J.h J.F+1101 ≤ h2q3ccJobX J ∧ h2QJobDescTime J ≤ h2q3ccJobX J ∧
      J.p.endAddress+1-J.p.start ≤ h2q3ccJobX J ∧ 1 ≤ h2q3ccJobX J := by
  unfold h2q3ccJobX h2QJobDescTime
  omega

theorem h2q3cc_charge_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    selectorBatchDispatchCharge J.b.count J.fuel ≤ h2q3ccJobX J+(16*w+52)*J.b.count := by
  have hb := h2q3cc_bits_le J.d
  have hm : (16*J.d.bits+52)*J.b.count ≤ (16*w+52)*J.b.count := Nat.mul_le_mul_right _ (by omega)
  have hX := (h2q3cc_X_ge J).1
  unfold selectorBatchDispatchCharge SelectorTileScheduledJob.fuel
  split_ifs <;> omega

theorem h2q3cc_cells_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    h2Q3CJobCells J ≤ h2q3ccJobX J+8*J.b.count+(w+64) := by
  have hb := h2q3cc_bits_le J.d
  have hX := (h2q3cc_X_ge J).2.2.1
  unfold h2Q3CJobCells
  omega

theorem h2q3cc_dense_le {w : ℕ} (J : SelectorTileScheduledJob w) :
    (J.p.rows*J.p.inner)^J.p.depth+(J.p.inner*J.p.cols)^J.p.depth+2*J.b.count+20 ≤
      h2q3ccJobX J+2*J.b.count+0 := by
  unfold h2q3ccJobX
  omega

theorem h2q3cc_sum3 (n : ℕ) (f X C : ℕ → ℕ) (a b : ℕ) (h : ∀ j < n, f j ≤ X j+a*C j+b) :
    ∑ j ∈ Finset.range n, f j ≤
      ∑ j ∈ Finset.range n, X j+a*∑ j ∈ Finset.range n, C j+b*n := by
  calc ∑ j ∈ Finset.range n, f j ≤ ∑ j ∈ Finset.range n, (X j+a*C j+b) :=
        Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj)
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp [mul_comm]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' cost: `h2Q3C_cost`

Every job `j` of group `g` (entry `π`) has work `X_j ≤ fuel_g := ⌊F_π·Dm^δ·keys^W⌋`
(`h2q3cc_job`, the machine coefficient `≤ A_π·Dm^δ`), so `S = Σ_j X_j ≤ K₁·base`
(`h2q3c_denseBase`, `tiles_g = #{j | grpOf j = g}` from `H2Q3CJobs`). With
`cnt = Σ_j count_j = Σ_z |route z| ≤ ⌈rowC⌉·base`, `total ≤ S` and `w ≤ W·(log₂ n+2)`, every clock is
at most `200·Q+10` with `Q = S+(w+1)·(cnt+total+1) ≤ K'·(log₂ n+2)·base ≤ K'·K_L·env`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cc_base_ge_one {N : ℕ} {x : OracleInst} [NeZero x.p]
    (hR : h2Regular N (foldedScratchOracleTask.pars x)) :
    1 ≤ h2q3ccBase (foldedScratchOracleTask.pars x) := by
  obtain ⟨hn2,-,-,hφ,-⟩ := h2q3cc_reg hR
  have hnx : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hE := savedHighSparseRowsExponent_le_read _ hφ
  have hb : fullFoldWitnessBlockExponent < 1 := by unfold fullFoldWitnessBlockExponent; norm_num
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast (show 1 ≤ x.n by omega)
  unfold h2q3ccBase
  rw [hnx]
  have h1 := Real.one_le_rpow hnR (show 0 ≤ savedHighSparsePerTrialReadExponent
    (h2Phase (foldedScratchOracleTask.pars x)) by linarith)
  have h0 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent
    (h2Phase (foldedScratchOracleTask.pars x))) := by positivity
  linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
/-- `h2Q3C_cost` with a fifth conjunct: the row blocks times `w+1` (the binary-search factor of
the `A` panels) fit the envelope. -/
theorem h2Q3C_cost5 (M : H2MMenu) (W : ℕ) : ∃ KB : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (D : H2ADict x hp) (O : H2MOwner D)
      (T : H2QTiles) (grpOf : Fin T.total → Fin O.groups),
      h2Regular M.N (foldedScratchOracleTask.pars x) → H2MInventory M O →
      H2Q3CJobs M O T grpOf → H2Q3CLay W T x hp →
      7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QTileTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      h2QDenseTime T ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  have hAx : ∀ π : Fin M.entries.length, ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (maxInner : ℕ), 1 ≤ D →
      0 < maxInner → (maxInner : ℝ) ≤ D^(M.entries.get π).base.Z →
      (selectorArenaPreparedMachineCoeff (M.entries.get π).base.i (M.entries.get π).base.k
        (M.entries.get π).base.j (M.entries.get π).base.rank
        (selectorHighProductExtra (M.entries.get π).base.i (M.entries.get π).base.k
          (M.entries.get π).base.j (M.entries.get π).base.rank 0)
        (Nat.log (M.entries.get π).base.k maxInner).succ : ℝ) ≤ C*D^(M.entries.get π).base.δ :=
    fun π => selectorArenaPreparedMachineCoeff_le_rpow _ _ _ _ _ _ _
      (M.entries.get π).base.hk (M.entries.get π).base.hZ (M.entries.get π).base.hδ
  choose A hA0 hA using hAx
  let Fπ : Fin M.entries.length → ℝ := fun π =>
    ((46+1000*((M.entries.get π).base.rank+1)^2+h2q3ccDescC (M.entries.get π).base.i
      (M.entries.get π).base.k (M.entries.get π).base.j (M.entries.get π).base.rank : ℕ) : ℝ)*
      A π*((M.entries.get π).base.k : ℝ)^(M.entries.get π).base.W
  have hFπ0 : ∀ π, 0 ≤ Fπ π := fun π => by have := hA0 π; positivity
  let F : ℕ → ℝ := fun i => if h : i < M.entries.length then Fπ ⟨i,h⟩ else 0
  have hF0 : ∀ i, 0 ≤ F i := by
    intro i; simp only [F]; split_ifs
    · exact hFπ0 _
    · exact le_rfl
  obtain ⟨K1,hK1,hD⟩ := h2q3c_denseBase M F hF0
  obtain ⟨KL,hKL⟩ := h2q3cc_logEnv
  set Kr : ℝ := (⌈M.rowC⌉₊ : ℝ) with hKr
  set K' : ℝ := K1+((W : ℝ)+1)*(Kr+K1+1) with hK'
  refine ⟨⌈200*K'*KL⌉₊+10, fun x _ hp D O T grpOf hReg hInv hJobs hLay => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  obtain ⟨hShape,hCard,hCnt⟩ := hJobs
  obtain ⟨-,hw,hwidth,-,-,-,-,-,-,-,hreg⟩ := hLay
  set pars := foldedScratchOracleTask.pars x with hpars
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hD1 : (1 : ℝ) ≤ Dm := one_le_pow₀ (by norm_num)
  let πg : Fin O.groups → Fin M.entries.length := fun g => ⟨O.entry g, hvalid g⟩
  let fu : Fin O.groups → ℕ := fun g =>
    ⌊Fπ (πg g)*Dm^(M.entries.get (πg g)).base.δ*(O.keys g : ℝ)^(M.entries.get (πg g)).base.W⌋₊
  -- per job: `X_j ≤ fuel_g`
  have hjob : ∀ j : Fin T.total, h2q3ccJobX (T.jobs j) ≤ fu (grpOf j) := by
    intro j
    obtain ⟨a, ha, -, hr, hi, hc, hk, hd⟩ := hShape j
    obtain ⟨t, ht, ti, tk, tj, tr, -, -⟩ := h2q3cc_tile M (πg (grpOf j))
    have hlt : O.entry (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ht).1
    have hen : h2Q3CEntry M O (grpOf j) = O.entry (grpOf j) := by
      unfold h2Q3CEntry; simp [hlt]
    rw [hen] at ha
    have hat : a = t := Option.some.inj (ha.symm.trans ht)
    subst hat
    obtain ⟨hkpos, hkcap⟩ := (hEnt (πg (grpOf j))).1 (grpOf j) rfl
    set e := M.entries.get (πg (grpOf j)) with he
    have h1 := h2q3cc_job (T.jobs j) (hr.trans ti) (hi.trans tk) (hc.trans tj) (hk.trans tr)
      hkpos e.base.hk (by rw [hd, tk]) e.base.hLeft e.base.hRight e.base.hOut e.base.hW
      e.base.hRank
    have h2 := hA (πg (grpOf j)) Dm (O.keys (grpOf j)) hD1 hkpos hkcap
    rw [← he] at h2
    apply Nat.le_floor
    refine h1.trans ?_
    have hkW : (0 : ℝ) ≤ (e.base.k : ℝ)^e.base.W := by positivity
    have hkeysW : (0 : ℝ) ≤ (O.keys (grpOf j) : ℝ)^e.base.W := by positivity
    calc _ ≤ ((46+1000*(e.base.rank+1)^2+h2q3ccDescC e.base.i e.base.k e.base.j e.base.rank : ℕ) : ℝ)*
          (A (πg (grpOf j))*Dm^e.base.δ)*(e.base.k : ℝ)^e.base.W*(O.keys (grpOf j) : ℝ)^e.base.W := by
          gcongr
      _ = _ := by simp only [Fπ, ← he]; ring
  -- `S ≤ K₁·base`
  set S := ∑ j ∈ Finset.range T.total, h2q3ccJobX (T.jobs j) with hSdef
  have hS : (S : ℝ) ≤ K1*h2q3ccBase pars := by
    have h1 : S = ∑ j : Fin T.total, h2q3ccJobX (T.jobs j) :=
      (Fin.sum_univ_eq_sum_range (fun j => h2q3ccJobX (T.jobs j)) _).symm
    have h2 : ∑ j : Fin T.total, h2q3ccJobX (T.jobs j) ≤
        ∑ g, (Finset.univ.filter (fun j : Fin T.total => grpOf j = g)).card*fu g := by
      rw [← Finset.sum_fiberwise Finset.univ grpOf]
      refine Finset.sum_le_sum fun g _ => ?_
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin T.total => grpOf j = g), h2q3ccJobX (T.jobs j)
          ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin T.total => grpOf j = g), fu g :=
            Finset.sum_le_sum fun j hj => (Finset.mem_filter.1 hj).2 ▸ hjob j
        _ = _ := by rw [Finset.sum_const, smul_eq_mul]
    have h3 := hD x hp D O (fun g => (Finset.univ.filter (fun j : Fin T.total => grpOf j = g)).card)
      fu hReg hInv (fun g π hπ => by
        have e : πg g = π := Fin.ext hπ
        refine ⟨hCard g (M.entries.get π) (by rw [hπ]; simp), ?_⟩
        have hFe : F π.val = Fπ π := by simp [F, π.isLt]
        rw [hFe]
        have h0 : (0 : ℝ) ≤ Fπ π*Dm^(M.entries.get π).base.δ*
            (O.keys g : ℝ)^(M.entries.get π).base.W :=
          mul_nonneg (mul_nonneg (hFπ0 π) (Real.rpow_nonneg (by positivity) _))
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        show ((⌊Fπ (πg g)*Dm^(M.entries.get (πg g)).base.δ*
          (O.keys g : ℝ)^(M.entries.get (πg g)).base.W⌋₊ : ℕ) : ℝ) ≤ _
        rw [e]
        exact Nat.floor_le h0)
    rw [h1]
    exact (Nat.cast_le.2 h2).trans h3
  -- the counts
  set cnt := ∑ j ∈ Finset.range T.total, (T.jobs j).b.count with hcnt
  have hc : (cnt : ℝ) ≤ Kr*h2q3ccBase pars := by
    have := h2q3cc_incBase M O hReg hInv
    rw [← hCnt] at this
    exact this
  have htot : T.total ≤ S := by
    have := Finset.sum_le_sum (s := Finset.range T.total)
      (fun j _ => (h2q3cc_X_ge (T.jobs j)).2.2.2)
    simpa using this
  set w := T.w with hwdef
  -- the four clocks, in `ℕ`
  have hch := h2q3cc_sum3 T.total (fun j => selectorBatchDispatchCharge (T.jobs j).b.count
    (T.jobs j).fuel) (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) (16*w+52) 0
    (fun j _ => by simpa using h2q3cc_charge_le (T.jobs j))
  have hce := h2q3cc_sum3 T.total (fun j => h2Q3CJobCells (T.jobs j))
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 8 (w+64)
    (fun j _ => h2q3cc_cells_le (T.jobs j))
  have hde := h2q3cc_sum3 T.total (fun j => h2QJobDescTime (T.jobs j))
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 0 0
    (fun j _ => by simpa using (h2q3cc_X_ge (T.jobs j)).2.1)
  have hdn := h2q3cc_sum3 T.total (fun j => ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
      ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20)
    (fun j => h2q3ccJobX (T.jobs j)) (fun j => (T.jobs j).b.count) 2 0
    (fun j _ => h2q3cc_dense_le (T.jobs j))
  simp only [← hSdef, ← hcnt] at hch hce hde hdn
  have hregion : T.hi-T.lo ≤ 2*cnt+(S+8*cnt+(w+64)*T.total) := by
    refine hreg.trans ?_
    unfold h2Q3CRegion
    rw [hwidth]
    exact Nat.add_le_add_left hce _
  set Q := S+(w+1)*(cnt+T.total+1) with hQ
  have eP : (w+1)*(cnt+T.total+1) = w*cnt+w*T.total+w+cnt+T.total+1 := by ring
  have e1 : (16*w+52)*cnt = 16*(w*cnt)+52*cnt := by ring
  have e2 : (w+64)*T.total = w*T.total+64*T.total := by ring
  have hQ1 : 7+∑ j ∈ Finset.range T.total,
      selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel ≤ 200*Q+10 := by omega
  have hQ2 : h2QTileTime T ≤ 200*Q+10 := by
    unfold h2QTileTime; omega
  have hQ3 : h2QDenseTime T ≤ 200*Q+10 := by
    unfold h2QDenseTime
    dsimp only
    omega
  have hQ4 : T.width ≤ 200*Q+10 := by rw [hwidth]; omega
  -- `Q ≤ K'·K_L·env`
  set L := Nat.log 2 (parN pars) with hL
  have hb1 := h2q3cc_base_ge_one hReg
  have hwL : w+1 ≤ (W+1)*(L+2) := by
    have h := hw
    unfold h2WMax at h
    have : (W+1)*(L+2) = W*(Nat.log 2 (parN pars)+2)+(L+2) := by rw [hL]; ring
    omega
  have hwL' : ((w+1 : ℕ) : ℝ) ≤ ((W : ℝ)+1)*((L+2 : ℕ) : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 hwL; push_cast at this ⊢; exact this
  have hL1 : (1 : ℝ) ≤ ((L+2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ L+2 by omega)
  have hbase0 := h2q3cc_base_nonneg pars
  have hEnvL := hKL M.N pars hReg
  have hQr : (Q : ℝ) ≤ K'*KL*(h2Env pars : ℝ) := by
    have hsum : ((cnt+T.total+1 : ℕ) : ℝ) ≤ (Kr+K1+1)*h2q3ccBase pars := by
      have := (Nat.cast_le (α := ℝ)).2 htot
      push_cast; nlinarith
    have hprod : (((w+1)*(cnt+T.total+1) : ℕ) : ℝ) ≤
        (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*((Kr+K1+1)*h2q3ccBase pars) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hwL' hsum (by positivity) (by positivity)
    have hK1L : K1*h2q3ccBase pars ≤ K1*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by
      have : h2q3ccBase pars ≤ ((L+2 : ℕ) : ℝ)*h2q3ccBase pars := by nlinarith
      exact mul_le_mul_of_nonneg_left this hK1
    have hQ' : (Q : ℝ) ≤ K'*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by
      rw [hQ, Nat.cast_add]
      have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
      have hKr0 : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _
      calc (S : ℝ)+(((w+1)*(cnt+T.total+1) : ℕ) : ℝ)
          ≤ K1*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars)+
            (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*((Kr+K1+1)*h2q3ccBase pars) := by linarith
        _ = _ := by rw [hK']; ring
    have hK'0 : 0 ≤ K' := by rw [hK']; have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _; positivity
    calc (Q : ℝ) ≤ K'*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := hQ'
      _ ≤ K'*((KL : ℝ)*(h2Env pars : ℝ)) := mul_le_mul_of_nonneg_left hEnvL hK'0
      _ = _ := by ring
  have hfin : 200*Q+10 ≤ (⌈200*K'*KL⌉₊+10)*(h2Env pars+1) := by
    have h1 : ((200*Q+10 : ℕ) : ℝ) ≤ (((⌈200*K'*KL⌉₊+10)*(h2Env pars+1) : ℕ) : ℝ) := by
      push_cast
      have hc := Nat.le_ceil (200*K'*KL)
      have he0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ) := Nat.cast_nonneg _
      have : 200*(Q : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) := by
        calc 200*(Q : ℝ) ≤ 200*K'*KL*(h2Env pars : ℝ) := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hc he0
      nlinarith
    exact_mod_cast h1
  have hinner : ∀ j : Fin T.total, 1 < (T.jobs j).p.inner := by
    intro j
    obtain ⟨a, ha, -, hr, hi, hc, hk, hd⟩ := hShape j
    obtain ⟨t, ht, ti, tk, tj, tr, -, -⟩ := h2q3cc_tile M (πg (grpOf j))
    have hlt : O.entry (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ht).1
    have hen : h2Q3CEntry M O (grpOf j) = O.entry (grpOf j) := by
      unfold h2Q3CEntry; simp [hlt]
    rw [hen] at ha
    have hat : a = t := Option.some.inj (ha.symm.trans ht)
    subst hat
    rw [hi, tk]
    exact (M.entries.get (πg (grpOf j))).base.hk
  have hRs : ∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth ≤ S := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hi : 1 < (T.jobs j).p.inner := hinner ⟨j, Finset.mem_range.1 hj⟩
    have : (T.jobs j).p.rows^(T.jobs j).p.depth ≤
        ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) _
    unfold h2q3ccJobX
    omega
  have h5 : (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
      (⌈200*K'*KL⌉₊+10)*(h2Env pars+1) := by
    have hle : (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        (w+1)*S := Nat.mul_le_mul_left _ hRs
    have hK'0 : 0 ≤ K' := by rw [hK']; have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _; positivity
    have hr : (((w+1)*S : ℕ) : ℝ) ≤ K'*KL*(h2Env pars : ℝ) := by
      rw [Nat.cast_mul]
      have hW1 : (0 : ℝ) ≤ (W : ℝ)+1 := by positivity
      calc ((w+1 : ℕ) : ℝ)*(S : ℝ) ≤ (((W : ℝ)+1)*((L+2 : ℕ) : ℝ))*(K1*h2q3ccBase pars) :=
            mul_le_mul hwL' hS (Nat.cast_nonneg _) (by positivity)
        _ = (((W : ℝ)+1)*K1)*(((L+2 : ℕ) : ℝ)*h2q3ccBase pars) := by ring
        _ ≤ K'*((KL : ℝ)*(h2Env pars : ℝ)) := by
            refine mul_le_mul ?_ hEnvL (by positivity) hK'0
            rw [hK']
            have : (0 : ℝ) ≤ Kr := Nat.cast_nonneg _
            nlinarith [mul_nonneg hW1 this, mul_nonneg hW1 hK1]
        _ = _ := by ring
    have h1 : (((w+1)*S : ℕ) : ℝ) ≤ (((⌈200*K'*KL⌉₊+10)*(h2Env pars+1) : ℕ) : ℝ) := by
      push_cast
      have hc := Nat.le_ceil (200*K'*KL)
      have he0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
      have hc0 : (0 : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ) := Nat.cast_nonneg _
      have hKL0 : (0 : ℝ) ≤ KL := Nat.cast_nonneg _
      have h0 : 0 ≤ K'*KL*(h2Env pars : ℝ) := by positivity
      have h2 : 200*K'*KL*(h2Env pars : ℝ) ≤ (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) :=
        mul_le_mul_of_nonneg_right hc he0
      have hr' := hr
      push_cast at hr'
      have h3 : (⌈200*K'*KL⌉₊ : ℝ)*(h2Env pars : ℝ) ≤
          ((⌈200*K'*KL⌉₊ : ℝ)+10)*((h2Env pars : ℝ)+1) := by nlinarith
      nlinarith
    exact hle.trans (by exact_mod_cast h1)
  exact ⟨hQ1.trans hfin, hQ2.trans hfin, hQ3.trans hfin, hQ4.trans hfin, h5⟩

theorem h2Q3C_cost_done : stub_pi% @h2Q3C_cost.stmt := by
  intro M W
  obtain ⟨KB, h⟩ := h2Q3C_cost5 M W
  exact ⟨KB, fun x _ hp D O T grpOf h1 h2 h3 h4 => by
    obtain ⟨a, b, c, d, -⟩ := h x hp D O T grpOf h1 h2 h3 h4
    exact ⟨a, b, c, d⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit` math: `h2q3ce_cbound`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3cem_one_or_zero {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (f : ι → ℤ) (hP : ∀ i ∈ s, ∀ i' ∈ s, P i → P i' → i = i') :
    ∑ i ∈ s, (if P i then f i else 0) = 0 ∨ ∃ i ∈ s, P i ∧ ∑ i ∈ s, (if P i then f i else 0) = f i := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i0, hi0, hP0⟩ := h
    right
    refine ⟨i0, hi0, hP0, ?_⟩
    rw [Finset.sum_eq_single_of_mem i0 hi0]
    · simp [hP0]
    · intro i hi hne
      have : ¬ P i := fun hPi => hne (hP i hi i0 hi0 hPi hP0)
      simp [this]
  · left
    push_neg at h
    exact Finset.sum_eq_zero fun i hi => by simp [h i hi]

theorem h2q3cem_val_lt {w : ℕ} (J : SelectorTileScheduledJob w) (k : ℕ) (hk : k < J.b.count) :
    -(2 : ℤ)^(w-1) ≤ (J.A*J.B) (J.rows k) (J.cols k) ∧ (J.A*J.B) (J.rows k) (J.cols k) < (2 : ℤ)^(w-1) := by
  rw [← J.value k hk]
  have h1 := J.b.scaledWord k hk
  have h2 := J.d.divisorPos
  have h3 : (J.b.value k).natAbs ≤ ((J.d.divisor : ℤ)*J.b.value k).natAbs := by
    rw [Int.natAbs_mul]; simp only [Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_left _ h2
  have h4 : ((J.b.value k).natAbs : ℤ) < (2 : ℤ)^(w-1) := lt_of_le_of_lt (by exact_mod_cast h3) h1
  constructor <;> omega

theorem h2q3ce_cbound_done : stub_pi% @h2q3ce_cbound.stmt := by
  intro W R gC M ps lim x _ hp hn source plan b hb mem live r fr J h
  obtain ⟨-, -, -, -, -, hPl, hCo, -, -, hLay, -⟩ := h
  obtain ⟨hJ, hInj, -⟩ := hCo
  have hlen : ∀ j (hj : j < J.T.total), (J.T.jobs j).b.count =
      (h2Q3CJobList J.I.D J.I.il J.T J.sOf J.rb J.cb ⟨j, hj⟩).length := fun j hj =>
    hPl.2.2.2.2.1 ⟨j, hj⟩
  have hbase : ∀ j < J.T.total, (J.T.jobs j).scatter.base = (J.T.stage : ℤ) := fun j hj =>
    (hJ ⟨j, hj⟩).1
  have hreq : ∀ j (hj : j < J.T.total), ∀ k < (J.T.jobs j).b.count,
      (J.T.jobs j).request k = (J.cell j k : ℤ) := fun j hj k hk =>
    ((hJ ⟨j, hj⟩).2.2.2.1 k (by rw [← hlen j hj]; exact hk)).2.2.1
  have hcell : ∀ j (hj : j < J.T.total), ∀ k < (J.T.jobs j).b.count, J.cell j k < J.T.width := fun j hj k hk =>
    ((hJ ⟨j, hj⟩).2.2.2.1 k (by rw [← hlen j hj]; exact hk)).2.2.2.1
  intro c hc
  unfold h2CTarget SelectorTileScheduledJob.contribution
  rw [Finset.sum_sigma']
  have key := h2q3cem_one_or_zero
    ((Finset.range J.T.total).sigma fun j => Finset.range (J.T.jobs j).b.count)
    (fun q : (_ : ℕ) × ℕ => ((J.T.stage : ℤ)+c) = (J.T.jobs q.1).scatter.base+(J.T.jobs q.1).request q.2)
    (fun q => ((J.T.jobs q.1).A*(J.T.jobs q.1).B) ((J.T.jobs q.1).rows q.2) ((J.T.jobs q.1).cols q.2))
    (by
      rintro ⟨j, k⟩ hq ⟨j', k'⟩ hq' h1 h2
      simp only [Finset.mem_sigma, Finset.mem_range] at hq hq'
      simp only at h1 h2
      rw [hbase j hq.1, hreq j hq.1 k hq.2] at h1
      rw [hbase j' hq'.1, hreq j' hq'.1 k' hq'.2] at h2
      have := hInj j hq.1 j' hq'.1 k hq.2 k' hq'.2 (by omega)
      obtain ⟨rfl, rfl⟩ := this
      rfl)
  rcases key with h0 | ⟨⟨j, k⟩, hq, -, hv⟩
  · rw [h0]
    have : (0:ℤ) < (2:ℤ)^(J.T.w-1) := by positivity
    constructor <;> omega
  · rw [hv]
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    exact h2q3cem_val_lt (J.T.jobs j) k hq.2

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: the program and its run

Frame `[b, r, fr]`, `r = [fr_B, ro, N, T3]`.
```
v3 := M(r+2) (N) ; v4 := M(r+3) (T3) ; v5 := M(r+1) (ro) ; v6 := M(v5+2) (ng)
v7 := v3+v6+1 (nb) ; v8 := fr+5 (perm) ; v9 := v8+2·v3 (cnt) ; v10 := v9+v7+1 ; v11 := v4+1 (key)
M(fr..fr+4) := [v10, v5, v3, v4, v8]
radix(v3, v11, 3, v9, v7, v8, 0, 0, 2)      -- sorts the entries by digits [j, s]
v0 := fr
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crSortBody (pR : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 1)) ;;
  .set 6 (M (v 5 +' k 2)) ;; .set 7 (v 3 +' v 6 +' k 1) ;; .set 8 (v 2 +' k 5) ;;
  .set 9 (v 8 +' k 2 *' v 3) ;; .set 10 (v 9 +' v 7 +' k 1) ;; .set 11 (v 4 +' k 1) ;;
  .store (v 2) (v 10) ;; .store (v 2 +' k 1) (v 5) ;; .store (v 2 +' k 2) (v 3) ;;
  .store (v 2 +' k 3) (v 4) ;; .store (v 2 +' k 4) (v 8) ;;
  .call pR [v 3, v 11, k 3, v 9, v 7, v 8, k 0, k 0, k 2] 12 ;;
  .set 0 (v 2)

def h2q3crSortLib (base : ℕ) : Program :=
  [h2q3crSortBody (base+1), h2q3crRadixBody (base+2) (base+3), countSortBody, copyBody]

def h2q3crSortTime (n nb : ℕ) : ℕ := h2q3crRadixTime n 2 nb+400

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3crSort_iends {pR pC pCp : ℕ} (hR : P[pR]? = some (h2q3crRadixBody pC pCp))
    (hC : P[pC]? = some countSortBody) (hCp : P[pCp]? = some copyBody)
    (hd : d+2 ≤ lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {mem : ℕ → ℤ} {live : Set ℤ} {b r fr ro ng N T3 : ℕ} {dig : ℕ → ℕ → ℕ}
    (hroom : fr+5+2*N+(N+ng+1)+1 ≤ lim.space) (h2w : 3 ≤ lim.space)
    (hr3 : r+3 < fr) (hro : ro+2 < fr) (hkey : T3+3*N ≤ fr)
    (m1 : mem (r+1) = ro) (l1 : ((r+1 : ℕ) : ℤ) ∈ live)
    (m2 : mem (r+2) = N) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (m3 : mem (r+3) = T3) (l3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (m4 : mem (ro+2) = ng) (l4 : ((ro+2 : ℕ) : ℤ) ∈ live)
    (hdig : ∀ i < N, ∀ t < 2, ((T3+1+i*3+t : ℕ) : ℤ) ∈ live ∧
      mem (T3+1+i*3+t) = (dig i t : ℤ) ∧ dig i t < N+ng+1) :
    IEnds lim P d (h2q3crSortBody pR) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (h2q3crSortTime N (N+ng+1)) fun σ' r' =>
      σ'.loc 0 = fr ∧ live ⊆ r' ∧ (∀ z < fr, σ'.mem z = mem z) ∧
      σ'.mem fr = ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ) ∧ σ'.mem (fr+1) = ro ∧ σ'.mem (fr+2) = N ∧
      σ'.mem (fr+3) = T3 ∧ σ'.mem (fr+4) = ((fr+5 : ℕ) : ℤ) ∧
      ((fr : ℕ) : ℤ) ∈ r' ∧ ((fr+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+2 : ℕ) : ℤ) ∈ r' ∧
      ((fr+3 : ℕ) : ℤ) ∈ r' ∧ ((fr+4 : ℕ) : ℤ) ∈ r' ∧
      (∃ π : List ℕ, π.Perm (List.range N) ∧ SegN σ'.mem (fr+5) π ∧
        (π.map (l2bkCode (fun i t => if t < 2 then dig i t else 0) (N+ng+1) 2)).Pairwise (· ≤ ·)) ∧
      OracleWalshInitializedRange r' ((fr+5 : ℕ) : ℤ) N := by
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  have hTT : h2q3crSortTime N (N+ng+1) = h2q3crRadixTime N 2 (N+ng+1)+400 := rfl
  generalize hTR : h2q3crRadixTime N 2 (N+ng+1) = TR at hTT
  rw [hTT]
  unfold h2q3crSortBody
  refine IEnds.h2crLd (x := 3) (z := r+2) (w := (N : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply])
    (by lp_side []) (by omega) m2 (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 4) (z := r+3) (w := (T3 : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 5) (z := r+1) (w := (ro : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m1) (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLd (x := 6) (z := ro+2) (w := (ng : ℤ)) (by simp [Expr.val, Op.eval, frame, Function.update_apply]; try (push_cast; ring))
    (by lp_side []) (by omega) (by simpa [Function.update_apply] using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((N+ng+1 : ℕ) : ℤ)) (ESR.addN (a := v 3 +' v 6) (b := k 1) (za := N+ng) (zb := 1)
    (ESR.addN (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
      (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 5) (za := fr) (zb := 5)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5+2*N : ℕ) : ℤ)) (ESR.addN (a := v 8) (b := k 2 *' v 3)
    (za := fr+5) (zb := 2*N) (ESR.var (by simp [frame, Function.update_apply])) (ESR.mulN (a := k 2) (b := v 3) (za := 2) (zb := N)
      (ESR.const (by omega)) (ESR.var (by simp [frame, Function.update_apply])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (ESR.addN (a := v 9 +' v 7) (b := k 1)
    (za := fr+5+2*N+(N+ng+1)) (zb := 1) (ESR.addN (za := fr+5+2*N) (zb := N+ng+1)
      (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
      (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((T3+1 : ℕ) : ℤ)) (ESR.addN (a := v 4) (b := k 1) (za := T3) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr) (z := ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (ESR.var (by simp [frame, Function.update_apply])) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+1) (z := (ro : ℤ)) (ESR.addN (a := v 2) (b := k 1) (za := fr) (zb := 1)
    (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+2) (z := (N : ℤ)) (ESR.addN (a := v 2) (b := k 2) (za := fr)
    (zb := 2) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+3) (z := (T3 : ℤ)) (ESR.addN (a := v 2) (b := k 3) (za := fr)
    (zb := 3) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := fr+4) (z := ((fr+5 : ℕ) : ℤ)) (ESR.addN (a := v 2) (b := k 4) (za := fr)
    (zb := 4) (ESR.var (by simp [frame, Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega))) (ESR.var (by simp [frame, Function.update_apply]))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  have hSame : ∀ z, z < fr → (Function.update (Function.update (Function.update (Function.update
      (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
      (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ)) z = mem z := by
    intro z hz
    simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine IEnds.callG (vals := [(N : ℤ),((T3+1 : ℕ) : ℤ),((3 : ℕ) : ℤ),((fr+5+2*N : ℕ) : ℤ),
    ((N+ng+1 : ℕ) : ℤ),((fr+5 : ℕ) : ℤ),((0 : ℕ) : ℤ),((0 : ℕ) : ℤ),((2 : ℕ) : ℤ)])
    (T' := h2q3crRadixTime N 2 (N+ng+1))
    (R := H2crRadixPost N 2 (fr+5+2*N) (N+ng+1) (fr+5) dig
      (Function.update (Function.update (Function.update (Function.update
        (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
        (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ))
      (insert ((fr+4 : ℕ) : ℤ) (insert ((fr+3 : ℕ) : ℤ) (insert ((fr+2 : ℕ) : ℤ)
        (insert ((fr+1 : ℕ) : ℤ) (insert ((fr : ℕ) : ℤ) live)))))) ?_ ?_ (by omega) ?_ ?_
  · refine h2q3crRadix_imeets' (d := d+1) (p := pR) (pCount := pC) (pCopy := pCp) (np := 2) (n := N)
      (key := T3+1) (stride := 3) (cnt := fr+5+2*N) (nb := N+ng+1) (perm := fr+5) dig hR hC hCp
      (by omega) hsw (hW 2 (by omega)) (by omega) (hW 3 (by omega)) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi t ht
      obtain ⟨-, h1, -⟩ := hdig i hi t ht
      show (Function.update (Function.update (Function.update (Function.update (Function.update mem fr _) (fr+1) _) (fr+2) _) (fr+3) _) (fr+4) _) _ = _
      rw [hSame _ (by omega)]; exact h1
    · intro i hi t ht
      exact (hdig i hi t ht).2.2
    · intro i hi t ht
      obtain ⟨h0, -, -⟩ := hdig i hi t ht
      simp only [Set.mem_insert_iff]
      right; right; right; right; right; exact h0
  · simp only [List.forall₂_cons, List.Forall₂.nil, and_true]
    refine ⟨ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]),
      ESR.const (by omega), ESR.var (by simp [frame, Function.update_apply]),
      ESR.var (by simp [frame, Function.update_apply]), ESR.var (by simp [frame, Function.update_apply]),
      ESR.const (by omega), ESR.const (by omega), ESR.const (by omega)⟩
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Expr.cost]
    omega
  · intro ret μ' r' hRet σ' hl hy hm
    obtain ⟨-, hπ, y1, y2, y3, y4⟩ := hRet
    have e2 : σ'.loc 2 = fr := by rw [hy 2 (by norm_num)]; simp [frame, Function.update_apply]
    have hlive : live ⊆ r' := fun z hz => y3 (by
      simp only [Set.mem_insert_iff]; right; right; right; right; right; exact hz)
    have hpre : ∀ z < fr+5, μ' z = (Function.update (Function.update (Function.update (Function.update
        (Function.update mem fr ((fr+5+2*N+(N+ng+1)+1 : ℕ) : ℤ)) (fr+1) (ro : ℤ)) (fr+2) (N : ℤ))
        (fr+3) (T3 : ℤ)) (fr+4) ((fr+5 : ℕ) : ℤ)) z := fun z hz => y1 z hz
    refine IEnds.set trivial (reads_reg (by decide)) (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega) ?_
    refine ⟨by simp [Expr.val, e2], hlive, fun z hz => ?_, ?_, ?_, ?_, ?_, ?_, y3 (by simp), y3 (by simp),
      y3 (by simp), y3 (by simp), y3 (by simp), ?_, ?_⟩
    · show σ'.mem z = mem z
      rw [hm, hpre z (by omega), hSame z hz]
    · show σ'.mem fr = _
      rw [hm, hpre fr (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+1) = _
      rw [hm, hpre (fr+1) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+2) = _
      rw [hm, hpre (fr+2) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+3) = _
      rw [hm, hpre (fr+3) (by omega)]; simp [Function.update_apply]
    · show σ'.mem (fr+4) = _
      rw [hm, hpre (fr+4) (by omega)]; simp [Function.update_apply]
    · rw [hm] at *
      exact hπ
    · exact y4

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
# H2 / Q3, c1' `rows`, B3: the sequences of the scan

For the sorted entries `k < N` with group `sq k` and word id `wq k`: the group start `gst`, the
row `row` and the block start `bst` of entry `k`, with their basic facts (`sq` is monotone).
-/

namespace APSPResearch
namespace Frontier

noncomputable section

section
variable (sq : ℕ → ℕ) (wq : ℕ → ℤ)

def h2q3crsGst : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) = sq k then h2q3crsGst k else k+1

def h2q3crsRow : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) ≠ sq k then 0 else if wq (k+1) ≠ wq k then h2q3crsRow k + 1 else h2q3crsRow k

def h2q3crsBst : ℕ → ℕ
  | 0 => 0
  | k+1 => if sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k then k+1 else h2q3crsBst k

/-- Entry `k` opens a new group. -/
def h2q3crsNg (k : ℕ) : Prop := k = 0 ∨ sq k ≠ sq (k-1)
/-- Entry `k` opens a new block (row). -/
def h2q3crsBlk (k : ℕ) : Prop := h2q3crsNg sq k ∨ wq k ≠ wq (k-1)

end

section
variable {sq : ℕ → ℕ} {wq : ℕ → ℤ} {N : ℕ}


theorem h2q3crsGst_succ (k : ℕ) : h2q3crsGst sq (k+1) = if sq (k+1) = sq k then h2q3crsGst sq k else k+1 := rfl
theorem h2q3crsRow_succ (k : ℕ) : h2q3crsRow sq wq (k+1) = if sq (k+1) ≠ sq k then 0 else if wq (k+1) ≠ wq k then h2q3crsRow sq wq k + 1 else h2q3crsRow sq wq k := rfl
theorem h2q3crsBst_succ (k : ℕ) : h2q3crsBst sq wq (k+1) = if sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k then k+1 else h2q3crsBst sq wq k := rfl

theorem h2q3crsNg_succ (k : ℕ) : h2q3crsNg sq (k+1) ↔ sq (k+1) ≠ sq k := by
  simp [h2q3crsNg]

theorem h2q3crsBlk_succ (k : ℕ) : h2q3crsBlk sq wq (k+1) ↔ sq (k+1) ≠ sq k ∨ wq (k+1) ≠ wq k := by
  simp [h2q3crsBlk, h2q3crsNg]

theorem h2q3crsGst_le (k : ℕ) : h2q3crsGst sq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsGst]
  | succ k ih => simp only [h2q3crsGst_succ]; split_ifs <;> omega

theorem h2q3crsGst_sq (k : ℕ) : sq (h2q3crsGst sq k) = sq k := by
  induction k with
  | zero => simp [h2q3crsGst]
  | succ k ih => simp only [h2q3crsGst_succ]; split_ifs with h <;> simp [h, ih]

theorem h2q3crsRow_add (k : ℕ) : h2q3crsRow sq wq k + h2q3crsGst sq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsRow, h2q3crsGst]
  | succ k ih => simp only [h2q3crsRow_succ, h2q3crsGst_succ]; split_ifs <;> omega

theorem h2q3crsBst_le (k : ℕ) : h2q3crsBst sq wq k ≤ k := by
  induction k with
  | zero => simp [h2q3crsBst]
  | succ k ih => simp only [h2q3crsBst_succ]; split_ifs <;> omega

theorem h2q3crsBst_props (k : ℕ) : sq (h2q3crsBst sq wq k) = sq k ∧ wq (h2q3crsBst sq wq k) = wq k ∧
    h2q3crsRow sq wq (h2q3crsBst sq wq k) = h2q3crsRow sq wq k ∧
    h2q3crsGst sq (h2q3crsBst sq wq k) = h2q3crsGst sq k ∧ h2q3crsBlk sq wq (h2q3crsBst sq wq k) := by
  induction k with
  | zero => simp [h2q3crsBst, h2q3crsBlk, h2q3crsNg]
  | succ k ih =>
    obtain ⟨a, b, c, d, e⟩ := ih
    simp only [h2q3crsBst_succ, h2q3crsRow_succ, h2q3crsGst_succ]
    by_cases h1 : sq (k+1) ≠ sq k
    · simp [h1, h2q3crsBlk, h2q3crsNg, h2q3crsRow_succ, h2q3crsGst_succ]
    · push Not at h1
      by_cases h2 : wq (k+1) ≠ wq k
      · simp [h1, h2, h2q3crsBlk, h2q3crsNg, h2q3crsRow_succ, h2q3crsGst_succ]
      · push Not at h2
        simp [h1, h2, a, b, c, d, e, h2q3crsRow_succ, h2q3crsGst_succ]

theorem h2q3crsGst_same (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsGst sq a = h2q3crsGst sq k := by
  intro k
  induction k with
  | zero => intro _ a ha _; obtain rfl : a = 0 := by omega
            rfl
  | succ k ih =>
    intro hk a ha hs
    by_cases hae : a = k+1
    · rw [hae]
    · have hak : a ≤ k := by omega
      by_cases h : sq (k+1) = sq k
      · have := ih (by omega) a hak (by rw [hs, h])
        rw [this]; simp only [h2q3crsGst_succ]; simp [h]
      · exfalso
        have h1 := hm a k hak (by omega)
        have h2 := hm k (k+1) (by omega) hk
        omega

theorem h2q3crsGst_min (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsGst sq k ≤ a := by
  intro k hk a ha hs
  rw [← h2q3crsGst_same hm k hk a ha hs]
  exact h2q3crsGst_le a

theorem h2q3crsRow_mono (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) :
    ∀ k, k < N → ∀ a ≤ k, sq a = sq k → h2q3crsRow sq wq a ≤ h2q3crsRow sq wq k := by
  intro k
  induction k with
  | zero => intro _ a ha _; obtain rfl : a = 0 := by omega
            exact le_rfl
  | succ k ih =>
    intro hk a ha hs
    by_cases hae : a = k+1
    · rw [hae]
    · have hak : a ≤ k := by omega
      by_cases h : sq (k+1) = sq k
      · have := ih (by omega) a hak (by rw [hs, h])
        simp only [h2q3crsRow_succ]; split_ifs <;> omega
      · exfalso
        have h1 := hm a k hak (by omega)
        have h2 := hm k (k+1) (by omega) hk
        omega

/-- Address `A i` of the row of entry `i` within the representatives table. -/
theorem h2q3crsA_lt (hm : ∀ i j, i ≤ j → j < N → sq i ≤ sq j) {i k : ℕ} (hik : i < k) (hk : k < N)
    (hb : h2q3crsBlk sq wq k) :
    h2q3crsGst sq i + h2q3crsRow sq wq i < h2q3crsGst sq k + h2q3crsRow sq wq k := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  rw [h2q3crsBlk_succ] at hb
  have hi := h2q3crsRow_add (sq := sq) (wq := wq) i
  have hr := h2q3crsRow_add (sq := sq) (wq := wq) (k+1)
  have hgs := h2q3crsGst_sq (sq := sq) (k+1)
  have hmk := hm k (k+1) (by omega) hk
  by_cases hsi : sq i = sq (k+1)
  · have h : sq (k+1) = sq k := by
      have h1 := hm i k (by omega) (by omega)
      omega
    have e1 := h2q3crsGst_same hm (k+1) hk i (by omega) hsi
    have e2 := h2q3crsRow_mono (wq := wq) hm k (by omega) i (by omega) (by omega)
    have hw' : wq (k+1) ≠ wq k := by tauto
    have hg := h2q3crsGst_succ (sq := sq) k
    have hw := h2q3crsRow_succ (sq := sq) (wq := wq) k
    rw [if_pos h] at hg
    rw [if_neg (by simpa using h), if_pos hw'] at hw
    omega
  · have hik' := hm i (k+1) (by omega) hk
    have hlt : i < h2q3crsGst sq (k+1) := by
      by_contra hc
      have := hm (h2q3crsGst sq (k+1)) i (by omega) (by omega)
      omega
    omega

theorem h2q3crsRow_cover : ∀ k, ∀ p ≤ h2q3crsRow sq wq k, ∃ i ≤ k, sq i = sq k ∧
    h2q3crsRow sq wq i = p ∧ h2q3crsGst sq i = h2q3crsGst sq k := by
  intro k
  induction k with
  | zero => intro p hp; simp [h2q3crsRow] at hp; exact ⟨0, le_rfl, rfl, by simp [h2q3crsRow, hp], rfl⟩
  | succ k ih =>
    intro p hp
    simp only [h2q3crsRow_succ]at hp
    by_cases h1 : sq (k+1) ≠ sq k
    · simp only [h1, ne_eq, not_false_eq_true, ite_true] at hp
      refine ⟨k+1, le_rfl, rfl, ?_, rfl⟩
      simp only [h2q3crsRow_succ]; simp [h1]; omega
    · push Not at h1
      by_cases h2 : wq (k+1) ≠ wq k
      · simp only [h1, ne_eq, not_true_eq_false, ite_false, h2, not_false_eq_true, ite_true] at hp
        by_cases hpe : p = h2q3crsRow sq wq k + 1
        · refine ⟨k+1, le_rfl, rfl, ?_, rfl⟩
          simp only [h2q3crsRow_succ]; simp [h1, h2, hpe]
        · obtain ⟨i, hi, e1, e2, e3⟩ := ih p (by omega)
          refine ⟨i, by omega, by rw [e1, h1], e2, ?_⟩
          rw [e3]; simp only [h2q3crsGst_succ]; simp [h1]
      · push Not at h2
        simp only [h1, ne_eq, not_true_eq_false, ite_false, h2, not_true_eq_false, ite_false] at hp
        obtain ⟨i, hi, e1, e2, e3⟩ := ih p hp
        refine ⟨i, by omega, by rw [e1, h1], e2, ?_⟩
        rw [e3]; simp only [h2q3crsGst_succ]; simp [h1]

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
# H2 / Q3, c1' `rows`, B3: the memory model of the scan

`h2q3crsMem` is the memory after `k` entries as the exact chain of updates the program performs
(group start, new block, tail). `H2q3crsInv` is what these updates establish.
-/

namespace APSPResearch
namespace Frontier

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical

structure H2q3crsCfg where
  rowT : ℕ
  Wb : ℕ
  Ib : ℕ
  sq : ℕ → ℕ
  zq : ℕ → ℕ
  wq : ℕ → ℤ

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

abbrev g (k : ℕ) : ℕ := h2q3crsGst c.sq k
abbrev r (k : ℕ) : ℕ := h2q3crsRow c.sq c.wq k
abbrev A (k : ℕ) : ℕ := c.g k + c.r k

/-- Group start stores. -/
def gStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  if h2q3crsNg c.sq k then
    Function.update (Function.update m (c.rowT+4*c.sq k) ((c.Wb+k : ℕ) : ℤ))
      (c.rowT+4*c.sq k+2) ((c.Ib+2*k : ℕ) : ℤ)
  else m

/-- New block store. -/
def nStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  if h2q3crsBlk c.sq c.wq k then Function.update m (c.Wb+c.A k) (c.zq k : ℤ) else m

/-- The tail stores. -/
def tStep (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update m (c.Ib+2*k) (c.zq k : ℤ))
    (c.Ib+2*k+1) (c.r k : ℤ)) (c.rowT+4*c.sq k+1) ((c.r k+1 : ℕ) : ℤ))
    (c.rowT+4*c.sq k+3) ((k+1-c.g k : ℕ) : ℤ)

def step (k : ℕ) (m : ℕ → ℤ) : ℕ → ℤ := c.tStep k (c.nStep k (c.gStep k m))

def mem (m0 : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => m0
  | k+1 => c.step k (mem m0 k)

/-- What the first `k` steps establish. -/
def Inv (m : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ i < k, m (c.Ib+2*i) = (c.zq i : ℤ) ∧ m (c.Ib+2*i+1) = (c.r i : ℤ)) ∧
  (∀ i < k, m (c.Wb+c.A i) = (c.zq (h2q3crsBst c.sq c.wq i) : ℤ)) ∧
  (∀ i < k, (i+1 = k ∨ c.sq (i+1) ≠ c.sq i) →
    m (c.rowT+4*c.sq i) = ((c.Wb+c.g i : ℕ) : ℤ) ∧ m (c.rowT+4*c.sq i+1) = ((c.r i+1 : ℕ) : ℤ) ∧
    m (c.rowT+4*c.sq i+2) = ((c.Ib+2*c.g i : ℕ) : ℤ) ∧ m (c.rowT+4*c.sq i+3) = ((i+1-c.g i : ℕ) : ℤ))

theorem Inv_zero (m : ℕ → ℤ) : c.Inv m 0 := ⟨fun i hi => by omega, fun i hi => by omega,
  fun i hi => by omega⟩

variable {c} {ng N : ℕ}

theorem step_old {k : ℕ} {m : ℕ → ℤ} {x : ℕ} (h1 : h2q3crsNg c.sq k → x ≠ c.rowT+4*c.sq k)
    (h2 : x ≠ c.rowT+4*c.sq k+1) (h3 : h2q3crsNg c.sq k → x ≠ c.rowT+4*c.sq k+2) (h4 : x ≠ c.rowT+4*c.sq k+3)
    (h5 : h2q3crsBlk c.sq c.wq k → x ≠ c.Wb+c.A k) (h6 : x ≠ c.Ib+2*k) (h7 : x ≠ c.Ib+2*k+1) :
    c.step k m x = m x := by
  by_cases hn : h2q3crsNg c.sq k <;> by_cases hb : h2q3crsBlk c.sq c.wq k <;>
    simp only [step, tStep, nStep, gStep, hn, hb, ite_true, ite_false, Function.update_apply] <;>
    (try have h5' := h5 hb) <;> (try have h1' := h1 hn) <;> (try have h3' := h3 hn) <;>
    split_ifs <;> first | rfl | omega

theorem step_t1 (k : ℕ) (m : ℕ → ℤ) : c.step k m (c.rowT+4*c.sq k+1) = ((c.r k+1 : ℕ) : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_t3 (k : ℕ) (m : ℕ → ℤ) : c.step k m (c.rowT+4*c.sq k+3) = ((k+1-c.g k : ℕ) : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_i0 (k : ℕ) (m : ℕ → ℤ) (hb : c.Ib+2*k ≠ c.rowT+4*c.sq k+1)
    (hb' : c.Ib+2*k ≠ c.rowT+4*c.sq k+3) : c.step k m (c.Ib+2*k) = (c.zq k : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_i1 (k : ℕ) (m : ℕ → ℤ) (hb : c.Ib+2*k+1 ≠ c.rowT+4*c.sq k+1)
    (hb' : c.Ib+2*k+1 ≠ c.rowT+4*c.sq k+3) : c.step k m (c.Ib+2*k+1) = (c.r k : ℤ) := by
  unfold step tStep; simp only [Function.update_apply]
  split_ifs <;> first | rfl | omega

theorem step_w {k : ℕ} (m : ℕ → ℤ) (hk : h2q3crsBlk c.sq c.wq k)
    (h1 : c.Wb+c.A k ≠ c.rowT+4*c.sq k+1) (h3 : c.Wb+c.A k ≠ c.rowT+4*c.sq k+3)
    (h6 : c.Wb+c.A k ≠ c.Ib+2*k) (h7 : c.Wb+c.A k ≠ c.Ib+2*k+1) :
    c.step k m (c.Wb+c.A k) = (c.zq k : ℤ) := by
  unfold step tStep nStep gStep
  simp only [Function.update_apply, if_pos hk]
  split_ifs <;> first | rfl | omega

theorem step_g {k : ℕ} (m : ℕ → ℤ) (hk : h2q3crsNg c.sq k)
    (h1 : c.rowT+4*c.sq k ≠ c.Ib+2*k) (h2 : c.rowT+4*c.sq k ≠ c.Ib+2*k+1)
    (h3 : c.rowT+4*c.sq k ≠ c.Wb+c.A k) (h4 : c.rowT+4*c.sq k+2 ≠ c.Ib+2*k)
    (h5 : c.rowT+4*c.sq k+2 ≠ c.Ib+2*k+1) (h6 : c.rowT+4*c.sq k+2 ≠ c.Wb+c.A k)
    (hA : c.A k = k) (hg : c.g k = k) :
    c.step k m (c.rowT+4*c.sq k) = ((c.Wb+c.g k : ℕ) : ℤ) ∧
    c.step k m (c.rowT+4*c.sq k+2) = ((c.Ib+2*c.g k : ℕ) : ℤ) := by
  have hb : h2q3crsBlk c.sq c.wq k := Or.inl hk
  unfold step tStep nStep gStep
  simp only [Function.update_apply, if_pos hk, if_pos hb]
  constructor <;> split_ifs <;> first | rfl | omega


theorem ng_eq {k : ℕ} (hk : h2q3crsNg c.sq k) : c.g k = k ∧ c.r k = 0 := by
  rcases k with _ | k
  · simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst, h2q3crsRow]
  · rw [h2q3crsNg_succ] at hk
    simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, hk]

theorem notblk {k : ℕ} (hk : ¬ h2q3crsBlk c.sq c.wq (k+1)) :
    c.sq (k+1) = c.sq k ∧ c.g (k+1) = c.g k ∧ c.r (k+1) = c.r k ∧
    h2q3crsBst c.sq c.wq (k+1) = h2q3crsBst c.sq c.wq k := by
  rw [h2q3crsBlk_succ] at hk
  push Not at hk
  simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, h2q3crsBst_succ, hk]

theorem blk_bst {k : ℕ} (hk : h2q3crsBlk c.sq c.wq k) : h2q3crsBst c.sq c.wq k = k := by
  rcases k with _ | k
  · simp [h2q3crsBst]
  · rw [h2q3crsBlk_succ] at hk
    simp [h2q3crsBst_succ, hk]

theorem ng_succ {k : ℕ} (hk : ¬ h2q3crsNg c.sq (k+1)) : c.sq (k+1) = c.sq k ∧ c.g (k+1) = c.g k := by
  rw [h2q3crsNg_succ] at hk
  push Not at hk
  simp [H2q3crsCfg.g, h2q3crsGst_succ, hk]

variable (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
  (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)

include hm hsn hRW hWI in
theorem Inv_step {k : ℕ} (hk : k < N) {m : ℕ → ℤ} (h : c.Inv m k) : c.Inv (c.step k m) (k+1) := by
  obtain ⟨I1, I2, I3⟩ := h
  have hsk := hsn k hk
  have hAi : ∀ i, c.A i ≤ i := fun i => by
    have := h2q3crsRow_add (sq := c.sq) (wq := c.wq) i
    simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hAk' := hAi k
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have o := I1 i hi
      have hAi' := hAi i
      refine ⟨?_, ?_⟩
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o.1
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o.2
    · exact ⟨c.step_i0 i m (by omega) (by omega), c.step_i1 i m (by omega) (by omega)⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have o := I2 i hi
      have hAi' := hAi i
      rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega)
        (fun hb => by have := h2q3crsA_lt (wq := c.wq) hm hi hk hb; simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r]; omega)
        (by omega) (by omega)]
      exact o
    · by_cases hb : h2q3crsBlk c.sq c.wq i
      · rw [c.step_w m hb (by omega) (by omega) (by omega) (by omega), blk_bst hb]
      · rcases i with _ | i
        · exact absurd (Or.inl (Or.inl rfl)) hb
        · obtain ⟨e1, e2, e3, e4⟩ := notblk hb
          have eA : c.A (i+1) = c.A i := by simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
          rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun hb' => absurd hb' hb) (by omega) (by omega)]
          rw [eA, e4]
          exact I2 i (by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · have hc' : c.sq (i+1) ≠ c.sq i := by
        rcases hc with hc | hc
        · omega
        · exact hc
      obtain ⟨o0, o1, o2, o3⟩ := I3 i hi (Or.inr hc')
      have h1 := hm i (i+1) (by omega) (by omega)
      have h2 := hm (i+1) k (by omega) hk
      have hsi := hsn i (by omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o0
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o1
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o2
      · rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (by omega)]; exact o3
    · refine ⟨?_, c.step_t1 i m, ?_, c.step_t3 i m⟩
      · by_cases hn : h2q3crsNg c.sq i
        · obtain ⟨hg, hr⟩ := ng_eq hn
          have hA : c.A i = i := by simp only [H2q3crsCfg.A]; omega
          exact (c.step_g m hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hA hg).1
        · rcases i with _ | i
          · exact absurd (Or.inl rfl) hn
          · obtain ⟨e1, e2⟩ := ng_succ hn
            obtain ⟨o0, -, -, -⟩ := I3 i (by omega) (Or.inl rfl)
            rw [c.step_old (fun h => absurd h hn) (by omega) (fun h => absurd h hn) (by omega) (fun _ => by omega) (by omega) (by omega)]
            rw [e1, e2]; exact o0
      · by_cases hn : h2q3crsNg c.sq i
        · obtain ⟨hg, hr⟩ := ng_eq hn
          have hA : c.A i = i := by simp only [H2q3crsCfg.A]; omega
          exact (c.step_g m hn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hA hg).2
        · rcases i with _ | i
          · exact absurd (Or.inl rfl) hn
          · obtain ⟨e1, e2⟩ := ng_succ hn
            obtain ⟨-, -, o2, -⟩ := I3 i (by omega) (Or.inl rfl)
            rw [c.step_old (fun h => absurd h hn) (by omega) (fun h => absurd h hn) (by omega) (fun _ => by omega) (by omega) (by omega)]
            rw [e1, e2]; exact o2

include hm hsn hRW hWI in
theorem Inv_mem (m0 : ℕ → ℤ) : ∀ k ≤ N, c.Inv (c.mem m0 k) k := by
  intro k
  induction k with
  | zero => intro _; exact c.Inv_zero _
  | succ k ih => intro hk; exact Inv_step hm hsn hRW hWI (by omega) (ih (by omega))


/-- The cells the scan has written are in the reads set. -/
def TInv (r : Set ℤ) (k : ℕ) : Prop :=
  (∀ i < k, ((c.Ib+2*i : ℕ) : ℤ) ∈ r ∧ ((c.Ib+2*i+1 : ℕ) : ℤ) ∈ r) ∧
  (∀ i < k, ((c.Wb+c.A i : ℕ) : ℤ) ∈ r) ∧
  (∀ i < k, ∀ t < 4, ((c.rowT+4*c.sq i+t : ℕ) : ℤ) ∈ r)

theorem TInv_zero (r : Set ℤ) : c.TInv r 0 := ⟨fun i hi => by omega, fun i hi => by omega,
  fun i hi => by omega⟩

theorem TInv_step {k : ℕ} {r r' : Set ℤ} (h : c.TInv r k) (hr : r ⊆ r')
    (h1 : ((c.Ib+2*k : ℕ) : ℤ) ∈ r') (h2 : ((c.Ib+2*k+1 : ℕ) : ℤ) ∈ r')
    (h3 : h2q3crsBlk c.sq c.wq k → ((c.Wb+c.A k : ℕ) : ℤ) ∈ r')
    (h4 : ∀ t < 4, ((c.rowT+4*c.sq k+t : ℕ) : ℤ) ∈ r') : c.TInv r' (k+1) := by
  obtain ⟨T1, T2, T3⟩ := h
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ⟨hr (T1 i hi).1, hr (T1 i hi).2⟩
    · exact ⟨h1, h2⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hr (T2 i hi)
    · by_cases hb : h2q3crsBlk c.sq c.wq i
      · exact h3 hb
      · rcases i with _ | i
        · exact absurd (Or.inl (Or.inl rfl)) hb
        · obtain ⟨e1, e2, e3, e4⟩ := notblk hb
          have eA : c.A (i+1) = c.A i := by simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
          rw [eA]; exact hr (T2 i (by omega))
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact fun t ht => hr (T3 i hi t ht)
    · exact h4

end H2q3crsCfg

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the scan program and its fragments

Frame `[b, r, fr]`, `r = [fr_C, ro, N, T3, permT]`. Registers: `3 N, 4 T3, 5 permT, 6 ro, 7 ng,
8 rd, 9 dsc, 10 widTab, 11 rowT, 12 Wb, 13 Ib, 14 rec`, loop `15 k`, `16 gs, 17 rows, 18 ps+1,
19 pw`, entry `20 j, 21 z, 22 s, 23 w, 24 s+1`.
```
for k < N: j := M(permT+k) ; z := M(T3+3j) ; s := M(T3+3j+2) ; w := M(widTab+z) ; s1 := s+1
  if s1 = ps1 then (if w = pw then skip else NB) else (G ; NB)
  tail
G  : gs := k ; rows := 0 ; ps1 := s1 ; M(rowT+4s) := Wb+k ; M(rowT+4s+2) := Ib+2k
NB : M(Wb+gs+rows) := z ; rows++
tail: M(Ib+2k) := z ; M(Ib+2k+1) := rows-1 ; M(rowT+4s+1) := rows ; M(rowT+4s+3) := k+1-gs ; pw := w
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crsNB : Stmt :=
  .store (v 12 +' v 16 +' v 17) (v 21) ;; .set 17 (v 17 +' k 1)

def h2q3crsG : Stmt :=
  .set 16 (v 15) ;; .set 17 (k 0) ;; .set 18 (v 24) ;;
  .store (v 11 +' k 4 *' v 22) (v 12 +' v 15) ;;
  .store (v 11 +' k 4 *' v 22 +' k 2) (v 13 +' k 2 *' v 15)

def h2q3crsTail : Stmt :=
  .store (v 13 +' k 2 *' v 15) (v 21) ;; .store (v 13 +' k 2 *' v 15 +' k 1) (v 17 -' k 1) ;;
  .store (v 11 +' k 4 *' v 22 +' k 1) (v 17) ;;
  .store (v 11 +' k 4 *' v 22 +' k 3) (v 15 +' k 1 -' v 16) ;; .set 19 (v 23)

def h2q3crsLoads : Stmt :=
  .set 20 (M (v 5 +' v 15)) ;; .set 21 (M (v 4 +' k 3 *' v 20)) ;;
  .set 22 (M (v 4 +' k 3 *' v 20 +' k 2)) ;; .set 23 (M (v 10 +' v 21)) ;; .set 24 (v 22 +' k 1)

def h2q3crsIte : Stmt :=
  .ite (v 24 =' v 18) (.ite (v 23 =' v 19) .skip h2q3crsNB) (h2q3crsG ;; h2q3crsNB)

def h2q3crsBody : Stmt := h2q3crsLoads ;; h2q3crsIte ;; h2q3crsTail

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.h2crIteEq {σ : State} {r : Set ℤ} {T : ℕ} {a b : Expr} {s₁ s₂ : Stmt}
    {Q : State → Set ℤ → Prop} {za zb : ℤ} (ha : ESR lim σ r a za) (hb : ESR lim σ r b zb)
    (h₁ : za = zb → IEnds lim P d s₁ σ r (T-(a.cost+b.cost+2)) Q)
    (h₂ : ¬ za = zb → IEnds lim P d s₂ σ r (T-(a.cost+b.cost+2)) Q) (hT : a.cost+b.cost+2 ≤ T) :
    IEnds lim P d (.ite (a =' b) s₁ s₂) σ r T Q := by
  refine IEnds.ite ⟨ha.1,hb.1⟩ ⟨ha.2.2,hb.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp only [Cond.cost]; omega)
  · have : za = zb := by have := hc; simp only [Cond.Holds] at this; rw [ha.2.1,hb.2.1] at this; exact this
    simpa only [Cond.cost] using h₁ this
  · have : ¬ za = zb := by
      intro h; apply hc; simp only [Cond.Holds]; rw [ha.2.1,hb.2.1]; exact h
    simpa only [Cond.cost] using h₂ this

theorem h2q3crsNB_iends {σ : State} {r : Set ℤ} {Wb gs rows z : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h12 : σ.loc 12 = Wb) (h16 : σ.loc 16 = gs) (h17 : σ.loc 17 = rows) (h21 : σ.loc 21 = z)
    (hb : Wb+gs+rows < lim.space) :
    IEnds lim P d h2q3crsNB σ r 40 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 17 ((rows+1 : ℕ) : ℤ),
        Function.update σ.mem (Wb+gs+rows) (z : ℤ)⟩ ∧ r' = insert ((Wb+gs+rows : ℕ) : ℤ) r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsNB
  refine IEnds.h2crStore (b := Wb+gs+rows) (z := (z : ℤ))
    (ESR.addN (a := v 12 +' v 16) (b := v 17) (za := Wb+gs) (zb := rows)
      (ESR.addN (ESR.var h12) (ESR.var h16) (hW _ (by omega))) (ESR.var h17) (hW _ (by omega)))
    (ESR.var h21) hb (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((rows+1 : ℕ) : ℤ)) (ESR.addN (a := v 17) (b := k 1) (za := rows) (zb := 1)
    (ESR.var (by simpa using h17)) (ESR.const (by omega)) (hW _ (by omega))) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem IEnds.h2crStoreL {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z) (hb : b < lim.space)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha.1 he.1 ?_ ha.2.2 he.2.2 hT ?_
  · rw [ha.2.1]; exact ⟨Int.natCast_nonneg b, by exact_mod_cast hb⟩
  · rw [ha.2.1, he.2.1, Int.toNat_natCast]
    exact h

theorem h2q3crsG_iends {σ : State} {r : Set ℤ} {rowT Wb Ib kk s : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (h11 : σ.loc 11 = rowT) (h12 : σ.loc 12 = Wb) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk)
    (h22 : σ.loc 22 = s) (h24 : σ.loc 24 = ((s+1 : ℕ) : ℤ))
    (h4 : 4 ≤ lim.space) (hb : rowT+4*s+2 < lim.space) (hb2 : Wb+kk < lim.space) (hb3 : Ib+2*kk < lim.space) :
    IEnds lim P d h2q3crsG σ r 60 fun σ' r' =>
      σ' = ⟨Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ),
        Function.update (Function.update σ.mem (rowT+4*s) ((Wb+kk : ℕ) : ℤ)) (rowT+4*s+2) ((Ib+2*kk : ℕ) : ℤ)⟩ ∧
      r' = insert ((rowT+4*s+2 : ℕ) : ℤ) (insert ((rowT+4*s : ℕ) : ℤ) r) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsG
  refine IEnds.h2crSetE (z := (kk : ℤ)) (ESR.var h15) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (z := ((s+1 : ℕ) : ℤ)) (ESR.var (by simpa [Function.update_apply] using h24))
    (by simp only [Expr.cost]; omega) ?_
  have e11 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 11 = rowT := by
    simp [Function.update_apply, h11]
  have e12 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 12 = Wb := by
    simp [Function.update_apply, h12]
  have e13 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 13 = Ib := by
    simp [Function.update_apply, h13]
  have e15 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 15 = kk := by
    simp [Function.update_apply, h15]
  have e22 : (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 22 = s := by
    simp [Function.update_apply, h22]
  have a1 : ∀ (σ1 : State), σ1.loc 11 = rowT → σ1.loc 22 = s →
      ESR lim σ1 r (v 11 +' k 4 *' v 22) ((rowT+4*s : ℕ) : ℤ) := fun σ1 h1 h2 =>
    ESR.addN (ESR.var h1) (ESR.mulN (ESR.const (by omega)) (ESR.var h2) (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crStore (b := rowT+4*s) (z := ((Wb+kk : ℕ) : ℤ)) (a1 _ e11 e22)
    (ESR.addN (a := v 12) (b := v 15) (za := Wb) (zb := kk) (ESR.var e12) (ESR.var e15) (hW _ (by omega)))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStoreL (b := rowT+4*s+2) (z := ((Ib+2*kk : ℕ) : ℤ))
    (ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 2) (za := rowT+4*s) (zb := 2)
      (a1 _ (by simpa using e11) (by simpa using e22)) (ESR.const (by omega)) (hW _ (by omega)))
    (ESR.addN (a := v 13) (b := k 2 *' v 15) (za := Ib) (zb := 2*kk) (ESR.var (by simpa using e13))
      (ESR.mulN (a := k 2) (b := v 15) (za := 2) (zb := kk) (ESR.const (by omega)) (ESR.var (by simpa using e15))
        (hW _ (by omega))) (hW _ (by omega)))
    hb (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsTail_iends {σ : State} {r : Set ℤ} {rowT Ib kk gs rr z s : ℕ} {w : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (h11 : σ.loc 11 = rowT) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk) (h16 : σ.loc 16 = gs)
    (h17 : σ.loc 17 = ((rr+1 : ℕ) : ℤ)) (h21 : σ.loc 21 = z) (h22 : σ.loc 22 = s) (h23 : σ.loc 23 = w)
    (hgs : gs ≤ kk) (hr : rr+1 < lim.space) (hb : rowT+4*s+3 < lim.space) (hb2 : Ib+2*kk+1 < lim.space) :
    IEnds lim P d h2q3crsTail σ r 120 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 19 w,
        Function.update (Function.update (Function.update (Function.update σ.mem (Ib+2*kk) (z : ℤ))
          (Ib+2*kk+1) (rr : ℤ)) (rowT+4*s+1) ((rr+1 : ℕ) : ℤ)) (rowT+4*s+3) ((kk+1-gs : ℕ) : ℤ)⟩ ∧
      r' = insert ((rowT+4*s+3 : ℕ) : ℤ) (insert ((rowT+4*s+1 : ℕ) : ℤ)
        (insert ((Ib+2*kk+1 : ℕ) : ℤ) (insert ((Ib+2*kk : ℕ) : ℤ) r))) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have a1 : ESR lim σ r (v 13 +' k 2 *' v 15) ((Ib+2*kk : ℕ) : ℤ) :=
    ESR.addN (ESR.var h13) (ESR.mulN (ESR.const (by omega)) (ESR.var h15) (hW _ (by omega))) (hW _ (by omega))
  have a2 : ESR lim σ r (v 13 +' k 2 *' v 15 +' k 1) ((Ib+2*kk+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 13 +' k 2 *' v 15) (b := k 1) (za := Ib+2*kk) (zb := 1) a1 (ESR.const (by omega))
      (hW _ (by omega))
  have a3 : ESR lim σ r (v 11 +' k 4 *' v 22 +' k 1) ((rowT+4*s+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 1) (za := rowT+4*s) (zb := 1)
      (ESR.addN (ESR.var h11) (ESR.mulN (ESR.const (by omega)) (ESR.var h22) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  have a4 : ESR lim σ r (v 11 +' k 4 *' v 22 +' k 3) ((rowT+4*s+3 : ℕ) : ℤ) :=
    ESR.addN (a := v 11 +' k 4 *' v 22) (b := k 3) (za := rowT+4*s) (zb := 3)
      (ESR.addN (ESR.var h11) (ESR.mulN (ESR.const (by omega)) (ESR.var h22) (hW _ (by omega)))
        (hW _ (by omega))) (ESR.const (by omega)) (hW _ (by omega))
  have hmem : ∀ (x : ℕ) (v' : ℤ) (hx : x ≠ Ib+2*kk), (Function.update σ.mem (Ib+2*kk) v') x = σ.mem x :=
    fun x v' hx => by simp [Function.update_apply, hx]
  unfold h2q3crsTail
  refine IEnds.h2crStore (b := Ib+2*kk) (z := (z : ℤ)) a1 (ESR.var h21) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := Ib+2*kk+1) (z := (rr : ℤ)) a2
    (ESR.h2crTo (ESR.subN (a := v 17) (b := k 1) (za := rr+1) (zb := 1) (ESR.var h17)
      (ESR.const (by omega)) (by omega) (hW _ (by omega))) (by simp)) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rowT+4*s+1) (z := ((rr+1 : ℕ) : ℤ)) a3 (ESR.var h17) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rowT+4*s+3) (z := ((kk+1-gs : ℕ) : ℤ)) a4
    (ESR.subN (a := v 15 +' k 1) (b := v 16) (za := kk+1) (zb := gs)
      (ESR.addN (a := v 15) (b := k 1) (za := kk) (zb := 1) (ESR.var h15) (ESR.const (by omega))
        (hW _ (by omega))) (ESR.var h16) (by omega) (hW _ (by omega)))
    (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := w) (ESR.var h23) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsLoads_iends {σ : State} {r : Set ℤ} {T3 permT widTab kk j z s : ℕ} {w : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.space)
    (h4 : σ.loc 4 = T3) (h5 : σ.loc 5 = permT) (h10 : σ.loc 10 = widTab) (h15 : σ.loc 15 = kk)
    (mP : σ.mem (permT+kk) = j) (lP : ((permT+kk : ℕ) : ℤ) ∈ r) (bP : permT+kk < lim.space)
    (mZ : σ.mem (T3+3*j) = z) (lZ : ((T3+3*j : ℕ) : ℤ) ∈ r) (bZ : T3+3*j < lim.space)
    (mS : σ.mem (T3+3*j+2) = s) (lS : ((T3+3*j+2 : ℕ) : ℤ) ∈ r) (bS : T3+3*j+2 < lim.space)
    (mW : σ.mem (widTab+z) = w) (lW : ((widTab+z : ℕ) : ℤ) ∈ r) (bW : widTab+z < lim.space)
    (bs : s+1 < lim.space) :
    IEnds lim P d h2q3crsLoads σ r 120 fun σ' r' =>
      σ' = ⟨Function.update (Function.update (Function.update (Function.update (Function.update σ.loc 20 (j : ℤ))
        21 (z : ℤ)) 22 (s : ℤ)) 23 w) 24 ((s+1 : ℕ) : ℤ), σ.mem⟩ ∧ r' = r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsLoads
  refine IEnds.h2crLdE (z := permT+kk) (w := (j : ℤ)) (a := v 5 +' v 15)
    (ESR.addN (ESR.var h5) (ESR.var h15) (hW _ (by omega))) bP mP (by decide) lP
    (by simp only [Expr.cost]; omega) ?_
  have e4 : (Function.update σ.loc 20 (j : ℤ)) 4 = T3 := by simp [Function.update_apply, h4]
  have e3 : ∀ (σ1 : State), σ1.loc 4 = T3 → σ1.loc 20 = j →
      ESR lim σ1 r (v 4 +' k 3 *' v 20) ((T3+3*j : ℕ) : ℤ) := fun σ1 h1 h2 =>
    ESR.addN (ESR.var h1) (ESR.mulN (ESR.const (by omega)) (ESR.var h2) (hW _ (by omega))) (hW _ (by omega))
  refine IEnds.h2crLdE (z := T3+3*j) (w := (z : ℤ)) (a := v 4 +' k 3 *' v 20)
    (e3 _ (by simp [Function.update_apply, h4]) (by simp)) bZ mZ (by decide) lZ
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (z := T3+3*j+2) (w := (s : ℤ)) (a := v 4 +' k 3 *' v 20 +' k 2)
    (ESR.addN (a := v 4 +' k 3 *' v 20) (b := k 2) (za := T3+3*j) (zb := 2)
      (e3 _ (by simp [Function.update_apply, h4]) (by simp [Function.update_apply])) (ESR.const (by omega))
      (hW _ (by omega))) bS mS (by decide) lS (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (z := widTab+z) (w := w) (a := v 10 +' v 21)
    (ESR.addN (ESR.var (by simp [Function.update_apply, h10])) (ESR.var (by simp [Function.update_apply]))
      (hW _ (by omega))) bW mW (by decide) lW (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := ((s+1 : ℕ) : ℤ)) (ESR.addN (a := v 22) (b := k 1) (za := s) (zb := 1)
    (ESR.var (by simp [Function.update_apply])) (ESR.const (by omega)) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩


theorem h2q3crsIte_iends {σ : State} {r : Set ℤ} {rowT Wb Ib kk gs rows z s : ℕ} {w pw ps1 : ℤ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (h11 : σ.loc 11 = rowT) (h12 : σ.loc 12 = Wb) (h13 : σ.loc 13 = Ib) (h15 : σ.loc 15 = kk)
    (h16 : σ.loc 16 = gs) (h17 : σ.loc 17 = rows) (h18 : σ.loc 18 = ps1) (h19 : σ.loc 19 = pw)
    (h21 : σ.loc 21 = z) (h22 : σ.loc 22 = s) (h23 : σ.loc 23 = w)
    (h24 : σ.loc 24 = ((s+1 : ℕ) : ℤ))
    (hb : rowT+4*s+2 < lim.space) (hb2 : Wb+kk < lim.space) (hb3 : Ib+2*kk < lim.space)
    (hb4 : Wb+gs+rows < lim.space) :
    IEnds lim P d h2q3crsIte σ r 200 fun σ' r' =>
      (((s+1 : ℕ) : ℤ) ≠ ps1 →
        σ' = ⟨Function.update (Function.update (Function.update (Function.update σ.loc 16 (kk : ℤ)) 17 0)
          18 ((s+1 : ℕ) : ℤ)) 17 ((0+1 : ℕ) : ℤ),
          Function.update (Function.update (Function.update σ.mem (rowT+4*s) ((Wb+kk : ℕ) : ℤ))
            (rowT+4*s+2) ((Ib+2*kk : ℕ) : ℤ)) (Wb+kk+0) (z : ℤ)⟩ ∧
        r' = insert ((Wb+kk+0 : ℕ) : ℤ) (insert ((rowT+4*s+2 : ℕ) : ℤ) (insert ((rowT+4*s : ℕ) : ℤ) r))) ∧
      (((s+1 : ℕ) : ℤ) = ps1 → w ≠ pw →
        σ' = ⟨Function.update σ.loc 17 ((rows+1 : ℕ) : ℤ), Function.update σ.mem (Wb+gs+rows) (z : ℤ)⟩ ∧
        r' = insert ((Wb+gs+rows : ℕ) : ℤ) r) ∧
      (((s+1 : ℕ) : ℤ) = ps1 → w = pw → σ' = σ ∧ r' = r) := by
  unfold h2q3crsIte
  refine IEnds.h2crIteEq (za := ((s+1 : ℕ) : ℤ)) (zb := ps1) (ESR.var h24) (ESR.var h18)
    (fun heq => ?_) (fun hne => ?_) (by simp only [Expr.cost]; omega)
  · refine IEnds.h2crIteEq (za := w) (zb := pw) (ESR.var h23) (ESR.var h19) (fun hw => ?_)
      (fun hw => ?_) (by simp only [Expr.cost]; omega)
    · exact IEnds.skip ⟨fun h => absurd heq h, fun _ hne => absurd hw hne, fun _ _ => ⟨rfl, rfl⟩⟩
    · refine (h2q3crsNB_iends (P := P) (d := d) hsw h12 h16 h17 h21 hb4).mono (by simp only [Expr.cost]; omega) ?_
      rintro σ' r' ⟨e1, e2⟩
      exact ⟨fun h => absurd heq h, fun _ _ => ⟨e1, e2⟩, fun _ hh => absurd hh hw⟩
  · refine IEnds.seq 60 (h2q3crsG_iends (P := P) (d := d) hsw h11 h12 h13 h15 h22 h24 h4 hb hb2 hb3) ?_
      (by simp only [Expr.cost]; omega)
    rintro σ' r' ⟨e1, e2⟩
    subst e1 e2
    refine (h2q3crsNB_iends (P := P) (d := d) (Wb := Wb) (gs := kk) (rows := 0) (z := z) hsw (by simp [Function.update_apply, h12])
      (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [Function.update_apply, h21])
      (by omega)).mono (by simp only [Expr.cost]; omega) ?_
    rintro σ'' r'' ⟨e1, e2⟩
    refine ⟨fun _ => ⟨?_, ?_⟩, fun h => absurd h hne, fun h => absurd h hne⟩
    · rw [e1]
    · rw [e2]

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
# H2 / Q3, c1' `rows`, B3: the state after the conditional group / block part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

/-- The state `σ2` (and reads `r2`) after the group and block stores of entry `kk`. -/
def Mid (kk : ℕ) (σ1 σ2 : State) (r r2 : Set ℤ) : Prop :=
  σ2.mem = c.nStep kk (c.gStep kk σ1.mem) ∧ σ2.loc 16 = (c.g kk : ℤ) ∧
  σ2.loc 17 = ((c.r kk+1 : ℕ) : ℤ) ∧ σ2.loc 18 = ((c.sq kk+1 : ℕ) : ℤ) ∧
  (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → σ2.loc x = σ1.loc x) ∧ r ⊆ r2 ∧
  (h2q3crsNg c.sq kk → ((c.rowT+4*c.sq kk : ℕ) : ℤ) ∈ r2 ∧ ((c.rowT+4*c.sq kk+2 : ℕ) : ℤ) ∈ r2) ∧
  (h2q3crsBlk c.sq c.wq kk → ((c.Wb+c.A kk : ℕ) : ℤ) ∈ r2)

variable {c}

theorem blk_same {i : ℕ} (h1 : ¬ h2q3crsNg c.sq (i+1)) (h2 : h2q3crsBlk c.sq c.wq (i+1)) :
    c.r (i+1) = c.r i + 1 ∧ c.g (i+1) = c.g i ∧ c.sq (i+1) = c.sq i := by
  rw [h2q3crsNg_succ] at h1
  rw [h2q3crsBlk_succ] at h2
  push Not at h1
  have h3 : c.wq (i+1) ≠ c.wq i := by tauto
  simp [H2q3crsCfg.g, H2q3crsCfg.r, h2q3crsGst_succ, h2q3crsRow_succ, h1, h3]

theorem mid_ng {kk : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : h2q3crsNg c.sq kk)
    (hs : c.sq kk = s) (e1 : σ2 = ⟨Function.update (Function.update (Function.update
        (Function.update σ1.loc 16 (kk : ℤ)) 17 0) 18 ((s+1 : ℕ) : ℤ)) 17 ((0+1 : ℕ) : ℤ),
      Function.update (Function.update (Function.update σ1.mem (c.rowT+4*s) ((c.Wb+kk : ℕ) : ℤ))
        (c.rowT+4*s+2) ((c.Ib+2*kk : ℕ) : ℤ)) (c.Wb+kk+0) (c.zq kk : ℤ)⟩)
    (e2 : r2 = insert ((c.Wb+kk+0 : ℕ) : ℤ) (insert ((c.rowT+4*s+2 : ℕ) : ℤ)
      (insert ((c.rowT+4*s : ℕ) : ℤ) r))) : c.Mid kk σ1 σ2 r r2 := by
  obtain ⟨hg, hr⟩ := ng_eq hng
  have hA : c.A kk = kk := by simp only [H2q3crsCfg.A]; omega
  have hb : h2q3crsBlk c.sq c.wq kk := Or.inl hng
  subst e1 e2 hs
  refine ⟨?_, by simp [Function.update_apply, hg], by simp [Function.update_apply, hr],
    by simp [Function.update_apply], fun x h16 h17 h18 => by simp [Function.update_apply, h16, h17, h18], ?_, ?_, ?_⟩
  · simp only [nStep, gStep, hng, hb, ite_true, hA, Nat.add_zero]
  · intro y hy
    simp [hy]
  · intro _
    simp
  · intro _
    simp [hA]

theorem mid_blk {i : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : ¬ h2q3crsNg c.sq (i+1))
    (hb : h2q3crsBlk c.sq c.wq (i+1))
    (h16 : σ1.loc 16 = (c.g i : ℤ)) (h17 : σ1.loc 17 = ((c.r i+1 : ℕ) : ℤ)) (h18 : σ1.loc 18 = ((c.sq i+1 : ℕ) : ℤ))
    (e1 : σ2 = ⟨Function.update σ1.loc 17 ((c.r i+1+1 : ℕ) : ℤ),
      Function.update σ1.mem (c.Wb+c.g i+(c.r i+1)) (c.zq (i+1) : ℤ)⟩)
    (e2 : r2 = insert ((c.Wb+c.g i+(c.r i+1) : ℕ) : ℤ) r) : c.Mid (i+1) σ1 σ2 r r2 := by
  obtain ⟨hr, hg, hs⟩ := blk_same hng hb
  have hA : c.A (i+1) = c.g i + (c.r i+1) := by simp only [H2q3crsCfg.A]; omega
  subst e1 e2
  refine ⟨?_, by simp [Function.update_apply, hg, h16], by simp [Function.update_apply, hr],
    by simp [Function.update_apply, hs, h18], fun x h16 h17 h18 => by simp [Function.update_apply, h16, h17, h18], ?_, ?_, ?_⟩
  · simp only [nStep, gStep, hng, hb, ite_true, ite_false, hA, Nat.add_assoc]
  · intro y hy
    simp [hy]
  · intro h; exact absurd h hng
  · intro _
    simp only [Set.mem_insert_iff, hA]; left; push_cast; ring

theorem mid_same {i : ℕ} {σ1 σ2 : State} {r r2 : Set ℤ} (hng : ¬ h2q3crsNg c.sq (i+1))
    (hb : ¬ h2q3crsBlk c.sq c.wq (i+1))
    (h16 : σ1.loc 16 = (c.g i : ℤ)) (h17 : σ1.loc 17 = ((c.r i+1 : ℕ) : ℤ)) (h18 : σ1.loc 18 = ((c.sq i+1 : ℕ) : ℤ))
    (e1 : σ2 = σ1) (e2 : r2 = r) : c.Mid (i+1) σ1 σ2 r r2 := by
  obtain ⟨hs, hg, hr, -⟩ := notblk hb
  subst e1 e2
  refine ⟨?_, by simp [hg, h16], by simp [hr, h17], by simp [hs, h18], fun x _ _ _ => rfl, subset_rfl,
    fun h => absurd h hng, fun h => absurd h hb⟩
  simp only [nStep, gStep, hng, hb, ite_false]

end H2q3crsCfg

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the loop invariant and one round
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- What the loop reads: the sorted entries as sequences. -/
structure H2q3crsData (lim : Limits) (c : H2q3crsCfg) (N ng T3 permT widTab : ℕ) (jq : ℕ → ℕ)
    (mem0 : ℕ → ℤ) (live : Set ℤ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  h4 : 4 ≤ lim.space
  hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j
  hsn : ∀ i < N, c.sq i < ng
  hRW : c.rowT+4*ng ≤ c.Wb
  hWI : c.Wb+N ≤ c.Ib
  hroom : c.Ib+2*N+3 ≤ lim.space
  dP : ∀ k < N, mem0 (permT+k) = (jq k : ℤ) ∧ permT+k < c.rowT ∧ ((permT+k : ℕ) : ℤ) ∈ live
  dZ : ∀ k < N, mem0 (T3+3*jq k) = (c.zq k : ℤ) ∧ T3+3*jq k < c.rowT ∧ ((T3+3*jq k : ℕ) : ℤ) ∈ live
  dS : ∀ k < N, mem0 (T3+3*jq k+2) = (c.sq k : ℤ) ∧ T3+3*jq k+2 < c.rowT ∧ ((T3+3*jq k+2 : ℕ) : ℤ) ∈ live
  dW : ∀ k < N, mem0 (widTab+c.zq k) = c.wq k ∧ widTab+c.zq k < c.rowT ∧ ((widTab+c.zq k : ℕ) : ℤ) ∈ live

namespace H2q3crsCfg
variable (c : H2q3crsCfg)

theorem mem_lt (hRW : c.rowT ≤ c.Wb) (hWI : c.Wb ≤ c.Ib) (m0 : ℕ → ℤ) :
    ∀ k x, x < c.rowT → c.mem m0 k x = m0 x := by
  intro k
  induction k with
  | zero => intro x hx; rfl
  | succ k ih =>
    intro x hx
    show c.step k (c.mem m0 k) x = m0 x
    rw [c.step_old (fun _ => by omega) (by omega) (fun _ => by omega) (by omega) (fun _ => by omega)
      (by omega) (by omega)]
    exact ih x hx

/-- The loop invariant, before entry `kk`. -/
def LInv (mem0 : ℕ → ℤ) (live : Set ℤ) (cc : ℕ → ℤ) (kk : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∀ x < 15, σ.loc x = cc x) ∧
  (kk = 0 → σ.loc 16 = 0 ∧ σ.loc 17 = 0 ∧ σ.loc 18 = 0) ∧
  (∀ i, kk = i+1 → σ.loc 16 = (c.g i : ℤ) ∧ σ.loc 17 = ((c.r i+1 : ℕ) : ℤ) ∧
    σ.loc 18 = ((c.sq i+1 : ℕ) : ℤ) ∧ σ.loc 19 = c.wq i) ∧
  σ.mem = c.mem mem0 kk ∧ live ⊆ r ∧ c.TInv r kk

end H2q3crsCfg

section

variable {lim : Limits} {P : Program} {d : ℕ} {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ}
  {jq : ℕ → ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}

theorem h2q3crsRound (hD : H2q3crsData lim c N ng T3 permT widTab jq mem0 live)
    {cc : ℕ → ℤ} (hc4 : cc 4 = T3) (hc5 : cc 5 = permT) (hc10 : cc 10 = widTab)
    (hc11 : cc 11 = c.rowT) (hc12 : cc 12 = c.Wb) (hc13 : cc 13 = c.Ib) {kk : ℕ} (hk : kk < N)
    {σ : State} {r : Set ℤ} (hk15 : σ.loc 15 = kk) (hI : c.LInv mem0 live cc kk σ r) :
    IEnds lim P d h2q3crsBody σ r 450 fun σ' r' => σ'.loc 15 = kk ∧
      c.LInv mem0 live cc (kk+1) { σ' with loc := Function.update σ'.loc 15 ((kk : ℤ)+1) } r' := by
  obtain ⟨Lfix, Lz, Ls, Lmem, Llive, LT⟩ := hI
  have hsw := hD.hsw
  have hroom := hD.hroom
  have hRW := hD.hRW
  have hWI := hD.hWI
  have f4 : σ.loc 4 = T3 := by rw [Lfix 4 (by norm_num), hc4]
  have f5 : σ.loc 5 = permT := by rw [Lfix 5 (by norm_num), hc5]
  have f10 : σ.loc 10 = widTab := by rw [Lfix 10 (by norm_num), hc10]
  have f11 : σ.loc 11 = c.rowT := by rw [Lfix 11 (by norm_num), hc11]
  have f12 : σ.loc 12 = c.Wb := by rw [Lfix 12 (by norm_num), hc12]
  have f13 : σ.loc 13 = c.Ib := by rw [Lfix 13 (by norm_num), hc13]
  have mlt : ∀ x < c.rowT, σ.mem x = mem0 x := fun x hx => by
    rw [Lmem]; exact c.mem_lt (by omega) (by omega) mem0 kk x hx
  obtain ⟨mP, bP, lP⟩ := hD.dP kk hk
  obtain ⟨mZ, bZ, lZ⟩ := hD.dZ kk hk
  obtain ⟨mS, bS, lS⟩ := hD.dS kk hk
  obtain ⟨mW, bW, lW⟩ := hD.dW kk hk
  have hsk := hD.hsn kk hk
  have hgl := h2q3crsRow_add (sq := c.sq) (wq := c.wq) kk
  have hgk : c.g kk + c.r kk ≤ kk := by simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hgk2 : c.g kk ≤ kk := by omega
  unfold h2q3crsBody
  refine IEnds.seq 120 (h2q3crsLoads_iends (P := P) (d := d) (r := r) (T3 := T3) (permT := permT)
    (widTab := widTab) (kk := kk) (j := jq kk) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk) hsw
    (by omega) f4 f5 f10 hk15 ((mlt _ bP).trans mP) (Llive lP) (by omega) ((mlt _ bZ).trans mZ)
    (Llive lZ) (by omega) ((mlt _ bS).trans mS) (Llive lS) (by omega) ((mlt _ bW).trans mW)
    (Llive lW) (by omega) (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨e1, e2⟩
  subst r1
  have hl : ∀ x, x < 20 → σ1.loc x = σ.loc x := fun x hx => by
    rw [e1]; simp only [Function.update_apply]; split_ifs <;> first | rfl | omega
  have l21 : σ1.loc 21 = (c.zq kk : ℤ) := by rw [e1]; simp [Function.update_apply]
  have l22 : σ1.loc 22 = (c.sq kk : ℤ) := by rw [e1]; simp [Function.update_apply]
  have l23 : σ1.loc 23 = c.wq kk := by rw [e1]; simp [Function.update_apply]
  have l24 : σ1.loc 24 = ((c.sq kk+1 : ℕ) : ℤ) := by rw [e1]; simp [Function.update_apply]
  have hm1 : σ1.mem = σ.mem := by rw [e1]
  have f15 := (hl 15 (by norm_num)).trans hk15
  obtain ⟨gs, rows, hg16, hg17, hgb⟩ : ∃ gs rows : ℕ, σ.loc 16 = gs ∧ σ.loc 17 = rows ∧ gs+rows ≤ kk := by
    by_cases h0 : kk = 0
    · exact ⟨0, 0, by simpa using (Lz h0).1, by simpa using (Lz h0).2.1, by omega⟩
    · obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
      obtain ⟨a1, a2, -, -⟩ := Ls i hi
      have := h2q3crsRow_add (sq := c.sq) (wq := c.wq) i
      exact ⟨c.g i, c.r i+1, a1, by simpa using a2, by simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega⟩
  refine IEnds.seq 200 (h2q3crsIte_iends (P := P) (d := d) (r := r) (rowT := c.rowT) (Wb := c.Wb)
    (Ib := c.Ib) (kk := kk) (gs := gs) (rows := rows) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk)
    (pw := σ.loc 19) (ps1 := σ.loc 18) hsw hD.h4 ((hl 11 (by norm_num)).trans f11)
    ((hl 12 (by norm_num)).trans f12) ((hl 13 (by norm_num)).trans f13) f15
    ((hl 16 (by norm_num)).trans hg16) ((hl 17 (by norm_num)).trans hg17) (hl 18 (by norm_num))
    (hl 19 (by norm_num)) l21 l22 l23 l24 (by omega) (by omega) (by omega) (by omega)) ?_ (by omega)
  rintro σ2 r2 ⟨qa, qb, qc⟩
  have hmid : c.Mid kk σ1 σ2 r r2 := by
    by_cases h0 : kk = 0
    · obtain ⟨z16, z17, z18⟩ := Lz h0
      have hng : h2q3crsNg c.sq kk := Or.inl h0
      have hq := qa (by rw [z18]; push_cast; omega)
      exact c.mid_ng (s := c.sq kk) hng rfl hq.1 hq.2
    · obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
      obtain ⟨a16, a17, a18, a19⟩ := Ls i hi
      have b16 := (hl 16 (by norm_num)).trans a16
      have b17 := (hl 17 (by norm_num)).trans a17
      have b18 := (hl 18 (by norm_num)).trans a18
      have hgs : gs = c.g i := by have := hg16.symm.trans a16; exact_mod_cast this
      have hrs : rows = c.r i + 1 := by have := hg17.symm.trans a17; exact_mod_cast this
      subst hi
      subst hgs hrs
      by_cases hng : h2q3crsNg c.sq (i+1)
      · have hng' := hng
        rw [h2q3crsNg_succ] at hng'
        have hq := qa (by rw [a18]; intro h; exact hng' (by have := Nat.cast_injective h; omega))
        exact c.mid_ng (s := c.sq (i+1)) hng rfl hq.1 hq.2
      · have hs : c.sq (i+1) = c.sq i := by
          rw [h2q3crsNg_succ] at hng; push Not at hng; exact hng
        have hq : ((c.sq (i+1)+1 : ℕ) : ℤ) = σ.loc 18 := by rw [a18, hs]
        by_cases hb : h2q3crsBlk c.sq c.wq (i+1)
        · have hw : c.wq (i+1) ≠ σ.loc 19 := by
            rw [a19]
            have := hb; rw [h2q3crsBlk_succ] at this; tauto
          have hr := qb hq hw
          exact c.mid_blk hng hb b16 b17 b18 hr.1 hr.2
        · have hw : c.wq (i+1) = σ.loc 19 := by
            rw [a19]
            have := hb; rw [h2q3crsBlk_succ] at this; push Not at this; exact this.2
          have hr := qc hq hw
          exact c.mid_same hng hb b16 b17 b18 hr.1 hr.2
  obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8⟩ := hmid
  have hx0 : ∀ x, x < 15 → σ2.loc x = cc x := fun x hx =>
    (M5 x (by omega) (by omega) (by omega)).trans ((hl x (by omega)).trans (Lfix x hx))
  have p15 : σ2.loc 15 = kk := (M5 15 (by norm_num) (by norm_num) (by norm_num)).trans f15
  have p11 : σ2.loc 11 = c.rowT := (hx0 11 (by norm_num)).trans hc11
  have p13 : σ2.loc 13 = c.Ib := (hx0 13 (by norm_num)).trans hc13
  have p21 : σ2.loc 21 = (c.zq kk : ℤ) := (M5 21 (by norm_num) (by norm_num) (by norm_num)).trans l21
  have p22 : σ2.loc 22 = (c.sq kk : ℤ) := (M5 22 (by norm_num) (by norm_num) (by norm_num)).trans l22
  have p23 : σ2.loc 23 = c.wq kk := (M5 23 (by norm_num) (by norm_num) (by norm_num)).trans l23
  refine (h2q3crsTail_iends (P := P) (d := d) (r := r2) (rowT := c.rowT) (Ib := c.Ib) (kk := kk)
    (gs := c.g kk) (rr := c.r kk) (z := c.zq kk) (s := c.sq kk) (w := c.wq kk) hsw hD.h4 p11 p13 p15 M2
    M3 p21 p22 p23 hgk2 (by omega) (by omega) (by omega)).mono (by norm_num) ?_
  rintro σ3 r3 ⟨e3, e4⟩
  subst e4
  have hin : ∀ y, y ∈ r2 → y ∈ insert ((c.rowT+4*c.sq kk+3 : ℕ) : ℤ) (insert ((c.rowT+4*c.sq kk+1 : ℕ) : ℤ)
      (insert ((c.Ib+2*kk+1 : ℕ) : ℤ) (insert ((c.Ib+2*kk : ℕ) : ℤ) r2))) := fun y hy =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy)))
  refine ⟨?_, ?_⟩
  · rw [e3]
    show Function.update σ2.loc 19 (c.wq kk) 15 = kk
    simp [Function.update_apply, p15]
  · refine ⟨?_, fun h => absurd h (Nat.succ_ne_zero _), ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [e3, Function.update_apply, show x ≠ 15 by omega, show x ≠ 19 by omega, hx0 x hx]
    · intro i hi
      obtain rfl : i = kk := by omega
      simp [e3, Function.update_apply, M2, M3, M4]
    · have hmm : c.mem mem0 (kk+1) = c.step kk σ.mem := by rw [Lmem]; rfl
      rw [hmm]
      show σ3.mem = _
      rw [e3]
      simp only [H2q3crsCfg.step, H2q3crsCfg.tStep, M1, hm1]
    · intro y hy
      simp [M6 (Llive hy)]
    · refine c.TInv_step LT ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp [M6 hy]
      · simp
      · simp
      · intro hb; exact hin _ (M8 hb)
      · intro t ht
        interval_cases t
        · by_cases hn : h2q3crsNg c.sq kk
          · exact hin _ (by simpa using (M7 hn).1)
          · have hk0 : kk ≠ 0 := fun h => hn (Or.inl h)
            obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
            subst hi
            have hs := (c.ng_succ hn).1
            have h1 : ((c.rowT+4*c.sq (i+1) : ℕ) : ℤ) ∈ r := by
              rw [hs]; simpa using LT.2.2 i (by omega) 0 (by norm_num)
            exact hin _ (by simpa using M6 h1)
        · simp
        · by_cases hn : h2q3crsNg c.sq kk
          · exact hin _ (M7 hn).2
          · have hk0 : kk ≠ 0 := fun h => hn (Or.inl h)
            obtain ⟨i, hi⟩ : ∃ i, kk = i+1 := ⟨kk-1, by omega⟩
            subst hi
            have hs := (c.ng_succ hn).1
            have h1 : ((c.rowT+4*c.sq (i+1)+2 : ℕ) : ℤ) ∈ r := by
              rw [hs]; exact LT.2.2 i (by omega) 2 (by norm_num)
            exact hin _ (by simpa using M6 h1)
        · simp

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
# H2 / Q3, c1' `rows`, B3: the loop over all entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ} {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ}
  {jq : ℕ → ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}

set_option maxHeartbeats 8000000 in
theorem h2q3crsLoop_iends (hD : H2q3crsData lim c N ng T3 permT widTab jq mem0 live)
    {cc : ℕ → ℤ} (hc3 : cc 3 = N) (hc4 : cc 4 = T3) (hc5 : cc 5 = permT) (hc10 : cc 10 = widTab)
    (hc11 : cc 11 = c.rowT) (hc12 : cc 12 = c.Wb) (hc13 : cc 13 = c.Ib)
    {σ : State} {r : Set ℤ} (hfix : ∀ x < 15, σ.loc x = cc x) (h16 : σ.loc 16 = 0)
    (h17 : σ.loc 17 = 0) (h18 : σ.loc 18 = 0) (hmem : σ.mem = mem0) (hlive : live ⊆ r) :
    IEnds lim P d (Stmt.for 15 (v 3) h2q3crsBody) σ r (458*N+6) fun σ' r' =>
      σ'.loc 15 = N ∧ c.LInv mem0 live cc N σ' r' := by
  refine IEnds.forVar (c.LInv mem0 live cc) N (fun _ => 450) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun x hx => ?_, fun _ => ⟨by simpa using h16, by simpa using h17, by simpa using h18⟩,
      fun i hi => absurd hi (by omega), hmem, hlive, c.TInv_zero r⟩
    simp [Function.update_apply, show x ≠ 15 by omega, hfix x hx]
  · intro j σ1 r1 hj h15 hI
    exact h2q3crsRound hD hc4 hc5 hc10 hc11 hc12 hc13 hj h15 hI
  · intro σ1 r1 h15 hI
    exact ⟨h15, hI⟩
  · intro j σ1 r1 hj h15 hI
    have : σ1.loc 3 = N := (hI.1 3 (by norm_num)).trans hc3
    exact ⟨trivial, by simpa [Expr.val] using this, reads_reg (by decide)⟩
  · exact le_trans (by exact_mod_cast (show N ≤ lim.space by have := hD.hroom; omega)) hD.hsw
  · simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, Expr.cost]
    omega

end

end
end Frontier
end APSPResearch

end
