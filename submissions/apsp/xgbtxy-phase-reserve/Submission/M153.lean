import Submission.M122
import Submission.M127
import Submission.M131
import Submission.M135
import Submission.M139
import Submission.M141
import Submission.M146
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M77
import Submission.M79

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the quotient digit `min Gr (a/h)` by counting
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `q := min Gr (a/h)` with `h` in `19`, `a` in `21`, `q` in `22`, counter `23`. -/
def h2q3opx2QBody (Gr : ℕ) : Stmt :=
  .set 22 (k 0) ;; .ite (k 0 <' v 19) (Stmt.for 23 (k Gr)
    (.ite (v 21 <' (v 23 +' k 1) *' v 19) .skip (.set 22 (v 22 +' k 1)))) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_q_ends {σ : State} {r : Set ℤ} {Gr h a : ℕ} (hS : Std lim)
    (h19 : σ.loc 19 = h) (h21 : σ.loc 21 = a) (hG : (Gr:ℤ) ≤ lim.word)
    (hGh : ((Gr+1)*h : ℕ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2QBody Gr) σ r (30*Gr+60)
      (fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hG
  refine IEnds.hset (z := 0) ⟨by simpa using hw0, rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 22 0 } with hσ1
  have l19 : σ1.loc 19 = h := by simp [hσ1, Function.update_apply, h19]
  have l22 : σ1.loc 22 = 0 := by simp [hσ1]
  refine IEnds.hiteLt (T := 30*Gr+60-12) (za := 0) (zb := h) (ESR.const (n := 0) (by simpa using hw0))
    (ESR.var l19) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hh : 0 < h := by exact_mod_cast hc
    refine IEnds.mono (IEnds.for (i := 23) (hi := k Gr) (σ := σ1) (r := r) (lim := lim) (P := P) (d := d) (T := 28*Gr+6)
      (Q := fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r)
      (fun j σ' r' => σ'.loc 22 = ((min j (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) Gr 20 ?_ ?_ ?_ ?_ hG (by simp [Expr.cost]; omega))
      (by simp [Expr.cost]; omega) (fun σ' r' hh' => hh')
    · refine ⟨by simp [hσ1], fun x h1 h2 => by simp [hσ1, Function.update_apply, h1, h2], rfl, rfl⟩
    · rintro j σ2 r2 hj hl ⟨i22, io, im, ir⟩
      have a19 : σ2.loc 19 = h := by rw [io 19 (by omega) (by omega), h19]
      have a21 : σ2.loc 21 = a := by rw [io 21 (by omega) (by omega), h21]
      have a23 : σ2.loc 23 = j := hl
      have hjh : (j+1)*h ≤ (Gr+1)*h := Nat.mul_le_mul_right _ (by omega)
      have hjw : (((j+1)*h : ℕ) : ℤ) ≤ lim.word := le_trans (Nat.cast_le.mpr hjh) hGh
      have ea : ESR lim σ2 r2 (v 21) a := ESR.var (by simpa using a21)
      have eb : ESR lim σ2 r2 ((v 23 +' k 1) *' v 19) (((j+1)*h : ℕ) : ℤ) :=
        ESR.mulN (ESR.addN (ESR.var (by simpa using a23)) (ESR.const (n := 1) (by omega))
          (by have : (((j+1 : ℕ)) : ℤ) ≤ ((Gr+1)*h : ℕ) := by exact_mod_cast (by nlinarith : j+1 ≤ (Gr+1)*h)
              exact le_trans this hGh)) (ESR.var a19) hjw
      refine IEnds.hiteLt (T := 20) ea eb (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost])
      · refine IEnds.skip ?_
        have hc2' : a < (j+1)*h := by exact_mod_cast hc2
        have : min (j+1) (a/h) = min j (a/h) := by
          have : ¬ (j+1 ≤ a/h) := fun h' => by have := (Nat.le_div_iff_mul_le hh).mp h'; omega
          omega
        refine ⟨a23, ?_, fun x h1 h2 => ?_, im, ir⟩
        · simpa [Function.update_apply, this] using i22
        · simp [Function.update_apply, h2, io x h1 h2]
      · have hc2' : ¬ a < (j+1)*h := by exact_mod_cast hc2
        have hstep := h2q3opx2_count_step j a h hh
        rw [if_pos (by omega)] at hstep
        have e22 : ESR lim σ2 r2 (v 22 +' k 1) (((min j (a/h) + 1 : ℕ)) : ℤ) :=
          ESR.addN (ESR.var (by rw [i22])) (ESR.const (n := 1) (by omega))
            (by have : min j (a/h) + 1 ≤ Gr + 1 := by
                  have := min_le_left j (a/h); omega
                have : min j (a/h) + 1 ≤ (Gr+1)*h := by nlinarith
                exact le_trans (Nat.cast_le.mpr this) hGh)
        refine IEnds.hset_last e22 (by simp [Expr.cost]) ?_
        refine ⟨by simp [Function.update_apply, a23], ?_, fun x h1 h2 => ?_, im, ir⟩
        · simp [Function.update_apply, a23, hstep]
        · simp [Function.update_apply, h1, h2, io x h1 h2]
    · rintro σ2 r2 h23 ⟨i22, io, im, ir⟩
      exact ⟨i22, io, im, ir⟩
    · rintro j σ2 r2 hj hl ⟨i22, io, im, ir⟩
      exact ⟨by simpa using hG, by simp [Expr.val, hl], trivial⟩
  · refine IEnds.mono (IEnds.skip (Q := fun σ' r' => σ'.loc 22 = ((min Gr (a/h) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) ?_) (Nat.zero_le _) (fun _ _ h => h)
    have hh : h = 0 := by
      have : ¬ (0:ℤ) < h := hc
      omega
    subst hh
    refine ⟨by simp [hσ1], fun x h1 h2 => by simp [hσ1, Function.update_apply, h1], rfl, rfl⟩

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
# H2 / Q3, `policy`, Y2: one row of the key (the digits of one unit)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The body of one digit: `a = dg·Gr`, `q = min Gr (a/h)`, `key += q·pw`, `pw *= Gr+1`.
Registers: `6` ws, `10` L, `16` key, `17` pw, `18` f, `19` h, `20` e. -/
def h2q3opx2DBody (Gr : ℕ) : Stmt :=
  .set 21 (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) *' k Gr) ;; h2q3opx2QBody Gr ;;
  .set 16 (v 16 +' v 22 *' v 17) ;; .set 17 (v 17 *' k (Gr+1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.eset {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

theorem h2q3opx2_dbody {σ : State} {r : Set ℤ} {Gr h a key pw ws L f e : ℕ} (hS : Std lim)
    (l6 : σ.loc 6 = ws) (l10 : σ.loc 10 = L) (l16 : σ.loc 16 = key) (l17 : σ.loc 17 = pw)
    (l18 : σ.loc 18 = f) (l19 : σ.loc 19 = h) (l20 : σ.loc 20 = e)
    (hae : ws+4+(f*(L+1)+e) < lim.space) (hm : σ.mem (ws+4+(f*(L+1)+e)) = a) (hl : ((ws+4+(f*(L+1)+e) : ℕ) : ℤ) ∈ r)
    (hG : (Gr:ℤ) ≤ lim.word) (hG1 : ((Gr+1 : ℕ) : ℤ) ≤ lim.word) (hGh : (((Gr+1)*h : ℕ) : ℤ) ≤ lim.word)
    (haG : ((a*Gr : ℕ) : ℤ) ≤ lim.word) (hpw : ((pw*(Gr+1) : ℕ) : ℤ) ≤ lim.word)
    (hk : ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) ≤ lim.word) (hL : ((L+1 : ℕ) : ℤ) ≤ lim.word)
    (hfL : ((f*(L+1) : ℕ) : ℤ) ≤ lim.word) (hws : ((ws+4 : ℕ) : ℤ) ≤ lim.word)
    (hws2 : ((ws+4+f*(L+1) : ℕ) : ℤ) ≤ lim.word) (hspw : (lim.space : ℤ) ≤ lim.word)
    (hqp : ((min Gr (a*Gr/h)*pw : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2DBody Gr) σ r (30*Gr+120)
      (fun σ' r' => σ'.loc 16 = ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) ∧ σ'.loc 17 = ((pw*(Gr+1) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hG
  have e6 : ESR lim σ r (v 6 +' k 4) ((ws+4 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l6)) (ESR.const (n := 4) (by omega)) hws
  have e18 : ESR lim σ r (v 18 *' (v 10 +' k 1)) ((f*(L+1) : ℕ) : ℤ) :=
    ESR.mulN (ESR.var (by simpa using l18)) (ESR.addN (ESR.var (by simpa using l10)) (ESR.const (n := 1) (by omega)) hL) hfL
  have e3 : ESR lim σ r (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) ((ws+4+f*(L+1)+e : ℕ) : ℤ) :=
    ESR.addN (ESR.addN e6 e18 hws2) (ESR.var (by simpa using l20)) (by
      have : ws+4+f*(L+1)+e ≤ lim.space := by omega
      exact le_trans (Nat.cast_le.mpr this) hspw)
  have eld : ESR lim σ r (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20)) (a : ℤ) :=
    ESR.load e3 (by omega) (by rw [show ws+4+f*(L+1)+e = ws+4+(f*(L+1)+e) by ring]; exact hm)
      (by rw [show ws+4+f*(L+1)+e = ws+4+(f*(L+1)+e) by ring]; exact hl)
  have e21 : ESR lim σ r (M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20) *' k Gr) ((a*Gr : ℕ) : ℤ) := by
    have := ESR.mulN (a := M (((v 6 +' k 4) +' (v 18 *' (v 10 +' k 1))) +' v 20)) (b := k Gr) (za := a) (zb := Gr)
      (by simpa using eld) (ESR.const (by exact_mod_cast hG)) haG
    simpa using this
  refine IEnds.eset e21 (by simp [Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 21 ((a*Gr : ℕ) : ℤ) } with hσ1
  have m19 : σ1.loc 19 = h := by simp [hσ1, Function.update_apply, l19]
  have m21 : σ1.loc 21 = ((a*Gr : ℕ) : ℤ) := by simp [hσ1]
  refine IEnds.seq (30*Gr+60) (IEnds.mono (h2q3opx2_q_ends (lim := lim) (P := P) (d := d) (σ := σ1) (r := r)
    (Gr := Gr) (h := h) (a := a*Gr) hS m19 m21 hG hGh) (by omega) (fun _ _ h => h)) ?_ (by simp [Expr.cost])
  rintro σ2 r2 ⟨q22, io, im, ir⟩
  have n16 : σ2.loc 16 = key := by rw [io 16 (by omega) (by omega)]; simp [hσ1, Function.update_apply, l16]
  have n17 : σ2.loc 17 = pw := by rw [io 17 (by omega) (by omega)]; simp [hσ1, Function.update_apply, l17]
  have e16 : ESR lim σ2 r2 (v 16 +' v 22 *' v 17) ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using n16)) (ESR.mulN (ESR.var (by simpa using q22)) (ESR.var (by simpa using n17)) hqp) hk
  refine IEnds.eset e16 (by simp [Expr.cost]) ?_
  set σ3 : State := { σ2 with loc := Function.update σ2.loc 16 ((key+min Gr (a*Gr/h)*pw : ℕ) : ℤ) } with hσ3
  have n17' : σ3.loc 17 = pw := by simp [hσ3, Function.update_apply, n17]
  have e17 : ESR lim σ3 r2 (v 17 *' k (Gr+1)) ((pw*(Gr+1) : ℕ) : ℤ) :=
    ESR.mulN (ESR.var (by simpa using n17')) (ESR.const hG1) hpw
  refine IEnds.hset_last e17 (by simp [Expr.cost]) ?_
  refine ⟨by simp [hσ3, Function.update_apply], by simp, fun x h1 h2 h3 h4 h5 => ?_, ?_, ir⟩
  · simp only [hσ3, Function.update_apply, if_neg h1, if_neg h2]
    rw [io x h4 h5]; simp [hσ1, Function.update_apply, h3]
  · simp [hσ3, hσ1, im]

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
# H2 / Q3, `policy`, Y2: the key over all digits
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The row `f`: set `19 := h_f` then the digits of the row. -/
def h2q3opx2RBody (Gr : ℕ) : Stmt :=
  .set 19 (M (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2))) ;;
  Stmt.for 20 (v 10 +' k 1) (h2q3opx2DBody Gr)

/-- The key program. -/
def h2q3opx2KBody (Gr : ℕ) : Stmt :=
  .set 16 (k 0) ;; .set 17 (k 1) ;; Stmt.for 18 (v 9) (h2q3opx2RBody Gr)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The data of the digits and the heads. -/
structure H2Q3OPKeyEnv (lim : Limits) (Gr F L ws : ℕ) (dg gh : ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (Bg : ℕ) : Prop where
  hdig : ∀ i < F*(L+1), μ (ws+4+i) = dg i ∧ ((ws+4+i : ℕ) : ℤ) ∈ r
  hsp : ws+4+F*(L+1) ≤ lim.space
  sp : lim.space ≤ Bg
  bw : (Bg : ℤ) ≤ lim.word
  pw : (Gr+1)^(F*(L+1)) ≤ Bg
  g1 : Gr+1 ≤ Bg
  dgG : ∀ i < F*(L+1), dg i*Gr ≤ Bg
  ghG : ∀ f < F, (Gr+1)*gh f ≤ Bg
  L1 : L+1 ≤ Bg
  L2 : L+2 ≤ Bg

theorem h2q3opx2_rbody {σ : State} {r : Set ℤ} {Gr F L ws f h : ℕ} {dg gh : ℕ → ℕ} {Bg : ℕ} (hS : Std lim)
    (env : H2Q3OPKeyEnv lim Gr F L ws dg gh σ.mem r Bg) (hf : f < F)
    (l6 : σ.loc 6 = ws) (l10 : σ.loc 10 = L) (l16 : σ.loc 16 = h2q3opx2KeyPre Gr L dg gh (f*(L+1)))
    (l17 : σ.loc 17 = ((Gr+1)^(f*(L+1)) : ℕ)) (l18 : σ.loc 18 = f) (l19 : σ.loc 19 = gh f) :
    IEnds lim P d (Stmt.for 20 (v 10 +' k 1) (h2q3opx2DBody Gr)) σ r ((L+1)*(30*Gr+140)+20)
      (fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)+(L+1)) : ℕ) : ℤ) ∧
        σ'.loc 17 = (((Gr+1)^(f*(L+1)+(L+1)) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hB : ∀ z : ℕ, z ≤ Bg → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) env.bw
  have hN : (f+1)*(L+1) ≤ F*(L+1) := Nat.mul_le_mul_right _ hf
  refine IEnds.for (i := 20) (hi := v 10 +' k 1) (σ := σ) (r := r) (lim := lim) (P := P) (d := d)
    (fun e σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) : ℕ) : ℤ) ∧
      σ'.loc 17 = (((Gr+1)^(f*(L+1)+e) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r) (L+1) (30*Gr+130) ?_ ?_ ?_ ?_ (hB _ env.L1) (by simp [Expr.cost]; nlinarith [Nat.zero_le (L+1)])
  · exact ⟨by simpa using l16, by simpa using l17, fun x h1 h2 h3 h4 h5 h6 => by simp [Function.update_apply, h3], rfl, rfl⟩
  · rintro e σ2 r2 he hl ⟨i16, i17, io, im, ir⟩
    have a6 : σ2.loc 6 = ws := by rw [io 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l6]
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    have a18 : σ2.loc 18 = f := by rw [io 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l18]
    have a19 : σ2.loc 19 = gh f := by rw [io 19 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l19]
    have hi : f*(L+1)+e < F*(L+1) := by nlinarith
    obtain ⟨hdm, hdl⟩ := env.hdig _ hi
    have hq := h2q3opx2_key_lt Gr L dg gh (f*(L+1)+e+1)
    have hpw1 : (Gr+1)^(f*(L+1)+e+1) ≤ Bg :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) env.pw
    have hstep : h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e+1) =
        h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) + min Gr (dg (f*(L+1)+e)*Gr/gh f)*(Gr+1)^(f*(L+1)+e) := by
      unfold h2q3opx2KeyPre
      rw [Finset.sum_range_succ]
      unfold h2q3opx2Term
      have : (f*(L+1)+e)/(L+1) = f := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos _), Nat.div_eq_of_lt (by omega)]; simp
      rw [this]
    have hFs : ws+4+F*(L+1) ≤ lim.space := env.hsp
    have hsB : lim.space ≤ Bg := env.sp
    have p1 : f*(L+1) ≤ Bg := by omega
    have p2 : ws+4 ≤ Bg := by omega
    have p3 : ws+4+f*(L+1) ≤ Bg := by omega
    have hkB : h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e) + min Gr (dg (f*(L+1)+e)*Gr/gh f)*(Gr+1)^(f*(L+1)+e) ≤ Bg := by
      rw [← hstep]; exact le_trans hq.le hpw1
    have hdb := h2q3opx2_dbody (lim := lim) (P := P) (d := d) (σ := σ2) (r := r2) (Gr := Gr) (h := gh f)
      (a := dg (f*(L+1)+e)) (key := h2q3opx2KeyPre Gr L dg gh (f*(L+1)+e)) (pw := (Gr+1)^(f*(L+1)+e))
      (ws := ws) (L := L) (f := f) (e := e) hS a6 a10 (by rw [i16]) (by rw [i17]) a18 a19 hl
      (lt_of_lt_of_le (Nat.add_lt_add_left hi _ : ws+4+(f*(L+1)+e) < ws+4+F*(L+1)) env.hsp) (by rw [im]; exact hdm) (by rw [ir]; exact hdl) (hB _ (by have := env.g1; omega)) (hB _ env.g1)
      (hB _ (env.ghG f hf)) (hB _ (env.dgG _ hi)) (hB _ (by rw [← pow_succ]; exact hpw1))
      (hB _ (by rw [← hstep]; exact le_trans hq.le hpw1)) (hB _ env.L1) (hB _ p1)
      (hB _ p2) (hB _ p3) (hB _ env.sp)
      (hB _ (by omega))
    refine hdb.mono (by omega) ?_
    rintro σ3 r3 ⟨j16, j17, jo, jm, jr⟩
    have e1 : f*(L+1)+(e+1) = f*(L+1)+e+1 := by ring
    have o20 : σ3.loc 20 = e := by rw [jo 20 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hl
    refine ⟨o20, ?_, ?_, fun x h1 h2 h3 h4 h5 h6 => ?_, by simpa using jm.trans im, jr.trans ir⟩
    · simp only [Function.update_apply, if_neg (by omega : (16:ℕ) ≠ 20)]
      rw [j16, e1, hstep]
    · simp only [Function.update_apply, if_neg (by omega : (17:ℕ) ≠ 20)]
      rw [j17, e1, pow_succ]
    · simp only [Function.update_apply, if_neg h3]
      rw [jo x h1 h2 h4 h5 h6]
      exact io x h1 h2 h3 h4 h5 h6
  · rintro σ2 r2 hl ⟨i16, i17, io, im, ir⟩
    exact ⟨i16, i17, fun x h1 h2 h3 h4 h5 h6 => io x h1 h2 h3 h4 h5 h6, im, ir⟩
  · rintro e σ2 r2 he hl ⟨i16, i17, io, im, ir⟩
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    refine ESR.addN (ESR.var (by simpa using a10)) (ESR.const (n := 1) (hB _ (by have := env.L1; omega))) (hB _ env.L1)
      |>.mono (by rw [ir]) |> fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩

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
# H2 / Q3, `policy`, Y2: the key over all units
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_kbody {σ : State} {r : Set ℤ} {Gr F L ws τ ut : ℕ} {dg gh : ℕ → ℕ} {Bg : ℕ} (hS : Std lim)
    (env : H2Q3OPKeyEnv lim Gr F L ws dg gh σ.mem r Bg)
    (hu : ∀ f < F, ut+(τ*F+f)*(L+2) < lim.space ∧ σ.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r)
    (l4 : σ.loc 4 = τ) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F) (l10 : σ.loc 10 = L) (l12 : σ.loc 12 = ut) :
    IEnds lim P d (h2q3opx2KBody Gr) σ r (F*((L+1)*(30*Gr+140)+100)+100)
      (fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (F*(L+1)) : ℕ) : ℤ) ∧
        (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
        σ'.mem = σ.mem ∧ r' = r) := by
  have hB : ∀ z : ℕ, z ≤ Bg → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) env.bw
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) env.bw
  have hL1 := env.L1
  have hg1 := env.g1
  have hsp := env.sp
  unfold h2q3opx2KBody
  refine IEnds.hset (z := 0) ⟨by simpa using hw0, rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := 1) ⟨by simpa using hB 1 (by omega), rfl, trivial⟩ (by simp [Expr.cost]) (by omega) ?_
  set σ1 : State := { loc := Function.update (Function.update σ.loc 16 0) 17 1, mem := σ.mem } with hσ1
  have hFB : F ≤ Bg := by
    have : F ≤ F*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
    have := env.hsp; omega
  refine IEnds.mono (IEnds.for (i := 18) (hi := v 9) (σ := σ1) (r := r) (lim := lim) (P := P) (d := d) (T := F*((L+1)*(30*Gr+140)+68)+6)
    (Q := fun σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (F*(L+1)) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r)
    (fun f σ' r' => σ'.loc 16 = ((h2q3opx2KeyPre Gr L dg gh (f*(L+1)) : ℕ) : ℤ) ∧
      σ'.loc 17 = (((Gr+1)^(f*(L+1)) : ℕ) : ℤ) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 23 → σ'.loc x = σ.loc x) ∧
      σ'.mem = σ.mem ∧ r' = r) F ((L+1)*(30*Gr+140)+60) ?_ ?_ ?_ ?_ (hB _ hFB) (by simp [Expr.cost]; nlinarith [Nat.zero_le F]))
    (by have : F*((L+1)*(30*Gr+140)+68) ≤ F*((L+1)*(30*Gr+140)+100) := Nat.mul_le_mul_left _ (by omega)
        omega) (fun σ' r' h => h)
  · exact ⟨by simp [hσ1, Function.update_apply, h2q3opx2KeyPre], by simp [hσ1], fun x h1 h2 h3 h4 h5 h6 h7 h8 => by simp [hσ1, Function.update_apply, h1, h2, h3], rfl, rfl⟩
  · rintro f σ2 r2 hf hl ⟨i16, i17, io, im, ir⟩
    have a4 : σ2.loc 4 = τ := by rw [io 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l4]
    have a6 : σ2.loc 6 = ws := by rw [io 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l6]
    have a9 : σ2.loc 9 = F := by rw [io 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    have a10 : σ2.loc 10 = L := by rw [io 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l10]
    have a12 : σ2.loc 12 = ut := by rw [io 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l12]
    obtain ⟨hu1, hu2, hu3⟩ := hu f hf
    have hA1 : τ*F+f ≤ (τ*F+f)*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
    have q1 : τ*F ≤ Bg := by omega
    have q2 : τ*F+f ≤ Bg := by omega
    have q3 : (τ*F+f)*(L+2) ≤ Bg := by omega
    have q4 : ut+(τ*F+f)*(L+2) ≤ Bg := by omega
    have eaddr : ESR lim σ2 r2 (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2)) ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by simpa using a12)) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using a4))
        (ESR.var (by simpa using a9)) (hB _ q1)) (ESR.var (by simpa using hl)) (hB _ q2))
        (ESR.addN (ESR.var (by simpa using a10)) (ESR.const (n := 2) (hB _ (by have := env.L2; omega))) (hB _ env.L2)) (hB _ q3)) (hB _ q4)
    have eld : ESR lim σ2 r2 (M (v 12 +' (v 4 *' v 9 +' v 18) *' (v 10 +' k 2))) (gh f : ℤ) :=
      ESR.load eaddr hu1 (by rw [im]; exact hu2) (by rw [ir]; exact hu3)
    refine IEnds.eset eld (by simp [Expr.cost]) ?_
    set σ3 : State := { σ2 with loc := Function.update σ2.loc 19 (gh f : ℤ) } with hσ3
    have hrb := h2q3opx2_rbody (lim := lim) (P := P) (d := d) (σ := σ3) (r := r2) (Gr := Gr) (F := F) (L := L) (ws := ws)
      (f := f) (h := 0) (dg := dg) (gh := gh) (Bg := Bg) hS (by rw [show σ3.mem = σ.mem from im, ir]; exact env) hf
      (by simp [hσ3, Function.update_apply, a6]) (by simp [hσ3, Function.update_apply, a10])
      (by simp [hσ3, Function.update_apply, i16]) (by simp [hσ3, Function.update_apply, i17]) (by simp [hσ3, Function.update_apply, hl]) (by simp [hσ3])
    refine IEnds.mono hrb (by simp [Expr.cost]) ?_
    rintro σ4 r4 ⟨j16, j17, jo, jm, jr⟩
    have e1 : f*(L+1)+(L+1) = (f+1)*(L+1) := by ring
    rw [e1] at j16 j17
    have o18 : σ4.loc 18 = f := by
      rw [jo 18 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa [hσ3, Function.update_apply] using hl
    refine ⟨o18, j16, j17, fun x h1 h2 h3 h4 h5 h6 h7 h8 => ?_, ?_, ?_⟩
    · simp only [Function.update_apply, if_neg h3]
      rw [jo x h1 h2 h5 h6 h7 h8]; simp only [hσ3, Function.update_apply, if_neg h4]; exact io x h1 h2 h3 h4 h5 h6 h7 h8
    · rw [jm]; exact im
    · rw [jr]; exact ir
  · rintro σ2 r2 hl ⟨i16, i17, io, im, ir⟩
    exact ⟨i16, io, im, ir⟩
  · rintro f σ2 r2 hf hl ⟨i16, i17, io, im, ir⟩
    have a9 : σ2.loc 9 = F := by rw [io 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), l9]
    exact ⟨trivial, by simp [Expr.val, a9], trivial⟩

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
# H2 / Q3, `policy`, Y2: the loop storing `n` pairs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- Store the pair `(E1, E2)` at `pb+2f` (`pb` in register `26`, `f` in `18`). -/
def h2q3opx2PBody (E1 E2 : Expr) : Stmt :=
  .store (v 26 +' v 18 *' k 2) E1 ;; .store ((v 26 +' v 18 *' k 2) +' k 1) E2

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_ploop {σ : State} {r : Set ℤ} {pb n : ℕ} {hi E1 E2 : Expr} {z1 z2 : ℕ → ℤ}
    (hS : Std lim) (l26 : σ.loc 26 = pb) (hsp : pb+2*n ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hhi : ∀ j ≤ n, ∀ σ' : State, σ'.loc 18 = j → (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) →
      ∀ r' : Set ℤ, hi.Safe lim σ' ∧ hi.val σ' = n ∧ OracleNativeExpressionReads σ' r' hi)
    (hcost : hi.cost ≤ 10 ∧ E1.cost ≤ 30 ∧ E2.cost ≤ 30)
    (hE : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc 18 = j → (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) →
      (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) → r ⊆ r' →
      ESR lim σ' r' E1 (z1 j) ∧ ESR lim σ' r' E2 (z2 j)) :
    IEnds lim P d (Stmt.for 18 hi (h2q3opx2PBody E1 E2)) σ r (n*100+100)
      (fun σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ j < n, σ'.mem (pb+2*j) = z1 j ∧ σ'.mem (pb+2*j+1) = z2 j) ∧ r ⊆ r' ∧
        ∀ i < 2*n, ((pb+i : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hc1, hc2, hc3⟩ := hcost
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hw
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  refine IEnds.mono (IEnds.for (i := 18) (hi := hi) (σ := σ) (r := r) (lim := lim) (P := P) (d := d)
    (T := n*(hi.cost+80+7)+hi.cost+5)
    (Q := fun σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*n ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ j < n, σ'.mem (pb+2*j) = z1 j ∧ σ'.mem (pb+2*j+1) = z2 j) ∧ r ⊆ r' ∧
        ∀ i < 2*n, ((pb+i : ℕ) : ℤ) ∈ r')
    (fun j σ' r' => (∀ x, x ≠ 18 → σ'.loc x = σ.loc x) ∧
        (∀ y, (y < pb ∨ pb+2*j ≤ y) → σ'.mem y = σ.mem y) ∧
        (∀ i < j, σ'.mem (pb+2*i) = z1 i ∧ σ'.mem (pb+2*i+1) = z2 i) ∧ r ⊆ r' ∧
        ∀ i < 2*j, ((pb+i : ℕ) : ℤ) ∈ r') n 80 ?_ ?_ ?_ ?_ (hB _ (by omega)) le_rfl)
    (by have := Nat.mul_le_mul_left n (show hi.cost+80+7 ≤ 97 by omega); omega) (fun σ' r' h => h)
  · exact ⟨fun x h1 => by simp [Function.update_apply, h1], fun y _ => rfl, fun i hi => by omega, subset_rfl, fun i hi => by omega⟩
  · rintro j σ2 r2 hj hl ⟨io, im, iv, ir, ic⟩
    have a26 : σ2.loc 26 = pb := by rw [io 26 (by omega), l26]
    have jj : pb+j*2 = pb+2*j := by ring
    have hA1 : ESR lim σ2 r2 (v 26 +' v 18 *' k 2) ((pb+2*j : ℕ) : ℤ) := by
      rw [← jj]; exact
      ESR.addN (ESR.var (by simpa using a26)) (ESR.mulN (ESR.var (by simpa using hl)) (ESR.const (n := 2) (hB _ (by omega)))
        (hB _ (by omega))) (hB _ (by omega))
    have hA2 : ESR lim σ2 r2 ((v 26 +' v 18 *' k 2) +' k 1) ((pb+2*j+1 : ℕ) : ℤ) :=
      ESR.addN hA1 (ESR.const (n := 1) (hB _ (by omega))) (hB _ (by omega))
    obtain ⟨e1, e2⟩ := hE j hj σ2 r2 hl io (fun y hy => by rw [im y (by omega)]) ir
    unfold h2q3opx2PBody
    refine IEnds.storeThen (pb+2*j) (z1 j) hA1.1 hA1.2.1 e1.1 e1.2.1 (by omega) hA1.2.2 e1.2.2 (by simp [Expr.cost]; omega) ?_
    set σ3 : State := { σ2 with mem := Function.update σ2.mem (pb+2*j) (z1 j) } with hσ3
    obtain ⟨-, e2'⟩ := hE j hj σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) hl (fun x hx => io x hx)
      (fun y hy => by simp only [hσ3, Function.update_apply]; rw [if_neg (by omega)]; exact im y (by omega))
      (fun z hz => Set.mem_insert_of_mem _ (ir hz))
    have hA2' : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) ((v 26 +' v 18 *' k 2) +' k 1) ((pb+2*j+1 : ℕ) : ℤ) := by
      have g1 : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+j*2 : ℕ) : ℤ) :=
        ESR.addN (ESR.var (by simpa [hσ3] using a26)) (ESR.mulN (ESR.var (by simpa [hσ3] using hl)) (ESR.const (n := 2) (hB _ (by omega)))
          (hB _ (by omega))) (hB _ (by omega))
      rw [jj] at g1
      exact ESR.addN g1 (ESR.const (n := 1) (hB _ (by omega))) (hB _ (by omega))
    have hA1' : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+2*j : ℕ) : ℤ) := by
      have g1 : ESR lim σ3 (insert ((pb+2*j : ℕ) : ℤ) r2) (v 26 +' v 18 *' k 2) ((pb+j*2 : ℕ) : ℤ) :=
        ESR.addN (ESR.var (by simpa [hσ3] using a26)) (ESR.mulN (ESR.var (by simpa [hσ3] using hl)) (ESR.const (n := 2) (hB _ (by omega)))
          (hB _ (by omega))) (hB _ (by omega))
      rw [jj] at g1; exact g1
    refine IEnds.hstore_last hA2' e2' (by omega) (by simp [Expr.cost]; omega) ?_
    have m1 : ∀ y, y ≠ pb+2*j → y ≠ pb+2*j+1 →
        (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) y = σ2.mem y := by
      intro y h1 h2; simp [Function.update_apply, h1, h2]
    refine ⟨hl, fun x hx => by simp [hσ3, Function.update_apply, hx, io x hx], fun y hy => ?_, fun i hi => ?_, ?_, ?_⟩
    · show (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) y = σ.mem y
      rw [m1 y (by omega) (by omega)]; exact im y (by omega)
    · show (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) (pb+2*i) = z1 i ∧ (Function.update (Function.update σ2.mem (pb+2*j) (z1 j)) (pb+2*j+1) (z2 j)) (pb+2*i+1) = z2 i
      by_cases h1 : i = j
      · subst h1; simp
      · have := iv i (by omega)
        simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact this
    · exact ir.trans (fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz))
    · intro i hi
      by_cases h1 : i < 2*j
      · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ic i h1))
      · have : i = 2*j ∨ i = 2*j+1 := by omega
        rcases this with rfl | rfl
        · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
        · exact Set.mem_insert _ _
  · rintro σ2 r2 _ h; exact h
  · rintro j σ2 r2 hj hl ⟨io, im, iv, ir, ic⟩
    exact hhi j hj σ2 hl io r2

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
# H2 / Q3, `policy`, Y2: the tails (set `pb`, copy `n` pairs, store the entry)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `pb = polTab+(τ·NC+code)·F·2` in `v 2, v 4, v 13, v 5, v 9`. -/
def h2q3opx2PbE : Expr := v 2 +' ((v 4 *' v 13 +' v 5) *' v 9) *' k 2
/-- The entry cell `entTab+τ·NC+code`. -/
def h2q3opx2EntE : Expr := v 3 +' v 4 *' v 13 +' v 5

/-- The tail: `pb`, the pair loop, the entry. -/
def h2q3opx2Tail (E1 E2 E3 : Expr) : Stmt :=
  .set 26 h2q3opx2PbE ;; Stmt.for 18 (v 9) (h2q3opx2PBody E1 E2) ;; .store h2q3opx2EntE E3

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_tail {σ : State} {r : Set ℤ} {polTab entTab τ code NC n : ℕ} {E1 E2 E3 : Expr}
    {z1 z2 : ℕ → ℤ} {ev : ℤ} (hS : Std lim)
    (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ) (l5 : σ.loc 5 = code)
    (l9 : σ.loc 9 = n) (l13 : σ.loc 13 = NC)
    (hsp : polTab+((τ*NC+code)*n+n)*2 ≤ lim.space) (hent : entTab+τ*NC+code < lim.space)
    (hdis : polTab+((τ*NC+code)*n+n)*2 ≤ entTab+τ*NC+code)
    (hcost : E1.cost ≤ 30 ∧ E2.cost ≤ 30 ∧ E3.cost ≤ 30)
    (hE : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc 18 = j → (∀ x, x ≠ 18 → x ≠ 26 → σ'.loc x = σ.loc x) →
      (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) → σ'.mem y = σ.mem y) →
      r ⊆ r' → ESR lim σ' r' E1 (z1 j) ∧ ESR lim σ' r' E2 (z2 j))
    (hE3 : ∀ (σ' : State) (r' : Set ℤ), (∀ x, x ≠ 18 → x ≠ 26 → σ'.loc x = σ.loc x) →
      (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) → σ'.mem y = σ.mem y) →
      r ⊆ r' → ESR lim σ' r' E3 ev) :
    IEnds lim P d (h2q3opx2Tail E1 E2 E3) σ r (n*100+300)
      (fun σ' r' =>
        (∀ y, (y < polTab+(τ*NC+code)*n*2 ∨ polTab+(τ*NC+code)*n*2+2*n ≤ y) →
          y ≠ entTab+τ*NC+code → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
        (∀ j < n, σ'.mem (polTab+(τ*NC+code)*n*2+2*j) = z1 j ∧
          σ'.mem (polTab+(τ*NC+code)*n*2+2*j+1) = z2 j) ∧
        (∀ i < 2*n, ((polTab+(τ*NC+code)*n*2+i : ℕ) : ℤ) ∈ r') ∧
        σ'.mem (entTab+τ*NC+code) = ev ∧ ((entTab+τ*NC+code : ℕ) : ℤ) ∈ r') := by
  obtain ⟨hc1, hc2, hc3⟩ := hcost
  have hw := hS.space_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (Int.natCast_nonneg _) hw
  have p1 : τ*NC ≤ lim.space := by omega
  have p2 : τ*NC+code ≤ lim.space := by omega
  have p3 : (τ*NC+code)*n ≤ lim.space := by omega
  have p4 : (τ*NC+code)*n*2 ≤ lim.space := by omega
  have p5 : polTab+(τ*NC+code)*n*2 ≤ lim.space := by omega
  have ePb : ESR lim σ r h2q3opx2PbE ((polTab+(τ*NC+code)*n*2 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l2)) (ESR.mulN (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using l4))
      (ESR.var (by simpa using l13)) (hB _ p1)) (ESR.var (by simpa using l5)) (hB _ p2))
      (ESR.var (by simpa using l9)) (hB _ p3)) (ESR.const (n := 2) (by have := hS.const_le; omega)) (hB _ p4)) (hB _ p5)
  unfold h2q3opx2Tail
  refine IEnds.eset ePb (by simp [h2q3opx2PbE, Expr.cost]) ?_
  set σ1 : State := { σ with loc := Function.update σ.loc 26 ((polTab+(τ*NC+code)*n*2 : ℕ) : ℤ) } with hσ1
  have m1 : ∀ x, x ≠ 26 → σ1.loc x = σ.loc x := fun x hx => by simp [hσ1, Function.update_apply, hx]
  have hm1 : σ1.mem = σ.mem := rfl
  refine IEnds.seq (n*100+100) (h2q3opx2_ploop (σ := σ1) (pb := polTab+(τ*NC+code)*n*2) (n := n) (hi := v 9)
    (E1 := E1) (E2 := E2) (z1 := z1) (z2 := z2) hS (by simp [hσ1]) (by omega) hw
    ?_ ⟨by simp [Expr.cost], hc1, hc2⟩ ?_) ?_ (by simp [h2q3opx2PbE, Expr.cost])
  · intro j hj σ' hl ho r'
    have h9 : σ'.loc 9 = n := by rw [ho 9 (by omega), m1 9 (by omega)]; exact l9
    exact ESR.var (lim := lim) (r := r') h9 |> fun h => ⟨h.1, by simpa using h.2.1, h.2.2⟩
  · intro j hj σ' r' hl ho hm hr
    exact hE j hj σ' r' hl (fun x h1 h2 => by rw [ho x h1, m1 x h2]) hm hr
  · rintro σ2 r2 ⟨io, im, iv, ir, ic⟩
    have a3 : σ2.loc 3 = entTab := by rw [io 3 (by omega), m1 3 (by omega)]; exact l3
    have a4 : σ2.loc 4 = τ := by rw [io 4 (by omega), m1 4 (by omega)]; exact l4
    have a5 : σ2.loc 5 = code := by rw [io 5 (by omega), m1 5 (by omega)]; exact l5
    have a13 : σ2.loc 13 = NC := by rw [io 13 (by omega), m1 13 (by omega)]; exact l13
    have q1 : τ*NC ≤ lim.space := by omega
    have eEnt : ESR lim σ2 r2 h2q3opx2EntE ((entTab+τ*NC+code : ℕ) : ℤ) :=
      ESR.addN (ESR.addN (ESR.var (by simpa using a3)) (ESR.mulN (ESR.var (by simpa using a4))
        (ESR.var (by simpa using a13)) (hB _ q1)) (hB _ (by omega))) (ESR.var (by simpa using a5)) (hB _ (by omega))
    have e3 := hE3 σ2 r2 (fun x h1 h2 => by rw [io x h1, m1 x h2]) im ir
    refine IEnds.hstore_last eEnt e3 hent (by simp [h2q3opx2EntE, h2q3opx2PbE, Expr.cost]; omega) ?_
    refine ⟨fun y hy hne => ?_, ir.trans (Set.subset_insert _ _), fun j hj => ?_, fun i hi => Set.mem_insert_of_mem _ (ic i hi), by simp,
      Set.mem_insert _ _⟩
    · simp only [Function.update_apply]
      rw [if_neg hne]; exact im y hy
    · obtain ⟨u1, u2⟩ := iv j hj
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega)]
      exact ⟨u1, u2⟩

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
# H2 / Q3, `policy`, Y2: the match prefix (header stores, `cdig`, the key)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The header stores `ws+1 := F`, `ws+2 := L`, `ws+3 := nmax`, the digits at `ws+4`, then `rest`. -/
def h2q3opx2Dig (A : H2Q3OPAddr) (rest : Stmt) : Stmt :=
  .store (v 6 +' k 1) (v 9) ;; .store (v 6 +' k 2) (v 10) ;; .store (v 6 +' k 3) (v 11) ;;
  .call (A.pcls+2) [v 6, v 4, v 5, v 6 +' k 4] 14 ;; rest

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The digits `code/(nmax+1)^i % (nmax+1)` at `ws+4+i`. -/
theorem h2q3opx2_dig {A : H2Q3OPAddr} {σ : State} {r : Set ℤ} {ws τ code F L nmax T5 : ℕ}
    {Qf : State → Set ℤ → Prop} (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim)
    (l4 : σ.loc 4 = τ) (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F)
    (l10 : σ.loc 10 = L) (l11 : σ.loc 11 = nmax) (hd : d < lim.depth)
    (hsp : ws+4+F*(L+1) ≤ lim.space) (hF : 0 < F)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word)
    {rest : Stmt}
    (hrest : ∀ (σ' : State) (r' : Set ℤ), (∀ x, x ≠ 14 → σ'.loc x = σ.loc x) →
      (∀ y, (y < ws ∨ ws+F*(L+1)+4 ≤ y) → σ'.mem y = σ.mem y) → r ⊆ r' →
      (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r' ∧ σ'.mem (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) →
      IEnds lim P d rest σ' r' T5 Qf) :
    IEnds lim P d (h2q3opx2Dig A rest) σ r (200*((F*(L+1)+1)*(nmax+2))+T5+200) Qf := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hspz : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have hN1 : 1 ≤ F*(L+1) := Nat.mul_pos hF (Nat.succ_pos _) 
  have hFw := hspz F (by nlinarith)
  have hLw := hspz L (by nlinarith)
  have hNC1 : 1 ≤ (nmax+1)^(F*(L+1)) := Nat.one_le_pow _ _ (by omega)
  have hnmw : ((nmax : ℕ) : ℤ)+1 ≤ lim.word := by
    have : nmax+1 ≤ (nmax+1)^(F*(L+1))*(nmax+1) := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : ((nmax+1 : ℕ) : ℤ) ≤ (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at h2 ⊢; omega
  have hsp4 : ws+4 ≤ lim.space := by omega
  have hws4 := hspz _ hsp4
  have hcall : ∀ (σ3 : State) (r3 : Set ℤ), σ3.loc = σ.loc → σ3.mem (ws+1) = F → σ3.mem (ws+2) = L →
      σ3.mem (ws+3) = nmax → (∀ y, y ≠ ws+1 → y ≠ ws+2 → y ≠ ws+3 → σ3.mem y = σ.mem y) →
      r ⊆ r3 → ((ws+1 : ℕ) : ℤ) ∈ r3 → ((ws+2 : ℕ) : ℤ) ∈ r3 → ((ws+3 : ℕ) : ℤ) ∈ r3 →
      IEnds lim P d (.call (A.pcls+2) [v 6, v 4, v 5, v 6 +' k 4] 14 ;; rest) σ3 r3
        (200*((F*(L+1)+1)*(nmax+2))+T5+100) Qf := by
    intro σ3 r3 hl m1 m2 m3 hm hr h1 h2 h3
    have hl4 : σ3.loc 4 = τ := by rw [hl]; exact l4
    have hl5 : σ3.loc 5 = code := by rw [hl]; exact l5
    have hl6 : σ3.loc 6 = ws := by rw [hl]; exact l6
    have e4 : ESR lim σ3 r3 (v 6 +' k 4) ((ws+4 : ℕ) : ℤ) :=
      ESR.addN (ESR.var (by simpa using hl6)) (ESR.const (n := 4) (by omega)) hws4
    refine IEnds.seq (200*((F*(L+1)+1)*(nmax+2))+10) (IEnds.call (args := [v 6, v 4, v 5, v 6 +' k 4])
      (vals := [(ws : ℤ),(τ : ℤ),(code : ℤ),((ws+4 : ℕ) : ℤ)]) (T' := 200*((F*(L+1)+1)*(nmax+2)))
      (R := fun _ μ' r' => (∀ z, (z < ws+4 ∨ ws+4+F*(L+1) ≤ z) → μ' z = σ3.mem z) ∧ r3 ⊆ r' ∧
        (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ))
      (Q := fun σ' r' => ∃ ret μ', ((∀ z, (z < ws+4 ∨ ws+4+F*(L+1) ≤ z) → μ' z = σ3.mem z) ∧ r3 ⊆ r' ∧
        (∀ i < F*(L+1), ((ws+4+i : ℕ) : ℤ) ∈ r') ∧
        ∀ i < F*(L+1), μ' (ws+4+i) = ((code / (nmax+1)^i % (nmax+1) : ℕ) : ℤ)) ∧
        σ' = ⟨Function.update σ3.loc 14 ret, μ'⟩)
      (h2q3ns2_run (addr := A.pcls+2) hP hS m1 m2 m3 h1 h2 h3 (by omega) hsp hcode hBN)
      (fun e he => ?_) ?_ (fun e he => ?_) hd (by simp [Expr.cost]; omega)
      (fun ret μ' r' h => ⟨ret, μ', h, rfl⟩)) ?_ (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · exact e4.1
    · simp [Expr.val, Op.eval, hl4, hl5, hl6]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl
      · trivial
      · trivial
      · trivial
      · exact e4.2.2
    · rintro σ' r' ⟨ret, μ', ⟨k1, k2, k3, k4⟩, rfl⟩
      refine (hrest _ r' (fun x hx => ?_) (fun y hy => ?_) (hr.trans k2) (fun i hi => ⟨k3 i hi, k4 i hi⟩)).mono
        (by omega) (fun _ _ h => h)
      · simp [Function.update_apply, hx, hl]
      · simp only
        rw [k1 y (by omega), hm y (by omega) (by omega) (by omega)]
  unfold h2q3opx2Dig
  refine IEnds.ngkStoreV (ws+1) (F:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l9])
    (by ngk_side [l6]) (by ngk_side [l9]) (by omega) (by ngk_side [l6]) (by ngk_side [l9]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkStoreV (ws+2) (L:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l10])
    (by ngk_side [l6]) (by ngk_side [l10]) (by omega) (by ngk_side [l6]) (by ngk_side [l10]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.ngkStoreV (ws+3) (nmax:ℤ) (by simp [Expr.val, Op.eval, l6]) (by simp [Expr.val, l11])
    (by ngk_side [l6]) (by ngk_side [l11]) (by omega) (by ngk_side [l6]) (by ngk_side [l11]) (by simp [Expr.cost]; try omega) ?_
  refine IEnds.mono (hcall _ _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) (by simp [Expr.cost]; try omega) (fun _ _ h => h)
  · simp
  · simp
  · simp
  · intro y h1 h2 h3; simp [Function.update_apply, h1, h2, h3]
  · intro z hz; simp [hz]
  · simp
  · simp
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
# H2 / Q3, `policy`, Y2: the literal loads of the match tail
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The cell `lt+(key·F₀+f)·2`. -/
def h2q3opx2A1 (F₀ : ℕ) : Expr := v 1 +' (v 16 *' k F₀ +' v 18) *' k 2
def h2q3opx2E1 (F₀ : ℕ) : Expr := M (h2q3opx2A1 F₀)
def h2q3opx2E2 (F₀ : ℕ) : Expr := M (h2q3opx2A1 F₀ +' k 1)
/-- The entry literal `lt+2F₀S+key`. -/
def h2q3opx2E3 (F₀ S : ℕ) : Expr := M (v 1 +' k (2*F₀*S) +' v 16)

section

variable {lim : Limits}

theorem h2q3opx2_esr12 {σ : State} {r : Set ℤ} {lt key F j S : ℕ} {z1 z2 : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = lt) (l16 : σ.loc 16 = key) (l18 : σ.loc 18 = j) (hk : key < S) (hj : j < F)
    (hsp : lt+2*F*S ≤ lim.space)
    (m1 : σ.mem (lt+(key*F+j)*2) = z1) (m2 : σ.mem (lt+(key*F+j)*2+1) = z2)
    (r1 : ((lt+(key*F+j)*2 : ℕ) : ℤ) ∈ r) (r2 : ((lt+(key*F+j)*2+1 : ℕ) : ℤ) ∈ r) :
    ESR lim σ r (h2q3opx2E1 F) z1 ∧ ESR lim σ r (h2q3opx2E2 F) z2 := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  have h1 : (key+1)*F ≤ S*F := Nat.mul_le_mul_right _ hk
  have h2 : key*F+j < S*F := by nlinarith
  have h3 : 2*F*S = (S*F)*2 := by ring
  have hFs : F ≤ lim.space := by nlinarith
  have q1 : key*F ≤ lim.space := by nlinarith
  have q2 : key*F+j ≤ lim.space := by omega
  have q3 : (key*F+j)*2 ≤ lim.space := by omega
  have eA : ESR lim σ r (h2q3opx2A1 F) ((lt+(key*F+j)*2 : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa using l1)) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var (by simpa using l16))
      (ESR.const (n := F) (hB _ hFs)) (hB _ q1)) (ESR.var (by simpa using l18)) (hB _ q2))
      (ESR.const (n := 2) (by omega)) (hB _ q3)) (hB _ (by omega))
  have eA1 : ESR lim σ r (h2q3opx2A1 F +' k 1) ((lt+(key*F+j)*2+1 : ℕ) : ℤ) :=
    ESR.addN eA (ESR.const (n := 1) (by omega)) (hB _ (by omega))
  exact ⟨ESR.load eA (by omega) m1 r1, ESR.load eA1 (by omega) m2 r2⟩

theorem h2q3opx2_esr3 {σ : State} {r : Set ℤ} {lt key F S : ℕ} {ev : ℤ} (hS : Std lim)
    (l1 : σ.loc 1 = lt) (l16 : σ.loc 16 = key) (hk : key < S)
    (hsp : lt+2*F*S+S ≤ lim.space) (hF : 2*F*S ≤ lim.space)
    (m : σ.mem (lt+2*F*S+key) = ev) (r1 : ((lt+2*F*S+key : ℕ) : ℤ) ∈ r) :
    ESR lim σ r (h2q3opx2E3 F S) ev := by
  have hw := hS.space_le
  have hB : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (Nat.cast_le.mpr hz) hw
  exact ESR.load (ESR.addN (ESR.addN (ESR.var (by simpa using l1)) (ESR.const (n := 2*F*S) (hB _ hF))
    (hB _ (by omega))) (ESR.var (by simpa using l16)) (hB _ (by omega))) (by omega) m r1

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
# H2 / Q3, `policy`, Y2: the match branch (digits, key, copy from the literal tables)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The output of a tail. -/
def H2Q3OPOut (ws N F pb ent : ℕ) (m0 : ℕ → ℤ) (r0 : Set ℤ) (z1 z2 : ℕ → ℤ) (ev : ℤ)
    (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  (∀ y, (y < ws ∨ ws+N+4 ≤ y) → (y < pb ∨ pb+2*F ≤ y) → y ≠ ent → μ' y = m0 y) ∧ r0 ⊆ r' ∧
  (∀ j < F, μ' (pb+2*j) = z1 j ∧ μ' (pb+2*j+1) = z2 j) ∧
  (∀ i < 2*F, ((pb+i : ℕ) : ℤ) ∈ r') ∧ μ' ent = ev ∧ ((ent : ℕ) : ℤ) ∈ r'

/-- The match branch. -/
def h2q3opx2Match (A : H2Q3OPAddr) (Gr F S : ℕ) : Stmt :=
  h2q3opx2Dig A (h2q3opx2KBody Gr ;; h2q3opx2Tail (h2q3opx2E1 F) (h2q3opx2E2 F) (h2q3opx2E3 F S))

theorem h2q3opx2_hb (lt key F j S : ℕ) (hk : key < S) (hj : j < F) :
    lt+(key*F+j)*2+1 < lt+2*F*S := by
  have : (key+1)*F ≤ S*F := Nat.mul_le_mul_right _ hk
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3opx2_match {A : H2Q3OPAddr} {σ : State} {r : Set ℤ}
    {lt polTab entTab τ code NC ws F L nmax ut Gr S : ℕ} {gh : ℕ → ℕ} {z1 z2 : ℕ → ℕ → ℤ} {ev : ℕ → ℤ}
    (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim) (hd : d < lim.depth)
    (l1 : σ.loc 1 = lt) (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ)
    (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = F) (l10 : σ.loc 10 = L)
    (l11 : σ.loc 11 = nmax) (l12 : σ.loc 12 = ut) (l13 : σ.loc 13 = NC)
    (hSdef : S = (Gr+1)^(F*(L+1))) (hF : 0 < F) (hspace : ws+4+F*(L+1) ≤ lim.space)
    (hcode : code < (nmax+1)^(F*(L+1)))
    (hBN : (((nmax+1)^(F*(L+1))*(nmax+1) : ℕ) : ℤ) ≤ lim.word)
    (hpwW : (S : ℤ) ≤ lim.word) (hGW : ((Gr+1 : ℕ) : ℤ) ≤ lim.word)
    (hnG : ((nmax*Gr : ℕ) : ℤ) ≤ lim.word) (hGn : (((Gr+1)*nmax : ℕ) : ℤ) ≤ lim.word)
    (hghn : ∀ f < F, gh f ≤ nmax)
    (hu : ∀ f < F, ut+(τ*F+f)*(L+2) < ws ∧ σ.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r)
    (hlay : lt+2*F*S+S ≤ polTab) (hpolws : polTab ≤ ws)
    (hlit : ∀ k < S, (∀ j < F, σ.mem (lt+(k*F+j)*2) = z1 k j ∧ ((lt+(k*F+j)*2 : ℕ) : ℤ) ∈ r ∧
        σ.mem (lt+(k*F+j)*2+1) = z2 k j ∧ ((lt+(k*F+j)*2+1 : ℕ) : ℤ) ∈ r) ∧
      σ.mem (lt+2*F*S+k) = ev k ∧ ((lt+2*F*S+k : ℕ) : ℤ) ∈ r)
    (hsp1 : polTab+((τ*NC+code)*F+F)*2 ≤ lim.space) (hent : entTab+τ*NC+code < lim.space)
    (hdis : polTab+((τ*NC+code)*F+F)*2 ≤ entTab+τ*NC+code) (hsp2 : lt+2*F*S+S ≤ lim.space)
    (hFS : 2*F*S ≤ lim.space) :
    IEnds lim P d (h2q3opx2Match A Gr F S) σ r
      (200*((F*(L+1)+1)*(nmax+2))+(F*((L+1)*(30*Gr+140)+100)+100+(F*100+300))+200)
      (fun σ' r' => ∃ key, key = h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) ∧
        key < S ∧ H2Q3OPOut ws (F*(L+1)) F (polTab+(τ*NC+code)*F*2) (entTab+τ*NC+code) σ.mem r
          (z1 key) (z2 key) (ev key) σ'.mem r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hN1 : 1 ≤ F*(L+1) := Nat.mul_pos hF (Nat.succ_pos _)
  have hS1 : 1 ≤ S := by rw [hSdef]; exact Nat.one_le_pow _ _ (by omega)
  unfold h2q3opx2Match
  refine IEnds.mono (h2q3opx2_dig hP hS l4 l5 l6 l9 l10 l11 hd hspace hF hcode hBN
    (T5 := F*((L+1)*(30*Gr+140)+100)+100+(F*100+300)) ?_) le_rfl (fun _ _ h => h)
  intro σ' r' hl hm hr hdg
  have a1 : σ'.loc 1 = lt := by rw [hl 1 (by omega), l1]
  have a2 : σ'.loc 2 = polTab := by rw [hl 2 (by omega), l2]
  have a3 : σ'.loc 3 = entTab := by rw [hl 3 (by omega), l3]
  have a4 : σ'.loc 4 = τ := by rw [hl 4 (by omega), l4]
  have a5 : σ'.loc 5 = code := by rw [hl 5 (by omega), l5]
  have a6 : σ'.loc 6 = ws := by rw [hl 6 (by omega), l6]
  have a9 : σ'.loc 9 = F := by rw [hl 9 (by omega), l9]
  have a10 : σ'.loc 10 = L := by rw [hl 10 (by omega), l10]
  have a12 : σ'.loc 12 = ut := by rw [hl 12 (by omega), l12]
  have a13 : σ'.loc 13 = NC := by rw [hl 13 (by omega), l13]
  have hwz : (0:ℤ) ≤ lim.word := by omega
  have hBg : ∀ z : ℕ, (z : ℤ) ≤ lim.word → z ≤ lim.word.toNat := fun z h => by omega
  have hdgle : ∀ i, code/(nmax+1)^i%(nmax+1)*Gr ≤ nmax*Gr := fun i =>
    Nat.mul_le_mul_right Gr (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos nmax)))
  have hghle : ∀ f < F, (Gr+1)*gh f ≤ (Gr+1)*nmax := fun f hf => Nat.mul_le_mul_left _ (hghn f hf)
  have hLN : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hL1 : L+1 ≤ lim.space := by omega
  have env : H2Q3OPKeyEnv lim Gr F L ws (fun i => code/(nmax+1)^i%(nmax+1)) gh σ'.mem r' lim.word.toNat :=
    { hdig := fun i hi => ⟨(hdg i hi).2, (hdg i hi).1⟩
      hsp := hspace
      sp := hBg _ hw
      bw := by omega
      pw := by rw [← hSdef]; exact hBg _ hpwW
      g1 := hBg _ hGW
      dgG := fun i hi => hBg _ (le_trans (Nat.cast_le.mpr (hdgle i)) hnG)
      ghG := fun f hf => hBg _ (le_trans (Nat.cast_le.mpr (hghle f hf)) hGn)
      L1 := hBg _ (le_trans (Nat.cast_le.mpr hL1) hw)
      L2 := hBg _ (le_trans (Nat.cast_le.mpr (by omega : L+2 ≤ lim.space)) hw) }
  have hu' : ∀ f < F, ut+(τ*F+f)*(L+2) < lim.space ∧ σ'.mem (ut+(τ*F+f)*(L+2)) = gh f ∧
      ((ut+(τ*F+f)*(L+2) : ℕ) : ℤ) ∈ r' := fun f hf => by
    obtain ⟨u1, u2, u3⟩ := hu f hf
    exact ⟨by omega, by rw [hm _ (Or.inl u1), u2], hr u3⟩
  refine IEnds.seq (F*((L+1)*(30*Gr+140)+100)+100) (h2q3opx2_kbody (σ := σ') (r := r')
    (dg := fun i => code/(nmax+1)^i%(nmax+1)) (gh := gh) (Bg := lim.word.toNat) hS env hu' a4 a6 a9 a10 a12) ?_ (by omega)
  rintro σ4 r4 ⟨k16, ko, km, rfl⟩
  have b1 : σ4.loc 1 = lt := by rw [ko 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a1]
  have b2 : σ4.loc 2 = polTab := by rw [ko 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a2]
  have b3 : σ4.loc 3 = entTab := by rw [ko 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a3]
  have b4 : σ4.loc 4 = τ := by rw [ko 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a4]
  have b5 : σ4.loc 5 = code := by rw [ko 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a5]
  have b9 : σ4.loc 9 = F := by rw [ko 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a9]
  have b13 : σ4.loc 13 = NC := by rw [ko 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), a13]
  have hk : h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) < S := by
    rw [hSdef]; exact h2q3opx2_key_lt _ _ _ _ _
  obtain ⟨key, hkey⟩ : ∃ key, key = h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) := ⟨_, rfl⟩
  rw [← hkey] at hk
  have k16' : σ4.loc 16 = key := by rw [k16, hkey]
  have hb : ∀ j < F, lt+(key*F+j)*2+1 < lt+2*F*S := by
    intro j hj
    exact h2q3opx2_hb lt key F j S hk hj
  have hlk := hlit key hk
  refine IEnds.mono (h2q3opx2_tail (σ := σ4) (r := r4) (polTab := polTab) (entTab := entTab) (τ := τ) (code := code)
    (NC := NC) (n := F) (z1 := z1 key) (z2 := z2 key) (ev := ev key) hS b2 b3 b4 b5 b9 b13 hsp1 hent hdis
    ⟨by simp [h2q3opx2E1, h2q3opx2A1, Expr.cost], by simp [h2q3opx2E2, h2q3opx2A1, Expr.cost],
      by simp [h2q3opx2E3, Expr.cost]⟩ ?_ ?_) (by omega) ?_
  · intro j hj σ'' r'' h18 hloc hmem hr''
    have c1 : σ''.loc 1 = lt := by rw [hloc 1 (by omega) (by omega), b1]
    have c16 : σ''.loc 16 = key := by rw [hloc 16 (by omega) (by omega), k16']
    have hbj := hb j hj
    obtain ⟨q1, q2, q3, q4⟩ := hlk.1 j hj
    have hpb : polTab ≤ polTab+(τ*NC+code)*F*2 := by omega
    exact h2q3opx2_esr12 (σ := σ'') (r := r'') (S := S) hS c1 c16 h18 hk hj (by omega)
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q1)
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q3)
      (hr''  (hr q2)) (hr'' (hr q4))
  · intro σ'' r'' hloc hmem hr''
    have c1 : σ''.loc 1 = lt := by rw [hloc 1 (by omega) (by omega), b1]
    have c16 : σ''.loc 16 = key := by rw [hloc 16 (by omega) (by omega), k16']
    obtain ⟨q1, q2⟩ := hlk.2
    exact h2q3opx2_esr3 (σ := σ'') (r := r'') hS c1 c16 hk hsp2 hFS
      (by rw [hmem _ (Or.inl (by omega)), km, hm _ (Or.inl (by omega))]; exact q1) (hr'' (hr q2))
  · rintro σ'' r'' ⟨t1, t2, t3, t4, t5, t6⟩
    refine ⟨key, hkey, hk, fun y h1 h2 h3 => ?_, hr.trans t2, t3, t4, t5, t6⟩
    rw [t1 y h2 h3, km, hm y h1]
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
# H2 / Q3, `policy`, Y2: the reads of `pcls`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- Reads: `7 rd`, `8 geo`, `9 F`, `10 L`, `11 nmax`, `12 ut`, `15 nmax+1`, `24 F(L+1)`. -/
def h2q3opx2Rd : Stmt :=
  .set 7 (M (v 0 +' k 1)) ;; .set 8 (M (v 7 +' k 3)) ;; .set 9 (M (v 8)) ;;
  .set 10 (M (v 8 +' k 2)) ;; .set 11 (M (v 8 +' k 3)) ;; .set 12 (M (v 8 +' k 6)) ;;
  .set 15 (v 11 +' k 1) ;; .set 24 (v 9 *' (v 10 +' k 1))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx2Rd_run {σ : State} {r : Set ℤ} {r₀ rd geo F L nmax ut : ℕ}
    (hS : Std lim) (h0 : σ.loc 0 = r₀)
    (a1 : σ.mem (r₀+1) = rd) (l1 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (b1 : σ.mem (rd+3) = geo) (m1 : ((rd+3 : ℕ) : ℤ) ∈ r)
    (c0 : σ.mem geo = F) (c2 : σ.mem (geo+2) = L) (c3 : σ.mem (geo+3) = nmax)
    (c6 : σ.mem (geo+6) = ut) (n0 : (geo : ℤ) ∈ r) (n2 : ((geo+2 : ℕ) : ℤ) ∈ r)
    (n3 : ((geo+3 : ℕ) : ℤ) ∈ r) (n6 : ((geo+6 : ℕ) : ℤ) ∈ r)
    (hs1 : r₀+1 < lim.space) (hs2 : rd+3 < lim.space) (hs3 : geo+6 < lim.space)
    (hB : nmax+1 ≤ lim.space) (hF : 0 < F) (hN : F*(L+1) ≤ lim.space) :
    IEnds lim P d h2q3opx2Rd σ r 300 fun σ' r' =>
      (∀ x, x < 7 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 9 = F ∧
      σ'.loc 10 = L ∧ σ'.loc 11 = nmax ∧ σ'.loc 12 = ut ∧ σ'.loc 15 = ((nmax+1 : ℕ) : ℤ) ∧
      σ'.loc 24 = ((F*(L+1) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold h2q3opx2Rd
  have hNn : (0 : ℤ) ≤ ((F*(L+1) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hNn2 : (0 : ℤ) ≤ (F : ℤ)*((L : ℤ)+1) := by positivity
  have hL1 : L+1 ≤ F*(L+1) := Nat.le_mul_of_pos_left _ hF
  have hNz : ((F*(L+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hw
  have hNz' : (F : ℤ)*((L : ℤ)+1) ≤ lim.word := by push_cast at hNz; exact hNz
  have hLz : (L : ℤ)+1 ≤ lim.word := le_trans (by exact_mod_cast hL1) hNz
  refine IEnds.ngkSetV (rd : ℤ) (by rw [ngk_ldval (A := r₀) h0]; exact a1)
    (by ngk_side [h0]) (by ngk_side [h0, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := rd) (by simp [Function.update_apply])]; exact b1)
    (by ngk_side []) (by ngk_side [m1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact c0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ut : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact c6)
    (by ngk_side []) (by ngk_side [n6]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((nmax+1 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((F*(L+1) : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply])
    (by ngk_side [hNz', hLz, hNn]) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨fun x hx => ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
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
# H2 / Q3, `policy`, Y2: the postcondition of `pcls` and the tails' outputs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {F₀ L₀ : ℕ}

/-- The result of one `pcls` call (the postcondition of `H2Q3OPClsSpec`). -/
def H2Q3OPClsPost (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < ws ∨ ws+o.F*(o.L+1)+4 ≤ y) ∧
    (y < polTab+(τ.val*o.NC+code)*o.F*2 ∨ polTab+(τ.val*o.NC+code+1)*o.F*2 ≤ y) ∧
    y ≠ entTab+τ.val*o.NC+code) mem μ' ∧ live ⊆ r' ∧
  oracleLightDenseSpan r' (polTab+(τ.val*o.NC+code)*o.F*2) (o.F*2) ∧
  oracleLightDenseSpan r' (entTab+τ.val*o.NC+code) 1 ∧
  μ' (entTab+τ.val*o.NC+code) = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ) ∧
  ∀ f : Fin o.F, Seg μ' (polTab+((τ.val*o.NC+code)*o.F+f.val)*2)
    [((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ),
      ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ)]

theorem h2q3opx2_post_of_out (R : H2Q3OPRule C F₀ L₀) (o : H2Q3OPObj C x hp) (mem : ℕ → ℤ)
    (live : Set ℤ) (polTab entTab ws : ℕ) (τ : Fin o.T) (code : ℕ) (μ' : ℕ → ℤ) (r' r0 : Set ℤ)
    (z1 z2 : ℕ → ℤ) (ev : ℤ) (hl : live ⊆ r0)
    (hOut : H2Q3OPOut ws (o.F*(o.L+1)) o.F (polTab+(τ.val*o.NC+code)*o.F*2)
      (entTab+τ.val*o.NC+code) mem r0 z1 z2 ev μ' r')
    (hz : ∀ f : Fin o.F, z1 f.val = ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).1.val : ℤ) ∧
      z2 f.val = ((o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f).2.val : ℤ))
    (hev : ev = (o.ent R τ (h2Q3ClsOf (o.G.fam τ) code) : ℤ)) :
    H2Q3OPClsPost R o mem live polTab entTab ws τ code μ' r' := by
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := hOut
  refine ⟨fun y ⟨h1, h2, h3⟩ => ?_, hl.trans t2, ?_, ?_, by rw [t5, hev], fun f => ?_⟩
  · refine t1 y h1 ?_ h3
    have : (τ.val*o.NC+code+1)*o.F*2 = (τ.val*o.NC+code)*o.F*2+2*o.F := by ring
    omega
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have := t4 n (by omega)
    simpa using this
  · intro i h0 hi
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hn : n = 0 := by omega
    subst hn
    simpa using t6
  · intro i hi
    have hf := f.isLt
    obtain ⟨u1, u2⟩ := t3 f.val hf
    obtain ⟨v1, v2⟩ := hz f
    have e : polTab+((τ.val*o.NC+code)*o.F+f.val)*2 = polTab+(τ.val*o.NC+code)*o.F*2+2*f.val := by ring
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp only [e, add_zero, List.getElem_cons_zero]; rw [u1, v1]
    · simp only [e, List.getElem_cons_succ, List.getElem_cons_zero]
      rw [show polTab+(τ.val*o.NC+code)*o.F*2+2*f.val+1 = polTab+(τ.val*o.NC+code)*o.F*2+2*f.val+1 from rfl, u2, v2]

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
# H2 / Q3, `policy`, Y2: the key of a class code, the literal length
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx2_keypre_congr (Gr L L' m m' : ℕ) (dg dg' gh gh' : ℕ → ℕ) (hL : L = L') (hm : m = m')
    (hdg : ∀ i < m, dg i = dg' i) (hgh : ∀ i < m, gh (i/(L+1)) = gh' (i/(L+1))) :
    h2q3opx2KeyPre Gr L dg gh m = h2q3opx2KeyPre Gr L' dg' gh' m' := by
  subst hL hm
  unfold h2q3opx2KeyPre
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  unfold h2q3opx2Term
  rw [hdg i this, hgh i this]

theorem h2q3opx2_key_cls {F : ℕ} (Gr : ℕ) (fam : Mix.UnitFam F) (L nmax : ℕ) (hL : fam.L = L)
    (hN : fam.nmax = nmax) (code : ℕ) (gh : ℕ → ℕ) (hgh : ∀ f (hf : f < F), gh f = (fam.U ⟨f, hf⟩).h) :
    h2Q3OPKey Gr fam (h2Q3ClsOf fam code) =
      h2q3opx2KeyPre Gr L (fun i => code/(nmax+1)^i%(nmax+1)) gh (F*(L+1)) := by
  rw [h2q3opx2_key_eq]
  refine h2q3opx2_keypre_congr _ _ _ _ _ _ _ _ _ hL (by rw [hL]) (fun i hi => ?_) (fun i hi => ?_)
  · have hlt : i/(fam.L+1) < F := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hi
    simp only [dif_pos hlt]
    unfold h2Q3ClsOf
    have : (i/(fam.L+1))*(fam.L+1) + i%(fam.L+1) = i := Nat.div_add_mod' i _
    simp only [this, hN]
  · have hlt : i/(fam.L+1) < F := by
      rw [Nat.div_lt_iff_lt_mul (Nat.succ_pos _)]; exact hi
    simp only [dif_pos hlt]
    exact (hgh _ hlt).symm

theorem h2q3opx2_lits_len {C : MixCert} {F₀ L₀ : ℕ} (R : H2Q3OPRule C F₀ L₀) :
    (h2Q3OPLits R).length = 2*F₀*h2Q3OPS R+h2Q3OPS R := by
  unfold h2Q3OPLits
  simp [List.length_flatMap]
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
# H2 / Q3, `policy`, Y2: the word bound consequences
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem h2q3opx2_wd (X S Gr m E : ℕ) (hX : 2 ≤ X) (hm : m ≤ X) (hE : X^2*(S+Gr+2) ≤ E) :
    S ≤ E ∧ Gr+1 ≤ E ∧ m*Gr ≤ E ∧ (Gr+1)*m ≤ E := by
  have h1 : X ≤ X^2 := by nlinarith
  have h2 : X^2*(S+Gr+2) = X^2*S+X^2*Gr+X^2*2 := by ring
  have h3 : S ≤ X^2*S := Nat.le_mul_of_pos_left _ (by nlinarith)
  have h4 : Gr ≤ X^2*Gr := Nat.le_mul_of_pos_left _ (by nlinarith)
  have h5 : m*Gr ≤ X^2*Gr := Nat.mul_le_mul_right _ (le_trans hm h1)
  have h6 : (Gr+1)*m ≤ (Gr+1)*X^2 := Nat.mul_le_mul_left _ (le_trans hm h1)
  have h7 : (Gr+1)*X^2 = X^2*Gr+X^2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.zero_le (X^2*S), Nat.zero_le (X^2*Gr), Nat.zero_le (X^2)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the match branch for the objects of the stage
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}

set_option maxHeartbeats 1600000 in
theorem h2q3opx2_mbr {A : H2Q3OPAddr} (hP : P[A.pcls+2]? = some h2q3ns2Body) (hS : Std lim)
    (hd : d < lim.depth) (o : H2Q3OPObj C x hp) (R : H2Q3OPRule C o.F o.L)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {lt polTab entTab ws ut : ℕ} (τ : Fin o.T) {code : ℕ}
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hcode : code < o.NC) (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab)
    (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hlw : lt+(h2Q3OPLits R).length ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word)
    (hutab : ut+o.T*o.F*(o.L+2) ≤ o.r₀)
    (hU : ∀ (τ : Fin o.T) (f : Fin o.F), mem (ut+(τ.val*o.F+f.val)*(o.L+2)) =
        (((o.G.fam τ).U f).h : ℤ) ∧ ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) ∈ live)
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (l1 : σ.loc 1 = lt) (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ.val)
    (l5 : σ.loc 5 = code) (l6 : σ.loc 6 = ws) (l9 : σ.loc 9 = o.F) (l10 : σ.loc 10 = o.L)
    (l11 : σ.loc 11 = o.nmax) (l12 : σ.loc 12 = ut) (l13 : σ.loc 13 = o.NC) :
    IEnds lim P d (h2q3opx2Match A R.Gr o.F (h2Q3OPS R)) σ r
      (200*((o.F*(o.L+1)+1)*(o.nmax+2))+(o.F*((o.L+1)*(30*R.Gr+140)+100)+100+(o.F*100+300))+200)
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hr5 := hRec.2.2.1
  obtain ⟨-, -, hLn, -, -⟩ := hRec.2.2.2
  have hlen := h2q3opx2_lits_len R
  have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hS.space_le
  have hX : x.n+h2QSites x hp+2 ≤ x.n+h2QSites x hp+2 := le_rfl
  have hE : (x.n+h2QSites x hp+2)^2*(h2Q3OPS R+R.Gr+2) ≤ h2Q3OPWord R x hp := by
    unfold h2Q3OPWord; omega
  have hnm : o.nmax ≤ x.n+h2QSites x hp+2 := by
    have : o.T*o.NC ≥ o.NC := Nat.le_mul_of_pos_left _ hT
    omega
  obtain ⟨q1, q2, q3, q4⟩ := h2q3opx2_wd (x.n+h2QSites x hp+2) (h2Q3OPS R) R.Gr o.nmax _ (by omega) hnm hE
  have hTNC : τ.val*o.NC+code < o.T*o.NC := h2q3_idx_lt τ.isLt hcode
  have hTNF : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ o.T*o.NC by omega)
    linarith only [this]
  have hfam := hLn τ
  have hliveL : ∀ i < (h2Q3OPLits R).length, ((lt+i : ℕ) : ℤ) ∈ r := fun i hi => hr (by
    have := hld i (Int.natCast_nonneg i) (by exact_mod_cast hi)
    push_cast; exact this)
  have hgetL : ∀ i (hi : i < (h2Q3OPLits R).length), mem (lt+i) = (h2Q3OPLits R)[i] := fun i hi => hlits i hi
  let gh : ℕ → ℕ := fun f => if h : f < o.F then (((o.G.fam τ).U ⟨f,h⟩).h) else 0
  let z1 : ℕ → ℕ → ℤ := fun k j => if h : j < o.F then ((R.selT k ⟨j,h⟩).1.val : ℤ) else 0
  let z2 : ℕ → ℕ → ℤ := fun k j => if h : j < o.F then ((R.selT k ⟨j,h⟩).2.val : ℤ) else 0
  have hmain := h2q3opx2_match (A := A) (σ := σ) (r := r) (lt := lt) (polTab := polTab) (entTab := entTab)
    (τ := τ.val) (code := code) (NC := o.NC) (ws := ws) (F := o.F) (L := o.L) (nmax := o.nmax) (ut := ut)
    (Gr := R.Gr) (S := h2Q3OPS R) (gh := gh) (z1 := z1) (z2 := z2) (ev := fun k => (R.entT k : ℤ))
    hP hS hd l1 l2 l3 l4 l5 l6 l9 l10 l11 l12 l13 rfl hF (by omega) hcode (hwE _ w2) (hwE _ q1) (hwE _ q2)
    (hwE _ q3) (hwE _ q4) ?_ ?_ (by omega) (by omega) ?_ (by omega) (by omega) (by omega) (by omega) (by omega)
  · refine IEnds.mono hmain le_rfl ?_
    rintro σ' r' ⟨key, hkey, hk, hout⟩
    rw [hσm] at hout
    have hkc : h2Q3OPKey R.Gr (o.G.fam τ) (h2Q3ClsOf (o.G.fam τ) code) = key := by
      rw [hkey]
      exact h2q3opx2_key_cls R.Gr (o.G.fam τ) o.L o.nmax hfam.1 hfam.2 code gh (fun f hf => by simp [gh, hf])
    refine h2q3opx2_post_of_out R o mem live polTab entTab ws τ code σ'.mem r' r (z1 key) (z2 key) (R.entT key : ℤ) hr
      hout (fun f => ?_) ?_
    · have hsel : o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f = R.selT key f := by
        unfold H2Q3OPObj.sel h2Q3OPSel
        rw [dif_pos ⟨rfl, hfam.1⟩, hkc]; rfl
      rw [hsel]
      simp [z1, z2, f.isLt]
    · unfold H2Q3OPObj.ent h2Q3OPEnt
      rw [if_pos ⟨rfl, hfam.1⟩, hkc]
  · intro f hf
    simp only [gh, dif_pos hf]
    exact le_trans ((o.G.fam τ).U ⟨f, hf⟩).hh (le_trans ((o.G.fam τ).hn ⟨f, hf⟩) hfam.2.le)
  · intro f hf
    obtain ⟨u1, u2⟩ := hU τ ⟨f, hf⟩
    have hidx : (τ.val*o.F+f)*(o.L+2) < o.T*o.F*(o.L+2) :=
      h2q3_idx_lt (h2q3_idx_lt τ.isLt hf) (by omega : 0 < o.L+2)
    refine ⟨by omega, ?_, hr u2⟩
    rw [hσm, u1]; simp [gh, hf]
  · intro k hk
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨h0, e0⟩ := h2q3opx2_lits_sel R k hk ⟨j, hj⟩ ⟨0, by norm_num⟩
      obtain ⟨h1, e1⟩ := h2q3opx2_lits_sel R k hk ⟨j, hj⟩ ⟨1, by norm_num⟩
      have h0' : (k*o.F+j)*2 < (h2Q3OPLits R).length := by simpa using h0
      have h1' : (k*o.F+j)*2+1 < (h2Q3OPLits R).length := by simpa using h1
      have e0' : (h2Q3OPLits R)[(k*o.F+j)*2]'h0' = ((R.selT k ⟨j, hj⟩).1.val : ℤ) := by simpa using e0
      have e1' : (h2Q3OPLits R)[(k*o.F+j)*2+1]'h1' = ((R.selT k ⟨j, hj⟩).2.val : ℤ) := by simpa using e1
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hσm, hgetL _ h0', e0']; simp [z1, hj]
      · exact hliveL _ h0'
      · rw [hσm, Nat.add_assoc lt, hgetL _ h1', e1']; simp [z2, hj]
      · exact hliveL _ h1'
    · obtain ⟨h0, e0⟩ := h2q3opx2_lits_ent R k hk
      refine ⟨?_, ?_⟩
      · rw [hσm, Nat.add_assoc lt, hgetL _ h0, e0]
      · rw [Nat.add_assoc lt]; exact hliveL _ h0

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
# H2 / Q3, `policy`, Y2: the default branch and the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The default branch. -/
def h2q3opx2Dflt (a b : ℕ) : Stmt := h2q3opx2Tail (k a) (k b) (k 0)

/-- The body of `pcls`. -/
def h2q3opx2Body (A : H2Q3OPAddr) (Gr F₀ L₀ S a b : ℕ) : Stmt :=
  h2q3opx2Rd ;; .call (A.pcls+1) [v 15, v 24] 13 ;;
  .ite (v 9 =' k F₀) (.ite (v 10 =' k L₀) (h2q3opx2Match A Gr F₀ S) (h2q3opx2Dflt a b))
    (h2q3opx2Dflt a b)

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {F₀ L₀ : ℕ}

theorem h2q3opx2_dbr (hS : Std lim) (o : H2Q3OPObj C x hp) (R : H2Q3OPRule C F₀ L₀)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {polTab entTab ws : ℕ} (τ : Fin o.T) {code : ℕ}
    (hcode : code < o.NC) (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space)
    (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) (hnm : ¬ (o.F = F₀ ∧ o.L = L₀))
    {σ : State} {r : Set ℤ} (hσm : σ.mem = mem) (hr : live ⊆ r)
    (l2 : σ.loc 2 = polTab) (l3 : σ.loc 3 = entTab) (l4 : σ.loc 4 = τ.val)
    (l5 : σ.loc 5 = code) (l9 : σ.loc 9 = o.F) (l13 : σ.loc 13 = o.NC) :
    IEnds lim P d (h2q3opx2Dflt R.dflt.1.val R.dflt.2.val) σ r (o.F*100+300)
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpow, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨-, -, hLn, -, -⟩ := hRec.2.2.2
  have hfam := hLn τ
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hS.space_le
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hda : R.dflt.1.val ≤ h2Q3OPWord R x hp := by unfold h2Q3OPWord; omega
  have hdb : R.dflt.2.val ≤ h2Q3OPWord R x hp := by unfold h2Q3OPWord; omega
  have hTNC : τ.val*o.NC+code < o.T*o.NC := h2q3_idx_lt τ.isLt hcode
  have hTNF : ((τ.val*o.NC+code)*o.F+o.F)*2 ≤ o.T*o.NC*o.F*2 := by
    have := Nat.mul_le_mul_right o.F (show τ.val*o.NC+code+1 ≤ o.T*o.NC by omega)
    nlinarith
  have hc1 := hS.const_le
  unfold h2q3opx2Dflt
  refine IEnds.mono (h2q3opx2_tail (σ := σ) (r := r) (polTab := polTab) (entTab := entTab) (τ := τ.val)
    (code := code) (NC := o.NC) (n := o.F) (z1 := fun _ => ((R.dflt.1.val : ℕ) : ℤ))
    (z2 := fun _ => ((R.dflt.2.val : ℕ) : ℤ)) (ev := ((0 : ℕ) : ℤ)) hS l2 l3 l4 l5 l9 l13
    (by omega) (by omega) (by omega) ⟨by simp [Expr.cost], by simp [Expr.cost], by simp [Expr.cost]⟩
    (fun j hj σ' r' _ _ _ _ => ⟨ESR.const (hwE _ hda), ESR.const (hwE _ hdb)⟩)
    (fun σ' r' _ _ _ => ESR.const (by omega))) le_rfl ?_
  rintro σ' r' ⟨t1, t2, t3, t4, t5, t6⟩
  have hfs : ∀ f : Fin o.F, ¬ (o.F = F₀ ∧ (o.G.fam τ).L = L₀) := fun f h => hnm ⟨h.1, hfam.1.symm.trans h.2⟩
  refine h2q3opx2_post_of_out R o mem live polTab entTab ws τ code σ'.mem r' r (fun _ => ((R.dflt.1.val : ℕ) : ℤ))
    (fun _ => ((R.dflt.2.val : ℕ) : ℤ)) ((0 : ℕ) : ℤ) hr
    ⟨fun y _ h2 h3 => by rw [t1 y h2 h3, hσm], t2, t3, t4, t5, t6⟩ (fun f => ?_) ?_
  · have : o.sel R τ (h2Q3ClsOf (o.G.fam τ) code) f = R.dflt := by
      unfold H2Q3OPObj.sel h2Q3OPSel
      rw [dif_neg (hfs f)]
    rw [this]; exact ⟨rfl, rfl⟩
  · unfold H2Q3OPObj.ent h2Q3OPEnt
    rw [if_neg (fun h => hnm ⟨h.1, hfam.1.symm.trans h.2⟩)]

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
# H2 / Q3, `policy`, Y2: the time bound
-/

namespace APSPResearch
namespace Frontier

theorem h2q3opx2_time (F L nmax Gr : ℕ) (hF : 1 ≤ F) :
    300+(14*(F*(L+1))+44)+(200*((F*(L+1)+1)*(nmax+2))+(F*((L+1)*(30*Gr+140)+100)+100+(F*100+300))+200+20) ≤
      1000*((F*(L+1)+1)*(nmax+2)*(Gr+2)+2*F+2) := by
  obtain ⟨N, hN⟩ : ∃ N, N = F*(L+1) := ⟨_, rfl⟩
  have h1 : F*((L+1)*(30*Gr+140)+100) = N*(30*Gr+140)+100*F := by rw [hN]; ring
  have hNF : F ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by omega)
  rw [h1, ← hN]
  have h2 : (N+1)*(nmax+2) ≥ N+1 := Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = (N+1)*(nmax+2) := ⟨_, rfl⟩
  rw [← hK] at h2 ⊢
  have h3 : K*(Gr+2) ≥ K*2 := Nat.mul_le_mul_left _ (by omega)
  have h4 : N*(30*Gr+140) ≤ 70*(K*(Gr+2)) := by nlinarith
  nlinarith

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, `policy`, Y2: the run of the body of `pcls`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
  {F₀ L₀ : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3opx2_run {A : H2Q3OPAddr} (R : H2Q3OPRule C F₀ L₀)
    (hpow : P[A.pcls+1]? = some h2q3opx2PowBody) (hns : P[A.pcls+2]? = some h2q3ns2Body)
    (hS : Std lim) (hd : d+4 ≤ lim.depth) (o : H2Q3OPObj C x hp)
    {mem : ℕ → ℤ} {live : Set ℤ} (hRec : o.Rec Q ps lim hn source plan b hb mem live)
    {lt polTab entTab ws : ℕ} (τ : Fin o.T) {code : ℕ}
    (hlits : Seg mem lt (h2Q3OPLits R)) (hld : oracleLightDenseSpan live lt (h2Q3OPLits R).length)
    (hcode : code < o.NC) (hfl : o.fr₀ ≤ lt) (hlp : lt+(h2Q3OPLits R).length ≤ polTab)
    (hpw : polTab+o.T*o.NC*o.F*2 ≤ ws) (hpe : polTab+o.T*o.NC*o.F*2 ≤ entTab)
    (hew : entTab+o.T*o.NC ≤ ws) (hlw : lt+(h2Q3OPLits R).length ≤ ws)
    (hsp : ws+o.F*(o.L+1)+4 ≤ lim.space) (hw : ((h2Q3OPWord R x hp : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val)
      ⟨frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),(ws : ℤ)], mem⟩ live
      (300+(14*(o.F*(o.L+1))+44)+(200*((o.F*(o.L+1)+1)*(o.nmax+2))+
        (o.F*((o.L+1)*(30*R.Gr+140)+100)+100+(o.F*100+300))+200+20))
      (fun σ' r' => H2Q3OPClsPost R o mem live polTab entTab ws τ code σ'.mem r') := by
  obtain ⟨hF, hFs, hT, hLs, hcap, hpowle, -⟩ := h2q3opx_atoms o hRec
  obtain ⟨geo, ut, a1, a2, a3, a4, al, b1, bl, b2, c0, c1', c2, c3, c6, cl, c7, c8, hU⟩ :=
    h2q3opx2_reads o hRec
  obtain ⟨w1, w2, w3⟩ := h2q3opx3_word_nc (R := R) o hRec
  have hr5 := hRec.2.2.1
  have hlen := h2q3opx2_lits_len R
  have hsw := hS.space_le
  have hspz : ∀ n : ℕ, n ≤ lim.space → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hsw
  have hwE : ∀ n : ℕ, n ≤ h2Q3OPWord R x hp → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hw
  have hTN : o.NC ≤ o.T*o.NC := Nat.le_mul_of_pos_left _ hT
  have hNCsp : o.NC ≤ lim.space := by omega
  have hnm : o.nmax+1 ≤ lim.space := by omega
  have hLN : o.L+1 ≤ o.F*(o.L+1) := Nat.le_mul_of_pos_left _ hF
  unfold h2q3opx2Body
  refine IEnds.seq 300 (h2q3opx2Rd_run (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(o.r₀ : ℤ),(lt : ℤ),(polTab : ℤ),(entTab : ℤ),(τ.val : ℤ),(code : ℤ),(ws : ℤ)], mem⟩)
    (r := live) hS (by simp [frame]) a1 (al 1 (by norm_num)) b1 bl c0 c2 c3 c6
    (by simpa using cl 0 (by norm_num)) (cl 2 (by norm_num)) (cl 3 (by norm_num)) (cl 6 (by norm_num))
    (by omega) (by omega) (by omega) hnm hF (by omega)) ?_ (by omega)
  rintro σ1 r1 ⟨hl, hm1, rfl, l9, l10, l11, l12, l15, l24⟩
  have hBw : ((o.nmax+1 : ℕ) : ℤ) ≤ lim.word := hspz _ hnm
  have hNw : ((o.F*(o.L+1) : ℕ) : ℤ) ≤ lim.word := hspz _ (by omega)
  have hNCw : (o.NC : ℤ) ≤ lim.word := hwE _ (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) w1)
  have hpm := h2q3opx2_pow_meets (lim := lim) (P := P) (d := d+1) hpow hS (o.nmax+1) (o.F*(o.L+1))
    σ1.mem r1 (by exact_mod_cast hNCw) (by omega) hBw hNw
  refine IEnds.seq (14*(o.F*(o.L+1))+44) (IEnds.call (args := [v 15, v 24])
    (vals := [((o.nmax+1 : ℕ) : ℤ),((o.F*(o.L+1) : ℕ) : ℤ)]) (T' := 14*(o.F*(o.L+1))+40)
    (R := fun ret μ' r' => ret = ((o.nmax+1)^(o.F*(o.L+1)) : ℕ) ∧ μ' = σ1.mem ∧ r1 ⊆ r')
    (Q := fun σ' r' => σ' = ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ ∧ r1 ⊆ r') hpm
    (fun e he => ?_) ?_ (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega)
    (fun ret μ' r' h => by
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      refine ⟨?_, h3⟩
      have : ret = (o.NC : ℤ) := by rw [h1]; rfl
      rw [this])) ?_ (by omega)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  · simp [Expr.val, l15, l24]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl <;> trivial
  rintro σ2 r2 ⟨rfl, hr2⟩
  have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
  have m9 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 9 = o.F := by simp [Function.update_apply, l9]
  have m10 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 10 = o.L := by simp [Function.update_apply, l10]
  have m1 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 1 = lt := by
    simp [Function.update_apply, hl 1 (by norm_num), frame]
  have m2 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 2 = polTab := by
    simp [Function.update_apply, hl 2 (by norm_num), frame]
  have m3 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 3 = entTab := by
    simp [Function.update_apply, hl 3 (by norm_num), frame]
  have m4 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 4 = τ.val := by
    simp [Function.update_apply, hl 4 (by norm_num), frame]
  have m5 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 5 = code := by
    simp [Function.update_apply, hl 5 (by norm_num), frame]
  have m6 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 6 = ws := by
    simp [Function.update_apply, hl 6 (by norm_num), frame]
  have m11 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 11 = o.nmax := by simp [Function.update_apply, l11]
  have m12 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 12 = ut := by simp [Function.update_apply, l12]
  have m13 : (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State).loc 13 = o.NC := by simp
  have hF0 : F₀ ≤ lim.space := by
    have := Nat.mul_le_mul_left (2*F₀) hS1
    omega
  have eF : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (v 9) o.F := ESR.var m9
  have eK : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (k F₀) F₀ := ESR.const (hspz _ hF0)
  refine IEnds.ite ⟨eF.1, eK.1⟩ ⟨eF.2.2, eK.2.2⟩ (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost, Cond.cost]; omega)
  · simp only [Cond.Holds] at hc
    rw [eF.2.1, eK.2.1] at hc
    have hFF : o.F = F₀ := by exact_mod_cast hc
    subst hFF
    have hS1 : 1 ≤ h2Q3OPS R := Nat.one_le_pow _ _ (by have := R.hGr; omega)
    have hL0 : L₀ ≤ lim.space := by
      have h1 : o.F*(L₀+1) < (R.Gr+1)^(o.F*(L₀+1)) := Nat.lt_pow_self (by have := R.hGr; omega)
      have h2 : h2Q3OPS R = (R.Gr+1)^(o.F*(L₀+1)) := rfl
      have h3 : L₀+1 ≤ o.F*(L₀+1) := Nat.le_mul_of_pos_left _ hF
      omega
    have eL : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (v 10) o.L := ESR.var m10
    have eK2 : ESR lim (⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩ : State) r2 (k L₀) L₀ := ESR.const (hspz _ hL0)
    refine IEnds.ite ⟨eL.1, eK2.1⟩ ⟨eL.2.2, eK2.2.2⟩ (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost, Cond.cost]; omega)
    · simp only [Cond.Holds] at hc2
      rw [eL.2.1, eK2.2.1] at hc2
      have hLL : o.L = L₀ := by exact_mod_cast hc2
      subst hLL
      refine IEnds.mono (h2q3opx2_mbr (A := A) hns hS (by omega) o R hRec τ hlits hld hcode hfl hlp hpw hpe hew hlw hsp hw
        c8 hU (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m1 m2 m3 m4 m5 m6 m9 m10 m11 m12 m13)
        (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)
    · simp only [Cond.Holds] at hc2
      rw [eL.2.1, eK2.2.1] at hc2
      refine IEnds.mono (h2q3opx2_dbr hS o R hRec τ hcode hpw hpe hew hsp hw (fun h => hc2 (by exact_mod_cast h.2))
        (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m2 m3 m4 m5 m9 m13)
        (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)
  · simp only [Cond.Holds] at hc
    rw [eF.2.1, eK.2.1] at hc
    refine IEnds.mono (h2q3opx2_dbr hS o R hRec τ hcode hpw hpe hew hsp hw (fun h => hc (by exact_mod_cast h.1))
      (σ := ⟨Function.update σ1.loc 13 (o.NC : ℤ), σ1.mem⟩) (r := r2) hm1 hr2 m2 m3 m4 m5 m9 m13)
      (by simp [Expr.cost, Cond.cost]; omega) (fun _ _ h => h)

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
# H2 / Q3, `policy`, Y2: the part `pcls` (`h2q3op_y2_pcls_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {F₀ L₀ : ℕ}

/-- The `pcls` part: `[body, ppow, cdig]`. -/
def h2q3opx2Part (R : H2Q3OPRule C F₀ L₀) :
    H2Q3OPPart 1 (fun A _ => A.pcls) (fun _ _ => True) (H2Q3OPClsSpec C Q ps R 1000) where
  lib A := [h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val, h2q3opx2PowBody, h2q3ns2Body]
  len := 3
  hlen _ := rfl
  ent _ := 0
  spec A P base h hI _ := by
    have hb : A.pcls = base := by simpa using h 0
    have hP0 : P[A.pcls]? = some (h2q3opx2Body A R.Gr F₀ L₀ (h2Q3OPS R) R.dflt.1.val R.dflt.2.val) := by
      rw [hb]; simpa using hI 0 (by simp)
    have hP1 : P[A.pcls+1]? = some h2q3opx2PowBody := by
      rw [hb]; simpa using hI 1 (by simp)
    have hP2 : P[A.pcls+2]? = some h2q3ns2Body := by
      rw [hb]; simpa using hI 2 (by simp)
    intro lim d x _ hp o hn source plan b hb' mem live lt polTab entTab ws τ code hRec
      hlits hld hcode hfl hfp hpw hfe hlp hle hew hlw hpe hsp hS hd hw
    refine IMeets.of_body hP0 ?_
    have hrun := h2q3opx2_run R hP1 hP2 hS hd o hRec τ hlits hld hcode hfl hlp hpw hpe hew hlw hsp hw
    obtain ⟨hF, -⟩ := h2q3opx_atoms o hRec
    exact IEnds.mono hrun (h2q3opx2_time o.F o.L o.nmax R.Gr hF) (fun σ' r' h => h)

end

theorem h2q3op_y2_pcls_done : stub_pi% @h2q3op_y2_pcls.stmt :=
  fun C Q ps F₀ L₀ R => ⟨1000, ⟨h2q3opx2Part R⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the wrapper run
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem l2wl_wrap_iends {ps : PlanStage} {P : Program} {pQ pC b : ℕ} {lim : Limits} {d : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {gh : L2Ghost} {mem : ℕ → ℤ} {live : Set ℤ}
    {r fr pr bt tab Tq scr : ℕ} {D : List (L2WJob (mid x hp) (outer x hp))}
    (hCp : P[pC]? = some copyBody) (hInstL : Installed P b (l2wlLib b)) (hd : d+1 < lim.depth)
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ r)
    (hRec : Seg mem r [(fr : ℤ),(pr : ℤ),(bt : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)])
    (hRecL : oracleLightDenseSpan live r 5) (hrfr : r+5 ≤ fr) (hprl : gh.lay+11 ≤ pr) (hpr : pr < r)
    (hSegP : Seg mem pr [(r : ℤ),(tab : ℤ),(D.length : ℤ),(gh.lay : ℤ),
      ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ)])
    (hSpP : oracleLightDenseSpan live pr 5) (hpt : pr+5 ≤ tab) (htr : tab+8*D.length ≤ r)
    (hSpT : oracleLightDenseSpan live tab (8*D.length))
    (hQ : IMeets lim P pQ (d+1) [(gh.lay : ℤ),(fr : ℤ)] mem live Tq
      (fun ret μ' live' => ∃ pg f : ℕ, ret = (pg : ℤ) ∧ fr ≤ pg ∧ fr ≤ f ∧ f ≤ fr+scr ∧
        live ⊆ live' ∧ (∀ z < fr, μ' z = mem z) ∧ L2WBVPreAt x hp μ' live' pg f))
    (hOkE : ∀ f, fr ≤ f → f ≤ fr+scr →
      (l2wpNeed (foldedScratchOracleTask.pars x)).Ok lim (f+12+8*D.length) (d+1))
    (hfit : ∀ f, f ≤ fr+scr → f+12+8*D.length ≤ lim.space)
    (hsp : (lim.space : ℤ) ≤ lim.word) (hW : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (l2wlWrapBody pQ pC (b+14)) ⟨frame [0,(r : ℤ),(fr : ℤ)],mem⟩ live
      (Tq+copyTime 5+copyTime (8*D.length)+l2wlEntryTime x hp+600)
      (fun σ' r' => ∃ f srt xi : ℕ, fr ≤ f ∧ f ≤ fr+scr ∧
        L2wlWrapPost x hp hn source gh.lay bt fr D.length tab mem live f srt xi σ' r') := by
  have hfr0 := hfit fr (by omega)
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsp
  have hc : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) hW
  have m1 : mem (r+1) = (pr : ℤ) := by simpa using hRec 1 (by simp)
  have m2 : mem (r+2) = (bt : ℤ) := by simpa using hRec 2 (by simp)
  have m3 : mem (r+3) = (gh.lay : ℤ) := by simpa using hRec 3 (by simp)
  have m4 : mem (r+4) = ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card : ℤ) := by
    simpa using hRec 4 (by simp)
  have lr : ∀ i < 5, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hRecL i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have mt1 : mem (pr+1) = (tab : ℤ) := by simpa using hSegP 1 (by simp)
  have mt2 : mem (pr+2) = (D.length : ℤ) := by simpa using hSegP 2 (by simp)
  have lp : ∀ i < 5, ((pr+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpP i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  set card := (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card with hcard
  let vals1 : List ℕ := [0,r,fr,pr,gh.lay,card,bt]
  have R0 : L2wpRegsAt vals1 3 (frame [0,(r : ℤ),(fr : ℤ)]) := by
    intro y h1 h2; interval_cases y <;> rfl
  refine l2wp_setR (w := pr) R0 (IPR.load (IPR.addN (R0.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) m1 (lr 1 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ3 R3 n3 => ?_
  refine l2wp_setR (w := gh.lay) R3 (IPR.load (IPR.addN (R3.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n3]; exact m3)
    (lr 3 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ4 R4 n4 => ?_
  refine l2wp_setR (w := card) R4 (IPR.load (IPR.addN (R4.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 4 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n4,n3]; exact m4)
    (lr 4 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ5 R5 n5 => ?_
  refine l2wp_setR (w := bt) R5 (IPR.load (IPR.addN (R5.ipr 1 (by decide) (by decide) (w := r) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n5,n4,n3]; exact m2)
    (lr 2 (by norm_num))) rfl (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ6 R6 n6 => ?_
  have n6' : σ6.mem = mem := by rw [n6,n5,n4,n3]
  have hQ6 := hQ
  rw [← n6'] at hQ6
  refine IEnds.callI hQ6 (.cons (R6.ipr 4 (by decide) (by decide) (w := gh.lay) rfl)
    (.cons (R6.ipr 2 (by decide) (by decide) (w := fr) rfl) .nil)) (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega)
    ?_
  rintro ret μ1 r1 ⟨pg,f,hret,hpg,hf1,hf2,hlv,hsm,hPre⟩ σ7 a7 o7 n7
  subst hret
  obtain ⟨g1,g2,sc,hSeg,hSp,hle,hG1,hG,hS⟩ := hPre
  have hfs := hfit f hf2
  have hμ1 : σ7.mem = μ1 := n7
  have mg0 : μ1 pg = (f : ℤ) := by simpa using hSeg 0 (by simp)
  have mg2 : μ1 (pg+2) = (g2 : ℤ) := by simpa using hSeg 2 (by simp)
  have mg3 : μ1 (pg+3) = (sc : ℤ) := by simpa using hSeg 3 (by simp)
  have lg : ∀ i < 4, ((pg+i : ℕ) : ℤ) ∈ r1 := fun i hi => by
    have := hSp i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have mt1' : μ1 (pr+1) = (tab : ℤ) := by rw [hsm _ (by omega),n6']; exact mt1
  have mt2' : μ1 (pr+2) = (D.length : ℤ) := by rw [hsm _ (by omega),n6']; exact mt2
  have lp1 : ∀ i < 5, ((pr+i : ℕ) : ℤ) ∈ r1 := fun i hi => hlv (lp i hi)
  let vals2 : List ℕ := [0,r,fr,pr,gh.lay,card,bt,pg,f,g2,sc,tab,D.length,f+7,f+12,f+12+8*D.length]
  have R7 : L2wpRegsAt vals2 8 σ7.loc := by
    intro y h1 h2
    by_cases hy : y = 7
    · subst hy; rw [a7]; rfl
    · rw [o7 y hy]; rw [R6 y h1 (by omega)]
      interval_cases y <;> first | rfl | omega
  have T1 := hfit f hf2
  have hs7 : pg+4 ≤ lim.space := by omega
  refine l2wp_setR (w := f) R7 (IPR.load (R7.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (by omega) (by rw [hμ1]; exact mg0) (by simpa using lg 0 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ8 R8 n8 => ?_
  refine l2wp_setR (w := g2) R8 (IPR.load (IPR.addN (R8.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n8,hμ1]; exact mg2)
    (by simpa using lg 2 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ9 R9 n9 => ?_
  refine l2wp_setR (w := sc) R9 (IPR.load (IPR.addN (R9.ipr 7 (by decide) (by decide) (w := pg) rfl)
    (IPR.const (hc 3 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n9,n8,hμ1]; exact mg3)
    (by simpa using lg 3 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ10 R10 n10 => ?_
  have n10' : σ10.mem = μ1 := by rw [n10,n9,n8,hμ1]
  refine l2wp_setR (w := tab) R10 (IPR.load (IPR.addN (R10.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 1 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n10']; exact mt1')
    (lp1 1 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ11 R11 n11 => ?_
  refine l2wp_setR (w := D.length) R11 (IPR.load (IPR.addN (R11.ipr 3 (by decide) (by decide) (w := pr) rfl)
    (IPR.const (hc 2 (by norm_num))) (hw _ (by omega))) (by omega) (by rw [n11,n10']; exact mt2')
    (lp1 2 (by norm_num))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ12 R12 n12 => ?_
  refine l2wp_setR (w := f+7) R12 (IPR.addN (R12.ipr 8 (by decide) (by decide) (w := f) rfl)
    (IPR.const (hc 7 (by norm_num))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ13 R13 n13 => ?_
  refine l2wp_setR (w := f+12) R13 (IPR.addN (R13.ipr 8 (by decide) (by decide) (w := f) rfl)
    (IPR.const (hc 12 (by norm_num))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ14 R14 n14 => ?_
  refine l2wp_setR (w := f+12+8*D.length) R14 (IPR.addN (R14.ipr 14 (by decide) (by decide) (w := f+12) rfl)
    (IPR.mulN (IPR.const (n := 8) (hc 8 (by norm_num))) (R14.ipr 12 (by decide) (by decide) (w := D.length) rfl)
      (hw _ (by omega))) (hw _ (by omega))) rfl
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) fun σ15 R15 n15 => ?_
  have n15' : σ15.mem = μ1 := by rw [n15,n14,n13,n12,n11,n10']
  have hs5 : pr+5 ≤ lim.space := by omega
  have hcpy1 := copy_imeets (P := P) (lim := lim) (d := d+1) (p := pC) (src := pr) (dst := f+7) (n := 5)
    (μ := σ15.mem) (r := r1) hCp hsp (by omega) (by omega) (Or.inl (by omega))
    (fun i h1 h2 => hlv (hSpP i h1 (by exact_mod_cast h2)))
  have hargs1 : List.Forall₂ (IPR lim σ15 r1) [v 3,v 13,k 5] [(pr : ℤ),((f+7 : ℕ) : ℤ),(5 : ℕ)] :=
    .cons (R15.ipr 3 (by decide) (by decide) (w := pr) rfl)
      (.cons (R15.ipr 13 (by decide) (by decide) (w := f+7) rfl)
        (.cons (IPR.const (n := 5) (hc 5 (by norm_num))) .nil))
  refine IEnds.callI hcpy1 hargs1 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,copyTime]; omega) ?_
  rintro ret μ2 r2 ⟨hc1,hso1,hsub1,hdn1⟩ σ16 a16 o16 n16
  have R16 : L2wpRegsAt vals2 16 σ16.loc := fun y h1 h2 => by rw [o16 y (by omega)]; exact R15 y h1 h2
  have R16' : ∀ σ' : State, σ'.loc = σ16.loc → L2wpRegsAt vals2 16 σ'.loc := fun σ' h => by
    rw [h]; exact R16
  refine IEnds.storeI (b := f+7+1) (IPR.addN (R16.ipr 13 (by decide) (by decide) (w := f+7) rfl)
    (IPR.const (n := 1) (hc 1 (by norm_num))) (hw _ (by omega)))
    (R16.ipr 14 (by decide) (by decide) (w := f+12) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ17 l17 m17 f17 => ?_
  have R17 := R16' σ17 l17
  have hdisj : ∀ i < 8*D.length, ((tab+i : ℕ) : ℤ) ∈ r2 := fun i hi =>
    hsub1 (hlv (hSpT i (by positivity) (by exact_mod_cast hi)))
  have hs8 : tab+8*D.length ≤ r := by omega
  have hcpy2 := copy_imeets (P := P) (lim := lim) (d := d+1) (p := pC) (src := tab) (dst := f+12)
    (n := 8*D.length) (μ := σ17.mem) (r := insert ((f+7+1 : ℕ) : ℤ) r2) hCp hsp (by omega) (by omega)
    (Or.inl (by omega))
    (fun i h1 h2 => Set.mem_insert_of_mem _ (hsub1 (hlv (hSpT i h1 (by exact_mod_cast h2)))))
  have hargs2 : List.Forall₂ (IPR lim σ17 (insert ((f+7+1 : ℕ) : ℤ) r2)) [v 11,v 14,k 8 *' v 12]
      [(tab : ℤ),((f+12 : ℕ) : ℤ),((8*D.length : ℕ) : ℤ)] :=
    .cons (R17.ipr 11 (by decide) (by decide) (w := tab) rfl)
      (.cons (R17.ipr 14 (by decide) (by decide) (w := f+12) rfl)
        (.cons (IPR.mulN (IPR.const (n := 8) (hc 8 (by norm_num)))
          (R17.ipr 12 (by decide) (by decide) (w := D.length) rfl) (hw _ (by omega))) .nil))
  refine IEnds.callI hcpy2 hargs2 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,copyTime]; omega) ?_
  rintro ret' μ3 r3 ⟨hc2,hso2,hsub2,hdn2⟩ σ18 a18 o18 n18
  have R18 : L2wpRegsAt vals2 16 σ18.loc := fun y h1 h2 => by rw [o18 y (by omega)]; exact R17 y h1 h2
  refine IEnds.storeI (b := f) (R18.ipr 8 (by decide) (by decide) (w := f) rfl)
    (R18.ipr 15 (by decide) (by decide) (w := f+12+8*D.length) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ19 l19 m19 f19 => ?_
  have R19 : L2wpRegsAt vals2 16 σ19.loc := by rw [l19]; exact R18
  refine IEnds.storeI (b := f+1) (IPR.addN (R19.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 1) (hc 1 (by norm_num))) (hw _ (by omega)))
    (R19.ipr 10 (by decide) (by decide) (w := sc) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ20 l20 m20 f20 => ?_
  have R20 : L2wpRegsAt vals2 16 σ20.loc := by rw [l20]; exact R19
  refine IEnds.storeI (b := f+2) (IPR.addN (R20.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 2) (hc 2 (by norm_num))) (hw _ (by omega)))
    (R20.ipr 9 (by decide) (by decide) (w := g2) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ21 l21 m21 f21 => ?_
  have R21 : L2wpRegsAt vals2 16 σ21.loc := by rw [l21]; exact R20
  refine IEnds.storeI (b := f+3) (IPR.addN (R21.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 3) (hc 3 (by norm_num))) (hw _ (by omega)))
    (R21.ipr 4 (by decide) (by decide) (w := gh.lay) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ22 l22 m22 f22 => ?_
  have R22 : L2wpRegsAt vals2 16 σ22.loc := by rw [l22]; exact R21
  refine IEnds.storeI (b := f+4) (IPR.addN (R22.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 4) (hc 4 (by norm_num))) (hw _ (by omega)))
    (R22.ipr 5 (by decide) (by decide) (w := card) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ23 l23 m23 f23 => ?_
  have R23 : L2wpRegsAt vals2 16 σ23.loc := by rw [l23]; exact R22
  refine IEnds.storeI (b := f+5) (IPR.addN (R23.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 5) (hc 5 (by norm_num))) (hw _ (by omega)))
    (R23.ipr 13 (by decide) (by decide) (w := f+7) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ24 l24 m24 f24 => ?_
  have R24 : L2wpRegsAt vals2 16 σ24.loc := by rw [l24]; exact R23
  refine IEnds.storeI (b := f+6) (IPR.addN (R24.ipr 8 (by decide) (by decide) (w := f) rfl) (IPR.const (n := 6) (hc 6 (by norm_num))) (hw _ (by omega)))
    (R24.ipr 6 (by decide) (by decide) (w := bt) rfl) (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ25 l25 m25 f25 => ?_
  have R25 : L2wpRegsAt vals2 16 σ25.loc := by rw [l25]; exact R24
  generalize hR25 : (insert ((f+6 : ℕ) : ℤ) (insert ((f+5 : ℕ) : ℤ) (insert ((f+4 : ℕ) : ℤ)
    (insert ((f+3 : ℕ) : ℤ) (insert ((f+2 : ℕ) : ℤ) (insert ((f+1 : ℕ) : ℤ) (insert ((f : ℕ) : ℤ) r3))))))) = r25
  have hsub25 : r3 ⊆ r25 := by
    rw [← hR25]; intro z hz; simp [hz]
  have hlive25 : ∀ i < 7, ((f+i : ℕ) : ℤ) ∈ r25 := by
    intro i hi; rw [← hR25]; interval_cases i <;> simp
  have hout : ∀ y, (y < f ∨ f+7 ≤ y) → σ25.mem y = σ18.mem y := by
    intro y hy
    rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega),
      f20 _ (by omega),f19 _ (by omega)]
  have hrec : ∀ i < 7, σ25.mem (f+i) = ((([f+12+8*D.length,sc,g2,gh.lay,card,f+7,bt] : List ℕ).getD i 0 : ℕ) : ℤ) := by
    intro i hi
    interval_cases i
    · show σ25.mem (f+0) = _; rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega),f20 _ (by omega)]; simpa using m19
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega),f21 _ (by omega)]; simpa using m20
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega),f22 _ (by omega)]; simpa using m21
    · rw [f25 _ (by omega),f24 _ (by omega),f23 _ (by omega)]; simpa using m22
    · rw [f25 _ (by omega),f24 _ (by omega)]; simpa using m23
    · rw [f25 _ (by omega)]; simpa using m24
    · simpa using m25
  have hbelow : ∀ z < f, σ25.mem z = μ1 z := by
    intro z hz
    rw [hout z (Or.inl hz),n18]
    rw [hso2 z (Or.inl (by omega))]
    rw [f17 z (by omega),n16,hso1 z (Or.inl (by omega))]; exact congrFun n15' z
  have hfr1 : f+12+8*D.length ≤ lim.space := hfit f hf2
  have hSame25 : ∀ z < fr, σ25.mem z = mem z := fun z hz => by rw [hbelow z (by omega),hsm z hz,n6']
  have hr1r25 : r1 ⊆ r25 := hsub1.trans ((Set.subset_insert _ _).trans (hsub2.trans hsub25))
  have hlr25 : live ⊆ r25 := hlv.trans hr1r25
  obtain ⟨g1',g2',sc',hSeg',hSp',hle',hG1',hG',hS'⟩ := l2wbvPreAt_transport
    (x := x) (hp := hp) ⟨g1,g2,sc,hSeg,hSp,hle,hG1,hG,hS⟩ hbelow hr1r25
  have e3 : sc' = sc := by
    have h1 : σ25.mem (pg+3) = (sc' : ℤ) := by simpa using hSeg' 3 (by simp)
    rw [hbelow _ (by omega),mg3] at h1; exact_mod_cast h1.symm
  have e2 : g2' = g2 := by
    have h1 : σ25.mem (pg+2) = (g2' : ℤ) := by simpa using hSeg' 2 (by simp)
    rw [hbelow _ (by omega),mg2] at h1; exact_mod_cast h1.symm
  rw [e3] at hS'
  rw [e2] at hG'
  have hLaid' := frontierL2Bd_laidTransport hLaid (fun z hz => hSame25 z (by omega)) hlr25
  have hRecW : Seg σ25.mem f [((f+12+8*D.length : ℕ) : ℤ),(sc : ℤ),(g2 : ℤ),(gh.lay : ℤ),
      (pcB x hp : ℤ),((f+7 : ℕ) : ℤ),(bt : ℤ)] := by
    intro t ht
    simp only [List.length_cons,List.length_nil] at ht
    have h := hrec t (by omega)
    interval_cases t <;> simpa [pcB,hcard] using h
  have hRecLW : oracleLightDenseSpan r25 (f : ℤ) 7 := fun i h1 h2 => by
    have := hlive25 i.toNat (by omega)
    rwa [show ((f+i.toNat : ℕ) : ℤ) = f+i by push_cast; omega] at this
  have hEnt := l2wl_entry_iends (ps := ps) (base := b) (P := P) hInstL (lim := lim) (d := d+1)
    (x := x) (hp := hp) (hn := hn) (source := source) (plan := plan) (gh := gh) (mem := σ25.mem)
    (live := r25) (r := f) (fr := f+12+8*D.length) (srt := sc) (xi := g2) (pr := f+7) (bt := bt)
    hLaid' (by omega) hRecW hRecLW (by omega) hS' hG' (hOkE f hf1 hf2)
  have hEL1 : f+12+8*D.length ≤ (l2wpCfgOf x hp (f+12+8*D.length) sc g2).E := by
    simp only [L2wpCfg.E,L2wpCfg.rc,L2wpCfg.pt,L2wpCfg.CB,L2wpCfg.MB,L2wpCfg.B2,L2wpCfg.A2,
      L2wpCfg.A1,l2wpCfgOf]; omega
  have hEntM : IMeets lim P (b+14) (d+1) [0,(f : ℤ),((f+12+8*D.length : ℕ) : ℤ)] σ25.mem r25
      (l2wlEntryTime x hp)
      (fun ret μ' r' => ret = ((l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL : ℤ) ∧
        (∀ z < f+12+8*D.length, μ' z = σ25.mem z) ∧ r25 ⊆ r' ∧
        Seg μ' (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL
          [(((l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL+6 : ℕ) : ℤ),((f+7 : ℕ) : ℤ),(bt : ℤ),
            (gh.lay : ℤ),(pcB x hp : ℤ),((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E : ℤ)] ∧
        oracleLightDenseSpan r' (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL 6 ∧
        (∀ q < x.n*x.n, ∀ sdd : Bool,
          μ' ((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E+2*q+(if sdd then 1 else 0)) =
            (l2weLab x hp hn source q sdd : ℤ)) ∧
        ∀ q < x.n*x.n, ∀ t < 2,
          ((((l2wpCfgOf x hp (f+12+8*D.length) sc g2).E+2*q+t : ℕ)) : ℤ) ∈ r') :=
    IMeets.of_body (l2wlLib_get hInstL).1 hEnt
  have hargs3 : List.Forall₂ (IPR lim σ25 r25) [k 0,v 8,v 15]
      [0,(f : ℤ),((f+12+8*D.length : ℕ) : ℤ)] :=
    .cons (IPR.const (n := 0) (hc 0 (by norm_num)))
      (.cons (R25.ipr 8 (by decide) (by decide) (w := f) rfl)
        (.cons (R25.ipr 15 (by decide) (by decide) (w := f+12+8*D.length) rfl) .nil))
  refine IEnds.callI hEntM hargs3 (by omega)
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret4 μ4 r4 ⟨hret4,hlow4,hsub4,hseg4,hdn4,hlab4,hcl4⟩ σ26 a26 o26 n26
  have R26 : L2wpRegsAt vals2 16 σ26.loc := fun y h1 h2 => by rw [o26 y (by omega)]; exact R25 y h1 h2
  refine IEnds.storeI (b := f+7) (R26.ipr 13 (by decide) (by decide) (w := f+7) rfl) (IPR.var a26)
    (by omega) (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ27 l27 m27 f27 => ?_
  refine IEnds.setLP (IPR.var (by simpa [l27] using a26))
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
    fun σ28 a28 o28 n28 => ?_
  refine ⟨f,sc,g2,hf1,hf2,?_⟩
  unfold L2wlWrapPost; dsimp only
  have hmem : ∀ y, y ≠ f+7 → σ28.mem y = μ4 y := fun y hy => by rw [n28,f27 y hy,n26]
  have hELge : (l2wpCfgOf x hp (f+12+8*D.length) sc g2).E ≤
      (l2wpCfgOf x hp (f+12+8*D.length) sc g2).EL := Nat.le_add_right _ _
  have hA : ∀ y, (y < f ∨ f+7 < y) → y < f+12+8*D.length → σ28.mem y = μ3 y := fun y hy hy2 => by
    rw [hmem y (by omega),hlow4 y hy2,hout y (by omega),n18]
  have hB : ∀ y, (y < f+12 ∨ f+12+8*D.length ≤ y) → μ3 y = σ17.mem y := fun y hy => hso2 y hy
  have hC : ∀ y, y ≠ f+7+1 → σ17.mem y = μ2 y := fun y hy => by rw [f17 y hy,n16]
  refine ⟨by rw [a28,hret4],fun z hz => ?_,hlr25.trans (hsub4.trans (Set.subset_insert _ _)),
    fun t ht => ?_,fun i h1 h2 => Set.mem_insert_of_mem _ (hdn4 i h1 h2),fun q hq sdd => ?_,
    fun q hq t ht => Set.mem_insert_of_mem _ (hcl4 q hq t ht),fun t ht => ?_,fun i hi => ?_,
    fun i h1 h2 => ?_,fun i h1 h2 => ?_,by omega⟩
  · rw [hmem z (by omega),hlow4 z (by omega),hbelow z (by omega),hsm z hz,n6']
  · rw [hmem _ (by omega)]; exact hseg4 t ht
  · rw [hmem _ (by cases sdd <;> simp <;> omega)]; exact hlab4 q hq sdd
  · simp only [List.length_cons,List.length_nil] at ht
    have hmid : ∀ y, f+7 < y → y < f+12 → y ≠ f+7+1 → σ28.mem y = σ15.mem (pr+(y-(f+7))) := by
      intro y h1 h2 h3
      rw [hA y (Or.inr h1) (by omega),hB y (Or.inl h2),hC y h3]
      have := hc1 (y-(f+7)) (by omega)
      rw [show f+7+(y-(f+7)) = y by omega] at this
      exact this
    interval_cases t
    · show σ28.mem (f+7+0) = _
      rw [n28]; simpa [hret4] using m27
    · show σ28.mem (f+7+1) = _
      rw [hA _ (Or.inr (by omega)) (by omega),hB _ (Or.inl (by omega))]
      simpa using m17
    · show σ28.mem (f+7+2) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+2-(f+7) = 2 by omega,hsm _ (by omega),n6']; simpa using mt2
    · show σ28.mem (f+7+3) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+3-(f+7) = 3 by omega,hsm _ (by omega),n6']; simpa using hSegP 3 (by simp)
    · show σ28.mem (f+7+4) = _
      rw [hmid _ (by omega) (by omega) (by omega),n15']
      rw [show f+7+4-(f+7) = 4 by omega,hsm _ (by omega),n6']; simpa [pcB,hcard] using hSegP 4 (by simp)
  · rw [hA _ (Or.inr (by omega)) (by omega),hc2 i hi,hC _ (by omega),
      hso1 _ (Or.inl (by omega)),n15',hsm _ (by omega),n6']
  · exact Set.mem_insert_of_mem _ (hsub4 (hsub25 (hsub2 (Set.mem_insert_of_mem _
      (hdn1 i h1 (by exact_mod_cast h2))))))
  · exact Set.mem_insert_of_mem _ (hsub4 (hsub25 (hdn2 i h1 (by exact_mod_cast h2))))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: the clock
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wl_time_le {x : OracleInst} (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    l2wlEntryTime x hp ≤ l2wpTime (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hWM,hMW,-,-,-,-,-⟩ := pcLayout_size x hp hn hs hFit
  have hA : l2wpA x ≤ mid x hp := by
    show Nat.clog 4 x.p ≤ Nat.clog 4 (x.s*x.p)
    exact Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  have hMid : h2Mid (foldedScratchOracleTask.pars x) = mid x hp := rfl
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have hU : parU (foldedScratchOracleTask.pars x) = x.U := rfl
  have hk : outer x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hLP : l2wpLP x hp = pcW x hp+l2wpA x+(Nat.log 2 x.n+1) := rfl
  unfold l2wlEntryTime l2wpTime h2EnvU l2Lg
  rw [hMid,hN,hU]
  set M := mid x hp
  set W := pcW x hp
  set kk := outer x hp
  set LP := l2wpLP x hp
  set L := Nat.log 2 x.n+M+1 with hL
  set u := Nat.log 2 (x.U+1)+1 with hu
  set n := x.n
  have hL1 : 1 ≤ L := by omega
  have hLP' : LP ≤ 12*L := by omega
  have hkL : kk ≤ 11*L := by omega
  have hLL : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL1 (show 1 ≤ 2 by norm_num)
  have hk2 : (kk+1)^2 ≤ 144*L^2 := by
    calc (kk+1)^2 ≤ (12*L)^2 := Nat.pow_le_pow_left (by omega) 2
      _ = 144*L^2 := by ring
  have hkk : kk*kk ≤ 121*L^2 := by
    calc kk*kk ≤ (11*L)*(11*L) := Nat.mul_le_mul hkL hkL
      _ = 121*L^2 := by ring
  have hPT : l2wlPairTime x.U LP kk+40 ≤ 43*u+2^20*L^2 := by
    unfold l2wlPairTime l2wpDivTime l2wpDecTime l2wpSignsTime l2wpKeyTime
    have e : 2*(40*(kk+1)^2) = 80*(kk*kk)+160*kk+80 := by ring
    omega
  have hZ1 : n^2*L^2 ≤ (n+1)^2*(L+1)^2 :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (Nat.pow_le_pow_left (by omega) 2)
  have hZ2 : n ≤ (n+1)^2*(L+1)^2 := by
    have h1 : n ≤ (n+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hZ3 : L ≤ (n+1)^2*(L+1)^2 := by
    have h1 : L ≤ (L+1)^2 := by nlinarith
    exact h1.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hA : 2000*(W+LP+10)+n*(n*(l2wlPairTime x.U LP kk+40)+20) ≤
      2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) := by
    have h1 := Nat.mul_le_mul_left n hPT
    have h2 := Nat.mul_le_mul_left n (Nat.add_le_add_right h1 20)
    omega
  have hB : 2000*(W+LP+10)+n*(n*(43*u+2^20*L^2)+20) =
      43*(n^2*u)+2^20*(n^2*L^2)+20*n+2000*(W+LP+10) := by ring
  have hC : (n+1)^2*(L+1)^2 ≤ 2^40*(n+1)^2*(L+1)^2 → True := fun _ => trivial
  clear hC
  generalize hZ : (n+1)^2*(L+1)^2 = Z at hZ1 hZ2 hZ3
  rw [Nat.mul_assoc (2^40),hZ]
  omega


set_option maxHeartbeats 4000000 in
/-- The clock of the labels stage. -/
theorem l2wl_clock (ps : PlanStage) (C : ℕ) : ∃ (K N : ℕ) (g : List ℕ → ℕ),
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ)
    (plan : Plan x hp) (D : List (L2WJob (mid x hp) (outer x hp))) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) (hG : PlanGood x hp plan ps.pairC)
    (hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D),
    C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1)+copyTime 5+copyTime (8*D.length)+
      l2wlEntryTime x hp+600 ≤ h2Clock K N g (foldedScratchOracleTask.pars x) := by
  obtain ⟨CP,hCP⟩ := frontierL2WBV_preFits_done ps
  obtain ⟨KB,NB,gB,hB⟩ := frontierL2W_bankFits_done ps.pairC
  obtain ⟨K3,N3,g3,h3⟩ := l2w_entriesFits_done ps.pairC
  obtain ⟨CE,NE,hE⟩ := l2wp_time_env
  refine ⟨(C*CP+C+1000)*((KB+(K3+CE))+1+1),max (max NB (max N3 NE)) 0,
    fun p => (C*CP+C+1000)*((gB p+(g3 p+l2wpTime p))+0+1),?_⟩
  intro x _ hp hn source plan D hs hFit hG hOut
  set pars := foldedScratchOracleTask.pars x with hpars
  have hc1 : l2wBankWork x hp plan ≤ h2Clock KB NB gB pars := hB x hp plan hG
  have hc2 : D.length ≤ h2Clock K3 N3 g3 pars := by
    rcases hOut with ⟨-,hD⟩|⟨inst,hW,hGood⟩
    · subst hD; simp
    · have hL := l2wb_len_le_entries D (fun J hJ => by
        obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hJ
        have := (hGood.2.2.1 ⟨j,hj⟩)
        exact ⟨this.2.1,this.2.2.2.1⟩)
      exact hL.trans ((l2w_entries_le_done hGood).trans (h3 x hp plan hG))
  have hLt : l2wpTime pars ≤ h2Clock CE NE l2wpTime pars := by
    unfold h2Clock; split_ifs with hr
    · have := hE _ hr; omega
    · omega
  have hET : l2wlEntryTime x hp ≤ l2wpTime pars := l2wl_time_le hp hn hs hFit
  have hNp : parN pars = x.n := rfl
  have hnl : x.n^2*(Nat.log 2 x.n+1)^2 ≤ l2wpTime pars := by
    unfold l2wpTime l2Lg
    have h1 : x.n^2 ≤ (parN pars+1)^2 := Nat.pow_le_pow_left (by rw [hNp]; omega) 2
    have h2 : (Nat.log 2 x.n+1)^2 ≤ (Nat.log 2 (parN pars)+h2Mid pars+1+1)^2 :=
      Nat.pow_le_pow_left (by rw [hNp]; omega) 2
    have := Nat.mul_le_mul h1 h2
    have h40 : 1 ≤ 2^40 := Nat.one_le_two_pow
    nlinarith [Nat.zero_le (43*h2EnvU pars)]
  have hEU : h2EnvU pars+1 ≤ h2Clock 1 0 (fun _ => 0) pars := by
    unfold h2Clock; have := h2EnvU_le pars; simp; omega
  have hPW : l2wbvPreWork x hp ≤ CP*(l2wBankWork x hp plan+h2EnvU pars+1) := hCP x hp hn plan hG
  have hadd1 := l2wb_clock_add K3 N3 CE NE g3 l2wpTime pars
  have hadd2 := l2wb_clock_add KB NB (K3+CE) (max N3 NE) gB (fun p => g3 p+l2wpTime p) pars
  have hcomb := l2wb_clock_combine (C*CP+C+1000) (KB+(K3+CE)) (max NB (max N3 NE)) 1 0 
    (fun p => gB p+(g3 p+l2wpTime p)) (fun _ => 0) pars
  refine le_trans ?_ hcomb
  simp only [copyTime]
  generalize h2Clock KB NB gB pars = c1 at *
  generalize h2Clock K3 N3 g3 pars = c2 at *
  generalize h2Clock CE NE l2wpTime pars = c3 at *
  generalize h2Clock 1 0 (fun _ => 0) pars = c4 at *
  generalize h2Clock (KB+(K3+CE)) (max NB (max N3 NE)) (fun p => gB p+(g3 p+l2wpTime p)) pars = H at *
  have hsum : c1+c2+c3 ≤ H := by
    have := hadd2; have := hadd1; omega
  have hPW' : l2wbvPreWork x hp ≤ CP*(c1+c4) :=
    hPW.trans (Nat.mul_le_mul_left _ (by omega))
  have e1 : C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1) ≤ C*(CP*(c1+c4)+c3+1) :=
    Nat.mul_le_mul_left _ (by omega)
  have q1 : C*CP*c1 ≤ C*CP*H := Nat.mul_le_mul_left _ (by omega)
  have q2 : C*c3 ≤ C*H := Nat.mul_le_mul_left _ (by omega)
  have q3 : (C*CP+C+1000)*(c4+1) ≥ C*CP*c4+C*c4+1000*c4+(C*CP+C+1000) := by nlinarith
  have q4 : 1 ≤ c4 := by omega
  have hbig : C*(CP*(c1+c4)+c3+1) = C*CP*c1+C*CP*c4+C*c3+C := by ring
  have hR : (C*CP+C+1000)*(H+c4+1) = C*CP*H+C*H+1000*H+(C*CP+C+1000)*(c4+1) := by ring
  rw [hR]
  have h128 : 128*D.length ≤ 128*H := by omega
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
# L2 emit, labels: the stage
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The panels of the plan are monotone in the top. -/
theorem l2wlPanelsAt_mono {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {D : List (L2WJob (mid x hp) (outer x hp))}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {bt top top' : ℕ}
    (h : L2WPanelsAt x hp hn source plan D mem live bt top) (hSame : ∀ z < top, mem' z = mem z)
    (hLive : live ⊆ live') (ht : top ≤ top') : L2WPanelsAt x hp hn source plan D mem' live' bt top' := by
  rcases h with h0|⟨inst,hW,hG,hb,hsp,hJ⟩
  · exact Or.inl h0
  · refine Or.inr ⟨inst,hW,hG,by omega,fun i h1 h2 => hLive (hsp i h1 h2),fun j => ?_⟩
    obtain ⟨b,hb1,hb2,hb3,hb4⟩ := hJ j
    have hj := j.isLt
    refine ⟨b,by rw [hSame _ (by omega)]; exact hb1,by omega,fun i h1 h2 => hLive (hb3 i h1 h2),
      fun c w => ?_⟩
    have := h2QDenseIndex_lt' c w
    rw [hSame _ (by omega)]; exact hb4 c w

/-- The need of the labels stage. -/
def l2wlNeed {ps : PlanStage} (Q : L2WBVPre ps) (sC kC : ℕ) (pars : List ℕ) : Need :=
  ⟨Q.word pars+(l2wpNeed pars).word+100,
    Q.scratch pars+8*polyBound sC kC pars+12+(l2wpNeed pars).cells,Q.depth pars+7⟩

theorem l2wlNeed_poly {ps : PlanStage} (Q : L2WBVPre ps) (sC kC : ℕ) :
    PolyNeedN (l2wlNeed Q sC kC) := by
  obtain ⟨s₁,k₁,h₁⟩ := Q.word_poly
  obtain ⟨s₂,k₂,h₂⟩ := Q.scratch_poly
  obtain ⟨s₃,k₃,h₃⟩ := Q.depth_poly
  obtain ⟨s₄,k₄,h₄⟩ := l2wpNeed_poly
  set S := max (max (max s₁ s₂) (max s₃ s₄)) sC with hS
  set K := max (max (max k₁ k₂) (max k₃ k₄)) kC with hK
  refine ⟨S+7,K,fun pars => ?_⟩
  have m1 := polyBound_mono (show s₁ ≤ S by omega) (show k₁ ≤ K by omega) pars
  have m2 := polyBound_mono (show s₂ ≤ S by omega) (show k₂ ≤ K by omega) pars
  have m3 := polyBound_mono (show s₃ ≤ S by omega) (show k₃ ≤ K by omega) pars
  have m4 := polyBound_mono (show s₄ ≤ S by omega) (show k₄ ≤ K by omega) pars
  have m5 := polyBound_mono (show sC ≤ S by omega) (show kC ≤ K by omega) pars
  have e1 := h2Q_polyBound_succ S K pars
  have e2 : polyBound (S+2) K pars = 2*polyBound (S+1) K pars := h2Q_polyBound_succ (S+1) K pars
  have e3 : polyBound (S+3) K pars = 2*polyBound (S+2) K pars := h2Q_polyBound_succ (S+2) K pars
  have e4 : polyBound (S+4) K pars = 2*polyBound (S+3) K pars := h2Q_polyBound_succ (S+3) K pars
  have e5 : polyBound (S+5) K pars = 2*polyBound (S+4) K pars := h2Q_polyBound_succ (S+4) K pars
  have e6 : polyBound (S+6) K pars = 2*polyBound (S+5) K pars := h2Q_polyBound_succ (S+5) K pars
  have e7 : polyBound (S+7) K pars = 2*polyBound (S+6) K pars := h2Q_polyBound_succ (S+6) K pars
  have hp1 := h2Q_polyBound_pos S K pars
  have := h₁ pars; have := h₂ pars; have := h₃ pars
  obtain ⟨b₁,b₂,b₃⟩ := h₄ pars
  refine ⟨?_,?_,?_⟩ <;> simp only [l2wlNeed] <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 emit, labels: `frontierL2WE_labels_done`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
theorem frontierL2WE_labels_done : stub_pi% @APSPResearch.Frontier.frontierL2WE_labels.stmt := by
  intro ps
  obtain ⟨Q⟩ := frontierL2WBV_prelude_done ps
  obtain ⟨sC,kC,hCells⟩ := l2wep_cells ps.pairC
  obtain ⟨K,N,g,hClock⟩ := l2wl_clock ps Q.C
  refine ⟨{
    lib := l2wlWLib Q
    entry := 0
    K := K
    N := N
    g := g
    need := l2wlNeed Q sC kC
    need_poly := l2wlNeed_poly Q sC kC
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan gh mem live r fr hPre hOk
  obtain ⟨hLaid,hlay,pr,bt,D,hRec,hRecL,hrfr,hprl,hpr,hPlan,hPan⟩ := hPre
  obtain ⟨hBody,hCp,hInstQ,hInstL⟩ := l2wlWLib_installed Q hInst
  have hPG : PlanGood x hp plan ps.pairC := hLaid.1.2.2.1
  have hOut : (outer x hp = 0 ∧ D = []) ∨ ∃ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp),
      L2WPlanGood x hp hn source plan hW D := by
    rcases hPan with h|⟨i,hW,hG,-⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,hW,hG⟩
  have hDc := hCells x hp hn source plan D hPG hOut
  obtain ⟨⟨hIn,-,-,hFree⟩,-,-,hStop,-⟩ := id hLaid
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  set pars := foldedScratchOracleTask.pars x with hpars
  have hW := hOk.word
  have hC := hOk.cells
  have hSp := hOk.space
  have hDp := hOk.depth
  simp only [l2wlNeed] at hW hC hDp
  have hDlen : D.length ≤ polyBound sC kC pars := by omega
  have hlayfr : gh.lay+11 ≤ fr := by omega
  have hQ := Q.spec (base+2) P hInstQ lim (d+1) x hp source plan gh mem live fr hLaid hlayfr
    (show d+1+Q.depth pars ≤ lim.depth by omega) (show fr+Q.scratch pars ≤ lim.space by omega) hSp
    (show ((Q.word pars : ℕ) : ℤ) ≤ lim.word by have := hW; push_cast at this; omega)
  obtain ⟨tab,hSegP,hSpP,hpt,htr,hSpT,hJ⟩ := hPlan
  have hEd : (l2wpNeed pars).depth = 5 := rfl
  have hOkE : ∀ f, fr ≤ f → f ≤ fr+Q.scratch pars →
      (l2wpNeed pars).Ok lim (f+12+8*D.length) (d+1) := fun f h1 h2 =>
    ⟨by have := hW; push_cast at this; omega,by omega,hSp,by omega⟩
  have hfit : ∀ f, f ≤ fr+Q.scratch pars → f+12+8*D.length ≤ lim.space := fun f h2 => by omega
  have hwrap := l2wl_wrap_iends (ps := ps) (P := P) (pQ := base+2+Q.entry) (pC := base+1)
    (b := base+2+(Q.lib (base+2)).length) (lim := lim) (d := d) (x := x) (hp := hp) (hn := hn)
    (source := source) (plan := plan) (gh := gh) (mem := mem) (live := live) (r := r) (fr := fr)
    (pr := pr) (bt := bt) (tab := tab) (Tq := Q.C*(l2wbvPreWork x hp+x.n^2*(Nat.log 2 x.n+1)^2+1))
    (scr := Q.scratch pars) (D := D) hCp hInstL (by omega) hLaid hlay hRec hRecL hrfr hprl hpr
    hSegP hSpP hpt htr hSpT hQ
    hOkE hfit hSp (by have := hW; push_cast at this; omega)
  obtain ⟨σ',t,r',hExec,ht,f,srt,xi,hf1,hf2,post⟩ := hwrap
  unfold L2wlWrapPost at post
  dsimp only at post
  obtain ⟨hl0,hlow,hsub,hseg,hdn,hlab,hcl,hseg2,htab,hd5,hdT,hELge⟩ := post
  have hroom : (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL+(Nat.log 2 (x.U+1)+2)+6 ≤
      (f+12+8*D.length)+(l2wpNeed pars).cells :=
    l2wl_room (hn := hn) hIn (srt := srt) (xi := xi) (hOkE f hf1 hf2)
  have hlr : gh.lay+11 ≤ r := hlay
  refine ⟨_,by simpa using hBody,σ',t,r',(l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL,
    (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL+6,
    ht.trans (hClock x hp hn source plan D hs hFit hPG hOut),hExec,hl0,by omega,by omega,
    ?_,?_,?_,hlow,?_⟩
  · show _ ≤ fr+(Q.scratch pars+8*polyBound sC kC pars+12+(l2wpNeed pars).cells)
    omega
  · simpa using hseg 0 (by simp)
  · simpa using hdn 0 (le_refl _) (by norm_num)
  have hrE : r ≤ (l2wpCfgOf x hp (f+12+8*D.length) srt xi).EL := by omega
  refine ⟨frontierL2Bd_laidTransport hLaid (fun z hz => hlow z (by omega)) hsub,by omega,
    f+7,bt,(l2wpCfgOf x hp (f+12+8*D.length) srt xi).E,D,hseg,hdn,le_rfl,?_⟩
  refine ⟨by omega,by omega,?_,?_,?_⟩
  · -- the plan copy
    refine ⟨f+12,hseg2,hd5,by omega,by omega,hdT,fun j => ?_⟩
    obtain ⟨rp,cp,gp,hS,hR,hC,hG,b1,b2,b3,s1,s2,s3⟩ := hJ j
    have hj := j.isLt
    have hG10 : (l2wGroupWords D[j].grp).length = 10 := by simp [l2wGroupWords]
    refine ⟨rp,cp,gp,fun t ht => ?_,fun a => ?_,fun b => ?_,fun t ht => ?_,by omega,by omega,by omega,
      fun i h1 h2 => hsub (s1 i h1 h2),fun i h1 h2 => hsub (s2 i h1 h2),fun i h1 h2 => hsub (s3 i h1 h2)⟩
    · simp only [List.length_cons,List.length_nil] at ht
      have := hS t (by simp; omega)
      rw [show f+12+8*j.val+t = f+12+(8*j.val+t) by ring,htab _ (by omega),
        show tab+(8*j.val+t) = tab+8*j.val+t by ring]
      exact this
    · rw [hlow _ (by have := a.isLt; omega)]; exact hR a
    · intro t ht
      have hb := b.isLt
      rw [hlow _ (by simp only [List.length_cons,List.length_nil] at ht; omega)]
      exact hC b t ht
    · rw [hlow _ (by rw [hG10] at ht; omega)]
      exact hG t ht
  · exact l2wlPanelsAt_mono hPan (fun z hz => hlow z (by omega)) (fun z hz => hsub hz) hrE
  · refine ⟨hlab,le_rfl,fun i h1 h2 => ?_⟩
    have h2' : i.toNat < 2*(x.n*x.n) := by
      have : ((2*(x.n*x.n) : ℕ) : ℤ) = 2*((x.n*x.n : ℕ) : ℤ) := by push_cast; ring
      have h3 : i < ((2*(x.n*x.n) : ℕ) : ℤ) := by push_cast at h2 ⊢; exact h2
      omega
    have := hcl (i.toNat/2) (by omega) (i.toNat%2) (by omega)
    rwa [show ((((l2wpCfgOf x hp (f+12+8*D.length) srt xi).E+2*(i.toNat/2)+i.toNat%2 : ℕ)) : ℤ) =
      ((l2wpCfgOf x hp (f+12+8*D.length) srt xi).E : ℤ)+i by push_cast; omega] at this

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

end
