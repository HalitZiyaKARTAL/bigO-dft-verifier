import Submission.M123
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M77
import Submission.M78
import Submission.M79
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): code and generic step rules

Registers (frame `[b, r, fr]`): `3 rr`, `4 jp`, `5 spc`, `6 total`, `7 w`, `8 ro`, `9 rowT`,
`10 rOff`, `11 aOff`, `12 tb` (power table `2^i`, `w` words after the `ap` table), `13` scratch,
`14 pp` (free pointer of the panels), `15` power, `16` power-loop counter, `17 j`, `18 s`, `19 rb`,
`20 depth`, `21 rows`, `22 inner`, `23 R`, `24 Ii`, `25 wPtr s`, `26 |rw s|`, `27 rb·R`, `28 u`,
`29 rowp = pp+u·Ii`, `30` fill counter, `31 z`, `32 rPtr z`, `33 |rl z|`, `34 aPtr z`, `35 pos`,
`36` search counter, `37` step, `38` candidate, `40 kp`, `41 len`, `42 q`, `43 slot`, `44` scratch,
`45 R·Ii`, `46` power-loop counter.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `x := m^dr` with the counter `i`. -/
def h2q3ceaPow (x i m dr : ℕ) : Stmt :=
  .set x (k 1) ;; Stmt.for i (v dr) (.set x (v x *' v m))

def h2q3ceaPre : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 1 +' k 5)) ;;
  .set 6 (M (v 1 +' k 7)) ;; .set 7 (M (v 1 +' k 6)) ;; .set 8 (M (v 3 +' k 1)) ;;
  .set 9 (M (v 3 +' k 2)) ;; .set 10 (M (v 8 +' k 4)) ;; .set 11 (M (v 8 +' k 5)) ;;
  .set 12 (v 2 +' v 6) ;; .set 14 (v 12 +' v 7) ;; .set 15 (k 1)

/-- The power table. -/
def h2q3ceaPowTab : Stmt :=
  Stmt.for 16 (v 7) (.store (v 12 +' v 16) (v 15) ;; .set 15 (v 15 *' k 2))

/-- Reads of job `j`; the table entry. -/
def h2q3ceaRead : Stmt :=
  .set 44 (v 4 +' k 3 *' v 17) ;; .set 18 (M (v 44 +' k 0)) ;; .set 19 (M (v 44 +' k 1)) ;;
  .set 44 (v 5 +' k 20 *' v 17) ;; .set 20 (M (v 44 +' k 13)) ;; .set 21 (M (v 44 +' k 14)) ;;
  .set 22 (M (v 44 +' k 15)) ;; .set 44 (v 9 +' k 4 *' v 18) ;; .set 25 (M (v 44 +' k 0)) ;;
  .set 26 (M (v 44 +' k 1)) ;; .store (v 2 +' v 17) (v 14)

/-- Selected slots of the representative `z`: store `1` at `rowp+slot`. -/
def h2q3ceaOnes : Stmt :=
  .set 43 (M (v 40 +' v 42)) ;; .store (v 29 +' v 43) (k 1)

/-- One binary-search step. -/
def h2q3ceaStep : Stmt :=
  .set 37 (M (v 12 +' v 7 -' k 1 -' v 36)) ;; .set 38 (v 35 +' v 37) ;;
  .ite (v 38 <' v 33)
    (.ite (M (v 32 +' v 38) <' v 18 +' k 1) (.set 35 (v 38)) .skip) .skip

/-- The row of a real representative. -/
def h2q3ceaReal : Stmt :=
  .set 31 (M (v 25 +' v 27 +' v 28)) ;; .set 32 (M (v 10 +' k 2 *' v 31)) ;;
  .set 33 (M (v 10 +' k 2 *' v 31 +' k 1)) ;; .set 34 (M (v 11 +' k 2 *' v 31)) ;;
  .set 35 (k 0) ;; Stmt.for 36 (v 7) h2q3ceaStep ;;
  .set 44 (v 34 +' k 2 *' v 35) ;; .set 40 (M (v 44 +' k 0)) ;; .set 41 (M (v 44 +' k 1)) ;;
  Stmt.for 42 (v 41) h2q3ceaOnes

def h2q3ceaRow : Stmt :=
  .set 29 (v 14 +' v 28 *' v 24) ;;
  .ite (v 27 +' v 28 <' v 26) h2q3ceaReal .skip

def h2q3ceaJob : Stmt :=
  h2q3ceaRead ;; h2q3ceaPow 23 46 21 20 ;; h2q3ceaPow 24 46 22 20 ;;
  (.ite (v 19 <' v 26) (.set 27 (v 19 *' v 23)) (.set 27 (v 26))) ;; .set 45 (v 23 *' v 24) ;;
  Stmt.for 30 (v 45) (.store (v 14 +' v 30) (k 0)) ;;
  Stmt.for 28 (v 23) h2q3ceaRow ;; .set 14 (v 14 +' v 45)

def h2q3ceaRec : Stmt :=
  .store (v 14 +' k 0) (v 14 +' k 3) ;; .store (v 14 +' k 1) (v 1) ;;
  .store (v 14 +' k 2) (v 2) ;; .set 0 (v 14)

def h2q3ceaProg : Stmt :=
  h2q3ceaPre ;; h2q3ceaPowTab ;; Stmt.for 17 (v 6) h2q3ceaJob ;; h2q3ceaRec

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the `ite` rule and the power loop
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

theorem h2q3cea_pow_pre {m n N i : ℕ} (hi : i ≤ n) (hN : 1 ≤ N) (hmN : m^n ≤ N) : m^i ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simpa using hN
    · rw [zero_pow (by omega)]; omega
  · exact le_trans (Nat.pow_le_pow_right hm hi) hmN

/-- The power loop. -/
theorem h2q3cea_pow_iends {σ : State} {L : Set ℤ} {x i m dr a n N : ℕ}
    (hxi : x ≠ i) (hxm : x ≠ m) (hxd : x ≠ dr) (him : i ≠ m) (hid : i ≠ dr)
    (hnw : (n : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) (hN : 1 ≤ N) (hmN : a^n ≤ N)
    (hm : σ.loc m = a) (hd : σ.loc dr = n) :
    IEnds lim P d (h2q3ceaPow x i m dr) σ L (15*n+30) fun σ' L' =>
      σ'.loc x = ((a^n : ℕ) : ℤ) ∧ (∀ y, y ≠ x → y ≠ i → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have h1w : ((1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hNw
  unfold h2q3ceaPow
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
    have hpj : a^(j+1) ≤ N := h2q3cea_pow_pre (by omega) hN hmN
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
# H2 / Q3, c1' `emit`, EA (`A` panels): the reads of a job and its table entry
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

macro "lv" : tactic =>
  `(tactic| (simp [Function.update_apply] <;> first | assumption | omega))

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The reads of job `jj` and the table entry `mem[fr+jj] := pp`. -/
theorem h2q3cea_read_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT pp jj s rb dep rows inner wptr nr : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc)
    (h9 : σ.loc 9 = rowT) (h14 : σ.loc 14 = pp) (h17 : σ.loc 17 = jj)
    (m1 : σ.mem (jp+3*jj) = s) (m2 : σ.mem (jp+3*jj+1) = rb) (m3 : σ.mem (spc+20*jj+13) = dep)
    (m4 : σ.mem (spc+20*jj+14) = rows) (m5 : σ.mem (spc+20*jj+15) = inner)
    (m6 : σ.mem (rowT+4*s) = wptr) (m7 : σ.mem (rowT+4*s+1) = nr)
    (l1 : ((jp+3*jj : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*jj+1 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*jj+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*jj+14 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*jj+15 : ℕ) : ℤ) ∈ L) (l6 : ((rowT+4*s : ℕ) : ℤ) ∈ L)
    (l7 : ((rowT+4*s+1 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*jj+1 < lim.space) (r2 : spc+20*jj+15 < lim.space) (r3 : rowT+4*s+1 < lim.space)
    (r4 : fr+jj < lim.space) :
    IEnds lim P d h2q3ceaRead σ L 200 fun σ' L' =>
      σ'.loc 18 = s ∧ σ'.loc 19 = rb ∧ σ'.loc 20 = dep ∧ σ'.loc 21 = rows ∧ σ'.loc 22 = inner ∧
      σ'.loc 25 = wptr ∧ σ'.loc 26 = nr ∧
      (∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
        σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if a = fr+jj then (pp : ℤ) else σ.mem a) ∧ L' = insert ((fr+jj : ℕ) : ℤ) L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaRead
  refine IEnds.hset (z := ((jp+3*jj : ℕ) : ℤ)) (ESR.addN (ESR.var h4)
    (ESR.mulN (ESR.const (hK 3 (by omega))) (ESR.var h17) (hW _ (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (s : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := jp+3*jj) (by lv) (hK 0 (by omega))
    (by omega) hsw (by simpa using m1) (by simpa using l1)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rb : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := jp+3*jj) (by lv) (hK 1 (by omega))
    (by omega) hsw (by simpa using m2) (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((spc+20*jj : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv))
    (ESR.mulN (ESR.const (hK 20 (by omega))) (ESR.var (by lv)) (hW _ (by omega))) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (dep : ℤ)) (ESR.h2cLdK (x := 44) (c := 13) (A := spc+20*jj) (by lv) (hK 13 (by omega))
    (by omega) hsw (by simpa using m3) (by simpa using l3)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rows : ℤ)) (ESR.h2cLdK (x := 44) (c := 14) (A := spc+20*jj) (by lv) (hK 14 (by omega))
    (by omega) hsw (by simpa using m4) (by simpa using l4)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (inner : ℤ)) (ESR.h2cLdK (x := 44) (c := 15) (A := spc+20*jj) (by lv) (hK 15 (by omega))
    (by omega) hsw (by simpa using m5) (by simpa using l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((rowT+4*s : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv))
    (ESR.mulN (ESR.const (hK 4 (by omega))) (ESR.var (z := (s : ℤ)) (by lv)) (hW _ (by omega)))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (wptr : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := rowT+4*s) (by lv) (hK 0 (by omega))
    (by omega) hsw (by simpa using m6) (by simpa using l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (nr : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := rowT+4*s) (by lv) (hK 1 (by omega))
    (by omega) hsw (by simpa using m7) (by simpa using l7)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore_last (A := fr+jj) (z := (pp : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (ESR.var (by lv)) r4 (by simp [Expr.cost]) ?_
  refine ⟨by lv, by lv, by lv, by lv, by lv, by lv, by lv, fun x h1 h2 h3 h4 h5 h6 h7 h8 => ?_, fun a => ?_, rfl⟩
  · simp [Function.update_apply, h1, h2, h3, h4, h5, h6, h7, h8]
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
# H2 / Q3, c1' `emit`, EA (`A` panels): the prologue, the power table and the record
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The prologue: the scalars of the record chain. -/
theorem h2q3cea_pre_iends {σ : State} {L : Set ℤ} {r fr rr jp spc total w ro rowT rOff aOff : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rr) (m2 : σ.mem (r+2) = jp) (m3 : σ.mem (r+5) = spc)
    (m4 : σ.mem (r+7) = total) (m5 : σ.mem (r+6) = w) (m6 : σ.mem (rr+1) = ro)
    (m7 : σ.mem (rr+2) = rowT) (m8 : σ.mem (ro+4) = rOff) (m9 : σ.mem (ro+5) = aOff)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+5 : ℕ) : ℤ) ∈ L)
    (l4 : ((r+7 : ℕ) : ℤ) ∈ L) (l5 : ((r+6 : ℕ) : ℤ) ∈ L) (l6 : ((rr+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+2 : ℕ) : ℤ) ∈ L) (l8 : ((ro+4 : ℕ) : ℤ) ∈ L) (l9 : ((ro+5 : ℕ) : ℤ) ∈ L)
    (r1 : r+7 < lim.space) (r2 : rr+2 < lim.space) (r3 : ro+5 < lim.space)
    (hfw : fr+total+w ≤ lim.space) :
    IEnds lim P d h2q3ceaPre σ L 200 fun σ' L' =>
      σ'.loc 3 = rr ∧ σ'.loc 4 = jp ∧ σ'.loc 5 = spc ∧ σ'.loc 6 = total ∧ σ'.loc 7 = w ∧
      σ'.loc 8 = ro ∧ σ'.loc 9 = rowT ∧ σ'.loc 10 = rOff ∧ σ'.loc 11 = aOff ∧
      σ'.loc 12 = ((fr+total : ℕ) : ℤ) ∧ σ'.loc 14 = ((fr+total+w : ℕ) : ℤ) ∧ σ'.loc 15 = 1 ∧
      (∀ x, x < 3 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ L' = L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaPre
  refine IEnds.hset (z := (rr : ℤ)) (ESR.h2cLdK (x := 1) (c := 1) (A := r) h1 (hK 1 (by omega)) (by omega) hsw
    m1 l1) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (jp : ℤ)) (ESR.h2cLdK (x := 1) (c := 2) (A := r) (by lv) (hK 2 (by omega)) (by omega)
    hsw m2 l2) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (spc : ℤ)) (ESR.h2cLdK (x := 1) (c := 5) (A := r) (by lv) (hK 5 (by omega)) (by omega)
    hsw m3 l3) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (total : ℤ)) (ESR.h2cLdK (x := 1) (c := 7) (A := r) (by lv) (hK 7 (by omega)) (by omega)
    hsw m4 l4) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (w : ℤ)) (ESR.h2cLdK (x := 1) (c := 6) (A := r) (by lv) (hK 6 (by omega)) (by omega)
    hsw m5 l5) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (ro : ℤ)) (ESR.h2cLdK (x := 3) (c := 1) (A := rr) (by lv) (hK 1 (by omega)) (by omega)
    hsw m6 l6) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rowT : ℤ)) (ESR.h2cLdK (x := 3) (c := 2) (A := rr) (by lv) (hK 2 (by omega)) (by omega)
    hsw m7 l7) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (rOff : ℤ)) (ESR.h2cLdK (x := 8) (c := 4) (A := ro) (by lv) (hK 4 (by omega)) (by omega)
    hsw m8 l8) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (aOff : ℤ)) (ESR.h2cLdK (x := 8) (c := 5) (A := ro) (by lv) (hK 5 (by omega)) (by omega)
    hsw m9 l9) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((fr+total : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((fr+total+w : ℕ) : ℤ)) (ESR.addN (ESR.var (by lv)) (ESR.var (by lv))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (z := 1) (ESR.const (by simpa using hK 1 (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv, by lv,
    fun x hx => ?_, rfl, rfl⟩
  simp [Function.update_apply, show x ≠ 3 by omega, show x ≠ 4 by omega, show x ≠ 5 by omega,
    show x ≠ 6 by omega, show x ≠ 7 by omega, show x ≠ 8 by omega, show x ≠ 9 by omega,
    show x ≠ 10 by omega, show x ≠ 11 by omega, show x ≠ 12 by omega, show x ≠ 14 by omega,
    show x ≠ 15 by omega]

/-- The power table `mem[tb+i] := 2^i`. -/
theorem h2q3cea_powtab_iends {σ : State} {L : Set ℤ} {tb w : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h15 : σ.loc 15 = 1) (hb : tb+w ≤ lim.space)
    (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ceaPowTab σ L (40*w+30) fun σ' L' =>
      (∀ x, x ≠ 15 → x ≠ 16 → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if tb ≤ a ∧ a < tb+w then ((2^(a-tb) : ℕ) : ℤ) else σ.mem a) ∧
      (∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hp2 : ∀ j ≤ w, 2^j ≤ 2^(w+1) := fun j hj => Nat.pow_le_pow_right (by norm_num) (by omega)
  have hww : (w : ℤ) ≤ lim.word := by
    have : w ≤ 2^(w+1) := by have := Nat.lt_two_pow_self (n := w); have := hp2 w le_rfl; omega
    exact le_trans (by exact_mod_cast this) hword
  unfold h2q3ceaPowTab
  refine IEnds.mono (T := ∑ j ∈ Finset.range w, ((v 7).cost+24+7)+(v 7).cost+5)
    (IEnds.forVar (i := 16) (hi := v 7) (body := (.store (v 12 +' v 16) (v 15) ;; .set 15 (v 15 *' k 2)))
    (I := fun j σ1 r1 => (∀ x, x ≠ 15 → x ≠ 16 → σ1.loc x = σ.loc x) ∧ σ1.loc 15 = ((2^j : ℕ) : ℤ) ∧
      (∀ a, σ1.mem a = if tb ≤ a ∧ a < tb+j then ((2^(a-tb) : ℕ) : ℤ) else σ.mem a) ∧
      (∀ i < j, ((tb+i : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) w (fun _ => 24) ?_ ?_ ?_ ?_ hww le_rfl)
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; simp only [Expr.cost]; nlinarith)
    (fun _ _ h => h)
  · refine ⟨fun x h1 h2 => by simp [Function.update_apply, h2], by simp [Function.update_apply, h15],
      fun a => by simp, fun i hi => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj16 ⟨i1, i2, i3, i4, i5⟩
    have e12 : σ1.loc 12 = tb := by rw [i1 12 (by omega) (by omega)]; exact h12
    have hpj := hp2 j hj.le
    refine IEnds.hstore (A := tb+j) (z := ((2^j : ℕ) : ℤ)) (ESR.addN (ESR.var e12) (ESR.var hj16)
      (hW _ (by omega))) (ESR.var i2) (by omega) (by simp [Expr.cost]) (by omega) ?_
    have e2 : 2^j*2 = 2^(j+1) := by ring
    refine IEnds.hset_last (z := ((2^j*2 : ℕ) : ℤ)) (ESR.mulN (ESR.var (by simpa [Function.update_apply] using i2))
      (ESR.const (hK 2 (by omega))) (by
        rw [e2]; exact le_trans (by exact_mod_cast hp2 (j+1) (by omega)) hword)) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj16, fun x h15 h16 => ?_, by simp [Function.update_apply, e2, ← pow_succ], fun a => ?_, fun i hi => ?_, ?_⟩
    · simp [Function.update_apply, h15, h16, i1 x h15 h16]
    · by_cases h : a = tb+j
      · subst h; simp
      · simp only [Function.update_apply, h, if_false, i3]
        split_ifs <;> first | rfl | omega | (exfalso; omega)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact Set.mem_insert_of_mem _ (i4 i h)
      · exact Set.mem_insert _ _
    · exact i5.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h16 ⟨i1, i2, i3, i4, i5⟩
    exact ⟨i1, i3, i4, i5⟩
  · rintro j σ1 r1 hj h16 ⟨i1, i2, i3, i4, i5⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 7 (by omega) (by omega), h7]

/-- The output record. -/
theorem h2q3cea_rec_iends {σ : State} {L : Set ℤ} {r fr pp : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr) (h14 : σ.loc 14 = pp) (hpp : pp+3 < lim.space) :
    IEnds lim P d h2q3ceaRec σ L 60 fun σ' L' =>
      σ'.loc 0 = pp ∧
      (∀ a, σ'.mem a = if a = pp then ((pp+3 : ℕ) : ℤ) else if a = pp+1 then (r : ℤ) else
        if a = pp+2 then (fr : ℤ) else σ.mem a) ∧
      L' = insert ((pp+2 : ℕ) : ℤ) (insert ((pp+1 : ℕ) : ℤ) (insert (pp : ℤ) L)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  unfold h2q3ceaRec
  refine IEnds.hstore (A := pp) (z := ((pp+3 : ℕ) : ℤ)) (ESR.h2cAddK (x := 14) (c := 0) (A := pp) h14
    (hK 0 (by omega)) (hW _ (by omega))) (ESR.h2cAddK (x := 14) (c := 3) (A := pp) h14 (hK 3 (by omega))
    (hW _ (by omega))) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (A := pp+1) (z := (r : ℤ)) (ESR.h2cAddK (x := 14) (c := 1) (A := pp) (by lv) (hK 1 (by omega))
    (hW _ (by omega))) (ESR.var (by lv)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hstore (A := pp+2) (z := (fr : ℤ)) (ESR.h2cAddK (x := 14) (c := 2) (A := pp) (by lv) (hK 2 (by omega))
    (hW _ (by omega))) (ESR.var (by lv)) (by omega) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset_last (ESR.var (by lv)) (by simp [Expr.cost]) ?_
  refine ⟨by simp, fun a => ?_, by simp [Set.insert_comm]⟩
  simp only [Function.update_apply]
  by_cases h2 : a = pp+2
  · subst h2; simp
  · by_cases h1 : a = pp+1
    · subst h1; simp
    · by_cases h0 : a = pp
      · subst h0; simp
      · simp [h0, h1, h2]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the zero fill and the slot stores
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

/-- The zero fill of a panel: `mem[base+c] := 0` for `c < n`. -/
theorem h2q3cea_fill_iends {σ : State} {L : Set ℤ} {base n : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h14 : σ.loc 14 = base) (h45 : σ.loc 45 = n) (hb : base+n ≤ lim.space) :
    IEnds lim P d (Stmt.for 30 (v 45) (.store (v 14 +' v 30) (k 0))) σ L (20*n+20) fun σ' L' =>
      (∀ x, x ≠ 30 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if base ≤ w ∧ w < base+n then 0 else σ.mem w) ∧
      (∀ c < n, ((base+c : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range n, ((v 45).cost+8+7)+(v 45).cost+5)
    (IEnds.forVar (i := 30) (hi := v 45) (body := .store (v 14 +' v 30) (k 0))
    (I := fun j σ1 r1 => (∀ x, x ≠ 30 → σ1.loc x = σ.loc x) ∧
      (∀ w, σ1.mem w = if base ≤ w ∧ w < base+j then 0 else σ.mem w) ∧
      (∀ c < j, ((base+c : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) n (fun _ => 8) ?_ ?_ ?_ ?_ (hW n (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, hx], fun w => by simp, fun c hc => by omega,
      subset_rfl⟩
  · rintro j σ1 r1 hj hj30 ⟨i1, i2, i3, i4⟩
    have e14 : σ1.loc 14 = base := by rw [i1 14 (by omega)]; exact h14
    refine IEnds.hstore_last (A := base+j) (z := 0)
      (ESR.addN (ESR.var e14) (ESR.var hj30) (hW _ (by omega))) (ESR.const (by simpa using hW 0 (by omega)))
      (by omega) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj30, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp [Function.update_apply, hx, i1 x hx]
    · intro w
      simp only [Function.update_apply]
      by_cases hw : w = base+j
      · subst hw; simp
      · rw [if_neg hw, i2 w]
        by_cases h1 : base ≤ w ∧ w < base+j
        · rw [if_pos h1, if_pos (by omega)]
        · rw [if_neg h1, if_neg (by omega)]
    · intro c hc
      by_cases hcj : c < j
      · exact Set.mem_insert_of_mem _ (i3 c hcj)
      · obtain rfl : c = j := by omega
        exact Set.mem_insert _ _
    · exact i4.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h30 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h30 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 45 (by omega), h45]

/-- The slot stores of one row: `mem[rp+kv q] := 1` for `q < kl`, with the slots read at `kp+q`. -/
theorem h2q3cea_ones_iends {σ : State} {L : Set ℤ} {rp kp kl : ℕ} {kv : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h29 : σ.loc 29 = rp) (h40 : σ.loc 40 = kp) (h41 : σ.loc 41 = kl)
    (hm : ∀ q < kl, σ.mem (kp+q) = (kv q : ℤ)) (hl : ∀ q < kl, ((kp+q : ℕ) : ℤ) ∈ L)
    (hkp : kp+kl ≤ rp) (hrp : rp ≤ lim.space) (hkv : ∀ q < kl, rp+kv q < lim.space) :
    IEnds lim P d (Stmt.for 42 (v 41) h2q3ceaOnes) σ L (40*kl+20) fun σ' L' =>
      (∀ x, x ≠ 42 → x ≠ 43 → σ'.loc x = σ.loc x) ∧
      (∀ w, σ'.mem w = if ∃ q < kl, w = rp+kv q then 1 else σ.mem w) ∧
      (∀ q < kl, ((rp+kv q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range kl, ((v 41).cost+24+7)+(v 41).cost+5)
    (IEnds.forVar (i := 42) (hi := v 41) (body := h2q3ceaOnes)
    (I := fun j σ1 r1 => (∀ x, x ≠ 42 → x ≠ 43 → σ1.loc x = σ.loc x) ∧
      (∀ w, σ1.mem w = if ∃ q < j, w = rp+kv q then 1 else σ.mem w) ∧
      (∀ q < j, ((rp+kv q : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1) kl (fun _ => 24) ?_ ?_ ?_ ?_
      (hW kl (by omega)) le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h42 h43 => by simp [Function.update_apply, h42], fun w => by simp,
      fun q hq => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj42 ⟨i1, i2, i3, i4⟩
    have e40 : σ1.loc 40 = kp := by rw [i1 40 (by omega) (by omega)]; exact h40
    have e29 : σ1.loc 29 = rp := by rw [i1 29 (by omega) (by omega)]; exact h29
    have mj : σ1.mem (kp+j) = (kv j : ℤ) := by
      rw [i2, if_neg, hm j hj]
      rintro ⟨q, hq, hh⟩; omega
    refine IEnds.hset (x := 43) (z := (kv j : ℤ)) (ESR.h2cLdR (x := 40) (y := 42) (A := kp) (B := j)
      (by simpa using e40) (by simpa using hj42) (by have := hkv j hj; have := hkp; omega) hsw mj
      (i4 (hl j hj))) (by simp [Expr.cost]) (by omega) ?_
    refine IEnds.hstore_last (A := rp+kv j) (z := 1)
      (ESR.addN (ESR.var (by simpa [Function.update_apply] using e29)) (ESR.var (by simp))
        (hW _ (by have := hkv j hj; omega)))
      (ESR.const (by simpa using hK 1 (by omega))) (hkv j hj) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hj42, ?_, ?_, ?_, ?_⟩
    · intro x h42 h43
      simp [Function.update_apply, h42, h43, i1 x h42 h43]
    · intro w
      simp only [Function.update_apply]
      by_cases hw : w = rp+kv j
      · subst hw
        rw [if_pos rfl, if_pos ⟨j, by omega, rfl⟩]
      · rw [if_neg hw, i2 w]
        by_cases h1 : ∃ q < j, w = rp+kv q
        · rw [if_pos h1, if_pos (by obtain ⟨q, hq, hh⟩ := h1; exact ⟨q, by omega, hh⟩)]
        · rw [if_neg h1, if_neg (by
          rintro ⟨q, hq, hh⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h | rfl
          · exact h1 ⟨q, h, hh⟩
          · exact hw hh)]
    · intro q hq
      by_cases hqj : q < j
      · exact Set.mem_insert_of_mem _ (i3 q hqj)
      · obtain rfl : q = j := by omega
        exact Set.mem_insert _ _
    · exact i4.trans (Set.subset_insert _ _)
  · rintro σ1 r1 h42 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h42 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 41 (by omega) (by omega), h41]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the binary search of the route list

The search keeps `pos ≤ t < pos+2^(w-i)` and tries the step `2^(w-1-i)` (read from the power table)
in round `i`; `lst` is the strictly increasing route list, `t` the position of `s`.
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

/-- One round of the search. -/
theorem h2q3cea_step_iends {σ : State} {L : Set ℤ} {w tb s rp len pos i : ℕ} {lst : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h18 : σ.loc 18 = s) (h32 : σ.loc 32 = rp)
    (h33 : σ.loc 33 = len) (h35 : σ.loc 35 = pos) (h36 : σ.loc 36 = i) (hi : i < w)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hm : ∀ i < len, σ.mem (rp+i) = (lst i : ℤ)) (hl : ∀ i < len, ((rp+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hr2 : rp+len ≤ lim.space) (hs1 : s+1 ≤ lim.space)
    (hpos : ((pos+2^(w-1-i) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3ceaStep σ L 100 fun σ' L' =>
      (∀ x, x ≠ 35 → x ≠ 37 → x ≠ 38 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ L' = L ∧
      σ'.loc 35 = ((if pos+2^(w-1-i) < len ∧ lst (pos+2^(w-1-i)) ≤ s then pos+2^(w-1-i) else pos : ℕ) : ℤ) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have ea : ESR lim σ L (v 12 +' v 7 -' k 1 -' v 36) ((tb+w-1-i : ℕ) : ℤ) :=
    ESR.subN (ESR.subN (ESR.addN (ESR.var h12) (ESR.var h7) (hW _ (by omega)))
      (ESR.const (hK 1 (by omega))) (by omega) (hW _ (by omega))) (ESR.var h36) (by omega)
      (hW _ (by omega))
  have m37 : σ.mem (tb+w-1-i) = ((2^(w-1-i) : ℕ) : ℤ) := by
    have := hpw (w-1-i) (by omega)
    rwa [show tb+(w-1-i) = tb+w-1-i by omega] at this
  have l37 : ((tb+w-1-i : ℕ) : ℤ) ∈ L := by
    have := hpl (w-1-i) (by omega)
    rwa [show tb+(w-1-i) = tb+w-1-i by omega] at this
  unfold h2q3ceaStep
  refine IEnds.hset (ESR.load ea (by omega) m37 l37) (by simp [Expr.cost]) (by omega) ?_
  have e38 : ESR lim { σ with loc := Function.update σ.loc 37 ((2^(w-1-i) : ℕ) : ℤ) } L
      (v 35 +' v 37) ((pos+2^(w-1-i) : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simpa [Function.update_apply] using h35)) (ESR.var (by simp)) hpos
  refine IEnds.hset e38 (by simp [Expr.cost]) (by omega) ?_
  set σ2 : State := { σ with loc := Function.update (Function.update σ.loc 37 ((2^(w-1-i) : ℕ) : ℤ)) 38 ((pos+2^(w-1-i) : ℕ) : ℤ) } with hσ2
  have l35 : σ2.loc 35 = pos := by simp [hσ2, Function.update_apply, h35]
  have l33 : σ2.loc 33 = len := by simp [hσ2, Function.update_apply, h33]
  have l38 : σ2.loc 38 = ((pos+2^(w-1-i) : ℕ) : ℤ) := by simp [hσ2]
  have l32 : σ2.loc 32 = rp := by simp [hσ2, Function.update_apply, h32]
  have l18 : σ2.loc 18 = s := by simp [hσ2, Function.update_apply, h18]
  have lo : ∀ x, x ≠ 35 → x ≠ 37 → x ≠ 38 → σ2.loc x = σ.loc x := fun x h1 h2 h3 => by
    simp [hσ2, Function.update_apply, h2, h3]
  refine IEnds.hiteLt (T := 100-12-12) (ESR.var l38) (ESR.var l33) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hc' : pos+2^(w-1-i) < len := by exact_mod_cast hc
    have e1 : ESR lim σ2 L (v 32 +' v 38) ((rp+(pos+2^(w-1-i)) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l32) (ESR.var (by simpa using l38)) (hW _ (by omega))
    have e2 : ESR lim σ2 L (M (v 32 +' v 38)) (lst (pos+2^(w-1-i)) : ℤ) :=
      ESR.load e1 (by omega) (by simpa [hσ2] using hm _ hc') (by simpa using hl _ hc')
    have e3 : ESR lim σ2 L (v 18 +' k 1) ((s+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var l18) (ESR.const (hK 1 (by omega))) (hW _ (by omega))
    refine IEnds.hiteLt (T := 100-12-12-(1+1+2)) e2 e3 (fun hc2 => ?_) (fun hc2 => ?_) (by simp [Expr.cost])
    · have : lst (pos+2^(w-1-i)) ≤ s := by
        have : (lst (pos+2^(w-1-i)) : ℤ) < ((s+1 : ℕ) : ℤ) := hc2
        omega
      refine IEnds.hset_last (ESR.var l38) (by simp [Expr.cost]) ?_
      refine ⟨fun x h1 h2 h3 => ?_, rfl, rfl, ?_⟩
      · simp [Function.update_apply, h1, lo x h1 h2 h3]
      · simp [if_pos (And.intro hc' this)]
    · have : ¬ lst (pos+2^(w-1-i)) ≤ s := by
        intro h; apply hc2
        have : (lst (pos+2^(w-1-i)) : ℤ) < ((s+1 : ℕ) : ℤ) := by push_cast; exact_mod_cast Nat.lt_succ_of_le h
        exact this
      refine IEnds.skip ⟨lo, rfl, rfl, ?_⟩
      rw [l35, if_neg (by rintro ⟨-, h⟩; exact this h)]
  · have hc' : ¬ pos+2^(w-1-i) < len := fun h => hc (by exact_mod_cast h)
    refine IEnds.skip ⟨lo, rfl, rfl, ?_⟩
    rw [l35, if_neg (by rintro ⟨h, -⟩; exact hc' h)]


theorem h2q3cea_step_math {w j pos t len s : ℕ} {lst : ℕ → ℕ} (hj : j < w)
    (hmono : ∀ i < len, ∀ j < len, i < j → lst i < lst j) (ht : t < len) (hts : lst t = s)
    (h1 : pos ≤ t) (h2 : t < pos+2^(w-j)) :
    (if pos+2^(w-1-j) < len ∧ lst (pos+2^(w-1-j)) ≤ s then pos+2^(w-1-j) else pos) ≤ t ∧
    t < (if pos+2^(w-1-j) < len ∧ lst (pos+2^(w-1-j)) ≤ s then pos+2^(w-1-j) else pos)+2^(w-(j+1)) := by
  have e1 : w-j = (w-1-j)+1 := by omega
  have e2 : w-(j+1) = w-1-j := by omega
  rw [e2]
  rw [e1, pow_succ] at h2
  have hst : 0 < 2^(w-1-j) := by positivity
  generalize 2^(w-1-j) = st at *
  split_ifs with hc
  · refine ⟨?_, by omega⟩
    by_contra hh
    have := hmono t ht _ hc.1 (by omega)
    omega
  · refine ⟨h1, ?_⟩
    by_cases hl : pos+st < len
    · have hh : s < lst (pos+st) := by
        by_contra h; exact hc ⟨hl, by omega⟩
      by_contra hh2
      rcases Nat.lt_or_ge t (pos+st) with h3 | h3
      · omega
      · rcases Nat.eq_or_lt_of_le (show pos+st ≤ t by omega) with h4 | h4
        · rw [h4] at hh; omega
        · have := hmono _ hl t ht h4; omega
    · omega

/-- The binary search. -/
theorem h2q3cea_search_iends {σ : State} {L : Set ℤ} {w tb s rp len t : ℕ} {lst : ℕ → ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h12 : σ.loc 12 = tb) (h18 : σ.loc 18 = s) (h32 : σ.loc 32 = rp)
    (h33 : σ.loc 33 = len) (h35 : σ.loc 35 = 0)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hm : ∀ i < len, σ.mem (rp+i) = (lst i : ℤ)) (hl : ∀ i < len, ((rp+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hr2 : rp+len ≤ lim.space) (hs1 : s+1 ≤ lim.space)
    (hmono : ∀ i < len, ∀ j < len, i < j → lst i < lst j) (ht : t < len) (hts : lst t = s)
    (hlen : len < 2^w) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 36 (v 7) h2q3ceaStep) σ L (120*w+20) fun σ' L' =>
      (∀ x, x ≠ 35 → x ≠ 36 → x ≠ 37 → x ≠ 38 → σ'.loc x = σ.loc x) ∧ σ'.loc 35 = t ∧
      σ'.mem = σ.mem ∧ L' = L := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hww : (w : ℤ) ≤ lim.word := by
    have : w ≤ 2^(w+1) := by have := Nat.lt_two_pow_self (n := w); have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ w); omega
    exact le_trans (by exact_mod_cast this) hword
  refine IEnds.mono (T := ∑ j ∈ Finset.range w, ((v 7).cost+100+7)+(v 7).cost+5)
    (IEnds.forVar (i := 36) (hi := v 7) (body := h2q3ceaStep)
    (I := fun j σ1 r1 => (∀ x, x ≠ 36 → x ≠ 35 → x ≠ 37 → x ≠ 38 → σ1.loc x = σ.loc x) ∧
      (∃ pos : ℕ, σ1.loc 35 = (pos : ℤ) ∧ pos ≤ t ∧ t < pos+2^(w-j)) ∧ σ1.mem = σ.mem ∧ r1 = L)
    w (fun _ => 100) ?_ ?_ ?_ ?_ hww le_rfl)
    (by simp [Expr.cost]; omega) (fun _ _ h => h)
  · refine ⟨fun x h1 h2 h3 h4 => by simp [Function.update_apply, h1], ⟨0, by simpa [Function.update_apply] using h35, by omega, by simpa using ht.trans hlen⟩, rfl, rfl⟩
  · rintro j σ1 r1 hj hj36 ⟨i1, ⟨pos, i2, i3, i4⟩, i5, i6⟩
    subst i6
    have hlt : ∀ x, x ≠ 36 → x ≠ 35 → x ≠ 37 → x ≠ 38 → σ1.loc x = σ.loc x := i1
    have hp2 : pos < 2^w := lt_of_le_of_lt i3 (ht.trans hlen)
    have hp3 : 2^(w-1-j) ≤ 2^w := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp4 : ((pos+2^(w-1-j) : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans ?_ hword
      have : 2^(w+1) = 2^w+2^w := by rw [pow_succ]; ring
      exact_mod_cast (by omega : pos+2^(w-1-j) ≤ 2^(w+1))
    refine IEnds.mono (h2q3cea_step_iends (σ := σ1) (L := r1) (w := w) (tb := tb) (s := s) (rp := rp)
      (len := len) (pos := pos) (i := j) (lst := lst) hsw hsp (by rw [i1 7 (by omega) (by omega) (by omega) (by omega)]; exact h7)
      (by rw [i1 12 (by omega) (by omega) (by omega) (by omega)]; exact h12)
      (by rw [i1 18 (by omega) (by omega) (by omega) (by omega)]; exact h18)
      (by rw [i1 32 (by omega) (by omega) (by omega) (by omega)]; exact h32)
      (by rw [i1 33 (by omega) (by omega) (by omega) (by omega)]; exact h33) i2 hj36 hj
      (by rw [i5]; exact hpw) hpl (by rw [i5]; exact hm) hl hr hr2 hs1 hp4) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4⟩
    have hm2 := h2q3cea_step_math hj hmono ht hts i3 i4
    refine ⟨by simpa using (o1 36 (by omega) (by omega) (by omega)).trans hj36, ?_, ?_, ?_, ?_⟩
    · intro x h1 h2 h3 h4
      simp only [Function.update_apply]
      rw [if_neg h1, o1 x h2 h3 h4, i1 x h1 h2 h3 h4]
    · refine ⟨_, ?_, hm2.1, hm2.2⟩
      simp only [Function.update_apply, if_neg (show 35 ≠ 36 by omega)]
      rw [o4]
    · exact o2.trans i5
    · exact o3
  · rintro σ1 r1 h36 ⟨i1, ⟨pos, i2, i3, i4⟩, i5, i6⟩
    refine ⟨fun x h1 h2 h3 h4 => i1 x h2 h1 h3 h4, ?_, i5, i6⟩
    have : pos = t := by simp at i4; omega
    rw [i2, this]
  · rintro j σ1 r1 hj h36 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 7 (by omega) (by omega) (by omega) (by omega), h7]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the row of a real representative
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

/-- The memory facts one real row reads (all below `fr`). -/
structure H2cRealData (mem : ℕ → ℤ) (L : Set ℤ) (lim : Limits) (fr wptr rbR u rOff aOff w s : ℕ)
    (Ii : ℕ) : Type where
  zz : ℕ
  rp0 : ℕ
  len : ℕ
  ap0 : ℕ
  t : ℕ
  kp : ℕ
  kl : ℕ
  lst : ℕ → ℕ
  kv : ℕ → ℕ
  m1 : mem (wptr+rbR+u) = zz
  l1 : ((wptr+rbR+u : ℕ) : ℤ) ∈ L
  r1 : wptr+rbR+u < lim.space
  m2 : mem (rOff+2*zz) = rp0
  l2 : ((rOff+2*zz : ℕ) : ℤ) ∈ L
  m3 : mem (rOff+2*zz+1) = len
  l3 : ((rOff+2*zz+1 : ℕ) : ℤ) ∈ L
  m4 : mem (aOff+2*zz) = ap0
  l4 : ((aOff+2*zz : ℕ) : ℤ) ∈ L
  r2 : rOff+2*zz+1 < lim.space
  r3 : aOff+2*zz < lim.space
  lm : ∀ i < len, mem (rp0+i) = (lst i : ℤ)
  ll : ∀ i < len, ((rp0+i : ℕ) : ℤ) ∈ L
  rl : rp0+len ≤ lim.space
  mono : ∀ i < len, ∀ j < len, i < j → lst i < lst j
  ht : t < len
  hts : lst t = s
  hlen : len < 2^w
  m5 : mem (ap0+2*t) = kp
  l5 : ((ap0+2*t : ℕ) : ℤ) ∈ L
  m6 : mem (ap0+2*t+1) = kl
  l6 : ((ap0+2*t+1 : ℕ) : ℤ) ∈ L
  r4 : ap0+2*t+1 < lim.space
  km : ∀ q < kl, mem (kp+q) = (kv q : ℤ)
  kL : ∀ q < kl, ((kp+q : ℕ) : ℤ) ∈ L
  kfr : kp+kl ≤ fr
  kIi : ∀ q < kl, kv q < Ii
  b1 : wptr+rbR+u < fr
  b2 : rOff+2*zz+1 < fr
  b3 : aOff+2*zz < fr
  b4 : rp0+len ≤ fr
  b5 : ap0+2*t+1 < fr

/-- One real row: the slot stores at `rowp+slot`. -/
theorem h2q3cea_real_iends {σ : State} {L : Set ℤ} {fr wptr rbR u rOff aOff w tb s rowp Ii : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h18 : σ.loc 18 = s) (h25 : σ.loc 25 = wptr) (h27 : σ.loc 27 = rbR) (h28 : σ.loc 28 = u)
    (h29 : σ.loc 29 = rowp)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ rowp) (hrow : rowp+Ii ≤ lim.space)
    (D : H2cRealData σ.mem L lim fr wptr rbR u rOff aOff w s Ii) :
    IEnds lim P d h2q3ceaReal σ L (120*w+40*D.kl+200) fun σ' L' =>
      (∀ x, (x < 31 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ i < D.kl, a = rowp+D.kv i then 1 else σ.mem a) ∧
      (∀ i < D.kl, ((rowp+D.kv i : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  obtain ⟨zz, rp0, len, ap0, t, kp, kl, lst, kv, m1, l1, r1, m2, l2, m3, l3, m4, l4, r2, r3, lm, ll, rl,
    mono, ht, hts, hlen, m5, l5, m6, l6, r4, km, kL, kfr, kIi, -, -, -, -, -⟩ := D
  unfold h2q3ceaReal
  -- z
  refine IEnds.hset (z := (zz : ℤ)) (ESR.load (ESR.addN (ESR.addN (ESR.var h25) (ESR.var h27)
    (hW _ (by omega))) (ESR.var h28) (hW _ (by omega))) r1 m1 l1) (by simp [Expr.cost]) (by omega) ?_
  -- rep pointer, length, aptr
  refine IEnds.hset (z := (rp0 : ℤ)) (ESR.load (ESR.addN (ESR.var (by simpa [Function.update_apply] using h10))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m2) (by simpa using l2)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (len : ℤ)) (ESR.load (ESR.addN (ESR.addN (ESR.var (by simpa [Function.update_apply] using h10))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (ESR.const (hK 1 (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m3) (by simpa using l3)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (ap0 : ℤ)) (ESR.load (ESR.addN (ESR.var (by simpa [Function.update_apply] using h11))
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (z := (zz : ℤ)) (by simp)) (hW _ (by omega))) (hW _ (by omega)))
    (by omega) (by simpa using m4) (by simpa using l4)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := ((0 : ℕ) : ℤ)) (ESR.const (hK 0 (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.seq (120*w+20) (h2q3cea_search_iends (w := w) (tb := tb) (s := s) (rp := rp0) (len := len)
    (t := t) (lst := lst) hsw hsp (by simp [Function.update_apply, h7]) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h18]) (by simp) (by simp) (by simp) hpw hpl lm ll hr rl hs1 mono ht hts
    hlen hword) ?_ (by omega)
  rintro σ1 r1 ⟨o1, o2, o3, o4⟩
  have e29 : σ1.loc 29 = rowp := by
    rw [o1 29 (by omega) (by omega) (by omega) (by omega)]; simpa [Function.update_apply] using h29
  have e34 : σ1.loc 34 = ap0 := by
    rw [o1 34 (by omega) (by omega) (by omega) (by omega)]; simp [Function.update_apply]
  subst o4
  have hmem : σ1.mem = σ.mem := o3
  refine IEnds.hset (z := ((ap0+2*t : ℕ) : ℤ)) (ESR.addN (ESR.var e34)
    (ESR.mulN (ESR.const (hK 2 (by omega))) (ESR.var (by simpa using o2)) (hW _ (by omega)))
    (hW _ (by omega))) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (kp : ℤ)) (ESR.h2cLdK (x := 44) (c := 0) (A := ap0+2*t) (by simp) (hK 0 (by omega))
    (by omega) hsw (by simpa [hmem] using m5) (by simpa using l5)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.hset (z := (kl : ℤ)) (ESR.h2cLdK (x := 44) (c := 1) (A := ap0+2*t) (by simp) (hK 1 (by omega))
    (by omega) hsw (by simpa [hmem] using m6) (by simpa using l6)) (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.mono (h2q3cea_ones_iends (rp := rowp) (kp := kp) (kl := kl) (kv := kv) hsw hsp
    (by simpa [Function.update_apply] using e29) (by simp) (by simp) (fun q hq => by simpa [hmem] using km q hq)
    (fun q hq => by simpa using kL q hq) (by omega) (by omega) (fun q hq => by have := kIi q hq; omega))
    (by dsimp only; omega) ?_
  rintro σ2 r2' ⟨q1, q2, q3, q4⟩
  refine ⟨fun x hx => ?_, fun a => ?_, q3, q4⟩
  · rw [q1 x (by omega) (by omega)]
    have e1 : σ1.loc x = σ.loc x := by
      rw [o1 x (by omega) (by omega) (by omega) (by omega)]
      simp [Function.update_apply, show x ≠ 31 by omega, show x ≠ 32 by omega, show x ≠ 33 by omega,
        show x ≠ 34 by omega, show x ≠ 35 by omega]
    simp [Function.update_apply, show x ≠ 44 by omega, show x ≠ 40 by omega, show x ≠ 41 by omega, e1]
  · rw [q2 a, hmem]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): one panel row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

open Classical in
/-- One panel row `u`: row base `rowp = pp+u·Ii`; if `rbR+u < nr` the slots `Sset` of its
representative are stored as `1`. -/
theorem h2q3cea_row_iends {σ : State} {L : Set ℤ} {fr wptr rbR u rOff aOff w tb s pp Ii nr KL : ℕ}
    {Sset : Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h18 : σ.loc 18 = s) (h24 : σ.loc 24 = Ii) (h25 : σ.loc 25 = wptr)
    (h26 : σ.loc 26 = nr) (h27 : σ.loc 27 = rbR) (h28 : σ.loc 28 = u)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hr : tb+w ≤ lim.space) (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ pp) (hrow : pp+(u+1)*Ii ≤ lim.space) (hw1 : 1 ≤ w) (hnr : nr ≤ lim.space) (hrbu : ((rbR+u : ℕ) : ℤ) ≤ lim.word)
    (hD : rbR+u < nr → ∃ D : H2cRealData σ.mem L lim fr wptr rbR u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d h2q3ceaRow σ L (120*w+40*KL+300) fun σ' L' =>
      (∀ x, (x < 29 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧ σ'.loc 29 = ((pp+u*Ii : ℕ) : ℤ) ∧
      (∀ a, σ'.mem a = if rbR+u < nr ∧ ∃ q ∈ Sset, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ q ∈ Sset, rbR+u < nr → ((pp+u*Ii+q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hui : pp+u*Ii+Ii ≤ lim.space := by
    have : (u+1)*Ii = u*Ii+Ii := by ring
    omega
  unfold h2q3ceaRow
  refine IEnds.hset (z := ((pp+u*Ii : ℕ) : ℤ)) (ESR.addN (ESR.var h14)
    (ESR.mulN (ESR.var h28) (ESR.var h24) (hW _ (by omega))) (hW _ (by omega))) (by simp [Expr.cost])
    (by omega) ?_
  set σ0 : State := { σ with loc := Function.update σ.loc 29 ((pp+u*Ii : ℕ) : ℤ) } with hσ0
  have l27 : σ0.loc 27 = rbR := by simp [hσ0, Function.update_apply, h27]
  have l28 : σ0.loc 28 = u := by simp [hσ0, Function.update_apply, h28]
  have l26 : σ0.loc 26 = nr := by simp [hσ0, Function.update_apply, h26]
  have lo : ∀ x, x ≠ 29 → σ0.loc x = σ.loc x := fun x hx => by simp [hσ0, Function.update_apply, hx]
  refine IEnds.hiteLt (T := 120*w+40*KL+300-12) (ESR.addN (ESR.var l27) (ESR.var l28) hrbu)
    (ESR.var l26) (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])
  · have hc' : rbR+u < nr := by exact_mod_cast hc
    obtain ⟨D, hKL, hS⟩ := hD hc'
    refine IEnds.mono (h2q3cea_real_iends (σ := σ0) (L := L) (fr := fr) (wptr := wptr) (rbR := rbR)
      (u := u) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (rowp := pp+u*Ii) (Ii := Ii)
      hsw hsp (by rw [lo 7 (by omega)]; exact h7) (by rw [lo 10 (by omega)]; exact h10)
      (by rw [lo 11 (by omega)]; exact h11) (by rw [lo 12 (by omega)]; exact h12)
      (by rw [lo 18 (by omega)]; exact h18) (by rw [lo 25 (by omega)]; exact h25) l27 l28
      (by simp [hσ0]) hpw hpl hr hs1 hword (by nlinarith) (by nlinarith) D) (by simp [Expr.cost]; omega) ?_
    rintro σ' L' ⟨o1, o2, o3, o4⟩
    refine ⟨fun x hx => ?_, ?_, fun a => ?_, fun q hq _ => ?_, o4.trans' ?_⟩
    · rw [o1 x (by omega), lo x (by omega)]
    · rw [o1 29 (by omega)]; simp [hσ0]
    · rw [o2 a]
      by_cases h : ∃ i < D.kl, a = pp+u*Ii+D.kv i
      · rw [if_pos h, if_pos]
        obtain ⟨i, hi, rfl⟩ := h
        exact ⟨hc', D.kv i, (hS _).2 ⟨i, hi, rfl⟩, rfl⟩
      · rw [if_neg h, if_neg]
        rintro ⟨-, q, hq, rfl⟩
        obtain ⟨i, hi, rfl⟩ := (hS q).1 hq
        exact h ⟨i, hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := (hS q).1 hq
      exact o3 i hi
    · intro x hx; exact hx
  · have hc' : ¬ rbR+u < nr := fun h => hc (by exact_mod_cast h)
    refine IEnds.skip ⟨fun x hx => lo x (by omega), by simp [hσ0], fun a => ?_, fun q hq h => absurd h hc', subset_rfl⟩
    rw [if_neg (fun h => hc' h.1)]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the loop over the panel rows of a job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The row data survives writes at or above `fr` and growth of the live set. -/
def H2cRealData.transport {mem mem' : ℕ → ℤ} {L L' : Set ℤ} {lim : Limits}
    {fr wptr rbR u rOff aOff w s Ii : ℕ} (D : H2cRealData mem L lim fr wptr rbR u rOff aOff w s Ii)
    (hs : ∀ a < fr, mem' a = mem a) (hL : L ⊆ L') :
    H2cRealData mem' L' lim fr wptr rbR u rOff aOff w s Ii where
  zz := D.zz
  rp0 := D.rp0
  len := D.len
  ap0 := D.ap0
  t := D.t
  kp := D.kp
  kl := D.kl
  lst := D.lst
  kv := D.kv
  m1 := by rw [hs _ D.b1]; exact D.m1
  l1 := hL D.l1
  r1 := D.r1
  m2 := by rw [hs _ (by have := D.b2; omega)]; exact D.m2
  l2 := hL D.l2
  m3 := by rw [hs _ D.b2]; exact D.m3
  l3 := hL D.l3
  m4 := by rw [hs _ D.b3]; exact D.m4
  l4 := hL D.l4
  r2 := D.r2
  r3 := D.r3
  lm := fun i hi => by rw [hs _ (by have := D.b4; omega)]; exact D.lm i hi
  ll := fun i hi => hL (D.ll i hi)
  rl := D.rl
  mono := D.mono
  ht := D.ht
  hts := D.hts
  hlen := D.hlen
  m5 := by rw [hs _ (by have := D.b5; omega)]; exact D.m5
  l5 := hL D.l5
  m6 := by rw [hs _ D.b5]; exact D.m6
  l6 := hL D.l6
  r4 := D.r4
  km := fun q hq => by rw [hs _ (by have := D.kfr; omega)]; exact D.km q hq
  kL := fun q hq => hL (D.kL q hq)
  kfr := D.kfr
  kIi := D.kIi
  b1 := D.b1
  b2 := D.b2
  b3 := D.b3
  b4 := D.b4
  b5 := D.b5

section

variable {lim : Limits} {P : Program}  {d : ℕ}

open Classical in
/-- The loop over the panel rows. -/
theorem h2q3cea_rows_iends {σ : State} {L : Set ℤ}
    {fr wptr rbR rOff aOff w tb s pp Ii nr KL R : ℕ} {Sset : ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h7 : σ.loc 7 = w) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h18 : σ.loc 18 = s) (h23 : σ.loc 23 = R) (h24 : σ.loc 24 = Ii)
    (h25 : σ.loc 25 = wptr) (h26 : σ.loc 26 = nr) (h27 : σ.loc 27 = rbR)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (htb : tb+w ≤ pp) (hfs : fr ≤ lim.space)
    (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word)
    (hfr : fr ≤ pp) (hrow : pp+R*Ii ≤ lim.space) (hw1 : 1 ≤ w) (hnr : nr ≤ lim.space)
    (hrbu : ((rbR+R : ℕ) : ℤ) ≤ lim.word)
    (hD : ∀ u < R, rbR+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = σ.mem a) → L ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr wptr rbR u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d (Stmt.for 28 (v 23) h2q3ceaRow) σ L (R*(120*w+40*KL+320)+20) fun σ' L' =>
      (∀ x, (x < 28 ∨ 45 ≤ x ∨ x = 39) → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ u < R, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ u < R, rbR+u < nr → ∀ q ∈ Sset u, ((pp+u*Ii+q : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.mono (T := ∑ j ∈ Finset.range R, ((v 23).cost+(120*w+40*KL+300)+7)+(v 23).cost+5)
    (IEnds.forVar (i := 28) (hi := v 23) (body := h2q3ceaRow)
    (I := fun j σ1 r1 => (∀ x, (x < 28 ∨ 45 ≤ x ∨ x = 39) → σ1.loc x = σ.loc x) ∧
      (∀ a, σ1.mem a = if ∃ u < j, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1 else σ.mem a) ∧
      (∀ u < j, rbR+u < nr → ∀ q ∈ Sset u, ((pp+u*Ii+q : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1)
    R (fun _ => 120*w+40*KL+300) ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast Nat.le_add_left R rbR) hrbu) le_rfl)
    (by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; simp only [Expr.cost]; nlinarith) (fun _ _ h => h)
  · refine ⟨fun x hx => by simp [Function.update_apply, show x ≠ 28 by omega], fun a => by simp,
      fun u hu => by omega, subset_rfl⟩
  · rintro j σ1 r1 hj hj28 ⟨i1, i2, i3, i4⟩
    have hsame : ∀ a < pp, σ1.mem a = σ.mem a := fun a ha => by
      rw [i2 a, if_neg]
      rintro ⟨u, hu, -, q, hq, rfl⟩
      omega
    have hjj : (j+1)*Ii ≤ R*Ii := Nat.mul_le_mul_right _ hj
    refine IEnds.mono (h2q3cea_row_iends (σ := σ1) (L := r1) (fr := fr) (wptr := wptr) (rbR := rbR)
      (u := j) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (pp := pp) (Ii := Ii)
      (nr := nr) (KL := KL) (Sset := Sset j) hsw hsp
      (by rw [i1 7 (by omega)]; exact h7) (by rw [i1 10 (by omega)]; exact h10)
      (by rw [i1 11 (by omega)]; exact h11) (by rw [i1 12 (by omega)]; exact h12)
      (by rw [i1 14 (by omega)]; exact h14) (by rw [i1 18 (by omega)]; exact h18)
      (by rw [i1 24 (by omega)]; exact h24) (by rw [i1 25 (by omega)]; exact h25)
      (by rw [i1 26 (by omega)]; exact h26) (by rw [i1 27 (by omega)]; exact h27) hj28
      (fun i hi => by rw [hsame _ (by omega)]; exact hpw i hi) (fun i hi => i4 (hpl i hi))
      (by omega) hs1 hword hfr (by omega) hw1 hnr (le_trans (by exact_mod_cast (by omega : rbR+j ≤ rbR+R)) hrbu)
      (fun hc => by
        obtain ⟨D, h1, h2⟩ := hD j hj hc σ1.mem r1 (fun a ha => hsame a (by omega)) i4
        exact ⟨D, h1, h2⟩)) le_rfl ?_
    rintro σ' r' ⟨o1, o2, o3, o4, o5⟩
    refine ⟨by simpa using (o1 28 (by omega)).trans hj28, fun x hx => ?_, fun a => ?_, fun u hu hc q hq => ?_,
      i4.trans o5⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o1 x (by omega), i1 x hx]
    · simp only [Function.update_apply]
      rw [o3 a, i2 a]
      by_cases h1 : rbR+j < nr ∧ ∃ q ∈ Sset j, a = pp+j*Ii+q
      · rw [if_pos h1, if_pos]
        obtain ⟨hc, q, hq, hh⟩ := h1
        exact ⟨j, by omega, hc, q, hq, hh⟩
      · rw [if_neg h1]
        by_cases h2 : ∃ u < j, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q
        · rw [if_pos h2, if_pos]
          obtain ⟨u, hu, h⟩ := h2
          exact ⟨u, by omega, h⟩
        · rw [if_neg h2, if_neg]
          rintro ⟨u, hu, h⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
          · exact h2 ⟨u, hu, h⟩
          · exact h1 h
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hu with hu | rfl
      · exact o5 (i3 u hu hc q hq)
      · exact o4 q hq hc
  · rintro σ1 r1 h28 ⟨i1, i2, i3, i4⟩
    exact ⟨i1, i2, i3, i4⟩
  · rintro j σ1 r1 hj h28 ⟨i1, i2, i3, i4⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, i1 23 (by omega), h23]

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
# H2 / Q3, c1' `emit`, EA (`A` panels`): one job
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program}  {d : ℕ}

set_option maxHeartbeats 2000000 in
open Classical in
/-- Job `jj`: its reads, the table entry `mem[fr+jj] := pp`, the zero fill of the panel
`[pp, pp+R·Ii)` and the slot stores of its rows. -/
theorem h2q3cea_job_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT w rOff aOff tb pp jj s rb dep rows inner wptr nr R Ii KL rbR : ℕ}
    {Sset : ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc) (h7 : σ.loc 7 = w)
    (h9 : σ.loc 9 = rowT) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff) (h12 : σ.loc 12 = tb)
    (h14 : σ.loc 14 = pp) (h17 : σ.loc 17 = jj)
    (m1 : σ.mem (jp+3*jj) = s) (m2 : σ.mem (jp+3*jj+1) = rb) (m3 : σ.mem (spc+20*jj+13) = dep)
    (m4 : σ.mem (spc+20*jj+14) = rows) (m5 : σ.mem (spc+20*jj+15) = inner)
    (m6 : σ.mem (rowT+4*s) = wptr) (m7 : σ.mem (rowT+4*s+1) = nr)
    (l1 : ((jp+3*jj : ℕ) : ℤ) ∈ L) (l2 : ((jp+3*jj+1 : ℕ) : ℤ) ∈ L)
    (l3 : ((spc+20*jj+13 : ℕ) : ℤ) ∈ L) (l4 : ((spc+20*jj+14 : ℕ) : ℤ) ∈ L)
    (l5 : ((spc+20*jj+15 : ℕ) : ℤ) ∈ L) (l6 : ((rowT+4*s : ℕ) : ℤ) ∈ L)
    (l7 : ((rowT+4*s+1 : ℕ) : ℤ) ∈ L)
    (r1 : jp+3*jj+1 < lim.space) (r2 : spc+20*jj+15 < lim.space) (r3 : rowT+4*s+1 < lim.space)
    (hfj : fr+jj < tb) (htb : tb+w ≤ pp) (hfr : fr ≤ pp)
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (hs1 : s+1 ≤ lim.space) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hR : rows^dep = R) (hI : inner^dep = Ii) (hR1 : 1 ≤ R) (hI1 : 1 ≤ Ii) (hdep : dep ≤ lim.space)
    (hRI : pp+R*Ii ≤ lim.space) (hnr : nr ≤ lim.space) (hrbR1 : rb < nr → rbR = rb*R)
    (hrbR2 : ¬ rb < nr → rbR = nr) (hnrR : ((nr*R+R : ℕ) : ℤ) ≤ lim.word)
    (hS : ∀ u q, q ∈ Sset u → q < Ii)
    (hD : ∀ u < R, rbR+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = σ.mem a) →
      L ⊆ L' → ∃ D : H2cRealData mem' L' lim fr wptr (rbR) u rOff aOff w s Ii,
      D.kl ≤ KL ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q) :
    IEnds lim P d h2q3ceaJob σ L (30*dep+20*(R*Ii)+R*(120*w+40*KL+320)+600) fun σ' L' =>
      σ'.loc 14 = ((pp+R*Ii : ℕ) : ℤ) ∧ (∀ x, x < 18 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      (∀ a, σ'.mem a = if ∃ u < R, rbR+u < nr ∧ ∃ q ∈ Sset u, a = pp+u*Ii+q then 1
        else if pp ≤ a ∧ a < pp+R*Ii then 0 else if a = fr+jj then (pp : ℤ) else σ.mem a) ∧
      (∀ c < R*Ii, ((pp+c : ℕ) : ℤ) ∈ L') ∧ ((fr+jj : ℕ) : ℤ) ∈ L' ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hK : ∀ c : ℕ, c ≤ 130 → (c : ℤ) ≤ lim.word := fun c hc =>
    le_trans (by exact_mod_cast le_trans hc hsp) hsw
  have hRle : R ≤ R*Ii := Nat.le_mul_of_pos_right _ hI1
  have hIle : Ii ≤ R*Ii := Nat.le_mul_of_pos_left _ hR1
  unfold h2q3ceaJob
  refine IEnds.seq 200 (h2q3cea_read_iends (σ := σ) (L := L) (fr := fr) (jp := jp) (spc := spc)
    (rowT := rowT) (pp := pp) (jj := jj) (s := s) (rb := rb) (dep := dep) (rows := rows)
    (inner := inner) (wptr := wptr) (nr := nr) hsw hsp h2 h4 h5 h9 h14 h17 m1 m2 m3 m4 m5 m6 m7
    l1 l2 l3 l4 l5 l6 l7 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ0 L0 ⟨a18, a19, a20, a21, a22, a25, a26, ao, am, aL⟩
  have g : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
      σ0.loc x = σ.loc x := ao
  have hpowR : rows^dep ≤ lim.space := by rw [hR]; omega
  have hpowI : inner^dep ≤ lim.space := by rw [hI]; omega
  have hmem0 : ∀ a, a < pp → a ≠ fr+jj → σ0.mem a = σ.mem a := fun a h1 h2 => by rw [am a, if_neg h2]
  refine IEnds.seq (15*dep+30) (h2q3cea_pow_iends (σ := σ0) (x := 23) (i := 46) (m := 21) (dr := 20)
    (a := rows) (n := dep) (N := lim.space) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hW dep hdep) hsw (by omega) hpowR a21 a20) ?_ (by omega)
  rintro σ1 r1 ⟨p1, p2, p3, p4⟩
  refine IEnds.seq (15*dep+30) (h2q3cea_pow_iends (σ := σ1) (x := 24) (i := 46) (m := 22) (dr := 20)
    (a := inner) (n := dep) (N := lim.space) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hW dep hdep) hsw (by omega) hpowI (by rw [p2 22 (by omega) (by omega)]; exact a22)
    (by rw [p2 20 (by omega) (by omega)]; exact a20)) ?_ (by omega)
  rintro σ2 r2 ⟨q1, q2, q3, q4⟩
  have e23 : σ2.loc 23 = R := by rw [q2 23 (by omega) (by omega), p1, hR]
  have e24 : σ2.loc 24 = Ii := by rw [q1, hI]
  have hloc : ∀ x, x ≠ 18 → x ≠ 19 → x ≠ 20 → x ≠ 21 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 44 →
      x ≠ 23 → x ≠ 24 → x ≠ 46 → σ2.loc x = σ.loc x := fun x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 => by
    rw [q2 x h10 h11, p2 x h9 h11, g x h1 h2 h3 h4 h5 h6 h7 h8]
  have hmem2 : σ2.mem = σ0.mem := by rw [q3, p3]
  have f19 : σ2.loc 19 = rb := by rw [q2 19 (by omega) (by omega), p2 19 (by omega) (by omega)]; exact a19
  have f25 : σ2.loc 25 = wptr := by rw [q2 25 (by omega) (by omega), p2 25 (by omega) (by omega)]; exact a25
  have f26 : σ2.loc 26 = nr := by rw [q2 26 (by omega) (by omega), p2 26 (by omega) (by omega)]; exact a26
  have f18 : σ2.loc 18 = s := by rw [q2 18 (by omega) (by omega), p2 18 (by omega) (by omega)]; exact a18
  have f14 : σ2.loc 14 = pp := by rw [hloc 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h14
  have f12 : σ2.loc 12 = tb := by rw [hloc 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h12
  have f7 : σ2.loc 7 = w := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h7
  have f10 : σ2.loc 10 = rOff := by rw [hloc 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h10
  have f11 : σ2.loc 11 = aOff := by rw [hloc 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)]; exact h11
  have hmem2o := hmem2
  have hLr2o : r2 = insert ((fr+jj : ℕ) : ℤ) L := by rw [q4, p4, aL]
  have hrR : rb < nr → ((rb*R : ℕ) : ℤ) ≤ lim.word := fun h => by
    refine le_trans ?_ hnrR
    exact_mod_cast (Nat.le_trans (Nat.mul_le_mul_right R h.le) (Nat.le_add_right _ _))
  refine IEnds.seq 40 (IEnds.hiteLt (T := 40) (Q := fun σ' L' => σ'.loc 27 = (rbR : ℤ) ∧
    (∀ x, x ≠ 27 → σ'.loc x = σ2.loc x) ∧ σ'.mem = σ2.mem ∧ L' = r2) (ESR.var f19) (ESR.var f26)
    (fun hc => ?_) (fun hc => ?_) (by simp [Expr.cost])) ?_ (by omega)
  · have hc' : rb < nr := by exact_mod_cast hc
    refine IEnds.hset_last (z := ((rbR : ℕ) : ℤ)) (by rw [hrbR1 hc']; exact ESR.mulN (ESR.var f19) (ESR.var e23) (hrR hc'))
      (by simp [Expr.cost]) ?_
    exact ⟨by simp, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  · have hc' : ¬ rb < nr := fun h => hc (by exact_mod_cast h)
    refine IEnds.hset_last (z := ((rbR : ℕ) : ℤ)) (by rw [hrbR2 hc']; exact ESR.var f26)
      (by simp [Expr.cost]) ?_
    exact ⟨by simp, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩
  rintro σ2b r2b ⟨c1, c2, c3, c4⟩
  have e23 : σ2b.loc 23 = R := by rw [c2 23 (by omega)]; exact e23
  have e24 : σ2b.loc 24 = Ii := by rw [c2 24 (by omega)]; exact e24
  have f7 : σ2b.loc 7 = w := by rw [c2 7 (by omega)]; exact f7
  have f10 : σ2b.loc 10 = rOff := by rw [c2 10 (by omega)]; exact f10
  have f11 : σ2b.loc 11 = aOff := by rw [c2 11 (by omega)]; exact f11
  have f12 : σ2b.loc 12 = tb := by rw [c2 12 (by omega)]; exact f12
  have f14 : σ2b.loc 14 = pp := by rw [c2 14 (by omega)]; exact f14
  have f18 : σ2b.loc 18 = s := by rw [c2 18 (by omega)]; exact f18
  have f25 : σ2b.loc 25 = wptr := by rw [c2 25 (by omega)]; exact f25
  have f26 : σ2b.loc 26 = nr := by rw [c2 26 (by omega)]; exact f26
  have hmem2 : σ2b.mem = σ0.mem := c3.trans hmem2o
  have hLr2 : r2b = insert ((fr+jj : ℕ) : ℤ) L := c4.trans hLr2o
  refine IEnds.hset (z := ((R*Ii : ℕ) : ℤ)) (ESR.mulN (ESR.var e23) (ESR.var e24) (hW _ (by omega)))
    (by simp [Expr.cost]) (by omega) ?_
  refine IEnds.seq (20*(R*Ii)+20) (h2q3cea_fill_iends (base := pp) (n := R*Ii) hsw hsp
    (by simp [Function.update_apply, f14]) (by simp) (by omega)) ?_ (by omega)
  rintro σ3 r3 ⟨b1, b2, b3, b4⟩
  have l3 : ∀ x, x ≠ 30 → x ≠ 45 → σ3.loc x = σ2b.loc x := fun x h1 h2 => by
    rw [b1 x h1]; simp [Function.update_apply, h2]
  have hold : ∀ a, a < pp → a ≠ fr+jj → σ3.mem a = σ.mem a := fun a h1 h2 => by
    rw [b2 a, if_neg (by omega), hmem2, hmem0 a h1 h2]
  have hLr3 : L ⊆ r3 := by rw [hLr2] at b4; exact (Set.subset_insert _ _).trans b4
  have hfjr : ((fr+jj : ℕ) : ℤ) ∈ r3 := b4 (by rw [hLr2]; exact Set.mem_insert _ _)
  have hrbu : ((rbR+R : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hnrR
    have : rbR ≤ nr*R := by
      by_cases hb : rb < nr
      · rw [hrbR1 hb]; exact Nat.mul_le_mul_right R hb.le
      · rw [hrbR2 hb]; exact Nat.le_mul_of_pos_right _ hR1
    exact_mod_cast (by omega : rbR+R ≤ nr*R+R)
  refine IEnds.seq (R*(120*w+40*KL+320)+20) (h2q3cea_rows_iends (σ := σ3) (L := r3) (fr := fr)
    (wptr := wptr) (rbR := rbR) (rOff := rOff) (aOff := aOff) (w := w) (tb := tb) (s := s) (pp := pp)
    (Ii := Ii) (nr := nr) (KL := KL) (R := R) (Sset := Sset) hsw hsp
    (by rw [l3 7 (by omega) (by omega)]; exact f7)
    (by rw [l3 10 (by omega) (by omega)]; exact f10)
    (by rw [l3 11 (by omega) (by omega)]; exact f11)
    (by rw [l3 12 (by omega) (by omega)]; exact f12)
    (by rw [l3 14 (by omega) (by omega)]; exact f14)
    (by rw [l3 18 (by omega) (by omega)]; exact f18)
    (by rw [l3 23 (by omega) (by omega)]; exact e23)
    (by rw [l3 24 (by omega) (by omega)]; exact e24)
    (by rw [l3 25 (by omega) (by omega)]; exact f25)
    (by rw [l3 26 (by omega) (by omega)]; exact f26)
    (by rw [l3 27 (by omega) (by omega)]; exact c1)
    (fun i hi => by rw [hold _ (by omega) (by omega)]; exact hpw i hi)
    (fun i hi => hLr3 (hpl i hi)) (by omega) (by omega) hs1 hword hfr hRI hw1 hnr hrbu
    (fun u hu hc mem' L' h h' => hD u hu hc mem' L' (fun a ha => (h a ha).trans (hold a (by omega) (by omega)))
      (hLr3.trans h'))) ?_ (by omega)
  rintro σ4 r4 ⟨w1, w2, w3, w4⟩
  have f45 : σ4.loc 45 = ((R*Ii : ℕ) : ℤ) := by
    rw [w1 45 (by omega), b1 45 (by omega)]; simp
  have g14 : σ4.loc 14 = pp := by
    rw [w1 14 (by omega), l3 14 (by omega) (by omega)]; exact f14
  refine IEnds.hset_last (ESR.addN (ESR.var g14) (ESR.var f45) (hW _ (by omega))) (by simp [Expr.cost]; omega) ?_
  refine ⟨by simp, fun x h1 h2 => ?_, fun a => ?_, fun c hc => ?_, ?_, ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg h2, w1 x (by omega), l3 x (by omega) (by omega), c2 x (by omega),
      hloc x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)]
  · rw [w2 a, b2 a, hmem2, am a]
  · exact w4 (b3 c hc)
  · exact w4 hfjr
  · exact hLr3.trans w4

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the loop over the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The start of panel `j`: after the tables, `sz i` cells per earlier panel. -/
def h2ceaPp (b : ℕ) (sz : ℕ → ℕ) (j : ℕ) : ℕ := b+∑ i ∈ Finset.range j, sz i

section

variable {lim : Limits} {P : Program}  {d : ℕ}

/-- The facts job `j` reads (below `fr`), in terms of its scalars. -/
def H2cJobOK (mem : ℕ → ℤ) (L : Set ℤ) (lim : Limits) (fr jp spc rowT w rOff aOff : ℕ) (j s rb dep rows inner
    wptr nr : ℕ) (Sset : ℕ → Set ℕ) : Prop :=
  mem (jp+3*j) = s ∧ mem (jp+3*j+1) = rb ∧ mem (spc+20*j+13) = dep ∧ mem (spc+20*j+14) = rows ∧
  mem (spc+20*j+15) = inner ∧ mem (rowT+4*s) = wptr ∧ mem (rowT+4*s+1) = nr ∧
  ((jp+3*j : ℕ) : ℤ) ∈ L ∧ ((jp+3*j+1 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+13 : ℕ) : ℤ) ∈ L ∧
  ((spc+20*j+14 : ℕ) : ℤ) ∈ L ∧ ((spc+20*j+15 : ℕ) : ℤ) ∈ L ∧ ((rowT+4*s : ℕ) : ℤ) ∈ L ∧
  ((rowT+4*s+1 : ℕ) : ℤ) ∈ L ∧ jp+3*j+1 < fr ∧ spc+20*j+15 < fr ∧ rowT+4*s+1 < fr ∧
  s+1 ≤ lim.space ∧ 1 ≤ rows^dep ∧ 1 ≤ inner^dep ∧ dep ≤ lim.space ∧ nr ≤ lim.space ∧
  nr*rows^dep+rows^dep ≤ lim.space ∧ (∀ u q, q ∈ Sset u → q < inner^dep) ∧
  ∀ u < rows^dep, rb*rows^dep+u < nr → ∀ (mem' : ℕ → ℤ) (L' : Set ℤ),
    (∀ a < fr, mem' a = mem a) → L ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr wptr (rb*rows^dep) u rOff aOff w s (inner^dep),
      D.kl ≤ inner^dep ∧ ∀ q, q ∈ Sset u ↔ ∃ i < D.kl, D.kv i = q

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
open Classical in
/-- The loop over the jobs. `sz j = R j·Ii j`; panel `j` starts at `h2ceaPp (tb+w) sz j`. -/
theorem h2q3cea_jobs_iends {σ : State} {L : Set ℤ}
    {fr jp spc rowT w rOff aOff tb total : ℕ} {sv rbv depv rowsv innerv wptrv nrv : ℕ → ℕ}
    {Sset : ℕ → ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h2 : σ.loc 2 = fr) (h4 : σ.loc 4 = jp) (h5 : σ.loc 5 = spc) (h6 : σ.loc 6 = total)
    (h7 : σ.loc 7 = w) (h9 : σ.loc 9 = rowT) (h10 : σ.loc 10 = rOff) (h11 : σ.loc 11 = aOff)
    (h12 : σ.loc 12 = tb) (h14 : σ.loc 14 = ((tb+w : ℕ) : ℤ))
    (hpw : ∀ i < w, σ.mem (tb+i) = ((2^i : ℕ) : ℤ)) (hpl : ∀ i < w, ((tb+i : ℕ) : ℤ) ∈ L)
    (htot : fr+total ≤ tb) (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hok : ∀ j < total, H2cJobOK σ.mem L lim fr jp spc rowT w rOff aOff j (sv j) (rbv j) (depv j)
      (rowsv j) (innerv j) (wptrv j) (nrv j) (Sset j))
    (hRI : tb+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) ≤ lim.space) :
    IEnds lim P d (Stmt.for 17 (v 6) h2q3ceaJob) σ L
      (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+20) fun σ' L' =>
      σ'.loc 14 = ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total : ℕ) : ℤ) ∧
      (∀ x, x < 17 → x ≠ 14 → σ'.loc x = σ.loc x) ∧
      (∀ a < fr, σ'.mem a = σ.mem a) ∧ (∀ i < w, σ'.mem (tb+i) = σ.mem (tb+i)) ∧
      (∀ j < total, σ'.mem (fr+j) =
        ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j : ℕ) : ℤ)) ∧
      (∀ j < total, ∀ u < rowsv j^depv j, ∀ c < innerv j^depv j,
        σ'.mem (h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+u*(innerv j^depv j)+c) =
          if rbv j*(rowsv j^depv j)+u < nrv j ∧ c ∈ Sset j u then 1 else 0) ∧
      (∀ j < total, ∀ c < (rowsv j^depv j)*(innerv j^depv j),
        ((h2ceaPp (tb+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+c : ℕ) : ℤ) ∈ L') ∧
      (∀ j < total, ((fr+j : ℕ) : ℤ) ∈ L') ∧ L ⊆ L' := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  set sz : ℕ → ℕ := fun i => (rowsv i^depv i)*(innerv i^depv i) with hsz
  have hpp1 : ∀ j, h2ceaPp (tb+w) sz (j+1) = h2ceaPp (tb+w) sz j + sz j := fun j => by
    unfold h2ceaPp; rw [Finset.sum_range_succ]; ring
  have hppm : ∀ j k, j ≤ k → h2ceaPp (tb+w) sz j ≤ h2ceaPp (tb+w) sz k := fun j k h => by
    unfold h2ceaPp
    have := Finset.sum_le_sum_of_subset (f := sz) (Finset.range_mono h)
    omega
  have hppT : h2ceaPp (tb+w) sz total ≤ lim.space := by unfold h2ceaPp; exact hRI
  have hpp0 : h2ceaPp (tb+w) sz 0 = tb+w := by simp [h2ceaPp]
  have hsplit : ∀ u u' c q I : ℕ, c < I → q < I → u*I+c = u'*I+q → u = u' ∧ c = q := by
    intro u u' c q I hc hq h
    have h1 : (u*I+c)/I = u := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hc]; simp
    have h2 : (u'*I+q)/I = u' := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hq]; simp
    rw [h] at h1
    have : u = u' := by rw [← h1, h2]
    subst this
    exact ⟨rfl, by omega⟩
  refine IEnds.mono (T := ∑ j ∈ Finset.range total, ((v 6).cost+(30*depv j+20*(sz j)+
      (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)+7)+(v 6).cost+5)
    (IEnds.forVar (i := 17) (hi := v 6) (body := h2q3ceaJob)
    (I := fun j σ1 r1 => σ1.loc 14 = ((h2ceaPp (tb+w) sz j : ℕ) : ℤ) ∧
      (∀ x, x < 17 → x ≠ 14 → σ1.loc x = σ.loc x) ∧ (∀ a < fr, σ1.mem a = σ.mem a) ∧
      (∀ i < w, σ1.mem (tb+i) = σ.mem (tb+i)) ∧
      (∀ j' < j, σ1.mem (fr+j') = ((h2ceaPp (tb+w) sz j' : ℕ) : ℤ)) ∧
      (∀ j' < j, ∀ u < rowsv j'^depv j', ∀ c < innerv j'^depv j',
        σ1.mem (h2ceaPp (tb+w) sz j'+u*(innerv j'^depv j')+c) =
          if rbv j'*(rowsv j'^depv j')+u < nrv j' ∧ c ∈ Sset j' u then 1 else 0) ∧
      (∀ j' < j, ∀ c < sz j', ((h2ceaPp (tb+w) sz j'+c : ℕ) : ℤ) ∈ r1) ∧
      (∀ j' < j, ((fr+j' : ℕ) : ℤ) ∈ r1) ∧ L ⊆ r1)
    total (fun j => 30*depv j+20*(sz j)+(rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)
    ?_ ?_ ?_ ?_ (hW total (by omega)) le_rfl)
    (by
      have : ∑ j ∈ Finset.range total, ((v 6).cost+(30*depv j+20*(sz j)+
          (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+600)+7) ≤
          ∑ j ∈ Finset.range total, (30*depv j+20*(sz j)+
          (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620) :=
        Finset.sum_le_sum fun j _ => by simp [Expr.cost]; omega
      have key : ∀ j, sz j = rowsv j^depv j*innerv j^depv j := fun _ => rfl
      simp only [Expr.cost, key] at this ⊢
      omega) (fun _ _ h => h)
  · -- start
    refine ⟨by simp [Function.update_apply, hpp0, h14], fun x hx hx14 => by simp [Function.update_apply, show x ≠ 17 by omega],
      fun a ha => rfl, fun i hi => rfl, fun j hj => by omega, fun j hj => by omega, fun j hj => by omega,
      fun j hj => by omega, subset_rfl⟩
  · -- round
    rintro j σ1 r1 hj hj17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, b1, b2, b3, hs1, hR1, hI1, hdep, hnr,
      hrbu, hS, hD⟩ := hok j hj
    have hRIj : h2ceaPp (tb+w) sz j+sz j ≤ lim.space := by
      have := hppm (j+1) total (by omega); rw [hpp1] at this; omega
    have hpjt : tb+w ≤ h2ceaPp (tb+w) sz j := by unfold h2ceaPp; omega
    have hfs : fr ≤ lim.space := by omega
    obtain ⟨rbR, hrb1, hrb2, hiff⟩ : ∃ rbR, (rbv j < nrv j → rbR = rbv j*(rowsv j^depv j)) ∧
        (¬ rbv j < nrv j → rbR = nrv j) ∧ ∀ u, rbR+u < nrv j ↔ rbv j*(rowsv j^depv j)+u < nrv j := by
      by_cases hb : rbv j < nrv j
      · exact ⟨_, fun _ => rfl, fun h => absurd hb h, fun u => Iff.rfl⟩
      · refine ⟨nrv j, fun h => absurd h hb, fun _ => rfl, fun u => ?_⟩
        have : nrv j ≤ rbv j*(rowsv j^depv j) := by
          have := Nat.mul_le_mul_right (rowsv j^depv j) (not_lt.1 hb)
          exact le_trans (Nat.le_mul_of_pos_right _ hR1) this
        constructor <;> intro h <;> omega
    have hnrR : ((nrv j*(rowsv j^depv j)+rowsv j^depv j : ℕ) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast hrbu) hsw
    refine IEnds.mono (h2q3cea_job_iends (σ := σ1) (L := r1) (fr := fr) (jp := jp) (spc := spc)
      (rowT := rowT) (w := w) (rOff := rOff) (aOff := aOff) (tb := tb) (pp := h2ceaPp (tb+w) sz j) (jj := j)
      (s := sv j) (rb := rbv j) (dep := depv j) (rows := rowsv j) (inner := innerv j) (wptr := wptrv j)
      (nr := nrv j) (R := rowsv j^depv j) (Ii := innerv j^depv j) (KL := innerv j^depv j)
      (Sset := Sset j) (rbR := rbR) hsw hsp
      (by rw [iloc 2 (by omega) (by omega)]; exact h2) (by rw [iloc 4 (by omega) (by omega)]; exact h4)
      (by rw [iloc 5 (by omega) (by omega)]; exact h5) (by rw [iloc 7 (by omega) (by omega)]; exact h7)
      (by rw [iloc 9 (by omega) (by omega)]; exact h9) (by rw [iloc 10 (by omega) (by omega)]; exact h10)
      (by rw [iloc 11 (by omega) (by omega)]; exact h11) (by rw [iloc 12 (by omega) (by omega)]; exact h12)
      i14 hj17
      (by rw [iM1 _ (by omega)]; exact m1) (by rw [iM1 _ (by omega)]; exact m2)
      (by rw [iM1 _ (by omega)]; exact m3) (by rw [iM1 _ (by omega)]; exact m4)
      (by rw [iM1 _ (by omega)]; exact m5) (by rw [iM1 _ (by omega)]; exact m6)
      (by rw [iM1 _ (by omega)]; exact m7)
      (iL3 l1) (iL3 l2) (iL3 l3) (iL3 l4) (iL3 l5) (iL3 l6) (iL3 l7)
      (by omega) (by omega) (by omega) (by omega) hpjt (by omega)
      (fun i hi => by rw [iM2 i hi]; exact hpw i hi) (fun i hi => iL3 (hpl i hi)) hs1 hword hw1
      rfl rfl hR1 hI1 hdep hRIj hnr hrb1 hrb2 hnrR hS
      (fun u hu hc mem' L' h h' => by
        have hb : rbv j < nrv j := by
          by_contra hb; rw [hrb2 hb] at hc; omega
        obtain rfl := hrb1 hb
        exact hD u hu hc mem' L' (fun a ha => (h a ha).trans (iM1 a ha)) (iL3.trans h'))) le_rfl ?_
    rintro σ' r' ⟨o14, oloc, omem, olc, olt, oL⟩
    simp only [hiff] at omem
    have hAfr : ∀ a, a < h2ceaPp (tb+w) sz j → a ≠ fr+j → σ'.mem a = σ1.mem a := fun a h1 h2 => by
      rw [omem a, if_neg, if_neg (by omega), if_neg h2]
      rintro ⟨u, -, -, q, -, rfl⟩; omega
    have hlt : ∀ j' u c, u < rowsv j'^depv j' → c < innerv j'^depv j' →
        u*(innerv j'^depv j')+c < sz j' := fun j' u c hu hc => by
      have : (u+1)*(innerv j'^depv j') ≤ (rowsv j'^depv j')*(innerv j'^depv j') :=
        Nat.mul_le_mul_right _ hu
      have e : (u+1)*(innerv j'^depv j') = u*(innerv j'^depv j')+innerv j'^depv j' := by ring
      show _ < (rowsv j'^depv j')*(innerv j'^depv j')
      omega
    refine ⟨(oloc 17 (by omega) (by omega)).trans hj17, ?_, fun x hx hx14 => ?_, fun a ha => ?_,
      fun i hi => ?_, fun j' hj' => ?_, fun j' hj' u hu c hc => ?_, fun j' hj' c hc => ?_,
      fun j' hj' => ?_, iL3.trans oL⟩
    · simp only [Function.update_apply]
      rw [if_neg (by omega), o14, hpp1]
    · simp only [Function.update_apply]
      rw [if_neg (by omega), oloc x (by omega) hx14, iloc x hx hx14]
    · simp only []
      rw [hAfr a (by omega) (by omega), iM1 a ha]
    · simp only []
      rw [hAfr (tb+i) (by omega) (by omega), iM2 i hi]
    · simp only []
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · rw [hAfr (fr+j') (by omega) (by omega), iM3 j' h]
      · rw [omem, if_neg, if_neg (by omega), if_pos rfl]
        rintro ⟨u, -, -, q, -, h⟩; omega
    · simp only []
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · have h1 := hppm (j'+1) j h
        rw [hpp1] at h1
        have h2 := hlt j' u c hu hc
        have h3 := hpp1 j'
        have h0 := hppm 0 j' (by omega)
        rw [hpp0] at h0
        rw [hAfr _ (by omega) (by omega), iM4 j' h u hu c hc]
      · have h2 : u*(innerv j'^depv j')+c < (rowsv j'^depv j')*(innerv j'^depv j') := hlt j' u c hu hc
        by_cases hh : rbv j'*(rowsv j'^depv j')+u < nrv j' ∧ c ∈ Sset j' u
        · rw [omem, if_pos ⟨u, hu, hh.1, c, hh.2, rfl⟩, if_pos hh]
        · rw [omem, if_neg, if_pos ⟨by omega, by omega⟩,
            if_neg hh]
          rintro ⟨u', hu', hc', q, hq, heq⟩
          obtain ⟨rfl, rfl⟩ := hsplit u' u q c _ (hS u' q hq) hc (by omega)
          exact hh ⟨hc', hq⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact oL (iL1 j' h c hc)
      · exact olc c hc
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact oL (iL2 j' h)
      · exact olt
  · rintro σ1 r1 h17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    exact ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
  · rintro j σ1 r1 hj h17 ⟨i14, iloc, iM1, iM2, iM3, iM4, iL1, iL2, iL3⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, iloc 6 (by omega) (by omega), h6]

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the whole run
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

/-- Job facts survive a change of memory above `fr` and a larger live set. -/
theorem H2cJobOK.rebase {mem mem' : ℕ → ℤ} {L L' : Set ℤ} {lim : Limits}
    {fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr : ℕ} {Sset : ℕ → Set ℕ}
    (h : H2cJobOK mem L lim fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr Sset)
    (hm : ∀ a < fr, mem' a = mem a) (hL : L ⊆ L') :
    H2cJobOK mem' L' lim fr jp spc rowT w rOff aOff j s rb dep rows inner wptr nr Sset := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, l1, l2, l3, l4, l5, l6, l7, b1, b2, b3, hs1, hR1, hI1, hdep, hnr,
    hrbu, hS, hD⟩ := h
  refine ⟨by rw [hm _ (by omega)]; exact m1, by rw [hm _ (by omega)]; exact m2,
    by rw [hm _ (by omega)]; exact m3, by rw [hm _ (by omega)]; exact m4,
    by rw [hm _ (by omega)]; exact m5, by rw [hm _ (by omega)]; exact m6,
    by rw [hm _ (by omega)]; exact m7, hL l1, hL l2, hL l3, hL l4, hL l5, hL l6, hL l7,
    b1, b2, b3, hs1, hR1, hI1, hdep, hnr, hrbu, hS, fun u hu hb mem'' L'' h1 h2 => ?_⟩
  exact hD u hu hb mem'' L'' (fun a ha => (h1 a ha).trans (hm a ha)) (hL.trans h2)

theorem h2cea_pp_le (b : ℕ) (sz : ℕ → ℕ) {j k : ℕ} (h : j+1 ≤ k) :
    h2ceaPp b sz j + sz j ≤ h2ceaPp b sz k := by
  unfold h2ceaPp
  have := Finset.sum_le_sum_of_subset (f := sz) (Finset.range_mono h)
  rw [Finset.sum_range_succ] at this
  omega

open Classical in
/-- The postcondition of the `A` panels program on raw words. -/
def H2ceaOut (mem : ℕ → ℤ) (L : Set ℤ) (fr tot r w : ℕ) (rbv depv rowsv innerv nrv : ℕ → ℕ)
    (Sset : ℕ → ℕ → Set ℕ) (σ' : State) (L' : Set ℤ) : Prop :=
  σ'.loc 0 = ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot : ℕ) : ℤ) ∧
  (∀ j < tot, σ'.mem (fr+j) =
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j : ℕ) : ℤ)) ∧
  (∀ j < tot, ∀ u < rowsv j^depv j, ∀ c < innerv j^depv j,
    σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+u*(innerv j^depv j)+c) =
      if rbv j*(rowsv j^depv j)+u < nrv j ∧ c ∈ Sset j u then 1 else 0) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot) =
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+3 : ℕ) : ℤ) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+1) = (r : ℤ) ∧
  σ'.mem (h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+2) = (fr : ℤ) ∧
  (∀ a < fr, σ'.mem a = mem a) ∧
  (∀ j < tot, ((fr+j : ℕ) : ℤ) ∈ L') ∧
  (∀ j < tot, ∀ c < (rowsv j^depv j)*(innerv j^depv j),
    ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j+c : ℕ) : ℤ) ∈ L') ∧
  (∀ c < 3, ((h2ceaPp (fr+tot+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) tot+c : ℕ) : ℤ) ∈ L') ∧
  L ⊆ L'

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem h2q3cea_run_iends {σ : State} {L : Set ℤ}
    {r fr rr jp spc total w ro rowT rOff aOff : ℕ} {sv rbv depv rowsv innerv wptrv nrv : ℕ → ℕ}
    {Sset : ℕ → ℕ → Set ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsp : 130 ≤ lim.space)
    (h1 : σ.loc 1 = r) (h2 : σ.loc 2 = fr)
    (m1 : σ.mem (r+1) = rr) (m2 : σ.mem (r+2) = jp) (m3 : σ.mem (r+5) = spc)
    (m4 : σ.mem (r+7) = total) (m5 : σ.mem (r+6) = w) (m6 : σ.mem (rr+1) = ro)
    (m7 : σ.mem (rr+2) = rowT) (m8 : σ.mem (ro+4) = rOff) (m9 : σ.mem (ro+5) = aOff)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ L) (l2 : ((r+2 : ℕ) : ℤ) ∈ L) (l3 : ((r+5 : ℕ) : ℤ) ∈ L)
    (l4 : ((r+7 : ℕ) : ℤ) ∈ L) (l5 : ((r+6 : ℕ) : ℤ) ∈ L) (l6 : ((rr+1 : ℕ) : ℤ) ∈ L)
    (l7 : ((rr+2 : ℕ) : ℤ) ∈ L) (l8 : ((ro+4 : ℕ) : ℤ) ∈ L) (l9 : ((ro+5 : ℕ) : ℤ) ∈ L)
    (r1 : r+7 < lim.space) (r2 : rr+2 < lim.space) (r3 : ro+5 < lim.space)
    (hword : ((2^(w+1) : ℕ) : ℤ) ≤ lim.word) (hw1 : 1 ≤ w)
    (hok : ∀ j < total, H2cJobOK σ.mem L lim fr jp spc rowT w rOff aOff j (sv j) (rbv j) (depv j)
      (rowsv j) (innerv j) (wptrv j) (nrv j) (Sset j))
    (hRI : fr+total+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) ≤ lim.space)
    (hst : h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total+3 < lim.space) :
    IEnds lim P d h2q3ceaProg σ L
      (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+40*w+400)
      (H2ceaOut σ.mem L fr total r w rbv depv rowsv innerv nrv Sset) := by
  have hpp : h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total =
      fr+total+w+∑ i ∈ Finset.range total, (rowsv i^depv i)*(innerv i^depv i) := rfl
  have hfw : fr+total+w ≤ lim.space := by omega
  unfold h2q3ceaProg
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  refine IEnds.seq 200 (h2q3cea_pre_iends hsw hsp h1 h2 m1 m2 m3 m4 m5 m6 m7 m8 m9
    l1 l2 l3 l4 l5 l6 l7 l8 l9 r1 r2 r3 (by omega)) ?_ (by omega)
  rintro σ1 L1 ⟨e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e14, e15, ex, em, eL⟩
  subst eL
  refine IEnds.seq (40*w+30) (h2q3cea_powtab_iends (σ := σ1) (L := L1) (tb := fr+total) (w := w)
    hsw hsp e7 e12 e15 (by omega) hword) ?_ (by omega)
  rintro σ2 L2 ⟨q1, q2, q3, q4⟩
  have lc : ∀ x, x ≠ 15 → x ≠ 16 → σ2.loc x = σ1.loc x := q1
  have hmem : ∀ a < fr, σ2.mem a = σ.mem a := fun a ha => by rw [q2 a, if_neg (by omega), em]
  refine IEnds.seq (∑ j ∈ Finset.range total, (30*depv j+20*((rowsv j^depv j)*(innerv j^depv j))+
        (rowsv j^depv j)*(120*w+40*(innerv j^depv j)+320)+620)+20)
    (h2q3cea_jobs_iends (σ := σ2) (L := L2) (fr := fr) (jp := jp) (spc := spc) (rowT := rowT) (w := w)
      (rOff := rOff) (aOff := aOff) (tb := fr+total) (total := total) (sv := sv) (rbv := rbv)
      (depv := depv) (rowsv := rowsv) (innerv := innerv) (wptrv := wptrv) (nrv := nrv) (Sset := Sset)
      hsw hsp (by rw [lc 2 (by omega) (by omega), ex 2 (by omega)]; exact h2)
      (by rw [lc 4 (by omega) (by omega)]; exact e4) (by rw [lc 5 (by omega) (by omega)]; exact e5)
      (by rw [lc 6 (by omega) (by omega)]; exact e6) (by rw [lc 7 (by omega) (by omega)]; exact e7)
      (by rw [lc 9 (by omega) (by omega)]; exact e9) (by rw [lc 10 (by omega) (by omega)]; exact e10)
      (by rw [lc 11 (by omega) (by omega)]; exact e11) (by rw [lc 12 (by omega) (by omega)]; exact e12)
      (by rw [lc 14 (by omega) (by omega)]; exact e14)
      (fun i hi => by rw [q2, if_pos ⟨by omega, by omega⟩]; simp)
      (fun i hi => q3 i hi) (le_refl _) hword hw1
      (fun j hj => (hok j hj).rebase (fun a ha => (hmem a ha)) q4)
      hRI) ?_ (by omega)
  rintro σ3 L3 ⟨p14, ploc, pm, pw, ptab, pv, pl, pt, pL⟩
  have k1 : σ3.loc 1 = r := by
    rw [ploc 1 (by omega) (by omega), lc 1 (by omega) (by omega), ex 1 (by omega)]; exact h1
  have k2 : σ3.loc 2 = fr := by
    rw [ploc 2 (by omega) (by omega), lc 2 (by omega) (by omega), ex 2 (by omega)]; exact h2
  refine IEnds.mono (h2q3cea_rec_iends (σ := σ3) (L := L3) (r := r) (fr := fr)
    (pp := h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total)
    hsw hsp k1 k2 p14 hst) (by omega) ?_
  rintro σ4 L4 ⟨t0, t1, t2⟩
  have hge : fr+total+w ≤ h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total := by
    rw [hpp]; omega
  have hlt : ∀ j < total, h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j +
      (rowsv j^depv j)*(innerv j^depv j) ≤
      h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total := fun j hj => by
    exact h2cea_pp_le _ _ (show j+1 ≤ total from hj)
  have hpj : ∀ j, fr+total+w ≤ h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) j :=
    fun j => by unfold h2ceaPp; omega
  have hne : ∀ a, a < h2ceaPp (fr+total+w) (fun i => (rowsv i^depv i)*(innerv i^depv i)) total →
      σ4.mem a = σ3.mem a := fun a ha => by
    rw [t1 a, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨t0, fun j hj => ?_, fun j hj u hu c hc => ?_, by rw [t1, if_pos rfl], by rw [t1, if_neg (by omega), if_pos rfl],
    by rw [t1, if_neg (by omega), if_neg (by omega), if_pos rfl], fun a ha => ?_, fun j hj => ?_,
    fun j hj c hc => ?_, fun c hc => ?_, fun y hy => ?_⟩
  · rw [hne _ (by have := hlt j hj; omega)]
    exact ptab j hj
  · have h1' : u*(innerv j^depv j)+c < (rowsv j^depv j)*(innerv j^depv j) := by
      have : (u+1)*(innerv j^depv j) ≤ (rowsv j^depv j)*(innerv j^depv j) := Nat.mul_le_mul_right _ hu
      have e : (u+1)*(innerv j^depv j) = u*(innerv j^depv j)+innerv j^depv j := by ring
      omega
    rw [hne _ (by have := hlt j hj; omega)]
    exact pv j hj u hu c hc
  · rw [hne _ (by omega), pm a ha, hmem a ha]
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pt j hj)))
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pl j hj c hc)))
  · rw [t2]
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl
    · simp
    · simp
    · simp
  · rw [t2]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (pL (q4 hy))))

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
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter body

Locals `0 r₀, 1 side, 2 w`. It reads `S`, `count`, `offT`, computes `L = S/2`, the header layout and
the arena, builds the tables `p2`, `p4`, `powers` and the context pair, and calls the legacy entry
of the side (`firstNormal = 1 - side`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The straight-line prefix of the adapter. Registers: `3 S`, `4 count`, `5 offT`, `6 L`,
`7 p2`, `8 p4`, `9 powers`, `10 maskTape`, `11 labelTape`, `12 decoded`, `13 mask`, `14 digits`,
`15 fiberLimits`, `16 outputLimits`, `17 arena`, `18 rows`, `19 marks`, `20 maps`, `21 expanded`,
`22 fr`, `23 blocks`. -/
def h2q3k1lAdSm (b : ℕ) : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 6 (v 6 +' k 2), .ld 3 (v 6), .ld 4 (v 0 +' k 6), .ld 5 (v 0 +' k 4),
   .call (b+57) [v 3] 6,
   .set 7 (v 2 +' k 11), .set 8 (v 7 +' v 3), .set 9 (v 8 +' v 3),
   .set 10 ((v 9 +' (v 3 +' v 3)) +' k 2), .set 11 (v 10 +' v 3), .set 12 (v 11 +' v 3),
   .set 13 (v 12 +' v 3), .set 14 (v 13 +' v 3), .set 15 ((v 14 +' v 3) +' k 1),
   .set 16 (v 15 +' (v 3 *' v 3)),
   .set 17 (v 2 +' (k 16 *' ((v 3 +' k 8) *' (v 3 +' k 8)))),
   .set 18 (v 17 +' (v 4 *' (v 3 +' k 1))), .set 19 (v 18 +' (k 5 *' v 4)), .set 20 (v 19 +' v 4),
   .set 21 (v 20 +' v 4), .set 22 (v 21 +' (k 5 *' v 4)),
   .call (b+53) [v 7, v 3, k 2] 23, .call (b+53) [v 8, v 3, k 4] 23,
   .call (b+53) [v 9, (v 3 +' v 3) +' k 2, k 2] 23,
   .ld 23 (v 9 +' v 3),
   .st (v 2 +' k 1) (v 18), .st (v 2 +' k 2) (v 19)]

/-- The 27 arguments of the legacy entry. -/
def h2q3k1lAdArgs : List Expr :=
  [v 3, v 4, v 3 +' k 2, v 23, v 5, v 9, v 2, v 7, v 8, v 22, (v 3 +' v 3) +' k 1, v 10, v 11,
   v 12, v 13, v 14, v 2 +' k 3, v 17, v 15, v 18, v 16, v 19, v 20, v 21, v 2 +' k 1, v 6,
   k 1 -' v 1]

def h2q3k1lAd (b : ℕ) : Stmt :=
  smStmt (h2q3k1lAdSm b) ;;
    .ite (.eq (v 1) (k 1)) (.call (b+54) h2q3k1lAdArgs 0) (.call (b+55) h2q3k1lAdArgs 0)

/-- The oracles of the calls of the adapter. -/
def h2q3k1lE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+57 then vals.getD 0 0 / 2 else vals.getD 0 0
  Mf p vals μ := if p = b+57 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z
  Rf p vals r := if p = b+57 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0)
  Tc p vals := if p = b+57 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0)

theorem h2q3k1lE_O (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lE b).O p vals μ = if p = b+57 then vals.getD 0 0 / 2 else vals.getD 0 0 := rfl

theorem h2q3k1lE_Mf (b : ℕ) (p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1lE b).Mf p vals μ = if p = b+57 then μ else fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z := rfl

theorem h2q3k1lE_Rf (b : ℕ) (p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1lE b).Rf p vals r = if p = b+57 then r else r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) :=
  rfl

/-! ## The layout -/

def h2q3k1lP2 (w : ℕ) : ℕ := w+11
def h2q3k1lP4 (w S : ℕ) : ℕ := h2q3k1lP2 w+S
def h2q3k1lPw (w S : ℕ) : ℕ := h2q3k1lP4 w S+S
def h2q3k1lMt (w S : ℕ) : ℕ := h2q3k1lPw w S+(2*S+2)
def h2q3k1lLt (w S : ℕ) : ℕ := h2q3k1lMt w S+S
def h2q3k1lDec (w S : ℕ) : ℕ := h2q3k1lLt w S+S
def h2q3k1lMask (w S : ℕ) : ℕ := h2q3k1lDec w S+S
def h2q3k1lDig (w S : ℕ) : ℕ := h2q3k1lMask w S+S
def h2q3k1lFl (w S : ℕ) : ℕ := h2q3k1lDig w S+(S+1)
def h2q3k1lOl (w S : ℕ) : ℕ := h2q3k1lFl w S+S*S
def h2q3k1lRows (w S c : ℕ) : ℕ := h2q3k1bArena w S+c*(S+1)
def h2q3k1lMarks (w S c : ℕ) : ℕ := h2q3k1lRows w S c+5*c
def h2q3k1lMaps (w S c : ℕ) : ℕ := h2q3k1lMarks w S c+c
def h2q3k1lExp (w S c : ℕ) : ℕ := h2q3k1lMaps w S c+c
def h2q3k1lFr (w S c : ℕ) : ℕ := h2q3k1lExp w S c+5*c

theorem h2q3k1lSq (S : ℕ) : (S+8)^2 = (S+8)*(S+8) := by ring

/-- The registers after the prefix. -/
theorem h2q3k1lAd_regs (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = side ∧ s.ρ 2 = w ∧ s.ρ 3 = S ∧ s.ρ 4 = cnt ∧ s.ρ 5 = off ∧
    s.ρ 6 = S/2 ∧ s.ρ 7 = h2q3k1lP2 w ∧ s.ρ 8 = h2q3k1lP4 w S ∧ s.ρ 9 = h2q3k1lPw w S ∧
    s.ρ 10 = h2q3k1lMt w S ∧ s.ρ 11 = h2q3k1lLt w S ∧ s.ρ 12 = h2q3k1lDec w S ∧
    s.ρ 13 = h2q3k1lMask w S ∧ s.ρ 14 = h2q3k1lDig w S ∧ s.ρ 15 = h2q3k1lFl w S ∧
    s.ρ 16 = h2q3k1lOl w S ∧ s.ρ 17 = h2q3k1bArena w S ∧ s.ρ 18 = h2q3k1lRows w S cnt ∧
    s.ρ 19 = h2q3k1lMarks w S cnt ∧ s.ρ 20 = h2q3k1lMaps w S cnt ∧ s.ρ 21 = h2q3k1lExp w S cnt ∧
    s.ρ 22 = h2q3k1lFr w S cnt ∧ s.ρ 23 = 2^S := by
  intro s
  simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
    h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt, h2q3k1lLt,
    h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena, h2q3k1lRows,
    h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]
  refine ⟨by omega, by omega, ?_⟩
  rw [if_pos (by omega)]
  have := Int.toNat_natCast (2^S)
  push_cast at this
  exact this

/-- The memory after the prefix. -/
theorem h2q3k1lAd_mem (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    (∀ z, (z < w ∨ w+13+4*S ≤ z) → s.μ z = μ z) ∧
    (∀ i < S, s.μ (h2q3k1lP2 w+i) = ((2^i : ℕ) : ℤ)) ∧
    (∀ i < S, s.μ (h2q3k1lP4 w S+i) = ((4^i : ℕ) : ℤ)) ∧
    (∀ i < 2*S+2, s.μ (h2q3k1lPw w S+i) = ((2^i : ℕ) : ℤ)) ∧
    s.μ (w+1) = (h2q3k1lRows w S cnt : ℕ) ∧ s.μ (w+2) = (h2q3k1lMarks w S cnt : ℕ) := by
  intro s
  have hsimp : s.μ = fun z => 
    if z = w+2 then ((h2q3k1lMarks w S cnt : ℕ) : ℤ) else if z = w+1 then ((h2q3k1lRows w S cnt : ℕ) : ℤ)
    else if h2q3k1lPw w S ≤ z ∧ z < h2q3k1lPw w S+(S+S+2) then ((2^(z-h2q3k1lPw w S) : ℕ) : ℤ)
    else if h2q3k1lP4 w S ≤ z ∧ z < h2q3k1lP4 w S+S then ((4^(z-h2q3k1lP4 w S) : ℕ) : ℤ)
    else if h2q3k1lP2 w ≤ z ∧ z < h2q3k1lP2 w+S then ((2^(z-h2q3k1lP2 w) : ℕ) : ℤ) else μ z := by
    funext z
    simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
      h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt, h2q3k1lLt,
      h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena, h2q3k1lRows,
      h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]
  have hP : ∀ z, s.μ z = _ := fun z => congrFun hsimp z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rw [hP z]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | rfl | omega
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · intro i hi
    rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, Nat.add_sub_cancel_left]
    split_ifs <;> first | omega | rfl
  · rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | omega | rfl
  · rw [hP]
    simp only [h2q3k1lP2, h2q3k1lP4, h2q3k1lPw]
    split_ifs <;> first | omega | rfl

/-- The live set after the prefix. -/
theorem h2q3k1lAd_live (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    let s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)
    s.r = insert ((w+2 : ℕ) : ℤ) (insert ((w+1 : ℕ) : ℤ)
      (((r ∪ m3cells (h2q3k1lP2 w) S) ∪ m3cells (h2q3k1lP4 w S) S) ∪
        m3cells (h2q3k1lPw w S) (S+S+2))) := by
  intro s
  simp [s, h2q3k1lAdSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1lE_O,
    h2q3k1lE_Rf, h2q3k1lE_Mf, hm1, hm2, hm3, hm4, hm5, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw,
    h2q3k1lMt, h2q3k1lLt, h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl,
    h2q3k1bArena, h2q3k1lRows, h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter prefix is `smOk`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The powers table call, in the oracle form of `Sm.ok`. -/
theorem h2q3k1l_pow_call {lim : Limits} {P : Program} {d p dst L bs : ℕ} {μ : ℕ → ℤ}
    {s r0 : Set ℤ} (hp : P[p]? = some powTableBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + L ≤ lim.space) (hpow : ∀ j ≤ L, ((bs ^ j : ℕ) : ℤ) ≤ lim.word)
    (hr : s ⊆ r0) :
    IMeets lim P p d [(dst : ℤ), (L : ℤ), (bs : ℤ)] μ r0 (powTableTime L)
      (fun ret μ' r' => ret = (dst : ℤ) ∧
        μ' = (fun z => if dst ≤ z ∧ z < dst + L then ((bs ^ (z - dst) : ℕ) : ℤ) else μ z) ∧
        s ∪ m3cells dst L ⊆ r') := by
  refine (h2q3k1l_pow_imeets hp hw hdst hpow).mono le_rfl ?_
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4, h5⟩
  refine ⟨h1, ?_, Set.union_subset (hr.trans h4) ?_⟩
  · funext z
    by_cases hz : dst ≤ z ∧ z < dst + L
    · rw [if_pos hz]
      have := h2 (z - dst) (by simp [powList]; omega)
      rw [show dst + (z - dst) = z by omega] at this
      simpa [powList] using this
    · rw [if_neg hz]
      exact h3 z (by unfold Outside; omega)
  · intro z ⟨hz1, hz2⟩
    have := h5 (z - dst) (by omega) (by omega)
    rwa [show (dst : ℤ) + (z - dst) = z by ring] at this

/-- The adapter prefix is `smOk`. -/
theorem h2q3k1lAd_ok {lim : Limits} {P : Program} {d b B S L cnt off w r0 rw dsc side : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) (hL : S = 2*L)
    (hB : (B : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (l5 : (r0 : ℤ)+4 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : r0+4 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B)
    (hfit : w+16*((S+8)*(S+8))+cnt*(S+1)+12*cnt ≤ B) (h5c : 5*cnt ≤ B) (hcs : cnt*(S+1) ≤ B)
    (hS8 : S+8 ≤ B) (h16 : 16 ≤ B)
    (hfs : w+16*((S+8)*(S+8))+cnt*(S+1)+12*cnt+(2*S+4) ≤ lim.space)
    (hPm : P[b+53]? = some powTableBody) (hPh : P[b+57]? = some h2q3k1lHalf)
    (hpow2 : ∀ j ≤ S, ((2 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow4 : ∀ j ≤ S, ((4 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hpow2' : ∀ j ≤ S+S+2, ((2 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B) :
    smOk (h2q3k1lE b) lim P d B (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) := by
  simp [h2q3k1lAdSm, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1lE_O, h2q3k1lE_Mf, h2q3k1lE_Rf, hm1, hm2, hm3, hm4, hm5]
  have hsq : (S+8)*(S+8) = S*S+16*S+64 := by ring
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0' hr
    subst hL
    refine (h2q3k1l_half_imeets (E := h2q3k1lE b) hB hPh L hBL μ r0' (by exact_mod_cast hSw)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; push_cast; omega, h2, hr.trans h3⟩
  · intro r0' hr
    refine (h2q3k1l_pow_call (s := r) hPm hw (by simp only [Nat.cast_ofNat] at *; omega) hpow2 hr).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc
    refine (h2q3k1l_pow_call (s := r ∪ m3cells (w+11) S) hPm hw (by simp only [Nat.cast_ofNat] at *; omega) hpow4
      (Set.union_subset hr hc)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · intro r0' hr hc hc2
    refine (h2q3k1l_pow_call (s := r ∪ m3cells (w+11) S ∪ m3cells (w+11+S) S) hPm hw (by simp only [Nat.cast_ofNat] at *; omega)
      hpow2' (Set.union_subset (Set.union_subset hr hc) hc2)).mono ?_ ?_
    · simp [h2q3k1lE]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; rfl, by simpa using h2, ?_⟩
      simpa [Set.union_subset_iff] using h3
  · right; simp only [m3cells, Set.mem_setOf_eq]; push_cast; omega
  · split_ifs <;> first | positivity | omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter as an `IMeets`

The prefix is `smIEnds`, then the side test and the call of the legacy entry.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1lAd_args_cost : (h2q3k1lAdArgs.map Expr.cost).sum ≤ 400 := by
  simp [h2q3k1lAdArgs, Expr.cost]

/-- The adapter, from the prefix facts and the two entry calls. -/
theorem h2q3k1l_ad_imeets {lim : Limits} {P : Program} {d b B r0 side w : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} {T1 : ℕ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hP : P[b+56]? = some (h2q3k1lAd b))
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (h1B : 1 ≤ B)
    (hpre : smOk (h2q3k1lE b) lim P d B (h2q3k1lAdSm b) (m3init [r0, side, w] μ r))
    (hargs : ∀ e ∈ h2q3k1lAdArgs,
      slRok (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ B e)
    (hC1 : (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ 1 = 1 →
      ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).r ⊆ r' →
      IMeets lim P (b+54) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, side, w] μ r)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).μ r' T1 R)
    (hC0 : (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ 1 ≠ 1 →
      ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).r ⊆ r' →
      IMeets lim P (b+55) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, side, w] μ r)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).μ r' T1 R) :
    IMeets lim P (b+56) d [(r0 : ℤ), (side : ℤ), (w : ℤ)] μ r
      (smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)+410+T1) R := by
  set s := smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) with hs
  refine IMeets.of_body hP ?_
  unfold h2q3k1lAd
  have hpre' := smIEnds (h2q3k1lE b) (lim := lim) (P := P) (d := d) hB (h2q3k1lAdSm b)
    (m3init [r0, side, w] μ r) r (Set.Subset.refl _) hpre
  have e0 : (m3init [r0, side, w] μ r).σ =
      ⟨frame ([(r0 : ℤ), (side : ℤ), (w : ℤ)]), μ⟩ := by
    rw [m3init_σ]; rfl
  rw [e0] at hpre'
  refine IEnds.seq _ hpre' ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  have hσ : ∀ x, s.σ.loc x = (s.ρ x : ℤ) := fun x => rfl
  obtain ⟨hsf, hrd, hh⟩ := Cn.iends_ite (r := r') (Cn.eq (v 1) (k 1)) hB hσ ⟨trivial, h1B⟩
  have hcall : ∀ p (hC : ∀ r'', s.r ⊆ r'' →
      IMeets lim P p (d+1) ((h2q3k1lAdArgs.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) s.μ r'' T1 R),
      IEnds lim P d (.call p h2q3k1lAdArgs 0) s.σ r' (smCost (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, side, w] μ r)+410+T1-smCost (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, side, w] μ r)-(Cond.cost (Cn.eq (v 1) (k 1)).cond+1))
        (fun σ' r' => R (σ'.loc 0) σ'.mem r') := by
    intro p hC
    have h400 := h2q3k1lAd_args_cost
    refine IEnds.call (args := h2q3k1lAdArgs)
      (vals := (h2q3k1lAdArgs.map (slEv s.ρ)).map (fun z : ℕ => (z : ℤ))) (T' := T1) (R := R)
      (hC r' hr') (fun e he => (slEsr (r := r') hσ hB e (hargs e he)).1) ?_
      (fun e he => (slEsr (r := r') hσ hB e (hargs e he)).2.2) hd ?_ ?_
    · rw [List.map_map]
      refine List.map_congr_left fun e he => ?_
      simp only [Function.comp]
      exact (slEsr (r := r') hσ hB e (hargs e he)).2.1
    · simp only [Cn.cond, Cond.cost, Expr.cost]
      omega
    · intro ret μ' r'' h
      simpa using h
  refine IEnds.ite hsf hrd (fun ht => ?_) (fun ht => ?_) (by simp [Cn.cond, Cond.cost, Expr.cost]; omega)
  · have : s.ρ 1 = 1 := by
      have := hh.mp ht
      simp only [Cn.b, slEv] at this
      exact of_decide_eq_true this
    exact hcall _ (hC1 this)
  · have : s.ρ 1 ≠ 1 := by
      intro h1
      apply ht
      apply hh.mpr
      simp [Cn.b, slEv, h1]
    exact hcall _ (hC0 this)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 proper, outer part: design of the tables part `L2WBVOTables`

This file fixes what the native `frontierL2WBVO_tables` computes. The math part
`frontierL2WBVO_value` states it as an explicit contraction.

## The value

For a group `G` (opposite axis `opp`, budget `rem`, start `t`, key `κ`), a channel `ch`, a degree
`deg` and a window coordinate `c` with rare set `J = coord c` (window sites, `|J| ≤ cap`):
```
l2wbvoVal … rank G deg c = sgn_J(κ) · Σ_{o : LowRunOuterLetters k} Π_i φ_i(o_i) · coeff_deg(comp o)
```
Here:
* `φ_i` is the mixed basis (`lowWindowMixedBasis`) at window sites: `none` on `J` (normal `δ₃`,
  opposite `-δ₂`), `some (pair κ i)` off `J` (normal `δ_pair`, opposite `l₀ ± l₁`). At outside
  sites it is the label weight `lowWindowMixedWeight κ i` (`alignedNormalForm`/`alignedOppositeForm`).
* `comp` is the cyclic component (`selectorLowCyclicComponent`). It is the root `o ↦ root ch o`
  when the rare count of `o` on axis `opp` is `≤ rem` and the least start whose window count is
  `≤ cap` is `t`; otherwise it is `0`.

## The algorithm (fits `C·(l2wbvYatesLine+1)`)

Per rank `g·sh+rank₀%sh`, decode the channel `g` with the graded subset visitor
(`selectorSubsetStepBody`, as in `l2wcTablesBody`), giving its `l2wbvChMask`, `opp` and `rem`. Then
for each `t < k`, `deg < cut`, and `J` in graded order (`c` = the visit counter, as in
`l2wCoord`):
1. **fill.** Write a dense mixed-radix array over the restricted letters:
   * outside sites: all letters (`4`/`3`);
   * window sites off `J`: letters `{0,1}`. Normal letter `2` is never read by the basis.
   * `J` sites: the rare letter only.

   The entry is `coeff_deg(comp o)`, read from the roots at `rb`. The rare count and the owner
   are found by an `O(k)` sliding window.
2. **Yates.** Apply `2k` per-site mode products, giving radix `4` outside, `2` off `J` and `1` on
   `J`. Each stage has size `≤ 4^{2k-W}·2^{W-|J|}`.
3. **emit.** For each output and each pair assignment on `J`, write `sgn_J·Y` at
   `tbl+l2wbvoIdx … rank t (l2wKeyCode κ) deg+c`, where `κ` is the anchor.

Cost per `(g,t,deg)`: `Σ_J [12^k·O(k) + 2k·2^{4k-W}/2^{|J|} + 2^{4k-W}·O(k)] ≤ ball·2^{4k-W}·O(k)`.
This uses `12^k ≤ 2^{4k-W}`. Also `cap(rem) ≤ ((M-a)/2)·W/k` for a channel of size `a`, so the
sum over channels is `l2wbvYatesLine`.

| part | content | size |
|---|---|---|
| `frontierL2WBVO_value` | math: `l2wbvoVal = sgn · contraction` (unfold stored/forward/restricted raw) | M |
| A: consts + itab + channel visitor | native | M–L |
| B: per channel `opp, rem`; loops `t, deg` | native | M |
| C: `J` visitor (graded, counter `c`) | native | M |
| D1: fill (odometer, sliding-window owner, root read) | native | L |
| D2: generic mode-product Yates on mixed radices | native | M–L |
| D3: emit (anchors, sign, key code) | native | M |
| bridges: visitor ↔ `l2Rank`/`l2wCoord`, dense Yates ↔ contraction, clock ≤ Yates line | math | M each |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k)

/-- The factor of site `i`. Window sites use the mixed basis: `none` on the rare set `J`, the pair
bit of `lab` elsewhere. Outside sites use the label weight of `lab`. -/
def l2wbvoFactor (opp : Bool) (t : Fin k) (J : Finset (Fin k ⊕ Fin k)) (lab : Fin k ⊕ Fin k → Bool × Bool)
    (i : Fin k ⊕ Fin k) (a : LowWindowLetter i) : ℤ :=
  if i ∈ selectorLowMixedCyclicSites hW opp t then
    lowWindowMixedBasis i (if i ∈ J then none else some (lowWindowMixedPair lab i)) a
  else lowWindowMixedWeight lab i a

/-- The contraction of the cyclic component of `data` (degree `deg`). -/
def l2wbvoContr (opp : Bool) (rem : ℕ) (t : Fin k) (data : LowRunOuterLetters k → ℤ[X]) (deg : ℕ)
    (J : Finset (Fin k ⊕ Fin k)) (lab : Fin k ⊕ Fin k → Bool × Bool) : ℤ :=
  ∑ o : LowRunOuterLetters k, (∏ i, l2wbvoFactor hW opp t J lab i (o i)) *
    (selectorLowCyclicComponent (budget := rem) hW opp t data o).coeff deg

end Contr

/-- The sign of the rare set `J` under the pair bits of `lab`. -/
def l2wbvoSgn {k : ℕ} (J : Finset (Fin k ⊕ Fin k)) (lab : Fin k ⊕ Fin k → Bool × Bool) : ℤ :=
  ∏ i ∈ J, if lowWindowMixedPair lab i then -1 else 1

set_option linter.unusedVariables false in
/-- (value, math M) A stored entry is the signed contraction of its rare set. -/
def frontierL2WBVO_value.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (rank : ℕ) (G : L2WGroup (mid x hp) (outer x hp))
    (deg c : ℕ) (hc : c < l2wInner x hp hW G) (_ :
    l2wbvoVal x hp plan hW side raw rank G deg c =
      l2wbvoSgn ((l2wCoord x hp hW G ⟨c,hc⟩).val.map (Function.Embedding.subtype _)) G.key *
        l2wbvoContr hW G.opp G.rem (l2wStart x hp G) (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank))
          deg ((l2wCoord x hp hW G ⟨c,hc⟩).val.map (Function.Embedding.subtype _)) G.key) :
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
# L2 writer, outer tables: the explicit values of the native parts

## Sites

There are `n = 2k` sites `p < 2k`: `p < k` is `inl p` (normal), `p ≥ k` is `inr (p-k)` (opposite),
as in `finSumFinEquiv` and `l2wKeyCode`. For an axis `opp`, a start `t < k` and a width `W`, site
`p` is a window site iff it lies on axis `opp` and its window index `wbJx k t p = (q+k-t)%k` (`q`
its axis position) is `< W`. A rare set is a predicate `J` on window indices. The class
`wbCls … p` of a site is
* `0`/`1`: outside, normal/opposite;
* `2`/`3`: window, not in `J`, normal/opposite;
* `4`/`5`: window, in `J`, normal/opposite.

Per class: input radix `wbRin` (letters read), output radix `wbRout`, emit radix `wbReS` (label
digits of an anchor), letter offset `wbLo`, and the mode matrix `wbMat c o d` (output `o`, input
digit `d`, letter `wbLo c+d`). The output digit of an outside site is the label code `b₁+2b₂`; of a
window site the pair bit.

## The per-`J` pipeline (all mixed radix, little endian, `wbDig`)

1. **fill** `wbFillG`: the dense array over the restricted letters; entry `j` has letters
   `ℓ_p = lo_p+dig_p(j)`, is `R (Σ_p ℓ_p·ω_p)` (`ω` the base-12 outer index weights) if the rare
   count on axis `opp` is `≤ rem` and `t` is the least start whose window count is `≤ rem·W/k`
   (`wbOwnerOk`), and `0` otherwise.
2. **Yates** `wbYates`: `Y(i) = Σ_j Π_p A_p(dig_s(i,p), dig_r(j,p))·X(j)`.
3. **emit**: for every emit index `u` (digits `δ_p < e_p`), write `wbSgnG … u · Y(wbLin … ym u)` at
   `b0+stride·wbLin … cm u`. `wbLin … cm u` is the key code of the anchor with digits `δ`.

`wbVal k W opp t rem J R u` is the emitted value.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-! ## Mixed radix -/

/-- Prefix product `Π_{q<p} R q`. -/
def wbPre (R : ℕ → ℕ) (p : ℕ) : ℕ := ∏ q ∈ range p, R q

/-- Digit `p` of `i` in the mixed radix `R`. -/
def wbDig (R : ℕ → ℕ) (i p : ℕ) : ℕ := i/wbPre R p%R p

/-- A linear form of the digits: `Σ_{p<n} dig_R(u,p)·w p`. -/
def wbLin (n : ℕ) (R w : ℕ → ℕ) (u : ℕ) : ℕ := ∑ p ∈ range n, wbDig R u p*w p

/-- The sign of the flagged digits: `Π_{p<n, sg p = 1} (-1)^{[dig_R(u,p) = 1]}`. -/
def wbSgnG (n : ℕ) (R sg : ℕ → ℕ) (u : ℕ) : ℤ :=
  ∏ p ∈ range n, if sg p = 1 ∧ wbDig R u p = 1 then -1 else 1

/-- The generic mixed-radix Yates transform (mode products at every site). -/
def wbYates (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (wbPre r n), (∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j

/-- The size of the Yates array after `m` stages (sites `< m` transformed). -/
def wbYSz (n : ℕ) (r s : ℕ → ℕ) (m : ℕ) : ℕ := wbPre s m*∏ p ∈ Ico m n, r p

/-- The offset of the final Yates array when the stages are laid out one after another. -/
def wbYOut (n : ℕ) (r s : ℕ → ℕ) : ℕ := ∑ m ∈ range n, wbYSz n r s m

/-- All the Yates arrays, the input included. -/
def wbYSpan (n : ℕ) (r s : ℕ → ℕ) : ℕ := wbYOut n r s+wbPre s n

/-- The work of the Yates stages: stage `m` reads `r_m` words per output word. -/
def wbYCost (n : ℕ) (r s : ℕ → ℕ) : ℕ := ∑ m ∈ range n, wbPre s (m+1)*∏ p ∈ Ico m n, r p

/-! ## Sites and classes -/

/-- The axis position of site `p < 2k`. -/
def wbAxQ (k p : ℕ) : ℕ := if p < k then p else p-k

/-- The window index of site `p` for start `t`. -/
def wbJx (k t p : ℕ) : ℕ := (wbAxQ k p+k-t)%k

/-- Site `p` is a window site of `(opp, t)`. -/
def wbInWin (k W : ℕ) (opp : Bool) (t p : ℕ) : Bool :=
  (decide (k ≤ p) == opp) && decide (wbJx k t p < W)

/-- The class of site `p` (see the module doc). -/
def wbCls (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  (if wbInWin k W opp t p then (if J (wbJx k t p) then 4 else 2) else 0)+(if p < k then 0 else 1)

/-- Input radix of a class. -/
def wbRin (c : ℕ) : ℕ := if c = 0 then 4 else if c = 1 then 3 else if c < 4 then 2 else 1

/-- Output radix of a class. -/
def wbRout (c : ℕ) : ℕ := if c < 2 then 4 else if c < 4 then 2 else 1

/-- Letter offset of a class (the rare letter on `J`). -/
def wbLo (c : ℕ) : ℕ := if c = 4 then 3 else if c = 5 then 2 else 0

/-- The mode matrix of a class: output digit `o`, input digit `d` (letter `wbLo c+d`). -/
def wbMat (c o d : ℕ) : ℤ :=
  let e : ℕ → ℤ := fun a => if d = a then 1 else 0
  if c = 0 then (if o = 0 then e 0+e 3 else if o = 1 then e 1-e 3 else if o = 2 then e 0 else e 1)
  else if c = 1 then
    (if o = 0 then e 0+e 1 else if o = 1 then e 0+e 1-e 2 else if o = 2 then e 0-e 1 else e 0-e 1+e 2)
  else if c = 2 then e o
  else if c = 3 then (if o = 0 then e 0+e 1 else e 0-e 1)
  else if c = 4 then 1 else -1

/-- The six matrices as a list: entry `16c+4o+d` is `wbMat c o d`. -/
def wbMatList : List ℤ := (List.range 96).map fun i => wbMat (i/16) (i%16/4) (i%4)

/-- The weight of a letter of site `p` in the outer index `l2wbvOuterIdx`. -/
def wbOmega (k p : ℕ) : ℕ := if p < k then 3*12^p else 12^(p-k)

/-- Emit radix of site `p`: the pair bit on the window, the full label outside. -/
def wbReS (k W : ℕ) (opp : Bool) (t p : ℕ) : ℕ := if wbInWin k W opp t p then 2 else 4

/-- Key code multiplier of site `p`: the pair bit of an opposite window site is the high label bit. -/
def wbCmS (k W : ℕ) (opp : Bool) (t p : ℕ) : ℕ := (if wbInWin k W opp t p ∧ k ≤ p then 2 else 1)*4^p

/-- Yates output multiplier of site `p` (`0` on `J`). -/
def wbYm (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  if 4 ≤ wbCls k W opp t J p then 0 else wbPre (fun q => wbRout (wbCls k W opp t J q)) p

/-- Sign flag of site `p` (`1` on `J`). -/
def wbSg (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  if 4 ≤ wbCls k W opp t J p then 1 else 0

/-- The number of emitted words of `(opp, t)` (`2^{4k-W}`). -/
def wbE (k W : ℕ) (opp : Bool) (t : ℕ) : ℕ := wbPre (wbReS k W opp t) (2*k)

/-- The key code of emit index `u`. -/
def wbCode (k W : ℕ) (opp : Bool) (t u : ℕ) : ℕ := wbLin (2*k) (wbReS k W opp t) (wbCmS k W opp t) u

/-! ## The fill -/

/-- The window count of start `s`. -/
def wbWinCnt (k W : ℕ) (ρ : ℕ → Bool) (s : ℕ) : ℕ := ∑ j ∈ range W, if ρ ((s+j)%k) then 1 else 0

/-- The rare vector `ρ` (axis positions `< k`) has total count `≤ rem` and owner `t`: `t` is the
least start whose window count is `≤ rem·W/k`. -/
def wbOwnerOk (k W t rem : ℕ) (ρ : ℕ → Bool) : Bool :=
  decide ((∑ q ∈ range k, if ρ q then 1 else 0) ≤ rem) && decide (wbWinCnt k W ρ t ≤ rem*W/k) &&
    decide (∀ s < t, rem*W/k < wbWinCnt k W ρ s)

/-- The letter sum `Σ_p (lo_p+dig_r(j,p))·ω_p` of fill entry `j`. -/
def wbLsum (n : ℕ) (r lo ω : ℕ → ℕ) (j : ℕ) : ℕ := ∑ p ∈ range n, (lo p+wbDig r j p)*ω p

/-- Fill entry `j`: the letters `ℓ_p = lo_p+dig_r(j,p)`, rare letters `rl` at sites `off+q`, and the
read `R (wbLsum …)` if the owner check passes. -/
def wbFillG (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R : ℕ → ℤ) (j : ℕ) : ℤ :=
  if wbOwnerOk k W t rem (fun q => decide (lo (q+off)+wbDig r j (q+off) = rl)) then R (wbLsum n r lo ω j)
  else 0

/-- The emitted value of emit index `u` for rare set `J`. `R` reads the cyclic data by outer index. -/
def wbVal (k W : ℕ) (opp : Bool) (t rem : ℕ) (J : ℕ → Bool) (R : ℕ → ℤ) (u : ℕ) : ℤ :=
  let cls := wbCls k W opp t J
  wbSgnG (2*k) (wbReS k W opp t) (wbSg k W opp t J) u *
    wbYates (2*k) (fun p => wbRin (cls p)) (fun p => wbRout (cls p)) (fun p => wbMat (cls p))
      (wbFillG (2*k) k W t rem (if opp then k else 0) (if opp then 2 else 3) (fun p => wbRin (cls p))
        (fun p => wbLo (cls p)) (wbOmega k) R)
      (wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u)

/-! ## Visitors -/

/-- The coordinates of subset `g` of size `a` of `[0, S)` (the fixed-size visitor's order). -/
noncomputable def wbChCo (S a g : ℕ) : ℕ → ℕ :=
  if h : a ≤ S then (selectorSubsetSequence h g).coords else fun _ => 0

/-- Rare set `q` of size `j` of the window `[0, W)`, as a predicate on window indices. -/
noncomputable def wbJof (W j q : ℕ) (x : ℕ) : Bool :=
  decide (∃ i ∈ range j, wbChCo W j q i = x)

/-- The number of channel coordinates on the normal half `[0, M)`. -/
def wbCntN (M nA : ℕ) (co : ℕ → ℕ) : ℕ := ((range nA).filter fun i => co i < M).card

/-- The channel mask `Σ 2^{co i}`. -/
def wbChMask (nA : ℕ) (co : ℕ → ℕ) : ℕ := ∑ i ∈ range nA, 2^co i

/-- The opposite axis of a channel with `nN` normal and `nO` opposite sites (`selectorLowCyclicChannelAxis`). -/
def wbOpp (side : Bool) (nN nO : ℕ) : Bool := if side then decide (nO < nN) else decide (nN < nO)

/-- The budget of a channel (`l2wbvoRem`). -/
def wbRemOf (M nN nO : ℕ) : ℕ := M/2-max nN nO

/-- The opposite axis of the channel with coordinates `co`. -/
def wbChOpp (M : ℕ) (side : Bool) (nA : ℕ) (co : ℕ → ℕ) : Bool :=
  wbOpp side (wbCntN M nA co) (nA-wbCntN M nA co)

/-- The budget of the channel with coordinates `co`. -/
def wbChRem (M nA : ℕ) (co : ℕ → ℕ) : ℕ := wbRemOf M (wbCntN M nA co) (nA-wbCntN M nA co)

/-! ## Sizes and lines -/

/-- `2^{4k-W}` as in the Yates line. -/
def wbQ (k W : ℕ) : ℕ := 4^(2*k)/2^W

/-- The ball `Σ_{j ≤ cap} C(W, j)`. -/
def wbBall (W cap : ℕ) : ℕ := l2wcPre W (cap+1)

/-- The Yates line in the naturals (`l2wbvYatesLine`). -/
def wbLine (M k W cut : ℕ) : ℕ :=
  k*2*(wbQ k W+1)*(∑ a ∈ range cut, (2*M).choose a*wbBall W ((M-a)/2*W/k))*cut*(2*k+1)

/-- Arena of one rare set: site table (`32·2k`), digits (`2k`), fill and Yates arrays. -/
def wbArD (k : ℕ) : ℕ := 70*k+8+(2*k+1)*16^k

/-- Arena of one `(t, deg)`: rare-set coordinates and flags, then `wbArD`. -/
def wbArC (k W : ℕ) : ℕ := 2*W+4+wbArD k

/-- Arena of the channel visitor: channel coordinates, then `wbArC`. -/
def wbArA (M k W : ℕ) : ℕ := 2*M+4+wbArC k W

/-- The words of the context record (at `cx`, the matrices follow at `cx+32`). -/
def wbCxList (M k W cut sh u0 : ℕ) (side : Bool) (rb tbl a : ℕ) : List ℤ :=
  [(M : ℤ),(k : ℤ),(W : ℤ),(cut : ℤ),(sh : ℤ),(u0 : ℤ),(if side then 1 else 0),(rb : ℤ),(tbl : ℤ),
    (a : ℤ),((4^(2*k) : ℕ) : ℤ),((2^W : ℕ) : ℤ),((4^M : ℕ) : ℤ),((M/2 : ℕ) : ℤ),((2*M : ℕ) : ℤ)]

/-! ## Sites of the window types -/

/-- The site number of `i : Fin k ⊕ Fin k` (`inl q ↦ q`, `inr q ↦ k+q`). -/
def wbSiteP {k : ℕ} : Fin k ⊕ Fin k → ℕ := Sum.elim (fun q => q.val) (fun q => k+q.val)

/-- The emit index of a key `κ`: the pair bit on the window, the label code `b₁+2b₂` outside. -/
def wbEmitIdx (k W : ℕ) (opp : Bool) (t : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) : ℕ :=
  ∑ i : Fin (k+k), (if wbInWin k W opp t i.val then
      (if lowWindowMixedPair κ (finSumFinEquiv.symm i) then 1 else 0)
    else (if (κ (finSumFinEquiv.symm i)).1 then 1 else 0)+(if (κ (finSumFinEquiv.symm i)).2 then 2 else 0))*
    wbPre (wbReS k W opp t) i.val

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the native parts of `frontierL2WBVO_tables`

```
v5 := call pre [lay, rb, w, rank₀, e] ; v6 := call all [v5] ; return v4
```
The levels below are nested procedures; each `…_of` part builds a level from the one below it.
Frames are lower-only where a procedure scribbles: a level with arena `a` promises the cells below
`a` (minus the table cells it writes) and the cells from `a+arena` on.

| part | frame | content | size |
|---|---|---|---|
| `frontierL2WBVO_pre` (A1) | `[lay, rb, w, rank₀, e] ↦ cx` | constants, header at `e`, `itab`, context record `cx`, matrices | M–L |
| `frontierL2WBVO_all_of` (A2) | `[cx]` | graded channel visitor, calls `ch` with rank `g·sh+u0` | M |
| `frontierL2WBVO_ch_of` (B) | `[cx, co, nA, rank, a]` | mask, axis, budget of a channel; loops `t < k`, `deg < cut` | M |
| `frontierL2WBVO_TD_of` (C) | `[k, W, of, t, rem, mt, rbase, mul, b00, stride, a]` | cap, graded rare-set visitor, flags, calls `J` | M |
| `frontierL2WBVO_J_of` (Dg) | `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]` | sites, fill, Yates, emit | M |
| `frontierL2WBVO_sites` (D0) | `[k, W, of, t, jf, mt, st]` | the site table (`WBSiteTabAt`) | S–M |
| `frontierL2WBVO_fill` (D1) | `[st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out]` | odometer, owner check, root read | M–L |
| `frontierL2WBVO_yates` (D2) | `[st, n, inB] ↦ out` | generic mixed-radix Yates, stages laid out in a row | M–L |
| `frontierL2WBVO_emit` (D3) | `[st, n, Y, b0, stride, dg]` | odometer over the emit digits, signed writes | M |

The site table at `st` has stride `16`: `[r, s, e, lo, ω, cm, ym, sg, mp]` (input, output and emit
radix, letter offset, outer index weight, key code multiplier, Yates output multiplier, sign flag,
matrix pointer). The matrices (`wbMatList`, 96 words) sit at `mt = cx+32`.

Per rare set (Dg), arena `a`: site table `[a, a+32k)`, digits `[a+32k, a+34k)`, fill at `a+34k`,
the Yates arrays after it (`wbYSpan`), all within `wbArD k`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Memory formats -/

/-- The 96 matrix words at `mt`. -/
def WBMatAt (mem : ℕ → ℤ) (live : Set ℤ) (mt : ℕ) : Prop :=
  ∀ i < 96, mem (mt+i) = wbMatList.getD i 0 ∧ ((mt+i : ℕ) : ℤ) ∈ live

/-- The site table of `(k, W, opp, t, J)` at `st` (stride 16, words `0..8` of each site). -/
def WBSiteTabAt (mem : ℕ → ℤ) (live : Set ℤ) (st k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool)
    (mt : ℕ) : Prop :=
  ∀ p < 2*k, (∀ i < 9, ((st+16*p+i : ℕ) : ℤ) ∈ live) ∧
    mem (st+16*p) = (wbRin (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+1) = (wbRout (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+2) = (wbReS k W opp t p : ℤ) ∧
    mem (st+16*p+3) = (wbLo (wbCls k W opp t J p) : ℤ) ∧
    mem (st+16*p+4) = (wbOmega k p : ℤ) ∧
    mem (st+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
    mem (st+16*p+6) = (wbYm k W opp t J p : ℤ) ∧
    mem (st+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
    mem (st+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ)

/-- The word need of the lower parts for data bounded by `Bd`. -/
def wbWord (k Bd : ℕ) : ℕ := 16^(k+1)*(Bd+1)+2^17*(k+1)

/-- The table cell of `(rank, t, code, deg, c)`. -/
def wbCell (tbl k cut W rank t code deg c : ℕ) : ℕ :=
  tbl+l2wbvoIdx k (4^(2*k)) cut (2^W) rank t code deg+c

/-! ## D0: the site table -/

/-- (D0) `[k, W, of, t, jf, mt, st]`: the site table of the flags `J` at `jf`. -/
structure WBSites where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (k W t jf mt st : ℕ) (opp : Bool)
      (J : ℕ → Bool),
    1 ≤ k → W ≤ k → t < k →
    (∀ j < W, mem (jf+j) = if J j then 1 else 0) → oracleLightDenseSpan live jf W → jf+W ≤ st →
    st+32*k ≤ lim.space → mt+96 ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((16^(k+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(jf : ℤ),(mt : ℤ),(st : ℤ)]
      mem live (C*(k+1)) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < st ∨ st+32*k ≤ z) → μ' z = mem z) ∧ WBSiteTabAt μ' live' st k W opp t J mt

/-! ## D1: the fill -/

/-- (D1) `[st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out]`: the dense fill
`wbFillG` at `out` (digits scratch at `dg`). The site table provides `r`, `lo`, `ω`. -/
structure WBFill where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (st n k W t rem cap off rl rbase mul dg out Bd : ℕ) (r lo ω : ℕ → ℕ),
    (∀ p < n, mem (st+16*p) = r p ∧ mem (st+16*p+3) = lo p ∧ mem (st+16*p+4) = ω p ∧
      ((st+16*p : ℕ) : ℤ) ∈ live ∧ ((st+16*p+3 : ℕ) : ℤ) ∈ live ∧ ((st+16*p+4 : ℕ) : ℤ) ∈ live ∧
      1 ≤ r p ∧ r p ≤ 4) →
    1 ≤ mul → (∀ p < n, lo p ≤ 4) →
    1 ≤ k → W ≤ k → t < k → off+k ≤ n → rem ≤ k → cap = rem*W/k →
    (∀ j < wbPre r n, ((rbase+wbLsum n r lo ω j*mul : ℕ) : ℤ) ∈ live ∧
      rbase+wbLsum n r lo ω j*mul < dg ∧ |mem (rbase+wbLsum n r lo ω j*mul)| ≤ Bd) →
    st+16*n ≤ dg → dg+n ≤ out → out+wbPre r n ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((Bd+rl+2^16*(n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(k : ℤ),(W : ℤ),(t : ℤ),(rem : ℤ),(cap : ℤ),(off : ℤ),
        (rl : ℤ),(rbase : ℤ),(mul : ℤ),(dg : ℤ),(out : ℤ)]
      mem live (C*((wbPre r n+1)*(n+1)*(W+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < dg ∨ out+wbPre r n ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' out (wbPre r n) ∧
        ∀ j < wbPre r n, μ' (out+j) = wbFillG n k W t rem off rl r lo ω (fun L => mem (rbase+L*mul)) j

/-! ## D2: the Yates transform -/

/-- (D2) `[st, n, inB] ↦ out`: the mixed-radix Yates transform of the array at `inB` (radices `r`
in, `s` out, matrices at `mp p`, all from the site table). Stage `m` is written right after stage
`m-1`; the result is at `out = inB+wbYOut`. -/
structure WBYates where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (st n inB B : ℕ) (r s mp : ℕ → ℕ)
      (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ),
    (∀ p < n, mem (st+16*p) = r p ∧ mem (st+16*p+1) = s p ∧ mem (st+16*p+8) = mp p ∧
      ((st+16*p : ℕ) : ℤ) ∈ live ∧ ((st+16*p+1 : ℕ) : ℤ) ∈ live ∧ ((st+16*p+8 : ℕ) : ℤ) ∈ live ∧
      1 ≤ r p ∧ r p ≤ 4 ∧ 1 ≤ s p ∧ s p ≤ 4) →
    (∀ p < n, mp p+16 ≤ inB ∧ ∀ o < s p, ∀ c < r p, mem (mp p+4*o+c) = A p o c ∧
      ((mp p+4*o+c : ℕ) : ℤ) ∈ live ∧ |A p o c| ≤ 1) →
    (∀ j < wbPre r n, mem (inB+j) = X j ∧ |X j| ≤ B) → oracleLightDenseSpan live inB (wbPre r n) →
    st+16*n ≤ inB → inB+wbYSpan n r s ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((4^n*B+64 : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(inB : ℤ)] mem live (C*(wbYCost n r s+(n+1)^2))
      fun ret μ' live' => ret = ((inB+wbYOut n r s : ℕ) : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < inB+wbPre r n ∨ inB+wbYSpan n r s ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' (inB+wbYOut n r s) (wbPre s n) ∧
        ∀ i < wbPre s n, μ' (inB+wbYOut n r s+i) = wbYates n r s A X i

/-! ## D3: the emit -/

/-- (D3) `[st, n, Y, b0, stride, dg]`: for every emit index `u` (radices `e`), write
`wbSgnG … u · Y[wbLin … ym u]` at `b0+stride·wbLin … cm u` (digits scratch at `dg`). -/
structure WBEmit where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (st n Y b0 stride dg : ℕ)
      (e cm ym sg : ℕ → ℕ),
    (∀ p < n, mem (st+16*p+2) = e p ∧ mem (st+16*p+5) = cm p ∧ mem (st+16*p+6) = ym p ∧
      mem (st+16*p+7) = sg p ∧ (∀ i < 8, 2 ≤ i → ((st+16*p+i : ℕ) : ℤ) ∈ live) ∧
      1 ≤ e p ∧ e p ≤ 4) →
    (∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) → 1 ≤ stride →
    (∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u') →
    (∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ live ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word) →
    st+16*n ≤ dg → dg+n ≤ lim.space →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → ((2^16*(n+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(st : ℤ),(n : ℤ),(Y : ℤ),(b0 : ℤ),(stride : ℤ),(dg : ℤ)] mem live
      (C*((wbPre e n+1)*(n+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → μ' z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ live' ∧
          μ' (b0+stride*wbLin n e cm u) = wbSgnG n e sg u*mem (Y+wbLin n e ym u)

/-! ## Dg: one rare set -/

/-- (Dg) `[k, W, of, t, rem, cap, jf, mt, rbase, mul, b0, stride, a]`: the emitted values of the
rare set `J` (flags at `jf`) at `b0+stride·code`. The data is `L ↦ mem (rbase+L·mul)`. -/
structure WBJ where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (k W t rem cap jf mt rbase mul b0 stride a Bd : ℕ) (opp : Bool) (J : ℕ → Bool),
    1 ≤ k → 5*W ≤ k → t < k → rem ≤ k → cap = rem*W/k →
    (∀ j < W, mem (jf+j) = if J j then 1 else 0) → oracleLightDenseSpan live jf W →
    WBMatAt mem live mt →
    1 ≤ mul → (∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a) →
    1 ≤ stride → (∀ code < 4^(2*k), b0+stride*code < a) → jf+W ≤ a → mt+96 ≤ a →
    a+wbArD k ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(rem : ℤ),(cap : ℤ),
        (jf : ℤ),(mt : ℤ),(rbase : ℤ),(mul : ℤ),(b0 : ℤ),(stride : ℤ),(a : ℤ)]
      mem live (C*((wbQ k W+1)*(2*k+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < a ∧ ∀ code < 4^(2*k), z ≠ b0+stride*code) ∨ a+wbArD k ≤ z) → μ' z = mem z) ∧
        ∀ u < wbE k W opp t, ((b0+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ live' ∧
          μ' (b0+stride*wbCode k W opp t u) = wbVal k W opp t rem J (fun L => mem (rbase+L*mul)) u

/-! ## C: one `(t, deg)` -/

/-- (C) `[k, W, of, t, rem, mt, rbase, mul, b00, stride, a]`: every rare set `J` of size
`j ≤ rem·W/k` (graded, the visitor's order; number `c = pre W j+q`), emitted at
`b00+c+stride·code`. -/
structure WBTD where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (k W t rem mt rbase mul b00 stride a Bd : ℕ) (opp : Bool),
    1 ≤ k → 5*W ≤ k → t < k → rem ≤ k → WBMatAt mem live mt →
    1 ≤ mul → (∀ L < 12^k, ((rbase+L*mul : ℕ) : ℤ) ∈ live ∧ |mem (rbase+L*mul)| ≤ Bd ∧ rbase+L*mul < a) →
    2^W ≤ stride → (∀ code < 4^(2*k), ∀ c < 2^W, b00+c+stride*code < a) → mt+96 ≤ a →
    (∀ code < 4^(2*k), ∀ c < 2^W, ∀ i < 96, mt+i ≠ b00+c+stride*code) →
    (∀ L < 12^k, ∀ code < 4^(2*k), ∀ c < 2^W, rbase+L*mul ≠ b00+c+stride*code) →
    a+wbArC k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(k : ℤ),(W : ℤ),(if opp then 1 else 0),(t : ℤ),(rem : ℤ),(mt : ℤ),
        (rbase : ℤ),(mul : ℤ),(b00 : ℤ),(stride : ℤ),(a : ℤ)]
      mem live (C*(wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1))) fun _ μ' live' => live ⊆ live' ∧
        (∀ z, ((z < a ∧ ∀ code < 4^(2*k), ∀ c < 2^W, z ≠ b00+c+stride*code) ∨ a+wbArC k W ≤ z) →
          μ' z = mem z) ∧
        ∀ j ≤ rem*W/k, ∀ q < W.choose j, ∀ u < wbE k W opp t,
          ((b00+(l2wcPre W j+q)+stride*wbCode k W opp t u : ℕ) : ℤ) ∈ live' ∧
          μ' (b00+(l2wcPre W j+q)+stride*wbCode k W opp t u) =
            wbVal k W opp t rem (wbJof W j q) (fun L => mem (rbase+L*mul)) u

/-! ## B: one channel -/

/-- The block of the table of one rank. -/
def wbBlk (k cut W : ℕ) : ℕ := k*4^(2*k)*cut*2^W

/-- (B) `[cx, co, nA, rank, a]`: the channel with the `nA` coordinates at `co` (sites `< 2M`, the
graded site order): mask, axis and budget, then every `t < k`, `deg < cut`. The table cells of
`rank` lie in `[tbl+rank·blk, tbl+(rank+1)·blk)`. -/
structure WBCh where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (cx co nA rank a M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool) (cof : ℕ → ℕ),
    Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) → oracleLightDenseSpan live cx 15 →
    WBMatAt mem live (cx+32) →
    1 ≤ M → M+1 ≤ k → 5*W ≤ k → 1 ≤ cut → cut ≤ 2*M+1 →
    (∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd) →
    rb+1+12^k*4^M*(2*M+1) ≤ cx → cx+128 ≤ tbl → tbl+(rank+1)*wbBlk k cut W ≤ co →
    nA ≤ 2*M → wbChMask nA cof < 4^M → co+nA ≤ a →
    (∀ i < nA, mem (co+i) = cof i ∧ cof i < 2*M ∧ ((co+i : ℕ) : ℤ) ∈ live) →
    a+wbArC k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(cx : ℤ),(co : ℤ),(nA : ℤ),(rank : ℤ),(a : ℤ)] mem live
      (C*(k*cut*wbBall W (wbChRem M nA cof*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < tbl+rank*wbBlk k cut W ∨ (tbl+(rank+1)*wbBlk k cut W ≤ z ∧ z < a) ∨
          a+wbArC k W ≤ z) → μ' z = mem z) ∧
        ∀ t < k, ∀ deg < cut, ∀ j ≤ wbChRem M nA cof*W/k, ∀ q < W.choose j,
          ∀ u < wbE k W (wbChOpp M side nA cof) t,
            ((wbCell tbl k cut W rank t (wbCode k W (wbChOpp M side nA cof) t u) deg (l2wcPre W j+q) : ℕ) : ℤ)
              ∈ live' ∧
            μ' (wbCell tbl k cut W rank t (wbCode k W (wbChOpp M side nA cof) t u) deg (l2wcPre W j+q)) =
              wbVal k W (wbChOpp M side nA cof) t (wbChRem M nA cof) (wbJof W j q)
                (fun L => mem (rb+1+((L*4^M+wbChMask nA cof)*(2*M+1)+deg))) u

/-! ## A2: all channels -/

/-- (A2) `[cx]`: every channel `g < C(2M, a')` of size `a' < cut` (the visitor's order), with rank
`(pre a'+g)·sh+u0`. Coordinates at the arena start `aA`. -/
structure WBAll where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
      (cx M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool),
    Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) → oracleLightDenseSpan live cx 15 →
    WBMatAt mem live (cx+32) →
    1 ≤ M → M+1 ≤ k → 5*W ≤ k → 1 ≤ cut → cut ≤ 2*M+1 → u0 < sh →
    (∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd) →
    rb+1+12^k*4^M*(2*M+1) ≤ cx → cx+128 ≤ tbl → tbl+l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA →
    aA+wbArA M k W ≤ lim.space → d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word →
    ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(cx : ℤ)] mem live (C*(wbLine M k W cut+1))
      fun _ μ' live' => live ⊆ live' ∧
        (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → μ' z = mem z) ∧
        ∀ a' < cut, ∀ g < (2*M).choose a', ∀ t < k, ∀ deg < cut,
          ∀ j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k, ∀ q < W.choose j,
          ∀ u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t,
            ((wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
                (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ live' ∧
            μ' (wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
                (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q)) =
              wbVal k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t (wbChRem M a' (wbChCo (2*M) a' g))
                (wbJof W j q)
                (fun L => mem (rb+1+((L*4^M+wbChMask a' (wbChCo (2*M) a' g))*(2*M+1)+deg))) u

/-! ## A1: the prelude -/

/-- (A1) `[lay, rb, w, rank₀, e] ↦ cx`: reads `M = sites/2`, `k`, `W`, `cut`, `sh`, `copies` (B1
header), computes `u0 = rank₀ % sh` and the side, writes the header `[f, tbl, itab, k, 4^{2k},
cut, 2^W]` at `e`, the inner sizes at `itab = e+7`, the context record at `cx = itab+M/2+1` and
the matrices at `cx+32`. Then `tbl = cx+128`, the arena `aA = tbl+copies·blk` and `f = aA+wbArA`. -/
structure WBPre (ps : PlanStage) where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  scratch : List ℕ → ℕ
  scratch_poly : ∃ s k : ℕ, ∀ pars, scratch pars ≤ polyBound s k pars
  word : List ℕ → ℕ
  word_poly : ∃ s k : ℕ, ∀ pars, word pars ≤ polyBound s k pars
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
      (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
      (rb e rank₀ : ℕ) (w : ℤ),
    L2LaidAt ps lim x hp source plan gh mem live gh.lay → gh.lay+11 ≤ e →
    rank₀ < l2Copies x hp plan → 0 < outer x hp →
    d+depth ≤ lim.depth → e+scratch (foldedScratchOracleTask.pars x) ≤ lim.space →
    (lim.space : ℤ) ≤ lim.word → (word (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
    IMeets lim P (base+entry) d [(gh.lay : ℤ),(rb : ℤ),w,(rank₀ : ℤ),(e : ℤ)] mem live
      (C*((outer x hp+1)^3+l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))))
      fun ret μ' live' => ∃ cx tbl aA : ℕ, ret = (cx : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ z) → μ' z = mem z) ∧
        Seg μ' e [((aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) : ℕ) : ℤ),(tbl : ℤ),((e+7 : ℕ) : ℤ),
          (outer x hp : ℤ),((4^(2*outer x hp) : ℕ) : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
          ((2^l2Win x hp : ℕ) : ℤ)] ∧
        oracleLightDenseSpan live' e 7 ∧ oracleLightDenseSpan live' (e+7) (mid x hp/2+1) ∧
        (∀ rem ≤ mid x hp/2, μ' (e+7+rem) = (l2wbvInner x hp rem : ℤ)) ∧
        cx = e+7+(mid x hp/2+1) ∧
        Seg μ' cx (wbCxList (mid x hp) (outer x hp) (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp))
          (plan.shiftsL.length*plan.shiftsR.length) (rank₀%(plan.shiftsL.length*plan.shiftsR.length))
          (decide (w = 1)) rb tbl aA) ∧
        oracleLightDenseSpan live' cx 15 ∧ WBMatAt μ' live' (cx+32) ∧ tbl = cx+128 ∧
        aA = tbl+l2Copies x hp plan*wbBlk (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp) ∧
        aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ e+scratch (foldedScratchOracleTask.pars x)

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (D0, native S–M) -/
def frontierL2WBVO_sites.stmt (_ : Nonempty WBSites) :
    Prop := True

set_option linter.unusedVariables false in
/-- (D1, native M–L) -/
def frontierL2WBVO_fill.stmt (_ : Nonempty WBFill) :
    Prop := True

set_option linter.unusedVariables false in
/-- (D2, native M–L) -/
def frontierL2WBVO_yates.stmt (_ : Nonempty WBYates) :
    Prop := True

set_option linter.unusedVariables false in
/-- (D3, native M) -/
def frontierL2WBVO_emit.stmt (_ : Nonempty WBEmit) :
    Prop := True

set_option linter.unusedVariables false in
/-- (Dg, native M) One rare set from the four procedures and `wbm_costD`, `wbm_siteFacts`. -/
def frontierL2WBVO_J_of.stmt (D0 : WBSites) (D1 : WBFill) (D2 : WBYates) (D3 : WBEmit) (_ : Nonempty WBJ) :
    Prop := True

set_option linter.unusedVariables false in
/-- (C, native M) One `(t, deg)`: the graded rare-set visitor (`selectorSubset*` bodies, as in
`l2wc_chan_imeets`), the flags, one `J` call per rare set. -/
def frontierL2WBVO_TD_of.stmt (Dj : WBJ) (_ : Nonempty WBTD) :
    Prop := True

set_option linter.unusedVariables false in
/-- (B, native M) One channel: mask and counts, then the `(t, deg)` loops. -/
def frontierL2WBVO_ch_of.stmt (Ct : WBTD) (_ : Nonempty WBCh) :
    Prop := True

set_option linter.unusedVariables false in
/-- (A2, native M) The graded channel visitor (`l2wcTablesBody`/`l2wcChanBody` shape), uses
`wbm_rem_le` for the clock. -/
def frontierL2WBVO_all_of.stmt (B : WBCh) (_ : Nonempty WBAll) :
    Prop := True

set_option linter.unusedVariables false in
/-- (A1, native M–L) The prelude. -/
def frontierL2WBVO_pre.stmt (ps : PlanStage) (_ : Nonempty (WBPre ps)) :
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
# L2 writer, outer tables: the math parts

Pure facts used by the glue `frontierL2WBVO_tables_of_parts` and by the native parts.

| part | content | size |
|---|---|---|
| `wbm_params` | `1 ≤ M`, `M+1 ≤ k`, `5W ≤ k`, `1 ≤ cut ≤ 2M+1` for `0 < k` | S |
| `wbm_line` | `wbLine = l2wbvYatesLine` | **proved** |
| `wbm_line_ge` | the prelude clock fits in the Yates line | S |
| `wbm_rem_le` | a channel's budget is `≤ (M-a)/2` | **proved** |
| `wbm_decompC` | `c < ball ↦ (j, q)` | **proved** |
| `wbm_mat_abs`, `wbm_matList` | the matrices | S |
| `wbm_siteFacts` | the site radices, the letter sum, the key codes, the Yates index | M |
| `wbm_costD` | the clock and arena of one rare set | M |
| `wbm_yatesBound` | `|Yates| ≤ Πr·B` | S |
| `wbm_rootsBound` | every word of a roots table is a channel-root coefficient | M |
| `wbm_channel` | the channel of rank `(pre a'+g)·sh+u`: mask, axis, budget (cf. `l2wc_codeOf_eq`) | M |
| `wbm_coord` | the rare set of coordinate `pre W j+q` (`selectorSubsetPackedRoute_mem_coords`) | M |
| `wbm_anchorBits` | an anchor has its non-pair bits false on the window | S |
| `wbm_anchor` | the emit index of an anchor: in range, key code | M |
| `wbm_contr` | `wbVal` at the anchor's emit index is the signed contraction | L |
| `wbm_wordPoly` | `wbWord k (polyBound s k')` is polynomial | S |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

noncomputable section

/-! ## Parameters and lines -/

set_option linter.unusedVariables false in
/-- (S) The parameter relations. -/
def wbm_params.stmt (x : OracleInst) (hp : 0 < x.p) (hk : 0 < outer x hp) (_ :
    1 ≤ mid x hp ∧ mid x hp+1 ≤ outer x hp ∧ 5*l2Win x hp ≤ outer x hp ∧
      1 ≤ selectorLowFullFoldCutoff (mid x hp) ∧ selectorLowFullFoldCutoff (mid x hp) ≤ 2*mid x hp+1) :
    Prop := True

theorem wbm_ball_eq (W cap : ℕ) : wbBall W cap = binaryBallVolume W cap := by
  rw [binaryBallVolume_eq_sum_choose]; rfl

/-- The Yates line in the naturals. -/
theorem wbm_line (x : OracleInst) (hp : 0 < x.p) :
    wbLine (mid x hp) (outer x hp) (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp)) =
      l2wbvYatesLine x hp := by
  unfold wbLine l2wbvYatesLine wbQ
  simp only [wbm_ball_eq]

set_option linter.unusedVariables false in
/-- (S) The prelude clock fits in the Yates line. -/
def wbm_line_ge.stmt {M k W cut : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hc : 1 ≤ cut) (_ :
    (k+1)^3+l2wcPre (2*M) cut ≤ 2*wbLine M k W cut) :
    Prop := True

/-- The budget of a channel of size `nA`. -/
theorem wbm_rem_le (M nA : ℕ) (co : ℕ → ℕ) : wbChRem M nA co ≤ (M-nA)/2 := by
  unfold wbChRem wbRemOf
  have : wbCntN M nA co ≤ nA := by
    unfold wbCntN
    exact (Finset.card_filter_le _ _).trans (by simp)
  have h := Nat.le_max_left (wbCntN M nA co) (nA-wbCntN M nA co)
  have h' := Nat.le_max_right (wbCntN M nA co) (nA-wbCntN M nA co)
  omega

/-- A rare-set number below the ball is `pre W j+q`. -/
theorem wbm_decompC {W cap c : ℕ} (hc : c < wbBall W cap) :
    ∃ j ≤ cap, ∃ q < W.choose j, c = l2wcPre W j+q := by
  unfold wbBall at hc
  have key : ∀ m g, g < l2wcPre W m → ∃ j < m, ∃ q < W.choose j, g = l2wcPre W j+q := by
    intro m
    induction m with
    | zero => intro g hg; simp [l2wcPre] at hg
    | succ m ih =>
      intro g hg
      have e : l2wcPre W (m+1) = l2wcPre W m+W.choose m := by
        unfold l2wcPre; rw [Finset.sum_range_succ]
      by_cases h : g < l2wcPre W m
      · obtain ⟨j,hj,q,hq,rfl⟩ := ih g h
        exact ⟨j,by omega,q,hq,rfl⟩
      · exact ⟨m,by omega,g-l2wcPre W m,by omega,by omega⟩
  obtain ⟨j,hj,q,hq,rfl⟩ := key (cap+1) c hc
  exact ⟨j,by omega,q,hq,rfl⟩

/-! ## The matrices and the sites -/

set_option linter.unusedVariables false in
/-- (S) The matrix entries are `0`, `±1`. -/
def wbm_mat_abs.stmt (c o d : ℕ) (_ : |wbMat c o d| ≤ 1) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) The matrix list. -/
def wbm_matList.stmt (c o d : ℕ) (hc : c < 6) (ho : o < 4) (hd : d < 4) (_ :
    wbMatList.getD (16*c+4*o+d) 0 = wbMat c o d) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The facts of the site table of `(k, W, opp, t, J)`. -/
def wbm_siteFacts.stmt {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool) (hk : 1 ≤ k) (hW : W ≤ k)
    (ht : t < k) (_ :
    (∀ p < 2*k, wbCls k W opp t J p < 6 ∧ 1 ≤ wbRin (wbCls k W opp t J p) ∧ wbRin (wbCls k W opp t J p) ≤ 4 ∧
      1 ≤ wbRout (wbCls k W opp t J p) ∧ wbRout (wbCls k W opp t J p) ≤ 4 ∧
      1 ≤ wbReS k W opp t p ∧ wbReS k W opp t p ≤ 4) ∧
    (∀ j < wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k),
      wbLsum (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbLo (wbCls k W opp t J p)) (wbOmega k) j <
        12^k) ∧
    (∀ u < wbE k W opp t, wbCode k W opp t u < 4^(2*k)) ∧
    (∀ u < wbE k W opp t, ∀ u' < wbE k W opp t, wbCode k W opp t u = wbCode k W opp t u' → u = u') ∧
    (∀ u < wbE k W opp t, wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u <
      wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k)) ∧
    wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 12^k) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The clock and the arena of one rare set (`12^k·(W+1)·2^W ≤ 16^k` for `5W ≤ k`). -/
def wbm_costD.stmt {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool) (hk : 1 ≤ k) (hW : 5*W ≤ k)
    (ht : t < k) (_ :
    (wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(2*k+1)*(W+1) ≤ 2*(wbQ k W+1)*(2*k+1) ∧
    wbYCost (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbRout (wbCls k W opp t J p))+(2*k+1)^2 ≤
      8*(wbQ k W+1)*(2*k+1) ∧
    wbE k W opp t = wbQ k W ∧
    34*k+wbYSpan (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbRout (wbCls k W opp t J p)) ≤
      wbArD k) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) The Yates transform of a bounded array. -/
def wbm_yatesBound.stmt (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) (B : ℕ)
    (hA : ∀ p o d, |A p o d| ≤ 1) (hX : ∀ j < wbPre r n, |X j| ≤ B) (i : ℕ) (_ :
    |wbYates n r s A X i| ≤ (wbPre r n*B : ℕ)) :
    Prop := True

/-! ## The roots and the channels -/

set_option linter.unusedVariables false in
/-- (M) Every word of a roots table is a channel-root coefficient (`l2wbvOuterIdx` and
`l2wbvChMask` are onto `12^k` and `4^M`). -/
def wbm_rootsBound.stmt {x : OracleInst} {hp : 0 < x.p} {side : Bool}
    {raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ} {mem : ℕ → ℤ} {live : Set ℤ} {rb f : ℕ} {Bd : ℤ}
    (h : L2WBVRootsAt x hp side raw mem live rb f)
    (hb : ∀ (ch : Finset (LowRunSite (mid x hp))) (o : LowRunOuterLetters (outer x hp)) (deg : ℕ),
      |(lowRunChannelRoot side raw ch o).coeff deg| ≤ Bd) (_ :
    ∀ i < 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1), ((rb+1+i : ℕ) : ℤ) ∈ live ∧ |mem (rb+1+i)| ≤ Bd) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The channel of rank `(pre a'+g)·sh+u`: its mask, axis and budget from the visitor's
coordinates (graded site order: `inl j ↦ j`, `inr j ↦ M+j`). Cf. `l2wc_codeOf_eq`. -/
def wbm_channel.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    {a' g u : ℕ} (ha : a' < selectorLowFullFoldCutoff (mid x hp)) (hg : g < (2*mid x hp).choose a')
    (hu : u < plan.shiftsL.length*plan.shiftsR.length) (_ :
    l2wbvChMask (l2wbvoChan x hp plan ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u)) =
      wbChMask a' (wbChCo (2*mid x hp) a' g) ∧
    l2wbvoOpp x hp plan side ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g) ∧
    l2wbvoRem x hp plan side ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)) :
    Prop := True

/-! ## The rare sets and the anchors -/

set_option linter.unusedVariables false in
/-- (M) The rare set of coordinate `pre W j+q`: the window sites whose window index is a visitor
coordinate. -/
def wbm_coord.stmt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) [NeZero (outer x hp)]
    (hW : l2Win x hp ≤ outer x hp) (G : L2WGroup (mid x hp) (outer x hp)) (hs : G.start < outer x hp)
    {j q : ℕ} (hj : j ≤ l2wCapOf x hp G.rem) (hq : q < (l2Win x hp).choose j)
    (hc : l2wcPre (l2Win x hp) j+q < l2wInner x hp hW G) (i : Fin (outer x hp) ⊕ Fin (outer x hp)) (_ :
    i ∈ (l2wCoord x hp hW G ⟨_,hc⟩).val.map (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) ∧
        wbJof (l2Win x hp) j q (wbJx (outer x hp) G.start (wbSiteP i)) = true) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) An anchor has its non-pair bits false on the window. -/
def wbm_anchorBits.stmt {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside]
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (h : κ = lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside κ)) (q : Fin k) (_ :
    (inside (.inl q) → (κ (.inl q)).2 = false) ∧ (inside (.inr q) → (κ (.inr q)).1 = false)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The emit index of an anchor is in range and has the anchor's key code. -/
def wbm_anchor.stmt {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) (_ :
    wbEmitIdx k W opp t.val κ < wbE k W opp t.val ∧
      wbCode k W opp t.val (wbEmitIdx k W opp t.val κ) = l2wKeyCode κ) :
    Prop := True

set_option linter.unusedVariables false in
/-- (L) The emitted value at an anchor's emit index is the signed contraction. -/
def wbm_contr.stmt {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k) (rem : ℕ)
    (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧ Jf (wbJx k t.val (wbSiteP i)) = true)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (data : LowRunOuterLetters k → ℤ[X]) (deg : ℕ) (R : ℕ → ℤ)
    (hR : ∀ o, R (l2wbvOuterIdx o) = (data o).coeff deg) (_ :
    wbVal k W opp t.val rem Jf R (wbEmitIdx k W opp t.val κ) =
      l2wbvoSgn Jset κ*l2wbvoContr hW opp rem t data deg Jset κ) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S) The word need is polynomial. -/
def wbm_wordPoly.stmt (s k : ℕ) (_ : ∃ s' k' : ℕ, ∀ pars,
    wbWord (l2wbrOut pars) (polyBound s k pars) ≤ polyBound s' k' pars) :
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
# L2 writer, outer tables: the stored values

`wbTab_vals` turns the native values of the channel visitor into `l2wbvoVal`
(`frontierL2WBVO_value`, `wbm_contr`, `wbm_channel`, `wbm_coord`, `wbm_anchor`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The values -/

theorem wbTab_idx_lt {L A m B d D : ℕ} (hL : L < A) (hm : m < B) (hd : d < D) :
    (L*B+m)*D+d < A*B*D := by
  have h1 : L*B+m+1 ≤ A*B := by
    have := Nat.mul_le_mul_right B (show L+1 ≤ A from hL); rw [Nat.add_mul,one_mul] at this; omega
  have := Nat.mul_le_mul_right D h1; rw [Nat.add_mul,one_mul] at this; omega

theorem wbTab_mod {X sh u : ℕ} (hu : u < sh) : (X*sh+u)%sh = u := by
  rw [Nat.mul_comm,Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hu


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the composition

The entry body (frame `[lay, rb, w, rank₀, e]`):
```
v5 := call pre [lay, rb, w, rank₀, e] ; v6 := call all [v5] ; return e
```
`wbTab_vals` turns the native values of `all` into `l2wbvoVal` (`frontierL2WBVO_value`,
`wbm_contr`, `wbm_channel`, `wbm_coord`, `wbm_anchor`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The procedure -/

/-- The entry `[lay, rb, w, rank₀, e] ↦ e`. -/
def wbEntryBody (pA1 pA2 : ℕ) : Stmt :=
  .call pA1 [v 0, v 1, v 2, v 3, v 4] 5 ;;
  .call pA2 [v 5] 6 ;;
  .set 0 (v 4)

def wbTabLib {ps : PlanStage} (A1 : WBPre ps) (A2 : WBAll) (base : ℕ) : Program :=
  [wbEntryBody (base+1+A1.entry) (base+1+(A1.lib (base+1)).length+A2.entry)] ++ A1.lib (base+1) ++
    A2.lib (base+1+(A1.lib (base+1)).length)

theorem wbTabLib_installed {ps : PlanStage} (A1 : WBPre ps) (A2 : WBAll) {P : Program} {base : ℕ}
    (h : Installed P base (wbTabLib A1 A2 base)) :
    P[base+0]? = some (wbEntryBody (base+1+A1.entry) (base+1+(A1.lib (base+1)).length+A2.entry)) ∧
    Installed P (base+1) (A1.lib (base+1)) ∧
    Installed P (base+1+(A1.lib (base+1)).length) (A2.lib (base+1+(A1.lib (base+1)).length)) := by
  refine ⟨?_,?_,?_⟩
  · have := h 0 (by simp [wbTabLib])
    rw [this]; simp [wbTabLib]
  · intro i hi
    have := h (1+i) (by simp [wbTabLib]; omega)
    rw [← Nat.add_assoc] at this
    rw [this,wbTabLib,List.append_assoc,List.getElem?_append_right (by simp)]
    simp only [List.length_singleton,Nat.add_sub_cancel_left]
    rw [List.getElem?_append_left hi]
  · intro i hi
    have := h (1+(A1.lib (base+1)).length+i) (by simp [wbTabLib]; omega)
    rw [show base+(1+(A1.lib (base+1)).length+i) = base+1+(A1.lib (base+1)).length+i by omega] at this
    rw [this,wbTabLib,List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append,List.length_singleton]
    congr 1
    omega

theorem wbTab_poly_add {f g : List ℕ → ℕ} (hf : ∃ s k : ℕ, ∀ pars, f pars ≤ polyBound s k pars)
    (hg : ∃ s k : ℕ, ∀ pars, g pars ≤ polyBound s k pars) :
    ∃ s k : ℕ, ∀ pars, f pars+g pars ≤ polyBound s k pars := by
  obtain ⟨s₁,k₁,h₁⟩ := hf
  obtain ⟨s₂,k₂,h₂⟩ := hg
  refine ⟨max s₁ s₂+1,max k₁ k₂,fun pars => ?_⟩
  have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
  have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
  have hs := h2Q_polyBound_succ (max s₁ s₂) (max k₁ k₂) pars
  have := h₁ pars
  have := h₂ pars
  omega

/-- The clock of the entry. -/
theorem wbTab_clock {C1 C2 X1 L Y : ℕ} (hge : X1 ≤ 2*Y) (hL : L = Y) :
    5+2+C1*X1 ≤ (2*C1+C2+20)*(Y+1) ∧
    1+2+C2*(L+1) ≤ (2*C1+C2+20)*(Y+1)-(5+2+C1*X1) ∧
    2 ≤ (2*C1+C2+20)*(Y+1)-(5+2+C1*X1)-(1+2+C2*(L+1)) := by
  rw [hL]
  have h1 : C1*X1 ≤ C1*(2*Y) := Nat.mul_le_mul_left _ hge
  have h2 : (2*C1+C2+20)*(Y+1) = C1*(2*Y)+C2*(Y+1)+2*C1+20*Y+20 := by ring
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
# L2 writer, outer tables: the stored entry is a signed contraction
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial

noncomputable section

theorem wbVal_normalBasis (l : Option Bool) (a : Fin 4) :
    lowWindowNormalBasis (R := ℤ[X]) l a = C (lowWindowNormalBasis (R := ℤ) l a) := by
  unfold lowWindowNormalBasis; split_ifs <;> simp

theorem wbVal_oppositeBasis (l : Option Bool) (a : Fin 3) :
    lowWindowOppositeBasis (R := ℤ[X]) l a = C (lowWindowOppositeBasis (R := ℤ) l a) := by
  unfold lowWindowOppositeBasis
  rcases l with _ | _ | _ <;> simp

theorem wbVal_mixedBasis {k : ℕ} (i : Fin k ⊕ Fin k) (l : Option Bool) (a : LowWindowLetter i) :
    lowWindowMixedBasis (R := ℤ[X]) i l a = C (lowWindowMixedBasis (R := ℤ) i l a) := by
  cases i
  · exact wbVal_normalBasis l a
  · exact wbVal_oppositeBasis l a

theorem wbVal_mixedWeight {k : ℕ} (lab : Fin k ⊕ Fin k → Bool × Bool) (i : Fin k ⊕ Fin k)
    (a : LowWindowLetter i) :
    lowWindowMixedWeight (R := ℤ[X]) lab i a = C (lowWindowMixedWeight (R := ℤ) lab i a) := by
  cases i with
  | inl n =>
    simp only [lowWindowMixedWeight]
    rcases hl : lab (.inl n) with ⟨b1,b2⟩
    fin_cases a <;> cases b1 <;> cases b2 <;> simp [alignedNormalForm]
  | inr n =>
    simp only [lowWindowMixedWeight]
    rcases hl : lab (.inr n) with ⟨b1,b2⟩
    fin_cases a <;> cases b1 <;> cases b2 <;> simp [alignedOppositeForm]

/-- The stored coordinate as a signed contraction, for an abstract window. -/
theorem wbVal_stored {k : ℕ} (inside : Fin k ⊕ Fin k → Prop) [DecidablePred inside] (cap : ℕ)
    (κ : Fin k ⊕ Fin k → Bool × Bool) (deg : ℕ) (comp : LowRunOuterLetters k → ℤ[X])
    (J : LowWindowCoordinate {u // inside u} cap) :
    (lowWindowStoredVector cap (lowWindowMixedGroupKey inside κ).1
      (lowWindowForward (fun u => lowWindowMixedBasis u.val)
        (lowWindowRestrictedRaw inside
          (fun u => lowWindowMixedWeight (lowWindowMixedGroupAnchor inside
            (lowWindowMixedGroupKey inside κ)) u.val) comp)) J).coeff deg =
    (∏ i ∈ J.val, if lowWindowMixedPair κ i.val then (-1 : ℤ) else 1) *
      ∑ o : LowRunOuterLetters k,
        (∏ i : Fin k ⊕ Fin k, if h : inside i then
            lowWindowMixedBasis (R := ℤ) i (if (⟨i,h⟩ : {u // inside u}) ∈ J.val then none
              else some (lowWindowMixedPair κ i)) (o i)
          else lowWindowMixedWeight (R := ℤ) κ i (o i)) * (comp o).coeff deg := by
  classical
  unfold lowWindowStoredVector
  have hs : (∏ i ∈ J.val, if (lowWindowMixedGroupKey inside κ).1 i then (-1 : ℤ[X]) else 1) =
      C (∏ i ∈ J.val, if lowWindowMixedPair κ i.val then (-1 : ℤ) else 1) := by
    rw [map_prod]; apply Finset.prod_congr rfl; intro i _
    change (if lowWindowMixedPair κ i.val then (-1 : ℤ[X]) else 1) = _
    split_ifs <;> simp
  rw [hs, coeff_C_mul]
  congr 1
  unfold lowWindowForward lowWindowRestrictedRaw
  simp only [wbVal_mixedBasis, wbVal_mixedWeight, ← map_prod C, finsetSum_coeff, coeff_C_mul]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [← Fintype.sum_prod_type' (f := fun x y => _)]
  symm
  refine Fintype.sum_equiv (lowWindowSplit inside) _ _ (fun o => ?_)
  congr 1
  · rw [← Fintype.prod_subtype_mul_prod_subtype inside]
    congr 1
    · apply Finset.prod_congr rfl; rintro ⟨i,hi⟩ _
      simp [hi, lowWindowSplit, lowWindowWord, lowWindowMixedGroupKey]
    · apply Finset.prod_congr rfl; rintro ⟨i,hi⟩ _
      have : lowWindowMixedGroupAnchor inside (lowWindowMixedGroupKey inside κ) i = κ i := by
        unfold lowWindowMixedGroupAnchor lowWindowSplit
        simp [hi, lowWindowMixedGroupKey]
      simp only [hi, lowWindowSplit, Equiv.coe_fn_mk, dite_false]
      revert this; cases i <;> (intro h; simp [lowWindowMixedWeight, h])
  · simp

theorem frontierL2WBVO_value_done : stub_pi% @frontierL2WBVO_value.stmt := by
  intro x _ hp plan _ hW side raw rank G deg c hc
  unfold l2wbvoVal
  rw [dif_pos hc]
  unfold selectorLowGroupedDegreeStored
  dsimp only
  refine (wbVal_stored (l2wInside x hp hW G) (l2wCapOf x hp G.rem) G.key deg
    (selectorLowCyclicComponent (budget := G.rem) hW G.opp (l2wStart x hp G)
      (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank))) (l2wCoord x hp hW G ⟨c,hc⟩)).trans ?_
  generalize (l2wCoord x hp hW G ⟨c,hc⟩) = J
  unfold l2wbvoSgn l2wbvoContr
  rw [Finset.prod_map]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun o _ => ?_)
  refine congrArg (· * _) ?_
  apply Finset.prod_congr rfl; intro i _
  unfold l2wbvoFactor
  by_cases hi : i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G)
  · have hi' : l2wInside x hp hW G i := hi
    rw [dif_pos hi', if_pos hi]
    congr 2
    simp [Finset.mem_map]
    exact ⟨fun h => ⟨hi',h⟩, fun ⟨_,h⟩ => h⟩
  · have hi' : ¬ l2wInside x hp hW G i := hi
    rw [dif_neg hi', if_neg hi]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the small math parts (parameters, matrices, Yates bound)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wbm_params_done : stub_pi% @wbm_params.stmt := by
  intro x hp hk
  obtain ⟨h1,h2,h3⟩ := pcCeil_facts (mid x hp) _ rfl
  have hout : outer x hp = ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ - mid x hp := rfl
  have hM : 1 ≤ mid x hp := by
    by_contra h
    have : mid x hp = 0 := by omega
    have h0 : outer x hp = 0 := by rw [hout, this]; simp
    omega
  have h10 := (h1 (10*mid x hp)).2 (by omega)
  have hl : l2Win x hp = (36*mid x hp+24)/25 := rfl
  unfold selectorLowFullFoldCutoff
  rw [hl, hout]
  generalize mid x hp = M at *
  generalize ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ = T at *
  have h5 : 5*((36*M+24)/25) ≤ T-M := by
    by_cases hc : M ≤ 2
    · interval_cases M <;> omega
    · omega
  refine ⟨hM, by omega, h5, by omega, by omega⟩

theorem wbm_Q_ge (k W : ℕ) (hW : W ≤ k) : 4^k ≤ wbQ k W := by
  unfold wbQ
  have e : 4^(2*k) = 2^(4*k) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul] <;> ring_nf
  have e2 : 4^k = 2^(2*k) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul] <;> ring_nf
  rw [e, e2, Nat.pow_div (by omega) (by norm_num)]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem wbm_line_ge_done : stub_pi% @wbm_line_ge.stmt := by
  intro M k W cut hk hW hc
  have hQ := wbm_Q_ge k W hW
  have hk2 : k+1 ≤ 2^k := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h4 : (k+1)^2 ≤ 4^k := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hk2 2
  set Q := wbQ k W with hQd
  have hQ2 : (k+1)^2 ≤ Q+1 := by omega
  set S := ∑ a ∈ range cut, (2*M).choose a*wbBall W ((M-a)/2*W/k) with hS
  have hP : l2wcPre (2*M) cut ≤ S := by
    unfold l2wcPre
    apply Finset.sum_le_sum
    intro a _
    have : 1 ≤ wbBall W ((M-a)/2*W/k) := by
      unfold wbBall l2wcPre
      rw [Finset.sum_range_succ']
      simp
    exact Nat.le_mul_of_pos_right _ this
  have hS1 : 1 ≤ S := by
    refine le_trans ?_ hP
    unfold l2wcPre
    obtain ⟨c', rfl⟩ : ∃ c', cut = c'+1 := ⟨cut-1, by omega⟩
    rw [Finset.sum_range_succ']
    simp
  unfold wbLine
  rw [← hQd, ← hS]
  set A := k*(2*k+1)*(Q+1) with hA
  have hA3 : (k+1)^3 ≤ A := by
    have : (k+1)^3 = (k+1)*(k+1)^2 := by ring
    rw [this, hA]
    calc (k+1)*(k+1)^2 ≤ (k*(2*k+1))*(Q+1) :=
          Nat.mul_le_mul (by nlinarith) hQ2
      _ = _ := by ring
  have e : k*2*(Q+1)*S*cut*(2*k+1) = 2*A*S*cut := by rw [hA]; ring
  rw [e]
  have h1 : A*S ≤ 2*A*S*cut := by
    calc A*S ≤ 2*A*S*1 := by nlinarith
      _ ≤ 2*A*S*cut := Nat.mul_le_mul_left _ hc
  have h2 : A ≤ A*S := Nat.le_mul_of_pos_right _ hS1
  have h3 : S ≤ A*S := Nat.le_mul_of_pos_left _ (by nlinarith [Nat.zero_le (k+1)])
  omega

theorem wbm_mat_abs_done : stub_pi% @wbm_mat_abs.stmt := by
  intro c o d
  unfold wbMat
  simp only []
  split_ifs <;> first | omega | (rw [abs_le]; constructor <;> omega) | norm_num

theorem wbm_matList_done : stub_pi% @wbm_matList.stmt := by
  intro c o d hc ho hd
  interval_cases c <;> interval_cases o <;> interval_cases d <;> decide

theorem wbm_yatesBound_done : stub_pi% @wbm_yatesBound.stmt := by
  intro n r s A X B hA hX i
  unfold wbYates
  have hp : ∀ j, |(∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))| ≤ 1 := by
    intro j
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p _ => hA _ _ _)
  calc |∑ j ∈ range (wbPre r n), (∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j|
      ≤ ∑ j ∈ range (wbPre r n), |(∏ p ∈ range n, A p (wbDig s i p) (wbDig r j p))*X j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (wbPre r n), (B : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        calc _ ≤ 1*(B:ℤ) := mul_le_mul (hp j) (hX j (Finset.mem_range.1 hj)) (abs_nonneg _) zero_le_one
          _ = B := one_mul _
    _ = ((wbPre r n*B : ℕ) : ℤ) := by simp

theorem wbm_anchorBits_done : stub_pi% @wbm_anchorBits.stmt := by
  intro k inside _ κ h q
  constructor
  · intro hi
    have := congrFun h (.inl q)
    simp [lowWindowMixedGroupAnchor, lowWindowSplit, hi] at this
    rw [this]
  · intro hi
    have := congrFun h (.inr q)
    simp [lowWindowMixedGroupAnchor, lowWindowSplit, hi] at this
    rw [this]

theorem wbm_wordPoly_done : stub_pi% @wbm_wordPoly.stmt := by
  intro s k
  refine ⟨s+58,k+44,fun pars => ?_⟩
  have hA := l2wbr_A_le pars
  have hk := l2wbrOut_le pars
  obtain ⟨-,h16,-,hM⟩ := l2wbr_pow_bounds (l2wbrMid pars) (l2wbrOut pars) hk
  have hQ : 1 ≤ (pars.map (·+1)).prod := le_trans (by omega) (l2wbr_get_le pars 0)
  have h16' : 16^(l2wbrOut pars) ≤ (4^(l2wbrMid pars))^22 :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h16
  have hA1 : 1 ≤ 4^(l2wbrMid pars) := Nat.one_le_pow _ _ (by norm_num)
  have hO : l2wbrOut pars+1 ≤ 11*4^(l2wbrMid pars) := by omega
  unfold wbWord polyBound
  generalize (pars.map (·+1)).prod = Q at hA hQ ⊢
  generalize 4^(l2wbrMid pars) = A at *
  generalize l2wbrOut pars = o at *
  have e1 : 16^(o+1) ≤ 2^56*Q^44 := by
    calc 16^(o+1) = 16*16^o := by ring
      _ ≤ 16*A^22 := Nat.mul_le_mul_left _ h16'
      _ ≤ 16*(5*Q^2)^22 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 22)
      _ = 16*5^22*Q^44 := by ring
      _ ≤ 2^56*Q^44 := Nat.mul_le_mul_right _ (by norm_num)
  have e2 : 2^17*(o+1) ≤ 2^24*Q^2 := by
    calc 2^17*(o+1) ≤ 2^17*(11*A) := Nat.mul_le_mul_left _ hO
      _ ≤ 2^17*(11*(5*Q^2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)
      _ ≤ 2^24*Q^2 := by nlinarith [Nat.zero_le (Q^2)]
  have hP : 1 ≤ 2^s*Q^k := Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos hQ)
  have e3 : 16^(o+1)*(2^s*Q^k+1) ≤ 2^(s+57)*Q^(k+44) := by
    calc 16^(o+1)*(2^s*Q^k+1) ≤ (2^56*Q^44)*(2*(2^s*Q^k)) :=
          Nat.mul_le_mul e1 (by omega)
      _ = 2^(s+57)*Q^(k+44) := by ring
  have e4 : 2^24*Q^2 ≤ 2^(s+57)*Q^(k+44) := by
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hQ (by omega))
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc _ ≤ 2^(s+57)*Q^(k+44)+2^(s+57)*Q^(k+44) := add_le_add e3 (e2.trans e4)
    _ = _ := by ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D2: the Yates stages in the naturals

`wbYst r s A X m` is the array after `m` Yates stages, defined the way the native loop computes
it: stage `m` maps the index `a + L·o + L·s_m·b` (`L = pre s m`, `a < L`, `o < s_m`) to
`Σ_{c<r_m} A m o c · Y(a + L·c + L·r_m·b)`. `wbYst_eq_yates`: after `n` stages it is `wbYates`.
-/

namespace APSPResearch
namespace Frontier

open Finset

/-- One output word of stage `m`. -/
def wbYStep (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (Y : ℕ → ℤ) (m a o b : ℕ) : ℤ :=
  ∑ c ∈ range (r m), A m o c*Y (a+wbPre s m*c+wbPre s m*r m*b)

/-- The array after `m` stages. -/
def wbYst (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0 => X
  | m+1 => fun i => wbYStep r s A (wbYst r s A X m) m (i%wbPre s m) (i/wbPre s m%s m)
      (i/(wbPre s m*s m))

theorem wbPre_succ (R : ℕ → ℕ) (p : ℕ) : wbPre R (p+1) = wbPre R p*R p := by
  unfold wbPre; rw [Finset.prod_range_succ]

theorem wbPre_pos {R : ℕ → ℕ} {n : ℕ} (h : ∀ p < n, 1 ≤ R p) : ∀ m ≤ n, 0 < wbPre R m := by
  intro m hm
  induction m with
  | zero => simp [wbPre]
  | succ m ih =>
    rw [wbPre_succ]
    exact Nat.mul_pos (ih (by omega)) (h m (by omega))

theorem wbPre_le_four {R : ℕ → ℕ} {n : ℕ} (h : ∀ p < n, R p ≤ 4) : ∀ m ≤ n, wbPre R m ≤ 4^m := by
  intro m hm
  induction m with
  | zero => simp [wbPre]
  | succ m ih =>
    rw [wbPre_succ,pow_succ]
    exact Nat.mul_le_mul (ih (by omega)) (h m (by omega))

/-- The index split of stage `m`. -/
theorem wbYst_succ {r s : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ} {m a o b : ℕ}
    (ha : a < wbPre s m) (ho : o < s m) :
    wbYst r s A X (m+1) (a+wbPre s m*o+wbPre s m*s m*b) = wbYStep r s A (wbYst r s A X m) m a o b := by
  have hL : 0 < wbPre s m := by omega
  have hs : 0 < s m := by omega
  have e1 : a+wbPre s m*o+wbPre s m*s m*b = a+wbPre s m*(o+s m*b) := by ring
  have h1 : (a+wbPre s m*(o+s m*b))%wbPre s m = a := by
    rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ha
  have h2 : (a+wbPre s m*(o+s m*b))/wbPre s m = o+s m*b := by
    rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt ha, Nat.zero_add]
  have h3 : (o+s m*b)%s m = o := by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt ho
  have h4 : (a+wbPre s m*(o+s m*b))/(wbPre s m*s m) = b := by
    rw [← Nat.div_div_eq_div_mul, h2, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt ho, Nat.zero_add]
  show wbYStep r s A (wbYst r s A X m) m _ _ _ = _
  rw [e1, h1, h2, h3, h4]

/-- The sizes of stage `m`: input `L·r_m·H`, output `L·s_m·H`, `H = Π_{m<p<n} r p`. -/
theorem wbYSz_split {n : ℕ} (r s : ℕ → ℕ) {m : ℕ} (hm : m < n) :
    wbYSz n r s m = wbPre s m*r m*∏ p ∈ Ico (m+1) n, r p ∧
    wbYSz n r s (m+1) = wbPre s m*s m*∏ p ∈ Ico (m+1) n, r p := by
  unfold wbYSz
  refine ⟨?_, by rw [wbPre_succ]⟩
  rw [Finset.prod_eq_prod_Ico_succ_bot hm, Nat.mul_assoc]

theorem wbYSz_zero (n : ℕ) (r s : ℕ → ℕ) : wbYSz n r s 0 = wbPre r n := by
  unfold wbYSz wbPre; rw [Finset.range_eq_Ico]; simp

theorem wbYSz_last (n : ℕ) (r s : ℕ → ℕ) : wbYSz n r s n = wbPre s n := by
  unfold wbYSz; simp

/-- The stage outputs stay inside the stage input. -/
theorem wbYst_idx_lt {L rm H a b c : ℕ} (ha : a < L) (hc : c < rm) (hb : b < H) :
    a+L*c+L*rm*b < L*rm*H := by
  have h1 : a+L*c < L*rm := by
    have : L*c+L ≤ L*rm := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hc
    omega
  have h2 : L*rm*b+L*rm ≤ L*rm*H := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hb
  omega


/-- A bounded input gives bounded stages. -/
theorem wbYst_bound {n : ℕ} {r s : ℕ → ℕ} {A : ℕ → ℕ → ℕ → ℤ} {X : ℕ → ℤ} {B : ℕ}
    (hs : ∀ p < n, 1 ≤ s p)
    (hA : ∀ p < n, ∀ o < s p, ∀ c < r p, |A p o c| ≤ 1) (hX : ∀ j < wbPre r n, |X j| ≤ B) :
    ∀ m ≤ n, ∀ i < wbYSz n r s m, |wbYst r s A X m i| ≤ (wbPre r m*B : ℕ) := by
  intro m hm
  induction m with
  | zero =>
    intro i hi
    rw [wbYSz_zero] at hi
    simpa [wbYst, wbPre] using hX i hi
  | succ m ih =>
    intro i hi
    obtain ⟨e0, e1⟩ := wbYSz_split r s (show m < n by omega)
    rw [e1] at hi
    have hL : 0 < wbPre s m := wbPre_pos hs m (by omega)
    have hsm := hs m (by omega)
    set H := ∏ p ∈ Ico (m+1) n, r p
    have ha : i%wbPre s m < wbPre s m := Nat.mod_lt _ hL
    have ho : i/wbPre s m%s m < s m := Nat.mod_lt _ (by omega)
    have hb : i/(wbPre s m*s m) < H := by
      rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hL (by omega))]
      calc i < wbPre s m*s m*H := hi
        _ = H*(wbPre s m*s m) := by ring
    show |wbYStep r s A (wbYst r s A X m) m _ _ _| ≤ _
    unfold wbYStep
    rw [wbPre_succ]
    calc |∑ c ∈ range (r m), A m (i/wbPre s m%s m) c*wbYst r s A X m
            (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m)))|
        ≤ ∑ c ∈ range (r m), |A m (i/wbPre s m%s m) c*wbYst r s A X m
            (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m)))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ range (r m), ((wbPre r m*B : ℕ) : ℤ) := by
        refine Finset.sum_le_sum fun c hc => ?_
        rw [Finset.mem_range] at hc
        rw [abs_mul]
        have h1 := ih (by omega) _ (by rw [e0]; exact wbYst_idx_lt ha hc hb)
        have h2 := hA m (by omega) _ ho c hc
        have h3 := abs_nonneg (wbYst r s A X m (i%wbPre s m+wbPre s m*c+wbPre s m*r m*(i/(wbPre s m*s m))))
        nlinarith
      _ = ((wbPre r m*r m*B : ℕ) : ℤ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- A digit below `m` ignores the part above `pre m`. -/
theorem wbDig_low {R : ℕ → ℕ} {m p a t : ℕ} (hR : ∀ q < m, 1 ≤ R q) (hp : p < m) (_ha : a < wbPre R m) :
    wbDig R (a+wbPre R m*t) p = wbDig R a p := by
  unfold wbDig
  have hP : 0 < wbPre R p := wbPre_pos hR p hp.le
  obtain ⟨Q, hQ⟩ : ∃ Q, wbPre R m = wbPre R p*R p*Q := by
    refine ⟨∏ q ∈ Ico (p+1) m, R q, ?_⟩
    unfold wbPre
    rw [← Finset.prod_range_succ, ← Finset.prod_range_mul_prod_Ico _ (show p+1 ≤ m by omega)]
  rw [hQ, show wbPre R p*R p*Q*t = wbPre R p*(R p*(Q*t)) by ring, Nat.add_mul_div_left _ _ hP,
    Nat.add_mul_mod_self_left]

/-- The digit at `m`. -/
theorem wbDig_top {R : ℕ → ℕ} {m a o b : ℕ} (ha : a < wbPre R m) (ho : o < R m) :
    wbDig R (a+wbPre R m*(o+R m*b)) m = o := by
  unfold wbDig
  have hP : 0 < wbPre R m := by omega
  rw [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt ha, Nat.zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt ho]

theorem wb_sum_range_mul (P R : ℕ) (f : ℕ → ℤ) :
    ∑ c ∈ range (P*R), f c = ∑ c ∈ range R, ∑ c0 ∈ range P, f (c0+P*c) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    refine congrArg _ (Finset.sum_congr rfl fun c0 _ => ?_)
    rw [Nat.add_comm]

/-- The stages as partial transforms: `a < pre s m`, any upper index `b`. -/
theorem wbYst_partial {n : ℕ} {r s : ℕ → ℕ} (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ)
    (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    ∀ m ≤ n, ∀ a < wbPre s m, ∀ b, wbYst r s A X m (a+wbPre s m*b) =
      ∑ c ∈ range (wbPre r m), (∏ p ∈ range m, A p (wbDig s a p) (wbDig r c p))*X (c+wbPre r m*b) := by
  intro m hm
  induction m with
  | zero =>
    intro a ha b
    have : a = 0 := by simp [wbPre] at ha; omega
    subst this
    simp [wbYst, wbPre]
  | succ m ih =>
    intro a ha b
    have hL : 0 < wbPre s m := wbPre_pos hs m (by omega)
    have hsm : 0 < s m := hs m (by omega)
    have hr' : ∀ q < m+1, 1 ≤ r q := fun q hq => hr q (by omega)
    have hs' : ∀ q < m+1, 1 ≤ s q := fun q hq => hs q (by omega)
    rw [wbPre_succ] at ha
    have ha0 : a%wbPre s m < wbPre s m := Nat.mod_lt _ hL
    have ho : a/wbPre s m < s m := by rw [Nat.div_lt_iff_lt_mul hL]; linarith [ha]
    have hae : a = a%wbPre s m+wbPre s m*(a/wbPre s m) := (Nat.mod_add_div a _).symm
    have e1 : a+wbPre s (m+1)*b = a%wbPre s m+wbPre s m*(a/wbPre s m)+wbPre s m*s m*b := by
      rw [wbPre_succ]; nth_rw 1 [hae]
    rw [e1, wbYst_succ ha0 ho]
    unfold wbYStep
    rw [wbPre_succ r m, wb_sum_range_mul]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    rw [show a%wbPre s m+wbPre s m*c+wbPre s m*r m*b = a%wbPre s m+wbPre s m*(c+r m*b) by ring,
      ih (by omega) _ ha0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c0 hc0 => ?_
    rw [Finset.mem_range] at hc0
    have hdA : ∀ p < m, wbDig s a p = wbDig s (a%wbPre s m) p := by
      intro p hp
      conv_lhs => rw [hae]
      exact wbDig_low (fun q hq => hs q (by omega)) hp ha0
    have hdC : ∀ p < m, wbDig r (c0+wbPre r m*c) p = wbDig r c0 p :=
      fun p hp => wbDig_low (fun q hq => hr q (by omega)) hp hc0
    have hA : wbDig s a m = a/wbPre s m := by
      have := wbDig_top (R := s) (b := 0) ha0 ho
      rw [Nat.mul_zero, Nat.add_zero] at this
      conv_lhs => rw [hae]
      exact this
    have hC : wbDig r (c0+wbPre r m*c) m = c := by
      have := wbDig_top (R := r) (b := 0) hc0 hc
      rwa [Nat.mul_zero, Nat.add_zero] at this
    have hP : ∏ p ∈ range m, A p (wbDig s a p) (wbDig r (c0+wbPre r m*c) p) =
        ∏ p ∈ range m, A p (wbDig s (a%wbPre s m) p) (wbDig r c0 p) :=
      Finset.prod_congr rfl fun p hp => by
        rw [hdA p (Finset.mem_range.mp hp), hdC p (Finset.mem_range.mp hp)]
    rw [Finset.prod_range_succ, hA, hC, hP]
    rw [show c0+wbPre r m*c+wbPre r m*r m*b = c0+wbPre r m*(c+r m*b) by ring]
    ring

/-- After `n` stages: the Yates transform. -/
theorem wbYst_eq_yates {n : ℕ} {r s : ℕ → ℕ} (A : ℕ → ℕ → ℕ → ℤ) (X : ℕ → ℤ)
    (hr : ∀ p < n, 1 ≤ r p) (hs : ∀ p < n, 1 ≤ s p) :
    ∀ i < wbPre s n, wbYst r s A X n i = wbYates n r s A X i := by
  intro i hi
  have := wbYst_partial A X hr hs n le_rfl i hi 0
  simp only [Nat.mul_zero, Nat.add_zero] at this
  rw [this]; rfl

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: mixed radix expansions and the site facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

/-- The digits of a digit sum. -/
theorem wbDigSum {R : ℕ → ℕ} (d : ℕ → ℕ) : ∀ n, (∀ p < n, d p < R p) →
    (∑ p ∈ range n, d p*wbPre R p < wbPre R n ∧
      ∀ p < n, wbDig R (∑ p ∈ range n, d p*wbPre R p) p = d p) := by
  intro n
  induction n with
  | zero => intro _; simp [wbPre]
  | succ n ih =>
    intro hd
    obtain ⟨hV, hdig⟩ := ih (fun p hp => hd p (by omega))
    have hR : ∀ q < n, 1 ≤ R q := fun q hq => by have := hd q (by omega); omega
    have hn := hd n (by omega)
    have e : ∑ p ∈ range (n+1), d p*wbPre R p =
        (∑ p ∈ range n, d p*wbPre R p) + wbPre R n*(d n+R n*0) := by
      rw [Finset.sum_range_succ]; ring
    rw [e, wbPre_succ]
    refine ⟨?_, ?_⟩
    · have : wbPre R n*(d n+R n*0) = wbPre R n * d n := by ring
      rw [this]
      have h1 : wbPre R n*(d n+1) ≤ wbPre R n*R n := Nat.mul_le_mul_left _ hn
      nlinarith
    · intro p hp
      rcases Nat.lt_succ_iff_lt_or_eq.1 hp with h | h
      · have := wbDig_low (R := R) (m := n) (p := p) (t := d n+R n*0) hR h hV
        rw [this]; exact hdig p h
      · subst h
        exact wbDig_top hV hn

/-- A number is the sum of its digits. -/
theorem wbDigRec {R : ℕ → ℕ} : ∀ n u, (∀ p < n, 1 ≤ R p) → u < wbPre R n →
    ∑ p ∈ range n, wbDig R u p*wbPre R p = u := by
  intro n
  induction n with
  | zero => intro u _ hu; simp [wbPre] at hu; simp [hu]
  | succ n ih =>
    intro u hR hu
    have hP : 0 < wbPre R n := wbPre_pos (fun q hq => hR q (by omega)) n le_rfl
    rw [wbPre_succ] at hu
    have ht : u/wbPre R n < R n := (Nat.div_lt_iff_lt_mul hP).2 (by rw [mul_comm]; exact hu)
    have ha : u%wbPre R n < wbPre R n := Nat.mod_lt _ hP
    have hu' : u = u%wbPre R n + wbPre R n*(u/wbPre R n+R n*0) := by
      have := Nat.mod_add_div u (wbPre R n); simp; omega
    have hlow : ∀ p < n, wbDig R u p = wbDig R (u%wbPre R n) p := by
      intro p hp
      conv_lhs => rw [hu']
      exact wbDig_low (fun q hq => hR q (by omega)) hp ha
    have htop : wbDig R u n = u/wbPre R n := by
      conv_lhs => rw [hu']
      exact wbDig_top ha ht
    rw [Finset.sum_range_succ, htop,
      Finset.sum_congr rfl (fun p hp => by rw [hlow p (Finset.mem_range.1 hp)]),
      ih _ (fun q hq => hR q (by omega)) ha]
    have := Nat.mod_add_div u (wbPre R n)
    nlinarith

/-! ## The site table -/

section Sites

variable (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool)

theorem wbCls_lt6 (p : ℕ) : wbCls k W opp t J p < 6 := by
  unfold wbCls; split_ifs <;> omega

theorem wbCls_par (p : ℕ) :
    (p < k → wbCls k W opp t J p = 0 ∨ wbCls k W opp t J p = 2 ∨ wbCls k W opp t J p = 4) ∧
    (¬ p < k → wbCls k W opp t J p = 1 ∨ wbCls k W opp t J p = 3 ∨ wbCls k W opp t J p = 5) := by
  unfold wbCls; split_ifs <;> omega

theorem wbReS_eq (p : ℕ) : wbReS k W opp t p = if wbCls k W opp t J p < 2 then 4 else 2 := by
  unfold wbReS wbCls; split_ifs <;> omega

theorem wbCmS_dvd (p : ℕ) : wbCmS k W opp t p = 4^p ∨ (wbCmS k W opp t p = 2*4^p ∧ wbReS k W opp t p = 2) := by
  unfold wbCmS wbReS; split_ifs <;> simp_all

theorem wbRin_facts (c : ℕ) (hc : c < 6) : 1 ≤ wbRin c ∧ wbRin c ≤ 4 ∧ 1 ≤ wbRout c ∧ wbRout c ≤ 4 := by
  interval_cases c <;> decide




end Sites

theorem wb_geo (k : ℕ) : 11*(∑ q ∈ range k, 12^q)+1 = 12^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega

section SitesMain

variable {k W : ℕ} (opp : Bool) (t : ℕ) (J : ℕ → Bool)

theorem wbSite_letter (p j : ℕ) :
    wbLo (wbCls k W opp t J p)+wbDig (fun p => wbRin (wbCls k W opp t J p)) j p ≤ (if p < k then 3 else 2) ∧
    wbRin (wbCls k W opp t J p) ≤ (if p < k then 4 else 3) := by
  have hc6 := wbCls_lt6 k W opp t J p
  have hd : wbDig (fun p => wbRin (wbCls k W opp t J p)) j p < wbRin (wbCls k W opp t J p) :=
    Nat.mod_lt _ (wbRin_facts _ hc6).1
  have hpar := wbCls_par k W opp t J p
  generalize wbCls k W opp t J p = c at *
  generalize wbDig (fun p => wbRin (wbCls k W opp t J p)) j p = d at *
  by_cases hp : p < k
  · rw [if_pos hp, if_pos hp]
    rcases hpar.1 hp with rfl | rfl | rfl <;> norm_num [wbRin, wbLo] at hd ⊢ <;> omega
  · rw [if_neg hp, if_neg hp]
    rcases hpar.2 hp with rfl | rfl | rfl <;> norm_num [wbRin, wbLo] at hd ⊢ <;> omega

theorem wbSite_lsum (hk : 1 ≤ k) (j : ℕ) :
    wbLsum (2*k) (fun p => wbRin (wbCls k W opp t J p)) (fun p => wbLo (wbCls k W opp t J p)) (wbOmega k) j <
      12^k := by
  unfold wbLsum
  have hf : ∀ p ∈ range (2*k),
      (wbLo (wbCls k W opp t J p)+wbDig (fun p => wbRin (wbCls k W opp t J p)) j p)*wbOmega k p ≤
      (if p < k then 9*12^p else 2*12^(p-k)) := by
    intro p _
    have h := (wbSite_letter (k := k) (W := W) opp t J p j).1
    unfold wbOmega
    by_cases hp : p < k
    · rw [if_pos hp, if_pos hp] at *
      calc _ ≤ 3*(3*12^p) := Nat.mul_le_mul_right _ h
        _ = _ := by ring
    · rw [if_neg hp, if_neg hp] at *
      exact Nat.mul_le_mul_right _ h
  have hg := wb_geo k
  calc _ ≤ ∑ p ∈ range (2*k), (if p < k then 9*12^p else 2*12^(p-k)) := Finset.sum_le_sum hf
    _ = ∑ p ∈ range k, 9*12^p + ∑ q ∈ range k, 2*12^q := by
        rw [two_mul, Finset.sum_range_add]
        congr 1
        · exact Finset.sum_congr rfl (fun p hp => by rw [if_pos (Finset.mem_range.1 hp)])
        · exact Finset.sum_congr rfl (fun q _ => by
            rw [if_neg (by omega), Nat.add_sub_cancel_left])
    _ < 12^k := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        generalize ∑ q ∈ range k, 12^q = S at hg ⊢
        have : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
        omega

theorem wbSite_preRin (k W : ℕ) :
    wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k) ≤ 12^k := by
  unfold wbPre
  rw [two_mul, Finset.prod_range_add]
  have h1 : ∏ p ∈ range k, wbRin (wbCls k W opp t J p) ≤ 4^k := by
    refine le_trans (Finset.prod_le_pow_card _ _ 4 (fun p hp => ?_)) (by simp)
    have := (wbSite_letter (k := k) (W := W) opp t J p 0).2
    rw [if_pos (Finset.mem_range.1 hp)] at this; exact this
  have h2 : ∏ q ∈ range k, wbRin (wbCls k W opp t J (k+q)) ≤ 3^k := by
    refine le_trans (Finset.prod_le_pow_card _ _ 3 (fun q hq => ?_)) (by simp)
    have := (wbSite_letter (k := k) (W := W) opp t J (k+q) 0).2
    rw [if_neg (by omega)] at this; exact this
  calc _ ≤ 4^k*3^k := Nat.mul_le_mul h1 h2
    _ = 12^k := by rw [← mul_pow]; norm_num

theorem wbCmS_div (p : ℕ) : wbCmS k W opp t p = (wbCmS k W opp t p/4^p)*4^p ∧
    ((wbCmS k W opp t p/4^p = 1) ∨ (wbCmS k W opp t p/4^p = 2 ∧ wbReS k W opp t p = 2)) := by
  have hp : 0 < 4^p := Nat.pow_pos (by norm_num)
  rcases wbCmS_dvd k W opp t p with h | ⟨h, h2⟩
  · rw [h, Nat.div_self hp]; simp
  · rw [h, Nat.mul_div_cancel _ hp]; exact ⟨rfl, Or.inr ⟨rfl, h2⟩⟩

theorem wbSite_code (hk : 1 ≤ k) :
    (∀ u, wbCode k W opp t u < 4^(2*k)) ∧
    (∀ u < wbE k W opp t, ∀ u' < wbE k W opp t, wbCode k W opp t u = wbCode k W opp t u' → u = u') := by
  set m : ℕ → ℕ := fun p => wbCmS k W opp t p/4^p with hm
  set d : ℕ → ℕ → ℕ := fun u p => wbDig (wbReS k W opp t) u p*m p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hm0 : ∀ p, 0 < m p := by
    intro p; rcases (wbCmS_div (k := k) (W := W) opp t p).2 with h | ⟨h, _⟩ <;> simp only [hm] <;> omega
  have hd4 : ∀ u p, d u p < 4 := by
    intro u p
    have hlt : wbDig (wbReS k W opp t) u p < wbReS k W opp t p := Nat.mod_lt _ (hRe p)
    have hr : wbReS k W opp t p = 2 ∨ wbReS k W opp t p = 4 := by
      unfold wbReS; split_ifs <;> simp
    rcases (wbCmS_div (k := k) (W := W) opp t p).2 with h | ⟨h, h2⟩
    · simp only [hd, hm]; rw [h]; rcases hr with hr | hr <;> omega
    · simp only [hd, hm]; rw [h]; omega
  have hcode : ∀ u, wbCode k W opp t u = ∑ p ∈ range (2*k), d u p*wbPre (fun _ => 4) p := by
    intro u
    unfold wbCode wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have : wbPre (fun _ => 4) p = 4^p := by simp [wbPre]
    rw [this, hd]
    simp only [hm]
    conv_lhs => rw [(wbCmS_div (k := k) (W := W) opp t p).1]
    ring
  refine ⟨fun u => ?_, ?_⟩
  · rw [hcode]
    have := (wbDigSum (R := fun _ => 4) (d u) (2*k) (fun p _ => hd4 u p)).1
    simpa [wbPre] using this
  · intro u hu u' hu' he
    rw [hcode, hcode] at he
    have h1 := (wbDigSum (R := fun _ => 4) (d u) (2*k) (fun p _ => hd4 u p)).2
    have h2 := (wbDigSum (R := fun _ => 4) (d u') (2*k) (fun p _ => hd4 u' p)).2
    rw [he] at h1
    have hdd : ∀ p < 2*k, wbDig (wbReS k W opp t) u p = wbDig (wbReS k W opp t) u' p := by
      intro p hp
      have := (h1 p hp).symm.trans (h2 p hp)
      simp only [hd] at this
      exact Nat.eq_of_mul_eq_mul_right (hm0 p) this
    have r1 := wbDigRec (R := wbReS k W opp t) (2*k) u (fun p _ => hRe p) hu
    have r2 := wbDigRec (R := wbReS k W opp t) (2*k) u' (fun p _ => hRe p) hu'
    rw [← r1, ← r2]
    exact Finset.sum_congr rfl (fun p hp => by rw [hdd p (Finset.mem_range.1 hp)])

theorem wbSite_ym (hk : 1 ≤ k) :
    ∀ u < wbE k W opp t, wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u <
      wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k) := by
  intro u _
  set d : ℕ → ℕ := fun p => if 4 ≤ wbCls k W opp t J p then 0 else wbDig (wbReS k W opp t) u p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hdl : ∀ p < 2*k, d p < wbRout (wbCls k W opp t J p) := by
    intro p _
    have hlt : wbDig (wbReS k W opp t) u p < wbReS k W opp t p := Nat.mod_lt _ (hRe p)
    rw [wbReS_eq k W opp t J p] at hlt
    have h6 := wbCls_lt6 k W opp t J p
    simp only [hd]
    unfold wbRout
    split_ifs at hlt ⊢ <;> omega
  have e : wbLin (2*k) (wbReS k W opp t) (wbYm k W opp t J) u =
      ∑ p ∈ range (2*k), d p*wbPre (fun p => wbRout (wbCls k W opp t J p)) p := by
    unfold wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hd, wbYm]
    split_ifs <;> simp
  rw [e]
  exact (wbDigSum (R := fun p => wbRout (wbCls k W opp t J p)) d (2*k) hdl).1

end SitesMain

theorem wbm_siteFacts_done : stub_pi% @wbm_siteFacts.stmt := by
  intro k W opp t J hk hW ht
  refine ⟨?_, fun j _ => wbSite_lsum (k := k) (W := W) opp t J hk j, ?_, ?_, wbSite_ym (k := k) (W := W) opp t J hk,
    wbSite_preRin opp t J k W⟩
  · intro p _
    have h6 := wbCls_lt6 k W opp t J p
    obtain ⟨a, b, c, d⟩ := wbRin_facts _ h6
    have hr : 1 ≤ wbReS k W opp t p ∧ wbReS k W opp t p ≤ 4 := by
      unfold wbReS; split_ifs <;> omega
    exact ⟨h6, a, b, c, d, hr.1, hr.2⟩
  · intro u _
    exact (wbSite_code (k := k) (W := W) opp t hk).1 u
  · exact (wbSite_code (k := k) (W := W) opp t hk).2

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the roots table words are channel-root coefficients
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_outerIdx_onto {k a : ℕ} (ha : a < 12^k) : ∃ o : LowRunOuterLetters k, l2wbvOuterIdx o = a := by
  set c : ℕ → ℕ := fun j => wbDig (fun _ => 12) a j with hcd
  have hc : ∀ j, c j < 12 := fun j => Nat.mod_lt _ (by norm_num)
  refine ⟨fun i => match i with
     | .inl j => (⟨c j.val / 3, by have := hc j; omega⟩ : Fin 4)
     | .inr j => (⟨c j.val % 3, by omega⟩ : Fin 3), ?_⟩
  have hr := wbDigRec (R := fun _ => 12) k a (fun _ _ => by norm_num) (by simpa [wbPre] using ha)
  have hr' : ∑ p ∈ range k, c p*12^p = a := by
    refine Eq.trans (Finset.sum_congr rfl (fun p _ => ?_)) hr
    simp [wbPre, hcd]
  unfold l2wbvOuterIdx
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_))
    ((Fin.sum_univ_eq_sum_range (fun p => c p*12^p) k).trans hr')
  show (3*(c j.val/3)+c j.val%3)*12^j.val = _
  rw [Nat.div_add_mod]

theorem wb_chMask_onto {M b : ℕ} (hb : b < 4^M) : ∃ ch : Finset (LowRunSite M), l2wbvChMask ch = b := by
  set d : ℕ → ℕ := fun p => wbDig (fun _ => 2) b p with hdd
  have hd2 : ∀ p, d p < 2 := fun p => Nat.mod_lt _ (by norm_num)
  have hpre : ∀ p, wbPre (fun _ => 2) p = 2^p := by intro p; simp [wbPre]
  have hr := wbDigRec (R := fun _ => 2) (M+M) b (fun _ _ => by norm_num)
    (by rw [hpre, ← two_mul, pow_mul]; simpa using hb)
  refine ⟨Finset.univ.filter (fun i => d (l2wbvSiteBit i) = 1), ?_⟩
  unfold l2wbvChMask
  rw [Finset.sum_filter]
  have e : ∀ i : LowRunSite M, (if d (l2wbvSiteBit i) = 1 then 2^l2wbvSiteBit i else 0) =
      d (l2wbvSiteBit i)*2^l2wbvSiteBit i := by
    intro i
    have := hd2 (l2wbvSiteBit i)
    split_ifs with h
    · rw [h]; ring
    · have : d (l2wbvSiteBit i) = 0 := by omega
      rw [this]; ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Fintype.sum_sum_type]
  simp only [l2wbvSiteBit, Sum.elim_inl, Sum.elim_inr]
  rw [← hr, Finset.sum_range_add]
  simp only [hpre]
  congr 1
  · exact Fin.sum_univ_eq_sum_range (fun p => wbDig (fun _ => 2) b p*2^p) M
  · exact Fin.sum_univ_eq_sum_range (fun q => wbDig (fun _ => 2) b (M+q)*2^(M+q)) M

theorem wbm_rootsBound_done : stub_pi% @wbm_rootsBound.stmt := by
  intro x hp side raw mem live rb f Bd h hb i hi
  obtain ⟨-, -, hspan, hroot⟩ := h
  have hD : 0 < 2*mid x hp+1 := by omega
  have hP : 0 < 4^mid x hp := Nat.pow_pos (by norm_num)
  set D := 2*mid x hp+1 with hDd
  have hq : i/D < 12^outer x hp*4^mid x hp := by
    rw [Nat.div_lt_iff_lt_mul hD]; exact hi
  have ha : i/D/4^mid x hp < 12^outer x hp := by
    rw [Nat.div_lt_iff_lt_mul hP]; exact hq
  have hb' : i/D%4^mid x hp < 4^mid x hp := Nat.mod_lt _ hP
  obtain ⟨o, ho⟩ := wb_outerIdx_onto ha
  obtain ⟨ch, hch⟩ := wb_chMask_onto hb'
  have hdeg : i%D < D := Nat.mod_lt _ hD
  have hidx : i = (l2wbvOuterIdx o*4^mid x hp+l2wbvChMask ch)*D+i%D := by
    rw [ho, hch, Nat.div_add_mod' (i/D) (4^mid x hp), Nat.div_add_mod' i D]
  have hmem := hroot ch o (i%D) hdeg
  have hlive : (((rb+1+i : ℕ)) : ℤ) ∈ live := by
    have := hspan ((1+i : ℕ) : ℤ) (by positivity) (by
      have hi' : i < l2wbvRootsSize x hp := hi
      have : (1+i : ℕ) < 1+l2wbvRootsSize x hp := by omega
      exact_mod_cast this)
    convert this using 1
    push_cast; ring
  refine ⟨hlive, ?_⟩
  have e : rb+1+i = rb+1+((l2wbvOuterIdx o*4^mid x hp+l2wbvChMask ch)*D+i%D) :=
    congrArg (rb+1+·) hidx
  rw [e, hmem]
  exact hb ch o _

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the window count and the clock/arena of one rare set
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_mod2 {k x : ℕ} (hx : x < 2*k) : (x < k → x % k = x) ∧ (k ≤ x → x % k = x-k) := by
  refine ⟨fun h => Nat.mod_eq_of_lt h, fun h => ?_⟩
  rw [Nat.mod_eq_sub_mod h]
  exact Nat.mod_eq_of_lt (by omega)

/-- The window has `W` sites on its axis. -/
theorem wb_win_cnt {k W t : ℕ} (ht : t < k) (hW : W ≤ k) :
    ((range k).filter fun q => (q+k-t)%k < W).card = W := by
  have key := Finset.card_nbij' (s := (range k).filter fun q => (q+k-t)%k < W) (t := range W)
    (fun q => (q+k-t)%k) (fun m => (m+t)%k) ?_ ?_ ?_ ?_
  · simpa using key
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
    exact hq.2
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm ⊢
    have h1 := wb_mod2 (k := k) (x := m+t) (by omega)
    have h2 := wb_mod2 (k := k) (x := (m+t)%k+k-t) (by omega)
    have h3 : (m+t)%k < k := Nat.mod_lt _ (by omega)
    refine ⟨h3, ?_⟩
    by_cases hc : m+t < k
    · rw [h1.1 hc]
      have : m+t+k-t = m+k := by omega
      have h4 := wb_mod2 (k := k) (x := m+k) (by omega)
      rw [show m+t+k-t = m+k by omega, h4.2 (by omega)]; omega
    · have := h1.2 (by omega)
      rw [this]
      have h4 := wb_mod2 (k := k) (x := m+t-k+k-t) (by omega)
      rw [show m+t-k+k-t = m by omega, (wb_mod2 (k := k) (x := m) (by omega)).1 (by omega)]
      omega
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq
    show ((q+k-t)%k+t)%k = q
    have h1 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases hc : q < t
    · rw [h1.1 (by omega)]
      have h2 := wb_mod2 (k := k) (x := q+k-t+t) (by omega)
      rw [show q+k-t+t = q+k by omega, (wb_mod2 (k := k) (x := q+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)]
      rw [show q+k-t-k+t = q by omega]
      exact (wb_mod2 (k := k) (x := q) (by omega)).1 hq.1
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_range] at hm
    show ((m+t)%k+k-t)%k = m
    have h1 := wb_mod2 (k := k) (x := m+t) (by omega)
    by_cases hc : m+t < k
    · rw [h1.1 hc]
      rw [show m+t+k-t = m+k by omega, (wb_mod2 (k := k) (x := m+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)]
      rw [show m+t-k+k-t = m by omega]
      exact (wb_mod2 (k := k) (x := m) (by omega)).1 (by omega)

theorem wb_half {k W t : ℕ} (ht : t < k) (hW : W ≤ k) :
    ∏ q ∈ range k, (if (q+k-t)%k < W then 2 else 4) = 2^W*4^(k-W) := by
  rw [Finset.prod_ite]
  have h1 := wb_win_cnt ht hW
  have h2 := Finset.card_filter_add_card_filter_not (s := range k) (fun q => (q+k-t)%k < W)
  rw [Finset.card_range] at h2
  simp only [Finset.prod_const, h1]
  congr 2
  omega

theorem wb_pow4 (a : ℕ) : 4^a = 2^(2*a) := by
  rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]

theorem wb_Q_eq {k W : ℕ} (hW : W ≤ k) : wbQ k W = 2^(4*k-W) := by
  unfold wbQ
  rw [wb_pow4]
  have : 2^(2*(2*k)) = 2^W*2^(4*k-W) := by rw [← pow_add]; congr 1; omega
  rw [this, Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num))]

theorem wb_reS_eq {k W : ℕ} (opp : Bool) {t : ℕ} (ht : t < k) (hW : W ≤ k) :
    wbPre (wbReS k W opp t) (2*k) = wbQ k W := by
  unfold wbPre
  rw [two_mul, Finset.prod_range_add, wb_Q_eq hW]
  have hA : ∀ q ∈ range k, wbReS k W opp t q =
      if opp = false then (if (q+k-t)%k < W then 2 else 4) else 4 := by
    intro q hq
    have hq := Finset.mem_range.1 hq
    unfold wbReS wbInWin wbJx wbAxQ
    cases opp <;> simp [hq, Nat.not_le.2 hq]
  have hB : ∀ q ∈ range k, wbReS k W opp t (k+q) =
      if opp = false then 4 else (if (q+k-t)%k < W then 2 else 4) := by
    intro q hq
    unfold wbReS wbInWin wbJx wbAxQ
    cases opp <;> simp
  rw [Finset.prod_congr rfl hA, Finset.prod_congr rfl hB]
  have h4 : ∏ q ∈ range k, (4:ℕ) = 4^k := by simp
  have hh := wb_half ht hW
  cases opp
  · simp only [if_true, h4, hh]
    rw [wb_pow4, wb_pow4, ← pow_add, ← pow_add]; congr 1; omega
  · simp only [Bool.true_eq_false, if_false, h4, hh]
    rw [wb_pow4, wb_pow4, ← pow_add, ← pow_add]; congr 1; omega

theorem wb_mix {n : ℕ} {R r s : ℕ → ℕ} (hr : ∀ p < n, r p ≤ R p) (hs : ∀ p < n, s p ≤ R p) {m : ℕ}
    (hm : m ≤ n) : wbPre s m*∏ p ∈ Ico m n, r p ≤ wbPre R n := by
  unfold wbPre
  rw [← Finset.prod_range_mul_prod_Ico R hm]
  refine Nat.mul_le_mul (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hs p ?_))
    (Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hr p ?_))
  · have := Finset.mem_range.1 hp; omega
  · have := Finset.mem_Ico.1 hp; omega

section Cost

variable {k W : ℕ} (opp : Bool) {t : ℕ} (J : ℕ → Bool)

theorem wbSite_le_reS (p : ℕ) :
    wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p ∧ wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := by
  rw [wbReS_eq k W opp t J p]
  have := wbCls_lt6 k W opp t J p
  generalize wbCls k W opp t J p = c at *
  interval_cases c <;> decide

theorem wbReS_le4 (p : ℕ) : wbReS k W opp t p ≤ 4 := by
  unfold wbReS; split_ifs <;> omega

theorem wb_K1 {k W : ℕ} (hW : 5*W ≤ k) : 12^k*(W+1) ≤ wbQ k W := by
  unfold wbQ
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by norm_num))]
  obtain ⟨r, rfl⟩ : ∃ r, k = 5*W+r := ⟨k-5*W, by omega⟩
  have h1 : W+1 ≤ 2^W := Nat.succ_le_of_lt Nat.lt_two_pow_self
  have h2 : 3^(5*W+r)*4^W ≤ 4^(5*W+r) := by
    calc 3^(5*W+r)*4^W = (3^5*4)^W*3^r := by rw [pow_add, pow_mul, mul_pow]; ring
      _ ≤ (4^5)^W*4^r := Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) _) (Nat.pow_le_pow_left (by norm_num) _)
      _ = 4^(5*W+r) := by rw [pow_add, pow_mul]
  have h3 : (W+1)*2^W ≤ 4^W := by
    calc (W+1)*2^W ≤ 2^W*2^W := Nat.mul_le_mul_right _ h1
      _ = 4^W := by rw [← mul_pow]; norm_num
  have e : 12^(5*W+r) = 4^(5*W+r)*3^(5*W+r) := by rw [← mul_pow]; norm_num
  calc 12^(5*W+r)*(W+1)*2^W = 12^(5*W+r)*((W+1)*2^W) := by ring
    _ ≤ 12^(5*W+r)*4^W := Nat.mul_le_mul_left _ h3
    _ = 4^(5*W+r)*(3^(5*W+r)*4^W) := by rw [e]; ring
    _ ≤ 4^(5*W+r)*4^(5*W+r) := Nat.mul_le_mul_left _ h2
    _ = 4^(2*(5*W+r)) := by rw [← pow_add]; congr 1; omega

theorem wbm_costD_done : stub_pi% @wbm_costD.stmt := by
  intro k W opp t J hk hW ht
  have hW' : W ≤ k := by omega
  have hE := wb_reS_eq (k := k) (W := W) opp ht hW'
  have hbound : ∀ p < 2*k, wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p ∧
      wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p _ => wbSite_le_reS opp J p
  have hr : ∀ p < 2*k, wbRin (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p hp => (hbound p hp).1
  have hs : ∀ p < 2*k, wbRout (wbCls k W opp t J p) ≤ wbReS k W opp t p := fun p hp => (hbound p hp).2
  have hQ := wbm_Q_ge k W hW'
  have hkQ : k ≤ wbQ k W := le_trans (Nat.lt_pow_self (by norm_num)).le hQ
  have hQ16 : wbQ k W ≤ 16^k := by
    unfold wbQ
    refine le_trans (Nat.div_le_self _ _) ?_
    rw [pow_mul]; norm_num
  have hpre := wbSite_preRin (k := k) (W := W) opp t J
  have hK1 := wb_K1 hW
  refine ⟨?_, ?_, hE, ?_⟩
  · have h12 : 1 ≤ 12^k := Nat.one_le_pow _ _ (by norm_num)
    have : (wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(W+1) ≤ 2*(wbQ k W+1) := by
      calc _ ≤ (12^k+1)*(W+1) := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (2*12^k)*(W+1) := Nat.mul_le_mul_right _ (by omega)
        _ = 2*(12^k*(W+1)) := by ring
        _ ≤ 2*(wbQ k W+1) := by omega
    calc _ = ((wbPre (fun p => wbRin (wbCls k W opp t J p)) (2*k)+1)*(W+1))*(2*k+1) := by ring
      _ ≤ (2*(wbQ k W+1))*(2*k+1) := Nat.mul_le_mul_right _ this
      _ = _ := by ring
  · unfold wbYCost
    have hterm : ∀ m ∈ range (2*k), wbPre (fun p => wbRout (wbCls k W opp t J p)) (m+1)*
        ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p) ≤ 4*wbQ k W := by
      intro m hm
      have hm := Finset.mem_range.1 hm
      rw [wbPre_succ, mul_assoc]
      have e1 := wb_mix (n := 2*k) hr hs (m := m) hm.le
      calc _ = (fun p => wbRout (wbCls k W opp t J p)) m*(wbPre (fun p => wbRout (wbCls k W opp t J p)) m*
              ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p)) := by ring
        _ ≤ 4*wbPre (wbReS k W opp t) (2*k) := by
            refine Nat.mul_le_mul ?_ e1
            exact le_trans (hs m hm) (wbReS_le4 opp m)
        _ = _ := by rw [hE]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hA : 2*k*(4*wbQ k W) ≤ (2*k+1)*(4*wbQ k W) := Nat.mul_le_mul_right _ (by omega)
    have hB : (2*k+1)*(2*k+1) ≤ (2*k+1)*(4*wbQ k W+8) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [hsum, hA, hB]
  · unfold wbYSpan wbYOut wbYSz
    have hterm : ∀ m ∈ range (2*k), wbPre (fun p => wbRout (wbCls k W opp t J p)) m*
        ∏ p ∈ Ico m (2*k), wbRin (wbCls k W opp t J p) ≤ wbQ k W := by
      intro m hm
      have hm := Finset.mem_range.1 hm
      rw [← hE]
      exact wb_mix (n := 2*k) hr hs (m := m) hm.le
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    have hl : wbPre (fun p => wbRout (wbCls k W opp t J p)) (2*k) ≤ wbQ k W := by
      rw [← hE]
      have := wb_mix (n := 2*k) hr hs (m := 2*k) le_rfl
      simpa using this
    have h3 : 2*k*wbQ k W ≤ 2*k*16^k := Nat.mul_le_mul_left _ hQ16
    unfold wbArD
    nlinarith [hsum, hl, h3, hQ16]

end Cost

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the window sites and the anchors
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_cyc {k W t q : ℕ} (ht : t < k) (hq : q < k) (hW : W ≤ k) :
    (∃ j < W, (t+j)%k = q) ↔ (q+k-t)%k < W := by
  constructor
  · rintro ⟨j, hj, hjq⟩
    have h1 := wb_mod2 (k := k) (x := t+j) (by omega)
    have h2 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases h : t+j < k
    · have := h1.1 h
      have h3 : q+k-t = j+k := by omega
      rw [h3] at h2 ⊢
      have h4 := wb_mod2 (k := k) (x := j+k) (by omega)
      rw [h4.2 (by omega)]; omega
    · have := h1.2 (by omega)
      have h3 : q+k-t = j := by omega
      rw [h3, (wb_mod2 (k := k) (x := j) (by omega)).1 (by omega)]; exact hj
  · intro h
    refine ⟨(q+k-t)%k, h, ?_⟩
    have h2 := wb_mod2 (k := k) (x := q+k-t) (by omega)
    by_cases hc : q < t
    · rw [h2.1 (by omega)]
      have h4 := wb_mod2 (k := k) (x := t+(q+k-t)) (by omega)
      rw [h4.2 (by omega)]; omega
    · rw [h2.2 (by omega)]
      have h4 := wb_mod2 (k := k) (x := t+(q+k-t-k)) (by omega)
      rw [h4.1 (by omega)]; omega

theorem wb_mem_sites {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (i : Fin k ⊕ Fin k) :
    i ∈ selectorLowMixedCyclicSites hW opp t ↔ wbInWin k W opp t.val (wbSiteP i) = true := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  unfold selectorLowMixedCyclicSites
  rw [Finset.mem_map]
  change (∃ a ∈ (Finset.univ : Finset (Fin W)),
    selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW t a) = i) ↔ _
  rcases i with q | q <;> cases opp <;>
    simp [selectorLowCyclicAxis, selectorLowCyclicWindowIndex, wbInWin, wbSiteP, wbJx, wbAxQ,
      Fin.ext_iff, Fin.val_add]
  · have hq := q.isLt
    have hc := wb_cyc (k := k) (W := W) (t := t.val) (q := q.val) t.isLt hq hW
    simp only [show ¬ k ≤ q.val by omega, decide_false, true_and]
    rw [← hc]
    constructor
    · rintro ⟨a, h⟩; exact ⟨a, a.isLt, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩
  · intro h
    have := q.isLt
    have := of_decide_eq_true h; omega
  · have hq := q.isLt
    have hc := wb_cyc (k := k) (W := W) (t := t.val) (q := q.val) t.isLt hq hW
    rw [← hc]
    constructor
    · rintro ⟨a, h⟩; exact ⟨a, a.isLt, h⟩
    · rintro ⟨j, hj, h⟩; exact ⟨⟨j, hj⟩, h⟩

/-- The label code of site `i` of a key. -/
def wbEd {k : ℕ} (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin (k+k)) : ℕ :=
  (if (κ (finSumFinEquiv.symm i)).1 then 1 else 0)+(if (κ (finSumFinEquiv.symm i)).2 then 2 else 0)

/-- The emit digit of site `i` of a key. -/
def wbDd (k W : ℕ) (opp : Bool) (t : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin (k+k)) : ℕ :=
  if wbInWin k W opp t i.val then (if lowWindowMixedPair κ (finSumFinEquiv.symm i) then 1 else 0)
  else wbEd κ i

theorem wb_symm_cases {k : ℕ} (i : Fin (k+k)) :
    (i.val < k ∧ ∃ q : Fin k, finSumFinEquiv.symm i = Sum.inl q ∧ q.val = i.val) ∨
    (k ≤ i.val ∧ ∃ q : Fin k, finSumFinEquiv.symm i = Sum.inr q ∧ k+q.val = i.val) := by
  have h := congrArg Fin.val (finSumFinEquiv.apply_symm_apply i)
  rcases hs : finSumFinEquiv.symm i with q | q
  · rw [hs] at h
    left
    simp at h
    refine ⟨by omega, q, rfl, h⟩
  · rw [hs] at h
    right
    simp at h
    refine ⟨by omega, q, rfl, by omega⟩

theorem wb_site_d {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (i : Fin (k+k)) :
    wbDd k W opp t.val κ i < wbReS k W opp t.val i.val ∧
      wbDd k W opp t.val κ i*(wbCmS k W opp t.val i.val/4^i.val) = wbEd κ i := by
  have h4 : 0 < 4^i.val := Nat.pow_pos (by norm_num)
  have hdiv : wbCmS k W opp t.val i.val/4^i.val =
      (if wbInWin k W opp t.val i.val ∧ k ≤ i.val then 2 else 1) := by
    unfold wbCmS; rw [Nat.mul_div_cancel _ h4]
  rw [hdiv]
  unfold wbDd wbReS
  by_cases hw : wbInWin k W opp t.val i.val = true
  · have hmem := (wb_mem_sites hW opp t (finSumFinEquiv.symm i)).2 (by
      rcases wb_symm_cases i with ⟨_, q, hq, hqi⟩ | ⟨_, q, hq, hqi⟩ <;> rw [hq] <;> simpa [wbSiteP, hqi] using hw)
    simp only [hw, if_true, true_and, and_true, decide_true]
    unfold wbEd
    rcases wb_symm_cases i with ⟨hlt, q, hq, hqi⟩ | ⟨hge, q, hq, hqi⟩
    · rw [hq] at hmem
      have := (hκ q).1 hmem
      simp only [hq, lowWindowMixedPair, this, if_neg (show ¬ k ≤ i.val by omega)]
      split_ifs <;> first | omega | simp_all | contradiction
    · rw [hq] at hmem
      have := (hκ q).2 hmem
      simp only [hq, lowWindowMixedPair, this, if_pos hge]
      split_ifs <;> first | omega | simp_all | contradiction
  · have hw' : wbInWin k W opp t.val i.val = false := by simpa using hw
    simp only [hw', Bool.false_eq_true, if_false, false_and]
    unfold wbEd
    split_ifs <;> omega

theorem wbm_anchor_done : stub_pi% @wbm_anchor.stmt := by
  intro k W _ hW opp t κ hκ
  have hsite := wb_site_d hW opp t κ hκ
  set D : ℕ → ℕ := fun p => if h : p < k+k then wbDd k W opp t.val κ ⟨p,h⟩ else 0 with hD
  have hDv : ∀ i : Fin (k+k), D i.val = wbDd k W opp t.val κ i := by
    intro i; simp only [hD, dif_pos i.isLt]
  have hemit : wbEmitIdx k W opp t.val κ = ∑ p ∈ range (2*k), D p*wbPre (wbReS k W opp t.val) p := by
    rw [two_mul, ← Fin.sum_univ_eq_sum_range (fun p => D p*wbPre (wbReS k W opp t.val) p) (k+k)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hDv]; rfl
  have hlt : ∀ p < 2*k, D p < wbReS k W opp t.val p := by
    intro p hp
    have := (hsite ⟨p, by omega⟩).1
    rw [← hDv ⟨p, by omega⟩] at this; exact this
  obtain ⟨hbd, hdig⟩ := wbDigSum (R := wbReS k W opp t.val) D (2*k) hlt
  rw [← hemit] at hbd hdig
  refine ⟨hbd, ?_⟩
  unfold wbCode wbLin l2wKeyCode
  rw [two_mul] at hdig ⊢
  rw [← Fin.sum_univ_eq_sum_range (fun p => wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p*
    wbCmS k W opp t.val p) (k+k)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hdig i.val (by omega), hDv]
  have h4 : 0 < 4^i.val := Nat.pow_pos (by norm_num)
  have hc : wbCmS k W opp t.val i.val = (wbCmS k W opp t.val i.val/4^i.val)*4^i.val := by
    unfold wbCmS; rw [Nat.mul_div_cancel _ h4]
  rw [hc, ← mul_assoc, (hsite i).2]
  rfl

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the channel of a rank (mask, axis, budget)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_siteBit_symm {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) :
    l2wbvSiteBit ((selectorLowGradedSiteRank M).symm m) = m.val := by
  rcases hs : (selectorLowGradedSiteRank M).symm m with q | q
  · have := (l2wc_siteRank_inl m q).1 hs
    simp [l2wbvSiteBit, this]
  · have := (l2wc_siteRank_inr m q).1 hs
    simp [l2wbvSiteBit, this]

theorem wbm_channel_done : stub_pi% @wbm_channel.stmt := by
  intro x _ hp plan side a' g u ha hg hu
  set M := mid x hp with hM
  set cut := selectorLowFullFoldCutoff M with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  have hS := l2wc_sites M
  have hj2 : a' ≤ 2*M := by have := l2wc_cutoff_le M; omega
  have hjS : a' ≤ Fintype.card (LowRunSite M) := by rw [hS]; exact hj2
  have ht' : g < (Fintype.card (LowRunSite M)).choose a' := by rw [hS]; exact hg
  let lr := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length)).symm ⟨u,hu⟩
  let e : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length :=
    (selectorLowGradedChannel M cut ⟨⟨a',ha⟩,⟨g,ht'⟩⟩,lr.1,lr.2)
  have hRank : ((l2Rank x hp plan) e).val = (l2wcPre (2*M) a'+g)*T+u := by
    have h1 : (finProdFinEquiv (lr.1,lr.2)).val = u := by
      simp only [lr,Prod.mk.eta,Equiv.apply_symm_apply]
    have h2 := l2wc_rank_val (M := M) (cutoff := cut) (sL := plan.shiftsL.length)
      (sR := plan.shiftsR.length) ⟨a',ha⟩ ⟨g,ht'⟩ lr.1 lr.2
    rw [h1] at h2
    change ((selectorLowGradedCopyRank M cut plan.shiftsL.length plan.shiftsR.length) e).val = _
    rw [h2]
    unfold l2wcPre
    simp only [hS]
    rfl
  have hc : (l2wcPre (2*M) a'+g)*T+u < l2Copies x hp plan := hRank ▸ ((l2Rank x hp plan) e).isLt
  have hsymm : (l2Rank x hp plan).symm ⟨_,hc⟩ = e := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hRank.symm
  let sites : Fin (Fintype.card (LowRunSite M)) ≃ ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  set ch := ((l2Rank x hp plan).symm ⟨_,hc⟩).1.val with hch
  have hch' : ch = (selectorSubsetPackedRoute sites a' ⟨g,ht'⟩).val := by
    rw [hch,hsymm]; rfl
  set a := (selectorSubsetSequence hjS g).coords with ha_def
  have hav := (selectorSubsetSequence hjS g).coords_valid
  have hmem : ∀ s, s ∈ ch ↔ ∃ i : Fin a', (selectorLowGradedSiteRank M).symm
      ⟨a i.val,hav.1 i.val i.isLt⟩ = s := by
    intro s
    rw [hch',selectorSubsetPackedRoute_mem_coords sites hjS ⟨g,ht'⟩ s]
    rfl
  have hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < a', a i = q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < a', a i = M+q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inr]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hmono : ∀ i i', i < i' → i' < a' → a i < a i' := hav.2
  have haS : ∀ i < a', a i < M+M := fun i hi => by
    have := hav.1 i hi; change a i < Fintype.card (LowRunSite M) at this; omega
  have hco : wbChCo (2*M) a' g = a := by
    unfold wbChCo
    rw [dif_pos hj2, ha_def]
    exact (l2wc_seq_congr hS hjS hj2 g).symm
  have hA : wbCntN M a' (wbChCo (2*M) a' g) = ((Finset.range a').filter fun i => a i < M).card := by
    unfold wbCntN; rw [hco]
  have hcnt : ((Finset.range a').filter fun i => a i < M).card +
      ((Finset.range a').filter fun i => ¬ a i < M).card = a' := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range a') (fun i => a i < M)
    rwa [Finset.card_range] at this
  have hL := l2wc_count_left a hmono ch hl
  have hR := l2wc_count_right a hmono haS ch hr
  rw [← hA] at hL hcnt
  set A := wbCntN M a' (wbChCo (2*M) a' g) with hAdef
  have hRc : (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card = a'-A := by rw [hR]; exact Nat.eq_sub_of_add_eq' hcnt
  have hu0 : selectorLowChannelAxisUsed false false ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hu1 : selectorLowChannelAxisUsed false true ch = a'-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu2 : selectorLowChannelAxisUsed true false ch = a'-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu3 : selectorLowChannelAxisUsed true true ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hchan : l2wbvoChan x hp plan ((l2wcPre (2*M) a'+g)*T+u) = ch := by
    unfold l2wbvoChan; rw [dif_pos hc]
  have hopp : l2wbvoOpp x hp plan side ((l2wcPre (2*M) a'+g)*T+u) =
      selectorLowCyclicChannelAxis side ch := by
    unfold l2wbvoOpp; rw [hchan]
  refine ⟨?_, ?_, ?_⟩
  · rw [hchan]
    unfold l2wbvChMask wbChMask
    rw [hco]
    symm
    refine Finset.sum_bij (fun i hi => (selectorLowGradedSiteRank M).symm
        ⟨a i, hav.1 i (Finset.mem_range.1 hi)⟩) ?_ ?_ ?_ ?_
    · intro i hi
      exact (hmem _).2 ⟨⟨i, Finset.mem_range.1 hi⟩, rfl⟩
    · intro i hi i' hi' h
      have := congrArg (selectorLowGradedSiteRank M) h
      simp only [Equiv.apply_symm_apply, Fin.mk.injEq] at this
      exact l2wc_inj hmono (Finset.mem_range.1 hi) (Finset.mem_range.1 hi') this
    · intro s hs
      obtain ⟨i, hi⟩ := (hmem s).1 hs
      exact ⟨i.val, Finset.mem_range.2 i.isLt, hi⟩
    · intro i hi
      rw [wb_siteBit_symm]
  · rw [hopp]
    unfold wbChOpp wbOpp selectorLowCyclicChannelAxis
    rw [← hAdef]
    cases side
    · rw [hu0, hu1]; simp
    · rw [hu2, hu3]; simp
  · unfold l2wbvoRem wbChRem wbRemOf
    rw [hchan, hopp, selectorLowCyclicChannelAxis_used]
    rw [← hAdef]
    cases side
    · rw [hu0, hu1]
    · rw [hu2, hu3, max_comm]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the rare set of a window coordinate
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_jx_axis {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (start : Fin k) (j' : Fin W) :
    wbJx k start.val (wbSiteP (selectorLowCyclicAxis opp
      (selectorLowCyclicWindowIndex hW start j'))) = j'.val := by
  have hk := start.isLt
  have hj := j'.isLt
  have hv : (selectorLowCyclicWindowIndex hW start j').val = (start.val+j'.val)%k := by
    unfold selectorLowCyclicWindowIndex
    simp [Fin.val_add]
  have hs := (selectorLowCyclicWindowIndex hW start j').isLt
  generalize (selectorLowCyclicWindowIndex hW start j') = s at hv hs
  have h1 := wb_mod2 (k := k) (x := start.val+j'.val) (by omega)
  have key : (s.val+k-start.val)%k = j'.val := by
    have h2 := wb_mod2 (k := k) (x := s.val+k-start.val) (by omega)
    by_cases hc : start.val+j'.val < k
    · rw [h1.1 hc] at hv
      rw [show s.val+k-start.val = j'.val+k by omega, (wb_mod2 (k := k) (x := j'.val+k) (by omega)).2 (by omega)]
      omega
    · rw [h1.2 (by omega)] at hv
      rw [show s.val+k-start.val = j'.val by omega, (wb_mod2 (k := k) (x := j'.val) (by omega)).1 (by omega)]
  cases opp
  · simp only [selectorLowCyclicAxis, wbSiteP, Bool.false_eq_true, if_false, Sum.elim_inl, wbJx, wbAxQ]
    rw [if_pos hs]; exact key
  · simp only [selectorLowCyclicAxis, wbSiteP, if_true, Sum.elim_inr, wbJx, wbAxQ]
    rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact key

theorem wb_coord_core {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (start : Fin k) {j q : ℕ}
    (hq : q < W.choose j) (i : Fin k ⊕ Fin k) :
    i ∈ (selectorSubsetPackedRoute (l2wSiteDecode hW opp start) j ⟨q,hq⟩).val.map
        (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW opp start ∧
        wbJof W j q (wbJx k start.val (wbSiteP i)) = true := by
  have hjW : j ≤ W := by
    by_contra h
    rw [Nat.choose_eq_zero_of_lt (by omega)] at hq; omega
  have hseq := (selectorSubsetSequence hjW q).coords_valid
  have hJ : wbJof W j q (wbJx k start.val (wbSiteP i)) = true ↔
      ∃ ii < j, (selectorSubsetSequence hjW q).coords ii = wbJx k start.val (wbSiteP i) := by
    unfold wbJof wbChCo
    rw [dif_pos hjW]
    simp [Finset.mem_range]
  rw [hJ, Finset.mem_map]
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ii, hii⟩ := (selectorSubsetPackedRoute_mem_coords (l2wSiteDecode hW opp start) hjW
      ⟨q,hq⟩ a).1 ha
    have hai : a.val = selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start
        ⟨(selectorSubsetSequence hjW q).coords ii.val, hseq.1 ii.val ii.isLt⟩) := by
      rw [← hii]; rfl
    refine ⟨a.property, ii.val, ii.isLt, ?_⟩
    rw [hai, wb_jx_axis]
  · rintro ⟨hmem, ii, hii, hco⟩
    have hmem' := hmem
    unfold selectorLowMixedCyclicSites at hmem'
    rw [Finset.mem_map] at hmem'
    obtain ⟨j', _, hj'⟩ := hmem'
    have hj'' : selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start j') = i := hj'
    have hjx : wbJx k start.val (wbSiteP i) = j'.val := by rw [← hj'']; exact wb_jx_axis hW opp start j'
    rw [hjx] at hco
    refine ⟨⟨i, hmem⟩, ?_, rfl⟩
    refine (selectorSubsetPackedRoute_mem_coords (l2wSiteDecode hW opp start) hjW ⟨q,hq⟩ _).2
      ⟨⟨ii, hii⟩, ?_⟩
    apply Subtype.ext
    change selectorLowCyclicAxis opp (selectorLowCyclicWindowIndex hW start
        ⟨(selectorSubsetSequence hjW q).coords ii, _⟩) = i
    rw [← hj'']
    congr 3

theorem wbm_coord_done : stub_pi% @wbm_coord.stmt := by
  intro x _ hp _ hW G hs j q hj hq hc i
  have hjc : j < l2wCapOf x hp G.rem+1 := by omega
  have hsig : finSigmaFinEquiv.symm ⟨l2wcPre (l2Win x hp) j+q, hc⟩ =
      (⟨⟨j, hjc⟩, ⟨q, hq⟩⟩ : Σ j : Fin (l2wCapOf x hp G.rem+1), Fin ((l2Win x hp).choose j.val)) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [finSigmaFinEquiv_apply]
    simp only [l2wcPre, Fin.coe_castLE]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (l2Win x hp).choose i) j]
  have hco : (l2wCoord x hp hW G ⟨_, hc⟩).val =
      (selectorSubsetPackedRoute (l2wSiteDecode hW G.opp (l2wStart x hp G)) j ⟨q, hq⟩).val := by
    have e1 : l2wCoord x hp hW G ⟨_, hc⟩ =
        (@l2wGraded {u // l2wInside x hp hW G u} (Finset.Subtype.fintype _) _ _
          (l2wSiteDecode hW G.opp (l2wStart x hp G)) (l2wCapOf x hp G.rem))
          (finSigmaFinEquiv.symm ⟨_, hc⟩) := rfl
    rw [e1, hsig]
    rfl
  rw [hco]
  have : (l2wStart x hp G).val = G.start := Nat.mod_eq_of_lt hs
  have h2 := wb_coord_core hW G.opp (l2wStart x hp G) hq i
  rw [this] at h2
  exact h2

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the per-site factors of the contraction
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
  (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

/-- The output digit of site `i`. -/
def wbOd (W : ℕ) (κ : Fin k ⊕ Fin k → Bool × Bool) (i : Fin k ⊕ Fin k) : ℕ :=
  if i ∈ Jset then 0 else wbDd k W opp t.val κ (finSumFinEquiv i)

theorem wbSiteP_eq (i : Fin k ⊕ Fin k) : wbSiteP i = (finSumFinEquiv i).val := by
  rcases i with q | q <;> simp [wbSiteP, Nat.add_comm]

theorem wb_cls_eq
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (i : Fin k ⊕ Fin k) :
    wbCls k W opp t.val Jf (wbSiteP i) =
      (if i ∈ Jset then 4 else if i ∈ selectorLowMixedCyclicSites hW opp t then 2 else 0) +
        (match i with | .inl _ => 0 | .inr _ => 1) := by
  have hm := wb_mem_sites hW opp t i
  have hj := hJ i
  unfold wbCls
  rcases i with q | q
  · have hp : wbSiteP (Sum.inl q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_pos hp]
    by_cases hw : wbInWin k W opp t.val (wbSiteP (Sum.inl q)) = true
    · by_cases hjf : Jf (wbJx k t.val (wbSiteP (Sum.inl q))) = true
      · have : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset := hj.2 ⟨hm.2 hw, hjf⟩
        simp [hw, hjf, this]
      · have : (Sum.inl q : Fin k ⊕ Fin k) ∉ Jset := fun h => hjf (hj.1 h).2
        simp [hw, hjf, this, hm.2 hw]
    · have h1 : (Sum.inl q : Fin k ⊕ Fin k) ∉ Jset := fun h => hw (hm.1 (hj.1 h).1)
      have h2 : (Sum.inl q : Fin k ⊕ Fin k) ∉ selectorLowMixedCyclicSites hW opp t := fun h => hw (hm.1 h)
      simp [hw, h1, h2]
  · have hp : ¬ wbSiteP (Sum.inr q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_neg hp]
    by_cases hw : wbInWin k W opp t.val (wbSiteP (Sum.inr q)) = true
    · by_cases hjf : Jf (wbJx k t.val (wbSiteP (Sum.inr q))) = true
      · have : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset := hj.2 ⟨hm.2 hw, hjf⟩
        simp [hw, hjf, this]
      · have : (Sum.inr q : Fin k ⊕ Fin k) ∉ Jset := fun h => hjf (hj.1 h).2
        simp [hw, hjf, this, hm.2 hw]
    · have h1 : (Sum.inr q : Fin k ⊕ Fin k) ∉ Jset := fun h => hw (hm.1 (hj.1 h).1)
      have h2 : (Sum.inr q : Fin k ⊕ Fin k) ∉ selectorLowMixedCyclicSites hW opp t := fun h => hw (hm.1 h)
      simp [hw, h1, h2]

theorem wb_factor
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (i : Fin k ⊕ Fin k) (a : LowWindowLetter i)
    (hlo : wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ a.val)
    (hhi : a.val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i))) :
    wbMat (wbCls k W opp t.val Jf (wbSiteP i)) (wbOd opp t Jset W κ i)
        (a.val-wbLo (wbCls k W opp t.val Jf (wbSiteP i))) = l2wbvoFactor hW opp t Jset κ i a := by
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  obtain ⟨c, hcl⟩ : ∃ c, wbCls k W opp t.val Jf (wbSiteP i) = c := ⟨_, rfl⟩
  rw [hcl] at hc hlo hhi ⊢
  unfold wbOd l2wbvoFactor
  rcases i with q | q
  · by_cases hJm : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at hhi hlo
      have : av = 3 := by omega
      subst this
      simp [wbMat, lowWindowMixedBasis, lowWindowNormalBasis]
    · by_cases hs : (Sum.inl q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at hhi hlo
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin k)).val = true := by
          rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
        unfold wbDd
        rw [if_pos hin]
        simp only [Equiv.symm_apply_apply]
        generalize lowWindowMixedPair κ (Sum.inl q) = b
        interval_cases av <;> cases b <;>
          simp [wbMat, lowWindowMixedBasis, lowWindowNormalBasis, wbLo, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inl q : Fin k ⊕ Fin k)).val = false := by
          rw [← wbSiteP_eq]
          by_contra h
          exact hs ((wb_mem_sites hW opp t _).2 (by simpa using h))
        simp only [wbOd, hJm, if_false, wbDd, hin, Bool.false_eq_true, wbEd, Equiv.symm_apply_apply]
        obtain ⟨av, hav⟩ := a
        simp only [lowWindowMixedWeight, wbLo]
        norm_num at hav ⊢
        generalize κ (Sum.inl q) = lab
        obtain ⟨b1, b2⟩ := lab
        interval_cases av <;> cases b1 <;> cases b2 <;>
          simp [wbMat, alignedNormalForm, Fin.ext_iff]
  · by_cases hJm : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at hhi hlo
      have : av = 2 := by omega
      subst this
      simp [wbMat, lowWindowMixedBasis, lowWindowOppositeBasis]
    · by_cases hs : (Sum.inr q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at hhi hlo
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inr q : Fin k ⊕ Fin k)).val = true := by
          rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
        unfold wbDd
        rw [if_pos hin]
        simp only [Equiv.symm_apply_apply]
        generalize lowWindowMixedPair κ (Sum.inr q) = b
        interval_cases av <;> cases b <;>
          simp [wbMat, lowWindowMixedBasis, lowWindowOppositeBasis, wbLo, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        have hin : wbInWin k W opp t.val (finSumFinEquiv (Sum.inr q : Fin k ⊕ Fin k)).val = false := by
          rw [← wbSiteP_eq]
          by_contra h
          exact hs ((wb_mem_sites hW opp t _).2 (by simpa using h))
        simp only [wbOd, hJm, if_false, wbDd, hin, Bool.false_eq_true, wbEd, Equiv.symm_apply_apply]
        obtain ⟨av, hav⟩ := a
        simp only [lowWindowMixedWeight, wbLo]
        norm_num at hav ⊢
        generalize κ (Sum.inr q) = lab
        obtain ⟨b1, b2⟩ := lab
        interval_cases av <;> cases b1 <;> cases b2 <;>
          simp [wbMat, alignedOppositeForm, Fin.ext_iff]

theorem wb_factor_zero
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (i : Fin k ⊕ Fin k) (a : LowWindowLetter i)
    (h : ¬ (wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ a.val ∧
      a.val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i)))) :
    l2wbvoFactor hW opp t Jset κ i a = 0 := by
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  obtain ⟨c, hcl⟩ : ∃ c, wbCls k W opp t.val Jf (wbSiteP i) = c := ⟨_, rfl⟩
  rw [hcl] at hc h
  unfold l2wbvoFactor
  rcases i with q | q
  · by_cases hJm : (Sum.inl q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at h
      have : av ≠ 3 := by omega
      simp [lowWindowMixedBasis, lowWindowNormalBasis, Fin.ext_iff, this]
    · by_cases hs : (Sum.inl q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h
        generalize lowWindowMixedPair κ (Sum.inl q) = b
        cases b <;> simp [lowWindowMixedBasis, lowWindowNormalBasis, Fin.ext_iff] <;> omega
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h hav
        omega
  · by_cases hJm : (Sum.inr q : Fin k ⊕ Fin k) ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      simp only [hJm, hs, if_true] at hc ⊢
      subst hc
      obtain ⟨av, hav⟩ := a
      norm_num [wbLo, wbRin] at h
      have : av ≠ 2 := by omega
      simp [lowWindowMixedBasis, lowWindowOppositeBasis, Fin.ext_iff, this]
    · by_cases hs : (Sum.inr q : Fin k ⊕ Fin k) ∈ selectorLowMixedCyclicSites hW opp t
      · simp only [hJm, hs, if_true, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h
        have : av = 2 := by
          have : av < 3 := hav
          omega
        subst this
        generalize lowWindowMixedPair κ (Sum.inr q) = b
        cases b <;> simp [lowWindowMixedBasis, lowWindowOppositeBasis, Fin.ext_iff]
      · simp only [hJm, hs, if_false] at hc ⊢
        subst hc
        obtain ⟨av, hav⟩ := a
        norm_num [wbLo, wbRin] at h hav
        omega

end Contr

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the digits of the emit index and the sign
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)

/-- The digits of the emit index of an anchor. -/
theorem wb_emit_dig
    (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false))
    (p : Fin (k+k)) :
    wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p.val = wbDd k W opp t.val κ p := by
  have hsite := wb_site_d hW opp t κ hκ
  set D : ℕ → ℕ := fun p => if h : p < k+k then wbDd k W opp t.val κ ⟨p,h⟩ else 0 with hD
  have hDv : ∀ i : Fin (k+k), D i.val = wbDd k W opp t.val κ i := by
    intro i; simp only [hD, dif_pos i.isLt]
  have hemit : wbEmitIdx k W opp t.val κ = ∑ p ∈ range (2*k), D p*wbPre (wbReS k W opp t.val) p := by
    rw [two_mul, ← Fin.sum_univ_eq_sum_range (fun p => D p*wbPre (wbReS k W opp t.val) p) (k+k)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hDv]; rfl
  have hlt : ∀ p < 2*k, D p < wbReS k W opp t.val p := by
    intro p hp
    have := (hsite ⟨p, by omega⟩).1
    rw [← hDv ⟨p, by omega⟩] at this; exact this
  obtain ⟨-, hdig⟩ := wbDigSum (R := wbReS k W opp t.val) D (2*k) hlt
  rw [← hemit] at hdig
  rw [← hDv p]
  exact hdig p.val (by omega)

variable (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

theorem wb_ym_dig (u p : ℕ) (hp : p < 2*k) :
    wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
      (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) u) p =
      (if 4 ≤ wbCls k W opp t.val Jf p then 0 else wbDig (wbReS k W opp t.val) u p) := by
  set d : ℕ → ℕ := fun p => if 4 ≤ wbCls k W opp t.val Jf p then 0
    else wbDig (wbReS k W opp t.val) u p with hd
  have hRe : ∀ p, 1 ≤ wbReS k W opp t.val p := by
    intro p; unfold wbReS; split_ifs <;> omega
  have hdl : ∀ p < 2*k, d p < wbRout (wbCls k W opp t.val Jf p) := by
    intro p _
    have hlt : wbDig (wbReS k W opp t.val) u p < wbReS k W opp t.val p := Nat.mod_lt _ (hRe p)
    rw [wbReS_eq k W opp t.val Jf p] at hlt
    have h6 := wbCls_lt6 k W opp t.val Jf p
    simp only [hd]
    unfold wbRout
    split_ifs at hlt ⊢ <;> omega
  have e : wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) u =
      ∑ p ∈ range (2*k), d p*wbPre (fun p => wbRout (wbCls k W opp t.val Jf p)) p := by
    unfold wbLin
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hd, wbYm]
    split_ifs <;> simp
  rw [e]
  exact (wbDigSum (R := fun p => wbRout (wbCls k W opp t.val Jf p)) d (2*k) hdl).2 p hp

theorem wb_sgn
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) :
    wbSgnG (2*k) (wbReS k W opp t.val) (wbSg k W opp t.val Jf) (wbEmitIdx k W opp t.val κ) =
      l2wbvoSgn Jset κ := by
  unfold wbSgnG l2wbvoSgn
  rw [two_mul, ← Fin.prod_univ_eq_prod_range
    (fun p => if wbSg k W opp t.val Jf p = 1 ∧ wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p = 1
      then (-1 : ℤ) else 1) (k+k)]
  rw [← Fintype.prod_equiv finSumFinEquiv
    (fun i : Fin k ⊕ Fin k => if i ∈ Jset then (if lowWindowMixedPair κ i then (-1 : ℤ) else 1) else 1)
    (fun p : Fin (k+k) => if wbSg k W opp t.val Jf p.val = 1 ∧
      wbDig (wbReS k W opp t.val) (wbEmitIdx k W opp t.val κ) p.val = 1 then (-1 : ℤ) else 1) ?_]
  · rw [Finset.prod_ite_mem Finset.univ Jset (fun i => if lowWindowMixedPair κ i then (-1 : ℤ) else 1)]
    simp
  · intro i
    have hc := wb_cls_eq hW opp t Jset Jf hJ i
    rw [wb_emit_dig hW opp t κ hκ, ← wbSiteP_eq]
    unfold wbSg
    rw [hc]
    by_cases hJm : i ∈ Jset
    · have hs := ((hJ _).1 hJm).1
      have hin : wbInWin k W opp t.val (finSumFinEquiv i).val = true := by
        rw [← wbSiteP_eq]; exact (wb_mem_sites hW opp t _).1 hs
      unfold wbDd
      rw [if_pos hin]
      simp only [hJm, Equiv.symm_apply_apply, if_true]
      rcases i with q | q <;> simp <;> split_ifs <;> simp_all
    · simp only [hJm, if_false]
      rcases i with q | q <;> simp <;> split_ifs <;> simp_all <;> omega

end Contr

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the owner check of the fill
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_owner {k W : ℕ} [NeZero k] (hW : W ≤ k) (rare : Fin k → Bool) (ρ : ℕ → Bool)
    (hρ : ∀ q : Fin k, ρ q.val = rare q) (t : Fin k) (rem : ℕ) :
    wbOwnerOk k W t.val rem ρ = true ↔
      ∃ h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem,
        selectorLowCyclicWindowOwner hW rare h = t := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hcnt : ∀ s : Fin k, wbWinCnt k W ρ s.val = selectorLowCyclicWindowCount hW rare s := by
    intro s
    unfold wbWinCnt selectorLowCyclicWindowCount
    rw [← Fin.sum_univ_eq_sum_range (fun j => if ρ ((s.val+j)%k) = true then 1 else 0) W]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hv : (selectorLowCyclicWindowIndex hW s j).val = (s.val+j.val)%k := by
      unfold selectorLowCyclicWindowIndex
      simp [Fin.val_add]
    have := hρ (selectorLowCyclicWindowIndex hW s j)
    rw [hv] at this
    rw [this]
  have htot : (∑ q ∈ range k, if ρ q = true then 1 else 0) = ∑ j : Fin k, if rare j then 1 else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun q => if ρ q = true then 1 else 0) k]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hρ j]
  unfold wbOwnerOk
  simp only [Bool.and_eq_true, decide_eq_true_iff, htot]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    have hs := selectorLowCyclicWindowOwner_spec hW rare h1
    obtain ⟨hs1, hs2⟩ := hs
    set o := selectorLowCyclicWindowOwner hW rare h1 with ho
    apply le_antisymm
    · by_contra hlt
      have hlt' : t < o := not_le.1 hlt
      have := hs2 t hlt'
      rw [← hcnt t] at this
      omega
    · by_contra hlt
      have hlt' : o < t := not_le.1 hlt
      have := h3 o.val hlt'
      rw [hcnt o] at this
      omega
  · rintro ⟨h, he⟩
    have hs := selectorLowCyclicWindowOwner_spec hW rare h
    obtain ⟨hs1, hs2⟩ := hs
    rw [he] at hs1 hs2
    refine ⟨⟨h, by rw [hcnt t]; exact hs1⟩, ?_⟩
    intro s hs'
    have := hs2 ⟨s, by omega⟩ hs'
    rw [← hcnt ⟨s, by omega⟩] at this
    exact this

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the letter words of the fill entries
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_letter_lt {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ)
    (i : Fin k ⊕ Fin k) :
    wbLo (wbCls k W opp t Jf (wbSiteP i)) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i) <
      Sum.elim (fun _ => 4) (fun _ => 3) i := by
  have h := (wbSite_letter (k := k) (W := W) opp t Jf (wbSiteP i) j).1
  rcases i with q | q
  · have hp : wbSiteP (Sum.inl q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_pos hp] at h
    simpa using (by omega : _ < 4)
  · have hp : ¬ wbSiteP (Sum.inr q : Fin k ⊕ Fin k) < k := by simp [wbSiteP]
    rw [if_neg hp] at h
    simpa using (by omega : _ < 3)

/-- The letter word of fill entry `j`. -/
def wbLetW {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) : LowRunOuterLetters k :=
  fun i => ⟨wbLo (wbCls k W opp t Jf (wbSiteP i)) +
    wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i), wb_letter_lt W opp t Jf j i⟩

theorem wbLetW_val {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) (i : Fin k ⊕ Fin k) :
    ((wbLetW W opp t Jf j i).val : ℕ) = wbLo (wbCls k W opp t Jf (wbSiteP i)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (wbSiteP i) := rfl

theorem wbSiteP_lt {k : ℕ} (i : Fin k ⊕ Fin k) : wbSiteP i < 2*k := by
  rcases i with q | q <;> simp [wbSiteP] <;> omega

theorem wbSiteP_surj {k : ℕ} {p : ℕ} (hp : p < 2*k) : ∃ i : Fin k ⊕ Fin k, wbSiteP i = p := by
  by_cases h : p < k
  · exact ⟨Sum.inl ⟨p, h⟩, by simp [wbSiteP]⟩
  · exact ⟨Sum.inr ⟨p-k, by omega⟩, by simp [wbSiteP]; omega⟩

theorem wbSiteP_inj {k : ℕ} {i i' : Fin k ⊕ Fin k} (h : wbSiteP i = wbSiteP i') : i = i' := by
  rcases i with q | q <;> rcases i' with q' | q' <;> simp [wbSiteP] at h
  · exact congrArg _ (Fin.ext h)
  · omega
  · omega
  · exact congrArg _ (Fin.ext h)

theorem wbLetW_inj {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) {j j' : ℕ}
    (hj : j < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k))
    (hj' : j' < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k))
    (h : wbLetW W opp t Jf j = (wbLetW W opp t Jf j' : LowRunOuterLetters k)) : j = j' := by
  have hR : ∀ p < 2*k, 1 ≤ wbRin (wbCls k W opp t Jf p) :=
    fun p _ => (wbRin_facts _ (wbCls_lt6 k W opp t Jf p)).1
  have hd : ∀ p < 2*k, wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p =
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j' p := by
    intro p hp
    obtain ⟨i, rfl⟩ := wbSiteP_surj (k := k) hp
    have := congrArg Fin.val (congrFun h i)
    rw [wbLetW_val, wbLetW_val] at this
    omega
  rw [← wbDigRec (2*k) j hR hj, ← wbDigRec (2*k) j' hR hj']
  exact Finset.sum_congr rfl (fun p hp => by rw [hd p (Finset.mem_range.1 hp)])

theorem wbLetW_surj {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool)
    (o : LowRunOuterLetters k)
    (hlo : ∀ i, wbLo (wbCls k W opp t Jf (wbSiteP i)) ≤ (o i).val)
    (hhi : ∀ i, (o i).val < wbLo (wbCls k W opp t Jf (wbSiteP i)) + wbRin (wbCls k W opp t Jf (wbSiteP i))) :
    ∃ j < wbPre (fun p => wbRin (wbCls k W opp t Jf p)) (2*k), wbLetW W opp t Jf j = o := by
  classical
  set dd : ℕ → ℕ := fun p => if h : ∃ i : Fin k ⊕ Fin k, wbSiteP i = p
    then (o h.choose).val - wbLo (wbCls k W opp t Jf p) else 0 with hdd
  have hdd' : ∀ i : Fin k ⊕ Fin k, dd (wbSiteP i) = (o i).val - wbLo (wbCls k W opp t Jf (wbSiteP i)) := by
    intro i
    have hex : ∃ i' : Fin k ⊕ Fin k, wbSiteP i' = wbSiteP i := ⟨i, rfl⟩
    simp only [hdd, dif_pos hex]
    have := wbSiteP_inj hex.choose_spec
    rw [this]
  have hlt : ∀ p < 2*k, dd p < wbRin (wbCls k W opp t Jf p) := by
    intro p hp
    obtain ⟨i, rfl⟩ := wbSiteP_surj (k := k) hp
    rw [hdd' i]
    have := hhi i; have := hlo i
    omega
  obtain ⟨hb, hdig⟩ := wbDigSum (R := fun p => wbRin (wbCls k W opp t Jf p)) dd (2*k) hlt
  refine ⟨_, hb, ?_⟩
  funext i
  apply Fin.ext
  rw [wbLetW_val, hdig _ (wbSiteP_lt i), hdd' i]
  have := hlo i
  omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the fill is the cyclic component
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

theorem wb_lsum_eq {k : ℕ} (W : ℕ) (opp : Bool) (t : ℕ) (Jf : ℕ → Bool) (j : ℕ) :
    wbLsum (2*k) (fun p => wbRin (wbCls k W opp t Jf p)) (fun p => wbLo (wbCls k W opp t Jf p))
      (wbOmega k) j = l2wbvOuterIdx (wbLetW W opp t Jf j : LowRunOuterLetters k) := by
  unfold wbLsum l2wbvOuterIdx
  rw [two_mul, Finset.sum_range_add]
  have e1 : ∀ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inl q)).val =
      wbLo (wbCls k W opp t Jf q.val) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j q.val := by
    intro q; rw [wbLetW_val]; simp [wbSiteP]
  have e2 : ∀ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inr q)).val =
      wbLo (wbCls k W opp t Jf (k+q.val)) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q.val) := by
    intro q; rw [wbLetW_val]; simp [wbSiteP]
  have h1 : ∑ p ∈ range k, (wbLo (wbCls k W opp t Jf p) + wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p) *
      wbOmega k p = ∑ q : Fin k, 3*(((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inl q)).val)*12^q.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun p => (wbLo (wbCls k W opp t Jf p) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j p) * wbOmega k p) k]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [e1]; unfold wbOmega; rw [if_pos q.isLt]; ring
  have h2 : ∑ q ∈ range k, (wbLo (wbCls k W opp t Jf (k+q)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q)) * wbOmega k (k+q) =
      ∑ q : Fin k, ((wbLetW W opp t Jf j : LowRunOuterLetters k) (Sum.inr q)).val*12^q.val := by
    rw [← Fin.sum_univ_eq_sum_range (fun q => (wbLo (wbCls k W opp t Jf (k+q)) +
      wbDig (fun p => wbRin (wbCls k W opp t Jf p)) j (k+q)) * wbOmega k (k+q)) k]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [e2]; unfold wbOmega; rw [if_neg (by omega), Nat.add_sub_cancel_left]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  ring

theorem wb_fill {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k) (rem : ℕ) (Jf : ℕ → Bool)
    (data : LowRunOuterLetters k → ℤ[X]) (deg : ℕ) (R : ℕ → ℤ)
    (hR : ∀ o, R (l2wbvOuterIdx o) = (data o).coeff deg) (j : ℕ) :
    wbFillG (2*k) k W t.val rem (if opp then k else 0) (if opp then 2 else 3)
        (fun p => wbRin (wbCls k W opp t.val Jf p)) (fun p => wbLo (wbCls k W opp t.val Jf p))
        (wbOmega k) R j =
      (selectorLowCyclicComponent (budget := rem) hW opp t data
        (wbLetW W opp t.val Jf j : LowRunOuterLetters k)).coeff deg := by
  unfold wbFillG selectorLowCyclicComponent
  dsimp only
  set o : LowRunOuterLetters k := wbLetW W opp t.val Jf j with ho
  set ρ : ℕ → Bool := fun q => decide ((fun p => wbLo (wbCls k W opp t.val Jf p)) (q+(if opp then k else 0)) +
    wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j (q+(if opp then k else 0)) = (if opp then 2 else 3))
    with hρd
  set rare : Fin k → Bool := fun i => decide (lowWindowMixedRare (selectorLowCyclicAxis opp i)
    (o (selectorLowCyclicAxis opp i))) with hrare
  have hρ : ∀ q : Fin k, ρ q.val = rare q := by
    intro q
    cases opp
    · simp only [hρd, hrare, ho, selectorLowCyclicAxis]
      simp only [Bool.false_eq_true, if_false, Nat.add_zero]
      refine decide_eq_decide.2 ?_
      show _ ↔ wbLetW W false t.val Jf j (Sum.inl q) = (3 : Fin 4)
      constructor
      · intro h; apply Fin.ext; rw [wbLetW_val]; simpa [wbSiteP] using h
      · intro h; have := congrArg Fin.val h; rw [wbLetW_val] at this; simpa [wbSiteP] using this
    · simp only [hρd, hrare, ho, selectorLowCyclicAxis]
      simp only [if_true]
      refine decide_eq_decide.2 ?_
      show _ ↔ wbLetW W true t.val Jf j (Sum.inr q) = (2 : Fin 3)
      constructor
      · intro h; apply Fin.ext; rw [wbLetW_val]; simpa [wbSiteP, Nat.add_comm] using h
      · intro h; have := congrArg Fin.val h; rw [wbLetW_val] at this; simpa [wbSiteP, Nat.add_comm] using this
  have hown := wb_owner hW rare ρ hρ t rem
  by_cases hok : wbOwnerOk k W t.val rem ρ = true
  · obtain ⟨h, he⟩ := hown.1 hok
    rw [if_pos hok, dif_pos h, if_pos he, wb_lsum_eq, hR]
  · rw [if_neg hok]
    have : ¬ ∃ h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem,
        selectorLowCyclicWindowOwner hW rare h = t := fun h => hok (hown.2 h)
    by_cases h : (∑ j : Fin k, if rare j then 1 else 0) ≤ rem
    · rw [dif_pos h, if_neg (fun he => this ⟨h, he⟩)]; simp
    · rw [dif_neg h]; simp

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: the main contraction identity
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial Finset

section Contr

variable {k W : ℕ} [NeZero k] (hW : W ≤ k) (opp : Bool) (t : Fin k)
  (Jset : Finset (Fin k ⊕ Fin k)) (Jf : ℕ → Bool)

theorem wb_prodA
    (hJ : ∀ i, i ∈ Jset ↔ i ∈ selectorLowMixedCyclicSites hW opp t ∧
      Jf (wbJx k t.val (wbSiteP i)) = true) (κ : Fin k ⊕ Fin k → Bool × Bool)
    (hκ : ∀ q : Fin k, (Sum.inl q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inl q)).2 = false) ∧
      (Sum.inr q ∈ selectorLowMixedCyclicSites hW opp t → (κ (.inr q)).1 = false)) (j : ℕ) :
    ∏ p ∈ range (2*k), wbMat (wbCls k W opp t.val Jf p)
        (wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
          (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) (wbEmitIdx k W opp t.val κ)) p)
        (wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j p) =
      ∏ i, l2wbvoFactor hW opp t Jset κ i (wbLetW W opp t.val Jf j i) := by
  set g : ℕ → ℤ := fun p => wbMat (wbCls k W opp t.val Jf p)
        (wbDig (fun p => wbRout (wbCls k W opp t.val Jf p))
          (wbLin (2*k) (wbReS k W opp t.val) (wbYm k W opp t.val Jf) (wbEmitIdx k W opp t.val κ)) p)
        (wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j p) with hg
  have e : ∏ p ∈ range (2*k), g p = ∏ p : Fin (k+k), g p.val := by
    rw [Fin.prod_univ_eq_prod_range g (k+k), two_mul]
  rw [e]
  refine (Fintype.prod_equiv finSumFinEquiv _ _ (fun i => ?_)).symm
  have hp : (finSumFinEquiv i).val < 2*k := by have := (finSumFinEquiv i).isLt; omega
  simp only [hg]
  rw [← wbSiteP_eq, wb_ym_dig opp t Jf _ _ (wbSiteP_lt i), wbSiteP_eq]
  have hd := wb_emit_dig hW opp t κ hκ (finSumFinEquiv i)
  rw [hd, ← wbSiteP_eq]
  have hc := wb_cls_eq hW opp t Jset Jf hJ i
  have hod : (if 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) then 0 else wbDd k W opp t.val κ (finSumFinEquiv i)) =
      wbOd opp t Jset W κ i := by
    unfold wbOd
    by_cases hJm : i ∈ Jset
    · have h4 : 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) := by
        rw [hc]; simp only [hJm, if_true]; omega
      rw [if_pos h4, if_pos hJm]
    · have h4 : ¬ 4 ≤ wbCls k W opp t.val Jf (wbSiteP i) := by
        rw [hc]; simp only [hJm, if_false]
        rcases i with q | q <;> split_ifs <;> simp
      rw [if_neg h4, if_neg hJm]
  rw [hod]
  have hlo : wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ (wbLetW W opp t.val Jf j i).val := by
    rw [wbLetW_val]; omega
  have hhi : (wbLetW W opp t.val Jf j i).val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) +
      wbRin (wbCls k W opp t.val Jf (wbSiteP i)) := by
    rw [wbLetW_val]
    have : wbDig (fun p => wbRin (wbCls k W opp t.val Jf p)) j (wbSiteP i) <
        wbRin (wbCls k W opp t.val Jf (wbSiteP i)) :=
      Nat.mod_lt _ (wbRin_facts _ (wbCls_lt6 k W opp t.val Jf _)).1
    omega
  have := wb_factor hW opp t Jset Jf hJ κ i (wbLetW W opp t.val Jf j i) hlo hhi
  rw [wbLetW_val, Nat.add_sub_cancel_left] at this
  exact this.symm

end Contr

theorem wbm_contr_done : stub_pi% @wbm_contr.stmt := by
  intro k W _ hW opp t rem Jset Jf hJ κ hκ data deg R hR
  have hsgn := wb_sgn hW opp t Jset Jf hJ κ hκ
  unfold wbVal
  dsimp only
  rw [hsgn]
  congr 1
  unfold wbYates l2wbvoContr
  refine Finset.sum_of_injOn (wbLetW W opp t.val Jf) ?_ ?_ ?_ ?_
  · intro j hj j' hj' h
    exact wbLetW_inj W opp t.val Jf (Finset.mem_range.1 hj) (Finset.mem_range.1 hj') h
  · intro j _
    exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro o _ ho
    by_cases hall : ∀ i, wbLo (wbCls k W opp t.val Jf (wbSiteP i)) ≤ (o i).val ∧
        (o i).val < wbLo (wbCls k W opp t.val Jf (wbSiteP i)) + wbRin (wbCls k W opp t.val Jf (wbSiteP i))
    · obtain ⟨j, hj, hjo⟩ := wbLetW_surj W opp t.val Jf o (fun i => (hall i).1) (fun i => (hall i).2)
      exact absurd ⟨j, Finset.mem_coe.2 (Finset.mem_range.2 hj), hjo⟩ ho
    · obtain ⟨i, hi⟩ := not_forall.1 hall
      have := wb_factor_zero hW opp t Jset Jf hJ κ i (o i) hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) this, zero_mul]
  · intro j _
    rw [wb_prodA hW opp t Jset Jf hJ κ hκ j, wb_fill hW opp t rem Jf data deg R hR j]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D0: the arithmetic of the site loop

The site loop runs two halves `s = 0, 1` (normal, opposite sites), `j < k` sites each, `p = s*k+j`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

/-- The class of a site from the half `s`, the opposite flag `ob`, the window index `jx`. -/
def wbD0Wc (s ob jx W : ℕ) (Jb : Bool) : ℕ :=
  if s = ob ∧ jx < W then (if Jb then 4 else 2) else 0

theorem wbD0_axQ {k s j : ℕ} (hs : s < 2) (hj : j < k) : wbAxQ k (s*k+j) = j := by
  unfold wbAxQ
  interval_cases s <;> simp [hj]

theorem wbD0_jx {k t s j : ℕ} (hs : s < 2) (hj : j < k) : wbJx k t (s*k+j) = (j+k-t)%k := by
  unfold wbJx; rw [wbD0_axQ hs hj]

theorem wbD0_win {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbInWin k W opp t (s*k+j) = (decide (s = if opp then 1 else 0) && decide ((j+k-t)%k < W)) := by
  unfold wbInWin
  rw [wbD0_jx hs hj]
  interval_cases s <;> cases opp <;> simp [hj]

theorem wbD0_cls {k W t s j : ℕ} {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) :
    wbCls k W opp t J (s*k+j) =
      wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) + s := by
  unfold wbCls
  rw [wbD0_win hs hj, wbD0_jx hs hj]
  unfold wbD0Wc
  interval_cases s <;> cases opp <;> simp [hj] <;> split_ifs <;> simp_all

theorem wbD0_reS {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbReS k W opp t (s*k+j) = if s = (if opp then 1 else 0) ∧ (j+k-t)%k < W then 2 else 4 := by
  unfold wbReS
  rw [wbD0_win hs hj]
  by_cases h : s = (if opp then 1 else 0) ∧ (j+k-t)%k < W <;> simp [h]

theorem wbD0_cmS {k W t s j : ℕ} {opp : Bool} (hs : s < 2) (hj : j < k) :
    wbCmS k W opp t (s*k+j) =
      (if s = (if opp then 1 else 0) ∧ (j+k-t)%k < W then 1+s else 1)*4^(s*k+j) := by
  unfold wbCmS
  rw [wbD0_win hs hj]
  interval_cases s <;> cases opp <;> simp [hj] <;> split_ifs <;> simp_all

theorem wbD0_omega {k s j : ℕ} (hs : s < 2) (hj : j < k) :
    wbOmega k (s*k+j) = (if s = 0 then 3 else 1)*12^j := by
  unfold wbOmega
  interval_cases s <;> simp [hj]

theorem wbD0_ym {k W t s j yp : ℕ} {opp : Bool} {J : ℕ → Bool}
    (hs : s < 2) (hj : j < k) (hyp : yp = wbPre (fun q => wbRout (wbCls k W opp t J q)) (s*k+j)) :
    wbYm k W opp t J (s*k+j) =
      if wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) = 4 then 0 else yp := by
  unfold wbYm
  rw [wbD0_cls hs hj, ← hyp]
  unfold wbD0Wc
  interval_cases s <;> simp <;> split_ifs <;> simp_all

theorem wbD0_sg {k W t s j : ℕ} {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) :
    wbSg k W opp t J (s*k+j) =
      if wbD0Wc s (if opp then 1 else 0) ((j+k-t)%k) W (J ((j+k-t)%k)) = 4 then 1 else 0 := by
  unfold wbSg
  rw [wbD0_cls hs hj]
  unfold wbD0Wc
  interval_cases s <;> simp <;> split_ifs <;> simp_all

/-- The values of the class registers. -/
theorem wbD0_rin (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbRin (wc+s) = if wc = 0 then 4-s else if wc = 2 then 2 else 1 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbRin]

theorem wbD0_rout (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbRout (wc+s) = if wc = 0 then 4 else if wc = 2 then 2 else 1 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbRout]

theorem wbD0_lo (wc s : ℕ) (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) :
    wbLo (wc+s) = if wc = 4 then 3-s else 0 := by
  rcases hwc with rfl | rfl | rfl <;> interval_cases s <;> simp [wbLo]

theorem wbD0_wc_cases (s ob jx W : ℕ) (Jb : Bool) :
    wbD0Wc s ob jx W Jb = 0 ∨ wbD0Wc s ob jx W Jb = 2 ∨ wbD0Wc s ob jx W Jb = 4 := by
  unfold wbD0Wc; split_ifs <;> simp

/-- Bound of a prefix product of radices `≤ 4`. -/
theorem wbD0_pre_le_pow (R : ℕ → ℕ) (h : ∀ q, R q ≤ 4) (p : ℕ) : wbPre R p ≤ 4^p := by
  unfold wbPre
  calc ∏ q ∈ range p, R q ≤ ∏ q ∈ range p, 4 := Finset.prod_le_prod' (fun q _ => h q)
    _ = 4^p := by simp

theorem wbD0_rout_le (c : ℕ) : wbRout c ≤ 4 := by unfold wbRout; split_ifs <;> omega

theorem wbD0_pre_succ (R : ℕ → ℕ) (p : ℕ) : wbPre R (p+1) = wbPre R p * R p := by
  unfold wbPre; rw [Finset.prod_range_succ]

theorem wbD0_mod_succ {k a : ℕ} (hk : 0 < k) :
    (if a%k+1 = k then 0 else a%k+1) = (a+1)%k := by
  have h1 : a%k < k := Nat.mod_lt _ hk
  have e : (a+1)%k = (a%k+1)%k := (Nat.mod_add_mod a k 1).symm
  rw [e]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

theorem wbD0_jx_succ {k t j : ℕ} (hk : 0 < k) (ht : t < k) :
    (if (j+k-t)%k+1 = k then 0 else (j+k-t)%k+1) = (j+1+k-t)%k := by
  rw [wbD0_mod_succ hk]
  congr 1; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D0: the site body

Registers: `0 k, 1 W, 2 ob, 3 t, 4 jf, 5 mt, 6 st, 7 s, 8 j, 9 jx, 10 sp, 11 pw4, 12 om12, 13 yp,
14 omul`, temporaries `15 rin, 16 rout, 17 lo, 18 re, 19 cm, 20 sg, 21 wc, 22 ym`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Safety side condition on a frame. -/
macro "d0safe" : tactic =>
  `(tactic| (simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, -abs_mul] <;> push_cast <;> omega))

/-- Value side condition on a frame. -/
macro "d0val" : tactic => `(tactic| (simp [Expr.val, Op.eval, frame] <;> push_cast <;> omega))

/-- Reads side condition on a frame. -/
macro "d0reads" : tactic => `(tactic| simp [OracleNativeExpressionReads])

/-- One assignment on a frame. -/
macro "d0set " z:term : tactic =>
  `(tactic| (refine IEnds.setToThen $z ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost] <;> omega) ?_
    <;> simp only [setLocal]))

/-- Defaults, then the classification. -/
def wbD0Class : Stmt :=
  .set 15 (k 4 -' v 7) ;; .set 16 (k 4) ;; .set 17 (k 0) ;; .set 18 (k 4) ;; .set 19 (k 1) ;;
  .set 20 (k 0) ;; .set 21 (k 0) ;;
  .ite (v 7 =' v 2)
    (.ite (v 9 <' v 1)
      (.ite (M (v 4 +' v 9) =' k 1)
        (.set 15 (k 1) ;; .set 16 (k 1) ;; .set 17 (k 3 -' v 7) ;; .set 18 (k 2) ;;
          .set 19 (k 1 +' v 7) ;; .set 20 (k 1) ;; .set 21 (k 4) ;; .skip)
        (.set 15 (k 2) ;; .set 16 (k 2) ;; .set 18 (k 2) ;; .set 19 (k 1 +' v 7) ;; .set 21 (k 2) ;; .skip))
      .skip)
    .skip

/-- The register list. -/
def wbD0Fr (k W ob t jf mt st s j jx sp pw4 om12 yp omul : ℕ) (a b c d e f g h : ℤ) : List ℤ :=
  [(k : ℤ), W, ob, t, jf, mt, st, s, j, jx, sp, pw4, om12, yp, omul, a, b, c, d, e, f, g, h]

def wbD0CIn (wc s : ℕ) : ℕ := if wc = 0 then 4-s else if wc = 2 then 2 else 1
def wbD0COut (wc : ℕ) : ℕ := if wc = 0 then 4 else if wc = 2 then 2 else 1
def wbD0CLo (wc s : ℕ) : ℕ := if wc = 4 then 3-s else 0
def wbD0CRe (wc : ℕ) : ℕ := if wc = 0 then 4 else 2
def wbD0CCm (wc s : ℕ) : ℕ := if wc = 0 then 1 else 1+s
def wbD0CSg (wc : ℕ) : ℕ := if wc = 4 then 1 else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem wbD0_class_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul : ℕ}
    {a b c d' e f g h : ℤ} {Jb : Bool} (hs : s < 2) (hob : ob < 2)
    (hJ : jx < W → μ (jf+jx) = if Jb then 1 else 0) (hL : jx < W → ((jf+jx : ℕ) : ℤ) ∈ r)
    (hsp : jx < W → jf+jx < lim.space) (hw16 : (16 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Class ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul a b c d' e f g h), μ⟩ r 100
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h) := by
  unfold wbD0Class wbD0Fr
  have hc4 : ((4 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc3 : ((3 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc2 : ((2 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc1 : ((1 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hc0 : ((0 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  d0set (((4 - s : ℕ)) : ℤ)
  d0set (4 : ℤ)
  d0set (0 : ℤ)
  d0set (4 : ℤ)
  d0set (1 : ℤ)
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have htn : ((jf : ℤ)+jx).toNat = jf+jx := by omega
  have hfin : ∀ σ' : State, ∀ l : List ℤ, σ'.loc = frame l → σ'.mem = μ →
      l = wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h →
      r = r → σ'.mem = μ ∧ σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CLo (wbD0Wc s ob jx W Jb) s) (wbD0CRe (wbD0Wc s ob jx W Jb))
        (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb)) (wbD0Wc s ob jx W Jb) h) := by
    intro σ' l h1 h2 h3 _; rw [← h3]; exact ⟨h2, h1⟩
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
    ?_ ?_ (by simp [Cond.cost, Expr.cost])
  · intro h1
    simp only [Cond.Holds, Expr.val, frame] at h1
    simp only [List.getD_cons_succ, List.getD_cons_zero] at h1
    have h1' : s = ob := by exact_mod_cast h1
    subst h1'
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      simp only [Cond.Holds, Expr.val, frame] at h2
      simp only [List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : jx < W := by exact_mod_cast h2
      have hJm : μ (jf+jx) = if Jb then 1 else 0 := hJ h2'
      have hsp' := hsp h2'
      refine IEnds.ite ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost])
      · simp [Cond.Safe, Expr.Safe, Expr.val, Op.eval, frame, Limits.Addr, abs_le, -abs_mul]
        omega
      · simp [OracleNativeConditionReads, OracleNativeExpressionReads, Expr.val, frame]
        exact_mod_cast hL h2'
      · intro h3
        simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero, Op.eval] at h3
        have h3' : μ (jf+jx) = 1 := by rw [← htn]; exact h3
        have hJb : Jb = true := by rw [hJm] at h3'; cases Jb <;> simp_all
        d0set (1 : ℤ)
        d0set (1 : ℤ)
        d0set (((3 - s : ℕ)) : ℤ)
        d0set (2 : ℤ)
        d0set (((1 + s : ℕ)) : ℤ)
        d0set (1 : ℤ)
        d0set (4 : ℤ)
        refine IEnds.skip ⟨rfl, rfl, ?_⟩
        have hwc : wbD0Wc s s jx W Jb = 4 := by simp [wbD0Wc, h2', hJb]
        simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
        simp
      · intro h3
        simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero, Op.eval] at h3
        have h3' : μ (jf+jx) ≠ 1 := by rw [← htn]; exact h3
        have hJb : Jb = false := by rw [hJm] at h3'; cases Jb <;> simp_all
        d0set (2 : ℤ)
        d0set (2 : ℤ)
        d0set (2 : ℤ)
        d0set (((1 + s : ℕ)) : ℤ)
        d0set (2 : ℤ)
        refine IEnds.skip ⟨rfl, rfl, ?_⟩
        have hwc : wbD0Wc s s jx W Jb = 2 := by simp [wbD0Wc, h2', hJb]
        simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
        simp
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : ¬ jx < W := by exact_mod_cast h2
      refine IEnds.skip ⟨rfl, rfl, ?_⟩
      have hwc : wbD0Wc s s jx W Jb = 0 := by simp [wbD0Wc, h2']
      simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
      simp
  · intro h1
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h1
    have h1' : ¬ s = ob := by exact_mod_cast h1
    refine IEnds.skip ⟨rfl, rfl, ?_⟩
    have hwc : wbD0Wc s ob jx W Jb = 0 := by simp [wbD0Wc, h1']
    simp only [hwc, wbD0CIn, wbD0COut, wbD0CLo, wbD0CRe, wbD0CCm, wbD0CSg, wbD0Fr]
    simp

/-- The first six stores of a site row. -/
def wbD0RestA : Stmt :=
  .store (v 10) (v 15) ;; .store (v 10 +' k 1) (v 16) ;; .store (v 10 +' k 2) (v 18) ;;
  .store (v 10 +' k 3) (v 17) ;; .store (v 10 +' k 4) (v 12 *' v 14) ;;
  .store (v 10 +' k 5) (v 19 *' v 11) ;; .skip

/-- The rest of the site: the last three stores and the register updates. -/
def wbD0RestB : Stmt :=
  .set 22 (v 13) ;; .ite (v 21 =' k 4) (.set 22 (k 0) ;; .skip) .skip ;;
  .store (v 10 +' k 6) (v 22) ;;
  .store (v 10 +' k 7) (v 20) ;; .store (v 10 +' k 8) (v 5 +' (k 16 *' (v 21 +' v 7))) ;;
  .set 10 (v 10 +' k 16) ;; .set 11 (v 11 *' k 4) ;; .set 13 (v 13 *' v 16) ;; .set 12 (v 12 *' k 12) ;;
  .set 9 (v 9 +' k 1) ;; .ite (v 9 =' v 0) (.set 9 (k 0) ;; .skip) .skip

/-- One store on a frame. -/
macro "d0store " b:term:max z:term:max : tactic =>
  `(tactic| (refine IEnds.storeToThen $b $z ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, (by omega)⟩ (by d0reads) (by d0reads) (by simp [Expr.cost] <;> omega) ?_))

/-- The nine words of a site row. -/
def wbD0RowF (cin cout cre clo om cm ym sg mp : ℕ) (i : ℕ) : ℤ :=
  ([(cin : ℤ), cout, cre, clo, om, cm, ym, sg, mp] : List ℤ).getD i 0

theorem wbD0_restA_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul wc Bw ym sg mp : ℕ}
    {a22 : ℤ} (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) (hom : omul ≤ 3)
    (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0RestA ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22), μ⟩ r 100
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22) ∧
      WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) ym sg mp) 0 6 μ σ'.mem r r' := by
  have hspw : ((sp+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((sp+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspace
    omega
  have hcm : wbD0CCm wc s ≤ 2 := by unfold wbD0CCm; split_ifs <;> omega
  have hc1 : wbD0CCm wc s*pw4 ≤ Bw := by nlinarith
  have hc3 : om12*omul ≤ Bw := by nlinarith
  have f1 : (((wbD0CCm wc s : ℕ) : ℤ)*pw4) ≤ lim.word := by
    have : ((wbD0CCm wc s*pw4 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc1
    push_cast at this; omega
  have f1' : 0 ≤ (((wbD0CCm wc s : ℕ) : ℤ)*pw4) := by positivity
  have f3 : (((om12 : ℕ) : ℤ)*omul) ≤ lim.word := by
    have : ((om12*omul : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc3
    push_cast at this; omega
  have f3' : 0 ≤ (((om12 : ℕ) : ℤ)*omul) := by positivity
  unfold wbD0RestA wbD0Fr
  d0store sp (((wbD0CIn wc s : ℕ)) : ℤ)
  d0store (sp+1) (((wbD0COut wc : ℕ)) : ℤ)
  d0store (sp+2) (((wbD0CRe wc : ℕ)) : ℤ)
  d0store (sp+3) (((wbD0CLo wc s : ℕ)) : ℤ)
  d0store (sp+4) (((om12*omul : ℕ)) : ℤ)
  d0store (sp+5) (((wbD0CCm wc s*pw4 : ℕ)) : ℤ)
  refine IEnds.skip ⟨rfl, fun z hz => ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
  · simp only [Function.update_apply]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simp only [Function.update_apply, wbD0RowF]
    interval_cases q <;> simp
  · intro x hx; simp [hx]
  · interval_cases q <;> simp

theorem IEnds.d0iteThen {σ : State} {r : Set ℤ} {T T₁ : ℕ} {c : Cond} {s₁ s₂ s : Stmt}
    {Q Q₁ : State → Set ℤ → Prop} (hs : c.Safe lim σ) (hr : OracleNativeConditionReads σ r c)
    (h₁ : c.Holds σ → IEnds lim P d s₁ σ r (T₁-(c.cost+1)) Q₁)
    (h₂ : ¬ c.Holds σ → IEnds lim P d s₂ σ r (T₁-(c.cost+1)) Q₁) (hT : c.cost+1 ≤ T₁)
    (h : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s σ' r' (T-T₁) Q) (hT1 : T₁ ≤ T) :
    IEnds lim P d (.ite c s₁ s₂ ;; s) σ r T Q :=
  IEnds.seq T₁ (IEnds.ite hs hr h₁ h₂ hT) h hT1

theorem wbD0_restB_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul wc Bw : ℕ}
    {a22 : ℤ} (hs : s < 2) (hwc : wc = 0 ∨ wc = 2 ∨ wc = 4) (hjx : jx < k) (hkw : (k : ℤ)+1 ≤ lim.word)
    (hyp : yp ≤ pw4) (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hmt : mt+96 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0RestB ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul
        (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc) (wbD0CCm wc s) (wbD0CSg wc) wc a22), μ⟩ r 200
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j (if jx+1 = k then 0 else jx+1) (sp+16) (pw4*4)
        (om12*12) (yp*wbD0COut wc) omul (wbD0CIn wc s) (wbD0COut wc) (wbD0CLo wc s) (wbD0CRe wc)
        (wbD0CCm wc s) (wbD0CSg wc) wc (if wc = 4 then 0 else yp : ℕ)) ∧
      WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) (if wc = 4 then 0 else yp) (wbD0CSg wc) (mt+16*(wc+s))) 6 3 μ σ'.mem r r' := by
  have hspw : ((sp+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((sp+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hspace
    omega
  have hmtw : ((mt+96 : ℕ) : ℤ) ≤ lim.word := by
    have : ((mt+96 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hmt
    omega
  have hco : wbD0COut wc ≤ 4 := by unfold wbD0COut; split_ifs <;> omega
  have hc2 : yp*wbD0COut wc ≤ Bw := by nlinarith
  have f2 : (((yp : ℕ) : ℤ)*(wbD0COut wc : ℕ)) ≤ lim.word := by
    have : ((yp*wbD0COut wc : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hc2
    push_cast at this; omega
  have f2' : 0 ≤ (((yp : ℕ) : ℤ)*(wbD0COut wc : ℕ)) := by positivity
  have hpw' : (pw4 : ℤ)*4 ≤ lim.word := by
    have : ((pw4*4 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hpw
    push_cast at this; omega
  have hom' : (om12 : ℤ)*12 ≤ lim.word := by
    have : ((om12*12 : ℕ) : ℤ) ≤ Bw := by exact_mod_cast hom12
    push_cast at this; omega
  unfold wbD0RestB wbD0Fr
  d0set (((yp : ℕ)) : ℤ)
  refine IEnds.d0iteThen (T₁ := 20) (Q₁ := fun σ' r' => σ' = ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, s, j, jx, sp, pw4, om12, yp, omul,
      (wbD0CIn wc s : ℕ), (wbD0COut wc : ℕ), (wbD0CLo wc s : ℕ), (wbD0CRe wc : ℕ), (wbD0CCm wc s : ℕ), (wbD0CSg wc : ℕ), wc,
      ((if wc = 4 then 0 else yp : ℕ) : ℤ)], μ⟩ ∧ r' = r) ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · simp [Cond.Safe, Expr.Safe, Expr.val, frame]; omega
  · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : wc = 4 := by exact_mod_cast h4
    subst h4'
    refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
    simp only [setLocal]
    exact IEnds.skip ⟨by simp, rfl⟩
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : wc ≠ 4 := by exact_mod_cast h4
    exact IEnds.skip ⟨by simp [h4'], rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    d0store (sp+6) (((if wc = 4 then 0 else yp : ℕ)) : ℤ)
    d0store (sp+7) (((wbD0CSg wc : ℕ)) : ℤ)
    d0store (sp+8) (((mt+16*(wc+s) : ℕ)) : ℤ)
    d0set (((sp+16 : ℕ)) : ℤ)
    d0set (((pw4*4 : ℕ)) : ℤ)
    d0set (((yp*wbD0COut wc : ℕ)) : ℤ)
    d0set (((om12*12 : ℕ)) : ℤ)
    d0set (((jx+1 : ℕ)) : ℤ)
    have hWr : WrR sp (wbD0RowF (wbD0CIn wc s) (wbD0COut wc) (wbD0CRe wc) (wbD0CLo wc s) (om12*omul)
        (wbD0CCm wc s*pw4) (if wc = 4 then 0 else yp) (wbD0CSg wc) (mt+16*(wc+s))) 6 3 μ
        (Function.update (Function.update (Function.update μ (sp + 6) ((if wc = 4 then 0 else yp : ℕ) : ℤ))
          (sp + 7) (wbD0CSg wc : ℕ)) (sp + 8) ((mt + 16 * (wc + s) : ℕ) : ℤ)) r'
        (insert (((sp + 8 : ℕ)) : ℤ) (insert (((sp + 7 : ℕ)) : ℤ) (insert (((sp + 6 : ℕ)) : ℤ) r'))) := by
      refine ⟨fun z hz => ?_, fun q hq => ?_, ?_, fun q hq => ?_⟩
      · simp only [Function.update_apply]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · simp only [Function.update_apply, wbD0RowF]
        interval_cases q <;> simp
      · intro x hx; simp [hx]
      · interval_cases q <;> simp only [Set.mem_insert_iff] <;> push_cast <;> simp
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, Expr.val, frame]) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads])
      ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h5
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h5
      have h5' : jx+1 = k := by exact_mod_cast h5
      refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
      simp only [setLocal]
      exact IEnds.skip ⟨by simp [h5'], hWr⟩
    · intro h5
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h5
      have h5' : ¬ jx+1 = k := by exact_mod_cast h5
      exact IEnds.skip ⟨by simp [h5'], hWr⟩

/-- One site. -/
def wbD0Body : Stmt := wbD0Class ;; wbD0RestA ;; wbD0RestB

theorem wbD0_body_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st s j jx sp pw4 om12 yp omul Bw : ℕ}
    {a b c d' e f g h : ℤ} {Jb : Bool} (hs : s < 2) (hob : ob < 2)
    (hJ : jx < W → μ (jf+jx) = if Jb then 1 else 0) (hL : jx < W → ((jf+jx : ℕ) : ℤ) ∈ r)
    (hsp : jx < W → jf+jx < lim.space) (hjx : jx < k) (hkw : (k : ℤ)+1 ≤ lim.word) (hom : omul ≤ 3)
    (hyp : yp ≤ pw4) (hpw : pw4*4 ≤ Bw) (hom12 : om12*12 ≤ Bw) (hBw : (Bw : ℤ) ≤ lim.word)
    (hspace : sp+16 ≤ lim.space) (hmt : mt+96 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Body ⟨frame (wbD0Fr k W ob t jf mt st s j jx sp pw4 om12 yp omul a b c d' e f g h), μ⟩ r 400
      fun σ' r' => σ'.loc = frame (wbD0Fr k W ob t jf mt st s j (if jx+1 = k then 0 else jx+1) (sp+16) (pw4*4)
        (om12*12) (yp*wbD0COut (wbD0Wc s ob jx W Jb)) omul
        (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb)) (wbD0CLo (wbD0Wc s ob jx W Jb) s)
        (wbD0CRe (wbD0Wc s ob jx W Jb)) (wbD0CCm (wbD0Wc s ob jx W Jb) s) (wbD0CSg (wbD0Wc s ob jx W Jb))
        (wbD0Wc s ob jx W Jb) (if wbD0Wc s ob jx W Jb = 4 then 0 else yp : ℕ)) ∧
      WrR sp (wbD0RowF (wbD0CIn (wbD0Wc s ob jx W Jb) s) (wbD0COut (wbD0Wc s ob jx W Jb))
        (wbD0CRe (wbD0Wc s ob jx W Jb)) (wbD0CLo (wbD0Wc s ob jx W Jb) s) (om12*omul)
        (wbD0CCm (wbD0Wc s ob jx W Jb) s*pw4) (if wbD0Wc s ob jx W Jb = 4 then 0 else yp)
        (wbD0CSg (wbD0Wc s ob jx W Jb)) (mt+16*(wbD0Wc s ob jx W Jb+s))) 0 9 μ σ'.mem r r' := by
  have hwc := wbD0_wc_cases s ob jx W Jb
  unfold wbD0Body
  refine IEnds.seq 100 (wbD0_class_iends hs hob hJ hL hsp hw16 hsw) ?_ (by omega)
  rintro σ' r' ⟨rfl, hm, hl⟩
  obtain ⟨loc, mem⟩ := σ'
  simp only at hm hl
  subst hm
  have hl' : loc = frame _ := hl
  subst hl'
  refine IEnds.seq 100 (wbD0_restA_iends (ym := if wbD0Wc s ob jx W Jb = 4 then 0 else yp) (sg := wbD0CSg (wbD0Wc s ob jx W Jb)) (mp := mt+16*(wbD0Wc s ob jx W Jb+s)) hs hwc hom hpw hom12 hBw hspace hsw hw16) ?_ (by omega)
  rintro σ' r'' ⟨hl1, hW1⟩
  obtain ⟨loc, mem⟩ := σ'
  simp only at hl1
  subst hl1
  refine (wbD0_restB_iends hs hwc hjx hkw hyp hpw hom12 hBw hspace hmt hsw hw16).mono (by omega) ?_
  rintro σ' r''' ⟨hl2, hW2⟩
  exact ⟨hl2, by simpa using WrR.trans hW1 hW2⟩


/-! ## The loop invariant -/

/-- The window index register of site `j` of a half. -/
def wbD0Jx (k t j : ℕ) : ℕ := (j+k-t)%k

/-- The running product of the output radices. -/
def wbD0Yp (k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (p : ℕ) : ℕ :=
  wbPre (fun q => wbRout (wbCls k W opp t J q)) p

/-- The site row of `p` at `st+16p`. -/
def wbD0Row (μ : ℕ → ℤ) (r : Set ℤ) (st k W : ℕ) (opp : Bool) (t : ℕ) (J : ℕ → Bool) (mt p : ℕ) : Prop :=
  (∀ i < 9, ((st+16*p+i : ℕ) : ℤ) ∈ r) ∧
    μ (st+16*p) = (wbRin (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+1) = (wbRout (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+2) = (wbReS k W opp t p : ℤ) ∧
    μ (st+16*p+3) = (wbLo (wbCls k W opp t J p) : ℤ) ∧
    μ (st+16*p+4) = (wbOmega k p : ℤ) ∧
    μ (st+16*p+5) = (wbCmS k W opp t p : ℤ) ∧
    μ (st+16*p+6) = (wbYm k W opp t J p : ℤ) ∧
    μ (st+16*p+7) = (wbSg k W opp t J p : ℤ) ∧
    μ (st+16*p+8) = ((mt+16*wbCls k W opp t J p : ℕ) : ℤ)

theorem wbD0Row_tab {μ : ℕ → ℤ} {r : Set ℤ} {st k W : ℕ} {opp : Bool} {t : ℕ} {J : ℕ → Bool} {mt : ℕ} :
    WBSiteTabAt μ r st k W opp t J mt ↔ ∀ p < 2*k, wbD0Row μ r st k W opp t J mt p := Iff.rfl

theorem wbD0Row_mono {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {st k W : ℕ} {opp : Bool} {t : ℕ} {J : ℕ → Bool}
    {mt p sp : ℕ} (h : wbD0Row μ r st k W opp t J mt p) (hr : r ⊆ r') (hsp : st+16*p+9 ≤ sp)
    (hμ : ∀ z, (z < sp ∨ sp+9 ≤ z) → μ' z = μ z) : wbD0Row μ' r' st k W opp t J mt p := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨fun i hi => hr (h0 i hi), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hμ _ (Or.inl (by omega))]; assumption) | skip

/-- The values written for site `s*k+j` are the site row. -/
theorem wbD0_row_of {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {k W t s j jx sp mt st pw4 om12 yp omul : ℕ}
    {opp : Bool} {J : ℕ → Bool} (hs : s < 2) (hj : j < k) (hjx : jx = wbD0Jx k t j)
    (hsp : sp = st+16*(s*k+j)) (hpw : pw4 = 4^(s*k+j)) (hom : om12 = 12^j)
    (hyp : yp = wbD0Yp k W opp t J (s*k+j)) (homul : omul = if s = 0 then 3 else 1)
    (hW : WrR sp (wbD0RowF
        (wbD0CIn (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s)
        (wbD0COut (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (wbD0CRe (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (wbD0CLo (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s) (om12*omul)
        (wbD0CCm (wbD0Wc s (if opp then 1 else 0) jx W (J jx)) s*pw4)
        (if wbD0Wc s (if opp then 1 else 0) jx W (J jx) = 4 then 0 else yp)
        (wbD0CSg (wbD0Wc s (if opp then 1 else 0) jx W (J jx)))
        (mt+16*(wbD0Wc s (if opp then 1 else 0) jx W (J jx)+s))) 0 9 μ μ' r r') :
    wbD0Row μ' r' st k W opp t J mt (s*k+j) := by
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
  have hwc := wbD0_wc_cases s (if opp then 1 else 0) jx W (J jx)
  have hcl : wbCls k W opp t J (s*k+j) = wbD0Wc s (if opp then 1 else 0) jx W (J jx) + s := by
    rw [wbD0_cls hs hj]; subst hjx; rfl
  have hre := wbD0_reS (k := k) (W := W) (t := t) (opp := opp) hs hj
  have hcm := wbD0_cmS (k := k) (W := W) (t := t) (opp := opp) hs hj
  have hom' := wbD0_omega (k := k) hs hj
  have hym := wbD0_ym (k := k) (W := W) (t := t) (opp := opp) (J := J) (yp := yp) hs hj (by rw [hyp]; rfl)
  have hsg := wbD0_sg (k := k) (W := W) (t := t) (opp := opp) (J := J) hs hj
  have hjx' : jx = (j+k-t)%k := hjx
  rw [← hjx'] at hre hcm hym hsg
  generalize hwcdef : wbD0Wc s (if opp then 1 else 0) jx W (J jx) = wc at *
  have v0 := hW2 0 (by norm_num)
  have v1 := hW2 1 (by norm_num)
  have v2 := hW2 2 (by norm_num)
  have v3 := hW2 3 (by norm_num)
  have v4 := hW2 4 (by norm_num)
  have v5 := hW2 5 (by norm_num)
  have v6 := hW2 6 (by norm_num)
  have v7 := hW2 7 (by norm_num)
  have v8 := hW2 8 (by norm_num)
  have m : ∀ q < 9, ((st+16*(s*k+j)+q : ℕ) : ℤ) ∈ r' := fun q hq => by
    have := hW4 q hq; rw [hsp] at this; simpa using this
  simp only [wbD0RowF, List.getD_cons_succ, List.getD_cons_zero, Nat.zero_add, Nat.add_zero] at v0 v1 v2 v3 v4 v5 v6 v7 v8
  have hcond : wc = 0 ↔ ¬ ((s = if opp then 1 else 0) ∧ jx < W) := by
    unfold wbD0Wc at hwcdef
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · by_cases h2 : J jx = true <;> simp [h1, h2] at hwcdef <;> simp [← hwcdef, h1]
    · simp [h1] at hwcdef; simp [← hwcdef, h1]
  unfold wbD0Row
  rw [← hsp] at m ⊢
  refine ⟨m, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcl, v0, wbD0_rin wc s hs hwc]; rfl
  · rw [hcl, v1, wbD0_rout wc s hs hwc]; rfl
  · rw [hre, v2]; unfold wbD0CRe
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · have : ¬ wc = 0 := fun h => (hcond.1 h) h1
      simp [h1, this]
    · have := hcond.2 h1
      simp [h1, this]
  · rw [hcl, v3, wbD0_lo wc s hs hwc]; rfl
  · rw [hom', v4, homul, hom]; push_cast; ring
  · rw [hcm, v5, hpw]; unfold wbD0CCm
    by_cases h1 : (s = if opp then 1 else 0) ∧ jx < W
    · have : ¬ wc = 0 := fun h => (hcond.1 h) h1
      simp [h1, this]
    · have := hcond.2 h1
      simp [h1, this]
  · rw [hym, v6]
  · rw [hsg, v7]; rfl
  · rw [hcl, v8]


/-- The loop invariant of a half. -/
def WBD0Inv (k W t jf mt st s ob omul : ℕ) (opp : Bool) (J : ℕ → Bool) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ j8 : ℕ, ∃ a b c d' e f g h : ℤ, σ.loc = frame (wbD0Fr k W ob t jf mt st s j8 (wbD0Jx k t j) (st+16*(s*k+j))
      (4^(s*k+j)) (12^j) (wbD0Yp k W opp t J (s*k+j)) omul a b c d' e f g h)) ∧
  (∀ p < s*k+j, wbD0Row σ.mem r st k W opp t J mt p) ∧
  (∀ z, (z < st+16*(s*k) ∨ st+16*(s*k+j) ≤ z) → σ.mem z = μ0 z) ∧ r0 ⊆ r

theorem wbD0_pow_facts {k s j : ℕ} (hs : s < 2) (hj : j < k) :
    4^(s*k+j)*4 ≤ 16^k ∧ 12^j*12 ≤ 16^k ∧ s*k+j+1 ≤ 2*k := by
  refine ⟨?_, ?_, by interval_cases s <;> omega⟩
  · have h1 : s*k+j+1 ≤ 2*k := by interval_cases s <;> omega
    calc 4^(s*k+j)*4 = 4^(s*k+j+1) := by rw [pow_succ]
      _ ≤ 4^(2*k) := Nat.pow_le_pow_right (by norm_num) h1
      _ = 16^k := by rw [pow_mul]; norm_num
  · calc 12^j*12 = 12^(j+1) := by rw [pow_succ]
      _ ≤ 12^k := Nat.pow_le_pow_right (by norm_num) hj
      _ ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k

theorem wbD0_word_facts {k W : ℕ} {lim : Limits} (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) :
    ((16^k : ℕ) : ℤ) ≤ lim.word ∧ (k : ℤ)+1 ≤ lim.word ∧ (16 : ℤ) ≤ lim.word := by
  have h1 : 16^k ≤ 16^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : k+1 ≤ 16^(k+1) := by
    have := Nat.lt_two_pow_self (n := k+1)
    have h3 : 2^(k+1) ≤ 16^(k+1) := Nat.pow_le_pow_left (by norm_num) _
    omega
  have h3 : 16 ≤ 16^(k+1) := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have : ((16^k : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  · have : ((k+1 : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at this ⊢; omega
  · have : ((16 : ℕ) : ℤ) ≤ ((16^(k+1) : ℕ) : ℤ) := by exact_mod_cast h3
    push_cast at this ⊢; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_round {k W t jf mt st s ob omul j : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {σ : State} {r : Set ℤ} (hs : s < 2) (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k)
    (hWk : W ≤ k) (ht : t < k) (hj : j < k)
    (hJ0 : ∀ i < W, μ0 (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r0)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (homul : omul = if s = 0 then 3 else 1)
    (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r) :
    IEnds lim P d wbD0Body σ r 400 fun σ' r' => σ'.loc 8 = σ.loc 8 ∧
      WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 (j+1) σ' r' := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, hrows, hout, hsub⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hrows hout
  subst hloc
  obtain ⟨hp1, hp2, hp3⟩ := wbD0_pow_facts (k := k) (s := s) (j := j) hs hj
  obtain ⟨hw1, hw2, hw3⟩ := wbD0_word_facts (k := k) (W := W) hw
  have hjxk : wbD0Jx k t j < k := Nat.mod_lt _ (by omega)
  have hobl : ob < 2 := by rw [hob]; split_ifs <;> omega
  have hJm : wbD0Jx k t j < W → mem (jf+wbD0Jx k t j) = if J (wbD0Jx k t j) then 1 else 0 := by
    intro h2
    rw [hout _ (Or.inl (by omega))]; exact hJ0 _ h2
  have hJl : wbD0Jx k t j < W → ((jf+wbD0Jx k t j : ℕ) : ℤ) ∈ r := fun h2 => hsub (hJL _ h2)
  have hb := wbD0_body_iends (lim := lim) (P := P) (d := d) (μ := mem) (r := r) (k := k) (W := W) (ob := ob)
    (t := t) (jf := jf) (mt := mt) (st := st) (s := s) (j := j8) (jx := wbD0Jx k t j) (sp := st+16*(s*k+j))
    (pw4 := 4^(s*k+j)) (om12 := 12^j) (yp := wbD0Yp k W opp t J (s*k+j)) (omul := omul) (Bw := 16^k)
    (a := a) (b := b) (c := c) (d' := d') (e := e) (f := f) (g := g) (h := h) (Jb := J (wbD0Jx k t j)) hs hobl hJm hJl (fun h2 => by omega) hjxk hw2 (by rw [homul]; split_ifs <;> omega)
    (wbD0_pre_le_pow _ (fun q => wbD0_rout_le _) _) hp1 hp2 hw1 (by omega) hmt hsw hw3
  refine hb.mono le_rfl ?_
  rintro σ' r' ⟨hl, hW⟩
  have hjx := wbD0_jx_succ (j := j) (t := t) hk ht
  have hcl : wbCls k W opp t J (s*k+j) = wbD0Wc s ob (wbD0Jx k t j) W (J (wbD0Jx k t j)) + s := by
    rw [wbD0_cls hs hj, hob]; rfl
  have hrow : wbD0Row σ'.mem r' st k W opp t J mt (s*k+j) := by
    subst hob
    exact wbD0_row_of (j := j) (hs := hs) hj rfl rfl rfl rfl rfl homul hW
  have hWr := hW
  obtain ⟨hW1, hW2, hW3, hW4⟩ := hW
  have e1 : (if wbD0Jx k t j + 1 = k then 0 else wbD0Jx k t j + 1) = wbD0Jx k t (j+1) := hjx
  have e2 : st+16*(s*k+j)+16 = st+16*(s*k+(j+1)) := by ring
  have e3 : 4^(s*k+j)*4 = 4^(s*k+(j+1)) := by rw [← add_assoc, pow_succ]
  have e4 : 12^j*12 = 12^(j+1) := by rw [pow_succ]
  have e5 : wbD0Yp k W opp t J (s*k+j) * wbD0COut (wbD0Wc s ob (wbD0Jx k t j) W (J (wbD0Jx k t j))) =
      wbD0Yp k W opp t J (s*k+(j+1)) := by
    unfold wbD0Yp
    rw [← add_assoc, wbD0_pre_succ, hcl]
    have hwc := wbD0_wc_cases s ob (wbD0Jx k t j) W (J (wbD0Jx k t j))
    rw [wbD0_rout _ s hs hwc]; rfl
  rw [e1, e2, e3, e4, e5] at hl
  refine ⟨by rw [hl]; simp [wbD0Fr, frame], ⟨j8, _, _, _, _, _, _, _, _, hl⟩, ?_, ?_, hsub.trans hW3⟩
  · intro p hp
    by_cases hpj : p < s*k+j
    · exact wbD0Row_mono (sp := st+16*(s*k+j)) (hrows p hpj) hW3 (by omega) (fun z hz => hW1 z (by omega))
    · have : p = s*k+j := by omega
      subst this; exact hrow
  · intro z hz
    rw [hW1 z (by omega)]
    exact hout z (by omega)


end

theorem wbD0Inv_set8 {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r)
    (z : ℕ) : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j ⟨Function.update σ.loc 8 (z : ℤ), σ.mem⟩ r := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, h2, h3, h4⟩ := hI
  refine ⟨⟨z, a, b, c, d', e, f, g, h, ?_⟩, h2, h3, h4⟩
  show Function.update σ.loc 8 (z : ℤ) = _
  rw [hloc, update_frame_setLocal]
  simp [wbD0Fr]

theorem wbD0Inv_loc0 {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {j : ℕ} {σ : State} {r : Set ℤ} (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ r) :
    σ.loc 0 = k ∧ ∃ j8 : ℕ, σ.loc 8 = j8 := by
  obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, h2, h3, h4⟩ := hI
  rw [hloc]
  exact ⟨by simp [wbD0Fr, frame], j8, by simp [wbD0Fr, frame]⟩

/-- One half of the site loop. -/
def wbD0Half : Stmt := Stmt.for 8 (v 0) wbD0Body

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_half_iends {k W t jf mt st s ob omul : ℕ} {opp : Bool} {J : ℕ → Bool} {μ0 : ℕ → ℤ}
    {r0 : Set ℤ} {σ : State} {r : Set ℤ} (hs : s < 2) (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k)
    (hWk : W ≤ k) (ht : t < k)
    (hJ0 : ∀ i < W, μ0 (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r0)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (homul : omul = if s = 0 then 3 else 1)
    (hI : WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 0 σ r) :
    IEnds lim P d wbD0Half σ r (408*k+6) fun σ' r' => WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 k σ' r' := by
  obtain ⟨hl0, -⟩ := wbD0Inv_loc0 hI
  have hkw : (k : ℤ) ≤ lim.word := by
    have := (wbD0_word_facts (k := k) (W := W) hw).2.1; omega
  refine IEnds.for (fun j σ' r' => WBD0Inv k W t jf mt st s ob omul opp J μ0 r0 j σ' r') k 400 ?_ ?_ ?_ ?_ hkw
    (by simp [Expr.cost]; omega)
  · exact wbD0Inv_set8 hI 0
  · intro j σ' r' hj hc hIj
    obtain ⟨-, j8, hj8⟩ := wbD0Inv_loc0 hIj
    refine (wbD0_round (lim := lim) (P := P) (d := d) hs hob hk hWk ht hj hJ0 hJL hjf hst hmt hw hsw homul hIj).mono le_rfl ?_
    intro σ'' r'' ⟨h8, hI'⟩
    refine ⟨?_, ?_⟩
    · rw [h8]; exact hc
    · have := wbD0Inv_set8 hI' (j+1)
      simpa using this
  · intro σ' r' _ h
    exact h
  · intro j σ' r' hj hc hIj
    obtain ⟨hl0', -⟩ := wbD0Inv_loc0 hIj
    exact ⟨trivial, by simp [Expr.val, hl0'], trivial⟩

end


/-- The site loop: setup and the two halves. -/
def wbD0Main : Stmt :=
  .set 9 (k 0) ;; .ite (v 3 =' k 0) .skip (.set 9 (v 0 -' v 3) ;; .skip) ;;
  .set 10 (v 6) ;; .set 11 (k 1) ;; .set 13 (k 1) ;; .set 7 (k 0) ;; .set 12 (k 1) ;; .set 14 (k 3) ;;
  wbD0Half ;;
  .set 7 (k 1) ;; .set 12 (k 1) ;; .set 14 (k 1) ;;
  wbD0Half

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD0_init_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st : ℕ} (hk : 1 ≤ k) (ht : t < k)
    (hkw : (k : ℤ)+1 ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hst : st ≤ lim.space) (rest : Stmt) {T : ℕ} {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d rest ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ), st, 1, 1, 1, 3], μ⟩ r (T-60) Q)
    (hT : 60 ≤ T) :
    IEnds lim P d (.set 9 (Light.k 0) ;; .ite (v 3 =' Light.k 0) .skip (.set 9 (v 0 -' v 3) ;; .skip) ;;
      .set 10 (v 6) ;; .set 11 (Light.k 1) ;; .set 13 (Light.k 1) ;; .set 7 (Light.k 0) ;; .set 12 (Light.k 1) ;;
      .set 14 (Light.k 3) ;; rest) ⟨frame [(k : ℤ), W, ob, t, jf, mt, st], μ⟩ r T Q := by
  have hc : ((3 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  have hstw : (st : ℤ) ≤ lim.word := by exact_mod_cast (show (st : ℤ) ≤ lim.space by exact_mod_cast hst) |>.trans hsw
  refine IEnds.setToThen (0 : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]; omega) ?_
  simp only [setLocal]
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ)], μ⟩ ∧ r' = r)
    ?_ ?_ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost]; omega)
  · simp [Cond.Safe, Expr.Safe, Expr.val, frame]; omega
  · simp [OracleNativeConditionReads, OracleNativeExpressionReads]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : t = 0 := by exact_mod_cast h4
    subst h4'
    refine IEnds.skip ⟨?_, rfl⟩
    simp [wbD0Jx]
  · intro h4
    simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h4
    have h4' : t ≠ 0 := by exact_mod_cast h4
    refine IEnds.setToThen (((k - t : ℕ)) : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
    simp only [setLocal]
    refine IEnds.skip ⟨?_, rfl⟩
    have : wbD0Jx k t 0 = k - t := by
      unfold wbD0Jx; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    simp [this]
  · rintro σ' r' ⟨rfl, rfl⟩
    d0set (st : ℤ)
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    d0set (0 : ℤ)
    d0set (1 : ℤ)
    d0set (3 : ℤ)
    refine h.mono ?_ (fun _ _ h => h)
    simp [Expr.cost]
    omega

end


theorem wbD0_jx_wrap {k t : ℕ} (ht : t < k) : wbD0Jx k t k = wbD0Jx k t 0 := by
  unfold wbD0Jx
  have : k+k-t = (0+k-t)+k := by omega
  rw [this, Nat.add_mod_right]

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD0_main_iends {μ : ℕ → ℤ} {r : Set ℤ} {k W ob t jf mt st : ℕ} {opp : Bool} {J : ℕ → Bool}
    (hob : ob = if opp then 1 else 0) (hk : 1 ≤ k) (hWk : W ≤ k) (ht : t < k)
    (hJ0 : ∀ i < W, μ (jf+i) = if J i then 1 else 0) (hJL : ∀ i < W, ((jf+i : ℕ) : ℤ) ∈ r)
    (hjf : jf+W ≤ st) (hst : st+32*k ≤ lim.space) (hmt : mt+96 ≤ lim.space)
    (hw : ((16^(k+1) : ℕ) : ℤ) ≤ lim.word) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d wbD0Main ⟨frame [(k : ℤ), W, ob, t, jf, mt, st], μ⟩ r (1000*(k+1)) fun σ' r' =>
      r ⊆ r' ∧ (∀ z, (z < st ∨ st+32*k ≤ z) → σ'.mem z = μ z) ∧
      WBSiteTabAt σ'.mem r' st k W opp t J mt := by
  obtain ⟨hw1, hw2, hw3⟩ := wbD0_word_facts (k := k) (W := W) hw
  unfold wbD0Main
  refine wbD0_init_iends hk ht hw2 hw3 hsw (by omega) _ ?_ (by omega)
  refine IEnds.seq (408*k+6) (Q₁ := fun σ' r' => WBD0Inv k W t jf mt st 0 ob 3 opp J μ r k σ' r') ?_ ?_ (by omega)
  · refine wbD0_half_iends (by norm_num) hob hk hWk ht hJ0 hJL hjf hst hmt hw hsw rfl ?_
    refine ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩, fun p hp => absurd hp (by omega), fun z _ => rfl, subset_rfl⟩
    have e : wbD0Fr k W ob t jf mt st 0 0 (wbD0Jx k t 0) (st+16*(0*k+0)) (4^(0*k+0)) (12^0)
        (wbD0Yp k W opp t J (0*k+0)) 3 0 0 0 0 0 0 0 0 =
        [(k : ℤ), W, ob, t, jf, mt, st, 0, 0, ((wbD0Jx k t 0 : ℕ) : ℤ), st, 1, 1, 1, 3] ++ List.replicate 8 0 := by
      simp [wbD0Fr, wbD0Yp, wbPre]
    rw [e, frame_append_zeros]
  · rintro σ1 r1 hI1
    obtain ⟨⟨j8, a, b, c, d', e, f, g, h, hloc⟩, hrows, hout, hsub⟩ := hI1
    obtain ⟨loc, mem⟩ := σ1
    simp only at hloc hrows hout
    subst hloc
    have hjx := wbD0_jx_wrap (k := k) (t := t) ht
    have hc1 : ((1 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
    unfold wbD0Fr
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    d0set (1 : ℤ)
    refine (wbD0_half_iends (σ := _) (s := 1) (μ0 := mem) (r0 := r1) (by norm_num) hob hk hWk ht
      (fun i hi => by rw [hout _ (Or.inl (by omega))]; exact hJ0 i hi)
      (fun i hi => hsub (hJL i hi)) hjf hst hmt hw hsw rfl ?_).mono ?_ ?_
    · refine ⟨⟨j8, a, b, c, d', e, f, g, h, ?_⟩, fun p hp => hrows p (by omega), fun z _ => rfl, subset_rfl⟩
      simp only [hjx, wbD0Fr]
      simp
    · simp [Expr.cost]; omega
    · rintro σ2 r2 ⟨-, hrows2, hout2, hsub2⟩
      refine ⟨hsub.trans hsub2, fun z hz => ?_, wbD0Row_tab.2 fun p hp => hrows2 p (by omega)⟩
      rw [hout2 z (by omega), hout z (by omega)]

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
# L2 writer, outer tables, D0: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def wbD0Lib (_ : ℕ) : Program := [wbD0Main]

theorem frontierL2WBVO_sites_done : stub_pi% @frontierL2WBVO_sites.stmt := by
  refine ⟨{ lib := wbD0Lib, entry := 0, C := 1000, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live k W t jf mt st opp J hk hWk ht hJ hJL hjf hst hmt hdep hsw hw
  have hb0 : P[base+0]? = some wbD0Main := by
    rw [hInst 0 (by simp [wbD0Lib])]; simp [wbD0Lib]
  refine IMeets.of_body hb0 ?_
  have hob : ((if opp then 1 else 0 : ℕ) : ℤ) = (if opp then 1 else 0 : ℤ) := by cases opp <;> simp
  have hl : [(k : ℤ), (W : ℤ), (if opp then 1 else 0 : ℤ), (t : ℤ), (jf : ℤ), (mt : ℤ), (st : ℤ)] =
      [(k : ℤ), W, ((if opp then 1 else 0 : ℕ) : ℤ), t, jf, mt, st] := by rw [hob]
  rw [hl]
  refine (wbD0_main_iends (lim := lim) (P := P) (d := d) (opp := opp) (J := J) rfl hk hWk ht hJ
    (fun i hi => by
      have := hJL i (by exact_mod_cast Int.natCast_nonneg i) (by exact_mod_cast hi)
      simpa using this)
    hjf hst hmt hw hsw).mono (by omega) ?_
  rintro σ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the arithmetic of the emit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

theorem wbD3_pre_pos (e : ℕ → ℕ) {p : ℕ} (h : ∀ q < p, 1 ≤ e q) : 0 < wbPre e p := by
  unfold wbPre
  exact Finset.prod_pos fun q hq => h q (Finset.mem_range.mp hq)

theorem wbD3_dig_lt (e : ℕ → ℕ) (u p : ℕ) (h : 1 ≤ e p) : wbDig e u p < e p :=
  Nat.mod_lt _ h

/-- The new digit of the odometer. -/
def wbD3Nd (c D ep : ℕ) : ℕ := if c = 1 then (if D+1 = ep then 0 else D+1) else D

/-- The new carry of the odometer. -/
def wbD3Nc (c D ep : ℕ) : ℕ := if c = 1 ∧ D+1 = ep then 1 else 0

/-- The carry into site `p` when adding one to `u`. -/
def wbD3Cin (e : ℕ → ℕ) (u p : ℕ) : ℕ := if (u+1) % wbPre e p = 0 then 1 else 0

theorem wbD3_cin_zero (e : ℕ → ℕ) (u : ℕ) : wbD3Cin e u 0 = 1 := by
  simp [wbD3Cin, wbPre, Nat.mod_one]

theorem wbD3_odo {e : ℕ → ℕ} {u p : ℕ} (hpos : ∀ q < p, 1 ≤ e q) (hp : 1 ≤ e p) :
    wbD3Nd (wbD3Cin e u p) (wbDig e u p) (e p) = wbDig e (u+1) p ∧
    wbD3Nc (wbD3Cin e u p) (wbDig e u p) (e p) = wbD3Cin e u (p+1) := by
  have hm : 0 < wbPre e p := wbD3_pre_pos e hpos
  have hsucc : wbPre e (p+1) = wbPre e p*e p := by unfold wbPre; rw [Finset.prod_range_succ]
  set m := wbPre e p with hmdef
  have hD : wbDig e u p < e p := wbD3_dig_lt e u p hp
  have hdiv : (u+1)/m = u/m + (if m ∣ u+1 then 1 else 0) := Nat.succ_div
  unfold wbD3Nd wbD3Nc wbD3Cin wbDig
  rw [hsucc, ← hmdef, hdiv]
  by_cases hd : m ∣ u+1
  · have h1 : (u+1) % m = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [h1, hd, if_true]
    have hcarry : ((u+1) % (m*e p) = 0) ↔ (u/m + 1) % e p = 0 := by
      obtain ⟨q, hq⟩ := id hd
      have hq' : q = u/m + 1 := by
        have := Nat.mul_div_cancel_left q hm
        rw [← hq] at this; rw [← this]; exact (hdiv.trans (by simp [hd]))
      rw [← hq']
      constructor
      · intro h
        have h' := Nat.dvd_of_mod_eq_zero h
        rw [hq] at h'
        exact Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left hm).1 h')
      · intro h
        apply Nat.mod_eq_zero_of_dvd
        rw [hq]
        exact (Nat.mul_dvd_mul_iff_left hm).2 (Nat.dvd_of_mod_eq_zero h)
    have hD' : u/m % e p < e p := hD
    have hmod : (u/m+1) % e p = ((u/m) % e p + 1) % e p := (Nat.mod_add_mod _ _ _).symm
    by_cases hw : (u/m) % e p + 1 = e p
    · have : (u/m+1) % e p = 0 := by rw [hmod, hw, Nat.mod_self]
      simp [hw, this, hcarry]
    · have h2 : (u/m+1) % e p = (u/m) % e p + 1 := by rw [hmod]; exact Nat.mod_eq_of_lt (by omega)
      have h3 : ¬ (u/m+1) % e p = 0 := by omega
      simp [hw, h2, h3, hcarry]
  · have h1 : ¬ (u+1) % m = 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have h2 : ¬ (u+1) % (m*e p) = 0 := fun h => hd ((Dvd.intro _ rfl).trans (Nat.dvd_of_mod_eq_zero h))
    simp [h1, h2, hd]

/-- A map from `[0, N)` into `[0, B)` that is injective has `N ≤ B`. -/
theorem wbD3_card_le {N B : ℕ} (f : ℕ → ℕ) (hf : ∀ u < N, f u < B)
    (hinj : ∀ u < N, ∀ u' < N, f u = f u' → u = u') : N ≤ B := by
  have := Finset.card_le_card_of_injOn (s := range N) (t := range B) f
    (fun u hu => Finset.mem_range.mpr (hf u (Finset.mem_range.mp hu)))
    (fun u hu u' hu' h => hinj u (Finset.mem_range.mp hu) u' (Finset.mem_range.mp hu') h)
  simpa using this

/-- Partial sums of `wbLin` are bounded by the full sum. -/
theorem wbD3_lin_prefix_le (n : ℕ) (R w : ℕ → ℕ) (u j : ℕ) (hj : j ≤ n) :
    ∑ p ∈ range j, wbDig R u p*w p ≤ wbLin n R w u := by
  unfold wbLin
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hj)

/-- Partial sign. -/
def wbD3SgnP (R sg : ℕ → ℕ) (u j : ℕ) : ℤ :=
  ∏ p ∈ range j, if sg p = 1 ∧ wbDig R u p = 1 then -1 else 1

theorem wbD3_sgn_abs (R sg : ℕ → ℕ) (u j : ℕ) : wbD3SgnP R sg u j = 1 ∨ wbD3SgnP R sg u j = -1 := by
  induction j with
  | zero => left; simp [wbD3SgnP]
  | succ j ih =>
    unfold wbD3SgnP at *
    rw [Finset.prod_range_succ]
    split_ifs <;> rcases ih with h | h <;> simp [h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the arithmetic of the fill loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Finset

noncomputable section

/-- The wrap of a window counter. -/
theorem wbD1_wrap {k s jj qq : ℕ} (hk : 0 < k) (hq : qq = (s+jj) % k) :
    (if qq+1 = k then 0 else qq+1) = (s+jj+1) % k := by
  have hlt : qq < k := by rw [hq]; exact Nat.mod_lt _ hk
  have h1 : (s+jj+1) % k = (qq+1) % k := by
    rw [hq, Nat.add_comm (s+jj) 1, Nat.add_comm ((s+jj)%k) 1, Nat.add_mod_mod]
  rw [h1]
  by_cases h : qq+1 = k
  · simp [h]
  · simp [h, Nat.mod_eq_of_lt (show qq+1 < k by omega)]

/-- The accumulated address offset of the fill loop. -/
def wbD1Ps (r lo ω : ℕ → ℕ) (mul j i : ℕ) : ℕ := ∑ q ∈ range i, (lo q+wbDig r j q)*ω q*mul

theorem wbD1_ps_succ (r lo ω : ℕ → ℕ) (mul j i : ℕ) :
    wbD1Ps r lo ω mul j (i+1) = wbD1Ps r lo ω mul j i + (lo i+wbDig r j i)*ω i*mul := by
  unfold wbD1Ps; rw [Finset.sum_range_succ]

theorem wbD1_ps_le (r lo ω : ℕ → ℕ) (mul j : ℕ) {i n : ℕ} (h : i ≤ n) :
    wbD1Ps r lo ω mul j i ≤ wbD1Ps r lo ω mul j n := by
  unfold wbD1Ps; exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbD1_ps_eq (n : ℕ) (r lo ω : ℕ → ℕ) (mul j : ℕ) :
    wbD1Ps r lo ω mul j n = wbLsum n r lo ω j * mul := by
  unfold wbD1Ps wbLsum; rw [Finset.sum_mul]

/-- The prefix count of the rare vector. -/
def wbD1TotN (ρ : ℕ → Bool) (i : ℕ) : ℕ := ∑ q ∈ range i, if ρ q then 1 else 0

theorem wbD1_tot_succ (ρ : ℕ → Bool) (i : ℕ) :
    wbD1TotN ρ (i+1) = wbD1TotN ρ i + (if ρ i then 1 else 0) := by
  unfold wbD1TotN; rw [Finset.sum_range_succ]

/-- The prefix window count. -/
def wbD1Cnt (k : ℕ) (ρ : ℕ → Bool) (s i : ℕ) : ℕ := ∑ j ∈ range i, if ρ ((s+j)%k) then 1 else 0

theorem wbD1_cnt_succ (k : ℕ) (ρ : ℕ → Bool) (s i : ℕ) :
    wbD1Cnt k ρ s (i+1) = wbD1Cnt k ρ s i + (if ρ ((s+i)%k) then 1 else 0) := by
  unfold wbD1Cnt; rw [Finset.sum_range_succ]


/-- The violation of the window check at the starts `< i`. -/
def wbD1Viol (k t cap : ℕ) (cnt : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ s < i, (s < t ∧ cnt s ≤ cap) ∨ (¬ s < t ∧ cap < cnt s)

theorem wbD1_viol_succ (k t cap : ℕ) (cnt : ℕ → ℕ) (i : ℕ) :
    wbD1Viol k t cap cnt (i+1) ↔ wbD1Viol k t cap cnt i ∨
      ((i < t ∧ cnt i ≤ cap) ∨ (¬ i < t ∧ cap < cnt i)) := by
  unfold wbD1Viol
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hsi : s = i
    · subst hsi; exact Or.inr h
    · exact Or.inl ⟨s, by omega, h⟩
  · rintro (⟨s, hs, h⟩ | h)
    · exact ⟨s, by omega, h⟩
    · exact ⟨i, by omega, h⟩

/-- The owner test in terms of the counts. -/
theorem wbD1_owner_iff (k W t rem : ℕ) (ρ : ℕ → Bool) (ht : t < k) :
    wbOwnerOk k W t rem ρ = true ↔ ¬ rem < wbD1TotN ρ k ∧
      ¬ wbD1Viol k t (rem*W/k) (fun s => wbWinCnt k W ρ s) (t+1) := by
  unfold wbOwnerOk wbD1Viol wbD1TotN
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨s, hs, (⟨hst, hc⟩ | ⟨hst, hc⟩)⟩
    · have := h3 s hst; omega
    · have : s = t := by omega
      subst this; omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by omega, ?_⟩, fun s hs => ?_⟩
    · by_contra hc
      exact h2 ⟨t, by omega, Or.inr ⟨by omega, by omega⟩⟩
    · by_contra hc
      exact h2 ⟨s, by omega, Or.inl ⟨hs, by omega⟩⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D3: the code and the product loop

Registers: `0 st, 1 n, 2 Y, 3 b0, 4 stride, 5 dg, 6 N, 7 p, 8 sp, 9 dgt, 10 u, 11 lc, 12 ly, 13 sgn,
14 tmp, 15 carry`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

def wbD3Prod : Stmt :=
  .set 14 (M (v 8 +' k 2)) ;; .set 6 (v 6 *' v 14) ;; .set 8 (v 8 +' k 16) ;; .skip

def wbD3Zero : Stmt := .store (v 5 +' v 7) (k 0) ;; .skip

def wbD3Acc : Stmt :=
  .set 9 (M (v 5 +' v 7)) ;;
  .set 14 (M (v 8 +' k 5)) ;; .set 14 (v 9 *' v 14) ;; .set 11 (v 11 +' v 14) ;;
  .set 14 (M (v 8 +' k 6)) ;; .set 14 (v 9 *' v 14) ;; .set 12 (v 12 +' v 14) ;;
  .ite (M (v 8 +' k 7) =' k 1) (.ite (v 9 =' k 1) (.set 13 (k 0 -' v 13) ;; .skip) .skip) .skip ;;
  .set 8 (v 8 +' k 16) ;; .skip

def wbD3Carry : Stmt :=
  .ite (v 15 =' k 1)
    (.set 9 (M (v 5 +' v 7) +' k 1) ;;
     .ite (v 9 =' M (v 8 +' k 2)) (.store (v 5 +' v 7) (k 0) ;; .skip)
       (.store (v 5 +' v 7) (v 9) ;; .set 15 (k 0) ;; .skip))
    .skip ;; .set 8 (v 8 +' k 16) ;; .skip

def wbD3Body : Stmt :=
  .set 11 (k 0) ;; .set 12 (k 0) ;; .set 13 (k 1) ;; .set 8 (v 0) ;;
  Stmt.for 7 (v 1) wbD3Acc ;;
  .store (v 3 +' (v 4 *' v 11)) (v 13 *' M (v 2 +' v 12)) ;;
  .set 15 (k 1) ;; .set 8 (v 0) ;; Stmt.for 7 (v 1) wbD3Carry

def wbD3Main : Stmt :=
  .set 6 (k 1) ;; .set 8 (v 0) ;; Stmt.for 7 (v 1) wbD3Prod ;; Stmt.for 7 (v 1) wbD3Zero ;;
  Stmt.for 10 (v 6) wbD3Body

/-- The register list. -/
def wbD3Fr (st n Y b0 stride dg N p sp dgt u lc ly sgn tmp car : ℤ) : List ℤ :=
  [st, n, Y, b0, stride, dg, N, p, sp, dgt, u, lc, ly, sgn, tmp, car]

/-- The site table facts. -/
def WBD3Tab (mem : ℕ → ℤ) (r : Set ℤ) (st n : ℕ) (e cm ym sg : ℕ → ℕ) : Prop :=
  ∀ p < n, mem (st+16*p+2) = e p ∧ mem (st+16*p+5) = cm p ∧ mem (st+16*p+6) = ym p ∧
    mem (st+16*p+7) = sg p ∧ (∀ i < 8, 2 ≤ i → ((st+16*p+i : ℕ) : ℤ) ∈ r) ∧ 1 ≤ e p ∧ e p ≤ 4

theorem wbD3_pre_mono (e : ℕ → ℕ) {a b : ℕ} (h : ∀ q < b, 1 ≤ e q) (hab : a ≤ b) :
    wbPre e a ≤ wbPre e b := by
  unfold wbPre
  exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hab)
    (fun q hq _ => h q (Finset.mem_range.mp hq))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A load at a register plus a constant. -/
theorem wbD3_ld {σ : State} {r : Set ℤ} {a c A : ℕ} (h : σ.loc a = A) (hA : A+c < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+c : ℕ) : ℤ) ∈ r) :
    (M (v a +' k c)).Safe lim σ ∧ (M (v a +' k c)).val σ = σ.mem (A+c) ∧
      OracleNativeExpressionReads σ r (M (v a +' k c)) := by
  have e : (σ.loc a + c).toNat = A+c := by rw [h]; omega
  have hv : (M (v a +' k c)).val σ = σ.mem (A+c) := by
    show σ.mem ((σ.loc a + c).toNat) = _
    rw [e]
  refine ⟨?_, hv, ?_⟩
  · refine ⟨⟨trivial, ?_, ?_⟩, ?_⟩
    · show (c : ℤ) ≤ lim.word
      have : (c : ℤ) ≤ lim.space := by exact_mod_cast (show c ≤ lim.space by omega)
      omega
    · show |σ.loc a + c| ≤ lim.word
      rw [h, abs_le]
      have : ((A+c : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hA.le
      push_cast at this
      constructor <;> omega
    · show 0 ≤ σ.loc a + c ∧ σ.loc a + c < lim.space
      rw [h]
      have : ((A+c : ℕ) : ℤ) < lim.space := by exact_mod_cast hA
      push_cast at this
      constructor <;> omega
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    show (σ.loc a + c) ∈ r
    rw [h]; exact_mod_cast hr

/-- A load at the sum of two registers. -/
theorem wbD3_ld2 {σ : State} {r : Set ℤ} {a b A B : ℕ} (ha : σ.loc a = A) (hb : σ.loc b = B)
    (hA : A+B < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+B : ℕ) : ℤ) ∈ r) :
    (M (v a +' v b)).Safe lim σ ∧ (M (v a +' v b)).val σ = σ.mem (A+B) ∧
      OracleNativeExpressionReads σ r (M (v a +' v b)) := by
  have e : (σ.loc a + σ.loc b).toNat = A+B := by rw [ha, hb]; omega
  have hv : (M (v a +' v b)).val σ = σ.mem (A+B) := by
    show σ.mem ((σ.loc a + σ.loc b).toNat) = _
    rw [e]
  refine ⟨?_, hv, ?_⟩
  · refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
    · show |σ.loc a + σ.loc b| ≤ lim.word
      rw [ha, hb, abs_le]
      have : ((A+B : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hA.le
      push_cast at this
      constructor <;> omega
    · show 0 ≤ σ.loc a + σ.loc b ∧ σ.loc a + σ.loc b < lim.space
      rw [ha, hb]
      have : ((A+B : ℕ) : ℤ) < lim.space := by exact_mod_cast hA
      push_cast at this
      constructor <;> omega
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    show (σ.loc a + σ.loc b) ∈ r
    rw [ha, hb]; exact_mod_cast hr

end

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD3_prod_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {x7 x9 u lc ly sgn x14 car : ℤ} (hT : WBD3Tab μ r st n e cm ym sg) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Prod)
      ⟨frame (wbD3Fr st n Y b0 stride dg 1 x7 st x9 u lc ly sgn x14 car), μ⟩ r (40*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y7 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e n : ℕ) y7 ((st+16*n : ℕ) : ℤ) x9 u lc ly sgn y14 car) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hc16 : ((16 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hw16
  have hc2 : ((2 : ℕ) : ℤ) ≤ lim.word := by norm_num; omega
  refine IEnds.for (fun j σ' r' => (∃ y7 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e j : ℕ) y7 ((st+16*j : ℕ) : ℤ) x9 u lc ly sgn y14 car)) ∧ r' = r ∧ σ'.mem = μ) n 13 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x14, ?_⟩, rfl, rfl⟩
    simp [wbD3Fr, wbPre, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y14, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    unfold wbD3Prod wbD3Fr
    obtain ⟨t2, -, -, -, t7, he, he4⟩ := hT j hj
    have hl := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, ((wbPre e j : ℕ) : ℤ), y7, ((st+16*j : ℕ) : ℤ), x9, u, lc, ly, sgn, y14, car], mem⟩)
      (r := r') (a := 8) (c := 2) (A := st+16*j) (by simp [frame]) (by omega) hsw
      (by have := t7 2 (by omega) (by omega); simpa using this)
    have hN1 : wbPre e (j+1) ≤ wbPre e n := wbD3_pre_mono e (fun q hq => (hT q hq).2.2.2.2.2.1) (by omega)
    have hN2 : (wbPre e j : ℤ) * (e j : ℤ) ≤ lim.word := by
      have : ((wbPre e (j+1) : ℕ) : ℤ) ≤ lim.word := by
        have : ((wbPre e (j+1) : ℕ) : ℤ) ≤ ((wbPre e n : ℕ) : ℤ) := by exact_mod_cast hN1
        omega
      rw [wbD0_pre_succ] at this; push_cast at this; exact this
    have hN3 : 0 ≤ (wbPre e j : ℤ) * (e j : ℤ) := by positivity
    have hN4 : (wbPre e (j+1) : ℤ) = (wbPre e j : ℤ) * (e j : ℤ) := by rw [wbD0_pre_succ]; push_cast; ring
    have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
      have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
      omega
    refine IEnds.setToThen ((e j : ℕ) : ℤ) ⟨hl.1, by rw [hl.2.1]; exact t2⟩ hl.2.2 (by simp [Expr.cost]) ?_
    simp only [setLocal]
    d0set (((wbPre e (j+1) : ℕ)) : ℤ)
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨?_, ?_⟩
    · simp [frame, wbD3Fr] at hc ⊢
      exact hc
    · refine ⟨⟨((j+1 : ℕ) : ℤ), ((e j : ℕ) : ℤ), ?_⟩, rfl, rfl⟩
      show Function.update _ 7 _ = _
      rw [update_frame_setLocal]
      simp [wbD3Fr]
  · intro σ' r' _ h
    exact ⟨h.2.1, h.2.2, h.1⟩
  · rintro j σ' r' hj hc ⟨⟨y7, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

end


theorem wbD3_wr_step {dg j : ℕ} {F : ℕ → ℤ} {μ mem : ℕ → ℤ} {r r' : Set ℤ} (v : ℤ) (hv : v = F j)
    (h : WrR dg F 0 j μ mem r r') :
    WrR dg F 0 (j+1) μ (Function.update mem (dg+j) v) r (insert (((dg+j : ℕ)) : ℤ) r') := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun z hz => ?_, fun q hq => ?_, h3.trans (Set.subset_insert _ _), fun q hq => ?_⟩
  · rw [Function.update_of_ne (by omega)]
    exact h1 z (by omega)
  · by_cases hqj : q = j
    · subst hqj; simp [hv]
    · rw [Function.update_of_ne (by omega)]
      simpa using h2 q (by omega)
  · by_cases hqj : q = j
    · subst hqj; simp
    · exact Set.mem_insert_of_mem _ (by simpa using h4 q (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem wbD3_zero_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ}
    {N x7 sp x9 u lc ly sgn x14 car : ℤ} (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Zero)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 sp x9 u lc ly sgn x14 car), μ⟩ r (40*n+20)
      fun σ' r' => (∃ y7 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 sp x9 u lc ly sgn x14 car)) ∧
        WrR dg (fun _ => 0) 0 n μ σ'.mem r r' := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y7 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 sp x9 u lc ly sgn x14 car)) ∧
      WrR dg (fun _ => 0) 0 j μ σ'.mem r r') n 13 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, ?_⟩, WrR.zero⟩
    simp [wbD3Fr, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, hloc⟩, hW⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hc
    subst hloc
    simp [frame, wbD3Fr] at hc
    unfold wbD3Zero wbD3Fr
    have hdj : ((dg+j : ℕ) : ℤ) ≤ lim.word := by
      have : ((dg+j : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+j ≤ lim.space by omega)
      omega
    d0store (dg+j) (0 : ℤ)
    refine IEnds.skip ⟨hc, ⟨j+1, ?_⟩, ?_⟩
    · show Function.update _ 7 _ = _
      rw [update_frame_setLocal]
      simp [wbD3Fr]
    · exact wbD3_wr_step 0 rfl hW
  · intro σ' r' _ h
    exact h
  · rintro j σ' r' hj hc ⟨⟨y7, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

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
# L2 writer, outer tables, D3: the accumulation loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `x := M(v a + k c) ; s` on a frame. -/
theorem IEnds.d3ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x a c A : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (h : l.getD a 0 = A) (hA : A+c < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+c : ℕ) : ℤ) ∈ r) (hz : μ (A+c) = z) (hT : 5 ≤ T)
    (cont : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' k c)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have hl := wbD3_ld (lim := lim) (σ := ⟨frame l, μ⟩) (r := r) (a := a) (c := c) (A := A)
    (by simpa [frame] using h) hA hsw hr
  refine IEnds.setToThen z ⟨hl.1, by rw [hl.2.1]; exact hz⟩ hl.2.2 (by simp [Expr.cost]; omega) ?_
  exact cont.mono (by simp [Expr.cost]) (fun _ _ h => h)

/-- `x := M(v a + v b) ; s` on a frame. -/
theorem IEnds.d3ld2Then {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T x a b A B : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (ha : l.getD a 0 = A) (hb : l.getD b 0 = B)
    (hA : A+B < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hr : ((A+B : ℕ) : ℤ) ∈ r)
    (hz : μ (A+B) = z) (hT : 5 ≤ T)
    (cont : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) :
    IEnds lim P d (.set x (M (v a +' v b)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame l, μ⟩) (r := r) (a := a) (b := b) (A := A) (B := B)
    (by simpa [frame] using ha) (by simpa [frame] using hb) hA hsw hr
  refine IEnds.setToThen z ⟨hl.1, by rw [hl.2.1]; exact hz⟩ hl.2.2 (by simp [Expr.cost]; omega) ?_
  exact cont.mono (by simp [Expr.cost]) (fun _ _ h => h)

end


section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The partial sum of digit times weight. -/
def wbD3Ps (e w : ℕ → ℕ) (u j : ℕ) : ℕ := ∑ p ∈ range j, wbDig e u p*w p

set_option maxHeartbeats 4000000 in
theorem wbD3_acc_round {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 x14 car : ℤ} {u j : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word) (hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word)
    (hj : j < n) (y7 y9 y14 : ℤ) (hy7 : y7 = j) :
    IEnds lim P d wbD3Acc ⟨frame (wbD3Fr st n Y b0 stride dg N y7 ((st+16*j : ℕ) : ℤ) y9 u
        ((wbD3Ps e cm u j : ℕ) : ℤ) ((wbD3Ps e ym u j : ℕ) : ℤ) (wbD3SgnP e sg u j) y14 car), mem⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = mem ∧ ∃ z9 z14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*(j+1) : ℕ) : ℤ) z9 u ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ((wbD3Ps e ym u (j+1) : ℕ) : ℤ)
        (wbD3SgnP e sg u (j+1)) z14 car) := by
  obtain ⟨t2, t5, t6, t7, tl, he, he4⟩ := hT j hj
  obtain ⟨d1, d2⟩ := hD j hj
  have hpre1 : wbD3Ps e cm u (j+1) ≤ wbLin n e cm u := wbD3_lin_prefix_le n e cm u (j+1) (by omega)
  have hpre2 : wbD3Ps e ym u (j+1) ≤ wbLin n e ym u := wbD3_lin_prefix_le n e ym u (j+1) (by omega)
  have hps1 : wbD3Ps e cm u (j+1) = wbD3Ps e cm u j + wbDig e u j * cm j := by
    unfold wbD3Ps; rw [Finset.sum_range_succ]
  have hps2 : wbD3Ps e ym u (j+1) = wbD3Ps e ym u j + wbDig e u j * ym j := by
    unfold wbD3Ps; rw [Finset.sum_range_succ]
  have hw1 : ((wbDig e u j * cm j : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbDig e u j * cm j : ℕ) : ℤ) ≤ ((wbLin n e cm u : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hw2 : ((wbDig e u j * ym j : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbDig e u j * ym j : ℕ) : ℤ) ≤ ((wbLin n e ym u : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have hw3 : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ ((wbLin n e cm u : ℕ) : ℤ) := by exact_mod_cast hpre1
    omega
  have hw4 : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ ((wbLin n e ym u : ℕ) : ℤ) := by exact_mod_cast hpre2
    omega
  have hm1 : (((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ)) ≤ lim.word := by exact_mod_cast hw1
  have hm2 : (((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ)) ≤ lim.word := by exact_mod_cast hw2
  have hm1' : 0 ≤ (((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ)) := by positivity
  have hm2' : 0 ≤ (((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ)) := by positivity
  have hs1 : ((wbD3Ps e cm u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) ≤ lim.word := hw3
    rw [hps1] at this; push_cast at this; exact this
  have hs2 : ((wbD3Ps e ym u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ) ≤ lim.word := by
    have : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) ≤ lim.word := hw4
    rw [hps2] at this; push_cast at this; exact this
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  have hc16 : ((16 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hw16
  have hps1z : ((wbD3Ps e cm u (j+1) : ℕ) : ℤ) = ((wbD3Ps e cm u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (cm j : ℤ) := by
    rw [hps1]; push_cast; ring
  have hps2z : ((wbD3Ps e ym u (j+1) : ℕ) : ℤ) = ((wbD3Ps e ym u j : ℕ) : ℤ) + ((wbDig e u j : ℕ) : ℤ) * (ym j : ℤ) := by
    rw [hps2]; push_cast; ring
  have hsgn : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j * (if sg j = 1 ∧ wbDig e u j = 1 then -1 else 1) := by
    unfold wbD3SgnP; rw [Finset.prod_range_succ]
  have hsgb : -1 ≤ wbD3SgnP e sg u j ∧ wbD3SgnP e sg u j ≤ 1 := by
    rcases wbD3_sgn_abs e sg u j with h | h <;> rw [h] <;> omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD3Acc wbD3Fr
  subst hy7
  refine IEnds.d3ld2Then _ (A := dg) (B := j) (by simp) (by simp) (by omega) hsw d2 d1 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ldThen _ (A := st+16*j) (by simp) (by omega) hsw (by simpa using tl 5 (by omega) (by omega)) t5 (by norm_num) ?_
  simp only [setLocal]
  d0set (((wbDig e u j * cm j : ℕ)) : ℤ)
  d0set (((wbD3Ps e cm u (j+1) : ℕ)) : ℤ)
  refine IEnds.d3ldThen _ (A := st+16*j) (by simp) (by omega) hsw (by simpa using tl 6 (by omega) (by omega)) t6 (by norm_num) ?_
  simp only [setLocal]
  d0set (((wbDig e u j * ym j : ℕ)) : ℤ)
  d0set (((wbD3Ps e ym u (j+1) : ℕ)) : ℤ)
  have hld7 := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
      ((wbDig e u j : ℕ) : ℤ), u, ((wbD3Ps e cm u (j+1) : ℕ) : ℤ), ((wbD3Ps e ym u (j+1) : ℕ) : ℤ),
      wbD3SgnP e sg u j, ((wbDig e u j * ym j : ℕ) : ℤ), car], mem⟩) (r := r) (a := 8) (c := 7) (A := st+16*j)
    (by simp [frame]) (by omega) hsw (by simpa using tl 7 (by omega) (by omega))
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ),
      ((st+16*j : ℕ) : ℤ), ((wbDig e u j : ℕ) : ℤ), u, ((wbD3Ps e cm u (j+1) : ℕ) : ℤ),
      ((wbD3Ps e ym u (j+1) : ℕ) : ℤ), wbD3SgnP e sg u (j+1), ((wbDig e u j * ym j : ℕ) : ℤ), car], mem⟩ ∧ r' = r)
    ⟨hld7.1, hz1⟩ ⟨hld7.2.2, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    simp only [Cond.Holds] at h1
    rw [hld7.2.1] at h1
    have h1' : sg j = 1 := by
      have := t7; simp [Expr.val] at h1; rw [this] at h1; exact_mod_cast h1
    refine IEnds.ite ⟨by simp [Expr.Safe, Expr.val, frame, wbD3Fr], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : wbDig e u j = 1 := by exact_mod_cast h2
      have hsg' : wbD3SgnP e sg u (j+1) = -wbD3SgnP e sg u j := by rw [hsgn]; simp [h1', h2']
      refine IEnds.setToThen (-wbD3SgnP e sg u j) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost]) ?_
      simp only [setLocal]
      rw [← hsg']
      exact IEnds.skip ⟨rfl, rfl⟩
    · intro h2
      simp only [Cond.Holds, Expr.val, frame, List.getD_cons_succ, List.getD_cons_zero] at h2
      have h2' : ¬ wbDig e u j = 1 := by exact_mod_cast h2
      have hsg' : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j := by rw [hsgn]; simp [h2']
      rw [hsg']
      exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    simp only [Cond.Holds] at h1
    rw [hld7.2.1] at h1
    have h1' : ¬ sg j = 1 := by
      intro h; apply h1; simp [Expr.val]; rw [t7]; exact_mod_cast h
    have hsg' : wbD3SgnP e sg u (j+1) = wbD3SgnP e sg u j := by rw [hsgn]; simp [h1']
    rw [hsg']
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, ((wbDig e u j : ℕ) : ℤ), ((wbDig e u j * ym j : ℕ) : ℤ), ?_⟩
    simp [wbD3Fr]

end


section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_acc_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 x14 car : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word) (hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Acc)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 st x9 u 0 0 1 x14 car), mem⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = mem ∧ ∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*n : ℕ) : ℤ) y9 u ((wbLin n e cm u : ℕ) : ℤ) ((wbLin n e ym u : ℕ) : ℤ)
        (wbSgnG n e sg u) y14 car) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun j σ' r' => (∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*j : ℕ) : ℤ) y9 u ((wbD3Ps e cm u j : ℕ) : ℤ) ((wbD3Ps e ym u j : ℕ) : ℤ)
        (wbD3SgnP e sg u j) y14 car)) ∧ r' = r ∧ σ'.mem = mem) n 80 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x9, x14, ?_⟩, rfl, rfl⟩
    simp [wbD3Fr, wbD3Ps, wbD3SgnP, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD3Fr] at hc
    have hR := wbD3_acc_round (lim := lim) (P := P) (d := d) (N := N) (x7 := 0) (x9 := y9) (x14 := y14) (car := car)
      (Y := Y) (b0 := b0) (stride := stride) hT hD hdg hsp hsw hw16 hlc hly hj y7 y9 y14 hc
    refine (hR.mono le_rfl ?_)
    rintro σ'' r'' ⟨rfl, hm2, z9, z14, hl2⟩
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), z9, z14, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD3Fr, frame, hc]
    · rw [← hc]
      show Function.update σ''.loc 7 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr, hc]
  · intro σ' r' _ h
    obtain ⟨⟨y7, y9, y14, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y7, y9, y14, hl⟩
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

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
# L2 writer, outer tables, D3: the carry loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_carry_round {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N u lc ly sgn : ℤ} {j c D : ℕ} (hT : WBD3Tab mem r st n e cm ym sg) (hj : j < n)
    (hD : mem (dg+j) = (D : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r) (hDl : D < e j) (hc : c = 0 ∨ c = 1)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (y9 y14 : ℤ) :
    IEnds lim P d wbD3Carry ⟨frame (wbD3Fr st n Y b0 stride dg N j ((st+16*j : ℕ) : ℤ) y9 u lc ly sgn y14 c), mem⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = Function.update mem (dg+j) (wbD3Nd c D (e j)) ∧
        ∃ z9 z14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N j ((st+16*(j+1) : ℕ) : ℤ) z9 u lc ly sgn z14
          (wbD3Nc c D (e j))) := by
  obtain ⟨t2, t5, t6, t7, tl, he, he4⟩ := hT j hj
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have hspj : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*j+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*j+16 ≤ lim.space by omega)
    omega
  unfold wbD3Carry wbD3Fr
  have hld := wbD3_ld2 (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
      y9, u, lc, ly, sgn, y14, (c : ℤ)], mem⟩) (r := r) (a := 5) (b := 7) (A := dg) (B := j)
    (by simp [frame]) (by simp [frame]) (by omega) hsw (by exact_mod_cast hD.2)
  refine IEnds.d0iteThen (T₁ := 60) (Q₁ := fun σ' r' => r' = r ∧ σ'.mem = Function.update mem (dg+j) (wbD3Nd c D (e j)) ∧
      ∃ z9 : ℤ, σ'.loc = frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        z9, u, lc, ly, sgn, y14, (wbD3Nc c D (e j) : ℕ)])
    ⟨by simp [Cond.Safe, Expr.Safe, frame], hz1⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hc1 : c = 1 := by
      simp [Cond.Holds, Expr.val, frame] at h1
      exact_mod_cast h1
    subst hc1
    have hNd : wbD3Nd 1 D (e j) = if D+1 = e j then 0 else D+1 := by simp [wbD3Nd]
    refine IEnds.setToThen ((D+1 : ℕ) : ℤ) ⟨⟨hld.1, by simp [Expr.Safe]; omega, ?_⟩, ?_⟩ ⟨hld.2.2, trivial⟩ (by simp [Expr.cost]) ?_
    · have hv := hld.2.1.trans hD.1
      simp only [Expr.val, Op.eval] at hv ⊢
      rw [hv, abs_le]; push_cast
      have : (e j : ℤ) ≤ 4 := by exact_mod_cast he4
      have : (4:ℤ) ≤ lim.word := by omega
      constructor <;> omega
    · have hv := hld.2.1.trans hD.1
      simp only [Expr.val, Op.eval] at hv ⊢
      rw [hv]; push_cast; rfl
    · simp only [setLocal]
      have hg := wbD3_ld (lim := lim) (σ := ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        ((D+1 : ℕ) : ℤ), u, lc, ly, sgn, y14, (1 : ℕ)], mem⟩) (r := r) (a := 8) (c := 2) (A := st+16*j)
        (by simp [frame]) (by omega) hsw (by simpa using tl 2 (by omega) (by omega))
      have hev : Expr.val ⟨frame [(st : ℤ), n, Y, b0, stride, dg, N, (j : ℤ), ((st+16*j : ℕ) : ℤ),
        ((D+1 : ℕ) : ℤ), u, lc, ly, sgn, y14, (1 : ℕ)], mem⟩ (M (v 8 +' k 2)) = (e j : ℤ) := hg.2.1.trans t2
      have hrd : (dg + j : ℕ) < lim.space := by omega
      refine IEnds.ite ⟨by simp [Cond.Safe, Expr.Safe, frame], hg.1⟩ ⟨trivial, hg.2.2⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost])
      · intro h2
        simp only [Cond.Holds] at h2
        rw [hev] at h2
        have h2' : D+1 = e j := by simp [Expr.val, frame] at h2; exact_mod_cast h2
        refine IEnds.storeToThen (dg+j) 0 ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
        rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
        refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
        simp [wbD3Nd, h2']
      · intro h2
        simp only [Cond.Holds] at h2
        rw [hev] at h2
        have h2' : ¬ D+1 = e j := by
          intro h; apply h2; simp [Expr.val, frame]; exact_mod_cast h
        refine IEnds.storeToThen (dg+j) ((D+1 : ℕ) : ℤ) ⟨⟨(by d0safe), (by d0val)⟩, ⟨(by d0safe), (by d0val)⟩, hrd⟩ (by d0reads) (by d0reads) (by simp [Expr.cost]) ?_
        rw [Set.insert_eq_of_mem (by exact_mod_cast hD.2)]
        d0set (0 : ℤ)
        refine IEnds.skip ⟨rfl, ?_, ((D+1 : ℕ) : ℤ), by simp [wbD3Nc, h2']⟩
        simp [wbD3Nd, h2']
  · intro h1
    have hc0 : c = 0 := by
      rcases hc with h | h
      · exact h
      · exfalso; apply h1; simp [Cond.Holds, Expr.val, frame, h]
    subst hc0
    refine IEnds.skip ⟨rfl, ?_, y9, by simp [wbD3Nc]⟩
    simp only [wbD3Nd]
    simp only [if_neg (by omega : ¬ (0 = 1))]
    rw [← hD.1]; simp
  · rintro σ' r' ⟨rfl, hm, z9, hl⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hl hm
    subst hl hm
    d0set (((st+16*(j+1) : ℕ)) : ℤ)
    refine IEnds.skip ⟨rfl, rfl, z9, y14, ?_⟩
    simp [wbD3Fr]
end


theorem wbD3_tab_of_eq {mem mem' : ℕ → ℤ} {r : Set ℤ} {st n dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (hdg : st+16*n ≤ dg)
    (h : ∀ z, z < dg → mem' z = mem z) : WBD3Tab mem' r st n e cm ym sg := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
  refine ⟨?_, ?_, ?_, ?_, f, g, h'⟩
  · rw [h _ (by omega)]; exact a
  · rw [h _ (by omega)]; exact b
  · rw [h _ (by omega)]; exact c
  · rw [h _ (by omega)]; exact d

theorem wbD3_tab_mono {mem : ℕ → ℤ} {r r' : Set ℤ} {st n : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (h : r ⊆ r') : WBD3Tab mem r' st n e cm ym sg := by
  intro p hp
  obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
  exact ⟨a, b, c, d, fun i hi hi2 => h (f i hi hi2), g, h'⟩

theorem wbD3_cin_le (e : ℕ → ℕ) (u p : ℕ) : wbD3Cin e u p = 0 ∨ wbD3Cin e u p = 1 := by
  unfold wbD3Cin; split <;> simp

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem wbD3_carry_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N x7 x9 lc ly sgn x14 : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 7 (v 1) wbD3Carry)
      ⟨frame (wbD3Fr st n Y b0 stride dg N x7 st x9 u lc ly sgn x14 1), mem⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = mem z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig e (u+1) p) ∧
        ∃ y7 y9 y14 c : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7 ((st+16*n : ℕ) : ℤ) y9 u lc ly sgn y14 c) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  refine IEnds.for (fun j σ' r' => (∃ y7 y9 y14 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N y7
        ((st+16*j : ℕ) : ℤ) y9 u lc ly sgn y14 ((wbD3Cin e u j : ℕ) : ℤ))) ∧ r' = r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z = mem z) ∧
        (∀ p < n, σ'.mem (dg+p) = if p < j then (wbDig e (u+1) p : ℤ) else (wbDig e u p : ℤ))) n 80 ?_ ?_ ?_ ?_ hnw
    (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, x9, x14, ?_⟩, rfl, fun z _ => rfl, fun p hp => by simpa using (hD p hp).1⟩
    simp [wbD3Fr, wbD3_cin_zero, update_frame_setLocal]
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hloc⟩, hr, hout, hdig⟩
    obtain ⟨loc, mem'⟩ := σ'
    simp only at hloc hout hdig hc
    subst hloc hr
    simp [frame, wbD3Fr] at hc
    have hT' : WBD3Tab mem' r' st n e cm ym sg :=
      wbD3_tab_of_eq hT hdg (fun z hz => hout z (by omega))
    have hDj : mem' (dg+j) = (wbDig e u j : ℕ) ∧ ((dg+j : ℕ) : ℤ) ∈ r' := by
      refine ⟨?_, (hD j hj).2⟩
      have := hdig j hj
      simpa using this
    have hR := wbD3_carry_round (lim := lim) (P := P) (d := d) (N := N) (u := u) (lc := lc) (ly := ly)
      (sgn := sgn) (Y := Y) (b0 := b0) (stride := stride) (j := j) (c := wbD3Cin e u j)
      hT' hj hDj (wbD3_dig_lt e u j (hpos j hj)) (wbD3_cin_le e u j) hdg hsp hsw hw16 y9 y14
    subst hc
    have hodo := wbD3_odo (e := e) (u := u) (p := j) (fun q hq => hpos q (by omega)) (hpos j hj)
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z9, z14, hl2⟩
    refine ⟨?_, ⟨((j+1 : ℕ) : ℤ), z9, z14, ?_⟩, rfl, ?_, ?_⟩
    · rw [hl2]; simp [wbD3Fr, frame]
    · show Function.update σ''.loc 7 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr, hodo.2]
    · intro z hz
      rw [hm2, Function.update_of_ne (by omega)]
      exact hout z hz
    · intro p hp
      rw [hm2]
      by_cases hpj : p = j
      · subst hpj
        simp [hodo.1]
      · rw [Function.update_of_ne (by omega), hdig p hp]
        have : (p < j+1) ↔ p < j := by omega
        simp [this]
  · intro σ' r' _ h
    obtain ⟨⟨y7, y9, y14, hl⟩, hr, hm, hdg'⟩ := h
    refine ⟨hr, hm, fun p hp => ?_, y7, y9, y14, _, hl⟩
    simpa [hp] using hdg' p hp
  · rintro j σ' r' hj hc ⟨⟨y7, y9, y14, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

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
# L2 writer, outer tables, D3: one outer round
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbD3_tab_of_eq' {mem mem' : ℕ → ℤ} {r r' : Set ℤ} {st n dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r st n e cm ym sg) (hdg : st+16*n ≤ dg) (hr : r ⊆ r')
    (h : ∀ z, st ≤ z → z < dg → mem' z = mem z) : WBD3Tab mem' r' st n e cm ym sg :=
  by
    refine wbD3_tab_mono ?_ hr
    intro p hp
    obtain ⟨a, b, c, d, f, g, h'⟩ := hT p hp
    refine ⟨?_, ?_, ?_, ?_, f, g, h'⟩
    · rw [h _ (by omega) (by omega)]; exact a
    · rw [h _ (by omega) (by omega)]; exact b
    · rw [h _ (by omega) (by omega)]; exact c
    · rw [h _ (by omega) (by omega)]; exact d

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_body_iends {mem : ℕ → ℤ} {r : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {N y7 y8 y9 y11 y12 y13 y14 y15 : ℤ} {u : ℕ} (hT : WBD3Tab mem r st n e cm ym sg)
    (hD : ∀ p < n, mem (dg+p) = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hdg : st+16*n ≤ dg)
    (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (hw16 : (16 : ℤ) ≤ lim.word)
    (hk : b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hY : ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word) :
    IEnds lim P d wbD3Body ⟨frame (wbD3Fr st n Y b0 stride dg N y7 y8 y9 u y11 y12 y13 y14 y15), mem⟩ r
      (250*n+150)
      fun σ' r' => r' = insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r ∧
        (∀ z, ¬ (dg ≤ z ∧ z < dg+n) → σ'.mem z =
          Function.update mem (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * mem (Y+wbLin n e ym u)) z) ∧
        (∀ p < n, σ'.mem (dg+p) = wbDig e (u+1) p) ∧
        ∃ a7 a8 a9 a11 a12 a13 a14 a15 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg N a7 a8 a9 u a11 a12 a13 a14 a15) := by
  have hlc : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.word := by
    have : wbLin n e cm u ≤ stride*wbLin n e cm u := Nat.le_mul_of_pos_left _ hs1
    have : ((wbLin n e cm u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbLin n e cm u ≤ lim.space by omega)
    omega
  have hly : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbLin n e ym u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbLin n e ym u ≤ lim.space by omega)
    omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  unfold wbD3Body wbD3Fr
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (100*n+20) (wbD3_acc_iends (lim := lim) (P := P) (d := d) (N := N) (x7 := y7) (x9 := y9)
    (x14 := y14) (car := y15) (Y := Y) (b0 := b0) (stride := stride) hT hD hdg hsp hsw hw16 hlc hly) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, a7, a9, a14, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  have hl := wbD3_ld2 (lim := lim) (σ := ⟨frame (wbD3Fr (st : ℤ) (n : ℤ) (Y : ℤ) (b0 : ℤ) (stride : ℤ) (dg : ℤ) N a7
      ((st+16*n : ℕ) : ℤ) a9 (u : ℤ) ((wbLin n e cm u : ℕ) : ℤ) ((wbLin n e ym u : ℕ) : ℤ) (wbSgnG n e sg u) a14 y15), m'⟩)
    (r := r') (a := 2) (b := 12) (A := Y) (B := wbLin n e ym u) (by simp [frame, wbD3Fr]) (by simp [frame, wbD3Fr])
    (by omega) hsw hY.1
  have hsgb : -1 ≤ wbSgnG n e sg u ∧ wbSgnG n e sg u ≤ 1 := by
    have := wbD3_sgn_abs e sg u n
    unfold wbD3SgnP at this
    unfold wbSgnG
    rcases this with h | h <;> rw [h] <;> omega
  have hkw : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ≤ lim.word := by
    have : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show b0+stride*wbLin n e cm u ≤ lim.space by omega)
    omega
  have hkv : ((b0+stride*wbLin n e cm u : ℕ) : ℤ) = (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) := by push_cast; ring
  have hmul : |wbSgnG n e sg u * m' (Y+wbLin n e ym u)| ≤ lim.word := by
    rw [abs_mul]
    have : |wbSgnG n e sg u| ≤ 1 := by rw [abs_le]; omega
    calc _ ≤ 1 * |m' (Y+wbLin n e ym u)| := by gcongr
      _ ≤ _ := by linarith [hY.2.2.2]
  have hk0 : (0 : ℤ) ≤ (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) := by positivity
  have hkw' : (b0 : ℤ) + stride * (wbLin n e cm u : ℕ) ≤ lim.word := by rw [← hkv]; exact hkw
  have hsm : (stride : ℤ) * (wbLin n e cm u : ℕ) ≤ lim.word := by
    have : (0:ℤ) ≤ b0 := by positivity
    omega
  have hsm0 : (0 : ℤ) ≤ (stride : ℤ) * (wbLin n e cm u : ℕ) := by positivity
  refine IEnds.storeToThen (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u))
    ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, by omega⟩ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, wbD3Fr, abs_le]
    omega
  · simp [Expr.val, Op.eval, frame, wbD3Fr]
  · refine ⟨trivial, hl.1, ?_⟩
    have hv := hl.2.1
    simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]
    simp [frame, wbD3Fr]
    first | exact hmul | (rw [← abs_mul]; exact hmul)
  · show Op.mul.eval _ _ = _
    have hv := hl.2.1
    simp only [Expr.val, Op.eval] at hv ⊢
    rw [hv]
    simp [frame, wbD3Fr]
  · simp [OracleNativeExpressionReads]
  · simp only [OracleNativeExpressionReads]
    exact ⟨trivial, hl.2.2⟩
  · have hkst : ∀ z, st ≤ z → z < dg+n → (b0+stride*wbLin n e cm u) ≠ z := by intro z h1 h2 h3; omega
    simp only [wbD3Fr]
    d0set (1 : ℤ)
    d0set ((st : ℕ) : ℤ)
    have hT2 : WBD3Tab (Function.update m' (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u)))
        (insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r') st n e cm ym sg :=
      wbD3_tab_of_eq' hT hdg (Set.subset_insert _ _) (fun z h1 h2 => Function.update_of_ne (by omega) _ _)
    have hD2 : ∀ p < n, Function.update m' (b0+stride*wbLin n e cm u) (wbSgnG n e sg u * m' (Y+wbLin n e ym u)) (dg+p)
        = wbDig e u p ∧ ((dg+p : ℕ) : ℤ) ∈ insert ((b0+stride*wbLin n e cm u : ℕ) : ℤ) r' := by
      intro p hp
      refine ⟨?_, Set.mem_insert_of_mem _ (hD p hp).2⟩
      rw [Function.update_of_ne (by omega)]
      exact (hD p hp).1
    refine (wbD3_carry_iends (lim := lim) (P := P) (d := d) (N := N) (x7 := a7) (x9 := a9)
      (lc := ((wbLin n e cm u : ℕ) : ℤ)) (ly := ((wbLin n e ym u : ℕ) : ℤ)) (sgn := wbSgnG n e sg u) (x14 := a14)
      (Y := Y) (b0 := b0) (stride := stride) hT2 hD2 hdg hsp hsw hw16).mono (by simp [Expr.cost]; omega) ?_
    rintro σ' r'' ⟨rfl, hout, hdig, c7, c9, c14, cc, hl2⟩
    refine ⟨rfl, fun z hz => hout z hz, hdig, c7, ((st+16*n : ℕ) : ℤ), c9, ((wbLin n e cm u : ℕ) : ℤ),
      ((wbLin n e ym u : ℕ) : ℤ), wbSgnG n e sg u, c14, cc, ?_⟩
    rw [hl2]; simp [wbD3Fr]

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
# L2 writer, outer tables, D3: the outer loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_outer_iends {mem μ1 : ℕ → ℤ} {r0 r1 : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    {a7 a8 a9 a10 a11 a12 a13 a14 a15 : ℤ} (hT : WBD3Tab mem r0 st n e cm ym sg)
    (hmem : ∀ z, ¬ (dg ≤ z ∧ z < dg+n) → μ1 z = mem z)
    (hdig0 : ∀ p < n, μ1 (dg+p) = wbDig e 0 p ∧ ((dg+p : ℕ) : ℤ) ∈ r1) (hr01 : r0 ⊆ r1)
    (hk : ∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u')
    (hY : ∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r0 ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 10 (v 6) wbD3Body)
      ⟨frame (wbD3Fr st n Y b0 stride dg (wbPre e n : ℕ) a7 a8 a9 a10 a11 a12 a13 a14 a15), μ1⟩ r1
      (300*((wbPre e n+1)*(n+1)))
      fun σ' r' => r1 ⊆ r' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (b0+stride*wbLin n e cm u) = wbSgnG n e sg u * mem (Y+wbLin n e ym u) := by
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  have hkinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, b0+stride*wbLin n e cm u = b0+stride*wbLin n e cm u' → u = u' := by
    intro u hu u' hu' h
    exact hinj u hu u' hu' (Nat.eq_of_mul_eq_mul_left hs1 (by omega))
  refine IEnds.for (fun j σ' r' => (∃ c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℤ, σ'.loc = frame (wbD3Fr st n Y b0 stride dg
        (wbPre e n : ℕ) c7 c8 c9 c10 c11 c12 c13 c14 c15)) ∧ r1 ⊆ r' ∧
      (∀ z, ((z < dg ∧ ∀ u' < j, z ≠ b0+stride*wbLin n e cm u') ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
      (∀ u' < j, ((b0+stride*wbLin n e cm u' : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (b0+stride*wbLin n e cm u') = wbSgnG n e sg u' * mem (Y+wbLin n e ym u')) ∧
      (∀ p < n, σ'.mem (dg+p) = wbDig e j p ∧ ((dg+p : ℕ) : ℤ) ∈ r')) (wbPre e n) (250*n+150) ?_ ?_ ?_ ?_ hNw
    (by simp [Expr.cost]; nlinarith)
  · refine ⟨⟨a7, a8, a9, 0, a11, a12, a13, a14, a15, ?_⟩, subset_rfl, ?_, fun u' hu' => absurd hu' (by omega), hdig0⟩
    · simp [wbD3Fr, update_frame_setLocal]
    · intro z hz
      apply hmem
      rcases hz with ⟨h1, -⟩ | h1 <;> omega
  · rintro j σ' r' hj hc ⟨⟨c7, c8, c9, c10, c11, c12, c13, c14, c15, hloc⟩, hr, hout, hkey, hdg'⟩
    obtain ⟨loc, m'⟩ := σ'
    simp only at hloc hout hkey hdg' hc
    subst hloc
    simp [frame, wbD3Fr] at hc
    subst hc
    have hT' : WBD3Tab m' r' st n e cm ym sg :=
      wbD3_tab_of_eq' hT hdg (hr01.trans hr) (fun z h1 h2 => by
        rw [hout z (Or.inl ⟨h2, fun u' hu' => by have := hk u' (by omega); omega⟩)])
    obtain ⟨hY1, hY2, hY3, hY4⟩ := hY j hj
    have hYm : m' (Y+wbLin n e ym j) = mem (Y+wbLin n e ym j) := hout _ (Or.inr hY2)
    have hR := wbD3_body_iends (lim := lim) (P := P) (d := d) (N := ((wbPre e n : ℕ) : ℤ)) (u := j)
      (y7 := c7) (y8 := c8) (y9 := c9) (y11 := c11) (y12 := c12) (y13 := c13) (y14 := c14) (y15 := c15)
      hT' hdg' hdg hsp hsw hw16 (hk j hj) hs1 ⟨hr01.trans hr hY1, hY2, hY3, by rw [hYm]; exact hY4⟩
    refine hR.mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hout2, hdig2, a7', a8', a9', a11', a12', a13', a14', a15', hl2⟩
    have hkj := hk j hj
    refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hl2]; simp [wbD3Fr, frame]
    · refine ⟨a7', a8', a9', ((j+1 : ℕ) : ℤ), a11', a12', a13', a14', a15', ?_⟩
      show Function.update _ 10 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD3Fr]
    · exact hr.trans (Set.subset_insert _ _)
    · intro z hz
      show σ''.mem z = mem z
      have hnr : ¬ (dg ≤ z ∧ z < dg+n) := by
        rcases hz with ⟨h1, -⟩ | h1 <;> omega
      have hzk : z ≠ b0+stride*wbLin n e cm j := by
        rcases hz with ⟨-, h2⟩ | h1
        · exact h2 j (by omega)
        · omega
      rw [hout2 z hnr, Function.update_of_ne hzk]
      apply hout z
      rcases hz with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨h1, fun u' hu' => h2 u' (by omega)⟩
      · exact Or.inr h1
    · intro u' hu'
      show ((b0+stride*wbLin n e cm u' : ℕ) : ℤ) ∈ insert _ r' ∧ σ''.mem _ = _
      have hnr : ¬ (dg ≤ b0+stride*wbLin n e cm u' ∧ b0+stride*wbLin n e cm u' < dg+n) := by
        have := hk u' (by omega); omega
      by_cases huj : u' = j
      · subst huj
        refine ⟨Set.mem_insert _ _, ?_⟩
        rw [hout2 _ hnr, Function.update_self, hYm]
      · have hne : b0+stride*wbLin n e cm u' ≠ b0+stride*wbLin n e cm j := fun h =>
          huj (hkinj u' (by omega) j (by omega) h)
        refine ⟨Set.mem_insert_of_mem _ (hkey u' (by omega)).1, ?_⟩
        rw [hout2 _ hnr, Function.update_of_ne hne]
        exact (hkey u' (by omega)).2
    · intro p hp
      exact ⟨hdig2 p hp, Set.mem_insert_of_mem _ (hdg' p hp).2⟩
  · rintro σ' r' hc ⟨-, hr, hout, hkey, hdg'⟩
    refine ⟨hr, fun z hz => hout z ?_, fun u hu => hkey u hu⟩
    rcases hz with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1
  · rintro j σ' r' hj hc ⟨⟨c7, c8, c9, c10, c11, c12, c13, c14, c15, hl⟩, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD3Fr, frame], trivial⟩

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
# L2 writer, outer tables, D3: the whole procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD3_main_iends {mem : ℕ → ℤ} {r0 : Set ℤ} {st n Y b0 stride dg : ℕ} {e cm ym sg : ℕ → ℕ}
    (hT : WBD3Tab mem r0 st n e cm ym sg)
    (hk : ∀ u < wbPre e n, b0+stride*wbLin n e cm u < st) (hs1 : 1 ≤ stride)
    (hinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, wbLin n e cm u = wbLin n e cm u' → u = u')
    (hY : ∀ u < wbPre e n, ((Y+wbLin n e ym u : ℕ) : ℤ) ∈ r0 ∧ dg+n ≤ Y+wbLin n e ym u ∧
      Y+wbLin n e ym u < lim.space ∧ |mem (Y+wbLin n e ym u)| ≤ lim.word)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) :
    IEnds lim P d wbD3Main ⟨frame (wbD3Fr st n Y b0 stride dg 0 0 0 0 0 0 0 0 0 0), mem⟩ r0
      (400*((wbPre e n+1)*(n+1)))
      fun σ' r' => r0 ⊆ r' ∧
        (∀ z, ((z < dg ∧ ∀ u < wbPre e n, z ≠ b0+stride*wbLin n e cm u) ∨ dg+n ≤ z) → σ'.mem z = mem z) ∧
        ∀ u < wbPre e n, ((b0+stride*wbLin n e cm u : ℕ) : ℤ) ∈ r' ∧
          σ'.mem (b0+stride*wbLin n e cm u) = wbSgnG n e sg u * mem (Y+wbLin n e ym u) := by
  have hpos : ∀ q < n, 1 ≤ e q := fun q hq => (hT q hq).2.2.2.2.2.1
  have hkinj : ∀ u < wbPre e n, ∀ u' < wbPre e n, b0+stride*wbLin n e cm u = b0+stride*wbLin n e cm u' → u = u' := by
    intro u hu u' hu' h
    exact hinj u hu u' hu' (Nat.eq_of_mul_eq_mul_left hs1 (by omega))
  have hNst : wbPre e n ≤ st := wbD3_card_le (fun u => b0+stride*wbLin n e cm u) hk hkinj
  have hNp : 0 < wbPre e n := wbD3_pre_pos e hpos
  have hNw : ((wbPre e n : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbPre e n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show wbPre e n ≤ lim.space by omega)
    omega
  have hcost : 80*n+60 ≤ 100*((wbPre e n+1)*(n+1)) := by nlinarith
  have hcost2 : 400*((wbPre e n+1)*(n+1)) = 100*((wbPre e n+1)*(n+1)) + 300*((wbPre e n+1)*(n+1)) := by ring
  unfold wbD3Main wbD3Fr
  d0set (1 : ℤ)
  d0set ((st : ℕ) : ℤ)
  refine IEnds.seq (40*n+20) (wbD3_prod_iends (lim := lim) (P := P) (d := d) (st := st) (n := n) (Y := Y) (b0 := b0)
    (stride := stride) (dg := dg) (x7 := 0) (x9 := 0) (u := 0) (lc := 0) (ly := 0) (sgn := 0) (x14 := 0) (car := 0)
    hT hdg hsp hsw hNw hw16) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r' ⟨rfl, hm, y7, y14, hl⟩
  obtain ⟨loc, m'⟩ := σ'
  change m' = mem at hm
  subst hl hm
  simp only [wbD3Fr]
  refine IEnds.seq (40*n+20) (wbD3_zero_iends (lim := lim) (P := P) (d := d) hsp hsw hw16) ?_ (by simp [Expr.cost]; omega)
  rintro σ' r1 ⟨⟨z7, hl⟩, hW⟩
  obtain ⟨loc, μ1⟩ := σ'
  simp only at hl hW
  subst hl
  obtain ⟨w1, w2, w3, w4⟩ := hW
  refine (wbD3_outer_iends (lim := lim) (P := P) (d := d) (mem := m') (μ1 := μ1) (r0 := r') (r1 := r1) hT
    (fun z hz => w1 z (by omega)) (fun p hp => ⟨by simpa [wbDig] using w2 p hp, by simpa using w4 p hp⟩) w3 hk hs1 hinj hY
    hdg hsp hsw hw16 hNw).mono ?_ ?_
  · simp [Expr.cost]; omega
  · rintro σ'' r'' ⟨h1, h2, h3⟩
    exact ⟨w3.trans h1, h2, h3⟩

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
# L2 writer, outer tables, D1: the code

Registers: `0 st, 1 n, 2 k, 3 W, 4 t, 5 rem, 6 cap, 7 off, 8 rl, 9 rbase, 10 mul, 11 dg, 12 out,
13 N, 14 j, 15 p, 16 sp, 17 ls, 18 tot, 19 bad, 20 s, 21 jj, 22 qq, 23 cnt, 24 tmp, 25 tmp2, 26 ptr`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

def wbD1Lsum : Stmt :=
  .set 24 (M (v 16 +' k 3)) ;; .set 25 (M (v 11 +' v 15)) ;; .set 24 (v 24 +' v 25) ;;
  .set 25 (M (v 16 +' k 4)) ;; .set 24 (v 24 *' v 25) ;; .set 24 (v 24 *' v 10) ;;
  .set 17 (v 17 +' v 24) ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Tot : Stmt :=
  .set 24 (M (v 16 +' k 3)) ;; .set 25 (M (v 26 +' k 0)) ;; .set 24 (v 24 +' v 25) ;;
  .ite (v 24 =' v 8) (.set 18 (v 18 +' k 1) ;; .skip) .skip ;;
  .set 16 (v 16 +' k 16) ;; .set 26 (v 26 +' k 1) ;; .skip

def wbD1Inner : Stmt :=
  .set 25 (v 22 +' v 7) ;; .set 24 (v 25 *' k 16) ;; .set 24 (v 24 +' v 0) ;;
  .set 24 (M (v 24 +' k 3)) ;; .set 25 (M (v 11 +' v 25)) ;; .set 24 (v 24 +' v 25) ;;
  .ite (v 24 =' v 8) (.set 23 (v 23 +' k 1) ;; .skip) .skip ;;
  .set 22 (v 22 +' k 1) ;;
  .ite (v 22 =' v 2) (.set 22 (k 0) ;; .skip) .skip ;; .skip

def wbD1Win : Stmt :=
  .set 23 (k 0) ;; .set 22 (v 20) ;; Stmt.for 21 (v 3) wbD1Inner ;;
  .ite (v 20 <' v 4)
    (.ite (v 6 <' v 23) .skip (.set 19 (k 1) ;; .skip))
    (.ite (v 6 <' v 23) (.set 19 (k 1) ;; .skip) .skip) ;; .skip

def wbD1Zero : Stmt := .store (v 11 +' v 15) (k 0) ;; .skip

def wbD1Prod : Stmt :=
  .set 24 (M (v 16 +' k 0)) ;; .set 13 (v 13 *' v 24) ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Carry : Stmt :=
  .ite (v 18 =' k 1)
    (.set 24 (M (v 11 +' v 15)) ;; .set 24 (v 24 +' k 1) ;; .set 25 (M (v 16 +' k 0)) ;;
     .ite (v 24 =' v 25) (.store (v 11 +' v 15) (k 0) ;; .skip)
       (.store (v 11 +' v 15) (v 24) ;; .set 18 (k 0) ;; .skip))
    .skip ;; .set 16 (v 16 +' k 16) ;; .skip

def wbD1Body : Stmt :=
  .set 17 (k 0) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Lsum ;;
  .set 18 (k 0) ;; .set 16 (v 7 *' k 16) ;; .set 16 (v 16 +' v 0) ;; .set 26 (v 11 +' v 7) ;;
  Stmt.for 15 (v 2) wbD1Tot ;;
  .ite (v 5 <' v 18) (.set 19 (k 1) ;; .skip) (.set 19 (k 0) ;; .skip) ;;
  Stmt.for 20 (v 4 +' k 1) wbD1Win ;;
  .ite (v 19 =' k 0) (.set 24 (M (v 9 +' v 17)) ;; .store (v 12 +' v 14) (v 24) ;; .skip)
    (.store (v 12 +' v 14) (k 0) ;; .skip) ;;
  .set 18 (k 1) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Carry

def wbD1Main : Stmt :=
  .set 13 (k 1) ;; .set 16 (v 0) ;; Stmt.for 15 (v 1) wbD1Prod ;;
  Stmt.for 15 (v 1) wbD1Zero ;;
  Stmt.for 14 (v 13) wbD1Body

def wbD1Lib (_ : ℕ) : Program := [wbD1Main]

/-- The register list. -/
def wbD1Fr (st n k W t rem cap off rl rbase mul dg out N j p sp ls tot bad s jj qq cnt tmp tmp2 ptr : ℤ) :
    List ℤ :=
  [st, n, k, W, t, rem, cap, off, rl, rbase, mul, dg, out, N, j, p, sp, ls, tot, bad, s, jj, qq, cnt, tmp, tmp2, ptr]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, D1: the letter-sum loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The site table facts used by the fill. -/
def WBD1Tab (μ : ℕ → ℤ) (r : Set ℤ) (st n : ℕ) (rr lo ω : ℕ → ℕ) : Prop :=
  ∀ p < n, μ (st+16*p) = rr p ∧ μ (st+16*p+3) = lo p ∧ μ (st+16*p+4) = ω p ∧
    ((st+16*p : ℕ) : ℤ) ∈ r ∧ ((st+16*p+3 : ℕ) : ℤ) ∈ r ∧ ((st+16*p+4 : ℕ) : ℤ) ∈ r ∧
    1 ≤ rr p ∧ rr p ≤ 4 ∧ lo p ≤ 4

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_lsum_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx tot bad s jj qq cnt a24 a25 ptr : ℤ} {j i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hmul : 1 ≤ mul)
    (hb : rbase + wbLsum n rr lo ω j * mul < dg) :
    IEnds lim P d wbD1Lsum ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx i
        ((st+16*i : ℕ) : ℤ) (wbD1Ps rr lo ω mul j i : ℕ) tot bad s jj qq cnt a24 a25 ptr), μ⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx i ((st+16*(i+1) : ℕ) : ℤ) (wbD1Ps rr lo ω mul j (i+1) : ℕ) tot bad s jj qq cnt b24 b25 ptr) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT i hi
  obtain ⟨d1, d2⟩ := hD i hi
  have hps := wbD1_ps_succ rr lo ω mul j i
  have hpsn : wbD1Ps rr lo ω mul j (i+1) ≤ wbLsum n rr lo ω j * mul := by
    rw [← wbD1_ps_eq n]; exact wbD1_ps_le rr lo ω mul j hi
  have hdgl : wbDig rr j i < rr i := wbD3_dig_lt rr j i hr1
  have hspw : ((st+16*i+16 : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*i+16 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*i+16 ≤ lim.space by omega)
    omega
  have hP : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) ≤ lim.word := by
    have : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show _ ≤ lim.space by omega)
    omega
  have h5 : (lo i+wbDig rr j i)*ω i ≤ (lo i+wbDig rr j i)*ω i*mul := Nat.le_mul_of_pos_right _ (by omega)
  have h8 : ((lo i+wbDig rr j i : ℕ) : ℤ) ≤ lim.word := by
    have h1 : lo i+wbDig rr j i ≤ 8 := by omega
    have h2 : ((lo i+wbDig rr j i : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    omega
  have hz5 : (((lo i+wbDig rr j i)*ω i : ℕ) : ℤ) ≤ lim.word := by
    have : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) := by
      exact_mod_cast (show (lo i+wbDig rr j i)*ω i*mul ≤ _ by omega)
    have : (((lo i+wbDig rr j i)*ω i : ℕ) : ℤ) ≤ (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) := by exact_mod_cast h5
    omega
  have hz6 : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ lim.word := by
    have : (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) ≤ ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) := by
      exact_mod_cast (show (lo i+wbDig rr j i)*ω i*mul ≤ _ by omega)
    omega
  have hz6' : (((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ)) ≤ lim.word := by
    have : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) = ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + (((lo i+wbDig rr j i)*ω i*mul : ℕ) : ℤ) := by
      rw [hps]; push_cast; ring
    omega
  unfold wbD1Lsum wbD1Fr
  refine IEnds.d3ldThen (A := st+16*i) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ld2Then (A := dg) (B := i) (x := 25) _ (by simp) (by simp) (by omega) hsw d2 d1 (by norm_num) ?_
  simp only [setLocal]
  have p1 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) ≤ lim.word := by push_cast at h8; exact h8
  have p2 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) ≤ lim.word := by push_cast at hz5; exact hz5
  have p3 : ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) ≤ lim.word := by push_cast at hz6; exact hz6
  have p4 : ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) + ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) ≤ lim.word := by
    push_cast at hz6'; exact hz6'
  have q1 : (0:ℤ) ≤ ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) := by positivity
  have q2 : (0:ℤ) ≤ ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) := by positivity
  have p5 : ((wbD1Ps rr lo ω mul j (i+1) : ℕ) : ℤ) = ((wbD1Ps rr lo ω mul j i : ℕ) : ℤ) +
      ((lo i : ℤ) + (wbDig rr j i : ℤ)) * (ω i : ℤ) * (mul : ℤ) := by rw [hps]; push_cast; ring
  d0set (((lo i+wbDig rr j i : ℕ)) : ℤ)
  refine IEnds.d3ldThen (A := st+16*i) (x := 25) (c := 4) _ (by simp) (by omega) hsw l4 t4 (by norm_num) ?_
  simp only [setLocal]
  d0set ((((lo i+wbDig rr j i)*ω i : ℕ)) : ℤ)
  d0set ((((lo i+wbDig rr j i)*ω i*mul : ℕ)) : ℤ)
  d0set (((wbD1Ps rr lo ω mul j (i+1) : ℕ)) : ℤ)
  d0set (((st+16*(i+1) : ℕ)) : ℤ)
  refine IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_lsum_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 sp tot bad s jj qq cnt a24 a25 ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hmul : 1 ≤ mul) (hb : rbase + wbLsum n rr lo ω j * mul < dg) :
    IEnds lim P d (Stmt.for 15 (v 1) wbD1Lsum) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        st 0 tot bad s jj qq cnt a24 a25 ptr), μ⟩ r (100*n+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*n : ℕ) : ℤ) (wbLsum n rr lo ω j * mul : ℕ) tot bad s jj qq cnt b24 b25 ptr) := by
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by omega)
    omega
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*i : ℕ) : ℤ) (wbD1Ps rr lo ω mul j i : ℕ) tot bad s jj qq cnt b24 b25 ptr)) ∧
        r' = r ∧ σ'.mem = μ) n 80 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1Ps, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_lsum_round (lim := lim) (P := P) (d := d) hT hD hi hdg hsp hsw hw16 hmul hb).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm⟩ := h
    refine ⟨hr, hm, y15, b24, b25, ?_⟩
    rw [hl, wbD1_ps_eq]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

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
# L2 writer, outer tables, D1: the rare total loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- The rare indicator of axis position `q`. -/
def wbD1Rho (rr lo : ℕ → ℕ) (j off rl : ℕ) (q : ℕ) : Bool :=
  decide (lo (q+off)+wbDig rr j (q+off) = rl)

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbD1_tot_round {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad s jj qq cnt a24 a25 : ℤ} {j i : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hi : i < k) (hok : off+k ≤ n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d wbD1Tot ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) bad s jj qq cnt a24 a25
        ((dg+(i+off) : ℕ) : ℤ)), μ⟩ r 80
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx x15 ((st+16*(i+1+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ)
        bad s jj qq cnt b24 b25 ((dg+(i+1+off) : ℕ) : ℤ)) := by
  obtain ⟨t0, t3, t4, l0, l3, l4, hr1, hr4, hlo⟩ := hT (i+off) (by omega)
  obtain ⟨d1, d2⟩ := hD (i+off) (by omega)
  have hdl : wbDig rr j (i+off) < rr (i+off) := wbD3_dig_lt rr j (i+off) hr1
  have hspw : ((st+16*(i+1+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+16*(i+1+off) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show st+16*(i+1+off) ≤ lim.space by omega)
    omega
  have hdw : ((dg+(i+1+off) : ℕ) : ℤ) ≤ lim.word := by
    have : ((dg+(i+1+off) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show dg+(i+1+off) ≤ lim.space by omega)
    omega
  have hts : wbD1TotN (wbD1Rho rr lo j off rl) i + 1 ≤ k := by
    unfold wbD1TotN
    calc _ ≤ ∑ q ∈ range i, 1 + 1 := by
          have := Finset.sum_le_sum (s := range i) (f := fun q => if wbD1Rho rr lo j off rl q then 1 else 0) (g := fun _ => 1)
            (fun _ _ => by split <;> simp)
          omega
      _ ≤ k := by simp; omega
  have hz1 : (1 : ℤ) ≤ lim.word := by omega
  have htw : ((wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) : ℤ) + 1 ≤ lim.word := by
    have : ((wbD1TotN (wbD1Rho rr lo j off rl) i + 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast hts
    push_cast at this; omega
  have h8 : ((lo (i+off) : ℤ) + (wbDig rr j (i+off) : ℤ)) ≤ lim.word := by
    have h1 : lo (i+off) + wbDig rr j (i+off) ≤ 8 := by omega
    have h2 : ((lo (i+off) + wbDig rr j (i+off) : ℕ) : ℤ) ≤ 8 := by exact_mod_cast h1
    push_cast at h2; omega
  unfold wbD1Tot wbD1Fr
  refine IEnds.d3ldThen (A := st+16*(i+off)) (x := 24) (c := 3) _ (by simp) (by omega) hsw l3 t3 (by norm_num) ?_
  simp only [setLocal]
  refine IEnds.d3ldThen (A := dg+(i+off)) (x := 25) (c := 0) _ (by simp) (by omega) hsw
    (by simpa using d2) (by simpa using d1) (by norm_num) ?_
  simp only [setLocal]
  d0set (((lo (i+off)+wbDig rr j (i+off) : ℕ)) : ℤ)
  have hsuc := wbD1_tot_succ (wbD1Rho rr lo j off rl) i
  refine IEnds.d0iteThen (T₁ := 30) (Q₁ := fun σ' r' => σ' = ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
      ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ) bad s jj qq cnt
      ((lo (i+off)+wbDig rr j (i+off) : ℕ) : ℤ) ((wbDig rr j (i+off) : ℕ) : ℤ)
      ((dg+(i+off) : ℕ) : ℤ)), μ⟩ ∧ r' = r)
    (by simp [Cond.Safe, Expr.Safe, frame]) ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]) ?_ (by simp [Expr.cost])
  · intro h1
    have hρ : wbD1Rho rr lo j off rl i = true := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; exact_mod_cast h1
    have e1 : ((wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ) : ℤ) = ((wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) : ℤ) + 1 := by
      rw [hsuc, hρ]; push_cast; simp
    d0set (((wbD1TotN (wbD1Rho rr lo j off rl) (i+1) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl⟩
  · intro h1
    have hρ : wbD1Rho rr lo j off rl i = false := by
      simp [Cond.Holds, Expr.val, frame] at h1
      simp [wbD1Rho]; intro h; apply h1; exact_mod_cast h
    have e1 : wbD1TotN (wbD1Rho rr lo j off rl) (i+1) = wbD1TotN (wbD1Rho rr lo j off rl) i := by
      rw [hsuc, hρ]; simp
    rw [e1]
    exact IEnds.skip ⟨rfl, rfl⟩
  · rintro σ' r' ⟨rfl, rfl⟩
    simp only [wbD1Fr]
    d0set (((st+16*(i+1+off) : ℕ)) : ℤ)
    d0set (((dg+(i+1+off) : ℕ)) : ℤ)
    exact IEnds.skip ⟨rfl, rfl, _, _, rfl⟩

set_option maxHeartbeats 8000000 in
theorem wbD1_tot_iends {μ : ℕ → ℤ} {r : Set ℤ} {st n k W t rem cap off rl rbase mul dg out : ℕ}
    {rr lo ω : ℕ → ℕ} {N jx x15 ls bad s jj qq cnt a24 a25 sp ptr : ℤ} {j : ℕ}
    (hT : WBD1Tab μ r st n rr lo ω)
    (hD : ∀ p < n, μ (dg+p) = wbDig rr j p ∧ ((dg+p : ℕ) : ℤ) ∈ r) (hok : off+k ≤ n)
    (hdg : st+16*n ≤ dg) (hsp : dg+n ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hw16 : (16 : ℤ) ≤ lim.word) (hrl : (rl : ℤ) ≤ lim.word) (hk : (k : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 2) wbD1Tot) ⟨frame (wbD1Fr st n k W t rem cap off rl rbase mul dg out N jx x15
        ((st+16*off : ℕ) : ℤ) ls 0 bad s jj qq cnt a24 a25 ((dg+off : ℕ) : ℤ)), μ⟩ r (100*k+20)
      fun σ' r' => r' = r ∧ σ'.mem = μ ∧ ∃ y15 b24 b25 sp' ptr' : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 sp' ls (wbD1TotN (wbD1Rho rr lo j off rl) k : ℕ) bad s jj qq cnt b24 b25 ptr') := by
  refine IEnds.for (fun i σ' r' => (∃ y15 b24 b25 : ℤ, σ'.loc = frame (wbD1Fr st n k W t rem cap off rl rbase
        mul dg out N jx y15 ((st+16*(i+off) : ℕ) : ℤ) ls (wbD1TotN (wbD1Rho rr lo j off rl) i : ℕ) bad s jj qq cnt
        b24 b25 ((dg+(i+off) : ℕ) : ℤ))) ∧ r' = r ∧ σ'.mem = μ) k 80 ?_ ?_ ?_ ?_ hk (by simp [Expr.cost]; omega)
  · refine ⟨⟨0, a24, a25, ?_⟩, rfl, rfl⟩
    simp [wbD1Fr, wbD1TotN, update_frame_setLocal]
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hloc⟩, hr, hm⟩
    obtain ⟨loc, mem⟩ := σ'
    simp only at hloc hm hc
    subst hloc hm hr
    simp [frame, wbD1Fr] at hc
    subst hc
    refine (wbD1_tot_round (lim := lim) (P := P) (d := d) hT hD hi hok hdg hsp hsw hw16 hrl hk).mono le_rfl ?_
    rintro σ'' r'' ⟨rfl, hm2, z24, z25, hl2⟩
    refine ⟨?_, ⟨((i+1 : ℕ) : ℤ), z24, z25, ?_⟩, rfl, hm2⟩
    · rw [hl2]; simp [wbD1Fr, frame]
    · show Function.update _ 15 _ = _
      rw [hl2, update_frame_setLocal]
      simp [wbD1Fr]
  · intro σ' r' _ h
    obtain ⟨⟨y15, b24, b25, hl⟩, hr, hm⟩ := h
    exact ⟨hr, hm, y15, b24, b25, _, _, hl⟩
  · rintro i σ' r' hi hc ⟨⟨y15, b24, b25, hl⟩, -, -⟩
    exact ⟨trivial, by simp [Expr.val, hl, wbD1Fr, frame], trivial⟩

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
# L2 writer, outer tables, D3: the part
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def wbD3Lib (_ : ℕ) : Program := [wbD3Main]

theorem frontierL2WBVO_emit_done : stub_pi% @frontierL2WBVO_emit.stmt := by
  refine ⟨{ lib := wbD3Lib, entry := 0, C := 400, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live st n Y b0 stride dg e cm ym sg hT hk hs1 hinj hY hdg hsp hdep hsw hw
  have hb0 : P[base+0]? = some wbD3Main := by
    rw [hInst 0 (by simp [wbD3Lib])]; simp [wbD3Lib]
  refine IMeets.of_body hb0 ?_
  have hw16 : (16 : ℤ) ≤ lim.word := by
    have h1 : (16 : ℤ) ≤ ((2^16*(n+1) : ℕ) : ℤ) := by
      have : 16 ≤ 2^16*(n+1) := by nlinarith [Nat.zero_le n]
      exact_mod_cast this
    omega
  have e0 : wbD3Fr st n Y b0 stride dg 0 0 0 0 0 0 0 0 0 0 =
      [(st : ℤ), n, Y, b0, stride, dg] ++ List.replicate 10 0 := by
    simp [wbD3Fr]
  have hM := wbD3_main_iends (lim := lim) (P := P) (d := d) (mem := mem) (r0 := live) (st := st) (n := n)
    (Y := Y) (b0 := b0) (stride := stride) (dg := dg) (e := e) (cm := cm) (ym := ym) (sg := sg)
    hT hk hs1 hinj hY hdg hsp hsw hw16
  rw [e0, frame_append_zeros] at hM
  refine hM.mono le_rfl ?_
  rintro σ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables: one rare set (`Dg`), the arithmetic
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The word bounds the four lower parts need, from `wbWord`. -/
theorem wbj_word (k Bd : ℕ) (hk : 1 ≤ k) :
    16^(k+1) ≤ wbWord k Bd ∧ Bd+3+2^16*(2*k+1) ≤ wbWord k Bd ∧ 16^k*Bd+64 ≤ wbWord k Bd ∧
    12^k*Bd ≤ wbWord k Bd ∧ 2^16*(2*k+1) ≤ wbWord k Bd := by
  unfold wbWord
  have hP : 16 ≤ 16^k := by
    calc 16 = 16^1 := by norm_num
      _ ≤ 16^k := Nat.pow_le_pow_right (by norm_num) hk
  have h12 : 12^k ≤ 16^k := Nat.pow_le_pow_left (by norm_num) k
  have hs : 16^(k+1) = 16*16^k := by rw [pow_succ]; ring
  rw [hs]
  have hm : 12^k*Bd ≤ 16^k*Bd := Nat.mul_le_mul_right _ h12
  have e1 : 16*16^k*(Bd+1) = 16*16^k*Bd+16*16^k := by ring
  have e2 : 16^k*Bd ≤ 16*16^k*Bd := by nlinarith [Nat.zero_le (16^k*Bd)]
  have e3 : Bd ≤ 16*16^k*Bd := by nlinarith [Nat.zero_le Bd]
  refine ⟨by nlinarith, ?_, ?_, ?_, ?_⟩ <;> norm_num <;> nlinarith

/-- A fill entry depends on the data only through the read cells. -/
theorem wbj_fill_congr (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R₁ R₂ : ℕ → ℤ) (j : ℕ)
    (h : R₁ (wbLsum n r lo ω j) = R₂ (wbLsum n r lo ω j)) :
    wbFillG n k W t rem off rl r lo ω R₁ j = wbFillG n k W t rem off rl r lo ω R₂ j := by
  unfold wbFillG
  split_ifs
  · exact h
  · rfl

theorem wbj_fill_abs (n k W t rem off rl : ℕ) (r lo ω : ℕ → ℕ) (R : ℕ → ℤ) (j B : ℕ)
    (h : |R (wbLsum n r lo ω j)| ≤ B) : |wbFillG n k W t rem off rl r lo ω R j| ≤ B := by
  unfold wbFillG
  split_ifs
  · exact h
  · simp

theorem wbj_yates_congr (n : ℕ) (r s : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℤ) (X₁ X₂ : ℕ → ℤ) (i : ℕ)
    (h : ∀ j < wbPre r n, X₁ j = X₂ j) : wbYates n r s A X₁ i = wbYates n r s A X₂ i := by
  unfold wbYates
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_range.mp hj)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: pure register loops
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}


end

end

end Frontier
end APSPResearch

end
