import Submission.M112
import Submission.M117
import Submission.M127
import Submission.M128
import Submission.M4
import Submission.M6
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M79
import Submission.M82
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: the program of `frontierH2Q3WW_dec`

Frame `[b, r, fr]` (`r` the `H2Q3WCat` record `[frc,r₁,pl,pr,nG,cat,mat,rkL,rkR]`).
```
v3 := M(r+1) ; v4 := M(v3+1) ; v5 := r ; partB          -- v6 = M, v7 = T = M+k, v11 = len
v15 := rkL ; v16 := rkR ; v17 := cat ; v18 := v20 := 1 ; v21 := T-M = k
for v19 < k: v18 *= 2 ; v20 *= 4                           -- 2^k and 4^k
v22 := len·(2T+1) ; v23 := fr
for v24 < N:  side(rkL, 0) ; side(rkR, 3) ; v23 += 6
side: v25 := rk ; v26 := rk / 4^k ; v27 := rk - v26·4^k ; v28 := v27 / 2^k ;
  M(v23+off) := cat[v26] ; M(v23+off+1) := v28 ; M(v23+off+2) := v27 - v28·2^k
M(v23..v23+5) := [v23+6, r₁, r, fr, M, k] ; v0 := v23
```
Divisions are `h2q3sDivBody` calls (`m = T` for `rk < B·4^k ≤ 2^T·4^k`, `m = k` for `v27 < 4^k`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wdA : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (v 1)

def h2q3wdSide (pDiv tr off : ℕ) : Stmt :=
  .set 25 (M (v tr +' v 24)) ;;
  .call pDiv [v 25, v 20, v 7] 26 ;;
  .set 27 (v 25 -' (v 26 *' v 20)) ;;
  .call pDiv [v 27, v 18, v 21] 28 ;;
  .store (v 23 +' k off) (M (v 17 +' v 26)) ;;
  .store (v 23 +' k (off+1)) (v 28) ;;
  .store (v 23 +' k (off+2)) (v 27 -' (v 28 *' v 18))

def h2q3wdRound (pDiv : ℕ) : Stmt :=
  h2q3wdSide pDiv 15 0 ;; h2q3wdSide pDiv 16 3 ;; .set 23 (v 23 +' k 6)

def h2q3wdPow : Stmt := .set 18 (v 18 *' k 2) ;; .set 20 (v 20 *' k 4)

def h2q3wdPre : Stmt :=
  .set 15 (M (v 1 +' k 7)) ;; .set 16 (M (v 1 +' k 8)) ;; .set 17 (M (v 1 +' k 5)) ;;
  .set 18 (k 1) ;; .set 20 (k 1) ;; .set 21 (v 7 -' v 6)

def h2q3wdMid : Stmt := .set 22 (v 11 *' (v 7 *' k 2 +' k 1)) ;; .set 23 (v 2)

def h2q3wdStores : Stmt :=
  .store (v 23) (v 23 +' k 6) ;; .store (v 23 +' k 1) (M (v 1 +' k 1)) ;;
  .store (v 23 +' k 2) (v 1) ;; .store (v 23 +' k 3) (v 2) ;; .store (v 23 +' k 4) (v 6) ;;
  .store (v 23 +' k 5) (v 21) ;; .set 0 (v 23)

def h2q3wdBody (pDiv pClog pCeil : ℕ) : Stmt :=
  h2q3wdA ;; h2q3wcB pClog pCeil ;; h2q3wdPre ;; Stmt.for 19 (v 21) h2q3wdPow ;; h2q3wdMid ;;
  Stmt.for 24 (v 22) (h2q3wdRound pDiv) ;; h2q3wdStores

/-- The library: body, `div`, `clog₄`, `ceil`. -/
def h2q3wdLib (base : ℕ) : Program :=
  [h2q3wdBody (base+1) (base+2) (base+3), h2q3sDivBody, pcClog4Body, pcCeilBody]

theorem h2q3wdLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wdLib base)) :
    P[base]? = some (h2q3wdBody (base+1) (base+2) (base+3)) ∧ P[base+1]? = some h2q3sDivBody ∧
    P[base+2]? = some pcClog4Body ∧ P[base+3]? = some pcCeilBody :=
  ⟨by simpa [h2q3wdLib] using h 0 (by simp [h2q3wdLib]),
   by simpa [h2q3wdLib] using h 1 (by simp [h2q3wdLib]),
   by simpa [h2q3wdLib] using h 2 (by simp [h2q3wdLib]),
   by simpa [h2q3wdLib] using h 3 (by simp [h2q3wdLib])⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: one side of one request
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

macro "dcost" : tactic => `(tactic| (simp only [Expr.cost,Cond.cost,List.map_cons,List.map_nil,
  List.sum_cons,List.sum_nil,Nat.reduceAdd,Nat.reduceMul]; omega))

section Side

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3wd_side_iends {pDiv tr off : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hS : Std lim) {σ : State} {r : Set ℤ}
    {T kk cat p2 p4 tab z dst rk : ℕ} {C : ℤ}
    (h7 : σ.loc 7 = T) (h17 : σ.loc 17 = cat) (h18 : σ.loc 18 = p2) (h20 : σ.loc 20 = p4)
    (h21 : σ.loc 21 = kk) (h23 : σ.loc 23 = dst) (h24 : σ.loc 24 = z) (htr : σ.loc tr = tab)
    (hnt : tr < 25 ∨ 28 < tr) (hp4 : p4 = p2*p2) (hp2 : 2^kk = p2) (hp2' : 1 ≤ p2)
    (hrk : σ.mem (tab+z) = rk) (hrkl : ((tab+z : ℕ) : ℤ) ∈ r) (hrks : tab+z < lim.space)
    (hlt : rk < p4*2^T)
    (hcat : σ.mem (cat+rk/p4) = C ∧ ((cat+rk/p4 : ℕ) : ℤ) ∈ r ∧ cat+rk/p4 < lim.space)
    (hdst : dst+off+2 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2*(p4*2^T) : ℕ) : ℤ) ≤ lim.word) (hoff : off+2 ≤ 5) :
    IEnds lim P d (h2q3wdSide pDiv tr off) σ r (40*(T+1)+40*(kk+1)+200) fun σ' r' =>
      (∀ y, (y < 25 ∨ 28 < y) → σ'.loc y = σ.loc y) ∧ σ'.mem (dst+off) = C ∧
      σ'.mem (dst+off+1) = ((rk%p4/p2 : ℕ) : ℤ) ∧ σ'.mem (dst+off+2) = ((rk%p2 : ℕ) : ℤ) ∧
      (∀ y, y ≠ dst+off → y ≠ dst+off+1 → y ≠ dst+off+2 → σ'.mem y = σ.mem y) ∧ r ⊆ r' ∧
      ∀ i < 3, ((dst+off+i : ℕ) : ℤ) ∈ r' := by
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have h2T : 1 ≤ 2^T := Nat.one_le_two_pow
  have hp4le : p4 ≤ p4*2^T := Nat.le_mul_of_pos_right _ h2T
  have hp4pos : 1 ≤ p4 := by rw [hp4]; exact Nat.mul_pos hp2' hp2'
  have hrkW : (rk : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : rk ≤ 2*(p4*2^T))) hW
  have hp4W : (p4 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : p4 ≤ 2*(p4*2^T))) hW
  have hTW : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast
    (by have := Nat.lt_two_pow_self (n := T); nlinarith : T ≤ 2*(p4*2^T))) hW
  have hkW : (kk : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have := Nat.lt_two_pow_self (n := kk); rw [hp2] at this
    have : p2 ≤ p4 := by rw [hp4]; exact Nat.le_mul_of_pos_right _ hp2'
    omega : kk ≤ 2*(p4*2^T))) hW
  have hp2W : (p2 : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have : p2 ≤ p4 := by rw [hp4]; exact Nat.le_mul_of_pos_right _ hp2'
    omega : p2 ≤ 2*(p4*2^T))) hW
  have hDiv1 : rk/p4 < 2^T := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hlt, Nat.mul_comm p4 (2^T)]
  unfold h2q3wdSide
  -- v25 := M(v tr + v 24)
  refine IEnds.setI (z := (rk : ℤ)) (IPR.load (IPR.addN (IPR.var htr) (IPR.var h24)
    (hw _ (by omega))) hrks hrk hrkl) (by dcost) fun σ1 a25 f1 m1 => ?_
  have g1 : ∀ y, (y < 25 ∨ 28 < y) → σ1.loc y = σ.loc y := fun y hy => f1 y (by omega)
  -- v26 := rk / p4
  refine IEnds.callI (vals := [(rk : ℤ), (p4 : ℤ), (T : ℤ)])
    (R := fun ret μ' r' => ret = ((rk / p4 : ℕ) : ℤ) ∧ μ' = σ1.mem ∧ r' = r)
    (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) hS hp4pos hPd hlt (by omega) hTW)
    ?_ hd (by dcost)
    fun ret μ' r' ⟨hret,hμ,hr⟩ σ2 a26 f2 m2 => ?_
  · refine List.Forall₂.cons (IPR.var a25) (List.Forall₂.cons (IPR.var (by rw [g1 20 (by omega)]; exact h20))
      (List.Forall₂.cons (IPR.var (by rw [g1 7 (by omega)]; exact h7)) List.Forall₂.nil))
  subst r'
  have g2 : ∀ y, (y < 25 ∨ 28 < y) → σ2.loc y = σ.loc y := fun y hy =>
    (f2 y (by omega)).trans (g1 y hy)
  have e25 : σ2.loc 25 = rk := by rw [f2 25 (by omega),a25]
  have e26 : σ2.loc 26 = ((rk / p4 : ℕ) : ℤ) := by rw [a26,hret]
  have hmem2 : σ2.mem = σ.mem := by rw [m2,hμ,m1]
  have hdm : rk/p4*p4 ≤ rk := Nat.div_mul_le_self rk p4
  have hdmW : ((rk/p4*p4 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hdm) hrkW
  have hmod : rk % p4 = rk - (rk/p4)*p4 := by
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  have hr4 : rk % p4 < p4 := Nat.mod_lt _ hp4pos
  -- v27 := rk - b*p4
  refine IEnds.setI (z := ((rk % p4 : ℕ) : ℤ)) (IPR.eq (IPR.subN (IPR.var e25)
    (IPR.mulN (IPR.var e26) (IPR.var (by rw [g2 20 (by omega)]; exact h20)) hdmW)
    hdm hrkW) (by rw [hmod])) (by dcost)
    fun σ3 a27 f3 m3 => ?_
  have g3 : ∀ y, (y < 25 ∨ 28 < y) → σ3.loc y = σ.loc y := fun y hy =>
    (f3 y (by omega)).trans (g2 y hy)
  have e26' : σ3.loc 26 = ((rk / p4 : ℕ) : ℤ) := by rw [f3 26 (by omega),e26]
  have hlt2 : rk % p4 < p2*2^kk := by rw [hp2, ← hp4]; exact hr4
  have hDiv2 : (2*(p2*2^kk) : ℕ) ≤ 2*(p4*2^T) := by
    rw [hp2, ← hp4]; omega
  refine IEnds.callI (vals := [((rk % p4 : ℕ) : ℤ), (p2 : ℤ), (kk : ℤ)])
    (R := fun ret μ' r' => ret = ((rk % p4 / p2 : ℕ) : ℤ) ∧ μ' = σ3.mem ∧ r' = r)
    (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) hS hp2' hPd hlt2
      (le_trans (by exact_mod_cast hDiv2) hW) hkW)
    ?_ hd (by dcost)
    fun ret μ' r' ⟨hret,hμ,hr⟩ σ4 a28 f4 m4 => ?_
  · exact List.Forall₂.cons (IPR.var a27) (List.Forall₂.cons
      (IPR.var (by rw [g3 18 (by omega)]; exact h18))
      (List.Forall₂.cons (IPR.var (by rw [g3 21 (by omega)]; exact h21)) List.Forall₂.nil))
  subst r'
  have g4 : ∀ y, (y < 25 ∨ 28 < y) → σ4.loc y = σ.loc y := fun y hy =>
    (f4 y (by omega)).trans (g3 y hy)
  have e27 : σ4.loc 27 = ((rk % p4 : ℕ) : ℤ) := by rw [f4 27 (by omega),a27]
  have e26'' : σ4.loc 26 = ((rk / p4 : ℕ) : ℤ) := by rw [f4 26 (by omega),e26']
  have e28 : σ4.loc 28 = ((rk % p4 / p2 : ℕ) : ℤ) := by rw [a28,hret]
  have hmem4 : σ4.mem = σ.mem := by rw [m4,hμ,m3,hmem2]
  obtain ⟨hc1,hc2,hc3⟩ := hcat
  have hq4 : (rk % p4 / p2)*p2 ≤ rk % p4 := Nat.div_mul_le_self _ _
  have hq4' : (rk % p4 / p2) < p2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [← hp4]; exact hr4
  have hmod2 : rk % p4 - (rk % p4 / p2)*p2 = rk % p2 := by
    rw [← Nat.mod_mod_of_dvd rk (show p2 ∣ p4 by rw [hp4]; exact Dvd.intro _ rfl)]
    generalize rk % p4 = a
    rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm p2]
  have hrec : (σ4.loc 23 = dst) := by rw [g4 23 (by omega)]; exact h23
  -- store 1
  refine IEnds.storeI (b := dst+off) (z := C) (IPR.addN (IPR.var hrec) (IPR.const (hw _ (by omega)))
    (hw _ (by omega))) (IPR.load (IPR.addN (IPR.var (by rw [g4 17 (by omega)]; exact h17))
      (IPR.var e26'') (by rw [show (rk / p4 : ℕ) = rk / p4 from rfl]; exact hw _ (by omega)))
      (z := cat+rk/p4) (by omega) (by rw [hmem4]; exact hc1) hc2)
    (by omega) (by dcost) fun σ5 l5 mb5 mo5 => ?_
  have hl5 : ∀ y, σ5.loc y = σ4.loc y := fun y => by rw [l5]
  -- store 2
  refine IEnds.storeI (b := dst+(off+1)) (z := ((rk%p4/p2 : ℕ) : ℤ))
    (IPR.addN (IPR.var (by rw [hl5, hrec])) (IPR.const (hw _ (by omega))) (hw _ (by omega)))
    (IPR.var (by rw [hl5, e28])) (by omega) (by dcost) fun σ6 l6 mb6 mo6 => ?_
  have hl6 : ∀ y, σ6.loc y = σ4.loc y := fun y => by rw [l6, hl5]
  -- store 3
  refine IEnds.storeLP (b := dst+(off+2)) (z := ((rk%p2 : ℕ) : ℤ))
    (IPR.addN (IPR.var (by rw [hl6, hrec])) (IPR.const (hw _ (by omega))) (hw _ (by omega)))
    (IPR.eq (IPR.subN (IPR.var (by rw [hl6, e27])) (IPR.mulN (IPR.var (by rw [hl6, e28]))
      (IPR.var (by rw [hl6, g4 18 (by omega)]; exact h18))
      (le_trans (by exact_mod_cast (hq4.trans (Nat.mod_le rk p4))) hrkW))
      hq4 (le_trans (by exact_mod_cast (by omega : rk % p4 ≤ rk)) hrkW)) (by rw [hmod2]))
    (by omega) (by dcost) fun σ7 l7 mb7 mo7 => ?_
  have hl7 : ∀ y, σ7.loc y = σ4.loc y := fun y => by rw [l7, hl6]
  refine ⟨fun y hy => by rw [hl7, g4 y hy], ?_, ?_, ?_, fun y h1 h2 h3 => ?_, ?_, fun i hi => ?_⟩
  · rw [mo7 _ (by omega), mo6 _ (by omega), mb5]
  · rw [mo7 _ (by omega)]; exact mb6
  · exact mb7
  · rw [mo7 y h3, mo6 y h2, mo5 y h1, hmem4]
  · intro z hz
    simp only [Set.mem_insert_iff]; tauto
  · simp only [Set.mem_insert_iff]
    push_cast
    interval_cases i <;> simp <;> omega

end Side

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: the power loop, the round and the request loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Loop

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `v18 = 2^k`, `v20 = 4^k`. -/
theorem h2q3wd_pow_iends {σ : State} {r : Set ℤ} {kk : ℕ} (h18 : σ.loc 18 = 1)
    (h20 : σ.loc 20 = 1) (h21 : σ.loc 21 = kk) (hw4 : ((4^kk : ℕ) : ℤ) ≤ lim.word)
    (hk : (kk : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 19 (v 21) h2q3wdPow) σ r (20*kk+20) fun σ' r' =>
      σ'.loc 18 = ((2^kk : ℕ) : ℤ) ∧ σ'.loc 20 = ((4^kk : ℕ) : ℤ) ∧
      (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hp : ∀ u ≤ kk, ((4^u : ℕ) : ℤ) ≤ lim.word := fun u hu =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hu) hw4
  refine IEnds.for (fun u σ' r' => σ'.loc 18 = ((2^u : ℕ) : ℤ) ∧ σ'.loc 20 = ((4^u : ℕ) : ℤ) ∧
      (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) kk 12
    ⟨by simp [Function.update_apply,h18], by simp [Function.update_apply,h20],
      fun y h1 h2 h3 => by simp [Function.update_apply,h2], rfl, rfl⟩ ?_ ?_ ?_ hk
    (by simp only [Expr.cost]; omega)
  · rintro u σ' r' hu hloc ⟨a18,a20,ao,am,rfl⟩
    have h2u : ((2^(u+1) : ℕ) : ℤ) ≤ lim.word := by
      refine le_trans (by exact_mod_cast (by
        calc 2^(u+1) ≤ 4^(u+1) := Nat.pow_le_pow_left (by norm_num) _
          _ ≤ _ := le_rfl : 2^(u+1) ≤ 4^(u+1))) (hp (u+1) hu)
    refine IEnds.setI (z := ((2^(u+1) : ℕ) : ℤ)) (IPR.eq (IPR.mul (IPR.var a18)
      (IPR.const (n := 2) (by omega)) (by
        rw [abs_of_nonneg (by positivity)]
        push_cast at h2u ⊢; rw [pow_succ] at h2u; exact h2u)) (by push_cast; rw [pow_succ])) (by simp only [Expr.cost]; omega)
      fun σ1 b18 f1 m1 => ?_
    refine IEnds.setLP (z := ((4^(u+1) : ℕ) : ℤ)) (IPR.eq (IPR.mul (IPR.var (by rw [f1 20 (by omega),a20]))
      (IPR.const (n := 4) (by omega)) (by
        have := hp (u+1) hu
        rw [abs_of_nonneg (by positivity)]
        push_cast at this ⊢; rw [pow_succ] at this; exact this))
      (by push_cast; rw [pow_succ])) (by simp only [Expr.cost]; omega) fun σ2 b20 f2 m2 => ?_
    refine ⟨by rw [f2 19 (by omega), f1 19 (by omega), hloc], ?_, ?_, fun y h1 h2 h3 => ?_, ?_, rfl⟩
    · simp only [Function.update_apply]; simp only [if_neg (show (18 : ℕ) ≠ 19 by omega)]
      rw [f2 18 (by omega), b18]
    · simp only [Function.update_apply]; simp only [if_neg (show (20 : ℕ) ≠ 19 by omega)]
      exact b20
    · simp only [Function.update_apply]
      rw [if_neg h2, f2 y h3, f1 y h1, ao y h1 h2 h3]
    · simp [m2, m1, am]
  · rintro σ' r' hloc ⟨a18,a20,ao,am,rfl⟩
    exact ⟨a18,a20,ao,am,rfl⟩
  · rintro u σ' r' hu hloc ⟨a18,a20,ao,am,rfl⟩
    exact ⟨trivial, by simp only [Expr.val]; rw [ao 21 (by omega) (by omega) (by omega), h21], trivial⟩

/-- The decoded value of cell `c`. -/
def h2q3wdVal (RL RR : ℕ → ℕ) (Cf : ℕ → ℤ) (p4 p2 c : ℕ) : ℤ :=
  match c%6 with
  | 0 => Cf (RL (c/6)/p4)
  | 1 => ((RL (c/6)%p4/p2 : ℕ) : ℤ)
  | 2 => ((RL (c/6)%p2 : ℕ) : ℤ)
  | 3 => Cf (RR (c/6)/p4)
  | 4 => ((RR (c/6)%p4/p2 : ℕ) : ℤ)
  | _ => ((RR (c/6)%p2 : ℕ) : ℤ)

/-- The registers of the request loop. -/
structure H2Q3WDRegs (loc : ℕ → ℤ) (Rr fr Mi T len N kk p2 p4 rkL rkR cat z : ℕ) : Prop where
  r1 : loc 1 = Rr
  r2 : loc 2 = fr
  r6 : loc 6 = Mi
  r7 : loc 7 = T
  r11 : loc 11 = len
  r15 : loc 15 = rkL
  r16 : loc 16 = rkR
  r17 : loc 17 = cat
  r18 : loc 18 = p2
  r20 : loc 20 = p4
  r21 : loc 21 = kk
  r22 : loc 22 = N
  r23 : loc 23 = ((fr+6*z : ℕ) : ℤ)

theorem H2Q3WDRegs.step {loc loc' : ℕ → ℤ} {Rr fr Mi T len N kk p2 p4 rkL rkR cat z z' : ℕ}
    (h : H2Q3WDRegs loc Rr fr Mi T len N kk p2 p4 rkL rkR cat z)
    (hl : ∀ y, y < 24 → y ≠ 23 → loc' y = loc y)
    (h23 : loc' 23 = ((fr+6*z' : ℕ) : ℤ)) :
    H2Q3WDRegs loc' Rr fr Mi T len N kk p2 p4 rkL rkR cat z' :=
  ⟨by rw [hl 1 (by omega) (by omega),h.r1], by rw [hl 2 (by omega) (by omega),h.r2],
   by rw [hl 6 (by omega) (by omega),h.r6], by rw [hl 7 (by omega) (by omega),h.r7],
   by rw [hl 11 (by omega) (by omega),h.r11], by rw [hl 15 (by omega) (by omega),h.r15],
   by rw [hl 16 (by omega) (by omega),h.r16], by rw [hl 17 (by omega) (by omega),h.r17],
   by rw [hl 18 (by omega) (by omega),h.r18], by rw [hl 20 (by omega) (by omega),h.r20],
   by rw [hl 21 (by omega) (by omega),h.r21], by rw [hl 22 (by omega) (by omega),h.r22], h23⟩

/-- The loop invariant before request `z`. -/
def H2Q3WDInv (mem0 : ℕ → ℤ) (live : Set ℤ) (Rr fr Mi T len N kk p2 p4 rkL rkR cat : ℕ)
    (Dv : ℕ → ℤ) (z : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  H2Q3WDRegs σ.loc Rr fr Mi T len N kk p2 p4 rkL rkR cat z ∧ live ⊆ r ∧
  (∀ y < fr, σ.mem y = mem0 y) ∧ ∀ c < 6*z, σ.mem (fr+c) = Dv c ∧ ((fr+c : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 8000000 in
/-- One request: both sides, then `v23 += 6`. -/
theorem h2q3wd_round_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr Mi T len N kk p2 p4 rkL rkR cat B z : ℕ}
    {RL RR : ℕ → ℕ} {Cf : ℕ → ℤ} (hp4 : p4 = p2*p2) (hp2 : 2^kk = p2) (hp2' : 1 ≤ p2)
    (hRL : ∀ q < N, mem0 (rkL+q) = RL q ∧ ((rkL+q : ℕ) : ℤ) ∈ live ∧ rkL+q < fr ∧ RL q < B*p4)
    (hRR : ∀ q < N, mem0 (rkR+q) = RR q ∧ ((rkR+q : ℕ) : ℤ) ∈ live ∧ rkR+q < fr ∧ RR q < B*p4)
    (hcat : ∀ b < B, mem0 (cat+b) = Cf b ∧ ((cat+b : ℕ) : ℤ) ∈ live ∧ cat+b < fr)
    (hB : B ≤ 2^T) (hz : z < N) (hsp : fr+6*N+6 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2*(p4*2^T) : ℕ) : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ} (h24 : σ.loc 24 = z)
    (hI : H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat (h2q3wdVal RL RR Cf p4 p2) z σ r) :
    IEnds lim P d (h2q3wdRound pDiv) σ r (2*(40*(T+1)+40*(kk+1)+200)+20) fun σ' r' =>
      σ'.loc 24 = z ∧ H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat
        (h2q3wdVal RL RR Cf p4 p2) (z+1) σ' r' := by
  obtain ⟨hR,hlive,hlow,hdone⟩ := hI
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hside : ∀ {rk : ℕ}, rk < B*p4 → rk < p4*2^T ∧ rk/p4 < B := fun {rk} h =>
    ⟨lt_of_lt_of_le h (by rw [Nat.mul_comm p4]; exact Nat.mul_le_mul_right _ hB),
     by rw [Nat.div_lt_iff_lt_mul (by rw [hp4]; exact Nat.mul_pos hp2' hp2')]; exact h⟩
  obtain ⟨a1,a2,a3,a4⟩ := hRL z hz
  obtain ⟨b1,b2,b3,b4⟩ := hRR z hz
  obtain ⟨c1,c2,c3⟩ := hcat _ (hside a4).2
  obtain ⟨d1,d2,d3⟩ := hcat _ (hside b4).2
  unfold h2q3wdRound
  refine IEnds.thenI _ (h2q3wd_side_iends (tr := 15) (off := 0) (tab := rkL) (z := z) (dst := fr+6*z)
    (rk := RL z) (C := Cf (RL z/p4)) hPd hd hS hR.r7 hR.r17 hR.r18 hR.r20 hR.r21
    (by rw [hR.r23]) h24 hR.r15 (by omega) hp4 hp2 hp2' (by rw [hlow _ (by omega),a1]) (hlive a2)
    (by omega) (hside a4).1 ⟨by rw [hlow _ (by omega),c1],hlive c2,by omega⟩ (by omega) hsw hW
    (by omega)) (by omega) fun σ1 r1 ⟨hl1,m0,m1,m2,hmo,hsub,hlv⟩ => ?_
  have h24' : σ1.loc 24 = z := by rw [hl1 24 (by omega),h24]
  have hRg : H2Q3WDRegs σ1.loc Rr fr Mi T len N kk p2 p4 rkL rkR cat z :=
    hR.step (fun y hy _ => hl1 y (by omega)) (by rw [hl1 23 (by omega),hR.r23])
  have hmo' : ∀ y < fr, σ1.mem y = mem0 y := fun y hy => by
    rw [hmo y (by omega) (by omega) (by omega),hlow y hy]
  refine IEnds.thenI _ (h2q3wd_side_iends (tr := 16) (off := 3) (tab := rkR) (z := z) (dst := fr+6*z)
    (rk := RR z) (C := Cf (RR z/p4)) hPd hd hS hRg.r7 hRg.r17 hRg.r18 hRg.r20 hRg.r21
    (by rw [hRg.r23]) h24' hRg.r16 (by omega) hp4 hp2 hp2' (by rw [hmo' _ (by omega),b1])
    (hsub (hlive b2)) (by omega) (hside b4).1
    ⟨by rw [hmo' _ (by omega),d1],hsub (hlive d2),by omega⟩ (by omega) hsw hW (by omega))
    (by omega) fun σ2 r2 ⟨hl2,n0,n1,n2,hmo2,hsub2,hlv2⟩ => ?_
  have h24'' : σ2.loc 24 = z := by rw [hl2 24 (by omega),h24']
  have hRg2 : H2Q3WDRegs σ2.loc Rr fr Mi T len N kk p2 p4 rkL rkR cat z :=
    hRg.step (fun y hy _ => hl2 y (by omega)) (by rw [hl2 23 (by omega),hRg.r23])
  refine IEnds.setLP (z := ((fr+6*(z+1) : ℕ) : ℤ)) (IPR.eq (IPR.addN (IPR.var hRg2.r23)
    (IPR.const (n := 6) (by omega)) (hw _ (by omega))) (by push_cast; ring))
    (by dcost) fun σ3 a23 f3 m3 => ?_
  have hfin : ∀ y, (y < 25 ∨ 28 < y) → y ≠ 23 → σ3.loc y = σ.loc y := fun y hy h23 =>
    (f3 y h23).trans ((hl2 y hy).trans (hl1 y hy))
  refine ⟨by rw [f3 24 (by omega),h24'',],?_,?_,?_,?_⟩
  · exact hR.step (fun y hy h23 => hfin y (by omega) h23) a23
  · exact hlive.trans (hsub.trans hsub2)
  · intro y hy
    rw [m3,hmo2 y (by omega) (by omega) (by omega),hmo' y hy]
  · have e0 : σ3.mem (fr+6*z) = Cf (RL z/p4) := by
      rw [m3,hmo2 _ (by omega) (by omega) (by omega)]; simpa using m0
    have e1 : σ3.mem (fr+6*z+1) = ((RL z%p4/p2 : ℕ) : ℤ) := by
      rw [m3,hmo2 _ (by omega) (by omega) (by omega)]; simpa using m1
    have e2 : σ3.mem (fr+6*z+2) = ((RL z%p2 : ℕ) : ℤ) := by
      rw [m3,hmo2 _ (by omega) (by omega) (by omega)]; simpa using m2
    have e3 : σ3.mem (fr+6*z+3) = Cf (RR z/p4) := by
      rw [m3]; simpa using n0
    have e4 : σ3.mem (fr+6*z+4) = ((RR z%p4/p2 : ℕ) : ℤ) := by
      rw [m3]; simpa using n1
    have e5 : σ3.mem (fr+6*z+5) = ((RR z%p2 : ℕ) : ℤ) := by
      rw [m3]; simpa using n2
    intro c hc
    by_cases hcz : c < 6*z
    · obtain ⟨t1,t2⟩ := hdone c hcz
      refine ⟨?_,hsub.trans hsub2 t2⟩
      rw [m3,hmo2 _ (by omega) (by omega) (by omega),hmo _ (by omega) (by omega) (by omega),t1]
    · obtain ⟨j,rfl⟩ : ∃ j, c = 6*z+j := ⟨c-6*z,by omega⟩
      have hj : j < 6 := by omega
      have h6 : (6*z+j)%6 = j := by omega
      have h6' : (6*z+j)/6 = z := by omega
      have hmem1 : ∀ i < 3, ((fr+6*z+i : ℕ) : ℤ) ∈ r2 := fun i hi => hsub2 (hlv i hi)
      have hmem2 : ∀ i < 3, ((fr+6*z+3+i : ℕ) : ℤ) ∈ r2 := fun i hi => hlv2 i hi
      interval_cases j
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e0,hmem1 0 (by norm_num)⟩
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e1,hmem1 1 (by norm_num)⟩
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e2,hmem1 2 (by norm_num)⟩
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e3,hmem2 0 (by norm_num)⟩
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e4,hmem2 1 (by norm_num)⟩
      · exact ⟨by simp only [h2q3wdVal,h6,h6']; exact e5,hmem2 2 (by norm_num)⟩

theorem H2Q3WDInv.upd {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr Mi T len N kk p2 p4 rkL rkR cat : ℕ}
    {Dv : ℕ → ℤ} {z : ℕ} {σ : State} {r : Set ℤ} (h : H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4
      rkL rkR cat Dv z σ r) (w : ℤ) :
    H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat Dv z
      { σ with loc := Function.update σ.loc 24 w } r := by
  obtain ⟨hR,h2,h3,h4⟩ := h
  refine ⟨hR.step (fun y hy _ => ?_) ?_,h2,h3,h4⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact hR.r23

/-- The request loop. -/
theorem h2q3wd_loop_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr Mi T len N kk p2 p4 rkL rkR cat B : ℕ}
    {RL RR : ℕ → ℕ} {Cf : ℕ → ℤ} (hp4 : p4 = p2*p2) (hp2 : 2^kk = p2) (hp2' : 1 ≤ p2)
    (hRL : ∀ q < N, mem0 (rkL+q) = RL q ∧ ((rkL+q : ℕ) : ℤ) ∈ live ∧ rkL+q < fr ∧ RL q < B*p4)
    (hRR : ∀ q < N, mem0 (rkR+q) = RR q ∧ ((rkR+q : ℕ) : ℤ) ∈ live ∧ rkR+q < fr ∧ RR q < B*p4)
    (hcat : ∀ b < B, mem0 (cat+b) = Cf b ∧ ((cat+b : ℕ) : ℤ) ∈ live ∧ cat+b < fr)
    (hB : B ≤ 2^T) (hsp : fr+6*N+6 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2*(p4*2^T) : ℕ) : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ}
    (hI : H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat (h2q3wdVal RL RR Cf p4 p2) 0 σ r) :
    IEnds lim P d (Stmt.for 24 (v 22) (h2q3wdRound pDiv)) σ r
      (N*(2*(40*(T+1)+40*(kk+1)+200)+20+8)+6) fun σ' r' =>
      H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat (h2q3wdVal RL RR Cf p4 p2) N σ' r' := by
  have hNw : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : N ≤ lim.space)) hsw
  refine IEnds.for (fun z σ' r' => H2Q3WDInv mem0 live Rr fr Mi T len N kk p2 p4 rkL rkR cat
    (h2q3wdVal RL RR Cf p4 p2) z σ' r') N (2*(40*(T+1)+40*(kk+1)+200)+20) (hI.upd 0) ?_ ?_ ?_ hNw
    (le_of_eq (by simp only [Expr.cost]; ring))
  · intro z σ' r' hz h24 hI'
    refine (h2q3wd_round_iends hPd hd hS hp4 hp2 hp2' hRL hRR hcat hB hz hsp hsw hW h24 hI').mono
      le_rfl ?_
    rintro σ'' r'' ⟨a1,a2⟩
    exact ⟨a1,a2.upd _⟩
  · intro σ' r' h24 hI'
    exact hI'
  · intro z σ' r' hz h24 hI'
    exact ⟨trivial,by simp only [Expr.val]; rw [hI'.1.r22],trivial⟩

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
# H2 / Q3, a2' words, pos: the program of `frontierH2Q3W_pos` and the position formula

Frame `[b, r, fr]` (`r` the `H2Q3DRed` record `[fr,ctx,red]`).
```
v3 := ctx ; v4 := red ; v5 := n ; v6 := s ; v7 := p
len := ⌈n/s⌉·n²  (v11, `h2q3wcCountStep`) ; v8 := clog₄ p ; v18 := 2^a (side)
v23 := fr+len ; v27 := v28 := 0
for v24 < len:  res := M(red + v27·n + v28) ; v26 := res / side
  M(fr+q) := res - v26·side + side·v28 ; M(v23+q) := v26 + side·v27 ; (v27,v28) := next
v29 := v23+len ; M(v29..v29+3) := [v29+4, r, fr, v23] ; v0 := v29
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wpA : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 1 +' k 2)) ;; .set 5 (M (v 3)) ;;
  .set 6 (M (v 3 +' k 5)) ;; .set 7 (M (v 3 +' k 6))

def h2q3wpLen : Stmt :=
  .set 13 (v 6) ;; .set 14 (v 5) ;; .set 11 (k 0) ;; .set 12 (k 0) ;;
  Stmt.for 9 (v 14) h2q3wcCountStep ;; .set 11 ((v 11 *' v 14) *' v 14)

def h2q3wpSide : Stmt :=
  .set 21 (v 8) ;; .set 18 (k 1) ;; .set 20 (k 1) ;; Stmt.for 19 (v 21) h2q3wdPow

def h2q3wpMid : Stmt :=
  .set 23 (v 2 +' v 11) ;; .set 27 (k 0) ;; .set 28 (k 0)

def h2q3wpNext : Stmt :=
  .set 28 (v 28 +' k 1) ;;
  .ite (v 28 =' v 5)
    (.set 28 (k 0) ;; .set 27 (v 27 +' k 1) ;; .ite (v 27 =' v 5) (.set 27 (k 0)) (.set 27 (v 27)))
    (.set 28 (v 28))

def h2q3wpRound (pDiv : ℕ) : Stmt :=
  .set 25 (M (v 4 +' ((v 27 *' v 5) +' v 28))) ;;
  .call pDiv [v 25, v 18, v 21] 26 ;;
  .store (v 2 +' v 24) ((v 25 -' (v 26 *' v 18)) +' (v 18 *' v 28)) ;;
  .store (v 23 +' v 24) (v 26 +' (v 18 *' v 27)) ;;
  h2q3wpNext

def h2q3wpStores : Stmt :=
  .set 29 (v 23 +' v 11) ;;
  .store (v 29) (v 29 +' k 4) ;; .store (v 29 +' k 1) (v 1) ;; .store (v 29 +' k 2) (v 2) ;;
  .store (v 29 +' k 3) (v 23) ;; .set 0 (v 29)

def h2q3wpBody (pDiv pClog : ℕ) : Stmt :=
  h2q3wpA ;; h2q3wpLen ;; .call pClog [k 1, v 7] 8 ;; h2q3wpSide ;; h2q3wpMid ;;
  Stmt.for 24 (v 11) (h2q3wpRound pDiv) ;; h2q3wpStores

/-- The library: body, `div`, `clog₄`. -/
def h2q3wpLib (base : ℕ) : Program := [h2q3wpBody (base+1) (base+2), h2q3sDivBody, pcClog4Body]

theorem h2q3wpLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wpLib base)) :
    P[base]? = some (h2q3wpBody (base+1) (base+2)) ∧ P[base+1]? = some h2q3sDivBody ∧
    P[base+2]? = some pcClog4Body :=
  ⟨by simpa [h2q3wpLib] using h 0 (by simp [h2q3wpLib]),
   by simpa [h2q3wpLib] using h 1 (by simp [h2q3wpLib]),
   by simpa [h2q3wpLib] using h 2 (by simp [h2q3wpLib])⟩

/-! ## The position formula -/

/-- The residue of the pair `q % n²`. -/
def h2q3wpRes (x : OracleInst) (source : ℕ → ℤ) (t : ℕ) : ℕ := (source (x.ab+t)%(x.p : ℤ)).toNat

theorem h2q3wpos_val (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (q : ℕ) :
    h2q3wPos x hp source hn q =
      (h2q3wpRes x source (q%(x.n*x.n))%oracleUnitSide x.p+oracleUnitSide x.p*(q%x.n),
       h2q3wpRes x source (q%(x.n*x.n))/oracleUnitSide x.p+oracleUnitSide x.p*(q/x.n%x.n)) := by
  have hnn : 0 < x.n*x.n := Nat.mul_pos hn hn
  have hq : q%(x.n*x.n) < x.n*x.n := Nat.mod_lt _ hnn
  have hpos := l2wpm_pos x hp hn source hq
  unfold h2q3wPos
  rw [l2wm_positions_eq x hp hn q (q%(x.n*x.n)) (by rw [Nat.mod_mod])]
  have e1 : q%(x.n*x.n)%x.n = q%x.n := Nat.mod_mod_of_dvd q (Dvd.intro _ rfl)
  have e2 : q%(x.n*x.n)/x.n = q/x.n%x.n := Nat.mod_mul_right_div_self q x.n x.n
  refine Prod.ext (hpos.1.trans ?_) (hpos.2.trans ?_) <;>
    simp only [L2wpGeo.zl,L2wpGeo.zr,l2wpGeoOf,l2wpRes,h2q3wpRes,e1,e2]

theorem h2q3wpos_succ_mod {n a : ℕ} (hn : 0 < n) :
    (a%n+1 = n → (a+1)%n = 0) ∧ (a%n+1 ≠ n → (a+1)%n = a%n+1) := by
  have hq := Nat.div_add_mod a n
  have hj := Nat.mod_lt a hn
  set j := a%n
  set c := a/n
  have ha : a = n*c+j := hq.symm
  have e : n*c+j+1 = n*c+(j+1) := by ring
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [ha,e,h,← Nat.mul_succ]; exact Nat.mul_mod_right _ _
  · rw [ha,e,Nat.mul_add_mod,Nat.mod_eq_of_lt (by omega)]

/-- The counters after one step. -/
theorem h2q3wpos_cnt {n q : ℕ} (hn : 0 < n) :
    (q%n+1 = n → (q+1)%n = 0 ∧ ((q/n%n+1 = n → (q+1)/n%n = 0) ∧
      (q/n%n+1 ≠ n → (q+1)/n%n = q/n%n+1))) ∧
    (q%n+1 ≠ n → (q+1)%n = q%n+1 ∧ (q+1)/n%n = q/n%n) := by
  have hq := Nat.div_add_mod q n
  have hj := Nat.mod_lt q hn
  obtain ⟨s1,s2⟩ := @h2q3wpos_succ_mod n (q/n) hn
  set j := q%n with hjd
  set a := q/n with had
  have hq' : q = n*a+j := hq.symm
  have e : n*a+j+1 = n*a+(j+1) := by ring
  refine ⟨fun h => ?_,fun h => ?_⟩
  · have h1 : (q+1)/n = a+1 := by
      rw [hq',e,h,← Nat.mul_succ,Nat.mul_div_cancel_left _ hn]
    refine ⟨by rw [hq',e,h,← Nat.mul_succ]; exact Nat.mul_mod_right _ _,?_,?_⟩
    · intro h2; rw [h1]; exact s1 h2
    · intro h2; rw [h1]; exact s2 h2
  · have hl : j+1 < n := by omega
    have h1 : (q+1)/n = a := by
      rw [hq',e,Nat.mul_add_div hn,Nat.div_eq_of_lt hl,Nat.add_zero]
    exact ⟨by rw [hq',e,Nat.mul_add_mod,Nat.mod_eq_of_lt hl],by rw [h1]⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, pos: the counter step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Next

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The next counters `(i, j)`. -/
def h2q3wpNi (n i j : ℕ) : ℕ := if j+1 = n then (if i+1 = n then 0 else i+1) else i
def h2q3wpNj (n j : ℕ) : ℕ := if j+1 = n then 0 else j+1

set_option maxHeartbeats 4000000 in
theorem h2q3wp_next_iends {σ : State} {r : Set ℤ} {n i j : ℕ} (h5 : σ.loc 5 = n)
    (h27 : σ.loc 27 = i) (h28 : σ.loc 28 = j) (hi : i < n) (hj : j < n)
    (hw : ((n+1 : ℕ) : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpNext σ r 60 fun σ' r' =>
      σ'.loc 27 = ((h2q3wpNi n i j : ℕ) : ℤ) ∧ σ'.loc 28 = ((h2q3wpNj n j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 27 → y ≠ 28 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw1 : ((1 : ℕ) : ℤ) ≤ lim.word := by omega
  have hw0 : ((0 : ℕ) : ℤ) ≤ lim.word := by omega
  have hw' : ∀ z : ℕ, z ≤ n+1 → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  unfold h2q3wpNext
  refine IEnds.setI (z := ((j+1 : ℕ) : ℤ)) (IPR.addN (IPR.var h28) (IPR.const hw1) (hw' _ (by omega)))
    (by dcost) fun σ1 a28 f1 m1 => ?_
  have g5 : σ1.loc 5 = n := by rw [f1 5 (by omega),h5]
  have g27 : σ1.loc 27 = i := by rw [f1 27 (by omega),h27]
  have hc : ICR lim σ1 r (v 28 =' v 5) (j+1 = n) := by
    obtain ⟨c1,c2,c3⟩ := ICR.eq (r := r) (IPR.var a28) (IPR.var g5)
    exact ⟨c1,c2.trans (by norm_cast),c3⟩
  have gk : ∀ y, y ≠ 28 → y ≠ 27 → σ1.loc y = σ.loc y := fun y h1 h2 => f1 y h1
  refine IEnds.iteL hc ?_ ?_ (by dcost)
  · intro hjn
    refine IEnds.setI (z := 0) (IPR.const (n := 0) hw0) (by dcost) fun σ2 a28' f2 m2 => ?_
    have g27' : σ2.loc 27 = i := by rw [f2 27 (by omega),g27]
    have g5' : σ2.loc 5 = n := by rw [f2 5 (by omega),g5]
    refine IEnds.setI (z := ((i+1 : ℕ) : ℤ)) (IPR.addN (IPR.var g27') (IPR.const hw1)
      (hw' _ (by omega))) (by dcost) fun σ3 a27 f3 m3 => ?_
    have g5'' : σ3.loc 5 = n := by rw [f3 5 (by omega),g5']
    have hc2 : ICR lim σ3 r (v 27 =' v 5) (i+1 = n) := by
      obtain ⟨c1,c2,c3⟩ := ICR.eq (r := r) (IPR.var a27) (IPR.var g5'')
      exact ⟨c1,c2.trans (by norm_cast),c3⟩
    refine IEnds.iteL hc2 ?_ ?_ (by dcost)
    · intro hin
      refine IEnds.setLP (z := 0) (IPR.const (n := 0) hw0) (by dcost) fun σ4 a27' f4 m4 => ?_
      refine ⟨?_,?_,fun y h27' h28' => ?_,?_,rfl⟩
      · rw [a27']; simp [h2q3wpNi,hjn,hin]
      · rw [f4 28 (by omega),f3 28 (by omega),a28']; simp [h2q3wpNj,hjn]
      · rw [f4 y h27',f3 y h27',f2 y h28',f1 y h28']
      · rw [m4,m3,m2,m1]
    · intro hin
      refine IEnds.setLP (z := ((i+1 : ℕ) : ℤ)) (IPR.var a27) (by dcost) fun σ4 a27' f4 m4 => ?_
      refine ⟨?_,?_,fun y h27' h28' => ?_,?_,rfl⟩
      · rw [a27']; simp [h2q3wpNi,hjn,hin]
      · rw [f4 28 (by omega),f3 28 (by omega),a28']; simp [h2q3wpNj,hjn]
      · rw [f4 y h27',f3 y h27',f2 y h28',f1 y h28']
      · rw [m4,m3,m2,m1]
  · intro hjn
    refine IEnds.setLP (z := ((j+1 : ℕ) : ℤ)) (IPR.var a28) (by dcost) fun σ2 a28' f2 m2 => ?_
    refine ⟨?_,?_,fun y h27' h28' => ?_,?_,rfl⟩
    · rw [f2 27 (by omega),g27]; simp [h2q3wpNi,hjn]
    · rw [a28']; simp [h2q3wpNj,hjn]
    · rw [f2 y h28',f1 y h28']
    · rw [m2,m1]

end Next

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, pos: the round and the request loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Loop

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The left value of request `c`. -/
def h2q3wpLv (Rd : ℕ → ℕ) (n p2 c : ℕ) : ℤ :=
  ((Rd (c/n%n*n+c%n)%p2+p2*(c%n) : ℕ) : ℤ)

/-- The right value of request `c`. -/
def h2q3wpRv (Rd : ℕ → ℕ) (n p2 c : ℕ) : ℤ :=
  ((Rd (c/n%n*n+c%n)/p2+p2*(c/n%n) : ℕ) : ℤ)

/-- The registers that stay constant in the loop. -/
structure H2Q3WPRegs (loc : ℕ → ℤ) (Rr fr red n a p2 len : ℕ) : Prop where
  r1 : loc 1 = Rr
  r2 : loc 2 = fr
  r4 : loc 4 = red
  r5 : loc 5 = n
  r11 : loc 11 = len
  r18 : loc 18 = p2
  r21 : loc 21 = a
  r23 : loc 23 = ((fr+len : ℕ) : ℤ)

theorem H2Q3WPRegs.step {loc loc' : ℕ → ℤ} {Rr fr red n a p2 len : ℕ}
    (h : H2Q3WPRegs loc Rr fr red n a p2 len)
    (hl : ∀ y, y < 24 → loc' y = loc y) (h23 : loc' 23 = loc 23) :
    H2Q3WPRegs loc' Rr fr red n a p2 len :=
  ⟨by rw [hl 1 (by omega),h.r1], by rw [hl 2 (by omega),h.r2], by rw [hl 4 (by omega),h.r4],
   by rw [hl 5 (by omega),h.r5], by rw [hl 11 (by omega),h.r11], by rw [hl 18 (by omega),h.r18],
   by rw [hl 21 (by omega),h.r21], by rw [h23,h.r23]⟩

/-- The loop invariant before request `q`. -/
def H2Q3WPInv (mem0 : ℕ → ℤ) (live : Set ℤ) (Rr fr red n a p2 len : ℕ) (Rd : ℕ → ℕ) (q : ℕ)
    (σ : State) (r : Set ℤ) : Prop :=
  H2Q3WPRegs σ.loc Rr fr red n a p2 len ∧ σ.loc 27 = ((q/n%n : ℕ) : ℤ) ∧
  σ.loc 28 = ((q%n : ℕ) : ℤ) ∧ live ⊆ r ∧ (∀ y < fr, σ.mem y = mem0 y) ∧
  ∀ c < q, σ.mem (fr+c) = h2q3wpLv Rd n p2 c ∧ ((fr+c : ℕ) : ℤ) ∈ r ∧
    σ.mem (fr+len+c) = h2q3wpRv Rd n p2 c ∧ ((fr+len+c : ℕ) : ℤ) ∈ r

set_option maxHeartbeats 8000000 in
/-- One request. -/
theorem h2q3wp_round_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr red n a p2 len q : ℕ} {Rd : ℕ → ℕ}
    (hn : 0 < n) (hp2 : 2^a = p2)
    (hRd : ∀ t < n*n, mem0 (red+t) = Rd t ∧ ((red+t : ℕ) : ℤ) ∈ live ∧ red+t < fr ∧ Rd t < p2*p2)
    (hq : q < len) (hsp : fr+len+len+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hB : ((2*(p2*p2)+2*(p2*n)+n*n+a : ℕ) : ℤ) ≤ lim.word) (hnn : n*n ≤ fr)
    {σ : State} {r : Set ℤ} (h24 : σ.loc 24 = q)
    (hI : H2Q3WPInv mem0 live Rr fr red n a p2 len Rd q σ r) :
    IEnds lim P d (h2q3wpRound pDiv) σ r (40*(a+1)+300) fun σ' r' =>
      σ'.loc 24 = q ∧ H2Q3WPInv mem0 live Rr fr red n a p2 len Rd (q+1) σ' r' := by
  obtain ⟨hR,hi27,hj28,hlive,hlow,hdone⟩ := hI
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hwB : ∀ y : ℕ, y ≤ 2*(p2*p2)+2*(p2*n)+n*n+a → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hB
  have hp2' : 1 ≤ p2 := by rw [← hp2]; exact Nat.one_le_two_pow
  have hai : a < p2 := by rw [← hp2]; exact Nat.lt_two_pow_self
  have hqn : q%n < n := Nat.mod_lt _ hn
  have hqm : q/n%n < n := Nat.mod_lt _ hn
  have ht : q/n%n*n+q%n < n*n := by nlinarith
  set i := q/n%n with hid
  set j := q%n with hjd
  set t := i*n+j with htd
  obtain ⟨m1,l1,s1,b1⟩ := hRd t ht
  have hin : i*n ≤ n*n := Nat.mul_le_mul_right _ hqm.le
  have hpn : p2*j ≤ p2*n := Nat.mul_le_mul_left _ hqn.le
  have hpi : p2*i ≤ p2*n := Nat.mul_le_mul_left _ hqm.le
  have hrt : Rd t < p2*p2 := b1
  have hnle : n ≤ n*n := Nat.le_mul_self n
  unfold h2q3wpRound
  -- v25 := res
  refine IEnds.setI (z := (Rd t : ℤ)) (IPR.load (IPR.addN (IPR.var hR.r4) (IPR.addN
    (IPR.mulN (IPR.var hi27) (IPR.var hR.r5) (hw _ (by omega)))
    (IPR.var hj28) (hw _ (by omega))) (hw _ (by omega))) (by omega)
    (by rw [hlow _ (by omega)]; exact m1) (hlive l1)) (by dcost) fun σ1 a25 f1 e1 => ?_
  have g1 : ∀ y, y ≠ 25 → σ1.loc y = σ.loc y := fun y hy => f1 y hy
  have hdiv := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (μ := σ1.mem) (r := r) (N := Rd t)
    (D := p2) (m := a) hS hp2' hPd (by rw [hp2]; exact hrt) (by rw [hp2]; exact hwB _ (by omega))
    (hwB a (by omega))
  refine IEnds.callI (vals := [(Rd t : ℤ), (p2 : ℤ), (a : ℤ)])
    (R := fun ret μ' r' => ret = ((Rd t / p2 : ℕ) : ℤ) ∧ μ' = σ1.mem ∧ r' = r) hdiv ?_ hd (by dcost)
    fun ret μ' r' ⟨hret,hμ,hr⟩ σ2 a26 f2 m2 => ?_
  · exact List.Forall₂.cons (IPR.var a25) (List.Forall₂.cons
      (IPR.var (by rw [g1 18 (by omega),hR.r18])) (List.Forall₂.cons
        (IPR.var (by rw [g1 21 (by omega),hR.r21])) List.Forall₂.nil))
  subst r'
  have g2 : ∀ y, y ≠ 25 ∧ y ≠ 26 → σ2.loc y = σ.loc y := fun y hy => (f2 y hy.2).trans (g1 y hy.1)
  have e25 : σ2.loc 25 = Rd t := by rw [f2 25 (by omega),a25]
  have e26 : σ2.loc 26 = ((Rd t / p2 : ℕ) : ℤ) := by rw [a26,hret]
  have hmem2 : σ2.mem = σ.mem := by rw [m2,hμ,e1]
  have hdm : Rd t/p2*p2 ≤ Rd t := Nat.div_mul_le_self _ _
  have hmod : Rd t - Rd t/p2*p2 = Rd t % p2 := by rw [Nat.mod_eq_sub_mul_div, Nat.mul_comm p2]
  have hdl : Rd t/p2 ≤ Rd t := Nat.div_le_self _ _
  have hmd : Rd t % p2 ≤ Rd t := Nat.mod_le _ _
  have hdp : Rd t/p2*p2 ≤ p2*p2 := by nlinarith
  have hfq : fr+q < lim.space := by omega
  have hpq : fr+len+q < lim.space := by omega
  have hr2 : σ2.loc 2 = fr := by rw [g2 2 (by omega),hR.r2]
  have hr23 : σ2.loc 23 = ((fr+len : ℕ) : ℤ) := by rw [g2 23 (by omega),hR.r23]
  have hr24 : σ2.loc 24 = q := by rw [g2 24 (by omega),h24]
  have hr18 : σ2.loc 18 = p2 := by rw [g2 18 (by omega),hR.r18]
  have hr27 : σ2.loc 27 = i := by rw [g2 27 (by omega),hi27]
  have hr28 : σ2.loc 28 = j := by rw [g2 28 (by omega),hj28]
  refine IEnds.storeI (b := fr+q) (z := h2q3wpLv Rd n p2 q) (IPR.addN (IPR.var hr2) (IPR.var hr24)
    (hw _ (by omega))) (IPR.eq (IPR.addN (IPR.subN (IPR.var e25) (IPR.mulN (IPR.var e26)
      (IPR.var hr18) (hwB _ (by omega))) hdm (hwB _ (by omega))) (IPR.mulN (IPR.var hr18)
      (IPR.var hr28) (hwB _ (by omega))) (hwB _ (by omega))) (by unfold h2q3wpLv; rw [hmod]))
    hfq (by dcost) fun σ3 l3 mb3 mo3 => ?_
  have hr23' : σ3.loc 23 = ((fr+len : ℕ) : ℤ) := by rw [l3,hr23]
  refine IEnds.storeI (b := fr+len+q) (z := h2q3wpRv Rd n p2 q) (IPR.addN (IPR.var hr23')
    (IPR.var (by rw [l3,hr24])) (hw _ (by omega))) (IPR.eq (IPR.addN (IPR.var (by rw [l3,e26]))
      (IPR.mulN (IPR.var (by rw [l3,hr18])) (IPR.var (by rw [l3,hr27])) (hwB _ (by omega)))
      (hwB _ (by omega))) (by unfold h2q3wpRv; rfl))
    hpq (by dcost) fun σ4 l4 mb4 mo4 => ?_
  have hl4 : ∀ y, σ4.loc y = σ2.loc y := fun y => by rw [l4,l3]
  refine IEnds.mono (h2q3wp_next_iends (σ := σ4) (n := n) (i := i) (j := j) (by rw [hl4,g2 5 (by omega),hR.r5])
    (by rw [hl4,hr27]) (by rw [hl4,hr28]) hqm hqn (hwB _ (by omega)) h100) (by dcost) ?_
  rintro σ5 r5 ⟨a27,a28,ao,am,rfl⟩
  have hcnt := h2q3wpos_cnt (n := n) (q := q) hn
  have ni : h2q3wpNi n i j = (q+1)/n%n := by
    unfold h2q3wpNi
    by_cases h1 : j+1 = n
    · obtain ⟨-,h2,h3⟩ := hcnt.1 h1
      by_cases h4 : i+1 = n
      · rw [if_pos h1,if_pos h4]; exact (h2 h4).symm
      · rw [if_pos h1,if_neg h4]; exact (h3 h4).symm
    · rw [if_neg h1]; exact (hcnt.2 h1).2.symm
  have nj : h2q3wpNj n j = (q+1)%n := by
    unfold h2q3wpNj
    by_cases h1 : j+1 = n
    · rw [if_pos h1]; exact (hcnt.1 h1).1.symm
    · rw [if_neg h1]; exact (hcnt.2 h1).1.symm
  have hlocs : ∀ y, y < 24 → σ5.loc y = σ.loc y := fun y hy => by
    rw [ao y (by omega) (by omega),hl4,g2 y (by omega)]
  have hmo : ∀ y, y ≠ fr+q → y ≠ fr+len+q → σ5.mem y = σ.mem y := fun y h1 h2 => by
    rw [am,mo4 y h2,mo3 y h1,hmem2]
  have hr' : r ⊆ insert ((fr+len+q : ℕ) : ℤ) (insert ((fr+q : ℕ) : ℤ) r) := fun z hz => by
    simp only [Set.mem_insert_iff]; tauto
  refine ⟨by rw [ao 24 (by omega) (by omega),hl4,hr24],?_,?_,?_,hlive.trans hr',?_,?_⟩
  · exact hR.step hlocs (by rw [ao 23 (by omega) (by omega),hl4,hr23,hR.r23])
  · rw [a27,ni]
  · rw [a28,nj]
  · intro y hy; rw [hmo y (by omega) (by omega),hlow y hy]
  · intro c hc
    by_cases hcq : c < q
    · obtain ⟨t1,t2,t3,t4⟩ := hdone c hcq
      refine ⟨?_,?_,?_,?_⟩
      · rw [hmo _ (by omega) (by omega),t1]
      · exact hr' t2 |> fun h => by simpa using Or.inr (Or.inr t2)
      · rw [hmo _ (by omega) (by omega),t3]
      · simpa using Or.inr (Or.inr t4)
    · have hcq' : c = q := by omega
      subst hcq'
      refine ⟨?_,?_,?_,?_⟩
      · rw [am,mo4 _ (by omega),mb3]
      · simp
      · rw [am]; exact mb4
      · simp
  
theorem H2Q3WPInv.upd {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr red n a p2 len : ℕ} {Rd : ℕ → ℕ}
    {q : ℕ} {σ : State} {r : Set ℤ} (h : H2Q3WPInv mem0 live Rr fr red n a p2 len Rd q σ r) (w : ℤ) :
    H2Q3WPInv mem0 live Rr fr red n a p2 len Rd q
      { σ with loc := Function.update σ.loc 24 w } r := by
  obtain ⟨hR,h27,h28,h2,h3,h4⟩ := h
  refine ⟨hR.step (fun y hy => ?_) ?_,?_,?_,h2,h3,h4⟩
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h27
  · simp only [Function.update_apply]; rw [if_neg (by omega)]; exact h28

/-- The request loop. -/
theorem h2q3wp_loop_iends {pDiv : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hS : Std lim) {mem0 : ℕ → ℤ} {live : Set ℤ} {Rr fr red n a p2 len : ℕ} {Rd : ℕ → ℕ}
    (hn : 0 < n) (hp2 : 2^a = p2)
    (hRd : ∀ t < n*n, mem0 (red+t) = Rd t ∧ ((red+t : ℕ) : ℤ) ∈ live ∧ red+t < fr ∧ Rd t < p2*p2)
    (hsp : fr+len+len+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hB : ((2*(p2*p2)+2*(p2*n)+n*n+a : ℕ) : ℤ) ≤ lim.word) (hnn : n*n ≤ fr)
    {σ : State} {r : Set ℤ}
    (hI : H2Q3WPInv mem0 live Rr fr red n a p2 len Rd 0 σ r) :
    IEnds lim P d (Stmt.for 24 (v 11) (h2q3wpRound pDiv)) σ r (len*(40*(a+1)+300+8)+6)
      fun σ' r' => H2Q3WPInv mem0 live Rr fr red n a p2 len Rd len σ' r' := by
  have hNw : (len : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : len ≤ lim.space)) hsw
  refine IEnds.for (fun z σ' r' => H2Q3WPInv mem0 live Rr fr red n a p2 len Rd z σ' r') len
    (40*(a+1)+300) (hI.upd 0) ?_ ?_ ?_ hNw (le_of_eq (by simp only [Expr.cost]; ring))
  · intro z σ' r' hz h24 hI'
    refine (h2q3wp_round_iends hPd hd hS hn hp2 hRd hz hsp hsw hB hnn h24 hI').mono le_rfl ?_
    rintro σ'' r'' ⟨a1,a2⟩
    exact ⟨a1,a2.upd _⟩
  · intro σ' r' h24 hI'
    exact hI'
  · intro z σ' r' hz h24 hI'
    exact ⟨trivial,by simp only [Expr.val]; rw [hI'.1.r11],trivial⟩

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
# H2 / Q3, a2' words, pos: the prelude (loads, length, `clog₄`, side, loop setup)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run1

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wp_a_iends {σ : State} {r0 : Set ℤ} {R fr ctx red n s p : ℕ} (h1 : σ.loc 1 = R)
    (m1 : σ.mem (R+1) = ctx) (m2 : σ.mem (R+2) = red) (c0 : σ.mem ctx = n)
    (c5 : σ.mem (ctx+5) = s) (c6 : σ.mem (ctx+6) = p)
    (l1 : ((R+1 : ℕ) : ℤ) ∈ r0) (l2 : ((R+2 : ℕ) : ℤ) ∈ r0) (k0 : ((ctx : ℕ) : ℤ) ∈ r0)
    (k5 : ((ctx+5 : ℕ) : ℤ) ∈ r0) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ r0)
    (hsp : ctx+6 < lim.space) (hsp1 : R+2 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpA σ r0 100 fun σ' r' =>
      σ'.loc 3 = ctx ∧ σ'.loc 4 = red ∧ σ'.loc 5 = n ∧ σ'.loc 6 = s ∧ σ'.loc 7 = p ∧
      (∀ y, (y < 3 ∨ 7 < y) → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r0 := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wpA
  refine IEnds.setI (z := (ctx : ℤ)) (IPR.load (IPR.addN (IPR.var h1) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega))) (by omega) m1 l1) (by dcost) fun σ1 a3 f1 e1 => ?_
  refine IEnds.setI (z := (red : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f1 1 (by omega),h1]))
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (by omega) (by rw [e1,m2]) l2) (by dcost)
    fun σ2 a4 f2 e2 => ?_
  refine IEnds.setI (z := (n : ℤ)) (IPR.load (IPR.var (by rw [f2 3 (by omega),a3]) : IPR lim σ2 r0 (v 3) ((ctx : ℕ) : ℤ))
    (by omega) (by rw [e2,e1,c0]) k0) (by dcost) fun σ3 a5 f3 e3 => ?_
  refine IEnds.setI (z := (s : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f3 3 (by omega),f2 3 (by omega),a3]))
    (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (by omega) (by rw [e3,e2,e1,c5]) k5) (by dcost)
    fun σ4 a6 f4 e4 => ?_
  refine IEnds.setLP (z := (p : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f4 3 (by omega),f3 3 (by omega),
    f2 3 (by omega),a3])) (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega)
    (by rw [e4,e3,e2,e1,c6]) k6) (by dcost) fun σ5 a7 f5 e5 => ?_
  refine ⟨by rw [f5 3 (by omega),f4 3 (by omega),f3 3 (by omega),f2 3 (by omega),a3],
    by rw [f5 4 (by omega),f4 4 (by omega),f3 4 (by omega),a4],
    by rw [f5 5 (by omega),f4 5 (by omega),a5], by rw [f5 6 (by omega),a6], a7,
    fun y hy => ?_,by rw [e5,e4,e3,e2,e1],rfl⟩
  rw [f5 y (by omega),f4 y (by omega),f3 y (by omega),f2 y (by omega),f1 y (by omega)]

theorem h2q3wp_len_iends {σ : State} {r : Set ℤ} {n s : ℕ} (hs : 1 ≤ s) (h5 : σ.loc 5 = n)
    (h6 : σ.loc 6 = s) (hw : ((n+s+1 : ℕ) : ℤ) ≤ lim.word)
    (hL : (((n+s-1)/s*n : ℕ) : ℤ) ≤ lim.word) (hL' : (((n+s-1)/s*(n*n) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpLen σ r (40*n+200) fun σ' r' =>
      σ'.loc 11 = (((n+s-1)/s*(n*n) : ℕ) : ℤ) ∧ σ'.loc 14 = n ∧
      (∀ y, y ≠ 9 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r := by
  have hw' : ∀ z : ℕ, z ≤ n+s+1 → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hw
  have h0 : ((0 : ℕ) : ℤ) ≤ lim.word := hw' 0 (by omega)
  unfold h2q3wpLen
  refine IEnds.setI (z := (s : ℤ)) (IPR.var h6) (by dcost) fun σ1 a13 f1 e1 => ?_
  refine IEnds.setI (z := (n : ℤ)) (IPR.var (by rw [f1 5 (by omega),h5])) (by dcost)
    fun σ2 a14 f2 e2 => ?_
  refine IEnds.setI (z := 0) (IPR.const (n := 0) h0) (by dcost) fun σ3 a11 f3 e3 => ?_
  refine IEnds.setI (z := 0) (IPR.const (n := 0) h0) (by dcost) fun σ4 a12 f4 e4 => ?_
  refine IEnds.thenI (40*n+10) (h2q3wc_count_iends (σ := σ4) (r := r) (n := n) (s := s) hs
    (by rw [f4 13 (by omega),f3 13 (by omega),f2 13 (by omega),a13])
    (by rw [f4 14 (by omega),f3 14 (by omega),a14]) (by rw [f4 11 (by omega),a11]) a12 hw)
    (by dcost) fun σ5 r5 ⟨b11,bo,bm,rfl⟩ => ?_
  have b14 : σ5.loc 14 = n := by rw [bo 14 (by omega) (by omega) (by omega),f4 14 (by omega),f3 14 (by omega),a14]
  refine IEnds.setLP (z := (((n+s-1)/s*(n*n) : ℕ) : ℤ)) (IPR.eq (IPR.mulN (IPR.mulN (IPR.var b11)
    (IPR.var b14) hL) (IPR.var b14) (by rw [Nat.mul_assoc]; exact hL')) (by push_cast; ring))
    (by dcost) fun σ6 a11' f6 e6 => ?_
  refine ⟨a11',by rw [f6 14 (by omega),b14],fun y h9 h11 h12 h13 h14 => ?_,by rw [e6,bm,e4,e3,e2,e1],rfl⟩
  rw [f6 y h11,bo y h9 h11 h12,f4 y h12,f3 y h11,f2 y h14,f1 y h13]

theorem h2q3wp_clog_iends {pClog : ℕ} (hClog : P[pClog]? = some pcClog4Body) {σ : State}
    {r : Set ℤ} {p B : ℕ} (hd : d < lim.depth) (h7 : σ.loc 7 = p) (hB : (B : ℤ) ≤ lim.word)
    (hB4 : 4^Nat.clog 4 p ≤ B) (hB1 : 4 ≤ B) (h1 : (1 : ℤ) ≤ lim.word) :
    IEnds lim P d (.call pClog [k 1, v 7] 8) σ r (12*Nat.clog 4 p+60) fun σ' r' =>
      σ'.loc 8 = (Nat.clog 4 p : ℤ) ∧ (∀ y, y ≠ 8 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
      r ⊆ r' := by
  obtain ⟨nh0,-⟩ := pcLayout_noHeap
  have hE : Ends lim P (d+1) pcClog4Body ⟨frame [((1 : ℕ) : ℤ),(p : ℤ)],σ.mem⟩
      (12*Nat.clog 4 p+20) (fun σ' => σ'.loc 0 = (Nat.clog 4 p : ℤ) ∧ σ'.mem = σ.mem) := by
    have := pcClog4_ends (lim := lim) (P := P) (d := d+1) (s := 1) (p := p) (μ := σ.mem) hB
      (by rw [one_mul]; exact hB4) hB1
    rw [one_mul] at this
    exact this
  obtain ⟨t1,r1,ht1,e1⟩ := pc_regcall (loc := σ.loc) (mem := σ.mem) (x := 8) (live := r)
    (res := (Nat.clog 4 p : ℤ)) (vals := [((1 : ℕ) : ℤ),(p : ℤ)]) (args := [k 1,v 7]) (d := d) hClog nh0 hd
    (by intro e he; simp at he; rcases he with rfl|rfl <;> simp [Expr.Safe,oracleNativeRegisterExpr] <;> omega)
    (by simp [Expr.val,h7])
    hE
  refine ⟨_,t1,r1,e1,?_,?_⟩
  · simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at ht1 ⊢; omega
  · refine ⟨by simp,fun y hy => by simp [Function.update_apply,hy],rfl,e1.keeps⟩

end Run1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, pos: the side, the loop setup, the record stores and the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run2

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wp_side_iends {σ : State} {r : Set ℤ} {a : ℕ} (h8 : σ.loc 8 = a)
    (hw4 : ((4^a : ℕ) : ℤ) ≤ lim.word) (hk : (a : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpSide σ r (20*a+100) fun σ' r' =>
      σ'.loc 18 = ((2^a : ℕ) : ℤ) ∧ σ'.loc 21 = a ∧
      (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧
      r' = r := by
  unfold h2q3wpSide
  refine IEnds.setI (z := (a : ℤ)) (IPR.var h8) (by dcost) fun σ1 a21 f1 e1 => ?_
  refine IEnds.setI (z := 1) (IPR.const (n := 1) (by omega)) (by dcost) fun σ2 a18 f2 e2 => ?_
  refine IEnds.setI (z := 1) (IPR.const (n := 1) (by omega)) (by dcost) fun σ3 a20 f3 e3 => ?_
  refine (h2q3wd_pow_iends (σ := σ3) (r := r) (kk := a)
    (by rw [f3 18 (by omega),a18]) a20 (by rw [f3 21 (by omega),f2 21 (by omega),a21]) hw4 hk h100).mono
    (by dcost) ?_
  rintro σ4 r4 ⟨b18,b20,bo,bm,rfl⟩
  refine ⟨b18,by rw [bo 21 (by omega) (by omega) (by omega),f3 21 (by omega),f2 21 (by omega),a21],
    fun y h18 h19 h20 h21 => ?_,by rw [bm,e3,e2,e1],rfl⟩
  rw [bo y h18 h19 h20,f3 y h20,f2 y h18,f1 y h21]

theorem h2q3wp_mid_iends {σ : State} {r : Set ℤ} {fr len : ℕ} (h2 : σ.loc 2 = fr)
    (h11 : σ.loc 11 = len) (hsp : fr+len ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpMid σ r 60 fun σ' r' =>
      σ'.loc 23 = ((fr+len : ℕ) : ℤ) ∧ σ'.loc 27 = 0 ∧ σ'.loc 28 = 0 ∧
      (∀ y, y ≠ 23 → y ≠ 27 → y ≠ 28 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wpMid
  refine IEnds.setI (z := ((fr+len : ℕ) : ℤ)) (IPR.addN (IPR.var h2) (IPR.var h11) (hw _ hsp))
    (by dcost) fun σ1 a23 f1 e1 => ?_
  refine IEnds.setI (z := 0) (IPR.const (n := 0) (by omega)) (by dcost) fun σ2 a27 f2 e2 => ?_
  refine IEnds.setLP (z := 0) (IPR.const (n := 0) (by omega)) (by dcost) fun σ3 a28 f3 e3 => ?_
  refine ⟨by rw [f3 23 (by omega),f2 23 (by omega),a23],by rw [f3 27 (by omega),a27],a28,
    fun y h23 h27 h28 => ?_,by rw [e3,e2,e1],rfl⟩
  rw [f3 y h28,f2 y h27,f1 y h23]

set_option maxHeartbeats 8000000 in
theorem h2q3wp_stores_iends {σ : State} {r0 : Set ℤ} {R Rr fr len : ℕ} (h23 : σ.loc 23 = ((fr+len : ℕ) : ℤ))
    (h1 : σ.loc 1 = Rr) (h2 : σ.loc 2 = fr) (h11 : σ.loc 11 = len) (hR : R = fr+len+len)
    (hsp : R+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wpStores σ r0 100 fun σ' r' =>
      σ'.loc 0 = R ∧ (∀ y < R, σ'.mem y = σ.mem y) ∧
      Seg σ'.mem R [((R+4 : ℕ) : ℤ),(Rr : ℤ),(fr : ℤ),((fr+len : ℕ) : ℤ)] ∧
      oracleLightDenseSpan r' R 4 ∧ r0 ⊆ r' := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wpStores
  refine IEnds.setI (z := (R : ℤ)) (IPR.eq (IPR.addN (IPR.var h23) (IPR.var h11) (hw _ (by omega)))
    (by rw [hR])) (by dcost) fun σ1 a29 f1 e1 => ?_
  have g1 : ∀ y, y ≠ 29 → σ1.loc y = σ.loc y := f1
  refine IEnds.storeI (b := R) (z := ((R+4 : ℕ) : ℤ)) (IPR.var a29) (IPR.addN (IPR.var a29)
    (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (by omega) (by dcost) fun σ2 l2 mb2 mo2 => ?_
  have hl2 : ∀ y, σ2.loc y = σ1.loc y := fun y => by rw [l2]
  refine IEnds.storeI (b := R+1) (z := (Rr : ℤ)) (IPR.addN (IPR.var (by rw [hl2,a29]))
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl2,g1 1 (by omega),h1]))
    (by omega) (by dcost) fun σ3 l3 mb3 mo3 => ?_
  have hl3 : ∀ y, σ3.loc y = σ1.loc y := fun y => by rw [l3,hl2]
  refine IEnds.storeI (b := R+2) (z := (fr : ℤ)) (IPR.addN (IPR.var (by rw [hl3,a29]))
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl3,g1 2 (by omega),h2]))
    (by omega) (by dcost) fun σ4 l4 mb4 mo4 => ?_
  have hl4 : ∀ y, σ4.loc y = σ1.loc y := fun y => by rw [l4,hl3]
  refine IEnds.storeI (b := R+3) (z := ((fr+len : ℕ) : ℤ)) (IPR.addN (IPR.var (by rw [hl4,a29]))
    (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl4,g1 23 (by omega),h23]))
    (by omega) (by dcost) fun σ5 l5 mb5 mo5 => ?_
  have hl5 : ∀ y, σ5.loc y = σ1.loc y := fun y => by rw [l5,hl4]
  refine IEnds.setLP (z := (R : ℤ)) (IPR.var (by rw [hl5,a29])) (by dcost) fun σ6 a0 f6 e6 => ?_
  refine ⟨a0,fun y hy => ?_,fun i hi => ?_,fun i h0 h1' => ?_,fun z hz => ?_⟩
  · rw [e6,mo5 y (by omega),mo4 y (by omega),mo3 y (by omega),mo2 y (by omega),e1]
  · have : i < 4 := by simpa using hi
    interval_cases i
    · show σ6.mem R = _
      rw [e6,mo5 _ (by omega),mo4 _ (by omega),mo3 _ (by omega),mb2]; rfl
    · rw [e6,mo5 _ (by omega),mo4 _ (by omega),mb3]; rfl
    · rw [e6,mo5 _ (by omega),mb4]; rfl
    · rw [e6,mb5]; rfl
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 4 := by exact_mod_cast h1'
    simp only [Set.mem_insert_iff]
    push_cast
    interval_cases j <;> simp <;> omega
  · simp only [Set.mem_insert_iff]; tauto

end Run2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, pos: the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run3

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the body. -/
def h2q3wpTime (n a len : ℕ) : ℕ := 40*n+32*a+800+(len*(40*(a+1)+300+8)+6)+100

set_option maxHeartbeats 16000000 in
theorem h2q3wp_run {pDiv pClog : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody)
    (hClog : P[pClog]? = some pcClog4Body) (hd : d < lim.depth) {b Rr fr ctx red n s p a p2 : ℕ}
    {mem0 : ℕ → ℤ} {live : Set ℤ} {Rd : ℕ → ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) (hs : 1 ≤ s) (hn : 0 < n) (hsn : s ≤ n)
    (hp2 : 2^a = p2) (ha : a = Nat.clog 4 p)
    (hB : ((2*(p2*p2)+2*(p2*n)+n*n+a : ℕ) : ℤ) ≤ lim.word)
    (m1 : mem0 (Rr+1) = ctx) (m2 : mem0 (Rr+2) = red) (c0 : mem0 ctx = n) (c5 : mem0 (ctx+5) = s)
    (c6 : mem0 (ctx+6) = p) (l1 : ((Rr+1 : ℕ) : ℤ) ∈ live) (l2 : ((Rr+2 : ℕ) : ℤ) ∈ live)
    (k0 : ((ctx : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (hsp : ctx+6 < lim.space) (hsp1 : Rr+2 < lim.space) (hnn : 3*(n*n) ≤ fr)
    (hsp3 : fr+(n+s-1)/s*(n*n)+(n+s-1)/s*(n*n)+4 ≤ lim.space)
    (hRd : ∀ t < n*n, mem0 (red+t) = Rd t ∧ ((red+t : ℕ) : ℤ) ∈ live ∧ red+t < fr ∧ Rd t < p2*p2) :
    IEnds lim P d (h2q3wpBody pDiv pClog) ⟨frame [(b : ℤ),(Rr : ℤ),(fr : ℤ)],mem0⟩ live
      (h2q3wpTime n a ((n+s-1)/s*(n*n))) fun σ' r' =>
      σ'.loc 0 = ((fr+(n+s-1)/s*(n*n)+(n+s-1)/s*(n*n) : ℕ) : ℤ) ∧
      (∀ z < fr, σ'.mem z = mem0 z) ∧
      Seg σ'.mem (fr+(n+s-1)/s*(n*n)+(n+s-1)/s*(n*n))
        [((fr+(n+s-1)/s*(n*n)+(n+s-1)/s*(n*n)+4 : ℕ) : ℤ),(Rr : ℤ),(fr : ℤ),
          ((fr+(n+s-1)/s*(n*n) : ℕ) : ℤ)] ∧
      oracleLightDenseSpan r' ((fr+(n+s-1)/s*(n*n)+(n+s-1)/s*(n*n) : ℕ) : ℤ) 4 ∧ live ⊆ r' ∧
      ∀ c < (n+s-1)/s*(n*n), σ'.mem (fr+c) = h2q3wpLv Rd n p2 c ∧ ((fr+c : ℕ) : ℤ) ∈ r' ∧
        σ'.mem (fr+(n+s-1)/s*(n*n)+c) = h2q3wpRv Rd n p2 c ∧
        ((fr+(n+s-1)/s*(n*n)+c : ℕ) : ℤ) ∈ r' := by
  set len := (n+s-1)/s*(n*n) with hlen
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hwB : ∀ y : ℕ, y ≤ 2*(p2*p2)+2*(p2*n)+n*n+a → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hB
  have hS : Std lim := ⟨hsw,h100⟩
  have hnle : n ≤ n*n := Nat.le_mul_self n
  have hnn' : 1 ≤ n*n := Nat.mul_pos hn hn
  have hJ1 : 1 ≤ (n+s-1)/s := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  have hlen1 : n*n ≤ len := Nat.le_mul_of_pos_left _ (by omega)
  have hJn : (n+s-1)/s*n ≤ len := by
    rw [hlen,← Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hp4 : 4^a = p2*p2 := by
    rw [← hp2,← mul_pow]; norm_num
  have hp2pos : 1 ≤ p2 := by rw [← hp2]; exact Nat.two_pow_pos _
  have hpp : 1 ≤ p2*p2 := Nat.mul_pos hp2pos hp2pos
  have hpn : 1 ≤ p2*n := Nat.mul_pos hp2pos hn
  have hpple : p2*p2 ≤ 2*(p2*p2)+2*(p2*n)+n*n+a := by omega
  unfold h2q3wpBody
  set σ0 : State := ⟨frame [(b : ℤ),(Rr : ℤ),(fr : ℤ)],mem0⟩ with hσ0
  refine IEnds.thenI 100 (h2q3wp_a_iends (σ := σ0) (r0 := live) (R := Rr) (fr := fr) (ctx := ctx)
    (red := red) (n := n) (s := s) (p := p) (by simp [hσ0,frame]) m1 m2 c0 c5 c6 l1 l2 k0 k5 k6
    hsp hsp1 hsw h100) (by unfold h2q3wpTime; omega)
    fun σA rA ⟨a3,a4,a5,a6,a7,ao,am,hrA⟩ => ?_
  obtain rfl := hrA.symm
  have hA1 : σA.loc 1 = Rr := by rw [ao 1 (by omega)]; simp [hσ0,frame]
  have hA2 : σA.loc 2 = fr := by rw [ao 2 (by omega)]; simp [hσ0,frame]
  refine IEnds.thenI (40*n+200) (h2q3wp_len_iends (σ := σA) (r := live) (n := n) (s := s) hs a5 a6
    (hw _ (by omega)) (hw _ (by omega)) (hw _ (by omega))) (by unfold h2q3wpTime; omega)
    fun σB rB ⟨b11,b14,bo,bm,hrB⟩ => ?_
  obtain rfl := hrB.symm
  have hB7 : σB.loc 7 = p := by rw [bo 7 (by omega) (by omega) (by omega) (by omega) (by omega),a7]
  have hcl := h2q3wp_clog_iends (σ := σB) (r := live) hClog hd hB7
    (B := 2*(p2*p2)+2*(p2*n)+n*n+a) hB (by rw [← ha,hp4]; exact hpple) (by omega) (by omega)
  rw [← ha] at hcl
  refine IEnds.thenI (12*a+60) hcl
    (by unfold h2q3wpTime; omega) fun σC rC ⟨c8,co,cm,hrC⟩ => ?_
  refine IEnds.thenI (20*a+100) (h2q3wp_side_iends (σ := σC) (r := rC) (a := a) c8
    (by rw [hp4]; exact hwB _ hpple) (hwB _ (by omega)) h100) (by unfold h2q3wpTime; omega)
    fun σD rD ⟨d18,d21,do_,dm,hrD⟩ => ?_
  obtain rfl := hrD.symm
  rw [hp2] at d18
  have hD2 : σD.loc 2 = fr := by
    rw [do_ 2 (by omega) (by omega) (by omega) (by omega),co 2 (by omega),
      bo 2 (by omega) (by omega) (by omega) (by omega) (by omega),hA2]
  have hD11 : σD.loc 11 = len := by
    rw [do_ 11 (by omega) (by omega) (by omega) (by omega),co 11 (by omega),b11]
  refine IEnds.thenI 60 (h2q3wp_mid_iends (σ := σD) hD2 hD11 (by omega) hsw h100)
    (by unfold h2q3wpTime; omega) fun σE rE ⟨e23,e27,e28,eo,em,hrE⟩ => ?_
  obtain rfl := hrE.symm
  have key : ∀ y, y ≠ 8 → y ≠ 9 → y ≠ 11 → y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 18 → y ≠ 19 → y ≠ 20 →
      y ≠ 21 → y ≠ 23 → y ≠ 27 → y ≠ 28 → σE.loc y = σA.loc y := fun y h8 h9 h11 h12 h13 h14 h18 h19 h20
      h21 h23 h27 h28 => by
    rw [eo y h23 h27 h28,do_ y h18 h19 h20 h21,co y h8,bo y h9 h11 h12 h13 h14]
  have hI0 : H2Q3WPInv mem0 live Rr fr red n a p2 len Rd 0 σE rC := by
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,e23⟩,by simpa using e27,by simpa using e28,hrC,fun y hy => ?_,
      fun c hc => by omega⟩
    · rw [key 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),hA1]
    · rw [key 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),hA2]
    · rw [key 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),a4]
    · rw [key 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega),a5]
    · rw [eo 11 (by omega) (by omega) (by omega),hD11]
    · rw [eo 18 (by omega) (by omega) (by omega),d18]
    · rw [eo 21 (by omega) (by omega) (by omega),d21]
    · rw [em,dm,cm,bm,am]
  refine IEnds.thenI (len*(40*(a+1)+300+8)+6) (h2q3wp_loop_iends hPd hd hS (by omega) hp2 hRd hsp3 hsw
    hB (by omega) hI0) (by unfold h2q3wpTime; omega) fun σF rF hIF => ?_
  obtain ⟨hRF,hF27,hF28,hliveF,hlowF,hdoneF⟩ := hIF
  refine (h2q3wp_stores_iends (σ := σF) (r0 := rF) (R := fr+len+len) (Rr := Rr) (fr := fr) (len := len)
    hRF.r23 hRF.r1 hRF.r2 hRF.r11 rfl hsp3 hsw h100).mono (by unfold h2q3wpTime; omega) ?_
  rintro σ' r' ⟨o0,okeep,oseg,ospan,osub⟩
  refine ⟨o0,fun z hz => by rw [okeep z (by omega),hlowF z hz],oseg,ospan,hliveF.trans osub,
    fun c hc => ?_⟩
  obtain ⟨t1,t2,t3,t4⟩ := hdoneF c hc
  exact ⟨by rw [okeep _ (by omega)]; exact t1,osub t2,by rw [okeep _ (by omega)]; exact t3,osub t4⟩

end Run3

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, pos: the stage `frontierH2Q3W_pos`

`frontierH2Q3W_pos_done : type_of% @frontierH2Q3W_pos`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wpNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wpNeed_poly : PolyNeedN h2q3wpNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

/-- The time bound. -/
theorem h2q3wp_time_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    h2q3wpTime x.n (Nat.clog 4 x.p) x.len ≤
      60000*((x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp))) := by
  have hc := lowChannelCount_pos (mid x hp)
  have hlenn : x.n ≤ x.len := by
    show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    have h1 : 1 ≤ (x.n+x.s-1)/x.s := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    calc x.n ≤ 1*(x.n*x.n) := by rw [one_mul]; exact Nat.le_mul_self _
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have haM : Nat.clog 4 x.p ≤ mid x hp := Nat.clog_mono_right 4 (Nat.le_mul_of_pos_left _ (by omega))
  unfold h2q3wpTime
  set L := Nat.log 2 x.n+mid x hp+1 with hL
  set c := lowChannelCount (mid x hp) with hcd
  set a := Nat.clog 4 x.p with had
  set len := x.len with hlen
  have hL1 : 1 ≤ L := by omega
  have haL : a ≤ L := by omega
  have hLc : L ≤ L^2*c := by
    rw [sq]; calc L = L*1*1 := by ring
      _ ≤ L*L*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc
  set Y := L^2*c with hY
  have h1 : len*(40*(a+1)+300+8) ≤ len*(388*L) := Nat.mul_le_mul_left _ (by omega)
  have h2 : len*(388*L) ≤ 388*((len+1)*Y) := by
    have : len*L ≤ (len+1)*Y := Nat.mul_le_mul (by omega) hLc
    linarith only [this]
  have h3 : L ≤ (len+1)*Y := le_trans hLc (Nat.le_mul_of_pos_left _ (by omega))
  have h4 : 1 ≤ (len+1)*Y := Nat.mul_pos (by omega) (by omega)
  have h5 : len ≤ (len+1)*Y := le_trans (by omega : len ≤ (len+1)*1) (Nat.mul_le_mul_left _ (le_trans hL1 hLc))
  linarith only [h1,h2,h3,h4,h5,hlenn,haL]

/-- The two tables' values. -/
theorem h2q3wp_val (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (i : ℕ) :
    h2q3wpLv (h2q3wpRes x source) x.n (oracleUnitSide x.p) i =
      (((h2q3wPos x hp source hn i).1 : ℕ) : ℤ) ∧
    h2q3wpRv (h2q3wpRes x source) x.n (oracleUnitSide x.p) i =
      (((h2q3wPos x hp source hn i).2 : ℕ) : ℤ) := by
  have e : i%(x.n*x.n) = i/x.n%x.n*x.n+i%x.n := by
    rw [Nat.mod_mul]; ring
  rw [h2q3wpos_val x hp source hn i,e]
  exact ⟨rfl,rfl⟩

set_option maxHeartbeats 16000000 in
theorem h2q3wp_stage (ps : PlanStage) : Nonempty (H2QStage (H2Q3DRed ps) (H2Q3WPos ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wpLib
    entry := 0
    K := 60000*Cenv+200
    N := Nenv
    g := fun pars => 60000*l2LayEnv 2 pars+200
    need := h2q3wpNeed
    need_poly := h2q3wpNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hPd,hClog⟩ := h2q3wpLib_get hInst
  have hPre' := hPre
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr3,⟨fr0,stop,hPI⟩,hRedAt⟩ := hPre
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hsn : x.s ≤ x.n := hIn.pre.2.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wpNeed] at this; omega
  have hfrsp : fr ≤ lim.space := by
    have := h2Q_polyBound_ge 24 5 pars; omega
  have hlen : 0 < x.len := by
    show 0 < (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (Nat.mul_pos hn hn)
  have hlen3 := h2q3wr_len_le hn hs
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wr_get_le pars 0
  have hPB : 2*x.len+4 ≤ polyBound 24 5 pars := by
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q at hQ
    have q5 : x.n^3 ≤ Q^5 := (Nat.pow_le_pow_left (by omega) 3).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
    have q0 : 1 ≤ x.n^3 := Nat.one_le_pow _ _ hn
    omega
  have hsp3 : fr+x.len+x.len+4 ≤ lim.space := by omega
  have h100 : (100 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    calc (100 : ℤ) ≤ 2^132 := by norm_num
      _ ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*x.n)) _
  -- the input record
  have m1 : mem (r+1) = ctx := by simpa using hSegR 1 (by simp)
  have m2 : mem (r+2) = red := by simpa using hSegR 2 (by simp)
  have l1 : ((r+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have l2 : ((r+2 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 2 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c0 : mem ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  -- the reduced table
  obtain ⟨hR1,hR2,hR3⟩ := hRedAt
  obtain ⟨hs1,hs2,hs3,hs4⟩ := oracleUnitSide_bounds hp
  have hRd : ∀ t < x.n*x.n, mem (red+t) = ((h2q3wpRes x source t : ℕ) : ℤ) ∧
      ((red+t : ℕ) : ℤ) ∈ live ∧ red+t < fr ∧ h2q3wpRes x source t <
        oracleUnitSide x.p*oracleUnitSide x.p := by
    intro t ht
    have hi : t/x.n < x.n := (Nat.div_lt_iff_lt_mul hn).2 ht
    have hj : t%x.n < x.n := Nat.mod_lt _ hn
    have h := hR3 0 ⟨t/x.n,hi⟩ ⟨t%x.n,hj⟩
    simp only [Fin.val_zero,zero_mul,Nat.zero_add] at h
    have hm : h2Q3Mat x 0 = x.ab := rfl
    have e : x.ab+t/x.n*x.n+t%x.n = x.ab+t := by have := Nat.div_add_mod' t x.n; omega
    have e' : red+0+t/x.n*x.n+t%x.n = red+t := by have := Nat.div_add_mod' t x.n; omega
    rw [hm,e,e'] at h
    have hnn0 : 0 ≤ source (x.ab+t) % (x.p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
    have hlt : source (x.ab+t) % (x.p : ℤ) < x.p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
    have hres : ((h2q3wpRes x source t : ℕ) : ℤ) = source (x.ab+t) % (x.p : ℤ) :=
      Int.toNat_of_nonneg hnn0
    refine ⟨by rw [hres]; exact h,?_,by omega,?_⟩
    · have h1 : (t : ℤ) < x.n*x.n := by exact_mod_cast ht
      have h2 : (0 : ℤ) ≤ x.n*x.n := by positivity
      have := hR2 (t : ℤ) (by positivity) (by push_cast; linarith)
      push_cast; simpa using this
    · have : ((h2q3wpRes x source t : ℕ) : ℤ) < x.p := by rw [hres]; exact hlt
      have : h2q3wpRes x source t < x.p := by exact_mod_cast this
      omega
  have hxlen : x.len = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
  have hpn : x.p ≤ 2*x.n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hsp2
  have hp2a : Nat.clog 4 x.p < oracleUnitSide x.p := by
    show Nat.clog 4 x.p < 2^Nat.clog 4 x.p; exact Nat.lt_two_pow_self
  set side := oracleUnitSide x.p with hside
  set a := Nat.clog 4 x.p with ha
  have hB : ((2*(side*side)+2*(side*x.n)+x.n*x.n+a : ℕ) : ℤ) ≤ lim.word := by
    have hss : side*side ≤ 8*x.n := by omega
    have hsd : side ≤ 8*x.n := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hss
    have hE : 2*(side*side)+2*(side*x.n)+x.n*x.n+a ≤ 41*(x.n*x.n) := by
      have h1 : side*x.n ≤ 8*x.n*x.n := Nat.mul_le_mul_right _ hsd
      have h2 : x.n ≤ x.n*x.n := Nat.le_mul_self _
      linarith only [hss,hsd,h1,h2,hp2a]
    have hP : (2*x.n)^132 = (2*x.n)^2*(2*x.n)^130 := by rw [← pow_add]
    have h130 : 2^130 ≤ (2*x.n)^130 := Nat.pow_le_pow_left (by omega) _
    have h41 : 41 ≤ (2*x.n)^130 := le_trans (by norm_num) h130
    have hF : 41*(x.n*x.n) ≤ (2*x.n)^132 := by
      rw [hP]
      have h4 : (2*x.n)^2 = 4*(x.n*x.n) := by ring
      calc 41*(x.n*x.n) ≤ (2*x.n)^130*(x.n*x.n) := Nat.mul_le_mul_right _ h41
        _ ≤ (2*x.n)^130*((2*x.n)^2) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := mul_comm _ _
    have : ((2*(side*side)+2*(side*x.n)+x.n*x.n+a : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      exact_mod_cast hE.trans hF
    push_cast at this
    exact this.trans hWord
  have hnn : 3*(x.n*x.n) ≤ fr := by omega
  have hRun := h2q3wp_run (b := b) (Rr := r) (fr := fr) (ctx := ctx) (red := red) (n := x.n)
    (s := x.s) (p := x.p) (a := a) (p2 := side) (mem0 := mem) (live := live)
    (Rd := h2q3wpRes x source) hPd hClog hD hsw h100 hs hn hsn rfl rfl hB m1 m2 c0 c5 c6 l1 l2
    (lc 0 (by norm_num)) (lc 5 (by norm_num)) (lc 6 (by norm_num)) (by omega) (by omega) hnn hsp3 hRd
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,ofill⟩ := hRun
  rw [← hxlen] at o0 oseg ospan ofill ht
  have hTm := h2q3wp_time_le (hp := hp) hn hs hFit
  refine ⟨_,by simpa using hE,σ',t,live',fr+x.len+x.len,fr+x.len+x.len+4,?_,hExec,o0,by omega,by omega,
    by simp only [h2q3wpNeed]; omega,by simpa using oseg 0 (by simp),
    by simpa using ospan 0 le_rfl (by norm_num),okeep,?_⟩
  · -- the clock
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 60000*l2LayEnv 2 pars := by rw [hEq]; exact ht.trans hTm
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 60000*l2LayEnv 2 pars ≤ (60000*Cenv+200)*(h2Env pars+1) := by
        have := Nat.mul_le_mul_left 60000 hb
        linarith only [this, Nat.zero_le (h2Env pars+1)]
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · -- the postcondition
    have hK : ∀ z < fr, σ'.mem z = mem z := okeep
    refine ⟨r,fr,fr+x.len,⟨fr,oseg,fun i h0 h1 => ospan i h0 (by simpa using h1),by omega,by simp,
      hPre'.frame hK osub⟩,⟨by omega,fun i h0 h1 => ?_,fun i hi => ?_⟩,
      ⟨by omega,fun i h0 h1 => ?_,fun i hi => ?_⟩⟩
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have := (ofill j (by exact_mod_cast h1)).2.1; push_cast at this ⊢; exact this
    · exact ((ofill i hi).1).trans (h2q3wp_val x hp source hn i).1
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      have := (ofill j (by exact_mod_cast h1)).2.2.2; push_cast at this ⊢; exact this
    · exact ((ofill i hi).2.2.1).trans (h2q3wp_val x hp source hn i).2

/-- `frontierH2Q3W_pos`, proved. -/
theorem frontierH2Q3W_pos_done : stub_pi% @frontierH2Q3W_pos.stmt := h2q3wp_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: the prelude of the body (loads, `partB`, powers)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run1

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wd_pre_iends {σ : State} {r0 : Set ℤ} {r Mi T rkL rkR cat : ℕ} (h1 : σ.loc 1 = r)
    (h6 : σ.loc 6 = Mi) (h7 : σ.loc 7 = T) (hle : Mi ≤ T) (m7 : σ.mem (r+7) = rkL)
    (m8 : σ.mem (r+8) = rkR) (m5 : σ.mem (r+5) = cat) (l5 : ((r+5 : ℕ) : ℤ) ∈ r0)
    (l7 : ((r+7 : ℕ) : ℤ) ∈ r0) (l8 : ((r+8 : ℕ) : ℤ) ∈ r0) (hsp : r+8 < lim.space)
    (hTs : T ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wdPre σ r0 80 fun σ' r' =>
      σ'.loc 15 = rkL ∧ σ'.loc 16 = rkR ∧ σ'.loc 17 = cat ∧ σ'.loc 18 = 1 ∧ σ'.loc 20 = 1 ∧
      σ'.loc 21 = ((T-Mi : ℕ) : ℤ) ∧
      (∀ y, y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 20 → y ≠ 21 → σ'.loc y = σ.loc y) ∧
      σ'.mem = σ.mem ∧ r' = r0 := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wdPre
  refine IEnds.setI (z := (rkL : ℤ)) (IPR.load (IPR.addN (IPR.var h1) (IPR.const (hw 7 (by omega)))
    (hw _ (by omega))) (by omega) m7 l7) (by dcost) fun σ1 a15 f1 e1 => ?_
  refine IEnds.setI (z := (rkR : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f1 1 (by omega),h1]))
    (IPR.const (hw 8 (by omega))) (hw _ (by omega))) (by omega) (by rw [e1,m8]) l8)
    (by dcost) fun σ2 a16 f2 e2 => ?_
  refine IEnds.setI (z := (cat : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f2 1 (by omega),f1 1 (by omega),h1]))
    (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (by omega) (by rw [e2,e1,m5]) l5)
    (by dcost) fun σ3 a17 f3 e3 => ?_
  refine IEnds.setI (z := 1) (IPR.const (n := 1) (by omega)) (by dcost) fun σ4 a18 f4 e4 => ?_
  refine IEnds.setI (z := 1) (IPR.const (n := 1) (by omega)) (by dcost) fun σ5 a20 f5 e5 => ?_
  refine IEnds.setLP (z := ((T-Mi : ℕ) : ℤ)) (IPR.subN (IPR.var (by rw [f5 7 (by omega),f4 7 (by omega),
    f3 7 (by omega),f2 7 (by omega),f1 7 (by omega),h7])) (IPR.var (by rw [f5 6 (by omega),f4 6 (by omega),
    f3 6 (by omega),f2 6 (by omega),f1 6 (by omega),h6])) hle (hw _ (by omega)))
    (by dcost) fun σ6 a21 f6 e6 => ?_
  refine ⟨?_,?_,?_,?_,?_,a21,fun y h15 h16 h17 h18 h20 h21 => ?_,?_,rfl⟩
  · rw [f6 15 (by omega),f5 15 (by omega),f4 15 (by omega),f3 15 (by omega),f2 15 (by omega),a15]
  · rw [f6 16 (by omega),f5 16 (by omega),f4 16 (by omega),f3 16 (by omega),a16]
  · rw [f6 17 (by omega),f5 17 (by omega),f4 17 (by omega),a17]
  · rw [f6 18 (by omega),f5 18 (by omega),a18]
  · rw [f6 20 (by omega),a20]
  · rw [f6 y h21,f5 y h20,f4 y h18,f3 y h17,f2 y h16,f1 y h15]
  · rw [e6,e5,e4,e3,e2,e1]

theorem h2q3wd_mid_iends {σ : State} {r0 : Set ℤ} {fr T len : ℕ} (h2 : σ.loc 2 = fr)
    (h7 : σ.loc 7 = T) (h11 : σ.loc 11 = len) (hN : len*(2*T+1) ≤ lim.space) (hT2 : 2*T+1 ≤ lim.space)
    (hfr : fr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wdMid σ r0 60 fun σ' r' =>
      σ'.loc 22 = ((len*(2*T+1) : ℕ) : ℤ) ∧ σ'.loc 23 = fr ∧
      (∀ y, y ≠ 22 → y ≠ 23 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r0 := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wdMid
  refine IEnds.setI (z := ((len*(2*T+1) : ℕ) : ℤ)) (IPR.eq (IPR.mulN (IPR.var h11)
    (IPR.addN (IPR.mulN (IPR.var h7) (IPR.const (n := 2) (by omega)) (hw _ (by omega)))
      (IPR.const (n := 1) (by omega)) (hw _ (by omega))) (hw _ (by rw [Nat.mul_comm T 2]; exact hN))) (by push_cast; ring))
    (by dcost) fun σ1 a22 f1 e1 => ?_
  refine IEnds.setLP (z := (fr : ℤ)) (IPR.var (by rw [f1 2 (by omega),h2])) (by dcost)
    fun σ2 a23 f2 e2 => ?_
  refine ⟨?_,a23,fun y h22 h23 => ?_,by rw [e2,e1],rfl⟩
  · rw [f2 22 (by omega),a22]
  · rw [f2 y h23,f1 y h22]

set_option maxHeartbeats 8000000 in
theorem h2q3wd_run1_iends {pClog pCeil : ℕ} (hClog : P[pClog]? = some pcClog4Body)
    (hCeil : P[pCeil]? = some pcCeilBody) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d < lim.depth) {b r fr r₁ ctx cat rkL rkR : ℕ}
    {mem0 : ℕ → ℤ} {live : Set ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (m1 : mem0 (r+1) = r₁) (m4 : mem0 (r+4) = (pcB x hp : ℤ)) (m5 : mem0 (r+5) = cat)
    (m7 : mem0 (r+7) = rkL) (m8 : mem0 (r+8) = rkR) (n1 : mem0 (r₁+1) = ctx)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (l7 : ((r+7 : ℕ) : ℤ) ∈ live) (l8 : ((r+8 : ℕ) : ℤ) ∈ live) (k1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (k0 : ((ctx : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (hsp : ctx+6 < lim.space) (hsp1 : r+8 < lim.space) (hsp2 : r₁+1 < lim.space)
    (hW : ((2*(4^outer x hp*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word)
    (hN : x.len*(2*pcW x hp+1) ≤ lim.space) (hlen : 0 < x.len) (hfr : fr ≤ lim.space)
    {rest : Stmt} {Q : State → Set ℤ → Prop} {T : ℕ}
    (hT : 60*pcW x hp+50*x.n+20*outer x hp+400 ≤ T)
    (hQ : ∀ (σ' : State) (r' : Set ℤ),
      H2Q3WDRegs σ'.loc r fr (mid x hp) (pcW x hp) x.len (x.len*(2*pcW x hp+1)) (outer x hp)
        (2^outer x hp) (4^outer x hp) rkL rkR cat 0 → σ'.mem = mem0 → live ⊆ r' →
      IEnds lim P d rest σ' r' (T-(60*pcW x hp+50*x.n+20*outer x hp+400)) Q) :
    IEnds lim P d (h2q3wdA ;; h2q3wcB pClog pCeil ;; h2q3wdPre ;; Stmt.for 19 (v 21) h2q3wdPow ;;
        h2q3wdMid ;; rest) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live T Q := by
  have h100 : (100 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    calc (100 : ℤ) ≤ 2^132 := by norm_num
      _ ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*x.n)) _
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hMT : mid x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hT2 : 2*pcW x hp+1 ≤ lim.space :=
    le_trans (Nat.le_mul_of_pos_left _ hlen) hN
  have hTs : pcW x hp ≤ lim.space := by omega
  have h4le : 4^outer x hp ≤ 2*(4^outer x hp*2^pcW x hp) := by
    have := Nat.le_mul_of_pos_right (4^outer x hp) (Nat.two_pow_pos (pcW x hp)); omega
  have hkW : (outer x hp : ℤ) ≤ lim.word := by
    refine le_trans (by exact_mod_cast (by
      have := Nat.lt_two_pow_self (n := outer x hp)
      have h4 : 2^outer x hp ≤ 4^outer x hp := Nat.pow_le_pow_left (by norm_num) _
      omega : outer x hp ≤ 2*(4^outer x hp*2^pcW x hp))) hW
  have hw4 : ((4^outer x hp : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h4le) hW
  set σ0 : State := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ with hσ0
  have l1' : σ0.loc 1 = r := by simp [hσ0,frame]
  refine IEnds.thenI 40 (σ := σ0) (Q₁ := fun σ' r' => σ'.loc 4 = ctx ∧ σ'.loc 5 = r ∧ σ'.loc 1 = r ∧
      σ'.loc 2 = fr ∧ σ'.mem = mem0 ∧ r' = live) ?_ (by omega) fun σA rA ⟨a4,a5,a1,a2,am,rfl⟩ => ?_
  · unfold h2q3wdA
    refine IEnds.setI (z := (r₁ : ℤ)) (IPR.load (IPR.addN (IPR.var l1') (IPR.const (hw 1 (by omega)))
      (hw _ (by omega))) (by omega) m1 l1) (by dcost) fun σ1 a3 f1 e1 => ?_
    refine IEnds.setI (z := (ctx : ℤ)) (IPR.load (IPR.addN (IPR.var a3) (IPR.const (hw 1 (by omega)))
      (hw _ (by omega))) (by omega) (by rw [e1]; exact n1) k1) (by dcost) fun σ2 a4 f2 e2 => ?_
    refine IEnds.setLP (z := (r : ℤ)) (IPR.var (by rw [f2 1 (by omega),f1 1 (by omega),l1']))
      (by dcost) fun σ3 a5 f3 e3 => ?_
    refine ⟨by rw [f3 4 (by omega),a4],a5,by rw [f3 1 (by omega),f2 1 (by omega),f1 1 (by omega),l1'],
      ?_,by rw [e3,e2,e1],rfl⟩
    rw [f3 2 (by omega),f2 2 (by omega),f1 2 (by omega)]; simp [hσ0,frame]
  refine IEnds.thenI (60*pcW x hp+50*x.n+200) (h2q3wc_partB_iends hClog hCeil hn hs hFit hWord hD
    (σ := σA) (ctx := ctx) (rec := r) a4 a5 (by rw [am]; exact c0) (by rw [am]; exact c5)
    (by rw [am]; exact c6) (by rw [am]; exact m4) k0 k5 k6 l4 (by omega) (by omega) hsw)
    (by omega) fun σB rB ⟨b6,b7,b10,b11,bo,bm,brr⟩ => ?_
  have h1 : σB.loc 1 = r := by rw [bo 1 (by norm_num),a1]
  have h2 : σB.loc 2 = fr := by rw [bo 2 (by norm_num),a2]
  refine IEnds.thenI 80 (h2q3wd_pre_iends (σ := σB) (r0 := rB) (r := r) (Mi := mid x hp) (T := pcW x hp) (rkL := rkL) (rkR := rkR) (cat := cat) h1 b6 b7 hMT
    (by rw [bm,am]; exact m7) (by rw [bm,am]; exact m8) (by rw [bm,am]; exact m5) (brr l5) (brr l7)
    (brr l8) hsp1 hTs hsw h100) (by omega) fun σC rC ⟨c15,c16,c17,c18,c20,c21,co,cm,rfl⟩ => ?_
  have c21' : σC.loc 21 = (outer x hp : ℤ) := by rw [c21,hOut]
  refine IEnds.thenI (20*outer x hp+20) (h2q3wd_pow_iends (σ := σC) c18 c20 c21' hw4 hkW h100)
    (by omega) fun σD rD ⟨d18,d20,do_,dm,rfl⟩ => ?_
  refine IEnds.thenI 60 (h2q3wd_mid_iends (σ := σD) (fr := fr) (T := pcW x hp) (len := x.len)
    (by rw [do_ 2 (by omega) (by omega) (by omega),co 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h2])
    (by rw [do_ 7 (by omega) (by omega) (by omega),co 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),b7])
    (by rw [do_ 11 (by omega) (by omega) (by omega),co 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),b11])
    hN hT2 hfr hsw h100) (by omega) fun σE rE ⟨e22,e23,eo,em,rfl⟩ => ?_
  have key : ∀ y, y ≠ 22 → y ≠ 23 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 15 → y ≠ 16 → y ≠ 17 → y ≠ 21 →
      σE.loc y = σB.loc y := fun y h1' h2' h3 h4 h5 h6 h7 h8 h9 => by
    rw [eo y h1' h2',do_ y h3 h4 h5,co y h6 h7 h8 h3 h5 h9]
  refine (hQ σE rE ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ (by rw [em,dm,cm,bm,am]) brr).mono
    (by omega) (fun _ _ h => h)
  · rw [key 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h1]
  · rw [key 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h2]
  · rw [key 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),b6]
  · rw [key 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),b7]
  · rw [key 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),b11]
  · rw [eo 15 (by omega) (by omega),do_ 15 (by omega) (by omega) (by omega),c15]
  · rw [eo 16 (by omega) (by omega),do_ 16 (by omega) (by omega) (by omega),c16]
  · rw [eo 17 (by omega) (by omega),do_ 17 (by omega) (by omega) (by omega),c17]
  · rw [eo 18 (by omega) (by omega),d18]
  · rw [eo 20 (by omega) (by omega),d20]
  · rw [eo 21 (by omega) (by omega),do_ 21 (by omega) (by omega) (by omega),c21']
  · exact e22
  · rw [e23]; simp

end Run1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: the record stores and the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run2

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3wd_stores_iends {σ : State} {r0 : Set ℤ} {R Rr fr r₁ Mi kk : ℕ} (h23 : σ.loc 23 = R)
    (h1 : σ.loc 1 = Rr) (h2 : σ.loc 2 = fr) (h6 : σ.loc 6 = Mi) (h21 : σ.loc 21 = kk)
    (m1 : σ.mem (Rr+1) = r₁) (l1 : ((Rr+1 : ℕ) : ℤ) ∈ r0) (hRr : Rr+1 < R)
    (hsp : R+6 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wdStores σ r0 100 fun σ' r' =>
      σ'.loc 0 = R ∧ (∀ y < R, σ'.mem y = σ.mem y) ∧
      Seg σ'.mem R [((R+6 : ℕ) : ℤ),(r₁ : ℤ),(Rr : ℤ),(fr : ℤ),(Mi : ℤ),(kk : ℤ)] ∧
      oracleLightDenseSpan r' R 6 ∧ r0 ⊆ r' := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wdStores
  refine IEnds.storeI (b := R) (z := ((R+6 : ℕ) : ℤ)) (IPR.var h23) (IPR.addN (IPR.var h23)
    (IPR.const (hw 6 (by omega))) (hw _ (by omega))) (by omega) (by dcost) fun σ1 l1' mb1 mo1 => ?_
  have hl1 : ∀ y, σ1.loc y = σ.loc y := fun y => by rw [l1']
  refine IEnds.storeI (b := R+1) (z := (r₁ : ℤ)) (IPR.addN (IPR.var (by rw [hl1,h23]))
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (IPR.load (IPR.addN (IPR.var (by rw [hl1,h1]))
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (by omega) (by rw [mo1 _ (by omega),m1]) (Set.mem_insert_of_mem _ l1))
    (by omega) (by dcost) fun σ2 l2 mb2 mo2 => ?_
  have hl2 : ∀ y, σ2.loc y = σ.loc y := fun y => by rw [l2,hl1]
  refine IEnds.storeI (b := R+2) (z := (Rr : ℤ)) (IPR.addN (IPR.var (by rw [hl2,h23]))
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl2,h1]))
    (by omega) (by dcost) fun σ3 l3 mb3 mo3 => ?_
  have hl3 : ∀ y, σ3.loc y = σ.loc y := fun y => by rw [l3,hl2]
  refine IEnds.storeI (b := R+3) (z := (fr : ℤ)) (IPR.addN (IPR.var (by rw [hl3,h23]))
    (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl3,h2]))
    (by omega) (by dcost) fun σ4 l4 mb4 mo4 => ?_
  have hl4 : ∀ y, σ4.loc y = σ.loc y := fun y => by rw [l4,hl3]
  refine IEnds.storeI (b := R+4) (z := (Mi : ℤ)) (IPR.addN (IPR.var (by rw [hl4,h23]))
    (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl4,h6]))
    (by omega) (by dcost) fun σ5 l5 mb5 mo5 => ?_
  have hl5 : ∀ y, σ5.loc y = σ.loc y := fun y => by rw [l5,hl4]
  refine IEnds.storeI (b := R+5) (z := (kk : ℤ)) (IPR.addN (IPR.var (by rw [hl5,h23]))
    (IPR.const (hw 5 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl5,h21]))
    (by omega) (by dcost) fun σ6 l6 mb6 mo6 => ?_
  have hl6 : ∀ y, σ6.loc y = σ.loc y := fun y => by rw [l6,hl5]
  refine IEnds.setLP (z := (R : ℤ)) (IPR.var (by rw [hl6,h23])) (by dcost) fun σ7 a0 f7 e7 => ?_
  refine ⟨a0,fun y hy => ?_,fun i hi => ?_,fun i h0 h1' => ?_,fun z hz => ?_⟩
  · rw [e7,mo6 y (by omega),mo5 y (by omega),mo4 y (by omega),mo3 y (by omega),mo2 y (by omega),
      mo1 y (by omega)]
  · have : i < 6 := by simpa using hi
    interval_cases i
    · show σ7.mem R = _
      rw [e7,mo6 _ (by omega),mo5 _ (by omega),mo4 _ (by omega),mo3 _ (by omega),mo2 _ (by omega),mb1]; rfl
    · rw [e7,mo6 _ (by omega),mo5 _ (by omega),mo4 _ (by omega),mo3 _ (by omega),mb2]; rfl
    · rw [e7,mo6 _ (by omega),mo5 _ (by omega),mo4 _ (by omega),mb3]; rfl
    · rw [e7,mo6 _ (by omega),mo5 _ (by omega),mb4]; rfl
    · rw [e7,mo6 _ (by omega),mb5]; rfl
    · rw [e7,mb6]; rfl
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 6 := by exact_mod_cast h1'
    simp only [Set.mem_insert_iff]
    push_cast
    interval_cases j <;> simp <;> omega
  · simp only [Set.mem_insert_iff]; tauto

/-- The time of the body. -/
def h2q3wdTime (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (60*pcW x hp+50*x.n+20*outer x hp+400)+
    (x.len*(2*pcW x hp+1)*(2*(40*(pcW x hp+1)+40*(outer x hp+1)+200)+20+8)+6)+100

set_option maxHeartbeats 16000000 in
theorem h2q3wd_run {pDiv pClog pCeil : ℕ} (hPd : P[pDiv]? = some h2q3sDivBody)
    (hClog : P[pClog]? = some pcClog4Body) (hCeil : P[pCeil]? = some pcCeilBody)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d < lim.depth) {b r fr r₁ ctx cat rkL rkR : ℕ}
    {mem0 : ℕ → ℤ} {live : Set ℤ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (m1 : mem0 (r+1) = r₁) (m4 : mem0 (r+4) = (pcB x hp : ℤ)) (m5 : mem0 (r+5) = cat)
    (m7 : mem0 (r+7) = rkL) (m8 : mem0 (r+8) = rkR) (n1 : mem0 (r₁+1) = ctx)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (l7 : ((r+7 : ℕ) : ℤ) ∈ live) (l8 : ((r+8 : ℕ) : ℤ) ∈ live) (k1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (k0 : ((ctx : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (hsp : ctx+6 < lim.space) (hsp1 : r+8 < lim.space) (hsp2 : r₁+1 < lim.space)
    (hW : ((2*(4^outer x hp*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word)
    (hlen : 0 < x.len) (hrfr : r+9 ≤ fr) (hr₁ : r₁+1 < fr)
    (hsp3 : fr+6*(x.len*(2*pcW x hp+1))+6 ≤ lim.space)
    {RL RR : ℕ → ℕ} {Cf : ℕ → ℤ}
    (hRL : ∀ q < x.len*(2*pcW x hp+1), mem0 (rkL+q) = RL q ∧ ((rkL+q : ℕ) : ℤ) ∈ live ∧
      rkL+q < fr ∧ RL q < pcB x hp*4^outer x hp)
    (hRR : ∀ q < x.len*(2*pcW x hp+1), mem0 (rkR+q) = RR q ∧ ((rkR+q : ℕ) : ℤ) ∈ live ∧
      rkR+q < fr ∧ RR q < pcB x hp*4^outer x hp)
    (hcat : ∀ b < pcB x hp, mem0 (cat+b) = Cf b ∧ ((cat+b : ℕ) : ℤ) ∈ live ∧ cat+b < fr)
    (hB : pcB x hp ≤ 2^pcW x hp) :
    IEnds lim P d (h2q3wdBody pDiv pClog pCeil) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live
      (h2q3wdTime x hp) fun σ' r' =>
      σ'.loc 0 = ((fr+6*(x.len*(2*pcW x hp+1)) : ℕ) : ℤ) ∧ (∀ z < fr, σ'.mem z = mem0 z) ∧
      Seg σ'.mem (fr+6*(x.len*(2*pcW x hp+1)))
        [((fr+6*(x.len*(2*pcW x hp+1))+6 : ℕ) : ℤ),(r₁ : ℤ),(r : ℤ),(fr : ℤ),(mid x hp : ℤ),
          (outer x hp : ℤ)] ∧
      oracleLightDenseSpan r' (fr+6*(x.len*(2*pcW x hp+1))) 6 ∧ live ⊆ r' ∧
      ∀ c < 6*(x.len*(2*pcW x hp+1)), σ'.mem (fr+c) =
        h2q3wdVal RL RR Cf (4^outer x hp) (2^outer x hp) c ∧ ((fr+c : ℕ) : ℤ) ∈ r' := by
  have h100 : (100 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    calc (100 : ℤ) ≤ 2^132 := by norm_num
      _ ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*x.n)) _
  have hS : Std lim := ⟨hsw,h100⟩
  have hp4 : 4^outer x hp = 2^outer x hp*2^outer x hp := by
    rw [← mul_pow]; norm_num
  unfold h2q3wdBody
  refine h2q3wd_run1_iends hClog hCeil hn hs hFit hWord hD hsw m1 m4 m5 m7 m8 n1 c0 c5 c6 l1 l4 l5 l7
    l8 k1 k0 k5 k6 hsp hsp1 hsp2 hW (by omega) hlen (by omega) (rest := _) (Q := _)
    (T := h2q3wdTime x hp) (by unfold h2q3wdTime; omega) fun σ1 r1 hR hm hsub => ?_
  have hI0 : H2Q3WDInv mem0 live r fr (mid x hp) (pcW x hp) x.len (x.len*(2*pcW x hp+1)) (outer x hp)
      (2^outer x hp) (4^outer x hp) rkL rkR cat (h2q3wdVal RL RR Cf (4^outer x hp) (2^outer x hp)) 0
      σ1 r1 := ⟨hR,hsub,fun y hy => by rw [hm],fun c hc => by omega⟩
  refine IEnds.thenI (x.len*(2*pcW x hp+1)*(2*(40*(pcW x hp+1)+40*(outer x hp+1)+200)+20+8)+6)
    (h2q3wd_loop_iends hPd hD hS hp4 rfl (Nat.two_pow_pos _) hRL hRR hcat hB hsp3 hsw hW hI0) (by unfold h2q3wdTime; omega) fun σ2 r2 hI2 => ?_
  obtain ⟨hR2,hlive2,hlow2,hdone2⟩ := hI2
  refine (h2q3wd_stores_iends (σ := σ2) (Rr := r) (fr := fr) (r₁ := r₁) (Mi := mid x hp)
    (kk := outer x hp) (R := fr+6*(x.len*(2*pcW x hp+1))) hR2.r23 hR2.r1 hR2.r2 hR2.r6 hR2.r21
    (by rw [hlow2 _ (by omega)]; exact m1) (hlive2 l1) (by omega) (by omega) hsw
    h100).mono (by unfold h2q3wdTime; omega) ?_
  rintro σ' r' ⟨o0,okeep,oseg,ospan,osub⟩
  refine ⟨o0,fun z hz => by rw [okeep z (by omega),hlow2 z hz],oseg,ospan,hlive2.trans osub,
    fun c hc => ⟨?_,osub (hdone2 c hc).2⟩⟩
  rw [okeep _ (by omega)]; exact (hdone2 c hc).1

end Run2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, dec: the stage `frontierH2Q3WW_dec`

`frontierH2Q3WW_dec_done : type_of% @frontierH2Q3WW_dec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wdNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 24 5 pars, depth := 1 }

theorem h2q3wdNeed_poly : PolyNeedN h2q3wdNeed := by
  refine ⟨24,5,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 24 5 pars
  show 1 ≤ _; omega

/-- The time bound. -/
theorem h2q3wd_time_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    h2q3wdTime x hp ≤ 60000*((x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp))) := by
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hc := lowChannelCount_pos (mid x hp)
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hMT : mid x hp ≤ pcW x hp := by simp only [pcW]; omega
  have hlen3 := h2q3wr_len_le hn hs
  have hlenn : x.n ≤ x.len := by
    show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    have h1 : 1 ≤ (x.n+x.s-1)/x.s := by
      rw [Nat.le_div_iff_mul_le (by omega)]; omega
    calc x.n ≤ 1*(x.n*x.n) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  unfold h2q3wdTime
  set L := Nat.log 2 x.n+mid x hp+1 with hL
  set c := lowChannelCount (mid x hp) with hcd
  set T := pcW x hp with hT
  set kk := outer x hp with hkk
  set len := x.len with hlen
  set Mi := mid x hp with hMi
  have hT11 : T ≤ 11*Mi := by simp only [hT,pcW]; omega
  have hkT : kk ≤ T := by omega
  have hML : Mi+1 ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLc : L ≤ L^2*c := by
    rw [sq]; calc L = L*1*1 := by ring
      _ ≤ L*L*c := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) hc
  set Y := L^2*c with hY
  have hper : 2*(40*(T+1)+40*(kk+1)+200)+20+8 ≤ 2400*L := by omega
  have hN : 2*T+1 ≤ 22*L := by omega
  have h1 : len*(2*T+1)*(2*(40*(T+1)+40*(kk+1)+200)+20+8) ≤ len*(22*L)*(2400*L) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hN) hper
  have h2 : len*(22*L)*(2400*L) = 52800*len*(L*L) := by ring
  have h3 : L*L ≤ Y := by
    rw [hY, sq]; calc L*L = L*L*1 := by ring
      _ ≤ L*L*c := Nat.mul_le_mul_left _ hc
  have h4 : len*(L*L) ≤ len*Y := Nat.mul_le_mul_left _ h3
  have h5 : 60*T+50*x.n+20*kk ≤ 880*L+50*len := by omega
  have h6 : L ≤ Y := hLc
  have h7 : len*Y ≤ (len+1)*Y := Nat.mul_le_mul_right _ (by omega)
  have h8 : Y ≤ (len+1)*Y := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

/-- The decoded value, as the stage's table. -/
theorem h2q3wd_val_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (c : ℕ) (hc : c < 6*(x.len*(2*pcW x hp+1))) :
    h2q3wdVal (fun q => if h : q < x.len*runs x hp then h2q3wRankL x hp source hn ⟨q,h⟩ else 0)
      (fun q => if h : q < x.len*runs x hp then h2q3wRankR x hp source hn ⟨q,h⟩ else 0)
      (fun b => ((((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map
        selectorPhysicalGoodMask).sort.getD b 0 : ℕ) : ℤ)) (4^outer x hp) (2^outer x hp) c =
      (h2q3wDecVal x hp source hn c : ℤ) := by
  have hr : x.len*runs x hp = x.len*(2*pcW x hp+1) := by
    show _ = _; simp only [pcW, runs]
  have hq : c/6 < x.len*runs x hp := by rw [hr]; omega
  have h4 : (4 : ℕ)^outer x hp = 4^outer x hp := rfl
  have hk : 4^outer x hp = 2^outer x hp*2^outer x hp := by rw [← mul_pow]; norm_num
  simp only [h2q3wdVal, h2q3wDecVal, hq, dite_true]
  have : c%6 = 0 ∨ c%6 = 1 ∨ c%6 = 2 ∨ c%6 = 3 ∨ c%6 = 4 ∨ c%6 = 5 := by omega
  rcases this with h|h|h|h|h|h <;> simp [h, h2q3wMaskOf]

set_option maxHeartbeats 16000000 in
theorem h2q3wd_stage (ps : PlanStage) : Nonempty (H2QStage (H2Q3WCat ps) (H2Q3WDec ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 2
  refine ⟨{
    lib := h2q3wdLib
    entry := 0
    K := 60000*Cenv+200
    N := Nenv
    g := fun pars => 60000*l2LayEnv 2 pars+200
    need := h2q3wdNeed
    need_poly := h2q3wdNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hPd,hClog,hCeil⟩ := h2q3wdLib_get hInst
  have hCat := hPre
  obtain ⟨r₁,pl,pr,nG,cat,mat,rkL,rkR,hHead,hnG,hTc,hMat,hMatL,hMatB,hL,hR,hPlT,hPrT⟩ := hPre
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨-,-,hcap,-⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hrfr' : r+9 ≤ fr := by simpa using hrfr
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 24 5 pars ≤ lim.space := hOk.cells
  have hD : d < lim.depth := by have := hOk.depth; simp only [h2q3wdNeed] at this; omega
  have hfrsp : fr ≤ lim.space := by
    have := h2Q_polyBound_ge 24 5 pars; omega
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hmp : mid x hp+outer x hp = pcW x hp := by simp only [pcW] <;> omega
  have hruns : runs x hp = 2*pcW x hp+1 := by simp only [runs] <;> omega
  have hlen : 0 < x.len := by
    show 0 < (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (Nat.mul_pos hn hn)
  have hlen3 := h2q3wr_len_le hn hs
  have hX : 2^pcW x hp ≤ 65536*x.n^2 := h2W
  have hrunsX : 2*pcW x hp+1 ≤ 131073*x.n^2 := by
    have : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    have : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    omega
  have hNle : x.len*(2*pcW x hp+1) ≤ 131073*x.n^5 := by
    calc x.len*(2*pcW x hp+1) ≤ x.n^3*(131073*x.n^2) := Nat.mul_le_mul hlen3 hrunsX
      _ = 131073*x.n^5 := by ring
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wr_get_le pars 0
  have hPB : 6*(x.len*(2*pcW x hp+1))+6 ≤ polyBound 24 5 pars := by
    unfold polyBound
    generalize (pars.map (·+1)).prod = Q at hQ
    have q5 : x.n^5 ≤ Q^5 := Nat.pow_le_pow_left (by omega) 5
    have q0 : 1 ≤ x.n^5 := Nat.one_le_pow _ _ hn
    omega
  have hsp3 : fr+6*(x.len*(2*pcW x hp+1))+6 ≤ lim.space := by omega
  -- the input record
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m4 : mem (r+4) = (pcB x hp : ℤ) := by
    have := hSeg 4 (by simp); simp at this; rw [this,hnG]
  have m5 : mem (r+5) = cat := by simpa using hSeg 5 (by simp)
  have m7 : mem (r+7) = rkL := by simpa using hSeg 7 (by simp)
  have m8 : mem (r+8) = rkR := by simpa using hSeg 8 (by simp)
  have hl : ∀ i < 9, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by positivity) (by simp; omega); push_cast; simpa using this
  have n1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c0 : mem ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  -- the tables
  have hW1 : 1 ≤ h2q3wWidth x hp :=
    selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have hRL : ∀ q < x.len*(2*pcW x hp+1), mem (rkL+q) = (((fun q => if h : q < x.len*runs x hp then
        h2q3wRankL x hp source hn ⟨q,h⟩ else 0) q : ℕ) : ℤ) ∧ ((rkL+q : ℕ) : ℤ) ∈ live ∧ rkL+q < fr ∧
      (fun q => if h : q < x.len*runs x hp then h2q3wRankL x hp source hn ⟨q,h⟩ else 0) q <
        pcB x hp*4^outer x hp := by
    intro q hq
    obtain ⟨t1,t2,t3⟩ := hL
    have hq' : q < x.len*(2*pcW x hp+1) := hq
    have hq'' : q < x.len*runs x hp := by rw [hruns]; exact hq
    refine ⟨?_,?_,by omega,?_⟩
    · rw [t3 q hq'']; beta_reduce; rw [dif_pos hq'']; simp only [dif_pos hq'']
    · have := t2 q (by positivity) (by exact_mod_cast hq''); push_cast; simpa using this
    · simp only [dif_pos hq'']
      rw [h2q3wc_rankL_proof]
      exact Nat.mod_lt _ (by omega)
  have hRR : ∀ q < x.len*(2*pcW x hp+1), mem (rkR+q) = (((fun q => if h : q < x.len*runs x hp then
        h2q3wRankR x hp source hn ⟨q,h⟩ else 0) q : ℕ) : ℤ) ∧ ((rkR+q : ℕ) : ℤ) ∈ live ∧ rkR+q < fr ∧
      (fun q => if h : q < x.len*runs x hp then h2q3wRankR x hp source hn ⟨q,h⟩ else 0) q <
        pcB x hp*4^outer x hp := by
    intro q hq
    obtain ⟨t1,t2,t3⟩ := hR
    have hq' : q < x.len*(2*pcW x hp+1) := hq
    have hq'' : q < x.len*runs x hp := by rw [hruns]; exact hq
    refine ⟨?_,?_,by omega,?_⟩
    · rw [t3 q hq'']; beta_reduce; rw [dif_pos hq'']; simp only [dif_pos hq'']
    · have := t2 q (by positivity) (by exact_mod_cast hq''); push_cast; simpa using this
    · simp only [dif_pos hq'']
      rw [h2q3wc_rankR_proof]
      exact Nat.mod_lt _ (by omega)
  have hcat : ∀ b < pcB x hp, mem (cat+b) = (((((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map
      selectorPhysicalGoodMask).sort.getD b 0 : ℕ)) : ℤ) ∧ ((cat+b : ℕ) : ℤ) ∈ live ∧ cat+b < fr := by
    intro b' hb'
    obtain ⟨t1,t2,t3⟩ := hTc
    have hb'' : b' < nG := by rw [hnG]; exact hb'
    refine ⟨t3 b' hb'',?_,by omega⟩
    have := t2 b' (by positivity) (by exact_mod_cast hb''); push_cast; simpa using this
  have hB : pcB x hp ≤ 2^pcW x hp := hBc.trans hcap
  have hWord' : 2*(4^outer x hp*2^pcW x hp) ≤ (2*x.n)^132 := by
    have h4 : 4^outer x hp ≤ 4^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e4 : 4^pcW x hp = 2^pcW x hp*2^pcW x hp := by
      rw [show (4 : ℕ) = 2*2 by rfl,mul_pow]
    have e : (2*x.n)^132 = 2^132*x.n^132 := mul_pow _ _ _
    have h6 : x.n^6 ≤ x.n^132 := Nat.pow_le_pow_right hn (by norm_num)
    have h1 : 1 ≤ x.n^6 := Nat.one_le_pow _ _ hn
    have hc : 2*(4^outer x hp*2^pcW x hp) ≤ 2*(65536^3*x.n^6) := by
      calc 2*(4^outer x hp*2^pcW x hp) ≤ 2*((2^pcW x hp*2^pcW x hp)*2^pcW x hp) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h4.trans e4.le))
        _ ≤ 2*(((65536*x.n^2)*(65536*x.n^2))*(65536*x.n^2)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hX hX) hX)
        _ = 2*(65536^3*x.n^6) := by ring
    omega
  have hW : ((2*(4^outer x hp*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hWord') hWord
  have hr₁' : r₁+1 < fr := by omega
  have hRun := h2q3wd_run (b := b) (r := r) (fr := fr) (r₁ := r₁) (ctx := ctx) (cat := cat)
    (rkL := rkL) (rkR := rkR) (mem0 := mem) (live := live) hPd hClog hCeil hn hs hFit hWord hD hsw m1
    m4 m5 m7 m8 n1 c0 c5 c6 (hl 1 (by norm_num)) (hl 4 (by norm_num)) (hl 5 (by norm_num))
    (hl 7 (by norm_num)) (hl 8 (by norm_num)) lr₁ (by simpa using lc 0 (by norm_num))
    (lc 5 (by norm_num)) (lc 6 (by norm_num)) (by omega) (by omega) (by omega) hW hlen hrfr'
    hr₁' hsp3 hRL hRR hcat hB
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,ofill⟩ := hRun
  have hTm := h2q3wd_time_le (hp := hp) hn hs hFit
  refine ⟨_,by simpa using hE,σ',t,live',fr+6*(x.len*(2*pcW x hp+1)),
    fr+6*(x.len*(2*pcW x hp+1))+6,?_,hExec,o0,by omega,by omega,
    by simp only [h2q3wdNeed]; omega,by simpa using oseg 0 (by simp),
    by simpa using ospan 0 le_rfl (by norm_num),okeep,?_⟩
  · -- the clock
    have hEq : l2LayEnv 2 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^2*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 60000*l2LayEnv 2 pars := by rw [hEq]; exact ht.trans hTm
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 60000*l2LayEnv 2 pars ≤ (60000*Cenv+200)*(h2Env pars+1) :=
        calc _ ≤ 60000*(Cenv*(h2Env pars+1)) := Nat.mul_le_mul_left _ hb
          _ = (60000*Cenv)*(h2Env pars+1) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · -- the postcondition
    have hK : ∀ z < fr, σ'.mem z = mem z := okeep
    have hr' : x.len*runs x hp = x.len*(2*pcW x hp+1) := by rw [hruns]
    refine ⟨r₁,r,fr,fr,⟨fr₁,?_,?_,by omega,by simp,
      hRed.frame (fun z hz => hK z (by omega)) osub⟩,by omega,
      hCat.frame (fun z hz => hK z hz) osub,?_⟩
    · exact oseg
    · intro i h0 h1; exact ospan i h0 (by simpa using h1)
    · rw [hr']
      refine ⟨le_rfl,fun i h0 h1 => ?_,fun i hi => ?_⟩
      · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
        have := (ofill j (by exact_mod_cast h1)).2; push_cast at this ⊢; exact this
      · rw [(ofill i hi).1, h2q3wd_val_eq x hp source hn i hi]

/-- `frontierH2Q3WW_dec`, proved. -/
theorem frontierH2Q3WW_dec_done : stub_pi% @frontierH2Q3WW_dec.stmt := h2q3wd_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the program of `frontierH2Q3WW_letters`

Procedures (library order): main, half, bits, div, clog, ceil.

`bits [u, cnt, dst, m]`: `dst[i] := (u / 2^i) % 2` for `i < cnt` (halving with `div`).

`half [mask, nrm, u, dst, Xb, W, k, scr]`: the `W` letters of one half into `dst`.
Scratch `scr`: bits of `mask` (`W`), of `nrm` (`W`), of `u` (`k`). The sites are visited
downward (`i = W-1-s`); `j` counts the outer sites seen, `acc` is the sign parity.

`main` (frame `[b, r, fr]`, `r` the `H2Q3WDec` record):
`v3 = r₁`, `v4 = ctx`, `v5 = rc`, `partB` gives `v6 = M`, `v7 = W`, `v11 = len`;
`v21 = k`, `v22 = len·(2W+1)`, `v24 = Xb`, `v25 = dt`, `v26 = qw` cursor, `v27 = scr`, `v28 = rec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wlBitsRound (pDiv : ℕ) : Stmt :=
  .call pDiv [v 0, k 2, v 3] 5 ;;
  .store (v 2 +' v 4) (v 0 -' (v 5 *' k 2)) ;;
  .set 0 (v 5)

def h2q3wlBits (pDiv : ℕ) : Stmt := Stmt.for 4 (v 1) (h2q3wlBitsRound pDiv)

def h2q3wlSign : Stmt :=
  .set 13 (M (v 4 +' ((v 12 *' v 5) +' v 9)) *' M (v 7 +' ((v 5 +' v 5) +' v 12))) ;;
  .set 11 ((v 11 +' v 13) -' (k 2 *' (v 11 *' v 13)))

def h2q3wlSite : Stmt :=
  .set 9 ((v 5 -' v 8) -' k 1) ;;
  .ite (M (v 7 +' v 9) =' k 1)
    (.store (v 3 +' v 9) (k 0))
    (.set 11 (k 0) ;;
     Stmt.for 12 (v 6) h2q3wlSign ;;
     .store (v 3 +' v 9) ((k 1 +' M ((v 7 +' v 5) +' v 10)) +' (k 2 *' v 11)) ;;
     .set 10 (v 10 +' k 1))

def h2q3wlHalfPre (pBits : ℕ) : Stmt :=
  .call pBits [v 0, v 5, v 7, v 5] 13 ;;
  .call pBits [v 1, v 5, v 7 +' v 5, v 5] 13 ;;
  .call pBits [v 2, v 6, v 7 +' (v 5 +' v 5), v 5] 13 ;;
  .set 10 (k 0)

def h2q3wlHalf (pBits : ℕ) : Stmt :=
  h2q3wlHalfPre pBits ;; Stmt.for 8 (v 5) h2q3wlSite

def h2q3wlPre : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 5 (M (v 1 +' k 2))

def h2q3wlMid : Stmt :=
  .set 21 (v 7 -' v 6) ;; .set 22 (v 11 *' ((v 7 *' k 2) +' k 1)) ;;
  .set 23 (M (v 5 +' k 6)) ;; .set 24 (v 23 +' (v 6 *' v 7)) ;; .set 25 (M (v 1 +' k 3)) ;;
  .set 26 (v 2) ;; .set 27 (v 2 +' (v 22 *' (v 7 *' k 2))) ;; .set 28 (v 27 +' (v 7 *' k 3))

def h2q3wlRound (pHalf : ℕ) : Stmt :=
  .call pHalf [M (v 25), M (v 25 +' k 1), M (v 25 +' k 5), v 26, v 24, v 7, v 21, v 27] 30 ;;
  .call pHalf [M (v 25 +' k 3), M (v 25 +' k 4), M (v 25 +' k 2), v 26 +' v 7, v 24, v 7, v 21,
    v 27] 30 ;;
  .set 26 (v 26 +' (v 7 *' k 2)) ;; .set 25 (v 25 +' k 6)

def h2q3wlStores : Stmt :=
  .store (v 28) (v 28 +' k 4) ;; .store (v 28 +' k 1) (v 3) ;; .store (v 28 +' k 2) (v 2) ;;
  .store (v 28 +' k 3) (v 5) ;; .set 0 (v 28)

def h2q3wlBody (pHalf pClog pCeil : ℕ) : Stmt :=
  h2q3wlPre ;; h2q3wcB pClog pCeil ;; h2q3wlMid ;;
  Stmt.for 29 (v 22) (h2q3wlRound pHalf) ;; h2q3wlStores

def h2q3wlLib (base : ℕ) : Program :=
  [h2q3wlBody (base+1) (base+4) (base+5), h2q3wlHalf (base+2), h2q3wlBits (base+3),
    h2q3sDivBody, pcClog4Body, pcCeilBody]

theorem h2q3wlLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wlLib base)) :
    P[base]? = some (h2q3wlBody (base+1) (base+4) (base+5)) ∧
    P[base+1]? = some (h2q3wlHalf (base+2)) ∧ P[base+2]? = some (h2q3wlBits (base+3)) ∧
    P[base+3]? = some h2q3sDivBody ∧ P[base+4]? = some pcClog4Body ∧
    P[base+5]? = some pcCeilBody :=
  ⟨by simpa [h2q3wlLib] using h 0 (by simp [h2q3wlLib]),
   by simpa [h2q3wlLib] using h 1 (by simp [h2q3wlLib]),
   by simpa [h2q3wlLib] using h 2 (by simp [h2q3wlLib]),
   by simpa [h2q3wlLib] using h 3 (by simp [h2q3wlLib]),
   by simpa [h2q3wlLib] using h 4 (by simp [h2q3wlLib]),
   by simpa [h2q3wlLib] using h 5 (by simp [h2q3wlLib])⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the bit procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Bits

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop invariant of `bits`. -/
def H2Q3WLBitsInv (μ : ℕ → ℤ) (r0 : Set ℤ) (u cnt dst m : ℕ) (j : ℕ) (σ : State) (r : Set ℤ) :
    Prop :=
  σ.loc 0 = ((u/2^j : ℕ) : ℤ) ∧ σ.loc 1 = cnt ∧ σ.loc 2 = dst ∧ σ.loc 3 = m ∧
  (∀ i < j, σ.mem (dst+i) = (((u/2^i)%2 : ℕ) : ℤ) ∧ ((dst+i : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < dst ∨ dst+j ≤ y) → σ.mem y = μ y) ∧ r0 ⊆ r

set_option maxHeartbeats 4000000 in
theorem h2q3wl_bitsRound_iends {pDiv u cnt dst m j : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ}
    (hS : Std lim) (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hu : u < 2*2^m) (hj : j < cnt) (hsp : dst+cnt ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hW : ((2*(2*2^m) : ℕ) : ℤ) ≤ lim.word) {σ : State} {r : Set ℤ} (h4 : σ.loc 4 = j)
    (hI : H2Q3WLBitsInv μ r0 u cnt dst m j σ r) :
    IEnds lim P d (h2q3wlBitsRound pDiv) σ r (40*(m+1)+60) fun σ' r' =>
      σ'.loc 4 = j ∧ H2Q3WLBitsInv μ r0 u cnt dst m (j+1) σ' r' := by
  obtain ⟨i0,i1,i2,i3,iM,iO,iR⟩ := hI
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hm : (m : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by have := Nat.lt_two_pow_self (n := m); omega : m ≤ 2*(2*2^m))) hW
  have hpos : 0 < 2^j := Nat.two_pow_pos j
  have hle : u/2^j ≤ u := Nat.div_le_self _ _
  have hlt : u/2^j < 2*2^m := lt_of_le_of_lt hle hu
  have huw : ((u/2^j : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega : u/2^j ≤ 2*(2*2^m))) hW
  unfold h2q3wlBitsRound
  refine IEnds.callI (vals := [((u/2^j : ℕ) : ℤ), 2, (m : ℤ)])
    (R := fun ret μ' r' => ret = ((u/2^j/2 : ℕ) : ℤ) ∧ μ' = σ.mem ∧ r' = r)
    (h2q3bDiv_imeets (lim := lim) (P := P) (d := d) hS (by norm_num) hPd hlt hW hm) ?_ hd
    (by dcost) fun ret μ' r' ⟨hret,hμ,hr⟩ σ1 a5 f1 m1 => ?_
  · exact List.Forall₂.cons (IPR.var i0) (List.Forall₂.cons (IPR.const (n := 2) (by omega))
      (List.Forall₂.cons (IPR.var i3) List.Forall₂.nil))
  subst r'
  have g1 : ∀ y, y ≠ 5 → σ1.loc y = σ.loc y := f1
  have e0 : σ1.loc 0 = ((u/2^j : ℕ) : ℤ) := by rw [g1 0 (by omega),i0]
  have e4 : σ1.loc 4 = j := by rw [g1 4 (by omega),h4]
  have e2 : σ1.loc 2 = dst := by rw [g1 2 (by omega),i2]
  have hmem1 : σ1.mem = σ.mem := by rw [m1,hμ]
  have hq : u/2^j/2*2 ≤ u/2^j := Nat.div_mul_le_self _ _
  have hbit : u/2^j - u/2^j/2*2 = (u/2^j)%2 := by omega
  have hqw : ((u/2^j/2*2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega :
    u/2^j/2*2 ≤ 2*(2*2^m))) hW
  refine IEnds.storeI (b := dst+j) (z := (((u/2^j)%2 : ℕ) : ℤ))
    (IPR.addN (IPR.var e2) (IPR.var e4) (hw _ (by omega)))
    (IPR.eq (IPR.subN (IPR.var e0) (IPR.mulN (IPR.var (by rw [a5,hret])) (IPR.const (n := 2) (by omega))
      hqw) hq huw) (by rw [hbit])) (by omega) (by dcost) fun σ2 l2 mb2 mo2 => ?_
  refine IEnds.setLP (z := ((u/2^(j+1) : ℕ) : ℤ)) (IPR.eq (IPR.var (x := 5) (by rw [l2,a5,hret]))
    (by rw [pow_succ,Nat.div_div_eq_div_mul])) (by dcost) fun σ3 a0 f3 m3 => ?_
  refine ⟨by rw [f3 4 (by omega),l2,e4],?_⟩
  refine ⟨by rw [a0],by rw [f3 1 (by omega),l2,g1 1 (by omega),i1],
    by rw [f3 2 (by omega),l2,e2],by rw [f3 3 (by omega),l2,g1 3 (by omega),i3],?_,?_,?_⟩
  · intro i hi
    have hmo : ∀ y, y ≠ dst+j → σ3.mem y = σ.mem y := fun y hy => by
      rw [m3,mo2 y hy,hmem1]
    by_cases hij : i < j
    · obtain ⟨t1,t2⟩ := iM i hij
      refine ⟨by rw [hmo _ (by omega),t1],?_⟩
      simp only [Set.mem_insert_iff]; right; exact t2
    · have : i = j := by omega
      subst this
      exact ⟨by rw [m3,mb2],by simp⟩
  · intro y hy
    rw [m3,mo2 y (by omega),hmem1]; exact iO y (by omega)
  · intro z hz; simp only [Set.mem_insert_iff]; right; exact iR hz

set_option maxHeartbeats 4000000 in
theorem h2q3wl_bits_imeets {pB pDiv u cnt dst m : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hS : Std lim) (hB : P[pB]? = some (h2q3wlBits pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hu : u < 2*2^m) (hsp : dst+cnt ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((2*(2*2^m) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P pB d [(u : ℤ), (cnt : ℤ), (dst : ℤ), (m : ℤ)] μ r (cnt*(40*(m+1)+80)+20)
      fun _ μ' r' => (∀ i < cnt, μ' (dst+i) = (((u/2^i)%2 : ℕ) : ℤ) ∧ ((dst+i : ℕ) : ℤ) ∈ r') ∧
        (∀ y, (y < dst ∨ dst+cnt ≤ y) → μ' y = μ y) ∧ r ⊆ r' := by
  refine IMeets.of_body hB ?_
  unfold h2q3wlBits
  have hcnt : (cnt : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : cnt ≤ lim.space)) hsw
  refine IEnds.for (fun j σ' r' => H2Q3WLBitsInv μ r u cnt dst m j σ' r') cnt (40*(m+1)+60)
    ⟨by simp [frame,Function.update_apply], by simp [frame,Function.update_apply],
      by simp [frame,Function.update_apply], by simp [frame,Function.update_apply],
      fun i hi => by omega, fun y hy => by simpa using rfl, fun z hz => hz⟩ ?_ ?_ ?_ hcnt
    (by simp only [Expr.cost]; nlinarith [Nat.zero_le (cnt*m)])
  · intro j σ' r' hj h4 hI
    refine (h2q3wl_bitsRound_iends hS hPd hd hu hj hsp hsw hW h4 hI).mono le_rfl ?_
    rintro σ'' r'' ⟨a1,a2⟩
    refine ⟨a1,?_⟩
    obtain ⟨b0,b1,b2,b3,bM,bO,bR⟩ := a2
    exact ⟨by simp [Function.update_apply]; exact b0,by simpa [Function.update_apply] using b1,
      by simpa [Function.update_apply] using b2,by simpa [Function.update_apply] using b3,bM,bO,bR⟩
  · intro σ' r' hloc ⟨a0,a1,a2,a3,aM,aO,aR⟩
    exact ⟨aM,aO,aR⟩
  · intro j σ' r' hj hloc ⟨a0,a1,a2,a3,aM,aO,aR⟩
    exact ⟨trivial,by simp only [Expr.val]; exact a1,trivial⟩

end Bits

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the sign parity loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Sign

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The sign loop's facts: the matrix column `i` and the bits of `u`. -/
structure H2Q3WLSignFacts (μ : ℕ → ℤ) (r : Set ℤ) (lim : Limits) (Xb W i scr kk : ℕ)
    (X B : ℕ → ℕ) : Prop where
  hX : ∀ t < kk, μ (Xb+(t*W+i)) = (X t : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ r ∧
    Xb+(t*W+i) < lim.space ∧ X t ≤ 1
  hB : ∀ t < kk, μ (scr+((W+W)+t)) = (B t : ℤ) ∧ ((scr+((W+W)+t) : ℕ) : ℤ) ∈ r ∧
    scr+((W+W)+t) < lim.space ∧ B t ≤ 1

def h2q3wlSigInv (μ : ℕ → ℤ) (r0 : Set ℤ) (Xb W kk scr i : ℕ) (X B : ℕ → ℕ) (t : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  σ.loc 4 = Xb ∧ σ.loc 5 = W ∧ σ.loc 6 = kk ∧ σ.loc 7 = scr ∧ σ.loc 9 = i ∧
  σ.loc 11 = ((∑ t' ∈ Finset.range t, X t'*B t')%2 : ℕ) ∧ σ.mem = μ ∧ r = r0

theorem h2q3wl_xor_aux (a p : ℕ) (ha : a ≤ 1) (hp : p ≤ 1) :
    2*(a*p) ≤ a+p ∧ a+p ≤ 2 ∧ a*p ≤ 1 ∧ (a+p)-2*(a*p) = (a+p)%2 := by
  interval_cases a <;> interval_cases p <;> simp

set_option maxHeartbeats 4000000 in
theorem h2q3wl_sign_iends {μ : ℕ → ℤ} {r0 : Set ℤ} {Xb W kk scr i : ℕ} {X B : ℕ → ℕ}
    (hS : Std lim) (hF : H2Q3WLSignFacts μ r0 lim Xb W i scr kk X B)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hsc : kk ≤ lim.space)
    {σ : State} (hI : h2q3wlSigInv μ r0 Xb W kk scr i X B 0 σ r0) :
    IEnds lim P d (Stmt.for 12 (v 6) h2q3wlSign) σ r0 (80*kk+30) fun σ' r' =>
      σ'.loc 11 = ((∑ t' ∈ Finset.range kk, X t'*B t')%2 : ℕ) ∧
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.mem = μ ∧ r' = r0 := by
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hone : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h100
  obtain ⟨i4,i5,i6,i7,i9,i11,iμ,iR⟩ := hI
  have hkw : (kk : ℤ) ≤ lim.word := hw _ hsc
  refine IEnds.for (fun t σ' r' => h2q3wlSigInv μ r0 Xb W kk scr i X B t σ' r' ∧
      (∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → σ'.loc y = σ.loc y)) kk 60
    ⟨⟨by simp [Function.update_apply,i4],by simp [Function.update_apply,i5],
      by simp [Function.update_apply,i6],by simp [Function.update_apply,i7],
      by simp [Function.update_apply,i9],by simp [Function.update_apply,i11],iμ,iR⟩,
      fun y h1 h2 h3 => by simp [Function.update_apply,h2]⟩ ?_ ?_ ?_ hkw
    (by simp only [Expr.cost]; omega)
  · rintro t σ1 r1 ht h12 ⟨⟨a4,a5,a6,a7,a9,a11,aμ,aR⟩,ao⟩
    subst aR
    obtain ⟨x1,x2,x3,x4⟩ := hF.hX t ht
    obtain ⟨y1,y2,y3,y4⟩ := hF.hB t ht
    have hS1 : (∑ t' ∈ Finset.range t, X t'*B t')%2 ≤ 1 := by omega
    have hp1 : X t*B t ≤ 1 := by have := Nat.mul_le_mul x4 y4; omega
    have hwt : t*W ≤ lim.space := by omega
    unfold h2q3wlSign
    refine IEnds.setI (z := ((X t*B t : ℕ) : ℤ)) (IPR.mulN (IPR.load (IPR.addN (IPR.var a4)
      (IPR.addN (IPR.mulN (IPR.var h12) (IPR.var a5) (hw _ hwt)) (IPR.var a9) (hw _ (by omega)))
        (hw _ (by omega))) x3 (by rw [aμ]; exact x1) x2)
      (IPR.load (IPR.addN (IPR.var a7) (IPR.addN (IPR.addN (IPR.var a5) (IPR.var a5)
        (hw _ (by omega))) (IPR.var h12) (hw _ (by omega))) (hw _ (by omega))) y3
        (by rw [aμ]; exact y1) y2) (hone _ (hp1.trans (by norm_num)))) (by dcost) fun σ2 a13 f13 m13 => ?_
    have g2 : ∀ y, y ≠ 13 → σ2.loc y = σ1.loc y := f13
    have e11 : σ2.loc 11 = ((∑ t' ∈ Finset.range t, X t'*B t')%2 : ℕ) := by rw [g2 11 (by omega),a11]
    have e13 : σ2.loc 13 = ((X t*B t : ℕ) : ℤ) := a13
    have xa := h2q3wl_xor_aux ((∑ t' ∈ Finset.range t, X t'*B t')%2) (X t*B t) hS1 hp1
    have hv : ((∑ t' ∈ Finset.range t, X t'*B t')%2 + X t*B t) -
        2*(((∑ t' ∈ Finset.range t, X t'*B t')%2)*(X t*B t)) =
        (∑ t' ∈ Finset.range (t+1), X t'*B t')%2 := by
      rw [xa.2.2.2,Finset.sum_range_succ]; omega
    refine IEnds.setLP (z := (((∑ t' ∈ Finset.range (t+1), X t'*B t')%2 : ℕ) : ℤ))
      (IPR.eq (IPR.subN (IPR.addN (IPR.var e11) (IPR.var e13) (hone _ (xa.2.1.trans (by norm_num))))
        (IPR.mulN (IPR.const (n := 2) (by omega)) (IPR.mulN (IPR.var e11) (IPR.var e13)
          (hone _ (xa.2.2.1.trans (by norm_num)))) (hone _ (by have := xa.1; have := xa.2.1; omega)))
        xa.1 (hone _ (xa.2.1.trans (by norm_num)))) (by rw [hv])) (by dcost) fun σ3 a11' f3 m3 => ?_
    have g3 : ∀ y, y ≠ 11 → y ≠ 13 → σ3.loc y = σ1.loc y := fun y h1 h2 =>
      (f3 y h1).trans (g2 y h2)
    have hm : σ3.mem = μ := by rw [m3,m13,aμ]
    refine ⟨by rw [g3 12 (by omega) (by omega),h12],⟨?_,?_,?_,?_,?_,?_,?_,rfl⟩,?_⟩
    · simp [Function.update_apply,g3 4 (by omega) (by omega),a4]
    · simp [Function.update_apply,g3 5 (by omega) (by omega),a5]
    · simp [Function.update_apply,g3 6 (by omega) (by omega),a6]
    · simp [Function.update_apply,g3 7 (by omega) (by omega),a7]
    · simp [Function.update_apply,g3 9 (by omega) (by omega),a9]
    · simp [Function.update_apply,a11']
    · simpa using hm
    · intro y h1 h2 h3
      simp only [Function.update_apply]
      rw [if_neg h2,g3 y h1 h3,ao y h1 (by omega) h3]
  · rintro σ' r' hloc ⟨⟨a4,a5,a6,a7,a9,a11,aμ,aR⟩,ao⟩ 
    exact ⟨a11,ao,aμ,aR⟩
  · rintro t σ' r' ht hloc ⟨⟨a4,a5,a6,a7,a9,a11,aμ,aR⟩,ao⟩
    exact ⟨trivial,by simp only [Expr.val]; exact a6,trivial⟩

end Sign

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: one site of a half
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The outer-site counter after `s` downward steps. -/
def h2q3wlJ (mask W s : ℕ) : ℕ := ∑ s' ∈ Finset.range s, (1-h2q3wBit mask (W-1-s'))

theorem h2q3wlJ_le (mask W s : ℕ) : h2q3wlJ mask W s ≤ s := by
  induction s with
  | zero => simp [h2q3wlJ]
  | succ s ih =>
    unfold h2q3wlJ at *
    rw [Finset.sum_range_succ]; omega

theorem h2q3wlJ_eq (mask W s : ℕ) (hs : s+1 ≤ W) :
    h2q3wlJ mask W s = ∑ i' ∈ Finset.Ioo (W-1-s) W, (1-h2q3wBit mask i') := by
  induction s with
  | zero =>
    have : Finset.Ioo (W-1-0) W = ∅ := by ext x; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (W-1) W = ∅ := by simpa using this
    simp [h2q3wlJ,h2]
  | succ s ih =>
    have ih' := ih (by omega)
    unfold h2q3wlJ at *
    rw [Finset.sum_range_succ,ih']
    have : Finset.Ioo (W-1-(s+1)) W = insert (W-1-s) (Finset.Ioo (W-1-s) W) := by
      ext x; simp only [Finset.mem_Ioo,Finset.mem_insert]; omega
    rw [this,Finset.sum_insert (by simp),add_comm]

theorem h2q3wlBit_le (a i : ℕ) : h2q3wBit a i ≤ 1 := by
  unfold h2q3wBit; omega

/-- The facts one half reads (in the memory after the bit tables are written). -/
structure H2Q3WLHalfFacts (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (mask nrm u W kk dst Xb scr : ℕ)
    (Xi : ℕ → ℕ → ℕ) : Prop where
  hm : ∀ i < W, μ (scr+i) = (h2q3wBit mask i : ℤ) ∧ ((scr+i : ℕ) : ℤ) ∈ r ∧ scr+i < lim.space
  hn : ∀ j < W, μ (scr+W+j) = (h2q3wBit nrm j : ℤ) ∧ ((scr+W+j : ℕ) : ℤ) ∈ r ∧ scr+W+j < lim.space
  hu : ∀ t < kk, μ (scr+((W+W)+t)) = (h2q3wBit u t : ℤ) ∧ ((scr+((W+W)+t) : ℕ) : ℤ) ∈ r ∧
    scr+((W+W)+t) < lim.space
  hX : ∀ t < kk, ∀ i < W, μ (Xb+(t*W+i)) = (Xi t i : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ r ∧
    Xb+(t*W+i) < lim.space ∧ Xi t i ≤ 1 ∧ Xb+(t*W+i) < dst
  hd : dst+W ≤ scr
  hk : kk ≤ W

def H2Q3WLSiteInv (μ0 : ℕ → ℤ) (r0 : Set ℤ) (mask nrm u W kk dst Xb scr : ℕ) (Xi : ℕ → ℕ → ℕ)
    (s : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 3 = dst ∧ σ.loc 4 = Xb ∧ σ.loc 5 = W ∧ σ.loc 6 = kk ∧ σ.loc 7 = scr ∧
  σ.loc 10 = ((h2q3wlJ mask W s : ℕ) : ℤ) ∧
  (∀ i < W, W ≤ i+s → σ.mem (dst+i) = ((h2q3wLetterOf W kk Xi mask nrm u i : ℕ) : ℤ) ∧
    ((dst+i : ℕ) : ℤ) ∈ r) ∧
  (∀ y, (y < dst+(W-s) ∨ dst+W ≤ y) → σ.mem y = μ0 y) ∧ r0 ⊆ r

section Site

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3wl_site_iends {μ0 : ℕ → ℤ} {r0 : Set ℤ} {mask nrm u W kk dst Xb scr : ℕ}
    {Xi : ℕ → ℕ → ℕ} (hS : Std lim) (hF : H2Q3WLHalfFacts lim μ0 r0 mask nrm u W kk dst Xb scr Xi)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hdsp : dst+W ≤ lim.space) (hscsp : scr+W+W+kk ≤ lim.space)
    {s : ℕ} (hs : s < W) {σ : State} {r : Set ℤ} (h8 : σ.loc 8 = s)
    (hI : H2Q3WLSiteInv μ0 r0 mask nrm u W kk dst Xb scr Xi s σ r) :
    IEnds lim P d h2q3wlSite σ r (80*kk+600) fun σ' r' =>
      σ'.loc 8 = s ∧ H2Q3WLSiteInv μ0 r0 mask nrm u W kk dst Xb scr Xi (s+1)
        { σ' with loc := Function.update σ'.loc 8 ((s : ℤ)+1) } r' := by
  obtain ⟨i3,i4,i5,i6,i7,i10,iL,iM,iR⟩ := hI
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hone : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h100
  have hkW := hF.hk
  have hdW := hF.hd
  have hJle := h2q3wlJ_le mask W s
  -- memory agrees with μ0 on the read cells
  have hmem : ∀ y, y < dst ∨ dst+W ≤ y → σ.mem y = μ0 y := fun y hy => iM y (by omega)
  unfold h2q3wlSite
  refine IEnds.setI (z := ((W-s-1 : ℕ) : ℤ)) (IPR.subN (IPR.subN (IPR.var i5) (IPR.var h8)
    (by omega) (hw _ (by omega))) (IPR.const (n := 1) (by omega)) (by omega) (hw _ (by omega)))
    (by dcost) fun σ1 a9 f1 m1 => ?_
  have g1 : ∀ y, y ≠ 9 → σ1.loc y = σ.loc y := f1
  have hmm : σ1.mem = σ.mem := m1
  obtain ⟨hm1,hm2,hm3⟩ := hF.hm (W-s-1) (by omega)
  have hmem1 : σ1.mem (scr+(W-s-1)) = (h2q3wBit mask (W-s-1) : ℤ) := by
    rw [hmm,hmem _ (by omega),hm1]
  have hcond : ICR lim σ1 r (M (v 7 +' v 9) =' k 1) ((h2q3wBit mask (W-s-1) : ℤ) = ((1 : ℕ) : ℤ)) :=
    ICR.eq (IPR.load (IPR.addN (IPR.var (by rw [g1 7 (by omega),i7])) (IPR.var a9) (hw _ (by omega)))
      (z := scr+(W-s-1)) hm3 hmem1 (iR hm2)) (IPR.const (n := 1) (by omega))
  have hLt : ∀ i, h2q3wLetterOf W kk Xi mask nrm u i =
      if h2q3wBit mask i = 1 then 0 else
        1+h2q3wBit nrm (∑ i' ∈ Finset.Ioo i W, (1-h2q3wBit mask i'))+
          2*((∑ t ∈ Finset.range kk, Xi t i*h2q3wBit u t)%2) := fun i => rfl
  have hJs : h2q3wlJ mask W (s+1) = h2q3wlJ mask W s + (1-h2q3wBit mask (W-s-1)) := by
    unfold h2q3wlJ; rw [Finset.sum_range_succ]; congr 3; omega
  have hJeq : h2q3wlJ mask W s = ∑ i' ∈ Finset.Ioo (W-s-1) W, (1-h2q3wBit mask i') := by
    rw [h2q3wlJ_eq mask W s (by omega)]; congr 2; omega
  -- the common finish
  have fin : ∀ (σ' : State) (r' : Set ℤ), (∀ y, y ≠ 9 → y ≠ 10 → y ≠ 11 → y ≠ 12 → y ≠ 13 →
        σ'.loc y = σ.loc y) →
      σ'.loc 10 = ((h2q3wlJ mask W (s+1) : ℕ) : ℤ) →
      σ'.mem (dst+(W-s-1)) = ((h2q3wLetterOf W kk Xi mask nrm u (W-s-1) : ℕ) : ℤ) →
      (∀ y, y ≠ dst+(W-s-1) → σ'.mem y = σ.mem y) → ((dst+(W-s-1) : ℕ) : ℤ) ∈ r' → r ⊆ r' →
      σ'.loc 8 = s ∧ H2Q3WLSiteInv μ0 r0 mask nrm u W kk dst Xb scr Xi (s+1)
        { σ' with loc := Function.update σ'.loc 8 ((s : ℤ)+1) } r' := by
    intro σ' r' hl hj hmL hmo hlv hsub
    refine ⟨by rw [hl 8 (by omega) (by omega) (by omega) (by omega) (by omega),h8],?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [Function.update_apply,hl 3 (by omega) (by omega) (by omega) (by omega) (by omega)] using i3
    · simpa [Function.update_apply,hl 4 (by omega) (by omega) (by omega) (by omega) (by omega)] using i4
    · simpa [Function.update_apply,hl 5 (by omega) (by omega) (by omega) (by omega) (by omega)] using i5
    · simpa [Function.update_apply,hl 6 (by omega) (by omega) (by omega) (by omega) (by omega)] using i6
    · simpa [Function.update_apply,hl 7 (by omega) (by omega) (by omega) (by omega) (by omega)] using i7
    · simpa [Function.update_apply] using hj
    · intro i hi hWi
      by_cases hiw : i = W-s-1
      · subst hiw; exact ⟨hmL,hlv⟩
      · obtain ⟨t1,t2⟩ := iL i hi (by omega)
        exact ⟨by simp only []; rw [hmo _ (by omega),t1],hsub t2⟩
    · intro y hy
      simp only []
      rw [hmo y (by omega),iM y (by omega)]
    · exact iR.trans hsub
  refine IEnds.iteL hcond (fun hb => ?_) (fun hb => ?_) (by dcost)
  · -- inner site
    have hbit : h2q3wBit mask (W-s-1) = 1 := by exact_mod_cast hb
    have hz : h2q3wLetterOf W kk Xi mask nrm u (W-s-1) = 0 := by rw [hLt,if_pos hbit]
    refine IEnds.storeLP (b := dst+(W-s-1)) (z := ((0 : ℕ) : ℤ))
      (IPR.addN (IPR.var (by rw [g1 3 (by omega),i3])) (IPR.var a9) (hw _ (by omega)))
      (IPR.const (n := 0) (by omega)) (by omega) (by dcost) fun σ2 l2 mb2 mo2 => ?_
    refine fin σ2 _ (fun y h1 h2 h3 h4 h5 => by rw [l2,g1 y h1]) ?_ ?_ ?_ ?_ ?_
    · rw [l2,g1 10 (by omega),i10,hJs,hbit]; simp
    · rw [mb2,hz]
    · intro y hy; rw [mo2 y hy,hmm]
    · simp
    · intro z hz; simp only [Set.mem_insert_iff]; right; exact hz
  · -- outer site
    have hbit : h2q3wBit mask (W-s-1) = 0 := by
      have := h2q3wlBit_le mask (W-s-1)
      have : ¬ (h2q3wBit mask (W-s-1) = 1) := fun h => hb (by exact_mod_cast h)
      omega
    have hjW : h2q3wlJ mask W s < W := by omega
    -- sign facts
    have hX' : ∀ t < kk, σ1.mem (Xb+(t*W+(W-s-1))) = (Xi t (W-s-1) : ℤ) ∧
        ((Xb+(t*W+(W-s-1)) : ℕ) : ℤ) ∈ r ∧ Xb+(t*W+(W-s-1)) < lim.space ∧ Xi t (W-s-1) ≤ 1 := by
      intro t ht
      obtain ⟨x1,x2,x3,x4,x5⟩ := hF.hX t ht (W-s-1) (by omega)
      exact ⟨by rw [hmm,hmem _ (by omega),x1],iR x2,x3,x4⟩
    have hU' : ∀ t < kk, σ1.mem (scr+((W+W)+t)) = (h2q3wBit u t : ℤ) ∧
        ((scr+((W+W)+t) : ℕ) : ℤ) ∈ r ∧ scr+((W+W)+t) < lim.space ∧ h2q3wBit u t ≤ 1 := by
      intro t ht
      obtain ⟨x1,x2,x3⟩ := hF.hu t ht
      exact ⟨by rw [hmm,hmem _ (by omega),x1],iR x2,x3,h2q3wlBit_le _ _⟩
    refine IEnds.setI (z := ((0 : ℕ) : ℤ)) (IPR.const (n := 0) (by omega)) (by dcost)
      fun σ2 a11 f2 m2 => ?_
    have g2 : ∀ y, y ≠ 11 → σ2.loc y = σ1.loc y := f2
    have hmm2 : σ2.mem = σ1.mem := m2
    refine IEnds.thenI (80*kk+30) (h2q3wl_sign_iends (P := P) (d := d) (μ := σ2.mem) (r0 := r)
      (Xb := Xb) (W := W) (kk := kk) (scr := scr) (i := W-s-1) (X := fun t => Xi t (W-s-1))
      (B := fun t => h2q3wBit u t) hS ⟨fun t ht => by rw [hmm2]; exact hX' t ht,
        fun t ht => by rw [hmm2]; exact hU' t ht⟩ hsw (by omega) (σ := σ2) ⟨?_,?_,?_,?_,?_,?_,rfl,rfl⟩)
      (by dcost) fun σ3 r3 ⟨b11,bo,bm,br⟩ => ?_
    · rw [g2 4 (by omega),g1 4 (by omega),i4]
    · rw [g2 5 (by omega),g1 5 (by omega),i5]
    · rw [g2 6 (by omega),g1 6 (by omega),i6]
    · rw [g2 7 (by omega),g1 7 (by omega),i7]
    · rw [g2 9 (by omega),a9]
    · simp [a11]
    subst br
    have bo' : ∀ y, y ≠ 11 → y ≠ 12 → y ≠ 13 → σ3.loc y = σ1.loc y := fun y h1 h2 h3 =>
      (bo y h1 h2 h3).trans (g2 y h1)
    have hmm3 : σ3.mem = σ.mem := by rw [bm,hmm2,hmm]
    obtain ⟨n1,n2,n3⟩ := hF.hn (h2q3wlJ mask W s) hjW
    have hn1 : σ3.mem (scr+W+h2q3wlJ mask W s) = (h2q3wBit nrm (h2q3wlJ mask W s) : ℤ) := by
      rw [hmm3,hmem _ (by omega),n1]
    have hnb := h2q3wlBit_le nrm (h2q3wlJ mask W s)
    have hacc : (∑ t ∈ Finset.range kk, Xi t (W-s-1)*h2q3wBit u t)%2 ≤ 1 := by omega
    have hval : 1+h2q3wBit nrm (h2q3wlJ mask W s)+2*((∑ t ∈ Finset.range kk,
        Xi t (W-s-1)*h2q3wBit u t)%2) = h2q3wLetterOf W kk Xi mask nrm u (W-s-1) := by
      rw [hLt,if_neg (by omega),hJeq]
    refine IEnds.storeI (b := dst+(W-s-1)) (z := ((h2q3wLetterOf W kk Xi mask nrm u (W-s-1) : ℕ) : ℤ))
      (IPR.addN (IPR.var (by rw [bo' 3 (by omega) (by omega) (by omega),g1 3 (by omega),i3]))
        (IPR.var (by rw [bo' 9 (by omega) (by omega) (by omega),a9])) (hw _ (by omega)))
      (IPR.eq (IPR.addN (IPR.addN (IPR.const (n := 1) (by omega)) (IPR.load (IPR.addN (IPR.addN
        (IPR.var (by rw [bo' 7 (by omega) (by omega) (by omega),g1 7 (by omega),i7]))
        (IPR.var (by rw [bo' 5 (by omega) (by omega) (by omega),g1 5 (by omega),i5])) (hw _ (by omega)))
        (IPR.var (by rw [bo' 10 (by omega) (by omega) (by omega),g1 10 (by omega),i10])) (hw _ (by omega)))
        (z := scr+W+h2q3wlJ mask W s) n3 hn1 (iR n2)) (hone _ (by omega)))
        (IPR.mulN (IPR.const (n := 2) (by omega)) (IPR.var b11) (hone _ (by omega)))
        (hone _ (by omega))) (by rw [← hval]; try push_cast; try ring))
      (by omega) (by dcost) fun σ4 l4 mb4 mo4 => ?_
    refine IEnds.setLP (z := ((h2q3wlJ mask W (s+1) : ℕ) : ℤ)) (IPR.eq (IPR.addN
      (IPR.var (by rw [l4,bo' 10 (by omega) (by omega) (by omega),g1 10 (by omega),i10]))
      (IPR.const (n := 1) (by omega)) (hw _ (by omega)))
      (by rw [hJs, show 1-h2q3wBit mask (W-s-1) = 1 by omega]; try push_cast; try rfl)) (by dcost)
      fun σ5 a10 f5 m5 => ?_
    refine fin σ5 _ (fun y h1 h2 h3 h4 h5 => ?_) a10 ?_ ?_ ?_ ?_
    · rw [f5 y h2,l4,bo' y h3 h4 h5,g1 y h1]
    · rw [m5,mb4]
    · intro y hy; rw [m5,mo4 y hy,hmm3]
    · simp
    · intro z hz; simp only [Set.mem_insert_iff]; right; exact hz

end Site

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: one half (bit tables, then the site loop)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3wl_loopT_aux (W kk A : ℕ) :
    W*(1+(80*kk+600)+7)+1+5 ≤ A+(W*(80*kk+620)+20)-A := by
  have h : W*(1+(80*kk+600)+7) ≤ W*(80*kk+620) :=
    Nat.mul_le_mul_left W (by omega : 1+(80*kk+600)+7 ≤ 80*kk+620)
  rw [Nat.add_sub_cancel_left]
  linarith

section Half

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3wl_halfPre_iends {pBits pDiv : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} {mask nrm u W kk dst Xb scr : ℕ}
    {Xi : ℕ → ℕ → ℕ} (hS : Std lim) (hBits : P[pBits]? = some (h2q3wlBits pDiv))
    (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d+1 < lim.depth)
    (hmask : mask < 2*2^W) (hnrm : nrm < 2*2^W) (hu : u < 2*2^W)
    (hX : ∀ t < kk, ∀ i < W, μ (Xb+(t*W+i)) = (Xi t i : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ r ∧
      Xb+(t*W+i) < lim.space ∧ Xi t i ≤ 1 ∧ Xb+(t*W+i) < dst)
    (hdW : dst+W ≤ scr) (hkW : kk ≤ W) (hsc : scr+W+W+kk ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((2*(2*2^W) : ℕ) : ℤ) ≤ lim.word)
    {σ : State} (hmem : σ.mem = μ) (l0 : σ.loc 0 = mask) (l1 : σ.loc 1 = nrm) (l2 : σ.loc 2 = u)
    (l3 : σ.loc 3 = dst) (l4 : σ.loc 4 = Xb) (l5 : σ.loc 5 = W) (l6 : σ.loc 6 = kk)
    (l7 : σ.loc 7 = scr) :
    IEnds lim P d (h2q3wlHalfPre pBits) σ r (3*(W*(40*(W+1)+80))+400) fun σ' r' =>
      (∀ y, y ≠ 10 → y ≠ 13 → σ'.loc y = σ.loc y) ∧ σ'.loc 10 = 0 ∧
      H2Q3WLHalfFacts lim σ'.mem r' mask nrm u W kk dst Xb scr Xi ∧
      (∀ y, (y < scr ∨ scr+W+W+kk ≤ y) → σ'.mem y = μ y) ∧ r ⊆ r' := by
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hB3 : kk*(40*(W+1)+80) ≤ W*(40*(W+1)+80) := Nat.mul_le_mul_right _ hkW
  have hWw := hw W (by omega)
  unfold h2q3wlHalfPre
  -- call 1: bits of mask
  refine IEnds.callI (vals := [(mask : ℤ), (W : ℤ), (scr : ℤ), (W : ℤ)])
    (R := fun _ μ' r' => (∀ i < W, μ' (scr+i) = (((mask/2^i)%2 : ℕ) : ℤ) ∧ ((scr+i : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < scr ∨ scr+W ≤ y) → μ' y = σ.mem y) ∧ r ⊆ r')
    (h2q3wl_bits_imeets (lim := lim) (P := P) (d := d+1) hS hBits hPd hd hmask (by omega) hsw hW)
    ?_ (by omega) (by dcost) fun ret μ1 r1 ⟨c1,c2,c3⟩ σ1 a13 f1 m1 => ?_
  · exact List.Forall₂.cons (IPR.var l0) (List.Forall₂.cons (IPR.var l5) (List.Forall₂.cons
      (IPR.var l7) (List.Forall₂.cons (IPR.var l5) List.Forall₂.nil)))
  have g1 : ∀ y, y ≠ 13 → σ1.loc y = σ.loc y := f1
  subst m1
  refine IEnds.callI (vals := [(nrm : ℤ), (W : ℤ), ((scr+W : ℕ) : ℤ), (W : ℤ)])
    (R := fun _ μ' r' => (∀ i < W, μ' (scr+W+i) = (((nrm/2^i)%2 : ℕ) : ℤ) ∧
        ((scr+W+i : ℕ) : ℤ) ∈ r') ∧ (∀ y, (y < scr+W ∨ scr+W+W ≤ y) → μ' y = σ1.mem y) ∧ r1 ⊆ r')
    (h2q3wl_bits_imeets (lim := lim) (P := P) (d := d+1) hS hBits hPd hd hnrm (by omega) hsw hW)
    ?_ (by omega) (by dcost) fun ret μ2 r2 ⟨e1,e2,e3⟩ σ2 a13' f2 m2 => ?_
  · exact List.Forall₂.cons (IPR.var (by rw [g1 1 (by omega),l1])) (List.Forall₂.cons
      (IPR.var (by rw [g1 5 (by omega),l5])) (List.Forall₂.cons (IPR.addN
      (IPR.var (by rw [g1 7 (by omega),l7])) (IPR.var (by rw [g1 5 (by omega),l5])) (hw _ (by omega)))
      (List.Forall₂.cons (IPR.var (by rw [g1 5 (by omega),l5])) List.Forall₂.nil)))
  subst m2
  have g2 : ∀ y, y ≠ 13 → σ2.loc y = σ.loc y := fun y hy => (f2 y hy).trans (g1 y hy)
  refine IEnds.callI (vals := [(u : ℤ), (kk : ℤ), ((scr+(W+W) : ℕ) : ℤ), (W : ℤ)])
    (R := fun _ μ' r' => (∀ i < kk, μ' (scr+(W+W)+i) = (((u/2^i)%2 : ℕ) : ℤ) ∧
        ((scr+(W+W)+i : ℕ) : ℤ) ∈ r') ∧
      (∀ y, (y < scr+(W+W) ∨ scr+(W+W)+kk ≤ y) → μ' y = σ2.mem y) ∧ r2 ⊆ r')
    (h2q3wl_bits_imeets (lim := lim) (P := P) (d := d+1) hS hBits hPd hd hu (by omega) hsw hW)
    ?_ (by omega) (by dcost) fun ret μ3 r3 ⟨f1',f2',f3'⟩ σ3 a13'' f3 m3 => ?_
  · exact List.Forall₂.cons (IPR.var (by rw [g2 2 (by omega),l2])) (List.Forall₂.cons
      (IPR.var (by rw [g2 6 (by omega),l6])) (List.Forall₂.cons (IPR.addN
      (IPR.var (by rw [g2 7 (by omega),l7])) (IPR.addN (IPR.var (by rw [g2 5 (by omega),l5]))
        (IPR.var (by rw [g2 5 (by omega),l5])) (hw _ (by omega))) (hw _ (by omega)))
      (List.Forall₂.cons (IPR.var (by rw [g2 5 (by omega),l5])) List.Forall₂.nil)))
  subst m3
  have g3 : ∀ y, y ≠ 13 → σ3.loc y = σ.loc y := fun y hy => (f3 y hy).trans (g2 y hy)
  refine IEnds.setLP (z := ((0 : ℕ) : ℤ)) (IPR.const (n := 0) (by omega)) (by dcost)
    fun σ4 a10 f4 m4 => ?_
  have hmem4 : σ4.mem = σ3.mem := m4
  refine ⟨fun y h10 h13 => by rw [f4 y h10,g3 y h13],a10,⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro i hi
    have hp3 : σ3.mem (scr+i) = σ2.mem (scr+i) := f2' _ (Or.inl (by omega))
    have hp2 : σ2.mem (scr+i) = σ1.mem (scr+i) := e2 _ (Or.inl (by omega))
    obtain ⟨t1,t2⟩ := c1 i hi
    refine ⟨by rw [hmem4,hp3,hp2,t1]; rfl,?_,by omega⟩
    exact f3' (e3 t2)
  · intro j hj
    have hp3 : σ3.mem (scr+W+j) = σ2.mem (scr+W+j) := f2' _ (Or.inl (by omega))
    obtain ⟨t1,t2⟩ := e1 j hj
    refine ⟨by rw [hmem4,hp3,t1]; rfl,?_,by omega⟩
    exact f3' t2
  · intro t ht
    obtain ⟨t1,t2⟩ := f1' t ht
    rw [← Nat.add_assoc]
    exact ⟨by rw [hmem4,t1]; rfl,t2,by omega⟩
  · intro t ht i hi
    obtain ⟨x1,x2,x3,x4,x5⟩ := hX t ht i hi
    have hp3 : σ3.mem (Xb+(t*W+i)) = σ2.mem (Xb+(t*W+i)) := f2' _ (Or.inl (by omega))
    have hp2 : σ2.mem (Xb+(t*W+i)) = σ1.mem (Xb+(t*W+i)) := e2 _ (Or.inl (by omega))
    have hp1 : σ1.mem (Xb+(t*W+i)) = μ (Xb+(t*W+i)) := by rw [c2 _ (Or.inl (by omega)),hmem]
    exact ⟨by rw [hmem4,hp3,hp2,hp1,x1],f3' (e3 (c3 x2)),x3,x4,x5⟩
  · exact hdW
  · exact hkW
  · intro y hy
    have hp3 : σ3.mem y = σ2.mem y := f2' _ (by omega)
    have hp2 : σ2.mem y = σ1.mem y := e2 _ (by omega)
    rw [hmem4,hp3,hp2,c2 _ (by omega),hmem]
  · exact c3.trans (e3.trans f3')

set_option maxHeartbeats 8000000 in
theorem h2q3wl_half_imeets {pH pBits pDiv : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {mask nrm u W kk dst Xb scr : ℕ} {Xi : ℕ → ℕ → ℕ} (hS : Std lim)
    (hH : P[pH]? = some (h2q3wlHalf pBits)) (hBits : P[pBits]? = some (h2q3wlBits pDiv))
    (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d+1 < lim.depth)
    (hmask : mask < 2*2^W) (hnrm : nrm < 2*2^W) (hu : u < 2*2^W)
    (hX : ∀ t < kk, ∀ i < W, μ (Xb+(t*W+i)) = (Xi t i : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ r ∧
      Xb+(t*W+i) < lim.space ∧ Xi t i ≤ 1 ∧ Xb+(t*W+i) < dst)
    (hdW : dst+W ≤ scr) (hkW : kk ≤ W) (hsc : scr+W+W+kk ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hW : ((2*(2*2^W) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P pH d [(mask : ℤ), (nrm : ℤ), (u : ℤ), (dst : ℤ), (Xb : ℤ), (W : ℤ), (kk : ℤ),
        (scr : ℤ)] μ r (3*(W*(40*(W+1)+80))+400+(W*(80*kk+620)+20))
      fun _ μ' r' => (∀ i < W, μ' (dst+i) = ((h2q3wLetterOf W kk Xi mask nrm u i : ℕ) : ℤ) ∧
        ((dst+i : ℕ) : ℤ) ∈ r') ∧
        (∀ y, (y < dst ∨ dst+W ≤ y) → (y < scr ∨ scr+W+W+kk ≤ y) → μ' y = μ y) ∧ r ⊆ r' := by
  refine IMeets.of_body hH ?_
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wlHalf
  refine IEnds.thenI _ (h2q3wl_halfPre_iends (P := P) (d := d) (pDiv := pDiv) (mask := mask)
    (nrm := nrm) (u := u) (W := W) (kk := kk) (dst := dst) (Xb := Xb) (scr := scr) hS hBits hPd hd
    hmask hnrm hu hX hdW hkW hsc hsw hW (σ := ⟨frame _, μ⟩) rfl (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame])) (by omega) ?_
  rintro σ1 r1 ⟨hl,h10,hF,hP,hr⟩
  have hW' : (W : ℤ) ≤ lim.word := hw W (by omega)
  refine IEnds.for (fun s σ' r' => H2Q3WLSiteInv σ1.mem r1 mask nrm u W kk dst Xb scr Xi s σ' r') W
    (80*kk+600) ?_ ?_ ?_ ?_ hW' (by
      simp only [Expr.cost]; exact h2q3wl_loopT_aux W kk _)
  · refine ⟨?_,?_,?_,?_,?_,?_,fun i hi hh => by omega,fun y hy => rfl,subset_rfl⟩
    · simp [Function.update_apply,hl 3 (by omega) (by omega),frame]
    · simp [Function.update_apply,hl 4 (by omega) (by omega),frame]
    · simp [Function.update_apply,hl 5 (by omega) (by omega),frame]
    · simp [Function.update_apply,hl 6 (by omega) (by omega),frame]
    · simp [Function.update_apply,hl 7 (by omega) (by omega),frame]
    · simp [Function.update_apply,h2q3wlJ,h10]
  · intro s σ' r' hs h8 hI
    exact h2q3wl_site_iends hS hF hsw (by omega) (by omega) hs h8 hI
  · rintro σ' r' h8 ⟨i3,i4,i5,i6,i7,i10,iL,iM,iR⟩
    refine ⟨fun i hi => iL i hi (by omega),?_,hr.trans iR⟩
    · intro y hy1 hy2
      rw [iM y (by omega)]; exact hP y hy2
  · rintro s σ' r' hs h8 ⟨i3,i4,i5,i6,i7,i10,iL,iM,iR⟩
    exact ⟨trivial,by simp only [Expr.val]; exact i5,trivial⟩

end Half

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the request round and loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The time of one half. -/
def h2q3wlTh (W kk : ℕ) : ℕ := 3*(W*(40*(W+1)+80))+400+(W*(80*kk+620)+20)

/-- The letter of site `a < 2W` of request `z`, from the decoded table `dv`. -/
def h2q3wlLet (W kk : ℕ) (Xi : ℕ → ℕ → ℕ) (dv : ℕ → ℕ) (z a : ℕ) : ℕ :=
  if a < W then h2q3wLetterOf W kk Xi (dv (6*z)) (dv (6*z+1)) (dv (6*z+5)) a
  else h2q3wLetterOf W kk Xi (dv (6*z+3)) (dv (6*z+4)) (dv (6*z+2)) (a-W)

/-- The static facts of the request loop. -/
structure H2Q3WLStat (lim : Limits) (mem0 : ℕ → ℤ) (live0 : Set ℤ) (W kk N fr dt Xb scr : ℕ)
    (Xi : ℕ → ℕ → ℕ) (dv : ℕ → ℕ) : Prop where
  hdt : ∀ c < 6*N, mem0 (dt+c) = (dv c : ℤ) ∧ ((dt+c : ℕ) : ℤ) ∈ live0 ∧ dt+c < fr
  hbd : ∀ c < 6*N, dv c < 2*2^W
  hX : ∀ t < kk, ∀ i < W, mem0 (Xb+(t*W+i)) = (Xi t i : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ live0 ∧
    Xb+(t*W+i) < fr ∧ Xi t i ≤ 1
  hscr : scr = fr+2*W*N
  hsp : scr+3*W+4 ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hW : ((2*(2*2^W) : ℕ) : ℤ) ≤ lim.word
  hkW : kk ≤ W

/-- The loop invariant before request `z`. -/
def H2Q3WLInv (mem0 : ℕ → ℤ) (live0 : Set ℤ) (W kk N fr dt Xb scr : ℕ) (Xi : ℕ → ℕ → ℕ)
    (dv : ℕ → ℕ) (σ0 : State) (z : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  σ.loc 7 = W ∧ σ.loc 21 = kk ∧ σ.loc 22 = N ∧ σ.loc 24 = Xb ∧ σ.loc 25 = ((dt+6*z : ℕ) : ℤ) ∧
  σ.loc 26 = ((fr+2*W*z : ℕ) : ℤ) ∧ σ.loc 27 = scr ∧ (∀ y < fr, σ.mem y = mem0 y) ∧
  (∀ z' < z, ∀ a < 2*W, σ.mem (fr+(2*W*z'+a)) = ((h2q3wlLet W kk Xi dv z' a : ℕ) : ℤ) ∧
    ((fr+(2*W*z'+a) : ℕ) : ℤ) ∈ r) ∧ live0 ⊆ r ∧
  ∀ y, y ≠ 25 → y ≠ 26 → y ≠ 29 → y ≠ 30 → σ.loc y = σ0.loc y

section Loop

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 16000000 in
theorem h2q3wl_round_iends {pHalf pBits pDiv : ℕ} {mem0 : ℕ → ℤ} {live0 : Set ℤ}
    {W kk N fr dt Xb scr : ℕ} {Xi : ℕ → ℕ → ℕ} {dv : ℕ → ℕ} {σ0 : State} (hS : Std lim)
    (hH : P[pHalf]? = some (h2q3wlHalf pBits)) (hBits : P[pBits]? = some (h2q3wlBits pDiv))
    (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d+2 < lim.depth)
    (hF : H2Q3WLStat lim mem0 live0 W kk N fr dt Xb scr Xi dv) {z : ℕ} (hz : z < N)
    {σ : State} {r : Set ℤ} (hI : H2Q3WLInv mem0 live0 W kk N fr dt Xb scr Xi dv σ0 z σ r) :
    IEnds lim P d (h2q3wlRound pHalf) σ r (2*h2q3wlTh W kk+300) fun σ' r' =>
      (∀ y, y ≠ 25 → y ≠ 26 → y ≠ 30 → σ'.loc y = σ.loc y) ∧
      H2Q3WLInv mem0 live0 W kk N fr dt Xb scr Xi dv σ0 (z+1) σ' r' := by
  obtain ⟨i7,i21,i22,i24,i25,i26,i27,iF,iL,iR,iσ⟩ := hI
  obtain ⟨hdt,hbd,hX,hscr,hsp,hsw,hW,hkW⟩ := hF
  have h100 := hS.const_le
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hz1 : 2*W*(z+1) = 2*W*z+2*W := by ring
  have hzN : 2*W*(z+1) ≤ 2*W*N := Nat.mul_le_mul_left _ hz
  have hget : ∀ j, j < 6 → σ.mem (dt+6*z+j) = (dv (6*z+j) : ℤ) ∧ ((dt+6*z+j : ℕ) : ℤ) ∈ r ∧
      dt+6*z+j < fr := by
    intro j hj
    obtain ⟨a,b,c⟩ := hdt (6*z+j) (by omega)
    rw [← Nat.add_assoc] at a b c
    exact ⟨by rw [iF _ c,a],iR b,c⟩
  have g0 : σ.mem (dt+6*z) = (dv (6*z) : ℤ) ∧ ((dt+6*z : ℕ) : ℤ) ∈ r ∧ dt+6*z < fr := by
    simpa using hget 0 (by norm_num)
  obtain ⟨g1a,g1b,g1c⟩ := hget 1 (by norm_num)
  obtain ⟨g2a,g2b,g2c⟩ := hget 2 (by norm_num)
  obtain ⟨g3a,g3b,g3c⟩ := hget 3 (by norm_num)
  obtain ⟨g4a,g4b,g4c⟩ := hget 4 (by norm_num)
  obtain ⟨g5a,g5b,g5c⟩ := hget 5 (by norm_num)
  have hdst : fr+2*W*z+W ≤ scr := by omega
  have hXsrc : ∀ (μ : ℕ → ℤ) (r' : Set ℤ), (∀ y < fr, μ y = mem0 y) → live0 ⊆ r' →
      ∀ t < kk, ∀ i < W, μ (Xb+(t*W+i)) = (Xi t i : ℤ) ∧ ((Xb+(t*W+i) : ℕ) : ℤ) ∈ r' ∧
        Xb+(t*W+i) < lim.space ∧ Xi t i ≤ 1 ∧ Xb+(t*W+i) < fr+2*W*z := by
    intro μ r' h1 h2 t ht i hi
    obtain ⟨a,b,c,e⟩ := hX t ht i hi
    exact ⟨by rw [h1 _ c,a],h2 b,by omega,e,by omega⟩
  unfold h2q3wlRound
  have hbd' : ∀ j, j < 6 → dv (6*z+j) < 2*2^W := fun j hj => hbd _ (by omega)
  -- call 1
  refine IEnds.callI (vals := [(dv (6*z) : ℤ), (dv (6*z+1) : ℤ), (dv (6*z+5) : ℤ),
      ((fr+2*W*z : ℕ) : ℤ), (Xb : ℤ), (W : ℤ), (kk : ℤ), (scr : ℤ)])
    ((h2q3wl_half_imeets (lim := lim) (P := P) (d := d+1) (pDiv := pDiv) (μ := σ.mem) (r := r)
      (mask := dv (6*z)) (nrm := dv (6*z+1)) (u := dv (6*z+5)) (W := W) (kk := kk)
      (dst := fr+2*W*z) (Xb := Xb) (scr := scr) (Xi := Xi) hS hH hBits hPd (by omega)
      (by simpa using hbd' 0 (by norm_num)) (hbd' 1 (by norm_num)) (hbd' 5 (by norm_num))
      (hXsrc σ.mem r iF (by exact iR)) hdst hkW (by omega) hsw hW).mono
      (T' := h2q3wlTh W kk) (by unfold h2q3wlTh; exact le_rfl) (fun _ _ _ h => h)) ?_ (by omega)
    (by dcost) fun ret μ1 r1 ⟨c1,c2,c3⟩ σ1 a30 f1 m1 => ?_
  · refine List.Forall₂.cons (IPR.load (IPR.var i25) (z := dt+6*z) (by omega) g0.1 g0.2.1)
      (List.Forall₂.cons (IPR.load (IPR.addN (IPR.var i25) (IPR.const (n := 1) (by omega))
        (hw _ (by omega))) (z := dt+6*z+1) (by omega) g1a g1b) (List.Forall₂.cons
      (IPR.load (IPR.addN (IPR.var i25) (IPR.const (n := 5) (by omega)) (hw _ (by omega)))
        (z := dt+6*z+5) (by omega) g5a g5b) (List.Forall₂.cons (IPR.var i26) (List.Forall₂.cons
      (IPR.var i24) (List.Forall₂.cons (IPR.var i7) (List.Forall₂.cons (IPR.var i21)
      (List.Forall₂.cons (IPR.var i27) List.Forall₂.nil)))))))
  subst m1
  have lg1 : ∀ y, y ≠ 30 → σ1.loc y = σ.loc y := f1
  have hsm : ∀ y, (y < fr+2*W*z ∨ fr+2*W*z+W ≤ y) → (y < scr ∨ scr+W+W+kk ≤ y) →
      σ1.mem y = σ.mem y := c2
  have hs1 : ∀ y, y < fr → σ1.mem y = mem0 y := fun y hy => by rw [hsm y (by omega) (by omega),iF y hy]
  -- call 2
  refine IEnds.callI (vals := [(dv (6*z+3) : ℤ), (dv (6*z+4) : ℤ), (dv (6*z+2) : ℤ),
      ((fr+2*W*z+W : ℕ) : ℤ), (Xb : ℤ), (W : ℤ), (kk : ℤ), (scr : ℤ)])
    ((h2q3wl_half_imeets (lim := lim) (P := P) (d := d+1) (pDiv := pDiv) (μ := σ1.mem) (r := r1)
      (mask := dv (6*z+3)) (nrm := dv (6*z+4)) (u := dv (6*z+2)) (W := W) (kk := kk)
      (dst := fr+2*W*z+W) (Xb := Xb) (scr := scr) (Xi := Xi) hS hH hBits hPd (by omega)
      (hbd' 3 (by norm_num)) (hbd' 4 (by norm_num)) (hbd' 2 (by norm_num))
      (fun t ht i hi => by
        obtain ⟨a,b,c,e,f⟩ := hXsrc σ1.mem r1 hs1 (iR.trans c3) t ht i hi
        exact ⟨a,b,c,e,by omega⟩) (by omega) hkW (by omega) hsw hW).mono
      (T' := h2q3wlTh W kk) (by unfold h2q3wlTh; exact le_rfl) (fun _ _ _ h => h)) ?_ (by omega)
    (by dcost) fun ret μ2 r2 ⟨d1,d2,d3⟩ σ2 a30' f2 m2 => ?_
  · have r25 : σ1.loc 25 = ((dt+6*z : ℕ) : ℤ) := by rw [lg1 25 (by omega),i25]
    have r26 : σ1.loc 26 = ((fr+2*W*z : ℕ) : ℤ) := by rw [lg1 26 (by omega),i26]
    have r7 : σ1.loc 7 = W := by rw [lg1 7 (by omega),i7]
    have h1m : ∀ j, j < 6 → σ1.mem (dt+6*z+j) = (dv (6*z+j) : ℤ) ∧ ((dt+6*z+j : ℕ) : ℤ) ∈ r1 := by
      intro j hj
      obtain ⟨a,b,c⟩ := hget j hj
      exact ⟨by rw [hsm _ (by omega) (by omega),a],c3 b⟩
    obtain ⟨m3a,m3b⟩ := h1m 3 (by norm_num)
    obtain ⟨m4a,m4b⟩ := h1m 4 (by norm_num)
    obtain ⟨m2a,m2b⟩ := h1m 2 (by norm_num)
    refine List.Forall₂.cons (IPR.load (IPR.addN (IPR.var r25) (IPR.const (n := 3) (by omega))
        (hw _ (by omega))) (z := dt+6*z+3) (by omega) m3a m3b)
      (List.Forall₂.cons (IPR.load (IPR.addN (IPR.var r25) (IPR.const (n := 4) (by omega))
        (hw _ (by omega))) (z := dt+6*z+4) (by omega) m4a m4b) (List.Forall₂.cons
      (IPR.load (IPR.addN (IPR.var r25) (IPR.const (n := 2) (by omega)) (hw _ (by omega)))
        (z := dt+6*z+2) (by omega) m2a m2b) (List.Forall₂.cons (IPR.addN (IPR.var r26)
      (IPR.var r7) (hw _ (by omega))) (List.Forall₂.cons
      (IPR.var (by rw [lg1 24 (by omega),i24])) (List.Forall₂.cons (IPR.var r7)
      (List.Forall₂.cons (IPR.var (by rw [lg1 21 (by omega),i21]))
      (List.Forall₂.cons (IPR.var (by rw [lg1 27 (by omega),i27])) List.Forall₂.nil)))))))
  subst m2
  have lg2 : ∀ y, y ≠ 30 → σ2.loc y = σ.loc y := fun y hy => (f2 y hy).trans (lg1 y hy)
  have hsm2 : ∀ y, (y < fr+2*W*z+W ∨ fr+2*W*z+W+W ≤ y) → (y < scr ∨ scr+W+W+kk ≤ y) →
      σ2.mem y = σ1.mem y := d2
  refine IEnds.setI (z := ((fr+2*W*(z+1) : ℕ) : ℤ)) (IPR.eq (IPR.addN
    (IPR.var (by rw [lg2 26 (by omega),i26])) (IPR.mulN (IPR.var (by rw [lg2 7 (by omega),i7]))
      (IPR.const (n := 2) (by omega)) (hw _ (by omega))) (hw _ (by omega)))
    (by rw [hz1]; push_cast; ring)) (by dcost) fun σ3 a26 f3 m3 => ?_
  refine IEnds.setLP (z := ((dt+6*(z+1) : ℕ) : ℤ)) (IPR.eq (IPR.addN
    (IPR.var (by rw [f3 25 (by omega),lg2 25 (by omega),i25])) (IPR.const (n := 6) (by omega))
    (hw _ (by omega))) (by push_cast; ring)) (by dcost) fun σ4 a25 f4 m4 => ?_
  have hmem4 : σ4.mem = σ2.mem := by rw [m4,m3]
  have lg4 : ∀ y, y ≠ 25 → y ≠ 26 → y ≠ 30 → σ4.loc y = σ.loc y := fun y h1 h2 h3 =>
    (f4 y h1).trans ((f3 y h2).trans (lg2 y h3))
  refine ⟨lg4,by rw [lg4 7 (by omega) (by omega) (by omega),i7],by rw [lg4 21 (by omega) (by omega) (by omega),i21],
    by rw [lg4 22 (by omega) (by omega) (by omega),i22],by rw [lg4 24 (by omega) (by omega) (by omega),i24],
    a25,by rw [f4 26 (by omega),a26],by rw [lg4 27 (by omega) (by omega) (by omega),i27],?_,?_,?_,?_⟩
  · intro y hy
    rw [hmem4,hsm2 y (by omega) (by omega),hsm y (by omega) (by omega),iF y hy]
  · intro z' hz' a ha
    by_cases hzz : z' < z
    · have hlast : 2*W*(z'+1) ≤ 2*W*z := Nat.mul_le_mul_left _ (by omega)
      have hz'1 : 2*W*(z'+1) = 2*W*z'+2*W := by ring
      obtain ⟨t1,t2⟩ := iL z' hzz a ha
      exact ⟨by rw [hmem4,hsm2 _ (by omega) (by omega),hsm _ (by omega) (by omega),t1],
        d3 (c3 t2)⟩
    · have : z' = z := by omega
      subst this
      by_cases haW : a < W
      · obtain ⟨t1,t2⟩ := c1 a haW
        have e : fr+2*W*z'+a = fr+(2*W*z'+a) := by omega
        rw [e] at t1 t2
        refine ⟨?_,d3 t2⟩
        rw [hmem4,hsm2 _ (by omega) (by omega)]
        rw [t1]; unfold h2q3wlLet; rw [if_pos haW]
      · obtain ⟨t1,t2⟩ := d1 (a-W) (by omega)
        have e : fr+2*W*z'+W+(a-W) = fr+(2*W*z'+a) := by omega
        rw [e] at t1 t2
        refine ⟨?_,t2⟩
        rw [hmem4,t1]; unfold h2q3wlLet; rw [if_neg haW]
  · exact iR.trans (c3.trans d3)
  · intro y h25 h26 h29 h30
    rw [lg4 y h25 h26 h30]; exact iσ y h25 h26 h29 h30

set_option maxHeartbeats 8000000 in
theorem h2q3wl_loop_iends {pHalf pBits pDiv : ℕ} {mem0 : ℕ → ℤ} {live0 : Set ℤ}
    {W kk N fr dt Xb scr : ℕ} {Xi : ℕ → ℕ → ℕ} {dv : ℕ → ℕ} {σ0 : State} (hS : Std lim)
    (hH : P[pHalf]? = some (h2q3wlHalf pBits)) (hBits : P[pBits]? = some (h2q3wlBits pDiv))
    (hPd : P[pDiv]? = some h2q3sDivBody) (hd : d+2 < lim.depth)
    (hF : H2Q3WLStat lim mem0 live0 W kk N fr dt Xb scr Xi dv) (hN : N ≤ lim.space)
    {σ : State} {r : Set ℤ} (hI : H2Q3WLInv mem0 live0 W kk N fr dt Xb scr Xi dv σ0 0 σ r) :
    IEnds lim P d (Stmt.for 29 (v 22) (h2q3wlRound pHalf)) σ r (N*(2*h2q3wlTh W kk+320)+20)
      fun σ' r' => H2Q3WLInv mem0 live0 W kk N fr dt Xb scr Xi dv σ0 N σ' r' := by
  have hNw : (N : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hN) hF.hsw
  refine IEnds.for (fun z σ' r' => H2Q3WLInv mem0 live0 W kk N fr dt Xb scr Xi dv σ0 z σ' r') N
    (2*h2q3wlTh W kk+300) ?_ ?_ ?_ ?_ hNw (by simp only [Expr.cost]; nlinarith)
  · obtain ⟨i7,i21,i22,i24,i25,i26,i27,iF,iL,iR,iσ⟩ := hI
    refine ⟨by simpa [Function.update_apply] using i7,by simpa [Function.update_apply] using i21,
      by simpa [Function.update_apply] using i22,by simpa [Function.update_apply] using i24,
      by simpa [Function.update_apply] using i25,by simpa [Function.update_apply] using i26,
      by simpa [Function.update_apply] using i27,iF,iL,iR,fun y h25 h26 h29 h30 => by simpa [Function.update_apply,h29] using iσ y h25 h26 h29 h30⟩
  · intro z σ' r' hz h29 hI'
    refine (h2q3wl_round_iends hS hH hBits hPd hd hF hz hI').mono le_rfl ?_
    rintro σ'' r'' ⟨hl,hI''⟩
    obtain ⟨i7,i21,i22,i24,i25,i26,i27,iF,iL,iR,iσ⟩ := hI''
    refine ⟨by rw [hl 29 (by omega) (by omega) (by omega),h29],i7,i21,i22,i24,?_,?_,i27,iF,iL,iR,fun y h25 h26 h29 h30 => by simpa [Function.update_apply,h29] using iσ y h25 h26 h29 h30⟩
    · simpa [Function.update_apply] using i25
    · simpa [Function.update_apply] using i26
  · intro σ' r' h29 hI'
    exact hI'
  · intro z σ' r' hz h29 hI'
    exact ⟨trivial,by simp only [Expr.val]; exact hI'.2.2.1,trivial⟩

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
# H2 / Q3, a2' words, letters: the register preludes and the record stores
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run1

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem h2q3wl_pre_iends {σ : State} {r0 : Set ℤ} {r r₁ ctx rc : ℕ} (h1 : σ.loc 1 = r)
    (m1 : σ.mem (r+1) = r₁) (m2 : σ.mem (r+2) = rc) (n1 : σ.mem (r₁+1) = ctx)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ r0) (l2 : ((r+2 : ℕ) : ℤ) ∈ r0) (k1 : ((r₁+1 : ℕ) : ℤ) ∈ r0)
    (hsp : r+2 < lim.space) (hsp1 : r₁+1 < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wlPre σ r0 80 fun σ' r' =>
      σ'.loc 3 = r₁ ∧ σ'.loc 4 = ctx ∧ σ'.loc 5 = rc ∧
      (∀ y, y ≠ 3 → y ≠ 4 → y ≠ 5 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r0 := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wlPre
  refine IEnds.setI (z := (r₁ : ℤ)) (IPR.load (IPR.addN (IPR.var h1) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega))) (by omega) m1 l1) (by dcost) fun σ1 a3 f1 e1 => ?_
  refine IEnds.setI (z := (ctx : ℤ)) (IPR.load (IPR.addN (IPR.var a3) (IPR.const (hw 1 (by omega)))
    (hw _ (by omega))) (by omega) (by rw [e1,n1]) k1) (by dcost) fun σ2 a4 f2 e2 => ?_
  refine IEnds.setLP (z := (rc : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [f2 1 (by omega),f1 1 (by omega),h1]))
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (by omega) (by rw [e2,e1,m2]) l2)
    (by dcost) fun σ3 a5 f3 e3 => ?_
  refine ⟨by rw [f3 3 (by omega),f2 3 (by omega),a3],by rw [f3 4 (by omega),a4],a5,
    fun y h3 h4 h5 => by rw [f3 y h5,f2 y h4,f1 y h3],by rw [e3,e2,e1],rfl⟩

set_option maxHeartbeats 8000000 in
theorem h2q3wl_mid_iends {σ : State} {r0 : Set ℤ} {r fr rc Mi W len mat dt : ℕ} (h1 : σ.loc 1 = r)
    (h2 : σ.loc 2 = fr) (h5 : σ.loc 5 = rc) (h6 : σ.loc 6 = Mi) (h7 : σ.loc 7 = W)
    (h11 : σ.loc 11 = len) (hMW : Mi ≤ W) (m6 : σ.mem (rc+6) = mat) (m3 : σ.mem (r+3) = dt)
    (l6 : ((rc+6 : ℕ) : ℤ) ∈ r0) (l3 : ((r+3 : ℕ) : ℤ) ∈ r0)
    (hsp : rc+6 < lim.space) (hsp1 : r+3 < lim.space)
    (hbig : fr+len*(W*2+1)*(W*2)+W*3 ≤ lim.space) (hmat : mat+Mi*W ≤ lim.space)
    (hfr : fr ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word)
    (hlen : len*(W*2+1) ≤ lim.space) (hW2 : W*2 ≤ lim.space) :
    IEnds lim P d h2q3wlMid σ r0 200 fun σ' r' =>
      σ'.loc 21 = ((W-Mi : ℕ) : ℤ) ∧ σ'.loc 22 = ((len*(W*2+1) : ℕ) : ℤ) ∧ σ'.loc 23 = mat ∧
      σ'.loc 24 = ((mat+Mi*W : ℕ) : ℤ) ∧ σ'.loc 25 = dt ∧ σ'.loc 26 = fr ∧
      σ'.loc 27 = ((fr+len*(W*2+1)*(W*2) : ℕ) : ℤ) ∧
      σ'.loc 28 = ((fr+len*(W*2+1)*(W*2)+W*3 : ℕ) : ℤ) ∧
      (∀ y, y < 21 ∨ 28 < y → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r0 := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hone : ∀ n : ℕ, n ≤ 100 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h100
  have hMWw : Mi*W ≤ lim.space := by omega
  have hN2 : len*(W*2+1)*(W*2) ≤ lim.space := by omega
  have hW3 : W*3 ≤ lim.space := by omega
  unfold h2q3wlMid
  refine IEnds.setI (z := ((W-Mi : ℕ) : ℤ)) (IPR.subN (IPR.var h7) (IPR.var h6) hMW (hw _ (by omega)))
    (by dcost) fun σ1 a21 f1 e1 => ?_
  have F1 : ∀ y, y ≠ 21 → σ1.loc y = σ.loc y := f1
  refine IEnds.setI (z := ((len*(W*2+1) : ℕ) : ℤ)) (IPR.mulN (IPR.var (by rw [F1 11 (by omega),h11]))
    (IPR.addN (IPR.mulN (IPR.var (by rw [F1 7 (by omega),h7])) (IPR.const (n := 2) (by omega))
      (hw _ (by omega))) (IPR.const (n := 1) (by omega)) (hw _ (by omega))) (hw _ (by omega)))
    (by dcost) fun σ2 a22 f2 e2 => ?_
  have F2 : ∀ y, y ≠ 21 → y ≠ 22 → σ2.loc y = σ.loc y := fun y h1' h2' => (f2 y h2').trans (F1 y h1')
  refine IEnds.setI (z := (mat : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [F2 5 (by omega) (by omega),h5]))
    (IPR.const (n := 6) (by omega)) (hw _ (by omega))) (by omega) (by rw [e2,e1,m6]) l6)
    (by dcost) fun σ3 a23 f3 e3 => ?_
  have F3 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → σ3.loc y = σ.loc y := fun y h1' h2' h3' =>
    (f3 y h3').trans (F2 y h1' h2')
  refine IEnds.setI (z := ((mat+Mi*W : ℕ) : ℤ)) (IPR.addN (IPR.var a23) (IPR.mulN
    (IPR.var (by rw [F3 6 (by omega) (by omega) (by omega),h6]))
    (IPR.var (by rw [F3 7 (by omega) (by omega) (by omega),h7])) (hw _ (by omega)))
    (hw _ (by omega))) (by dcost) fun σ4 a24 f4 e4 => ?_
  have F4 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → σ4.loc y = σ.loc y := fun y h1' h2' h3' h4' =>
    (f4 y h4').trans (F3 y h1' h2' h3')
  refine IEnds.setI (z := (dt : ℤ)) (IPR.load (IPR.addN (IPR.var (by rw [F4 1 (by omega) (by omega) (by omega) (by omega),h1]))
    (IPR.const (n := 3) (by omega)) (hw _ (by omega))) (by omega) (by rw [e4,e3,e2,e1,m3]) l3)
    (by dcost) fun σ5 a25 f5 e5 => ?_
  have F5 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → σ5.loc y = σ.loc y :=
    fun y h1' h2' h3' h4' h5' => (f5 y h5').trans (F4 y h1' h2' h3' h4')
  refine IEnds.setI (z := (fr : ℤ)) (IPR.var (by rw [F5 2 (by omega) (by omega) (by omega) (by omega) (by omega),h2]))
    (by dcost) fun σ6 a26 f6 e6 => ?_
  have F6 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → y ≠ 26 → σ6.loc y = σ.loc y :=
    fun y h1' h2' h3' h4' h5' h6' => (f6 y h6').trans (F5 y h1' h2' h3' h4' h5')
  refine IEnds.setI (z := ((fr+len*(W*2+1)*(W*2) : ℕ) : ℤ)) (IPR.addN (IPR.var (by
      rw [f6 2 (by omega),F5 2 (by omega) (by omega) (by omega) (by omega) (by omega),h2]))
    (IPR.mulN (IPR.var (by rw [f6 22 (by omega),f5 22 (by omega),f4 22 (by omega),f3 22 (by omega),a22]))
      (IPR.mulN (IPR.var (by rw [F6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h7]))
      (IPR.const (n := 2) (by omega)) (hw _ (by omega))) (hw _ (by omega))) (hw _ (by omega)))
    (by dcost) fun σ7 a27 f7 e7 => ?_
  have F7 : ∀ y, y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 25 → y ≠ 26 → y ≠ 27 → σ7.loc y = σ.loc y :=
    fun y h1' h2' h3' h4' h5' h6' h7' => (f7 y h7').trans (F6 y h1' h2' h3' h4' h5' h6')
  refine IEnds.setLP (z := ((fr+len*(W*2+1)*(W*2)+W*3 : ℕ) : ℤ)) (IPR.addN (IPR.var a27)
    (IPR.mulN (IPR.var (by rw [F7 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),h7]))
      (IPR.const (n := 3) (by omega)) (hw _ (by omega))) (hw _ (by omega)))
    (by dcost) fun σ8 a28 f8 e8 => ?_
  have F8 : ∀ y, y < 21 ∨ 28 < y → σ8.loc y = σ.loc y := fun y hy =>
    (f8 y (by omega)).trans (F7 y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,a28,F8,?_,rfl⟩
  · rw [f8 21 (by omega),f7 21 (by omega),f6 21 (by omega),f5 21 (by omega),f4 21 (by omega),
      f3 21 (by omega),f2 21 (by omega),a21]
  · rw [f8 22 (by omega),f7 22 (by omega),f6 22 (by omega),f5 22 (by omega),f4 22 (by omega),
      f3 22 (by omega),a22]
  · rw [f8 23 (by omega),f7 23 (by omega),f6 23 (by omega),f5 23 (by omega),f4 23 (by omega),a23]
  · rw [f8 24 (by omega),f7 24 (by omega),f6 24 (by omega),f5 24 (by omega),a24]
  · rw [f8 25 (by omega),f7 25 (by omega),f6 25 (by omega),a25]
  · rw [f8 26 (by omega),f7 26 (by omega),a26]
  · rw [f8 27 (by omega),a27]
  · rw [e8,e7,e6,e5,e4,e3,e2,e1]

set_option maxHeartbeats 8000000 in
theorem h2q3wl_stores_iends {σ : State} {r0 : Set ℤ} {R r₁ fr rc : ℕ} (h28 : σ.loc 28 = R)
    (h3 : σ.loc 3 = r₁) (h2 : σ.loc 2 = fr) (h5 : σ.loc 5 = rc)
    (hsp : R+4 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) (h100 : (100 : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3wlStores σ r0 100 fun σ' r' =>
      σ'.loc 0 = R ∧ (∀ y < R, σ'.mem y = σ.mem y) ∧
      Seg σ'.mem R [((R+4 : ℕ) : ℤ),(r₁ : ℤ),(fr : ℤ),(rc : ℤ)] ∧
      oracleLightDenseSpan r' R 4 ∧ r0 ⊆ r' := by
  have hw : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  unfold h2q3wlStores
  refine IEnds.storeI (b := R) (z := ((R+4 : ℕ) : ℤ)) (IPR.var h28) (IPR.addN (IPR.var h28)
    (IPR.const (hw 4 (by omega))) (hw _ (by omega))) (by omega) (by dcost) fun σ1 l1' mb1 mo1 => ?_
  have hl1 : ∀ y, σ1.loc y = σ.loc y := fun y => by rw [l1']
  refine IEnds.storeI (b := R+1) (z := (r₁ : ℤ)) (IPR.addN (IPR.var (by rw [hl1,h28]))
    (IPR.const (hw 1 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl1,h3]))
    (by omega) (by dcost) fun σ2 l2 mb2 mo2 => ?_
  have hl2 : ∀ y, σ2.loc y = σ.loc y := fun y => by rw [l2,hl1]
  refine IEnds.storeI (b := R+2) (z := (fr : ℤ)) (IPR.addN (IPR.var (by rw [hl2,h28]))
    (IPR.const (hw 2 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl2,h2]))
    (by omega) (by dcost) fun σ3 l3 mb3 mo3 => ?_
  have hl3 : ∀ y, σ3.loc y = σ.loc y := fun y => by rw [l3,hl2]
  refine IEnds.storeI (b := R+3) (z := (rc : ℤ)) (IPR.addN (IPR.var (by rw [hl3,h28]))
    (IPR.const (hw 3 (by omega))) (hw _ (by omega))) (IPR.var (by rw [hl3,h5]))
    (by omega) (by dcost) fun σ4 l4 mb4 mo4 => ?_
  have hl4 : ∀ y, σ4.loc y = σ.loc y := fun y => by rw [l4,hl3]
  refine IEnds.setLP (z := (R : ℤ)) (IPR.var (by rw [hl4,h28])) (by dcost) fun σ5 a0 f5 e5 => ?_
  refine ⟨a0,fun y hy => ?_,fun i hi => ?_,fun i h0 h1' => ?_,fun z hz => ?_⟩
  · rw [e5,mo4 y (by omega),mo3 y (by omega),mo2 y (by omega),mo1 y (by omega)]
  · have : i < 4 := by simpa using hi
    interval_cases i
    · show σ5.mem R = _
      rw [e5,mo4 _ (by omega),mo3 _ (by omega),mo2 _ (by omega),mb1]; rfl
    · rw [e5,mo4 _ (by omega),mo3 _ (by omega),mb2]; rfl
    · rw [e5,mo4 _ (by omega),mb3]; rfl
    · rw [e5,mb4]; rfl
  · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have : j < 4 := by exact_mod_cast h1'
    simp only [Set.mem_insert_iff]
    push_cast
    interval_cases j <;> simp <;> omega
  · simp only [Set.mem_insert_iff]; tauto

end Run1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Run2

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The time of the body. -/
def h2q3wlTime (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : ℕ :=
  (60*pcW x hp+50*x.n+200)+(80+200+100+100)+
    (x.len*(2*pcW x hp+1)*(2*h2q3wlTh (pcW x hp) (outer x hp)+320)+20)

set_option maxHeartbeats 16000000 in
theorem h2q3wl_run {pHalf pBits pDiv pClog pCeil : ℕ} (hH : P[pHalf]? = some (h2q3wlHalf pBits))
    (hBits : P[pBits]? = some (h2q3wlBits pDiv)) (hPd : P[pDiv]? = some h2q3sDivBody)
    (hClog : P[pClog]? = some pcClog4Body) (hCeil : P[pCeil]? = some pcCeilBody)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d+2 < lim.depth) {b r fr r₁ ctx rc dt mat : ℕ}
    {mem0 : ℕ → ℤ} {live : Set ℤ}
    (m1 : mem0 (r+1) = r₁) (m2 : mem0 (r+2) = rc) (m3 : mem0 (r+3) = dt)
    (m4 : mem0 (rc+4) = (pcB x hp : ℤ)) (m6 : mem0 (rc+6) = mat) (n1 : mem0 (r₁+1) = ctx)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live) (l3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (l4 : ((rc+4 : ℕ) : ℤ) ∈ live) (l6 : ((rc+6 : ℕ) : ℤ) ∈ live) (k1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (k0 : ((ctx : ℕ) : ℤ) ∈ live) (k5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (k6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (hsp : ctx+6 < lim.space) (hsp1 : rc+6 < lim.space) (hsp2 : r₁+1 < lim.space)
    (hsp3 : r+3 < lim.space) (hmat : mat+mid x hp*pcW x hp ≤ lim.space)
    (hNsp : x.len*(2*pcW x hp+1) ≤ lim.space) (hlen : 0 < x.len)
    (hF : H2Q3WLStat lim mem0 live (pcW x hp) (outer x hp) (x.len*(2*pcW x hp+1)) fr dt
      (mat+mid x hp*pcW x hp) (fr+2*pcW x hp*(x.len*(2*pcW x hp+1))) (h2q3wXi x hp)
      (h2q3wDecVal x hp source hn)) :
    IEnds lim P d (h2q3wlBody pHalf pClog pCeil) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live
      (h2q3wlTime x hp) fun σ' r' =>
      σ'.loc 0 = ((fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp : ℕ) : ℤ) ∧
      (∀ z < fr, σ'.mem z = mem0 z) ∧
      Seg σ'.mem (fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp)
        [((fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp+4 : ℕ) : ℤ),(r₁ : ℤ),(fr : ℤ),(rc : ℤ)] ∧
      oracleLightDenseSpan r' (fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp) 4 ∧ live ⊆ r' ∧
      ∀ z < x.len*(2*pcW x hp+1), ∀ a < 2*pcW x hp, σ'.mem (fr+(2*pcW x hp*z+a)) =
        ((h2q3wlLet (pcW x hp) (outer x hp) (h2q3wXi x hp) (h2q3wDecVal x hp source hn) z a : ℕ) : ℤ) ∧
        ((fr+(2*pcW x hp*z+a) : ℕ) : ℤ) ∈ r' := by
  have h100 : (100 : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    calc (100 : ℤ) ≤ 2^132 := by norm_num
      _ ≤ (2*x.n : ℤ)^132 := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ 2*x.n)) _
  have hS : Std lim := ⟨hF.hsw,h100⟩
  have hsw := hF.hsw
  obtain ⟨-,hWM,hMW,-,-,hsp2',-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hmp : mid x hp+outer x hp = pcW x hp := by simp only [pcW] <;> omega
  have hspF := hF.hsp
  have hscr := hF.hscr
  have hq : x.len*(pcW x hp*2+1)*(pcW x hp*2) = 2*pcW x hp*(x.len*(2*pcW x hp+1)) := by ring
  unfold h2q3wlBody
  refine IEnds.thenI 80 (h2q3wl_pre_iends (σ := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩) (r := r)
    (r₁ := r₁) (ctx := ctx) (rc := rc) (by simp [frame]) (by simpa using m1) (by simpa using m2)
    (by simpa using n1) l1 l2 k1 (by omega) hsp2 hsw h100) (by unfold h2q3wlTime; omega) ?_
  rintro σ1 r1 ⟨a3,a4,a5,F1,e1,er⟩
  subst er
  have hmem1 : σ1.mem = mem0 := e1
  refine IEnds.thenI (60*pcW x hp+50*x.n+200) (h2q3wc_partB_iends hClog hCeil hn hs hFit hWord
    (by omega) (σ := σ1) a4 a5 (by rw [hmem1]; exact c0) (by rw [hmem1]; exact c5)
    (by rw [hmem1]; exact c6) (by rw [hmem1]; exact m4) k0 k5 k6 l4 (by omega) (by omega) hsw)
    (by unfold h2q3wlTime; omega) ?_
  rintro σ2 r2 ⟨b6,b7,b10,b11,Fb,eb,sb⟩
  have hmem2 : σ2.mem = mem0 := by rw [eb,hmem1]
  have G2 : ∀ y, y < 3 → σ2.loc y = (⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ : State).loc y :=
    fun y hy => by rw [Fb y (by omega),F1 y (by omega) (by omega) (by omega)]
  have g1 : σ2.loc 1 = r := by rw [G2 1 (by omega)]; simp [frame]
  have g2 : σ2.loc 2 = fr := by rw [G2 2 (by omega)]; simp [frame]
  have g3 : σ2.loc 3 = r₁ := by rw [Fb 3 (by omega),a3]
  have g5 : σ2.loc 5 = rc := by rw [Fb 5 (by omega),a5]
  have hNeq : x.len*(pcW x hp*2+1) = x.len*(2*pcW x hp+1) := by ring
  refine IEnds.thenI 200 (h2q3wl_mid_iends (σ := σ2) (r0 := r2) (r := r) (fr := fr) (rc := rc)
    (Mi := mid x hp) (W := pcW x hp) (len := x.len) (mat := mat) (dt := dt) g1 g2 g5 b6 b7 b11 hMW
    (by rw [hmem2]; exact m6) (by rw [hmem2]; exact m3) (sb l6) (sb l3) hsp1 hsp3
    (by rw [hq]; omega) hmat (by omega) hsw h100 (by rw [hNeq]; exact hNsp) (by omega))
    (by unfold h2q3wlTime; omega) ?_
  rintro σ3 r3 ⟨c21,c22,c23,c24,c25,c26,c27,c28,F3,eq3,er3⟩
  subst er3
  have hmem3 : σ3.mem = mem0 := by rw [eq3,hmem2]
  have hI0 : H2Q3WLInv mem0 r1 (pcW x hp) (outer x hp) (x.len*(2*pcW x hp+1)) fr dt
      (mat+mid x hp*pcW x hp) (fr+2*pcW x hp*(x.len*(2*pcW x hp+1))) (h2q3wXi x hp)
      (h2q3wDecVal x hp source hn) σ3 0 σ3 r3 := by
    refine ⟨by rw [F3 7 (by omega),b7],by rw [c21,← hOut],by rw [c22,hNeq],c24,by rw [c25]; simp,
      by rw [c26]; simp,by rw [c27,hq],fun y hy => by rw [hmem3],fun z' hz' => by omega,
      sb,fun y _ _ _ _ => rfl⟩
  refine IEnds.thenI (x.len*(2*pcW x hp+1)*(2*h2q3wlTh (pcW x hp) (outer x hp)+320)+20)
    (h2q3wl_loop_iends hS hH hBits hPd hD hF hNsp hI0) (by unfold h2q3wlTime; omega) ?_
  rintro σ4 r4 ⟨j7,j21,j22,j24,j25,j26,j27,jF,jL,jR,jσ⟩
  have h28 : σ4.loc 28 = ((fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp : ℕ) : ℤ) := by
    rw [jσ 28 (by omega) (by omega) (by omega) (by omega),c28,hq,Nat.mul_comm (pcW x hp) 3]
  have h3 : σ4.loc 3 = r₁ := by rw [jσ 3 (by omega) (by omega) (by omega) (by omega),F3 3 (by omega),g3]
  have h2 : σ4.loc 2 = fr := by rw [jσ 2 (by omega) (by omega) (by omega) (by omega),F3 2 (by omega),g2]
  have h5 : σ4.loc 5 = rc := by rw [jσ 5 (by omega) (by omega) (by omega) (by omega),F3 5 (by omega),g5]
  refine (h2q3wl_stores_iends (σ := σ4) (r0 := r4) h28 h3 h2 h5 (by omega) hsw h100).mono
    (by unfold h2q3wlTime; omega) ?_
  rintro σ' r' ⟨o0,okeep,oseg,ospan,osub⟩
  refine ⟨o0,fun z hz => by rw [okeep z (by omega),jF z hz],oseg,ospan,jR.trans osub,
    fun z hz a ha => ?_⟩
  have hlast : 2*pcW x hp*(z+1) ≤ 2*pcW x hp*(x.len*(2*pcW x hp+1)) := Nat.mul_le_mul_left _ hz
  have hz1 : 2*pcW x hp*(z+1) = 2*pcW x hp*z+2*pcW x hp := by ring
  obtain ⟨t1,t2⟩ := jL z hz a ha
  exact ⟨by rw [okeep _ (by omega),t1],osub t2⟩


end Run2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the arithmetic facts the stage needs
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The catalog masks are below `2^W`. -/
theorem h2q3wl_mask_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (rk : ℕ) :
    h2q3wMaskOf x hp rk < 2^pcW x hp := by
  obtain ⟨-,-,hm,-⟩ := l2wp_mskFacts x hp
  unfold h2q3wMaskOf
  by_cases h : rk/4^outer x hp < pcB x hp
  · have := (hm _ h).1
    simp only [l2wpGeoOf,l2wSorted] at this
    rw [List.getD_eq_getElem?_getD]
    exact this
  · have hl : ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map
        selectorPhysicalGoodMask).sort.length ≤ rk/4^outer x hp := by
      rw [Finset.length_sort,Finset.card_map]; exact not_lt.mp h
    rw [List.getD_eq_default _ _ hl]
    exact Nat.two_pow_pos _

/-- Every decoded value is below `2·2^W`. -/
theorem h2q3wl_dv_lt (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (c : ℕ) : h2q3wDecVal x hp source hn c < 2*2^pcW x hp := by
  have hk : outer x hp ≤ pcW x hp := by simp only [pcW]; omega
  have h2k : 2^outer x hp ≤ 2^pcW x hp := Nat.pow_le_pow_right (by norm_num) hk
  have h4k : 4^outer x hp = 2^outer x hp*2^outer x hp := by rw [← mul_pow]; norm_num
  have hp2 : 0 < 2^outer x hp := Nat.two_pow_pos _
  have hq : ∀ rk : ℕ, rk%4^outer x hp/2^outer x hp < 2*2^pcW x hp := fun rk => by
    have : rk%4^outer x hp < 4^outer x hp := Nat.mod_lt _ (by positivity)
    have h3 : rk%4^outer x hp/2^outer x hp < 2^outer x hp := by
      rw [Nat.div_lt_iff_lt_mul hp2,← h4k]; exact this
    omega
  have ht : ∀ rk : ℕ, rk%2^outer x hp < 2*2^pcW x hp := fun rk => by
    have := Nat.mod_lt rk hp2; omega
  have hm : ∀ rk : ℕ, h2q3wMaskOf x hp rk < 2*2^pcW x hp := fun rk => by
    have := h2q3wl_mask_lt x hp rk; omega
  unfold h2q3wDecVal
  split_ifs with h
  · simp only []
    split <;> first | exact hm _ | exact hq _ | exact ht _
  · exact by positivity

/-- The loop's letter is the letter formula. -/
theorem h2q3wl_let_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n)
    (z : Fin (x.len*runs x hp)) (a : ℕ) :
    h2q3wlLet (mid x hp+outer x hp) (outer x hp) (h2q3wXi x hp) (h2q3wDecVal x hp source hn) z.val a =
      h2q3wLetterAt x hp source hn z a := by
  have hz := z.isLt
  have e0 : (6*z.val)/6 = z.val := by omega
  have e1 : (6*z.val+1)/6 = z.val := by omega
  have e2 : (6*z.val+2)/6 = z.val := by omega
  have e3 : (6*z.val+3)/6 = z.val := by omega
  have e4 : (6*z.val+4)/6 = z.val := by omega
  have e5 : (6*z.val+5)/6 = z.val := by omega
  have f0 : (6*z.val)%6 = 0 := by omega
  have f1 : (6*z.val+1)%6 = 1 := by omega
  have f2 : (6*z.val+2)%6 = 2 := by omega
  have f3 : (6*z.val+3)%6 = 3 := by omega
  have f4 : (6*z.val+4)%6 = 4 := by omega
  have f5 : (6*z.val+5)%6 = 5 := by omega
  unfold h2q3wlLet h2q3wLetterAt
  simp only [h2q3wDecVal,e0,e1,e2,e3,e4,e5,f0,f1,f2,f3,f4,f5,hz,dite_true]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, letters: the time and space bounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The pure arithmetic of the time bound. -/
theorem h2q3wl_time_aux (len L W kk n c : ℕ) (hW : W ≤ 11*L) (hL : 1 ≤ L) (hk : kk ≤ W)
    (hn : n ≤ len) (hc : 1 ≤ c) :
    (60*W+50*n+200)+(80+200+100+100)+
      (len*(2*W+1)*(2*h2q3wlTh W kk+320)+20) ≤ 2000000*((len+1)*(L^3*c)) := by
  have hL2 : L ≤ L^2 := by nlinarith
  have hL3 : L^2 ≤ L^3 := by nlinarith [Nat.mul_le_mul_left (L^2) hL]
  have h1 : 1 ≤ L^2 := by nlinarith
  have hWW : W*W ≤ 121*L^2 := by nlinarith [Nat.mul_le_mul hW hW]
  have hWk : W*kk ≤ W*W := Nat.mul_le_mul_left _ hk
  have hTh : h2q3wlTh W kk ≤ 35400*L^2 := by
    unfold h2q3wlTh; nlinarith
  have hN : len*(2*W+1) ≤ len*(23*L) := Nat.mul_le_mul_left _ (by omega)
  have hT2 : 2*h2q3wlTh W kk+320 ≤ 71120*L^2 := by omega
  have hprod : len*(2*W+1)*(2*h2q3wlTh W kk+320) ≤ len*(23*L)*(71120*L^2) :=
    Nat.mul_le_mul hN hT2
  have hexp : len*(23*L)*(71120*L^2) = 1635760*(len*L^3) := by ring
  have hlenL : len ≤ len*L^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have hA : 60*W+50*n+200+(80+200+100+100) ≤ 1360*L^3+50*(len*L^3) := by nlinarith
  have hfin : (len+1)*L^3 ≤ (len+1)*(L^3*c) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hc)
  have hexp2 : (len+1)*L^3 = len*L^3+L^3 := by ring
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
# H2 / Q3, a2' words, letters: the stage `frontierH2Q3WW_letters`

`frontierH2Q3WW_letters_done : type_of% @frontierH2Q3WW_letters`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def h2q3wlNeed (pars : List ℕ) : Need := { word := 0, cells := polyBound 40 7 pars, depth := 3 }

theorem h2q3wlNeed_poly : PolyNeedN h2q3wlNeed := by
  refine ⟨40,7,fun pars => ⟨Nat.zero_le _,le_rfl,?_⟩⟩
  have := h2Q_polyBound_ge 40 7 pars
  show 3 ≤ _; omega

theorem h2q3wl_len_ge {x : OracleInst} (hn : 0 < x.n) (hs : 1 ≤ x.s) : x.n ≤ x.len := by
  show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
  have h1 : 1 ≤ (x.n+x.s-1)/x.s := by
    rw [Nat.le_div_iff_mul_le (by omega)]; omega
  calc x.n ≤ 1*(x.n*x.n) := by nl_lite
    _ ≤ _ := Nat.mul_le_mul_right _ h1

/-- The time bound. -/
theorem h2q3wl_time_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    h2q3wlTime x hp ≤ 2000000*((x.len+1)*((Nat.log 2 x.n+mid x hp+1)^3*
      lowChannelCount (mid x hp))) := by
  obtain ⟨hMid,hWM,hMW,-,-,-,-,-⟩ := pcLayout_size x hp hn hs hFit
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hmp : mid x hp+outer x hp = pcW x hp := by simp only [pcW] <;> omega
  have := h2q3wl_time_aux x.len (Nat.log 2 x.n+mid x hp+1) (pcW x hp) (outer x hp) x.n
    (lowChannelCount (mid x hp)) (by omega) (by omega) (by omega) (h2q3wl_len_ge hn hs)
    (lowChannelCount_pos _)
  exact this

/-- The space bound. -/
theorem h2q3wl_space_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp+4 ≤ polyBound 40 7 (foldedScratchOracleTask.pars x) ∧
      x.len*(2*pcW x hp+1) ≤ polyBound 40 7 (foldedScratchOracleTask.pars x) := by
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hlen3 := h2q3wr_len_le hn hs
  have hWn : pcW x hp < 65536*x.n^2 + 1 := by
    have : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    omega
  have hrunsX : 2*pcW x hp+1 ≤ 131073*x.n^2 := by
    have : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    omega
  have hNle : x.len*(2*pcW x hp+1) ≤ 131073*x.n^5 := by
    calc x.len*(2*pcW x hp+1) ≤ x.n^3*(131073*x.n^2) := Nat.mul_le_mul hlen3 hrunsX
      _ = 131073*x.n^5 := by ring
  set pars := foldedScratchOracleTask.pars x with hpars
  have hQ : x.n+1 ≤ (pars.map (·+1)).prod := h2q3wr_get_le pars 0
  have hn7 : 1 ≤ x.n^7 := Nat.one_le_pow _ _ hn
  have hn27 : x.n^2 ≤ x.n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have hn57 : x.n^5 ≤ x.n^7 := Nat.pow_le_pow_right hn (by norm_num)
  have hprod : 2*pcW x hp*(x.len*(2*pcW x hp+1)) ≤ 2*(65536*x.n^2)*(131073*x.n^5) :=
    Nat.mul_le_mul (by omega) hNle
  have hexp : 2*(65536*x.n^2)*(131073*x.n^5) = 17180000256*x.n^7 := by ring
  have hQ7 : x.n^7 ≤ ((pars.map (·+1)).prod)^7 := Nat.pow_le_pow_left (by omega) 7
  unfold polyBound
  generalize ((pars.map (·+1)).prod)^7 = Q7 at hQ7 ⊢
  constructor <;> omega

set_option maxHeartbeats 16000000 in
theorem h2q3wl_stage (ps : PlanStage) : Nonempty (H2QStage (H2Q3WDec ps) (H2Q3WWords ps)) := by
  obtain ⟨Cenv,Nenv,hEnv⟩ := l2LayEnv_le 3
  refine ⟨{
    lib := h2q3wlLib
    entry := 0
    K := 2000000*Cenv+200
    N := Nenv
    g := fun pars => 2000000*l2LayEnv 3 pars+200
    need := h2q3wlNeed
    need_poly := h2q3wlNeed_poly
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hOk
  obtain ⟨hE,hH,hBits,hPd,hClog,hCeil⟩ := h2q3wlLib_get hInst
  have hDec := hPre
  obtain ⟨r₁,rc,frc,dt,hHead,hfrc,hCat,hTab⟩ := hPre
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hCat' := hCat
  obtain ⟨rc₁,pl,pr,nG,cat,mat,rkL,rkR,hHeadC,hnG,hTc,hMat,hMatL,hMatB,hL,hR,hPlT,hPrT⟩ := hCat
  obtain ⟨frc₁,hSegC,hSpanC,hfrc₁,hrfrc,hRedC⟩ := hHeadC
  have hRed' := hRed
  obtain ⟨ctx,red,hSegR,hSpanR,hctx,hr₁,⟨fr0,stop,hPI⟩,-⟩ := hRed'
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  set pars := foldedScratchOracleTask.pars x with hpars
  have hs : 1 ≤ x.s := hIn.pre.2.1
  have hFit := hIn.guard.2
  have hWord : (2*x.n : ℤ)^132 ≤ lim.word := hIn.word
  obtain ⟨-,hWM,hMW,-,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  have hsw : (lim.space : ℤ) ≤ lim.word := hOk.space
  have hCells : fr+polyBound 40 7 pars ≤ lim.space := hOk.cells
  have hD : d+2 < lim.depth := by have := hOk.depth; simp only [h2q3wlNeed] at this; omega
  have hOut : outer x hp = pcW x hp-mid x hp := by simp only [pcW]; omega
  have hmp : mid x hp+outer x hp = pcW x hp := by simp only [pcW] <;> omega
  have hruns : runs x hp = 2*pcW x hp+1 := by simp only [runs] <;> omega
  have hlen : 0 < x.len := by
    show 0 < (x.n+x.s-1)/x.s*(x.n*x.n)
    exact Nat.mul_pos (Nat.div_pos (by omega) (by omega)) (Nat.mul_pos hn hn)
  obtain ⟨hsc1,hsc2⟩ := h2q3wl_space_le (hp := hp) hn hs hFit
  rw [← hpars] at hsc1 hsc2
  have hrfr' : r+6 ≤ fr := by simpa using hrfr
  have hrfrc' : rc+9 ≤ frc := by simpa using hrfrc
  have hfrsp : fr ≤ lim.space := by omega
  -- the records
  have m1 : mem (r+1) = r₁ := by simpa using hSeg 1 (by simp)
  have m2 : mem (r+2) = rc := by simpa using hSeg 2 (by simp)
  have m3 : mem (r+3) = dt := by simpa using hSeg 3 (by simp)
  have m4 : mem (rc+4) = (pcB x hp : ℤ) := by
    have := hSegC 4 (by simp); simp at this; rw [this,hnG]
  have m6 : mem (rc+6) = mat := by simpa using hSegC 6 (by simp)
  have hl : ∀ i < 6, ((r+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpan i (by first | pos_lite | positivity) (by simp; omega); push_cast; simpa using this
  have hlC : ∀ i < 9, ((rc+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hSpanC i (by first | pos_lite | positivity) (by simp; omega); push_cast; simpa using this
  have n1 : mem (r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by first | pos_lite | positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c0 : mem ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c5 : mem (ctx+5) = (x.s : ℤ) := by
    have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  obtain ⟨tb1,tb2,tb3⟩ := hTab
  have hWn : pcW x hp ≤ 65536*x.n^2 := by
    have : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    omega
  have hW : ((2*(2*2^pcW x hp) : ℕ) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hWord
    have e : (2*x.n)^132 = 2^132*x.n^132 := mul_pow _ _ _
    have h1 : x.n^2 ≤ x.n^132 := Nat.pow_le_pow_right hn (by norm_num)
    have h2 : 2*(2*2^pcW x hp) ≤ 2^132*x.n^132 := by
      calc 2*(2*2^pcW x hp) ≤ 2*(2*(65536*x.n^2)) := by omega
        _ = 262144*x.n^2 := by ring
        _ ≤ 262144*x.n^132 := Nat.mul_le_mul_left _ h1
        _ ≤ 2^132*x.n^132 := Nat.mul_le_mul_right _ (by norm_num)
    have : ((2*(2*2^pcW x hp) : ℕ) : ℤ) ≤ (((2*x.n)^132 : ℕ) : ℤ) := by
      rw [e]; exact_mod_cast h2
    push_cast at this; exact this
  have hF : H2Q3WLStat lim mem live (pcW x hp) (outer x hp) (x.len*(2*pcW x hp+1)) fr dt
      (mat+mid x hp*pcW x hp) (fr+2*pcW x hp*(x.len*(2*pcW x hp+1))) (h2q3wXi x hp)
      (h2q3wDecVal x hp source hn) := by
    refine ⟨fun c hc => ?_,fun c _ => h2q3wl_dv_lt x hp source hn c,fun t ht i hi => ?_,rfl,
      by omega,hsw,hW,by omega⟩
    · have hc' : c < 6*(x.len*runs x hp) := by rw [hruns]; exact hc
      refine ⟨tb3 c hc',?_,by omega⟩
      have := tb2 c (by first | pos_lite | positivity) (by exact_mod_cast hc'); push_cast; simpa using this
    · obtain ⟨-,-,hMatC⟩ : True ∧ True ∧ True := ⟨trivial,trivial,trivial⟩
      have hi1 : mid x hp+t < mid x hp+outer x hp := by omega
      have hi2 : i < mid x hp+outer x hp := by omega
      have hidx := h2q3_idx_lt hi1 hi2
      have hadr : mat+mid x hp*pcW x hp+(t*pcW x hp+i) = mat+(mid x hp+t)*(mid x hp+outer x hp)+i := by
        rw [← hmp]; ring
      have hval := (hMat (mid x hp+t) i hi1 hi2).2 (by omega)
      have hlt : t < outer x hp ∧ i < mid x hp+outer x hp := ⟨ht,hi2⟩
      have hXv : h2q3wXi x hp t i = ((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
          Finset.univ).2 ⟨t,ht⟩ ⟨i,hi2⟩).val := by
        unfold h2q3wXi; rw [dif_pos hlt]
      have hXle : h2q3wXi x hp t i ≤ 1 := by
        rw [hXv]; have := ZMod.val_lt ((deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
          Finset.univ).2 ⟨t,ht⟩ ⟨i,hi2⟩); omega
      have hv2 : mem (mat+(mid x hp+t)*(mid x hp+outer x hp)+i) = (h2q3wXi x hp t i : ℤ) := by
        rw [hval,dif_pos (by omega : (mid x hp+t)-mid x hp < outer x hp ∧ i < mid x hp+outer x hp),hXv]
        simp
      have hsp' : mat+(mid x hp+t)*(mid x hp+outer x hp)+i < mat+(mid x hp+outer x hp)*(mid x hp+outer x hp) := by
        omega
      rw [hadr]
      refine ⟨hv2,?_,by omega,hXle⟩
      have := hMatL ((mid x hp+t)*(mid x hp+outer x hp)+i) (by first | pos_lite | positivity) (by exact_mod_cast hidx)
      push_cast at this ⊢; simpa [add_assoc] using this
  have hmatsp : mat+mid x hp*pcW x hp ≤ lim.space := by
    have h1 : mid x hp*pcW x hp ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) := by
      rw [hmp]; exact Nat.mul_le_mul_right _ hMW
    have : mat+(mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ rc := hMatB
    omega
  have hRun := h2q3wl_run (d := d) (b := b) (pHalf := base+1) (pBits := base+2) (pDiv := base+3)
    (pClog := base+4) (pCeil := base+5) hH hBits hPd hClog hCeil hn hs hFit hWord hD m1 m2 m3 m4 m6 n1
    c0 c5 c6 (hl 1 (by norm_num)) (hl 2 (by norm_num)) (hl 3 (by norm_num)) (hlC 4 (by norm_num))
    (hlC 6 (by norm_num)) lr₁ (by simpa using lc 0 (by norm_num)) (lc 5 (by norm_num))
    (lc 6 (by norm_num)) (by omega) (by omega) (by omega) (by omega) hmatsp (by omega) hlen hF
  obtain ⟨σ',t,live',hExec,ht,o0,okeep,oseg,ospan,osub,ofill⟩ := hRun
  have hTm := h2q3wl_time_le (hp := hp) hn hs hFit
  have hq4 : fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp+4 ≤ fr+polyBound 40 7 pars := by omega
  refine ⟨_,by simpa using hE,σ',t,live',fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp,
    fr+2*pcW x hp*(x.len*(2*pcW x hp+1))+3*pcW x hp+4,?_,hExec,o0,by omega,by omega,
    by simp only [h2q3wlNeed]; omega,by simpa using oseg 0 (by simp),
    by simpa using ospan 0 le_rfl (by norm_num),okeep,?_⟩
  · -- the clock
    have hEq : l2LayEnv 3 pars = (x.len+1)*((Nat.log 2 x.n+mid x hp+1)^3*lowChannelCount (mid x hp)) :=
      rfl
    have hmain : t ≤ 2000000*l2LayEnv 3 pars := by rw [hEq]; exact ht.trans hTm
    unfold h2Clock
    by_cases hreg : h2Regular Nenv pars
    · rw [if_pos hreg]
      have hb := hEnv pars hreg
      have : 2000000*l2LayEnv 3 pars ≤ (2000000*Cenv+200)*(h2Env pars+1) :=
        calc 2000000*l2LayEnv 3 pars ≤ 2000000*(Cenv*(h2Env pars+1)) := Nat.mul_le_mul_left _ hb
          _ = (2000000*Cenv)*(h2Env pars+1) := by ring
          _ ≤ (2000000*Cenv+200)*(h2Env pars+1) := Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [if_neg hreg]; try dsimp only
      omega
  · -- the postcondition
    have hK : ∀ z < fr, σ'.mem z = mem z := okeep
    refine ⟨r₁,fr,rc,frc,⟨fr₁,oseg,fun i h0 h1 => ospan i h0 (by simpa using h1),by omega,by simp,
      hRed.frame (fun z hz => hK z (by omega)) osub⟩,by omega,
      hCat'.frame (fun z hz => hK z (by omega)) osub,?_⟩
    have hS2 : h2QSites x hp = 2*pcW x hp := by simp only [h2QSites]; omega
    have hS : x.len*runs x hp*h2QSites x hp = 2*pcW x hp*(x.len*(2*pcW x hp+1)) := by
      rw [hruns,hS2]; ring
    have hlet : ∀ (z : Fin (x.len*runs x hp)) (a : ℕ),
        h2q3wlLet (pcW x hp) (outer x hp) (h2q3wXi x hp) (h2q3wDecVal x hp source hn) z.val a =
          h2q3wLetterAt x hp source hn z a := fun z a => by
      have := h2q3wl_let_eq x hp source hn z a; rwa [hmp] at this
    have hfill : ∀ i < x.len*runs x hp*h2QSites x hp, ∃ (hz : i/h2QSites x hp < x.len*runs x hp)
        (ha : i%h2QSites x hp < h2QSites x hp), σ'.mem (fr+i) =
        ((h2QLetter ((h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).query
          ⟨i/h2QSites x hp,hz⟩ ⟨i%h2QSites x hp,ha⟩) : ℕ) : ℤ) ∧ ((fr+i : ℕ) : ℤ) ∈ live' := by
      intro i hi
      have hSpos : 0 < h2QSites x hp := by
        rcases Nat.eq_zero_or_pos (h2QSites x hp) with h | h
        · rw [h] at hi; simp at hi
        · exact h
      have hz : i/h2QSites x hp < x.len*runs x hp := (Nat.div_lt_iff_lt_mul hSpos).2 hi
      have ha : i%h2QSites x hp < h2QSites x hp := Nat.mod_lt _ hSpos
      refine ⟨hz,ha,?_⟩
      have hz' : i/h2QSites x hp < x.len*(2*pcW x hp+1) := by rw [← hruns]; exact hz
      have ha' : i%h2QSites x hp < 2*pcW x hp := by rw [← hS2]; exact ha
      obtain ⟨t1,t2⟩ := ofill _ hz' _ ha'
      have hidx : fr+(2*pcW x hp*(i/h2QSites x hp)+i%h2QSites x hp) = fr+i := by
        rw [← hS2]; congr 1; exact Nat.div_add_mod i _
      rw [hidx] at t1 t2
      refine ⟨?_,t2⟩
      rw [t1,h2q3ww_letter_done x hp source hn ⟨_,hz⟩ ⟨_,ha⟩,← hlet ⟨_,hz⟩]
    refine ⟨by rw [hS]; omega,fun i h0 h1 => ?_,fun i hi => ?_⟩
    · obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
      obtain ⟨-,-,-,t2⟩ := hfill j (by exact_mod_cast h1)
      push_cast at t2 ⊢; exact t2
    · obtain ⟨hz,ha,t1,-⟩ := hfill i hi
      rw [t1]; simp only [hz,ha,and_self,dite_true]

/-- `frontierH2Q3WW_letters`, proved. -/
theorem frontierH2Q3WW_letters_done : stub_pi% @frontierH2Q3WW_letters.stmt := h2q3wl_stage

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words: `frontierH2Q3W_words_done` (h2q3wx_)
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem frontierH2Q3W_words_done : stub_pi% @frontierH2Q3W_words.stmt := fun ps => by
  obtain ⟨S₁⟩ := frontierH2Q3WW_dec_done ps
  obtain ⟨S₂⟩ := frontierH2Q3WW_letters_done ps
  exact ⟨S₁.seq S₂⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the program of `frontierH2Q3WT_tags`

Library at `base`: `main, setup, pow, mark, scan, fin, zero, clog₄, ceil, bdiv, sdiv` (`base+0..10`).
All procedures but `setup` are `Sm` straight-line blocks with one `for`; `main` is a straight line of
calls. `setup` (raw) stores the header `[W, len, T, mid]` at `fr`.

Layout: header `fr..fr+3`, `reqT = fr+4`, `jobT = reqT+N`, record `rec = jobT+N` (8 cells),
scratch `A = rec+8` (`bands²+1` cells: presence, then the exclusive prefix sums = `h2q3wPairRank`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-! ## The procedures -/

/-- `base^e`: frame `[base, e, acc, i]`. -/
def h2q3wzPowPre : List Sm := [.set 2 (k 1)]
def h2q3wzPowBody : List Sm := [.set 2 (v 2 *' v 0)]
def h2q3wzPowPost : List Sm := [.set 0 (v 2)]
def h2q3wzPow : Stmt :=
  smStmt h2q3wzPowPre ;; (Stmt.for 3 (v 1) (smStmt h2q3wzPowBody) ;; smStmt h2q3wzPowPost)

/-- Mark: frame `[pl, pr, W, bands, A, len, c, q, a, bl, b2, br, code]`. -/
def h2q3wzMarkBody (pd : ℕ) : List Sm :=
  [.ld 8 (v 0 +' v 7), .call pd [v 8, v 2] 9, .ld 10 (v 1 +' v 7), .call pd [v 10, v 2] 11,
   .set 12 ((v 9 *' v 3) +' v 11), .st (v 4 +' v 12) (k 1)]
def h2q3wzMarkPost : List Sm := [.set 0 (v 4)]
def h2q3wzMark (pd : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 7 (v 5) (smStmt (h2q3wzMarkBody pd)) ;; smStmt h2q3wzMarkPost)

/-- Scan: frame `[A, cnt, acc, c, t]`. -/
def h2q3wzScanPre : List Sm := [.set 2 (k 0)]
def h2q3wzScanBody : List Sm :=
  [.ld 4 (v 0 +' v 3), .st (v 0 +' v 3) (v 2), .set 2 (v 2 +' v 4)]
def h2q3wzScanPost : List Sm := [.set 0 (v 0)]
def h2q3wzScan : Stmt :=
  smStmt h2q3wzScanPre ;; (Stmt.for 3 (v 1) (smStmt h2q3wzScanBody) ;; smStmt h2q3wzScanPost)

/-- Fin: frame `[pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c, z, q, ρ, κ, s, sq, sm,
bl, br, code, rk, req, t1, t2]`. -/
def h2q3wzFinBody (pd : ℕ) : List Sm :=
  [.call pd [v 13, v 5] 14, .set 15 (v 14 *' v 5), .set 15 (v 13 -' v 15),
   .call pd [v 14, v 6] 16, .set 17 (v 16 *' v 5), .set 17 (v 17 +' v 15),
   .call pd [v 17, v 7] 18, .set 19 (v 18 *' v 7), .set 19 (v 17 -' v 19),
   .ld 20 (v 0 +' v 14), .call pd [v 20, v 2] 21, .ld 22 (v 1 +' v 14), .call pd [v 22, v 2] 23,
   .set 24 ((v 21 *' v 3) +' v 23), .ld 25 (v 4 +' v 24), .set 26 ((v 25 *' v 8) +' v 18),
   .st (v 9 +' v 13) (v 26), .st (v 10 +' v 13) (v 19)]
def h2q3wzFinPost : List Sm := [.set 0 (v 9)]
def h2q3wzFin (pd : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 13 (v 11) (smStmt (h2q3wzFinBody pd)) ;; smStmt h2q3wzFinPost)

/-- Setup (raw): the header cells. -/
def h2q3wzSetupStores : Stmt :=
  .store (v 2) (v 10) ;; .store (v 2 +' k 1) (v 11) ;; .store (v 2 +' k 2) (v 7) ;;
  .store (v 2 +' k 3) (v 6) ;; .set 0 (k 0)

def h2q3wzSetup (pClog pCeil : ℕ) : Stmt :=
  h2q3wiA ;; h2q3wcB pClog pCeil ;; h2q3wzSetupStores

/-- Main, segment 1: the loads. -/
def h2q3wzMain1 : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 1), .ld 5 (v 1 +' k 2), .ld 6 (v 1 +' k 3),
   .ld 7 (v 1 +' k 4), .ld 8 (v 6 +' k 2), .ld 9 (v 6 +' k 3), .ld 10 (v 4), .ld 11 (v 4 +' k 5),
   .ld 12 (v 4 +' k 6), .ld 13 (v 2), .ld 14 (v 2 +' k 1), .ld 15 (v 2 +' k 2), .ld 16 (v 2 +' k 3)]

/-- Main, segment 2: `runs, N, 2^clog₄ p, n·2^…, bands`. -/
def h2q3wzMain2 (base : ℕ) : List Sm :=
  [.set 17 ((v 15 *' k 2) +' k 1), .set 18 (v 14 *' v 17),
   .call (base+7) [k 1, v 12] 19, .call (base+2) [k 2, v 19] 20,
   .set 21 (v 10 *' v 20), .set 22 ((v 21 +' v 13) -' k 1), .call (base+9) [v 22, v 13] 23]

/-- Main, segment 3: `bands², J, cols, chunks`. -/
def h2q3wzMain3 (a b base : ℕ) : List Sm :=
  [.set 24 (v 23 *' v 23), .set 25 ((v 10 +' v 11) -' k 1), .call (base+9) [v 25, v 11] 26,
   .set 27 ((k 2 *' v 16) *' k a), .call (base+9) [v 27, k b] 28, .call (base+2) [k 2, v 28] 29,
   .set 30 (v 26 *' v 17), .set 31 ((v 30 +' v 29) -' k 1), .call (base+9) [v 31, v 29] 32]

/-- Main, segment 4: the addresses, the bound `c`, the zeroing. -/
def h2q3wzMain4 (base : ℕ) : List Sm :=
  [.set 33 (v 10 *' v 10), .set 34 (v 2 +' k 4), .set 35 (v 34 +' v 18), .set 36 (v 35 +' v 18),
   .set 37 (v 36 +' k 8), .set 38 (v 24 +' k 1), .set 39 (v 18 +' v 21),
   .call (base+7) [k 1, v 39] 40, .call (base+6) [v 37, v 38] 41]

/-- Main, segment 5: mark, scan, the tag count, the requests. -/
def h2q3wzMain5 (base : ℕ) : List Sm :=
  [.call (base+3) [v 8, v 9, v 13, v 23, v 37, v 14, v 40] 41, .call (base+4) [v 37, v 38] 41,
   .ld 42 (v 37 +' v 24), .set 43 (v 42 *' v 32),
   .call (base+5) [v 8, v 9, v 13, v 23, v 37, v 17, v 33, v 29, v 32, v 34, v 35, v 18, v 40] 41,
   .set 44 (v 37 +' v 38)]

/-- Main, segment 6: the record. -/
def h2q3wzMain6 : List Sm :=
  [.st (v 36) (v 44), .st (v 36 +' k 1) (v 3), .st (v 36 +' k 2) (v 5), .st (v 36 +' k 3) (v 7),
   .st (v 36 +' k 4) (v 34), .st (v 36 +' k 5) (v 35), .st (v 36 +' k 6) (v 43),
   .st (v 36 +' k 7) (v 29), .set 0 (v 36)]

def h2q3wzMainSm (a b base : ℕ) : List Sm :=
  h2q3wzMain1 ++ h2q3wzMain2 base ++ h2q3wzMain3 a b base ++ h2q3wzMain4 base ++
    h2q3wzMain5 base ++ h2q3wzMain6

/-- Main: the setup call and a straight line. `a, b` are the constants of `U = a/b`. -/
def h2q3wzMain (a b base : ℕ) : Stmt :=
  .call (base+1) [v 0, v 1, v 2] 3 ;; smStmt (h2q3wzMainSm a b base)

/-- The library. -/
def h2q3wzLib (a b : ℕ) (base : ℕ) : Program :=
  [h2q3wzMain a b base, h2q3wzSetup (base+7) (base+8), h2q3wzPow, h2q3wzMark (base+9),
   h2q3wzScan, h2q3wzFin (base+9), h2q3m3Zero, pcClog4Body, pcCeilBody] ++
    h2q3cjdDivmod.lib (base+9)

theorem h2q3wzLib_get {a b : ℕ} {P : Program} {base : ℕ} (h : Installed P base (h2q3wzLib a b base)) :
    P[base]? = some (h2q3wzMain a b base) ∧ P[base+1]? = some (h2q3wzSetup (base+7) (base+8)) ∧
    P[base+2]? = some h2q3wzPow ∧ P[base+3]? = some (h2q3wzMark (base+9)) ∧
    P[base+4]? = some h2q3wzScan ∧ P[base+5]? = some (h2q3wzFin (base+9)) ∧
    P[base+6]? = some h2q3m3Zero ∧ P[base+7]? = some pcClog4Body ∧ P[base+8]? = some pcCeilBody ∧
    P[base+9]? = some (h2q3bBdivBody (base+10)) ∧ P[base+10]? = some h2q3sDivBody := by
  have g : ∀ i, i < 11 → P[base+i]? = (h2q3wzLib a b base)[i]? := fun i hi => by
    have := h i (by simp [h2q3wzLib, h2q3cjdDivmod]; omega)
    simpa using this
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    first
    | (rw [show base = base+0 from rfl]; rw [g 0 (by norm_num)]; simp [h2q3wzLib, h2q3cjdDivmod]; done)
    | (rw [g _ (by norm_num)]; simp [h2q3wzLib, h2q3cjdDivmod])

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the call oracles

`h2q3wzE base` describes the library calls: result, memory, live set and time bound, as functions of
the arguments. Dividends are `< 4^c`, so a division costs `300·(2c+1)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The band-pair code of block `q`. -/
def zCode (μ : ℕ → ℤ) (pl pr W bands q : ℕ) : ℕ :=
  (μ (pl+q)).toNat/W*bands+(μ (pr+q)).toNat/W

open Classical in
/-- The memory after the mark loop. -/
def zMarkMem (μ : ℕ → ℤ) (pl pr W bands A len : ℕ) : ℕ → ℤ := fun z =>
  if ∃ q < len, ((A+zCode μ pl pr W bands q : ℕ) : ℤ) = z then 1 else μ z

/-- The memory after the scan: exclusive prefix sums. -/
def zScanMem (μ : ℕ → ℤ) (A cnt : ℕ) : ℕ → ℤ := fun z =>
  if A ≤ z ∧ z < A+cnt then ((∑ c ∈ Finset.range (z-A), (μ (A+c)).toNat : ℕ) : ℤ) else μ z

/-- The seed `s` of request `z`. -/
def zSeed (runs n2 z : ℕ) : ℕ := z/runs/n2*runs+(z-z/runs*runs)

/-- The tag of request `z`. -/
def zReq (μ : ℕ → ℤ) (pl pr W bands A runs n2 cols chunks z : ℕ) : ℕ :=
  (μ (A+zCode μ pl pr W bands (z/runs))).toNat*chunks+zSeed runs n2 z/cols

/-- The column of request `z`. -/
def zJob (runs n2 cols z : ℕ) : ℕ := zSeed runs n2 z-zSeed runs n2 z/cols*cols

/-- The memory after the first `j` requests. -/
def zFinPart (μ : ℕ → ℤ) (pl pr W bands A runs n2 cols chunks reqT jobT j : ℕ) : ℕ → ℤ := fun z =>
  if reqT ≤ z ∧ z < reqT+j then ((zReq μ pl pr W bands A runs n2 cols chunks (z-reqT) : ℕ) : ℤ)
  else if jobT ≤ z ∧ z < jobT+j then ((zJob runs n2 cols (z-jobT) : ℕ) : ℤ) else μ z

/-- The oracles. -/
def h2q3wzE (base : ℕ) : SmEnv where
  O := fun p args _ =>
    if p = base+9 then args.getD 0 0/args.getD 1 0
    else if p = base+7 then Nat.clog 4 (args.getD 0 0*args.getD 1 0)
    else if p = base+2 then args.getD 0 0^args.getD 1 0
    else if p = base+6 then args.getD 0 0
    else if p = base+3 then args.getD 4 0
    else if p = base+4 then args.getD 0 0
    else if p = base+5 then args.getD 9 0
    else 0
  Mf := fun p args μ =>
    if p = base+6 then m3zeroMem μ (args.getD 0 0) (args.getD 1 0)
    else if p = base+3 then
      zMarkMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
        (args.getD 5 0)
    else if p = base+4 then zScanMem μ (args.getD 0 0) (args.getD 1 0)
    else if p = base+5 then
      zFinPart μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
        (args.getD 5 0) (args.getD 6 0) (args.getD 7 0) (args.getD 8 0) (args.getD 9 0)
        (args.getD 10 0) (args.getD 11 0)
    else μ
  Rf := fun p args r =>
    if p = base+6 then r ∪ m3cells (args.getD 0 0) (args.getD 1 0)
    else if p = base+5 then r ∪ m3cells (args.getD 9 0) (args.getD 11 0) ∪
      m3cells (args.getD 10 0) (args.getD 11 0)
    else r
  Tc := fun p args =>
    if p = base+9 then 300*(Nat.log 2 (args.getD 0 0+1)+1)
    else if p = base+7 then 12*Nat.clog 4 (args.getD 0 0*args.getD 1 0)+60
    else if p = base+2 then 40*args.getD 1 0+40
    else if p = base+6 then 13*args.getD 1 0+6
    else if p = base+3 then args.getD 5 0*(600*(2*args.getD 6 0+1)+200)+50
    else if p = base+4 then 40*args.getD 1 0+50
    else if p = base+5 then args.getD 11 0*(1500*(2*args.getD 12 0+1)+500)+50
    else 0

/-! ### The oracles at each procedure -/

section
variable (base : ℕ) (args : List ℕ) (μ : ℕ → ℤ) (r : Set ℤ)

theorem zE_div_O : (h2q3wzE base).O (base+9) args μ = args.getD 0 0/args.getD 1 0 := by simp [h2q3wzE]
theorem zE_div_Mf : (h2q3wzE base).Mf (base+9) args μ = μ := by simp [h2q3wzE]
theorem zE_div_Rf : (h2q3wzE base).Rf (base+9) args r = r := by simp [h2q3wzE]
theorem zE_div_Tc : (h2q3wzE base).Tc (base+9) args = 300*(Nat.log 2 (args.getD 0 0+1)+1) := by
  simp [h2q3wzE]
theorem zE_clog_O : (h2q3wzE base).O (base+7) args μ = Nat.clog 4 (args.getD 0 0*args.getD 1 0) := by
  simp [h2q3wzE]
theorem zE_clog_Mf : (h2q3wzE base).Mf (base+7) args μ = μ := by simp [h2q3wzE]
theorem zE_clog_Rf : (h2q3wzE base).Rf (base+7) args r = r := by simp [h2q3wzE]
theorem zE_clog_Tc : (h2q3wzE base).Tc (base+7) args = 12*Nat.clog 4 (args.getD 0 0*args.getD 1 0)+60 := by
  simp [h2q3wzE]
theorem zE_pow_O : (h2q3wzE base).O (base+2) args μ = args.getD 0 0^args.getD 1 0 := by simp [h2q3wzE]
theorem zE_pow_Mf : (h2q3wzE base).Mf (base+2) args μ = μ := by simp [h2q3wzE]
theorem zE_pow_Rf : (h2q3wzE base).Rf (base+2) args r = r := by simp [h2q3wzE]
theorem zE_pow_Tc : (h2q3wzE base).Tc (base+2) args = 40*args.getD 1 0+40 := by simp [h2q3wzE]
theorem zE_zero_O : (h2q3wzE base).O (base+6) args μ = args.getD 0 0 := by simp [h2q3wzE]
theorem zE_zero_Mf : (h2q3wzE base).Mf (base+6) args μ = m3zeroMem μ (args.getD 0 0) (args.getD 1 0) := by
  simp [h2q3wzE]
theorem zE_zero_Rf : (h2q3wzE base).Rf (base+6) args r = r ∪ m3cells (args.getD 0 0) (args.getD 1 0) := by
  simp [h2q3wzE]
theorem zE_zero_Tc : (h2q3wzE base).Tc (base+6) args = 13*args.getD 1 0+6 := by simp [h2q3wzE]
theorem zE_mark_O : (h2q3wzE base).O (base+3) args μ = args.getD 4 0 := by simp [h2q3wzE]
theorem zE_mark_Mf : (h2q3wzE base).Mf (base+3) args μ =
    zMarkMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
      (args.getD 5 0) := by simp [h2q3wzE]
theorem zE_mark_Rf : (h2q3wzE base).Rf (base+3) args r = r := by simp [h2q3wzE]
theorem zE_mark_Tc : (h2q3wzE base).Tc (base+3) args =
    args.getD 5 0*(600*(2*args.getD 6 0+1)+200)+50 := by simp [h2q3wzE]
theorem zE_scan_O : (h2q3wzE base).O (base+4) args μ = args.getD 0 0 := by simp [h2q3wzE]
theorem zE_scan_Mf : (h2q3wzE base).Mf (base+4) args μ = zScanMem μ (args.getD 0 0) (args.getD 1 0) := by
  simp [h2q3wzE]
theorem zE_scan_Rf : (h2q3wzE base).Rf (base+4) args r = r := by simp [h2q3wzE]
theorem zE_scan_Tc : (h2q3wzE base).Tc (base+4) args = 40*args.getD 1 0+50 := by simp [h2q3wzE]
theorem zE_fin_O : (h2q3wzE base).O (base+5) args μ = args.getD 9 0 := by simp [h2q3wzE]
theorem zE_fin_Mf : (h2q3wzE base).Mf (base+5) args μ =
    zFinPart μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 3 0) (args.getD 4 0)
      (args.getD 5 0) (args.getD 6 0) (args.getD 7 0) (args.getD 8 0) (args.getD 9 0)
      (args.getD 10 0) (args.getD 11 0) := by simp [h2q3wzE]
theorem zE_fin_Rf : (h2q3wzE base).Rf (base+5) args r =
    r ∪ m3cells (args.getD 9 0) (args.getD 11 0) ∪ m3cells (args.getD 10 0) (args.getD 11 0) := by
  simp [h2q3wzE]
theorem zE_fin_Tc : (h2q3wzE base).Tc (base+5) args =
    args.getD 11 0*(1500*(2*args.getD 12 0+1)+500)+50 := by simp [h2q3wzE]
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
# H2 / Q3, a2' words, tags: the power procedure `base^e`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wz_pow_iter (E : SmEnv) (base e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ e, (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).ρ 0 = base ∧
      (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).ρ 1 = e ∧
      (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).ρ 2 = base^j ∧
      (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).ρ 3 = j ∧
      (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).μ = μ ∧
      (smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, h2q3wzPowPre, Sm.step_set', slEv, m3init, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j = s at *
    simp only [smRun, h2q3wzPowBody, Sm.step_set', slEv, Function.update_apply, h0, h1, h2, hm, hr]
    simp [pow_succ]

theorem h2q3wz_pow_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3wzPow)
    (base e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hb1 : 1 ≤ base) (hbe : base^e ≤ B) (hb : base ≤ B)
    (hn : (e : ℤ) ≤ lim.word) :
    IMeets lim P p d [(base : ℤ), (e : ℤ)] μ r0 (40*e+40)
      fun ret μ' r' => ret = ((base^e : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3wz_pow_iter E base e μ r0
  have hpe : ∀ j < e, base^j*base ≤ B := fun j hj => by
    rw [← pow_succ]; exact le_trans (Nat.pow_le_pow_right hb1 hj) hbe
  have h := m3proc3_imeets (d := d) E hB h2q3wzPowPre h2q3wzPowPost h2q3wzPowBody 3 (v 1) e [base, e]
    μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine h.mono ?_ ?_
    · unfold m3cost
      simp [smCost, Sm.cost, Expr.cost, h2q3wzPowPre, h2q3wzPowBody, h2q3wzPowPost, Finset.sum_const]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h0, -, h2', -, hm, hr⟩ := hit e le_rfl
      simp only [m3fin, smRun, h2q3wzPowPost, Sm.step_set', slEv, Function.update_apply] at h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · rw [h1]; simp [h2', hm]
      · rw [h2, hm]
      · rw [hr] at h3; exact h3
  · simp only [smOk, h2q3wzPowPre, Sm.ok, slRok, slEv]; exact ⟨by omega, trivial⟩
  · simp [h2q3wzPowBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -, -, -, -⟩ := hit j hj
    exact ⟨by simp [slRok], by simp only [slEv]; exact h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr⟩ := hit j hj.le
    generalize smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) j = s at h0 h1 h2 h3 hm hr ⊢
    simp only [smOk, h2q3wzPowBody, Sm.ok, slRok, slEv, h0, h2, and_true]
    exact ⟨trivial, trivial, hpe j hj⟩
  · obtain ⟨h0, h1, h2, h3, hm, hr⟩ := hit e le_rfl
    generalize smIter E h2q3wzPowBody 3 (smRun E h2q3wzPowPre (m3init [base, e] μ r0)) e = s at h0 h1 h2 h3 hm hr ⊢
    simp only [smOk, h2q3wzPowPost, Sm.ok, slRok, slEv, and_true]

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
# H2 / Q3, a2' words, tags: the scan procedure (exclusive prefix sums in place)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3wz_scan_iter (E : SmEnv) (A cnt : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hnn : ∀ c < cnt, 0 ≤ μ (A+c)) :
    ∀ j ≤ cnt, (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).ρ 0 = A ∧
      (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).ρ 1 = cnt ∧
      (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).ρ 2 =
        ∑ c ∈ Finset.range j, (μ (A+c)).toNat ∧
      (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).ρ 3 = j ∧
      (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).μ = zScanMem μ A j ∧
      r0 ⊆ (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).r ∧
      m3cells A j ⊆ (smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, h2q3wzScanPre, Sm.step_set', m3init, slEv]
    refine ⟨by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [zScanMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j = s at *
    have hmj : zScanMem μ A j (A+j) = μ (A+j) := by simp [zScanMem]
    simp only [smRun, h2q3wzScanBody, Sm.step_set', Sm.step_ld', Sm.step_st', slEv, Function.update_apply,
      h0, h1, h2, h3, hm, hr]
    simp only [hmj, show (3:ℕ) ≠ 4 by omega, show (0:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega,
      show (1:ℕ) ≠ 4 by omega, ite_false, ite_true]
    refine ⟨by simp, by simp, ?_, by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · simp [Finset.sum_range_succ]
    · funext z
      by_cases hz : z = A+j
      · subst hz
        simp [zScanMem]
      · rw [Function.update_of_ne hz]
        simp only [zScanMem]
        by_cases h3 : A ≤ z ∧ z < A+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((A+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3wz_scan_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3wzScan)
    (A cnt : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hsp : A+cnt ≤ lim.space) (hsB : lim.space ≤ B)
    (hnn : ∀ c < cnt, 0 ≤ μ (A+c)) (hlive : ∀ c < cnt, ((A+c : ℕ) : ℤ) ∈ r0)
    (htot : ∑ c ∈ Finset.range cnt, (μ (A+c)).toNat ≤ B) (hn : (cnt : ℤ) ≤ lim.word) :
    IMeets lim P p d [(A : ℤ), (cnt : ℤ)] μ r0 (40*cnt+50)
      fun ret μ' r' => ret = (A : ℤ) ∧ μ' = zScanMem μ A cnt ∧ r0 ⊆ r' ∧ m3cells A cnt ⊆ r' := by
  have hit := h2q3wz_scan_iter E A cnt μ r0 hnn
  have hpre : ∀ j ≤ cnt, ∑ c ∈ Finset.range j, (μ (A+c)).toNat ≤ B := fun j hj =>
    le_trans (Finset.sum_le_sum_of_subset (Finset.range_mono hj)) htot
  have h := m3proc3_imeets (d := d) E hB h2q3wzScanPre h2q3wzScanPost h2q3wzScanBody 3 (v 1) cnt [A, cnt]
    μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine h.mono ?_ ?_
    · unfold m3cost
      simp [smCost, Sm.cost, Expr.cost, h2q3wzScanPre, h2q3wzScanBody, h2q3wzScanPost, Finset.sum_const]
      omega
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h0, -, h2', -, hm, hr, hc⟩ := hit cnt le_rfl
      simp only [m3fin, smRun, h2q3wzScanPost, Sm.step_set', slEv, Function.update_apply] at h1 h2 h3
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [h1]; simp [h0]
      · rw [h2, hm]
      · exact hr.trans h3
      · exact hc.trans h3
  · simp only [smOk, h2q3wzScanPre, Sm.ok, slRok, slEv]; exact ⟨by omega, trivial⟩
  · simp [h2q3wzScanBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -, -, -, -, -⟩ := hit j hj
    exact ⟨by simp [slRok], by simp only [slEv]; exact h1⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := hit j hj.le
    generalize smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) j = s at h0 h1 h2 h3 hm hr hc ⊢
    have hmj : zScanMem μ A j (A+j) = μ (A+j) := by simp [zScanMem]
    have l := hlive j hj
    have n := hnn j hj
    have hs := hpre (j+1) hj
    rw [Finset.sum_range_succ] at hs
    simp only [smOk, h2q3wzScanBody, Sm.ok, Sm.step_ld', slRok, slEv, h0, h2, h3, hm, hr, hmj, and_true,
      Function.update_apply]
    simp only [show (3:ℕ) ≠ 4 by omega, show (0:ℕ) ≠ 4 by omega, show (2:ℕ) ≠ 4 by omega, ite_false]
    refine ⟨⟨⟨trivial, trivial, by omega⟩, by omega, hr l, n⟩, ⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩, trivial, trivial, ?_⟩
    simp only [Sm.step_st', slEv, h2, Function.update_apply]
    simp only [show (2:ℕ) ≠ 4 by omega, show (4:ℕ) = 4 from rfl, ite_true, ite_false, hmj]
    omega
  · obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := hit cnt le_rfl
    generalize smIter E h2q3wzScanBody 3 (smRun E h2q3wzScanPre (m3init [A, cnt] μ r0)) cnt = s at h0 h1 h2 h3 hm hr hc ⊢
    simp only [smOk, h2q3wzScanPost, Sm.ok, slRok, slEv, and_true]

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
# H2 / Q3, a2' words, tags: the contracts of the calls in `Sm` form

`h2q3wz_ok_div`: a call of the division procedure (at `base+9`) is `Sm.ok`, given the division
contract `zDivOk`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The contract of the division procedure when called at depth `d`. -/
def zDivOk (lim : Limits) (P : Program) (d base : ℕ) : Prop :=
  ∀ (μ : ℕ → ℤ) (r0 : Set ℤ) (a b : ℕ), 1 ≤ b → ((4*a+4*b : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P (base+9) d [(a : ℤ), (b : ℤ)] μ r0 (300*(Nat.log 2 (a+1)+1))
      fun ret μ' r' => ret = ((a/b : ℕ) : ℤ) ∧ μ' = μ ∧ r' = r0

theorem zDivOk_of {lim : Limits} {P : Program} {d base ca cb : ℕ} (h : Installed P base (h2q3wzLib ca cb base))
    (hd : d+1 ≤ lim.depth) (h100 : (100 : ℤ) ≤ lim.word) : zDivOk lim P d base := by
  intro μ r0 a b hb hw
  have hI : Installed P (base+9) (h2q3cjdDivmod.lib (base+9)) := by
    intro i hi
    have h2 : i < 2 := by simpa [h2q3cjdDivmod] using hi
    have := h (9+i) (by simp [h2q3wzLib, h2q3cjdDivmod]; omega)
    interval_cases i <;> simpa [h2q3wzLib, h2q3cjdDivmod, Nat.add_assoc] using this
  have := h2q3cjdDivmod.spec (base+9) P hI lim d μ r0 a b hb (by simpa [h2q3cjdDivmod] using hd) h100 hw
  obtain ⟨body, hb', he⟩ := this
  exact ⟨body, by simpa [h2q3cjdDivmod] using hb', he⟩

section

variable {lim : Limits} {P : Program} {d base B : ℕ}

theorem h2q3wz_ok_div (hDv : zDivOk lim P (d+1) base) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    {x : ℕ} {ea eb : Expr} {s : SlSt} (ha : slRok s.ρ B ea) (hb : slRok s.ρ B eb)
    (hb1 : 1 ≤ slEv s.ρ eb) (h4 : 4*slEv s.ρ ea+4*slEv s.ρ eb ≤ B) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+9) [ea, eb] x) s := by
  refine ⟨?_, hd, ?_, fun r0 hr0 => ?_⟩
  · intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> assumption
  · simp [h2q3wzE]
  · have := hDv s.μ r0 (slEv s.ρ ea) (slEv s.ρ eb) hb1 (le_trans (by exact_mod_cast h4) hB)
    refine this.mono (by simp [h2q3wzE]) ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    simp [h2q3wzE, h1, h2, h3, hr0]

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
# H2 / Q3, a2' words, tags: the raw setup procedure

`h2q3wz_setup_imeets`: the header `[W, len, T, mid]` is stored at `fr`, the result is `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the header stores. -/
def zHdrMem (μ : ℕ → ℤ) (fr W len T mid : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update μ fr (W : ℤ)) (fr+1) (len : ℤ))
    (fr+2) (T : ℤ)) (fr+3) (mid : ℤ)

section

open H2QS

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3wz_stores_iends {L : ℕ → ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {fr W len T mid : ℕ}
    (hsw : (lim.space : ℤ) ≤ lim.word) (l2 : L 2 = fr) (l10 : L 10 = W) (l11 : L 11 = len)
    (l7 : L 7 = T) (l6 : L 6 = mid) (hsp : fr+4 ≤ lim.space) :
    IEnds lim P d h2q3wzSetupStores ⟨L,μ⟩ r 100 fun σ' r' =>
      σ'.loc 0 = 0 ∧ σ'.mem = zHdrMem μ fr W len T mid ∧ r ⊆ r' ∧ ∀ i < 4, ((fr+i : ℕ) : ℤ) ∈ r' := by
  have hw : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz =>
    le_trans (by exact_mod_cast hz) hsw
  unfold h2q3wzSetupStores
  have a0 : (v 2).Gives lim ⟨L,μ⟩ ((fr : ℕ) : ℤ) := gnat (gv 2) l2
  refine l2wp_store a0 (gnat (gv 10) l10) (by omega) (rv 2) (rv 10) (by simp [Expr.cost]) ?_
  have gA : ∀ (i : ℕ) (σ : State), σ.loc 2 = fr → 1 ≤ i → i ≤ 3 →
      (v 2 +' k i).Gives lim σ ((fr+i : ℕ) : ℤ) := fun i σ h _ _ =>
    l2wp_gA h (hw i (by omega)) (hw _ (by omega))
  refine l2wp_store (σ := ⟨L,Function.update μ fr (W : ℤ)⟩) (gA 1 _ l2 le_rfl (by norm_num))
    (gnat (gv 11) l11) (by omega) (rop (rv 2) (rk 1)) (rv 11) (by simp [Expr.cost]) ?_
  refine l2wp_store (σ := ⟨L,Function.update (Function.update μ fr (W : ℤ)) (fr+1) (len : ℤ)⟩)
    (gA 2 _ l2 (by norm_num) (by norm_num)) (gnat (gv 7) l7) (by omega) (rop (rv 2) (rk 2)) (rv 7)
    (by simp [Expr.cost]) ?_
  refine l2wp_store (σ := ⟨L,Function.update (Function.update (Function.update μ fr (W : ℤ)) (fr+1)
    (len : ℤ)) (fr+2) (T : ℤ)⟩) (gA 3 _ l2 (by norm_num) (by norm_num)) (gnat (gv 6) l6) (by omega)
    (rop (rv 2) (rk 3)) (rv 6) (by simp [Expr.cost]) ?_
  refine IEnds.set (gk (lim := lim) (σ := ⟨L,_⟩) (n := 0) (by omega)).1 (rk 0) (by simp [Expr.cost]) ?_
  rw [(gk (lim := lim) (σ := ⟨L,Function.update (Function.update (Function.update (Function.update μ fr
    (W : ℤ)) (fr+1) (len : ℤ)) (fr+2) (T : ℤ)) (fr+3) (mid : ℤ)⟩) (n := 0) (by omega)).2]
  refine ⟨by simp, rfl, ?_, ?_⟩
  · intro z hz; simp only [Set.mem_insert_iff]; tauto
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp

set_option maxHeartbeats 8000000 in
theorem h2q3wz_setup_imeets {pClog pCeil p : ℕ} (hp : P[p]? = some (h2q3wzSetup pClog pCeil))
    (hClog : P[pClog]? = some pcClog4Body) (hCeil : P[pCeil]? = some pcCeilBody)
    {x : OracleInst} [NeZero x.p] {hp0 : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hD : d < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {b r fr r₁ ctx rc : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (m1 : mem0 (r+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (m3 : mem0 (r+3) = rc)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (s0 : mem0 (rc+4) = (pcB x hp0 : ℤ))
    (lr1 : ((r+1 : ℕ) : ℤ) ∈ live) (lr3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (lc0 : ((ctx : ℕ) : ℤ) ∈ live)
    (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (l4 : ((rc+4 : ℕ) : ℤ) ∈ live)
    (hr : r+3 < lim.space) (hctx : ctx+6 < lim.space) (hrc : rc+4 < lim.space)
    (hr₁ : r₁+1 < lim.space) (hfr : fr+4 ≤ lim.space) :
    IMeets lim P p d [(b : ℤ),(r : ℤ),(fr : ℤ)] mem0 live (60*pcW x hp0+50*x.n+400)
      fun ret μ' r' => ret = 0 ∧ μ' = zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) ∧
        live ⊆ r' ∧ ∀ i < 4, ((fr+i : ℕ) : ℤ) ∈ r' := by
  refine IMeets.of_body hp ?_
  unfold h2q3wzSetup
  refine IEnds.seq 80 (h2q3wi_partA_iends (b := b) (fr := fr) hsw m1 f1 m3 lr1 lr3 lr₁ hr hr₁) ?_
    (by omega)
  rintro σ1 r1 ⟨a1,a2,a3,a4,a5,a6,a7⟩
  subst r1
  refine IEnds.seq (60*pcW x hp0+50*x.n+200)
    (h2q3wc_partB_iends hClog hCeil hn hs hFit hWord hD (σ := σ1) (ctx := ctx) (rec := rc) a4 a5
      (by rw [a6]; exact c0) (by rw [a6]; exact c5) (by rw [a6]; exact c6) (by rw [a6]; exact s0)
      lc0 lc5 lc6 l4 hctx hrc hsw) ?_ (by omega)
  rintro σ2 r2 ⟨b6,b7,b10,b11,bo,bm,brr⟩
  have e2 : σ2.loc 2 = fr := by rw [bo 2 (by norm_num)]; exact a2
  refine (h2q3wz_stores_iends (L := σ2.loc) (μ := σ2.mem) (r := r2) (fr := fr) hsw e2 b10 b11 b7 b6
    hfr).mono (by omega) ?_
  rintro σ3 r3 ⟨o0,o1,o2,o3⟩
  refine ⟨o0, ?_, brr.trans o2, o3⟩
  rw [o1, bm, a6]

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
# H2 / Q3, a2' words, tags: the mark procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

structure ZMarkCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (pl pr W bands A len cnt c : ℕ) : Prop where
  nn_l : ∀ q < len, 0 ≤ μ (pl+q)
  nn_r : ∀ q < len, 0 ≤ μ (pr+q)
  live_l : ∀ q < len, ((pl+q : ℕ) : ℤ) ∈ r0
  live_r : ∀ q < len, ((pr+q : ℕ) : ℤ) ∈ r0
  dis_l : pl+len ≤ A
  dis_r : pr+len ≤ A
  lt_l : ∀ q < len, (μ (pl+q)).toNat < 4^c
  lt_r : ∀ q < len, (μ (pr+q)).toNat < 4^c
  code_lt : ∀ q < len, zCode μ pl pr W bands q < cnt

theorem zMarkMem_read (μ : ℕ → ℤ) (pl pr W bands A j z : ℕ) (hz : z < A) :
    zMarkMem μ pl pr W bands A j z = μ z := by
  classical
  unfold zMarkMem
  rw [if_neg]
  rintro ⟨q, -, hq⟩
  have : A+zCode μ pl pr W bands q = z := by exact_mod_cast hq
  omega

theorem zMarkMem_succ (μ : ℕ → ℤ) (pl pr W bands A j : ℕ) :
    zMarkMem μ pl pr W bands A (j+1) =
      Function.update (zMarkMem μ pl pr W bands A j) (A+zCode μ pl pr W bands j) 1 := by
  classical
  funext z
  by_cases hz : z = A+zCode μ pl pr W bands j
  · subst hz
    simp only [Function.update_self, zMarkMem]
    rw [if_pos]
    exact ⟨j, by omega, rfl⟩
  · rw [Function.update_of_ne hz]
    simp only [zMarkMem]
    by_cases h : ∃ q < j, ((A+zCode μ pl pr W bands q : ℕ) : ℤ) = z
    · rw [if_pos h, if_pos]
      obtain ⟨q, hq, e⟩ := h
      exact ⟨q, by omega, e⟩
    · rw [if_neg h, if_neg]
      rintro ⟨q, hq, e⟩
      by_cases hqj : q = j
      · subst hqj; exact hz (by exact_mod_cast e.symm)
      · exact h ⟨q, by omega, e⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the mark loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ZMarkInv (μ : ℕ → ℤ) (r0 : Set ℤ) (pl pr W bands A len c j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = pl ∧ s.ρ 1 = pr ∧ s.ρ 2 = W ∧ s.ρ 3 = bands ∧ s.ρ 4 = A ∧ s.ρ 5 = len ∧ s.ρ 6 = c ∧
    s.ρ 7 = j ∧ s.μ = zMarkMem μ pl pr W bands A j ∧ r0 ⊆ s.r

theorem h2q3wz_mark_step (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ} {pl pr W bands A len cnt c : ℕ}
    (hc : ZMarkCtx μ r0 pl pr W bands A len cnt c) (j : ℕ) (hj : j < len) (s : SlSt)
    (hs : ZMarkInv μ r0 pl pr W bands A len c j s) :
    ZMarkInv μ r0 pl pr W bands A len c (j+1)
      { smRun (h2q3wzE base) (h2q3wzMarkBody (base+9)) s with
        ρ := Function.update (smRun (h2q3wzE base) (h2q3wzMarkBody (base+9)) s).ρ 7 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := hs
  have e1 := zMarkMem_read μ pl pr W bands A j (pl+j) (by have := hc.dis_l; omega)
  have e2 := zMarkMem_read μ pl pr W bands A j (pr+j) (by have := hc.dis_r; omega)
  simp only [h2q3wzMarkBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_st', Sm.step_call', h2q3wzE, slEv,
    List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2,
    List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨by simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
    by simp [Function.update_apply, h2], by simp [Function.update_apply, h3],
    by simp [Function.update_apply, h4], by simp [Function.update_apply, h5],
    by simp [Function.update_apply, h6], by simp [Function.update_apply], ?_,
    fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩
  rw [zMarkMem_succ]
  simp [zCode]

theorem h2q3wz_mark_iter (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ} {pl pr W bands A len cnt c : ℕ}
    (hc : ZMarkCtx μ r0 pl pr W bands A len cnt c) :
    ∀ j ≤ len, ZMarkInv μ r0 pl pr W bands A len c j
      (smIter (h2q3wzE base) (h2q3wzMarkBody (base+9)) 7 (smRun (h2q3wzE base) []
        (m3init [pl, pr, W, bands, A, len, c] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, ZMarkInv, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _⟩
    funext z
    simp [zMarkMem]
  | succ j ih =>
    intro hj
    exact h2q3wz_mark_step base hc j (by omega) _ (ih (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the side conditions of the mark loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem Sm.ok_set (E : SmEnv) (lim : Limits) (P : Program) (d B x : ℕ) (e : Expr) (s : SlSt) :
    Sm.ok E lim P d B (.set x e) s = slRok s.ρ B e := rfl
theorem Sm.ok_ld (E : SmEnv) (lim : Limits) (P : Program) (d B x : ℕ) (a : Expr) (s : SlSt) :
    Sm.ok E lim P d B (.ld x a) s = (slRok s.ρ B a ∧ slEv s.ρ a < lim.space ∧
      ((slEv s.ρ a : ℕ) : ℤ) ∈ s.r ∧ 0 ≤ s.μ (slEv s.ρ a)) := rfl
theorem Sm.ok_st (E : SmEnv) (lim : Limits) (P : Program) (d B : ℕ) (a e : Expr) (s : SlSt) :
    Sm.ok E lim P d B (.st a e) s = (slRok s.ρ B a ∧ slRok s.ρ B e ∧ slEv s.ρ a < lim.space) := rfl

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem h2q3wz_mark_ok (base : ℕ) (hDv : zDivOk lim P (d+1) base) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) {μ : ℕ → ℤ} {r0 : Set ℤ} {pl pr W bands A len cnt c : ℕ}
    (hc : ZMarkCtx μ r0 pl pr W bands A len cnt c) (hW : 1 ≤ W) (hsp : A+cnt ≤ lim.space)
    (hsB : lim.space ≤ B) (hAl : ∀ q < len, 4*(μ (pl+q)).toNat+4*W ≤ B)
    (hAr : ∀ q < len, 4*(μ (pr+q)).toNat+4*W ≤ B)
    (hprod : ∀ q < len, (μ (pl+q)).toNat/W*bands ≤ B) (hB1 : 1 ≤ B)
    (j : ℕ) (hj : j < len) (s : SlSt) (hs : ZMarkInv μ r0 pl pr W bands A len c j s) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMarkBody (base+9)) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := hs
  have e1 := zMarkMem_read μ pl pr W bands A j (pl+j) (by have := hc.dis_l; omega)
  have e2 := zMarkMem_read μ pl pr W bands A j (pr+j) (by have := hc.dis_r; omega)
  have dl := hc.dis_l
  have dr := hc.dis_r
  have cl := hc.code_lt j hj
  have p1 := hprod j hj
  have a1 := hAl j hj
  have a2 := hAr j hj
  simp only [smOk, h2q3wzMarkBody, Sm.ok_ld, Sm.ok_set, Sm.ok_st, Sm.step_set', Sm.step_ld', Sm.step_st',
    Sm.step_call', zE_div_O, zE_div_Mf, zE_div_Rf, slEv, slRok, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2,
    List.getD_cons_succ, List.getD_cons_zero]
  unfold zCode at cl
  have l1 := hr (hc.live_l j hj)
  have l2 := hr (hc.live_r j hj)
  have n1 := hc.nn_l j hj
  have n2 := hc.nn_r j hj
  refine ⟨⟨⟨trivial, trivial, by omega⟩, by omega, l1, n1⟩, ?_, ⟨⟨trivial, trivial, by omega⟩, by omega, l2, n2⟩, ?_,
    ⟨⟨trivial, trivial, p1⟩, trivial, by omega⟩, ⟨⟨trivial, trivial, by omega⟩, hB1, by omega⟩, trivial⟩
  · exact h2q3wz_ok_div hDv hB hd (by simp [slRok]) (by simp [slRok])
      (by simp [slEv, Function.update_apply, h2]; omega) (by simp [slEv, Function.update_apply, h2]; omega)
  · exact h2q3wz_ok_div hDv hB hd (by simp [slRok]) (by simp [slRok])
      (by simp [slEv, Function.update_apply, h2]; omega) (by simp [slEv, Function.update_apply, h2]; omega)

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
# H2 / Q3, a2' words, tags: the mark procedure contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- A division by `W` of a number below `4^c` costs at most `300·(2c+1)`. -/
theorem zlog_le {a c : ℕ} (h : a < 4^c) : 300*(Nat.log 2 (a+1)+1) ≤ 300*(2*c+1) := by
  have : Nat.log 2 (a+1) ≤ 2*c := by
    have h1 : a+1 ≤ 2^(2*c) := by rw [pow_mul]; norm_num; omega
    calc Nat.log 2 (a+1) ≤ Nat.log 2 (2^(2*c)) := Nat.log_mono_right h1
      _ = 2*c := Nat.log_pow (by norm_num) _
  omega

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxRecDepth 20000 in
theorem h2q3wz_mark_cost (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ} {pl pr W bands A len cnt c : ℕ}
    (hc : ZMarkCtx μ r0 pl pr W bands A len cnt c) (j : ℕ) (hj : j < len) (s : SlSt)
    (hs : ZMarkInv μ r0 pl pr W bands A len c j s) :
    smCost (h2q3wzE base) (h2q3wzMarkBody (base+9)) s ≤ 600*(2*c+1)+100 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hm, hr⟩ := hs
  have e1 := zMarkMem_read μ pl pr W bands A j (pl+j) (by have := hc.dis_l; omega)
  have e2 := zMarkMem_read μ pl pr W bands A j (pr+j) (by have := hc.dis_r; omega)
  have z1 := zlog_le (hc.lt_l j hj)
  have z2 := zlog_le (hc.lt_r j hj)
  simp only [smCost, h2q3wzMarkBody, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_st', Sm.step_call',
    zE_div_O, zE_div_Mf, zE_div_Rf, zE_div_Tc, slEv, Expr.cost, List.map, List.sum_cons, List.sum_nil,
    Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2,
    List.getD_cons_succ, List.getD_cons_zero]
  omega

theorem h2q3wz_mark_imeets (base : ℕ) {p : ℕ} (hDv : zDivOk lim P (d+1) base) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (h2q3wzMark (base+9)))
    {μ : ℕ → ℤ} {r0 : Set ℤ} {pl pr W bands A len cnt c : ℕ}
    (hc : ZMarkCtx μ r0 pl pr W bands A len cnt c) (hW : 1 ≤ W) (hsp : A+cnt ≤ lim.space)
    (hsB : lim.space ≤ B) (hAl : ∀ q < len, 4*(μ (pl+q)).toNat+4*W ≤ B)
    (hAr : ∀ q < len, 4*(μ (pr+q)).toNat+4*W ≤ B)
    (hprod : ∀ q < len, (μ (pl+q)).toNat/W*bands ≤ B) (hB1 : 1 ≤ B) (hn : (len : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pl : ℤ), (pr : ℤ), (W : ℤ), (bands : ℤ), (A : ℤ), (len : ℤ), (c : ℤ)] μ r0
      ((h2q3wzE base).Tc (base+3) [pl, pr, W, bands, A, len, c])
      fun ret μ' r' => ret = ((h2q3wzE base).O (base+3) [pl, pr, W, bands, A, len, c] μ : ℕ) ∧
        μ' = (h2q3wzE base).Mf (base+3) [pl, pr, W, bands, A, len, c] μ ∧
        (h2q3wzE base).Rf (base+3) [pl, pr, W, bands, A, len, c] r0 ⊆ r' := by
  have hit := h2q3wz_mark_iter base hc
  have h := m3proc3_imeets (d := d) (h2q3wzE base) hB [] h2q3wzMarkPost (h2q3wzMarkBody (base+9)) 7 (v 5) len
    [pl, pr, W, bands, A, len, c] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine h.mono ?_ ?_
    · rw [zE_mark_Tc]
      unfold m3cost
      have hb : ∀ j ∈ Finset.range len, (1 + smCost (h2q3wzE base) (h2q3wzMarkBody (base+9))
          (smIter (h2q3wzE base) (h2q3wzMarkBody (base+9)) 7 (smRun (h2q3wzE base) []
            (m3init [pl, pr, W, bands, A, len, c] μ r0)) j) + 7) ≤ 600*(2*c+1)+110 := by
        intro j hj
        have := h2q3wz_mark_cost base hc j (Finset.mem_range.mp hj) _ (hit j (Finset.mem_range.mp hj).le)
        omega
      have := Finset.sum_le_sum hb
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      simp [smCost, Sm.cost, Expr.cost, h2q3wzMarkPost, List.getD, Expr.cost] at this ⊢
      nlinarith
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h0, h1', h2', h3', h4, h5, h6, h7, hm, hr⟩ := hit len le_rfl
      simp only [m3fin] at h1 h2 h3
      generalize smIter (h2q3wzE base) (h2q3wzMarkBody (base+9)) 7 (smRun (h2q3wzE base) []
        (m3init [pl, pr, W, bands, A, len, c] μ r0)) len = s at h0 h1' h2' h3' h4 h5 h6 h7 hm hr h1 h2 h3
      simp only [smRun, h2q3wzMarkPost, Sm.step_set', slEv, Function.update_apply] at h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, zE_mark_O]; simp [h4]
      · rw [h2, hm, zE_mark_Mf]; simp
      · rw [zE_mark_Rf]; exact hr.trans h3
  · simp [smOk]
  · simp [h2q3wzMarkBody, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, -, h5, -, -, -, -⟩ := hit j hj
    exact ⟨by simp [slRok], by simp only [slEv]; exact h5⟩
  · intro j hj
    exact h2q3wz_mark_ok base hDv hd hB hc hW hsp hsB hAl hAr hprod hB1 j hj _ (hit j hj.le)
  · simp [smOk, h2q3wzMarkPost, Sm.ok_set, slRok]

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
# H2 / Q3, a2' words, tags: the request loop, invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

structure ZFinCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ) :
    Prop where
  hN : N = len*runs
  runs_pos : 1 ≤ runs
  n2_pos : 1 ≤ n2
  cols_pos : 1 ≤ cols
  W_pos : 1 ≤ W
  nn_l : ∀ q < len, 0 ≤ μ (pl+q)
  nn_r : ∀ q < len, 0 ≤ μ (pr+q)
  live_l : ∀ q < len, ((pl+q : ℕ) : ℤ) ∈ r0
  live_r : ∀ q < len, ((pr+q : ℕ) : ℤ) ∈ r0
  nn_a : ∀ q < len, 0 ≤ μ (A+zCode μ pl pr W bands q)
  live_a : ∀ q < len, ((A+zCode μ pl pr W bands q : ℕ) : ℤ) ∈ r0
  code_lt : ∀ q < len, zCode μ pl pr W bands q < cnt
  dis_l : pl+len ≤ reqT
  dis_r : pr+len ≤ reqT
  dis_rj : reqT+N ≤ jobT
  dis_ja : jobT+N ≤ A
  lt_z : ∀ z < N, z < 4^c
  lt_q : ∀ z < N, z/runs < 4^c
  lt_s : ∀ z < N, zSeed runs n2 z < 4^c
  lt_l : ∀ q < len, (μ (pl+q)).toNat < 4^c
  lt_r : ∀ q < len, (μ (pr+q)).toNat < 4^c

theorem zFinPart_read (μ : ℕ → ℤ) (pl pr W bands A runs n2 cols chunks reqT jobT j z : ℕ)
    (h1 : ¬ (reqT ≤ z ∧ z < reqT+j)) (h2 : ¬ (jobT ≤ z ∧ z < jobT+j)) :
    zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j z = μ z := by
  simp [zFinPart, h1, h2]

theorem zFinPart_succ (μ : ℕ → ℤ) (pl pr W bands A runs n2 cols chunks reqT jobT N j : ℕ)
    (hj : j < N) (hd : reqT+N ≤ jobT) :
    zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT (j+1) =
      Function.update (Function.update (zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j)
        (reqT+j) ((zReq μ pl pr W bands A runs n2 cols chunks j : ℕ) : ℤ))
        (jobT+j) ((zJob runs n2 cols j : ℕ) : ℤ) := by
  funext z
  simp only [zFinPart, Function.update_apply]
  by_cases h2 : z = jobT+j
  · subst h2
    have c1 : ¬ (reqT ≤ jobT+j ∧ jobT+j < reqT+(j+1)) := by omega
    have c2 : jobT ≤ jobT+j ∧ jobT+j < jobT+(j+1) := by omega
    simp [c1, c2]
  · by_cases h1 : z = reqT+j
    · subst h1
      have c1 : reqT ≤ reqT+j ∧ reqT+j < reqT+(j+1) := by omega
      have c1' : reqT ≠ jobT := by omega
      simp [c1, c1']
    · by_cases a1 : reqT ≤ z ∧ z < reqT+j
      · have a1' : reqT ≤ z ∧ z < reqT+(j+1) := ⟨a1.1, by omega⟩
        simp [h1, h2, a1, a1']
      · have a1' : ¬ (reqT ≤ z ∧ z < reqT+(j+1)) := by omega
        by_cases a2 : jobT ≤ z ∧ z < jobT+j
        · have a2' : jobT ≤ z ∧ z < jobT+(j+1) := ⟨a2.1, by omega⟩
          simp [h1, h2, a1, a1', a2, a2']
        · have a2' : ¬ (jobT ≤ z ∧ z < jobT+(j+1)) := by omega
          simp [h1, h2, a1, a1', a2, a2']

def ZFinInv (μ : ℕ → ℤ) (r0 : Set ℤ) (pl pr W bands A runs n2 cols chunks reqT jobT N c j : ℕ)
    (s : SlSt) : Prop :=
  s.ρ 0 = pl ∧ s.ρ 1 = pr ∧ s.ρ 2 = W ∧ s.ρ 3 = bands ∧ s.ρ 4 = A ∧ s.ρ 5 = runs ∧ s.ρ 6 = n2 ∧
    s.ρ 7 = cols ∧ s.ρ 8 = chunks ∧ s.ρ 9 = reqT ∧ s.ρ 10 = jobT ∧ s.ρ 11 = N ∧ s.ρ 12 = c ∧
    s.ρ 13 = j ∧
    s.μ = zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j ∧ r0 ⊆ s.r ∧
    m3cells reqT j ∪ m3cells jobT j ⊆ s.r

theorem h2q3wz_fin_step (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ}
    {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (hc : ZFinCtx μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c) (j : ℕ) (hj : j < N)
    (s : SlSt) (hs : ZFinInv μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N c j s) :
    ZFinInv μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N c (j+1)
      { smRun (h2q3wzE base) (h2q3wzFinBody (base+9)) s with
        ρ := Function.update (smRun (h2q3wzE base) (h2q3wzFinBody (base+9)) s).ρ 13 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hr, hcl⟩ := hs
  have hq : j/runs < len := by
    rw [Nat.div_lt_iff_lt_mul hc.runs_pos]; have := hc.hN; rw [this] at hj; omega
  have e1 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pl+j/runs) = μ (pl+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_l; omega) (by have := hc.dis_l; have := hc.dis_rj; omega)
  have e2 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pr+j/runs) = μ (pr+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_r; omega) (by have := hc.dis_r; have := hc.dis_rj; omega)
  have e3 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (A+zCode μ pl pr W bands (j/runs)) =
      μ (A+zCode μ pl pr W bands (j/runs)) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_ja; have := hc.dis_rj; omega)
      (by have := hc.dis_ja; have := hc.dis_rj; omega)
  unfold zCode at e3
  simp only [h2q3wzFinBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_st', Sm.step_call', zE_div_O,
    zE_div_Mf, zE_div_Rf, slEv, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10, h11, h12, h13, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2, e3,
    List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨by simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
    by simp [Function.update_apply, h2], by simp [Function.update_apply, h3],
    by simp [Function.update_apply, h4], by simp [Function.update_apply, h5],
    by simp [Function.update_apply, h6], by simp [Function.update_apply, h7],
    by simp [Function.update_apply, h8], by simp [Function.update_apply, h9],
    by simp [Function.update_apply, h10], by simp [Function.update_apply, h11],
    by simp [Function.update_apply, h12], by simp [Function.update_apply], ?_,
    fun z hz => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hr hz)), ?_⟩
  · rw [zFinPart_succ μ pl pr W bands A runs n2 cols chunks reqT jobT N j hj hc.dis_rj]
    simp only [zReq, zJob, zSeed, zCode]
  · intro z hz
    rcases hz with hz | hz <;> simp only [m3cells, Set.mem_ofPred_eq] at hz
    · by_cases h : z = ((reqT+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hcl (Or.inl ?_)))
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega
    · by_cases h : z = ((jobT+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hcl (Or.inr ?_)))
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem h2q3wz_fin_iter (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ}
    {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (hc : ZFinCtx μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c) :
    ∀ j ≤ N, ZFinInv μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N c j
      (smIter (h2q3wzE base) (h2q3wzFinBody (base+9)) 13 (smRun (h2q3wzE base) []
        (m3init [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, ZFinInv, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp only [zFinPart, Nat.add_zero]; rw [if_neg (by omega), if_neg (by omega)]
    · intro z hz
      rcases hz with hz | hz <;> simp only [m3cells, Set.mem_ofPred_eq] at hz <;> omega
  | succ j ih =>
    intro hj
    exact h2q3wz_fin_step base hc j (by omega) _ (ih (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the side conditions of the request loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The word bounds of request `z`. -/
def ZFinBnd (μ : ℕ → ℤ) (pl pr W bands A runs n2 cols chunks B z : ℕ) : Prop :=
  4*z+4*runs ≤ B ∧ 4*(z/runs)+4*n2 ≤ B ∧ 4*zSeed runs n2 z+4*cols ≤ B ∧
    (μ (A+zCode μ pl pr W bands (z/runs))).toNat*chunks ≤ B ∧
    zReq μ pl pr W bands A runs n2 cols chunks z ≤ B ∧
    4*(μ (pl+z/runs)).toNat+4*W ≤ B ∧ 4*(μ (pr+z/runs)).toNat+4*W ≤ B ∧
    (μ (pl+z/runs)).toNat/W*bands ≤ B

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxHeartbeats 1600000 in
theorem h2q3wz_fin_ok (base : ℕ) (hDv : zDivOk lim P (d+1) base) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) {μ : ℕ → ℤ} {r0 : Set ℤ}
    {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (hc : ZFinCtx μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c)
    (hsp : A+cnt ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hbnd : ∀ z < N, ZFinBnd μ pl pr W bands A runs n2 cols chunks B z)
    (j : ℕ) (hj : j < N) (s : SlSt)
    (hs : ZFinInv μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N c j s) :
    smOk (h2q3wzE base) lim P d B (h2q3wzFinBody (base+9)) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hr, hcl⟩ := hs
  have hq : j/runs < len := by
    rw [Nat.div_lt_iff_lt_mul hc.runs_pos]; have := hc.hN; rw [this] at hj; omega
  have e1 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pl+j/runs) = μ (pl+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_l; omega) (by have := hc.dis_l; have := hc.dis_rj; omega)
  have e2 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pr+j/runs) = μ (pr+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_r; omega) (by have := hc.dis_r; have := hc.dis_rj; omega)
  have e3 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (A+zCode μ pl pr W bands (j/runs)) =
      μ (A+zCode μ pl pr W bands (j/runs)) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_ja; have := hc.dis_rj; omega)
      (by have := hc.dis_ja; have := hc.dis_rj; omega)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hbnd j hj
  have cl := hc.code_lt _ hq
  have la := hc.live_a _ hq
  have na := hc.nn_a _ hq
  have hS : zSeed runs n2 j = j/runs/n2*runs+(j-j/runs*runs) := rfl
  have f1 : j/runs*runs ≤ j := Nat.div_mul_le_self _ _
  have f4 : zSeed runs n2 j/cols*cols ≤ zSeed runs n2 j := Nat.div_mul_le_self _ _
  have hdA := hc.dis_ja
  have hdR := hc.dis_rj
  have hrp := hc.runs_pos
  have hn2 := hc.n2_pos
  have hcp := hc.cols_pos
  have hWp := hc.W_pos
  unfold zReq at b5
  unfold zCode at cl la na b4 b5 e3
  rw [hS] at b3 f4 b5
  have hz : zSeed runs n2 j = j/runs/n2*runs+(j-j/runs*runs) := hS
  simp only [smOk, h2q3wzFinBody, Sm.ok_ld, Sm.ok_set, Sm.ok_st, Sm.step_set', Sm.step_ld', Sm.step_st',
    Sm.step_call', zE_div_O, zE_div_Mf, zE_div_Rf, slEv, slRok, List.map, Function.update_apply, h0, h1, h2,
    h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2, e3,
    List.getD_cons_succ, List.getD_cons_zero]
  have l1 := hr (hc.live_l _ hq)
  have l2 := hr (hc.live_r _ hq)
  have n1 := hc.nn_l _ hq
  have n2' := hc.nn_r _ hq
  have hdl := hc.dis_l
  have hdr := hc.dis_r
  and_intros <;> first
    | exact trivial
    | exact h2q3wz_ok_div hDv hB hd (by simp [slRok]) (by simp [slRok])
        (by simp [slEv, Function.update_apply, h5, h6, h7, h2]; omega)
        (by simp [slEv, Function.update_apply, h5, h6, h7, h2]; omega)
    | exact b5 | exact hr la | exact l1 | exact l2 | exact n1 | exact n2' | exact la | exact na
    | omega
    | (trace_state; fail)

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
# H2 / Q3, a2' words, tags: the request procedure contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem h2q3wz_fin_cost (base : ℕ) {μ : ℕ → ℤ} {r0 : Set ℤ}
    {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (hc : ZFinCtx μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c) (j : ℕ) (hj : j < N)
    (s : SlSt) (hs : ZFinInv μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N c j s) :
    smCost (h2q3wzE base) (h2q3wzFinBody (base+9)) s ≤ 1500*(2*c+1)+400 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hr, hcl⟩ := hs
  have hq : j/runs < len := by
    rw [Nat.div_lt_iff_lt_mul hc.runs_pos]; have := hc.hN; rw [this] at hj; omega
  have e1 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pl+j/runs) = μ (pl+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_l; omega) (by have := hc.dis_l; have := hc.dis_rj; omega)
  have e2 : zFinPart μ pl pr W bands A runs n2 cols chunks reqT jobT j (pr+j/runs) = μ (pr+j/runs) :=
    zFinPart_read _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have := hc.dis_r; omega) (by have := hc.dis_r; have := hc.dis_rj; omega)
  have z1 := zlog_le (hc.lt_z j hj)
  have z2 := zlog_le (hc.lt_q j hj)
  have z3 := zlog_le (hc.lt_s j hj)
  have z4 := zlog_le (hc.lt_l _ hq)
  have z5 := zlog_le (hc.lt_r _ hq)
  have hS : zSeed runs n2 j = j/runs/n2*runs+(j-j/runs*runs) := rfl
  rw [hS] at z3
  simp only [smCost, h2q3wzFinBody, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_st', Sm.step_call',
    zE_div_O, zE_div_Mf, zE_div_Rf, zE_div_Tc, slEv, Expr.cost, List.map, List.sum_cons, List.sum_nil,
    Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false, e1, e2,
    List.getD_cons_succ, List.getD_cons_zero]
  linarith

theorem h2q3wz_fin_imeets (base : ℕ) {p : ℕ} (hDv : zDivOk lim P (d+1) base) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some (h2q3wzFin (base+9)))
    {μ : ℕ → ℤ} {r0 : Set ℤ}
    {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (hc : ZFinCtx μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c)
    (hsp : A+cnt ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hbnd : ∀ z < N, ZFinBnd μ pl pr W bands A runs n2 cols chunks B z) (hn : (N : ℤ) ≤ lim.word) :
    IMeets lim P p d [(pl : ℤ), (pr : ℤ), (W : ℤ), (bands : ℤ), (A : ℤ), (runs : ℤ), (n2 : ℤ), (cols : ℤ),
        (chunks : ℤ), (reqT : ℤ), (jobT : ℤ), (N : ℤ), (c : ℤ)] μ r0
      ((h2q3wzE base).Tc (base+5) [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c])
      fun ret μ' r' => ret = ((h2q3wzE base).O (base+5) [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ : ℕ) ∧
        μ' = (h2q3wzE base).Mf (base+5) [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ ∧
        (h2q3wzE base).Rf (base+5) [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] r0 ⊆ r' := by
  have hit := h2q3wz_fin_iter base hc
  have h := m3proc3_imeets (d := d) (h2q3wzE base) hB [] h2q3wzFinPost (h2q3wzFinBody (base+9)) 13 (v 11) N
    [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn
  · refine h.mono ?_ ?_
    · rw [zE_fin_Tc]
      unfold m3cost
      have hb : ∀ j ∈ Finset.range N, (1 + smCost (h2q3wzE base) (h2q3wzFinBody (base+9))
          (smIter (h2q3wzE base) (h2q3wzFinBody (base+9)) 13 (smRun (h2q3wzE base) []
            (m3init [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ r0)) j) + 7)
            ≤ 1500*(2*c+1)+500 := by
        intro j hj
        have := h2q3wz_fin_cost base hc j (Finset.mem_range.mp hj) _ (hit j (Finset.mem_range.mp hj).le)
        omega
      have := Finset.sum_le_sum hb
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      simp [smCost, Sm.cost, Expr.cost, h2q3wzFinPost, List.getD] at this ⊢
      nlinarith
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h0, h1', h2', h3', h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hr, hcl⟩ := hit N le_rfl
      simp only [m3fin] at h1 h2 h3
      generalize smIter (h2q3wzE base) (h2q3wzFinBody (base+9)) 13 (smRun (h2q3wzE base) []
        (m3init [pl, pr, W, bands, A, runs, n2, cols, chunks, reqT, jobT, N, c] μ r0)) N = s at h0 h1' h2' h3' h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hm hr hcl h1 h2 h3
      simp only [smRun, h2q3wzFinPost, Sm.step_set', slEv, Function.update_apply] at h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, zE_fin_O]; simp [h9]
      · rw [h2, hm, zE_fin_Mf]; simp [hc.hN]
      · rw [zE_fin_Rf]
        intro z hz
        rcases hz with ((hz | hz) | hz)
        · exact h3 (hr hz)
        · exact h3 (hcl (Or.inl hz))
        · exact h3 (hcl (Or.inr hz))
  · simp [smOk]
  · simp [h2q3wzFinBody, Sm.dest]
  · intro j hj
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h11, -, -, -, -, -⟩ := hit j hj
    exact ⟨by simp [slRok], by simp only [slEv]; exact h11⟩
  · intro j hj
    exact h2q3wz_fin_ok base hDv hd hB hc hsp hsB hB1 hbnd j hj _ (hit j hj.le)
  · simp [smOk, h2q3wzFinPost, Sm.ok_set, slRok]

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
# H2 / Q3, a2' words, tags: the main block, segment 1 (the loads)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem zsmCost_append (l1 l2 : List Sm) (s : SlSt) :
    smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s) := by
  induction l1 generalizing s with
  | nil => simp [smCost, smRun]
  | cons a l ih => simp only [List.cons_append, smCost, smRun, ih]; omega

/-- The inputs of the loads. -/
structure ZLd (μ : ℕ → ℤ) (r0 : Set ℤ) (space r fr r₁ qw rc wid ctx pl pr n s p W len T mid : ℕ) :
    Prop where
  m1 : μ (r+1) = r₁
  m2 : μ (r+2) = qw
  m3 : μ (r+3) = rc
  m4 : μ (r+4) = wid
  f1 : μ (r₁+1) = ctx
  g2 : μ (rc+2) = pl
  g3 : μ (rc+3) = pr
  c0 : μ ctx = n
  c5 : μ (ctx+5) = s
  c6 : μ (ctx+6) = p
  h0 : μ fr = W
  h1 : μ (fr+1) = len
  h2 : μ (fr+2) = T
  h3 : μ (fr+3) = mid
  l : ∀ a ∈ [r+1, r+2, r+3, r+4, r₁+1, rc+2, rc+3, ctx, ctx+5, ctx+6, fr, fr+1, fr+2, fr+3],
    a < space ∧ ((a : ℕ) : ℤ) ∈ r0

theorem h2q3wz_seg1 (hsB : lim.space ≤ B) {r0 : Set ℤ} {μ : ℕ → ℤ}
    {r fr r₁ qw rc wid ctx pl pr n s p W len T mid : ℕ} (hc : ZLd μ r0 lim.space r fr r₁ qw rc wid ctx pl pr
      n s p W len T mid) (st : SlSt) (hμ : st.μ = μ) (hr : st.r = r0) (h1 : st.ρ 1 = r) (h2 : st.ρ 2 = fr) :
    smOk E lim P d B h2q3wzMain1 st ∧
    ((smRun E h2q3wzMain1 st).ρ 3 = r₁ ∧ (smRun E h2q3wzMain1 st).ρ 4 = ctx ∧
      (smRun E h2q3wzMain1 st).ρ 5 = qw ∧ (smRun E h2q3wzMain1 st).ρ 6 = rc ∧
      (smRun E h2q3wzMain1 st).ρ 7 = wid ∧ (smRun E h2q3wzMain1 st).ρ 8 = pl ∧
      (smRun E h2q3wzMain1 st).ρ 9 = pr ∧ (smRun E h2q3wzMain1 st).ρ 10 = n ∧
      (smRun E h2q3wzMain1 st).ρ 11 = s ∧ (smRun E h2q3wzMain1 st).ρ 12 = p ∧
      (smRun E h2q3wzMain1 st).ρ 13 = W ∧ (smRun E h2q3wzMain1 st).ρ 14 = len ∧
      (smRun E h2q3wzMain1 st).ρ 15 = T ∧ (smRun E h2q3wzMain1 st).ρ 16 = mid ∧
      ∀ i, (i < 3 ∨ 16 < i) → (smRun E h2q3wzMain1 st).ρ i = st.ρ i) ∧
    (smRun E h2q3wzMain1 st).μ = μ ∧ (smRun E h2q3wzMain1 st).r = r0 := by
  obtain ⟨m1,m2,m3,m4,f1,g2,g3,c0,c5,c6,h0,h1',h2',h3',l⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at l
  obtain ⟨⟨a1,b1⟩,⟨a2,b2⟩,⟨a3,b3⟩,⟨a4,b4⟩,⟨a5,b5⟩,⟨a6,b6⟩,⟨a7,b7⟩,⟨a8,b8⟩,⟨a9,b9⟩,⟨a10,b10⟩,⟨a11,b11⟩,
    ⟨a12,b12⟩,⟨a13,b13⟩,⟨a14,b14⟩⟩ := l
  obtain ⟨ρ, μ0, r00⟩ := st
  simp only at hμ hr h1 h2
  subst hμ hr
  simp only [h2q3wzMain1, smOk, smRun, Sm.ok_ld, Sm.step_ld', slEv, slRok, Function.update_apply, h1, h2,
    m1, f1, m2, m3, m4, g2, g3, c0, c5, c6, h0, h1', h2', h3', Int.toNat_natCast,
    Nat.reduceEqDiff, reduceIte, OfNat.ofNat_ne_zero, ite_false, Nat.add_eq_left, Nat.add_left_cancel_iff]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | exact trivial | assumption | omega
  · and_intros
    all_goals first | trivial | skip
    intro i hi
    rcases hi with hi | hi <;> simp [Function.update_apply, show i ≠ 3 by omega,
        show i ≠ 4 by omega, show i ≠ 5 by omega, show i ≠ 6 by omega, show i ≠ 7 by omega,
        show i ≠ 8 by omega, show i ≠ 9 by omega, show i ≠ 10 by omega, show i ≠ 11 by omega,
        show i ≠ 12 by omega, show i ≠ 13 by omega, show i ≠ 14 by omega, show i ≠ 15 by omega,
        show i ≠ 16 by omega]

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
# H2 / Q3, a2' words, tags: `Sm.ok` of the calls of the main block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem zok_clog (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (hp : P[base+7]? = some pcClog4Body)
    {x : ℕ} {e : Expr} {s : SlSt} (he : slRok s.ρ B e) (h4 : 4^Nat.clog 4 (slEv s.ρ e) ≤ B)
    (hB4 : 4 ≤ B) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+7) [k 1, e] x) s := by
  refine ⟨?_, hd, by simp [h2q3wzE], fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · exact (show 1 ≤ B by omega)
    · exact he
  · have := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (p := base+7) (s := 1) (q := slEv s.ρ e)
      (B := B) (μ := s.μ) (r := r0) hp hB (by simpa using h4) hB4
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv]
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h2q3wzE, h1, slEv]
    · simp [h2q3wzE, h2]
    · simp [h2q3wzE]; exact hr0.trans h3

theorem zok_pow (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (hp : P[base+2]? = some h2q3wzPow)
    {x : ℕ} {e : Expr} {s : SlSt} (he : slRok s.ρ B e) (h4 : 2^(slEv s.ρ e) ≤ B) (h2 : 2 ≤ B)
    (hn : ((slEv s.ρ e : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+2) [k 2, e] x) s := by
  refine ⟨?_, hd, by simp [h2q3wzE], fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl
    · exact h2
    · exact he
  · have := h2q3wz_pow_imeets (lim := lim) (P := P) (d := d+1) (h2q3wzE base) hB hp 2 (slEv s.ρ e) s.μ r0
      (by norm_num) h4 h2 hn
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv]
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h2q3wzE, h1, slEv]
    · simp [h2q3wzE, h2]
    · simp [h2q3wzE]; exact hr0.trans h3

theorem zok_zero (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (hp : P[base+6]? = some h2q3m3Zero)
    {x : ℕ} {e1 e2 : Expr} {s : SlSt} (h1 : slRok s.ρ B e1) (h2 : slRok s.ρ B e2)
    (hsp : slEv s.ρ e1+slEv s.ρ e2 ≤ lim.space) (hsB : lim.space ≤ B)
    (hn : ((slEv s.ρ e2 : ℕ) : ℤ) ≤ lim.word) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+6) [e1, e2] x) s := by
  refine ⟨?_, hd, ?_, fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl <;> assumption
  · simp [h2q3wzE]
  · have := h2q3m3Zero_imeets (lim := lim) (P := P) (d := d+1) (h2q3wzE base) hB hp (slEv s.ρ e1)
      (slEv s.ρ e2) s.μ r0 hsp hsB hn
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv]
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h2q3wzE, h1, slEv]
    · simp [h2q3wzE, h2, slEv]
    · simp [h2q3wzE, slEv]; exact ⟨hr0.trans h3, h4⟩

theorem zok_scan (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth) (hp : P[base+4]? = some h2q3wzScan)
    {x : ℕ} {s : SlSt} {A cnt : ℕ} (hA : s.ρ 37 = A) (hc : s.ρ 38 = cnt)
    (hsp : A+cnt ≤ lim.space) (hsB : lim.space ≤ B)
    (hnn : ∀ c < cnt, 0 ≤ s.μ (A+c)) (hlive : ∀ c < cnt, ((A+c : ℕ) : ℤ) ∈ s.r)
    (htot : ∑ c ∈ Finset.range cnt, (s.μ (A+c)).toNat ≤ B) (hn : (cnt : ℤ) ≤ lim.word) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+4) [v 37, v 38] x) s := by
  refine ⟨?_, hd, by simp [h2q3wzE], fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl <;> trivial
  · have := h2q3wz_scan_imeets (lim := lim) (P := P) (d := d+1) (h2q3wzE base) hB hp A cnt s.μ r0 hsp hsB hnn
      (fun c hc' => hr0 (hlive c hc')) htot hn
    rw [show (List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv s.ρ) [v 37, v 38])) = [(A : ℤ), (cnt : ℤ)] by
      simp [slEv, hA, hc]]
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv, hA, hc]
    rintro ret μ' r' ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [h2q3wzE, h1, slEv, hA]
    · simp [h2q3wzE, h2, slEv, hA, hc]
    · simp [h2q3wzE]; exact hr0.trans h3

theorem zok_mark (hDv : zDivOk lim P (d+2) base) (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : P[base+3]? = some (h2q3wzMark (base+9)))
    {x : ℕ} {s : SlSt} {pl pr W bands A len cnt c : ℕ} (e8 : s.ρ 8 = pl) (e9 : s.ρ 9 = pr)
    (e13 : s.ρ 13 = W) (e23 : s.ρ 23 = bands) (e37 : s.ρ 37 = A) (e14 : s.ρ 14 = len) (e40 : s.ρ 40 = c)
    (hc : ZMarkCtx s.μ s.r pl pr W bands A len cnt c) (hW : 1 ≤ W) (hsp : A+cnt ≤ lim.space)
    (hsB : lim.space ≤ B) (hAl : ∀ q < len, 4*(s.μ (pl+q)).toNat+4*W ≤ B)
    (hAr : ∀ q < len, 4*(s.μ (pr+q)).toNat+4*W ≤ B)
    (hprod : ∀ q < len, (s.μ (pl+q)).toNat/W*bands ≤ B) (hB1 : 1 ≤ B) (hn : (len : ℤ) ≤ lim.word) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+3) [v 8, v 9, v 13, v 23, v 37, v 14, v 40] x) s := by
  refine ⟨?_, by omega, by simp [h2q3wzE], fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · have hc' : ZMarkCtx s.μ r0 pl pr W bands A len cnt c :=
      { nn_l := hc.nn_l, nn_r := hc.nn_r, live_l := fun q hq => hr0 (hc.live_l q hq),
        live_r := fun q hq => hr0 (hc.live_r q hq), dis_l := hc.dis_l, dis_r := hc.dis_r,
        lt_l := hc.lt_l, lt_r := hc.lt_r, code_lt := hc.code_lt }
    have := h2q3wz_mark_imeets (lim := lim) (P := P) (d := d+1) base hDv hd hB hp hc' hW hsp hsB hAl hAr hprod
      hB1 hn
    rw [show (List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv s.ρ) [v 8, v 9, v 13, v 23, v 37, v 14, v 40])) =
      [(pl : ℤ), (pr : ℤ), (W : ℤ), (bands : ℤ), (A : ℤ), (len : ℤ), (c : ℤ)] by
      simp [slEv, e8, e9, e13, e23, e37, e14, e40]]
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv, e8, e9, e13, e23, e37, e14, e40]
    rintro ret μ' r' ⟨h1, h2, h3⟩
    simp [h2q3wzE, slEv, e8, e9, e13, e23, e37, e14, e40] at h1 h2 h3 ⊢
    exact ⟨h1, h2, hr0.trans h3⟩

theorem zok_fin (hDv : zDivOk lim P (d+2) base) (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hp : P[base+5]? = some (h2q3wzFin (base+9)))
    {x : ℕ} {s : SlSt} {pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c : ℕ}
    (e8 : s.ρ 8 = pl) (e9 : s.ρ 9 = pr) (e13 : s.ρ 13 = W) (e23 : s.ρ 23 = bands) (e37 : s.ρ 37 = A)
    (e17 : s.ρ 17 = runs) (e33 : s.ρ 33 = n2) (e29 : s.ρ 29 = cols) (e32 : s.ρ 32 = chunks)
    (e34 : s.ρ 34 = reqT) (e35 : s.ρ 35 = jobT) (e18 : s.ρ 18 = N) (e40 : s.ρ 40 = c)
    (hc : ZFinCtx s.μ s.r pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c)
    (hsp : A+cnt ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hbnd : ∀ z < N, ZFinBnd s.μ pl pr W bands A runs n2 cols chunks B z) (hn : (N : ℤ) ≤ lim.word) :
    Sm.ok (h2q3wzE base) lim P d B (.call (base+5) [v 8, v 9, v 13, v 23, v 37, v 17, v 33, v 29, v 32,
      v 34, v 35, v 18, v 40] x) s := by
  refine ⟨?_, by omega, ?_, fun r0 hr0 => ?_⟩
  · intro e' he'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · simp [h2q3wzE]; exact Set.subset_union_left.trans Set.subset_union_left
  · have hc' : ZFinCtx s.μ r0 pl pr W bands A runs n2 cols chunks reqT jobT N len cnt c :=
      { hN := hc.hN, runs_pos := hc.runs_pos, n2_pos := hc.n2_pos, cols_pos := hc.cols_pos,
        W_pos := hc.W_pos, nn_l := hc.nn_l, nn_r := hc.nn_r,
        live_l := fun q hq => hr0 (hc.live_l q hq), live_r := fun q hq => hr0 (hc.live_r q hq),
        nn_a := hc.nn_a, live_a := fun q hq => hr0 (hc.live_a q hq), code_lt := hc.code_lt,
        dis_l := hc.dis_l, dis_r := hc.dis_r, dis_rj := hc.dis_rj, dis_ja := hc.dis_ja,
        lt_z := hc.lt_z, lt_q := hc.lt_q, lt_s := hc.lt_s, lt_l := hc.lt_l, lt_r := hc.lt_r }
    have := h2q3wz_fin_imeets (lim := lim) (P := P) (d := d+1) base hDv hd hB hp hc' hsp hsB hB1 hbnd hn
    rw [show (List.map (fun z : ℕ => (z : ℤ)) (List.map (slEv s.ρ) [v 8, v 9, v 13, v 23, v 37, v 17, v 33,
        v 29, v 32, v 34, v 35, v 18, v 40])) = [(pl : ℤ), (pr : ℤ), (W : ℤ), (bands : ℤ), (A : ℤ),
        (runs : ℤ), (n2 : ℤ), (cols : ℤ), (chunks : ℤ), (reqT : ℤ), (jobT : ℤ), (N : ℤ), (c : ℤ)] by
      simp [slEv, e8, e9, e13, e23, e37, e17, e33, e29, e32, e34, e35, e18, e40]]
    refine this.mono ?_ ?_
    · simp [h2q3wzE, slEv, e8, e9, e13, e23, e37, e17, e33, e29, e32, e34, e35, e18, e40]
    rintro ret μ' r' ⟨h1, h2, h3⟩
    simp [h2q3wzE, slEv, e8, e9, e13, e23, e37, e17, e33, e29, e32, e34, e35, e18, e40] at h1 h2 h3 ⊢
    exact ⟨h1, h2, ⟨hr0.trans h3.1.1, h3.1.2⟩, h3.2⟩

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
# H2 / Q3, a2' words, tags: the main block, segment 2 (`runs`, `N`, `bands`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem zmain2_clog_lt (p B : ℕ) (h : 4^Nat.clog 4 p ≤ B) : Nat.clog 4 p ≤ B :=
  le_trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le h

theorem h2q3wz_seg2 (hDv : zDivOk lim P (d+1) base) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hClog : P[base+7]? = some pcClog4Body) (hPow : P[base+2]? = some h2q3wzPow)
    {s : SlSt} {n p W len T : ℕ} (e10 : s.ρ 10 = n) (e12 : s.ρ 12 = p) (e13 : s.ρ 13 = W)
    (e14 : s.ρ 14 = len) (e15 : s.ρ 15 = T) (hW : 1 ≤ W) (hB4 : 4 ≤ B)
    (b17 : T*2+1 ≤ B) (b18 : len*(T*2+1) ≤ B) (b19 : 4^Nat.clog 4 p ≤ B)
    (b20 : 2^Nat.clog 4 p ≤ B) (b21 : n*2^Nat.clog 4 p ≤ B) (b22 : n*2^Nat.clog 4 p+W ≤ B)
    (b23 : 4*(n*2^Nat.clog 4 p+W-1)+4*W ≤ B) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMain2 base) s ∧
    ((smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 17 = T*2+1 ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 18 = len*(T*2+1) ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 19 = Nat.clog 4 p ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 20 = 2^Nat.clog 4 p ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 21 = n*2^Nat.clog 4 p ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 22 = n*2^Nat.clog 4 p+W-1 ∧
     (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ 23 = (n*2^Nat.clog 4 p+W-1)/W ∧
     ∀ i, (i < 17 ∨ 23 < i) → (smRun (h2q3wzE base) (h2q3wzMain2 base) s).ρ i = s.ρ i) ∧
    (smRun (h2q3wzE base) (h2q3wzMain2 base) s).μ = s.μ ∧
    (smRun (h2q3wzE base) (h2q3wzMain2 base) s).r = s.r := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e10 e12 e13 e14 e15
  have hc1 := zmain2_clog_lt p B b19
  have hZ : ((Nat.clog 4 p : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hc1) hB
  refine ⟨?_, ?_⟩
  · simp only [h2q3wzMain2, smOk, Sm.ok_set, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_pow_O, zE_pow_Mf, zE_pow_Rf, zE_div_O, zE_div_Mf, zE_div_Rf, slEv, slRok, List.map,
      Function.update_apply, e10, e12, e13, e14, e15]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    and_intros
    all_goals first | trivial | omega | skip
    all_goals first
      | exact zok_clog hB hd hClog (by simp [slRok]) (by simpa [slEv, Function.update_apply, e12] using b19) hB4
      | exact zok_pow hB hd hPow (by simp [slRok]) (by simpa [slEv, Function.update_apply] using b20)
          (by omega) (by simpa [slEv, Function.update_apply] using hZ)
      | exact h2q3wz_ok_div hDv hB hd (by simp [slRok]) (by simp [slRok])
          (by simp [slEv, Function.update_apply, e13]; omega) (by simp [slEv, Function.update_apply, e13]; omega)
  · have e1 : (1 : ℕ) * p = p := one_mul p
    simp only [h2q3wzMain2, smRun, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_pow_O, zE_pow_Mf, zE_pow_Rf, zE_div_O, zE_div_Mf, zE_div_Rf, slEv, List.map,
      Function.update_apply, e10, e12, e13, e14, e15]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun i hi => ?_⟩, trivial, trivial⟩
    rcases hi with hi | hi <;> simp [show i ≠ 17 by omega, show i ≠ 18 by omega, show i ≠ 19 by omega,
      show i ≠ 20 by omega, show i ≠ 21 by omega, show i ≠ 22 by omega, show i ≠ 23 by omega]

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
# H2 / Q3, a2' words, tags: the main block, segment 3 (`bands²`, `J`, `cols`, `chunks`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem h2q3wz_seg3 (hDv : zDivOk lim P (d+1) base) (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hPow : P[base+2]? = some h2q3wzPow) (ka kb : ℕ)
    {s : SlSt} {n sv mid runs bands : ℕ} (e10 : s.ρ 10 = n) (e11 : s.ρ 11 = sv) (e16 : s.ρ 16 = mid)
    (e17 : s.ρ 17 = runs) (e23 : s.ρ 23 = bands) (hs1 : 1 ≤ sv) (hn1 : 1 ≤ n) (hkb : 1 ≤ kb) (hB2 : 2 ≤ B)
    (b24 : bands*bands ≤ B) (b25 : n+sv ≤ B) (b26 : 4*(n+sv-1)+4*sv ≤ B)
    (b27 : 2*mid*ka ≤ B) (b27' : 2*mid ≤ B) (b27'' : ka ≤ B) (b28 : 4*(2*mid*ka)+4*kb ≤ B) (b28' : kb ≤ B)
    (b29 : 2^(2*mid*ka/kb) ≤ B)
    (b30 : (n+sv-1)/sv*runs ≤ B)
    (b31 : (n+sv-1)/sv*runs+2^(2*mid*ka/kb) ≤ B)
    (b32 : 4*((n+sv-1)/sv*runs+2^(2*mid*ka/kb)-1)+4*2^(2*mid*ka/kb) ≤ B) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMain3 ka kb base) s ∧
    ((smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 24 = bands*bands ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 25 = n+sv-1 ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 26 = (n+sv-1)/sv ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 27 = 2*mid*ka ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 28 = 2*mid*ka/kb ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 29 = 2^(2*mid*ka/kb) ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 30 = (n+sv-1)/sv*runs ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 31 = (n+sv-1)/sv*runs+2^(2*mid*ka/kb)-1 ∧
     (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ 32 =
       ((n+sv-1)/sv*runs+2^(2*mid*ka/kb)-1)/2^(2*mid*ka/kb) ∧
     ∀ i, (i < 24 ∨ 32 < i) → (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).ρ i = s.ρ i) ∧
    (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).μ = s.μ ∧
    (smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) s).r = s.r := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e10 e11 e16 e17 e23
  have hZ : ((2*mid*ka/kb : ℕ) : ℤ) ≤ lim.word := le_trans (by
    have : 2*mid*ka/kb ≤ 2^(2*mid*ka/kb) := (Nat.lt_two_pow_self).le
    exact_mod_cast this.trans b29) hB
  have hpos : 1 ≤ 2^(2*mid*ka/kb) := Nat.one_le_two_pow
  refine ⟨?_, ?_⟩
  · simp only [h2q3wzMain3, smOk, Sm.ok_set, Sm.step_set', Sm.step_call', zE_pow_O, zE_pow_Mf, zE_pow_Rf,
      zE_div_O, zE_div_Mf, zE_div_Rf, slEv, slRok, List.map,
      Function.update_apply, e10, e11, e16, e17, e23]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    and_intros
    all_goals first | trivial | omega | skip
    all_goals first
      | exact zok_pow hB hd hPow (by simp [slRok]) (by simpa [slEv, Function.update_apply] using b29)
          hB2 (by simpa [slEv, Function.update_apply] using hZ)
      | exact h2q3wz_ok_div hDv hB hd (by simp [slRok, b28']) (by simp [slRok, b28'])
          (by simp [slEv, Function.update_apply, e11, hkb, hpos] <;> omega)
          (by simp [slEv, Function.update_apply, e11] <;> omega)
  · simp only [h2q3wzMain3, smRun, Sm.step_set', Sm.step_call', zE_pow_O, zE_pow_Mf, zE_pow_Rf,
      zE_div_O, zE_div_Mf, zE_div_Rf, slEv, List.map, Function.update_apply, e10, e11, e16, e17, e23]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun i hi => ?_⟩,
      trivial, trivial⟩
    rcases hi with hi | hi <;> simp [show i ≠ 24 by omega, show i ≠ 25 by omega, show i ≠ 26 by omega,
      show i ≠ 27 by omega, show i ≠ 28 by omega, show i ≠ 29 by omega, show i ≠ 30 by omega,
      show i ≠ 31 by omega, show i ≠ 32 by omega]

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
# H2 / Q3, a2' words, tags: the main block, segment 4 (addresses, `c`, zeroing)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem h2q3wz_seg4 (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hClog : P[base+7]? = some pcClog4Body) (hZero : P[base+6]? = some h2q3m3Zero)
    {s : SlSt} {fr n N X bsq : ℕ} (e2 : s.ρ 2 = fr) (e10 : s.ρ 10 = n) (e18 : s.ρ 18 = N)
    (e21 : s.ρ 21 = X) (e24 : s.ρ 24 = bsq) (hB4 : 4 ≤ B) (hsB : lim.space ≤ B)
    (b33 : n*n ≤ B) (b34 : fr+4 ≤ B) (b35 : fr+4+N ≤ B) (b36 : fr+4+N+N ≤ B) (b37 : fr+4+N+N+8 ≤ B)
    (b38 : bsq+1 ≤ B) (b39 : N+X ≤ B) (b40 : 4^Nat.clog 4 (N+X) ≤ B)
    (hsp : fr+4+N+N+8+(bsq+1) ≤ lim.space) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMain4 base) s ∧
    ((smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 33 = n*n ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 34 = fr+4 ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 35 = fr+4+N ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 36 = fr+4+N+N ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 37 = fr+4+N+N+8 ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 38 = bsq+1 ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 39 = N+X ∧
     (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ 40 = Nat.clog 4 (N+X) ∧
     ∀ i, (i < 33 ∨ 41 < i) → (smRun (h2q3wzE base) (h2q3wzMain4 base) s).ρ i = s.ρ i) ∧
    (smRun (h2q3wzE base) (h2q3wzMain4 base) s).μ = m3zeroMem s.μ (fr+4+N+N+8) (bsq+1) ∧
    (smRun (h2q3wzE base) (h2q3wzMain4 base) s).r = s.r ∪ m3cells (fr+4+N+N+8) (bsq+1) := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e2 e10 e18 e21 e24
  have hn : (((bsq+1 : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast b38) hB
  refine ⟨?_, ?_⟩
  · simp only [h2q3wzMain4, smOk, Sm.ok_set, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_zero_O, zE_zero_Mf, zE_zero_Rf, slEv, slRok, List.map, Function.update_apply, e2, e10, e18, e21, e24]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    and_intros
    all_goals first | trivial | omega | skip
    all_goals first
      | exact zok_clog hB hd hClog (by simp [slRok]) (by simpa [slEv, Function.update_apply] using b40) hB4
      | exact zok_zero hB hd hZero (by simp [slRok]) (by simp [slRok]) (by simp [slEv, Function.update_apply]; omega)
          hsB (by simpa [slEv, Function.update_apply] using hn)
  · simp only [h2q3wzMain4, smRun, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_zero_O, zE_zero_Mf, zE_zero_Rf, slEv, List.map, Function.update_apply, e2, e10, e18, e21, e24]
    simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun i hi => ?_⟩,
      trivial, trivial⟩
    rcases hi with hi | hi <;> simp [show i ≠ 33 by omega, show i ≠ 34 by omega, show i ≠ 35 by omega,
      show i ≠ 36 by omega, show i ≠ 37 by omega, show i ≠ 38 by omega, show i ≠ 39 by omega,
      show i ≠ 40 by omega, show i ≠ 41 by omega]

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
# H2 / Q3, a2' words, tags: the contexts of mark, scan and fin from the memory after the zeroing
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory facts at the start of mark (after the zeroing). -/
structure ZMainIn (μ : ℕ → ℤ) (r : Set ℤ) (pl pr W bands A runs n2 cols reqT jobT N len cnt c : ℕ) : Prop where
  hN : N = len*runs
  runs_pos : 1 ≤ runs
  n2_pos : 1 ≤ n2
  cols_pos : 1 ≤ cols
  W_pos : 1 ≤ W
  nn_l : ∀ q < len, 0 ≤ μ (pl+q)
  nn_r : ∀ q < len, 0 ≤ μ (pr+q)
  live_l : ∀ q < len, ((pl+q : ℕ) : ℤ) ∈ r
  live_r : ∀ q < len, ((pr+q : ℕ) : ℤ) ∈ r
  lt_l : ∀ q < len, (μ (pl+q)).toNat < 4^c
  lt_r : ∀ q < len, (μ (pr+q)).toNat < 4^c
  code_lt : ∀ q < len, zCode μ pl pr W bands q < cnt
  zero : ∀ c' < cnt, μ (A+c') = 0 ∧ ((A+c' : ℕ) : ℤ) ∈ r
  dis_l : pl+len ≤ reqT
  dis_r : pr+len ≤ reqT
  dis_rj : reqT+N ≤ jobT
  dis_ja : jobT+N ≤ A
  hN4 : N ≤ 4^c

section

variable {μ : ℕ → ℤ} {r : Set ℤ} {pl pr W bands A runs n2 cols reqT jobT N len cnt c : ℕ}

theorem zctx_mark (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c) :
    ZMarkCtx μ r pl pr W bands A len cnt c :=
  { nn_l := h.nn_l, nn_r := h.nn_r, live_l := h.live_l, live_r := h.live_r,
    dis_l := by have := h.dis_l; have := h.dis_rj; have := h.dis_ja; omega,
    dis_r := by have := h.dis_r; have := h.dis_rj; have := h.dis_ja; omega,
    lt_l := h.lt_l, lt_r := h.lt_r, code_lt := h.code_lt }

/-- After marking, the table cells are `0` or `1`. -/
theorem zctx_mark_val (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (c' : ℕ) (hc : c' < cnt) :
    0 ≤ zMarkMem μ pl pr W bands A len (A+c') ∧ zMarkMem μ pl pr W bands A len (A+c') ≤ 1 := by
  classical
  obtain ⟨h0, -⟩ := h.zero c' hc
  unfold zMarkMem
  split_ifs <;> simp [h0]

theorem zctx_scan_val (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (c' : ℕ) (hc : c' ≤ cnt) :
    ((∑ c'' ∈ Finset.range c', (zMarkMem μ pl pr W bands A len (A+c'')).toNat : ℕ)) ≤ c' := by
  calc _ ≤ ∑ c'' ∈ Finset.range c', 1 := by
        apply Finset.sum_le_sum
        intro i hi
        have := zctx_mark_val h i (by have := Finset.mem_range.mp hi; omega)
        omega
    _ = c' := by simp

theorem zctx_scan_at (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (c' : ℕ) (hc : c' < cnt) :
    zScanMem (zMarkMem μ pl pr W bands A len) A cnt (A+c') =
      ((∑ c'' ∈ Finset.range c', (zMarkMem μ pl pr W bands A len (A+c'')).toNat : ℕ) : ℤ) := by
  simp [zScanMem, hc]

theorem zctx_low (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (z : ℕ) (hz : z < A) :
    zScanMem (zMarkMem μ pl pr W bands A len) A cnt z = μ z := by
  simp only [zScanMem]
  rw [if_neg (by omega), zMarkMem_read μ pl pr W bands A len z hz]

theorem zctx_code (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (q : ℕ) (hq : q < len) :
    zCode (zScanMem (zMarkMem μ pl pr W bands A len) A cnt) pl pr W bands q = zCode μ pl pr W bands q := by
  have h1 := h.dis_l; have h2 := h.dis_r; have h3 := h.dis_rj; have h4 := h.dis_ja
  unfold zCode
  rw [zctx_low h _ (by omega), zctx_low h _ (by omega)]

theorem zSeed_le_z (runs n2 z : ℕ) : zSeed runs n2 z ≤ z := by
  unfold zSeed
  have h1 : z/runs/n2*runs ≤ z/runs*runs := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  have h2 : z/runs*runs ≤ z := Nat.div_mul_le_self _ _
  omega

theorem zctx_fin (chunks : ℕ) (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c) :
    ZFinCtx (zScanMem (zMarkMem μ pl pr W bands A len) A cnt) r pl pr W bands A runs n2 cols
      chunks reqT jobT N len cnt c := by
  have h1 := h.dis_l; have h2 := h.dis_r; have h3 := h.dis_rj; have h4 := h.dis_ja
  refine ⟨h.hN, h.runs_pos, h.n2_pos, h.cols_pos, h.W_pos, ?_, ?_, h.live_l, h.live_r, ?_, ?_, ?_,
    h.dis_l, h.dis_r, h.dis_rj, h.dis_ja, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq; rw [zctx_low h _ (by omega)]; exact h.nn_l q hq
  · intro q hq; rw [zctx_low h _ (by omega)]; exact h.nn_r q hq
  · intro q hq
    rw [zctx_code h q hq, zctx_scan_at h _ (h.code_lt q hq)]; positivity
  · intro q hq
    rw [zctx_code h q hq]; exact (h.zero _ (h.code_lt q hq)).2
  · intro q hq; rw [zctx_code h q hq]; exact h.code_lt q hq
  · intro z hz; have := h.hN4; omega
  · intro z hz; have := h.hN4; have : z/runs ≤ z := Nat.div_le_self _ _; omega
  · intro z hz; have := h.hN4; have := zSeed_le_z runs n2 z; omega
  · intro q hq; rw [zctx_low h _ (by omega)]; exact h.lt_l q hq
  · intro q hq; rw [zctx_low h _ (by omega)]; exact h.lt_r q hq

theorem zctx_rank_le (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (q : ℕ) (hq : q < len) :
    (zScanMem (zMarkMem μ pl pr W bands A len) A cnt (A+zCode μ pl pr W bands q)).toNat ≤ cnt := by
  rw [zctx_scan_at h _ (h.code_lt q hq)]
  have := zctx_scan_val h (zCode μ pl pr W bands q) (h.code_lt q hq).le
  have := h.code_lt q hq
  simp only [Int.toNat_natCast]; omega

theorem zctx_bnd (chunks B : ℕ) (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (hb1 : 4*N+4*runs ≤ B) (hb2 : 4*N+4*n2 ≤ B) (hb3 : 4*N+4*cols ≤ B) (hb4 : cnt*chunks ≤ B)
    (hb5 : cnt*chunks+N ≤ B) (hb6 : ∀ q < len, 4*(μ (pl+q)).toNat+4*W ≤ B)
    (hb7 : ∀ q < len, 4*(μ (pr+q)).toNat+4*W ≤ B) (hb8 : ∀ q < len, (μ (pl+q)).toNat/W*bands ≤ B) :
    ∀ z < N, ZFinBnd (zScanMem (zMarkMem μ pl pr W bands A len) A cnt) pl pr W bands A runs n2 cols
      chunks B z := by
  intro z hz
  have h1 := h.dis_l; have h2 := h.dis_r; have h3 := h.dis_rj; have h4 := h.dis_ja
  have hq : z/runs < len := by
    rw [Nat.div_lt_iff_lt_mul h.runs_pos]; have := h.hN; rw [this] at hz; omega
  have hs := zSeed_le_z runs n2 z
  have hd : z/runs ≤ z := Nat.div_le_self _ _
  have hrk := zctx_rank_le h _ hq
  have hrc : cnt*chunks ≥ (zScanMem (zMarkMem μ pl pr W bands A len) A cnt
      (A+zCode μ pl pr W bands (z/runs))).toNat*chunks := Nat.mul_le_mul_right _ hrk
  have hsc : zSeed runs n2 z/cols ≤ zSeed runs n2 z := Nat.div_le_self _ _
  refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zctx_code h _ hq]; omega
  · unfold zReq; rw [zctx_code h _ hq]; omega
  · rw [zctx_low h _ (by omega)]; exact hb6 _ hq
  · rw [zctx_low h _ (by omega)]; exact hb7 _ hq
  · rw [zctx_low h _ (by omega)]; exact hb8 _ hq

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
# H2 / Q3, a2' words, tags: the main block, segment 5 (mark, scan, the tag count, the requests)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem h2q3wz_seg5 (hDv2 : zDivOk lim P (d+2) base) (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hMark : P[base+3]? = some (h2q3wzMark (base+9))) (hScan : P[base+4]? = some h2q3wzScan)
    (hFin : P[base+5]? = some (h2q3wzFin (base+9)))
    {s : SlSt} {pl pr W bands A runs n2 cols chunks reqT jobT N len bsq c : ℕ}
    (e8 : s.ρ 8 = pl) (e9 : s.ρ 9 = pr) (e13 : s.ρ 13 = W) (e23 : s.ρ 23 = bands) (e37 : s.ρ 37 = A)
    (e14 : s.ρ 14 = len) (e40 : s.ρ 40 = c) (e38 : s.ρ 38 = bsq+1) (e24 : s.ρ 24 = bsq)
    (e32 : s.ρ 32 = chunks) (e17 : s.ρ 17 = runs) (e33 : s.ρ 33 = n2) (e29 : s.ρ 29 = cols)
    (e34 : s.ρ 34 = reqT) (e35 : s.ρ 35 = jobT) (e18 : s.ρ 18 = N)
    (hin : ZMainIn s.μ s.r pl pr W bands A runs n2 cols reqT jobT N len (bsq+1) c)
    (hsp : A+(bsq+1) ≤ lim.space) (hsB : lim.space ≤ B) (hB1 : 1 ≤ B)
    (hb1 : 4*N+4*runs ≤ B) (hb2 : 4*N+4*n2 ≤ B) (hb3 : 4*N+4*cols ≤ B) (hb4 : (bsq+1)*chunks ≤ B)
    (hb5 : (bsq+1)*chunks+N ≤ B) (hb6 : ∀ q < len, 4*(s.μ (pl+q)).toNat+4*W ≤ B)
    (hb7 : ∀ q < len, 4*(s.μ (pr+q)).toNat+4*W ≤ B) (hb8 : ∀ q < len, (s.μ (pl+q)).toNat/W*bands ≤ B)
    (hlen : (len : ℤ) ≤ lim.word) (hNw : (N : ℤ) ≤ lim.word) (hcnt : bsq+1 ≤ B) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMain5 base) s ∧
    ((smRun (h2q3wzE base) (h2q3wzMain5 base) s).ρ 42 =
       (zScanMem (zMarkMem s.μ pl pr W bands A len) A (bsq+1) (A+bsq)).toNat ∧
     (smRun (h2q3wzE base) (h2q3wzMain5 base) s).ρ 43 =
       (zScanMem (zMarkMem s.μ pl pr W bands A len) A (bsq+1) (A+bsq)).toNat*chunks ∧
     (smRun (h2q3wzE base) (h2q3wzMain5 base) s).ρ 44 = A+(bsq+1) ∧
     ∀ i, (i < 41 ∨ 44 < i) → (smRun (h2q3wzE base) (h2q3wzMain5 base) s).ρ i = s.ρ i) ∧
    (smRun (h2q3wzE base) (h2q3wzMain5 base) s).μ =
      zFinPart (zScanMem (zMarkMem s.μ pl pr W bands A len) A (bsq+1)) pl pr W bands A runs n2 cols chunks
        reqT jobT N ∧
    (smRun (h2q3wzE base) (h2q3wzMain5 base) s).r = s.r ∪ m3cells reqT N ∪ m3cells jobT N := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e8 e9 e13 e23 e37 e14 e40 e38 e24 e32 e17 e33 e29 e34 e35 e18 hin
  have hctx := zctx_mark hin
  have hfin := zctx_fin chunks hin
  have hbnd := zctx_bnd chunks B hin hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8
  have hnn1 : ∀ c' < bsq+1, 0 ≤ zMarkMem μ0 pl pr W bands A len (A+c') := fun c' hc' =>
    (zctx_mark_val hin c' hc').1
  have hAB : A+(bsq+1) ≤ B := le_trans hsp hsB
  have hrank : (zScanMem (zMarkMem μ0 pl pr W bands A len) A (bsq+1) (A+bsq)).toNat ≤ bsq := by
    rw [zctx_scan_at hin bsq (by omega)]
    have := zctx_scan_val hin bsq (by omega)
    simp only [Int.toNat_natCast]; exact this
  have hscan0 : 0 ≤ zScanMem (zMarkMem μ0 pl pr W bands A len) A (bsq+1) (A+bsq) := by
    rw [zctx_scan_at hin bsq (by omega)]; positivity
  simp only [h2q3wzMain5, smOk, smRun, Sm.ok_set, Sm.ok_ld, Sm.step_set', Sm.step_ld', Sm.step_call',
    zE_mark_O, zE_mark_Mf, zE_mark_Rf, zE_scan_O, zE_scan_Mf, zE_scan_Rf, zE_fin_O, zE_fin_Mf, zE_fin_Rf,
    slEv, slRok, List.map, Function.update_apply, e8, e9, e13, e23, e37, e14, e40, e38, e24, e32, e17,
    e33, e29, e34, e35, e18]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
    List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
  and_intros
  all_goals first
    | trivial
    | omega
    | exact zok_mark hDv2 hB hd hMark e8 e9 e13 e23 e37 e14 e40 hctx hin.W_pos hsp hsB hb6 hb7 hb8 hB1 hlen
    | exact zok_scan hB (by omega) hScan (by simp [Function.update_apply, e37]) (by simp [Function.update_apply, e38])
        hsp hsB (fun c' hc' => hnn1 c' hc') (fun c' hc' => (hin.zero c' hc').2)
        (le_trans (zctx_scan_val hin (bsq+1) le_rfl) hcnt) (le_trans (by exact_mod_cast hcnt) hB)
    | exact hin.zero bsq (by omega) |>.2
    | exact hscan0
    | exact le_trans (Nat.mul_le_mul_right chunks (hrank.trans (Nat.le_succ bsq))) hb4
    | exact zok_fin hDv2 hB hd hFin (by simp [Function.update_apply, e8]) (by simp [Function.update_apply, e9])
        (by simp [Function.update_apply, e13]) (by simp [Function.update_apply, e23])
        (by simp [Function.update_apply, e37]) (by simp [Function.update_apply, e17])
        (by simp [Function.update_apply, e33]) (by simp [Function.update_apply, e29])
        (by simp [Function.update_apply, e32]) (by simp [Function.update_apply, e34])
        (by simp [Function.update_apply, e35]) (by simp [Function.update_apply, e18])
        (by simp [Function.update_apply, e40]) hfin hsp hsB hB1 hbnd hNw
    | (intro i hi; split_ifs <;> first | rfl | omega)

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
# H2 / Q3, a2' words, tags: the main block, segment 6 (the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the record stores. -/
def zRecMem (μ : ℕ → ℤ) (rec fr' r₁ qw wid reqT jobT tags cols : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update μ rec (fr' : ℤ)) (rec+1) (r₁ : ℤ)) (rec+2) (qw : ℤ)) (rec+3) (wid : ℤ))
    (rec+4) (reqT : ℤ)) (rec+5) (jobT : ℤ)) (rec+6) (tags : ℤ)) (rec+7) (cols : ℤ)

section

attribute [local irreducible] Sm.ok

variable {lim : Limits} {P : Program} {d B base : ℕ} (E : SmEnv)

theorem h2q3wz_seg6 {s : SlSt} {rec fr' r₁ qw wid reqT jobT tags cols : ℕ}
    (e36 : s.ρ 36 = rec) (e44 : s.ρ 44 = fr') (e3 : s.ρ 3 = r₁) (e5 : s.ρ 5 = qw) (e7 : s.ρ 7 = wid)
    (e34 : s.ρ 34 = reqT) (e35 : s.ρ 35 = jobT) (e43 : s.ρ 43 = tags) (e29 : s.ρ 29 = cols)
    (hr : rec+7 < lim.space) (hsB : lim.space ≤ B) :
    smOk E lim P d B h2q3wzMain6 s ∧
    ((smRun E h2q3wzMain6 s).ρ 0 = rec) ∧
    (smRun E h2q3wzMain6 s).μ = zRecMem s.μ rec fr' r₁ qw wid reqT jobT tags cols ∧
    (∀ i < 8, ((rec+i : ℕ) : ℤ) ∈ (smRun E h2q3wzMain6 s).r) ∧ s.r ⊆ (smRun E h2q3wzMain6 s).r := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e36 e44 e3 e5 e7 e34 e35 e43 e29
  simp only [h2q3wzMain6, smOk, smRun, Sm.ok_set, Sm.ok_st, Sm.step_set', Sm.step_st', slEv, slRok,
    Function.update_apply, e36, e44, e3, e5, e7, e34, e35, e43, e29, zRecMem]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | omega
  · simp
  · simp
  · intro i hi
    simp only [Set.mem_insert_iff]
    interval_cases i <;> simp
  · intro z hz
    simp only [Set.mem_insert_iff]
    tauto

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
# H2 / Q3, a2' words, tags: the memory facts before the zeroing
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory facts before the zeroing of the table. -/
structure ZMainPre (μ : ℕ → ℤ) (r : Set ℤ) (pl pr W bands A runs n2 cols reqT jobT N len cnt c : ℕ) : Prop where
  hN : N = len*runs
  runs_pos : 1 ≤ runs
  n2_pos : 1 ≤ n2
  cols_pos : 1 ≤ cols
  W_pos : 1 ≤ W
  nn_l : ∀ q < len, 0 ≤ μ (pl+q)
  nn_r : ∀ q < len, 0 ≤ μ (pr+q)
  live_l : ∀ q < len, ((pl+q : ℕ) : ℤ) ∈ r
  live_r : ∀ q < len, ((pr+q : ℕ) : ℤ) ∈ r
  lt_l : ∀ q < len, (μ (pl+q)).toNat < 4^c
  lt_r : ∀ q < len, (μ (pr+q)).toNat < 4^c
  code_lt : ∀ q < len, zCode μ pl pr W bands q < cnt
  dis_l : pl+len ≤ reqT
  dis_r : pr+len ≤ reqT
  dis_rj : reqT+N ≤ jobT
  dis_ja : jobT+N ≤ A
  hN4 : N ≤ 4^c

theorem zmain_zero {μ : ℕ → ℤ} {r : Set ℤ} {pl pr W bands A runs n2 cols reqT jobT N len cnt c : ℕ}
    (h : ZMainPre μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c) :
    ZMainIn (m3zeroMem μ A cnt) (r ∪ m3cells A cnt) pl pr W bands A runs n2 cols reqT jobT N len cnt c := by
  have h1 := h.dis_l; have h2 := h.dis_r; have h3 := h.dis_rj; have h4 := h.dis_ja
  have rd : ∀ z, z < A → m3zeroMem μ A cnt z = μ z := fun z hz => by
    simp only [m3zeroMem]; rw [if_neg (by omega)]
  have cd : ∀ q < len, zCode (m3zeroMem μ A cnt) pl pr W bands q = zCode μ pl pr W bands q := fun q hq => by
    unfold zCode; rw [rd _ (by omega), rd _ (by omega)]
  refine ⟨h.hN, h.runs_pos, h.n2_pos, h.cols_pos, h.W_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.dis_l, h.dis_r,
    h.dis_rj, h.dis_ja, h.hN4⟩
  · intro q hq; rw [rd _ (by omega)]; exact h.nn_l q hq
  · intro q hq; rw [rd _ (by omega)]; exact h.nn_r q hq
  · intro q hq; exact Or.inl (h.live_l q hq)
  · intro q hq; exact Or.inl (h.live_r q hq)
  · intro q hq; rw [rd _ (by omega)]; exact h.lt_l q hq
  · intro q hq; rw [rd _ (by omega)]; exact h.lt_r q hq
  · intro q hq; rw [cd q hq]; exact h.code_lt q hq
  · intro c' hc'
    refine ⟨by simp [m3zeroMem, hc'], Or.inr ?_⟩
    simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the register values and the bound ledger of the main block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def zRuns (T : ℕ) : ℕ := T*2+1
def zNN (len T : ℕ) : ℕ := len*(T*2+1)
def zX (n p : ℕ) : ℕ := n*2^Nat.clog 4 p
def zBands (n p W : ℕ) : ℕ := (n*2^Nat.clog 4 p+W-1)/W
def zJ (n sv : ℕ) : ℕ := (n+sv-1)/sv
def zCols (mid ka kb : ℕ) : ℕ := 2^(2*mid*ka/kb)
def zChunks (n sv T mid ka kb : ℕ) : ℕ := (zJ n sv*(T*2+1)+zCols mid ka kb-1)/zCols mid ka kb
def zCc (n p len T : ℕ) : ℕ := Nat.clog 4 (zNN len T+zX n p)

/-- The bounds that the calls of the main block need, as one ledger (`B` is the word bound). -/
structure ZBig (B n sv p W len T mid ka kb fr : ℕ) : Prop where
  hB4 : 4 ≤ B
  b17 : T*2+1 ≤ B
  b18 : len*(T*2+1) ≤ B
  b19 : 4^Nat.clog 4 p ≤ B
  b20 : 2^Nat.clog 4 p ≤ B
  b21 : n*2^Nat.clog 4 p ≤ B
  b22 : n*2^Nat.clog 4 p+W ≤ B
  b23 : 4*(n*2^Nat.clog 4 p+W-1)+4*W ≤ B
  b24 : zBands n p W*zBands n p W ≤ B
  b25 : n+sv ≤ B
  b26 : 4*(n+sv-1)+4*sv ≤ B
  b27 : 2*mid*ka ≤ B
  b27' : 2*mid ≤ B
  b27'' : ka ≤ B
  b28 : 4*(2*mid*ka)+4*kb ≤ B
  b28' : kb ≤ B
  b29 : zCols mid ka kb ≤ B
  b30 : zJ n sv*(T*2+1) ≤ B
  b31 : zJ n sv*(T*2+1)+zCols mid ka kb ≤ B
  b32 : 4*(zJ n sv*(T*2+1)+zCols mid ka kb-1)+4*zCols mid ka kb ≤ B
  b33 : n*n ≤ B
  b34 : fr+4 ≤ B
  b35 : fr+4+zNN len T ≤ B
  b36 : fr+4+zNN len T+zNN len T ≤ B
  b37 : fr+4+zNN len T+zNN len T+8 ≤ B
  b38 : zBands n p W*zBands n p W+1 ≤ B
  b39 : zNN len T+zX n p ≤ B
  b40 : 4^zCc n p len T ≤ B
  hb1 : 4*zNN len T+4*(T*2+1) ≤ B
  hb2 : 4*zNN len T+4*(n*n) ≤ B
  hb3 : 4*zNN len T+4*zCols mid ka kb ≤ B
  hb4 : (zBands n p W*zBands n p W+1)*zChunks n sv T mid ka kb ≤ B
  hb5 : (zBands n p W*zBands n p W+1)*zChunks n sv T mid ka kb+zNN len T ≤ B
  hlen : len ≤ B
  hNw : zNN len T ≤ B

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: `h2q3wt_volume_done`

`tags <= bands^2 * chunks`, `cols <= (2^mid)^26`, `count <= 5^sites <= 64 (2^mid)^66`, `bands <= n p`,
`chunks <= n * runs`, `runs <= 8 (2^mid)^22` and `(2^mid)^2 <= 4 s p` give `2^123 ((n+1)(s+1)(p+1))^59`.
-/
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem h2q3wy_cap_le : h2MUCap ≤ 13 := by
  unfold h2MUCap fullFoldWitnessBlockExponent
  rw [div_sub' (by norm_num), div_le_iff₀ (by norm_num)]
  norm_num

theorem h2q3wy_cols_le (a b : ℕ) (hb : 0 < b) (hU : ((a : ℝ)/b) ≤ h2MUCap) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) : h2q3wCols a b x hp ≤ (2^mid x hp)^26 := by
  have h13 : (a : ℝ)/b ≤ 13 := hU.trans h2q3wy_cap_le
  have ha : a ≤ 13*b := by
    rw [div_le_iff₀ (by exact_mod_cast hb)] at h13
    exact_mod_cast h13
  unfold h2q3wCols
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by norm_num)
  apply Nat.div_le_of_le_mul
  nlinarith

theorem h2q3wy_sites_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp ≤ 22*mid x hp+2 := by
  unfold h2QSites outer
  have h : ⌈(10107 / 1000 : ℝ) * (mid x hp : ℝ)⌉₊ ≤ 11*mid x hp+1 := by
    rw [Nat.ceil_le]
    push_cast
    have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  omega

theorem h2q3wy_arith (n s p T : ℕ) (hT : T*T ≤ 4*s*p) :
    (n*p)*(n*p)*(n*(8*T^22))*(T^26*(64*T^66)) ≤ 2^123*((n+1)*(s+1)*(p+1))^59 := by
  have h1 : T^114 ≤ (4*s*p)^57 := by
    rw [show 114 = 2*57 from rfl, pow_mul, sq]; exact Nat.pow_le_pow_left hT 57
  have e : (n*p)*(n*p)*(n*(8*T^22))*(T^26*(64*T^66)) = 512*(n^3*p^2)*T^114 := by ring
  have e2 : 512*(n^3*p^2)*(4*s*p)^57 = 2^123*(n^3*s^57*p^59) := by ring
  have h3 : n^3*s^57*p^59 ≤ ((n+1)*(s+1)*(p+1))^59 := by
    rw [mul_pow, mul_pow]
    have a1 : n^3 ≤ (n+1)^59 := (Nat.pow_le_pow_left (Nat.le_succ n) 3).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
    have a2 : s^57 ≤ (s+1)^59 := (Nat.pow_le_pow_left (Nat.le_succ s) 57).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
    have a3 : p^59 ≤ (p+1)^59 := Nat.pow_le_pow_left (Nat.le_succ p) 59
    exact Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
  rw [e]
  calc 512*(n^3*p^2)*T^114 ≤ 512*(n^3*p^2)*(4*s*p)^57 := Nat.mul_le_mul_left _ h1
    _ = _ := e2
    _ ≤ _ := Nat.mul_le_mul_left _ h3

theorem h2q3wy_bands_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2q3wBands x hp ≤ x.n*x.p := by
  have hW : 0 < h2q3wWidth x hp :=
    selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have hpad := selectorPhysicalBandCount_pad (N := x.n*oracleUnitSide x.p) hW
  have hs := (oracleUnitSide_bounds hp).2.1
  have : h2q3wBands x hp ≤ x.n*oracleUnitSide x.p := by
    by_contra hc
    have hc' : x.n*oracleUnitSide x.p < selectorPhysicalBandCount (x.n*oracleUnitSide x.p)
        (h2q3wWidth x hp) := Nat.lt_of_not_le hc
    have h1 := hpad.2
    generalize selectorPhysicalBandCount (x.n*oracleUnitSide x.p) (h2q3wWidth x hp) = c at hc' h1
    generalize h2q3wWidth x hp = w at hW h1
    generalize x.n*oracleUnitSide x.p = N at hc' h1
    nlinarith
  exact this.trans (Nat.mul_le_mul_left _ hs)

theorem h2q3wy_ceil_le (A c : ℕ) (hc : 0 < c) : (A+c-1)/c ≤ A := by
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul hc).2
  have h := Nat.le_mul_of_pos_right A hc
  rw [Nat.succ_mul]
  omega


open Classical in
theorem h2q3wy_rank_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (c : ℕ) : h2q3wPairRank x hp source hn c ≤ c := by
  unfold h2q3wPairRank
  exact (Finset.card_filter_le _ _).trans (by simp)


theorem h2q3wy_volume_core (a b : ℕ) (hb : 0 < b) (hU : ((a : ℝ)/b) ≤ h2MUCap) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n) :
    h2q3wTagCount a b x hp source hn*(h2q3wCols a b x hp*
      (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count) ≤
      2^123*((x.n+1)*(x.s+1)*(x.p+1))^59 := by
  have hc1 : 1 ≤ h2q3wCols a b x hp := by unfold h2q3wCols; exact Nat.one_le_two_pow
  rcases Nat.eq_zero_or_pos x.s with hs0 | hs
  · have : h2q3wChunks a b x hp = 0 := by
      unfold h2q3wChunks walshNativeBlockCount
      rw [hs0]
      simp only [Nat.div_zero, Nat.zero_mul, Nat.zero_add]
      exact Nat.div_eq_of_lt (by omega)
    unfold h2q3wTagCount
    rw [this]
    simp
  set T := 2^mid x hp with hTdef
  have hT : T*T ≤ 4*x.s*x.p :=
    (oracleUnitPackedLayout_volume (index := 0) hn hs hp).2.le
  have hcols := h2q3wy_cols_le a b hb hU x hp
  have hcnt : (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count ≤ 64*T^66 := by
    have h5 := h2q3kc_count_le (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0))
    have h5' : (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count ≤ 5^(h2QSites x hp) := by
      convert h5 using 2
      exact (Fintype.card_fin _).symm
    refine h5'.trans ?_
    calc 5^(h2QSites x hp) ≤ 8^(22*mid x hp+2) :=
          (Nat.pow_le_pow_left (by norm_num) _).trans (Nat.pow_le_pow_right (by norm_num)
            (h2q3wy_sites_le x hp))
      _ = 64*T^66 := by
        rw [hTdef, ← pow_mul, show (8 : ℕ) = 2^3 from rfl, ← pow_mul]
        rw [show 3*(22*mid x hp+2) = 6+66*mid x hp by ring, pow_add, mul_comm 66]
        norm_num
  have hrun : runs x hp ≤ 8*T^22 := by
    have h1 : runs x hp ≤ 22*mid x hp+3 := by
      have := h2q3wy_sites_le x hp
      unfold runs; unfold h2QSites at this; omega
    refine h1.trans ?_
    calc 22*mid x hp+3 ≤ 2^(22*mid x hp+3) := (Nat.lt_two_pow_self).le
      _ = 8*T^22 := by
        rw [hTdef, ← pow_mul, pow_add, mul_comm 22]; ring
  have hJ : walshNativeBlockCount x.n x.s ≤ x.n := h2q3wy_ceil_le _ _ hs
  have hch : h2q3wChunks a b x hp ≤ x.n*(8*T^22) := by
    unfold h2q3wChunks
    refine (h2q3wy_ceil_le _ _ (by omega)).trans ?_
    exact Nat.mul_le_mul hJ hrun
  have hB := h2q3wy_bands_le x hp
  have htag : h2q3wTagCount a b x hp source hn ≤ (x.n*x.p)*(x.n*x.p)*(x.n*(8*T^22)) := by
    unfold h2q3wTagCount
    have hr := h2q3wy_rank_le x hp source hn (h2q3wBands x hp*h2q3wBands x hp)
    exact Nat.mul_le_mul (hr.trans (Nat.mul_le_mul hB hB)) hch
  have key := h2q3wy_arith x.n x.s x.p T hT
  have step : h2q3wTagCount a b x hp source hn*(h2q3wCols a b x hp*
      (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count) ≤
      2^123*((x.n+1)*(x.s+1)*(x.p+1))^59 :=
    (Nat.mul_le_mul htag (Nat.mul_le_mul hcols hcnt)).trans key
  exact step


/-- The `[n]` form: the guard gives `s ≤ n` and `p ≤ n`, so the product is at most `(n+1)^3`. -/
theorem h2q3wy_volume_n (a b : ℕ) (hb : 0 < b) (hU : ((a : ℝ)/b) ≤ h2MUCap) (x : OracleInst)
    [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) :
    h2q3wTagCount a b x hp source hn*(h2q3wCols a b x hp*
      (h2q3wDict x hp source hn 0 0 0 (fun _ => 0) (fun _ => 0)).count) ≤
      polyBound h2Q3ValK h2Q3ValK [x.n] := by
  refine (h2q3wy_volume_core a b hb hU x hp source hn).trans ?_
  have hp1 : 1 ≤ x.p := hp
  have hsn : x.s ≤ x.n := by
    calc x.s ≤ x.s*x.p := Nat.le_mul_of_pos_right _ hp
      _ ≤ (x.s*x.p)^4 := Nat.le_self_pow (by norm_num) _
      _ ≤ x.n := hsp
  have h3 : (x.n+1)*(x.s+1)*(x.p+1) ≤ (x.n+1)^3 := by
    have a1 : x.s+1 ≤ x.n+1 := by omega
    have a2 : x.p+1 ≤ x.n+1 := by omega
    calc (x.n+1)*(x.s+1)*(x.p+1) ≤ (x.n+1)*(x.n+1)*(x.n+1) := by gcongr
      _ = (x.n+1)^3 := by ring
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    (((Nat.pow_le_pow_left h3 59).trans (by rw [← pow_mul])).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)))

theorem h2q3wt_volume_done : stub_pi% @h2q3wt_volume.stmt := fun a b hb hU x _ hp source hn hpn hsp =>
  h2q3wy_volume_n a b hb hU x hp source hn hpn hsp

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the sizes of the main block (pure arithmetic)

`zsz_big`: the bound ledger `ZBig` from the instance sizes and the word bound `2^(a+b+60)·n^(a+10) ≤ B`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem zsz_clog (p : ℕ) (h : 1 ≤ p) : 4^Nat.clog 4 p ≤ 4*p := by
  rcases Nat.lt_or_ge 1 p with h1 | h1
  · have := Nat.pow_pred_clog_lt_self (b := 4) (x := p) (by norm_num) h1
    rw [Nat.pred_eq_sub_one] at this
    have hc : 0 < Nat.clog 4 p := Nat.clog_pos (by norm_num) h1
    calc 4^Nat.clog 4 p = 4^(Nat.clog 4 p - 1)*4 := by rw [← pow_succ]; congr 1; omega
      _ ≤ 4*p := by omega
  · have : p = 1 := by omega
    subst this; simp

theorem zsz_ceil (n s : ℕ) (hs : 1 ≤ s) (hn : 1 ≤ n) : (n+s-1)/s ≤ n := by
  apply Nat.div_le_of_le_mul
  obtain ⟨a,ha⟩ : ∃ a, s = a+1 := ⟨s-1,by omega⟩
  obtain ⟨c,hc⟩ : ∃ c, n = c+1 := ⟨n-1,by omega⟩
  rw [ha,hc,show c+1+(a+1)-1 = c+a+1 by omega]
  nlinarith [Nat.zero_le (a*c)]

theorem zsz_pw {n j k : ℕ} (hn : 1 ≤ n) (h : j ≤ k) : n^j ≤ n^k := Nat.pow_le_pow_right hn h

section

variable {B n s p len T mid W a b fr : ℕ}

/-- The pure size facts. -/
structure ZSz (n s p len T mid W a b : ℕ) : Prop where
  n1 : 1 ≤ n
  s1 : 1 ≤ s
  p1 : 1 ≤ p
  sp : s*p ≤ 2*n
  len : len ≤ n^3
  T : T*2+1 ≤ 131073*n^2
  mid4 : 4^mid ≤ 2*n
  W1 : 1 ≤ W
  W6 : W ≤ 65536^3*n^6
  bands : zBands n p W ≤ n*p

theorem zsz_lift (hz : ZSz n s p len T mid W a b) (hX : 2^(a+b+60)*n^(a+10) ≤ B) {u c e : ℕ}
    (hu : u ≤ 2^c*n^e) (hc : c ≤ a+b+60) (he : e ≤ a+10) : u ≤ B :=
  hu.trans ((Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hc) (zsz_pw hz.n1 he)).trans hX)

theorem zsz_cols (hz : ZSz n s p len T mid W a b) : zCols mid a b ≤ 2^a*n^a := by
  unfold zCols
  calc 2^(2*mid*a/b) ≤ 2^(2*mid*a) := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ _)
    _ = (4^mid)^a := by rw [pow_mul 2 (2*mid) a, pow_mul 2 2 mid]; norm_num
    _ ≤ (2*n)^a := Nat.pow_le_pow_left hz.mid4 a
    _ = 2^a*n^a := mul_pow _ _ _

theorem zsz_big (hz : ZSz n s p len T mid W a b) (hX : 2^(a+b+60)*n^(a+10) ≤ B)
    (hF : fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1) ≤ B) :
    ZBig B n s p W len T mid a b fr := by
  have hn := hz.n1
  have p2 : p ≤ 2*n := le_trans (Nat.le_mul_of_pos_left p hz.s1) hz.sp
  have c4 : 4^Nat.clog 4 p ≤ 8*n := (zsz_clog p hz.p1).trans (by omega)
  have c2 : 2^Nat.clog 4 p ≤ 8*n := le_trans (Nat.pow_le_pow_left (by norm_num) _) c4
  have hmid : mid ≤ 2*n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hz.mid4
  have hcols := zsz_cols hz
  have hJ : zJ n s ≤ n := zsz_ceil n s hz.s1 hn
  have hc1 : 1 ≤ zCols mid a b := Nat.one_le_two_pow
  have n2 : n^2 ≤ n^6 := zsz_pw hn (by norm_num)
  have n3 : n^3 ≤ n^5 := zsz_pw hn (by norm_num)
  have n4 : n^4 ≤ n^5 := zsz_pw hn (by norm_num)
  have n5 : n^5 ≤ n^7 := zsz_pw hn (by norm_num)
  have n1 : n ≤ n^2 := by simpa using zsz_pw hn (show 1 ≤ 2 by norm_num)
  have n3' : n^3 ≤ n^(a+3) := zsz_pw hn (by omega)
  have n3'' : n^a ≤ n^(a+3) := zsz_pw hn (by omega)
  have n5' : n^a ≤ n^(a+5) := zsz_pw hn (by omega)
  have n5'' : n^5 ≤ n^(a+5) := zsz_pw hn (by omega)
  have hb2 : zBands n p W ≤ 2*n^2 := hz.bands.trans ((Nat.mul_le_mul_left n p2).trans (le_of_eq (by ring)))
  have hbb : zBands n p W*zBands n p W+1 ≤ 5*n^4 := by
    have h1 := Nat.mul_le_mul hb2 hb2
    have h2 : 1 ≤ n^4 := Nat.one_le_pow _ _ hn
    have e : 2*n^2*(2*n^2) = 4*n^4 := by ring
    rw [e] at h1; clear * - h1 h2; omega
  have hN : zNN len T ≤ 2^18*n^5 := by
    calc zNN len T = len*(T*2+1) := rfl
      _ ≤ n^3*(131073*n^2) := Nat.mul_le_mul hz.len hz.T
      _ = 131073*n^5 := by ring
      _ ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
  have hX' : zX n p ≤ 8*n^5 := by
    unfold zX; calc n*2^Nat.clog 4 p ≤ n*(8*n) := Nat.mul_le_mul_left _ c2
      _ = 8*n^2 := by ring
      _ ≤ 8*n^5 := Nat.mul_le_mul_left _ (zsz_pw hn (by norm_num))
  have hNX : zNN len T+zX n p ≤ 2^19*n^5 := by
    have : 8*n^5 ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
    omega
  have hJR : zJ n s*(T*2+1) ≤ 2^18*n^3 := by
    calc zJ n s*(T*2+1) ≤ n*(131073*n^2) := Nat.mul_le_mul hJ hz.T
      _ = 131073*n^3 := by ring
      _ ≤ 2^18*n^3 := Nat.mul_le_mul_right _ (by norm_num)
  have hCh : zChunks n s T mid a b ≤ 2^18*n^3 := by
    unfold zChunks
    exact (h2q3wy_ceil_le _ _ hc1).trans hJR
  have hW6 := hz.W6
  have hW48 : 65536^3 = 2^48 := by norm_num
  rw [hW48] at hW6
  have hT18 : T*2+1 ≤ 2^18*n^2 := hz.T.trans (Nat.mul_le_mul_right _ (by norm_num))
  have hlift := fun {u c e : ℕ} (hu : u ≤ 2^c*n^e) (hc : c ≤ a+b+60) (he : e ≤ a+10) =>
    zsz_lift hz hX hu hc he
  have ha : a ≤ 2^a := Nat.lt_two_pow_self.le
  have hb : b ≤ 2^b := Nat.lt_two_pow_self.le
  have hs2 : s ≤ 2*n := le_trans (Nat.le_mul_of_pos_right s hz.p1) hz.sp
  have hA1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have hB1 : 1 ≤ 2^b := Nat.one_le_two_pow
  have hma : mid*a ≤ 2*n*2^a := Nat.mul_le_mul hmid ha
  have n2' : n^2 ≤ n^5 := zsz_pw hn (by norm_num)
  have e19 : 2^(a+19) = 524288*2^a := by rw [pow_add]; norm_num; ring
  have e22 : 2^(a+22) = 4194304*2^a := by rw [pow_add]; norm_num; ring
  have e5 : 2^(a+b+5) = 32*(2^a*2^b) := by rw [pow_add, pow_add]; ring
  have hc5 : 2^a*n^a ≤ 2^a*n^(a+5) := Nat.mul_le_mul_left _ n5'
  have hc3 : 2^a*n^a ≤ 2^a*n^(a+3) := Nat.mul_le_mul_left _ n3''
  have hJ3 : 2^18*n^3 ≤ 2^18*n^(a+3) := Nat.mul_le_mul_left _ n3'
  have hN5 : 2^18*n^5 ≤ 2^18*n^(a+5) := Nat.mul_le_mul_left _ n5''
  have hnc : n*2^Nat.clog 4 p ≤ 8*n^6 :=
    calc _ ≤ n*(8*n) := Nat.mul_le_mul_left n c2
      _ = 8*n^2 := by ring
      _ ≤ 8*n^6 := Nat.mul_le_mul_left 8 (zsz_pw hn (by norm_num))
  have hnA : 1 ≤ n*2^a := Nat.mul_pos hn hA1
  have hma' : mid*a ≤ 2*(n*2^a) := by calc _ ≤ 2*n*2^a := hma
                                          _ = _ := by ring
  have k1 : n*2^a ≤ n*2^a*2^b := Nat.le_mul_of_pos_right _ hB1
  have k2 : 2^b ≤ n*2^a*2^b := Nat.le_mul_of_pos_left _ hnA
  have hh : n^(a+3) ≤ 2^a*n^(a+3) := Nat.le_mul_of_pos_left _ hA1
  have hh5 : n^(a+5) ≤ 2^a*n^(a+5) := Nat.le_mul_of_pos_left _ hA1
  have hnn : n*n ≤ n^5 := by rw [← sq]; exact n2'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact hlift (c := 2) (e := 0) (by simp) (by omega) (by omega)
  · exact hlift (c := 18) (e := 2) hT18 (by omega) (by omega)
  · exact hlift (c := 18) (e := 5) hN (by omega) (by omega)
  · exact hlift (c := 3) (e := 1) (by norm_num; omega) (by omega) (by omega)
  · exact hlift (c := 3) (e := 1) (by norm_num; omega) (by omega) (by omega)
  · exact hlift (c := 3) (e := 2) (calc _ ≤ n*(8*n) := Nat.mul_le_mul_left n c2
      _ = 2^3*n^2 := by ring) (by omega) (by omega)
  · exact hlift (c := 49) (e := 6) (by omega) (by omega) (by omega)
  · exact hlift (c := 52) (e := 6) (by omega) (by omega) (by omega)
  · exact hlift (c := 2) (e := 4) (by
      have h := Nat.mul_le_mul hb2 hb2
      have e : 2*n^2*(2*n^2) = 2^2*n^4 := by ring
      rw [e] at h; exact h) (by omega) (by omega)
  · exact hlift (c := 2) (e := 1) (by norm_num; omega) (by omega) (by omega)
  · exact hlift (c := 5) (e := 1) (by norm_num; omega) (by omega) (by omega)
  · exact hlift (c := a+2) (e := 1) (by
      rw [pow_add]
      have e1 : 2*mid*a = 2*(mid*a) := by ring
      have e2 : 2^a*2^2*n^1 = 4*(n*2^a) := by ring
      rw [e1,e2]; clear * - hma'; omega) (by omega) (by omega)
  · exact hlift (c := 2) (e := 1) (by norm_num; omega) (by omega) (by omega)
  · exact hlift (c := a) (e := 0) (by simpa using ha) (by omega) (by omega)
  · exact hlift (c := a+b+5) (e := 1) (by rw [e5, show 32*(2^a*2^b)*n^1 = 32*(n*2^a*2^b) by ring, show 2*mid*a = 2*(mid*a) by ring]; omega) (by omega) (by omega)
  · exact hlift (c := b) (e := 0) (by simpa using hb) (by omega) (by omega)
  · exact hlift (c := a) (e := a) hcols (by omega) (by omega)
  · exact hlift (c := 18) (e := 3) hJR (by omega) (by omega)
  · exact hlift (c := a+19) (e := a+3) (by rw [e19, mul_assoc]; omega) (by omega) (by omega)
  · exact hlift (c := a+22) (e := a+3) (by rw [e22, mul_assoc]; omega) (by omega) (by omega)
  · exact hlift (c := 0) (e := 2) (by simp [pow_two]) (by omega) (by omega)
  · first | omega | (simp only [zNN] at hF ⊢; omega)
  · first | omega | (simp only [zNN] at hF ⊢; omega)
  · first | omega | (simp only [zNN] at hF ⊢; omega)
  · first | omega | (simp only [zNN] at hF ⊢; omega)
  · first | omega | (simp only [zNN] at hF ⊢; omega)
  · exact hlift (c := 19) (e := 5) hNX (by omega) (by omega)
  · refine hlift (c := 21) (e := 5) ?_ (by omega) (by omega)
    have := zsz_clog (zNN len T+zX n p) (by unfold zX; have := Nat.mul_pos hn (Nat.one_le_two_pow (n := Nat.clog 4 p)); omega)
    unfold zCc; omega
  · exact hlift (c := 21) (e := 5) (by omega) (by omega) (by omega)
  · exact hlift (c := 21) (e := 5) (by omega) (by omega) (by omega)
  · exact hlift (c := a+22) (e := a+5) (by rw [e22, mul_assoc]; omega) (by omega) (by omega)
  · exact hlift (c := 21) (e := 7) (by
      have h := Nat.mul_le_mul hbb hCh
      have e : 5*n^4*(2^18*n^3) = 1310720*n^7 := by ring
      rw [e] at h
      have h2 : 1310720*n^7 ≤ 2^21*n^7 := Nat.mul_le_mul_right _ (by norm_num)
      exact h.trans h2) (by omega) (by omega)
  · exact hlift (c := 22) (e := 7) (by
      have h := Nat.mul_le_mul hbb hCh
      have e : 5*n^4*(2^18*n^3) = 1310720*n^7 := by ring
      rw [e] at h
      have h5 : 2^18*n^5 ≤ 2^18*n^7 := Nat.mul_le_mul_left _ (zsz_pw hn (by norm_num))
      have h2 : 1310720*n^7 + 2^18*n^7 ≤ 2^22*n^7 := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by norm_num)
      clear * - h h5 h2 hN; omega) (by omega) (by omega)
  · exact hlift (c := 0) (e := 3) (by simpa using hz.len) (by omega) (by omega)
  · exact hlift (c := 18) (e := 5) hN (by omega) (by omega)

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
# H2 / Q3, a2' words, tags: the cost of the main block, segments 1 to 4
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cost bound of the main block (`B` is the word bound). -/
def zMainCost (B n p mid ka kb len T bands : ℕ) : ℕ :=
  1300+52*Nat.clog 4 p+1200*(Nat.log 2 (B+1)+1)+40*(2*mid*ka/kb)+13*(bands*bands+1)+
    40*(bands*bands+1)+12*zCc n p len T+len*(600*(2*zCc n p len T+1)+200)+
    zNN len T*(1500*(2*zCc n p len T+1)+500)

section

variable {base B : ℕ} (E : SmEnv)

theorem h2q3wz_cost1 (s : SlSt) : smCost E h2q3wzMain1 s ≤ 100 := by
  simp [h2q3wzMain1, smCost, Sm.cost, Expr.cost]

theorem h2q3wz_cost2 {s : SlSt} {n p W len T : ℕ} (e10 : s.ρ 10 = n) (e12 : s.ρ 12 = p) (e13 : s.ρ 13 = W)
    (e14 : s.ρ 14 = len) (e15 : s.ρ 15 = T) (b22 : n*2^Nat.clog 4 p+W ≤ B) :
    smCost (h2q3wzE base) (h2q3wzMain2 base) s ≤ 200+52*Nat.clog 4 p+300*(Nat.log 2 (B+1)+1) := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e10 e12 e13 e14 e15
  simp only [h2q3wzMain2, smCost, Sm.cost, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_pow_O, zE_pow_Mf, zE_pow_Rf, zE_div_O, zE_div_Mf, zE_div_Rf, zE_clog_Tc, zE_pow_Tc, zE_div_Tc,
      slEv, List.map, Function.update_apply, e10, e12, e13, e14, e15, Expr.cost]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
  have := Nat.log_mono_right (b := 2) (show n * 2 ^ Nat.clog 4 p + W - 1 + 1 ≤ B+1 by omega)
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem h2q3wz_cost3 (ka kb : ℕ) {s : SlSt} {n sv mid runs bands : ℕ} (e10 : s.ρ 10 = n) (e11 : s.ρ 11 = sv)
    (e16 : s.ρ 16 = mid) (e17 : s.ρ 17 = runs) (e23 : s.ρ 23 = bands) (hs1 : 1 ≤ sv)
    (b25 : n+sv ≤ B) (b27 : 2*mid*ka ≤ B)
    (b31 : (n+sv-1)/sv*runs+2^(2*mid*ka/kb) ≤ B) :
    smCost (h2q3wzE base) (h2q3wzMain3 ka kb base) s ≤ 300+40*(2*mid*ka/kb)+900*(Nat.log 2 (B+1)+1) := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e10 e11 e16 e17 e23
  simp only [h2q3wzMain3, smCost, Sm.cost, Sm.step_set', Sm.step_call', zE_pow_O, zE_pow_Mf, zE_pow_Rf,
      zE_div_O, zE_div_Mf, zE_div_Rf, zE_pow_Tc, zE_div_Tc, slEv, List.map,
      Function.update_apply, e10, e11, e16, e17, e23, Expr.cost]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
  have l1 := Nat.log_mono_right (b := 2) (show n+sv-1+1 ≤ B+1 by omega)
  have l2 := Nat.log_mono_right (b := 2) (show 2*mid*ka+1 ≤ B+1 by omega)
  have l3 := Nat.log_mono_right (b := 2) (show (n+sv-1)/sv*runs+2^(2*mid*ka/kb)-1+1 ≤ B+1 by omega)
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem h2q3wz_cost4 {s : SlSt} {fr n N X bsq : ℕ} (e2 : s.ρ 2 = fr) (e10 : s.ρ 10 = n) (e18 : s.ρ 18 = N)
    (e21 : s.ρ 21 = X) (e24 : s.ρ 24 = bsq) :
    smCost (h2q3wzE base) (h2q3wzMain4 base) s ≤ 200+12*Nat.clog 4 (N+X)+13*(bsq+1) := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e2 e10 e18 e21 e24
  simp only [h2q3wzMain4, smCost, Sm.cost, Sm.step_set', Sm.step_call', zE_clog_O, zE_clog_Mf, zE_clog_Rf,
      zE_zero_O, zE_zero_Mf, zE_zero_Rf, zE_clog_Tc, zE_zero_Tc, slEv, List.map, Function.update_apply,
      e2, e10, e18, e21, e24, Expr.cost]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem h2q3wz_cost5 {s : SlSt} {len bsq N c : ℕ} (e14 : s.ρ 14 = len) (e40 : s.ρ 40 = c)
    (e38 : s.ρ 38 = bsq+1) (e18 : s.ρ 18 = N) :
    smCost (h2q3wzE base) (h2q3wzMain5 base) s ≤
      300+len*(600*(2*c+1)+200)+40*(bsq+1)+N*(1500*(2*c+1)+500) := by
  obtain ⟨ρ, μ0, r00⟩ := s
  simp only at e14 e40 e38 e18
  simp only [h2q3wzMain5, smCost, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_call', zE_mark_O, zE_mark_Mf,
    zE_mark_Rf, zE_scan_O, zE_scan_Mf, zE_scan_Rf, zE_fin_O, zE_fin_Mf, zE_fin_Rf, zE_mark_Tc, zE_scan_Tc,
    zE_fin_Tc, slEv, List.map, Function.update_apply, e14, e40, e38, e18, Expr.cost]
  simp only [Nat.reduceEqDiff, reduceIte, Nat.add_eq_left, OfNat.ofNat_ne_zero, ite_false,
      List.getD_cons_succ, List.getD_cons_zero, one_mul, mul_one]
  simp only [List.sum_cons, List.sum_nil]
  omega

theorem h2q3wz_cost6 (s : SlSt) : smCost (h2q3wzE base) h2q3wzMain6 s ≤ 100 := by
  simp [h2q3wzMain6, smCost, Sm.cost, Expr.cost]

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
# H2 / Q3, a2' words, tags: the main block as a whole (`smOk` and the final state)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B base : ℕ}

theorem h2q3wz_main_run (ka kb : ℕ) (hDv : zDivOk lim P (d+1) base) (hDv2 : zDivOk lim P (d+2) base)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hClog : P[base+7]? = some pcClog4Body) (hPow : P[base+2]? = some h2q3wzPow)
    (hZero : P[base+6]? = some h2q3m3Zero) (hMark : P[base+3]? = some (h2q3wzMark (base+9)))
    (hScan : P[base+4]? = some h2q3wzScan) (hFin : P[base+5]? = some (h2q3wzFin (base+9)))
    {S0 : SlSt} {r fr r₁ qw rc wid ctx pl pr n sv p W len T mid : ℕ}
    (hld : ZLd S0.μ S0.r lim.space r fr r₁ qw rc wid ctx pl pr n sv p W len T mid)
    (e1 : S0.ρ 1 = r) (e2 : S0.ρ 2 = fr) (hsB : lim.space ≤ B) (hkb : 1 ≤ kb) (hW : 1 ≤ W)
    (hs1 : 1 ≤ sv) (hn1 : 1 ≤ n) (hbig : ZBig B n sv p W len T mid ka kb fr)
    (hsp : fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1) ≤ lim.space)
    (hpre : ZMainPre S0.μ S0.r pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) (T*2+1) (n*n)
      (zCols mid ka kb) (fr+4) (fr+4+zNN len T) (zNN len T) len (zBands n p W*zBands n p W+1) (zCc n p len T))
    (Y : ℕ) (hY1 : n*2^Nat.clog 4 p+W ≤ Y) (hY2 : n+sv ≤ Y) (hY3 : 2*mid*ka ≤ Y)
    (hY4 : zJ n sv*(T*2+1)+zCols mid ka kb ≤ Y)
    (hb6 : ∀ q < len, 4*(S0.μ (pl+q)).toNat+4*W ≤ B) (hb7 : ∀ q < len, 4*(S0.μ (pr+q)).toNat+4*W ≤ B)
    (hb8 : ∀ q < len, (S0.μ (pl+q)).toNat/W*(zBands n p W) ≤ B) :
    smOk (h2q3wzE base) lim P d B (h2q3wzMainSm ka kb base) S0 ∧
    smCost (h2q3wzE base) (h2q3wzMainSm ka kb base) S0 ≤ zMainCost Y n p mid ka kb len T (zBands n p W) ∧
    (smRun (h2q3wzE base) (h2q3wzMainSm ka kb base) S0).ρ 0 = fr+4+zNN len T+zNN len T ∧
    (smRun (h2q3wzE base) (h2q3wzMainSm ka kb base) S0).μ =
      zRecMem (zFinPart (zScanMem (zMarkMem (m3zeroMem S0.μ (fr+4+zNN len T+zNN len T+8)
        (zBands n p W*zBands n p W+1)) pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len)
        (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1))
        pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) (T*2+1) (n*n) (zCols mid ka kb)
        (zChunks n sv T mid ka kb) (fr+4) (fr+4+zNN len T) (zNN len T))
        (fr+4+zNN len T+zNN len T) (fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1)) r₁ qw wid
        (fr+4) (fr+4+zNN len T)
        ((zScanMem (zMarkMem (m3zeroMem S0.μ (fr+4+zNN len T+zNN len T+8)
        (zBands n p W*zBands n p W+1)) pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len)
        (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1)
        (fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W))).toNat*zChunks n sv T mid ka kb)
        (zCols mid ka kb) ∧
    (∀ i < 8, ((fr+4+zNN len T+zNN len T+i : ℕ) : ℤ) ∈
      (smRun (h2q3wzE base) (h2q3wzMainSm ka kb base) S0).r) ∧
    (S0.r ∪ m3cells (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1) ∪
      m3cells (fr+4) (zNN len T) ∪ m3cells (fr+4+zNN len T) (zNN len T) ⊆
      (smRun (h2q3wzE base) (h2q3wzMainSm ka kb base) S0).r) := by
  have hb := hbig
  have hd0 : d < lim.depth := by omega
  unfold h2q3wzMainSm
  obtain ⟨ok1, ⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, k1⟩, m1, rr1⟩ :=
    h2q3wz_seg1 (P := P) (d := d) (B := B) (h2q3wzE base) hsB hld S0 rfl rfl e1 e2
  set S1 := smRun (h2q3wzE base) h2q3wzMain1 S0 with hS1
  obtain ⟨ok2, ⟨a17, a18, a19, a20, a21, a22, a23, k2⟩, m2, rr2⟩ :=
    h2q3wz_seg2 (P := P) (d := d) (B := B) hDv hB hd0 hClog hPow (s := S1)
      a10 a12 a13 a14 a15 hW hb.hB4 hb.b17 hb.b18 hb.b19 hb.b20 hb.b21 hb.b22 hb.b23
  set S2 := smRun (h2q3wzE base) (h2q3wzMain2 base) S1 with hS2
  obtain ⟨ok3, ⟨a24, a25, a26, a27, a28, a29, a30, a31, a32, k3⟩, m3, rr3⟩ :=
    h2q3wz_seg3 (P := P) (d := d) (B := B) hDv hB hd0 hPow ka kb (s := S2)
      ((k2 10 (by omega)).trans a10) ((k2 11 (by omega)).trans a11) ((k2 16 (by omega)).trans a16) a17 a23
      hs1 hn1 hkb (by omega) hb.b24 hb.b25 hb.b26 hb.b27 hb.b27' hb.b27'' hb.b28 hb.b28' hb.b29 hb.b30
      hb.b31 hb.b32
  set S3 := smRun (h2q3wzE base) (h2q3wzMain3 ka kb base) S2 with hS3
  obtain ⟨ok4, ⟨c33, c34, c35, c36, c37, c38, c39, c40, k4⟩, m4, rr4⟩ :=
    h2q3wz_seg4 (P := P) (d := d) (B := B) hB hd0 hClog hZero (s := S3)
      ((k3 2 (by omega)).trans ((k2 2 (by omega)).trans ((k1 2 (by omega)).trans e2)))
      ((k3 10 (by omega)).trans ((k2 10 (by omega)).trans a10))
      ((k3 18 (by omega)).trans a18) ((k3 21 (by omega)).trans a21) a24 hb.hB4 hsB hb.b33 hb.b34 hb.b35
      hb.b36 hb.b37 hb.b38 hb.b39 hb.b40 hsp
  set S4 := smRun (h2q3wzE base) (h2q3wzMain4 base) S3 with hS4
  have hμ4 : S4.μ = m3zeroMem S0.μ (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1) := by
    rw [m4, m3, m2, m1]; rfl
  have hr4 : S4.r = S0.r ∪ m3cells (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1) := by
    rw [rr4, rr3, rr2, rr1]; rfl
  have hin : ZMainIn S4.μ S4.r pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) (T*2+1) (n*n)
      (zCols mid ka kb) (fr+4) (fr+4+zNN len T) (zNN len T) len (zBands n p W*zBands n p W+1)
      (zCc n p len T) := by
    rw [hμ4, hr4]; exact zmain_zero hpre
  have hrd : ∀ z, z < fr+4+zNN len T+zNN len T+8 → S4.μ z = S0.μ z := fun z hz => by
    rw [hμ4]; simp only [m3zeroMem]; rw [if_neg (by omega)]
  have h1' := hpre.dis_l; have h2' := hpre.dis_r; have h3' := hpre.dis_rj; have h4' := hpre.dis_ja
  obtain ⟨ok5, ⟨a42, a43, a44, k5⟩, m5, rr5⟩ :=
    h2q3wz_seg5 (P := P) (d := d) (B := B) hDv2 hB hd hMark hScan hFin (s := S4)
      ((k4 8 (by omega)).trans ((k3 8 (by omega)).trans ((k2 8 (by omega)).trans a8)))
      ((k4 9 (by omega)).trans ((k3 9 (by omega)).trans ((k2 9 (by omega)).trans a9)))
      ((k4 13 (by omega)).trans ((k3 13 (by omega)).trans ((k2 13 (by omega)).trans a13)))
      ((k4 23 (by omega)).trans ((k3 23 (by omega)).trans a23)) c37
      ((k4 14 (by omega)).trans ((k3 14 (by omega)).trans ((k2 14 (by omega)).trans a14))) c40 c38
      ((k4 24 (by omega)).trans a24) ((k4 32 (by omega)).trans a32) ((k4 17 (by omega)).trans ((k3 17 (by omega)).trans a17))
      c33 ((k4 29 (by omega)).trans a29) c34 c35 ((k4 18 (by omega)).trans ((k3 18 (by omega)).trans a18))
      hin hsp hsB (by have := hb.hB4; omega) hb.hb1 hb.hb2 hb.hb3 hb.hb4 hb.hb5
      (fun q hq => by rw [hrd _ (by omega)]; exact hb6 q hq)
      (fun q hq => by rw [hrd _ (by omega)]; exact hb7 q hq)
      (fun q hq => by rw [hrd _ (by omega)]; exact hb8 q hq)
      (le_trans (by exact_mod_cast hb.hlen) hB) (le_trans (by exact_mod_cast hb.hNw) hB) hb.b38
  set S5 := smRun (h2q3wzE base) (h2q3wzMain5 base) S4 with hS5
  obtain ⟨ok6, h60, h6m, h6r, h6s⟩ := h2q3wz_seg6 (lim := lim) (P := P) (d := d) (B := B) (h2q3wzE base) (s := S5)
    ((k5 36 (by omega)).trans c36) a44 ((k5 3 (by omega)).trans ((k4 3 (by omega)).trans ((k3 3 (by omega)).trans
      ((k2 3 (by omega)).trans a3))))
    ((k5 5 (by omega)).trans ((k4 5 (by omega)).trans ((k3 5 (by omega)).trans ((k2 5 (by omega)).trans a5))))
    ((k5 7 (by omega)).trans ((k4 7 (by omega)).trans ((k3 7 (by omega)).trans ((k2 7 (by omega)).trans a7))))
    ((k5 34 (by omega)).trans c34) ((k5 35 (by omega)).trans c35) a43
    ((k5 29 (by omega)).trans ((k4 29 (by omega)).trans a29)) (by have h := hsp; simp only [zNN, zBands] at h ⊢; omega) hsB
  have r2 : smRun (h2q3wzE base) (h2q3wzMain1 ++ h2q3wzMain2 base) S0 = S2 := by simp only [smRun_append] <;> rfl
  have r3 : smRun (h2q3wzE base) (h2q3wzMain1 ++ h2q3wzMain2 base ++ h2q3wzMain3 ka kb base) S0 = S3 := by
    simp only [smRun_append] <;> rfl
  have r4 : smRun (h2q3wzE base) (h2q3wzMain1 ++ h2q3wzMain2 base ++ h2q3wzMain3 ka kb base ++
      h2q3wzMain4 base) S0 = S4 := by simp only [smRun_append] <;> rfl
  have r5 : smRun (h2q3wzE base) (h2q3wzMain1 ++ h2q3wzMain2 base ++ h2q3wzMain3 ka kb base ++
      h2q3wzMain4 base ++ h2q3wzMain5 base) S0 = S5 := by simp only [smRun_append] <;> rfl
  have r6 : smRun (h2q3wzE base) (h2q3wzMain1 ++ h2q3wzMain2 base ++ h2q3wzMain3 ka kb base ++
      h2q3wzMain4 base ++ h2q3wzMain5 base ++ h2q3wzMain6) S0 = smRun (h2q3wzE base) h2q3wzMain6 S5 := by
    rw [smRun_append, r5]
  have hr5 : S5.r = S0.r ∪ m3cells (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1) ∪
      m3cells (fr+4) (zNN len T) ∪ m3cells (fr+4+zNN len T) (zNN len T) := by
    rw [rr5, hr4]; rfl
  have hok : smOk (h2q3wzE base) lim P d B (h2q3wzMainSm ka kb base) S0 := by
    unfold h2q3wzMainSm
    rw [smOk_append]; refine ⟨?_, by rw [r5]; exact ok6⟩
    rw [smOk_append]; refine ⟨?_, by rw [r4]; exact ok5⟩
    rw [smOk_append]; refine ⟨?_, by rw [r3]; exact ok4⟩
    rw [smOk_append]; refine ⟨?_, by rw [r2]; exact ok3⟩
    rw [smOk_append]; exact ⟨ok1, ok2⟩
  have hcost : smCost (h2q3wzE base) (h2q3wzMainSm ka kb base) S0 ≤
      zMainCost Y n p mid ka kb len T (zBands n p W) := by
    unfold h2q3wzMainSm
    rw [zsmCost_append, zsmCost_append, zsmCost_append, zsmCost_append, zsmCost_append, r5, r4, r3, r2, ← hS1]
    have c1 := h2q3wz_cost1 (h2q3wzE base) S0
    have c2 := h2q3wz_cost2 (base := base) (B := Y) (s := S1) a10 a12 a13 a14 a15 hY1
    have c3 := h2q3wz_cost3 (base := base) (B := Y) ka kb (s := S2) ((k2 10 (by omega)).trans a10)
      ((k2 11 (by omega)).trans a11) ((k2 16 (by omega)).trans a16) a17 a23 hs1 hY2 hY3 (by unfold zJ zCols at hY4; exact hY4)
    have c4 := h2q3wz_cost4 (base := base) (s := S3) ((k3 2 (by omega)).trans ((k2 2 (by omega)).trans
      ((k1 2 (by omega)).trans e2))) ((k3 10 (by omega)).trans ((k2 10 (by omega)).trans a10))
      ((k3 18 (by omega)).trans a18) ((k3 21 (by omega)).trans a21) a24
    have c5 := h2q3wz_cost5 (base := base) (s := S4) ((k4 14 (by omega)).trans ((k3 14 (by omega)).trans
      ((k2 14 (by omega)).trans a14))) c40 c38 ((k4 18 (by omega)).trans ((k3 18 (by omega)).trans a18))
    have c6 := h2q3wz_cost6 (base := base) S5
    unfold zMainCost zCc zNN zX zBands
    omega
  refine ⟨hok, hcost, by rw [r6]; exact h60, by rw [r6, h6m, m5, hμ4] <;> rfl, by rw [r6]; exact h6r,
    by rw [r6, ← hr5]; exact h6s⟩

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
# H2 / Q3, a2' words, tags: the main procedure as an `IEnds`

`h2q3wz_main_iends`: the setup call, then the straight line. The final state is `zRecMem ..`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d base : ℕ}

/-- The time of the main procedure. -/
def zMainTime (B n p mid ka kb len T bands : ℕ) : ℕ :=
  60*T+50*n+405+zMainCost B n p mid ka kb len T bands

/-- The final memory of the main block, from the memory `μ0` after the setup. -/
def zFinalMem (μ0 : ℕ → ℤ) (pl pr fr r₁ qw wid n sv p W len T mid ka kb : ℕ) : ℕ → ℤ :=
  zRecMem (zFinPart (zScanMem (zMarkMem (m3zeroMem μ0 (fr+4+zNN len T+zNN len T+8)
    (zBands n p W*zBands n p W+1)) pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len)
    (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1))
    pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) (T*2+1) (n*n) (zCols mid ka kb)
    (zChunks n sv T mid ka kb) (fr+4) (fr+4+zNN len T) (zNN len T))
    (fr+4+zNN len T+zNN len T) (fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1)) r₁ qw wid
    (fr+4) (fr+4+zNN len T)
    ((zScanMem (zMarkMem (m3zeroMem μ0 (fr+4+zNN len T+zNN len T+8)
    (zBands n p W*zBands n p W+1)) pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len)
    (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1)
    (fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W))).toNat*zChunks n sv T mid ka kb)
    (zCols mid ka kb)

/-- The main procedure: setup call, then the straight line. The memory facts `hld`, `hpre` are asked
for every live set containing the input's. -/
theorem h2q3wz_main_iends (ka kb : ℕ)
    (hSet : P[base+1]? = some (h2q3wzSetup (base+7) (base+8)))
    (hClog : P[base+7]? = some pcClog4Body) (hCeil : P[base+8]? = some pcCeilBody)
    (hPow : P[base+2]? = some h2q3wzPow)
    (hZero : P[base+6]? = some h2q3m3Zero) (hMark : P[base+3]? = some (h2q3wzMark (base+9)))
    (hScan : P[base+4]? = some h2q3wzScan) (hFin : P[base+5]? = some (h2q3wzFin (base+9)))
    (hDv : zDivOk lim P (d+1) base) (hDv2 : zDivOk lim P (d+2) base)
    {x : OracleInst} [NeZero x.p] {hp0 : 0 < x.p}
    (hn : 0 < x.n) (hs : 1 ≤ x.s) (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p)
    (hWord : (2*x.n : ℤ)^132 ≤ lim.word) (hd : d+1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    {b r fr r₁ qw rc wid ctx pl pr : ℕ} {mem0 : ℕ → ℤ} {live : Set ℤ}
    (m1 : mem0 (r+1) = r₁) (f1 : mem0 (r₁+1) = ctx) (m3 : mem0 (r+3) = rc)
    (c0 : mem0 ctx = x.n) (c5 : mem0 (ctx+5) = x.s) (c6 : mem0 (ctx+6) = x.p)
    (s0 : mem0 (rc+4) = (pcB x hp0 : ℤ))
    (lr1 : ((r+1 : ℕ) : ℤ) ∈ live) (lr3 : ((r+3 : ℕ) : ℤ) ∈ live)
    (lr₁ : ((r₁+1 : ℕ) : ℤ) ∈ live) (lc0 : ((ctx : ℕ) : ℤ) ∈ live)
    (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live) (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live)
    (l4 : ((rc+4 : ℕ) : ℤ) ∈ live)
    (hr : r+3 < lim.space) (hctx : ctx+6 < lim.space) (hrc : rc+4 < lim.space)
    (hr₁ : r₁+1 < lim.space) (hfr : fr+4 ≤ lim.space)
    {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hsB : lim.space ≤ B) (hkb : 1 ≤ kb)
    (hbig : ZBig B x.n x.s x.p (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) ka kb fr)
    (hsp : fr+4+zNN x.len (pcW x hp0)+zNN x.len (pcW x hp0)+8+
      (zBands x.n x.p (h2q3wWidth x hp0)*zBands x.n x.p (h2q3wWidth x hp0)+1) ≤ lim.space)
    (hW : 1 ≤ h2q3wWidth x hp0) (Y : ℕ)
    (hY1 : x.n*2^Nat.clog 4 x.p+h2q3wWidth x hp0 ≤ Y) (hY2 : x.n+x.s ≤ Y) (hY3 : 2*mid x hp0*ka ≤ Y)
    (hY4 : zJ x.n x.s*(pcW x hp0*2+1)+zCols (mid x hp0) ka kb ≤ Y)
    (hld : ∀ r' : Set ℤ, live ⊆ r' → (∀ i < 4, ((fr+i : ℕ) : ℤ) ∈ r') →
      ZLd (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) r' lim.space r fr r₁ qw rc wid ctx pl
        pr x.n x.s x.p (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0))
    (hpre : ∀ r' : Set ℤ, live ⊆ r' →
      ZMainPre (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) r' pl pr (h2q3wWidth x hp0)
        (zBands x.n x.p (h2q3wWidth x hp0))
        (fr+4+zNN x.len (pcW x hp0)+zNN x.len (pcW x hp0)+8) (pcW x hp0*2+1) (x.n*x.n)
        (zCols (mid x hp0) ka kb) (fr+4) (fr+4+zNN x.len (pcW x hp0)) (zNN x.len (pcW x hp0)) x.len
        (zBands x.n x.p (h2q3wWidth x hp0)*zBands x.n x.p (h2q3wWidth x hp0)+1) (zCc x.n x.p x.len (pcW x hp0)))
    (hb6 : ∀ q < x.len, 4*(zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) (pl+q)).toNat+
      4*h2q3wWidth x hp0 ≤ B)
    (hb7 : ∀ q < x.len, 4*(zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) (pr+q)).toNat+
      4*h2q3wWidth x hp0 ≤ B)
    (hb8 : ∀ q < x.len, (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) (pl+q)).toNat/
      h2q3wWidth x hp0*zBands x.n x.p (h2q3wWidth x hp0) ≤ B) :
    IEnds lim P d (h2q3wzMain ka kb base) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)],mem0⟩ live
      (zMainTime Y x.n x.p (mid x hp0) ka kb x.len (pcW x hp0) (zBands x.n x.p (h2q3wWidth x hp0)))
      fun σ' r' => σ'.loc 0 = ((fr+4+zNN x.len (pcW x hp0)+zNN x.len (pcW x hp0) : ℕ) : ℤ) ∧
        σ'.mem = zFinalMem (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) pl pr fr r₁ qw wid
          x.n x.s x.p (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0) ka kb ∧
        live ⊆ r' ∧ (∀ i < 8, ((fr+4+zNN x.len (pcW x hp0)+zNN x.len (pcW x hp0)+i : ℕ) : ℤ) ∈ r') ∧
        m3cells (fr+4) (zNN x.len (pcW x hp0)) ⊆ r' ∧
        m3cells (fr+4+zNN x.len (pcW x hp0)) (zNN x.len (pcW x hp0)) ⊆ r' := by
  have hIM := h2q3wz_setup_imeets (lim := lim) (P := P) (d := d+1) hSet hClog hCeil hn hs hFit hWord hd hsw
    m1 f1 m3 c0 c5 c6 s0 lr1 lr3 lr₁ lc0 lc5 lc6 l4 hr hctx hrc hr₁ hfr (b := b) (fr := fr)
  unfold h2q3wzMain
  refine IEnds.callI hIM ?_ (by omega) (by simp [Expr.cost, zMainTime]; omega) ?_
  · exact List.Forall₂.cons (IPR.var rfl) (List.Forall₂.cons (IPR.var rfl) (List.Forall₂.cons (IPR.var rfl)
      List.Forall₂.nil))
  · rintro ret μ' r' ⟨hret, hμ, hlive, hfrr⟩ σ' h3 hy hm
    subst hret hμ
    have hS0 : σ' = (m3init [b,r,fr] (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) r').σ := by
      rw [m3init_σ]
      obtain ⟨loc, mem⟩ := σ'
      simp only at h3 hy hm
      subst hm
      congr 1
      funext y
      by_cases h : y = 3
      · subst h; rw [h3]; simp [frame]
      · rw [hy y h]; rfl
    subst hS0
    obtain ⟨hok, hcost, h0, hμr, hrec, hsub⟩ := h2q3wz_main_run (lim := lim) (P := P) (d := d) (B := B)
      (base := base) ka kb hDv hDv2 hB hd hClog hPow hZero hMark hScan hFin
      (S0 := m3init [b,r,fr] (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) r')
      (hld r' hlive hfrr) rfl rfl hsB hkb hW hs hn hbig hsp (hpre r' hlive) Y hY1 hY2 hY3 hY4 hb6 hb7 hb8
    have hi := smIEnds (h2q3wzE base) (lim := lim) (P := P) (d := d) hB (h2q3wzMainSm ka kb base)
      (m3init [b,r,fr] (zHdrMem mem0 fr (h2q3wWidth x hp0) x.len (pcW x hp0) (mid x hp0)) r') r'
      (Set.Subset.refl _) hok
    refine hi.mono (by simp [Expr.cost, zMainTime]; omega) ?_
    rintro σ'' r'' ⟨rfl, hr''⟩
    refine ⟨?_, hμr, hlive.trans (le_trans ?_ hr''), fun i hi => hr'' (hrec i hi), ?_, ?_⟩
    · simp [SlSt.σ, h0]
    · exact le_trans (fun z hz => Or.inl (Or.inl (Or.inl hz))) hsub
    · exact fun z hz => hr'' (hsub (Or.inl (Or.inr hz)))
    · exact fun z hz => hr'' (hsub (Or.inr hz))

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
# H2 / Q3, a2' words, tags: logarithms and the clock of the main block (pure arithmetic)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem zsz_logle (n c k e : ℕ) (hn : 1 ≤ n) (h : 2^c ≤ 2^k*n^e) : c ≤ k+(Nat.log 2 n+1)*e := by
  have h1 : n ≤ 2^(Nat.log 2 n+1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h2 : n^e ≤ (2^(Nat.log 2 n+1))^e := Nat.pow_le_pow_left h1 e
  have h3 : 2^c ≤ 2^(k+(Nat.log 2 n+1)*e) := by
    calc 2^c ≤ 2^k*n^e := h
      _ ≤ 2^k*(2^(Nat.log 2 n+1))^e := Nat.mul_le_mul_left _ h2
      _ = _ := by rw [← pow_mul, ← pow_add]
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h3

theorem zsz_log_Y (n a b : ℕ) (hn : 1 ≤ n) :
    Nat.log 2 (2^(a+b+60)*n^(a+10)+1) ≤ (a+b+61)+(Nat.log 2 n+1)*(a+10) := by
  apply zsz_logle n _ _ _ hn
  have := Nat.pow_log_le_self 2 (show 2^(a+b+60)*n^(a+10)+1 ≠ 0 by omega)
  have h1 : 1 ≤ n^(a+10) := Nat.one_le_pow _ _ hn
  have h2 : 1 ≤ 2^(a+b+60) := Nat.one_le_two_pow
  have h3 : 2^(a+b+61) = 2*2^(a+b+60) := by rw [pow_succ]; ring
  have : 2^(a+b+60)*n^(a+10)+1 ≤ 2^(a+b+61)*n^(a+10) := by
    rw [h3]; nlinarith [Nat.mul_le_mul h2 h1]
  omega

theorem zsz_clk {Y n p mid a b len T bands c Lq : ℕ} (hT : T ≤ 11*mid) (hL : mid+1 ≤ Lq) (hn : n ≤ len)
    (hcl : Nat.clog 4 p ≤ Lq+3) (hzc : zCc n p len T ≤ 31*Lq) (hLY : Nat.log 2 (Y+1) ≤ (2*a+b+71)*Lq)
    (hbb : bands*bands ≤ len) (hc : 1 ≤ c) :
    zMainTime Y n p mid a b len T bands ≤ (2300000+2500*(a+b))*((len+1)*(Lq^2*c)) := by
  have hq1 : 1 ≤ Lq := by omega
  have hq2 : Lq ≤ Lq^2 := by nlinarith
  have hq3 : 1 ≤ Lq^2 := by nlinarith
  obtain ⟨D, hD⟩ : ∃ D, D = (len+1)*Lq^2 := ⟨_, rfl⟩
  have hlD : len+1 ≤ D := by rw [hD]; nlinarith
  have hqD : Lq ≤ D := by rw [hD]; nlinarith
  have hmid : mid ≤ Lq := by omega
  have hm1 : mid*a ≤ a*D := by
    have := Nat.mul_le_mul_left a (hmid.trans hqD); nlinarith
  have hLYD : 1200*(Nat.log 2 (Y+1)+1) ≤ 1200*(2*a+b+72)*D := by
    have h1 : (2*a+b+71)*Lq ≤ (2*a+b+71)*D := Nat.mul_le_mul_left _ hqD
    have h2 : 1 ≤ (2*a+b+72)*D := by nlinarith
    nlinarith
  have h8 : len*(600*(2*zCc n p len T+1)+200) ≤ 38000*D := by
    have h1 : 600*(2*zCc n p len T+1)+200 ≤ 38000*Lq^2 := by nlinarith
    calc len*(600*(2*zCc n p len T+1)+200) ≤ len*(38000*Lq^2) := Nat.mul_le_mul_left _ h1
      _ ≤ 38000*D := by rw [hD]; nlinarith
  have h9 : zNN len T*(1500*(2*zCc n p len T+1)+500) ≤ 2100000*D := by
    have h1 : T*2+1 ≤ 22*Lq := by omega
    have h2 : 1500*(2*zCc n p len T+1)+500 ≤ 95000*Lq := by nlinarith
    have h3 : (T*2+1)*(1500*(2*zCc n p len T+1)+500) ≤ (22*Lq)*(95000*Lq) := Nat.mul_le_mul h1 h2
    calc zNN len T*(1500*(2*zCc n p len T+1)+500) = len*((T*2+1)*(1500*(2*zCc n p len T+1)+500)) := by
          unfold zNN; ring
      _ ≤ len*((22*Lq)*(95000*Lq)) := Nat.mul_le_mul_left _ h3
      _ = 2090000*(len*Lq^2) := by ring
      _ ≤ 2100000*D := by rw [hD]; nlinarith
  have h10 : 2*mid*a/b ≤ 2*mid*a := Nat.div_le_self _ _
  have hD2 : D ≤ D*c := Nat.le_mul_of_pos_right _ hc
  have hfin : (2300000+2500*(a+b))*D ≤ (2300000+2500*(a+b))*((len+1)*(Lq^2*c)) := by
    apply Nat.mul_le_mul_left
    rw [hD]; calc (len+1)*Lq^2 ≤ (len+1)*Lq^2*c := Nat.le_mul_of_pos_right _ hc
      _ = _ := by ring
  refine le_trans ?_ hfin
  unfold zMainTime zMainCost
  have e1 : 12*zCc n p len T ≤ 372*D := by omega
  have e2 : 53*(bands*bands+1) ≤ 53*D := by omega
  have e3 : 60*T+50*n+405 ≤ 1115*D := by omega
  have e4 : 52*Nat.clog 4 p ≤ 208*D := by nlinarith
  have e5 : 40*(2*mid*a/b) ≤ 80*(a*D) := by
    have : 2*mid*a = 2*(mid*a) := by ring
    omega
  have e6 : 1300 ≤ 1300*D := by omega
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
# H2 / Q3, a2' words, tags: the tables of the main block (generic math)

The scanned table holds the number of occurring codes below `c'`; the final tables hold `zReq` and `zJob`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {μ : ℕ → ℤ} {r : Set ℤ} {pl pr W bands A runs n2 cols reqT jobT N len cnt c : ℕ}

open Classical in
theorem zmath_scan_rank (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (code : ℕ → ℕ) (hcode : ∀ q < len, zCode μ pl pr W bands q = code q) (c' : ℕ) (hc : c' < cnt) :
    zScanMem (zMarkMem μ pl pr W bands A len) A cnt (A+c') =
      ((((Finset.range c').filter fun c'' => ∃ q < len, code q = c'').card : ℕ) : ℤ) := by
  rw [zctx_scan_at h c' hc]
  congr 1
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c'' hc''
  have hc2 : c'' < cnt := by have := Finset.mem_range.mp hc''; omega
  have h0 := (h.zero c'' hc2).1
  by_cases hq : ∃ q < len, code q = c''
  · obtain ⟨q, hql, hqc⟩ := id hq
    have : ∃ q < len, ((A+zCode μ pl pr W bands q : ℕ) : ℤ) = ((A+c'' : ℕ) : ℤ) :=
      ⟨q, hql, by rw [hcode q hql, hqc]⟩
    simp only [zMarkMem, this, ite_true, hq]
    simp
  · have : ¬ ∃ q < len, ((A+zCode μ pl pr W bands q : ℕ) : ℤ) = ((A+c'' : ℕ) : ℤ) := by
      rintro ⟨q, hql, he⟩
      apply hq
      refine ⟨q, hql, ?_⟩
      rw [← hcode q hql]
      have := Nat.cast_injective (R := ℤ) he
      omega
    simp only [zMarkMem, this, ite_false, hq]
    simp [h0]

open Classical in
/-- The request tag, from the scanned table. -/
theorem zmath_req (h : ZMainIn μ r pl pr W bands A runs n2 cols reqT jobT N len cnt c)
    (code : ℕ → ℕ) (hcode : ∀ q < len, zCode μ pl pr W bands q = code q) (chunks z : ℕ) (hz : z < N) :
    zReq (zScanMem (zMarkMem μ pl pr W bands A len) A cnt) pl pr W bands A runs n2 cols chunks z =
      (((Finset.range (code (z/runs))).filter fun c'' => ∃ q < len, code q = c'').card)*chunks+
        (z/runs/n2*runs+(z-z/runs*runs))/cols := by
  have hq : z/runs < len := by
    rw [Nat.div_lt_iff_lt_mul h.runs_pos]; have := h.hN; rw [this] at hz; omega
  have e := zmath_scan_rank h code hcode (code (z/runs)) (by rw [← hcode _ hq]; exact h.code_lt _ hq)
  unfold zReq
  rw [zctx_code h _ hq, hcode _ hq, e]
  simp [zSeed]

theorem zmath_job (runs n2 cols z : ℕ) :
    zJob runs n2 cols z = (zSeed runs n2 z)%cols := by
  unfold zJob; rw [Nat.mod_def]; ring_nf

section Final

variable {μ0 : ℕ → ℤ} {pl pr fr r₁ qw wid n sv p W len T mid ka kb : ℕ}

theorem zfinal_low (z : ℕ) (hz : z < fr+4) :
    zFinalMem μ0 pl pr fr r₁ qw wid n sv p W len T mid ka kb z = μ0 z := by
  unfold zFinalMem zRecMem
  simp (disch := omega) only [Function.update_of_ne]
  unfold zFinPart zScanMem zMarkMem m3zeroMem
  have h1 : ¬ (fr+4 ≤ z ∧ z < fr+4+zNN len T) := by omega
  have h2 : ¬ (fr+4+zNN len T ≤ z ∧ z < fr+4+zNN len T+zNN len T) := by omega
  have h3 : ¬ (fr+4+zNN len T+zNN len T+8 ≤ z ∧
      z < fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1)) := by omega
  have h4 : ∀ f : ℕ → ℕ, ¬ ∃ q < len, ((fr+4+zNN len T+zNN len T+8+f q : ℕ) : ℤ) = z := by
    intro f; rintro ⟨q, -, he⟩; have := Nat.cast_injective (R := ℤ) he; omega
  simp only [h1, h2, h3, ite_false, and_false]
  rw [if_neg (h4 _)]

theorem zfinal_req (z : ℕ) (hz : z < zNN len T) :
    zFinalMem μ0 pl pr fr r₁ qw wid n sv p W len T mid ka kb (fr+4+z) =
      ((zReq (zScanMem (zMarkMem (m3zeroMem μ0 (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1))
        pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len) (fr+4+zNN len T+zNN len T+8)
        (zBands n p W*zBands n p W+1)) pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) (T*2+1) (n*n)
        (zCols mid ka kb) (zChunks n sv T mid ka kb) z : ℕ) : ℤ) := by
  unfold zFinalMem zRecMem
  simp (disch := omega) only [Function.update_of_ne]
  unfold zFinPart
  have h1 : fr+4 ≤ fr+4+z ∧ fr+4+z < fr+4+zNN len T := by omega
  simp only [h1, and_self, if_true, Nat.add_sub_cancel_left]

theorem zfinal_job (z : ℕ) (hz : z < zNN len T) :
    zFinalMem μ0 pl pr fr r₁ qw wid n sv p W len T mid ka kb (fr+4+zNN len T+z) =
      ((zJob (T*2+1) (n*n) (zCols mid ka kb) z : ℕ) : ℤ) := by
  unfold zFinalMem zRecMem
  simp (disch := omega) only [Function.update_of_ne]
  unfold zFinPart
  have h1 : ¬ (fr+4 ≤ fr+4+zNN len T+z ∧ fr+4+zNN len T+z < fr+4+zNN len T) := by omega
  have h2 : fr+4+zNN len T ≤ fr+4+zNN len T+z ∧ fr+4+zNN len T+z < fr+4+zNN len T+zNN len T := by omega
  simp only [h1, h2, and_self, ite_false, ite_true, Nat.add_sub_cancel_left]

theorem zfinal_rec (i : ℕ) (hi : i < 8) :
    zFinalMem μ0 pl pr fr r₁ qw wid n sv p W len T mid ka kb (fr+4+zNN len T+zNN len T+i) =
      [((fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W+1) : ℕ) : ℤ), (r₁ : ℤ), (qw : ℤ), (wid : ℤ),
        ((fr+4 : ℕ) : ℤ), ((fr+4+zNN len T : ℕ) : ℤ), 
        (((zScanMem (zMarkMem (m3zeroMem μ0 (fr+4+zNN len T+zNN len T+8) (zBands n p W*zBands n p W+1))
          pl pr W (zBands n p W) (fr+4+zNN len T+zNN len T+8) len) (fr+4+zNN len T+zNN len T+8)
          (zBands n p W*zBands n p W+1) (fr+4+zNN len T+zNN len T+8+(zBands n p W*zBands n p W))).toNat*
          zChunks n sv T mid ka kb : ℕ) : ℤ), ((zCols mid ka kb : ℕ) : ℤ)].getD i 0 := by
  unfold zFinalMem zRecMem
  interval_cases i <;> simp (disch := omega) [Function.update_apply]

end Final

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
# H2 / Q3, a2' words, tags: the tables of the main block equal the explicit tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem zx_bands (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    zBands x.n x.p (h2q3wWidth x hp) = h2q3wBands x hp := by
  unfold zBands h2q3wBands selectorPhysicalBandCount oracleUnitSide
  rw [Nat.ceilDiv_eq_add_pred_div]
  rfl

theorem zx_runs (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : runs x hp = pcW x hp*2+1 := by
  show 2*pcW x hp+1 = _; omega

theorem zx_chunks (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    zChunks x.n x.s (pcW x hp) (mid x hp) a b = h2q3wChunks a b x hp := by
  unfold zChunks zJ h2q3wChunks h2q3wCols zCols walshNativeBlockCount
  rw [zx_runs]

theorem zx_seed (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : ℕ) :
    zSeed (pcW x hp*2+1) (x.n*x.n) z = h2q3wSeed x hp z := by
  unfold zSeed h2q3wSeed
  rw [zx_runs, Nat.mod_def, Nat.mul_comm (z/_)]

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ} {hn : 0 < x.n}
  {μ0 : ℕ → ℤ} {r : Set ℤ} {pl pr fr r₁ qw wid ka kb : ℕ}

/-- The final facts, from the main context. -/
structure ZXIn (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ) (hn : 0 < x.n) (μ0 : ℕ → ℤ)
    (r : Set ℤ) (pl pr fr ka kb : ℕ) : Prop where
  hin : ZMainIn (m3zeroMem μ0 (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8)
    (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1)) r pl pr (h2q3wWidth x hp)
    (zBands x.n x.p (h2q3wWidth x hp)) (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8) (pcW x hp*2+1)
    (x.n*x.n) (zCols (mid x hp) ka kb) (fr+4) (fr+4+zNN x.len (pcW x hp)) (zNN x.len (pcW x hp)) x.len
    (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1) (zCc x.n x.p x.len (pcW x hp))
  hl : ∀ q < x.len, μ0 (pl+q) = ((h2q3wPos x hp source hn q).1 : ℤ)
  hr : ∀ q < x.len, μ0 (pr+q) = ((h2q3wPos x hp source hn q).2 : ℤ)

theorem zx_code (h : ZXIn x hp source hn μ0 r pl pr fr ka kb) (q : ℕ) (hq : q < x.len) :
    zCode (m3zeroMem μ0 (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8)
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1)) pl pr (h2q3wWidth x hp)
      (zBands x.n x.p (h2q3wWidth x hp)) q = h2q3wBandPair x hp source hn q := by
  have h1 := h.hin.dis_l; have h2 := h.hin.dis_r; have h3 := h.hin.dis_rj; have h4 := h.hin.dis_ja
  have rd : ∀ z, z < fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8 → m3zeroMem μ0
      (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8)
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1) z = μ0 z := fun z hz => by
    simp only [m3zeroMem]; rw [if_neg (by omega)]
  unfold zCode h2q3wBandPair
  rw [rd _ (by omega), rd _ (by omega), h.hl q hq, h.hr q hq, zx_bands]
  simp

theorem zx_req (a b : ℕ) (h : ZXIn x hp source hn μ0 r pl pr fr a b) (z : ℕ) (hz : z < zNN x.len (pcW x hp)) :
    zFinalMem μ0 pl pr fr r₁ qw wid x.n x.s x.p (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) a b (fr+4+z) =
      ((h2q3wReqF a b x hp source hn z : ℕ) : ℤ) := by
  rw [zfinal_req z hz]
  congr 1
  rw [zmath_req h.hin (h2q3wBandPair x hp source hn) (zx_code h) (zChunks x.n x.s (pcW x hp) (mid x hp) a b) z hz]
  unfold h2q3wReqF h2q3wPairRank
  rw [← zx_chunks, ← zx_seed, zx_runs]
  rfl

theorem zx_job (a b : ℕ) (z : ℕ) :
    zFinalMem μ0 pl pr fr r₁ qw wid x.n x.s x.p (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) a b
      (fr+4+zNN x.len (pcW x hp)+z) = ((h2q3wJobF a b x hp z : ℕ) : ℤ) ∨ ¬ z < zNN x.len (pcW x hp) := by
  by_cases hz : z < zNN x.len (pcW x hp)
  · left
    rw [zfinal_job z hz, zmath_job]
    unfold h2q3wJobF
    rw [← zx_seed]
    rfl
  · right; exact hz

theorem zx_tags (a b : ℕ) (h : ZXIn x hp source hn μ0 r pl pr fr a b) :
    (zScanMem (zMarkMem (m3zeroMem μ0 (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8)
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1)) pl pr (h2q3wWidth x hp)
      (zBands x.n x.p (h2q3wWidth x hp)) (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8) x.len)
      (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8)
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1)
      (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8+
        (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)))).toNat*
      zChunks x.n x.s (pcW x hp) (mid x hp) a b = h2q3wTagCount a b x hp source hn := by
  rw [zmath_scan_rank h.hin (h2q3wBandPair x hp source hn) (zx_code h) _ (by omega)]
  unfold h2q3wTagCount h2q3wPairRank
  rw [zx_chunks, zx_bands]
  simp only [Int.toNat_natCast]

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
# H2 / Q3, a2' words, tags: the size facts of an instance
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem zx_sz (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hFit : oracleLightPhysicalTrialFits 4 x.n x.s x.p) :
    ZSz x.n x.s x.p x.len (pcW x hp) (mid x hp) (h2q3wWidth x hp) a b := by
  obtain ⟨-,-,-,h4M,-,hsp2,-,h2W⟩ := pcLayout_size x hp hn hs hFit
  obtain ⟨-,-,hcap,-⟩ := l2ws_size (hp := hp) hn hs hFit
  have hBc := pcB_le_cap x hp
  have hW1 : 1 ≤ h2q3wWidth x hp := selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  refine ⟨hn, hs, hp, hsp2, h2q3wi_len_le hn hs, ?_, h4M, hW1, ?_, ?_⟩
  · have hTX : pcW x hp < 2^pcW x hp := Nat.lt_two_pow_self
    have : 1 ≤ x.n^2 := Nat.one_le_pow _ _ hn
    omega
  · have h4 : 4^outer x hp ≤ 4^pcW x hp := Nat.pow_le_pow_right (by norm_num) (by simp [pcW])
    have e4 : 4^pcW x hp = 2^pcW x hp*2^pcW x hp := by
      rw [show (4 : ℕ) = 2*2 by rfl,mul_pow]
    have hc : pcB x hp ≤ 2^pcW x hp := hBc.trans hcap
    calc h2q3wWidth x hp = pcB x hp*4^outer x hp := rfl
      _ ≤ 2^pcW x hp*(2^pcW x hp*2^pcW x hp) := Nat.mul_le_mul hc (h4.trans e4.le)
      _ ≤ (65536*x.n^2)*((65536*x.n^2)*(65536*x.n^2)) := Nat.mul_le_mul h2W (Nat.mul_le_mul h2W h2W)
      _ = 65536^3*x.n^6 := by ring
  · rw [zx_bands]; exact h2q3wy_bands_le x hp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the postcondition `H2Q3WTagsX` from the final memory
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3wz_post (a b : ℕ) {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {bb : ℕ}
    {hbb : bb < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {r fr r₁ qw rc wid rec fr' reqT jobT tags cols : ℕ}
    (hHead : H2Q3WHead ps lim x hp hn source plan bb hbb mem live r fr r₁ [(qw : ℤ),(rc : ℤ),(wid : ℤ)])
    (hQw : H2Q3WQwTab x hp source hn mem live qw r) (hWid : H2Q3WWidTab x hp source hn mem live wid r)
    (hkeep : ∀ z < fr, mem' z = mem z) (hsub : live ⊆ live') (hfrec : fr ≤ rec)
    (hrecfr : rec+8 ≤ fr') (hreqrec : reqT+x.len*runs x hp ≤ rec) (hjobrec : jobT+x.len*runs x hp ≤ rec)
    (hrec : Seg mem' rec [(fr' : ℤ),(r₁ : ℤ),(qw : ℤ),(wid : ℤ),(reqT : ℤ),(jobT : ℤ),(tags : ℤ),(cols : ℤ)])
    (hrecl : oracleLightDenseSpan live' rec 8)
    (hreq : ∀ i < x.len*runs x hp, mem' (reqT+i) = ((h2q3wReqF a b x hp source hn i : ℕ) : ℤ))
    (hjob : ∀ i < x.len*runs x hp, mem' (jobT+i) = ((h2q3wJobF a b x hp i : ℕ) : ℤ))
    (hreql : oracleLightDenseSpan live' reqT (x.len*runs x hp))
    (hjobl : oracleLightDenseSpan live' jobT (x.len*runs x hp))
    (htags : tags = h2q3wTagCount a b x hp source hn) (hcols : cols = h2q3wCols a b x hp) :
    H2Q3WTagsX a b ps lim x hp hn source plan bb hbb mem' live' rec fr' := by
  obtain ⟨fr₁,hSeg,hSpan,hfr₁,hrfr,hRed⟩ := hHead
  have hrfr' : r+5 ≤ fr := by simpa using hrfr
  subst htags hcols
  refine ⟨r₁,qw,wid,reqT,jobT,⟨fr₁,hrec,hrecl,by omega,by simp; omega,
    hRed.frame (fun z hz => hkeep z (by omega)) hsub⟩,?_,?_,?_,?_⟩
  · obtain ⟨t1,t2,t3⟩ := hQw
    exact ⟨by omega,h2q3_dense_mono hsub t2,fun i hi => by rw [hkeep _ (by omega)]; exact t3 i hi⟩
  · obtain ⟨w1,w2,w3⟩ := hWid
    refine ⟨h2q3_dense_mono hsub w1,by omega,fun z z' => ?_⟩
    obtain ⟨u1,u2⟩ := w3 z z'
    rw [hkeep _ (by omega), hkeep _ (by omega)]
    exact ⟨u1,u2⟩
  · exact ⟨hreqrec,hreql,hreq⟩
  · exact ⟨hjobrec,hjobl,hjob⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, tags: the memory facts of the main block from the position tables
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {source : ℕ → ℤ} {hn : 0 < x.n}

theorem zx_pos_lt (q : ℕ) :
    (h2q3wPos x hp source hn q).1 < x.n*2^Nat.clog 4 x.p ∧ (h2q3wPos x hp source hn q).2 < x.n*2^Nat.clog 4 x.p :=
  h2q3wr_pos_lt x hp source hn q

theorem zx_pad : x.n*2^Nat.clog 4 x.p ≤ zBands x.n x.p (h2q3wWidth x hp)*h2q3wWidth x hp := by
  have hW : 0 < h2q3wWidth x hp := selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  have := (selectorPhysicalBandCount_pad (N := x.n*oracleUnitSide x.p) hW).1
  rw [zx_bands]; exact this

theorem zx_div_lt (v : ℕ) (hv : v < x.n*2^Nat.clog 4 x.p) :
    v/h2q3wWidth x hp < zBands x.n x.p (h2q3wWidth x hp) := by
  have hW : 0 < h2q3wWidth x hp := selectorPhysicalBandWidth_pos _ (selectorPhysicalGoodCatalog_density _ _)
  rw [Nat.div_lt_iff_lt_mul hW]
  exact hv.trans_le zx_pad

theorem zx_code_lt (q : ℕ) :
    (h2q3wPos x hp source hn q).1/h2q3wWidth x hp*zBands x.n x.p (h2q3wWidth x hp)+
      (h2q3wPos x hp source hn q).2/h2q3wWidth x hp <
      zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1 := by
  have h1 := zx_div_lt (hp := hp) _ (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).1
  have h2 := zx_div_lt (hp := hp) _ (zx_pos_lt (x := x) (hp := hp) (hn := hn) (source := source) q).2
  generalize (h2q3wPos x hp source hn q).1/h2q3wWidth x hp = u at h1 ⊢
  generalize (h2q3wPos x hp source hn q).2/h2q3wWidth x hp = v at h2 ⊢
  generalize zBands x.n x.p (h2q3wWidth x hp) = c at h1 h2 ⊢
  nlinarith

theorem zhdr_low {μ : ℕ → ℤ} {fr W len T mid z : ℕ} (hz : z < fr) : zHdrMem μ fr W len T mid z = μ z := by
  unfold zHdrMem
  simp only [Function.update_apply]
  split_ifs <;> first | omega | rfl

variable {mem0 : ℕ → ℤ} {live : Set ℤ} {pl pr fr : ℕ}

theorem zx_mkpre (a b : ℕ) (hz : ZSz x.n x.s x.p x.len (pcW x hp) (mid x hp) (h2q3wWidth x hp) a b)
    (hpl : ∀ q < x.len, mem0 (pl+q) = ((h2q3wPos x hp source hn q).1 : ℤ) ∧ ((pl+q : ℕ) : ℤ) ∈ live)
    (hpr : ∀ q < x.len, mem0 (pr+q) = ((h2q3wPos x hp source hn q).2 : ℤ) ∧ ((pr+q : ℕ) : ℤ) ∈ live)
    (hl : pl+x.len ≤ fr) (hr : pr+x.len ≤ fr) (r' : Set ℤ) (hsub : live ⊆ r') :
    ZMainPre (zHdrMem mem0 fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp)) r' pl pr (h2q3wWidth x hp)
      (zBands x.n x.p (h2q3wWidth x hp))
      (fr+4+zNN x.len (pcW x hp)+zNN x.len (pcW x hp)+8) (pcW x hp*2+1) (x.n*x.n)
      (zCols (mid x hp) a b) (fr+4) (fr+4+zNN x.len (pcW x hp)) (zNN x.len (pcW x hp)) x.len
      (zBands x.n x.p (h2q3wWidth x hp)*zBands x.n x.p (h2q3wWidth x hp)+1) (zCc x.n x.p x.len (pcW x hp)) := by
  have hn1 := hz.n1
  have hW1 := hz.W1
  have hX4 : x.n*2^Nat.clog 4 x.p ≤ 4^zCc x.n x.p x.len (pcW x hp) := by
    refine le_trans ?_ (Nat.le_pow_clog (by norm_num) _)
    unfold zX; omega
  have hN4 : zNN x.len (pcW x hp) ≤ 4^zCc x.n x.p x.len (pcW x hp) := by
    refine le_trans ?_ (Nat.le_pow_clog (by norm_num) _)
    unfold zX; omega
  have rd : ∀ z, z < fr → zHdrMem mem0 fr (h2q3wWidth x hp) x.len (pcW x hp) (mid x hp) z = mem0 z :=
    fun z hz => zhdr_low hz
  refine ⟨rfl, by omega, Nat.mul_pos hn1 hn1, Nat.one_le_two_pow, hW1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro q hq; rw [rd _ (by omega), (hpl q hq).1]; positivity
  · intro q hq; rw [rd _ (by omega), (hpr q hq).1]; positivity
  · intro q hq; exact hsub (hpl q hq).2
  · intro q hq; exact hsub (hpr q hq).2
  · intro q hq; rw [rd _ (by omega), (hpl q hq).1]
    simp only [Int.toNat_natCast]; exact lt_of_lt_of_le (zx_pos_lt (hn := hn) (source := source) q).1 hX4
  · intro q hq; rw [rd _ (by omega), (hpr q hq).1]
    simp only [Int.toNat_natCast]; exact lt_of_lt_of_le (zx_pos_lt (hn := hn) (source := source) q).2 hX4
  · intro q hq
    unfold zCode
    rw [rd _ (by omega), rd _ (by omega), (hpl q hq).1, (hpr q hq).1]
    simp only [Int.toNat_natCast]
    exact zx_code_lt (hn := hn) (source := source) q
  · omega
  · omega
  · omega
  · omega
  · exact hN4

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
# H2 / Q3, a2' words, tags: the value bounds of the main block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {B n s p len T mid W a b : ℕ}

/-- The bounds on the dividends of the main block (they bound its time). -/
theorem zsz_Y (hz : ZSz n s p len T mid W a b) :
    n*2^Nat.clog 4 p+W ≤ 2^(a+b+60)*n^(a+10) ∧ n+s ≤ 2^(a+b+60)*n^(a+10) ∧
    2*mid*a ≤ 2^(a+b+60)*n^(a+10) ∧
    zJ n s*(T*2+1)+zCols mid a b ≤ 2^(a+b+60)*n^(a+10) := by
  have hn := hz.n1
  have p2 : p ≤ 2*n := by have := hz.sp; have := hz.s1; nlinarith
  have hs2 : s ≤ 2*n := by have := hz.sp; have := hz.p1; nlinarith
  have c4 : 4^Nat.clog 4 p ≤ 8*n := (zsz_clog p hz.p1).trans (by omega)
  have c2 : 2^Nat.clog 4 p ≤ 8*n := le_trans (Nat.pow_le_pow_left (by norm_num) _) c4
  have hmid : mid ≤ 2*n := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans hz.mid4
  have hcols := zsz_cols hz
  have hJ : zJ n s ≤ n := zsz_ceil n s hz.s1 hn
  have n2 : n^2 ≤ n^6 := zsz_pw hn (by norm_num)
  have n3' : n^3 ≤ n^(a+3) := zsz_pw hn (by omega)
  have n3'' : n^a ≤ n^(a+3) := zsz_pw hn (by omega)
  have hnc : n*2^Nat.clog 4 p ≤ 8*n^6 := by nlinarith [Nat.mul_le_mul_left n c2]
  have hW6 := hz.W6
  rw [show (65536:ℕ)^3 = 2^48 by norm_num] at hW6
  have ha : a ≤ 2^a := Nat.lt_two_pow_self.le
  have hA1 : 1 ≤ 2^a := Nat.one_le_two_pow
  have hma : mid*a ≤ 2*n*2^a := Nat.mul_le_mul hmid ha
  have hma' : mid*a ≤ 2*(n*2^a) := by calc _ ≤ 2*n*2^a := hma
                                          _ = _ := by ring
  have hJR : zJ n s*(T*2+1) ≤ 2^18*n^3 := by
    calc zJ n s*(T*2+1) ≤ n*(131073*n^2) := Nat.mul_le_mul hJ hz.T
      _ = 131073*n^3 := by ring
      _ ≤ 2^18*n^3 := Nat.mul_le_mul_right _ (by norm_num)
  have hl := fun {u c e : ℕ} (hu : u ≤ 2^c*n^e) (hc : c ≤ a+b+60) (he : e ≤ a+10) =>
    zsz_lift hz (B := 2^(a+b+60)*n^(a+10)) le_rfl hu hc he
  have hh : n^(a+3) ≤ 2^a*n^(a+3) := Nat.le_mul_of_pos_left _ hA1
  have hc3 : 2^a*n^a ≤ 2^a*n^(a+3) := Nat.mul_le_mul_left _ n3''
  have hJ3 : 2^18*n^3 ≤ 2^18*n^(a+3) := Nat.mul_le_mul_left _ n3'
  have e19 : 2^(a+19) = 524288*2^a := by rw [pow_add]; norm_num; ring
  have hnA : 1 ≤ n*2^a := Nat.mul_pos hn hA1
  refine ⟨hl (c := 49) (e := 6) (by omega) (by omega) (by omega), hl (c := 2) (e := 1) (by norm_num; omega) (by omega) (by omega),
    hl (c := a+2) (e := 1) ?_ (by omega) (by omega),
    hl (c := a+19) (e := a+3) (by rw [e19, mul_assoc]; omega) (by omega) (by omega)⟩
  rw [pow_add, show 2*mid*a = 2*(mid*a) by ring]
  have : 2^a*2^2*n^1 = 4*(n*2^a) := by ring
  omega

theorem zsz_val (hz : ZSz n s p len T mid W a b) (hX : 2^(a+b+60)*n^(a+10) ≤ B) {v : ℕ}
    (hv : v < n*2^Nat.clog 4 p) (hd : v/W < zBands n p W) :
    4*v+4*W ≤ B ∧ v/W*zBands n p W ≤ B := by
  have hn := hz.n1
  have p2 : p ≤ 2*n := by have := hz.sp; have := hz.s1; nlinarith
  have c4 : 4^Nat.clog 4 p ≤ 8*n := (zsz_clog p hz.p1).trans (by omega)
  have c2 : 2^Nat.clog 4 p ≤ 8*n := le_trans (Nat.pow_le_pow_left (by norm_num) _) c4
  have n2 : n^2 ≤ n^6 := zsz_pw hn (by norm_num)
  have hnc : n*2^Nat.clog 4 p ≤ 8*n^6 := by nlinarith [Nat.mul_le_mul_left n c2]
  have hW6 := hz.W6
  rw [show (65536:ℕ)^3 = 2^48 by norm_num] at hW6
  have hb2 : zBands n p W ≤ 2*n^2 := hz.bands.trans (by nlinarith)
  constructor
  · exact zsz_lift hz hX (c := 52) (e := 6) (by omega) (by omega) (by omega)
  · refine zsz_lift hz hX (c := 2) (e := 4) ?_ (by omega) (by omega)
    have := Nat.mul_le_mul hb2 hb2
    calc v/W*zBands n p W ≤ zBands n p W*zBands n p W := Nat.mul_le_mul_right _ hd.le
      _ ≤ 2*n^2*(2*n^2) := this
      _ = 2^2*n^4 := by ring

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
# H2 / Q3, a2' words, tags: the clock of the main block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {n s p len T mid W a b : ℕ}

theorem zsz_cc (hz : ZSz n s p len T mid W a b) : 4^zCc n p len T ≤ 2^21*n^5 := by
  have hn := hz.n1
  have p2 : p ≤ 2*n := by have := hz.sp; have := hz.s1; nlinarith
  have c4 : 4^Nat.clog 4 p ≤ 8*n := (zsz_clog p hz.p1).trans (by omega)
  have c2 : 2^Nat.clog 4 p ≤ 8*n := le_trans (Nat.pow_le_pow_left (by norm_num) _) c4
  have hN : zNN len T ≤ 2^18*n^5 := by
    calc zNN len T = len*(T*2+1) := rfl
      _ ≤ n^3*(131073*n^2) := Nat.mul_le_mul hz.len hz.T
      _ = 131073*n^5 := by ring
      _ ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
  have hX' : zX n p ≤ 8*n^5 := by
    unfold zX; calc n*2^Nat.clog 4 p ≤ n*(8*n) := Nat.mul_le_mul_left _ c2
      _ = 8*n^2 := by ring
      _ ≤ 8*n^5 := Nat.mul_le_mul_left _ (zsz_pw hn (by norm_num))
  have h1 : 1 ≤ zNN len T+zX n p := by
    unfold zX; have := Nat.mul_pos hn (Nat.one_le_two_pow (n := Nat.clog 4 p)); omega
  have := zsz_clog _ h1
  unfold zCc
  have h8 : 8*n^5 ≤ 2^18*n^5 := Nat.mul_le_mul_right _ (by norm_num)
  omega

theorem zsz_bb (hz : ZSz n s p len T mid W a b) (hg : (s*p)^4 ≤ n) (hl : len = (n+s-1)/s*(n*n)) :
    zBands n p W*zBands n p W ≤ len := by
  have hsp1 : 1 ≤ s*p := Nat.mul_pos hz.s1 hz.p1
  have h2 : (s*p)^2 ≤ (s*p)^4 := Nat.pow_le_pow_right hsp1 (by norm_num)
  have h3 : p^2*s ≤ n := by
    have : p^2*s ≤ (s*p)^2 := by
      calc p^2*s = s*p*p := by ring
        _ ≤ s*p*(s*p) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hz.s1)
        _ = (s*p)^2 := by ring
    omega
  have hJ : p^2 ≤ (n+s-1)/s := by
    rw [Nat.le_div_iff_mul_le hz.s1]; exact le_trans h3 (by have := hz.s1; omega)
  have hb := Nat.mul_le_mul hz.bands hz.bands
  calc zBands n p W*zBands n p W ≤ n*p*(n*p) := hb
    _ = p^2*(n*n) := by ring
    _ ≤ (n+s-1)/s*(n*n) := Nat.mul_le_mul_right _ hJ
    _ = len := hl.symm

/-- The clock of the main block. -/
theorem zsz_clock (hz : ZSz n s p len T mid W a b) (hg : (s*p)^4 ≤ n) (hl : len = (n+s-1)/s*(n*n))
    (hT : T ≤ 11*mid) (c : ℕ) (hc : 1 ≤ c) :
    zMainTime (2^(a+b+60)*n^(a+10)) n p mid a b len T (zBands n p W) ≤
      (2300000+2500*(a+b))*((len+1)*((Nat.log 2 n+mid+1)^2*c)) := by
  have hn := hz.n1
  have p2 : p ≤ 2*n := by have := hz.sp; have := hz.s1; nlinarith
  have c4 : 4^Nat.clog 4 p ≤ 8*n := (zsz_clog p hz.p1).trans (by omega)
  have c2 : 2^Nat.clog 4 p ≤ 8*n := le_trans (Nat.pow_le_pow_left (by norm_num) _) c4
  have hlen1 : n ≤ len := by
    rw [hl]
    have h1 : 1 ≤ (n+s-1)/s := Nat.div_pos (by have := hz.s1; omega) hz.s1
    calc n ≤ 1*(n*n) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  have hcl : Nat.clog 4 p ≤ (Nat.log 2 n+mid+1)+3 := by
    have := zsz_logle n (Nat.clog 4 p) 3 1 hn (by norm_num; omega)
    omega
  have hzc : zCc n p len T ≤ 31*(Nat.log 2 n+mid+1) := by
    have := zsz_logle n (zCc n p len T) 21 5 hn
      (le_trans (Nat.pow_le_pow_left (by norm_num) _) (zsz_cc hz))
    have h2 : 2^zCc n p len T ≤ 4^zCc n p len T := Nat.pow_le_pow_left (by norm_num) _
    omega
  have hLY := zsz_log_Y n a b hn
  refine zsz_clk hT (by omega) hlen1 hcl hzc ?_ (zsz_bb hz hg hl) hc
  nlinarith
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
# H2 / Q3, a2' words, tags: `h2q3w_tags_facts_done`

`Cp = 2`. The column window is `2^floor(y) <= 2^y < 2 * 2^floor(y)`. On the regular set
`cols <= Dm^U <= (4sp)^U <= ceil(n/s)` for `n >= 2^K` (`K = 10^14`): the exponent gap is
`7/10^13`, and `n^(7/10^13) >= 2^70 >= 2^40 >= 2*8^13`.
-/
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem h2q3wy_exp (U : ℝ) (hU : U ≤ h2MUCap) :
    (2*fullFoldWitnessBlockExponent+1/10^14)*U ≤ 1-fullFoldWitnessBlockExponent-7/10^13 := by
  have h : U ≤ (1-fullFoldWitnessBlockExponent)/(2*fullFoldWitnessBlockExponent)-1/10^11 := hU
  have h2 := mul_le_mul_of_nonneg_left h (by unfold fullFoldWitnessBlockExponent; norm_num :
    (0:ℝ) ≤ 2*fullFoldWitnessBlockExponent+1/10^14)
  refine h2.trans ?_
  unfold fullFoldWitnessBlockExponent
  norm_num

/-- The asymptotic core: `(4sp)^U ≤ ⌈n/s⌉` on the regular set. -/
theorem h2q3wy_core (n s p T K : ℕ) (U : ℝ) (hK : 10^14 ≤ K) (hn : 2^K ≤ n)
    (hs2 : (s : ℝ) ≤ 2*(n : ℝ)^fullFoldWitnessBlockExponent)
    (hp : (p : ℝ) ≤ (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) (hs0 : 1 ≤ s)
    (hT : T*T ≤ 4*s*p) (hU0 : 0 ≤ U) (hU : U ≤ h2MUCap) :
    (((T*T : ℕ) : ℝ))^U ≤ (((n+s-1)/s : ℕ) : ℝ) := by
  set b := fullFoldWitnessBlockExponent with hb
  have hb0 : 0 < b := by rw [hb]; unfold fullFoldWitnessBlockExponent; norm_num
  have hn2 : (2:ℝ)^K ≤ n := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have hn1 : (1:ℝ) ≤ n := le_trans (one_le_pow₀ (by norm_num)) hn2
  have hn0 : (0:ℝ) < n := by linarith
  have hE := h2q3wy_exp U hU
  rw [← hb] at hE
  set E := (2*b+1/10^14)*U with hEdef
  -- the denominator
  have hJ : (n : ℝ) ≤ (((n+s-1)/s : ℕ) : ℝ)*s := by
    have : n ≤ (n+s-1)/s*s := by
      have h1 := Nat.div_add_mod (n+s-1) s
      have h2 := Nat.mod_lt (n+s-1) (show 0 < s by omega)
      generalize (n+s-1)/s = q at *
      generalize (n+s-1)%s = r at *
      rw [Nat.mul_comm q s]
      omega
    exact_mod_cast this
  have hsR : (0:ℝ) < s := by exact_mod_cast hs0
  -- Dm ≤ 8 n^(2b+ε)
  have hDm : (((T*T : ℕ) : ℝ)) ≤ 8*(n : ℝ)^(2*b+1/10^14) := by
    have h1 : (((T*T : ℕ) : ℝ)) ≤ 4*(s : ℝ)*p := by exact_mod_cast hT
    have e : (n : ℝ)^(2*b+1/10^14) = (n : ℝ)^b*(n : ℝ)^(b+1/10^14) := by
      rw [← Real.rpow_add hn0]; congr 1; ring
    rw [e]
    have h3 : (s : ℝ)*p ≤ (2*(n : ℝ)^b)*(n : ℝ)^(b+1/10^14) :=
      mul_le_mul hs2 hp (Nat.cast_nonneg _) (by positivity)
    nlinarith
  have hpow : (((T*T : ℕ) : ℝ))^U ≤ 2^39*(n : ℝ)^E := by
    calc (((T*T : ℕ) : ℝ))^U ≤ (8*(n : ℝ)^(2*b+1/10^14))^U :=
          Real.rpow_le_rpow (by positivity) hDm hU0
      _ = 8^U*(n : ℝ)^E := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
      _ ≤ 2^39*(n : ℝ)^E := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (8:ℝ)^U ≤ 8^(13:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (hU.trans (by
              unfold h2MUCap; unfold fullFoldWitnessBlockExponent; norm_num))
          refine this.trans ?_
          norm_num
  -- n^(1-b) ≥ 2^40 n^E
  have hδ : (2:ℝ)^40 ≤ (n : ℝ)^(7/10^13 : ℝ) := by
    have hK' : (10^14 : ℝ) ≤ K := by exact_mod_cast hK
    calc (2:ℝ)^40 = (2:ℝ)^((40:ℕ):ℝ) := by rw [Real.rpow_natCast]
      _ ≤ (2:ℝ)^((K:ℝ)*(7/10^13 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
      _ = (((2:ℝ)^K))^(7/10^13 : ℝ) := by
          rw [← Real.rpow_natCast (2:ℝ) K, ← Real.rpow_mul (by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hn2 (by norm_num)
  have hbig : 2^40*(n : ℝ)^E ≤ (n : ℝ)^(1-b) := by
    calc 2^40*(n : ℝ)^E ≤ (n : ℝ)^(7/10^13 : ℝ)*(n : ℝ)^E :=
          mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = (n : ℝ)^(7/10^13+E) := by rw [Real.rpow_add hn0]
      _ ≤ (n : ℝ)^(1-b) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- n^(1-b) ≤ 2 J
  have hnb : (n : ℝ)^(1-b)*(n : ℝ)^b = n := by
    rw [← Real.rpow_add hn0]; simp
  have hnb0 : (0:ℝ) < (n : ℝ)^b := by positivity
  have h2J : (n : ℝ)^(1-b) ≤ 2*(((n+s-1)/s : ℕ) : ℝ) := by
    have h1 : (n : ℝ)^(1-b)*(n : ℝ)^b ≤ (((n+s-1)/s : ℕ) : ℝ)*(2*(n : ℝ)^b) := by
      rw [hnb]
      exact hJ.trans (mul_le_mul_of_nonneg_left hs2 (Nat.cast_nonneg _))
    nlinarith
  nlinarith

theorem h2q3wy_window (a b : ℕ) (hb : 0 < b) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    ((2:ℝ)^(2*mid x hp : ℕ))^((a : ℝ)/b)/2 ≤ h2q3wCols a b x hp ∧
      (h2q3wCols a b x hp : ℝ) ≤ ((2:ℝ)^(2*mid x hp : ℕ))^((a : ℝ)/b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  set y : ℝ := ((2*mid x hp*a : ℕ) : ℝ)/b with hy
  have e1 : ((2:ℝ)^(2*mid x hp : ℕ))^((a : ℝ)/b) = (2:ℝ)^y := by
    rw [← Real.rpow_natCast (2:ℝ), ← Real.rpow_mul (by norm_num), hy]
    congr 1; push_cast; ring
  have e2 : (h2q3wCols a b x hp : ℝ) = (2:ℝ)^(⌊y⌋₊ : ℝ) := by
    unfold h2q3wCols
    rw [Real.rpow_natCast, hy, Nat.floor_div_eq_div]; push_cast; rfl
  have hy0 : 0 ≤ y := by positivity
  rw [e1, e2]
  constructor
  · have h1 : y < (⌊y⌋₊ : ℝ)+1 := Nat.lt_floor_add_one y
    have : (2:ℝ)^y ≤ (2:ℝ)^((⌊y⌋₊ : ℝ)+1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1.le
    rw [Real.rpow_add (by norm_num), Real.rpow_one] at this
    linarith
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hy0)

theorem h2q3wy_cols_J (a b K : ℕ) (hb : 0 < b) (hK : 10^14 ≤ K) (hU : ((a : ℝ)/b) ≤ h2MUCap)
    (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 2^K ≤ x.n)
    (hS : x.s = fullFoldWitnessBlock x.n)
    (hP : (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14)) :
    h2q3wCols a b x hp ≤ walshNativeBlockCount x.n x.s*runs x hp := by
  have hn1 : 1 ≤ x.n := le_trans (Nat.one_le_two_pow) hn
  obtain ⟨-, hs2, hs1, -⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hS] at hs2 hs1
  have hT : (2^mid x hp)*(2^mid x hp) ≤ 4*x.s*x.p :=
    (oracleUnitPackedLayout_volume (index := 0) (by omega) (by omega) hp).2.le
  have hcore := h2q3wy_core x.n x.s x.p (2^mid x hp) K ((a:ℝ)/b) hK hn hs2 hP hs1 hT
    (by positivity) hU
  have hw := (h2q3wy_window a b hb x hp).2
  have e : ((2:ℝ)^(2*mid x hp : ℕ)) = (((2^mid x hp)*(2^mid x hp) : ℕ) : ℝ) := by
    push_cast; rw [pow_mul']; ring
  rw [e] at hw
  have h3 : (h2q3wCols a b x hp : ℝ) ≤ ((walshNativeBlockCount x.n x.s : ℕ) : ℝ) := hw.trans hcore
  have h4 : h2q3wCols a b x hp ≤ walshNativeBlockCount x.n x.s := by exact_mod_cast h3
  exact h4.trans (Nat.le_mul_of_pos_right _ (by unfold runs; omega))

theorem h2q3wy_nat_facts (a b : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (hn : 0 < x.n) (hcJ : h2q3wCols a b x hp ≤ walshNativeBlockCount x.n x.s*runs x hp) :
    h2q3wTagCount a b x hp source hn*h2q3wCols a b x hp ≤ 2*(x.len*runs x hp) ∧
    h2q3wTagCount a b x hp source hn*h2q3wCols a b x hp ≤
      2*(walshNativeBlockCount x.n x.s*h2q3wBands x hp^2*runs x hp) := by
  have hC := h2q3wy_tag_cols a b x hp source hn hcJ
  have hlen : x.len = walshNativeBlockCount x.n x.s*(x.n*x.n) := rfl
  unfold h2q3wTagCount
  set J := walshNativeBlockCount x.n x.s
  set r := h2q3wPairRank x hp source hn (h2q3wBands x hp*h2q3wBands x hp)
  have e : r*h2q3wChunks a b x hp*h2q3wCols a b x hp = r*(h2q3wChunks a b x hp*h2q3wCols a b x hp) :=
    Nat.mul_assoc _ _ _
  rw [e]
  constructor
  · calc _ ≤ (x.n*x.n)*(2*(J*runs x hp)) :=
          Nat.mul_le_mul (h2q3wy_rank_le_nn x hp source hn _) hC
      _ = _ := by rw [hlen]; ring
  · calc _ ≤ (h2q3wBands x hp*h2q3wBands x hp)*(2*(J*runs x hp)) :=
          Nat.mul_le_mul (h2q3wy_rank_le x hp source hn _) hC
      _ = _ := by ring

open Classical in
theorem h2q3wy_facts : ∃ Cp : ℝ, 0 < Cp ∧ ∀ a b : ℕ, 0 < b → ((a : ℝ)/b) ≤ h2MUCap →
    ∃ N₀ : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (source : ℕ → ℤ),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      H2Q3WTagFacts x hp source hn ((a : ℝ)/b) Cp (h2q3wTagCount a b x hp source hn)
        (h2q3wCols a b x hp) (fun z => h2q3wReqF a b x hp source hn z.val)
        (fun z => h2q3wJobF a b x hp z.val) := by
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 10^14 ≤ K := ⟨_, le_rfl⟩
  refine ⟨2, by norm_num, fun a b hb hU => ⟨2^K, fun x _ hp hn source hreg => ?_⟩⟩
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  have e : foldedScratchOracleTask.pars x = [x.n, x.U, x.s, x.p] := rfl
  simp only [e, parN, parS, parP] at hN hS hP
  simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hN hS hP
  have hcJ := h2q3wy_cols_J a b K hb hK hU x hp hN hS hP
  obtain ⟨n1, n2⟩ := h2q3wy_nat_facts a b x hp source hn hcJ
  obtain ⟨w1, w2⟩ := h2q3wy_window a b hb x hp
  have hc : 0 < h2q3wCols a b x hp := by unfold h2q3wCols; positivity
  have hcR : (0:ℝ) < h2q3wCols a b x hp := by exact_mod_cast hc
  unfold H2Q3WTagFacts
  simp only []
  refine ⟨w1, w2, ?_, ?_, hcJ, n2⟩
  · exact_mod_cast n1
  · have hI := h2q3wy_image_le a b x hp source hn (h2q3wTagCount a b x hp source hn) (h2q3wCols a b x hp)
    rw [le_div_iff₀ hcR]
    have hch := h2q3wy_tag_cols a b x hp source hn hcJ
    have : (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
        (fun z => ((h2q3wDict x hp source hn 0 (h2q3wTagCount a b x hp source hn) (h2q3wCols a b x hp)
          (fun z => h2q3wReqF a b x hp source hn z.val) (fun z => h2q3wJobF a b x hp z.val)).query z,
          h2q3wReqF a b x hp source hn z.val))).card)*h2q3wCols a b x hp ≤
        2*(walshNativeBlockCount x.n x.s*x.n*x.n)*runs x hp := by
      calc _ ≤ (x.n*x.n*h2q3wChunks a b x hp)*h2q3wCols a b x hp := Nat.mul_le_mul_right _ hI
        _ = (x.n*x.n)*(h2q3wChunks a b x hp*h2q3wCols a b x hp) := by ring
        _ ≤ (x.n*x.n)*(2*(walshNativeBlockCount x.n x.s*runs x hp)) := Nat.mul_le_mul_left _ hch
        _ = _ := by ring
    have h' := (Nat.cast_le (α := ℝ)).mpr this
    push_cast at h'
    convert h' using 3 <;> first | rfl | (push_cast; ring)

theorem h2q3w_tags_facts_done : stub_pi% @h2q3w_tags_facts.stmt := h2q3wy_facts

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' words, desc: the program of `frontierH2Q3W_desc`

Frame `[b, r, fr]`, `r` the `H2Q3WTags` record `[fr₀,r₁,qw,wid,reqT,jobT,tags,cols]`.
```
v3 := M(r+1) ; v4 := M(v3+1) ; v13 := s ; v14 := p            -- r₁, ctx
v6 := clog₄(s·p) ; v7 := ceil(v6)                              -- M, T = M+k
v8 := T+T ; v15 := 2M ; v16 := C·2M+D-1 ; v17 := T+1
v18 := div(v16, D, v17) ; v19 := 2M - v18                      -- anchor, cap
v20 := fr+9 ; v21 := fr+10 ; v22 := v21+v8                     -- capTab, siteTab, record
M(v20) := v19 ; for v12 < v8: M(v21+v12) := 1
M(fr..fr+8) := [v8,1,v21,v20,v18,reqT,jobT,qw,wid]
M(v22..v22+4) := [v22+5, r₁, fr, tags, cols] ; v0 := v22
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Loads and the two calls, then `s`. -/
def h2q3wvAB (pClog pCeil : ℕ) (s : Stmt) : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;; .set 13 (M (v 4 +' k 5)) ;;
  .set 14 (M (v 4 +' k 6)) ;; .call pClog [v 13,v 14] 6 ;; .call pCeil [v 6] 7 ;; s

/-- Sizes, anchor, cap and table addresses, then `s`. -/
def h2q3wvCC (pDiv : ℕ) (s : Stmt) : Stmt :=
  .set 8 (v 7 +' v 7) ;; .set 15 (v 6 +' v 6) ;;
  .set 16 ((k 8024864471460624 *' v 15) +' k 99999999999999999) ;; .set 17 (v 7 +' k 1) ;;
  .call pDiv [v 16,k 100000000000000000,v 17] 18 ;; .set 19 (v 15 -' v 18) ;;
  .set 20 (v 2 +' k 9) ;; .set 21 (v 2 +' k 10) ;; .set 22 (v 21 +' v 8) ;; s

def h2q3wvSites : Stmt := Stmt.for 12 (v 8) (.store (v 21 +' v 12) (k 1))

def h2q3wvRec : Stmt :=
  .set 24 (v 22 +' k 5) ;;
  .store (v 22) (v 24) ;; .store (v 22 +' k 1) (v 3) ;; .store (v 22 +' k 2) (v 2) ;;
  .store (v 22 +' k 3) (M (v 1 +' k 6)) ;; .store (v 22 +' k 4) (M (v 1 +' k 7)) ;;
  .set 0 (v 22)

def h2q3wvHdr : Stmt :=
  .store (v 20) (v 19) ;; h2q3wvSites ;;
  .store (v 2) (v 8) ;; .store (v 2 +' k 1) (k 1) ;; .store (v 2 +' k 2) (v 21) ;;
  .store (v 2 +' k 3) (v 20) ;; .store (v 2 +' k 4) (v 18) ;;
  .store (v 2 +' k 5) (M (v 1 +' k 4)) ;; .store (v 2 +' k 6) (M (v 1 +' k 5)) ;;
  .store (v 2 +' k 7) (M (v 1 +' k 2)) ;; .store (v 2 +' k 8) (M (v 1 +' k 3)) ;;
  h2q3wvRec

def h2q3wvBody (pClog pCeil pDiv : ℕ) : Stmt :=
  h2q3wvAB pClog pCeil (h2q3wvCC pDiv h2q3wvHdr)

/-- The library: body, `clog₄`, `ceil`, `div`. -/
def h2q3wvLib (base : ℕ) : Program :=
  [h2q3wvBody (base+1) (base+2) (base+3),pcClog4Body,pcCeilBody,h2q3sDivBody]

theorem h2q3wvLib_get {P : Program} {base : ℕ} (h : Installed P base (h2q3wvLib base)) :
    P[base]? = some (h2q3wvBody (base+1) (base+2) (base+3)) ∧ P[base+1]? = some pcClog4Body ∧
      P[base+2]? = some pcCeilBody ∧ P[base+3]? = some h2q3sDivBody :=
  ⟨by simpa [h2q3wvLib] using h 0 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 1 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 2 (by simp [h2q3wvLib]),
   by simpa [h2q3wvLib] using h 3 (by simp [h2q3wvLib])⟩

end

end Frontier
end APSPResearch

end
