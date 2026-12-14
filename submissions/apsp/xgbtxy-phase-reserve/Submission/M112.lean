import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Nat.SuccPred
import Mathlib.Order.Lattice.Nat
import Submission.M114
import Submission.M115
import Submission.M116
import Submission.M4
import Submission.M6
import Submission.M66
import Submission.M70
import Submission.M72
import Submission.M75
import Submission.M76
import Submission.M78
import Submission.M79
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
# H2 / Q3, marg `bidx` (M3): `DEC`, its `IMeets`

`DEC(code, n, m, ntab, ptab)` returns `rank+1` if the word of code `code` has `m` nones, else `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The value of the decoder. -/
def m3decVal (n m code : ℕ) : ℕ :=
  if (h2q3m3st n code n).2.1 = m then (h2q3m3st n code n).2.2+1 else 0

open APSPResearch.Mix in
theorem m3decVal_word {n : ℕ} (m : ℕ) (w : Word n) :
    m3decVal n m (h2Q3WordCode w) = if h2q3m3cnt w = m then h2q3m3rk n w+1 else 0 := by
  simp [m3decVal, h2q3m3st_word]

section

variable {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv)

theorem m3dec_post (s : SlSt) :
    (smRun E h2q3m3DecPost s).ρ 0 = (if s.ρ 7 = s.ρ 2 then s.ρ 8 + 1 else 0) ∧
      (smRun E h2q3m3DecPost s).μ = s.μ ∧ (smRun E h2q3m3DecPost s).r = s.r := by
  simp only [smRun, h2q3m3DecPost, Sm.step_set', Sm.step_cset', slEv, Cn.b]
  by_cases h : s.ρ 7 = s.ρ 2 <;> simp [Function.update_apply, h]

theorem h2q3m3Dec_cost (s0 : SlSt) (n : ℕ) :
    m3cost E h2q3m3DecPre h2q3m3DecBody h2q3m3DecPost 5 (v 1) n s0 ≤ 150*n+60 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3m3DecPre, h2q3m3DecBody, h2q3m3DecPost, h2q3m3DecSegA,
    h2q3m3DecSegB, h2q3m3DecSegC, Finset.sum_const]
  omega

theorem h2q3m3Dec_imeets (E : SmEnv) {p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3m3Dec)
    {code n m ntab ptab : ℕ} {μ : ℕ → ℤ} {r0 : Set ℤ} (hc : M3DecCtx μ r0 code n ntab ptab)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : ntab+n*(n+2)+(n+2) ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) :
    IMeets lim P p d [(code : ℤ),(n : ℤ),(m : ℤ),(ntab : ℤ),(ptab : ℤ)] μ r0 (150*n+60)
      fun ret μ' r' => ret = ((m3decVal n m code : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := m3dec_iter E (m := m) hc
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p12, pm, pr⟩ := m3dec_pre E (code := code) (n := n) (m := m)
    (ntab := ntab) (ptab := ptab) (μ := μ) (r0 := r0)
  have hn6 : 5^(n+1) = 5*5^n := by ring
  have h5n : 1 ≤ 5^n := Nat.one_le_pow _ _ (by omega)
  refine (m3proc3_imeets (d := d) E hB h2q3m3DecPre h2q3m3DecPost h2q3m3DecBody 5 (v 1) n
    [code, n, m, ntab, ptab] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono (h2q3m3Dec_cost E _ n) ?_
  · simp only [smOk, h2q3m3DecPre, Sm.ok, Sm.step_set', slRok, slEv, m3init, and_true]
    simp [Function.update_apply]
    omega
  · simp [h2q3m3DecBody, h2q3m3DecSegA, h2q3m3DecSegB, h2q3m3DecSegC, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp [slRok, slEv, h1]
  · intro j hj
    exact m3dec_bodyok E hc j hj _ (hit j hj.le) hsp1 hsp2 hsB hw
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h12, hm, hr⟩ := hit n le_rfl
    obtain ⟨-, -, b3⟩ := h2q3m3st_bnd n code hc.code_lt n le_rfl
    generalize smIter E h2q3m3DecBody 5 (smRun E h2q3m3DecPre (m3init [code, n, m, ntab, ptab] μ r0)) n = s at *
    simp only [smOk, h2q3m3DecPost, Sm.ok, Sm.step_set', Sm.step_cset', slRok, slEv, Cn.ok, Cn.b, h7, h2, h8,
      and_true]
    norm_num
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0, h1', h2', h3', h4', h5', h6', h7', h8', h12', hm, hr⟩ := hit n le_rfl
    obtain ⟨q1, q2, q3⟩ := m3dec_post E (smIter E h2q3m3DecBody 5 (smRun E h2q3m3DecPre (m3init [code, n, m, ntab, ptab] μ r0)) n)
    simp only [m3fin] at h1 h2 h3
    rw [q1, h7', h2', h8'] at h1
    rw [q2, hm] at h2
    rw [q3, hr] at h3
    refine ⟨?_, h2, h3⟩
    rw [h1]
    unfold m3decVal
    split_ifs <;> simp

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
# H2 / Q3, marg `bidx` (M3): `PASS`, one unit's decoding pass over the rows

Frame `[bw, F, f, count, T, n, m, ntab, ptab, stride, r, code, res, old, t14, new]`.
Row `r`: `res = DEC(code, n, m, ntab, ptab)` for `code = mem[bw + r*F + f]`, then
`T[r] := T[r] + (res-1)*stride` if `T[r] > 0` and `res > 0`, else `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m3PassBody (pd : ℕ) : List Sm :=
  [.ld 11 ((v 0 +' (v 10 *' v 1)) +' v 2), .call pd [v 11, v 5, v 6, v 7, v 8] 12,
   .ld 13 (v 4 +' v 10), .set 14 (k 0), .cset (.lt (k 0) (v 13)) 14 (v 12), .set 15 (k 0),
   .cset (.lt (k 0) (v 14)) 15 (v 13 +' ((v 14 -' k 1) *' v 9)), .st (v 4 +' v 10) (v 15)]
def h2q3m3Pass (pd : ℕ) : Stmt :=
  smStmt [] ;; (Stmt.for 10 (v 3) (smStmt (h2q3m3PassBody pd)) ;; smStmt [])

/-- The decoder call. -/
def m3EDec (pd : ℕ) : SmEnv where
  O := fun p args _ => if p = pd then m3decVal (args.getD 1 0) (args.getD 2 0) (args.getD 0 0) else 0
  Mf := fun _ _ μ => μ
  Rf := fun _ _ r => r
  Tc := fun _ args => 150*(args.getD 1 0)+60

/-- The decoder's result for row `r` of unit `f`. -/
def m3val (μ : ℕ → ℤ) (bw F f n m r : ℕ) : ℕ := m3decVal n m (μ (bw+r*F+f)).toNat

/-- The new cell of row `r`. -/
def m3newT (μ : ℕ → ℤ) (bw F f n m T stride r : ℕ) : ℕ :=
  if 0 < (μ (T+r)).toNat ∧ 0 < m3val μ bw F f n m r then
    (μ (T+r)).toNat+(m3val μ bw F f n m r-1)*stride else 0

/-- The memory after `j` rows. -/
def m3passMem (μ : ℕ → ℤ) (bw F f n m T stride j : ℕ) : ℕ → ℤ := fun z =>
  if T ≤ z ∧ z < T+j then ((m3newT μ bw F f n m T stride (z-T) : ℕ) : ℤ) else μ z

/-- Hypotheses of a pass. -/
structure M3PassCtx (μ : ℕ → ℤ) (r0 : Set ℤ) (bw F f count T n ntab ptab : ℕ) : Prop where
  codes : ∀ r < count, 0 ≤ μ (bw+r*F+f) ∧ (μ (bw+r*F+f)).toNat < 5^n
  pow_ : ∀ j < n, μ (ptab+j) = ((5^j : ℕ) : ℤ)
  tab_ : ∀ r < n, ∀ c < n+2, μ (ntab+(r*(n+2)+c)) = ((m3Nq r c : ℕ) : ℤ)
  live_pow : ∀ j < n, ((ptab+j : ℕ) : ℤ) ∈ r0
  live_tab : ∀ r < n, ∀ c < n+2, ((ntab+(r*(n+2)+c) : ℕ) : ℤ) ∈ r0
  live_T : ∀ r < count, ((T+r : ℕ) : ℤ) ∈ r0
  live_code : ∀ r < count, ((bw+r*F+f : ℕ) : ℤ) ∈ r0
  nonneg : ∀ r < count, 0 ≤ μ (T+r)
  dT_pow : T+count ≤ ptab ∨ ptab+n ≤ T
  dT_tab : T+count ≤ ntab ∨ ntab+(n+1)*(n+2)+1 ≤ T
  dT_code : ∀ r < count, ∀ r' < count, T+r' ≠ bw+r*F+f

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): the pass's loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem Sm.step_st' (E : SmEnv) (a e : Expr) (s : SlSt) :
    (Sm.st a e).step E s = ⟨s.ρ, Function.update s.μ (slEv s.ρ a) (slEv s.ρ e), insert ((slEv s.ρ a : ℕ) : ℤ) s.r⟩ := rfl
theorem Sm.step_call' (E : SmEnv) (p : ℕ) (args : List Expr) (x : ℕ) (s : SlSt) :
    (Sm.call p args x).step E s = ⟨Function.update s.ρ x (E.O p (args.map (slEv s.ρ)) s.μ),
      E.Mf p (args.map (slEv s.ρ)) s.μ, E.Rf p (args.map (slEv s.ρ)) s.r⟩ := rfl

def M3PassInv (bw F f count T n m ntab ptab stride : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = bw ∧ s.ρ 1 = F ∧ s.ρ 2 = f ∧ s.ρ 3 = count ∧ s.ρ 4 = T ∧ s.ρ 5 = n ∧ s.ρ 6 = m ∧ s.ρ 7 = ntab ∧
    s.ρ 8 = ptab ∧ s.ρ 9 = stride ∧ s.ρ 10 = j ∧ s.μ = m3passMem μ bw F f n m T stride j ∧ r0 ⊆ s.r ∧
    m3cells T j ⊆ s.r

theorem m3pass_mem_code {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n ntab ptab : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab) (m stride j : ℕ) (hj : j < count) :
    m3passMem μ bw F f n m T stride j (bw+j*F+f) = μ (bw+j*F+f) := by
  simp only [m3passMem]
  rw [if_neg]
  intro ⟨h1, h2⟩
  exact hc.dT_code j hj (bw+j*F+f-T) (by omega) (by omega)

theorem m3pass_mem_old {μ : ℕ → ℤ} (bw F f n m T stride j : ℕ) :
    m3passMem μ bw F f n m T stride j (T+j) = μ (T+j) := by
  simp only [m3passMem]
  rw [if_neg (by omega)]

section

variable (pd : ℕ)

theorem m3pass_step {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n m ntab ptab stride : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab) (j : ℕ) (hj : j < count) (s : SlSt)
    (hs : M3PassInv bw F f count T n m ntab ptab stride μ r0 j s) :
    M3PassInv bw F f count T n m ntab ptab stride μ r0 (j+1)
      { smRun (m3EDec pd) (h2q3m3PassBody pd) s with
        ρ := Function.update (smRun (m3EDec pd) (h2q3m3PassBody pd) s).ρ 10 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hr, hcl⟩ := hs
  have hcode := m3pass_mem_code hc m stride j hj
  have hold := m3pass_mem_old (μ := μ) bw F f n m T stride j
  simp only [h2q3m3PassBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_st', Sm.step_call', m3EDec,
    slEv, Cn.b, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm]
  simp only [Nat.reduceEqDiff, reduceIte, ite_true, ite_false, hcode, hold, List.getD_cons_succ, List.getD_cons_zero]
  have hnew : (if 0 < (if 0 < (μ (T+j)).toNat then m3decVal n m (μ (bw+j*F+f)).toNat else 0) then
      (μ (T+j)).toNat+((if 0 < (μ (T+j)).toNat then m3decVal n m (μ (bw+j*F+f)).toNat else 0)-1)*stride else 0) =
      m3newT μ bw F f n m T stride j := by
    unfold m3newT m3val
    by_cases h1 : 0 < (μ (T+j)).toNat <;> by_cases h2 : 0 < m3decVal n m (μ (bw+j*F+f)).toNat <;> simp [h1, h2]
  simp only [decide_eq_true_eq, hnew]
  refine ⟨by simp [Function.update_apply, h0], by simp [Function.update_apply, h1], by simp [Function.update_apply, h2],
    by simp [Function.update_apply, h3], by simp [Function.update_apply, h4], by simp [Function.update_apply, h5],
    by simp [Function.update_apply, h6], by simp [Function.update_apply, h7], by simp [Function.update_apply, h8],
    by simp [Function.update_apply, h9], by simp [Function.update_apply], ?_, ?_, ?_⟩
  · funext z
    dsimp only
    by_cases hz : z = T+j
    · subst hz; simp [m3passMem]
    · rw [Function.update_of_ne hz]
      simp only [m3passMem]
      by_cases h3 : T ≤ z ∧ z < T+(j+1)
      · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
      · rw [if_neg (by omega), if_neg h3]
  · intro z hz; exact Set.mem_insert_of_mem _ (hr hz)
  · intro z hz
    simp only [m3cells, Set.mem_ofPred_eq] at hz
    by_cases h : z = ((T+j : ℕ) : ℤ)
    · subst h; exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ (hcl ?_)
      simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

theorem m3pass_iter {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n m ntab ptab stride : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab) :
    ∀ j ≤ count, M3PassInv bw F f count T n m ntab ptab stride μ r0 j
      (smIter (m3EDec pd) (h2q3m3PassBody pd) 10 (smRun (m3EDec pd) []
        (m3init [bw, F, f, count, T, n, m, ntab, ptab, stride] μ r0)) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, M3PassInv, m3init]
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [m3passMem]
    · intro z hz; simp only [m3cells, Set.mem_ofPred_eq] at hz; omega
  | succ j ih =>
    intro hj
    exact m3pass_step pd hc j (by omega) _ (ih (by omega))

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
# H2 / Q3, marg `bidx` (M3): `PASS`, its `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (pd : ℕ)

theorem m3idx_lt (n r c : ℕ) (hr : r < n) (hc : c < n+2) : r*(n+2)+c < (n+1)*(n+2)+1 := by
  have h1 : (r+1)*(n+2) ≤ n*(n+2) := Nat.mul_le_mul_right _ hr
  have h2 : (r+1)*(n+2) = r*(n+2)+(n+2) := by ring
  have h3 : (n+1)*(n+2) = n*(n+2)+(n+2) := by ring
  omega

theorem m3mulle (V Din stride old B : ℕ) (hV1 : 1 ≤ V) (hV : V ≤ Din) (ho : old ≤ stride)
    (hD : Din*stride ≤ B) : (V-1)*stride ≤ B ∧ old+(V-1)*stride ≤ B := by
  obtain ⟨V', rfl⟩ : ∃ V', V = V'+1 := ⟨V-1, by omega⟩
  have h1 : (V'+1)*stride ≤ Din*stride := Nat.mul_le_mul_right _ hV
  have h2 : (V'+1)*stride = V'*stride+stride := by ring
  simp only [Nat.add_sub_cancel]
  omega

theorem m3pass_decctx {μ : ℕ → ℤ} {r0 r1 : Set ℤ} {bw F f count T n m ntab ptab stride : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab) (j : ℕ) (hj : j < count) (hr : r0 ⊆ r1) :
    M3DecCtx (m3passMem μ bw F f n m T stride j) r1 (μ (bw+j*F+f)).toNat n ntab ptab where
  code_lt := (hc.codes j hj).2
  pow_ := fun i hi => by
    simp only [m3passMem]
    rw [if_neg (by have := hc.dT_pow; omega)]; exact hc.pow_ i hi
  tab_ := fun r hr' c hc' => by
    simp only [m3passMem]
    have := m3idx_lt n r c hr' hc'
    rw [if_neg (by have := hc.dT_tab; omega)]; exact hc.tab_ r hr' c hc'
  live_pow := fun i hi => hr (hc.live_pow i hi)
  live_tab := fun r hr' c hc' => hr (hc.live_tab r hr' c hc')

theorem m3pass_bodyok (hB : (B : ℤ) ≤ lim.word) {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n m ntab ptab stride Din : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab) (hpd : P[pd]? = some h2q3m3Dec)
    (hd : d < lim.depth) (j : ℕ) (hj : j < count) (s : SlSt)
    (hs : M3PassInv bw F f count T n m ntab ptab stride μ r0 j s)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : ntab+n*(n+2)+(n+2) ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word)
    (hf : f < F) (hspT : T+count ≤ lim.space) (hspC : bw+count*F ≤ lim.space)
    (hold : ∀ r < count, (μ (T+r)).toNat ≤ stride) (hval : ∀ r < count, m3val μ bw F f n m r ≤ Din)
    (hDS : Din*stride ≤ B) (hDB : Din ≤ B) :
    smOk (m3EDec pd) lim P d B (h2q3m3PassBody pd) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hr, hcl⟩ := hs
  have hcode := m3pass_mem_code hc m stride j hj
  have hold' := m3pass_mem_old (μ := μ) bw F f n m T stride j
  simp only [h2q3m3PassBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_st', Sm.step_call',
    m3EDec, smRun, slRok, slEv, Cn.ok, Cn.b, List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, hm]
  simp only [Nat.reduceEqDiff, reduceIte, ite_true, ite_false, hcode, hold', List.getD_cons_succ,
    List.getD_cons_zero]
  have hjF : (j+1)*F ≤ count*F := Nat.mul_le_mul_right _ hj
  have hjF2 : (j+1)*F = j*F+F := by ring
  have lc := hc.live_code j hj
  have lT := hc.live_T j hj
  have hv : m3val μ bw F f n m j ≤ Din := hval j hj
  have ho : (μ (T+j)).toNat ≤ stride := hold j hj
  have hcodeN := (hc.codes j hj).1
  have hnn := hc.nonneg j hj
  simp only [decide_eq_true_eq]
  refine ⟨⟨⟨⟨trivial, ⟨trivial, trivial, by omega⟩, by omega⟩, trivial, by omega⟩, by omega, hr lc, hcodeN⟩,
    ⟨?_, hd, Set.Subset.rfl, fun r1 hr1 => ?_⟩, ⟨⟨trivial, trivial, by omega⟩, by omega, hr lT, hnn⟩, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl <;> trivial
  · refine (h2q3m3Dec_imeets (m3EDec pd) hB hpd (m3pass_decctx hc j hj (hr.trans hr1)) hsp1 hsp2 hsB hw hn).mono
      le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  · have hv' : m3decVal n m (μ (bw+j*F+f)).toNat ≤ Din := hv
    by_cases h : 0 < (μ (T+j)).toNat
    · simp only [h, if_true]
      by_cases h2 : 0 < m3decVal n m (μ (bw+j*F+f)).toNat
      · have := m3mulle _ Din stride _ B h2 hv' ho hDS
        and_intros <;> first | omega | trivial | (intro _; and_intros <;> first | omega | trivial)
      · and_intros <;> first | omega | trivial | (intro h'; omega)
    · simp only [h, if_false]
      and_intros <;> first | omega | trivial | (intro h'; omega)

theorem m3pass_bodycost {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n m ntab ptab stride : ℕ} (j : ℕ) (s : SlSt)
    (hs : M3PassInv bw F f count T n m ntab ptab stride μ r0 j s) :
    smCost (m3EDec pd) (h2q3m3PassBody pd) s ≤ 150*n+130 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hr, hcl⟩ := hs
  simp only [h2q3m3PassBody, smCost, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_cset', Sm.step_st', Sm.step_call',
    m3EDec, slEv, Cn.cost, Expr.cost, List.map, Function.update_apply, h5, List.sum_cons, List.sum_nil]
  simp only [Nat.reduceEqDiff, reduceIte, ite_true, ite_false, List.getD_cons_succ, List.getD_cons_zero]
  omega

theorem h2q3m3Pass_imeets (hB : (B : ℤ) ≤ lim.word) {p : ℕ} (hp : P[p]? = some (h2q3m3Pass pd))
    (hpd : P[pd]? = some h2q3m3Dec) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {r0 : Set ℤ} {bw F f count T n m ntab ptab stride Din : ℕ}
    (hc : M3PassCtx μ r0 bw F f count T n ntab ptab)
    (hsp1 : ptab+n ≤ lim.space) (hsp2 : ntab+n*(n+2)+(n+2) ≤ lim.space) (hsB : lim.space ≤ B)
    (hw : 5^(n+1) ≤ B) (hn : (n : ℤ) ≤ lim.word) (hf : f < F) (hspT : T+count ≤ lim.space)
    (hspC : bw+count*F ≤ lim.space)
    (hold : ∀ r < count, (μ (T+r)).toNat ≤ stride) (hval : ∀ r < count, m3val μ bw F f n m r ≤ Din)
    (hDS : Din*stride ≤ B) (hDB : Din ≤ B) (hcount : (count : ℤ) ≤ lim.word) :
    IMeets lim P p d [(bw : ℤ),(F : ℤ),(f : ℤ),(count : ℤ),(T : ℤ),(n : ℤ),(m : ℤ),(ntab : ℤ),(ptab : ℤ),
        (stride : ℤ)] μ r0 (count*(150*n+140)+30)
      fun ret μ' r' => ret = (bw : ℤ) ∧ μ' = m3passMem μ bw F f n m T stride count ∧ r0 ⊆ r' ∧
        m3cells T count ⊆ r' := by
  have hit := m3pass_iter pd (stride := stride) (m := m) hc
  refine (m3proc3_imeets (d := d) (m3EDec pd) hB [] [] (h2q3m3PassBody pd) 10 (v 3) count
    [bw, F, f, count, T, n, m, ntab, ptab, stride] μ r0 hp ?_ ?_ ?_ ?_ ?_ hcount).mono ?_ ?_
  · trivial
  · simp [h2q3m3PassBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, h2, h3, -⟩ := hit j hj
    simp [slRok, slEv, h3]
  · intro j hj
    exact m3pass_bodyok pd hB hc hpd hd j hj _ (hit j hj.le) hsp1 hsp2 hsB hw hn hf hspT hspC hold hval hDS hDB
  · trivial
  · unfold m3cost
    simp only [smCost, Expr.cost]
    have hb : ∀ j ∈ Finset.range count, (1 + smCost (m3EDec pd) (h2q3m3PassBody pd)
        (smIter (m3EDec pd) (h2q3m3PassBody pd) 10 (smRun (m3EDec pd) []
          (m3init [bw, F, f, count, T, n, m, ntab, ptab, stride] μ r0)) j) + 7) ≤ 150*n+138 := by
      intro j hj
      have := m3pass_bodycost pd j _ (hit j (by simp at hj; omega))
      omega
    have := Finset.sum_le_card_nsmul _ _ _ hb
    simp only [Finset.card_range, smul_eq_mul] at this
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨h0', -, -, -, -, -, -, -, -, -, -, hm, hr, hcl⟩ := hit count le_rfl
    simp only [m3fin, smRun] at h1 h2 h3 h0' hm hr hcl
    exact ⟨by rw [h1, h0'], by rw [h2, hm], hr.trans h3, hcl.trans h3⟩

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
# H2 / Q3, marg `bidx` (M3): `PB`, the units loop calling `PASS` (definitions)

Frame `[us, F, bw, T, count, ws, a, f, stride, n, L, m, ntab, ptab, meta, Din, res]`; the loop runs
`F*a` times (`a = allpos`). Unit `f`: context `u`, scratch `wsf` = `ntab` (`(n+1)(n+2)+1` cells),
`ptab = wsf+(n+2)^2` (`n+1` cells), meta `ptab+n+1 = m`, `ptab+n+2 = Din`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3m3PbBody (pp : ℕ) : List Sm :=
  [.ld 9 (v 0), .ld 10 (v 0 +' k 2), .set 12 (v 5),
   .set 13 (v 5 +' ((v 9 +' k 2) *' (v 9 +' k 2))),
   .set 14 (v 13 +' (v 9 +' k 1)), .ld 11 (v 14), .ld 15 (v 14 +' k 1),
   .call pp [v 2, v 1, v 7, v 4, v 3, v 9, v 11, v 12, v 13, v 8] 16,
   .set 8 (v 8 *' v 15),
   .set 0 (v 0 +' (k 14 +' (k 3 *' v 10))),
   .set 5 (v 5 +' (((v 9 +' k 2) *' (v 9 +' k 2)) +' ((k 4 *' ((v 9 +' v 10) +' k 4)) +' k 16)))]
def h2q3m3Pb (pp : ℕ) : Stmt :=
  smStmt [.set 8 (k 1)] ;; (Stmt.for 7 (v 1 *' v 6) (smStmt (h2q3m3PbBody pp)) ;; smStmt [])

/-- The pass call. -/
def m3EPass (pp : ℕ) : SmEnv where
  O := fun _ args _ => args.getD 0 0
  Mf := fun p args μ => if p = pp then
    m3passMem μ (args.getD 0 0) (args.getD 1 0) (args.getD 2 0) (args.getD 5 0) (args.getD 6 0)
      (args.getD 4 0) (args.getD 9 0) (args.getD 3 0) else μ
  Rf := fun p args r => if p = pp then r ∪ m3cells (args.getD 4 0) (args.getD 3 0) else r
  Tc := fun p args => if p = pp then (args.getD 3 0)*(150*(args.getD 5 0)+140)+30 else 0

/-- The data of a units loop. -/
structure PbP where
  μ : ℕ → ℤ
  bw : ℕ
  F : ℕ
  count : ℕ
  nf : ℕ → ℕ
  mf : ℕ → ℕ
  Df : ℕ → ℕ

def PbP.val (P : PbP) (f r : ℕ) : ℕ := m3decVal (P.nf f) (P.mf f) (P.μ (P.bw+r*P.F+f)).toNat
def PbP.stride (P : PbP) (j : ℕ) : ℕ := ∏ g ∈ Finset.range j, P.Df g

/-- The row accumulators after `j` units. -/
def PbP.tv (P : PbP) (T : ℕ) : ℕ → ℕ → ℕ
  | 0, r => (P.μ (T+r)).toNat
  | j+1, r => if 0 < P.tv T j r ∧ 0 < P.val j r then P.tv T j r + (P.val j r-1)*P.stride j else 0

def PbP.mem (P : PbP) (T j : ℕ) : ℕ → ℤ := fun z =>
  if T ≤ z ∧ z < T+P.count then ((P.tv T j (z-T) : ℕ) : ℤ) else P.μ z

def m3ctxW (L : ℕ) : ℕ := 14+3*L
def m3scr (n L : ℕ) : ℕ := (n+2)^2+4*(n+L+4)+16
def m3wsOf (nf : ℕ → ℕ) (L ws j : ℕ) : ℕ := ws+∑ g ∈ Finset.range j, m3scr (nf g) L

theorem m3pb_mem_step (P : PbP) (T j : ℕ) (hF : j < P.F) (hc : P.bw+P.count*P.F ≤ T) :
    m3passMem (P.mem T j) P.bw P.F j (P.nf j) (P.mf j) T (P.stride j) P.count = P.mem T (j+1) := by
  funext z
  simp only [m3passMem, PbP.mem]
  by_cases hz : T ≤ z ∧ z < T+P.count
  · rw [if_pos hz, if_pos hz]
    simp only [m3newT, m3val, PbP.tv, PbP.val]
    have h1 : P.bw+(z-T)*P.F+j < T := by
      have : (z-T+1)*P.F ≤ P.count*P.F := Nat.mul_le_mul_right _ (by omega)
      have : (z-T+1)*P.F = (z-T)*P.F+P.F := by ring
      omega
    have e1 : P.mem T j (T+(z-T)) = ((P.tv T j (z-T) : ℕ) : ℤ) := by
      simp only [PbP.mem]; rw [if_pos (by omega)]; congr 3; omega
    have e2 : P.mem T j (P.bw+(z-T)*P.F+j) = P.μ (P.bw+(z-T)*P.F+j) := by
      simp only [PbP.mem]; rw [if_neg (by omega)]
    simp only [e1, e2, Int.toNat_natCast]
    rfl
  · rw [if_neg hz, if_neg hz, if_neg hz]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `PB`, the loop invariant
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Hypotheses on the first `N` units. -/
structure M3PbCtx (P : PbP) (r0 : Set ℤ) (us T ws L N : ℕ) : Prop where
  n_ : ∀ f < N, P.μ (us+f*m3ctxW L) = P.nf f
  L_ : ∀ f < N, P.μ (us+f*m3ctxW L+2) = L
  m_ : ∀ f < N, P.μ (m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+(P.nf f+1)) = P.mf f
  D_ : ∀ f < N, P.μ (m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+(P.nf f+1)+1) = P.Df f
  pow_ : ∀ f < N, ∀ j < P.nf f, P.μ (m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+j) = ((5^j : ℕ) : ℤ)
  tab_ : ∀ f < N, ∀ r < P.nf f, ∀ c < P.nf f+2,
    P.μ (m3wsOf P.nf L ws f+(r*(P.nf f+2)+c)) = ((m3Nq r c : ℕ) : ℤ)
  live_u : ∀ f < N, ((us+f*m3ctxW L : ℕ) : ℤ) ∈ r0 ∧ ((us+f*m3ctxW L+2 : ℕ) : ℤ) ∈ r0
  live_m : ∀ f < N, ((m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+(P.nf f+1) : ℕ) : ℤ) ∈ r0 ∧
    ((m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+(P.nf f+1)+1 : ℕ) : ℤ) ∈ r0
  live_pow : ∀ f < N, ∀ j < P.nf f, ((m3wsOf P.nf L ws f+(P.nf f+2)*(P.nf f+2)+j : ℕ) : ℤ) ∈ r0
  live_tab : ∀ f < N, ∀ r < P.nf f, ∀ c < P.nf f+2, ((m3wsOf P.nf L ws f+(r*(P.nf f+2)+c) : ℕ) : ℤ) ∈ r0
  live_code : ∀ f < N, ∀ r < P.count, ((P.bw+r*P.F+f : ℕ) : ℤ) ∈ r0
  live_T : m3cells T P.count ⊆ r0
  codes : ∀ f < N, ∀ r < P.count, 0 ≤ P.μ (P.bw+r*P.F+f) ∧ (P.μ (P.bw+r*P.F+f)).toNat < 5^(P.nf f)
  nonneg : ∀ r < P.count, 0 ≤ P.μ (T+r)
  T1 : ∀ r < P.count, (P.μ (T+r)).toNat ≤ 1
  dcode : P.bw+P.count*P.F ≤ T
  dus : 0 < N → us+N*m3ctxW L ≤ T
  dT : T+P.count ≤ ws

def M3PbInv (P : PbP) (r0 : Set ℤ) (us T ws L a j : ℕ) (s : SlSt) : Prop :=
  s.ρ 0 = us+j*m3ctxW L ∧ s.ρ 1 = P.F ∧ s.ρ 2 = P.bw ∧ s.ρ 3 = T ∧ s.ρ 4 = P.count ∧
    s.ρ 5 = m3wsOf P.nf L ws j ∧ s.ρ 6 = a ∧ s.ρ 7 = j ∧ s.ρ 8 = P.stride j ∧
    s.μ = P.mem T j ∧ r0 ⊆ s.r

theorem PbP.mem_out (P : PbP) (T j z : ℕ) (h : z < T ∨ T+P.count ≤ z) : P.mem T j z = P.μ z := by
  simp only [PbP.mem]; rw [if_neg (by omega)]

theorem m3wsOf_succ (nf : ℕ → ℕ) (L ws j : ℕ) : m3wsOf nf L ws (j+1) = m3wsOf nf L ws j+m3scr (nf j) L := by
  simp [m3wsOf, Finset.sum_range_succ]; ring

theorem m3wsOf_ge (nf : ℕ → ℕ) (L ws j : ℕ) : ws ≤ m3wsOf nf L ws j := by simp [m3wsOf]

section

variable (pp : ℕ)

theorem m3pb_step {P : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ} (hc : M3PbCtx P r0 us T ws L N) (j : ℕ) (hj : j < N)
    (hF : j < P.F) (s : SlSt) (hs : M3PbInv P r0 us T ws L a j s) :
    M3PbInv P r0 us T ws L a (j+1)
      { smRun (m3EPass pp) (h2q3m3PbBody pp) s with
        ρ := Function.update (smRun (m3EPass pp) (h2q3m3PbBody pp) s).ρ 7 (j+1) } := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr⟩ := hs
  have hW : us+j*m3ctxW L+m3ctxW L ≤ T := by
    have := hc.dus (by omega); have : (j+1)*m3ctxW L ≤ N*m3ctxW L := Nat.mul_le_mul_right _ hj
    have : (j+1)*m3ctxW L = j*m3ctxW L+m3ctxW L := by ring
    omega
  have hw5 := m3wsOf_ge P.nf L ws j
  have hT := hc.dT
  have hn : P.mem T j (us+j*m3ctxW L) = P.nf j := by
    rw [PbP.mem_out _ _ _ _ (by unfold m3ctxW at hW ⊢; omega)]; exact hc.n_ j hj
  have hL : P.mem T j (us+j*m3ctxW L+2) = L := by
    rw [PbP.mem_out _ _ _ _ (by unfold m3ctxW at hW ⊢; omega)]; exact hc.L_ j hj
  have hmm : P.mem T j (m3wsOf P.nf L ws j+(P.nf j+2)*(P.nf j+2)+(P.nf j+1)) = P.mf j := by
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]
    exact hc.m_ j hj
  have hD : P.mem T j (m3wsOf P.nf L ws j+(P.nf j+2)*(P.nf j+2)+(P.nf j+1)+1) = P.Df j := by
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]
    exact hc.D_ j hj
  have hmem := m3pb_mem_step P T j hF hc.dcode
  simp only [h2q3m3PbBody, smRun, Sm.step_set', Sm.step_ld', Sm.step_call', m3EPass, slEv, List.map,
    Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hn, hL, hmm, hD, Int.toNat_natCast]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, hmem, hn, hL, hmm, hD, Int.toNat_natCast]
  have e1 : us+j*m3ctxW L+(14+3*L) = us+(j+1)*m3ctxW L := by unfold m3ctxW; ring
  have e2 : m3wsOf P.nf L ws j+((P.nf j+2)*(P.nf j+2)+(4*(P.nf j+L+4)+16)) = m3wsOf P.nf L ws (j+1) := by
    rw [m3wsOf_succ]; unfold m3scr; ring
  have e3 : P.stride j*P.Df j = P.stride (j+1) := by simp [PbP.stride, Finset.prod_range_succ]
  refine ⟨?_, by simp [h1], by simp [h2], by simp [h3], by simp [h4], ?_, by simp [h6], by simp, ?_, ?_, ?_⟩
  · simp; rw [← e1]
  · simp; rw [← e2]
  · simp [e3]
  · dsimp only
  · intro z hz
    exact Or.inl (hr hz)

end

theorem m3pb_iter {P : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ} (hc : M3PbCtx P r0 us T ws L N) (hN : N ≤ P.F)
    (s0 : SlSt) (h0 : s0.ρ 0 = us) (h1 : s0.ρ 1 = P.F) (h2 : s0.ρ 2 = P.bw) (h3 : s0.ρ 3 = T)
    (h4 : s0.ρ 4 = P.count) (h5 : s0.ρ 5 = ws) (h6 : s0.ρ 6 = a) (hm : s0.μ = P.mem T 0) (hr : r0 ⊆ s0.r) :
    ∀ j ≤ N, M3PbInv P r0 us T ws L a j
      (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) j) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter, smRun, M3PbInv, Sm.step_set', slEv, Function.update_apply]
    refine ⟨by simp [h0], by simp [h1], by simp [h2], by simp [h3], by simp [h4], by simp [h5, m3wsOf], by simp [h6],
      by simp, by simp [PbP.stride], ?_, hr⟩
    rw [hm]
  | succ j ih =>
    intro hj
    exact m3pb_step pp hc j (by omega) (by omega) _ (ih (by omega))

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, marg `bidx` (M3): `PB`, facts for the pass calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Numeric hypotheses of a units loop. -/
structure M3PbNum (P : PbP) (B : ℕ) (L ws N : ℕ) (space : ℕ) : Prop where
  hspace : m3wsOf P.nf L ws N ≤ space
  hsB : space ≤ B
  h100 : 100 ≤ B
  hw : ∀ f < N, 5^(P.nf f+1) ≤ B
  hval : ∀ f < N, ∀ r < P.count, P.val f r ≤ P.Df f
  hDpos : ∀ f < N, 1 ≤ P.Df f
  hDS : ∀ f < N, P.Df f*P.stride f ≤ B
  hN : N ≤ P.F
  hFB : P.F ≤ B

theorem PbP.stride_pos (P : PbP) (j : ℕ) (h : ∀ f < j, 1 ≤ P.Df f) : 1 ≤ P.stride j := by
  induction j with
  | zero => simp [PbP.stride]
  | succ j ih =>
    have := ih (fun f hf => h f (by omega))
    have := h j (by omega)
    simp only [PbP.stride, Finset.prod_range_succ] at *
    exact Nat.mul_pos ‹_› ‹_›

theorem PbP.tv_le {P : PbP} {T N : ℕ} (hT1 : ∀ r < P.count, (P.μ (T+r)).toNat ≤ 1)
    (hD : ∀ f < N, 1 ≤ P.Df f) (hv : ∀ f < N, ∀ r < P.count, P.val f r ≤ P.Df f) :
    ∀ j ≤ N, ∀ r < P.count, P.tv T j r ≤ P.stride j := by
  intro j
  induction j with
  | zero =>
    intro _ r hr
    show (P.μ (T+r)).toNat ≤ P.stride 0
    rw [show P.stride 0 = 1 by simp [PbP.stride]]; exact hT1 r hr
  | succ j ih =>
    intro hj r hr
    have h1 := ih (by omega) r hr
    have h2 := hv j (by omega) r hr
    have h3 := hD j (by omega)
    simp only [PbP.tv]
    split_ifs with h
    · have : P.stride (j+1) = P.stride j*P.Df j := by simp [PbP.stride, Finset.prod_range_succ]
      rw [this]
      obtain ⟨D, hD'⟩ : ∃ D, P.Df j = D+1 := ⟨P.Df j-1, by omega⟩
      have e : P.stride j*P.Df j = P.stride j*D+P.stride j := by rw [hD']; ring
      have hm : (P.val j r-1)*P.stride j ≤ D*P.stride j := Nat.mul_le_mul_right _ (by omega)
      rw [e, Nat.mul_comm (P.stride j) D]; omega
    · exact Nat.zero_le _

theorem PbP.val_mem (P : PbP) (T j r : ℕ) (hF : j < P.F) (hr : r < P.count) (hc : P.bw+P.count*P.F ≤ T) :
    m3val (P.mem T j) P.bw P.F j (P.nf j) (P.mf j) r = P.val j r := by
  have : (r+1)*P.F ≤ P.count*P.F := Nat.mul_le_mul_right _ (by omega)
  have : (r+1)*P.F = r*P.F+P.F := by ring
  simp only [m3val, PbP.val, PbP.mem_out _ _ _ _ (Or.inl (by omega : P.bw+r*P.F+j < T))]

theorem m3pb_passctx {P : PbP} {r0 r1 : Set ℤ} {us T ws L N : ℕ} (hc : M3PbCtx P r0 us T ws L N) (j : ℕ)
    (hj : j < N) (hF : j < P.F) (hr : r0 ⊆ r1) :
    M3PassCtx (P.mem T j) r1 P.bw P.F j P.count T (P.nf j) (m3wsOf P.nf L ws j)
      (m3wsOf P.nf L ws j+(P.nf j+2)*(P.nf j+2)) where
  codes := fun r hr' => by
    have : (r+1)*P.F ≤ P.count*P.F := Nat.mul_le_mul_right _ (by omega)
    have : (r+1)*P.F = r*P.F+P.F := by ring
    rw [PbP.mem_out _ _ _ _ (Or.inl (by have := hc.dcode; omega))]; exact hc.codes j hj r hr'
  pow_ := fun i hi => by
    have := hc.dT; have := m3wsOf_ge P.nf L ws j
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]; exact hc.pow_ j hj i hi
  tab_ := fun r hr' c hc' => by
    have := hc.dT; have := m3wsOf_ge P.nf L ws j
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]; exact hc.tab_ j hj r hr' c hc'
  live_pow := fun i hi => hr (hc.live_pow j hj i hi)
  live_tab := fun r hr' c hc' => hr (hc.live_tab j hj r hr' c hc')
  live_T := fun r hr' => hr (hc.live_T (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))
  live_code := fun r hr' => hr (hc.live_code j hj r hr')
  nonneg := fun r hr' => by
    simp only [PbP.mem]; rw [if_pos (by omega)]; exact Int.natCast_nonneg _
  dT_pow := Or.inl (by have := hc.dT; have := m3wsOf_ge P.nf L ws j; omega)
  dT_tab := Or.inl (by have := hc.dT; have := m3wsOf_ge P.nf L ws j; omega)
  dT_code := fun r hr' r' hr'' => by
    have : (r+1)*P.F ≤ P.count*P.F := Nat.mul_le_mul_right _ (by omega)
    have : (r+1)*P.F = r*P.F+P.F := by ring
    have := hc.dcode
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
# H2 / Q3, marg `bidx` (M3): `PB`, the body's side conditions
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ} (pp pd : ℕ)

theorem m3pb_bodyok (hB : (B : ℤ) ≤ lim.word) {Q : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ}
    (hc : M3PbCtx Q r0 us T ws L N) (hn : M3PbNum Q B L ws N lim.space) (hd1 : d+1 < lim.depth)
    (hpp : P[pp]? = some (h2q3m3Pass pd)) (hpd : P[pd]? = some h2q3m3Dec) (hd : d < lim.depth)
    (j : ℕ) (hj : j < N) (s : SlSt) (hs : M3PbInv Q r0 us T ws L a j s) :
    smOk (m3EPass pp) lim P d B (h2q3m3PbBody pp) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr⟩ := hs
  have hF : j < Q.F := by have := hn.hN; omega
  have hW : us+j*m3ctxW L+m3ctxW L ≤ T := by
    have := hc.dus (by omega); have : (j+1)*m3ctxW L ≤ N*m3ctxW L := Nat.mul_le_mul_right _ hj
    have : (j+1)*m3ctxW L = j*m3ctxW L+m3ctxW L := by ring
    omega
  have hw5 := m3wsOf_ge Q.nf L ws j
  have hws1 := m3wsOf_succ Q.nf L ws j
  have hwN : m3wsOf Q.nf L ws (j+1) ≤ m3wsOf Q.nf L ws N := by
    unfold m3wsOf
    have : Finset.range (j+1) ⊆ Finset.range N := Finset.range_subset_range.mpr hj
    exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset this) _
  have hT := hc.dT
  have hn' : Q.mem T j (us+j*m3ctxW L) = Q.nf j := by
    rw [PbP.mem_out _ _ _ _ (Or.inl (by unfold m3ctxW at hW ⊢; omega))]; exact hc.n_ j hj
  have hL : Q.mem T j (us+j*m3ctxW L+2) = L := by
    rw [PbP.mem_out _ _ _ _ (Or.inl (by unfold m3ctxW at hW ⊢; omega))]; exact hc.L_ j hj
  have hmm : Q.mem T j (m3wsOf Q.nf L ws j+(Q.nf j+2)*(Q.nf j+2)+(Q.nf j+1)) = Q.mf j := by
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]; exact hc.m_ j hj
  have hD : Q.mem T j (m3wsOf Q.nf L ws j+(Q.nf j+2)*(Q.nf j+2)+(Q.nf j+1)+1) = Q.Df j := by
    rw [PbP.mem_out _ _ _ _ (Or.inr (by omega))]; exact hc.D_ j hj
  simp only [h2q3m3PbBody, smOk, Sm.ok, Sm.step_set', Sm.step_ld', Sm.step_call', m3EPass, slRok, slEv,
    List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hn', hL, hmm, hD, Int.toNat_natCast]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, ite_false,
    hn', hL, hmm, hD, Int.toNat_natCast]
  have hWd : m3ctxW L = 14+3*L := rfl
  have hscr : m3scr (Q.nf j) L = (Q.nf j+2)*(Q.nf j+2)+(4*(Q.nf j+L+4)+16) := by unfold m3scr; ring
  have hspc := hn.hspace
  have hsB := hn.hsB
  have h100 := hn.h100
  have hDS := hn.hDS j hj
  have lu := hc.live_u j hj
  have lm := hc.live_m j hj
  have hcodesum : (Q.count) ≤ Q.count := le_rfl
  and_intros
  all_goals first | trivial | omega | exact hd | exact Set.subset_union_left | exact hr lu.1 | exact hr lu.2 | exact hr lm.1 | exact hr lm.2 | (simp only [Int.natCast_nonneg]) | (rw [Nat.mul_comm]; exact hDS) | skip
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  · intro r1 hr1
    have hctx := m3pb_passctx hc j hj hF (hr.trans hr1)
    have hnB := hn.hw j hj
    have hpow : Q.nf j+1 < 5^(Q.nf j+1) := Nat.lt_pow_self (by omega)
    have hsq : Q.nf j*(Q.nf j+2)+(Q.nf j+2) ≤ (Q.nf j+2)*(Q.nf j+2) := by
      rw [show Q.nf j*(Q.nf j+2)+(Q.nf j+2) = (Q.nf j+1)*(Q.nf j+2) by ring]
      exact Nat.mul_le_mul_right (Q.nf j+2) (Nat.le_succ (Q.nf j+1))
    have hDp := hn.hDpos j hj
    have hsp := PbP.stride_pos Q j (fun f hf => hn.hDpos f (by omega))
    have hDm : Q.Df j ≤ Q.Df j*Q.stride j := Nat.le_mul_of_pos_right _ hsp
    have hcl := hc.dcode
    have hcnt : Q.count ≤ T := by
      have : Q.count ≤ Q.count*Q.F := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have e1 : m3wsOf Q.nf L ws j+(Q.nf j+2)*(Q.nf j+2)+Q.nf j ≤ lim.space := by omega
    have e2 : m3wsOf Q.nf L ws j+Q.nf j*(Q.nf j+2)+(Q.nf j+2) ≤ lim.space := by omega
    have e3 : T+Q.count ≤ lim.space := by omega
    have e4 : Q.bw+Q.count*Q.F ≤ lim.space := by omega
    have eh : ∀ r < Q.count, (Q.mem T j (T+r)).toNat ≤ Q.stride j := by
      intro r hr'
      simp only [PbP.mem]; rw [if_pos (by omega), show T+r-T = r by omega, Int.toNat_natCast]
      exact PbP.tv_le hc.T1 hn.hDpos hn.hval j (by omega) r hr'
    have ev : ∀ r < Q.count, m3val (Q.mem T j) Q.bw Q.F j (Q.nf j) (Q.mf j) r ≤ Q.Df j := by
      intro r hr'
      rw [PbP.val_mem Q T j r hF hr' hcl]; exact hn.hval j hj r hr'
    have enn : (Q.nf j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Q.nf j ≤ B)) hB
    have ecn : (Q.count : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : Q.count ≤ B)) hB
    have hpass := h2q3m3Pass_imeets (P := P) (lim := lim) (d := d+1) (B := B) pd hB hpp hpd hd1 hctx
      (hn := enn) (hsp1 := e1) (hsp2 := e2) (hsB := hsB) (hw := hnB) (hf := hF) (hspT := e3) (hspC := e4)
      (hold := eh) (hval := ev) (hDS := hn.hDS j hj) (hDB := by omega) (hcount := ecn)
    refine hpass.mono le_rfl ?_
    · rintro ret μ' r' ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, Set.union_subset (hr1.trans h3) h4⟩

theorem m3pb_bodycost {Q : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ} (j : ℕ) (s : SlSt)
    (hs : M3PbInv Q r0 us T ws L a j s) (hm' : ∀ z, s.μ z = Q.mem T j z)
    (hLm : Q.mem T j (us+j*m3ctxW L+2) = L) (hnm : Q.mem T j (us+j*m3ctxW L) = Q.nf j) :
    smCost (m3EPass pp) (h2q3m3PbBody pp) s ≤ Q.count*(150*Q.nf j+140)+300 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hr⟩ := hs
  simp only [h2q3m3PbBody, smCost, Sm.cost, Sm.step_set', Sm.step_ld', Sm.step_call', m3EPass, slEv, Expr.cost,
    List.map, Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, hm, hnm, hLm, Int.toNat_natCast,
    List.sum_cons, List.sum_nil]
  simp only [Nat.reduceEqDiff, reduceIte, List.getD_cons_succ, List.getD_cons_zero, ite_true, ite_false]
  omega

theorem m3pb_for_iends (hB : (B : ℤ) ≤ lim.word) {Q : PbP} {r0 : Set ℤ} {us T ws L N a : ℕ}
    (hc : M3PbCtx Q r0 us T ws L N) (hn : M3PbNum Q B L ws N lim.space) (hd1 : d+1 < lim.depth)
    (hpp : P[pp]? = some (h2q3m3Pass pd)) (hpd : P[pd]? = some h2q3m3Dec) (hd : d < lim.depth)
    (hNa : N = Q.F*a) (ha : a ≤ 1) (s0 : SlSt) (h0 : s0.ρ 0 = us) (h1 : s0.ρ 1 = Q.F) (h2 : s0.ρ 2 = Q.bw)
    (h3 : s0.ρ 3 = T) (h4 : s0.ρ 4 = Q.count) (h5 : s0.ρ 5 = ws) (h6 : s0.ρ 6 = a)
    (hm : s0.μ = Q.mem T 0) (hr : r0 ⊆ s0.r) (r1 : Set ℤ) (hr1 : (smRun (m3EPass pp) [.set 8 (k 1)] s0).r ⊆ r1)
    (hNB : N ≤ B) :
    IEnds lim P d (Stmt.for 7 (v 1 *' v 6) (smStmt (h2q3m3PbBody pp)))
      (smRun (m3EPass pp) [.set 8 (k 1)] s0).σ r1
      (∑ j ∈ Finset.range N, ((v 1 *' v 6).cost+smCost (m3EPass pp) (h2q3m3PbBody pp)
          (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) j)+7)+
        (v 1 *' v 6).cost+5)
      fun σ' r' => σ' = (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) N).σ ∧
        (smIter (m3EPass pp) (h2q3m3PbBody pp) 7 (smRun (m3EPass pp) [.set 8 (k 1)] s0) N).r ⊆ r' := by
  have hit := m3pb_iter (pp := pp) hc hn.hN (s0 := s0) h0 h1 h2 h3 h4 h5 h6 hm hr
  refine smFor_iends (m3EPass pp) hB 7 (v 1 *' v 6) N (h2q3m3PbBody pp) _ r1 hr1 ?_ ?_ ?_ ?_
  · intro x hx; simp only [h2q3m3PbBody, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Sm.dest]
  · intro j hj
    obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, gm, gr⟩ := hit j hj
    simp only [slRok, slEv, g1, g6]
    have : Q.F*a ≤ B := by rw [← hNa]; exact hNB
    exact ⟨⟨trivial, trivial, this⟩, by omega⟩
  · intro j hj
    exact m3pb_bodyok pp pd hB hc hn hd1 hpp hpd hd j hj _ (hit j hj.le)
  · exact le_trans (by exact_mod_cast hNB) hB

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
| part | size | notes |
|---|---|---|
| `h2Q3M_m1_glob` | S | header, `nTab` from the partition rows (`H2MGeomAt`), the other tables of the record |
| `h2Q3M_m2_bases` | M | bank rows in rank order (`H2ADictNat`), restricted to the unit sites (`partTab`) |
| `h2Q3M_m3_bidx` | M | binomial ranking among the profile words |
| `h2Q3M_m4_keyTab` | L | sampled words from `H2Q3MSmpAt`; enumerate keys below each |
| `h2Q3M_m5_umap` | M | `rawKey`, `KeyFits` via the slot table and the canonical counts |
| `h2Q3M_m6_agg` | S | |
| `h2Q3M_m7_kpass` | M | mixed-radix strides |
| `h2Q3M_m8_kron` | M | sort by ratio (cross-multiplied), `h2Q3_sorted_prefix_sum_le` |
| `h2Q3M_m9_copy` | M | |
| `h2Q3M_m10_run` | L | value lemma + `H2Q3ODescOK`; early returns |
| `h2Q3M_m11_driver` | M | odometer as in the samples driver; frames |
| `h2Q3M_value` | L | math: Kronecker sums are the owner sums (profile from `SmpGood`) |
| `h2Q3M_cost` | M | math: regular-set cost (`ng ≤ Σ keys` by `h2Q3Owner_keys_pos`, `cols ≥ 1` from the pack) |
| `h2Q3M_caps` | M | math: every-input caps (`H2MGeoCap`, `n_f ≤ sites`, bank values) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (M1, S) -/
def h2Q3M_m1_glob.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.glob) (fun _ _ => True) (H2Q3MGlobSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M2, M) -/
def h2Q3M_m2_bases.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.bases) (fun _ _ => True)
      (H2Q3MBasesSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M3, M) -/
def h2Q3M_m3_bidx.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.bidx) (fun _ _ => True) (H2Q3MBidxSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M4, L) -/
def h2Q3M_m4_keyTab.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.keyTab) (fun _ _ => True) (H2Q3MKeyTabSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M5, M) -/
def h2Q3M_m5_umap.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.umap) (fun _ _ => True) (H2Q3MUmapSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M6, S) -/
def h2Q3M_m6_agg.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.agg) (fun _ _ => True) (H2Q3MAggSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M7, M) -/
def h2Q3M_m7_kpass.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.kpass) (fun _ _ => True) (H2Q3MKpassSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M8, M) -/
def h2Q3M_m8_kron.stmt (c7 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.kron) (fun A P => H2Q3MKpassSpec c7 A P)
      (H2Q3MKronSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M9, M) -/
def h2Q3M_m9_copy.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.copy) (fun _ _ => True) (H2Q3MCopySpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M10, L) -/
def h2Q3M_m10_run.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c2 c3 c4 c5 c6 c8 c9 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.run)
      (fun A P => H2Q3MBasesSpec C Q Nb M ε ps c2 A P ∧ H2Q3MBidxSpec c3 A P ∧
        H2Q3MKeyTabSpec c4 A P ∧ H2Q3MUmapSpec c5 A P ∧ H2Q3MAggSpec c6 A P ∧
        H2Q3MKronSpec c8 A P ∧ H2Q3MCopySpec c9 A P)
      (H2Q3MRunSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M11, M) -/
def h2Q3M_m11_driver.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c1 c7a c10 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3MPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3MGlobSpec C Q Nb M ε ps c1 A P ∧ H2Q3SClassSpec C c7a A.toS P ∧
        H2Q3MRunSpec C Q Nb M ε ps c10 A P)
      (H2Q3MDriverSpec C Q Nb M ε ps c))) :
    Prop := True

/-! ## Math parts -/

open Classical in
set_option linter.unusedVariables false in
/-- (L) **The value lemma.** For a valid class with shaped samples, the sum of a bank column over
the bases whose raw keys (at the prefixes `p`) are `κ`, all fitting a sampled word, is the
Kronecker sum of the padded input at the slots of `κ`. (Bases with these keys have the class
profile, so the padding loses nothing; `h2Q3MMats` is `0/1`.) -/
def h2Q3M_value.stmt (C : MixCert) (Nb : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (hS : H2Q3OSmpGood C Nb G sel smp) (τ : Fin T) (c : (G.fam τ).Cls)
    (hv : (G.fam τ).ValidCls D.anchor c)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre)
    (κ : ∀ f, Mix.UnitAct.RawKey ((G.fam τ).U f))
    (hκ : ∀ f, ∃ ω ∈ smp τ c f (p f), ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
      ((G.fam τ).clsρ c f) (p f) ω (κ f))
    (val : D.Base → ℤ) (_ :
    (∑ β ∈ Finset.univ.filter (fun β => ∀ f,
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f) = κ f), val β) =
      h2Q3MKr (h2Q3MDin (G.fam τ) c) (h2Q3MMats (G.fam τ) (selPolicy C (sel τ)) (smp τ) c)
        Finset.univ
        (fun i => ∑ β ∈ Finset.univ.filter (fun β =>
          h2Q3MBIdx (G.fam τ) c (G.bw τ β) = (h2Q3MRad (h2Q3MDin (G.fam τ) c) i : ℤ)), val β)
        (fun f => (h2Q3MSlots ((G.fam τ).U f) ((G.fam τ).uact (selPolicy C (sel τ)) c f)
          ((G.fam τ).clsρ c f) (smp τ c f)).idxOf ((p f).val, h2Q3WordCode (κ f).1))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **The regular-set cost.** Above the threshold, the fill work is within the marg budget:
`(L+2)^3 ≤ |sizes|^3` (`UnitMatches`), `ng ≤ groups ≤ Σ keys` (`h2Q3Owner_keys_pos`, `gs`
injective), `cols ≥ 1` (pack), `T·NC ≤ n+sites+1` (`H2MGeoCap`), and
the samples cost `h2Q3S_cost` for the term `h2Q3SmpWork` of the fill work (G3; it needs `hε`,
`hε1`, `hFε`), and `H2Q3OMargCost` for `h2Q3MargWork` (with `PolGood`, `SmpGood` and `H2ADictedAt'` on the
regular set). It must also absorb the extra `(sites+1)` factor of `bases` (`H2Q3MBasesSpec`'s cost
is `(count+1)(sites+1)²`): a log factor paid by the slack. -/
def h2Q3M_cost.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hε : 0 < ε) (hε1 : ε ≤ 1/10^11) (hFε : h2Q3MargConst C ≤ ε*Q.F) (_ :
    ∃ K₁ N₁ : ℕ, ∀ KM N₀ : ℕ, H2Q3OMargCost C Q.Cp Q.Cs M Q.F Q.Nh ε KM N₀ →
    Q.U = M.U → Q.η = ε/4 →
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (o : H2Q3MObj C x hp), o.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular (max N₁ (max Q.N (max Nb (max M.N N₀)))) (foldedScratchOracleTask.pars x) →
      h2Q3MFillWork C o.G o.sel o.smp o.O o.L o.ng o.NC ≤
        K₁*(KM+1)*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) **The every-input caps**: work, cells and the word needs of the driver are
`polyBound s k pars`, and the operand volume is `polyBound h2Q3VolK h2Q3VolK [n]`. -/
def h2Q3M_caps.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ s k : ℕ,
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
          polyBound s k (foldedScratchOracleTask.pars x)) ∧
      (∑ s', o.O.keys (o.gs s')*o.D.cols) ≤ polyBound h2Q3VolK h2Q3VolK [x.n]) :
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
# H2 / Q3, marg `umap` (M5) and `keyTab` (M4): step rules for the leaf procedures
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

theorem h2q3m5_seqSet {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = { σ with loc := Function.update σ.loc x (e.val σ) } ∧
    r' = r) hs hr le_rfl ⟨rfl, rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem h2q3m5_seqStore {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) } ∧
    r' = insert (a.val σ) r) ha he hA hra hre le_rfl ⟨rfl, rfl⟩)
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem h2q3m5_lastSet {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} (hs : e.Safe lim σ) (hr : OracleNativeExpressionReads σ r e)
    (hT : e.cost+1 ≤ T)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.set hs hr hT h

theorem h2q3m5_lastStore {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {Q : State → Set ℤ → Prop} (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hra : OracleNativeExpressionReads σ r a) (hre : OracleNativeExpressionReads σ r e)
    (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (insert (a.val σ) r)) :
    IEnds lim P d (.store a e) σ r T Q :=
  IEnds.store ha he hA hra hre hT h


/-- The side conditions of a step, from the register facts in `[...]`. -/
macro "m5s" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, $ts,*] <;> (try (constructorm* _ ∧ _)) <;> first | omega | linarith))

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
# H2 / Q3, digit library: base-`b` digit arithmetic and the letters of a word
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem h2q3m5_sum_lt (b n : ℕ) (hb : 1 < b) (D : ℕ → ℕ) (hD : ∀ k < n, D k < b) :
    ∑ k ∈ Finset.range n, D k * b^k < b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun k hk => hD k (by omega))
    have h2 : D n + 1 ≤ b := hD n (by omega)
    have : (D n + 1) * b^n ≤ b * b^n := Nat.mul_le_mul_right _ h2
    rw [pow_succ]; nlinarith

theorem h2q3m5_sum_digit (b n : ℕ) (hb : 1 < b) (D : ℕ → ℕ) (hD : ∀ k < n, D k < b) :
    ∀ i < n, (∑ k ∈ Finset.range n, D k * b^k) / b^i % b = D i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [Finset.sum_range_succ]
    have hS := h2q3m5_sum_lt b n hb D (fun k hk => hD k (by omega))
    have hbp : 0 < b^n := by positivity
    by_cases hin : i = n
    · subst hin
      rw [Nat.add_mul_div_right _ _ hbp, Nat.div_eq_of_lt hS, zero_add]
      exact Nat.mod_eq_of_lt (hD i (by omega))
    · have hi' : i < n := by omega
      have hpow : b^n = b^i * b^(n-i) := by rw [← pow_add]; congr 1; omega
      have hbi : 0 < b^i := by positivity
      have e : (∑ k ∈ Finset.range n, D k * b^k + D n * b^n) / b^i =
          (∑ k ∈ Finset.range n, D k * b^k) / b^i + D n * b^(n-i) := by
        rw [show D n * b^n = (D n * b^(n-i)) * b^i by rw [hpow]; ring, Nat.add_mul_div_right _ _ hbi]
      rw [e]
      have hn1 : b^(n-i) = b * b^(n-i-1) := by rw [← pow_succ']; congr 1; omega
      rw [hn1, ← mul_assoc, mul_comm (D n) b, mul_assoc, Nat.add_mul_mod_self_left]
      exact ih (fun k hk => hD k (by omega)) i hi'

def h2q3m5Pi (t : ℕ) : ℕ := if t = 2 then 3 else if t = 3 then 2 else t

theorem h2q3m5_code_cons {n : ℕ} (l : Ltr) (w : Word n) :
    h2Q3WordCode (Fin.cons l w : Word (n+1)) = h2QLetter l + 5 * h2Q3WordCode w := by
  unfold h2Q3WordCode
  rw [Fin.sum_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ, pow_succ, Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc]

theorem h2q3m5_len_allWords : ∀ n, (allWords n).length = 5^n
  | 0 => by simp [allWords]
  | n+1 => by
    simp only [allWords, List.length_flatMap, List.length_map, h2q3m5_len_allWords n, ltrs]
    simp [pow_succ]; ring

theorem h2q3m5_letter_ltrs (t : ℕ) (ht : t < 5) : h2QLetter (ltrs[t]'(by simp [ltrs]; omega)) = h2q3m5Pi t := by
  interval_cases t <;> simp [ltrs, h2QLetter, h2q3m5Pi]

theorem h2q3m5_flatMap_get {α β : Type} (g : α → List β) (m : ℕ) (hg : ∀ a, (g a).length = m) :
    ∀ (ls : List α) (t r : ℕ) (ht : t < ls.length) (hr : r < m)
      (h : t*m+r < (ls.flatMap g).length), (ls.flatMap g)[t*m+r]'h = (g (ls[t]'ht))[r]'(by rw [hg]; exact hr)
  | [], t, r, ht, hr, h => by simp at ht
  | a::ls, 0, r, ht, hr, h => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by rw [hg]; exact hr)]
  | a::ls, t+1, r, ht, hr, h => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have : (g a).length ≤ (t+1)*m+r := by rw [hg]; nlinarith
    rw [List.getElem_append_right this]
    have e : (t+1)*m+r-(g a).length = t*m+r := by rw [hg]; ring_nf; omega
    simp only [e]
    exact h2q3m5_flatMap_get g m hg ls t r (by simpa using ht) hr _

theorem h2q3m5_allWords_get (n t r : ℕ) (ht : t < 5) (hr : r < 5^n)
    (h : t*5^n+r < (allWords (n+1)).length) :
    (allWords (n+1))[t*5^n+r]'h =
      (Fin.cons (ltrs[t]'(by simp [ltrs]; omega)) ((allWords n)[r]'(by rw [h2q3m5_len_allWords]; exact hr)) : Word (n+1)) := by
  have key := h2q3m5_flatMap_get (fun l => (allWords n).map fun w => (Fin.cons l w : Word (n+1))) (5^n)
    (fun a => by simp [h2q3m5_len_allWords]) ltrs t r (by simp [ltrs]; omega) hr h
  exact key.trans (by simp)

theorem h2q3m5_div_mod_shift (t r' n m : ℕ) (hm : m < n) :
    (t*5^n + r') / 5^m % 5 = r' / 5^m % 5 := by
  have hp : 0 < 5^m := by positivity
  have e : t*5^n = (t*5^(n-m-1)*5) * 5^m := by
    rw [show 5^n = 5^(n-m-1)*5*5^m by rw [← pow_succ, ← pow_add]; congr 1; omega]; ring
  rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_right]

theorem h2q3m5_rank_code : ∀ n r (hr : r < 5^n) (h : r < (allWords n).length),
    h2Q3WordCode ((allWords n)[r]'h) = ∑ i ∈ Finset.range n, h2q3m5Pi (r / 5^(n-1-i) % 5) * 5^i
  | 0, r, hr, h => by
    have : r = 0 := by simpa using hr
    subst this
    simp [allWords, h2Q3WordCode]
  | n+1, r, hr, h => by
    have hp : 0 < 5^n := by positivity
    have ht : r / 5^n < 5 := by
      rw [Nat.div_lt_iff_lt_mul hp]; rw [pow_succ] at hr; linarith
    have hr' : r % 5^n < 5^n := Nat.mod_lt _ hp
    have hre : r = (r / 5^n)*5^n + r % 5^n := by
      have := Nat.div_add_mod r (5^n); linarith
    have hg := h2q3m5_allWords_get n (r / 5^n) (r % 5^n) ht hr' (by rw [← hre]; exact h)
    have hgr : (allWords (n+1))[r]'h = (allWords (n+1))[(r / 5^n)*5^n + r % 5^n]'(by rw [← hre]; exact h) := by
      congr 1
    rw [hgr, hg, h2q3m5_code_cons, h2q3m5_letter_ltrs _ ht,
      h2q3m5_rank_code n (r % 5^n) hr' (by rw [h2q3m5_len_allWords]; exact hr')]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, pow_zero, mul_one, Finset.mul_sum, Nat.sub_zero]
    have e0 : r / 5^n % 5 = r / 5^n := Nat.mod_eq_of_lt ht
    rw [e0, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have e1 : n-(i+1) = n-1-i := by omega
    rw [e1, pow_succ]
    have := h2q3m5_div_mod_shift (r / 5^n) (r % 5^n) n (n-1-i) (by omega)
    rw [← hre] at this
    rw [this]; ring

/-- The letter of position `k` (`0` past the end). -/
def h2q3m5Ltr {n : ℕ} (w : Word n) (k : ℕ) : ℕ := if h : k < n then h2QLetter (w ⟨k, h⟩) else 0

theorem h2q3m5_letter_lt (l : Ltr) : h2QLetter l < 5 := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m5_letter_zero (l : Ltr) : h2QLetter l = 0 ↔ l = none := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> simp [h2QLetter]

theorem h2q3m5_letter_inj {l l' : Ltr} (h : h2QLetter l = h2QLetter l') : l = l' := by
  rcases l with _ | ⟨_ | _, _ | _⟩ <;> rcases l' with _ | ⟨_ | _, _ | _⟩ <;> simp_all [h2QLetter]

theorem h2q3m5_code_eq {n : ℕ} (w : Word n) :
    h2Q3WordCode w = ∑ k ∈ Finset.range n, h2q3m5Ltr w k * 5^k := by
  unfold h2Q3WordCode
  rw [← Fin.sum_univ_eq_sum_range (fun k => h2q3m5Ltr w k * 5^k) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [h2q3m5Ltr, k.2]

theorem h2q3m5_ltr_lt {n : ℕ} (w : Word n) (k : ℕ) : h2q3m5Ltr w k < 5 := by
  unfold h2q3m5Ltr; split_ifs
  · exact h2q3m5_letter_lt _
  · omega

theorem h2q3m5_code_lt {n : ℕ} (w : Word n) : h2Q3WordCode w < 5^n := by
  rw [h2q3m5_code_eq]; exact h2q3m5_sum_lt 5 n (by norm_num) _ (fun k _ => h2q3m5_ltr_lt w k)

theorem h2q3m5_code_digit {n : ℕ} (w : Word n) (k : ℕ) (hk : k < n) :
    h2Q3WordCode w / 5^k % 5 = h2q3m5Ltr w k := by
  rw [h2q3m5_code_eq]
  exact h2q3m5_sum_digit 5 n (by norm_num) _ (fun k _ => h2q3m5_ltr_lt w k) k hk

theorem h2q3m5_code_inj {n : ℕ} {w w' : Word n} (h : h2Q3WordCode w = h2Q3WordCode w') : w = w' := by
  funext k
  have := h2q3m5_code_digit w k k.2
  rw [h, h2q3m5_code_digit w' k k.2] at this
  simp only [h2q3m5Ltr, k.2, dif_pos] at this
  exact h2q3m5_letter_inj this.symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: injectivity of the codes
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nmr_digits_inj (b n : ℕ) (hb : 1 < b) (a a' : Fin n → ℕ) (ha : ∀ k, a k < b)
    (ha' : ∀ k, a' k < b) (h : ∑ k, a k*b^k.val = ∑ k, a' k*b^k.val) : a = a' := by
  let D : ℕ → ℕ := fun k => if hk : k < n then a ⟨k, hk⟩ else 0
  let D' : ℕ → ℕ := fun k => if hk : k < n then a' ⟨k, hk⟩ else 0
  have e1 : ∑ k, a k*b^k.val = ∑ k ∈ Finset.range n, D k*b^k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => D k*b^k) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [D, k.2]
  have e2 : ∑ k, a' k*b^k.val = ∑ k ∈ Finset.range n, D' k*b^k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => D' k*b^k) n]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [D', k.2]
  have hD : ∀ k < n, D k < b := fun k hk => by simp only [D, hk, dite_true]; exact ha _
  have hD' : ∀ k < n, D' k < b := fun k hk => by simp only [D', hk, dite_true]; exact ha' _
  funext k
  have h1 := h2q3m5_sum_digit b n hb D hD k k.2
  have h2 := h2q3m5_sum_digit b n hb D' hD' k k.2
  rw [← e1, h, e2] at h1
  have := h1.symm.trans h2
  simpa [D, D', k.2] using this

theorem h2q3nmr_cls_inj {F : ℕ} (fam : UnitFam F) (c c' : fam.Cls)
    (h : h2Q3ClsCode fam c = h2Q3ClsCode fam c') : c = c' := by
  rcases Nat.eq_zero_or_pos fam.nmax with h0 | h0
  · funext f d
    apply Fin.ext
    have h1 := (c f d).2
    have h2 := (c' f d).2
    omega
  have hb : 1 < fam.nmax+1 := by omega
  have hsum : ∀ v : Fin F → Fin (fam.L+1) → Fin (fam.nmax+1),
      ∑ f : Fin F, ∑ d : Fin (fam.L+1), (v f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val) =
      ∑ k : Fin (F*(fam.L+1)), (v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2).val*
        (fam.nmax+1)^k.val := by
    intro v
    rw [← Fintype.sum_prod_type' (f := fun f d => (v f d).val*(fam.nmax+1)^(f.val*(fam.L+1)+d.val))]
    refine Fintype.sum_equiv finProdFinEquiv _ _ (fun p => ?_)
    simp only [Equiv.symm_apply_apply, finProdFinEquiv_apply_val]
    congr 2; ring
  unfold h2Q3ClsCode at h
  rw [hsum c, hsum c'] at h
  have := h2q3nmr_digits_inj (fam.nmax+1) _ hb _ _ (fun k => (c _ _).2) (fun k => (c' _ _).2) h
  funext f d
  apply Fin.ext
  have h2 := congrFun this (finProdFinEquiv (f, d))
  simpa using h2

theorem h2q3nmr_rawkey_inj (U : UnitSpec) (κ κ' : UnitAct.RawKey U)
    (h : h2Q3RawKeyWords U κ = h2Q3RawKeyWords U κ') : κ = κ' := by
  unfold h2Q3RawKeyWords at h
  simp only [List.cons.injEq, and_true, Nat.cast_inj] at h
  obtain ⟨h1, h2⟩ := h
  refine Prod.ext (h2q3m5_code_inj (by exact_mod_cast h1)) ?_
  rcases Nat.eq_zero_or_pos U.n with h0 | h0
  · funext d
    apply Fin.ext
    have h1 := (κ.2 d).2
    have h2 := (κ'.2 d).2
    omega
  have := h2q3nmr_digits_inj (U.n+1) (U.L+1) (by omega) (fun d => (κ.2 d).val)
    (fun d => (κ'.2 d).val) (fun d => (κ.2 d).2) (fun d => (κ'.2 d).2) (by exact_mod_cast h2)
  funext d
  exact Fin.ext (congrFun this d)

theorem h2q3nmr_flat_inj (F : ℕ) (pv ωv pv' ωv' : Fin F → ℤ)
    (h : (List.finRange F).flatMap (fun f => [pv f, ωv f]) =
      (List.finRange F).flatMap (fun f => [pv' f, ωv' f])) : pv = pv' ∧ ωv = ωv' := by
  induction F with
  | zero => exact ⟨funext fun f => f.elim0, funext fun f => f.elim0⟩
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map] at h
    simp only [List.cons_append, List.nil_append, List.cons.injEq, Function.comp_def] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨e1, e2⟩ := ih (fun f => pv f.succ) (fun f => ωv f.succ) (fun f => pv' f.succ)
      (fun f => ωv' f.succ) h3
    refine ⟨funext fun f => ?_, funext fun f => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) f
      · exact h1
      · exact congrFun e1 i
    · refine Fin.cases ?_ (fun i => ?_) f
      · exact h2
      · exact congrFun e2 i

theorem h2q3nmr_desc_inj {F : ℕ} {t t' τ τ' code code' : ℕ} {pv ωv pv' ωv' : Fin F → ℤ}
    (h : h2Q3NDescW F t τ code pv ωv = h2Q3NDescW F t' τ' code' pv' ωv') :
    t = t' ∧ τ = τ' ∧ code = code' ∧ pv = pv' ∧ ωv = ωv' := by
  unfold h2Q3NDescW at h
  simp only [List.cons_append, List.cons.injEq, Nat.cast_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨e1, e2⟩ := h2q3nmr_flat_inj F _ _ _ _ h4
  exact ⟨h3.symm ▸ rfl, h1, h2, e1, e2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: the groups of the owner system
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nmr_pi_route {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type} {Bi : ι → Type}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (X : MixSys (∀ i, Qi i) (∀ i, Bi i)) (hX : X = MixSys.pi S)
    (e : X.G = ∀ i, (S i).G) (u : ∀ i, (S i).G) (q : ∀ i, Qi i) :
    (cast e.symm u : X.G) ∈ X.route q ↔ ∀ i, u i ∈ (S i).route (q i) := by
  subst hX
  exact Fintype.mem_piFinset

theorem h2q3nmr_pi_copied {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type} {Bi : ι → Type}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (X : MixSys (∀ i, Qi i) (∀ i, Bi i)) (hX : X = MixSys.pi S)
    (e : X.G = ∀ i, (S i).G) (u : ∀ i, (S i).G) (b : ∀ i, Bi i) :
    X.copied (cast e.symm u) b ↔ ∀ i, (S i).copied (u i) (b i) := by
  subst hX
  exact Iff.rfl

open Classical in
theorem h2q3nmr_unit_route {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample)
    (q : Word U.n) (u : A.Grp S) :
    u ∈ (A.unitSys ρ S).route q ↔ ∃ (p : A.Pre) (ω : Word U.n) (hω : ω ∈ (S p).toFinset),
      u = some ⟨p, ⟨ω, hω⟩⟩ ∧ A.prefixIdx q = some p ∧ A.RouteOK ρ p q ω := by
  dsimp only [UnitAct.unitSys]
  rcases hq : A.prefixIdx q with _ | p
  · simp only [hq]
    refine ⟨fun h => absurd h (Finset.notMem_empty _), ?_⟩
    rintro ⟨p, ω, hω, -, h, -⟩
    cases h
  · simp only [hq]
    refine Finset.mem_image.trans ?_
    constructor
    · rintro ⟨⟨ω, hω⟩, hr, rfl⟩
      exact ⟨p, ω, hω, rfl, rfl, (by simpa using hr)⟩
    · rintro ⟨p', ω, hω, rfl, hp', hr⟩
      have : p = p' := Option.some.inj hp'
      subst this
      exact ⟨⟨ω, hω⟩, (by simpa using hr), rfl⟩

section Grp

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
  (hreq : ∀ z, D.request z < D.tags)

/-- The local group type of unit `f` in class `c` of partition `τ`. -/
abbrev h2q3nmrUG (τ : Fin T) (c : (G.fam τ).Cls) (f : Fin F) : Type :=
  ((G.fam τ).uact (selPolicy C (sel τ)) c f).Grp (smp τ c f)

/-- The unit system of unit `f` in class `c` of partition `τ`. -/
abbrev h2q3nmrUS (τ : Fin T) (c : (G.fam τ).Cls) (f : Fin F) :=
  ((G.fam τ).uact (selPolicy C (sel τ)) c f).unitSys ((G.fam τ).clsρ c f) (smp τ c f)

/-- The class system of a valid class is the product of the unit systems. -/
theorem h2q3nmr_cls_eq (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c) :
    (G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c =
      MixSys.pi (Qi := fun f => Word ((G.fam τ).U f).n) (Bi := fun f => Word ((G.fam τ).U f).n)
        (fun f => h2q3nmrUS C G sel smp τ c f) := by
  unfold UnitFam.classSys
  rw [if_pos hv]

/-- The group of a valid class from its unit groups. -/
def h2q3nmrTo (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (u : ∀ f, h2q3nmrUG C G sel smp τ c f) :
    ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).G :=
  cast (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv)).symm u

/-- The unit groups of a group of a valid class. -/
def h2q3nmrOf (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (g : ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).G) :
    ∀ f, h2q3nmrUG C G sel smp τ c f :=
  cast (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv)) g

theorem h2q3nmr_of_to (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (u : ∀ f, h2q3nmrUG C G sel smp τ c f) :
    h2q3nmrOf C G sel smp τ c hv (h2q3nmrTo C G sel smp τ c hv u) = u := by
  unfold h2q3nmrOf h2q3nmrTo
  exact cast_cast _ _ _ |>.trans (cast_eq _ _)

/-- The group of the owner system. -/
def h2q3nmrMk (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (u : ∀ f, h2q3nmrUG C G sel smp τ c f) (t : Fin D.tags) :
    (ownerSys C G sel smp hreq).G :=
  (⟨τ, ⟨c, h2q3nmrTo C G sel smp τ c hv u⟩⟩, t)

theorem h2q3nmr_to_of (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (g : ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).G) :
    h2q3nmrTo C G sel smp τ c hv (h2q3nmrOf C G sel smp τ c hv g) = g := by
  unfold h2q3nmrOf h2q3nmrTo
  exact cast_cast _ _ _ |>.trans (cast_eq _ _)

/-- The prefix word of a unit group (`-1` for the junk group). -/
def h2q3nmrPv {U : UnitSpec} {A : UnitAct U} {S : A.Sample} : A.Grp S → ℤ
  | none => -1
  | some ⟨p, _⟩ => (p.val : ℤ)

/-- The sample word code of a unit group (`-1` for the junk group). -/
def h2q3nmrWv {U : UnitSpec} {A : UnitAct U} {S : A.Sample} : A.Grp S → ℤ
  | none => -1
  | some ⟨_, ω⟩ => (h2Q3WordCode ω.1 : ℤ)

theorem h2q3nmr_unit_inj {U : UnitSpec} {A : UnitAct U} {S : A.Sample} (u u' : A.Grp S)
    (h1 : u ≠ none) (h2 : u' ≠ none) (hp : h2q3nmrPv u = h2q3nmrPv u')
    (hw : h2q3nmrWv u = h2q3nmrWv u') : u = u' := by
  rcases u with _ | ⟨p, ω⟩
  · exact (h1 rfl).elim
  rcases u' with _ | ⟨p', ω'⟩
  · exact (h2 rfl).elim
  simp only [h2q3nmrPv, h2q3nmrWv, Nat.cast_inj, Int.natCast_inj] at hp hw
  have hpp : p = p' := Fin.ext hp
  subst hpp
  have := h2q3m5_code_inj hw
  have : ω = ω' := Subtype.ext this
  subst this
  rfl

theorem h2q3nmr_mk_inj (τ τ' : Fin T) (c : (G.fam τ).Cls) (c' : (G.fam τ').Cls)
    (hv : (G.fam τ).ValidCls D.anchor c) (hv' : (G.fam τ').ValidCls D.anchor c')
    (u : ∀ f, h2q3nmrUG C G sel smp τ c f) (u' : ∀ f, h2q3nmrUG C G sel smp τ' c' f)
    (t t' : Fin D.tags) (hu : ∀ f, u f ≠ none) (hu' : ∀ f, u' f ≠ none)
    (h : h2Q3NDescW F t.val τ.val (h2Q3ClsCode _ c) (fun f => h2q3nmrPv (u f))
      (fun f => h2q3nmrWv (u f)) =
      h2Q3NDescW F t'.val τ'.val (h2Q3ClsCode _ c') (fun f => h2q3nmrPv (u' f))
      (fun f => h2q3nmrWv (u' f))) :
    h2q3nmrMk C G sel smp hreq τ c hv u t = h2q3nmrMk C G sel smp hreq τ' c' hv' u' t' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := h2q3nmr_desc_inj h
  have et : t = t' := Fin.ext e1
  have eτ : τ = τ' := Fin.ext e2
  subst et eτ
  have ec : c = c' := h2q3nmr_cls_inj _ _ _ e3
  subst ec
  have eu : u = u' := funext fun f =>
    h2q3nmr_unit_inj _ _ (hu f) (hu' f) (congrFun e4 f) (congrFun e5 f)
  subst eu
  rfl

theorem h2q3nmr_route_mk (z : Fin (x.len*runs x hp)) (τ : Fin T) (c : (G.fam τ).Cls)
    (hv : (G.fam τ).ValidCls D.anchor c) (u : ∀ f, h2q3nmrUG C G sel smp τ c f) (t : Fin D.tags) :
    h2q3nmrMk C G sel smp hreq τ c hv u t ∈ (ownerSys C G sel smp hreq).route z ↔
      G.pick (D.query z) = τ ∧ t.val = D.request z ∧ ∀ f, ∃ (p : ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre)
        (ω : Word ((G.fam τ).U f).n) (hω : ω ∈ (smp τ c f p).toFinset),
        u f = some ⟨p, ⟨ω, hω⟩⟩ ∧
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).prefixIdx (G.qword τ (D.query z) f) = some p ∧
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).RouteOK ((G.fam τ).clsρ c f) p
          (G.qword τ (D.query z) f) ω := by
  have h1 : h2q3nmrMk C G sel smp hreq τ c hv u t ∈ (ownerSys C G sel smp hreq).route z ↔
      (⟨τ, ⟨c, h2q3nmrTo C G sel smp τ c hv u⟩⟩ : Σ τ, (partSys C G sel smp τ).G) ∈
        (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).route z ∧
      t = ⟨D.request z, hreq z⟩ := by
    exact (Finset.mem_product (s := (Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).route z) (t := {(⟨D.request z, hreq z⟩ : Fin D.tags)})
      (p := (⟨τ, ⟨c, h2q3nmrTo C G sel smp τ c hv u⟩⟩, t))).trans
      (and_congr Iff.rfl Finset.mem_singleton)
  rw [h1]
  have h2 : (⟨τ, ⟨c, h2q3nmrTo C G sel smp τ c hv u⟩⟩ : Σ τ, (partSys C G sel smp τ).G) ∈
      (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).route z ↔
      G.pick (D.query z) = τ ∧ ∀ f, u f ∈ (h2q3nmrUS C G sel smp τ c f).route (G.qword τ (D.query z) f) := by
    have e1 : (⟨τ, ⟨c, h2q3nmrTo C G sel smp τ c hv u⟩⟩ : Σ τ, (partSys C G sel smp τ).G) ∈
        (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).route z ↔
        (⟨c, h2q3nmrTo C G sel smp τ c hv u⟩ : (partSys C G sel smp τ).G) ∈
          (partSys C G sel smp τ).route z :=
      Finset.mem_sigma.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [e1]
    by_cases hP : G.pick (D.query z) = τ
    · have e2 : (⟨c, h2q3nmrTo C G sel smp τ c hv u⟩ : (partSys C G sel smp τ).G) ∈
          (partSys C G sel smp τ).route z ↔
          h2q3nmrTo C G sel smp τ c hv u ∈ ((G.fam τ).classSys D.anchor
            (selPolicy C (sel τ)) (smp τ) c).route (G.qword τ (D.query z)) := by
        simp only [partSys, MixSys.restrict, MixSys.comap, if_pos hP]
        exact Finset.mem_sigma.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
      rw [e2]
      unfold h2q3nmrTo
      refine (h2q3nmr_pi_route (fun f => h2q3nmrUS C G sel smp τ c f) _
        (h2q3nmr_cls_eq C G sel smp τ c hv) (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv))
        u (G.qword τ (D.query z))).trans ?_
      exact ⟨fun h => ⟨hP, h⟩, fun h => h.2⟩
    · have e2 : (partSys C G sel smp τ).route z = ∅ := by
        simp only [partSys, MixSys.restrict, MixSys.comap, if_neg hP]
        rfl
      rw [e2]
      exact ⟨fun h => absurd h (Finset.notMem_empty _), fun h => absurd h.1 hP⟩
  rw [h2]
  have h3 : t = (⟨D.request z, hreq z⟩ : Fin D.tags) ↔ t.val = D.request z :=
    ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  rw [h3]
  constructor
  · rintro ⟨⟨hP, hu⟩, ht⟩
    exact ⟨hP, ht, fun f => (h2q3nmr_unit_route _ _ _ _ _).1 (hu f)⟩
  · rintro ⟨hP, ht, hu⟩
    exact ⟨⟨hP, fun f => (h2q3nmr_unit_route _ _ _ _ _).2 (hu f)⟩, ht⟩

theorem h2q3nmr_route_gen (z : Fin (x.len*runs x hp)) (τ : Fin T) (c : (G.fam τ).Cls)
    (g : ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).G) (t : Fin D.tags) :
    (((⟨τ, ⟨c, g⟩⟩ : Σ τ, (partSys C G sel smp τ).G), t) : (ownerSys C G sel smp hreq).G) ∈
        (ownerSys C G sel smp hreq).route z ↔
      G.pick (D.query z) = τ ∧ t.val = D.request z ∧
        g ∈ ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).route (G.qword τ (D.query z)) := by
  have h1 : (((⟨τ, ⟨c, g⟩⟩ : Σ τ, (partSys C G sel smp τ).G), t) : (ownerSys C G sel smp hreq).G) ∈
        (ownerSys C G sel smp hreq).route z ↔
      (⟨τ, ⟨c, g⟩⟩ : Σ τ, (partSys C G sel smp τ).G) ∈
        (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).route z ∧
      t = ⟨D.request z, hreq z⟩ := by
    exact (Finset.mem_product (s := (Mix.MixSys.sigma (partSys C G sel smp)
      (fun z _ => G.pick (D.query z))).route z) (t := {(⟨D.request z, hreq z⟩ : Fin D.tags)})
      (p := (⟨τ, ⟨c, g⟩⟩, t))).trans
      (and_congr Iff.rfl Finset.mem_singleton)
  rw [h1]
  have e1 : (⟨τ, ⟨c, g⟩⟩ : Σ τ, (partSys C G sel smp τ).G) ∈
        (Mix.MixSys.sigma (partSys C G sel smp) (fun z _ => G.pick (D.query z))).route z ↔
        (⟨c, g⟩ : (partSys C G sel smp τ).G) ∈ (partSys C G sel smp τ).route z :=
      Finset.mem_sigma.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [e1]
  have h3 : t = (⟨D.request z, hreq z⟩ : Fin D.tags) ↔ t.val = D.request z :=
    ⟨fun h => by rw [h], fun h => Fin.ext h⟩
  rw [h3]
  by_cases hP : G.pick (D.query z) = τ
  · have e2 : (⟨c, g⟩ : (partSys C G sel smp τ).G) ∈ (partSys C G sel smp τ).route z ↔
        g ∈ ((G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c).route
          (G.qword τ (D.query z)) := by
      simp only [partSys, MixSys.restrict, MixSys.comap, if_pos hP]
      exact Finset.mem_sigma.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
    rw [e2]
    exact ⟨fun h => ⟨hP, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩
  · have e2 : (partSys C G sel smp τ).route z = ∅ := by
      simp only [partSys, MixSys.restrict, MixSys.comap, if_neg hP]
      rfl
    rw [e2]
    exact ⟨fun h => absurd h.1 (Finset.notMem_empty _), fun h => absurd h.1 hP⟩

theorem h2q3nmr_route_dec (z : Fin (x.len*runs x hp)) (g : (ownerSys C G sel smp hreq).G)
    (hg : g ∈ (ownerSys C G sel smp hreq).route z) :
    ∃ (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
      (u : ∀ f, h2q3nmrUG C G sel smp τ c f) (t : Fin D.tags),
      g = h2q3nmrMk C G sel smp hreq τ c hv u t := by
  obtain ⟨⟨τ, ⟨c, x'⟩⟩, t⟩ := g
  have h := (h2q3nmr_route_gen C G sel smp hreq z τ c x' t).1 hg
  by_cases hv : (G.fam τ).ValidCls D.anchor c
  · refine ⟨τ, c, hv, h2q3nmrOf C G sel smp τ c hv x', t, ?_⟩
    unfold h2q3nmrMk
    rw [h2q3nmr_to_of]
  · exfalso
    have key : ∀ (S : MixSys (G.fam τ).UW (G.fam τ).UW) (_ : S = MixSys.empty _ _) (y : S.G) q,
        y ∈ S.route q → False := by
      intro S hS; subst hS; intro y q h; exact Finset.notMem_empty _ h
    exact key _ (by unfold UnitFam.classSys; rw [if_neg hv]) x' _ h.2.2

end Grp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: the flattening `toOwner`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Own

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (en tg : S.G → ℕ)

theorem h2q3nmr_to_copied (m : S.G) (β : D.Base) :
    (toOwner S en tg).copied (Fintype.equivFin S.G m) β ↔ S.copied m β := by
  change S.copied ((Fintype.equivFin S.G).symm (Fintype.equivFin S.G m)) β ↔ _
  rw [Equiv.symm_apply_apply]

/-- The key type of the flattened group. -/
def h2q3nmrToK (m : S.G) : (toOwner S en tg).K (Fintype.equivFin S.G m) ≃ S.K m :=
  Equiv.cast (congrArg S.K (Equiv.symm_apply_apply _ m))

theorem h2q3nmr_to_key (m : S.G) (β : D.Base) :
    h2q3nmrToK S en tg m ((toOwner S en tg).key (Fintype.equivFin S.G m) β) = S.key m β := by
  have : ∀ (m' : S.G) (h : m' = m), Equiv.cast (congrArg S.K h) (S.key m' β) = S.key m β := by
    intro m' h; subst h; rfl
  exact this _ (Equiv.symm_apply_apply _ m)

theorem h2q3nmr_to_owner (z : Fin (x.len*runs x hp)) (β : D.Base) :
    (toOwner S en tg).owner z β = Fintype.equivFin S.G (S.owner z β) := rfl

theorem h2q3nmr_to_route (z : Fin (x.len*runs x hp)) (g : Fin (toOwner S en tg).groups) :
    g ∈ (toOwner S en tg).route z ↔ ∃ m ∈ S.route z, Fintype.equivFin S.G m = g := by
  exact Finset.mem_map (f := (Fintype.equivFin S.G).toEmbedding)

theorem h2q3nmr_to_keys (m : S.G) :
    (toOwner S en tg).keys (Fintype.equivFin S.G m) = Fintype.card (S.K m) :=
  @Fintype.card_congr _ _ ((toOwner S en tg).finK _) (S.fK m) (h2q3nmrToK S en tg m)

theorem h2q3nmr_to_entry (m : S.G) : (toOwner S en tg).entry (Fintype.equivFin S.G m) = en m := by
  change en ((Fintype.equivFin S.G).symm (Fintype.equivFin S.G m)) = _
  rw [Equiv.symm_apply_apply]

theorem h2q3nmr_to_tag (m : S.G) : (toOwner S en tg).tag (Fintype.equivFin S.G m) = tg m := by
  change tg ((Fintype.equivFin S.G).symm (Fintype.equivFin S.G m)) = _
  rw [Equiv.symm_apply_apply]

end Own

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: slot numbering from a duplicate-free key list
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nmr_slot_exists {Y : Type} (kw : Y → List ℤ) (hinj : Function.Injective kw)
    (kl : List (List ℤ)) (hnd : kl.Nodup) (hkl : ∀ w, w ∈ kl ↔ ∃ y, kw y = w) :
    ∃ e : Y ≃ Fin kl.length, ∀ y, (e y).val = kl.idxOf (kw y) := by
  have hlt : ∀ y, kl.idxOf (kw y) < kl.length := fun y =>
    List.idxOf_lt_length_iff.2 ((hkl _).2 ⟨y, rfl⟩)
  let φ : Y → Fin kl.length := fun y => ⟨kl.idxOf (kw y), hlt y⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro y y' h
      have h1 : kl.idxOf (kw y) = kl.idxOf (kw y') := congrArg Fin.val h
      exact hinj ((List.idxOf_inj ((hkl _).2 ⟨y, rfl⟩)).1 h1)
    · intro i
      obtain ⟨y, hy⟩ := (hkl (kl[i])).1 (List.getElem_mem i.2)
      refine ⟨y, Fin.ext ?_⟩
      show kl.idxOf (kw y) = i.val
      rw [hy]
      exact hnd.idxOf_getElem i.1 i.2
  exact ⟨Equiv.ofBijective φ hφ, fun y => rfl⟩

theorem h2q3nmr_flat2_inj {F : ℕ} (g g' : Fin F → List ℤ) (h1 : ∀ f, (g f).length = 2)
    (h2 : ∀ f, (g' f).length = 2)
    (h : (List.finRange F).flatMap g = (List.finRange F).flatMap g') : g = g' := by
  induction F with
  | zero => exact funext fun f => f.elim0
  | succ n ih =>
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map] at h
    obtain ⟨e1, e2⟩ := List.append_inj h (by rw [h1, h2])
    have := ih (fun f => g f.succ) (fun f => g' f.succ) (fun f => h1 _) (fun f => h2 _) e2
    funext f
    refine Fin.cases ?_ (fun i => ?_) f
    · exact e1
    · exact congrFun this i

theorem h2q3nmr_keyw_inj (U : UnitSpec) (a b : Option (UnitAct.RawKey U))
    (h : h2Q3NKeyW U a = h2Q3NKeyW U b) : a = b := by
  rcases a with _ | κ <;> rcases b with _ | κ'
  · rfl
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · simp [h2Q3NKeyW, h2Q3RawKeyWords] at h
  · exact congrArg some (h2q3nmr_rawkey_inj U _ _ h)

theorem h2q3nmr_keyw_len (U : UnitSpec) (a : Option (UnitAct.RawKey U)) :
    (h2Q3NKeyW U a).length = 2 := by
  rcases a with _ | κ <;> simp [h2Q3NKeyW, h2Q3RawKeyWords]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: keys of a routed group
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nmr_pi_K {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type} {Bi : ι → Type}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (X : MixSys (∀ i, Qi i) (∀ i, Bi i)) (hX : X = MixSys.pi S)
    (e : X.G = ∀ i, (S i).G) (u : ∀ i, (S i).G) :
    X.K (cast e.symm u) = ∀ i, (S i).K (u i) := by
  subst hX; rfl

theorem h2q3nmr_pi_key {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type} {Bi : ι → Type}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (X : MixSys (∀ i, Qi i) (∀ i, Bi i)) (hX : X = MixSys.pi S)
    (e : X.G = ∀ i, (S i).G) (u : ∀ i, (S i).G) (b : ∀ i, Bi i) :
    Equiv.cast (h2q3nmr_pi_K S X hX e u) (X.key (cast e.symm u) b) = fun i => (S i).key (u i) (b i) := by
  subst hX; rfl

theorem h2q3nmr_pi_owner {ι : Type} [Fintype ι] [DecidableEq ι] {Qi : ι → Type} {Bi : ι → Type}
    (S : ∀ i, MixSys (Qi i) (Bi i)) (X : MixSys (∀ i, Qi i) (∀ i, Bi i)) (hX : X = MixSys.pi S)
    (e : X.G = ∀ i, (S i).G) (q : ∀ i, Qi i) (b : ∀ i, Bi i) :
    X.owner q b = cast e.symm (fun i => (S i).owner (q i) (b i)) := by
  subst hX; rfl

section Key

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
  (hreq : ∀ z, D.request z < D.tags)

/-- The key type of a routed group, per unit `none` or a key fitting `(p_f, ω_f)`. -/
abbrev h2q3nmrKT (τ : Fin T) (c : (G.fam τ).Cls)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre) (ω : ∀ f, Word ((G.fam τ).U f).n) :
    Type :=
  ∀ f, Option {κ : UnitAct.RawKey ((G.fam τ).U f) //
    ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f) κ}

/-- The unit groups of a routed group. -/
def h2q3nmrU (τ : Fin T) (c : (G.fam τ).Cls)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre) (ω : ∀ f, Word ((G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (smp τ c f (p f)).toFinset) : ∀ f, h2q3nmrUG C G sel smp τ c f :=
  fun f => some ⟨p f, ⟨ω f, hω f⟩⟩

variable (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
  (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre) (ω : ∀ f, Word ((G.fam τ).U f).n)
  (hω : ∀ f, ω f ∈ (smp τ c f (p f)).toFinset) (t : Fin D.tags)

/-- The key type of the group is the product of the unit key types. -/
def h2q3nmrKE :
    (ownerSys C G sel smp hreq).K
      (h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t) ≃
      h2q3nmrKT C G sel τ c p ω :=
  Equiv.cast (h2q3nmr_pi_K (fun f => h2q3nmrUS C G sel smp τ c f) _
    (h2q3nmr_cls_eq C G sel smp τ c hv) (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv))
    (h2q3nmrU C G sel smp τ c p ω hω))

open Classical in
theorem h2q3nmr_KE_key (β : D.Base) :
    h2q3nmrKE C G sel smp hreq τ c hv p ω hω t
      ((ownerSys C G sel smp hreq).key
        (h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t) β) =
      fun f => if h : ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f)
          (ω f) (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f)) then
        some ⟨_, h⟩ else none := by
  have := h2q3nmr_pi_key (fun f => h2q3nmrUS C G sel smp τ c f) _
    (h2q3nmr_cls_eq C G sel smp τ c hv) (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv))
    (h2q3nmrU C G sel smp τ c p ω hω) (G.bw τ β)
  exact this.trans (funext fun f => by
    simp only [h2q3nmrUS, UnitAct.unitSys, h2q3nmrU, UnitAct.rawKeyG, UnitAct.FitsG]
    congr)

theorem h2q3nmr_copied_iff (β : D.Base) :
    (ownerSys C G sel smp hreq).copied
      (h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t) β ↔
    ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f)
      (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f)) := by
  have := h2q3nmr_pi_copied (fun f => h2q3nmrUS C G sel smp τ c f) _
    (h2q3nmr_cls_eq C G sel smp τ c hv) (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp τ c hv))
    (h2q3nmrU C G sel smp τ c p ω hω) (G.bw τ β)
  exact this

/-- The words of a key of the product. -/
def h2q3nmrKW (k : h2q3nmrKT C G sel τ c p ω) : List ℤ :=
  (List.finRange F).flatMap fun f => h2Q3NKeyW ((G.fam τ).U f) ((k f).map Subtype.val)

theorem h2q3nmr_KW_inj : Function.Injective (h2q3nmrKW C G sel τ c p ω) := by
  intro k k' h
  have := h2q3nmr_flat2_inj _ _ (fun f => h2q3nmr_keyw_len _ _) (fun f => h2q3nmr_keyw_len _ _) h
  funext f
  have h1 := h2q3nmr_keyw_inj _ _ _ (congrFun this f)
  rcases hk : k f with _ | ⟨κ, hκ⟩ <;> rcases hk' : k' f with _ | ⟨κ', hκ'⟩
  · rfl
  · rw [hk, hk'] at h1; simp at h1
  · rw [hk, hk'] at h1; simp at h1
  · rw [hk, hk'] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    subst h1; rfl

theorem h2q3nmr_kl_conv (kl : List (List ℤ))
    (hkl : ∀ w, w ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((G.fam τ).U f)),
      (∀ f κ, k f = some κ → ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
        ((G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      w = (List.finRange F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    ∀ w, w ∈ kl ↔ ∃ k : h2q3nmrKT C G sel τ c p ω, h2q3nmrKW C G sel τ c p ω k = w := by
  intro w
  rw [hkl w]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have : ∀ f, ∃ o : Option {κ : UnitAct.RawKey ((G.fam τ).U f) //
        ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f) κ},
        o.map Subtype.val = k f := by
      intro f
      rcases hkf : k f with _ | κ
      · exact ⟨none, rfl⟩
      · exact ⟨some ⟨κ, hk f κ hkf⟩, rfl⟩
    choose k' hk' using this
    refine ⟨k', ?_⟩
    unfold h2q3nmrKW
    simp only [hk']
  · rintro ⟨k, rfl⟩
    refine ⟨fun f => (k f).map Subtype.val, fun f κ h => ?_, rfl⟩
    rcases hkf : k f with _ | ⟨κ', hκ'⟩
    · simp [hkf] at h
    · simp only [hkf, Option.map_some, Option.some.injEq] at h
      subst h; exact hκ'

theorem h2q3nmr_slot_for (kl : List (List ℤ)) (hnd : kl.Nodup)
    (hkl : ∀ w, w ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((G.fam τ).U f)),
      (∀ f κ, k f = some κ → ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
        ((G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      w = (List.finRange F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    ∃ e : (ownerSys C G sel smp hreq).K
        (h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t) ≃ Fin kl.length,
      ∀ β, (∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f)
          (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) →
        (e ((ownerSys C G sel smp hreq).key
          (h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t) β)).val =
        kl.idxOf ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
          (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) := by
  obtain ⟨e, he⟩ := h2q3nmr_slot_exists _ (h2q3nmr_KW_inj C G sel τ c p ω) kl hnd
    (h2q3nmr_kl_conv C G sel τ c p ω kl hkl)
  refine ⟨(h2q3nmrKE C G sel smp hreq τ c hv p ω hω t).trans e, fun β hf => ?_⟩
  simp only [Equiv.trans_apply]
  rw [he, h2q3nmr_KE_key]
  congr 1
  unfold h2q3nmrKW
  refine List.flatMap_congr fun f _ => ?_
  simp only [dif_pos (hf f)]
  rfl

theorem h2q3nmr_owner_eq (z : Fin (x.len*runs x hp)) (β : D.Base)
    (hv : (G.fam (G.pick (D.query z))).ValidCls D.anchor ((G.fam (G.pick (D.query z))).clsOf
      (G.qword (G.pick (D.query z)) (D.query z)) (G.bw (G.pick (D.query z)) β))) :
    (ownerSys C G sel smp hreq).owner z β =
      h2q3nmrMk C G sel smp hreq (G.pick (D.query z)) ((G.fam (G.pick (D.query z))).clsOf
        (G.qword (G.pick (D.query z)) (D.query z)) (G.bw (G.pick (D.query z)) β)) hv
        (fun f => (((G.fam (G.pick (D.query z))).uact (selPolicy C (sel (G.pick (D.query z))))
          ((G.fam (G.pick (D.query z))).clsOf (G.qword (G.pick (D.query z)) (D.query z))
            (G.bw (G.pick (D.query z)) β)) f).ownerG (smp (G.pick (D.query z)) _ f)
          (G.qword (G.pick (D.query z)) (D.query z) f) (G.bw (G.pick (D.query z)) β f)))
        ⟨D.request z, hreq z⟩ := by
  unfold h2q3nmrMk h2q3nmrTo
  have := h2q3nmr_pi_owner (fun f => h2q3nmrUS C G sel smp (G.pick (D.query z))
    ((G.fam (G.pick (D.query z))).clsOf (G.qword (G.pick (D.query z)) (D.query z))
      (G.bw (G.pick (D.query z)) β)) f) _
    (h2q3nmr_cls_eq C G sel smp (G.pick (D.query z)) _ hv)
    (congrArg MixSys.G (h2q3nmr_cls_eq C G sel smp (G.pick (D.query z)) _ hv))
    (G.qword (G.pick (D.query z)) (D.query z)) (G.bw (G.pick (D.query z)) β)
  exact congrArg (fun y => ((⟨_, ⟨_, y⟩⟩ : Σ τ, (partSys C G sel smp τ).G), (⟨D.request z, hreq z⟩ : Fin D.tags))) this

end Key

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: the data of a record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Data

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)

theorem h2q3nmr_rte_inv (z : Fin (h2QReqs x hp)) (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n) (t : ℕ)
    (h : h2Q3NRte o z (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ)))) :
    o.tau z = τ ∧ o.D.request z = t ∧ (o.G.fam τ).ValidCls o.D.anchor c ∧
      ∀ f, (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) = some (p f) ∧
        ω f ∈ o.smp τ c f (p f) ∧
        (o.act τ c f).RouteOK ((o.G.fam τ).clsρ c f) (p f) (o.G.qword τ (o.D.query z) f) (ω f) := by
  obtain ⟨c1, hv1, p1, ω1, he, hc⟩ := h
  obtain ⟨e1, e2, e3, e4, e5⟩ := h2q3nmr_desc_inj he
  have hτ : τ = o.tau z := Fin.ext e2
  subst hτ
  have hcc : c = c1 := h2q3nmr_cls_inj _ _ _ e3
  subst hcc
  have hp1 : p = p1 := funext fun f => Fin.ext (by simpa using congrFun e4 f)
  have hω1 : ω = ω1 := funext fun f => h2q3m5_code_inj (by simpa using congrFun e5 f)
  subst hp1 hω1
  exact ⟨rfl, e1.symm, hv1, hc⟩

theorem h2q3nmr_sdata {ng : ℕ} (hreq : ∀ z, o.D.request z < o.D.tags) (gd : Fin ng → List ℤ)
    (rl : Fin (h2QReqs x hp) → List (Fin ng))
    (hR : ∀ z e, (∃ s ∈ rl z, gd s = e) ↔ h2Q3NRte o z e) (hall : ∀ s, ∃ z, s ∈ rl z)
    {mem : ℕ → ℤ} {live : Set ℤ} {grp fr : ℕ} (hrec : H2Q3NRecAt o gd mem live grp fr) (s : Fin ng) :
    ∃ (τ : Fin o.T) (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
      (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
      (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags)
      (keys descPtr keyPtr : ℕ) (kl : List (List ℤ)),
      gd s = h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
        (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
      Seg mem (grp+5*s.val) [(t.val : ℤ),(o.entC τ c : ℤ),(keys : ℤ),(descPtr : ℤ),(keyPtr : ℤ)] ∧
      Seg mem descPtr ((gd s).eraseIdx 2) ∧ H2Q3SIn live 0 fr descPtr (2+2*o.F) ∧
      kl.length = keys ∧ kl.Nodup ∧ Seg mem keyPtr kl.flatten ∧
      H2Q3SIn live 0 fr keyPtr (keys*(2*o.F)) ∧
      (∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((o.G.fam τ).U f)),
        (∀ f κ, k f = some κ → (o.act τ c f).KeyFits ((o.G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
        kw = (List.finRange o.F).flatMap fun f => h2Q3NKeyW _ (k f)) ∧
      ∀ z, s ∈ rl z → o.tau z = τ ∧ o.D.request z = t.val ∧
        ∀ f, (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) = some (p f) ∧
          (o.act τ c f).RouteOK ((o.G.fam τ).clsρ c f) (p f) (o.G.qword τ (o.D.query z) f) (ω f) := by
  obtain ⟨-, hs⟩ := hrec
  obtain ⟨t, τ, c, p, ω, keys, descPtr, keyPtr, kl, hdesc, hseg, hdseg, hdin, hlen, hnd, hflat, hkin, hkl⟩ :=
    hs s
  obtain ⟨hv, hgd⟩ := hdesc
  obtain ⟨z0, hz0⟩ := hall s
  have hr0 : h2Q3NRte o z0 (h2Q3NDescW o.F t τ.val (h2Q3ClsCode _ c) (fun f => ((p f).val : ℤ))
      (fun f => (h2Q3WordCode (ω f) : ℤ))) := (hR z0 _).1 ⟨s, hz0, hgd⟩
  obtain ⟨-, ht0, -, hc0⟩ := h2q3nmr_rte_inv o z0 τ c p ω t hr0
  have htt : t < o.D.tags := ht0 ▸ hreq z0
  refine ⟨τ, c, hv, p, ω, fun f => List.mem_toFinset.2 (hc0 f).2.1, ⟨t, htt⟩, keys, descPtr, keyPtr, kl,
    hgd, hseg, hdseg, hdin, hlen, hnd, hflat, hkin, hkl, fun z hz => ?_⟩
  have hr : h2Q3NRte o z _ := (hR z _).1 ⟨s, hz, hgd⟩
  obtain ⟨h1, h2, -, hc⟩ := h2q3nmr_rte_inv o z τ c p ω t hr
  exact ⟨h1, h2, fun f => ⟨(hc f).1, (hc f).2.2⟩⟩

end Data

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: auxiliary list and extension lemmas
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nmr_flat_get (n : ℕ) : ∀ (kl : List (List ℤ)), (∀ w ∈ kl, w.length = n) →
    ∀ (t : ℕ) (ht : t < kl.length) (i : ℕ) (hi : i < (kl[t]'ht).length),
      ∃ h : t*n+i < kl.flatten.length, kl.flatten[t*n+i]'h = (kl[t]'ht)[i]'hi := by
  intro kl
  induction kl with
  | nil => intro _ t ht; simp at ht
  | cons w l ih =>
    intro hl t ht i hi
    have hw : w.length = n := hl w (by simp)
    have hl' : ∀ v ∈ l, v.length = n := fun v hv => hl v (by simp [hv])
    cases t with
    | zero =>
      simp only [List.getElem_cons_zero] at hi ⊢
      have h1 : 0*n+i < (w :: l).flatten.length := by
        simp only [List.flatten_cons, List.length_append]; omega
      refine ⟨h1, ?_⟩
      simp only [List.flatten_cons, zero_mul, zero_add]
      exact List.getElem_append_left hi
    | succ t =>
      simp only [List.getElem_cons_succ] at hi ⊢
      have ht' : t < l.length := by simpa using ht
      obtain ⟨h2, h3⟩ := ih hl' t ht' i hi
      have h1 : (t+1)*n+i < (w :: l).flatten.length := by
        simp only [List.flatten_cons, List.length_append]; rw [hw]
        have : (t+1)*n+i = n + (t*n+i) := by ring
        omega
      refine ⟨h1, ?_⟩
      simp only [List.flatten_cons]
      have e : (t+1)*n+i = w.length + (t*n+i) := by rw [hw]; ring
      rw [List.getElem_append_right (by omega)]
      simp only [e, Nat.add_sub_cancel_left]
      exact h3

theorem h2q3nmr_slice (n : ℕ) (kl : List (List ℤ)) (hl : ∀ w ∈ kl, w.length = n) {mem : ℕ → ℤ}
    {a : ℕ} (hS : Seg mem a kl.flatten) (t : ℕ) (ht : t < kl.length) :
    Seg mem (a+t*n) (kl[t]'ht) := by
  intro i hi
  obtain ⟨h, e⟩ := h2q3nmr_flat_get n kl hl t ht i hi
  rw [← e, ← hS _ h]
  congr 1; ring

theorem h2q3nmr_slice_inj (n : ℕ) (kl : List (List ℤ)) (hl : ∀ w ∈ kl, w.length = n)
    (hnd : kl.Nodup) {mem : ℕ → ℤ} {a : ℕ} (hS : Seg mem a kl.flatten) (t t' : ℕ)
    (ht : t < kl.length) (ht' : t' < kl.length)
    (h : ∀ i < n, mem (a+t*n+i) = mem (a+t'*n+i)) : t = t' := by
  have s1 := h2q3nmr_slice n kl hl hS t ht
  have s2 := h2q3nmr_slice n kl hl hS t' ht'
  have hlen1 : (kl[t]'ht).length = n := hl _ (List.getElem_mem ht)
  have hlen2 : (kl[t']'ht').length = n := hl _ (List.getElem_mem ht')
  have : kl[t]'ht = kl[t']'ht' := by
    refine List.ext_getElem (by rw [hlen1, hlen2]) fun i h1 h2 => ?_
    have h3 := h i (by omega)
    have e1 := s1 i h1
    have e2 := s2 i h2
    rw [← e1, ← e2]
    exact h3
  exact (List.Nodup.getElem_inj_iff hnd).1 this

theorem h2q3nmr_kw_len {F : ℕ} (g : Fin F → List ℤ) (h : ∀ f, (g f).length = 2) :
    ((List.finRange F).flatMap g).length = 2*F := by
  rw [List.length_flatMap]
  simp [h]
  ring

theorem h2q3nmr_seg_eq {mem : ℕ → ℤ} {a : ℕ} {l l' : List ℤ} (h1 : Seg mem a l) (h2 : Seg mem a l')
    (hl : l.length = l'.length) : l = l' :=
  List.ext_getElem hl fun i hi hi' => by rw [← h1 i hi, ← h2 i hi']

/-- Extend a family over the image of an injective map to a total family. -/
theorem h2q3nmr_ext {ng : ℕ} {β : Type} (gs : Fin ng → β) (hinj : Function.Injective gs)
    (T : β → Type) (hne : ∀ b, Nonempty (T b)) (E : ∀ s, T (gs s)) :
    ∃ E' : ∀ b, T b, ∀ s, E' (gs s) = E s := by
  classical
  refine ⟨fun b => if h : ∃ s, gs s = b then (Classical.choose_spec h) ▸ E (Classical.choose h)
    else Classical.choice (hne b), fun s => ?_⟩
  have h : ∃ s', gs s' = gs s := ⟨s, rfl⟩
  have key : ∀ s' (e : gs s' = gs s), (e ▸ E s' : T (gs s)) = E s := by
    intro s' e
    have := hinj e
    subst this
    rfl
  simp only [dif_pos h]
  exact key _ _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: the descriptor facts of a record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Ok

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
  (hreq : ∀ z, D.request z < D.tags) (entC : ∀ τ, (G.fam τ).Cls → ℕ)

theorem h2q3nmr_flatmap_get {F : ℕ} (g : Fin F → List ℤ) (h : ∀ f, (g f).length = 2) (f : Fin F)
    (i : ℕ) (hi : i < (g f).length) :
    ∃ h' : 2*f.val+i < ((List.finRange F).flatMap g).length,
      ((List.finRange F).flatMap g)[2*f.val+i]'h' = (g f)[i] := by
  have hl : ∀ w ∈ (List.finRange F).map g, w.length = 2 := by
    intro w hw
    obtain ⟨f', -, rfl⟩ := List.mem_map.1 hw
    exact h f'
  have hf : f.val < ((List.finRange F).map g).length := by simp
  obtain ⟨h1, h2⟩ := h2q3nmr_flat_get 2 _ hl f.val hf i (by simpa using hi)
  have e : ((List.finRange F).map g).flatten = (List.finRange F).flatMap g := by
    rw [List.flatMap_def]
  have e2 : f.val*2+i = 2*f.val+i := by ring
  refine ⟨by rw [← e2, ← e]; exact h1, ?_⟩
  have h3 : ((List.finRange F).flatMap g)[2*f.val+i]'(by rw [← e2, ← e]; exact h1) =
      ((List.finRange F).map g).flatten[f.val*2+i]'h1 := by
    simp only [e2, e]
  rw [h3, h2]
  simp

theorem h2q3nmr_descOK (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (p : ∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).Pre) (ω : ∀ f, Word ((G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (smp τ c f (p f)).toFinset) (t : Fin D.tags) (mem : ℕ → ℤ)
    (descPtr keyPtr : ℕ) (kl : List (List ℤ))
    (hdseg : Seg mem descPtr ([(τ.val : ℤ),(h2Q3ClsCode (G.fam τ) c : ℤ)] ++
      (List.finRange F).flatMap fun f => [((p f).val : ℤ),(h2Q3WordCode (ω f) : ℤ)]))
    (hnd : kl.Nodup) (hflat : Seg mem keyPtr kl.flatten)
    (hkl : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey ((G.fam τ).U f)),
      (∀ f κ, k f = some κ → ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits
        ((G.fam τ).clsρ c f) (p f) (ω f) κ) ∧
      kw = (List.finRange F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    letI m := h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t
    letI O := h2Q3Owner C G sel smp hreq entC
    ∃ e : O.K (Fintype.equivFin _ m) ≃ Fin (O.keys (Fintype.equivFin _ m)),
      O.keys (Fintype.equivFin _ m) = kl.length ∧
      H2Q3ODescOK C G sel smp O (Fintype.equivFin _ m) e mem descPtr keyPtr ∧
      ∀ β, (∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f)
          (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) →
        (e (O.key (Fintype.equivFin _ m) β)).val =
          kl.idxOf ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
            (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) := by
  let m := h2q3nmrMk C G sel smp hreq τ c hv (h2q3nmrU C G sel smp τ c p ω hω) t
  let O := h2Q3Owner C G sel smp hreq entC
  obtain ⟨e0, he0⟩ := h2q3nmr_slot_for C G sel smp hreq τ c hv p ω hω t kl hnd hkl
  have hl : ∀ w ∈ kl, w.length = 2*F := by
    intro w hw
    obtain ⟨k, -, rfl⟩ := (hkl w).1 hw
    exact h2q3nmr_kw_len _ (fun f => h2q3nmr_keyw_len _ _)
  have hkeys : O.keys (Fintype.equivFin _ m) = kl.length := by
    have := h2q3nmr_to_keys (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
      (fun g => g.2.val) m
    refine this.trans ?_
    exact (Fintype.card_congr e0).trans (Fintype.card_fin _)
  let eO : O.K (Fintype.equivFin _ m) ≃ Fin (O.keys (Fintype.equivFin _ m)) :=
    ((h2q3nmrToK (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
      (fun g => g.2.val) m).trans e0).trans (finCongr hkeys.symm)
  have hcop : ∀ β, O.copied (Fintype.equivFin _ m) β ↔ ∀ f,
      ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f) (p f) (ω f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f)) := fun β =>
    (h2q3nmr_to_copied (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
      (fun g => g.2.val) m β).trans (h2q3nmr_copied_iff C G sel smp hreq τ c hv p ω hω t β)
  have hkey : ∀ β, (∀ f, ((G.fam τ).uact (selPolicy C (sel τ)) c f).KeyFits ((G.fam τ).clsρ c f)
      (p f) (ω f) (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) →
      (eO (O.key (Fintype.equivFin _ m) β)).val =
        kl.idxOf ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
          (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) := by
    intro β hf
    have h1 := h2q3nmr_to_key (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
      (fun g => g.2.val) m β
    show (e0 (h2q3nmrToK _ _ _ m (O.key (Fintype.equivFin _ m) β))).val = _
    exact (congrArg (fun y => (e0 y).val) h1).trans (he0 β hf)
  refine ⟨eO, hkeys, ?_, hkey⟩
  refine ⟨τ, c, hv, p, ω, hdseg, fun f => List.mem_toFinset.1 (hω f), hcop, ?_, ?_, ?_, ?_⟩
  · intro β β' hb hb'
    have hf := (hcop β).1 hb
    have hf' := (hcop β').1 hb'
    show (toOwner (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
        (fun g => g.2.val)).key _ β = (toOwner (ownerSys C G sel smp hreq)
        (h2Q3EntryFn C G sel smp hreq entC) (fun g => g.2.val)).key _ β' ↔ _
    rw [← (h2q3nmrToK (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
      (fun g => g.2.val) m).apply_eq_iff_eq,
      h2q3nmr_to_key (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
        (fun g => g.2.val) m β,
      h2q3nmr_to_key (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
        (fun g => g.2.val) m β',
      ← (h2q3nmrKE C G sel smp hreq τ c hv p ω hω t).apply_eq_iff_eq,
      h2q3nmr_KE_key, h2q3nmr_KE_key]
    constructor
    · intro h f
      have := congrFun h f
      simp only [dif_pos (hf f), dif_pos (hf' f), Option.some.injEq, Subtype.mk.injEq] at this
      exact this
    · intro h
      funext f
      simp only [dif_pos (hf f), dif_pos (hf' f)]
      have := h f
      simp only [this]
  · intro t1 t2 h
    exact Fin.ext (h2q3nmr_slice_inj (2*F) kl hl hnd hflat t1.val t2.val (hkeys ▸ t1.2) (hkeys ▸ t2.2)
      (fun i hi => by simpa using h i hi))
  · intro β hb
    have hf := (hcop β).1 hb
    have hmemw : ((List.finRange F).flatMap fun f => h2Q3RawKeyWords ((G.fam τ).U f)
        (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f) (G.bw τ β f))) ∈ kl := by
      refine (hkl _).2 ⟨fun f => some (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f)
        (G.bw τ β f)), ?_, rfl⟩
      intro f κ hk
      simp only [Option.some.injEq] at hk
      subst hk
      exact hf f
    have hidx := hkey β hf
    have hlt : (eO (O.key (Fintype.equivFin _ m) β)).val < kl.length := hkeys ▸ (eO _).2
    rw [hidx]
    have := h2q3nmr_slice (2*F) kl hl hflat (kl.idxOf ((List.finRange F).flatMap fun f =>
      h2Q3RawKeyWords ((G.fam τ).U f) (((G.fam τ).uact (selPolicy C (sel τ)) c f).rawKey (p f)
        (G.bw τ β f)))) (List.idxOf_lt_length_iff.2 hmemw)
    rw [List.getElem_idxOf] at this
    exact this
  · intro t ht f h0
    have ht' : t < kl.length := hkeys ▸ ht
    have hsl := h2q3nmr_slice (2*F) kl hl hflat t ht'
    obtain ⟨k, hk, hkw⟩ := (hkl _).1 (List.getElem_mem ht')
    have hlen : ∀ f, (h2Q3NKeyW ((G.fam τ).U f) (k f)).length = 2 := fun f => h2q3nmr_keyw_len _ _
    have hget : ∀ j (hj : j < 2), mem (keyPtr+t*(2*F)+2*f.val+j) =
        (h2Q3NKeyW ((G.fam τ).U f) (k f))[j]'(by rw [hlen]; exact hj) := by
      intro j hj
      obtain ⟨h', e'⟩ := h2q3nmr_flatmap_get (fun f => h2Q3NKeyW ((G.fam τ).U f) (k f)) hlen f j
        (by rw [hlen]; exact hj)
      have hj' : 2*f.val+j < (kl[t]'ht').length := by
        rw [hkw]; exact h'
      have := hsl (2*f.val+j) hj'
      rw [← add_assoc] at this
      rw [this]
      simp only [List.getElem_of_eq hkw]
      exact e'
    cases hkf : k f with
    | none =>
      exfalso
      have := hget 0 (by norm_num)
      simp only [hkf, h2Q3NKeyW] at this
      simp at this
      omega
    | some κ =>
      refine ⟨κ, hk f κ hkf, ?_⟩
      intro j hj
      have hj2 : j < 2 := by simpa [h2Q3RawKeyWords] using hj
      have := hget j hj2
      simp only [hkf, h2Q3NKeyW] at this
      rw [this]

end Ok

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`: the owner descriptor
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Unit

variable {U : UnitSpec} (A : UnitAct U) (S : A.Sample)

/-- The prefix word of the owner of an incidence. -/
def h2q3nmrOwnP (q b : Word U.n) : ℤ :=
  match A.prefixIdx q with
  | none => -1
  | some p => (p.val : ℤ)

/-- The word code of the owner of an incidence. -/
def h2q3nmrOwnW (q b : Word U.n) : ℤ :=
  match A.prefixIdx q with
  | none => -1
  | some p => match A.firstOwner S p q (A.rawKey p b).1 with
    | none => -1
    | some ω => (h2Q3WordCode ω : ℤ)

theorem h2q3nmr_ownW_ge (q b : Word U.n) (h : 0 ≤ h2q3nmrOwnW A S q b) :
    ∃ (p : A.Pre) (ω : Word U.n) (hω : ω ∈ (S p).toFinset),
      A.ownerG S q b = some ⟨p, ⟨ω, hω⟩⟩ ∧ h2q3nmrOwnP A q b = (p.val : ℤ) ∧
      h2q3nmrOwnW A S q b = (h2Q3WordCode ω : ℤ) := by
  unfold h2q3nmrOwnW at h
  unfold h2q3nmrOwnW h2q3nmrOwnP UnitAct.ownerG
  split at h
  · simp at h
  · rename_i p hq
    split at h
    · simp at h
    · rename_i ω hf
      refine ⟨p, ω, List.mem_toFinset.mpr (List.mem_of_find?_eq_some hf), ?_, ?_, ?_⟩
      · simp only [hq]
        split
        · simp_all
        · rename_i ω2 hf2
          rw [hf] at hf2
          cases hf2
          rfl
      · simp only [hq]
      · simp only [hq, hf]

theorem h2q3nmr_ownerG_some (q b : Word U.n) (p : A.Pre) (ω : Word U.n) (hω : ω ∈ (S p).toFinset)
    (h : A.ownerG S q b = some ⟨p, ⟨ω, hω⟩⟩) :
    h2q3nmrOwnP A q b = (p.val : ℤ) ∧ h2q3nmrOwnW A S q b = (h2Q3WordCode ω : ℤ) := by
  unfold UnitAct.ownerG at h
  unfold h2q3nmrOwnW h2q3nmrOwnP
  split at h
  · simp at h
  · rename_i p' hq
    split at h
    · simp at h
    · rename_i ω' hf
      simp only [hq, hf]
      simp only [Option.some.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h2⟩ := h
      have := eq_of_heq h2
      simp only [Subtype.mk.injEq] at this
      subst this
      exact ⟨rfl, rfl⟩

end Unit

section Own

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp)
  (hreq : ∀ z, o.D.request z < o.D.tags)

theorem h2q3nmr_ownD_eq (z : Fin (h2QReqs x hp)) (β : o.D.Base) :
    h2Q3NOwnD o z β =
      h2Q3NDescW o.F (o.D.request z) (o.tau z).val
        (h2Q3ClsCode _ ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
          (o.G.bw (o.tau z) β)))
        (fun f => h2q3nmrOwnP (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf
          (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
          (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f))
        (fun f => h2q3nmrOwnW (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf
          (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
          (o.smp (o.tau z) ((o.G.fam (o.tau z)).clsOf
          (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
          (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f)) := by
  unfold h2Q3NOwnD
  dsimp only
  congr 1
  · funext f; unfold h2q3nmrOwnP
    rcases hq : (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with _ | p <;>
      simp only [hq]
  · funext f; unfold h2q3nmrOwnW
    rcases hq : (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) with _ | p <;>
      (simp only [hq]; try (split <;> simp_all))

theorem h2q3nmr_mk_u_inj (τ : Fin o.T) (c : (o.G.fam τ).Cls)
    (hv hv' : (o.G.fam τ).ValidCls o.D.anchor c) (u u' : ∀ f, h2q3nmrUG C o.G o.sel o.smp τ c f)
    (t t' : Fin o.D.tags)
    (h : h2q3nmrMk C o.G o.sel o.smp hreq τ c hv u t = h2q3nmrMk C o.G o.sel o.smp hreq τ c hv' u' t') :
    u = u' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 := eq_of_heq (Sigma.mk.inj h1).2
  have h4 := eq_of_heq (Sigma.mk.inj h3).2
  refine ⟨?_, h2⟩
  have := congrArg (h2q3nmrOf C o.G o.sel o.smp τ c hv) h4
  rwa [h2q3nmr_of_to, h2q3nmr_of_to] at this

theorem h2q3nmr_owner_of_ownD (z : Fin (h2QReqs x hp)) (β : o.D.Base) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags)
    (hτ : o.tau z = τ) (ht : o.D.request z = t.val)
    (hd : h2Q3NOwnD o z β = h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
      (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ))) :
    (ownerSys C o.G o.sel o.smp hreq).owner z β =
      h2q3nmrMk C o.G o.sel o.smp hreq τ c hv (h2q3nmrU C o.G o.sel o.smp τ c p ω hω) t := by
  subst hτ
  rw [h2q3nmr_ownD_eq] at hd
  obtain ⟨e1, e2, e3, e4, e5⟩ := h2q3nmr_desc_inj hd
  have hc := h2q3nmr_cls_inj _ _ _ e3
  subst hc
  have hu : ∀ f, ((o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f).ownerG
      (o.smp (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f) (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f)) =
      some ⟨p f, ⟨ω f, hω f⟩⟩ := by
    intro f
    have hge : 0 ≤ h2q3nmrOwnW (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf
        (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
        (o.smp (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
        (o.G.bw (o.tau z) β)) f) (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f) := by
      rw [congrFun e5 f]; exact Int.natCast_nonneg _
    obtain ⟨p', ω', hω', hown, hP, hW⟩ := h2q3nmr_ownW_ge _ _ _ _ hge
    have hpp : p' = p f := Fin.ext (by
      have := (hP.symm.trans (congrFun e4 f))
      exact_mod_cast this.symm.symm)
    subst hpp
    have hww : ω' = ω f := h2q3m5_code_inj (by
      have := hW.symm.trans (congrFun e5 f)
      exact_mod_cast this)
    subst hww
    exact hown
  rw [h2q3nmr_owner_eq C o.G o.sel o.smp hreq z β hv]
  have hfun : (fun f => ((o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f).ownerG
      (o.smp (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f) (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f))) =
      h2q3nmrU C o.G o.sel o.smp (o.tau z) _ p ω hω := funext hu
  have ht' : (⟨o.D.request z, hreq z⟩ : Fin o.D.tags) = t := Fin.ext ht
  rw [hfun, ht']

theorem h2q3nmr_ownD_of_owner (z : Fin (h2QReqs x hp)) (β : o.D.Base) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act τ c f).Pre) (ω : ∀ f, Word ((o.G.fam τ).U f).n)
    (hω : ∀ f, ω f ∈ (o.smp τ c f (p f)).toFinset) (t : Fin o.D.tags)
    (h : (ownerSys C o.G o.sel o.smp hreq).owner z β =
      h2q3nmrMk C o.G o.sel o.smp hreq τ c hv (h2q3nmrU C o.G o.sel o.smp τ c p ω hω) t) :
    o.tau z = τ ∧ o.D.request z = t.val ∧
      h2Q3NOwnD o z β = h2Q3NDescW o.F t.val τ.val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hτ : o.tau z = τ := (Sigma.mk.inj h1).1
  subst hτ
  have h3 := eq_of_heq (Sigma.mk.inj h1).2
  have hc : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β) = c :=
    (Sigma.mk.inj h3).1
  subst hc
  have heq := h2q3nmr_owner_eq C o.G o.sel o.smp hreq z β hv
  rw [heq] at h
  obtain ⟨hu, ht⟩ := h2q3nmr_mk_u_inj o hreq _ _ hv hv _ _ _ _ h
  have ht' : o.D.request z = t.val := by rw [← ht]
  refine ⟨rfl, ht', ?_⟩
  rw [h2q3nmr_ownD_eq, ht']
  have hP : ∀ f, h2q3nmrOwnP (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf
      (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
      (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f) = ((p f).val : ℤ) ∧
      h2q3nmrOwnW (o.act (o.tau z) ((o.G.fam (o.tau z)).clsOf
      (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β)) f)
      (o.smp (o.tau z) ((o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β)) f) (o.G.qword (o.tau z) (o.D.query z) f) (o.G.bw (o.tau z) β f) =
      (h2Q3WordCode (ω f) : ℤ) := fun f =>
    h2q3nmr_ownerG_some _ _ _ _ _ _ _ (congrFun hu f)
  congr 1
  · funext f; exact (hP f).1
  · funext f; exact (hP f).2

theorem h2q3nmr_cls_of_owner (z : Fin (h2QReqs x hp)) (β : o.D.Base) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hv : (o.G.fam τ).ValidCls o.D.anchor c)
    (u : ∀ f, h2q3nmrUG C o.G o.sel o.smp τ c f) (t : Fin o.D.tags)
    (h : (ownerSys C o.G o.sel o.smp hreq).owner z β =
      h2q3nmrMk C o.G o.sel o.smp hreq τ c hv u t) :
    ∃ hτ : o.tau z = τ, hτ ▸ (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β) = c := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have hτ : o.tau z = τ := (Sigma.mk.inj h1).1
  refine ⟨hτ, ?_⟩
  subst hτ
  have h3 := eq_of_heq (Sigma.mk.inj h1).2
  exact (Sigma.mk.inj h3).1

theorem h2q3nmr_selw (z : Fin (h2QReqs x hp)) (β : o.D.Base) (τ : Fin o.T)
    (c : (o.G.fam τ).Cls) (hτ : o.tau z = τ)
    (hcls : hτ ▸ (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z))
      (o.G.bw (o.tau z) β) = c)
    (p : ∀ f, (o.act τ c f).Pre)
    (hpre : ∀ f, (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) = some (p f)) :
    ((List.finRange o.F).flatMap fun f =>
      let τ := o.tau z
      let c := (o.G.fam τ).clsOf (o.G.qword τ (o.D.query z)) (o.G.bw τ β)
      match (o.act τ c f).prefixIdx (o.G.qword τ (o.D.query z) f) with
      | none => [-1, 0]
      | some p => h2Q3RawKeyWords _ ((o.act τ c f).rawKey p (o.G.bw τ β f))) =
    (List.finRange o.F).flatMap fun f => h2Q3RawKeyWords ((o.G.fam τ).U f)
      ((o.act τ c f).rawKey (p f) (o.G.bw τ β f)) := by
  subst hτ
  have hc' : (o.G.fam (o.tau z)).clsOf (o.G.qword (o.tau z) (o.D.query z)) (o.G.bw (o.tau z) β) = c :=
    hcls
  subst hc'
  refine List.flatMap_congr fun f _ => ?_
  simp only [hpre f]

end Own

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3 owners, `h2Q3N_routesAt`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

section Dsc

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (smp : SmpAll C G sel)
  (hreq : ∀ z, D.request z < D.tags)

open Classical in
/-- The descriptor of a group (junk for invalid classes). -/
def h2q3nmrDesc (g : (ownerSys C G sel smp hreq).G) : List ℤ :=
  match g with
  | (⟨τ, ⟨c, y⟩⟩, t) =>
    if hv : (G.fam τ).ValidCls D.anchor c then
      h2Q3NDescW F t.val τ.val (h2Q3ClsCode _ c)
        (fun f => h2q3nmrPv (h2q3nmrOf C G sel smp τ c hv y f))
        (fun f => h2q3nmrWv (h2q3nmrOf C G sel smp τ c hv y f))
    else []

theorem h2q3nmr_desc_mk (τ : Fin T) (c : (G.fam τ).Cls) (hv : (G.fam τ).ValidCls D.anchor c)
    (u : ∀ f, h2q3nmrUG C G sel smp τ c f) (t : Fin D.tags) :
    h2q3nmrDesc C G sel smp hreq (h2q3nmrMk C G sel smp hreq τ c hv u t) =
      h2Q3NDescW F t.val τ.val (h2Q3ClsCode _ c) (fun f => h2q3nmrPv (u f))
        (fun f => h2q3nmrWv (u f)) := by
  unfold h2q3nmrDesc h2q3nmrMk
  simp only [dif_pos hv, h2q3nmr_of_to]

end Dsc

theorem h2q3nmr_lex2 (x0 x1 x2 y0 y1 y2 : ℤ) (A B : List ℤ)
    (h : (x0 :: x1 :: x2 :: A) = (y0 :: y1 :: y2 :: B) ∨ (x0 :: x1 :: x2 :: A) < (y0 :: y1 :: y2 :: B)) :
    x0 < y0 ∨ (x0 = y0 ∧ (x1 < y1 ∨ (x1 = y1 ∧ x2 ≤ y2))) := by
  rcases h with h | h
  · simp only [List.cons.injEq] at h
    right; exact ⟨h.1, Or.inr ⟨h.2.1, h.2.2.1.le⟩⟩
  · rw [List.cons_lt_cons_iff] at h
    rcases h with h | ⟨rfl, h⟩
    · left; exact h
    · right
      refine ⟨rfl, ?_⟩
      rw [List.cons_lt_cons_iff] at h
      rcases h with h | ⟨rfl, h⟩
      · left; exact h
      · right
        rw [List.cons_lt_cons_iff] at h
        rcases h with h | ⟨rfl, _⟩
        · exact ⟨rfl, h.le⟩
        · exact ⟨rfl, le_rfl⟩

theorem h2q3nmr_ho_facts (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (o : H2Q3NObj C x hp)
    (ho : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    (∀ z, o.D.request z < o.D.tags) ∧
      ∀ τ, (o.G.fam τ).SmpCorrect o.D.anchor (selPolicy C (o.sel τ)) (o.smp τ) := by
  obtain ⟨-, -, -, hB, -, -, -, hSG, -⟩ := ho
  obtain ⟨-, hD, -⟩ := hB
  obtain ⟨-, hNat, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, hdn, -⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, -, -, -, -, -, -, -, hreqs, -⟩ := hdn
  exact ⟨fun z => (hreqs z).2.1, hSG.1⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, b2' `owners` / `select`: formats and procedure specifications

It writes the selected key slots `H2Q3NSelAt`
**without enumerating anchors**: one table per row (requests with equal query and tag), and per
route record and key slot a per-unit test.

| part | procedure(s) | calls | size |
|---|---|---|---|
| reused P3b | `consts` (samples `H2Q3SConstSpec`) | – | (samples) |
| reused P7a | `valid`, `ctx` (samples `H2Q3SClassSpec`) | `consts` | (samples) |
| leaf | `sort` (`H2Q3NSortSpec`) | – | (lib, M) |
| S1 | `sglob(r₁, g)`: the samples globals `H2Q3SGlobAt` from the keys record | – | S |
| S2 | `cdig(g, τ, code, dg)`: the class digits `h2Q3ClsOf code` | – | S |
| S3 | `qunit(r₁, z, f, qa)`: letters and shell indices of the unit query word (`H2Q3NQAt`) | – | S |
| S4 | `utest(u, qa, sl, len, ω, kp, ws)`: the per-unit test `h2Q3NUnitSel` | – | M |
| S5 | `row(r₁, g, z, aPtr, a, w)`: the slot table of one row (`H2Q3NRowAt`) | `cdig, ctx, qunit, utest` | L |
| S6 | `driver`: the stage body | `sort, sglob, row` | M |

Math parts: the selection characterization
`h2Q3N_selChar` (L), the regular-set cost `h2q3nsel_cost` (M) and the every-input caps
`h2q3nsel_caps` (M).

**The per-unit test (`h2Q3NUnitSel`).** For a route record of request `z` with descriptor
`(τ, c, p, ω)` (valid class, `prefixIdx q_f = some p_f`) and a key `κ` of its list (`KeyFits`
per unit), some anchor `β` of `z` has owner descriptor `(τ, c, p, ω)` and raw keys `κ` iff for
every unit `f`, `κ_f` is a component (not `none`) with `KeyInc ρ_f p_f q_f κ_f` and
`firstOwner (smp τ c f) p_f q_f κ_f.1 = some ω_f` (`h2Q3N_selChar`). `KeyInc` reads `κ_f.1`
against `q_f` (agree off the erased mask, `ρ_d` resolved sites in every visible shell `d ≥ j`);
the erased counts are the canonical ones (`KeyFits`); the global anchored count is `ValidCls c`.

**Algorithm of `row`** (rep `z`, `τ = tau z`). `qunit` for every unit (`qa+f·2·sites`). For
`t < |rl z|`, record `s = (rl z)[t]`: read the descriptor `[τ, code, tag, (p_f, ω_f)_f]` at
`gdT+s·(3+2F)` and the record `[tag, entry, keys, descPtr, keyPtr]` at `grp+5s`; `cdig` of `code`,
`ctx` of every unit (samples P7a, at `us+f·ctxW`); the sample list of `(τ, code, f, p_f)` from
`smpT` (`H2Q3OSmpAt`). For every slot `k < keys`: the slot is selected iff no unit word pair is
`[-1, 0]` and `utest` returns `1` for every unit; append `k` at the list end. Write
`[kp, |sl|]` at `aPtr+2t`.

**Algorithm of the driver** (keys record at `r₁`, frontier `fr₁`). Layout from `fr₁`: the
record `[fr', r₀, ng, gdT, rOff, grp, aOff]` at `r' = fr₁` (7 cells), `aOff` (`2·reqs`), the
triples `(wid z, tag z, z)` (`3·reqs`) and the sort scratch (`3·reqs`), the globals `g`
(`10+T·F`), the row workspace `w` (`h2Q3NRowWs`), then the slot tables from `a₀`.
1. If `cols = 0` (the A2 header at `ra`, through `rd`): every `aOff+2z ↦ [z₀, |rl z|]` with a
   zero block `z₀` of `2·max |rl z|` cells; no `row`.
2. Otherwise `sglob`, the triples, `sort` (width 3); for every run of equal `(wid, tag)`: `row`
   on the run's first request (its table at the current `a`, then `a := a'`), and
   `aOff+2z ↦ [aPtr, |rl z|]` for every request of the run (`rl` and the selected slots depend on
   `z` only through query and tag: `h2Q3NRte`, `h2Q3NOwnD`, `D.anchors`).
3. The record, `fr' = r'+7`; return `r'`.
Time `c·(h2Q3NSelWork+1)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## The objects of the select stage -/

/-- The objects of `H2Q3NKeys` with the record position `r₁` and its frontier `fr₁`. -/
structure H2Q3NKObj (C : MixCert) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) : Type 1 where
  o : H2Q3NObj C x hp
  ng : ℕ
  gdT : ℕ
  rOff : ℕ
  grp : ℕ
  gd : Fin ng → List ℤ
  rl : Fin (h2QReqs x hp) → List (Fin ng)
  rPtr : Fin (h2QReqs x hp) → ℕ
  r₁ : ℕ
  fr₁ : ℕ

namespace H2Q3NKObj

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)

/-- The `H2Q3NKeys` record of the objects at `r₁`. -/
def Rec (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage) (lim : Limits)
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  k.o.Rec Q Nb M ε ps lim hn source plan b hb mem live ∧ k.o.fr₀ ≤ k.r₁ ∧
    Seg mem k.r₁ [(k.fr₁ : ℤ),(k.o.r₀ : ℤ),(k.ng : ℤ),(k.gdT : ℤ),(k.rOff : ℤ),(k.grp : ℤ)] ∧
    oracleLightDenseSpan live k.r₁ 6 ∧ k.r₁+6 ≤ k.fr₁ ∧
    H2Q3SIn live 0 k.r₁ k.gdT (k.ng*(3+2*k.o.F)) ∧
    (∀ s, Seg mem (k.gdT+s.val*(3+2*k.o.F)) (k.gd s)) ∧
    (∀ s, (k.gd s).length = 3+2*k.o.F) ∧ (∀ s s' : Fin k.ng, s < s' → k.gd s < k.gd s') ∧
    H2Q3SIn live 0 k.r₁ k.rOff (2*h2QReqs x hp) ∧
    (∀ z, Seg mem (k.rOff+2*z.val) [(k.rPtr z : ℤ),((k.rl z).length : ℤ)] ∧
      Seg mem (k.rPtr z) ((k.rl z).map fun s => (s.val : ℤ)) ∧
      H2Q3SIn live 0 k.r₁ (k.rPtr z) (k.rl z).length ∧
      (k.rl z).Pairwise (· < ·) ∧ ∀ e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e) ∧
    (∀ s, ∃ z, s ∈ k.rl z) ∧
    (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    H2Q3NRecAt k.o k.gd mem live k.grp k.r₁

/-- The key count of record `s`, read from its record `[tag, entry, keys, descPtr, keyPtr]`. -/
def keysOf (mem : ℕ → ℤ) (s : Fin k.ng) : ℕ := (mem (k.grp+5*s.val+2)).toNat

open Classical in
/-- The rows of record `s`: the distinct query words among the requests routed to it (the tag is
the record's). -/
def rows (s : Fin k.ng) : ℕ :=
  ((Finset.univ.filter fun z => s ∈ k.rl z).image k.o.D.query).card

end H2Q3NKObj

/-- `H2Q3NKeys` is `Rec` for some objects. -/
theorem h2q3nsel_keys_iff {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} :
    H2Q3NKeys C Q Nb M ε ps lim x hp hn source plan b hb mem live r fr ↔
      ∃ k : H2Q3NKObj C x hp, k.r₁ = r ∧ k.fr₁ = fr ∧
        k.Rec Q Nb M ε ps lim hn source plan b hb mem live := by
  constructor
  · rintro ⟨o,ng,gdT,rOff,grp,gd,rl,rPtr,h⟩
    exact ⟨⟨o,ng,gdT,rOff,grp,gd,rl,rPtr,r,fr⟩,rfl,rfl,h⟩
  · rintro ⟨k,rfl,rfl,h⟩
    exact ⟨k.o,k.ng,k.gdT,k.rOff,k.grp,k.gd,k.rl,k.rPtr,h⟩

/-- The read-only inputs of every select procedure: the keys record of `k` (all below `k.fr₁`). -/
def H2Q3NKEnv (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live

/-! ## The per-unit test -/

/-- **The per-unit selection test** of a key `κ` of the group `(p, ω)` of one unit, for the unit
query word `q`: `κ` is an incidence key of `q` (`KeyInc`) and `ω` is the first eligible sampled
owner of its outside word. Decidable (finite data). -/
def h2Q3NUnitSel {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre)
    (ω q : Word U.n) (κ : UnitAct.RawKey U) : Prop :=
  A.KeyInc ρ p q κ ∧ A.firstOwner S p q κ.1 = some ω

instance {U : UnitSpec} (A : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : A.Sample) (p : A.Pre)
    (ω q : Word U.n) (κ : UnitAct.RawKey U) : Decidable (h2Q3NUnitSel A ρ S p ω q κ) :=
  Classical.dec _

/-! ## Memory formats -/

/-- The slot table of request `z` at `aPtr` (`2·|rl z|` cells): per `t` the pointer and length of
the selected slot list of record `(rl z)[t]`, the lists in `[lo, hi)` (as `H2Q3NSelAt`). -/
def H2Q3NRowAt {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp)) (aPtr lo hi : ℕ) : Prop :=
  oracleLightDenseSpan live aPtr (2*(k.rl z).length) ∧
  ∀ t : Fin (k.rl z).length, ∃ (kp : ℕ) (sl : List ℕ),
    Seg mem (aPtr+2*t.val) [(kp : ℤ),(sl.length : ℤ)] ∧
    Seg mem kp (sl.map fun κ => (κ : ℤ)) ∧ H2Q3SIn live lo hi kp sl.length ∧ sl.Nodup ∧
    ∀ κ, κ ∈ sl ↔ h2Q3NSelCond k.o k.gd k.rl mem k.grp z t κ

/-! ## Sizes and work -/

/-- Scratch of `utest`. -/
def h2Q3NUtestWs (n : ℕ) : ℕ := 8*(n+1)

/-- The sample-scan factor of one key slot: per unit, the list cap `5^n+25^n` (`H2Q3OSmpGood`)
plus one, times the per-word test `(n+1)(L+2)`; the largest over the partitions. -/
def h2Q3NScanW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  Finset.univ.sup fun τ : Fin o.T => ∑ f, (5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*
    5^((o.G.fam τ).U f).n+1)*(((o.G.fam τ).U f).n+1)*(o.L+2)

/-- The per-record setup of `row`: the digits and the contexts of all units. -/
def h2Q3NCtxW {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  (o.F+1)*((o.F+1)*(o.L+2)*(o.nmax+2)+(h2QSites x hp+o.L+2)^3)

/-- The work of `row` on request `z`. -/
def h2Q3NRowWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) : ℕ :=
  (k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
    ((k.rl z).map fun s => h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1).sum+1

/-- The output cells of `row` on request `z` (the slot lists). -/
def h2Q3NRowOut {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) (z : Fin (h2QReqs x hp)) : ℕ :=
  ((k.rl z).map fun s => k.keysOf mem s).sum

/-- The workspace of `row`: digits, unit contexts, consts scratch, unit query data, `utest`
scratch. -/
def h2Q3NRowWs {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3NObj C x hp) :
    ℕ :=
  o.F*(o.L+1)+o.F*h2Q3SCtxW o.L+(h2QSites x hp+o.L+8)+o.F*(2*h2QSites x hp)+
    h2Q3NUtestWs (h2QSites x hp)+16

/-- **The select work**: the request sort and the per-row setup; for `cols > 0`, per record and
row its contexts and its key slots times the scan factor (`Σ_s rows s·keys s` is the row–key
area of `h2Q3_rowKeyArea`, which needs `0 < cols`), for `cols = 0` the zero block (`≤ ng`); the
globals. -/
def h2Q3NSelWork {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) : ℕ :=
  (h2QReqs x hp+1)*(Nat.log 2 (h2QReqs x hp)+1)*(k.o.F+1)*(h2QSites x hp+1)*(k.o.nmax+2)+
    (if 0 < k.o.D.cols then ∑ s, k.rows s*(h2Q3NCtxW k.o+k.keysOf mem s*h2Q3NScanW k.o+1)
      else k.ng)+
    k.o.T*(h2QSites x hp+k.o.F+1)+1

/-- The select cells: record, `aOff`, triples and sort scratch, globals, row workspace, and the
slot tables of all rows. -/
def h2Q3NSelCells {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (k : H2Q3NKObj C x hp) (mem : ℕ → ℤ) : ℕ :=
  7+8*h2QReqs x hp+(10+k.o.T*k.o.F)+h2Q3NRowWs k.o+∑ s, k.keysOf mem s+
    ∑ s, k.rows s*(k.keysOf mem s+2)+2*(∑ z, (k.rl z).length)+16

/-! ## Linking -/

/-- Entry addresses of the select procedures (`consts`, `valid`, `ctx` are the reused samples
procedures). -/
structure H2Q3NSAddr where
  consts : ℕ
  valid : ℕ
  ctx : ℕ
  sort : ℕ
  sglob : ℕ
  cdig : ℕ
  qunit : ℕ
  utest : ℕ
  row : ℕ
  driver : ℕ

/-- The samples addresses of the reused procedures. -/
def H2Q3NSAddr.toS (A : H2Q3NSAddr) : H2Q3SAddr where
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

/-- A relocatable part of the select library (as `H2Q3MPart`). -/
structure H2Q3NSPart (m : ℕ) (own : H2Q3NSAddr → Fin m → ℕ)
    (Need Give : H2Q3NSAddr → Program → Prop) where
  lib : H2Q3NSAddr → Program
  len : ℕ
  hlen : ∀ A, (lib A).length = len
  ent : Fin m → ℕ
  spec : ∀ (A : H2Q3NSAddr) (P : Program) (base : ℕ), (∀ i, own A i = base+ent i) →
    Installed P base (lib A) → Need A P → Give A P

/-- A samples part as a select part, at the samples addresses `A.toS`. -/
def H2Q3SPart.toNS {m : ℕ} {own : H2Q3SAddr → Fin m → ℕ} {Need Give : H2Q3SAddr → Program → Prop}
    (X : H2Q3SPart m own Need Give) : H2Q3NSPart m (fun A => own A.toS) (fun A => Need A.toS)
      (fun A => Give A.toS) where
  lib A := X.lib A.toS
  len := X.len
  hlen A := X.hlen A.toS
  ent := X.ent
  spec A P base h hI hN := X.spec A.toS P base h hI hN

/-- A shared leaf as a select part. -/
def H2Q3NLeaf.toNS {Give : ℕ → Program → Prop} (X : H2Q3NLeaf Give) (sel : H2Q3NSAddr → ℕ) :
    H2Q3NSPart 1 (fun A _ => sel A) (fun _ _ => True) (fun A P => Give (sel A) P) where
  lib _ := X.lib
  len := X.lib.length
  hlen _ := rfl
  ent _ := X.ent
  spec A P base h hI _ := by
    have := h 0
    rw [this]
    exact X.spec P base hI

/-! ## Specifications of the procedures -/

/-- (S1) `sglob(r₁, g)`: the samples globals at `g` (`10+T·F` cells: the header and the unit sizes
`n` from the partition rows; the other tables are those of the record `r₀`). As marg's M1. -/
def H2Q3NSglobSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (g : ℕ), H2Q3NKEnv C Q Nb M ε ps lim k mem live → Std lim →
    d+2 ≤ lim.depth → k.fr₁ ≤ g → g+(10+k.o.T*k.o.F) ≤ lim.space →
    IMeets lim P A.sglob d [(k.r₁ : ℤ),(g : ℤ)] mem live (c*(k.o.T*(h2QSites x hp+k.o.F+1)+1))
      (fun _ μ' r' => SameOutside mem μ' g (10+k.o.T*k.o.F) ∧ live ⊆ r' ∧
        H2Q3SGlobAt C k.o.G k.o.sel k.o.NC μ' r' g (g+(10+k.o.T*k.o.F)))

/-- (S2) `cdig(g, τ, code, dg)`: the digits `h2Q3ClsOf code f d` at `dg+f·(L+1)+d` (the input of
the samples `ctx`), from `F, L, nmax` of the globals. Highest digit first, against the powers
`(nmax+1)^i` (built by multiplication), each digit by at most `nmax` subtractions: no division.
Writes only `[dg, dg+F·(L+1))`. -/
def H2Q3NCdigSpec (C : MixCert) (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hc : D.AnchorsCapped) {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G) (NC : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (g top : ℕ) (τ : Fin T) (code dg : ℕ),
    H2Q3SGlobAt C G sel NC μ r g top → code < NC → top ≤ dg →
    dg+F*((G.fam τ).L+1) ≤ lim.space → Std lim → d+2 ≤ lim.depth →
    ((NC*((G.fam τ).nmax+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P A.cdig d [(g : ℤ),(τ.val : ℤ),(code : ℤ),(dg : ℤ)] μ r
      (c*((F*((G.fam τ).L+1)+1)*((G.fam τ).nmax+2)))
      (fun _ μ' r' => SameOutside μ μ' dg (F*((G.fam τ).L+1)) ∧ r ⊆ r' ∧
        H2Q3SIn r' 0 (dg+F*((G.fam τ).L+1)) dg (F*((G.fam τ).L+1)) ∧
        ∀ (f : Fin F) (e : Fin ((G.fam τ).L+1)),
          μ' (dg+f.val*((G.fam τ).L+1)+e.val) = ((h2Q3ClsOf (G.fam τ) code f e : ℕ) : ℤ))

/-- (S3) `qunit(r₁, z, f, qa)`: the unit query data `H2Q3NQAt` of unit `f` of the picked
partition `tau z` at `qa` (`2·sites` cells reserved). The unit sites from the partition row
(`partTab`, `H2MGeomAt`) in increasing order, the letters from `qwTab` (`H2ADictNat`), the shell
indices copied from `sh` (`H2Q3OShellAt`). -/
def H2Q3NQunitSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp)) (f : Fin k.o.F) (qa : ℕ),
    H2Q3NKEnv C Q Nb M ε ps lim k mem live → Std lim → d+2 ≤ lim.depth → k.fr₁ ≤ qa →
    qa+2*h2QSites x hp ≤ lim.space →
    IMeets lim P A.qunit d [(k.r₁ : ℤ),(z.val : ℤ),(f.val : ℤ),(qa : ℤ)] mem live
      (c*((h2QSites x hp+1)*(k.o.nmax+2)))
      (fun _ μ' r' => SameOutside mem μ' qa (2*h2QSites x hp) ∧ live ⊆ r' ∧
        H2Q3NQAt ((k.o.G.fam (k.o.tau z)).U f) (k.o.G.qword (k.o.tau z) (k.o.D.query z) f) μ' r'
          qa (qa+2*h2QSites x hp))

/-- (S4) `utest(u, qa, sl, len, ω, kp, ws)`: the per-unit test. Reads the unit context at `u`
(`n, h, L, j, ρ, w`), the unit query data at `qa`, the sample list of the prefix (`len` codes at
`sl`), the owner word code `ω`, and the raw key words `[code κ.1, erased counts]` at `kp`. The key
fits `(p, ω)` and `p` is the query's prefix, so the erased mask is the union of the query's
shells `d < j` (`pshell_eq`). It returns `1` iff `h2Q3NUnitSel`:
* `KeyInc`: `h` private sites in `q`, `κ.1` keeps the letters of `q` off the erased mask, and
  `ρ_d` resolved sites in every shell `d ≥ j` (one pass over the decoded `κ.1`);
* the first word of the list that is `Eligible` for `κ.1` is `ω` (scan, decoded word by word).
Codes are decoded against the powers `5^i` by comparison (no division), in the scratch
`[ws, ws+h2Q3NUtestWs n)`. -/
def H2Q3NUtestSpec (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (U : UnitSpec) (Ac : UnitAct U) (ρ : Fin (U.L+1) → ℕ) (S : Ac.Sample)
    (p : Ac.Pre) (q ω : Word U.n) (κ : UnitAct.RawKey U) (μ : ℕ → ℤ) (r : Set ℤ)
    (u qa sl kp top ws : ℕ), H2Q3SUnitLim U lim d 2 → H2Q3SCtxAt U Ac ρ μ r u top →
    H2Q3SBnd U Ac ρ → H2Q3NQAt U q μ r qa top →
    Seg μ sl ((S p).map h2Q3SC) → H2Q3SIn r 0 top sl (S p).length →
    Seg μ kp (h2Q3RawKeyWords U κ) → H2Q3SIn r 0 top kp 2 →
    Ac.prefixIdx q = some p → Ac.KeyFits ρ p ω κ → top ≤ ws → ws+h2Q3NUtestWs U.n ≤ lim.space →
    IMeets lim P A.utest d [(u : ℤ),(qa : ℤ),(sl : ℤ),((S p).length : ℤ),h2Q3SC ω,(kp : ℤ),(ws : ℤ)]
      μ r (c*(((S p).length+1)*(U.n+1)*(U.L+2)))
      (fun ret μ' r' => (ret = 1 ↔ h2Q3NUnitSel Ac ρ S p ω q κ) ∧ (ret = 0 ∨ ret = 1) ∧
        SameOutside μ μ' ws (h2Q3NUtestWs U.n) ∧ r ⊆ r')

/-- (S5) `row(r₁, g, z, aPtr, a, w)`, for `0 < cols`: the slot table of request `z`
(`H2Q3NRowAt`) at `aPtr`, the slot lists allocated from `a` (returns the end `a'`), workspace
`[w, w+h2Q3NRowWs)`. Algorithm in the module doc. Correctness: per slot, `h2Q3N_selChar` (the
descriptor of a route record of `z` satisfies its hypotheses by `h2Q3NRte`; the slot words are a
`KeyFits` combination by `H2Q3NRecAt`; a `[-1, 0]` component is never selected); the class of
`code` by `h2Q3ClsOf (h2Q3ClsCode c) = c`. -/
def H2Q3NRowSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ) (ps : PlanStage)
    (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (k : H2Q3NKObj C x hp)
    (mem : ℕ → ℤ) (live : Set ℤ) (z : Fin (h2QReqs x hp)) (g top aPtr a w : ℕ),
    H2Q3NKEnv C Q Nb M ε ps lim k mem live → Std lim → d+8 ≤ lim.depth → 0 < k.o.D.cols →
    H2Q3SGlobAt C k.o.G k.o.sel k.o.NC mem live g top → k.fr₁ ≤ g → top ≤ aPtr →
    aPtr+2*(k.rl z).length ≤ a → a+h2Q3NRowOut k mem z ≤ w → w+h2Q3NRowWs k.o+h2Q3NRowOut k mem z ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    IMeets lim P A.row d [(k.r₁ : ℤ),(g : ℤ),(z.val : ℤ),(aPtr : ℤ),(a : ℤ),(w : ℤ)] mem live
      (c*h2Q3NRowWork k mem z)
      (fun ret μ' r' => ∃ a' : ℕ, ret = (a' : ℤ) ∧ a ≤ a' ∧ a' ≤ a+h2Q3NRowOut k mem z ∧
        SameOn (fun y => (y < aPtr ∨ aPtr+2*(k.rl z).length ≤ y) ∧
          (y < a ∨ w+h2Q3NRowWs k.o+h2Q3NRowOut k mem z ≤ y)) mem μ' ∧ live ⊆ r' ∧
        H2Q3NRowAt k μ' r' z aPtr a a')

/-- (S6) **The stage body** at `driver`, on the keys record `k` at `r₁`, `fr₁` (algorithm and
layout in the module doc). Cells below `fr₁` are unchanged (so `k.Rec` persists). Time
`c·(h2Q3NSelWork+1)`. Obligations: `H2Q3NSel` at `r'` (the `H2Q3NKeys` part by frame,
`H2Q3NSelAt` from the row tables; a request shares the table of its run's first request, since
its route list, anchors and owner descriptors agree; for `cols = 0` the lists are empty). -/
def H2Q3NSDriverSpec (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c : ℕ) (A : H2Q3NSAddr) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem : ℕ → ℤ) (live : Set ℤ) (k : H2Q3NKObj C x hp),
    k.Rec Q Nb M ε ps lim hn source plan b hb mem live → Std lim → d+9 ≤ lim.depth →
    k.fr₁+h2Q3NSelCells k mem ≤ lim.space →
    (((5^(h2QSites x hp+1) : ℕ) : ℤ) ≤ lim.word) →
    (0 < k.o.T → ((h2Q3SOwnW C*h2Q3SUnitWord (h2QSites x hp) k.o.L : ℕ) : ℤ) ≤ lim.word) →
    ((((x.n+h2QSites x hp+2)^2 : ℕ) : ℤ) ≤ lim.word) →
    ∃ body, P[A.driver]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (r' : ℕ),
        t ≤ c*(h2Q3NSelWork k mem+1) ∧
        OracleNativeInitializedExec lim P d body ⟨frame [(b : ℤ),(k.r₁ : ℤ),(k.fr₁ : ℤ)],mem⟩ out t
          live live' ∧
        out.loc 0 = (r' : ℤ) ∧ k.fr₁ ≤ r' ∧ r'+7 ≤ k.fr₁+h2Q3NSelCells k mem ∧
        out.mem r' = ((r'+7 : ℕ) : ℤ) ∧ ((r' : ℕ) : ℤ) ∈ live' ∧ (∀ z < k.fr₁, out.mem z = mem z) ∧
        H2Q3NSel C Q Nb M ε ps lim x hp hn source plan b hb out.mem live' r' (r'+7)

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
| `h2q3nlib_sort` | M | bottom-up merge sort of fixed-width records, lexicographic compare word by word; the result is `h2Q3NSorted` (sorted permutation, unique since equal records are identical) |
| `h2q3nlib_oglob` | S | marg's M1 `glob` on the samples record (the select S1 without its prelude) |
| `h2q3nlib_cdig` | S | the body of the select S2 (`H2Q3NCdigSpec C c A P` is `H2Q3NCdigL C c A.cdig P`) |
| `h2q3nlib_qunit` | S | the select S3 on the samples record |
| `h2q3nlib_prod` | M | odometer over the units, row by row (`h2Q3NProd`, last unit fastest) |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

set_option linter.unusedVariables false in
/-- (leaf, M) The record sort. -/
def h2q3nlib_sort.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3NLeaf (H2Q3NSortSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (leaf, S) The samples globals. -/
def h2q3nlib_oglob.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ, Nonempty (H2Q3NLeaf (H2Q3NOglobL C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (leaf, S) The class digits. -/
def h2q3nlib_cdig.stmt (C : MixCert) (_ : ∃ c : ℕ, Nonempty (H2Q3NLeaf (H2Q3NCdigL C c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (leaf, S) The unit query data. -/
def h2q3nlib_qunit.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ, Nonempty (H2Q3NLeaf (H2Q3NQunitL C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (leaf, M) The product writer. -/
def h2q3nlib_prod.stmt (_ : ∃ c : ℕ, Nonempty (H2Q3NLeaf (H2Q3NProdL c))) :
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
| part | size | notes |
|---|---|---|
| `h2q3nsel_s1_sglob` | S | copy of marg's M1 `glob` on the keys record (`r₁ → r₀`) |
| `h2q3nsel_s2_cdig` | S | powers `(nmax+1)^i`, digits by subtraction |
| `h2q3nsel_s3_qunit` | S | partition row scan, `qwTab` letters, `sh` copy |
| `h2q3nsel_s4_utest` | M | decode by comparison with `5^i`; `KeyInc` pass; `firstOwner` scan with the eligibility test of samples P2b (`Eligible`) on decoded words; erased mask = shells `< j` |
| `h2q3nsel_s5_row` | L | module doc of the Fmt; `h2Q3N_selChar` per slot; `h2Q3ClsOf (h2Q3ClsCode c) = c` |
| `h2q3nsel_s6_driver` | M | runs of `(wid, tag)` after `sort`; sharing of a run's table; `cols = 0` path; frames |
| `h2Q3N_selChar` | L | math: the per-unit test characterizes anchor selection |
| `h2q3nsel_cost` | L | math: regular-set cost via the inventory and `h2Q3_rowKeyArea` |
| `h2q3nsel_caps` | M | math: every-input caps |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-! ## Native parts -/

set_option linter.unusedVariables false in
/-- (S1, S) -/
def h2q3nsel_s1_sglob.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.sglob) (fun _ _ => True)
      (H2Q3NSglobSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S2, S) -/
def h2q3nsel_s2_cdig.stmt (C : MixCert) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.cdig) (fun _ _ => True) (H2Q3NCdigSpec C c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S3, S) -/
def h2q3nsel_s3_qunit.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.qunit) (fun _ _ => True)
      (H2Q3NQunitSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S4, M) -/
def h2q3nsel_s4_utest.stmt (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.utest) (fun _ _ => True) (H2Q3NUtestSpec c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S5, L) -/
def h2q3nsel_s5_row.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c7a c2 c3 c4 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.row)
      (fun A P => H2Q3SClassSpec C c7a A.toS P ∧ H2Q3NCdigSpec C c2 A P ∧
        H2Q3NQunitSpec C Q Nb M ε ps c3 A P ∧ H2Q3NUtestSpec c4 A P)
      (H2Q3NRowSpec C Q Nb M ε ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S6, M) -/
def h2q3nsel_s6_driver.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (c0 c1 c5 : ℕ) (_ : ∃ c : ℕ,
    Nonempty (H2Q3NSPart 1 (fun A _ => A.driver)
      (fun A P => H2Q3NSortSpec c0 A.sort P ∧ H2Q3NSglobSpec C Q Nb M ε ps c1 A P ∧
        H2Q3NRowSpec C Q Nb M ε ps c5 A P)
      (H2Q3NSDriverSpec C Q Nb M ε ps c))) :
    Prop := True

/-! ## Math parts -/

set_option linter.unusedVariables false in
/-- (selChar, math L) **The per-unit test characterizes anchor selection.** Let `c` be a valid
class of the picked partition of `z`, `p` the query's prefixes under `c`, `ω` any unit words, and
`κ` a key of the group `(c, p, ω)` (`KeyFits` per unit, `none` components allowed). Then some
anchor `β` of `z` has the owner descriptor of `(c, p, ω)` (tag `request z`) and raw keys `κ` iff
every component of `κ` is present and passes `h2Q3NUnitSel`.

Proof route (template `indexedCompressedOwnerSelector_true_iff_cappedAnchor`):
* (→) `G.anch` gives `GlobalInc`; the descriptor equation gives, by injectivity of
  `h2Q3ClsCode` (digits `< nmax+1`), of `Fin.val` and of `h2Q3WordCode` (letters `0..4`), the
  class `clsOf q (bw β) = c`, the prefix `p f` and `firstOwner … = some (ω f)`; `KeyInc` from
  `Inc` by `keyInc_iff`.
* (←) Per unit, realize `κ_f` by a word `b_f`: `κ_f.1` off the erased mask, `ρ_d = κ_f.2 d`
  resolved sites (any letters) in each erased shell `d < j` (`pshell_eq`, `ρ_d ≤ shellSize d` by
  `ValidCls`, `shell_card`); then `rawKey p b_f = κ_f` (the `d ≥ j` counts are `0` by `KeyFits`)
  and `Inc` by `keyInc_iff`. Glue the `b_f` along the partition (`H2MGeomAt`: every site lies in
  exactly one unit, `qword`/`bw` are restrictions): the glued word descends from `D.query z`
  and resolves `Σ_f Σ_d ρ = anchor` private sites (shells partition the private set), so it is
  `alignedAnchorCappedBase … key` for the key of its resolved sites (`hc`), an anchor; its
  class is `c`, so its owner descriptor is that of `(c, p, ω)`. -/
def h2Q3N_selChar.stmt (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) (e : o.D.I ≃ Fin (h2QSites x hp)) (mem : ℕ → ℤ) (live : Set ℤ)
    (geo fr : ℕ) (hgeo : H2MGeomAt o.G e mem live geo fr) (z : Fin (h2QReqs x hp))
    (c : (o.G.fam (o.tau z)).Cls) (hv : (o.G.fam (o.tau z)).ValidCls o.D.anchor c)
    (p : ∀ f, (o.act (o.tau z) c f).Pre)
    (hpre : ∀ f, (o.act (o.tau z) c f).prefixIdx (o.G.qword (o.tau z) (o.D.query z) f) = some (p f))
    (ω : ∀ f, Word ((o.G.fam (o.tau z)).U f).n)
    (κ : ∀ f, Option (UnitAct.RawKey ((o.G.fam (o.tau z)).U f)))
    (hκ : ∀ f κf, κ f = some κf →
      (o.act (o.tau z) c f).KeyFits ((o.G.fam (o.tau z)).clsρ c f) (p f) (ω f) κf) (_ :
    (∃ β ∈ o.D.anchors o.hc z,
      h2Q3NOwnD o z β = h2Q3NDescW o.F (o.D.request z) (o.tau z).val (h2Q3ClsCode _ c)
        (fun f => ((p f).val : ℤ)) (fun f => (h2Q3WordCode (ω f) : ℤ)) ∧
      ∀ f, κ f = some ((o.act (o.tau z) c f).rawKey (p f) (o.G.bw (o.tau z) β f))) ↔
    ∀ f, ∃ κf, κ f = some κf ∧
      h2Q3NUnitSel (o.act (o.tau z) c f) ((o.G.fam (o.tau z)).clsρ c f) (o.smp (o.tau z) c f)
        (p f) (ω f) (o.G.qword (o.tau z) (o.D.query z) f) κf) :
    Prop := True

set_option linter.unusedVariables false in
/-- (cost, math L) **The select work fits the clock on the regular set.** Route: on the regular
set (threshold `≥ max Q.N (max Nb M.N)`) the record gives the regular-set facts of `H2ADictedAt'`,
`H2Q3OPolGood`, `H2Q3OSmpGood`, so `hH.1` (`H2MOwnerCost`) gives `H2MInventory M` of the explicit
owner (with `hreq` from `H2ADictNat`). Every record `s` is a routed group `g` of it with
`keysOf s = O.keys g` (`H2Q3NRecAt`: the key list is `K g`) and `rows s = O.rows g`
(injectively), and `keys ≥ 1`, so the record sum is at most
`(Σ_g rows g·keys g)·(h2Q3NCtxW+h2Q3NScanW+1)`. The scan factor: `n_f ≤ |c|(2·mid/F+1)+2`
(`UnitMatches`, near-equal `h_f`), so `25^{n_f} ≤ C·Dm^{ε/13} ≤ C·Dm^{1/(5·10^11)}` by `hFε` and
`ε ≤ 10^{-11}`; the rest is `(sites+1)^c`; `h2Q3_rowKeyArea`. **`cols = 0` does not occur on the
regular set** (`H2MDictPack`: `0 < Dm^U/2 ≤ cols`, see `h2q3nkey_cost`), so the `else` branch of
`h2Q3NSelWork` is never charged there. The sort and per-request terms are `reqs·polylog`: the
envelope pays `reqs·n^{δ}` for `δ < h2EnvSlack` through its read term (see `h2q3ninc_cost`,
`h2Width_main`); `T ≤ n+sites+1` (`H2MGeoCap`), `nmax ≤ 11·mass+2` (`Sized`). -/
def h2q3nsel_cost.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (hH : H2Q3NHyp C Q M ε) (_ : ∃ K₁ N : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (k : H2Q3NKObj C x hp), k.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Regular N (foldedScratchOracleTask.pars x) →
      h2Q3NSelWork k mem ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (caps, math M) **Every-input caps.** The work, the cells and the word needs of the driver are
at most `polyBound s k pars`. Route: the guard (`h2Q3K_guard`, through the record's `H2QCtxOk`)
gives `sites = O(log n)`; `T·NC ≤ n+sites+1`, `L+1 ≤ |sizes|`, `F ≤ sites` (`H2MGeoCap`);
`n_f ≤ sites` (`H2MGeomAt`); `ng ≤ Σ|rl| ≤ polyBound 64 32 [n]`; `keysOf s ≤ 4^sites` (`H2Q3NRecAt`:
distinct `KeyFits` combinations, a key below `ω` is fixed by its unresolved sites); `rows ≤ reqs`. -/
def h2q3nsel_caps.stmt (C : MixCert) (Q : H2MDictReq) (Nb : ℕ) (M : H2MMenu) (ε : ℝ)
    (ps : PlanStage) (_ : ∃ s k : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
      (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
      (kk : H2Q3NKObj C x hp), kk.Rec Q Nb M ε ps lim hn source plan b hb mem live →
      h2Q3NSelWork kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      h2Q3NSelCells kk mem ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
      5^(h2QSites x hp+1) ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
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
# `h2Q3N_selChar`, geometry: the unit coordinates of a partition are a bijection of the sites
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nsm_geoEquiv {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (live : Set ℤ) (geo fr : ℕ) (hgeo : H2MGeomAt G e mem live geo fr)
    (τ : Fin T) :
    ∃ φ : (Σ f : Fin F, Fin ((G.fam τ).U f).n) ≃ Fin (h2QSites x hp),
      ∀ f j, (∀ w, G.qword τ w f j = w (e.symm (φ ⟨f, j⟩))) ∧
        ∀ β, G.bw τ β f j = β.val (e.symm (φ ⟨f, j⟩)) := by
  obtain ⟨L, nmax, partTab, pickTab, unitTab, -, -, -, -, hrow, hunit, -⟩ := hgeo
  classical
  have hι : ∀ (f : Fin F) (j : Fin ((G.fam τ).U f).n), ∃ i : Fin (h2QSites x hp),
      (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val)[j.val]?
        = some i.val ∧ (∀ w, G.qword τ w f j = w (e.symm i)) ∧
        ∀ β, G.bw τ β f j = β.val (e.symm i) := fun f j => (hunit τ f).2 j
  choose ι hι1 hι2 hι3 using hι
  let lst := fun f : Fin F => h2MUnitSites (h2QSites x hp)
    (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val
  have hmemlst : ∀ (f : Fin F) (i : ℕ), i ∈ lst f ↔
      i < h2QSites x hp ∧ mem (partTab+τ.val*h2QSites x hp+i) = (f.val : ℤ) := by
    intro f i
    simp [lst, h2MUnitSites, List.mem_filter, List.mem_range]
  have hnd : ∀ f, (lst f).Nodup := fun f => by
    simp only [lst, h2MUnitSites]
    exact (List.nodup_range).filter _
  have hinj : Function.Injective (fun a : (Σ f : Fin F, Fin ((G.fam τ).U f).n) => ι a.1 a.2) := by
    rintro ⟨f, j⟩ ⟨f', j'⟩ h
    simp only at h
    have h1 := hι1 f j
    have h2 := hι1 f' j'
    have m1 : (ι f j).val ∈ lst f := List.mem_of_getElem? h1
    have m2 : (ι f' j').val ∈ lst f' := List.mem_of_getElem? h2
    rw [h] at m1
    have e1 := ((hmemlst f _).mp m1).2
    have e2 := ((hmemlst f' _).mp m2).2
    have hff : f = f' := by
      apply Fin.ext
      have := e1.symm.trans e2
      exact_mod_cast this
    subst hff
    have : j.val = j'.val := by
      have hl : j.val < (lst f).length := by
        change j.val < (h2MUnitSites _ _ _).length
        rw [(hunit τ f).1]; exact j.isLt
      exact (List.getElem?_inj hl (hnd f)).mp (by rw [h1, h2, h])
    rw [Fin.ext this]
  have hsurj : Function.Surjective (fun a : (Σ f : Fin F, Fin ((G.fam τ).U f).n) => ι a.1 a.2) := by
    intro i
    obtain ⟨f, hf⟩ := hrow τ i
    have hm : i.val ∈ lst f := (hmemlst f _).mpr ⟨i.isLt, hf⟩
    obtain ⟨j, hj, hji⟩ := List.getElem_of_mem hm
    have hjn : j < ((G.fam τ).U f).n := by rw [← (hunit τ f).1]; exact hj
    refine ⟨⟨f, ⟨j, hjn⟩⟩, ?_⟩
    have h1 := hι1 f ⟨j, hjn⟩
    simp only at h1 ⊢
    have : (lst f)[j]? = some i.val := by rw [List.getElem?_eq_getElem hj, hji]
    rw [this] at h1
    exact Fin.ext (Option.some.inj h1).symm
  refine ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun f j => ⟨hι2 f j, hι3 f j⟩⟩

theorem h2q3nsm_flat_inj : ∀ (n : ℕ) (pv ωv pv' ωv' : Fin n → ℤ),
    (List.finRange n).flatMap (fun f => [pv f, ωv f]) =
      (List.finRange n).flatMap (fun f => [pv' f, ωv' f]) → pv = pv' ∧ ωv = ωv'
  | 0, pv, ωv, pv', ωv', _ => ⟨funext fun i => Fin.elim0 i, funext fun i => Fin.elim0 i⟩
  | n+1, pv, ωv, pv', ωv', h => by
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_cons, List.flatMap_map,
      List.flatMap_map] at h
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    obtain ⟨ih1, ih2⟩ := h2q3nsm_flat_inj n (fun i => pv i.succ) (fun i => ωv i.succ)
      (fun i => pv' i.succ) (fun i => ωv' i.succ) (by simpa [Function.comp_def] using h3)
    constructor
    · funext i
      refine Fin.cases h1 (fun i => ?_) i
      exact congrFun ih1 i
    · funext i
      refine Fin.cases h2 (fun i => ?_) i
      exact congrFun ih2 i

theorem h2q3nsm_descW_inj {F t t' τ τ' c c' : ℕ} {pv ωv pv' ωv' : Fin F → ℤ}
    (h : h2Q3NDescW F t τ c pv ωv = h2Q3NDescW F t' τ' c' pv' ωv') :
    t = t' ∧ τ = τ' ∧ c = c' ∧ pv = pv' ∧ ωv = ωv' := by
  unfold h2Q3NDescW at h
  simp only [List.cons_append, List.cons.injEq, List.nil_append] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨a, b⟩ := h2q3nsm_flat_inj F pv ωv pv' ωv' h4
  exact ⟨by exact_mod_cast h3, by exact_mod_cast h1, by exact_mod_cast h2, a, b⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_caps`: the key count of a record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

open Classical in
theorem h2q3nsm_keys_le {F : ℕ} (fam : UnitFam F) (A : ∀ f, UnitAct (fam.U f))
    (ρ : ∀ f, Fin ((fam.U f).L+1) → ℕ) (p : ∀ f, (A f).Pre) (ω : ∀ f, Word (fam.U f).n)
    (kl : List (List ℤ)) (hnd : kl.Nodup)
    (hmem : ∀ kw, kw ∈ kl ↔ ∃ k : ∀ f, Option (UnitAct.RawKey (fam.U f)),
      (∀ f κ, k f = some κ → (A f).KeyFits (ρ f) (p f) (ω f) κ) ∧
      kw = (List.finRange F).flatMap fun f => h2Q3NKeyW _ (k f)) :
    kl.length ≤ ∏ f, (2^(fam.U f).n+1) := by
  let Ψ : (∀ f, Option (UnitAct.RawKey (fam.U f))) → (∀ f, Option (Finset (Fin (fam.U f).n))) :=
    fun k f => (k f).map fun κ => Finset.univ.filter fun i => κ.1 i ≠ none
  have hΨ : ∀ k k' : ∀ f, Option (UnitAct.RawKey (fam.U f)),
      (∀ f κ, k f = some κ → (A f).KeyFits (ρ f) (p f) (ω f) κ) →
      (∀ f κ, k' f = some κ → (A f).KeyFits (ρ f) (p f) (ω f) κ) → Ψ k = Ψ k' → k = k' := by
    intro k k' hk hk' hΨk
    funext f
    have h1 := congrFun hΨk f
    simp only [Ψ] at h1
    rcases hkf : k f with _ | κ
    · rcases hkf' : k' f with _ | κ'
      · rfl
      · rw [hkf, hkf'] at h1; simp at h1
    · rcases hkf' : k' f with _ | κ'
      · rw [hkf, hkf'] at h1; simp at h1
      · rw [hkf, hkf'] at h1
        congr 1
        simp only [Option.map_some, Option.some.injEq] at h1
        have f1 := hk f κ hkf
        have f2 := hk' f κ' hkf'
        apply Prod.ext
        · funext i
          have hi := Finset.ext_iff.mp h1 i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          rcases h : κ.1 i with _ | l
          · rcases h' : κ'.1 i with _ | l'
            · rfl
            · exact absurd (hi.mpr (by rw [h']; simp)) (by rw [h]; simp)
          · rcases h' : κ'.1 i with _ | l'
            · exact absurd (hi.mp (by rw [h]; simp)) (by rw [h']; simp)
            · have a1 := f1.2.1 i l h
              have a2 := f2.2.1 i l' h'
              rw [a1] at a2
              exact congrArg some (Option.some.inj a2)
        · funext d
          apply Fin.ext
          by_cases hd : d.val < (A f).j
          · rw [f1.2.2.2.1 d hd, f2.2.2.2.1 d hd]
          · rw [f1.2.2.2.2 d (by omega), f2.2.2.2.2 d (by omega)]
  let W : (∀ f, Option (UnitAct.RawKey (fam.U f))) → List ℤ :=
    fun k => (List.finRange F).flatMap fun f => h2Q3NKeyW _ (k f)
  let ψ : List ℤ → (∀ f, Option (Finset (Fin (fam.U f).n))) := fun kw =>
    if h : ∃ k : ∀ f, Option (UnitAct.RawKey (fam.U f)),
      (∀ f κ, k f = some κ → (A f).KeyFits (ρ f) (p f) (ω f) κ) ∧ kw = W k then Ψ h.choose
    else fun _ => none
  have hinj : Set.InjOn ψ (kl.toFinset : Set (List ℤ)) := by
    intro kw hkw kw' hkw' he
    have h1 := (hmem kw).mp (by simpa using hkw)
    have h2 := (hmem kw').mp (by simpa using hkw')
    rw [show ψ kw = Ψ h1.choose from dif_pos h1, show ψ kw' = Ψ h2.choose from dif_pos h2] at he
    have := hΨ _ _ h1.choose_spec.1 h2.choose_spec.1 he
    rw [h1.choose_spec.2, h2.choose_spec.2, this]
  have hcard := Finset.card_le_card_of_injOn ψ (s := kl.toFinset) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
  rw [List.toFinset_card_of_nodup hnd] at hcard
  refine hcard.trans ?_
  rw [Finset.card_univ, Fintype.card_pi]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro f _
  rw [Fintype.card_option, Fintype.card_finset, Fintype.card_fin]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_caps`: the facts of the keys record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nsm_base_facts {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (o : H2Q3NObj C x hp)
    (h : o.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    0 < o.F ∧ H2MGeoCap C o.G ∧ 0 < o.T ∧
    (∀ τ, ∑ f, ((o.G.fam τ).U f).n = h2QSites x hp) ∧
    (∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax) := by
  obtain ⟨-, -, -, hB, -⟩ := h
  obtain ⟨-, hD, hLn, -⟩ := hB
  obtain ⟨hF, hNat, hCap, -, -⟩ := hD
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, -, -, hgeo⟩ := hNat
  refine ⟨hF, hCap, ?_, ?_, hLn⟩
  · by_contra hT
    have hT0 : o.T = 0 := Nat.eq_zero_of_not_pos hT
    have := o.G.pick (fun _ => none)
    rw [hT0] at this
    exact this.elim0
  · intro τ
    obtain ⟨φ, -⟩ := h2q3nsm_geoEquiv o.G e mem live geo _ hgeo τ
    have := Fintype.card_congr φ
    simpa using this


theorem h2q3nsm_keysOf_le {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) (s : Fin k.ng) :
    k.keysOf mem s ≤ 2^(2*h2QSites x hp) := by
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, -, -, hrec⟩ := h
  obtain ⟨hF, hcap, -, hsum, -⟩ := h2q3nsm_base_facts k.o ho
  obtain ⟨-, hs⟩ := hrec
  obtain ⟨t, τ, c, p, ω, keys, descPtr, keyPtr, kl, -, hseg, -, -, hlen, hnd, -, -, hkl⟩ := hs s
  have hk : k.keysOf mem s = keys := by
    unfold H2Q3NKObj.keysOf
    have := hseg 2 (by simp)
    simp at this
    rw [this]; simp
  rw [hk, ← hlen]
  have h1 := h2q3nsm_keys_le (k.o.G.fam τ) (fun f => k.o.act τ c f)
    (fun f => (k.o.G.fam τ).clsρ c f) p ω kl hnd hkl
  refine h1.trans ?_
  have h2 : ∏ f : Fin k.o.F, (2^((k.o.G.fam τ).U f).n+1) ≤ ∏ f : Fin k.o.F, 2^(((k.o.G.fam τ).U f).n+1) :=
    Finset.prod_le_prod' fun f _ => by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := ((k.o.G.fam τ).U f).n); omega
  refine h2.trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  apply Nat.pow_le_pow_right (by norm_num)
  rw [Finset.sum_add_distrib, hsum τ]
  simp
  have := hcap.1
  omega


open Classical in
theorem h2q3nsm_rows_sum {R ng : ℕ} {α : Type} (qy : Fin R → α) (rl : Fin R → List (Fin ng)) :
    ∑ s : Fin ng, ((Finset.univ.filter fun z => s ∈ rl z).image qy).card ≤ ∑ z, (rl z).length := by
  calc ∑ s : Fin ng, ((Finset.univ.filter fun z => s ∈ rl z).image qy).card
      ≤ ∑ s : Fin ng, (Finset.univ.filter fun z => s ∈ rl z).card :=
        Finset.sum_le_sum fun s _ => Finset.card_image_le
    _ = ∑ s : Fin ng, ∑ z : Fin R, if s ∈ rl z then 1 else 0 := by
        exact Finset.sum_congr rfl fun s _ => Finset.card_filter _ _
    _ = ∑ z : Fin R, ∑ s : Fin ng, if s ∈ rl z then 1 else 0 := Finset.sum_comm
    _ = ∑ z : Fin R, (Finset.univ.filter fun s => s ∈ rl z).card := by
        exact (Finset.sum_congr rfl fun z _ => (Finset.card_filter _ _).symm)
    _ ≤ ∑ z, (rl z).length := by
        refine Finset.sum_le_sum fun z _ => ?_
        calc (Finset.univ.filter fun s => s ∈ rl z).card = (rl z).toFinset.card := by
              congr 1; ext s; simp
          _ ≤ _ := List.toFinset_card_le _

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_caps`: the polynomial algebra `y ≤ 2^a·Q^b`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- `y ≤ 2^a·Q^b`. -/
def h2q3nsmPB (Q a b y : ℕ) : Prop := y ≤ 2^a*Q^b

theorem h2q3nsmPB_mul {Q a b a' b' y y' : ℕ} (h : h2q3nsmPB Q a b y) (h' : h2q3nsmPB Q a' b' y') :
    h2q3nsmPB Q (a+a') (b+b') (y*y') := by
  unfold h2q3nsmPB at *
  calc y*y' ≤ (2^a*Q^b)*(2^a'*Q^b') := Nat.mul_le_mul h h'
    _ = _ := by ring

theorem h2q3nsmPB_mono {Q a b a' b' y : ℕ} (hQ : 1 ≤ Q) (ha : a ≤ a') (hb : b ≤ b')
    (h : h2q3nsmPB Q a b y) : h2q3nsmPB Q a' b' y := by
  unfold h2q3nsmPB at *
  calc y ≤ 2^a*Q^b := h
    _ ≤ 2^a'*Q^b' := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) ha)
        (Nat.pow_le_pow_right hQ hb)

theorem h2q3nsmPB_add {Q a b y y' : ℕ} (h : h2q3nsmPB Q a b y) (h' : h2q3nsmPB Q a b y') :
    h2q3nsmPB Q (a+1) b (y+y') := by
  unfold h2q3nsmPB at *
  calc y+y' ≤ 2*(2^a*Q^b) := by omega
    _ = _ := by ring

theorem h2q3nsmPB_le {Q a b y y' : ℕ} (hy : y ≤ y') (h : h2q3nsmPB Q a b y') :
    h2q3nsmPB Q a b y := le_trans hy h

theorem h2q3nsmPB_pow {Q a b y : ℕ} (m : ℕ) (h : h2q3nsmPB Q a b y) :
    h2q3nsmPB Q (a*m) (b*m) (y^m) := by
  unfold h2q3nsmPB at *
  calc y^m ≤ (2^a*Q^b)^m := Nat.pow_le_pow_left h m
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]

theorem h2q3nsmPB_const {Q a y : ℕ} (h : y ≤ 2^a) (hQ : 1 ≤ Q) : h2q3nsmPB Q a 0 y := by
  unfold h2q3nsmPB
  simpa using h

theorem h2q3nsmPB_succ {Q a b y : ℕ} (hQ : 1 ≤ Q) (h : y ≤ 2^a*Q^b) :
    h2q3nsmPB Q (a+1) b (y+1) := by
  unfold h2q3nsmPB
  have : 0 < 2^a*Q^b := Nat.mul_pos (by positivity) (Nat.pow_pos hQ)
  calc y+1 ≤ 2*(2^a*Q^b) := by omega
    _ = _ := by ring

theorem h2q3nsmPB_poly (pars : List ℕ) (s k y : ℕ)
    (h : h2q3nsmPB (pars.map (·+1)).prod s k y) : y ≤ polyBound s k pars := h

theorem h2q3nsm_Q_pos (pars : List ℕ) : 1 ≤ (pars.map (·+1)).prod := by
  have : 0 < (pars.map (·+1)).prod := List.prod_pos fun a ha => by
    simp only [List.mem_map] at ha
    obtain ⟨b,-,rfl⟩ := ha
    omega
  exact this


section Prims

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)

theorem h2q3nsm_Q_ge :
    x.n+1 ≤ ((foldedScratchOracleTask.pars x).map (·+1)).prod ∧
    (x.s+1)*(x.p+1) ≤ ((foldedScratchOracleTask.pars x).map (·+1)).prod := by
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  rw [hu]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  have h1 : 1 ≤ (u+1)*((x.s+1)*(x.p+1)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : 1 ≤ (x.n+1) := by omega
  constructor
  · nlinarith
  · have : 1 ≤ (x.n+1)*(u+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc (x.s+1)*(x.p+1) = 1*((x.s+1)*(x.p+1)) := by ring
      _ ≤ ((x.n+1)*(u+1))*((x.s+1)*(x.p+1)) := Nat.mul_le_mul this le_rfl
      _ = _ := by ring

theorem h2q3nsm_pb_n :
    h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 1 1 (x.n+2) := by
  have := (h2q3nsm_Q_ge x).1
  unfold h2q3nsmPB
  have h1 : ((foldedScratchOracleTask.pars x).map (·+1)).prod^1 = ((foldedScratchOracleTask.pars x).map (·+1)).prod := pow_one _
  rw [h1]; omega

theorem h2q3nsm_pb_reqs :
    h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 9 5 (h2QReqs x hp+1) := by
  have h : h2QReqs x hp ≤ polyBound 8 5 (foldedScratchOracleTask.pars x) := by
    have := (h2q3cr_poly (foldedScratchOracleTask.pars x)).1
    rw [h2WidthMax_eq] at this
    exact this
  exact h2q3nsmPB_succ (h2q3nsm_Q_pos _) h

theorem h2q3nsm_pb_W (ℓ : ℕ) :
    h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12
      (h2Q3SW ℓ (h2QSites x hp)) := by
  have h1 := h2Q3S_W_le ℓ x hp
  have h2 := (h2q3nsm_Q_ge x).2
  unfold h2q3nsmPB
  refine h1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))

theorem h2q3nsm_pb_P (P : ℕ) (hP : P ≤ polyBound 64 32 [x.n]) :
    h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod 65 32 (P+1) :=
  h2q3nsmPB_succ (h2q3nsm_Q_pos _) (hP.trans (h2Q3_polyBound_n_le 64 32 x))

end Prims

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_caps`: arithmetic of the bounds
-/

namespace APSPResearch
namespace Frontier

noncomputable section

section

variable {W S ℓ : ℕ}

theorem h2q3nsm_two_pow5 (h2 : 2^S ≤ W) : 25^S ≤ W^5 := by
  calc 25^S ≤ 32^S := Nat.pow_le_pow_left (by norm_num) _
    _ = (2^S)^5 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ W^5 := Nat.pow_le_pow_left h2 _

/-- The unit context width. -/
theorem h2q3nsm_ctx_le (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) {n F L nmax : ℕ}
    (hF : F ≤ S) (hL : L+1 ≤ ℓ) (hnm : nmax+2 ≤ (n+2)*W) :
    (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3) ≤ (n+2)*W^8 := by
  have a1 : F+1 ≤ W := by omega
  have a2 : L+2 ≤ W := by omega
  have a3 : S+L+2 ≤ W^2 := by nlinarith
  have a4 : (F+1)*(L+2)*(nmax+2) ≤ W*W*((n+2)*W) := by gcongr
  have a5 : (S+L+2)^3 ≤ (W^2)^3 := by gcongr
  have a6 : (W^2)^3 = W^6 := by ring
  have a8 : W*W*((n+2)*W) = (n+2)*W^3 := by ring
  have a9 : W^3 ≤ W^6 := Nat.pow_le_pow_right (by omega) (by omega)
  have a10 : W^6 ≤ (n+2)*W^6 := Nat.le_mul_of_pos_left _ (by omega)
  have a11 : (n+2)*W^3 ≤ (n+2)*W^6 := Nat.mul_le_mul_left _ a9
  have a12 : 2*W^7 ≤ W^8 := by
    have : W^8 = W*W^7 := by ring
    rw [this]; exact Nat.mul_le_mul_right _ (by omega)
  have a13 : (F+1)*(L+2)*(nmax+2)+(S+L+2)^3 ≤ 2*((n+2)*W^6) := by
    rw [a6] at a5; omega
  calc (F+1)*((F+1)*(L+2)*(nmax+2)+(S+L+2)^3)
      ≤ W*(2*((n+2)*W^6)) := Nat.mul_le_mul a1 a13
    _ = (n+2)*(2*W^7) := by ring
    _ ≤ (n+2)*W^8 := Nat.mul_le_mul_left _ a12

/-- The scan factor of one unit. -/
theorem h2q3nsm_scan_unit (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W)
    {n L : ℕ} (hn : n ≤ S) (hL : L+1 ≤ ℓ) :
    (5^n+5^n*5^n+1)*(n+1)*(L+2) ≤ W^8 := by
  have b1 : 5^n ≤ 25^S := le_trans (Nat.pow_le_pow_left (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) hn)
  have b2 : 5^n*5^n ≤ 25^S := by
    rw [← mul_pow]; exact Nat.pow_le_pow_right (by norm_num) hn
  have b3 := h2q3nsm_two_pow5 h2
  have b4 : 1 ≤ 25^S := Nat.one_le_pow _ _ (by norm_num)
  have b5 : 5^n+5^n*5^n+1 ≤ 3*W^5 := by omega
  have b6 : n+1 ≤ W := by omega
  have b7 : L+2 ≤ W := by omega
  have b8 : 3 ≤ W := by omega
  calc (5^n+5^n*5^n+1)*(n+1)*(L+2) ≤ (3*W^5)*W*W := by gcongr
    _ = 3*W^7 := by ring
    _ ≤ W*W^7 := Nat.mul_le_mul_right _ b8
    _ = W^8 := by ring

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
# `h2q3nsel_caps`: the atoms
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

theorem h2q3nsm_ng_le {R ng : ℕ} (rl : Fin R → List (Fin ng)) (h : ∀ s : Fin ng, ∃ z, s ∈ rl z) :
    ng ≤ ∑ z, (rl z).length := by
  have h1 : (Finset.univ : Finset (Fin ng)) ⊆ Finset.univ.biUnion fun z => (rl z).toFinset := by
    intro s _
    obtain ⟨z, hz⟩ := h s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨z, hz⟩
  calc ng = (Finset.univ : Finset (Fin ng)).card := by simp
    _ ≤ (Finset.univ.biUnion fun z => (rl z).toFinset).card := Finset.card_le_card h1
    _ ≤ ∑ z, (rl z).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ z, (rl z).length := Finset.sum_le_sum fun z _ => List.toFinset_card_le _

/-- The atomic bounds of a keys record, with `W = h2Q3SW ℓ S`. -/
theorem h2q3nsm_atoms {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NKObj C x hp)
    (h : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    let S := h2QSites x hp
    let ℓ := C.g.sizes.length
    let W := h2Q3SW ℓ S
    0 < k.o.F ∧ k.o.F ≤ S ∧ 0 < k.o.T ∧ k.o.L+1 ≤ ℓ ∧ k.o.T ≤ x.n+S+1 ∧
    k.o.nmax+2 ≤ (x.n+2)*W ∧ (∀ τ f, ((k.o.G.fam τ).U f).n ≤ S) ∧
    k.ng ≤ ∑ z, (k.rl z).length ∧ (∑ z, (k.rl z).length) ≤ polyBound 64 32 [x.n] ∧
    (∑ s : Fin k.ng, k.rows s) ≤ ∑ z, (k.rl z).length ∧
    (∀ s, k.keysOf mem s ≤ 2^(2*S)) := by
  intro S ℓ W
  have hh := h
  obtain ⟨ho, -, -, -, -, -, -, -, -, -, -, hsurj, hP, -⟩ := h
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
  refine ⟨hF, hcap.1, hT, hLℓ, hT1, ?_, ?_, h2q3nsm_ng_le k.rl hsurj, hP, ?_, ?_⟩
  · calc k.o.nmax+2 ≤ x.n+S+2 := by omega
      _ ≤ (x.n+2)*(S+1) := by nlinarith
      _ ≤ (x.n+2)*W := Nat.mul_le_mul_left _ hW1
  · intro τ f
    have hs := hsum τ
    show _ ≤ h2QSites x hp
    rw [← hs]
    exact Finset.single_le_sum (f := fun f => ((k.o.G.fam τ).U f).n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ f)
  · exact h2q3nsm_rows_sum k.o.D.query k.rl
  · intro s
    refine (h2q3nsm_keysOf_le k hh s)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_caps`: the numeric bounds of the work and the cells
-/

namespace APSPResearch
namespace Frontier

noncomputable section

theorem h2q3nsm_work_num {ng : ℕ} (rows keys : Fin ng → ℕ)
    (n Rq P S F T nmax L ℓ W Ctx Scan : ℕ) (b : Prop) [Decidable b]
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S) (hL : L+1 ≤ ℓ)
    (hT : T ≤ n+S+1) (hnm : nmax+2 ≤ (n+2)*W) (hng : ng ≤ P) (hrows : ∑ s, rows s ≤ P)
    (hkeys : ∀ s, keys s ≤ 2^(2*S)) (hCtx : Ctx ≤ (n+2)*W^8) (hScan : Scan ≤ W^9) :
    (Rq+1)*(Nat.log 2 Rq+1)*(F+1)*(S+1)*(nmax+2) +
      (if b then ∑ s, rows s*(Ctx+keys s*Scan+1) else ng) + T*(S+F+1)+1 ≤
      (n+2)*(Rq+1)*(Rq+1)*(P+1)*W^14 := by
  set X := (n+2)*(Rq+1)*(Rq+1)*(P+1) with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rw [hX]; positivity)
  have hW1 : 1 ≤ W := by omega
  have hn1 : 1 ≤ n+2 := by omega
  have hlog : Nat.log 2 Rq ≤ Rq := Nat.log_le_self 2 Rq
  have hk2 : ∀ s, keys s ≤ W^2 := fun s => (hkeys s).trans (by
    rw [pow_mul']; exact Nat.pow_le_pow_left h2 _)
  -- a1
  have a1 : (Rq+1)*(Nat.log 2 Rq+1)*(F+1)*(S+1)*(nmax+2) ≤ X*W^3 := by
    have e1 : F+1 ≤ W := by omega
    calc (Rq+1)*(Nat.log 2 Rq+1)*(F+1)*(S+1)*(nmax+2)
        ≤ (Rq+1)*(Rq+1)*W*W*((n+2)*W) := by gcongr <;> omega
      _ = (n+2)*(Rq+1)*(Rq+1)*W^3 := by ring
      _ ≤ X*W^3 := by
        rw [hX]
        exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  -- a2
  have a2 : (if b then ∑ s, rows s*(Ctx+keys s*Scan+1) else ng) ≤ X*W^12 := by
    have hin : Ctx+W^2*W^9+1 ≤ (n+2)*W^12 := by
      have h1 : W^2*W^9 = W^11 := by ring
      have h2' : W^11 ≤ (n+2)*W^11 := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : (n+2)*W^8 ≤ (n+2)*W^11 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
      have h4 : 1 ≤ W^11 := Nat.one_le_pow _ _ hW1
      have h5 : 3*((n+2)*W^11) ≤ (n+2)*W^12 := by
        have : W^12 = W*W^11 := by ring
        rw [this]; nlinarith [Nat.zero_le (W^11), Nat.zero_le ((n+2)*W^11)]
      rw [h1]; omega
    have hP : P ≤ P+1 := by omega
    have hfin : P*((n+2)*W^12) ≤ X*W^12 := by
      calc P*((n+2)*W^12) = (n+2)*P*W^12 := by ring
        _ ≤ ((n+2)*(Rq+1)*(Rq+1)*(P+1))*W^12 := by
          refine Nat.mul_le_mul_right _ ?_
          have : 1 ≤ (Rq+1)*(Rq+1) := by nlinarith
          calc (n+2)*P ≤ (n+2)*(P+1) := Nat.mul_le_mul_left _ hP
            _ = (n+2)*(1*(P+1)) := by ring
            _ ≤ (n+2)*(((Rq+1)*(Rq+1))*(P+1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
            _ = _ := by ring
    split_ifs
    · calc ∑ s, rows s*(Ctx+keys s*Scan+1) ≤ ∑ s, rows s*((n+2)*W^12) := by
            refine Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ ?_
            calc Ctx+keys s*Scan+1 ≤ Ctx+W^2*W^9+1 := by
                  have := Nat.mul_le_mul (hk2 s) hScan
                  omega
              _ ≤ _ := hin
        _ = (∑ s, rows s)*((n+2)*W^12) := by rw [Finset.sum_mul]
        _ ≤ P*((n+2)*W^12) := Nat.mul_le_mul_right _ hrows
        _ ≤ _ := hfin
    · calc ng ≤ P := hng
        _ ≤ P*((n+2)*W^12) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
        _ ≤ _ := hfin
  -- a3
  have a3 : T*(S+F+1)+1 ≤ X*W^3 := by
    have hT' : T ≤ (n+2)*W := by nlinarith
    have : S+F+1 ≤ 2*W := by omega
    calc T*(S+F+1)+1 ≤ ((n+2)*W)*(2*W)+1 := by
          have := Nat.mul_le_mul hT' this; omega
      _ ≤ (n+2)*W^3 := by
          obtain ⟨a, ha⟩ : ∃ a, a = (n+2)*W*W := ⟨_, rfl⟩
          have ha1 : 1 ≤ a := by
            rw [ha]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          have e1 : ((n+2)*W)*(2*W)+1 = 2*a+1 := by rw [ha]; ring
          have e2 : (n+2)*W^3 = a*W := by rw [ha]; ring
          rw [e1, e2]
          have : a*128 ≤ a*W := Nat.mul_le_mul_left _ hW
          omega
      _ ≤ X*W^3 := by
          refine Nat.mul_le_mul_right _ ?_
          rw [hX]
          calc n+2 = (n+2)*1*1*1 := by ring
            _ ≤ _ := by gcongr <;> omega
  have e3 : X*W^3 ≤ X*W^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have e4 : 4*(X*W^12) ≤ X*W^14 := by
    have h4 : 4 ≤ W^2 := by
      calc 4 ≤ 128*128 := by norm_num
        _ ≤ W*W := Nat.mul_le_mul hW hW
        _ = W^2 := by ring
    have : X*W^14 = (X*W^12)*W^2 := by ring
    rw [this, mul_comm 4]
    exact Nat.mul_le_mul_left _ h4
  omega


theorem h2q3nsm_row_num (S F L ℓ W : ℕ) (hW : 128 ≤ W) (hS : S+1 ≤ W) (hl : ℓ+2 ≤ W)
    (hF : F ≤ S) (hL : L+1 ≤ ℓ) :
    F*(L+1)+F*(11+3*(L+1))+(S+L+8)+F*(2*S)+8*(S+1)+16 ≤ W^3 := by
  have a1 : F ≤ W := by omega
  have a2 : L+1 ≤ W := by omega
  have a3 : S ≤ W := by omega
  have b1 : F*(L+1) ≤ W*W := Nat.mul_le_mul a1 a2
  have b2 : F*(11+3*(L+1)) ≤ W*(11+3*W) := Nat.mul_le_mul a1 (by omega)
  have b3 : F*(2*S) ≤ W*(2*W) := Nat.mul_le_mul a1 (by omega)
  have c : 7*(W*W)+22*W ≤ W^3 := by
    have : W^3 = W*(W*W) := by ring
    rw [this]
    have h1 : 128*(W*W) ≤ W*(W*W) := Nat.mul_le_mul_right _ hW
    nlinarith
  nlinarith

theorem h2q3nsm_cells_num {ng : ℕ} (rows keys : Fin ng → ℕ)
    (n Rq P S F T W Row : ℕ) (hng : ng ≤ P)
    (hW : 128 ≤ W) (hS : S+1 ≤ W) (h2 : 2^S ≤ W) (hF : F ≤ S)
    (hT : T ≤ n+S+1) (hrows : ∑ s, rows s ≤ P)
    (hkeys : ∀ s, keys s ≤ 2^(2*S)) (hRow : Row ≤ W^3) :
    7+8*Rq+(10+T*F)+Row+∑ s, keys s+∑ s, rows s*(keys s+2)+2*P+16 ≤
      (n+2)*(Rq+1)*(Rq+1)*(P+1)*W^14 := by
  set X := (n+2)*(Rq+1)*(Rq+1)*(P+1) with hX
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr (by rw [hX]; positivity)
  have hW1 : 1 ≤ W := by omega
  have hk2 : ∀ s, keys s+2 ≤ W^2+2 := fun s => by
    have := (hkeys s).trans (by rw [pow_mul']; exact Nat.pow_le_pow_left h2 _ : 2^(2*S) ≤ W^2)
    omega
  have hsum : ∑ s, rows s*(keys s+2) ≤ P*(W^2+2) :=
    calc ∑ s, rows s*(keys s+2) ≤ ∑ s, rows s*(W^2+2) :=
          Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (hk2 s)
      _ = (∑ s, rows s)*(W^2+2) := by rw [Finset.sum_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ hrows
  have hsum2 : ∑ s, keys s ≤ P*(W^2+2) :=
    calc ∑ s, keys s ≤ ∑ s : Fin ng, (W^2+2) :=
          Finset.sum_le_sum fun s _ => by have := hk2 s; omega
      _ = ng*(W^2+2) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hng
  have hn : n+2 ≤ X := by
    rw [hX]
    calc n+2 = (n+2)*1*1*1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hRq : Rq+1 ≤ X := by
    rw [hX]
    calc Rq+1 = 1*(Rq+1)*1*1 := by ring
      _ ≤ _ := by gcongr <;> omega
  have hPP : P+1 ≤ X := by
    rw [hX]
    calc P+1 = 1*1*1*(P+1) := by ring
      _ ≤ _ := by gcongr <;> omega
  have hTF : T*F ≤ X*W^2 := by
    have : T ≤ X*W := by
      calc T ≤ n+S+1 := hT
        _ ≤ (n+2)*W := by nlinarith
        _ ≤ X*W := Nat.mul_le_mul_right _ hn
    calc T*F ≤ (X*W)*W := Nat.mul_le_mul this (by omega)
      _ = X*W^2 := by ring
  have hP2 : P*(W^2+2) ≤ X*W^3 := by
    have : W^2+2 ≤ W^3 := by
      have : W^3 = W*W^2 := by ring
      rw [this]; nlinarith
    exact Nat.mul_le_mul (by omega) this
  have hR8 : 8*Rq ≤ 8*X := by omega
  have e1 : X*W^2 ≤ X*W^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
  have e2 : X ≤ X*W^3 := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have e3 : W^3 ≤ X*W^3 := Nat.le_mul_of_pos_left _ (by omega)
  have e4 : 2*P+7+8*Rq+10+16 ≤ 41*(X*W^3) := by nlinarith
  have e5 : 41*(X*W^3) + 4*(X*W^3) ≤ X*W^14 := by
    have h1 : X*W^3 ≤ X*W^12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hW1 (by omega))
    have h4 : 45 ≤ W^2 := by
      calc 45 ≤ 128*128 := by norm_num
        _ ≤ W*W := Nat.mul_le_mul hW hW
        _ = W^2 := by ring
    have : X*W^14 = (X*W^12)*W^2 := by ring
    calc 41*(X*W^3)+4*(X*W^3) = 45*(X*W^3) := by ring
      _ ≤ 45*(X*W^12) := Nat.mul_le_mul_left _ h1
      _ ≤ (X*W^12)*W^2 := by rw [mul_comm 45]; exact Nat.mul_le_mul_left _ h4
      _ = _ := this.symm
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
# Proof of `h2q3nsel_caps`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

/-- The scan factor is at most `W^9`. -/
theorem h2q3nsm_scanW_le {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (o : H2Q3NObj C x hp) {W ℓ : ℕ} (hW : 128 ≤ W) (hS : h2QSites x hp+1 ≤ W) (hl : ℓ+2 ≤ W)
    (h2 : 2^(h2QSites x hp) ≤ W) (hF : o.F ≤ h2QSites x hp) (hL : o.L+1 ≤ ℓ)
    (hnS : ∀ τ f, ((o.G.fam τ).U f).n ≤ h2QSites x hp) :
    h2Q3NScanW o ≤ W^9 := by
  unfold h2Q3NScanW
  refine Finset.sup_le fun τ _ => ?_
  calc ∑ f, (5^((o.G.fam τ).U f).n+5^((o.G.fam τ).U f).n*5^((o.G.fam τ).U f).n+1)*
        (((o.G.fam τ).U f).n+1)*(o.L+2) ≤ ∑ _f : Fin o.F, W^8 :=
        Finset.sum_le_sum fun f _ => h2q3nsm_scan_unit hW hS hl h2 (hnS τ f) hL
    _ = o.F*W^8 := by simp
    _ ≤ W*W^8 := Nat.mul_le_mul (by omega) le_rfl
    _ = W^9 := by ring


theorem h2q3nsel_caps_done : stub_pi% @h2q3nsel_caps.stmt := by
  intro C Q Nb M ε ps
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ = C.g.sizes.length := ⟨_, rfl⟩
  obtain ⟨OW, hOW⟩ : ∃ OW, OW = h2Q3SOwnW C := ⟨_, rfl⟩
  refine ⟨200+OW+(ℓ+56)*(ℓ+40), 700+12*ℓ, ?_⟩
  intro lim x _ hp hn source plan b hb mem live kk hRec
  have hat := h2q3nsm_atoms kk hRec
  dsimp only at hat
  rw [← hℓ] at hat
  obtain ⟨hF0, hFS, hT0, hL, hT1, hnm, hnS, hng, hP, hrows, hkeys⟩ := hat
  obtain ⟨W, hWd⟩ : ∃ W, W = h2Q3SW ℓ (h2QSites x hp) := ⟨_, rfl⟩
  rw [← hWd] at hnm
  have hWe : W = 128*(ℓ+2)*2^(h2QSites x hp) := hWd
  have hW1 : 128 ≤ W := by rw [hWd]; exact h2Q3SW_ge _ _
  have hS1 : h2QSites x hp+1 ≤ W := by
    have h1 : h2QSites x hp < 2^(h2QSites x hp) := Nat.lt_two_pow_self
    have h2 : 2^(h2QSites x hp) ≤ 128*(ℓ+2)*2^(h2QSites x hp) :=
      Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
    rw [hWe]; omega
  have hl : ℓ+2 ≤ W := by
    have h1 : 1 ≤ 2^(h2QSites x hp) := Nat.one_le_two_pow
    rw [hWe]
    calc ℓ+2 ≤ 128*(ℓ+2) := by omega
      _ = 128*(ℓ+2)*1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  have h2 : 2^(h2QSites x hp) ≤ W := by
    rw [hWe]; exact Nat.le_mul_of_pos_left _ (by omega : 0 < 128*(ℓ+2))
  have hctx : h2Q3NCtxW kk.o ≤ (x.n+2)*W^8 := by
    unfold h2Q3NCtxW
    exact h2q3nsm_ctx_le hW1 hS1 hl hFS hL hnm
  have hscan : h2Q3NScanW kk.o ≤ W^9 :=
    h2q3nsm_scanW_le kk.o hW1 hS1 hl h2 hFS hL hnS
  have hk2 : ∀ s, kk.keysOf mem s ≤ 2^(2*h2QSites x hp) := hkeys
  have hwork : h2Q3NSelWork kk mem ≤
      (x.n+2)*(h2QReqs x hp+1)*(h2QReqs x hp+1)*((∑ z, (kk.rl z).length)+1)*W^14 := by
    unfold h2Q3NSelWork
    exact h2q3nsm_work_num (fun s => kk.rows s) (fun s => kk.keysOf mem s) x.n (h2QReqs x hp)
      _ (h2QSites x hp) kk.o.F kk.o.T kk.o.nmax kk.o.L ℓ W (h2Q3NCtxW kk.o) (h2Q3NScanW kk.o)
      (0 < kk.o.D.cols) hW1 hS1 hl h2 hFS hL hT1 hnm hng hrows hk2 hctx hscan
  have hrow : h2Q3NRowWs kk.o ≤ W^3 := by
    unfold h2Q3NRowWs h2Q3SCtxW h2Q3NUtestWs
    exact h2q3nsm_row_num (h2QSites x hp) kk.o.F kk.o.L ℓ W hW1 hS1 hl hFS hL
  have hcells : h2Q3NSelCells kk mem ≤
      (x.n+2)*(h2QReqs x hp+1)*(h2QReqs x hp+1)*((∑ z, (kk.rl z).length)+1)*W^14 := by
    unfold h2Q3NSelCells
    exact h2q3nsm_cells_num (fun s => kk.rows s) (fun s => kk.keysOf mem s) x.n (h2QReqs x hp)
      _ (h2QSites x hp) kk.o.F kk.o.T W (h2Q3NRowWs kk.o) hng hW1 hS1 h2 hFS hT1 hrows hk2 hrow
  -- the polynomial algebra
  have hQ := h2q3nsm_Q_pos (foldedScratchOracleTask.pars x)
  have pbn := h2q3nsm_pb_n x
  have pbR := h2q3nsm_pb_reqs x hp
  have pbP := h2q3nsm_pb_P x (∑ z, (kk.rl z).length) hP
  have pbW : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod (ℓ+56) 12 W := by
    rw [hWd]; exact h2q3nsm_pb_W x hp ℓ
  have pbZ := h2q3nsmPB_mul (h2q3nsmPB_mul (h2q3nsmPB_mul (h2q3nsmPB_mul pbn pbR) pbR) pbP)
    (h2q3nsmPB_pow 14 pbW)
  have hb40 : (ℓ+56)*40 ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
  have hb23 : (ℓ+56)*(ℓ+23) ≤ (ℓ+56)*(ℓ+40) := Nat.mul_le_mul_left _ (by omega)
  have hs1 : 1+9+9+65+(ℓ+56)*14 ≤ 200+OW+(ℓ+56)*(ℓ+40) := by omega
  have hk1 : 1+5+5+32+12*14 ≤ 700+12*ℓ := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hwork pbZ))
  · exact h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ hs1 hk1 (h2q3nsmPB_le hcells pbZ))
  · -- 5^(S+1)
    have h5 : 5^(h2QSites x hp+1) ≤ W^6 := by
      have h25 := h2q3nsm_two_pow5 h2
      have : 5^(h2QSites x hp) ≤ 25^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
      calc 5^(h2QSites x hp+1) = 5*5^(h2QSites x hp) := by ring
        _ ≤ W*W^5 := Nat.mul_le_mul (by omega) (this.trans h25)
        _ = W^6 := by ring
    have := h2q3nsmPB_pow 6 pbW
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h5 this))
    · omega
    · omega
  · intro hT
    have hL1 : kk.o.L+1 ≤ ℓ := hL
    let U₀ : UnitSpec := ⟨h2QSites x hp, 0, kk.o.L, fun _ => 0, rfl, fun _ _ _ => le_rfl, le_rfl,
      Nat.zero_le _⟩
    have hw : h2Q3SUnitWord (h2QSites x hp) kk.o.L ≤ W^(ℓ+23) := by
      rw [hWd]; exact h2Q3SW_word U₀ ℓ (h2QSites x hp) le_rfl hL1
    have hOW1 : h2Q3SOwnW C ≤ 2^OW := by
      rw [← hOW]; exact (Nat.lt_two_pow_self).le
    have pbO : h2q3nsmPB ((foldedScratchOracleTask.pars x).map (·+1)).prod OW 0
        (h2Q3SOwnW C) := by
      unfold h2q3nsmPB; simpa using hOW1
    have := h2q3nsmPB_mul pbO (h2q3nsmPB_pow (ℓ+23) pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_
      (h2q3nsmPB_le (Nat.mul_le_mul_left _ hw) this))
    · omega
    · omega
  · have e : (x.n+2)*(h2QSites x hp+1) = x.n*h2QSites x hp+x.n+2*h2QSites x hp+2 := by ring
    have e0 := Nat.zero_le (x.n*h2QSites x hp)
    have h7 : x.n+h2QSites x hp+2 ≤ (x.n+2)*(h2QSites x hp+1) := by omega
    have h8 : x.n+h2QSites x hp+2 ≤ (x.n+2)*W := h7.trans (Nat.mul_le_mul_left _ hS1)
    have h6 : (x.n+h2QSites x hp+2)^2 ≤ ((x.n+2)*W)^2 := Nat.pow_le_pow_left h8 2
    have := h2q3nsmPB_pow 2 (h2q3nsmPB_mul pbn pbW)
    refine h2q3nsmPB_poly _ _ _ _ (h2q3nsmPB_mono hQ ?_ ?_ (h2q3nsmPB_le h6 this))
    · omega
    · omega
end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2q3nsel_cost`: the records are routed groups of the explicit owner

The record-to-group injection of `h2Q3N_routesAt_done`, without the `select` tables (which the
keys record does not have).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem h2q3nsc_link {C : MixCert} {Q : H2MDictReq} {Nb : ℕ} {M : H2MMenu} {ε : ℝ}
    {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} (k : H2Q3NKObj C x hp)
    (hRec : k.Rec Q Nb M ε ps lim hn source plan b hb mem live) :
    ∃ hreq : ∀ z, k.o.D.request z < k.o.D.tags,
      ∃ gs : Fin k.ng → Fin (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).groups,
        Function.Injective gs ∧
        (∀ s, k.keysOf mem s = (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).keys (gs s)) ∧
        (∀ s, k.rows s ≤ (h2Q3Owner C k.o.G k.o.sel k.o.smp hreq k.o.entC).rows (gs s)) := by
  classical
  have hRec' := hRec
  obtain ⟨ho, hr0, hSeg, hspan, hr1, hgdIn, hgdSeg, hlen, hmono, hrOffIn, hrl, hall, hcnt, hrec⟩ :=
    hRec'
  obtain ⟨hreq, hsmp⟩ := h2q3nmr_ho_facts C Q Nb M ε ps lim hn source plan b hb mem live k.o ho
  refine ⟨hreq, ?_⟩
  have hR : ∀ z e, (∃ s ∈ k.rl z, k.gd s = e) ↔ h2Q3NRte k.o z e := fun z e => (hrl z).2.2.2.2 e
  choose τs cs hvs ps' ωs hωs ts keyss dPs kPs kls hgd hseg hdseg hdin hlen' hnd hflat hkin hkl hrt using
    h2q3nmr_sdata k.o hreq k.gd k.rl hR hall hrec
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
  have hgsinj : Function.Injective (fun s => Fintype.equivFin S.G (m s)) := fun s s' h =>
    hminj ((Fintype.equivFin S.G).injective h)
  have hdseg' : ∀ s, Seg mem (dPs s) ([((τs s).val : ℤ), (h2Q3ClsCode _ (cs s) : ℤ)] ++
      (List.finRange k.o.F).flatMap fun f => [(((ps' s) f).val : ℤ), (h2Q3WordCode ((ωs s) f) : ℤ)]) := by
    intro s
    have := hdseg s
    rw [hgd s] at this
    exact this
  have hok := fun s => h2q3nmr_descOK C k.o.G k.o.sel k.o.smp hreq k.o.entC (τs s) (cs s) (hvs s)
    (ps' s) (ωs s) (hωs s) (ts s) mem (dPs s) (kPs s) (kls s) (hdseg' s) (hnd s) (hflat s) (hkl s)
  choose eS hkeysS hdokS hidxS using hok
  refine ⟨fun s => Fintype.equivFin S.G (m s), hgsinj, fun s => ?_, fun s => ?_⟩
  · have hk : O.keys (Fintype.equivFin S.G (m s)) = keyss s := (hkeysS s).trans (hlen' s)
    rw [hk]
    unfold H2Q3NKObj.keysOf
    have := hseg s 2 (by simp)
    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this]; simp
  · unfold H2Q3NKObj.rows H2MOwner.rows
    refine Finset.card_le_card (Finset.image_subset_image fun z hz => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    refine (h2q3nmr_to_route S (h2Q3EntryFn C k.o.G k.o.sel k.o.smp hreq k.o.entC)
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
# H2 / Q3, c1' `jobs` tiles: base facts of the plan (positive blocks, `Σ counts = |stream|`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctb_tile_pos (M : H2MMenu) (a : SelectorArenaMenuAction) (ha : a ∈ M.tiles) :
    0 < a.rows ∧ 0 < a.cols ∧ 1 < a.inner := by
  have := List.forall₂_iff_get.mp M.hTiles
  obtain ⟨hl, hg⟩ := this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have h := hg i (by omega) hi
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hk : 1 < (M.entries.get ⟨i, by omega⟩).base.k := (M.entries.get ⟨i, by omega⟩).base.hk
  have hk' : (1 : ℝ) < ((M.entries.get ⟨i, by omega⟩).base.k : ℝ) := by exact_mod_cast hk
  have hin : (1 : ℝ) < ((M.tiles.get ⟨i, hi⟩).inner : ℝ) := by rw [h2]; exact hk'
  have hp5 : 0 < ((M.tiles.get ⟨i, hi⟩).rows : ℝ) := by
    rw [h5]; exact Real.rpow_pos_of_pos (by linarith) _
  have hp6 : 0 < ((M.tiles.get ⟨i, hi⟩).cols : ℝ) := by
    rw [h6]; exact Real.rpow_pos_of_pos (by linarith) _
  exact ⟨by exact_mod_cast hp5, by exact_mod_cast hp6, by exact_mod_cast hin⟩
theorem h2q3ctb_rows_pos (M : H2MMenu) (e : ℕ) : 0 < h2q3cjRows M e := by
  unfold h2q3cjRows
  cases h : M.tiles[e]? with
  | none => simp
  | some a => simpa using (h2q3ctb_tile_pos M a (List.mem_of_getElem? h)).1

theorem h2q3ctb_cols_pos (M : H2MMenu) (e : ℕ) : 0 < h2q3cjCols M e := by
  unfold h2q3cjCols
  cases h : M.tiles[e]? with
  | none => simp
  | some a => simpa using (h2q3ctb_tile_pos M a (List.mem_of_getElem? h)).2.1

section
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3ctb_R_pos (s : Fin I.ng) : 0 < h2q3cjR I M s :=
  pow_pos (h2q3ctb_rows_pos M _) _

theorem h2q3ctb_C_pos (s : Fin I.ng) : 0 < h2q3cjC I M s :=
  pow_pos (h2q3ctb_cols_pos M _) _

theorem h2q3ctb_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem h2q3ctb_sum_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem h2q3ctb_len_filter (p : ℕ → Bool) (L : ℕ) :
    ((List.range L).filter p).length = ∑ t ∈ Finset.range L, if p t then 1 else 0 := by
  induction L with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : p n <;> simp [h]

theorem h2q3ctb_div_lt_ceil {a len R : ℕ} (hR : 0 < R) (h : a < len) :
    a/R < (len+R-1)/R := by
  have h1 : (a/R+1)*R ≤ len+R-1 := by
    have := Nat.div_mul_le_self a R
    rw [Nat.add_mul]; omega
  exact (Nat.le_div_iff_mul_le hR).2 h1

theorem h2q3ctb_cnt_il
    (hrow : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) (hjob : ∀ z, I.D.job z < I.D.cols)
    (s : Fin I.ng) :
    ∑ rb ∈ Finset.range (h2q3cjNR I M s), ∑ cb ∈ Finset.range (h2q3cjNC I M s),
      h2q3cjCnt I M (s,rb,cb) = (I.il s).length := by
  have hR := h2q3ctb_R_pos I M s
  have hC := h2q3ctb_C_pos I M s
  unfold h2q3cjCnt h2q3cjIdx
  simp only [h2q3ctb_len_filter]
  rw [Finset.sum_congr rfl (fun rb _ => Finset.sum_comm), Finset.sum_comm]
  refine Eq.trans (Finset.sum_congr rfl (g := fun _ => 1) ?_) (by simp)
  intro t ht
  rw [Finset.mem_range] at ht
  obtain ⟨p, hpt⟩ : ∃ p, (I.il s)[t]? = some p := ⟨_, List.getElem?_eq_getElem ht⟩
  have hpm : p ∈ I.il s := List.mem_of_getElem? hpt
  have h1 := hrow s p hpm
  have h2 : p.2 / h2q3cjR I M s < h2q3cjNR I M s := by
    exact h2q3ctb_div_lt_ceil hR h1
  have h3 : I.D.job p.1 / h2q3cjC I M s < h2q3cjNC I M s :=
    h2q3ctb_div_lt_ceil hC (hjob p.1)
  simp only [hpt, Option.map_some, Option.getD_some, decide_eq_true_eq]
  rw [Finset.sum_eq_single (p.2 / h2q3cjR I M s)]
  · rw [Finset.sum_eq_single (I.D.job p.1 / h2q3cjC I M s)] <;> simp [h3]
    intro b _ hb; simp [Ne.symm hb]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_range.2 h2) h

theorem h2q3ctb_job_lt {M : H2MMenu} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}
    (h : I.At M ps lim hn source plan b hb mem live rr frr) : ∀ z, I.D.job z < I.D.cols := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, hD, -⟩, -⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, -, -, -, -, hA, -⟩ := hD
  obtain ⟨ctx, -, -, -, -, -, -, -, hj, -⟩ := hA
  exact fun z => (hj z).2

theorem h2q3ctb_row_lt {M : H2MMenu} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}
    (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length := by
  obtain ⟨-, -, -, -, -, hR⟩ := h
  intro s p hp
  exact (((hR.2.2 s).2.2.2.2.2.2.2.2.2.2.2 p hp).choose)

theorem h2q3ctb_cnt_sum
    (hrow : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) (hjob : ∀ z, I.D.job z < I.D.cols) :
    ((h2q3cjShapes I M).map (·.c)).sum = (h2q3cjF I).length := by
  have h2 : ((h2q3cjShapes I M).map (·.c)) = (h2q3cjJobs I M).map (h2q3cjCnt I M) := by
    simp [h2q3cjShapes, List.map_map, Function.comp_def, h2q3cjCnt]
  rw [h2]
  simp only [h2q3cjJobs, h2q3cjF, List.length_flatMap, List.length_map, List.map_flatMap,
    h2q3ctb_sum_flatMap, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [← h2q3ctb_cnt_il I M hrow hjob s, h2q3ctb_sum_range]
  refine Finset.sum_congr rfl fun rb _ => ?_
  rw [h2q3ctb_sum_range]; rfl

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
# H2 / Q3, c1' `jobs` tiles: plan math (block sizes dominate `keys^a`, ceiling division)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ctp_block_ge (k rows : ℕ) (a : ℝ) (ha : 0 ≤ a) (hk : 1 < k)
    (hr : (rows : ℝ) = (k : ℝ)^a) (keys : ℕ) :
    ⌊(keys : ℝ)^a⌋₊ ≤ rows^(Nat.log k keys+1) := by
  have h1 : keys < k^(Nat.log k keys+1) := Nat.lt_pow_succ_log_self hk keys
  set d := Nat.log k keys+1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have h2 : ((rows^d : ℕ) : ℝ) = (((k^d : ℕ) : ℝ))^a := by
    push_cast
    rw [hr, ← Real.rpow_mul_natCast hk0, mul_comm a, Real.rpow_natCast_mul hk0]
  have h3 : (keys : ℝ)^a ≤ ((rows^d : ℕ) : ℝ) := by
    rw [h2]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h1.le) ha
  have h4 : (⌊(keys : ℝ)^a⌋₊ : ℝ) ≤ (keys : ℝ)^a := Nat.floor_le (by positivity)
  exact_mod_cast h4.trans h3

theorem h2q3ctp_floor_pos (keys : ℕ) (hk : 0 < keys) (a : ℝ) (ha : 0 ≤ a) :
    0 < ⌊(keys : ℝ)^a⌋₊ := by
  apply Nat.floor_pos.2
  exact Real.one_le_rpow (by exact_mod_cast hk) ha

theorem h2q3ctp_ceil_le {l l' R R' : ℕ} (hl : l ≤ l') (hR' : 0 < R') (hR : R' ≤ R) :
    (l ⌈/⌉ R) ≤ (l' ⌈/⌉ R') := by
  have hR0 : 0 < R := lt_of_lt_of_le hR' hR
  have h1 : l' ≤ R' * (l' ⌈/⌉ R') := (ceilDiv_le_iff_le_mul hR').1 le_rfl
  apply (ceilDiv_le_iff_le_mul hR0).2
  calc l ≤ l' := hl
    _ ≤ R' * (l' ⌈/⌉ R') := h1
    _ ≤ R * (l' ⌈/⌉ R') := Nat.mul_le_mul_right _ hR

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' cost: the plan's job count and block tables (`h2q3cj_jobCount`, `h2q3cj_blkEnv`)

Per record `s` of group `g = gs s` with entry `π` (valid on the regular set):
* the grid `⌈|rw s|/R⌉·⌈cols/C⌉` is at most `⌈rows_g/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` (`⌊keys^a⌋ ≤ R`);
* `R+C ≤ 2·k^W·keys^W` (`rows, cols ≤ rank ≤ k^W` and `k^d ≤ k·keys`);
* the depth is at most `2·keys`.
Then `h2q3c_denseBase` (fuel `1`, resp. `2·k^W·keys^W`) and `h2q3cc_keysBase` bound the sums.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The tile of menu entry `π` and its shape facts. -/
theorem h2q3cc_tile (M : H2MMenu) (π : Fin M.entries.length) :
    ∃ t, M.tiles[π.val]? = some t ∧ t.rows = (M.entries.get π).base.i ∧
      t.inner = (M.entries.get π).base.k ∧ t.cols = (M.entries.get π).base.j ∧
      t.rank = (M.entries.get π).base.rank ∧
      (t.rows : ℝ) = (t.inner : ℝ)^(M.entries.get π).base.a ∧
      (t.cols : ℝ) = (t.inner : ℝ)^(M.entries.get π).base.b := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  have hn' : π.val < M.tiles.length := hl ▸ π.isLt
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hg π.val π.isLt hn'
  exact ⟨M.tiles[π.val], List.getElem?_eq_getElem hn', h1, h2, h3, h4, h5, h6⟩

/-- `X^(log_k keys+1) ≤ k^W·keys^W` when `X ≤ k^W`. -/
theorem h2q3cc_pow_le {k keys X : ℕ} (hk : 1 < k) (hkeys : 0 < keys) {W : ℝ} (hW : 0 ≤ W)
    (hX : (X : ℝ) ≤ (k : ℝ)^W) :
    ((X^(Nat.log k keys+1) : ℕ) : ℝ) ≤ (k : ℝ)^W*(keys : ℝ)^W := by
  set d := Nat.log k keys+1
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkd : k^d ≤ k*keys := by
    have := Nat.pow_log_le_self k (show keys ≠ 0 by omega)
    rw [show d = Nat.log k keys+1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ this
  have hkd' : ((k : ℝ)^d) ≤ (k : ℝ)*keys := by exact_mod_cast hkd
  push_cast
  calc (X : ℝ)^d ≤ ((k : ℝ)^W)^d := pow_le_pow_left₀ (Nat.cast_nonneg _) hX d
    _ = ((k : ℝ)^d)^W := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast ((k : ℝ)) d, ← Real.rpow_mul hk0,
          ← Real.rpow_mul hk0, mul_comm]
    _ ≤ ((k : ℝ)*keys)^W := Real.rpow_le_rpow (by positivity) hkd' hW
    _ = _ := Real.mul_rpow hk0 (Nat.cast_nonneg _)

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

/-- The facts of one record on the regular set. -/
theorem h2q3cc_rec (hReg : h2Regular M.N (foldedScratchOracleTask.pars x))
    (hInv : H2MInventory M I.O) (hrw : ∀ s, (I.rw s).length ≤ I.O.rows (I.gs s))
    (s : Fin I.ng) (π : Fin M.entries.length) (hπ : I.O.entry (I.gs s) = π.val) :
    0 < I.O.keys (I.gs s) ∧
    h2q3cjNR I M s*h2q3cjNC I M s ≤
      (I.O.rows (I.gs s) ⌈/⌉ ⌊(I.O.keys (I.gs s) : ℝ)^(M.entries.get π).base.a⌋₊)*
        (I.D.cols ⌈/⌉ ⌊(I.O.keys (I.gs s) : ℝ)^(M.entries.get π).base.b⌋₊) ∧
    ((h2q3cjR I M s : ℕ) : ℝ) ≤ ((M.entries.get π).base.k : ℝ)^(M.entries.get π).base.W*
      (I.O.keys (I.gs s) : ℝ)^(M.entries.get π).base.W ∧
    ((h2q3cjC I M s : ℕ) : ℝ) ≤ ((M.entries.get π).base.k : ℝ)^(M.entries.get π).base.W*
      (I.O.keys (I.gs s) : ℝ)^(M.entries.get π).base.W ∧
    h2q3cjDepth I M s ≤ 2*I.O.keys (I.gs s) := by
  set g := I.gs s with hg
  set e := M.entries.get π with he
  have hkpos : 0 < I.O.keys g := (((hInv hReg).2.1 π).1 g hπ).1
  obtain ⟨t, ht, hi, hk, hj, hrk, hr, hc⟩ := h2q3cc_tile M π
  rw [← he] at hi hk hj hrk hr hc
  have hk1 : 1 < t.inner := by rw [hk]; exact e.base.hk
  have hlt : π.val < M.tiles.length := (List.getElem?_eq_some_iff.mp ht).1
  have hen : h2q3cjEntry I M s = π.val := by
    unfold h2q3cjEntry h2Q3CEntry
    rw [← hg, hπ]
    simp [hlt]
  have htile : M.tiles[h2q3cjEntry I M s]? = some t := by rw [hen]; exact ht
  have hrows : h2q3cjRows M (h2q3cjEntry I M s) = t.rows := by
    unfold h2q3cjRows; rw [htile]; rfl
  have hcols : h2q3cjCols M (h2q3cjEntry I M s) = t.cols := by
    unfold h2q3cjCols; rw [htile]; rfl
  have hinn : h2q3cjInner M (h2q3cjEntry I M s) = t.inner := by
    unfold h2q3cjInner; rw [htile]; rfl
  have hdep : h2q3cjDepth I M s = Nat.log t.inner (I.O.keys g)+1 := by
    unfold h2q3cjDepth h2q3cjKeys; rw [hinn]
  have hRR : h2q3cjR I M s = t.rows^(Nat.log t.inner (I.O.keys g)+1) := by
    unfold h2q3cjR; rw [hrows, hdep]
  have hCC : h2q3cjC I M s = t.cols^(Nat.log t.inner (I.O.keys g)+1) := by
    unfold h2q3cjC; rw [hcols, hdep]
  have hNR : h2q3cjNR I M s ≤ (I.O.rows g ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.a⌋₊) := by
    have hge := h2q3ctp_block_ge t.inner t.rows e.base.a e.base.ha hk1 hr (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.a e.base.ha
    exact h2q3ctp_ceil_le (hrw s) hpos (hRR ▸ hge)
  have hNC : h2q3cjNC I M s ≤ (I.D.cols ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.b⌋₊) := by
    have hge := h2q3ctp_block_ge t.inner t.cols e.base.b e.base.hb hk1 hc (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.b e.base.hb
    exact h2q3ctp_ceil_le le_rfl hpos (hCC ▸ hge)
  have hW : 0 ≤ e.base.W := e.base.hW
  have hRank : (t.rank : ℝ) ≤ (t.inner : ℝ)^e.base.W := by
    rw [hrk, hk]; exact e.base.hRank
  have hin1 : 1 ≤ t.inner := by omega
  have hrowsR : (t.rows : ℝ) ≤ (t.inner : ℝ)^e.base.W := by
    have h1 : t.rows ≤ t.rank := by
      rw [hrk, hi]
      exact (Nat.le_mul_of_pos_right _ (by have := e.base.hk; omega)).trans e.base.hLeft
    exact (by exact_mod_cast h1 : (t.rows : ℝ) ≤ t.rank).trans hRank
  have hcolsR : (t.cols : ℝ) ≤ (t.inner : ℝ)^e.base.W := by
    have h1 : t.cols ≤ t.rank := by
      rw [hrk, hj]
      exact le_trans (Nat.le_mul_of_pos_left _ (by have := e.base.hk; omega)) e.base.hRight
    exact (by exact_mod_cast h1 : (t.cols : ℝ) ≤ t.rank).trans hRank
  refine ⟨hkpos, Nat.mul_le_mul hNR hNC, ?_, ?_, ?_⟩
  · rw [hRR, ← hk]; exact h2q3cc_pow_le hk1 hkpos hW hrowsR
  · rw [hCC, ← hk]; exact h2q3cc_pow_le hk1 hkpos hW hcolsR
  · rw [hdep]
    have := Nat.log_le_self t.inner (I.O.keys g)
    omega

/-- The number of jobs is the sum of the grids. -/
theorem h2q3cc_jobs_length :
    (h2q3cjJobs I M).length = ∑ s, h2q3cjNR I M s*h2q3cjNC I M s := by
  unfold h2q3cjJobs
  rw [List.length_flatMap, Fin.sum_univ_def]
  congr 1
  apply List.map_congr_left
  intro s _
  simp [List.length_flatMap]

end

/-- Injective reindexing: `Σ_s h (gs s) ≤ Σ_g h g`. -/
theorem h2q3cc_sum_inj {α β : Type*} [Fintype α] [Fintype β] {f : α → β}
    (hf : Function.Injective f) (h : β → ℕ) : ∑ s, h (f s) ≤ ∑ g, h g := by
  classical
  rw [← Finset.sum_image (f := h) (s := Finset.univ) (g := f) (fun a _ b _ hab => hf hab)]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The grid bound of a group under entry `π`. -/
def h2q3ccGrid (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (O : H2MOwner D) (g : Fin O.groups) (π : Fin M.entries.length) : ℕ :=
  (O.rows g ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.a⌋₊)*
    (D.cols ⌈/⌉ ⌊(O.keys g : ℝ)^(M.entries.get π).base.b⌋₊)

/-- `1 ≤ Dm^δ·keys^W` for a valid group. -/
theorem h2q3cc_one_le {x : OracleInst} (hp : 0 < x.p) {δ W : ℝ} (hδ : 0 ≤ δ) (hW : 0 ≤ W)
    {keys : ℕ} (hk : 0 < keys) :
    (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^δ*(keys : ℝ)^W := by
  have h1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^δ :=
    Real.one_le_rpow (one_le_pow₀ (by norm_num)) hδ
  have h2 : (1 : ℝ) ≤ (keys : ℝ)^W := Real.one_le_rpow (by exact_mod_cast hk) hW
  nlinarith

theorem h2q3cj_jobCount_done : stub_pi% @h2q3cj_jobCount.stmt := by
  intro M
  obtain ⟨K1,hK1,hD⟩ := h2q3c_denseBase M (fun _ => 1) (fun _ => zero_le_one)
  obtain ⟨K2,hK2,hKs⟩ := h2q3cc_keysBase M
  refine ⟨⌈K1+2*K2⌉₊, fun x _ hp I hReg hInv hinj hrw => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  let πg : Fin I.O.groups → Fin M.entries.length := fun g => ⟨I.O.entry g, hvalid g⟩
  have hrec := fun s => h2q3cc_rec I M hReg hInv hrw s (πg (I.gs s)) rfl
  have hJ : (h2q3cjJobs I M).length ≤ ∑ g, h2q3ccGrid M I.O g (πg g)*1 := by
    rw [h2q3cc_jobs_length]
    simp only [mul_one]
    exact (Finset.sum_le_sum fun s _ => (hrec s).2.1).trans
      (h2q3cc_sum_inj hinj (fun g => h2q3ccGrid M I.O g (πg g)))
  have hd : ∑ s, h2q3cjDepth I M s ≤ 2*∑ g, I.O.keys g := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun s _ => (hrec s).2.2.2.2).trans
      (h2q3cc_sum_inj hinj (fun g => 2*I.O.keys g))
  have h1 := hD x hp I.D I.O (fun g => h2q3ccGrid M I.O g (πg g)) (fun _ => 1) hReg hInv
    (fun g π hπ => by
      have e : πg g = π := Fin.ext hπ
      refine ⟨by rw [e]; exact le_rfl, ?_⟩
      have hk := ((hEnt π).1 g hπ).1
      have := h2q3cc_one_le hp (M.entries.get π).base.hδ.le (M.entries.get π).base.hW hk
      push_cast; linarith)
  have h2 := hKs x hp I.D I.O hReg hInv
  have hB := h2q3cc_base_le_env hReg
  have hB0 := h2q3cc_base_nonneg (foldedScratchOracleTask.pars x)
  have hc : K1+2*K2 ≤ (⌈K1+2*K2⌉₊ : ℝ) := Nat.le_ceil _
  have hJ' : ((h2q3cjJobs I M).length : ℝ) ≤ ((∑ g, h2q3ccGrid M I.O g (πg g)*1 : ℕ) : ℝ) := by
    exact_mod_cast hJ
  have hd' : ((∑ s, h2q3cjDepth I M s : ℕ) : ℝ) ≤ 2*((∑ g, I.O.keys g : ℕ) : ℝ) := by
    exact_mod_cast hd
  have : (((h2q3cjJobs I M).length+∑ s, h2q3cjDepth I M s : ℕ) : ℝ) ≤
      (⌈K1+2*K2⌉₊ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
    push_cast at hJ' hd' ⊢
    calc _ ≤ (K1+2*K2)*h2q3ccBase (foldedScratchOracleTask.pars x) := by
          push_cast at h1 h2; nlinarith
      _ ≤ (⌈K1+2*K2⌉₊ : ℝ)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) :=
          mul_le_mul hc hB hB0 (by positivity)
      _ ≤ _ := by nlinarith [(by positivity : (0 : ℝ) ≤ (⌈K1+2*K2⌉₊ : ℝ))]
  exact_mod_cast this

theorem h2q3cj_blkEnv_done : stub_pi% @h2q3cj_blkEnv.stmt := by
  intro M
  let F : ℕ → ℝ := fun i => ((M.entries[i]?).map fun e => 2*(e.base.k : ℝ)^e.base.W).getD 0
  have hF0 : ∀ i, 0 ≤ F i := by
    intro i
    simp only [F]
    cases M.entries[i]? with
    | none => simp
    | some e => simp only [Option.map_some, Option.getD_some]; positivity
  have hFπ : ∀ π : Fin M.entries.length,
      F π.val = 2*((M.entries.get π).base.k : ℝ)^(M.entries.get π).base.W := by
    intro π
    simp [F]
  obtain ⟨K1,hK1,hD⟩ := h2q3c_denseBase M F hF0
  refine ⟨⌈K1⌉₊, fun x _ hp I hReg hInv hinj hrw => ?_⟩
  obtain ⟨hvalid,hEnt,-⟩ := hInv hReg
  let πg : Fin I.O.groups → Fin M.entries.length := fun g => ⟨I.O.entry g, hvalid g⟩
  let fu : Fin I.O.groups → ℕ := fun g =>
    ⌊2*((M.entries.get (πg g)).base.k : ℝ)^(M.entries.get (πg g)).base.W*
      (I.O.keys g : ℝ)^(M.entries.get (πg g)).base.W⌋₊
  have hrec := fun s => h2q3cc_rec I M hReg hInv hrw s (πg (I.gs s)) rfl
  have hS : ∑ s ∈ Finset.univ.filter (fun s => 0 < h2q3cjNR I M s * h2q3cjNC I M s),
      (h2q3cjNR I M s * h2q3cjR I M s + h2q3cjNC I M s * h2q3cjC I M s) ≤
      ∑ g, h2q3ccGrid M I.O g (πg g)*fu g := by
    refine le_trans ?_ (h2q3cc_sum_inj hinj (fun g => h2q3ccGrid M I.O g (πg g)*fu g))
    refine le_trans (Finset.sum_le_sum fun s hs => ?_) (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
    have hpos := (Finset.mem_filter.1 hs).2
    obtain ⟨-,hG,hR,hC,-⟩ := hrec s
    have hNR : 1 ≤ h2q3cjNR I M s := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hNC : 1 ≤ h2q3cjNC I M s := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hRC : h2q3cjR I M s+h2q3cjC I M s ≤ fu (I.gs s) := by
      apply Nat.le_floor
      push_cast at hR hC ⊢
      linarith
    calc h2q3cjNR I M s * h2q3cjR I M s + h2q3cjNC I M s * h2q3cjC I M s
        ≤ (h2q3cjNR I M s * h2q3cjNC I M s)*(h2q3cjR I M s+h2q3cjC I M s) := by
          have := Nat.mul_le_mul_right (h2q3cjR I M s) (Nat.le_mul_of_pos_right (h2q3cjNR I M s) hNC)
          have := Nat.mul_le_mul_right (h2q3cjC I M s) (Nat.le_mul_of_pos_left (h2q3cjNC I M s) hNR)
          nlinarith
      _ ≤ h2q3ccGrid M I.O (I.gs s) (πg (I.gs s))*fu (I.gs s) := Nat.mul_le_mul hG hRC
  have h1 := hD x hp I.D I.O (fun g => h2q3ccGrid M I.O g (πg g)) fu hReg hInv
    (fun g π hπ => by
      have e : πg g = π := Fin.ext hπ
      refine ⟨by rw [e]; exact le_rfl, ?_⟩
      have hk := ((hEnt π).1 g hπ).1
      set ee := M.entries.get π
      have h0 : (0 : ℝ) ≤ 2*(ee.base.k : ℝ)^ee.base.W*(I.O.keys g : ℝ)^ee.base.W := by positivity
      have hfl : (fu g : ℝ) ≤ 2*(ee.base.k : ℝ)^ee.base.W*(I.O.keys g : ℝ)^ee.base.W := by
        simp only [fu, e]; exact Nat.floor_le h0
      have hD1 : (1 : ℝ) ≤ ((2 : ℝ)^(2*mid x hp : ℕ))^ee.base.δ :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) ee.base.hδ.le
      rw [hFπ π]
      calc (fu g : ℝ) ≤ 2*(ee.base.k : ℝ)^ee.base.W*(I.O.keys g : ℝ)^ee.base.W := hfl
        _ ≤ _ := by
          have : (0 : ℝ) ≤ 2*(ee.base.k : ℝ)^ee.base.W := by positivity
          have h3 : (0 : ℝ) ≤ (I.O.keys g : ℝ)^ee.base.W := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hD1 this])
  have hB := h2q3cc_base_le_env hReg
  have hB0 := h2q3cc_base_nonneg (foldedScratchOracleTask.pars x)
  have hc : K1 ≤ (⌈K1⌉₊ : ℝ) := Nat.le_ceil _
  have hS' := (Nat.cast_le (α := ℝ)).2 hS
  have : ((∑ s ∈ Finset.univ.filter (fun s => 0 < h2q3cjNR I M s * h2q3cjNC I M s),
      (h2q3cjNR I M s * h2q3cjR I M s + h2q3cjNC I M s * h2q3cjC I M s) : ℕ) : ℝ) ≤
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

namespace APSP.PriceCertificate.PriceTreeReplay
open Lean
open ActionReplay

open private continuous_actionBudgetExcess from Submission.M6 in
theorem checkDecoded_nearby_assignment_big (g : Geometry) (tree : ReplayTree)
    (accepted : checkDecoded g tree = true) (hbudgets : g.budgets.length = 3)
    (hc : 1 ≤ g.c) (hxi : 0 ≤ g.xi) (hs : g.sizes.sum = 1)
    (nonnegative : ∀ i : Fin g.sizes.length, 0 ≤ g.sizes.get i)
    (hv : 0 ≤ g.v) (hv' : g.v ≤ 1)
    {dim : ℕ} (unit : Fin dim) (B : ℚ) (hB : 0 ≤ B)
    (domain : Set (Fin dim → ℝ)) (hcompact : IsCompact domain)
    (project : (Fin dim → ℝ) → (Fin g.sizes.length → ℝ)) (hproject : Continuous project)
    (ε : ℝ) (hε : 0 < ε) (m : ℕ) :
    let H := Fintype.card (MenuAction g tree)
    let decode := (Fintype.equivFin (MenuAction g tree)).symm
    ∃ F : ℕ, 0 < F ∧ m ≤ F ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ (counts : Fin F → Fin dim → ℚ),
      (∀ f, counts f unit = 1) → (∀ f d, |counts f d| ≤ B) →
      meanPartCounts counts ∈ domain →
      ∀ ideal ∈ domain, (∀ d, |meanPartCounts counts d - ideal d| < ρ) →
      project ideal ∈ cappedProfiles
        (fun i : Fin g.sizes.length => (g.sizes.get i : ℝ)) (g.v : ℝ) →
      (∀ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        assignmentOK counts (fun a => (quota a : ℚ)/F) quota B assign →
        ∀ a, actionPartCounts counts quota assign a ∈ domain) →
      ∃ (quota : Fin H → ℕ) (assign : Fin F → Fin H),
        (∑ a, quota a = F) ∧
        chooseAssignment counts (fun a => (quota a : ℚ)/F) quota B = some assign ∧
        ∀ i, (∑ a, (quota a : ℝ)/F *
          actionBudgetExcess g (List.ofFn (project (actionPartCounts counts quota assign a)))
            (decode a).action i) ≤ ε := by
  dsimp only
  let H := Fintype.card (MenuAction g tree)
  let decode := (Fintype.equivFin (MenuAction g tree)).symm
  let cost (x : Fin dim → ℝ) (a : Fin H) (i : Fin 3) :=
    actionBudgetExcess g (List.ofFn (project x)) (decode a).action i
  obtain ⟨δ, hδ, hdiscrepancy⟩ := weighted_action_cost_discrepancy domain hcompact cost
    (fun a i => (continuous_actionBudgetExcess g _ (decode a).action i).comp hproject) ε hε
  let ρ := δ/4
  have hρ : 0 < ρ := by positivity
  obtain ⟨mp, hmp⟩ := exists_nat_gt ((H*dim : ℝ)*B/ρ)
  have hparts : (H*dim : ℝ)*B/ρ < ((max m mp : ℕ) : ℝ) :=
    hmp.trans_le (by exact_mod_cast le_max_right m mp)
  obtain ⟨F, hF, hFmin, hpolicy⟩ := checkDecoded_shell_assignment g tree accepted hbudgets
    hc hxi hs nonnegative hv hv' (max m mp)
  refine ⟨F, hF, (le_max_left m mp).trans hFmin, ρ, hρ, ?_⟩
  intro counts hunit hcounts _ ideal hideal hnear hfeasible hdomain
  obtain ⟨quota, hquota, hbudget, hassign⟩ := hpolicy _ hfeasible
  obtain ⟨assign, hfind⟩ := hassign dim counts unit B hunit hB hcounts
  have hok := chooseAssignment_sound counts _ quota B assign hfind
  have hscale : (H*dim : ℝ)*B/F < ρ := by
    apply (div_lt_iff₀ (by exact_mod_cast hF)).mpr
    have hFReal : ((max m mp : ℕ) : ℝ) ≤ F := by exact_mod_cast hFmin
    have hh := (div_lt_iff₀ hρ).mp (hparts.trans_le hFReal)
    simpa only [mul_comm ρ] using hh
  let weight (a : Fin H) : ℝ := (quota a : ℝ)/F
  have hn (a) : 0 ≤ weight a := by dsimp [weight]; positivity
  have hsW : ∑ a, weight a = 1 := by
    have hh : (∑ a, (quota a : ℝ)) = (F : ℝ) := by exact_mod_cast hquota
    change (∑ a : Fin H, (quota a : ℝ)/F) = 1
    rw [← Finset.sum_div, hh]
    exact div_self (by exact_mod_cast hF.ne')
  have herr (a : Fin H) (d : Fin dim) :
      |weight a * (actionPartCounts counts quota assign a d - ideal d)| < δ/2 := by
    have h₁ := (assignmentOK_weighted_discrepancy hF counts quota B hB assign hok a d).trans_lt hscale
    have hle : weight a ≤ 1 :=
      hsW ▸ Finset.single_le_sum (fun a _ => hn a) (Finset.mem_univ a)
    have h₂ : |weight a * (meanPartCounts counts d - ideal d)| < ρ := by
      rw [abs_mul, abs_of_nonneg (hn a)]
      exact (mul_le_of_le_one_left (abs_nonneg _) hle).trans_lt (hnear d)
    have h := abs_add_le
      (weight a * (actionPartCounts counts quota assign a d - meanPartCounts counts d))
      (weight a * (meanPartCounts counts d - ideal d))
    rw [← mul_add, sub_add_sub_cancel] at h
    linarith only [h, h₁, h₂, show ρ = δ/4 from rfl]
  refine ⟨quota, assign, hquota, hfind, fun i => ?_⟩
  have ha := (abs_le.mp (hdiscrepancy ideal hideal (actionPartCounts counts quota assign)
    (hdomain quota assign hok) weight hn hsW herr i)).2
  have hb := hbudget i
  change (∑ a, weight a * cost ideal a i) ≤ 0 at hb
  change (∑ a, weight a * cost (actionPartCounts counts quota assign a) a i) ≤ ε
  linarith only [ha, hb]

end APSP.PriceCertificate.PriceTreeReplay

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators

noncomputable section

set_option maxHeartbeats 2000000 in
theorem h2Mix_policy_big_done : stub_pi% @h2Mix_policy_big.stmt := by
  intro C ε hε m
  have hbudgets : C.g.budgets.length = 3 := by rw [C.hbudgets]; rfl
  let project (p : Fin (C.g.sizes.length+1) → ℝ) (d : Fin C.g.sizes.length) := p d.succ
  let B : ℚ := 1
  let box : Set (Fin (C.g.sizes.length+1) → ℝ) := Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ))
  obtain ⟨F, hF, hmF, ρ, hρ, policy⟩ := PriceTreeReplay.checkDecoded_nearby_assignment_big C.g C.tree
    C.accepted hbudgets C.hc C.hxi C.hs C.nonneg C.hv C.hv' (0 : Fin (C.g.sizes.length+1)) B
    (by norm_num [B]) box isCompact_Icc project
    (continuous_pi fun d => continuous_apply d.succ) ε hε m
  have hsizeSum : ∑ d, (C.g.sizes.get d : ℝ) = 1 := by
    rw [← Rat.cast_sum, ← List.sum_ofFn, List.ofFn_get, C.hs, Rat.cast_one]
  have hsize (d) : 0 ≤ (C.g.sizes.get d : ℝ) := Rat.cast_nonneg.mpr (C.nonneg d)
  have hsizeOne (d) : (C.g.sizes.get d : ℝ) ≤ 1 := hsizeSum ▸
    Finset.single_le_sum (fun u _ => hsize u) (Finset.mem_univ d)
  have hv0 : (0:ℝ) ≤ C.g.v := Rat.cast_nonneg.mpr C.hv
  have hv1 : (C.g.v : ℝ) ≤ 1 := by exact_mod_cast C.hv'
  have hFr : (0:ℝ) < F := by exact_mod_cast hF
  -- the menu is nonempty: run the lemma on constant counts `v·sizes`
  have hne : Nonempty (PriceTreeReplay.MenuAction C.g C.tree) := by
    let z : Fin C.g.sizes.length → ℚ := fun j => C.g.v * C.g.sizes.get j
    let counts : Fin F → Fin (C.g.sizes.length+1) → ℚ := fun _ => Fin.cases 1 z
    have hcz : ∀ f j, |counts f j| ≤ B := by
      intro f j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [counts, B]
      · have h0 : (0:ℚ) ≤ C.g.v * C.g.sizes.get j := mul_nonneg C.hv (C.nonneg j)
        have hs1 : C.g.sizes.get j ≤ 1 := by exact_mod_cast hsizeOne j
        have h1 : C.g.v * C.g.sizes.get j ≤ 1 := by nlinarith [C.hv', C.nonneg j]
        simp only [counts, z, Fin.cases_succ, B]
        rw [abs_of_nonneg h0]
        exact h1
    have hmean : ∀ j, meanPartCounts counts j = ((Fin.cases 1 z j : ℚ) : ℝ) := by
      intro j
      simp only [meanPartCounts, counts, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    have hbm := meanPartCounts_mem_box hF counts B hcz
    have hcapz : project (meanPartCounts counts) ∈
        cappedProfiles (fun i : Fin C.g.sizes.length => (C.g.sizes.get i : ℝ)) (C.g.v : ℝ) := by
      refine ⟨⟨fun d => ?_, fun d => ?_⟩, ?_⟩
      · change 0 ≤ meanPartCounts counts d.succ
        rw [hmean]
        simp only [Fin.cases_succ, z]
        push_cast
        exact mul_nonneg hv0 (hsize d)
      · change meanPartCounts counts d.succ ≤ (C.g.sizes.get d : ℝ)
        rw [hmean]
        simp only [Fin.cases_succ, z]
        push_cast
        nlinarith [hsize d]
      · change ∑ d : Fin C.g.sizes.length, meanPartCounts counts d.succ = (C.g.v : ℝ)
        simp only [hmean, Fin.cases_succ, z]
        push_cast
        rw [← Finset.mul_sum, hsizeSum, mul_one]
    obtain ⟨quota, assign, -, -, -⟩ := policy counts (fun _ => rfl) hcz hbm
      (meanPartCounts counts) hbm (fun d => by simpa using hρ) hcapz
      (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hcz assign hok a)
    exact ⟨(Fintype.equivFin _).symm (assign ⟨0, hF⟩)⟩
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((3*(C.g.sizes.length : ℝ)+5)/ρ)
  refine ⟨F, hmF, hF, N0+1, ?_⟩
  intro fam anchor hN hM
  have hL : fam.L + 1 = C.g.sizes.length := hM.1
  have hanc := hM.2.2.1
  have hspread := hM.2.2.2.2
  let decode := (Fintype.equivFin (PriceTreeReplay.MenuAction C.g C.tree)).symm
  let idx (j : Fin C.g.sizes.length) : Fin (fam.L+1) := Fin.cast hL.symm j
  have hcap (f) (j) : ((fam.U f).shellSize (fam.sh f (idx j)) : ℝ) ≤
      (C.g.sizes.get j : ℝ) * (fam.U f).h + 1 := mixPolicy_shellSize_cap C fam anchor hM f j
  have hNr : (0:ℝ) < ((N0+1 : ℕ) : ℝ) := by positivity
  have hhN (f) : ((N0+1 : ℕ) : ℝ) ≤ ((fam.U f).h : ℝ) := by exact_mod_cast hN f
  have hhpos (f) : (0:ℝ) < ((fam.U f).h : ℝ) := hNr.trans_le (hhN f)
  have key : ∀ c : fam.Cls, ∃ s : Fin F → PriceTreeReplay.MenuAction C.g C.tree,
      fam.ValidCls anchor c → PolicyGood C fam s c ε := by
    intro c
    by_cases hc : fam.ValidCls anchor c
    swap
    · exact ⟨fun _ => Classical.arbitrary _, fun h => (hc h).elim⟩
    let counts : Fin F → Fin (C.g.sizes.length+1) → ℚ :=
      fun f => Fin.cases 1 (fun j => ((c f (idx j) : ℕ) : ℚ)/(fam.U f).h)
    have hcf (f) (j : Fin C.g.sizes.length) :
        ((c f (idx j) : ℕ) : ℝ) ≤ (fam.U f).shellSize (fam.sh f (idx j)) := by
      have := hc.2 f (fam.sh f (idx j))
      exact_mod_cast this
    have hle_h (f) (j) : ((c f (idx j) : ℕ) : ℝ) ≤ ((fam.U f).h : ℝ) :=
      (hcf f j).trans (by exact_mod_cast mixPolicy_shellSize_le _ _)
    have hcnt (f) (j : Fin C.g.sizes.length) :
        ((counts f j.succ : ℚ) : ℝ) = ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ) := by
      simp [counts]
    have hcz : ∀ f j, |counts f j| ≤ B := by
      intro f j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [counts, B]
      · have : |((counts f j.succ : ℚ) : ℝ)| ≤ 1 := by
          rw [hcnt f j, abs_of_nonneg (by positivity), div_le_one (hhpos f)]
          exact hle_h f j
        exact_mod_cast this
    have hbm := meanPartCounts_mem_box hF counts B hcz
    let prof (j : Fin C.g.sizes.length) : ℝ := meanPartCounts counts j.succ
    have hprof (j) : prof j = (∑ f, ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ))/F := by
      simp only [prof, meanPartCounts, hcnt]
    have hprof0 (j) : 0 ≤ prof j := by rw [hprof]; positivity
    obtain ⟨z, hz, hrepair⟩ := cappedProfiles_repair (fun d => (C.g.sizes.get d : ℝ)) prof
      (C.g.v : ℝ) hsize hprof0 hv0 (hsizeSum ▸ hv1)
    have hpcap (j) : max 0 (prof j - C.g.sizes.get j) ≤ 1/((N0+1 : ℕ) : ℝ) := by
      refine max_le (by positivity) ?_
      rw [hprof, sub_le_iff_le_add, div_le_iff₀ hFr]
      calc ∑ f, ((c f (idx j) : ℕ) : ℝ) / ((fam.U f).h : ℝ)
          ≤ ∑ _f : Fin F, (1/((N0+1 : ℕ) : ℝ) + C.g.sizes.get j) := by
            refine Finset.sum_le_sum fun f _ => ?_
            rw [div_le_iff₀ (hhpos f), add_mul]
            have h1 := (hcf f j).trans (hcap f j)
            have h2 : 1 ≤ (1/((N0+1:ℕ):ℝ)) * ((fam.U f).h : ℝ) := by
              rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hNr, one_mul]
              exact hhN f
            linarith
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    -- the resolved mass of the mean
    have ha (f) : (∑ j, ((c f (idx j) : ℕ) : ℝ)) = ((∑ d', fam.clsρ c f d' : ℕ) : ℝ) := by
      push_cast
      exact Fintype.sum_equiv (finCongr (by rw [fam.hL f, hL])) _ _ (fun j => rfl)
    have hA : (∑ f, ∑ j, ((c f (idx j) : ℕ) : ℝ)) = (anchor : ℝ) := by
      simp only [ha]
      rw [← Nat.cast_sum]
      exact_mod_cast hc.1
    have hmassR : (fam.mass : ℝ) = ∑ f, ((fam.U f).h : ℝ) := by
      simp [Mix.UnitFam.mass]
    have hest := mixPolicy_mass_est hF (fun f => ((fam.U f).h : ℝ))
      (fun f => ∑ j, ((c f (idx j) : ℕ) : ℝ)) ((N0+1 : ℕ) : ℝ) (C.g.sizes.length : ℝ)
      (C.g.v : ℝ) hNr (by positivity) hhN
      (fun f f' => by exact_mod_cast hspread f f') (fun f => by positivity)
      (fun f => by
        calc (∑ j, ((c f (idx j) : ℕ) : ℝ)) ≤ ∑ _j : Fin C.g.sizes.length, ((fam.U f).h : ℝ) :=
              Finset.sum_le_sum fun j _ => hle_h f j
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      (by rw [hA, ← hmassR]; exact hanc)
    have hsumprof : ∑ j, prof j =
        (∑ f, (∑ j, ((c f (idx j) : ℕ) : ℝ)) / ((fam.U f).h : ℝ))/F := by
      simp only [hprof]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.sum_div]
    have hdist : (∑ d, |z d - prof d|) < ρ := by
      have hsum2 : (∑ d, max 0 (prof d - C.g.sizes.get d)) ≤
          (C.g.sizes.length : ℝ)*(1/((N0+1 : ℕ) : ℝ)) := by
        simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin C.g.sizes.length)))
          (fun d _ => hpcap d)
      have hN0' : (3*(C.g.sizes.length : ℝ)+5) < ρ*((N0+1 : ℕ) : ℝ) := by
        have := (div_lt_iff₀ hρ).mp hN0
        push_cast
        nlinarith
      calc _ ≤ |(C.g.v : ℝ) - ∑ d, prof d| + 2 * ∑ d, max 0 (prof d - C.g.sizes.get d) := hrepair
        _ ≤ ((C.g.sizes.length : ℝ)+2)/((N0+1 : ℕ) : ℝ) +
            2*((C.g.sizes.length : ℝ)*(1/((N0+1 : ℕ) : ℝ))) := by
          rw [hsumprof]
          exact add_le_add hest (mul_le_mul_of_nonneg_left hsum2 (by norm_num))
        _ = (3*(C.g.sizes.length : ℝ)+2)/((N0+1 : ℕ) : ℝ) := by ring
        _ < ρ := by
          rw [div_lt_iff₀ hNr]
          linarith
    let ideal : Fin (C.g.sizes.length+1) → ℝ := Fin.cases (meanPartCounts counts 0) z
    have hideal : ideal ∈ box := by
      constructor <;> intro d <;> refine Fin.cases ?_ (fun j => ?_) d
      · exact hbm.1 0
      · exact (by norm_num [B] : -((B : ℚ) : ℝ) ≤ 0).trans (hz.1.1 j)
      · exact hbm.2 0
      · exact ((hz.1.2 j).trans (hsizeOne j)).trans (by norm_num [B])
    have hnear (d) : |meanPartCounts counts d - ideal d| < ρ := by
      refine Fin.cases ?_ (fun j => ?_) d
      · simpa [ideal] using hρ
      · change |prof j - z j| < ρ
        rw [abs_sub_comm]
        exact (Finset.single_le_sum (fun d _ => abs_nonneg (z d - prof d))
          (Finset.mem_univ j)).trans_lt hdist
    have hproj : project ideal = z := by
      funext d
      simp [project, ideal]
    obtain ⟨quota, assign, -, hfind, hexc⟩ := policy counts (fun _ => rfl) hcz hbm ideal hideal
      hnear (by rw [hproj]; exact hz)
      (fun quota assign hok a => actionPartCounts_mem_box hF counts quota B hcz assign hok a)
    have hok := chooseAssignment_sound _ _ _ _ _ hfind
    refine ⟨fun f => decode (assign f), fun _ => ?_⟩
    intro i
    refine le_trans (le_of_eq ?_) (hexc i)
    rw [← Equiv.sum_comp decode]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hcard : (Finset.univ.filter fun f => decode (assign f) = decode a).card = quota a := by
      rw [← hok.1 a]
      congr 1
      ext f
      simp
    have hw : partWeight (fun f => decode (assign f)) (decode a) = (quota a : ℝ)/F := by
      unfold partWeight
      rw [hcard]
    rw [hw]
    by_cases hq : quota a = 0
    · simp [hq]
    · congr 2
      unfold meanProf
      rw [List.ofFn_congr hL]
      congr 1
      funext j
      show _ = actionPartCounts counts quota assign a j.succ
      simp only [actionPartCounts, hq, ↓reduceIte, hcard, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [Equiv.apply_eq_iff_eq, decode]
      split_ifs
      · rw [hcnt]
      · rfl
  choose sel hsel using key
  exact ⟨sel, fun c hc => hsel c hc⟩


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Basic facts for `h2Mix_pack`

* `H2ADict.count_pos`: the empty mask meets every cap, so the bank has a base.
* `pack_absorb`: a polynomial in the mass is at most any positive power of `Dm = 2^mass`.
* `pack_sizes`: `|I|`, `runs ≤ 11·(2 mid)+3`.
* `pack_incidence`: on the regular set, `len ≤ 2n^(3-b₀)` and `Dm ≤ 8n^(b₀+phase)`.
-/

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

theorem H2ADict.count_pos {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    0 < D.count := by
  let _ := D.fin
  let _ := D.ord
  unfold H2ADict.count
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ (alignedMaskCode (∅ : Finset D.I))))
  unfold alignedMaskBlockSize
  rw [if_pos (by intro g; simp)]
  positivity

/-- Polynomials in the mass are absorbed by any positive power of `2^mass`. -/
theorem pack_absorb (A : ℝ) (K : ℕ) (γ : ℝ) (hγ : 0 < γ) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → A*((11*m+3 : ℕ) : ℝ)^K ≤ (2:ℝ)^(γ*m) := by
  have hb : 0 < γ*Real.log 2 := mul_pos hγ (Real.log_pos one_lt_two)
  have ho := (isLittleO_pow_exp_pos_mul_atTop K hb).def
    (show (0:ℝ) < 1/(abs A*14^K+1) by positivity)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 ho
  refine ⟨⌈max a 1⌉₊, fun m hm => ?_⟩
  have hm' : max a 1 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  have hm1 : (1:ℝ) ≤ m := (le_max_right _ _).trans hm'
  have h1 := ha m ((le_max_left _ _).trans hm')
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_pos (Real.exp_pos _)] at h1
  have h2 : ((11*m+3 : ℕ) : ℝ)^K ≤ 14^K*(m : ℝ)^K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) K
  have h3 : (2:ℝ)^(γ*m) = Real.exp (γ*Real.log 2*m) := by
    rw [Real.rpow_def_of_pos two_pos]; ring_nf
  rw [h3]
  have hA : A ≤ abs A := le_abs_self A
  have hP : 0 ≤ ((11*m+3 : ℕ) : ℝ)^K := by positivity
  calc A*((11*m+3 : ℕ) : ℝ)^K ≤ abs A*(14^K*(m : ℝ)^K) :=
        mul_le_mul hA h2 hP (abs_nonneg A)
    _ = (abs A*14^K)*(m : ℝ)^K := by ring
    _ ≤ (abs A*14^K+1)*(1/(abs A*14^K+1)*Real.exp (γ*Real.log 2*m)) := by
        apply mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    _ = Real.exp (γ*Real.log 2*m) := by field_simp

theorem pack_mid_outer {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) :
    mid x hp+outer x hp ≤ 11*mid x hp+1 := by
  have h1 : (⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ : ℝ) ≤ 11*mid x hp+1 := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ) by positivity)
    have h0 : (0:ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  have h2 : ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ ≤ 11*mid x hp+1 := by exact_mod_cast h1
  show mid x hp+(⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp) ≤ 11*mid x hp+1
  omega

theorem pack_card_I {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    @Fintype.card D.I D.fin = 2*(mid x hp+outer x hp) := by
  rw [@Fintype.card_congr _ _ D.fin _ D.position.symm, Fintype.card_sum, Fintype.card_fin]
  ring

theorem pack_runs_le {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) :
    runs x hp ≤ 11*(2*mid x hp)+3 := by
  have := pack_mid_outer hp
  show 2*(mid x hp+outer x hp)+1 ≤ _
  omega

theorem pack_I_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) :
    @Fintype.card D.I D.fin ≤ 11*(2*mid x hp)+3 := by
  have := pack_mid_outer hp
  rw [pack_card_I]
  omega

theorem pack_b0 : (((4460277595135337 : ℕ) : ℝ)/((100000000000000000 : ℕ) : ℝ)) =
    fullFoldWitnessBlockExponent := by
  unfold fullFoldWitnessBlockExponent; push_cast; rfl

/-- **Incidence arithmetic.** On the regular set: `n ≥ 2`, `len ≤ 2n^(3-b₀)` and
`Dm = 4^mid ≤ 8n^(b₀+phase)`. -/
theorem pack_incidence {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) {N : ℕ}
    (hR : h2Regular N (foldedScratchOracleTask.pars x)) :
    2 ≤ x.n ∧ (x.len : ℝ) ≤ 2*(x.n : ℝ)^(3-fullFoldWitnessBlockExponent) ∧
    (2:ℝ)^(2*mid x hp) ≤
      8*(x.n : ℝ)^(fullFoldWitnessBlockExponent+h2Phase (foldedScratchOracleTask.pars x)) := by
  obtain ⟨-, hs, hp2, hpn⟩ := hR
  have eN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have eS : parS (foldedScratchOracleTask.pars x) = x.s := rfl
  have eP : parP (foldedScratchOracleTask.pars x) = x.p := rfl
  rw [eN, eS] at hs
  rw [eP] at hp2
  rw [eN, eP] at hpn
  have hb0 : fullFoldWitnessBlockExponent = 4460277595135337/100000000000000000 := rfl
  have hb01 : 0 < fullFoldWitnessBlockExponent ∧ fullFoldWitnessBlockExponent < 1 := by
    rw [hb0]; constructor <;> norm_num
  -- n ≥ 2
  have hn2 : 2 ≤ x.n := by
    by_contra h
    push Not at h
    have hle : ((x.n : ℝ))^(fullFoldWitnessBlockExponent+1/10^14) ≤ 1 := by
      interval_cases hn : x.n
      · simp only [Nat.cast_zero]
        rw [Real.zero_rpow (by linarith [hb01.1])]; norm_num
      · simp
    have : (2:ℝ) ≤ x.p := by exact_mod_cast hp2
    linarith
  have hn : (2:ℝ) ≤ x.n := by exact_mod_cast hn2
  have hn0 : (0:ℝ) < x.n := by linarith
  -- block size
  obtain ⟨hs1, hs2⟩ := rationalPowerBlockSize_rounding x.n 4460277595135337 100000000000000000
    (by omega) (by norm_num)
  rw [pack_b0] at hs1 hs2
  have hsx : (x.s : ℝ) = (rationalPowerBlockSize x.n 4460277595135337 100000000000000000 : ℕ) := by
    rw [hs]; rfl
  rw [← hsx] at hs1 hs2
  have hnb : (1:ℝ) ≤ (x.n : ℝ)^fullFoldWitnessBlockExponent :=
    Real.one_le_rpow (by linarith) hb01.1.le
  have hs0 : (0:ℝ) < x.s := by linarith
  refine ⟨hn2, ?_, ?_⟩
  · -- length
    have hlen : x.len = (x.n+x.s-1)/x.s*(x.n*x.n) := rfl
    have hq : (((x.n+x.s-1)/x.s : ℕ) : ℝ) ≤ (x.n : ℝ)^(1-fullFoldWitnessBlockExponent)+1 := by
      have h1 : (((x.n+x.s-1)/x.s : ℕ) : ℝ) ≤ ((x.n+x.s-1 : ℕ) : ℝ)/x.s := Nat.cast_div_le
      have h2 : ((x.n+x.s-1 : ℕ) : ℝ) ≤ x.n+x.s := by
        have : x.n+x.s-1 ≤ x.n+x.s := Nat.sub_le _ _
        exact_mod_cast this
      have h3 : ((x.n : ℝ)+x.s)/x.s = x.n/x.s+1 := by field_simp
      have h4 : (x.n : ℝ)/x.s ≤ (x.n : ℝ)^(1-fullFoldWitnessBlockExponent) := by
        rw [div_le_iff₀ hs0, Real.rpow_sub hn0, Real.rpow_one]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left hs1 hn0.le
      calc _ ≤ ((x.n+x.s-1 : ℕ) : ℝ)/x.s := h1
        _ ≤ ((x.n : ℝ)+x.s)/x.s := div_le_div_of_nonneg_right h2 hs0.le
        _ ≤ _ := by rw [h3]; linarith
    have h1b : (1:ℝ) ≤ (x.n : ℝ)^(1-fullFoldWitnessBlockExponent) :=
      Real.one_le_rpow (by linarith) (by linarith [hb01.2])
    have e3 : (x.n : ℝ)^(3-fullFoldWitnessBlockExponent) =
        (x.n : ℝ)^(1-fullFoldWitnessBlockExponent)*((x.n : ℝ)*x.n) := by
      rw [show (3:ℝ)-fullFoldWitnessBlockExponent = (1-fullFoldWitnessBlockExponent)+2 by ring,
        Real.rpow_add hn0, Real.rpow_two]; ring
    rw [hlen, e3]
    push_cast
    have hnn : (0:ℝ) ≤ (x.n : ℝ)*x.n := by positivity
    nlinarith
  · -- Dm
    have hmid : mid x hp = Nat.clog 4 (x.s*x.p) := rfl
    have hsp1 : 1 < x.s*x.p := by
      have : 1 ≤ x.s := by exact_mod_cast (show (1:ℝ) ≤ x.s by linarith)
      nlinarith
    have hpow : 4^(mid x hp) ≤ 4*(x.s*x.p) := by
      rw [hmid]
      have := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) hsp1
      rcases Nat.eq_zero_or_pos (Nat.clog 4 (x.s*x.p)) with h0 | h0
      · rw [h0]; omega
      · rw [← Nat.succ_pred_eq_of_pos h0, pow_succ]; omega
    have hD : (2:ℝ)^(2*mid x hp) ≤ 4*((x.s : ℝ)*x.p) := by
      rw [pow_mul]; norm_num
      exact_mod_cast hpow
    have hpp : (x.n : ℝ)^h2Phase (foldedScratchOracleTask.pars x) = x.p := by
      show (x.n : ℝ)^Real.logb ((parN (foldedScratchOracleTask.pars x) : ℕ) : ℝ)
        ((parP (foldedScratchOracleTask.pars x) : ℕ) : ℝ) = x.p
      rw [eN, eP]
      exact Real.rpow_logb hn0 (by linarith) (by exact_mod_cast hp)
    rw [Real.rpow_add hn0, hpp]
    have hp0 : (0:ℝ) ≤ x.p := Nat.cast_nonneg _
    nlinarith

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The groups of the mixture owner, for `h2Mix_pack`

Groups of `ownerSys` are `((τ, c, g'), t)`: partition, class, class group, tag. Its keys are
those of the class group, and a request routes to the class routes of its partition.
-/

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

variable (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
  {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
  (smp : SmpAll C G sel) (hreq : ∀ z, D.request z < D.tags)

/-- The class system of `(τ,c)`. -/
abbrev cSys (τ : Fin T) (c : (G.fam τ).Cls) :=
  (G.fam τ).classSys D.anchor (selPolicy C (sel τ)) (smp τ) c

/-- The explicit index type of the owner groups. -/
abbrev OG := (Σ τ : Fin T, Σ c : (G.fam τ).Cls, (cSys C G sel smp τ c).G) × Fin D.tags


/-- Sums over owner groups are sums over `(τ,c,g',t)`. -/
theorem ownerSys_sum (Φ : OG C G sel smp → ℝ) :
    (∑ g : (ownerSys C G sel smp hreq).G, Φ g) =
      ∑ t : Fin D.tags, ∑ τ : Fin T, ∑ c : (G.fam τ).Cls, ∑ g' : (cSys C G sel smp τ c).G,
        Φ (⟨τ, c, g'⟩, t) := by
  have e1 : (∑ g : (ownerSys C G sel smp hreq).G, Φ g) = ∑ g : OG C G sel smp, Φ g :=
    Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  rw [e1, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun τ _ => Fintype.sum_sigma _


theorem cSys_keys_pos (τ : Fin T) (c : (G.fam τ).Cls) (g : (cSys C G sel smp τ c).G) :
    1 ≤ (cSys C G sel smp τ c).keys g := by
  have key : ∀ S' : Mix.MixSys (G.fam τ).UW (G.fam τ).UW, S' = cSys C G sel smp τ c →
      ∀ g : S'.G, 1 ≤ S'.keys g := by
    intro S' hS'
    unfold cSys Mix.UnitFam.classSys at hS'
    split_ifs at hS' with hv <;> subst hS' <;> intro g
    · exact Fintype.card_pos_iff.2 ⟨fun _ => none⟩
    · exact le_of_eq (Fintype.card_unit).symm
  exact key _ rfl g

theorem cSys_invalid (τ : Fin T) (c : (G.fam τ).Cls) (h : ¬ (G.fam τ).ValidCls D.anchor c) :
    (∑ g : (cSys C G sel smp τ c).G, ((cSys C G sel smp τ c).keys g : ℝ)) = 1 ∧
      ∀ q, (cSys C G sel smp τ c).route q = ∅ := by
  have key : ∀ S' : Mix.MixSys (G.fam τ).UW (G.fam τ).UW, S' = cSys C G sel smp τ c →
      (∑ g : S'.G, (S'.keys g : ℝ)) = 1 ∧ ∀ q, S'.route q = ∅ := by
    intro S' hS'
    unfold cSys Mix.UnitFam.classSys at hS'
    simp only [h, ↓reduceIte] at hS'
    subst hS'
    refine ⟨?_, fun q => rfl⟩
    show ∑ g : Unit, ((Fintype.card Unit : ℕ) : ℝ) = 1
    rw [Fintype.card_unit]; simp
  exact key _ rfl

/-- A request routes to the class routes of its partition, under its tag. -/
theorem ownerSys_route_sum (z : Fin (x.len*runs x hp)) (Φ : (ownerSys C G sel smp hreq).G → ℝ) :
    (∑ g ∈ (ownerSys C G sel smp hreq).route z, Φ g) =
      ∑ c : (G.fam (G.pick (D.query z))).Cls,
        ∑ g' ∈ (cSys C G sel smp (G.pick (D.query z)) c).route
          (G.qword (G.pick (D.query z)) (D.query z)),
          Φ ((⟨G.pick (D.query z), c, g'⟩, ⟨D.request z, hreq z⟩) :
            (ownerSys C G sel smp hreq).G) := by
  show (∑ g ∈ (Finset.univ.sigma fun τ => (partSys C G sel smp τ).route z) ×ˢ
      {(⟨D.request z, hreq z⟩ : Fin D.tags)},
      (fun g : ((τ : Fin T) × (partSys C G sel smp τ).G) × Fin D.tags => Φ g) g) = _
  rw [Finset.sum_product, Finset.sum_sigma, Finset.sum_eq_single (G.pick (D.query z))]
  · simp only [Finset.sum_singleton, partSys, Mix.MixSys.restrict, Mix.MixSys.comap,
      ↓reduceIte, Mix.UnitFam.globalSys, Mix.MixSys.sigma]
    rw [Finset.sum_sigma]
  · intro τ _ hτ
    simp only [Finset.sum_singleton, partSys, Mix.MixSys.restrict, Mix.MixSys.comap]
    rw [if_neg (Ne.symm hτ)]
    exact Finset.sum_empty
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Routes depend only on the query word and the request (tag). -/
theorem ownerSys_route_eq (z z' : Fin (x.len*runs x hp)) (hq : D.query z = D.query z')
    (hr : D.request z = D.request z') :
    (ownerSys C G sel smp hreq).route z = (ownerSys C G sel smp hreq).route z' := by
  show (Finset.univ.sigma fun τ => (partSys C G sel smp τ).route z) ×ˢ
      {(⟨D.request z, hreq z⟩ : Fin D.tags)} =
    (Finset.univ.sigma fun τ => (partSys C G sel smp τ).route z') ×ˢ
      {(⟨D.request z', hreq z'⟩ : Fin D.tags)}
  have e1 : (fun τ => (partSys C G sel smp τ).route z) =
      fun τ => (partSys C G sel smp τ).route z' := by
    funext τ
    simp only [partSys, Mix.MixSys.restrict, Mix.MixSys.comap, hq]
    split_ifs <;> rfl
  rw [e1]
  congr 2
  exact Fin.ext hr

end

section Generic
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}

/-- **Rows.** Distinct query words per group, summed over a set of groups, are at most the
number of `(word, tag)` pairs times the largest number of those groups on one route. -/
theorem rows_sum_le (O : H2MOwner D) (A : Finset (Fin O.groups)) (Bd : ℝ)
    (htag : ∀ z g, g ∈ O.route z → D.request z = O.tag g)
    (hdep : ∀ z z', D.query z = D.query z' → D.request z = D.request z' → O.route z = O.route z')
    (hB : ∀ z, (((O.route z).filter (· ∈ A)).card : ℝ) ≤ Bd) :
    (∑ g ∈ A, (O.rows g : ℝ)) ≤
      ((Finset.univ.image fun z => (D.query z, D.request z)).card : ℝ)*Bd := by
  set P := Finset.univ.image fun z : Fin (x.len*runs x hp) => (D.query z, D.request z)
  let R : Fin O.groups → (D.I → Option (Bool × Bool)) × ℕ → Prop :=
    fun g p => ∃ z, (D.query z, D.request z) = p ∧ g ∈ O.route z
  have h1 : ∀ g, (O.rows g : ℝ) ≤ ((P.filter (R g)).card : ℝ) := by
    intro g
    unfold H2MOwner.rows
    have : ((Finset.univ.filter (fun z => g ∈ O.route z)).image D.query).card ≤
        (P.filter (R g)).card := by
      refine Finset.card_le_card_of_injOn (fun w => (w, O.tag g)) ?_ ?_
      · intro w hw
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
        have hz' : g ∈ O.route z := (Finset.mem_filter.1 hz).2
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨z, Finset.mem_univ _, ?_⟩, z, ?_, hz'⟩
        · rw [htag z g hz']
        · rw [htag z g hz']
      · intro w _ w' _ h
        exact (Prod.ext_iff.1 h).1
    exact_mod_cast this
  have h2 : (∑ g ∈ A, ((P.filter (R g)).card : ℝ)) =
      ∑ p ∈ P, ((A.filter fun g => R g p).card : ℝ) := by
    simp only [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_comm
  have h3 : ∀ p ∈ P, ((A.filter fun g => R g p).card : ℝ) ≤ Bd := by
    intro p hp'
    obtain ⟨z0, -, rfl⟩ := Finset.mem_image.1 hp'
    refine le_trans ?_ (hB z0)
    have : (A.filter fun g => R g (D.query z0, D.request z0)) ⊆
        (O.route z0).filter (· ∈ A) := by
      intro g hg
      obtain ⟨hgA, z, hz, hgz⟩ := Finset.mem_filter.1 hg
      obtain ⟨hq, hr⟩ := Prod.ext_iff.1 hz
      rw [hdep z z0 hq hr] at hgz
      exact Finset.mem_filter.2 ⟨hgz, hgA⟩
    exact_mod_cast Finset.card_le_card this
  calc (∑ g ∈ A, (O.rows g : ℝ)) ≤ ∑ g ∈ A, ((P.filter (R g)).card : ℝ) :=
        Finset.sum_le_sum fun g _ => h1 g
    _ = ∑ p ∈ P, ((A.filter fun g => R g p).card : ℝ) := h2
    _ ≤ ∑ _p ∈ P, Bd := Finset.sum_le_sum h3
    _ = (P.card : ℝ)*Bd := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Flattening: sums over groups of one entry. -/
theorem toOwner_keys_sum (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (entry tag : S.G → ℕ)
    (π : ℕ) :
    (∑ g ∈ Finset.univ.filter (fun g => (toOwner S entry tag).entry g = π),
        ((toOwner S entry tag).keys g : ℝ)) =
      ∑ g : S.G, if entry g = π then (S.keys g : ℝ) else 0 := by
  rw [Finset.sum_filter]
  exact Equiv.sum_comp (Fintype.equivFin S.G).symm (fun g => if entry g = π then (S.keys g : ℝ) else 0)


end Generic

end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_pack`: packing into the corrected inventory

Per entry `π` and per group `((τ,c,g'),t)` of the owner:
* keys: `≤ Dm^(Z_c+ε) ≤ Dm^(Z_π)` (`ClassCounts`, `Dominates`); invalid classes have one key.
* volume: `tags · Σ_{τ,c} V(τ,c)`, with `V ≤ count·Dm^(U+B+σ-μ)` where `μ = min(ε, 1e-11)`.
  For valid classes this is `ClassCounts` with `Dominates`; for invalid ones it is `hJunk`.
  Then `tags·count·Dm^U ≤ 2·Cs·reqs·p·Dm^(η-G)` (`H2MDictPack`), and
  `2·T·#cls ≤ Dm^(μ-η)` for large mass.
* rows: `rows_sum_le` with at most `#cls·Dm^(U+R+σ-ε)` groups of `π` per route.
* columns: `Z·b+gap ≤ U` (`hZb`), and `Dm^gap ≥ 2`.
* incidences: `len·runs·#cls·Dm^(rate-ε)`, with `len ≤ 2n^(3-b₀)` and `Dm ≤ 8n^(b₀+phase)`
  (`pack_incidence`).
-/

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

theorem pack_list_min {α : Type*} (l : List α) (f : α → ℝ) (h : ∀ a ∈ l, 0 < f a) :
    ∃ g > 0, ∀ a ∈ l, g ≤ f a := by
  induction l with
  | nil => exact ⟨1, one_pos, fun a ha => (List.not_mem_nil ha).elim⟩
  | cons b l ih =>
    obtain ⟨g, hg, hl⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    refine ⟨min g (f b), lt_min hg (h b List.mem_cons_self), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hl a ha)

/-- The finite gaps of a menu. -/
theorem pack_gaps (M : H2MMenu) (ε : ℝ) (hlen : 0 < M.entries.length)
    (hrate : M.rate = savedHighSparseReadBudget+4*ε) :
    (∃ g > 0, ∀ e ∈ M.entries, e.base.Z*e.base.b+g ≤ M.U) ∧ 4*ε < 1/10^10 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨g, hg, hl⟩ := pack_list_min M.entries (fun e => M.U-e.base.Z*e.base.b)
      fun e he => sub_pos.2 (M.hZb e he)
    exact ⟨g, hg, fun e he => by linarith [hl e he]⟩
  · have he := List.get_mem M.entries ⟨0, hlen⟩
    have h := M.hReserve _ he
    have h1 := (M.entries.get ⟨0, hlen⟩).base.hδ
    have h2 := (M.entries.get ⟨0, hlen⟩).hσ
    rw [hrate] at h
    linarith


theorem toOwner_route_entry_card {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    (S : Mix.MixSys (Fin (x.len*runs x hp)) D.Base) (entry tag : S.G → ℕ) (O : H2MOwner D)
    (hO : O = toOwner S entry tag) (z : Fin (x.len*runs x hp)) (π : ℕ) :
    ((O.route z).filter (· ∈ Finset.univ.filter (fun g => O.entry g = π))).card =
      ((S.route z).filter (fun a => entry a = π)).card := by
  subst hO
  have : ((toOwner S entry tag).route z).filter
      (· ∈ Finset.univ.filter (fun g => (toOwner S entry tag).entry g = π)) =
      ((S.route z).filter (fun a => entry a = π)).map (Fintype.equivFin S.G).toEmbedding := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, he⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
      exact Finset.mem_map.2 ⟨a, Finset.mem_filter.2 ⟨ha, (congrArg entry ((Fintype.equivFin S.G).symm_apply_apply a)).symm.trans he⟩, rfl⟩
    · intro hg
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
      exact ⟨Finset.mem_map_of_mem _ (Finset.mem_filter.1 ha).1,
        (congrArg entry ((Fintype.equivFin S.G).symm_apply_apply a)).trans
          (Finset.mem_filter.1 ha).2⟩
  rw [this]
  exact Finset.card_map _

theorem pack_card_cls {F : ℕ} (fam : Mix.UnitFam F) (K : ℕ) (hK : fam.nmax+1 ≤ K) :
    (Fintype.card fam.Cls : ℝ) ≤ (K : ℝ)^(F*(fam.L+1)) := by
  have e : Fintype.card fam.Cls = ((fam.nmax+1)^(fam.L+1))^F := by
    simp [Mix.UnitFam.Cls]
  rw [e, ← pow_mul, mul_comm (fam.L+1)]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK) _


end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch.Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped BigOperators
open Classical
noncomputable section

/-- **Class facts.** For a class `(τ,c)` with entry `π`: keys, volume and routes, against
the entry's reserves. Valid classes use `ClassCounts` and `Dominates`; invalid classes have
one key and no routes, and sit at entry `0` (`hJunk`). -/
theorem pack_class_dec (C : MixCert) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (sel : Sel C G)
    (smp : SmpAll C G sel) (M : H2MMenu) (ε : ℝ) (hε : 0 < ε) (entC : ∀ τ, (G.fam τ).Cls → ℕ)
    (hSized : G.Sized)
    (hcnt : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ClassCounts C (G.fam τ) D.anchor (sel τ) (smp τ) c ε)
    (hdom : ∀ τ c, (G.fam τ).ValidCls D.anchor c →
      ∃ h : entC τ c < M.entries.length,
        Dominates ε M.U M.rate (M.entries.get ⟨_, h⟩) (classRate C (G.fam τ) (sel τ c) c))
    (τ : Fin T) (c : (G.fam τ).Cls) (π : Fin M.entries.length)
    (hπ : (if (G.fam τ).ValidCls D.anchor c then entC τ c
      else 0) = π.val) :
    (∀ g', ((cSys C G sel smp τ c).keys g' : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.entries.get π).base.Z) ∧
    (∑ g', ((cSys C G sel smp τ c).keys g' : ℝ)) ≤ (D.count : ℝ)*
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-min ε (1/10^11)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤
      ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.R+(M.entries.get π).σ-ε)) ∧
    (∀ q, (((cSys C G sel smp τ c).route q).card : ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.rate-ε)) := by
  have hDm1 : (1:ℝ) ≤ (2:ℝ)^(2*mid x hp) := one_le_pow₀ one_le_two
  have hμ1 : min ε (1/10^11) ≤ ε := min_le_left _ _
  have hμ2 : min ε (1/10^11) ≤ 1/10^11 := min_le_right _ _
  have hcnt1 : (1:ℝ) ≤ D.count := by exact_mod_cast H2ADict.count_pos D
  by_cases hv : (G.fam τ).ValidCls D.anchor c
  · rw [if_pos hv] at hπ
    obtain ⟨h1, h2, h3⟩ := hcnt τ c hv
    obtain ⟨hlt, hD⟩ := hdom τ c hv
    have hπ' : (⟨_, hlt⟩ : Fin M.entries.length) = π := Fin.ext hπ
    rw [hπ'] at hD
    obtain ⟨d1, d2, d3, -, d5⟩ := hD
    have hm : (2:ℝ)^(G.fam τ).mass = (2:ℝ)^(2*mid x hp) := by rw [hSized.2.1 τ]
    rw [hm] at h1 h2 h3
    have hbc : ((G.fam τ).baseCount D.anchor : ℝ) ≤ D.count := by
      exact_mod_cast hSized.2.2.1 τ
    refine ⟨fun g' => (h1 g').trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), ?_, fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)), fun q => (h3 q).trans
        (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))⟩
    refine h2.trans (mul_le_mul hbc (Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith))
      (by positivity) (by positivity))
  · rw [if_neg hv] at hπ
    obtain ⟨hV, hR⟩ := cSys_invalid C G sel smp τ c hv
    have hlen : 0 < M.entries.length := lt_of_le_of_lt (Nat.zero_le _) π.isLt
    have hπ0 : π = ⟨0, hlen⟩ := Fin.ext hπ.symm
    have hJ := M.hJunk hlen
    rw [← hπ0] at hJ
    have hZ := (M.entries.get π).base.hZ
    refine ⟨fun g' => ?_, ?_, fun q => ?_, fun q => ?_⟩
    · have := Finset.single_le_sum (f := fun g => ((cSys C G sel smp τ c).keys g : ℝ))
        (fun g _ => Nat.cast_nonneg _) (Finset.mem_univ g')
      rw [hV] at this
      exact this.trans (Real.one_le_rpow hDm1 hZ)
    · rw [hV]
      have : (1:ℝ) ≤ ((2:ℝ)^(2*mid x hp))^(M.U+(M.entries.get π).base.B+(M.entries.get π).σ-
          min ε (1/10^11)) := Real.one_le_rpow hDm1 (by linarith)
      nlinarith
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    · rw [hR q]; simp only [Finset.card_empty, Nat.cast_zero]; positivity


theorem h2Mix_pack_dec_done : stub_pi% @h2Mix_pack_dec.stmt := by
  intro C Cp Cs ε hε M F hF hlen hrate hCsE
  obtain ⟨⟨gZ, hgZ, hZb⟩, hε4⟩ := pack_gaps M ε hlen hrate
  have hμη : ε/4 < min ε (1/10^11) := lt_min (by linarith) (by linarith)
  have hrate0 : 0 ≤ M.rate := by rw [hrate]; linarith [menu_budgets_nonneg.2.1]
  have hrowC := M.hRowC
  obtain ⟨N1, hN1⟩ := pack_absorb 2 ((F-1)+F*C.g.sizes.length) (min ε (1/10^11)-ε/4)
    (by linarith)
  obtain ⟨N2, hN2⟩ := pack_absorb (2*max Cp 1) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N3, hN3⟩ := pack_absorb (2*8^M.rate/M.rowC) (1+F*C.g.sizes.length) ε hε
  obtain ⟨N4, hN4⟩ := pack_absorb 2 0 gZ hgZ
  refine ⟨max N1 (max N2 (max N3 N4)), ?_⟩
  intro x _ hp D hc T G hreq hSz hh hU hP sel smp hsmp hgood hcnt entC hdom hreg
  intro Dm reqs
  unfold h2Q3Owner
  obtain ⟨hn2, hlenn, hDmn⟩ := pack_incidence hp hreg
  -- a request exists, so a partition exists and the mass is large
  have hs0 : 0 < x.s := by
    obtain ⟨-, hs, -, -⟩ := hreg
    have e : x.s = rationalPowerBlockSize x.n 4460277595135337 100000000000000000 := hs
    rw [e]; exact Nat.succ_pos _
  have hlen0 : 0 < x.len*runs x hp := by
    have h1 : 0 < (x.n+x.s-1)/x.s := Nat.div_pos (by omega) hs0
    have h2 : 0 < x.n*x.n := by positivity
    have : 0 < x.len := Nat.mul_pos h1 h2
    exact Nat.mul_pos this (Nat.succ_pos _)
  set m := 2*mid x hp with hm
  have hmN : max N1 (max N2 (max N3 N4)) ≤ m := by
    let τ0 := G.pick (D.query ⟨0, hlen0⟩)
    have e1 : (G.fam τ0).mass = m := hSz.2.1 τ0
    have e2 : ((G.fam τ0).U ⟨0, hF⟩).h ≤ (G.fam τ0).mass :=
      Finset.single_le_sum (f := fun f => ((G.fam τ0).U f).h) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ _)
    have := hh τ0 ⟨0, hF⟩
    omega
  have hDm0 : (0:ℝ) < Dm := by positivity
  have hDm1 : (1:ℝ) ≤ Dm := one_le_pow₀ one_le_two
  have hDmr : ∀ y : ℝ, Dm^y = (2:ℝ)^(y*m) := by
    intro y
    show ((2:ℝ)^(2*mid x hp))^y = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), hm]
    push_cast; ring_nf
  -- sizes
  have hK0 : (1:ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by
    have : 1 ≤ 11*m+3 := by omega
    exact_mod_cast this
  have hT : (T : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F-1) := by
    refine hSz.1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    refine max_le hK0 ?_
    exact_mod_cast pack_I_le D
  have hcls : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := by
    intro τ
    rw [← (hU τ).1]
    refine pack_card_cls _ _ ?_
    have := hSz.2.2.2 τ
    rw [hSz.2.1 τ] at this
    omega
  have hruns : (runs x hp : ℝ) ≤ ((11*m+3 : ℕ) : ℝ) := by exact_mod_cast pack_runs_le hp
  -- absorptions
  have A1 := hN1 m (le_of_max_le_left hmN)
  have A2 := hN2 m (le_of_max_le_left (le_of_max_le_right hmN))
  have A3 := hN3 m (le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hmN)))
  have A4 := hN4 m (le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hmN)))
  rw [← hDmr] at A1 A2 A3 A4
  -- dictionary packing
  obtain ⟨hc1, hc2, htc, hpairs, hvol, -⟩ := hP
  have hcols : (0:ℝ) < D.cols := lt_of_lt_of_le (by positivity) hc1
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = ((11*m+3 : ℕ) : ℝ)^(F*C.g.sizes.length) := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by rw [hKc]; positivity
  have hclsK : ∀ τ, (Fintype.card (G.fam τ).Cls : ℝ) ≤ Kc := fun τ => hKc ▸ hcls τ
  -- the entry of a class is in range
  have hentry : ∀ τ (c : (G.fam τ).Cls), (if (G.fam τ).ValidCls D.anchor c then
      entC τ c else 0) < M.entries.length := by
    intro τ c
    split_ifs with hv
    · exact (hdom τ c hv).1
    · exact hlen
  set K11 : ℝ := ((11*m+3 : ℕ) : ℝ) with hK11
  have hKc1 : K11^(1+F*C.g.sizes.length) = K11*Kc := by
    rw [hKc, pow_add, pow_one]
  have hTK : 2*((T : ℝ)*Kc) ≤ Dm^(min ε (1/10^11)-ε/4) := by
    refine le_trans ?_ A1
    rw [pow_add, ← hKc]
    have := mul_le_mul_of_nonneg_right hT hKc0
    linarith
  have hc1' : Dm^M.U/2 ≤ (D.cols : ℝ) := hc1
  have hvol' : (D.tags : ℝ)*D.cols*D.count ≤
      Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) := hvol
  have hpairs' : (((Finset.univ : Finset (Fin (x.len*runs x hp))).image
      (fun z => (D.query z, D.request z))).card : ℝ) ≤ Cp*reqs*(runs x hp : ℝ)/D.cols := hpairs
  have hreqs0 : 0 ≤ reqs := Nat.cast_nonneg _
  -- tags of the owner system
  have htagS : ∀ z (a : (ownerSys C G sel smp hreq).G),
      a ∈ (ownerSys C G sel smp hreq).route z → D.request z = a.2.val := by
    intro z a ha
    have : a.2 ∈ ({(⟨D.request z, hreq z⟩ : Fin D.tags)} : Finset _) :=
      (Finset.mem_product.1 ha).2
    rw [Finset.mem_singleton.1 this]
  -- a class's share of a route, under an indicator of its entry
  have hroute : ∀ z (Ψ : ℝ) (P : (ownerSys C G sel smp hreq).G → Prop) [DecidablePred P] (hΨ : 0 ≤ Ψ),
      (∀ τ c (g' : (cSys C G sel smp τ c).G) (t : Fin D.tags),
          P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        (((cSys C G sel smp τ c).route (G.qword τ (D.query z))).card : ℝ) ≤ Ψ) →
      (∀ τ c (g' : (cSys C G sel smp τ c).G) t t', P ((⟨τ, c, g'⟩, t) : OG C G sel smp) →
        ∀ g'' : (cSys C G sel smp τ c).G, P ((⟨τ, c, g''⟩, t') : OG C G sel smp)) →
      (((ownerSys C G sel smp hreq).route z).filter P).card ≤ Kc*Ψ := by
    intro z Ψ P _ hΨ hcls' hP
    rw [Finset.card_filter]
    push_cast
    refine le_trans (le_of_eq (ownerSys_route_sum C G sel smp hreq z
      (fun a => if P a then (1:ℝ) else 0))) ?_
    refine le_trans (Finset.sum_le_sum (g := fun _ => Ψ) fun c _ => ?_) ?_
    · by_cases hc' : ∃ g', P ((⟨G.pick (D.query z), c, g'⟩, ⟨D.request z, hreq z⟩) : OG C G sel smp)
      · obtain ⟨g0, hg0⟩ := hc'
        have hall := fun g'' t' => hP _ c g0 _ t' hg0 g''
        refine le_trans (le_of_eq ?_) (hcls' _ c g0 _ hg0)
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_congr rfl fun g' _ => ?_
        rw [Nat.cast_one]
        exact if_pos (hall g' _)
      · push_neg at hc'
        exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg (hc' g'))) hΨ
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (hclsK _) hΨ
  set O := toOwner (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC)
    (fun g => g.2.val) with hO
  refine ⟨?_, fun π => ?_, ?_⟩
  · -- entries in range
    intro g
    show h2Q3EntryFn C G sel smp hreq entC ((Fintype.equivFin _).symm g) < _
    generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0
    rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
    exact hentry τ c
  · intro e
    refine ⟨?_, ?_, ?_, ?_, hc2⟩
    · -- keys
      intro g hg
      change h2Q3EntryFn C G sel smp hreq entC ((Fintype.equivFin _).symm g) = π.val at hg
      show 0 < (ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) ∧
        ((ownerSys C G sel smp hreq).keys ((Fintype.equivFin _).symm g) : ℝ) ≤ Dm^e.base.Z
      generalize (Fintype.equivFin (ownerSys C G sel smp hreq).G).symm g = g0 at hg ⊢
      rcases g0 with ⟨⟨τ, c, g'⟩, t⟩
      obtain ⟨k1, -, -, -⟩ := pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hg
      exact ⟨cSys_keys_pos C G sel smp τ c g', k1 g'⟩
    · -- volume
      rw [hO, toOwner_keys_sum]
      have hX0 : 0 ≤ (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by positivity
      have hclass : ∀ (t : Fin D.tags) (τ : Fin T) (c : (G.fam τ).Cls),
          (∑ g' : (cSys C G sel smp τ c).G,
            (if h2Q3EntryFn C G sel smp hreq entC ((⟨τ, c, g'⟩, t) : OG C G sel smp) = π.val then
              ((cSys C G sel smp τ c).keys g' : ℝ) else 0)) ≤
            (D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) := by
        intro t τ c
        by_cases hE : (if (G.fam τ).ValidCls D.anchor c then
            entC τ c else 0) = π.val
        · refine le_trans (le_of_eq (Finset.sum_congr rfl fun g' _ => if_pos hE)) ?_
          exact (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hE).2.1
        · exact le_trans (le_of_eq (Finset.sum_eq_zero fun g' _ => if_neg hE)) hX0
      refine le_trans (le_of_eq (ownerSys_sum C G sel smp hreq (fun g0 =>
        if h2Q3EntryFn C G sel smp hreq entC g0 = π.val then
          ((ownerSys C G sel smp hreq).keys g0 : ℝ) else 0))) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        Finset.sum_le_sum fun c _ => hclass t τ c) ?_
      refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun τ _ =>
        (show _ ≤ Kc*((D.count : ℝ)*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11))) by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
          exact mul_le_mul_of_nonneg_right (hclsK τ) hX0)) ?_
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      rw [hCsE e (List.get_mem _ _)]
      have r1 : Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)) =
          Dm^M.U*Dm^(e.base.B+e.σ-min ε (1/10^11)) := by
        rw [← Real.rpow_add hDm0]; congr 1; ring
      have r2 : Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
          Dm^(min ε (1/10^11)-ε/4)*(Dm^(ε/4-savedHighProductPrimeGain)*
            Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
        rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
      have hW : 0 ≤ Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain) :=
        le_trans (by positivity) hvol'
      have hu : (D.tags : ℝ)*D.count*Dm^M.U ≤ 2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)) := by
        have : (D.tags : ℝ)*D.count*Dm^M.U ≤ D.tags*D.count*(2*D.cols) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have hb : 0 ≤ Dm^(e.base.B+e.σ-min ε (1/10^11)) := by positivity
      calc (D.tags : ℝ)*(T*(Kc*(D.count*Dm^(M.U+e.base.B+e.σ-min ε (1/10^11)))))
          = ((T : ℝ)*Kc)*(((D.tags : ℝ)*D.count*Dm^M.U)*Dm^(e.base.B+e.σ-min ε (1/10^11))) := by
            rw [r1]; ring
        _ ≤ ((T : ℝ)*Kc)*((2*(Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain)))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hb)
              (mul_nonneg (Nat.cast_nonneg _) hKc0)
        _ = (2*((T : ℝ)*Kc))*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) := by ring
        _ ≤ Dm^(min ε (1/10^11)-ε/4)*((Cs*reqs*x.p*Dm^(ε/4-savedHighProductPrimeGain))*
              Dm^(e.base.B+e.σ-min ε (1/10^11))) :=
            mul_le_mul_of_nonneg_right hTK (mul_nonneg hW hb)
        _ = Cs*reqs*x.p*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B := by
            rw [show Cs*reqs*(x.p : ℝ)*Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B =
              Cs*reqs*x.p*(Dm^(e.σ-savedHighProductPrimeGain)*Dm^e.base.B) by ring, r2]; ring
    · -- rows
      refine le_trans (rows_sum_le O _ (Kc*Dm^(M.U+e.base.R+e.σ-ε)) ?_ ?_ ?_) ?_
      · intro z g hg
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hg
        show D.request z = ((Fintype.equivFin _).symm ((Fintype.equivFin _) a)).2.val
        rw [Equiv.symm_apply_apply]; exact htagS z a ha
      · intro z z' hq hr
        show Finset.map _ ((ownerSys C G sel smp hreq).route z) =
          Finset.map _ ((ownerSys C G sel smp hreq).route z')
        rw [ownerSys_route_eq C G sel smp hreq z z' hq hr]
      · intro z
        refine le_trans (le_of_eq (congrArg (Nat.cast : ℕ → ℝ) (toOwner_route_entry_card
          (ownerSys C G sel smp hreq) (h2Q3EntryFn C G sel smp hreq entC) (fun g => g.2.val) O hO z
            π.val))) ?_
        exact hroute z _ (fun a => h2Q3EntryFn C G sel smp hreq entC a = π.val) (by positivity)
          (fun τ c g' t hE => (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c π hE).2.2.1 _)
          (fun _ _ _ _ _ h _ => h)
      · have hP0 : (0:ℝ) ≤ ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) := Nat.cast_nonneg _
        generalize ((Finset.univ.image fun z : Fin (x.len*runs x hp) =>
          (D.query z, D.request z)).card : ℝ) = Pc at hpairs' hP0 ⊢
        have hQ0 : 0 ≤ reqs*(runs x hp : ℝ) := mul_nonneg hreqs0 (Nat.cast_nonneg _)
        have hPc : Pc*D.cols ≤ max Cp 1*(reqs*runs x hp) := by
          have h1 := (le_div_iff₀ hcols).1 hpairs'
          have h2 : Cp*(reqs*runs x hp) ≤ max Cp 1*(reqs*runs x hp) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hQ0
          linarith
        have hu2 : Pc*Dm^M.U ≤ 2*(max Cp 1*(reqs*runs x hp)) := by
          have : Pc*Dm^M.U ≤ Pc*(2*D.cols) := mul_le_mul_of_nonneg_left (by linarith) hP0
          linarith
        have hA2 : 2*max Cp 1*((runs x hp : ℝ)*Kc) ≤ Dm^ε := by
          refine le_trans ?_ A2
          rw [hKc1]
          have h1 : (runs x hp : ℝ)*Kc ≤ K11*Kc := mul_le_mul_of_nonneg_right hruns hKc0
          have h2 : (0:ℝ) ≤ 2*max Cp 1 := by have := le_max_right Cp 1; linarith
          have := mul_le_mul_of_nonneg_left h1 h2
          linarith
        have r1 : Dm^(M.U+e.base.R+e.σ-ε) = Dm^M.U*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0]; congr 1; ring
        have r2 : Dm^e.σ*Dm^e.base.R = Dm^ε*Dm^(e.base.R+e.σ-ε) := by
          rw [← Real.rpow_add hDm0, ← Real.rpow_add hDm0]; congr 1; ring
        have hr0 : 0 ≤ Dm^(e.base.R+e.σ-ε) := by positivity
        calc Pc*(Kc*Dm^(M.U+e.base.R+e.σ-ε)) = Kc*(Pc*Dm^M.U)*Dm^(e.base.R+e.σ-ε) := by
              rw [r1]; ring
          _ ≤ Kc*(2*(max Cp 1*(reqs*runs x hp)))*Dm^(e.base.R+e.σ-ε) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu2 hKc0) hr0
          _ = (2*max Cp 1*((runs x hp : ℝ)*Kc))*(reqs*Dm^(e.base.R+e.σ-ε)) := by ring
          _ ≤ Dm^ε*(reqs*Dm^(e.base.R+e.σ-ε)) :=
              mul_le_mul_of_nonneg_right hA2 (mul_nonneg hreqs0 hr0)
          _ = reqs*Dm^e.σ*Dm^e.base.R := by rw [mul_assoc reqs, r2]; ring
    · -- columns
      have hz := hZb e (List.get_mem _ _)
      have A4' : (2:ℝ) ≤ Dm^gZ := by simpa using A4
      calc Dm^(e.base.Z*e.base.b) ≤ Dm^(M.U-gZ) :=
            Real.rpow_le_rpow_of_exponent_le hDm1 (by linarith)
        _ = Dm^M.U/Dm^gZ := Real.rpow_sub hDm0 _ _
        _ ≤ Dm^M.U/2 := div_le_div_of_nonneg_left (by positivity) two_pos A4'
        _ ≤ D.cols := hc1
  · -- incidences
    have hz : ∀ z, (((O.route z).card : ℕ) : ℝ) ≤ Kc*Dm^(M.rate-ε) := by
      intro z
      have e1 : (O.route z).card = ((ownerSys C G sel smp hreq).route z).card := by
        rw [hO]; exact Finset.card_map _
      have e2 : ((ownerSys C G sel smp hreq).route z).card =
          (((ownerSys C G sel smp hreq).route z).filter (fun _ => True)).card := by
        rw [Finset.filter_true_of_mem fun _ _ => trivial]
      rw [e1, e2]
      exact hroute z _ (fun _ => True) (by positivity)
        (fun τ c g' t _ => (pack_class_dec C G sel smp M ε hε entC hSz hcnt hdom τ c
          ⟨_, hentry τ c⟩ rfl).2.2.2 _)
        (fun _ _ _ _ _ _ _ => trivial)
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum fun z _ => hz z) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn0 : (0:ℝ) < x.n := by exact_mod_cast (by omega : 0 < x.n)
    have hR : Dm^M.rate ≤ 8^M.rate*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by
      calc Dm^M.rate ≤ (8*(x.n:ℝ)^(fullFoldWitnessBlockExponent+
            h2Phase (foldedScratchOracleTask.pars x)))^M.rate :=
            Real.rpow_le_rpow hDm0.le hDmn hrate0
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hn0.le]
    have hA3 : 2*8^M.rate*(K11*Kc) ≤ M.rowC*Dm^ε := by
      have := A3
      rw [hKc1, div_mul_eq_mul_div, div_le_iff₀ hrowC] at this
      linarith
    have hE0 : 0 < Dm^ε := by positivity
    unfold savedHighSparseIncidenceExponent
    rw [Real.rpow_add hn0, Real.rpow_sub hDm0, Nat.cast_mul]
    have hN1 : 0 ≤ (x.n:ℝ)^(3-fullFoldWitnessBlockExponent) := by positivity
    have hN2 : 0 ≤ (x.n:ℝ)^((fullFoldWitnessBlockExponent+
        h2Phase (foldedScratchOracleTask.pars x))*M.rate) := by positivity
    have key : (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate) ≤ (M.rowC*Dm^ε)*
        ((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by
      calc (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)
          ≤ (2*(x.n:ℝ)^(3-fullFoldWitnessBlockExponent))*K11*(Kc*(8^M.rate*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate))) := by
            apply mul_le_mul (mul_le_mul hlenn hruns (Nat.cast_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left hR hKc0) (mul_nonneg hKc0 (by positivity))
            have : (0:ℝ) ≤ K11 := by linarith
            positivity
        _ = (2*8^M.rate*(K11*Kc))*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*
              (x.n:ℝ)^((fullFoldWitnessBlockExponent+
                h2Phase (foldedScratchOracleTask.pars x))*M.rate)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hA3 (mul_nonneg hN1 hN2)
    calc (x.len:ℝ)*runs x hp*(Kc*(Dm^M.rate/Dm^ε))
        = (x.len:ℝ)*runs x hp*(Kc*Dm^M.rate)/Dm^ε := by ring
      _ ≤ (M.rowC*Dm^ε)*((x.n:ℝ)^(3-fullFoldWitnessBlockExponent)*(x.n:ℝ)^((fullFoldWitnessBlockExponent+
          h2Phase (foldedScratchOracleTask.pars x))*M.rate))/Dm^ε :=
          div_le_div_of_nonneg_right key hE0.le
      _ = _ := by field_simp

end
end APSPResearch.Frontier


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
Every level `t ≤ L` of a catalog history has the catalog size `sizes t` (`histLevel_card`), so
shell `d < L` (level `d+1` minus the nested level `d`) has `sizes (d+1) - sizes d` sites, and
the last shell (the private set minus the top level) has `h - sizes L`.
-/

namespace APSPResearch.Mix

open scoped BigOperators
open APSP.PriceCertificate

namespace UnitSpec

variable (U : UnitSpec)

/-- Every level of a depth-`t` catalog history has its catalog size. -/
theorem histLevel_card : ∀ t, t ≤ U.L → ∀ fp ∈ U.catalog t, ∀ r ≤ t,
    (histLevel t fp r).card = U.sizes r := by
  intro t
  induction t with
  | zero =>
    intro _ fp hfp r hr
    obtain rfl : r = 0 := by omega
    simp only [catalog, buildNestedMaskCatalog, List.mem_singleton] at hfp
    subst hfp
    simp [histLevel, U.hzero]
  | succ t ih =>
    intro ht fp hfp r hr
    have hsz : U.sizes (t+1) ≤ U.h := (U.hmono ht).trans U.hsize
    rcases Nat.eq_or_lt_of_le hr with rfl | hr'
    · rw [histLevel_top]
      exact ((U.catalog_spec (t+1) hsz).2 fp hfp).1
    have hfp' := hfp
    simp only [catalog, buildNestedMaskCatalog, List.mem_flatMap, List.mem_map] at hfp'
    obtain ⟨parent, hpar, child, -, rfl⟩ := hfp'
    have hlev : histLevel (t+1) (child, parent.1 :: parent.2) r = histLevel t parent r := by
      unfold histLevel
      rw [if_neg (by omega)]
      by_cases hrt : r = t
      · subst hrt; simp
      · rw [if_neg hrt]
        have : t + 1 - 1 - r = (t - 1 - r) + 1 := by omega
        rw [this]; simp
    rw [hlev]
    exact ih (by omega) parent hpar r (by omega)

theorem shell_card_proof (q b : Word U.n) (h : U.Fits q b) (d : Fin (U.L+1)) :
    (U.shell q d).card = U.shellSize d := by
  obtain ⟨hpriv, hsome, -⟩ := h
  obtain ⟨fp, hfp⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨hmem, hsub⟩ := U.fullPath_spec hfp
  rw [U.shell_eq hfp]
  unfold shellSize
  split_ifs with hd
  · rw [Finset.card_sdiff_of_subset (U.histLevel_mono U.hsize hmem (Nat.le_succ _) hd),
      U.histLevel_card U.L le_rfl fp hmem _ hd, U.histLevel_card U.L le_rfl fp hmem _ (by omega)]
  · rw [histLevel_top, Finset.card_sdiff_of_subset hsub, hpriv,
      ← U.histLevel_top (t := U.L) fp, U.histLevel_card U.L le_rfl fp hmem _ le_rfl]

end UnitSpec

theorem UnitSpec.shell_card_done : stub_pi% @UnitSpec.shell_card.stmt :=
  fun U q b h d => U.shell_card_proof q b h d

end APSPResearch.Mix


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# C2L closed
-/

namespace APSPResearch
namespace Frontier




end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`: the parts of the math part `h2q3cj_tiles`

The ghost tiles are
`T = h2q3ctTiles I M w jobs`, `sOf = h2q3ctSOf`, `rb = h2q3ctRb`, `cb = h2q3ctCb`,
`cell = h2q3ctCell`, `zl = h2q3cjZl I`, `bank = h2q3cjBank S`.

| part | content | model | size |
|---|---|---|---|
| `h2q3ct_ctx` | a width constant `W` with `H2Q3CTCtx` on every JC input: `w = W·(log₂ n+2)` is wide enough for the region, the divisor `scale^d`, the values (`A` is `0/1`, `|B| ≤` bank bound, `|A·B| ≤ inner^d·max|B|`), and the word size `4·4^w ≤ word` from the input limits | `L2ETCtx.hi/div/signed`, `l2wWLow` | M–L |
| `h2q3ct_pure` | `H2QTilePure M.tiles T lim`: spec and descriptor words signed, coefficient words of the menu action, prepared/job cells in `[128, hi)`, descriptor cells pairwise disjoint and apart from the data cells, data consistency (`μ` = the operands, ids and the common offsets bank; the bank is consistent since compact cells are distinct) | `L2ETCtx.pure`, `…Cells`, `…Data`, `…Words` | L |
| `h2q3ct_lay` | `H2Q3CLay W T x hp`: width bounds, `width = Σ counts`, staging window apart from the job cells, the scheduled layout, `hi−lo ≤ h2Q3CRegion T` | `L2ETCtx.lay`, `…Hi` | M–L |
| `h2q3ct_plan` | `H2Q3CPlanAt`: the job table (JC), `H2Q3CJobs` (entry, shape, depth `log_inner keys+1`; per group `≤ ⌈rows/⌊keys^a⌋⌉·⌈cols/⌊keys^b⌋⌉` jobs from `inner^d > keys` and `inner = k ≥ 2`; `Σ counts = Σ |route z|`), counts and the unique job of an incidence | `…Count` | M |
| `h2q3ct_compact` | `H2Q3CCompact`: the job fields from `JobAt`; `h2q3cjCell` is injective on the stream into `[0, width)` and `h2q3cjZl ∘ h2q3cjCell = request` (stable counting sort); `zl` nondecreasing below the slab | — | M |
| `h2q3ct_lists` | `∃ qPtr oPtr, H2Q3CListsAt`: JC's lists, the fold table and the spec words (`h2q3cjSpecWords = h2QSpecWords` of the placed job) | `…Words` | S–M |
| `h2q3ct_caps` | for each `W`: the space cap `R` (cells, region) and the off-regular clock `gC`, from `Σ|rl z|`, `Σ keys·cols ≤ polyBound 64 32` and the grid size | `L2W` caps | M |

Word size (for `h2q3ct_ctx`): `4·4^w+4·2^w+16 ≤ lim.word` with `w = W·(log₂ n+2)` is not implied
by JC; it is the hypothesis `h2q3ctWordNeed W pars ≤ lim.word` (`24·(4(n+1))^{2W}`, polynomial), taken
from the jobs stage's `need.word` (`H2Q3CTCtx`'s word conjunct follows by `h2q3ctWordNeed_ge`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (ctx, math M–L) A width constant with the arithmetic facts on every JC input. -/
def h2q3ct_ctx.stmt (M : H2MMenu) (ps : PlanStage) (_ : ∃ W : ℕ,
    ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ) (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ),
      (h2q3ctWordNeed W (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
      H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc →
      H2Q3CTCtx I M (h2q3cjW W x) lim mem) :
    Prop := True

set_option linter.unusedVariables false in
/-- (job, math L) The placed jobs. -/
def h2q3ct_job.stmt {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ}
    (h : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem) (_ :
    ∃ jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x),
      ∀ j (hj : j < (h2q3cjJobs I M).length),
        H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)) :
    Prop := True

section Format

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

set_option linter.unusedVariables false in
/-- (pure, math L) The pure tile facts. -/
def h2q3ct_pure.stmt
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) (_ :
    H2QTilePure M.tiles (h2q3ctTiles I M (h2q3cjW W x) jobs) lim) :
    Prop := True

set_option linter.unusedVariables false in
/-- (lay, math M–L) The code-level layout facts. -/
def h2q3ct_lay.stmt
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) (_ :
    H2Q3CLay W (h2q3ctTiles I M (h2q3cjW W x) jobs) x hp) :
    Prop := True

set_option linter.unusedVariables false in
/-- (plan, math M) The job table and the job decision facts. -/
def h2q3ct_plan.stmt
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) (_ :
    H2Q3CPlanAt M I.O I.gs I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) mem live jp r) :
    Prop := True

set_option linter.unusedVariables false in
/-- (compact, math M) The compact scatter facts. -/
def h2q3ct_compact.stmt
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) (_ :
    H2Q3CCompact I.D I.hc I.O I.gs I.slot I.valPtr I.rw I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) (h2q3ctCell I M)
      (h2q3cjZl I) (h2q3cjBank (h2q3cjShapes I M)) mem) :
    Prop := True

set_option linter.unusedVariables false in
/-- (lists, math S–M) The request and offset lists, the fold table and the spec words. -/
def h2q3ct_lists.stmt
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) (_ :
    ∃ qPtr oPtr : ℕ → ℕ, H2Q3CListsAt (h2q3ctTiles I M (h2q3cjW W x) jobs) (h2q3cjZl I) qPtr oPtr
      mem live lt zt spc r) :
    Prop := True

end Format

set_option linter.unusedVariables false in
/-- (caps, math M) The space cap and the off-regular clock, for every width constant. -/
def h2q3ct_caps.stmt (M : H2MMenu) (ps : PlanStage) (W : ℕ) (_ :
    ∃ (s k : ℕ) (R : List ℕ → ℕ) (_ : ∀ pars, R pars ≤ polyBound s k pars) (gC : List ℕ → ℕ),
      ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
        (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
        (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ)
        (I : H2Q3CIn x hp) (rr frr jp lt zt spc : ℕ)
        (jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)),
        H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs →
        let T := h2q3ctTiles I M (h2q3cjW W x) jobs
        h2QTileCells T ≤ R (foldedScratchOracleTask.pars x) ∧
        9+20*T.total+(T.hi-T.lo) ≤ R (foldedScratchOracleTask.pars x) ∧
        (¬ h2Regular M.N (foldedScratchOracleTask.pars x) →
          7+(∑ j ∈ Finset.range T.total, selectorBatchDispatchCharge (T.jobs j).b.count (T.jobs j).fuel)+
            h2QTileTime T+h2QDenseTime T+T.width ≤ gC (foldedScratchOracleTask.pars x))) :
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
# H2 / Q3, c1' `jobs`: `h2q3cj_tiles` from its parts

The width constant of `h2q3ct_ctx`, the caps of `h2q3ct_caps` for it, the placed jobs of
`h2q3ct_job`, and one format part per conjunct of `H2Q3CJobsP`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section


/-- Strengthen the stage's `need.word` to `max _ (wn pars)` and weaken the postcondition using
`wn pars ≤ lim.word`. -/
def H2QStage.withWord {Pre Post Post' : H2QPred} (S : H2QStage Pre Post) (wn : List ℕ → ℕ)
    (hwn : ∃ s k, ∀ pars, wn pars ≤ polyBound s k pars)
    (f : ∀ (lim : Limits) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
      (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
      (mem : ℕ → ℤ) (live : Set ℤ) (r fr : ℕ), (wn (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word →
      Post lim x hp hn source plan b hb mem live r fr → Post' lim x hp hn source plan b hb mem live r fr) :
    H2QStage Pre Post' where
  lib := S.lib
  entry := S.entry
  K := S.K
  N := S.N
  g := S.g
  need pars := { S.need pars with word := max (S.need pars).word (wn pars) }
  need_poly := by
    obtain ⟨s₁,k₁,h₁⟩ := S.need_poly
    obtain ⟨s₂,k₂,h₂⟩ := hwn
    refine ⟨max s₁ s₂,max k₁ k₂,fun pars => ?_⟩
    have m₁ := polyBound_mono (le_max_left s₁ s₂) (le_max_left k₁ k₂) pars
    have m₂ := polyBound_mono (le_max_right s₁ s₂) (le_max_right k₁ k₂) pars
    obtain ⟨a₁,b₁,c₁⟩ := h₁ pars
    have := h₂ pars
    refine ⟨?_,?_,?_⟩ <;> simp only [] <;> omega
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    have hW := hNeed.word
    simp only [] at hW
    have hS : (S.need (foldedScratchOracleTask.pars x)).Ok lim fr d :=
      ⟨le_trans (by exact_mod_cast le_max_left _ _) hW,hNeed.cells,hNeed.space,hNeed.depth⟩
    have hw : (wn (foldedScratchOracleTask.pars x) : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_max_right _ _) hW
    obtain ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,hPost⟩ :=
      S.spec base P hInst lim d x hp hn source plan b hb mem live r fr hPre hS
    exact ⟨body,hBody,out,t,live',r',fr',ht,hExec,hRet,hFr,hR,hFr',hRec,hLive,hKeep,
      f lim x hp hn source plan b hb out.mem live' r' fr' hw hPost⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Counting-sort facts of the compact scatter (pure list lemmas)

For a stream `F`, the compact cell `cellF F k = #{z' < F k} + #{k' < k, F k' = F k}`; the sorted
stream (`mergeSort`) has `F k` at cell `cellF F k`; cells are injective and `< |F|`.
-/

namespace APSPResearch
namespace Frontier

def h2q3csCell (F : List ℕ) (k : ℕ) : ℕ :=
  let z := F.getD k 0
  (F.filter fun z' => z' < z).length+((F.take k).filter fun z' => z' = z).length

def h2q3csSort (F : List ℕ) : List ℕ := F.mergeSort fun a b => decide (a ≤ b)

theorem h2q3cs_sorted (F : List ℕ) : (h2q3csSort F).Pairwise (· ≤ ·) := by
  have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by intro a b c; simpa using Nat.le_trans) (by intro a b; simpa using Nat.le_total a b) F
  unfold h2q3csSort; simpa using this

theorem h2q3cs_perm (F : List ℕ) : (h2q3csSort F).Perm F := List.mergeSort_perm _ _

theorem h2q3cs_length (F : List ℕ) : (h2q3csSort F).length = F.length := (h2q3cs_perm F).length_eq


theorem h2q3cs_count_le (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (P : ℕ → Bool)
    (hP : ∀ a b, a ≤ b → P a = false → P b = false) (c : ℕ) (hc : c < S.length)
    (h : P S[c] = false) : S.countP P ≤ c := by
  rw [← List.take_append_drop c S, List.countP_append]
  have h1 : (S.drop c).countP P = 0 := by
    rw [List.countP_eq_zero]
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hle : S[c] ≤ (S.drop c)[i] := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simp
      · have := List.pairwise_iff_getElem.mp hS c (c+i) hc (by simp at hi; omega) (by omega)
        simpa using this
    simpa using hP _ _ hle h
  have h2 : (S.take c).countP P ≤ c := by
    refine List.countP_le_length.trans ?_
    simp
  omega

theorem h2q3cs_count_gt (S : List ℕ) (hS : S.Pairwise (· ≤ ·)) (P : ℕ → Bool)
    (hP : ∀ a b, a ≤ b → P b = true → P a = true) (c : ℕ) (hc : c < S.length)
    (h : P S[c] = true) : c+1 ≤ S.countP P := by
  have h1 : (S.take (c+1)).countP P = c+1 := by
    rw [List.countP_eq_length.mpr]
    · simp; omega
    · intro a ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      simp only [List.getElem_take]
      have hi' : i < c+1 := by simp at hi; omega
      rcases Nat.lt_or_ge i c with hlt | hge
      · have := List.pairwise_iff_getElem.mp hS i c (by omega) hc hlt
        exact hP _ _ this h
      · have : i = c := by omega
        subst this; exact h
  calc c+1 = (S.take (c+1)).countP P := h1.symm
    _ ≤ S.countP P := by
      conv_rhs => rw [← List.take_append_drop (c+1) S]
      rw [List.countP_append]; omega


theorem h2q3cs_cell_eq (F : List ℕ) (k : ℕ) :
    h2q3csCell F k = F.countP (fun z' => decide (z' < F.getD k 0)) +
      (F.take k).countP (fun z' => decide (z' = F.getD k 0)) := by
  unfold h2q3csCell
  simp [List.countP_eq_length_filter]

theorem h2q3cs_le_split (F : List ℕ) (z : ℕ) :
    F.countP (fun a => decide (a ≤ z)) =
      F.countP (fun a => decide (a < z)) + F.countP (fun a => decide (a = z)) := by
  induction F with
  | nil => simp
  | cons a t ih =>
    simp only [List.countP_cons, ih]
    rcases lt_trichotomy a z with h | h | h
    · simp [h, h.le, h.ne]; omega
    · simp [h]; omega
    · have h1 : ¬ a ≤ z := by omega
      have h2 : ¬ a < z := by omega
      have h3 : a ≠ z := by omega
      simp [h1, h2, h3]

theorem h2q3cs_cell_range (F : List ℕ) (k : ℕ) (hk : k < F.length) :
    F.countP (fun a => decide (a < F[k])) ≤ h2q3csCell F k ∧
    h2q3csCell F k < F.countP (fun a => decide (a ≤ F[k])) ∧
    ∃ hc : h2q3csCell F k < (h2q3csSort F).length, (h2q3csSort F)[h2q3csCell F k] = F[k] := by
  have hz : F.getD k 0 = F[k] := by simp [hk]
  have hsp := h2q3cs_le_split F F[k]
  have he : (F.take k).countP (fun a => decide (a = F[k])) <
      F.countP (fun a => decide (a = F[k])) := by
    have e := congrArg (List.countP (fun a => decide (a = F[k]))) (List.take_append_drop k F)
    rw [List.countP_append] at e
    have : 0 < (F.drop k).countP (fun a => decide (a = F[k])) := by
      rw [List.countP_pos_iff]
      exact ⟨F[k], by simp [List.mem_drop_iff_getElem]; exact ⟨0, by simpa using hk, by simp⟩, by simp⟩
    omega
  have hcell := h2q3cs_cell_eq F k
  rw [hz] at hcell
  have hr1 : F.countP (fun a => decide (a < F[k])) ≤ h2q3csCell F k := by omega
  have hr2 : h2q3csCell F k < F.countP (fun a => decide (a ≤ F[k])) := by omega
  have hlen : F.countP (fun a => decide (a ≤ F[k])) ≤ F.length := List.countP_le_length
  have hc : h2q3csCell F k < (h2q3csSort F).length := by rw [h2q3cs_length]; omega
  refine ⟨hr1, hr2, hc, ?_⟩
  have hS := h2q3cs_sorted F
  have hperm := h2q3cs_perm F
  have h1 : (h2q3csSort F)[h2q3csCell F k] ≤ F[k] := by
    by_contra hlt
    have := h2q3cs_count_le _ hS (fun a => decide (a ≤ F[k]))
      (by intro a b hab ha; simp at ha ⊢; omega) _ hc (by simpa using hlt)
    rw [hperm.countP_eq] at this
    omega
  have h2 : F[k] ≤ (h2q3csSort F)[h2q3csCell F k] := by
    by_contra hlt
    have := h2q3cs_count_gt _ hS (fun a => decide (a < F[k]))
      (by intro a b hab hb; simp at hb ⊢; omega) _ hc (by simpa using hlt)
    rw [hperm.countP_eq] at this
    omega
  omega

theorem h2q3cs_cell_inj (F : List ℕ) (k k' : ℕ) (hk : k < F.length) (hk' : k' < F.length)
    (hlt : k < k') : h2q3csCell F k ≠ h2q3csCell F k' := by
  obtain ⟨a1, a2, -⟩ := h2q3cs_cell_range F k hk
  obtain ⟨b1, b2, -⟩ := h2q3cs_cell_range F k' hk'
  have hcell := h2q3cs_cell_eq F k
  have hcell' := h2q3cs_cell_eq F k'
  have hz : F.getD k 0 = F[k] := by simp [hk]
  have hz' : F.getD k' 0 = F[k'] := by simp [hk']
  rw [hz] at hcell; rw [hz'] at hcell'
  rcases lt_trichotomy F[k] F[k'] with h | h | h
  · have : F.countP (fun a => decide (a ≤ F[k])) ≤ F.countP (fun a => decide (a < F[k'])) :=
      List.countP_mono_left (by intro a _ ha; simp at ha ⊢; omega)
    omega
  · have hsub : (F.take (k+1)).countP (fun a => decide (a = F[k'])) ≤
        (F.take k').countP (fun a => decide (a = F[k'])) := by
      have : F.take (k+1) = (F.take k').take (k+1) := by
        rw [List.take_take]; congr 1; omega
      rw [this]; exact (List.take_sublist _ _).countP_le
    have hk1 : (F.take (k+1)).countP (fun a => decide (a = F[k'])) =
        (F.take k).countP (fun a => decide (a = F[k'])) + 1 := by
      rw [List.take_add_one, List.countP_append]; simp [hk, h]
    rw [← h] at hsub hk1
    rw [← h] at hcell'
    omega
  · have : F.countP (fun a => decide (a ≤ F[k'])) ≤ F.countP (fun a => decide (a < F[k])) :=
      List.countP_mono_left (by intro a _ ha; simp at ha ⊢; omega)
    omega


/-! ## Streams of a list of groups -/

/-- Stream position offset of `a` in `l` (keys strictly increasing). -/
def h2q3csOff {α : Type*} (l : List α) (key len : α → ℕ) (a : α) : ℕ :=
  ((l.filter fun b => key b < key a).map len).sum

theorem h2q3cs_off_cons_self {α : Type*} (b : α) (l' : List α) (key len : α → ℕ)
    (hl : ∀ c ∈ l', key b < key c) : h2q3csOff (b :: l') key len b = 0 := by
  unfold h2q3csOff
  rw [List.filter_cons]
  have h2 : (l'.filter fun c => key c < key b) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc; have := hl c hc; simp; omega
  simp [h2]

theorem h2q3cs_off_cons {α : Type*} (b a : α) (l' : List α) (key len : α → ℕ)
    (hl : key b < key a) :
    h2q3csOff (b :: l') key len a = len b + h2q3csOff l' key len a := by
  unfold h2q3csOff
  rw [List.filter_cons]
  simp [hl]

theorem h2q3cs_off_get {α β : Type*} (l : List α) (key len : α → ℕ) (g : α → List β)
    (hg : ∀ a, (g a).length = len a) (hl : l.Pairwise fun a b => key a < key b) (a : α) (ha : a ∈ l)
    (t : ℕ) (ht : t < len a) :
    (l.flatMap g)[h2q3csOff l key len a + t]? = (g a)[t]? := by
  induction l with
  | nil => simp at ha
  | cons b l' ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha'
    · rw [h2q3cs_off_cons_self _ _ _ _ hl.1]
      have : t < (g a).length := by rw [hg]; exact ht
      simp [List.getElem?_append_left this]
    · rw [h2q3cs_off_cons _ _ _ _ _ (hl.1 a ha'), List.flatMap_cons,
        show len b + h2q3csOff l' key len a + t = (g b).length + (h2q3csOff l' key len a + t) by
          rw [hg]; omega,
        List.getElem?_append_right (by omega)]
      simp only [Nat.add_sub_cancel_left]
      exact ih hl.2 ha'

theorem h2q3cs_off_lt {α : Type*} (l : List α) (key len : α → ℕ)
    (hl : l.Pairwise fun a b => key a < key b) (a a' : α) (ha : a ∈ l) (ha' : a' ∈ l)
    (hlt : key a < key a') : h2q3csOff l key len a + len a ≤ h2q3csOff l key len a' := by
  induction l with
  | nil => simp at ha
  | cons b l' ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha1
    · rcases List.mem_cons.mp ha' with rfl | ha2
      · omega
      · rw [h2q3cs_off_cons_self _ _ _ _ hl.1, h2q3cs_off_cons _ _ _ _ _ hlt]
        omega
    · rcases List.mem_cons.mp ha' with rfl | ha2
      · have := hl.1 a ha1; omega
      · rw [h2q3cs_off_cons _ _ _ _ _ (hl.1 a ha1), h2q3cs_off_cons _ _ _ _ _ (hl.1 a' ha2)]
        have := ih hl.2 ha1 ha2
        omega


theorem h2q3cs_idx_map {α : Type*} (l : List α) (P : α → Bool) :
    ((List.range l.length).filter fun t => (l[t]?.map P).getD false).map (fun t => l[t]?) =
      (l.filter P).map some := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
      List.map_append]
    have h1 : ((List.range l.length).filter fun t => ((l ++ [a])[t]?.map P).getD false) =
        ((List.range l.length).filter fun t => (l[t]?.map P).getD false) := by
      refine List.filter_congr fun t ht => ?_
      have : t < l.length := List.mem_range.mp ht
      rw [List.getElem?_append_left this]
    rw [h1, List.map_congr_left (g := fun t => l[t]?)]
    · rw [ih, List.filter_append]
      by_cases hp : P a = true <;> simp [hp]
    · intro t ht
      have : t < l.length := by
        have := (List.mem_filter.mp ht).1; exact List.mem_range.mp this
      simp [List.getElem?_append_left this]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_compact`

The compact scatter facts: the job fields from `H2Q3CTJobAt`, the stable counting sort of the
incidence stream.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Compact

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)

theorem h2q3ctc_F : h2q3cjF I = (List.finRange I.ng).flatMap fun s => (I.il s).map fun p => p.1.val :=
  rfl

theorem h2q3ctc_pos (s : Fin I.ng) (t : ℕ) :
    h2q3cjPos I s t = h2q3csOff (List.finRange I.ng) Fin.val (fun s => (I.il s).length) s + t := by
  rfl

theorem h2q3ctc_F_get (s : Fin I.ng) (t : ℕ) (ht : t < (I.il s).length) :
    (h2q3cjF I)[h2q3cjPos I s t]? = some ((I.il s)[t]).1.val := by
  rw [h2q3ctc_pos, h2q3ctc_F]
  rw [h2q3cs_off_get (List.finRange I.ng) Fin.val (fun s => (I.il s).length)
    (fun s => (I.il s).map fun p => p.1.val) (by simp) (List.pairwise_lt_finRange _) s
    (List.mem_finRange s) t ht]
  simp [ht]

theorem h2q3ctc_pos_lt (s : Fin I.ng) (t : ℕ) (ht : t < (I.il s).length) :
    h2q3cjPos I s t < (h2q3cjF I).length := by
  have := h2q3ctc_F_get I s t ht
  exact (List.getElem?_eq_some_iff.mp this).1

theorem h2q3ctc_pos_inj (s s' : Fin I.ng) (t t' : ℕ) (ht : t < (I.il s).length)
    (ht' : t' < (I.il s').length) (h : h2q3cjPos I s t = h2q3cjPos I s' t') : s = s' ∧ t = t' := by
  rw [h2q3ctc_pos, h2q3ctc_pos] at h
  have hl := List.pairwise_lt_finRange I.ng
  rcases lt_trichotomy s.val s'.val with hlt | heq | hgt
  · have := h2q3cs_off_lt (List.finRange I.ng) Fin.val (fun s => (I.il s).length) hl s s'
      (List.mem_finRange s) (List.mem_finRange s') hlt
    omega
  · have hs : s = s' := Fin.ext heq
    subst hs; exact ⟨rfl, by omega⟩
  · have := h2q3cs_off_lt (List.finRange I.ng) Fin.val (fun s => (I.il s).length) hl s' s
      (List.mem_finRange s') (List.mem_finRange s) hgt
    omega

open Classical in
theorem h2q3ctc_A_eq (q : Fin I.ng × ℕ × ℕ) (n : ℕ) (hn : n = q.2.1*h2q3cjR I M q.1) (u c : ℕ) :
    h2q3ctA I M q u c =
      if h : n+u < (I.rw q.1).length then
        if c < I.O.keys (I.gs q.1) ∧ ∃ β ∈ I.D.anchors I.hc ((I.rw q.1).get ⟨n+u,h⟩),
            I.O.owner ((I.rw q.1).get ⟨n+u,h⟩) β = I.gs q.1 ∧
            ((I.slot (I.gs q.1)) (I.O.key (I.gs q.1) β)).val = c
        then 1 else 0
      else 0 := by
  subst hn; rfl

theorem h2q3ctc_jobs_nodup : (h2q3cjJobs I M).Nodup := by
  unfold h2q3cjJobs
  rw [List.nodup_flatMap]
  refine ⟨fun s _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun rb _ => ?_, ?_⟩
    · exact (List.nodup_range).map (fun a b h => by simpa using h)
    · refine (List.nodup_range).imp ?_
      intro a b hab
      intro q h1 h2
      simp only [List.mem_map, List.mem_range] at h1 h2
      obtain ⟨c1, -, rfl⟩ := h1
      obtain ⟨c2, -, h⟩ := h2
      simp at h
      exact hab h.1.symm
  · refine (List.nodup_finRange I.ng).imp ?_
    intro a b hab q h1 h2
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h1 h2
    obtain ⟨rb, -, cb, -, rfl⟩ := h1
    obtain ⟨rb', -, cb', -, h⟩ := h2
    simp at h
    exact hab h.1.symm

theorem h2q3ctc_idx_mem (q : Fin I.ng × ℕ × ℕ) (t : ℕ) :
    t ∈ h2q3cjIdx I M q ↔ ∃ h : t < (I.il q.1).length,
      (I.il q.1)[t].2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job (I.il q.1)[t].1/h2q3cjC I M q.1 = q.2.2 := by
  unfold h2q3cjIdx
  rw [List.mem_filter, List.mem_range]
  constructor
  · rintro ⟨h, hp⟩
    refine ⟨h, ?_⟩
    simpa [List.getElem?_eq_getElem h] using hp
  · rintro ⟨h, hp⟩
    refine ⟨h, ?_⟩
    simpa [List.getElem?_eq_getElem h] using hp

theorem h2q3ctc_idx_nodup (q : Fin I.ng × ℕ × ℕ) : (h2q3cjIdx I M q).Nodup :=
  List.nodup_range.filter _

theorem h2q3ctc_inc (q : Fin I.ng × ℕ × ℕ) (i : ℕ) (hi : i < (h2q3cjIdx I M q).length) :
    ∃ t, (h2q3cjIdx I M q)[i]? = some t ∧ ∃ ht : t < (I.il q.1).length,
      h2q3cjInc I M q i = some ((I.il q.1)[t]) ∧ h2q3cjCellOf I M q i =
        h2q3cjCell I (h2q3cjPos I q.1 t) ∧
        (I.il q.1)[t].2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job (I.il q.1)[t].1/h2q3cjC I M q.1 = q.2.2 := by
  have hget : (h2q3cjIdx I M q)[i]? = some (h2q3cjIdx I M q)[i] := List.getElem?_eq_getElem hi
  have hmem : (h2q3cjIdx I M q)[i] ∈ h2q3cjIdx I M q := List.getElem_mem hi
  obtain ⟨ht, h1, h2⟩ := (h2q3ctc_idx_mem I M q _).mp hmem
  refine ⟨_, hget, ht, ?_, ?_, h1, h2⟩
  · unfold h2q3cjInc
    rw [hget]; simp [List.getElem?_eq_getElem ht]
  · unfold h2q3cjCellOf
    simp [List.getElem?_eq_getElem hi]

theorem h2q3ctc_zl (k : ℕ) (hk : k < (h2q3cjF I).length) :
    ∃ hc : h2q3cjCell I k < (h2q3cjF I).length, h2q3cjZl I (h2q3cjCell I k) = (h2q3cjF I)[k] := by
  obtain ⟨-, a2, hc, he⟩ := h2q3cs_cell_range (h2q3cjF I) k hk
  have hl : h2q3csCell (h2q3cjF I) k < (h2q3cjF I).length := by
    rw [← h2q3cs_length]; exact hc
  refine ⟨hl, ?_⟩
  show (h2q3csSort (h2q3cjF I)).getD (h2q3csCell (h2q3cjF I) k) 0 = _
  rw [List.getD_eq_getElem _ _ hc, he]

theorem h2q3ctc_list_get (hrow : ∀ s, ∀ p ∈ I.il s, p.2 < (I.rw s).length) (q : Fin I.ng × ℕ × ℕ)
    (R C : ℕ) (hR : R = h2q3cjR I M q.1) (hC : C = h2q3cjC I M q.1) :
    ((I.il q.1).filter fun p => decide (p.2/R = q.2.1 ∧ I.D.job p.1/C = q.2.2)).length =
      (h2q3cjIdx I M q).length := by
  subst hR hC
  have := congrArg List.length (h2q3cs_idx_map (I.il q.1)
    (fun p => decide (p.2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job p.1/h2q3cjC I M q.1 = q.2.2)))
  simpa [h2q3cjIdx] using this.symm

theorem h2q3ctc_bind_aux {α : Type} (A : List ℕ) (B l : List α) (i : ℕ)
    (h : A[i]?.map (fun t => l[t]?) = B[i]?.map some) : (A[i]? >>= fun t => l[t]?) = B[i]? := by
  cases hA : A[i]? <;> cases hB : B[i]? <;> simp_all

theorem h2q3ctc_inc_list (q : Fin I.ng × ℕ × ℕ) (R C : ℕ) (hR : R = h2q3cjR I M q.1)
    (hC : C = h2q3cjC I M q.1) (i : ℕ) :
    h2q3cjInc I M q i =
      ((I.il q.1).filter fun p => decide (p.2/R = q.2.1 ∧ I.D.job p.1/C = q.2.2))[i]? := by
  subst hR hC
  have := congrArg (fun l => l[i]?) (h2q3cs_idx_map (I.il q.1)
    (fun p => decide (p.2/h2q3cjR I M q.1 = q.2.1 ∧ I.D.job p.1/h2q3cjC I M q.1 = q.2.2)))
  simp only [List.getElem?_map] at this
  exact h2q3ctc_bind_aux _ _ _ i this

theorem h2q3ctc_inj (q q' : Fin I.ng × ℕ × ℕ) (i i' : ℕ) (hi : i < (h2q3cjIdx I M q).length)
    (hi' : i' < (h2q3cjIdx I M q').length)
    (h : h2q3cjCellOf I M q i = h2q3cjCellOf I M q' i') : q = q' ∧ i = i' := by
  obtain ⟨t, hg, ht, -, hc, h1, h2⟩ := h2q3ctc_inc I M q i hi
  obtain ⟨t', hg', ht', -, hc', h1', h2'⟩ := h2q3ctc_inc I M q' i' hi'
  rw [hc, hc'] at h
  have hp1 := h2q3ctc_pos_lt I q.1 t ht
  have hp2 := h2q3ctc_pos_lt I q'.1 t' ht'
  have hk : h2q3cjPos I q.1 t = h2q3cjPos I q'.1 t' := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact h2q3cs_cell_inj (h2q3cjF I) _ _ hp1 hp2 hlt h
    · exact h2q3cs_cell_inj (h2q3cjF I) _ _ hp2 hp1 hlt h.symm
  obtain ⟨hs, htt⟩ := h2q3ctc_pos_inj I _ _ _ _ ht ht' hk
  obtain ⟨s, rb, cb⟩ := q
  obtain ⟨s', rb', cb'⟩ := q'
  simp only at hs
  subst hs
  subst htt
  simp only at h1 h2 h1' h2' hg hg'
  have e1 : rb = rb' := by rw [← h1, h1']
  have e2 : cb = cb' := by rw [← h2, h2']
  subst e1 e2
  refine ⟨rfl, ?_⟩
  have hnd := h2q3ctc_idx_nodup I M (s, rb, cb)
  have a1 := List.getElem?_eq_getElem hi
  have a2 := List.getElem?_eq_getElem hi'
  rw [hg] at a1; rw [hg'] at a2
  exact (hnd.getElem_inj_iff (hi := hi) (hj := hi')).mp
    ((Option.some.inj a1).symm.trans (Option.some.inj a2))

end Compact

section Main

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

theorem h2q3ctc_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CCompact I.D I.hc I.O I.gs I.slot I.valPtr I.rw I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) (h2q3ctCell I M)
      (h2q3cjZl I) (h2q3cjBank (h2q3cjShapes I M)) mem := by
  obtain ⟨hAt, hC, hJobs⟩ := h
  have hI := hAt.2.2.2.2.1
  have hrow := h2q3ctb_row_lt I hI
  have hjob := h2q3ctb_job_lt I hI
  refine ⟨fun j => ?_, ?_, rfl, ?_, ?_⟩
  · obtain ⟨jv, hj0⟩ := j
    have hj : jv < (h2q3cjJobs I M).length := hj0
    obtain ⟨hpJ, -, htab, hdiv, hbits, hreq, hres, hcnt, hids, hoff, htile, hdesc, hscat, hrows, hA, hB⟩ :=
      hJobs jv hj
    have hR : ((jobs jv).p.rows)^((jobs jv).p.depth) = h2q3cjR I M ((h2q3cjJobs I M)[jv]).1 := by
      rw [hpJ]; rfl
    have hCc : ((jobs jv).p.cols)^((jobs jv).p.depth) = h2q3cjC I M ((h2q3cjJobs I M)[jv]).1 := by
      rw [hpJ]; rfl
    have hRb : h2q3ctRb I M jv = ((h2q3cjJobs I M)[jv]).2.1 := by
      simp [h2q3ctRb, hj]
    have hCb : h2q3ctCb I M jv = ((h2q3cjJobs I M)[jv]).2.2 := by
      simp [h2q3ctCb, hj]
    refine ⟨hscat, hoff, ?_, ?_, ?_, ?_⟩
    · show (jobs jv).p.leftInput = (jobs jv).p.metadata.start+51
      rfl
    · intro i hi
      have hL : h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩ =
          (I.il ((h2q3cjJobs I M)[jv]).1).filter fun p => decide (
            p.2/h2q3cjR I M ((h2q3cjJobs I M)[jv]).1 = ((h2q3cjJobs I M)[jv]).2.1 ∧
            I.D.job p.1/h2q3cjC I M ((h2q3cjJobs I M)[jv]).1 = ((h2q3cjJobs I M)[jv]).2.2) := by
        unfold h2Q3CJobList
        refine List.filter_congr fun p _ => ?_
        show decide (p.2/(jobs jv).p.rows^(jobs jv).p.depth = h2q3ctRb I M jv ∧
          I.D.job p.1/(jobs jv).p.cols^(jobs jv).p.depth = h2q3ctCb I M jv) = _
        rw [hR, hCc, hRb, hCb]
      have hInc := h2q3ctc_inc_list I M ((h2q3cjJobs I M)[jv]) _ _ rfl rfl
      have hidx := (h2q3ctc_list_get I M hrow ((h2q3cjJobs I M)[jv]) _ _ rfl rfl)
      have hi' : i < (h2q3cjIdx I M ((h2q3cjJobs I M)[jv])).length := by
        rw [← hidx, ← hL]; exact hi
      obtain ⟨t, -, ht, hinc, hcell, h1, h2⟩ := h2q3ctc_inc I M ((h2q3cjJobs I M)[jv]) i hi'
      have hget : (h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩).get ⟨i, hi⟩ =
          (I.il ((h2q3cjJobs I M)[jv]).1)[t] := by
        have h3 : (h2Q3CJobList I.D I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
          (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) ⟨jv, hj0⟩)[i]? =
            some ((I.il ((h2q3cjJobs I M)[jv]).1)[t]) := by
          rw [hL, ← hInc, hinc]
        rw [List.getElem?_eq_getElem hi] at h3
        simpa using h3
      have hcnt' : i < (h2q3ctSh I M ((h2q3cjJobs I M)[jv])).c := by
        show i < (h2q3cjIdx I M ((h2q3cjJobs I M)[jv])).length
        exact hi'
      obtain ⟨hreq', p, hinc', -, hrw, hcl⟩ := hrows i hcnt'
      have hpp : p = (I.il ((h2q3cjJobs I M)[jv]).1)[t] := by
        rw [hinc] at hinc'; exact (Option.some.inj hinc').symm
      subst hpp
      have hF := h2q3ctc_F_get I ((h2q3cjJobs I M)[jv]).1 t ht
      have hpos := h2q3ctc_pos_lt I ((h2q3cjJobs I M)[jv]).1 t ht
      have hFk : (h2q3cjF I)[h2q3cjPos I ((h2q3cjJobs I M)[jv]).1 t] =
          ((I.il ((h2q3cjJobs I M)[jv]).1)[t]).1.val := by
        have := List.getElem?_eq_getElem hpos
        rw [this] at hF; exact Option.some.inj hF
      obtain ⟨hlt, hzl⟩ := h2q3ctc_zl I _ hpos
      have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
        h2q3ctb_cnt_sum I M hrow hjob
      have hcell' : h2q3ctCell I M jv i = h2q3cjCell I (h2q3cjPos I ((h2q3cjJobs I M)[jv]).1 t) := by
        simp [h2q3ctCell, hj, hcell]
      rw [hget]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine hrw.trans ?_
        show _ = _ % (jobs jv).p.rows ^ (jobs jv).p.depth
        rw [hR]
      · refine hcl.trans ?_
        show _ = _ % (jobs jv).p.cols ^ (jobs jv).p.depth
        rw [hCc]
      · show (jobs jv).request i = (h2q3ctCell I M jv i : ℤ)
        rw [hreq', hcell', hcell]
      · show h2q3ctCell I M jv i < h2q3cjWidth (h2q3cjShapes I M)
        rw [hcell', hw]; exact hlt
      · show h2q3cjZl I (h2q3ctCell I M jv i) = _
        rw [hcell', hzl, hFk]
    · intro u c
      refine (hA u c).trans ?_
      exact h2q3ctc_A_eq I M _ _ (by rw [← hR, hRb]; rfl) _ _
    · intro c v
      refine (hB c v).trans ?_
      dsimp only [h2q3ctTiles, h2q3ctSOf]
      simp only [h2q3ctB, hCc, hCb]
      rfl
  · intro j hj j' hj' i hi i' hi' hcell
    have hj0 : j < (h2q3cjJobs I M).length := hj
    have hj0' : j' < (h2q3cjJobs I M).length := hj'
    have hc1 : i < (h2q3cjIdx I M ((h2q3cjJobs I M)[j])).length := by
      have := (hJobs j hj0).2.2.2.2.2.2.2.1
      have h' : i < (jobs j).b.count := hi
      rw [this] at h'; exact h'
    have hc2 : i' < (h2q3cjIdx I M ((h2q3cjJobs I M)[j'])).length := by
      have := (hJobs j' hj0').2.2.2.2.2.2.2.1
      have h' : i' < (jobs j').b.count := hi'
      rw [this] at h'; exact h'
    have e : h2q3cjCellOf I M ((h2q3cjJobs I M)[j]) i = h2q3cjCellOf I M ((h2q3cjJobs I M)[j']) i' := by
      have e1 : h2q3ctCell I M j i = h2q3cjCellOf I M ((h2q3cjJobs I M)[j]) i := by
        simp [h2q3ctCell, hj0]
      have e2 : h2q3ctCell I M j' i' = h2q3cjCellOf I M ((h2q3cjJobs I M)[j']) i' := by
        simp [h2q3ctCell, hj0']
      rw [← e1, ← e2]; exact hcell
    obtain ⟨hq, hii⟩ := h2q3ctc_inj I M _ _ i i' hc1 hc2 e
    exact ⟨(h2q3ctc_jobs_nodup I M).getElem_inj_iff.mp hq, hii⟩
  · intro c hc
    have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
      h2q3ctb_cnt_sum I M hrow hjob
    have hc' : c < (h2q3cjF I).length := by rw [← hw]; exact hc
    have hc'' : c < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length]; exact hc'
    show (h2q3csSort (h2q3cjF I)).getD c 0 < slabWidth x hp
    rw [List.getD_eq_getElem _ _ hc'']
    have hmem : (h2q3csSort (h2q3cjF I))[c] ∈ h2q3cjF I :=
      (h2q3cs_perm _).mem_iff.mp (List.getElem_mem hc'')
    obtain ⟨s, -, hm2⟩ := List.mem_flatMap.mp
      (show (h2q3csSort (h2q3cjF I))[c] ∈ (List.finRange I.ng).flatMap
        (fun s => (I.il s).map fun p => p.1.val) from hmem)
    obtain ⟨p, -, hp'⟩ := List.mem_map.mp hm2
    rw [← hp']
    exact p.1.isLt
  · intro c c' hcc hc'
    have hw : h2q3cjWidth (h2q3cjShapes I M) = (h2q3cjF I).length :=
      h2q3ctb_cnt_sum I M hrow hjob
    have hc2 : c' < (h2q3csSort (h2q3cjF I)).length := by rw [h2q3cs_length, ← hw]; exact hc'
    have hc1 : c < (h2q3csSort (h2q3cjF I)).length := by omega
    show (h2q3csSort (h2q3cjF I)).getD c 0 ≤ (h2q3csSort (h2q3cjF I)).getD c' 0
    rw [List.getD_eq_getElem _ _ hc1, List.getD_eq_getElem _ _ hc2]
    rcases Nat.eq_or_lt_of_le hcc with rfl | hlt
    · exact le_rfl
    · exact Nat.le_of_lt_succ (Nat.lt_succ_of_le (List.pairwise_iff_getElem.mp (h2q3cs_sorted _) c c' hc1 hc2 hlt))

end Main

/-- (compact) -/
theorem h2q3ct_compact_done : stub_pi% @h2q3ct_compact.stmt := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  exact h2q3ctc_main h


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the facts of the rows' format used by the plan

Extraction from `I.At` (owner tables and rows), then `|rw s| ≤ rows (gs s)` and
`Σ_s |il s| = Σ_z |route z|`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Facts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) {M : H2MMenu}
  {ps : PlanStage} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rr frr : ℕ}

/-- The facts of `H2MTabsAt'` the plan uses. -/
theorem h2q3ctp_tabs (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    Function.Injective I.gs ∧ (∀ s, 0 < I.O.keys (I.gs s)) ∧
    (∀ z, (I.rl z).Nodup ∧ ∀ g, g ∈ I.O.route z ↔ ∃ s ∈ I.rl z, I.gs s = g) := by
  obtain ⟨-, -, -, -, ⟨-, -, -, -, -, -, -, hT⟩, -⟩ := h
  obtain ⟨hinj, -, -, -, -, -, -, -, hz, -, -, -, -, -, hk, -⟩ := hT
  exact ⟨hinj, hk, fun z => ⟨(hz z).2.2.2.2.1, (hz z).2.2.2.2.2⟩⟩

/-- The facts of `H2Q3CRowsAt'` the plan uses. -/
theorem h2q3ctp_rows (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    ((I.rw s).map I.D.query).Nodup ∧ (I.il s).Nodup ∧ (∀ z, s ∈ I.rl z ↔ ∃ i, (z, i) ∈ I.il s) ∧
    (∀ i < (I.rw s).length, ∃ p ∈ I.il s, p.2 = i) ∧
    ∀ p ∈ I.il s, ∃ h : p.2 < (I.rw s).length,
      I.D.query ((I.rw s).get ⟨p.2, h⟩) = I.D.query p.1 ∧ s ∈ I.rl ((I.rw s).get ⟨p.2, h⟩) := by
  obtain ⟨-, -, -, -, -, hR⟩ := h
  obtain ⟨-, -, hs⟩ := hR
  obtain ⟨-, -, -, -, -, -, -, h1, h2, h3, h4, h5⟩ := hs s
  exact ⟨h1, h2, h3, h4, h5⟩

open Classical in
theorem h2q3ctp_rw_le (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    (I.rw s).length ≤ I.O.rows (I.gs s) := by
  obtain ⟨-, -, hrt⟩ := h2q3ctp_tabs I h
  obtain ⟨hnd, -, -, hcov, hback⟩ := h2q3ctp_rows I h s
  rw [← List.length_map (f := I.D.query), ← List.toFinset_card_of_nodup hnd]
  unfold H2MOwner.rows
  apply Finset.card_le_card
  intro q hq
  rw [List.mem_toFinset, List.mem_map] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  rw [Finset.mem_image]
  refine ⟨_, ?_, rfl⟩
  obtain ⟨p, hp, hpi⟩ := hcov i hi
  obtain ⟨hlt, -, hs⟩ := hback p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(hrt _).2]
  refine ⟨s, ?_, rfl⟩
  have : (I.rw s).get ⟨p.2, hlt⟩ = (I.rw s)[i] := by simp [hpi]
  rwa [this] at hs

open Classical in
theorem h2q3ctp_il_len (h : I.At M ps lim hn source plan b hb mem live rr frr) (s : Fin I.ng) :
    (I.il s).length = (Finset.univ.filter fun z => s ∈ I.rl z).card := by
  obtain ⟨hnd, hil, hiff, -, hback⟩ := h2q3ctp_rows I h s
  have hinj : ∀ p ∈ I.il s, ∀ p' ∈ I.il s, p.1 = p'.1 → p = p' := by
    intro p hp p' hp' h1
    obtain ⟨hl, hq, -⟩ := hback p hp
    obtain ⟨hl', hq', -⟩ := hback p' hp'
    have hq2 : I.D.query ((I.rw s).get ⟨p.2, hl⟩) = I.D.query ((I.rw s).get ⟨p'.2, hl'⟩) := by
      rw [hq, hq', h1]
    have := (List.nodup_iff_injective_get.1 hnd)
    have h3 := @this ⟨p.2, by simpa using hl⟩ ⟨p'.2, by simpa using hl'⟩ (by simpa using hq2)
    have h4 : p.2 = p'.2 := by simpa using congrArg Fin.val h3
    exact Prod.ext h1 h4
  have hmap : ((I.il s).map (·.1)).Nodup := List.Nodup.map_on hinj hil
  rw [← List.length_map (f := (·.1)), ← List.toFinset_card_of_nodup hmap]
  congr 1
  ext z
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    hiff]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩
  · rintro ⟨i, hi⟩; exact ⟨_, hi, rfl⟩

open Classical in
theorem h2q3ctp_il_sum (h : I.At M ps lim hn source plan b hb mem live rr frr) :
    ∑ s, (I.il s).length = ∑ z, (I.O.route z).card := by
  obtain ⟨hinj, -, hrt⟩ := h2q3ctp_tabs I h
  simp only [h2q3ctp_il_len I h, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h1 : I.O.route z = (Finset.univ.filter fun s => s ∈ I.rl z).image I.gs := by
    ext g; simp [(hrt z).2]
  rw [h1, Finset.card_image_of_injective _ hinj, ← Finset.card_filter]

end Facts

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_plan`

The job table and the job decision facts (`H2Q3CPlanAt`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Plan

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ} {jobs : ℕ → SelectorTileScheduledJob (h2q3cjW W x)}

theorem h2q3ctp_job_p (j : ℕ) (hj : j < (h2q3cjJobs I M).length)
    (hJ : H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)) :
    (jobs j).p.rows = h2q3cjRows M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.cols = h2q3cjCols M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.depth = h2q3cjDepth I M (h2q3cjJobs I M)[j].1 ∧
    (jobs j).p.inner = h2q3cjInner M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) ∧
    (jobs j).p.rank = h2q3cjRank M (h2q3cjEntry I M (h2q3cjJobs I M)[j].1) := by
  obtain ⟨hpJ, -⟩ := hJ
  rw [hpJ]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem h2q3ctp_mem_jobs {q : Fin I.ng × ℕ × ℕ} (hq : q ∈ h2q3cjJobs I M) :
    q.2.1 < h2q3cjNR I M q.1 ∧ q.2.2 < h2q3cjNC I M q.1 := by
  unfold h2q3cjJobs at hq
  simp only [List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and] at hq
  obtain ⟨s, rb, hrb, cb, hcb, rfl⟩ := hq
  exact ⟨hrb, hcb⟩

theorem h2q3ctp_entry
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    ∃ a, M.tiles[h2Q3CEntry M I.O (I.gs (h2q3cjJobs I M)[j].1)]? = some a ∧
      (((h2q3cjShapes I M)[j]?).map (·.e)).getD 0 = h2Q3CEntry M I.O (I.gs (h2q3cjJobs I M)[j].1) ∧
      (jobs j).p.rows = a.rows ∧ (jobs j).p.inner = a.inner ∧ (jobs j).p.cols = a.cols ∧
      (jobs j).p.rank = a.rank ∧
      (jobs j).p.depth = (Nat.log a.inner (I.O.keys (I.gs (h2q3cjJobs I M)[j].1))).succ := by
  have hget : (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] := List.getElem?_eq_getElem hj
  obtain ⟨-, -, -, -, hmenu⟩ := hC
  obtain ⟨⟨a, ha⟩, -⟩ := hmenu.2 j hj
  obtain ⟨hr, hc, hd, hi, hk⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have ha' : M.tiles[h2q3cjEntry I M (h2q3cjJobs I M)[j].1]? = some a := ha
  refine ⟨a, ha, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h2q3cjShapes, hget, h2q3cjEntry]
  · rw [hr]; unfold h2q3cjRows; rw [ha']; rfl
  · rw [hi]; unfold h2q3cjInner; rw [ha']; rfl
  · rw [hc]; unfold h2q3cjCols; rw [ha']; rfl
  · rw [hk]; unfold h2q3cjRank; rw [ha']; rfl
  · rw [hd]; unfold h2q3cjDepth h2q3cjInner; rw [ha']; rfl

theorem h2q3ctp_tile_of_entry (M : H2MMenu) (n : ℕ) (e : H2MRate) (he : M.entries[n]? = some e) :
    ∃ t, M.tiles[n]? = some t ∧ (t.rows : ℝ) = (t.inner : ℝ)^e.base.a ∧
      (t.cols : ℝ) = (t.inner : ℝ)^e.base.b ∧ t.inner = e.base.k := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  have hn : n < M.entries.length := (List.getElem?_eq_some_iff.mp he).1
  have hn' : n < M.tiles.length := hl ▸ hn
  have h := hg n hn hn'
  have he' : M.entries[n] = e := by
    rw [List.getElem?_eq_getElem hn] at he; exact Option.some.inj he
  obtain ⟨-, h2, -, -, h5, h6⟩ := h
  refine ⟨M.tiles[n], List.getElem?_eq_getElem hn', ?_, ?_, ?_⟩
  · simpa [he'] using h5
  · simpa [he'] using h6
  · simpa [he'] using h2

theorem h2q3ctp_sum
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j)) :
    ∑ j ∈ Finset.range (h2q3cjJobs I M).length, (jobs j).b.count = ∑ z, (I.O.route z).card := by
  have h1 := h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)
  have h2 : (h2q3cjShapes I M).map (·.c) =
      (List.range (h2q3cjJobs I M).length).map fun j => (jobs j).b.count := by
    apply List.ext_getElem
    · simp [h2q3cjShapes]
    · intro i h1 h2
      simp only [List.getElem_map]
      have hi : i < (h2q3cjJobs I M).length := by simpa [h2q3cjShapes] using h1
      rw [List.getElem_range, (hJobs i hi).2.2.2.2.2.2.2.1]
      simp [h2q3cjShapes, h2q3ctSh]
  rw [h2, h2q3ctb_sum_range] at h1
  rw [h1, ← h2q3ctp_il_sum I hI]
  simp only [h2q3cjF, List.length_flatMap, List.length_map]
  rw [Fin.sum_univ_def]

theorem h2q3ctp_card
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (g : Fin I.O.groups) (e : H2MRate) (he : M.entries[I.O.entry g]? = some e) :
    (Finset.univ.filter (fun j : Fin (h2q3cjJobs I M).length =>
        I.gs ((h2q3cjJobs I M)[j.val]).1 = g)).card ≤
      (I.O.rows g ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.a⌋₊)*(I.D.cols ⌈/⌉ ⌊(I.O.keys g : ℝ)^e.base.b⌋₊) := by
  classical
  obtain ⟨hinj, hkeys, -⟩ := h2q3ctp_tabs I hI
  set F := Finset.univ.filter (fun j : Fin (h2q3cjJobs I M).length =>
        I.gs ((h2q3cjJobs I M)[j.val]).1 = g) with hF
  rcases F.eq_empty_or_nonempty with h0 | ⟨j0, hj0⟩
  · rw [h0]; simp
  have hj0' : I.gs ((h2q3cjJobs I M)[j0.val]).1 = g := (Finset.mem_filter.1 hj0).2
  set s0 := ((h2q3cjJobs I M)[j0.val]).1 with hs0
  have hall : ∀ j ∈ F, ((h2q3cjJobs I M)[j.val]).1 = s0 := fun j hj =>
    hinj ((Finset.mem_filter.1 hj).2.trans hj0'.symm)
  have hnd := h2q3ctc_jobs_nodup I M
  have h1 : F.card ≤ (Finset.range (h2q3cjNR I M s0) ×ˢ Finset.range (h2q3cjNC I M s0)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (((h2q3cjJobs I M)[j.val]).2.1, ((h2q3cjJobs I M)[j.val]).2.2))
    · intro j hj
      have := h2q3ctp_mem_jobs (I := I) (M := M) (List.getElem_mem j.isLt)
      rw [hall j hj] at this
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact this
    · intro j hj j' hj' heq
      have e1 := hall j hj
      have e2 := hall j' hj'
      have : (h2q3cjJobs I M)[j.val] = (h2q3cjJobs I M)[j'.val] := by
        apply Prod.ext (e1.trans e2.symm)
        exact Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
      exact Fin.ext ((hnd.getElem_inj_iff).1 this)
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h1
  refine h1.trans (Nat.mul_le_mul ?_ ?_)
  all_goals
    have hen : h2q3cjEntry I M s0 = I.O.entry g := by
      unfold h2q3cjEntry h2Q3CEntry
      have hgs : I.gs s0 = g := hj0'
      rw [hgs]
      have hlt : I.O.entry g < M.tiles.length := by
        obtain ⟨hl, -⟩ := List.forall₂_iff_get.mp M.hTiles
        rw [← hl]; exact (List.getElem?_eq_some_iff.mp he).1
      simp [hlt]
    obtain ⟨t, ht, hr, hc, hk⟩ := h2q3ctp_tile_of_entry M _ e he
    have hkpos : 0 < I.O.keys g := hj0' ▸ hkeys s0
    have hk1 : 1 < t.inner := by rw [hk]; exact e.base.hk
    have htile : M.tiles[h2q3cjEntry I M s0]? = some t := by rw [hen]; exact ht
    have hrows : h2q3cjRows M (h2q3cjEntry I M s0) = t.rows := by
      unfold h2q3cjRows; rw [htile]; rfl
    have hcols : h2q3cjCols M (h2q3cjEntry I M s0) = t.cols := by
      unfold h2q3cjCols; rw [htile]; rfl
    have hinn : h2q3cjInner M (h2q3cjEntry I M s0) = t.inner := by
      unfold h2q3cjInner; rw [htile]; rfl
    have hdep : h2q3cjDepth I M s0 = Nat.log t.inner (I.O.keys g) + 1 := by
      unfold h2q3cjDepth h2q3cjKeys; rw [hinn, hj0']
  · have hge := h2q3ctp_block_ge t.inner t.rows e.base.a e.base.ha hk1 hr (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.a e.base.ha
    have hRR : h2q3cjR I M s0 = t.rows^(Nat.log t.inner (I.O.keys g) + 1) := by
      unfold h2q3cjR; rw [hrows, hdep]
    have hl := h2q3ctp_rw_le I hI s0
    rw [hj0'] at hl
    exact h2q3ctp_ceil_le hl hpos (hRR ▸ hge)
  · have hge := h2q3ctp_block_ge t.inner t.cols e.base.b e.base.hb hk1 hc (I.O.keys g)
    have hpos := h2q3ctp_floor_pos (I.O.keys g) hkpos e.base.b e.base.hb
    have hCC : h2q3cjC I M s0 = t.cols^(Nat.log t.inner (I.O.keys g) + 1) := by
      unfold h2q3cjC; rw [hcols, hdep]
    exact h2q3ctp_ceil_le le_rfl hpos (hCC ▸ hge)

theorem h2q3ctp_count
    (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    (jobs j).b.count = ((I.il (h2q3cjJobs I M)[j].1).filter fun p =>
      p.2/(jobs j).p.rows^(jobs j).p.depth = h2q3ctRb I M j ∧
        I.D.job p.1/(jobs j).p.cols^(jobs j).p.depth = h2q3ctCb I M j).length := by
  obtain ⟨hr, hc, hd, -, -⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have hR : (jobs j).p.rows^(jobs j).p.depth = h2q3cjR I M (h2q3cjJobs I M)[j].1 := by
    rw [hr, hd]; rfl
  have hC : (jobs j).p.cols^(jobs j).p.depth = h2q3cjC I M (h2q3cjJobs I M)[j].1 := by
    rw [hc, hd]; rfl
  have hcnt := (hJobs j hj).2.2.2.2.2.2.2.1
  have := h2q3ctc_list_get I M (h2q3ctb_row_lt I hI) (h2q3cjJobs I M)[j] _ _ rfl rfl
  rw [hcnt, hR, hC]
  simp only [h2q3ctRb, h2q3ctCb, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
  rw [this]
  simp [h2q3ctSh, h2q3cjCnt]

theorem h2q3ctp_key
    (hJobs : ∀ j (hj : j < (h2q3cjJobs I M).length),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] (jobs j))
    (j : ℕ) (hj : j < (h2q3cjJobs I M).length) (s : Fin I.ng) (p : Fin (h2QReqs x hp) × ℕ) :
    (((h2q3cjJobs I M)[j].1 = s ∧
      p.2/(jobs j).p.rows^(jobs j).p.depth = h2q3ctRb I M j ∧
      I.D.job p.1/(jobs j).p.cols^(jobs j).p.depth = h2q3ctCb I M j) ↔
    (h2q3cjJobs I M)[j] = (s, p.2/h2q3cjR I M s, I.D.job p.1/h2q3cjC I M s)) := by
  obtain ⟨hr, hc, hd, -, -⟩ := h2q3ctp_job_p j hj (hJobs j hj)
  have eR : (jobs j).p.rows^(jobs j).p.depth = h2q3cjR I M (h2q3cjJobs I M)[j].1 := by
    rw [hr, hd]; rfl
  have eC : (jobs j).p.cols^(jobs j).p.depth = h2q3cjC I M (h2q3cjJobs I M)[j].1 := by
    rw [hc, hd]; rfl
  simp only [h2q3ctRb, h2q3ctCb, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
    eR, eC]
  generalize (h2q3cjJobs I M)[j] = q
  obtain ⟨s', rb, cb⟩ := q
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨rfl, h2.symm, h3.symm⟩
  · rintro ⟨rfl, h2, h3⟩
    exact ⟨rfl, h2.symm, h3.symm⟩

theorem h2q3ctp_main
    (h : H2Q3CTHyp W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs) :
    H2Q3CPlanAt M I.O I.gs I.il (h2q3ctTiles I M (h2q3cjW W x) jobs)
      (h2q3ctSOf I M (h2q3cjW W x) jobs) (h2q3ctRb I M) (h2q3ctCb I M) mem live jp r := by
  obtain ⟨hAt, hC, hJobs⟩ := h
  have hAt' := hAt
  obtain ⟨hSeg, hSpan, hfrr, hr6, hI, hjp, hjpS, hjpSeg, -⟩ := hAt'
  obtain ⟨hinj, hkeys, hrt⟩ := h2q3ctp_tabs I hI
  have hrowlt := h2q3ctb_row_lt I hI
  have hjoblt := h2q3ctb_job_lt I hI
  have hnd := h2q3ctc_jobs_nodup I M
  have hget : ∀ j (hj : j < (h2q3cjJobs I M).length), (h2q3cjJobs I M)[j]? = some (h2q3cjJobs I M)[j] :=
    fun j hj => List.getElem?_eq_getElem hj
  refine ⟨hjp, hjpS, ?_, ?_, ?_, ?_⟩
  · intro j
    have := hjpSeg j.val j.isLt
    simpa [h2q3ctSOf, h2q3ctRb, h2q3ctCb, hget j.val j.isLt] using this
  · refine ⟨?_, ?_, ?_⟩
    · intro j
      exact h2q3ctp_entry hC hJobs j.val j.isLt
    · intro g e he
      exact h2q3ctp_card hI hJobs g e he
    · exact h2q3ctp_sum hI hJobs
  · intro j
    exact h2q3ctp_count hI hJobs j.val j.isLt
  · intro s p hpm
    have hR := h2q3ctb_R_pos I M s
    have hC := h2q3ctb_C_pos I M s
    have hq : (s, p.2/h2q3cjR I M s, I.D.job p.1/h2q3cjC I M s) ∈ h2q3cjJobs I M :=
      List.mem_flatMap.2 ⟨s, List.mem_finRange _, List.mem_flatMap.2
        ⟨_, List.mem_range.2 (h2q3ctb_div_lt_ceil hR (hrowlt s p hpm)),
          List.mem_map.2 ⟨_, List.mem_range.2 (h2q3ctb_div_lt_ceil hC (hjoblt p.1)), rfl⟩⟩⟩
    obtain ⟨j0, hj0, hj0e⟩ := List.getElem_of_mem hq
    refine ⟨⟨j0, hj0⟩, (h2q3ctp_key hJobs j0 hj0 s p).2 hj0e, fun j hj => ?_⟩
    have := (h2q3ctp_key hJobs j.val j.isLt s p).1 hj
    exact Fin.ext ((hnd.getElem_inj_iff).1 (this.trans hj0e.symm))

end Plan

/-- (plan) -/
theorem h2q3ct_plan_done : stub_pi% @h2q3ct_plan.stmt := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc jobs h
  exact h2q3ctp_main h


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the generic placed job of a menu action

`h2q3ctjJob`: the port of `l2etJob` from the fixed action
`l2wAction` to any menu action `a`. The rows and columns of the entries are given as words
(`ru t % rows^d`, `cv t % cols^d`) instead of a full grid.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

/-- Positive shape of a menu action. -/
structure H2Q3CTJPos (act : SelectorArenaMenuAction) : Prop where
  rows : 0 < act.rows
  inner : 0 < act.inner
  cols : 0 < act.cols
  rank : 0 < act.rank

/-- The arena of `a` at depth `d`, placed at `st`. -/
def h2q3ctjArena (act : SelectorArenaMenuAction) (st d : ℕ) : SelectorTileArena :=
  ⟨st,act.rows,act.inner,act.cols,act.rank,d⟩

/-- The divisor `scale^d`. -/
def h2q3ctjDiv (act : SelectorArenaMenuAction) (d : ℕ) : ℕ := act.formula.scale.toNat^d

theorem h2q3ctjDiv_pos (act : SelectorArenaMenuAction) (d : ℕ) : 0 < h2q3ctjDiv act d := by
  unfold h2q3ctjDiv
  have : 0 < act.formula.scale.toNat := by have := act.formula.scale_pos; omega
  positivity

variable {act : SelectorArenaMenuAction}

/-! ## Index maps and matrices -/

/-- The row word of entry `t` (base-`rows` digits of `ru t % rows^d`). -/
def h2q3ctjRow (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (ru : ℕ → ℕ) (t : ℕ) :
    Fin d → Fin act.rows :=
  finFunctionFinEquiv.symm ⟨ru t%act.rows^d,Nat.mod_lt _ (Nat.pow_pos hP.rows)⟩

/-- The column word of entry `t`. -/
def h2q3ctjCol (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (cv : ℕ → ℕ) (t : ℕ) :
    Fin d → Fin act.cols :=
  finFunctionFinEquiv.symm ⟨cv t%act.cols^d,Nat.mod_lt _ (Nat.pow_pos hP.cols)⟩

/-- The padded `A` matrix. -/
def h2q3ctjMA (act : SelectorArenaMenuAction) (d : ℕ) (A : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin act.rows) (Fin d → Fin act.inner) ℤ :=
  fun u c => A (finFunctionFinEquiv u).val (finFunctionFinEquiv c).val

/-- The padded `B` matrix. -/
def h2q3ctjMB (act : SelectorArenaMenuAction) (d : ℕ) (B : ℕ → ℕ → ℤ) :
    Matrix (Fin d → Fin act.inner) (Fin d → Fin act.cols) ℤ :=
  fun c v => B (finFunctionFinEquiv c).val (finFunctionFinEquiv v).val

/-- The value of entry `t`. -/
def h2q3ctjVal (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (A B : ℕ → ℕ → ℤ)
    (ru cv : ℕ → ℕ) (t : ℕ) : ℤ :=
  (h2q3ctjMA act d A*h2q3ctjMB act d B) (h2q3ctjRow act hP d ru t) (h2q3ctjCol act hP d cv t)

/-- The gather source of entry `t` in the arena at `st`. -/
def h2q3ctjSrc (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (st d : ℕ) (ru cv : ℕ → ℕ)
    (t : ℕ) : ℕ :=
  selectorTraceAddress (act.rows*act.cols) act.rank d (h2q3ctjArena act st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (h2q3ctjRow act hP d ru t s,h2q3ctjCol act hP d cv t s)))

/-! ## The hypotheses -/

/-- The hypotheses of the placed job: `c = nr·nc` entries, requests `R`, the stage, the offsets base
`ofs`, the ids `P`, `bits`, the arena at `P+c+6+bits` of depth `d`. -/
structure H2Q3CTJOk (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (w d c R stage ofs P bits : ℕ)
    (A B : ℕ → ℕ → ℤ) (ru cv tgt : ℕ → ℕ) : Prop where
  w3 : 3 ≤ w
  r128 : 128 ≤ R
  rs : R+2*c ≤ stage
  so : stage ≤ ofs
  op : ofs ≤ P
  tgtLt : ∀ i < c, ofs+tgt i < P
  top : ((h2q3ctjArena act (P+c+6+bits) d).endAddress : ℤ) < (2 : ℤ)^(w-1)
  div : bits = 0 ∨ h2q3ctjDiv act d*2^bits < 2^(w-1)
  val : ∀ t < c, (h2q3ctjVal act hP d A B ru cv t).natAbs < 2^bits

/-! ## Arena arithmetic -/

theorem h2q3ctj_arena_chain (act : SelectorArenaMenuAction) (st d : ℕ) :
    let p := h2q3ctjArena act st d
    st+2 ≤ p.metadata.start ∧ p.leftInput = p.metadata.start+51 ∧
      p.metadata.start+51 ≤ p.leftInput ∧ p.leftInput ≤ p.rightInput ∧ p.rightInput ≤ p.leftWork ∧
      p.leftWork ≤ p.outputWork ∧
      p.outputWork+selectorTraceSpace (p.rows*p.cols) p.rank p.depth ≤ p.endAddress := by
  intro p
  simp only [p,SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,h2q3ctjArena]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> first | omega | rfl | simp

theorem h2q3ctj_src_bounds (hP : H2Q3CTJPos act) (st d : ℕ) (ru cv : ℕ → ℕ) (t : ℕ) :
    (h2q3ctjArena act st d).outputWork ≤ h2q3ctjSrc act hP st d ru cv t ∧
      h2q3ctjSrc act hP st d ru cv t < (h2q3ctjArena act st d).endAddress := by
  have h := selectorTraceAddress_mem (act.rows*act.cols) act.rank d
    (h2q3ctjArena act st d).outputWork
    (finFunctionFinEquiv (fun s => finProdFinEquiv (h2q3ctjRow act hP d ru t s,h2q3ctjCol act hP d cv t s)))
  obtain ⟨-,-,-,-,-,-,h7⟩ := h2q3ctj_arena_chain act st d
  have hp : 0 < act.rank^d := Nat.pow_pos hP.rank
  -- the trace space ends before the reserves
  have hE : (h2q3ctjArena act st d).outputWork+selectorTraceSpace (act.rows*act.cols)
      act.rank d < (h2q3ctjArena act st d).endAddress := by
    have : (h2q3ctjArena act st d).outputWork+selectorTraceSpace (act.rows*act.cols)
        act.rank d+act.rank ≤ (h2q3ctjArena act st d).endAddress := by
      simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
        SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
        SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth,h2q3ctjArena]
      omega
    have := hP.rank
    omega
  exact ⟨h.1,by unfold h2q3ctjSrc; omega⟩


theorem h2q3ctj_arena_end (act : SelectorArenaMenuAction) (st d : ℕ) :
    (h2q3ctjArena act st d).endAddress = st+(h2q3ctjArena act 0 d).endAddress := by
  simp only [SelectorTileArena.endAddress,SelectorTileArena.records,SelectorTileArena.stack,
    SelectorTileArena.offset,SelectorTileArena.space,SelectorTileArena.power,
    SelectorTileArena.outputWork,SelectorTileArena.products,SelectorTileArena.rightWork,
    SelectorTileArena.leftWork,SelectorTileArena.rightInput,SelectorTileArena.leftInput,
    SelectorTileArena.metadata,SelectorTileMetadataLayout.limit,SelectorTileArena.outCoef,
    SelectorTileArena.rightCoef,SelectorTileArena.leftCoef,h2q3ctjArena,SelectorTileArena.reserve,SelectorTileArena.outWidth,SelectorTileArena.leftWidth,SelectorTileArena.rightWidth]
  omega

/-- Entries of the division table are below `divisor·2^bits`. -/
theorem h2q3ctj_wordDivisionTable_lt {d k e : ℕ} (hd : 0 < d) (he : e ∈ wordDivisionTable d k) :
    e < d*2^k := by
  induction k generalizing d with
  | zero => simp [wordDivisionTable] at he
  | succ k ih =>
    simp only [wordDivisionTable,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · have := ih (by omega) he
      calc e < 2*d*2^k := this
        _ = d*2^(k+1) := by ring
    · have : 1 < 2^(k+1) := Nat.one_lt_two_pow (by omega)
      nlinarith

/-! ## The divisor, the batch and the scatter -/

section Build

variable {hP : H2Q3CTJPos act} {w d c R stage ofs P bits : ℕ} {A B : ℕ → ℕ → ℤ} {ru cv tgt : ℕ → ℕ}

theorem H2Q3CTJOk.lin (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    128 ≤ R ∧ R+2*c ≤ stage ∧ stage ≤ ofs ∧ ofs ≤ P := ⟨h.r128,h.rs,h.so,h.op⟩

theorem H2Q3CTJOk.endN (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    P+c+6+bits ≤ (h2q3ctjArena act (P+c+6+bits) d).endAddress ∧
      (h2q3ctjArena act (P+c+6+bits) d).endAddress < 2^(w-1) :=
  ⟨(h2q3ctjArena act (P+c+6+bits) d).start_le_endAddress,by exact_mod_cast h.top⟩

theorem H2Q3CTJOk.w0 (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : 0 < w := by
  have := h.w3; omega

theorem H2Q3CTJOk.tableTop (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) < (2 : ℤ)^(w-1) := by
  obtain ⟨h1,h2⟩ := h.endN
  have : P+c+6+bits < 2^(w-1) := by omega
  exact_mod_cast this

/-- The division descriptor: table at `P+c+6`. -/
def h2q3ctjDivisor (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileBatchReadDivisor w where
  table := ((P+c+6 : ℕ) : ℤ)
  divisor := h2q3ctjDiv act d
  bits := bits
  word := h.w0
  divisorPos := h2q3ctjDiv_pos act d
  tableLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 10 ≤ P+c+6 by omega)
  tableUpper := h.tableTop
  bitsFit := by
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show bits ≤ 2^(w-1) by omega)
  tableFit := by
    intro e he
    rcases h.div with h0 | h1
    · subst h0; simp [wordDivisionTable] at he
    · have := h2q3ctj_wordDivisionTable_lt (h2q3ctjDiv_pos act d) he
      have h2 : (e : ℤ) < ((2^(w-1) : ℕ) : ℤ) := by exact_mod_cast this.trans h1
      simpa using h2

theorem h2q3ctjDivisor_protected (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (z : ℤ)
    (h10 : 10 ≤ z) (hz : z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6+bits : ℕ) : ℤ) ≤ z) :
    (h2q3ctjDivisor h).Protected z := by
  refine ⟨h10,?_⟩
  change z < ((P+c+6 : ℕ) : ℤ) ∨ ((P+c+6 : ℕ) : ℤ)+(bits : ℤ) ≤ z
  push_cast at hz ⊢
  omega

theorem h2q3ctj_src_arena (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (t : ℕ) :
    P+c+6+bits+2 ≤ h2q3ctjSrc act hP (P+c+6+bits) d ru cv t ∧ h2q3ctjSrc act hP (P+c+6+bits) d ru cv t < 2^(w-1) := by
  obtain ⟨h1,-,h3,a,b,h6,-⟩ := h2q3ctj_arena_chain act (P+c+6+bits) d
  obtain ⟨s1,s2⟩ := h2q3ctj_src_bounds hP (P+c+6+bits) d ru cv t
  obtain ⟨e1,e2⟩ := h.endN
  have h0 : (h2q3ctjArena act (P+c+6+bits) d).metadata.start ≥ P+c+6+bits+2 := h1
  omega

/-- The batch: state `65`, requests `R`, results `R+c`. -/
def h2q3ctjBatch (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileBatch (h2q3ctjDivisor h) where
  state := 65
  requests := R
  results := ((R+c : ℕ) : ℤ)
  count := c
  source := fun t => (h2q3ctjSrc act hP (P+c+6+bits) d ru cv t : ℤ)
  value := h2q3ctjVal act hP d A B ru cv
  stateLower := by norm_num
  stateFrame := fun z h1 h2 => h2q3ctjDivisor_protected h z (by omega) (Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    have : (77 : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show 77 ≤ P+c+6 by omega)
    omega))
  requestLower := by have := h.r128; push_cast; omega
  resultLower := by push_cast; omega
  addressUpper := by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    exact_mod_cast (show R+c+c < 2^(w-1) by omega)
  requestFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by omega) (Or.inl (by
      exact_mod_cast (show R+j < P+c+6 by omega)))
  resultFrame := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by push_cast; omega) (Or.inl (by
      exact_mod_cast (show R+c+j < P+c+6 by omega)))
  sourceFrame := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjDivisor_protected h _ (by omega) (Or.inr (by exact_mod_cast (show P+c+6+bits ≤ _ by omega)))
  sourceOutsideState := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show 65+12 ≤ _ by omega)
  sourceOutsideResults := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    obtain ⟨a,b,e,f⟩ := h.lin
    right; exact_mod_cast (show R+c+c ≤ _ by omega)
  sourceWord := fun j hj => by
    obtain ⟨s1,s2⟩ := h2q3ctj_src_arena h j
    exact_mod_cast s2
  valueBits := h.val
  scaledWord := fun j hj => by
    have hv := h.val j hj
    rw [Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    rcases h.div with h0 | h1
    · subst h0
      have : (h2q3ctjVal act hP d A B ru cv j).natAbs = 0 := by simpa using hv
      rw [this]; simp
    · have : h2q3ctjDiv act d*(h2q3ctjVal act hP d A B ru cv j).natAbs < 2^(w-1) :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hv.le) h1
      exact_mod_cast this

theorem h2q3ctjBatch_caller (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) (z : ℤ)
    (hz : z = 64 ∨ (77 ≤ z ∧ z < 128) ∨ ((stage : ℤ) ≤ z ∧ z < ((P+c+6 : ℕ) : ℤ))) :
    (h2q3ctjBatch h).RuntimeCallerCell (P+c+6+bits) z := by
  obtain ⟨a,b,e,f⟩ := h.lin
  have hS : (128 : ℤ) ≤ (R : ℤ) := by exact_mod_cast a
  have hS2 : ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ (stage : ℤ) := by exact_mod_cast (show R+c+c ≤ stage by omega)
  have hS3 : (stage : ℤ) ≤ ((P+c+6 : ℕ) : ℤ) := by exact_mod_cast (show stage ≤ P+c+6 by omega)
  have hS4 : ((P+c+6 : ℕ) : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ) := by exact_mod_cast (show P+c+6 ≤ P+c+6+bits by omega)
  have hS5 : (R : ℤ)+(c : ℤ) ≤ ((R+c : ℕ) : ℤ) := by push_cast; omega
  have hT : z < ((P+c+6 : ℕ) : ℤ) := by omega
  refine ⟨by omega,by omega,h2q3ctjDivisor_protected h z (by omega) (Or.inl hT),by omega,?_,?_⟩
  · change z < (R : ℤ) ∨ (R : ℤ)+(c : ℤ) ≤ z
    omega
  · change z < ((R+c : ℕ) : ℤ) ∨ ((R+c : ℕ) : ℤ)+(c : ℤ) ≤ z
    omega

/-- The scatter: descriptor at `P+c`, base `stage`, ids at `P`, requests the targets. -/
def h2q3ctjScatter (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    SelectorTileRuntimeScatter (h2q3ctjBatch h) (P+c+6+bits) (P : ℤ) (fun i => (tgt i : ℤ)) where
  desc := ((P+c : ℕ) : ℤ)
  base := stage
  mailbox := h2q3ctjBatch_caller h 64 (Or.inl rfl)
  descriptor := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+c+k by omega),by exact_mod_cast (show P+c+k < P+c+6 by omega)⟩))
  idsProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by
      exact_mod_cast (show stage ≤ P+k by omega),by exact_mod_cast (show P+k < P+c+6 by omega)⟩))
  targetProtected := fun k hk => by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    exact h2q3ctjBatch_caller h _ (Or.inr (Or.inr ⟨by omega,by
      exact_mod_cast (show stage+tgt k < P+c+6 by omega)⟩))
  apartIds := fun k hk => Or.inl (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change k < c at hk
    have := h.tgtLt k hk
    change (stage : ℤ)+(tgt k : ℤ) < (P : ℤ)
    omega)

/-- The left packed input: the trace read words of `A`. -/
def h2q3ctjInL (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (h2q3ctjArena act st d).leftInput ≤ a ∧
      a-(h2q3ctjArena act st d).leftInput < ((h2q3ctjArena act st d).leftWidth)^d then
    selectorTraceReadMatrices (h2q3ctjMA act d A) (h2q3ctjMB act d B)
      (Sum.inl (finFunctionFinEquiv.symm ⟨a-(h2q3ctjArena act st d).leftInput,hh.2⟩))
  else 0

/-- The right packed input: the trace read words of `B`. -/
def h2q3ctjInR (st d : ℕ) (A B : ℕ → ℕ → ℤ) (a : ℕ) : ℤ :=
  if hh : (h2q3ctjArena act st d).rightInput ≤ a ∧
      a-(h2q3ctjArena act st d).rightInput < ((h2q3ctjArena act st d).rightWidth)^d then
    selectorTraceReadMatrices (h2q3ctjMA act d A) (h2q3ctjMB act d B)
      (Sum.inr (finFunctionFinEquiv.symm ⟨a-(h2q3ctjArena act st d).rightInput,hh.2⟩))
  else 0

theorem h2q3ctj_fits (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) :
    (h2q3ctjArena act (P+c+6+bits) d).Fits w :=
  ⟨h.w3,by obtain ⟨a,b,e,f⟩ := h.lin; change 46 ≤ P+c+6+bits; omega,
    hP.rows,hP.inner,hP.cols,hP.rank,h.top⟩

/-- The placed job. -/
def h2q3ctjJob (h : H2Q3CTJOk act hP w d c R stage ofs P bits A B ru cv tgt) : SelectorTileScheduledJob w where
  p := h2q3ctjArena act (P+c+6+bits) d
  h := h2q3ctj_fits h
  F := act.formula
  d := h2q3ctjDivisor h
  b := h2q3ctjBatch h
  inputL := h2q3ctjInL (P+c+6+bits) d A B
  inputR := h2q3ctjInR (P+c+6+bits) d A B
  A := h2q3ctjMA act d A
  B := h2q3ctjMB act d B
  rows := h2q3ctjRow act hP d ru
  cols := h2q3ctjCol act hP d cv
  ids := P
  offsets := ofs
  tile := 0
  request := fun i => (tgt i : ℤ)
  offset := fun t => (h2q3ctjSrc act hP (P+c+6+bits) d ru cv t : ℤ)
  state := rfl
  reqEnd := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ ((P+c+6+bits : ℕ) : ℤ)
    exact_mod_cast (show R+c ≤ P+c+6+bits by omega)
  arenaLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change 81 ≤ P+c+6+bits; omega
  idsLower := by obtain ⟨a,b,e,f⟩ := h.lin; exact_mod_cast (show 81 ≤ P by omega)
  idsEnd := by
    obtain ⟨h1,h2⟩ := h.endN
    change (P : ℤ)+(c : ℤ) < _
    exact_mod_cast (show P+c < 2^(w-1) by omega)
  idsApart := Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (R : ℤ)+(c : ℤ) ≤ P; exact_mod_cast (show R+c ≤ P by omega))
  offsetsAddr := fun j hj => by
    obtain ⟨a,b,e,f⟩ := h.lin
    obtain ⟨h1,h2⟩ := h.endN
    change j < c at hj
    have := h.tgtLt j hj
    refine ⟨by exact_mod_cast (show 81 ≤ ofs+tgt j by omega),
      by exact_mod_cast (show ofs+tgt j < 2^(w-1) by omega),Or.inr ?_⟩
    change (R : ℤ)+(c : ℤ) ≤ (ofs : ℤ)+(tgt j : ℤ)
    exact_mod_cast (show R+c ≤ ofs+tgt j by omega)
  gatherSource := fun j hj => by simp [h2q3ctjBatch]
  scale := by
    change ((h2q3ctjDiv act d : ℕ) : ℤ) = act.formula.scale^d
    unfold h2q3ctjDiv
    push_cast
    rw [Int.toNat_of_nonneg act.formula.scale_pos.le]
  source := fun a ha => rfl
  value := fun a ha => rfl
  packL := fun x => by
    simp only [h2q3ctjInL]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  packR := fun x => by
    simp only [h2q3ctjInR]
    rw [dite_cond_eq_true (eq_true ⟨Nat.le_add_right _ _,by rw [Nat.add_sub_cancel_left]; exact (finFunctionFinEquiv x).isLt⟩)]
    congr 2
    apply finFunctionFinEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Fin.ext (Nat.add_sub_cancel_left _ _)
  scatter := h2q3ctjScatter h
  scatterLower := by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (81 : ℤ) ≤ ((P+c : ℕ) : ℤ); exact_mod_cast (show 81 ≤ P+c by omega)
  controls := fun z h1 h2 => h2q3ctjBatch_caller h z (Or.inr (Or.inl ⟨h1,by omega⟩))
  targetsApart := fun j hj => Or.inr (by
    obtain ⟨a,b,e,f⟩ := h.lin
    change (80 : ℤ) < (stage : ℤ)+(tgt j : ℤ)
    have : (80 : ℤ) < (stage : ℤ) := by exact_mod_cast (show 80 < stage by omega)
    omega)

end Build

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: arithmetic of the placed jobs (digits, trace addresses, values)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem h2q3ctj_digit (a R d s : ℕ) (hs : s < d) : a%R^d/R^s%R = a/R^s%R := by
  obtain ⟨e,rfl⟩ : ∃ e, d = s+1+e := ⟨d-s-1,by omega⟩
  have hp : R^(s+1+e) = R^s*(R*R^e) := by ring
  rw [hp,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]

theorem h2q3ctj_src_eq (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (st d : ℕ)
    (ru cv : ℕ → ℕ) (t : ℕ) :
    h2q3ctjSrc act hP st d ru cv t = (h2q3ctjArena act st d).outputWork+
      selectorTraceOffset (act.rows*act.cols) act.rank d+
      h2q3cjOIdx act.rows act.cols d (ru t) (cv t) := by
  unfold h2q3ctjSrc selectorTraceAddress h2q3cjOIdx
  congr 1
  rw [finFunctionFinEquiv_apply,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finProdFinEquiv_apply_val]
  unfold h2q3ctjRow h2q3ctjCol
  rw [finFunctionFinEquiv_symm_apply_val,finFunctionFinEquiv_symm_apply_val]
  simp only
  rw [h2q3ctj_digit _ _ _ _ s.2,h2q3ctj_digit _ _ _ _ s.2]
  ring

theorem h2q3ctj_mul_eq (act : SelectorArenaMenuAction) (d : ℕ) (A B : ℕ → ℕ → ℤ)
    (u : Fin d → Fin act.rows) (v : Fin d → Fin act.cols) :
    (h2q3ctjMA act d A*h2q3ctjMB act d B) u v =
      ∑ c ∈ Finset.range (act.inner^d), A (finFunctionFinEquiv u).val c*B c (finFunctionFinEquiv v).val := by
  rw [Matrix.mul_apply]
  unfold h2q3ctjMA h2q3ctjMB
  rw [← Fin.sum_univ_eq_sum_range (fun c => A (finFunctionFinEquiv u).val c*B c (finFunctionFinEquiv v).val)
    (act.inner^d)]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)

theorem h2q3ctj_row_val (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (ru : ℕ → ℕ)
    (t : ℕ) : (finFunctionFinEquiv (h2q3ctjRow act hP d ru t)).val = ru t%act.rows^d := by
  unfold h2q3ctjRow
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)

theorem h2q3ctj_col_val (act : SelectorArenaMenuAction) (hP : H2Q3CTJPos act) (d : ℕ) (cv : ℕ → ℕ)
    (t : ℕ) : (finFunctionFinEquiv (h2q3ctjCol act hP d cv t)).val = cv t%act.cols^d := by
  unfold h2q3ctjCol
  exact congrArg Fin.val (finFunctionFinEquiv.apply_symm_apply _)

theorem h2q3ctj_div_lt (D w : ℕ) (hD : 0 < D) (hw : Nat.log 2 D+2 ≤ w) :
    D*2^(w-2-Nat.log 2 D) < 2^(w-1) := by
  have h1 : D < 2^(Nat.log 2 D+1) := Nat.lt_pow_succ_log_self (by norm_num) D
  calc D*2^(w-2-Nat.log 2 D) < 2^(Nat.log 2 D+1)*2^(w-2-Nat.log 2 D) :=
        Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    _ = 2^(w-1) := by rw [← pow_add]; congr 1; omega

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: raw layout arithmetic of the placed jobs
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section Lay

variable (M : H2MMenu) (w : ℕ) (S : List H2Q3CJShape)

theorem h2q3ctjl_sum_split (f : H2Q3CJShape → ℕ) (j : ℕ) (hj : j < S.length) :
    (S.map f).sum = ((S.take j).map f).sum + f S[j] + ((S.drop (j+1)).map f).sum := by
  have h1 : S = S.take j ++ S[j] :: S.drop (j+1) := by
    conv_lhs => rw [← List.take_append_drop j S, List.drop_eq_getElem_cons hj]
  conv_lhs => rw [h1]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem h2q3ctjl_req (j : ℕ) (hj : j < S.length) :
    128 ≤ h2q3cjReq S j ∧ h2q3cjReq S j+2*S[j].c ≤ h2q3cjStage S := by
  have := h2q3ctjl_sum_split S (·.c) j hj
  simp only [h2q3cjReq, h2q3cjStage, h2q3cjWidth]
  omega

theorem h2q3ctjl_chain (j : ℕ) (hj : j < S.length) :
    h2q3cjStage S ≤ h2q3cjBank S ∧ h2q3cjBank S ≤ h2q3cjP M w S j ∧
      h2q3cjBank S+h2q3cjWidth S ≤ h2q3cjP M w S j ∧
      h2q3cjP M w S j+h2q3cjBlk M w S[j] ≤ h2q3cjHi M w S := by
  have := h2q3ctjl_sum_split S (h2q3cjBlk M w) j hj
  simp only [h2q3cjStage, h2q3cjBank, h2q3cjBase, h2q3cjP, h2q3cjHi, h2q3cjWidth]
  omega

end Lay

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: the placed job `j`

`h2q3ctj_one`: the job `h2q3ctjJob` of the entry's action, from JC and the arithmetic facts
`H2Q3CTCtx`, satisfies `H2Q3CTJobAt`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open scoped Matrix

noncomputable section

theorem h2q3ctj_tile_pos (M : H2MMenu) (a : SelectorArenaMenuAction) (ha : a ∈ M.tiles) :
    H2Q3CTJPos a := by
  obtain ⟨h1, h2, h3⟩ := h2q3ctb_tile_pos M a ha
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp M.hTiles
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have h := hg i (by omega) hi
  obtain ⟨e1, e2, e3, e4, -, -⟩ := h
  have hL := (M.entries.get ⟨i, by omega⟩).base.hLeft
  have : 0 < M.tiles[i].rows*M.tiles[i].inner := Nat.mul_pos h1 (by omega)
  simp only [List.get_eq_getElem] at e1 e2 e4
  refine ⟨h1, by omega, h2, ?_⟩
  rw [e1, e2] at this
  rw [e4]
  exact lt_of_lt_of_le this hL

section One

variable {W : ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
  {I : H2Q3CIn x hp} {rr frr jp lt zt spc : ℕ}

theorem h2q3ctj_cell_lt (hI : I.At M ps lim hn source plan b hb mem live rr frr)
    (q : Fin I.ng × ℕ × ℕ) (i : ℕ) (hi : i < (h2q3cjIdx I M q).length) :
    h2q3cjCellOf I M q i < (h2q3cjF I).length := by
  obtain ⟨t, -, ht, -, hcell, -⟩ := h2q3ctc_inc I M q i hi
  rw [hcell]
  exact (h2q3ctc_zl I _ (h2q3ctc_pos_lt I q.1 t ht)).1

theorem h2q3ctj_one (hAt : H2Q3CJCAt W M ps lim x hp hn source plan b hb mem live r fr I rr frr jp lt zt spc)
    (hC : H2Q3CTCtx I M (h2q3cjW W x) lim mem) (j : ℕ) (hj : j < (h2q3cjJobs I M).length) :
    ∃ J : SelectorTileScheduledJob (h2q3cjW W x),
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] J := by
  classical
  have hI : I.At M ps lim hn source plan b hb mem live rr frr := hAt.2.2.2.2.1
  obtain ⟨h12, -, -, hhi, hmenu⟩ := hC
  obtain ⟨⟨a, ha⟩, hlog, hval, -, -⟩ := hmenu.2 j hj
  obtain ⟨q, hq⟩ : ∃ q, q = (h2q3cjJobs I M)[j] := ⟨_, rfl⟩
  rw [← hq] at ha hlog hval ⊢
  have hjS : j < (h2q3cjShapes I M).length := by simpa [h2q3cjShapes] using hj
  have hSj : (h2q3cjShapes I M)[j] = ⟨h2q3cjEntry I M q.1, h2q3cjDepth I M q.1, h2q3cjCnt I M q⟩ := by
    simp [h2q3cjShapes, hq]
  have ha' : M.tiles[h2q3cjEntry I M q.1]? = some a := ha
  have hP := h2q3ctj_tile_pos M a (List.mem_of_getElem? ha')
  generalize hw : h2q3cjW W x = w at *
  set S := h2q3cjShapes I M with hS
  have hjS' : j < S.length := hjS
  set e := h2q3cjEntry I M q.1 with he
  set d := h2q3cjDepth I M q.1 with hd
  have hrowsE : h2q3cjRows M e = a.rows := by unfold h2q3cjRows; rw [ha']; rfl
  have hinnE : h2q3cjInner M e = a.inner := by unfold h2q3cjInner; rw [ha']; rfl
  have hcolsE : h2q3cjCols M e = a.cols := by unfold h2q3cjCols; rw [ha']; rfl
  have hrankE : h2q3cjRank M e = a.rank := by unfold h2q3cjRank; rw [ha']; rfl
  have hdivE : h2q3cjDiv M e d = h2q3ctjDiv a d := by
    unfold h2q3cjDiv h2q3cjScale h2q3ctjDiv; rw [ha']; rfl
  have hArena : ∀ st, h2q3cjArena M st e d = h2q3ctjArena a st d := by
    intro st; simp only [h2q3cjArena, h2q3ctjArena, hrowsE, hinnE, hcolsE, hrankE]
  have hR : h2q3cjR I M q.1 = a.rows^d := by unfold h2q3cjR; rw [hrowsE]
  have hCc : h2q3cjC I M q.1 = a.cols^d := by unfold h2q3cjC; rw [hcolsE]
  obtain ⟨hr128, hrs⟩ := h2q3ctjl_req S j hjS'
  obtain ⟨hsb, hbp, hbwp, hphi⟩ := h2q3ctjl_chain M w S j hjS'
  rw [hSj] at hrs hphi
  simp only at hrs hphi
  have hwidth : h2q3cjWidth S = (h2q3cjF I).length := by
    exact h2q3ctb_cnt_sum I M (h2q3ctb_row_lt I hI) (h2q3ctb_job_lt I hI)
  obtain ⟨ru, hru⟩ : ∃ ru : ℕ → ℕ, ru = fun t => ((h2q3cjInc I M q t).map fun p => p.2 % h2q3cjR I M q.1).getD 0 :=
    ⟨_, rfl⟩
  obtain ⟨cv, hcv⟩ : ∃ cv : ℕ → ℕ, cv = fun t => ((h2q3cjInc I M q t).map fun p => I.D.job p.1 % h2q3cjC I M q.1).getD 0 :=
    ⟨_, rfl⟩
  have hOk : H2Q3CTJOk a hP w d (h2q3cjCnt I M q) (h2q3cjReq S j) (h2q3cjStage S) (h2q3cjBank S)
      (h2q3cjP M w S j) (h2q3cjBits M w e d) (h2q3ctA I M q) (h2q3ctB I M mem q) ru cv
      (h2q3cjCellOf I M q) := by
    have hblk : h2q3cjBlk M w ⟨e,d,h2q3cjCnt I M q⟩ =
        h2q3cjCnt I M q+6+h2q3cjBits M w e d+((h2q3ctjArena a 0 d).endAddress+1) := by
      unfold h2q3cjBlk h2q3cjSpan; rw [hArena]
    have hRpos := h2q3ctb_R_pos I M q.1
    refine ⟨by omega, hr128, hrs, hsb, hbp, ?_, ?_, ?_, ?_⟩
    · intro i hi
      have hlt := h2q3ctj_cell_lt hI q i hi
      omega
    · rw [h2q3ctj_arena_end]
      have h5 : h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d+(h2q3ctjArena a 0 d).endAddress <
          2^(w-1) := by
        rw [hblk] at hphi
        omega
      exact_mod_cast h5
    · right
      have h6 := h2q3ctj_div_lt (h2q3ctjDiv a d) w (h2q3ctjDiv_pos a d) (by rw [← hdivE]; exact hlog)
      have : h2q3cjBits M w e d = w-2-Nat.log 2 (h2q3ctjDiv a d) := by
        unfold h2q3cjBits; rw [hdivE]
      rw [this]; exact h6
    · intro t ht
      obtain ⟨t', -, ht', hinc, -⟩ := h2q3ctc_inc I M q t ht
      have hru' : ru t = (I.il q.1)[t'].2 % h2q3cjR I M q.1 := by simp [hru, hinc]
      have hcv' : cv t = I.D.job (I.il q.1)[t'].1 % h2q3cjC I M q.1 := by simp [hcv, hinc]
      unfold h2q3ctjVal
      rw [h2q3ctj_mul_eq, h2q3ctj_row_val, h2q3ctj_col_val, hru', hcv', hR, hCc, Nat.mod_mod, Nat.mod_mod]
      have hCpos := h2q3ctb_C_pos I M q.1
      rw [← hR, ← hCc]
      have := hval ((I.il q.1)[t'].2 % h2q3cjR I M q.1) (Nat.mod_lt _ hRpos)
        (I.D.job (I.il q.1)[t'].1 % h2q3cjC I M q.1) (Nat.mod_lt _ hCpos)
      simp only [h2q3ctSh] at this
      rw [show h2q3cjInner M (h2q3cjEntry I M q.1) = a.inner from hinnE] at this
      exact this
  refine ⟨h2q3ctjJob hOk, ?_⟩
  refine ⟨(hArena _).symm, ⟨a, ha', rfl, rfl⟩, rfl, hdivE.symm, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, ?_, fun u c => rfl, fun c v => rfl⟩
  intro i hi
  obtain ⟨t, -, ht, hinc, hcell, -⟩ := h2q3ctc_inc I M q i hi
  have hru' : ru i = (I.il q.1)[t].2 % h2q3cjR I M q.1 := by simp [hru, hinc]
  have hcv' : cv i = I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1 := by simp [hcv, hinc]
  refine ⟨rfl, _, hinc, ?_, ?_, ?_⟩
  · show ((h2q3ctjSrc a hP (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) d ru cv i : ℕ) : ℤ) = _
    rw [h2q3ctj_src_eq, hru', hcv']
    unfold h2q3cjOffW
    have hN : (h2q3ctjArena a (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) d).outputWork+
        selectorTraceOffset (a.rows*a.cols) a.rank d+
        h2q3cjOIdx a.rows a.cols d ((I.il q.1)[t].2 % h2q3cjR I M q.1)
          (I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1) =
        (h2q3cjArena M (h2q3cjP M w S j+h2q3cjCnt I M q+6+h2q3cjBits M w e d) e d).outputWork+
        selectorTraceOffset (h2q3cjRows M e*h2q3cjCols M e) (h2q3cjRank M e) d+
        h2q3cjOIdx (h2q3cjRows M e) (h2q3cjCols M e) d ((I.il q.1)[t].2 % h2q3cjR I M q.1)
          (I.D.job (I.il q.1)[t].1 % h2q3cjC I M q.1) := by
      rw [hArena, hrowsE, hcolsE, hrankE]
    exact_mod_cast hN
  · show (finFunctionFinEquiv (h2q3ctjRow a hP d ru i)).val = _
    rw [h2q3ctj_row_val, hru', hR, Nat.mod_mod]
  · show (finFunctionFinEquiv (h2q3ctjCol a hP d cv i)).val = _
    rw [h2q3ctj_col_val, hcv', hCc, Nat.mod_mod]

end One

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs` tiles: `h2q3ct_job`

The placed jobs, from `h2q3ctj_one` (one job per index below the plan length).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A trivial `1×1×1` formula, for the junk job. -/
def h2q3ctjTrivialF : ScaledIntegerSelectorFormula 1 1 1 1 where
  formula := ⟨fun _ _ => 1, fun _ _ => 1, fun _ _ => 1⟩
  scale := 1
  scale_pos := by norm_num
  coeff := by decide

def h2q3ctjTrivial : SelectorArenaMenuAction := ⟨1,1,1,1,h2q3ctjTrivialF⟩

theorem h2q3ctjTrivial_pos : H2Q3CTJPos h2q3ctjTrivial := ⟨by decide, by decide, by decide, by decide⟩

/-- The junk job (every `j ≥ total`). -/
theorem h2q3ctj_junk {w : ℕ} (hw : 12 ≤ w) : Nonempty (SelectorTileScheduledJob w) := by
  have hE : (h2q3ctjArena h2q3ctjTrivial (128+0+6+0) 0).endAddress = 260 := by decide
  have h2 : 2^11 ≤ 2^(w-1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hOk : H2Q3CTJOk h2q3ctjTrivial h2q3ctjTrivial_pos w 0 0 128 128 128 128 0
      (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
    refine ⟨by omega, le_rfl, by omega, le_rfl, le_rfl, fun i hi => by omega, ?_, Or.inl rfl,
      fun t ht => by omega⟩
    rw [hE]
    have : (260 : ℕ) < 2^(w-1) := by omega
    exact_mod_cast this
  exact ⟨h2q3ctjJob hOk⟩

/-- (job) -/
theorem h2q3ct_job_done : stub_pi% @h2q3ct_job.stmt := by
  intro W M ps lim x _ hp hn source plan b hb mem live r fr I rr frr jp lt zt spc h hC
  classical
  have hex : ∀ j, ∃ J : SelectorTileScheduledJob (h2q3cjW W x), ∀ hj : j < (h2q3cjJobs I M).length,
      H2Q3CTJobAt I M (h2q3cjW W x) mem j (h2q3cjJobs I M)[j] J := by
    intro j
    by_cases hj : j < (h2q3cjJobs I M).length
    · obtain ⟨J, hJ⟩ := h2q3ctj_one h hC j hj
      exact ⟨J, fun _ => hJ⟩
    · exact ⟨(h2q3ctj_junk hC.1).some, fun h => absurd h hj⟩
  choose jobs hjobs using hex
  exact ⟨jobs, hjobs⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

end
