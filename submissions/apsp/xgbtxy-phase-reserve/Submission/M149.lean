import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Data.Int.Star
import Mathlib.Data.Nat.Log
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linarith.Lemmas
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Zify
import Submission.M117
import Submission.M122
import Submission.M123
import Submission.M127
import Submission.M128
import Submission.M129
import Submission.M130
import Submission.M140
import Submission.M4
import Submission.M41
import Submission.M58
import Submission.M6
import Submission.M71
import Submission.M73
import Submission.M75
import Submission.M76
import Submission.M77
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
# H2 / Q3, bank `tabs`: frame of the words record
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem H2Q3KWordsAt.frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    {D : H2ADict x hp} {e : D.I ≃ Fin (h2QSites x hp)} {r₁ fr₁ dsc r fr : ℕ}
    (h : H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem live D e r₁ fr₁ dsc r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3KWordsAt Q ps lim x hp hn source plan b hb mem' live' D e r₁ fr₁ dsc r fr := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨h1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive h2, h3, h4,
    h5.frame (fun z hz => hSame z (by omega)) hLive,
    h6.frame (fun z hz => hSame z (by omega)) hLive, h7, h8, h9, h10⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `rep`: the two loops (fill with `-1`, scatter the requests)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Loop 1 body (counter register 14): `mem[fr+i] := -1`, with `fr` in register 2. -/
def h2q3ktFillBody : List Sm := [.stm1 (v 2 +' v 14) (k 0)]

/-- Loop 2 body: `t := reqTab[i]` (reg 15), `c := jobTab[i]` (reg 16), `mem[fr+t·cols+c] := i`. -/
def h2q3ktScatBody : List Sm :=
  [.ld 15 (v 9 +' v 14), .ld 16 (v 10 +' v 14), .st ((v 2 +' (v 15 *' v 5)) +' v 16) (v 14)]

def ktFillMem (μ : ℕ → ℤ) (fr j : ℕ) : ℕ → ℤ :=
  fun z => if fr ≤ z ∧ z < fr+j then -1 else μ z

section

variable (E : SmEnv)

theorem kt_fill_iter (s0 : SlSt) (fr : ℕ) (h2 : s0.ρ 2 = fr) :
    ∀ j, (∀ x, x ≠ 14 → (smIter E h2q3ktFillBody 14 s0 j).ρ x = s0.ρ x) ∧
      (smIter E h2q3ktFillBody 14 s0 j).ρ 14 = j ∧
      (smIter E h2q3ktFillBody 14 s0 j).μ = ktFillMem s0.μ fr j ∧
      s0.r ⊆ (smIter E h2q3ktFillBody 14 s0 j).r ∧
      m3cells fr j ⊆ (smIter E h2q3ktFillBody 14 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx => by simp [Function.update_apply, hx], by simp, ?_, Set.Subset.refl _, ?_⟩
    · funext z; simp [ktFillMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    obtain ⟨h0, h1, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E h2q3ktFillBody 14 s0 j = s at *
    have h2' : s.ρ 2 = fr := by rw [h0 2 (by norm_num), h2]
    simp only [smRun, h2q3ktFillBody, Sm.step, slEv, Function.update_apply, h1, h2']
    refine ⟨fun x hx => by simp [hx, h0 x hx], by simp, ?_, fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = fr+j
      · subst hz; simp [ktFillMem]
      · rw [Function.update_of_ne hz, hm]; simp only [ktFillMem]
        by_cases h3 : fr ≤ z ∧ z < fr+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((fr+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

/-- The scatter invariant. `tf`, `cf` are the request tags and columns; `idx z = tf z·cols+cf z`. -/
def KtScatInv (μ0 μ : ℕ → ℤ) (fr N : ℕ) (idx : ℕ → ℕ) (j : ℕ) : Prop :=
  (∀ a, (a < fr ∨ fr+N ≤ a) → μ a = μ0 a) ∧
  ∀ q < N, ((∃ z < j, idx z = q) → ∃ z < j, idx z = q ∧ μ (fr+q) = z) ∧
    ((∀ z < j, idx z ≠ q) → μ (fr+q) = μ0 (fr+q))

theorem kt_scat_iter (s0 : SlSt) (fr N cols reqTab jobTab : ℕ) (tf cf : ℕ → ℕ)
    (h2 : s0.ρ 2 = fr) (h5 : s0.ρ 5 = cols) (h9 : s0.ρ 9 = reqTab) (h10 : s0.ρ 10 = jobTab)
    (reqs : ℕ) (hrt : ∀ z < reqs, s0.μ (reqTab+z) = tf z) (hjt : ∀ z < reqs, s0.μ (jobTab+z) = cf z)
    (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hN : ∀ z < reqs, tf z*cols+cf z < N) :
    ∀ j, j ≤ reqs → (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → (smIter E h2q3ktScatBody 14 s0 j).ρ x = s0.ρ x) ∧
      (smIter E h2q3ktScatBody 14 s0 j).ρ 14 = j ∧
      KtScatInv s0.μ (smIter E h2q3ktScatBody 14 s0 j).μ fr N (fun z => tf z*cols+cf z) j ∧
      s0.r ⊆ (smIter E h2q3ktScatBody 14 s0 j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [smIter]
    refine ⟨fun x hx _ _ => by simp [Function.update_apply, hx], by simp, ⟨fun a _ => rfl, ?_⟩,
      Set.Subset.refl _⟩
    intro q hq
    exact ⟨fun ⟨z, hz, _⟩ => absurd hz (by omega), fun _ => rfl⟩
  | succ j ih =>
    intro hjr
    obtain ⟨h0, h1, ⟨hi1, hi2⟩, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3ktScatBody 14 s0 j = s at *
    have e2 : s.ρ 2 = fr := by rw [h0 2 (by norm_num) (by norm_num) (by norm_num), h2]
    have e5 : s.ρ 5 = cols := by rw [h0 5 (by norm_num) (by norm_num) (by norm_num), h5]
    have e9 : s.ρ 9 = reqTab := by rw [h0 9 (by norm_num) (by norm_num) (by norm_num), h9]
    have e10 : s.ρ 10 = jobTab := by rw [h0 10 (by norm_num) (by norm_num) (by norm_num), h10]
    obtain ⟨l1, l2⟩ := hlt j (by omega)
    have m1 : s.μ (reqTab+j) = tf j := by rw [hi1 _ (Or.inl l1), hrt j (by omega)]
    have m2 : s.μ (jobTab+j) = cf j := by rw [hi1 _ (Or.inl l2), hjt j (by omega)]
    simp +decide only [smRun, h2q3ktScatBody, Sm.step, slEv, Function.update_apply, h1, e2, e5, e9,
      e10, m1, m2, Int.toNat_natCast, add_assoc, ite_true, ite_false]
    beta_reduce at *
    have hNj := hN j (by omega)
    refine ⟨fun x hx h15 h16 => by simp [hx, h15, h16, h0 x hx h15 h16], by simp, ⟨?_, ?_⟩,
      fun z hz => Set.mem_insert_of_mem _ (hr hz)⟩
    · intro a ha
      rw [Function.update_of_ne (by omega), hi1 a ha]
    · intro q hq
      refine ⟨?_, ?_⟩
      · rintro ⟨z, hz, hzq⟩
        by_cases hq' : tf j*cols+cf j = q
        · exact ⟨j, by omega, hq', by rw [← hq']; simp⟩
        · have hzj : z < j := by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hz with h | h
            · exact h
            · exact absurd (by rw [h] at hzq; exact hzq) hq'
          obtain ⟨z', hz', hzq', hv⟩ := (hi2 q hq).1 ⟨z, hzj, hzq⟩
          exact ⟨z', by omega, hzq', by rw [Function.update_of_ne (by omega), hv]⟩
      · intro hall
        have hne : tf j*cols+cf j ≠ q := hall j (by omega)
        rw [Function.update_of_ne (by omega)]
        exact (hi2 q hq).2 fun z hz => hall z (by omega)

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
# H2 / Q3, bank `tabs`, `rep`: the code and its first block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- No calls: any environment. -/
def ktE : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

/-- Registers `3 rw, 4 tags, 5 cols, 6 N, 7 reqs, 8 dsc, 9 reqTab, 10 jobTab, 11 powT, 12 mid,
13 cut`. -/
def h2q3ktRepPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 3), .ld 5 (v 3 +' k 4), .set 6 (v 4 *' v 5),
   .ld 7 (v 1 +' k 5), .ld 8 (v 3 +' k 2), .ld 9 (v 8 +' k 5), .ld 10 (v 8 +' k 6),
   .ld 11 (v 1 +' k 2), .ld 12 (v 1 +' k 3), .ld 13 (v 1 +' k 4)]

/-- The record `[fr', rw, powT, mid, cut, repT]` at `fr+N`, returned. -/
def h2q3ktRepPost : List Sm :=
  [.set 17 (v 2 +' v 6), .st (v 17) (v 17 +' k 6), .st (v 17 +' k 1) (v 3),
   .st (v 17 +' k 2) (v 11), .st (v 17 +' k 3) (v 12), .st (v 17 +' k 4) (v 13),
   .st (v 17 +' k 5) (v 2), .set 0 (v 17)]

def h2q3ktRepBody : Stmt :=
  (smStmt h2q3ktRepPre ;; (Stmt.for 14 (v 6) (smStmt h2q3ktFillBody) ;; smStmt [])) ;;
  (smStmt [] ;; (Stmt.for 14 (v 7) (smStmt h2q3ktScatBody) ;; smStmt h2q3ktRepPost))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pre {b r fr rw powT mid cut reqs dsc tags cols reqTab jobTab : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hrf : r+6 ≤ fr) (hfr : fr ≤ lim.space) (hrw : rw+5 < fr) (hdsc : dsc+7 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = reqs) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (n3 : mem (rw+3) = tags) (n4 : mem (rw+4) = cols)
    (k2 : ((rw+2 : ℕ) : ℤ) ∈ live) (k3 : ((rw+3 : ℕ) : ℤ) ∈ live) (k4 : ((rw+4 : ℕ) : ℤ) ∈ live)
    (q5 : mem (dsc+5) = reqTab) (q6 : mem (dsc+6) = jobTab)
    (j5 : ((dsc+5 : ℕ) : ℤ) ∈ live) (j6 : ((dsc+6 : ℕ) : ℤ) ∈ live) (B : ℕ) (hB : fr+1 ≤ B) (hNB : tags*cols ≤ B) :
    smOk ktE lim P d B h2q3ktRepPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 5 = cols ∧ ρ 6 = tags*cols ∧ ρ 7 = reqs ∧ ρ 9 = reqTab ∧
        ρ 10 = jobTab ∧ ρ 11 = powT ∧ ρ 12 = mid ∧ ρ 13 = cut) ∧
    (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, h2q3ktRepPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, n2, n3, n4, q5, q6, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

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
# H2 / Q3, bank `tabs`, `rep`: the scatter block and the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The record. -/
theorem kt_post {B fr N rw powT mid cut : ℕ} (sB : SlSt) (hsp : fr+N+6 ≤ lim.space)
    (hBs : lim.space ≤ B)
    (e2 : sB.ρ 2 = fr) (e3 : sB.ρ 3 = rw) (e6 : sB.ρ 6 = N) (e11 : sB.ρ 11 = powT)
    (e12 : sB.ρ 12 = mid) (e13 : sB.ρ 13 = cut) :
    smOk ktE lim P d B h2q3ktRepPost sB ∧ (smRun ktE h2q3ktRepPost sB).ρ 0 = fr+N ∧
    (∀ z, (z < fr+N ∨ fr+N+6 ≤ z) → (smRun ktE h2q3ktRepPost sB).μ z = sB.μ z) ∧
    Seg (smRun ktE h2q3ktRepPost sB).μ (fr+N)
      [((fr+N+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ), (fr : ℤ)] ∧
    sB.r ⊆ (smRun ktE h2q3ktRepPost sB).r ∧
    (∀ i < 6, ((fr+N+i : ℕ) : ℤ) ∈ (smRun ktE h2q3ktRepPost sB).r) := by
  simp +decide only [smOk, smRun, h2q3ktRepPost, Sm.ok, Sm.step, slEv, slRok,
    Function.update_apply, e2, e3, e6, e11, e12, e13, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | omega
  · intro z hz
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp

/-- The scatter block, from the state `s2` after the fill. -/
theorem kt_block2 {B fr N rw powT mid cut reqs cols reqTab jobTab : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (tf cf : ℕ → ℕ) (hB : (B : ℤ) ≤ lim.word) (hBs : lim.space ≤ B)
    (hsp : fr+N+6 ≤ lim.space) (s2 : SlSt) (r0 : Set ℤ) (hr0 : s2.r ⊆ r0)
    (e2 : s2.ρ 2 = fr) (e3 : s2.ρ 3 = rw) (e5 : s2.ρ 5 = cols) (e6 : s2.ρ 6 = N)
    (e7 : s2.ρ 7 = reqs) (e9 : s2.ρ 9 = reqTab) (e10 : s2.ρ 10 = jobTab) (e11 : s2.ρ 11 = powT)
    (e12 : s2.ρ 12 = mid) (e13 : s2.ρ 13 = cut) (hμ : s2.μ = ktFillMem mem fr N)
    (hr : live ⊆ s2.r) (hrt : ∀ z < reqs, mem (reqTab+z) = tf z)
    (hjt : ∀ z < reqs, mem (jobTab+z) = cf z) (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hlv : ∀ z < reqs, ((reqTab+z : ℕ) : ℤ) ∈ live ∧ ((jobTab+z : ℕ) : ℤ) ∈ live)
    (hN : ∀ z < reqs, tf z*cols+cf z < N) (hrq : (reqs : ℤ) ≤ lim.word) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 14 (v 7) (smStmt h2q3ktScatBody) ;;
        smStmt h2q3ktRepPost)) s2.σ r0 (smCost ktE [] s2 + 1000+120*reqs) (fun σ' r' =>
      σ' = sF.σ ∧ sF.r ⊆ r') ∧ sF.ρ 0 = fr+N ∧ s2.r ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+N+6 ≤ z) → sF.μ z = mem z) ∧
      (∀ i < 6, ((fr+N+i : ℕ) : ℤ) ∈ sF.r) ∧
      Seg sF.μ (fr+N) [((fr+N+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ), (cut : ℤ), (fr : ℤ)] ∧
      (∀ q < N, ((∃ z < reqs, tf z*cols+cf z = q) → ∃ z < reqs, tf z*cols+cf z = q ∧
          sF.μ (fr+q) = z) ∧
        ((∀ z < reqs, tf z*cols+cf z ≠ q) → sF.μ (fr+q) = -1)) := by
  have hit := kt_scat_iter ktE s2 fr N cols reqTab jobTab tf cf e2 e5 e9 e10 reqs
    (fun z hz => by rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hrt z hz)
    (fun z hz => by rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hjt z hz)
    hlt hN
  have hw : (B : ℤ) ≤ lim.word := hB
  have hcost : ∀ s, smCost ktE h2q3ktScatBody s ≤ 100 := by
    intro s; simp [smCost, h2q3ktScatBody, Sm.cost, Expr.cost]
  have hcostP : ∀ s, smCost ktE h2q3ktRepPost s ≤ 100 := by
    intro s; simp [smCost, h2q3ktRepPost, Sm.cost, Expr.cost]
  have hrt2 : ∀ z < reqs, s2.μ (reqTab+z) = tf z := fun z hz => by
    rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hrt z hz
  have hjt2 : ∀ z < reqs, s2.μ (jobTab+z) = cf z := fun z hz => by
    rw [hμ]; simp only [ktFillMem]; rw [if_neg (by have := hlt z hz; omega)]; exact hjt z hz
  have hit := kt_scat_iter ktE s2 fr N cols reqTab jobTab tf cf e2 e5 e9 e10 reqs hrt2 hjt2 hlt hN
  obtain ⟨F0, F1, ⟨F2a, F2b⟩, Fr⟩ := hit reqs le_rfl
  have f2 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 2 = fr := by rw [F0 2 (by norm_num) (by norm_num) (by norm_num), e2]
  have f3 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 3 = rw := by rw [F0 3 (by norm_num) (by norm_num) (by norm_num), e3]
  have f6 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 6 = N := by rw [F0 6 (by norm_num) (by norm_num) (by norm_num), e6]
  have f11 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 11 = powT := by rw [F0 11 (by norm_num) (by norm_num) (by norm_num), e11]
  have f12 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 12 = mid := by rw [F0 12 (by norm_num) (by norm_num) (by norm_num), e12]
  have f13 : (smIter ktE h2q3ktScatBody 14 s2 reqs).ρ 13 = cut := by rw [F0 13 (by norm_num) (by norm_num) (by norm_num), e13]
  obtain ⟨pk, p0, pμ, pSeg, pr, pc⟩ := kt_post (lim := lim) (P := P) (d := d) (B := B)
    (smIter ktE h2q3ktScatBody 14 s2 reqs) hsp hBs f2 f3 f6 f11 f12 f13
  have hbody : ∀ a ∈ h2q3ktScatBody, a.dest ≠ some 14 := by
    simp [h2q3ktScatBody, Sm.dest]
  have hhi : ∀ j ≤ reqs, slRok (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j).ρ B (v 7) ∧
      slEv (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j).ρ (v 7) = reqs := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv, smRun]; rw [(hit j hj).1 7 (by norm_num) (by norm_num) (by norm_num), e7]⟩
  have hok : ∀ j < reqs, smOk ktE lim P d B h2q3ktScatBody (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) := by
    intro j hj
    obtain ⟨g0, g1, ⟨gi1, gi2⟩, gr⟩ := hit j hj.le
    simp only [smRun]
    generalize smIter ktE h2q3ktScatBody 14 s2 j = s at *
    have g2 : s.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num) (by norm_num), e2]
    have g5 : s.ρ 5 = cols := by rw [g0 5 (by norm_num) (by norm_num) (by norm_num), e5]
    have g9 : s.ρ 9 = reqTab := by rw [g0 9 (by norm_num) (by norm_num) (by norm_num), e9]
    have g10 : s.ρ 10 = jobTab := by rw [g0 10 (by norm_num) (by norm_num) (by norm_num), e10]
    obtain ⟨l1, l2⟩ := hlt j hj
    have m1 : s.μ (reqTab+j) = tf j := by rw [gi1 _ (Or.inl l1), hrt2 j hj]
    have m2 : s.μ (jobTab+j) = cf j := by rw [gi1 _ (Or.inl l2), hjt2 j hj]
    have hv1 : ((reqTab+j : ℕ) : ℤ) ∈ s.r := gr (hr (hlv j hj).1)
    have hv2 : ((jobTab+j : ℕ) : ℤ) ∈ s.r := gr (hr (hlv j hj).2)
    have hNj := hN j hj
    simp +decide only [smOk, h2q3ktScatBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, g1,
      g2, g5, g9, g10, m1, m2, Int.toNat_natCast, add_assoc, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  have hI := smProc3_iends (lim := lim) (P := P) (d := d) ktE hB [] h2q3ktRepPost h2q3ktScatBody 14
    (v 7) reqs s2 r0 hr0 trivial hbody hhi hok pk hrq
  refine ⟨smRun ktE h2q3ktRepPost (smIter ktE h2q3ktScatBody 14 s2 reqs), hI.mono ?_ (fun σ r h => h), p0, Fr.trans pr, ?_, pc, pSeg, ?_⟩
  · have h1 : ∑ j ∈ Finset.range reqs, ((v 7).cost + smCost ktE h2q3ktScatBody
        (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) + 7) ≤ reqs * 108 := by
      have := Finset.sum_le_card_nsmul (Finset.range reqs) (fun j => (v 7).cost + smCost ktE
        h2q3ktScatBody (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j) + 7) 108 (fun j _ => by
          have := hcost (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h2 := hcostP (smIter ktE h2q3ktScatBody 14 (smRun ktE [] s2) reqs)
    simp only [Expr.cost] at *
    omega
  · intro z hz
    rw [pμ z (by omega)]
    rcases hz with hz | hz
    · rw [F2a z (Or.inl hz), hμ]; simp only [ktFillMem]; rw [if_neg (by omega)]
    · rw [F2a z (Or.inr (by omega)), hμ]; simp only [ktFillMem]; rw [if_neg (by omega)]
  · intro q hq
    rw [pμ (fr+q) (by omega)]
    refine ⟨(F2b q hq).1, fun hall => ?_⟩
    rw [(F2b q hq).2 hall, hμ]; simp only [ktFillMem]; rw [if_pos ⟨by omega, by omega⟩]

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
# H2 / Q3, bank `tabs`, `rep`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3kt_rep_run {b r fr rw powT mid cut reqs dsc tags cols reqTab jobTab : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} (tf cf : ℕ → ℕ) (hS : Std lim)
    (hsp : fr+tags*cols+6 ≤ lim.space) (hrf : r+6 ≤ fr) (hrw : rw+5 < fr) (hdsc : dsc+7 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = reqs) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (n3 : mem (rw+3) = tags) (n4 : mem (rw+4) = cols)
    (k2 : ((rw+2 : ℕ) : ℤ) ∈ live) (k3 : ((rw+3 : ℕ) : ℤ) ∈ live) (k4 : ((rw+4 : ℕ) : ℤ) ∈ live)
    (q5 : mem (dsc+5) = reqTab) (q6 : mem (dsc+6) = jobTab)
    (j5 : ((dsc+5 : ℕ) : ℤ) ∈ live) (j6 : ((dsc+6 : ℕ) : ℤ) ∈ live)
    (hrt : ∀ z < reqs, mem (reqTab+z) = tf z) (hjt : ∀ z < reqs, mem (jobTab+z) = cf z)
    (hlt : ∀ z < reqs, reqTab+z < fr ∧ jobTab+z < fr)
    (hlv : ∀ z < reqs, ((reqTab+z : ℕ) : ℤ) ∈ live ∧ ((jobTab+z : ℕ) : ℤ) ∈ live)
    (hN : ∀ z < reqs, tf z*cols+cf z < tags*cols) :
    IEnds lim P d h2q3ktRepBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (108*(tags*cols)+120*reqs+1400) fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
      sF.ρ 0 = fr+tags*cols ∧ live ⊆ sF.r ∧
      (∀ z, (z < fr ∨ fr+tags*cols+6 ≤ z) → sF.μ z = mem z) ∧
      (∀ i < 6, ((fr+tags*cols+i : ℕ) : ℤ) ∈ sF.r) ∧ (∀ i < tags*cols, ((fr+i : ℕ) : ℤ) ∈ sF.r) ∧
      Seg sF.μ (fr+tags*cols) [((fr+tags*cols+6 : ℕ) : ℤ), (rw : ℤ), (powT : ℤ), (mid : ℤ),
        (cut : ℤ), (fr : ℤ)] ∧
      (∀ q < tags*cols, ((∃ z < reqs, tf z*cols+cf z = q) → ∃ z < reqs, tf z*cols+cf z = q ∧
          sF.μ (fr+q) = z) ∧
        ((∀ z < reqs, tf z*cols+cf z ≠ q) → sF.μ (fr+q) = -1)) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hw := hS.const_le
  obtain ⟨hpre, hρ, hμ0, hr0⟩ := kt_pre (lim := lim) (P := P) (d := d) (b := b) (fr := fr)
    (live := live) hrf (by omega) hrw hdsc m1 m2 m3 m4 m5 l1 l2 l3 l4 l5 n2 n3 n4 k2 k3 k4 q5 q6 j5 j6
    lim.space (by omega) (by omega)
  obtain ⟨ρ1, ρ2, ρ3, ρ5, ρ6, ρ7, ρ9, ρ10, ρ11, ρ12, ρ13⟩ := hρ
  generalize tags*cols = N at *
  set s1 := smRun ktE h2q3ktRepPre (m3init [b,r,fr] mem live) with hs1
  have hfill := kt_fill_iter ktE s1 fr ρ2
  have hbody : ∀ a ∈ h2q3ktFillBody, a.dest ≠ some 14 := by simp [h2q3ktFillBody, Sm.dest]
  have hhi : ∀ j ≤ N, slRok (smIter ktE h2q3ktFillBody 14 s1 j).ρ lim.space (v 6) ∧
      slEv (smIter ktE h2q3ktFillBody 14 s1 j).ρ (v 6) = N := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hfill j).1 6 (by norm_num)]; exact ρ6⟩
  have hok : ∀ j < N, smOk ktE lim P d lim.space h2q3ktFillBody (smIter ktE h2q3ktFillBody 14
      s1 j) := by
    intro j hj
    obtain ⟨g0, g1, -, -, -⟩ := hfill j
    have g2 : (smIter ktE h2q3ktFillBody 14 s1 j).ρ 2 = fr := by rw [g0 2 (by norm_num), ρ2]
    generalize smIter ktE h2q3ktFillBody 14 s1 j = s at *
    simp +decide only [smOk, h2q3ktFillBody, Sm.ok, slEv, slRok, g1, g2]
    and_intros <;> first | trivial | omega
  have hA := smProc3_iends (lim := lim) (P := P) (d := d) ktE hB h2q3ktRepPre [] h2q3ktFillBody 14
    (v 6) N (m3init [b,r,fr] mem live) live (by simp [m3init]) hpre hbody hhi hok trivial
    (by omega)
  have hcost1 : smCost ktE h2q3ktRepPre (m3init [b,r,fr] mem live) ≤ 300 := by
    simp [smCost, h2q3ktRepPre, Sm.cost, Expr.cost]
  have hcostF : ∀ s, smCost ktE h2q3ktFillBody s ≤ 100 := by
    intro s; simp [smCost, h2q3ktFillBody, Sm.cost, Expr.cost]
  have hreqW : (reqs : ℤ) ≤ lim.word := by
    rcases Nat.eq_zero_or_pos reqs with h | h
    · simp [h]; omega
    · have := (hlt (reqs-1) (by omega)).1
      have := hS.space_le
      omega
  have hT1 : smCost ktE h2q3ktRepPre (m3init [b,r,fr] mem live) +
      (((∑ j ∈ Finset.range N, ((v 6).cost + smCost ktE h2q3ktFillBody
        (smIter ktE h2q3ktFillBody 14 s1 j) + 7)) + (v 6).cost + 5) +
        smCost ktE [] (smIter ktE h2q3ktFillBody 14 s1 N)) ≤ 108*N+400 := by
    have h1 : ∑ j ∈ Finset.range N, ((v 6).cost + smCost ktE h2q3ktFillBody
        (smIter ktE h2q3ktFillBody 14 s1 j) + 7) ≤ N * 108 := by
      have := Finset.sum_le_card_nsmul (Finset.range N) (fun j => (v 6).cost + smCost ktE
        h2q3ktFillBody (smIter ktE h2q3ktFillBody 14 s1 j) + 7) 108 (fun j _ => by
          have := hcostF (smIter ktE h2q3ktFillBody 14 s1 j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktE [] (smIter ktE h2q3ktFillBody 14 s1 N) = 0 := rfl
    simp only [Expr.cost] at *
    omega
  rw [m3init_σ] at hA
  obtain ⟨a0, a1, aμ, ar1, ar2⟩ := hfill N
  refine IEnds.seq (108*N+400) (hA.mono hT1 (fun σ r h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  obtain ⟨sF, hI, p0, p1, p2, p3, p4, p5⟩ := kt_block2 (lim := lim) (P := P) (d := d)
    (B := lim.space) (fr := fr) (N := N) (rw := rw) (powT := powT) (mid := mid) (cut := cut)
    (reqs := reqs) (cols := cols) (reqTab := reqTab) (jobTab := jobTab) (mem := mem) (live := live)
    tf cf hB le_rfl hsp (smIter ktE h2q3ktFillBody 14 s1 N) r' hr'
    (by rw [a0 2 (by norm_num)]; exact ρ2)
    (by rw [a0 3 (by norm_num)]; exact ρ3)
    (by rw [a0 5 (by norm_num)]; exact ρ5)
    (by rw [a0 6 (by norm_num)]; exact ρ6)
    (by rw [a0 7 (by norm_num)]; exact ρ7)
    (by rw [a0 9 (by norm_num)]; exact ρ9)
    (by rw [a0 10 (by norm_num)]; exact ρ10)
    (by rw [a0 11 (by norm_num)]; exact ρ11)
    (by rw [a0 12 (by norm_num)]; exact ρ12)
    (by rw [a0 13 (by norm_num)]; exact ρ13)
    (by show (smIter ktE h2q3ktFillBody 14 s1 N).μ = _; rw [aμ, hμ0])
    (by show live ⊆ (smIter ktE h2q3ktFillBody 14 s1 N).r; rw [← hr0]; exact ar1)
    hrt hjt hlt hlv hN hreqW
  refine hI.mono (by simp [smCost]; omega) ?_
  rintro σ'' r'' ⟨h1, h2⟩
  refine ⟨sF, h1, h2, p0, ?_, p2, p3, ?_, p4, p5⟩
  · exact (hr0 ▸ ar1 : live ⊆ _).trans p1
  · intro i hi
    exact p1 (ar2 (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega))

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
# H2 / Q3, bank `tabs`, `rep`: cap and frame facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The `rep` cells fit the envelope: `tags·cols+6 ≤ polyBound 5000 5000`. -/
theorem h2q3kt_N_le (x : OracleInst) [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp)
    (hvol : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK [x.n]) :
    D.tags*D.cols+6 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  obtain ⟨PP, hPP, hq, hqn, hpb⟩ := h2q3kc_pb_all x
  have hT : D.tags*(D.cols*D.count) ≤ polyBound h2Q3ValK h2Q3ValK (foldedScratchOracleTask.pars x) :=
    hvol.trans (h2Q3_polyBound_n_le _ _ x)
  rw [hpb] at hT
  rw [hpb]
  have h1 : D.tags*D.cols ≤ D.tags*(D.cols*D.count) := by
    have := h2q3kc_count_pos D
    calc D.tags*D.cols = D.tags*(D.cols*1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
  have hT' : D.tags*(D.cols*D.count) ≤ 2^4096*PP^4096 := by simpa [h2Q3ValK] using hT
  have h2 : 2^4097*PP^4096 ≤ 2^5000*PP^5000 := h2q3kc_mono2 hPP (by norm_num) (by norm_num)
  have h3 : 2^4097*PP^4096 = 2*(2^4096*PP^4096) := by ring
  have h4 : 6 ≤ 2^4096*PP^4096 := by
    have := Nat.one_le_pow 4096 PP hPP
    calc 6 ≤ 2^4096*1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ this
  omega

/-- `reqs` fits the envelope. -/
theorem h2q3kt_reqs_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QReqs x hp ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have h := (h2q3cr_poly (foldedScratchOracleTask.pars x)).1
  have hpos : 0 < ((foldedScratchOracleTask.pars x).map (· + 1)).prod := by
    apply List.prod_pos
    intro a ha
    simp only [List.mem_map] at ha
    obtain ⟨b, -, rfl⟩ := ha
    omega
  have h2 : polyBound 8 5 (foldedScratchOracleTask.pars x) ≤
      polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
    unfold polyBound
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
      (Nat.pow_le_pow_right hpos (by norm_num))
  exact h.trans h2

theorem H2Q3KPowAt.frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {powT fr fr' : ℕ} (h : H2Q3KPowAt x hp mem live powT fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') (hf : fr ≤ fr') :
    H2Q3KPowAt x hp mem' live' powT fr' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, h2q3_dense_mono hLive h2, h3.congr fun i hi => hSame _ (by simp at hi; omega)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: a block calculus for nested loops

`Blk st f C s` : from the state `s`, the statement `st` ends within `C` steps in the state `f s`.
`loopIt f i s0 j` is the state at the start of round `j` of a `for i` loop whose body acts as `f`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d B : ℕ}

def loopIt (f : SlSt → SlSt) (i : ℕ) (s0 : SlSt) : ℕ → SlSt
  | 0 => { s0 with ρ := Function.update s0.ρ i 0 }
  | j+1 => { f (loopIt f i s0 j) with ρ := Function.update (f (loopIt f i s0 j)).ρ i (j+1) }



theorem loopIt_inv (f : SlSt → SlSt) (i n : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s →
      Inv (j+1) { f s with ρ := Function.update (f s).ρ i (j+1) }) :
    ∀ j ≤ n, Inv j (loopIt f i s0 j) := by
  intro j
  induction j with
  | zero => intro _; exact h0
  | succ j ih => intro hj; exact hstep j (by omega) _ (ih (by omega))

/-- `st` runs from `s` to `f s` in `C` steps (for every larger live set). -/
def Blk (lim : Limits) (P : Program) (d : ℕ) (st : Stmt) (f : SlSt → SlSt) (C : ℕ) (s : SlSt) :
    Prop :=
  ∀ r0 : Set ℤ, s.r ⊆ r0 → IEnds lim P d st s.σ r0 C fun σ' r' => σ' = (f s).σ ∧ (f s).r ⊆ r'

theorem Blk.mono {st f C C' s} (h : Blk lim P d st f C s) (hC : C ≤ C') : Blk lim P d st f C' s :=
  fun r0 hr => (h r0 hr).mono hC fun _ _ h => h

theorem blk_sm (E : SmEnv) (hB : (B : ℤ) ≤ lim.word) (l : List Sm) (s : SlSt)
    (h : smOk E lim P d B l s) : Blk lim P d (smStmt l) (smRun E l) (smCost E l s) s :=
  fun r0 hr => smIEnds E hB l s r0 hr h

theorem blk_seq {st1 st2 : Stmt} {f1 f2 : SlSt → SlSt} {C1 C2 : ℕ} {s : SlSt}
    (h1 : Blk lim P d st1 f1 C1 s) (h2 : Blk lim P d st2 f2 C2 (f1 s)) :
    Blk lim P d (st1 ;; st2) (fun s => f2 (f1 s)) (C1+C2) s := by
  intro r0 hr
  refine IEnds.seq C1 (h1 r0 hr) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  exact (h2 r' hr').mono (by omega) fun _ _ h => h

theorem blk_for (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (f : SlSt → SlSt) (cb : ℕ) (s0 : SlSt)
    (hbody : ∀ j < n, Blk lim P d body f cb (loopIt f i s0 j))
    (hcnt : ∀ j < n, (f (loopIt f i s0 j)).ρ i = j)
    (hhi : ∀ j ≤ n, slRok (loopIt f i s0 j).ρ B hi ∧ slEv (loopIt f i s0 j).ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi body) (fun s => loopIt f i s n) (n*(hi.cost+cb+7)+hi.cost+5) s0 := by
  intro r0 hr0
  refine IEnds.forVar (fun j σ r => σ = (loopIt f i s0 j).σ ∧ (loopIt f i s0 j).r ⊆ r) n
    (fun _ => cb) ?_ ?_ ?_ ?_ hn ?_
  · refine ⟨?_, hr0⟩
    simp only [loopIt, SlSt.σ, State.mk.injEq, and_true]
    exact (update_σ_loc s0 i 0)
  · rintro j σ r hj hc ⟨rfl, hr⟩
    refine (hbody j hj r hr).mono le_rfl ?_
    rintro σ' r' ⟨rfl, hr'⟩
    have hc' := hcnt j hj
    refine ⟨?_, ?_, hr'⟩
    · simpa [SlSt.σ] using congrArg (fun z : ℕ => (z : ℤ)) hc'
    · simp only [loopIt, SlSt.σ, State.mk.injEq, and_true]
      exact (update_σ_loc (f (loopIt f i s0 j)) i (j+1))
  · rintro σ r _ ⟨h1, h2⟩; exact ⟨h1, h2⟩
  · rintro j σ r hj hc ⟨rfl, hr⟩
    have := slEsr (r := r) (lim := lim) (σ := (loopIt f i s0 j).σ)
      (fun x => rfl) hB hi (hhi j hj).1
    rw [(hhi j hj).2] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  · simp [Finset.sum_const]

/-- A loop from an invariant: `hstep` gives the body block, the counter and the next invariant. -/
theorem blk_loop (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ) (body : Stmt)
    (f : SlSt → SlSt) (cb : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s → Blk lim P d body f cb s ∧ (f s).ρ i = j ∧
      Inv (j+1) { f s with ρ := Function.update (f s).ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi body) (fun s => loopIt f i s n) (n*(hi.cost+cb+7)+hi.cost+5) s0 ∧
      Inv n (loopIt f i s0 n) := by
  have hI := loopIt_inv f i n s0 Inv h0 (fun j hj s h => (hstep j hj s h).2.2)
  exact ⟨blk_for hB i hi n body f cb s0 (fun j hj => (hstep j hj _ (hI j hj.le)).1)
    (fun j hj => (hstep j hj _ (hI j hj.le)).2.1) (fun j hj => hhi j hj _ (hI j hj)) hn,
    hI n le_rfl⟩

/-- The same for a straight-line body. -/
theorem blk_loop_sm (E : SmEnv) (hB : (B : ℤ) ≤ lim.word) (i : ℕ) (hi : Expr) (n : ℕ)
    (bd : List Sm) (cb : ℕ) (s0 : SlSt) (Inv : ℕ → SlSt → Prop)
    (hbd : ∀ a ∈ bd, a.dest ≠ some i) (hc : ∀ j s, Inv j s → s.ρ i = j)
    (h0 : Inv 0 { s0 with ρ := Function.update s0.ρ i 0 })
    (hstep : ∀ j < n, ∀ s, Inv j s → smOk E lim P d B bd s ∧ smCost E bd s ≤ cb ∧
      Inv (j+1) { smRun E bd s with ρ := Function.update (smRun E bd s).ρ i (j+1) })
    (hhi : ∀ j ≤ n, ∀ s, Inv j s → slRok s.ρ B hi ∧ slEv s.ρ hi = n)
    (hn : (n : ℤ) ≤ lim.word) :
    Blk lim P d (Stmt.for i hi (smStmt bd)) (fun s => loopIt (smRun E bd) i s n)
      (n*(hi.cost+cb+7)+hi.cost+5) s0 ∧ Inv n (loopIt (smRun E bd) i s0 n) :=
  blk_loop hB i hi n (smStmt bd) (smRun E bd) cb s0 Inv h0
    (fun j hj s h => ⟨(blk_sm E hB bd s (hstep j hj s h).1).mono (hstep j hj s h).2.1,
      by rw [smRun_ρ_ne E bd s hbd]; exact hc j s h, (hstep j hj s h).2.2⟩) hhi hn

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
# H2 / Q3, bank `tabs`, `off`: the code

Registers: `1 r, 2 fr, 3 rw, 4 dsc, 5 S, 6 nG, 7 siteTab, 8 capTab, 9 powT, 10 mid, 11 cut,
12 repT, 13 K (= 2^S), 20 offT (= fr+S), 21 acc`; counters `14` (init), `15` (mask), `16`
(increment), `17` (group), `18` (site); temporaries `22 p, 23 bad, 24 cnt, 25 carry, 26 v, 27 cv,
28 nb, 29 cap, 30 sbit, 31 row, 32 bj, 33 viol, 34 flag, 35 rec`.
Memory: the bit array at `fr..fr+S`, `offT` at `fr+S..fr+S+K+1`, the record after it.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def bt (μ : ℕ → ℤ) (a : ℕ) : ℕ := (μ a).toNat

def offPre : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 2), .ld 5 (v 4), .ld 6 (v 4 +' k 1), .ld 7 (v 4 +' k 2),
   .ld 8 (v 4 +' k 3), .ld 9 (v 1 +' k 2), .ld 10 (v 1 +' k 3), .ld 11 (v 1 +' k 4),
   .ld 12 (v 1 +' k 5), .set 13 (k 1), .set 20 (v 2 +' v 5)]

def offZBody : List Sm := [.st (v 2 +' v 14) (k 0), .set 13 (v 13 +' v 13)]

def offZPost : List Sm := [.set 21 (k 0)]

def offMPre : List Sm :=
  [.st (v 20 +' v 15) (v 21), .set 25 (k 0), .cset (.lt (k 0) (v 15)) 25 (k 1), .set 22 (k 1)]

def offIncBody : List Sm :=
  [.ld 26 (v 2 +' v 16), .set 27 (v 25 *' v 26), .set 28 ((v 26 +' v 25) -' (k 2 *' v 27)),
   .set 25 (v 27), .st (v 2 +' v 16) (v 28), .set 22 (v 22 *' (k 4 -' (k 3 *' v 28)))]

def offMMid : List Sm := [.set 23 (k 0)]

def offGPre : List Sm :=
  [.ld 29 (v 8 +' v 17), .set 24 (k 0), .set 31 (v 7 +' (v 17 *' v 5))]

def offJBody : List Sm :=
  [.ld 30 (v 31 +' v 18), .ld 32 (v 2 +' v 18), .set 24 (v 24 +' (v 30 *' v 32))]

def offGPost : List Sm := [.set 33 (k 0), .cset (.lt (v 29) (v 24)) 33 (k 1), .set 23 (v 23 +' v 33)]

def offMPost : List Sm :=
  [.set 34 (k 0), .cset (.eq (v 23) (k 0)) 34 (k 1), .set 21 (v 21 +' (v 34 *' v 22))]

def offFin : List Sm :=
  [.st (v 20 +' v 13) (v 21), .set 35 (v 20 +' (v 13 +' k 1)), .st (v 35) (v 35 +' k 8),
   .st (v 35 +' k 1) (v 3), .st (v 35 +' k 2) (v 9), .st (v 35 +' k 3) (v 10),
   .st (v 35 +' k 4) (v 11), .st (v 35 +' k 5) (v 12), .st (v 35 +' k 6) (v 20),
   .st (v 35 +' k 7) (v 21), .set 0 (v 35)]

def offGroup : Stmt :=
  smStmt offGPre ;; (Stmt.for 18 (v 5) (smStmt offJBody) ;; smStmt offGPost)

def offMask : Stmt :=
  (smStmt offMPre ;; (Stmt.for 16 (v 5) (smStmt offIncBody) ;; smStmt offMMid)) ;;
  (smStmt [] ;; (Stmt.for 17 (v 6) offGroup ;; smStmt offMPost))

def h2q3ktOffBody : Stmt :=
  (smStmt offPre ;; (Stmt.for 14 (v 5) (smStmt offZBody) ;; smStmt offZPost)) ;;
  (smStmt [] ;; (Stmt.for 15 (v 13) offMask ;; smStmt offFin))

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `off`: bit arrays, masks and block sizes (pure math)

A bit array is `b : ℕ → ℕ` with `b k ≤ 1` below `n`; it encodes `∑ b k·2^k`. The mask of the
array over `e : I ≃ Fin n` is `{i | b (e i) = 1}`; its code is the encoded number.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_prod_four (n : ℕ) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    ∏ k ∈ Finset.range n, (4-3*b k) = 4^(n-∑ k ∈ Finset.range n, b k) ∧
      ∑ k ∈ Finset.range n, b k ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (fun k hk => hb k (by omega))
    have hbn := hb n (by omega)
    rw [Finset.prod_range_succ, Finset.sum_range_succ, h1]
    refine ⟨?_, by omega⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbn with h | h
    · rw [h]; simp only [mul_zero, Nat.sub_zero, Nat.add_zero]
      rw [show n+1-∑ k ∈ Finset.range n, b k = (n-∑ k ∈ Finset.range n, b k)+1 by omega, pow_succ]
    · rw [h]; norm_num
      rw [show n+1-(∑ k ∈ Finset.range n, b k+1) = n-∑ k ∈ Finset.range n, b k by omega]

theorem off_carry (v c : ℕ) (hv : v ≤ 1) (hc : c ≤ 1) :
    (v+c)-2*(c*v) ≤ 1 ∧ (v+c)-2*(c*v)+2*(c*v) = v+c ∧ c*v ≤ 1 ∧ 2*(c*v) ≤ v+c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl <;> simp


section

variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ}

open Classical in
theorem off_maskCode_val (e : I ≃ Fin n) (he : StrictMono e) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    (alignedMaskCode (Finset.univ.filter (fun i : I => b (e i).val = 1))).val =
      ∑ k ∈ Finset.range n, b k * 2^k := by
  have hcard : Fintype.card I = n := by simpa using Fintype.card_congr e
  rw [h2q3m2_maskCode_val]
  let e' : I ≃ Fin (Fintype.card I) := e.trans (finCongr hcard.symm)
  have he' : StrictMono e' := fun a b hab => by
    simpa [e', finCongr] using he hab
  have h1 : ∀ i, (h2q3m2Ordered I i).val = (e i).val := fun i => by
    rw [← h2q3m2_ordered_eq e' he' i]; simp [e']
  simp only [h1]
  rw [Finset.sum_filter]
  have h2 : ∀ i : I, (if b (e i).val = 1 then 2^(e i).val else 0) = b (e i).val * 2^(e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  rw [Equiv.sum_comp e (fun k : Fin n => b k.val * 2^k.val), Fin.sum_univ_eq_sum_range
    (fun k => b k * 2^k)]

open Classical in
theorem off_mask_symm (e : I ≃ Fin n) (he : StrictMono e) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1)
    (m : ℕ) (hm : m < 2^Fintype.card I) (hsum : ∑ k ∈ Finset.range n, b k * 2^k = m) :
    alignedMaskCode.symm ⟨m, hm⟩ = Finset.univ.filter (fun i : I => b (e i).val = 1) := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  rw [off_maskCode_val e he b hb]
  exact hsum.symm

open Classical in
theorem off_mask_card (e : I ≃ Fin n) (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) :
    (Finset.univ.filter (fun i : I => b (e i).val = 1)).card = ∑ k ∈ Finset.range n, b k := by
  rw [Finset.card_filter]
  have h2 : ∀ i : I, (if b (e i).val = 1 then 1 else 0) = b (e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  rw [Equiv.sum_comp e (fun k : Fin n => b k.val), Fin.sum_univ_eq_sum_range (fun k => b k)]

open Classical in
theorem off_filter_card (e : I ≃ Fin n) (b sb : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) (s : Finset I)
    (hsb : ∀ i, sb (e i).val = if i ∈ s then 1 else 0) :
    (s.filter (· ∈ Finset.univ.filter (fun i : I => b (e i).val = 1))).card =
      ∑ k ∈ Finset.range n, sb k * b k := by
  rw [Finset.card_filter]
  have h2 : ∀ i : I, (if i ∈ Finset.univ.filter (fun i : I => b (e i).val = 1) then 1 else 0) = b (e i).val := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hb _ (e i).isLt) with h | h <;> simp [h]
  simp only [h2]
  have h3 : ∑ i : I, sb (e i).val * b (e i).val = ∑ i ∈ s, b (e i).val := by
    have : ∀ i : I, sb (e i).val * b (e i).val = if i ∈ s then b (e i).val else 0 := by
      intro i; rw [hsb i]; split_ifs <;> simp
    simp only [this]
    rw [Finset.sum_ite_mem]; simp
  rw [← h3, Equiv.sum_comp e (fun k : Fin n => sb k.val * b k.val),
    Fin.sum_univ_eq_sum_range (fun k => sb k * b k)]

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
# H2 / Q3, bank `tabs`, `off`: the block sizes and the offsets (pure math)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_offsets_getD {M : ℕ} (f : Fin M → ℕ) (m : ℕ) (hm : m ≤ M) :
    (alignedBlockOffsets f).toList.getD m 0 =
      ∑ j ∈ Finset.range m, if h : j < M then f ⟨j, h⟩ else 0 := by
  have h := alignedBlockOffsets_eq_sum f ⟨m, by omega⟩
  have h1 : (alignedBlockOffsets f).toList.getD m 0 = (alignedBlockOffsets f).get ⟨m, by omega⟩ := by
    simp [Vector.get, List.getD_eq_getElem?_getD, Vector.getElem?_eq_getElem (show m < M+1 by omega)]
  rw [h1, h]
  simp only
  rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < M then f ⟨j, h⟩ else 0) m]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [show (j:ℕ) < M from by omega, dite_true]
  rfl

section

variable {I : Type} [Fintype I] [LinearOrder I] {n : ℕ} {G : Type}

open Classical in
/-- The block size of the code `m`, from a bit array. -/
theorem off_size_eq (sites : G → Finset I) (cap : G → ℕ) (e : I ≃ Fin n) (he : StrictMono e)
    (nG : ℕ) (eG : G ≃ Fin nG) (sbF : ℕ → ℕ → ℕ) (capF : ℕ → ℕ)
    (hsite : ∀ g i, sbF (eG g).val (e i).val = if i ∈ sites g then 1 else 0)
    (hcap : ∀ g, capF (eG g).val = cap g)
    (b : ℕ → ℕ) (hb : ∀ k < n, b k ≤ 1) (m : ℕ) (hm : m < 2^Fintype.card I)
    (hsum : ∑ k ∈ Finset.range n, b k * 2^k = m) :
    alignedMaskBlockSize sites cap ⟨m, hm⟩ =
      if ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g' then
        ∏ k ∈ Finset.range n, (4-3*b k) else 0 := by
  have hcardn : Fintype.card I = n := by simpa using Fintype.card_congr e
  unfold alignedMaskBlockSize
  simp only
  rw [off_mask_symm e he b hb m hm hsum]
  have hv : (∀ group, ((sites group).filter (· ∈ Finset.univ.filter (fun i : I => b (e i).val = 1))).card
      ≤ cap group) ↔ ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g' := by
    constructor
    · intro h g' hg'
      have := h (eG.symm ⟨g', hg'⟩)
      rw [off_filter_card e b (sbF g') hb _ (by simpa using hsite (eG.symm ⟨g', hg'⟩))] at this
      simpa [← hcap] using this
    · intro h group
      have := h (eG group).val (eG group).isLt
      rw [← off_filter_card e b (sbF (eG group).val) hb _ (hsite group), hcap] at this
      exact this
  by_cases hh : ∀ g' < nG, ∑ k ∈ Finset.range n, sbF g' k * b k ≤ capF g'
  · rw [if_pos (hv.mpr hh), if_pos hh, off_mask_card e b hb, hcardn,
      (off_prod_four n b hb).1]
  · rw [if_neg (fun h => hh (hv.mp h)), if_neg hh]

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
# H2 / Q3, bank `tabs`, `off`: the increment loop (binary increment of the bit array, and the
product `∏ (4 - 3·bit)`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_prod_le (n : ℕ) (b : ℕ → ℕ) : ∏ k ∈ Finset.range n, (4-3*b k) ≤ 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact Nat.mul_le_mul ih (by omega)

/-- The invariant of the increment loop started in `s0`. -/
def OffIncInv (fr S : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 16 = j ∧ (∀ x, x ≠ 16 → x ≠ 22 → x ≠ 25 → x ≠ 26 → x ≠ 27 → x ≠ 28 → s.ρ x = s0.ρ x) ∧
  (∀ z, (z < fr ∨ fr+S ≤ z) → s.μ z = s0.μ z) ∧ (∀ k, j ≤ k → s.μ (fr+k) = s0.μ (fr+k)) ∧
  (∀ k < j, 0 ≤ s.μ (fr+k) ∧ s.μ (fr+k) ≤ 1) ∧
  s.ρ 22 = ∏ k ∈ Finset.range j, (4-3*bt s.μ (fr+k)) ∧ s.ρ 25 ≤ 1 ∧
  ∑ k ∈ Finset.range j, bt s.μ (fr+k) * 2^k + s.ρ 25 * 2^j =
    ∑ k ∈ Finset.range j, bt s0.μ (fr+k) * 2^k + s0.ρ 25 ∧
  s0.r ⊆ s.r

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_inc_step {fr S : ℕ} {s0 : SlSt} (h20 : s0.ρ 2 = fr) (h25 : s0.ρ 25 ≤ 1)
    (h22 : s0.ρ 22 = 1) (hb0 : ∀ k < S, 0 ≤ s0.μ (fr+k) ∧ s0.μ (fr+k) ≤ 1)
    (hl : ∀ k < S, ((fr+k : ℕ) : ℤ) ∈ s0.r) (hfr : fr+S ≤ lim.space) (hsp : lim.space ≤ B)
    (h4 : 4^S ≤ B) (h8 : 8 ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffIncInv fr S s0 j s) :
    smOk ktE lim P d B offIncBody s ∧ smCost ktE offIncBody s ≤ 100 ∧
      OffIncInv fr S s0 (j+1) { smRun ktE offIncBody s with
        ρ := Function.update (smRun ktE offIncBody s).ρ 16 (j+1) } := by
  obtain ⟨i16, iρ, iμo, iμ, iμb, ip, ic, isum, ir⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num), h20]
  have hv := hb0 j hj
  have hvj : s.μ (fr+j) = s0.μ (fr+j) := iμ j le_rfl
  have hlj : ((fr+j : ℕ) : ℤ) ∈ s.r := ir (hl j hj)
  have hp4 : s.ρ 22 ≤ 4^j := by rw [ip]; exact off_prod_le _ _
  have h4j : 4^j * 4 ≤ 4^S := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
  obtain ⟨c, hc⟩ : ∃ c, s.ρ 25 = c := ⟨_, rfl⟩
  rw [hc] at ic isum
  obtain ⟨c1, c2, c3, c4⟩ := off_carry (bt s0.μ (fr+j)) c (by unfold bt; omega) ic
  have hbj : ((bt s0.μ (fr+j) : ℕ) : ℤ) = s0.μ (fr+j) := by unfold bt; omega
  have hbt : (s.μ (fr+j)).toNat = bt s0.μ (fr+j) := by rw [hvj]; rfl
  generalize bt s0.μ (fr+j) = v at *
  obtain ⟨p, hp⟩ : ∃ p, s.ρ 22 = p := ⟨_, rfl⟩
  rw [hp] at hp4 ip
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, smRun, offIncBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e2, i16, hbt, hc, hp, ite_true, ite_false]
    have hpf : p * (4 - 3*(v + c - 2*(c*v))) ≤ B :=
      le_trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (by omega)
    have hcv : c * v ≤ B := by omega
    generalize c * v = w at *
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · simp [smCost, offIncBody, Sm.cost, Expr.cost]
  · simp +decide only [OffIncInv, smRun, offIncBody, Sm.step, slEv, Function.update_apply, e2, i16, hbt, hc, hp, ite_true, ite_false]
    have hbtj : ∀ nb : ℕ, bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+j) = nb := by
      intro nb; simp [bt]
    have hbtk : ∀ (nb : ℕ) k, k < j → bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k) = bt s.μ (fr+k) := by
      intro nb k hk
      simp only [bt]; rw [Function.update_of_ne (by omega)]
    generalize v + c - 2 * (c * v) = nb at *
    generalize c * v = w at *
    refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x h16 h22 h25 h26 h27 h28
      rw [if_neg h16, if_neg h22, if_neg h25, if_neg h28, if_neg h27, if_neg h26]
      exact iρ x h16 h22 h25 h26 h27 h28
    · intro z hz
      rw [if_neg (by omega)]; exact iμo z hz
    · intro k hk
      rw [if_neg (by omega)]; exact iμ k (by omega)
    · intro k hk
      by_cases hkj : k = j
      · subst hkj; simp only [if_true]; constructor <;> omega
      · rw [if_neg (by omega)]; exact iμb k (by omega)
    · have hP : ∏ k ∈ Finset.range j, (4 - 3 * bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k)) =
          ∏ k ∈ Finset.range j, (4 - 3 * bt s.μ (fr+k)) :=
        Finset.prod_congr rfl (fun k hk => by rw [hbtk nb k (Finset.mem_range.mp hk)])
      rw [Finset.prod_range_succ, hP, hbtj, ← ip]
    · omega
    · have hS : ∑ k ∈ Finset.range j, bt (Function.update s.μ (fr+j) (nb : ℤ)) (fr+k) * 2^k =
          ∑ k ∈ Finset.range j, bt s.μ (fr+k) * 2^k :=
        Finset.sum_congr rfl (fun k hk => by rw [hbtk nb k (Finset.mem_range.mp hk)])
      have hbs0 : bt s0.μ (fr+j) = v := by unfold bt; omega
      rw [Finset.sum_range_succ, hS, hbtj, Finset.sum_range_succ, hbs0]
      have key : (nb + 2*w) * 2^j = (v + c) * 2^j := by rw [c2]
      rw [pow_succ]
      nlinarith [key, isum]
    · exact fun z hz => Set.mem_insert_of_mem _ (ir hz)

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
# H2 / Q3, bank `tabs`, `off`: the site loop (count of the mask in one group) and the group loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The invariant of the site loop started in `s0`. -/
def OffJInv (fr : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 18 = j ∧ (∀ x, x ≠ 18 → x ≠ 24 → x ≠ 30 → x ≠ 32 → s.ρ x = s0.ρ x) ∧
  s.μ = s0.μ ∧ s.r = s0.r ∧
  s.ρ 24 = ∑ k ∈ Finset.range j, bt s0.μ (s0.ρ 31+k) * bt s0.μ (fr+k)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_j_step {fr S : ℕ} {s0 : SlSt} (h20 : s0.ρ 2 = fr) (h24 : s0.ρ 24 = 0)
    (hs : ∀ k < S, s0.ρ 31+k < lim.space ∧ ((s0.ρ 31+k : ℕ) : ℤ) ∈ s0.r ∧
      (s0.μ (s0.ρ 31+k) = 0 ∨ s0.μ (s0.ρ 31+k) = 1))
    (hb : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s0.r ∧ (s0.μ (fr+k) = 0 ∨ s0.μ (fr+k) = 1))
    (hsp : lim.space ≤ B) (hS : S ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffJInv fr s0 j s) :
    smOk ktE lim P d B offJBody s ∧ smCost ktE offJBody s ≤ 100 ∧
      OffJInv fr s0 (j+1) { smRun ktE offJBody s with
        ρ := Function.update (smRun ktE offJBody s).ρ 18 (j+1) } := by
  obtain ⟨i18, iρ, iμ, ir, ic⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h20]
  have e31 : s.ρ 31 = s0.ρ 31 := iρ 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨a1, a2, a3⟩ := hs j hj
  obtain ⟨b1, b2, b3⟩ := hb j hj
  have hbs : bt s0.μ (s0.ρ 31+j) ≤ 1 := by unfold bt; rcases a3 with h | h <;> rw [h] <;> simp
  have hbb : bt s0.μ (fr+j) ≤ 1 := by unfold bt; rcases b3 with h | h <;> rw [h] <;> simp
  have hsum : ∑ k ∈ Finset.range j, bt s0.μ (s0.ρ 31+k) * bt s0.μ (fr+k) ≤ j := by
    calc _ ≤ ∑ k ∈ Finset.range j, 1 := Finset.sum_le_sum fun k hk => by
          have h1 := hs k (by have := Finset.mem_range.mp hk; omega)
          have h2 := hb k (by have := Finset.mem_range.mp hk; omega)
          have u1 : bt s0.μ (s0.ρ 31+k) ≤ 1 := by
            unfold bt; rcases h1.2.2 with h | h <;> rw [h] <;> simp
          have u2 : bt s0.μ (fr+k) ≤ 1 := by
            unfold bt; rcases h2.2.2 with h | h <;> rw [h] <;> simp
          calc _ ≤ 1*1 := Nat.mul_le_mul u1 u2
            _ = 1 := rfl
      _ = j := by simp
  obtain ⟨u, hu⟩ : ∃ u, s.ρ 24 = u := ⟨_, rfl⟩
  rw [hu] at ic
  generalize hx1 : bt s0.μ (s0.ρ 31+j) = x1 at *
  generalize hx2 : bt s0.μ (fr+j) = x2 at *
  have h30 : (s0.μ (s0.ρ 31+j)).toNat = x1 := hx1
  have h32 : (s0.μ (fr+j)).toNat = x2 := hx2
  have hx : x1 * x2 ≤ 1 := by
    calc _ ≤ 1*1 := Nat.mul_le_mul hbs hbb
      _ = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, smRun, offJBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply,
      e2, e31, i18, hu, h30, h32, iμ, ir, ite_true, ite_false]
    have hu' : u + x1*x2 ≤ B := by omega
    generalize x1 * x2 = w at *
    and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · simp [smCost, offJBody, Sm.cost, Expr.cost]
  · simp +decide only [OffJInv, smRun, offJBody, Sm.step, slEv, Function.update_apply,
      e2, e31, i18, hu, h30, h32, iμ, ir, ite_true, ite_false]
    refine ⟨trivial, ?_, trivial, trivial, ?_⟩
    · intro x h18 h24' h30' h32'
      rw [if_neg h18, if_neg h24', if_neg h32', if_neg h30']
      exact iρ x h18 h24' h30' h32'
    · rw [Finset.sum_range_succ, ← ic, hx1, hx2]


/-- The count of the mask (the bit array at `fr`) in the group `g`. -/
def offCnt (μ : ℕ → ℤ) (fr S siteTab g : ℕ) : ℕ :=
  ∑ k ∈ Finset.range S, bt μ (siteTab+g*S+k) * bt μ (fr+k)

/-- The number of violated groups among the first `g`. -/
def offBad (μ : ℕ → ℤ) (fr S siteTab capTab g : ℕ) : ℕ :=
  ∑ g' ∈ Finset.range g, if bt μ (capTab+g') < offCnt μ fr S siteTab g' then 1 else 0

/-- The state after one group (the count of the group `s.ρ 17` is added to the violations). -/
def offGrpSt (S : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offGPost (loopIt (smRun ktE offJBody) 18 (smRun ktE offGPre s) S)

/-- The invariant of the group loop started in `s0`. -/
def OffGInv (fr S : ℕ) (s0 : SlSt) (g : ℕ) (s : SlSt) : Prop :=
  s.ρ 17 = g ∧ (∀ x, x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 →
    x ≠ 33 → s.ρ x = s0.ρ x) ∧ s.μ = s0.μ ∧ s.r = s0.r ∧
  s.ρ 23 = offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g

theorem off_g_step {fr S nG : ℕ} {s0 : SlSt} (h2 : s0.ρ 2 = fr) (h5 : s0.ρ 5 = S) (h23 : s0.ρ 23 = 0)
    (hsite : ∀ g < nG, ∀ k < S, s0.ρ 7+g*S+k < lim.space ∧ ((s0.ρ 7+g*S+k : ℕ) : ℤ) ∈ s0.r ∧
      (s0.μ (s0.ρ 7+g*S+k) = 0 ∨ s0.μ (s0.ρ 7+g*S+k) = 1))
    (hcap : ∀ g < nG, s0.ρ 8+g < lim.space ∧ ((s0.ρ 8+g : ℕ) : ℤ) ∈ s0.r ∧ 0 ≤ s0.μ (s0.ρ 8+g))
    (hb : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s0.r ∧ (s0.μ (fr+k) = 0 ∨ s0.μ (fr+k) = 1))
    (hsp : lim.space ≤ B) (hS : S ≤ B) (hnG : nG ≤ B) (hw : (B : ℤ) ≤ lim.word)
    (hgS : nG*S ≤ B) (hsB : s0.ρ 7+nG*S ≤ B) {g : ℕ} (hg : g < nG) {s : SlSt}
    (h : OffGInv fr S s0 g s) :
    Blk lim P d offGroup (offGrpSt S) (108*S+300) s ∧ (offGrpSt S s).ρ 17 = g ∧
      OffGInv fr S s0 (g+1) { offGrpSt S s with ρ := Function.update (offGrpSt S s).ρ 17 (g+1) } := by
  obtain ⟨i17, iρ, iμ, ir, ic⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h2]
  have e5 : s.ρ 5 = S := by rw [iρ 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h5]
  have e7 : s.ρ 7 = s0.ρ 7 := iρ 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e8 : s.ρ 8 = s0.ρ 8 := iρ 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c1, c2, c3⟩ := hcap g hg
  have hgS' : g*S ≤ nG*S := Nat.mul_le_mul_right _ hg.le
  have hpre : smOk ktE lim P d B offGPre s := by
    simp +decide only [smOk, offGPre, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e5, e7, e8,
      i17, iμ, ir, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega
  set s1 := smRun ktE offGPre s with hs1
  have f31 : s1.ρ 31 = s0.ρ 7+g*S := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, e5, e7, i17,
      ite_true, ite_false]
  have f24 : s1.ρ 24 = 0 := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, ite_true,
      ite_false]
  have f29 : s1.ρ 29 = bt s0.μ (s0.ρ 8+g) := by
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply, e8, i17, iμ,
      ite_true, ite_false]; rfl
  have fx : ∀ x, x ≠ 24 → x ≠ 29 → x ≠ 31 → s1.ρ x = s.ρ x := by
    intro x h24 h29 h31
    rw [hs1]; simp +decide only [smRun, offGPre, Sm.step, slEv, Function.update_apply]
    rw [if_neg h31, if_neg h24, if_neg h29]
  have fμ : s1.μ = s0.μ := by rw [hs1]; simp only [smRun, offGPre, Sm.step]; exact iμ
  have fr1 : s1.r = s0.r := by rw [hs1]; simp only [smRun, offGPre, Sm.step]; exact ir
  have f2 : s1.ρ 2 = fr := by rw [fx 2 (by norm_num) (by norm_num) (by norm_num), e2]
  have f5 : s1.ρ 5 = S := by rw [fx 5 (by norm_num) (by norm_num) (by norm_num), e5]
  have f23 : s1.ρ 23 = s.ρ 23 := fx 23 (by norm_num) (by norm_num) (by norm_num)
  have hbody : ∀ a ∈ offJBody, a.dest ≠ some 18 := by simp [offJBody, Sm.dest]
  have hrow : ∀ k < S, s1.ρ 31+k < lim.space ∧ ((s1.ρ 31+k : ℕ) : ℤ) ∈ s1.r ∧
      (s1.μ (s1.ρ 31+k) = 0 ∨ s1.μ (s1.ρ 31+k) = 1) := fun k hk => by
    rw [f31, fμ, fr1]; exact hsite g hg k hk
  have hbit : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ s1.r ∧
      (s1.μ (fr+k) = 0 ∨ s1.μ (fr+k) = 1) := fun k hk => by
    rw [fμ, fr1]; exact hb k hk
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hS) hw
  obtain ⟨hjb, hjI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hw 18 (v 5) S offJBody 100 s1
    (OffJInv fr s1) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h18 _ _ _ => by simp [Function.update_apply, h18], rfl, rfl, ?_⟩
      simp [f24])
    (fun j hj s h => off_j_step (by rw [f2]) f24 hrow hbit hsp hS hj h)
    (fun j hj s h => by
      have := h.2.1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, f5])
    hnS
  set sJ := loopIt (smRun ktE offJBody) 18 s1 S with hsJ
  obtain ⟨j18, jρ, jμ, jr, jc⟩ := hjI
  have g29 : sJ.ρ 29 = bt s0.μ (s0.ρ 8+g) := by
    rw [jρ 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num), f29]
  have g23 : sJ.ρ 23 = offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g := by
    rw [jρ 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num), f23, ic]
  have g24 : sJ.ρ 24 = offCnt s0.μ fr S (s0.ρ 7) g := by
    rw [jc, f31, fμ]; unfold offCnt; simp only [add_assoc]
  have gμ : sJ.μ = s0.μ := by rw [jμ, fμ]
  have gr : sJ.r = s0.r := by rw [jr, fr1]
  have hbadle : offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g ≤ g := by
    unfold offBad
    calc _ ≤ ∑ g' ∈ Finset.range g, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = g := by simp
  obtain ⟨cv, hcv⟩ : ∃ cv, offCnt s0.μ fr S (s0.ρ 7) g = cv := ⟨_, rfl⟩
  obtain ⟨bd, hbd⟩ : ∃ bd, offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g = bd := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ cp, bt s0.μ (s0.ρ 8+g) = cp := ⟨_, rfl⟩
  rw [hcv] at g24; rw [hbd] at g23 hbadle; rw [hcp] at g29
  have hpost : smOk ktE lim P d B offGPost sJ := by
    simp +decide only [smOk, offGPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply, g29, g24, g23,
      ite_true, ite_false]
    split_ifs <;> simp +decide only [slEv, slRok, Function.update_apply, ite_true, ite_false] <;>
      and_intros <;> first | trivial | assumption | omega
  have hblk := blk_seq (blk_sm ktE hw offGPre s hpre) (blk_seq hjb (blk_sm ktE hw offGPost sJ hpost))
  have hcP : smCost ktE offGPre s ≤ 100 := by simp [smCost, offGPre, Sm.cost, Expr.cost]
  have hcQ : smCost ktE offGPost sJ ≤ 100 := by simp [smCost, offGPost, Sm.cost, Expr.cost, Cn.cost]
  refine ⟨hblk.mono (by simp only [Expr.cost]; omega), ?_, ?_⟩
  · show (smRun ktE offGPost sJ).ρ 17 = g
    rw [smRun_ρ_ne ktE offGPost sJ (x := 17) (by simp [offGPost, Sm.dest]),
      jρ 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      fx 17 (by norm_num) (by norm_num) (by norm_num), i17]
  · show OffGInv fr S s0 (g+1) { smRun ktE offGPost sJ with
      ρ := Function.update (smRun ktE offGPost sJ).ρ 17 (g+1) }
    have h17 : sJ.ρ 17 = g := by
      rw [jρ 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
        fx 17 (by norm_num) (by norm_num) (by norm_num), i17]
    have hreg : ∀ x, x ≠ 17 → x ≠ 18 → x ≠ 23 → x ≠ 24 → x ≠ 29 → x ≠ 30 → x ≠ 31 → x ≠ 32 →
        x ≠ 33 → sJ.ρ x = s0.ρ x := fun x h17 h18 h23 h24 h29 h30 h31 h32 h33 => by
      rw [jρ x h18 h24 h30 h32, fx x h24 h29 h31, iρ x h17 h18 h23 h24 h29 h30 h31 h32 h33]
    simp +decide only [OffGInv, smRun, offGPost, Sm.step, Cn.b, slEv, Function.update_apply, g29, g24,
      g23, gμ, gr, ite_true, ite_false]
    have hbad : offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) (g+1) =
        offBad s0.μ fr S (s0.ρ 7) (s0.ρ 8) g +
          (if bt s0.μ (s0.ρ 8+g) < offCnt s0.μ fr S (s0.ρ 7) g then 1 else 0) := by
      unfold offBad; exact Finset.sum_range_succ _ _
    rw [hbad, hbd, hcp, hcv]
    refine ⟨trivial, fun x h17 h18 h23 h24 h29 h30 h31 h32 h33 => ?_, trivial, trivial, ?_⟩
    · rw [if_neg h17, if_neg h23]
      by_cases hlt : cp < cv
      · simp only [hlt, decide_true, ite_true, Function.update_apply, if_neg h33]
        exact hreg x h17 h18 h23 h24 h29 h30 h31 h32 h33
      · simp only [hlt, decide_false, Bool.false_eq_true, ite_false, Function.update_apply, if_neg h33]
        exact hreg x h17 h18 h23 h24 h29 h30 h31 h32 h33
    · by_cases hlt : cp < cv
      · simp [hlt, Function.update_apply, g23]
      · simp [hlt, Function.update_apply, g23]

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
# H2 / Q3, bank `tabs`, `off`: one mask, part A (store the offset, increment the bit array)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The context of the mask loop (started in `s00`): registers, space, tables, and the sizes. -/
structure OffCtx (lim : Limits) (B fr S nG : ℕ) (s00 : SlSt) (szD : ℕ → ℕ) : Prop where
  r2 : s00.ρ 2 = fr
  r5 : s00.ρ 5 = S
  r6 : s00.ρ 6 = nG
  r13 : s00.ρ 13 = 2^S
  r20 : s00.ρ 20 = fr+S
  sp : fr+S+2^S+1+8 ≤ lim.space
  hsp : lim.space ≤ B
  h5 : 5^S ≤ B
  hnG : nG ≤ B
  hgS : nG*S ≤ B
  hsB : s00.ρ 7+nG*S ≤ B
  hsite : ∀ g < nG, ∀ k < S, s00.ρ 7+g*S+k < fr ∧ ((s00.ρ 7+g*S+k : ℕ) : ℤ) ∈ s00.r ∧
    (s00.μ (s00.ρ 7+g*S+k) = 0 ∨ s00.μ (s00.ρ 7+g*S+k) = 1)
  hcap : ∀ g < nG, s00.ρ 8+g < fr ∧ ((s00.ρ 8+g : ℕ) : ℤ) ∈ s00.r ∧ 0 ≤ s00.μ (s00.ρ 8+g)
  hacc : ∀ m ≤ 2^S, ∑ j ∈ Finset.range m, szD j ≤ B
  hszD : ∀ m < 2^S, ∀ b : ℕ → ℕ, (∀ k < S, b k ≤ 1) → ∑ k ∈ Finset.range S, b k * 2^k = m →
    szD m = if ∀ g < nG, ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * b k ≤
        bt s00.μ (s00.ρ 8+g) then ∏ k ∈ Finset.range S, (4-3*b k) else 0

/-- The invariant of the mask loop: before round `m`, the bit array holds `m-1`. -/
def OffOInv (fr S : ℕ) (szD : ℕ → ℕ) (s00 : SlSt) (m : ℕ) (s : SlSt) : Prop :=
  s.ρ 15 = m ∧ (∀ x, (x ≤ 14 ∨ x = 20) → s.ρ x = s00.ρ x) ∧
  s.ρ 21 = ∑ j ∈ Finset.range m, szD j ∧ (∀ z < fr, s.μ z = s00.μ z) ∧
  (∀ k < S, 0 ≤ s.μ (fr+k) ∧ s.μ (fr+k) ≤ 1) ∧
  ∑ k ∈ Finset.range S, bt s.μ (fr+k) * 2^k = m-1 ∧
  (∀ j < m, s.μ (fr+S+j) = ((∑ i ∈ Finset.range j, szD i : ℕ) : ℤ)) ∧
  s00.r ⊆ s.r ∧ (∀ k < S, ((fr+k : ℕ) : ℤ) ∈ s.r) ∧ (∀ j < m, ((fr+S+j : ℕ) : ℤ) ∈ s.r)

/-- The state after the store, the increment loop, and `bad := 0`. -/
def offIncSt (S : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offMMid (loopIt (smRun ktE offIncBody) 16 (smRun ktE offMPre s) S)

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_mask_A {fr S nG : ℕ} {s00 : SlSt} {szD : ℕ → ℕ} (hc : OffCtx lim B fr S nG s00 szD)
    (hw : (B : ℤ) ≤ lim.word) {m : ℕ} (hm : m < 2^S) {s : SlSt} (h : OffOInv fr S szD s00 m s) :
    Blk lim P d (smStmt offMPre ;; (Stmt.for 16 (v 5) (smStmt offIncBody) ;; smStmt offMMid))
      (offIncSt S) (108*S+300) s ∧
    (∀ x, x ≠ 16 → x ≠ 22 → x ≠ 23 → x ≠ 25 → x ≠ 26 → x ≠ 27 → x ≠ 28 →
      (offIncSt S s).ρ x = s.ρ x) ∧ (offIncSt S s).ρ 23 = 0 ∧
    (offIncSt S s).ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt (offIncSt S s).μ (fr+k)) ∧
    (∀ k < S, 0 ≤ (offIncSt S s).μ (fr+k) ∧ (offIncSt S s).μ (fr+k) ≤ 1) ∧
    ∑ k ∈ Finset.range S, bt (offIncSt S s).μ (fr+k) * 2^k = m ∧
    (∀ z, (z < fr ∨ fr+S ≤ z) → (offIncSt S s).μ z = Function.update s.μ (fr+S+m) (s.ρ 21 : ℤ) z) ∧
    s.r ⊆ (offIncSt S s).r ∧ ((fr+S+m : ℕ) : ℤ) ∈ (offIncSt S s).r := by
  obtain ⟨i15, iρ, i21, iμ, ib, isum, ioff, ir, ilb, ilo⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by omega), hc.r2]
  have e20 : s.ρ 20 = fr+S := by rw [iρ 20 (by omega), hc.r20]
  have e5 : s.ρ 5 = S := by rw [iρ 5 (by omega), hc.r5]
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have h4 : 4^S ≤ B := le_trans (Nat.pow_le_pow_left (by norm_num) _) hc.h5
  have h5 := hc.h5
  have hsp := hc.hsp
  have hsp2 := hc.sp
  have hSB : S ≤ B := by omega
  have h8 : 8 ≤ B := by omega
  have hacc := hc.hacc m hm.le
  rw [← i21] at hacc
  have hpre : smOk ktE lim P d B offMPre s := by
    by_cases hm0 : 0 < m
    · simp +decide only [smOk, offMPre, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply,
        e20, i15, hm0, ite_true, ite_false, decide_true]
      and_intros <;> first | trivial | assumption | omega
    · simp +decide only [smOk, offMPre, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok, Function.update_apply,
        e20, i15, hm0, ite_true, ite_false, decide_false]
      and_intros <;> first | trivial | assumption | omega
  set sP := smRun ktE offMPre s with hsP
  have p25 : sP.ρ 25 = if 0 < m then 1 else 0 := by
    rw [hsP]; by_cases hm0 : 0 < m <;>
      simp +decide [smRun, offMPre, Sm.step, Cn.b, slEv, Function.update_apply, i15, hm0]
  have p22 : sP.ρ 22 = 1 := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply]
    split_ifs <;> rfl
  have pμ : sP.μ = Function.update s.μ (fr+S+m) ((s.ρ 21 : ℕ) : ℤ) := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply, e20, i15]
  have pr : sP.r = insert (((fr+S+m : ℕ)) : ℤ) s.r := by
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply, e20, i15]
  have pρ : ∀ x, x ≠ 22 → x ≠ 25 → sP.ρ x = s.ρ x := by
    intro x h22 h25
    rw [hsP]; simp +decide only [smRun, offMPre, Sm.step, slEv, Function.update_apply]
    split_ifs <;> simp_all
  have pb : ∀ k < S, 0 ≤ sP.μ (fr+k) ∧ sP.μ (fr+k) ≤ 1 := fun k hk => by
    rw [pμ, Function.update_of_ne (by omega)]; exact ib k hk
  have pmem : ∀ k, k < S → sP.μ (fr+k) = s.μ (fr+k) := fun k hk => by
    rw [pμ, Function.update_of_ne (by omega)]
  have hbody : ∀ a ∈ offIncBody, a.dest ≠ some 16 := by simp [offIncBody, Sm.dest]
  have hnS : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hSB) hw
  have p2 : sP.ρ 2 = fr := by rw [pρ 2 (by norm_num) (by norm_num), e2]
  have p25' : sP.ρ 25 ≤ 1 := by rw [p25]; split_ifs <;> omega
  obtain ⟨hjb, hjI⟩ := blk_loop_sm (lim := lim) (P := P) (d := d) ktE hw 16 (v 5) S offIncBody 100 sP
    (OffIncInv fr S sP) hbody (fun j s h => h.1)
    (by
      refine ⟨by simp, fun x h16 _ _ _ _ _ => by simp [Function.update_apply, h16], fun z _ => rfl,
        fun k _ => rfl, fun k hk => absurd hk (by omega), by simp [p22], by simpa using p25', by simp,
        Set.Subset.refl _⟩)
    (fun j hj s' h' => off_inc_step p2 p25' p22 pb (fun k hk => by rw [pr]; exact Set.mem_insert_of_mem _ (ilb k hk))
      (by omega) hsp h4 h8 hj h')
    (fun j hj s' h' => by
      have := h'.2.1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, pρ 5 (by norm_num) (by norm_num), e5])
    hnS
  set sI := loopIt (smRun ktE offIncBody) 16 sP S with hsI
  obtain ⟨j16, jρ, jμo, jμ, jμb, jp, jc, jsum, jr⟩ := hjI
  have hsumP : ∑ k ∈ Finset.range S, bt sP.μ (fr+k) * 2^k = m-1 :=
    (Finset.sum_congr rfl (fun k hk => by rw [show bt sP.μ (fr+k) = bt s.μ (fr+k) from by
      unfold bt; rw [pmem k (Finset.mem_range.mp hk)]])).trans isum
  have hcarry : sI.ρ 25 = 0 ∧ ∑ k ∈ Finset.range S, bt sI.μ (fr+k) * 2^k = m := by
    rw [hsumP, p25] at jsum
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp jc with h0 | h1
    · rw [h0] at jsum; refine ⟨h0, ?_⟩; split_ifs at jsum <;> omega
    · rw [h1] at jsum; split_ifs at jsum <;> omega
  have hmid : ∀ x, x ≠ 23 → (smRun ktE offMMid sI).ρ x = sI.ρ x := fun x hx => by
    simp [smRun, offMMid, Sm.step, Function.update_apply, hx]
  have hm23 : (smRun ktE offMMid sI).ρ 23 = 0 := by simp [smRun, offMMid, Sm.step, slEv]
  have hmμ : (smRun ktE offMMid sI).μ = sI.μ := rfl
  have hmr : (smRun ktE offMMid sI).r = sI.r := rfl
  have hblk := blk_seq (blk_sm ktE hw offMPre s hpre)
    (blk_seq hjb (blk_sm ktE hw offMMid sI (by simp [smOk, offMMid, Sm.ok, slRok])))
  have hcP : smCost ktE offMPre s ≤ 100 := by simp [smCost, offMPre, Sm.cost, Expr.cost, Cn.cost]
  have hcQ : smCost ktE offMMid sI ≤ 100 := by simp [smCost, offMMid, Sm.cost, Expr.cost]
  refine ⟨hblk.mono (by simp only [Expr.cost]; omega), ?_, ?_, ?_, ?_, hcarry.2, ?_, ?_, ?_⟩
  · intro x h16 h22 h23 h25 h26 h27 h28
    show (smRun ktE offMMid sI).ρ x = _
    rw [hmid x h23, jρ x h16 h22 h25 h26 h27 h28, pρ x h22 h25]
  · exact hm23
  · show (smRun ktE offMMid sI).ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt (smRun ktE offMMid sI).μ (fr+k))
    rw [hmid 22 (by norm_num), jp, hmμ]
  · exact jμb
  · intro z hz
    show (smRun ktE offMMid sI).μ z = _
    rw [hmμ, jμo z hz, pμ]
  · show s.r ⊆ (smRun ktE offMMid sI).r
    rw [hmr]
    intro z hz
    exact jr (by rw [pr]; exact Set.mem_insert_of_mem _ hz)
  · show _ ∈ (smRun ktE offMMid sI).r
    rw [hmr]
    exact jr (by rw [pr]; exact Set.mem_insert _ _)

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
# H2 / Q3, bank `tabs`, `off`: one mask, part B (validity, size, the next offset)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The state after one mask. -/
def offMaskSt (S nG : ℕ) (s : SlSt) : SlSt :=
  smRun ktE offMPost (loopIt (offGrpSt S) 17 (offIncSt S s) nG)

theorem off_bad_zero_iff (μ : ℕ → ℤ) (fr S siteTab capTab nG : ℕ) :
    offBad μ fr S siteTab capTab nG = 0 ↔ ∀ g < nG, offCnt μ fr S siteTab g ≤ bt μ (capTab+g) := by
  unfold offBad
  rw [Finset.sum_eq_zero_iff]
  refine forall_congr' fun g => ?_
  simp only [Finset.mem_range]
  refine imp_congr_right fun _ => ?_
  split_ifs with h <;> simp [h] <;> omega

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_mask_step {fr S nG : ℕ} {s00 : SlSt} {szD : ℕ → ℕ} (hc : OffCtx lim B fr S nG s00 szD)
    (hw : (B : ℤ) ≤ lim.word) {m : ℕ} (hm : m < 2^S) {s : SlSt} (h : OffOInv fr S szD s00 m s) :
    Blk lim P d offMask (offMaskSt S nG) (nG*(108*S+308)+108*S+420) s ∧
      (offMaskSt S nG s).ρ 15 = m ∧
      OffOInv fr S szD s00 (m+1) { offMaskSt S nG s with
        ρ := Function.update (offMaskSt S nG s).ρ 15 (m+1) } := by
  have hA := off_mask_A (P := P) (d := d) hc hw hm h
  obtain ⟨hAb, hAρ, hA23, hA22, hAb01, hAsum, hAμ, hAr1, hAr2⟩ := hA
  obtain ⟨i15, iρ, i21, iμ, ib, isum, ioff, ir, ilb, ilo⟩ := h
  set sM := offIncSt S s with hsM
  have h5 := hc.h5
  have hsp := hc.hsp
  have hsp2 := hc.sp
  have hK : 2^S ≤ 5^S := Nat.pow_le_pow_left (by norm_num) _
  have hS5 : S < 2^S := Nat.lt_two_pow_self
  have hSB : S ≤ B := by omega
  have hreg : ∀ x, (x ≤ 14 ∨ x = 20) → sM.ρ x = s00.ρ x := fun x hx => by
    rw [hAρ x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), iρ x hx]
  have hμfr : ∀ z < fr, sM.μ z = s00.μ z := fun z hz => by
    rw [hAμ z (Or.inl hz), Function.update_of_ne (by omega), iμ z hz]
  have hrs : s00.r ⊆ sM.r := ir.trans hAr1
  have m2 : sM.ρ 2 = fr := by rw [hreg 2 (by omega), hc.r2]
  have m5 : sM.ρ 5 = S := by rw [hreg 5 (by omega), hc.r5]
  have m6 : sM.ρ 6 = nG := by rw [hreg 6 (by omega), hc.r6]
  have m7 : sM.ρ 7 = s00.ρ 7 := hreg 7 (by omega)
  have m8 : sM.ρ 8 = s00.ρ 8 := hreg 8 (by omega)
  have hsite' : ∀ g < nG, ∀ k < S, sM.ρ 7+g*S+k < lim.space ∧ ((sM.ρ 7+g*S+k : ℕ) : ℤ) ∈ sM.r ∧
      (sM.μ (sM.ρ 7+g*S+k) = 0 ∨ sM.μ (sM.ρ 7+g*S+k) = 1) := fun g hg k hk => by
    obtain ⟨a1, a2, a3⟩ := hc.hsite g hg k hk
    rw [m7]
    exact ⟨by omega, hrs a2, by rw [hμfr _ a1]; exact a3⟩
  have hcap' : ∀ g < nG, sM.ρ 8+g < lim.space ∧ ((sM.ρ 8+g : ℕ) : ℤ) ∈ sM.r ∧ 0 ≤ sM.μ (sM.ρ 8+g) :=
    fun g hg => by
    obtain ⟨a1, a2, a3⟩ := hc.hcap g hg
    rw [m8]
    exact ⟨by omega, hrs a2, by rw [hμfr _ a1]; exact a3⟩
  have hb' : ∀ k < S, fr+k < lim.space ∧ ((fr+k : ℕ) : ℤ) ∈ sM.r ∧
      (sM.μ (fr+k) = 0 ∨ sM.μ (fr+k) = 1) := fun k hk => by
    have := hAb01 k hk
    exact ⟨by omega, hAr1 (ilb k hk), by omega⟩
  have hnG' : (nG : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hc.hnG) hw
  obtain ⟨hgb, hgI⟩ := blk_loop (lim := lim) (P := P) (d := d) hw 17 (v 6) nG offGroup (offGrpSt S)
    (108*S+300) sM (OffGInv fr S sM)
    (by
      refine ⟨by simp, fun x h17 _ _ _ _ _ _ _ _ => by simp [Function.update_apply, h17], rfl, rfl, ?_⟩
      simp [offBad, hA23])
    (fun g hg s' h' => off_g_step m2 m5 hA23 hsite' hcap' hb' hsp hSB hc.hnG hw hc.hgS
      (by rw [m7]; exact hc.hsB) hg h')
    (fun g hg s' h' => by
      have := h'.2.1 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨trivial, ?_⟩
      simp only [slEv]; rw [this, m6])
    hnG'
  set sG := loopIt (offGrpSt S) 17 sM nG with hsG
  obtain ⟨g17, gρ, gμ, gr, gbad⟩ := hgI
  have q21 : sG.ρ 21 = s.ρ 21 := by
    rw [gρ 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hAρ 21 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have q22 : sG.ρ 22 = ∏ k ∈ Finset.range S, (4-3*bt sM.μ (fr+k)) := by
    rw [gρ 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num), hA22]
  have hbb : ∀ k < S, bt sM.μ (fr+k) ≤ 1 := fun k hk => by
    have := hAb01 k hk; unfold bt; omega
  have hcond : (∀ g < nG, offCnt sM.μ fr S (sM.ρ 7) g ≤ bt sM.μ (sM.ρ 8+g)) ↔
      ∀ g < nG, ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * bt sM.μ (fr+k) ≤
        bt s00.μ (s00.ρ 8+g) := by
    refine forall_congr' fun g => imp_congr_right fun hg => ?_
    have e1 : bt sM.μ (sM.ρ 8+g) = bt s00.μ (s00.ρ 8+g) := by
      unfold bt; rw [m8, hμfr _ (hc.hcap g hg).1]
    have e2 : offCnt sM.μ fr S (sM.ρ 7) g =
        ∑ k ∈ Finset.range S, bt s00.μ (s00.ρ 7+g*S+k) * bt sM.μ (fr+k) := by
      unfold offCnt
      refine Finset.sum_congr rfl fun k hk => ?_
      have := (hc.hsite g hg k (Finset.mem_range.mp hk)).1
      unfold bt; rw [m7, hμfr _ this]
    rw [e1, e2]
  have hsz : szD m = if offBad sM.μ fr S (sM.ρ 7) (sM.ρ 8) nG = 0 then sM.ρ 22 else 0 := by
    rw [hc.hszD m hm (fun k => bt sM.μ (fr+k)) hbb hAsum, hA22]
    simp only [off_bad_zero_iff, hcond]
  obtain ⟨bd, hbd⟩ : ∃ bd, offBad sM.μ fr S (sM.ρ 7) (sM.ρ 8) nG = bd := ⟨_, rfl⟩
  rw [hbd] at gbad hsz
  obtain ⟨pp, hpp⟩ : ∃ pp, sM.ρ 22 = pp := ⟨_, rfl⟩
  rw [hpp] at hsz
  have q22' : sG.ρ 22 = pp := by rw [gρ 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hpp]
  have hacc := hc.hacc (m+1) hm
  rw [Finset.sum_range_succ, ← i21, hsz] at hacc
  have hpost : smOk ktE lim P d B offMPost sG := by
    by_cases hz : bd = 0
    · simp +decide only [smOk, offMPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok,
        Function.update_apply, q21, q22', gbad, hz, ite_true, ite_false, decide_true]
      rw [if_pos hz] at hacc
      and_intros <;> first | trivial | assumption | omega
    · simp +decide only [smOk, offMPost, Sm.ok, Sm.step, Cn.ok, Cn.b, slEv, slRok,
        Function.update_apply, q21, q22', gbad, hz, ite_true, ite_false, decide_false]
      rw [if_neg hz] at hacc
      and_intros <;> first | trivial | assumption | omega
  have hF21 : (smRun ktE offMPost sG).ρ 21 = s.ρ 21 + szD m := by
    rw [hsz]; by_cases hz : bd = 0
    · simp +decide [smRun, offMPost, Sm.step, Cn.b, slEv, Function.update_apply, q21, q22', gbad, hz]
    · simp +decide [smRun, offMPost, Sm.step, Cn.b, slEv, Function.update_apply, q21, q22', gbad, hz]
  have hFx : ∀ x, x ≠ 21 → x ≠ 34 → (smRun ktE offMPost sG).ρ x = sG.ρ x := fun x h21 h34 => by
    rw [smRun_ρ_ne ktE offMPost sG (x := x) (by
      intro a ha; simp only [offMPost, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> simp [Sm.dest] <;> omega)]
  have hFμ : (smRun ktE offMPost sG).μ = sG.μ := rfl
  have hFr : (smRun ktE offMPost sG).r = sG.r := rfl
  have hblk := blk_seq hAb (blk_seq (blk_sm ktE hw [] sM trivial)
    (blk_seq hgb (blk_sm ktE hw offMPost sG hpost)))
  have hcQ : smCost ktE offMPost sG ≤ 100 := by simp [smCost, offMPost, Sm.cost, Expr.cost, Cn.cost]
  have hF15 : (offMaskSt S nG s).ρ 15 = m := by
    show (smRun ktE offMPost sG).ρ 15 = m
    rw [hFx 15 (by norm_num) (by norm_num),
      gρ 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num),
      hAρ 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num), i15]
  refine ⟨hblk.mono (by simp only [Expr.cost, smCost]; rw [show 1+(108*S+300)+7 = 108*S+308 by omega]; omega), hF15, ?_⟩
  show OffOInv fr S szD s00 (m+1) { smRun ktE offMPost sG with
    ρ := Function.update (smRun ktE offMPost sG).ρ 15 (m+1) }
  have hμF' : (smRun ktE offMPost sG).μ = sM.μ := hFμ.trans gμ
  have hμF : ∀ z, (smRun ktE offMPost sG).μ z = sM.μ z := fun z => by rw [hμF']
  have hrF : sM.r ⊆ (smRun ktE offMPost sG).r := by rw [hFr, gr]
  refine ⟨by simp, fun x hx => ?_, ?_, fun z hz => ?_, fun k hk => ?_, ?_, fun j hj => ?_,
    ir.trans (hAr1.trans hrF), fun k hk => hrF (hAr1 (ilb k hk)), fun j hj => ?_⟩
  · have h15 : x ≠ 15 := by omega
    simp only [Function.update_apply, if_neg h15]
    rw [hFx x (by omega) (by omega),
      gρ x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega), hreg x hx]
  · simp only [Function.update_apply, show (21:ℕ) ≠ 15 by norm_num, if_false]
    rw [hF21, i21, Finset.sum_range_succ]
  · simp only [hμF]; exact (hμfr z hz)
  · simp only [hμF]; exact hAb01 k hk
  · rw [hμF', hAsum]; omega
  · simp only [hμF]
    rw [hAμ _ (Or.inr (by omega))]
    by_cases hjm : j = m
    · subst hjm; simp [i21]
    · rw [Function.update_of_ne (by omega)]; exact ioff j (by omega)
  · by_cases hjm : j = m
    · subst hjm; exact hrF hAr2
    · exact hrF (hAr1 (ilo j (by omega)))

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
# H2 / Q3, bank `tabs`, `off`: the prologue (registers) and the zeroing loop (`K = 2^S`, bits := 0)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem off_getD3 (b r fr x : ℕ) (hx : 3 ≤ x) : [b, r, fr].getD x 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
  rfl

section

variable {lim : Limits} {P : Program} {d B : ℕ}

theorem off_pre {b r fr rw dsc S nG siteTab capTab powT mid cut repT : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} (hrf : r+6 ≤ fr) (hfr : fr ≤ lim.space) (hrw : rw+3 < fr) (hdsc : dsc+3 < fr)
    (m1 : mem (r+1) = rw) (m2 : mem (r+2) = powT) (m3 : mem (r+3) = mid) (m4 : mem (r+4) = cut)
    (m5 : mem (r+5) = repT) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (l3 : ((r+3 : ℕ) : ℤ) ∈ live) (l4 : ((r+4 : ℕ) : ℤ) ∈ live) (l5 : ((r+5 : ℕ) : ℤ) ∈ live)
    (n2 : mem (rw+2) = dsc) (k2 : ((rw+2 : ℕ) : ℤ) ∈ live)
    (q0 : mem dsc = S) (q1 : mem (dsc+1) = nG) (q2 : mem (dsc+2) = siteTab) (q3 : mem (dsc+3) = capTab)
    (j0 : ((dsc : ℕ) : ℤ) ∈ live) (j1 : ((dsc+1 : ℕ) : ℤ) ∈ live) (j2 : ((dsc+2 : ℕ) : ℤ) ∈ live)
    (j3 : ((dsc+3 : ℕ) : ℤ) ∈ live) (hsp : lim.space ≤ B) (hSB : fr+S ≤ B) (h2 : 2 ≤ B) :
    smOk ktE lim P d B offPre (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktE offPre (m3init [b,r,fr] mem live)).ρ;
      ρ 0 = b ∧ ρ 1 = r ∧ ρ 2 = fr ∧ ρ 3 = rw ∧ ρ 4 = dsc ∧ ρ 5 = S ∧ ρ 6 = nG ∧ ρ 7 = siteTab ∧
        ρ 8 = capTab ∧ ρ 9 = powT ∧ ρ 10 = mid ∧ ρ 11 = cut ∧ ρ 12 = repT ∧ ρ 13 = 1 ∧
        ρ 20 = fr+S ∧ (∀ x, 14 ≤ x → x ≠ 20 → ρ x = 0)) ∧
    (smRun ktE offPre (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktE offPre (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, offPre, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, m2, m3, m4, m5, n2, q0, q1, q2, q3, Int.toNat_natCast,
    List.getD_cons_succ, List.getD_cons_zero, List.getD_nil, ite_true, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · refine ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial, ?_⟩
    intro x h14 h20
    have hn : ∀ y, y ≤ 13 → x ≠ y := fun y hy => by omega
    simp only [h20, hn 13 (by omega), hn 12 (by omega), hn 11 (by omega), hn 10 (by omega),
      hn 9 (by omega), hn 8 (by omega), hn 7 (by omega), hn 6 (by omega), hn 5 (by omega),
      hn 4 (by omega), hn 3 (by omega), hn 2 (by omega), hn 1 (by omega), hn 0 (by omega), if_false]
    exact off_getD3 b r fr x (by omega)
  · and_intros <;> first | rfl | trivial

/-- The invariant of the zeroing loop started in `s0`. -/
def OffZInv (fr : ℕ) (s0 : SlSt) (j : ℕ) (s : SlSt) : Prop :=
  s.ρ 14 = j ∧ (∀ x, x ≠ 13 → x ≠ 14 → s.ρ x = s0.ρ x) ∧ s.ρ 13 = 2^j ∧
  (∀ z, (z < fr ∨ fr+j ≤ z) → s.μ z = s0.μ z) ∧ (∀ k < j, s.μ (fr+k) = 0) ∧ s0.r ⊆ s.r ∧
  (∀ k < j, ((fr+k : ℕ) : ℤ) ∈ s.r)

theorem off_z_step {fr S : ℕ} {s0 : SlSt} (h2 : s0.ρ 2 = fr) (hfr : fr+S ≤ lim.space)
    (hsp : lim.space ≤ B) (hK : 2^S ≤ B) {j : ℕ} (hj : j < S) {s : SlSt} (h : OffZInv fr s0 j s) :
    smOk ktE lim P d B offZBody s ∧ smCost ktE offZBody s ≤ 100 ∧
      OffZInv fr s0 (j+1) { smRun ktE offZBody s with
        ρ := Function.update (smRun ktE offZBody s).ρ 14 (j+1) } := by
  obtain ⟨i14, iρ, i13, iμ, iz, ir, ilv⟩ := h
  have e2 : s.ρ 2 = fr := by rw [iρ 2 (by norm_num) (by norm_num), h2]
  have h2j : 2^j * 2 ≤ 2^S := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hj
  refine ⟨?_, ?_, ?_⟩
  · simp +decide only [smOk, offZBody, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, e2, i14,
      i13, ite_true, ite_false]
    and_intros <;> first | trivial | assumption | omega
  · simp [smCost, offZBody, Sm.cost, Expr.cost]
  · simp +decide only [OffZInv, smRun, offZBody, Sm.step, slEv, Function.update_apply, e2, i14, i13,
      ite_true, ite_false]
    refine ⟨trivial, fun x h13 h14 => ?_, by rw [pow_succ]; ring, fun z hz => ?_, fun k hk => ?_,
      fun z hz => Set.mem_insert_of_mem _ (ir hz), fun k hk => ?_⟩
    · rw [if_neg h14, if_neg h13]; exact iρ x h13 h14
    · rw [if_neg (by omega)]; exact iμ z (by omega)
    · by_cases hkj : k = j
      · subst hkj; simp
      · rw [if_neg (by omega)]; exact iz k (by omega)
    · by_cases hkj : k = j
      · subst hkj; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (ilv k (by omega))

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
# H2 / Q3, bank `tabs`, `pow`: the loops (a counting loop, the powers of two)

`ktCntBody` (counter register 9; `a,b,c` in registers 13, 12, 14, the count in 15) counts the
`i < n` with `i·a+b < c`; `ktPowBody` (counter 9; destination 22, power 23) writes `2^i` at `dst+i`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def ktCntBody : List Sm :=
  [.cset (.lt ((v 9 *' v 13) +' v 12) (v 14)) 15 (v 15 +' k 1)]

def ktPowBody : List Sm := [.st (v 22 +' v 9) (v 23), .set 23 (v 23 *' k 2)]

def ktPowMem (μ : ℕ → ℤ) (dst j : ℕ) : ℕ → ℤ :=
  fun z => if dst ≤ z ∧ z < dst+j then ((2^(z-dst) : ℕ) : ℤ) else μ z

section

variable (E : SmEnv)

theorem kt_cnt_iter (s0 : SlSt) (a b c Z : ℕ) (h12 : s0.ρ 12 = b) (h13 : s0.ρ 13 = a)
    (h14 : s0.ρ 14 = c) (hZ : ∀ i, i*a+b < c ↔ i < Z) :
    ∀ j, (∀ x, x ≠ 9 → x ≠ 15 → (smIter E ktCntBody 9 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ktCntBody 9 s0 j).ρ 9 = j ∧
      (smIter E ktCntBody 9 s0 j).ρ 15 = s0.ρ 15 + min j Z ∧
      (smIter E ktCntBody 9 s0 j).μ = s0.μ ∧ (smIter E ktCntBody 9 s0 j).r = s0.r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    exact ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [Function.update_apply], by simp, by simp⟩
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr⟩ := ih
    simp only [smIter]
    generalize smIter E ktCntBody 9 s0 j = s at *
    have e12 : s.ρ 12 = b := by rw [h0 12 (by norm_num) (by norm_num), h12]
    have e13 : s.ρ 13 = a := by rw [h0 13 (by norm_num) (by norm_num), h13]
    have e14 : s.ρ 14 = c := by rw [h0 14 (by norm_num) (by norm_num), h14]
    have hc := hZ j
    by_cases hj : j < Z
    · have hlt : j*a+b < c := hc.mpr hj
      simp only [smRun, ktCntBody, Sm.step, slEv, Cn.b, Function.update_apply, h1, e12, e13, e14, hlt,
        decide_true, if_true]
      refine ⟨fun x hx h15 => by simp [hx, h15, h0 x hx h15], by simp, ?_, hm, hr⟩
      simp [h2, show min (j+1) Z = j+1 by omega, show min j Z = j by omega]; omega
    · have hlt : ¬ j*a+b < c := fun h => hj (hc.mp h)
      simp only [smRun, ktCntBody, Sm.step, slEv, Cn.b, Function.update_apply, h1, e12, e13, e14, hlt,
        decide_false, if_false]
      refine ⟨fun x hx h15 => by simp [hx, h15, h0 x hx h15], by simp, ?_, hm, hr⟩
      simp [h2, show min (j+1) Z = min j Z by omega]

theorem kt_pow_iter (s0 : SlSt) (dst : ℕ) (h22 : s0.ρ 22 = dst) (h23 : s0.ρ 23 = 1) :
    ∀ j, (∀ x, x ≠ 9 → x ≠ 23 → (smIter E ktPowBody 9 s0 j).ρ x = s0.ρ x) ∧
      (smIter E ktPowBody 9 s0 j).ρ 9 = j ∧ (smIter E ktPowBody 9 s0 j).ρ 23 = 2^j ∧
      (smIter E ktPowBody 9 s0 j).μ = ktPowMem s0.μ dst j ∧
      s0.r ⊆ (smIter E ktPowBody 9 s0 j).r ∧
      m3cells dst j ⊆ (smIter E ktPowBody 9 s0 j).r := by
  intro j
  induction j with
  | zero =>
    simp only [smIter]
    refine ⟨fun x hx _ => by simp [Function.update_apply, hx], by simp, by simp [h23], ?_,
      Set.Subset.refl _, ?_⟩
    · funext z; simp [ktPowMem]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      omega
  | succ j ih =>
    obtain ⟨h0, h1, h2, hm, hr, hc⟩ := ih
    simp only [smIter]
    generalize smIter E ktPowBody 9 s0 j = s at *
    have e22 : s.ρ 22 = dst := by rw [h0 22 (by norm_num) (by norm_num), h22]
    simp only [smRun, ktPowBody, Sm.step, slEv, Function.update_apply, h1, h2, e22]
    refine ⟨fun x hx h23' => by simp [hx, h23', h0 x hx h23'], by simp, by simp [pow_succ], ?_,
      fun z hz => Set.mem_insert_of_mem _ (hr hz), ?_⟩
    · funext z
      by_cases hz : z = dst+j
      · subst hz; simp [ktPowMem]
      · rw [Function.update_of_ne hz, hm]; simp only [ktPowMem]
        by_cases h3 : dst ≤ z ∧ z < dst+(j+1)
        · rw [if_pos ⟨h3.1, by omega⟩, if_pos h3]
        · rw [if_neg (by omega), if_neg h3]
    · intro z hz
      simp only [m3cells, Set.mem_ofPred_eq] at hz
      by_cases h : z = ((dst+j : ℕ) : ℤ)
      · subst h; exact Set.mem_insert _ _
      · refine Set.mem_insert_of_mem _ (hc ?_)
        simp only [m3cells, Set.mem_ofPred_eq]; push_cast at h hz ⊢; omega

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
# H2 / Q3, bank `tabs`, `pow`: the code, the `clog₄` call and the first block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracle of the only call (`clog₄`). -/
def ktPowE : SmEnv where
  O _ vals _ := Nat.clog 4 (vals.getD 0 0 * vals.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 12*Nat.clog 4 (vals.getD 0 0 * vals.getD 1 0)+20

/-- Registers `3 r₁, 4 ctx, 5 n, 6 s, 7 p, 8 mid, 10 dsc, 11 sites`; `12,13,14,15` set the count
of `i < n` with `i·s < n`. -/
def ktPowA1 : List Sm :=
  [.ld 3 (v 1 +' k 1), .ld 4 (v 3 +' k 1), .ld 5 (v 4), .ld 6 (v 4 +' k 5), .ld 7 (v 4 +' k 6)]

def ktPowA2 : List Sm :=
  [.ld 10 (v 1 +' k 2), .ld 11 (v 10), .set 12 (k 0), .set 13 (v 6), .set 14 (v 5), .set 15 (k 0)]

def ktPowA (pc : ℕ) : List Sm := ktPowA1 ++ (.call pc [v 6, v 7] 8 :: ktPowA2)

/-- After loop 1: `len`, `reqs`, `L`, `dst`, the power, and the arguments of the cutoff count. -/
def ktPowB1 : List Sm :=
  [.set 16 (v 5 *' v 5), .set 17 (v 15 *' v 16), .set 18 (v 11 +' k 1), .set 19 (v 17 *' v 18),
   .set 20 (v 8 *' k 20), .set 21 (v 20 +' k 3), .set 22 (v 2), .set 23 (k 1)]

def ktPowC1 : List Sm :=
  [.set 24 (v 8 *' k 16049728942921248), .set 14 (v 24 +' k 1), .set 12 (k 100000000000000000),
   .set 13 (k 100000000000000000), .set 15 (k 0)]

/-- The record `[fr', rw, powT, mid, cut, reqs]` at `fr+L`, returned. -/
def ktPowPost : List Sm :=
  [.set 26 (v 15 +' k 1), .set 27 (v 22 +' v 21), .st (v 27) (v 27 +' k 6), .st (v 27 +' k 1) (v 1),
   .st (v 27 +' k 2) (v 22), .st (v 27 +' k 3) (v 8), .st (v 27 +' k 4) (v 26),
   .st (v 27 +' k 5) (v 19), .set 0 (v 27)]

def h2q3ktPowBody (pc : ℕ) : Stmt :=
  (smStmt (ktPowA pc) ;; (Stmt.for 9 (v 5) (smStmt ktCntBody) ;; smStmt ktPowB1)) ;;
  ((smStmt [] ;; (Stmt.for 9 (v 21) (smStmt ktPowBody) ;; smStmt ktPowC1)) ;;
   (smStmt [] ;; (Stmt.for 9 (v 8) (smStmt ktCntBody) ;; smStmt ktPowPost)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- `clog₄` as an initialized procedure. -/
theorem kt_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p (d+1) [(s : ℤ), (q : ℤ)] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = ((Nat.clog 4 (s*q) : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨σ', c, hex, hc, h0, hm⟩ := pcClog4_ends (lim := lim) (P := P) (d := d+1) (s := s) (p := q)
    (μ := μ) hB hB4 hB1
  obtain ⟨r', hI⟩ := oracleNativeInitializedExec_of_noHeapReads hex
    (fun _ _ ha _ => Bool.noConfusion ha) pcLayout_noHeap.1 r
  exact ⟨pcClog4Body, hp, σ', c, r', hI, hc, h0, hm, hI.keeps⟩

theorem kt_call_ok {pc B s q : ℕ} (st : SlSt) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B)
    (h6 : st.ρ 6 = s) (h7 : st.ρ 7 = q) :
    Sm.ok ktPowE lim P d B (.call pc [v 6, v 7] 8) st ∧
      Sm.step ktPowE (.call pc [v 6, v 7] 8) st =
        ⟨Function.update st.ρ 8 (Nat.clog 4 (s*q)), st.μ, st.r⟩ := by
  refine ⟨?_, ?_⟩
  · simp only [Sm.ok, slEv, slRok, List.map_cons, List.map_nil, h6, h7, ktPowE]
    refine ⟨by simp [slRok], hd, Set.Subset.refl _, fun r0 hr0 => ?_⟩
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    exact (kt_clog_imeets (d := d) (μ := st.μ) (r := r0) hpc hB hB4 hB1).mono le_rfl
      (fun ret μ' r' ⟨h1, h2, h3⟩ => ⟨h1, h2, hr0.trans h3⟩)
  · simp only [Sm.step, slEv, List.map_cons, List.map_nil, h6, h7, ktPowE, List.getD_cons_zero,
      List.getD_cons_succ]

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
# H2 / Q3, bank `tabs`, `pow`: the first block (loads, `clog₄`, the loop-1 arguments)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_smOk_append {lim : Limits} {P : Program} {d B : ℕ} (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smOk E lim P d B (l1 ++ l2) s ↔
      smOk E lim P d B l1 s ∧ smOk E lim P d B l2 (smRun E l1 s)
  | [], l2, s => by simp [smOk, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smOk, smRun, kt_smOk_append E l1 l2 (a.step E s), and_assoc]

theorem kt_smCost_append (E : SmEnv) :
    ∀ (l1 l2 : List Sm) (s : SlSt), smCost E (l1 ++ l2) s = smCost E l1 s + smCost E l2 (smRun E l1 s)
  | [], l2, s => by simp [smCost, smRun]
  | a :: l1, l2, s => by
      simp only [List.cons_append, smCost, smRun, kt_smCost_append E l1 l2 (a.step E s)]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_A1 {b r fr r₁ ctx n s p : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {B : ℕ}
    (hrf : r+3 < lim.space) (hB : r₁+1 < lim.space) (hc : ctx+6 < lim.space) (hBs : lim.space ≤ B)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) :
    smOk ktPowE lim P d B ktPowA1 (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 7 = p) ∧
    (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live)).r = live := by
  simp +decide only [smOk, smRun, ktPowA1, Sm.ok, Sm.step, slEv, slRok, m3init,
    Function.update_apply, m1, f1, c0, c5, c6, Int.toNat_natCast, List.getD_cons_succ,
    List.getD_cons_zero, List.getD_nil, ite_true, ite_false, add_assoc]
  refine ⟨?_, ?_⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · and_intros <;> first | rfl | trivial

theorem kt_A2 {r fr dsc n s sites : ℕ} {mem : ℕ → ℤ} {B : ℕ} (st : SlSt)
    (hd : dsc < lim.space) (hB : r+2 < lim.space) (hBs : lim.space ≤ B)
    (h1 : st.ρ 1 = r) (h5 : st.ρ 5 = n) (h6 : st.ρ 6 = s) (hμ : st.μ = mem)
    (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites) (l2 : ((r+2 : ℕ) : ℤ) ∈ st.r)
    (le0 : ((dsc : ℕ) : ℤ) ∈ st.r) :
    smOk ktPowE lim P d B ktPowA2 st ∧
    (let ρ := (smRun ktPowE ktPowA2 st).ρ;
      ρ 1 = r ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 11 = sites ∧ ρ 12 = 0 ∧ ρ 13 = s ∧ ρ 14 = n ∧ ρ 15 = 0 ∧
        (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 → x ≠ 15 → ρ x = st.ρ x)) ∧
    (smRun ktPowE ktPowA2 st).μ = mem ∧ (smRun ktPowE ktPowA2 st).r = st.r := by
  simp +decide only [smOk, smRun, ktPowA2, Sm.ok, Sm.step, slEv, slRok, hμ,
    Function.update_apply, h1, h5, h6, m2, e0, Int.toNat_natCast, ite_true, ite_false, add_assoc]
  refine ⟨?_, ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, ?_⟩, trivial⟩
  · and_intros <;> first | trivial | assumption | omega | exact Int.natCast_nonneg _
  · intro x h10 h11 h12 h13 h14 h15
    simp [h10, h11, h12, h13, h14, h15]

theorem kt_powA {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {B : ℕ}
    (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth) (hBw : (B : ℤ) ≤ lim.word)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hBs : lim.space ≤ B)
    (hB4 : 4^Nat.clog 4 (s*p) ≤ B) (hB1 : 4 ≤ B)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) :
    smOk ktPowE lim P d B (ktPowA pc) (m3init [b,r,fr] mem live) ∧
    (let ρ := (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).ρ;
      ρ 1 = r ∧ ρ 2 = fr ∧ ρ 5 = n ∧ ρ 6 = s ∧ ρ 8 = Nat.clog 4 (s*p) ∧ ρ 11 = sites ∧
        ρ 12 = 0 ∧ ρ 13 = s ∧ ρ 14 = n ∧ ρ 15 = 0) ∧
    (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).μ = mem ∧
    (smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live)).r = live ∧
    smCost ktPowE (ktPowA pc) (m3init [b,r,fr] mem live) ≤ 12*Nat.clog 4 (s*p)+300 := by
  obtain ⟨o1, ⟨a1, a2, a5, a6, a7⟩, aμ, ar⟩ := kt_A1 (lim := lim) (P := P) (d := d) (b := b)
    (fr := fr) (B := B) (by omega) hr₁ hc hBs m1 f1 c0 c5 c6 l1 lf1 lc0 lc5 lc6
  set s1 := smRun ktPowE ktPowA1 (m3init [b,r,fr] mem live) with hs1
  obtain ⟨ok, hst⟩ := kt_call_ok (lim := lim) (P := P) (d := d) (pc := pc) (B := B) (s := s) (q := p)
    s1 hpc hd hBw hB4 hB1 a6 a7
  set s2 := Sm.step ktPowE (.call pc [v 6, v 7] 8) s1 with hs2
  have b1 : s2.ρ 1 = r := by rw [hst]; simp [Function.update_apply, a1]
  have b5 : s2.ρ 5 = n := by rw [hst]; simp [Function.update_apply, a5]
  have b6 : s2.ρ 6 = s := by rw [hst]; simp [Function.update_apply, a6]
  have bμ : s2.μ = mem := by rw [hst]; exact aμ
  have br : s2.r = live := by rw [hst]; exact ar
  obtain ⟨o2, ⟨c1, c5', c6', c11, c12, c13, c14, c15, co⟩, cμ, cr⟩ := kt_A2 (lim := lim) (P := P)
    (d := d) (r := r) (fr := fr) (dsc := dsc) (n := n) (s := s) (sites := sites) (mem := mem) (B := B)
    s2 hds (by omega) hBs b1 b5 b6 bμ m2 e0 (by rw [br]; exact l2) (by rw [br]; exact le0)
  have hsm : smRun ktPowE (ktPowA pc) (m3init [b,r,fr] mem live) = smRun ktPowE ktPowA2 s2 := by
    rw [ktPowA, smRun_append]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ktPowA, kt_smOk_append]
    exact ⟨o1, ok, o2⟩
  · rw [hsm]
    refine ⟨c1, ?_, c5', c6', ?_, c11, c12, c13, c14, c15⟩
    · rw [co 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hst]
      simp [Function.update_apply, a2]
    · rw [co 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), hst]
      simp
  · rw [hsm]; exact cμ
  · rw [hsm, cr, br]
  · rw [ktPowA, kt_smCost_append]
    have e1 : smCost ktPowE ktPowA1 (m3init [b,r,fr] mem live) ≤ 100 := by
      simp [smCost, ktPowA1, Sm.cost, Expr.cost]
    have h3 : smCost ktPowE ktPowA2 s2 ≤ 100 := by
      simp [smCost, ktPowA2, Sm.cost, Expr.cost]
    have h4 : Sm.cost ktPowE (.call pc [v 6, v 7] 8) s1 = 12*Nat.clog 4 (s*p)+24 := by
      simp [Sm.cost, Expr.cost, slEv, a6, a7, ktPowE]; omega
    have e2 : smCost ktPowE (.call pc [v 6, v 7] 8 :: ktPowA2) s1 ≤ 12*Nat.clog 4 (s*p)+200 := by
      show Sm.cost ktPowE _ s1 + smCost ktPowE ktPowA2 (Sm.step ktPowE _ s1) ≤ _
      rw [h4]; change _ + smCost ktPowE ktPowA2 s2 ≤ _; omega
    exact le_trans (Nat.add_le_add e1 e2) (by omega)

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
# H2 / Q3, bank `tabs`, `pow`: segment 1 (loads, `clog₄`, the count loop, the derived sizes)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_ceil_lt (n s i : ℕ) (hs : 1 ≤ s) : i*s+0 < n ↔ i < (n+s-1)/s := by
  have : i < (n+s-1)/s ↔ (i+1)*s ≤ n+s-1 := by
    rw [Nat.lt_iff_add_one_le]; exact Nat.le_div_iff_mul_le (by omega)
  rw [this, Nat.add_mul, Nat.one_mul]; omega

theorem kt_cut_lt (A i : ℕ) : i*100000000000000000+100000000000000000 < A+1 ↔
    i < A/100000000000000000 := by
  have : i < A/100000000000000000 ↔ (i+1)*100000000000000000 ≤ A := by
    rw [Nat.lt_iff_add_one_le]; exact Nat.le_div_iff_mul_le (by omega)
  rw [this, Nat.add_mul, Nat.one_mul]; omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_cnt_ok {B : ℕ} (E : SmEnv) (s0 : SlSt) (a b c Z N : ℕ) (h12 : s0.ρ 12 = b)
    (h13 : s0.ρ 13 = a) (h14 : s0.ρ 14 = c) (hZ : ∀ i, i*a+b < c ↔ i < Z)
    (hjb : ∀ j < N, j*a ≤ B ∧ j*a+b ≤ B) (hcnt : s0.ρ 15 + Z ≤ B) (hB1 : 1 ≤ B) :
    ∀ j < N, smOk E lim P d B ktCntBody (smIter E ktCntBody 9 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -⟩ := kt_cnt_iter E s0 a b c Z h12 h13 h14 hZ j
  generalize smIter E ktCntBody 9 s0 j = s at *
  have e12 : s.ρ 12 = b := by rw [g0 12 (by norm_num) (by norm_num), h12]
  have e13 : s.ρ 13 = a := by rw [g0 13 (by norm_num) (by norm_num), h13]
  have e14 : s.ρ 14 = c := by rw [g0 14 (by norm_num) (by norm_num), h14]
  obtain ⟨hj1, hj2⟩ := hjb j hj
  have hm : min j Z ≤ Z := min_le_right _ _
  simp +decide only [smOk, ktCntBody, Sm.ok, Cn.ok, Cn.b, slEv, slRok, g1, g2, e12, e13, e14,
    add_assoc, Nat.add_zero]
  refine ⟨⟨⟨⟨⟨trivial, trivial, hj1⟩, trivial, hj2⟩, trivial⟩, fun hc => ?_⟩, trivial⟩
  have hjz : j < Z := (hZ j).mp (by simpa [e12, e13, e14] using hc)
  have : min j Z = j := by omega
  refine ⟨trivial, hB1, ?_⟩
  omega

theorem kt_seg1 {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live r0 : Set ℤ}
    (hS : Std lim) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth) (hr0 : live ⊆ r0)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hB4 : 4^Nat.clog 4 (s*p) ≤ lim.space) (hB1 : 4 ≤ lim.space)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hnn : n*n ≤ lim.space) (hlen : (n+s-1)/s*(n*n) ≤ lim.space)
    (hreq : (n+s-1)/s*(n*n)*(sites+1) ≤ lim.space) (hL : Nat.clog 4 (s*p)*20+3 ≤ lim.space)
    (hsit : sites+1 ≤ lim.space) (hc23 : 23 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt (ktPowA pc) ;; (Stmt.for 9 (v 5) (smStmt ktCntBody) ;;
        smStmt ktPowB1)) (m3init [b,r,fr] mem live).σ r0
      (12*Nat.clog 4 (s*p)+108*n+700) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = mem ∧ live ⊆ sF.r ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧ sF.ρ 8 = Nat.clog 4 (s*p) ∧
      sF.ρ 19 = (n+s-1)/s*(n*n)*(sites+1) ∧ sF.ρ 21 = Nat.clog 4 (s*p)*20+3 ∧ sF.ρ 22 = fr ∧
      sF.ρ 23 = 1 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨o1, ⟨a1, a2, a5, a6, a8, a11, a12, a13, a14, a15⟩, aμ, ar, ac⟩ := kt_powA (lim := lim)
    (P := P) (d := d) (pc := pc) (b := b) (B := lim.space) hpc hd hB hr hr₁ hc hds le_rfl hB4 hB1
    m1 f1 c0 c5 c6 m2 e0 l1 lf1 lc0 lc5 lc6 l2 le0
  set s0 := m3init [b,r,fr] mem live with hs0
  set sA := smRun ktPowE (ktPowA pc) s0 with hsA
  have hJn : (n+s-1)/s ≤ n := by
    refine Nat.div_le_of_le_mul ?_
    have e : s*n = s*(n-1)+s := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hsn; omega
      · rw [← Nat.mul_succ]; congr 1; omega
    have f : n-1 ≤ s*(n-1) := Nat.le_mul_of_pos_left _ hs1
    omega
  have hZ := kt_ceil_lt n s
  have hit := kt_cnt_iter ktPowE sA s 0 n ((n+s-1)/s) a12 a13 a14 (hZ · hs1)
  have hnB : n ≤ lim.space := by
    rcases Nat.eq_zero_or_pos n with h | h
    · omega
    · exact le_trans (Nat.le_mul_of_pos_right _ h) hnn
  have hjb : ∀ j < n, j*s ≤ lim.space ∧ j*s+0 ≤ lim.space := fun j hj =>
    ⟨le_trans (Nat.mul_le_mul hj.le hsn) hnn, by simpa using le_trans (Nat.mul_le_mul hj.le hsn) hnn⟩
  have hok := kt_cnt_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE sA s 0 n
    ((n+s-1)/s) n a12 a13 a14 (hZ · hs1) hjb (by rw [a15]; omega) (by omega)
  have hbody : ∀ a ∈ ktCntBody, a.dest ≠ some 9 := by simp [ktCntBody, Sm.dest]
  have hhi : ∀ j ≤ n, slRok (smIter ktPowE ktCntBody 9 sA j).ρ lim.space (v 5) ∧
      slEv (smIter ktPowE ktCntBody 9 sA j).ρ (v 5) = n := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 5 (by norm_num) (by norm_num), a5]⟩
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit n
  set sN := smIter ktPowE ktCntBody 9 sA n with hsN
  have hpost : smOk ktPowE lim P d lim.space ktPowB1 sN := by
    have n5 : sN.ρ 5 = n := by rw [g0 5 (by norm_num) (by norm_num), a5]
    have n8 : sN.ρ 8 = Nat.clog 4 (s*p) := by rw [g0 8 (by norm_num) (by norm_num), a8]
    have n11 : sN.ρ 11 = sites := by rw [g0 11 (by norm_num) (by norm_num), a11]
    have n15 : sN.ρ 15 = (n+s-1)/s := by rw [g2, a15]; simp [min_eq_right hJn]
    generalize sN = st at *
    simp +decide only [smOk, ktPowB1, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n5, n8,
      n11, n15, ite_true, ite_false, add_assoc]
    have c1 : 1 ≤ lim.space := le_trans (by norm_num) hc23
    have c20 : 20 ≤ lim.space := le_trans (by norm_num) hc23
    have c3 : 3 ≤ lim.space := le_trans (by norm_num) hc23
    have hM : Nat.clog 4 (s*p)*20 ≤ lim.space := le_trans (Nat.le_add_right _ _) hL
    exact ⟨⟨trivial, trivial, hnn⟩, ⟨trivial, trivial, hlen⟩, ⟨trivial, c1, hsit⟩,
      ⟨trivial, trivial, hreq⟩, ⟨trivial, c20, hM⟩, ⟨trivial, c3, hL⟩, trivial, c1, trivial⟩
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB (ktPowA pc)
    ktPowB1 ktCntBody 9 (v 5) n s0 r0 (by rw [hs0]; exact hr0) o1 hbody hhi hok hpost
    (le_trans (by exact_mod_cast hnB) hB)
  have n5 : sN.ρ 5 = n := by rw [g0 5 (by norm_num) (by norm_num), a5]
  have n8 : sN.ρ 8 = Nat.clog 4 (s*p) := by rw [g0 8 (by norm_num) (by norm_num), a8]
  have n11 : sN.ρ 11 = sites := by rw [g0 11 (by norm_num) (by norm_num), a11]
  have n15 : sN.ρ 15 = (n+s-1)/s := by rw [g2, a15]; simp [min_eq_right hJn]
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), a1]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), a2]
  have hcb : ∀ st, smCost ktPowE ktCntBody st ≤ 100 := by
    intro st; simp [smCost, ktCntBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowB1 sN ≤ 200 := by
    simp [smCost, ktPowB1, Sm.cost, Expr.cost]
  refine ⟨smRun ktPowE ktPowB1 sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range n, ((v 5).cost + smCost ktPowE ktCntBody
        (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j) + 7) ≤ n*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range n) (fun j => (v 5).cost + smCost ktPowE
        ktCntBody (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktCntBody 9 (smRun ktPowE (ktPowA pc) s0) j)
          simp [Expr.cost]; omega)
      simpa using this
    refine le_trans (Nat.add_le_add ac (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ktPowB1, Sm.step, slEv, Function.update_apply]; rw [gμ, aμ]
  · simp only [smRun, ktPowB1, Sm.step, slEv, Function.update_apply]; rw [gr, ar]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n1]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n2]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n5, n11, n15, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowB1, Sm.step, slEv, Function.update_apply, n2]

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
# H2 / Q3, bank `tabs`, `pow`: segment 2 (the powers of two, the cutoff arguments)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pow_ok {B : ℕ} (E : SmEnv) (s0 : SlSt) (fr L : ℕ) (h22 : s0.ρ 22 = fr)
    (h23 : s0.ρ 23 = 1) (hsp : fr+L ≤ lim.space) (hBs : lim.space ≤ B) (hpw : 2^L ≤ B)
    (hB2 : 2 ≤ B) :
    ∀ j < L, smOk E lim P d B ktPowBody (smIter E ktPowBody 9 s0 j) := by
  intro j hj
  obtain ⟨g0, g1, g2, -, -, -⟩ := kt_pow_iter E s0 fr h22 h23 j
  generalize smIter E ktPowBody 9 s0 j = s at *
  have e22 : s.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), h22]
  have hp : 2^(j+1) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) hj
  simp +decide only [smOk, ktPowBody, Sm.ok, slEv, slRok, Sm.step, g1, g2, e22, Function.update_apply,
    add_assoc]
  refine ⟨⟨⟨trivial, trivial, by omega⟩, trivial, by omega⟩, ⟨trivial, hB2, ?_⟩, trivial⟩
  calc 2^j*2 = 2^(j+1) := by ring
    _ ≤ 2^L := hp
    _ ≤ B := hpw

theorem kt_seg2 {r fr M R L : ℕ} {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (hr0 : s.r ⊆ r0)
    (e1 : s.ρ 1 = r) (e2 : s.ρ 2 = fr) (e8 : s.ρ 8 = M) (e19 : s.ρ 19 = R) (e21 : s.ρ 21 = L)
    (e22 : s.ρ 22 = fr) (e23 : s.ρ 23 = 1) (hsp : fr+L ≤ lim.space) (hpw : 2^L ≤ lim.space)
    (hc : 100000000000000000 ≤ lim.space) (hA : M*16049728942921248+1 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 9 (v 21) (smStmt ktPowBody) ;;
        smStmt ktPowC1)) s.σ r0 (108*L+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.μ = ktPowMem s.μ fr L ∧ s.r ⊆ sF.r ∧ m3cells fr L ⊆ sF.r ∧ sF.ρ 1 = r ∧ sF.ρ 2 = fr ∧
      sF.ρ 8 = M ∧ sF.ρ 19 = R ∧ sF.ρ 21 = L ∧ sF.ρ 22 = fr ∧ sF.ρ 12 = 100000000000000000 ∧
      sF.ρ 13 = 100000000000000000 ∧ sF.ρ 14 = M*16049728942921248+1 ∧ sF.ρ 15 = 0 := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hw := hS.const_le
  have hit := kt_pow_iter ktPowE s fr e22 e23
  have hLB : L ≤ lim.space := by
    have : L < 2^L := Nat.lt_two_pow_self
    omega
  have hok := kt_pow_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE s fr L e22 e23 hsp
    le_rfl hpw (by have := Nat.one_le_two_pow (n := L); omega)
  have hbody : ∀ a ∈ ktPowBody, a.dest ≠ some 9 := by simp [ktPowBody, Sm.dest]
  have hhi : ∀ j ≤ L, slRok (smIter ktPowE ktPowBody 9 s j).ρ lim.space (v 21) ∧
      slEv (smIter ktPowE ktPowBody 9 s j).ρ (v 21) = L := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 21 (by norm_num) (by norm_num), e21]⟩
  obtain ⟨g0, g1, g2, gμ, gr, gc⟩ := hit L
  set sN := smIter ktPowE ktPowBody 9 s L with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), e1]
  have n2 : sN.ρ 2 = fr := by rw [g0 2 (by norm_num) (by norm_num), e2]
  have n8 : sN.ρ 8 = M := by rw [g0 8 (by norm_num) (by norm_num), e8]
  have n19 : sN.ρ 19 = R := by rw [g0 19 (by norm_num) (by norm_num), e19]
  have n21 : sN.ρ 21 = L := by rw [g0 21 (by norm_num) (by norm_num), e21]
  have n22 : sN.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), e22]
  have hpost : smOk ktPowE lim P d lim.space ktPowC1 sN := by
    generalize sN = st at *
    simp +decide only [smOk, ktPowC1, Sm.ok, Sm.step, slEv, slRok, Function.update_apply, n8,
      ite_true, ite_false, add_assoc]
    have c1 : 1 ≤ lim.space := le_trans (by norm_num) hc
    have c2 : 16049728942921248 ≤ lim.space := le_trans (by norm_num) hc
    have c0 : 0 ≤ lim.space := Nat.zero_le _
    exact ⟨⟨trivial, c2, le_trans (Nat.le_add_right _ _) hA⟩, ⟨trivial, c1, hA⟩, hc, hc, c0, trivial⟩
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB [] ktPowC1
    ktPowBody 9 (v 21) L s r0 hr0 trivial hbody hhi hok hpost (le_trans (by exact_mod_cast hLB) hB)
  have hcb : ∀ st, smCost ktPowE ktPowBody st ≤ 100 := by
    intro st; simp [smCost, ktPowBody, Sm.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowC1 sN ≤ 200 := by
    simp [smCost, ktPowC1, Sm.cost, Expr.cost]
  refine ⟨smRun ktPowE ktPowC1 sN, key.mono ?_ (fun σ r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · have h1 : ∑ j ∈ Finset.range L, ((v 21).cost + smCost ktPowE ktPowBody
        (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j) + 7) ≤ L*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range L) (fun j => (v 21).cost + smCost ktPowE
        ktPowBody (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktPowBody 9 (smRun ktPowE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktPowE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · simp only [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]; exact gμ
  · exact gr
  · exact gc
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n1]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n2]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n19]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n21]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n22]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply, n8]
  · simp [smRun, ktPowC1, Sm.step, slEv, Function.update_apply]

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
# H2 / Q3, bank `tabs`, `pow`: segment 3 (the cutoff count and the record)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The record `[fr+L+6, r, fr, M, cut, R]` at `fr+L`. -/
theorem kt_pwpost {B fr L r M Z R : ℕ} (sB : SlSt) (hsp : fr+L+6 ≤ lim.space)
    (hBs : lim.space ≤ B) (hZ : Z+1 ≤ B)
    (e1 : sB.ρ 1 = r) (e8 : sB.ρ 8 = M) (e15 : sB.ρ 15 = Z) (e19 : sB.ρ 19 = R)
    (e21 : sB.ρ 21 = L) (e22 : sB.ρ 22 = fr) :
    smOk ktPowE lim P d B ktPowPost sB ∧ (smRun ktPowE ktPowPost sB).ρ 0 = fr+L ∧
    (∀ z, (z < fr+L ∨ fr+L+6 ≤ z) → (smRun ktPowE ktPowPost sB).μ z = sB.μ z) ∧
    Seg (smRun ktPowE ktPowPost sB).μ (fr+L)
      [((fr+L+6 : ℕ) : ℤ), (r : ℤ), (fr : ℤ), (M : ℤ), ((Z+1 : ℕ) : ℤ), (R : ℤ)] ∧
    sB.r ⊆ (smRun ktPowE ktPowPost sB).r ∧
    (∀ i < 6, ((fr+L+i : ℕ) : ℤ) ∈ (smRun ktPowE ktPowPost sB).r) := by
  simp +decide only [smOk, smRun, ktPowPost, Sm.ok, Sm.step, slEv, slRok,
    Function.update_apply, e1, e8, e15, e19, e21, e22, ite_true, ite_false, add_assoc]
  refine ⟨?_, trivial, ?_, ?_, ?_, ?_⟩
  · and_intros <;> first | trivial | omega
  · intro z hz
    split_ifs <;> first | rfl | (exfalso; omega)
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;> simp only [Function.update_apply, List.getElem_cons_zero, List.getElem_cons_succ] <;> split_ifs <;> first | rfl | (exfalso; omega) | skip
  · intro z hz
    simp [hz]
  · intro i hi
    interval_cases i <;> simp

theorem kt_seg3 {r fr M R L : ℕ} {r0 : Set ℤ} (hS : Std lim) (s : SlSt) (hr0 : s.r ⊆ r0)
    (e1 : s.ρ 1 = r) (e8 : s.ρ 8 = M) (e19 : s.ρ 19 = R) (e21 : s.ρ 21 = L) (e22 : s.ρ 22 = fr)
    (e12 : s.ρ 12 = 100000000000000000) (e13 : s.ρ 13 = 100000000000000000)
    (e14 : s.ρ 14 = M*16049728942921248+1) (e15 : s.ρ 15 = 0) (hsp : fr+L+6 ≤ lim.space)
    (hMC : (M+1)*100000000000000000 ≤ lim.space) :
    ∃ sF : SlSt, IEnds lim P d (smStmt [] ;; (Stmt.for 9 (v 8) (smStmt ktCntBody) ;;
        smStmt ktPowPost)) s.σ r0 (108*M+300) (fun σ' r' => σ' = sF.σ ∧ sF.r ⊆ r') ∧
      sF.ρ 0 = fr+L ∧ (∀ z, (z < fr+L ∨ fr+L+6 ≤ z) → sF.μ z = s.μ z) ∧
      Seg sF.μ (fr+L) [((fr+L+6 : ℕ) : ℤ), (r : ℤ), (fr : ℤ), (M : ℤ),
        ((M*16049728942921248/100000000000000000+1 : ℕ) : ℤ), (R : ℤ)] ∧
      s.r ⊆ sF.r ∧ (∀ i < 6, ((fr+L+i : ℕ) : ℤ) ∈ sF.r) := by
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  have hZ := kt_cut_lt (M*16049728942921248)
  have hZM : M*16049728942921248/100000000000000000 ≤ M :=
    Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right M (by norm_num))
  have hMB : M ≤ lim.space := by omega
  have hit := kt_cnt_iter ktPowE s 100000000000000000 100000000000000000 (M*16049728942921248+1)
    (M*16049728942921248/100000000000000000) e12 e13 e14 hZ
  have hok := kt_cnt_ok (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE s 100000000000000000
    100000000000000000 (M*16049728942921248+1) (M*16049728942921248/100000000000000000) M
    e12 e13 e14 hZ (fun j hj => ⟨by nlinarith, by nlinarith⟩) (by rw [e15]; omega) (by omega)
  have hbody : ∀ a ∈ ktCntBody, a.dest ≠ some 9 := by simp [ktCntBody, Sm.dest]
  have hhi : ∀ j ≤ M, slRok (smIter ktPowE ktCntBody 9 s j).ρ lim.space (v 8) ∧
      slEv (smIter ktPowE ktCntBody 9 s j).ρ (v 8) = M := fun j hj =>
    ⟨by simp [slRok], by simp only [slEv]; rw [(hit j).1 8 (by norm_num) (by norm_num), e8]⟩
  obtain ⟨g0, g1, g2, gμ, gr⟩ := hit M
  set sN := smIter ktPowE ktCntBody 9 s M with hsN
  have n1 : sN.ρ 1 = r := by rw [g0 1 (by norm_num) (by norm_num), e1]
  have n8 : sN.ρ 8 = M := by rw [g0 8 (by norm_num) (by norm_num), e8]
  have n19 : sN.ρ 19 = R := by rw [g0 19 (by norm_num) (by norm_num), e19]
  have n21 : sN.ρ 21 = L := by rw [g0 21 (by norm_num) (by norm_num), e21]
  have n22 : sN.ρ 22 = fr := by rw [g0 22 (by norm_num) (by norm_num), e22]
  have n15 : sN.ρ 15 = M*16049728942921248/100000000000000000 := by
    rw [g2, e15]; simp [min_eq_right hZM]
  obtain ⟨p1, p0, pμ, pSeg, pr, pc⟩ := kt_pwpost (lim := lim) (P := P) (d := d) (B := lim.space) sN
    hsp le_rfl (by omega) n1 n8 n15 n19 n21 n22
  have hcb : ∀ st, smCost ktPowE ktCntBody st ≤ 100 := by
    intro st; simp [smCost, ktCntBody, Sm.cost, Cn.cost, Expr.cost]
  have hpc2 : smCost ktPowE ktPowPost sN ≤ 200 := by
    simp [smCost, ktPowPost, Sm.cost, Expr.cost]
  have key := smProc3_iends (lim := lim) (P := P) (d := d) (B := lim.space) ktPowE hB [] ktPowPost
    ktCntBody 9 (v 8) M s r0 hr0 trivial hbody hhi hok p1 (le_trans (by exact_mod_cast hMB) hB)
  refine ⟨smRun ktPowE ktPowPost sN, key.mono ?_ (fun σ r h => h), p0, ?_, pSeg, ?_, pc⟩
  · have h1 : ∑ j ∈ Finset.range M, ((v 8).cost + smCost ktPowE ktCntBody
        (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j) + 7) ≤ M*108 := by
      have := Finset.sum_le_card_nsmul (Finset.range M) (fun j => (v 8).cost + smCost ktPowE
        ktCntBody (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j) + 7) 108 (fun j _ => by
          have := hcb (smIter ktPowE ktCntBody 9 (smRun ktPowE [] s) j)
          simp [Expr.cost]; omega)
      simpa using this
    have h0 : smCost ktPowE [] s = 0 := rfl
    refine le_trans (Nat.add_le_add (le_of_eq h0) (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add h1 le_rfl) le_rfl) hpc2)) ?_
    simp only [Expr.cost]
    omega
  · intro z hz
    rw [pμ z hz, gμ]
  · exact (gr.symm ▸ Set.Subset.refl _ : s.r ⊆ sN.r).trans pr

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
# H2 / Q3, bank `tabs`, `pow`: the run of the whole body
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem kt_pow_run {pc b r fr r₁ ctx dsc n s p sites : ℕ} {mem : ℕ → ℤ} {live : Set ℤ}
    (hS : Std lim) (hpc : P[pc]? = some pcClog4Body) (hd : d < lim.depth)
    (hr : r+3 < lim.space) (hr₁ : r₁+1 < lim.space) (hc : ctx+6 < lim.space)
    (hds : dsc < lim.space) (hB4 : 4^Nat.clog 4 (s*p) ≤ lim.space) (hB1 : 4 ≤ lim.space)
    (m1 : mem (r+1) = r₁) (f1 : mem (r₁+1) = ctx) (c0 : mem ctx = n) (c5 : mem (ctx+5) = s)
    (c6 : mem (ctx+6) = p) (m2 : mem (r+2) = dsc) (e0 : mem dsc = sites)
    (l1 : ((r+1 : ℕ) : ℤ) ∈ live) (lf1 : ((r₁+1 : ℕ) : ℤ) ∈ live)
    (lc0 : ((ctx : ℕ) : ℤ) ∈ live) (lc5 : ((ctx+5 : ℕ) : ℤ) ∈ live)
    (lc6 : ((ctx+6 : ℕ) : ℤ) ∈ live) (l2 : ((r+2 : ℕ) : ℤ) ∈ live)
    (le0 : ((dsc : ℕ) : ℤ) ∈ live) (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (hnn : n*n ≤ lim.space) (hlen : (n+s-1)/s*(n*n) ≤ lim.space)
    (hreq : (n+s-1)/s*(n*n)*(sites+1) ≤ lim.space) (hL : Nat.clog 4 (s*p)*20+3 ≤ lim.space)
    (hsit : sites+1 ≤ lim.space) (hc23 : 23 ≤ lim.space)
    (hsp : fr+(Nat.clog 4 (s*p)*20+3)+6 ≤ lim.space)
    (hpw : 2^(Nat.clog 4 (s*p)*20+3) ≤ lim.space)
    (hcc : 100000000000000000 ≤ lim.space)
    (hA : Nat.clog 4 (s*p)*16049728942921248+1 ≤ lim.space)
    (hMC : (Nat.clog 4 (s*p)+1)*100000000000000000 ≤ lim.space) :
    IEnds lim P d (h2q3ktPowBody pc) ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ live
      (12*Nat.clog 4 (s*p)+108*n+108*(Nat.clog 4 (s*p)*20+3)+108*Nat.clog 4 (s*p)+1300)
      fun σ' r' => ∃ sF : SlSt, σ' = sF.σ ∧ sF.r ⊆ r' ∧
        sF.ρ 0 = fr+(Nat.clog 4 (s*p)*20+3) ∧ live ⊆ sF.r ∧
        (∀ z, (z < fr ∨ fr+(Nat.clog 4 (s*p)*20+3)+6 ≤ z) → sF.μ z = mem z) ∧
        (∀ i < 6, ((fr+(Nat.clog 4 (s*p)*20+3)+i : ℕ) : ℤ) ∈ sF.r) ∧
        (∀ i < Nat.clog 4 (s*p)*20+3, ((fr+i : ℕ) : ℤ) ∈ sF.r) ∧
        Seg sF.μ (fr+(Nat.clog 4 (s*p)*20+3)) [((fr+(Nat.clog 4 (s*p)*20+3)+6 : ℕ) : ℤ), (r : ℤ),
          (fr : ℤ), (Nat.clog 4 (s*p) : ℤ),
          ((Nat.clog 4 (s*p)*16049728942921248/100000000000000000+1 : ℕ) : ℤ),
          (((n+s-1)/s*(n*n)*(sites+1) : ℕ) : ℤ)] ∧
        Seg sF.μ fr (powList 2 (Nat.clog 4 (s*p)*20+3)) := by
  have e : (m3init [b,r,fr] mem live).σ = ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ := by
    rw [m3init_σ]; rfl
  rw [← e]
  have hB : (lim.space : ℤ) ≤ lim.word := hS.space_le
  obtain ⟨sF1, I1, μ1, l1', e1, e2, e8, e19, e21, e22, e23⟩ := kt_seg1 (lim := lim) (P := P) (d := d)
    (pc := pc) (b := b) (r0 := live) hS hpc hd (Set.Subset.refl _) hr hr₁ hc hds hB4 hB1 m1 f1 c0
    c5 c6 m2 e0 l1 lf1 lc0 lc5 lc6 l2 le0 hs1 hsn hnn hlen hreq hL hsit hc23
  unfold h2q3ktPowBody
  refine IEnds.seq (12*Nat.clog 4 (s*p)+108*n+700) I1 ?_ (by omega)
  rintro σ1 r1 ⟨rfl, hr1⟩
  obtain ⟨sF2, I2, μ2, s2a, s2b, f1', f2, f8, f19, f21, f22, f12, f13, f14, f15⟩ :=
    kt_seg2 (lim := lim) (P := P) (d := d) (r0 := r1) hS sF1 hr1 e1 e2 e8 e19 e21 e22 e23
      (by omega) hpw hcc hA
  refine IEnds.seq (108*(Nat.clog 4 (s*p)*20+3)+300) I2 ?_ (by omega)
  rintro σ2 r2 ⟨rfl, hr2⟩
  obtain ⟨sF3, I3, p0, pμ, pSeg, pr, pc'⟩ := kt_seg3 (lim := lim) (P := P) (d := d) (r0 := r2) hS
    sF2 hr2 f1' f8 f19 f21 f22 f12 f13 f14 f15 hsp hMC
  refine (I3.mono (by omega) ?_)
  rintro σ3 r3 ⟨rfl, hr3⟩
  refine ⟨sF3, rfl, hr3, p0, ?_, ?_, fun i hi => pc' i hi, fun i hi => ?_, ?_, ?_⟩
  · exact l1'.trans (s2a.trans pr)
  · intro z hz
    rw [pμ z (by omega), μ2]
    simp only [ktPowMem]
    rw [if_neg (by omega), μ1]
  · have := s2b (by simp only [m3cells, Set.mem_ofPred_eq]; push_cast; omega : ((fr+i : ℕ) : ℤ) ∈ m3cells fr (Nat.clog 4 (s*p)*20+3))
    exact pr this
  · exact pSeg
  · intro i hi
    rw [length_powList] at hi
    rw [pμ (fr+i) (by omega), μ2, getElem_powList]
    simp only [ktPowMem]
    rw [if_pos ⟨by omega, by omega⟩]
    congr 2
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
# H2 / Q3, bank `tabs`, `pow`: the size facts (everything is below `polyBound 5000 5000`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_pb_ge (x : OracleInst) [NeZero x.p] :
    10^18*(x.n+1)^3 ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) := by
  have e : foldedScratchOracleTask.pars x = [x.n, x.U, x.s, x.p] := rfl
  rw [e]
  unfold polyBound
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  have h1 : x.n+1 ≤ (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h2 : (x.n+1)^3 ≤ ((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^5000 :=
    calc (x.n+1)^3 ≤ (x.n+1)^5000 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ _ := Nat.pow_le_pow_left h1 _
  have h3 : 10^18 ≤ 2^5000 := by norm_num
  calc 10^18*(x.n+1)^3 ≤ 2^5000*(x.n+1)^3 := Nat.mul_le_mul_right _ h3
    _ ≤ _ := Nat.mul_le_mul_left _ h2

theorem kt_clog_pow (s p : ℕ) (hs : 1 ≤ s) (hp : 1 ≤ p) :
    4^(Nat.clog 4 (s*p)) ≤ 4*(s*p) ∧ Nat.clog 4 (s*p) ≤ s*p := by
  have hsp : 1 ≤ s*p := Nat.mul_pos hs hp
  refine ⟨?_, Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num)).le⟩
  by_cases h : s*p ≤ 1
  · rw [Nat.clog_of_right_le_one h]; omega
  · have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) (show 1 < s*p by omega)
    have h2 : 0 < Nat.clog 4 (s*p) := Nat.clog_pos (by norm_num) (by omega)
    have : 4^(Nat.clog 4 (s*p)) = 4*4^(Nat.clog 4 (s*p)).pred := by
      rw [← pow_succ']; congr 1; exact (Nat.succ_pred_eq_of_pos h2).symm
    omega

theorem kt_W_le (x : OracleInst) [NeZero x.p] :
    h2Q3KW x ≤ polyBound 5000 5000 (foldedScratchOracleTask.pars x) :=
  (h2Q3_polyBound_n_le _ _ x).trans (polyBound_mono (by norm_num [h2Q3ValK]) (by norm_num [h2Q3ValK]) _)

theorem kt_pow_nums (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) (hpn : x.p ≤ x.n)
    (hsp4 : (x.s*x.p)^4 ≤ x.n) {sp : ℕ}
    (hsp : polyBound 5000 5000 (foldedScratchOracleTask.pars x) ≤ sp) :
    x.s ≤ x.n ∧ x.n*x.n ≤ sp ∧ (x.n+x.s-1)/x.s*(x.n*x.n) ≤ sp ∧
    (x.n+x.s-1)/x.s*(x.n*x.n)*(h2QSites x hp+1) ≤ sp ∧
    Nat.clog 4 (x.s*x.p)*20+9 ≤ sp ∧ h2QSites x hp+1 ≤ sp ∧ 23 ≤ sp ∧
    2^(Nat.clog 4 (x.s*x.p)*20+3) ≤ sp ∧ 100000000000000000 ≤ sp ∧
    Nat.clog 4 (x.s*x.p)*16049728942921248+1 ≤ sp ∧
    (Nat.clog 4 (x.s*x.p)+1)*100000000000000000 ≤ sp ∧ 4^Nat.clog 4 (x.s*x.p) ≤ sp ∧ 4 ≤ sp := by
  have hsp1 : 1 ≤ x.s*x.p := Nat.mul_pos hs1 (by omega)
  have hspn : x.s*x.p ≤ x.n := le_trans (Nat.le_self_pow (by norm_num) _) hsp4
  obtain ⟨hc1, hc2⟩ := kt_clog_pow x.s x.p hs1 (by omega)
  have hMn : Nat.clog 4 (x.s*x.p) ≤ x.n := hc2.trans hspn
  have hsn : x.s ≤ x.n := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hspn
  have hbig := kt_pb_ge x
  set pb := polyBound 5000 5000 (foldedScratchOracleTask.pars x) with hpb
  set n := x.n with hn
  have hn3 : n*n ≤ (n+1)^3 := by nlinarith [Nat.zero_le n]
  have hn3' : (n+1) ≤ (n+1)^3 := by nlinarith [Nat.zero_le n]
  have hbig2 : 10^18*(n+1) ≤ pb := le_trans (Nat.mul_le_mul_left _ hn3') hbig
  have hbig3 : n*n ≤ pb :=
    le_trans hn3 (le_trans (Nat.le_mul_of_pos_left _ (by norm_num)) hbig)
  have hreq := h2q3kt_reqs_le x hp
  have hreq' : h2QReqs x hp ≤ sp := hreq.trans hsp
  have hlenpos : 0 < x.len :=
    Nat.mul_pos (Nat.div_pos (by omega) hs1) (Nat.mul_pos hn0 hn0)
  have hlen : (n+x.s-1)/x.s*(n*n) ≤ h2QReqs x hp := by
    show x.len ≤ x.len*runs x hp
    exact Nat.le_mul_of_pos_right _ (by simp [runs])
  have hrun : h2QSites x hp+1 ≤ runs x hp := by simp [runs, h2QSites]; omega
  have hW := h2q3km_pow_le_W x hp hpn hsp4 10 3 (by norm_num) (by norm_num)
  have hW2 := (kt_W_le x).trans hsp
  have hM2 : Nat.clog 4 (x.s*x.p)*20 ≤ 10*h2QSites x hp := by
    have : Nat.clog 4 (x.s*x.p) = mid x hp := rfl
    rw [this]; simp only [h2QSites]; omega
  have h4 : 4^Nat.clog 4 (x.s*x.p) ≤ 4*x.n := hc1.trans (Nat.mul_le_mul_left 4 hspn)
  have hbs : 10^18*(n+1) ≤ sp := hbig2.trans hsp
  refine ⟨hsn, hbig3.trans hsp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hlen.trans hreq'
  · have : (n+x.s-1)/x.s*(n*n)*(h2QSites x hp+1) ≤ h2QReqs x hp := by
      show x.len*(h2QSites x hp+1) ≤ x.len*runs x hp
      exact Nat.mul_le_mul_left _ hrun
    exact this.trans hreq'
  · omega
  · have : runs x hp ≤ h2QReqs x hp := by
      show runs x hp ≤ x.len*runs x hp
      exact Nat.le_mul_of_pos_left _ hlenpos
    omega
  · omega
  · calc 2^(Nat.clog 4 (x.s*x.p)*20+3) ≤ 2^(10*h2QSites x hp+3) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := hW.trans hW2
  · omega
  · omega
  · omega
  · omega
  · omega

theorem kt_n_le_reqs (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn0 : 0 < x.n) (hs1 : 1 ≤ x.s) :
    x.n ≤ h2QReqs x hp := by
  have hlenpos : 0 < x.len := Nat.mul_pos (Nat.div_pos (by omega) hs1) (Nat.mul_pos hn0 hn0)
  have h1 : x.n ≤ x.len := by
    show x.n ≤ (x.n+x.s-1)/x.s*(x.n*x.n)
    have hJ : 1 ≤ (x.n+x.s-1)/x.s := Nat.div_pos (by omega) hs1
    calc x.n ≤ x.n*x.n := Nat.le_mul_of_pos_right _ hn0
      _ = 1*(x.n*x.n) := (Nat.one_mul _).symm
      _ ≤ _ := Nat.mul_le_mul_right _ hJ
  exact h1.trans (Nat.le_mul_of_pos_right _ (by simp [runs]))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank `tabs`, `pow`: the pass context cells `n, s, p`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem kt_ctx_cells {ps : PlanStage} {lim : Limits} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ} {mem : ℕ → ℤ}
    {live : Set ℤ} {ctx : ℕ} (h : H2QCtxOk ps lim x hp hn source plan b mem live ctx) :
    mem ctx = (x.n : ℤ) ∧ mem (ctx+5) = (x.s : ℤ) ∧ mem (ctx+6) = (x.p : ℤ) ∧
      ((ctx : ℕ) : ℤ) ∈ live ∧ ((ctx+5 : ℕ) : ℤ) ∈ live ∧ ((ctx+6 : ℕ) : ℤ) ∈ live := by
  obtain ⟨fr0, stop, hPI⟩ := h
  obtain ⟨⟨hIn,-,-,hFree⟩,-,hstop,hCtx,hCtxL,-⟩ := hPI
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  refine ⟨?_, ?_, ?_, by simpa using lc 0 (by norm_num), lc 5 (by norm_num), lc 6 (by norm_num)⟩
  · have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  · have := hCtx 5 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  · have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: sub-skeleton (formats and specifications)

`h2Q3K1a_top` is the driver
```
tabs(r₀, z, side, oc) ; loc(r₀, oc) ; key(r₀, z, side, oc) ; band(...) ; fill(...) ; M[oc] := oc+2
```
(locals `0 r₀, 1 z, 2 side, 3 oc`, results into local `4`).

| sub-part | ABI | spec | size |
|---|---|---|---|
| `tabs` | `[r₀, z, side, oc]` | `H2Q3K1aTpTabsSpec` | M |
| `key` | `[r₀, z, side, oc]` | `H2Q3K1aTpKeySpec` | L |

* `tabs`: `run = ρ-L` at `oc+1` (the request split `z = ρ + runs·q`, one division), the reader
  record `[tab, p4, p3]` at `oc+2`, and the place tables `powList 4 (L+1)` at `oc+8`,
  `powList 3 L` at `oc+8+(S+1)`. It writes only below `lc`.
* `key`: after `loc`, the band key `[slab, bandNo, b]` at `oc+5`: `q = z/runs`, `slab = q/n²`, the
  residue of the pair `q mod n²` read from `red`, the position `(res mod side + side·j)`, `width =
  4^k·Σ good table` (the sum of the good table of the locator record), `bandNo = idx/width`. It
  writes only `[oc+5, oc+8)`.

Both fit `c·h2Q3KY` (`Y = (count+1)(sites+1)^4+log₂ n+1`): the divisions cost `O(log n)`, the table
loops `O(sites)`, the good-table sum `2^L ≤ count`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The `tabs` record: `run` at `oc+1`, the reader record at `oc+2`, the place tables. -/
def H2Q3K1aTpTabsAt (mem : ℕ → ℤ) (live : Set ℤ) (L S cnt oc : ℕ) (run : ℤ) : Prop :=
  mem (oc+1) = run ∧ ((oc+1 : ℕ) : ℤ) ∈ live ∧
  Seg mem (oc+2) [((h2q3k1aTab oc S cnt : ℕ) : ℤ),((oc+8 : ℕ) : ℤ),((oc+8+(S+1) : ℕ) : ℤ)] ∧
  oracleLightDenseSpan live (oc+2 : ℕ) 3 ∧
  Seg mem (oc+8) (powList 4 (L+1)) ∧ oracleLightDenseSpan live (oc+8 : ℕ) (L+1) ∧
  Seg mem (oc+8+(S+1)) (powList 3 L) ∧ oracleLightDenseSpan live (oc+8+(S+1) : ℕ) L

/-- (K1a-t1) `tabs(r₀, z, side, oc)`. -/
def H2Q3K1aTpTabsSpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (a : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    IMeets lim P a d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => (∀ y, (y < oc ∨ h2q3k1aLc oc (h2QSites x hp) ≤ y) → μ' y = mem y) ∧
        live ⊆ r' ∧ |h2q3k1aRun z| ≤ lim.word ∧
        H2Q3K1aTpTabsAt μ' r' (mid x hp+outer x hp) (h2QSites x hp) o.D.count oc (h2q3k1aRun z))

/-- (K1a-t2) `key(r₀, z, side, oc)`: the band key at `oc+5`, given the locator record. -/
def H2Q3K1aTpKeySpec (Q : H2MDictReq) (ps : PlanStage) (c : ℕ) (a : ℕ) (P : Program) : Prop :=
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ) (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp))
    (right : Bool) (oc : ℕ),
    H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) →
    IMeets lim P a d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live
      (c*h2Q3KY o.D)
      (fun _ μ' r' => (∀ y, (y < oc+5 ∨ oc+8 ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1aKeyAt μ' r' oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b)

/-- The driver of `octx`. -/
def h2q3k1atpBody (A : H2Q3K1aAddr) (aT aK : ℕ) : Stmt :=
  .call aT [v 0, v 1, v 2, v 3] 4 ;;
  .call A.loc [v 0, v 3] 4 ;;
  .call aK [v 0, v 1, v 2, v 3] 4 ;;
  .call A.band [v 0, v 1, v 2, v 3] 4 ;;
  .call A.fill [v 0, v 1, v 2, v 3] 4 ;;
  .store (v 3) (v 3 +' k 2)

/-! ## Frames -/

theorem h2q3k1atp_mask_lt {n : ℕ} (Q : Finset (Fin n)) : h2q3k1aMask Q < 2^n := by
  unfold h2q3k1aMask
  calc ∑ i ∈ Q, 2^i.val ≤ ∑ i : Fin n, 2^i.val :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ i ∈ Finset.range n, 2^i := Fin.sum_univ_eq_sum_range (fun i => 2^i) n
    _ < 2^n := Nat.geomSum_lt (le_refl 2) (by simp)

/-- The locator record only reads `[lc, lc+(M+k)²+2^(M+k))`. -/
theorem h2q3k1atp_loc_frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {M k lc : ℕ}
    (h : H2Q3K1aLocAt mem live M k lc)
    (hSame : ∀ y, lc ≤ y → y < lc+((M+k)*(M+k)+2^(M+k)) → mem' y = mem y) (hLive : live ⊆ live') :
    H2Q3K1aLocAt mem' live' M k lc := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, fun i h0 hi => hLive (h4 i h0 hi)⟩
  · have hi := i.2; have hj := j.2
    have e : (i.val+1)*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ (by omega)
    rw [hSame _ (by omega) (by nlinarith [Nat.one_le_two_pow (n := M+k)]), h1 i j]
  · have hi := i.2; have hj := j.2
    have e : (M+i.val+1)*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ (by omega)
    rw [hSame _ (by omega) (by nlinarith [Nat.one_le_two_pow (n := M+k)]), h2 i j]
  · have := h2q3k1atp_mask_lt Q.1
    rw [hSame _ (by omega) (by omega), h3 Q]


/-- The tabs record only reads `[oc+1, oc+10+2·S+L)`. -/
theorem h2q3k1atp_tabs_frame {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {L S cnt oc : ℕ} {run : ℤ}
    (h : H2Q3K1aTpTabsAt mem live L S cnt oc run)
    (hSame : ∀ y, oc+1 ≤ y → y < oc+10+2*S+2*L → (y < oc+5 ∨ oc+8 ≤ y) → mem' y = mem y)
    (hLive : live ⊆ live')
    (hLS : L ≤ S) : H2Q3K1aTpTabsAt mem' live' L S cnt oc run := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨?_, hLive h2, h3.congr fun i hi => ?_, fun i h0 hi => hLive (h4 i h0 hi),
    h5.congr fun i hi => ?_, fun i h0 hi => hLive (h6 i h0 hi),
    h7.congr fun i hi => ?_, fun i h0 hi => hLive (h8 i h0 hi)⟩
  · rw [hSame _ (by omega) (by omega) (by omega), h1]
  · simp at hi; exact hSame _ (by omega) (by omega) (by omega)
  · simp [powList] at hi; exact hSame _ (by omega) (by omega) (by omega)
  · simp [powList] at hi; exact hSame _ (by omega) (by omega) (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the run of the driver
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The call of a procedure on the four locals (the result goes to local `4`). -/
theorem h2q3k1atp_call4 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop} {vals : List ℤ}
    (hv : [σ.loc 0, σ.loc 1, σ.loc 2, σ.loc 3] = vals)
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hd : d < lim.depth) (hT : 6+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc 4 ret, μ'⟩ r' (T-(6+T')) Q) :
    IEnds lim P d (.call p [v 0, v 1, v 2, v 3] 4 ;; s) σ r T Q := by
  refine IEnds.callThenP5 (args := [v 0, v 1, v 2, v 3]) hp ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
  · simpa [Expr.val] using hv
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg (by decide)
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    have := h ret μ' r' hR
    simpa [Expr.cost] using this

/-- The call of a procedure on `r₀` and `oc`. -/
theorem h2q3k1atp_call2 {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T p T' : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} {s : Stmt} {Q : State → Set ℤ → Prop} {vals : List ℤ}
    (hv : [σ.loc 0, σ.loc 3] = vals)
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R)
    (hd : d < lim.depth) (hT : 4+T' ≤ T)
    (h : ∀ ret μ' r', R ret μ' r' →
      IEnds lim P d s ⟨Function.update σ.loc 4 ret, μ'⟩ r' (T-(4+T')) Q) :
    IEnds lim P d (.call p [v 0, v 3] 4 ;; s) σ r T Q := by
  refine IEnds.callThenP5 (args := [v 0, v 3]) hp ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [Expr.Safe]
  · simpa [Expr.val] using hv
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact reads_reg (by decide)
  · simp [Expr.cost]; omega
  · intro ret μ' r' hR
    have := h ret μ' r' hR
    simpa [Expr.cost] using this

/-- The final store `M[oc] := oc+2`. -/
theorem h2q3k1atp_store {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T oc : ℕ}
    {Q : State → Set ℤ → Prop} (h3 : σ.loc 3 = oc) (hsp : oc < lim.space)
    (hw : ((oc+2 : ℕ) : ℤ) ≤ lim.word) (hw0 : 2 ≤ lim.word) (hT : 10 ≤ T)
    (h : Q ⟨σ.loc, Function.update σ.mem oc ((oc : ℤ)+2)⟩ (insert (oc : ℤ) r)) :
    IEnds lim P d (.store (v 3) (v 3 +' k 2)) σ r T Q := by
  refine IEnds.store ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide)) (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe]
  · simp [Expr.Safe, Expr.val, h3]
    refine ⟨hw0, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw; linarith
  · simp [Expr.val, h3, Limits.Addr]; omega
  · simpa [Expr.val, h3] using h

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the driver meets `H2Q3KOctxSpec`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3k1atp_time (ct ck cl cb cf cr Y Y' : ℕ) (hY : Y' ≤ Y) (h1 : 1 ≤ Y) :
    ∃ Tt Tk Tl Tb Tf : ℕ, Tt = ct*Y ∧ Tk = ck*Y ∧ Tl = cl*Y' ∧ Tb = cb*Y' ∧ Tf = cf*Y' ∧
      Tt+Tk+Tl+Tb+Tf+60 ≤ (ct+ck+cl+cb+cf+cr+100)*Y := by
  refine ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have e1 : cl*Y' ≤ cl*Y := Nat.mul_le_mul_left _ hY
  have e2 : cb*Y' ≤ cb*Y := Nat.mul_le_mul_left _ hY
  have e3 : cf*Y' ≤ cf*Y := Nat.mul_le_mul_left _ hY
  have e : (ct+ck+cl+cb+cf+cr+100)*Y = ct*Y+ck*Y+cl*Y+cb*Y+cf*Y+cr*Y+100*Y := by ring
  rw [e]
  omega

/-- The reader contract with more fuel. -/
theorem h2q3k1atp_operOK_mono {lim : Limits} {P : Program} {pOper L : ℕ} {right : Bool} {run : ℤ}
    {ctx top fuel fuel' : ℕ} {operand : WalshOperandWords L → ℤ} {μ₀ : ℕ → ℤ} {live₀ : Set ℤ}
    (h : H2Q3KOperOK lim P pOper L right run ctx top fuel operand μ₀ live₀) (hf : fuel ≤ fuel') :
    H2Q3KOperOK lim P pOper L right run ctx top fuel' operand μ₀ live₀ := by
  intro d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact (h d np op powers binLen fr u mem r h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14).mono hf
    (fun _ _ _ hh => hh)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the reader record meets the reader contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

/-- The reader record of `tabs`, `fill` and the final store, with the reader's fuel. -/
theorem h2q3k1atp_oper {lim : Limits} {P : Program} {pOper cr L S cnt oc top : ℕ} {right : Bool}
    {run : ℤ} {operand : WalshOperandWords L → ℤ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hR : H2Q3K1aReaderSpec cr pOper P) (hStd : Std lim) (hS : S = 2*L)
    (hWk : h2q3k1aWk oc S cnt ≤ top) (htop : top ≤ lim.space) (hc : 12^L ≤ cnt)
    (h12 : ((12^L : ℕ) : ℤ) ≤ lim.word)
    (hT : H2Q3K1aTpTabsAt μ r L S cnt oc run)
    (hden : oracleLightDenseSpan r (h2q3k1aTab oc S cnt : ℕ) (12^L))
    (hval : ∀ u, μ (h2q3k1aTab oc S cnt+h2q3k1aIdx u) = operand u) :
    H2Q3KOperOK lim P pOper L right run (oc+2) top (cr*(L+1)) operand μ r := by
  obtain ⟨-, -, hs3, hd3, hs4, hd4, hs5, hd5⟩ := hT
  have hU : 16*S+64 ≤ (S+8)^2 := by nlinarith
  have hLc : h2q3k1aLc oc S = oc+16*(S+8)^2 := rfl
  have hTb : h2q3k1aTb oc S cnt = h2q3k1aLc oc S+S*S+cnt := rfl
  have hTab : h2q3k1aTab oc S cnt = h2q3k1aTb oc S cnt+cnt := rfl
  have hWk' : h2q3k1aWk oc S cnt = h2q3k1aTab oc S cnt+cnt := rfl
  have hsw := hStd.space_le
  refine hR lim L right run (oc+2) top operand μ r hStd h12
    (le_trans (by exact_mod_cast htop) hsw) ⟨h2q3k1aTab oc S cnt, oc+8, oc+8+(S+1), hs3, hd3, hs4, hd4,
    hs5, hd5, hval, hden, ?_, ?_, ?_, ?_⟩ <;> omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `top`: the driver theorem
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam H2q3s5

noncomputable section

theorem h2q3k1atp_octx (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (ct ck cl cb cf cr : ℕ) (A : H2Q3K1aAddr) (aT aK : ℕ) (P : Program)
    (hP : P[A.octx]? = some (h2q3k1atpBody A aT aK))
    (hT : H2Q3K1aTpTabsSpec Q ps ct aT P) (hK : H2Q3K1aTpKeySpec Q ps ck aK P)
    (hL : H2Q3K1aLocSpec Q ps cl A P) (hB : H2Q3K1aBandSpec Q ps cb A P)
    (hF : H2Q3K1aFillSpec Q ps cf A P) (hR : H2Q3K1aReaderSpec cr A.oper P)
    (A' : H2Q3KAddr) (h1 : A'.octx = A.octx) (h2 : A'.oper = A.oper) :
    H2Q3KOctxSpec Q ps (ct+ck+cl+cb+cf+cr+100) A' P := by
  intro lim d x _ hp hn source plan b hb mem live o z right oc hRec hStd hd hfr hws hW
  rw [h1, h2]
  have hsw := hStd.space_le
  have hW2 : (2 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hRec
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hY : (o.D.count+1)*(h2QSites x hp+1)^4 ≤ h2Q3KY o.D := Nat.le_add_right _ _
  have hY1 : 1 ≤ h2Q3KY o.D := le_trans (Nat.mul_pos (by omega) (by positivity)) hY
  obtain ⟨Tt, Tk, Tl, Tb, Tf, eTt, eTk, eTl, eTb, eTf, hTot⟩ :=
    h2q3k1atp_time ct ck cl cb cf cr (h2Q3KY o.D) _ hY hY1
  have hpre : ∀ (dd : ℕ) (m : ℕ → ℤ) (l : Set ℤ), dd+20 ≤ lim.depth → (∀ y < oc, m y = mem y) →
      live ⊆ l → H2Q3K1aPre Q ps lim dd hn source plan b hb mem m live l o oc :=
    fun dd m l hdd hbl hl => ⟨hRec, hStd, hdd, hfr, hws, hW, hbl, hl⟩
  refine IMeets.of_body hP ?_
  unfold h2q3k1atpBody
  refine IEnds.mono (T := Tt+Tk+Tl+Tb+Tf+60) ?_ hTot (fun _ _ h => h)
  -- tabs
  have I1 := hT lim (d+1) hn source plan b hb mem mem live live o z right oc
    (hpre _ _ _ (by omega) (fun _ _ => rfl) (fun _ h => h))
  refine h2q3k1atp_call4 (by simp [frame]) I1 (by omega) (by omega) ?_
  intro ret1 μ1 r1 ⟨hf1, hl1, hrun, hTab1⟩
  -- loc
  have I2 := hL lim (d+1) hn source plan b hb mem μ1 live r1 o oc
    (hpre _ _ _ (by omega) (fun y hy => hf1 y (Or.inl hy)) hl1)
  refine h2q3k1atp_call2 (by simp [frame]) I2 (by omega) (by omega) ?_
  intro ret2 μ2 r2 ⟨hf2, hl2, hLoc2⟩
  -- the arithmetic of the layout
  obtain ⟨U, hU⟩ : ∃ U, U = (h2QSites x hp+8)^2 := ⟨_, rfl⟩
  have hU1 : 16*h2QSites x hp+64 ≤ U := by
    have e : (h2QSites x hp+8)^2 = h2QSites x hp*h2QSites x hp+16*h2QSites x hp+64 := by ring
    rw [hU, e]; omega
  have hU2 : h2QSites x hp*h2QSites x hp ≤ U := by
    have e : (h2QSites x hp+8)^2 = h2QSites x hp*h2QSites x hp+16*h2QSites x hp+64 := by ring
    rw [hU, e]; omega
  have hU3 : o.D.count ≤ o.D.count*U := Nat.le_mul_of_pos_right _ (by omega)
  have eLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*U := by rw [hU]; rfl
  have eTb : h2q3k1aTb oc (h2QSites x hp) o.D.count =
      h2q3k1aLc oc (h2QSites x hp)+h2QSites x hp*h2QSites x hp+o.D.count := rfl
  have eTab : h2q3k1aTab oc (h2QSites x hp) o.D.count =
      h2q3k1aTb oc (h2QSites x hp) o.D.count+o.D.count := rfl
  have eWk : h2q3k1aWk oc (h2QSites x hp) o.D.count =
      h2q3k1aTab oc (h2QSites x hp) o.D.count+o.D.count := rfl
  have eCW : h2Q3KColWs o.D = 64*((o.D.count+1)*U)+4096*U := by rw [hCW, hU]; ring
  have hCW1 : o.D.count*U+U = (o.D.count+1)*U := by ring
  have hLsz : (mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) ≤
      h2QSites x hp*h2QSites x hp+o.D.count := by
    have h2 : 2^(mid x hp+outer x hp) ≤ o.D.count :=
      le_trans (Nat.pow_le_pow_left (by norm_num) _) hcnt12
    have : (mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ h2QSites x hp*h2QSites x hp :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hLS : mid x hp+outer x hp ≤ h2QSites x hp := by omega
  -- key
  have I3 := hK lim (d+1) hn source plan b hb mem μ2 live r2 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans
      (hf1 y (Or.inl hy))) (hl1.trans hl2)) hLoc2
  refine h2q3k1atp_call4 (by simp [frame]) I3 (by omega) (by omega) ?_
  intro ret3 μ3 r3 ⟨hf3, hl3, hKey3⟩
  -- band
  have hLoc3 : H2Q3K1aLocAt μ3 r3 (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) :=
    h2q3k1atp_loc_frame hLoc2 (fun y h1 h2 => hf3 y (Or.inr (by omega))) hl3
  have I4 := hB hpc lim (d+1) hn source plan b hb mem μ3 live r3 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf3 y (Or.inl (by omega))).trans
      ((hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans (hf1 y (Or.inl hy))))
      (hl1.trans (hl2.trans hl3))) hLoc3 hKey3
  refine h2q3k1atp_call4 (by simp [frame]) I4 (by omega) (by omega) ?_
  intro ret4 μ4 r4 ⟨hf4, hl4, hBand4⟩
  -- fill
  have hLoc4 : H2Q3K1aLocAt μ4 r4 (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) :=
    h2q3k1atp_loc_frame hLoc3 (fun y h1 h2 => hf4 y (Or.inl (by omega)) (Or.inl (by omega)))
      hl4
  have hrun1 : μ1 (oc+1) = h2q3k1aRun z := hTab1.1
  have hrun4 : μ4 (oc+1) = h2q3k1aRun z := by
    rw [hf4 (oc+1) (Or.inl (by omega)) (Or.inl (by omega)), hf3 (oc+1) (Or.inl (by omega)),
      hf2 (oc+1) (Or.inl (by omega)) (Or.inl (by omega)), hrun1]
  have hlv4 : ((oc+1 : ℕ) : ℤ) ∈ r4 := hl4 (hl3 (hl2 hTab1.2.1))
  have I5 := hF hpc lim (d+1) hn source plan b hb mem μ4 live r4 o z right oc
    (hpre _ _ _ (by omega) (fun y hy => (hf4 y (Or.inl (by omega)) (Or.inl (by omega))).trans
      ((hf3 y (Or.inl (by omega))).trans
      ((hf2 y (Or.inl (by omega)) (Or.inl (by omega))).trans (hf1 y (Or.inl hy)))))
      (hl1.trans (hl2.trans (hl3.trans hl4)))) hLoc4 hBand4 hrun4 hlv4
  refine h2q3k1atp_call4 (by simp [frame]) I5 (by omega) (by omega) ?_
  intro ret5 μ5 r5 ⟨hf5, hl5, hden5, hval5⟩
  -- the frame chains
  have hch1 : ∀ y, oc+1 ≤ y → y < h2q3k1aLc oc (h2QSites x hp) → (y < oc+5 ∨ oc+8 ≤ y) →
      μ5 y = μ1 y := by
    intro y h1 h2 h3
    rw [hf5 y (Or.inl (by omega)) (Or.inl (by omega)), hf4 y (Or.inl (by omega)) (Or.inl (by omega)),
      hf3 y h3, hf2 y (Or.inl h2) (Or.inl (by omega))]
  have hch : ∀ y, (y < oc ∨ oc+h2Q3KColWs o.D ≤ y) → μ5 y = mem y := by
    intro y hy
    rcases hy with hy | hy
    · rw [hf5 y (Or.inl (by omega)) (Or.inl (by omega)), hf4 y (Or.inl (by omega)) (Or.inl (by omega)),
        hf3 y (Or.inl (by omega)), hf2 y (Or.inl (by omega)) (Or.inl (by omega)),
        hf1 y (Or.inl hy)]
    · rw [hf5 y (Or.inr (by omega)) (Or.inr hy), hf4 y (Or.inr (by omega)) (Or.inr hy),
        hf3 y (Or.inr (by omega)), hf2 y (Or.inr (by omega)) (Or.inr hy),
        hf1 y (Or.inr (by omega))]
  have hrun5 : μ5 (oc+1) = h2q3k1aRun z := by
    rw [hch1 (oc+1) le_rfl (by omega) (Or.inl (by omega)), hrun1]
  have hspc : oc+2 ≤ lim.space := by omega
  refine h2q3k1atp_store (oc := oc) (by simp [frame]) (by omega) (le_trans (by exact_mod_cast hspc) hsw) hW2
    (by omega) ?_
  have hupd : ∀ y, y ≠ oc → Function.update μ5 oc ((oc : ℤ)+2) y = μ5 y :=
    fun y hy => Function.update_of_ne hy _ _
  have hrun6 : Function.update μ5 oc ((oc : ℤ)+2) (oc+1) = h2q3k1aRun z := by
    rw [hupd _ (by omega), hrun5]
  dsimp only
  refine ⟨?_, ?_, oc+2, h2q3k1aRun z, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [hupd y (by rcases hy with hy | hy <;> omega), hch y hy]
  · exact hl1.trans (hl2.trans (hl3.trans (hl4.trans (hl5.trans (Set.subset_insert _ _)))))
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i
    · simp
    · simpa using hrun6
  · intro i h0 hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simp
    · exact Set.mem_insert_of_mem _ (by simpa using hl5 (hl4 (hl3 (hl2 hTab1.2.1))))
  · exact hrun
  · exact le_trans (by exact_mod_cast hspc) hsw
  · have hT6 := h2q3k1atp_tabs_frame hTab1 (mem' := Function.update μ5 oc ((oc : ℤ)+2))
      (live' := insert (oc : ℤ) r5)
      (fun y h1 h2 h3 => by
        rw [hupd y (by omega), hch1 y h1 (by omega) h3])
      (hl2.trans (hl3.trans (hl4.trans (hl5.trans (Set.subset_insert _ _))))) hLS
    have h12 : ((12^(mid x hp+outer x hp) : ℕ) : ℤ) ≤ lim.word := by
      have h1 := h2q3km_pow_le_W x hp hpn hsp 2 0 (by norm_num) (by norm_num)
      have h2 : 12^(mid x hp+outer x hp) ≤ 2^(2*h2QSites x hp+0) :=
        calc 12^(mid x hp+outer x hp) ≤ 16^(mid x hp+outer x hp) := Nat.pow_le_pow_left (by norm_num) _
          _ = 2^(4*(mid x hp+outer x hp)) := by
              rw [show (16 : ℕ) = 2^4 by norm_num, ← pow_mul]
          _ = 2^(2*h2QSites x hp+0) := by congr 1; omega
      exact le_trans (by exact_mod_cast le_trans h2 h1) hW
    have hOK := h2q3k1atp_oper (right := right) (operand := h2Q3KOp hn source plan b hb z right) (top := oc+h2Q3KColWs o.D) (hR := hR) hStd hS (hWk := by omega)
      (htop := by omega) hcnt12 h12 hT6
      (h2q3_dense_mono (Set.subset_insert _ _) hden5)
      (fun u => by rw [hupd _ (by omega)]; exact hval5 u)
    refine h2q3k1atp_operOK_mono hOK ?_
    have hc1 : cr ≤ ct+ck+cl+cb+cf+cr+100 := by omega
    have hc2 : (mid x hp+outer x hp)+1 ≤ (h2QSites x hp+1)^3 :=
      le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
    exact Nat.mul_le_mul hc1 hc2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: word bounds shared by `tabs` and `key`

`2^(i·S)·(n+1)^j ≤ h2Q3KW` for `i ≤ 50`, `j ≤ 3000`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1tp_pow_mul_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hpn : x.p ≤ x.n)
    (hsp : (x.s*x.p)^4 ≤ x.n) (i j : ℕ) (hi : i ≤ 50) (hj : j ≤ 3000) :
    2^(i*h2QSites x hp)*(x.n+1)^j ≤ h2Q3KW x := by
  have h2 := h2Q3S_two_sites x hp
  have hQ := h2q3km_Q_le x hp hpn hsp
  have h7 : (2^(h2QSites x hp))^i ≤ (2^48*((x.s+1)*(x.p+1))^12)^i := Nat.pow_le_pow_left h2 _
  have h8 : ((x.s+1)*(x.p+1))^(12*i) ≤ (4*(x.n+1))^(12*i) := Nat.pow_le_pow_left hQ _
  have e1 : 2^(i*h2QSites x hp) = (2^(h2QSites x hp))^i := by rw [← pow_mul]; ring_nf
  have e2 : (2^48*((x.s+1)*(x.p+1))^12)^i = 2^(48*i)*((x.s+1)*(x.p+1))^(12*i) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have e3 : (4*(x.n+1))^(12*i) = 2^(24*i)*(x.n+1)^(12*i) := by
    rw [mul_pow, show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; ring_nf
  unfold h2Q3KW
  rw [h2q3kw_W_eq, e1]
  calc (2^(h2QSites x hp))^i*(x.n+1)^j ≤ (2^(48*i)*(2^(24*i)*(x.n+1)^(12*i)))*(x.n+1)^j := by
        refine Nat.mul_le_mul_right _ (h7.trans ?_)
        rw [e2]; refine Nat.mul_le_mul_left _ (h8.trans ?_); rw [e3]
    _ = 2^(72*i)*(x.n+1)^(12*i+j) := by ring
    _ ≤ 2^4096*(x.n+1)^4096 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
          (Nat.pow_le_pow_right (by omega) (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the code

Locals `0 r₀, 1 z, 2 side, 3 oc`, `4 rw, 5 dsc, 6 S, 7 cnt, 8 runs, 9 z+1, 10 c, 11 m, 12 q, 13 ρ,
14 L, 15 tab, 16 p4, 17 p3, 18 L+1, 19` (the call result). The library at `a`: the body, `clog₄`,
`div`, `half`, `powTable`. The run `ρ-L` is stored last (it may be negative).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of the calls: `clog₄` at `a+1`, `div` at `a+2`, `half` at `a+3`, `powTable` at `a+4`. -/
def h2q3k1tpE (a : ℕ) : SmEnv where
  O p vals _ := if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 / 2 else vals.getD 0 0
  Mf p vals μ := if p = a+4 then (fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z) else μ
  Rf p vals r := if p = a+4 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r
  Tc p vals := if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0)

theorem h2q3k1tpE_O (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1tpE a).O p vals μ = if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 / 2 else vals.getD 0 0 := rfl

theorem h2q3k1tpE_Mf (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1tpE a).Mf p vals μ = if p = a+4 then (fun z =>
    if vals.getD 0 0 ≤ z ∧ z < vals.getD 0 0 + vals.getD 1 0
    then ((vals.getD 2 0 ^ (z - vals.getD 0 0) : ℕ) : ℤ) else μ z) else μ := rfl

theorem h2q3k1tpE_Rf (a p : ℕ) (vals : List ℕ) (r : Set ℤ) :
    (h2q3k1tpE a).Rf p vals r = if p = a+4 then r ∪ m3cells (vals.getD 0 0) (vals.getD 1 0) else r :=
  rfl

theorem h2q3k1tpE_Tc (a p : ℕ) (vals : List ℕ) :
    (h2q3k1tpE a).Tc p vals = if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 60*(vals.getD 0 0 / 2)+40 else powTableTime (vals.getD 1 0) := rfl

/-- The straight-line part of `tabs`. -/
def h2q3k1tpTabsSm (a : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 1), .ld 5 (v 4 +' k 2), .ld 6 (v 5), .ld 7 (v 0 +' k 6),
   .set 8 (v 6 +' k 1), .set 9 (v 1 +' k 1),
   .call (a+1) [k 1, v 9] 10, .set 11 (v 10 +' v 10),
   .call (a+2) [v 1, v 8, v 11] 12, .set 13 (v 1 -' (v 12 *' v 8)),
   .call (a+3) [v 6] 14,
   .set 15 ((((v 3 +' (k 16 *' ((v 6 +' k 8) *' (v 6 +' k 8)))) +' (v 6 *' v 6)) +' v 7) +' v 7),
   .set 16 (v 3 +' k 8), .set 17 ((v 16 +' v 6) +' k 1),
   .st (v 3 +' k 2) (v 15), .st (v 3 +' k 3) (v 16), .st (v 3 +' k 4) (v 17),
   .set 18 (v 14 +' k 1), .call (a+4) [v 16, v 18, k 4] 19, .call (a+4) [v 17, v 14, k 3] 19]

def h2q3k1tpTabsBody (a : ℕ) : Stmt :=
  smStmt (h2q3k1tpTabsSm a) ;; .store (v 3 +' k 1) (v 13 -' v 14)

/-- The library at `a`. -/
def h2q3k1tpTabsLib (a : ℕ) : Program :=
  [h2q3k1tpTabsBody a, pcClog4Body, h2q3sDivBody, h2q3k1lHalf, powTableBody]

theorem h2q3k1tpTabsLib_get {P : Program} {a : ℕ} (h : Installed P a (h2q3k1tpTabsLib a)) :
    P[a]? = some (h2q3k1tpTabsBody a) ∧ P[a+1]? = some pcClog4Body ∧ P[a+2]? = some h2q3sDivBody ∧
    P[a+3]? = some h2q3k1lHalf ∧ P[a+4]? = some powTableBody :=
  ⟨by simpa [h2q3k1tpTabsLib] using h 0 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 1 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 2 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 3 (by simp [h2q3k1tpTabsLib]),
   by simpa [h2q3k1tpTabsLib] using h 4 (by simp [h2q3k1tpTabsLib])⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the registers, memory and live set after the straight line
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The tab address of the reader record. -/
def h2q3k1tpTabV (oc S cnt : ℕ) : ℕ := oc+16*((S+8)*(S+8))+S*S+cnt+cnt

theorem h2q3k1tpTabV_eq (oc S cnt : ℕ) : h2q3k1tpTabV oc S cnt = h2q3k1aTab oc S cnt := by
  unfold h2q3k1tpTabV h2q3k1aTab h2q3k1aTb h2q3k1aLc; ring

/-- The registers after the straight line. -/
theorem h2q3k1tpTabs_regs (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    let s := smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = z ∧ s.ρ 3 = oc ∧ s.ρ 6 = S ∧ s.ρ 8 = S+1 ∧
    s.ρ 10 = Nat.clog 4 (z+1) ∧ s.ρ 11 = Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ∧
    s.ρ 12 = z/(S+1) ∧ s.ρ 13 = z-z/(S+1)*(S+1) ∧ s.ρ 14 = S/2 ∧
    s.ρ 15 = h2q3k1tpTabV oc S cnt ∧ s.ρ 16 = oc+8 ∧ s.ρ 17 = oc+8+S+1 ∧ s.ρ 18 = S/2+1 := by
  intro s
  simp [s, h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Mf, hm1, hm2, hm3, hm4, h2q3k1tpTabV]

/-- The memory after the straight line. -/
theorem h2q3k1tpTabs_mem (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).μ = fun y =>
      if oc+8+S+1 ≤ y ∧ y < oc+8+S+1+S/2 then ((3^(y-(oc+8+S+1)) : ℕ) : ℤ)
      else if oc+8 ≤ y ∧ y < oc+8+(S/2+1) then ((4^(y-(oc+8)) : ℕ) : ℤ)
      else if y = oc+4 then ((oc+8+S+1 : ℕ) : ℤ) else if y = oc+3 then ((oc+8 : ℕ) : ℤ)
      else if y = oc+2 then ((h2q3k1tpTabV oc S cnt : ℕ) : ℤ) else μ y := by
  funext y
  simp [h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Mf, hm1, hm2, hm3, hm4, h2q3k1tpTabV]

/-- The live set after the straight line. -/
theorem h2q3k1tpTabs_live (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).r =
      insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (S/2+1) ∪ m3cells (oc+8+S+1) (S/2) := by
  simp [h2q3k1tpTabsSm, smRun, Sm.step, slEv, m3init, Function.update_apply, h2q3k1tpE_O,
    h2q3k1tpE_Rf, hm1, hm2, hm3, hm4]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the straight line is `smOk`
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

theorem h2q3k1tpTabs_ok {lim : Limits} {P : Program} {d a B S L cnt r0 z side oc rw dsc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hL : S = 2*L) (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B) (hz : z+1 ≤ B) (h4B : 4 ≤ B)
    (hc : Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ≤ B) (h4c : 4^(Nat.clog 4 (z+1)) ≤ B)
    (hfit : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ B) (hS8U : S+8 ≤ (S+8)*(S+8))
    (hsp : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ lim.space) (hspB : lim.space ≤ B)
    (hdw : ((2*((S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1))) : ℕ) : ℤ) ≤ lim.word)
    (hpow4 : ∀ j ≤ L+1, ((4 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow3 : ∀ j ≤ L, ((3 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPh : P[a+3]? = some h2q3k1lHalf) (hPm : P[a+4]? = some powTableBody) :
    smOk (h2q3k1tpE a) lim P d B (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) := by
  have hqz : z/(S+1)*(S+1) ≤ z := Nat.div_mul_le_self _ _
  have hh : S/2 = L := by omega
  simp [hh, h2q3k1tpTabsSm, smOk, Sm.ok, smRun, Sm.step, slRok, slEv, m3init, Function.update_apply,
    h2q3k1tpE_O, h2q3k1tpE_Mf, h2q3k1tpE_Rf, hm1, hm2, hm3, hm4]
  and_intros
  all_goals try omega
  all_goals try assumption
  · intro r0' hr
    refine (l2_clog_imeets (B := B) hPc hB (by simpa using h4c) h4B).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by rw [h1]; simp, h2, hr.trans h3⟩
  · intro r0' hr
    have hN : z < (S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by
      have h1 := Nat.le_pow_clog (b := 4) (by norm_num) (z+1)
      have h2 : 4^(Nat.clog 4 (z+1)) = 2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by
        rw [← two_mul, pow_mul]; norm_num
      have h3 : 1 ≤ S+1 := by omega
      calc z < 4^(Nat.clog 4 (z+1)) := by omega
        _ = 1*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) := by rw [h2, one_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ h3
    have hm : ((Nat.clog 4 (z+1)+Nat.clog 4 (z+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hc) hB
    have h := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := a+2) (N := z) (D := S+1)
      (m := Nat.clog 4 (z+1)+Nat.clog 4 (z+1)) (μ := μ) (r := r0') hStd (by omega) hPd hN hdw hm
    push_cast at h
    refine h.mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by first | exact h1 | simpa using h1, h2, by rw [h3]; exact hr⟩
  · intro r0' hr
    subst hL
    refine (h2q3k1l_half_imeets (E := h2q3k1tpE a) hB hPh L hBL μ r0' (by exact_mod_cast hSw)).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      exact ⟨by first | exact h1 | simpa using h1, h2, hr.trans h3⟩
  · intro r0' hr
    refine (h2q3k1l_pow_call (s := insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)))
      (r0 := r0') (dst := oc+8) (L := L+1) (bs := 4) hPm hsw (by omega) hpow4 hr).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      refine ⟨by rw [h1]; push_cast; try rfl, by simpa [Function.update_apply] using h2, ?_, ?_⟩
      · exact (Set.union_subset_iff.mp h3).1
      · exact (Set.union_subset_iff.mp h3).2
  · intro r0' hr hc'
    refine (h2q3k1l_pow_call (s := insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
      m3cells (oc+8) (L+1)) (r0 := r0') (dst := oc+8+S+1) (L := L) (bs := 3) hPm hsw (by omega) hpow3 (Set.union_subset hr hc')).mono ?_ ?_
    · simp [h2q3k1tpE_Tc]
    · rintro ret μ' r' ⟨h1, h2, h3⟩
      obtain ⟨h3', h3c⟩ := Set.union_subset_iff.mp h3
      obtain ⟨h3a, h3b⟩ := Set.union_subset_iff.mp h3'
      exact ⟨by rw [h1]; push_cast; try rfl, by simpa [Function.update_apply] using h2, ⟨h3a, h3b⟩, h3c⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the body as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The final store `M[oc+1] := ρ-L`. -/
theorem h2q3k1tp_store_run {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ}
    {T oc ρ L : ℕ} {Q : State → Set ℤ → Prop} (h3 : σ.loc 3 = oc) (h13 : σ.loc 13 = ρ)
    (h14 : σ.loc 14 = L) (hsp : oc+1 < lim.space) (hw : ((oc+1 : ℕ) : ℤ) ≤ lim.word)
    (hρ : |(ρ : ℤ)-L| ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) (hT : 10 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (oc+1) ((ρ : ℤ)-L) } (insert ((oc+1 : ℕ) : ℤ) r)) :
    IEnds lim P d (.store (v 3 +' k 1) (v 13 -' v 14)) σ r T Q := by
  refine IEnds.store ?_ ?_ ?_ (reads_reg (by decide)) (reads_reg (by decide))
    (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, h3]
    refine ⟨h1, ?_⟩
    rw [abs_of_nonneg (by positivity)]; push_cast at hw; linarith
  · simp [Expr.Safe, Expr.val, Op.eval, h13, h14]
    exact hρ
  · simp [Expr.val, Op.eval, h3, Limits.Addr]; omega
  · simpa [Expr.val, Op.eval, h3, h13, h14] using h

theorem h2q3k1tpTabs_cost (a S cnt r0 z side oc rw dsc : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt) :
    smCost (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) ≤
      500+92*Nat.clog 4 (z+1)+70*S := by
  simp [h2q3k1tpTabsSm, smCost, Sm.cost, Expr.cost, smRun, Sm.step, slEv, m3init, Function.update_apply,
    h2q3k1tpE_O, h2q3k1tpE_Mf, h2q3k1tpE_Tc, powTableTime, hm1, hm2, hm3, hm4]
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
# H2 / Q3, bank F1a `top`: the size of a request `z` against the word

`z+1 ≤ n³·(S+1)`, `clog₄(z+1) ≤ 2(⌊log₂ n⌋+1)+S`, `2·(S+1)·2^(2c) ≤ h2Q3KW`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option exponentiation.threshold 6000
set_option maxHeartbeats 1000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1tp_sites_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) :
    h2QSites x hp = 2*(mid x hp+outer x hp) := by
  simp only [h2QSites]; omega

theorem h2q3k1tp_z_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (z : Fin (h2QReqs x hp)) : z.val+1 ≤ x.n^3*(h2QSites x hp+1) := by
  have h1 := h2q3wr_len_le hn hs
  have h2 : z.val < x.len*(h2QSites x hp+1) := by
    have := z.2
    have e : h2QReqs x hp = x.len*(h2QSites x hp+1) := by
      simp only [h2QReqs, runs, h2q3k1tp_sites_eq x hp]
    omega
  have h3 : x.len*(h2QSites x hp+1) ≤ x.n^3*(h2QSites x hp+1) := Nat.mul_le_mul_right _ h1
  omega

theorem h2q3k1tp_n_lt (n : ℕ) (hn : 0 < n) : n < 2^(Nat.log 2 n+1) :=
  Nat.lt_pow_succ_log_self (by norm_num) n

theorem h2q3k1tp_clog_le (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (z : Fin (h2QReqs x hp)) :
    Nat.clog 4 (z.val+1) ≤ 2*(Nat.log 2 x.n+1)+h2QSites x hp := by
  have h1 := h2q3k1tp_z_le x hp hn hs z
  have h2 := h2q3k1tp_n_lt x.n hn
  set t := Nat.log 2 x.n+1 with ht
  set S := h2QSites x hp
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : x.n^3 ≤ (2^t)^3 := Nat.pow_le_pow_left h2.le 3
  have h5 : z.val+1 ≤ 2^(3*t+S) := by
    calc z.val+1 ≤ x.n^3*(S+1) := h1
      _ ≤ (2^t)^3*2^S := Nat.mul_le_mul h4 h3
      _ = 2^(3*t+S) := by rw [← pow_mul, ← pow_add]; ring_nf
  have h6 : 2^(3*t+S) ≤ 4^(2*t+S) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (Nat.clog_le_iff_le_pow (by norm_num)).2 (h5.trans h6)

/-- The word bound of the division `z / (S+1)` with `m = 2·clog₄(z+1)`. -/
theorem h2q3k1tp_div_word (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n) (hs : 1 ≤ x.s)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) (z : Fin (h2QReqs x hp)) :
    2*((h2QSites x hp+1)*2^(Nat.clog 4 (z.val+1)+Nat.clog 4 (z.val+1))) ≤ h2Q3KW x := by
  have h1 := h2q3k1tp_clog_le x hp hn hs z
  have h2 := h2q3k1tp_n_lt x.n hn
  have h2' : 2^(Nat.log 2 x.n+1) ≤ 2*(x.n+1) := by
    rw [pow_succ]; have := Nat.pow_log_le_self 2 (show x.n ≠ 0 by omega); omega
  set t := Nat.log 2 x.n+1 with ht
  set S := h2QSites x hp
  set c := Nat.clog 4 (z.val+1)
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : 2^(c+c) ≤ 2^(4*t+2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2^(4*t) ≤ 16*(x.n+1)^4 := by
    calc 2^(4*t) = (2^t)^4 := by rw [← pow_mul]; ring_nf
      _ ≤ (2*(x.n+1))^4 := Nat.pow_le_pow_left h2' 4
      _ = 16*(x.n+1)^4 := by ring
  have h6 : 2*((S+1)*2^(c+c)) ≤ 32*(2^(3*S)*(x.n+1)^4) := by
    calc 2*((S+1)*2^(c+c)) ≤ 2*(2^S*2^(4*t+2*S)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h3 h4)
      _ = 2*(2^(3*S)*2^(4*t)) := by rw [← pow_add, ← pow_add]; congr 2; ring_nf
      _ ≤ 2*(2^(3*S)*(16*(x.n+1)^4)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h5)
      _ = 32*(2^(3*S)*(x.n+1)^4) := by ring
  have h7 : 32*(2^(3*S)*(x.n+1)^4) ≤ 2^(3*S)*(x.n+1)^9 := by
    have : 32 ≤ (x.n+1)^5 :=
      calc 32 = 2^5 := by norm_num
        _ ≤ (x.n+1)^5 := Nat.pow_le_pow_left (by omega) 5
    calc 32*(2^(3*S)*(x.n+1)^4) = 2^(3*S)*(32*(x.n+1)^4) := by ring
      _ ≤ 2^(3*S)*((x.n+1)^5*(x.n+1)^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
      _ = 2^(3*S)*(x.n+1)^9 := by rw [← pow_add]
  exact h6.trans (h7.trans (h2q3k1tp_pow_mul_le x hp hpn hsp 3 9 (by norm_num) (by norm_num)))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the facts read from the records
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cells read by `tabs` (and `key`) in the current memory. -/
theorem h2q3k1tp_reads {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    mem (o.r₀+1) = o.rw ∧ mem (o.rw+2) = o.dsc ∧ mem o.dsc = h2QSites x hp ∧
    mem (o.r₀+6) = o.D.count ∧ mem (o.r₀+7) = (mid x hp : ℤ) ∧ mem (o.r₀+9) = (b : ℤ) ∧
    ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧ ((o.rw+2 : ℕ) : ℤ) ∈ live ∧ ((o.dsc : ℕ) : ℤ) ∈ live ∧
    ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+7 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+9 : ℕ) : ℤ) ∈ live ∧
    o.r₀+10 ≤ oc ∧ o.rw+2 < oc ∧ o.dsc < oc := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨g1, g2, g3, -, -, g6, g7, g8, g9, g10, g11, -⟩ := hrf
  have hSeg := hRec.1
  have hSp := hRec.2.1
  have tr : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  refine ⟨tr _ (by omega) _ g1, tr _ (by omega) _ g2, tr _ (by omega) _ g3, ?_, ?_, ?_,
    hlive g9, hlive g10, hlive g11, ?_, ?_, ?_, by omega, by omega, by omega⟩
  · exact tr _ (by omega) _ (by simpa using hSeg 6 (by simp))
  · exact tr _ (by omega) _ (by simpa using hSeg 7 (by simp))
  · exact tr _ (by omega) _ (by simpa using hSeg 9 (by simp))
  · exact hlive (by simpa using hSp 6 (by norm_num) (by norm_num))
  · exact hlive (by simpa using hSp 7 (by norm_num) (by norm_num))
  · exact hlive (by simpa using hSp 9 (by norm_num) (by norm_num))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the postcondition from the final memory and live set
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

/-- The final memory of `tabs`. -/
def h2q3k1tpTabsMem (μ : ℕ → ℤ) (oc S cnt L ρ : ℕ) : ℕ → ℤ :=
  Function.update (fun y =>
      if oc+8+S+1 ≤ y ∧ y < oc+8+S+1+L then ((3^(y-(oc+8+S+1)) : ℕ) : ℤ)
      else if oc+8 ≤ y ∧ y < oc+8+(L+1) then ((4^(y-(oc+8)) : ℕ) : ℤ)
      else if y = oc+4 then ((oc+8+S+1 : ℕ) : ℤ) else if y = oc+3 then ((oc+8 : ℕ) : ℤ)
      else if y = oc+2 then ((h2q3k1tpTabV oc S cnt : ℕ) : ℤ) else μ y) (oc+1) ((ρ : ℤ)-L)

theorem h2q3k1tp_post_mem (μ : ℕ → ℤ) (oc S cnt L ρ : ℕ) (hS : S = 2*L) :
    (∀ y, (y < oc ∨ h2q3k1aLc oc S ≤ y) → h2q3k1tpTabsMem μ oc S cnt L ρ y = μ y) ∧
    h2q3k1tpTabsMem μ oc S cnt L ρ (oc+1) = (ρ : ℤ)-L ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+2)
      [((h2q3k1aTab oc S cnt : ℕ) : ℤ),((oc+8 : ℕ) : ℤ),((oc+8+(S+1) : ℕ) : ℤ)] ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+8) (powList 4 (L+1)) ∧
    Seg (h2q3k1tpTabsMem μ oc S cnt L ρ) (oc+8+(S+1)) (powList 3 L) := by
  have hsq : S+8 ≤ (S+8)*(S+8) := Nat.le_mul_self _
  have hlc : h2q3k1aLc oc S = oc+16*((S+8)*(S+8)) := by unfold h2q3k1aLc; ring
  refine ⟨fun y hy => ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlc] at hy
    unfold h2q3k1tpTabsMem
    rw [Function.update_of_ne (by omega)]
    split_ifs <;> first | rfl | omega
  · simp [h2q3k1tpTabsMem]
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    interval_cases i <;>
      simp [h2q3k1tpTabsMem, Function.update_apply, h2q3k1tpTabV_eq] <;> omega
  · intro i hi
    simp only [powList, List.length_map, List.length_range] at hi
    simp only [powList, List.getElem_map, List.getElem_range, h2q3k1tpTabsMem, Function.update_apply]
    split_ifs <;> first | omega | simp
  · intro i hi
    simp only [powList, List.length_map, List.length_range] at hi
    simp only [powList, List.getElem_map, List.getElem_range, h2q3k1tpTabsMem, Function.update_apply]
    split_ifs <;> first | omega | (simp; omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the body as an `IEnds` on plain naturals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 400000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tpTabs_core {lim : Limits} {P : Program} {d a B S L cnt r0 z side oc rw dsc : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hL : S = 2*L) (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+2 ∈ r) (l3 : (dsc : ℤ) ∈ r) (l4 : (r0 : ℤ)+6 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space)
    (b1 : r0+6 ≤ B) (b2 : rw+2 ≤ B) (hz : z+1 ≤ B) (h4B : 4 ≤ B)
    (hc : Nat.clog 4 (z+1)+Nat.clog 4 (z+1) ≤ B) (h4c : 4^(Nat.clog 4 (z+1)) ≤ B)
    (hfit : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ B) (hS8U : S+8 ≤ (S+8)*(S+8))
    (hsp : oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ lim.space) (hspB : lim.space ≤ B)
    (hdw : ((2*((S+1)*2^(Nat.clog 4 (z+1)+Nat.clog 4 (z+1))) : ℕ) : ℤ) ≤ lim.word)
    (hpow4 : ∀ j ≤ L+1, ((4 ^ j : ℕ) : ℤ) ≤ lim.word) (hpow3 : ∀ j ≤ L, ((3 ^ j : ℕ) : ℤ) ≤ lim.word)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hSw : (S : ℤ) ≤ lim.word) (hBL : 4*L+4 ≤ B)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPh : P[a+3]? = some h2q3k1lHalf) (hPm : P[a+4]? = some powTableBody) :
    IEnds lim P d (h2q3k1tpTabsBody a) (m3init [r0, z, side, oc] μ r).σ r
      (520+92*Nat.clog 4 (z+1)+70*S) fun σ' r' =>
      σ'.mem = h2q3k1tpTabsMem μ oc S cnt L (z-z/(S+1)*(S+1)) ∧
      insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) ⊆ r' := by
  have hok := h2q3k1tpTabs_ok (B := B) (S := S) (L := L) (cnt := cnt) (r0 := r0) (z := z)
    (side := side) (oc := oc) (rw := rw) (dsc := dsc) (μ := μ) (r := r) hm1 hm2 hm3 hm4 hL hStd hB hd
    l1 l2 l3 l4 s1 s2 s3 s4 b1 b2 hz h4B hc h4c hfit hS8U hsp hspB hdw hpow4 hpow3 hsw hSw hBL
    hPc hPd hPh hPm
  have hreg := h2q3k1tpTabs_regs a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hmem := h2q3k1tpTabs_mem a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hliv := h2q3k1tpTabs_live a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hcost := h2q3k1tpTabs_cost a S cnt r0 z side oc rw dsc μ r hm1 hm2 hm3 hm4
  have hhalf : S/2 = L := by omega
  have hI := smIEnds (h2q3k1tpE a) hB (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) r
    (Set.Subset.refl _) hok
  unfold h2q3k1tpTabsBody
  generalize hT : smCost (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r) = T0 at hI hcost
  refine IEnds.mono (T := T0+20) ?_ (by omega) (fun _ _ h => h)
  refine IEnds.seq T0 hI ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  obtain ⟨r0e, r1e, r3e, r6e, r8e, r10e, r11e, r12e, r13e, r14e, r15e, r16e, r17e, r18e⟩ := hreg
  rw [hhalf] at r14e
  have hq : z/(S+1)*(S+1) ≤ z := Nat.div_mul_le_self _ _
  have hSd : 0 < lim.word := by have := hStd.const_le; omega
  refine h2q3k1tp_store_run (oc := oc) (ρ := z-z/(S+1)*(S+1)) (L := L) ?_ ?_ ?_ (by omega) ?_ ?_ ?_ (by omega) ?_
  · simp [SlSt.σ, r3e]
  · simp [SlSt.σ, r13e]
  · simp [SlSt.σ, r14e]
  · push_cast; omega
  · have hρ : z-z/(S+1)*(S+1) ≤ S := by
      have h1 := Nat.mod_lt z (show 0 < S+1 by omega)
      have h2 := Nat.mod_add_div z (S+1)
      have h3 : (S+1)*(z/(S+1)) = z/(S+1)*(S+1) := Nat.mul_comm _ _
      omega
    generalize z-z/(S+1)*(S+1) = ρ at hρ ⊢
    rw [abs_le]
    have : (ρ : ℤ) ≤ S := by exact_mod_cast hρ
    have h0 : (0 : ℤ) ≤ lim.word := by have := hStd.const_le; omega
    have : (L : ℤ) ≤ S := by exact_mod_cast (by omega : L ≤ S)
    constructor <;> omega
  · have := hStd.const_le; omega
  · refine ⟨?_, ?_⟩
    · show Function.update (smRun (h2q3k1tpE a) (h2q3k1tpTabsSm a) (m3init [r0, z, side, oc] μ r)).μ _ _ = _
      rw [hmem, hhalf]
      simp only [h2q3k1tpTabsMem]
    · rw [hliv, hhalf] at hr'
      exact Set.insert_subset_insert hr'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the live-set part of the postcondition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tp_post_live {r r' : Set ℤ} {oc S L : ℕ}
    (h : insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) ⊆ r') :
    ((oc+1 : ℕ) : ℤ) ∈ r' ∧ oracleLightDenseSpan r' ((oc+2 : ℕ) : ℤ) 3 ∧
    oracleLightDenseSpan r' ((oc+8 : ℕ) : ℤ) ((L+1 : ℕ) : ℤ) ∧
    oracleLightDenseSpan r' ((oc+8+(S+1) : ℕ) : ℤ) (L : ℤ) ∧ r ⊆ r' := by
  have key : ∀ z : ℤ, z ∈ insert ((oc+1 : ℕ) : ℤ) (insert ((oc : ℤ)+4) (insert ((oc : ℤ)+3) (insert ((oc : ℤ)+2) r)) ∪
        m3cells (oc+8) (L+1) ∪ m3cells (oc+8+S+1) L) → z ∈ r' := fun z hz => h hz
  refine ⟨key _ (Set.mem_insert _ _), fun i h0 hi => key _ ?_, fun i h0 hi => key _ ?_,
    fun i h0 hi => key _ ?_, fun z hz => key _ ?_⟩
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_union, m3cells, Set.mem_ofPred_eq]
    right; left; right; push_cast at hi ⊢; constructor <;> omega
  · simp only [Set.mem_insert_iff, Set.mem_union, m3cells, Set.mem_ofPred_eq]
    right; right; push_cast at hi ⊢; constructor <;> omega
  · exact Set.mem_insert_of_mem _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hz)))))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `tabs`: the specification
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 6000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1tp_run_eq (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (z : Fin (h2QReqs x hp)) :
    ((finProdFinEquiv.symm z).2.val : ℕ) = z.val - z.val/(h2QSites x hp+1)*(h2QSites x hp+1) := by
  have e : ((finProdFinEquiv.symm z).2.val : ℕ) = z.val % (h2QSites x hp+1) := by
    simp [finProdFinEquiv, Fin.modNat, runs, h2q3k1tp_sites_eq x hp]
  rw [e]
  have h2 := Nat.mod_add_div z.val (h2QSites x hp+1)
  have h3 : (h2QSites x hp+1)*(z.val/(h2QSites x hp+1)) = z.val/(h2QSites x hp+1)*(h2QSites x hp+1) :=
    Nat.mul_comm _ _
  omega

theorem h2q3k1tp_tabs_spec (Q : H2MDictReq) (ps : PlanStage) (a : ℕ) (P : Program)
    (hinst : Installed P a (h2q3k1tpTabsLib a)) : H2Q3K1aTpTabsSpec Q ps 1000 a P := by
  obtain ⟨hB0, hPc, hPd, hPh, hPm⟩ := h2q3k1tpTabsLib_get hinst
  intro lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre
  have hreads := h2q3k1tp_reads hPre
  obtain ⟨m1, m2, m3, m4, -, -, l1, l2, l3, l4, -, -, hr10, hrw, hdsc⟩ := hreads
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := hPre
  obtain ⟨hs1, hpn, hsp4⟩ := h2q3kw_of_rec hRec
  have hS : h2QSites x hp = 2*(mid x hp+outer x hp) := h2q3k1tp_sites_eq x hp
  have hcnt12 := h2Q3KT_twelve_le_done hRec
  have hdiv := h2q3k1tp_div_word x hp hn hs1 hpn hsp4 z
  have hzle := h2q3k1tp_z_le x hp hn hs1 z
  have hW1 := h2q3k1tp_pow_mul_le x hp hpn hsp4 1 3 (by norm_num) (by norm_num)
  have hW2 := h2q3k1tp_pow_mul_le x hp hpn hsp4 1 0 (by norm_num) (by norm_num)
  have hW3 := h2q3km_pow_le_W x hp hpn hsp4 1 2 (by norm_num) (by norm_num)
  have hclog := h2q3k1tp_clog_le x hp hn hs1 z
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(h2QSites x hp+8)^2+4096*(h2QSites x hp+8)^2 := rfl
  have hsw := hStd.space_le
  have hw100 := hStd.const_le
  have hWw : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word := hW
  have hWB : ∀ n : ℕ, n ≤ h2Q3KW x → (n : ℤ) ≤ lim.word := fun n hn' =>
    le_trans (by exact_mod_cast hn') hWw
  have hY : h2Q3KY o.D = (o.D.count+1)*(h2QSites x hp+1)^4+(Nat.log 2 x.n+1) := rfl
  have hrun := h2q3k1tp_run_eq x hp z
  have hRunDef : h2q3k1aRun z = ((finProdFinEquiv.symm z).2.val : ℤ)-((mid x hp+outer x hp : ℕ) : ℤ) := rfl
  have hLc : h2q3k1aLc oc (h2QSites x hp) = oc+16*((h2QSites x hp+8)*(h2QSites x hp+8)) := by
    unfold h2q3k1aLc; ring
  generalize hSd : h2QSites x hp = S at *
  generalize hLd : mid x hp+outer x hp = L at *
  obtain ⟨c, hcd⟩ : ∃ c, c = Nat.clog 4 (z.val+1) := ⟨_, rfl⟩
  rw [← hcd] at hdiv hclog
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hBB : ((lim.word.toNat : ℕ) : ℤ) = lim.word := Int.toNat_of_nonneg hw0
  set B := lim.word.toNat with hBdef
  have hU : (S+8)*(S+8) = (S+8)^2 := by ring
  have hU64 : 64 ≤ (S+8)*(S+8) :=
    le_trans (by norm_num) (Nat.mul_le_mul (show 8 ≤ S+8 by omega) (show 8 ≤ S+8 by omega))
  have hSS : S*S ≤ (S+8)*(S+8) := Nat.mul_le_mul (by omega) (by omega)
  have hspc : oc+16*((S+8)*(S+8))+S*S+o.D.count+o.D.count+16 ≤ lim.space := by
    rw [hCW, ← hU] at hsp
    generalize (S+8)*(S+8) = U at *
    nlinarith [Nat.zero_le (o.D.count*U)]
  have hocsp : oc+16 ≤ lim.space := by omega
  have hz1 : z.val+1 ≤ h2Q3KW x := by
    have h1 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : S+1 ≤ 2^S := Nat.lt_two_pow_self
    calc z.val+1 ≤ x.n^3*(S+1) := hzle
      _ ≤ (x.n+1)^3*2^S := Nat.mul_le_mul h1 h2
      _ = 2^(1*S)*(x.n+1)^3 := by ring
      _ ≤ _ := hW1
  have h2c : 2^(c+c) ≤ (S+1)*2^(c+c) := Nat.le_mul_of_pos_left _ (by omega)
  have hcc : c+c < 2^(c+c) := Nat.lt_two_pow_self
  have h4c : 4^c = 2^(c+c) := by rw [← two_mul, pow_mul]; norm_num
  have hpw4 : 4^(L+1) ≤ h2Q3KW x := by
    have : 4^(L+1) = 2^(1*S+2) := by
      rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul]; congr 1; omega
    rw [this]; exact hW3
  have hLS : L < 2^S := by
    have := Nat.lt_two_pow_self (n := L)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSS2 : S < 2^S := Nat.lt_two_pow_self
  have h2S : 2^(1*S) ≤ h2Q3KW x := by simpa using hW2
  have hbody : IEnds lim P d (h2q3k1tpTabsBody a) (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ
      live (520+92*Nat.clog 4 (z.val+1)+70*S) _ :=
    h2q3k1tpTabs_core (a := a) (P := P) (B := B) (S := S) (L := L) (cnt := o.D.count) (r0 := o.r₀) (z := z.val)
      (side := if right then 1 else 0) (oc := oc) (rw := o.rw) (dsc := o.dsc) (μ := mem) (r := live)
      m1 m2 m3 m4 hS hStd hBB.le (by omega)
      (by exact_mod_cast l1) (by exact_mod_cast l2) (by exact_mod_cast l3) (by exact_mod_cast l4)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by have := hWB _ hz1; omega) (by omega)
      (by have := hWB _ (le_trans (by omega : c+c ≤ 2*((S+1)*2^(c+c))) hdiv); rw [← hcd]; omega)
      (by have := hWB _ (le_trans (by omega : 4^c ≤ 2*((S+1)*2^(c+c))) hdiv); rw [← hcd]; omega)
      (by omega) (Nat.le_mul_self _) hspc (by omega) (by rw [← hcd]; exact hWB _ hdiv)
      (fun j hj => by
        have h3 : 4^j ≤ 4^(L+1) := Nat.pow_le_pow_right (by norm_num) hj
        exact hWB _ (h3.trans hpw4))
      (fun j hj => by
        have h3 : 3^j ≤ 4^(L+1) := le_trans (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) j)
          (Nat.pow_le_pow_right (by norm_num) (by omega))
        exact hWB _ (h3.trans hpw4))
      hsw (hWB _ (le_trans hSS2.le (by simpa using h2S))) (by have := hWB _ hW3; have e : 2^(1*S+2) = 4*2^S := (by ring); omega)
      hPc hPd hPh hPm
  refine IMeets.of_body hB0 ?_
  have hσ : (⟨frame [(o.r₀ : ℤ), (z.val : ℤ), (if right then 1 else 0), (oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ := by
    rw [m3init_σ]; cases right <;> simp
  rw [hσ]
  have hYb : 520+92*Nat.clog 4 (z.val+1)+70*S ≤ 1000*h2Q3KY o.D := by
    rw [hY]
    have h1 : S+1 ≤ (o.D.count+1)*(S+1)^4 :=
      le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_mul_of_pos_left _ (by omega))
    rw [← hcd] at hbody ⊢
    omega
  refine IEnds.mono hbody hYb ?_
  rintro σ' r' ⟨hm', hr'⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := h2q3k1tp_post_mem mem oc S o.D.count L
    (z.val-z.val/(S+1)*(S+1)) hS
  obtain ⟨q1, q2, q3, q4, q5⟩ := h2q3k1tp_post_live hr'
  have hρ : z.val-z.val/(S+1)*(S+1) ≤ S := by
    have h1 := Nat.mod_lt z.val (show 0 < S+1 by omega)
    have h2 := Nat.mod_add_div z.val (S+1)
    have h3 : (S+1)*(z.val/(S+1)) = z.val/(S+1)*(S+1) := Nat.mul_comm _ _
    omega
  have hrunv : h2q3k1aRun z = ((z.val-z.val/(S+1)*(S+1) : ℕ) : ℤ)-(L : ℤ) := by
    rw [hRunDef, hrun]
  rw [hm']
  have habs : |h2q3k1aRun z| ≤ lim.word := by
    rw [hrunv, abs_le]
    generalize z.val-z.val/(S+1)*(S+1) = ρ at hρ ⊢
    have h1 : (ρ : ℤ) ≤ S := by exact_mod_cast hρ
    have h2 : (L : ℤ) ≤ S := by exact_mod_cast (by omega : L ≤ S)
    have h3 : (S : ℤ) ≤ lim.word := hWB _ (le_trans hSS2.le (by simpa using h2S))
    constructor <;> omega
  refine ⟨fun y hy => p1 y hy, q5, habs, ?_, q1, p3, q2, p4, ?_, p5, ?_⟩
  · rw [p2, hrunv]
  · simpa using q3
  · simpa using q4

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
|---|---|---|---|
| `h2q3k1atp_tabs` | M | `h2q3sDivBody`/`h2q3bDiv_imeets` (the split `z = ρ+runs·q`), `powTable_meets` | `run := ρ-L` at `oc+1`, `[tab, p4, p3]` at `oc+2`, `powList 4 (L+1)` at `oc+8`, `powList 3 L` at `oc+8+(S+1)`. Writes only in `[oc+1, lc)`. The bounds `run ≤ word`, `4^L ≤ 12^L ≤ word` from `h2q3kw_of_rec`, `h2q3km_pow_le_W`. |
`q = z/runs`, `slab = q/n²`, residue from `red`, the position, `width = 4^k·Σ good table` (sum of the `2^L` good-table cells at `lc+L²`), `bandNo = idx/width`. Writes only `[oc+5, oc+8)`. |

The layout `h2q3k1aLc`, the word facts and the frames of the helpers are in `TopFmt`, the run of
the driver in `TopRun`, `TopMain`, `TopCtx`, `TopDrv` (`h2q3k1atp_octx`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false in
/-- (K1a-t1, M) `tabs`. -/
def h2q3k1atp_tabs.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpTabsSpec Q ps c))) :
    Prop := True

set_option linter.unusedVariables false in
/-- (K1a-t2, L) `key`. -/
def h2q3k1atp_key.stmt (Q : H2MDictReq) (ps : PlanStage) (_ : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpKeySpec Q ps c))) :
    Prop := True

/-- The top part from `tabs` and `key`. -/
def h2q3k1atpPart (Q : H2MDictReq) (ps : PlanStage) (hpc : ps.pairC ≤ planPairC)
    (cl cb cf cr ct ck : ℕ)
    (sT : H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpTabsSpec Q ps ct))
    (sK : H2Q3KSub ℕ 1 (fun a _ => a) (fun _ _ => True) (H2Q3K1aTpKeySpec Q ps ck)) :
    H2Q3KSub H2Q3K1aAddr 1 (fun A _ => A.octx)
      (fun A P => H2Q3K1aLocSpec Q ps cl A P ∧ H2Q3K1aBandSpec Q ps cb A P ∧
        H2Q3K1aFillSpec Q ps cf A P ∧ H2Q3K1aReaderSpec cr A.oper P)
      (H2Q3K1aTopSpec Q ps (ct+ck+cl+cb+cf+cr+100)) where
  lib A := [h2q3k1atpBody A (A.octx+1+sT.ent 0) (A.octx+1+sT.len+sK.ent 0)] ++
    (sT.lib (A.octx+1+sT.ent 0) ++ sK.lib (A.octx+1+sT.len+sK.ent 0))
  len := sT.len+sK.len+1
  hlen A := by simp [sT.hlen, sK.hlen]
  ent := ![0]
  spec A P base hown hinst hNeed A' hA1 hA2 := by
    obtain ⟨hL, hB, hF, hR⟩ := hNeed
    have hA : A.octx = base := by simpa using hown 0
    subst hA
    obtain ⟨h1, h23⟩ := h2Q3K_installed_append hinst
    obtain ⟨h2, h3⟩ := h2Q3K_installed_append h23
    have hP : P[A.octx]? = some (h2q3k1atpBody A (A.octx+1+sT.ent 0) (A.octx+1+sT.len+sK.ent 0)) := by
      simpa using h1 0 (by simp)
    have h2' : Installed P (A.octx+1) (sT.lib (A.octx+1+sT.ent 0)) := by simpa using h2
    have h3' : Installed P (A.octx+1+sT.len) (sK.lib (A.octx+1+sT.len+sK.ent 0)) := by
      simpa [sT.hlen, Nat.add_assoc] using h3
    have hTs := sT.spec (A.octx+1+sT.ent 0) P (A.octx+1)
      (fun i => by fin_cases i; simp [Nat.add_assoc]) h2' trivial
    have hKs := sK.spec (A.octx+1+sT.len+sK.ent 0) P (A.octx+1+sT.len)
      (fun i => by fin_cases i; simp [Nat.add_assoc]) h3' trivial
    exact h2q3k1atp_octx Q ps hpc ct ck cl cb cf cr A _ _ P hP hTs hKs hL hB hF hR A' hA1 hA2


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`: the leaf `tabs`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1atp_tabs_done : stub_pi% @h2q3k1atp_tabs.stmt := by
  intro Q ps
  refine ⟨1000, ⟨{
    lib := fun a => h2q3k1tpTabsLib a
    len := 5
    hlen := fun a => by simp [h2q3k1tpTabsLib]
    ent := ![0]
    spec := fun a P base hown hinst _ => ?_ }⟩⟩
  have hA : a = base := by simpa using hown 0
  subst hA
  exact h2q3k1tp_tabs_spec Q ps a P hinst

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the power procedure `b^e`

Frame `[b, e, i, acc]`; returns `b^e` in local `0`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1akPowBody : Stmt :=
  smStmt [.set 3 (k 1)] ;; (Stmt.for 2 (v 1) (smStmt [.set 3 (v 3 *' v 0)]) ;; smStmt [.set 0 (v 3)])

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1akPow_iter (b e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ e, (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 0 = b ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 1 = e ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 2 = j ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).ρ 3 = b^j ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).μ = μ ∧
      (smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at *
    simp [smRun, Sm.step, slEv, a0, a3, hm, hr, Function.update_apply, pow_succ, a1]

theorem h2q3k1akPow_imeets (E : SmEnv) {B p : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1akPowBody)
    (b e : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hpw : ∀ j ≤ e, b^j ≤ B) (h1 : 1 ≤ B)
    (hn : (e : ℤ) ≤ lim.word) :
    IMeets lim P p d [(b : ℤ), (e : ℤ)] μ r0 (20*e+40)
      fun ret μ' r' => ret = ((b^e : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akPow_iter E b e μ r0
  refine (m3proc3_imeets (d := d) E hB [.set 3 (k 1)] [.set 0 (v 3)] [.set 3 (v 3 *' v 0)] 2 (v 1) e
    [b, e] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; exact h1
  · simp [Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit j hj
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at a0 a1 a2 a3 hm hr ⊢
    simp [slRok, slEv, a1]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit j hj.le
    have := hpw (j+1) (by omega)
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) j = s at a0 a1 a2 a3 hm hr ⊢
    simp only [smOk, Sm.ok, slRok, slEv, a0, a3, and_true]
    exact ⟨trivial, trivial, by rw [← pow_succ]; exact this⟩
  · simp only [smOk, Sm.ok, slRok, and_true, trivial]
  · simp only [m3cost, smCost, Sm.cost, Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, hm, hr⟩ := hit e le_rfl
    unfold m3fin at h1 h2 h3
    generalize smIter E [.set 3 (v 3 *' v 0)] 2 (smRun E [.set 3 (k 1)] (m3init [b, e] μ r0)) e = s at *
    simp [smRun, Sm.step, slEv, a3, hm, hr] at h1 h2 h3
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
# H2 / Q3, bank F1a `top`, `key`: the popcount procedure `pcm(m, L)`

Frame `[m, L, i, c, r, j, P]`. For `m < 2^L`: the greedy descent `j = L-1-i`, `P = 2^j`
(a `pow` call), `if P ≤ r then c += 1, r -= P`. Returns the popcount of `m` and never touches
memory. The oracle `pw` is the `pow` procedure.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracle of `pcm`: the power. -/
def h2q3k1akPcE : SmEnv where
  O _ vals _ := vals.getD 0 0 ^ vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := 20*vals.getD 1 0+40

def h2q3k1akPcBody (pw : ℕ) : List Sm :=
  [.set 5 ((v 1 -' k 1) -' v 2), .call pw [k 2, v 5] 6,
   .cset (.lt (v 6) (v 4 +' k 1)) 3 (v 3 +' k 1),
   .cset (.lt (v 6) (v 4 +' k 1)) 4 (v 4 -' v 6)]

def h2q3k1akPcProc (pw : ℕ) : Stmt :=
  smStmt [.set 3 (k 0), .set 4 (v 0)] ;;
    (Stmt.for 2 (v 1) (smStmt (h2q3k1akPcBody pw)) ;; smStmt [.set 0 (v 3)])

/-- The invariant of the descent. -/
def h2q3k1akPcInv (m L i c r : ℕ) : Prop :=
  c+h2q3k1abPc r = h2q3k1abPc m ∧ r < 2^(L-i) ∧ c ≤ i

theorem h2q3k1akPc_inv_step (m L i c r : ℕ) (hi : i < L) (h : h2q3k1akPcInv m L i c r) :
    h2q3k1akPcInv m L (i+1) (if 2^(L-1-i) < r+1 then c+1 else c)
      (if 2^(L-1-i) < r+1 then r-2^(L-1-i) else r) := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : L-i = (L-1-i)+1 := by omega
  rw [e, pow_succ] at h2
  have e2 : L-(i+1) = L-1-i := by omega
  unfold h2q3k1akPcInv
  rw [e2]
  split_ifs with hc
  · have hr : 2^(L-1-i) ≤ r := by omega
    have hlog : Nat.log 2 r = L-1-i := Nat.log_eq_of_pow_le_of_lt_pow hr (by rw [pow_succ]; omega)
    have := h2q3k1abPc_step r (by have := Nat.one_le_two_pow (n := L-1-i); omega)
    rw [hlog] at this
    exact ⟨by omega, by omega, by omega⟩
  · exact ⟨h1, by omega, by omega⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akPc_body_run (pw : ℕ) (s : SlSt) (m L i c r : ℕ) (a0 : s.ρ 0 = m) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a3 : s.ρ 3 = c) (a4 : s.ρ 4 = r) (hi : i < L) :
    smRun h2q3k1akPcE (h2q3k1akPcBody pw) s = ⟨fun x => if x = 4 then
      (if 2^(L-1-i) < r+1 then r-2^(L-1-i) else r) else if x = 3 then
      (if 2^(L-1-i) < r+1 then c+1 else c) else if x = 6 then 2^(L-1-i) else if x = 5 then L-1-i
      else s.ρ x, s.μ, s.r⟩ := by
  by_cases hc : 2^(L-1-i) < r+1
  · simp [smRun, h2q3k1akPcBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, h2q3k1akPcE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)
  · simp [smRun, h2q3k1akPcBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, h2q3k1akPcE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)

/-- The state after `j` rounds. -/
def h2q3k1akPcS (pw m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
    (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j

theorem h2q3k1akPc_iter (pw m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm0 : m < 2^L) :
    ∀ j ≤ L, (h2q3k1akPcS pw m L μ r0 j).ρ 0 = m ∧ (h2q3k1akPcS pw m L μ r0 j).ρ 1 = L ∧
      (h2q3k1akPcS pw m L μ r0 j).ρ 2 = j ∧
      h2q3k1akPcInv m L j ((h2q3k1akPcS pw m L μ r0 j).ρ 3) ((h2q3k1akPcS pw m L μ r0 j).ρ 4) ∧
      (h2q3k1akPcS pw m L μ r0 j).μ = μ ∧ (h2q3k1akPcS pw m L μ r0 j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [h2q3k1akPcS, smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1akPcInv, hm0]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, hI, hm, hr⟩ := ih (by omega)
    have hS : h2q3k1akPcS pw m L μ r0 (j+1) =
        { smRun h2q3k1akPcE (h2q3k1akPcBody pw) (h2q3k1akPcS pw m L μ r0 j) with
          ρ := Function.update (smRun h2q3k1akPcE (h2q3k1akPcBody pw) (h2q3k1akPcS pw m L μ r0 j)).ρ 2 (j+1) } := rfl
    rw [hS, h2q3k1akPc_body_run pw _ m L j _ _ a0 a1 a2 rfl rfl (by omega)]
    have := h2q3k1akPc_inv_step m L j _ _ (by omega) hI
    simp [Function.update_apply, hm, hr]
    exact ⟨a0, a1, by simpa [Nat.lt_succ_iff] using this⟩

theorem h2q3k1akPc_ok {B pw : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hP : P[pw]? = some h2q3k1akPowBody) (m L i c r : ℕ) (hLB : 2^L ≤ B) (h1B : 1 ≤ B) (h2B : 2 ≤ B)
    (s : SlSt) (a0 : s.ρ 0 = m) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a3 : s.ρ 3 = c) (a4 : s.ρ 4 = r) (hi : i < L) (hI : h2q3k1akPcInv m L i c r) :
    smOk h2q3k1akPcE lim P d B (h2q3k1akPcBody pw) s := by
  obtain ⟨-, hr, hci⟩ := hI
  have hp1 : 2^(L-i) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hp2 : 2^(L-1-i) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hq0 : 0 < 2^(L-1-i) := by positivity
  have hcall : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P pw (d+1) [2, ((L-1-i : ℕ) : ℤ)] s.μ r0
      (20*(L-1-i)+40) (fun ret μ' r' => ret = 2^(L-1-i) ∧ μ' = s.μ ∧ s.r ⊆ r') := by
    intro r0 hr0
    have h := h2q3k1akPow_imeets (d := d+1) (P := P) h2q3k1akPcE hB hP 2 (L-1-i) s.μ r0
      (fun t ht => le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) (hp2.trans hLB)) h1B
      (le_trans (by exact_mod_cast (by omega : L-1-i ≤ B)) hB)
    refine (h.mono le_rfl ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1]; push_cast; rfl, h2, hr0.trans h3⟩
  by_cases hc : 2^(L-1-i) ≤ r
  · simp [smOk, h2q3k1akPcBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4,
      h2q3k1akPcE, Function.update_apply, hc]
    exact ⟨⟨⟨h1B, by omega, by omega⟩, by omega, by omega⟩, ⟨h2B, hd, hcall⟩,
      ⟨⟨h1B, by omega⟩, h1B, by omega⟩, ⟨h1B, by omega⟩, by omega⟩
  · simp [smOk, h2q3k1akPcBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4,
      h2q3k1akPcE, Function.update_apply, hc]
    exact ⟨⟨⟨h1B, by omega, by omega⟩, by omega, by omega⟩, ⟨h2B, hd, hcall⟩, h1B, by omega⟩

theorem h2q3k1akPc_cost (pw : ℕ) (s : SlSt) (L i r : ℕ) (a1 : s.ρ 1 = L)
    (a2 : s.ρ 2 = i) (a4 : s.ρ 4 = r) (hi : i < L) :
    smCost h2q3k1akPcE (h2q3k1akPcBody pw) s ≤ 20*L+100 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akPcBody, Sm.step, slEv, a1, a2, a4,
    h2q3k1akPcE, Function.update_apply]
  omega

theorem h2q3k1akPc_imeets {B p pw : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hp : P[p]? = some (h2q3k1akPcProc pw)) (hP : P[pw]? = some h2q3k1akPowBody)
    (m L : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hm : m < 2^L) (hLB : 2^L ≤ B) (h2B : 2 ≤ B)
    (hn : (L : ℤ) ≤ lim.word) :
    IMeets lim P p d [(m : ℤ), (L : ℤ)] μ r0 (60*(L+1)^2)
      fun ret μ' r' => ret = ((h2q3k1abPc m : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akPc_iter pw m L μ r0 hm
  have h1B : 1 ≤ B := by omega
  have hL : L < 2^L := Nat.lt_two_pow_self
  refine (m3proc3_imeets (d := d) h2q3k1akPcE hB [.set 3 (k 0), .set 4 (v 0)] [.set 0 (v 3)]
    (h2q3k1akPcBody pw) 2 (v 1) L [m, L] μ r0 hp ?_ ?_ ?_ ?_ ?_ hn).mono ?_ ?_
  · simp only [smOk, Sm.ok, slRok, and_true]; omega
  · simp [h2q3k1akPcBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j = s at *
    simp [slRok, slEv, a1]
  · intro j hj
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj.le
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j = s at *
    exact h2q3k1akPc_ok hB hd hP m L j _ _ hLB h1B h2B s a0 a1 a2 rfl rfl hj hI
  · simp only [smOk, Sm.ok, slRok, and_true, trivial]
  · have hc : ∀ j ∈ Finset.range L, (1 + smCost h2q3k1akPcE (h2q3k1akPcBody pw)
        (smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
          (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j) + 7) ≤ 20*L+108 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit j hj'.le
      simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
      have := h2q3k1akPc_cost pw (smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
          (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) j) L j _ a1 a2 rfl hj'
      omega
    have hs := Finset.sum_le_card_nsmul _ _ _ hc
    simp only [Finset.card_range, smul_eq_mul] at hs
    simp only [m3cost, smCost, Sm.cost, Expr.cost, Cn.cost]
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, hI, hm', hr⟩ := hit L le_rfl
    simp only [h2q3k1akPcS] at a0 a1 a2 hI hm' hr
    unfold m3fin at h1 h2 h3
    generalize smIter h2q3k1akPcE (h2q3k1akPcBody pw) 2
      (smRun h2q3k1akPcE [.set 3 (k 0), .set 4 (v 0)] (m3init [m, L] μ r0)) L = s at *
    obtain ⟨hc, hr0, -⟩ := hI
    have : s.ρ 4 = 0 := by simp at hr0; omega
    simp [smRun, Sm.step, slEv] at h1 h2 h3
    refine ⟨by rw [h1]; simp; rw [this] at hc; simpa [h2q3k1abPc_zero] using hc, h2.trans hm', ?_⟩
    rw [← hr]; exact h3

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
# H2 / Q3, bank F1a `top`, `key`: the good-table sum `gsum(gt, L, M, dummy)`

Frame `[gt, L, M, dummy, j, g, N, c, a, x]`. `N = 2^L` (a `pow` call); for each mask `j < N`
the popcount `c` (a `pcm` call); the table cell `gt+j` is read only if `c = M` (otherwise the
read goes to the cell `dummy`, which holds a nonnegative value); `g += cell` only if `c = M`.
Returns `g = #{j < N : pc j = M ∧ cell j = 1}` (the table is `0/1` at weight-`M` masks).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of `gsum`: `pcm` at `pcA`, the power otherwise. -/
def h2q3k1akGE (pcA : ℕ) : SmEnv where
  O p vals _ := if p = pcA then h2q3k1abPc (vals.getD 0 0) else vals.getD 0 0 ^ vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = pcA then 60*(vals.getD 1 0+1)^2 else 20*vals.getD 1 0+40

def h2q3k1akGPre (pwA : ℕ) : List Sm := [.call pwA [k 2, v 1] 6, .set 5 (k 0)]

def h2q3k1akGBody (pcA : ℕ) : List Sm :=
  [.call pcA [v 4, v 1] 7, .set 8 (v 3), .cset (.eq (v 7) (v 2)) 8 (v 0 +' v 4), .ld 9 (v 8),
   .cset (.eq (v 7) (v 2)) 5 (v 5 +' v 9)]

def h2q3k1akGProc (pwA pcA : ℕ) : Stmt :=
  smStmt (h2q3k1akGPre pwA) ;; (Stmt.for 4 (v 6) (smStmt (h2q3k1akGBody pcA)) ;; smStmt [.set 0 (v 5)])

/-- The facts about the table the scan needs. -/
structure H2q3k1akGHyp (M L gt dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (space : ℕ) : Prop where
  h01 : ∀ m < 2^L, h2q3k1abPc m = M → μ (gt+m) = 0 ∨ μ (gt+m) = 1
  hlive : ∀ m < 2^L, h2q3k1abPc m = M → ((gt+m : ℕ) : ℤ) ∈ r0
  hsp : gt+2^L ≤ space
  hdl : (dummy : ℤ) ∈ r0
  hdn : 0 ≤ μ dummy
  hds : dummy < space

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akG_body_run (pcA : ℕ) (s : SlSt) (gt L M dummy j g : ℕ)
    (a0 : s.ρ 0 = gt) (a1 : s.ρ 1 = L) (a2 : s.ρ 2 = M) (a3 : s.ρ 3 = dummy) (a4 : s.ρ 4 = j)
    (a5 : s.ρ 5 = g) :
    smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA) s = ⟨fun x => if x = 5 then
      (if h2q3k1abPc j = M then g+(s.μ (gt+j)).toNat else g) else if x = 9 then
      (s.μ (if h2q3k1abPc j = M then gt+j else dummy)).toNat else if x = 8 then
      (if h2q3k1abPc j = M then gt+j else dummy) else if x = 7 then h2q3k1abPc j else s.ρ x,
      s.μ, s.r⟩ := by
  by_cases hc : h2q3k1abPc j = M
  · simp [smRun, h2q3k1akGBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, a5, h2q3k1akGE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)
  · simp [smRun, h2q3k1akGBody, Sm.step, slEv, Cn.b, a0, a1, a2, a3, a4, a5, h2q3k1akGE, hc]
    funext x
    simp only [Function.update_apply]
    try (split_ifs <;> simp_all)

theorem h2q3k1akG_sg_succ (M gt j : ℕ) (μ : ℕ → ℤ)
    (h : h2q3k1abPc j = M → μ (gt+j) = 0 ∨ μ (gt+j) = 1) :
    (h2q3k1abSg M μ gt (j+1)).length =
      (h2q3k1abSg M μ gt j).length + (if h2q3k1abPc j = M then (μ (gt+j)).toNat else 0) := by
  classical
  unfold h2q3k1abSg
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  by_cases hc : h2q3k1abPc j = M
  · rcases h hc with h0 | h1
    · simp [h2q3k1abGd, hc, h0]
    · simp [h2q3k1abGd, hc, h1]
  · simp [h2q3k1abGd, hc]

/-- The state after `j` rounds. -/
def h2q3k1akGS (pwA pcA gt L M dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) : SlSt :=
  smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
    (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j

theorem h2q3k1akG_iter (pwA pcA gt L M dummy : ℕ) (hne : pwA ≠ pcA) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (H : ∀ m < 2^L, h2q3k1abPc m = M → μ (gt+m) = 0 ∨ μ (gt+m) = 1) :
    ∀ j ≤ 2^L, (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 0 = gt ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 1 = L ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 2 = M ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 3 = dummy ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 4 = j ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 5 = (h2q3k1abSg M μ gt j).length ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).ρ 6 = 2^L ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).μ = μ ∧
      (h2q3k1akGS pwA pcA gt L M dummy μ r0 j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [h2q3k1akGS, smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1akGPre,
      h2q3k1akGE, hne, h2q3k1abSg]
  | succ j ih =>
    intro hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := ih (by omega)
    have hS : h2q3k1akGS pwA pcA gt L M dummy μ r0 (j+1) =
        { smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA) (h2q3k1akGS pwA pcA gt L M dummy μ r0 j) with
          ρ := Function.update (smRun (h2q3k1akGE pcA) (h2q3k1akGBody pcA)
            (h2q3k1akGS pwA pcA gt L M dummy μ r0 j)).ρ 4 (j+1) } := rfl
    rw [hS, h2q3k1akG_body_run pcA _ gt L M dummy j _ a0 a1 a2 a3 a4 a5]
    have hsg := h2q3k1akG_sg_succ M gt j μ (H j (by omega))
    simp [Function.update_apply, hm, hr, a0, a1, a2, a3, a6, hsg]
    split_ifs <;> rfl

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
# H2 / Q3, bank F1a `top`, `key`: `gsum`, the side conditions and the contract
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3k1akG_ok {B pwA pcA : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hPc : P[pcA]? = some (h2q3k1akPcProc pwA)) (hPw : P[pwA]? = some h2q3k1akPowBody)
    (gt L M dummy j g : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hj : j < 2^L) (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B) (hLw : (L : ℤ) ≤ lim.word)
    (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) (hg : g ≤ j)
    (s : SlSt) (a0 : s.ρ 0 = gt) (a1 : s.ρ 1 = L) (a2 : s.ρ 2 = M) (a3 : s.ρ 3 = dummy)
    (a4 : s.ρ 4 = j) (a5 : s.ρ 5 = g) (hm : s.μ = μ) (hr : s.r = r0) :
    smOk (h2q3k1akGE pcA) lim P d B (h2q3k1akGBody pcA) s := by
  have hcall : ∀ r1 : Set ℤ, s.r ⊆ r1 → IMeets lim P pcA (d+1) [(j : ℤ), (L : ℤ)] s.μ r1
      (60*(L+1)^2) (fun ret μ' r' => ret = ((h2q3k1abPc j : ℕ) : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') := by
    intro r1 hr1
    have h := h2q3k1akPc_imeets (d := d+1) (P := P) hB hd hPc hPw j L s.μ r1 hj hLB h2B hLw
    refine (h.mono le_rfl ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr1.trans h3⟩
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hspace := hH.hsp
  have hdn := hH.hdn
  have hdl := hH.hdl
  have hds := hH.hds
  by_cases hc : h2q3k1abPc j = M
  · have hn1 := hH.h01 j hj hc
    have hl := hH.hlive j hj hc
    simp [smOk, h2q3k1akGBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4, a5,
      h2q3k1akGE, Function.update_apply, hc, hm, hr]
    rw [hc] at hcall
    rw [hm, hr] at hcall
    refine ⟨⟨by omega, fun r1 hr1 => ?_⟩, by omega, ⟨by omega, by push_cast at hl; exact hl, ?_⟩, ?_⟩
    · have := hcall r1 hr1
      exact this
    · rcases hn1 with h | h <;> rw [h] <;> norm_num
    · rcases hn1 with h | h <;> rw [h] <;> simp <;> omega
  · simp [smOk, h2q3k1akGBody, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, a0, a1, a2, a3, a4, a5,
      h2q3k1akGE, Function.update_apply, hc, hm, hr]
    rw [hm, hr] at hcall
    exact ⟨⟨by omega, fun r1 hr1 => hcall r1 hr1⟩, hds, hdl, hdn⟩

theorem h2q3k1akG_cost (pcA : ℕ) (s : SlSt) (L j : ℕ) (a1 : s.ρ 1 = L) (a4 : s.ρ 4 = j) :
    smCost (h2q3k1akGE pcA) (h2q3k1akGBody pcA) s ≤ 60*(L+1)^2+60 := by
  simp [smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akGBody, Sm.step, slEv, a1, a4, h2q3k1akGE,
    Function.update_apply]
  omega

theorem h2q3k1akG_imeets {B p pwA pcA : ℕ} (hB : (B : ℤ) ≤ lim.word) (hd : d+1 < lim.depth)
    (hne : pwA ≠ pcA) (hp : P[p]? = some (h2q3k1akGProc pwA pcA))
    (hPc : P[pcA]? = some (h2q3k1akPcProc pwA)) (hPw : P[pwA]? = some h2q3k1akPowBody)
    (gt L M dummy : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B)
    (hLw : (L : ℤ) ≤ lim.word) (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) :
    IMeets lim P p d [(gt : ℤ), (L : ℤ), (M : ℤ), (dummy : ℤ)] μ r0
      (2^L*(60*(L+1)^2+70)+20*L+100)
      fun ret μ' r' => ret = ((h2q3k1abSg M μ gt (2^L)).length : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1akG_iter pwA pcA gt L M dummy hne μ r0 hH.h01
  have h1B : 1 ≤ B := by omega
  have hL : L < 2^L := Nat.lt_two_pow_self
  have hpow : ∀ r1 : Set ℤ, r0 ⊆ r1 → IMeets lim P pwA (d+1) [2, (L : ℤ)] μ r1 (20*L+40)
      (fun ret μ' r' => ret = ((2^L : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r') := by
    intro r1 hr1
    have h := h2q3k1akPow_imeets (d := d+1) (P := P) (h2q3k1akGE pcA) hB hPw 2 L μ r1
      (fun t ht => le_trans (Nat.pow_le_pow_right (by norm_num) ht) hLB) h1B hLw
    refine h.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1], h2, hr1.trans h3⟩
  refine (m3proc3_imeets (d := d) (h2q3k1akGE pcA) hB (h2q3k1akGPre pwA) [.set 0 (v 5)]
    (h2q3k1akGBody pcA) 4 (v 6) (2^L) [gt, L, M, dummy] μ r0 hp ?_ ?_ ?_ ?_ ?_ (le_trans (by exact_mod_cast hLB) hB)).mono ?_ ?_
  · simp [smOk, h2q3k1akGPre, Sm.ok, Sm.step, slRok, slEv, m3init, h2q3k1akGE, hne]
    refine ⟨h2B, by omega, fun r1 hr1 => (hpow r1 hr1).mono le_rfl (fun ret μ' r' h => ⟨?_, h.2⟩)⟩
    rw [h.1]; push_cast; rfl
  · simp [h2q3k1akGBody, Sm.dest]
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj
    simp only [slRok, slEv, true_and]
    exact a6
  · intro j hj
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj.le
    have hg : (h2q3k1abSg M μ gt j).length ≤ j := by
      unfold h2q3k1abSg
      exact (List.length_filter_le _ _).trans (by simp)
    exact h2q3k1akG_ok hB hd hPc hPw gt L M dummy j _ μ r0 hj hLB hgt h2B hLw hH hg _ a0 a1 a2 a3 a4
      a5 hm hr
  · simp [smOk, Sm.ok, slRok]
  · have hc : ∀ j ∈ Finset.range (2^L), (1 + smCost (h2q3k1akGE pcA) (h2q3k1akGBody pcA)
        (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j) + 7) ≤
        60*(L+1)^2+68 := by
      intro j hj
      have hj' := Finset.mem_range.mp hj
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit j hj'.le
      have := h2q3k1akG_cost pcA (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) j) L j a1 a4
      omega
    have hs := Finset.sum_le_card_nsmul _ _ _ hc
    simp only [Finset.card_range, smul_eq_mul] at hs
    have hpre : smCost (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0) ≤ 20*L+60 := by
      simp [smCost, Sm.cost, Expr.cost, h2q3k1akGPre, Sm.step, slEv, m3init, h2q3k1akGE, hne]
      omega
    have hpo : ∀ s, smCost (h2q3k1akGE pcA) [.set 0 (v 5)] s ≤ 5 := by
      intro s; simp [smCost, Sm.cost, Expr.cost]
    have := hpo (smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
          (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) (2^L))
    unfold m3cost
    simp only [Expr.cost]
    nlinarith
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨a0, a1, a2, a3, a4, a5, a6, hm, hr⟩ := hit (2^L) le_rfl
    unfold m3fin at h1 h2 h3
    simp only [h2q3k1akGS] at a5 hm hr
    generalize smIter (h2q3k1akGE pcA) (h2q3k1akGBody pcA) 4
      (smRun (h2q3k1akGE pcA) (h2q3k1akGPre pwA) (m3init [gt, L, M, dummy] μ r0)) (2^L) = s at *
    simp [smRun, Sm.step, slEv, a5] at h1 h2 h3
    exact ⟨h1, h2.trans hm, by rw [← hr]; exact h3⟩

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
# H2 / Q3, bank F1a `top`, `key`: the cells the key reads

`rw = mem(r₀+1)`, `r₁ = mem(rw+1)`, `ctx = mem(r₁+1)`, `red = mem(r₁+2)`, `n = mem ctx`,
`p = mem(ctx+6)`, `dsc = mem(rw+2)`, `S = mem dsc`, `M = mem(r₀+7)`, `b = mem(r₀+9)`, and the
reduced target `mem(red+t) = res t`, all below `oc`, live.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_reads {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {d : ℕ} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
    {o : H2Q3KObj x hp} {oc : ℕ}
    (h : H2Q3K1aPre Q ps lim d hn source plan b hb mem₀ mem live₀ live o oc) :
    ∃ ctx red : ℕ, mem (o.r₁+1) = ctx ∧ mem (o.r₁+2) = red ∧ mem (o.rw+1) = o.r₁ ∧
      mem ctx = x.n ∧ mem (ctx+6) = x.p ∧
      ((o.rw+1 : ℕ) : ℤ) ∈ live ∧ ((o.r₁+1 : ℕ) : ℤ) ∈ live ∧ ((o.r₁+2 : ℕ) : ℤ) ∈ live ∧
      (ctx : ℤ) ∈ live ∧ ((ctx+6 : ℕ) : ℤ) ∈ live ∧
      o.rw+1 < oc ∧ o.r₁+2 < oc ∧ ctx+6 < oc ∧
      ∀ t < x.n*x.n, mem (red+t) = ((h2q3wpRes x source t : ℕ) : ℤ) ∧ ((red+t : ℕ) : ℤ) ∈ live ∧
        red+t < oc ∧ h2q3wpRes x source t < oracleUnitSide x.p*oracleUnitSide x.p := by
  obtain ⟨hRec, hStd, hd, hfr, hsp, hW, hlow, hlive⟩ := h
  have hrf := h2q3k1bl_rec_facts hRec
  obtain ⟨-, -, -, -, -, g6, g7, g8, -⟩ := hrf
  obtain ⟨hSeg, hSp, hfrw, hr09, hWords, hRep, hStat⟩ := hRec
  obtain ⟨hSegW, hSpW, hfr₁, hrw5, hRed, hDN, -⟩ := hWords
  have tr : ∀ y < oc, ∀ c : ℤ, mem₀ y = c → mem y = c := fun y hy c h => by rw [hlow y hy]; exact h
  obtain ⟨ctx, red, hSegR, hSpanR, hctx, hr3, ⟨fr0, stop, hPI⟩, hRedAt⟩ := hRed
  obtain ⟨⟨hIn, -, -, hFree⟩, -, hstop, hCtx, hCtxL, -⟩ := hPI
  have m1 : mem₀ (o.r₁+1) = ctx := by simpa using hSegR 1 (by simp)
  have m2 : mem₀ (o.r₁+2) = red := by simpa using hSegR 2 (by simp)
  have m3 : mem₀ (o.rw+1) = o.r₁ := by simpa using hSegW 1 (by simp)
  have l1 : ((o.r₁+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpanR 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have l2 : ((o.r₁+2 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpanR 2 (by norm_num) (by norm_num); push_cast; simpa using this
  have l3 : ((o.rw+1 : ℕ) : ℤ) ∈ live₀ := by
    have := hSpW 1 (by norm_num) (by norm_num); push_cast; simpa using this
  have lc : ∀ i < 14, ((ctx+i : ℕ) : ℤ) ∈ live₀ := fun i hi => by
    have := hCtxL i (by positivity) (by exact_mod_cast hi); push_cast; simpa using this
  have c0 : mem₀ ctx = (x.n : ℤ) := by
    have := hCtx 0 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  have c6 : mem₀ (ctx+6) = (x.p : ℤ) := by
    have := hCtx 6 (by simp [passContext,slabArgVals,foldedScratchOracleTask])
    simpa [passContext,slabArgVals,foldedScratchOracleTask] using this
  obtain ⟨hR1, hR2, hR3⟩ := hRedAt
  obtain ⟨hs1, hs2, hs3, hs4⟩ := oracleUnitSide_bounds hp
  have hrw : o.rw+5 ≤ o.r₀ := hrw5.trans hfrw
  have hr1' : o.r₁+3 ≤ o.fr₁ := hr3
  have hfr1 : o.fr₁ ≤ o.rw := hfr₁
  have hocr : o.r₀+10 ≤ oc := by omega
  refine ⟨ctx, red, tr _ (by omega) _ m1, tr _ (by omega) _ m2, tr _ (by omega) _ m3,
    tr _ (by omega) _ c0, tr _ (by omega) _ c6, hlive l3, hlive l1, hlive l2,
    hlive (by simpa using lc 0 (by norm_num)), hlive (by simpa using lc 6 (by norm_num)),
    by omega, by omega, by omega, ?_⟩
  intro t ht
  have hi : t/x.n < x.n := (Nat.div_lt_iff_lt_mul hn).2 ht
  have hj : t%x.n < x.n := Nat.mod_lt _ hn
  have hh := hR3 0 ⟨t/x.n, hi⟩ ⟨t%x.n, hj⟩
  simp only [Fin.val_zero, zero_mul, Nat.zero_add] at hh
  have hm : h2Q3Mat x 0 = x.ab := rfl
  have e : x.ab+t/x.n*x.n+t%x.n = x.ab+t := by have := Nat.div_add_mod' t x.n; omega
  have e' : red+0+t/x.n*x.n+t%x.n = red+t := by have := Nat.div_add_mod' t x.n; omega
  rw [hm, e, e'] at hh
  have hnn0 : 0 ≤ source (x.ab+t) % (x.p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have hlt : source (x.ab+t) % (x.p : ℤ) < x.p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  have hres : ((h2q3wpRes x source t : ℕ) : ℤ) = source (x.ab+t) % (x.p : ℤ) :=
    Int.toNat_of_nonneg hnn0
  have h3 : t < x.n*x.n := ht
  have hredlt : red+t < o.fr₁ := by omega
  refine ⟨tr _ (by omega) _ (by rw [hres]; exact hh), hlive ?_, by omega, ?_⟩
  · have h1 : (t : ℤ) < x.n*x.n := by exact_mod_cast ht
    have h2 : (0 : ℤ) ≤ x.n*x.n := by positivity
    have := hR2 (t : ℤ) (by positivity) (by push_cast; linarith)
    push_cast; simpa using this
  · have : ((h2q3wpRes x source t : ℕ) : ℤ) < x.p := by rw [hres]; exact hlt
    have : h2q3wpRes x source t < x.p := by exact_mod_cast this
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
# H2 / Q3, bank F1a `top`, `key`: the code

Locals `0 r₀, 1 z, 2 side, 3 oc`, then
`4 rw, 5 r₁, 6 ctx, 7 red, 8 n, 9 p, 10 dsc, 11 S, 12 M, 13 n², 14 S+1, 15 z+1, 16 c, 17 m, 18 q,
19 slab, 20 t, 21 a, 22 side, 23 res, 24 rq, 25 rr, 26 tq, 27 tr, 28 ℓ, 29 r, 30 idx, 31 L, 32 gt,
33 g, 34 k, 35 4^k, 36 width, 37 idx+1, 38 c', 39 m', 40 bandNo, 41 b`.
The library at `a`: body, `clog₄` (`a+1`), `div` (`a+2`), `pow` (`a+3`), `half` (`a+4`),
`gsum` (`a+5`), `pcm` (`a+6`). The whole key never writes outside `[oc+5, oc+8)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The oracles of the calls: `clog₄` `a+1`, `div` `a+2`, `pow` `a+3`, `half` `a+4`, `gsum` `a+5`. -/
def h2q3k1akE (a : ℕ) : SmEnv where
  O p vals μ := if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 ^ vals.getD 1 0
    else if p = a+4 then vals.getD 0 0 / 2
    else (h2q3k1abSg (vals.getD 2 0) μ (vals.getD 0 0) (2^(vals.getD 1 0))).length
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 20*vals.getD 1 0+40
    else if p = a+4 then 60*(vals.getD 0 0 / 2)+40
    else 2^(vals.getD 1 0)*(60*(vals.getD 1 0+1)^2+70)+20*vals.getD 1 0+100

def h2q3k1akS1 : List Sm :=
  [.ld 4 (v 0 +' k 1), .ld 5 (v 4 +' k 1), .ld 6 (v 5 +' k 1), .ld 7 (v 5 +' k 2),
   .ld 8 (v 6), .ld 9 (v 6 +' k 6), .ld 10 (v 4 +' k 2), .ld 11 (v 10), .ld 12 (v 0 +' k 7),
   .set 13 (v 8 *' v 8), .set 14 (v 11 +' k 1)]

def h2q3k1akS2 (a : ℕ) : List Sm :=
  [.set 15 (v 1 +' k 1), .call (a+1) [k 1, v 15] 16, .set 17 (v 16 +' v 16),
   .call (a+2) [v 1, v 14, v 17] 18, .call (a+2) [v 18, v 13, v 17] 19,
   .set 20 (v 18 -' (v 19 *' v 13)), .call (a+1) [k 1, v 9] 21, .call (a+3) [k 2, v 21] 22,
   .ld 23 (v 7 +' v 20), .call (a+2) [v 23, v 22, v 21] 24, .set 25 (v 23 -' (v 24 *' v 22)),
   .call (a+2) [v 20, v 8, v 17] 26, .set 27 (v 20 -' (v 26 *' v 8)),
   .set 28 (v 25 +' (v 22 *' v 27)), .set 29 (v 24 +' (v 22 *' v 26)),
   .set 30 (v 28), .cset (.eq (v 2) (k 1)) 30 (v 29)]

def h2q3k1akS3 (a : ℕ) : List Sm :=
  [.call (a+4) [v 11] 31,
   .set 32 ((v 3 +' (k 16 *' ((v 11 +' k 8) *' (v 11 +' k 8)))) +' (v 31 *' v 31)),
   .call (a+5) [v 32, v 31, v 12, v 0] 33, .set 34 (v 31 -' v 12),
   .call (a+3) [k 4, v 34] 35, .set 36 (v 33 *' v 35)]

def h2q3k1akS4 (a : ℕ) : List Sm :=
  [.set 37 (v 30 +' k 1), .call (a+1) [k 1, v 37] 38, .set 39 (v 38 +' v 38),
   .call (a+2) [v 30, v 36, v 39] 40, .ld 41 (v 0 +' k 9),
   .st (v 3 +' k 5) (v 19), .st (v 3 +' k 6) (v 40), .st (v 3 +' k 7) (v 41)]

def h2q3k1akSm (a : ℕ) : List Sm := h2q3k1akS1 ++ h2q3k1akS2 a ++ h2q3k1akS3 a ++ h2q3k1akS4 a

def h2q3k1akBody (a : ℕ) : Stmt := smStmt (h2q3k1akSm a)

/-- The library at `a`. -/
def h2q3k1akLib (a : ℕ) : Program :=
  [h2q3k1akBody a, pcClog4Body, h2q3sDivBody, h2q3k1akPowBody, h2q3k1lHalf,
   h2q3k1akGProc (a+3) (a+6), h2q3k1akPcProc (a+3)]

theorem h2q3k1akLib_get {P : Program} {a : ℕ} (h : Installed P a (h2q3k1akLib a)) :
    P[a]? = some (h2q3k1akBody a) ∧ P[a+1]? = some pcClog4Body ∧ P[a+2]? = some h2q3sDivBody ∧
    P[a+3]? = some h2q3k1akPowBody ∧ P[a+4]? = some h2q3k1lHalf ∧
    P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)) ∧ P[a+6]? = some (h2q3k1akPcProc (a+3)) :=
  ⟨by simpa [h2q3k1akLib] using h 0 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 1 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 2 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 3 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 4 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 5 (by simp [h2q3k1akLib]),
   by simpa [h2q3k1akLib] using h 6 (by simp [h2q3k1akLib])⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the registers after the first two segments
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akE_O (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1akE a).O p vals μ = if p = a+1 then Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)
    else if p = a+2 then vals.getD 0 0 / vals.getD 1 0
    else if p = a+3 then vals.getD 0 0 ^ vals.getD 1 0
    else if p = a+4 then vals.getD 0 0 / 2
    else (h2q3k1abSg (vals.getD 2 0) μ (vals.getD 0 0) (2^(vals.getD 1 0))).length := rfl

theorem h2q3k1akE_Tc (a p : ℕ) (vals : List ℕ) :
    (h2q3k1akE a).Tc p vals = if p = a+1 then 12*Nat.clog 4 (vals.getD 0 0*vals.getD 1 0)+20
    else if p = a+2 then 40*(vals.getD 2 0+1)
    else if p = a+3 then 20*vals.getD 1 0+40
    else if p = a+4 then 60*(vals.getD 0 0 / 2)+40
    else 2^(vals.getD 1 0)*(60*(vals.getD 1 0+1)^2+70)+20*vals.getD 1 0+100 := rfl

theorem h2q3k1akE_Mf (a p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1akE a).Mf p vals μ = μ := rfl

theorem h2q3k1akE_Rf (a p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1akE a).Rf p vals r = r := rfl

/-- The state after the first segment. -/
theorem h2q3k1akS1_run (a r0 z side oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M) :
    let s := smRun (h2q3k1akE a) h2q3k1akS1 (m3init [r0, z, side, oc] μ r)
    s.ρ 0 = r0 ∧ s.ρ 1 = z ∧ s.ρ 2 = side ∧ s.ρ 3 = oc ∧ s.ρ 4 = rw ∧ s.ρ 5 = r1 ∧ s.ρ 6 = ctx ∧
    s.ρ 7 = red ∧ s.ρ 8 = n ∧ s.ρ 9 = p ∧ s.ρ 10 = dsc ∧ s.ρ 11 = S ∧ s.ρ 12 = M ∧
    s.ρ 13 = n*n ∧ s.ρ 14 = S+1 ∧ s.μ = μ ∧ s.r = r := by
  simp [smRun, h2q3k1akS1, Sm.step, slEv, m3init, Function.update_apply, m1, m2, m3, m4, m5, m6,
    m7, m8, m9]

/-- The state after the second segment. -/
theorem h2q3k1akS2_run (a z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS2 a) s
    s'.ρ 1 = z ∧ s'.ρ 2 = f ∧ s'.ρ 3 = s.ρ 3 ∧ s'.ρ 0 = s.ρ 0 ∧ s'.ρ 7 = red ∧ s'.ρ 8 = n ∧
    s'.ρ 9 = p ∧ s'.ρ 11 = s.ρ 11 ∧ s'.ρ 12 = s.ρ 12 ∧ s'.ρ 13 = n*n ∧ s'.ρ 14 = S+1 ∧
    s'.ρ 16 = c ∧ s'.ρ 17 = c+c ∧ s'.ρ 18 = q ∧ s'.ρ 19 = slab ∧ s'.ρ 20 = t ∧ s'.ρ 21 = aa ∧
    s'.ρ 22 = sd ∧ s'.ρ 23 = res ∧ s'.ρ 24 = rq ∧ s'.ρ 25 = rr ∧ s'.ρ 26 = tq ∧ s'.ρ 27 = tr ∧
    s'.ρ 28 = rr+sd*tr ∧ s'.ρ 29 = rq+sd*tq ∧
    s'.ρ 30 = (if f = 1 then rq+sd*tq else rr+sd*tr) ∧ s'.μ = s.μ ∧ s'.r = s.r := by
  subst hc hq hslab ht haa hsd hrq hrr htq htr
  by_cases hf : f = 1 <;>
  simp [hf, smRun, h2q3k1akS2, Sm.step, slEv, Cn.b, Function.update_apply, a1, a2, a7, a8, a9, a13,
    a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hres]

/-- The state after the third segment. -/
theorem h2q3k1akS3_run (a oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M) (a0 : s.ρ 0 = s.ρ 0)
    (hL : L = S/2) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS3 a) s
    (∀ x, x ≠ 31 → x ≠ 32 → x ≠ 33 → x ≠ 34 → x ≠ 35 → x ≠ 36 → s'.ρ x = s.ρ x) ∧
    s'.ρ 31 = L ∧ s'.ρ 32 = gt ∧ s'.ρ 33 = g ∧ s'.ρ 34 = k ∧ s'.ρ 35 = p4 ∧ s'.ρ 36 = w ∧
    s'.μ = s.μ ∧ s'.r = s.r := by
  subst hL hgt hg hk hp4 hw
  refine ⟨fun x h1 h2 h3 h4 h5 h6 => ?_, ?_⟩
  · simp [smRun, h2q3k1akS3, Sm.step, slEv, Function.update_apply, h1, h2, h3, h4, h5, h6]
  · simp [smRun, h2q3k1akS3, Sm.step, slEv, Function.update_apply, a3, a11, a12,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]

/-- The state after the fourth segment. -/
theorem h2q3k1akS4_run (a r0 oc b : ℕ) (s : SlSt) (idx width slab bn : ℕ)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hb : s.μ (r0+9) = b)
    (hbn : bn = idx/width) :
    let s' := smRun (h2q3k1akE a) (h2q3k1akS4 a) s
    s'.μ = (fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
      else if y = oc+5 then (slab : ℤ) else s.μ y) ∧
    s'.r = insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) s.r)) := by
  subst hbn
  refine ⟨?_, ?_⟩
  · funext y
    simp [smRun, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19, a30, a36, hb,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]
  · simp [smRun, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19, a30, a36, hb,
      h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the call helpers and the second segment is `smOk`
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

section

variable {lim : Limits} {P : Program} {d a : ℕ}

theorem h2q3k1ak_divcall (hStd : Std lim) (hPd : P[a+2]? = some h2q3sDivBody) (N D m Q : ℕ) (hQ : Q = N/D)
    (hD : 1 ≤ D) (hN : N < D*2^m) (hw : ((2*(D*2^m) : ℕ) : ℤ) ≤ lim.word) (hm : (m : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+2) (d+1) [(N : ℤ), (D : ℤ), (m : ℤ)] μ r0
      ((h2q3k1akE a).Tc (a+2) [N, D, m]) (fun ret μ' r' => ret = (Q : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hQ
  have h := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := a+2) (N := N) (D := D) (m := m)
    (μ := μ) (r := r0) hStd hD hPd hN hw hm
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans (by rw [h3])⟩

theorem h2q3k1ak_clogcall {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hPc : P[a+1]? = some pcClog4Body) (u C : ℕ) (hC : C = Nat.clog 4 u)
    (h4u : 4^(Nat.clog 4 u) ≤ B) (h4B : 4 ≤ B) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+1) (d+1) [1, (u : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+1) [1, u])
      (fun ret μ' r' => ret = (C : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hC
  have h := l2_clog_imeets (lim := lim) (P := P) (d := d+1) (p := a+1) (s := 1) (q := u) (B := B)
    (μ := μ) (r := r0) hPc hB (by simpa using h4u) h4B
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by simpa using h1, h2, hr.trans h3⟩

theorem h2q3k1ak_powcall {B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (b e R : ℕ) (hR : R = b^e) (hpw : ∀ j ≤ e, b^j ≤ B) (h1B : 1 ≤ B) (he : (e : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+3) (d+1) [(b : ℤ), (e : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+3) [b, e])
      (fun ret μ' r' => ret = (R : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hR
  have h := h2q3k1akPow_imeets (d := d+1) (P := P) (h2q3k1akE a) hB hPp b e μ r0 hpw h1B he
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans h3⟩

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
# H2 / Q3, bank F1a `top`, `key`: the second segment is `smOk`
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

theorem h2q3k1akS2_ok {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPp : P[a+3]? = some h2q3k1akPowBody)
    (z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hn1 : 1 ≤ n) (hz1 : z+1 ≤ B) (h4B : 4 ≤ B) (hc4 : 4^c ≤ B) (hcc : c+c ≤ B)
    (hzm : z < 2^(c+c)) (hS1 : 1 ≤ S+1)
    (hdw1 : ((2*((S+1)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw2 : ((2*((n*n)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw3 : ((2*(n*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw4 : ((2*(sd*2^aa) : ℕ) : ℤ) ≤ lim.word)
    (hresv : t < n*n → (red+t < lim.space ∧ ((red+t : ℕ) : ℤ) ∈ s.r ∧ red+t ≤ B))
    (hresn : t < n*n → 0 ≤ s.μ (red+t)) (hresl : res < sd*sd)
    (hpB : 4^aa ≤ B) (hnnB : n*n ≤ B) (hsdn : sd ≤ n)
    (haB : aa ≤ B) (hpow : ∀ j ≤ aa, 2^j ≤ B) (hpw : ((aa : ℕ) : ℤ) ≤ lim.word) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS2 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hqz : q ≤ z := by rw [hq]; exact Nat.div_le_self _ _
  have hn0 : 0 < n := hn1
  have hnn0 : 0 < n*n := Nat.mul_pos hn0 hn0
  have hqm : slab*(n*n) ≤ q := by rw [hslab]; exact Nat.div_mul_le_self _ _
  have htle : t ≤ q := by omega
  have htlt : t < n*n := by
    rw [ht, hslab]; have := Nat.mod_add_div q (n*n)
    have h2 : (n*n)*(q/(n*n)) = q/(n*n)*(n*n) := Nat.mul_comm _ _
    have := Nat.mod_lt q hnn0
    omega
  have htqn : tq < n := by
    rw [htq]; exact (Nat.div_lt_iff_lt_mul hn0).2 htlt
  have htrn : tr < n := by
    rw [htr, htq]; have := Nat.mod_add_div t n
    have h2 : n*(t/n) = t/n*n := Nat.mul_comm _ _
    have := Nat.mod_lt t hn0
    omega
  have hsd0 : 0 < sd := by rw [hsd]; positivity
  have hrqs : rq < sd := by
    rw [hrq]; exact (Nat.div_lt_iff_lt_mul hsd0).2 hresl
  have hrrs : rr < sd := by
    rw [hrr, hrq]; have := Nat.mod_add_div res sd
    have h2 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    have := Nat.mod_lt res hsd0
    omega
  have hrqm : rq*sd ≤ res := by rw [hrq]; exact Nat.div_mul_le_self _ _
  have htqm : tq*n ≤ t := by rw [htq]; exact Nat.div_mul_le_self _ _
  have hsn : sd*n ≤ n*n := Nat.mul_le_mul_right _ hsdn
  have hsB : sd*n ≤ B := hsn.trans hnnB
  have hsdB : sd ≤ B := le_trans (Nat.le_mul_of_pos_right _ hn0) hsB
  have hsdt : sd*tr ≤ B := le_trans (Nat.mul_le_mul_left _ htrn.le) hsB
  have hsdq : sd*tq ≤ B := le_trans (Nat.mul_le_mul_left _ htqn.le) hsB
  have hℓ : rr+sd*tr ≤ B := by
    have h1 : sd*(tr+1) ≤ sd*n := Nat.mul_le_mul_left _ htrn
    have e : sd*(tr+1) = sd*tr+sd := by ring
    clear * - h1 e hrrs hsB
    omega
  have hr' : rq+sd*tq ≤ B := by
    have h1 : sd*(tq+1) ≤ sd*n := Nat.mul_le_mul_left _ htqn
    have e : sd*(tq+1) = sd*tq+sd := by ring
    clear * - h1 e hrqs hsB
    omega
  have hss : sd*sd ≤ n*n := Nat.mul_le_mul hsdn hsdn
  have hresB : res ≤ B := by clear * - hresl hss hnnB; omega
  have hrv := hresv htlt
  have hrn := hresn htlt
  have hdc : 4^(Nat.clog 4 p) ≤ B := by rw [← haa]; exact hpB
  have hmB : ((c+c : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcc) hB
  have hzN : z < (S+1)*2^(c+c) := lt_of_lt_of_le hzm (Nat.le_mul_of_pos_left _ hS1)
  have hqN : q < (n*n)*2^(c+c) := lt_of_lt_of_le (lt_of_le_of_lt hqz hzm) (Nat.le_mul_of_pos_left _ hnn0)
  have htN : t < n*2^(c+c) :=
    lt_of_lt_of_le (lt_of_le_of_lt (htle.trans hqz) hzm) (Nat.le_mul_of_pos_left _ hn0)
  have hrN : res < sd*2^aa := by rw [← hsd]; exact hresl
  have haw : ((aa : ℕ) : ℤ) ≤ lim.word := hpw
  have hS : ∀ (hf : True), True := fun _ => trivial
  have hc1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+1) (d+1) [1, ((z+1 : ℕ) : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+1) [1, z+1]) (fun ret μ' r' => ret = (c : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_clogcall hB hPc (z+1) c hc (by rw [← hc]; exact hc4) h4B s.μ s.r r0 hr
  have hc2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+1) (d+1) [1, (p : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+1) [1, p]) (fun ret μ' r' => ret = (aa : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_clogcall hB hPc p aa haa (by rw [← haa]; exact hpB) h4B s.μ s.r r0 hr
  have hd1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(z : ℤ), ((S+1 : ℕ) : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [z, S+1, c+c]) (fun ret μ' r' => ret = (q : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd z (S+1) (c+c) q hq hS1 hzN hdw1 hmB s.μ s.r r0 hr
  have hd2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(q : ℤ), ((n*n : ℕ) : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [q, n*n, c+c]) (fun ret μ' r' => ret = (slab : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd q (n*n) (c+c) slab hslab hnn0 hqN hdw2 hmB s.μ s.r r0 hr
  have hd3 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(res : ℤ), (sd : ℤ), (aa : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [res, sd, aa]) (fun ret μ' r' => ret = (rq : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd res sd aa rq hrq hsd0 hrN hdw4 haw s.μ s.r r0 hr
  have hd4 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+2) (d+1) [(t : ℤ), (n : ℤ), ((c+c : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+2) [t, n, c+c]) (fun ret μ' r' => ret = (tq : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_divcall hStd hPd t n (c+c) tq htq hn1 htN hdw3 hmB s.μ s.r r0 hr
  have hp1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+3) (d+1) [(2 : ℕ), (aa : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+3) [2, aa]) (fun ret μ' r' => ret = (sd : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_powcall hB hPp 2 aa sd hsd hpow hB1 haw s.μ s.r r0 hr
  have hz : z < B := by omega
  have hc0 : c+c ≤ B := hcc
  have hresv' := hresv htlt
  have hrn := hresn htlt
  have hsB' : sd*sd ≤ B := hss.trans hnnB
  by_cases hf : f = 1 <;>
  · simp [hf, smOk, h2q3k1akS2, Sm.ok, Sm.step, slRok, slEv, Cn.ok, Cn.b, Function.update_apply, a1,
      a2, a7, a8, a9, a13, a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hres, hc.symm, hq.symm,
      hslab.symm, ht.symm, haa.symm, hsd.symm, hrq.symm, hrr.symm, htq.symm, htr.symm]
    and_intros
    all_goals try omega
    all_goals try assumption
    all_goals first
      | (intro r0 hr; simpa using hc1 r0 hr) | (intro r0 hr; simpa using hc2 r0 hr)
      | (intro r0 hr; simpa using hd1 r0 hr) | (intro r0 hr; simpa using hd2 r0 hr)
      | (intro r0 hr; simpa using hd3 r0 hr) | (intro r0 hr; simpa using hd4 r0 hr)
      | (intro r0 hr; simpa using hp1 r0 hr)
      | (have := hresv'.2.1; push_cast at this; exact this)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the first and the last segments are `smOk`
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

theorem h2q3k1akS1_ok {lim : Limits} {P : Program} {d a B : ℕ}
    (r0 z side oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M)
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+1 ∈ r) (l3 : (r1 : ℤ)+1 ∈ r) (l4 : (r1 : ℤ)+2 ∈ r)
    (l5 : (ctx : ℤ) ∈ r) (l6 : (ctx : ℤ)+6 ∈ r) (l7 : (rw : ℤ)+2 ∈ r) (l8 : (dsc : ℤ) ∈ r)
    (l9 : (r0 : ℤ)+7 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+1 < lim.space) (s3 : r1+1 < lim.space) (s4 : r1+2 < lim.space)
    (s5 : ctx < lim.space) (s6 : ctx+6 < lim.space) (s7 : rw+2 < lim.space) (s8 : dsc < lim.space)
    (s9 : r0+7 < lim.space)
    (hB1 : 1 ≤ B) (b1 : r0+7 ≤ B) (b2 : rw+2 ≤ B) (b3 : r1+2 ≤ B) (b4 : ctx+6 ≤ B)
    (b5 : dsc ≤ B) (hnn : n*n ≤ B) (hS : S+1 ≤ B) :
    smOk (h2q3k1akE a) lim P d B h2q3k1akS1 (m3init [r0, z, side, oc] μ r) := by
  simp [smOk, h2q3k1akS1, Sm.ok, Sm.step, slRok, slEv, m3init, Function.update_apply, m1, m2, m3,
    m4, m5, m6, m7, m8, m9]
  and_intros
  all_goals try omega
  all_goals try assumption

theorem h2q3k1akS4_ok {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (r0 oc b slab idx width cb bn : ℕ) (s : SlSt)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hb : s.μ (r0+9) = b)
    (hcb : cb = Nat.clog 4 (idx+1)) (hbn : bn = idx/width)
    (h4B : 4 ≤ B) (hi1 : idx+1 ≤ B) (hc4 : 4^cb ≤ B) (hcc : cb+cb ≤ B)
    (hw1 : 1 ≤ width) (hidx : idx < 2^(cb+cb))
    (hdw : ((2*(width*2^(cb+cb)) : ℕ) : ℤ) ≤ lim.word)
    (hl : (r0 : ℤ)+9 ∈ s.r) (hsp : r0+9 < lim.space) (hbB : r0+9 ≤ B)
    (hbb : b ≤ B) (hsl : slab ≤ B) (hoc : oc+8 ≤ B) (hocs : oc+8 ≤ lim.space)
    (hbnB : bn ≤ B) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS4 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hmB : ((cb+cb : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcc) hB
  have hN : idx < width*2^(cb+cb) := lt_of_lt_of_le hidx (Nat.le_mul_of_pos_left _ hw1)
  have hc1 : ∀ r0' : Set ℤ, s.r ⊆ r0' → IMeets lim P (a+1) (d+1) [1, ((idx+1 : ℕ) : ℤ)] s.μ r0'
      ((h2q3k1akE a).Tc (a+1) [1, idx+1]) (fun ret μ' r' => ret = (cb : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0' hr => h2q3k1ak_clogcall hB hPc (idx+1) cb hcb (by rw [← hcb]; exact hc4) h4B s.μ s.r r0' hr
  have hd1 : ∀ r0' : Set ℤ, s.r ⊆ r0' → IMeets lim P (a+2) (d+1)
      [(idx : ℤ), (width : ℤ), ((cb+cb : ℕ) : ℤ)] s.μ r0'
      ((h2q3k1akE a).Tc (a+2) [idx, width, cb+cb]) (fun ret μ' r' => ret = (bn : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0' hr => h2q3k1ak_divcall hStd hPd idx width (cb+cb) bn hbn hw1 hN hdw hmB s.μ s.r r0' hr
  have hqle : bn ≤ idx := by rw [hbn]; exact Nat.div_le_self _ _
  simp [smOk, h2q3k1akS4, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a0, a3, a19, a30, a36,
    hb, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hcb.symm, hbn.symm]
  and_intros
  all_goals try omega
  all_goals try assumption
  all_goals first
    | (intro r0' hr; simpa using hc1 r0' hr) | (intro r0' hr; simpa using hd1 r0' hr)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the third segment (`half`, `gsum`, the width) is `smOk`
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

theorem h2q3k1ak_halfcall {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hPh : P[a+4]? = some h2q3k1lHalf) (S L : ℕ) (hS : S = 2*L) (hBL : 4*L+4 ≤ B)
    (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0) :
    IMeets lim P (a+4) (d+1) [(S : ℤ)] μ r0 ((h2q3k1akE a).Tc (a+4) [S])
      (fun ret μ' r' => ret = (L : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  subst hS
  have h := h2q3k1l_half_imeets (lim := lim) (P := P) (d := d+1) (h2q3k1akE a) hB hPh L hBL μ r0
    (le_trans (by exact_mod_cast (by omega : 2*L ≤ B)) hB)
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, hr.trans h3⟩

theorem h2q3k1ak_gsumcall {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hd : d+2 < lim.depth) (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPc : P[a+6]? = some (h2q3k1akPcProc (a+3))) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (gt L M dummy g : ℕ) (μ : ℕ → ℤ) (r r0 : Set ℤ) (hr : r ⊆ r0)
    (hg : g = (h2q3k1abSg M μ gt (2^L)).length)
    (hLB : 2^L ≤ B) (hgt : gt+2^L ≤ B) (h2B : 2 ≤ B) (hLw : (L : ℤ) ≤ lim.word)
    (hH : H2q3k1akGHyp M L gt dummy μ r0 lim.space) :
    IMeets lim P (a+5) (d+1) [(gt : ℤ), (L : ℤ), (M : ℤ), (dummy : ℤ)] μ r0
      ((h2q3k1akE a).Tc (a+5) [gt, L, M, dummy]) (fun ret μ' r' => ret = (g : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have h := h2q3k1akG_imeets (d := d+1) (P := P) (B := B) (p := a+5) (pwA := a+3) (pcA := a+6) hB
    (by omega) (by omega) hPg hPc hPp gt L M dummy μ r0 hLB hgt h2B hLw hH
  refine h.mono ?_ ?_
  · simp [h2q3k1akE_Tc]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, hg], h2, hr.trans h3⟩

theorem h2q3k1akS3_ok {lim : Limits} {P : Program} {d a B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hd : d+2 < lim.depth) (hPp : P[a+3]? = some h2q3k1akPowBody)
    (hPh : P[a+4]? = some h2q3k1lHalf) (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPc : P[a+6]? = some (h2q3k1akPcProc (a+3)))
    (oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a0 : s.ρ 0 = s.ρ 0) (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4)
    (h16 : 16 ≤ B) (hML : M ≤ L) (hBL : 4*L+4 ≤ B) (h2B : 2 ≤ B) (hLB : 2^L ≤ B) (hgtB : gt+2^L ≤ B)
    (hU : (S+8)*(S+8) ≤ B) (hU16 : 16*((S+8)*(S+8)) ≤ B) (hSB : S+8 ≤ B) (hLL : L*L ≤ B)
    (hoc16 : oc+16*((S+8)*(S+8)) ≤ B)
    (hpow : ∀ j ≤ k, 4^j ≤ B) (hkw : (k : ℤ) ≤ lim.word) (hwB : g*p4 ≤ B)
    (hH : ∀ r0' : Set ℤ, s.r ⊆ r0' → H2q3k1akGHyp M L gt (s.ρ 0) s.μ r0' lim.space) :
    smOk (h2q3k1akE a) lim P d B (h2q3k1akS3 a) s := by
  have hB1 : 1 ≤ B := by omega
  have hLw : (L : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : L ≤ B)) hB
  have hLB' : L ≤ B := by omega
  have hh : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+4) (d+1) [(S : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+4) [S]) (fun ret μ' r' => ret = (L : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_halfcall hB hPh S L hS2 hBL s.μ s.r r0 hr
  have hgg : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+5) (d+1) [(gt : ℤ), (L : ℤ), (M : ℤ), ((s.ρ 0 : ℕ) : ℤ)]
      s.μ r0 ((h2q3k1akE a).Tc (a+5) [gt, L, M, s.ρ 0])
      (fun ret μ' r' => ret = (g : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_gsumcall hB hd hPg hPc hPp gt L M (s.ρ 0) g s.μ s.r r0 hr hg hLB
      hgtB h2B hLw (hH r0 hr)
  have hpp : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P (a+3) (d+1) [(4 : ℕ), (k : ℤ)] s.μ r0
      ((h2q3k1akE a).Tc (a+3) [4, k]) (fun ret μ' r' => ret = (p4 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :=
    fun r0 hr => h2q3k1ak_powcall hB hPp 4 k p4 hp4 hpow hB1 hkw s.μ s.r r0 hr
  have hgt1 : gt = oc+16*((S+8)*(S+8))+L*L := hgt
  simp [smOk, h2q3k1akS3, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a3, a11, a12,
    h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, hL.symm, hgt.symm, hg.symm, hk.symm, hp4.symm, hw.symm]
  and_intros
  all_goals try omega
  all_goals try assumption
  all_goals first | exact h16 | exact le_trans (Nat.le_add_right _ _) hgtB

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the segments with their costs (first and second)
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

theorem h2q3k1akS1_cost (a : ℕ) (s : SlSt) : smCost (h2q3k1akE a) h2q3k1akS1 s ≤ 100 := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS1]

theorem h2q3k1akS2_cost (a z f red n p S : ℕ) (s : SlSt)
    (c q slab t aa sd res rq rr tq tr : ℕ)
    (a1 : s.ρ 1 = z) (a2 : s.ρ 2 = f) (a7 : s.ρ 7 = red) (a8 : s.ρ 8 = n) (a9 : s.ρ 9 = p)
    (a13 : s.ρ 13 = n*n) (a14 : s.ρ 14 = S+1)
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (s.μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n) :
    smCost (h2q3k1akE a) (h2q3k1akS2 a) s ≤ 500+300*c+100*aa := by
  by_cases hf : f = 1 <;>
  · simp [hf, smCost, Sm.cost, Expr.cost, Cn.cost, h2q3k1akS2, Sm.step, slEv, Cn.b,
      Function.update_apply, a1, a2, a7, a8, a9, a13, a14, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf,
      h2q3k1akE_Tc, hres, hc.symm, hq.symm, hslab.symm, ht.symm, haa.symm, hsd.symm, hrq.symm,
      hrr.symm, htq.symm, htr.symm]
    omega

theorem h2q3k1akS3_cost (a oc S M : ℕ) (s : SlSt) (L gt g k p4 w : ℕ)
    (a3 : s.ρ 3 = oc) (a11 : s.ρ 11 = S) (a12 : s.ρ 12 = M)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M s.μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4) :
    smCost (h2q3k1akE a) (h2q3k1akS3 a) s ≤ 2^L*(60*(L+1)^2+70)+100*L+400 := by
  have hSL : S/2 = L := by omega
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS3, Sm.step, slEv, Function.update_apply, a3, a11, a12,
    h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, h2q3k1akE_Tc, hSL, hgt.symm, hg.symm, hk.symm, hp4.symm]
  omega

theorem h2q3k1akS4_cost (a r0 oc b : ℕ) (s : SlSt) (idx width slab cb : ℕ)
    (a0 : s.ρ 0 = r0) (a3 : s.ρ 3 = oc) (a19 : s.ρ 19 = slab) (a30 : s.ρ 30 = idx)
    (a36 : s.ρ 36 = width) (hcb : cb = Nat.clog 4 (idx+1)) :
    smCost (h2q3k1akE a) (h2q3k1akS4 a) s ≤ 200+100*cb := by
  simp [smCost, Sm.cost, Expr.cost, h2q3k1akS4, Sm.step, slEv, Function.update_apply, a0, a3, a19,
    a30, a36, h2q3k1akE_O, h2q3k1akE_Mf, h2q3k1akE_Rf, h2q3k1akE_Tc, hcb.symm]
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
# H2 / Q3, bank F1a `top`, `key`: the body as an `IEnds` on plain naturals
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 800000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1akKey_core {lim : Limits} {P : Program} {d a B : ℕ} (hStd : Std lim)
    (hB : (B : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hPc : P[a+1]? = some pcClog4Body) (hPd : P[a+2]? = some h2q3sDivBody)
    (hPp : P[a+3]? = some h2q3k1akPowBody) (hPh : P[a+4]? = some h2q3k1lHalf)
    (hPg : P[a+5]? = some (h2q3k1akGProc (a+3) (a+6)))
    (hPq : P[a+6]? = some (h2q3k1akPcProc (a+3)))
    (r0 z f oc rw r1 ctx red n p dsc S M : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (c q slab t aa sd res rq rr tq tr L gt g k p4 w idx cb bn b : ℕ)
    -- the memory
    (m1 : μ (r0+1) = rw) (m2 : μ (rw+1) = r1) (m3 : μ (r1+1) = ctx) (m4 : μ (r1+2) = red)
    (m5 : μ ctx = n) (m6 : μ (ctx+6) = p) (m7 : μ (rw+2) = dsc) (m8 : μ dsc = S)
    (m9 : μ (r0+7) = M) (mb : μ (r0+9) = b)
    -- the definitions
    (hc : c = Nat.clog 4 (z+1)) (hq : q = z/(S+1)) (hslab : slab = q/(n*n))
    (ht : t = q-slab*(n*n)) (haa : aa = Nat.clog 4 p) (hsd : sd = 2^aa)
    (hres : (μ (red+t)).toNat = res) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hL : L = S/2) (hS2 : S = 2*L) (hgt : gt = oc+16*((S+8)*(S+8))+L*L)
    (hg : g = (h2q3k1abSg M μ gt (2^L)).length) (hk : k = L-M) (hp4 : p4 = 4^k) (hw : w = g*p4)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) (hcb : cb = Nat.clog 4 (idx+1))
    (hbn : bn = idx/w)
    -- S1 facts
    (l1 : (r0 : ℤ)+1 ∈ r) (l2 : (rw : ℤ)+1 ∈ r) (l3 : (r1 : ℤ)+1 ∈ r) (l4 : (r1 : ℤ)+2 ∈ r)
    (l5 : (ctx : ℤ) ∈ r) (l6 : (ctx : ℤ)+6 ∈ r) (l7 : (rw : ℤ)+2 ∈ r) (l8 : (dsc : ℤ) ∈ r)
    (l9 : (r0 : ℤ)+7 ∈ r)
    (s1 : r0+1 < lim.space) (s2 : rw+1 < lim.space) (s3 : r1+1 < lim.space) (s4 : r1+2 < lim.space)
    (s5 : ctx < lim.space) (s6 : ctx+6 < lim.space) (s7 : rw+2 < lim.space) (s8 : dsc < lim.space)
    (s9 : r0+7 < lim.space)
    (hB1 : 1 ≤ B) (b1 : r0+7 ≤ B) (b2 : rw+2 ≤ B) (b3 : r1+2 ≤ B) (b4 : ctx+6 ≤ B)
    (b5 : dsc ≤ B) (hnn : n*n ≤ B) (hS : S+1 ≤ B)
    -- S2 facts
    (hn1 : 1 ≤ n) (hz1 : z+1 ≤ B) (h4B : 4 ≤ B) (hc4 : 4^c ≤ B) (hcc : c+c ≤ B)
    (hzm : z < 2^(c+c)) (hS1 : 1 ≤ S+1)
    (hdw1 : ((2*((S+1)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw2 : ((2*((n*n)*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw3 : ((2*(n*2^(c+c)) : ℕ) : ℤ) ≤ lim.word)
    (hdw4 : ((2*(sd*2^aa) : ℕ) : ℤ) ≤ lim.word)
    (hresv : t < n*n → (red+t < lim.space ∧ ((red+t : ℕ) : ℤ) ∈ r ∧ red+t ≤ B))
    (hresn : t < n*n → 0 ≤ μ (red+t)) (hresl : res < sd*sd)
    (hpB : 4^aa ≤ B) (hsdn : sd ≤ n)
    (haB : aa ≤ B) (hpow : ∀ j ≤ aa, 2^j ≤ B) (hpw : ((aa : ℕ) : ℤ) ≤ lim.word)
    -- S3 facts
    (h16 : 16 ≤ B) (hML : M ≤ L) (hBL : 4*L+4 ≤ B) (h2B : 2 ≤ B) (hLB : 2^L ≤ B)
    (hgtB : gt+2^L ≤ B) (hU : (S+8)*(S+8) ≤ B) (hU16 : 16*((S+8)*(S+8)) ≤ B) (hSB : S+8 ≤ B)
    (hLL : L*L ≤ B) (hoc16 : oc+16*((S+8)*(S+8)) ≤ B)
    (hpow4 : ∀ j ≤ k, 4^j ≤ B) (hkw : (k : ℤ) ≤ lim.word) (hwB : g*p4 ≤ B)
    (hH : ∀ r0' : Set ℤ, r ⊆ r0' → H2q3k1akGHyp M L gt r0 μ r0' lim.space)
    -- S4 facts
    (hi1 : idx+1 ≤ B) (hc4' : 4^cb ≤ B) (hcc' : cb+cb ≤ B) (hw1 : 1 ≤ w) (hidxm : idx < 2^(cb+cb))
    (hdw : ((2*(w*2^(cb+cb)) : ℕ) : ℤ) ≤ lim.word)
    (hl : (r0 : ℤ)+9 ∈ r) (hsp : r0+9 < lim.space) (hbB : r0+9 ≤ B)
    (hbb : b ≤ B) (hsl : slab ≤ B) (hoc : oc+8 ≤ B) (hocs : oc+8 ≤ lim.space) (hbnB : bn ≤ B) :
    IEnds lim P d (h2q3k1akBody a) (m3init [r0, z, f, oc] μ r).σ r
      (100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb))
      (fun σ' r' => σ'.mem = (fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
        else if y = oc+5 then (slab : ℤ) else μ y) ∧
        insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) r)) ⊆ r') := by
  set s0 := m3init [r0, z, f, oc] μ r with hs0
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, eμ, er⟩ :=
    h2q3k1akS1_run a r0 z f oc rw r1 ctx red n p dsc S M μ r m1 m2 m3 m4 m5 m6 m7 m8 m9
  set st1 := smRun (h2q3k1akE a) h2q3k1akS1 s0 with hst1
  have hok1 : smOk (h2q3k1akE a) lim P d B h2q3k1akS1 s0 :=
    h2q3k1akS1_ok r0 z f oc rw r1 ctx red n p dsc S M μ r m1 m2 m3 m4 m5 m6 m7 m8 m9 l1 l2 l3 l4 l5
      l6 l7 l8 l9 s1 s2 s3 s4 s5 s6 s7 s8 s9 hB1 b1 b2 b3 b4 b5 hnn hS
  have hres' : (st1.μ (red+t)).toNat = res := by rw [eμ]; exact hres
  have hrun2 := h2q3k1akS2_run a z f red n p S st1 c q slab t aa sd res rq rr tq tr e1 e2 e7 e8 e9
    e13 e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr
  obtain ⟨f1, f2, f3, f0, f7, f8, f9, f11, f12, f13, f14, f16, f17, f18, f19, f20, f21, f22, f23, f24,
    f25, f26, f27, f28, f29, f30, fμ, fr⟩ := hrun2
  set st2 := smRun (h2q3k1akE a) (h2q3k1akS2 a) st1 with hst2
  have hok2 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS2 a) st1 :=
    h2q3k1akS2_ok (d := d) hStd hB (by omega) hPc hPd hPp z f red n p S st1 c q slab t aa sd res rq rr
      tq tr e1 e2 e7 e8 e9 e13 e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr hn1 hz1 h4B hc4 hcc
      hzm hS1 hdw1 hdw2 hdw3 hdw4 (by rw [er]; exact hresv) (by rw [eμ]; exact hresn) hresl hpB
      hnn hsdn haB hpow hpw
  have hg' : g = (h2q3k1abSg M st2.μ gt (2^L)).length := by rw [fμ, eμ]; exact hg
  have hrun3 := h2q3k1akS3_run a oc S M st2 L gt g k p4 w (by rw [f3, e3]) (by rw [f11, e11])
    (by rw [f12, e12]) rfl hL hgt hg' hk hp4 hw
  obtain ⟨g1, g31, g32, g33, g34, g35, g36, gμ, gr⟩ := hrun3
  set st3 := smRun (h2q3k1akE a) (h2q3k1akS3 a) st2 with hst3
  have hok3 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS3 a) st2 :=
    h2q3k1akS3_ok (d := d) hB hd hPp hPh hPg hPq oc S M st2 L gt g k p4 w rfl (by rw [f3, e3])
      (by rw [f11, e11]) (by rw [f12, e12]) hL hS2 hgt hg' hk hp4 hw h16 hML hBL h2B hLB hgtB hU hU16
      hSB hLL hoc16 hpow4 hkw hwB (by
        intro r0' hr'
        rw [fμ, eμ, f0, e0]
        rw [fr, er] at hr'
        exact hH r0' hr')
  have b0 : st3.ρ 0 = r0 := by rw [g1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f0, e0]
  have b3' : st3.ρ 3 = oc := by rw [g1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f3, e3]
  have b19 : st3.ρ 19 = slab := by rw [g1 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f19]
  have b30 : st3.ρ 30 = idx := by rw [g1 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), f30, hidx]
  have bμ : st3.μ = μ := by rw [gμ, fμ, eμ]
  have hb' : st3.μ (r0+9) = b := by rw [bμ]; exact mb
  have bR : st3.r = r := by rw [gr, fr, er]
  have hrun4 := h2q3k1akS4_run a r0 oc b st3 idx w slab bn b0 b3' b19 b30 g36 hb' hbn
  have hok4 : smOk (h2q3k1akE a) lim P d B (h2q3k1akS4 a) st3 :=
    h2q3k1akS4_ok hStd hB (by omega) hPc hPd r0 oc b slab idx w cb bn st3 b0 b3' b19 b30 g36 hb' hcb
      hbn h4B hi1 hc4' hcc' hw1 hidxm hdw (by rw [bR]; exact hl) hsp hbB hbb hsl hoc hocs hbnB
  have hokall : smOk (h2q3k1akE a) lim P d B (h2q3k1akSm a) s0 := by
    unfold h2q3k1akSm
    rw [smOk_append, smOk_append, smOk_append, smRun_append, smRun_append]
    exact ⟨⟨⟨hok1, hok2⟩, hok3⟩, hok4⟩
  have hI := smIEnds (h2q3k1akE a) hB (h2q3k1akSm a) s0 r (Set.Subset.refl _) hokall
  have hc1 := h2q3k1akS1_cost a s0
  have hc2 := h2q3k1akS2_cost a z f red n p S st1 c q slab t aa sd res rq rr tq tr e1 e2 e7 e8 e9 e13
    e14 hc hq hslab ht haa hsd hres' hrq hrr htq htr
  have hc3 := h2q3k1akS3_cost a oc S M st2 L gt g k p4 w (by rw [f3, e3]) (by rw [f11, e11])
    (by rw [f12, e12]) hL hS2 hgt hg' hk hp4 hw
  have hc4'' := h2q3k1akS4_cost a r0 oc b st3 idx w slab cb b0 b3' b19 b30 g36 hcb
  unfold h2q3k1akBody
  refine IEnds.mono hI ?_ ?_
  · unfold h2q3k1akSm
    rw [smCost_append, smCost_append, smCost_append, smRun_append, smRun_append, smRun_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc1 hc2) hc3) hc4''
  · rintro σ' r' ⟨h1, h2⟩
    unfold h2q3k1akSm at h1 h2
    rw [smRun_append, smRun_append, smRun_append] at h1 h2
    obtain ⟨hm4, hr4⟩ := hrun4
    refine ⟨?_, ?_⟩
    · rw [h1]
      simp only [SlSt.σ]
      rw [hm4, bμ]
    · rw [hr4, bR] at h2; exact h2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: the good-table sum from the locator record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1ak_g_eq {M k gt : ℕ} {μ : ℕ → ℤ}
    (H : ∀ Q : WalshBandBlock M k, μ (gt+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    (h2q3k1abSg M μ gt (2^(M+k))).length = (selectorPhysicalGoodCatalog M k).card := by
  rw [← h2q3k1ab_sorted_eq H]
  unfold h2q3k1a2Sorted
  rw [Finset.length_sort, Finset.card_map]

theorem h2q3k1ak_g_le (M k gt : ℕ) (μ : ℕ → ℤ) :
    (h2q3k1abSg M μ gt (2^(M+k))).length ≤ 2^(M+k) := by
  unfold h2q3k1abSg
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3k1ak_ghyp {M k lc space dummy : ℕ} {μ : ℕ → ℤ} {live r0' : Set ℤ}
    (hL : H2Q3K1aLocAt μ live M k lc) (hsub : live ⊆ r0')
    (hsp : lc+(M+k)*(M+k)+2^(M+k) ≤ space)
    (hdl : (dummy : ℤ) ∈ live) (hdn : 0 ≤ μ dummy) (hds : dummy < space) :
    H2q3k1akGHyp M (M+k) (lc+(M+k)*(M+k)) dummy μ r0' space := by
  obtain ⟨-, -, h3, h4⟩ := hL
  refine ⟨?_, ?_, hsp, hsub hdl, hdn, hds⟩
  · intro m hm hpc
    obtain ⟨Q, hQ⟩ := h2q3k1ab_exists_mask hm
    have hc : Q.card = M := by rw [← h2q3k1abPc_mask, hQ]; exact hpc
    have := h3 ⟨Q, hc⟩
    simp only [hQ] at this
    rw [this]
    split_ifs <;> simp
  · intro m hm hpc
    apply hsub
    have := h4 (m + (M+k)*(M+k) : ℕ) (by positivity)
      (by exact_mod_cast (show m+(M+k)*(M+k) < (M+k)*(M+k)+2^(M+k) by omega))
    convert this using 1
    push_cast; ring

theorem h2q3k1ak_post {mem μ' : ℕ → ℤ} {live r' : Set ℤ} {oc slab bn b : ℕ}
    (hm : μ' = fun y => if y = oc+7 then (b : ℤ) else if y = oc+6 then (bn : ℤ)
      else if y = oc+5 then (slab : ℤ) else mem y)
    (hr : insert ((oc : ℤ)+7) (insert ((oc : ℤ)+6) (insert ((oc : ℤ)+5) live)) ⊆ r') :
    (∀ y, (y < oc+5 ∨ oc+8 ≤ y) → μ' y = mem y) ∧ live ⊆ r' ∧
      H2Q3K1aKeyAt μ' r' oc slab bn b := by
  subst hm
  refine ⟨fun y hy => ?_, fun z hz => hr (by simp [hz]), ?_, ?_⟩
  · simp only
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi; omega
    rcases this with rfl | rfl | rfl <;> simp
  · intro i h0 hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    apply hr
    rcases this with rfl | rfl | rfl <;> simp <;> (try ring_nf) <;> simp
  
end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a `top`, `key`: plain-ℕ arithmetic for the numeric hypotheses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

theorem h2q3k1ak_idx_le {n sd res t rq rr tq tr f idx : ℕ} (hn : 1 ≤ n) (hsd : 1 ≤ sd)
    (hres : res < sd*sd) (ht : t < n*n) (hrq : rq = res/sd) (hrr : rr = res-rq*sd)
    (htq : tq = t/n) (htr : tr = t-tq*n)
    (hidx : idx = if f = 1 then rq+sd*tq else rr+sd*tr) : idx+1 ≤ sd*n := by
  subst hrq htq
  have h1 : res/sd < sd := Nat.div_lt_of_lt_mul hres
  have h2 : t/n < n := Nat.div_lt_of_lt_mul ht
  have h3 : rr < sd := by
    have := Nat.mod_lt res (show 0 < sd by omega)
    have h4 := Nat.mod_add_div res sd
    have h5 : sd*(res/sd) = res/sd*sd := Nat.mul_comm _ _
    omega
  have h6 : tr < n := by
    have := Nat.mod_lt t (show 0 < n by omega)
    have h4 := Nat.mod_add_div t n
    have h5 : n*(t/n) = t/n*n := Nat.mul_comm _ _
    omega
  have h7 : sd*(t/n+1) ≤ sd*n := Nat.mul_le_mul_left _ h2
  have h8 : sd*(tr+1) ≤ sd*n := Nat.mul_le_mul_left _ h6
  rw [hidx]
  split_ifs
  · rw [Nat.mul_add] at h7; omega
  · rw [Nat.mul_add] at h8; omega

theorem h2q3k1ak_pow_clog_lt (m : ℕ) (hm : 1 ≤ m) : 4^(Nat.clog 4 m) < 4*m := by
  rcases Nat.lt_or_ge 1 m with h | h
  · have h1 := Nat.pow_pred_clog_lt_self (b := 4) (by norm_num) h
    have h2 := Nat.clog_pos (b := 4) (by norm_num) h
    have : 4^(Nat.clog 4 m) = 4*4^((Nat.clog 4 m).pred) := by
      rw [← pow_succ']; congr 1; have := Nat.succ_pred_eq_of_pos h2; omega
    omega
  · have : m = 1 := by omega
    subst this; simp

theorem h2q3k1ak_clog_lg {n lg m : ℕ} (hn : n < 2^(lg+1)) (hm : m ≤ n*n) :
    Nat.clog 4 m ≤ lg+1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : n*n ≤ 2^(lg+1)*2^(lg+1) := Nat.mul_le_mul hn.le hn.le
  have h2 : 2^(lg+1)*2^(lg+1) = 4^(lg+1) := by rw [← mul_pow]; norm_num
  omega

theorem h2q3k1ak_clog_lg' {n lg m : ℕ} (hn : n < 2^(lg+1)) (hm : m ≤ n) :
    Nat.clog 4 m ≤ lg+1 := by
  apply Nat.clog_le_of_le_pow
  have h1 : 2^(lg+1) ≤ 4^(lg+1) := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem h2q3k1ak_cost {lg S L cnt c aa cb : ℕ} (hcb : cb ≤ lg+1) (haa : aa ≤ lg+1)
    (hc : c ≤ 2*(lg+1)+S) (hL : 2^L ≤ cnt) (hLS : L ≤ S) :
    100+(500+300*c+100*aa)+(2^L*(60*(L+1)^2+70)+100*L+400)+(200+100*cb) ≤
      2000*((cnt+1)*(S+1)^4+(lg+1)) := by
  have hY : (S+1)^2 ≤ (S+1)^4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hY1 : S+1 ≤ (S+1)^2 := Nat.le_self_pow (by norm_num) _
  have hL2 : (L+1)^2 ≤ (S+1)^2 := Nat.pow_le_pow_left (by omega) _
  have h1 : 2^L*(60*(L+1)^2+70) ≤ cnt*(130*(S+1)^4) := by
    apply Nat.mul_le_mul hL; omega
  have h2 : cnt*(130*(S+1)^4) ≤ 130*((cnt+1)*(S+1)^4) := by nlinarith [Nat.zero_le ((S+1)^4)]
  have h3 : (S+1)^4 ≤ (cnt+1)*(S+1)^4 := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem h2q3k1ak_w_le {S L g k p4 w : ℕ} (hS : S = 2*L) (hg : g ≤ 2^L) (hk : k ≤ L)
    (hp4 : p4 = 4^k) (hw : w = g*p4) : w ≤ 2^(2*S) := by
  have h1 : 4^k ≤ 4^L := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : w ≤ 2^L*4^L := by rw [hw, hp4]; exact Nat.mul_le_mul hg h1
  have h3 : 2^L*4^L = 2^(3*L) := by
    rw [show (4:ℕ) = 2^2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h4 : 2^(3*L) ≤ 2^(2*S) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

theorem h2q3k1ak_dw {n S w X W : ℕ} (hn : 1 ≤ n) (hw : w ≤ 2^(2*S)) (hX : X < 4*(n*n))
    (hW : 2^(2*S)*(n+1)^5 ≤ W) : 2*(w*X) ≤ W := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have h1 : 2*(w*X) ≤ 2*(2^(2*S)*(4*(n*n))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hw hX.le)
  have h2 : 8*(n*n) ≤ (n+1)^5 := by
    calc 8*(n*n) ≤ (n+1)^3*(n+1)^2 :=
          Nat.mul_le_mul h8 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
      _ = (n+1)^5 := by ring
  have h3 : 2*(2^(2*S)*(4*(n*n))) = 2^(2*S)*(8*(n*n)) := by ring
  have h4 : 2^(2*S)*(8*(n*n)) ≤ 2^(2*S)*(n+1)^5 := Nat.mul_le_mul_left _ h2
  omega

theorem h2q3k1ak_dw2 {n S m z X W : ℕ} (hn : 1 ≤ n) (hm : m ≤ n*n) (hX : X < 4*(z+1))
    (hz : z+1 ≤ n^3*(S+1)) (hS : S+1 ≤ 2^S) (hW : 2^(1*S)*(n+1)^8 ≤ W) : 2*(m*X) ≤ W := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have hX' : X ≤ 4*(n^3*(S+1)) := by omega
  have h1 : 2*(m*X) ≤ 2*((n*n)*(4*(n^3*(S+1)))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hX')
  have h2 : n^3*(S+1) ≤ n^3*2^S := Nat.mul_le_mul_left _ hS
  have h3 : 2*((n*n)*(4*(n^3*(S+1)))) ≤ 2*((n*n)*(4*(n^3*2^S))) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2))
  have h4 : 2*((n*n)*(4*(n^3*2^S))) = 8*n^5*2^S := by ring
  have h5 : n^5 ≤ (n+1)^5 := Nat.pow_le_pow_left (by omega) _
  have h6 : 8*n^5*2^S ≤ (n+1)^3*(n+1)^5*2^S :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul h8 h5)
  have h7 : (n+1)^3*(n+1)^5*2^S = 2^(1*S)*(n+1)^8 := by ring
  omega

theorem h2q3k1ak_n8 {n : ℕ} (hn : 1 ≤ n) : 8*(n+1) ≤ (n+1)^4 ∧ 4*(n*n) ≤ (n+1)^4 := by
  have h8 : 8 ≤ (n+1)^3 := by
    calc 8 = 2^3 := by norm_num
      _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
  have e : (n+1)^4 = (n+1)^3*(n+1) := by ring
  refine ⟨by rw [e]; nlinarith, ?_⟩
  have h2 : 4 ≤ (n+1)^2 := by
    calc 4 = 2^2 := by norm_num
      _ ≤ (n+1)^2 := Nat.pow_le_pow_left (by omega) 2
  have e2 : (n+1)^4 = (n+1)^2*(n+1)^2 := by ring
  rw [e2]
  have : n*n ≤ (n+1)^2 := by nlinarith
  nlinarith

theorem h2q3k1ak_U (S : ℕ) : 64 ≤ (S+8)*(S+8) ∧ 4*S+16 ≤ (S+8)*(S+8) ∧
    S*S ≤ (S+8)*(S+8) ∧ S+8 ≤ (S+8)*(S+8) := by
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem h2q3k1ak_spc (oc S cnt space : ℕ)
    (h : oc+(64*(cnt+1)*(S+8)^2+4096*(S+8)^2) ≤ space) :
    oc+16*((S+8)*(S+8))+S*S+cnt+cnt+16 ≤ space := by
  have hU : (S+8)*(S+8) = (S+8)^2 := by ring
  have hU64 : 64 ≤ (S+8)*(S+8) := by nlinarith
  have hSS : S*S ≤ (S+8)*(S+8) := Nat.mul_le_mul (by omega) (by omega)
  rw [← hU] at h
  generalize (S+8)*(S+8) = U at *
  nlinarith [Nat.zero_le (cnt*U)]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_glue`, the small facts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1at_bits_lt {n : ℕ} (b : Fin n → Bool) : h2q3k1aBits b < 2^n := by
  rw [h2q3k1ab_bits_eq]; exact (walshWordIndex n b).isLt

theorem h2q3k1at_mask_eq {M k : ℕ} (Q : WalshBandBlock M k) :
    selectorPhysicalGoodMask Q = h2q3k1aMask Q.1 := by
  rw [← h2q3k1ab_mask_wwi]; rfl

/-- The inverse translation xors the bits with the shift rank. -/
theorem h2q3k1at_bits_shift {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) :
    h2q3k1aBits ((walshMiddleShift s).symm h) = h2q3k1aBits h ^^^ shiftRank M s := by
  rw [h2q3k1ab_bits_eq, h2q3k1ab_bits_eq, walshMiddleShift_symm_xor_rank]; rfl

/-- A mask of the sorted list is the mask of a good block. -/
theorem h2q3k1at_mem_sorted {M k : ℕ} (Q : WalshBandBlock M k) :
    h2q3k1aMask Q.1 ∈ h2q3k1a2Sorted M k ↔ Q ∈ selectorPhysicalGoodCatalog M k := by
  unfold h2q3k1a2Sorted
  rw [Finset.mem_sort, Finset.mem_map]
  constructor
  · rintro ⟨R, hR, hRQ⟩
    have : R = Q := selectorPhysicalGoodMask.injective
      (hRQ.trans (h2q3k1at_mask_eq Q).symm)
    exact this ▸ hR
  · intro hQ
    exact ⟨Q, hQ, h2q3k1at_mask_eq Q⟩

/-- The rank of a good mask. -/
theorem h2q3k1at_rank {M k : ℕ} (Q : WalshBandBlock M k)
    (hQ : Q ∈ selectorPhysicalGoodCatalog M k) :
    (h2q3k1a2Sorted M k)[(h2q3k1a2Sorted M k).idxOf (h2q3k1aMask Q.1)]? =
      some (h2q3k1aMask Q.1) := by
  have hm := (h2q3k1at_mem_sorted Q).2 hQ
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hm)]
  simp

/-- The source table of a non-good block vanishes after the transform. -/
theorem h2q3k1at_transform_zero {x : OracleInst} [NeZero x.p] (hp : 0 < x.p) (source : ℕ → ℤ)
    (slab bandNo : ℕ) (right : Bool)
    (Q : WalshBandBlock (mid x hp) (outer x hp))
    (hQ : Q ∉ selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
    (nb a : Fin (outer x hp) → Bool) (h : (Fin (mid x hp) → Bool) × (Fin (mid x hp) → Bool)) :
    walshTransformBand (h2q3k1a2Phys hp source slab bandNo right) Q nb a h = 0 := by
  unfold walshTransformBand h2q3k1a2Phys OraclePackedLayout.physicalWalshBand
  have : ¬ Q ∈ selectorPhysicalGoodCatalog
      (oracleUnitPackedLayout x (slab*(x.n*x.n)) hp).middleBits (outer x hp) := hQ
  refine Finset.sum_eq_zero fun i _ => ?_
  split
  · rename_i hh; exact absurd hh this
  · simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: `h2q3k1at_glue` (`_done`)

The cell of a block `Q` is read at its rank `ρ`, the source at the xor of the middle bits with the
shift ranks, the gate at `ρ·2^M + h_side`. Blocks that are not good have rank `-1` and a zero
source.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

noncomputable section

theorem h2q3k1at_glue_done : stub_pi% @h2q3k1at_glue.stmt := by
  intro x _ hp source plan b hb right slab bandNo mem μ' live tb rk src gt s t hcat hsrc hgate hs ht
    hcell Q nb a h
  have hm := h2q3k1ab_mask_lt Q.1
  have hc := hcell _ hm _ (h2q3k1at_bits_lt nb) _ (h2q3k1at_bits_lt a) _ (h2q3k1at_bits_lt h.1)
    _ (h2q3k1at_bits_lt h.2)
  unfold h2q3k1aCell
  rw [hc]
  by_cases hQ : Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
  · have hmem := (h2q3k1at_mem_sorted Q).2 hQ
    have hrk := h2q3k1at_rank Q hQ
    simp only [if_pos hmem, Int.toNat_natCast]
    rw [if_neg (by omega)]
    have hg := hgate Q hQ _ hrk
    have hv := hsrc.1 Q hQ _ hrk nb a ((walshMiddleShift (plan.shiftsL.get (finProdFinEquiv.symm ⟨b,hb⟩).1)).symm h.1,
      (walshMiddleShift (plan.shiftsR.get (finProdFinEquiv.symm ⟨b,hb⟩).2)).symm h.2)
    unfold h2q3k1a2RIdx at hv
    simp only [h2q3k1at_bits_shift, ← hs, ← ht] at hv
    simp only [Nat.add_assoc] at hv hg ⊢
    rw [hv]
    unfold h2q3k1atGated walshRegionalSourceGatedBand walshMaskBandByBlock walshTranslatedBand
    cases right
    · have := hg h.1
      simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one] at this ⊢
      rw [this]
      unfold h2q3k1a2Gate
      rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
      simp only [List.get_eq_getElem]
      split_ifs <;> simp
    · have := hg h.2
      simp only [↓reduceIte] at this ⊢
      rw [this]
      unfold h2q3k1a2Gate
      rw [List.getD_eq_getElem _ _ (Fin.isLt _)]
      simp only [List.get_eq_getElem]
      split_ifs <;> simp
  · have hmem : h2q3k1aMask Q.1 ∉ h2q3k1a2Sorted (mid x hp) (outer x hp) :=
      fun h' => hQ ((h2q3k1at_mem_sorted Q).1 h')
    simp only [if_neg hmem]
    rw [if_pos (by norm_num)]
    unfold h2q3k1atGated walshRegionalSourceGatedBand walshMaskBandByBlock walshTranslatedBand
    simp only [h2q3k1at_transform_zero hp source slab bandNo right Q hQ, ite_self]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the driver `fTop` (code and sub-specs)

Library at `b`: `[top, ceil, inc, word]`, with the helpers `scan, addr, crop, prep` at `a1 … a4`.

* `inc(st, L)`: the mixed-radix odometer step over `2L` digit cells (base 4 for the first `L`,
  base 3 for the rest): the word of index `c` becomes the word of index `c+1`.
* `word(M,k,st,out,pw,lc,tb,rg,nR,right,oc)`: the operand value of the word at `st`.
* `top(r₀, z, side, oc)`: lay out, `prep`, zero the word, then for `c < 12^L`:
  `tab[c] := word(…)`, `inc`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

/-! ## The odometer -/

/-- The radix product below position `i`: `4^i` for `i < L`, then `4^L·3^(i-L)`. -/
def h2q3kftPr (L i : ℕ) : ℕ := if i < L then 4^i else 4^L*3^(i-L)

/-- The base at position `i`. -/
def h2q3kftBs (L i : ℕ) : ℕ := if i < L then 4 else 3

/-- The digit of `c` at position `i`. -/
def h2q3kftDig (L c i : ℕ) : ℕ := c / h2q3kftPr L i % h2q3kftBs L i

/-- The loop body of `inc`, registers `0 st, 1 L, 2 carry, 3 i, 4 t, 5 base, 6 n, 7 wrap`. -/
def h2q3kftIncLoop : List Sm :=
  [.ld 4 (v 0 +' v 3), .set 5 (k 3), .cset (.lt (v 3) (v 1)) 5 (k 4), .set 6 (v 4 +' v 2),
   .set 7 (k 0), .cset (.eq (v 6) (v 5)) 7 (k 1), .set 6 (v 6 -' v 5 *' v 7),
   .st (v 0 +' v 3) (v 6), .set 2 (v 7)]

/-- `inc(st, L)`. -/
def h2q3kftIncBody : Stmt :=
  smStmt [.set 2 (k 1)] ;; (Stmt.for 3 (v 1 +' v 1) (smStmt h2q3kftIncLoop) ;; smStmt [])

/-- `inc` steps the odometer word from index `c` to `c+1`. -/
def H2q3kftIncSpec (p : ℕ) (P : Program) : Prop :=
  P[p]? = some h2q3kftIncBody →
  ∀ (lim : Limits) (d L st c : ℕ) (mem : ℕ → ℤ) (live : Set ℤ),
    Std lim → d < lim.depth → st+2*L ≤ lim.space →
    H2Q3K1a2WordAt mem live L st (h2q3k1alWord L c) →
    IMeets lim P p d [(st : ℤ), (L : ℤ)] mem live (100*(L+1))
      (fun _ μ' r' => (∀ y, Outside st (2*L) y → μ' y = mem y) ∧ live ⊆ r' ∧
        H2Q3K1a2WordAt μ' r' L st (h2q3k1alWord L (c+1)))

/-! ## The word procedure -/

/-- The part of `word` after the scan: registers `0 M, 1 k, 2 st, 3 out, 4 pw, 5 lc, 6 tb,
7 rg, 8 nR, 9 right, 10 oc, 11 L, 13–17` the scan words (`|private|, mask, |rareN|, |rareO|,
nbits`), `18–21` the good flag, `22–24` the three addresses, `25` the crop bit, `26–33` the band
cell, `34` the run plus `L`, `35–37` the run test, `38, 39` the flag, `40` the band address,
`41` the address of `2^|rareN|`. -/
def h2q3kftWB (a2 a3 : ℕ) : List Sm :=
  [.set 11 (v 0 +' v 1),
   .ld 13 (v 3), .ld 14 (v 3 +' k 1), .ld 15 (v 3 +' k 2), .ld 16 (v 3 +' k 3), .ld 17 (v 3 +' k 4),
   .set 18 (k 0), .cset (.eq (v 13) (v 0)) 18 (k 1),
   .set 19 (v 4), .cset (.eq (v 13) (v 0)) 19 (v 5 +' v 11 *' v 11 +' v 14),
   .ld 20 (v 19), .set 21 (v 18 *' v 20),
   .call a2 [v 5, v 0, v 11, v 2, k 3, v 4] 22,
   .call a2 [v 5, v 0, v 11, v 2 +' v 11, k 2, v 4] 23,
   .call a2 [v 5 +' v 0 *' v 11, v 1, v 11, v 2 +' v 11, k 1, v 4] 24,
   .call a3 [v 7, v 8, v 11, v 2] 25,
   .ld 26 (v 4 +' v 11), .set 27 (v 26 *' v 26), .ld 28 (v 4 +' v 0), .set 29 (v 28 *' v 28),
   .ld 30 (v 4 +' v 1),
   .set 31 (v 22), .set 32 (v 23), .cset (.eq (v 9) (k 1)) 31 (v 23),
   .cset (.eq (v 9) (k 1)) 32 (v 22),
   .set 33 (v 14 *' v 27 +' (v 17 *' v 30 +' v 24) *' v 29 +' v 31 *' v 28 +' v 32),
   .set 35 (v 15), .set 36 (v 16), .cset (.eq (v 9) (k 0)) 35 (v 16),
   .cset (.eq (v 9) (k 0)) 36 (v 15),
   .set 37 (k 0), .cset (.eq (v 35 +' v 11) (v 34 +' v 36)) 37 (k 1),
   .set 38 (v 21 *' v 25), .set 39 (v 38 *' v 37),
   .set 40 (v 4), .cset (.eq (v 39) (k 1)) 40 (v 6 +' v 33),
   .set 41 (v 4 +' v 15)]

/-- `word(M,k,st,out,pw,lc,tb,rg,nR,right,oc)`. -/
def h2q3kftWordBody (a1 a2 a3 : ℕ) : Stmt :=
  .call a1 [v 0, v 1, v 2, v 4, v 3] 12 ;; (.set 12 (k 0) ;;
  (.set 34 (M (v 10 +' k 1) +' (v 0 +' v 1)) ;;
  (smStmt (h2q3kftWB a2 a3) ;; .set 0 ((v 39 *' M (v 41)) *' M (v 40)))))

/-- The time of `word`. -/
def h2q3kftWordTime (c1 c2 c3 nR L : ℕ) : ℕ := (2000+c1+3*c2+c3)*((nR+1)*(L+1)^2)

/-- `word` returns the operand value of the word at `st`, and writes only the scan cells. -/
def H2q3kftWordSpec (ps : PlanStage) (c1 c2 c3 : ℕ) (A : H2Q3K1a2Addr) (p : ℕ) (P : Program) :
    Prop :=
  P[p]? = some (h2q3kftWordBody A.a1 A.a2 A.a3) →
  H2Q3K1a2ScanSpec c1 A P → H2Q3K1a2AddrSpec c2 A P → H2Q3K1a2CropSpec c3 A P →
  ∀ (lim : Limits) (d : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (mem : ℕ → ℤ) (live : Set ℤ)
    (oc lc tb st out pw rg nR : ℕ) (u : WalshOperandWords (mid x hp+outer x hp)),
    Std lim → d+6 ≤ lim.depth → ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word →
    nR ≤ ps.pairC → ps.pairC ≤ planPairC →
    Seg mem pw (powList 2 (mid x hp+outer x hp+1)) →
    oracleLightDenseSpan live pw (mid x hp+outer x hp+1) →
    plan.regions = Finset.range nR →
    H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) →
    H2Q3K1aLocAt mem live (mid x hp) (outer x hp) lc →
    H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right) tb →
    mem (oc+1) = h2q3k1aRun z → ((oc+1 : ℕ) : ℤ) ∈ live → oc+1 < lim.space →
    H2Q3K1a2WordAt mem live (mid x hp+outer x hp) st u →
    lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space →
    tb+8^(mid x hp+outer x hp) ≤ lim.space → pw+(mid x hp+outer x hp+1) ≤ lim.space →
    rg+nR*(mid x hp+outer x hp+2) ≤ lim.space → st+2*(mid x hp+outer x hp) ≤ lim.space →
    out+5 ≤ lim.space →
    lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ out →
    tb+8^(mid x hp+outer x hp) ≤ out → pw+(mid x hp+outer x hp+1) ≤ out →
    rg+nR*(mid x hp+outer x hp+2) ≤ out → st+2*(mid x hp+outer x hp) ≤ out → oc+2 ≤ out →
    IMeets lim P p d [((mid x hp : ℕ) : ℤ), ((outer x hp : ℕ) : ℤ), (st : ℤ), (out : ℤ), (pw : ℤ),
        (lc : ℤ), (tb : ℤ), (rg : ℤ), (nR : ℤ), (if right then 1 else 0 : ℤ), (oc : ℤ)] mem live
      (h2q3kftWordTime c1 c2 c3 nR (mid x hp+outer x hp))
      (fun ret μ' r' => ret = h2Q3KOp hn source plan b hb z right u ∧
        (∀ y, Outside out 5 y → μ' y = mem y) ∧ live ⊆ r')

/-! ## The driver -/

/-- The sub-part layout numbers: the context of `prep` at `pr = Wk`, then the word, then the scan
cells. `654+325·L = FLen` at `pairC = 324`. -/
def h2q3kftSt (pr L : ℕ) : ℕ := pr+(654+325*L)

/-- The prefix of the driver: `M, L, k, S, lc, cnt, tb, tab, pr, pw, rg, st, out`. -/
def h2q3kftPre (b : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 7), .call (b+1) [v 4] 5, .set 6 (v 5 -' v 4), .set 7 (v 5 +' v 5),
   .set 8 (v 7 +' k 8), .set 9 (v 8 *' v 8), .set 10 (v 3 +' (k 16 *' v 9)),
   .ld 11 (v 0 +' k 6), .set 12 (v 10 +' v 7 *' v 7 +' v 11), .set 13 (v 12 +' v 11),
   .set 14 (v 13 +' v 11), .set 15 (v 14 +' k 5), .set 16 (v 15 +' v 5 +' k 1),
   .set 17 (v 14 +' (k 654 +' k 325 *' v 5)), .set 18 (v 17 +' v 5 +' v 5), .set 20 (k 1)]

/-- The driver body. -/
def h2q3kftTopBody (b a4 : ℕ) : Stmt :=
  smStmt (h2q3kftPre b) ;;
  (Stmt.for 21 (v 5) (smStmt [.set 20 (v 20 *' k 12)]) ;;
  (.call a4 [v 0, v 2, v 14] 19 ;;
  (smStmt [.ld 22 (v 14 +' k 2)] ;;
  (Stmt.for 23 (v 7) (smStmt [.st (v 17 +' v 23) (k 0)]) ;;
  (Stmt.for 24 (v 20)
    (.call (b+3) ([4, 6, 17, 18, 15, 10, 12, 16, 22, 2, 3].map v) 25 ;;
      (.store (v 13 +' v 24) (v 25) ;; .call (b+2) ([17, 5].map v) 26)) ;; .skip)))))

/-- The library of the driver at `b`. -/
def h2q3kftLib (b a1 a2 a3 a4 : ℕ) : Program :=
  [h2q3kftTopBody b a4, pcCeilBody, h2q3kftIncBody, h2q3kftWordBody a1 a2 a3]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the value of `word` (math)

The operand value of a word is the product of three tests and a band read:
`op u = [crop] · [run] · 2^|rareN| · [card = M] · [Q ∈ good] · band(Q, bits, freq, middle)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3kft_cell_lt {M k : ℕ} (Q : WalshBandBlock M k) (normal freq : Fin k → Bool)
    (h : (Fin M → Bool) × (Fin M → Bool)) : h2q3k1aCell Q normal freq h < 8^(M+k) := by
  unfold h2q3k1aCell
  have h1 := h2q3k1ab_mask_lt Q.1
  have h2 := h2q3k1at_bits_lt normal
  have h3 := h2q3k1at_bits_lt freq
  have h4 := h2q3k1at_bits_lt h.1
  have h5 := h2q3k1at_bits_lt h.2
  have e1 : (4:ℕ)^(M+k) = 4^M*4^k := pow_add _ _ _
  have e2 : (8:ℕ)^(M+k) = 2^(M+k)*4^(M+k) := by
    rw [show (8:ℕ) = 2*4 by norm_num, mul_pow]
  have e3 : (4:ℕ)^M = 2^M*2^M := by rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]
  have e4 : (4:ℕ)^k = 2^k*2^k := by rw [show (4:ℕ) = 2*2 by norm_num, mul_pow]
  set A := h2q3k1aBits normal
  set F := h2q3k1aBits freq
  set H1 := h2q3k1aBits h.1
  set H2 := h2q3k1aBits h.2
  have hA : A*2^k+F < 4^k := by
    rw [e4]; nlinarith [Nat.zero_le (2^k)]
  have hH : H1*2^M+H2 < 4^M := by
    rw [e3]; nlinarith [Nat.zero_le (2^M)]
  have hmid : (A*2^k+F)*4^M+(H1*2^M+H2) < 4^(M+k) := by
    rw [e1]
    have : (A*2^k+F+1)*4^M ≤ 4^k*4^M := Nat.mul_le_mul_right _ hA
    nlinarith [Nat.zero_le (4^M)]
  have hm : h2q3k1aMask Q.1*4^(M+k) + 4^(M+k) ≤ 2^(M+k)*4^(M+k) :=
    by nlinarith [Nat.zero_le (4^(M+k))]
  rw [e2]
  have e5 : h2q3k1aMask Q.1*4^(M+k)+(A*2^k+F)*4^M+H1*2^M+H2 =
      h2q3k1aMask Q.1*4^(M+k)+((A*2^k+F)*4^M+(H1*2^M+H2)) := by ring
  nlinarith

open Classical in
/-- The operand value, from the global read. -/
theorem h2q3kft_op_formula {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (nR : ℕ) (hreg : plan.regions = Finset.range nR)
    (u : WalshOperandWords (mid x hp+outer x hp)) :
    h2Q3KOp hn source plan b hb z right u =
      if h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true then
        if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then
          (2:ℤ)^(alignedNormalRare u.1).card *
            walshGlobalRead right (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
              (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1
              (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2
              (h2q3k1aBand hn source plan b hb z right) u.1 u.2
        else 0
      else 0 := by
  rw [h2q3k1a_op_eq]
  unfold walshRegionalCrop walshGlobalOperand h2q3k1a2CropOk
  simp only [hreg, Finset.mem_range, decide_eq_true_eq]

open Classical in
/-- The register value of `word` is the operand value. `g` is the good-table bit read at the
mask, `ok` the flag product, `cellv` the band cell read at the address of the cell. -/
theorem h2q3kft_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (nR : ℕ) (hreg : plan.regions = Finset.range nR)
    (u : WalshOperandWords (mid x hp+outer x hp)) (g cr runeq : ℕ) (cellv : ℤ) (tbv : ℕ → ℤ)
    (hg : (alignedNormalPrivate u.1).card = mid x hp →
      g = if (∃ hc : (alignedNormalPrivate u.1).card = mid x hp,
        (⟨alignedNormalPrivate u.1, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp)) then 1 else 0)
    (hcr : cr = if h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true then 1 else 0)
    (hrun : runeq = if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then 1 else 0)
    (hband : ∀ (Q : WalshBandBlock (mid x hp) (outer x hp)) normal freq h,
      tbv (h2q3k1aCell Q normal freq h) = h2q3k1aBand hn source plan b hb z right Q normal freq h)
    (hcell : (if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) * g * cr * runeq = 1 →
      cellv = tbv (h2q3k1aMask (alignedNormalPrivate u.1)*(2^(mid x hp+outer x hp))^2 +
        (h2q3k1a2NBits u.1*2^(outer x hp) +
          h2q3k1aBits (walshRawAddress (APSP.PriceCertificate.deterministicBinaryLocatorMatrices
            (mid x hp) (outer x hp) Finset.univ).2 u.2 (1 : Fin 3)))*(2^(mid x hp))^2 +
        (if right then h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.2 (2 : Fin 3))
          else h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.1 (3 : Fin 4)))*2^(mid x hp) +
        (if right then h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.1 (3 : Fin 4))
          else h2q3k1aBits (walshRawAddress
            (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
              Finset.univ).1 u.2 (2 : Fin 3)))) ) :
    ((((if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) * g * cr * runeq : ℕ) : ℤ) *
        2^(alignedNormalRare u.1).card) * cellv = h2Q3KOp hn source plan b hb z right u := by
  rw [h2q3kft_op_formula hn source plan b hb z right nR hreg u]
  by_cases hC : (alignedNormalPrivate u.1).card = mid x hp
  · by_cases hQ : (⟨alignedNormalPrivate u.1, hC⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
        selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
    · have hg1 : g = 1 := by rw [hg hC]; simp [hC, hQ]
      by_cases hc1 : h2q3k1a2CropOk nR plan.sites (if right then plan.capR else plan.capL)
          (if right then plan.capL else plan.capR) u = true
      · by_cases hr1 : walshGlobalRun right u.1 u.2 = h2q3k1aRun z
        · have hcr1 : cr = 1 := by rw [hcr]; simp [hc1]
          have hrun1 : runeq = 1 := by rw [hrun]; simp [hr1]
          have hcv := hcell (by simp [hC, hg1, hcr1, hrun1])
          rw [hcv]
          simp only [hc1, hr1, if_true, hC, hg1, hcr1, hrun1]
          unfold walshGlobalRead
          simp only [hC, dif_pos, hQ, if_true]
          have := hband ⟨alignedNormalPrivate u.1, hC⟩
          unfold h2q3k1aCell at this
          have e1 : (2^(mid x hp+outer x hp))^2 = 4^(mid x hp+outer x hp) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have e2 : (2^(mid x hp))^2 = 4^(mid x hp) := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have hnb : h2q3k1a2NBits u.1 = h2q3k1aBits (fun j : Fin (outer x hp) =>
              decide (u.1 ((binaryLocatorIndex (mid x hp) (outer x hp)
                ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1)) := by
            unfold h2q3k1a2NBits; rw [dif_pos hC]
          rw [e1, e2, hnb]
          cases right
          · have key := this (fun j : Fin (outer x hp) => decide (u.1 ((binaryLocatorIndex (mid x hp)
              (outer x hp) ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1))
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2 u.2 1)
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1 u.1 3, walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp)
                (outer x hp) Finset.univ).1 u.2 2)
            simp only [Bool.false_eq_true, if_false, Nat.cast_one, one_mul, mul_one]
            rw [key]
          · have key := this (fun j : Fin (outer x hp) => decide (u.1 ((binaryLocatorIndex (mid x hp)
              (outer x hp) ⟨alignedNormalPrivate u.1, hC⟩) (Sum.inr j)) = 1))
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).2 u.2 1)
              (walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp)
                Finset.univ).1 u.2 2, walshRawAddress (deterministicBinaryLocatorMatrices (mid x hp)
                (outer x hp) Finset.univ).1 u.1 3)
            simp only [if_true, Nat.cast_one, one_mul, mul_one, Prod.swap]
            rw [key]
        · have hrun0 : runeq = 0 := by rw [hrun]; simp [hr1]
          simp [hrun0, hr1, hc1]
      · have hcr0 : cr = 0 := by rw [hcr]; simp [hc1]
        simp [hcr0, hc1]
    · have hg0 : g = 0 := by rw [hg hC]; simp [hC, hQ]
      simp only [hg0, mul_zero, zero_mul, Nat.cast_zero]
      unfold walshGlobalRead
      simp [hC, hQ]
  · have : (if (alignedNormalPrivate u.1).card = mid x hp then 1 else 0) = 0 := by simp [hC]
    rw [this]
    unfold walshGlobalRead
    simp [hC]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the odometer step (math)

`h2q3kftDig L c i` is the digit of `c` at position `i`. Adding one: the carry into position `i`
is `[Pr i ∣ c+1]`, the new digit is `(dig + carry) mod base`, and the carry out is
`[dig + carry = base]`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false

noncomputable section

theorem h2q3kftPr_pos (L i : ℕ) : 0 < h2q3kftPr L i := by
  unfold h2q3kftPr; split_ifs <;> positivity

theorem h2q3kftBs_pos (L i : ℕ) : 0 < h2q3kftBs L i := by
  unfold h2q3kftBs; split_ifs <;> norm_num

theorem h2q3kftPr_succ (L i : ℕ) : h2q3kftPr L (i+1) = h2q3kftPr L i * h2q3kftBs L i := by
  unfold h2q3kftPr h2q3kftBs
  by_cases h : i < L
  · by_cases h' : i+1 < L
    · simp [h, h', pow_succ]
    · obtain rfl : L = i+1 := by omega
      simp [pow_succ]
  · have h' : ¬ i+1 < L := by omega
    simp only [h, h', ite_false]
    have : i+1-L = (i-L)+1 := by omega
    rw [this, pow_succ]; ring

/-- The carry into position `i` of `c+1`. -/
def h2q3kftCar (L c i : ℕ) : ℕ := if h2q3kftPr L i ∣ c+1 then 1 else 0

theorem h2q3kftCar_zero (L c : ℕ) : h2q3kftCar L c 0 = 1 := by
  simp [h2q3kftCar, h2q3kftPr]

theorem h2q3kftCar_le (L c i : ℕ) : h2q3kftCar L c i ≤ 1 := by
  unfold h2q3kftCar; split_ifs <;> omega

theorem h2q3kft_div_succ (L c i : ℕ) :
    (c+1) / h2q3kftPr L i = c / h2q3kftPr L i + h2q3kftCar L c i := by
  unfold h2q3kftCar; exact Nat.succ_div

theorem h2q3kftDig_lt (L c i : ℕ) : h2q3kftDig L c i < h2q3kftBs L i :=
  Nat.mod_lt _ (h2q3kftBs_pos L i)

theorem h2q3kft_dvd_succ (q b : ℕ) (hb : 0 < b) : b ∣ q+1 ↔ q % b + 1 = b := by
  have hr := Nat.mod_lt q hb
  by_cases hb1 : b = 1
  · subst hb1; simp [Nat.mod_one]
  · have h1 : 1 % b = 1 := Nat.mod_eq_of_lt (by omega)
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, h1]
    constructor
    · intro h
      by_contra hne
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega
    · intro h; rw [h, Nat.mod_self]

/-- The carry out of position `i`. -/
theorem h2q3kftCar_succ (L c i : ℕ) :
    h2q3kftCar L c (i+1) = if h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i then 1 else 0 := by
  have hP := h2q3kftPr_pos L i
  have hb := h2q3kftBs_pos L i
  have hd := h2q3kftDig_lt L c i
  have hdiv := h2q3kft_div_succ L c i
  have key : h2q3kftPr L (i+1) ∣ c+1 ↔ (h2q3kftPr L i ∣ c+1 ∧
      h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i) := by
    rw [h2q3kftPr_succ]
    constructor
    · intro h
      have h1 : h2q3kftPr L i ∣ c+1 := Dvd.dvd.trans (Dvd.intro _ rfl) h
      refine ⟨h1, ?_⟩
      have he : h2q3kftCar L c i = 1 := by simp [h2q3kftCar, h1]
      obtain ⟨m, hm⟩ := h
      have hm2 : (c+1) / h2q3kftPr L i = h2q3kftBs L i * m := by
        rw [hm, Nat.mul_assoc]; exact Nat.mul_div_cancel_left _ hP
      rw [hdiv, he] at hm2
      have : h2q3kftBs L i ∣ c / h2q3kftPr L i + 1 := ⟨m, hm2⟩
      rw [h2q3kft_dvd_succ _ _ hb] at this
      rw [he]; exact this
    · rintro ⟨h1, h2⟩
      have he : h2q3kftCar L c i = 1 := by simp [h2q3kftCar, h1]
      rw [he] at h2
      have h3 : h2q3kftBs L i ∣ c / h2q3kftPr L i + 1 := (h2q3kft_dvd_succ _ _ hb).2 h2
      rw [← he, ← hdiv] at h3
      obtain ⟨m, hm⟩ := h3
      refine ⟨m, ?_⟩
      have := Nat.div_mul_cancel h1
      rw [hm] at this
      rw [← this]; ring
  unfold h2q3kftCar at *
  by_cases h : h2q3kftPr L (i+1) ∣ c+1
  · rw [if_pos h]; rw [if_pos (key.1 h).2]
  · rw [if_neg h, if_neg]
    intro h'
    apply h
    exact key.2 ⟨by by_contra hc; simp [hc] at h'; omega, h'⟩

/-- The new digit. -/
theorem h2q3kftDig_succ (L c i : ℕ) :
    h2q3kftDig L (c+1) i =
      h2q3kftDig L c i + h2q3kftCar L c i -
        h2q3kftBs L i * (if h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i then 1 else 0) := by
  have hb := h2q3kftBs_pos L i
  have hd := h2q3kftDig_lt L c i
  have he := h2q3kftCar_le L c i
  have e1 : h2q3kftDig L (c+1) i = (h2q3kftDig L c i + h2q3kftCar L c i) % h2q3kftBs L i := by
    unfold h2q3kftDig at *
    rw [h2q3kft_div_succ, Nat.mod_add_mod]
  rw [e1]
  by_cases hw : h2q3kftDig L c i + h2q3kftCar L c i = h2q3kftBs L i
  · rw [if_pos hw, hw, Nat.mod_self]; omega
  · rw [if_neg hw, Nat.mod_eq_of_lt (by omega)]; omega

theorem h2q3kftDig_lo {L c i : ℕ} (h : i < L) : h2q3kftDig L c i = c / 4^i % 4 := by
  simp [h2q3kftDig, h2q3kftPr, h2q3kftBs, h]

theorem h2q3kftDig_hi {L c j : ℕ} : h2q3kftDig L c (L+j) = c / 4^L / 3^j % 3 := by
  simp [h2q3kftDig, h2q3kftPr, h2q3kftBs, Nat.div_div_eq_div_mul]

/-- The word cells hold the digits. -/
theorem h2q3kft_wordAt_iff (mem : ℕ → ℤ) (live : Set ℤ) (L st c : ℕ) :
    H2Q3K1a2WordAt mem live L st (h2q3k1alWord L c) ↔
      (∀ i < 2*L, mem (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) ∧ oracleLightDenseSpan live st (2*L) := by
  unfold H2Q3K1a2WordAt
  constructor
  · rintro ⟨hA, hd⟩
    refine ⟨fun i hi => ?_, hd⟩
    by_cases h : i < L
    · have := (hA ⟨i, h⟩).1
      simp only [h2q3k1alWord] at this
      rw [this, h2q3kftDig_lo h]
    · have := (hA ⟨i-L, by omega⟩).2
      simp only [h2q3k1alWord] at this
      have e : st+L+(i-L) = st+i := by omega
      rw [e] at this
      rw [this, show i = L+(i-L) by omega, h2q3kftDig_hi]
      simp
  · rintro ⟨hA, hd⟩
    refine ⟨fun i => ⟨?_, ?_⟩, hd⟩
    · rw [hA i.val (by omega), h2q3kftDig_lo i.isLt]; rfl
    · rw [show st+L+i.val = st+(L+i.val) by ring, hA (L+i.val) (by omega), h2q3kftDig_hi]; rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the odometer step `inc` (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The environment of a call-free block. -/
def h2q3kftE0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

/-- The memory after `j` digit updates. -/
def h2q3kftIncMem (μ0 : ℕ → ℤ) (st L c j : ℕ) : ℕ → ℤ := fun y =>
  if st ≤ y ∧ y < st+j then ((h2q3kftDig L (c+1) (y-st) : ℕ) : ℤ) else μ0 y

/-- The state after the prefix. -/
def h2q3kftS0 (st L : ℕ) (μ : ℕ → ℤ) (r : Set ℤ) : SlSt :=
  smRun h2q3kftE0 [.set 2 (k 1)] (m3init [st, L] μ r)

theorem h2q3kftInc_step (s : SlSt) (st L j d e : ℕ) (h0 : s.ρ 0 = st) (h1 : s.ρ 1 = L)
    (h2 : s.ρ 2 = e) (h3 : s.ρ 3 = j) (hmj : s.μ (st+j) = (d : ℤ)) :
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 0 = st ∧ (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 1 = L ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 2 = (if d+e = (if j < L then 4 else 3) then 1 else 0) ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).ρ 3 = j ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).μ = Function.update s.μ (st+j)
      (((d+e-(if j < L then 4 else 3)*(if d+e = (if j < L then 4 else 3) then 1 else 0) : ℕ)) : ℤ) ∧
    (smRun h2q3kftE0 h2q3kftIncLoop s).r = insert ((st+j : ℕ) : ℤ) s.r := by
  by_cases hjL : j < L
  · simp only [hjL, ite_true]
    by_cases hw : d+e = 4 <;>
    simp [smRun, h2q3kftIncLoop, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, hmj, Cn.b,
      hjL, hw]
  · simp only [hjL, ite_false]
    by_cases hw : d+e = 3 <;>
    simp [smRun, h2q3kftIncLoop, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, hmj, Cn.b,
      hjL, hw]

theorem h2q3kftInc_iter (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) :
    ∀ j ≤ 2*L,
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 0 = st ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 1 = L ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 2 = h2q3kftCar L c j ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).ρ 3 = j ∧
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).μ = h2q3kftIncMem μ st L c j ∧
      r0 ⊆ (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).r ∧
      ∀ i < j, ((st+i : ℕ) : ℤ) ∈ (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j).r := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [smIter, h2q3kftS0, smRun, m3init, Sm.step, slEv, Function.update_apply,
      h2q3kftCar_zero, h2q3kftIncMem]
    funext y; simp [h2q3kftIncMem]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, hm, hr, hc⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
    have hdig : μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := hμ j (by omega)
    have hmj : s.μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := by
      rw [hm]; simp [h2q3kftIncMem, hdig]
    obtain ⟨g0, g1, g2, g3, g4, g5⟩ := h2q3kftInc_step s st L j _ _ h0 h1 h2 h3 hmj
    have hnew := h2q3kftDig_succ L c j
    have hcar := h2q3kftCar_succ L c j
    have hlt : h2q3kftBs L j = if j < L then 4 else 3 := rfl
    rw [← hlt] at g2 g4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using g0
    · simpa using g1
    · simp [g2, hcar]
    · simp
    · simp only [g4, hm]
      funext y
      by_cases hy : y = st+j
      · subst hy
        have : (h2q3kftDig L c j + h2q3kftCar L c j -
            if h2q3kftDig L c j + h2q3kftCar L c j = h2q3kftBs L j then h2q3kftBs L j else 0) =
            h2q3kftDig L (c+1) j := by rw [hnew]; split_ifs <;> simp
        simp [h2q3kftIncMem, Function.update_apply, this]
      · simp only [Function.update_apply, hy, if_false, h2q3kftIncMem]
        by_cases hy2 : st ≤ y ∧ y < st+j
        · simp [hy2, show st ≤ y ∧ y < st+(j+1) by omega]
        · have : ¬ (st ≤ y ∧ y < st+(j+1)) := by omega
          simp [hy2, this]
    · simp only [g5]; exact fun z hz => Or.inr (hr hz) |> fun h => by simpa using h
    · intro i hi
      simp only [g5]
      by_cases hij : i = j
      · subst hij; simp
      · exact Set.mem_insert_of_mem _ (hc i (by omega))

theorem h2q3kftInc_ok {lim : Limits} {P : Program} {d B : ℕ} (st L c : ℕ) (μ : ℕ → ℤ)
    (r0 : Set ℤ) (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ))
    (hr : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0) (hsp : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (h100 : 100 ≤ B) :
    ∀ j < 2*L, smOk h2q3kftE0 lim P d B h2q3kftIncLoop
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, hm, hr', hc⟩ := h2q3kftInc_iter st L c μ r0 hμ j hj.le
  generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
  have hdig : μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := hμ j hj
  have hmj : s.μ (st+j) = ((h2q3kftDig L c j : ℕ) : ℤ) := by
    rw [hm]; simp [h2q3kftIncMem, hdig]
  have hlive : ((st+j : ℕ) : ℤ) ∈ s.r := hr' (hr j hj)
  have hlive' : (st : ℤ)+j ∈ s.r := by exact_mod_cast hlive
  have hd := h2q3kftDig_lt L c j
  have he := h2q3kftCar_le L c j
  have hlt : h2q3kftBs L j = if j < L then 4 else 3 := rfl
  generalize h2q3kftDig L c j = d' at *
  generalize h2q3kftCar L c j = e' at *
  by_cases hjL : j < L
  · simp only [hjL, ite_true] at hlt
    rw [hlt] at hd
    by_cases hw : d'+e' = 4 <;>
    simp [smOk, h2q3kftIncLoop, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
      hmj, Cn.b, Cn.ok, hjL, hw, hlive] <;> and_intros <;> first | omega | exact hlive'
  · simp only [hjL, ite_false] at hlt
    rw [hlt] at hd
    by_cases hw : d'+e' = 3 <;>
    simp [smOk, h2q3kftIncLoop, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3,
      hmj, Cn.b, Cn.ok, hjL, hw, hlive] <;> and_intros <;> first | omega | exact hlive'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: `inc` meets its spec (`h2q3kft_inc_done`)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section


theorem h2q3kftInc_bodycost (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) (j : ℕ) (hj : j ≤ 2*L) :
    smCost h2q3kftE0 h2q3kftIncLoop (smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j) =
      38 := by
  obtain ⟨h0, h1, h2, h3, hm, hr', hc⟩ := h2q3kftInc_iter st L c μ r0 hμ j hj
  generalize smIter h2q3kftE0 h2q3kftIncLoop 3 (h2q3kftS0 st L μ r0) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3kftIncLoop, Cn.cost]

theorem h2q3kftInc_cost (st L c : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hμ : ∀ i < 2*L, μ (st+i) = ((h2q3kftDig L c i : ℕ) : ℤ)) :
    m3cost h2q3kftE0 [.set 2 (k 1)] h2q3kftIncLoop [] 3 (v 1 +' v 1) (2*L)
      (m3init [st, L] μ r0) ≤ 100*(L+1) := by
  unfold m3cost
  have : ∑ j ∈ Finset.range (2*L), (Expr.cost (v 1 +' v 1) + smCost h2q3kftE0 h2q3kftIncLoop
      (smIter h2q3kftE0 h2q3kftIncLoop 3 (smRun h2q3kftE0 [.set 2 (k 1)] (m3init [st, L] μ r0)) j)
      + 7) = ∑ j ∈ Finset.range (2*L), 48 := Finset.sum_congr rfl fun j hj => by
    have := h2q3kftInc_bodycost st L c μ r0 hμ j (Finset.mem_range.1 hj).le
    simp only [h2q3kftS0] at this
    rw [this]; simp [Expr.cost]
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3kft_inc_done (p : ℕ) (P : Program) : H2q3kftIncSpec p P := by
  intro hp lim d L st c mem live hS hd hsp hW
  obtain ⟨hμ, hdense⟩ := (h2q3kft_wordAt_iff mem live L st c).1 hW
  have hr : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ live := fun i hi => by
    have := hdense i (by positivity) (by exact_mod_cast hi)
    simpa using this
  set B := lim.word.toNat with hBdef
  have hB : (B : ℤ) ≤ lim.word := (Int.toNat_of_nonneg (by linarith [hS.const_le])).le
  have hsB : lim.space ≤ B := by have := hS.space_le; omega
  have h100 : 100 ≤ B := by have := hS.const_le; omega
  have hit := h2q3kftInc_iter st L c mem live hμ
  have hok := h2q3kftInc_ok (lim := lim) (P := P) (d := d) (B := B) st L c mem live hμ hr hsp hsB h100
  have h2LB : 2*L ≤ B := by omega
  refine (m3proc3_imeets (d := d) h2q3kftE0 hB [.set 2 (k 1)] [] h2q3kftIncLoop 3 (v 1 +' v 1)
    (2*L) [st, L] mem live hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, Sm.ok, slRok, Sm.step, slEv, m3init]; omega
  · simp [h2q3kftIncLoop, Sm.dest]
  · intro j hj
    have h1 : (smIter h2q3kftE0 h2q3kftIncLoop 3 (smRun h2q3kftE0 [.set 2 (k 1)]
        (m3init [st, L] mem live)) j).ρ 1 = L := (hit j hj).2.1
    simp only [slRok, slEv, h1]; exact ⟨⟨trivial, trivial, by omega⟩, by omega⟩
  · simp [smOk]
  · exact le_trans (by exact_mod_cast h2LB) hB
  · exact h2q3kftInc_cost st L c mem live hμ
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, hm, hr0, hc⟩ := hit (2*L) le_rfl
    simp only [m3fin] at h1 h2 h3
    have hm' : μ' = h2q3kftIncMem mem st L c (2*L) := by rw [h2]; exact hm
    have hc' : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r' := fun i hi => h3 (hc i hi)
    refine ⟨fun y hy => ?_, fun z hz => h3 (hr0 hz), ?_⟩
    · rw [hm']
      have : ¬ (st ≤ y ∧ y < st+2*L) := by
        rcases hy with hy | hy <;> omega
      simp [h2q3kftIncMem, this]
    · refine (h2q3kft_wordAt_iff μ' r' L st (c+1)).2 ⟨fun i hi => ?_, fun i h0 hi => ?_⟩
      · rw [hm']
        simp [h2q3kftIncMem, hi]
      · have := hc' i.toNat (by omega)
        have e : i = ((i.toNat : ℕ) : ℤ) := by omega
        rw [e]; simpa using this

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the register run of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The environment of `word` after the scan: the two helper calls return fixed values. A call
with six arguments is an address, one with four is the crop. -/
def h2q3kftWE (c2 c3 m1 m2 fr cr : ℕ) : SmEnv where
  O _ vals _ := if vals.length = 6 then
    (if vals.getD 4 0 = 3 then m1 else if vals.getD 4 0 = 2 then m2 else fr) else cr
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ vals := if vals.length = 6 then c2*((vals.getD 1 0+1)*(vals.getD 2 0+1))
    else c3*((vals.getD 1 0+1)*(vals.getD 2 0+1))

/-- The registers at the start of the part after the scan. -/
structure H2q3kftWIn (s : SlSt) (M k st out pw lc tb rg nR rt oc ρv : ℕ) : Prop where
  r0 : s.ρ 0 = M
  r1 : s.ρ 1 = k
  r2 : s.ρ 2 = st
  r3 : s.ρ 3 = out
  r4 : s.ρ 4 = pw
  r5 : s.ρ 5 = lc
  r6 : s.ρ 6 = tb
  r7 : s.ρ 7 = rg
  r8 : s.ρ 8 = nR
  r9 : s.ρ 9 = rt
  r34 : s.ρ 34 = ρv

/-- The values the part reads from memory. -/
structure H2q3kftWMem (μ : ℕ → ℤ) (M k out pw lc : ℕ) (card mask nr or nb g : ℕ) : Prop where
  c13 : μ out = (card : ℤ)
  c14 : μ (out+1) = (mask : ℤ)
  c15 : μ (out+2) = (nr : ℤ)
  c16 : μ (out+3) = (or : ℤ)
  c17 : μ (out+4) = (nb : ℤ)
  cg : μ (if card = M then lc+(M+k)*(M+k)+mask else pw) = (g : ℤ)
  pL : μ (pw+(M+k)) = ((2^(M+k) : ℕ) : ℤ)
  pM : μ (pw+M) = ((2^M : ℕ) : ℤ)
  pk : μ (pw+k) = ((2^k : ℕ) : ℤ)

/-- The flag of the run test. -/
def h2q3kftRunEq (rt L nr or ρv : ℕ) : ℕ :=
  if (if rt = 0 then or else nr)+L = ρv+(if rt = 0 then nr else or) then 1 else 0

/-- The band cell. -/
def h2q3kftCellV (M k mask nb fr m1 m2 rt : ℕ) : ℕ :=
  mask*(2^(M+k)*2^(M+k))+(nb*2^k+fr)*(2^M*2^M)+(if rt = 1 then m2 else m1)*2^M+
    (if rt = 1 then m1 else m2)

theorem h2q3kft_toNat_pow (n : ℕ) : ((2:ℤ)^n).toNat = 2^n := by
  have := Int.toNat_natCast (2^n)
  push_cast at this
  exact this

theorem h2q3kftWB_run {s : SlSt} {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr
    c2 c3 a2 a3 : ℕ} (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv)
    (hm : H2q3kftWMem s.μ M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1) :
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 39 =
      (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 41 = pw+nr ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).ρ 40 =
      (if (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv = 1 then
        tb+h2q3kftCellV M k mask nb fr m1 m2 rt else pw) ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).μ = s.μ ∧
    (smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s).r = s.r := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  obtain ⟨c13, c14, c15, c16, c17, cg, pL, pM, pk⟩ := hm
  rcases hrt with h | h <;> by_cases hc : card = M <;> simp only [hc, ite_true, ite_false] at cg <;>
  simp [h2q3kftWB, smRun, Sm.step, slEv, Function.update_apply, r0, r1, r2, r3, r4, r5, r6, r7, r8,
    r9, r34, c13, c14, c15, c16, c17, hc, cg, pL, pM, pk, Cn.b, h2q3kftWE, h2q3kftRunEq,
    h2q3kftCellV, h, h2q3kft_toNat_pow, ite_apply]

theorem h2q3kft_cell_num (M k mask nb fr h1 h2 : ℕ) (hmask : mask < 2^(M+k)) (hnb : nb < 2^k)
    (hfr : fr < 2^k) (h1l : h1 < 2^M) (h2l : h2 < 2^M) :
    mask*(2^(M+k)*2^(M+k))+(nb*2^k+fr)*(2^M*2^M)+h1*2^M+h2 < 8^(M+k) := by
  have e2 : (8:ℕ)^(M+k) = 2^(M+k)*(2^(M+k)*2^(M+k)) := by
    rw [← pow_add, ← pow_add, show (8:ℕ) = 2^3 by norm_num, ← pow_mul]
    congr 1; ring
  have e3 : (2^(M+k)*2^(M+k)) = 2^M*2^M*(2^k*2^k) := by
    rw [pow_add]; ring
  have hA : nb*2^k+fr < 2^k*2^k := by nlinarith [Nat.zero_le (2^k)]
  have hH : h1*2^M+h2 < 2^M*2^M := by nlinarith [Nat.zero_le (2^M)]
  have hmid : (nb*2^k+fr)*(2^M*2^M)+(h1*2^M+h2) < 2^(M+k)*2^(M+k) := by
    rw [e3]
    have : (nb*2^k+fr+1)*(2^M*2^M) ≤ 2^k*2^k*(2^M*2^M) := Nat.mul_le_mul_right _ hA
    nlinarith [Nat.zero_le (2^M*2^M)]
  have hm : (mask+1)*(2^(M+k)*2^(M+k)) ≤ 2^(M+k)*(2^(M+k)*2^(M+k)) :=
    Nat.mul_le_mul_right _ hmask
  rw [e2]
  nlinarith

set_option maxHeartbeats 8000000 in
/-- The side conditions of the part after the scan. -/
theorem h2q3kftWB_ok {lim : Limits} {P : Program} {d B : ℕ} {s : SlSt}
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv)
    (hm : H2q3kftWMem s.μ M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1)
    (hd : d < lim.depth) (hB : 2^(4*(M+k)+8) ≤ B) (hsB : lim.space ≤ B)
    (hsp1 : lc+((M+k)*(M+k)+2^(M+k)) ≤ lim.space) (hsp2 : tb+8^(M+k) ≤ lim.space)
    (hsp3 : pw+(M+k+1) ≤ lim.space) (hsp4 : out+5 ≤ lim.space) (hsp5 : st+2*(M+k) ≤ lim.space)
    (hρ : ρv ≤ 2*(M+k)+1)
    (hmask : mask < 2^(M+k)) (hnb : nb < 2^k) (hfr : fr < 2^k) (hm1 : m1 < 2^M) (hm2 : m2 < 2^M)
    (hcr : cr ≤ 1) (hg : card = M → g ≤ 1) (hnr : nr ≤ M+k) (hor : or ≤ M+k)
    (hl0 : (out : ℤ) ∈ s.r) (hl1 : (out : ℤ)+1 ∈ s.r) (hl2 : (out : ℤ)+2 ∈ s.r)
    (hl3 : (out : ℤ)+3 ∈ s.r) (hl4 : (out : ℤ)+4 ∈ s.r)
    (hlg : card = M → (lc : ℤ)+((M : ℤ)+k)*((M : ℤ)+k)+mask ∈ s.r) (hlp : (pw : ℤ) ∈ s.r)
    (hlL : (pw : ℤ)+((M : ℤ)+k) ∈ s.r) (hlM : (pw : ℤ)+M ∈ s.r) (hlk : (pw : ℤ)+k ∈ s.r)
    (hA1 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ), (M : ℤ), (M : ℤ)+k, (st : ℤ), 3, (pw : ℤ)] s.μ r0 (c2*((M+1)*(M+k+1)))
      fun ret μ' r' => ret = (m1 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hA2 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ), (M : ℤ), (M : ℤ)+k, (st : ℤ)+((M : ℤ)+k), 2, (pw : ℤ)] s.μ r0
      (c2*((M+1)*(M+k+1))) fun ret μ' r' => ret = (m2 : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hA3 : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a2 (d+1)
      [(lc : ℤ)+(M : ℤ)*((M : ℤ)+k), (k : ℤ), (M : ℤ)+k, (st : ℤ)+((M : ℤ)+k), 1, (pw : ℤ)]
      s.μ r0 (c2*((k+1)*(M+k+1))) fun ret μ' r' => ret = (fr : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r')
    (hC : ∀ r0 : Set ℤ, s.r ⊆ r0 → IMeets lim P a3 (d+1)
      [(rg : ℤ), (nR : ℤ), (M : ℤ)+k, (st : ℤ)] s.μ r0 (c3*((nR+1)*(M+k+1)))
      fun ret μ' r' => ret = (cr : ℤ) ∧ μ' = s.μ ∧ s.r ⊆ r') :
    smOk (h2q3kftWE c2 c3 m1 m2 fr cr) lim P d B (h2q3kftWB a2 a3) s := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  obtain ⟨c13, c14, c15, c16, c17, cg, pL, pM, pk⟩ := hm
  have hL4 : 4*(M+k)+8 ≤ B := le_trans (Nat.lt_two_pow_self (n := 4*(M+k)+8)).le hB
  have hP2 : 2^(M+k)*2^(M+k) ≤ B := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hB
  have hQ2 : 2^M*2^M ≤ B := by
    rw [← pow_add]; exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hB
  have h8 : 8^(M+k) ≤ B := by
    have : (8:ℕ)^(M+k) ≤ 2^(4*(M+k)+8) := by
      rw [show (8:ℕ) = 2^3 by norm_num, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact le_trans this hB
  have hn1 : 1 ≤ 2^M*2^M := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hn2 : 1 ≤ 2^(M+k)*2^(M+k) := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hcm := h2q3kft_cell_num M k mask nb fr
  have hnbk : nb*2^k ≤ nb*2^k+fr := Nat.le_add_right _ _
  have hAB : nb*2^k+fr ≤ (nb*2^k+fr)*(2^M*2^M) := Nat.le_mul_of_pos_right _ (by omega)
  have hmk : mask ≤ mask*(2^(M+k)*2^(M+k)) := Nat.le_mul_of_pos_right _ (by omega)
  have hlc2 : (M+k)*(M+k) + 2^(M+k) + lc ≤ B := by omega
  have hM1 : M ≤ M+k := by omega
  have hM2 : M*(M+k) ≤ (M+k)*(M+k) := Nat.mul_le_mul_right _ hM1
  have hcell1 := hcm m1 m2 hmask hnb hfr hm1 hm2
  have hcell2 := hcm m2 m1 hmask hnb hfr hm2 hm1
  have hB1 : 1 ≤ B := by omega
  have hgcr : card = M → g*cr ≤ 1 := fun hc => by
    have := Nat.mul_le_mul (hg hc) hcr; simpa using this
  rcases hrt with h | h <;> by_cases hc : card = M <;> simp only [hc, ite_true, ite_false] at cg <;>
  simp [h2q3kftWB, smOk, Sm.ok, smRun, Sm.step, slEv, slRok, Function.update_apply, r0, r1, r2,
    r3, r4, r5, r6, r7, r8, r9, r34, c13, c14, c15, c16, c17, hc, cg, pL, pM, pk, Cn.b, Cn.ok,
    h2q3kftWE, h2q3kftRunEq, h2q3kftCellV, h, h2q3kft_toNat_pow, ite_apply] <;>
  and_intros <;> first | omega | assumption | exact hlg hc | (intro _; omega) |
    (have := hgcr hc; split_ifs <;> omega) | skip

theorem h2q3kftWB_cost {s : SlSt}
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (hs : H2q3kftWIn s M k st out pw lc tb rg nR rt oc ρv) :
    smCost (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s =
      201 + 2*(c2*((M+1)*(M+k+1))) + c2*((k+1)*(M+k+1)) + c3*((nR+1)*(M+k+1)) := by
  obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r34⟩ := hs
  simp [h2q3kftWB, smCost, Sm.cost, Expr.Safe, Expr.cost, Cn.cost, Sm.step, slEv,
    Function.update_apply, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, h2q3kftWE, Cn.b, ite_apply]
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
# H2 / Q3, bank F1a, `fill` driver: small facts about the scan words
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3kft_rare_le {n : ℕ} (u : Fin n → Fin 4) : (alignedNormalRare u).card ≤ n := by
  have := Finset.card_le_univ (alignedNormalRare u)
  simpa using this

theorem h2q3kft_orare_le {n : ℕ} (u : Fin n → Fin 3) : (alignedOppositeRare u).card ≤ n := by
  have := Finset.card_le_univ (alignedOppositeRare u)
  simpa using this

theorem h2q3kft_nbits_lt {M k : ℕ} (N : Fin (M+k) → Fin 4) : h2q3k1a2NBits N < 2^k := by
  unfold h2q3k1a2NBits
  split_ifs
  · exact h2q3k1at_bits_lt _
  · exact Nat.two_pow_pos k

/-- The good-table bit at the mask of a word with `M` private sites. -/
theorem h2q3kft_good {M k : ℕ} (N : Fin (M+k) → Fin 4) (hC : (alignedNormalPrivate N).card = M)
    (mem : ℕ → ℤ) (lc : ℕ)
    (hG : ∀ Q : WalshBandBlock M k, mem (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    ∃ g : ℕ, mem (lc+(M+k)*(M+k)+h2q3k1aMask (alignedNormalPrivate N)) = (g : ℤ) ∧ g ≤ 1 ∧
      g = (if (∃ hc : (alignedNormalPrivate N).card = M,
        (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock M k) ∈ selectorPhysicalGoodCatalog M k)
        then 1 else 0) := by
  have h := hG ⟨alignedNormalPrivate N, hC⟩
  by_cases hQ : (⟨alignedNormalPrivate N, hC⟩ : WalshBandBlock M k) ∈
      selectorPhysicalGoodCatalog M k
  · refine ⟨1, ?_, le_rfl, ?_⟩
    · simpa [hQ] using h
    · simp [hC, hQ]
  · refine ⟨0, ?_, by omega, ?_⟩
    · simpa [hQ] using h
    · have : ¬ ∃ hc : (alignedNormalPrivate N).card = M,
          (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock M k) ∈ selectorPhysicalGoodCatalog M k := by
        rintro ⟨hc, h2⟩; exact hQ h2
      simp [this]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The flag of `word`. -/
def h2q3kftFlag (M k card g cr rt nr or ρv : ℕ) : ℕ :=
  (if card = M then 1 else 0)*g*cr*h2q3kftRunEq rt (M+k) nr or ρv

/-- The address of the band read. -/
def h2q3kftAddr (M k tb pw mask nb fr m1 m2 rt F : ℕ) : ℕ :=
  if F = 1 then tb+h2q3kftCellV M k mask nb fr m1 m2 rt else pw

/-- The tail of `word`, from the scan-flag reset. -/
def h2q3kftTail (a2 a3 : ℕ) : Stmt :=
  .set 12 (k 0) ;; (.set 34 (M (v 10 +' k 1) +' (v 0 +' v 1)) ;;
  (smStmt (h2q3kftWB a2 a3) ;; .set 0 ((v 39 *' M (v 41)) *' M (v 40))))

set_option maxHeartbeats 4000000 in
theorem h2q3kft_word_core {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hw0 : (0 : ℤ) ≤ lim.word)
    {M k st out pw lc tb rg nR rt oc ρv card mask nr or nb g m1 m2 fr cr c2 c3 a2 a3 : ℕ}
    (σ1 : State) (r1 : Set ℤ) (ρ0 : ℕ → ℕ) (hσ1 : ∀ x, x ≠ 12 → σ1.loc x = (ρ0 x : ℤ))
    (h0 : ρ0 0 = M) (h1 : ρ0 1 = k) (h2 : ρ0 2 = st) (h3 : ρ0 3 = out) (h4 : ρ0 4 = pw)
    (h5 : ρ0 5 = lc) (h6 : ρ0 6 = tb) (h7 : ρ0 7 = rg) (h8 : ρ0 8 = nR) (h9 : ρ0 9 = rt)
    (h10 : ρ0 10 = oc)
    (hsB : lim.space ≤ B) (hsp : oc+1 < lim.space) (hl : ((oc+1 : ℕ) : ℤ) ∈ r1)
    (hrunv : σ1.mem (oc+1) + ((M+k : ℕ) : ℤ) = (ρv : ℤ)) (hρb : ρv ≤ B)
    (hMk : M+k ≤ B)
    (hm : H2q3kftWMem σ1.mem M k out pw lc card mask nr or nb g) (hrt : rt = 0 ∨ rt = 1)
    (hok : smOk (h2q3kftWE c2 c3 m1 m2 fr cr) lim P d B (h2q3kftWB a2 a3)
      ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩)
    (hF : h2q3kftFlag M k card g cr rt nr or ρv ≤ 1)
    (hpwnr : σ1.mem (pw+nr) = ((2^nr : ℕ) : ℤ)) (hpwnr1 : pw+nr < lim.space)
    (hpwnr2 : ((pw+nr : ℕ) : ℤ) ∈ r1) (h2nr : 2^nr ≤ B)
    (haddr1 : h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv)
      < lim.space)
    (haddr2 : ((h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv)
      : ℕ) : ℤ) ∈ r1)
    (hbnd : |((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) * (2^nr : ℤ) *
      σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
        (h2q3kftFlag M k card g cr rt nr or ρv))| ≤ lim.word)
    {T : ℕ} (hT : 220+2*(c2*((M+1)*(M+k+1)))+c2*((k+1)*(M+k+1))+c3*((nR+1)*(M+k+1)) ≤ T) :
    IEnds lim P d (h2q3kftTail a2 a3) σ1 r1 T
      (fun σ' r' => σ'.loc 0 = ((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) * (2^nr : ℤ) *
        σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
          (h2q3kftFlag M k card g cr rt nr or ρv)) ∧ σ'.mem = σ1.mem ∧ r1 ⊆ r') := by
  have hWin : H2q3kftWIn ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩
      M k st out pw lc tb rg nR rt oc ρv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  set s3 : SlSt := ⟨Function.update (Function.update ρ0 12 0) 34 ρv, σ1.mem, r1⟩ with hs3
  have hrun := h2q3kftWB_run (s := s3) (c2 := c2) (c3 := c3) (m1 := m1) (m2 := m2) (fr := fr)
    (cr := cr) (a2 := a2) (a3 := a3) hWin hm hrt
  have hcost := h2q3kftWB_cost (s := s3) (c2 := c2) (c3 := c3) (m1 := m1) (m2 := m2) (fr := fr)
    (cr := cr) (a2 := a2) (a3 := a3) (card := card) (mask := mask) (nr := nr) (or := or)
    (nb := nb) (g := g) hWin
  obtain ⟨hr39, hr41, hr40, hrmu, hrr⟩ := hrun
  unfold h2q3kftTail
  have hρ12 : ∀ x, x ≠ 12 → (Function.update ρ0 12 0 x) = ρ0 x := fun x hx => by
    simp [Function.update_apply, hx]
  have hσ2 : (⟨Function.update σ1.loc 12 0, σ1.mem⟩ : State) =
      (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ := by
    have : Function.update σ1.loc 12 0 = fun x => ((Function.update ρ0 12 0 x : ℕ) : ℤ) := by
      funext x
      by_cases hx : x = 12
      · subst hx; simp
      · simp [Function.update_apply, hx, hσ1 x hx]
    simp only [SlSt.σ]; rw [this]
  have hB1 : (B : ℤ) ≤ lim.word := hB
  have e12 : IEnds lim P d (.set 12 (Expr.const 0)) σ1 r1 2
      (fun σ' r' => σ' = (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ ∧ r' = r1) :=
    IEnds.set (ESR.const (lim := lim) (σ := σ1) (r := r1) (n := 0) (by simpa using hw0)).1 trivial (by simp [Expr.cost]) ⟨by
      rw [← hσ2]; simp [Expr.val], rfl⟩
  have hs2 : ∀ x, (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ.loc x =
      ((Function.update ρ0 12 0 x : ℕ) : ℤ) := fun x => rfl
  have hMkz : ((M+k : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hMk) hB1
  have hocz : ((oc : ℕ) : ℤ) = ((Function.update ρ0 12 0 10 : ℕ) : ℤ) := by simp [h10]
  have e34 : IEnds lim P d (.set 34 (Expr.load (v 10 +' Expr.const 1) +' (v 0 +' v 1)))
      (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 9
      (fun σ' r' => σ' = s3.σ ∧ r' = r1) := by
    have hv10 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 10) (oc : ℕ) :=
      ESR.var (by rw [hs2]; simp [h10])
    have h1B : (1 : ℤ) ≤ lim.word :=
      le_trans (by exact_mod_cast le_trans (Nat.one_le_two_pow (n := nr)) h2nr) hB1
    have hk1 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (Expr.const 1) ((1 : ℕ) : ℤ) :=
      ESR.const (n := 1) h1B
    have hadd := ESR.addN hv10 hk1 (by
      have : oc + 1 ≤ B := by omega
      exact le_trans (by exact_mod_cast this) hB1)
    have hld := ESR.load hadd (z := oc+1) (w := σ1.mem (oc+1)) hsp rfl hl
    have hv0 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 0) (M : ℕ) :=
      ESR.var (by rw [hs2]; simp [h0])
    have hv1 : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1 (v 1) (k : ℕ) :=
      ESR.var (by rw [hs2]; simp [h1])
    have hMk' := ESR.addN hv0 hv1 hMkz
    have habs : |σ1.mem (oc+1) + ((M+k : ℕ) : ℤ)| ≤ lim.word := by
      rw [hrunv, abs_of_nonneg (Int.natCast_nonneg ρv)]
      exact le_trans (Int.ofNat_le.2 hρb) hB1
    have htot0 := ESR.add hld hMk' habs
    have htot : ESR lim (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ r1
        (Expr.load (v 10 +' Expr.const 1) +' (v 0 +' v 1)) (ρv : ℤ) := by
      rw [hrunv] at htot0; exact htot0
    refine IEnds.set htot.1 htot.2.2 (by simp [Expr.cost]) ⟨?_, rfl⟩
    rw [htot.2.1]
    have : Function.update (⟨Function.update ρ0 12 0, σ1.mem, r1⟩ : SlSt).σ.loc 34 (ρv : ℤ) =
        fun x => ((Function.update (Function.update ρ0 12 0) 34 ρv x : ℕ) : ℤ) := by
      funext x
      by_cases hx : x = 34
      · subst hx; simp
      · simp [Function.update_apply, hx, SlSt.σ]
    simp only [hs3, SlSt.σ] at this ⊢; rw [this]
  refine IEnds.seq 2 e12 ?_ (by omega)
  rintro _ r' ⟨rfl, hr1⟩
  rw [hr1]
  refine IEnds.seq 9 e34 ?_ (by omega)
  rintro _ r' ⟨rfl, hr1⟩
  rw [hr1]
  have hWB := smIEnds (h2q3kftWE c2 c3 m1 m2 fr cr) hB1 (h2q3kftWB a2 a3) s3 r1 subset_rfl hok
  have hcT : 11 + smCost (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s3 + 8 ≤ T := by
    rw [hcost]; linarith
  refine IEnds.seq _ hWB ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  have hsub : r1 ⊆ r' := by rw [hrr] at hr'; exact hr'
  set R := smRun (h2q3kftWE c2 c3 m1 m2 fr cr) (h2q3kftWB a2 a3) s3 with hR
  have hmem : ∀ z, R.σ.mem z = σ1.mem z := fun z => congrFun hrmu z
  have e39 : ESR lim R.σ r' (v 39) ((h2q3kftFlag M k card g cr rt nr or ρv : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 39 : ℕ) : ℤ) = _; rw [hr39]; rfl)
  have e41 : ESR lim R.σ r' (v 41) ((pw+nr : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 41 : ℕ) : ℤ) = _; rw [hr41])
  have e40 : ESR lim R.σ r' (v 40)
      ((h2q3kftAddr M k tb pw mask nb fr m1 m2 rt (h2q3kftFlag M k card g cr rt nr or ρv) : ℕ) : ℤ) :=
    ESR.var (by show ((R.ρ 40 : ℕ) : ℤ) = _; rw [hr40]; rfl)
  have eM41 := ESR.load e41 (z := pw+nr) (w := ((2^nr : ℕ) : ℤ)) hpwnr1 (by rw [hmem]; exact hpwnr)
    (hsub hpwnr2)
  have eM40 := ESR.load e40 (w := σ1.mem (h2q3kftAddr M k tb pw mask nb fr m1 m2 rt
      (h2q3kftFlag M k card g cr rt nr or ρv))) haddr1 (hmem _) (hsub haddr2)
  have hfl : (h2q3kftFlag M k card g cr rt nr or ρv * 2^nr : ℕ) ≤ B := by
    calc _ ≤ 1 * 2^nr := Nat.mul_le_mul_right _ hF
      _ ≤ B := by simpa using h2nr
  have e1 := ESR.mulN e39 eM41 (le_trans (by exact_mod_cast hfl) hB1)
  have e2 := ESR.mul e1 eM40 (by push_cast; exact hbnd)
  refine IEnds.set e2.1 e2.2.2 (by simp [Expr.cost]; omega) ⟨?_, ?_, hsub⟩
  · simp only [e2.2.1]; simp
  · exact funext hmem
end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the memory facts of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_pow_get {μ : ℕ → ℤ} {pw n i : ℕ} (hpw : Seg μ pw (powList 2 n)) (hi : i < n) :
    μ (pw+i) = ((2^i : ℕ) : ℤ) := by
  have := hpw i (by simpa [powList] using hi)
  simpa [powList] using this

/-- The memory record of `H2q3kftWMem`, from the scan words, the powers and the good table. -/
theorem h2q3kft_wmem {M k out pw lc : ℕ} (μ : ℕ → ℤ) (u : WalshOperandWords (M+k))
    (hseg : Seg μ out (h2q3k1a2Scan u)) (hpw : Seg μ pw (powList 2 (M+k+1)))
    (hG : ∀ Q : WalshBandBlock M k, μ (lc+(M+k)*(M+k)+h2q3k1aMask Q.1) =
      if Q ∈ selectorPhysicalGoodCatalog M k then 1 else 0) :
    ∃ g : ℕ, g ≤ 1 ∧
      H2q3kftWMem μ M k out pw lc (alignedNormalPrivate u.1).card
        (h2q3k1aMask (alignedNormalPrivate u.1)) (alignedNormalRare u.1).card
        (alignedOppositeRare u.2).card (h2q3k1a2NBits u.1) g ∧
      ((alignedNormalPrivate u.1).card = M →
        g = if (∃ hc : (alignedNormalPrivate u.1).card = M,
          (⟨alignedNormalPrivate u.1, hc⟩ : WalshBandBlock M k) ∈
            selectorPhysicalGoodCatalog M k) then 1 else 0) := by
  have s0 := hseg 0 (by simp [h2q3k1a2Scan])
  have s1 := hseg 1 (by simp [h2q3k1a2Scan])
  have s2 := hseg 2 (by simp [h2q3k1a2Scan])
  have s3 := hseg 3 (by simp [h2q3k1a2Scan])
  have s4 := hseg 4 (by simp [h2q3k1a2Scan])
  simp only [h2q3k1a2Scan, add_zero] at s0 s1 s2 s3 s4
  simp at s0 s1 s2 s3 s4
  have pL := h2q3kft_pow_get hpw (i := M+k) (by omega)
  have pM := h2q3kft_pow_get hpw (i := M) (by omega)
  have pk := h2q3kft_pow_get hpw (i := k) (by omega)
  have p0 := h2q3kft_pow_get hpw (i := 0) (by omega)
  by_cases hC : (alignedNormalPrivate u.1).card = M
  · obtain ⟨g, hg, hg1, hg2⟩ := h2q3kft_good u.1 hC μ lc hG
    refine ⟨g, hg1, ⟨?_, ?_, ?_, ?_, ?_, ?_, pL, pM, pk⟩, fun _ => hg2⟩
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · simpa [hC] using hg
  · refine ⟨1, le_rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, pL, pM, pk⟩, fun h => absurd h hC⟩
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · simpa [hC] using p0

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the helper calls of `word` after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_dense_nat {r : Set ℤ} {a b m : ℕ} {N : ℤ} (h : oracleLightDenseSpan r (a : ℤ) N)
    (hab : a ≤ b) (hbm : ((b+m : ℕ) : ℤ) ≤ a+N) : oracleLightDenseSpan r (b : ℤ) (m : ℤ) := by
  intro i hi0 hi
  push_cast at hbm
  have := h ((b : ℤ)-a+i) (by omega) (by omega)
  have e : (a : ℤ)+((b : ℤ)-a+i) = b+i := by ring
  rwa [e] at this

theorem h2q3kft_dense_mono {r r0 : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan r a n)
    (hr : r ⊆ r0) : oracleLightDenseSpan r0 a n := fun i h1 h2 => hr (h i h1 h2)

theorem h2q3kft_word_lt {M k dd : ℕ} {W : ℤ} (hdd : dd ≤ M+k)
    (hW : ((2^(4*(M+k)+8) : ℕ) : ℤ) ≤ W) : ((2^(dd+1)*(M+k+1) : ℕ) : ℤ) ≤ W := by
  refine le_trans ?_ hW
  have h1 : M+k+1 < 2^(M+k+1) := Nat.lt_two_pow_self
  have h2 : 2^(dd+1)*(M+k+1) ≤ 2^(dd+1)*2^(M+k+1) := Nat.mul_le_mul_left _ h1.le
  have h3 : 2^(dd+1)*2^(M+k+1) ≤ 2^(4*(M+k)+8) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast le_trans h2 h3

/-- One `addr` call, in the form the part after the scan expects. -/
theorem h2q3kft_addr_one {lim : Limits} {P : Program} {d c2 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (M k dd l mat st pw : ℕ)
    (Mx : Matrix (Fin dd) (Fin (M+k)) (ZMod 2)) (w : Fin (M+k) → Fin l) (letter : Fin l)
    (μ : ℕ → ℤ) (r : Set ℤ) (hS : Std lim) (hd : d+5 ≤ lim.depth) (hdd : dd ≤ M+k)
    (hW : ((2^(4*(M+k)+8) : ℕ) : ℤ) ≤ lim.word)
    (hmat : ∀ (i : Fin dd) (j : Fin (M+k)), μ (mat+i.val*(M+k)+j.val) = ((Mx i j).val : ℤ))
    (hdm : oracleLightDenseSpan r mat (dd*(M+k)))
    (hw : ∀ j : Fin (M+k), μ (st+j.val) = ((w j).val : ℤ)) (hds : oracleLightDenseSpan r st (M+k))
    (hpw : Seg μ pw (powList 2 (dd+1))) (hdp : oracleLightDenseSpan r pw (dd+1))
    (s1 : mat+dd*(M+k) ≤ lim.space) (s2 : st+(M+k) ≤ lim.space) (s3 : pw+(dd+1) ≤ lim.space) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(mat : ℤ),(dd : ℤ),((M+k : ℕ) : ℤ),(st : ℤ),((letter.val : ℕ) : ℤ),(pw : ℤ)] μ r0
      (c2*((dd+1)*(M+k+1)))
      (fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress Mx w letter) : ℤ) ∧ μ' = μ ∧
        r ⊆ r') := by
  intro r0 hr
  have := hAddr lim (d+1) M k dd l mat st pw Mx w letter μ r0 hS (by omega)
    (h2q3kft_word_lt hdd hW) hmat (h2q3kft_dense_mono hdm hr) hw (h2q3kft_dense_mono hds hr)
    hpw (h2q3kft_dense_mono hdp hr) s1 s2 s3
  refine this.mono le_rfl ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, h3 ▸ hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the post-scan context)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_pow_seg {μ : ℕ → ℤ} {pw n m : ℕ} (hpw : Seg μ pw (powList 2 n)) (hm : m ≤ n) :
    Seg μ pw (powList 2 m) := by
  intro i hi
  have := hpw i (by simp [powList] at hi ⊢; omega)
  simpa [powList] using this

/-- The context of `word` after the scan: the memory `μ` and live set `r` after `scan`. -/
structure H2q3kftPost (lim : Limits) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (oc lc tb st out pw rg nR : ℕ) (u : WalshOperandWords (mid x hp+outer x hp)) : Prop where
  pw_seg : Seg μ pw (powList 2 (mid x hp+outer x hp+1))
  pw_den : oracleLightDenseSpan r pw (mid x hp+outer x hp+1)
  reg : plan.regions = Finset.range nR
  rows : H2Q3K1a2RowsAt μ r (mid x hp+outer x hp) nR rg plan.sites
    (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR)
  loc : H2Q3K1aLocAt μ r (mid x hp) (outer x hp) lc
  band : H2Q3K1aBandAt μ r (h2q3k1aBand hn source plan b hb z right) tb
  run : μ (oc+1) = h2q3k1aRun z
  run_l : ((oc+1 : ℕ) : ℤ) ∈ r
  run_sp : oc+1 < lim.space
  word : H2Q3K1a2WordAt μ r (mid x hp+outer x hp) st u
  scan : Seg μ out (h2q3k1a2Scan u)
  scan_den : oracleLightDenseSpan r out 5
  s_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space
  s_tb : tb+8^(mid x hp+outer x hp) ≤ lim.space
  s_pw : pw+(mid x hp+outer x hp+1) ≤ lim.space
  s_rg : rg+nR*(mid x hp+outer x hp+2) ≤ lim.space
  s_st : st+2*(mid x hp+outer x hp) ≤ lim.space
  s_out : out+5 ≤ lim.space

/-- The three `addr` calls and the `crop` call of `word`, with their values. -/
theorem h2q3kft_calls {lim : Limits} {P : Program} {d c2 c3 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (hCrop : H2Q3K1a2CropSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)}
    (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hW : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word)
    (hP : H2q3kftPost lim hn source plan b hb z right μ r oc lc tb st out pw rg nR u) :
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ), (mid x hp : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ), 3, (pw : ℤ)] μ r0
      (c2*((mid x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.1
          (3 : Fin 4)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ), (mid x hp : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ)+((mid x hp : ℤ)+outer x hp),
        2, (pw : ℤ)] μ r0 (c2*((mid x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.2
          (2 : Fin 3)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a2 (d+1)
      [(lc : ℤ)+(mid x hp : ℤ)*((mid x hp : ℤ)+outer x hp), (outer x hp : ℤ),
        (mid x hp : ℤ)+outer x hp, (st : ℤ)+((mid x hp : ℤ)+outer x hp), 1, (pw : ℤ)]
      μ r0 (c2*((outer x hp+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = (h2q3k1aBits (walshRawAddress
          (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 u.2
          (1 : Fin 3)) : ℤ) ∧ μ' = μ ∧ r ⊆ r') ∧
    (∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P A.a3 (d+1)
      [(rg : ℤ), (nR : ℤ), (mid x hp : ℤ)+outer x hp, (st : ℤ)] μ r0
      (c3*((nR+1)*(mid x hp+outer x hp+1)))
      fun ret μ' r' => ret = ((if h2q3k1a2CropOk nR plan.sites
          (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u
          then 1 else 0 : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  obtain ⟨hpw, hdp, hreg, hrows, ⟨hΓ, hΞ, hG, hdl⟩, -, -, -, -, ⟨hwd, hdw⟩, -, -, s_lc, -, s_pw, s_rg,
    s_st, -⟩ := hP
  have hMk : mid x hp ≤ mid x hp+outer x hp := Nat.le_add_right _ _
  have hkM : outer x hp ≤ mid x hp+outer x hp := Nat.le_add_left _ _
  have hMM : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
    Nat.mul_le_mul_right _ hMk
  have hMM2 : mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) =
      (mid x hp+outer x hp)*(mid x hp+outer x hp) := by ring
  have hh1 : lc+mid x hp*(mid x hp+outer x hp) ≤
      lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) :=
    Nat.add_le_add_left (le_trans hMM (Nat.le_add_right _ _)) lc
  have hh2 : lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) ≤
      lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) := by
    rw [Nat.add_assoc, hMM2]; exact Nat.add_le_add_left (Nat.le_add_right _ _) lc
  have e1 : lc+mid x hp*(mid x hp+outer x hp) ≤ lim.space := le_trans hh1 s_lc
  have e2 : lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) ≤ lim.space :=
    le_trans hh2 s_lc
  have hdst : oracleLightDenseSpan r (st : ℤ) ((mid x hp : ℤ)+outer x hp) := by
    have := h2q3kft_dense_nat hdw (b := st) (m := mid x hp+outer x hp) le_rfl (by push_cast; omega)
    push_cast at this; exact this
  have hdst2 : oracleLightDenseSpan r ((st+(mid x hp+outer x hp) : ℕ) : ℤ)
      ((mid x hp : ℤ)+outer x hp) := by
    have := h2q3kft_dense_nat hdw (b := st+(mid x hp+outer x hp)) (m := mid x hp+outer x hp)
      (by omega) (by push_cast; omega)
    push_cast at this ⊢; exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (mid x hp) 4 lc st pw _ u.1 3 μ r hS hd
      hMk hW hΓ
      (by
        have := h2q3kft_dense_nat hdl (b := lc) (m := mid x hp*(mid x hp+outer x hp)) le_rfl
          (by exact_mod_cast hh1)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).1) hdst (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := mid x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e1 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (mid x hp) 3 lc (st+(mid x hp+outer x hp)) pw
      _ u.2 2 μ r hS hd hMk hW hΓ
      (by
        have := h2q3kft_dense_nat hdl (b := lc) (m := mid x hp*(mid x hp+outer x hp)) le_rfl
          (by exact_mod_cast hh1)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).2) hdst2 (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := mid x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e1 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · have := h2q3kft_addr_one hAddr (mid x hp) (outer x hp) (outer x hp) 3
      (lc+mid x hp*(mid x hp+outer x hp)) (st+(mid x hp+outer x hp)) pw
      _ u.2 1 μ r hS hd hkM hW
      (fun i j => by
        have := hΞ i j
        rw [show lc+mid x hp*(mid x hp+outer x hp)+i.val*(mid x hp+outer x hp)+j.val =
          lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val by ring]
        exact this)
      (by
        have := h2q3kft_dense_nat hdl (b := lc+mid x hp*(mid x hp+outer x hp))
          (m := outer x hp*(mid x hp+outer x hp)) (by omega) (by exact_mod_cast hh2)
        push_cast at this ⊢; exact this)
      (fun j => (hwd j).2) hdst2 (h2q3kft_pow_seg hpw (by omega))
      (by
        have := h2q3kft_dense_nat hdp (b := pw) (m := outer x hp+1) le_rfl (by push_cast; omega)
        push_cast at this ⊢; exact this)
      e2 (by omega) (by omega)
    intro r0 hr
    have h := this r0 hr
    simpa using h
  · intro r0 hr
    have := hCrop lim (d+1) (mid x hp+outer x hp) nR rg st plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u μ r0 hS
      (by omega) (by
        refine le_trans ?_ hW
        have : mid x hp+outer x hp+2 ≤ 2^(4*(mid x hp+outer x hp)+8) := by
          have := Nat.lt_two_pow_self (n := 4*(mid x hp+outer x hp)+8); omega
        exact_mod_cast this)
      ⟨hrows.1, h2q3kft_dense_mono hrows.2 hr⟩ ⟨hwd, h2q3kft_dense_mono hdw hr⟩ s_rg s_st
    refine (IMeets.mono (R := _) this le_rfl ?_ : IMeets lim P A.a3 (d+1) _ μ r0 _ _)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    refine ⟨by simpa using h1, h2, h3 ▸ hr⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

/-- The registers of `word` at entry. -/
def h2q3kftRegs (M k st out pw lc tb rg nR rt oc : ℕ) : List ℕ :=
  [M, k, st, out, pw, lc, tb, rg, nR, rt, oc]

theorem h2q3kft_frame_regs (M k st out pw lc tb rg nR rt oc : ℕ) (ret : ℤ) (x : ℕ) (hx : x ≠ 12) :
    frame (setLocal ((h2q3kftRegs M k st out pw lc tb rg nR rt oc).map (fun n : ℕ => (n : ℤ))) 12 ret) x
      = (((h2q3kftRegs M k st out pw lc tb rg nR rt oc).getD x 0 : ℕ) : ℤ) := by
  rw [← update_frame_setLocal, Function.update_of_ne hx]
  simp only [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : (h2q3kftRegs M k st out pw lc tb rg nR rt oc)[x]? <;> simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the side conditions of the part after the scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_runeq {M k : ℕ} (right : Bool) (u : WalshOperandWords (M+k)) (ρv : ℕ) :
    h2q3kftRunEq (if right then 1 else 0) (M+k) (alignedNormalRare u.1).card
      (alignedOppositeRare u.2).card ρv =
      if walshGlobalRun right u.1 u.2 = (ρv : ℤ)-((M+k : ℕ) : ℤ) then 1 else 0 := by
  cases right <;> simp [h2q3kftRunEq, walshGlobalRun] <;> split_ifs <;> omega

theorem h2q3kft_flag_le {M k card g cr rt nr or ρv : ℕ} (hg : card = M → g ≤ 1) (hcr : cr ≤ 1) :
    h2q3kftFlag M k card g cr rt nr or ρv ≤ 1 := by
  unfold h2q3kftFlag h2q3kftRunEq
  by_cases hc : card = M
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hg hc) with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcr with rfl | rfl <;> simp [hc] <;> split_ifs <;> simp
  · simp [hc]


/-- The band cell of the part after the scan is the cell of the band table. -/
theorem h2q3kft_cellV_eq (M k mask nb fr m1 m2 : ℕ) (right : Bool) :
    h2q3kftCellV M k mask nb fr m1 m2 (if right then 1 else 0) =
      mask*(2^(M+k))^2 + (nb*2^k+fr)*(2^M)^2 + (if right then m2 else m1)*2^M +
        (if right then m1 else m2) := by
  cases right <;> simp [h2q3kftCellV, pow_two]

theorem h2q3kft_cast_le (a : ℕ) {w : ℤ} (hw : 0 ≤ w) (h : (a : ℤ) ≤ w) : a ≤ w.toNat :=
  (Int.le_toNat hw).2 h

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the part of `word` after the scan (the run)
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

set_option maxHeartbeats 4000000 in
theorem h2q3kft_tail {lim : Limits} {P : Program} {d c2 c3 : ℕ} {A : H2Q3K1a2Addr}
    (hAddr : H2Q3K1a2AddrSpec c2 A P) (hCrop : H2Q3K1a2CropSpec c3 A P)
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)} (ret : ℤ)
    (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hW : ((2^(4*(mid x hp+outer x hp)+8) : ℕ) : ℤ) ≤ lim.word)
    (hP : H2q3kftPost lim hn source plan b hb z right μ r oc lc tb st out pw rg nR u)
    {T : ℕ} (hT : 220+2*(c2*((mid x hp+1)*(mid x hp+outer x hp+1)))+
      c2*((outer x hp+1)*(mid x hp+outer x hp+1))+c3*((nR+1)*(mid x hp+outer x hp+1)) ≤ T) :
    IEnds lim P d (h2q3kftTail A.a2 A.a3)
      ⟨frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret), μ⟩ r T
      (fun σ' r' => σ'.loc 0 = h2Q3KOp hn source plan b hb z right u ∧ σ'.mem = μ ∧ r ⊆ r') := by
  obtain ⟨ca1, ca2, ca3, cc⟩ := h2q3kft_calls hAddr hCrop hn source plan b hb z right μ r hS hd hW hP
  obtain ⟨g, hg1, hmem, hgdef⟩ := h2q3kft_wmem μ u hP.scan hP.pw_seg hP.loc.2.2.1
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.1 (3 : Fin 4)) :=
    ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m2, m2 = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).1 u.2 (2 : Fin 3)) :=
    ⟨_, rfl⟩
  obtain ⟨fr, hfr⟩ : ∃ fr, fr = h2q3k1aBits (walshRawAddress
    (deterministicBinaryLocatorMatrices (mid x hp) (outer x hp) Finset.univ).2 u.2 (1 : Fin 3)) :=
    ⟨_, rfl⟩
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = (if h2q3k1a2CropOk nR plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR) u
      then 1 else 0 : ℕ) := ⟨_, rfl⟩
  rw [← hm1] at ca1
  rw [← hm2] at ca2
  rw [← hfr] at ca3
  rw [← hcr] at cc
  have hm1l : m1 < 2^(mid x hp) := by rw [hm1]; exact h2q3k1at_bits_lt _
  have hm2l : m2 < 2^(mid x hp) := by rw [hm2]; exact h2q3k1at_bits_lt _
  have hfrl : fr < 2^(outer x hp) := by rw [hfr]; exact h2q3k1at_bits_lt _
  have hcr1 : cr ≤ 1 := by rw [hcr]; split_ifs <;> simp
  have hw0 : (0:ℤ) ≤ lim.word := le_trans (by positivity) hW
  have hB : ((lim.word.toNat : ℕ) : ℤ) ≤ lim.word := (Int.toNat_of_nonneg hw0).le
  have hWB : 2^(4*(mid x hp+outer x hp)+8) ≤ lim.word.toNat := h2q3kft_cast_le _ hw0 hW
  have hsB : lim.space ≤ lim.word.toNat := h2q3kft_cast_le _ hw0 hS.space_le
  have hlt8 := Nat.lt_two_pow_self (n := 4*(mid x hp+outer x hp)+8)
  obtain ⟨ρv, hρv⟩ : ∃ ρv, ρv = (finProdFinEquiv.symm z).2.val := ⟨_, rfl⟩
  have hρlt : ρv < 2*(mid x hp+outer x hp)+1 := by rw [hρv]; exact Fin.isLt _
  have hrunv : μ (oc+1) + (((mid x hp+outer x hp : ℕ)) : ℤ) = (ρv : ℤ) := by
    rw [hP.run, hρv]; unfold h2q3k1aRun; ring
  have hrt : (if right then 1 else 0 : ℕ) = 0 ∨ (if right then 1 else 0 : ℕ) = 1 := by
    cases right <;> simp
  obtain ⟨hcard, hmask', hnr, hor, hnb⟩ : True ∧ h2q3k1aMask (alignedNormalPrivate u.1) <
      2^(mid x hp+outer x hp) ∧ (alignedNormalRare u.1).card ≤ mid x hp+outer x hp ∧
      (alignedOppositeRare u.2).card ≤ mid x hp+outer x hp ∧
      h2q3k1a2NBits u.1 < 2^(outer x hp) :=
    ⟨trivial, h2q3k1ab_mask_lt _, h2q3kft_rare_le _, h2q3kft_orare_le _, h2q3kft_nbits_lt _⟩
  have hgc : (alignedNormalPrivate u.1).card = mid x hp → g ≤ 1 := fun _ => hg1
  have hF := h2q3kft_flag_le (M := mid x hp) (k := outer x hp)
    (card := (alignedNormalPrivate u.1).card) (g := g) (cr := cr)
    (rt := if right then 1 else 0) (nr := (alignedNormalRare u.1).card)
    (or := (alignedOppositeRare u.2).card) (ρv := ρv) hgc hcr1
  obtain ⟨ρ0, hρ0⟩ : ∃ ρ0 : ℕ → ℕ, ρ0 = fun i =>
      (h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc).getD i 0 :=
    ⟨_, rfl⟩
  have hσ1 : ∀ y, y ≠ 12 → (frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret) y : ℤ) = (ρ0 y : ℤ) := by
    intro y hy; rw [hρ0]; exact h2q3kft_frame_regs _ _ _ _ _ _ _ _ _ _ _ ret y hy
  have h0 : ρ0 0 = mid x hp := by rw [hρ0]; rfl
  have h1 : ρ0 1 = outer x hp := by rw [hρ0]; rfl
  have h2 : ρ0 2 = st := by rw [hρ0]; rfl
  have h3 : ρ0 3 = out := by rw [hρ0]; rfl
  have h4 : ρ0 4 = pw := by rw [hρ0]; rfl
  have h5 : ρ0 5 = lc := by rw [hρ0]; rfl
  have h6 : ρ0 6 = tb := by rw [hρ0]; rfl
  have h7 : ρ0 7 = rg := by rw [hρ0]; rfl
  have h8 : ρ0 8 = nR := by rw [hρ0]; rfl
  have h9 : ρ0 9 = (if right then 1 else 0) := by rw [hρ0]; rfl
  have h10 : ρ0 10 = oc := by rw [hρ0]; rfl
  have hWin : H2q3kftWIn ⟨Function.update (Function.update ρ0 12 0) 34 ρv, μ, r⟩
      (mid x hp) (outer x hp) st out pw lc tb rg nR (if right then 1 else 0) oc ρv := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Function.update_apply, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  have hden : ∀ i : ℕ, i < 5 → ((out : ℤ)+i) ∈ r := fun i hi =>
    hP.scan_den i (Int.natCast_nonneg _) (by exact_mod_cast hi)
  have hok := h2q3kftWB_ok (lim := lim) (P := P) (d := d) (B := lim.word.toNat)
    (s := ⟨Function.update (Function.update ρ0 12 0) 34 ρv, μ, r⟩)
    (c2 := c2) (c3 := c3) (a2 := A.a2) (a3 := A.a3) (m1 := m1) (m2 := m2) (fr := fr) (cr := cr)
    hWin hmem hrt (by omega) hWB hsB hP.s_lc hP.s_tb hP.s_pw hP.s_out hP.s_st (by omega)
    hmask' hnb hfrl hm1l hm2l hcr1 hgc hnr hor
    (by simpa using hden 0 (by norm_num)) (by simpa using hden 1 (by norm_num))
    (by simpa using hden 2 (by norm_num)) (by simpa using hden 3 (by norm_num))
    (by simpa using hden 4 (by norm_num))
    (fun hc => by
      have := hP.loc.2.2.2 (((mid x hp+outer x hp)*(mid x hp+outer x hp)+
        h2q3k1aMask (alignedNormalPrivate u.1) : ℕ) : ℤ) (Int.natCast_nonneg _) (by
          push_cast
          have : ((h2q3k1aMask (alignedNormalPrivate u.1) : ℕ) : ℤ) < 2^(mid x hp+outer x hp) := by
            exact_mod_cast hmask'
          linarith)
      convert this using 1; push_cast; ring)
    (by simpa using hP.pw_den 0 (by norm_num) (by omega))
    (by simpa using hP.pw_den ((mid x hp+outer x hp : ℕ) : ℤ) (by omega) (by push_cast; omega))
    (by simpa using hP.pw_den (mid x hp : ℤ) (by omega) (by push_cast; omega))
    (by simpa using hP.pw_den (outer x hp : ℤ) (by omega) (by push_cast; omega))
    ca1 ca2 ca3 cc
  have hnrB : (alignedNormalRare u.1).card ≤ lim.word.toNat := by
    have : (alignedNormalRare u.1).card ≤ mid x hp+outer x hp := hnr
    omega
  have hrunE : h2q3kftRunEq (if right then 1 else 0) (mid x hp+outer x hp)
      (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv =
      if walshGlobalRun right u.1 u.2 = h2q3k1aRun z then 1 else 0 := by
    rw [h2q3kft_runeq right u ρv]
    unfold h2q3k1aRun; rw [← hρv]
  have hcell : h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv = 1 →
      μ (h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
        (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
        (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
          (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)) =
      μ (tb + (h2q3k1aMask (alignedNormalPrivate u.1)*(2^(mid x hp+outer x hp))^2 +
        (h2q3k1a2NBits u.1*2^(outer x hp) + fr)*(2^(mid x hp))^2 +
        (if right then m2 else m1)*2^(mid x hp) + (if right then m1 else m2))) := by
    intro hf
    unfold h2q3kftAddr; rw [if_pos hf, h2q3kft_cellV_eq]
  have hval := h2q3kft_val hn source plan b hb z right nR hP.reg u g cr _
    (μ (h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
        (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
        (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
          (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)))
    (fun c => μ (tb+c)) hgdef hcr hrunE
    (fun Q n f h => hP.band.1 Q n f h)
    (by
      intro hf
      have := hcell hf
      subst hm1 hm2 hfr
      exact this)
  have hcl : ∀ rt, (rt = 0 ∨ rt = 1) → h2q3kftCellV (mid x hp) (outer x hp)
      (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2 rt <
        8^(mid x hp+outer x hp) := by
    intro rt h
    rcases h with rfl | rfl
    · simpa [h2q3kftCellV] using h2q3kft_cell_num (mid x hp) (outer x hp) _ _ fr m1 m2 hmask' hnb hfrl hm1l hm2l
    · simpa [h2q3kftCellV] using h2q3kft_cell_num (mid x hp) (outer x hp) _ _ fr m2 m1 hmask' hnb hfrl hm2l hm1l
  have haddr : h2q3kftAddr (mid x hp) (outer x hp) tb pw (h2q3k1aMask (alignedNormalPrivate u.1))
      (h2q3k1a2NBits u.1) fr m1 m2 (if right then 1 else 0)
      (h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)
      < lim.space ∧ ((h2q3kftAddr (mid x hp) (outer x hp) tb pw
        (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv) : ℕ) : ℤ) ∈ r := by
    by_cases hf : h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv = 1
    · unfold h2q3kftAddr; rw [ite_cond_eq_true _ _ (by simp [hf])]
      have := hcl _ hrt
      refine ⟨by have := hP.s_tb; omega, ?_⟩
      have h8 := hP.band.2 ((h2q3kftCellV (mid x hp) (outer x hp)
        (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) : ℕ) : ℤ) (Int.natCast_nonneg _) (by exact_mod_cast this)
      push_cast at h8 ⊢; exact h8
    · unfold h2q3kftAddr; rw [ite_cond_eq_false _ _ (by simp [hf])]
      refine ⟨by have := hP.s_pw; omega, ?_⟩
      simpa using hP.pw_den 0 (by norm_num) (by omega)
  have hval' : ((h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv
        : ℕ) : ℤ) * (2^(alignedNormalRare u.1).card : ℤ) * μ (h2q3kftAddr (mid x hp) (outer x hp)
        tb pw (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv)) =
      h2Q3KOp hn source plan b hb z right u := hval
  have hbnd : |((h2q3kftFlag (mid x hp) (outer x hp) (alignedNormalPrivate u.1).card g cr
        (if right then 1 else 0) (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv
        : ℕ) : ℤ) * (2^(alignedNormalRare u.1).card : ℤ) * μ (h2q3kftAddr (mid x hp) (outer x hp)
        tb pw (h2q3k1aMask (alignedNormalPrivate u.1)) (h2q3k1a2NBits u.1) fr m1 m2
        (if right then 1 else 0) (h2q3kftFlag (mid x hp) (outer x hp)
          (alignedNormalPrivate u.1).card g cr (if right then 1 else 0)
          (alignedNormalRare u.1).card (alignedOppositeRare u.2).card ρv))| ≤ lim.word := by
    rw [hval']
    refine le_trans (h2q3kw_op_abs hn source plan b hb z right u) (le_trans ?_ hW)
    have : 2^(mid x hp+outer x hp)*2^(outer x hp) ≤ 2^(4*(mid x hp+outer x hp)+8) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast this
  have hpwnr2 : (((pw+(alignedNormalRare u.1).card : ℕ)) : ℤ) ∈ r := by
    have hnr1 : (alignedNormalRare u.1).card < mid x hp+outer x hp+1 := by omega
    have hnr2 : ((alignedNormalRare u.1).card : ℤ) < (mid x hp : ℤ)+outer x hp+1 := by
      exact_mod_cast hnr1
    have := hP.pw_den ((alignedNormalRare u.1).card : ℤ) (Int.natCast_nonneg _) hnr2
    push_cast; exact this
  have hcore := h2q3kft_word_core (lim := lim) (P := P) (d := d) (B := lim.word.toNat) hB hw0
    (M := mid x hp) (k := outer x hp) (st := st) (out := out) (pw := pw) (lc := lc) (tb := tb)
    (rg := rg) (nR := nR) (rt := if right then 1 else 0) (oc := oc) (ρv := ρv)
    (c2 := c2) (c3 := c3) (a2 := A.a2) (a3 := A.a3) (m1 := m1) (m2 := m2) (fr := fr) (cr := cr)
    ⟨frame (setLocal ((h2q3kftRegs (mid x hp) (outer x hp) st out pw lc tb rg nR
        (if right then 1 else 0) oc).map (fun n : ℕ => (n : ℤ))) 12 ret), μ⟩ r ρ0 hσ1
    h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hsB hP.run_sp hP.run_l hrunv (by omega) (by omega) hmem hrt
    hok (h2q3kft_flag_le hgc hcr1) (h2q3kft_pow_get hP.pw_seg (by omega)) (by have := hP.s_pw; omega)
    hpwnr2
    (by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) (by omega :
        (alignedNormalRare u.1).card ≤ 4*(mid x hp+outer x hp)+8)) hWB)
    haddr.1 haddr.2 hbnd hT
  exact hcore.mono le_rfl (fun σ' r' h => ⟨by rw [h.1]; exact hval', h.2.1, h.2.2⟩)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill` driver: the post-scan context from the entry context
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3kft_idx_lt {i j a c : ℕ} (hi : i < a) (hj : j < c) : i*c+j < a*c := by
  calc i*c+j < i*c+c := by omega
    _ = (i+1)*c := by ring
    _ ≤ a*c := Nat.mul_le_mul_right c hi

theorem h2q3kft_post_of {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (z : Fin (h2QReqs x hp)) (right : Bool) {mem μ' : ℕ → ℤ} {live r' : Set ℤ}
    {oc lc tb st out pw rg nR : ℕ} {u : WalshOperandWords (mid x hp+outer x hp)}
    (hag : ∀ y, y < out → μ' y = mem y) (hsub : live ⊆ r')
    (hpw : Seg mem pw (powList 2 (mid x hp+outer x hp+1)))
    (hdpw : oracleLightDenseSpan live pw (mid x hp+outer x hp+1))
    (hreg : plan.regions = Finset.range nR)
    (hrows : H2Q3K1a2RowsAt mem live (mid x hp+outer x hp) nR rg plan.sites
      (if right then plan.capR else plan.capL) (if right then plan.capL else plan.capR))
    (hloc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) lc)
    (hband : H2Q3K1aBandAt mem live (h2q3k1aBand hn source plan b hb z right) tb)
    (hrun : mem (oc+1) = h2q3k1aRun z) (hlive : ((oc+1 : ℕ) : ℤ) ∈ live) (hsp : oc+1 < lim.space)
    (hword : H2Q3K1a2WordAt mem live (mid x hp+outer x hp) st u)
    (hsc : Seg μ' out (h2q3k1a2Scan u)) (hdo : oracleLightDenseSpan r' out 5)
    (s_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ lim.space)
    (s_tb : tb+8^(mid x hp+outer x hp) ≤ lim.space)
    (s_pw : pw+(mid x hp+outer x hp+1) ≤ lim.space)
    (s_rg : rg+nR*(mid x hp+outer x hp+2) ≤ lim.space)
    (s_st : st+2*(mid x hp+outer x hp) ≤ lim.space) (s_out : out+5 ≤ lim.space)
    (o_lc : lc+((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp)) ≤ out)
    (o_tb : tb+8^(mid x hp+outer x hp) ≤ out) (o_pw : pw+(mid x hp+outer x hp+1) ≤ out)
    (o_rg : rg+nR*(mid x hp+outer x hp+2) ≤ out) (o_st : st+2*(mid x hp+outer x hp) ≤ out)
    (o_oc : oc+2 ≤ out) :
    H2q3kftPost lim hn source plan b hb z right μ' r' oc lc tb st out pw rg nR u := by
  have mono : ∀ {a n : ℤ}, oracleLightDenseSpan live a n → oracleLightDenseSpan r' a n :=
    fun h => h2q3kft_dense_mono h hsub
  refine ⟨?_, mono hdpw, hreg, ?_, ?_, ?_, ?_, hsub hlive, hsp, ?_, hsc, hdo, s_lc, s_tb, s_pw, s_rg,
    s_st, s_out⟩
  · intro i hi
    have hi' : i < mid x hp+outer x hp+1 := by simpa [powList] using hi
    rw [hag (pw+i) (by omega)]; exact hpw i hi
  · refine ⟨fun rr hrr => ?_, mono hrows.2⟩
    obtain ⟨h1, h2, h3⟩ := hrows.1 rr hrr
    have hb1 : rr*(mid x hp+outer x hp+2) + (mid x hp+outer x hp+2) ≤
        nR*(mid x hp+outer x hp+2) := by
      have := Nat.mul_le_mul_right (mid x hp+outer x hp+2) (show rr+1 ≤ nR from hrr)
      linarith
    refine ⟨fun t => ?_, ?_, ?_⟩
    · refine (hag _ ?_).trans (h1 t)
      have := t.2; omega
    · refine (hag _ ?_).trans (h2)
      omega
    · refine (hag _ ?_).trans (h3)
      omega
  · obtain ⟨hG, hX, hQ, hd⟩ := hloc
    refine ⟨fun i j => ?_, fun i j => ?_, fun Q => ?_, mono hd⟩
    · have h1' := h2q3kft_idx_lt i.2 j.2
      have h2' : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      refine (hag _ ?_).trans (hG i j)
      calc lc+i.val*(mid x hp+outer x hp)+j.val = lc+(i.val*(mid x hp+outer x hp)+j.val) := by ring
        _ < lc+mid x hp*(mid x hp+outer x hp) := Nat.add_lt_add_left h1' lc
        _ ≤ out := le_trans (Nat.add_le_add_left (le_trans h2' (Nat.le_add_right _ _)) lc) o_lc
    · have h1' := h2q3kft_idx_lt (a := outer x hp) (c := mid x hp+outer x hp) i.2 j.2
      have e2 : (mid x hp+outer x hp)*(mid x hp+outer x hp) =
          mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) := by ring
      refine (hag _ ?_).trans (hX i j)
      calc lc+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val =
            lc+mid x hp*(mid x hp+outer x hp)+(i.val*(mid x hp+outer x hp)+j.val) := by ring
        _ < lc+mid x hp*(mid x hp+outer x hp)+outer x hp*(mid x hp+outer x hp) :=
            Nat.add_lt_add_left h1' _
        _ ≤ out := by
            rw [Nat.add_assoc, ← e2]
            exact le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) lc) o_lc
    · have := h2q3k1ab_mask_lt Q.1
      refine (hag _ ?_).trans (hQ Q)
      omega
  · refine ⟨fun Q n f h => ?_, mono hband.2⟩
    have := h2q3kft_cell_lt Q n f h
    refine (hag _ ?_).trans (hband.1 Q n f h)
    omega
  · refine (hag _ ?_).trans (hrun)
    omega
  · refine ⟨fun i => ?_, mono hword.2⟩
    obtain ⟨h1, h2⟩ := hword.1 i
    have := i.2
    refine ⟨?_, ?_⟩
    · refine (hag _ ?_).trans (h1)
      omega
    · refine (hag _ ?_).trans (h2)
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
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Polynomial
noncomputable section
/-- The last flat stage in the `L2WBVRootsAt` format. -/
theorem l2wbr_final {M k : ℕ} (right : Bool) (raw : AlignedRawHalf M k → ℤ) (rawN : ℕ → ℤ)
    (hraw : ∀ w, rawN (l2wbvRawIdx w) = raw w) (ch : Finset (LowRunSite M)) (o : LowRunOuterLetters k)
    (g : ℕ) (hg : g < 2*M+1) :
    l2wbrV right rawN (2*M+1) M ((l2wbvOuterIdx o*4^M+l2wbvChMask ch)*(2*M+1)+g) =
      (lowRunChannelRoot right raw ch o).coeff g := by
  obtain ⟨a,b,ha,hb,hm,hT⟩ := l2wbr_root_done right raw rawN hraw ch o
  rw [hm,← l2wbr_enc_final,l2wbrV_T_done right rawN (2*M+1) M _ b a g hb ha hg,hT]
end
end Frontier
end APSPResearch

end
