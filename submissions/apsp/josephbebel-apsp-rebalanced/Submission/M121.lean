import Submission.M112
import Submission.M113
import Submission.M114
import Submission.M117
import Submission.M118
import Submission.M119
import Submission.M120
import Submission.M122
import Submission.M123
import Submission.M124
import Submission.M4
import Submission.M6
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M81
import Submission.M82
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the middle segments (pass 1, prefix loops)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

theorem h2q3cjsRegs_of_loc {y : H2cjsLay} {σ σ' : State}
    (h : ∀ x', x' < 25 → σ'.loc x' = σ.loc x') (hR : H2cjsRegs y σ) : H2cjsRegs y σ' := by
  obtain ⟨a2, a4, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩ := hR
  exact ⟨(h 2 (by norm_num)).trans a2, (h 4 (by norm_num)).trans a4, (h 11 (by norm_num)).trans a11,
    (h 12 (by norm_num)).trans a12, (h 13 (by norm_num)).trans a13, (h 14 (by norm_num)).trans a14,
    (h 15 (by norm_num)).trans a15, (h 16 (by norm_num)).trans a16, (h 17 (by norm_num)).trans a17,
    (h 18 (by norm_num)).trans a18, (h 19 (by norm_num)).trans a19, (h 20 (by norm_num)).trans a20,
    (h 21 (by norm_num)).trans a21, (h 22 (by norm_num)).trans a22, (h 23 (by norm_num)).trans a23,
    (h 24 (by norm_num)).trans a24⟩

theorem h2q3cjs_lay_ord (y : H2cjsLay) :
    y.cn+y.L+1 = y.cz ∧ y.cz+y.q = y.cj ∧ y.cj+y.L+1 = y.rowB ∧ y.cn = y.fr ∧
    y.rowB+y.q = y.colB ∧ y.colB+y.c = y.S ∧ y.S+4*y.N = y.ct ∧ y.ct+3*(y.L+1) = y.qb ∧
    y.qb+y.N = y.rb2 ∧ y.rb2+2*y.N = y.zt ∧ y.zt+y.N = y.rcd ∧ y.rcd+4 = y.top := by
  simp only [H2cjsLay.cz, H2cjsLay.cj, H2cjsLay.rowB, H2cjsLay.colB, H2cjsLay.S,
    H2cjsLay.ct, H2cjsLay.qb, H2cjsLay.rb2, H2cjsLay.zt, H2cjsLay.rcd, H2cjsLay.top, H2cjsLay.cn]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | omega

/-- Facts about the stream table (pass 2's form). -/
def H2cjsSF (y : H2cjsLay) (Sq : List H2cjsEnt) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ k < y.N, ∀ e, Sq[k]? = some e →
    mem (y.S+4*k) = (e.1 : ℤ) ∧ mem (y.S+4*k+1) = (e.2.1 : ℤ) ∧
    mem (y.S+4*k+2) = (e.2.2.1 : ℤ) ∧ mem (y.S+4*k+3) = (e.2.2.2 : ℤ) ∧
    ∀ i < 4, ((y.S+4*k+i : ℕ) : ℤ) ∈ r

/-- Facts about the job table (pass 2's form). -/
def H2cjsCF (y : H2cjsLay) (Sq : List H2cjsEnt) (mem : ℕ → ℤ) (r : Set ℤ) : Prop :=
  ∀ j ≤ y.L, mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
    mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r




end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: pass 1 to the epilogue
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

/-- What the second half leaves (relative to the state `σ` before pass 1). -/
def H2cjsQB (y : H2cjsLay) (Sq : List H2cjsEnt) (σ σ' : State) (r r' : Set ℤ) (r0 : ℕ) : Prop :=
  σ'.loc 0 = (y.rcd : ℤ) ∧ (∀ z < y.fr, σ'.mem z = σ.mem z) ∧
  (∀ j ≤ y.L, σ'.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
    σ'.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    σ'.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
    ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r') ∧
  (∀ k < y.N, ∀ e, Sq[k]? = some e →
    σ'.mem (y.qb+h2q3cjsSlot Sq k) = (h2q3cjsCellK Sq k : ℤ) ∧
    σ'.mem (y.rb2+2*h2q3cjsSlot Sq k) = (e.2.2.1 : ℤ) ∧
    σ'.mem (y.rb2+2*h2q3cjsSlot Sq k+1) = (e.2.2.2 : ℤ)) ∧
  (∀ i < y.N, ((y.qb+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < 2*y.N, ((y.rb2+i : ℕ) : ℤ) ∈ r') ∧
  (∀ z < y.q, ∀ t < h2q3cjsCntZ Sq z, σ'.mem (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) = (z : ℤ)) ∧
  (∀ c < y.N, ((y.zt+c : ℕ) : ℤ) ∈ r') ∧
  σ'.mem y.rcd = (y.top : ℤ) ∧ σ'.mem (y.rcd+1) = (r0 : ℤ) ∧ σ'.mem (y.rcd+2) = (y.ct : ℤ) ∧
  σ'.mem (y.rcd+3) = (y.zt : ℤ) ∧ (∀ i < 4, ((y.rcd+i : ℕ) : ℤ) ∈ r') ∧ r ⊆ r'

theorem h2q3cjs_pre_le (f : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : h2q3cjsPre f a ≤ h2q3cjsPre f b := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [h2q3cjs_pre_succ]; omega

set_option maxHeartbeats 4000000 in
theorem h2q3cjs_partB {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (I : H2Q3CIn x hp) (M : H2MMenu)
    {lim : Limits} {P : Program} {d : ℕ} (y : H2cjsLay) (σ : State) (r : Set ℤ)
    (rowT jobTab jp gt r0 : ℕ) (hsw : (lim.space : ℤ) ≤ lim.word) (hR : H2cjsRegs y σ)
    (htop : y.top ≤ lim.space) (h1 : σ.loc 1 = (r0 : ℤ)) (h5 : σ.loc 5 = (jp : ℤ))
    (h6 : σ.loc 6 = (gt : ℤ)) (h8 : σ.loc 8 = (rowT : ℤ)) (h9 : σ.loc 9 = (I.ng : ℤ))
    (h10 : σ.loc 10 = (jobTab : ℤ)) (hSt : H2cjsStat I M σ.mem r y rowT jobTab jp gt)
    (hcn : H2cjsArr σ.mem r y.cn (y.L+1) (fun _ => 0))
    (hcz : H2cjsArr σ.mem r y.cz y.q (fun _ => 0))
    (hcj : H2cjsArr σ.mem r y.cj (y.L+1) (fun _ => 0))
    (hlen : (h2q3cjsSq I M).length = y.N)
    (hrng : ∀ e ∈ h2q3cjsSq I M, e.1 < y.q ∧ e.2.1 ≤ y.L) :
    IEnds lim P d (h2q3cjsPass1 ;; h2q3cjsPrefJ ;; h2q3cjsPrefZ ;; h2q3cjsPass2 ;; h2q3cjsEpilogue)
      σ r ((810*(I.ng+y.N+h2q3cjsBlkCost I M)+400) + (200*(y.L+1)+50) + (200*(y.q+y.N)+50) +
        (400*y.N+50) + 300)
      (fun σ' r' => H2cjsQB y (h2q3cjsSq I M) σ σ' r r' r0) := by
  set Sq := h2q3cjsSq I M with hSq
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := h2q3cjs_lay_ord y
  have hJ : ∀ e ∈ Sq, (·.2.1 : H2cjsEnt → ℕ) e < y.L+1 := fun e he => by
    have := (hrng e he).2; simp only; omega
  have hZ : ∀ e ∈ Sq, (·.1 : H2cjsEnt → ℕ) e < y.q := fun e he => (hrng e he).1
  have hPJ : h2q3cjsPre (h2q3cjsCntJ Sq) (y.L+1) = y.N := by
    have : h2q3cjsCntJ Sq = h2q3cjsKc (·.2.1) Sq := funext (h2q3cjsCntJ_eq Sq)
    rw [this, h2q3cjsKc_total (g := (·.2.1)) (Sq := Sq) hJ, hlen]
  have hPZ : h2q3cjsPre (h2q3cjsCntZ Sq) y.q = y.N := by
    have : h2q3cjsCntZ Sq = h2q3cjsKc (·.1) Sq := funext (h2q3cjsCntZ_eq Sq)
    rw [this, h2q3cjsKc_total (g := (·.1)) (Sq := Sq) hZ, hlen]
  have hSt' : H2cjsStat I M σ.mem r y rowT jobTab jp gt := hSt
  refine IEnds.thenI (810*(I.ng+y.N+h2q3cjsBlkCost I M)+400)
    (h2q3cjsPass1_proof (h2q3cjsRec_proof h2q3cjsBlk_proof h2q3cjsInc_proof) I M lim P d y rowT
      jobTab jp gt σ r hsw hR htop h5 h6 h8 h9 h10 hSt hcn hcz) (by omega) ?_
  intro σ1 r1 ⟨a1, ⟨a2, a3, a4⟩, a5, a6⟩
  have hT1 : Sq.take y.N = Sq := List.take_of_length_le (by omega)
  rw [hT1] at a3 a4
  have hcnE : h2q3cjsCntJ Sq = fun j => h2q3cjsCntJ Sq j := rfl
  -- prefix over jobs
  refine IEnds.thenI (200*(y.L+1)+50)
    (h2q3cjsPrefJ_proof lim P d y (h2q3cjsCntJ Sq) σ1 r1 hsw
      (h2q3cjsRegs_of_loc a1 hR) htop a3 hPJ.le) (by omega) ?_
  intro σ2 r2 ⟨b1, b2, b3, b4, b5⟩
  have hR2 := h2q3cjsRegs_of_loc (σ := σ) (fun x' hx => (b1 x' hx).trans (a1 x' hx)) hR
  have hz2 : H2cjsArr σ2.mem r2 y.cz y.q (h2q3cjsCntZ Sq) := fun i hi => by
    obtain ⟨u, v⟩ := a4 i hi
    exact ⟨by rw [b2 _ (by omega)]; exact u, b5 v⟩
  refine IEnds.thenI (200*(y.q+y.N)+50)
    (h2q3cjsPrefZ_proof lim P d y (h2q3cjsCntZ Sq) σ2 r2 hsw hR2 htop hz2 hPZ) (by omega) ?_
  intro σ3 r3 ⟨c1, c2, c3, c4, c5, c6⟩
  have hR3 := h2q3cjsRegs_of_loc (σ := σ2) c1 hR2
  have s3 : ∀ a, y.S ≤ a → a < y.S+4*y.N → σ3.mem a = σ1.mem a := fun a h h' => by
    rw [c2 a (by omega) (by omega), b2 a (by omega)]
  have hS3 : ∀ k < y.N, ∀ e, Sq[k]? = some e →
      σ3.mem (y.S+4*k) = (e.1 : ℤ) ∧ σ3.mem (y.S+4*k+1) = (e.2.1 : ℤ) ∧
      σ3.mem (y.S+4*k+2) = (e.2.2.1 : ℤ) ∧ σ3.mem (y.S+4*k+3) = (e.2.2.2 : ℤ) ∧
      ∀ i < 4, ((y.S+4*k+i : ℕ) : ℤ) ∈ r3 := fun k hk e he => by
    obtain ⟨u1, u2, u3, u4, u5⟩ := a2 k hk e he
    refine ⟨?_, ?_, ?_, ?_, fun i hi => c6 (b5 (u5 i hi))⟩ <;>
      first | (rw [s3 _ (by omega) (by omega)]; assumption)
  have hC3 : ∀ j ≤ y.L, σ3.mem (y.ct+3*j) = (h2q3cjsCntJ Sq j : ℤ) ∧
      σ3.mem (y.ct+3*j+1) = ((y.qb+h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      σ3.mem (y.ct+3*j+2) = ((y.rb2+2*h2q3cjsPre (h2q3cjsCntJ Sq) j : ℕ) : ℤ) ∧
      ∀ i < 3, ((y.ct+3*j+i : ℕ) : ℤ) ∈ r3 := fun j hj => by
    obtain ⟨u1, u2, u3⟩ := b3 j hj
    refine ⟨?_, ?_, ?_, fun i hi => ?_⟩
    · rw [c2 _ (by omega) (by omega)]; exact u1
    · rw [c2 _ (by omega) (by omega)]; exact u2
    · rw [c2 _ (by omega) (by omega)]; exact u3
    · have h := b4 (3*j+i) (by omega)
      rw [← Nat.add_assoc] at h
      exact c6 h
  have hcj3 : H2cjsArr σ3.mem r3 y.cj (y.L+1) (fun _ => 0) := fun i hi => by
    obtain ⟨u, v⟩ := hcj i hi
    refine ⟨?_, c6 (b5 (a6 v))⟩
    rw [c2 _ (by omega) (by omega), b2 _ (by omega), a5 _ (by omega) (by omega)]; exact u
  refine IEnds.thenI (400*y.N+50)
    (h2q3cjsPass2_proof lim P d y Sq σ3 r3 hsw hR3 htop hlen hrng hS3 hC3 c3 hcj3) (by omega) ?_
  intro σ4 r4 ⟨d1, d2, d3, d4, d5, d6⟩
  have hR4 := h2q3cjsRegs_of_loc (σ := σ3) d1 hR3
  have l1 : σ4.loc 1 = (r0 : ℤ) := by
    rw [d1 1 (by norm_num), c1 1 (by norm_num), b1 1 (by norm_num), a1 1 (by norm_num)]; exact h1
  refine IEnds.mono (h2q3cjsEpi_proof lim P d σ4 r4 y r0 hsw hR4 htop l1) (by omega) ?_
  intro σ5 r5 ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  have f5 : ∀ a, a < y.rcd → σ5.mem a = σ4.mem a := fun a h => e3 a (Or.inl h)
  refine ⟨e1, fun z hz => ?_, fun j hj => ?_, fun k hk e he => ?_, fun i hi => e9 (d4 i hi),
    fun i hi => e9 (d5 i hi), fun z hz t ht => ?_, fun c hc => e9 (d6 (c5 c hc)), e4, e5, e6, e7, e8,
    fun u hu => e9 (d6 (c6 (b5 (a6 hu))))⟩
  · rw [f5 z (by omega), d2 z (by omega) (by omega) (by omega) (by omega),
      c2 z (by omega) (by omega), b2 z (by omega), a5 z (by omega) (by omega)]
  · obtain ⟨u1, u2, u3, u4⟩ := hC3 j hj
    have G : ∀ a, y.ct ≤ a → a < y.ct+3*(y.L+1) → σ5.mem a = σ4.mem a ∧ σ4.mem a = σ3.mem a :=
      fun a h h' => ⟨f5 a (by omega), d2 a (by omega) (by omega) (by omega) (by omega)⟩
    obtain ⟨g0, g0'⟩ := G (y.ct+3*j) (by omega) (by omega)
    obtain ⟨g1, g1'⟩ := G (y.ct+3*j+1) (by omega) (by omega)
    obtain ⟨g2, g2'⟩ := G (y.ct+3*j+2) (by omega) (by omega)
    exact ⟨by rw [g0, g0']; exact u1, by rw [g1, g1']; exact u2, by rw [g2, g2']; exact u3,
      fun i hi => e9 (d6 (u4 i hi))⟩
  · obtain ⟨u1, u2, u3⟩ := d3 k hk e he
    have hs : h2q3cjsSlot Sq k < y.N := by
      rw [h2q3cjsSlot_eq, ← hlen]; exact h2q3cjsSl_lt (g := (·.2.1)) (Sq := Sq) hJ he
    refine ⟨?_, ?_, ?_⟩
    · rw [f5 (y.qb+h2q3cjsSlot Sq k) (by omega)]; exact u1
    · rw [f5 (y.rb2+2*h2q3cjsSlot Sq k) (by omega)]; exact u2
    · rw [f5 (y.rb2+2*h2q3cjsSlot Sq k+1) (by omega)]; exact u3
  · have hlt : h2q3cjsPre (h2q3cjsCntZ Sq) z + t < y.N := by
      have h1 := h2q3cjs_pre_succ (h2q3cjsCntZ Sq) z
      have h2 := h2q3cjs_pre_le (h2q3cjsCntZ Sq) (show z+1 ≤ y.q by omega)
      omega
    have hh := c4 z hz t ht
    rw [f5 (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) (by omega),
      d2 (y.zt+h2q3cjsPre (h2q3cjsCntZ Sq) z+t) (by omega) (by omega) (by omega) (by omega)]
    exact hh

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the run of the whole body
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp H2q3s5

noncomputable section

theorem h2q3cjs_sum_range (ng : ℕ) (g : Fin ng → ℕ) :
    ((List.range ng).map fun s => if h : s < ng then g ⟨s, h⟩ else 0).sum = ∑ s, g s := by
  have h1 : ((List.range ng).map fun s => if h : s < ng then g ⟨s, h⟩ else 0).sum
      = ∑ s ∈ Finset.range ng, (if h : s < ng then g ⟨s, h⟩ else 0) := rfl
  rw [h1, Finset.sum_range]
  simp

/-- The run of the body: everything the stage's `spec` needs, but the clock and the `Installed`. -/
theorem h2q3cjs_run (M : H2MMenu) (ps : PlanStage) {lim : Limits} {P : Program} {d : ℕ}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ} (I : H2Q3CIn x hp) (rr frr jp gt : ℕ)
    (hJA : H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt)
    (hsw : (lim.space : ℤ) ≤ lim.word)
    (htop : fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+(if I.ng = 0 then 0 else I.D.cols)+
      8*(h2q3cjF I).length+4) ≤ lim.space) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ),
      t ≤ 2000*(I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+
        h2q3cjsBlkCost I M+1) ∧
      OracleNativeInitializedExec lim P d h2q3cjsBody ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩
        out t live live' ∧
      out.loc 0 = ((h2q3cjsLayOf I M fr).rcd : ℤ) ∧
      out.mem (h2q3cjsLayOf I M fr).rcd = ((h2q3cjsLayOf I M fr).top : ℤ) ∧
      ((h2q3cjsLayOf I M fr).rcd : ℤ) ∈ live' ∧ (∀ z < fr, out.mem z = mem z) ∧
      H2Q3CJB M ps lim x hp hn source plan b hb out.mem live' (h2q3cjsLayOf I M fr).rcd
        (h2q3cjsLayOf I M fr).top := by
  have hF := h2q3cjsFacts_proof M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt hJA
  obtain ⟨ro, rowT, rd, ra, ctx, dsc, jobTab, hPF, hS, hSt, hRng1, hRng2, hRW⟩ := hF
  obtain ⟨hlen, hrng⟩ := h2q3cjsRange_proof x hp I M hRng1 hRng2
  set y := h2q3cjsLayOf I M fr with hy
  have hytop : y.top = fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+
      (if I.ng = 0 then 0 else I.D.cols)+8*(h2q3cjF I).length+4) := by
    simp only [hy, h2q3cjsLayOf, H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2,
      H2cjsLay.qb, H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj,
      H2cjsLay.cz]
    omega
  have htop' : y.top ≤ lim.space := by omega
  have hyfr : y.fr = fr := rfl
  have hfrsp : fr ≤ lim.space := by omega
  obtain ⟨hSegR, hSpanR, hfrr, hr5, hAt, hjp, hjpS, hgt, hgtS, hjobs⟩ := hJA
  have hlen' : (h2q3cjsSq I M).length = y.N := hlen
  have hrng' : ∀ e ∈ h2q3cjsSq I M, e.1 < y.q ∧ e.2.1 ≤ y.L := hrng
  set σ0 : State := ⟨frame [(b : ℤ),(r : ℤ),(fr : ℤ)], mem⟩ with hσ0
  have hσ1 : σ0.loc 1 = (r : ℤ) := by simp [hσ0, frame, Function.update_apply]
  have hσ2 : σ0.loc 2 = (fr : ℤ) := by simp [hσ0, frame, Function.update_apply]
  have hS' : ∀ a ∈ ({r+1, r+2, r+3, r+4, rr+1, rr+2, ro+1, ro+2, rd+1, rd+2, ra+1, ra+4, ctx+9,
      ctx+10, dsc+6} : Finset ℕ), a < lim.space := fun a ha => by
    have := hS a ha; omega
  have hStr := hSt.rowT_lt
  let f : ℕ → ℕ := fun s => if h : s < I.ng then (I.il ⟨s, h⟩).length else 0
  have hf : ∀ s < I.ng, σ0.mem (rowT+4*s+3) = (f s : ℤ) ∧ ((rowT+4*s+3 : ℕ) : ℤ) ∈ live ∧
      rowT+4*s+3 < lim.space := fun s hs => by
    obtain ⟨wp, ip, -, -, -, h3, -⟩ := hSt.rowT_val ⟨s, hs⟩
    refine ⟨?_, ?_, by omega⟩
    · simp only [f, dif_pos hs]; exact h3
    · have := hSt.rowT_live (4*s+3) (by omega); rwa [← Nat.add_assoc] at this
  have hsum : ((List.range I.ng).map f).sum = y.N := by
    have := h2q3cjs_sum_range I.ng (fun s => (I.il s).length)
    rw [show y.N = (h2q3cjF I).length from hSt.hN, h2q3ctk_F_length]; exact this
  have hyL : y.L = (h2q3cjJobs I M).length := rfl
  have hyq : y.q = h2QReqs x hp := rfl
  have hyN : y.N = (h2q3cjF I).length := rfl
  have hrunA : IEnds lim P d h2q3cjsBody σ0 live
      ((300+(60*I.ng+30)+300+(13*(2*y.L+2+y.q)+60)) +
        ((810*(I.ng+y.N+h2q3cjsBlkCost I M)+400) + (200*(y.L+1)+50) + (200*(y.q+y.N)+50) +
        (400*y.N+50) + 300))
      (fun σ' r' => ∃ σ4 r4, (∀ z < fr, σ4.mem z = mem z) ∧ live ⊆ r4 ∧
        H2cjsQB y (h2q3cjsSq I M) σ4 σ' r4 r' r) := by
    unfold h2q3cjsBody
    refine h2q3cjs_partA y σ0 live r rr jp gt ro rowT I.ng rd ra I.D.cols ctx dsc jobTab f hsw
      htop' hσ1 hσ2 hS' hPF rfl hf hsum (by omega) ?_
    intro σ4 r4 hQA
    obtain ⟨hR4, l1, l5, l6, l8, l9, l10, hm, hcn, hcz, hcj, hlr⟩ := hQA
    have hm' : ∀ z < y.fr, σ4.mem z = σ0.mem z := fun z hz => by
      rw [hm z, if_neg (by simp only [H2cjsLay.cn]; omega)]
    have hSt4 : H2cjsStat I M σ4.mem r4 y rowT jobTab jp gt := h2q3cjsStat_frame hSt hm' hlr
    refine (h2q3cjs_partB I M y σ4 r4 rowT jobTab jp gt r hsw hR4 htop' l1 l5 l6 l8 l9 l10 hSt4
      hcn hcz hcj hlen' hrng').mono (by omega) ?_
    intro σ' r' hQB
    exact ⟨σ4, r4, hm', hlr, hQB⟩
  obtain ⟨out, t, live', hex, ht, σ4, r4, hm4, hlr, QB⟩ := hrunA
  obtain ⟨q0, qf, qC, qS, qqb, qrb, qzt, qztl, qr0, qr1, qr2, qr3, qrl, qsub⟩ := QB
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ := h2q3cjs_lay_ord y
  have hsub : live ⊆ live' := hlr.trans qsub
  have hfr : ∀ z < fr, out.mem z = mem z := fun z hz => by rw [qf z hz, hm4 z hz]
  have htb : t ≤ 2000*(I.ng+(h2q3cjJobs I M).length+h2QReqs x hp+(h2q3cjF I).length+
      h2q3cjsBlkCost I M+1) := by
    refine ht.trans ?_
    rw [hyL, hyq, hyN]
    generalize (h2q3cjJobs I M).length = L'
    generalize h2QReqs x hp = q'
    generalize (h2q3cjF I).length = N'
    generalize h2q3cjsBlkCost I M = B'
    generalize I.ng = n'
    omega
  refine ⟨out, t, live', htb, hex, q0, qr0, ?_, hfr, ?_⟩
  · have := qrl 0 (by norm_num); simpa using this
  · refine ⟨I, r, fr, rr, frr, jp, gt, y.ct, y.zt, ?_⟩
    have hLr : (h2q3cjJobs I M).length = y.L := rfl
    have hsp : oracleLightDenseSpan live' (y.rcd : ℤ) 4 := by
      intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 4 := by exact_mod_cast hi
      have := qrl t' this
      simpa using this
    refine ⟨?_, hsp, by omega, by omega, ?_, h2q3_dense_mono hsub hSpanR, hfrr, hr5, ?_, hjp,
      h2q3_dense_mono hsub hjpS, ?_, hgt, h2q3_dense_mono hsub hgtS, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using qr0
      · simpa using qr1
      · simpa using qr2
      · simpa using qr3
    · refine hSegR.congr fun i hi => ?_
      simp at hi
      exact (hfr (r+i) (by omega))
    · refine h2q3cjsAtFrame_proof M ps lim x hp hn source plan b hb mem out.mem live live' I rr frr
        hAt (fun z hz => hfr z (by omega)) hsub
    · intro j hj
      refine (hjobs j hj).1.congr fun i hi => ?_
      simp at hi
      exact (hfr (jp+3*j+i) (by omega))
    · intro j hj
      refine (hjobs j hj).2.congr fun i hi => ?_
      simp at hi
      exact (hfr (gt+4*j+i) (by omega))
    · exact h2q3cjsBridge_proof x hp I M y out.mem live' hLr.symm hyN hyq hRng1 hRng2 qC qS qqb qrb
        qzt qztl

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, JB: the stage and the filling of `frontierH2Q3CJ_scatter_of`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3cjsKK (M : H2MMenu) (ps : PlanStage) : ℕ := Classical.choose (h2q3cjsBounds_proof M ps)
def h2q3cjsNN (M : H2MMenu) (ps : PlanStage) : ℕ :=
  Classical.choose (Classical.choose_spec (h2q3cjsBounds_proof M ps))
def h2q3cjsGG (M : H2MMenu) (ps : PlanStage) : List ℕ → ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (h2q3cjsBounds_proof M ps)))

def h2q3cjsStage (M : H2MMenu) (ps : PlanStage) : H2QStage (H2Q3CJA M ps) (H2Q3CJB M ps) where
  lib := h2q3cjsLib
  entry := 0
  K := h2q3cjsKK M ps
  N := h2q3cjsNN M ps
  g := h2q3cjsGG M ps
  need := h2q3cjsNeed
  need_poly := h2q3cjsNeedPoly_proof
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    have hB := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (h2q3cjsBounds_proof M ps)))
    obtain ⟨I, rr, frr, jp, gt, hJA⟩ := hPre
    have hAt := hJA.2.2.2.2.1
    obtain ⟨hcell, hclock⟩ := hB lim x hp hn source plan b hb mem live I rr frr hAt
    have hb0 : P[base+0]? = some h2q3cjsBody := by
      rw [hInst 0 (by simp [h2q3cjsLib])]; simp [h2q3cjsLib]
    have hJA' : H2cjsJAAt M ps lim x hp hn source plan b hb mem live r fr I rr frr jp gt := hJA
    have hc := hNeed.cells
    obtain ⟨out, t, live', ht, hex, q0, q1, q2, q3, q4⟩ := h2q3cjs_run M ps (P := P) (d := d) I rr frr
      jp gt hJA' hNeed.space (by omega)
    obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12⟩ :=
      h2q3cjs_lay_ord (h2q3cjsLayOf I M fr)
    have hyt : (h2q3cjsLayOf I M fr).top = fr+(5*((h2q3cjJobs I M).length+1)+2*h2QReqs x hp+
        (if I.ng = 0 then 0 else I.D.cols)+8*(h2q3cjF I).length+4) := by
      simp only [h2q3cjsLayOf, H2cjsLay.top, H2cjsLay.rcd, H2cjsLay.zt, H2cjsLay.rb2,
        H2cjsLay.qb, H2cjsLay.ct, H2cjsLay.S, H2cjsLay.colB, H2cjsLay.rowB, H2cjsLay.cj,
        H2cjsLay.cz]
      omega
    refine ⟨_, hb0, out, t, live', (h2q3cjsLayOf I M fr).rcd, (h2q3cjsLayOf I M fr).top,
      ht.trans hclock, hex, q0, ?_, ?_, ?_, q1, q2, q3, q4⟩
    · have : fr ≤ (h2q3cjsLayOf I M fr).cn := le_rfl
      omega
    · omega
    · omega

/-- (JB, native M) -/
theorem frontierH2Q3CJ_scatter_of_done : stub_pi% @frontierH2Q3CJ_scatter_of.stmt :=
  fun M ps _ => ⟨h2q3cjsStage M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `jobs`, closed
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (jobs, closed) `frontierH2Q3C_jobs` from the proved parts. -/
theorem frontierH2Q3C_jobs_final : stub_pi% @frontierH2Q3C_jobs.stmt := fun M ps => by
  obtain ⟨W,s,k,R,hR,gC,hT⟩ := h2q3cj_tiles_final M ps
  obtain ⟨Dv⟩ := frontierH2Q3CJ_divmod_done
  obtain ⟨A⟩ := frontierH2Q3CJ_plan_of_done M ps Dv
  obtain ⟨B⟩ := frontierH2Q3CJ_scatter_of_done M ps Dv
  obtain ⟨C⟩ := frontierH2Q3CJ_layout_done W M ps
  exact ⟨W,s,k,R,hR,gC,⟨(A.seq (B.seq C)).withWord (h2q3ctWordNeed W) ⟨5+4*W,2*W,h2q3ctWordNeed_poly W⟩
    fun lim x _ hp hn source plan b hb mem live r fr hw h =>
      hT lim x hp hn source plan b hb mem live r fr hw h⟩⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`: the frame lemma of `H2Q3CJW.At`

Writes at or above `fr` and a growing live set preserve `H2Q3CJW.At ... mem live r fr`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3ceh_planAt_frame {M : H2MMenu} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)} {T : H2QTiles} {sOf : Fin T.total → Fin ng}
    {rb cb : ℕ → ℕ} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {jp fr : ℕ}
    (h : H2Q3CPlanAt M O gs il T sOf rb cb mem live jp fr) (hSame : ∀ z < fr, mem' z = mem z)
    (hLive : live ⊆ live') : H2Q3CPlanAt M O gs il T sOf rb cb mem' live' jp fr := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, h2q3_dense_mono hLive h2, fun j => (h3 j).congr fun i hi =>
    hSame _ (by have := j.isLt; simp at hi; omega), h4⟩

theorem h2q3ceh_listsAt_frame {T : H2QTiles} {zl qPtr oPtr : ℕ → ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} {lt zt spc fr : ℕ} (h : H2Q3CListsAt T zl qPtr oPtr mem live lt zt spc fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3CListsAt T zl qPtr oPtr mem' live' lt zt spc fr := by
  obtain ⟨a1, a2, a3, a4, ⟨a5, a5'⟩, a6, a7, a8⟩ := h
  refine ⟨a1, h2q3_dense_mono hLive a2, fun j hj => ?_, a4, ⟨h2q3_dense_mono hLive a5, fun c hc => ?_⟩,
    a6, h2q3_dense_mono hLive a7, fun j hj => (a8 j hj).congr fun i hi => hSame _ (by
      have hl : (h2QSpecWords (T.jobs j) (T.base+11*j) (T.action j)).length = 20 := by
        simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
      have := Nat.mul_le_mul_left 20 (Nat.succ_le_of_lt hj)
      omega)⟩
  · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := a3 j hj
    refine ⟨b1.congr fun i hi => hSame _ (by simp at hi; omega), fun i hi => ?_, b3,
      h2q3_dense_mono hLive b4, b5, h2q3_dense_mono hLive b6⟩
    obtain ⟨c1, c2⟩ := b2 i hi
    exact ⟨by rw [hSame _ (by omega), c1], by rw [hSame _ (by omega), c2]⟩
  · rw [hSame _ (by omega)]; exact a5' c hc

theorem h2q3ceh_compact_frame {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rw : Fin ng → List (Fin (h2QReqs x hp))} {il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)}
    {T : H2QTiles} {sOf : Fin T.total → Fin ng} {rb cb : ℕ → ℕ} {cell : ℕ → ℕ → ℕ}
    {zl : ℕ → ℕ} {bank : ℕ} {mem mem' : ℕ → ℤ} {fr : ℕ}
    (h : H2Q3CCompact D hc O gs slot valPtr rw il T sOf rb cb cell zl bank mem)
    (hv : ∀ s, valPtr s+O.keys (gs s)*D.cols ≤ fr) (hSame : ∀ z < fr, mem' z = mem z) :
    H2Q3CCompact D hc O gs slot valPtr rw il T sOf rb cb cell zl bank mem' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun j => ?_, h2⟩
  obtain ⟨a1, a2, a3, a4, a5, a7⟩ := h1 j
  refine ⟨a1, a2, a3, a4, a5, fun c v => ?_⟩
  rw [a7 c v]
  split_ifs with hh
  · obtain ⟨hk, hcol⟩ := hh
    have h3 := hv (sOf j)
    have h4 : (finFunctionFinEquiv c).val*D.cols+D.cols ≤ O.keys (gs (sOf j))*D.cols := by
      have := Nat.mul_le_mul_right D.cols (Nat.succ_le_of_lt hk)
      rw [Nat.succ_mul] at this; exact this
    refine (hSame _ ?_).symm
    generalize (finFunctionFinEquiv c).val*D.cols = pc at h4 ⊢
    omega
  · rfl

/-- `H2Q3CJW.At` is preserved by writes at or above `fr` and growth of the live set. -/
theorem h2q3ce_at_frame {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {r fr : ℕ} {J : H2Q3CJW x hp}
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    (hSame : ∀ z < fr, mem' z = mem z) (hLive : live ⊆ live') :
    J.At W R gC M ps lim hn source plan b hb mem' live' r fr := by
  obtain ⟨a1, a2, a3, a4, hI, hPlan, hComp, hLists, rest⟩ := h
  have hI' := hI
  obtain ⟨-, -, hfro, hrr3, hOwned, -⟩ := hI'
  obtain ⟨-, -, -, hro6, -, -, -, hTabs⟩ := hOwned
  have hv : ∀ s, J.I.valPtr s+J.I.O.keys (J.I.gs s)*J.I.D.cols ≤ fr := fun s => by
    have h1 : J.I.valPtr s+J.I.O.keys (J.I.gs s)*J.I.D.cols ≤ J.I.ro :=
      ((hTabs.2.2.2.2.2.2.2.1) s).2.1
    omega
  refine ⟨a1.congr fun i hi => hSame _ (by simp at hi; omega), h2q3_dense_mono hLive a2, a3, a4,
    h2q3cjp_at_frame J.I hI (fun z hz => hSame z (by omega)) hLive,
    h2q3ceh_planAt_frame hPlan (fun z hz => hSame z (by omega)) hLive,
    h2q3ceh_compact_frame hComp hv hSame,
    h2q3ceh_listsAt_frame hLists (fun z hz => hSame z (by omega)) hLive, rest⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the size bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The right operand's cells lie in `[lo,hi)`, so a `B` panel has at most `hi-lo` cells. -/
theorem h2ceb_size_le {M : H2MMenu} {lim : Limits} {T : H2QTiles}
    (hPure : H2QTilePure M.tiles T lim) {j : ℕ} (hj : j < T.total) :
    ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth ≤ T.hi-T.lo := by
  have hP := hPure.2.2.2.2.2.2.2.1 j hj
  have hfit := (T.jobs j).h
  have hS : 1 ≤ ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth :=
    Nat.one_le_pow _ _ (Nat.mul_pos hfit.inner hfit.cols)
  have m1 := hP (T.jobs j).p.rightInput (Or.inl (Or.inr ⟨le_rfl, by
    show _ < _ + ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth; omega⟩))
  have m2 := hP ((T.jobs j).p.rightInput+(((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth-1))
    (Or.inl (Or.inr ⟨by omega, by
    show _ < _ + ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth; omega⟩))
  omega

theorem h2ceb_sum_le (T : H2QTiles) (f : ℕ → ℕ) (B : ℕ) (hf : ∀ j < T.total, f j ≤ B) :
    ∑ j ∈ Finset.range T.total, f j ≤ T.total*B := by
  calc ∑ j ∈ Finset.range T.total, f j ≤ ∑ j ∈ Finset.range T.total, B :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ = T.total*B := by simp

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the raw facts of the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

def h2cebSF (J : H2Q3CJW x hp) (j : ℕ) : ℕ := if h : j < J.T.total then (J.sOf ⟨j, h⟩).val else 0
def h2cebKF (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then J.I.O.keys (J.I.gs (J.sOf ⟨j, h⟩)) else 0
def h2cebVF (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then J.I.valPtr (J.sOf ⟨j, h⟩) else 0
def h2cebDep (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.depth
def h2cebInn (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.inner
def h2cebCol (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.cols


theorem h2ceb_live {L : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan L a n) {c : ℕ} (hc : c < n) :
    ((a+c : ℕ) : ℤ) ∈ L := by
  have := h c (by positivity) (by exact_mod_cast hc)
  simpa using this

theorem h2ceb_spec_mem {w : ℕ} {J : SelectorTileScheduledJob w} {row act a : ℕ} {μ : ℕ → ℤ}
    (h : Seg μ a (h2QSpecWords J row act)) :
    μ (a+13) = (J.p.depth : ℤ) ∧ μ (a+15) = (J.p.inner : ℤ) ∧ μ (a+16) = (J.p.cols : ℤ) := by
  have hl : (h2QSpecWords J row act).length = 20 := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  refine ⟨?_, ?_, ?_⟩
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 13 (by omega)
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 15 (by omega)
  · simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 16 (by omega)

/-- The raw facts of every job. `P'` bounds `R`, `Dc` and the panel sizes. -/
theorem h2ceb_facts {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {rj frj fr N : ℕ} {J : H2Q3CJW x hp}
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj) (hrj : rj < fr)
    (hRN : R (foldedScratchOracleTask.pars x) ≤ N)
    (hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ N)
    (hNw : ((N*N+N : ℕ) : ℤ) ≤ lim.word) :
    ∀ j < J.T.total, H2cebJ lim mem live fr J.jp J.spc J.I.grp J.I.D.cols N j (h2cebSF J j)
      (J.cb j) (h2cebDep J j) (h2cebInn J j) (h2cebCol J j) (h2cebKF J j) (h2cebVF J j) := by
  intro j hj
  have hJ0 := hJ
  obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
  obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
  have hrd := h2q3cjp_reads J.I hI
  obtain ⟨hPl1, hPl2, hPl3, -, -, -⟩ := hPlan
  obtain ⟨-, ⟨-, -, -, -, -, -, hro3⟩, -⟩ := hrd
  have hnums := h2q3cjp_nums J.I hI
  obtain ⟨-, hkpos, hsum, -⟩ := hnums
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, -, -, -, -, hgs, -⟩ := hTabs
  have hs : J.sOf ⟨j, hj⟩ = J.sOf ⟨j, hj⟩ := rfl
  set sj := J.sOf ⟨j, hj⟩ with hsj
  obtain ⟨hseg, hvb, hvs, -⟩ := hgs sj
  have hsF : h2cebSF J j = sj.val := by simp [h2cebSF, hj, hsj]
  have hkF : h2cebKF J j = J.I.O.keys (J.I.gs sj) := by simp [h2cebKF, hj, hsj]
  have hvF : h2cebVF J j = J.I.valPtr sj := by simp [h2cebVF, hj, hsj]
  rw [hsF, hkF, hvF]
  have hsd := hs3 j hj
  have hspm := h2ceb_spec_mem hsd
  have hpm := hPl3 ⟨j, hj⟩
  have hfit := (J.T.jobs j).h
  have hsz := h2ceb_size_le hPure hj
  have hRg : J.T.hi-J.T.lo ≤ R (foldedScratchOracleTask.pars x) := by omega
  have hCpos : 1 ≤ (J.T.jobs j).p.cols^(J.T.jobs j).p.depth := Nat.one_le_pow _ _ hfit.cols
  have hI1 : (J.T.jobs j).p.inner^(J.T.jobs j).p.depth ≤ N := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.inner hfit.cols)
      (J.T.jobs j).p.depth
    omega
  have hC1 : (J.T.jobs j).p.cols^(J.T.jobs j).p.depth ≤ N := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (J.T.jobs j).p.cols hfit.inner)
      (J.T.jobs j).p.depth
    omega
  have hDc : J.I.D.cols ≤ N := by
    have h1 := Finset.single_le_sum (f := fun s : Fin J.I.ng => J.I.O.keys (J.I.gs s)*J.I.D.cols)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ sj)
    have h2 := hkpos sj
    have h3 : J.I.D.cols ≤ J.I.O.keys (J.I.gs sj)*J.I.D.cols := Nat.le_mul_of_pos_left _ h2
    omega
  have hdep : ((J.T.jobs j).p.depth : ℤ) ≤ lim.word := by
    have hmem : ((J.T.jobs j).p.depth : ℤ) ∈ h2QSpecWords (J.T.jobs j) (J.T.base+11*j) (J.T.action j) := by
      simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
    have hsg := hPure.2.2.2.2.2.1 j hj _ hmem
    have hwd := hPure.2.2.2.2.1
    obtain ⟨-, hlt⟩ := hsg
    have h2w : (2 : ℤ)^(J.T.w-1) ≤ (2 : ℤ)^J.T.w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
    have hX : (((2^J.T.w : ℕ)) : ℤ) = (2 : ℤ)^J.T.w := by push_cast; rfl
    rw [hX] at hwd
    have hsq : (0 : ℤ) ≤ ((2 : ℤ)^J.T.w)^2 := sq_nonneg _
    have h2p : (0 : ℤ) ≤ (2 : ℤ)^J.T.w := by positivity
    linarith
  have hjl : j < 3*J.T.total := by omega
  have e1 : mem (J.jp+3*j) = (sj.val : ℤ) := by simpa using hpm 0 (by simp)
  have e2 : mem (J.jp+3*j+2) = (J.cb j : ℤ) := by simpa using hpm 2 (by simp)
  have hg : mem (J.I.grp+4*sj.val+2) = (J.I.O.keys (J.I.gs sj) : ℤ) := by simpa using hseg 2 (by simp)
  have hg' : mem (J.I.grp+4*sj.val+3) = (J.I.valPtr sj : ℤ) := by simpa using hseg 3 (by simp)
  have hsl := sj.isLt
  have hbase : J.I.grp+4*J.I.ng ≤ J.I.ro := hg1
  refine ⟨e1, e2, hspm.1, hspm.2.1, hspm.2.2, hg, hg', ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by omega, by omega, by omega, hI1, hC1, hdep, hCpos, ?_, ?_⟩
  · simpa using h2ceb_live hPl2 (c := 3*j) (by first | omega | (push_cast; omega) | linarith)
  · have := h2ceb_live hPl2 (c := 3*j+2) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+13) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+15) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hs2 (c := 20*j+16) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hg2 (c := 4*sj.val+2) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · have := h2ceb_live hg2 (c := 4*sj.val+3) (by first | omega | (push_cast; omega) | linarith)
    simpa [Nat.add_assoc] using this
  · exact le_trans (by exact_mod_cast Nat.add_le_add (Nat.mul_le_mul hDc hC1) hC1) hNw
  · intro c hc x hx
    have h3 := h2ceb_cv_lt hc hx
    refine ⟨by omega, ?_⟩
    have := h2ceb_live hvs (c := c*J.I.D.cols+x) h3
    simpa [Nat.add_assoc] using this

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
# H2 / Q3, c1' `emit`, EC (header): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_span {L : Set ℤ} {a n : ℕ} (h : ∀ c < n, ((a+c : ℕ) : ℤ) ∈ L) :
    oracleLightDenseSpan L a n := by
  intro i h0 hi
  obtain ⟨c, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have := h c (by exact_mod_cast hi)
  simpa using this

theorem h2q3ceh_seg4 {μ : ℕ → ℤ} {a : ℕ} {w x y z : ℤ} (h1 : μ a = w) (h2 : μ (a+1) = x)
    (h3 : μ (a+2) = y) (h4 : μ (a+3) = z) : Seg μ a [w, x, y, z] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simpa


/-- The header output is the `H2Q3CEC` postcondition. -/
theorem h2q3ceh_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr rj frj ap bp : ℕ} {J : H2Q3CJW x hp} {aP bP : ℕ → ℕ}
    (hfrj : frj ≤ r) (hrf : r+4 ≤ fr)
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj)
    (hA : H2Q3CAPanels J.T mem live ap r aP) (hB : H2Q3CBPanels J.T mem live bp r bP)
    {out : State} {live' : Set ℤ}
    (hout : H2cehOut mem live fr J.T.total J.T.width (fun j => (aP j : ℤ)) (fun j => (bP j : ℤ))
      (fun j => (J.qPtr j : ℤ)) (fun j => (J.oPtr j : ℤ)) (fun c => (J.zl c : ℤ)) (J.T.w : ℤ)
      (J.T.base : ℤ) (J.T.hi : ℤ) (J.T.stage : ℤ) (J.spc : ℤ) out live') :
    H2Q3CEC W R gC M ps lim x hp hn source plan b hb out.mem live' (fr+4*J.T.total)
      (fr+4*J.T.total+J.T.width+129) := by
  obtain ⟨o0, osrc, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ofold, ofr, olsrc, olrec, osub⟩ := hout
  have hSame : ∀ z < frj, out.mem z = mem z := fun z hz => ofr z (by omega)
  have hJ' := h2q3ce_at_frame hJ hSame osub
  obtain ⟨-, -, -, hrj12, -, hPlan, hComp, hLists, hPure, hLay, -⟩ := id hJ'
  obtain ⟨hlt1, hlt2, hltj, hzt, hFold, hspc, hspcS, hspcSeg⟩ := hLists
  have hlo : J.T.lo = 128 := hComp.2.2.1
  obtain ⟨hAt, hAs, hAj⟩ := hA
  obtain ⟨hBt, hBs, hBj⟩ := hB
  refine ⟨J, rj, frj, ?_, hJ', ?_, ?_, ?_⟩
  · exact le_trans hfrj (le_trans (by omega : r ≤ fr) (Nat.le_add_right _ _))
  · refine ⟨fr, J.spc, aP, bP, J.qPtr, J.oPtr, ?_, ?_, by omega, rfl, ?_, hPure, hspcSeg,
      by simp only [h2q3ceTiles]; omega, hspcS, fun j hj => (hComp.1 ⟨j, hj⟩).2.2.1, ?_, by simp only [h2q3ceTiles]; omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa [h2q3ceTiles] using c0
      · simpa [h2q3ceTiles] using c1
      · simpa [h2q3ceTiles] using c2
      · simpa [h2q3ceTiles] using c3
      · simpa [h2q3ceTiles] using c4
      · simpa [h2q3ceTiles] using c5
      · simpa [h2q3ceTiles] using c6
      · simpa [h2q3ceTiles] using c7
      · simpa [h2q3ceTiles] using c8
      · have : 20*J.T.total+(fr+4*J.T.total+J.T.width+129)+9-128 =
          fr+4*J.T.total+J.T.width+129+9+20*J.T.total-J.T.lo := by omega
        simpa [h2q3ceTiles, this] using c9
    · exact h2q3ceh_span (L := live') (a := fr+4*J.T.total) (n := 10) fun c hc => olrec c (by omega)
    · simp [h2q3ceTiles, hlo]; omega
    · intro j hj
      obtain ⟨s1, s2, s3, s4⟩ := osrc j hj
      exact h2q3ceh_seg4 s1 s2 s3 s4
    · exact h2q3ceh_span (L := live') (a := fr) (n := 4*J.T.total) fun c hc => olsrc c hc
    · intro j hj
      dsimp only
      obtain ⟨-, a2, a3, a4⟩ := hAj j hj
      obtain ⟨-, b2, b3, b4⟩ := hBj j hj
      obtain ⟨-, b2', b3', b4', b5', b6'⟩ := hltj j hj
      refine ⟨fun u c => ?_, fun c v => ?_, b2', le_trans a2 (by omega), le_trans b2 (by omega), le_trans b3' (by omega),
        le_trans b5' (by omega),
        h2q3_dense_mono osub a3, h2q3_dense_mono osub b3, b4', b6'⟩
      · have h1 : aP j + h2QDenseIndex u c < r :=
          lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt u c) _) a2
        rw [ofr _ (by omega)]; exact a4 u c
      · have h1 : bP j + h2QDenseIndex c v < r :=
          lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt c v) _) b2
        rw [ofr _ (by omega)]; exact b4 c v
  · omega
  · refine ⟨h2q3ceh_span (L := live') (a := fr+4*J.T.total+10) (n := J.T.width) fun c hc => ?_, fun c hc => ?_⟩
    · have := olrec (10+c) (by omega)
      have e : fr+4*J.T.total+(10+c) = fr+4*J.T.total+10+c := by omega
      rw [e] at this; exact this
    · rw [ofold c hc]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2ceb_val_eq (mem : ℕ → ℤ) {Dc cb C keys vp c v : ℕ} (hC : 1 ≤ C) :
    h2cebVal mem Dc (h2cebClamp cb C Dc) keys vp c v =
      if c < keys ∧ cb*C+v < Dc then mem (vp+c*Dc+(cb*C+v)) else 0 := by
  unfold h2cebVal h2cebClamp
  by_cases h : cb < Dc
  · simp [h]
  · have : Dc ≤ cb*C := le_trans (not_lt.1 h) (Nat.le_mul_of_pos_right _ hC)
    have h1 : ¬ (Dc+v < Dc) := by omega
    have h2 : ¬ (cb*C+v < Dc) := by omega
    simp [h, h1, h2]

theorem h2ceb_apanels_frame {T : H2QTiles} {mem mem' : ℕ → ℤ} {live live' : Set ℤ} {ap r r' : ℕ}
    {aP : ℕ → ℕ} (hA : H2Q3CAPanels T mem live ap r aP) (hrr : r ≤ r')
    (hSame : ∀ z < r, mem' z = mem z) (hLive : live ⊆ live') :
    H2Q3CAPanels T mem' live' ap r' aP := by
  obtain ⟨hAt, hAs, hAj⟩ := hA
  refine ⟨by omega, h2q3_dense_mono hLive hAs, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hAj j hj
  refine ⟨by rw [hSame _ (by omega)]; exact a1, by omega, h2q3_dense_mono hLive a3, fun u c => ?_⟩
  have h1 : aP j + h2QDenseIndex u c < r :=
    lt_of_lt_of_le (Nat.add_lt_add_left (H2QS.h2qs_dense_lt u c) _) a2
  rw [hSame _ h1]; exact a4 u c

theorem h2ceb_idx_split {Ii C idx : ℕ} (hC : 1 ≤ C) (h : idx < Ii*C) :
    ∃ c < Ii, ∃ v < C, idx = c*C+v := by
  refine ⟨idx / C, ?_, idx % C, Nat.mod_lt _ hC, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hC).2 h
  · have := Nat.div_add_mod idx C
    rw [Nat.mul_comm] at this; omega

/-- The program's output is the `H2Q3CEB` postcondition. -/
theorem h2ceb_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    {mem : ℕ → ℤ} {live : Set ℤ} {r fr rj frj ap : ℕ} {J : H2Q3CJW x hp} {aP : ℕ → ℕ}
    (hfrj : frj ≤ r) (hrf : r+3 ≤ fr)
    (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj frj)
    (hA : H2Q3CAPanels J.T mem live ap r aP) {out : State} {live' : Set ℤ}
    (hout : H2cebOut mem live fr J.T.total rj ap J.I.D.cols J.cb (h2cebDep J) (h2cebInn J)
      (h2cebCol J) (h2cebKF J) (h2cebVF J) out live') :
    H2Q3CEB W R gC M ps lim x hp hn source plan b hb out.mem live'
      (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total)
      (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+4) := by
  obtain ⟨o0, otab, ofill, o1, o2, o3, o4, ofr, ol1, ol2, ol3, osub⟩ := hout
  simp only [h2cebInn, h2cebCol, h2cebDep] at ofill ol2
  have hSame : ∀ z < frj, out.mem z = mem z := fun z hz => ofr z (by omega)
  have hJ' := h2q3ce_at_frame hJ hSame osub
  have hJ0 := hJ
  obtain ⟨-, -, -, -, -, -, hComp, -⟩ := hJ0
  have hrr : r ≤ fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total := by omega
  have hA' := h2ceb_apanels_frame hA hrr (fun z hz => ofr z (by omega)) osub
  refine ⟨J, rj, frj, ap, fr, aP, fun j => fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j,
    ?_, ?_, by omega, le_rfl, hJ', hA', ?_⟩
  · exact h2q3ceh_seg4 o1 o2 o3 o4
  · exact h2q3ceh_span (L := live') (a := fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total)
      (n := 4) fun c hc => ol3 c hc
  · refine ⟨by omega, h2q3ceh_span (L := live') (a := fr) (n := J.T.total) fun c hc => ol1 c hc, fun j hj => ?_⟩
    have hS1 := h2cebS_mono (h2cebInn J) (h2cebCol J) (h2cebDep J) (show j+1 ≤ J.T.total from hj)
    rw [h2cebS_succ] at hS1
    have hsz : ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth =
        h2cebSz (h2cebInn J) (h2cebCol J) (h2cebDep J) j := mul_pow _ _ _
    have hCpos : 1 ≤ (J.T.jobs j).p.cols^(J.T.jobs j).p.depth :=
      Nat.one_le_pow _ _ (J.T.jobs j).h.cols
    refine ⟨otab j hj, by dsimp only; rw [hsz]; omega, ?_, fun c v => ?_⟩
    · have hspan := h2q3ceh_span (L := live') (a := fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j)
        (n := ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth) fun idx hidx => by
        rw [hsz] at hidx
        obtain ⟨c, hc, v, hv, rfl⟩ := h2ceb_idx_split hCpos hidx
        have := ol2 j hj c hc v hv
        simpa [Nat.add_assoc] using this
      simpa using hspan
    · have hci := (finFunctionFinEquiv c).isLt
      have hvi := (finFunctionFinEquiv v).isLt
      have hf := ofill j hj _ hci _ hvi
      obtain ⟨-, -, -, -, -, hB⟩ := hComp.1 ⟨j, hj⟩
      have hkF : h2cebKF J j = J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) := by simp [h2cebKF, hj]
      have hvF : h2cebVF J j = J.I.valPtr (J.sOf ⟨j, hj⟩) := by simp [h2cebVF, hj]
      rw [hB c v]
      show out.mem (fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) j +
        ((finFunctionFinEquiv c).val*(J.T.jobs j).p.cols^(J.T.jobs j).p.depth+(finFunctionFinEquiv v).val)) = _
      rw [← Nat.add_assoc]
      rw [hf]
      rw [h2ceb_val_eq mem hCpos, hkF, hvF]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The depths, the `B` panel sizes and the job count are below the clocks of `d` and `c2`. -/
theorem h2ceb_sums (T : H2QTiles) :
    (∑ j ∈ Finset.range T.total, (T.jobs j).p.depth) ≤ h2QTileTime T ∧
    (∑ j ∈ Finset.range T.total, ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth) ≤
      h2QDenseTime T := by
  constructor
  · unfold h2QTileTime
    have h : ∑ j ∈ Finset.range T.total, (T.jobs j).p.depth ≤
        ∑ j ∈ Finset.range T.total, h2QJobDescTime (T.jobs j) :=
      Finset.sum_le_sum fun j _ => by
        unfold h2QJobDescTime selectorArenaShapeTime
        omega
    omega
  · unfold h2QDenseTime
    have h : ∑ j ∈ Finset.range T.total, ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth ≤
        ∑ j ∈ Finset.range T.total, (((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
          ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20) :=
      Finset.sum_le_sum fun j _ => by omega
    exact le_trans h (Nat.le_add_left _ _)

/-- The clock of the `B` panels. -/
theorem h2ceb_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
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
    (ht : t ≤ 30*(∑ j ∈ Finset.range J.T.total, h2cebDep J j)+
      140*h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+410*J.T.total+320) :
    t ≤ h2Clock (400*KB+320) M.N (fun pars => 200*gC pars+320) (foldedScratchOracleTask.pars x) := by
  have hdg := h2q3ceh_dense_ge J.T
  obtain ⟨hs1, hs2⟩ := h2ceb_sums J.T
  have hS : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total =
      ∑ j ∈ Finset.range J.T.total, ((J.T.jobs j).p.inner*(J.T.jobs j).p.cols)^(J.T.jobs j).p.depth := by
    unfold h2cebS h2cebSz
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (mul_pow _ _ _).symm
  have hD : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) =
      ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.depth := rfl
  have hs1' : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) ≤ h2QTileTime J.T := hD ▸ hs1
  have hs2' : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤ h2QDenseTime J.T := hS ▸ hs2
  clear hS hD hs1 hs2
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, c2, c3, -⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have hE : 1 ≤ h2Env (foldedScratchOracleTask.pars x)+1 := by omega
    generalize h2Env (foldedScratchOracleTask.pars x)+1 = E at c2 c3 hE ⊢
    have hx : (400*KB+320)*E = 400*(KB*E)+320*E := by ring
    rw [hx]
    clear hCost hOff hInv hJobs hLay
    omega
  · simp only [hr, ↓reduceIte]
    have h7 := hOff hr
    generalize (∑ j ∈ Finset.range J.T.total, selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel) = Q at h7
    clear hCost hOff hInv hJobs hLay
    generalize (400*KB+320)*(h2Env (foldedScratchOracleTask.pars x)+1) = Z
    have h9 : t ≤ 200*gC (foldedScratchOracleTask.pars x)+320 := by omega
    exact le_trans h9 (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EC (header): the stage `frontierH2Q3CE_header`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3ceh_live {L : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan L a n) {c : ℕ} (hc : c < n) :
    ((a+c : ℕ) : ℤ) ∈ L := by
  have := h c (by positivity) (by exact_mod_cast hc)
  simpa using this

def h2q3cehKB (M : H2MMenu) (W : ℕ) : ℕ := Classical.choose (h2Q3C_cost_done M W)

def h2q3cehNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := 0, cells := 25*polyBound s k pars+150, depth := 0 }

theorem h2q3cehNeed_poly (s k : ℕ) : PolyNeedN (h2q3cehNeed s k) := by
  refine ⟨s+8, k, fun pars => ?_⟩
  have e1 := h2Q_polyBound_succ s k pars
  have e2 : polyBound (s+2) k pars = 2*polyBound (s+1) k pars :=
    h2Q_polyBound_succ (s+1) k pars
  have e3 : polyBound (s+3) k pars = 2*polyBound (s+2) k pars :=
    h2Q_polyBound_succ (s+2) k pars
  have e4 : polyBound (s+4) k pars = 2*polyBound (s+3) k pars :=
    h2Q_polyBound_succ (s+3) k pars
  have e5 : polyBound (s+5) k pars = 2*polyBound (s+4) k pars :=
    h2Q_polyBound_succ (s+4) k pars
  have e6 : polyBound (s+6) k pars = 2*polyBound (s+5) k pars :=
    h2Q_polyBound_succ (s+5) k pars
  have e7 : polyBound (s+7) k pars = 2*polyBound (s+6) k pars :=
    h2Q_polyBound_succ (s+6) k pars
  have e8 : polyBound (s+8) k pars = 2*polyBound (s+7) k pars :=
    h2Q_polyBound_succ (s+7) k pars
  have hp := h2Q_polyBound_pos s k pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 25*polyBound s k pars+150 ≤ polyBound (s+8) k pars
    omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
def h2q3cehStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CEB W R gC M ps) (H2Q3CEC W R gC M ps) where
  lib := fun _ => [h2q3cehProg]
  entry := 0
  K := 250*h2q3cehKB M W+600
  N := M.N
  g := fun pars => 250*gC pars+600
  need := h2q3cehNeed s k
  need_poly := h2q3cehNeed_poly s k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, rj, frj, ap, bp, aP, bP, hSeg, hSpan, hfrj, hrf, hJ, hA, hB⟩ := hPre
    have hb0 : P[base+0]? = some h2q3cehProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(25*polyBound s k (foldedScratchOracleTask.pars x)+150) ≤ lim.space :=
      hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    obtain ⟨hTot, hWid⟩ := h2q3ceh_sizes hJ
    have hRp := hR (foldedScratchOracleTask.pars x)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, -⟩ := hJ0
    obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
    have hA' := hA
    have hB' := hB
    obtain ⟨hAt, hAs, hAj⟩ := hA
    obtain ⟨hBt, hBs, hBj⟩ := hB
    have gJ : ∀ i (hi : i < 12), mem (rj+i) = ([(frj : ℤ), (J.rr : ℤ), (J.jp : ℤ), (J.lt : ℤ),
        (J.zt : ℤ), (J.spc : ℤ), (J.T.w : ℤ), (J.T.total : ℤ), (J.T.base : ℤ), (J.T.hi : ℤ),
        (J.T.stage : ℤ), (J.T.width : ℤ)] : List ℤ)[i]'(by simpa using hi) := fun i hi =>
      hSegJ i (by simpa using hi)
    have gR : ∀ i (hi : i < 4), mem (r+i) = ([(fr : ℤ), (rj : ℤ), (ap : ℤ), (bp : ℤ)] : List ℤ)[i]'(by simpa using hi) :=
      fun i hi => hSeg i (by simpa using hi)
    have r1 : mem (r+1) = rj := by simpa using gR 1 (by norm_num)
    have r2 : mem (r+2) = ap := by simpa using gR 2 (by norm_num)
    have r3 : mem (r+3) = bp := by simpa using gR 3 (by norm_num)
    have j3 : mem (rj+3) = J.lt := by simpa using gJ 3 (by norm_num)
    have j4 : mem (rj+4) = J.zt := by simpa using gJ 4 (by norm_num)
    have j5 : mem (rj+5) = J.spc := by simpa using gJ 5 (by norm_num)
    have j6 : mem (rj+6) = J.T.w := by simpa using gJ 6 (by norm_num)
    have j7 : mem (rj+7) = J.T.total := by simpa using gJ 7 (by norm_num)
    have j8 : mem (rj+8) = J.T.base := by simpa using gJ 8 (by norm_num)
    have j9 : mem (rj+9) = J.T.hi := by simpa using gJ 9 (by norm_num)
    have j10 : mem (rj+10) = J.T.stage := by simpa using gJ 10 (by norm_num)
    have j11 : mem (rj+11) = J.T.width := by simpa using gJ 11 (by norm_num)
    have q1 := h2q3ceh_live hSpan (c := 1) (by norm_num)
    have q2 := h2q3ceh_live hSpan (c := 2) (by norm_num)
    have q3 := h2q3ceh_live hSpan (c := 3) (by norm_num)
    have z : ∀ i, i < 12 → ((rj+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hSpanJ hi
    have hz := hR (foldedScratchOracleTask.pars x)
    have hm : ∀ j < J.T.total, mem (ap+j) = (aP j : ℤ) ∧ mem (bp+j) = (bP j : ℤ) ∧
        mem (J.lt+2*j) = (J.qPtr j : ℤ) ∧ mem (J.lt+2*j+1) = (J.oPtr j : ℤ) := fun j hj => by
      obtain ⟨hq, -⟩ := hltj j hj
      refine ⟨(hAj j hj).1, (hBj j hj).1, ?_, ?_⟩
      · simpa using hq 0 (by simp)
      · simpa using hq 1 (by simp)
    have hl : ∀ j < J.T.total, ((ap+j : ℕ) : ℤ) ∈ live ∧ ((bp+j : ℕ) : ℤ) ∈ live ∧
        ((J.lt+2*j : ℕ) : ℤ) ∈ live ∧ ((J.lt+2*j+1 : ℕ) : ℤ) ∈ live := fun j hj =>
      ⟨h2q3ceh_live hAs hj, h2q3ceh_live hBs hj, h2q3ceh_live hlt2 (c := 2*j) (by linarith),
        by have := h2q3ceh_live hlt2 (c := 2*j+1) (by linarith); simpa [Nat.add_assoc] using this⟩
    have hr : ∀ j < J.T.total, ap+j < fr ∧ bp+j < fr ∧ J.lt+2*j+1 < fr := fun j hj =>
      ⟨by omega, by omega, by omega⟩
    have key := h2q3ceh_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rj := rj) (ap := ap) (bp := bp) (lt := J.lt) (zt := J.zt)
      (tot := J.T.total) (wd := J.T.width) (A := fun j => (aP j : ℤ)) (B := fun j => (bP j : ℤ))
      (Q := fun j => (J.qPtr j : ℤ)) (O := fun j => (J.oPtr j : ℤ)) (Z := fun c => (J.zl c : ℤ))
      (wv := J.T.w) (bs := J.T.base) (hi := J.T.hi) (stg := J.T.stage) (spc := J.spc)
      hsw (by omega) (by simp [frame]) (by simp [frame]) r1 r2 r3 j7 j3 j4 j11 j6 j8 j9 j10 j5
      q1 q2 q3 (z 7 (by norm_num)) (z 3 (by norm_num)) (z 4 (by norm_num)) (z 11 (by norm_num))
      (z 6 (by norm_num)) (z 8 (by norm_num)) (z 9 (by norm_num)) (z 10 (by norm_num))
      (z 5 (by norm_num)) hm hl hr (fun c hc => hFold.2 c hc) (fun c hc => h2q3ceh_live hFold.1 hc)
      (by omega) (by omega) (by omega) (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2q3ceh_clock (Classical.choose_spec (h2Q3C_cost_done M W)) hJ ht
    have hPost := h2q3ceh_post (aP := aP) (bP := bP) hfrj hrf hJ hA' hB' hout
    obtain ⟨o0, osrc, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ofold, ofr, olsrc, olrec, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', fr+4*J.T.total, fr+4*J.T.total+J.T.width+129, hT, hex, o0,
      by omega, by omega, by show _ ≤ fr+(25*polyBound s k (foldedScratchOracleTask.pars x)+150); omega,
      ?_, ?_, fun z hz => ofr z hz, hPost⟩
    · simpa using c0
    · simpa using olrec 0 (by omega)

/-- (EC, native M) The header, proved. -/
theorem frontierH2Q3CE_header_done : stub_pi% @frontierH2Q3CE_header.stmt := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2q3cehStage W R gC M ps s k hR⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EB (`B` panels): the stage `frontierH2Q3CE_bpanels`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2cebNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars,
    cells := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10,
    depth := 0 }

theorem h2cebNeed_poly (s k : ℕ) : PolyNeedN (h2cebNeed s k) := by
  refine ⟨2+((s+h2Q3VolK)+(s+h2Q3VolK)), (k+h2Q3VolK)+(k+h2Q3VolK), fun pars => ?_⟩
  have hge := h2Q_polyBound_ge (s+h2Q3VolK) (k+h2Q3VolK) pars
  have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hm : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars =
      polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_mul _ _ _ _ _
  have hc : 2^2 * polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars =
      polyBound (2+((s+h2Q3VolK)+(s+h2Q3VolK))) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_const _ _ _ _
  have hP : 65 ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars := by omega
  have h4 : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ _
    rw [← hc]; omega
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ _
    rw [← hc]; omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
def h2cebStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CEA W R gC M ps) (H2Q3CEB W R gC M ps) where
  lib := fun _ => [h2q3cebProg]
  entry := 0
  K := 400*h2q3cehKB M W+320
  N := M.N
  g := fun pars => 200*gC pars+320
  need := h2cebNeed s k
  need_poly := h2cebNeed_poly s k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, rj, frj, ap, aP, hSeg, hSpan, hfrj, hrf, hJ, hA⟩ := hPre
    have hb0 : P[base+0]? = some h2q3cebProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hword : ((polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := hNeed.word
    have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
    generalize hPd : polyBound (s+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) = Pd at hcells hword
    have hRP : R (foldedScratchOracleTask.pars x) ≤ Pd :=
      le_trans (hR _) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    have hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd :=
      hPd ▸ polyBound_mono (by omega) (by omega) _
    have hP65 : 64 < Pd := by
      rw [← hPd]; exact lt_of_le_of_lt (by omega) (h2Q_polyBound_ge _ _ _)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
    have hrjf : rj < fr := by omega
    have hrd := h2q3cjp_reads J.I hI
    obtain ⟨⟨rr1, rl1, -, -, rr2⟩, ⟨ro1, rol1, -, -, ro3, rol3, hro3⟩,
      ⟨ra, rd1, rdl1, rd2, ra4, ral4, ra5⟩, -⟩ := hrd
    have hPP : Pd ≤ Pd*Pd := Nat.le_mul_of_pos_left _ (by omega)
    have hRtot : J.T.total ≤ Pd := by omega
    have hRhl : J.T.hi-J.T.lo ≤ Pd := by omega
    have hSsz : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤ Pd*Pd := by
      have h1 : h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total ≤
          J.T.total*(J.T.hi-J.T.lo) := by
        unfold h2cebS
        refine h2ceb_sum_le J.T (h2cebSz (h2cebInn J) (h2cebCol J) (h2cebDep J)) _ fun j hj => ?_
        have := h2ceb_size_le hPure hj
        rw [mul_pow] at this
        exact this
      exact le_trans h1 (Nat.mul_le_mul hRtot hRhl)
    have hSeg1 : mem (r+1) = rj := by simpa using hSeg 1 (by simp)
    have hSeg2 : mem (r+2) = ap := by simpa using hSeg 2 (by simp)
    have j1 : mem (rj+1) = J.rr := by simpa using hSegJ 1 (by simp)
    have j2 : mem (rj+2) = J.jp := by simpa using hSegJ 2 (by simp)
    have j5 : mem (rj+5) = J.spc := by simpa using hSegJ 5 (by simp)
    have j7 : mem (rj+7) = J.T.total := by simpa using hSegJ 7 (by simp)
    have q1 := h2ceb_live hSpan (c := 1) (by norm_num)
    have q2 := h2ceb_live hSpan (c := 2) (by norm_num)
    have z1 := h2ceb_live hSpanJ (c := 1) (by norm_num)
    have z2 := h2ceb_live hSpanJ (c := 2) (by norm_num)
    have z5 := h2ceb_live hSpanJ (c := 5) (by norm_num)
    have z7 := h2ceb_live hSpanJ (c := 7) (by norm_num)
    have hF := h2ceb_facts hJ hrjf hRP hDN (by simpa using hword)
    have key := h2q3ceb_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rj := rj) (ap := ap) (tot := J.T.total) (jp := J.jp)
      (spc := J.spc) (rr := J.rr) (ro := J.I.ro) (grp := J.I.grp) (rd := J.I.rd) (ra := ra)
      (Dc := J.I.D.cols) (N := Pd) (cb := J.cb) (dep := h2cebDep J) (inn := h2cebInn J)
      (col := h2cebCol J) (keys := h2cebKF J) (vp := h2cebVF J) (s := h2cebSF J)
      hsw (by omega) (by simp [frame]) (by simp [frame]) hSeg1 hSeg2 j7 j2 j5 j1 rr1 ro3 ro1 rd1 ra4
      q1 q2 z7 z2 z5 z1 rl1 rol3 rol1 rdl1 ral4 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (le_trans (by exact_mod_cast Nat.le_add_left _ _) hword) hF (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2ceb_clock (Classical.choose_spec (h2Q3C_cost_done M W)) hJ ht
    have hPost := h2ceb_post hfrj hrf hJ hA hout
    obtain ⟨o0, otab, ofill, o1, o2, o3, o4, ofr, ol1, ol2, ol3, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total,
      fr+J.T.total+h2cebS (h2cebInn J) (h2cebCol J) (h2cebDep J) J.T.total+4, hT, hex, o0, by omega,
      by omega, by simp only [h2cebNeed]; rw [hPd]; omega, o1, by simpa using ol3 0 (by norm_num), fun z hz => ofr z hz, hPost⟩

/-- (EB, native M) The `B` panels, proved. -/
theorem frontierH2Q3CE_bpanels_done : stub_pi% @frontierH2Q3CE_bpanels.stmt := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2cebStage W R gC M ps s k hR⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, closed but for the A panels

`frontierH2Q3C_emit_of_apanels`: `frontierH2Q3C_emit` from the proved B panels, header, cost bound
and anchor certificate, given the A-panels stage as a hypothesis (plug in the proved
`frontierH2Q3CE_apanels_done` later).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (glue, proved) Format E2 with `jobs`' objects gives the emitted postcondition, with the proved
cost bound. -/
theorem h2q3ce_emitted_final {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage}
    (hOwn : H2Q3COwnerCons M ps) {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    (h : H2Q3CEC W R gC M ps lim x hp hn source plan b hb mem live r fr) :
    H2Q3CEmitted W R gC M lim x hp hn source plan b hb mem live r fr := by
  obtain ⟨J,rj,frj,-,hJ,hIn,hFr,hTab⟩ := h
  have hJ' := hJ
  obtain ⟨-,-,-,-,hI,hPlan,-,-,-,hLay,hCells,hRegion,hOff⟩ := hJ'
  have hI' := hI
  obtain ⟨-,-,-,-,hOwned,-⟩ := hI'
  obtain ⟨-,-,-,-,-,-,hInv,-⟩ := hOwned
  obtain ⟨-,-,-,hJobs,-⟩ := hPlan
  obtain ⟨vjobs,hCert,hLink⟩ := h2q3ce_cert_done J hJ (hOwn lim x hp hn source plan b hb mem live
    J.rr J.frr J.I hI)
  exact ⟨h2q3ceTiles J.T fr,J.I.D,J.I.O,fun j => J.I.gs (J.sOf j),J.zl,vjobs,hIn,hLay,hCert,hLink,
    h2q3ce_cbound_done J hJ,hFr,hTab,hJobs,hInv,hCells,hRegion,hOff⟩

/-- (emit, closed but for the A panels) -/
theorem frontierH2Q3C_emit_of_apanels (hA : stub_pi% @frontierH2Q3CE_apanels.stmt) :
    stub_pi% @frontierH2Q3C_emit.stmt := fun W R gC M ps hR => by
  obtain ⟨A⟩ := hA W R gC M ps hR
  obtain ⟨B⟩ := frontierH2Q3CE_bpanels_done W R gC M ps hR
  obtain ⟨C⟩ := frontierH2Q3CE_header_done W R gC M ps hR
  exact ⟨(A.seq (B.seq C)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2q3ce_emitted_final (h2q3ce_ownerCons M ps) h⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: pure facts for the incidence sort
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

theorem h2q3crTab_get {n ng : ℕ} (F : List (Fin n × Fin ng)) (i : ℕ) (hi : i < F.length) :
    (h2q3crTab F)[3*i]? = some (F[i].1.val : ℤ) ∧ (h2q3crTab F)[3*i+1]? = some (i : ℤ) ∧
    (h2q3crTab F)[3*i+2]? = some (F[i].2.val : ℤ) := by
  induction F using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton F p ih =>
    rw [h2q3crTab_snoc]
    have hl := h2q3crTab_length F
    by_cases h : i < F.length
    · obtain ⟨a, b, c⟩ := ih i h
      have e : (F ++ [p])[i] = F[i] := List.getElem_append_left h
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_left (by omega)]; exact a
      · rw [List.getElem?_append_left (by omega)]; exact b
      · rw [List.getElem?_append_left (by omega)]; exact c
    · have hi' : i = F.length := by simp at hi; omega
      subst hi'
      have e : (F ++ [p])[F.length] = p := by simp
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]; simp [hl]
      · rw [List.getElem?_append_right (by omega)]
        have : 3*F.length+1-(h2q3crTab F).length = 1 := by omega
        simp [this]
      · rw [List.getElem?_append_right (by omega)]
        have : 3*F.length+2-(h2q3crTab F).length = 2 := by omega
        simp [this]

theorem h2q3cr_ng_le {R ng : ℕ} (rl : Fin R → List (Fin ng)) (h : ∀ s : Fin ng, ∃ z, s ∈ rl z) :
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

theorem h2q3cr_lex (π : List ℕ) (s : ℕ → ℕ) (nb : ℕ) (hj : ∀ j ∈ π, j < nb)
    (hs : ∀ j ∈ π, s j < nb) (h : (π.map fun j => j + s j*nb).Pairwise (· ≤ ·)) :
    (π.map fun j => (s j, j)).Pairwise (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2)) := by
  rw [List.pairwise_map] at h ⊢
  refine h.imp_of_mem fun {a b} ha hb hab => ?_
  have h1 := hj a ha
  have h2 := hj b hb
  rcases lt_trichotomy (s a) (s b) with c | c | c
  · exact Or.inl c
  · right; refine ⟨c, ?_⟩; rw [c] at hab; omega
  · exfalso
    have : (s b+1)*nb ≤ s a*nb := Nat.mul_le_mul_right _ c
    nlinarith

theorem h2q3crCode_two (dig : ℕ → ℕ → ℕ) (nb j : ℕ) :
    l2bkCode (fun i t => if t < 2 then dig i t else 0) nb 2 j = dig j 0+dig j 1*nb := by
  simp [l2bkCode, Finset.sum_range_succ]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B2: the stage `frontierH2Q3CR_sortInc`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 8000000 in
theorem h2q3crSort_digits {R ng : ℕ} (F : List (Fin R × Fin ng)) {mem : ℕ → ℤ} {live : Set ℤ}
    {T3 N : ℕ} (hTseg : Seg mem T3 (h2q3crTab F)) (hTspan : oracleLightDenseSpan live T3 (3*N))
    (hN : N = F.length) :
    (∀ i < N, ∀ t < 2, ((T3+1+i*3+t : ℕ) : ℤ) ∈ live ∧
        mem (T3+1+i*3+t) = (((mem (T3+1+i*3+t)).toNat : ℕ) : ℤ) ∧
        (mem (T3+1+i*3+t)).toNat < N+ng+1) ∧
    (∀ j (hj : j < N), (mem (T3+1+j*3+0)).toNat = j ∧
        (mem (T3+1+j*3+1)).toNat = (F[j]?.map fun p => p.2.val).getD 0) := by
  have hlen := h2q3crTab_length F
  have hm : ∀ k (hk : k < (h2q3crTab F).length), mem (T3+k) = (h2q3crTab F)[k] :=
    fun k hk => hTseg k hk
  have hsl : ∀ k < 3*N, ((T3+k : ℕ) : ℤ) ∈ live := fun k hk => by
    have := hTspan k (by positivity) (by exact_mod_cast hk); push_cast; simpa using this
  have key : ∀ j (hj : j < N), mem (T3+(3*j+1)) = (j : ℤ) ∧ mem (T3+(3*j+2)) = ((F[j]'(by omega)).2.val : ℤ) := by
    intro j hj
    have hj' : j < F.length := by omega
    obtain ⟨g0, g1, g2⟩ := h2q3crTab_get F j hj'
    have hk1 : 3*j+1 < (h2q3crTab F).length := by omega
    have hk2 : 3*j+2 < (h2q3crTab F).length := by omega
    rw [List.getElem?_eq_getElem hk1] at g1
    rw [List.getElem?_eq_getElem hk2] at g2
    simp at g1 g2
    rw [hm _ hk1, hm _ hk2, g1, g2]
    exact ⟨rfl, rfl⟩
  refine ⟨fun i hi t ht => ?_, fun j hj => ?_⟩
  · obtain ⟨k1, k2⟩ := key i hi
    have hs : (F[i]'(by omega)).2.val < ng := (F[i]'(by omega)).2.isLt
    interval_cases t
    · have e : T3+1+i*3+0 = T3+(3*i+1) := by ring
      rw [e, k1]
      refine ⟨by have := hsl (3*i+1) (by omega); exact_mod_cast this, by simp, by simp; omega⟩
    · have e : T3+1+i*3+1 = T3+(3*i+2) := by ring
      rw [e, k2]
      refine ⟨by have := hsl (3*i+2) (by omega); exact_mod_cast this, by simp, by simp; omega⟩
  · obtain ⟨k1, k2⟩ := key j hj
    have e1 : T3+1+j*3+0 = T3+(3*j+1) := by ring
    have e2 : T3+1+j*3+1 = T3+(3*j+2) := by ring
    rw [e1, e2, k1, k2]
    simp [List.getElem?_eq_getElem (show j < F.length by omega)]

theorem h2q3cr_sizes {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {grp rOff aOff ro : ℕ}
    (hT : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff ro)
    (L : List (Fin (h2QReqs x hp))) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L) {N : ℕ}
    (hNN : N = (h2q3crFlat rl L).length) :
    N ≤ polyBound 64 32 (foldedScratchOracleTask.pars x) ∧ ng ≤ N := by
  have hflen : (h2q3crFlat rl L).length = ∑ z, (rl z).length := h2q3cr_flat_length rl L hNd hCo
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hrouted, hcap, -⟩ := hT
  exact ⟨by rw [hNN, hflen]; exact hcap.trans (h2Q3_polyBound_n_le 64 32 x), by rw [hNN, hflen]; exact h2q3cr_ng_le rl hrouted⟩

theorem h2q3cr_inc (M : H2MMenu) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups}
    {slot : ∀ g, O.K g ≃ Fin (O.keys g)} {valPtr : Fin ng → ℕ}
    {rl : Fin (h2QReqs x hp) → List (Fin ng)} {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ}
    {rPtr aPtr : Fin (h2QReqs x hp) → ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {grp rOff aOff ro : ℕ}
    (hT : H2MTabsAt' hc O gs slot valPtr rl sk rPtr aPtr mem live grp rOff aOff ro)
    (L : List (Fin (h2QReqs x hp))) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L) {N : ℕ}
    (hNN : N = (h2q3crFlat rl L).length)
    (hInv : H2MInventory M O) (hreg : h2Regular M.N (foldedScratchOracleTask.pars x)) :
    N ≤ h2q3crFlatC2 M*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  have hflen : (h2q3crFlat rl L).length = ∑ z, (rl z).length := h2q3cr_flat_length rl L hNd hCo
  obtain ⟨hinj, -, -, -, -, -, -, -, hrt, -, -, -⟩ := hT
  have hnd' : ∀ z, (rl z).Nodup := fun z => (hrt z).2.2.2.2.1
  have hrr : ∀ z g, g ∈ O.route z ↔ ∃ s ∈ rl z, gs s = g := fun z g => (hrt z).2.2.2.2.2 g
  have hcard := h2q3cr_route_card hinj hnd' hrr
  have := Classical.choose_spec (h2Q3CR_incEnv M) x hp D O hreg hInv
  rw [hNN, hflen, ← hcard]
  exact this

def h2q3crSortK (M : H2MMenu) : ℕ := 424*h2q3crFlatC2 M+1006
def h2q3crSortG (pars : List ℕ) : ℕ := 424*polyBound 64 32 pars+1006

def h2q3crSortNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 7+4*polyBound 64 32 pars, depth := 2 }

theorem h2q3crSortNeed_poly : PolyNeedN h2q3crSortNeed := by
  refine ⟨68, 32, fun pars => ?_⟩
  have e65 : polyBound 65 32 pars = 2*polyBound 64 32 pars := h2Q_polyBound_succ 64 32 pars
  have e66 : polyBound 66 32 pars = 2*polyBound 65 32 pars := h2Q_polyBound_succ 65 32 pars
  have e67 : polyBound 67 32 pars = 2*polyBound 66 32 pars := h2Q_polyBound_succ 66 32 pars
  have e68 : polyBound 68 32 pars = 2*polyBound 67 32 pars := h2Q_polyBound_succ 67 32 pars
  have hp := h2Q_polyBound_pos 64 32 pars
  have hg := h2Q_polyBound_ge 64 32 pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 7+4*polyBound 64 32 pars ≤ polyBound 68 32 pars
    omega
  · show 2 ≤ polyBound 68 32 pars
    omega

theorem h2q3crSort_clock (M : H2MMenu) {pars : List ℕ} {N' nb : ℕ} (hnb : nb ≤ 2*N'+1)
    (hcap : N' ≤ polyBound 64 32 pars)
    (hreg : h2Regular M.N pars → N' ≤ h2q3crFlatC2 M*(h2Env pars+1)) :
    h2q3crSortTime N' nb ≤ h2Clock (h2q3crSortK M) M.N h2q3crSortG pars := by
  unfold h2Clock h2q3crSortTime h2q3crRadixTime
  by_cases hr : h2Regular M.N pars
  · simp only [hr, ↓reduceIte]
    have h2 := hreg hr
    unfold h2q3crSortK
    nlinarith
  · simp only [hr, ↓reduceIte]
    unfold h2q3crSortG
    omega

set_option maxHeartbeats 32000000 in
def h2q3crSortStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2Q3CRB M ps) (H2Q3CRC M ps) where
  lib := h2q3crSortLib
  entry := 0
  K := h2q3crSortK M
  N := M.N
  g := h2q3crSortG
  need := h2q3crSortNeed
  need_poly := h2q3crSortNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, L, hSegB, hSpanB, hfro, hrf, hOwn, hNd, hCo, hCt, hrouted, hnd, hNN, hTseg,
      hT3, hTspan⟩ := hPre
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    have hb0 : P[base+0]? = some (h2q3crSortBody (base+1)) := by
      rw [hInst 0 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb1 : P[base+1]? = some (h2q3crRadixBody (base+2) (base+3)) := by
      rw [hInst 1 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb2 : P[base+2]? = some countSortBody := by
      rw [hInst 2 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    have hb3 : P[base+3]? = some copyBody := by
      rw [hInst 3 (by simp [h2q3crSortLib])]; simp [h2q3crSortLib]
    obtain ⟨hNc, hng⟩ := h2q3cr_sizes hTabs L hNd hCo hNN
    have hcells : fr+(7+4*polyBound 64 32 (foldedScratchOracleTask.pars x)) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hNd2 : d+2 ≤ lim.depth := hNeed.depth
    have e1 : mem (r+1) = ro := by have := hSegB 1 (by simp); simpa using this
    have e2 : mem (r+2) = N := by have := hSegB 2 (by simp); simpa using this
    have e3 : mem (r+3) = T3 := by have := hSegB 3 (by simp); simpa using this
    have e4 : mem (ro+2) = ng := by have := hSo 2 (by simp); simpa using this
    have lr1 : ((r+1 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 1 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr2 : ((r+2 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 2 (by norm_num) (by norm_num); push_cast; simpa using this
    have lr3 : ((r+3 : ℕ) : ℤ) ∈ live := by
      have := hSpanB 3 (by norm_num) (by norm_num); push_cast; simpa using this
    have lro2 : ((ro+2 : ℕ) : ℤ) ∈ live := by
      have := hdo 2 (by norm_num) (by norm_num); push_cast; simpa using this
    obtain ⟨hdigf, hdigv⟩ := h2q3crSort_digits (h2q3crFlat rl L) hTseg hTspan hNN
    have key := h2q3crSort_iends (P := P) (d := d) (b := b) (r := r) (fr := fr) (ro := ro)
      (ng := ng) (N := N) (T3 := T3) (mem := mem) (live := live)
      (dig := fun i t => (mem (T3+1+i*3+t)).toNat) hb1 hb2 hb3 hNd2 hsw
      (by omega) (by omega) (by omega) (by omega) (by omega) e1 lr1 e2 lr2
      e3 lr3 e4 lro2 hdigf
    obtain ⟨σ', t, live', hex, ht, q0, qL, qM, q1, q2, q3, q4, q5, l0, l1', l2', l3', l4',
      ⟨π, hπ, hseg, hsort⟩, hrange⟩ := key
    have hT : t ≤ h2Clock (h2q3crSortK M) M.N h2q3crSortG (foldedScratchOracleTask.pars x) := by
      refine ht.trans (h2q3crSort_clock M (by omega) hNc (fun hreg => ?_))
      exact h2q3cr_inc M hTabs L hNd hCo hNN hInv hreg
    have hπlt : ∀ j ∈ π, j < N := fun j hj => List.mem_range.mp (hπ.mem_iff.mp hj)
    refine ⟨_, hb0, σ', t, live', fr, fr+5+2*N+(N+ng+1)+1, hT, hex, q0, le_rfl, by omega, ?_, q1, l0,
      qM, ?_⟩
    · show _ ≤ fr+(7+4*polyBound 64 32 (foldedScratchOracleTask.pars x))
      omega
    refine ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, fr+5, D, hc, F, Tp, G, O, gs, slot,
      valPtr, rl, bl, rPtr, aPtr, L, π, ?_, ?_, by omega, by omega, ?_, hNd, hCo, hCt, hrouted, hnd,
      hNN, ?_, by omega, ?_, hπ, hseg, by omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · simpa using q1
      · simpa using q2
      · simpa using q3
      · simpa using q4
      · simpa using q5
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 5 := by exact_mod_cast hi
      interval_cases t'
      · simpa using l0
      · simpa using l1'
      · simpa using l2'
      · simpa using l3'
      · simpa using l4'
    · exact H2MOwnedAt'.frame hOwn (fun z hz => qM z (by omega)) qL
    · intro i hi
      have hl := h2q3crTab_length (h2q3crFlat rl L)
      rw [qM (T3+i) (by omega)]
      exact hTseg i hi
    · intro i h0 hi
      exact qL (hTspan i h0 hi)
    · intro i h0 hi
      have := hrange i h0 hi
      simpa using this
    · have hcode : π.map (l2bkCode (fun i t => if t < 2 then (mem (T3+1+i*3+t)).toNat else 0)
          (N+ng+1) 2) = π.map fun j => j + (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0)*(N+ng+1) := by
        refine List.map_congr_left fun j hj => ?_
        rw [h2q3crCode_two (fun i t => (mem (T3+1+i*3+t)).toNat)]
        obtain ⟨d0, d1⟩ := hdigv j (hπlt j hj)
        simp only [d0, d1]
      rw [hcode] at hsort
      refine h2q3cr_lex π _ (N+ng+1) (fun j hj => by have := hπlt j hj; omega) (fun j hj => ?_) hsort
      have := (hdigf j (hπlt j hj) 1 (by norm_num)).2.2
      rw [(hdigv j (hπlt j hj)).2] at this
      exact this

/-- (B2, native M) -/
theorem frontierH2Q3CR_sortInc_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRB M ps) (H2Q3CRC M ps)) := ⟨h2q3crSortStage M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the word-id table
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000 in
theorem h2q3crs_wid {M : H2MMenu} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
    {hp : 0 < x.p} {D : H2ADict x hp} {hc : D.AnchorsCapped} {F T : ℕ} {G : H2MGeom D hc F T}
    {O : H2MOwner D} {ng : ℕ} {gs : Fin ng → Fin O.groups} {slot : ∀ g, O.K g ≃ Fin (O.keys g)}
    {valPtr : Fin ng → ℕ} {rl : Fin (h2QReqs x hp) → List (Fin ng)}
    {sk : Fin (h2QReqs x hp) → Fin ng → List ℕ} {rPtr aPtr : Fin (h2QReqs x hp) → ℕ}
    {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    {rd frd grp rOff aOff r fr : ℕ}
    (h : H2MOwnedAt' M ps D hc G O gs slot valPtr rl sk rPtr aPtr lim hn source plan b hb mem live
      rd frd grp rOff aOff r fr) :
    ∃ dsc widTab : ℕ, mem (r+1) = rd ∧ mem (rd+2) = dsc ∧ ((rd+2 : ℕ) : ℤ) ∈ live ∧
      mem (dsc+8) = widTab ∧ ((dsc+8 : ℕ) : ℤ) ∈ live ∧
      (∀ z z' : Fin (h2QReqs x hp), 0 ≤ mem (widTab+z.val) ∧
        (mem (widTab+z.val) = mem (widTab+z'.val) ↔ D.query z = D.query z')) ∧
      dsc+9 ≤ rd ∧ rd+4 ≤ r ∧ widTab+h2QReqs x hp ≤ r ∧ oracleLightDenseSpan live widTab (h2QReqs x hp) := by
  obtain ⟨hS, hd, hfr, hrf, hNat, -⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, n1, n2, n3, n4, n5, n6, n7⟩ := hNat
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, d0, d1, d2, hmono, hpos, hsite,
    hcap, hreq, hqw, hwid, b1, e1, b2, e2, b3, e3, b4, e4, b5, e5, b6, e6, -⟩ := n6
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  refine ⟨dsc, widTab, by simpa using hS 1 (by simp), by simpa using n1 2 (by simp), sl rd 4 n2 2 (by norm_num),
    by simpa using d0 8 (by simp), sl dsc 9 d1 8 (by norm_num), hwid, d2, by omega, by omega, e5⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the whole scan program and its run

Frame `[b, r, fr]`, `r = [fr_C, ro, N, T3, permT]`:
```
N := M(r+2) ; T3 := M(r+3) ; permT := M(r+4) ; ro := M(r+1) ; ng := M(ro+2) ;
rd := M(ro+1) ; dsc := M(rd+2) ; widTab := M(dsc+8)
rowT := fr ; Wb := rowT+4ng ; Ib := Wb+N ; rec := Ib+2N ; gs, rows, ps1, pw := 0
for k < N: body
M(rec..rec+2) := [rec+3, ro, rowT] ; v0 := rec
```
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The prologue, followed by `s`. -/
def h2q3crsPro (s : Stmt) : Stmt :=
  .set 3 (M (v 1 +' k 2)) ;; .set 4 (M (v 1 +' k 3)) ;; .set 5 (M (v 1 +' k 4)) ;;
  .set 6 (M (v 1 +' k 1)) ;; .set 7 (M (v 6 +' k 2)) ;; .set 8 (M (v 6 +' k 1)) ;;
  .set 9 (M (v 8 +' k 2)) ;; .set 10 (M (v 9 +' k 8)) ;; .set 11 (v 2) ;;
  .set 12 (v 11 +' k 4 *' v 7) ;; .set 13 (v 12 +' v 3) ;; .set 14 (v 13 +' k 2 *' v 3) ;;
  .set 16 (k 0) ;; .set 17 (k 0) ;; .set 18 (k 0) ;; .set 19 (k 0) ;; s

def h2q3crsEpi : Stmt :=
  .store (v 14) (v 14 +' k 3) ;; .store (v 14 +' k 1) (v 6) ;; .store (v 14 +' k 2) (v 11) ;;
  .set 0 (v 14)

def h2q3crsProg : Stmt := h2q3crsPro (Stmt.for 15 (v 3) h2q3crsBody ;; h2q3crsEpi)

def h2q3crsTime (N : ℕ) : ℕ := 458*N+800

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3crsEpi_iends {σ : State} {r : Set ℤ} {rec ro fr : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h3 : 3 ≤ lim.space) (h14 : σ.loc 14 = rec) (h6 : σ.loc 6 = ro) (h11 : σ.loc 11 = fr)
    (hb : rec+2 < lim.space) :
    IEnds lim P d h2q3crsEpi σ r 60 fun σ' r' =>
      σ' = ⟨Function.update σ.loc 0 (rec : ℤ),
        Function.update (Function.update (Function.update σ.mem rec ((rec+3 : ℕ) : ℤ)) (rec+1) (ro : ℤ))
          (rec+2) (fr : ℤ)⟩ ∧
      r' = insert ((rec+2 : ℕ) : ℤ) (insert ((rec+1 : ℕ) : ℤ) (insert (rec : ℤ) r)) := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  unfold h2q3crsEpi
  refine IEnds.h2crStore (b := rec) (z := ((rec+3 : ℕ) : ℤ)) (ESR.var h14)
    (ESR.addN (a := v 14) (b := k 3) (za := rec) (zb := 3) (ESR.var h14) (ESR.const (by omega))
      (hW _ (by omega))) (by omega) (by simp only [Expr.cost]; omega) ?_
  have a1 : ESR lim ⟨σ.loc, Function.update σ.mem rec ((rec+3 : ℕ) : ℤ)⟩ (insert (rec : ℤ) r)
      (v 14 +' k 1) ((rec+1 : ℕ) : ℤ) :=
    ESR.addN (a := v 14) (b := k 1) (za := rec) (zb := 1) (ESR.var h14) (ESR.const (by omega)) (hW _ (by omega))
  refine IEnds.h2crStore (b := rec+1) (z := (ro : ℤ)) (by exact a1) (ESR.var h6) (by omega)
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crStore (b := rec+2) (z := (fr : ℤ))
    (ESR.addN (a := v 14) (b := k 2) (za := rec) (zb := 2) (ESR.var h14) (ESR.const (by omega))
      (hW _ (by omega))) (ESR.var h11) (by omega) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetLast (z := (rec : ℤ)) (ESR.var h14) (by simp only [Expr.cost]; omega) ?_
  exact ⟨rfl, rfl⟩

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
# H2 / Q3, c1' `rows`, B3: the prologue
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem h2q3crsPro_iends {s : Stmt} {σ : State} {r : Set ℤ} {T : ℕ} {Q : State → Set ℤ → Prop}
    {rr fr ro N T3 permT ng rd dsc widTab : ℕ} (hsw : (lim.space : ℤ) ≤ lim.word)
    (h1 : σ.loc 1 = rr) (h2 : σ.loc 2 = fr)
    (m2 : σ.mem (rr+2) = N) (m3 : σ.mem (rr+3) = T3) (m4 : σ.mem (rr+4) = permT)
    (m1 : σ.mem (rr+1) = ro) (m7 : σ.mem (ro+2) = ng) (m8 : σ.mem (ro+1) = rd)
    (m9 : σ.mem (rd+2) = dsc) (m10 : σ.mem (dsc+8) = widTab)
    (l2 : ((rr+2 : ℕ) : ℤ) ∈ r) (l3 : ((rr+3 : ℕ) : ℤ) ∈ r) (l4 : ((rr+4 : ℕ) : ℤ) ∈ r)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ r) (l7 : ((ro+2 : ℕ) : ℤ) ∈ r) (l8 : ((ro+1 : ℕ) : ℤ) ∈ r)
    (l9 : ((rd+2 : ℕ) : ℤ) ∈ r) (l10 : ((dsc+8 : ℕ) : ℤ) ∈ r)
    (b : fr+4*ng+N+2*N+3 ≤ lim.space) (b2 : rr+4 < lim.space) (b3 : ro+2 < lim.space)
    (b4 : rd+2 < lim.space) (b5 : dsc+8 < lim.space)
    (hT : 300 ≤ T)
    (h : ∀ σ' : State, σ'.mem = σ.mem → σ'.loc 1 = rr → σ'.loc 2 = fr → σ'.loc 3 = N → σ'.loc 4 = T3 →
      σ'.loc 5 = permT → σ'.loc 6 = ro → σ'.loc 7 = ng → σ'.loc 10 = widTab → σ'.loc 11 = fr →
      σ'.loc 12 = ((fr+4*ng : ℕ) : ℤ) → σ'.loc 13 = ((fr+4*ng+N : ℕ) : ℤ) →
      σ'.loc 14 = ((fr+4*ng+N+2*N : ℕ) : ℤ) → σ'.loc 16 = 0 → σ'.loc 17 = 0 → σ'.loc 18 = 0 →
      σ'.loc 19 = 0 → IEnds lim P d s σ' r (T-300) Q) :
    IEnds lim P d (h2q3crsPro s) σ r T Q := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have h1' : ((rr : ℕ) : ℤ) = σ.loc 1 := h1.symm
  unfold h2q3crsPro
  refine IEnds.h2crLdE (x := 3) (z := (rr+2)) (w := (N:ℤ))
    (ESR.addN (a := v 1) (b := k 2) (za := rr) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m2) (by decide) l2 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 4) (z := (rr+3)) (w := (T3:ℤ))
    (ESR.addN (a := v 1) (b := k 3) (za := rr) (zb := 3) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m3) (by decide) l3 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 5) (z := (rr+4)) (w := (permT:ℤ))
    (ESR.addN (a := v 1) (b := k 4) (za := rr) (zb := 4) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m4) (by decide) l4 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 6) (z := (rr+1)) (w := (ro:ℤ))
    (ESR.addN (a := v 1) (b := k 1) (za := rr) (zb := 1) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m1) (by decide) l1 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 7) (z := (ro+2)) (w := (ng:ℤ))
    (ESR.addN (a := v 6) (b := k 2) (za := ro) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m7) (by decide) l7 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 8) (z := (ro+1)) (w := (rd:ℤ))
    (ESR.addN (a := v 6) (b := k 1) (za := ro) (zb := 1) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m8) (by decide) l8 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 9) (z := (rd+2)) (w := (dsc:ℤ))
    (ESR.addN (a := v 8) (b := k 2) (za := rd) (zb := 2) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m9) (by decide) l9 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crLdE (x := 10) (z := (dsc+8)) (w := (widTab:ℤ))
    (ESR.addN (a := v 9) (b := k 8) (za := dsc) (zb := 8) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.const (by omega)) (hW _ (by omega)))
    (by omega) (by simpa using m10) (by decide) l10 (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 11) (z := (fr:ℤ)) (ESR.var (by simp [Function.update_apply, h1, h2])) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 12) (z := ((fr+4*ng : ℕ) : ℤ))
    (ESR.addN (a := v 11) (b := k 4 *' v 7) (za := fr) (zb := 4*ng) (ESR.var (by simp [Function.update_apply, h1, h2]))
      (ESR.mulN (ESR.const (by omega)) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 13) (z := ((fr+4*ng+N : ℕ) : ℤ))
    (ESR.addN (a := v 12) (b := v 3) (za := fr+4*ng) (zb := N) (ESR.var (by simp [Function.update_apply, h1, h2])) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 14) (z := ((fr+4*ng+N+2*N : ℕ) : ℤ))
    (ESR.addN (a := v 13) (b := k 2 *' v 3) (za := fr+4*ng+N) (zb := 2*N) (ESR.var (by simp [Function.update_apply, h1, h2]))
      (ESR.mulN (ESR.const (by omega)) (ESR.var (by simp [Function.update_apply, h1, h2])) (hW _ (by omega))) (hW _ (by omega)))
    (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 16) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 17) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 18) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.h2crSetE (x := 19) (z := 0) (ESR.const (by omega)) (by simp only [Expr.cost]; omega) ?_
  refine IEnds.mono (h _ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ (fun _ _ q => q)
  all_goals first | (simp only [Expr.cost]; omega) | simp [Function.update_apply, h1, h2]

theorem H2q3crsCfg.TInv_mono {c : H2q3crsCfg} {r r' : Set ℤ} {k : ℕ} (h : c.TInv r k) (hr : r ⊆ r') :
    c.TInv r' k :=
  ⟨fun i hi => ⟨hr (h.1 i hi).1, hr (h.1 i hi).2⟩, fun i hi => hr (h.2.1 i hi),
    fun i hi t ht => hr (h.2.2 i hi t ht)⟩

set_option maxHeartbeats 16000000 in
theorem h2q3crsProg_iends {c : H2q3crsCfg} {N ng T3 permT widTab : ℕ} {jq : ℕ → ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {b rr fr ro rd dsc : ℕ}
    (hD : H2q3crsData lim c N ng T3 permT widTab jq mem live)
    (hrow : c.rowT = fr) (hWb : c.Wb = fr+4*ng) (hIb : c.Ib = fr+4*ng+N)
    (m2 : mem (rr+2) = N) (m3 : mem (rr+3) = T3) (m4 : mem (rr+4) = permT)
    (m1 : mem (rr+1) = ro) (m7 : mem (ro+2) = ng) (m8 : mem (ro+1) = rd)
    (m9 : mem (rd+2) = dsc) (m10 : mem (dsc+8) = widTab)
    (l2 : ((rr+2 : ℕ) : ℤ) ∈ live) (l3 : ((rr+3 : ℕ) : ℤ) ∈ live) (l4 : ((rr+4 : ℕ) : ℤ) ∈ live)
    (l1 : ((rr+1 : ℕ) : ℤ) ∈ live) (l7 : ((ro+2 : ℕ) : ℤ) ∈ live) (l8 : ((ro+1 : ℕ) : ℤ) ∈ live)
    (l9 : ((rd+2 : ℕ) : ℤ) ∈ live) (l10 : ((dsc+8 : ℕ) : ℤ) ∈ live)
    (b2 : rr+4 < lim.space) (b3 : ro+2 < lim.space)
    (b4 : rd+2 < lim.space) (b5 : dsc+8 < lim.space) :
    IEnds lim P d h2q3crsProg ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩ live (h2q3crsTime N)
      fun σ' r' => σ'.loc 0 = ((fr+4*ng+N+2*N : ℕ) : ℤ) ∧
        σ'.mem = Function.update (Function.update (Function.update (c.mem mem N) (fr+4*ng+N+2*N)
          ((fr+4*ng+N+2*N+3 : ℕ) : ℤ)) (fr+4*ng+N+2*N+1) (ro : ℤ)) (fr+4*ng+N+2*N+2) (fr : ℤ) ∧
        live ⊆ r' ∧ c.TInv r' N ∧ ((fr+4*ng+N+2*N : ℕ) : ℤ) ∈ r' ∧
        ((fr+4*ng+N+2*N+1 : ℕ) : ℤ) ∈ r' ∧ ((fr+4*ng+N+2*N+2 : ℕ) : ℤ) ∈ r' := by
  have hroom := hD.hroom
  have hsw := hD.hsw
  have hroom' : fr+4*ng+N+2*N+3 ≤ lim.space := by rw [hIb] at hroom; omega
  refine h2q3crsPro_iends (σ := ⟨frame [(b : ℤ),(rr : ℤ),(fr : ℤ)], mem⟩) (rr := rr) (fr := fr) (ro := ro)
    (N := N) (T3 := T3) (permT := permT) (ng := ng) (rd := rd) (dsc := dsc) (widTab := widTab)
    hsw (by simp [frame, Function.update_apply]) (by simp [frame, Function.update_apply])
    m2 m3 m4 m1 m7 m8 m9 m10 l2 l3 l4 l1 l7 l8 l9 l10 hroom' b2 b3 b4 b5 (by unfold h2q3crsTime; omega) ?_
  intro σ1 hm h1 h2 e3 e4 e5 e6 e7 e10 e11 e12 e13 e14 e16 e17 e18 e19
  have hm' : σ1.mem = mem := hm
  refine IEnds.seq (458*N+6) (h2q3crsLoop_iends hD (cc := σ1.loc) (by simpa using e3) (by simpa using e4)
    (by simpa using e5) (by simpa using e10) (by rw [e11, hrow]) (by rw [e12, hWb]) (by rw [e13, hIb])
    (fun x _ => rfl) e16 e17 e18 (by rw [hm']) subset_rfl) ?_ (by unfold h2q3crsTime; omega)
  rintro σ2 r2 ⟨-, hL⟩
  have f6 : σ2.loc 6 = ro := (hL.1 6 (by norm_num)).trans e6
  have f11 : σ2.loc 11 = fr := (hL.1 11 (by norm_num)).trans e11
  have f14 : σ2.loc 14 = ((fr+4*ng+N+2*N : ℕ) : ℤ) := (hL.1 14 (by norm_num)).trans e14
  have hmem : σ2.mem = c.mem mem N := by rw [hL.2.2.2.1]
  refine IEnds.mono (h2q3crsEpi_iends (P := P) (d := d) (r := r2) hsw (by omega) f14 f6 f11 (by omega)) ?_ ?_
  · unfold h2q3crsTime; omega
  · rintro σ3 r3 ⟨e8, e9⟩
    subst e9
    refine ⟨?_, ?_, ?_, ?_, by simp, by simp, by simp⟩
    · rw [e8]; simp
    · rw [e8, hmem]
    · intro y hy
      simp [hL.2.2.2.2.1 hy]
    · exact H2q3crsCfg.TInv_mono hL.2.2.2.2.2 (fun y hy => by simp [hy])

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
# H2 / Q3, c1' `rows`, B3: pure facts about the groups

`rwf` is the representative of row `p`; the facts are about indices only.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem h2q3crs_span {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 h1
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = t := ⟨i.toNat, by omega⟩
  have := h t (by omega); push_cast at this; exact this

theorem h2q3crs_nodup_core {R N : ℕ} {α : Type*} (qry : Fin R → α) (zF : ℕ → Fin R)
    (c : H2q3crsCfg) (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j)
    (hq : ∀ i j, i < N → j < N → (qry (zF i) = qry (zF j) ↔ c.wq i = c.wq j))
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → qry (zF a) = qry (zF d) →
      qry (zF b) = qry (zF a))
    {s n : ℕ} (rwf : ℕ → Fin R)
    (hrwf : ∀ p < n, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ rwf p = zF (h2q3crsBst c.sq c.wq i))
    {p q : ℕ} (hpq : p < q) (hq' : q < n) : qry (rwf p) ≠ qry (rwf q) := by
  intro heq
  obtain ⟨i, hiN, his, hir, hiw⟩ := hrwf p (by omega)
  obtain ⟨j, hjN, hjs, hjr, hjw⟩ := hrwf q hq'
  obtain ⟨a1, a2, a3, a4, a5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) i
  obtain ⟨d1, d2, d3, d4, d5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) j
  have ha := h2q3crsBst_le (sq := c.sq) (wq := c.wq) i
  have hd := h2q3crsBst_le (sq := c.sq) (wq := c.wq) j
  generalize h2q3crsBst c.sq c.wq i = a at *
  generalize h2q3crsBst c.sq c.wq j = d at *
  have ar : c.r a = p := by rw [← hir]; exact a3
  have dr : c.r d = q := by rw [← hjr]; exact d3
  have had : a < d := by
    by_contra hc
    have := h2q3crsRow_mono (wq := c.wq) hm a (by omega) d (by omega) (by omega)
    change c.r d ≤ c.r a at this
    omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d'+1 := ⟨d-1, by omega⟩
  have hb := d5
  rw [h2q3crsBlk_succ] at hb
  have hs : c.sq (d'+1) = c.sq d' := by
    by_contra hne
    have : c.r (d'+1) = 0 := by
      show h2q3crsRow c.sq c.wq (d'+1) = 0
      simp [h2q3crsRow_succ, hne]
    omega
  have hw : c.wq (d'+1) ≠ c.wq d' := by tauto
  rw [hiw, hjw] at heq
  have h1 := hLm a d' (d'+1) (by omega) (by omega) (by omega) (by omega) heq
  have h2 : qry (zF d') = qry (zF (d'+1)) := h1.trans heq
  exact hw ((hq d' (d'+1) (by omega) (by omega)).mp h2).symm

theorem h2q3crs_nodup {R N : ℕ} {α : Type*} (qry : Fin R → α) (zF : ℕ → Fin R)
    (c : H2q3crsCfg) (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j)
    (hq : ∀ i j, i < N → j < N → (qry (zF i) = qry (zF j) ↔ c.wq i = c.wq j))
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → qry (zF a) = qry (zF d) →
      qry (zF b) = qry (zF a))
    {s n : ℕ} (rwf : ℕ → Fin R)
    (hrwf : ∀ p < n, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ rwf p = zF (h2q3crsBst c.sq c.wq i)) :
    (((List.range n).map rwf).map qry).Nodup := by
  rw [List.map_map]
  refine List.Nodup.map_on ?_ (List.nodup_range)
  intro p hp q hq' heq
  rw [List.mem_range] at hp hq'
  rcases lt_trichotomy p q with h | h | h
  · exact absurd heq (h2q3crs_nodup_core qry zF c hm hq hLm rwf hrwf h hq')
  · exact h
  · exact absurd heq.symm (h2q3crs_nodup_core qry zF c hm hq hLm rwf hrwf h hp)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: one group's output
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The representative of row `p`, read back from memory. -/
def h2q3crsRwf {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base p : ℕ) : Fin R :=
  if h : (m (base+p)).toNat < R then ⟨(m (base+p)).toNat, h⟩ else zF 0

def h2q3crsRw {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base n : ℕ) : List (Fin R) :=
  (List.range n).map (h2q3crsRwf zF m base)

def h2q3crsIl {R : ℕ} (zF : ℕ → Fin R) (c : H2q3crsCfg) (g n : ℕ) : List (Fin R × ℕ) :=
  (List.range n).map fun p => (zF (g+p), c.r (g+p))

theorem h2q3crs_rwf_val {R : ℕ} (zF : ℕ → Fin R) (m : ℕ → ℤ) (base p : ℕ) (z : Fin R)
    (h : m (base+p) = (z.val : ℤ)) : h2q3crsRwf zF m base p = z := by
  unfold h2q3crsRwf
  rw [h]
  simp

theorem h2q3crs_seg_pairs (m : ℕ → ℤ) (a : ℕ) (f g : ℕ → ℤ) : ∀ n : ℕ,
    (∀ p < n, m (a+2*p) = f p ∧ m (a+2*p+1) = g p) →
    Seg m a ((List.range n).flatMap fun p => [f p, g p]) := by
  intro n
  induction n with
  | zero => intro _ i hi; simp at hi
  | succ n ih =>
    intro h
    have hl : ((List.range n).flatMap fun p => [f p, g p]).length = 2*n := by
      clear ih h
      induction n with
      | zero => simp
      | succ n ih => rw [List.range_succ, List.flatMap_append]; simp [ih]; ring
    rw [List.range_succ, List.flatMap_append]
    refine h2q3cr_seg_append (ih fun p hp => h p (by omega)) (fun i hi => rfl) ?_
    intro i hi
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil] at hi
    rw [hl]
    obtain ⟨h1, h2⟩ := h n (by omega)
    interval_cases i
    · simpa using h1
    · simpa using h2


section
variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng N : ℕ}
  (rl : Fin (h2QReqs x hp) → List (Fin ng)) (zF : ℕ → Fin (h2QReqs x hp)) (c : H2q3crsCfg)

/-- Cells of the representatives of group `s`, with the entry realising each row. -/
theorem h2q3crs_cells (hz : ∀ i, c.zq i = (zF i).val) {m : ℕ → ℤ} {r : Set ℤ} {ℓ s : ℕ}
    (hℓ : ℓ < N) (hℓs : c.sq ℓ = s) (hI : c.Inv m N) (hT : c.TInv r N) :
    ∀ p < c.r ℓ + 1, ∃ i, i < N ∧ c.sq i = s ∧ c.r i = p ∧ c.g i = c.g ℓ ∧
      h2q3crsRwf zF m (c.Wb + c.g ℓ) p = zF (h2q3crsBst c.sq c.wq i) ∧
      ((c.Wb + c.g ℓ + p : ℕ) : ℤ) ∈ r := by
  intro p hp
  obtain ⟨i, hi, e1, e2, e3⟩ := h2q3crsRow_cover (sq := c.sq) (wq := c.wq) ℓ p (by show p ≤ c.r ℓ; omega)
  have hbl := h2q3crsBst_le (sq := c.sq) (wq := c.wq) i
  have hA : c.Wb + c.g ℓ + p = c.Wb + c.A i := by
    simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
  have hv := hI.2.1 i (by omega)
  refine ⟨i, by omega, by rw [e1, hℓs], e2, e3, ?_, ?_⟩
  · refine h2q3crs_rwf_val zF m _ _ _ ?_
    rw [hA, hv, hz]
  · rw [hA]; exact hT.2.1 i (by omega)

theorem h2q3crs_group (hz : ∀ i, c.zq i = (zF i).val)
    (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
    (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)
    (hq : ∀ i j, i < N → j < N → (D.query (zF i) = D.query (zF j) ↔ c.wq i = c.wq j))
    (hdist : ∀ i j, i < N → j < N → c.sq i = c.sq j → zF i = zF j → i = j)
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → D.query (zF a) = D.query (zF d) →
      D.query (zF b) = D.query (zF a))
    {m : ℕ → ℤ} {r : Set ℤ} {rec : ℕ} (hI : c.Inv m N) (hT : c.TInv r N) (hrec : c.Ib+2*N ≤ rec)
    (s : Fin ng) {ℓ : ℕ} (hℓ : ℓ < N) (hℓs : c.sq ℓ = s.val) (hmax : ∀ j, j < N → c.sq j = s.val → j ≤ ℓ)
    (hmemb : ∀ z, s ∈ rl z ↔ ∃ i, i < N ∧ c.sq i = s.val ∧ zF i = z) :
    Seg m (c.rowT+4*s.val) [((c.Wb + c.g ℓ : ℕ) : ℤ),
        ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length : ℤ), ((c.Ib+2*c.g ℓ : ℕ) : ℤ),
        ((h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length : ℤ)] ∧
    Seg m (c.Wb + c.g ℓ) ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).map fun z => (z.val : ℤ)) ∧
    c.Wb + c.g ℓ + (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length ≤ rec ∧
    oracleLightDenseSpan r ((c.Wb + c.g ℓ : ℕ) : ℤ) (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length ∧
    Seg m (c.Ib+2*c.g ℓ) ((h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).flatMap fun p => [(p.1.val : ℤ), (p.2 : ℤ)]) ∧
    c.Ib+2*c.g ℓ + 2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length ≤ rec ∧
    oracleLightDenseSpan r ((c.Ib+2*c.g ℓ : ℕ) : ℤ) (2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length : ℕ) ∧
    ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).map D.query).Nodup ∧
    (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).Nodup ∧
    (∀ z, s ∈ rl z ↔ ∃ i, (z, i) ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)) ∧
    (∀ i < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length,
      ∃ p ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ), p.2 = i) ∧
    ∀ p ∈ h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ), ∃ h : p.2 < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length,
      D.query ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨p.2, h⟩) = D.query p.1 ∧
        s ∈ rl ((h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨p.2, h⟩) := by
  have hgl := h2q3crsRow_add (sq := c.sq) (wq := c.wq) ℓ
  have hgle : c.g ℓ + c.r ℓ ≤ ℓ := by
    simp only [H2q3crsCfg.g, H2q3crsCfg.r]; omega
  have hgs : c.sq (c.g ℓ) = c.sq ℓ := h2q3crsGst_sq (sq := c.sq) ℓ
  have hgmem : ∀ e, c.g ℓ ≤ e → e ≤ ℓ → c.sq e = s.val := fun e h1 h2 => by
    have a1 := hm (c.g ℓ) e h1 (by omega)
    have a2 := hm e ℓ h2 hℓ
    omega
  have hgmin : ∀ e, e < N → c.sq e = s.val → c.g ℓ ≤ e ∧ e ≤ ℓ := fun e he hs =>
    ⟨h2q3crsGst_min hm ℓ hℓ e (hmax e he hs) (by omega), hmax e he hs⟩
  have hcells := h2q3crs_cells zF c hz hℓ hℓs hI hT
  have hlen_rw : (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length = c.r ℓ + 1 := by
    simp [h2q3crsRw]
  have hlen_il : (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length = ℓ+1-c.g ℓ := by
    simp [h2q3crsIl]
  have hrwv : ∀ p < c.r ℓ + 1, m (c.Wb + c.g ℓ + p) = ((h2q3crsRwf zF m (c.Wb + c.g ℓ) p).val : ℤ) := by
    intro p hp
    obtain ⟨i, hiN, his, hir, hig, hw, hr⟩ := hcells p hp
    have hA : c.Wb + c.g ℓ + p = c.Wb + c.A i := by
      simp only [H2q3crsCfg.A, H2q3crsCfg.g, H2q3crsCfg.r] at *; omega
    rw [hw, hA, hI.2.1 i hiN, hz]
  have h3 := hI.2.2 ℓ hℓ (by
    by_cases h : ℓ + 1 = N
    · exact Or.inl h
    · right; intro h'; have := hmax (ℓ+1) (by omega) (by rw [h', hℓs]); omega)
  rw [hℓs] at h3
  obtain ⟨c0, c1, c2, c3⟩ := h3
  have hil_nd : ∀ p q, p < ℓ+1-c.g ℓ → q < ℓ+1-c.g ℓ → zF (c.g ℓ+p) = zF (c.g ℓ+q) → p = q := by
    intro p q hp hq' he
    have := hdist (c.g ℓ+p) (c.g ℓ+q) (by omega) (by omega)
      (by rw [hgmem _ (by omega) (by omega), hgmem _ (by omega) (by omega)]) he
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp only [List.length_cons, List.length_nil] at hi
    rw [hlen_rw, hlen_il]
    interval_cases i
    · simpa using c0
    · simpa using c1
    · simpa using c2
    · simpa using c3
  · intro i hi
    simp only [h2q3crsRw, List.map_map, List.length_map, List.length_range] at hi
    simp only [h2q3crsRw, List.map_map, List.getElem_map, List.getElem_range, Function.comp]
    exact hrwv i hi
  · rw [hlen_rw]; omega
  · refine h2q3crs_span (a := c.Wb + c.g ℓ) (n := (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length) ?_
    intro t ht
    rw [hlen_rw] at ht
    exact (hcells t ht).choose_spec.2.2.2.2.2
  · have e : (h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).flatMap (fun p => [(p.1.val : ℤ), (p.2 : ℤ)]) =
        (List.range (ℓ+1-c.g ℓ)).flatMap fun p => [((zF (c.g ℓ+p)).val : ℤ), ((c.r (c.g ℓ+p) : ℕ) : ℤ)] := by
      simp [h2q3crsIl, List.flatMap_map]
    rw [e]
    refine h2q3crs_seg_pairs m _ _ _ _ fun p hp => ?_
    have := hI.1 (c.g ℓ+p) (by omega)
    rw [show c.Ib+2*c.g ℓ+2*p = c.Ib+2*(c.g ℓ+p) by ring, this.1.trans (by rw [hz])]
    exact ⟨rfl, this.2⟩
  · rw [hlen_il]; omega
  · refine h2q3crs_span (a := c.Ib+2*c.g ℓ) (n := 2*(h2q3crsIl zF c (c.g ℓ) (ℓ+1-c.g ℓ)).length) ?_
    intro t ht
    rw [hlen_il] at ht
    obtain ⟨p, hp⟩ : ∃ p, t = 2*p ∨ t = 2*p+1 := ⟨t/2, by omega⟩
    rcases hp with rfl | rfl
    · rw [show c.Ib+2*c.g ℓ+2*p = c.Ib+2*(c.g ℓ+p) by ring]
      exact (hT.1 (c.g ℓ+p) (by omega)).1
    · rw [show c.Ib+2*c.g ℓ+(2*p+1) = c.Ib+2*(c.g ℓ+p)+1 by ring]
      exact (hT.1 (c.g ℓ+p) (by omega)).2
  · exact h2q3crs_nodup D.query zF c hm hq hLm (s := s.val) (n := c.r ℓ + 1)
      (h2q3crsRwf zF m (c.Wb + c.g ℓ)) fun p hp => by
        obtain ⟨i, hiN, his, hir, hig, hw, hr⟩ := hcells p hp
        exact ⟨i, hiN, his, hir, hw⟩
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro p hp q hq' he
    rw [List.mem_range] at hp hq'
    exact hil_nd p q hp hq' (congrArg Prod.fst he)
  · intro z
    rw [hmemb z]
    constructor
    · rintro ⟨e, he, hes, hez⟩
      obtain ⟨h1, h2⟩ := hgmin e he hes
      refine ⟨c.r e, ?_⟩
      simp only [h2q3crsIl, List.mem_map, List.mem_range]
      refine ⟨e - c.g ℓ, by omega, ?_⟩
      rw [show c.g ℓ + (e - c.g ℓ) = e by omega, hez]
    · rintro ⟨i, hi⟩
      simp only [h2q3crsIl, List.mem_map, List.mem_range] at hi
      obtain ⟨p, hp, hpe⟩ := hi
      have := congrArg Prod.fst hpe
      simp only at this
      exact ⟨c.g ℓ + p, by omega, hgmem _ (by omega) (by omega), this⟩
  · intro i hi
    rw [hlen_rw] at hi
    obtain ⟨e, heN, hes, her, heg, -, -⟩ := hcells i hi
    have h1 : c.g ℓ ≤ e := by
      have := h2q3crsGst_le (sq := c.sq) e
      change c.g e ≤ e at this
      omega
    have h2 := hmax e heN hes
    refine ⟨(zF e, c.r e), ?_, her⟩
    simp only [h2q3crsIl, List.mem_map, List.mem_range]
    exact ⟨e - c.g ℓ, by omega, by rw [show c.g ℓ + (e - c.g ℓ) = e by omega]⟩
  · intro p hp
    simp only [h2q3crsIl, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq', rfl⟩ := hp
    have heN : c.g ℓ + q < N := by omega
    have hes := hgmem (c.g ℓ + q) (by omega) (by omega)
    have hrow := h2q3crsRow_mono (wq := c.wq) hm ℓ hℓ (c.g ℓ + q) (by omega) (by rw [hes, hℓs])
    have hgg : c.g (c.g ℓ + q) = c.g ℓ :=
      h2q3crsGst_same hm ℓ hℓ (c.g ℓ + q) (by omega) (by rw [hes, hℓs])
    have hh : c.r (c.g ℓ + q) < (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).length := by
      rw [hlen_rw]; change c.r (c.g ℓ + q) ≤ c.r ℓ at hrow; omega
    refine ⟨hh, ?_⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := h2q3crsBst_props (sq := c.sq) (wq := c.wq) (c.g ℓ + q)
    have hbl := h2q3crsBst_le (sq := c.sq) (wq := c.wq) (c.g ℓ + q)
    have hget : (h2q3crsRw zF m (c.Wb + c.g ℓ) (c.r ℓ + 1)).get ⟨c.r (c.g ℓ + q), hh⟩ =
        zF (h2q3crsBst c.sq c.wq (c.g ℓ + q)) := by
      simp only [h2q3crsRw, List.get_eq_getElem, List.getElem_map, List.getElem_range]
      refine h2q3crs_rwf_val zF m _ _ _ ?_
      have hA : c.Wb + c.g ℓ + c.r (c.g ℓ + q) = c.Wb + c.A (c.g ℓ + q) := by
        simp only [H2q3crsCfg.A]; omega
      rw [hA, hI.2.1 _ heN, hz]
    rw [hget]
    refine ⟨(hq _ _ (by omega) heN).mpr (by simpa using b2), (hmemb _).mpr ⟨_, by omega, by rw [b1, hes], rfl⟩⟩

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
# H2 / Q3, c1' `rows`, B3: the finished scan gives `H2Q3CRowsAt'`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

theorem h2q3crs_final {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng N : ℕ}
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (zF : ℕ → Fin (h2QReqs x hp)) (c : H2q3crsCfg)
    (hz : ∀ i, c.zq i = (zF i).val)
    (hm : ∀ i j, i ≤ j → j < N → c.sq i ≤ c.sq j) (hsn : ∀ i < N, c.sq i < ng)
    (hRW : c.rowT+4*ng ≤ c.Wb) (hWI : c.Wb+N ≤ c.Ib)
    (hcov : ∀ s : Fin ng, ∃ i, i < N ∧ c.sq i = s.val)
    (hq : ∀ i j, i < N → j < N → (D.query (zF i) = D.query (zF j) ↔ c.wq i = c.wq j))
    (hdist : ∀ i j, i < N → j < N → c.sq i = c.sq j → zF i = zF j → i = j)
    (hmemb : ∀ (s : Fin ng) z, s ∈ rl z ↔ ∃ i, i < N ∧ c.sq i = s.val ∧ zF i = z)
    (hLm : ∀ a b d, a ≤ b → b ≤ d → d < N → c.sq a = c.sq d → D.query (zF a) = D.query (zF d) →
      D.query (zF b) = D.query (zF a))
    {m : ℕ → ℤ} {r : Set ℤ} {rec : ℕ} (hI : c.Inv m N) (hT : c.TInv r N) (hrec : c.Ib+2*N ≤ rec) :
    ∃ (rw : Fin ng → List (Fin (h2QReqs x hp))) (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ))
      (wPtr iPtr : Fin ng → ℕ), H2Q3CRowsAt' D rl rw il wPtr iPtr m r c.rowT rec := by
  let ℓ : Fin ng → ℕ := fun s => Nat.findGreatest (fun i => c.sq i = s.val) (N-1)
  have hℓ : ∀ s, ℓ s < N ∧ c.sq (ℓ s) = s.val ∧ ∀ j, j < N → c.sq j = s.val → j ≤ ℓ s := by
    intro s
    obtain ⟨i, hi, his⟩ := hcov s
    refine ⟨?_, Nat.findGreatest_spec (P := fun i => c.sq i = s.val) (m := i) (by omega) his, fun j hj hjs =>
      Nat.le_findGreatest (by omega) hjs⟩
    have := Nat.findGreatest_le (P := fun i => c.sq i = s.val) (N-1)
    show Nat.findGreatest (fun i => c.sq i = s.val) (N-1) < N
    omega
  refine ⟨fun s => h2q3crsRw zF m (c.Wb + c.g (ℓ s)) (c.r (ℓ s) + 1),
    fun s => h2q3crsIl zF c (c.g (ℓ s)) (ℓ s + 1 - c.g (ℓ s)), fun s => c.Wb + c.g (ℓ s),
    fun s => c.Ib + 2*c.g (ℓ s), ?_, ?_, fun s => ?_⟩
  · omega
  · have := h2q3crs_span (r := r) (a := c.rowT) (n := 4*ng) ?_
    · simpa using this
    · intro t ht
      have hs : t/4 < ng := by omega
      obtain ⟨i, hi, his⟩ := hcov ⟨t/4, hs⟩
      have := hT.2.2 i hi (t%4) (by omega)
      rw [his] at this
      rwa [show c.rowT + 4*(t/4) + t%4 = c.rowT + t by omega] at this
  · obtain ⟨h1, h2, h3⟩ := hℓ s
    exact h2q3crs_group D rl zF c hz hm hsn hRW hWI hq hdist hLm hI hT hrec s h1 h2 h3 (hmemb s)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: from the sorted entries `π` of the flat list to the scan's sequences
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {R ng : ℕ}

/-- Entry `k` in sorted order: `(request, group)`. -/
def h2q3crsE (F : List (Fin R × Fin ng)) (π : List ℕ) (zdef : Fin R) (k : ℕ) : Fin R × ℕ :=
  match F[π.getD k 0]? with
  | some p => (p.1, p.2.val)
  | none => (zdef, 0)

theorem h2q3crs_flat_get {rl : Fin R → List (Fin ng)} {a : Fin R} (L : List (Fin R)) {j : ℕ}
    {p : Fin R × Fin ng} (h : (h2q3crFlat rl (a :: L))[j]? = some p) :
    (j < (rl a).length ∧ p.1 = a) ∨ ((rl a).length ≤ j ∧ (h2q3crFlat rl L)[j - (rl a).length]? = some p) := by
  unfold h2q3crFlat at *
  rw [List.flatMap_cons] at h
  by_cases hj : j < (rl a).length
  · left
    rw [List.getElem?_append_left (by simpa using hj)] at h
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨s, -, rfl⟩ := h
    exact ⟨hj, rfl⟩
  · right
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by simpa using by omega)] at h
    simpa using h

theorem h2q3crs_flat_pos {rl : Fin R → List (Fin ng)} : ∀ (L : List (Fin R)) {j1 j2 j3 : ℕ}
    {p1 p2 p3 : Fin R × Fin ng}, j1 ≤ j2 → j2 ≤ j3 →
    (h2q3crFlat rl L)[j1]? = some p1 → (h2q3crFlat rl L)[j2]? = some p2 →
    (h2q3crFlat rl L)[j3]? = some p3 →
    ∃ i1 i2 i3 : ℕ, i1 ≤ i2 ∧ i2 ≤ i3 ∧ L[i1]? = some p1.1 ∧ L[i2]? = some p2.1 ∧
      L[i3]? = some p3.1 := by
  intro L
  induction L with
  | nil => intro j1 j2 j3 p1 p2 p3 _ _ h; simp [h2q3crFlat] at h
  | cons a t ih =>
    intro j1 j2 j3 p1 p2 p3 h12 h23 e1 e2 e3
    rcases h2q3crs_flat_get t e1 with ⟨l1, r1⟩ | ⟨l1, r1⟩ <;>
    rcases h2q3crs_flat_get t e2 with ⟨l2, r2⟩ | ⟨l2, r2⟩ <;>
    rcases h2q3crs_flat_get t e3 with ⟨l3, r3⟩ | ⟨l3, r3⟩
    · exact ⟨0, 0, 0, le_rfl, le_rfl, by simp [r1], by simp [r2], by simp [r3]⟩
    · obtain ⟨i1, i2, i3, -, -, -, -, h3⟩ := ih (j1 := j3 - (rl a).length) (j2 := j3 - (rl a).length)
        (j3 := j3 - (rl a).length) le_rfl le_rfl r3 r3 r3
      exact ⟨0, 0, i3+1, by omega, by omega, by simp [r1], by simp [r2], by simpa using h3⟩
    · omega
    · obtain ⟨i1, i2, i3, h12', h23', -, h2, h3⟩ := ih (j1 := j2 - (rl a).length)
        (j2 := j2 - (rl a).length) (j3 := j3 - (rl a).length) le_rfl (by omega) r2 r2 r3
      exact ⟨0, i2+1, i3+1, by omega, by omega, by simp [r1], by simpa using h2, by simpa using h3⟩
    all_goals first | omega | skip
    · obtain ⟨i1, i2, i3, h12', h23', h1, h2, h3⟩ := ih (j1 := j1 - (rl a).length)
        (j2 := j2 - (rl a).length) (j3 := j3 - (rl a).length) (by omega) (by omega) r1 r2 r3
      exact ⟨i1+1, i2+1, i3+1, by omega, by omega, by simpa using h1, by simpa using h2, by simpa using h3⟩

theorem h2q3crFlat_nodup (rl : Fin R → List (Fin ng)) (L : List (Fin R)) (hL : L.Nodup)
    (hnd : ∀ z, (rl z).Nodup) : (h2q3crFlat rl L).Nodup := by
  unfold h2q3crFlat
  rw [List.nodup_flatMap]
  refine ⟨fun z _ => (hnd z).map (fun a b h => by simpa using h), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hL |> fun h => h)
  intro a b _ _ hab
  show List.Disjoint _ _
  rw [List.disjoint_left]
  intro q hqa hqb
  simp only [List.mem_map] at hqa hqb
  obtain ⟨s, -, rfl⟩ := hqa
  obtain ⟨s', -, h⟩ := hqb
  exact hab (by simpa using (congrArg Prod.fst h).symm)

theorem h2q3crFlat_mem (rl : Fin R → List (Fin ng)) (L : List (Fin R)) (z : Fin R) (s : Fin ng)
    (hz : z ∈ L) : s ∈ rl z ↔ (z, s) ∈ h2q3crFlat rl L := by
  unfold h2q3crFlat
  simp only [List.mem_flatMap, List.mem_map]
  constructor
  · intro h; exact ⟨z, hz, s, h, rfl⟩
  · rintro ⟨z', -, s', hs', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact hs'


theorem h2q3crs_bridge {N : ℕ} {α : Type*} (qry : Fin R → α) (rl : Fin R → List (Fin ng))
    (L : List (Fin R)) (π : List ℕ) (zdef : Fin R) (hNd : L.Nodup) (hCo : ∀ z, z ∈ L)
    (hCt : ∀ (i j k : ℕ) (a c d : Fin R), i ≤ j → j ≤ k → L[i]? = some a → L[j]? = some c →
      L[k]? = some d → qry a = qry d → qry c = qry a)
    (hrouted : ∀ s : Fin ng, ∃ z, s ∈ rl z) (hnd : ∀ z, (rl z).Nodup)
    (hN : N = (h2q3crFlat rl L).length) (hperm : π.Perm (List.range N))
    (hsort : (π.map fun j => (((h2q3crFlat rl L)[j]?.map fun p => p.2.val).getD 0, j)).Pairwise
      (fun a b => a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2))) :
    (∀ i j, i ≤ j → j < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 ≤ (h2q3crsE (h2q3crFlat rl L) π zdef j).2) ∧
    (∀ i, i < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 < ng) ∧
    (∀ s : Fin ng, ∃ i, i < N ∧ (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = s.val) ∧
    (∀ i j, i < N → j < N → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = (h2q3crsE (h2q3crFlat rl L) π zdef j).2 →
      (h2q3crsE (h2q3crFlat rl L) π zdef i).1 = (h2q3crsE (h2q3crFlat rl L) π zdef j).1 → i = j) ∧
    (∀ (s : Fin ng) z, s ∈ rl z ↔ ∃ i, i < N ∧ (h2q3crsE (h2q3crFlat rl L) π zdef i).2 = s.val ∧
      (h2q3crsE (h2q3crFlat rl L) π zdef i).1 = z) ∧
    (∀ a b d, a ≤ b → b ≤ d → d < N → (h2q3crsE (h2q3crFlat rl L) π zdef a).2 = (h2q3crsE (h2q3crFlat rl L) π zdef d).2 →
      qry (h2q3crsE (h2q3crFlat rl L) π zdef a).1 = qry (h2q3crsE (h2q3crFlat rl L) π zdef d).1 →
      qry (h2q3crsE (h2q3crFlat rl L) π zdef b).1 = qry (h2q3crsE (h2q3crFlat rl L) π zdef a).1) := by
  set F := h2q3crFlat rl L with hF
  have hπl : π.length = N := by simpa using hperm.length_eq
  have hπnd : π.Nodup := hperm.nodup_iff.mpr (List.nodup_range)
  have hFnd : F.Nodup := h2q3crFlat_nodup rl L hNd hnd
  have hjq : ∀ k (hk : k < N), π.getD k 0 < N ∧ π.getD k 0 = π[k]'(by omega) := by
    intro k hk
    have h1 : π.getD k 0 = π[k]'(by omega) := by simp [List.getD_eq_getElem?_getD, hk, hπl]
    refine ⟨?_, h1⟩
    rw [h1]
    exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem _))
  have hE : ∀ k, k < N → ∃ p, F[π.getD k 0]? = some p ∧ h2q3crsE F π zdef k = (p.1, p.2.val) := by
    intro k hk
    obtain ⟨h1, -⟩ := hjq k hk
    have : (π.getD k 0) < F.length := by omega
    refine ⟨F[π.getD k 0], List.getElem?_eq_getElem this, ?_⟩
    simp only [h2q3crsE, List.getElem?_eq_getElem this]
  have hS : ∀ i j, i < j → j < N → (h2q3crsE F π zdef i).2 < (h2q3crsE F π zdef j).2 ∨
      ((h2q3crsE F π zdef i).2 = (h2q3crsE F π zdef j).2 ∧ π.getD i 0 ≤ π.getD j 0) := by
    intro i j hij hj
    have := List.pairwise_iff_getElem.mp hsort i j (by simpa [hπl] using (by omega : i < N))
      (by simpa [hπl] using hj) hij
    simp only [List.getElem_map] at this
    obtain ⟨-, e1⟩ := hjq i (by omega)
    obtain ⟨-, e2⟩ := hjq j hj
    obtain ⟨p, hp, hEp⟩ := hE i (by omega)
    obtain ⟨q, hq, hEq⟩ := hE j hj
    have g1 : π[i]'(by omega) = π.getD i 0 := e1.symm
    have g2 : π[j]'(by omega) = π.getD j 0 := e2.symm
    rw [g1, g2, hp, hq] at this
    simp only [Option.map_some, Option.getD_some] at this
    rw [hEp, hEq]
    exact this
  have hm : ∀ i j, i ≤ j → j < N → (h2q3crsE F π zdef i).2 ≤ (h2q3crsE F π zdef j).2 := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · rcases hS i j h hj with h | h
      · exact h.le
      · exact h.1.le
    · exact le_rfl
  have hfind : ∀ (z : Fin R) (s : Fin ng), (z, s) ∈ F → ∃ i, i < N ∧ (h2q3crsE F π zdef i).2 = s.val ∧
      (h2q3crsE F π zdef i).1 = z := by
    intro z s hmem
    obtain ⟨j, hj, hjF⟩ := List.mem_iff_getElem.mp hmem
    have hjN : j < N := by omega
    have : j ∈ π := hperm.mem_iff.mpr (List.mem_range.mpr hjN)
    obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp this
    have hkN : k < N := by omega
    refine ⟨k, hkN, ?_⟩
    obtain ⟨p, hp, hEp⟩ := hE k hkN
    obtain ⟨-, e1⟩ := hjq k hkN
    rw [← e1] at hkj
    rw [hkj, List.getElem?_eq_getElem hj, hjF] at hp
    obtain rfl := Option.some.inj hp
    rw [hEp]
    exact ⟨rfl, rfl⟩
  refine ⟨hm, fun i hi => ?_, fun s => ?_, fun i j hi hj h1 h2 => ?_, fun s z => ?_, fun a b d hab hbd hd hs hq => ?_⟩
  · obtain ⟨p, -, hEp⟩ := hE i hi
    rw [hEp]; exact p.2.isLt
  · obtain ⟨z, hz⟩ := hrouted s
    obtain ⟨i, hi, e2, -⟩ := hfind z s ((h2q3crFlat_mem rl L z s (hCo z)).mp hz)
    exact ⟨i, hi, e2⟩
  · obtain ⟨p, hp, hEp⟩ := hE i hi
    obtain ⟨q, hq, hEq⟩ := hE j hj
    rw [hEp, hEq] at h1 h2
    have hpq : p = q := Prod.ext h2 (Fin.ext h1)
    subst hpq
    have : π.getD i 0 = π.getD j 0 := by
      have a1 := hjq i hi
      have a2 := hjq j hj
      have hlen : π.getD i 0 < F.length := by omega
      have hlen2 : π.getD j 0 < F.length := by omega
      rw [List.getElem?_eq_getElem hlen] at hp
      rw [List.getElem?_eq_getElem hlen2] at hq
      exact (hFnd.getElem_inj_iff).mp (by rw [Option.some.inj hp, Option.some.inj hq])
    have e1 : π[i]'(by omega) = π[j]'(by omega) := by
      rw [← (hjq i hi).2, ← (hjq j hj).2]; exact this
    exact hπnd.getElem_inj_iff.mp e1
  · constructor
    · intro h
      exact hfind z s ((h2q3crFlat_mem rl L z s (hCo z)).mp h)
    · rintro ⟨i, hi, e2, e1⟩
      obtain ⟨p, hp, hEp⟩ := hE i hi
      rw [hEp] at e1 e2
      simp only at e1 e2
      have hmem : (z, s) ∈ F := by
        have : p = (z, s) := Prod.ext e1 (Fin.ext e2)
        rw [← this]
        exact List.mem_of_getElem? hp
      exact (h2q3crFlat_mem rl L z s (hCo z)).mpr hmem
  · have hsb := hm a b hab (by omega)
    have hsb' := hm b d hbd hd
    have hjab : π.getD a 0 ≤ π.getD b 0 := by
      rcases hab.lt_or_eq with h | rfl
      · rcases hS a b h (by omega) with h | h
        · omega
        · exact h.2
      · exact le_rfl
    have hjbd : π.getD b 0 ≤ π.getD d 0 := by
      rcases hbd.lt_or_eq with h | rfl
      · rcases hS b d h hd with h | h
        · omega
        · exact h.2
      · exact le_rfl
    obtain ⟨p1, hp1, hE1⟩ := hE a (by omega)
    obtain ⟨p2, hp2, hE2⟩ := hE b (by omega)
    obtain ⟨p3, hp3, hE3⟩ := hE d hd
    obtain ⟨i1, i2, i3, hi12, hi23, l1, l2, l3⟩ := h2q3crs_flat_pos (rl := rl) L hjab hjbd hp1 hp2 hp3
    rw [hE1, hE3] at hq
    rw [hE1, hE2]
    exact hCt i1 i2 i3 p1.1 p2.1 p3.1 hi12 hi23 l1 l2 l3 hq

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
# H2 / Q3, c1' `rows`, B3: the configuration of the scan and its data
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- The configuration of the scan. -/
def h2q3crsCfgOf {R ng : ℕ} (F : List (Fin R × Fin ng)) (π : List ℕ) (zdef : Fin R) (wid : ℕ → ℤ)
    (fr N : ℕ) : H2q3crsCfg where
  rowT := fr
  Wb := fr+4*ng
  Ib := fr+4*ng+N
  sq := fun k => (h2q3crsE F π zdef k).2
  zq := fun k => (h2q3crsE F π zdef k).1.val
  wq := fun k => wid (h2q3crsE F π zdef k).1.val

/-- Rows facts only mention cells below `rec`, so they transfer along agreement there. -/
theorem h2q3crs_rowsAt_congr {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (D : H2ADict x hp) {ng : ℕ}
    (rl : Fin (h2QReqs x hp) → List (Fin ng)) (rw : Fin ng → List (Fin (h2QReqs x hp)))
    (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ) {m m' : ℕ → ℤ}
    {live : Set ℤ} {rowT rec : ℕ} (h : H2Q3CRowsAt' D rl rw il wPtr iPtr m live rowT rec)
    (hm : ∀ z < rec, m' z = m z) : H2Q3CRowsAt' D rl rw il wPtr iPtr m' live rowT rec := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun s => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, rest⟩ := h3 s
  have hs := s.isLt
  refine ⟨fun i hi => ?_, fun i hi => ?_, a3, a4, fun i hi => ?_, a6, a7, rest⟩
  · rw [hm _ (by simp at hi; omega)]; exact a1 i hi
  · rw [hm _ (by simp at hi; omega)]; exact a2 i hi
  · rw [hm _ (by simp at hi; omega)]; exact a5 i hi

theorem h2q3crs_sl {live : Set ℤ} {a n : ℕ} (hs : oracleLightDenseSpan live (a : ℤ) (n : ℤ)) {i : ℕ}
    (hi : i < n) : ((a+i : ℕ) : ℤ) ∈ live := by
  have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this

set_option maxHeartbeats 4000000 in
theorem h2q3crs_data {R ng : ℕ} (rl : Fin R → List (Fin ng)) (L : List (Fin R))
    (π : List ℕ) (zdef : Fin R) (hperm : π.Perm (List.range (h2q3crFlat rl L).length))
    {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {fr T3 permT widTab : ℕ}
    (hTseg : Seg mem T3 (h2q3crTab (h2q3crFlat rl L))) (hT3 : T3+3*(h2q3crFlat rl L).length ≤ fr)
    (hTspan : oracleLightDenseSpan live (T3 : ℤ) ((3*(h2q3crFlat rl L).length : ℕ) : ℤ))
    (hseg : SegN mem permT π) (hpe : permT+(h2q3crFlat rl L).length ≤ fr)
    (hpspan : oracleLightDenseSpan live (permT : ℤ) ((h2q3crFlat rl L).length : ℕ))
    (hwb : widTab+R ≤ fr) (hwspan : oracleLightDenseSpan live (widTab : ℤ) (R : ℕ))
    (hsw : (lim.space : ℤ) ≤ lim.word) (h4 : 4 ≤ lim.space)
    (hm : ∀ i j, i ≤ j → j < (h2q3crFlat rl L).length →
      (h2q3crsE (h2q3crFlat rl L) π zdef i).2 ≤ (h2q3crsE (h2q3crFlat rl L) π zdef j).2)
    (hsn : ∀ i, i < (h2q3crFlat rl L).length → (h2q3crsE (h2q3crFlat rl L) π zdef i).2 < ng)
    (hroom : fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3 ≤ lim.space) :
    H2q3crsData lim (h2q3crsCfgOf (h2q3crFlat rl L) π zdef (fun z => mem (widTab+z)) fr (h2q3crFlat rl L).length)
      (h2q3crFlat rl L).length ng T3 permT widTab (fun k => π.getD k 0) mem live := by
  set F := h2q3crFlat rl L with hF
  set N := F.length with hN
  have hπl : π.length = N := by simpa using hperm.length_eq
  have hjq : ∀ k (hk : k < N), π.getD k 0 < N ∧ π.getD k 0 = π[k]'(by omega) := by
    intro k hk
    have h1 : π.getD k 0 = π[k]'(by omega) := by simp [List.getD_eq_getElem?_getD, hk, hπl]
    refine ⟨?_, h1⟩
    rw [h1]
    exact List.mem_range.mp (hperm.mem_iff.mp (List.getElem_mem _))
  have hE : ∀ k, k < N → ∃ p, F[π.getD k 0]? = some p ∧ h2q3crsE F π zdef k = (p.1, p.2.val) := by
    intro k hk
    obtain ⟨h1, -⟩ := hjq k hk
    have : (π.getD k 0) < F.length := by omega
    refine ⟨F[π.getD k 0], List.getElem?_eq_getElem this, ?_⟩
    simp only [h2q3crsE, List.getElem?_eq_getElem this]
  refine ⟨hsw, h4, hm, hsn, le_refl _, by simp [h2q3crsCfgOf], by simpa [h2q3crsCfgOf] using hroom,
    fun k hk => ?_, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2⟩ := hjq k hk
    refine ⟨?_, show permT+k < fr by omega, ?_⟩
    · have := hseg k (by simp [hπl]; omega); rw [h2]; simpa using this
    · exact h2q3crs_sl hpspan (by omega)
  · obtain ⟨h1, h2⟩ := hjq k hk
    obtain ⟨p, hp, hEk⟩ := hE k hk
    have hlen := h2q3crTab_length F
    have := (h2q3crTab_get F (π.getD k 0) (by omega)).1
    have hg : F[π.getD k 0] = p := by
      have := List.getElem?_eq_getElem (l := F) (i := π.getD k 0) (by omega)
      rw [hp] at this; exact (Option.some.inj this).symm
    refine ⟨?_, show T3+3*π.getD k 0 < fr by omega, h2q3crs_sl hTspan (by omega)⟩
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp this
    have h0 := hTseg (3*π.getD k 0) hlt
    rw [hv, hg] at h0
    show mem (T3+3*π.getD k 0) = (((h2q3crsE F π zdef k).1.val : ℕ) : ℤ)
    rw [hEk]; exact h0
  · obtain ⟨h1, h2⟩ := hjq k hk
    obtain ⟨p, hp, hEk⟩ := hE k hk
    have hlen := h2q3crTab_length F
    have := (h2q3crTab_get F (π.getD k 0) (by omega)).2.2
    have hg : F[π.getD k 0] = p := by
      have := List.getElem?_eq_getElem (l := F) (i := π.getD k 0) (by omega)
      rw [hp] at this; exact (Option.some.inj this).symm
    refine ⟨?_, show T3+3*π.getD k 0+2 < fr by omega, by have := h2q3crs_sl hTspan (i := 3*π.getD k 0+2) (by omega); rwa [← Nat.add_assoc] at this⟩
    obtain ⟨hlt, hv⟩ := List.getElem?_eq_some_iff.mp this
    have h0 := hTseg (3*π.getD k 0+2) hlt
    rw [hv, hg] at h0
    show mem (T3+3*π.getD k 0+2) = (((h2q3crsE F π zdef k).2 : ℕ) : ℤ)
    rw [hEk]; exact h0
  · obtain ⟨p, hp, hEk⟩ := hE k hk
    have hz := p.1.isLt
    refine ⟨by simp [h2q3crsCfgOf, hEk], by simp [h2q3crsCfgOf, hEk]; omega, ?_⟩
    simpa [h2q3crsCfgOf, hEk] using h2q3crs_sl hwspan (i := p.1.val) hz

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`, B3: the stage `frontierH2Q3CR_scan`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def h2q3crsLib (base : ℕ) : Program := [h2q3crsProg]

def h2q3crsClK (M : H2MMenu) : ℕ := 458*h2q3crFlatC2 M+800
def h2q3crsClG (pars : List ℕ) : ℕ := 458*polyBound 64 32 pars+800

def h2q3crsNeed (pars : List ℕ) : Need :=
  { word := 0, cells := 4+7*polyBound 64 32 pars, depth := 0 }

theorem h2q3crsNeed_poly : PolyNeedN h2q3crsNeed := by
  refine ⟨67, 32, fun pars => ?_⟩
  have e65 : polyBound 65 32 pars = 2*polyBound 64 32 pars := h2Q_polyBound_succ 64 32 pars
  have e66 : polyBound 66 32 pars = 2*polyBound 65 32 pars := h2Q_polyBound_succ 65 32 pars
  have e67 : polyBound 67 32 pars = 2*polyBound 66 32 pars := h2Q_polyBound_succ 66 32 pars
  have hp := h2Q_polyBound_pos 64 32 pars
  have hg := h2Q_polyBound_ge 64 32 pars
  refine ⟨?_, ?_, ?_⟩
  · show 0 ≤ _; omega
  · show 4+7*polyBound 64 32 pars ≤ polyBound 67 32 pars
    omega
  · show 0 ≤ _; omega

theorem h2q3crs_clock (M : H2MMenu) {pars : List ℕ} {N' : ℕ}
    (hcap : N' ≤ polyBound 64 32 pars)
    (hreg : h2Regular M.N pars → N' ≤ h2q3crFlatC2 M*(h2Env pars+1)) :
    h2q3crsTime N' ≤ h2Clock (h2q3crsClK M) M.N h2q3crsClG pars := by
  unfold h2Clock h2q3crsTime
  by_cases hr : h2Regular M.N pars
  · simp only [hr, ↓reduceIte]
    have h2 := hreg hr
    unfold h2q3crsClK
    nlinarith
  · simp only [hr, ↓reduceIte]
    unfold h2q3crsClG
    omega

set_option maxHeartbeats 32000000 in
def h2q3crScanStage (M : H2MMenu) (ps : PlanStage) :
    H2QStage (H2Q3CRC M ps) (H2Q3CRows M ps) where
  lib := h2q3crsLib
  entry := 0
  K := h2q3crsClK M
  N := M.N
  g := h2q3crsClG
  need := h2q3crsNeed
  need_poly := h2q3crsNeed_poly
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, N, T3, permT, D, hc, F, Tp, G, O, gs, slot, valPtr, rl,
      bl, rPtr, aPtr, L, π, hSeg, hSpan, hfro, hrf, hOwn, hNd, hCo, hCt, hrouted, hnd, hNN, hTseg,
      hT3, hTspan, hπ, hπseg, hpe, hpspan, hsort⟩ := hPre
    have hb0 : P[base+0]? = some h2q3crsProg := by
      rw [hInst 0 (by simp [h2q3crsLib])]; simp [h2q3crsLib]
    have hOwn' := hOwn
    obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwn'
    obtain ⟨hNc, hng⟩ := h2q3cr_sizes hTabs L hNd hCo hNN
    have hcells : fr+(4+7*polyBound 64 32 (foldedScratchOracleTask.pars x)) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hpos := h2Q_polyBound_pos 64 32 (foldedScratchOracleTask.pars x)
    have sl : ∀ (a n : ℕ), oracleLightDenseSpan live (a : ℤ) (n : ℤ) → ∀ i < n, ((a+i : ℕ) : ℤ) ∈ live :=
      fun a n hs i hi => h2q3crs_sl hs hi
    have m1 : mem (r+1) = ro := by have := hSeg 1 (by simp); simpa using this
    have m2 : mem (r+2) = N := by have := hSeg 2 (by simp); simpa using this
    have m3 : mem (r+3) = T3 := by have := hSeg 3 (by simp); simpa using this
    have m4 : mem (r+4) = permT := by have := hSeg 4 (by simp); simpa using this
    have m7 : mem (ro+2) = ng := by have := hSo 2 (by simp); simpa using this
    have l1 := sl r 5 hSpan 1 (by norm_num)
    have l2 := sl r 5 hSpan 2 (by norm_num)
    have l3 := sl r 5 hSpan 3 (by norm_num)
    have l4 := sl r 5 hSpan 4 (by norm_num)
    have l7 := sl ro 6 hdo 2 (by norm_num)
    have l8 := sl ro 6 hdo 1 (by norm_num)
    obtain ⟨dsc, widTab, m8, m9, l9, m10, l10, hw, hdsc9, hrd4, hwb, hwspan⟩ := h2q3crs_wid hOwn
    have hh4 : 4 ≤ lim.space := by omega
    subst hNN
    have hroom : fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3 ≤ lim.space := by omega
    obtain ⟨c, hD, hrow, hWb, hIb, hFin⟩ : ∃ c : H2q3crsCfg,
        H2q3crsData lim c (h2q3crFlat rl L).length ng T3 permT widTab (fun k => π.getD k 0) mem live ∧
        c.rowT = fr ∧ c.Wb = fr+4*ng ∧ c.Ib = fr+4*ng+(h2q3crFlat rl L).length ∧
        ∀ r', c.TInv r' (h2q3crFlat rl L).length → ∃ (rw : Fin ng → List (Fin (h2QReqs x hp)))
          (il : Fin ng → List (Fin (h2QReqs x hp) × ℕ)) (wPtr iPtr : Fin ng → ℕ),
          H2Q3CRowsAt' D rl rw il wPtr iPtr (c.mem mem (h2q3crFlat rl L).length) r' fr
            (fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length) := by
      by_cases hN0 : (h2q3crFlat rl L).length = 0
      · have hng0 : ng = 0 := by omega
        subst hng0
        refine ⟨⟨fr, fr+4*0, fr+4*0+(h2q3crFlat rl L).length, fun _ => 0, fun _ => 0, fun _ => 0⟩,
          ⟨hsw, hh4, fun i j _ hj => by omega, fun i hi => by omega, le_refl _, le_refl _, by simpa using hroom,
            fun k hk => by omega, fun k hk => by omega, fun k hk => by omega, fun k hk => by omega⟩,
          rfl, rfl, rfl, fun r' _ => ⟨fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0,
            by omega, fun i h0 h1 => by omega, fun s => s.elim0⟩⟩
      · obtain ⟨p0, hp0⟩ : ∃ p0, (h2q3crFlat rl L)[0]? = some p0 :=
          ⟨_, List.getElem?_eq_getElem (by omega)⟩
        let zdef : Fin (h2QReqs x hp) := p0.1
        obtain ⟨bm, bsn, bcov, bdist, bmemb, bLm⟩ := h2q3crs_bridge D.query rl L π zdef hNd hCo hCt hrouted
          hnd rfl hπ hsort
        have hwb' : widTab+h2QReqs x hp ≤ fr := by omega
        have hD := h2q3crs_data rl L π zdef hπ hTseg hT3 (by simpa using hTspan) hπseg hpe
          (by simpa using hpspan) hwb' (by simpa using hwspan) hsw hh4 bm bsn hroom
        refine ⟨_, hD, rfl, rfl, rfl, fun r' hT => ?_⟩
        refine h2q3crs_final D rl (fun i => (h2q3crsE (h2q3crFlat rl L) π zdef i).1)
          (h2q3crsCfgOf (h2q3crFlat rl L) π zdef (fun z => mem (widTab+z)) fr (h2q3crFlat rl L).length)
          (fun i => rfl) bm bsn le_rfl le_rfl bcov (fun i j hi hj => ?_) bdist bmemb bLm
          (H2q3crsCfg.Inv_mem bm bsn le_rfl le_rfl mem _ le_rfl) hT (le_refl _)
        exact ((hw (h2q3crsE (h2q3crFlat rl L) π zdef i).1 (h2q3crsE (h2q3crFlat rl L) π zdef j).1).2).symm
    have key := h2q3crsProg_iends (P := P) (d := d) (b := b) (rr := r) (fr := fr) (ro := ro) (rd := rd)
      (dsc := dsc) hD hrow hWb hIb m2 m3 m4 m1 m7 m8 m9 m10 l2 l3 l4 l1 l7 l8 l9 l10 (by omega)
      (by omega) (by omega) (by omega)
    obtain ⟨σ', t, live', hex, ht, q0, q1, q2, q3, q4, q5, q6⟩ := key
    have hT : t ≤ h2Clock (h2q3crsClK M) M.N h2q3crsClG (foldedScratchOracleTask.pars x) :=
      ht.trans (h2q3crs_clock M hNc (fun hreg => h2q3cr_inc M hTabs L hNd hCo rfl hInv hreg))
    obtain ⟨rw, il, wPtr, iPtr, hRows⟩ := hFin live' q3
    have hlt : ∀ z < fr, σ'.mem z = mem z := by
      intro z hz
      rw [q1]
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact H2q3crsCfg.mem_lt c (by omega) (by omega) mem _ z (by omega)
    refine ⟨_, hb0, σ', t, live', fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length,
      fr+4*ng+(h2q3crFlat rl L).length+2*(h2q3crFlat rl L).length+3, hT, hex, q0, by omega, by omega,
      (by show _ ≤ fr+(4+7*polyBound 64 32 (foldedScratchOracleTask.pars x)); omega), ?_, q4, hlt, ?_⟩
    · rw [q1]; simp
    refine ⟨ro, fro, rd, frd, ng, grp, rOff, aOff, fr, D, hc, F, Tp, G, O, gs, slot, valPtr, rl, bl,
      rPtr, aPtr, rw, il, wPtr, iPtr, ?_, ?_, by omega, by omega, ?_, ?_⟩
    · intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · rw [q1]; simp
      · rw [q1]; simp
      · rw [q1]; simp
    · intro i h0 hi
      obtain ⟨t', rfl⟩ : ∃ t' : ℕ, i = t' := ⟨i.toNat, by omega⟩
      have : t' < 3 := by exact_mod_cast hi
      interval_cases t'
      · simpa using q4
      · simpa using q5
      · simpa using q6
    · exact H2MOwnedAt'.frame hOwn (fun z hz => hlt z (by omega)) q2
    · refine h2q3crs_rowsAt_congr D rl rw il wPtr iPtr hRows (fun z hz => ?_)
      rw [q1]
      simp only [Function.update_apply]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]

/-- (B3, native M) -/
theorem frontierH2Q3CR_scan_done (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRC M ps) (H2Q3CRows M ps)) := ⟨h2q3crScanStage M ps⟩

end
end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `rows`: sub-skeleton of `frontierH2Q3C_rows`

Word ids (`widTab`) are only equal-iff-equal and unbounded, so rows
cannot be bucketed by id: stage A orders the requests so equal queries are adjacent, then stage B
inverts the route lists in that order (counting pass, then scatter pass with a per-group
`(last id, row count)`), so equal queries are consecutive inside every group list.

| part | stage | size |
|---|---|---|
| `frontierH2Q3CR_order` | `H2MOwned' → H2Q3CRA`: radix sort of requests on the letter codes `qwTab` (see `BKVecSort*`), emits `L` | M |
| `frontierH2Q3CR_invert` | `H2Q3CRA → H2Q3CRows`: count by group, prefix sums, scatter in order of `L` | M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem frontierH2Q3CR_invert_proof (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2Q3CRA M ps) (H2Q3CRows M ps)) := by
  obtain ⟨S1⟩ := frontierH2Q3CR_flat_proof M ps
  obtain ⟨S2⟩ := frontierH2Q3CR_sortInc_proof M ps
  obtain ⟨S3⟩ := frontierH2Q3CR_scan_done M ps
  exact ⟨S1.seq (S2.seq S3)⟩

theorem frontierH2Q3C_rows_of_parts (M : H2MMenu) (ps : PlanStage) :
    Nonempty (H2QStage (H2MOwned' M ps) (H2Q3CRows M ps)) := by
  obtain ⟨A⟩ := frontierH2Q3CR_order_proof M ps
  obtain ⟨B⟩ := frontierH2Q3CR_invert_proof M ps
  exact ⟨A.seq B⟩

theorem frontierH2Q3C_rows_done : stub_pi% @frontierH2Q3C_rows.stmt := frontierH2Q3C_rows_of_parts

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the raw facts of one real row
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- Slot `c` is selected by the representative `z` for the group record `s`. -/
def h2ceaSel (J : H2Q3CJW x hp) (s : Fin J.I.ng) (z : Fin (h2QReqs x hp)) (c : ℕ) : Prop :=
  ∃ β ∈ J.I.D.anchors J.I.hc z, J.I.O.owner z β = J.I.gs s ∧
    (J.I.slot (J.I.gs s) (J.I.O.key (J.I.gs s) β)).val = c

/-- Every route list is shorter than `T.width`. -/
theorem h2cea_rl_le {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr) (z) :
    (J.I.rl z).length < 2^J.T.w := by
  classical
  obtain ⟨-, -, -, -, hI, hPlan, -, -, -, hLay, -, -, -⟩ := hJ
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, -, -, -, -, hgs, hrt, -⟩ := hTabs
  obtain ⟨-, -, hwid, -, hSW, -⟩ := hLay
  obtain ⟨-, -, hsum⟩ := hJobs
  have hz := hrt z
  obtain ⟨-, -, -, -, hnd, hroute⟩ := hz
  have h1 : (J.I.rl z).length ≤ (J.I.O.route z).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card_of_injOn J.I.gs (fun s hs => ?_) (fun a _ b _ h => hinj h)
    exact (hroute _).2 ⟨s, by simpa using hs, rfl⟩
  have h2 : (J.I.O.route z).card ≤ ∑ z', (J.I.O.route z').card :=
    Finset.single_le_sum (f := fun z' => (J.I.O.route z').card) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ z)
  have h3 : (2 : ℕ)^(J.T.w-1) ≤ 2^J.T.w := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have h4 : ((J.T.width : ℕ) : ℤ) < ((2^(J.T.w-1) : ℕ) : ℤ) := by push_cast; linarith
  have h5 : J.T.width < 2^(J.T.w-1) := by exact_mod_cast h4
  have h6 : J.T.width = ∑ z', (J.I.O.route z').card := hwid.trans hsum
  omega

/-- The memory facts of one real row (a representative `z` of the group record `s`). -/
theorem h2cea_real {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    (hfs : fr ≤ lim.space) (s : Fin J.I.ng) (rbR u Ii : ℕ) (hu : rbR+u < (J.I.rw s).length)
    (hkI : J.I.O.keys (J.I.gs s) ≤ Ii) :
    ∀ (mem' : ℕ → ℤ) (L' : Set ℤ), (∀ a < fr, mem' a = mem a) → live ⊆ L' →
      ∃ D : H2cRealData mem' L' lim fr (J.I.wPtr s) rbR u J.I.rOff J.I.aOff J.T.w s.val Ii,
        D.kl ≤ Ii ∧ ∀ q, h2ceaSel J s ((J.I.rw s).get ⟨rbR+u, hu⟩) q ↔ ∃ i < D.kl, D.kv i = q := by
  intro mem' L' hm hL
  have hlenlt := h2cea_rl_le hJ
  have hJ0 := hJ
  obtain ⟨-, -, hfrr, hrj12, hI, hPlan, -, -, -, hLay, -, -, -⟩ := hJ0
  have hjob := h2q3ctb_job_lt J.I hI
  obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI
  obtain ⟨hSo, hdo, hfo, hrfo, hNat, hOF, hInv, hTabs⟩ := hOwned
  obtain ⟨hinj, hg1, hg2, hrO1, hrO2, haO1, haO2, hgs, hrt, hat, hsurj, hsumrl, hsknd, hsumk, hkpos,
    hQ, hval⟩ := hTabs
  obtain ⟨hr1, hr2, hrs⟩ := hRows
  set z := (J.I.rw s).get ⟨rbR+u, hu⟩ with hzdef
  have hc0 : 0 < J.I.D.cols := lt_of_le_of_lt (Nat.zero_le _) (hjob z)
  obtain ⟨-, hwseg, hwb, hwsp, -, -, -, hqnd, -, -, hsurjrl, hlast⟩ := hrs s
  obtain ⟨hs1, hs2, hs3, hs4, hnd, hroute⟩ := hrt z
  obtain ⟨ha1, ha2, ha3, hpw, hsk, hkt⟩ := hat z
  have hsz : s ∈ J.I.rl z := by
    obtain ⟨p, hp', hpi⟩ := hsurjrl (rbR+u) hu
    obtain ⟨h, -, h3⟩ := hlast p hp'
    have : (J.I.rw s).get ⟨p.2, h⟩ = z := by rw [hzdef]; congr 2
    rwa [this] at h3
  obtain ⟨t, ht, hts⟩ := List.getElem_of_mem hsz
  obtain ⟨kp, e1, e2, e3, e4, e5⟩ := hkt ⟨t, ht⟩
  have hgt : (J.I.rl z).get ⟨t, ht⟩ = s := hts
  rw [hgt] at e2 e3 e4 e5
  have hl : ∀ l : List ℕ, (List.map (fun k => k) (do let a ← l; pure (a:ℤ))) =
      l.map (fun k : ℕ => (k:ℤ)) := by
    intro l; induction l <;> simp_all
  rw [hl] at e3
  have hzl : z.val < h2QReqs x hp := z.isLt
  have hfrb : J.I.ro + 6 ≤ J.I.fro := hrfo
  have hbnd : J.I.ro < fr := by omega
  have hL' : ∀ y, ((y : ℕ) : ℤ) ∈ live → ((y : ℕ) : ℤ) ∈ L' := fun y h => hL h
  have hkn : ∀ q, q ∈ J.I.sk z s ↔ h2ceaSel J s z q := fun q => by
    rw [hsk hc0 s q]
    unfold h2ceaSel
    exact exists_congr fun β => and_congr_right fun _ => and_congr_left' ⟨fun h => h.symm, fun h => h.symm⟩
  have hkI' : ∀ q ∈ J.I.sk z s, q < Ii := fun q hq => by
    obtain ⟨β, -, -, hb2⟩ := (hkn q).1 hq
    rw [← hb2]
    exact lt_of_lt_of_le (J.I.slot (J.I.gs s) (J.I.O.key (J.I.gs s) β)).isLt hkI
  have hlenI : (J.I.sk z s).length ≤ Ii := by
    rw [← List.toFinset_card_of_nodup (hsknd z s)]
    calc (J.I.sk z s).toFinset.card ≤ (Finset.range Ii).card :=
          Finset.card_le_card fun q hq => Finset.mem_range.2 (hkI' q (by simpa using hq))
      _ = Ii := Finset.card_range _
  have hlst : ∀ i (hi : i < (J.I.rl z).length), ((J.I.rl z).map fun s => s.val).getD i 0 =
      ((J.I.rl z)[i]).val := fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have hkv : ∀ i (hi : i < (J.I.sk z s).length), (J.I.sk z s).getD i 0 = (J.I.sk z s)[i] :=
    fun i hi => by simp [List.getD_eq_getElem?_getD, hi]
  have hc1 : 2*z.val < 2*h2QReqs x hp := by linarith
  have hc2 : 2*z.val+1 < 2*h2QReqs x hp := by linarith
  have hc3 : 2*t < 2*(J.I.rl z).length := by linarith
  have hc4 : 2*t+1 < 2*(J.I.rl z).length := by linarith
  have hrO2' : oracleLightDenseSpan live J.I.rOff (2*h2QReqs x hp) := by push_cast; exact hrO2
  have haO2' : oracleLightDenseSpan live J.I.aOff (2*h2QReqs x hp) := by push_cast; exact haO2
  have ha3' : oracleLightDenseSpan live (J.I.aPtr z) (2*(J.I.rl z).length) := by push_cast; exact ha3
  have hrrl : (J.I.rl z).length < 2^J.T.w := hlenlt z
  have hnrb : J.I.wPtr s + (rbR+u) < fr := by omega
  have hseg2 : ∀ i (hi : i < (J.I.rl z).length), mem' (J.I.rPtr z+i) = ((J.I.rl z)[i].val : ℤ) := fun i hi => by
    rw [hm _ (by omega)]
    have := hs2 i (by rw [List.length_map]; exact hi)
    rwa [List.getElem_map] at this
  have hmo : ∀ i (hi : i < (J.I.rl z).length), ∀ j (hj : j < (J.I.rl z).length), i < j →
      (J.I.rl z)[i].val < (J.I.rl z)[j].val := fun i hi j hj hij => by
    have := List.pairwise_iff_getElem.1 hpw i j hi hj hij
    exact this
  have hkseg : ∀ q (hq : q < (J.I.sk z s).length), mem' (kp+q) = (((J.I.sk z s)[q] : ℕ) : ℤ) := fun q hq => by
    rw [hm _ (by omega)]
    have := e3 q (by rw [List.length_map]; exact hq)
    rwa [List.getElem_map] at this
  obtain ⟨lstF, hlstF⟩ : ∃ f : ℕ → ℕ, f = fun i => ((J.I.rl z).map fun s => s.val).getD i 0 := ⟨_, rfl⟩
  obtain ⟨kvF, hkvF⟩ : ∃ f : ℕ → ℕ, f = fun q => (J.I.sk z s).getD q 0 := ⟨_, rfl⟩
  refine ⟨⟨z.val, J.I.rPtr z, (J.I.rl z).length, J.I.aPtr z, t, kp, (J.I.sk z s).length, lstF, kvF,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht, ?_, hlenlt z, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hlenI, fun q => ?_⟩
  · rw [hm _ (by omega), Nat.add_assoc]
    have := hwseg (rbR+u) (by rw [List.length_map]; exact hu)
    rw [List.getElem_map] at this
    simpa [hzdef] using this
  · rw [Nat.add_assoc]; exact hL (h2ceb_live hwsp (c := rbR+u) (by omega))
  · omega
  · rw [hm (J.I.rOff+2*z.val) (by omega)]; simpa using hs1 0 (by simp)
  · exact hL (by simpa using h2ceb_live hrO2' (c := 2*z.val) hc1)
  · rw [hm (J.I.rOff+2*z.val+1) (by omega)]; simpa using hs1 1 (by simp)
  · exact hL (by simpa [Nat.add_assoc] using h2ceb_live hrO2' (c := 2*z.val+1) hc2)
  · rw [hm (J.I.aOff+2*z.val) (by omega)]; simpa using ha1 0 (by simp)
  · exact hL (by simpa using h2ceb_live haO2' (c := 2*z.val) hc1)
  · omega
  · omega
  · intro i hi; subst hlstF; beta_reduce; rw [hlst i hi]; exact hseg2 i hi
  · intro i hi; exact hL (h2ceb_live hs4 (c := i) hi)
  · omega
  · intro i hi j hj hij; subst hlstF; beta_reduce; rw [hlst i hi, hlst j hj]; exact hmo i hi j hj hij
  · subst hlstF; beta_reduce; rw [hlst t ht]; exact congrArg Fin.val hts
  · rw [hm (J.I.aPtr z+2*t) (by omega)]; simpa using e1
  · exact hL (by simpa using h2ceb_live ha3' (c := 2*t) hc3)
  · rw [hm (J.I.aPtr z+2*t+1) (by omega)]; simpa using e2
  · exact hL (by simpa [Nat.add_assoc] using h2ceb_live ha3' (c := 2*t+1) hc4)
  · omega
  · intro q hq; subst hkvF; beta_reduce; rw [hkv q hq]; exact hkseg q hq
  · intro q hq; exact hL (h2ceb_live e5 (c := q) hq)
  · omega
  · intro q hq; subst hkvF; beta_reduce; rw [hkv q hq]; exact hkI' _ (List.getElem_mem hq)
  · omega
  · omega
  · omega
  · omega
  · omega
  · subst hkvF
    rw [← hkn q, List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i, hi, by show (J.I.sk z s).getD i 0 = q; rw [hkv i hi]; exact h⟩
    · rintro ⟨i, hi, h⟩
      have h' : (J.I.sk z s).getD i 0 = q := h
      rw [hkv i hi] at h'
      exact ⟨i, hi, h'⟩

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the shape facts of the jobs
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- Every job has `1 < inner`, `1 ≤ rows` and depth `log_inner keys + 1`. -/
theorem h2q3cea_shape {M : H2MMenu} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    {D : H2ADict x hp} {O : H2MOwner D} {T : H2QTiles} {grpOf : Fin T.total → Fin O.groups}
    (h : H2Q3CJobs M O T grpOf) (j : Fin T.total) :
    1 < (T.jobs j).p.inner ∧ 1 ≤ (T.jobs j).p.rows ∧
      (T.jobs j).p.depth = (Nat.log (T.jobs j).p.inner (O.keys (grpOf j))).succ := by
  obtain ⟨a, ha, -, hr, hi, -, -, hd⟩ := h.1 j
  have hlt : h2Q3CEntry M O (grpOf j) < M.tiles.length := (List.getElem?_eq_some_iff.mp ha).1
  have hlen : M.entries.length = M.tiles.length := (List.forall₂_iff_get.mp M.hTiles).1
  obtain ⟨t, ht, ti, tk, tj, tr, trr, -⟩ := h2q3cc_tile M ⟨h2Q3CEntry M O (grpOf j), by omega⟩
  have hat : a = t := Option.some.inj (ha.symm.trans ht)
  subst hat
  have hk := (M.entries.get ⟨h2Q3CEntry M O (grpOf j), by omega⟩).base.hk
  have hin : 1 < (T.jobs j).p.inner := by rw [hi, tk]; exact hk
  refine ⟨hin, ?_, by rw [hd, hi]⟩
  rw [hr]
  by_contra h0
  have h0' : a.rows = 0 := by omega
  rw [h0'] at trr
  have : (0 : ℝ) < ((a.inner : ℕ) : ℝ)^(M.entries.get ⟨h2Q3CEntry M O (grpOf j), by omega⟩).base.a :=
    Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < a.inner)) _
  rw [← trr] at this
  simp at this

/-- The left operand of a job fits the region: `(rows·inner)^depth ≤ hi-lo`. -/
theorem h2q3cea_sz_le {menu : List SelectorArenaMenuAction} {T : H2QTiles} {lim : Limits}
    (h : H2QTilePure menu T lim) {j : ℕ} (hj : j < T.total) :
    ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth ≤ T.hi-T.lo := by
  obtain ⟨-, -, -, -, -, -, -, hprep, -⟩ := h
  have hlw : (T.jobs j).p.leftWidth = (T.jobs j).p.rows*(T.jobs j).p.inner := by
    simp [SelectorTileArena.leftWidth]
  set n := ((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth with hn
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · omega
  · have m1 := hprep j hj (T.jobs j).p.leftInput (Or.inl (Or.inl (Or.inr ⟨le_rfl, by rw [hlw]; omega⟩)))
    have m2 := hprep j hj ((T.jobs j).p.leftInput+n-1)
      (Or.inl (Or.inl (Or.inr ⟨by omega, by rw [hlw]; omega⟩)))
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
# H2 / Q3, c1' `emit`, EA (`A` panels): the facts of every job (`H2cJobOK`)
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

def h2ceaRows (J : H2Q3CJW x hp) (j : ℕ) : ℕ := (J.T.jobs j).p.rows
def h2ceaWp (J : H2Q3CJW x hp) (j : ℕ) : ℕ := if h : j < J.T.total then J.I.wPtr (J.sOf ⟨j, h⟩) else 0
def h2ceaNr (J : H2Q3CJW x hp) (j : ℕ) : ℕ :=
  if h : j < J.T.total then (J.I.rw (J.sOf ⟨j, h⟩)).length else 0

/-- The selected key slots of the panel row `u` of job `j`. -/
def h2ceaSset (J : H2Q3CJW x hp) (j u : ℕ) : Set ℕ :=
  {c | ∃ (h : j < J.T.total) (hu : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u <
      (J.I.rw (J.sOf ⟨j, h⟩)).length),
    h2ceaSel J (J.sOf ⟨j, h⟩) ((J.I.rw (J.sOf ⟨j, h⟩)).get ⟨_, hu⟩) c}

/-- Spec word `14` of job `j`. -/
theorem h2cea_spec_rows {w : ℕ} {J : SelectorTileScheduledJob w} {row act a : ℕ} {μ : ℕ → ℤ}
    (h : Seg μ a (h2QSpecWords J row act)) : μ (a+14) = (J.p.rows : ℤ) := by
  have hl : (h2QSpecWords J row act).length = 20 := by
    simp [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs]
  simpa [h2QSpecWords, SelectorTileScheduledJob.dispatchRowArgs] using h 14 (by omega)

/-- The facts of every job. `Pd` bounds `R`, the group volume and the panel sizes. -/
theorem h2cea_jobok {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr Pd : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    (hfs : fr ≤ lim.space) (hRP : R (foldedScratchOracleTask.pars x) ≤ Pd)
    (hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd) (hPdsp : Pd*Pd+Pd ≤ lim.space) :
    ∀ j < J.T.total, H2cJobOK mem live lim fr J.jp J.spc J.I.rowT J.T.w J.I.rOff J.I.aOff j
      (h2cebSF J j) (J.rb j) (h2cebDep J j) (h2ceaRows J j) (h2cebInn J j) (h2ceaWp J j)
      (h2ceaNr J j) (h2ceaSset J j) := by
  intro j hj
  have hJ0 := hJ
  obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
  obtain ⟨hlt1, hlt2, hltj, hz1, hFold, hs1, hs2, hs3⟩ := hLists
  obtain ⟨hPl1, hPl2, hPl3, hJobsP, -, -⟩ := hPlan
  have hnums := h2q3cjp_nums J.I hI
  obtain ⟨-, hkpos, -, -, hsumrw, -⟩ := hnums
  have hI0 := hI
  obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI0
  obtain ⟨hr1, hr2, hrs⟩ := hRows
  set sj := J.sOf ⟨j, hj⟩ with hsj
  obtain ⟨hshI, hshR, hshD⟩ := h2q3cea_shape hJobsP ⟨j, hj⟩
  have hsF : h2cebSF J j = sj.val := by simp [h2cebSF, hj, hsj]
  have hwF : h2ceaWp J j = J.I.wPtr sj := by simp [h2ceaWp, hj, hsj]
  have hnF : h2ceaNr J j = (J.I.rw sj).length := by simp [h2ceaNr, hj, hsj]
  have hsz := h2q3cea_sz_le hPure hj
  have hRg : J.T.hi-J.T.lo ≤ R (foldedScratchOracleTask.pars x) := by omega
  have hfit := (J.T.jobs j).h
  have hRle : (J.T.jobs j).p.rows^(J.T.jobs j).p.depth ≤ Pd := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.rows hfit.inner)
      (J.T.jobs j).p.depth
    omega
  have hIle : (J.T.jobs j).p.inner^(J.T.jobs j).p.depth ≤ Pd := by
    have := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left (J.T.jobs j).p.inner hfit.rows)
      (J.T.jobs j).p.depth
    omega
  have hPl := hPl3 ⟨j, hj⟩
  have hpm := hPl
  have e1 : mem (J.jp+3*j) = (sj.val : ℤ) := by simpa using hPl 0 (by simp)
  have e2 : mem (J.jp+3*j+1) = (J.rb j : ℤ) := by simpa using hPl 1 (by simp)
  have hspm := h2ceb_spec_mem (hs3 j hj)
  have hspr := h2cea_spec_rows (hs3 j hj)
  have hrow := hrs sj
  have hw0 := hrow.1
  have hnr1 : mem (J.I.rowT+4*sj.val) = (J.I.wPtr sj : ℤ) := by simpa using hw0 0 (by simp)
  have hnr2 : mem (J.I.rowT+4*sj.val+1) = ((J.I.rw sj).length : ℤ) := by simpa using hw0 1 (by simp)
  have hsl := sj.isLt
  have hkeyI : J.I.O.keys (J.I.gs sj) ≤ (J.T.jobs j).p.inner^(J.T.jobs j).p.depth := by
    rw [hshD]
    exact (Nat.lt_pow_succ_log_self hshI _).le
  have hnrle : (J.I.rw sj).length ≤ Pd := by
    have := Finset.single_le_sum (f := fun s => (J.I.rw s).length) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ sj)
    have h2 := hsumrw
    omega
  have hdepI : (J.T.jobs j).p.depth ≤ (J.T.jobs j).p.inner^(J.T.jobs j).p.depth := by
    exact le_of_lt (Nat.lt_pow_self hshI)
  have hjp : J.jp+3*J.T.total ≤ rj := hPl1
  have hrr' : J.I.rowT+4*J.I.ng ≤ J.rr := hr1
  have hsp20 : J.spc+20*J.T.total ≤ rj := hs1
  have hPl2' : oracleLightDenseSpan live J.jp ((3*J.T.total : ℕ) : ℤ) := by push_cast; exact hPl2
  have hs2' : oracleLightDenseSpan live J.spc ((20*J.T.total : ℕ) : ℤ) := by push_cast; exact hs2
  have hr2' : oracleLightDenseSpan live J.I.rowT ((4*J.I.ng : ℕ) : ℤ) := by push_cast; exact hr2
  have hPd0 : Pd ≤ Pd*Pd+Pd := Nat.le_add_left _ _
  refine ⟨by rw [hsF]; exact e1, e2, by simpa [h2cebDep] using hspm.1, hspr,
    by simpa [h2cebInn] using hspm.2.1, by rw [hsF, hwF]; exact hnr1, by rw [hsF, hnF]; exact hnr2,
    by simpa using h2ceb_live hPl2' (c := 3*j) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hPl2' (c := 3*j+1) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+13) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+14) (by omega),
    by simpa [Nat.add_assoc] using h2ceb_live hs2' (c := 20*j+15) (by omega),
    by rw [hsF]; simpa using h2ceb_live hr2' (c := 4*sj.val) (by omega),
    by rw [hsF]; simpa [Nat.add_assoc] using h2ceb_live hr2' (c := 4*sj.val+1) (by omega),
    by omega, by omega, by rw [hsF]; omega, by rw [hsF]; omega,
    by simp only [h2ceaRows, h2cebDep]; exact Nat.one_le_pow _ _ hshR,
    by simp only [h2cebInn, h2cebDep]; exact Nat.one_le_pow _ _ (lt_trans Nat.zero_lt_one hshI),
    by simp only [h2cebDep]; omega, by rw [hnF]; omega,
    by
      simp only [h2ceaRows, h2cebDep]
      rw [hnF]
      have := Nat.mul_le_mul hnrle hRle
      omega,
    fun u q hq => by
      obtain ⟨h, hu, β, hβ, -, hb2⟩ := hq
      rw [← hb2]; exact lt_of_lt_of_le (Fin.isLt _) hkeyI,
    fun u hu hb mem' L' hm hL => ?_⟩
  rw [hsF, hwF]
  have hb' : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw sj).length := by
    rw [← hnF]; exact hb
  obtain ⟨D, hkl, hiff⟩ := h2cea_real hJ hfs sj _ u _ hb' hkeyI mem' L' hm hL
  refine ⟨D, hkl, fun q => ?_⟩
  rw [← hiff q]
  exact ⟨fun ⟨h, hu', hs⟩ => hs, fun hs => ⟨hj, hb', hs⟩⟩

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the postcondition
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2cea_seg3 {μ : ℕ → ℤ} {a : ℕ} {w x y : ℤ} (h1 : μ a = w) (h2 : μ (a+1) = x)
    (h3 : μ (a+2) = y) : Seg μ a [w, x, y] := by
  intro i hi
  simp only [List.length_cons, List.length_nil] at hi
  interval_cases i <;> simpa

section

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

open Classical in
/-- The panel value is the job's `A` entry. -/
theorem h2cea_val_eq {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {rj fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live rj fr)
    {j : ℕ} (hj : j < J.T.total) (u : ℕ) (c : ℕ) :
    (if J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < h2ceaNr J j ∧ c ∈ h2ceaSset J j u
      then (1 : ℤ) else 0) =
    if h : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw (J.sOf ⟨j, hj⟩)).length then
      if c < J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩),
          J.I.O.owner ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩) β = J.I.gs (J.sOf ⟨j, hj⟩) ∧
          ((J.I.slot (J.I.gs (J.sOf ⟨j, hj⟩))) (J.I.O.key (J.I.gs (J.sOf ⟨j, hj⟩)) β)).val = c
      then 1 else 0
    else 0 := by
  classical
  have hnF : h2ceaNr J j = (J.I.rw (J.sOf ⟨j, hj⟩)).length := by simp [h2ceaNr, hj]
  rw [hnF]
  by_cases h : J.rb j*(J.T.jobs j).p.rows^(J.T.jobs j).p.depth+u < (J.I.rw (J.sOf ⟨j, hj⟩)).length
  · rw [dif_pos h]
    have hiff : c ∈ h2ceaSset J j u ↔ (c < J.I.O.keys (J.I.gs (J.sOf ⟨j, hj⟩)) ∧
        ∃ β ∈ J.I.D.anchors J.I.hc ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩),
          J.I.O.owner ((J.I.rw (J.sOf ⟨j, hj⟩)).get ⟨_, h⟩) β = J.I.gs (J.sOf ⟨j, hj⟩) ∧
          ((J.I.slot (J.I.gs (J.sOf ⟨j, hj⟩))) (J.I.O.key (J.I.gs (J.sOf ⟨j, hj⟩)) β)).val = c) := by
      constructor
      · rintro ⟨h1, h2, β, hβ, ho, hs⟩
        exact ⟨by rw [← hs]; exact Fin.isLt _, β, hβ, ho, hs⟩
      · rintro ⟨-, β, hβ, ho, hs⟩
        exact ⟨hj, h, β, hβ, ho, hs⟩
    by_cases h2 : c ∈ h2ceaSset J j u
    · rw [if_pos ⟨h, h2⟩, if_pos (hiff.1 h2)]
    · rw [if_neg (fun h' => h2 h'.2), if_neg (fun h' => h2 (hiff.2 h'))]
  · rw [dif_neg h, if_neg (fun h' => h h'.1)]

/-- The program's output is the `H2Q3CEA` postcondition. -/
theorem h2cea_post {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
    {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ} {r fr : ℕ}
    {J : H2Q3CJW x hp} (hJ : J.At W R gC M ps lim hn source plan b hb mem live r fr)
    {out : State} {live' : Set ℤ}
    (hout : H2ceaOut mem live fr J.T.total r J.T.w J.rb (h2cebDep J) (h2ceaRows J) (h2cebInn J)
      (h2ceaNr J) (h2ceaSset J) out live') :
    H2Q3CEA W R gC M ps lim x hp hn source plan b hb out.mem live'
      (h2ceaPp (fr+J.T.total+J.T.w) (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i))
        J.T.total)
      (h2ceaPp (fr+J.T.total+J.T.w) (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i))
        J.T.total+3) := by
  obtain ⟨o0, otab, ofill, oa, ob, oc, ofr, ol1, ol2, ol3, osub⟩ := hout
  set sz : ℕ → ℕ := fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) with hsz
  set pp := h2ceaPp (fr+J.T.total+J.T.w) sz J.T.total with hpp
  have hJ0 := hJ
  obtain ⟨-, -, hfrr, hrj12, hI, hPlan, hComp, -⟩ := hJ0
  have hJ' := h2q3ce_at_frame hJ ofr osub
  have hge : fr+J.T.total+J.T.w ≤ pp := by
    rw [hpp]; unfold h2ceaPp; omega
  refine ⟨J, r, fr, fr, h2ceaPp (fr+J.T.total+J.T.w) sz, h2cea_seg3 oa ob oc, ?_, by omega, by omega,
    hJ', by omega, ?_, fun j hj => ?_⟩
  · exact h2q3ceh_span (L := live') (a := pp) (n := 3) fun c hc => ol3 c hc
  · exact h2q3ceh_span (L := live') (a := fr) (n := J.T.total) fun c hc => ol1 c hc
  · have hle := h2cea_pp_le (fr+J.T.total+J.T.w) sz (show j+1 ≤ J.T.total from hj)
    have hsz' : ((J.T.jobs j).p.rows*(J.T.jobs j).p.inner)^(J.T.jobs j).p.depth = sz j := mul_pow _ _ _
    refine ⟨otab j hj, by rw [hsz']; omega, ?_, fun u c => ?_⟩
    · have := h2q3ceh_span (L := live') (a := h2ceaPp (fr+J.T.total+J.T.w) sz j)
        (n := ((J.T.jobs j).p.rows*(J.T.jobs j).p.inner)^(J.T.jobs j).p.depth)
        fun c hc => ol2 j hj c (by have := hsz'; simp only [hsz] at this; omega)
      push_cast at this
      exact this
    · have hu := (finFunctionFinEquiv u).isLt
      have hc := (finFunctionFinEquiv c).isLt
      have hf := ofill j hj _ hu _ hc
      obtain ⟨-, -, -, -, hA, -⟩ := hComp.1 ⟨j, hj⟩
      rw [hA u c]
      unfold h2QDenseIndex
      rw [← Nat.add_assoc]
      exact hf.trans (h2cea_val_eq hJ hj _ _)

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
# H2 / Q3, c1' `emit`, EA (`A` panels): the clock
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2cea_sum_expand (tot w : ℕ) (dep R I : ℕ → ℕ) :
    ∑ j ∈ Finset.range tot, (30*dep j+20*(R j*I j)+R j*(120*w+40*I j+320)+620) =
      30*∑ j ∈ Finset.range tot, dep j+60*∑ j ∈ Finset.range tot, (R j*I j)+
        (120*w+320)*∑ j ∈ Finset.range tot, R j+620*tot := by
  induction tot with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp only [Finset.sum_range_succ]; ring

/-- The depths and the `A` panel sizes are below the clocks of `d` and `c2`. -/
theorem h2cea_sums (T : H2QTiles) :
    (∑ j ∈ Finset.range T.total, (T.jobs j).p.depth) ≤ h2QTileTime T ∧
    (∑ j ∈ Finset.range T.total, ((T.jobs j).p.rows^(T.jobs j).p.depth*
      (T.jobs j).p.inner^(T.jobs j).p.depth)) ≤ h2QDenseTime T := by
  refine ⟨(h2ceb_sums T).1, ?_⟩
  unfold h2QDenseTime
  have h : ∑ j ∈ Finset.range T.total, ((T.jobs j).p.rows^(T.jobs j).p.depth*
      (T.jobs j).p.inner^(T.jobs j).p.depth) ≤
      ∑ j ∈ Finset.range T.total, (((T.jobs j).p.rows*(T.jobs j).p.inner)^(T.jobs j).p.depth+
        ((T.jobs j).p.inner*(T.jobs j).p.cols)^(T.jobs j).p.depth+2*(T.jobs j).b.count+20) :=
    Finset.sum_le_sum fun j _ => by rw [← mul_pow]; omega
  exact le_trans h (Nat.le_add_left _ _)

/-- `w` is below the envelope (regular), by `w ≤ W·(log₂ n+2)` and `n² ≤ env`. -/
theorem h2cea_w_le_env {W : ℕ} {x : OracleInst} [NeZero x.p] (hn : 0 < x.n) {w : ℕ}
    (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    w ≤ 3*W*h2Env (foldedScratchOracleTask.pars x) := by
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  have h1 := h2EnvU_le (foldedScratchOracleTask.pars x)
  have h2 : h2EnvU (foldedScratchOracleTask.pars x) ≥ x.n := by
    unfold h2EnvU; rw [hN]
    calc x.n ≤ x.n^2 := by nlinarith
      _ ≤ x.n^2*(Nat.log 2 (parU (foldedScratchOracleTask.pars x)+1)+1) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : Nat.log 2 x.n ≤ x.n := Nat.log_le_self _ _
  unfold h2WMax at hw
  rw [hN] at hw
  calc w ≤ W*(Nat.log 2 x.n+2) := hw
    _ ≤ W*(3*x.n) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ W*(3*h2Env (foldedScratchOracleTask.pars x)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3*W*h2Env (foldedScratchOracleTask.pars x) := by ring

set_option maxRecDepth 20000 in
/-- The clock of the `A` panels. -/
theorem h2cea_clock {W : ℕ} {R gC : List ℕ → ℕ} {M : H2MMenu} {ps : PlanStage} {lim : Limits}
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
      T.width ≤ KB*(h2Env (foldedScratchOracleTask.pars x)+1) ∧
      (T.w+1)*(∑ j ∈ Finset.range T.total, (T.jobs j).p.rows^(T.jobs j).p.depth) ≤
        KB*(h2Env (foldedScratchOracleTask.pars x)+1))
    (h : J.At W R gC M ps lim hn source plan b hb mem live r fr) {t : ℕ}
    (ht : t ≤ ∑ j ∈ Finset.range J.T.total, (30*h2cebDep J j+
      20*((h2ceaRows J j^h2cebDep J j)*(h2cebInn J j^h2cebDep J j))+
      (h2ceaRows J j^h2cebDep J j)*(120*J.T.w+40*(h2cebInn J j^h2cebDep J j)+320)+620)+40*J.T.w+400) :
    t ≤ h2Clock (500*KB+120*W+400) M.N
      (fun pars => 710*gC pars+320*gC pars*(R pars+1)*(h2WMax W pars+1)+40*h2WMax W pars+400)
      (foldedScratchOracleTask.pars x) := by
  rw [h2cea_sum_expand] at ht
  have hdg := h2q3ceh_dense_ge J.T
  obtain ⟨hs1, hs2⟩ := h2cea_sums J.T
  have hs1' : (∑ j ∈ Finset.range J.T.total, h2cebDep J j) ≤ h2QTileTime J.T := hs1
  have hs2' : (∑ j ∈ Finset.range J.T.total, (h2ceaRows J j^h2cebDep J j)*(h2cebInn J j^h2cebDep J j)) ≤
      h2QDenseTime J.T := hs2
  have hSR : (∑ j ∈ Finset.range J.T.total, (h2ceaRows J j^h2cebDep J j)) =
      ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth := rfl
  have h' := h
  obtain ⟨-, -, -, -, hI, hPlan, -, -, hPure, hLay, hCells, hRegion, hOff⟩ := h'
  obtain ⟨-, -, -, -, hOwned, -⟩ := hI
  obtain ⟨-, -, -, -, -, -, hInv, -⟩ := hOwned
  obtain ⟨-, -, -, hJobs, -⟩ := hPlan
  have hwle : J.T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) := hLay.2.1
  unfold h2Clock
  by_cases hr : h2Regular M.N (foldedScratchOracleTask.pars x)
  · simp only [hr, ↓reduceIte]
    obtain ⟨-, c2, c3, -, c5⟩ := hCost x hp J.I.D J.I.O J.T (fun j => J.I.gs (J.sOf j)) hr hInv hJobs hLay
    have hww := h2cea_w_le_env (W := W) hn hwle
    rw [hSR] at ht
    clear hCost hOff hInv hJobs hLay hCells hRegion hwle hSR
    generalize ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth = SR at ht c5
    generalize h2Env (foldedScratchOracleTask.pars x) = En at c2 c3 c5 hww ⊢
    have hx : (500*KB+120*W+400)*(En+1) = 500*(KB*(En+1))+120*(W*En)+120*W+400*(En+1) := by ring
    have h6 : (120*J.T.w+320)*SR ≤ 320*((J.T.w+1)*SR) := by nlinarith [Nat.zero_le (J.T.w*SR)]
    have h7 : 3*W*En = 3*(W*En) := by ring
    rw [hx]
    omega
  · simp only [hr, ↓reduceIte]
    have h7 := hOff hr
    have hRj : ∀ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth ≤
        R (foldedScratchOracleTask.pars x) := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      have hfit := (J.T.jobs j).h
      have h1 := Nat.pow_le_pow_left (Nat.le_mul_of_pos_right (J.T.jobs j).p.rows hfit.inner)
        (J.T.jobs j).p.depth
      have h2 := h2q3cea_sz_le hPure hj'
      omega
    have hSR2 : (∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth) ≤
        J.T.total*R (foldedScratchOracleTask.pars x) := by
      calc _ ≤ ∑ j ∈ Finset.range J.T.total, R (foldedScratchOracleTask.pars x) :=
            Finset.sum_le_sum hRj
        _ = _ := by simp
    rw [hSR] at ht
    clear hCost hOff hInv hJobs hLay hCells hRegion hSR hPure
    generalize ∑ j ∈ Finset.range J.T.total, (J.T.jobs j).p.rows^(J.T.jobs j).p.depth = SR at ht hSR2
    generalize ∑ j ∈ Finset.range J.T.total, selectorBatchDispatchCharge (J.T.jobs j).b.count (J.T.jobs j).fuel = Q at h7
    generalize gC (foldedScratchOracleTask.pars x) = G at h7 ⊢
    generalize R (foldedScratchOracleTask.pars x) = Rp at hSR2 ⊢
    generalize h2WMax W (foldedScratchOracleTask.pars x) = Wm at hwle ⊢
    have hT : J.T.total ≤ G := by omega
    have hA : 120*J.T.w+320 ≤ 320*(Wm+1) := by omega
    have hB : SR ≤ G*Rp := le_trans hSR2 (Nat.mul_le_mul_right _ hT)
    have hC := Nat.mul_le_mul hA hB
    have hD : 320*(Wm+1)*(G*Rp)+320*(Wm+1)*G = 320*G*(Rp+1)*(Wm+1) := by ring
    generalize (120*J.T.w+320)*SR = Y at ht hC
    generalize 320*(Wm+1)*(G*Rp) = Z at hC hD
    generalize 320*(Wm+1)*G = Z' at hD
    generalize 320*G*(Rp+1)*(Wm+1) = Z'' at hD ⊢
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
# H2 / Q3, c1' `emit`, EA (`A` panels): the size bounds
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `w ≤ W·(log₂ n+2)` is polynomial. -/
theorem h2cea_w_le_pb {W : ℕ} {x : OracleInst} [NeZero x.p] {w : ℕ}
    (hw : w ≤ h2WMax W (foldedScratchOracleTask.pars x)) :
    w ≤ polyBound (W+2) 1 (foldedScratchOracleTask.pars x) := by
  have hN : parN (foldedScratchOracleTask.pars x) = x.n := rfl
  obtain ⟨u, hu⟩ : ∃ u, foldedScratchOracleTask.pars x = [x.n, u, x.s, x.p] := ⟨_, rfl⟩
  unfold h2WMax at hw
  rw [hN] at hw
  rw [hu]
  unfold polyBound
  simp only [List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, pow_one]
  have h3 : Nat.log 2 x.n ≤ x.n := Nat.log_le_self _ _
  have hW : W ≤ 2^W := Nat.lt_two_pow_self.le
  have hpr : x.n+1 ≤ (x.n+1)*((u+1)*((x.s+1)*((x.p+1)*1))) := by
    apply Nat.le_mul_of_pos_right; positivity
  calc w ≤ W*(Nat.log 2 x.n+2) := hw
    _ ≤ 2^W*(2*(x.n+1)) := Nat.mul_le_mul hW (by omega)
    _ ≤ 2^(W+2)*((x.n+1)*((u+1)*((x.s+1)*((x.p+1)*1)))) := by
        rw [pow_add]
        have := Nat.mul_le_mul_left (2^W*4) hpr
        nlinarith [Nat.zero_le (2^W*x.n)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `emit`, EA (`A` panels): the stage `frontierH2Q3CE_apanels`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2ceaKB (M : H2MMenu) (W : ℕ) : ℕ := Classical.choose (h2Q3C_cost5 M W)

def h2ceaNeed (s k : ℕ) (pars : List ℕ) : Need :=
  { word := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars,
    cells := polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+
      3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10,
    depth := 0 }

theorem h2ceaNeed_poly (s k : ℕ) : PolyNeedN (h2ceaNeed s k) := by
  refine ⟨2+((s+h2Q3VolK)+(s+h2Q3VolK)), (k+h2Q3VolK)+(k+h2Q3VolK), fun pars => ?_⟩
  have hge := h2Q_polyBound_ge (s+h2Q3VolK) (k+h2Q3VolK) pars
  have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
  have hm : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars =
      polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_mul _ _ _ _ _
  have hc : 2^2 * polyBound ((s+h2Q3VolK)+(s+h2Q3VolK)) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars =
      polyBound (2+((s+h2Q3VolK)+(s+h2Q3VolK))) ((k+h2Q3VolK)+(k+h2Q3VolK)) pars := h2q3cjp_pb_const _ _ _ _
  have hP : 65 ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars := by omega
  have h4 : polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars :=
    Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, ?_, ?_⟩
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars ≤ _
    rw [← hc]; omega
  · show polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+
      3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ _
    rw [← hc]
    have : 3*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars+10 ≤ 3*(polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars*polyBound (s+h2Q3VolK) (k+h2Q3VolK) pars) := by
      nlinarith
    omega
  · show 0 ≤ _; omega

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
def h2ceaStage (W : ℕ) (R gC : List ℕ → ℕ) (M : H2MMenu) (ps : PlanStage) (s k : ℕ)
    (hR : ∀ pars, R pars ≤ polyBound s k pars) :
    H2QStage (H2Q3CJobsP W R gC M ps) (H2Q3CEA W R gC M ps) where
  lib := fun _ => [h2q3ceaProg]
  entry := 0
  K := 500*h2ceaKB M W+120*W+400
  N := M.N
  g := fun pars => 710*gC pars+320*gC pars*(R pars+1)*(h2WMax W pars+1)+40*h2WMax W pars+400
  need := h2ceaNeed (s+W) k
  need_poly := h2ceaNeed_poly (s+W) k
  spec base P hInst lim d x _ hp hn source plan b hb mem live r fr hPre hNeed := by
    obtain ⟨J, hJ⟩ := H2Q3CJobsP.toW hPre
    have hb0 : P[base+0]? = some h2q3ceaProg := by
      rw [hInst 0 (by simp)]; simp
    have hcells : fr+(polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)*
        polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+
        3*polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x)+10) ≤ lim.space := hNeed.cells
    have hsw : (lim.space : ℤ) ≤ lim.word := hNeed.space
    have hV : 64 ≤ h2Q3VolK := by unfold h2Q3VolK h2Q3ValK; norm_num
    generalize hPd : polyBound (s+W+h2Q3VolK) (k+h2Q3VolK) (foldedScratchOracleTask.pars x) = Pd at hcells
    have hRP : R (foldedScratchOracleTask.pars x) ≤ Pd :=
      le_trans (hR _) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    have hDN : polyBound h2Q3VolK h2Q3VolK (foldedScratchOracleTask.pars x) ≤ Pd :=
      hPd ▸ polyBound_mono (by omega) (by omega) _
    have hP65 : 64 < Pd := by
      rw [← hPd]; exact lt_of_le_of_lt (by omega) (h2Q_polyBound_ge (s+W+h2Q3VolK) (k+h2Q3VolK) _)
    have hJ0 := hJ
    obtain ⟨hSegJ, hSpanJ, hfrr, hrj12, hI, hPlan, hComp, hLists, hPure, hLay, hCells, hRegion, -⟩ := hJ0
    have hwle : J.T.w ≤ h2WMax W (foldedScratchOracleTask.pars x) := hLay.2.1
    have hw12 : 12 ≤ J.T.w := hLay.1
    have hwPd : J.T.w ≤ Pd :=
      le_trans (h2cea_w_le_pb hwle) (hPd ▸ polyBound_mono (by omega) (by omega) _)
    obtain ⟨hTot, -⟩ := h2q3ceh_sizes hJ
    have hPP : Pd ≤ Pd*Pd := Nat.le_mul_of_pos_left _ (by omega)
    have hRtot : J.T.total ≤ Pd := by omega
    have hRhl : J.T.hi-J.T.lo ≤ Pd := by omega
    have hSsz : ∑ i ∈ Finset.range J.T.total, (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) ≤
        Pd*Pd := by
      have h1 : ∑ i ∈ Finset.range J.T.total, (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i) ≤
          J.T.total*(J.T.hi-J.T.lo) := by
        refine h2ceb_sum_le J.T (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) _
          fun j hj => ?_
        have := h2q3cea_sz_le hPure hj
        rw [mul_pow] at this
        exact this
      exact le_trans h1 (Nat.mul_le_mul hRtot hRhl)
    have hrd := h2q3cjp_reads J.I hI
    obtain ⟨⟨rr1, rl1, rr2, rl2, rr3⟩, -⟩ := hrd
    have hI0 := hI
    obtain ⟨hS, hd, hfro, hrr, hOwned, hRows⟩ := hI0
    obtain ⟨hSo, hdo, hfo, hrfo, -⟩ := hOwned
    have hSeg : ∀ i (hi : i < 12), mem (r+i) = ([(fr : ℤ), (J.rr : ℤ), (J.jp : ℤ), (J.lt : ℤ),
        (J.zt : ℤ), (J.spc : ℤ), (J.T.w : ℤ), (J.T.total : ℤ), (J.T.base : ℤ), (J.T.hi : ℤ),
        (J.T.stage : ℤ), (J.T.width : ℤ)] : List ℤ)[i]'(by simpa using hi) := fun i hi =>
      hSegJ i (by simpa using hi)
    have j1 : mem (r+1) = J.rr := by simpa using hSeg 1 (by norm_num)
    have j2 : mem (r+2) = J.jp := by simpa using hSeg 2 (by norm_num)
    have j5 : mem (r+5) = J.spc := by simpa using hSeg 5 (by norm_num)
    have j6 : mem (r+6) = J.T.w := by simpa using hSeg 6 (by norm_num)
    have j7 : mem (r+7) = J.T.total := by simpa using hSeg 7 (by norm_num)
    have o4 : mem (J.I.ro+4) = J.I.rOff := by simpa using hSo 4 (by simp)
    have o5 : mem (J.I.ro+5) = J.I.aOff := by simpa using hSo 5 (by simp)
    have z : ∀ i, i < 12 → ((r+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hSpanJ hi
    have zo : ∀ i, i < 6 → ((J.I.ro+i : ℕ) : ℤ) ∈ live := fun i hi => h2q3ceh_live hdo hi
    have hok := h2cea_jobok hJ (by omega) hRP hDN (by omega)
    have hword : ((2^(J.T.w+1) : ℕ) : ℤ) ≤ lim.word := by
      have h4 := hPure.2.2.2.2.1
      have : (2^(J.T.w+1) : ℕ) = 2*2^J.T.w := by ring
      rw [this]
      push_cast at h4 ⊢
      nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) J.T.w]
    have hge : fr+J.T.total+J.T.w ≤ h2ceaPp (fr+J.T.total+J.T.w)
        (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) J.T.total := by
      unfold h2ceaPp; beta_reduce; omega
    have hle : h2ceaPp (fr+J.T.total+J.T.w)
        (fun i => (h2ceaRows J i^h2cebDep J i)*(h2cebInn J i^h2cebDep J i)) J.T.total ≤
        fr+J.T.total+J.T.w+Pd*Pd := by
      unfold h2ceaPp; beta_reduce; omega
    have key := h2q3cea_run_iends (P := P) (d := d) (σ := ⟨frame [(b : ℤ), (r : ℤ), (fr : ℤ)], mem⟩)
      (L := live) (r := r) (fr := fr) (rr := J.rr) (jp := J.jp) (spc := J.spc) (total := J.T.total)
      (w := J.T.w) (ro := J.I.ro) (rowT := J.I.rowT) (rOff := J.I.rOff) (aOff := J.I.aOff)
      (sv := h2cebSF J) (rbv := J.rb) (depv := h2cebDep J) (rowsv := h2ceaRows J)
      (innerv := h2cebInn J) (wptrv := h2ceaWp J) (nrv := h2ceaNr J) (Sset := h2ceaSset J)
      hsw (by nlinarith) (by simp [frame]) (by simp [frame]) j1 j2 j5 j7 j6 rr1 rr2 o4 o5
      (z 1 (by norm_num)) (z 2 (by norm_num)) (z 5 (by norm_num)) (z 7 (by norm_num))
      (z 6 (by norm_num)) rl1 rl2 (zo 4 (by norm_num)) (zo 5 (by norm_num))
      (by omega) (by omega) (by omega) hword (by omega) (fun j hj => hok j hj) (by unfold h2ceaPp at hle; beta_reduce at hle; omega) (by omega)
    obtain ⟨σ', t, L', hex, ht, hout⟩ := key
    have hT := h2cea_clock (Classical.choose_spec (h2Q3C_cost5 M W)) hJ ht
    have hPost := h2cea_post hJ hout
    obtain ⟨o0, otab, ofill, oa, ob, oc, ofr, ol1, ol2, ol3, osub⟩ := hout
    refine ⟨_, hb0, σ', t, L', _, _, hT, hex, o0, by omega, by omega,
      by simp only [h2ceaNeed]; rw [hPd]; omega, oa, by simpa using ol3 0 (by norm_num),
      fun z hz => ofr z hz, hPost⟩

/-- (EA, native M–L) The `A` panels, proved. -/
theorem frontierH2Q3CE_apanels_done : stub_pi% @frontierH2Q3CE_apanels.stmt := fun W R gC M ps hR => by
  obtain ⟨s, k, hR⟩ := hR
  exact ⟨h2ceaStage W R gC M ps s k hR⟩


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, c1' `csr`, from the closed parts
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- (composition, closed but for the A panels) c1'. -/
theorem frontierH2Q3_csr_of_apanels (hA : stub_pi% @frontierH2Q3CE_apanels.stmt) :
    stub_pi% @frontierH2Q3_csr.stmt := fun ps M => by
  obtain ⟨W,s,k,R,hR,gC,⟨S₂⟩⟩ := frontierH2Q3C_jobs_final M ps
  obtain ⟨KB,hCost⟩ := h2Q3C_cost_done M W
  obtain ⟨S₁⟩ := frontierH2Q3C_rows_done M ps
  obtain ⟨S₃⟩ := frontierH2Q3C_emit_of_apanels hA W R gC M ps ⟨s,k,hR⟩
  exact ⟨h2Q3CBudget M KB W s k R gC hR,rfl,⟨(S₁.seq (S₂.seq S₃)).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h2Q3C_densed hCost h⟩⟩

/-- c1', with the A panels closed. -/
theorem frontierH2Q3_csr_done : stub_pi% @frontierH2Q3_csr.stmt :=
  frontierH2Q3_csr_of_apanels frontierH2Q3CE_apanels_done

end

end Frontier
end APSPResearch



end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a, `fill`: the counting loop `cnt(rp, L, sp, tg)` (shared by `fCrop`)

`cnt` returns `Σ_{i<L} [mem[sp+i] = tg] · mem[rp+i]`, read only. Registers `0 rp, 1 L, 2 sp, 3 tg,
4 i, 5 acc, 6 bit, 7 dig`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fCntBody : List Sm :=
  [.ld 6 (v 0 +' v 4), .ld 7 (v 2 +' v 4), .cset (.eq (v 7) (v 3)) 5 (v 5 +' v 6)]

def h2q3k1fCnt : Stmt :=
  smStmt [.set 5 (k 0)] ;; (Stmt.for 4 (v 1) (smStmt h2q3k1fCntBody) ;; smStmt [.set 0 (v 5)])

/-- The count over the first `j` positions. -/
def h2q3k1fCntSum (μ : ℕ → ℤ) (rp sp tg j : ℕ) : ℕ :=
  ∑ i ∈ Finset.range j, if (μ (sp+i)).toNat = tg then (μ (rp+i)).toNat else 0

theorem h2q3k1fCntSum_le (μ : ℕ → ℤ) (rp sp tg j : ℕ) (h : ∀ i < j, (μ (rp+i)).toNat ≤ 1) :
    h2q3k1fCntSum μ rp sp tg j ≤ j := by
  unfold h2q3k1fCntSum
  calc _ ≤ ∑ i ∈ Finset.range j, 1 := Finset.sum_le_sum fun i hi => by
        have := h i (Finset.mem_range.1 hi); split_ifs <;> omega
    _ = j := by simp

section

variable {lim : Limits} {P : Program} {d : ℕ} (E : SmEnv)

theorem h2q3k1fCnt_iter (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0) :
    ∀ j ≤ L, (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 0 = rp ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 1 = L ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 2 = sp ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 3 = tg ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 4 = j ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).ρ 5 =
        h2q3k1fCntSum μ rp sp tg j ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).μ = μ ∧
      (smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCntSum]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    by_cases hc : (μ (sp+j)).toNat = tg
    · simp [smRun, h2q3k1fCntBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]
    · simp [smRun, h2q3k1fCntBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
        hm, hr', Cn.b, h2q3k1fCntSum, Finset.sum_range_succ, hc]

theorem h2q3k1fCnt_cost (s0 : SlSt) (n : ℕ) :
    m3cost E [.set 5 (k 0)] h2q3k1fCntBody [.set 0 (v 5)] 4 (v 1) n s0 = 26*n+10 := by
  unfold m3cost
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCntBody, Finset.sum_const, Cn.cost]
  omega

theorem h2q3k1fCnt_imeets (E : SmEnv) {p B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hp : P[p]? = some h2q3k1fCnt)
    (rp L sp tg : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hrp : rp+L ≤ B) (hsp : sp+L ≤ B) (hLB : L ≤ B) (hk : 0 ≤ B)
    (hrs : rp+L ≤ lim.space) (hss : sp+L ≤ lim.space)
    (hr : ∀ i < L, ((rp+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < L, ((sp+i : ℕ) : ℤ) ∈ r0)
    (hb : ∀ i < L, 0 ≤ μ (rp+i) ∧ (μ (rp+i)).toNat ≤ 1) (hd : ∀ i < L, 0 ≤ μ (sp+i)) :
    IMeets lim P p d [(rp : ℤ),(L : ℤ),(sp : ℤ),(tg : ℤ)] μ r0 (26*L+10)
      fun ret μ' r' => ret = ((h2q3k1fCntSum μ rp sp tg L : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fCnt_iter E rp L sp tg μ r0 hr hs
  have hle := h2q3k1fCntSum_le μ rp sp tg
  refine (m3proc3_imeets (d := d) E hB [.set 5 (k 0)] [.set 0 (v 5)] h2q3k1fCntBody 4 (v 1) L
    [rp, L, sp, tg] μ r0 hp ?_ ?_ ?_ ?_ ?_ ?_).mono (by rw [h2q3k1fCnt_cost]) ?_
  · simp [smOk, Sm.ok, slRok, Expr.cost]
  · simp [h2q3k1fCntBody, Sm.dest]
  · intro j hj
    obtain ⟨h0, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · intro j hj
    obtain ⟨h0, h1, h2, h3, h4, h5, hm, hr'⟩ := hit j hj.le
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) j = s at *
    have e1 := hb j hj
    have e2 := hd j hj
    have hsum := hle j (fun i hi => (hb i (by omega)).2)
    simp only [h2q3k1fCntBody, smOk, Sm.ok, Sm.step, slRok, slEv, h0, h2, h4, h5, hm, hr', Cn.ok,
      Function.update_apply, Cn.b]
    simp only [show (7:ℕ) ≠ 6 by omega, show (3:ℕ) ≠ 6 by omega, show (5:ℕ) ≠ 6 by omega,
      show (6:ℕ) ≠ 7 by omega, show (3:ℕ) ≠ 7 by omega, show (5:ℕ) ≠ 7 by omega, ↓reduceIte,
      Int.toNat_natCast, h3]
    have e3 : sp+j ≤ B := by omega
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    and_intros
    all_goals try first | trivial | omega | exact hr j hj | exact hs j hj | exact e1.1 | exact e2
    intro _; and_intros <;> first | trivial | omega
  · simp [smOk, Sm.ok, slRok, slEv, Function.update_apply, hit L le_rfl |>.2.2.2.2.2.1, Sm.step]
  · have := m3_ofnat_le hB; exact le_trans (by exact_mod_cast hLB) hB
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, h5, hm, hr'⟩ := hit L le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter E h2q3k1fCntBody 4 (smRun E [.set 5 (k 0)] (m3init [rp, L, sp, tg] μ r0)) L = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    refine ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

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
# H2 / Q3, bank F1a, `fill`: the crop test (code and loop invariants)

`crop(rg, nR, L, st)`: registers `0 rg, 1 nR, 2 L, 3 st, 4 r, 5 ok, 6 rp, 7 cn, 8 co, 9 capN,
10 capO, 11 st+L, 12 L+2`. Row `r` is at `rp = rg+r*(L+2)`; two `cnt` calls (library slot `b+1`)
count the rare sites of the normal digits (`= 3`) and the opposite digits (`= 2`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

def h2q3k1fCropPre : List Sm := [.set 5 (k 1), .set 11 (v 3 +' v 2), .set 12 (v 2 +' k 2)]

def h2q3k1fCropBody (b : ℕ) : List Sm :=
  [.set 6 (v 0 +' (v 4 *' v 12)), .call (b+1) [v 6, v 2, v 3, k 3] 7,
   .call (b+1) [v 6, v 2, v 11, k 2] 8, .ld 9 (v 6 +' v 2), .ld 10 ((v 6 +' v 2) +' k 1),
   .cset (.lt (v 9) (v 7)) 5 (k 0), .cset (.lt (v 10) (v 8)) 5 (k 0)]

def h2q3k1fCrop (b : ℕ) : Stmt :=
  smStmt h2q3k1fCropPre ;; (Stmt.for 4 (v 1) (smStmt (h2q3k1fCropBody b)) ;; smStmt [.set 0 (v 5)])

def h2q3k1fCropLib (b : ℕ) : Program := [h2q3k1fCrop b, h2q3k1fCnt]

/-- The oracle of the `cnt` calls. -/
def h2q3k1fE : SmEnv where
  O _ args μ := h2q3k1fCntSum μ (args.getD 0 0) (args.getD 2 0) (args.getD 3 0) (args.getD 1 0)
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc _ args := 26*(args.getD 1 0)+10

/-- Row `r` of the regions at `rg`: the rare counts and caps. -/
def h2q3k1fRowOk (μ : ℕ → ℤ) (rg L st r : ℕ) : Prop :=
  h2q3k1fCntSum μ (rg+r*(L+2)) st 3 L ≤ (μ (rg+r*(L+2)+L)).toNat ∧
  h2q3k1fCntSum μ (rg+r*(L+2)) (st+L) 2 L ≤ (μ (rg+r*(L+2)+L+1)).toNat

theorem h2q3k1fAll_succ (P : ℕ → Prop) (j : ℕ) : (∀ r < j+1, P r) ↔ (∀ r < j, P r) ∧ P j :=
  ⟨fun h => ⟨fun r hr => h r (by omega), h j (by omega)⟩, fun h r hr => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h1 | h1
    · exact h.1 r h1
    · exact h1 ▸ h.2⟩

section

/-- The `ok` register after `j` rows. -/
def h2q3k1fOkVal (μ : ℕ → ℤ) (rg L st : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => if h2q3k1fCntSum μ (rg+j*(L+2)) st 3 L ≤ (μ (rg+j*(L+2)+L)).toNat ∧
      h2q3k1fCntSum μ (rg+j*(L+2)) (st+L) 2 L ≤ (μ (rg+j*(L+2)+L+1)).toNat then
      h2q3k1fOkVal μ rg L st j else 0

theorem h2q3k1fOkVal_le (μ : ℕ → ℤ) (rg L st j : ℕ) : h2q3k1fOkVal μ rg L st j ≤ 1 := by
  induction j with
  | zero => simp [h2q3k1fOkVal]
  | succ j ih =>
    unfold h2q3k1fOkVal
    split_ifs
    · exact ih
    · omega

theorem h2q3k1fOkVal_eq (μ : ℕ → ℤ) (rg L st j : ℕ) :
    h2q3k1fOkVal μ rg L st j = 1 ↔ ∀ r < j, h2q3k1fRowOk μ rg L st r := by
  induction j with
  | zero => simp [h2q3k1fOkVal]
  | succ j ih =>
    rw [h2q3k1fAll_succ, ← ih]
    show (if _ then h2q3k1fOkVal μ rg L st j else 0) = 1 ↔ _
    split_ifs with h
    · simp [h2q3k1fRowOk, h]
    · simp [h2q3k1fRowOk, h]

variable (b : ℕ)

theorem h2q3k1fCrop_iter (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    ∀ j ≤ nR, (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 0 = rg ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 1 = nR ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 2 = L ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 3 = st ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 4 = j ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 5 =
        h2q3k1fOkVal μ rg L st j ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 11 = st+L ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).ρ 12 = L+2 ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).μ = μ ∧
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j).r = r0 := by
  intro j
  induction j with
  | zero =>
    intro _
    simp [smIter, smRun, m3init, Sm.step, slEv, Function.update_apply, h2q3k1fCropPre, h2q3k1fOkVal]
  | succ j ih =>
    intro hj
    obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := ih (by omega)
    simp only [smIter]
    generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
    by_cases hN : (μ (rg + j * (L + 2) + L)).toNat < h2q3k1fCntSum μ (rg + j * (L + 2)) st 3 L <;>
    by_cases hO : (μ (rg + j * (L + 2) + L + 1)).toNat < h2q3k1fCntSum μ (rg + j * (L + 2)) (st+L) 2 L <;>
    simp [smRun, h2q3k1fCropBody, Sm.step, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
      h11, h12, hm, hr', Cn.b, h2q3k1fE, List.map, hN, hO, h2q3k1fOkVal]

theorem h2q3k1fCrop_bodycost (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) (j : ℕ) (hj : j ≤ nR) :
    smCost h2q3k1fE (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) =
      52*L+62 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := h2q3k1fCrop_iter b rg nR L st μ r0 j hj
  generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCropBody, Cn.cost, Sm.step, slEv, h2q3k1fE, Function.update_apply, h2]
  omega

theorem h2q3k1fCrop_cost (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ) :
    m3cost h2q3k1fE h2q3k1fCropPre (h2q3k1fCropBody b) [.set 0 (v 5)] 4 (v 1) nR
      (m3init [rg, nR, L, st] μ r0) ≤ nR*(52*L+70)+24 := by
  unfold m3cost
  have : ∑ j ∈ Finset.range nR, (Expr.cost (v 1) + smCost h2q3k1fE (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) + 7) =
      ∑ j ∈ Finset.range nR, (52*L+70) := Finset.sum_congr rfl fun j hj => by
    rw [h2q3k1fCrop_bodycost b rg nR L st μ r0 j (Finset.mem_range.1 hj).le]
    simp [Expr.cost]; omega
  rw [this]
  simp [smCost, Sm.cost, Expr.cost, h2q3k1fCropPre, Sm.step, slEv, Finset.sum_const]
  omega

theorem h2q3k1fCrop_ok {lim : Limits} {P : Program} {d B : ℕ} (hB : (B : ℤ) ≤ lim.word) (hq : P[b+1]? = some h2q3k1fCnt)
    (hd : d < lim.depth) (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : rg+nR*(L+2) ≤ lim.space) (hss : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (hLB : L+2 ≤ B) (h100 : 100 ≤ B)
    (hr : ∀ i < nR*(L+2), ((rg+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < nR, ∀ i < L, 0 ≤ μ (rg+r*(L+2)+i) ∧ (μ (rg+r*(L+2)+i)).toNat ≤ 1)
    (hcap : ∀ r < nR, 0 ≤ μ (rg+r*(L+2)+L) ∧ 0 ≤ μ (rg+r*(L+2)+L+1))
    (hdig : ∀ i < 2*L, 0 ≤ μ (st+i)) :
    ∀ j < nR, smOk h2q3k1fE lim P d B (h2q3k1fCropBody b)
      (smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j) := by
  intro j hj
  obtain ⟨h0, h1, h2, h3, h4, h5, h11, h12, hm, hr'⟩ := h2q3k1fCrop_iter b rg nR L st μ r0 j hj.le
  generalize smIter h2q3k1fE (h2q3k1fCropBody b) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) j = s at *
  have hrj : j*(L+2) + (L+2) ≤ nR*(L+2) := by nlinarith
  simp only [smOk, h2q3k1fCropBody, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, h0, h1, h2, h3, h4, h5,
    h11, h12, hm, hr', Cn.b, h2q3k1fE, List.map, Nat.reduceEqDiff, ↓reduceIte, Cn.ok,
    List.getD_cons_zero, List.getD_cons_succ]
  have e1 := hrj
  have hrow : ∀ i < L+2, ((rg+j*(L+2)+i : ℕ) : ℤ) ∈ r0 := fun i hi => by
    have := hr (j*(L+2)+i) (by omega)
    rwa [← Nat.add_assoc] at this
  have hbj : ∀ i < L, 0 ≤ μ (rg+j*(L+2)+i) ∧ (μ (rg+j*(L+2)+i)).toNat ≤ 1 := hbit j hj
  have hcj := hcap j hj
  and_intros
  all_goals try first | trivial | omega
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h11] <;> omega
  · intro r1 hr1
    refine (h2q3k1fCnt_imeets h2q3k1fE hB hq (rg+j*(L+2)) L st 3 μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i (by omega)))
      (fun i hi => hr1 (by have := hs i (by omega); exact this)) hbj (fun i hi => hdig i (by omega))).mono
      (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [slRok, Function.update_apply, h2, h3, h11] <;> omega
  · intro r1 hr1
    refine (h2q3k1fCnt_imeets h2q3k1fE hB hq (rg+j*(L+2)) L (st+L) 2 μ r1 (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (fun i hi => hr1 (hrow i (by omega)))
      (fun i hi => hr1 (by have := hs (L+i) (by omega); rwa [← Nat.add_assoc] at this)) hbj
      (fun i hi => by have := hdig (L+i) (by omega); rwa [← Nat.add_assoc] at this)).mono
      (by omega) ?_
    rintro ret μ' r' ⟨a, b, c⟩
    exact ⟨a, b, hr1 |>.trans c⟩
  · exact hrow L (by omega)
  · exact hrow (L+1) (by omega)

theorem h2q3k1fCrop_imeets {lim : Limits} {P : Program} {d B p : ℕ} (hB : (B : ℤ) ≤ lim.word)
    (hp : P[p]? = some (h2q3k1fCrop p)) (hq : P[p+1]? = some h2q3k1fCnt)
    (hd : d < lim.depth) (rg nR L st : ℕ) (μ : ℕ → ℤ) (r0 : Set ℤ)
    (hsp : rg+nR*(L+2) ≤ lim.space) (hss : st+2*L ≤ lim.space) (hsB : lim.space ≤ B)
    (hLB : L+2 ≤ B) (h100 : 100 ≤ B)
    (hr : ∀ i < nR*(L+2), ((rg+i : ℕ) : ℤ) ∈ r0) (hs : ∀ i < 2*L, ((st+i : ℕ) : ℤ) ∈ r0)
    (hbit : ∀ r < nR, ∀ i < L, 0 ≤ μ (rg+r*(L+2)+i) ∧ (μ (rg+r*(L+2)+i)).toNat ≤ 1)
    (hcap : ∀ r < nR, 0 ≤ μ (rg+r*(L+2)+L) ∧ 0 ≤ μ (rg+r*(L+2)+L+1))
    (hdig : ∀ i < 2*L, 0 ≤ μ (st+i)) :
    IMeets lim P p d [(rg : ℤ),(nR : ℤ),(L : ℤ),(st : ℤ)] μ r0 (130*((nR+1)*(L+1)))
      fun ret μ' r' => ret = ((h2q3k1fOkVal μ rg L st nR : ℕ) : ℤ) ∧ μ' = μ ∧ r0 ⊆ r' := by
  have hit := h2q3k1fCrop_iter p rg nR L st μ r0
  have hok := h2q3k1fCrop_ok p hB hq hd rg nR L st μ r0 hsp hss hsB hLB h100 hr hs hbit hcap hdig
  refine (m3proc3_imeets (d := d) h2q3k1fE hB h2q3k1fCropPre [.set 0 (v 5)] (h2q3k1fCropBody p) 4 (v 1)
    nR [rg, nR, L, st] μ r0 hp ?_ ?_ ?_ hok ?_ ?_).mono ?_ ?_
  · simp [smOk, h2q3k1fCropPre, Sm.ok, slRok, Sm.step, slEv, m3init]
    omega
  · simp [h2q3k1fCropBody, Sm.dest]
  · intro j hj
    obtain ⟨-, h1, -⟩ := hit j hj
    simp only [slRok, slEv, h1]; exact ⟨trivial, trivial⟩
  · simp [smOk, Sm.ok, slRok]
  · have : nR ≤ B := by nlinarith
    exact le_trans (by exact_mod_cast this) hB
  · have := h2q3k1fCrop_cost p rg nR L st μ r0
    refine this.trans ?_
    nlinarith [Nat.zero_le (nR*L)]
  · rintro ret μ' r' ⟨h1, h2, h3⟩
    obtain ⟨-, -, -, -, -, h5, -, -, hm, hr'⟩ := hit nR le_rfl
    simp only [m3fin] at h1 h2 h3
    generalize smIter h2q3k1fE (h2q3k1fCropBody p) 4 (smRun h2q3k1fE h2q3k1fCropPre (m3init [rg, nR, L, st] μ r0)) nR = s at *
    simp only [smRun, Sm.step, slEv, Function.update_apply, ite_true] at h1 h2 h3
    exact ⟨by rw [h1, h5], by rw [h2, hm], hr' ▸ h3⟩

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
# H2 / Q3, bank F1a, `fill`: read-only procedures keep the live set exactly

`H2q3k1fNS P f s`: the statement `s` has no store, and every call reaches (within `f` nested calls)
only store-free bodies. An initialized run of such a statement ends with the same live set
(`IMeets.exact`). Used for the read-only helpers whose spec says `r' = live`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

inductive H2q3k1fNS (P : Program) : ℕ → Stmt → Prop
  | skip {f : ℕ} : H2q3k1fNS P f .skip
  | set {f x : ℕ} {e : Expr} : H2q3k1fNS P f (.set x e)
  | seq {f : ℕ} {s t : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f t → H2q3k1fNS P f (.seq s t)
  | ite {f : ℕ} {c : Cond} {s t : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f t → H2q3k1fNS P f (.ite c s t)
  | while {f : ℕ} {c : Cond} {s : Stmt} : H2q3k1fNS P f s → H2q3k1fNS P f (.while c s)
  | call {f p x : ℕ} {args : List Expr} :
      (∀ body, P[p]? = some body → H2q3k1fNS P f body) → H2q3k1fNS P (f+1) (.call p args x)

section

variable {P : Program}

theorem H2q3k1fNS.store_inv {f : ℕ} {a e : Expr} (h : H2q3k1fNS P f (.store a e)) : False := by
  cases h

theorem H2q3k1fNS.seq_inv {f : ℕ} {s t : Stmt} (h : H2q3k1fNS P f (.seq s t)) :
    H2q3k1fNS P f s ∧ H2q3k1fNS P f t := by
  cases h with | seq a b => exact ⟨a, b⟩

theorem H2q3k1fNS.ite_inv {f : ℕ} {c : Cond} {s t : Stmt} (h : H2q3k1fNS P f (.ite c s t)) :
    H2q3k1fNS P f s ∧ H2q3k1fNS P f t := by
  cases h with | ite a b => exact ⟨a, b⟩

theorem H2q3k1fNS.while_inv {f : ℕ} {c : Cond} {s : Stmt} (h : H2q3k1fNS P f (.while c s)) :
    H2q3k1fNS P f s := by
  cases h with | «while» a => exact a

theorem H2q3k1fNS.call_inv {f p x : ℕ} {args : List Expr} (h : H2q3k1fNS P f (.call p args x)) :
    ∃ f', f = f'+1 ∧ ∀ body, P[p]? = some body → H2q3k1fNS P f' body := by
  cases h with | call a => exact ⟨_, rfl, a⟩

theorem h2q3k1f_exec_live {lim : Limits} {d t : ℕ} {s : Stmt} {σ σ' : State} {r r' : Set ℤ}
    (h : OracleNativeInitializedExec lim P d s σ σ' t r r') :
    H2q3k1fNS P (lim.depth - d) s → r' = r := by
  induction h with
  | skip => intro _; rfl
  | set => intro _; rfl
  | store => intro h; exact h.store_inv.elim
  | seq _ _ ih1 ih2 =>
    intro h
    obtain ⟨a, b⟩ := h.seq_inv
    rw [ih2 b, ih1 a]
  | iteTrue _ _ _ _ ih => intro h; exact ih h.ite_inv.1
  | iteFalse _ _ _ _ ih => intro h; exact ih h.ite_inv.2
  | whileFalse => intro _; rfl
  | whileTrue _ _ _ _ _ ih1 ih2 =>
    intro h
    have a := h.while_inv
    rw [ih2 h, ih1 a]
  | call hs hr hp hd _ ih =>
    intro h
    obtain ⟨f', hf, hb⟩ := h.call_inv
    exact ih (by rw [show _ - (_+1) = f' by omega]; exact hb _ hp)

end


section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IMeets.exact {p : ℕ} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop} (h : IMeets lim P p d vals μ r T R)
    (hn : ∀ body, P[p]? = some body → H2q3k1fNS P (lim.depth - d) body) :
    IMeets lim P p d vals μ r T fun ret μ' r' => R ret μ' r' ∧ r' = r := by
  obtain ⟨body, hb, σ', c, r', he, hc, hq⟩ := h
  exact ⟨body, hb, σ', c, r', he, hc, hq, h2q3k1f_exec_live he (hn body hb)⟩

/-- Straight-line blocks without stores. -/
def Sm.ns (P : Program) (f : ℕ) : Sm → Prop
  | .set _ _ => True
  | .ld _ _ => True
  | .st _ _ => False
  | .stm1 _ _ => False
  | .cset _ _ _ => True
  | .call p _ _ => ∃ f', f = f'+1 ∧ ∀ body, P[p]? = some body → H2q3k1fNS P f' body

theorem smStmt_ns (f : ℕ) : ∀ l : List Sm, (∀ a ∈ l, a.ns P f) → H2q3k1fNS P f (smStmt l)
  | [], _ => .skip
  | a :: l, h => by
    refine .seq ?_ (smStmt_ns f l fun b hb => h b (by simp [hb]))
    have := h a (by simp)
    cases a with
    | set => exact .set
    | ld => exact .set
    | st => exact this.elim
    | stm1 => exact this.elim
    | cset => exact .ite .set .skip
    | call p args x =>
      obtain ⟨f', rfl, hb⟩ := this
      exact .call hb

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
# H2 / Q3, bank F1a, `fill`: the crop helper `h2Q3K1a2_fCrop_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

set_option autoImplicit false

noncomputable section

theorem h2q3k1fCnt_ns (P : Program) (f : ℕ) : H2q3k1fNS P f h2q3k1fCnt := by
  unfold h2q3k1fCnt
  refine .seq (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial) (.seq ?_ (smStmt_ns f _ fun a ha => by simp at ha; subst ha; trivial))
  refine .seq .set (.while (.seq (smStmt_ns f _ fun a ha => ?_) .set))
  simp [h2q3k1fCntBody] at ha
  rcases ha with rfl | rfl | rfl <;> trivial

theorem h2q3k1fCrop_ns (P : Program) (b f : ℕ) (hq : P[b+1]? = some h2q3k1fCnt) :
    H2q3k1fNS P (f+1) (h2q3k1fCrop b) := by
  unfold h2q3k1fCrop
  refine .seq (smStmt_ns _ _ fun a ha => ?_) (.seq ?_ (smStmt_ns _ _ fun a ha => by simp at ha; subst ha; trivial))
  · simp [h2q3k1fCropPre] at ha
    rcases ha with rfl | rfl | rfl <;> trivial
  · refine .seq .set (.while (.seq (smStmt_ns _ _ fun a ha => ?_) .set))
    simp [h2q3k1fCropBody] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | trivial | exact ⟨f, rfl, fun body hb => by
      rw [hq] at hb; cases hb; exact h2q3k1fCnt_ns P f⟩

/-- The rare count of a row. -/
theorem h2q3k1f_cnt_card {L : ℕ} (μ : ℕ → ℤ) (rp sp tg : ℕ) (dg : Fin L → ℕ) (S : Finset (Fin L))
    (hd : ∀ t : Fin L, (μ (sp+t.val)).toNat = dg t)
    (hb : ∀ t : Fin L, μ (rp+t.val) = if t ∈ S then 1 else 0) :
    h2q3k1fCntSum μ rp sp tg L = (Finset.univ.filter fun t : Fin L => dg t = tg ∧ t ∈ S).card := by
  unfold h2q3k1fCntSum
  rw [← Fin.sum_univ_eq_sum_range (fun i => if (μ (sp+i)).toNat = tg then (μ (rp+i)).toNat else 0) L,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hd t, hb t]
  by_cases h1 : dg t = tg <;> by_cases h2 : t ∈ S <;> simp [h1, h2]

theorem h2q3k1fCrop_spec (A : H2Q3K1a2Addr) (P : Program) (hp : P[A.a3]? = some (h2q3k1fCrop A.a3))
    (hq : P[A.a3+1]? = some h2q3k1fCnt) : H2Q3K1a2CropSpec 130 A P := by
  intro lim d L nR rg st sites capN capO u mem live hS hd hw hRows hWord hsp hss
  have hsw := hS.space_le
  have h100 := hS.const_le
  obtain ⟨hR1, hR2⟩ := hRows
  obtain ⟨hW1, hW2⟩ := hWord
  set B := lim.word.toNat with hBdef
  have hBw : (B : ℤ) = lim.word := Int.toNat_of_nonneg (by omega)
  have hsB : lim.space ≤ B := by omega
  have hLB : L+2 ≤ B := by omega
  have hB100 : 100 ≤ B := by omega
  have hdig : ∀ i < 2*L, 0 ≤ mem (st+i) := by
    intro i hi
    by_cases h : i < L
    · have := (hW1 ⟨i, h⟩).1; simp only at this; rw [this]; positivity
    · have := (hW1 ⟨i-L, by omega⟩).2; simp only at this
      rw [show st+i = st+L+(i-L) by omega, this]; positivity
  have hm := h2q3k1fCrop_imeets (lim := lim) (P := P) (d := d) (B := B) (p := A.a3) hBw.le hp hq
    (by omega) rg nR L st mem live hsp hss hsB hLB hB100
    (fun i hi => by
      have := hR2 i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun i hi => by
      have := hW2 i (by positivity) (by exact_mod_cast hi)
      simpa using this)
    (fun r hr i hi => by
      have := (hR1 r hr).1 ⟨i, hi⟩
      simp only at this; rw [this]; split_ifs <;> simp)
    (fun r hr => by
      have h1 := (hR1 r hr).2.1
      have h2 := (hR1 r hr).2.2
      rw [h1, h2]; exact ⟨by positivity, by positivity⟩)
    hdig
  have hx := IMeets.exact hm (fun body hb => by
    rw [hp] at hb; cases hb
    have : lim.depth - d = (lim.depth - d - 1)+1 := by omega
    rw [this]; exact h2q3k1fCrop_ns P A.a3 _ hq)
  refine (hx.mono (by nlinarith [Nat.zero_le (nR*L)]) ?_)
  rintro ret μ' r' ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨?_, h2, h4⟩
  rw [h1]
  have hrow : ∀ r < nR, h2q3k1fRowOk mem rg L st r ↔
      ((alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
        (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r) := by
    intro r hr
    have hc := hR1 r hr
    unfold h2q3k1fRowOk
    have e1 : h2q3k1fCntSum mem (rg+r*(L+2)) st 3 L = (alignedNormalRare u.1 ∩ sites r).card := by
      rw [h2q3k1f_cnt_card mem _ st 3 (fun t => (u.1 t).val) (sites r)
        (fun t => by have := (hW1 t).1; rw [this]; simp)
        (fun t => by have := hc.1 t; simpa [Nat.add_assoc] using this)]
      congr 1; ext t
      simp [alignedNormalRare, Fin.ext_iff, and_comm]
    have e2 : h2q3k1fCntSum mem (rg+r*(L+2)) (st+L) 2 L = (alignedOppositeRare u.2 ∩ sites r).card := by
      rw [h2q3k1f_cnt_card mem _ (st+L) 2 (fun t => (u.2 t).val) (sites r)
        (fun t => by have := (hW1 t).2; rw [this]; simp)
        (fun t => by have := hc.1 t; simpa [Nat.add_assoc] using this)]
      congr 1; ext t
      simp [alignedOppositeRare, Fin.ext_iff, and_comm]
    rw [e1, e2, hc.2.1, hc.2.2]
    simp
  have hle := h2q3k1fOkVal_le mem rg L st nR
  have hq' := h2q3k1fOkVal_eq mem rg L st nR
  unfold h2q3k1a2CropOk
  by_cases hc : ∀ r < nR, (alignedNormalRare u.1 ∩ sites r).card ≤ capN r ∧
      (alignedOppositeRare u.2 ∩ sites r).card ≤ capO r
  · have : h2q3k1fOkVal mem rg L st nR = 1 := hq'.2 fun r hr => (hrow r hr).2 (hc r hr)
    simp [this]; exact hc
  · have : h2q3k1fOkVal mem rg L st nR ≠ 1 := fun h => hc fun r hr => (hrow r hr).1 (hq'.1 h r hr)
    have h0 : h2q3k1fOkVal mem rg L st nR = 0 := by omega
    simp [h0, hc]

/-- (F-3, proved) -/
theorem h2Q3K1a2_fCrop_done : stub_pi% @h2Q3K1a2_fCrop.stmt :=
  ⟨130, ⟨{ lib := fun A => h2q3k1fCropLib A.a3
           len := 2
           hlen := fun _ => rfl
           ent := ![0]
           spec := fun A P base hown hinst _ => by
             have h0 : A.a3 = base := by simpa using hown 0
             have e0 := hinst 0 (by simp [h2q3k1fCropLib])
             have e1 := hinst 1 (by simp [h2q3k1fCropLib])
             simp only [h2q3k1fCropLib, Nat.add_zero] at e0 e1
             subst h0
             exact h2q3k1fCrop_spec A P (by simpa using e0) (by simpa using e1) }⟩⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the code facts of the library
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1lSwLib_length (b : ℕ) (ad hf : Stmt) : (h2q3k1lSwLib b ad hf).length = 58 := by
  simp [h2q3k1lSwLib]

/-- The code facts of the sweep library, in the form the legacy lemmas want. -/
structure H2q3k1lSwCode (P : Program) (b : ℕ) (firstNormal : Bool) : Prop where
  he : P[h2q3k1lPEntry b firstNormal]? = some (selectorHighPreparedDictionaryScheduleBody b (h2q3k1lPRun b firstNormal))
  hRun : P[h2q3k1lPRun b firstNormal]? = some (selectorHighDictionaryScheduleBody ((h2q3k1lPStage b) firstNormal) ((h2q3k1lPStage b) (!firstNormal)))
  hLimit : P[b]? = some (selectorHighDictionaryOrientedLimitTablesBody (b+1) (b+2))
  hNormal : P[b+1]? = some (selectorHighDictionaryLimitTablesBody (b+3))
  hOpposite : P[b+2]? = some (selectorHighDictionaryLimitTablesBody (b+4))
  hNormalSlab : P[b+3]? = some (selectorHighDictionaryLimitSlabBody (b+5))
  hOppositeSlab : P[b+4]? = some (selectorHighDictionaryLimitSlabBody (b+6))
  hNormalRow : P[b+5]? = some (selectorHighDictionaryLimitRowWithRadicesBody 4 3)
  hOppositeRow : P[b+6]? = some (selectorHighDictionaryLimitRowWithRadicesBody 3 4)
  hStageCode : ∀ c : Bool, P[(h2q3k1lPStage b) c]? = some (selectorHighDictionaryPlannedLayerBody (b+23) ((h2q3k1lPPacked b) c))
  hPackedCode : ∀ c : Bool, P[(h2q3k1lPPacked b) c]? = some (selectorHighDictionaryPackedLayerBody ((h2q3k1lPLayer b) c) (b+21))
  hLayerCode : ∀ c : Bool, P[(h2q3k1lPLayer b) c]? = some (walshDenseSweepBody ((h2q3k1lPGuard b) c))
  hGuardCode : ∀ c : Bool, P[(h2q3k1lPGuard b) c]? = some (selectorHighDictionaryGuardedJobBody ((h2q3k1lPJob b) c) (b+22))
  hJobCode : ∀ c : Bool, P[(h2q3k1lPJob b) c]? = some (selectorHighDictionaryLayerJobBody c ((h2q3k1lPFiber b) c))
  hFiberCode : ∀ c : Bool, P[(h2q3k1lPFiber b) c]? = some (if c then selectorHighNormalFiberBody ((h2q3k1lPCoord b) c) else selectorHighOppositeFiberBody ((h2q3k1lPCoord b) c))
  hCoordCode : ∀ c : Bool, P[(h2q3k1lPCoord b) c]? = some (if c then selectorHighNormalCoordinateBody else selectorHighOppositeCoordinateBody)
  hTilePack : P[b+21]? = some selectorPackTileOperandBody
  hFill : P[b+22]? = some oracleOneFillBody
  hPlan : P[b+23]? = some (selectorHighDictionaryPlanSweepBody (b+24))
  hRow : P[b+24]? = some (selectorHighDictionaryPlanRowBody (b+25) (b+26) (b+27))
  hRanked : P[b+25]? = some (selectorHighZetaRankedLinksBody (b+31) (b+34) (b+41))
  hMark : P[b+26]? = some (selectorHighDictionaryMarkBody (b+28))
  hMap : P[b+27]? = some (selectorHighDictionaryGuardedPackBody (b+28) (b+30))
  hClass : P[b+28]? = some (selectorHighOwnerScanBody (b+29))
  hTest : P[b+29]? = some selectorHighDictionaryDigitAcceptBody
  hPointer : P[b+30]? = some selectorHighDictionaryPackPointerBody
  hl : P[b+31]? = some (selectorHighZetaBlockLocateBody (b+32))
  hLookup : P[b+32]? = some (selectorMaskLookupBody (b+33))
  hs : P[b+33]? = some selectorMaskLookupStepBody
  hd : P[b+34]? = some (selectorHighZetaDecodeKeyBody (b+35) (b+40))
  hDecode : P[b+35]? = some (selectorHighOwnerCatalogDecodeBody (b+36))
  hDigit : P[b+36]? = some (selectorHighOwnerCatalogDigitBody (b+37))
  hDiv : P[b+37]? = some (selectorNatDivmodBody (b+38) (b+39))
  hm : P[b+38]? = some emodBody
  hq : P[b+39]? = some exactQuotientBody
  hMerge : P[b+40]? = some selectorHighZetaParentDigitsBody
  hLinkRow : P[b+41]? = some (selectorHighDictionaryRecordAdapterBody (b+42))
  hRecord : P[b+42]? = some (selectorHighDictionaryRecordBody (b+43) (b+49))
  hChildren : P[b+43]? = some (selectorHighZetaChildKeysBody (b+44))
  hChild : P[b+44]? = some (selectorHighZetaChildKeyBody (b+45))
  hKey : P[b+45]? = some (selectorHighZetaCompactKeyBody (b+46) (b+47))
  hCompact : P[b+46]? = some selectorHighZetaDigitCompactBody
  hPair : P[b+47]? = some (selectorHighZetaPackKeyBody (b+48))
  hPack : P[b+48]? = some selectorHighZetaPackDigitsBody
  hLinks : P[b+49]? = some (selectorHighZetaLinksBody (b+50))
  hRankLookup : P[b+50]? = some selectorHighZetaRankLookupBody

theorem H2q3k1lSwCode.of_installed {P : Program} {b : ℕ} {ad hf : Stmt}
    (h : Installed P b (h2q3k1lSwLib b ad hf)) (firstNormal : Bool) : H2q3k1lSwCode P b firstNormal := by
  have hc : ∀ i (hi : i < 58), P[b+i]? = (h2q3k1lSwLib b ad hf)[i]? := fun i hi =>
    h i (by simpa [h2q3k1lSwLib] using hi)
  exact ⟨by cases firstNormal; exacts [hc 54 (by decide), hc 55 (by decide)],
    by cases firstNormal; exacts [hc 51 (by decide), hc 52 (by decide)],
    hc 0 (by decide),
    hc 1 (by decide),
    hc 2 (by decide),
    hc 3 (by decide),
    hc 4 (by decide),
    hc 5 (by decide),
    hc 6 (by decide),
    fun c => by cases c; exacts [hc 7 (by decide), hc 8 (by decide)],
    fun c => by cases c; exacts [hc 9 (by decide), hc 10 (by decide)],
    fun c => by cases c; exacts [hc 11 (by decide), hc 12 (by decide)],
    fun c => by cases c; exacts [hc 13 (by decide), hc 14 (by decide)],
    fun c => by cases c; exacts [hc 15 (by decide), hc 16 (by decide)],
    fun c => by cases c; exacts [hc 17 (by decide), hc 18 (by decide)],
    fun c => by cases c; exacts [hc 19 (by decide), hc 20 (by decide)],
    hc 21 (by decide),
    hc 22 (by decide),
    hc 23 (by decide),
    hc 24 (by decide),
    hc 25 (by decide),
    hc 26 (by decide),
    hc 27 (by decide),
    hc 28 (by decide),
    hc 29 (by decide),
    hc 30 (by decide),
    hc 31 (by decide),
    hc 32 (by decide),
    hc 33 (by decide),
    hc 34 (by decide),
    hc 35 (by decide),
    hc 36 (by decide),
    hc 37 (by decide),
    hc 38 (by decide),
    hc 39 (by decide),
    hc 40 (by decide),
    hc 41 (by decide),
    hc 42 (by decide),
    hc 43 (by decide),
    hc 44 (by decide),
    hc 45 (by decide),
    hc 46 (by decide),
    hc 47 (by decide),
    hc 48 (by decide),
    hc 49 (by decide),
    hc 50 (by decide)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the legacy call as an initialized procedure

`h2q3k1l_sw_run`: the entry body of the prepared dictionary schedule (one per `firstNormal`)
called on the generic layout, as an `IMeets` (`selectorHighPreparedDictionarySchedule_meets` with
`oracleLightHighPreparedCappedDictionarySchedule_initialized`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2q3k1l_log (n : ℕ) : Nat.log 2 (4^n+1) ≤ 2*n+1 := by
  have h1 : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
  have h2 : 4^n+1 < 2^(2*n+2) := by
    have : 2^(2*n+2) = 4*4^n := by rw [pow_add, pow_mul]; norm_num; ring
    omega
  have := Nat.log_lt_of_lt_pow (by omega) h2
  omega

open Classical in
theorem h2q3k1l_sw_run {G : Type} {n : ℕ} {lim : Limits} {P : Program} {d b : ℕ} {μ : ℕ → ℤ}
    {live : Set ℤ} {ad hf : Stmt}
    (sites : G → Finset (Fin n)) (cap : G → ℕ) (fn : Bool)
    {offsets cut levels bits V slot ctx keys p2 p4 powers maskTape labelTape decoded mask digits
      fiberLimits outputLimits arena rows marks maps expanded fr w : ℕ}
    (hI : Installed P b (h2q3k1lSwLib b ad hf)) (hStd : Std lim) (hDepth : d+12 < lim.depth)
    (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) (hcut : cut ≤ n) (hlev : levels = n+2) (hbits : bits = 2*n+1)
    (hV : V = 4^n)
    (hslot : slot = w) (hctx : ctx = w+1) (hkeys : keys = w+3) (hp2 : p2 = w+11) (hp4 : p4 = p2+n)
    (hpw : powers = p4+n) (hmt : maskTape = powers+(2*n+2)) (hlt : labelTape = maskTape+n)
    (hdec : decoded = labelTape+n) (hmask : mask = decoded+n) (hdig : digits = mask+n)
    (hfl : fiberLimits = digits+(n+1)) (hol : outputLimits = fiberLimits+n*n)
    (hhdr : outputLimits+n*n ≤ arena)
    (hrows : rows = arena+(∑ code, alignedMaskBlockSize sites cap code)*(n+1))
    (hmarks : marks = rows+5*(∑ code, alignedMaskBlockSize sites cap code))
    (hmaps : maps = marks+(∑ code, alignedMaskBlockSize sites cap code))
    (hexp : expanded = maps+(∑ code, alignedMaskBlockSize sites cap code))
    (hfr : fr = expanded+5*(∑ code, alignedMaskBlockSize sites cap code))
    (hspace : fr+(2*n+4) ≤ lim.space)
    (hoff : offsets+(2^Fintype.card (Fin n)+1) ≤ w)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (offsets+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (hPw : Seg μ powers (powList 2 (2*n+2))) (hP2 : Seg μ p2 (powList 2 n))
    (hP4 : Seg μ p4 (powList 4 n)) (hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ))
    (raw : (∀ i : Fin n, Fin (selectorHighDictionaryRawRadix (if i.val < cut then fn else !fn))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ u, |raw u| ≤ B) (hBW : B*3^(n+1) ≤ lim.word)
    (hArena : ∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), μ (arena+j.val) =
      selectorHighDictionaryStageValue sites cap (fun i : Fin n => if i.val < cut then fn else !fn)
        raw 0 ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j))
    (rA : oracleLightDenseSpan live arena ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ))
    (rO : oracleLightDenseSpan live offsets ((2^Fintype.card (Fin n)+1 : ℕ) : ℤ))
    (rPl : oracleLightDenseSpan live powers levels) (rPb : oracleLightDenseSpan live powers bits)
    (r2 : oracleLightDenseSpan live p2 n) (r4 : oracleLightDenseSpan live p4 n)
    (rC : oracleLightDenseSpan live ctx 2) :
    IMeets lim P (h2q3k1lPEntry b fn) d
      (selectorHighDictionaryScheduleArgs n (∑ code, alignedMaskBlockSize sites cap code) levels
        (2^Fintype.card (Fin n)) offsets powers slot p2 p4 fr bits maskTape labelTape decoded mask
        digits keys arena fiberLimits rows outputLimits marks maps expanded ctx cut ++
        [(fn.toNat : ℤ)]) μ live
      (selectorHighDictionaryOrientedLimitTablesTime n +
        selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) levels
          V bits + 60)
      (fun ret μ' r' => ((ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
          μ' (arena+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
            selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < cut then fn else !fn)
              raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
        ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨nLev, nFit, nP2, nP4, nRad, nMask, nLab, nEm, nPow, nPow4⟩ := h2q3k1l_numfacts hStd hW
  have hlog : Nat.log 2 (V+1) ≤ 2*n+1 := by rw [hV]; exact h2q3k1l_log n
  have hDepth : d+11 < lim.depth := by omega
  have hSlot : slot < lim.space := by omega
  have hPowers : powers+levels ≤ lim.space := by omega
  have hLevels : (levels : ℤ) ≤ lim.word := by rw [hlev]; exact nLev
  have hBinary : 2^Fintype.card (Fin n)+1 < 2^levels := by rw [hcard, hlev, Nat.pow_add]; have h := @Nat.one_le_two_pow n; omega
  have hFit : ((2^Fintype.card (Fin n)+1+2^levels : ℕ) : ℤ) ≤ lim.word := by rw [hcard, hlev]; exact nFit
  have hPowSearch : ∀ i < levels, μ (powers+i) = ((2^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hPw i (by omega)
  have hPlaces2 : ∀ i < n, Emod.Pre lim (2^i) V fr := fun i hi => ⟨Nat.one_le_two_pow, hStd.space_le, by
    have h4 : 2^i ≤ 4^n := (Nat.pow_le_pow_left (by norm_num) i).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
    rw [hV]; exact nEm (2^i) (by omega), by omega⟩
  have hPlaces4 : ∀ i < n, Emod.Pre lim (4^i) V fr := fun i hi => ⟨Nat.one_le_pow _ _ (by norm_num), hStd.space_le, by
    have h4 : 4^i ≤ 4^n := Nat.pow_le_pow_right (by norm_num) hi.le
    rw [hV]; exact nEm (4^i) (by omega), by omega⟩
  have hRadix2 : Emod.Pre lim 2 V fr := ⟨by norm_num, hStd.space_le, by
    have : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
    rw [hV]; exact nEm 2 (by omega), by omega⟩
  have hRadix4 : Emod.Pre lim 4 V fr := ⟨by norm_num, hStd.space_le, by
    have : 1 ≤ 4^n := Nat.one_le_pow _ _ (by norm_num)
    rw [hV]; exact nEm 4 (by omega), by omega⟩
  have hPlace2Word : ∀ i < n, ((2^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := fun i hi => by rw [hbits]; exact nP2 i hi
  have hPlace4Word : ∀ i < n, ((4^i : ℕ) : ℤ)*(2 : ℤ)^bits ≤ lim.word := fun i hi => by rw [hbits]; exact nP4 i hi
  have hRadixWord : (4 : ℤ)*(2 : ℤ)^bits ≤ lim.word := by rw [hbits]; exact nRad
  have hPow : Seg μ powers (powList 2 bits) := by rw [hbits]; exact selectorHighDictionaryRawPowers_prefix hPw (by omega)
  have hRegion : powers+bits ≤ fr := by omega
  have hPlaces2Fit : p2+n ≤ fr := by omega
  have hPlaces4Fit : p4+n ≤ fr := by omega
  have hMaskTapeFit : maskTape+n ≤ fr := by omega
  have hLabelTapeFit : labelTape+n ≤ fr := by omega
  have hDecoded : decoded+n ≤ fr := by omega
  have hMaskPowers : Apart maskTape n powers bits := by unfold Apart; omega
  have hLabelsPowers : Apart labelTape n powers bits := by unfold Apart; omega
  have hMaskPlaces2 : Apart maskTape n p2 n := by unfold Apart; omega
  have hMaskPlaces4 : Apart maskTape n p4 n := by unfold Apart; omega
  have hLabelsPlaces4 : Apart labelTape n p4 n := by unfold Apart; omega
  have hLabelsMask : Apart labelTape n maskTape n := by unfold Apart; omega
  have hDecodedMask : Apart decoded n maskTape n := by unfold Apart; omega
  have hDecodedLabels : Apart decoded n labelTape n := by unfold Apart; omega
  have hData2 : ∀ i < n, μ (p2+i) = ((2^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hP2 i hi
  have hData4 : ∀ i < n, μ (p4+i) = ((4^i : ℕ) : ℤ) := fun i hi => selectorHighDictionaryRawPowers_read hP4 i hi
  have hSlotPow : Outside powers bits slot := by unfold Outside; omega
  have hSlotP2 : Outside p2 n slot := by unfold Outside; omega
  have hSlotP4 : Outside p4 n slot := by unfold Outside; omega
  have hMask : mask+n ≤ lim.space := by omega
  have hDigits : digits+n+1 ≤ lim.space := by omega
  have hKeys : keys+8 ≤ lim.space := by omega
  have hDst : rows+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hSmall : (8 : ℤ) ≤ lim.word := by have := hStd.const_le; linarith
  have hMaskCap : ((2^n : ℕ) : ℤ) ≤ lim.word := nMask
  have hLabelCap : ((4^n : ℕ) : ℤ) ≤ lim.word := nLab
  have hSep : Apart mask n digits (n+1) := by unfold Apart; omega
  have hMaskRaw : Apart mask n decoded n := by unfold Apart; omega
  have hDigitsRaw : Apart digits (n+1) decoded n := by unfold Apart; omega
  have hKeysRaw : Apart keys 8 decoded n := by unfold Apart; omega
  have hKeysMask : Apart keys 8 mask n := by unfold Apart; omega
  have hKeysDigits : Apart keys 8 digits (n+1) := by unfold Apart; omega
  have hDstKeys : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) keys 8 := by unfold Apart; omega
  have hDstRaw : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) decoded n := by unfold Apart; omega
  have hOff : offsets+(2^Fintype.card (Fin n)+1) ≤ fr := by omega
  have hDstOff : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hMaskOff : Apart mask n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hDigitsOff : Apart digits (n+1) offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hKeysOff : Apart keys 8 offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hRawOff : Apart decoded n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hMaskTapeOff : Apart maskTape n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hLabelTapeOff : Apart labelTape n offsets (2^Fintype.card (Fin n)) := by unfold Apart; omega
  have hSlotOff : Outside offsets (2^Fintype.card (Fin n)) slot := by unfold Outside; omega
  have hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (offsets+code.val) = ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ) := hOffsets
  have hFiberLimits : fiberLimits+n*n ≤ fr := by omega
  have hOutputLimits : outputLimits+n*n ≤ fr := by omega
  have hCtx : ctx+2 ≤ fr := by omega
  have hCut : cut ≤ n := by omega
  have hLimitApart : Apart fiberLimits (n*n) outputLimits (n*n) := by unfold Apart; omega
  have hContext : μ ctx = (rows : ℤ) ∧ μ (ctx+1) = (marks : ℤ) := hContext
  have hCode := H2q3k1lSwCode.of_installed (ad := ad) (hf := hf) hI fn
  have hArenaE : arena+(∑ code, alignedMaskBlockSize sites cap code)*(n+1) ≤ fr := by omega
  have hMarksE : marks+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hMapsE : maps+(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hExpE : expanded+5*(∑ code, alignedMaskBlockSize sites cap code) ≤ fr := by omega
  have hRM : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) marks (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hRP : Apart rows (5*(∑ code, alignedMaskBlockSize sites cap code)) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hMP : Apart marks (∑ code, alignedMaskBlockSize sites cap code) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hER : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) rows (5*(∑ code, alignedMaskBlockSize sites cap code)) := by unfold Apart; omega
  have hEM : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) marks (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hEP : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) maps (∑ code, alignedMaskBlockSize sites cap code) := by unfold Apart; omega
  have hEC : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) ctx 2 := by unfold Apart; omega
  have hEA : Apart expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) := by unfold Apart; omega
  have hPA : Apart maps (∑ code, alignedMaskBlockSize sites cap code) arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) := by unfold Apart; omega
  have hScratchPlan : ∀ x, (fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨
      ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) →
      Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∧ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∧ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x := by
    intro x hx; unfold Outside at *; omega
  have hScratch : ∀ x, ((fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨ ¬ Outside labelTape n x ∨
      ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨ ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) ∨
      ¬ Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∨ ¬ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∨ ¬ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x ∨
      ¬ Outside expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) x) → Outside arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) x := by
    intro x hx; unfold Outside at *; omega
  have hStatic : ∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (2^Fintype.card (Fin n)+1) x ∨
      ¬ Outside fiberLimits (n*n) x ∨ ¬ Outside outputLimits (n*n) x ∨ ¬ Outside ctx 2 x) →
      Outside arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1)) x ∧ ¬ ((fr ≤ x ∨ x = slot ∨ ¬ Outside maskTape n x ∨
        ¬ Outside labelTape n x ∨ ¬ Outside decoded n x ∨ ¬ Outside mask n x ∨
        ¬ Outside digits (n+1) x ∨ ¬ Outside keys 8 x) ∨
        ¬ Outside rows (5*(∑ code, alignedMaskBlockSize sites cap code)) x ∨ ¬ Outside marks (∑ code, alignedMaskBlockSize sites cap code) x ∨ ¬ Outside maps (∑ code, alignedMaskBlockSize sites cap code) x ∨
        ¬ Outside expanded (5*(∑ code, alignedMaskBlockSize sites cap code)) x) := by
    intro x hx; unfold Outside at *; omega
  have hLimitKeep : ∀ x, (¬ Outside powers bits x ∨ ¬ Outside powers levels x ∨ ¬ Outside p2 n x ∨
      ¬ Outside p4 n x ∨ ¬ Outside offsets (2^Fintype.card (Fin n)+1) x ∨
      ¬ Outside ctx 2 x ∨ ¬ Outside arena (∑ code, alignedMaskBlockSize sites cap code) x) →
      Outside fiberLimits (n*n) x ∧ Outside outputLimits (n*n) x := by
    intro x hx; unfold Outside at *; omega
  have hV4 : 4^n ≤ V := by rw [hV]
  have hBits : 2*n+1 ≤ bits := by omega
  have hBW' : B*3^(n+1) ≤ lim.word := hBW
  have hMeets := selectorHighPreparedDictionarySchedule_meets
      (d := d) (μ := μ) (lim := lim) (P := P) (n := n) (offsets := offsets) (cut := cut)
      (levels := levels) (bits := bits) (V := V) (slot := slot) (ctx := ctx) (keys := keys) (p2 := p2)
      (p4 := p4) (powers := powers) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (fiberLimits := fiberLimits)
      (outputLimits := outputLimits) (arena := arena) (rows := rows) (marks := marks)
      (maps := maps) (expanded := expanded) (fr := fr)
      (entry := h2q3k1lPEntry b fn) (pRun := h2q3k1lPRun b fn) (pLimit := b) (pNormal := b+1)
      (pOpposite := b+2) (pSlabNormal := b+3) (pSlabOpposite := b+4) (pNormalRow := b+5)
      (pOppositeRow := b+6) (pPlan := b+23) (pRow := b+24) (pRanked := b+25) (pMark := b+26)
      (pMap := b+27) (pClass := b+28) (pTest := b+29) (pPointer := b+30) (pLocate := b+31)
      (pLookup := b+32) (pStep := b+33) (pDecode := b+34) (pDigit := b+35) (pDiv := b+36)
      (pMod := b+37) (pQuot := b+38) (pMerge := b+40) (pLinkRow := b+41) (pRecord := b+42)
      (pChildren := b+43) (pChild := b+44) (pKey := b+45) (pCompact := b+46) (pPair := b+47)
      (pPack := b+48) (pLinks := b+49) (pRankLookup := b+50) (pRank := b+39)
      sites cap fn (h2q3k1lPStage b) (h2q3k1lPPacked b) (h2q3k1lPLayer b)
      (h2q3k1lPGuard b) (h2q3k1lPJob b) (h2q3k1lPFiber b) (h2q3k1lPCoord b) (b+21) (b+22)
      hCode.he hCode.hRun hCode.hLimit hCode.hNormal hCode.hOpposite hCode.hNormalSlab hCode.hOppositeSlab hCode.hNormalRow hCode.hOppositeRow hCode.hStageCode hCode.hPackedCode hCode.hLayerCode hCode.hGuardCode hCode.hJobCode hCode.hFiberCode hCode.hCoordCode hCode.hTilePack hCode.hFill hCode.hPlan hCode.hRow hCode.hRanked hCode.hMark hCode.hMap hCode.hClass hCode.hTest hCode.hPointer hCode.hl hCode.hLookup hCode.hs hCode.hd hCode.hDecode hCode.hDigit hCode.hDiv hCode.hm hCode.hq hCode.hMerge hCode.hLinkRow hCode.hRecord hCode.hChildren hCode.hChild hCode.hKey hCode.hCompact hCode.hPair hCode.hPack hCode.hLinks hCode.hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets hFiberLimits hOutputLimits hCtx hCut hLimitApart hContext
  dsimp only at hMeets
  have hM := hMeets raw B hB hRaw hBW hArenaE hMarksE hMapsE hExpE hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic hLimitKeep hV4 hBits hArena
  refine (IMeets.of_meets (r := live)
    (Rl := fun μ' r' => live ⊆ r' ∧ oracleLightDenseSpan r' arena ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ)) hM ?_).mono
    le_rfl ?_
  · intro body out t hb hExec
    rw [hCode.he, Option.some.injEq] at hb
    subst hb
    have hInit := oracleLightHighPreparedCappedDictionarySchedule_initialized (out := out) (t := t)
      (ready := live) (d := d) (μ := μ) (lim := lim) (P := P) (n := n) (offsets := offsets) (cut := cut)
      (levels := levels) (bits := bits) (V := V) (slot := slot) (ctx := ctx) (keys := keys) (p2 := p2)
      (p4 := p4) (powers := powers) (maskTape := maskTape) (labelTape := labelTape)
      (decoded := decoded) (mask := mask) (digits := digits) (fiberLimits := fiberLimits)
      (outputLimits := outputLimits) (arena := arena) (rows := rows) (marks := marks)
      (maps := maps) (expanded := expanded) (fr := fr)
      (pRun := h2q3k1lPRun b fn) (pLimit := b) (pNormal := b+1)
      (pOpposite := b+2) (pSlabNormal := b+3) (pSlabOpposite := b+4) (pNormalRow := b+5)
      (pOppositeRow := b+6) (pPlan := b+23) (pRow := b+24) (pRanked := b+25) (pMark := b+26)
      (pMap := b+27) (pClass := b+28) (pTest := b+29) (pPointer := b+30) (pLocate := b+31)
      (pLookup := b+32) (pStep := b+33) (pDecode := b+34) (pDigit := b+35) (pDiv := b+36)
      (pMod := b+37) (pQuot := b+38) (pMerge := b+40) (pLinkRow := b+41) (pRecord := b+42)
      (pChildren := b+43) (pChild := b+44) (pKey := b+45) (pCompact := b+46) (pPair := b+47)
      (pPack := b+48) (pLinks := b+49) (pRankLookup := b+50) (pRank := b+39)
      sites cap fn (h2q3k1lPStage b) (h2q3k1lPPacked b) (h2q3k1lPLayer b)
      (h2q3k1lPGuard b) (h2q3k1lPJob b) (h2q3k1lPFiber b) (h2q3k1lPCoord b) (b+21) (b+22)
      hCode.hRun hCode.hLimit hCode.hNormal hCode.hOpposite hCode.hNormalSlab hCode.hOppositeSlab hCode.hNormalRow hCode.hOppositeRow hCode.hStageCode hCode.hPackedCode hCode.hLayerCode hCode.hGuardCode hCode.hJobCode hCode.hFiberCode hCode.hCoordCode hCode.hTilePack hCode.hFill hCode.hPlan hCode.hRow hCode.hRanked hCode.hMark hCode.hMap hCode.hClass hCode.hTest hCode.hPointer hCode.hl hCode.hLookup hCode.hs hCode.hd hCode.hDecode hCode.hDigit hCode.hDiv hCode.hm hCode.hq hCode.hMerge hCode.hLinkRow hCode.hRecord hCode.hChildren hCode.hChild hCode.hKey hCode.hCompact hCode.hPair hCode.hPack hCode.hLinks hCode.hRankLookup
      hDepth hSlot hPowers hLevels hBinary hFit hPowSearch hPlaces2 hPlaces4 hRadix2 hRadix4 hPlace2Word hPlace4Word hRadixWord hPow hRegion hPlaces2Fit hPlaces4Fit hMaskTapeFit hLabelTapeFit hDecoded hMaskPowers hLabelsPowers hMaskPlaces2 hMaskPlaces4 hLabelsPlaces4 hLabelsMask hDecodedMask hDecodedLabels hData2 hData4 hSlotPow hSlotP2 hSlotP4 hMask hDigits hKeys hDst hSmall hMaskCap hLabelCap hSep hMaskRaw hDigitsRaw hKeysRaw hKeysMask hKeysDigits hDstKeys hDstRaw hOff hDstOff hMaskOff hDigitsOff hKeysOff hRawOff hMaskTapeOff hLabelTapeOff hSlotOff hOffsets hFiberLimits hOutputLimits hCtx hCut hLimitApart hContext
    dsimp only at hInit
    obtain ⟨final, hIx, hSp⟩ := hInit raw B hB hRaw hBW hArenaE hMarksE hMapsE hExpE hRM hRP hMP hER hEM hEP hEC hEA hPA hScratchPlan hScratch hStatic hLimitKeep hV4 hBits hArena rA rO rPl rPb r2 r4 rC hExec
    exact ⟨final, hIx, hIx.keeps, hSp⟩
  · rintro ret μ' r' ⟨⟨hr0, hv, hk⟩, hsub, hsp⟩
    refine ⟨⟨hr0, hv, fun y hy => hk y ?_ ?_ ?_ ?_⟩, hsub, hsp⟩ 
    · unfold Outside; omega
    · intro hs; unfold Outside at hs; omega
    · unfold Outside; omega
    · unfold Outside; omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the adapter on a generic layout

`h2q3k1l_ad_sweep`: the adapter at `b+56`, with the legacy entry run (`h2q3k1l_sw_run`) after the
prefix. Everything is over an abstract site family; the specialization is in `SwSpec`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The registers of the prefix as the arguments of the legacy entry. -/
theorem h2q3k1l_ad_vals (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) (hside : side ≤ 1) :
    (h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r)).ρ)).map
      (fun z : ℕ => (z : ℤ)) =
    selectorHighDictionaryScheduleArgs S cnt (S+2) (2^S) off (h2q3k1lPw w S) w (h2q3k1lP2 w)
      (h2q3k1lP4 w S) (h2q3k1lFr w S cnt) (2*S+1) (h2q3k1lMt w S) (h2q3k1lLt w S)
      (h2q3k1lDec w S) (h2q3k1lMask w S) (h2q3k1lDig w S) (w+3) (h2q3k1bArena w S)
      (h2q3k1lFl w S) (h2q3k1lRows w S cnt) (h2q3k1lOl w S) (h2q3k1lMarks w S cnt)
      (h2q3k1lMaps w S cnt) (h2q3k1lExp w S cnt) (w+1) (S/2) ++ [((1-side : ℕ) : ℤ)] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23⟩ := h2q3k1lAd_regs b S cnt off w r0 rw dsc side μ r hm1 hm2 hm3 hm4 hm5
  simp only [h2q3k1lAdArgs, selectorHighDictionaryScheduleArgs, List.map_cons, List.map_nil, slEv,
    a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23, List.cons_append, List.nil_append]
  rw [show S+S+1 = 2*S+1 by omega]

open Classical in
/-- The adapter on a generic layout. -/
theorem h2q3k1l_ad_sweep {G : Type} {n : ℕ} {lim : Limits} {P : Program} {d b : ℕ} {μ : ℕ → ℤ}
    {live : Set ℤ} (sites : G → Finset (Fin n)) (cap : G → ℕ) (fn : Bool) {r0 rw dsc off w L : ℕ}
    (hI : Installed P b (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf)) (hStd : Std lim)
    (hDepth : d+13 < lim.depth) (hW : (2 : ℤ)^(7*n+5) ≤ lim.word) (hL : n = 2*L)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = n)
    (hm4 : μ (r0+6) = (∑ code, alignedMaskBlockSize sites cap code : ℕ)) (hm5 : μ (r0+4) = off)
    (l1 : (r0 : ℤ)+1 ∈ live) (l2 : (rw : ℤ)+2 ∈ live) (l3 : (dsc : ℤ) ∈ live)
    (l4 : (r0 : ℤ)+6 ∈ live) (l5 : (r0 : ℤ)+4 ∈ live)
    (s1 : r0+1 < lim.space) (s2 : rw+2 < lim.space) (s3 : dsc < lim.space)
    (s4 : r0+6 < lim.space) (s5 : r0+4 < lim.space)
    (hspace : h2q3k1lFr w n (∑ code, alignedMaskBlockSize sites cap code)+(2*n+4) ≤ lim.space)
    (hoff : off+(2^Fintype.card (Fin n)+1) ≤ w) (hr0 : r0+6 ≤ w) (hrw : rw+2 ≤ w) (hdsc : dsc ≤ w)
    (hOffsets : ∀ code : Fin (2^Fintype.card (Fin n)+1), μ (off+code.val) =
      ((alignedBlockOffsets (alignedMaskBlockSize sites cap)).get code : ℤ))
    (raw : (∀ i : Fin n, Fin (selectorHighDictionaryRawRadix (if i.val < L then fn else !fn))) → ℤ)
    (B : ℤ) (hB : 0 ≤ B) (hRaw : ∀ u, |raw u| ≤ B) (hBW : B*3^(n+1) ≤ lim.word)
    (hArena : ∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code), μ (h2q3k1bArena w n+j.val) =
      selectorHighDictionaryStageValue sites cap (fun i : Fin n => if i.val < L then fn else !fn)
        raw 0 ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j))
    (rA : oracleLightDenseSpan live (h2q3k1bArena w n)
      ((∑ code, alignedMaskBlockSize sites cap code : ℕ) : ℤ))
    (rO : oracleLightDenseSpan live off ((2^Fintype.card (Fin n)+1 : ℕ) : ℤ)) :
    IMeets lim P (b+56) d [(r0 : ℤ), (((!fn).toNat : ℕ) : ℤ), (w : ℤ)] μ live
      (smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)+410+
        (selectorHighDictionaryOrientedLimitTablesTime n +
          selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) (n+2)
            (4^n) (2*n+1) + 60))
      (fun ret μ' r' => ((ret = 0 ∧
        (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
          μ' (h2q3k1bArena w n+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
            selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < L then fn else !fn)
              raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
        ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (h2q3k1bArena w n)
          ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
  have hsp := hStd.space_le
  have hw100 := hStd.const_le
  obtain ⟨nLev, nFit, nP2, nP4, nRad, nMask, nLab, nEm, nPow, nPow4⟩ := h2q3k1l_numfacts hStd hW
  have hlen : (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf).length = 58 := h2q3k1lSwLib_length _ _ _
  have hP56 : P[b+56]? = some (h2q3k1lAd b) := hI 56 (by omega)
  have hP57 : P[b+57]? = some h2q3k1lHalf := hI 57 (by omega)
  have hPm : P[b+53]? = some powTableBody := hI 53 (by omega)
  have hside1 : (!fn).toNat ≤ 1 := by cases fn <;> decide
  have hsq : (n+8)*(n+8) = n*n+16*n+64 := by ring
  have hsp2 := hspace
  simp only [h2q3k1lFr, h2q3k1lExp, h2q3k1lMaps, h2q3k1lMarks, h2q3k1lRows, h2q3k1bArena,
    h2q3k1lSq, pow_two] at hsp2
  obtain ⟨B0, hB0def⟩ : ∃ B0 : ℕ, B0 = lim.word.toNat := ⟨_, rfl⟩
  have hB0 : (B0 : ℤ) ≤ lim.word := by omega
  have hsB : lim.space ≤ B0 := by omega
  have hpre := h2q3k1lAd_ok (lim := lim) (P := P) (d := d) (b := b) (B := B0) (S := n) (L := L)
    (cnt := ∑ code, alignedMaskBlockSize sites cap code) (off := off) (w := w) (r0 := r0) (rw := rw)
    (dsc := dsc) (side := (!fn).toNat) (μ := μ) (r := live) hm1 hm2 hm3 hm4 hm5 hL hB0 hsp
    (by omega) l1 l2 l3 l4 l5 s1 s2 s3 s4 s5 (b1 := by omega) (b2 := by omega)
    (hfit := by omega) (h5c := by omega) (hcs := by omega) (hS8 := by omega) (h16 := by omega)
    (hfs := by omega) (hPm := hPm) (hPh := hP57)
    (hpow2 := fun j hj => nPow j (by omega)) (hpow4 := fun j hj => nPow4 j (by omega))
    (hpow2' := fun j hj => nPow j (by omega)) (hSw := by have := nPow n (by omega); simpa using this.trans' (by exact_mod_cast Nat.lt_two_pow_self.le))
    (hBL := by omega)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19,
    a20, a21, a22, a23⟩ := h2q3k1lAd_regs b n (∑ code, alignedMaskBlockSize sites cap code) off w r0
      rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := h2q3k1lAd_mem b n (∑ code, alignedMaskBlockSize sites cap code)
    off w r0 rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  have hlive := h2q3k1lAd_live b n (∑ code, alignedMaskBlockSize sites cap code)
    off w r0 rw dsc (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5
  have hargs : ∀ e ∈ h2q3k1lAdArgs, slRok (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
      (m3init [r0, (!fn).toNat, w] μ live)).ρ B0 e := by
    intro e he
    simp only [h2q3k1lAdArgs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [slRok, slEv, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16,
      a17, a18, a19, a20, a21, a22, a23, h2q3k1lP2, h2q3k1lP4, h2q3k1lPw, h2q3k1lMt,
      h2q3k1lLt, h2q3k1lDec, h2q3k1lMask, h2q3k1lDig, h2q3k1lFl, h2q3k1lOl, h2q3k1bArena,
      h2q3k1lRows, h2q3k1lMarks, h2q3k1lMaps, h2q3k1lExp, h2q3k1lFr, h2q3k1lSq] <;>
    first | omega | skip
  have hnn : ∀ i < n, True := fun _ _ => trivial
  have hv := h2q3k1l_ad_vals b n (∑ code, alignedMaskBlockSize sites cap code) off w r0 rw dsc
    (!fn).toNat μ live hm1 hm2 hm3 hm4 hm5 hside1
  have hHalf : n/2 = L := by omega
  have hOne : (1 - (!fn).toNat : ℕ) = fn.toNat := by cases fn <;> rfl
  rw [hHalf, hOne] at hv
  have hEntry : ∀ r', (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).r ⊆ r' →
      IMeets lim P (h2q3k1lPEntry b fn) (d+1)
        ((h2q3k1lAdArgs.map (slEv (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
          (m3init [r0, (!fn).toNat, w] μ live)).ρ)).map (fun z : ℕ => (z : ℤ)))
        (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).μ r'
        (selectorHighDictionaryOrientedLimitTablesTime n +
          selectorHighDictionaryScheduleTime n (∑ code, alignedMaskBlockSize sites cap code) (n+2)
            (4^n) (2*n+1) + 60)
        (fun ret μ' r'' => ((ret = 0 ∧
          (∀ j : Fin (∑ code, alignedMaskBlockSize sites cap code),
            μ' (h2q3k1bArena w n+(∑ code, alignedMaskBlockSize sites cap code)*n+j.val) =
              selectorHighDictionaryCanonicalValue (fun i : Fin n => if i.val < L then fn else !fn)
                raw Finset.univ ((alignedCappedBaseOffsetRank sites cap (alignedBlockOffsets _) rfl).symm j).val) ∧
          ∀ y, y < w → μ' y = μ y) ∧ live ⊆ r'' ∧
          oracleLightDenseSpan r'' (h2q3k1bArena w n)
            ((∑ code, alignedMaskBlockSize sites cap code)*(n+1) : ℕ))) := by
    intro r' hr'
    rw [hv]
    have hpw : ∀ i < 2*n+2, (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).μ (h2q3k1lPw w n+i) = ((2^i : ℕ) : ℤ) := c4
    have hls : live ⊆ (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).r := by
      rw [hlive]; intro z hz; exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl hz))))
    have hLr : live ⊆ r' := hls.trans hr'
    have hsub : ∀ z, (z < w ∨ w+13+4*n ≤ z) → (smRun (h2q3k1lE b) (h2q3k1lAdSm b)
        (m3init [r0, (!fn).toNat, w] μ live)).μ z = μ z := c1
    have hAr : w+13+4*n ≤ h2q3k1bArena w n := by
      simp only [h2q3k1bArena, pow_two]; omega
    have h := h2q3k1l_sw_run (lim := lim) (P := P) (d := d+1) (b := b)
      (μ := (smRun (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, (!fn).toNat, w] μ live)).μ)
      (live := r') (ad := h2q3k1lAd b) (hf := h2q3k1lHalf) sites cap fn
      (offsets := off) (cut := L) (levels := n+2) (bits := 2*n+1) (V := 4^n) (slot := w)
      (ctx := w+1) (keys := w+3) (p2 := h2q3k1lP2 w) (p4 := h2q3k1lP4 w n)
      (powers := h2q3k1lPw w n) (maskTape := h2q3k1lMt w n) (labelTape := h2q3k1lLt w n)
      (decoded := h2q3k1lDec w n) (mask := h2q3k1lMask w n) (digits := h2q3k1lDig w n)
      (fiberLimits := h2q3k1lFl w n) (outputLimits := h2q3k1lOl w n) (arena := h2q3k1bArena w n)
      (rows := h2q3k1lRows w n (∑ code, alignedMaskBlockSize sites cap code))
      (marks := h2q3k1lMarks w n (∑ code, alignedMaskBlockSize sites cap code))
      (maps := h2q3k1lMaps w n (∑ code, alignedMaskBlockSize sites cap code))
      (expanded := h2q3k1lExp w n (∑ code, alignedMaskBlockSize sites cap code))
      (fr := h2q3k1lFr w n (∑ code, alignedMaskBlockSize sites cap code)) (w := w)
      hI hStd (by omega) hW (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by simp only [h2q3k1lOl, h2q3k1lFl, h2q3k1lDig, h2q3k1lMask, h2q3k1lDec, h2q3k1lLt,
          h2q3k1lMt, h2q3k1lPw, h2q3k1lP4, h2q3k1lP2, h2q3k1bArena, h2q3k1lSq]; omega)
      rfl rfl rfl rfl rfl hspace hoff
      (hOffsets := fun code => by
        rw [hsub _ (Or.inl (by have := code.2; simp only [Fintype.card_fin] at this ⊢; omega))]
        exact hOffsets code)
      (hPw := fun i hi => by
        rw [length_powList] at hi; rw [c4 i hi]; simp [powList])
      (hP2 := fun i hi => by
        rw [length_powList] at hi; rw [c2 i hi]; simp [powList])
      (hP4 := fun i hi => by
        rw [length_powList] at hi; rw [c3 i hi]; simp [powList])
      (hContext := ⟨c5, c6⟩) (raw := raw) (B := B) (hB := hB) (hRaw := hRaw)
      (hBW := hBW)
      (hArena := fun j => by
        rw [hsub _ (Or.inr (by omega))]; exact hArena j)
      (rA := fun i h0 h1 => hr' (hls (rA i h0 h1)))
      (rO := fun i h0 h1 => hr' (hls (rO i h0 h1)))
      (rPl := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))
      (rPb := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))
      (r2 := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩))))))
      (r4 := fun i h0 h1 => hr' (by
        rw [hlive]
        refine Or.inr (Or.inr (Or.inl (Or.inr ⟨by omega, by push_cast at h1 ⊢; omega⟩)))))
      (rC := fun i h0 h1 => by
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · rw [show ((w+1:ℕ):ℤ)+0 = ((w+1:ℕ):ℤ) by ring]
          exact hr' (by rw [hlive]; exact Or.inr (Or.inl rfl))
        · rw [show ((w+1:ℕ):ℤ)+1 = ((w+2:ℕ):ℤ) by push_cast; ring]
          exact hr' (by rw [hlive]; exact Or.inl rfl))
    simp only [Fintype.card_fin] at h
    refine h.mono le_rfl ?_
    rintro ret μ' r'' ⟨⟨h1, h2, h3⟩, h4, h5⟩
    exact ⟨⟨h1, h2, fun y hy => (h3 y hy).trans (hsub y (Or.inl hy))⟩, hLr.trans h4, h5⟩
  refine h2q3k1l_ad_imeets hP56 hB0 (by omega) (by omega) hpre hargs ?_ ?_
  · intro h r' hr'
    cases fn
    · exact hEntry r' hr'
    · exact absurd (h.symm.trans a1) (by decide)
  · intro h r' hr'
    cases fn
    · exact absurd (a1.trans rfl) h
    · exact hEntry r' hr'

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`, sweep: the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The cost of the adapter prefix. -/
theorem h2q3k1lAd_cost (b S cnt off w r0 rw dsc side : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (hm1 : μ (r0+1) = rw) (hm2 : μ (rw+2) = dsc) (hm3 : μ dsc = S) (hm4 : μ (r0+6) = cnt)
    (hm5 : μ (r0+4) = off) :
    smCost (h2q3k1lE b) (h2q3k1lAdSm b) (m3init [r0, side, w] μ r) ≤ 100*S+1000 := by
  simp [h2q3k1lAdSm, smCost, Sm.cost, smRun, Sm.step, slEv, m3init, Function.update_apply,
    h2q3k1lE_O, h2q3k1lE_Mf, h2q3k1lE, hm1, hm2, hm3, hm4, hm5, Expr.cost, powTableTime]
  omega

/-- The clock of the sweep. -/
theorem h2q3k1l_clock (n cnt P : ℕ) (hP : P ≤ 100*n+1000) :
    P+410+(selectorHighDictionaryOrientedLimitTablesTime n +
      selectorHighDictionaryScheduleTime n cnt (n+2) (4^n) (2*n+1) + 60) ≤
      20000*((cnt+1)*(n+1)^4) := by
  rw [selectorHighDictionaryScheduleTime_eq]
  have hlog := h2q3k1l_log n
  unfold selectorHighDictionaryOrientedLimitTablesTime selectorHighDictionaryLimitTablesTime
    selectorHighDictionaryLimitSlabTime selectorHighDictionaryLimitRowTime
  have h1 : n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n, pow_pos (Nat.succ_pos n) 4, Nat.le_self_pow (by norm_num : 4 ≠ 0) (n+1)]
  have h2 : n*n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n]
  have h3 : n*n*n ≤ (n+1)^4 := by nlinarith [Nat.zero_le n]
  have h0 : 1 ≤ (n+1)^4 := Nat.one_le_pow _ _ (by omega)
  have hl : 172*Nat.log 2 (4^n+1) ≤ 172*(2*n+1) := Nat.mul_le_mul_left _ hlog
  have e1 : n*(cnt*(n*(172*Nat.log 2 (4^n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 ≤
      n*(cnt*(n*(172*(2*n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 := by gcongr
  have e2 : n*(cnt*(n*(172*(2*n+1)+116*(2*n+1)+1510)+70*(n+2)+2455)+275)+20 =
      cnt*(576*(n*n*n)+1868*(n*n)+2595*n)+275*n+20 := by ring
  have e3 : cnt*(576*(n*n*n)+1868*(n*n)+2595*n) ≤ cnt*(5039*(n+1)^4) := by
    apply Nat.mul_le_mul_left; omega
  have e4 : 20000*((cnt+1)*(n+1)^4) = 20000*(cnt*(n+1)^4)+20000*(n+1)^4 := by ring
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
# H2 / Q3, bank fill F1b `dict`, sweep: the specification from the record

`h2q3k1bl_sweep_spec`: the sweep spec for the installed library, by the adapter under restricted
limits and the restriction tool.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem h2q3k1bl_fit (S cnt : ℕ) : 16*((S+8)^2)+cnt*(S+1)+12*cnt+(2*S+4) ≤
    64*(cnt+1)*(S+8)^2+4096*(S+8)^2 := by
  have e1 : (S+8)^2 = S^2+16*S+64 := by ring
  have h1 : S+1 ≤ (S+8)^2 := by omega
  have h2 : 12 ≤ (S+8)^2 := by omega
  have h3 : 2*S+4 ≤ (S+8)^2 := by omega
  have h4 : cnt*(S+1) ≤ cnt*(S+8)^2 := Nat.mul_le_mul_left _ h1
  have h5 : 12*cnt ≤ (S+8)^2*cnt := Nat.mul_le_mul_right _ h2
  have h6 : 64 ≤ (S+8)^2 := by omega
  linarith only [h3,h4,h5,h6,Nat.zero_le (cnt*(S+8)^2)]

open Classical in
theorem h2q3k1bl_sweep_spec (Q : H2MDictReq) (ps : PlanStage) (A : H2Q3K1bAddr) (P : Program)
    (b : ℕ) (hA : A.sweep = b+56)
    (hI : Installed P b (h2q3k1lSwLib b (h2q3k1lAd b) h2q3k1lHalf)) :
    H2Q3K1bSweepSpec Q ps 20000 A P := by
  intro lim d x _ hp hn source plan bb hbb mem₀ mem live₀ live o right operand B w hRec hStd hd hOp
    hBW hfr hws hW hmem hlive hspan hvals
  obtain ⟨f1, f2, f3, f4, f5, g1, g2, g3, l1, l2, l3, l4, l5, hoffle, hoffsp, hoffval, hs1, hsp4,
    hcnt, hmono, hpos⟩ := h2q3k1bl_rec_facts hRec
  have hWord : (2 : ℤ)^(7*h2QSites x hp+5) ≤ lim.word := by
    have := h2q3kw_pow_le_W x hp hs1 hsp4
    exact (by exact_mod_cast this : (2 : ℤ)^(7*h2QSites x hp+5) ≤ (h2Q3KW x : ℤ)).trans hW
  have hv : ∀ z < w, mem z = mem₀ z := hmem
  have hcnt' : (∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code) = o.D.count := hcnt
  have hSL : h2QSites x hp = 2*(mid x hp+outer x hp) := by simp only [h2QSites]; omega
  have hspw : (lim.space : ℤ) ≤ lim.word := hStd.space_le
  have hStd' : Std (h2Q3KLim lim (w+h2Q3KColWs o.D)) :=
    ⟨by
      show (((w+h2Q3KColWs o.D : ℕ)) : ℤ) ≤ lim.word
      exact (by exact_mod_cast hws : ((w+h2Q3KColWs o.D : ℕ) : ℤ) ≤ lim.space).trans hspw,
     hStd.const_le⟩
  have hfit := h2q3k1bl_fit (h2QSites x hp) o.D.count
  have hm1 : mem (o.r₀+1) = o.rw := by rw [hv _ (by omega)]; exact f1
  have hm2 : mem (o.rw+2) = o.dsc := by rw [hv _ (by omega)]; exact f2
  have hm3 : mem o.dsc = h2QSites x hp := by rw [hv _ (by omega)]; exact f3
  have hm4 : mem (o.r₀+6) = ((∑ code, alignedMaskBlockSize (h2Q3KTSites o.D o.e) o.D.cap code : ℕ) : ℤ) := by
    rw [hv _ (by omega)]; exact f4
  have hm5 : mem (o.r₀+4) = o.offT := by rw [hv _ (by omega)]; exact f5
  have hlsp : (h2Q3KLim lim (w+h2Q3KColWs o.D)).space = w+h2Q3KColWs o.D := rfl
  have h := h2q3k1l_ad_sweep (lim := h2Q3KLim lim (w+h2Q3KColWs o.D)) (P := P) (d := d) (b := b)
    (μ := mem) (live := live) (h2Q3KTSites o.D o.e) o.D.cap (!right) (r0 := o.r₀) (rw := o.rw)
    (dsc := o.dsc) (off := o.offT) (w := w) (L := mid x hp+outer x hp) hI hStd' (by simp only [h2Q3KLim]; omega)
    (by exact hWord) hSL hm1 hm2 hm3 hm4 hm5
    (by have := hlive l1; push_cast at this; exact this)
    (by have := hlive l2; push_cast at this; exact this) (hlive l3)
    (by have := hlive l4; push_cast at this; exact this)
    (by have := hlive l5; push_cast at this; exact this)
    (by rw [hlsp]; omega) (by rw [hlsp]; omega) (by rw [hlsp]; omega) (by rw [hlsp]; omega)
    (by rw [hlsp]; omega)
    (by rw [hlsp, hcnt']; simp only [h2q3k1lFr, h2q3k1lExp, h2q3k1lMaps, h2q3k1lMarks, h2q3k1lRows,
          h2q3k1bArena, pow_two]; unfold h2Q3KColWs; simp only [pow_two] at hfit ⊢; omega)
    (by simp only [Fintype.card_fin]; omega) (by omega) (by omega) (by omega)
    (fun code => by
      rw [hv _ (by have := code.2; simp only [Fintype.card_fin] at this; omega)]
      exact hoffval code)
    (h2q3k1bRaw right operand) (B : ℤ) (by positivity) (fun u => hOp _)
    (by
      have h3 : B*3^(h2QSites x hp+1) ≤ (B+1)*16^(h2QSites x hp+1) :=
        Nat.mul_le_mul (Nat.le_succ B) (Nat.pow_le_pow_left (by norm_num) _)
      exact (by exact_mod_cast h3 : ((B : ℤ))*3^(h2QSites x hp+1) ≤ (((B+1)*16^(h2QSites x hp+1) : ℕ) : ℤ)).trans hBW)
    (fun j => hvals j)
    (fun i h0 h1 => hspan i h0 h1)
    (fun i h0 h1 => hlive (hoffsp i h0 (by simpa using h1)))
  have hT := h2q3k1l_clock (h2QSites x hp) o.D.count _ (h2q3k1lAd_cost b (h2QSites x hp) _ o.offT w o.r₀ o.rw o.dsc
    (!(!right)).toNat mem live hm1 hm2 hm3 (by rw [hm4]) hm5)
  rw [← hA] at h
  have e : (((!(!right)).toNat : ℕ) : ℤ) = if right then 1 else 0 := by cases right <;> rfl
  rw [e] at h
  refine (h2Q3K_imeets_restrict hws h).mono ?_ ?_
  · rw [hcnt']; exact hT
  · rintro ret μ' r' ⟨⟨⟨-, hv, hf⟩, hl, hs⟩, hout⟩
    have hN : (fun i : Fin (mid x hp + outer x hp + (mid x hp + outer x hp)) =>
        if (i : ℕ) < mid x hp + outer x hp then !right else !!right) =
        selectorHighDictionaryHalfNormal (mid x hp + outer x hp) !right := by
      funext i
      simp only [selectorHighDictionaryHalfNormal, selectorHighDictionaryLimitNormal]
    refine ⟨fun y hy => ?_, hl, ?_, fun j => ?_⟩
    · rcases hy with hy | hy
      · exact hf y hy
      · exact hout y hy
    · intro i h0 h1
      have h2 := hs ((h2Q3KTCount o.D o.e : ℕ) * (h2QSites x hp : ℕ) + i) (by positivity) (by
        simp only [h2Q3KTCount] at h1 ⊢; push_cast at h1 ⊢; nlinarith)
      rw [add_assoc]
      exact h2
    · have := hv j
      convert this using 3
      all_goals rfl


/-- (K1b-b) The sweep sub-part. -/
theorem h2Q3K1b_sweep_done : stub_pi% @h2Q3K1b_sweep.stmt := by
  intro Q ps
  refine ⟨20000, ⟨{ lib := fun A => h2q3k1lSwLib (A.sweep-56) (h2q3k1lAd (A.sweep-56)) h2q3k1lHalf
                    len := 58
                    hlen := fun A => h2q3k1lSwLib_length _ _ _
                    ent := ![56]
                    spec := ?_ }⟩⟩
  intro A P base hown hI _
  have hb : A.sweep = base + 56 := by simpa using hown 0
  have hb' : A.sweep - 56 = base := by omega
  rw [hb'] at hI
  exact h2q3k1bl_sweep_spec Q ps A P base hb hI

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank fill F1b `dict`: proof of `h2Q3K1b_top`

The top body from the two sub-specs: seed call, sweep call, copy tail.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- A call of register arguments, from an `IMeets` of the callee. -/
theorem h2q3k1bl_call {lim : Limits} {P : Program} {d p x : ℕ} {σ : State} {r : Set ℤ} {T' : ℕ}
    {args : List Expr} {vals : List ℤ} {R : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hp : IMeets lim P p (d+1) vals σ.mem r T' R) (hreg : ∀ e ∈ args, ∃ i, e = v i)
    (hv : args.map (·.val σ) = vals) (hd : d < lim.depth) :
    IEnds lim P d (.call p args x) σ r ((args.map Expr.cost).sum+2+T') fun σ' r' =>
      (∀ y, y ≠ x → σ'.loc y = σ.loc y) ∧ ∃ ret, R ret σ'.mem r' := by
  refine IEnds.call hp (fun e he => ?_) hv (fun e he => ?_) hd le_rfl ?_
  · obtain ⟨i, rfl⟩ := hreg e he; trivial
  · obtain ⟨i, rfl⟩ := hreg e he; trivial
  · intro ret μ' r' hR
    exact ⟨fun y hy => by simp [Function.update_apply, hy], ret, hR⟩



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

/-- The time of one site. -/
def h5SiteT (mS F T0 : ℕ) : ℕ :=
  40 + ((F-1)*(4+(80*(mS+1)+40*(Nat.log 2 (T0+1)+2)+500)) + 4)

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The loop over the sites. -/
theorem h5_sites {dv tc Bw S F T0 M mS out τ : ℕ} (hne : tc ≠ dv) (t0 : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (q0 : t0.ρ 0 = S) (q1 : t0.ρ 1 = F) (q2 : t0.ρ 2 = τ) (q3 : t0.ρ 3 = out) (q4 : t0.ρ 4 = M)
    (q7 : t0.ρ 7 = mS) (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hT0 : h2q3gTc S F ≤ T0) (hm1 : S < 2^mS) (hm2 : 2^mS ≤ 2*(S+1))
    (hsp : M+8*F ≤ lim.space) (hMB : M+8*F ≤ Bw) (hW : 8*(T0+1)*(S+1)*(F+1) ≤ Bw)
    (hok : h5Ok M t0.μ t0.r S F 0) (hoM : out+S ≤ M) (hout : out+S ≤ Bw) (hos : out+S ≤ lim.space)
    (r0 : Set ℤ) (hr0 : t0.r ⊆ r0) :
    IEnds lim P d (.for 8 (v 0) (h5SiteBody dv)) t0.σ r0 (S*(h5SiteT mS F T0+8)+6)
      (fun σ' r' => ∃ t : SlSt, σ' = t.σ ∧ t.r ⊆ r' ∧ t0.r ⊆ t.r ∧
        (∀ i < S, ((out+i : ℕ) : ℤ) ∈ t.r ∧ t.μ (out+i) = ((h2q3gRow F S τ i : ℕ) : ℤ)) ∧
        ∀ y, (y < out ∨ out+S ≤ y) → t.μ y = t0.μ y) := by
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hW
  let Pj : ℕ → SlSt → Prop := fun j t => t.ρ 0 = S ∧ t.ρ 1 = F ∧ t.ρ 2 = τ ∧ t.ρ 3 = out ∧
    t.ρ 4 = M ∧ t.ρ 7 = mS ∧ t0.r ⊆ t.r ∧ (∀ y, (y < out ∨ out+j ≤ y) → t.μ y = t0.μ y) ∧
    ∀ i < j, ((out+i : ℕ) : ℤ) ∈ t.r ∧ t.μ (out+i) = ((h2q3gRow F S τ i : ℕ) : ℤ)
  have hc : ((Expr.cost (v 0)) : ℕ) = 1 := by simp [Expr.cost]
  refine IEnds.forVar (hi := v 0) (fun j σ r => ∃ t : SlSt, σ = t.σ ∧ t.r ⊆ r ∧ Pj j t) S
    (fun _ => h5SiteT mS F T0) ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨{ t0 with ρ := Function.update t0.ρ 8 0 }, ?_, hr0, ?_⟩
    · simp only [SlSt.σ]; congr 1; funext y; by_cases h : y = 8 <;> simp [Function.update_apply, h]
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, le_rfl, fun y _ => rfl, fun i hi => absurd hi (by omega)⟩ <;>
        simp [Function.update_apply, q0, q1, q2, q3, q4, q7]
  · rintro j σ r hj hcnt ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    have t8 : t.ρ 8 = j := by simpa [SlSt.σ] using hcnt
    have hokt : h5Ok M t.μ t.r S F 0 :=
      h5Ok_congr F M S 0 t0.μ t.μ t0.r t.r p5 (fun y h1 h2 => p6 y (Or.inr (by omega))) hok
    have hsite := h5_site (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S)
      (F := F) (T0 := T0) (M := M) (mS := mS) (out := out) (τ := τ) (i := j) hne t hS hdv hd hB
      p0 p1 p2 p3 p4 p7 t8 hj hF1 hτ hT0 hm1 hm2 hsp hMB hW hokt hout hos r htr
    refine hsite.mono (by unfold h5SiteT; omega) ?_
    rintro σ' r' ⟨t', rfl, hr', tμ, tr, tρ⟩
    refine ⟨?_, { t' with ρ := Function.update t'.ρ 8 (j+1) }, ?_, ?_, ?_⟩
    · simpa [SlSt.σ, tρ 8 (by omega), t8] using rfl
    · simp only [SlSt.σ]; congr 1; funext y; by_cases h : y = 8 <;> simp [Function.update_apply, h]
    · show t'.r ⊆ r'; rw [tr]; exact hr'
    · refine ⟨by simp [Function.update_apply, tρ 0 (by omega), p0], by simp [Function.update_apply, tρ 1 (by omega), p1],
        by simp [Function.update_apply, tρ 2 (by omega), p2], by simp [Function.update_apply, tρ 3 (by omega), p3],
        by simp [Function.update_apply, tρ 4 (by omega), p4], by simp [Function.update_apply, tρ 7 (by omega), p7],
        ?_, ?_, ?_⟩
      · simp only []; rw [tr]; exact p5.trans (Set.subset_insert _ _)
      · intro y hy
        simp only []; rw [tμ, Function.update_apply, if_neg (by omega)]
        exact p6 y (by omega)
      · intro i hi
        simp only []
        rw [tr, tμ]
        by_cases hij : i = j
        · subst hij; simp
        · refine ⟨Set.mem_insert_of_mem _ (p8 i (by omega)).1, ?_⟩
          rw [Function.update_apply, if_neg (by omega)]; exact (p8 i (by omega)).2
  · rintro σ r hσ ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    exact ⟨t, rfl, htr, p5, p8, fun y hy => p6 y hy⟩
  · rintro j σ r hj hcnt ⟨t, rfl, htr, p0, p1, p2, p3, p4, p7, p5, p6, p8⟩
    have := slEsr (r := r) (lim := lim) (σ := t.σ) (ρ := t.ρ) (B := Bw) (fun x => rfl) hB (v 0) trivial
    simp only [slEv, p0] at this
    exact this
  · have : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast bS) hB
    exact this
  · rw [Finset.sum_const, Finset.card_range, hc]
    simp only [smul_eq_mul]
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

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The row body for `S ≥ 1`: `mS`, the memo (`tcm`), then the sites. -/
def h5RowRest (dv tc : ℕ) : Stmt :=
  h2q3gkLog 5 6 0 ;; (smStmt [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] ;;
    .for 8 (v 0) (h5SiteBody dv))

/-- The row body. -/
def h5RowBody (dv tc : ℕ) : Stmt := .ite (v 0 <' k 1) .skip (h5RowRest dv tc)

/-- The clock of the row body. -/
def h5RowT (S F : ℕ) : ℕ :=
  100 + 20*Nat.log 2 (S+1) + h2q3gkV (h5Y (Nat.log 2 S + 1) S F) F +
    S*(h5SiteT (Nat.log 2 S + 1) F (h2q3gTc S F) + 8) + 6

/-- The postcondition of the row. -/
def H5RowPost (S F τ out w : ℕ) (μ μ' : ℕ → ℤ) (live r' : Set ℤ) : Prop :=
  SameOn (fun y => (y < out ∨ out+S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y)) μ μ' ∧ live ⊆ r' ∧
    oracleLightDenseSpan r' out S ∧ ∀ i < S, μ' (out+i) = (h2q3gRow F S τ i : ℤ)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_row_big {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h5Body dv tc)) (hS : Std lim)
    (S F τ out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hd : d+8+F ≤ lim.depth) (hS1 : 1 ≤ S)
    (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hw : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hos : out+S ≤ w)
    (hsp : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h5RowRest dv tc) ⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      (h5RowT S F - 4)
      fun σ' r' => H5RowPost S F τ out w μ σ'.mem live r' := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  obtain ⟨Bw, hBwdef⟩ : ∃ Bw, Bw = lim.word.toNat := ⟨_, rfl⟩
  have hwd0 : (0 : ℤ) ≤ lim.word := by linarith
  have hwB : (Bw : ℤ) ≤ lim.word := by rw [hBwdef]; exact le_of_eq (Int.toNat_of_nonneg hwd0)
  have hwn : 8*(h2q3gTc S F+1)*(S+1)*(F+1) ≤ Bw := by
    have : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact hw
    exact_mod_cast this
  have hspB : ∀ z : ℕ, z ≤ lim.space → z ≤ Bw := fun z hz => by
    have : ((z : ℕ) : ℤ) ≤ Bw := by
      rw [hBwdef, Int.toNat_of_nonneg hwd0]; exact le_trans (by exact_mod_cast hz) hsw
    exact_mod_cast this
  obtain ⟨bS, bT, bF, b8, bT8, bFS, bTS, bSF⟩ := h5_bounds hwn
  have h2S : 2*S+2 ≤ Bw := le_trans (by nlinarith) bSF
  have hRW : 8*(F+1) ≤ h2q3gRowWs S F := by
    unfold h2q3gRowWs
    have : 4*(S+1)*(F+1) ≥ 8*(F+1) := by nlinarith
    omega
  set s0 : SlSt := ⟨fun x => if x = 0 then S else if x = 1 then F else if x = 2 then τ
    else if x = 3 then out else if x = 4 then w else 0, μ, live⟩ with hs0
  have hfr : (⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x; rcases x with _ | _ | _ | _ | _ | x <;> simp [frame]
  rw [hfr]
  have hw1 : ((2*S+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2S) hwB
  have hl1 := h2q3gkLog_iends (P := P) (d := d) s0 (pw := 5) (lg := 6) (t := 0) (N := S)
    (by omega) (by omega) (by omega) (by simp [hs0]) hS1 hw1
  set s1 := h2q3gkLogSt s0 5 6 S with hs1
  have a0 : s1.ρ 0 = S := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a1 : s1.ρ 1 = F := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a2 : s1.ρ 2 = τ := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a3 : s1.ρ 3 = out := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a4 : s1.ρ 4 = w := by simp [hs1, h2q3gkLogSt, hs0, Function.update_apply]
  have a6 : s1.ρ 6 = Nat.log 2 S := by simp [hs1, h2q3gkLogSt]
  have m1 : s1.μ = μ := by simp [hs1, h2q3gkLogSt, hs0]
  have r1 : s1.r = live := by simp [hs1, h2q3gkLogSt, hs0]
  obtain ⟨mS, hmS⟩ : ∃ mS, mS = Nat.log 2 S + 1 := ⟨_, rfl⟩
  have hm1 : S < 2^mS := by rw [hmS]; exact Nat.lt_pow_succ_log_self (by norm_num) S
  have hm2 : 2^mS ≤ 2*(S+1) := by
    rw [hmS, pow_succ]; have := Nat.pow_log_le_self 2 (show S ≠ 0 by omega); omega
  have hsp8 : w+8*F ≤ lim.space := by omega
  have hmSB : mS ≤ Bw := by
    have := Nat.lt_two_pow_self (n := mS); omega
  have hok2 : smOk (h5E dv tc) lim P d Bw [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 := by
    have hcast : ((Nat.log 2 S : ℤ) + 1) = (mS : ℤ) := by rw [hmS]; push_cast; ring
    have hlg : Nat.log 2 S + 1 = mS := hmS.symm
    simp [smOk, Sm.ok, Sm.step, slRok, slEv, Function.update_apply, a0, a1, a4, a6, h5E, hne, hne.symm,
      hcast, hlg]
    refine ⟨⟨by omega, by omega⟩, by omega, h5Live_sub F w S 0 s1.r, fun r0 hr0 => ?_⟩
    have hm := h5_meets (lim := lim) (P := P) hne hdv htc hS F hF1 S 0 w mS S (d+1) s1.μ r0
      (by omega) le_rfl hm1 hm2 (by omega) hw
    refine hm.mono le_rfl ?_
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨h1, h2, (h5Live_mono F w S 0 _ _ hr0).trans h3⟩
  have hT : h5RowT S F = 100 + 20*Nat.log 2 (S+1) + h2q3gkV (h5Y mS S F) F +
      S*(h5SiteT mS F (h2q3gTc S F) + 8) + 6 := by unfold h5RowT; rw [← hmS]
  have hlgm : Nat.log 2 S ≤ Nat.log 2 (S+1) := Nat.log_mono_right (by omega)
  have hcost : smCost (h5E dv tc) [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 ≤
      h2q3gkV (h5Y mS S F) F + 20 := by
    have hlg : Nat.log 2 S + 1 = mS := hmS.symm
    simp [smCost, Sm.cost, Expr.cost, h5E, Sm.step, slEv, Function.update_apply, hne, hne.symm,
      a0, a1, a4, a6, hlg]
    omega
  refine IEnds.seq _ hl1 ?_ (by omega)
  rintro σ' r' ⟨rfl, hr0⟩
  refine IEnds.seq _ (smIEnds (h5E dv tc) hwB _ s1 r' (by rw [hr0, r1]) hok2) ?_ (by omega)
  rintro σ' r' ⟨rfl, hr'⟩
  set s2 := smRun (h5E dv tc) [.set 7 (v 6 +' k 1), .call tc [v 0, v 1, k 0, v 4, v 7] 9] s1 with hs2
  have hlg : Nat.log 2 S + 1 = mS := hmS.symm
  have b0 : s2.ρ 0 = S := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm]
  have b1 : s2.ρ 1 = F := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a1, a6, hne.symm]
  have b2 : s2.ρ 2 = τ := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a2, a6, hne.symm]
  have b3 : s2.ρ 3 = out := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a3, a6, hne.symm]
  have b4 : s2.ρ 4 = w := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a4, a6, hne.symm]
  have b7 : s2.ρ 7 = mS := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a6, hlg]
  have m2 : s2.μ = h5Fill w S F 0 μ := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm, m1]
  have hr2 : s2.r = h5Live w S F 0 live := by
    simp [hs2, smRun, Sm.step, slEv, h5E, Function.update_apply, a0, a1, a4, a6, hne.symm, r1]
  set t0 : SlSt := ⟨s2.ρ, s2.μ, r'⟩ with ht0
  have hok : h5Ok w t0.μ t0.r S F 0 := by
    have := h5Ok_fill F w S 0 μ live
    refine h5Ok_congr F w S 0 _ _ _ _ ?_ (fun y _ _ => by simp [ht0, m2]) this
    rw [← hr2]; exact hr'
  have hsites := h5_sites (lim := lim) (P := P) (d := d) (dv := dv) (tc := tc) (Bw := Bw) (S := S)
    (F := F) (T0 := h2q3gTc S F) (M := w) (mS := mS) (out := out) (τ := τ) hne t0 hS hdv
    (by omega) hwB b0 b1 b2 b3 b4 b7 hF1 hτ le_rfl hm1 hm2 hsp8 (hspB _ hsp8) hwn hok hos
    (hspB _ (by omega)) (by omega) r' le_rfl
  refine hsites.mono (by rw [hT]; unfold h5SiteT; omega) ?_
  rintro σ' r'' ⟨t, rfl, htr, hr0t, hrows, hfr⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    show t.μ b = μ b
    rw [hfr b hb.1, show t0.μ b = h5Fill w S F 0 μ b by simp [ht0, m2]]
    refine h5Fill_frame F w S 0 μ b ?_
    rcases hb.2 with h | h
    · left; omega
    · right; omega
  · refine (h5Live_sub F w S 0 live).trans ?_
    rw [← hr2]
    exact hr'.trans' (Set.Subset.refl _) |>.trans (hr0t.trans htr) |>.trans' (Set.Subset.refl _)
  · intro i hi0 hiS
    obtain ⟨j, rfl⟩ : ∃ j : ℕ, i = (j : ℤ) := ⟨i.toNat, by omega⟩
    have := (hrows j (by omega)).1
    exact htr (by simpa using this)
  · intro i hi
    exact (hrows i hi).2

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

theorem h5_cost_arith (F S l mS V lg : ℕ) (hF : 1 ≤ F) (h2 : 2 ≤ F → mS ≤ l+1) (hmS : mS ≤ S+1)
    (hlg : lg ≤ S+1) (hV : V ≤ 1000*(F+1)*(mS+l+2)) :
    100 + 20*lg + V + S*(40 + ((F-1)*(4+(80*(mS+1)+40*(l+2)+500)) + 4) + 8) + 6 ≤
      3000*((F+1)*(S+1)*(l+2)) := by
  have hP : 1 ≤ (F+1)*(S+1)*(l+2) := by
    have : 1 ≤ (F+1)*(S+1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.mul_pos this (by omega)
  have hA : (F-1)*(4+(80*(mS+1)+40*(l+2)+500)) ≤ F*(1000*(l+2)) := by
    by_cases h1 : F = 1
    · subst h1; simp
    · have := h2 (by omega)
      have h3 : 4+(80*(mS+1)+40*(l+2)+500) ≤ 1000*(l+2) := by omega
      exact Nat.mul_le_mul (by omega) h3
  have hB : S*(40 + ((F-1)*(4+(80*(mS+1)+40*(l+2)+500)) + 4) + 8) ≤ S*(52 + F*(1000*(l+2))) :=
    Nat.mul_le_mul_left _ (by omega)
  have hC : V ≤ 1500*((F+1)*(S+1)*(l+2)) := by
    have : mS+l+2 ≤ (S+1)*(l+3) := by nlinarith
    calc V ≤ 1000*(F+1)*(mS+l+2) := hV
      _ ≤ 1000*(F+1)*((S+1)*(l+3)) := Nat.mul_le_mul_left _ this
      _ ≤ 1500*((F+1)*(S+1)*(l+2)) := by nlinarith [Nat.zero_le ((F+1)*(S+1)), Nat.zero_le ((F+1)*(S+1)*l)]
  have hD : S*(52 + F*(1000*(l+2))) ≤ 1100*((F+1)*(S+1)*(l+2)) := by
    nlinarith [Nat.zero_le (S*F*l), Nat.zero_le (S*F), Nat.zero_le (S*l), Nat.zero_le (F*l), Nat.zero_le (S*F*(l+2))]
  have hE : 20*lg ≤ 20*((F+1)*(S+1)*(l+2)) := by
    have : S+1 ≤ (F+1)*(S+1)*(l+2) := by nlinarith [Nat.zero_le (F*(S+1)), Nat.zero_le ((F+1)*(S+1)*l)]
    omega
  linarith

theorem h5_row_cost {S F : ℕ} (hS : 1 ≤ S) (hF : 1 ≤ F) :
    h5RowT S F ≤ 3000*h2q3gRowTime S F (h2q3gTc S F) := by
  unfold h5RowT h5SiteT h2q3gRowTime
  refine h5_cost_arith F S (Nat.log 2 (h2q3gTc S F + 1)) (Nat.log 2 S + 1) _
    (Nat.log 2 (S+1)) hF ?_ ?_ ?_ ?_
  · intro h2
    have hT : S ≤ h2q3gTc S F := by
      have := h5_tc_facts (n := S) (F := F) h2 hS
      rw [this.1]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos this.2.1 this.2.2.1)
    have := Nat.log_mono_right (b := 2) (show S ≤ h2q3gTc S F + 1 by omega)
    omega
  · have := Nat.log_le_self 2 S; omega
  · have := Nat.log_le_self 2 (S+1); omega
  · refine (h2q3gkV_le _ _).trans (le_of_eq ?_)
    unfold h5Y
    ring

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

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h5_row_meets {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h5Body dv tc)) (hS : Std lim)
    (S F τ out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hd : d+8+F ≤ lim.depth)
    (hF1 : 1 ≤ F) (hτ : τ < h2q3gTc S F)
    (hw : ((8*(h2q3gTc S F+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hos : out+S ≤ w)
    (hsp : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h5RowBody dv tc) ⟨frame [(S : ℤ),(F : ℤ),(τ : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      (3000*h2q3gRowTime S F (h2q3gTc S F))
      fun σ' r' => H5RowPost S F τ out w μ σ'.mem live r' := by
  have h100 := hS.const_le
  have hRT : 4 ≤ 3000*h2q3gRowTime S F (h2q3gTc S F) := by
    unfold h2q3gRowTime
    have : 1 ≤ (F+1)*(S+1) := Nat.mul_pos (by omega) (by omega)
    nlinarith [Nat.zero_le ((F+1)*(S+1)*Nat.log 2 (h2q3gTc S F + 1))]
  unfold h5RowBody
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
    ?_ ?_ (by simp [Cond.cost, Expr.cost]; omega)
  · intro hlt
    have hS0 : S = 0 := by simp [Cond.Holds, Expr.val, frame] at hlt; omega
    subst hS0
    refine IEnds.skip ⟨fun b _ => rfl, subset_rfl, ?_, fun i hi => absurd hi (by omega)⟩
    intro i hi0 hi1; simp at hi1; omega
  · intro hge
    have hS1 : 1 ≤ S := by
      by_contra h; apply hge
      simp [Cond.Holds, Expr.val, frame]; omega
    refine (h5_row_big hne hdv htc hS S F τ out w μ live hd hS1 hF1 hτ hw hos hsp).mono ?_
      (fun _ _ h => h)
    have := h5_row_cost hS1 hF1
    have hc : (v 0 <' k 1).cost = 3 := by simp [Cond.cost, Expr.cost]
    rw [hc]; omega

end

def h2q3gk5Part : H2Q3GPart 1 (fun A _ => A.row) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GRowSpec 3000) where
  lib A := [h5RowBody A.div (A.row+1), h5Body A.div (A.row+1)]
  len := 2
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d S F τ out w μ live hS hd hF1 hτ hw hos hsp
    have hA : A.row = base := by simpa using hown 0
    have hP0 : P[A.row]? = some (h5RowBody A.div (A.row+1)) := by
      have h0 := hinst 0 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hP1 : P[A.row+1]? = some (h5Body A.div (A.row+1)) := by
      have h0 := hinst 1 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hne : A.row+1 ≠ A.div := by
      intro h
      rw [h, hdiv] at hP1
      have := Option.some.inj hP1
      unfold h5Body h2q3sDivBody at this
      cases this
    rw [h2q3gFam_length] at hτ hw ⊢
    refine ⟨_, hP0, (h5_row_meets hne hdiv hP1 hS S F τ out w μ live (by omega) hF1 hτ
      (by exact_mod_cast hw) hos hsp).mono le_rfl ?_⟩
    intro σ' r' h
    exact h

/-- (G5, L) -/
theorem h2q3g_p5_row_done : stub_pi% @h2q3g_p5_row.stmt := ⟨3000, ⟨h2q3gk5Part⟩⟩

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry cost: the plan is polylogarithmic, the work is `poly(mid)·R`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

theorem h2q3gkco_tc_le : ∀ (F n : ℕ), 1 ≤ F → h2q3gTc n F ≤ (max 1 n)^(F-1) := by
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro n hF
    by_cases h1 : F ≤ 1
    · obtain rfl : F = 1 := by omega
      rw [h2q3gTc_one]; simp
    · rw [h2q3gTc_ge_two (by omega)]
      have a := ih (F/2) (by omega) (n*(F/2)/F) (by omega)
      have b := ih (F-F/2) (by omega) (n - n*(F/2)/F) (by omega)
      have h1n : n*(F/2)/F ≤ n := by
        calc n*(F/2)/F ≤ n*F/F := Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
          _ = n := Nat.mul_div_cancel _ (by omega)
      have ma : max 1 (n*(F/2)/F) ≤ max 1 n := max_le_max le_rfl h1n
      have mb : max 1 (n - n*(F/2)/F) ≤ max 1 n := max_le_max le_rfl (Nat.sub_le _ _)
      set N := max 1 n with hN
      have N1 : 1 ≤ N := le_max_left _ _
      have a' : h2q3gTc (n*(F/2)/F) (F/2) ≤ N^(F/2-1) :=
        a.trans (Nat.pow_le_pow_left ma _)
      have b' : h2q3gTc (n - n*(F/2)/F) (F-F/2) ≤ N^(F-F/2-1) :=
        b.trans (Nat.pow_le_pow_left mb _)
      calc N * h2q3gTc (n*(F/2)/F) (F/2) * h2q3gTc (n - n*(F/2)/F) (F-F/2)
          ≤ N * N^(F/2-1) * N^(F-F/2-1) := Nat.mul_le_mul (Nat.mul_le_mul le_rfl a') b'
        _ = N^(F-1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega

/-- The plan is polylogarithmic. -/
theorem h2q3gkco_plan (C : MixCert) (F₀ n S X : ℕ) (hS : S ≤ X) (hX : 1 ≤ X) :
    (h2q3gPlan C F₀ n S).F ≤ F₀+1 ∧ (h2q3gPlan C F₀ n S).T ≤ X^F₀ ∧
      (h2q3gPlan C F₀ n S).L ≤ C.g.sizes.length := by
  unfold h2q3gPlan
  dsimp only
  split_ifs with h
  · dsimp only
    refine ⟨by omega, ?_, Nat.sub_le _ _⟩
    rw [h2q3gFam_length]
    have hF : 1 ≤ max 1 (min (min F₀ (h2q3gFcap n)) S) := le_max_left _ _
    refine (h2q3gkco_tc_le _ _ hF).trans ?_
    calc (max 1 S)^(max 1 (min (min F₀ (h2q3gFcap n)) S) - 1) ≤ X^(max 1 (min (min F₀ (h2q3gFcap n)) S) - 1) :=
          Nat.pow_le_pow_left (max_le hX hS) _
      _ ≤ X^F₀ := Nat.pow_le_pow_right hX (by omega)
  · dsimp only
    exact ⟨by omega, Nat.one_le_pow _ _ hX, by omega⟩


theorem h2q3gkco_work (F₀ S R n m F T L M : ℕ) (hM : 1 ≤ M) (hF0 : F₀ ≤ M) (hS : S ≤ M)
    (hm : m ≤ M) (hT : T ≤ M) (hF : F ≤ M) (hL : L ≤ M) (hR : Nat.log 2 n ≤ R) :
    h2q3gPlanTime F₀ S n+h2q3gRowsTime S F T+(R+1)*(h2q3gPickTime S F T+1)+
      h2q3gUnitsTime m F L T+R+S+8 ≤ 100002*M^5*(R+1) := by
  have key := h2q3gkc_work F₀ S 0 0 m F T L M hM hF0 hS (Nat.zero_le _) (Nat.zero_le _) hm hT hF hL
  have e : h2q3gPlanTime F₀ S n = h2q3gPlanTime F₀ S 0+Nat.log 2 n := by
    unfold h2q3gPlanTime; simp only [Nat.log_zero_right]; ring
  rw [e]
  set B := 100000*M^5 with hB
  have hB1 : 1 ≤ M^5 := Nat.one_le_pow _ _ hM
  have hp : h2q3gPickTime S F T+1 ≤ B := by
    have : (0+1)*(h2q3gPickTime S F T+1) ≤ B := le_trans (by omega) key
    omega
  have h2 : R*(h2q3gPickTime S F T+1) ≤ R*B := Nat.mul_le_mul_left _ hp
  have h3 : (R+1)*(h2q3gPickTime S F T+1) = R*(h2q3gPickTime S F T+1)+(h2q3gPickTime S F T+1) := by ring
  have h4 : 100002*M^5*(R+1) = B*(R+1)+2*M^5*(R+1) := by rw [hB]; ring
  have h5 : B*(R+1) = B*R+B := by ring
  have h6 : R*B = B*R := by ring
  have h7 : 2*M^5*(R+1) ≥ 2*R+2 := by nlinarith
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
# H2 / Q3, geometry cost: `h2Q3G_cost`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- The work, on instances with `V = mid+1`, against `R·V^k`. -/
theorem h2q3gkco_work_V (C : MixCert) (F₀ : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (hg : (x.s*x.p)^4 ≤ x.n) (hs : 1 ≤ x.s) (hp1 : 1 < x.p) :
    h2q3gWork C F₀ x hp ≤ 100002*((F₀+C.g.sizes.length+2)*(22*(mid x hp+1))^(F₀+1))^5*
      (h2QReqs x hp+1) := by
  obtain ⟨hsp0, hmid1, hmidn, hS22, hS2⟩ := h2q3gk4_nb x hp hg hs hp1
  obtain ⟨hmid1', hmidl⟩ := h2q3gk4_mid_le_log x hp hg hs hp1
  obtain ⟨hsb1, hsb2⟩ := h2q3gk4_sites_bounds x hp
  set V := mid x hp+1 with hV
  have hX : 1 ≤ 22*V := by omega
  obtain ⟨pF, pT, pL⟩ := h2q3gkco_plan C F₀ x.n (h2QSites x hp) (22*V) (by omega) hX
  set c := F₀+C.g.sizes.length+2 with hc
  set X := 22*V with hXd
  have hXp : 1 ≤ X^(F₀+1) := Nat.one_le_pow _ _ hX
  have hMa : X ≤ X^(F₀+1) := by
    calc X = X^1 := (pow_one X).symm
      _ ≤ X^(F₀+1) := Nat.pow_le_pow_right hX (by omega)
  have hMb : X^F₀ ≤ X^(F₀+1) := Nat.pow_le_pow_right hX (by omega)
  have hM1 : 1 ≤ c*X^(F₀+1) := Nat.mul_pos (by omega) (by omega)
  have hcM : c ≤ c*X^(F₀+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hXM : X^(F₀+1) ≤ c*X^(F₀+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hlog : Nat.log 2 x.n ≤ h2QReqs x hp := by
    have h1 := Nat.log_le_self 2 x.n
    have h2 : x.n ≤ x.len := by
      have := h2q3km_len_eq x
      have hbc : 0 < walshNativeBlockCount x.n x.s := by
        unfold walshNativeBlockCount; exact Nat.div_pos (by omega) (by omega)
      rw [this]
      calc x.n ≤ x.n*x.n := Nat.le_mul_self _
        _ ≤ walshNativeBlockCount x.n x.s*x.n*x.n := by
          rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hbc
    have h3 : x.len ≤ h2QReqs x hp := Nat.le_mul_of_pos_right _ (by unfold runs; omega)
    omega
  unfold h2q3gWork
  dsimp only
  exact h2q3gkco_work F₀ (h2QSites x hp) (h2QReqs x hp) x.n (2*mid x hp) _ _ _ (c*X^(F₀+1)) hM1
    (by omega) (by omega) (by omega) (pT.trans hMb |>.trans hXM) (by omega) (by omega) hlog |>.trans
    (le_of_eq rfl)

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, geometry cost: the regular-set bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

private theorem gkc_e (A V : ℝ) (m : ℕ) :
    100002*(A*(22*V)^(m+1))^5 = 100002*(A*22^(m+1))^5*V^(5*(m+1)) := by ring

private theorem gkc_f (A V reqs : ℝ) (m : ℕ) :
    100002*(A*22^(m+1))^5*V^(5*(m+1))*(2*(reqs*(25*V))) =
      100002*(A*22^(m+1))^5*2*25*V^(5*(m+1)+1)*reqs := by ring

theorem h2q3gkco_cost (C : MixCert) (F₀ : ℕ) : ∃ K₁ N₀ : ℕ,
    ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p),
      h2Regular N₀ (foldedScratchOracleTask.pars x) →
      h2q3gWork C F₀ x hp ≤ K₁*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  set δ : ℝ := 1/10^11 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set K0 : ℝ := 100002*((F₀+C.g.sizes.length+2)*22^(F₀+1))^5*2*25 with hK0
  obtain ⟨M₀, hM₀⟩ := h2Q3_poly_le_two_pow K0 (5*(F₀+1)+1) (s := 2*δ) (by positivity)
  obtain ⟨N₁, hN₁⟩ := h2Q3_mid_large M₀
  refine ⟨128, max N₁ (6^12), ?_⟩
  intro x _ hp hreg
  have hB := h2Q3_budgets_nonneg
  set pars := foldedScratchOracleTask.pars x with hpars
  have ePN : parN pars = x.n := rfl
  have ePP : parP pars = x.p := rfl
  have ePS : parS pars = x.s := rfl
  obtain ⟨hN, hS, hp2, hP⟩ := hreg
  rw [ePN] at hN hS hP
  rw [ePS] at hS
  rw [ePP] at hp2 hP
  have h612 : 6^12 ≤ x.n := le_trans (le_max_right _ _) hN
  have hn2 : 2 ≤ x.n := le_trans (by norm_num) h612
  have hnN1 : N₁ ≤ x.n := le_trans (le_max_left _ _) hN
  have hn1 : 1 ≤ x.n := by omega
  have hnR : (1 : ℝ) ≤ x.n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < x.n := by exact_mod_cast (show 1 < x.n by omega)
  have hpR : (0 : ℝ) < x.p := by exact_mod_cast hp
  have hm : M₀ ≤ mid x hp := hN₁ x hp hnN1 hS
  have hPhase : 0 ≤ h2Phase pars := by
    unfold h2Phase
    rw [ePN, ePP]
    exact Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ x.p by omega))
  have hPh : (x.p : ℝ) ≤ 1*(x.n : ℝ)^(h2Phase pars) := by
    unfold h2Phase
    rw [ePN, ePP, one_mul, Real.rpow_logb (by linarith) (by linarith) hpR]
  have hS0 : 0 < x.s := by rw [hS]; exact (fullFoldWitnessBlock_bounds hn1).2.2.1
  -- the guard
  have hgd : (x.s*x.p)^4 ≤ x.n := by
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
      have : (6:ℝ)^12 ≤ x.n := by exact_mod_cast h612
      nlinarith [sq_nonneg (x.n : ℝ)]
    linarith
  have hW := h2q3gkco_work_V C F₀ x hp hgd hS0 (by omega)
  have hbc : 0 < walshNativeBlockCount x.n x.s := by
    unfold walshNativeBlockCount
    exact Nat.div_pos (by omega) hS0
  have hlen : x.len = walshNativeBlockCount x.n x.s*x.n*x.n := h2q3km_len_eq x
  have hlen1 : 1 ≤ x.len := by
    rw [hlen]; exact Nat.mul_pos (Nat.mul_pos hbc (by omega)) (by omega)
  set reqs : ℝ := ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) with hreqs
  have hreqR : ((x.n : ℝ))^2 ≤ reqs := by
    have : x.n*x.n ≤ walshNativeBlockCount x.n x.s*x.n*x.n := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hbc
    rw [hreqs, sq]; exact_mod_cast this
  have hreqpos : 0 < reqs := lt_of_lt_of_le (by positivity) hreqR
  set Dm : ℝ := (2 : ℝ)^(2*mid x hp : ℕ) with hDm
  have hDm1 : (1 : ℝ) ≤ Dm := by rw [hDm]; exact one_le_pow₀ (by norm_num)
  set Dδ : ℝ := Dm^δ with hDδ
  have hDδ' : Dδ = (2 : ℝ)^((2*δ)*(mid x hp : ℕ)) := by
    rw [hDδ, hDm, h2Q3_Dm_rpow]; congr 1; ring
  have hpoly := hM₀ (mid x hp) hm
  rw [← hDδ'] at hpoly
  have hSites := h2Q3_sites_le x hp
  set u : ℝ := (h2QSites x hp : ℝ)+1 with hu
  have hV : (mid x hp : ℝ)+1 ≥ 1 := by
    have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
    linarith
  have hu25 : u ≤ 25*((mid x hp : ℝ)+1) := by rw [hu]; linarith
  have hRe : ((h2QReqs x hp : ℕ) : ℝ) = reqs*u := by
    have hr : ((runs x hp : ℕ) : ℝ) = u := by
      rw [hu]; unfold runs; push_cast; ring
    have hl : (x.len : ℝ) = reqs := by rw [hreqs, ← hlen]
    calc ((h2QReqs x hp : ℕ) : ℝ) = (x.len : ℝ)*((runs x hp : ℕ) : ℝ) := Nat.cast_mul _ _
      _ = reqs*u := by rw [hl, hr]
  have hWR : ((h2q3gWork C F₀ x hp : ℕ) : ℝ) ≤ reqs*Dδ := by
    have h1 := (Nat.cast_le (α := ℝ)).mpr hW
    push_cast at h1
    set V : ℝ := (mid x hp : ℝ)+1 with hVd
    have e1 : (100002*(((F₀:ℝ)+C.g.sizes.length+2)*(22*V)^(F₀+1))^5*(((h2QReqs x hp : ℕ) : ℝ)+1)) ≤
        K0*V^(5*(F₀+1)+1)*reqs := by
      rw [hRe]
      have hr1 : 1 ≤ reqs := by clear * - hreqR hn1R; nlinarith
      have hu1 : 1 ≤ u := by rw [hu]; have : (0 : ℝ) ≤ h2QSites x hp := Nat.cast_nonneg _
                             linarith
      have : reqs*u+1 ≤ 2*(reqs*u) := by
        have h := mul_le_mul hr1 hu1 zero_le_one hreqpos.le
        linarith only [h]
      have h2 : reqs*u ≤ reqs*(25*V) := mul_le_mul_of_nonneg_left hu25 hreqpos.le
      have e : 100002*(((F₀:ℝ)+C.g.sizes.length+2)*(22*V)^(F₀+1))^5 =
          100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1)) := gkc_e _ _ _
      rw [e, hK0]
      have hP0 : 0 ≤ 100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1)) := by positivity
      calc _ ≤ 100002*(((F₀:ℝ)+C.g.sizes.length+2)*22^(F₀+1))^5*V^(5*(F₀+1))*(2*(reqs*(25*V))) :=
            mul_le_mul_of_nonneg_left (by linarith) hP0
        _ = _ := gkc_f _ _ _ _
    have hpoly' : K0*V^(5*(F₀+1)+1) ≤ Dδ := by rw [hVd]; exact hpoly
    calc _ ≤ _ := by exact_mod_cast h1
      _ ≤ K0*V^(5*(F₀+1)+1)*reqs := by exact_mod_cast e1
      _ ≤ Dδ*reqs := mul_le_mul_of_nonneg_right hpoly' hreqpos.le
      _ = _ := by ring
  have hCsδ : 0 ≤ (0:ℝ)+δ := by linarith
  set Us : ℝ := 1*reqs*x.p*Dm^(0-savedHighProductPrimeGain) with hUs
  have hUspos : 0 < Us := by
    rw [hUs]; have : 0 < reqs*x.p := by positivity
    have := Real.rpow_pos_of_pos (by linarith : 0 < Dm) (0-savedHighProductPrimeGain)
    positivity
  set cost : ℝ := ((h2q3gWork C F₀ x hp : ℕ) : ℝ) with hcost
  have hcostle : cost ≤ 1*(Us*Dm^(0+δ)+reqs*Dm^(0+δ)) := by
    rw [zero_add, ← hDδ]
    have : 0 ≤ Us*Dδ := by have : 0 < Dδ := Real.rpow_pos_of_pos (by linarith) _
                           positivity
    nlinarith
  have hmix := mixSlack_groupedCost_le (cost := cost) (x := x) hp 0 (h2Phase pars) 1 0 0 δ 0 0
    1 Us reqs 1 hn1 hS hPhase le_rfl hPh (by norm_num) (by norm_num) le_rfl le_rfl
    (by rw [hδ]; norm_num) hUspos hCsδ hCsδ hB.1 hB.2 le_rfl (le_of_eq (by rw [Real.rpow_zero, mul_one])) (by simpa using hcostle)
  have hSl : (0 : ℝ) ≤ h2EnvSlack := by unfold h2EnvSlack; norm_num
  have e1 : (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have e2 : (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) ≤
      (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)+h2EnvSlack) :=
    Real.rpow_le_rpow_of_exponent_le hnR (by linarith)
  have hEnv := (Nat.le_ceil _).trans (h2Env_ceil_le pars)
  rw [ePN] at hEnv
  have p1 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighProductPerTrialStartupExponent (h2Phase pars)) := by
    positivity
  have p2 : (0 : ℝ) ≤ (x.n : ℝ)^(savedHighSparsePerTrialReadExponent (h2Phase pars)) := by
    positivity
  have hE0 : (0 : ℝ) ≤ (h2Env pars : ℝ) := Nat.cast_nonneg _
  have hfin : cost ≤ 128*((h2Env pars : ℝ)+1) := by
    refine hmix.trans ?_
    nlinarith
  have : cost ≤ ((128 : ℕ) : ℝ)*((h2Env pars : ℝ)+1) := by exact_mod_cast hfin
  rw [hcost] at this
  exact_mod_cast this

/-- (math M) -/
theorem h2Q3G_cost_done : stub_pi% @h2Q3G_cost.stmt := h2q3gkco_cost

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

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `fcap(n)`: frame `[n]`. -/
def h2q3gk1Body : Stmt :=
  .ite (v 0 <' k 2) (.set 0 (k 0))
    (h2q3gkLog 1 2 0 ;; h2q3gkLog 3 4 2 ;; .set 0 (v 4))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk1_iends (μ : ℕ → ℤ) (live : Set ℤ) (n : ℕ) (hS : Std lim)
    (hw : ((2*n+2 : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3gk1Body ⟨frame [(n : ℤ)], μ⟩ live (130*(Nat.log 2 n+1))
      fun σ' r' => σ'.loc 0 = (h2q3gFcap n : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have hn0 : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ 2*n+2)) hw
  have l0 : (⟨frame [(n : ℤ)], μ⟩ : State).loc 0 = n := by simp [frame]
  have hcc : Cond.cost (v 0 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
  unfold h2q3gk1Body
  by_cases h2 : n < 2
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l0]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost, Expr.cost]; omega)
    · intro _
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      have : Nat.log 2 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl h2)
      simp [h2q3gFcap, this]
    · intro hc; exfalso; apply hc
      simp [Cond.Holds, Expr.val, l0]; omega
  · replace h2 : 2 ≤ n := by omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, l0]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost, Expr.cost]; omega)
    · intro hc; exfalso
      simp [Cond.Holds, Expr.val, l0] at hc; omega
    · intro _
      set s : SlSt := ⟨fun x => if x = 0 then n else 0, μ, live⟩ with hs
      have hσ : (⟨frame [(n : ℤ)], μ⟩ : State) = s.σ := by
        simp only [SlSt.σ, hs, State.mk.injEq, and_true]
        funext x
        rcases x with _ | _ | x <;> simp [frame]
      rw [hσ]
      have hL1 : Nat.log 2 n ≥ 1 := Nat.log_pos (by norm_num) h2
      have hLn : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      have A := h2q3gkLog_iends (P := P) (d := d) s (pw := 1) (lg := 2) (t := 0) (N := n)
        (by omega) (by omega) (by omega) (by simp [hs]) (by omega) hw
      set s1 := h2q3gkLogSt s 1 2 n with hs1
      have hw2 : ((2*Nat.log 2 n+2 : ℕ) : ℤ) ≤ lim.word :=
        le_trans (by exact_mod_cast (by omega : 2*Nat.log 2 n+2 ≤ 2*n+2)) hw
      have B := h2q3gkLog_iends (P := P) (d := d) s1 (pw := 3) (lg := 4) (t := 2)
        (N := Nat.log 2 n) (by omega) (by omega) (by omega)
        (by simp [hs1, h2q3gkLogSt, Function.update_apply]) hL1 hw2
      have hlog : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
      refine IEnds.seq _ A ?_ (by omega)
      rintro σ' r' ⟨rfl, rfl⟩
      refine IEnds.seq _ B ?_ (by omega)
      rintro σ'' r'' ⟨rfl, rfl⟩
      refine IEnds.set (by simp [Expr.Safe, h2q3gkLogSt, SlSt.σ, Function.update_apply])
        (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      simp [h2q3gkLogSt, SlSt.σ, Function.update_apply, hs1, h2q3gFcap, hs]

end

def h2q3gk1Part : H2Q3GPart 1 (fun A _ => A.fcap) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GFcapSpec 130) where
  lib _ := [h2q3gk1Body]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst _ lim d n μ live hS hd hw
    have hA : A.fcap = base := by simpa using hown 0
    have hP : P[A.fcap]? = some h2q3gk1Body := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP (h2q3gk1_iends μ live n hS hw)

/-- (G1, S) -/
theorem h2q3g_p1_fcap_done : stub_pi% @h2q3g_p1_fcap.stmt := ⟨130, ⟨h2q3gk1Part⟩⟩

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

/-- Private letters among the first `j` of the word. -/
def h2q3gkpPc (letter : ℕ → ℤ) (j : ℕ) : ℕ :=
  ((List.range j).filter fun i => decide (letter i < 1)).length

/-- Private letters among the first `j` of the word in unit `f`. -/
def h2q3gkpCn (letter rowv : ℕ → ℤ) (f j : ℕ) : ℕ :=
  ((List.range j).filter fun i => decide (letter i < 1 ∧ rowv i = f)).length

theorem h2q3gkpPc_succ (letter : ℕ → ℤ) (j : ℕ) :
    h2q3gkpPc letter (j+1) = h2q3gkpPc letter j + (if letter j < 1 then 1 else 0) := by
  unfold h2q3gkpPc
  rw [List.range_succ, List.filter_append]
  by_cases h : letter j < 1 <;> simp [h]

theorem h2q3gkpCn_succ (letter rowv : ℕ → ℤ) (f j : ℕ) :
    h2q3gkpCn letter rowv f (j+1) =
      h2q3gkpCn letter rowv f j + (if letter j < 1 ∧ rowv j = f then 1 else 0) := by
  unfold h2q3gkpCn
  rw [List.range_succ, List.filter_append]
  by_cases h : letter j < 1 ∧ rowv j = f <;> simp [h]

theorem h2q3gkpPc_le (letter : ℕ → ℤ) (j : ℕ) : h2q3gkpPc letter j ≤ j := by
  unfold h2q3gkpPc
  exact (List.length_filter_le _ _).trans (by simp)

theorem h2q3gkpCn_le (letter rowv : ℕ → ℤ) (f j : ℕ) : h2q3gkpCn letter rowv f j ≤ j := by
  unfold h2q3gkpCn
  exact (List.length_filter_le _ _).trans (by simp)

/-- Count the private letters, in total and per unit, of partition `τ`:
registers `0 = S`, `3 = part`, `4 = wp`, `5 = w`, `6 = τ`, `9 = priv`, `10 = j`, `12 = u`. -/
def h2q3gkpC : Stmt :=
  Stmt.for 10 (v 0) (.ite (M (v 4 +' v 10) <' k 1)
    (.set 9 (v 9 +' k 1) ;; .set 12 (M (v 3 +' v 6 *' v 0 +' v 10)) ;;
      .store (v 5 +' v 12) (M (v 5 +' v 12) +' k 1))
    .skip)

theorem h2q3gkp_big (T S F : ℕ) : S+1 ≤ 8*(T+1)*(S+1)*(F+1) := by
  have h1 : S+1 ≤ 8*(T+1)*(S+1) := Nat.le_mul_of_pos_left _ (by omega)
  exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A load at `base + off` (two registers). -/
theorem h2q3gkp_ld2 {σ : State} {r : Set ℤ} {xb xo base off : ℕ} (hS : Std lim)
    (hb : σ.loc xb = base) (ho : σ.loc xo = off) (hlt : base+off < lim.space)
    (hr : ((base+off : ℕ) : ℤ) ∈ r) :
    (M (v xb +' v xo)).Safe lim σ ∧ (M (v xb +' v xo)).val σ = σ.mem (base+off) ∧
      OracleNativeExpressionReads σ r (M (v xb +' v xo)) := by
  have hsw := hS.space_le
  have hv : (v xb +' v xo).val σ = ((base+off : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, hb, ho]
  refine ⟨⟨⟨trivial, trivial, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring,
      abs_of_nonneg (by positivity)]
    exact le_trans (by exact_mod_cast hlt.le) hsw
  · rw [show (v xb +' v xo).val σ = ((base+off : ℕ) : ℤ) from hv]
    exact ⟨by positivity, by exact_mod_cast hlt⟩
  · simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  · refine ⟨⟨trivial, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, hb, ho]
    rw [show ((base : ℤ) + off) = ((base+off : ℕ) : ℤ) by push_cast; ring]; exact hr

/-- A load at `part + τ·S + j`. -/
theorem h2q3gkp_ld3 {σ : State} {r : Set ℤ} {part τ S j : ℕ} (hS : Std lim)
    (h3 : σ.loc 3 = part) (h6 : σ.loc 6 = τ) (h0 : σ.loc 0 = S) (h10 : σ.loc 10 = j)
    (hlt : part+τ*S+j < lim.space) (hr : ((part+τ*S+j : ℕ) : ℤ) ∈ r) :
    (M (v 3 +' v 6 *' v 0 +' v 10)).Safe lim σ ∧
      (M (v 3 +' v 6 *' v 0 +' v 10)).val σ = σ.mem (part+τ*S+j) ∧
      OracleNativeExpressionReads σ r (M (v 3 +' v 6 *' v 0 +' v 10)) := by
  have hsw := hS.space_le
  have hv : (v 3 +' v 6 *' v 0 +' v 10).val σ = ((part+τ*S+j : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, h3, h6, h0, h10]
  have hb1 : ((part+τ*S+j : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hlt.le) hsw
  have hb2 : ((τ*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : τ*S ≤ lim.space)) hsw
  have hb3 : ((part+τ*S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : part+τ*S ≤ lim.space)) hsw
  refine ⟨⟨⟨⟨trivial, ⟨trivial, trivial, ?_⟩, ?_⟩, trivial, ?_⟩, ?_⟩, ?_, ?_⟩
  · simp only [Expr.val, Op.eval, h6, h0]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb2
  · simp only [Expr.val, Op.eval, h3, h6, h0]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb3
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast hb1
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring]
    exact ⟨by positivity, by exact_mod_cast hlt⟩
  · simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]
  · refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, ?_⟩
    simp only [Expr.val, Op.eval, h3, h6, h0, h10]
    rw [show ((part : ℤ) + (τ : ℤ) * S + j) = ((part+τ*S+j : ℕ) : ℤ) by push_cast; ring]
    exact hr

theorem h2q3gkpC_iends (σ : State) (r : Set ℤ) (S F T part wp w τ : ℕ) (letter rowv : ℕ → ℤ)
    (hS : Std lim) (h0 : σ.loc 0 = S) (h3 : σ.loc 3 = part) (h4 : σ.loc 4 = wp)
    (h5 : σ.loc 5 = w) (h6 : σ.loc 6 = τ) (h9 : σ.loc 9 = 0) (hτ : τ < T)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hspw : w+F ≤ lim.space) (hwp : wp+S ≤ lim.space) (hpt : part+T*S ≤ lim.space)
    (hAw : wp+S ≤ w ∨ w+F ≤ wp) (hAp : part+T*S ≤ w ∨ w+F ≤ part)
    (hL : ∀ j < S, σ.mem (wp+j) = letter j) (hR : ∀ i < S, σ.mem (part+τ*S+i) = rowv i)
    (hRb : ∀ i < S, 0 ≤ rowv i ∧ rowv i < F)
    (hLr : ∀ j < S, ((wp+j : ℕ) : ℤ) ∈ r) (hRr : ∀ i < S, ((part+τ*S+i : ℕ) : ℤ) ∈ r)
    (hCr : ∀ f < F, ((w+f : ℕ) : ℤ) ∈ r) (hC0 : ∀ f < F, σ.mem (w+f) = 0) :
    IEnds lim P d h2q3gkpC σ r (38*S+6) fun σ' r' =>
      (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ'.loc x = σ.loc x) ∧ σ'.loc 9 = (h2q3gkpPc letter S : ℤ) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < F, σ'.mem (w+f) = (h2q3gkpCn letter rowv f S : ℤ)) ∧ r ⊆ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hSW1 : ((S+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast h2q3gkp_big T S F) hW
  have hSW : (S : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : S ≤ S+1)) hSW1
  unfold h2q3gkpC
  refine IEnds.for (i := 10) (hi := v 0)
    (fun j σ' r' => (∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ'.loc x = σ.loc x) ∧
      σ'.loc 9 = (h2q3gkpPc letter j : ℤ) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧
      (∀ f < F, σ'.mem (w+f) = (h2q3gkpCn letter rowv f j : ℤ)) ∧ r ⊆ r') S 30 ?_ ?_ ?_ ?_ hSW ?_
  · refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10], by simp [Function.update_apply, h9, h2q3gkpPc],
      fun y hy => rfl, fun f hf => by simp [h2q3gkpCn, hC0 f hf], subset_rfl⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    have e0 : σ'.loc 0 = S := by rw [a1 0 (by omega) (by omega) (by omega), h0]
    have e3 : σ'.loc 3 = part := by rw [a1 3 (by omega) (by omega) (by omega), h3]
    have e4 : σ'.loc 4 = wp := by rw [a1 4 (by omega) (by omega) (by omega), h4]
    have e5 : σ'.loc 5 = w := by rw [a1 5 (by omega) (by omega) (by omega), h5]
    have e6 : σ'.loc 6 = τ := by rw [a1 6 (by omega) (by omega) (by omega), h6]
    have hwj : wp+j < lim.space := by omega
    have hmj : σ'.mem (wp+j) = letter j := by
      rw [a3 _ (by rcases hAw with h | h <;> [left; right] <;> omega), hL j hj]
    have hld := h2q3gkp_ld2 (σ := σ') (r := r') (xb := 4) (xo := 10) (base := wp) (off := j) hS e4 hc
      hwj (a5 (hLr j hj))
    have hcsafe : (M (v 4 +' v 10) <' k 1).Safe lim σ' := ⟨hld.1, by simp [Expr.Safe]; omega⟩
    have hcr : OracleNativeConditionReads σ' r' (M (v 4 +' v 10) <' k 1) := ⟨hld.2.2, trivial⟩
    have hpc := h2q3gkpPc_le letter j
    have hcc : (M (v 4 +' v 10) <' k 1).cost = 6 := by simp [Cond.cost, Expr.cost]
    refine IEnds.ite hcsafe hcr ?_ ?_ (by rw [hcc]; omega)
    · intro hh
      have hl : letter j < 1 := by
        simp only [Cond.Holds, hld.2.1, hmj] at hh; simpa using hh
      have hrow := hRb j hj
      obtain ⟨u, hu⟩ : ∃ u : ℕ, (u : ℤ) = rowv j := ⟨(rowv j).toNat, Int.toNat_of_nonneg hrow.1⟩
      have huF : u < F := by have := hrow.2; rw [← hu] at this; exact_mod_cast this
      have hτS : τ*S+S ≤ T*S := by
        have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
        rw [Nat.succ_mul] at this; exact this
      have hpj : (h2q3gkpPc letter j : ℤ)+1 ≤ lim.word := le_trans (by
        exact_mod_cast (by omega : h2q3gkpPc letter j+1 ≤ S+1)) hSW1
      refine IEnds.seq 4 (IEnds.set (e := v 9 +' k 1) ?_ (reads_reg rfl) (by simp [Expr.cost])
        (Q := fun σ1 r1 => σ1.loc 9 = (h2q3gkpPc letter j : ℤ)+1 ∧
          (∀ x, x ≠ 9 → σ1.loc x = σ'.loc x) ∧ σ1.mem = σ'.mem ∧ r1 = r')
        ⟨by simp [Expr.val, Op.eval, a2], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, a2]
        refine ⟨trivial, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        rw [abs_of_nonneg (by positivity)]; exact hpj
      rintro σ1 r1 ⟨b9, b1, bm, hr1⟩
      rw [hr1]
      have f0 : σ1.loc 0 = S := by rw [b1 0 (by omega), e0]
      have f3 : σ1.loc 3 = part := by rw [b1 3 (by omega), e3]
      have f6 : σ1.loc 6 = τ := by rw [b1 6 (by omega), e6]
      have f10 : σ1.loc 10 = j := by rw [b1 10 (by omega), hc]
      have hpl : part+τ*S+j < lim.space := by omega
      have hrv : σ1.mem (part+τ*S+j) = rowv j := by
        rw [bm, a3 _ (by rcases hAp with h | h <;> [left; right] <;> omega), hR j hj]
      have hld3 := h2q3gkp_ld3 (σ := σ1) (r := r') (part := part) (τ := τ) (S := S) (j := j) hS
        f3 f6 f0 f10 hpl (a5 (hRr j hj))
      refine IEnds.seq 9 (IEnds.set (e := M (v 3 +' v 6 *' v 0 +' v 10)) hld3.1 hld3.2.2
        (by simp [Expr.cost])
        (Q := fun σ2 r2 => σ2.loc 12 = rowv j ∧ (∀ x, x ≠ 12 → σ2.loc x = σ1.loc x) ∧
          σ2.mem = σ1.mem ∧ r2 = r')
        ⟨by show Function.update σ1.loc 12 _ 12 = _; rw [Function.update_self]; exact hld3.2.1.trans hrv, fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩)
        ?_ (by omega)
      rintro σ2 r2 ⟨c12, c1, cm, hr2⟩
      rw [hr2]
      have g5 : σ2.loc 5 = w := by rw [c1 5 (by omega), b1 5 (by omega), e5]
      have g12 : σ2.loc 12 = (u : ℤ) := by rw [c12, hu]
      have hwu : w+u < lim.space := by omega
      have hmu : σ2.mem (w+u) = (h2q3gkpCn letter rowv u j : ℤ) := by
        rw [cm, bm, a4 u huF]
      have hld2 := h2q3gkp_ld2 (σ := σ2) (r := r') (xb := 5) (xo := 12) (base := w) (off := u) hS
        g5 g12 hwu (a5 (hCr u huF))
      have hcn := h2q3gkpCn_le letter rowv u j
      have hav : (v 5 +' v 12).val σ2 = ((w+u : ℕ) : ℤ) := by
        simp [Expr.val, Op.eval, g5, g12]
      have hev : (M (v 5 +' v 12) +' k 1).val σ2 = ((h2q3gkpCn letter rowv u j + 1 : ℕ) : ℤ) := by
        change (M (v 5 +' v 12)).val σ2 + ((1 : ℕ) : ℤ) = _
        rw [hld2.2.1, hmu]; push_cast; ring
      have hasafe : (v 5 +' v 12).Safe lim σ2 := by
        simp only [Expr.Safe, Expr.val, Op.eval, g5, g12]
        refine ⟨trivial, trivial, ?_⟩
        rw [abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (by omega : w+u ≤ lim.space)) hsw
      have hesafe : (M (v 5 +' v 12) +' k 1).Safe lim σ2 := by
        refine ⟨hld2.1, by simpa using (by omega : (1:ℤ) ≤ lim.word), ?_⟩
        have := hev
        simp only [Expr.val, Op.eval] at this ⊢
        rw [this, abs_of_nonneg (by positivity)]
        exact le_trans (by exact_mod_cast (by omega : h2q3gkpCn letter rowv u j+1 ≤ S+1)) hSW1
      refine IEnds.store hasafe hesafe (by rw [hav]; exact ⟨by positivity, by exact_mod_cast hwu⟩)
        (reads_reg rfl) ⟨hld2.2.2, trivial⟩ (by simp [Expr.cost]) ?_
      rw [hav, hev]
      simp only [Int.toNat_natCast]
      have g10 : σ2.loc 10 = j := by rw [c1 10 (by omega), b1 10 (by omega), hc]
      refine ⟨by simpa using g10, ?_⟩
      have l12 : ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 12 → σ2.loc x = σ.loc x := fun x h9' h10 h12 => by
        rw [c1 x h12, b1 x h9', a1 x h9' h10 h12]
      refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10, l12 x h9' h10 h12], ?_, ?_, ?_, ?_⟩
      · have : σ2.loc 9 = (h2q3gkpPc letter j : ℤ)+1 := by rw [c1 9 (by omega), b9]
        simp [Function.update_apply, this, h2q3gkpPc_succ, hl]
      · intro y hy
        have hne : y ≠ w+u := by omega
        simp only [Function.update_apply]
        rw [if_neg hne, cm, bm]; exact a3 y hy
      · intro f hf
        rw [h2q3gkpCn_succ]
        simp only [Function.update_apply]
        by_cases hfu : f = u
        · subst hfu
          simp [hl, hu]
        · have : ¬ (w+f = w+u) → True := fun _ => trivial
          rw [if_neg (by omega), cm, bm, a4 f hf]
          have hne : ¬ rowv j = (f : ℤ) := by
            intro h; apply hfu
            have : (u : ℤ) = f := hu.trans h
            exact_mod_cast this.symm
          simp [hne]
      · exact a5.trans (Set.subset_insert _ _)
    · intro hh
      have hl : ¬ letter j < 1 := by
        intro hl; apply hh
        simp only [Cond.Holds, hld.2.1, hmj]; simpa using hl
      refine IEnds.skip ⟨by simp [hc], ?_⟩
      refine ⟨fun x h9' h10 h12 => by simp [Function.update_apply, h10, a1 x h9' h10 h12],
        ?_, a3, ?_, a5⟩
      · simp [Function.update_apply, a2, h2q3gkpPc_succ, hl]
      · intro f hf
        rw [h2q3gkpCn_succ]
        simp [hl, a4 f hf]
  · rintro σ' r' hc ⟨a1, a2, a3, a4, a5⟩
    exact ⟨a1, a2, a3, a4, a5⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4, a5⟩
    refine ⟨by simp [Expr.Safe], by simp [Expr.val, a1 0 (by omega) (by omega) (by omega), h0],
      reads_reg rfl⟩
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

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp APSPResearch.Mix

noncomputable section

/-- Compare the counters with the shares: registers `1 = F`, `5 = w`, `9 = priv`, `11 = f`,
`13 = ok`, `14 = share`. -/
def h2q3gkpV (sh : ℕ) : Stmt :=
  Stmt.for 11 (v 1) (.call sh [v 9, v 1, v 11] 14 ;;
    .ite (M (v 5 +' v 11) =' v 14) .skip (.set 13 (k 0)))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkpV_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (σ : State) (r : Set ℤ) (F priv w B : ℕ) (cnt : ℕ → ℕ) (hS : Std lim)
    (hB : cs*h2q3gDivTime priv F ≤ B) (h1 : σ.loc 1 = F) (h5 : σ.loc 5 = w)
    (h9 : σ.loc 9 = priv) (h13 : σ.loc 13 = 1) (hd : d+5+F ≤ lim.depth)
    (hW : ((8*(priv+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hsp : w+F ≤ lim.space)
    (hr : ∀ f < F, ((w+f : ℕ) : ℤ) ∈ r) (hcnt : ∀ f < F, σ.mem (w+f) = (cnt f : ℤ)) :
    IEnds lim P d (h2q3gkpV A.share) σ r (F*(B+22)+6) fun σ' r' =>
      (∀ x, x ≠ 11 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 13 = (if ∀ f < F, cnt f = propShare priv F f then 1 else 0) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hFw : (F : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : F ≤ lim.space)) hsw
  unfold h2q3gkpV
  refine IEnds.for (i := 11) (hi := v 1)
    (fun j σ' r' => (∀ x, x ≠ 11 → x ≠ 13 → x ≠ 14 → σ'.loc x = σ.loc x) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 13 = (if ∀ f < j, cnt f = propShare priv F f then 1 else 0)) F (B+14) ?_ ?_ ?_ ?_ hFw ?_
  · refine ⟨fun x h11 h13' h14 => by simp [Function.update_apply, h11], rfl, rfl, ?_⟩
    simp [Function.update_apply, h13]
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4⟩
    have e1 : σ'.loc 1 = F := by rw [a1 1 (by omega) (by omega) (by omega), h1]
    have e5 : σ'.loc 5 = w := by rw [a1 5 (by omega) (by omega) (by omega), h5]
    have e9 : σ'.loc 9 = priv := by rw [a1 9 (by omega) (by omega) (by omega), h9]
    have hcall := hsh lim (d+1) priv F j σ'.mem r' hS (by omega) hW
    have hres : IEnds lim P d (.call A.share [v 9, v 1, v 11] 14) σ' r' (B+5)
        fun σ1 r1 => σ1.loc 14 = (propShare priv F j : ℤ) ∧ (∀ x, x ≠ 14 → σ1.loc x = σ'.loc x) ∧
          σ1.mem = σ'.mem ∧ r1 = r' := by
      refine IEnds.call (σ := σ') (T' := cs*h2q3gDivTime priv F)
        (vals := [(priv : ℤ),(F : ℤ),(j : ℤ)]) hcall ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> simp [Expr.Safe] <;> omega
      · simp [Expr.val, e9, e1, hc]
      · intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl
      · simp [Expr.cost]; omega
      · intro ret μ' r1 ⟨s1, s2, s3⟩
        refine ⟨by simp [s1], fun x hx => by simp [Function.update_apply, hx], by simp [s2], s3⟩
    refine IEnds.seq (B+5) hres ?_ (by omega)
    rintro σ1 r1 ⟨b14, b1, bm, hr1⟩
    rw [hr1]
    have f5 : σ1.loc 5 = w := by rw [b1 5 (by omega), e5]
    have f11 : σ1.loc 11 = j := by rw [b1 11 (by omega), hc]
    have hwj : w+j < lim.space := by omega
    have hmj : σ1.mem (w+j) = (cnt j : ℤ) := by rw [bm, a2, hcnt j hj]
    have hld := h2q3gkp_ld2 (σ := σ1) (r := r') (xb := 5) (xo := 11) (base := w) (off := j) hS f5 f11
      hwj (by rw [a3]; exact hr j hj)
    have hv14 : (v 14).val σ1 = σ1.loc 14 := rfl
    have hcsafe : (M (v 5 +' v 11) =' v 14).Safe lim σ1 := ⟨hld.1, trivial⟩
    have hcr : OracleNativeConditionReads σ1 r' (M (v 5 +' v 11) =' v 14) := ⟨hld.2.2, trivial⟩
    have hcc : (M (v 5 +' v 11) =' v 14).cost = 6 := by simp [Cond.cost, Expr.cost]
    have hl13 : σ1.loc 13 = (if ∀ f < j, cnt f = propShare priv F f then 1 else 0) := by
      rw [b1 13 (by omega), a4]
    refine IEnds.ite hcsafe hcr ?_ ?_ (by rw [hcc]; omega)
    · intro hh
      have heq : cnt j = propShare priv F j := by
        simp only [Cond.Holds, hld.2.1, hmj, hv14, b14] at hh; exact_mod_cast hh
      refine IEnds.skip ⟨f11, ?_, ?_, ?_, ?_⟩
      · intro x h11 h13' h14
        simp [Function.update_apply, h11, b1 x h14, a1 x h11 h13' h14]
      · simp [bm, a2]
      · exact a3
      · have : (∀ f < j+1, cnt f = propShare priv F f) ↔ ∀ f < j, cnt f = propShare priv F f := by
          constructor
          · intro h f hf; exact h f (by omega)
          · intro h f hf
            by_cases hfj : f = j
            · subst hfj; exact heq
            · exact h f (by omega)
        simp only [Function.update_apply, if_neg (show (13:ℕ) ≠ 11 by omega)]
        rw [hl13]
        simp only [this]
    · intro hh
      have hne : ¬ cnt j = propShare priv F j := by
        intro h; apply hh
        simp only [Cond.Holds, hld.2.1, hmj, hv14, b14]; exact_mod_cast h
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨by simp [Function.update_apply, f11], ?_, ?_, ?_, ?_⟩
      · intro x h11 h13' h14
        simp [Function.update_apply, h11, h13', b1 x h14, a1 x h11 h13' h14]
      · simp [bm, a2]
      · exact a3
      · have : ¬ ∀ f < j+1, cnt f = propShare priv F f := fun h => hne (h j (by omega))
        rw [if_neg this]
        simp [Function.update_apply, Expr.val]
  · rintro σ' r' hc ⟨a1, a2, a3, a4⟩
    exact ⟨a1, a2, a3, a4⟩
  · rintro j σ' r' hj hc ⟨a1, a2, a3, a4⟩
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, a1 1 (by omega) (by omega) (by omega), h1], reads_reg rfl⟩
  · exact le_of_eq (by simp only [Expr.cost]; ring)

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

theorem h2q3gkpBal_iff (S F : ℕ) (letter rowv : ℕ → ℤ) (wf rowf : ℕ → ℕ)
    (hw : ∀ j < S, (letter j).toNat = wf j) (hr : ∀ i < S, (rowv i).toNat = rowf i)
    (hr0 : ∀ i < S, 0 ≤ rowv i) :
    h2q3gBal S F rowf wf = true ↔
      ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
  have hpc : ((List.range S).filter (fun i => wf i == 0)).length = h2q3gkpPc letter S := by
    unfold h2q3gkpPc
    congr 1
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have := hw i hi'
    by_cases h : letter i < 1
    · have : wf i = 0 := by omega
      simp [this, h]
    · have : wf i ≠ 0 := by omega
      simp [this, h]
  have hcn : ∀ f, ((List.range S).filter (fun i => wf i == 0 && rowf i == f)).length =
      h2q3gkpCn letter rowv f S := by
    intro f
    unfold h2q3gkpCn
    congr 1
    apply List.filter_congr
    intro i hi
    have hi' := List.mem_range.mp hi
    have h1 := hw i hi'
    have h2 := hr i hi'
    have h3 := hr0 i hi'
    by_cases h : letter i < 1 ∧ rowv i = f
    · have : wf i = 0 := by omega
      have : rowf i = f := by omega
      simp [*]
    · have : ¬ (wf i = 0 ∧ rowf i = f) := by omega
      simpa [h] using this
  unfold h2q3gBal
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  rw [hpc]
  constructor
  · intro h f hf; rw [← hcn f]; exact h f hf
  · intro h f hf; rw [hcn f]; exact h f hf

/-- One partition of `pick`. -/
def h2q3gkpBody (sh : ℕ) : Stmt :=
  h2q3gkpZ ;; .set 9 (k 0) ;; h2q3gkpC ;; .set 13 (k 1) ;; h2q3gkpV sh ;;
  .ite (v 13 =' k 1) (.set 7 (v 6) ;; .set 8 (k 1)) .skip

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gkpBody_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (σ : State) (r : Set ℤ) (S F T part wp w τ : ℕ) (wf rowf : ℕ → ℕ) (hS : Std lim)
    (h0 : σ.loc 0 = S) (h1 : σ.loc 1 = F) (h3 : σ.loc 3 = part) (h4 : σ.loc 4 = wp)
    (h5 : σ.loc 5 = w) (h6 : σ.loc 6 = τ) (hτ : τ < T)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (hd : d+8+F ≤ lim.depth)
    (hspw : w+F ≤ lim.space) (hwp : wp+S ≤ lim.space) (hpt : part+T*S ≤ lim.space)
    (hAw : wp+S ≤ w ∨ w+F ≤ wp) (hAp : part+T*S ≤ w ∨ w+F ≤ part)
    (hRb : ∀ i < S, 0 ≤ σ.mem (part+τ*S+i) ∧ σ.mem (part+τ*S+i) < F)
    (hwf : ∀ j < S, (σ.mem (wp+j)).toNat = wf j) (hrf : ∀ i < S, (σ.mem (part+τ*S+i)).toNat = rowf i)
    (hLr : ∀ j < S, ((wp+j : ℕ) : ℤ) ∈ r) (hRr : ∀ i < S, ((part+τ*S+i : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (h2q3gkpBody A.share) σ r (38*S+F*(cs*h2q3gDivTime S F)+35*F+30) fun σ' r' =>
      (∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
        σ'.loc x = σ.loc x) ∧
      σ'.loc 7 = (if h2q3gBal S F rowf wf = true then (τ : ℤ) else σ.loc 7) ∧
      σ'.loc 8 = (if h2q3gBal S F rowf wf = true then 1 else σ.loc 8) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ'.mem y = σ.mem y) ∧ r ⊆ r' := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  set B := cs*h2q3gDivTime S F with hB
  set letter : ℕ → ℤ := fun j => σ.mem (wp+j) with hletter
  set rowv : ℕ → ℤ := fun i => σ.mem (part+τ*S+i) with hrowv
  have hτS : τ*S+S ≤ T*S := by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
    rw [Nat.succ_mul] at this; exact this
  have hBal := h2q3gkpBal_iff S F letter rowv wf rowf hwf hrf (fun i hi => (hRb i hi).1)
  unfold h2q3gkpBody
  -- zero the counters
  have hZ := h2q3gkpZ_iends (P := P) (d := d) σ r F w hS h1 h5 hspw
  refine IEnds.seq (13*F+6) hZ ?_ (by omega)
  rintro σ1 r1 ⟨z1, z2, z3, z4, z5⟩
  have g0 : σ1.loc 0 = S := by rw [z1 0 (by omega), h0]
  have g1 : σ1.loc 1 = F := by rw [z1 1 (by omega), h1]
  have g3 : σ1.loc 3 = part := by rw [z1 3 (by omega), h3]
  have g4 : σ1.loc 4 = wp := by rw [z1 4 (by omega), h4]
  have g5 : σ1.loc 5 = w := by rw [z1 5 (by omega), h5]
  have g6 : σ1.loc 6 = τ := by rw [z1 6 (by omega), h6]
  -- priv := 0
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ2 r2 => σ2.loc 9 = 0 ∧ (∀ x, x ≠ 9 → σ2.loc x = σ1.loc x) ∧ σ2.mem = σ1.mem ∧ r2 = r1)
    ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ2 r2 ⟨y9, y1, ym, hr2⟩
  rw [hr2]
  have k0 : σ2.loc 0 = S := by rw [y1 0 (by omega), g0]
  have k3 : σ2.loc 3 = part := by rw [y1 3 (by omega), g3]
  have k4 : σ2.loc 4 = wp := by rw [y1 4 (by omega), g4]
  have k5 : σ2.loc 5 = w := by rw [y1 5 (by omega), g5]
  have k6 : σ2.loc 6 = τ := by rw [y1 6 (by omega), g6]
  have hLo : ∀ j < S, σ2.mem (wp+j) = letter j := fun j hj => by
    rw [ym, z2 _ (by rcases hAw with h | h <;> [left; right] <;> omega)]
  have hRo : ∀ i < S, σ2.mem (part+τ*S+i) = rowv i := fun i hi => by
    rw [ym, z2 _ (by rcases hAp with h | h <;> [left; right] <;> omega)]
  have hC := h2q3gkpC_iends (P := P) (d := d) σ2 r1 S F T part wp w τ letter rowv hS k0 k3 k4 k5 k6 y9
    hτ hW hspw hwp hpt hAw hAp hLo hRo (fun i hi => hRb i hi) (fun j hj => z4 (hLr j hj))
    (fun i hi => z4 (hRr i hi)) z5 (fun f hf => by rw [ym, z3 f hf])
  refine IEnds.seq (38*S+6) hC ?_ (by omega)
  rintro σ3 r3 ⟨c1, c9, c3, c4, c5⟩
  have m0 : σ3.loc 1 = F := by rw [c1 1 (by omega) (by omega) (by omega), y1 1 (by omega), g1]
  have m5 : σ3.loc 5 = w := by rw [c1 5 (by omega) (by omega) (by omega), k5]
  -- ok := 1
  refine IEnds.seq 2 (IEnds.set (e := k 1) (by simpa [Expr.Safe] using (by omega : (1:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ4 r4 => σ4.loc 13 = 1 ∧ (∀ x, x ≠ 13 → σ4.loc x = σ3.loc x) ∧ σ4.mem = σ3.mem ∧ r4 = r3)
    ⟨by simp [Expr.val], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by omega)
  rintro σ4 r4 ⟨d13, d1, dm, hr4⟩
  rw [hr4]
  have n1 : σ4.loc 1 = F := by rw [d1 1 (by omega), m0]
  have n5 : σ4.loc 5 = w := by rw [d1 5 (by omega), m5]
  have n9 : σ4.loc 9 = (h2q3gkpPc letter S : ℤ) := by rw [d1 9 (by omega), c9]
  have hprS := h2q3gkpPc_le letter S
  have hW2 : ((8*(h2q3gkpPc letter S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by
      calc 8*(h2q3gkpPc letter S+1)*(F+1) ≤ 8*(T+1)*(S+1)*(F+1) := by
            apply Nat.mul_le_mul_right
            calc 8*(h2q3gkpPc letter S+1) ≤ 8*(S+1) := by omega
              _ ≤ 8*(T+1)*(S+1) := Nat.mul_le_mul_right _ (by omega)
        )) hW
  have hDT : cs*h2q3gDivTime (h2q3gkpPc letter S) F ≤ B := by
    apply Nat.mul_le_mul_left
    unfold h2q3gDivTime
    apply Nat.mul_le_mul_left
    have := Nat.log_mono_right (b := 2) (show h2q3gkpPc letter S+1 ≤ S+1 by omega)
    omega
  have hV := h2q3gkpV_iends (P := P) (d := d) cs A hsh σ4 r3 F (h2q3gkpPc letter S) w B
    (fun f => h2q3gkpCn letter rowv f S) hS hDT n1 n5 n9 d13 (by omega) hW2 hspw
    (fun f hf => c5 (z5 f hf)) (fun f hf => by rw [dm]; exact c4 f hf)
  have hV' := hV.mono (show F*(B+22)+6 ≤ F*B+22*F+6 by rw [Nat.mul_add]; omega) (fun _ _ h => h)
  refine IEnds.seq (F*B+22*F+6) hV' ?_ (by omega)
  rintro σ5 r5 ⟨v1, v2, v3, v4⟩
  rw [v3]
  have p13 := v4
  have p6 : σ5.loc 6 = τ := by rw [v1 6 (by omega) (by omega) (by omega), d1 6 (by omega),
    c1 6 (by omega) (by omega) (by omega), k6]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost, Expr.cost]; omega)
  · intro hh
    have hok : ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
      by_contra hn
      rw [if_neg hn] at p13
      simp only [Cond.Holds, Expr.val, p13] at hh
      simp at hh
    have hb : h2q3gBal S F rowf wf = true := hBal.mpr hok
    refine IEnds.seq 2 (IEnds.set (e := v 6) (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost])
      (Q := fun σ6 r6 => σ6.loc 7 = (τ : ℤ) ∧ (∀ x, x ≠ 7 → σ6.loc x = σ5.loc x) ∧ σ6.mem = σ5.mem ∧ r6 = r3)
      ⟨by simp [Expr.val, p6], fun x hx => by simp [Function.update_apply, hx], rfl, rfl⟩) ?_ (by simp [Cond.cost, Expr.cost]; omega)
    rintro σ6 r6 ⟨w7, w1, wm, hr6⟩
    rw [hr6]
    refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    refine ⟨?_, by simp [Function.update_apply, w7, hb], by simp [Function.update_apply, hb], ?_, ?_⟩
    · intro x h7 h8 h9' h10 h11 h12 h13 h14
      simp [Function.update_apply, h8, w1 x h7, v1 x h11 h13 h14, d1 x h13,
        c1 x h9' h10 h12, y1 x h9', z1 x h11]
    · intro y hy
      simp [wm, v2, dm, c3 y hy, ym, z2 y hy]
    · exact z4.trans c5
  · intro hh
    have hok : ¬ ∀ f < F, h2q3gkpCn letter rowv f S = propShare (h2q3gkpPc letter S) F f := by
      intro hok
      apply hh
      rw [if_pos hok] at p13
      simp [Cond.Holds, Expr.val, p13]
    have hb : ¬ h2q3gBal S F rowf wf = true := fun h => hok (hBal.mp h)
    refine IEnds.skip ⟨?_, by simp [hb, v1 7 (by omega) (by omega) (by omega), d1 7 (by omega), c1 7 (by omega) (by omega) (by omega), y1 7 (by omega), z1 7 (by omega)], by simp [hb, v1 8 (by omega) (by omega) (by omega), d1 8 (by omega), c1 8 (by omega) (by omega) (by omega), y1 8 (by omega), z1 8 (by omega)], ?_, ?_⟩
    · intro x h7 h8 h9' h10 h11 h12 h13 h14
      rw [v1 x h11 h13 h14, d1 x h13, c1 x h9' h10 h12, y1 x h9', z1 x h11]
    · intro y hy
      rw [v2, dm, c3 y hy, ym, z2 y hy]
    · exact z4.trans c5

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

/-- `pick(S,F,T,part,wp,w)`: frame `[S,F,T,part,wp,w]`; `6 = τ`, `7 = result`, `8 = found`. -/
def h2q3gk7Body (sh : ℕ) : Stmt :=
  .set 7 (k 0) ;; .set 8 (k 0) ;;
  Stmt.for 6 (v 2) (.ite (v 8 =' k 0) (h2q3gkpBody sh) .skip) ;;
  .set 0 (v 7)

theorem h2q3gkp_find_succ (p : ℕ → Bool) (j : ℕ) :
    (List.range (j+1)).find? p = ((List.range j).find? p).or (if p j then some j else none) := by
  rw [List.range_succ, List.find?_append]
  by_cases h : p j <;> simp [h]

theorem h2q3gkp_time (cs S F T : ℕ) :
    T*(38*S+F*(cs*h2q3gDivTime S F)+35*F+30+12)+14 ≤ (cs+42)*h2q3gPickTime S F T := by
  unfold h2q3gPickTime
  set DT := h2q3gDivTime S F with hDT
  have hDT2 : 2 ≤ DT := by
    rw [hDT]; unfold h2q3gDivTime
    calc 2 ≤ 1*2 := by norm_num
      _ ≤ (F+1)*(Nat.log 2 (S+1)+2) := Nat.mul_le_mul (by omega) (by omega)
  set X := (S+1)+(F+1)*DT with hX
  have hY : 38*S+F*(cs*DT)+35*F+30+12 ≤ (cs+42)*X := by
    have h1 : F*(cs*DT) ≤ cs*((F+1)*DT) := by
      calc F*(cs*DT) = cs*(F*DT) := by ring
        _ ≤ cs*((F+1)*DT) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2*(F+1) ≤ (F+1)*DT := by nlinarith
    have : (cs+42)*X = cs*(S+1)+cs*((F+1)*DT)+42*(S+1)+42*((F+1)*DT) := by rw [hX]; ring
    rw [this]
    nlinarith [Nat.zero_le (cs*(S+1))]
  have hX1 : 1 ≤ X := by rw [hX]; omega
  calc T*(38*S+F*(cs*DT)+35*F+30+12)+14 ≤ T*((cs+42)*X)+(cs+42)*X := by
        apply Nat.add_le_add (Nat.mul_le_mul_left _ hY)
        calc 14 ≤ 42*1 := by norm_num
          _ ≤ (cs+42)*X := Nat.mul_le_mul (by omega) hX1
    _ = (cs+42)*((T+1)*X) := by ring

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk7_iends (cs : ℕ) (A : H2Q3GAddr) (hsh : H2Q3GShareSpec cs A P)
    (S F T part wp w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hd : d+8+F ≤ lim.depth) (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (hrows : ∀ τ < T, ∀ i < S, 0 ≤ μ (part+τ*S+i) ∧ μ (part+τ*S+i) < F)
    (hpart : oracleLightDenseSpan live part (T*S)) (hwpS : oracleLightDenseSpan live wp S)
    (hAp : Apart part (T*S) w (h2q3gPickWs F)) (hAw : Apart wp S w (h2q3gPickWs F))
    (hsp : w+h2q3gPickWs F ≤ lim.space) (hpt : part+T*S ≤ lim.space) (hwp : wp+S ≤ lim.space) :
    IEnds lim P d (h2q3gk7Body A.share) ⟨frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)], μ⟩
      live ((cs+42)*h2q3gPickTime S F T) fun σ' r' =>
      SameOn (fun y => y < w ∨ w+h2q3gPickWs F ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
      σ'.loc 0 = (h2q3gPick S F T (fun τ i => (μ (part+τ*S+i)).toNat) (fun j => (μ (wp+j)).toNat) : ℤ) := by
  have hsw := hS.space_le
  have h100 := hS.const_le
  have hPW : h2q3gPickWs F = 4*(F+1)+64 := rfl
  have hspF : w+F ≤ lim.space := by omega
  have hAp' : part+T*S ≤ w ∨ w+F ≤ part := by rcases hAp with h | h <;> [left; right] <;> omega
  have hAw' : wp+S ≤ w ∨ w+F ≤ wp := by rcases hAw with h | h <;> [left; right] <;> omega
  have hmemP : ∀ q < T*S, ((part+q : ℕ) : ℤ) ∈ live := fun q hq => by
    have := hpart (q : ℤ) (by positivity) (by exact_mod_cast hq)
    simpa using this
  have hmemW : ∀ q < S, ((wp+q : ℕ) : ℤ) ∈ live := fun q hq => by
    have := hwpS (q : ℤ) (by positivity) (by exact_mod_cast hq)
    simpa using this
  have hτS : ∀ τ i, τ < T → i < S → τ*S+i < T*S := fun τ i hτ hi => by
    have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτ)
    rw [Nat.succ_mul] at this; omega
  set p : ℕ → Bool := fun τ => h2q3gBal S F (fun i => (μ (part+τ*S+i)).toNat)
    (fun j => (μ (wp+j)).toNat) with hp
  have hpick : h2q3gPick S F T (fun τ i => (μ (part+τ*S+i)).toNat) (fun j => (μ (wp+j)).toNat) =
      ((List.range T).find? p).getD 0 := rfl
  set bb := 38*S+F*(cs*h2q3gDivTime S F)+35*F+30 with hbb
  have htot : T*(bb+12)+14 ≤ (cs+42)*h2q3gPickTime S F T := h2q3gkp_time cs S F T
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by
    have h1 : T ≤ 8*(T+1) := by omega
    have h2 : 8*(T+1) ≤ 8*(T+1)*(S+1) := Nat.le_mul_of_pos_right _ (by omega)
    exact (h1.trans h2).trans (Nat.le_mul_of_pos_right _ (by omega)) : T ≤ 8*(T+1)*(S+1)*(F+1))) hW
  unfold h2q3gk7Body
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ1 r1 => σ1 = ⟨Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)]) 7 0, μ⟩ ∧ r1 = live)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ1 r1 ⟨hσ1, hr1⟩
  subst hσ1; rw [hr1]
  refine IEnds.seq 2 (IEnds.set (e := k 0) (by simpa [Expr.Safe] using (by omega : (0:ℤ) ≤ lim.word))
    (reads_reg rfl) (by simp [Expr.cost])
    (Q := fun σ2 r2 => σ2 = ⟨Function.update (Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(part : ℤ),(wp : ℤ),(w : ℤ)]) 7 0) 8 0, μ⟩ ∧ r2 = live)
    ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
  rintro σ2 r2 ⟨hσ2, hr2⟩
  subst hσ2; rw [hr2]
  refine IEnds.seq (T*(bb+12)+6) (IEnds.for (lim := lim) (P := P) (d := d) (i := 6) (hi := v 2)
    (body := .ite (v 8 =' k 0) (h2q3gkpBody A.share) .skip)
    (Q := fun σ' r' => SameOn (fun y => y < w ∨ w+h2q3gPickWs F ≤ y) μ σ'.mem ∧ live ⊆ r' ∧
      σ'.loc 7 = (((List.range T).find? p).getD 0 : ℕ))
    (fun j σ r => (σ.loc 0 = S ∧ σ.loc 1 = F ∧ σ.loc 2 = T ∧ σ.loc 3 = part ∧ σ.loc 4 = wp ∧
        σ.loc 5 = w) ∧ σ.loc 7 = (((List.range j).find? p).getD 0 : ℕ) ∧
      σ.loc 8 = (if ((List.range j).find? p).isSome then 1 else 0) ∧
      (∀ y, (y < w ∨ w+F ≤ y) → σ.mem y = μ y) ∧ live ⊆ r) T (bb+4) ?_ ?_ ?_ ?_ hTw ?_) ?_ (by omega)
  · refine ⟨⟨by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply]⟩,
      by simp [frame, Function.update_apply], by simp [frame, Function.update_apply],
      fun y hy => rfl, subset_rfl⟩
  · rintro j σ r hj hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    have hcc : (v 8 =' k 0).cost = 3 := by simp [Cond.cost, Expr.cost]
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by rw [hcc]; omega)
    · intro hh
      have h8 : σ.loc 8 = 0 := by simpa [Cond.Holds, Expr.val] using hh
      have hnone : (List.range j).find? p = none := by
        by_contra hne
        have : ((List.range j).find? p).isSome = true := by
          cases hh' : (List.range j).find? p <;> simp_all
        rw [e8] at h8; simp [this] at h8
      have hbody := h2q3gkpBody_iends (P := P) (d := d) cs A hsh σ r S F T part wp w j
        (fun j' => (μ (wp+j')).toNat) (fun i => (μ (part+j*S+i)).toNat) hS e0 e1 e3 e4 e5 hc hj hW
        hd hspF hwp hpt hAw' hAp'
        (fun i hi => by rw [em _ (by rcases hAp' with h | h <;> [left; right] <;> have := hτS j i hj hi <;> omega)]; exact hrows j hj i hi)
        (fun j' hj' => by rw [em _ (by rcases hAw' with h | h <;> [left; right] <;> omega)])
        (fun i hi => by rw [em _ (by rcases hAp' with h | h <;> [left; right] <;> have := hτS j i hj hi <;> omega)])
        (fun j' hj' => er (hmemW j' hj')) (fun i hi => er (by
          have := hmemP (j*S+i) (hτS j i hj hi); simpa [Nat.add_assoc] using this))
      refine (hbody.mono (by rw [hcc]; omega) ?_)
      rintro σ' r' ⟨b1, b7, b8, bm, br⟩
      have hfs := h2q3gkp_find_succ p j
      rw [hnone] at hfs
      have hpj : p j = h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) := rfl
      have hx : ∀ x, x ≠ 7 → x ≠ 8 → x ≠ 9 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 13 → x ≠ 14 →
          σ'.loc x = σ.loc x := b1
      have e7' : σ.loc 7 = 0 := by rw [e7, hnone]; rfl
      have hl7 : σ'.loc 7 = (((List.range (j+1)).find? p).getD 0 : ℕ) := by
        rw [b7, e7', hfs]
        by_cases hb : h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) = true
        · have : p j = true := hb
          simp [this, hb]
        · have : p j = false := by
            rcases Bool.eq_false_or_eq_true (p j) with h | h
            · exact absurd h hb
            · exact h
          simp [this, hb]
      have hl8 : σ'.loc 8 = (if ((List.range (j+1)).find? p).isSome then 1 else 0) := by
        rw [b8, h8, hfs]
        by_cases hb : h2q3gBal S F (fun i => (μ (part+j*S+i)).toNat) (fun j' => (μ (wp+j')).toNat) = true
        · have : p j = true := hb
          simp [this, hb]
        · have : p j = false := by
            rcases Bool.eq_false_or_eq_true (p j) with h | h
            · exact absurd h hb
            · exact h
          simp [this, hb]
      refine ⟨by simpa using hx 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) |>.trans hc,
        ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
      · simpa [Function.update_apply] using (hx 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e0
      · simpa [Function.update_apply] using (hx 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e1
      · simpa [Function.update_apply] using (hx 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e2
      · simpa [Function.update_apply] using (hx 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e3
      · simpa [Function.update_apply] using (hx 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e4
      · simpa [Function.update_apply] using (hx 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans e5
      · simpa [Function.update_apply] using hl7
      · simpa [Function.update_apply] using hl8
      · intro y hy
        exact (bm y hy).trans (em y hy)
      · exact er.trans br
    · intro hh
      have h8 : σ.loc 8 ≠ 0 := by
        intro h; apply hh; simpa [Cond.Holds, Expr.val] using h
      have hsome : ((List.range j).find? p).isSome = true := by
        by_contra hne
        have : ((List.range j).find? p).isSome = false := by simpa using hne
        rw [e8, this] at h8; simp at h8
      have hfs := h2q3gkp_find_succ p j
      have hfs' : (List.range (j+1)).find? p = (List.range j).find? p := by
        rw [hfs]
        cases hh' : (List.range j).find? p with
        | none => rw [hh'] at hsome; simp at hsome
        | some t => simp
      refine IEnds.skip ⟨by simp [hc], ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, em, er⟩
      · simpa [Function.update_apply] using e0
      · simpa [Function.update_apply] using e1
      · simpa [Function.update_apply] using e2
      · simpa [Function.update_apply] using e3
      · simpa [Function.update_apply] using e4
      · simpa [Function.update_apply] using e5
      · simp only [Function.update_apply]; simpa [hfs'] using e7
      · simp only [Function.update_apply]; simpa [hfs'] using e8
  · rintro σ r hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    exact ⟨fun y hy => em y (by rcases hy with h | h <;> [left; right] <;> omega), er, by simpa using e7⟩
  · rintro j σ r hj hc ⟨⟨e0, e1, e2, e3, e4, e5⟩, e7, e8, em, er⟩
    exact ⟨by simp [Expr.Safe], by simp [Expr.val, e2], reads_reg rfl⟩
  · exact le_of_eq (by simp only [Expr.cost]; ring)
  · rintro σ3 r3 ⟨s1, s2, s3⟩
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]; omega) ⟨s1, s2, ?_⟩
    simp [Function.update_apply, Expr.val, s3, hpick]

end

def h2q3gk7Part (cs : ℕ) : H2Q3GPart 1 (fun A _ => A.pick) (fun A P => H2Q3GShareSpec cs A P)
    (H2Q3GPickSpec (cs+42)) where
  lib A := [h2q3gk7Body A.share]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hsh lim d S F T part wp w μ live hS hd hF hW hrows hpart hwpS hAp hAw
      hpt hwp hsp
    have hA : A.pick = base := by simpa using hown 0
    have hP : P[A.pick]? = some (h2q3gk7Body A.share) := by
      rw [hA]; simpa using hinst 0 (by simp)
    refine IMeets.of_body hP ?_
    refine (h2q3gk7_iends cs A hsh S F T part wp w μ live hS hd hW ?_ hpart hwpS hAp hAw hsp hpt hwp).mono
      le_rfl ?_
    · intro τ hτ i hi
      have := hrows τ hτ i hi
      exact ⟨this.1, by exact_mod_cast this.2⟩
    · rintro σ' r' ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3⟩

/-- (G7, M) -/
theorem h2q3g_p7_pick_done : stub_pi% @h2q3g_p7_pick.stmt := fun cs => ⟨cs+42, ⟨h2q3gk7Part cs⟩⟩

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

/-- `rows(S,F,T,out,w)`: frame `[S,F,T,out,w,τ,acc,ret]`. -/
def h2q3gk6Body (row : ℕ) : Stmt :=
  .set 6 (v 3) ;;
  Stmt.for 5 (v 2) (.call row [v 0, v 1, v 5, v 6, v 4] 7 ;; .set 6 (v 6 +' v 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk6_span_step {r : Set ℤ} {out S j : ℕ} (h1 : oracleLightDenseSpan r out (j*S))
    (h2 : oracleLightDenseSpan r ((out+j*S : ℕ) : ℤ) S) : oracleLightDenseSpan r out ((j+1)*S) := by
  intro i hi0 hi
  by_cases hij : i < (j : ℤ)*S
  · exact h1 i hi0 hij
  · have := h2 (i-(j : ℤ)*S) (by omega) (by push_cast at hi ⊢; nlinarith)
    have e : ((out+j*S : ℕ) : ℤ)+(i-(j : ℤ)*S) = out+i := by push_cast; ring
    rwa [e] at this

theorem h2q3gk6_iends (cr : ℕ) (A : H2Q3GAddr) (hrow : H2Q3GRowSpec cr A P)
    (S F T out w : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hd : d+10+F ≤ lim.depth) (hF : 1 ≤ F) (hT : T = (h2q3gFam F S).length)
    (hW : ((8*(T+1)*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word)
    (h1 : out+T*S ≤ w) (h2 : w+h2q3gRowWs S F ≤ lim.space) :
    IEnds lim P d (h2q3gk6Body A.row) ⟨frame [(S : ℤ),(F : ℤ),(T : ℤ),(out : ℤ),(w : ℤ)], μ⟩ live
      ((cr+40)*h2q3gRowsTime S F T)
      fun σ' r' => SameOn (fun y => (y < out ∨ out+T*S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y))
          μ σ'.mem ∧
        live ⊆ r' ∧ oracleLightDenseSpan r' out (T*S) ∧
        ∀ τ < T, ∀ i < S, σ'.mem (out+τ*S+i) = (h2q3gRow F S τ i : ℤ) := by
  have h100 := hS.const_le
  have hsw := hS.space_le
  have hWo : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hwS : w+h2q3gRowWs S F ≤ lim.space := h2
  have hRW : h2q3gRowWs S F = 4*(S+1)*(F+1)+64 := rfl
  set RT := h2q3gRowTime S F T with hRT
  have hRows : 1 ≤ h2q3gRowsTime S F T := by unfold h2q3gRowsTime; exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hRT' : h2q3gRowTime S F (h2q3gFam F S).length = RT := by rw [← hT]
  have hTw : (T : ℤ) ≤ lim.word := by
    have : T ≤ 8*(T+1)*(S+1)*(F+1) := by
      have h3 : 1 ≤ 8*(S+1)*(F+1) := by nlinarith
      calc T ≤ (T+1)*1 := by omega
        _ ≤ (T+1)*(8*(S+1)*(F+1)) := Nat.mul_le_mul_left _ h3
        _ = _ := by ring
    exact le_trans (by exact_mod_cast this) hW
  unfold h2q3gk6Body
  refine IEnds.seq 2 (IEnds.set (e := v 3) (by simp [Expr.Safe, frame])
    (reads_reg rfl) (by simp [Expr.cost]) (Q := fun σ' r' =>
      σ' = ⟨Function.update (frame [(S : ℤ),(F : ℤ),(T : ℤ),(out : ℤ),(w : ℤ)]) 6 (out : ℤ), μ⟩ ∧
        r' = live) ⟨by simp [Expr.val, frame], rfl⟩) ?_ (by nlinarith [hRows])
  rintro σ0 r0 ⟨hσ0, hr0⟩
  subst hσ0; rw [hr0]
  refine IEnds.for (i := 5) (hi := v 2)
    (fun j σ r => σ.loc 0 = S ∧ σ.loc 1 = F ∧ σ.loc 2 = T ∧ σ.loc 3 = out ∧ σ.loc 4 = w ∧
      σ.loc 6 = ((out+j*S : ℕ) : ℤ) ∧
      SameOn (fun y => (y < out ∨ out+j*S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y)) μ σ.mem ∧
      live ⊆ r ∧ oracleLightDenseSpan r out (j*S) ∧
      ∀ τ < j, ∀ i < S, σ.mem (out+τ*S+i) = (h2q3gRow F S τ i : ℤ)) T (cr*RT+20) ?_ ?_ ?_ ?_
    hTw ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y hy => rfl, subset_rfl, ?_, fun τ hτ => by omega⟩
    · intro i hi0 hi; simp at hi; omega
  · rintro j σ r hj hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    have hjS : (j+1)*S ≤ T*S := Nat.mul_le_mul_right _ hj
    have hjS' : j*S+S = (j+1)*S := by ring
    have hcall := hrow lim (d+1) S F j (out+j*S) w σ.mem r hS (by omega) hF (by omega) (by
      rw [← hT]; exact hW) (by omega) h2
    have hres : IEnds lim P d (.call A.row [v 0, v 1, v 5, v 6, v 4] 7) σ r
        (cr*RT+10) fun σ' r' => σ'.loc 5 = j ∧ σ'.loc 0 = S ∧ σ'.loc 1 = F ∧ σ'.loc 2 = T ∧
          σ'.loc 3 = out ∧ σ'.loc 4 = w ∧ σ'.loc 6 = ((out+j*S : ℕ) : ℤ) ∧
          SameOn (fun y => (y < out+j*S ∨ out+j*S+S ≤ y) ∧ (y < w ∨ w+h2q3gRowWs S F ≤ y))
            σ.mem σ'.mem ∧ r ⊆ r' ∧ oracleLightDenseSpan r' (out+j*S : ℕ) S ∧
          ∀ i < S, σ'.mem (out+j*S+i) = (h2q3gRow F S j i : ℤ) := by
      refine IEnds.call (σ := σ) (T' := cr*h2q3gRowTime S F (h2q3gFam F S).length)
        (vals := [(S : ℤ),(F : ℤ),(j : ℤ),((out+j*S : ℕ) : ℤ),(w : ℤ)]) hcall ?_ ?_ ?_ (by omega) ?_ ?_
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [Expr.Safe]
      · simp [Expr.val, a0, a1, hc, a6, a4]
      · intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl
      · simp [Expr.cost]; rw [hRT']; omega
      · intro ret μ' r' ⟨s1, s2, s3, s4⟩
        refine ⟨by simp [hc], by simp [a0], by simp [a1], by simp [a2], by simp [a3], by simp [a4],
          by simp [a6], s1, s2, ?_, s4⟩
        simpa using s3
    refine IEnds.seq (cr*RT+10) hres ?_ (by omega)
    rintro σ' r' ⟨c5,c0,c1,c2,c3,c4,c6,s1,s2,s3,s4⟩
    have hb : (((out+(j+1)*S : ℕ)) : ℤ) ≤ lim.word := hWo _ (by nlinarith)
    have hv : (((out+j*S : ℕ) : ℤ) + (S : ℤ)) = ((out+(j+1)*S : ℕ) : ℤ) := by push_cast; ring
    refine IEnds.set (by
      simp only [Expr.Safe, Expr.val, Op.eval, c6, c0, hv]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hb) (reads_reg rfl)
      (by simp [Expr.cost]) ?_
    refine ⟨c5, ?_⟩
    have e6 : (Expr.val σ' (v 6 +' v 0)) = ((out+(j+1)*S : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, c6, c0, hv]
    have hsc : (j+1)*S = j*S+S := Nat.succ_mul _ _
    refine ⟨by simp [c0], by simp [c1], by simp [c2], by simp [c3], by simp [c4],
      by simp [Expr.val, Op.eval, c6, c0]; push_cast; ring, ?_, hlive.trans s2, ?_, ?_⟩
    · refine SameOn.then hsame s1 (fun y hy => ⟨⟨?_, hy.2⟩, ⟨?_, hy.2⟩⟩)
      · rcases hy.1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rcases hy.1 with h | h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
    · exact h2q3gk6_span_step (fun i a b => s2 (hspan i a b)) s3
    · intro τ hτ i hi
      by_cases hτj : τ < j
      · have hlt : τ*S+i < j*S := by
          have := Nat.mul_le_mul_right S (Nat.succ_le_of_lt hτj)
          rw [Nat.succ_mul] at this; omega
        have hjw : out+(j+1)*S ≤ w := by omega
        have := s1 (out+τ*S+i) ⟨Or.inl (by omega), Or.inl (by omega)⟩
        rw [this]; exact hrows τ hτj i hi
      · obtain rfl : τ = j := by omega
        exact s4 i hi
  · intro σ r hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    exact ⟨hsame, hlive, hspan, hrows⟩
  · rintro j σ r hj hc ⟨a0,a1,a2,a3,a4,a6,hsame,hlive,hspan,hrows⟩
    refine ⟨by simp [Expr.Safe], by simp [Expr.val, a2], reads_reg rfl⟩
  · simp only [Expr.cost, h2q3gRowsTime]
    rw [← hRT]
    have : T * (1 + (cr * RT + 20) + 7) + 1 + 5 + 2 ≤ (cr+40)*((T+1)*(RT+1)) := by nlinarith [Nat.zero_le (T*RT*cr), Nat.zero_le (T*RT), Nat.zero_le RT, Nat.zero_le T, Nat.zero_le cr, Nat.zero_le (T*cr), Nat.zero_le (RT*cr)]
    exact Nat.le_sub_of_add_le this

end

def h2q3gk6Part (cr : ℕ) : H2Q3GPart 1 (fun A _ => A.rows) (fun A P => H2Q3GRowSpec cr A P)
    (H2Q3GRowsSpec (cr+40)) where
  lib A := [h2q3gk6Body A.row]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hrow lim d S F T out w μ live hS hd hF hT hW h1 h2
    have hA : A.rows = base := by simpa using hown 0
    have hP : P[A.rows]? = some (h2q3gk6Body A.row) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP (h2q3gk6_iends cr A hrow S F T out w μ live hS hd hF hT hW h1 h2)

/-- (G6, S) -/
theorem h2q3g_p6_rows_done : stub_pi% @h2q3g_p6_rows.stmt := fun cr => ⟨cr+40, ⟨h2q3gk6Part cr⟩⟩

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

/-- The set-up of `share`: clamp `f`, `X+1`, the two logarithms. -/
def h2q3gk2Pre : Stmt :=
  .ite (v 1 <' v 2) (.set 2 (v 1)) .skip ;;
  slStmt [.set 3 (v 0 +' k 1)] ;; h2q3gkLog 4 5 3 ;;
  .ite (v 1 <' k 2) .skip (h2q3gkLog 6 7 1)

/-- `share(X,F,f)`: frame `[X,F,f]`. -/
def h2q3gk2Body (dv : ℕ) : Stmt :=
  h2q3gk2Pre ;; .while (k 1 <' v 1) (h2q3gk2Round dv)

/-- The `log F` register of the loop. -/
def h2q3gkMF (F : ℕ) : ℕ := if 2 ≤ F then Nat.log 2 F else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The state before the loop. -/
structure H2q3gkPre (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (s : SlSt) : Prop where
  m : s.μ = μ
  r : s.r = live
  r0 : s.ρ 0 = X
  r1 : s.ρ 1 = F
  r2 : s.ρ 2 = min f F
  r5 : s.ρ 5 = Nat.log 2 (X+1)
  r7 : s.ρ 7 = h2q3gkMF F

theorem h2q3gk2_pre (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d h2q3gk2Pre ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live
      (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200)
      fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ r' = live ∧ H2q3gkPre X F f μ live s := by
  have h100 := hS.const_le
  have hB1 : ((2*(X+1)+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : 2*(X+1)+2 ≤ 8*(X+1)*(F+1))) hw
  have hB2 : ((2*F+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : 2*F+2 ≤ 8*(X+1)*(F+1))) hw
  have hXw : ((X+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast (by nlinarith [Nat.zero_le X, Nat.zero_le F] : X+1 ≤ 8*(X+1)*(F+1))) hw
  set s0 : SlSt := ⟨fun x => if x = 0 then X else if x = 1 then F else if x = 2 then min f F else 0,
    μ, live⟩ with hs0
  have hfr : ∀ g : ℕ, (⟨frame [(X : ℤ),(F : ℤ),(g : ℤ)], μ⟩ : State) =
      ⟨fun x => ((if x = 0 then X else if x = 1 then F else if x = 2 then g else 0 : ℕ) : ℤ), μ⟩ := by
    intro g
    simp only [State.mk.injEq, and_true]
    funext x
    rcases x with _ | _ | _ | x <;> simp [frame]
  have hcc : Cond.cost (v 1 <' v 2) = 3 := by simp [Cond.cost, Expr.cost]
  have hcc2 : Cond.cost (v 1 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
  -- clamp
  have hA : IEnds lim P d (.ite (v 1 <' v 2) (.set 2 (v 1)) .skip)
      ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live 10 fun σ' r' => σ' = s0.σ ∧ r' = live := by
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by omega)
    · intro hc
      have hc' : F < f := by
        simp [Cond.Holds, Expr.val, frame] at hc; exact_mod_cast hc
      refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨?_, rfl⟩
      rw [hfr]
      simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
      funext x
      rcases x with _ | _ | _ | x <;> simp [frame, Function.update_apply, Expr.val, hc'.le]
    · intro hc
      have hc' : f ≤ F := by
        by_contra h; apply hc
        simp [Cond.Holds, Expr.val, frame]; exact_mod_cast (by omega : F < f)
      refine IEnds.skip ⟨?_, rfl⟩
      rw [hfr]
      simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
      funext x
      rcases x with _ | _ | _ | x <;> simp [Nat.min_eq_left hc']
  -- X+1
  have hB : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := hw
  have hok1 : slOk (fun _ _ => 0) (fun _ _ => 0) lim P d (8*(X+1)*(F+1)) [.set 3 (v 0 +' k 1)] s0 := by
    simp [slOk, Sl.ok, slRok, slEv, hs0, Sl.step]
    refine ⟨by nlinarith [Nat.zero_le X, Nat.zero_le F], by nlinarith [Nat.zero_le X, Nat.zero_le F]⟩
  have hB1' := slIEnds (lim := lim) (P := P) (d := d) (fun _ _ => 0) (fun _ _ => 0) hB _ s0 hok1
  set s1 := slRun (fun _ _ => 0) [.set 3 (v 0 +' k 1)] s0 with hs1
  have t1 : s1.ρ 3 = X+1 := by simp [hs1, slRun, Sl.step, slEv, hs0]
  have hlog1 := h2q3gkLog_iends (P := P) (d := d) s1 (pw := 4) (lg := 5) (t := 3) (N := X+1)
    (by omega) (by omega) (by omega) t1 (by omega) hB1
  set s2 := h2q3gkLogSt s1 4 5 (X+1) with hs2
  have f2 : ∀ x, x ≠ 4 → x ≠ 5 → s2.ρ x = s1.ρ x := by
    intro x h4 h5; simp [hs2, h2q3gkLogSt, Function.update_apply, h4, h5]
  have f5 : s2.ρ 5 = Nat.log 2 (X+1) := by simp [hs2, h2q3gkLogSt]
  have g0 : ∀ x, x ≠ 3 → s1.ρ x = s0.ρ x := by
    intro x h3; simp [hs1, slRun, Sl.step, slEv, Function.update_apply, h3]
  have m2 : s2.μ = μ := by simp [hs2, h2q3gkLogSt, hs1, slRun, Sl.step, hs0]
  have r2 : s2.r = live := by simp [hs2, h2q3gkLogSt, hs1, slRun, Sl.step, hs0]
  have a0 : s2.ρ 0 = X := by rw [f2 0 (by omega) (by omega), g0 0 (by omega)]; simp [hs0]
  have a1 : s2.ρ 1 = F := by rw [f2 1 (by omega) (by omega), g0 1 (by omega)]; simp [hs0]
  have a2 : s2.ρ 2 = min f F := by rw [f2 2 (by omega) (by omega), g0 2 (by omega)]; simp [hs0]
  have a7 : s2.ρ 7 = 0 := by rw [f2 7 (by omega) (by omega), g0 7 (by omega)]; simp [hs0]
  have hD : IEnds lim P d (.ite (v 1 <' k 2) .skip (h2q3gkLog 6 7 1)) s2.σ s2.r
      (20*h2q3gkMF F+80) fun σ' r' => ∃ s : SlSt, σ' = s.σ ∧ r' = live ∧ H2q3gkPre X F f μ live s := by
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by omega)
    · intro hc
      have hF : F < 2 := by
        have : s2.σ.loc 1 < 2 := by simpa [Cond.Holds, Expr.val] using hc
        simp only [SlSt.σ_loc, a1] at this; exact_mod_cast this
      refine IEnds.skip ⟨s2, rfl, by rw [← r2], ⟨m2, r2, a0, a1, a2, f5, ?_⟩⟩
      simp [a7, h2q3gkMF, show ¬ 2 ≤ F by omega]
    · intro hc
      have hF : 2 ≤ F := by
        by_contra h; apply hc
        simp only [Cond.Holds, Expr.val, SlSt.σ_loc, a1]; exact_mod_cast (by omega : F < 2)
      have hl := h2q3gkLog_iends (P := P) (d := d) s2 (pw := 6) (lg := 7) (t := 1) (N := F)
        (by omega) (by omega) (by omega) a1 (by omega) hB2
      refine hl.mono (by simp [Cond.cost, h2q3gkMF, hF, hcc2]) ?_
      rintro σ' r' ⟨rfl, rfl⟩
      refine ⟨_, rfl, r2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [h2q3gkLogSt, Function.update_apply, m2, r2, a0, a1, a2, f5, h2q3gkMF, hF]
  unfold h2q3gk2Pre
  refine IEnds.seq 10 hA ?_ (by omega)
  rintro σ' r' ⟨hσ, hr⟩
  subst hσ
  rw [hr]
  refine IEnds.seq 20 (hB1'.mono (by simp [slCost, Sl.cost, Expr.cost]) (fun _ _ h => h)) ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq (20*Nat.log 2 (X+1)+60) hlog1 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine hD.mono ?_ (fun _ _ h => h)
  simp [slCost, Sl.cost, Expr.cost] at *
  omega

/-- The loop invariant. -/
def H2q3gkInv (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (n0 i : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  ∃ s : SlSt, σ = s.σ ∧ r = live ∧ s.μ = μ ∧ s.r = live ∧ s.ρ 5 = Nat.log 2 (X+1) ∧
    s.ρ 7 = h2q3gkMF F ∧ s.ρ 2 ≤ s.ρ 1 ∧ s.ρ 1 ≤ F ∧ s.ρ 0 ≤ X ∧
    propShare (s.ρ 0) (s.ρ 1) (s.ρ 2) = propShare X F f ∧ h2q3gShSteps (s.ρ 1) (s.ρ 2) + i = n0

theorem h2q3gShNext_snd (X F f : ℕ) : (h2q3gShNext X F f).2 = (h2q3gShNext 0 F f).2 := by
  unfold h2q3gShNext; split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem h2q3gk2_loop {dv : ℕ} (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) (σ0 : State) (n0 : ℕ)
    (h0 : H2q3gkInv X F f μ live n0 0 σ0 live) :
    IEnds lim P d (.while (k 1 <' v 1) (h2q3gk2Round dv)) σ0 live
      (n0*(3+1+(40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50))+4)
      fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have hcc : Cond.cost (k 1 <' v 1) = 3 := by simp [Cond.cost, Expr.cost]
  set B := 8*(X+1)*(F+1) with hBdef
  have hFB : F ≤ B := by nlinarith [Nat.zero_le X, Nat.zero_le F]
  have hXB : X+1 ≤ B := by nlinarith [Nat.zero_le X, Nat.zero_le F]
  have hXY : 2^Nat.log 2 (X+1) ≤ X+1 := Nat.pow_log_le_self 2 (by omega)
  have hXY' : X+1 < 2^(Nat.log 2 (X+1)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hYle : Nat.log 2 (X+1) ≤ X+1 := Nat.log_le_self 2 _
  refine (IEnds.while (lim := lim) (P := P) (d := d) (c := k 1 <' v 1) (s := h2q3gk2Round dv)
    (σ := σ0) (r := live) (Q := fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live)
    (H2q3gkInv X F f μ live n0) n0 (40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50) h0 ?_ ?_).mono
    (by rw [hcc]) (fun _ _ h => h)
  · rintro i σ r hi ⟨s, rfl, rfl, hm, hr, h5, h7, hf, hF1, hX, hps, hst⟩
    subst hr
    have hF2 : 2 ≤ s.ρ 1 := by
      by_contra hlt
      rw [h2q3gShSteps_le_one (by omega)] at hst; omega
    have hF2' : 2 ≤ F := by omega
    have hmF : h2q3gkMF F = Nat.log 2 F := by simp [h2q3gkMF, hF2']
    have hFl : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
    have hFl' : F < 2^(Nat.log 2 F+1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hLF : Nat.log 2 F ≤ F := Nat.log_le_self 2 _
    have hcond : (k 1 <' v 1).Safe lim s.σ := by simp [Cond.Safe, Expr.Safe]; linarith
    refine ⟨hcond, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
    · simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast hF2
    · rw [hmF] at h7
      have hB' : (B : ℤ) ≤ lim.word := hw
      have key := h2q3gk2_round (d := d) (dv := dv) (B := B) s hS hdv hd hB' hF2
        (by rw [h7]; rw [pow_succ] at hFl'; omega) (by rw [h5]; omega)
        (by rw [h7]; nlinarith) (by
          rw [h5]; have := Nat.mul_le_mul hF1 hXY; nlinarith [Nat.zero_le X, Nat.zero_le F])
        (by have := Nat.mul_le_mul hX hF1; nlinarith [Nat.zero_le X, Nat.zero_le F])
        (by rw [h7]; omega) (by rw [h5]; omega) (by omega) (by omega) hf (by omega)
      refine key.mono ?_ ?_
      · rw [h7, h5, hmF]
      rintro σ' r' ⟨s', rfl, rfl, hm', hr', e5, e7, e0, e1, e2⟩
      have hq : s.ρ 0*(s.ρ 1/2)/s.ρ 1 ≤ s.ρ 0 := by
        apply Nat.div_le_of_le_mul
        calc s.ρ 0*(s.ρ 1/2) ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
          _ = s.ρ 1*s.ρ 0 := Nat.mul_comm _ _
      have hh : s.ρ 1/2 ≤ s.ρ 1 := Nat.div_le_self _ _
      have hnx : (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.2 ≤ (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 ∧
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 ≤ s.ρ 1 ∧
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).1 ≤ s.ρ 0 := by
        unfold h2q3gShNext
        by_cases hlt : s.ρ 2 < s.ρ 1/2 <;> simp [hlt] <;> omega
      have hpn : propShare (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).1
          (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.1 (h2q3gShNext (s.ρ 0) (s.ρ 1) (s.ρ 2)).2.2 =
          propShare (s.ρ 0) (s.ρ 1) (s.ρ 2) := by
        rw [propShare_ge_two hF2]; unfold h2q3gShNext; split_ifs <;> rfl
      have hsn := h2q3gShSteps_ge_two (F := s.ρ 1) (f := s.ρ 2) hF2
      have hNx := h2q3gShNext_snd (s.ρ 0) (s.ρ 1) (s.ρ 2)
      rw [← hNx] at hsn
      refine ⟨s', rfl, rfl, hm'.trans hm, hr', e5.trans h5, by rw [e7, h7, hmF], ?_, ?_, ?_, ?_, ?_⟩
      · rw [e2, e1]; exact hnx.1
      · rw [e1]; exact hnx.2.1.trans hF1
      · rw [e0]; exact hnx.2.2.trans hX
      · rw [e0, e1, e2, hpn, hps]
      · rw [e1, e2]; omega
  · rintro σ r ⟨s, rfl, rfl, hm, hr, h5, h7, hf, hF1, hX, hps, hst⟩
    subst hr
    have hF2 : s.ρ 1 ≤ 1 := by
      by_contra hlt
      have := h2q3gShSteps_ge_two (F := s.ρ 1) (f := s.ρ 2) (by omega)
      omega
    refine ⟨by simp [Cond.Safe, Expr.Safe]; linarith, ?_, ⟨reads_reg rfl, reads_reg rfl⟩, ?_, ?_, ?_⟩
    · simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : ¬ 1 < s.ρ 1)
    · rw [← hps, propShare_le_one hF2]; rfl
    · exact hm
    · rfl

theorem h2q3gk2_time (X F n0 : ℕ) (h1 : F < 2 → n0 = 0)
    (h2 : 2 ≤ F → n0 ≤ Nat.log 2 F+1) :
    (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200) +
      (n0*(3+1+(40*(h2q3gkMF F+1)+40*(Nat.log 2 (X+1)+1)+50))+4) ≤ 1000*h2q3gDivTime X F := by
  unfold h2q3gDivTime
  set Y := Nat.log 2 (X+1) with hY
  by_cases hF : F < 2
  · rw [h1 hF]; simp [h2q3gkMF, show ¬ 2 ≤ F by omega]
    nlinarith [Nat.zero_le F, Nat.zero_le Y]
  · have hF2 : 2 ≤ F := by omega
    have hmF : h2q3gkMF F = Nat.log 2 F := by simp [h2q3gkMF, hF2]
    rw [hmF]
    have hn := h2 hF2
    have hsq := h2q3gLog_sq F (by omega)
    have hlt : Nat.log 2 F < 2^Nat.log 2 F := Nat.lt_two_pow_self
    have hpow : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
    set L := Nat.log 2 F
    have hLF : L+1 ≤ F := by omega
    have hA : n0*(3+1+(40*(L+1)+40*(Y+1)+50)) ≤ (L+1)*(40*L+40*Y+134) := by
      apply Nat.mul_le_mul (by omega) (by omega)
    have hB : (L+1)*(40*L+40*Y+134) ≤ 160*F+40*(F*Y)+134*F := by
      have e : (L+1)*(40*L+40*Y+134) = 40*((L+1)*(L+1)) + 40*((L+1)*Y) + 94*(L+1) := by ring
      have h3 : (L+1)*Y ≤ F*Y := Nat.mul_le_mul_right _ hLF
      omega
    nlinarith [Nat.zero_le Y, Nat.zero_le (F*Y)]

/-- `share`: the body. -/
theorem h2q3gk2_iends {dv : ℕ} (hdv : P[dv]? = some h2q3sDivBody) (hS : Std lim)
    (hd : d < lim.depth) (X F f : ℕ) (μ : ℕ → ℤ) (live : Set ℤ)
    (hw : ((8*(X+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3gk2Body dv) ⟨frame [(X : ℤ),(F : ℤ),(f : ℤ)], μ⟩ live
      (1000*h2q3gDivTime X F)
      fun σ' r' => σ'.loc 0 = (propShare X F f : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have hpre := h2q3gk2_pre (d := d) (P := P) X F f μ live hS hw
  unfold h2q3gk2Body
  have hT := h2q3gk2_time X F (h2q3gShSteps F (min f F))
    (fun h => h2q3gShSteps_le_one (by omega))
    (fun h => h2q3gShSteps_le _ F _ (by
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) F
      omega))
  refine IEnds.seq (20*Nat.log 2 (X+1)+20*h2q3gkMF F+200) hpre ?_ (by omega)
  rintro σ' r' ⟨s, rfl, rfl, hP⟩
  refine (h2q3gk2_loop (d := d) (P := P) (dv := dv) X F f μ r' hS hdv hd hw s.σ
    (h2q3gShSteps F (min f F)) ?_).mono (by omega) (fun _ _ h => h)
  refine ⟨s, rfl, ?_, hP.m, hP.r, hP.r5, hP.r7, ?_, ?_, ?_, ?_, ?_⟩
  · rfl
  · rw [hP.r2, hP.r1]; exact Nat.min_le_right _ _
  · rw [hP.r1]
  · rw [hP.r0]
  · rw [hP.r0, hP.r1, hP.r2]; exact (propShare_clamp F X f).symm
  · rw [hP.r1, hP.r2]; rfl

end

def h2q3gk2Part : H2Q3GPart 1 (fun A _ => A.share) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GShareSpec 1000) where
  lib A := [h2q3gk2Body A.div]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d X F f μ live hS hd hw
    have hA : A.share = base := by simpa using hown 0
    have hP : P[A.share]? = some (h2q3gk2Body A.div) := by
      rw [hA]; simpa using hinst 0 (by simp)
    exact IMeets.of_body hP ((h2q3gk2_iends hdiv hS (by omega) X F f μ live hw).mono le_rfl
      (fun σ' r' h => h))

/-- (G2, M) -/
theorem h2q3g_p2_share_done : stub_pi% @h2q3g_p2_share.stmt := ⟨1000, ⟨h2q3gk2Part⟩⟩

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

/-- The leaf of `tcount` (`F ≤ 1`): `0` for `F = 0`, `min B 1` for `F = 1`. -/
def h2q3gk3Leaf : Stmt :=
  .ite (v 1 <' k 1) (.set 0 (k 0)) (.ite (v 2 <' k 1) (.set 0 (k 0)) (.set 0 (k 1)))

/-- The blocks of the recursion step. -/
def h2q3gk3L2 (dv : ℕ) : List Sl := [.call dv [v 1, k 2, v 5] 6, .set 7 (v 0 +' k 1)]

def h2q3gk3L4 (dv tc : ℕ) : List Sl := [.set 10 (v 0 *' v 6), .call dv [v 10, v 1, v 9] 11, .set 12 (v 0 -' v 11),
    .call tc [v 11, v 6, v 2] 13, .set 14 (v 1 -' v 6), .call tc [v 12, v 14, v 2] 15,
    .set 16 (v 0)]

def h2q3gk3L7 : List Sl := [.set 17 (v 16 *' v 13), .set 17 (v 17 *' v 15)]

/-- The recursion step. Registers `0 S, 1 F, 2 B, 4-5 log F, 6 h, 7 S+1, 8-9 log(S+1), 10 S*h,
11 w, 12 S-w, 13 a, 14 F-h, 15 b, 16 M', 17 product`. -/
def h2q3gk3Big (dv tc : ℕ) : Stmt :=
  h2q3gkLog 4 5 1 ;;
  slStmt (h2q3gk3L2 dv) ;;
  h2q3gkLog 8 9 7 ;;
  slStmt (h2q3gk3L4 dv tc) ;;
  .ite (v 16 <' k 1) (.set 16 (k 1)) (.set 16 (v 16)) ;;
  .ite (v 2 <' v 16) (.set 16 (v 2)) (.set 16 (v 16)) ;;
  slStmt h2q3gk3L7 ;;
  .ite (v 2 <' v 17) (.set 0 (v 2)) (.set 0 (v 17))

/-- `tcount(S,F,B)`: frame `[S,F,B]`. -/
def h2q3gk3Body (dv tc : ℕ) : Stmt :=
  .ite (v 1 <' k 2) h2q3gk3Leaf (h2q3gk3Big dv tc)

/-- The call oracle. -/
def h2q3gk3O (dv tc : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then vals.getD 0 0 / vals.getD 1 0
  else if p = tc then min (vals.getD 2 0) (h2q3gTc (vals.getD 0 0) (vals.getD 1 0)) else 0

def h2q3gk3T (dv tc : ℕ) (p : ℕ) (vals : List ℕ) : ℕ :=
  if p = dv then 40*(vals.getD 2 0+1)
  else if p = tc then h2q3gkV (Nat.log 2 (vals.getD 0 0+1)) (vals.getD 1 0) else 0

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem h2q3gk3_leaf (S F B : ℕ) (μ : ℕ → ℤ) (live : Set ℤ) (hS : Std lim) (hF : F < 2) :
    IEnds lim P d h2q3gk3Leaf ⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ live 20
      fun σ' r' => σ'.loc 0 = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  have c1 : Cond.cost (v 1 <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  have c2 : Cond.cost (v 2 <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  unfold h2q3gk3Leaf
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by omega)
  · intro hc
    have hF0 : F = 0 := by
      simp [Cond.Holds, Expr.val, frame] at hc; omega
    subst hF0
    refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
    simp [h2q3gTc_zero]
  · intro hc
    have hF1 : F = 1 := by
      by_contra h; apply hc
      simp [Cond.Holds, Expr.val, frame]; omega
    subst hF1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by omega)
    · intro hc2
      have hB0 : B = 0 := by
        simp [Cond.Holds, Expr.val, frame] at hc2; omega
      subst hB0
      refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [h2q3gTc_one]
    · intro hc2
      have hB1 : 1 ≤ B := by
        by_contra h; apply hc2
        simp [Cond.Holds, Expr.val, frame]; omega
      refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      simp [h2q3gTc_one, Nat.min_eq_right hB1]

theorem h2q3gk3_ite_min (s : SlSt) (a b c : ℕ) (hS : Std lim) :
    IEnds lim P d (.ite (v b <' v c) (.set a (v b)) (.set a (v c))) s.σ s.r 10
      fun σ' r' => σ' = (⟨Function.update s.ρ a (min (s.ρ b) (s.ρ c)), s.μ, s.r⟩ : SlSt).σ ∧
        r' = s.r := by
  have hc : Cond.cost (v b <' v c) = 3 := by simp [Cond.cost, Expr.cost]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_ (by omega)
  · intro h
    have h' : s.ρ b < s.ρ c := by
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc] at h; exact_mod_cast h
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply, h'.le]
    · simp [Function.update_apply, hy]
  · intro h
    have h' : s.ρ c ≤ s.ρ b := by
      by_contra h2; apply h
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : s.ρ b < s.ρ c)
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply, h']
    · simp [Function.update_apply, hy]

theorem h2q3gk3_ite_max1 (s : SlSt) (a : ℕ) (hS : Std lim) :
    IEnds lim P d (.ite (v a <' k 1) (.set a (k 1)) (.set a (v a))) s.σ s.r 10
      fun σ' r' => σ' = (⟨Function.update s.ρ a (max 1 (s.ρ a)), s.μ, s.r⟩ : SlSt).σ ∧
        r' = s.r := by
  have h100 := hS.const_le
  have hc : Cond.cost (v a <' k 1) = 3 := by simp [Cond.cost, Expr.cost]
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by omega)
  · intro h
    have h' : s.ρ a < 1 := by
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc] at h; exact_mod_cast h
    refine IEnds.set (by simp [Expr.Safe]; linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]
  · intro h
    have h' : 1 ≤ s.ρ a := by
      by_contra h2; apply h
      simp only [Cond.Holds, Expr.val, SlSt.σ_loc]; exact_mod_cast (by omega : s.ρ a < 1)
    refine IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_
    refine ⟨?_, rfl⟩
    simp only [SlSt.σ, State.mk.injEq, and_true, Expr.val]
    funext y
    by_cases hy : y = a
    · subst hy; simp [Function.update_apply]; omega
    · simp [Function.update_apply, hy]

/-- The inductive hypothesis: `tcount` on smaller `F`. -/
def H3IH (lim : Limits) (P : Program) (tc F : ℕ) : Prop :=
  ∀ F' < F, ∀ (S' B' d' : ℕ) (μ' : ℕ → ℤ) (live' : Set ℤ), d'+4+F' ≤ lim.depth →
    (((B'+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word →
    IMeets lim P tc d' [(S' : ℤ),(F' : ℤ),(B' : ℤ)] μ' live' (h2q3gkV (Nat.log 2 (S'+1)) F')
      fun ret μ'' r'' => ret = ((min B' (h2q3gTc S' F') : ℕ) : ℤ) ∧ μ'' = μ' ∧ r'' = live'

theorem h2q3gk3_blk2 {dv tc Bw : ℕ} (s : SlSt) (hS : Std lim) (hdv : P[dv]? = some h2q3sDivBody)
    (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word) (hF2 : 2 ≤ s.ρ 1)
    (hFc : s.ρ 1 < 2*2^(s.ρ 5)) (hW1 : 2*(2*2^(s.ρ 5)) ≤ Bw) (hm5 : s.ρ 5 ≤ Bw)
    (hF : s.ρ 1 ≤ Bw) (hB2 : 2 ≤ Bw) (hS1 : s.ρ 0+1 ≤ Bw) :
    slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw (h2q3gk3L2 dv) s := by
  have hw1 : ((2*(2*2^(s.ρ 5)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW1) hB
  have hmw5 : ((s.ρ 5 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm5) hB
  simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3O, h2q3gk3T, h2q3gk3L2, Function.update_apply]
  refine ⟨⟨hB2, hd, ?_⟩, by omega, by omega⟩
  have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 1) (D := 2)
    (m := s.ρ 5) (μ := s.μ) (r := s.r) hS (by norm_num) hdv hFc hw1 hmw5
  push_cast at this; exact this

theorem h2q3gk3_blk4 {dv tc Bw : ℕ} (hne : tc ≠ dv) (s : SlSt) (hS : Std lim)
    (hdv : P[dv]? = some h2q3sDivBody) (hd : d < lim.depth) (hB : (Bw : ℤ) ≤ lim.word)
    (hF2 : 2 ≤ s.ρ 1) (hh : s.ρ 6 = s.ρ 1/2)
    (hq : s.ρ 0*s.ρ 6 < s.ρ 1*2^(s.ρ 9)) (hW2 : 2*(s.ρ 1*2^(s.ρ 9)) ≤ Bw)
    (hm9 : s.ρ 9 ≤ Bw) (hW3 : s.ρ 0*s.ρ 6 ≤ Bw) (hIH : H3IH lim P tc (s.ρ 1))
    (hdepth : d+4+s.ρ 1 ≤ lim.depth) (hX : s.ρ 0 ≤ Bw) (hF : s.ρ 1 ≤ Bw)
    (hwI : ((Bw : ℕ) : ℤ) ≤ lim.word) (hBw : ∀ S' F', S' ≤ s.ρ 0 → F' ≤ s.ρ 1 →
      (((s.ρ 2+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word) :
    slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw (h2q3gk3L4 dv tc) s := by
  simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3O, h2q3gk3T, h2q3gk3L4, Function.update_apply, hne]
  have hw2 : ((2*(s.ρ 1*2^(s.ρ 9)) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hW2) hB
  have hmw9 : ((s.ρ 9 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hm9) hB
  have hh1 : 1 ≤ s.ρ 6 := by omega
  have hh2 : s.ρ 6 < s.ρ 1 := by omega
  have hwS : s.ρ 0*s.ρ 6/s.ρ 1 ≤ s.ρ 0 := by
    apply Nat.div_le_of_le_mul
    calc s.ρ 0*s.ρ 6 ≤ s.ρ 0*s.ρ 1 := Nat.mul_le_mul_left _ hh2.le
      _ = s.ρ 1*s.ρ 0 := Nat.mul_comm _ _
  have hd' : d < lim.depth := by omega
  refine ⟨hW3, ⟨hd', ?_⟩, ⟨hwS, le_trans hX (Nat.le_add_right _ _)⟩, ⟨hd', ?_⟩, ⟨hh2.le, le_trans hF (Nat.le_add_right _ _)⟩, hd', ?_⟩
  · have := h2q3bDiv_imeets (lim := lim) (P := P) (d := d) (pDiv := dv) (N := s.ρ 0*s.ρ 6)
      (D := s.ρ 1) (m := s.ρ 9) (μ := s.μ) (r := s.r) hS (by omega) hdv hq hw2 hmw9
    push_cast at this; exact this
  · have := hIH (s.ρ 6) hh2 (s.ρ 0*s.ρ 6/s.ρ 1) (s.ρ 2) (d+1) s.μ s.r (by omega)
      (hBw _ _ hwS hh2.le)
    push_cast at this; exact this
  · have := hIH (s.ρ 1 - s.ρ 6) (by omega) (s.ρ 0 - s.ρ 0*s.ρ 6/s.ρ 1) (s.ρ 2) (d+1) s.μ s.r
      (by omega) (hBw _ _ (Nat.sub_le _ _) (Nat.sub_le _ _))
    push_cast at this; exact this

set_option maxHeartbeats 4000000 in
theorem h2q3gk3_big {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (hS : Std lim) (S F B : ℕ) (hd : d+4+F ≤ lim.depth) (hF : 2 ≤ F) (hIH : H3IH lim P tc F)
    (μ : ℕ → ℤ) (live : Set ℤ) (hw : (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (h2q3gk3Big dv tc) ⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ live
      (h2q3gkV (Nat.log 2 (S+1)) F - 4)
      fun σ' r' => σ'.loc 0 = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ σ'.mem = μ ∧ r' = live := by
  have h100 := hS.const_le
  obtain ⟨Bw, hBw⟩ : ∃ Bw, Bw = (B+1)^3+8*(S+1)*(F+1) := ⟨_, rfl⟩
  rw [← hBw] at hw
  have hXa : F+1 ≤ 8*(S+1)*(F+1) := Nat.le_mul_of_pos_left _ (by omega)
  have hXb : 8*(F+1) ≤ 8*(S+1)*(F+1) := Nat.mul_le_mul_right _ (by omega)
  have hXc : 8*(S+1) ≤ 8*(S+1)*(F+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hFB : F ≤ Bw := by rw [hBw]; clear * - hXa; omega
  have hSB : S+1 ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have hB3 : (B+1)^3 ≤ Bw := by rw [hBw]; omega
  have hBB : B ≤ Bw := by
    have : B ≤ (B+1)^3 := le_trans (Nat.le_succ B) (Nat.le_self_pow (by norm_num) _)
    omega
  have hL1 : 2^Nat.log 2 F ≤ F := Nat.pow_log_le_self 2 (by omega)
  have hL2 : F < 2^(Nat.log 2 F+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hY1 : 2^Nat.log 2 (S+1) ≤ S+1 := Nat.pow_log_le_self 2 (by omega)
  have hY2 : S+1 < 2^(Nat.log 2 (S+1)+1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hLF : Nat.log 2 F ≤ F := Nat.log_le_self 2 _
  have hYS : Nat.log 2 (S+1) ≤ S+1 := Nat.log_le_self 2 _
  have hwB : (Bw : ℤ) ≤ lim.word := hw
  have hFB2 : 2*F+2 ≤ Bw := by rw [hBw]; clear * - hXb; omega
  have hSB2 : 2*(S+1)+2 ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have h8F : 8*F ≤ Bw := by rw [hBw]; clear * - hXb; omega
  have h8S : 8*(S+1) ≤ Bw := by rw [hBw]; clear * - hXc; omega
  have hw1 : ((2*F+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hFB2) hwB
  have hw2 : ((2*(S+1)+2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hSB2) hwB
  set s0 : SlSt := ⟨fun x => if x = 0 then S else if x = 1 then F else if x = 2 then B else 0, μ,
    live⟩ with hs0
  have hfr : (⟨frame [(S : ℤ),(F : ℤ),(B : ℤ)], μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, hs0, State.mk.injEq, and_true]
    funext x; rcases x with _ | _ | _ | x <;> simp [frame]
  rw [hfr]
  -- the first logarithm
  have hl1 := h2q3gkLog_iends (P := P) (d := d) s0 (pw := 4) (lg := 5) (t := 1) (N := F)
    (by omega) (by omega) (by omega) (by simp [hs0]) (by omega) hw1
  set s1 := h2q3gkLogSt s0 4 5 F with hs1
  have p1 : ∀ x, x ≠ 4 → x ≠ 5 → s1.ρ x = s0.ρ x := by
    intro x h4 h5; simp [hs1, h2q3gkLogSt, Function.update_apply, h4, h5]
  have a0 : s1.ρ 0 = S := by rw [p1 0 (by omega) (by omega)]; simp [hs0]
  have a1 : s1.ρ 1 = F := by rw [p1 1 (by omega) (by omega)]; simp [hs0]
  have a2 : s1.ρ 2 = B := by rw [p1 2 (by omega) (by omega)]; simp [hs0]
  have a5 : s1.ρ 5 = Nat.log 2 F := by simp [hs1, h2q3gkLogSt]
  have m1 : s1.μ = μ := by simp [hs1, h2q3gkLogSt, hs0]
  have r1 : s1.r = live := by simp [hs1, h2q3gkLogSt, hs0]
  -- block 2
  have hok2 := h2q3gk3_blk2 (d := d) (dv := dv) (tc := tc) (Bw := Bw) s1 hS hdv (by omega) hwB
    (by omega) (by rw [a1, a5]; rw [pow_succ] at hL2; omega)
    (by rw [a5]; omega) (by rw [a5]; omega) (by omega) (by omega)
    (by rw [a0]; omega)
  have h2 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s1 hok2
  set s2 := slRun (h2q3gk3O dv tc) (h2q3gk3L2 dv) s1 with hs2
  have b0 : s2.ρ 0 = S := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a0]
  have b1 : s2.ρ 1 = F := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a1]
  have b2 : s2.ρ 2 = B := by simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a2]
  have b6 : s2.ρ 6 = F/2 := by
    simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a1, a5]
  have b7 : s2.ρ 7 = S+1 := by
    simp [hs2, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L2, Function.update_apply, a0]
  have m2 : s2.μ = μ := by simp [hs2, slRun, Sl.step, h2q3gk3L2, m1]
  have r2 : s2.r = live := by simp [hs2, slRun, Sl.step, h2q3gk3L2, r1]
  have hl2 := h2q3gkLog_iends (P := P) (d := d) s2 (pw := 8) (lg := 9) (t := 7) (N := S+1)
    (by omega) (by omega) (by omega) b7 (by omega) hw2
  set s3 := h2q3gkLogSt s2 8 9 (S+1) with hs3
  have p3 : ∀ x, x ≠ 8 → x ≠ 9 → s3.ρ x = s2.ρ x := by
    intro x h4 h5; simp [hs3, h2q3gkLogSt, Function.update_apply, h4, h5]
  have c0 : s3.ρ 0 = S := by rw [p3 0 (by omega) (by omega)]; exact b0
  have c1 : s3.ρ 1 = F := by rw [p3 1 (by omega) (by omega)]; exact b1
  have c2 : s3.ρ 2 = B := by rw [p3 2 (by omega) (by omega)]; exact b2
  have c6 : s3.ρ 6 = F/2 := by rw [p3 6 (by omega) (by omega)]; exact b6
  have c9 : s3.ρ 9 = Nat.log 2 (S+1) := by simp [hs3, h2q3gkLogSt]
  have m3 : s3.μ = μ := by simp [hs3, h2q3gkLogSt, m2]
  have r3 : s3.r = live := by simp [hs3, h2q3gkLogSt, r2]
  have hhF : F/2 < F := by omega
  have hh1 : 1 ≤ F/2 := by omega
  have hq : S*(F/2) < F*2^(Nat.log 2 (S+1)) := by
    have e1 : (F/2)*2 ≤ F := Nat.div_mul_le_self F 2
    have e2 : S*((F/2)*2) ≤ S*F := Nat.mul_le_mul_left _ e1
    have e3 : S < 2*2^(Nat.log 2 (S+1)) := by rw [pow_succ] at hY2; omega
    have e4 : S*F < 2*2^(Nat.log 2 (S+1))*F := Nat.mul_lt_mul_of_pos_right e3 (by omega)
    have e5 : S*((F/2)*2) = (S*(F/2))*2 := by ring
    have e6 : 2*2^(Nat.log 2 (S+1))*F = (F*2^(Nat.log 2 (S+1)))*2 := by ring
    omega
  have hW2 : 2*(F*2^(Nat.log 2 (S+1))) ≤ Bw := by
    have : F*2^(Nat.log 2 (S+1)) ≤ F*(S+1) := Nat.mul_le_mul_left _ hY1
    have e : 8*(S+1)*(F+1) = 8*(F*(S+1)) + 8*(S+1) := by ring
    rw [hBw, e]; clear * - this; omega
  have hW3 : S*(F/2) ≤ Bw := by
    have : S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
    have e : 8*(S+1)*(F+1) = 8*(S*F)+8*S+8*F+8 := by ring
    rw [hBw, e]; clear * - this; omega
  have hBw' : ∀ S' F', S' ≤ s3.ρ 0 → F' ≤ s3.ρ 1 →
      (((s3.ρ 2+1)^3+8*(S'+1)*(F'+1) : ℕ) : ℤ) ≤ lim.word := by
    intro S' F' hS' hF'
    rw [c0] at hS'; rw [c1] at hF'; rw [c2]
    have key : (B+1)^3+8*(S'+1)*(F'+1) ≤ Bw := by
      rw [hBw]
      have h : 8*(S'+1)*(F'+1) ≤ 8*(S+1)*(F+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 8 (by omega)) (by omega)
      omega
    exact le_trans (by exact_mod_cast key) hwB
  have hok4 := h2q3gk3_blk4 (d := d) (dv := dv) (tc := tc) (Bw := Bw) hne s3 hS hdv (by omega) hwB
    (by omega) (by rw [c6, c1]) (by rw [c0, c6, c9]; exact hq) (by rw [c1, c9]; exact hW2)
    (by rw [c9]; omega) (by rw [c0, c6]; exact hW3) (by rw [c1]; exact hIH) (by rw [c1]; exact hd)
    (by rw [c0]; omega) (by rw [c1]; omega) hwB hBw'
  have h4 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s3 hok4
  set s4 := slRun (h2q3gk3O dv tc) (h2q3gk3L4 dv tc) s3 with hs4
  have d0 : s4.ρ 0 = S := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c6, c9]
  have d2 : s4.ρ 2 = B := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c2]
  have d13 : s4.ρ 13 = min B (h2q3gTc (S*(F/2)/F) (F/2)) := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c2, c6, c9]
  have d15 : s4.ρ 15 = min B (h2q3gTc (S - S*(F/2)/F) (F - F/2)) := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0, c1, c2, c6, c9]
  have d16 : s4.ρ 16 = S := by
    simp [hs4, slRun, Sl.step, slEv, h2q3gk3O, h2q3gk3L4, hne, Function.update_apply, c0]
  have m4 : s4.μ = μ := by simp [hs4, slRun, Sl.step, h2q3gk3L4, m3]
  have r4 : s4.r = live := by simp [hs4, slRun, Sl.step, h2q3gk3L4, r3]
  have h5 := h2q3gk3_ite_max1 (d := d) (P := P) s4 16 hS
  set s5 : SlSt := ⟨Function.update s4.ρ 16 (max 1 (s4.ρ 16)), s4.μ, s4.r⟩ with hs5
  have h6 := h2q3gk3_ite_min (d := d) (P := P) s5 16 2 16 hS
  set s6 : SlSt := ⟨Function.update s5.ρ 16 (min (s5.ρ 2) (s5.ρ 16)), s5.μ, s5.r⟩ with hs6
  have e16 : s6.ρ 16 = min B (max 1 S) := by
    simp [hs6, hs5, Function.update_apply, d2, d16]
  have e13 : s6.ρ 13 = s4.ρ 13 := by simp [hs6, hs5, Function.update_apply]
  have e15 : s6.ρ 15 = s4.ρ 15 := by simp [hs6, hs5, Function.update_apply]
  have e2 : s6.ρ 2 = B := by simp [hs6, hs5, Function.update_apply, d2]
  have eM : s6.μ = μ := by simp [hs6, hs5, m4]
  have eR : s6.r = live := by simp [hs6, hs5, r4]
  have hT1 : 1 ≤ h2q3gTc (S*(F/2)/F) (F/2) := h2q3gTc_pos _ _ hh1
  have hT2 : 1 ≤ h2q3gTc (S - S*(F/2)/F) (F - F/2) := h2q3gTc_pos _ _ (by omega)
  have hBle : ∀ n, min B n ≤ B := fun n => min_le_left _ _
  have hB2 : B*B*B ≤ Bw := by
    have : B*B*B ≤ (B+1)^3 := calc B*B*B = B^3 := by ring
      _ ≤ (B+1)^3 := Nat.pow_le_pow_left (Nat.le_succ B) 3
    omega
  have hok7 : slOk (h2q3gk3O dv tc) (h2q3gk3T dv tc) lim P d Bw h2q3gk3L7 s6 := by
    have h16 : s6.ρ 16 ≤ B := by rw [e16]; exact hBle _
    have h13 : s6.ρ 13 ≤ B := by rw [e13, d13]; exact hBle _
    have h15 : s6.ρ 15 ≤ B := by rw [e15, d15]; exact hBle _
    have p1 : s6.ρ 16 * s6.ρ 13 ≤ B*B := Nat.mul_le_mul h16 h13
    have p2 : s6.ρ 16 * s6.ρ 13 * s6.ρ 15 ≤ B*B*B := Nat.mul_le_mul p1 h15
    have p3 : B*B ≤ B*B*B ∨ B = 0 := by
      rcases Nat.eq_zero_or_pos B with h | h
      · exact Or.inr h
      · exact Or.inl (Nat.le_mul_of_pos_right _ h)
    simp [slOk, Sl.ok, Sl.step, slRok, slEv, h2q3gk3L7, Function.update_apply]
    refine ⟨?_, le_trans p2 hB2⟩
    have hBB2 : B*B ≤ Bw := by
      rcases p3 with h | h
      · exact le_trans h hB2
      · subst h; simp
    exact le_trans p1 hBB2
  have h7 := slIEnds (lim := lim) (P := P) (d := d) (h2q3gk3O dv tc) (h2q3gk3T dv tc) hwB _ s6 hok7
  set s7 := slRun (h2q3gk3O dv tc) h2q3gk3L7 s6 with hs7
  have f17 : s7.ρ 17 = s6.ρ 16 * s6.ρ 13 * s6.ρ 15 := by
    simp [hs7, slRun, Sl.step, slEv, h2q3gk3L7, Function.update_apply]
  have f2 : s7.ρ 2 = B := by simp [hs7, slRun, Sl.step, slEv, h2q3gk3L7, Function.update_apply, e2]
  have fM : s7.μ = μ := by simp [hs7, slRun, Sl.step, h2q3gk3L7, eM]
  have fR : s7.r = live := by simp [hs7, slRun, Sl.step, h2q3gk3L7, eR]
  have h8 := h2q3gk3_ite_min (d := d) (P := P) s7 0 2 17 hS
  set s8 : SlSt := ⟨Function.update s7.ρ 0 (min (s7.ρ 2) (s7.ρ 17)), s7.μ, s7.r⟩ with hs8
  -- the clocks
  have hwle : S*(F/2)/F ≤ S := by
    apply Nat.div_le_of_le_mul
    calc S*(F/2) ≤ S*F := Nat.mul_le_mul_left _ (Nat.div_le_self _ _)
      _ = F*S := Nat.mul_comm _ _
  have hwle1 : S*(F/2)/F+1 ≤ S+1 := by omega
  have hwle2 : S - S*(F/2)/F+1 ≤ S+1 := by
    generalize S*(F/2)/F = t; omega
  have hm1 := h2q3gkV_mono (Y := Nat.log 2 (S+1)) (Y' := Nat.log 2 (S*(F/2)/F+1))
    (Nat.log_mono_right hwle1) (F/2)
  have hm2 := h2q3gkV_mono (Y := Nat.log 2 (S+1)) (Y' := Nat.log 2 (S - S*(F/2)/F+1))
    (Nat.log_mono_right hwle2) (F - F/2)
  have hVs := h2q3gkV_step (Y := Nat.log 2 (S+1)) hF
  have hcost2 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) (h2q3gk3L2 dv) s1 ≤
      40*(Nat.log 2 F+1)+12 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3T, h2q3gk3L2, Sl.step, slEv, Function.update_apply, a5]
    omega
  have hcost4 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) (h2q3gk3L4 dv tc) s3 ≤
      40*(Nat.log 2 (S+1)+1) + h2q3gkV (Nat.log 2 (S+1)) (F/2) +
        h2q3gkV (Nat.log 2 (S+1)) (F-F/2) + 40 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3T, h2q3gk3L4, Sl.step, slEv, hne, h2q3gk3O,
      Function.update_apply, c0, c1, c2, c6, c9]
    omega
  have hcost7 : slCost (h2q3gk3O dv tc) (h2q3gk3T dv tc) h2q3gk3L7 s6 ≤ 10 := by
    simp [slCost, Sl.cost, Expr.cost, h2q3gk3L7, Sl.step]
  have hTc : h2q3gTc S F = max 1 S * h2q3gTc (S*(F/2)/F) (F/2) *
      h2q3gTc (S - S*(F/2)/F) (F - F/2) := h2q3gTc_ge_two hF
  refine IEnds.seq _ hl1 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ hl2 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h4 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h5 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h6 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine IEnds.seq _ h7 ?_ (by omega)
  rintro σ' r' ⟨rfl, rfl⟩
  refine (h8.mono (by omega) ?_)
  rintro σ' r' ⟨rfl, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · have v0 : s8.ρ 0 = min B (min B (max 1 S) * min B (h2q3gTc (S*(F/2)/F) (F/2)) *
        min B (h2q3gTc (S - S*(F/2)/F) (F - F/2))) := by
      simp [hs8, Function.update_apply, f17, f2, e16, e13, e15, d13, d15]
    have key : min B (h2q3gTc S F) = s8.ρ 0 := by
      rw [v0, hTc, ← min_cap3 B _ _ _ (by omega) hT1 hT2]
    rw [SlSt.σ_loc, key]
  · simp [hs8, SlSt.σ, fM]
  · exact fR

theorem h2q3gk3_meets {dv tc : ℕ} (hne : tc ≠ dv) (hdv : P[dv]? = some h2q3sDivBody)
    (htc : P[tc]? = some (h2q3gk3Body dv tc)) (hS : Std lim) :
    ∀ (F S B d : ℕ) (μ : ℕ → ℤ) (live : Set ℤ), d+4+F ≤ lim.depth →
      (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word →
      IMeets lim P tc d [(S : ℤ),(F : ℤ),(B : ℤ)] μ live (h2q3gkV (Nat.log 2 (S+1)) F)
        fun ret μ' r' => ret = ((min B (h2q3gTc S F) : ℕ) : ℤ) ∧ μ' = μ ∧ r' = live := by
  have h100 := hS.const_le
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
    intro S B d μ live hd hw
    have hc : Cond.cost (v 1 <' k 2) = 3 := by simp [Cond.cost, Expr.cost]
    refine IMeets.of_body htc ?_
    unfold h2q3gk3Body
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe, frame]; linarith) ⟨reads_reg rfl, reads_reg rfl⟩
      ?_ ?_ (by unfold h2q3gkV; omega)
    · intro hlt
      have hF : F < 2 := by
        simp [Cond.Holds, Expr.val, frame] at hlt; omega
      refine (h2q3gk3_leaf S F B μ live hS hF).mono ?_ (fun _ _ h => h)
      have : 40*(F+1) ≤ h2q3gkV (Nat.log 2 (S+1)) F := by unfold h2q3gkV; omega
      omega
    · intro hge
      have hF : 2 ≤ F := by
        by_contra h; apply hge
        simp [Cond.Holds, Expr.val, frame]; omega
      refine (h2q3gk3_big hne hdv hS S F B hd hF (fun F' hF' S' B' d' μ' live' hd' hw' =>
        ih F' hF' S' B' d' μ' live' hd' hw') μ live hw).mono ?_ (fun _ _ h => h)
      omega

end

def h2q3gk3Part : H2Q3GPart 1 (fun A _ => A.tcount) (fun A P => H2Q3GDivSpec A P)
    (H2Q3GTcountSpec 1000) where
  lib A := [h2q3gk3Body A.div A.tcount]
  len := 1
  hlen _ := rfl
  ent := ![0]
  spec := by
    intro A P base hown hinst hdiv lim d S F B μ live hS hd hw
    have hA : A.tcount = base := by simpa using hown 0
    have hP : P[A.tcount]? = some (h2q3gk3Body A.div A.tcount) := by
      have h0 := hinst 0 (by simp)
      simp at h0
      rw [← hA] at h0
      exact h0
    have hne : A.tcount ≠ A.div := by
      intro h
      rw [h, hdiv] at hP
      have := Option.some.inj hP
      unfold h2q3gk3Body h2q3sDivBody at this
      cases this
    have hw' : (((B+1)^3+8*(S+1)*(F+1) : ℕ) : ℤ) ≤ lim.word := by
      have : (B+1)^3+8*(S+1)*(F+1) ≤ (B+1)^3+8*(S+1)*(F+1) := le_rfl
      exact_mod_cast hw
    refine ((h2q3gk3_meets hne hdiv hP hS F S B d μ live (by omega) hw').mono
      (le_trans (h2q3gkV_le _ _) (by unfold h2q3gDivTime; exact le_rfl)) ?_)
    rintro ret μ' r' ⟨h1, h2, h3⟩
    exact ⟨by rw [h1, h2q3gFam_length]; push_cast; rfl, h2, h3⟩

/-- (G3, M) -/
theorem h2q3g_p3_tcount_done : stub_pi% @h2q3g_p3_tcount.stmt := ⟨1000, ⟨h2q3gk3Part⟩⟩

end
end Frontier
end APSPResearch

end
