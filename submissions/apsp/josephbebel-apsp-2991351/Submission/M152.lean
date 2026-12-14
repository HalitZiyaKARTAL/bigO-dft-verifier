import Submission.M117
import Submission.M120
import Submission.M124
import Submission.M146
import Submission.M147
import Submission.M149
import Submission.M154
import Submission.M4
import Submission.M6
import Submission.M71
import Submission.M76
import Submission.M79
import Submission.M81
import Submission.M82
import Submission.M84

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (code)

Locals `0 r₀, 1 z, 2 side, 3 oc`, then `4 M, 5 L, 6 k, 7 S, 8 S+8, 9 (S+8)², 10 lc, 11 cnt, 12 tb,
13 pw, 14 rw, 15 r₁, 16 ctx, 17 fb, 18 R, 19 lp, 20 rpp, 21 b, 22 i, 23 j, 24 s, 25 t, 26 slab,
27 bandNo, 28 ti, 29 L+1, 30 two`, after the powers `31 2^L, 32 cat, 33 g, 34 4^L, 35 SrcMax,
36 gt, 37 GateMax, 38 scr, 39 lc+L², 40 cat+1, 41 rk, 42 g+3`, after the catalog `43 B` (a single load); `50` is the
result register of the calls.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- Block A: sizes, the plan chain, the shift pair and the shift ranks. -/
def h2q3k1atrA (b : ℕ) : List Sm :=
  [.ld 4 (v 0 +' k 7), .call (b+1) [v 4] 5, .set 6 (v 5 -' v 4), .set 7 (v 5 +' v 5),
   .set 8 (v 7 +' k 8), .set 9 (v 8 *' v 8), .set 10 (v 3 +' k 16 *' v 9), .ld 11 (v 0 +' k 6),
   .set 12 (v 10 +' v 7 *' v 7 +' v 11), .set 13 (v 12 +' v 11 +' v 11),
   .ld 14 (v 0 +' k 1), .ld 15 (v 14 +' k 1), .ld 16 (v 15 +' k 1), .ld 17 (v 16 +' k 12),
   .ld 18 (v 17 +' k 1), .ld 19 (v 17 +' k 2), .ld 20 (v 17 +' k 3), .ld 21 (v 3 +' k 7),
   .call (b+2) [v 21, v 18, v 4] 22, .set 23 (v 21 -' v 22 *' v 18),
   .ld 24 (v 19 +' v 22), .ld 25 (v 20 +' v 23), .ld 26 (v 3 +' k 5), .ld 27 (v 3 +' k 6),
   .set 28 (v 22), .cset (.eq (v 2) (k 1)) 28 (v 23), .set 29 (v 5 +' k 1), .set 30 (k 2)]

/-- Block B: the addresses of the work area (after the powers are written). -/
def h2q3k1atrB : List Sm :=
  [.ld 31 (v 13 +' v 5), .set 32 (v 13 +' v 29), .set 33 (v 32 +' k 1 +' v 31 +' v 31),
   .set 34 (v 31 *' v 31), .set 35 (k 3 +' k 2 *' (v 31 *' v 34) +' k 8 *' v 34 +' k 64),
   .set 36 (v 33 +' v 35), .set 37 (v 34 +' v 31 +' k 332 *' (v 5 +' k 2) +' k 64),
   .set 38 (v 36 +' v 37), .set 39 (v 10 +' v 5 *' v 5), .set 40 (v 32 +' k 1),
   .set 41 (v 40 +' v 31), .set 42 (v 33 +' k 3)]

def h2q3k1atrBody (b e a1 a2 a3 a4 : ℕ) : Stmt :=
  smStmt (h2q3k1atrA b) ;;
  (.call (b+3) ([13, 29, 30].map v) 50 ;;
  (.set 50 (k 0) ;; (smStmt h2q3k1atrB ;;
  (.call a1 ([4, 6, 39, 13, 32].map v) 50 ;;
  (.set 43 (M (v 32)) ;;
  (.call a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
  (.call a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
  (.call a3 ([4, 6, 43, 42].map v) 50 ;;
  (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))))))

/-- The library at `b`: the driver, `ceil`, `div`, `pow`, then `cells`'s library. -/
def h2q3k1atrLib (b e a1 a2 a3 a4 : ℕ) (X : Program) : Program :=
  [h2q3k1atrBody b e a1 a2 a3 a4, pcCeilBody, h2q3sDivBody, powTableBody] ++ X

theorem h2q3k1atrLib_installed {P : Program} {b e a1 a2 a3 a4 : ℕ} {X : Program}
    (h : Installed P b (h2q3k1atrLib b e a1 a2 a3 a4 X)) :
    P[b]? = some (h2q3k1atrBody b e a1 a2 a3 a4) ∧ P[b+1]? = some pcCeilBody ∧
    P[b+2]? = some h2q3sDivBody ∧ P[b+3]? = some powTableBody ∧ Installed P (b+4) X := by
  have h' := h2Q3K_installed_append h
  obtain ⟨h1, h2⟩ := h'
  have g : ∀ i < 4, P[b+i]? = ([h2q3k1atrBody b e a1 a2 a3 a4, pcCeilBody, h2q3sDivBody,
      powTableBody] : Program)[i]? := fun i hi => h1 i hi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using g 0 (by norm_num)
  · simpa using g 1 (by norm_num)
  · simpa using g 2 (by norm_num)
  · simpa using g 3 (by norm_num)
  · simpa using h2

/-- The oracles of the register calls (`ceil`, `div`). -/
def h2q3k1atrE (b : ℕ) : SmEnv where
  O p vals _ := if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else vals.getD 0 0 / vals.getD 1 0
  Mf _ _ μ := μ
  Rf _ _ r := r
  Tc p vals := if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else 40*(vals.getD 2 0+1)

theorem h2q3k1atrE_O (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) :
    (h2q3k1atrE b).O p vals μ = if p = b+1 then h2q3k1ltCeil (vals.getD 0 0) else
      vals.getD 0 0 / vals.getD 1 0 := rfl
theorem h2q3k1atrE_Mf (b p : ℕ) (vals : List ℕ) (μ : ℕ → ℤ) : (h2q3k1atrE b).Mf p vals μ = μ := rfl
theorem h2q3k1atrE_Rf (b p : ℕ) (vals : List ℕ) (r : Set ℤ) : (h2q3k1atrE b).Rf p vals r = r := rfl
theorem h2q3k1atrE_Tc (b p : ℕ) (vals : List ℕ) :
    (h2q3k1atrE b).Tc p vals = if p = b+1 then 10*h2q3k1ltCeil (vals.getD 0 0)+20 else
      40*(vals.getD 2 0+1) := rfl

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (registers after the blocks)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The facts of the memory read by block A. -/
structure H2Q3K1atrRd (μ : ℕ → ℤ) (r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ) : Prop where
  hM : μ (r₀+7) = (M : ℤ)
  hc : μ (r₀+6) = (cnt : ℤ)
  h14 : μ (r₀+1) = (rw : ℤ)
  h15 : μ (rw+1) = (r1 : ℤ)
  h16 : μ (r1+1) = (ctx : ℤ)
  h17 : μ (ctx+12) = (fb : ℤ)
  h18 : μ (fb+1) = (R : ℤ)
  h19 : μ (fb+2) = (lp : ℤ)
  h20 : μ (fb+3) = (rpp : ℤ)
  h21 : μ (oc+7) = (bb : ℤ)
  h24 : μ (lp+bb/R) = (s : ℤ)
  h25 : μ (rpp+(bb-bb/R*R)) = (t : ℤ)
  h26 : μ (oc+5) = (slab : ℤ)
  h27 : μ (oc+6) = (bn : ℤ)

/-- The registers after block A. -/
theorem h2q3k1atr_A_run (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn) :
    let L := h2q3k1ltCeil M
    let s0 := smRun (h2q3k1atrE b) (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r)
    s0.ρ 0 = r₀ ∧ s0.ρ 2 = side ∧ s0.ρ 3 = oc ∧ s0.ρ 4 = M ∧ s0.ρ 5 = L ∧ s0.ρ 6 = L-M ∧
    s0.ρ 7 = L+L ∧ s0.ρ 8 = L+L+8 ∧ s0.ρ 9 = (L+L+8)*(L+L+8) ∧
    s0.ρ 10 = oc+16*((L+L+8)*(L+L+8)) ∧ s0.ρ 11 = cnt ∧
    s0.ρ 12 = oc+16*((L+L+8)*(L+L+8))+(L+L)*(L+L)+cnt ∧
    s0.ρ 13 = oc+16*((L+L+8)*(L+L+8))+(L+L)*(L+L)+cnt+cnt+cnt ∧
    s0.ρ 14 = rw ∧ s0.ρ 15 = r1 ∧ s0.ρ 16 = ctx ∧ s0.ρ 17 = fb ∧ s0.ρ 18 = R ∧ s0.ρ 19 = lp ∧
    s0.ρ 20 = rpp ∧ s0.ρ 21 = bb ∧ s0.ρ 22 = bb/R ∧ s0.ρ 23 = bb-bb/R*R ∧ s0.ρ 24 = s ∧
    s0.ρ 25 = t ∧ s0.ρ 26 = slab ∧ s0.ρ 27 = bn ∧
    s0.ρ 28 = (if side = 1 then bb-bb/R*R else bb/R) ∧ s0.ρ 29 = L+1 ∧ s0.ρ 30 = 2 ∧
    s0.ρ 50 = 0 ∧ s0.μ = μ ∧ s0.r = r := by
  intro L s0
  obtain ⟨hM, hc, h14, h15, h16, h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, s0, L, h2q3k1atrA, smRun, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, hM, hc, h14, h15, h16, h17, h18, h19, h20, h21, h24, h25, h26, h27,
    Function.update_apply, Cn.b]

theorem h2q3k1atr_pw4 (L : ℕ) : 2^L*2^L = 4^L := by
  rw [← mul_pow]; norm_num

/-- The registers after block B. -/
theorem h2q3k1atr_B_run (b : ℕ) (s : SlSt) (L pw lc : ℕ) (h5 : s.ρ 5 = L) (h13 : s.ρ 13 = pw)
    (h29 : s.ρ 29 = L+1) (h10 : s.ρ 10 = lc) (P : ℕ) (hP : P = 2^L) (hμ : s.μ (pw+L) = (P : ℤ)) :
    let s1 := smRun (h2q3k1atrE b) h2q3k1atrB s
    (∀ x, x < 31 → s1.ρ x = s.ρ x) ∧ s1.ρ 31 = 2^L ∧ s1.ρ 32 = h2q3k1atCatP pw L ∧
    s1.ρ 33 = h2q3k1atSrcP pw L ∧ s1.ρ 34 = 4^L ∧ s1.ρ 35 = h2q3k1atSrcMax L ∧
    s1.ρ 36 = h2q3k1atGateP pw L ∧ s1.ρ 37 = h2q3k1atGateMax L ∧ s1.ρ 38 = h2q3k1atScrP pw L ∧
    s1.ρ 39 = lc+L*L ∧ s1.ρ 40 = h2q3k1atCatP pw L+1 ∧
    s1.ρ 41 = h2q3k1atCatP pw L+1+2^L ∧ s1.ρ 42 = h2q3k1atSrcP pw L+3 ∧
    s1.μ = s.μ ∧ s1.r = s.r := by
  intro s1
  have e4 := h2q3k1atr_pw4 L
  refine ⟨fun x hx => ?_, ?_⟩
  · refine smRun_ρ_ne _ _ _ (fun a ha => ?_)
    simp only [h2q3k1atrB, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Sm.dest] <;> omega
  · simp [s1, h2q3k1atrB, smRun, Sm.step, slEv, h5, h13, h29, h10, hμ, h2q3k1atrE_Mf, h2q3k1atrE_Rf,
      h2q3k1atCatP, h2q3k1atSrcP, h2q3k1atGateP, h2q3k1atScrP, h2q3k1atSrcMax, h2q3k1atGateMax,
      h2q3k1a2CatLen, Function.update_apply, ← e4, planPairC]
    subst hP
    and_intros <;> first | exact True.intro | ring


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the environment of the run)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The fixed hypotheses of the run. -/
structure H2Q3K1atEnv (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) (P : Program) (d : ℕ)
    (A : H2Q3K1a2Addr) (c0 c1 c2 c3 c4 e : ℕ) {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
    (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem₀ mem : ℕ → ℤ) (live₀ live : Set ℤ)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) : Prop where
  pre : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ mem live₀ live o oc
  dep : d+20 ≤ lim.depth
  hpc : ps.pairC ≤ planPairC
  loc : H2Q3K1aLocAt mem live (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp))
  key : H2Q3K1aKeyAt mem live oc (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) b
  pow : P[A.top+3]? = some powTableBody
  cat : H2Q3K1a2CatSpec c1 A P
  src : H2Q3K1a2SrcSpec Q ps c2 A P
  fwht : H2Q3K1a2FwhtSpec c3 A P
  gate : H2Q3K1a2GateSpec Q ps c4 A P
  cells : H2Q3K1atCellsSpec c0 e P
  slabW : ((h2q3k1aSlab z : ℕ) : ℤ) ≤ lim.word
  bnW : ((h2q3k1aBandNo hn source z right : ℕ) : ℤ) ≤ lim.word

section Env

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

theorem H2Q3K1atEnv.std : Std lim := hE.pre.2.1

theorem H2Q3K1atEnv.cnt : 12^(mid x hp+outer x hp) ≤ o.D.count := h2Q3KT_twelve_le_done hE.pre.1

theorem H2Q3K1atEnv.sites : h2QSites x hp = 2*(mid x hp+outer x hp) := by
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hE.pre.1
  simp only [h2QSites]; omega

theorem H2Q3K1atEnv.word : ((2^(20*(mid x hp+outer x hp)+16) : ℕ) : ℤ) ≤ lim.word := by
  obtain ⟨-, hpn, hsp⟩ := h2q3kw_of_rec hE.pre.1
  have h1 := h2q3km_pow_le_W x hp hpn hsp 10 16 (by norm_num) (by norm_num)
  have e : 10*h2QSites x hp+16 = 20*(mid x hp+outer x hp)+16 := by rw [hE.sites]; ring
  rw [e] at h1
  exact le_trans (by exact_mod_cast h1) hE.pre.2.2.2.2.1

theorem H2Q3K1atEnv.space : oc+h2Q3KColWs o.D ≤ lim.space := hE.pre.2.2.2.1

theorem H2Q3K1atEnv.below : ∀ y < oc, mem y = mem₀ y := hE.pre.2.2.2.2.2.1

theorem H2Q3K1atEnv.sub0 : live₀ ⊆ live := hE.pre.2.2.2.2.2.2

end Env

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the invariants between the calls)

After the powers, the catalog, the gate table, the source table and its transform: the memory `m`
agrees with the original outside the work area `[w, E)`, and the tables written so far are intact.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- After the powers. -/
structure H2Q3K1atI1 (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E L : ℕ) : Prop where
  ag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y
  sub : live ⊆ r
  seg : Seg m w (powList 2 (L+1))
  dn : oracleLightDenseSpan r (w : ℤ) ((L+1 : ℕ) : ℤ)

/-- After the catalog. -/
structure H2Q3K1atI2 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (mem m : ℕ → ℤ)
    (live : Set ℤ) (r : Set ℤ) (w E : ℕ) : Prop where
  base : H2Q3K1atI1 mem m live r w E (mid x hp+outer x hp)
  cat : H2Q3K1a2CatAt m r (mid x hp) (outer x hp) (h2q3k1atCatP w (mid x hp+outer x hp))

/-- The gate table at `gt`. -/
def H2Q3K1atGateAt {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (m : ℕ → ℤ) (r : Set ℤ) (gt : ℕ) : Prop :=
  (∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ,
    (h2q3k1a2Sorted (mid x hp) (outer x hp))[ρ]? = some (h2q3k1aMask Q.1) →
    ∀ h : Fin (mid x hp) → Bool,
      m (gt+ρ*2^mid x hp+h2q3k1aBits h) =
        if h2q3k1a2Gate (APSP.PriceCertificate.deterministicBinaryLocatorMatrices (mid x hp)
            (outer x hp) Finset.univ).1 plan.regions plan.sites
            (if right then plan.capR else plan.capL)
            (if right then plan.shiftsR else plan.shiftsL) ti Q h
        then 1 else 0) ∧
  oracleLightDenseSpan r gt ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp)

/-- After the gate table. -/
structure H2Q3K1atI3 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E : ℕ) : Prop where
  base : H2Q3K1atI2 x hp mem m live r w E
  gate : H2Q3K1atGateAt plan right ti m r (h2q3k1atGateP w (mid x hp+outer x hp))

/-- After the source table (`ν` is the table: the source, then its transform). -/
structure H2Q3K1atI4 (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (right : Bool)
    (ti : ℕ) (mem m : ℕ → ℤ) (live : Set ℤ) (r : Set ℤ) (w E : ℕ)
    (v : WalshBandTransform ℤ (mid x hp) (outer x hp)) (bd : ℕ) : Prop where
  base : H2Q3K1atI3 x hp plan right ti mem m live r w E
  src : H2Q3K1a2RTabAt m r (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length v bd
    (h2q3k1atSrcP w (mid x hp+outer x hp)+3)

/-! ## Transfers across a helper's frame -/

theorem h2q3k1atr_ag {mem m m' : ℕ → ℤ} {w E o n : ℕ}
    (hag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y) (hf : ∀ y, Outside o n y → m' y = m y)
    (h1 : w ≤ o) (h2 : o+n ≤ E) : ∀ y, (y < w ∨ E ≤ y) → m' y = mem y := by
  intro y hy
  rw [hf y (by rcases hy with hy | hy <;> [left; right] <;> omega), hag y hy]

theorem h2q3k1atr_seg {m m' : ℕ → ℤ} {a o n : ℕ} {l : List ℤ} (hs : Seg m a l)
    (hf : ∀ y, Outside o n y → m' y = m y) (h1 : a+l.length ≤ o) : Seg m' a l := by
  intro i hi
  rw [hf (a+i) (by left; omega)]
  exact hs i hi

theorem h2q3k1atr_dn {r r' : Set ℤ} {a n : ℤ} (h : oracleLightDenseSpan r a n) (hr : r ⊆ r') :
    oracleLightDenseSpan r' a n := fun i h0 h1 => hr (h i h0 h1)

theorem h2q3k1atr_cat {m m' : ℕ → ℤ} {r r' : Set ℤ} {M k out o : ℕ}
    (hc : H2Q3K1a2CatAt m r M k out) (hr : r ⊆ r') (hf : ∀ y, y < o → m' y = m y)
    (h1 : out+h2q3k1a2CatLen (M+k) ≤ o) (hl : (h2q3k1a2Sorted M k).length ≤ 2^(M+k)) :
    H2Q3K1a2CatAt m' r' M k out := by
  obtain ⟨c1, c2, c3, c4⟩ := hc
  unfold h2q3k1a2CatLen at h1
  refine ⟨?_, fun ρ hρ => ?_, fun j hj => ?_, h2q3k1atr_dn c4 hr⟩
  · rw [hf out (by omega), c1]
  · rw [hf _ (by omega), c2 ρ hρ]
  · rw [hf _ (by omega), c3 j hj]

theorem h2q3k1atr_gate {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {right : Bool}
    {ti : ℕ} {m m' : ℕ → ℤ} {r r' : Set ℤ} {gt o n : ℕ} (hg : H2Q3K1atGateAt plan right ti m r gt)
    (hr : r ⊆ r') (hf : ∀ y, Outside o n y → m' y = m y) (h1 : o+n ≤ gt) :
    H2Q3K1atGateAt plan right ti m' r' gt := by
  refine ⟨fun Q hQ ρ hρ h => ?_, h2q3k1atr_dn hg.2 hr⟩
  rw [hf _ (by right; omega)]
  exact hg.1 Q hQ ρ hρ h

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the layout numbers)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_pow_len (L : ℕ) : (powList 2 L).length = L := by simp [powList]

theorem h2q3k1atr_idx_lt {i n j L : ℕ} (hi : i < n) (hj : j < L) : i*L+j < n*L := by
  have : (i+1)*L ≤ n*L := Nat.mul_le_mul_right _ hi
  nlinarith

theorem h2q3k1atr_fwht_word (M k B : ℕ) (hB : B ≤ 2^(M+k)) :
    2^k*(B*4^(M+k)+1) ≤ 2^(20*(M+k)+16) := by
  have h1 : B*4^(M+k) ≤ 2^(M+k)*4^(M+k) := Nat.mul_le_mul_right _ hB
  have e : 2^(M+k)*4^(M+k) = 2^(3*(M+k)) := by
    rw [pow_mul, ← mul_pow]; norm_num [pow_succ]
  have h2 : 1 ≤ 2^(3*(M+k)) := Nat.one_le_two_pow
  have h3 : B*4^(M+k)+1 ≤ 2^(3*(M+k)+1) := by rw [pow_succ]; omega
  have h4 : 2^k*2^(3*(M+k)+1) ≤ 2^(20*(M+k)+16) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact le_trans (Nat.mul_le_mul_left _ h3) h4

/-- The facts on the layout numbers (`L = M+k`). -/
theorem h2q3k1atr_lay (oc M k cnt L : ℕ) (hL : L = M+k) (hc : 8^(M+k) ≤ cnt) :
    oc ≤ h2q3k1aLc oc (2*L) ∧
    h2q3k1aLc oc (2*L)+L*L+2^L ≤ h2q3k1aTb oc (2*L) cnt ∧
    h2q3k1aTb oc (2*L) cnt+8^L ≤ h2q3k1aWk oc (2*L) cnt ∧
    h2q3k1aTb oc (2*L) cnt+cnt ≤ h2q3k1aWk oc (2*L) cnt ∧
    h2q3k1aWk oc (2*L) cnt+(L+1) = h2q3k1atCatP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1a2CatLen L =
      h2q3k1atSrcP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1atSrcMax L =
      h2q3k1atGateP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*L) cnt) L+h2q3k1atGateMax L =
      h2q3k1atScrP (h2q3k1aWk oc (2*L) cnt) L ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*L) cnt) L+2*(2^M+3*M) =
      h2q3k1atEnd (h2q3k1aWk oc (2*L) cnt) L M ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*L) cnt) L M ≤
      oc+(64*(cnt+1)*(2*L+8)^2+4096*(2*L+8)^2) := by
  subst hL
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := h2q3k1at_pows M k
  have h8 : 2^(M+k) ≤ 8^(M+k) := p5
  have hLL : (M+k)*(M+k) ≤ (2*(M+k))*(2*(M+k)) := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, h2q3k1at_room oc M k cnt hc⟩
  · unfold h2q3k1aLc; exact Nat.le_add_right _ _
  · unfold h2q3k1aTb; omega
  · unfold h2q3k1aWk h2q3k1aTab; omega
  · unfold h2q3k1aWk h2q3k1aTab; omega

section Env

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- The work area of the driver. -/
abbrev h2q3k1atrW (o : H2Q3KObj x hp) (oc : ℕ) : ℕ :=
  h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count

theorem H2Q3K1atEnv.lay : oc ≤ h2q3k1aLc oc (2*(mid x hp+outer x hp)) ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp)+
      2^(mid x hp+outer x hp) ≤ h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤ h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+o.D.count ≤ h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∧
    h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) = h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1a2CatLen (mid x hp+outer x hp) =
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1atSrcMax (mid x hp+outer x hp) =
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+h2q3k1atGateMax (mid x hp+outer x hp) =
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+2*(2^mid x hp+3*mid x hp) =
      h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ≤ oc+h2Q3KColWs o.D ∧
    h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp) ≤ lim.space := by
  have h8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hE.cnt
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ :=
    h2q3k1atr_lay oc (mid x hp) (outer x hp) o.D.count _ rfl h8
  have hCW : h2Q3KColWs o.D = 64*(o.D.count+1)*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2+
      4096*(mid x hp+outer x hp+(mid x hp+outer x hp)+8)^2 := rfl
  have e2 : 2*(mid x hp+outer x hp)+8 = mid x hp+outer x hp+(mid x hp+outer x hp)+8 := by omega
  rw [e2] at l10
  refine ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, ?_, ?_⟩
  · rw [hCW]; exact l10
  · have := hE.space
    rw [hCW] at this
    exact le_trans l10 this

theorem H2Q3K1atEnv.bnd : mid x hp ≤ lim.space ∧ outer x hp ≤ lim.space ∧
    h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count ≤ lim.space ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp)) ≤ lim.space ∧
    h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ lim.space ∧ mid x hp+outer x hp+1 ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1 ≤ lim.space ∧
    h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 ≤ lim.space ∧
    h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) ≤ lim.space ∧
    2^mid x hp ≤ lim.space ∧ o.r₀ ≤ lim.space ∧ oc ≤ lim.space := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  have hL : mid x hp+outer x hp < 2^(mid x hp+outer x hp) := Nat.lt_two_pow_self
  have hM : 2^mid x hp ≤ 2^(mid x hp+outer x hp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hr0 : o.r₀+10 ≤ oc := by
    obtain ⟨F⟩ := h2q3k1ag_facts hE.pre
    exact F.b9.1
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

theorem H2Q3K1atEnv.tiW : (if right then (finProdFinEquiv.symm ⟨b,hb⟩).2.val else
    (finProdFinEquiv.symm ⟨b,hb⟩).1.val) ≤ lim.space := by
  obtain ⟨F, -, -⟩ := h2q3k1atr_facts hE.pre
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, b15, -, -⟩ := hE.bnd
  have h1 := F.b10.1
  have h2 := F.b10.2
  have := (finProdFinEquiv.symm ⟨b,hb⟩).1.isLt
  have := (finProdFinEquiv.symm ⟨b,hb⟩).2.isLt
  cases right <;> simp only [Bool.false_eq_true, ite_true, ite_false, if_true, if_false] <;> omega

theorem H2Q3K1atEnv.loc' : H2Q3K1aLocAt mem live (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))) := by
  have := hE.loc
  rwa [hE.sites] at this

theorem H2Q3K1atEnv.pre2 {m : ℕ → ℤ} {r : Set ℤ} {w E : ℕ} (hag : ∀ y, (y < w ∨ E ≤ y) → m y = mem y)
    (hsub : live ⊆ r) (hoc : oc ≤ w) : H2Q3K1a2Pre Q ps lim hn source plan b hb mem₀ m live₀ r o oc := by
  obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hE.pre
  exact ⟨h1, h2, h3, h4, h5, fun y hy => by rw [hag y (Or.inl (by omega))]; exact hE.below y hy,
    hE.sub0.trans hsub⟩

end Env

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (registers and postcondition between the calls)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Defs

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The shift ranks and the shift index of the side. -/
def h2q3k1atrS (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : ℕ :=
  shiftRank (mid x hp) (plan.shiftsL.get (finProdFinEquiv.symm ⟨b,hb⟩).1)
def h2q3k1atrT (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) : ℕ :=
  shiftRank (mid x hp) (plan.shiftsR.get (finProdFinEquiv.symm ⟨b,hb⟩).2)
def h2q3k1atrTi (plan : Plan x hp) (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length)
    (right : Bool) : ℕ :=
  if right then (finProdFinEquiv.symm ⟨b,hb⟩).2.val else (finProdFinEquiv.symm ⟨b,hb⟩).1.val

/-- The registers (but the catalog count) at the calls. -/
def H2Q3K1atrRegs (r₀ side M k lc tb w s t slab bn ti L : ℕ) (σ : State) : Prop :=
  σ.loc 0 = (r₀ : ℤ) ∧ σ.loc 2 = (side : ℤ) ∧ σ.loc 4 = (M : ℤ) ∧ σ.loc 6 = (k : ℤ) ∧
  σ.loc 10 = (lc : ℤ) ∧ σ.loc 12 = (tb : ℤ) ∧ σ.loc 13 = (w : ℤ) ∧ σ.loc 24 = (s : ℤ) ∧
  σ.loc 25 = (t : ℤ) ∧ σ.loc 26 = (slab : ℤ) ∧ σ.loc 27 = (bn : ℤ) ∧ σ.loc 28 = (ti : ℤ) ∧
  σ.loc 29 = ((L+1 : ℕ) : ℤ) ∧ σ.loc 30 = 2 ∧ σ.loc 32 = ((h2q3k1atCatP w L : ℕ) : ℤ) ∧
  σ.loc 33 = ((h2q3k1atSrcP w L : ℕ) : ℤ) ∧ σ.loc 36 = ((h2q3k1atGateP w L : ℕ) : ℤ) ∧
  σ.loc 38 = ((h2q3k1atScrP w L : ℕ) : ℤ) ∧ σ.loc 39 = ((lc+L*L : ℕ) : ℤ) ∧
  σ.loc 40 = ((h2q3k1atCatP w L+1 : ℕ) : ℤ) ∧
  σ.loc 41 = ((h2q3k1atCatP w L+1+2^L : ℕ) : ℤ) ∧ σ.loc 42 = ((h2q3k1atSrcP w L+3 : ℕ) : ℤ)

theorem H2Q3K1atrRegs.of_eq {r₀ side M k lc tb w s t slab bn ti L : ℕ} {σ σ' : State}
    (h : H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ)
    (hy : ∀ y, y ≠ 50 → σ'.loc y = σ.loc y) :
    H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hy _ (by norm_num)]; assumption)

/-- The postcondition of the run (`S` is the number of sites). -/
def H2Q3K1atrPost (S : ℕ) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (o : H2Q3KObj x hp) (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (μ' : ℕ → ℤ)
    (r' : Set ℤ) : Prop :=
  H2Q3K1aFrame mem μ' oc S o.D.count (oc+h2Q3KColWs o.D) (h2q3k1aTb oc S o.D.count) o.D.count ∧
    live ⊆ r' ∧ H2Q3K1aBandAt μ' r'
      (h2q3k1atGated plan b hb right (h2q3k1a2Phys hp source (h2q3k1aSlab z)
        (h2q3k1aBandNo hn source z right) right)) (h2q3k1aTb oc S o.D.count)

/-- The end of the work area. -/
abbrev h2q3k1atrEnd (o : H2Q3KObj x hp) (oc : ℕ) : ℕ :=
  h2q3k1atEnd (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) (mid x hp)

/-- The physical band of the request. -/
abbrev h2q3k1atrPhys (hn : 0 < x.n) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp)) (right : Bool) :
    WalshBandTransform ℤ (mid x hp) (outer x hp) :=
  h2q3k1a2Phys hp source (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) right

/-- The registers at the calls, for the run's objects. -/
abbrev H2Q3K1atrRegsE (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3KObj x hp)
    (z : Fin (h2QReqs x hp)) (right : Bool) (oc : ℕ) (σ : State) : Prop :=
  H2Q3K1atrRegs o.r₀ (if right then 1 else 0) (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))) (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb)
    (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) (h2q3k1atrTi plan b hb right)
    (mid x hp+outer x hp) σ

end Defs

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the last call: `cells`, then the glue)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

/-- The rank of a mask code. -/
def h2q3k1atrRk (M k : ℕ) (m : ℕ) : ℤ :=
  if m ∈ h2q3k1a2Sorted M k then ((h2q3k1a2Sorted M k).idxOf m : ℤ) else -1

theorem h2q3k1atr_rk_lt (M k m : ℕ) : h2q3k1atrRk M k m < ((h2q3k1a2Sorted M k).length : ℤ) := by
  unfold h2q3k1atrRk
  split_ifs with h
  · exact_mod_cast List.idxOf_lt_length_of_mem h
  · have := Nat.zero_le (h2q3k1a2Sorted M k).length
    omega

/-- The gate table is `0/1`-valued (every cell is the `if` of some rank and middle word). -/
theorem h2q3k1atr_gate_bin {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {right : Bool} {ti : ℕ} {m : ℕ → ℤ} {r : Set ℤ} {gt : ℕ}
    (hg : H2Q3K1atGateAt plan right ti m r gt) :
    ∀ i < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp,
      m (gt+i) = 0 ∨ m (gt+i) = 1 := by
  intro i hi
  have hM : 0 < 2^mid x hp := by positivity
  have hρ : i/2^mid x hp < (h2q3k1a2Sorted (mid x hp) (outer x hp)).length :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have hs := List.getElem?_eq_getElem hρ
  have hmem := List.getElem_mem hρ
  have hmem' := hmem
  unfold h2q3k1a2Sorted at hmem'
  rw [Finset.mem_sort, Finset.mem_map] at hmem'
  obtain ⟨R, hR, hRe⟩ := hmem'
  have hRe' : h2q3k1aMask R.1 = (h2q3k1a2Sorted (mid x hp) (outer x hp))[i/2^mid x hp] := by
    rw [← h2q3k1at_mask_eq R]; exact hRe
  set h := (walshWordIndex (mid x hp)).symm ⟨i % 2^mid x hp, Nat.mod_lt _ hM⟩ with hh
  have hbits : h2q3k1aBits h = i % 2^mid x hp := by
    rw [h2q3k1ab_bits_eq]
    have := (walshWordIndex (mid x hp)).apply_symm_apply ⟨i % 2^mid x hp, Nat.mod_lt _ hM⟩
    rw [← hh] at this
    rw [this]
  have e := hg.1 R hR (i/2^mid x hp) (by rw [hs, hRe']) h
  have hi' : gt+(i/2^mid x hp)*2^mid x hp+h2q3k1aBits h = gt+i := by
    rw [hbits]; have := Nat.div_add_mod i (2^mid x hp); nlinarith
  rw [hi'] at e
  rw [e]
  split_ifs <;> simp

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the transform, then `cells`)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the source table, then the transform)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the gate table, then the source)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- `Γ` at `lc`, from the locator record. -/
theorem H2Q3K1atEnv.gamma {m : ℕ → ℤ} {r : Set ℤ}
    (hag : ∀ y, (y < h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ∨ h2q3k1atrEnd o oc ≤ y) →
      m y = mem y) (hsub : live ⊆ r) :
    H2Q3K1a2GammaAt m r (mid x hp) (outer x hp) (h2q3k1aLc oc (h2QSites x hp)) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨g1, g2, -, g4⟩ := hE.loc
  have hlc : h2q3k1aLc oc (h2QSites x hp) = h2q3k1aLc oc (2*(mid x hp+outer x hp)) := by
    rw [hE.sites]
  have hMM : mid x hp*(mid x hp+outer x hp) ≤ (mid x hp+outer x hp)*(mid x hp+outer x hp) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlt : ∀ q : ℕ, q < (mid x hp+outer x hp)*(mid x hp+outer x hp) →
      h2q3k1aLc oc (h2QSites x hp)+q < h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count := by
    intro q hq
    rw [hlc]
    exact lt_of_lt_of_le (Nat.add_lt_add_left hq _) (le_trans (le_trans (Nat.le_add_right _ _) l2)
      (le_trans (Nat.le_add_right _ _) l3))
  refine ⟨fun i j => ?_, fun i j => ?_, ?_⟩
  · have := h2q3k1atr_idx_lt i.isLt j.isLt
    rw [hag (h2q3k1aLc oc (h2QSites x hp)+i.val*(mid x hp+outer x hp)+j.val)
      (Or.inl (by have := hlt (i.val*(mid x hp+outer x hp)+j.val) (by omega); omega))]
    exact g1 i j
  · have := h2q3k1atr_idx_lt (i := mid x hp+i.val) (n := mid x hp+outer x hp) (j := j.val)
      (L := mid x hp+outer x hp) (by have := i.isLt; omega) j.isLt
    rw [hag (h2q3k1aLc oc (h2QSites x hp)+(mid x hp+i.val)*(mid x hp+outer x hp)+j.val)
      (Or.inl (by have := hlt ((mid x hp+i.val)*(mid x hp+outer x hp)+j.val) (by omega); omega))]
    exact g2 i j
  · have h' : oracleLightDenseSpan live (h2q3k1aLc oc (h2QSites x hp))
        (((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) : ℕ)) := by
      push_cast; exact g4
    have := pcDenseSpan_sub (base' := h2q3k1aLc oc (h2QSites x hp))
      (len' := (mid x hp+outer x hp)*(mid x hp+outer x hp)) h' le_rfl (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    exact h2q3k1atr_dn (by push_cast at this; exact this) hsub

end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the gate table call)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the catalog call, then the count load)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem H2Q3K1atrRegs.of_eq2 {r₀ side M k lc tb w s t slab bn ti L : ℕ} {σ σ' : State}
    (h : H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ)
    (hy : ∀ y, y ≠ 50 → y ≠ 43 → σ'.loc y = σ.loc y) :
    H2Q3K1atrRegs r₀ side M k lc tb w s t slab bn ti L σ' := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [hy _ (by norm_num) (by norm_num)]; assumption)

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (block A is well-formed and cheap)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_ceilCall {lim : Limits} {P : Program} {d b M : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP1 : P[b+1]? = some pcCeilBody) (hceilW : ((20000*(h2q3k1ltCeil M+1) : ℕ) : ℤ) ≤ lim.word) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P (b+1) (d+1) [(M : ℤ)] μ r0 ((h2q3k1atrE b).Tc (b+1) [M])
      fun ret μ' r' => ret = ((h2q3k1ltCeil M : ℕ) : ℤ) ∧ μ' = μ ∧ r ⊆ r' := by
  intro r0 hr0
  refine (h2q3k1lt_ceil hP1 M μ r0 hceilW).mono (by simp [h2q3k1atrE_Tc]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hr0.trans h3⟩

theorem h2q3k1atr_divCall {lim : Limits} {P : Program} {d b M bb R : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hStd : Std lim) (hP2 : P[b+2]? = some h2q3sDivBody) (hR1 : 1 ≤ R) (hbb : bb < R*2^M)
    (hw2 : ((2*(R*2^M) : ℕ) : ℤ) ≤ lim.word) (hMw : (M : ℤ) ≤ lim.word) :
    ∀ r0 : Set ℤ, r ⊆ r0 → IMeets lim P (b+2) (d+1) [(bb : ℤ), (R : ℤ), (M : ℤ)] μ r0
      ((h2q3k1atrE b).Tc (b+2) [bb, R, M])
      fun ret μ' r' => ret = (bb : ℤ) / (R : ℤ) ∧ μ' = μ ∧ r ⊆ r' := by
  intro r0 hr0
  refine (h2q3bDiv_imeets (d := d) hStd hR1 hP2 hbb hw2 hMw).mono (by simp [h2q3k1atrE_Tc]) ?_
  rintro ret μ' r' ⟨h1, h2, h3⟩
  exact ⟨by rw [h1]; push_cast; rfl, h2, h3 ▸ hr0⟩

theorem h2q3k1atr_A_ok {lim : Limits} {P : Program} {d : ℕ} (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn)
    (hStd : Std lim) (hd : d < lim.depth) (hP1 : P[b+1]? = some pcCeilBody)
    (hP2 : P[b+2]? = some h2q3sDivBody) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hceilW : ((20000*(h2q3k1ltCeil M+1) : ℕ) : ℤ) ≤ lim.word)
    (hR1 : 1 ≤ R) (hbb : bb < R*2^M) (hw2 : ((2*(R*2^M) : ℕ) : ℤ) ≤ lim.word)
    (hMw : (M : ℤ) ≤ lim.word) (hML : M ≤ h2q3k1ltCeil M)
    (hW : oc+16*((h2q3k1ltCeil M+h2q3k1ltCeil M+8)*(h2q3k1ltCeil M+h2q3k1ltCeil M+8))+
      (h2q3k1ltCeil M+h2q3k1ltCeil M)*(h2q3k1ltCeil M+h2q3k1ltCeil M)+cnt+cnt+cnt ≤ lim.space)
    (hLs : h2q3k1ltCeil M+h2q3k1ltCeil M+8 ≤ lim.space) (h16 : 16 ≤ lim.space) (hbbs : bb ≤ lim.space) (hRs : R ≤ lim.space)
    (a1 : r₀+7 < lim.space) (a2 : r₀+6 < lim.space) (a3 : r₀+1 < lim.space) (a4 : rw+1 < lim.space)
    (a5 : r1+1 < lim.space) (a6 : ctx+12 < lim.space) (a7 : fb+1 < lim.space) (a8 : fb+2 < lim.space)
    (a9 : fb+3 < lim.space) (a10 : oc+7 < lim.space) (a11 : lp+bb/R < lim.space)
    (a12 : rpp+(bb-bb/R*R) < lim.space) (a13 : oc+5 < lim.space) (a14 : oc+6 < lim.space)
    (l1 : ((r₀+7 : ℕ) : ℤ) ∈ r) (l2 : ((r₀+6 : ℕ) : ℤ) ∈ r) (l3 : ((r₀+1 : ℕ) : ℤ) ∈ r)
    (l4 : ((rw+1 : ℕ) : ℤ) ∈ r) (l5 : ((r1+1 : ℕ) : ℤ) ∈ r) (l6 : ((ctx+12 : ℕ) : ℤ) ∈ r)
    (l7 : ((fb+1 : ℕ) : ℤ) ∈ r) (l8 : ((fb+2 : ℕ) : ℤ) ∈ r) (l9 : ((fb+3 : ℕ) : ℤ) ∈ r)
    (l10 : ((oc+7 : ℕ) : ℤ) ∈ r) (l11 : ((lp+bb/R : ℕ) : ℤ) ∈ r)
    (l12 : ((rpp+(bb-bb/R*R) : ℕ) : ℤ) ∈ r) (l13 : ((oc+5 : ℕ) : ℤ) ∈ r) (l14 : ((oc+6 : ℕ) : ℤ) ∈ r) :
    smOk (h2q3k1atrE b) lim P d lim.space (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r) := by
  obtain ⟨hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, h2q3k1atrA, smOk, Sm.ok, slRok, Cn.ok, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27, Function.update_apply, Cn.b]
  all_goals (and_intros)
  all_goals first
    | omega
    | (push_cast at *; assumption)
    | exact h2q3k1atr_ceilCall hP1 hceilW
    | exact h2q3k1atr_divCall hStd hP2 hR1 hbb hw2 hMw
    | exact Nat.div_mul_le_self _ _
    | exact le_trans (Nat.div_mul_le_self _ _) hbbs

theorem h2q3k1atr_A_cost (b r₀ z side oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hR : H2Q3K1atrRd μ r₀ oc M cnt rw r1 ctx fb R lp rpp bb s t slab bn) :
    smCost (h2q3k1atrE b) (h2q3k1atrA b) (m3init [r₀, z, side, oc] μ r) ≤
      300+10*h2q3k1ltCeil M+40*(M+1) := by
  obtain ⟨hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27⟩ := hR
  by_cases hs1 : side = 1 <;>
  simp [hs1, h2q3k1atrA, smCost, Sm.cost, Sm.step, slEv, m3init, h2q3k1atrE_O, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, h2q3k1atrE_Tc, hM, hc, h14, h15, h16', h17, h18, h19, h20, h21, h24, h25, h26, h27,
    Function.update_apply, Cn.b, Cn.cost, Expr.cost]
  all_goals omega

set_option maxRecDepth 100000 in
theorem h2q3k1atr_B_ok {lim : Limits} {P : Program} {d b : ℕ} (s : SlSt) (L pw lc P2 : ℕ)
    (h5 : s.ρ 5 = L) (h13 : s.ρ 13 = pw) (h29 : s.ρ 29 = L+1) (h10 : s.ρ 10 = lc)
    (hP : P2 = 2^L) (hμ : s.μ (pw+L) = (P2 : ℤ)) (hr : ((pw+L : ℕ) : ℤ) ∈ s.r)
    (hs : pw+L < lim.space) (h64 : 64 ≤ lim.space) (h332 : 332 ≤ lim.space)
    (hE : h2q3k1atScrP pw L ≤ lim.space) (hLL : lc + L*L ≤ lim.space) :
    smOk (h2q3k1atrE b) lim P d lim.space h2q3k1atrB s := by
  have e4 := h2q3k1atr_pw4 L
  subst hP
  have ht : ((2:ℤ)^L).toNat = 2^L := by simpa using Int.toNat_natCast (2^L)
  have e3 : 2^L*(2^L*2^L) = 2^L*4^L := by rw [e4]
  simp [h2q3k1atrB, smOk, Sm.ok, slRok, Sm.step, slEv, h5, h13, h29, h10, hμ, h2q3k1atrE_Mf,
    h2q3k1atrE_Rf, h2q3k1atCatP, h2q3k1atSrcP, h2q3k1atGateP, h2q3k1atScrP, h2q3k1atSrcMax, h2q3k1atGateMax,
    h2q3k1a2CatLen, Function.update_apply, ← e4, planPairC, hs, hr, ht]
  all_goals unfold h2q3k1atScrP h2q3k1atGateP h2q3k1atSrcP h2q3k1atCatP h2q3k1atSrcMax h2q3k1atGateMax h2q3k1a2CatLen planPairC at hE
  all_goals norm_num at hE
  all_goals and_intros
  all_goals first | omega | (push_cast at hr; exact hr)

theorem h2q3k1atr_B_cost {b : ℕ} (s : SlSt) :
    smCost (h2q3k1atrE b) h2q3k1atrB s ≤ 200 := by
  simp [h2q3k1atrB, smCost, Sm.cost, Sm.step, Expr.cost, Function.update_apply]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the powers, then block B)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Tails

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE


end Tails

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the memory reads of block A)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_fin_val {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {b : ℕ}
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) :
    ((finProdFinEquiv.symm ⟨b,hb⟩).1.val = b/plan.shiftsR.length ∧
      (finProdFinEquiv.symm ⟨b,hb⟩).2.val = b % plan.shiftsR.length) := by
  simp [finProdFinEquiv, Fin.divNat, Fin.modNat]

section Rd

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

/-- The reads of block A, as a record. -/
theorem h2q3k1atr_rd : ∃ rw r1 ctx fb lp rpp : ℕ,
    H2Q3K1atrRd mem o.r₀ oc (mid x hp) o.D.count rw r1 ctx fb plan.shiftsR.length lp rpp b
      (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
      (h2q3k1aBandNo hn source z right) ∧
    (o.r₀+7 < oc ∧ o.r₀+6 < oc ∧ o.r₀+1 < oc ∧ rw+1 < oc ∧ r1+1 < oc ∧ ctx+12 < oc ∧
      fb+1 < oc ∧ fb+2 < oc ∧ fb+3 < oc ∧
      lp+b/plan.shiftsR.length < oc ∧ rpp+(b-b/plan.shiftsR.length*plan.shiftsR.length) < oc) ∧
    (((o.r₀+7 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+6 : ℕ) : ℤ) ∈ live ∧ ((o.r₀+1 : ℕ) : ℤ) ∈ live ∧
      ((rw+1 : ℕ) : ℤ) ∈ live ∧ ((r1+1 : ℕ) : ℤ) ∈ live ∧ ((ctx+12 : ℕ) : ℤ) ∈ live ∧
      ((fb+1 : ℕ) : ℤ) ∈ live ∧ ((fb+2 : ℕ) : ℤ) ∈ live ∧ ((fb+3 : ℕ) : ℤ) ∈ live ∧
      ((oc+7 : ℕ) : ℤ) ∈ live ∧ ((lp+b/plan.shiftsR.length : ℕ) : ℤ) ∈ live ∧
      ((rpp+(b-b/plan.shiftsR.length*plan.shiftsR.length) : ℕ) : ℤ) ∈ live ∧
      ((oc+5 : ℕ) : ℤ) ∈ live ∧ ((oc+6 : ℕ) : ℤ) ∈ live) ∧
    plan.shiftsL.length ≤ 2^mid x hp ∧ plan.shiftsR.length ≤ 2^mid x hp := by
  obtain ⟨F, hRm, hRl⟩ := h2q3k1atr_facts hE.pre
  obtain ⟨hRec, hStd, hfr, hsp, hW, hbel, hlv⟩ := hE.pre
  have hseg := hRec.1
  have hden := hRec.2.1
  have hbR : 0 < plan.shiftsR.length := by
    rcases Nat.eq_zero_or_pos plan.shiftsR.length with h | h
    · rw [h] at hb; omega
    · exact h
  have hbL : 0 < plan.shiftsL.length := by
    rcases Nat.eq_zero_or_pos plan.shiftsL.length with h | h
    · rw [h] at hb; omega
    · exact h
  have hdiv : b/plan.shiftsR.length < plan.shiftsL.length :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb)
  have hmod : b % plan.shiftsR.length < plan.shiftsR.length := Nat.mod_lt _ hbR
  have hsub : b - b/plan.shiftsR.length*plan.shiftsR.length = b % plan.shiftsR.length := by
    have := Nat.mod_add_div b plan.shiftsR.length
    rw [mul_comm (b/plan.shiftsR.length)]
    omega
  obtain ⟨hv1, hv2⟩ := h2q3k1atr_fin_val hb
  have hfb6 := F.b3
  have hb7 := F.b7
  have hb8 := F.b8
  have hb4 := F.b4
  have hb5 := F.b5
  obtain ⟨hb91, hb92, hb93⟩ := F.b9
  have hk := hE.key
  have hk0 : mem (oc+5) = (h2q3k1aSlab z : ℤ) := by simpa using hk.1 0 (by simp)
  have hk1 : mem (oc+6) = (h2q3k1aBandNo hn source z right : ℤ) := by simpa using hk.1 1 (by simp)
  have hk2 : mem (oc+7) = (b : ℤ) := by simpa using hk.1 2 (by simp)
  have hl5 : ((oc+5 : ℕ) : ℤ) ∈ live := by simpa using hk.2 0 (by norm_num) (by norm_num)
  have hl6 : ((oc+6 : ℕ) : ℤ) ∈ live := by have := hk.2 1 (by norm_num) (by norm_num); push_cast at this ⊢; rwa [add_assoc, show ((5:ℤ)+1) = 6 by norm_num] at this
  have hl7 : ((oc+7 : ℕ) : ℤ) ∈ live := by have := hk.2 2 (by norm_num) (by norm_num); push_cast at this ⊢; rwa [add_assoc, show ((5:ℤ)+2) = 7 by norm_num] at this
  have hM : mem (o.r₀+7) = (mid x hp : ℤ) := by
    rw [hbel _ (by omega)]
    simpa using hseg 7 (by simp)
  have hc : mem (o.r₀+6) = (o.D.count : ℤ) := by
    rw [hbel _ (by omega)]
    simpa using hseg 6 (by simp)
  have hr7 : ((o.r₀+7 : ℕ) : ℤ) ∈ live := by
    have := hlv (hden 7 (by norm_num) (by norm_num)); simpa using this
  have hr6 : ((o.r₀+6 : ℕ) : ℤ) ∈ live := by
    have := hlv (hden 6 (by norm_num) (by norm_num)); simpa using this
  have hsL := (F.hSL (b/plan.shiftsR.length) hdiv)
  have hsR := (F.hSR (b % plan.shiftsR.length) hmod)
  refine ⟨F.rw, F.r1, F.ctx, F.fb, F.lp, F.rpp, ?_, ?_, ?_, F.b10.1, F.b10.2⟩
  · refine ⟨hM, hc, F.hrw.1, F.hr1.1, F.hctx.1, F.hfb.1, hRm, F.hlp.1, F.hrpp.1, hk2, ?_, ?_, hk0, hk1⟩
    · rw [hsL.1]
      simp [h2q3k1atrS, List.getD_eq_getElem?_getD, hv1, List.getElem?_eq_getElem hdiv]
    · rw [hsub, hsR.1]
      simp [h2q3k1atrT, List.getD_eq_getElem?_getD, hv2, List.getElem?_eq_getElem hmod]
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      by omega, by omega⟩
  · refine ⟨hr7, hr6, F.hrw.2, F.hr1.2, F.hctx.2, F.hfb.2, hRl, F.hlp.2, F.hrpp.2, hl7, hsL.2, ?_,
      hl5, hl6⟩
    rw [hsub]; exact hsR.2

end Rd

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (block A, then the tails)
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

section Main

variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE

theorem H2Q3K1atEnv.ceil : mid x hp+outer x hp = h2q3k1ltCeil (mid x hp) :=
  h2q3k1lt_uniq (pcCeil_facts (mid x hp) _ (pcW_eq x hp)).1

theorem H2Q3K1atEnv.wordN {n : ℕ} (h : n ≤ 2^(20*(mid x hp+outer x hp)+16)) :
    (n : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast h) hE.word

theorem H2Q3K1atEnv.wordN'' {L : ℕ} (hL : mid x hp+outer x hp = L) {n : ℕ} (h : n ≤ 2^(20*L+16)) :
    (n : ℤ) ≤ lim.word := by
  subst hL; exact hE.wordN h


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
# H2 / Q3, bank F1a band: the driver `bTop` (the time bound)
-/

namespace APSPResearch
namespace Frontier

set_option autoImplicit false

theorem h2q3k1atr_time (c0 c1 c2 c3 c4 M outer cnt S : ℕ) (hS : S = 2*(M+outer))
    (hcnt : 12^(M+outer) ≤ cnt) :
    (300+10*(M+outer)+40*(M+1)) +
      ((3+2+(17*(M+outer+1)+8)) + 4 + 200 +
      ((5+2+c1*((M+outer+1)*2^(M+outer))) + 8 +
      ((6+2+c4*((cnt+1)*(S+1)^4)) +
      ((6+2+c2*((cnt+1)*(S+1)^4)) +
      (4+2+c3*((outer+1)*(2^(M+outer)*4^(M+outer)+1))) +
      (11+2+c0*((M+outer+1)*8^(M+outer))))))) ≤
      (1000*(c0+c1+c2+c3+c4+1))*((cnt+1)*(S+1)^4) := by
  set L := M+outer with hL
  have h2 : 2^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h8 : 8^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h28 : 2^L*4^L = 8^L := by rw [← mul_pow]; norm_num
  set Y := (cnt+1)*(S+1)^4 with hY
  set Z := (S+1)*(cnt+1) with hZ
  have hS1 : S+1 ≤ (S+1)^4 := Nat.le_self_pow (by norm_num) _
  have hZY : Z ≤ Y := by rw [hZ, mul_comm]; exact Nat.mul_le_mul_left _ hS1
  have hZ1 : S+1 ≤ Z := Nat.le_mul_of_pos_right _ (by omega)
  have t1 : (L+1)*2^L ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have t3 : (outer+1)*(2^L*4^L+1) ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have t4 : (L+1)*8^L ≤ Z := Nat.mul_le_mul (by omega) (by omega)
  have b1 : c1*((L+1)*2^L) ≤ c1*Y := Nat.mul_le_mul_left _ (t1.trans hZY)
  have b3 : c3*((outer+1)*(2^L*4^L+1)) ≤ c3*Y := Nat.mul_le_mul_left _ (t3.trans hZY)
  have b4 : c0*((L+1)*8^L) ≤ c0*Y := Nat.mul_le_mul_left _ (t4.trans hZY)
  have hc : 300+10*L+40*(M+1)+(3+2+(17*(L+1)+8)+4+200+(5+2+8+(6+2)+(6+2)+(4+2)+(11+2))) ≤ 1000*Y := by
    omega
  nlinarith [b1, b3, b4, hc]

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, bank F1a band: the driver `bTop` (the word bounds of the key, and the assembly)

`h2q3k1at_run_done : type_of% @h2q3k1at_run` is proved here.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

noncomputable section

theorem h2q3k1atr_slab_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hs : 1 ≤ x.s) (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) {lim : Limits}
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (z : Fin (h2QReqs x hp)) :
    ((h2q3k1aSlab z : ℕ) : ℤ) ≤ lim.word := by
  refine le_trans ?_ hW
  have h1 := h2q3k1tp_pow_mul_le x hp hpn hsp 0 3 (by norm_num) (by norm_num)
  have h2 := h2q3wr_len_le hn hs
  have h3 : (finProdFinEquiv.symm z).1.val < x.len := (finProdFinEquiv.symm z).1.isLt
  have h4 : h2q3k1aSlab z ≤ (finProdFinEquiv.symm z).1.val := Nat.div_le_self _ _
  have h5 : x.n^3 ≤ (x.n+1)^3 := Nat.pow_le_pow_left (by omega) _
  simp only [zero_mul, pow_zero, one_mul] at h1
  exact_mod_cast (by omega : h2q3k1aSlab z ≤ h2Q3KW x)

theorem h2q3k1atr_bn_le {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    (hpn : x.p ≤ x.n) (hsp : (x.s*x.p)^4 ≤ x.n) {lim : Limits}
    (hW : ((h2Q3KW x : ℕ) : ℤ) ≤ lim.word) (source : ℕ → ℤ) (z : Fin (h2QReqs x hp))
    (right : Bool) : ((h2q3k1aBandNo hn source z right : ℕ) : ℤ) ≤ lim.word := by
  refine le_trans ?_ hW
  have h1 := h2q3k1tp_pow_mul_le x hp hpn hsp 0 2 (by norm_num) (by norm_num)
  simp only [zero_mul, pow_zero, one_mul] at h1
  have hside : (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).side ≤ x.n :=
    le_trans (oracleUnitSide_bounds hp).2.1 hpn
  have hb : ∀ q : Fin x.n × Fin (oracleUnitPackedLayout x (finProdFinEquiv.symm z).1.val hp).side,
      (finProdFinEquiv q).val < x.n*x.n := fun q =>
    lt_of_lt_of_le (finProdFinEquiv q).isLt (Nat.mul_le_mul_left _ hside)
  have h5 : x.n*x.n ≤ (x.n+1)^2 := by nlinarith
  unfold h2q3k1aBandNo
  simp only []
  have key : ∀ (v w : ℕ), v < x.n*x.n → v/w ≤ h2Q3KW x := fun v w hv =>
    le_trans (Nat.div_le_self _ _) (by omega)
  split_ifs
  · exact_mod_cast key _ _ (hb _)
  · exact_mod_cast key _ _ (hb _)



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop state
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_step_row (b1 b2 c1 c2 : ℕ) (es : List Expr) (x : ℕ) (s : SlSt) :
    Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 es x) s =
      ⟨Function.update s.ρ x (osx5RowFn.O (es.map (slEv s.ρ)) s.μ), osx5RowFn.M (es.map (slEv s.ρ)) s.μ,
        osx5RowFn.R (es.map (slEv s.ρ)) s.r⟩ := by
  unfold osx5rEnv; rw [osx5_step_call]; simp

theorem osx5r_step_unit (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) (es : List Expr) (x : ℕ) (s : SlSt) :
    Sm.step (osx5rEnv b1 b2 c1 c2) (.call b2 es x) s =
      ⟨Function.update s.ρ x (osx5UnitFn.O (es.map (slEv s.ρ)) s.μ), osx5UnitFn.M (es.map (slEv s.ρ)) s.μ,
        osx5UnitFn.R (es.map (slEv s.ρ)) s.r⟩ := by
  unfold osx5rEnv; rw [osx5_step_call]; simp [hb]

/-- The register state after `j` iterations. -/
def osx5rI (p : OSX5RP) (r₀ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (s : SlSt) (j : ℕ) : Prop :=
  s.ρ 0 = r₀ ∧ s.ρ 1 = p.z ∧ s.ρ 2 = p.cat ∧ s.ρ 3 = p.sh ∧ s.ρ 4 = p.pre ∧ s.ρ 5 = p.ws ∧
  s.ρ 8 = p.S ∧ s.ρ 10 = p.F ∧ s.ρ 11 = p.L ∧ s.ρ 12 = p.nmax ∧ s.ρ 16 = p.rowA ∧
  s.ρ 17 = p.qwA ∧ s.ρ 18 = p.cat+p.τ*p.F*(p.L+1)*2 ∧ s.ρ 19 = p.sh+p.z*p.F*p.nmax ∧
  s.ρ 21 = p.pre+p.z*p.F*(p.L+1) ∧ s.ρ 20 = j ∧ s.μ = (p.run (mem, live) j).1 ∧
  s.r = (p.run (mem, live) j).2

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_I0 (E : SmEnv) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    osx5rI p r₀ mem live (smRun E osx5rPre (osx5rS0 p r₀ mem live)) 0 := by
  obtain ⟨a2, l2, c2⟩ := H.c2
  obtain ⟨a3, l3, c3⟩ := H.c3
  obtain ⟨aS, lS, cS⟩ := H.cS
  obtain ⟨aq, lq, cq⟩ := H.cq
  obtain ⟨aF, lF, cF⟩ := H.cF
  obtain ⟨aL, lL, cL⟩ := H.cL
  obtain ⟨an, ln, cn⟩ := H.cn
  obtain ⟨ap, lp, cp⟩ := H.cp
  obtain ⟨ak, lk, ck⟩ := H.ck
  obtain ⟨atx, ltx, ct⟩ := H.ct
  have hr := H.hrowA
  have hq := H.hqwA
  simp [osx5rI, osx5rPre, osx5rS0, smRun, Sm.step, slEv, m3init, Function.update_apply, c2, c3,
    cS, cq, cF, cL, cn, cp, ck, ct, OSX5RP.run, hr, hq]

theorem osx5rEnv_row (b1 b2 c1 c2 : ℕ) :
    (osx5rEnv b1 b2 c1 c2).O b1 = osx5RowFn.O ∧ (osx5rEnv b1 b2 c1 c2).Mf b1 = osx5RowFn.M ∧
      (osx5rEnv b1 b2 c1 c2).Rf b1 = osx5RowFn.R ∧ (osx5rEnv b1 b2 c1 c2).Tc b1 = fun a => c1 * osx5RowFn.T a := by
  simp [osx5rEnv, osx5Env]

theorem osx5rEnv_unit (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) :
    (osx5rEnv b1 b2 c1 c2).O b2 = osx5UnitFn.O ∧ (osx5rEnv b1 b2 c1 c2).Mf b2 = osx5UnitFn.M ∧
      (osx5rEnv b1 b2 c1 c2).Rf b2 = osx5UnitFn.R ∧ (osx5rEnv b1 b2 c1 c2).Tc b2 = fun a => c2 * osx5UnitFn.T a := by
  simp [osx5rEnv, osx5Env, hb]

theorem osx5r_iter (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1) (s : SlSt) (j : ℕ)
    (hI : osx5rI p r₀ mem live s j) :
    osx5rI p r₀ mem live
      { smRun (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s with
        ρ := Function.update (smRun (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s).ρ 20 (j+1) } (j+1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hI
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  have hstep : p.run (mem, live) (j+1) = p.step j (p.run (mem, live) j) := rfl
  simp [osx5rI, osx5rBody, smRun, osx5r_step_row, osx5r_step_unit b1 b2 c1 c2 hb, Sm.step, slEv,
    Function.update_apply, h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20,
    hm, hr, hstep, OSX5RP.step, OSX5RP.unitArgs, OSX5RP.rowArgs, List.map_cons, List.map_nil,
    (osx5rEnv_row b1 b2 c1 c2).1, (osx5rEnv_row b1 b2 c1 c2).2.1, (osx5rEnv_row b1 b2 c1 c2).2.2.1,
    (osx5rEnv_unit b1 b2 c1 c2 hb).1, (osx5rEnv_unit b1 b2 c1 c2 hb).2.1, (osx5rEnv_unit b1 b2 c1 c2 hb).2.2.1,
    e1, e2, e3]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the loop
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_ok_row {lim : Limits} {P : Program} {d B c1 : ℕ} (b1 b2 c2 x : ℕ) (hF : osx5RowFn.Spec c1 P b1)
    (hstd : Std lim) (hdep : d < lim.depth) (es : List Expr) (s : SlSt)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : osx5RowFn.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r) :
    Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b1 es x) s := by
  have hRs : s.r ⊆ osx5RowFn.R (es.map (slEv s.ρ)) s.r := Set.subset_union_left
  have := osx5_ok_call (fn := fun b => if b = b1 then osx5RowFn else osx5UnitFn)
    (cs := fun b => if b = b1 then c1 else c2) (lim := lim) (P := P) (d := d) (B := B) b1 x es
    (by simpa using hF) hstd hdep s hes (by simpa using hy) (by simpa using hRs)
  exact this

theorem osx5r_ok_unit {lim : Limits} {P : Program} {d B c2 : ℕ} (b1 b2 c1 x : ℕ) (hb : b2 ≠ b1)
    (hF : osx5UnitFn.Spec c2 P b2)
    (hstd : Std lim) (hdep : d < lim.depth) (es : List Expr) (s : SlSt)
    (hes : ∀ e ∈ es, slRok s.ρ B e) (hy : osx5UnitFn.hyp lim (d+1) (es.map (slEv s.ρ)) s.μ s.r) :
    Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b2 es x) s := by
  have hRs : s.r ⊆ osx5UnitFn.R (es.map (slEv s.ρ)) s.r := by
    unfold osx5UnitFn; exact fun x hx => Or.inl (Or.inl (Or.inl hx))
  have := osx5_ok_call (fn := fun b => if b = b1 then osx5RowFn else osx5UnitFn)
    (cs := fun b => if b = b1 then c1 else c2) (lim := lim) (P := P) (d := d) (B := B) b2 x es
    (by simpa [hb] using hF) hstd hdep s hes (by simpa [hb] using hy) (by simpa [hb] using hRs)
  exact this

theorem osx5r_I_iter (b1 b2 c1 c2 : ℕ) (hb : b2 ≠ b1)
    (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    ∀ j, osx5rI p r₀ mem live
      (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
        (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (osx5rS0 p r₀ mem live)) j) j
  | 0 => by
    have h := osx5r_I0 (osx5rEnv b1 b2 c1 c2) H
    obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := h
    simp [smIter, osx5rI, Function.update_apply, h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17,
      h18, h19, h21, hm, hr]
  | j+1 => by
    have := osx5r_iter b1 b2 c1 c2 hb _ j (osx5r_I_iter b1 b2 c1 c2 hb H j)
    simpa [smIter] using this

theorem osx5r_body_ok {P : Program} {d : ℕ} (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (hd : d+4 ≤ lim.depth) (hF1 : osx5RowFn.Spec c1 P b1)
    (hF2 : osx5UnitFn.Spec c2 P b2) (j : ℕ) (hj : j < p.F) (s : SlSt)
    (hs : osx5rI p r₀ mem live s j) (hI : OSX5RInv p mem live U q j (p.run (mem, live) j)) :
    smOk (osx5rEnv b1 b2 c1 c2) lim P d lim.word.toNat (osx5rBody b1 b2) s := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hs
  have hrow := W.row_hyp hI hj (d+1)
  have hunit := W.unit_hyp hI hj (d+1) (by omega)
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  set B := lim.word.toNat with hBdef
  set n1 := osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1 with hn1
  set μ1 := osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1 with hμ1
  set r1 := osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2 with hr1
  have hargs1 : [v 8, v 16, v 17, v 20, v 5].map (slEv s.ρ) = p.rowArgs j := by
    simp [slEv, h8, h16, h17, h20, h5, OSX5RP.rowArgs]
  have hs1 : Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s =
      ⟨Function.update s.ρ 22 n1, μ1, r1⟩ := by
    rw [osx5r_step_row, hargs1, hm, hr]
  have hs2 : Sm.step (osx5rEnv b1 b2 c1 c2)
      (.set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2))) ⟨Function.update s.ρ 22 n1, μ1, r1⟩ =
      ⟨Function.update (Function.update s.ρ 22 n1) 23 (p.catF j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h18, h20, h11, ← e1, Function.update_apply]
  have hs3 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 24 (v 19 +' (v 20 *' v 12)))
      ⟨Function.update (Function.update s.ρ 22 n1) 23 (p.catF j), μ1, r1⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24 (p.shS j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h19, h20, h12, ← e2, Function.update_apply]
  have hs4 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 25 (v 21 +' (v 20 *' (v 11 +' k 1))))
      ⟨Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24 (p.shS j), μ1, r1⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j), μ1, r1⟩ := by
    simp [Sm.step, slEv, h21, h20, h11, ← e3, Function.update_apply]
  have hjL : j*(p.L+1)*2 ≤ p.catF j := by omega
  have hjn : j*p.nmax ≤ p.shS j := by omega
  have hjp : j*(p.L+1) ≤ p.preS j := by omega
  have hE := (W.catU ⟨j, hj⟩).hE
  rw [W.hUL ⟨j, hj⟩] at hE
  simp only [Fin.val_mk] at hE
  have := W.hB; have := W.lay1; have := W.lay2; have := W.lay3; have := W.lay4; have := W.hsp
  have := W.shS_le j hj; have := W.preS_le j hj; have := W.preS_ge j; have := W.shS_ge j
  have hcf : p.catF j ≤ B := by omega
  have hsf : p.shS j ≤ B := by omega
  have hpf : p.preS j ≤ B := by omega
  have hjL' : j*(p.L+1) ≤ B := by omega
  have hjL2 : j*(p.L+1)*2 ≤ B := by omega
  have hjn' : j*p.nmax ≤ B := by omega
  have hL1 : p.L+1 ≤ B := by omega
  have hB2 : 2 ≤ B := by have := W.std.2; omega
  have hB1 : 1 ≤ B := by omega
  have ok1 : Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s :=
    osx5r_ok_row b1 b2 c2 22 hF1 W.std (by omega) _ s
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [slRok])
      (by rw [hargs1, hm, hr]; exact hrow)
  have hargs2 : [v 22, v 5, v 23, v 11, v 12, v 24, v 25].map (slEv
      (Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j))) = p.unitArgs n1 j := by
    simp [slEv, Function.update_apply, h5, h11, h12, OSX5RP.unitArgs]
  have ok5 : Sm.ok (osx5rEnv b1 b2 c1 c2) lim P d B (.call b2 [v 22, v 5, v 23, v 11, v 12, v 24, v 25] 26)
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22 n1) 23 (p.catF j)) 24
        (p.shS j)) 25 (p.preS j), μ1, r1⟩ :=
    osx5r_ok_unit b1 b2 c1 26 hb hF2 W.std (by omega) _ _
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [slRok])
      (by rw [hargs2]; exact hunit)
  simp only [smOk, osx5rBody, hs1, hs2, hs3, hs4]
  refine ⟨ok1, ?_, ?_, ?_, ok5, trivial⟩
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h18, h20, h11, ← e1]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h19, h20, h12, ← e2]
    omega
  · simp [Sm.ok, slRok, slEv, Function.update_apply, h21, h20, h11, ← e3]
    omega

theorem osx5r_body_cost (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (j : ℕ) (hj : j < p.F) (s : SlSt)
    (hs : osx5rI p r₀ mem live s j) (hI : OSX5RInv p mem live U q j (p.run (mem, live) j)) :
    smCost (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) s ≤
      200+c1*(p.S+1)+c2*(h2Q3OSReqW (U ⟨j, hj⟩).n p.L+p.nmax+p.L+2) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h8, h10, h11, h12, h16, h17, h18, h19, h21, h20, hm, hr⟩ := hs
  obtain ⟨o1, o2, o3, o4, o5⟩ := W.row_out hI hj
  have hargs1 : [v 8, v 16, v 17, v 20, v 5].map (slEv s.ρ) = p.rowArgs j := by
    simp [slEv, h8, h16, h17, h20, h5, OSX5RP.rowArgs]
  have hs1 : Sm.step (osx5rEnv b1 b2 c1 c2) (.call b1 [v 8, v 16, v 17, v 20, v 5] 22) s =
      ⟨Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    rw [osx5r_step_row, hargs1, hm, hr]
  have hargs2 : [v 22, v 5, v 23, v 11, v 12, v 24, v 25].map (slEv
      (Function.update (Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j)) 25
        (p.preS j))) = p.unitArgs (U ⟨j, hj⟩).n j := by
    rw [← o1]
    simp [slEv, Function.update_apply, h5, h11, h12, OSX5RP.unitArgs]
  have e1 : p.cat+p.τ*p.F*(p.L+1)*2+j*(p.L+1)*2 = p.catF j := by unfold OSX5RP.catF; ring
  have e2 : p.sh+p.z*p.F*p.nmax+j*p.nmax = p.shS j := by unfold OSX5RP.shS; ring
  have e3 : p.pre+p.z*p.F*(p.L+1)+j*(p.L+1) = p.preS j := by unfold OSX5RP.preS; ring
  have hs2 : Sm.step (osx5rEnv b1 b2 c1 c2)
      (.set 23 (v 18 +' ((v 20 *' (v 11 +' k 1)) *' k 2)))
      ⟨Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23
        (p.catF j), osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h18, h20, h11, ← e1, Function.update_apply]
  have hs3 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 24 (v 19 +' (v 20 *' v 12)))
      ⟨Function.update (Function.update s.ρ 22 (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23
        (p.catF j), osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h19, h20, h12, ← e2, Function.update_apply]
  have hs4 : Sm.step (osx5rEnv b1 b2 c1 c2) (.set 25 (v 21 +' (v 20 *' (v 11 +' k 1))))
      ⟨Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ =
      ⟨Function.update (Function.update (Function.update (Function.update s.ρ 22
        (osx5RowFn.O (p.rowArgs j) (p.run (mem, live) j).1)) 23 (p.catF j)) 24 (p.shS j)) 25 (p.preS j),
        osx5RowFn.M (p.rowArgs j) (p.run (mem, live) j).1,
        osx5RowFn.R (p.rowArgs j) (p.run (mem, live) j).2⟩ := by
    simp [Sm.step, slEv, h21, h20, h11, ← e3, Function.update_apply]
  have hc1 : (osx5rEnv b1 b2 c1 c2).Tc b1 (p.rowArgs j) = c1*(p.S+1) := by
    rw [(osx5rEnv_row b1 b2 c1 c2).2.2.2]
    simp [OSX5RP.rowArgs, osx5RowFn, osx5A]
  have hc2 : (osx5rEnv b1 b2 c1 c2).Tc b2 (p.unitArgs (U ⟨j, hj⟩).n j) =
      c2*(h2Q3OSReqW (U ⟨j, hj⟩).n p.L+p.nmax+p.L+2) := by
    rw [(osx5rEnv_unit b1 b2 c1 c2 hb).2.2.2]
    simp [OSX5RP.unitArgs, osx5UnitFn, osx5A]
  simp only [smCost, osx5rBody, hs1, hs2, hs3, hs4, Sm.cost, hargs1, hargs2, hc1, hc2]
  simp [Expr.cost]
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
# shells X5, `req`: the program meets its loop specification
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem OSX5RW.inv_run (W : OSX5RW p lim mem live T R e U q) :
    ∀ j, j ≤ p.F → OSX5RInv p mem live U q j (p.run (mem, live) j)
  | 0, _ => ⟨fun y _ _ _ => rfl, Set.Subset.refl _, fun f hf h => absurd h (by omega)⟩
  | j+1, hj => W.inv_step (W.inv_run j (by omega)) (by omega)

/-- The cost bound of the whole program. -/
theorem osx5r_cost (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab) :
    m3cost (osx5rEnv b1 b2 c1 c2) osx5rPre (osx5rBody b1 b2) [] 20 (v 10) p.F
      (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live) ≤
    (400+c1+c2)*((∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L)+(p.S+1)*(p.F+1)+
      (p.F+1)*(p.nmax+p.L+2)) := by
  unfold m3cost
  have hpre : smCost (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live) ≤ 300 := by
    simp [smCost, Sm.cost, osx5rPre, Expr.cost]
  have hit : ∀ j ∈ Finset.range p.F, (v 10).cost+smCost (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2)
      (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
        (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) j)+7 ≤
      210+c1*(p.S+1)+c2*(p.nmax+p.L+2)+c2*(if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0) := by
    intro j hj
    have hj' : j < p.F := Finset.mem_range.1 hj
    have := osx5r_body_cost W b1 b2 c1 c2 hb j hj' _
      (osx5r_I_iter b1 b2 c1 c2 hb H j) (W.inv_run j hj'.le)
    rw [dif_pos hj']
    simp only [Expr.cost, osx5rS0] at this ⊢
    nlinarith
  have hsum := Finset.sum_le_sum hit
  have hfin : ∑ j ∈ Finset.range p.F, (if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0) =
      ∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if h : j < p.F then h2Q3OSReqW (U ⟨j, h⟩).n p.L else 0)]
    exact Finset.sum_congr rfl fun f _ => by simp [f.isLt]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, hfin] at hsum
  have hpost : smCost (osx5rEnv b1 b2 c1 c2) [] (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
      (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) p.F) = 0 := rfl
  rw [hpost]
  simp only [Expr.cost] at *
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  generalize (∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L) = X at *
  have hN : 2 ≤ p.nmax+p.L+2 := by omega
  generalize p.nmax+p.L+2 = N at *
  have a1 : p.F*(c1*(p.S+1)) ≤ c1*((p.S+1)*(p.F+1)) := by
    rw [show p.F*(c1*(p.S+1)) = c1*((p.S+1)*p.F) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have a2 : p.F*(c2*N) ≤ c2*((p.F+1)*N) := by
    rw [show p.F*(c2*N) = c2*(p.F*N) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have a3 : 306+218*p.F ≤ 400*((p.F+1)*N) := by nlinarith
  nlinarith [Nat.zero_le (c1*X), Nat.zero_le (c2*X), Nat.zero_le (c1*((p.S+1)*(p.F+1))),
    Nat.zero_le (c2*((p.F+1)*N)), Nat.zero_le (400*X), Nat.zero_le (400*((p.S+1)*(p.F+1)))]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row pass computes the unit size and private mask
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section
open Classical

theorem osx5r_pm_eq (μ : ℕ → ℤ) (qw : ℕ) (l : List ℕ) {n : ℕ} (hl : l.length = n) (q : Word n)
    (h : ∀ j : Fin n, μ (qw+l.getD j.val 0) = 0 ↔ q j = none) :
    osx5rPM μ qw l = h2Q3Mask (privSet q) := by
  subst hl
  unfold osx5rPM h2Q3Mask privSet
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range (fun j => if μ (qw+l.getD j 0) = 0 then 2^j else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : q j = none
  · rw [if_pos ((h j).2 hj), if_pos (by simpa using hj)]
  · rw [if_neg (fun h0 => hj ((h j).1 h0)), if_neg (by simpa using hj)]

theorem osx5r_rowSem (μ : ℕ → ℤ) (row qw f S n : ℕ) (q : Word n)
    (hl : (h2MUnitSites S (fun i => μ (row+i)) f).length = n)
    (h : ∀ j : Fin n, μ (qw+(h2MUnitSites S (fun i => μ (row+i)) f).getD j.val 0) = 0 ↔ q j = none) :
    osx5Row μ row qw f S = (n, h2Q3Mask (privSet q)) := by
  rw [osx5r_row_eq, hl, osx5r_pm_eq μ qw _ hl q h]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the program meets its loop specification
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

variable {p : OSX5RP} {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {T R e : ℕ}
  {U : Fin p.F → UnitSpec} {q : ∀ f, Word (U f).n} {r₀ dsc geo partTab pickTab qwTab : ℕ}

theorem osx5r_run {P : Program} {d A : ℕ} (W : OSX5RW p lim mem live T R e U q) (b1 b2 c1 c2 : ℕ)
    (hb : b2 ≠ b1) (H : OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab)
    (hp : P[A]? = some (osx5rS b1 b2)) (hd : d+4 ≤ lim.depth) (hF1 : osx5RowFn.Spec c1 P b1)
    (hF2 : osx5UnitFn.Spec c2 P b2) :
    IMeets lim P A d ([r₀, p.z, p.cat, p.sh, p.pre, p.ws].map (fun z : ℕ => (z : ℤ))) mem live
      ((400+c1+c2)*((∑ f : Fin p.F, h2Q3OSReqW (U f).n p.L)+(p.S+1)*(p.F+1)+
        (p.F+1)*(p.nmax+p.L+2)))
      (fun _ μ' r' => μ' = (p.run (mem, live) p.F).1 ∧ (p.run (mem, live) p.F).2 ⊆ r') := by
  have hBw : (lim.word.toNat : ℤ) ≤ lim.word := by
    have := W.std.2; omega
  have hF : p.F ≤ lim.word.toNat := by have := W.hFS; have := W.hsp; have := W.hB; omega
  have hit : ∀ j, osx5rI p r₀ mem live (smIter (osx5rEnv b1 b2 c1 c2) (osx5rBody b1 b2) 20
      (smRun (osx5rEnv b1 b2 c1 c2) osx5rPre (m3init [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live)) j) j :=
    osx5r_I_iter b1 b2 c1 c2 hb H
  have hmain := m3proc3_imeets (d := d) (osx5rEnv b1 b2 c1 c2) hBw osx5rPre [] (osx5rBody b1 b2) 20
    (v 10) p.F [r₀, p.z, p.cat, p.sh, p.pre, p.ws] mem live hp ?_
    (by simp [osx5rBody, Sm.dest]) ?_ ?_ ?_ (by omega)
  rotate_left
  · exact W.pre_ok _ H
  · intro j hj
    have h10 := (hit j).2.2.2.2.2.2.2.1
    refine ⟨?_, ?_⟩
    · simp only [slRok, slEv, v]
    · simp only [slEv, v]; rw [h10]
  · intro j hj
    exact osx5r_body_ok W b1 b2 c1 c2 hb (by omega) hF1 hF2 j hj _ (hit j) (W.inv_run j hj.le)
  · simp [smOk, Sm.ok]
  refine hmain.mono ?_ ?_
  · exact osx5r_cost W b1 b2 c1 c2 hb H
  · rintro ret μ' r' ⟨-, h1, h2⟩
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hm, hr⟩ := hit p.F
    simp only [m3fin, smRun] at h1 h2
    exact ⟨by rw [h1, hm], by rw [← hr]; exact h2⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the header cells from the dictionary record
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_ds_mem {r : Set ℤ} {a n : ℕ} (h : oracleLightDenseSpan r a n) {i : ℕ} (hi : i < n) :
    ((a+i : ℕ) : ℤ) ∈ r := by
  have := h i (by omega) (by omega)
  simpa using this

theorem osx5r_ds_of {r : Set ℤ} {a n : ℕ} (h : ∀ i < n, ((a+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r a n := by
  intro i h0 h1
  have := h i.toNat (by omega)
  have e : ((a+i.toNat : ℕ) : ℤ) = a+i := by push_cast; omega
  rwa [e] at this

theorem osx5r_mkH {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {p : OSX5RP}
    {r₀ dsc geo partTab pickTab qwTab fr ra nG siteTab capTab anch reqTab jobTab widTab unitTab T R : ℕ}
    (hlt : r₀+4 ≤ lim.space)
    (hsR : Seg mem r₀ [(fr : ℤ),(ra : ℤ),(dsc : ℤ),(geo : ℤ)]) (hdR : oracleLightDenseSpan live r₀ 4)
    (hsD : Seg mem dsc [(p.S : ℤ),(nG : ℤ),(siteTab : ℤ),(capTab : ℤ),(anch : ℤ),(reqTab : ℤ),
      (jobTab : ℤ),(qwTab : ℤ),(widTab : ℤ)])
    (hdD : oracleLightDenseSpan live dsc 9) (hD9 : dsc+9 ≤ r₀)
    (hsG : Seg mem geo [(p.F : ℤ),(T : ℤ),(p.L : ℤ),(p.nmax : ℤ),(partTab : ℤ),(pickTab : ℤ),(unitTab : ℤ)])
    (hdG : oracleLightDenseSpan live geo 7) (hG7 : geo+7 ≤ r₀)
    (hpick : mem (pickTab+p.z) = (p.τ : ℤ)) (hdP : oracleLightDenseSpan live pickTab R)
    (hzR : p.z < R) (hP : pickTab+R ≤ r₀)
    (hrowA : p.rowA = partTab+p.τ*p.S) (hqwA : p.qwA = qwTab+p.z*p.S) :
    OSX5RH lim mem live p r₀ dsc geo partTab pickTab qwTab := by
  have c2 : mem (r₀+2) = (dsc : ℤ) := by simpa using hsR 2 (by simp)
  have c3 : mem (r₀+3) = (geo : ℤ) := by simpa using hsR 3 (by simp)
  have d0 : mem dsc = (p.S : ℤ) := by simpa using hsD 0 (by simp)
  have d7 : mem (dsc+7) = (qwTab : ℤ) := by simpa using hsD 7 (by simp)
  have g0 : mem geo = (p.F : ℤ) := by simpa using hsG 0 (by simp)
  have g2 : mem (geo+2) = (p.L : ℤ) := by simpa using hsG 2 (by simp)
  have g3 : mem (geo+3) = (p.nmax : ℤ) := by simpa using hsG 3 (by simp)
  have g4 : mem (geo+4) = (partTab : ℤ) := by simpa using hsG 4 (by simp)
  have g5 : mem (geo+5) = (pickTab : ℤ) := by simpa using hsG 5 (by simp)
  have l2 := osx5r_ds_mem (n := 4) hdR (i := 2) (by omega)
  have l3 := osx5r_ds_mem (n := 4) hdR (i := 3) (by omega)
  have m0 := osx5r_ds_mem (n := 9) hdD (i := 0) (by omega)
  have m7 := osx5r_ds_mem (n := 9) hdD (i := 7) (by omega)
  have n0 := osx5r_ds_mem (n := 7) hdG (i := 0) (by omega)
  have n2 := osx5r_ds_mem (n := 7) hdG (i := 2) (by omega)
  have n3 := osx5r_ds_mem (n := 7) hdG (i := 3) (by omega)
  have n4 := osx5r_ds_mem (n := 7) hdG (i := 4) (by omega)
  have n5 := osx5r_ds_mem (n := 7) hdG (i := 5) (by omega)
  have lp := osx5r_ds_mem hdP hzR
  refine ⟨⟨by omega, l2, c2⟩, ⟨by omega, l3, c3⟩, ⟨by omega, by simpa using m0, d0⟩,
    ⟨by omega, m7, d7⟩, ⟨by omega, by simpa using n0, g0⟩, ⟨by omega, n2, g2⟩, ⟨by omega, n3, g3⟩,
    ⟨by omega, n4, g4⟩, ⟨by omega, n5, g5⟩, ⟨by omega, lp, hpick⟩, hrowA, hqwA⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the word bounds of the units from `h2Q3OSWord`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

noncomputable section

theorem osx5r_pow16 (S : ℕ) (hS : 1 ≤ S) : 8*2^S ≤ 16^S := by
  have : 16^S = 2^S*8^S := by rw [← mul_pow]; norm_num
  rw [this]
  have : 8 ≤ 8^S := by
    calc 8 = 8^1 := by norm_num
      _ ≤ 8^S := Nat.pow_le_pow_right (by norm_num) hS
  nlinarith [Nat.zero_le (2^S)]

theorem osx5r_wordarith (S a n nmax L w : ℕ) (hS : 1 ≤ S) (ha : 1 ≤ a) (hn : n ≤ S)
    (hnm : nmax ≤ a+S) (hw1 : 16^S + (a+S+2)^2 ≤ w) (hL : 4*L ≤ w) :
    2^n*2+n+nmax+L+16 ≤ w ∧ 2^S*2+S+16 ≤ w := by
  have h1 := osx5r_pow16 S hS
  have h2 : 2^n ≤ 2^S := Nat.pow_le_pow_right (by norm_num) hn
  have h3 : S+1 ≤ 2^S := Nat.lt_two_pow_self
  have h4 : (a+S+2)^2 = (a+S+2)*(a+S+2) := by ring
  constructor
  · nlinarith
  · nlinarith

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the catalog facts of a unit from `H2Q3OCatAt`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_catU {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (L : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat e : ℕ) (h : H2Q3OCatAt G L mem live cat e) (τ : Fin T) (f : Fin F)
    (hL : ((G.fam τ).U f).L = L) :
    OSX5RU live mem ((G.fam τ).U f) (cat+(τ.val*F+f.val)*(L+1)*2) e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb : (τ.val*F+f.val+1)*((L+1)*2) ≤ T*F*((L+1)*2) := by
    apply Nat.mul_le_mul_right
    have h1 : τ.val+1 ≤ T := τ.isLt
    have h2 := f.isLt
    have : (τ.val+1)*F ≤ T*F := Nat.mul_le_mul_right _ h1
    nlinarith
  have hb' : (τ.val*F+f.val)*(L+1)*2+2*(L+1) ≤ T*F*(L+1)*2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]; omega
  · rw [hL]
    apply osx5r_ds_of
    intro i hi
    have := osx5r_ds_mem (n := T*F*(L+1)*2) (by simpa using h2) (i := (τ.val*F+f.val)*(L+1)*2+i) (by linarith)
    have e1 : cat+((τ.val*F+f.val)*(L+1)*2+i) = cat+(τ.val*F+f.val)*(L+1)*2+i := by ring
    rwa [e1] at this
  · rintro ⟨tv, htv⟩
    simp only [Fin.val_mk]
    have htv' : tv < L+1 := by rw [← hL]; exact htv
    obtain ⟨ptr, s1, s2, s3, s4⟩ := h3 τ f ⟨tv, htv'⟩
    have e1 : cat+((τ.val*F+f.val)*(L+1)+tv)*2 = cat+(τ.val*F+f.val)*(L+1)*2+2*tv := by ring
    rw [e1] at s1
    refine ⟨ptr, s1, ?_, ?_, ?_⟩
    · rw [hL]; exact s2
    · rw [hL]; exact s3
    · rw [hL]; exact s4

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the row and query-word cells from the geometry and the descriptor
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_letter_zero (a : Option (Bool × Bool)) : h2QLetter a = 0 ↔ a = none := by
  rcases a with _ | ⟨a, b⟩ <;> simp [h2QLetter] <;> split_ifs <;> omega

theorem osx5r_letter_le (a : Option (Bool × Bool)) : h2QLetter a ≤ 4 := by
  rcases a with _ | ⟨a, b⟩ <;> simp [h2QLetter] <;> split_ifs <;> omega

theorem osx5r_rowD {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {S F T partTab r₀ τ : ℕ} (hτ : τ < T)
    (hF : F ≤ S) (hsp : r₀ ≤ lim.space)
    (h1 : ∀ (τ : Fin T) (i : Fin S), ∃ f : Fin F, mem (partTab+τ.val*S+i.val) = (f.val : ℤ))
    (hd : oracleLightDenseSpan live partTab (T*S)) (hb : partTab+T*S ≤ r₀) :
    osx5Rd lim mem live (partTab+τ*S) S (S+4) := by
  intro i hi
  have hts : (τ+1)*S ≤ T*S := Nat.mul_le_mul_right _ hτ
  have e1 : partTab+τ*S+i = partTab+(τ*S+i) := by ring
  obtain ⟨f, hf⟩ := h1 ⟨τ, hτ⟩ ⟨i, hi⟩
  have hfl := f.isLt
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · rw [e1]; exact osx5r_ds_mem (n := T*S) (by simpa using hd) (by nlinarith)
  · simp only at hf; rw [hf]; positivity
  · simp only at hf; rw [hf]; exact_mod_cast (by omega : f.val ≤ S+4)

theorem osx5r_qwD {lim : Limits} {mem : ℕ → ℤ} {live : Set ℤ} {S R qwTab r₀ z : ℕ} (hz : z < R)
    (hsp : r₀ ≤ lim.space) (hv : ∀ i < S, 0 ≤ mem (qwTab+z*S+i) ∧ mem (qwTab+z*S+i) ≤ 4)
    (hd : oracleLightDenseSpan live qwTab (R*S)) (hb : qwTab+R*S ≤ r₀) :
    osx5Rd lim mem live (qwTab+z*S) S (S+4) := by
  intro i hi
  have hts : (z+1)*S ≤ R*S := Nat.mul_le_mul_right _ hz
  have e1 : qwTab+z*S+i = qwTab+(z*S+i) := by ring
  obtain ⟨a, b⟩ := hv i hi
  refine ⟨by nlinarith, ?_, a, by omega⟩
  rw [e1]; exact osx5r_ds_mem (n := R*S) (by simpa using hd) (by nlinarith)

theorem osx5r_mkRowSem {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {D : H2ADict x hp}
    {hc : D.AnchorsCapped} {F T : ℕ} (G : H2MGeom D hc F T) (e : D.I ≃ Fin (h2QSites x hp))
    (mem : ℕ → ℤ) (partTab qwTab : ℕ) (z : Fin (h2QReqs x hp)) (τ : Fin T) (f : Fin F)
    (hu : (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val).length =
        ((G.fam τ).U f).n ∧
      ∀ j : Fin ((G.fam τ).U f).n, ∃ i : Fin (h2QSites x hp),
        (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val)[j.val]? =
          some i.val ∧
        (∀ w, G.qword τ w f j = w (e.symm i)) ∧ ∀ β, G.bw τ β f j = β.val (e.symm i))
    (hqw : ∀ i, mem (qwTab+z.val*h2QSites x hp+(e i).val) = (h2QLetter (D.query z i) : ℤ)) :
    osx5Row mem (partTab+τ.val*h2QSites x hp) (qwTab+z.val*h2QSites x hp) f.val (h2QSites x hp) =
      (((G.fam τ).U f).n, h2Q3Mask (privSet (G.qword τ (D.query z) f))) := by
  obtain ⟨hl, hj⟩ := hu
  refine osx5r_rowSem mem _ _ f.val _ _ _ hl fun j => ?_
  obtain ⟨i, hi, hq, -⟩ := hj j
  have hg : (h2MUnitSites (h2QSites x hp) (fun i => mem (partTab+τ.val*h2QSites x hp+i)) f.val).getD j.val 0 =
      i.val := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [hg, hq]
  have := hqw (e.symm i)
  rw [Equiv.apply_symm_apply] at this
  rw [this]
  constructor
  · intro h0
    have : h2QLetter (D.query z (e.symm i)) = 0 := by exact_mod_cast h0
    exact (osx5r_letter_zero _).1 this
  · intro h0
    have := (osx5r_letter_zero (D.query z (e.symm i))).2 h0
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
# shells X5, `req`: the loop data from the input record
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_L4 {lim : Limits} (hstd : Std lim) (S L ws : ℕ) (h : ws+4*(S+L+2) ≤ lim.space) :
    4*L ≤ lim.word.toNat := by
  have := hstd.1; omega

/-- The loop parameters of request `z`. -/
def osx5rP {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) (ws cat sh pre partTab qwTab : ℕ) : OSX5RP :=
  ⟨h2QSites x hp, partTab+(o.tau z).val*h2QSites x hp, qwTab+z.val*h2QSites x hp, o.F, o.L, o.nmax,
    ws, cat, sh, pre, z.val, (o.tau z).val⟩

theorem osx5r_word_toNat {lim : Limits} {k : ℕ} (h : ((k : ℕ) : ℤ) ≤ lim.word) : k ≤ lim.word.toNat := by
  omega

theorem osx5r_mk {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp)
    (b : ℕ) (hb : b < plan.shiftsL.length*plan.shiftsR.length) (mem : ℕ → ℤ) (live : Set ℤ)
    (cat sh pre ws e : ℕ) (z : Fin (h2QReqs x hp))
    (hRec : o.Rec Q ps lim hn source plan b hb mem live) (hcat : H2Q3OCatAt o.G o.L mem live cat e)
    (h1 : o.fr₀ ≤ cat) (h2 : e ≤ sh) (h3 : sh+h2QReqs x hp*o.F*o.nmax ≤ pre)
    (h4 : pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws) (h5 : ws+h2Q3OSReqWs o ≤ lim.space) (hstd : Std lim)
    (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word) :
    ∃ dsc geo partTab pickTab qwTab : ℕ,
      OSX5RH lim mem live (osx5rP o z ws cat sh pre partTab qwTab) o.r₀ dsc geo partTab pickTab qwTab ∧
      OSX5RW (osx5rP o z ws cat sh pre partTab qwTab) lim mem live o.T (h2QReqs x hp) e
        (fun f => o.U (o.tau z) f) (fun f => o.G.qword (o.tau z) (o.D.query z) f) := by
  obtain ⟨⟨hF0, ⟨ra, fra, dsc, geo, e0, hsR, hdR, hfra, hrf, -, hDN, hGM⟩, hcap, -, -⟩, hLn⟩ := hRec
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, hsD, hdD, hD9, hmono, hpos, hsite,
    hcapv, hreq, hqw, hwid, hs1, hs1d, hc1, hc1d, hr1, hr1d, hj1, hj1d, hw1, hw1d, hq1, hq1d, hnG, -⟩ := hDN
  obtain ⟨L', nmax', partTab, pickTab, unitTab, hsG, hdG, hG7, hLn', hrow1, hunit, -, hpick, hpt, hdPt,
    hpk, hdPk, -, -⟩ := hGM
  have hL' : L' = o.L := by
    have := (hLn' (o.tau z)).1; have := (hLn (o.tau z)).1; omega
  have hn' : nmax' = o.nmax := by
    have := (hLn' (o.tau z)).2; have := (hLn (o.tau z)).2; omega
  subst hL' hn'
  have hc1' := hcat.1
  have h5' : ws+4*(h2QSites x hp+o.L+2) ≤ lim.space := h5
  have hlt : o.r₀+4 ≤ lim.space := by omega
  refine ⟨dsc, geo, partTab, pickTab, qwTab, ?_, ?_⟩
  · exact osx5r_mkH hlt hsR hdR hsD hdD hD9 hsG hdG hG7 (hpick z) hdPk z.isLt hpk rfl rfl
  · have hFS : o.F ≤ h2QSites x hp := hcap.1
    have hz := z.isLt
    have hτ := (o.tau z).isLt
    have hpt' : (o.tau z).val*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by
      have : ((o.tau z).val+1)*h2QSites x hp ≤ o.T*h2QSites x hp := Nat.mul_le_mul_right _ hτ
      rwa [Nat.add_mul, one_mul] at this
    have hqz : z.val*h2QSites x hp+h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := by
      have : (z.val+1)*h2QSites x hp ≤ h2QReqs x hp*h2QSites x hp := Nat.mul_le_mul_right _ hz
      rwa [Nat.add_mul, one_mul] at this
    have hwN : ∀ k, ((k : ℕ) : ℤ) ≤ lim.word → k ≤ lim.word.toNat := fun k h => osx5r_word_toNat h
    have hw' : 16^(h2QSites x hp)+(x.n+h2QSites x hp+2)^2 ≤ lim.word.toNat := hwN _ hw
    have hnm : o.nmax ≤ x.n+h2QSites x hp := by
      have hc := (hcap.2 (o.tau z)).2
      rw [(hLn (o.tau z)).2] at hc
      have hT : 1 ≤ o.T := by omega
      have hk : o.F*(o.L+1) ≠ 0 := by
        have := hF0; positivity
      have h6 := Nat.le_self_pow hk (o.nmax+1)
      have h7 : (o.nmax+1)^(o.F*(o.L+1)) ≤ o.T*(o.nmax+1)^(o.F*(o.L+1)) := Nat.le_mul_of_pos_left _ hT
      rw [(hLn (o.tau z)).1] at hc
      omega
    have hS1 : 1 ≤ h2QSites x hp := by omega
    have hL4 : 4*o.L ≤ lim.word.toNat := osx5r_L4 hstd _ _ ws h5'

    have hunS : ∀ f : Fin o.F, ((o.G.fam (o.tau z)).U f).n ≤ h2QSites x hp := fun f => by
      rw [← (hunit (o.tau z) f).1]
      exact (List.length_filter_le _ _).trans (by simp)
    have hUL : ∀ f : Fin o.F, ((o.G.fam (o.tau z)).U f).L = o.L := fun f => by
      rw [(o.G.fam (o.tau z)).hL f]; exact (hLn (o.tau z)).1
    have hr0 := hrf
    have hpt1 : partTab+o.T*h2QSites x hp ≤ o.r₀ := hpt
    have hq1' : qwTab+h2QReqs x hp*h2QSites x hp ≤ o.r₀ := hq1
    refine ⟨hstd, hF0, hFS, hz, hτ, h5', hcat.1, h2, h3, h4, ?_, ?_, ?_, ?_, hUL, ?_, ?_, ?_, ?_, ?_⟩
    · show partTab+(o.tau z).val*h2QSites x hp+h2QSites x hp ≤ sh
      omega
    · show qwTab+z.val*h2QSites x hp+h2QSites x hp ≤ sh
      omega
    · exact osx5r_rowD hτ hFS (by omega) hrow1 hdPt hpt1
    · refine osx5r_qwD hz (by omega) (fun i hi => ?_) hq1d hq1'
      have := hqw z (e0.symm ⟨i, hi⟩)
      rw [Equiv.apply_symm_apply] at this
      simp only at this
      rw [this]
      exact ⟨by positivity, by exact_mod_cast osx5r_letter_le _⟩
    · exact fun f => ⟨hunS f, by
        have := (o.G.fam (o.tau z)).hn f
        rwa [(hLn (o.tau z)).2] at this⟩
    · exact fun f => osx5r_mkRowSem o.G e0 mem partTab qwTab z (o.tau z) f (hunit (o.tau z) f) (hqw z)
    · exact fun f => osx5r_catU o.G o.L mem live cat e hcat (o.tau z) f (hUL f)
    · have := (osx5r_wordarith (h2QSites x hp) x.n 0 o.nmax o.L _ hS1 hn (by omega) hnm hw' hL4).2
      show ((2^h2QSites x hp*2+h2QSites x hp+16 : ℕ) : ℤ) ≤ lim.word
      omega
    · intro f
      have := (osx5r_wordarith (h2QSites x hp) x.n _ o.nmax o.L _ hS1 hn (hunS f) hnm hw' hL4).1
      show ((2^((o.G.fam (o.tau z)).U f).n*2+((o.G.fam (o.tau z)).U f).n+o.nmax+o.L+16 : ℕ) : ℤ) ≤ lim.word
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
# shells X5, `req`: the postcondition from the loop invariant
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5r_dense_blocks {r : Set ℤ} {base F m : ℕ} (hm : ∀ f < F, ∀ k < m, ((base+f*m+k : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r base (F*m) := by
  apply osx5r_ds_of
  intro i hi
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hi
    · exact h
  have h1 : i/m < F := by
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
  have h2 : i%m < m := Nat.mod_lt _ hm0
  have := hm (i/m) h1 (i%m) h2
  have e : base+i/m*m+i%m = base+i := by
    have := Nat.div_add_mod i m
    nlinarith
  rwa [e] at this

theorem osx5r_post {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (o : H2Q3OSObj C x hp)
    (z : Fin (h2QReqs x hp)) (ws cat sh pre partTab qwTab e : ℕ) {lim : Limits} {mem μ' : ℕ → ℤ}
    {live : Set ℤ} {r' : Set ℤ}
    (W : OSX5RW (osx5rP o z ws cat sh pre partTab qwTab) lim mem live o.T (h2QReqs x hp) e
      (fun f => o.U (o.tau z) f) (fun f => o.G.qword (o.tau z) (o.D.query z) f))
    (hμ : μ' = ((osx5rP o z ws cat sh pre partTab qwTab).run (mem, live) o.F).1)
    (hr : ((osx5rP o z ws cat sh pre partTab qwTab).run (mem, live) o.F).2 ⊆ r') :
    SameOn (fun y => (y < ws ∨ ws+h2Q3OSReqWs o ≤ y) ∧
          (y < sh+z.val*o.F*o.nmax ∨ sh+(z.val+1)*o.F*o.nmax ≤ y) ∧
          (y < pre+z.val*o.F*(o.L+1) ∨ pre+(z.val+1)*o.F*(o.L+1) ≤ y)) mem μ' ∧ live ⊆ r' ∧
        oracleLightDenseSpan r' (sh+z.val*o.F*o.nmax) (o.F*o.nmax) ∧
        oracleLightDenseSpan r' (pre+z.val*o.F*(o.L+1)) (o.F*(o.L+1)) ∧
        ∀ f : Fin o.F,
          (∀ (j : Fin (o.U (o.tau z) f).n) (e : Fin ((o.U (o.tau z) f).L+1)),
            j ∈ (o.U (o.tau z) f).shell (o.G.qword (o.tau z) (o.D.query z) f) e ↔
              μ' (sh+(z.val*o.F+f.val)*o.nmax+j.val) = (e.val : ℤ)) ∧
          ∀ t : Fin (o.L+1), μ' (pre+(z.val*o.F+f.val)*(o.L+1)+t.val) =
            h2Q3Prefix (o.U (o.tau z) f) t.val (o.G.qword (o.tau z) (o.D.query z) f) := by
  have hI := W.inv_run o.F le_rfl
  obtain ⟨hI1, hI2, hI3⟩ := hI
  have hF := W.hFS
  have e1 : sh+(z.val+1)*o.F*o.nmax = sh+(z.val*o.F+0)*o.nmax+o.F*o.nmax := by ring
  have e2 : pre+(z.val+1)*o.F*(o.L+1) = pre+(z.val*o.F+0)*(o.L+1)+o.F*(o.L+1) := by ring
  have e3 : sh+z.val*o.F*o.nmax = sh+(z.val*o.F+0)*o.nmax := by ring
  have e4 : pre+z.val*o.F*(o.L+1) = pre+(z.val*o.F+0)*(o.L+1) := by ring
  refine ⟨?_, hI2.trans hr |>.trans' (Set.Subset.refl _) |> fun h => ?_, ?_, ?_, fun f => ?_⟩
  · intro y ⟨k1, k2, k3⟩
    rw [hμ]
    apply hI1 y
    · unfold h2Q3OSReqWs at k1; show ¬ (ws ≤ y ∧ y < ws+o.L+6); omega
    · show ¬ (sh+(z.val*o.F+0)*o.nmax ≤ y ∧ y < sh+(z.val*o.F+0)*o.nmax+o.F*o.nmax); omega
    · show ¬ (pre+(z.val*o.F+0)*(o.L+1) ≤ y ∧ y < pre+(z.val*o.F+0)*(o.L+1)+o.F*(o.L+1)); omega
  · exact hI2.trans hr
  · apply osx5r_dense_blocks
    intro f hf k hk
    have := (hI3 f hf hf).1 k hk
    have e5 : sh+z.val*o.F*o.nmax+f*o.nmax+k = (osx5rP o z ws cat sh pre partTab qwTab).shS f+k := by
      unfold OSX5RP.shS osx5rP; simp only; ring
    rw [e5]; exact hr this
  · apply osx5r_dense_blocks
    intro f hf k hk
    have := (hI3 f hf hf).2.1 k hk
    have e5 : pre+z.val*o.F*(o.L+1)+f*(o.L+1)+k = (osx5rP o z ws cat sh pre partTab qwTab).preS f+k := by
      unfold OSX5RP.preS osx5rP; simp only; ring
    rw [e5]; exact hr this
  · obtain ⟨-, -, hs, hpf⟩ := hI3 f.val f.isLt f.isLt
    refine ⟨fun j ε => ?_, fun t => ?_⟩
    · rw [hμ]; exact hs j ε
    · rw [hμ]
      have hL := W.hUL ⟨f.val, f.isLt⟩
      have ht := t.isLt
      exact hpf ⟨t.val, lt_of_lt_of_eq ht (congrArg (· + 1) hL.symm)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5, `req`: the leaf `osx5_req`
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp
open APSPResearch.Mix

noncomputable section

theorem osx5_req_done : stub_pi% @osx5_req.stmt := by
  intro C Q ps c1 c2
  refine ⟨osx5rS, 400+c1+c2, ?_⟩
  intro A P b1 b2 hp hne hF1 hF2 lim d x _ hpx o hn source plan b hb mem live cat sh pre ws e z
    hRec hcat h1 h2 h3 h4 h5 hstd hd hw
  obtain ⟨dsc, geo, partTab, pickTab, qwTab, H, W⟩ :=
    osx5r_mk o hn source plan b hb mem live cat sh pre ws e z hRec hcat h1 h2 h3 h4 h5 hstd hw
  have hrun := osx5r_run W b1 b2 c1 c2 (Ne.symm hne) H hp hd hF1 hF2
  refine hrun.mono ?_ ?_
  · change (400+c1+c2)*((∑ f : Fin o.F, h2Q3OSReqW (o.U (o.tau z) f).n o.L)+
        (h2QSites x hpx+1)*(o.F+1)+(o.F+1)*(o.nmax+o.L+2)) ≤
      (400+c1+c2)*(h2Q3OSReqWz o z+(o.F+1)*(o.nmax+o.L+2))
    unfold h2Q3OSReqWz
    apply le_of_eq
    ring
  · intro ret μ' r' ⟨hμ, hr⟩
    exact osx5r_post o z ws cat sh pre partTab qwTab e W hμ hr

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# shells X5: `h2q3os_x5_sreq`
-/

namespace APSPResearch
namespace Frontier

theorem h2q3os_x5_sreq_done : stub_pi% @h2q3os_x5_sreq.stmt :=
  osx5_sreq_final osx5_row_done osx5_sub_done osx5_eq_done osx5_dec_done osx5_fill_done
    osx5_find_done osx5_scan_done osx5_sha_done osx5_pre_done osx5_unit_done osx5_req_done


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the reads of the a2 record

The cells the driver reads (`r₀ → ra → ctx` for the request count, `dsc` for the site count,
`geo` for the header), the partition rows and the unit words.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {x : OracleInst}
  [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}

/-- The cells that the driver reads. -/
structure OSX6Facts (o : H2Q3OSObj C x hp) (mem : ℕ → ℤ) (live : Set ℤ)
    (ra ctx dsc geo pt ut : ℕ) : Prop where
  m1 : mem (o.r₀+1) = ra
  m2 : mem (o.r₀+2) = dsc
  m3 : mem (o.r₀+3) = geo
  rl : ∀ i < 4, ((o.r₀+i : ℕ) : ℤ) ∈ live
  rfr : o.r₀+4 ≤ o.fr₀
  a1 : mem (ra+1) = ctx
  al : ((ra+1 : ℕ) : ℤ) ∈ live
  c9 : ((ctx+9 : ℕ) : ℤ) ∈ live
  c10 : ((ctx+10 : ℕ) : ℤ) ∈ live
  cR : mem (ctx+10)-mem (ctx+9) = (h2QReqs x hp : ℤ)
  d0 : mem dsc = (h2QSites x hp : ℤ)
  dl : (dsc : ℤ) ∈ live
  g0 : mem geo = o.F
  g1 : mem (geo+1) = o.T
  g2 : mem (geo+2) = o.L
  g3 : mem (geo+3) = o.nmax
  g4 : mem (geo+4) = pt
  g6 : mem (geo+6) = ut
  gl : ∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ live
  lt1 : ra+1 < o.r₀
  lt2 : ctx+10 < o.r₀
  lt3 : dsc < o.r₀
  lt4 : geo+6 < o.r₀
  rowF : ∀ (τ : Fin o.T) (i : Fin (h2QSites x hp)), ∃ f : Fin o.F,
    mem (pt+τ.val*h2QSites x hp+i.val) = (f.val : ℤ)
  rowN : ∀ (τ : Fin o.T) (f : Fin o.F),
    (h2MUnitSites (h2QSites x hp) (fun i => mem (pt+τ.val*h2QSites x hp+i)) f.val).length =
      (o.U τ f).n
  ptb : pt+o.T*h2QSites x hp ≤ o.r₀
  ptd : oracleLightDenseSpan live pt (o.T*h2QSites x hp)
  utb : ut+o.T*o.F*(o.L+2) ≤ o.r₀
  unitSeg : ∀ (τ : Fin o.T) (f : Fin o.F), Seg mem (ut+(τ.val*o.F+f.val)*(o.L+2))
    (((o.U τ f).h : ℤ) :: (List.range ((o.U τ f).L+1)).map fun t => (((o.U τ f).sizes t : ℕ) : ℤ))
  unitD : ∀ (τ : Fin o.T) (f : Fin o.F),
    oracleLightDenseSpan live (ut+(τ.val*o.F+f.val)*(o.L+2)) (o.L+2)

theorem osx6_facts (o : H2Q3OSObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live) :
    ∃ ra ctx dsc geo pt ut : ℕ, OSX6Facts o mem live ra ctx dsc geo pt ut := by
  have hRec := h
  obtain ⟨⟨hF, hNat, hCap, -, -⟩, hLn⟩ := h
  obtain ⟨ra, fra, dsc, geo, e, hSeg0, hD0, hfra, hr4, hDictAt, hDNat, hGeo⟩ := hNat
  obtain ⟨ctx, cSeg, cSpan, c14, cOk, hbk, hbf, -⟩ := hDictAt
  obtain ⟨F0, stop, hIn⟩ := cOk
  obtain ⟨-, -, hStop, hCSeg, hCSpan, -⟩ := hIn
  obtain ⟨nG, siteTab, capTab, reqTab, jobTab, qwTab, widTab, eG, dSeg, dDense, hd9, -⟩ := hDNat
  obtain ⟨L', nmax', partTab, pickTab, unitTab, g1, g2, g3, g4, g5, g6, g7, -, g9, g10, -, -, g13, g14⟩ := hGeo
  have hT : 0 < o.T := (h2q3osx_atoms o hRec).2.2.1
  have hL : L' = o.L := ((g4 ⟨0, hT⟩).1).symm.trans (hLn ⟨0, hT⟩).1
  have hN : nmax' = o.nmax := ((g4 ⟨0, hT⟩).2).symm.trans (hLn ⟨0, hT⟩).2
  subst hL hN
  have hget : ∀ (m : ℕ → ℤ) (a : ℕ) (l : List ℤ) (i : ℕ) (hi : i < l.length), Seg m a l → m (a+i) = l[i] :=
    fun m a l i hi h => h i hi
  have sl : ∀ (a n : ℕ) (hs : oracleLightDenseSpan live a n) (i : ℕ), i < n →
      ((a+i : ℕ) : ℤ) ∈ live := fun a n hs i hi => by
    have := hs i (by positivity) (by exact_mod_cast hi); push_cast; exact this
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
  have hbfr : ra+6 ≤ fra := by omega
  have hunit : ∀ (τ : Fin o.T) (f : Fin o.F), (o.U τ f).L = o.L := fun τ f =>
    ((o.G.fam τ).hL f).trans (hLn τ).1
  refine ⟨ra, ctx, dsc, geo, partTab, unitTab, ?_⟩
  refine ⟨hSeg0 1 (by simp), hSeg0 2 (by simp), hSeg0 3 (by simp), fun i hi => ?_, hr4,
    cSeg 1 (by simp), sl _ 6 cSpan 1 (by norm_num), cl 9 (by norm_num), cl 10 (by norm_num), hw,
    ?_, ?_, hget _ _ _ 0 (by simp) g1, hget _ _ _ 1 (by simp) g1, hget _ _ _ 2 (by simp) g1,
    hget _ _ _ 3 (by simp) g1, hget _ _ _ 4 (by simp) g1, hget _ _ _ 6 (by simp) g1,
    fun i hi => ?_, by omega, by omega, by omega, by omega, ?_, ?_, g9, g10, g13, ?_, ?_⟩
  · have := hD0 i (by omega) (by omega); simpa using this
  · simpa using dSeg 0 (by simp)
  · simpa using sl _ 9 dDense 0 (by norm_num)
  · have := g2 i (by omega) (by omega); simpa using this
  · exact g5
  · exact fun τ f => (g6 τ f).1
  · intro τ f
    have := g7 τ f
    rw [hunit τ f]; exact this
  · intro τ f i h0 hi
    have hlt' : τ.val*o.F+f.val < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hm : m < o.L+2 := by exact_mod_cast hi
    have e1 : (τ.val*o.F+f.val+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := by
      have := Nat.mul_le_mul_right (o.L+2) (show τ.val*o.F+f.val+1 ≤ o.T*o.F from hlt')
      exact this
    have := g14 (((τ.val*o.F+f.val)*(o.L+2)+m : ℕ) : ℤ) (by positivity) (by
      have : (τ.val*o.F+f.val)*(o.L+2)+m < o.T*o.F*(o.L+2) := by nlinarith
      exact_mod_cast this)
    simpa [add_assoc] using this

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
# H2 / Q3, shells X6: the zeroing loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `zero(a, s, n)`: `mem[a+j·s] := 0` for `j < n`. -/
def osx6ZBody : Stmt := Stmt.for 3 (v 2) (.store (v 0 +' v 3 *' v 1) (k 0))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_z_meets {p : ℕ} (hp : P[p]? = some osx6ZBody) (hS : Std lim) (a s n : ℕ)
    (μ : ℕ → ℤ) (r : Set ℤ) (hsp : a+n*s+1 ≤ lim.space) (hn : n ≤ lim.space) :
    IMeets lim P p d [(a : ℤ),(s : ℤ),(n : ℤ)] μ r (16*n+10)
      (fun _ μ' r' => (∀ y, (∀ j < n, y ≠ a+j*s) → μ' y = μ y) ∧ (∀ j < n, μ' (a+j*s) = 0) ∧
        r ⊆ r' ∧ ∀ j < n, ((a+j*s : ℕ) : ℤ) ∈ r') := by
  have hw := hS.space_le
  have hc := hS.const_le
  refine IMeets.of_body hp ?_
  unfold osx6ZBody
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hn) hw
  refine IEnds.mono (IEnds.for (i := 3) (hi := v 2) (σ := ⟨frame [(a : ℤ),(s : ℤ),(n : ℤ)], μ⟩)
    (r := r) (lim := lim) (P := P) (d := d) (T := n*(1+7+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ j < n, y ≠ a+j*s) → σ'.mem y = μ y) ∧ (∀ j < n, σ'.mem (a+j*s) = 0) ∧
        r ⊆ r' ∧ ∀ j < n, ((a+j*s : ℕ) : ℤ) ∈ r')
    (fun j σ' r' => σ'.loc 0 = a ∧ σ'.loc 1 = s ∧ σ'.loc 2 = n ∧
        (∀ y, (∀ i < j, y ≠ a+i*s) → σ'.mem y = μ y) ∧ (∀ i < j, σ'.mem (a+i*s) = 0) ∧ r ⊆ r' ∧
        ∀ i < j, ((a+i*s : ℕ) : ℤ) ∈ r') n 7 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], fun y _ => rfl, fun i hi => by omega,
      subset_rfl, fun i hi => by omega⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    have hjs : j*s ≤ n*s := Nat.mul_le_mul_right _ hj.le
    have hb : a+j*s < lim.space := by omega
    have hjw : (j*s : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*s ≤ lim.space)) hw
    have haw : ((a+j*s : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hb.le) hw
    refine IEnds.ngkStoreLV (a+j*s) 0 (by simp [Expr.val, Op.eval, l0, l1, hl]) (by simp [Expr.val])
      (by ngk_side [l0, l1, hl]) (by ngk_side []) hb (by ngk_side []) (by ngk_side []) (by simp [Expr.cost]) ?_
    refine ⟨by simpa using hl, l0, l1, l2, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
    · show Function.update σ.mem (a+j*s) 0 y = μ y
      rw [Function.update_of_ne (hy j (by omega))]
      exact im y (fun i hi => hy i (by omega))
    · show Function.update σ.mem (a+j*s) 0 (a+i*s) = 0
      by_cases h : a+i*s = a+j*s
      · rw [h]; simp
      · rw [Function.update_of_ne h]; exact iz i (by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
          · exact h1
          · exact absurd (by rw [h1]) h)
    · exact ir.trans (Set.subset_insert _ _)
    · by_cases h : i < j
      · exact Set.mem_insert_of_mem _ (ic i h)
      · have : i = j := by omega
        subst this; exact Set.mem_insert _ _
  · rintro σ r' hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    exact ⟨fun y hy => im y hy, iz, ir, ic⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, im, iz, ir, ic⟩
    exact ⟨trivial, by simp [Expr.val, l2, hl], trivial⟩
  · simp [Expr.cost]; omega
  · exact fun _ _ h => h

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
# H2 / Q3, shells X6: the counting loops (unit sizes from the partition rows)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `cr(cat, pt, τ, S, F, L1)`: for `i < S`, `c := mem[pt+τS+i]`, `mem[cat+(τF+c)·L1] += 1`. -/
def osx6CrBody : Stmt := Stmt.for 6 (v 3)
  (.set 7 (M (v 1 +' (v 2 *' v 3 +' v 6))) ;;
   .set 8 (v 0 +' ((v 2 *' v 4 +' v 7) *' v 5)) ;;
   .store (v 8) (M (v 8) +' k 1))

/-- The number of `i < j` with `c i = k`. -/
def osx6Cnt (c : ℕ → ℕ) (j k : ℕ) : ℕ := (List.range j).countP (fun i => decide (c i = k))

theorem osx6Cnt_succ (c : ℕ → ℕ) (j k : ℕ) :
    osx6Cnt c (j+1) k = osx6Cnt c j k + if c j = k then 1 else 0 := by
  unfold osx6Cnt
  rw [List.range_succ, List.countP_append]
  by_cases h : c j = k <;> simp [h]

theorem osx6Cnt_le (c : ℕ → ℕ) (j k : ℕ) : osx6Cnt c j k ≤ j := by
  induction j with
  | zero => simp [osx6Cnt]
  | succ j ih => rw [osx6Cnt_succ]; split_ifs <;> omega

theorem osx6_cell_inj {cat τ F L1 k k' : ℕ} (hL : 1 ≤ L1) (hk : k < F) (hk' : k' < F)
    (h : cat+(τ*F+k)*L1 = cat+(τ*F+k')*L1) : k = k' := by
  have : (τ*F+k)*L1 = (τ*F+k')*L1 := by omega
  have := Nat.eq_of_mul_eq_mul_right hL this
  omega

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_cr_meets {p : ℕ} (hp : P[p]? = some osx6CrBody) (hS : Std lim)
    (cat pt τ S F L1 : ℕ) (c : ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hL1 : 1 ≤ L1)
    (hsp : cat+(τ*F+F)*L1 ≤ lim.space) (hdisj : pt+τ*S+S ≤ cat) (hS1 : S+1 ≤ lim.space)
    (hrow : ∀ i < S, μ (pt+τ*S+i) = (c i : ℤ) ∧ c i < F ∧ ((pt+τ*S+i : ℕ) : ℤ) ∈ r)
    (hz : ∀ k < F, μ (cat+(τ*F+k)*L1) = 0)
    (hlv : ∀ k < F, ((cat+(τ*F+k)*L1 : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(cat : ℤ),(pt : ℤ),(τ : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)] μ r (40*S+10)
      (fun _ μ' r' => (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → μ' y = μ y) ∧
        (∀ k < F, μ' (cat+(τ*F+k)*L1) = (osx6Cnt c S k : ℤ)) ∧ r ⊆ r') := by
  have hw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold osx6CrBody
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hSw : (S : ℤ) ≤ lim.word := hB S (by omega)
  have hcatsp : cat ≤ lim.space := by omega
  have hFF : τ*F+F ≤ (τ*F+F)*L1 := Nat.le_mul_of_pos_right _ hL1
  have hcl : ∀ k, k < F → (τ*F+k)*L1+1 ≤ (τ*F+F)*L1 := fun k hk => by
    have : (τ*F+k+1)*L1 ≤ (τ*F+F)*L1 := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  refine IEnds.mono (IEnds.for (i := 6) (hi := v 3) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(pt : ℤ),(τ : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)], μ⟩) (r := r)
    (T := S*(1+30+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt c S k : ℤ)) ∧ r ⊆ r')
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = pt ∧ σ'.loc 2 = τ ∧ σ'.loc 3 = S ∧ σ'.loc 4 = F ∧
        σ'.loc 5 = L1 ∧ (∀ y, (∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt c j k : ℤ)) ∧ r ⊆ r') S 30 ?_ ?_ ?_ ?_ hSw
    (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, fun k hk => ?_, subset_rfl⟩
    simp [osx6Cnt, hz k hk]
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    obtain ⟨hr1, hr2, hr3⟩ := hrow j hj
    have hpj : pt+(τ*S+j) < lim.space := by omega
    have hcj := hcl (c j) hr2
    have hmj : σ.mem (pt+(τ*S+j)) = (c j : ℤ) := by
      rw [im _ (fun k hk => by have := hcl k hk; omega)]
      rw [← Nat.add_assoc]; exact hr1
    have e1 : ESR lim σ r' (M (v 1 +' (v 2 *' v 3 +' v 6))) (c j) :=
      ESR.load (z := pt+(τ*S+j))
        (ESR.addN (ESR.var l1) (ESR.addN (ESR.mulN (ESR.var l2) (ESR.var l3) (hB _ (by omega)))
          (ESR.var hl) (hB _ (by omega))) (hB _ (by omega))) hpj hmj
        (ir (by rw [← Nat.add_assoc]; exact hr3))
    refine IEnds.setThen (c j : ℤ) e1.1 e1.2.1 e1.2.2 (by simp [Expr.cost]) ?_
    set σ1 : State := { σ with loc := Function.update σ.loc 7 (c j : ℤ) } with hσ1
    have m0 : σ1.loc 0 = cat := by simp [hσ1, Function.update_apply, l0]
    have m2 : σ1.loc 2 = τ := by simp [hσ1, Function.update_apply, l2]
    have m4 : σ1.loc 4 = F := by simp [hσ1, Function.update_apply, l4]
    have m5 : σ1.loc 5 = L1 := by simp [hσ1, Function.update_apply, l5]
    have m7 : σ1.loc 7 = c j := by simp [hσ1]
    have e2 : ESR lim σ1 r' (v 0 +' ((v 2 *' v 4 +' v 7) *' v 5))
        ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) :=
      ESR.addN (ESR.var m0) (ESR.mulN (ESR.addN (ESR.mulN (ESR.var m2) (ESR.var m4)
        (hB _ (by omega))) (ESR.var m7) (hB _ (by omega))) (ESR.var m5) (hB _ (by omega)))
        (hB _ (by omega))
    refine IEnds.setThen _ e2.1 e2.2.1 e2.2.2 (by simp [Expr.cost]) ?_
    set σ2 : State := { σ1 with loc := Function.update σ1.loc 8 ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) }
      with hσ2
    have n8 : σ2.loc 8 = ((cat+(τ*F+c j)*L1 : ℕ) : ℤ) := by simp [hσ2]
    have hcc : σ2.mem (cat+(τ*F+c j)*L1) = (osx6Cnt c j (c j) : ℤ) := ic _ hr2
    have e3 : ESR lim σ2 r' (M (v 8) +' k 1) ((osx6Cnt c j (c j)+1 : ℕ) : ℤ) :=
      ESR.addN (ESR.load (ESR.var n8) (by omega) hcc (ir (hlv _ hr2)))
        (ESR.const (by have := osx6Cnt_le c j (c j); have := hB 1 (by omega); simpa using this))
        (hB _ (by have := osx6Cnt_le c j (c j); omega))
    refine IEnds.hstore_last (ESR.var n8) e3 (by omega) (by simp [Expr.cost]) ?_
    have hmem : ∀ y, (Function.update σ2.mem (cat+(τ*F+c j)*L1) ((osx6Cnt c j (c j)+1 : ℕ) : ℤ)) y =
        if y = cat+(τ*F+c j)*L1 then ((osx6Cnt c j (c j)+1 : ℕ) : ℤ) else σ.mem y := by
      intro y; simp [Function.update_apply, hσ2, hσ1]
    refine ⟨by simpa [hσ2, hσ1] using hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [hσ2, hσ1, Function.update_apply] using l0
    · simpa [hσ2, hσ1, Function.update_apply] using l1
    · simpa [hσ2, hσ1, Function.update_apply] using l2
    · simpa [hσ2, hσ1, Function.update_apply] using l3
    · simpa [hσ2, hσ1, Function.update_apply] using l4
    · simpa [hσ2, hσ1, Function.update_apply] using l5
    · intro y hy
      show (Function.update σ2.mem (cat+(τ*F+c j)*L1) _) y = μ y
      rw [hmem, if_neg (hy _ hr2)]
      exact im y hy
    · intro k hk
      show (Function.update σ2.mem (cat+(τ*F+c j)*L1) _) (cat+(τ*F+k)*L1) = _
      rw [hmem, osx6Cnt_succ]
      by_cases h : k = c j
      · subst h; simp
      · rw [if_neg (fun h' => h (osx6_cell_inj hL1 hk hr2 h')), if_neg (Ne.symm h)]
        have := ic k hk
        simpa [hσ2, hσ1] using this
    · exact ir.trans (Set.subset_insert _ _)
  · rintro σ r' hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨im, ic, ir⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨trivial, by simp [Expr.val, l3, hl], trivial⟩
  · simp [Expr.cost]; omega
  · exact fun _ _ h => h

theorem osx6_idx_unique {a b c d N : ℕ} (h : a*N+b = c*N+d) (hb : b < N) (hd : d < N) :
    a = c ∧ b = d := by
  have h1 : (a*N+b)/N = a := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hb]; simp
  have h2 : (c*N+d)/N = c := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd]; simp
  have : a = c := by rw [← h1, ← h2, h]
  subst this
  exact ⟨rfl, by omega⟩

theorem osx6_cell_inj2 {cat τ τ' F L1 k k' : ℕ} (hL : 1 ≤ L1) (hk : k < F) (hk' : k' < F)
    (h : cat+(τ*F+k)*L1 = cat+(τ'*F+k')*L1) : τ = τ' ∧ k = k' := by
  have : (τ*F+k)*L1 = (τ'*F+k')*L1 := by omega
  exact osx6_idx_unique (Nat.eq_of_mul_eq_mul_right hL this) hk hk'

/-- `cn(cat, pt, T, S, F, L1)`: `cr` for every `τ < T`. -/
def osx6CnBody (cr : ℕ) : Stmt := Stmt.for 6 (v 2) (.call cr [v 0, v 1, v 6, v 3, v 4, v 5] 7)

theorem osx6_cn_meets {p cr : ℕ} (hp : P[p]? = some (osx6CnBody cr))
    (hcr : P[cr]? = some osx6CrBody) (hS : Std lim) (hd : d+1 < lim.depth)
    (cat pt T S F L1 : ℕ) (c : ℕ → ℕ → ℕ) (μ : ℕ → ℤ) (r : Set ℤ) (hL1 : 1 ≤ L1)
    (hsp : cat+T*F*L1 ≤ lim.space) (hdisj : pt+T*S ≤ cat) (hS1 : S+1 ≤ lim.space)
    (hTw : T ≤ lim.space)
    (hrow : ∀ τ < T, ∀ i < S, μ (pt+τ*S+i) = (c τ i : ℤ) ∧ c τ i < F ∧
      ((pt+τ*S+i : ℕ) : ℤ) ∈ r)
    (hz : ∀ τ < T, ∀ k < F, μ (cat+(τ*F+k)*L1) = 0)
    (hlv : ∀ τ < T, ∀ k < F, ((cat+(τ*F+k)*L1 : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(cat : ℤ),(pt : ℤ),(T : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)] μ r
      (T*(40*S+30)+10)
      (fun _ μ' r' => (∀ y, (∀ τ < T, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → μ' y = μ y) ∧
        (∀ τ < T, ∀ k < F, μ' (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r') := by
  have hw := hS.space_le
  refine IMeets.of_body hp ?_
  unfold osx6CnBody
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hTw' : (T : ℤ) ≤ lim.word := hB T hTw
  refine IEnds.mono (IEnds.for (i := 6) (hi := v 2) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(pt : ℤ),(T : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)], μ⟩) (r := r)
    (T := T*(1+(40*S+20)+7)+1+5)
    (Q := fun σ' r' => (∀ y, (∀ τ < T, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ τ < T, ∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r')
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = pt ∧ σ'.loc 2 = T ∧ σ'.loc 3 = S ∧ σ'.loc 4 = F ∧
        σ'.loc 5 = L1 ∧ (∀ y, (∀ τ < j, ∀ k < F, y ≠ cat+(τ*F+k)*L1) → σ'.mem y = μ y) ∧
        (∀ τ < j, ∀ k < F, σ'.mem (cat+(τ*F+k)*L1) = (osx6Cnt (c τ) S k : ℤ)) ∧ r ⊆ r')
    T (40*S+20) ?_ ?_ ?_ ?_ hTw' (by simp [Expr.cost])) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, fun τ hτ => by omega, subset_rfl⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    have hjF : j*F+F ≤ T*F := by nlinarith
    have hjL : (j*F+F)*L1 ≤ T*F*L1 := Nat.mul_le_mul_right _ hjF
    have hjS : j*S+S ≤ T*S := by nlinarith
    have hnot : ∀ y, y < cat → ∀ τ < j, ∀ k < F, y ≠ cat+(τ*F+k)*L1 := fun y hy τ _ k _ => by omega
    have hpm := osx6_cr_meets (d := d+1) hcr hS cat pt j S F L1 (c j) σ.mem r' hL1
      (by omega) (by omega) hS1
      (fun i hi => by
        obtain ⟨a1, a2, a3⟩ := hrow j hj i hi
        exact ⟨by rw [im _ (hnot _ (by omega))]; exact a1, a2, ir a3⟩)
      (fun k hk => by
        rw [im _ (fun τ hτ k' hk' h => by
          have := (osx6_cell_inj2 hL1 hk hk' h).1; omega)]
        exact hz j hj k hk)
      (fun k hk => ir (hlv j hj k hk))
    refine IEnds.call (args := [v 0, v 1, v 6, v 3, v 4, v 5])
      (vals := [(cat : ℤ),(pt : ℤ),(j : ℤ),(S : ℤ),(F : ℤ),(L1 : ℤ)]) hpm (fun e he => ?_) ?_
      (fun e he => ?_) (by omega) (by simp [Expr.cost]; omega) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · simp [Expr.val, l0, l1, hl, l3, l4, l5]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> trivial
    · rintro ret μ' r'' ⟨a1, a2, a3⟩
      refine ⟨by simpa [Function.update_apply] using hl, by simpa [Function.update_apply] using l0,
        by simpa [Function.update_apply] using l1, by simpa [Function.update_apply] using l2,
        by simpa [Function.update_apply] using l3, by simpa [Function.update_apply] using l4,
        by simpa [Function.update_apply] using l5, fun y hy => ?_, fun τ hτ k hk => ?_, ir.trans a3⟩
      · show μ' y = μ y
        rw [a1 y (fun k hk => hy j (by omega) k hk)]
        exact im y (fun τ hτ => hy τ (by omega))
      · show μ' _ = _
        by_cases h : τ = j
        · subst h; exact a2 k hk
        · have hτj : τ < j := by omega
          rw [a1 _ (fun k' hk' h' => h (osx6_cell_inj2 hL1 hk hk' h').1)]
          exact ic τ hτj k hk
  · rintro σ r' hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨fun y hy => im y hy, ic, ir⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ic, ir⟩
    exact ⟨trivial, by simp [Expr.val, l2, hl], trivial⟩
  · simp [Expr.cost]; nlinarith
  · exact fun _ _ h => h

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
# H2 / Q3, shells X6: the unit loop, definitions and sums over the linear unit index
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- A unit quantity at the linear index `j = τ·F+f` (`0` beyond). -/
def osx6W (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) (j : ℕ) : ℕ :=
  if h : j < o.T*o.F then
    g (o.U ⟨j / o.F, (Nat.div_lt_iff_lt_mul (by
      rcases Nat.eq_zero_or_pos o.F with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0)).mpr h⟩ ⟨j % o.F, Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos o.F with h0 | h0
      · rw [h0] at h; simp at h
      · exact h0)⟩)
  else 0

theorem osx6W_pair (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) (τ : Fin o.T) (f : Fin o.F) :
    osx6W o g (τ.val*o.F+f.val) = g (o.U τ f) := by
  have hF : 0 < o.F := f.pos
  have hlt : τ.val*o.F+f.val < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
  unfold osx6W
  rw [dif_pos hlt]
  have h1 : (τ.val*o.F+f.val)/o.F = τ.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hF, Nat.div_eq_of_lt f.isLt]; simp
  have h2 : (τ.val*o.F+f.val)%o.F = f.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt f.isLt
  congr 2
  · exact Fin.ext h1
  · exact Fin.ext h2

theorem osx6_decomp (o : H2Q3OSObj C x hp) {k : ℕ} (hk : k < o.T*o.F) :
    ∃ (τ : Fin o.T) (f : Fin o.F), τ.val*o.F+f.val = k := by
  have hF : 0 < o.F := by
    rcases Nat.eq_zero_or_pos o.F with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  refine ⟨⟨k/o.F, (Nat.div_lt_iff_lt_mul hF).mpr hk⟩, ⟨k%o.F, Nat.mod_lt _ hF⟩, ?_⟩
  simp only
  rw [Nat.mul_comm]; exact Nat.div_add_mod k o.F

theorem osx6W_sum (o : H2Q3OSObj C x hp) (g : UnitSpec → ℕ) :
    ∑ j ∈ Finset.range (o.T*o.F), osx6W o g j = ∑ τ : Fin o.T, ∑ f : Fin o.F, g (o.U τ f) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => osx6W o g j) (o.T*o.F)]
  rw [← Fintype.sum_prod_type' (fun (τ : Fin o.T) (f : Fin o.F) => g (o.U τ f))]
  refine Fintype.sum_equiv (finProdFinEquiv (m := o.T) (n := o.F)).symm
    (fun j : Fin (o.T*o.F) => osx6W o g j.val) (fun p : Fin o.T × Fin o.F => g (o.U p.1 p.2)) ?_
  intro j
  have hj := j.isLt
  have e := osx6W_pair o g (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have e2 : ((finProdFinEquiv.symm j).1.val*o.F+(finProdFinEquiv.symm j).2.val) = j.val := by
    simp only [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
    rw [Nat.mul_comm]; exact Nat.div_add_mod j.val o.F
  rw [e2] at e
  exact e

/-- The cells of the catalogs of the first `k` units. -/
def osx6Pre (o : H2Q3OSObj C x hp) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, osx6W o h2Q3OSCatCellsU j

theorem osx6Pre_succ (o : H2Q3OSObj C x hp) (τ : Fin o.T) (f : Fin o.F) :
    osx6Pre o (τ.val*o.F+f.val+1) = osx6Pre o (τ.val*o.F+f.val) + h2Q3OSCatCellsU (o.U τ f) := by
  unfold osx6Pre
  rw [Finset.sum_range_succ, osx6W_pair]

theorem osx6Pre_total (o : H2Q3OSObj C x hp) :
    osx6Pre o (o.T*o.F) = ∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatCellsU (o.U τ f) :=
  osx6W_sum o _

theorem osx6Pre_mono (o : H2Q3OSObj C x hp) {j k : ℕ} (h : j ≤ k) : osx6Pre o j ≤ osx6Pre o k := by
  unfold osx6Pre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

/-- The catalogs of the units below `k` are written, in `[cat+T·F·(L+1)·2, e)`. -/
def OSX6Done (o : H2Q3OSObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (cat e k : ℕ) : Prop :=
  ∀ (τ : Fin o.T) (f : Fin o.F), τ.val*o.F+f.val < k →
    oracleLightDenseSpan r (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) ((o.L+1)*2) ∧
    ∀ t : Fin (o.L+1), ∃ ptr : ℕ,
    Seg μ (cat+((τ.val*o.F+f.val)*(o.L+1)+t.val)*2)
      [(ptr : ℤ),((((o.U τ f).catalog t.val).length : ℕ) : ℤ)] ∧
    Seg μ ptr (((o.U τ f).catalog t.val).flatMap (h2Q3HistWords o.L)) ∧
    cat+o.T*o.F*(o.L+1)*2 ≤ ptr ∧ ptr+(o.L+2)*((o.U τ f).catalog t.val).length ≤ e ∧
    oracleLightDenseSpan r ptr ((o.L+2)*((o.U τ f).catalog t.val).length)

/-- The invariant of the unit loop after `k` units. -/
structure OSX6Inv (o : H2Q3OSObj C x hp) (μin μ : ℕ → ℤ) (live r : Set ℤ) (cat e k : ℕ) : Prop where
  below : ∀ y < o.fr₀, μ y = μin y
  cnt : ∀ (τ : Fin o.T) (f : Fin o.F), k ≤ τ.val*o.F+f.val →
    μ (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ)
  done : OSX6Done o μ r cat e k
  elo : cat+o.T*o.F*((o.L+1)*2) ≤ e
  ehi : e ≤ cat+o.T*o.F*((o.L+1)*2)+osx6Pre o k
  live : live ⊆ r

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
# H2 / Q3, shells X6: one `scat` call of the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem osx6_Ws_mono {a b : ℕ} (h : a ≤ b) : h2Q3OSWs a ≤ h2Q3OSWs b := by
  unfold h2Q3OSWs
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_right (by norm_num) h)

theorem osx6_cap_mono {a b : ℕ} (h : a ≤ b) : (a+2)*2^a ≤ (b+2)*2^b :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) h)

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p}

/-- The space needed by the call of unit `k`. -/
theorem osx6_ucap (o : H2Q3OSObj C x hp) {lim : Limits}
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (τ : Fin o.T) (f : Fin o.F)
    (hn : (o.U τ f).n ≤ h2QSites x hp) {e : ℕ}
    (hehi : e ≤ o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2)+
      osx6Pre o (τ.val*o.F+f.val)) :
    e+h2Q3OSCatCellsU (o.U τ f)+((o.U τ f).n+2)*2^(o.U τ f).n ≤ lim.space := by
  have h1 := osx6Pre_succ o τ f
  have h2 : osx6Pre o (τ.val*o.F+f.val+1) ≤ osx6Pre o (o.T*o.F) :=
    osx6Pre_mono o (by have := h2q3_idx_lt τ.isLt f.isLt; omega)
  rw [osx6Pre_total] at h2
  have h3 := osx6_cap_mono hn
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  unfold h2Q3OSCells at hspc
  omega

theorem osx6_a_cnt {cat k k' TF L1 e : ℕ} (hk : k+1 ≤ k') (hk' : k' < TF)
    (he : cat+TF*L1 ≤ e) (hL : 0 < L1) :
    cat+k'*L1 < e ∧ cat+k*L1+L1 ≤ cat+k'*L1 ∧ cat ≤ cat+k'*L1 := by
  have h1 : (k'+1)*L1 ≤ TF*L1 := Nat.mul_le_mul_right _ hk'
  have h2 : (k+1)*L1 ≤ k'*L1 := Nat.mul_le_mul_right _ hk
  refine ⟨by nlinarith, by nlinarith, by omega⟩

theorem osx6_a_old {cat k k' TF Lp t i e : ℕ} (hk : k'+1 ≤ k) (hk' : k < TF) (ht : t < Lp) (hi : i < 2)
    (he : cat+TF*(Lp*2) ≤ e) :
    cat+(k'*Lp+t)*2+i < cat+k*(Lp*2) ∧ cat ≤ cat+(k'*Lp+t)*2+i ∧ cat+(k'*Lp+t)*2+i < e := by
  have h1 : (k'+1)*(Lp*2) ≤ k*(Lp*2) := Nat.mul_le_mul_right _ hk
  have h2 : k*(Lp*2) ≤ TF*(Lp*2) := Nat.mul_le_mul_right _ hk'.le
  have h3 : (k'*Lp+t)*2+i < (k'+1)*(Lp*2) := by nlinarith
  refine ⟨by omega, by omega, by omega⟩

theorem osx6_a_ptr {cat k TF Lp ptr y e : ℕ} (hk : k < TF) (hp : cat+TF*Lp*2 ≤ ptr) (hy : ptr ≤ y)
    (hye : y < e) :
    cat+k*(Lp*2)+Lp*2 ≤ y ∧ cat ≤ y ∧ y < e := by
  have h1 : (k+1)*(Lp*2) ≤ TF*(Lp*2) := Nat.mul_le_mul_right _ hk
  have h2 : TF*Lp*2 = TF*(Lp*2) := by ring
  refine ⟨by nlinarith, by omega, hye⟩

/-- Positions: the unit words, the count cells and the catalogs are below/above the `scat` regions. -/
theorem osx6_ucall {c4 : ℕ} {A : H2Q3OSAddr} {P : Program} (hscat : H2Q3OSCatSpec c4 A P)
    {lim : Limits} (d : ℕ) (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live live0 r : Set ℤ}
    {ra ctx dsc geo pt ut : ℕ} (hf : OSX6Facts o μin live0 ra ctx dsc geo pt ut) (hl0 : live0 ⊆ live)
    (hS : Std lim) (hd : d+6 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp)
    (hunit : ∀ τ f, (o.U τ f).L = o.L) {e : ℕ} (τ : Fin o.T) (f : Fin o.F)
    (hI : OSX6Inv o μin μ live r (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (τ.val*o.F+f.val)) :
    IMeets lim P A.scat d [(((o.U τ f).n : ℕ) : ℤ),(((o.U τ f).L : ℕ) : ℤ),
      ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ),(o.fr₀ : ℤ),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ),(e : ℤ)] μ r
      (c4*h2Q3OSCatW (o.U τ f).n (o.U τ f).L)
      (fun ret μ' r' => ∃ e' : ℕ, ret = (e' : ℤ) ∧
        OSX6Inv o μin μ' live r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e' (τ.val*o.F+f.val+1)) := by
  set S := h2QSites x hp with hSdef
  set cat := o.fr₀+h2Q3OSWs S with hcat
  have hkT : (τ.val*o.F+f.val) < o.T*o.F := h2q3_idx_lt τ.isLt f.isLt
  have hUL := hunit τ f
  have hn := nS τ f
  have hWs := osx6_Ws_mono hn
  have hr0 := hf.rfr
  have hutb := hf.utb
  have hu1 : ((τ.val*o.F+f.val)+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hkT
  have hu : ut+(τ.val*o.F+f.val)*(o.L+2)+(o.L+2) ≤ o.fr₀ := by
    have : ((τ.val*o.F+f.val)+1)*(o.L+2) = (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) := by ring
    omega
  have hk1 : ((τ.val*o.F+f.val)+1)*((o.L+1)*2) ≤ o.T*o.F*((o.L+1)*2) := Nat.mul_le_mul_right _ hkT
  have hk2 : ((τ.val*o.F+f.val)+1)*((o.L+1)*2) = (τ.val*o.F+f.val)*((o.L+1)*2)+(o.L+1)*2 := by ring
  have hws : o.fr₀+h2Q3OSWs (o.U τ f).n ≤ cat+(τ.val*o.F+f.val)*((o.L+1)*2) := by omega
  have hidx : cat+(τ.val*o.F+f.val)*((o.L+1)*2)+2*((o.U τ f).L+1) ≤ e := by
    have := hI.elo
    rw [hUL]
    omega
  have hcap := osx6_ucap o hspc τ f hn hI.ehi
  have hwU : (((16^(o.U τ f).n : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    exact_mod_cast le_trans (Nat.pow_le_pow_right (by norm_num) hn) (by unfold h2Q3OSWord; exact Nat.le_add_right _ _)
  have hSeg : Seg μ (ut+(τ.val*o.F+f.val)*(o.L+2)) (((o.U τ f).h : ℤ) :: (List.range ((o.U τ f).L+1)).map
      fun t => (((o.U τ f).sizes t : ℕ) : ℤ)) := by
    refine (hf.unitSeg τ f).congr fun i hi => ?_
    refine hI.below _ ?_
    simp only [List.length_cons, List.length_map, List.length_range] at hi
    have := hUL; rw [hUL] at hi
    omega
  have hspan : oracleLightDenseSpan r (ut+(τ.val*o.F+f.val)*(o.L+2)) ((o.U τ f).L+2) := by
    rw [hUL]; exact h2q3_dense_mono (hl0.trans hI.live) (hf.unitD τ f)
  have hsc := hscat lim d (o.U τ f) μ r (ut+(τ.val*o.F+f.val)*(o.L+2)) o.fr₀ (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) e hSeg
    hspan (by rw [hUL]; omega) hws hidx hcap hS hd hwU
  refine hsc.mono le_rfl ?_
  rintro ret μ' r' ⟨e', hret, helo, hehi, hsame, hr, hdidx, hcatl⟩
  refine ⟨e', hret, ?_⟩
  have hL1pos : 0 < (o.L+1)*2 := by omega
  have hkeep : ∀ y, y < e → (y < o.fr₀ ∨ cat ≤ y) →
      (y < cat+(τ.val*o.F+f.val)*((o.L+1)*2) ∨ cat+(τ.val*o.F+f.val)*((o.L+1)*2)+(o.L+1)*2 ≤ y) →
      μ' y = μ y := by
    intro y hy h1 h2
    refine hsame y ⟨?_, ?_, ?_⟩
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (by clear * - h hcat hWs; omega)
    · rcases h2 with h | h
      · exact Or.inl h
      · exact Or.inr (by rw [hUL]; clear * - h; omega)
    · exact Or.inl hy
  have helo' := hI.elo
  have hWse : o.fr₀ ≤ cat := by clear * - hcat; omega
  have hTF := hI.elo
  refine ⟨fun y hy => ?_, fun τ' f' hk' => ?_, fun τ' f' hk' => ⟨?_, fun t => ?_⟩, le_trans hI.elo helo, ?_,
    hI.live.trans hr⟩
  · rw [hkeep y (by clear * - hy hWse helo'; omega) (Or.inl hy) (Or.inl (by clear * - hy hWse; omega))]
    exact hI.below y hy
  · have hkt : τ'.val*o.F+f'.val < o.T*o.F := h2q3_idx_lt τ'.isLt f'.isLt
    obtain ⟨c1, c2, c3⟩ := osx6_a_cnt hk' hkt hI.elo hL1pos
    rw [hkeep _ c1 (Or.inr c3) (Or.inr c2)]
    exact hI.cnt τ' f' (by omega)
  · by_cases hlt : τ'.val*o.F+f'.val < τ.val*o.F+f.val
    · exact h2q3_dense_mono hr (hI.done τ' f' hlt).1
    · have hτf : τ'.val*o.F+f'.val = τ.val*o.F+f.val := by omega
      obtain ⟨h1, h2⟩ := osx6_idx_unique hτf f'.isLt f.isLt
      have e1 : τ' = τ := Fin.ext h1
      have e2 : f' = f := Fin.ext h2
      subst e1 e2
      simp only [hUL] at hdidx
      have h6 : (2:ℤ)*((o.L:ℤ)+1) = ((o.L:ℤ)+1)*2 := by ring
      rw [h6] at hdidx; exact hdidx
  · by_cases hlt : τ'.val*o.F+f'.val < τ.val*o.F+f.val
    · obtain ⟨ptr, p1, p2, p3, p4, p5⟩ := (hI.done τ' f' hlt).2 t
      have hm5 : o.T*o.F*(o.L+1)*2 = o.T*o.F*((o.L+1)*2) := by ring
      have hTe : cat+o.T*o.F*((o.L+1)*2) ≤ e := hI.elo
      refine ⟨ptr, p1.congr fun i hi => ?_, p2.congr fun i hi => ?_, p3, by omega,
        h2q3_dense_mono hr p5⟩
      · simp only [List.length_cons, List.length_nil] at hi
        obtain ⟨a1, a2, a3⟩ := osx6_a_old (Nat.succ_le_of_lt hlt) hkT t.isLt (by omega : i < 2) hTe
        exact hkeep _ a3 (Or.inr a2) (Or.inl a1)
      · simp only [List.length_flatMap] at hi
        have hw1 : (fun hh : Hist (o.U τ' f').n => (h2Q3HistWords o.L hh).length) = fun _ => o.L+2 := by
          funext hh; simp [h2Q3HistWords]
        rw [hw1, List.map_const', List.sum_replicate, smul_eq_mul] at hi
        have hi' : ptr+i < e := by rw [Nat.mul_comm] at hi; omega
        obtain ⟨a1, a2, a3⟩ := osx6_a_ptr hkT (by rw [← hm5] at hTe; omega : cat+o.T*o.F*(o.L+1)*2 ≤ ptr)
          (Nat.le_add_right ptr _) hi'
        exact hkeep _ a3 (Or.inr a2) (Or.inr a1)
    · have hτf : τ'.val*o.F+f'.val = τ.val*o.F+f.val := by omega
      obtain ⟨h1, h2⟩ := osx6_idx_unique hτf f'.isLt f.isLt
      have e1 : τ' = τ := Fin.ext h1
      have e2 : f' = f := Fin.ext h2
      subst e1 e2
      obtain ⟨ptr, p1, p2, p3, p4, p5⟩ := hcatl ⟨t.val, by rw [hUL]; exact t.isLt⟩
      simp only [hUL, Fin.val_mk] at p2 p4 p5
      have hm5 : o.T*o.F*(o.L+1)*2 = o.T*o.F*((o.L+1)*2) := by ring
      refine ⟨ptr, ?_, p2, by clear * - p3 hm5 helo'; omega, p4, p5⟩
      have : cat+((τ'.val*o.F+f'.val)*(o.L+1)+t.val)*2 = cat+(τ'.val*o.F+f'.val)*((o.L+1)*2)+2*t.val := by ring
      rw [this]; exact p1
  · have h1 := osx6Pre_succ o τ f
    have h3 := hI.ehi
    clear * - h1 hehi h3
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
# H2 / Q3, shells X6: the unit loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `units(cat, L1, L, ut, ws, TF, out0)`: `scat` for every unit; returns the end of the catalogs. -/
def osx6UBody (scat : ℕ) : Stmt :=
  Stmt.for 7 (v 5) (.call scat [M (v 0 +' v 7 *' v 1), v 2, v 3 +' v 7 *' (v 2 +' k 2), v 4,
    v 0 +' v 7 *' v 1, v 6] 6) ;; .set 0 (v 6)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem osx6_list6 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 a4 a5 a6 : Expr}
    {z1 z2 z3 z4 z5 z6 : ℤ} (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2)
    (h3 : ESR lim σ r a3 z3) (h4 : ESR lim σ r a4 z4) (h5 : ESR lim σ r a5 z5)
    (h6 : ESR lim σ r a6 z6) :
    (∀ e ∈ [a1,a2,a3,a4,a5,a6], e.Safe lim σ) ∧
      [a1,a2,a3,a4,a5,a6].map (·.val σ) = [z1,z2,z3,z4,z5,z6] ∧
      ∀ e ∈ [a1,a2,a3,a4,a5,a6], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2]

theorem osx6_u_sp (o : H2Q3OSObj C x hp) {lim : Limits}
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) :
    o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) ≤ lim.space := by
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  unfold h2Q3OSCells at hspc
  omega

theorem osx6_u_meets {c4 : ℕ} {A : H2Q3OSAddr} {P : Program} {p : ℕ} {lim : Limits} {d : ℕ}
    (hscat : H2Q3OSCatSpec c4 A P) (hpp : P[p]? = some (osx6UBody A.scat))
    (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live0 r : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μin live0 ra ctx dsc geo pt ut) (hl0 : live0 ⊆ r)
    (hS : Std lim) (hd : d+7 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp)
    (hunit : ∀ τ f, (o.U τ f).L = o.L)
    (hbel : ∀ y < o.fr₀, μ y = μin y)
    (hcnt : ∀ (τ : Fin o.T) (f : Fin o.F),
      μ (o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ))
    (hcl : ∀ (τ : Fin o.T) (f : Fin o.F),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ),(((o.L+1)*2 : ℕ) : ℤ),(o.L : ℤ),
      (ut : ℤ),(o.fr₀ : ℤ),((o.T*o.F : ℕ) : ℤ),
      ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)] μ r
      (c4*(∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+38*(o.T*o.F)+10)
      (fun ret μ' r' => ∃ e : ℕ, ret = (e : ℤ) ∧
        OSX6Inv o μin μ' r r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F)) := by
  have hw0 := hS.space_le
  refine IMeets.of_body hpp ?_
  unfold osx6UBody
  set S := h2QSites x hp with hSdef
  set cat := o.fr₀+h2Q3OSWs S with hcat
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  have hcsp := osx6_u_sp o hspc
  have hutb := hf.utb
  have hr4 := hf.rfr
  have hTFw : ((o.T*o.F : ℕ) : ℤ) ≤ lim.word := hB _ (by
    have : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have hTFL : o.T*o.F*(o.L+2) ≤ o.r₀ := by omega
  refine IEnds.seq (c4*(∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+
      38*(o.T*o.F)+8) (IEnds.forSum (i := 7) (hi := v 5) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(cat : ℤ),(((o.L+1)*2 : ℕ) : ℤ),(o.L : ℤ),(ut : ℤ),(o.fr₀ : ℤ),
      ((o.T*o.F : ℕ) : ℤ),((cat+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)], μ⟩) (r := r)
    (Q := fun σ' r' => ∃ e : ℕ, σ'.loc 6 = e ∧ OSX6Inv o μin σ'.mem r r' cat e (o.T*o.F))
    (fun j σ' r' => σ'.loc 0 = cat ∧ σ'.loc 1 = ((o.L+1)*2 : ℕ) ∧ σ'.loc 2 = o.L ∧ σ'.loc 3 = ut ∧
      σ'.loc 4 = o.fr₀ ∧ σ'.loc 5 = ((o.T*o.F : ℕ) : ℤ) ∧
      ∃ e : ℕ, σ'.loc 6 = e ∧ OSX6Inv o μin σ'.mem r r' cat e j)
    (o.T*o.F) (fun j => c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+30) ?_ ?_ ?_ ?_ hTFw ?_) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], cat+o.T*o.F*((o.L+1)*2), by simp [frame], ?_⟩
    refine ⟨hbel, fun τ f _ => hcnt τ f, fun τ f h => absurd h (by omega), le_rfl, ?_, subset_rfl⟩
    simp [osx6Pre]
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, e, l6, hI⟩
    obtain ⟨τ, f, hk⟩ := osx6_decomp o hj
    subst hk
    have hpm := osx6_ucall hscat (d+1) o hf hl0 hS (by omega) hw hspc nS hunit (e := e) τ f hI
    have hcl' := fun (τ : Fin o.T) (f : Fin o.F) => (hI.live) (hcl τ f)
    have hTFj : τ.val*o.F+f.val < o.T*o.F := hj
    have hj1 : (τ.val*o.F+f.val)*((o.L+1)*2) < o.T*o.F*((o.L+1)*2) :=
      Nat.mul_lt_mul_of_pos_right hj (by omega)
    have hj2 : (τ.val*o.F+f.val)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hj.le
    have hP1 : (τ.val*o.F+f.val)*((o.L+1)*2) ≤ lim.space :=
      le_trans hj1.le (le_trans (Nat.le_add_left _ _) hcsp)
    have hP2 : cat+(τ.val*o.F+f.val)*((o.L+1)*2) < lim.space :=
      lt_of_lt_of_le (Nat.add_lt_add_left hj1 _) hcsp
    have hjs : τ.val*o.F+f.val ≤ lim.space := by
      have : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
      have h3 : o.T*o.F*((o.L+1)*2) ≤ lim.space := le_trans (Nat.le_add_left _ _) hcsp
      exact le_trans hj.le (le_trans this h3)
    have ea : ESR lim σ r' (v 0 +' v 7 *' v 1) ((cat+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l0) (ESR.mulN (ESR.var hl) (ESR.var l1) (hB _ hP1)) (hB _ hP2.le)
    have e1 : ESR lim σ r' (M (v 0 +' v 7 *' v 1)) (((o.U τ f).n : ℕ) : ℤ) :=
      ESR.load ea hP2 (hI.cnt τ f le_rfl) (hcl' τ f)
    have e2 : ESR lim σ r' (v 2) (((o.U τ f).L : ℕ) : ℤ) := ESR.var (by rw [l2, hunit]) 
    have hq1 : (τ.val*o.F+f.val+1)*(o.L+2) ≤ o.T*o.F*(o.L+2) := Nat.mul_le_mul_right _ hj
    have hq2 : (τ.val*o.F+f.val+1)*(o.L+2) = (τ.val*o.F+f.val)*(o.L+2)+(o.L+2) := by ring
    have hfs : o.fr₀ ≤ lim.space := by clear * - hcsp; omega
    have hq3 : (τ.val*o.F+f.val)*(o.L+2) ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hq4 : o.L+2 ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hq5 : ut+(τ.val*o.F+f.val)*(o.L+2) ≤ lim.space := by clear * - hq1 hq2 hutb hr4 hfs; omega
    have hc2 : ((2:ℕ):ℤ) ≤ lim.word := by have := hS.const_le; norm_num; omega
    have e3 : ESR lim σ r' (v 3 +' v 7 *' (v 2 +' k 2))
        ((ut+(τ.val*o.F+f.val)*(o.L+2) : ℕ) : ℤ) :=
      ESR.addN (ESR.var l3) (ESR.mulN (ESR.var hl)
        (ESR.addN (ESR.var l2) (ESR.const hc2) (hB _ hq4)) (hB _ hq3)) (hB _ hq5)
    have e4 : ESR lim σ r' (v 4) (o.fr₀ : ℤ) := ESR.var l4
    have e6 : ESR lim σ r' (v 6) (e : ℤ) := ESR.var l6
    obtain ⟨s1, s2, s3⟩ := osx6_list6 e1 e2 e3 e4 ea e6
    refine IEnds.call (args := [M (v 0 +' v 7 *' v 1), v 2, v 3 +' v 7 *' (v 2 +' k 2), v 4,
      v 0 +' v 7 *' v 1, v 6]) hpm s1 s2 s3 (by omega) ?_ ?_
    · have hW := osx6W_pair o (fun U => h2Q3OSCatW U.n U.L) τ f
      rw [hW]
      simp [Expr.cost]
      omega
    · rintro ret μ' r'' ⟨e', hret, hI'⟩
      refine ⟨by simpa [Function.update_apply] using hl, ?_⟩
      refine ⟨by simpa [Function.update_apply] using l0, by simpa [Function.update_apply] using l1,
        by simpa [Function.update_apply] using l2, by simpa [Function.update_apply] using l3,
        by simpa [Function.update_apply] using l4, by simpa [Function.update_apply] using l5,
        e', by simp [Function.update_apply, hret], hI'⟩
  · rintro σ r' hl ⟨-, -, -, -, -, -, e, l6, hI⟩
    exact ⟨e, l6, hI⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, e, l6, hI⟩
    exact ⟨trivial, by simpa [Expr.val] using l5, trivial⟩
  · have hj : ∀ j, ((v 5).cost+(c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+30)+7) =
        c4*osx6W o (fun U => h2Q3OSCatW U.n U.L) j+38 := fun j => by simp [Expr.cost]; omega
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.mul_sum, osx6W_sum]
    simp [Expr.cost]
    nlinarith
  · rintro σ' r' ⟨e, l6, hI⟩
    refine IEnds.ngkSetLV (e : ℤ) (by simp [Expr.val, l6]) (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
    exact ⟨e, by simp, hI⟩
  · omega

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
# H2 / Q3, shells X6: the request loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `reqs(r₀, cat, sh, pre, ws, R)`: `sreq` for every request. -/
def osx6RBody (sreq : ℕ) : Stmt :=
  Stmt.for 6 (v 5) (.call sreq [v 0, v 6, v 1, v 2, v 3, v 4] 7)

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The slices of the requests below `z` are written. -/
def OSX6RDone (o : H2Q3OSObj C x hp) (μ : ℕ → ℤ) (r : Set ℤ) (sh pre z : ℕ) : Prop :=
  ∀ q : Fin (h2QReqs x hp), q.val < z →
    oracleLightDenseSpan r (sh+q.val*o.F*o.nmax) (o.F*o.nmax) ∧
    oracleLightDenseSpan r (pre+q.val*o.F*(o.L+1)) (o.F*(o.L+1)) ∧
    ∀ f : Fin o.F,
      (∀ (j : Fin (o.U (o.tau q) f).n) (e : Fin ((o.U (o.tau q) f).L+1)),
        j ∈ (o.U (o.tau q) f).shell (o.G.qword (o.tau q) (o.D.query q) f) e ↔
          μ (sh+(q.val*o.F+f.val)*o.nmax+j.val) = (e.val : ℤ)) ∧
      ∀ t : Fin (o.L+1), μ (pre+(q.val*o.F+f.val)*(o.L+1)+t.val) =
        h2Q3Prefix (o.U (o.tau q) f) t.val (o.G.qword (o.tau q) (o.D.query q) f)

theorem osx6_slice_lt {q z F m f j : ℕ} (hz : q < z) (hf : f < F) (hj : j < m) :
    (q*F+f)*m+j < z*F*m := by
  have h1 : (q*F+f+1)*m ≤ z*F*m := Nat.mul_le_mul_right _ (by nlinarith)
  nlinarith

theorem osx6_mulle {j R F m : ℕ} (h : j+1 ≤ R) : (j+1)*F*m ≤ R*F*m :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

/-- The request-count function `j ↦ work of request j`. -/
def osx6Wz (o : H2Q3OSObj C x hp) (j : ℕ) : ℕ :=
  if h : j < h2QReqs x hp then h2Q3OSReqWz o ⟨j, h⟩ else 0

theorem osx6Wz_sum (o : H2Q3OSObj C x hp) :
    ∑ j ∈ Finset.range (h2QReqs x hp), osx6Wz o j = ∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => osx6Wz o j) (h2QReqs x hp)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp [osx6Wz]

theorem osx6_rec_frame {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {hn : 0 < x.n}
    {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem mem' : ℕ → ℤ} {live live' : Set ℤ}
    (o : H2Q3OSObj C x hp) (h : o.Rec Q ps lim hn source plan b hb mem live)
    (hSame : ∀ z < o.fr₀, mem' z = mem z) (hLive : live ⊆ live') :
    o.Rec Q ps lim hn source plan b hb mem' live' :=
  ⟨h2q3s7c_dicted_frame h.1 hSame hLive, h.2⟩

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
# H2 / Q3, shells X6: the request loop, the run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p}

theorem osx6_r_meets {c5 : ℕ} {A : H2Q3OSAddr} {P : Program} {p : ℕ} {lim : Limits} {d : ℕ}
    (hsreq : H2Q3OSReqSpec C Q ps c5 A P) (hpp : P[p]? = some (osx6RBody A.sreq))
    (o : H2Q3OSObj C x hp) (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) {μ : ℕ → ℤ} {live r : Set ℤ}
    (cat sh pre ws e : ℕ)
    (hRec : o.Rec Q ps lim hn source plan b hb μ live) (hl0 : live ⊆ r)
    (hCat : H2Q3OCatAt o.G o.L μ r cat e) (hfr : o.fr₀ ≤ cat) (he : e ≤ sh)
    (hpre : sh+h2QReqs x hp*o.F*o.nmax ≤ pre) (hws : pre+h2QReqs x hp*o.F*(o.L+1) ≤ ws)
    (hsp : ws+h2Q3OSReqWs o ≤ lim.space) (hS : Std lim) (hd : d+5 ≤ lim.depth)
    (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word) (hRw : h2QReqs x hp ≤ lim.space) :
    IMeets lim P p d [(o.r₀ : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ),((h2QReqs x hp : ℕ) : ℤ)]
      μ r (c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+10)
      (fun _ μ' r' => (∀ y < sh, μ' y = μ y) ∧ r ⊆ r' ∧ OSX6RDone o μ' r' sh pre (h2QReqs x hp)) := by
  have hw0 := hS.space_le
  refine IMeets.of_body hpp ?_
  unfold osx6RBody
  set R := h2QReqs x hp with hRdef
  have hRw' : (R : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hRw) hw0
  have hK : ((h2Q3OSReqWz o) = h2Q3OSReqWz o) := rfl
  refine IEnds.mono (IEnds.forSum (i := 6) (hi := v 5) (lim := lim) (P := P) (d := d)
    (σ := ⟨frame [(o.r₀ : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ),(ws : ℤ),(R : ℤ)], μ⟩) (r := r)
    (T := ∑ j ∈ Finset.range R, ((v 5).cost+(c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30)+7)+(v 5).cost+5)
    (Q := fun σ' r' => (∀ y < sh, σ'.mem y = μ y) ∧ r ⊆ r' ∧ OSX6RDone o σ'.mem r' sh pre R)
    (fun j σ' r' => σ'.loc 0 = o.r₀ ∧ σ'.loc 1 = cat ∧ σ'.loc 2 = sh ∧ σ'.loc 3 = pre ∧
      σ'.loc 4 = ws ∧ σ'.loc 5 = (R : ℤ) ∧ (∀ y < sh, σ'.mem y = μ y) ∧ r ⊆ r' ∧
      OSX6RDone o σ'.mem r' sh pre j)
    R (fun j => c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30) ?_ ?_ ?_ ?_ hRw' le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], fun y _ => rfl, subset_rfl, fun q hq => absurd hq (by omega)⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ir, hD⟩
    have hbel : ∀ y < o.fr₀, σ.mem y = μ y := fun y hy => im y (by have := hCat.1; clear * - hy hfr this he; omega)
    have hRec' := osx6_rec_frame o hRec hbel (hl0.trans ir)
    have hCat' := h2q3s7c_catAt_frame hCat (fun y hy => im y (lt_of_lt_of_le hy he)) ir le_rfl
    have hpm := hsreq lim (d+1) o hn source plan b hb σ.mem r' cat sh pre ws e ⟨j, hj⟩ hRec' hCat'
      hfr he hpre hws hsp hS (by omega) hw
    obtain ⟨s1, s2, s3⟩ := osx6_list6 (lim := lim) (σ := σ) (r := r') (ESR.var l0) (ESR.var hl)
      (ESR.var l1) (ESR.var l2) (ESR.var l3) (ESR.var l4)
    refine IEnds.call (args := [v 0, v 6, v 1, v 2, v 3, v 4]) hpm s1 s2 s3 (by omega) ?_ ?_
    · have hW : osx6Wz o j = h2Q3OSReqWz o ⟨j, hj⟩ := by unfold osx6Wz; rw [dif_pos hj]
      rw [hW]; simp [Expr.cost]; omega
    · rintro ret μ' r'' ⟨hsame, hlv, hd1, hd2, hf⟩
      dsimp only at hsame hd1 hd2 hf
      refine ⟨by simpa [Function.update_apply] using hl, ?_⟩
      refine ⟨by simpa [Function.update_apply] using l0, by simpa [Function.update_apply] using l1,
        by simpa [Function.update_apply] using l2, by simpa [Function.update_apply] using l3,
        by simpa [Function.update_apply] using l4, by simpa [Function.update_apply] using l5,
        fun y hy => ?_, ir.trans hlv, fun q hq => ?_⟩
      · show μ' y = μ y
        have hRF : j*o.F*o.nmax ≤ R*o.F*o.nmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        rw [hsame y ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩]
        exact im y hy
      · have hRF : j*o.F*o.nmax ≤ R*o.F*o.nmax := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        have hRF2 : j*o.F*(o.L+1) ≤ R*o.F*(o.L+1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hj.le)
        have hRF3 : (j+1)*o.F*o.nmax ≤ R*o.F*o.nmax := osx6_mulle hj
        by_cases hqj : q.val < j
        · obtain ⟨d1, d2, hF⟩ := hD q hqj
          refine ⟨h2q3_dense_mono hlv d1, h2q3_dense_mono hlv d2, fun f => ⟨fun jj ee => ?_, fun t => ?_⟩⟩
          · have hjj : jj.val < o.nmax := lt_of_lt_of_le jj.isLt (by
              have := (o.G.fam (o.tau q)).hn f
              rw [(hRec.2 (o.tau q)).2] at this; exact this)
            have hlt := osx6_slice_lt hqj f.isLt hjj
            have hk := hsame (sh+(q.val*o.F+f.val)*o.nmax+jj.val) ⟨Or.inl (by clear * - hlt hRF hpre hws; omega),
              Or.inl (by clear * - hlt; omega), Or.inl (by clear * - hlt hRF hpre; omega)⟩
            dsimp only
            rw [hk]
            exact (hF f).1 jj ee
          · have hlt := osx6_slice_lt hqj f.isLt t.isLt
            have hk := hsame (pre+(q.val*o.F+f.val)*(o.L+1)+t.val) ⟨Or.inl (by clear * - hlt hRF2 hws; omega),
              Or.inr (by clear * - hlt hRF3 hpre; omega), Or.inl (by clear * - hlt; omega)⟩
            dsimp only
            rw [hk]
            exact (hF f).2 t
        · have : q = ⟨j, hj⟩ := Fin.ext (by simp only []; omega)
          subst this
          exact ⟨hd1, hd2, fun f => ⟨(hf f).1, (hf f).2⟩⟩
  · rintro σ r' hl ⟨-, -, -, -, -, -, im, ir, hD⟩
    exact ⟨im, ir, hD⟩
  · rintro j σ r' hj hl ⟨l0, l1, l2, l3, l4, l5, im, ir, hD⟩
    exact ⟨trivial, by simpa [Expr.val] using l5, trivial⟩
  · have hj : ∀ j, ((v 5).cost+(c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+30)+7) =
        c5*(osx6Wz o j+(o.F+1)*(o.nmax+o.L+2))+38 := fun j => by simp [Expr.cost]; omega
    rw [Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, osx6Wz_sum]
    simp [Expr.cost]
    rw [hRdef]
    nlinarith
  · exact fun _ _ h => h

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
# H2 / Q3, shells X6: the record
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The record `[rec+5, r₀, cat, sh, pre]` at `rec` (`25`), returned in `0`. -/
def osx6FinBody : Stmt :=
  .store (v 25) (v 25 +' k 5) ;; .store (v 25 +' k 1) (v 1) ;; .store (v 25 +' k 2) (v 16) ;;
  .store (v 25 +' k 3) (v 22) ;; .store (v 25 +' k 4) (v 23) ;; .set 0 (v 25)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_fin_run {σ : State} {r : Set ℤ} {rc r0 cat sh pre : ℕ} (hS : Std lim)
    (h25 : σ.loc 25 = rc) (h1 : σ.loc 1 = r0) (h16 : σ.loc 16 = cat) (h22 : σ.loc 22 = sh)
    (h23 : σ.loc 23 = pre) (hsp : rc+5 ≤ lim.space) :
    IEnds lim P d osx6FinBody σ r 200 fun σ' r' =>
      σ'.loc 0 = rc ∧ (∀ y, (y < rc ∨ rc+5 ≤ y) → σ'.mem y = σ.mem y) ∧
      Seg σ'.mem rc [((rc+5 : ℕ) : ℤ),(r0 : ℤ),(cat : ℤ),(sh : ℤ),(pre : ℤ)] ∧
      r ⊆ r' ∧ ∀ i < 5, ((rc+i : ℕ) : ℤ) ∈ r' := by
  have hw := hS.space_le
  have hc := hS.const_le
  unfold osx6FinBody
  have s1 : ((rc+5 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hsp) hw
  push_cast at s1
  refine IEnds.ngkStoreV rc ((rc+5 : ℕ) : ℤ) (by simp [Expr.val, h25]) (by simp [Expr.val, Op.eval, h25])
    (by ngk_side [h25]) (by ngk_side [h25]) (by omega) (by ngk_side [h25]) (by ngk_side [h25]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+1) (r0 : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h1])
    (by ngk_side [h25]) (by ngk_side [h1]) (by omega) (by ngk_side [h25]) (by ngk_side [h1]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+2) (cat : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h16])
    (by ngk_side [h25]) (by ngk_side [h16]) (by omega) (by ngk_side [h25]) (by ngk_side [h16]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+3) (sh : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h22])
    (by ngk_side [h25]) (by ngk_side [h22]) (by omega) (by ngk_side [h25]) (by ngk_side [h22]) (by ngk_side [h25]) ?_
  refine IEnds.ngkStoreV (rc+4) (pre : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, h25]) (by simp [Expr.val, Function.update_apply, h23])
    (by ngk_side [h25]) (by ngk_side [h23]) (by omega) (by ngk_side [h25]) (by ngk_side [h23]) (by ngk_side [h25]) ?_
  refine IEnds.ngkSetLV (rc : ℤ) (by simp [Expr.val, Function.update_apply, h25]) (by ngk_side []) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨by simp, fun y hy => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · have hi5 : i < 5 := by simpa using hi
    interval_cases i <;> simp [Function.update_apply]
  · intro z hz
    simp only [Set.mem_insert_iff]
    tauto
  · simp only [Set.mem_insert_iff]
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
# H2 / Q3, shells X6: the loop invariants give the stage predicates
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- Dense blocks `[base+q·m, base+(q+1)·m)` for `q < z` are a dense span. -/
theorem osx6_dense_blocks {r : Set ℤ} {base m z : ℕ}
    (h : ∀ q < z, oracleLightDenseSpan r ((base : ℤ)+(q : ℤ)*(m : ℤ)) (m : ℤ)) :
    oracleLightDenseSpan r (base : ℤ) ((z : ℤ)*(m : ℤ)) := by
  intro i hi0 hi
  have hi' : i.toNat < m*z := by
    have : (i.toNat : ℤ) < (z : ℤ)*(m : ℤ) := by rw [Int.toNat_of_nonneg hi0]; exact hi
    have h5 : i.toNat < z*m := by exact_mod_cast this
    rwa [Nat.mul_comm] at h5
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hi'; simp at hi'
    · exact h0
  have hq : i.toNat / m < z := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm] at hi')
  have := h _ hq (((i.toNat % m : ℕ)) : ℤ) (by positivity) (by exact_mod_cast Nat.mod_lt _ hm)
  have h3 : (m:ℤ)*((i.toNat/m : ℕ):ℤ)+((i.toNat%m : ℕ):ℤ) = (i.toNat : ℤ) := by
    exact_mod_cast Nat.div_add_mod i.toNat m
  have h2 : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi0
  have e : (base:ℤ)+((i.toNat/m : ℕ):ℤ)*(m:ℤ)+((i.toNat%m : ℕ):ℤ) = (base:ℤ)+i := by
    linarith
  rw [e] at this
  exact this

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

theorem osx6_catAt (o : H2Q3OSObj C x hp) {μin μ : ℕ → ℤ} {live r : Set ℤ} {cat e : ℕ}
    (h : OSX6Inv o μin μ live r cat e (o.T*o.F)) :
    H2Q3OCatAt o.G o.L μ r cat e := by
  refine ⟨by have := h.elo; rw [Nat.mul_assoc]; exact this, ?_, fun τ f t => ?_⟩
  · have := osx6_dense_blocks (r := r) (base := cat) (m := (o.L+1)*2) (z := o.T*o.F) (fun q hq => by
      obtain ⟨τ, f, rfl⟩ := osx6_decomp o hq
      have := (h.done τ f hq).1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · obtain ⟨hτ, hf⟩ := h.done τ f (h2q3_idx_lt τ.isLt f.isLt)
    obtain ⟨ptr, s1, s2, s3, s4, s5⟩ := hf t
    exact ⟨ptr, s1, s2, s4, s5⟩

theorem osx6_shellAt (o : H2Q3OSObj C x hp) {μ : ℕ → ℤ} {r : Set ℤ} {sh pre fr : ℕ}
    (hfam : ∀ τ, (o.G.fam τ).L = o.L ∧ (o.G.fam τ).nmax = o.nmax)
    (hsh : sh+h2QReqs x hp*o.F*o.nmax ≤ fr) (hpre : pre+h2QReqs x hp*o.F*(o.L+1) ≤ fr)
    (h : OSX6RDone o μ r sh pre (h2QReqs x hp)) :
    H2Q3OShellAt o.G o.L o.nmax μ r sh pre fr := by
  refine ⟨hsh, ?_, hpre, ?_, fun z f => ?_⟩
  · have := osx6_dense_blocks (r := r) (base := sh) (m := o.F*o.nmax) (z := h2QReqs x hp) (fun q hq => by
      have := (h ⟨q, hq⟩ hq).1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · have := osx6_dense_blocks (r := r) (base := pre) (m := o.F*(o.L+1)) (z := h2QReqs x hp) (fun q hq => by
      have := (h ⟨q, hq⟩ hq).2.1
      convert this using 2 <;> push_cast <;> ring)
    convert this using 1; push_cast; ring
  · exact (h z z.isLt).2.2 f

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
# H2 / Q3, shells X6: the driver's reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The reads: `ra, ctx, R, dsc, S, geo, F, T, L, nmax, pt, ut` into `3..14`. -/
def osx6RdBody : Stmt :=
  .set 3 (M (v 1 +' k 1)) ;; .set 4 (M (v 3 +' k 1)) ;;
  .set 5 (M (v 4 +' k 10) -' M (v 4 +' k 9)) ;; .set 6 (M (v 1 +' k 2)) ;; .set 7 (M (v 6)) ;;
  .set 8 (M (v 1 +' k 3)) ;; .set 9 (M (v 8)) ;; .set 10 (M (v 8 +' k 1)) ;;
  .set 11 (M (v 8 +' k 2)) ;; .set 12 (M (v 8 +' k 3)) ;; .set 13 (M (v 8 +' k 4)) ;;
  .set 14 (M (v 8 +' k 6))

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_ldsub {σ : State} {x A c c' : ℕ} (hx : σ.loc x = A) :
    (M (v x +' k c) -' M (v x +' k c')).val σ = σ.mem (A+c)-σ.mem (A+c') := by
  simp only [Expr.val, Op.eval, hx]
  rw [← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast, Int.toNat_natCast]

set_option maxHeartbeats 4000000 in
theorem osx6_rd_run (o : H2Q3OSObj C x hp) {σ : State} {r live : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hS : Std lim) (hf : OSX6Facts o σ.mem live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (h1 : σ.loc 1 = o.r₀) (hfr : o.fr₀+16 ≤ lim.space)
    (hRw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d osx6RdBody σ r 300 fun σ' r' =>
      (∀ i, i < 3 → σ'.loc i = σ.loc i) ∧ σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 3 = ra ∧
      σ'.loc 4 = ctx ∧ σ'.loc 5 = (h2QReqs x hp : ℤ) ∧ σ'.loc 6 = dsc ∧
      σ'.loc 7 = (h2QSites x hp : ℤ) ∧ σ'.loc 8 = geo ∧ σ'.loc 9 = o.F ∧ σ'.loc 10 = o.T ∧
      σ'.loc 11 = o.L ∧ σ'.loc 12 = o.nmax ∧ σ'.loc 13 = pt ∧ σ'.loc 14 = ut := by
  have hw := hS.space_le
  have hc := hS.const_le
  obtain ⟨m1, m2, m3, rl, rfr, a1, al, c9, c10, cR, d0, dl, g0, g1, g2, g3, g4, g6, gl, lt1, lt2,
    lt3, lt4, -⟩ := hf
  have l1 := hl (rl 1 (by omega))
  have l2 := hl (rl 2 (by omega))
  have l3 := hl (rl 3 (by omega))
  have al' := hl al
  have c9' := hl c9
  have c10' := hl c10
  have dl' := hl dl
  have gl' : ∀ i < 7, ((geo+i : ℕ) : ℤ) ∈ r := fun i hi => hl (gl i hi)
  have n0 := gl' 0 (by omega)
  have n1 := gl' 1 (by omega)
  have n2 := gl' 2 (by omega)
  have n3 := gl' 3 (by omega)
  have n4 := gl' 4 (by omega)
  have n6 := gl' 6 (by omega)
  simp only [Nat.add_zero] at n0
  have hR0 : (0:ℤ) ≤ (h2QReqs x hp : ℤ) := Int.natCast_nonneg _
  have t9 : ((ctx:ℤ)+9).toNat = ctx+9 := by omega
  have t10 : ((ctx:ℤ)+10).toNat = ctx+10 := by omega
  have cR1 : σ.mem (ctx+9) ≤ σ.mem (ctx+10)+lim.word := by omega
  have cR2 : σ.mem (ctx+10) ≤ lim.word+σ.mem (ctx+9) := by omega
  unfold osx6RdBody
  refine IEnds.ngkSetV (ra : ℤ) (by rw [ngk_ldval (A := o.r₀) h1]; exact m1)
    (by ngk_side [h1]) (by ngk_side [h1, l1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (ctx : ℤ) (by rw [ngk_ldval (A := ra) (by simp [Function.update_apply])]; exact a1)
    (by ngk_side []) (by ngk_side [al']) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((h2QReqs x hp : ℕ) : ℤ)
    (by rw [osx6_ldsub (A := ctx) (by simp [Function.update_apply])]; exact cR)
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, t9, t10]
        refine ⟨⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, ⟨⟨by omega, by omega, by omega⟩, by omega, by omega⟩, cR1, cR2⟩)
    (by simp [OracleNativeExpressionReads, Expr.val, Op.eval, Function.update_apply]; exact ⟨c10', c9'⟩)
    (by ngk_side []) ?_
  refine IEnds.ngkSetV (dsc : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, h1])]; exact m2)
    (by ngk_side [h1]) (by ngk_side [h1, l2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV ((h2QSites x hp : ℕ) : ℤ) (by rw [ngk_ldval0 (A := dsc) (by simp [Function.update_apply])]; exact d0)
    (by ngk_side []) (by ngk_side [dl']) (by ngk_side []) ?_
  refine IEnds.ngkSetV (geo : ℤ) (by rw [ngk_ldval (A := o.r₀) (by simp [Function.update_apply, h1])]; exact m3)
    (by ngk_side [h1]) (by ngk_side [h1, l3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.F : ℤ) (by rw [ngk_ldval0 (A := geo) (by simp [Function.update_apply])]; exact g0)
    (by ngk_side []) (by ngk_side [n0]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.T : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g1)
    (by ngk_side []) (by ngk_side [n1]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.L : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g2)
    (by ngk_side []) (by ngk_side [n2]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (o.nmax : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g3)
    (by ngk_side []) (by ngk_side [n3]) (by ngk_side []) ?_
  refine IEnds.ngkSetV (pt : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g4)
    (by ngk_side []) (by ngk_side [n4]) (by ngk_side []) ?_
  refine IEnds.ngkSetLV (ut : ℤ) (by rw [ngk_ldval (A := geo) (by simp [Function.update_apply])]; exact g6)
    (by ngk_side []) (by ngk_side [n6]) (by ngk_side []) ?_
  refine ⟨fun i hi => ?_, rfl, rfl, ?_⟩
  · have h3 : i ≠ 3 := by omega
    have h4 : i ≠ 4 := by omega
    have h5 : i ≠ 5 := by omega
    have h6 : i ≠ 6 := by omega
    have h7 : i ≠ 7 := by omega
    have h8 : i ≠ 8 := by omega
    have h9 : i ≠ 9 := by omega
    have h10 : i ≠ 10 := by omega
    have h11 : i ≠ 11 := by omega
    have h12 : i ≠ 12 := by omega
    have h13 : i ≠ 13 := by omega
    have h14 : i ≠ 14 := by omega
    simp only [Function.update_apply, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, if_false]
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
# H2 / Q3, shells X6: the layout, phase A (`4^S` and the catalog base)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `cat = fr₀ + 16(S+2)·4^S`, `TF`, `(L+1)·2`, the end of the index. -/
def osx6Lay1 : Stmt :=
  .set 16 (v 2 +' (k 16 *' (v 7 +' k 2)) *' v 15) ;; .set 17 (v 10 *' v 9) ;;
  .set 18 ((v 11 +' k 1) *' k 2) ;; .set 19 (v 16 +' v 17 *' v 18)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_pha_run {σ : State} {r : Set ℤ} {pp F T L S fr : ℕ}
    (hS : Std lim) (hpp : P[pp]? = some h2q3opx2PowBody)
    (hd : d < lim.depth) (l2 : σ.loc 2 = fr) (l7 : σ.loc 7 = S) (l9 : σ.loc 9 = F)
    (l10 : σ.loc 10 = T) (l11 : σ.loc 11 = L)
    (hB : ((4^S : ℕ) : ℤ) ≤ lim.word)
    (hSp : S+2 ≤ lim.space) (hcat : fr+16*(S+2)*4^S+T*F*((L+1)*2) ≤ lim.space)
    (hTF : T*F ≤ lim.space) (hL : (L+1)*2 ≤ lim.space) :
    IEnds lim P d (.call pp [k 4, v 7] 15 ;; osx6Lay1) σ r (14*S+300) fun σ' r' =>
      r ⊆ r' ∧ σ'.mem = σ.mem ∧ (∀ i, i < 15 → σ'.loc i = σ.loc i) ∧
      σ'.loc 15 = ((4^S : ℕ) : ℤ) ∧ σ'.loc 16 = ((fr+16*(S+2)*4^S : ℕ) : ℤ) ∧
      σ'.loc 17 = ((T*F : ℕ) : ℤ) ∧ σ'.loc 18 = (((L+1)*2 : ℕ) : ℤ) ∧
      σ'.loc 19 = ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hBs : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hSw : (S : ℤ) ≤ lim.word := hBs S (by omega)
  have h4 : (4 : ℤ) ≤ lim.word := by omega
  have hB1 : 1 ≤ 4 := by norm_num
  have hpow := h2q3opx2_pow_meets (d := d+1) hpp hS 4 S σ.mem r (by simpa using hB) (by omega) (by exact_mod_cast h4) hSw
  have a1 : ESR lim σ r (k 4) (4 : ℕ) := ESR.const (by exact_mod_cast h4)
  have a2 : ESR lim σ r (v 7) (S : ℤ) := ESR.var l7
  obtain ⟨s1, s2, s3⟩ : (∀ e ∈ [k 4, v 7], e.Safe lim σ) ∧ [k 4, v 7].map (·.val σ) = [(4:ℤ), (S:ℤ)] ∧
      ∀ e ∈ [k 4, v 7], OracleNativeExpressionReads σ r e := by
    refine ⟨fun e he => ?_, by simp [Expr.val, l7], fun e he => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl
      exacts [a1.1, a2.1]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl|rfl
      exacts [a1.2.2, a2.2.2]
  refine IEnds.callThen (T' := 14*S+40) (args := [k 4, v 7]) hpow s1 (by simpa using s2) s3 hd (by simp [Expr.cost]; omega) ?_
  rintro ret μ' r' ⟨hret, hμ, hr⟩
  unfold osx6Lay1
  subst hμ
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := hBs
  have c16 : (16:ℤ) ≤ lim.word := by omega
  have c2 : (2:ℤ) ≤ lim.word := by omega
  have c1 : (1:ℤ) ≤ lim.word := by omega
  have h4S : 1 ≤ 4^S := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 16*(S+2) ≤ 16*(S+2)*4^S := Nat.le_mul_of_pos_right _ h4S
  have hP1 : 16*(S+2) ≤ lim.space := by omega
  have hP2 : 16*(S+2)*4^S ≤ lim.space := by omega
  have hP3 : fr+16*(S+2)*4^S ≤ lim.space := by omega
  have hTF1 : T*F ≤ T*F*((L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have e1 : ESR lim ⟨Function.update σ.loc 15 ret, σ.mem⟩ r' (v 2 +' (k 16 *' (v 7 +' k 2)) *' v 15)
      ((fr+16*(S+2)*4^S : ℕ) : ℤ) :=
    ESR.addN (ESR.var (by simp [Function.update_apply, l2])) (ESR.mulN (ESR.mulN (ESR.const (by exact_mod_cast c16))
      (ESR.addN (ESR.var (by simp [Function.update_apply, l7])) (ESR.const (by exact_mod_cast c2)) (hM _ (by omega)))
      (hM _ hP1)) (ESR.var (by simp [Function.update_apply, hret])) (hM _ hP2)) (hM _ hP3)
  refine IEnds.setThen _ e1.1 e1.2.1 e1.2.2 (by simp [Expr.cost]; omega) ?_
  have f1 : ((T*F : ℕ) : ℤ) ≤ lim.word := hM _ hTF
  have f2 : (T:ℤ)*(F:ℤ) ≤ lim.word := by exact_mod_cast f1
  have f3 : (((L+1)*2 : ℕ) : ℤ) ≤ lim.word := hM _ hL
  have f4 : ((L:ℤ)+1)*2 ≤ lim.word := by exact_mod_cast f3
  have f5 : (L:ℤ)+1 ≤ lim.word := by push_cast at f3; omega
  have f6 : ((T*F*((L+1)*2) : ℕ) : ℤ) ≤ lim.word := hM _ (by omega)
  have f7 : (T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) ≤ lim.word := by exact_mod_cast f6
  have f8 : ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ) ≤ lim.word := hM _ hcat
  have f9 : (fr:ℤ)+16*((S:ℤ)+2)*4^S ≤ lim.word := by exact_mod_cast hM _ hP3
  have f10 : (fr:ℤ)+16*((S:ℤ)+2)*4^S+(T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) ≤ lim.word := by exact_mod_cast f8
  have g1 : (0:ℤ) ≤ (T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) := by positivity
  have g2 : (0:ℤ) ≤ (fr:ℤ)+16*((S:ℤ)+2)*4^S+(T:ℤ)*(F:ℤ)*(((L:ℤ)+1)*2) := by positivity
  refine IEnds.ngkSetV ((T*F : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, l10, l9])
    (by ngk_side [l10, l9, f2]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetV (((L+1)*2 : ℕ) : ℤ) (by simp [Expr.val, Op.eval, Function.update_apply, l11])
    (by ngk_side [l11, f4, f5]) (by ngk_side []) (by ngk_side []) ?_
  refine IEnds.ngkSetLV ((fr+16*(S+2)*4^S+T*F*((L+1)*2) : ℕ) : ℤ)
    (by simp [Expr.val, Op.eval, Function.update_apply, l10, l9, l11]) 
    (by simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Expr.val, Op.eval, Function.update_apply, Expr.cost, f7, f9, f10, f2, f4, l10, l9, l11]; exact ⟨by linarith [g1, hc], by linarith [g2, hc]⟩) (by ngk_side []) (by ngk_side []) ?_
  refine ⟨hr, rfl, fun i hi => ?_, ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  all_goals simp [Function.update_apply, hret]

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
# H2 / Q3, shells X6: the counting bridge
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem osx6_cnt_eq (S f : ℕ) (row : ℕ → ℤ) (c : ℕ → ℕ) (h : ∀ i < S, row i = (c i : ℤ)) :
    (h2MUnitSites S row f).length = osx6Cnt c S f := by
  unfold h2MUnitSites osx6Cnt
  rw [← List.countP_eq_length_filter]
  refine List.countP_congr fun i hi => ?_
  have hi' : i < S := List.mem_range.mp hi
  simp [h i hi']

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The partition-row inputs of `cn`, and its counts are the unit sizes. -/
theorem osx6_rows (o : H2Q3OSObj C x hp) {μ μ' : ℕ → ℤ} {live r : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μ live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (hsame : ∀ y < o.r₀, μ' y = μ y) :
    ∃ c : ℕ → ℕ → ℕ, (∀ τ < o.T, ∀ i < h2QSites x hp, μ' (pt+τ*h2QSites x hp+i) = (c τ i : ℤ) ∧
        c τ i < o.F ∧ ((pt+τ*h2QSites x hp+i : ℕ) : ℤ) ∈ r) ∧
      ∀ (τ : Fin o.T) (f : Fin o.F), osx6Cnt (c τ) (h2QSites x hp) f = (o.U τ f).n := by
  classical
  refine ⟨fun τ i => (μ (pt+τ*h2QSites x hp+i)).toNat, fun τ hτ i hi => ?_, fun τ f => ?_⟩
  · obtain ⟨f, hf1⟩ := hf.rowF ⟨τ, hτ⟩ ⟨i, hi⟩
    have hb : pt+τ*h2QSites x hp+i < o.r₀ := by
      have := hf.ptb
      have : τ*h2QSites x hp+h2QSites x hp ≤ o.T*h2QSites x hp := by nlinarith
      omega
    have e1 : μ' (pt+τ*h2QSites x hp+i) = μ (pt+τ*h2QSites x hp+i) := hsame _ hb
    simp only [] at hf1
    refine ⟨by rw [e1, hf1]; simp [hf1], by simp [hf1], ?_⟩
    have hd := hf.ptd (((τ*h2QSites x hp+i : ℕ)) : ℤ) (by positivity) (by
      have : τ*h2QSites x hp+i < o.T*h2QSites x hp := by
        have := h2q3_idx_lt hτ hi; nlinarith
      exact_mod_cast this)
    have := hl hd
    convert this using 2; push_cast; ring
  · rw [← hf.rowN τ f]
    symm
    refine osx6_cnt_eq _ _ _ _ fun i hi => ?_
    obtain ⟨g, hg⟩ := hf.rowF τ ⟨i, hi⟩
    simp only [] at hg
    rw [hg]; simp [hg]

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
# H2 / Q3, shells X6: phase B (zero, count, units)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem osx6_list3 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 : Expr} {z1 z2 z3 : ℤ}
    (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2) (h3 : ESR lim σ r a3 z3) :
    (∀ e ∈ [a1,a2,a3], e.Safe lim σ) ∧ [a1,a2,a3].map (·.val σ) = [z1,z2,z3] ∧
      ∀ e ∈ [a1,a2,a3], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2]

theorem osx6_list7 {lim : Limits} {σ : State} {r : Set ℤ} {a1 a2 a3 a4 a5 a6 a7 : Expr}
    {z1 z2 z3 z4 z5 z6 z7 : ℤ} (h1 : ESR lim σ r a1 z1) (h2 : ESR lim σ r a2 z2)
    (h3 : ESR lim σ r a3 z3) (h4 : ESR lim σ r a4 z4) (h5 : ESR lim σ r a5 z5)
    (h6 : ESR lim σ r a6 z6) (h7 : ESR lim σ r a7 z7) :
    (∀ e ∈ [a1,a2,a3,a4,a5,a6,a7], e.Safe lim σ) ∧
      [a1,a2,a3,a4,a5,a6,a7].map (·.val σ) = [z1,z2,z3,z4,z5,z6,z7] ∧
      ∀ e ∈ [a1,a2,a3,a4,a5,a6,a7], OracleNativeExpressionReads σ r e := by
  refine ⟨fun e he => ?_, by simp [h1.2.1, h2.2.1, h3.2.1, h4.2.1, h5.2.1, h6.2.1, h7.2.1], fun e he => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [h1.2.2, h2.2.2, h3.2.2, h4.2.2, h5.2.2, h6.2.2, h7.2.2]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: phase B, the three calls
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem osx6_phb_run {c4 : ℕ} {A : H2Q3OSAddr} (hscat : H2Q3OSCatSpec c4 A P)
    (o : H2Q3OSObj C x hp) {σ : State} {r live : Set ℤ} {ra ctx dsc geo pt ut pz pcn pcr pu : ℕ}
    (hz : P[pz]? = some osx6ZBody) (hcr : P[pcr]? = some osx6CrBody)
    (hcn : P[pcn]? = some (osx6CnBody pcr)) (hu : P[pu]? = some (osx6UBody A.scat))
    (hS : Std lim) (hf : OSX6Facts o σ.mem live ra ctx dsc geo pt ut) (hl : live ⊆ r)
    (hd : d+8 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (hunit : ∀ τ f, (o.U τ f).L = o.L)
    (nS : ∀ τ f, (o.U τ f).n ≤ h2QSites x hp) (hT0 : 0 < o.T) (hF0 : 0 < o.F)
    (l2 : σ.loc 2 = o.fr₀) (l7 : σ.loc 7 = h2QSites x hp) (l9 : σ.loc 9 = o.F)
    (l10 : σ.loc 10 = o.T) (l11 : σ.loc 11 = o.L) (l13 : σ.loc 13 = pt) (l14 : σ.loc 14 = ut)
    (l16 : σ.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ))
    (l17 : σ.loc 17 = ((o.T*o.F : ℕ) : ℤ)) (l18 : σ.loc 18 = (((o.L+1)*2 : ℕ) : ℤ))
    (l19 : σ.loc 19 = ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ)) :
    IEnds lim P d (.call pz [v 16, v 18, v 17] 21 ;; .call pcn [v 16, v 13, v 10, v 7, v 9, v 18] 21 ;;
        .call pu [v 16, v 18, v 11, v 14, v 2, v 17, v 19] 20) σ r
      (54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)
      fun σ' r' => (∀ i, i < 20 → σ'.loc i = σ.loc i) ∧
        ∃ e : ℕ, σ'.loc 20 = e ∧ OSX6Inv o σ.mem σ'.mem live r' (o.fr₀+h2Q3OSWs (h2QSites x hp)) e
          (o.T*o.F) := by
  have hw0 := hS.space_le
  have hc := hS.const_le
  have hB : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  obtain ⟨cat, hcat⟩ : ∃ cat, cat = o.fr₀+h2Q3OSWs (h2QSites x hp) := ⟨_, rfl⟩
  have hcsp := osx6_u_sp o hspc
  have hr4 := hf.rfr
  have hutb := hf.utb
  have hL1 : 1 ≤ (o.L+1)*2 := by omega
  have hTF1 : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have hcsp1 : cat+o.T*o.F*((o.L+1)*2)+1 ≤ lim.space := by
    have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
    unfold h2Q3OSCells at hspc
    omega
  have hcsp0 : cat+o.T*o.F*((o.L+1)*2) ≤ lim.space := by omega
  have hrfr : o.fr₀ ≤ cat := by omega
  have hTFs : o.T*o.F ≤ lim.space := by omega
  rw [← hcat] at l16 l19
  have hBn : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := hB
  -- the zero call
  obtain ⟨z1, z2, z3⟩ := osx6_list3 (lim := lim) (σ := σ) (r := r) (ESR.var l16) (ESR.var l18) (ESR.var l17)
  refine IEnds.callThen (T' := 16*(o.T*o.F)+10) (args := [v 16, v 18, v 17])
    (osx6_z_meets (d := d+1) hz hS cat ((o.L+1)*2) (o.T*o.F) σ.mem r hcsp1 hTFs) z1 z2 z3 (by omega)
    (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨zo, zz, zr, zl⟩
  have hsame1 : ∀ y < o.r₀, μ1 y = σ.mem y := fun y hy => zo y (fun j hj => by omega)
  have hl1 : live ⊆ r1 := hl.trans zr
  obtain ⟨c, hc1, hc2⟩ := osx6_rows o hf hl1 hsame1
  have hz1 : ∀ τ < o.T, ∀ k < o.F, μ1 (cat+(τ*o.F+k)*((o.L+1)*2)) = 0 :=
    fun τ hτ k hk => zz _ (h2q3_idx_lt hτ hk)
  have hlv1 : ∀ τ < o.T, ∀ k < o.F, ((cat+(τ*o.F+k)*((o.L+1)*2) : ℕ) : ℤ) ∈ r1 :=
    fun τ hτ k hk => zl _ (h2q3_idx_lt hτ hk)
  -- the count call
  have hptb := hf.ptb
  have hSp : h2QSites x hp+1 ≤ lim.space := by
    have h4S : 1 ≤ 4^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
    have hm1 : 16*(h2QSites x hp+2) ≤ h2Q3OSWs (h2QSites x hp) := by
      unfold h2Q3OSWs; exact Nat.le_mul_of_pos_right _ h4S
    omega
  have hTs : o.T ≤ lim.space := by
    have : o.T ≤ o.T*o.F := Nat.le_mul_of_pos_right _ hF0
    omega
  have hcn' := osx6_cn_meets (d := d+1) hcn hcr hS (by omega) cat pt o.T (h2QSites x hp) o.F ((o.L+1)*2) c
    μ1 r1 hL1 hcsp0 (by omega) hSp hTs hc1 hz1 hlv1
  have V1 : ∀ (i : ℕ) (z : ℤ), (Function.update σ.loc 21 ret1) i = z →
      ESR lim ⟨Function.update σ.loc 21 ret1, μ1⟩ r1 (v i) z := fun i z h => ESR.var h
  obtain ⟨n1, n2, n3⟩ := osx6_list6 (V1 16 (cat : ℤ) (by simp [Function.update_apply, l16]))
    (V1 13 (pt : ℤ) (by simp [Function.update_apply, l13])) (V1 10 (o.T : ℤ) (by simp [Function.update_apply, l10]))
    (V1 7 (h2QSites x hp : ℤ) (by simp [Function.update_apply, l7])) (V1 9 (o.F : ℤ) (by simp [Function.update_apply, l9]))
    (V1 18 (((o.L+1)*2 : ℕ) : ℤ) (by simp [Function.update_apply, l18]))
  refine IEnds.callThen (T' := o.T*(40*h2QSites x hp+30)+10) (args := [v 16, v 13, v 10, v 7, v 9, v 18])
    hcn' n1 n2 n3 (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨co, cc, cr⟩
  have hbel : ∀ y < o.fr₀, μ2 y = σ.mem y := fun y hy =>
    (co y (fun τ hτ k hk => Nat.ne_of_lt (by omega))).trans
      (zo y (fun j hj => Nat.ne_of_lt (by omega)))
  have hcnt : ∀ (τ : Fin o.T) (f : Fin o.F), μ2 (cat+(τ.val*o.F+f.val)*((o.L+1)*2)) = (((o.U τ f).n : ℕ) : ℤ) := by
    intro τ f
    rw [cc τ.val τ.isLt f.val f.isLt, hc2 τ f]
  have hcl : ∀ (τ : Fin o.T) (f : Fin o.F), ((cat+(τ.val*o.F+f.val)*((o.L+1)*2) : ℕ) : ℤ) ∈ r2 :=
    fun τ f => cr (hlv1 τ.val τ.isLt f.val f.isLt)
  have hcatd := hcat
  subst hcat
  have hpu := osx6_u_meets (d := d+1) hscat hu o hf (hl1.trans cr) hS (by omega) hw hspc nS hunit hbel hcnt hcl
  have V2 : ∀ (i : ℕ) (z : ℤ), (Function.update (Function.update σ.loc 21 ret1) 21 ret2) i = z →
      ESR lim ⟨Function.update (Function.update σ.loc 21 ret1) 21 ret2, μ2⟩ r2 (v i) z := fun i z h => ESR.var h
  obtain ⟨u1, u2, u3⟩ := osx6_list7 (V2 16 (((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ)) : ℤ) (by simp [Function.update_apply, l16]))
    (V2 18 (((o.L+1)*2 : ℕ) : ℤ) (by simp [Function.update_apply, l18])) (V2 11 (o.L : ℤ) (by simp [Function.update_apply, l11]))
    (V2 14 (ut : ℤ) (by simp [Function.update_apply, l14])) (V2 2 (o.fr₀ : ℤ) (by simp [Function.update_apply, l2]))
    (V2 17 ((o.T*o.F : ℕ) : ℤ) (by simp [Function.update_apply, l17])) (V2 19 ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ) (by simp [Function.update_apply, l19]))
  refine IEnds.call (args := [v 16, v 18, v 11, v 14, v 2, v 17, v 19]) hpu u1 u2 u3 (by omega)
    (by simp [Expr.cost]; omega) ?_
  rintro ret3 μ3 r3 ⟨e, hret, hI⟩
  refine ⟨fun i hi => ?_, e, by simp [hret], ?_⟩
  · simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · exact ⟨hI.below, hI.cnt, hI.done, hI.elo, hI.ehi, (hl1.trans cr).trans hI.live⟩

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
# H2 / Q3, shells X6: the second layout step and the space bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- `sh = e`, `pre`, `ws`, the record address. -/
def osx6Lay2 : Stmt :=
  .set 22 (v 20) ;; .set 23 (v 22 +' v 5 *' v 9 *' v 12) ;;
  .set 24 (v 23 +' v 5 *' v 9 *' (v 11 +' k 1)) ;; .set 25 (v 24 +' k 4 *' (v 7 +' v 11 +' k 2))

section

variable {C : MixCert} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}

/-- The end of the record stays within the stage cells. -/
theorem osx6_rec_bound (o : H2Q3OSObj C x hp) {e : ℕ}
    (he : e ≤ o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2)+osx6Pre o (o.T*o.F)) :
    e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1)+h2Q3OSReqWs o+5 ≤
      o.fr₀+h2Q3OSCells o := by
  rw [osx6Pre_total] at he
  unfold h2Q3OSCells
  have h4 : o.T*o.F*((o.L+1)*2) = o.T*o.F*(o.L+1)*2 := by ring
  have h5 : h2QReqs x hp*o.F*(o.nmax+o.L+1) = h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1) := by ring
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
# H2 / Q3, shells X6: running the second layout step
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_setE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (h : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h2 : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z h.1 h.2.1 h.2.2 hT h2

theorem osx6_setEL {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr}
    {Q : State → Set ℤ → Prop} {z : ℤ} (h : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h2 : Q { σ with loc := Function.update σ.loc x z } r) :
    IEnds lim P d (.set x e) σ r T Q :=
  IEnds.ngkSetLV z h.2.1 h.1 h.2.2 hT h2

theorem osx6_lay2_run {σ : State} {r : Set ℤ} {R F L nmax S e : ℕ} (hS : Std lim)
    (l5 : σ.loc 5 = R) (l7 : σ.loc 7 = S) (l9 : σ.loc 9 = F) (l11 : σ.loc 11 = L)
    (l12 : σ.loc 12 = nmax) (l20 : σ.loc 20 = e)
    (hsp : e+R*F*nmax+R*F*(L+1)+4*(S+L+2) ≤ lim.space) :
    IEnds lim P d osx6Lay2 σ r 100 fun σ' r' =>
      (∀ i, i ≠ 22 → i ≠ 23 → i ≠ 24 → i ≠ 25 → σ'.loc i = σ.loc i) ∧ σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 22 = (e : ℤ) ∧ σ'.loc 23 = ((e+R*F*nmax : ℕ) : ℤ) ∧
      σ'.loc 24 = ((e+R*F*nmax+R*F*(L+1) : ℕ) : ℤ) ∧
      σ'.loc 25 = ((e+R*F*nmax+R*F*(L+1)+4*(S+L+2) : ℕ) : ℤ) := by
  have hw := hS.space_le
  have hc := hS.const_le
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw
  have hRF : R*F ≤ R*F*(L+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hRFn : R*F*nmax ≤ lim.space := by omega
  have hRFL : R*F*(L+1) ≤ lim.space := by omega
  have hRFs : R*F ≤ lim.space := by omega
  have c1 : (1:ℤ) ≤ lim.word := by omega
  have c2 : (2:ℤ) ≤ lim.word := by omega
  have c4 : (4:ℤ) ≤ lim.word := by omega
  unfold osx6Lay2
  refine osx6_setE (z := (e : ℤ)) (ESR.var l20) (by simp [Expr.cost]) ?_
  refine osx6_setE (z := ((e+R*F*nmax : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.mulN (ESR.var (by simp [Function.update_apply, l5])) (ESR.var (by simp [Function.update_apply, l9])) (hM _ hRFs))
      (ESR.var (by simp [Function.update_apply, l12])) (hM _ hRFn)) (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine osx6_setE (z := ((e+R*F*nmax+R*F*(L+1) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.mulN (ESR.var (by simp [Function.update_apply, l5])) (ESR.var (by simp [Function.update_apply, l9])) (hM _ hRFs))
      (ESR.addN (ESR.var (by simp [Function.update_apply, l11])) (ESR.const c1) (hM _ (by omega))) (hM _ hRFL))
    (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine osx6_setEL (z := ((e+R*F*nmax+R*F*(L+1)+4*(S+L+2) : ℕ) : ℤ)) (ESR.addN (ESR.var (by simp [Function.update_apply]))
    (ESR.mulN (ESR.const c4) (ESR.addN (ESR.addN (ESR.var (by simp [Function.update_apply, l7])) (ESR.var (by simp [Function.update_apply, l11])) (hM _ (by omega)))
      (ESR.const c2) (hM _ (by omega))) (hM _ (by omega))) (hM _ (by omega))) (by simp [Expr.cost]) ?_
  refine ⟨fun i h22 h23 h24 h25 => ?_, rfl, rfl, ?_⟩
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
# H2 / Q3, shells X6: phase C (requests, record, the stage predicate)
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_dense5 {r : Set ℤ} {rc : ℕ} (h : ∀ i < 5, ((rc+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (rc : ℤ) 5 := by
  intro i hi0 hi
  have := h i.toNat (by omega)
  have e : ((rc+i.toNat : ℕ) : ℤ) = (rc : ℤ)+i := by push_cast; omega
  rwa [e] at this

/-- The tail of the driver: the stage predicate on the final memory. -/
def OSX6Tail (C : MixCert) (Q : H2MDictReq) (ps : PlanStage) (lim : Limits) {x : OracleInst}
    [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n) (source : ℕ → ℤ) (plan : Plan x hp) (b : ℕ)
    (hb : b < plan.shiftsL.length*plan.shiftsR.length) (o : H2Q3OSObj C x hp) (μin : ℕ → ℤ)
    (σ' : State) (r' : Set ℤ) : Prop :=
  ∃ rec : ℕ, σ'.loc 0 = rec ∧ o.fr₀ ≤ rec ∧ rec+5 ≤ o.fr₀+h2Q3OSCells o ∧
    σ'.mem rec = ((rec+5 : ℕ) : ℤ) ∧ ((rec : ℕ) : ℤ) ∈ r' ∧ (∀ z < o.fr₀, σ'.mem z = μin z) ∧
    H2Q3OCat C Q ps lim x hp hn source plan b hb σ'.mem r' rec (rec+5)

theorem osx6_tail_of {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} (o : H2Q3OSObj C x hp)
    {μin μ μ2 μ3 : ℕ → ℤ} {live r r2 r3 : Set ℤ} {cat e pre ws rec : ℕ}
    (hRec : o.Rec Q ps lim hn source plan b hb μin live)
    (hI : OSX6Inv o μin μ live r cat e (o.T*o.F)) (hcat : cat = o.fr₀+h2Q3OSWs (h2QSites x hp))
    (hpre : pre = e+h2QReqs x hp*o.F*o.nmax) (hws : ws = pre+h2QReqs x hp*o.F*(o.L+1))
    (hrec : rec = ws+h2Q3OSReqWs o) (hrb : rec+5 ≤ o.fr₀+h2Q3OSCells o)
    (h2s : ∀ y < e, μ2 y = μ y) (h2r : r ⊆ r2) (h2d : OSX6RDone o μ2 r2 e pre (h2QReqs x hp))
    (h3s : ∀ y, (y < rec ∨ rec+5 ≤ y) → μ3 y = μ2 y)
    (h3g : Seg μ3 rec [((rec+5 : ℕ) : ℤ),(o.r₀ : ℤ),(cat : ℤ),(e : ℤ),(pre : ℤ)])
    (h3r : r2 ⊆ r3) (h3l : ∀ i < 5, ((rec+i : ℕ) : ℤ) ∈ r3) :
    o.fr₀ ≤ rec ∧ μ3 rec = ((rec+5 : ℕ) : ℤ) ∧ ((rec : ℕ) : ℤ) ∈ r3 ∧ (∀ z < o.fr₀, μ3 z = μin z) ∧
      H2Q3OCat C Q ps lim x hp hn source plan b hb μ3 r3 rec (rec+5) := by
  have hehi := hI.ehi
  rw [osx6Pre_total] at hehi
  have hbd := osx6_rec_bound o (e := e) (by rw [osx6Pre_total]; rw [hcat] at hehi; exact hehi)
  have hW : 0 ≤ h2Q3OSWs (h2QSites x hp) := Nat.zero_le _
  have he1 := hI.elo
  have hfr : o.fr₀ ≤ e := by omega
  have hrec1 : e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1) ≤ rec := by omega
  have hrec0 : e ≤ rec := by omega
  have hrN : ∀ z < rec, μ3 z = μ2 z := fun z hz => h3s z (Or.inl hz)
  have hbl : ∀ z < o.fr₀, μ3 z = μin z := fun z hz => by
    rw [hrN z (by omega), h2s z (by omega)]; exact hI.below z hz
  have hrl : live ⊆ r3 := hI.live.trans (h2r.trans h3r)
  refine ⟨by omega, ?_, ?_, hbl, ?_⟩
  · have := h3g.get (i := 0) (by simp)
    simpa using this
  · have := h3l 0 (by omega)
    simpa using this
  refine ⟨o.r₀, o.fr₀, cat, e, pre, o.L, o.nmax, o.D, o.hc, o.F, o.T, o.G, h3g, osx6_dense5 h3l, le_rfl, ?_⟩
  refine ⟨by omega, h2q3s7c_dicted_frame hRec.1 hbl hrl, hRec.2, ?_, ?_⟩
  · have hc0 := osx6_catAt o hI
    exact h2q3s7c_catAt_frame hc0 (fun z hz => by rw [hrN z (by omega), h2s z hz]) (hI.live |> fun _ => (subset_trans (subset_rfl) (h2r.trans h3r))) hrec0
  · have hs0 := osx6_shellAt o (μ := μ2) (r := r2) (sh := e) (pre := pre) (fr := rec) hRec.2 (by omega) (by omega) h2d
    exact h2q3s7c_shellAt_frame hRec.2 hs0 (fun z hz => hrN z hz) h3r le_rfl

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
# H2 / Q3, shells X6: phase C, the run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 4000000 in
theorem osx6_phc_run {c5 : ℕ} {A : H2Q3OSAddr} (hsreq : H2Q3OSReqSpec C Q ps c5 A P)
    {pr : ℕ} (hpr : P[pr]? = some (osx6RBody A.sreq)) {hn : 0 < x.n} {source : ℕ → ℤ}
    {plan : Plan x hp} {b : ℕ} {hb : b < plan.shiftsL.length*plan.shiftsR.length}
    (o : H2Q3OSObj C x hp) {μin : ℕ → ℤ} {σ : State} {live r : Set ℤ} {e : ℕ}
    (hS : Std lim) (hd : d+8 ≤ lim.depth) (hw : ((h2Q3OSWord x hp : ℕ) : ℤ) ≤ lim.word)
    (hspc : o.fr₀+h2Q3OSCells o ≤ lim.space) (hF0 : 0 < o.F)
    (hRec : o.Rec Q ps lim hn source plan b hb μin live)
    (hI : OSX6Inv o μin σ.mem live r (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F))
    (l1 : σ.loc 1 = o.r₀) (l5 : σ.loc 5 = (h2QReqs x hp : ℕ)) (l7 : σ.loc 7 = (h2QSites x hp : ℕ))
    (l9 : σ.loc 9 = o.F) (l11 : σ.loc 11 = o.L) (l12 : σ.loc 12 = o.nmax)
    (l16 : σ.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ)) (l20 : σ.loc 20 = e) :
    IEnds lim P d (osx6Lay2 ;; .call pr [v 1, v 16, v 22, v 23, v 24, v 5] 21 ;; osx6FinBody) σ r
      (c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+500)
      fun σ' r' => OSX6Tail C Q ps lim hn source plan b hb o μin σ' r' := by
  have hw0 := hS.space_le
  have hbd := osx6_rec_bound o (e := e) hI.ehi
  have hbd' : e+h2QReqs x hp*o.F*o.nmax+h2QReqs x hp*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2) ≤ lim.space := by
    unfold h2Q3OSReqWs at hbd; omega
  refine IEnds.seq 100 (osx6_lay2_run (d := d) hS l5 l7 l9 l11 l12 l20 hbd') ?_ (by omega)
  rintro σ1 r1 ⟨hk, hm, hr, m22, m23, m24, m25⟩
  subst hr
  have hbd2 := hbd
  have hpre : e+(h2QReqs x hp)*o.F*o.nmax ≤ lim.space := by omega
  have hRs : (h2QReqs x hp) ≤ lim.space := by
    have : (h2QReqs x hp) ≤ (h2QReqs x hp)*o.F*(o.L+1) := by
      calc (h2QReqs x hp) = (h2QReqs x hp)*1*1 := by ring
        _ ≤ (h2QReqs x hp)*o.F*(o.L+1) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hF0) (by omega)
    omega
  have hRec1 : o.Rec Q ps lim hn source plan b hb σ.mem live := osx6_rec_frame o hRec hI.below subset_rfl
  have hCat := osx6_catAt o hI
  have hM : ∀ m : ℕ, m ≤ lim.space → (m : ℤ) ≤ lim.word := fun m hm => le_trans (by exact_mod_cast hm) hw0
  have hfr0 : o.fr₀ ≤ o.fr₀+h2Q3OSWs (h2QSites x hp) := Nat.le_add_right _ _
  have hreq := osx6_r_meets (d := d+1) hsreq hpr o hn source plan b hb (μ := σ.mem) (live := live)
    (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (e+(h2QReqs x hp)*o.F*o.nmax) (e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)) e hRec1 hI.live hCat
    hfr0 le_rfl le_rfl le_rfl (by unfold h2Q3OSReqWs; omega) hS (by omega) hw (hRs)
  rw [← hm] at hreq
  have hrb := hbd2
  have V1 : ∀ (i : ℕ) (z : ℤ), σ1.loc i = z → ESR lim σ1 r1 (v i) z := fun i z h => ESR.var h
  obtain ⟨a1, a2, a3⟩ := osx6_list6 (V1 1 (o.r₀ : ℤ) (by rw [hk 1 (by omega) (by omega) (by omega) (by omega), l1]))
    (V1 16 (((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ)) : ℤ) (by rw [hk 16 (by omega) (by omega) (by omega) (by omega), l16]))
    (V1 22 (e : ℤ) m22) (V1 23 _ m23) (V1 24 _ m24)
    (V1 5 ((h2QReqs x hp) : ℤ) (by rw [hk 5 (by omega) (by omega) (by omega) (by omega), l5]))
  refine IEnds.callThen (T' := c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+(h2QReqs x hp)*((o.F+1)*(o.nmax+o.L+2)))+38*(h2QReqs x hp)+10)
    (args := [v 1, v 16, v 22, v 23, v 24, v 5]) hreq a1 a2 a3 (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret μ2 r2 ⟨h2s, h2r, h2d⟩
  have hfin := osx6_fin_run (σ := ⟨Function.update σ1.loc 21 ret, μ2⟩) (r := r2) (rc := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2))
    (r0 := o.r₀) (cat := o.fr₀+h2Q3OSWs (h2QSites x hp)) (sh := e) (pre := e+(h2QReqs x hp)*o.F*o.nmax) (lim := lim) (P := P) (d := d) hS
    (by simp [Function.update_apply, m25]) (by simp [Function.update_apply, hk 1 (by omega) (by omega) (by omega) (by omega), l1])
    (by simp [Function.update_apply, hk 16 (by omega) (by omega) (by omega) (by omega), l16])
    (by simp [Function.update_apply, m22]) (by simp [Function.update_apply, m23]) (by unfold h2Q3OSReqWs at hbd; omega)
  refine IEnds.mono hfin (by simp [Expr.cost]; omega) ?_
  rintro σ3 r3 ⟨f0, f1, f2, f3, f4⟩
  have ht := osx6_tail_of (Q := Q) (ps := ps) (hn := hn) (source := source) (plan := plan) (b := b) (hb := hb) o
    (μin := μin) (μ := σ.mem) (μ2 := μ2) (μ3 := σ3.mem) (live := live) (r2 := r2) (r3 := r3)
    (cat := o.fr₀+h2Q3OSWs (h2QSites x hp)) (e := e) (pre := e+(h2QReqs x hp)*o.F*o.nmax)
    (ws := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)) (rec := e+(h2QReqs x hp)*o.F*o.nmax+(h2QReqs x hp)*o.F*(o.L+1)+4*(h2QSites x hp+o.L+2))
    hRec hI rfl rfl rfl (by unfold h2Q3OSReqWs; rfl) (by unfold h2Q3OSReqWs at hbd; omega) (by rw [← hm]; exact h2s) h2r h2d f1 f2 f3 f4
  obtain ⟨t1, t2, t3, t4, t5⟩ := ht
  exact ⟨_, f0, by omega, by unfold h2Q3OSReqWs at hbd; omega, t2, t3, t4, t5⟩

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
# H2 / Q3, shells X6: the time bound
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem osx6_cnt_sum (c : ℕ → ℕ) (F : ℕ) (S : ℕ) (h : ∀ i < S, c i < F) :
    ∑ k ∈ Finset.range F, osx6Cnt c S k = S := by
  induction S with
  | zero => simp [osx6Cnt]
  | succ j ih =>
    have := ih (fun i hi => h i (by omega))
    simp only [osx6Cnt_succ, Finset.sum_add_distrib]
    rw [this]
    have hj := h j (by omega)
    rw [Finset.sum_ite_eq]
    simp [Finset.mem_range, hj]

theorem osx6_time (c4 c5 T F S L nmax R W1 W2 : ℕ) (hT : 0 < T) (hF : 0 < F)
    (hTS : T*S ≤ W1) :
    300+(14*S+300)+(54*(T*F)+T*(40*S+30)+c4*W1+300)+
      (c5*(W2+R*((F+1)*(nmax+L+2)))+38*R+500) ≤
    (c4+c5+2000)*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1) := by
  have h1 : S ≤ T*S := Nat.le_mul_of_pos_left _ hT
  have h2 : T*F ≤ T*F*(L+2) := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : R ≤ R*(F+1)*(nmax+L+2) := by
    calc R = R*1*1 := by ring
      _ ≤ R*(F+1)*(nmax+L+2) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  have h4 : R*((F+1)*(nmax+L+2)) = R*(F+1)*(nmax+L+2) := by ring
  have h5 : T*(40*S+30) = 40*(T*S)+30*T := by ring
  have h6 : T ≤ T*F := Nat.le_mul_of_pos_right _ hF
  rw [h4, h5]
  nlinarith [Nat.zero_le (c4*W1), Nat.zero_le (c5*(W2+R*(F+1)*(nmax+L+2))), Nat.zero_le (c4*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1)),
    Nat.zero_le (c5*(W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1)), Nat.mul_le_mul_left c4 (show W1 ≤ W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1 by omega),
    Nat.mul_le_mul_left c5 (show W2+R*(F+1)*(nmax+L+2) ≤ W1+W2+T*F*(L+2)+R*(F+1)*(nmax+L+2)+1+1 by omega)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, shells X6: the unit sizes sum to the sites of every partition
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

theorem osx6_n_le_catW (n L : ℕ) : n ≤ h2Q3OSCatW n L := by
  unfold h2Q3OSCatW
  have h1 : n < 16^n := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by norm_num) n)
  have h2 : 1 ≤ (L+2)^2*(n+2)^(L+2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc n ≤ 16^n := h1.le
    _ ≤ (L+2)^2*(n+2)^(L+2)*16^n := Nat.le_mul_of_pos_left _ h2

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length}

theorem osx6_TS (o : H2Q3OSObj C x hp) {μ : ℕ → ℤ} {live : Set ℤ} {ra ctx dsc geo pt ut : ℕ}
    (hf : OSX6Facts o μ live ra ctx dsc geo pt ut) :
    o.T*h2QSites x hp ≤ ∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L := by
  obtain ⟨c, hc1, hc2⟩ := osx6_rows o hf (subset_refl live) (μ' := μ) (fun _ _ => rfl)
  have : ∀ τ : Fin o.T, h2QSites x hp ≤ ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L := by
    intro τ
    have hs := osx6_cnt_sum (c τ) o.F (h2QSites x hp) (fun i hi => (hc1 τ τ.isLt i hi).2.1)
    rw [← hs, ← Fin.sum_univ_eq_sum_range (fun k => osx6Cnt (c τ) (h2QSites x hp) k) o.F]
    exact Finset.sum_le_sum fun f _ => by rw [hc2 τ f]; exact osx6_n_le_catW _ _
  calc o.T*h2QSites x hp = ∑ τ : Fin o.T, h2QSites x hp := by simp
    _ ≤ _ := Finset.sum_le_sum fun τ _ => this τ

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
# H2 / Q3, shells X6: the driver body and its run
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

/-- The driver. Procedures at `A.driver+j`: `1` pow, `2` zero, `3` count step, `4` count,
`5` units, `6` requests. -/
def osx6DriverBody (A : H2Q3OSAddr) : Stmt :=
  osx6RdBody ;;
  (.call (A.driver+1) [k 4, v 7] 15 ;; osx6Lay1) ;;
  (.call (A.driver+2) [v 16, v 18, v 17] 21 ;;
    .call (A.driver+4) [v 16, v 13, v 10, v 7, v 9, v 18] 21 ;;
    .call (A.driver+5) [v 16, v 18, v 11, v 14, v 2, v 17, v 19] 20) ;;
  (osx6Lay2 ;; .call (A.driver+6) [v 1, v 16, v 22, v 23, v 24, v 5] 21 ;; osx6FinBody)

/-- The library of the part. -/
def osx6Lib (A : H2Q3OSAddr) : Program :=
  [osx6DriverBody A, h2q3opx2PowBody, osx6ZBody, osx6CrBody, osx6CnBody (A.driver+3),
    osx6UBody A.scat, osx6RBody A.sreq]

theorem osx6Lib_length (A : H2Q3OSAddr) : (osx6Lib A).length = 7 := rfl

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {x : OracleInst} [NeZero x.p]
  {hp : 0 < x.p} {lim : Limits} {P : Program} {d : ℕ}

theorem osx6_hunit {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
    {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem : ℕ → ℤ} {live : Set ℤ}
    (o : H2Q3OSObj C x hp) (hRec : o.Rec Q ps lim hn source plan b hb mem live) :
    ∀ τ f, (o.U τ f).L = o.L := fun τ f =>
  ((o.G.fam τ).hL f).trans (hRec.2 τ).1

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
# H2 / Q3, shells X6: the driver spec
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix H2QS

noncomputable section

section

variable {C : MixCert} {Q : H2MDictReq} {ps : PlanStage} {c4 c5 : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem osx6_driver_spec (A : H2Q3OSAddr) (P : Program) (h4 : H2Q3OSCatSpec c4 A P)
    (h5 : H2Q3OSReqSpec C Q ps c5 A P)
    (hP : ∀ i < 7, P[A.driver+i]? = (osx6Lib A)[i]?) :
    H2Q3OSDriverSpec C Q ps (c4+c5+2000) A P := by
  intro lim d x _ hp hn source plan b hb mem live o hRec hS hd hspc hw
  refine ⟨osx6DriverBody A, by simpa [osx6Lib] using hP 0 (by omega), ?_⟩
  have hpw : P[A.driver+1]? = some h2q3opx2PowBody := by simpa [osx6Lib] using hP 1 (by omega)
  have hpz : P[A.driver+2]? = some osx6ZBody := by simpa [osx6Lib] using hP 2 (by omega)
  have hpc : P[A.driver+3]? = some osx6CrBody := by simpa [osx6Lib] using hP 3 (by omega)
  have hpn : P[A.driver+4]? = some (osx6CnBody (A.driver+3)) := by simpa [osx6Lib] using hP 4 (by omega)
  have hpu : P[A.driver+5]? = some (osx6UBody A.scat) := by simpa [osx6Lib] using hP 5 (by omega)
  have hpr : P[A.driver+6]? = some (osx6RBody A.sreq) := by simpa [osx6Lib] using hP 6 (by omega)
  obtain ⟨ra, ctx, dsc, geo, pt, ut, hf⟩ := osx6_facts o hRec
  obtain ⟨hF0, hFS, hT0, -, -, -, nS⟩ := h2q3osx_atoms o hRec
  have hunit := osx6_hunit o hRec
  have hw0 := hS.space_le
  have hcells : 16 ≤ h2Q3OSCells o := by unfold h2Q3OSCells; omega
  have hTS := osx6_TS o hf
  have htime := osx6_time c4 c5 o.T o.F (h2QSites x hp) o.L o.nmax (h2QReqs x hp)
    (∑ τ : Fin o.T, ∑ f : Fin o.F, h2Q3OSCatW (o.U τ f).n (o.U τ f).L)
    (∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z) hT0 hF0 hTS
  have hRw : ((h2QReqs x hp : ℕ) : ℤ) ≤ lim.word := by
    have h1 : h2QReqs x hp ≤ h2QReqs x hp*o.F*(o.L+1) := by
      calc h2QReqs x hp = h2QReqs x hp*1*1 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hF0) (by omega)
    have h2 : h2QReqs x hp*o.F*(o.L+1) ≤ h2QReqs x hp*o.F*(o.nmax+o.L+1) :=
      Nat.mul_le_mul_left _ (by omega)
    unfold h2Q3OSCells at hspc
    exact le_trans (by exact_mod_cast (by omega : h2QReqs x hp ≤ lim.space)) hw0
  have hsp0 := osx6_u_sp o hspc
  have hWs : h2Q3OSWs (h2QSites x hp) = 16*(h2QSites x hp+2)*4^(h2QSites x hp) := rfl
  have hB4 : (((4^(h2QSites x hp) : ℕ)) : ℤ) ≤ lim.word := by
    refine le_trans ?_ hw
    unfold h2Q3OSWord
    have : 4^(h2QSites x hp) ≤ 16^(h2QSites x hp) := Nat.pow_le_pow_left (by norm_num) _
    exact_mod_cast le_trans this (Nat.le_add_right _ _)
  have h4S : 1 ≤ 4^(h2QSites x hp) := Nat.one_le_pow _ _ (by norm_num)
  have hm1 : 16*(h2QSites x hp+2) ≤ h2Q3OSWs (h2QSites x hp) := by
    rw [hWs]; exact Nat.le_mul_of_pos_right _ h4S
  have hTF1 : o.T*o.F ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_right _ (by omega)
  have hcatS : o.fr₀+16*(h2QSites x hp+2)*4^(h2QSites x hp)+o.T*o.F*((o.L+1)*2) ≤ lim.space := by
    have := hsp0; rw [hWs] at this; exact this
  have hSp : h2QSites x hp+2 ≤ lim.space := by omega
  have hTFp : 0 < o.T*o.F := Nat.mul_pos hT0 hF0
  have hL1s : (o.L+1)*2 ≤ o.T*o.F*((o.L+1)*2) := Nat.le_mul_of_pos_left _ hTFp
  have hTFs : o.T*o.F ≤ lim.space := by omega
  have hL1sp : (o.L+1)*2 ≤ lim.space := by omega
  have key : IEnds lim P d (osx6DriverBody A) ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩ live
      (300+(14*h2QSites x hp+300)+(54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)+(c5*(∑ z : Fin (h2QReqs x hp), h2Q3OSReqWz o z+
        h2QReqs x hp*((o.F+1)*(o.nmax+o.L+2)))+38*h2QReqs x hp+500))
      (fun σ' r' => OSX6Tail C Q ps lim hn source plan b hb o mem σ' r') := by
    unfold osx6DriverBody
    refine IEnds.seq 300 (osx6_rd_run (d := d) o (σ := ⟨frame [(b : ℤ),(o.r₀ : ℤ),(o.fr₀ : ℤ)], mem⟩)
      (r := live) hS hf subset_rfl (by simp [frame]) (by omega) hRw) ?_ (by omega)
    rintro σ1 r1 ⟨k1, m1, rr1, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14⟩
    have l2 : σ1.loc 2 = o.fr₀ := by rw [k1 2 (by omega)]; simp [frame]
    have l1 : σ1.loc 1 = o.r₀ := by rw [k1 1 (by omega)]; simp [frame]
    refine IEnds.seq (14*h2QSites x hp+300) (osx6_pha_run (d := d) (pp := A.driver+1) hS hpw (by omega) l2 v7 v9 v10 v11
      hB4 hSp hcatS hTFs hL1sp) ?_ (by omega)
    rintro σ2 r2 ⟨hr2r, m2, k2, v15, v16, v17, v18, v19⟩
    have hr2 : live ⊆ r2 := by rw [← rr1] at *; exact hr2r
    have m21 : σ2.mem = mem := by rw [m2]; exact m1
    have hf2 : OSX6Facts o σ2.mem live ra ctx dsc geo pt ut := by rw [m21]; exact hf
    have g2 : ∀ i, i < 15 → σ2.loc i = σ1.loc i := k2
    have hW16 : σ2.loc 16 = ((o.fr₀+h2Q3OSWs (h2QSites x hp) : ℕ) : ℤ) := by rw [v16]; rfl
    have hW19 : σ2.loc 19 = ((o.fr₀+h2Q3OSWs (h2QSites x hp)+o.T*o.F*((o.L+1)*2) : ℕ) : ℤ) := by
      rw [v19]; rfl
    refine IEnds.seq (54*(o.T*o.F)+o.T*(40*h2QSites x hp+30)+c4*(∑ τ : Fin o.T, ∑ f : Fin o.F,
        h2Q3OSCatW (o.U τ f).n (o.U τ f).L)+300)
      (osx6_phb_run (d := d) h4 o hpz hpc hpn hpu hS hf2 hr2 hd hw hspc hunit nS hT0 hF0
        (by rw [g2 2 (by omega)]; exact l2) (by rw [g2 7 (by omega)]; exact v7)
        (by rw [g2 9 (by omega)]; exact v9) (by rw [g2 10 (by omega)]; exact v10)
        (by rw [g2 11 (by omega)]; exact v11) (by rw [g2 13 (by omega)]; exact v13)
        (by rw [g2 14 (by omega)]; exact v14) hW16 v17 v18 hW19) ?_ (by omega)
    rintro σ3 r3 ⟨k3, e, v20, hI⟩
    have hI' : OSX6Inv o mem σ3.mem live r3 (o.fr₀+h2Q3OSWs (h2QSites x hp)) e (o.T*o.F) := by
      rw [← m21]; exact hI
    have g3 : ∀ i, i < 15 → σ3.loc i = σ1.loc i := fun i hi => by rw [k3 i (by omega), g2 i hi]
    refine IEnds.mono (osx6_phc_run (d := d) h5 hpr o hS hd hw hspc hF0 hRec hI'
      (by rw [g3 1 (by omega)]; exact l1) (by rw [g3 5 (by omega)]; exact v5)
      (by rw [g3 7 (by omega)]; exact v7) (by rw [g3 9 (by omega)]; exact v9)
      (by rw [g3 11 (by omega)]; exact v11) (by rw [g3 12 (by omega)]; exact v12)
      (by rw [k3 16 (by omega), hW16]) v20) (by omega) (fun _ _ h => h)
  obtain ⟨σ', t, r', he, ht, rec, l0, hfr, hrb, hmem, hlive, hbel, hcat⟩ := key
  exact ⟨σ', t, r', rec, le_trans ht (by unfold h2Q3OSWork; simp only [hunit] at htime ⊢; exact htime), he, l0, hfr, hrb, hmem, hlive, hbel, hcat⟩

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
# H2 / Q3, shells X6: the driver part
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open APSPResearch.Mix

theorem h2q3os_x6_driver_done : stub_pi% @h2q3os_x6_driver.stmt := by
  intro C Q ps c4 c5
  refine ⟨c4+c5+2000, ⟨⟨osx6Lib, 7, fun _ => rfl, fun _ => 0, ?_⟩⟩⟩
  intro A P base hown hInst hNeed
  have hb : A.driver = base := by simpa using hown 0
  subst hb
  exact osx6_driver_spec A P hNeed.1 hNeed.2 (fun i hi => hInst i (by rw [osx6Lib_length]; exact hi))


end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
theorem h2q3k1atr_tailCells {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (hI : H2Q3K1atI4 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (walshTransformBand (h2q3k1atrPhys hn source z right)) (2^outer x hp))
    (hT : 11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)) ≤ T) :
    IEnds lim P d (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hc8 : 8^(mid x hp+outer x hp) ≤ o.D.count :=
    le_trans (Nat.pow_le_pow_left (by norm_num) _) hE.cnt
  have hM2 : 2^mid x hp ≤ 2^(mid x hp+outer x hp) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB4 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp) := Nat.mul_le_mul_right _ hB
  have hB2 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp ≤
      2^(mid x hp+outer x hp)*2^(mid x hp+outer x hp) :=
    Nat.mul_le_mul hB hM2
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  have hs : h2q3k1atrS plan b hb < 2^mid x hp := shiftRank_lt _
  have ht : h2q3k1atrT plan b hb < 2^mid x hp := shiftRank_lt _
  have hside : (if right then 1 else 0 : ℕ) ≤ 1 := by cases right <;> simp
  have hword : ((2^(3*(mid x hp+outer x hp)+3) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hI3 := hI.base
  have hI2 := hI3.base
  have hI1 := hI2.base
  have hdnpw : oracleLightDenseSpan r (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp+1) := by simpa using hI1.dn
  have hrk : ∀ m < 2^(mid x hp+outer x hp),
      σ.mem (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp)+m) =
        h2q3k1atrRk (mid x hp) (outer x hp) m ∧
      h2q3k1atrRk (mid x hp) (outer x hp) m <
        ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ) :=
    fun m hm => ⟨hI2.cat.2.2.1 m hm, h2q3k1atr_rk_lt _ _ _⟩
  have hrkdn : oracleLightDenseSpan r
      (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
        2^(mid x hp+outer x hp)) (2^(mid x hp+outer x hp)) := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)+1+2^(mid x hp+outer x hp)) (len' := 2^(mid x hp+outer x hp))
      hI2.cat.2.2.2 (by omega) (by unfold h2q3k1a2CatLen; omega)
    simpa using this
  have n1 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count := l3
  have n2 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp) := by omega
  have n3 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 := by
    omega
  have n4 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n5 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n6 : h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp)+2^(mid x hp+outer x hp) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n7 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n8 : h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*2^mid x hp ≤
      h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n9 : h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      2*(2^mid x hp+3*mid x hp) ≤ lim.space := by omega
  have n10 : h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count+8^(mid x hp+outer x hp) ≤
      lim.space := by omega
  have hc := hE.cells lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
      2^(mid x hp+outer x hp))
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
    (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    (if right then 1 else 0) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
    (h2q3k1atrRk (mid x hp) (outer x hp)) σ.mem r hE.std (by have := hE.dep; omega) hword hs ht hside
    hI1.seg hdnpw hrk hrkdn hI.src.2.2 hI3.gate.2 (h2q3k1atr_gate_bin hI3.gate) n1 n2 n3 n4 n5 n6 n7 n8 n9 n10
  refine IEnds.callVP2b (regs := [4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2]) hc ?_ ?_
    (by have := hE.dep; omega) (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, a6, a21, a22, a17, a8, a9, a7, a18, a2]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hss : h2q3k1atrS plan b hb ≤ lim.space := by omega
    have htt : h2q3k1atrT plan b hb ≤ lim.space := by omega
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    refine IEnds.skip ?_
    obtain ⟨g1, g2, g3, g4⟩ := hR
    rw [hmem]
    refine ⟨?_, hI1.sub.trans g2, ?_, g3⟩
    · intro y hy1 hy2
      have hy1' : Outside (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
          (8^(mid x hp+outer x hp)) y := by
        rcases hy1 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      have hy2' : y < h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp) ∨ h2q3k1atScrP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+2*(2^mid x hp+3*mid x hp) ≤ y := by omega
      rw [g1 y hy1' hy2']
      refine hI1.ag y ?_
      unfold h2q3k1atrEnd
      omega
    · refine fun Q nb a h => ?_
      have hgl := h2q3k1at_glue_done source plan b hb right (h2q3k1aSlab z)
        (h2q3k1aBandNo hn source z right) σ.mem μ' r
        (h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
        (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1+
          2^(mid x hp+outer x hp))
        (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
        (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
        (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (fun m hm => hI2.cat.2.2.1 m hm) hI.src
        hI3.gate.1 rfl rfl g4
      exact hgl Q nb a h
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 2000000 in
theorem h2q3k1atr_tailFwht {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI4 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (h2q3k1atrPhys hn source z right) 1)
    (hT : (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))) ≤ T) :
    IEnds lim P d (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hB4 : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp) := Nat.mul_le_mul_right _ hB
  have hI3 := hI.base
  have hI2 := hI3.base
  have hI1 := hI2.base
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  have hword : ((2^outer x hp*((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
      4^(mid x hp+outer x hp)+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast h2q3k1atr_fwht_word _ _ _ hB) hE.word
  have n1 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  have n2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3+
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length*4^(mid x hp+outer x hp) ≤ lim.space := by
    omega
  have hc := hE.fwht lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3)
    (h2q3k1atrPhys hn source z right) σ.mem r hE.std (by have := hE.dep; omega) hword rfl hI.src n2
  have hT' : c3*((outer x hp+1)*((h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
      4^(mid x hp+outer x hp)+1)) ≤ c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*
      4^(mid x hp+outer x hp)+1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  refine IEnds.callVP2b (regs := [4, 6, 43, 42]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, h43, a22]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> first | exact h2q3k1lt_abs hE.std (by omega) |
      exact h2q3k1lt_abs hE.std (by omega) 
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    refine h2q3k1atr_tailCells hE (hreg0.of_eq hy) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ?_⟩, g3⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atSrcP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+3 := by omega
      have h2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+3+(h2q3k1a2Sorted (mid x hp) (outer x hp)).length*
          4^(mid x hp+outer x hp) ≤ h2q3k1atrEnd o oc := by unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)+3) hI2.cat g2 (fun y hy => g1 y (Or.inl hy)) (by unfold h2q3k1a2CatLen; omega) hB
    · exact h2q3k1atr_gate hI3.gate g2 g1 n1
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailSrc {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI3 x hp plan right (h2q3k1atrTi plan b hb right) mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc))
    (hT : (6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))) ≤ T) :
    IEnds lim P d (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hI2 := hI.base
  have hI1 := hI2.base
  have hSL := h2q3k1at_srcLen_le (mid x hp) (outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length hB
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7 hSL
  have hPre := hE.pre2 hI1.ag hI1.sub (by omega)
  have hWk : h2q3k1aWk oc (h2QSites x hp) o.D.count ≤
      h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    rw [hE.sites]; omega
  have hSrc : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp)+h2q3k1a2SrcLen (mid x hp) (outer x hp)
      (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ oc+h2Q3KColWs o.D := by
    unfold h2q3k1atrEnd at *
    omega
  have hc := hE.src lim (d+1) hn source plan b hb mem₀ σ.mem live₀ r o oc right z (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right)
    (h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)) hPre
    (by have := hE.dep; omega) rfl rfl hWk hSrc
  have n1 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+
      h2q3k1a2SrcLen (mid x hp) (outer x hp) (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤
      h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by
    omega
  refine IEnds.callVP2b (regs := [0, 2, 26, 27, 43, 33]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp [a1, a2, a10, a11, h43, a16]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · cases right <;> simp <;> exact le_trans (by norm_num) hE.std.const_le
    · rw [abs_of_nonneg (by positivity)]; exact hE.slabW
    · rw [abs_of_nonneg (by positivity)]; exact hE.bnW
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    refine h2q3k1atr_tailFwht hE (hreg0.of_eq hy) (by rw [hy 43 (by norm_num)]; exact h43) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ?_⟩, g3⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atSrcP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by omega
      have h2 : h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+h2q3k1a2SrcLen (mid x hp) (outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ h2q3k1atrEnd o oc := by
        unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atSrcP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)) hI2.cat g2 (fun y hy => g1 y (Or.inl hy))
        (by unfold h2q3k1a2CatLen; omega) hB
    · exact h2q3k1atr_gate hI.gate g2 g1 n1
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailGate {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (h43 : σ.loc 43 = ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℤ))
    (hI : H2Q3K1atI2 x hp mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc))
    (hT : (6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)))) ≤ T) :
    IEnds lim P d (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  have hI1 := hI.base
  have hGL := h2q3k1at_gateLen_le (mid x hp+outer x hp)
    (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC hB hE.hpc
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atGateMax at l8 hGL
  have hPre := hE.pre2 hI1.ag hI1.sub (by omega)
  have hGam := hE.gamma hI1.ag hI1.sub
  have hcl : (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ≤ 2^(mid x hp+outer x hp) := hB
  have hsd : oracleLightDenseSpan r
      ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1 : ℕ))
      ((h2q3k1a2Sorted (mid x hp) (outer x hp)).length : ℕ) := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)+1) (len' := (h2q3k1a2Sorted (mid x hp) (outer x hp)).length)
      hI.cat.2.2.2 (by omega) (by unfold h2q3k1a2CatLen; omega)
    simpa using this
  have hfst : ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp)+1-1 : ℕ) : ℤ) ∈ r := by
    have := pcDenseSpan_sub (base' := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp))
        o.D.count) (mid x hp+outer x hp)) (len' := 1) hI.cat.2.2.2 le_rfl
      (by unfold h2q3k1a2CatLen; omega)
    have h0 := this 0 le_rfl (by norm_num)
    simpa using h0
  have hc := hE.gate lim (d+1) hn source plan b hb mem₀ σ.mem live₀ r o oc right
    (h2q3k1atrTi plan b hb right)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp)+1)
    (h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    hPre (by have := hE.dep; omega) hGam
    (fun ρ hρ => hI.cat.2.1 ρ hρ) hsd (by omega) (by omega)
    (by simpa using hI.cat.1) hfst
    (by unfold h2q3k1atrTi; cases right <;> exact Fin.is_lt _)
    (by rw [hE.sites]; omega) (by omega) (Or.inl (by omega))
  refine IEnds.callVP2b (regs := [0, 2, 28, 10, 40, 36]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a1, a2, a12, a5, a20, a17, hE.sites]
    cases right <;> simp
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · cases right <;> simp <;> exact le_trans (by norm_num) hE.std.const_le
    · have := hE.tiW
      have h2 : h2q3k1atrTi plan b hb right ≤ lim.space := by
        unfold h2q3k1atrTi; cases right <;> simpa using this
      exact h2q3k1lt_abs hE.std (by omega)
    · rw [hE.sites]; exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3, g4⟩ := hR
    subst hmem
    refine h2q3k1atr_tailSrc hE (hreg0.of_eq hy) (by rw [hy 43 (by norm_num)]; exact h43) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    refine ⟨⟨⟨?_, hI1.sub.trans g2, ?_, h2q3k1atr_dn hI1.dn g2⟩, ?_⟩, ⟨g3, g4⟩⟩
    · have h1 : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count ≤ h2q3k1atGateP
          (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp) := by omega
      have h2 : h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
          (mid x hp+outer x hp)+h2q3k1a2GateLen (mid x hp+outer x hp)
          (h2q3k1a2Sorted (mid x hp) (outer x hp)).length ps.pairC ≤ h2q3k1atrEnd o oc := by
        unfold h2q3k1atrEnd; omega
      exact h2q3k1atr_ag hI1.ag g1 h1 h2
    · exact h2q3k1atr_seg hI1.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
    · exact h2q3k1atr_cat (o := h2q3k1atGateP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp)) hI.cat g2 (fun y hy => g1 y (Or.inl hy))
        (by unfold h2q3k1a2CatLen; omega) hB
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailCat {σ : State} {r : Set ℤ} {T : ℕ}
    (hreg : H2Q3K1atrRegsE hn source plan b hb o z right oc σ)
    (hI : H2Q3K1atI1 mem σ.mem live r
      (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1atrEnd o oc)
      (mid x hp+outer x hp))
    (hT : (5+2+c1*((mid x hp+outer x hp+1)*2^(mid x hp+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp))))) ≤ T) :
    IEnds lim P d (.call A.a1 ([4, 6, 39, 13, 32].map v) 50 ;; (.set 43 (M (v 32)) ;;
      (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))) σ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hreg0 := hreg
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20,
    a21, a22⟩ := hreg
  have hB := h2q3k1at_sorted_le x hp
  unfold h2q3k1a2CatLen at l6
  obtain ⟨lg1, lg2, lg3, lg4⟩ := hE.loc'
  have hgood : ∀ Q : WalshBandBlock (mid x hp) (outer x hp),
      σ.mem (h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp)+
        h2q3k1aMask Q.1) = if Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp) then 1 else 0 := by
    intro Q
    have hm := h2q3k1ab_mask_lt Q.1
    rw [hI.ag _ (Or.inl (by omega))]
    exact lg3 Q
  have hdg : oracleLightDenseSpan r
      ((h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp) : ℕ))
      ((2^(mid x hp+outer x hp) : ℕ)) := by
    have h' : oracleLightDenseSpan live (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        (((mid x hp+outer x hp)*(mid x hp+outer x hp)+2^(mid x hp+outer x hp) : ℕ)) := by
      push_cast; exact lg4
    have := pcDenseSpan_sub (base' := h2q3k1aLc oc (2*(mid x hp+outer x hp))+
      (mid x hp+outer x hp)*(mid x hp+outer x hp)) (len' := 2^(mid x hp+outer x hp)) h' (by omega)
      (by omega)
    exact h2q3k1atr_dn (by push_cast at this ⊢; exact this) hI.sub
  have hpw : oracleLightDenseSpan r (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
      (mid x hp+outer x hp+1) := by simpa using hI.dn
  have hword : ((2^(mid x hp+outer x hp+1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hc := hE.cat lim (d+1) (mid x hp) (outer x hp)
    (h2q3k1aLc oc (2*(mid x hp+outer x hp))+(mid x hp+outer x hp)*(mid x hp+outer x hp))
    (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
    σ.mem r hE.std (by have := hE.dep; omega) hword hgood hdg hI.seg hpw (by omega) (by omega)
    (by unfold h2q3k1a2CatLen; omega)
  refine IEnds.callVP2b (regs := [4, 6, 39, 13, 32]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil]; omega) ?_
  · simp only [List.map_cons, List.map_nil, a3, a4, a19, a7, a15]
  · intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have h1s : 1 ≤ lim.space := by omega
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> exact h2q3k1lt_abs hE.std (by omega)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨g1, g2, g3⟩ := hR
    subst hmem
    have hreg' := hreg0.of_eq hy
    have h32 : σ'.loc 32 = ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp) : ℕ) : ℤ) := by rw [hy 32 (by norm_num)]; exact a15
    have hcl : ((h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
        (mid x hp+outer x hp) : ℕ) : ℤ) ∈ r' := by
      have := g3.2.2.2 0 le_rfl (by unfold h2q3k1a2CatLen; push_cast; positivity)
      simpa using this
    have hE32 := ESR.load (lim := lim) (σ := σ') (r := r') (ESR.var h32)
      (z := h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (mid x hp+outer x hp))
      (by omega) g3.1 hcl
    obtain ⟨es, ev, er⟩ := hE32
    refine IEnds.seq (4 : ℕ) (Q₁ := fun σ'' r'' => σ'' = ({ σ' with
        loc := Function.update σ'.loc 43 ((M (v 32)).val σ') } : State) ∧ r'' = r')
      (IEnds.set (x := 43) es er (by simp [Expr.cost]) ⟨rfl, rfl⟩) ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    rintro σ'' r'' ⟨rfl, rfl⟩
    refine h2q3k1atr_tailGate hE (hreg'.of_eq2 ?_) ?_ ?_
      (by simp only [List.length_cons, List.length_nil]; omega)
    · intro y hy1 hy2; simp [Function.update_of_ne hy2]
    · show Function.update σ'.loc 43 ((M (v 32)).val σ') 43 = _
      rw [Function.update_self, ev]
    · refine ⟨⟨?_, hI.sub.trans g2, ?_, h2q3k1atr_dn hI.dn g2⟩, g3⟩
      · have h2 : h2q3k1atCatP (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
            (mid x hp+outer x hp)+h2q3k1a2CatLen (mid x hp+outer x hp) ≤ h2q3k1atrEnd o oc := by
          unfold h2q3k1atrEnd h2q3k1a2CatLen; omega
        exact h2q3k1atr_ag hI.ag g1 (by omega) h2
      · exact h2q3k1atr_seg hI.seg g1 (by rw [h2q3k1atr_pow_len]; omega)
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Tails
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 4000000 in
theorem h2q3k1atr_tailPow {ρ : ℕ → ℕ} {r : Set ℤ} {T : ℕ}
    (hsub : live ⊆ r)
    (f0 : ρ 0 = o.r₀) (f2 : ρ 2 = (if right then 1 else 0)) (f4 : ρ 4 = mid x hp)
    (f5 : ρ 5 = mid x hp+outer x hp) (f6 : ρ 6 = outer x hp)
    (f10 : ρ 10 = h2q3k1aLc oc (2*(mid x hp+outer x hp)))
    (f12 : ρ 12 = h2q3k1aTb oc (2*(mid x hp+outer x hp)) o.D.count)
    (f13 : ρ 13 = h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count)
    (f24 : ρ 24 = h2q3k1atrS plan b hb) (f25 : ρ 25 = h2q3k1atrT plan b hb)
    (f26 : ρ 26 = h2q3k1aSlab z) (f27 : ρ 27 = h2q3k1aBandNo hn source z right)
    (f28 : ρ 28 = h2q3k1atrTi plan b hb right) (f29 : ρ 29 = mid x hp+outer x hp+1)
    (f30 : ρ 30 = 2) (f50 : ρ 50 = 0)
    (hT : (3+2+(17*(mid x hp+outer x hp+1)+8)) + 4 + 200 +
      ((5+2+c1*((mid x hp+outer x hp+1)*2^(mid x hp+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^(mid x hp+outer x hp)*4^(mid x hp+outer x hp)+1))) +
      (11+2+c0*((mid x hp+outer x hp+1)*8^(mid x hp+outer x hp)))))) ≤ T) :
    IEnds lim P d (.call (A.top+3) ([13, 29, 30].map v) 50 ;; (.set 50 (k 0) ;;
      (smStmt h2q3k1atrB ;; (.call A.a1 ([4, 6, 39, 13, 32].map v) 50 ;; (.set 43 (M (v 32)) ;;
      (.call A.a4 ([0, 2, 28, 10, 40, 36].map v) 50 ;;
      (.call A.a2 ([0, 2, 26, 27, 43, 33].map v) 50 ;;
      (.call A.a3 ([4, 6, 43, 42].map v) 50 ;;
      (.call e ([4, 6, 12, 41, 42, 36, 24, 25, 13, 38, 2].map v) 50 ;; .skip)))))))))
      ⟨fun x => (ρ x : ℤ), mem⟩ r T
      (fun σ' r' => H2Q3K1atrPost (2*(mid x hp+outer x hp)) hn source plan b hb mem live o z right
        oc σ'.mem r') := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hp8 : planPairC + 8 = 332 := by norm_num [planPairC]
  unfold h2q3k1a2CatLen at l6
  unfold h2q3k1atSrcMax at l7
  unfold h2q3k1atGateMax at l8
  rw [hp8] at l8
  have hsw : (lim.space : ℤ) ≤ lim.word := hE.std.space_le
  have hword : ∀ j ≤ mid x hp+outer x hp+1, (((2:ℕ)^j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hE.word
  have hdst : h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp+1) ≤ lim.space := by
    omega
  have hc := h2q3k2l_pow_imeets (p := A.top+3) (d := d+1)
    (dst := h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (L := mid x hp+outer x hp+1) (b := 2)
    (μ := mem) (r := r) hE.pow hsw hdst hword
  refine IEnds.callVP2b (regs := [13, 29, 30]) hc ?_ ?_ (by have := hE.dep; omega)
    (by simp only [List.length_cons, List.length_nil, powTableTime]; omega) ?_
  · simp [f13, f29, f30]
  · intro z' hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl
    · exact h2q3k1lt_abs hE.std (by omega)
    · exact h2q3k1lt_abs hE.std (by omega)
    · have := hword 1 (by omega)
      simpa using (abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)).le.trans (by simpa using this)
  · intro ret μ' r' hR σ' _ hy hmem
    obtain ⟨⟨g1, g2⟩, g3, g4⟩ := hR
    subst hmem
    have hμ : σ'.mem (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp)) =
        ((2^(mid x hp+outer x hp) : ℕ) : ℤ) := by
      have := g1 (mid x hp+outer x hp) (by rw [h2q3k1atr_pow_len]; omega)
      simpa [powList] using this
    have hrw : (((h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count+(mid x hp+outer x hp) : ℕ) : ℤ)) ∈ r' := by
      have := g4 ((mid x hp+outer x hp : ℕ) : ℤ) (by positivity) (by push_cast; omega)
      push_cast at this ⊢
      exact this
    obtain ⟨es, ev, er⟩ := ESR.const (lim := lim) (σ := σ') (r := r') (n := 0)
      (by have := hE.std.const_le; simpa using le_trans (by norm_num) this)
    refine IEnds.seq (2 : ℕ) (Q₁ := fun σ'' r'' => σ'' = ({ σ' with
        loc := Function.update σ'.loc 50 ((k 0).val σ') } : State) ∧ r'' = r')
      (IEnds.set (x := 50) es er (by simp [Expr.cost]) ⟨rfl, rfl⟩) ?_
      (by simp only [List.length_cons, List.length_nil, powTableTime] at *; omega)
    rintro σ'' r'' ⟨rfl, hrr⟩
    rw [hrr]
    have hσ1 : ({ σ' with loc := Function.update σ'.loc 50 ((k 0).val σ') } : State) =
        (⟨ρ, σ'.mem, r'⟩ : SlSt).σ := by
      have hy' : ∀ y, y ≠ 50 → σ'.loc y = (ρ y : ℤ) := hy
      have hv0 : (k 0).val σ' = 0 := by simpa using ev
      obtain ⟨l', m'⟩ := σ'
      simp only [SlSt.σ, State.mk.injEq, and_true]
      funext y
      by_cases h : y = 50
      · subst h; simp [hv0, f50]
      · rw [Function.update_of_ne h]; exact hy' y h
    rw [hσ1]
    have h64 : 64 ≤ lim.space := by
      omega
    have h332 : 332 ≤ lim.space := by
      omega
    have hok : smOk (h2q3k1atrE A.top) lim P d lim.space h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt) :=
      h2q3k1atr_B_ok (b := A.top) (d := d) (P := P) ⟨ρ, σ'.mem, r'⟩ (mid x hp+outer x hp)
        (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        (2^(mid x hp+outer x hp)) f5 f13 f29 f10 rfl hμ hrw (by omega) h64 h332
        (by omega) b5
    have hBc := h2q3k1atr_B_cost (b := A.top) (⟨ρ, σ'.mem, r'⟩ : SlSt)
    refine IEnds.seq (smCost (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt))
      (smIEnds (h2q3k1atrE A.top) hsw h2q3k1atrB ⟨ρ, σ'.mem, r'⟩ r' (le_refl _) hok) ?_
      (by simp only [List.length_cons, List.length_nil, powTableTime] at *; omega)
    rintro σ2 r2 ⟨rfl, hr2⟩
    obtain ⟨hB0, b31', b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, hBμ, hBr⟩ :=
      h2q3k1atr_B_run A.top (⟨ρ, σ'.mem, r'⟩ : SlSt) (mid x hp+outer x hp)
        (h2q3k1aWk oc (2*(mid x hp+outer x hp)) o.D.count) (h2q3k1aLc oc (2*(mid x hp+outer x hp)))
        f5 f13 f29 f10 (2^(mid x hp+outer x hp)) rfl hμ
    have key : ∀ x < 31, ((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).σ).loc x =
        (ρ x : ℤ) := fun x hx => by
      show (((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).ρ x : ℕ) : ℤ) = _
      rw [hB0 x hx]
    refine h2q3k1atr_tailCat hE ?_ ?_ ?_
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [key 0 (by norm_num), f0]
      · rw [key 2 (by norm_num), f2]
      · rw [key 4 (by norm_num), f4]
      · rw [key 6 (by norm_num), f6]
      · rw [key 10 (by norm_num), f10]
      · rw [key 12 (by norm_num), f12]
      · rw [key 13 (by norm_num), f13]
      · rw [key 24 (by norm_num), f24]
      · rw [key 25 (by norm_num), f25]
      · rw [key 26 (by norm_num), f26]
      · rw [key 27 (by norm_num), f27]
      · rw [key 28 (by norm_num), f28]
      · rw [key 29 (by norm_num), f29]
      · rw [key 30 (by norm_num), f30]; norm_num
      · exact congrArg _ b32
      · exact congrArg _ b33
      · exact congrArg _ b36
      · exact congrArg _ b38
      · exact congrArg _ b39
      · exact congrArg _ b40
      · exact congrArg _ b41
      · exact congrArg _ b42
    · have hm2 : ((smRun (h2q3k1atrE A.top) h2q3k1atrB (⟨ρ, σ'.mem, r'⟩ : SlSt)).σ).mem = σ'.mem :=
        hBμ
      have hr2' : r' ⊆ r2 := by have := hr2; rw [hBr] at this; exact this
      refine ⟨fun y hy => ?_, hsub.trans (g3.trans hr2'), ?_, ?_⟩
      · rw [hm2]
        refine g2 y ?_
        unfold h2q3k1atrEnd h2q3k1atEnd at hy
        rcases hy with hy | hy
        · exact Or.inl hy
        · right; unfold h2q3k1atScrP at hy; omega
      · rw [hm2]; exact g1
      · exact h2q3k1atr_dn (by push_cast at g4 ⊢; exact g4) hr2'
    · simp only [List.length_cons, List.length_nil, powTableTime] at *; omega
end Tails
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
section Main
variable {Q : H2MDictReq} {ps : PlanStage} {lim : Limits} {P : Program} {d : ℕ}
  {A : H2Q3K1a2Addr} {c0 c1 c2 c3 c4 e : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p}
  {hn : 0 < x.n} {source : ℕ → ℤ} {plan : Plan x hp} {b : ℕ}
  {hb : b < plan.shiftsL.length*plan.shiftsR.length} {mem₀ mem : ℕ → ℤ} {live₀ live : Set ℤ}
  {o : H2Q3KObj x hp} {z : Fin (h2QReqs x hp)} {right : Bool} {oc : ℕ}
  (hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 e hn source plan b hb mem₀ mem live₀ live o z
    right oc)
include hE
set_option maxHeartbeats 8000000 in
theorem h2q3k1atr_main {T : ℕ}
    (hb0 : P[A.top]? = some (h2q3k1atrBody A.top e A.a1 A.a2 A.a3 A.a4))
    (hP1 : P[A.top+1]? = some pcCeilBody) (hP2 : P[A.top+2]? = some h2q3sDivBody)
    (hT : (300+10*((mid x hp)+outer x hp)+40*((mid x hp)+1)) +
      ((3+2+(17*((mid x hp)+outer x hp+1)+8)) + 4 + 200 +
      ((5+2+c1*(((mid x hp)+outer x hp+1)*2^((mid x hp)+outer x hp))) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^((mid x hp)+outer x hp)*4^((mid x hp)+outer x hp)+1))) +
      (11+2+c0*(((mid x hp)+outer x hp+1)*8^((mid x hp)+outer x hp))))))) ≤ T) :
    IMeets lim P A.top d [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)] mem live T
      (fun _ μ' r' => H2Q3K1atrPost (2*((mid x hp)+outer x hp)) hn source plan b hb mem live o z right
        oc μ' r') := by
  obtain ⟨rw, r1, ctx, fb, lp, rpp, hRd, hlt, hliv, hL10, hR10⟩ := h2q3k1atr_rd hE
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hE.lay
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17⟩ := hE.bnd
  have hL := hE.ceil
  have hcnt := hE.cnt
  have hsw : (lim.space : ℤ) ≤ lim.word := hE.std.space_le
  set L := (mid x hp)+outer x hp with hLdef
  set R := plan.shiftsR.length with hRdef
  have hM2 : 2^(mid x hp) ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hL12 : L+1 ≤ 2^L := Nat.lt_two_pow_self
  have hp16 : 2^(20*L+16) = 2^(20*L)*65536 := by rw [pow_add]; norm_num
  have hLP : 2^L ≤ 2^(20*L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12 : 4^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have h4 : 2^L*2^L = 4^L := h2q3k1atr_pw4 L
  have hbR : 1 ≤ R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h] at hb; omega
    · exact h
  have hbb : b < R*2^(mid x hp) := by
    have := Nat.mul_le_mul_right R hL10
    rw [Nat.mul_comm R]
    exact lt_of_lt_of_le hb this
  have hbbL : b < 4^L := by
    have h1 : R*2^(mid x hp) ≤ 2^L*2^L := Nat.mul_le_mul (le_trans hR10 hM2) hM2
    omega
  have hlc : 64 ≤ (2*L+8)^2 := by
    have h8 : 8 ≤ 2*L+8 := by omega
    rw [sq]; exact Nat.mul_le_mul h8 h8
  have hlc2 : 2*L+8 ≤ (2*L+8)^2 := Nat.le_self_pow (by norm_num) _
  have hW6 := b6
  have hb4' := b4
  unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc at hW6
  unfold h2q3k1aLc at hb4'
  have e1 : (L+L+8)*(L+L+8) = (2*L+8)^2 := by ring
  have e2 : (L+L)*(L+L) = (2*L)*(2*L) := by ring
  have hspW : ∀ n, n ≤ lim.space → n ≤ lim.space := fun n h => h
  have h2L12 : 2^L ≤ 12^L := Nat.pow_le_pow_left (by norm_num) _
  have hRs : R ≤ lim.space := by omega
  have hbbs : b ≤ lim.space := by omega
  have hceilW : ((20000*(h2q3k1ltCeil (mid x hp)+1) : ℕ) : ℤ) ≤ lim.word := by
    rw [← hL]; exact hE.wordN'' hLdef.symm (by omega)
  have hw2 : ((2*(R*2^(mid x hp)) : ℕ) : ℤ) ≤ lim.word := by
    have h1 : R*2^(mid x hp) ≤ 2^L*2^L := Nat.mul_le_mul (le_trans hR10 hM2) hM2
    have h2 : 4^L ≤ 2^(20*L) := by
      rw [← h4, ← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hE.wordN'' hLdef.symm (by omega)
  have hMw : ((mid x hp) : ℤ) ≤ lim.word := hE.wordN'' hLdef.symm (by omega)
  have hok := h2q3k1atr_A_ok (lim := lim) (P := P) (d := d) A.top o.r₀ z.val (if right then 1 else 0)
    oc (mid x hp) o.D.count rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb)
    (h2q3k1aSlab z) (h2q3k1aBandNo hn source z right) mem live hRd hE.std (by have := hE.dep; omega)
    hP1 hP2 hsw hceilW (by omega) hbb hw2 hMw (by rw [← hL]; omega)
    (by rw [← hL]; omega) (by rw [← hL]; omega) (by omega) hbbs hRs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    hliv.1 hliv.2.1 hliv.2.2.1 hliv.2.2.2.1 hliv.2.2.2.2.1 hliv.2.2.2.2.2.1 hliv.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.2.2.1 hliv.2.2.2.2.2.2.2.2.2.2.2.2.1
    hliv.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hsub : b - b/R*R = b % R := by
    have := Nat.mod_add_div b R
    rw [mul_comm (b/R)]
    omega
  obtain ⟨hv1, hv2⟩ := h2q3k1atr_fin_val hb
  have hcost := h2q3k1atr_A_cost A.top o.r₀ z.val (if right then 1 else 0) oc (mid x hp) o.D.count
    rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right) mem live hRd
  have hrun := h2q3k1atr_A_run A.top o.r₀ z.val (if right then 1 else 0) oc (mid x hp) o.D.count
    rw r1 ctx fb R lp rpp b (h2q3k1atrS plan b hb) (h2q3k1atrT plan b hb) (h2q3k1aSlab z)
    (h2q3k1aBandNo hn source z right) mem live hRd
  dsimp only at hrun
  rw [← hL] at hcost
  obtain ⟨h0, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
    h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h50, hμ, hr⟩ := hrun
  refine IMeets.of_body hb0 ?_
  unfold h2q3k1atrBody
  have hσ0 : (⟨frame [(o.r₀ : ℤ),(z.val : ℤ),(if right then 1 else 0),(oc : ℤ)], mem⟩ : State) =
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live).σ := by
    rw [m3init_σ]; cases right <;> rfl
  rw [hσ0]
  refine IEnds.seq _ (smIEnds (h2q3k1atrE A.top) hsw (h2q3k1atrA A.top)
    (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live) live (le_refl _) hok) ?_
    (by omega)
  rintro σ1 r1' ⟨rfl, hr1⟩
  have hst : (smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).σ =
      (⟨fun y => ((smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
        (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).ρ y : ℤ), mem⟩ : State) := by
    show (⟨_, (smRun (h2q3k1atrE A.top) (h2q3k1atrA A.top)
      (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live)).μ⟩ : State) = _
    rw [hμ]
  rw [hst]
  refine h2q3k1atr_tailPow hE (hr1.trans' (by rw [hr])) h0 h2 h4 (h5.trans hL.symm) ?_ ?_ ?_ ?_ h24 h25 h26 h27
    ?_ ?_ h30 h50 ?_
  · rw [h6, ← hL]; omega
  · rw [h10, ← hL]; unfold h2q3k1aLc; ring
  · rw [h12, ← hL]; unfold h2q3k1aTb h2q3k1aLc; ring
  · rw [h13, ← hL]; unfold h2q3k1aWk h2q3k1aTab h2q3k1aTb h2q3k1aLc; ring
  · rw [h28]; cases right <;> simp [h2q3k1atrTi, hv1, hv2, hsub] <;> rfl
  · rw [h29, ← hL]
  · have key : (3+2+(17*(L+1)+8)) + 4 + 200 +
      ((5+2+c1*((L+1)*2^L)) + 8 +
      ((6+2+c4*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      ((6+2+c2*((o.D.count+1)*(h2QSites x hp+1)^4)) +
      (4+2+c3*((outer x hp+1)*(2^L*4^L+1))) +
      (11+2+c0*((L+1)*8^L))))) ≤ T - smCost (h2q3k1atrE A.top) (h2q3k1atrA A.top)
        (m3init [o.r₀, z.val, (if right then 1 else 0), oc] mem live) := by omega
    exact key
end Main
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 4000000 in
/-- (run) The driver, with `cells` installed after it. -/
theorem h2q3k1at_run_done : stub_pi% @h2q3k1at_run.stmt := by
  intro Q ps c0 c1 c2 c3 c4 X
  refine ⟨1000*(c0+c1+c2+c3+c4+1), ⟨{
    lib := fun A => h2q3k1atrLib A.top (A.top+4+X.ent 0) A.a1 A.a2 A.a3 A.a4 (X.lib (A.top+4+X.ent 0))
    len := 4+X.len
    hlen := fun A => by simp [h2q3k1atrLib, X.hlen]; omega
    ent := ![0]
    spec := ?_ }⟩⟩
  intro A P base hown hinst hNeed A' hA'
  have hA : A.top = base := by simpa using hown 0
  subst hA
  obtain ⟨hCat, hSrc, hFwht, hGate⟩ := hNeed
  obtain ⟨hb0, hP1, hP2, hP3, hX⟩ := h2q3k1atrLib_installed (P := P) hinst
  have hcells := X.spec (A.top+4+X.ent 0) P (A.top+4) (fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; rfl) hX trivial
  intro hpc lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hPre hLoc hKey
  rw [hA']
  obtain ⟨hPre2, hdep⟩ := h2q3k1a2_pre hPre
  obtain ⟨hs1, hpn, hsp⟩ := h2q3kw_of_rec hPre2.1
  have hE : H2Q3K1atEnv Q ps lim P d A c0 c1 c2 c3 c4 (A.top+4+X.ent 0) hn source plan b hb mem₀ mem
      live₀ live o z right oc :=
    { pre := hPre2, dep := hdep, hpc := hpc, loc := hLoc, key := hKey, pow := hP3, cat := hCat,
      src := hSrc, fwht := hFwht, gate := hGate, cells := hcells
      slabW := h2q3k1atr_slab_le hn hs1 hpn hsp hPre2.2.2.2.2.1 z
      bnW := h2q3k1atr_bn_le hn hpn hsp hPre2.2.2.2.2.1 source z right }
  have hT := h2q3k1atr_time c0 c1 c2 c3 c4 (mid x hp) (outer x hp) o.D.count (h2QSites x hp)
    hE.sites hE.cnt
  have hm := h2q3k1atr_main hE hb0 hP1 hP2 hT
  refine hm.mono le_rfl ?_
  rintro _ μ' r' h
  rw [hE.sites]
  exact h
end
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
set_option autoImplicit false
noncomputable section
/-- (cells, proved) -/
theorem h2q3k1at_cells : ∃ c : ℕ,
    Nonempty (H2Q3KSub ℕ 1 (fun e _ => e) (fun _ _ => True) (H2Q3K1atCellsSpec c)) := by
  obtain ⟨c0, ⟨X⟩⟩ := h2q3k1at_xor_done
  exact h2q3k1at_cellsLoop_done c0 X
/-- (proved from the parts) -/
theorem h2q3k1ab_bTop_of_parts : stub_pi% @h2Q3K1a2_bTop.stmt := by
  intro Q ps c1 c2 c3 c4
  obtain ⟨c0, ⟨X⟩⟩ := h2q3k1at_cells
  obtain ⟨c, ⟨S⟩⟩ := h2q3k1at_run_done Q ps c0 c1 c2 c3 c4 X
  refine ⟨c, ⟨{ S with spec := fun A P base hown hinst hNeed A' hA' => ?_ }⟩⟩
  have hR := S.spec A P base hown hinst hNeed A' hA'
  intro hpc lim d x _ hp hn source plan b hb mem₀ mem live₀ live o z right oc hP hL hK
  refine (hR hpc lim d hn source plan b hb mem₀ mem live₀ live o z right oc hP hL hK).mono le_rfl ?_
  rintro _ μ' r' ⟨hf, hl, hB⟩
  exact ⟨hf, hl, by rwa [← h2q3k1at_band_eq_done] at hB⟩
end
end Frontier
end APSPResearch

end

section

namespace APSPResearch
namespace Frontier
theorem h2Q3K1a2_bTop_of_parts : stub_pi% @h2Q3K1a2_bTop.stmt := @h2q3k1ab_bTop_of_parts
end Frontier
end APSPResearch

end

section

set_option lincert true
set_option cse true
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate
noncomputable section
section Reindex
variable {I J U V S : Type*} [LinearOrder S]
end Reindex
section Refine
variable (m k : ℕ)
end Refine
section Layout
variable (x : OracleInst) (hp : 0 < x.p) (ptr : ℕ)
end Layout
section Assembly
variable (T : LocTablePhase) (L : LocLeftPhase) (A : LocActPhase) (R : LocRightPhase)
end Assembly
theorem frontierPC_locators_done : stub_pi% @APSPResearch.Frontier.frontierPC_locators.stmt :=
  frontierPC_locators_of_parts frontierPC_locTable_done frontierPC_locLeft_done frontierPC_locAct_done
    frontierPC_locRight_done
end
end Frontier
end APSPResearch

end
