import Submission.M112
import Submission.M131
import Submission.M4
import Submission.M76

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `slot`

`slot(u0, qa0, sb, dsc, kp, ws, F, cw, qs)` tests one key slot at `kp` (width `2F`): it returns `1`
iff for every unit `f < F` the key word at `kp+2f` is not `-1` and `utest` (at the absolute entry
`au`) accepts. The per-unit `utest` calls are an abstract hypothesis `hU` (instantiated by the
row from `H2Q3NUtestSpec`). Registers: `0 u0, 1 qa0, 2 sb, 3 dsc, 4 kp, 5 ws, 6 F, 7 cw, 8 qs`;
`9 f, 10 ok, 11 kpf, 12 x, 13 bf, 14 pf, 15 sl, 16 len, 17 om, 18 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The per-unit part of `slot`: the loads and the `utest` call. -/
def nsrSlotCall (au : ℕ) : Stmt :=
  .set 13 (M (v 2 +' v 9)) ;; (.set 14 (M ((v 3 +' k 2) +' (v 9 +' v 9))) ;;
  (.set 17 (M ((v 3 +' k 3) +' (v 9 +' v 9))) ;;
  (.set 15 (M ((v 13 +' v 14) +' v 14)) ;; (.set 16 (M (((v 13 +' v 14) +' v 14) +' k 1)) ;;
  (.call au [v 0 +' (v 9 *' v 7), v 1 +' (v 9 *' v 8), v 15, v 16, v 17, v 11, v 5] 18 ;;
  .ite (v 18 =' k 0) (.set 10 (k 0)) .skip)))))

/-- One iteration. -/
def nsrSlotIter (au : ℕ) : Stmt :=
  .set 11 ((v 4 +' v 9) +' v 9) ;; (.set 12 (M (v 11)) ;;
  .ite (v 12 <' k 0) (.set 10 (k 0)) (nsrSlotCall au))

/-- The procedure. -/
def nsrSlotBody (au : ℕ) : Stmt :=
  .set 10 (k 1) ;; (Stmt.for 9 (v 6) (nsrSlotIter au) ;; .set 0 (v 10))

open Classical in
/-- The running conjunction of the unit tests, as a word. -/
def nsrOk (PC : ℕ → Prop) (j : ℕ) : ℤ := if ∀ i < j, PC i then 1 else 0

open Classical in
theorem nsrOk_succ (PC : ℕ → Prop) (j : ℕ) :
    nsrOk PC (j+1) = if nsrOk PC j = 1 ∧ PC j then 1 else 0 := by
  unfold nsrOk
  by_cases h : ∀ i < j, PC i
  · by_cases hj : PC j
    · have : ∀ i < j+1, PC i := fun i hi => by
        by_cases e : i = j
        · subst e; exact hj
        · exact h i (by omega)
      rw [if_pos this, if_pos h, if_pos ⟨rfl, hj⟩]
    · have : ¬ ∀ i < j+1, PC i := fun h' => hj (h' j (by omega))
      rw [if_neg this, if_pos h, if_neg (fun hh => hj hh.2)]
  · have : ¬ ∀ i < j+1, PC i := fun h' => h fun i hi => h' i (by omega)
    rw [if_neg this, if_neg h, if_neg (fun hh => by simp at hh)]

theorem nsrOk_01 (PC : ℕ → Prop) (j : ℕ) : nsrOk PC j = 0 ∨ nsrOk PC j = 1 := by
  unfold nsrOk; split_ifs <;> simp

/-- A readable memory cell: value, in range, live, and outside the scratch. -/
def NsrLd (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (ws W a : ℕ) (w : ℤ) : Prop :=
  μ a = w ∧ a < lim.space ∧ (a : ℤ) ∈ r ∧ Outside ws W a

/-- The loop invariant of `slot`. -/
def NsrInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) (ws W : ℕ) (PC : ℕ → Prop)
    (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 9 → σ.loc i = frame vals i) ∧ σ.loc 10 = nsrOk PC j ∧
    SameOutside μ σ.mem ws W ∧ r ⊆ r1

/-- The hypotheses of `slot`. -/
structure NsrSlotH (lim : Limits) (P : Program) (d au : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (u0 qa0 sb dsc kp ws F cw qs W : ℕ) (x : ℕ → ℤ) (bF pF slF lenF : ℕ → ℕ) (omF : ℕ → ℤ)
    (Pf : ℕ → Prop) (Tu : ℕ → ℕ) : Prop where
  std : Std lim
  hd : d < lim.depth
  hx : ∀ f < F, NsrLd lim μ r ws W (kp+f+f) (x f)
  hld : ∀ f < F, 0 ≤ x f → NsrLd lim μ r ws W (sb+f) (bF f) ∧
    NsrLd lim μ r ws W (dsc+2+(f+f)) (pF f) ∧ NsrLd lim μ r ws W (dsc+3+(f+f)) (omF f) ∧
    NsrLd lim μ r ws W (bF f+pF f+pF f) (slF f) ∧ NsrLd lim μ r ws W (bF f+pF f+pF f+1) (lenF f)
  hsz : u0+F*cw ≤ lim.space ∧ qa0+F*qs ≤ lim.space ∧ F ≤ lim.space ∧ sb+F ≤ lim.space ∧
    dsc+3+(F+F) ≤ lim.space
  hU : ∀ f < F, 0 ≤ x f → ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), SameOutside μ μ' ws W → r ⊆ r' →
    IMeets lim P au (d+1) [((u0+f*cw : ℕ) : ℤ), ((qa0+f*qs : ℕ) : ℤ), (slF f : ℤ), (lenF f : ℤ),
      omF f, ((kp+f+f : ℕ) : ℤ), (ws : ℤ)] μ' r' (Tu f)
      (fun ret μ'' r'' => (ret = 1 ↔ Pf f) ∧ (ret = 0 ∨ ret = 1) ∧ SameOutside μ' μ'' ws W ∧
        r' ⊆ r'')

theorem nsr_post {lim : Limits} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {ws W : ℕ}
    {PC : ℕ → Prop} {j : ℕ} {σ' : State} {r' : Set ℤ} (h9 : σ'.loc 9 = j)
    (ha : ∀ i, i < 9 → σ'.loc i = frame vals i) (h10 : σ'.loc 10 = nsrOk PC (j+1))
    (hm : SameOutside μ σ'.mem ws W) (hr : r ⊆ r') :
    σ'.loc 9 = j ∧ NsrInv lim vals μ r ws W PC (j+1)
      { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  refine ⟨h9, fun i hi => ?_, ?_, hm, hr⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 9)]; exact ha i hi
  · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 9)]; exact h10

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: a generic loop of calls

`nsr_callloop`: `for fv < n: ret := as(args)` where every call writes outside `Out j`, leaves a
persistent fact `Q j` about its own block, and the facts of the earlier iterations are stable
under the later writes. Used for `ctxloop` (contexts of all units) and `qloop` (query data).
The argument expressions are register-only (`IPR` for every live set).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loop invariant of a call loop. -/
def NsrCLInv (lim : Limits) (K : ℕ) (σ0 : State) (Fr : ℕ → ℕ → Prop) (Q : ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (r : Set ℤ) (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < K → σ.loc i = σ0.loc i) ∧ SameOn (Fr j) σ0.mem σ.mem ∧ r ⊆ r1 ∧
    ∀ f < j, Q f σ.mem r1

theorem nsr_callloop {lim : Limits} {P : Program} {d as fv rr bnd K n : ℕ} {σ : State} {r : Set ℤ}
    {args : List Expr} {vs : ℕ → List ℤ} {Tj : ℕ → ℕ} {Fr Out : ℕ → ℕ → Prop}
    {Q : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ} {Qf : State → Set ℤ → Prop}
    (hd : d < lim.depth) (hfv : K ≤ fv) (hrr : K ≤ rr) (hne : fv ≠ rr) (hbK : bnd < K) (hn : (n : ℤ) ≤ lim.word)
    (hbn : σ.loc bnd = n)
    (hargs : ∀ (j : ℕ) (σ' : State) (r1 : Set ℤ), j < n → (∀ i, i < K → σ'.loc i = σ.loc i) →
      σ'.loc fv = (j : ℤ) → List.Forall₂ (IPR lim σ' r1) args (vs j))
    (hFr : ∀ j < n, ∀ b, Fr (j+1) b → Fr j b ∧ Out j b)
    (hC : ∀ j < n, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ), SameOn (Fr j) σ.mem μ' → r ⊆ r' →
      IMeets lim P as (d+1) (vs j) μ' r' (Tj j)
        (fun _ μ'' r'' => SameOn (Out j) μ' μ'' ∧ r' ⊆ r'' ∧ Q j μ'' r''))
    (hstab : ∀ f j, f < j → j < n → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Q f μ1 r1 →
      SameOn (Out j) μ1 μ2 → r1 ⊆ r2 → Q f μ2 r2)
    (hdone : ∀ σ' r', σ'.loc fv = (n : ℤ) → NsrCLInv lim K σ Fr Q r n σ' r' → Qf σ' r')
    (hT : (∑ j ∈ Finset.range n, (1+((args.map Expr.cost).sum+2+Tj j)+7))+1+5 ≤ T) :
    IEnds lim P d (Stmt.for fv (v bnd) (.call as args rr)) σ r T Qf := by
  refine IEnds.forVar (NsrCLInv lim K σ Fr Q r) n (fun j => (args.map Expr.cost).sum+2+Tj j)
    ?_ ?_ ?_ ?_ hn (by simp [Expr.cost]; omega)
  · refine ⟨fun i hi => ?_, fun b _ => rfl, subset_rfl, fun f hf => absurd hf (by omega)⟩
    simp only [Function.update_apply, if_neg (by omega : i ≠ fv)]
  · intro j σ' r1 hj hl hI
    obtain ⟨hreg, hso, hr, hQ⟩ := hI
    have ha := hargs j σ' r1 hj hreg hl
    have hso0 : SameOn (Fr j) σ.mem σ'.mem := hso
    have hp' := hC j hj σ'.mem r1 hso0 hr
    have haa := IPR.args ha
    refine IEnds.call hp' haa.1 haa.2.1 haa.2.2 hd (le_refl _) fun ret μ' r' hR => ?_
    obtain ⟨hs, hrr', hq⟩ := hR
    refine ⟨?_, fun i hi => ?_, ?_, hr.trans hrr', fun f hf => ?_⟩
    · show (Function.update σ'.loc rr ret) fv = _
      rw [Function.update_of_ne (by omega : fv ≠ rr)]; exact hl
    · simp only [Function.update_apply, if_neg (by omega : i ≠ fv), if_neg (by omega : i ≠ rr)]
      exact hreg i hi
    · intro b hb
      obtain ⟨h1, h2⟩ := hFr j hj b hb
      exact (hs b h2).trans (hso b h1)
    · by_cases hfj : f = j
      · subst hfj; exact hq
      · exact hstab f j (by omega) hj σ'.mem μ' r1 r' (hQ f (by omega)) hs hrr'
  · intro σ' r' hl hI; exact hdone σ' r' hl hI
  · intro j σ' r' hj hl hI
    have := hI.1 bnd hbK
    exact IPR.var (by rw [this, hbn])

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `rec` (one route record)

`rec(g, smpT, rp, dg, us, sc, qa0, qs, ws, a)`: reads `F, L, NC` from the globals `g`, the
record `[tag, entry, keys, dsc, kp0]` at `rp`, `τ, code` from the descriptor; computes
`cw = 3L+14` and the sample base `sb = smpT+(τ·NC+code)·F`; calls `cdig`, `ctxloop` and
`keyloop` (abstract postconditions) with the output buffer `bf = ws+4qs+8 = ws+h2Q3NUtestWs sites`
(register 21), copies the `cnt` result cells to `a` and returns `cnt`.
Registers `0..9` the arguments, `10 F, 11 L, 12 NC, 13 keys, 14 dsc, 15 kp0, 16 τ, 17 code,
18 cw, 19 sb, 20 call result`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp

noncomputable section

def nsrRecPre : List Sm :=
  [.ld 10 (v 0 +' k 1), .ld 11 (v 0 +' k 2), .ld 12 (v 0 +' k 4),
   .ld 13 (v 2 +' k 2), .ld 14 (v 2 +' k 3), .ld 15 (v 2 +' k 4),
   .ld 16 (v 14), .ld 17 (v 14 +' k 1),
   .set 18 ((v 11 *' k 3) +' k 14),
   .set 19 (v 1 +' (((v 16 *' v 12) +' v 17) *' v 10)),
   .set 21 (v 8 +' ((v 7 *' k 4) +' k 8))]

def nsrRecBody (acd acx akl : ℕ) : Stmt :=
  smStmt nsrRecPre ;;
  (.call acd [v 0, v 16, v 17, v 3] 20 ;;
  (.call acx [v 0, v 16, v 17, v 3, v 4, v 5, v 10, v 18] 20 ;;
  (.call akl [v 4, v 6, v 19, v 14, v 15, v 8, v 10, v 18, v 7, v 13, v 21] 20 ;;
  (h2q3sCopy 21 9 20 22 ;;
  .set 0 (v 20)))))

/-- A cell read at the start: value, in range, live. -/
def NsrLd0 (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (b : ℕ) (w : ℕ) : Prop :=
  μ b = (w : ℤ) ∧ b < lim.space ∧ (b : ℤ) ∈ r

/-- The dummy call environment (the prefix has no calls). -/
def nsrEnv0 : SmEnv := ⟨fun _ _ _ => 0, fun _ _ μ => μ, fun _ _ r => r, fun _ _ => 0⟩

theorem nsr_frame_nat (l : List ℕ) (i : ℕ) : frame (l.map (fun z : ℕ => (z : ℤ))) i = ((l.getD i 0 : ℕ) : ℤ) := by
  simp [frame, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp

theorem nsr_rec_meets {lim : Limits} {P : Program} {d acd acx akl pr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT rp dg us sc qa0 qs ws a F L NC keys dsc kp0 τ code : ℕ} {Tcd Tcx Tkl T : ℕ}
    {Pcd Pcx : (ℕ → ℤ) → Set ℤ → Prop} {Pkl : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pr]? = some (nsrRecBody acd acx akl))
    (lF : NsrLd0 lim μ r (g+1) F) (lL : NsrLd0 lim μ r (g+2) L) (lN : NsrLd0 lim μ r (g+4) NC)
    (lk : NsrLd0 lim μ r (rp+2) keys) (lD : NsrLd0 lim μ r (rp+3) dsc) (lP : NsrLd0 lim μ r (rp+4) kp0)
    (lt : NsrLd0 lim μ r dsc τ) (lc : NsrLd0 lim μ r (dsc+1) code)
    (hL : 3*L+14 ≤ lim.space) (hsb : smpT+(τ*NC+code)*F ≤ lim.space)
    (hτ : τ*NC+code ≤ lim.space) (hτ2 : τ*NC ≤ lim.space)
    (hargs : g ≤ lim.space ∧ smpT ≤ lim.space ∧ rp ≤ lim.space)
    (hcd : ∀ r1, r ⊆ r1 → IMeets lim P acd (d+1) [(g : ℤ), τ, code, dg] μ r1 Tcd
      (fun _ μ1 r2 => Pcd μ1 r2))
    (hcx : ∀ μ1 r1, Pcd μ1 r1 → IMeets lim P acx (d+1)
      [(g : ℤ), τ, code, dg, us, sc, F, ((3*L+14 : ℕ) : ℤ)] μ1 r1 Tcx (fun _ μ2 r2 => Pcx μ2 r2))
    (hkl : ∀ μ2 r2, Pcx μ2 r2 → IMeets lim P akl (d+1)
      [(us : ℤ), qa0, ((smpT+(τ*NC+code)*F : ℕ) : ℤ), dsc, kp0, ws, F, ((3*L+14 : ℕ) : ℤ), qs, keys,
        ((ws+(qs*4+8) : ℕ) : ℤ)]
      μ2 r2 Tkl Pkl)
    (hbf : ws+(qs*4+8) ≤ lim.space)
    (hbr : ∀ ret μ2 r2, Pkl ret μ2 r2 → ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ keys ∧ a+cnt ≤ ws+(qs*4+8) ∧
      ws+(qs*4+8)+cnt ≤ lim.space ∧ ∀ j < cnt, ((ws+(qs*4+8)+j : ℕ) : ℤ) ∈ r2)
    (hT : Tcd+Tcx+Tkl+40*keys+300 ≤ T) :
    IMeets lim P pr d [(g : ℤ), smpT, rp, dg, us, sc, qa0, qs, ws, a] μ r T
      (fun ret μ' r' => ∃ (μ2 : ℕ → ℤ) (r2 : Set ℤ) (cnt : ℕ), Pkl ret μ2 r2 ∧ ret = (cnt : ℤ) ∧
        (∀ j < cnt, μ' (a+j) = μ2 (ws+(qs*4+8)+j)) ∧ (∀ z, (z < a ∨ a+cnt ≤ z) → μ' z = μ2 z) ∧
        r2 ⊆ r' ∧ ∀ j < cnt, ((a+j : ℕ) : ℤ) ∈ r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  set B : ℕ := lim.word.toNat with hBdef
  have hB : (B : ℤ) = lim.word := by rw [hBdef, Int.toNat_of_nonneg (by omega)]
  set vl : List ℕ := [g, smpT, rp, dg, us, sc, qa0, qs, ws, a] with hvl
  set s0 : SlSt := ⟨fun i => vl.getD i 0, μ, r⟩ with hs0
  have hfr : (⟨frame (vl.map (fun z : ℕ => (z : ℤ))), μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact ⟨funext fun i => nsr_frame_nat vl i, rfl⟩
  have hB' : ∀ y : ℕ, y ≤ lim.space → y ≤ B := fun y hy => by omega
  have rF : (g : ℤ)+1 ∈ r := by exact_mod_cast lF.2.2
  have rL : (g : ℤ)+2 ∈ r := by exact_mod_cast lL.2.2
  have rN : (g : ℤ)+4 ∈ r := by exact_mod_cast lN.2.2
  have rk : (rp : ℤ)+2 ∈ r := by exact_mod_cast lk.2.2
  have rD : (rp : ℤ)+3 ∈ r := by exact_mod_cast lD.2.2
  have rP : (rp : ℤ)+4 ∈ r := by exact_mod_cast lP.2.2
  have rt : (dsc : ℤ) ∈ r := by exact_mod_cast lt.2.2
  have rc : (dsc : ℤ)+1 ∈ r := by exact_mod_cast lc.2.2
  have hok : smOk nsrEnv0 lim P d B nsrRecPre s0 := by
    simp [smOk, Sm.ok, nsrRecPre, Sm.step, slEv, slRok, hs0, hvl, Function.update_apply,
      lF.1, lL.1, lN.1, lk.1, lD.1, lP.1, lt.1, lc.1, Int.toNat_natCast, rF, rL, rN, rk, rD, rP, rt, rc]
    have := lF.2.1; have := lL.2.1; have := lN.2.1; have := lk.2.1; have := lD.2.1
    have := lP.2.1; have := lt.2.1; have := lc.2.1
    have hsb' : (τ*NC+code)*F ≤ lim.space := le_trans (Nat.le_add_left _ _) hsb
    and_intros <;> first | omega | (apply hB'; omega)

  have hall : ∀ y, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  refine IMeets.of_body hP ?_
  have hvv : [(g : ℤ), smpT, rp, dg, us, sc, qa0, qs, ws, a] = vl.map (fun z : ℕ => (z : ℤ)) := by
    simp [hvl]
  rw [hvv, hfr]
  unfold nsrRecBody
  have hcost : smCost nsrEnv0 nsrRecPre s0 ≤ 200 := by
    simp [smCost, Sm.cost, nsrRecPre, Expr.cost, Sm.step]
  refine IEnds.thenI (smCost nsrEnv0 nsrRecPre s0)
    (smIEnds nsrEnv0 (by rw [hB]) nsrRecPre s0 r subset_rfl hok) (by omega) ?_
  rintro σ1 r1 ⟨hσ1, hr1⟩
  set s1 := smRun nsrEnv0 nsrRecPre s0 with hs1
  have L1 : ∀ i, σ1.loc i = ((s1.ρ i : ℕ) : ℤ) := fun i => by rw [hσ1]; rfl
  have hm1 : σ1.mem = μ := by
    rw [hσ1]; simp [SlSt.σ, hs1, smRun, nsrRecPre, Sm.step, hs0]
  have hrr : r ⊆ r1 := by
    have : s1.r = r := by simp [hs1, smRun, nsrRecPre, Sm.step, hs0]
    rw [← this]; exact hr1
  have SP : ∀ {i v : ℕ}, (s1.ρ i = v) → σ1.loc i = (v : ℤ) := fun h => by rw [L1, h]
  have g0 : s1.ρ 0 = g := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g1 : s1.ρ 1 = smpT := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g3 : s1.ρ 3 = dg := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g4 : s1.ρ 4 = us := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g5 : s1.ρ 5 = sc := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g6 : s1.ρ 6 = qa0 := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g7 : s1.ρ 7 = qs := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g8 : s1.ρ 8 = ws := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g9 : s1.ρ 9 = a := by simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply]
  have g10 : s1.ρ 10 = F := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lF.1, Int.toNat_natCast]
  have g13 : s1.ρ 13 = keys := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lk.1, Int.toNat_natCast]
  have g14 : s1.ρ 14 = dsc := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, Int.toNat_natCast]
  have g15 : s1.ρ 15 = kp0 := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lP.1, Int.toNat_natCast]
  have g16 : s1.ρ 16 = τ := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lt.1, Int.toNat_natCast]
  have g17 : s1.ρ 17 = code := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lc.1, Int.toNat_natCast]
  have g18 : s1.ρ 18 = 3*L+14 := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lL.1, Int.toNat_natCast]
    ring
  have g21 : s1.ρ 21 = ws+(qs*4+8) := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lL.1, lF.1, Int.toNat_natCast]
  have g19 : s1.ρ 19 = smpT+(τ*NC+code)*F := by
    simp [hs1, smRun, nsrRecPre, Sm.step, slEv, hs0, hvl, Function.update_apply, lD.1, lt.1, lc.1, lN.1, lF.1,
      Int.toNat_natCast]
  have V : ∀ (σk : State), (∀ i, i ≠ 20 → σk.loc i = σ1.loc i) → ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 →
      σk.loc i = (v : ℤ) := fun σk h i v hv hi => by rw [h i hi]; exact SP hv
  have hcd1 : IMeets lim P acd (d+1) [(g : ℤ), τ, code, dg] σ1.mem r1 Tcd (fun _ μ1 r2 => Pcd μ1 r2) := by
    rw [hm1]; exact hcd r1 hrr
  refine IEnds.callI hcd1 (.cons (IPR.var (SP g0)) (.cons (IPR.var (SP g16)) (.cons (IPR.var (SP g17))
    (.cons (IPR.var (SP g3)) .nil)))) hd (by simp [Expr.cost]; omega)
    fun ret μ1 r2 hR σ2 h2 hoth2 hm2 => ?_
  have V2 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ2.loc i = (v : ℤ) := fun h hi => V σ2 hoth2 h hi
  have hcx1 : IMeets lim P acx (d+1) [(g : ℤ), τ, code, dg, us, sc, F, ((3*L+14 : ℕ) : ℤ)] σ2.mem r2 Tcx
      (fun _ μ2 r3 => Pcx μ2 r3) := by rw [hm2]; exact hcx μ1 r2 hR
  refine IEnds.callI hcx1 (.cons (IPR.var (V2 g0 (by omega))) (.cons (IPR.var (V2 g16 (by omega)))
    (.cons (IPR.var (V2 g17 (by omega))) (.cons (IPR.var (V2 g3 (by omega))) (.cons (IPR.var (V2 g4 (by omega)))
    (.cons (IPR.var (V2 g5 (by omega))) (.cons (IPR.var (V2 g10 (by omega))) (.cons (IPR.var (V2 g18 (by omega)))
    .nil))))))))
    hd (by simp [Expr.cost]; omega) fun ret' μ2 r3 hR2 σ3 h3 hoth3 hm3 => ?_
  have V3 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ3.loc i = (v : ℤ) := fun h hi =>
    V σ3 (fun i hi => (hoth3 i hi).trans (hoth2 i hi)) h hi
  have hkl1 : IMeets lim P akl (d+1)
      [(us : ℤ), qa0, ((smpT+(τ*NC+code)*F : ℕ) : ℤ), dsc, kp0, ws, F, ((3*L+14 : ℕ) : ℤ), qs, keys,
        ((ws+(qs*4+8) : ℕ) : ℤ)]
      σ3.mem r3 Tkl Pkl := by rw [hm3]; exact hkl μ2 r3 hR2
  refine IEnds.callI hkl1 (.cons (IPR.var (V3 g4 (by omega))) (.cons (IPR.var (V3 g6 (by omega)))
    (.cons (IPR.var (V3 g19 (by omega))) (.cons (IPR.var (V3 g14 (by omega))) (.cons (IPR.var (V3 g15 (by omega)))
    (.cons (IPR.var (V3 g8 (by omega))) (.cons (IPR.var (V3 g10 (by omega))) (.cons (IPR.var (V3 g18 (by omega)))
    (.cons (IPR.var (V3 g7 (by omega))) (.cons (IPR.var (V3 g13 (by omega))) (.cons (IPR.var (V3 g21 (by omega)))
    .nil))))))))))) hd (by simp [Expr.cost]; omega) fun ret'' μ3 r4 hR3 σ4 h4 hoth4 hm4 => ?_
  obtain ⟨cnt, hret, hck, hac, hbc, hlv⟩ := hbr ret'' μ3 r4 hR3
  have V4 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 20 → σ4.loc i = (v : ℤ) := fun h hi =>
    V σ4 (fun i hi => (hoth4 i hi).trans ((hoth3 i hi).trans (hoth2 i hi))) h hi
  have l20 : σ4.loc 20 = (cnt : ℤ) := by rw [h4, hret]
  have hcp := h2q3s_copy (lim := lim) (P := P) (d := d+0) (σ := σ4) (r := r4) (sr := 21) (dr := 9)
    (nr := 20) (jr := 22) (S := ws+(qs*4+8)) (D := a) (n := cnt) hS (V4 g21 (by omega))
    (V4 g9 (by omega)) l20 (by omega) (by omega) (by omega)
    (fun j hj => ⟨by omega, hlv j hj⟩) (Or.inr (by omega)) (by omega)
  refine IEnds.thenI (40*cnt+20) hcp (by simp [Expr.cost]; omega) ?_
  rintro σ5 r5 ⟨hl5, hmem5, hout5, hr5, hlv5⟩
  refine IEnds.setL (IPR.var ((hl5 20 (by omega)).trans l20)) (by simp [Expr.cost] <;> omega)
    fun σ6 h6 hoth6 hm6 => ?_
  rw [h6]
  refine ⟨μ3, r4, cnt, hret ▸ hR3, rfl, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [hm6, hmem5 j hj, hm4]
  · intro z hz; rw [hm6, hout5 z hz, hm4]
  · exact hr5
  · intro j hj; exact hlv5 j hj

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record loop (definitions)

`for t < len`: read the record number `s = M[rPtr+t]`, `rp = grp+5s`; call `rec` (abstract
postcondition `Rt`: the selected list of record `t`, at the current list pointer `a`); write
`[a, cnt]` at `aPtr+2t`; `a := a+cnt`. Registers: `0 g, 1 smpT, 2 grp, 3 dg, 4 us, 5 sc, 6 qa0,
7 qs, 8 ws, 9 aPtr, 10 a, 11 rPtr, 12 len`, `13 t, 14 s, 15 rp, 16 cnt, 17 ta`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrRowIter (ar : ℕ) : Stmt :=
  .set 14 (M (v 11 +' v 13)) ;; (.set 15 (v 2 +' (v 14 *' k 5)) ;;
  (.call ar [v 0, v 1, v 15, v 3, v 4, v 5, v 6, v 7, v 8, v 10] 16 ;;
  (.set 17 (v 9 +' (v 13 +' v 13)) ;;
  (.store (v 17) (v 10) ;; (.store (v 17 +' k 1) (v 16) ;; .set 10 (v 10 +' v 16))))))

def nsrRowBody (ar : ℕ) : Stmt := Stmt.for 13 (v 12) (nsrRowIter ar)

/-- The list offset of record `t`. -/
def nsrOff (a0 : ℕ) (cs : List ℕ) (t : ℕ) : ℕ := a0 + (cs.take t).sum

/-- The unchanged region of the row loop. -/
def NsrR0 (aPtr len a0 hiC w WS : ℕ) (b : ℕ) : Prop :=
  Outside aPtr (2*len) b ∧ Outside a0 (hiC-a0) b ∧ Outside w WS b

/-- The hypotheses of the record loop. -/
structure NsrRowH (lim : Limits) (P : Program) (d ar : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ) (sT kc Tr : ℕ → ℕ)
    (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop) : Prop where
  std : Std lim
  hd : d < lim.depth
  hsz : aPtr+2*len ≤ lim.space ∧ rPtr+len ≤ lim.space ∧ len ≤ lim.space ∧ hiC ≤ lim.space
  hord : aPtr+2*len ≤ a0 ∧ a0+(∑ t ∈ Finset.range len, kc t) ≤ hiC ∧ hiC ≤ w
  hrp : ∀ t < len, grp+sT t*5 ≤ lim.space
  hs : ∀ t < len, μ (rPtr+t) = (sT t : ℤ) ∧ rPtr+t < lim.space ∧ ((rPtr+t : ℕ) : ℤ) ∈ r ∧
    NsrR0 aPtr len a0 hiC w WS (rPtr+t)
  hrec : ∀ t < len, ∀ a1 : ℕ, a0 ≤ a1 → a1+kc t ≤ hiC → ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
    SameOn (NsrR0 aPtr len a0 hiC w WS) μ μ' → r ⊆ r' →
    IMeets lim P ar (d+1) [(g : ℤ), smpT, ((grp+sT t*5 : ℕ) : ℤ), dg, us, sc, qa0, qs, ws, a1] μ' r'
      (Tr t) (fun ret μ'' r'' => ∃ cnt : ℕ, ret = (cnt : ℤ) ∧ cnt ≤ kc t ∧ Rt t a1 cnt μ'' r'' ∧
        SameOn (fun b => Outside w WS b ∧ Outside a1 cnt b) μ' μ'' ∧ r' ⊆ r'')
  hstab : ∀ t a1 cnt (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Rt t a1 cnt μ1 r1 →
    SameOn (fun b => ¬ Outside a1 cnt b) μ1 μ2 → r1 ⊆ r2 → Rt t a1 cnt μ2 r2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of the record loop
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The loop invariant of the record loop. -/
def NsrRowInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ)
    (aPtr len a0 hiC w WS : ℕ) (kc : ℕ → ℕ) (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop)
    (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 13 → i ≠ 10 → σ.loc i = frame vals i) ∧
  ∃ cs : List ℕ, cs.length = j ∧ σ.loc 10 = ((a0+cs.sum : ℕ) : ℤ) ∧
    (∀ t < j, cs.getD t 0 ≤ kc t) ∧ cs.sum ≤ ∑ t ∈ Finset.range j, kc t ∧
    SameOn (NsrR0 aPtr len a0 hiC w WS) μ σ.mem ∧ r ⊆ r1 ∧
    ∀ t < j, σ.mem (aPtr+2*t) = (nsrOff a0 cs t : ℤ) ∧ σ.mem (aPtr+2*t+1) = (cs.getD t 0 : ℤ) ∧
      ((aPtr+2*t : ℕ) : ℤ) ∈ r1 ∧ ((aPtr+2*t+1 : ℕ) : ℤ) ∈ r1 ∧
      Rt t (nsrOff a0 cs t) (cs.getD t 0) σ.mem r1

theorem nsr_off_append (a0 : ℕ) (cs : List ℕ) (c t : ℕ) (ht : t ≤ cs.length) :
    nsrOff a0 (cs ++ [c]) t = nsrOff a0 cs t := by
  unfold nsrOff; rw [List.take_append_of_le_length ht]

theorem nsr_getD_append (cs : List ℕ) (c t : ℕ) (ht : t < cs.length) :
    (cs ++ [c]).getD t 0 = cs.getD t 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left ht]

theorem nsr_getD_last (cs : List ℕ) (c : ℕ) : (cs ++ [c]).getD cs.length 0 = c := by
  simp [List.getD_eq_getElem?_getD]

theorem nsr_off_le (a0 : ℕ) (cs : List ℕ) (t : ℕ) (ht : t < cs.length) :
    nsrOff a0 cs t + cs.getD t 0 ≤ a0 + cs.sum := by
  unfold nsrOff
  have h1 : (cs.take (t+1)).sum = (cs.take t).sum + cs.getD t 0 := by
    rw [List.sum_take_succ _ _ ht]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  have h2 : (cs.take (t+1)).sum ≤ cs.sum := by
    conv_rhs => rw [← List.take_append_drop (t+1) cs]
    rw [List.sum_append]; omega
  omega

theorem nsr_off_len (a0 : ℕ) (cs : List ℕ) : nsrOff a0 cs cs.length = a0 + cs.sum := by
  simp [nsrOff]

theorem nsr_row_iter {lim : Limits} {P : Program} {d ar : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    {vals : List ℤ} (hvals : vals = [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len])
    {j : ℕ} (hjl : j < len) {σ : State} {r1 : Set ℤ} (hj : σ.loc 13 = j)
    (hI : NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt j σ r1) :
    IEnds lim P d (nsrRowIter ar) σ r1 (Tr j+150) fun σ' r' =>
      σ'.loc 13 = j ∧ NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt (j+1)
        { σ' with loc := Function.update σ'.loc 13 ((j : ℤ)+1) } r' := by
  obtain ⟨hreg, cs, hcl, h10, hcs, hsum, hso, hr, htab⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hA, hR, hL, hHi⟩ := H.hsz
  obtain ⟨ho1, ho2, ho3⟩ := H.hord
  have lv : ∀ (i : ℕ) (hi : i < 13) (hi' : i ≠ 10) (z : ℤ), frame vals i = z → σ.loc i = z :=
    fun i hi hi' z hz => by rw [hreg i hi hi', hz]
  have l2 := lv 2 (by omega) (by omega) grp (by rw [hvals]; simp [frame])
  have l11 := lv 11 (by omega) (by omega) rPtr (by rw [hvals]; simp [frame])
  have l9 := lv 9 (by omega) (by omega) aPtr (by rw [hvals]; simp [frame])
  obtain ⟨hm0, hz0, hl0, hR0⟩ := H.hs j hjl
  have hmj : σ.mem (rPtr+j) = (sT j : ℤ) := (hso _ hR0).trans hm0
  unfold nsrRowIter
  have e14 : IPR lim σ r1 (M (v 11 +' v 13)) (sT j : ℤ) :=
    IPR.load (IPR.addN (IPR.var l11) (IPR.var hj) (cS _ (by omega))) hz0 hmj (hr hl0)
  refine IEnds.setI e14 (by simp [Expr.cost]) fun σ1 h14 hoth1 hm1 => ?_
  have hrp := H.hrp j hjl
  have e15 : IPR lim σ1 r1 (v 2 +' (v 14 *' k 5)) ((grp+sT j*5 : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [hoth1 2 (by omega)]; exact l2))
      (IPR.mulN (IPR.var h14) (IPR.const (n := 5) (by omega)) (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e15 (by simp [Expr.cost]) fun σ2 h15 hoth2 hm2 => ?_
  have kk2 : ∀ y, y ≤ 13 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hoth2 y (by omega), hoth1 y (by omega)]
  have lc2 : ∀ (i : ℕ) (hi : i < 13) (hi' : i ≠ 10) (z : ℤ), frame vals i = z → σ2.loc i = z :=
    fun i hi hi' z hz => by rw [kk2 i (by omega)]; exact lv i hi hi' z hz
  have l10 : σ2.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [kk2 10 (by omega)]; exact h10
  have hm2' : σ2.mem = σ.mem := by rw [hm2, hm1]
  have hsj : ∑ t ∈ Finset.range (j+1), kc t ≤ ∑ t ∈ Finset.range len, kc t :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [Finset.sum_range_succ] at hsj
  have hak : a0+cs.sum+kc j ≤ hiC := by omega
  have hp := H.hrec j hjl (a0+cs.sum) (by omega) hak σ2.mem r1 (by rw [hm2']; exact hso) hr
  have hargs : List.Forall₂ (IPR lim σ2 r1) [v 0, v 1, v 15, v 3, v 4, v 5, v 6, v 7, v 8, v 10]
      [(g : ℤ), smpT, ((grp+sT j*5 : ℕ) : ℤ), dg, us, sc, qa0, qs, ws, ((a0+cs.sum : ℕ) : ℤ)] :=
    .cons (IPR.var (lc2 0 (by omega) (by omega) g (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 1 (by omega) (by omega) smpT (by rw [hvals]; simp [frame])))
    (.cons (IPR.var h15)
    (.cons (IPR.var (lc2 3 (by omega) (by omega) dg (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 4 (by omega) (by omega) us (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 5 (by omega) (by omega) sc (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 6 (by omega) (by omega) qa0 (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 7 (by omega) (by omega) qs (by rw [hvals]; simp [frame])))
    (.cons (IPR.var (lc2 8 (by omega) (by omega) ws (by rw [hvals]; simp [frame])))
    (.cons (IPR.var l10) .nil)))))))))
  refine IEnds.callI hp hargs H.hd (by simp [Expr.cost]; omega)
    fun ret μ' r' hR σ3 h16 hoth3 hm3 => ?_
  obtain ⟨cnt, hret, hcnt, hRt, hsm, hrr⟩ := hR
  have kk3 : ∀ y, y ≤ 13 → σ3.loc y = σ.loc y := fun y hy => by
    rw [hoth3 y (by omega)]; exact kk2 y hy
  have l10' : σ3.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [hoth3 10 (by omega)]; exact l10
  have l16 : σ3.loc 16 = (cnt : ℤ) := by rw [h16, hret]
  have l9' : σ3.loc 9 = aPtr := by rw [kk3 9 (by omega)]; exact l9
  have l13' : σ3.loc 13 = j := by rw [kk3 13 (by omega)]; exact hj
  have hta : IPR lim σ3 r' (v 9 +' (v 13 +' v 13)) ((aPtr+(j+j) : ℕ) : ℤ) :=
    IPR.addN (IPR.var l9') (IPR.addN (IPR.var l13') (IPR.var l13') (cS _ (by omega)))
      (cS _ (by omega))
  refine IEnds.setI hta (by simp [Expr.cost] <;> omega) fun σ4 h17 hoth4 hm4 => ?_
  have l10'' : σ4.loc 10 = ((a0+cs.sum : ℕ) : ℤ) := by rw [hoth4 10 (by omega)]; exact l10'
  have l16' : σ4.loc 16 = (cnt : ℤ) := by rw [hoth4 16 (by omega)]; exact l16
  have hlt1 : aPtr+(j+j) < lim.space := by omega
  refine IEnds.storeI (IPR.var h17) (IPR.var l10'') hlt1 (by simp [Expr.cost] <;> omega) fun σ5 h5l h5 h5o => ?_
  have hta5 : IPR lim σ5 (insert ((aPtr+(j+j) : ℕ) : ℤ) r') (v 17 +' k 1) ((aPtr+(j+j)+1 : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [h5l]; exact h17)) (IPR.const (n := 1) (by omega)) (cS _ (by omega))
  have hlt2 : aPtr+(j+j)+1 < lim.space := by omega
  have he6 : IPR lim σ5 (insert ((aPtr+(j+j) : ℕ) : ℤ) r') (v 16) (cnt : ℤ) :=
    IPR.var (by rw [h5l]; exact l16')
  refine IEnds.storeI hta5 he6 hlt2 (by simp [Expr.cost] <;> omega)
    fun σ6 h6l h6 h6o => ?_
  have a10 : IPR lim σ6 (insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r'))
      (v 10 +' v 16) ((a0+cs.sum+cnt : ℕ) : ℤ) :=
    IPR.addN (IPR.var (by rw [h6l, h5l]; exact l10'')) (IPR.var (by rw [h6l, h5l]; exact l16'))
      (cS _ (by omega))
  refine IEnds.setL a10 (by simp [Expr.cost] <;> omega) fun σ7 h7 hoth7 hm7 => ?_
  have hmem7 : ∀ b, b ≠ aPtr+(j+j)+1 → b ≠ aPtr+(j+j) → σ7.mem b = μ' b := fun b h1 h2 => by
    rw [hm7, h6o b h1, h5o b h2, hm4, hm3]
  have hmu : ∀ b, Outside w WS b → Outside (a0+cs.sum) cnt b → μ' b = σ.mem b := fun b h1 h2 =>
    (hsm b ⟨h1, h2⟩).trans (by rw [hm2'])
  have loc7 : ∀ y, y ≠ 10 → y ≠ 17 → σ7.loc y = σ3.loc y := fun y h1 h2 => by
    rw [hoth7 y h1, h6l, h5l, hoth4 y h2]
  have hl7 : σ7.loc 13 = j := by rw [loc7 13 (by omega) (by omega)]; exact l13'
  have hsub : r1 ⊆ insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r') :=
    hrr.trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hsub' : r' ⊆ insert ((aPtr+(j+j)+1 : ℕ) : ℤ) (insert ((aPtr+(j+j) : ℕ) : ℤ) r') :=
    (Set.subset_insert _ _).trans (Set.subset_insert _ _)
  refine ⟨hl7, fun i hi hi' => ?_, cs ++ [cnt], by simp [hcl], ?_, ?_, ?_, ?_, hr.trans hsub, ?_⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 13)]
    rw [loc7 i hi' (by omega), kk3 i (by omega)]; exact hreg i hi hi'
  · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 13)]
    rw [h7]; simp; ring
  · intro t ht
    by_cases htj : t < j
    · rw [nsr_getD_append cs cnt t (by omega)]; exact hcs t htj
    · have : t = j := by omega
      subst this; rw [← hcl, nsr_getD_last]; rw [hcl]; exact hcnt
  · simp [Finset.sum_range_succ]; omega
  · intro b hb
    simp only []
    have hb1 : b ≠ aPtr+(j+j)+1 := by rcases hb.1 with h | h <;> omega
    have hb2 : b ≠ aPtr+(j+j) := by rcases hb.1 with h | h <;> omega
    rw [hmem7 b hb1 hb2]
    have hb3 : Outside (a0+cs.sum) cnt b := by
      rcases hb.2.1 with h | h
      · left; omega
      · right; omega
    rw [hmu b hb.2.2 hb3]; exact hso b hb
  · intro t ht
    by_cases htj : t < j
    · obtain ⟨e1, e2, e3, e4, e5⟩ := htab t htj
      have hoff : nsrOff a0 (cs ++ [cnt]) t = nsrOff a0 cs t := nsr_off_append a0 cs cnt t (by omega)
      have hg : (cs ++ [cnt]).getD t 0 = cs.getD t 0 := nsr_getD_append cs cnt t (by omega)
      rw [hoff, hg]
      have b1 : aPtr+2*t ≠ aPtr+(j+j)+1 := by omega
      have b2 : aPtr+2*t ≠ aPtr+(j+j) := by omega
      have b3 : aPtr+2*t+1 ≠ aPtr+(j+j)+1 := by omega
      have b4 : aPtr+2*t+1 ≠ aPtr+(j+j) := by omega
      refine ⟨?_, ?_, hsub ?_, hsub ?_, ?_⟩
      · show σ7.mem (aPtr+2*t) = _
        rw [hmem7 _ b1 b2, hmu _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e1
      · show σ7.mem (aPtr+2*t+1) = _
        rw [hmem7 _ b3 b4, hmu _ (Or.inl (by omega)) (Or.inl (by omega))]; exact e2
      · exact e3
      · exact e4
      · refine H.hstab t (nsrOff a0 cs t) (cs.getD t 0) σ.mem σ7.mem r1 _ e5 ?_ hsub
        intro b hb
        have hb' : ¬ (b < nsrOff a0 cs t ∨ nsrOff a0 cs t + cs.getD t 0 ≤ b) := hb
        push_neg at hb'
        have hle := nsr_off_le a0 cs t (by omega)
        have hge : a0 ≤ nsrOff a0 cs t := by unfold nsrOff; omega
        show σ7.mem b = σ.mem b
        rw [hmem7 b (by omega) (by omega), hmu b (Or.inl (by omega)) (Or.inl (by omega))]
    · have htj' : t = j := by omega
      subst htj'
      have hoffj : nsrOff a0 (cs ++ [cnt]) t = a0+cs.sum := by
        rw [nsr_off_append a0 cs cnt t (by omega), ← hcl, nsr_off_len]
      have hgj : (cs ++ [cnt]).getD t 0 = cnt := by rw [← hcl]; exact nsr_getD_last cs cnt
      have et : aPtr+2*t = aPtr+(t+t) := by ring
      rw [hoffj, hgj]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · show σ7.mem (aPtr+2*t) = _
        rw [hm7, h6o _ (by omega), et, h5]
      · show σ7.mem (aPtr+2*t+1) = _
        rw [hm7, show aPtr+2*t+1 = aPtr+(t+t)+1 by ring, h6]
      · rw [et]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [show aPtr+2*t+1 = aPtr+(t+t)+1 by ring]; exact Set.mem_insert _ _
      · refine H.hstab t (a0+cs.sum) cnt μ' σ7.mem r' _ hRt ?_ hsub'
        intro b hb
        have hb' : ¬ (b < a0+cs.sum ∨ a0+cs.sum+cnt ≤ b) := hb
        push_neg at hb'
        show σ7.mem b = μ' b
        exact hmem7 b (by omega) (by omega)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the record loop as an `IEnds`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- The record loop appends the selected lists and writes the slot table. -/
theorem nsr_row_loop {lim : Limits} {P : Program} {d ar : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    {vals : List ℤ} (hvals : vals = [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len])
    {σ : State} (hσ : ∀ i, i < 13 → σ.loc i = frame vals i) (hm : σ.mem = μ)
    {T : ℕ} (hT : (∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5 ≤ T) :
    IEnds lim P d (nsrRowBody ar) σ r T fun σ' r' =>
      NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt len σ' r' := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hlen : (len : ℤ) ≤ lim.word := cS len H.hsz.2.2.1
  unfold nsrRowBody
  refine IEnds.forVar (NsrRowInv lim vals μ r aPtr len a0 hiC w WS kc Rt) len (fun j => Tr j+150)
    ?_ ?_ ?_ ?_ hlen (by simp [Expr.cost]; omega)
  · refine ⟨fun i hi hi' => ?_, [], rfl, ?_, fun t ht => absurd ht (by omega), by simp,
      fun b _ => by rw [hm], subset_rfl, fun t ht => absurd ht (by omega)⟩
    · simp only [Function.update_apply, if_neg (by omega : i ≠ 13)]; exact hσ i hi
    · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 13)]
      rw [hσ 10 (by omega), hvals]; simp [frame]
  · intro j σ' r' hj hl hI
    exact nsr_row_iter H hvals hj hl hI
  · intro σ' r' _ hI; exact hI
  · intro j σ' r' hj hl hI
    have := hI.1 12 (by omega) (by omega)
    exact IPR.var (by rw [this, hvals]; simp [frame])

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedures `rows` and `row`

`rows(g, smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a, rPtr, len)`: the record loop, returns `a'`.
`row(r1, g, z, aPtr, a, w)`: loads the layout (`r0, rOff, grp, rd, dd, sites, smpT, F, L`, the
record list of `z`), computes the workspace layout, calls `qloop`, then `rows`.
Workspace order: the unit query data `[w, dg)` (`qa0 = w`, `qs = 2·sites` each), the digits
`[dg, us)`, the contexts `[us, sc)`, the `ctx` scratch `[sc, ws)`, the `utest` scratch from `ws`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5 Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp

noncomputable section

def nsrRowsBody (ar : ℕ) : Stmt := nsrRowBody ar ;; .set 0 (v 10)

/-- The result of the record loop: the list end, the lists and the slot table. -/
def NsrRowPost (μ : ℕ → ℤ) (r : Set ℤ) (aPtr len a0 hiC w WS : ℕ) (kc : ℕ → ℕ)
    (Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop) (ret : ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  ∃ cs : List ℕ, cs.length = len ∧ ret = ((a0+cs.sum : ℕ) : ℤ) ∧ (∀ t < len, cs.getD t 0 ≤ kc t) ∧
    cs.sum ≤ ∑ t ∈ Finset.range len, kc t ∧ SameOn (NsrR0 aPtr len a0 hiC w WS) μ μ' ∧ r ⊆ r' ∧
    ∀ t < len, μ' (aPtr+2*t) = (nsrOff a0 cs t : ℤ) ∧ μ' (aPtr+2*t+1) = (cs.getD t 0 : ℤ) ∧
      ((aPtr+2*t : ℕ) : ℤ) ∈ r' ∧ ((aPtr+2*t+1 : ℕ) : ℤ) ∈ r' ∧
      Rt t (nsrOff a0 cs t) (cs.getD t 0) μ' r'

/-- `rows` returns the list end. -/
theorem nsr_rows_meets {lim : Limits} {P : Program} {d ar pb : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC : ℕ} {sT kc Tr : ℕ → ℕ}
    {Rt : ℕ → ℕ → ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    (H : NsrRowH lim P d ar μ r g smpT grp dg us sc qa0 qs ws aPtr a0 rPtr len w WS hiC sT kc Tr Rt)
    (hP : P[pb]? = some (nsrRowsBody ar))
    {T : ℕ} (hT : (∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5+5 ≤ T) :
    IMeets lim P pb d [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len] μ r T
      (NsrRowPost μ r aPtr len a0 hiC w WS kc Rt) := by
  refine IMeets.of_body hP ?_
  unfold nsrRowsBody
  refine IEnds.thenI ((∑ j ∈ Finset.range len, (1+(Tr j+150)+7))+1+5)
    (Q₁ := fun σ' r' => NsrRowInv lim [(g : ℤ), smpT, grp, dg, us, sc, qa0, qs, ws, aPtr, a0, rPtr, len]
      μ r aPtr len a0 hiC w WS kc Rt len σ' r')
    (nsr_row_loop H rfl (fun i hi => rfl) rfl (by omega)) (by omega) ?_
  rintro σ2 r2 ⟨hreg, cs, hcl, h10, hcs, hsum, hso, hr, htab⟩
  refine IEnds.setL (IPR.var h10) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
  refine ⟨cs, hcl, h3, hcs, hsum, ?_, hr, ?_⟩
  · rw [hm3]; exact hso
  · rw [hm3]; exact htab

def nsrRowPre : List Sm :=
  [.ld 6 (v 0 +' k 1), .ld 7 (v 0 +' k 4), .ld 8 (v 0 +' k 5),
   .ld 9 (v 6 +' k 1), .ld 10 (v 9 +' k 2), .ld 11 (v 10),
   .ld 12 (v 6 +' k 6), .ld 13 (v 1 +' k 1), .ld 14 (v 1 +' k 2),
   .ld 15 (v 7 +' (v 2 +' v 2)), .ld 16 ((v 7 +' (v 2 +' v 2)) +' k 1),
   .set 17 (v 11 +' v 11), .set 18 (v 5 +' (v 13 *' v 17)),
   .set 19 (v 18 +' (v 13 *' (v 14 +' k 1))),
   .set 20 ((v 14 *' k 3) +' k 14), .set 21 (v 19 +' (v 13 *' v 20)),
   .set 22 (v 21 +' ((v 11 +' v 14) +' k 8))]

def nsrRowBodyA (aq ab : ℕ) : Stmt :=
  smStmt nsrRowPre ;;
  (.call aq [v 0, v 2, v 5, v 17, v 13] 23 ;;
  (.call ab [v 1, v 12, v 8, v 18, v 19, v 21, v 5, v 17, v 22, v 3, v 4, v 15, v 16] 23 ;;
  .set 0 (v 23)))

theorem nsr_row_meets {lim : Limits} {P : Program} {d aq ab pa : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r1 g z aPtr a w r0 rOff grp rd dd sites smpT F L rPtr len : ℕ} {Tq TB T : ℕ}
    {Pq : (ℕ → ℤ) → Set ℤ → Prop} {Pb : ℤ → (ℕ → ℤ) → Set ℤ → Prop}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pa]? = some (nsrRowBodyA aq ab))
    (l1 : NsrLd0 lim μ r (r1+1) r0) (l2 : NsrLd0 lim μ r (r1+4) rOff) (l3 : NsrLd0 lim μ r (r1+5) grp)
    (l4 : NsrLd0 lim μ r (r0+1) rd) (l5 : NsrLd0 lim μ r (rd+2) dd) (l6 : NsrLd0 lim μ r dd sites)
    (l7 : NsrLd0 lim μ r (r0+6) smpT) (l8 : NsrLd0 lim μ r (g+1) F) (l9 : NsrLd0 lim μ r (g+2) L)
    (l10 : NsrLd0 lim μ r (rOff+(z+z)) rPtr) (l11 : NsrLd0 lim μ r (rOff+(z+z)+1) len)
    (hss : sites+sites ≤ lim.space) (hLs : L*3+14 ≤ lim.space)
    (hws : w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) ≤ lim.space)
    (hq : ∀ r1', r ⊆ r1' → IMeets lim P aq (d+1) [(r1 : ℤ), z, w, ((sites+sites : ℕ) : ℤ), F] μ r1' Tq
      (fun _ μ1 r2 => Pq μ1 r2))
    (hB : ∀ μ1 r2, Pq μ1 r2 → IMeets lim P ab (d+1)
      [(g : ℤ), smpT, grp, ((w + F*(sites+sites) : ℕ) : ℤ), ((w + F*(sites+sites) + F*(L+1) : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) : ℕ) : ℤ), w, ((sites+sites : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) : ℕ) : ℤ), aPtr, a, rPtr, len]
      μ1 r2 TB Pb)
    (hT : Tq+TB+300 ≤ T) :
    IMeets lim P pa d [(r1 : ℤ), g, z, aPtr, a, w] μ r T (fun ret μ' r' => Pb ret μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  set B : ℕ := lim.word.toNat with hBdef
  have hB' : (B : ℤ) = lim.word := by rw [hBdef, Int.toNat_of_nonneg (by omega)]
  set vl : List ℕ := [r1, g, z, aPtr, a, w] with hvl
  set s0 : SlSt := ⟨fun i => vl.getD i 0, μ, r⟩ with hs0
  have hfr : (⟨frame (vl.map (fun z : ℕ => (z : ℤ))), μ⟩ : State) = s0.σ := by
    simp only [SlSt.σ, State.mk.injEq, and_true]
    exact ⟨funext fun i => nsr_frame_nat vl i, rfl⟩
  have hBy : ∀ y : ℕ, y ≤ lim.space → y ≤ B := fun y hy => by omega
  have m1 : (r1 : ℤ)+1 ∈ r := by exact_mod_cast l1.2.2
  have m2 : (r1 : ℤ)+4 ∈ r := by exact_mod_cast l2.2.2
  have m3 : (r1 : ℤ)+5 ∈ r := by exact_mod_cast l3.2.2
  have m4 : (r0 : ℤ)+1 ∈ r := by exact_mod_cast l4.2.2
  have m5 : (rd : ℤ)+2 ∈ r := by exact_mod_cast l5.2.2
  have m6 : (dd : ℤ) ∈ r := by exact_mod_cast l6.2.2
  have m7 : (r0 : ℤ)+6 ∈ r := by exact_mod_cast l7.2.2
  have m8 : (g : ℤ)+1 ∈ r := by exact_mod_cast l8.2.2
  have m9 : (g : ℤ)+2 ∈ r := by exact_mod_cast l9.2.2
  have m10 : (rOff : ℤ)+((z : ℤ)+z) ∈ r := by have := l10.2.2; push_cast at this; exact this
  have m11 : (rOff : ℤ)+((z : ℤ)+z)+1 ∈ r := by have := l11.2.2; push_cast at this; exact this
  have hok : smOk nsrEnv0 lim P d B nsrRowPre s0 := by
    simp [smOk, Sm.ok, nsrRowPre, Sm.step, slEv, slRok, hs0, hvl, Function.update_apply,
      l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast,
      m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11]
    have := l1.2.1; have := l2.2.1; have := l3.2.1; have := l4.2.1; have := l5.2.1; have := l6.2.1
    have := l7.2.1; have := l8.2.1; have := l9.2.1; have := l10.2.1; have := l11.2.1
    and_intros <;> first | omega | (apply hBy; omega)
  have hall : ∀ y, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy => le_trans (by exact_mod_cast hy) hsw
  refine IMeets.of_body hP ?_
  have hvv : [(r1 : ℤ), g, z, aPtr, a, w] = vl.map (fun z : ℕ => (z : ℤ)) := by simp [hvl]
  rw [hvv, hfr]
  unfold nsrRowBodyA
  have hcost : smCost nsrEnv0 nsrRowPre s0 ≤ 250 := by
    simp [smCost, Sm.cost, nsrRowPre, Expr.cost, Sm.step]
  refine IEnds.thenI (smCost nsrEnv0 nsrRowPre s0)
    (smIEnds nsrEnv0 (by rw [hB']) nsrRowPre s0 r subset_rfl hok) (by omega) ?_
  rintro σ1 r1' ⟨hσ1, hr1⟩
  set s1 := smRun nsrEnv0 nsrRowPre s0 with hs1
  have L1 : ∀ i, σ1.loc i = ((s1.ρ i : ℕ) : ℤ) := fun i => by rw [hσ1]; rfl
  have hm1 : σ1.mem = μ := by
    rw [hσ1]; simp [SlSt.σ, hs1, smRun, nsrRowPre, Sm.step, hs0]
  have hrr : r ⊆ r1' := by
    have : s1.r = r := by simp [hs1, smRun, nsrRowPre, Sm.step, hs0]
    rw [← this]; exact hr1
  have SP : ∀ {i v : ℕ}, (s1.ρ i = v) → σ1.loc i = (v : ℤ) := fun h => by rw [L1, h]
  have g0 : s1.ρ 0 = r1 := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g1 : s1.ρ 1 = g := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g2 : s1.ρ 2 = z := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g3 : s1.ρ 3 = aPtr := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g4 : s1.ρ 4 = a := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g5 : s1.ρ 5 = w := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g8 : s1.ρ 8 = grp := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g12 : s1.ρ 12 = smpT := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g13 : s1.ρ 13 = F := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g15 : s1.ρ 15 = rPtr := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g16 : s1.ρ 16 = len := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g17 : s1.ρ 17 = sites+sites := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g18 : s1.ρ 18 = w + F*(sites+sites) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g19 : s1.ρ 19 = w + F*(sites+sites) + F*(L+1) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g21 : s1.ρ 21 = w + F*(sites+sites) + F*(L+1) + F*(L*3+14) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have g22 : s1.ρ 22 = w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) := by
    simp [hs1, smRun, nsrRowPre, Sm.step, slEv, hs0, hvl, Function.update_apply, l1.1, l2.1, l3.1, l4.1, l5.1, l6.1, l7.1, l8.1, l9.1, l10.1, l11.1, Int.toNat_natCast]
  have V : ∀ (σk : State), (∀ i, i ≠ 23 → σk.loc i = σ1.loc i) → ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 23 →
      σk.loc i = (v : ℤ) := fun σk h i v hv hi => by rw [h i hi]; exact SP hv
  have hq1 : IMeets lim P aq (d+1) [(r1 : ℤ), z, w, ((sites+sites : ℕ) : ℤ), F] σ1.mem r1'
      Tq (fun _ μ1 r2 => Pq μ1 r2) := by rw [hm1]; exact hq r1' hrr
  refine IEnds.callI hq1 (.cons (IPR.var (SP g0)) (.cons (IPR.var (SP g2)) (.cons (IPR.var (SP g5))
    (.cons (IPR.var (SP g17)) (.cons (IPR.var (SP g13)) .nil))))) hd (by simp [Expr.cost]; omega)
    fun ret μ1 r2 hR σ2 h2 hoth2 hm2 => ?_
  have V2 : ∀ {i v : ℕ}, s1.ρ i = v → i ≠ 23 → σ2.loc i = (v : ℤ) := fun h hi => V σ2 hoth2 h hi
  have hB1 : IMeets lim P ab (d+1)
      [(g : ℤ), smpT, grp, ((w + F*(sites+sites) : ℕ) : ℤ), ((w + F*(sites+sites) + F*(L+1) : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) : ℕ) : ℤ), w, ((sites+sites : ℕ) : ℤ),
       ((w + F*(sites+sites) + F*(L+1) + F*(L*3+14) + ((sites+L)+8) : ℕ) : ℤ), aPtr, a, rPtr, len]
      σ2.mem r2 TB Pb := by rw [hm2]; exact hB μ1 r2 hR
  refine IEnds.callI hB1 (.cons (IPR.var (V2 g1 (by omega))) (.cons (IPR.var (V2 g12 (by omega)))
    (.cons (IPR.var (V2 g8 (by omega))) (.cons (IPR.var (V2 g18 (by omega)))
    (.cons (IPR.var (V2 g19 (by omega))) (.cons (IPR.var (V2 g21 (by omega)))
    (.cons (IPR.var (V2 g5 (by omega))) (.cons (IPR.var (V2 g17 (by omega)))
    (.cons (IPR.var (V2 g22 (by omega))) (.cons (IPR.var (V2 g3 (by omega)))
    (.cons (IPR.var (V2 g4 (by omega))) (.cons (IPR.var (V2 g15 (by omega)))
    (.cons (IPR.var (V2 g16 (by omega))) .nil)))))))))))))
    hd (by simp [Expr.cost]; omega) fun ret' μ2 r3 hR2 σ3 h3 hoth3 hm3 => ?_
  refine IEnds.setL (IPR.var h3) (by simp [Expr.cost]; omega) fun σ4 h4 hoth4 hm4 => ?_
  rw [h4, hm4, hm3]
  exact hR2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `ctxloop`

`ctxloop(g, τ, code, dg, us, sc, F, cw)`: for every unit `f < F` call the samples `ctx`
(absolute entry `ac`) with `u = us+f*cw` and scratch `sc`. The `ctx` calls are the abstract
hypothesis `hC` (instantiated by the row from `H2Q3SClassSpec`). Each call writes only its own
block and `[sc, sc+W)`, and leaves a fact `Qc f` (the context at its block) that persists.
Registers: `0..7` the arguments, `8` the loop variable, `9` the call result.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrCtxArgs : List Expr := [v 0, v 1, v 2, v 8, v 4 +' (v 8 *' v 7), v 5, v 3]

def nsrCtxBody (ac : ℕ) : Stmt :=
  Stmt.for 8 (v 6) (.call ac nsrCtxArgs 9) ;; .set 0 (k 0)

/-- `ctxloop` meets its specification. -/
theorem nsr_ctxloop_meets {lim : Limits} {P : Program} {d ac pc : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {g τ code dg us sc F cw W : ℕ} {Tc : ℕ → ℕ} {Qc : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pc]? = some (nsrCtxBody ac))
    (hg : g ≤ lim.space) (hτ : τ ≤ lim.space) (hcode : (code : ℤ) ≤ lim.word) (hdg : dg ≤ lim.space)
    (hsc : sc ≤ lim.space) (hsz : us+F*cw ≤ lim.space) (hF : F ≤ lim.space) (hcw : cw ≤ lim.space)
    (hC : ∀ f < F, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
      SameOn (fun b => Outside us (f*cw) b ∧ Outside sc W b) μ μ' → r ⊆ r' →
      IMeets lim P ac (d+1) [(g : ℤ), τ, code, f, ((us+f*cw : ℕ) : ℤ), sc, dg] μ' r' (Tc f)
        (fun _ μ'' r'' => SameOn (fun b => Outside (us+f*cw) cw b ∧ Outside sc W b) μ' μ'' ∧
          r' ⊆ r'' ∧ Qc f μ'' r''))
    (hstab : ∀ f j, f < j → j < F → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Qc f μ1 r1 →
      SameOn (fun b => Outside (us+j*cw) cw b ∧ Outside sc W b) μ1 μ2 → r1 ⊆ r2 → Qc f μ2 r2)
    (hT : (∑ f ∈ Finset.range F, (Tc f+40))+20 ≤ T) :
    IMeets lim P pc d [(g : ℤ), τ, code, dg, us, sc, F, cw] μ r T
      (fun _ μ' r' => SameOn (fun b => Outside us (F*cw) b ∧ Outside sc W b) μ μ' ∧ r ⊆ r' ∧
        ∀ f < F, Qc f μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  set vals : List ℤ := [(g : ℤ), τ, code, dg, us, sc, F, cw] with hvals
  refine IMeets.of_body hP ?_
  unfold nsrCtxBody
  refine IEnds.thenI (∑ f ∈ Finset.range F, (Tc f+40)+10)
    (Q₁ := fun σ' r' => σ'.loc 8 = (F : ℤ) ∧ NsrCLInv lim 8 ⟨frame vals, μ⟩
      (fun j b => Outside us (j*cw) b ∧ Outside sc W b)
      (fun f μ'' r'' => Qc f μ'' r'') r F σ' r') ?_ (by omega) ?_
  · refine nsr_callloop (d := d) (as := ac) (fv := 8) (rr := 9) (bnd := 6) (K := 8) (n := F)
      (vs := fun j => [(g : ℤ), τ, code, j, ((us+j*cw : ℕ) : ℤ), sc, dg])
      (Tj := Tc) (Q := Qc) (Fr := fun j b => Outside us (j*cw) b ∧ Outside sc W b) (Out := fun j b => Outside (us+j*cw) cw b ∧ Outside sc W b)
      hd (by omega) (by omega) (by omega) (by omega) (cS F hF) (by simp [vals, frame]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j σ' r1 hj hreg hl
      have lq : ∀ i, i < 8 → ∀ z : ℤ, frame vals i = z → σ'.loc i = z := fun i hi z hz => by
        rw [hreg i hi]; exact hz
      have hjc : j*cw ≤ F*cw := Nat.mul_le_mul_right _ hj.le
      have e5 : IPR lim σ' r1 (v 4 +' (v 8 *' v 7)) ((us+j*cw : ℕ) : ℤ) :=
        IPR.addN (IPR.var (lq 4 (by omega) us (by simp [vals, frame])))
          (IPR.mulN (IPR.var hl) (IPR.var (lq 7 (by omega) cw (by simp [vals, frame])))
            (cS _ (by nlinarith))) (cS _ (by omega))
      exact .cons (IPR.var (lq 0 (by omega) g (by simp [vals, frame])))
        (.cons (IPR.var (lq 1 (by omega) τ (by simp [vals, frame])))
        (.cons (IPR.var (lq 2 (by omega) code (by simp [vals, frame])))
        (.cons (IPR.var hl) (.cons e5
        (.cons (IPR.var (lq 5 (by omega) sc (by simp [vals, frame])))
        (.cons (IPR.var (lq 3 (by omega) dg (by simp [vals, frame]))) .nil))))))
    · intro j hj b hb
      obtain ⟨h1, h2⟩ := hb
      refine ⟨⟨?_, h2⟩, ⟨?_, h2⟩⟩
      · rcases h1 with h | h
        · left; nlinarith
        · right; nlinarith
      · rcases h1 with h | h
        · left; nlinarith
        · right; nlinarith
    · exact fun j hj μ' r' h hr => hC j hj μ' r' h hr
    · exact fun f j hfj hj => hstab f j hfj hj
    · intro σ' r' hl hI; exact ⟨hl, hI⟩
    · have hc : (nsrCtxArgs.map Expr.cost).sum ≤ 30 := by simp [nsrCtxArgs, Expr.cost]
      have : ∑ j ∈ Finset.range F, (1+((nsrCtxArgs.map Expr.cost).sum+2+Tc j)+7) ≤
          ∑ j ∈ Finset.range F, (Tc j+40) :=
        Finset.sum_le_sum fun j _ => by omega
      simp [Expr.cost]; omega
  · intro σ2 r2 ⟨h8, hI⟩
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    obtain ⟨hreg, hso, hr, hq⟩ := hI
    rw [hm3]
    exact ⟨hso, hr, hq⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `qloop`

`qloop(r1, z, qa0, qs, F)`: for every unit `f < F` call `qunit(r1, z, f, qa0+f*qs)` (absolute
entry `aq`, abstract hypothesis `hQ`, instantiated from `H2Q3NQunitSpec`). Each call writes its
own block `[qa0+f*qs, +qs)` and leaves a persistent fact `Qq f`.
Registers: `0..4` the arguments, `5` the loop variable, `6` the call result.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrQArgs : List Expr := [v 0, v 1, v 5, v 2 +' (v 5 *' v 3)]

def nsrQBody (aq : ℕ) : Stmt :=
  Stmt.for 5 (v 4) (.call aq nsrQArgs 6) ;; .set 0 (k 0)

/-- `qloop` meets its specification. -/
theorem nsr_qloop_meets {lim : Limits} {P : Program} {d aq pq : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {r1 z qa0 qs F : ℕ} {Tq : ℕ → ℕ} {Qq : ℕ → (ℕ → ℤ) → Set ℤ → Prop} {T : ℕ}
    (hS : Std lim) (hd : d < lim.depth) (hP : P[pq]? = some (nsrQBody aq))
    (hr1 : r1 ≤ lim.space) (hz : z ≤ lim.space) (hsz : qa0+F*qs ≤ lim.space)
    (hF : F ≤ lim.space) (hqs : qs ≤ lim.space)
    (hQ : ∀ f < F, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
      SameOn (fun b => Outside qa0 (f*qs) b) μ μ' → r ⊆ r' →
      IMeets lim P aq (d+1) [(r1 : ℤ), z, f, ((qa0+f*qs : ℕ) : ℤ)] μ' r' (Tq f)
        (fun _ μ'' r'' => SameOn (fun b => Outside (qa0+f*qs) qs b) μ' μ'' ∧
          r' ⊆ r'' ∧ Qq f μ'' r''))
    (hstab : ∀ f j, f < j → j < F → ∀ (μ1 μ2 : ℕ → ℤ) (r1 r2 : Set ℤ), Qq f μ1 r1 →
      SameOn (fun b => Outside (qa0+j*qs) qs b) μ1 μ2 → r1 ⊆ r2 → Qq f μ2 r2)
    (hT : (∑ f ∈ Finset.range F, (Tq f+40))+20 ≤ T) :
    IMeets lim P pq d [(r1 : ℤ), z, qa0, qs, F] μ r T
      (fun _ μ' r' => SameOn (fun b => Outside qa0 (F*qs) b) μ μ' ∧ r ⊆ r' ∧
        ∀ f < F, Qq f μ' r') := by
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  set vals : List ℤ := [(r1 : ℤ), z, qa0, qs, F] with hvals
  refine IMeets.of_body hP ?_
  unfold nsrQBody
  refine IEnds.thenI (∑ f ∈ Finset.range F, (Tq f+40)+10)
    (Q₁ := fun σ' r' => σ'.loc 5 = (F : ℤ) ∧ NsrCLInv lim 5 ⟨frame vals, μ⟩
      (fun j b => Outside qa0 (j*qs) b) (fun f μ'' r'' => Qq f μ'' r'') r F σ' r') ?_ (by omega) ?_
  · refine nsr_callloop (d := d) (as := aq) (fv := 5) (rr := 6) (bnd := 4) (K := 5) (n := F)
      (vs := fun j => [(r1 : ℤ), z, j, ((qa0+j*qs : ℕ) : ℤ)])
      (Tj := Tq) (Q := Qq) (Fr := fun j b => Outside qa0 (j*qs) b)
      (Out := fun j b => Outside (qa0+j*qs) qs b)
      hd (by omega) (by omega) (by omega) (by omega) (cS F hF) (by simp [vals, frame]) ?_ ?_ ?_ ?_ ?_ ?_
    · intro j σ' r1' hj hreg hl
      have lq : ∀ i, i < 5 → ∀ z : ℤ, frame vals i = z → σ'.loc i = z := fun i hi z hz => by
        rw [hreg i hi]; exact hz
      have hjc : j*qs ≤ F*qs := Nat.mul_le_mul_right _ hj.le
      have e5 : IPR lim σ' r1' (v 2 +' (v 5 *' v 3)) ((qa0+j*qs : ℕ) : ℤ) :=
        IPR.addN (IPR.var (lq 2 (by omega) qa0 (by simp [vals, frame])))
          (IPR.mulN (IPR.var hl) (IPR.var (lq 3 (by omega) qs (by simp [vals, frame])))
            (cS _ (by omega))) (cS _ (by omega))
      exact .cons (IPR.var (lq 0 (by omega) r1 (by simp [vals, frame])))
        (.cons (IPR.var (lq 1 (by omega) z (by simp [vals, frame])))
        (.cons (IPR.var hl) (.cons e5 .nil)))
    · intro j hj b hb
      refine ⟨?_, ?_⟩
      · rcases hb with h | h
        · left; nlinarith
        · right; nlinarith
      · rcases hb with h | h
        · left; nlinarith
        · right; nlinarith
    · exact fun j hj μ' r' h hr => hQ j hj μ' r' h hr
    · exact fun f j hfj hj => hstab f j hfj hj
    · intro σ' r' hl hI; exact ⟨hl, hI⟩
    · have hc : (nsrQArgs.map Expr.cost).sum ≤ 30 := by simp [nsrQArgs, Expr.cost]
      have : ∑ j ∈ Finset.range F, (1+((nsrQArgs.map Expr.cost).sum+2+Tq j)+7) ≤
          ∑ j ∈ Finset.range F, (Tq j+40) :=
        Finset.sum_le_sum fun j _ => by omega
      simp [Expr.cost]; omega
  · intro σ2 r2 ⟨h8, hI⟩
    refine IEnds.setL (IPR.const (n := 0) (by omega)) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    obtain ⟨hreg, hso, hr, hq⟩ := hI
    rw [hm3]
    exact ⟨hso, hr, hq⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the key loop `keyloop`

`keyloop(u0, qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo)`: for every `k < keys` call `slot` (absolute
entry `as`) at `kp0+k*2F`; if it returns `1`, append `k` at `lo+cnt`. Returns `cnt`. The `slot` calls
are the abstract hypothesis `hS`. Registers: `0..10` the arguments, `11 k, 12 cnt, 13 kp, 14 res`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrKlIter (as : ℕ) : Stmt :=
  .set 13 (v 4 +' (v 11 *' (v 6 +' v 6))) ;;
  (.call as [v 0, v 1, v 2, v 3, v 13, v 5, v 6, v 7, v 8] 14 ;;
  .ite (v 14 =' k 1) (.store (v 10 +' v 12) (v 11) ;; .set 12 (v 12 +' k 1)) .skip)

def nsrKlBody (as : ℕ) : Stmt :=
  .set 12 (k 0) ;; (Stmt.for 11 (v 9) (nsrKlIter as) ;; .set 0 (v 12))

open Classical in
/-- The slots that pass, among the first `t`. -/
def nsrSel (Pk : ℕ → Prop) (t : ℕ) : List ℕ := (List.range t).filter (fun k => decide (Pk k))

open Classical in
theorem nsrSel_succ (Pk : ℕ → Prop) (t : ℕ) :
    nsrSel Pk (t+1) = nsrSel Pk t ++ (if Pk t then [t] else []) := by
  unfold nsrSel
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : Pk t <;> simp [h]

theorem nsrSel_len_le (Pk : ℕ → Prop) (t : ℕ) : (nsrSel Pk t).length ≤ t := by
  unfold nsrSel
  exact (List.length_filter_le _ _).trans (by simp)

/-- The hypotheses of `keyloop`. -/
structure NsrKlH (lim : Limits) (P : Program) (d as : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ) (Pk : ℕ → Prop) (Ts : ℕ → ℕ) : Prop where
  std : Std lim
  hd : d < lim.depth
  hsz : lo+keys ≤ lim.space ∧ kp0+keys*(F+F) ≤ lim.space ∧ keys ≤ lim.space ∧ F+F ≤ lim.space
  hdisj : lo+keys ≤ ws ∨ ws+W ≤ lo
  hS : ∀ k < keys, ∀ (μ' : ℕ → ℤ) (r' : Set ℤ),
    SameOn (fun b => Outside ws W b ∧ Outside lo keys b) μ μ' → r ⊆ r' →
    IMeets lim P as (d+1) [(u0 : ℤ), qa0, sb, dsc, ((kp0+k*(F+F) : ℕ) : ℤ), ws, F, cw, qs] μ' r'
      (Ts k) (fun ret μ'' r'' => (ret = 1 ↔ Pk k) ∧ (ret = 0 ∨ ret = 1) ∧
        SameOutside μ' μ'' ws W ∧ r' ⊆ r'')

/-- The loop invariant. -/
def NsrKlInv (lim : Limits) (vals : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) (ws W lo : ℕ)
    (Pk : ℕ → Prop) (j : ℕ) (σ : State) (r1 : Set ℤ) : Prop :=
  (∀ i, i < 11 → σ.loc i = frame vals i) ∧ σ.loc 12 = ((nsrSel Pk j).length : ℤ) ∧
    (∀ (c : ℕ) (h : c < (nsrSel Pk j).length), σ.mem (lo+c) = (((nsrSel Pk j)[c] : ℕ) : ℤ)) ∧
    SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk j).length b) μ σ.mem ∧ r ⊆ r1 ∧
    ∀ c < (nsrSel Pk j).length, ((lo+c : ℕ) : ℤ) ∈ r1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of `keyloop`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_kl_post {lim : Limits} {vals : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {ws W lo : ℕ}
    {Pk : ℕ → Prop} {j : ℕ} {σ' : State} {r' : Set ℤ} (h11 : σ'.loc 11 = j)
    (ha : ∀ i, i < 11 → σ'.loc i = frame vals i) (h12 : σ'.loc 12 = ((nsrSel Pk (j+1)).length : ℤ))
    (hm : ∀ (c : ℕ) (h : c < (nsrSel Pk (j+1)).length),
      σ'.mem (lo+c) = (((nsrSel Pk (j+1))[c] : ℕ) : ℤ))
    (hso : SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk (j+1)).length b) μ σ'.mem)
    (hr : r ⊆ r') (hl : ∀ c < (nsrSel Pk (j+1)).length, ((lo+c : ℕ) : ℤ) ∈ r') :
    σ'.loc 11 = j ∧ NsrKlInv lim vals μ r ws W lo Pk (j+1)
      { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  refine ⟨h11, fun i hi => ?_, ?_, hm, hso, hr, hl⟩
  · simp only [Function.update_apply, if_neg (by omega : i ≠ 11)]; exact ha i hi
  · simp only [Function.update_apply, if_neg (by omega : (12:ℕ) ≠ 11)]; exact h12

theorem nsr_kl_iter {lim : Limits} {P : Program} {d as : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ} {Pk : ℕ → Prop} {Ts : ℕ → ℕ}
    (H : NsrKlH lim P d as μ r u0 qa0 sb dsc kp0 ws F cw qs keys lo W Pk Ts)
    {vals : List ℤ} (hvals : vals = [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo])
    {j : ℕ} (hjk : j < keys) {σ : State} {r1 : Set ℤ} (hj : σ.loc 11 = j)
    (hI : NsrKlInv lim vals μ r ws W lo Pk j σ r1) :
    IEnds lim P d (nsrKlIter as) σ r1 (Ts j+100) fun σ' r' =>
      σ'.loc 11 = j ∧ NsrKlInv lim vals μ r ws W lo Pk (j+1)
        { σ' with loc := Function.update σ'.loc 11 ((j : ℤ)+1) } r' := by
  obtain ⟨hargs, h12, hmem, hso, hr, hlive⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  obtain ⟨hlo, hkp, hkeys, hFF⟩ := H.hsz
  have gl : ∀ i, i < 11 → σ.loc i = frame vals i := hargs
  have lv : ∀ (i : ℕ) (hi : i < 9) (z : ℤ), frame vals i = z → σ.loc i = z := fun i hi z hz => by
    rw [gl i (by omega), hz]
  have hjF : j*(F+F) ≤ keys*(F+F) := Nat.mul_le_mul_right _ hjk.le
  have hjF2 : j*(F+F) + kp0 ≤ lim.space := by omega
  unfold nsrKlIter
  have l4 := lv 4 (by omega) kp0 (by rw [hvals]; simp [frame])
  have l6 := lv 6 (by omega) F (by rw [hvals]; simp [frame])
  have e13 : IPR lim σ r1 (v 4 +' (v 11 *' (v 6 +' v 6))) ((kp0+j*(F+F) : ℕ) : ℤ) :=
    IPR.addN (IPR.var l4) (IPR.mulN (IPR.var hj) (IPR.addN (IPR.var l6) (IPR.var l6) (cS _ (by omega)))
      (cS _ (by omega))) (cS _ (by omega))
  refine IEnds.setI e13 (by simp [Expr.cost]) fun σ1 h13 hoth1 hm1 => ?_
  have hk1 : ∀ i, i < 13 → σ1.loc i = σ.loc i := fun i hi => hoth1 i (by omega)
  have lq : ∀ i, i < 9 → ∀ z : ℤ, frame vals i = z → σ1.loc i = z := fun i hi z hz => by
    rw [hk1 i (by omega)]; exact lv i hi z hz
  have hargs1 : List.Forall₂ (IPR lim σ1 r1) [v 0, v 1, v 2, v 3, v 13, v 5, v 6, v 7, v 8]
      [(u0 : ℤ), qa0, sb, dsc, ((kp0+j*(F+F) : ℕ) : ℤ), ws, F, cw, qs] :=
    .cons (IPR.var (lq 0 (by omega) u0 (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 1 (by omega) qa0 (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 2 (by omega) sb (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 3 (by omega) dsc (by rw [hvals]; simp [frame])))
      (.cons (IPR.var h13)
      (.cons (IPR.var (lq 5 (by omega) ws (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 6 (by omega) F (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 7 (by omega) cw (by rw [hvals]; simp [frame])))
      (.cons (IPR.var (lq 8 (by omega) qs (by rw [hvals]; simp [frame]))) .nil))))))))
  have hso1 : SameOn (fun b => Outside ws W b ∧ Outside lo keys b) μ σ1.mem := by
    intro b hb
    rw [hm1]
    refine hso b ⟨hb.1, ?_⟩
    have := nsrSel_len_le Pk j
    rcases hb.2 with h | h
    · exact Or.inl h
    · right; omega
  have hp1 := H.hS j hjk σ1.mem r1 hso1 hr
  have hlen := nsrSel_len_le Pk j
  have hk0 : (0 : ℤ) ≤ lim.word := by omega
  refine IEnds.callI hp1 hargs1 H.hd (by simp [Expr.cost]; omega)
    fun ret μ' r' hR σ2 h2 hoth2 hm2 => ?_
  obtain ⟨hret, hr01, hso2, hrr⟩ := hR
  have hk2 : ∀ i, i < 13 → σ2.loc i = σ.loc i := fun i hi => by
    rw [hoth2 i (by omega)]; exact hk1 i (by omega)
  have ha2 : ∀ i, i < 11 → σ2.loc i = frame vals i := fun i hi => by rw [hk2 i (by omega)]; exact gl i hi
  have l12 : σ2.loc 12 = ((nsrSel Pk j).length : ℤ) := by rw [hk2 12 (by omega)]; exact h12
  have lm2 : ∀ b, Outside ws W b → σ2.mem b = σ1.mem b := fun b hb => by rw [hm2]; exact hso2 b hb
  have hmem2 : ∀ (c : ℕ) (h : c < (nsrSel Pk j).length), σ2.mem (lo+c) =
      (((nsrSel Pk j)[c] : ℕ) : ℤ) := fun c hc => by
    have hout : Outside ws W (lo+c) := by
      rcases H.hdisj with h | h
      · left; omega
      · right; omega
    rw [lm2 _ hout, hm1]; exact hmem c hc
  have hso2' : SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk j).length b) μ σ2.mem := by
    intro b hb
    rw [lm2 _ hb.1, hm1]; exact hso b hb
  refine IEnds.iteL (t := ret = ((1 : ℕ) : ℤ)) (ICR.eq (IPR.var h2)
    (IPR.const (n := 1) (by omega))) (fun ht => ?_) (fun ht => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · have hP : Pk j := hret.mp (by simpa using ht)
    have hlt : lo + (nsrSel Pk j).length < lim.space := by omega
    have a1 : IPR lim σ2 r' (v 10 +' v 12) ((lo + (nsrSel Pk j).length : ℕ) : ℤ) :=
      IPR.addN (IPR.var (by rw [ha2 10 (by omega), hvals]; simp [frame]))
        (IPR.var l12) (cS _ (by omega))
    have a2 : IPR lim σ2 r' (v 11) (j : ℤ) := IPR.var (by rw [hk2 11 (by omega)]; exact hj)
    refine IEnds.storeI a1 a2 hlt (by simp [Expr.cost]; omega) fun σ3 h3loc h3 h3o => ?_
    have a3 : IPR lim σ3 (insert ((lo + (nsrSel Pk j).length : ℕ) : ℤ) r') (v 12 +' k 1)
        (((nsrSel Pk j).length + 1 : ℕ) : ℤ) :=
      IPR.addN (IPR.var (by rw [h3loc]; exact l12)) (IPR.const (n := 1) (by omega)) (cS _ (by omega))
    refine IEnds.setL a3 (by simp [Expr.cost]; omega) fun σ4 h4 hoth4 hm4 => ?_
    have e1 := nsrSel_succ Pk j
    rw [if_pos hP] at e1
    have hl1 : (nsrSel Pk (j+1)).length = (nsrSel Pk j).length + 1 := by rw [e1]; simp
    refine nsr_kl_post (by rw [hoth4 11 (by omega), h3loc]; rw [hk2 11 (by omega)]; exact hj)
      (fun i hi => by rw [hoth4 i (by omega), h3loc]; exact ha2 i hi) ?_ ?_ ?_ ?_ ?_
    · rw [h4, hl1]
    · intro c hc
      have hc' : c < (nsrSel Pk j).length + 1 := by omega
      rw [hm4]
      by_cases hcl : c < (nsrSel Pk j).length
      · rw [h3o _ (by omega), hmem2 c hcl]
        simp only [e1]; rw [List.getElem_append_left hcl]
      · have hce : c = (nsrSel Pk j).length := by omega
        subst hce
        rw [h3]; simp only [e1]; simp
    · intro b hb
      rw [hm4, h3o b ?_, hso2' b ⟨hb.1, ?_⟩]
      · rw [hl1] at hb; rcases hb.2 with h | h
        · exact Or.inl h
        · exact Or.inr (by omega)
      · rw [hl1] at hb; rcases hb.2 with h | h <;> omega
    · exact hr.trans (hrr.trans' (by exact fun z hz => hz)) |>.trans (Set.subset_insert _ _)
    · intro c hc
      rw [hl1] at hc
      by_cases hcl : c < (nsrSel Pk j).length
      · exact Set.mem_insert_of_mem _ (hrr (hlive c hcl))
      · have : c = (nsrSel Pk j).length := by omega
        subst this; exact Set.mem_insert _ _
  · have hnP : ¬ Pk j := fun hP => ht (by simpa using hret.mpr hP)
    have e1 := nsrSel_succ Pk j
    rw [if_neg hnP, List.append_nil] at e1
    refine IEnds.skip (nsr_kl_post (by rw [hk2 11 (by omega)]; exact hj) ha2 ?_ ?_ ?_ ?_ ?_)
    · rw [e1]; exact l12
    · intro c hc; simp only [e1] at hc ⊢; exact hmem2 c hc
    · simpa [e1] using hso2'
    · exact hr.trans hrr
    · intro c hc; rw [e1] at hc; exact hrr (hlive c hc)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: `keyloop` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `keyloop` returns the number of passing slots and lists them at `lo`. -/
theorem nsr_kl_meets {lim : Limits} {P : Program} {d as pk : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp0 ws F cw qs keys lo W : ℕ} {Pk : ℕ → Prop} {Ts : ℕ → ℕ} {T : ℕ}
    (H : NsrKlH lim P d as μ r u0 qa0 sb dsc kp0 ws F cw qs keys lo W Pk Ts)
    (hP : P[pk]? = some (nsrKlBody as))
    (hT : (∑ k ∈ Finset.range keys, (Ts k+108))+40 ≤ T) :
    IMeets lim P pk d [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo] μ r T
      (fun ret μ' r' => ret = ((nsrSel Pk keys).length : ℤ) ∧
        (∀ (c : ℕ) (h : c < (nsrSel Pk keys).length), μ' (lo+c) = (((nsrSel Pk keys)[c] : ℕ) : ℤ)) ∧
        SameOn (fun b => Outside ws W b ∧ Outside lo (nsrSel Pk keys).length b) μ μ' ∧ r ⊆ r' ∧
        ∀ c < (nsrSel Pk keys).length, ((lo+c : ℕ) : ℤ) ∈ r') := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hKw : (keys : ℤ) ≤ lim.word := cS keys H.hsz.2.2.1
  set vals : List ℤ := [(u0 : ℤ), qa0, sb, dsc, kp0, ws, F, cw, qs, keys, lo] with hvals
  have hsum : ∑ k ∈ Finset.range keys, (1 + (Ts k + 100) + 7) = ∑ k ∈ Finset.range keys, (Ts k+108) :=
    Finset.sum_congr rfl fun f _ => by ring
  refine IMeets.of_body hP ?_
  unfold nsrKlBody
  have c1 : IPR lim ⟨frame vals, μ⟩ r (k 0) ((0 : ℕ) : ℤ) := IPR.const (n := 0) (by omega)
  refine IEnds.setI c1 (by simp [Expr.cost]; omega) fun σ1 h1 hoth1 hm1 => ?_
  have gl : ∀ i, i < 11 → σ1.loc i = frame vals i := fun i hi => by rw [hoth1 i (by omega)]
  have l9 : σ1.loc 9 = keys := by rw [gl 9 (by omega)]; simp [vals, frame]
  refine IEnds.thenI (∑ k ∈ Finset.range keys, ((v 9).cost + (Ts k+100) + 7) + (v 9).cost + 5)
    (Q₁ := fun σ' r' => NsrKlInv lim vals μ r ws W lo Pk keys σ' r') ?_
    (by simp [Expr.cost]; omega) ?_
  · refine IEnds.forVar (NsrKlInv lim vals μ r ws W lo Pk) keys (fun j => Ts j+100) ?_ ?_ ?_ ?_ hKw
      (by simp [Expr.cost])
    · refine ⟨fun i hi => ?_, ?_, fun c hc => ?_, ?_, subset_rfl, fun c hc => ?_⟩
      · simp only [Function.update_apply, if_neg (by omega : i ≠ 11)]; exact gl i hi
      · simp only [Function.update_apply, if_neg (by omega : (12:ℕ) ≠ 11)]
        rw [h1]; simp [nsrSel]
      · simp [nsrSel] at hc
      · intro b hb; simp only [hm1]
      · simp [nsrSel] at hc
    · intro j σ' r' hj hl hI
      exact nsr_kl_iter H rfl hj hl hI
    · intro σ' r' _ hI; exact hI
    · intro j σ' r' hj hl hI
      have := hI.1 9 (by omega)
      exact IPR.var (by rw [this]; simp [vals, frame])
  · intro σ2 r2 hI
    have h12 := hI.2.1
    refine IEnds.setL (IPR.var h12) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    refine ⟨h3, ?_, ?_, hI.2.2.2.2.1, hI.2.2.2.2.2⟩
    · rw [hm3]; exact hI.2.2.1
    · rw [hm3]; exact hI.2.2.2.1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: one iteration of `slot`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

theorem nsr_slot_iter {lim : Limits} {P : Program} {d au : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp ws F cw qs W : ℕ} {x : ℕ → ℤ} {bF pF slF lenF : ℕ → ℕ} {omF : ℕ → ℤ}
    {Pf : ℕ → Prop} {Tu : ℕ → ℕ}
    (H : NsrSlotH lim P d au μ r u0 qa0 sb dsc kp ws F cw qs W x bF pF slF lenF omF Pf Tu)
    {vals : List ℤ} (hvals : vals = [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs])
    {PC : ℕ → Prop} (hPC : ∀ f < F, PC f ↔ 0 ≤ x f ∧ Pf f) {j : ℕ} (hjF : j < F)
    {σ : State} {r1 : Set ℤ} (hj : σ.loc 9 = j) (hI : NsrInv lim vals μ r ws W PC j σ r1) :
    IEnds lim P d (nsrSlotIter au) σ r1 (Tu j+120) fun σ' r' =>
      σ'.loc 9 = j ∧ NsrInv lim vals μ r ws W PC (j+1)
        { σ' with loc := Function.update σ'.loc 9 ((j : ℤ)+1) } r' := by
  obtain ⟨hargs, h10, hmem, hr⟩ := hI
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have gl : ∀ i, i < 9 → σ.loc i = frame vals i := hargs
  have l4 : σ.loc 4 = kp := by rw [gl 4 (by omega), hvals]; simp [frame]
  have hxj := H.hx j hjF
  unfold nsrSlotIter
  have e11 : IPR lim σ r1 ((v 4 +' v 9) +' v 9) ((kp+j+j : ℕ) : ℤ) :=
    IPR.addN (IPR.addN (IPR.var l4) (IPR.var hj) (cS _ (by have := hxj.2.1; omega)))
      (IPR.var hj) (cS _ (by have := hxj.2.1; omega))
  refine IEnds.setI e11 (by simp [Expr.cost]) fun σ1 h11 hoth1 hm1 => ?_
  have e12 : IPR lim σ1 r1 (M (v 11)) (x j) :=
    IPR.load (IPR.var h11) hxj.2.1 (by rw [hm1]; exact (hmem _ hxj.2.2.2).trans hxj.1)
      (hr hxj.2.2.1)
  refine IEnds.setI e12 (by simp [Expr.cost]) fun σ2 h12 hoth2 hm2 => ?_
  have l9 : ∀ σk : State, (∀ y, y ≠ 12 → σk.loc y = σ1.loc y) → σk.loc 9 = j := fun σk h => by
    rw [h 9 (by omega), hoth1 9 (by omega), hj]
  have hk1 : ∀ y, y ≤ 9 → σ1.loc y = σ.loc y := fun y hy => hoth1 y (by omega)
  have hk2 : ∀ y, y ≤ 9 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hoth2 y (by omega)]; exact hk1 y hy
  have ga : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → ∀ i, i < 9 →
      σk.loc i = frame vals i := fun σk h i hi => by rw [h i (by omega)]; exact gl i hi
  have g9 : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → σk.loc 9 = j := fun σk h => by
    rw [h 9 le_rfl]; exact hj
  have lc : ∀ (σk : State), (∀ y, y ≤ 9 → σk.loc y = σ.loc y) → ∀ i, i < 9 →
      ∀ z, frame vals i = z → σk.loc i = z := fun σk h i hi z hz => by
    rw [h i (by omega), gl i hi, hz]
  have c0 : (0 : ℤ) ≤ lim.word := by omega
  refine IEnds.iteL (t := x j < ((0 : ℕ) : ℤ)) (ICR.lt (IPR.var h12)
    (IPR.const (n := 0) (by simpa using c0))) (fun ht => ?_) (fun ht => ?_) (by simp [Cond.cost, Expr.cost])
  · refine IEnds.setL (IPR.const (n := 0) (by simpa using c0)) (by simp [Expr.cost])
      fun σ3 h3 hoth3 hm3 => ?_
    have hk3 : ∀ y, y ≤ 9 → σ3.loc y = σ.loc y := fun y hy => by
      rw [hoth3 y (by omega)]; exact hk2 y hy
    refine nsr_post (g9 σ3 hk3) (ga σ3 hk3) ?_ ?_ hr
    · rw [h3, nsrOk_succ, if_neg]; · simp
      rintro ⟨-, hp⟩
      have := ((hPC j hjF).mp hp).1
      simp at ht; omega
    · rw [hm3, hm2, hm1]; exact hmem
  · have hx0 : 0 ≤ x j := by simpa using ht
    obtain ⟨hb, hp, hom, hsl, hln⟩ := H.hld j hjF hx0
    have l2 := lc σ2 hk2 2 (by omega) sb (by rw [hvals]; simp [frame])
    have l3 := lc σ2 hk2 3 (by omega) dsc (by rw [hvals]; simp [frame])
    have l9' := g9 σ2 hk2
    have hsb := H.hsz.2.2.2.1
    have hdsc := H.hsz.2.2.2.2
    -- set 13 := M(sb+f)
    have f13 : IPR lim σ2 r1 (M (v 2 +' v 9)) (bF j) :=
      IPR.load (IPR.addN (IPR.var l2) (IPR.var l9') (cS _ (by omega))) (by have := hb.2.1; omega)
        (by rw [hm2, hm1]; exact (hmem _ hb.2.2.2).trans hb.1) (hr hb.2.2.1)
    refine IEnds.setI f13 (by simp [Expr.cost]) fun σ3 h3 hoth3 hm3 => ?_
    have hk3 : ∀ y, y ≤ 9 → σ3.loc y = σ.loc y := fun y hy => by
      rw [hoth3 y (by omega)]; exact hk2 y hy
    have mm3 : σ3.mem = σ.mem := by rw [hm3, hm2, hm1]
    -- set 14 := M(dsc+2+(f+f))
    have f14 : IPR lim σ3 r1 (M ((v 3 +' k 2) +' (v 9 +' v 9))) (pF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var (lc σ3 hk3 3 (by omega) dsc (by rw [hvals]; simp [frame])))
        (IPR.const (n := 2) (cS 2 (by omega))) (cS _ (by omega)))
        (IPR.addN (IPR.var (g9 σ3 hk3)) (IPR.var (g9 σ3 hk3)) (cS _ (by omega))) (cS _ (by omega)))
        (by have := hp.2.1; omega) (by rw [mm3]; exact (hmem _ hp.2.2.2).trans hp.1) (hr hp.2.2.1)
    refine IEnds.setI f14 (by simp [Expr.cost]) fun σ4 h4 hoth4 hm4 => ?_
    have hk4 : ∀ y, y ≤ 9 → σ4.loc y = σ.loc y := fun y hy => by
      rw [hoth4 y (by omega)]; exact hk3 y hy
    have mm4 : σ4.mem = σ.mem := by rw [hm4, mm3]
    have f17 : IPR lim σ4 r1 (M ((v 3 +' k 3) +' (v 9 +' v 9))) (omF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var (lc σ4 hk4 3 (by omega) dsc (by rw [hvals]; simp [frame])))
        (IPR.const (n := 3) (cS 3 (by omega))) (cS _ (by omega)))
        (IPR.addN (IPR.var (g9 σ4 hk4)) (IPR.var (g9 σ4 hk4)) (cS _ (by omega))) (cS _ (by omega)))
        (by have := hom.2.1; omega) (by rw [mm4]; exact (hmem _ hom.2.2.2).trans hom.1) (hr hom.2.2.1)
    refine IEnds.setI f17 (by simp [Expr.cost]) fun σ5 h5 hoth5 hm5 => ?_
    have hk5 : ∀ y, y ≤ 9 → σ5.loc y = σ.loc y := fun y hy => by
      rw [hoth5 y (by omega)]; exact hk4 y hy
    have mm5 : σ5.mem = σ.mem := by rw [hm5, mm4]
    have l13 : σ5.loc 13 = (bF j : ℤ) := by
      rw [hoth5 13 (by omega), hoth4 13 (by omega)]; exact h3
    have l14 : σ5.loc 14 = (pF j : ℤ) := by rw [hoth5 14 (by omega)]; exact h4
    have f15 : IPR lim σ5 r1 (M ((v 13 +' v 14) +' v 14)) (slF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.var l13) (IPR.var l14) (cS _ (by have := hsl.2.1; omega)))
        (IPR.var l14) (cS _ (by have := hsl.2.1; omega)))
        hsl.2.1 (by rw [mm5]; exact (hmem _ hsl.2.2.2).trans hsl.1) (hr hsl.2.2.1)
    refine IEnds.setI f15 (by simp [Expr.cost]) fun σ6 h6 hoth6 hm6 => ?_
    have hk6 : ∀ y, y ≤ 9 → σ6.loc y = σ.loc y := fun y hy => by
      rw [hoth6 y (by omega)]; exact hk5 y hy
    have mm6 : σ6.mem = σ.mem := by rw [hm6, mm5]
    have l13' : σ6.loc 13 = (bF j : ℤ) := by rw [hoth6 13 (by omega)]; exact l13
    have l14' : σ6.loc 14 = (pF j : ℤ) := by rw [hoth6 14 (by omega)]; exact l14
    have f16 : IPR lim σ6 r1 (M (((v 13 +' v 14) +' v 14) +' k 1)) (lenF j) :=
      IPR.load (IPR.addN (IPR.addN (IPR.addN (IPR.var l13') (IPR.var l14')
        (cS _ (by have := hln.2.1; omega))) (IPR.var l14') (cS _ (by have := hln.2.1; omega)))
        (IPR.const (n := 1) (cS 1 (by omega))) (cS _ (by have := hln.2.1; omega)))
        hln.2.1 (by rw [mm6]; exact (hmem _ hln.2.2.2).trans hln.1) (hr hln.2.2.1)
    refine IEnds.setI f16 (by simp [Expr.cost]) fun σ7 h7 hoth7 hm7 => ?_
    have hk7 : ∀ y, y ≤ 9 → σ7.loc y = σ.loc y := fun y hy => by
      rw [hoth7 y (by omega)]; exact hk6 y hy
    have mm7 : σ7.mem = σ.mem := by rw [hm7, mm6]
    have l15 : σ7.loc 15 = (slF j : ℤ) := by rw [hoth7 15 (by omega)]; exact h6
    have l17 : σ7.loc 17 = omF j := by
      rw [hoth7 17 (by omega), hoth6 17 (by omega)]; exact h5
    have l11 : σ7.loc 11 = ((kp+j+j : ℕ) : ℤ) := by
      rw [hoth7 11 (by omega), hoth6 11 (by omega), hoth5 11 (by omega), hoth4 11 (by omega),
        hoth3 11 (by omega), hoth2 11 (by omega)]; exact h11
    have l10 : σ7.loc 10 = nsrOk PC j := by
      rw [hoth7 10 (by omega), hoth6 10 (by omega), hoth5 10 (by omega), hoth4 10 (by omega),
        hoth3 10 (by omega), hoth2 10 (by omega), hoth1 10 (by omega)]; exact h10
    have l0 := lc σ7 hk7 0 (by omega) u0 (by rw [hvals]; simp [frame])
    have l1 := lc σ7 hk7 1 (by omega) qa0 (by rw [hvals]; simp [frame])
    have l5 := lc σ7 hk7 5 (by omega) ws (by rw [hvals]; simp [frame])
    have l7 := lc σ7 hk7 7 (by omega) cw (by rw [hvals]; simp [frame])
    have l8 := lc σ7 hk7 8 (by omega) qs (by rw [hvals]; simp [frame])
    have l9'' := g9 σ7 hk7
    have hjcw : j*cw ≤ F*cw := Nat.mul_le_mul_right _ hjF.le
    have hjqs : j*qs ≤ F*qs := Nat.mul_le_mul_right _ hjF.le
    have hsz := H.hsz
    have a1 : IPR lim σ7 r1 (v 0 +' (v 9 *' v 7)) ((u0+j*cw : ℕ) : ℤ) :=
      IPR.addN (IPR.var l0) (IPR.mulN (IPR.var l9'') (IPR.var l7) (cS _ (by omega)))
        (cS _ (by omega))
    have a2 : IPR lim σ7 r1 (v 1 +' (v 9 *' v 8)) ((qa0+j*qs : ℕ) : ℤ) :=
      IPR.addN (IPR.var l1) (IPR.mulN (IPR.var l9'') (IPR.var l8) (cS _ (by omega)))
        (cS _ (by omega))
    have hargs7 : List.Forall₂ (IPR lim σ7 r1)
        [v 0 +' (v 9 *' v 7), v 1 +' (v 9 *' v 8), v 15, v 16, v 17, v 11, v 5]
        [((u0+j*cw : ℕ) : ℤ), ((qa0+j*qs : ℕ) : ℤ), (slF j : ℤ), (lenF j : ℤ), omF j,
          ((kp+j+j : ℕ) : ℤ), (ws : ℤ)] :=
      .cons a1 (.cons a2 (.cons (IPR.var l15) (.cons (IPR.var h7) (.cons (IPR.var l17)
        (.cons (IPR.var l11) (.cons (IPR.var l5) .nil))))))
    have hp7 := H.hU j hjF hx0 σ7.mem r1 (by rw [mm7]; exact hmem) hr
    refine IEnds.callI hp7 hargs7 H.hd (by simp [Expr.cost]; omega)
      fun ret μ' r' hR σ8 h8 hoth8 hm8 => ?_
    obtain ⟨hret, hr01, hso, hrr⟩ := hR
    have hk8 : ∀ y, y ≤ 9 → σ8.loc y = σ.loc y := fun y hy => by
      rw [hoth8 y (by omega)]; exact hk7 y hy
    have l10' : σ8.loc 10 = nsrOk PC j := by rw [hoth8 10 (by omega)]; exact l10
    have hm8' : SameOutside μ σ8.mem ws W := by
      intro b hb
      rw [hm8, hso b hb, mm7]; exact hmem b hb
    refine IEnds.iteL (t := ret = ((0 : ℕ) : ℤ)) (ICR.eq (IPR.var h8)
      (IPR.const (n := 0) (by simpa using c0))) (fun ht => ?_) (fun ht => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hnP : ¬ Pf j := fun hP => by
        have := hret.mpr hP
        simp at ht; omega
      refine IEnds.setL (IPR.const (n := 0) (by simpa using c0)) (by simp [Expr.cost]; omega)
        fun σ9 h9 hoth9 hm9 => ?_
      have hk9 : ∀ y, y ≤ 9 → σ9.loc y = σ.loc y := fun y hy => by
        rw [hoth9 y (by omega)]; exact hk8 y hy
      refine nsr_post (g9 σ9 hk9) (ga σ9 hk9) ?_ ?_ (hr.trans hrr)
      · rw [h9, nsrOk_succ, if_neg]; · simp
        rintro ⟨-, hp'⟩
        exact hnP ((hPC j hjF).mp hp').2
      · rw [hm9]; exact hm8'
    · have hP : Pf j := by
        apply hret.mp
        simp at ht
        rcases hr01 with h | h
        · exact absurd h ht
        · exact h
      refine IEnds.skip (nsr_post (g9 σ8 hk8) (ga σ8 hk8) ?_ hm8' (hr.trans hrr))
      have hpc : PC j := (hPC j hjF).mpr ⟨hx0, hP⟩
      rw [l10', nsrOk_succ]
      rcases nsrOk_01 PC j with h | h <;> simp [h, hpc]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the procedure `slot` as an `IMeets`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

/-- `slot` meets its specification: it returns `1` iff every unit's key is present and passes. -/
theorem nsr_slot_meets {lim : Limits} {P : Program} {d au ps : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    {u0 qa0 sb dsc kp ws F cw qs W : ℕ} {x : ℕ → ℤ} {bF pF slF lenF : ℕ → ℕ} {omF : ℕ → ℤ}
    {Pf : ℕ → Prop} {Tu : ℕ → ℕ} {T : ℕ}
    (H : NsrSlotH lim P d au μ r u0 qa0 sb dsc kp ws F cw qs W x bF pF slF lenF omF Pf Tu)
    (hP : P[ps]? = some (nsrSlotBody au))
    (hT : (∑ f ∈ Finset.range F, (Tu f+128))+40 ≤ T) :
    IMeets lim P ps d [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs] μ r T
      (fun ret μ' r' => (ret = 1 ↔ ∀ f < F, 0 ≤ x f ∧ Pf f) ∧ (ret = 0 ∨ ret = 1) ∧
        SameOutside μ μ' ws W ∧ r ⊆ r') := by
  have hS := H.std
  have hsw := hS.space_le
  have hc100 := hS.const_le
  have cS : ∀ y : ℕ, y ≤ lim.space → (y : ℤ) ≤ lim.word := fun y hy =>
    le_trans (by exact_mod_cast hy) hsw
  have hFw : (F : ℤ) ≤ lim.word := cS F H.hsz.2.2.1
  set vals : List ℤ := [(u0 : ℤ), qa0, sb, dsc, kp, ws, F, cw, qs] with hvals
  have hsum : ∑ f ∈ Finset.range F, (1 + (Tu f + 120) + 7) = ∑ f ∈ Finset.range F, (Tu f+128) :=
    Finset.sum_congr rfl fun f _ => by ring
  let PC : ℕ → Prop := fun f => 0 ≤ x f ∧ Pf f
  refine IMeets.of_body hP ?_
  unfold nsrSlotBody
  have c1 : IPR lim ⟨frame vals, μ⟩ r (k 1) ((1 : ℕ) : ℤ) := IPR.const (n := 1) (by omega)
  refine IEnds.setI c1 (by simp [Expr.cost]; omega) fun σ1 h1 hoth1 hm1 => ?_
  have gl : ∀ i, i < 9 → σ1.loc i = frame vals i := fun i hi => by rw [hoth1 i (by omega)]
  have l6 : σ1.loc 6 = F := by rw [gl 6 (by omega)]; simp [vals, frame]
  refine IEnds.thenI (∑ f ∈ Finset.range F, ((v 6).cost + (Tu f+120) + 7) + (v 6).cost + 5)
    (Q₁ := fun σ' r' => NsrInv lim vals μ r ws W PC F σ' r') ?_ (by simp [Expr.cost]; omega) ?_
  · refine IEnds.forVar (NsrInv lim vals μ r ws W PC) F (fun j => Tu j+120) ?_ ?_ ?_ ?_ hFw le_rfl
    · refine ⟨fun i hi => ?_, ?_, ?_, subset_rfl⟩
      · simp only [Function.update_apply, if_neg (by omega : i ≠ 9)]; exact gl i hi
      · simp only [Function.update_apply, if_neg (by omega : (10:ℕ) ≠ 9)]
        rw [h1]; simp [nsrOk]
      · intro b hb; simp only [hm1]
    · intro j σ' r' hj hl hI
      exact nsr_slot_iter H rfl (PC := PC) (fun f hf => Iff.rfl) hj hl hI
    · intro σ' r' _ hI; exact hI
    · intro j σ' r' hj hl hI
      have := hI.1 6 (by omega)
      exact IPR.var (by rw [this]; simp [vals, frame])
  · intro σ2 r2 hI
    have h10 := hI.2.1
    refine IEnds.setL (IPR.var h10) (by simp [Expr.cost]; omega) fun σ3 h3 hoth3 hm3 => ?_
    refine ⟨?_, ?_, ?_, hI.2.2.2⟩
    · rw [h3]; unfold nsrOk
      constructor
      · intro h; by_contra hc; rw [if_neg hc] at h; simp at h
      · intro h; rw [if_pos h]
    · rw [h3]; exact nsrOk_01 PC F
    · rw [hm3]; exact hI.2.2.1

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, owners select S5 `row`: the library

`[row, rows, rec, ctxloop, qloop, keyloop, slot]` at `b` (`row` at `b`). The external calls go to
`A.cdig`, `A.ctx`, `A.qunit`, `A.utest`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam APSPResearch.Mix H2q3s5

noncomputable section

def nsrLib (A : H2Q3NSAddr) (b : ℕ) : Program :=
  [nsrRowBodyA (b+4) (b+1), nsrRowsBody (b+2), nsrRecBody A.cdig (b+3) (b+5),
   nsrCtxBody A.ctx, nsrQBody A.qunit, nsrKlBody (b+6), nsrSlotBody A.utest]

structure NsrLibP (A : H2Q3NSAddr) (P : Program) (b : ℕ) : Prop where
  row : P[b]? = some (nsrRowBodyA (b+4) (b+1))
  rows : P[b+1]? = some (nsrRowsBody (b+2))
  rcd : P[b+2]? = some (nsrRecBody A.cdig (b+3) (b+5))
  ctx : P[b+3]? = some (nsrCtxBody A.ctx)
  q : P[b+4]? = some (nsrQBody A.qunit)
  kl : P[b+5]? = some (nsrKlBody (b+6))
  slot : P[b+6]? = some (nsrSlotBody A.utest)

theorem nsr_lib_inst {A : H2Q3NSAddr} {P : Program} {b : ℕ} (h : Installed P b (nsrLib A b)) :
    NsrLibP A P b := by
  have g : ∀ i (hi : i < 7), P[b+i]? = (nsrLib A b)[i]? := fun i hi => h i (by simpa [nsrLib] using hi)
  exact ⟨by simpa [nsrLib] using g 0 (by norm_num), by simpa [nsrLib] using g 1 (by norm_num),
    by simpa [nsrLib] using g 2 (by norm_num), by simpa [nsrLib] using g 3 (by norm_num),
    by simpa [nsrLib] using g 4 (by norm_num), by simpa [nsrLib] using g 5 (by norm_num),
    by simpa [nsrLib] using g 6 (by norm_num)⟩

end

end Frontier
end APSPResearch

end
